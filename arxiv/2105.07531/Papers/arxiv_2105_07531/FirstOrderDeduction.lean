module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.SubformulaCalculus

/-!
# Ring-Quantifier-Free Deduction & Background Reasoning in $\mathsf{TPC}_{\mathcal{R}}$

This module develops natural-deduction combinators (`CtxNoRingQ`, `TPCCtx`) for the
ring-quantifier-free Hilbert system `FOLProvableNoRingQ` / `TPCNoRingQProvable R`, the pure-index
background-truth instantiation theorem `tpcNoRingQ_of_pureIndex_valid`, and commutative-ring /
integral-domain equational reasoning inside `TPCCtx R`.

Proving object-language deductions in `TPCNoRingQProvable R` over an arbitrary `[CommRing R]`
simultaneously yields provability in `TPCProvable R`, in `TSoSProvable` when `R = ℝ`, and
ring-quantifier-free constant-degree `PCRad` translations over arbitrary fields via
`transTPC_noRingQ`. All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.CtxNoRingQ`, `Papers.arxiv_2105_07531.TPCCtx`: natural-deduction
  context judgments for `FOLProvableNoRingQ` and `TPCNoRingQProvable`.

## Main results

* `Papers.arxiv_2105_07531.CtxNoRingQ.ind_on`: $\Phi_=^{\mathcal{R}}$-induction combinator in
  `TPCCtx R`.
* `Papers.arxiv_2105_07531.tpcNoRingQ_of_pureIndex_valid`: any locally closed pure-index formula
  with no free ring variables that holds in the standard model is provable in
  `TPCNoRingQProvable R`.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. Natural-Deduction Context Combinators for `FOLProvableNoRingQ` -/

theorem FOLProvableNoRingQ.isLC {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ ψ, Ax ψ → ψ.IsLC) {φ : Formula R} (h : FOLProvableNoRingQ Ax φ) : φ.IsLC :=
  (h.toFOLProvable fun _ ha ↦ ha).isLC hAx

theorem FOLProvableNoRingQ.imp_k {R : Type*} {Ax : Formula R → Prop} {φ ψ : Formula R}
    (hφ : φ.IsLC) (hψ : ψ.IsLC) : FOLProvableNoRingQ Ax (φ.imp (ψ.imp φ)) :=
  .or_inr hψ hφ

theorem FOLProvableNoRingQ.imp_trans {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {φ ψ χ : Formula R}
    (h₁ : FOLProvableNoRingQ Ax (φ.imp ψ)) (h₂ : FOLProvableNoRingQ Ax (ψ.imp χ)) :
    FOLProvableNoRingQ Ax (φ.imp χ) := by
  have hlc₁ := h₁.isLC hAx
  have hlc₂ := h₂.isLC hAx
  exact .mp (.mp (.imp_s hlc₁.1 hlc₁.2 hlc₂.2) (.mp (.imp_k ⟨hlc₁.2, hlc₂.2⟩ hlc₁.1) h₂)) h₁

/-- Natural-deduction judgment `Γ ⊢ φ` in the ring-quantifier-free Hilbert system. -/
@[expose]
def CtxNoRingQ {R : Type*} (Ax : Formula R → Prop) (Γ : List (Formula R)) (φ : Formula R) :
    Prop :=
  (∀ ψ ∈ Γ, ψ.IsLC) ∧ φ.IsLC ∧ FOLProvableNoRingQ Ax (Formula.ctxImp Γ φ)

/-- Context provability specialized to `TPCNoRingQProvable R`. -/
abbrev TPCCtx (R : Type*) [CommRing R] (Γ : List (Formula R)) (φ : Formula R) : Prop :=
  CtxNoRingQ (TPCAxiomNoRingQ R) Γ φ

namespace CtxNoRingQ

private theorem ctxImp_eq_foldr_reverse {R : Type*} (Γ : List (Formula R)) (φ : Formula R) :
    Formula.ctxImp Γ φ = Γ.reverse.foldr Formula.imp φ := by
  induction Γ generalizing φ with
  | nil => rfl
  | cons ψ Γ ih =>
    change Formula.ctxImp Γ (ψ.imp φ) = _
    rw [ih (ψ.imp φ)]
    simp [List.foldr_append]

private theorem foldr_imp_isLC {R : Type*} {Δ : List (Formula R)} {φ : Formula R}
    (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) : (Δ.foldr Formula.imp φ).IsLC := by
  induction Δ with
  | nil => exact hφ
  | cons ψ Δ ih =>
    exact ⟨hΔ ψ List.mem_cons_self, ih fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)⟩

private theorem foldr_const {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ : Formula R} (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) (h : FOLProvableNoRingQ Ax φ) :
    FOLProvableNoRingQ Ax (Δ.foldr Formula.imp φ) := by
  induction Δ with
  | nil => exact h
  | cons δ Δ ih =>
    have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
    exact .mp (.imp_k (foldr_imp_isLC hΔ' hφ) (hΔ δ List.mem_cons_self)) (ih hΔ')

private theorem foldr_imp_congr {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ ψ : Formula R} (hΔ : ∀ χ ∈ Δ, χ.IsLC) (hφ : φ.IsLC) (hψ : ψ.IsLC)
    (h : FOLProvableNoRingQ Ax (φ.imp ψ)) :
    FOLProvableNoRingQ Ax ((Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ)) := by
  induction Δ with
  | nil => exact h
  | cons δ Δ ih =>
    have hδ := hΔ δ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hφ' := foldr_imp_isLC hΔ' hφ
    have hψ' := foldr_imp_isLC hΔ' hψ
    exact .mp (.imp_s hδ hφ' hψ') (.mp (.imp_k ⟨hφ', hψ'⟩ hδ) (ih hΔ'))

private theorem foldr_mp {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Δ : List (Formula R)} {φ ψ : Formula R}
    (hΔ : ∀ χ ∈ Δ, χ.IsLC) (hφ : φ.IsLC) (hψ : ψ.IsLC) :
    FOLProvableNoRingQ Ax
      ((Δ.foldr Formula.imp (φ.imp ψ)).imp
        ((Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ))) := by
  induction Δ with
  | nil => exact .lem ⟨hφ, hψ⟩
  | cons δ Δ ih =>
    have hδ := hΔ δ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hFG := foldr_imp_isLC (φ := φ.imp ψ) hΔ' ⟨hφ, hψ⟩
    have hF := foldr_imp_isLC hΔ' hφ
    have hG := foldr_imp_isLC hΔ' hψ
    have hstep1 := foldr_imp_congr (Δ := [δ])
      (ψ := (Δ.foldr Formula.imp φ).imp (Δ.foldr Formula.imp ψ))
      (List.forall_mem_singleton.mpr hδ) hFG ⟨hF, hG⟩ (ih hΔ')
    exact FOLProvableNoRingQ.imp_trans hAx hstep1 (.imp_s hδ hF hG)

private theorem imp_foldr_self {R : Type*} {Ax : Formula R → Prop} {Δ : List (Formula R)}
    {φ : Formula R} (hΔ : ∀ ψ ∈ Δ, ψ.IsLC) (hφ : φ.IsLC) :
    FOLProvableNoRingQ Ax (φ.imp (Δ.foldr Formula.imp φ)) := by
  induction Δ with
  | nil => exact .lem hφ
  | cons ψ Δ ih =>
    have hψ := hΔ ψ List.mem_cons_self
    have hΔ' : ∀ χ ∈ Δ, χ.IsLC := fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
    have hG := foldr_imp_isLC hΔ' hφ
    exact .mp (.mp (.imp_s hφ hG ⟨hψ, hG⟩) (.mp (.imp_k ⟨hG, ⟨hψ, hG⟩⟩ hφ) (.imp_k hG hψ)))
      (ih hΔ')

theorem toFOL {R : Type*} {Ax : Formula R → Prop} {φ : Formula R}
    (h : CtxNoRingQ Ax [] φ) : FOLProvableNoRingQ Ax φ :=
  h.2.2

theorem toCtxProvable {R : Type*} {Ax₁ Ax₂ : Formula R → Prop}
    (hsub : ∀ χ, Ax₁ χ → Ax₂ χ) {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxNoRingQ Ax₁ Γ φ) : CtxProvable Ax₂ Γ φ :=
  ⟨h.1, h.2.1, h.2.2.toFOLProvable hsub⟩

theorem ofFOL {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) (h : FOLProvableNoRingQ Ax φ) : CtxNoRingQ Ax Γ φ := by
  have hφ := h.isLC hAx
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  exact foldr_const (fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)) hφ h

theorem imp_intro {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxNoRingQ Ax (φ :: Γ) ψ) : CtxNoRingQ Ax Γ (φ.imp ψ) :=
  ⟨fun χ hχ ↦ h.1 χ (List.mem_cons_of_mem _ hχ), ⟨h.1 φ List.mem_cons_self, h.2.1⟩, h.2.2⟩

theorem imp_elim_head {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)}
    {φ ψ : Formula R} (h : CtxNoRingQ Ax Γ (φ.imp ψ)) : CtxNoRingQ Ax (φ :: Γ) ψ :=
  ⟨List.forall_mem_cons.mpr ⟨h.2.1.1, h.1⟩, h.2.1.2, h.2.2⟩

theorem mp {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxNoRingQ Ax Γ (φ.imp ψ)) (h₂ : CtxNoRingQ Ax Γ φ) : CtxNoRingQ Ax Γ ψ := by
  refine ⟨h₁.1, h₁.2.1.2, ?_⟩
  have h₁' := h₁.2.2
  have h₂' := h₂.2.2
  rw [ctxImp_eq_foldr_reverse] at h₁' h₂' ⊢
  have hrev : ∀ χ ∈ Γ.reverse, χ.IsLC := fun χ hχ ↦ h₁.1 χ (List.mem_reverse.mp hχ)
  exact .mp (.mp (foldr_mp hAx hrev h₂.2.1 h₁.2.1.2) h₁') h₂'

theorem hyp {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)} {φ : Formula R}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) (hmem : φ ∈ Γ) : CtxNoRingQ Ax Γ φ := by
  have hφ : φ.IsLC := hΓ φ hmem
  refine ⟨hΓ, hφ, ?_⟩
  rw [ctxImp_eq_foldr_reverse]
  have hmem_rev : φ ∈ Γ.reverse := List.mem_reverse.mpr hmem
  have hrev : ∀ ψ ∈ Γ.reverse, ψ.IsLC := fun ψ hψ ↦ hΓ ψ (List.mem_reverse.mp hψ)
  have hfold : ∀ (Δ : List (Formula R)), (∀ ψ ∈ Δ, ψ.IsLC) → φ ∈ Δ →
      FOLProvableNoRingQ Ax (Δ.foldr Formula.imp φ) := by
    intro Δ; induction Δ with
    | nil => simp
    | cons δ Δ ih =>
      intro hΔ hm
      have hδ := hΔ δ List.mem_cons_self
      have hΔ' : ∀ ψ ∈ Δ, ψ.IsLC := fun ψ hψ ↦ hΔ ψ (List.mem_cons_of_mem _ hψ)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact imp_foldr_self hΔ' hφ
      · exact .mp (.imp_k (foldr_imp_isLC hΔ' hφ) hδ) (ih hΔ' hm)
  exact hfold Γ.reverse hrev hmem_rev

theorem weaken {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ₁ Γ₂ : List (Formula R)} {φ : Formula R}
    (hsub : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂) (hΓ₂ : ∀ ψ ∈ Γ₂, ψ.IsLC)
    (h : CtxNoRingQ Ax Γ₁ φ) : CtxNoRingQ Ax Γ₂ φ := by
  induction Γ₁ generalizing φ with
  | nil => exact ofFOL hAx hΓ₂ (toFOL h)
  | cons ψ Γ₁ ih =>
    have h_imp : CtxNoRingQ Ax Γ₁ (ψ.imp φ) := imp_intro h
    have h_w := ih (fun χ hχ ↦ hsub χ (List.mem_cons_of_mem _ hχ)) h_imp
    exact mp hAx h_w (hyp hΓ₂ (hsub ψ List.mem_cons_self))

theorem and_intro {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxNoRingQ Ax Γ φ) (h₂ : CtxNoRingQ Ax Γ ψ) : CtxNoRingQ Ax Γ (φ.and ψ) :=
  mp hAx (mp hAx (ofFOL hAx h₁.1 (.and_intro_imp h₁.2.1 h₂.2.1)) h₁) h₂

theorem and_left {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxNoRingQ Ax Γ (φ.and ψ)) : CtxNoRingQ Ax Γ φ :=
  mp hAx (ofFOL hAx h.1 (.and_left h.2.1.1 h.2.1.2)) h

theorem and_right {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxNoRingQ Ax Γ (φ.and ψ)) : CtxNoRingQ Ax Γ ψ :=
  mp hAx (ofFOL hAx h.1 (.and_right h.2.1.1 h.2.1.2)) h

theorem or_inl {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h : CtxNoRingQ Ax Γ φ) (hψ : ψ.IsLC) : CtxNoRingQ Ax Γ (φ.or ψ) :=
  mp hAx (ofFOL hAx h.1 (.or_inl h.2.1 hψ)) h

theorem or_inr {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (hφ : φ.IsLC) (h : CtxNoRingQ Ax Γ ψ) : CtxNoRingQ Ax Γ (φ.or ψ) :=
  mp hAx (ofFOL hAx h.1 (.or_inr hφ h.2.1)) h

theorem or_elim {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ χ : Formula R}
    (hor : CtxNoRingQ Ax Γ (φ.or ψ))
    (h₁ : CtxNoRingQ Ax (φ :: Γ) χ) (h₂ : CtxNoRingQ Ax (ψ :: Γ) χ) :
    CtxNoRingQ Ax Γ χ := by
  have hi₁ := imp_intro h₁
  have hi₂ := imp_intro h₂
  have hφ : φ.IsLC := hor.2.1.1
  have hψ : ψ.IsLC := hor.2.1.2
  have hχ : χ.IsLC := h₁.2.1
  let Z : Formula R := (φ.imp χ).imp ((ψ.imp χ).imp χ)
  have hφZ : FOLProvableNoRingQ Ax (φ.imp Z) := by
    let Δ₁ : List (Formula R) := [ψ.imp χ, φ.imp χ, φ]
    have hΔ₁ : ∀ ξ ∈ Δ₁, ξ.IsLC := by
      simp only [Δ₁, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hφ]
    exact toFOL (imp_intro (imp_intro (imp_intro
      (mp hAx (hyp (φ := φ.imp χ) hΔ₁ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hyp (φ := φ) hΔ₁
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hψZ : FOLProvableNoRingQ Ax (ψ.imp Z) := by
    let Δ₂ : List (Formula R) := [ψ.imp χ, φ.imp χ, ψ]
    have hΔ₂ : ∀ ξ ∈ Δ₂, ξ.IsLC := by
      simp only [Δ₂, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hψ, hχ⟩, ⟨hφ, hχ⟩, hψ]
    exact toFOL (imp_intro (imp_intro (imp_intro
      (mp hAx (hyp (φ := ψ.imp χ) hΔ₂ List.mem_cons_self)
        (hyp (φ := ψ) hΔ₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have horZ : FOLProvableNoRingQ Ax ((φ.or ψ).imp Z) := .or_elim hφZ hψZ
  have hcomb : FOLProvableNoRingQ Ax ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))) := by
    let Δ₃ : List (Formula R) := [φ.or ψ, ψ.imp χ, φ.imp χ]
    have hΔ₃ : ∀ ξ ∈ Δ₃, ξ.IsLC := by
      simp only [Δ₃, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl | rfl); exacts [⟨hφ, hψ⟩, ⟨hψ, hχ⟩, ⟨hφ, hχ⟩]
    have cZ : CtxNoRingQ Ax Δ₃ Z :=
      mp hAx (ofFOL hAx hΔ₃ horZ) (hyp (φ := φ.or ψ) hΔ₃ List.mem_cons_self)
    have cχ : CtxNoRingQ Ax Δ₃ χ :=
      mp hAx (mp hAx cZ
        (hyp (φ := φ.imp χ) hΔ₃
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (hyp (φ := ψ.imp χ) hΔ₃ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact toFOL (imp_intro (imp_intro (imp_intro cχ)))
  exact mp hAx (mp hAx (mp hAx (ofFOL hAx hor.1 hcomb) hi₁) hi₂) hor

theorem exfalso {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ ψ : Formula R}
    (h₁ : CtxNoRingQ Ax Γ φ) (h₂ : CtxNoRingQ Ax Γ φ.not) (hψ : ψ.IsLC) :
    CtxNoRingQ Ax Γ ψ :=
  mp hAx (mp hAx (ofFOL hAx h₁.1 (.absurd_imp h₁.2.1 hψ)) h₁) h₂

theorem not_intro {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxNoRingQ Ax (φ :: Γ) (.falsum R)) : CtxNoRingQ Ax Γ φ.not := by
  have hφ : φ.IsLC := h.1 φ List.mem_cons_self
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := (imp_intro h).1
  have hlem : CtxNoRingQ Ax Γ (φ.not.or φ) := ofFOL hAx hΓ (.lem hφ)
  have hleft : CtxNoRingQ Ax (φ.not :: Γ) φ.not :=
    hyp (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩) List.mem_cons_self
  have hright : CtxNoRingQ Ax (φ :: Γ) φ.not :=
    exfalso hAx (ofFOL hAx h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ
  exact or_elim hAx hlem hleft hright

theorem by_contra {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxNoRingQ Ax (φ.not :: Γ) (.falsum R)) : CtxNoRingQ Ax Γ φ := by
  have hφ : φ.IsLC := h.1 φ.not List.mem_cons_self
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := (imp_intro h).1
  have hlem : CtxNoRingQ Ax Γ (φ.not.or φ) := ofFOL hAx hΓ (.lem hφ)
  have hleft : CtxNoRingQ Ax (φ.not :: Γ) φ :=
    exfalso hAx (ofFOL hAx h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ
  have hright : CtxNoRingQ Ax (φ :: Γ) φ :=
    hyp (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩) List.mem_cons_self
  exact or_elim hAx hlem hleft hright

private def ctxConj {R : Type*} (Γ : List (Formula R)) : Formula R :=
  Γ.foldr Formula.and (.verum R)

private theorem ctxConj_isLC {R : Type*} {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    (ctxConj Γ).IsLC := by
  induction Γ with
  | nil => exact Formula.verum_isLC R
  | cons ψ Γ ih =>
    exact ⟨hΓ ψ List.mem_cons_self, ih fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)⟩

private theorem ctxConj_freeIndVars_sub {R : Type*} {Γ : List (Formula R)} {i' : ℕ}
    (hi' : ∀ ψ ∈ Γ, i' ∉ ψ.freeIndVars) : i' ∉ (ctxConj Γ).freeIndVars := by
  induction Γ with
  | nil => simp [ctxConj, Formula.verum_eq_eqInd, IndTerm.zero_eq_const, IndTerm.const_eq_app,
    Formula.freeIndVars_eqInd, IndTerm.freeIndVars_app]
  | cons ψ Γ ih =>
    intro hm
    rcases Finset.mem_union.mp hm with h₁ | h₂
    · exact hi' ψ List.mem_cons_self h₁
    · exact ih (fun χ hχ ↦ hi' χ (List.mem_cons_of_mem _ hχ)) h₂

private theorem ctx_to_conj_imp {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxNoRingQ Ax Γ φ) : FOLProvableNoRingQ Ax ((ctxConj Γ).imp φ) := by
  induction Γ generalizing φ with
  | nil =>
    exact toFOL (imp_intro (weaken hAx (fun _ hm ↦ False.elim (List.not_mem_nil hm))
      (List.forall_mem_singleton.mpr (Formula.verum_isLC R)) h))
  | cons ψ Γ ih =>
    have hψ : ψ.IsLC := h.1 ψ List.mem_cons_self
    have hΓ : ∀ χ ∈ Γ, χ.IsLC := fun χ hχ ↦ h.1 χ (List.mem_cons_of_mem _ hχ)
    have himp := ih (imp_intro h)
    let C : Formula R := ψ.and (ctxConj Γ)
    have hC : C.IsLC := ⟨hψ, ctxConj_isLC hΓ⟩
    have hC_ctx : CtxNoRingQ Ax [C] φ := by
      have hhyp : CtxNoRingQ Ax [C] C := hyp (List.forall_mem_singleton.mpr hC) List.mem_cons_self
      have h1 := and_left hAx hhyp
      have h2 := and_right hAx hhyp
      have h3 := mp hAx (ofFOL hAx (List.forall_mem_singleton.mpr hC) himp) h2
      exact mp hAx h3 h1
    exact toFOL (imp_intro hC_ctx)

private theorem conj_of_ctx {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    CtxNoRingQ Ax Γ (ctxConj Γ) := by
  induction Γ with
  | nil => exact ofFOL hAx (by simp) (.eqInd_refl IndTerm.zero_isLC)
  | cons ψ Γ ih =>
    have hΓ' : ∀ χ ∈ Γ, χ.IsLC := fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)
    exact and_intro hAx (hyp hΓ List.mem_cons_self)
      (weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ (ih hΓ'))

theorem forallInd_elim {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    (v : ℕ) {Γ : List (Formula R)} {s : IndTerm} {body : Formula R}
    (hs : s.IsLC) (hb : body.IsLCAt 1 0)
    (h : CtxNoRingQ Ax Γ (.forallInd v body)) : CtxNoRingQ Ax Γ (body.openInd 0 s) :=
  mp hAx (ofFOL hAx h.1 (.forallInd_elim v hs hb)) h

theorem forallInd_intro {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    (v i' : ℕ) {Γ : List (Formula R)} {body : Formula R}
    (hb : body.IsLCAt 1 0) (hi'_Γ : ∀ ψ ∈ Γ, i' ∉ ψ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
    (h : CtxNoRingQ Ax Γ (body.openInd 0 (.fvar i'))) :
    CtxNoRingQ Ax Γ (.forallInd v body) := by
  have h_imp := ctx_to_conj_imp hAx h
  have h_gen : FOLProvableNoRingQ Ax ((ctxConj Γ).imp (.forallInd v body)) :=
    .genInd v i' (ctxConj_isLC h.1) hb (ctxConj_freeIndVars_sub hi'_Γ) hi'_b h_imp
  exact mp hAx (ofFOL hAx h.1 h_gen) (conj_of_ctx hAx h.1)

theorem existsInd_intro {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    (v : ℕ) {Γ : List (Formula R)} {s : IndTerm} {body : Formula R}
    (hs : s.IsLC) (hb : body.IsLCAt 1 0)
    (h : CtxNoRingQ Ax Γ (body.openInd 0 s)) : CtxNoRingQ Ax Γ (.existsInd v body) :=
  mp hAx (ofFOL hAx h.1 (.existsInd_intro v hs hb)) h

theorem existsInd_elim {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    (v i' : ℕ) {Γ : List (Formula R)} {body ψ : Formula R}
    (hb : body.IsLCAt 1 0) (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars)
    (hi'_b : i' ∉ body.freeIndVars) (hi'_ψ : i' ∉ ψ.freeIndVars)
    (hex : CtxNoRingQ Ax Γ (.existsInd v body))
    (hstep : CtxNoRingQ Ax ((body.openInd 0 (.fvar i')) :: Γ) ψ) :
    CtxNoRingQ Ax Γ ψ := by
  have hΓ := hex.1
  have hψ := hstep.2.1
  have h_conj : FOLProvableNoRingQ Ax
      (((body.openInd 0 (.fvar i')).and (ctxConj Γ)).imp ψ) :=
    ctx_to_conj_imp hAx hstep
  have h_curried : FOLProvableNoRingQ Ax
      ((body.openInd 0 (.fvar i')).imp ((ctxConj Γ).imp ψ)) := by
    let B := body.openInd 0 (.fvar i')
    have hB : B.IsLC := hb.openInd_isLCAt trivial
    have hC : (ctxConj Γ).IsLC := ctxConj_isLC hΓ
    let Δ : List (Formula R) := [ctxConj Γ, B]
    have hΔ : ∀ ξ ∈ Δ, ξ.IsLC := by
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false]
      rintro ξ (rfl | rfl); exacts [hC, hB]
    have cBC : CtxNoRingQ Ax Δ (B.and (ctxConj Γ)) :=
      and_intro hAx (hyp (φ := B) hΔ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hyp (φ := ctxConj Γ) hΔ List.mem_cons_self)
    exact toFOL (imp_intro (imp_intro (mp hAx (ofFOL hAx hΔ h_conj) cBC)))
  have hi'_imp : i' ∉ ((ctxConj Γ).imp ψ).freeIndVars := by
    intro hm
    rcases Finset.mem_union.mp hm with h₁ | h₂
    · exact ctxConj_freeIndVars_sub hi'_Γ h₁
    · exact hi'_ψ h₂
  have h_ex : FOLProvableNoRingQ Ax
      ((Formula.existsInd v body).imp ((ctxConj Γ).imp ψ)) :=
    .existsInd_elim v i' hb ⟨ctxConj_isLC hΓ, hψ⟩ hi'_imp hi'_b h_curried
  exact mp hAx (mp hAx (ofFOL hAx hΓ h_ex) hex) (conj_of_ctx hAx hΓ)

/-- Induction combinator in `TPCCtx R`: proves `body(s)` from `body(0)` and
`body(i') ⊢ body(i' + 1)` whenever `body ∈ Φ_=^R`. -/
theorem ind_on {R : Type*} [CommRing R] (i' : ℕ)
    {Γ : List (Formula R)} {s : IndTerm} {body : Formula R}
    (hs : s.IsLC) (hb : body.IsLCAt 1 0) (hInd : body.IsIndPC)
    (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_b : i' ∉ body.freeIndVars)
    (hbase : TPCCtx R Γ (body.openInd 0 .zero))
    (hstep : TPCCtx R ((body.openInd 0 (.fvar i')) :: Γ) (body.openInd 0 (.succ (.fvar i')))) :
    TPCCtx R Γ (body.openInd 0 s) := by
  have hAx : ∀ χ, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have himp := imp_intro hstep
  have hop : (Formula.indStepBody i' body).openInd 0 (.fvar i') =
      (body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i'))) :=
    Formula.openInd_indStepBody hb hi'_b trivial
  rw [← hop] at himp
  have hi'_step : i' ∉ (Formula.indStepBody i' body).freeIndVars :=
    Formula.notMem_freeIndVars_closeInd_self _ 0 i'
  have hall := forallInd_intro hAx 0 i' (Formula.indStepBody_isLCAt i' hb) hi'_Γ hi'_step himp
  have hand := and_intro hAx hbase hall
  have hax : FOLProvableNoRingQ (TPCAxiomNoRingQ R)
      (((body.openInd 0 .zero).and (.forallInd 0 (Formula.indStepBody i' body))).imp
        (.forallInd 0 body)) :=
    .ax (.induction 0 0 i' hb hInd hi'_b)
  exact forallInd_elim hAx 0 hs hb (mp hAx (ofFOL hAx hbase.1 hax) hand)

end CtxNoRingQ

/-! ### 2. Pure-Index Background Truth Instantiation (`tpcNoRingQ_of_pureIndex_valid`) -/

private theorem isPureIndex_closeInd {R : Type*} (φ : Formula R) (k i : ℕ) :
    (φ.closeInd k i).isPureIndex = φ.isPureIndex := by
  have hrt : ∀ (t : RingTerm R) (d : ℕ), (t.closeInd d i).isPureIndex = t.isPureIndex := by
    intro t; induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d; simp [RingTerm.closeInd_add, RingTerm.closeInd_mul, RingTerm.isPureIndex_add,
        RingTerm.isPureIndex_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ _ _ ih => intro d; exact ih (d + 1)
  induction φ generalizing k with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing _ _ => simp [Formula.closeInd_eqRing, Formula.isPureIndex_eqRing, hrt]
  | not _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeInd_or, Formula.closeInd_and, Formula.isPureIndex_or,
      Formula.isPureIndex_and, ih₁ k, ih₂ k]

private theorem freeIndVars_closeInd_erase {R : Type*} (φ : Formula R) (k i : ℕ) :
    (φ.closeInd k i).freeIndVars ⊆ φ.freeIndVars.erase i := by
  intro v hv
  refine Finset.mem_erase.mpr ⟨?_, freeIndVars_closeInd_subset φ i k hv⟩
  rintro rfl
  exact Formula.notMem_freeIndVars_closeInd_self φ k v hv

/-- **Pure-Index Background Truth Theorem**: every locally closed formula `φ` mentioning neither
$X$ nor any ring variable (`φ.isPureIndex = true`, `φ.freeRingVars = ∅`) that holds under all
standard-model assignments is provable in `TPCNoRingQProvable R` over any `[CommRing R]`. -/
theorem tpcNoRingQ_of_pureIndex_valid {R : Type*} [CommRing R] {φ : Formula R}
    (hLC : φ.IsLC) (hpure : φ.isPureIndex = true) (hfr : φ.freeRingVars = ∅)
    (hvalid : ∀ (A : ℕ → R) (α : Assignment R), SatisfiesStd A α φ) :
    TPCNoRingQProvable R φ := by
  have hrec : ∀ (vs : List ℕ) (ψ : Formula R),
      ψ.IsLC → ψ.isPureIndex = true → ψ.freeRingVars = ∅ →
      (∀ w ∈ ψ.freeIndVars, w ∈ vs) →
      (∀ (A : ℕ → R) (α : Assignment R), SatisfiesStd A α ψ) →
      TPCNoRingQProvable R ψ := by
    intro vs
    induction vs with
    | nil =>
      intro ψ hψ hp hfr_ψ hsub hval
      have hfi : ψ.freeIndVars = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ List.not_mem_nil (hsub w hw)
      exact .ax (.basic (.background ⟨hψ, hp, hfi, hfr_ψ, hval⟩))
    | cons v vs ih =>
      intro ψ hψ hp hfr_ψ hsub hval
      have hall : TPCNoRingQProvable R (.mkForallInd v ψ) := by
        refine ih (.mkForallInd v ψ) (hψ.closeInd_isLCAt v) ?_ ?_ ?_ ?_
        · simp [Formula.mkForallInd_eq_forallInd, Formula.isPureIndex_forallInd,
          isPureIndex_closeInd, hp]
        · simp [Formula.mkForallInd_eq_forallInd, Formula.freeRingVars_forallInd, hfr_ψ]
        · intro w hw
          have hw' := freeIndVars_closeInd_erase ψ 0 v hw
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw'
          rcases List.mem_cons.mp (hsub w hmem) with rfl | hvs
          · exact False.elim (hne rfl)
          · exact hvs
        · intro A α m
          exact (satisfiesAlgAt_closeInd A α [] [] v m hψ).mpr (hval A (α.updateInd v m))
      have hop : (ψ.closeInd 0 v).openInd 0 (.fvar v) = ψ := by
        rw [ψ.openInd_closeInd hψ v (.fvar v), Formula.substInd_eq_psubst,
          Function.update_eq_self]
        exact ψ.psubst_id
      have helim : TPCNoRingQProvable R ((Formula.mkForallInd v ψ).imp ψ) := by
        have h0 := FOLProvableNoRingQ.forallInd_elim (Ax := TPCAxiomNoRingQ R)
          v (s := .fvar v) (body := ψ.closeInd 0 v) trivial (hψ.closeInd_isLCAt v)
        rwa [hop] at h0
      exact .mp helim hall
  exact hrec φ.freeIndVars.toList φ hLC hpure hfr
    (fun _ hw ↦ Finset.mem_toList.mpr hw) hvalid

/-- Context wrapper for `tpcNoRingQ_of_pureIndex_valid`. -/
theorem tpcCtx_of_pureIndex_valid {R : Type*} [CommRing R] {Γ : List (Formula R)}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {φ : Formula R}
    (hLC : φ.IsLC) (hpure : φ.isPureIndex = true) (hfr : φ.freeRingVars = ∅)
    (hvalid : ∀ (A : ℕ → R) (α : Assignment R), SatisfiesStd A α φ) :
    TPCCtx R Γ φ :=
  CtxNoRingQ.ofFOL (fun _ ha ↦ ha.isLC) hΓ (tpcNoRingQ_of_pureIndex_valid hLC hpure hfr hvalid)

/-! ### 3. Equational Ring & Domain Reasoning in `TPCCtx R` -/

section RingReasoning

variable {R : Type*} [CommRing R]

private theorem hAxLC : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC :=
  fun _ ha ↦ ha.isLC

theorem tpc_eqRing_refl {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {t : RingTerm R} (ht : t.IsLC) : TPCCtx R Γ (.eqRing t t) :=
  CtxNoRingQ.ofFOL hAxLC hΓ (.eqRing_refl ht)

theorem tpc_eqRing_symm {Γ : List (Formula R)} {t₁ t₂ : RingTerm R}
    (h : TPCCtx R Γ (.eqRing t₁ t₂)) : TPCCtx R Γ (.eqRing t₂ t₁) :=
  CtxNoRingQ.mp hAxLC (CtxNoRingQ.ofFOL hAxLC h.1 (.eqRing_symm h.2.1.1 h.2.1.2)) h

theorem tpc_eqRing_trans {Γ : List (Formula R)} {t₁ t₂ t₃ : RingTerm R}
    (h₁ : TPCCtx R Γ (.eqRing t₁ t₂)) (h₂ : TPCCtx R Γ (.eqRing t₂ t₃)) :
    TPCCtx R Γ (.eqRing t₁ t₃) :=
  CtxNoRingQ.mp hAxLC
    (CtxNoRingQ.ofFOL hAxLC h₁.1 (.eqRing_trans h₁.2.1.1 h₁.2.1.2 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAxLC h₁ h₂)

theorem tpc_congr_add {Γ : List (Formula R)} {t₁ t₁' t₂ t₂' : RingTerm R}
    (h₁ : TPCCtx R Γ (.eqRing t₁ t₁')) (h₂ : TPCCtx R Γ (.eqRing t₂ t₂')) :
    TPCCtx R Γ (.eqRing (.add t₁ t₂) (.add t₁' t₂')) :=
  CtxNoRingQ.mp hAxLC
    (CtxNoRingQ.ofFOL hAxLC h₁.1 (.congr_add h₁.2.1.1 h₁.2.1.2 h₂.2.1.1 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAxLC h₁ h₂)

theorem tpc_congr_neg {Γ : List (Formula R)} {t₁ t₂ : RingTerm R}
    (h : TPCCtx R Γ (.eqRing t₁ t₂)) : TPCCtx R Γ (.eqRing (.neg t₁) (.neg t₂)) :=
  CtxNoRingQ.mp hAxLC (CtxNoRingQ.ofFOL hAxLC h.1 (.congr_neg h.2.1.1 h.2.1.2)) h

theorem tpc_congr_sub {Γ : List (Formula R)} {t₁ t₁' t₂ t₂' : RingTerm R}
    (h₁ : TPCCtx R Γ (.eqRing t₁ t₁')) (h₂ : TPCCtx R Γ (.eqRing t₂ t₂')) :
    TPCCtx R Γ (.eqRing (.sub t₁ t₂) (.sub t₁' t₂')) :=
  tpc_congr_add h₁ (tpc_congr_neg h₂)

theorem tpc_congr_mul {Γ : List (Formula R)} {t₁ t₁' t₂ t₂' : RingTerm R}
    (h₁ : TPCCtx R Γ (.eqRing t₁ t₁')) (h₂ : TPCCtx R Γ (.eqRing t₂ t₂')) :
    TPCCtx R Γ (.eqRing (.mul t₁ t₂) (.mul t₁' t₂')) :=
  CtxNoRingQ.mp hAxLC
    (CtxNoRingQ.ofFOL hAxLC h₁.1 (.congr_mul h₁.2.1.1 h₁.2.1.2 h₂.2.1.1 h₂.2.1.2))
    (CtxNoRingQ.and_intro hAxLC h₁ h₂)

theorem tpc_basic {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {φ : Formula R}
    (hb : TPCBasicIndPCAxiom R φ) : TPCCtx R Γ φ :=
  CtxNoRingQ.ofFOL hAxLC hΓ (.ax (.basic hb))

theorem tpc_add_comm {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) :
    TPCCtx R Γ (.eqRing (.add a b) (.add b a)) :=
  tpc_basic hΓ (.add_comm ha hb)

theorem tpc_add_assoc {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b c : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) (hc : c.IsLC) :
    TPCCtx R Γ (.eqRing (.add (.add a b) c) (.add a (.add b c))) :=
  tpc_basic hΓ (.add_assoc ha hb hc)

theorem tpc_add_zero {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.add a (.zero R)) a) :=
  tpc_basic hΓ (.add_zero ha)

theorem tpc_zero_add {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.add (.zero R) a) a) :=
  tpc_eqRing_trans (tpc_add_comm hΓ (RingTerm.zero_isLC R) ha) (tpc_add_zero hΓ ha)

theorem tpc_add_neg {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.add a (.neg a)) (.zero R)) :=
  tpc_basic hΓ (.add_neg ha)

theorem tpc_neg_add {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.add (.neg a) a) (.zero R)) :=
  tpc_eqRing_trans (tpc_add_comm hΓ ha ha) (tpc_add_neg hΓ ha)

theorem tpc_mul_comm {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) :
    TPCCtx R Γ (.eqRing (.mul a b) (.mul b a)) :=
  tpc_basic hΓ (.mul_comm ha hb)

theorem tpc_mul_assoc {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b c : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) (hc : c.IsLC) :
    TPCCtx R Γ (.eqRing (.mul (.mul a b) c) (.mul a (.mul b c))) :=
  tpc_basic hΓ (.mul_assoc ha hb hc)

theorem tpc_mul_one {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.mul a (.one R)) a) :=
  tpc_basic hΓ (.mul_one ha)

theorem tpc_one_mul {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.mul (.one R) a) a) :=
  tpc_eqRing_trans (tpc_mul_comm hΓ (RingTerm.one_isLC R) ha) (tpc_mul_one hΓ ha)

theorem tpc_left_distrib {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b c : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) (hc : c.IsLC) :
    TPCCtx R Γ (.eqRing (.mul a (.add b c)) (.add (.mul a b) (.mul a c))) :=
  tpc_basic hΓ (.left_distrib ha hb hc)

theorem tpc_right_distrib {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b c : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) (hc : c.IsLC) :
    TPCCtx R Γ (.eqRing (.mul (.add a b) c) (.add (.mul a c) (.mul b c))) :=
  tpc_eqRing_trans (tpc_mul_comm hΓ ⟨ha, hb⟩ hc)
    (tpc_eqRing_trans (tpc_left_distrib hΓ hc ha hb)
      (tpc_congr_add (tpc_mul_comm hΓ hc ha) (tpc_mul_comm hΓ hc hb)))

theorem tpc_add_right_cancel {Γ : List (Formula R)} {a b c : RingTerm R}
    (hc : c.IsLC) (h : TPCCtx R Γ (.eqRing (.add a c) (.add b c))) :
    TPCCtx R Γ (.eqRing a b) := by
  have ha : a.IsLC := h.2.1.1.1
  have hb : b.IsLC := h.2.1.2.1
  have h1 := tpc_congr_add h (tpc_eqRing_refl h.1 (t := .neg c) hc)
  have hL : TPCCtx R Γ (.eqRing (.add (.add a c) (.neg c)) a) :=
    tpc_eqRing_trans (tpc_add_assoc h.1 ha hc hc)
      (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl h.1 ha) (tpc_add_neg h.1 hc))
        (tpc_add_zero h.1 ha))
  have hR : TPCCtx R Γ (.eqRing (.add (.add b c) (.neg c)) b) :=
    tpc_eqRing_trans (tpc_add_assoc h.1 hb hc hc)
      (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl h.1 hb) (tpc_add_neg h.1 hc))
        (tpc_add_zero h.1 hb))
  exact tpc_eqRing_trans (tpc_eqRing_symm hL) (tpc_eqRing_trans h1 hR)

theorem tpc_mul_zero {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.mul a (.zero R)) (.zero R)) := by
  have hz := RingTerm.zero_isLC R
  have haz : (RingTerm.mul a (.zero R)).IsLC := ⟨ha, hz⟩
  have h1 : TPCCtx R Γ (.eqRing (.add (.mul a (.zero R)) (.mul a (.zero R)))
      (.add (.zero R) (.mul a (.zero R)))) :=
    tpc_eqRing_trans
      (tpc_eqRing_symm (tpc_left_distrib hΓ ha hz hz))
      (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_refl hΓ ha) (tpc_add_zero hΓ hz))
        (tpc_eqRing_symm (tpc_zero_add hΓ haz)))
  exact tpc_add_right_cancel haz h1

theorem tpc_zero_mul {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.mul (.zero R) a) (.zero R)) :=
  tpc_eqRing_trans (tpc_mul_comm hΓ (RingTerm.zero_isLC R) ha) (tpc_mul_zero hΓ ha)

theorem tpc_mul_neg {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) :
    TPCCtx R Γ (.eqRing (.mul a (.neg b)) (.neg (.mul a b))) := by
  have hab : (RingTerm.mul a b).IsLC := ⟨ha, hb⟩
  have hsum : TPCCtx R Γ (.eqRing (.add (.mul a (.neg b)) (.mul a b)) (.zero R)) :=
    tpc_eqRing_trans (tpc_eqRing_symm (tpc_left_distrib hΓ ha hb hb))
      (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_refl hΓ ha) (tpc_neg_add hΓ hb))
        (tpc_mul_zero hΓ ha))
  exact tpc_add_right_cancel hab
    (tpc_eqRing_trans hsum (tpc_eqRing_symm (tpc_neg_add hΓ hab)))

theorem tpc_neg_mul {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) :
    TPCCtx R Γ (.eqRing (.mul (.neg a) b) (.neg (.mul a b))) :=
  tpc_eqRing_trans (tpc_mul_comm hΓ ha hb)
    (tpc_eqRing_trans (tpc_mul_neg hΓ hb ha) (tpc_congr_neg (tpc_mul_comm hΓ hb ha)))

theorem tpc_neg_neg {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a : RingTerm R} (ha : a.IsLC) : TPCCtx R Γ (.eqRing (.neg (.neg a)) a) :=
  tpc_add_right_cancel (c := .neg a) ha
    (tpc_eqRing_trans (tpc_neg_add hΓ ha) (tpc_eqRing_symm (tpc_add_neg hΓ ha)))

theorem tpc_neg_zero {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    TPCCtx R Γ (.eqRing (.neg (.zero R)) (.zero R)) := by
  simpa [RingTerm.zero_eq_const] using tpc_basic hΓ (.const_neg (0 : R))

theorem tpc_neg_add_distrib {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) :
    TPCCtx R Γ (.eqRing (.neg (.add a b)) (.add (.neg a) (.neg b))) := by
  have hab : (RingTerm.add a b).IsLC := ⟨ha, hb⟩
  have hrhs_sum : TPCCtx R Γ (.eqRing (.add (.add (.neg a) (.neg b)) (.add a b)) (.zero R)) := by
    have s1 := tpc_add_assoc hΓ (a := .neg a) (b := .neg b) (c := .add a b) ha hb hab
    have s2 := tpc_congr_add (tpc_eqRing_refl hΓ (t := .neg a) ha)
      (tpc_eqRing_trans (tpc_eqRing_symm (tpc_add_assoc hΓ (a := .neg b) (b := a) (c :=
        b) hb ha hb))
        (tpc_eqRing_trans
          (tpc_congr_add (tpc_add_comm hΓ (a := .neg b) (b := a) hb ha) (tpc_eqRing_refl hΓ hb))
          (tpc_eqRing_trans (tpc_add_assoc hΓ (a := a) (b := .neg b) (c := b) ha hb hb)
            (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl hΓ ha) (tpc_neg_add hΓ hb))
              (tpc_add_zero hΓ ha)))))
    exact tpc_eqRing_trans s1 (tpc_eqRing_trans s2 (tpc_neg_add hΓ ha))
  exact tpc_add_right_cancel hab
    (tpc_eqRing_trans (tpc_neg_add hΓ hab) (tpc_eqRing_symm hrhs_sum))

theorem tpc_add_add_add_comm {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {a b c d : RingTerm R} (ha : a.IsLC) (hb : b.IsLC) (hc : c.IsLC) (hd : d.IsLC) :
    TPCCtx R Γ (.eqRing (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d))) := by
  have hcd : (RingTerm.add c d).IsLC := ⟨hc, hd⟩
  have hbd : (RingTerm.add b d).IsLC := ⟨hb, hd⟩
  have s1 := tpc_add_assoc hΓ (a := a) (b := b) (c := .add c d) ha hb hcd
  have s2 := tpc_congr_add (tpc_eqRing_refl hΓ ha)
    (tpc_eqRing_trans (tpc_eqRing_symm (tpc_add_assoc hΓ hb hc hd))
      (tpc_eqRing_trans (tpc_congr_add (tpc_add_comm hΓ hb hc) (tpc_eqRing_refl hΓ hd))
        (tpc_add_assoc hΓ hc hb hd)))
  exact tpc_eqRing_trans s1 (tpc_eqRing_trans s2
    (tpc_eqRing_symm (tpc_add_assoc hΓ (a := a) (b := c) (c := .add b d) ha hc hbd)))

theorem tpc_sub_eq_zero_of_eq {Γ : List (Formula R)} {a b : RingTerm R}
    (h : TPCCtx R Γ (.eqRing a b)) : TPCCtx R Γ (.eqRing (.sub a b) (.zero R)) :=
  tpc_eqRing_trans (tpc_congr_add h (tpc_eqRing_refl h.1 (t := .neg b) h.2.1.2))
    (tpc_add_neg h.1 h.2.1.2)

theorem tpc_eq_of_sub_eq_zero {Γ : List (Formula R)} {a b : RingTerm R}
    (h : TPCCtx R Γ (.eqRing (.sub a b) (.zero R))) : TPCCtx R Γ (.eqRing a b) := by
  have ha : a.IsLC := h.2.1.1.1
  have hb : b.IsLC := h.2.1.1.2
  have h1 := tpc_congr_add h (tpc_eqRing_refl h.1 hb)
  have hL : TPCCtx R Γ (.eqRing (.add (.sub a b) b) a) :=
    tpc_eqRing_trans (tpc_add_assoc h.1 ha hb hb)
      (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl h.1 ha) (tpc_neg_add h.1 hb))
        (tpc_add_zero h.1 ha))
  exact tpc_eqRing_trans (tpc_eqRing_symm hL) (tpc_eqRing_trans h1 (tpc_zero_add h.1 hb))

theorem tpc_eq_of_one_eq_zero {Γ : List (Formula R)} {a b : RingTerm R}
    (ha : a.IsLC) (hb : b.IsLC)
    (h10 : TPCCtx R Γ (.eqRing (.one R) (.zero R))) : TPCCtx R Γ (.eqRing a b) := by
  have ha0 : TPCCtx R Γ (.eqRing a (.zero R)) :=
    tpc_eqRing_trans (tpc_eqRing_symm (tpc_mul_one h10.1 ha))
      (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_refl h10.1 ha) h10) (tpc_mul_zero h10.1 ha))
  have hb0 : TPCCtx R Γ (.eqRing b (.zero R)) :=
    tpc_eqRing_trans (tpc_eqRing_symm (tpc_mul_one h10.1 hb))
      (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_refl h10.1 hb) h10) (tpc_mul_zero h10.1 hb))
  exact tpc_eqRing_trans ha0 (tpc_eqRing_symm hb0)

theorem tpc_domain {Γ : List (Formula R)} {a b : RingTerm R}
    (h : TPCCtx R Γ (.eqRing (.mul a b) (.zero R))) :
    TPCCtx R Γ ((Formula.eqRing a (.zero R)).or (.eqRing b (.zero R))) :=
  CtxNoRingQ.mp hAxLC
    (CtxNoRingQ.ofFOL hAxLC h.1 (.ax (.domain h.2.1.1.1 h.2.1.1.2))) h

theorem tpc_mul_eq_zero_of_or {Γ : List (Formula R)} {a b : RingTerm R}
    (hor : TPCCtx R Γ ((Formula.eqRing a (.zero R)).or (.eqRing b (.zero R)))) :
    TPCCtx R Γ (.eqRing (.mul a b) (.zero R)) := by
  have ha : a.IsLC := hor.2.1.1.1
  have hb : b.IsLC := hor.2.1.2.1
  have hΓ := hor.1
  have h₁ : TPCCtx R ((Formula.eqRing a (.zero R)) :: Γ) (.eqRing (.mul a b) (.zero R)) := by
    have hΓ₁ : ∀ ψ ∈ (Formula.eqRing a (.zero R)) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨ha, RingTerm.zero_isLC R⟩, hΓ⟩
    exact tpc_eqRing_trans
      (tpc_congr_mul (CtxNoRingQ.hyp hΓ₁ List.mem_cons_self) (tpc_eqRing_refl hΓ₁ hb))
      (tpc_zero_mul hΓ₁ hb)
  have h₂ : TPCCtx R ((Formula.eqRing b (.zero R)) :: Γ) (.eqRing (.mul a b) (.zero R)) := by
    have hΓ₂ : ∀ ψ ∈ (Formula.eqRing b (.zero R)) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨hb, RingTerm.zero_isLC R⟩, hΓ⟩
    exact tpc_eqRing_trans
      (tpc_congr_mul (tpc_eqRing_refl hΓ₂ ha) (CtxNoRingQ.hyp hΓ₂ List.mem_cons_self))
      (tpc_mul_zero hΓ₂ ha)
  exact CtxNoRingQ.or_elim hAxLC hor h₁ h₂

theorem tpc_sq_eq_self_of_zero_or_one {Γ : List (Formula R)} {a : RingTerm R}
    (hor : TPCCtx R Γ ((Formula.eqRing a (.zero R)).or (.eqRing a (.one R)))) :
    TPCCtx R Γ (.eqRing a.sq a) := by
  have ha : a.IsLC := hor.2.1.1.1
  have hΓ := hor.1
  have h₁ : TPCCtx R ((Formula.eqRing a (.zero R)) :: Γ) (.eqRing a.sq a) := by
    have hΓ₁ : ∀ ψ ∈ (Formula.eqRing a (.zero R)) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨ha, RingTerm.zero_isLC R⟩, hΓ⟩
    have ha0 : TPCCtx R ((Formula.eqRing a (.zero R)) :: Γ) (.eqRing a (.zero R)) :=
      CtxNoRingQ.hyp hΓ₁ List.mem_cons_self
    exact tpc_eqRing_trans (tpc_congr_mul ha0 ha0)
      (tpc_eqRing_trans (tpc_zero_mul hΓ₁ (RingTerm.zero_isLC R)) (tpc_eqRing_symm ha0))
  have h₂ : TPCCtx R ((Formula.eqRing a (.one R)) :: Γ) (.eqRing a.sq a) := by
    have hΓ₂ : ∀ ψ ∈ (Formula.eqRing a (.one R)) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨ha, RingTerm.one_isLC R⟩, hΓ⟩
    have ha1 : TPCCtx R ((Formula.eqRing a (.one R)) :: Γ) (.eqRing a (.one R)) :=
      CtxNoRingQ.hyp hΓ₂ List.mem_cons_self
    exact tpc_eqRing_trans (tpc_congr_mul ha1 ha1)
      (tpc_eqRing_trans (tpc_one_mul hΓ₂ (RingTerm.one_isLC R)) (tpc_eqRing_symm ha1))
  exact CtxNoRingQ.or_elim hAxLC hor h₁ h₂

/-- Over any commutative ring `R`, if `s^2 = s`, then `s = 1 - (s - 1)^2` is provable in
`TPCCtx R`. -/
theorem tpc_eq_one_sub_sq_sub_one_of_sq_eq {Γ : List (Formula R)} {s : RingTerm R}
    (hs_idem : TPCCtx R Γ (.eqRing s.sq s)) :
    TPCCtx R Γ (.eqRing s (.sub (.one R) (.sq (.sub s (.one R))))) := by
  have hΓ := hs_idem.1
  have hs : s.IsLC := hs_idem.2.1.2
  have h1 : (RingTerm.one R).IsLC := RingTerm.one_isLC R
  have hm1 : (RingTerm.neg (.one R)).IsLC := h1
  have hsm1 : (RingTerm.sub s (.one R)).IsLC := ⟨hs, hm1⟩
  have hns1 : (RingTerm.add (.neg s) (.one R)).IsLC := ⟨hs, h1⟩
  have e1 : TPCCtx R Γ (.eqRing (.sq (.sub s (.one R)))
      (.add (.add s.sq (.mul s (.neg (.one R))))
        (.add (.mul (.neg (.one R)) s) (.mul (.neg (.one R)) (.neg (.one R)))))) :=
    tpc_eqRing_trans (tpc_right_distrib hΓ hs hm1 hsm1)
      (tpc_congr_add (tpc_left_distrib hΓ hs hs hm1) (tpc_left_distrib hΓ hm1 hs hm1))
  have h_sn1 : TPCCtx R Γ (.eqRing (.mul s (.neg (.one R))) (.neg s)) :=
    tpc_eqRing_trans (tpc_mul_neg hΓ hs h1) (tpc_congr_neg (tpc_mul_one hΓ hs))
  have h_n1s : TPCCtx R Γ (.eqRing (.mul (.neg (.one R)) s) (.neg s)) :=
    tpc_eqRing_trans (tpc_neg_mul hΓ h1 hs) (tpc_congr_neg (tpc_one_mul hΓ hs))
  have h_n1n1 : TPCCtx R Γ (.eqRing (.mul (.neg (.one R)) (.neg (.one R))) (.one R)) :=
    tpc_eqRing_trans (tpc_mul_neg hΓ hm1 h1)
      (tpc_eqRing_trans (tpc_congr_neg (tpc_mul_one hΓ hm1)) (tpc_neg_neg hΓ h1))
  have e2 : TPCCtx R Γ (.eqRing (.sq (.sub s (.one R))) (.add (.neg s) (.one R))) :=
    tpc_eqRing_trans e1
      (tpc_eqRing_trans (tpc_congr_add (tpc_congr_add hs_idem h_sn1) (tpc_congr_add h_n1s h_n1n1))
        (tpc_eqRing_trans (tpc_congr_add (tpc_add_neg hΓ hs) (tpc_eqRing_refl hΓ hns1))
          (tpc_zero_add hΓ hns1)))
  have e3 : TPCCtx R Γ (.eqRing (.sub (.one R) (.sq (.sub s (.one R)))) s) := by
    have n1 := tpc_congr_sub (tpc_eqRing_refl hΓ h1) e2
    have n2 := tpc_congr_add (tpc_eqRing_refl hΓ h1)
      (tpc_eqRing_trans (tpc_neg_add_distrib hΓ (a := .neg s) hs h1)
        (tpc_eqRing_trans (tpc_congr_add (tpc_neg_neg hΓ hs) (tpc_eqRing_refl hΓ hm1))
          (tpc_add_comm hΓ hs hm1)))
    have n3 := tpc_eqRing_trans (tpc_eqRing_symm (tpc_add_assoc hΓ h1 hm1 hs))
      (tpc_eqRing_trans (tpc_congr_add (tpc_add_neg hΓ h1) (tpc_eqRing_refl hΓ hs))
        (tpc_zero_add hΓ hs))
    exact tpc_eqRing_trans n1 (tpc_eqRing_trans n2 n3)
  exact tpc_eqRing_symm e3

end RingReasoning

end Papers.arxiv_2105_07531
