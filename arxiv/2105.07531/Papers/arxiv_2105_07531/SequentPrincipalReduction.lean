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

public import Papers.arxiv_2105_07531.SequentCalculus

/-!
# Formula Filtering and Right-Principal Sequent Structural Helpers (§6.1 of `arXiv:2105.07531`)

This module defines classical formula filtering (`removeFormula`), free-variable union helpers,
right-principal introduction witnesses (`RightPrincipal`), and structural weakening/exchange
lemmas for two-sorted multi-cut elimination.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


/-! ### 1. Classical Formula Filtering & Substitution-Invariance Helpers -/

/-- Classically filter out all occurrences of a formula `ψ` from a sequent list `l`. -/
noncomputable def removeFormula {R : Type*} (ψ : Formula R) (l : List (Formula R)) :
    List (Formula R) :=
  by classical exact l.filter (· ≠ ψ)

theorem mem_removeFormula_iff {R : Type*} {χ ψ : Formula R} {l : List (Formula R)} :
    χ ∈ removeFormula ψ l ↔ χ ∈ l ∧ χ ≠ ψ := by
  classical simp [removeFormula]

theorem removeFormula_cons_self {R : Type*} (ψ : Formula R) (l : List (Formula R)) :
    removeFormula ψ (ψ :: l) = removeFormula ψ l := by
  classical simp [removeFormula]

theorem removeFormula_cons_of_ne {R : Type*} {φ ψ : Formula R} (h : φ ≠ ψ)
    (l : List (Formula R)) : removeFormula ψ (φ :: l) = φ :: removeFormula ψ l := by
  classical simp [removeFormula, h]

private theorem substInd_of_notMem {R : Type*} {χ : Formula R} {i' : ℕ}
    (hi' : i' ∉ χ.freeIndVars) (u : IndTerm) : χ.substInd i' u = χ := by
  refine (χ.psubst_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).trans χ.psubst_id
  exact Function.update_of_ne (fun h : v = i' ↦ hi' (h ▸ hv)) u IndTerm.fvar

theorem substInd_openInd_succ_fvar {R : Type*} {body : Formula R} {i' i'' : ℕ}
    (hi' : i' ∉ body.freeIndVars) :
    (body.openInd 0 (.succ (.fvar i'))).substInd i' (.fvar i'') =
      body.openInd 0 (.succ (.fvar i'')) := by
  rw [Formula.substInd_eq_psubst, body.psubst_openInd 0
    (σ_i := Function.update IndTerm.fvar i' (.fvar i'')) (σ_r := RingTerm.fvar (R := R))
    (fun w ↦ by
      by_cases hw : w = i'
      · subst hw; rw [Function.update_self]; trivial
      · rw [Function.update_of_ne hw]; trivial)
    (fun _ ↦ trivial)]
  have hb : body.psubst (Function.update IndTerm.fvar i' (.fvar i'')) RingTerm.fvar = body :=
    substInd_of_notMem hi' (.fvar i'')
  rw [hb]; congr 1
  simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.psubst_app]
  congr 1; funext j; by_cases hj : j.val = 0
  · simp [hj, IndTerm.psubst_fvar]
  · simp only [hj, ↓reduceIte, IndTerm.one_eq_const, IndTerm.const_eq_app, IndTerm.psubst_app]
    congr 1; funext x; exact Fin.elim0 x

private theorem substRing_of_notMem {R : Type*} {χ : Formula R} {y' : ℕ}
    (hy' : y' ∉ χ.freeRingVars) (t : RingTerm R) : χ.substRing y' t = χ := by
  refine (χ.psubst_congr (fun _ _ ↦ rfl) (fun z hz ↦ ?_)).trans χ.psubst_id
  exact Function.update_of_ne (fun h : z = y' ↦ hy' (h ▸ hz)) t (RingTerm.fvar (R := R))

theorem map_substInd_of_notMem {R : Type*} {l : List (Formula R)} {i' : ℕ}
    (hi' : ∀ χ ∈ l, i' ∉ χ.freeIndVars) (u : IndTerm) :
    (l.map fun χ ↦ χ.substInd i' u) = l :=
  (List.map_congr_left fun χ hχ ↦ substInd_of_notMem (hi' χ hχ) u).trans (List.map_id' l)

theorem map_substRing_of_notMem {R : Type*} {l : List (Formula R)} {y' : ℕ}
    (hy' : ∀ χ ∈ l, y' ∉ χ.freeRingVars) (t : RingTerm R) :
    (l.map fun χ ↦ χ.substRing y' t) = l :=
  (List.map_congr_left fun χ hχ ↦ substRing_of_notMem (hy' χ hχ) t).trans (List.map_id' l)

/-- Auxiliary declaration `unionFreeIndVars`. -/
def unionFreeIndVars {R : Type*} (xs : List (Formula R)) : Finset ℕ :=
  xs.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅

theorem mem_unionFreeIndVars {R : Type*} {xs : List (Formula R)} {χ : Formula R}
    (hχ : χ ∈ xs) : χ.freeIndVars ⊆ unionFreeIndVars xs := by
  induction xs with
  | nil => simp at hχ
  | cons x xs ih =>
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Finset.subset_union_left
    · exact (ih hχ').trans Finset.subset_union_right

/-- Auxiliary declaration `unionFreeRingVars`. -/
def unionFreeRingVars {R : Type*} (xs : List (Formula R)) : Finset ℕ :=
  xs.foldr (fun χ acc ↦ χ.freeRingVars ∪ acc) ∅

theorem mem_unionFreeRingVars {R : Type*} {xs : List (Formula R)} {χ : Formula R}
    (hχ : χ ∈ xs) : χ.freeRingVars ⊆ unionFreeRingVars xs := by
  induction xs with
  | nil => simp at hχ
  | cons x xs ih =>
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact Finset.subset_union_left
    · exact (ih hχ').trans Finset.subset_union_right

theorem isLC_append {R : Type*} {l₁ l₂ : List (Formula R)}
    (h₁ : ∀ χ ∈ l₁, χ.IsLC) (h₂ : ∀ χ ∈ l₂, χ.IsLC) :
    ∀ χ ∈ l₁ ++ l₂, χ.IsLC := by
  intro χ hχ
  rcases List.mem_append.mp hχ with ha | hb
  · exact h₁ χ ha
  · exact h₂ χ hb

theorem isLC_removeFormula {R : Type*} {ψ : Formula R} {l : List (Formula R)}
    (hl : ∀ χ ∈ l, χ.IsLC) : ∀ χ ∈ removeFormula ψ l, χ.IsLC :=
  fun χ hχ ↦ hl χ (mem_removeFormula_iff.mp hχ).1

/-! ### 2. Gentzen's Multi-Cut (`mix`) Lemma for Non-$\Phi_=^{\mathcal{R}}$ Cut Formulas -/

/-- Auxiliary declaration `RightPrincipal`. -/
inductive RightPrincipal {R : Type*} [CommRing R]
    (ExtraAx : List (Formula R) → List (Formula R) → Prop) (allowRingQ : Prop) (c : ℕ) :
    ℕ → List (Formula R) → Formula R → List (Formula R) → Prop
  | not_right {h A Γ Δ₀} (d : LKSeqAt R ExtraAx allowRingQ c h (A :: Γ) Δ₀) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ A.not Δ₀
  | or_right {h A B Γ Δ₀} (d : LKSeqAt R ExtraAx allowRingQ c h Γ (A :: B :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ (A.or B) Δ₀
  | and_right {h₁ h₂ A B Γ Δ₀}
      (d₁ : LKSeqAt R ExtraAx allowRingQ c h₁ Γ (A :: Δ₀))
      (d₂ : LKSeqAt R ExtraAx allowRingQ c h₂ Γ (B :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (max h₁ h₂ + 1) Γ (A.and B) Δ₀
  | forallInd_right (v i' : ℕ) {h body Γ Δ₀} (hb : body.IsLCAt 1 0)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ₀, i' ∉ χ.freeIndVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openInd 0 (.fvar i')) :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ (.forallInd v body) Δ₀
  | existsInd_right (v : ℕ) {h s body Γ Δ₀} (hs : s.IsLC) (hb : body.IsLCAt 1 0)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openInd 0 s) :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ (.existsInd v body) Δ₀
  | forallRing_right (y y' : ℕ) {h body Γ Δ₀} (hrq : allowRingQ) (hb : body.IsLCAt 0 1)
      (hy'_b : y' ∉ body.freeRingVars)
      (hy'_Γ : ∀ χ ∈ Γ, y' ∉ χ.freeRingVars) (hy'_Δ : ∀ χ ∈ Δ₀, y' ∉ χ.freeRingVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openRing 0 (.fvar y')) :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ (.forallRing y body) Δ₀
  | existsRing_right (y : ℕ) {h t body Γ Δ₀} (hrq : allowRingQ) (ht : t.IsLC)
      (hb : body.IsLCAt 0 1)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openRing 0 t) :: Δ₀)) :
      RightPrincipal ExtraAx allowRingQ c (h + 1) Γ (.existsRing y body) Δ₀

theorem RightPrincipal.toLKSeqAt {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    {c h : ℕ} {Γ : List (Formula R)} {ψ : Formula R} {Δ₀ : List (Formula R)}
    (rp : RightPrincipal ExtraAx allowRingQ c h Γ ψ Δ₀) :
    LKSeqAt R ExtraAx allowRingQ c h Γ (ψ :: Δ₀) := by
  cases rp with
  | not_right d => exact .not_right d
  | or_right d => exact .or_right d
  | and_right d₁ d₂ => exact .and_right d₁ d₂
  | forallInd_right v i' hb hi₁ hi₂ hi₃ d => exact .forallInd_right v i' hb hi₁ hi₂ hi₃ d
  | existsInd_right v hs hb d => exact .existsInd_right v hs hb d
  | forallRing_right y y' hrq hb hy₁ hy₂ hy₃ d =>
    exact .forallRing_right y y' hrq hb hy₁ hy₂ hy₃ d
  | existsRing_right y hrq ht hb d => exact .existsRing_right y hrq ht hb d

theorem lkSeq_weaken_succ_head {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {Γ Δ₂ : List (Formula R)}
    {ψ A : Formula R} {Δ₁₀ : List (Formula R)} (hA : A.IsLC)
    (d : LKSeqAt R ExtraAx allowRingQ c h Γ (removeFormula ψ (A :: Δ₁₀) ++ Δ₂)) :
    LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ (A :: (removeFormula ψ Δ₁₀ ++ Δ₂)) := by
  have hlc := d.isLC hValid
  refine .struct (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) hlc.1
    (List.forall_mem_cons.mpr ⟨hA, fun χ hχ ↦ ?_⟩) d
  · rcases List.mem_append.mp hχ with hL | hR
    · obtain ⟨hmem, hne⟩ := mem_removeFormula_iff.mp hL
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (mem_removeFormula_iff.mpr ⟨hmem', hne⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hR)
  · rcases List.mem_append.mp hχ with hL | hR
    · obtain ⟨hmem, hne⟩ := mem_removeFormula_iff.mp hL
      exact hlc.2 χ (List.mem_append_left _
        (mem_removeFormula_iff.mpr ⟨List.mem_cons_of_mem _ hmem, hne⟩))
    · exact hlc.2 χ (List.mem_append_right _ hR)

theorem lkSeq_weaken_ante_mid {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {Γ₁ Γ₂₀ Δ : List (Formula R)}
    {ψ A : Formula R} (hA : A.IsLC)
    (d : LKSeqAt R ExtraAx allowRingQ c h (Γ₁ ++ removeFormula ψ (A :: Γ₂₀)) Δ) :
    LKSeqAt R ExtraAx allowRingQ c (h + 1) (A :: (Γ₁ ++ removeFormula ψ Γ₂₀)) Δ := by
  have hlc := d.isLC hValid
  refine .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ hχ)
    (List.forall_mem_cons.mpr ⟨hA, fun χ hχ ↦ ?_⟩) hlc.2 d
  · rcases List.mem_append.mp hχ with hL | hR
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
    · obtain ⟨hmem, hne⟩ := mem_removeFormula_iff.mp hR
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (mem_removeFormula_iff.mpr ⟨hmem', hne⟩))
  · rcases List.mem_append.mp hχ with hL | hR
    · exact hlc.1 χ (List.mem_append_left _ hL)
    · obtain ⟨hmem, hne⟩ := mem_removeFormula_iff.mp hR
      exact hlc.1 χ (List.mem_append_right _
        (mem_removeFormula_iff.mpr ⟨List.mem_cons_of_mem _ hmem, hne⟩))

theorem lkSeq_swap_ante_head {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {φ : Formula R} {Γ₁ Γ₂ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ c h (φ :: (Γ₁ ++ Γ₂)) Δ) :
    LKSeqAt R ExtraAx allowRingQ c (h + 1) (Γ₁ ++ (φ :: Γ₂)) Δ := by
  have hlc := d.isLC hValid
  refine .struct (fun χ hχ ↦ ?_) (fun χ hχ ↦ hχ) (fun χ hχ ↦ ?_) hlc.2 d
  · rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_append.mp hχ' with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
  · rcases List.mem_append.mp hχ with hL | hR
    · exact hlc.1 χ (List.mem_cons_of_mem _ (List.mem_append_left _ hL))
    · rcases List.mem_cons.mp hR with rfl | hR'
      · exact hlc.1 _ List.mem_cons_self
      · exact hlc.1 χ (List.mem_cons_of_mem _ (List.mem_append_right _ hR'))

end Papers.arxiv_2105_07531
