module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "A Framework for
   Intuitionistic Grammar Logics", arXiv:2110.00798, https://arxiv.org/abs/2110.00798
   (2021). Original paper copyright (c) 2021 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2110_00798.Soundness

/-!
# Canonical Model, Existence Lemma, Necessity Lemma, and Containment Lemma

Section 3 canonical model construction for Tim S. Lyon, *A Framework for Intuitionistic Grammar
Logics* (`arXiv:2110.00798`, `body-2.tex`):

- Canonical world carrier `CanonicalWorld` ($W^C$), inclusion order $\le^C$, canonical
  accessibility family `canonicalRel` ($R_x^C$), canonical persistent valuation `canonicalVal`
  ($V^C$), and non-emptiness (`CanonicalWorld.instNonempty`).
- Existence Lemma (`\label{lem:existence-lemma}`): `CanonicalWorld.dia_mem_iff`.
- Necessity Lemma (`\label{lem:necessity-lemma}`): `CanonicalWorld.box_mem_iff`.
- Containment Lemma (`\label{lem:containment-lemma}`): `instIsBiRelationalCanonicalRel`
  (frame conditions (F1)–(F3)) and `CanonicalWorld.satisfiesAxioms` (all seriality axioms
  $\mathrm{D}_x$ and intuitionistic path axioms $\mathrm{IPA}$ in $\mathcal{A}$).

## Main declarations

- `CanonicalWorld`, `CanonicalWorld.left`, `CanonicalWorld.right`, `CanonicalWorld.saturated`,
  `CanonicalWorld.ext`, `CanonicalWorld.instPartialOrder`, `CanonicalWorld.instNonempty`.
- `canonicalRel`, `mem_canonicalRel_iff`, `canonicalVal`, `mem_canonicalVal_iff`.
- `CanonicalWorld.dia_mem_iff`, `CanonicalWorld.box_mem_iff`,
  `instIsBiRelationalCanonicalRel`, `CanonicalWorld.satisfiesAxioms`.

## Source correspondence

- `body-2.tex` (`\label{def:canonical-model}`, lines 57–71):
  `CanonicalWorld`, `CanonicalWorld.instPartialOrder`, `canonicalRel`, `canonicalVal`.
- `body-2.tex` (`\label{lem:existence-lemma}`, lines 75–77):
  `CanonicalWorld.dia_mem_iff`.
- `body-2.tex` (`\label{lem:necessity-lemma}`, lines 89–91):
  `CanonicalWorld.box_mem_iff`.
- `body-2.tex` (`\label{lem:containment-lemma}`, lines 103–118):
  `CanonicalWorld.instNonempty`, `instIsBiRelationalCanonicalRel`,
  `CanonicalWorld.satisfiesAxioms`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2110_00798

/-! ### Canonical Worlds, Accessibility Relations, and Valuation -/

/-- Canonical worlds $W^C$ for $\mathsf{HIK_m}(\Sigma, \mathcal{A})$, defined as the subtype of
$\mathsf{IK_m}(\Sigma, \mathcal{A})$-saturated pairs of formula sets. -/
def CanonicalWorld (α : Type u) [Converse α] (P : Type v) (𝒜 : Set (GrammarAxiom α)) :
    Type (max u v) :=
  {p : Set (GrammarFormula α P) × Set (GrammarFormula α P) //
    GrammarFormula.SaturatedPair 𝒜 p.1 p.2}

namespace CanonicalWorld

section Basic
variable {α : Type u} [Converse α] {P : Type v} {𝒜 : Set (GrammarAxiom α)}

/-- Constructor for `CanonicalWorld α P 𝒜` from a saturated pair `(Γ, Δ)`. -/
def mk (Γ Δ : Set (GrammarFormula α P)) (h : GrammarFormula.SaturatedPair 𝒜 Γ Δ) :
    CanonicalWorld α P 𝒜 :=
  ⟨(Γ, Δ), h⟩

/-- Left formula component of a canonical world $w = (\mathscr{A}, \mathscr{B}) \in W^C$. -/
def left (w : CanonicalWorld α P 𝒜) : Set (GrammarFormula α P) := w.1.1

/-- Definitional unfolding of `CanonicalWorld.left`. -/
lemma left_def (w : CanonicalWorld α P 𝒜) : w.left = w.1.1 := rfl

/-- Left component of `CanonicalWorld.mk Γ Δ h` is `Γ`. -/
@[simp, grind =] lemma left_mk (Γ Δ : Set (GrammarFormula α P))
    (h : GrammarFormula.SaturatedPair 𝒜 Γ Δ) : (mk Γ Δ h).left = Γ := rfl

/-- Right formula component of a canonical world $w = (\mathscr{A}, \mathscr{B}) \in W^C$. -/
def right (w : CanonicalWorld α P 𝒜) : Set (GrammarFormula α P) := w.1.2

/-- Definitional unfolding of `CanonicalWorld.right`. -/
lemma right_def (w : CanonicalWorld α P 𝒜) : w.right = w.1.2 := rfl

/-- Right component of `CanonicalWorld.mk Γ Δ h` is `Δ`. -/
@[simp, grind =] lemma right_mk (Γ Δ : Set (GrammarFormula α P))
    (h : GrammarFormula.SaturatedPair 𝒜 Γ Δ) : (mk Γ Δ h).right = Δ := rfl

/-- Saturation property bundled in a canonical world. -/
theorem saturated (w : CanonicalWorld α P 𝒜) :
    GrammarFormula.SaturatedPair 𝒜 w.left w.right := w.2

/-- In a canonical world, `φ ∈ w.right` is equivalent to `φ ∉ w.left`. -/
theorem mem_right_iff_not_mem_left (w : CanonicalWorld α P 𝒜) {φ : GrammarFormula α P} :
    φ ∈ w.right ↔ φ ∉ w.left :=
  ⟨fun hR hL ↦ (w.saturated.mem_left_iff_not_mem_right.mp hL) hR,
    fun hnL ↦ (w.saturated.mem_or_mem φ).resolve_left hnL⟩

/-- Inclusion partial order $\le^C$ on `CanonicalWorld α P 𝒜`, defined by `w.left ⊆ u.left`. -/
instance instPartialOrder : PartialOrder (CanonicalWorld α P 𝒜) where
  le w u := w.left ⊆ u.left
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm w u hwu huw := by
    apply Subtype.ext
    apply Prod.ext
    · exact Set.Subset.antisymm hwu huw
    · ext φ
      have hleft : w.left = u.left := Set.Subset.antisymm hwu huw
      change φ ∈ w.right ↔ φ ∈ u.right
      rw [w.mem_right_iff_not_mem_left, u.mem_right_iff_not_mem_left, hleft]

/-- Characterization of $\le^C$ on canonical worlds as inclusion of left formula sets. -/
@[simp, grind =] lemma le_iff {w u : CanonicalWorld α P 𝒜} : w ≤ u ↔ w.left ⊆ u.left := Iff.rfl

/-- Extensionality of canonical worlds via equality of their left formula sets. -/
@[ext] theorem ext {w u : CanonicalWorld α P 𝒜} (h : w.left = u.left) : w = u :=
  le_antisymm (le_iff.mpr (le_of_eq h)) (le_iff.mpr (le_of_eq h.symm))

/-- Non-emptiness of $W^C$ for every alphabet `α`, atom type `P`, and axiom set `𝒜`. -/
noncomputable instance instNonempty : Nonempty (CanonicalWorld α P 𝒜) := by
  classical
  let h := GrammarFormula.exists_saturatedPair (α := α) (P := P) 𝒜
  exact ⟨mk h.choose h.choose_spec.choose h.choose_spec.choose_spec⟩

end Basic

end CanonicalWorld

section CanonicalStructure
variable (α : Type u) [Converse α] (P : Type v) (𝒜 : Set (GrammarAxiom α))

/-- Canonical accessibility family $R_x^C$ on $W^C$: $w R_x^C u$ iff for every $A$,
$[x]A \in w.\mathrm{left} \implies A \in u.\mathrm{left}$ and
$A \in u.\mathrm{left} \implies \langle x \rangle A \in w.\mathrm{left}$. -/
def canonicalRel (x : α) : SetRel (CanonicalWorld α P 𝒜) (CanonicalWorld α P 𝒜) :=
  {p | (∀ φ : GrammarFormula α P, .box x φ ∈ p.1.left → φ ∈ p.2.left) ∧
       (∀ φ : GrammarFormula α P, φ ∈ p.2.left → .dia x φ ∈ p.1.left)}

/-- Definitional characterization of `(w, u) ∈ canonicalRel α P 𝒜 x`. -/
@[simp, grind =] lemma mem_canonicalRel_iff {x : α} {w u : CanonicalWorld α P 𝒜} :
    (w, u) ∈ canonicalRel α P 𝒜 x ↔
      (∀ φ : GrammarFormula α P, .box x φ ∈ w.left → φ ∈ u.left) ∧
      (∀ φ : GrammarFormula α P, φ ∈ u.left → .dia x φ ∈ w.left) := Iff.rfl

/-- Canonical persistent valuation $V^C(p) := \{w \in W^C \mid p \in w.\mathrm{left}\}$. -/
def canonicalVal (p : P) : UpperSet (CanonicalWorld α P 𝒜) where
  carrier := {w | .var p ∈ w.left}
  upper' _ _ hwu hw := (CanonicalWorld.le_iff.mp hwu) hw

/-- Membership in `canonicalVal α P 𝒜 p` is membership of `.var p` in `w.left`. -/
@[simp, grind =] lemma mem_canonicalVal_iff (p : P) (w : CanonicalWorld α P 𝒜) :
    w ∈ canonicalVal α P 𝒜 p ↔ .var p ∈ w.left := Iff.rfl

end CanonicalStructure

/-! ### Helper Lemmas on Saturated Lists and Consistent Extensions -/

namespace CanonicalWorld

section Helpers
variable {α : Type u} [Converse α] {P : Type v} {𝒜 : Set (GrammarAxiom α)}

private lemma conjList_mem_left (w : CanonicalWorld α P 𝒜)
    {L : List (GrammarFormula α P)} (hL : ∀ φ ∈ L, φ ∈ w.left) :
    GrammarFormula.conjList L ∈ w.left := by
  induction L with
  | nil => exact w.saturated.theorem_mem GrammarFormula.Theorem.top
  | cons φ rest ih =>
    have hφ : φ ∈ w.left := hL φ List.mem_cons_self
    have hrest : GrammarFormula.conjList rest ∈ w.left :=
      ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ)
    cases rest with
    | nil => exact hφ
    | cons ψ tl => exact w.saturated.and_mem_iff.mpr ⟨hφ, hrest⟩

private lemma disjList_mem_right (w : CanonicalWorld α P 𝒜)
    {M : List (GrammarFormula α P)} (hM : ∀ φ ∈ M, φ ∈ w.right) :
    GrammarFormula.disjList M ∈ w.right := by
  rw [w.mem_right_iff_not_mem_left]
  intro hmem
  induction M with
  | nil => exact w.saturated.not_bot_mem hmem
  | cons φ rest ih =>
    cases rest with
    | nil =>
      exact (w.saturated.mem_left_iff_not_mem_right.mp hmem) (hM φ List.mem_cons_self)
    | cons ψ tl =>
      rcases w.saturated.or_mem_iff.mp hmem with hφ | hrest
      · exact (w.saturated.mem_left_iff_not_mem_right.mp hφ) (hM φ List.mem_cons_self)
      · exact ih (fun χ hχ ↦ hM χ (List.mem_cons_of_mem φ hχ)) hrest

private lemma dia_conjList_imp (x : α) (L : List (GrammarFormula α P)) :
    GrammarFormula.Theorem 𝒜
      ((GrammarFormula.dia x (GrammarFormula.conjList L)).imp
        (GrammarFormula.conjList (L.map (GrammarFormula.dia x)))) := by
  refine GrammarFormula.Theorem.imp_conjList_of_forall fun χ hχ ↦ ?_
  rcases List.mem_map.mp hχ with ⟨φ, hφ, rfl⟩
  exact GrammarFormula.Theorem.dia_imp_dia x (GrammarFormula.Theorem.conjList_imp_of_mem hφ)

private lemma split_left_union_dia (x : α) {Γ₁ Γ₂ : Set (GrammarFormula α P)}
    (L : List (GrammarFormula α P))
    (hL : ∀ ψ ∈ L, ψ ∈ Γ₁ ∨ ∃ χ ∈ Γ₂, ψ = .dia x χ) :
    ∃ (Lw Lv : List (GrammarFormula α P)),
      (∀ e ∈ Lw, e ∈ Γ₁) ∧ (∀ c ∈ Lv, c ∈ Γ₂) ∧
      GrammarFormula.Theorem 𝒜
        (((GrammarFormula.conjList Lw).and
          (GrammarFormula.conjList (Lv.map (GrammarFormula.dia x)))).imp
          (GrammarFormula.conjList L)) := by
  induction L with
  | nil =>
    refine ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    exact GrammarFormula.Theorem.imp_conjList_of_forall fun _ h ↦ False.elim (List.not_mem_nil h)
  | cons a rest ih =>
    obtain ⟨Lw, Lv, hLw, hLv, hthm⟩ := ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem a hψ)
    rcases hL a List.mem_cons_self with ha | ⟨c, hc, rfl⟩
    · refine ⟨a :: Lw, Lv, fun e he ↦ (List.mem_cons.mp he).elim (fun h ↦ h ▸ ha) (hLw e),
        hLv, GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact GrammarFormula.Theorem.imp_trans (.axC1 _ _)
          (GrammarFormula.Theorem.conjList_imp_of_mem List.mem_cons_self)
      · have hconj : GrammarFormula.Theorem 𝒜
            (((GrammarFormula.conjList (a :: Lw)).and
              (GrammarFormula.conjList (Lv.map (GrammarFormula.dia x)))).imp
             ((GrammarFormula.conjList Lw).and
              (GrammarFormula.conjList (Lv.map (GrammarFormula.dia x))))) :=
          GrammarFormula.Theorem.imp_and_iff.mpr
            ⟨GrammarFormula.Theorem.imp_trans (.axC1 _ _)
               (GrammarFormula.Theorem.imp_conjList_of_forall fun e he ↦
                 GrammarFormula.Theorem.conjList_imp_of_mem (List.mem_cons_of_mem a he)),
             .axC2 _ _⟩
        exact GrammarFormula.Theorem.imp_trans hconj
          (GrammarFormula.Theorem.imp_trans hthm
            (GrammarFormula.Theorem.conjList_imp_of_mem hrest))
    · refine ⟨Lw, c :: Lv, hLw, fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc) (hLv d),
        GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact GrammarFormula.Theorem.imp_trans (.axC2 _ _)
          (GrammarFormula.Theorem.conjList_imp_of_mem List.mem_cons_self)
      · have hconj : GrammarFormula.Theorem 𝒜
            (((GrammarFormula.conjList Lw).and
              (GrammarFormula.conjList ((c :: Lv).map (GrammarFormula.dia x)))).imp
             ((GrammarFormula.conjList Lw).and
              (GrammarFormula.conjList (Lv.map (GrammarFormula.dia x))))) :=
          GrammarFormula.Theorem.imp_and_iff.mpr
            ⟨.axC1 _ _, GrammarFormula.Theorem.imp_trans (.axC2 _ _)
              (GrammarFormula.Theorem.imp_conjList_of_forall fun d hd ↦
                GrammarFormula.Theorem.conjList_imp_of_mem
                  (List.mem_cons_of_mem (GrammarFormula.dia x c) hd))⟩
        exact GrammarFormula.Theorem.imp_trans hconj
          (GrammarFormula.Theorem.imp_trans hthm
            (GrammarFormula.Theorem.conjList_imp_of_mem hrest))

private lemma extract_box_witness_list (x : α) {Γ : Set (GrammarFormula α P)}
    (M : List (GrammarFormula α P)) (hM : ∀ ψ ∈ M, ∃ δ ∈ Γ, ψ = .box x δ) :
    ∃ Mv : List (GrammarFormula α P),
      (∀ d ∈ Mv, d ∈ Γ) ∧
      GrammarFormula.Theorem 𝒜
        ((GrammarFormula.disjList M).imp
          (GrammarFormula.disjList (Mv.map (GrammarFormula.box x)))) := by
  induction M with
  | nil =>
    exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), GrammarFormula.Theorem.imp_refl _⟩
  | cons a rest ih =>
    obtain ⟨d, hd, rfl⟩ := hM a List.mem_cons_self
    obtain ⟨Mv, hMv, hthm⟩ := ih fun ψ hψ ↦ hM ψ (List.mem_cons_of_mem _ hψ)
    refine ⟨d :: Mv, fun e he ↦ (List.mem_cons.mp he).elim (fun h ↦ h ▸ hd) (hMv e),
      GrammarFormula.Theorem.disjList_imp_of_forall fun ψ hψ ↦ ?_⟩
    rcases List.mem_cons.mp hψ with rfl | hrest
    · exact GrammarFormula.Theorem.imp_disjList_of_mem List.mem_cons_self
    · exact GrammarFormula.Theorem.imp_trans (GrammarFormula.Theorem.imp_disjList_of_mem hrest)
        (GrammarFormula.Theorem.imp_trans hthm
          (GrammarFormula.Theorem.disjList_imp_of_forall fun χ hχ ↦
            GrammarFormula.Theorem.imp_disjList_of_mem
              (List.mem_cons_of_mem (GrammarFormula.box x d) hχ)))

private lemma exists_le_rel_of_box_subset {w v : CanonicalWorld α P 𝒜} {x : α}
    (hsub : ∀ φ : GrammarFormula α P, .box x φ ∈ w.left → φ ∈ v.left) :
    ∃ u : CanonicalWorld α P 𝒜, w ≤ u ∧ (u, v) ∈ canonicalRel α P 𝒜 x := by
  let u₁ : Set (GrammarFormula α P) := w.left ∪ {ψ | ∃ χ ∈ v.left, ψ = .dia x χ}
  let u₂ : Set (GrammarFormula α P) := {ψ | ∃ δ ∈ v.right, ψ = .box x δ}
  have hcons : GrammarFormula.ConsistentPair 𝒜 u₁ u₂ := by
    rw [GrammarFormula.consistentPair_iff_forall_list]
    intro L M hL hM hthm
    obtain ⟨Lw, Lv, hLw, hLv, hLimp⟩ := split_left_union_dia x L fun ψ hψ ↦ hL ψ hψ
    obtain ⟨Mv, hMv, hMimp⟩ := extract_box_witness_list x M fun ψ hψ ↦ hM ψ hψ
    let C := GrammarFormula.conjList Lv
    let D := GrammarFormula.disjList Mv
    have hC : C ∈ v.left := conjList_mem_left v hLv
    have hD : D ∈ v.right := disjList_mem_right v hMv
    have hC_dia : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.dia x C).imp (GrammarFormula.conjList (Lv.map (GrammarFormula.dia x)))) :=
      dia_conjList_imp x Lv
    have hD_box : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.disjList (Mv.map (GrammarFormula.box x))).imp (GrammarFormula.box x D)) :=
      GrammarFormula.Theorem.box_disjList_of_disjList_box x Mv
    have hleft : GrammarFormula.Theorem 𝒜
        (((GrammarFormula.conjList Lw).and (GrammarFormula.dia x C)).imp
          (GrammarFormula.conjList L)) :=
      GrammarFormula.Theorem.imp_trans
        (GrammarFormula.Theorem.imp_and_iff.mpr
          ⟨.axC1 _ _, GrammarFormula.Theorem.imp_trans (.axC2 _ _) hC_dia⟩)
        hLimp
    have hcombined : GrammarFormula.Theorem 𝒜
        (((GrammarFormula.conjList Lw).and (GrammarFormula.dia x C)).imp
          (GrammarFormula.box x D)) :=
      GrammarFormula.Theorem.imp_trans hleft
        (GrammarFormula.Theorem.imp_trans hthm (GrammarFormula.Theorem.imp_trans hMimp hD_box))
    have ha8 : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.conjList Lw).imp (GrammarFormula.box x (C.imp D))) :=
      GrammarFormula.Theorem.imp_trans
        (GrammarFormula.Theorem.and_imp_iff.mp hcombined) (.axA8 x C D)
    have hbox_w : .box x (C.imp D) ∈ w.left :=
      w.saturated.deduct_closed ⟨Lw, hLw, ha8⟩
    have himp_v : C.imp D ∈ v.left := hsub (C.imp D) hbox_w
    have hD_v : D ∈ v.left :=
      v.saturated.deduct_closed
        (GrammarFormula.derives_mp (GrammarFormula.derives_hyp himp_v)
          (GrammarFormula.derives_hyp hC))
    exact (v.saturated.mem_left_iff_not_mem_right.mp hD_v) hD
  obtain ⟨Γ', Δ', hu₁, hu₂, hsat⟩ := hcons.exists_saturatedPair_superset
  refine ⟨mk Γ' Δ' hsat, le_iff.mpr (Set.subset_union_left.trans hu₁), ?_, ?_⟩
  · intro φ hbox
    rw [v.saturated.mem_left_iff_not_mem_right]
    intro hnot
    exact (hsat.mem_left_iff_not_mem_right.mp hbox) (hu₂ ⟨φ, hnot, rfl⟩)
  · intro φ hφ
    exact hu₁ (Or.inr ⟨φ, hφ, rfl⟩)

private lemma split_left_union_box (x : α) {Γ₁ Γ₂ : Set (GrammarFormula α P)}
    (L : List (GrammarFormula α P))
    (hL : ∀ ψ ∈ L, ψ ∈ Γ₁ ∨ .box x ψ ∈ Γ₂) :
    ∃ (Lv Lbox : List (GrammarFormula α P)),
      (∀ e ∈ Lv, e ∈ Γ₁) ∧ (∀ b ∈ Lbox, .box x b ∈ Γ₂) ∧
      GrammarFormula.Theorem 𝒜
        (((GrammarFormula.conjList Lv).and
          (GrammarFormula.conjList Lbox)).imp (GrammarFormula.conjList L)) := by
  induction L with
  | nil =>
    refine ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    exact GrammarFormula.Theorem.imp_conjList_of_forall fun _ h ↦ False.elim (List.not_mem_nil h)
  | cons a rest ih =>
    obtain ⟨Lv, Lbox, hLv, hLbox, hthm⟩ := ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem a hψ)
    rcases hL a List.mem_cons_self with ha | hbox
    · refine ⟨a :: Lv, Lbox, fun e he ↦ (List.mem_cons.mp he).elim (fun h ↦ h ▸ ha) (hLv e),
        hLbox, GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact GrammarFormula.Theorem.imp_trans (.axC1 _ _)
          (GrammarFormula.Theorem.conjList_imp_of_mem List.mem_cons_self)
      · have hconj : GrammarFormula.Theorem 𝒜
            (((GrammarFormula.conjList (a :: Lv)).and (GrammarFormula.conjList Lbox)).imp
             ((GrammarFormula.conjList Lv).and (GrammarFormula.conjList Lbox))) :=
          GrammarFormula.Theorem.imp_and_iff.mpr
            ⟨GrammarFormula.Theorem.imp_trans (.axC1 _ _)
               (GrammarFormula.Theorem.imp_conjList_of_forall fun e he ↦
                 GrammarFormula.Theorem.conjList_imp_of_mem (List.mem_cons_of_mem a he)),
             .axC2 _ _⟩
        exact GrammarFormula.Theorem.imp_trans hconj
          (GrammarFormula.Theorem.imp_trans hthm
            (GrammarFormula.Theorem.conjList_imp_of_mem hrest))
    · refine ⟨Lv, a :: Lbox, hLv,
        fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hbox) (hLbox b),
        GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact GrammarFormula.Theorem.imp_trans (.axC2 _ _)
          (GrammarFormula.Theorem.conjList_imp_of_mem List.mem_cons_self)
      · have hconj : GrammarFormula.Theorem 𝒜
            (((GrammarFormula.conjList Lv).and (GrammarFormula.conjList (a :: Lbox))).imp
             ((GrammarFormula.conjList Lv).and (GrammarFormula.conjList Lbox))) :=
          GrammarFormula.Theorem.imp_and_iff.mpr
            ⟨.axC1 _ _, GrammarFormula.Theorem.imp_trans (.axC2 _ _)
              (GrammarFormula.Theorem.imp_conjList_of_forall fun b hb ↦
                GrammarFormula.Theorem.conjList_imp_of_mem (List.mem_cons_of_mem a hb))⟩
        exact GrammarFormula.Theorem.imp_trans hconj
          (GrammarFormula.Theorem.imp_trans hthm
            (GrammarFormula.Theorem.conjList_imp_of_mem hrest))

end Helpers

/-! ### Existence Lemma and Necessity Lemma -/

section ExistenceAndNecessity
variable {α : Type u} [Converse α] {P : Type v} {𝒜 : Set (GrammarAxiom α)}

/-- Existence Lemma (`\label{lem:existence-lemma}`): in the canonical model,
`⟨x⟩φ ∈ w.left` if and only if there exists `u ∈ W^C` with `w R_x^C u` and `φ ∈ u.left`. -/
theorem dia_mem_iff (w : CanonicalWorld α P 𝒜) (x : α) (φ : GrammarFormula α P) :
    .dia x φ ∈ w.left ↔
      ∃ u : CanonicalWorld α P 𝒜, (w, u) ∈ canonicalRel α P 𝒜 x ∧ φ ∈ u.left := by
  refine ⟨fun hdia ↦ ?_, fun ⟨u, hrel, hu⟩ ↦ hrel.2 φ hu⟩
  let u₁ : Set (GrammarFormula α P) := insert φ {ψ | .box x ψ ∈ w.left}
  let u₂ : Set (GrammarFormula α P) := {χ | .dia x χ ∉ w.left}
  have hcons : GrammarFormula.ConsistentPair 𝒜 u₁ u₂ := by
    classical
    rw [GrammarFormula.consistentPair_iff_forall_list]
    intro L M hL hM hthm
    let Lbox := L.filter (· ≠ φ)
    have hLbox_mem : ∀ ψ ∈ Lbox, .box x ψ ∈ w.left := fun ψ hψ ↦ by
      obtain ⟨hmL, hne⟩ := List.mem_filter.mp hψ
      exact (Set.mem_insert_iff.mp (hL ψ hmL)).resolve_left (by simpa using hne)
    have hL_imp : GrammarFormula.Theorem 𝒜
        ((φ.and (GrammarFormula.conjList Lbox)).imp (GrammarFormula.conjList L)) := by
      refine GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_
      by_cases hψφ : ψ = φ
      · subst hψφ; exact .axC1 _ _
      · have hm : ψ ∈ Lbox := List.mem_filter.mpr ⟨hψ, by simpa using hψφ⟩
        exact GrammarFormula.Theorem.imp_trans (.axC2 _ _)
          (GrammarFormula.Theorem.conjList_imp_of_mem hm)
    have hM_right : ∀ χ ∈ M, .dia x χ ∈ w.right := fun χ hχ ↦
      w.mem_right_iff_not_mem_left.mpr (hM χ hχ)
    have himp : GrammarFormula.Theorem 𝒜
        (((GrammarFormula.conjList Lbox).and φ).imp (GrammarFormula.disjList M)) :=
      GrammarFormula.Theorem.imp_trans
        (GrammarFormula.Theorem.imp_and_iff.mpr ⟨.axC2 _ _, .axC1 _ _⟩)
        (GrammarFormula.Theorem.imp_trans hL_imp hthm)
    have hdia_imp : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.dia x ((GrammarFormula.conjList Lbox).and φ)).imp
          (GrammarFormula.dia x (GrammarFormula.disjList M))) :=
      GrammarFormula.Theorem.dia_imp_dia x himp
    have ha5 : GrammarFormula.Theorem 𝒜
        (((GrammarFormula.box x (GrammarFormula.conjList Lbox)).and (GrammarFormula.dia x φ)).imp
          (GrammarFormula.dia x (GrammarFormula.disjList M))) :=
      GrammarFormula.Theorem.imp_trans (.axA5 x (GrammarFormula.conjList Lbox) φ) hdia_imp
    have hbox_L : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.conjList (Lbox.map (GrammarFormula.box x))).imp
          (GrammarFormula.box x (GrammarFormula.conjList Lbox))) :=
      (GrammarFormula.Theorem.box_conjList x Lbox).and_elim_right
    have hdia_M : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.dia x (GrammarFormula.disjList M)).imp
          (GrammarFormula.disjList (M.map (GrammarFormula.dia x)))) :=
      (GrammarFormula.Theorem.dia_disjList x M).and_elim_left
    have hfin : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.conjList
            (GrammarFormula.dia x φ :: Lbox.map (GrammarFormula.box x))).imp
          (GrammarFormula.disjList (M.map (GrammarFormula.dia x)))) := by
      have hpre : GrammarFormula.Theorem 𝒜
          ((GrammarFormula.conjList
              (GrammarFormula.dia x φ :: Lbox.map (GrammarFormula.box x))).imp
            ((GrammarFormula.box x (GrammarFormula.conjList Lbox)).and
              (GrammarFormula.dia x φ))) :=
        GrammarFormula.Theorem.imp_and_iff.mpr
          ⟨GrammarFormula.Theorem.imp_trans
             (GrammarFormula.Theorem.imp_conjList_of_forall fun ψ hψ ↦
               GrammarFormula.Theorem.conjList_imp_of_mem (List.mem_cons_of_mem _ hψ))
             hbox_L,
           GrammarFormula.Theorem.conjList_imp_of_mem List.mem_cons_self⟩
      exact GrammarFormula.Theorem.imp_trans hpre (GrammarFormula.Theorem.imp_trans ha5 hdia_M)
    refine (GrammarFormula.consistentPair_iff_forall_list.mp w.saturated.consistent)
      (GrammarFormula.dia x φ :: Lbox.map (GrammarFormula.box x))
      (M.map (GrammarFormula.dia x)) ?_ ?_ hfin
    · intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact hdia
      · rcases List.mem_map.mp hrest with ⟨χ, hχ, rfl⟩
        exact hLbox_mem χ hχ
    · intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      exact hM_right χ hχ
  obtain ⟨Γ', Δ', hu₁, hu₂, hsat⟩ := hcons.exists_saturatedPair_superset
  refine ⟨mk Γ' Δ' hsat, ⟨?_, ?_⟩, hu₁ (Set.mem_insert φ _)⟩
  · intro ψ hbox
    exact hu₁ (Set.mem_insert_of_mem φ hbox)
  · intro χ hχ
    by_contra hnot
    exact (hsat.mem_left_iff_not_mem_right.mp hχ) (hu₂ hnot)

/-- Necessity Lemma (`\label{lem:necessity-lemma}`): in the canonical model,
`[x]φ ∈ w.left` if and only if for all `u, v ∈ W^C` with `w ≤ u` and `u R_x^C v`,
`φ ∈ v.left`. -/
theorem box_mem_iff (w : CanonicalWorld α P 𝒜) (x : α) (φ : GrammarFormula α P) :
    .box x φ ∈ w.left ↔
      ∀ u v : CanonicalWorld α P 𝒜, w ≤ u → (u, v) ∈ canonicalRel α P 𝒜 x → φ ∈ v.left := by
  refine ⟨fun hbox u v hwu huv ↦ huv.1 φ ((le_iff.mp hwu) hbox), fun h ↦ ?_⟩
  by_contra hnot
  let v₁ : Set (GrammarFormula α P) := {ψ | .box x ψ ∈ w.left}
  let v₂ : Set (GrammarFormula α P) := {φ}
  have hvcons : GrammarFormula.ConsistentPair 𝒜 v₁ v₂ := by
    rw [GrammarFormula.consistentPair_iff_forall_list]
    intro L M hL hM hthm
    have hM_imp : GrammarFormula.Theorem 𝒜 ((GrammarFormula.disjList M).imp φ) :=
      GrammarFormula.Theorem.disjList_imp_of_forall fun ψ hψ ↦ by
        rw [Set.mem_singleton_iff.mp (hM ψ hψ)]
        exact GrammarFormula.Theorem.imp_refl φ
    have hL_imp : GrammarFormula.Theorem 𝒜 ((GrammarFormula.conjList L).imp φ) :=
      GrammarFormula.Theorem.imp_trans hthm hM_imp
    have hbox_imp : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.box x (GrammarFormula.conjList L)).imp (GrammarFormula.box x φ)) :=
      GrammarFormula.Theorem.box_imp_box x hL_imp
    have hfin : GrammarFormula.Theorem 𝒜
        ((GrammarFormula.conjList (L.map (GrammarFormula.box x))).imp
          (GrammarFormula.disjList [GrammarFormula.box x φ])) :=
      GrammarFormula.Theorem.imp_trans
        (GrammarFormula.Theorem.box_conjList x L).and_elim_right hbox_imp
    refine (GrammarFormula.consistentPair_iff_forall_list.mp w.saturated.consistent)
      (L.map (GrammarFormula.box x)) [GrammarFormula.box x φ] ?_ ?_ hfin
    · intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      exact hL χ hχ
    · intro ψ hψ
      rw [List.mem_singleton.mp hψ]
      exact w.mem_right_iff_not_mem_left.mpr hnot
  obtain ⟨Γ₂, Δ₂, hv₁, hv₂, hsat₂⟩ := hvcons.exists_saturatedPair_superset
  let v : CanonicalWorld α P 𝒜 := mk Γ₂ Δ₂ hsat₂
  obtain ⟨u, hwu, huv⟩ := exists_le_rel_of_box_subset (w := w) (v := v) (x := x) fun ψ hψ ↦ hv₁ hψ
  exact (v.saturated.mem_left_iff_not_mem_right.mp (h u v hwu huv)) (hv₂ (Set.mem_singleton φ))

end ExistenceAndNecessity

end CanonicalWorld

/-! ### Containment Lemma: Bi-Relationality and Extension Frame Conditions -/

section Containment
variable {α : Type u} [Converse α] {P : Type v} {𝒜 : Set (GrammarAxiom α)}

/-- The canonical accessibility family `canonicalRel α P 𝒜` satisfies (F1), (F2), and (F3)
(`IsBiRelational`). -/
instance instIsBiRelationalCanonicalRel :
    IsBiRelational (canonicalRel α P 𝒜) where
  f1 {x w v v'} hwv hvv' :=
    CanonicalWorld.exists_le_rel_of_box_subset fun ψ hbox ↦
      (CanonicalWorld.le_iff.mp hvv') (hwv.1 ψ hbox)
  f2 {x w w' v} hww' hwv := by
    let v'₁ : Set (GrammarFormula α P) := v.left ∪ {ψ | .box x ψ ∈ w'.left}
    let v'₂ : Set (GrammarFormula α P) := {χ | .dia x χ ∈ w'.right}
    have hcons : GrammarFormula.ConsistentPair 𝒜 v'₁ v'₂ := by
      rw [GrammarFormula.consistentPair_iff_forall_list]
      intro L M hL hM hthm
      obtain ⟨Lv, Lbox, hLv, hLbox, hLimp⟩ :=
        CanonicalWorld.split_left_union_box x L fun ψ hψ ↦ hL ψ hψ
      let E := GrammarFormula.conjList Lv
      let B := GrammarFormula.conjList Lbox
      let D := GrammarFormula.disjList M
      have hE_v : E ∈ v.left := CanonicalWorld.conjList_mem_left v hLv
      have hE_dia_w' : .dia x E ∈ w'.left := (CanonicalWorld.le_iff.mp hww') (hwv.2 E hE_v)
      have hB_box_w' : .box x B ∈ w'.left := by
        refine w'.saturated.deduct_closed
          ⟨Lbox.map (GrammarFormula.box x), ?_,
            (GrammarFormula.Theorem.box_conjList x Lbox).and_elim_right⟩
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨b, hb, rfl⟩
        exact hLbox b hb
      have himp_EBD : GrammarFormula.Theorem 𝒜 (E.imp (B.imp D)) :=
        GrammarFormula.Theorem.and_imp_iff.mp
          (GrammarFormula.Theorem.imp_trans hLimp hthm)
      have ha4_a9 : GrammarFormula.Theorem 𝒜
          ((GrammarFormula.dia x E).imp
            ((GrammarFormula.box x B).imp (GrammarFormula.dia x D))) :=
        GrammarFormula.Theorem.imp_trans
          (GrammarFormula.Theorem.dia_imp_dia x himp_EBD) (.axA9 x B D)
      have hdiaD : .dia x D ∈ w'.left :=
        w'.saturated.deduct_closed
          (GrammarFormula.derives_mp
            (GrammarFormula.derives_mp (GrammarFormula.derives_of_theorem ha4_a9)
              (GrammarFormula.derives_hyp hE_dia_w'))
            (GrammarFormula.derives_hyp hB_box_w'))
      have hdisj_dia : GrammarFormula.disjList (M.map (GrammarFormula.dia x)) ∈ w'.left :=
        w'.saturated.deduct_closed
          (GrammarFormula.derives_mp
            (GrammarFormula.derives_of_theorem
              (GrammarFormula.Theorem.dia_disjList x M).and_elim_left)
            (GrammarFormula.derives_hyp hdiaD))
      refine (GrammarFormula.consistentPair_iff_forall_list.mp w'.saturated.consistent)
        [GrammarFormula.disjList (M.map (GrammarFormula.dia x))]
        (M.map (GrammarFormula.dia x)) ?_ ?_ (GrammarFormula.Theorem.imp_refl _)
      · intro ψ hψ
        rw [List.mem_singleton.mp hψ]
        exact hdisj_dia
      · intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
        exact hM χ hχ
    obtain ⟨Γ', Δ', hv'₁, hv'₂, hsat'⟩ := hcons.exists_saturatedPair_superset
    refine ⟨CanonicalWorld.mk Γ' Δ' hsat', ⟨?_, ?_⟩,
      CanonicalWorld.le_iff.mpr (Set.subset_union_left.trans hv'₁)⟩
    · intro ψ hbox
      exact hv'₁ (Or.inr hbox)
    · intro χ hχ
      by_contra hnot
      have hχ_right : .dia x χ ∈ w'.right := w'.mem_right_iff_not_mem_left.mpr hnot
      exact (hsat'.mem_left_iff_not_mem_right.mp hχ) (hv'₂ hχ_right)
  f3 {x w u} := by
    suffices hdir : ∀ {y : α} {a b : CanonicalWorld α P 𝒜},
        (a, b) ∈ canonicalRel α P 𝒜 y →
        (b, a) ∈ canonicalRel α P 𝒜 (Converse.conv y) by
      refine ⟨fun h ↦ hdir h, fun h ↦ ?_⟩
      simpa only [Converse.conv_conv] using hdir h
    intro y a b hab
    refine ⟨fun φ hbox ↦ ?_, fun φ hφ ↦ ?_⟩
    · have hdia : .dia y (.box (Converse.conv y) φ) ∈ a.left := hab.2 _ hbox
      exact a.saturated.deduct_closed
        (GrammarFormula.derives_mp
          (GrammarFormula.derives_of_theorem
            (GrammarFormula.Theorem.axA7 y φ).and_elim_right)
          (GrammarFormula.derives_hyp hdia))
    · have hbox : .box y (.dia (Converse.conv y) φ) ∈ a.left :=
        a.saturated.deduct_closed
          (GrammarFormula.derives_mp
            (GrammarFormula.derives_of_theorem
              (GrammarFormula.Theorem.axA7 y φ).and_elim_left)
            (GrammarFormula.derives_hyp hφ))
      exact hab.1 _ hbox

namespace CanonicalWorld

/-- Multi-step relational chains along `canonicalRel α P 𝒜` transport `boxSeq` forward and
`diaSeq` backward. -/
theorem relChain_spec {xs : List α} {w u : CanonicalWorld α P 𝒜}
    (hchain : SetRel.RelChain (canonicalRel α P 𝒜) xs w u) :
    (∀ φ : GrammarFormula α P, GrammarFormula.boxSeq xs φ ∈ w.left → φ ∈ u.left) ∧
    (∀ φ : GrammarFormula α P, φ ∈ u.left → GrammarFormula.diaSeq xs φ ∈ w.left) := by
  induction xs generalizing w with
  | nil =>
    rw [SetRel.relChain_nil] at hchain
    subst hchain
    exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | cons y ys ih =>
    rcases (SetRel.relChain_cons (canonicalRel α P 𝒜) y ys w u).mp hchain with ⟨v, hwv, hvu⟩
    obtain ⟨hih₁, hih₂⟩ := ih hvu
    exact ⟨fun φ hbox ↦ hih₁ φ (hwv.1 _ hbox), fun φ hφ ↦ hwv.2 _ (hih₂ φ hφ)⟩

/-- Containment Lemma (`\label{lem:containment-lemma}`): the canonical model satisfies all
seriality and intuitionistic path axiom frame conditions for `𝒜`. -/
theorem satisfiesAxioms :
    GrammarAxiom.SatisfiesAxioms 𝒜 (canonicalRel α P 𝒜) := by
  intro ax hax
  cases ax with
  | serial x =>
    intro w
    have hbox_top : .box x (GrammarFormula.top : GrammarFormula α P) ∈ w.left :=
      w.saturated.theorem_mem (GrammarFormula.Theorem.box_top x)
    have hdia_top : .dia x (GrammarFormula.top : GrammarFormula α P) ∈ w.left :=
      w.saturated.deduct_closed
        (GrammarFormula.derives_mp
          (GrammarFormula.derives_of_theorem
            (.axExt hax (GrammarFormula.top : GrammarFormula α P)))
          (GrammarFormula.derives_hyp hbox_top))
    obtain ⟨u, hwu, _⟩ := (dia_mem_iff w x GrammarFormula.top).mp hdia_top
    exact ⟨u, hwu⟩
  | ipa xs x =>
    intro w u hchain
    obtain ⟨hstep_box, hstep_dia⟩ := relChain_spec hchain
    refine ⟨fun φ hbox ↦ ?_, fun φ hφ ↦ ?_⟩
    · have hboxSeq : GrammarFormula.boxSeq xs φ ∈ w.left :=
        w.saturated.deduct_closed
          (GrammarFormula.derives_mp
            (GrammarFormula.derives_of_theorem
              (GrammarFormula.Theorem.axExt hax φ).and_elim_right)
            (GrammarFormula.derives_hyp hbox))
      exact hstep_box φ hboxSeq
    · have hdiaSeq : GrammarFormula.diaSeq xs φ ∈ w.left := hstep_dia φ hφ
      exact w.saturated.deduct_closed
        (GrammarFormula.derives_mp
          (GrammarFormula.derives_of_theorem
            (GrammarFormula.Theorem.axExt hax φ).and_elim_left)
          (GrammarFormula.derives_hyp hdiaSeq))

end CanonicalWorld

end Containment

end Papers.arxiv_2110_00798
