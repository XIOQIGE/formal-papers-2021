module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Section4Formulas
public import Papers.arxiv_2109_10333.PrenexConvert

/-!
# Concrete Prenex Encodings of `φ_C(q)` and `φ_{Col}`

This module defines the Section 4 formulas `phiClique` (`φ_C(q)`, `vimeta.tex:865-869`) and
`phiThreeCol` (`φ_{Col}`, `vimeta.tex:918-921`), together with their concrete `PrenexMSO`
encodings `phiCliquePrenex` and `phiThreeColPrenex`, quantifier counts, and exact semantic
equivalences on arbitrary nonempty graphs.

## Main definitions

* `phiClique`, `phiThreeCol`: FO/MSO formulas for `q`-Clique and 3-Coloring on `H(G)`.
* `phiWTemplate`, `phiAdjTemplate`, `phiCliquePrenex`, `phiThreeColPrenex`: concrete `PrenexMSO`
  encodings with `O(q)` FO quantifiers and `O(1)` MSO quantifiers respectively.

## Main results

* `phiCliquePrenex_isFO_and_foCount`: `(phiCliquePrenex q).isFO = true` with `O(q)` quantifiers.
* `models_phiThreeColPrenex_iff`: exact semantic equivalence of `phiThreeColPrenex` on nonempty
  graphs.
* `models_phiCliquePrenex_of_two_le`: exact semantic equivalence of `phiCliquePrenex q` for
  `2 ≤ q` on nonempty graphs.
-/

public section

namespace Papers.arxiv_2109_10333

open MSOFormula PrenexMSO Triplet


/-- Shifted-binder copy of `phiThreeCol` (`forallV 2 (forallV 3 ...)`), avoiding capture of
`MSOFormula.top`'s dummy constant `0` during prenex conversion. -/
@[expose] def phiThreeColShifted : MSOFormula :=
  existsS 0
    (existsS 1
      (existsS 2
        (forallV 2
          (forallV 3
            (MSOFormula.and
              (or (mem (.var 2) (.var 0))
                (or (mem (.var 2) (.var 1)) (mem (.var 2) (.var 2))))
              (imp (phiAdj (.var 2) (.var 3) 10)
                (MSOFormula.and (imp (mem (.var 2) (.var 0)) (neg (mem (.var 3) (.var 0))))
                  (MSOFormula.and (imp (mem (.var 2) (.var 1)) (neg (mem (.var 3) (.var 1))))
                    (imp (mem (.var 2) (.var 2)) (neg (mem (.var 3) (.var 2))))))))))))

/-- Fixed prenex MSO sentence equivalent to `phiThreeCol` on all nonempty graphs. -/
@[expose] def phiThreeColPrenex : PrenexMSO :=
  (toPrenexFresh phiThreeColShifted 1000).1

/-- Fixed FO prenex template for `phiW (.const 0) 2` (free vertex constant `0`, binders `< 10`,
allocated fresh indices starting at `10`). -/
@[expose] def phiWTemplate : PrenexMSO :=
  (toPrenexFresh (phiW (.const 0) 2) 10).1

/-- Upper bound on all indices used by `phiWTemplate`. -/
@[expose] def phiWTemplateBound : ℕ :=
  (toPrenexFresh (phiW (.const 0) 2) 10).2

/-- Fixed FO prenex template for `phiAdj (.const 0) (.const 1) 10` (free vertex constants `0, 1`,
binders `< 400`, allocated fresh indices starting at `400`). -/
@[expose] def phiAdjTemplate : PrenexMSO :=
  (toPrenexFresh (phiAdj (.const 0) (.const 1) 10) 400).1

/-- Upper bound on all indices used by `phiAdjTemplate`. -/
@[expose] def phiAdjTemplateBound : ℕ :=
  (toPrenexFresh (phiAdj (.const 0) (.const 1) 10) 400).2

/-- Renaming function placing `phiWTemplate`'s `i`-th copy at disjoint indices `≥ q + 2`. -/
@[expose] def shiftW (q i idx : ℕ) : ℕ :=
  if idx == 0 then i else q + 2 + phiWTemplateBound * i + idx

/-- Renaming function placing `phiAdjTemplate` on constants `q, q + 1` at disjoint indices
`≥ q + 2 + phiWTemplateBound * (q + 1)`. -/
@[expose] def shiftAdj (q idx : ℕ) : ℕ :=
  if idx == 0 then q else if idx == 1 then q + 1 else q + 2 + phiWTemplateBound * (q + 1) + idx

theorem shiftW_eq (q i idx : ℕ) :
    shiftW q i idx = if idx == 0 then i else q + 2 + phiWTemplateBound * i + idx := rfl

theorem shiftAdj_eq (q idx : ℕ) :
    shiftAdj q idx =
      if idx == 0 then q else if idx == 1 then q + 1
      else q + 2 + phiWTemplateBound * (q + 1) + idx := rfl

/-- Executable RPN conjunction of a list of RPN token lists (using `⟨1, 0, 0⟩ ∨ ¬⟨1, 0, 0⟩` for
empty list). -/
@[expose] def rpnConj : List (List QFreeToken) → List QFreeToken
  | [] => [⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨4, 0, 0⟩, ⟨3, 0, 0⟩]
  | [t] => t
  | t :: ts => t ++ [⟨4, 0, 0⟩] ++ rpnConj ts ++ [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]

/-- Executable RPN disjunction of two RPN token lists. -/
@[expose] def rpnOr (t₁ t₂ : List QFreeToken) : List QFreeToken :=
  t₁ ++ t₂ ++ [⟨3, 0, 0⟩]

/-- Executable RPN conjunction of two RPN token lists. -/
@[expose] def rpnAnd (t₁ t₂ : List QFreeToken) : List QFreeToken :=
  t₁ ++ [⟨4, 0, 0⟩] ++ t₂ ++ [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]

/-- Concrete `PrenexMSO` encoding of `phiClique q`, computable in polynomial time from unary `q`,
with `isFO = true` and `foCount = O(q)`. -/
@[expose] def phiCliquePrenex (q : ℕ) : PrenexMSO :=
  let qsW : List PrenexQuant :=
    (List.range q).flatMap fun i => (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers
  let qsAdj : List PrenexQuant := (renamePrenexFO (shiftAdj q) phiAdjTemplate).quantifiers
  let quants : List PrenexQuant :=
    ((List.range q).map fun i => ⟨false, false, i⟩) ++ qsW ++
      [⟨false, true, q⟩, ⟨false, true, q + 1⟩] ++ qsAdj
  let matW : List QFreeToken :=
    rpnConj ((List.range q).map fun i => (renamePrenexFO (shiftW q i) phiWTemplate).matrix)
  let matNe : List QFreeToken :=
    rpnConj ((List.range q).flatMap fun i =>
      ((List.range q).filter fun j => i < j).map fun j => [⟨1, i, j⟩, ⟨4, 0, 0⟩])
  let matNeQ : List QFreeToken :=
    rpnConj ((List.range q).map fun i => [⟨1, q, i⟩, ⟨4, 0, 0⟩])
  let matNeQ1 : List QFreeToken :=
    rpnConj ((List.range q).map fun i => [⟨1, q + 1, i⟩, ⟨4, 0, 0⟩])
  let matClause : List QFreeToken :=
    rpnOr matNeQ (rpnOr matNeQ1 (rpnOr [⟨1, q, q + 1⟩]
      (renamePrenexFO (shiftAdj q) phiAdjTemplate).matrix))
  ⟨quants, rpnAnd matW (rpnAnd matNe matClause)⟩

/-- `phiCliquePrenex q` is first-order (`isFO = true`) with `O(q)` quantifiers. -/
theorem phiCliquePrenex_isFO_and_foCount (q : ℕ) :
    (phiCliquePrenex q).isFO = true ∧
    (phiCliquePrenex q).foCount =
      q + q * phiWTemplate.quantifiers.length + 2 + phiAdjTemplate.quantifiers.length := by
  have hW_fo : ∀ x ∈ phiWTemplate.quantifiers, x.isSet = false := by
    have h := isFO_toPrenexFresh (isFO_phiW (.const 0) 2) 10
    simpa [phiWTemplate, isFO_eq_all, List.all_eq_true] using h
  have hAdj_fo : ∀ x ∈ phiAdjTemplate.quantifiers, x.isSet = false := by
    have h := isFO_toPrenexFresh (isFO_phiAdj (.const 0) (.const 1) 10) 400
    simpa [phiAdjTemplate, isFO_eq_all, List.all_eq_true] using h
  constructor
  · simp only [phiCliquePrenex, isFO_eq_all, List.all_eq_true, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, renamePrenexFO]
    rintro x (((⟨i, _, rfl⟩ | ⟨i, _, _, hmem, rfl⟩) | (rfl | rfl)) | ⟨_, hmem, rfl⟩)
    · rfl
    · simp [hW_fo _ hmem]
    · rfl
    · rfl
    · simp [hAdj_fo _ hmem]
  · simp only [phiCliquePrenex, foCount_eq_countP, List.countP_append, List.countP_map,
      List.countP_flatMap, List.countP_cons, List.countP_nil, Function.comp_def, renamePrenexFO]
    have h2 : (phiWTemplate.quantifiers.countP fun x => !x.isSet) =
        phiWTemplate.quantifiers.length := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr (fun x hx => by simp [hW_fo x hx])]
    have h3 : (phiAdjTemplate.quantifiers.countP fun x => !x.isSet) =
        phiAdjTemplate.quantifiers.length := by rw [List.countP_eq_length_filter,
        List.filter_eq_self.mpr (fun x hx => by simp [hAdj_fo x hx])]
    have h4 : (((List.range q).map fun _ => phiWTemplate.quantifiers.length).sum) =
        q * phiWTemplate.quantifiers.length := by simp [List.sum_replicate, smul_eq_mul]
    simp only [Bool.not_false, ↓reduceIte, h2, h3, h4]
    have h5 : (List.range q).countP (fun _ => true) = q := by simp
    rw [h5]

/-! ### Decidable Syntax Checkers for Constant / Binder Bounds and Closedness -/

private def allVConstsBelow (b : ℕ) : MSOFormula → Bool
  | .mem (.const c) _ => decide (c < b)
  | .mem (.var _) _ => true
  | .eq y₁ y₂ | .adj y₁ y₂ =>
    (match y₁ with | .const c => decide (c < b) | .var _ => true) &&
    (match y₂ with | .const c => decide (c < b) | .var _ => true)
  | .or φ ψ => allVConstsBelow b φ && allVConstsBelow b ψ
  | .neg φ | .existsV _ φ | .existsS _ φ => allVConstsBelow b φ

private def allSConstsBelow (b : ℕ) : MSOFormula → Bool
  | .mem _ (.const c) => decide (c < b)
  | .mem _ (.var _) | .eq _ _ | .adj _ _ => true
  | .or φ ψ => allSConstsBelow b φ && allSConstsBelow b ψ
  | .neg φ | .existsV _ φ | .existsS _ φ => allSConstsBelow b φ

private def allVBinders (p : ℕ → Bool) : MSOFormula → Bool
  | .mem _ _ | .eq _ _ | .adj _ _ => true
  | .or φ ψ => allVBinders p φ && allVBinders p ψ
  | .neg φ | .existsS _ φ => allVBinders p φ
  | .existsV j φ => p j && allVBinders p φ

private def allSBinders (p : ℕ → Bool) : MSOFormula → Bool
  | .mem _ _ | .eq _ _ | .adj _ _ => true
  | .or φ ψ => allSBinders p φ && allSBinders p ψ
  | .neg φ | .existsV _ φ => allSBinders p φ
  | .existsS j φ => p j && allSBinders p φ

private def allVBindersBelow (b : ℕ) := allVBinders (fun j => decide (j < b))
private def allSBindersBelow (b : ℕ) := allSBinders (fun j => decide (j < b))
private def allVBindersGe (b : ℕ) := allVBinders (fun j => decide (b ≤ j))

private def noFreeVars (vs ss : List ℕ) : MSOFormula → Bool
  | .mem y Y =>
    (match y with | .const _ => true | .var i => decide (i ∈ vs)) &&
    (match Y with | .const _ => true | .var j => decide (j ∈ ss))
  | .eq y₁ y₂ | .adj y₁ y₂ =>
    (match y₁ with | .const _ => true | .var i => decide (i ∈ vs)) &&
    (match y₂ with | .const _ => true | .var i => decide (i ∈ vs))
  | .or φ ψ => noFreeVars vs ss φ && noFreeVars vs ss ψ
  | .neg φ => noFreeVars vs ss φ
  | .existsV i φ => noFreeVars (i :: vs) ss φ
  | .existsS j φ => noFreeVars vs (j :: ss) φ

private theorem allVConstsBelow_sound {b : ℕ} {φ : MSOFormula} (h : allVConstsBelow b φ = true) :
    ∀ c, HasVConst c φ → c < b := by induction φ with
  | mem y Y =>
    cases y <;> intro c hc
    · simp [HasVConst] at hc
    · cases hc; simpa [allVConstsBelow] using h
  | eq y₁ y₂ | adj y₁ y₂ =>
    cases y₁ <;> cases y₂ <;> intro c hc <;> simp only [HasVConst] at hc
    · rcases hc with h1 | h1 <;> simp at h1
    · rcases hc with h1 | h2
      · simp at h1
      · cases h2; simpa [allVConstsBelow] using h
    · rcases hc with h1 | h2
      · cases h1; simpa [allVConstsBelow] using h
      · simp at h2
    · simp only [allVConstsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases hc with h1 | h2 <;> [cases h1; cases h2] <;> [exact h.1; exact h.2]
  | or a b iha ihb =>
    simp only [allVConstsBelow, Bool.and_eq_true] at h
    intro c hc; rcases hc with hc | hc <;> [exact iha h.1 c hc; exact ihb h.2 c hc]
  | neg a ih | existsV _ a ih | existsS _ a ih => exact ih h

private theorem allSConstsBelow_sound {b : ℕ} {φ : MSOFormula} (h : allSConstsBelow b φ = true) :
    ∀ c, HasSConst c φ → c < b := by induction φ with
  | mem y Y =>
    cases Y <;> intro c hc
    · simp [HasSConst] at hc
    · cases hc; simpa [allSConstsBelow] using h
  | eq _ _ | adj _ _ => intro c hc; exact hc.elim
  | or a b iha ihb =>
    simp only [allSConstsBelow, Bool.and_eq_true] at h
    intro c hc; rcases hc with hc | hc <;> [exact iha h.1 c hc; exact ihb h.2 c hc]
  | neg a ih | existsV _ a ih | existsS _ a ih => exact ih h

private theorem allVBinders_sound {p : ℕ → Bool} {φ : MSOFormula} (h : allVBinders p φ = true) :
    ∀ j, HasVBinder j φ → p j = true := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => intro j hj; exact hj.elim
  | or a b iha ihb =>
    simp only [allVBinders, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj <;> [exact iha h.1 j hj; exact ihb h.2 j hj]
  | neg a ih | existsS _ a ih => exact ih h
  | existsV i a ih =>
    simp only [allVBinders, Bool.and_eq_true] at h
    intro j hj; rcases hj with rfl | hj <;> [exact h.1; exact ih h.2 j hj]

private theorem allSBinders_sound {p : ℕ → Bool} {φ : MSOFormula} (h : allSBinders p φ = true) :
    ∀ j, HasSBinder j φ → p j = true := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => intro j hj; exact hj.elim
  | or a b iha ihb =>
    simp only [allSBinders, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj <;> [exact iha h.1 j hj; exact ihb h.2 j hj]
  | neg a ih | existsV _ a ih => exact ih h
  | existsS i a ih =>
    simp only [allSBinders, Bool.and_eq_true] at h
    intro j hj; rcases hj with rfl | hj <;> [exact h.1; exact ih h.2 j hj]

private theorem allVBindersBelow_sound {b : ℕ} {φ : MSOFormula} (h : allVBindersBelow b φ = true) :
    ∀ j, HasVBinder j φ → j < b := fun j hj => of_decide_eq_true (allVBinders_sound h j hj)

private theorem allSBindersBelow_sound {b : ℕ} {φ : MSOFormula} (h : allSBindersBelow b φ = true) :
    ∀ j, HasSBinder j φ → j < b := fun j hj => of_decide_eq_true (allSBinders_sound h j hj)

private theorem allVBindersGe_sound {b : ℕ} {φ : MSOFormula} (h : allVBindersGe b φ = true) :
    ∀ j, HasVBinder j φ → b ≤ j := fun j hj => of_decide_eq_true (allVBinders_sound h j hj)

private theorem noFreeVars_mono {φ : MSOFormula} {vs vs' ss ss' : List ℕ}
    (h : noFreeVars vs ss φ = true) (hv : ∀ j ∈ vs, j ∈ vs') (hs : ∀ j ∈ ss, j ∈ ss') :
    noFreeVars vs' ss' φ = true := by induction φ generalizing vs vs' ss ss' with
  | mem y Y =>
    simp only [noFreeVars, Bool.and_eq_true] at h ⊢
    exact ⟨by cases y with | const _ => simp | var j => simpa using hv j (by simpa using h.1),
           by cases Y with | const _ => simp | var j => simpa using hs j (by simpa using h.2)⟩
  | eq y₁ y₂ | adj y₁ y₂ =>
    simp only [noFreeVars, Bool.and_eq_true] at h ⊢
    exact ⟨by cases y₁ with | const _ => simp | var j => simpa using hv j (by simpa using h.1),
           by cases y₂ with | const _ => simp | var j => simpa using hv j (by simpa using h.2)⟩
  | or a b iha ihb =>
    simp only [noFreeVars, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1 hv hs, ihb h.2 hv hs⟩
  | neg a ih => exact ih h hv hs
  | existsV j a ih =>
    exact ih h (fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem j (hv m hm')) hs
  | existsS j a ih =>
    exact ih h hv (fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem j (hs m hm'))

private theorem noFreeVars_substV_atom {vs vs' : List ℕ} {i k : ℕ}
    (hsub : ∀ j ∈ vs, j = i ∨ j ∈ vs') (y : AtomTerm)
    (hy : (match y with | .const _ => true | .var j => decide (j ∈ vs)) = true) :
    (match (if y = .var i then .const k else y) with
      | .const _ => true | .var j => decide (j ∈ vs')) = true := by cases y with
  | const _ => simp
  | var j =>
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, (hsub j (by simpa using hy)).resolve_left hji]

private theorem noFreeVars_substV {φ : MSOFormula} {vs vs' ss : List ℕ} {i k : ℕ}
    (h : noFreeVars vs ss φ = true) (hsub : ∀ j ∈ vs, j = i ∨ j ∈ vs') :
    noFreeVars vs' ss (φ.substV i k) = true := by induction φ generalizing vs vs' ss with
  | mem y Y =>
    simp only [noFreeVars, Bool.and_eq_true] at h
    simp only [substV_mem, noFreeVars, Bool.and_eq_true]
    exact ⟨noFreeVars_substV_atom hsub y h.1, h.2⟩
  | eq y₁ y₂ | adj y₁ y₂ =>
    simp only [noFreeVars, Bool.and_eq_true] at h
    simp only [substV_eq, substV_adj, noFreeVars, Bool.and_eq_true]
    exact ⟨noFreeVars_substV_atom hsub y₁ h.1, noFreeVars_substV_atom hsub y₂ h.2⟩
  | or a b iha ihb =>
    simp only [noFreeVars, Bool.and_eq_true] at h
    simp only [substV_or, noFreeVars, Bool.and_eq_true]
    exact ⟨iha h.1 hsub, ihb h.2 hsub⟩
  | neg a ih => exact ih h hsub
  | existsV j a ih =>
    simp only [substV_existsV]; split_ifs with hji
    · subst hji
      exact noFreeVars_mono (vs := j :: vs) (vs' := j :: vs') h (fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_cons_self
        · rcases hsub m hm' with rfl | hm''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hm'') (fun _ hm => hm)
    · exact ih h fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr List.mem_cons_self
        · exact (hsub m hm').imp_right (List.mem_cons_of_mem j)
  | existsS j a ih => exact ih h hsub

private theorem noFreeVars_substS {φ : MSOFormula} {vs ss ss' : List ℕ} {i k : ℕ}
    (h : noFreeVars vs ss φ = true) (hsub : ∀ j ∈ ss, j = i ∨ j ∈ ss') :
    noFreeVars vs ss' (φ.substS i k) = true := by induction φ generalizing vs ss ss' with
  | mem y Y =>
    simp only [noFreeVars, Bool.and_eq_true] at h
    simp only [substS_mem, noFreeVars, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    cases Y with
    | const _ => simp
    | var j =>
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, (hsub j (by simpa using h.2)).resolve_left hji]
  | eq _ _ | adj _ _ => exact h
  | or a b iha ihb =>
    simp only [noFreeVars, Bool.and_eq_true] at h
    simp only [substS_or, noFreeVars, Bool.and_eq_true]
    exact ⟨iha h.1 hsub, ihb h.2 hsub⟩
  | neg a ih => exact ih h hsub
  | existsV j a ih => exact ih h hsub
  | existsS j a ih =>
    simp only [substS_existsS]; split_ifs with hji
    · subst hji
      exact noFreeVars_mono (ss := j :: ss) (ss' := j :: ss') h (fun _ hm => hm) (fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_cons_self
        · rcases hsub m hm' with rfl | hm''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hm'')
    · exact ih h fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr List.mem_cons_self
        · exact (hsub m hm').imp_right (List.mem_cons_of_mem j)

private theorem toPrenexFresh_no5 : ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n →
    noFreeVars [] [] φ = true → ∀ fr, ∀ t ∈ (toPrenexFresh φ fr).1.matrix, t.tag ≠ 5 := by
  intro n; induction n with
  | zero =>
    intro φ hd hcl fr t ht
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> simp [noFreeVars] at hcl
      simp only [toPrenexFresh, List.mem_singleton] at ht; subst ht; simp
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp [noFreeVars] at hcl
      simp only [toPrenexFresh, List.mem_singleton] at ht; subst ht; simp
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp [noFreeVars] at hcl
      simp only [toPrenexFresh, List.mem_singleton] at ht; subst ht; simp
    | _ => simp at hd
  | succ n ih =>
    intro φ hd hcl fr t ht
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ => exact ih _ (by simp) hcl fr t ht
    | or a b =>
      simp only [depth_or] at hd
      simp only [noFreeVars, Bool.and_eq_true] at hcl
      simp only [toPrenexFresh, prenexOr, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact ih a (by omega) hcl.1 fr t ht
      · exact ih b (by omega) hcl.2 _ t ht
      · decide
    | neg a =>
      simp only [depth_neg] at hd
      simp only [toPrenexFresh, prenexNeg, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact ih a (by omega) hcl fr t ht
      · decide
    | existsV i a =>
      simp only [depth_existsV] at hd
      simp only [toPrenexFresh, prenexExistsV] at ht
      have hcl' : noFreeVars [] [] (a.substV i fr) = true :=
        noFreeVars_substV hcl fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hnil <;> [exact Or.inl rfl; cases hnil]
      exact ih (a.substV i fr) (by simp; omega) hcl' (fr + 1) t ht
    | existsS i a =>
      simp only [depth_existsS] at hd
      simp only [toPrenexFresh, prenexExistsS] at ht
      have hcl' : noFreeVars [] [] (a.substS i fr) = true :=
        noFreeVars_substS hcl fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hnil <;> [exact Or.inl rfl; cases hnil]
      exact ih (a.substS i fr) (by simp; omega) hcl' (fr + 1) t ht

private theorem noConstCapture_of_disj {b : ℕ} {φ : MSOFormula}
    (hv : ∀ c, HasVConst c φ → c < b) (hs : ∀ c, ¬ HasSConst c φ)
    (hb : ∀ j, HasVBinder j φ → b ≤ j) : NoConstCapture φ := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | or a c iha ihc =>
    exact ⟨iha (fun x h => hv x (Or.inl h)) (fun x h => hs x (Or.inl h))
               (fun j h => hb j (Or.inl h)),
           ihc (fun x h => hv x (Or.inr h)) (fun x h => hs x (Or.inr h))
               (fun j h => hb j (Or.inr h))⟩
  | neg a ih => exact ih hv hs hb
  | existsV i a ih =>
    refine ⟨fun h => by have := hv i h; have := hb i (Or.inl rfl); omega,
      ih hv hs (fun j h => hb j (Or.inr h))⟩
  | existsS i a ih => exact ⟨hs i, ih hv hs hb⟩

private theorem substV_of_noVars {φ : MSOFormula} (h : NoVars φ) (i k : ℕ) :
    φ.substV i k = φ := by
  induction φ with
  | mem y Y => cases y <;> cases Y <;> simp [NoVars] at h; simp
  | eq y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at h; simp
  | adj y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at h; simp
  | or a b iha ihb => simp [ iha h.1, ihb h.2]
  | neg a ih => simp [ ih h]
  | existsV j a ih =>
    simp only [substV_existsV]; split_ifs <;> [rfl; exact congrArg _ (ih h)]
  | existsS _ a ih => exact congrArg _ (ih h)

private theorem substS_of_noVars {φ : MSOFormula} (h : NoVars φ) (i k : ℕ) :
    φ.substS i k = φ := by
  induction φ with
  | mem y Y => cases y <;> cases Y <;> simp [NoVars] at h; simp
  | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ iha h.1, ihb h.2]
  | neg a ih => simp [ ih h]
  | existsV _ a ih => exact congrArg _ (ih h)
  | existsS j a ih =>
    simp only [substS_existsS]; split_ifs <;> [rfl; exact congrArg _ (ih h)]

private theorem noVars_applyQuant_foldr (qs : List PrenexQuant) {ψ : MSOFormula} (h : NoVars ψ) :
    NoVars (qs.foldr applyQuant ψ) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [applyQuant_eq_match, h1, h2, forallV_eq, forallS_eq, NoVars, ih]

private theorem hasVConst_applyQuant_foldr (c : ℕ) (qs : List PrenexQuant) (ψ : MSOFormula) :
    HasVConst c (qs.foldr applyQuant ψ) ↔ HasVConst c ψ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [applyQuant_eq_match, h1, h2, forallV_eq, forallS_eq, HasVConst, ih]

private theorem models_congr_noVars {V : Type*} (φ : MSOFormula) (hnv : NoVars φ)
    {T₁ T₂ : Triplet V} (hG : T₁.graph = T₂.graph)
    (hL : ∀ c, HasVConst c φ → T₁.label c = T₂.label c)
    (hC : ∀ c, HasSConst c φ → T₁.color c = T₂.color c) :
    Models T₁ φ ↔ Models T₂ φ := by
  induction φ generalizing T₁ T₂ with
  | mem y Y =>
    cases y <;> cases Y <;> simp [NoVars] at hnv; simp only [Models]; rw [hL _ rfl, hC _ rfl]
  | eq y₁ y₂ =>
    cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv
    simp only [Models]; rw [hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
  | adj y₁ y₂ =>
    cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv
    simp only [Models]; rw [hG, hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
  | or a b iha ihb =>
    simp only [models_or,
      iha hnv.1 hG (fun c hc => hL c (Or.inl hc)) (fun c hc => hC c (Or.inl hc)),
      ihb hnv.2 hG (fun c hc => hL c (Or.inr hc)) (fun c hc => hC c (Or.inr hc))]
  | neg a ih => simp only [models_neg, ih hnv hG hL hC]
  | existsV i a ih =>
    simp only [models_existsV, substV_of_noVars (φ := a) hnv]
    exact exists_congr fun v => ih hnv hG (fun c hc => by
      by_cases hci : c = i
      · subst hci; simp
      · simp [ hci, hL c hc]) hC
  | existsS i a ih =>
    simp only [models_existsS, substS_of_noVars (φ := a) hnv]
    exact exists_congr fun S => ih hnv hG hL (fun c hc => by
      by_cases hci : c = i
      · subst hci; simp
      · simp [ hci, hC c hc])

/-! ### Exact Semantics of `phiThreeColPrenex` and `phiCliquePrenex` -/

/-- Exact semantic equivalence of `phiThreeColPrenex` on any nonempty graph. -/
theorem models_phiThreeColPrenex_iff {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ModelsGraph G phiThreeColPrenex.toMSO ↔ ModelsGraph G phiThreeCol := by
  have hV2 : ∀ c, HasVConst c phiThreeColShifted → c < 2 := allVConstsBelow_sound (by decide)
  have hS0 : ∀ c, HasSConst c phiThreeColShifted → c < 0 := allSConstsBelow_sound (by decide)
  have hcb : ConstsBelow 1000 phiThreeColShifted :=
    ⟨fun c hc => (hV2 c hc).trans (by omega), fun c hc => (hS0 c hc).trans (by omega)⟩
  have hbb : BindersBelow 1000 phiThreeColShifted :=
    ⟨allVBindersBelow_sound (by decide), allSBindersBelow_sound (by decide)⟩
  have hnc : NoConstCapture phiThreeColShifted :=
    noConstCapture_of_disj (b := 2) hV2 (fun c hc => absurd (hS0 c hc) (by omega))
      (allVBindersGe_sound (by decide))
  rw [ModelsGraph, phiThreeColPrenex,
    models_toPrenexFresh_iff phiThreeColShifted 1000 (by omega) hcb hbb hnc (Triplet.ofGraph G)]
  simp only [ModelsGraph, phiThreeColShifted, phiThreeCol_eq, models_existsS, substS_mem, substS_or,
    substS_neg, substS_existsV, substS_existsS, and_eq, imp_eq, forallV_eq,
    show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
    show (2 = 1) = False from by decide, ↓reduceIte,
    substS_of_isFO (isFO_phiAdj _ _ 10)]
  refine exists_congr fun S0 => exists_congr fun S1 => exists_congr fun S2 => ?_
  simp only [models_neg, models_existsV, substV_mem, substV_or, substV_neg,
    substV_existsV, show (3 = 2) = False from by decide, show (1 = 0) =
      False from by decide, ↓reduceIte]
  refine not_congr (exists_congr fun u => not_congr (not_congr (exists_congr fun v => ?_)))
  have hAdj : Models (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
      S2).updateLabel 2 u |>.updateLabel 3 v)
      (((phiAdj (.var 2) (.var 3) 10).substV 2 2).substV 3 3) ↔
    Models (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
      S2).updateLabel 0 u |>.updateLabel 1 v)
      (((phiAdj (.var 0) (.var 1) 10).substV 0 0).substV 1 1) := by
    rw [substV_phiAdj 2 2 (.var 2) (.var 3) 10 (by omega), substV_phiAdj 3 3 _ _ 10 (by omega),
      substV_phiAdj 0 0 (.var 0) (.var 1) 10 (by omega), substV_phiAdj 1 1 _ _ 10 (by omega)]
    simp only [AtomTerm.var.injEq, reduceCtorEq, show (3 = 2) = False from by decide,
      show (1 = 0) = False from by decide, ↓reduceIte]
    have hl2 : (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
        S2).updateLabel 2 u |>.updateLabel 3 v).label 2 = some u := by
      simp
    have hl3 : (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
        S2).updateLabel 2 u |>.updateLabel 3 v).label 3 = some v := by
      simp
    have hl0 : (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
        S2).updateLabel 0 u |>.updateLabel 1 v).label 0 = some u := by
      simp
    have hl1 : (((((Triplet.ofGraph G).updateColor 0 S0).updateColor 1 S1).updateColor 2
        S2).updateLabel 0 u |>.updateLabel 1 v).label 1 = some v := by
      simp
    exact models_phiAdj_congr rfl (by omega) (by omega) (by omega) (by omega) hl2 hl3 hl0 hl1
  simp only [models_neg, models_or, hAdj, AtomTerm.var.injEq, reduceCtorEq,
    show (2 = 0) = False from by decide, show (2 = 1) = False from by decide,
    show (3 = 2) = False from by decide, show (1 = 0) = False from by decide, ↓reduceIte]
  simp only [Models, Triplet.updateLabel_label,
    Triplet.updateLabel_color, Triplet.updateColor_label,
      Triplet.updateColor_color, Function.update_self,
    Function.update_of_ne (by decide : 2 ≠ 3), Function.update_of_ne (by decide : 0 ≠ 1)]

/-- Helper: `rpnConj` well-formedness. -/
private theorem rpnWF_rpnConj : ∀ (ts : List (List QFreeToken)) (ψs : List MSOFormula)
    (_hlen : ts.length = ψs.length),
    (∀ i (hi : i < ts.length), RpnWF (ts[i]'hi) (ψs[i]'(by omega))) →
    ∃ ψ, RpnWF (rpnConj ts) ψ ∧ NoVars ψ ∧
      (∀ c, HasVConst c ψ → c = 0 ∨ ∃ (i : ℕ) (hi : i < ψs.length), HasVConst c (ψs[i]'hi)) ∧
      (∀ c, HasSConst c ψ → ∃ (i : ℕ) (hi : i < ψs.length), HasSConst c (ψs[i]'hi)) ∧
      ∀ {V : Type*} (T : Triplet V),
        Models T ψ ↔ ∀ i (hi : i < ψs.length), Models T (ψs[i]'hi) := by
  intro ts
  induction ts with
  | nil =>
    intro ψs hlen _
    cases ψs with
    | nil =>
      refine ⟨MSOFormula.top, ?_, by simp [top_eq, NoVars],
        fun c hc => by simp [top_eq, HasVConst] at hc; exact Or.inl hc.symm,
        fun c hc => by simp [top_eq, HasSConst] at hc, fun T => by simp [models_top]⟩
      simpa [rpnConj, top_eq] using RpnWF.or (RpnWF.eq 0 0) (RpnWF.neg (RpnWF.eq 0 0))
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    intro ψs hlen hall
    cases ψs with
    | nil => simp at hlen
    | cons ψ ψs =>
      cases ts with
      | nil =>
        cases ψs with
        | nil =>
          have h0 := hall 0 (by simp)
          refine ⟨ψ, h0, h0.noVars, fun c hc => Or.inr ⟨0, by simp, hc⟩,
            fun c hc => ⟨0, by simp, hc⟩, fun T => ?_⟩
          constructor
          · intro h i hi; have : i = 0 := by simp at hi; omega
            subst this; exact h
          · intro h; exact h 0 (by simp)
        | cons _ _ => simp at hlen
      | cons t₂ ts' =>
        have h0 := hall 0 (by simp)
        obtain ⟨ψr, hwf_r, hnv_r, hV_r, hS_r, hmod_r⟩ := ih ψs (by simpa using hlen)
          (fun i hi => hall (i + 1) (by simpa using hi))
        refine ⟨MSOFormula.and ψ ψr, ?_, ⟨h0.noVars, hnv_r⟩, ?_, ?_, fun T => ?_⟩
        · simpa [rpnConj, and_eq, List.append_assoc] using
            RpnWF.neg (RpnWF.or (RpnWF.neg h0) (RpnWF.neg hwf_r))
        · intro c hc
          rcases hc with hc | hc
          · exact Or.inr ⟨0, by simp, hc⟩
          · rcases hV_r c hc with rfl | ⟨i, hi, hci⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i + 1, by simpa using hi, hci⟩
        · intro c hc
          rcases hc with hc | hc
          · exact ⟨0, by simp, hc⟩
          · obtain ⟨i, hi, hci⟩ := hS_r c hc
            exact ⟨i + 1, by simpa using hi, hci⟩
        · simp only [models_and, hmod_r]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            cases i with
            | zero => exact h1
            | succ i => exact h2 i (by simpa using hi)
          · intro h; exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

private theorem substVRange_and (c : ℕ) (a b : MSOFormula) :
    substVRange c (MSOFormula.and a b) = MSOFormula.and (substVRange c a) (substVRange c b) := by
  induction c with | zero => rfl | succ c ih => rw [substVRange_succ, ih]; rfl

private theorem substVRange_or (c : ℕ) (a b : MSOFormula) :
    substVRange c (MSOFormula.or a b) = MSOFormula.or (substVRange c a) (substVRange c b) := by
  induction c with | zero => rfl | succ c ih => rw [substVRange_succ, ih]; rfl

private theorem substVRange_conjList (c : ℕ) (l : List MSOFormula) :
    substVRange c (conjList l) = conjList (l.map (substVRange c)) := by
  induction c with
  | zero => rw [substVRange_zero, show substVRange 0 = id from funext substVRange_zero, List.map_id]
  | succ c ih => rw [substVRange_succ, ih, substV_conjList, List.map_map]; rfl

private theorem substVRange_forallV (c r : ℕ) (a : MSOFormula) (hcr : c ≤ r) :
    substVRange c (forallV r a) = forallV r (substVRange c a) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [substVRange_succ, ih (by omega)]
    simp only [substVRange_succ, forallV_eq, substV_neg, substV_existsV, show r ≠
      c by omega, ite_false]

private theorem substVRange_eq_ge (c q : ℕ) (hc : c ≤ q) :
    substVRange c (MSOFormula.eq (.var q) (.var (q + 1))) =
      MSOFormula.eq (.var q) (.var (q + 1)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [substVRange_succ, ih (by omega)]
    simp only [substV_eq, show (AtomTerm.var q = .var c) ↔
      False by simp [AtomTerm.var.injEq]; omega,
      show (AtomTerm.var (q + 1) = .var c) ↔ False by simp [AtomTerm.var.injEq]; omega, ite_false]

private theorem substVRange_ne (d : ℕ) (u₁ u₂ : AtomTerm) :
    substVRange d (MSOFormula.ne u₁ u₂) =
      MSOFormula.ne (match u₁ with | .var j => if j < d then .const j else .var j | x => x)
        (match u₂ with | .var j => if j < d then .const j else .var j | x => x) := by
  induction d with
  | zero => cases u₁ <;> cases u₂ <;> rfl
  | succ d ih =>
    rw [substVRange_succ, ih]; simp only [MSOFormula.ne_eq, substV_eq, substV_neg]
    cases u₁ <;> cases u₂ <;> simp only [reduceCtorEq, ite_false]
    all_goals (split_ifs <;> simp_all <;> omega)

private theorem hFO_no0 :
    ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n → φ.IsFO → (∀ c, ¬ HasSConst c φ) →
    ∀ fr, ∀ t ∈ (toPrenexFresh φ fr).1.matrix, t.tag ≠ 0 := by
  intro n; induction n with
  | zero =>
    intro φ hd hfo hnoS fr t ht
    cases φ with
    | mem y Y => cases Y with | var _ => exact hfo.elim | const c => exact (hnoS c rfl).elim
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [toPrenexFresh, List.mem_singleton] at ht <;>
        subst ht <;> simp
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [toPrenexFresh, List.mem_singleton] at ht <;>
        subst ht <;> simp
    | _ => simp at hd
  | succ n ih =>
    intro φ hd hfo hnoS fr t ht
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ => exact ih _ (by simp) hfo hnoS fr t ht
    | or a b =>
      simp only [depth_or] at hd
      simp only [toPrenexFresh, prenexOr, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact ih a (by omega) hfo.1 (fun c h => hnoS c (Or.inl h)) fr t ht
      · exact ih b (by omega) hfo.2 (fun c h => hnoS c (Or.inr h)) _ t ht
      · decide
    | neg a =>
      simp only [depth_neg] at hd
      simp only [toPrenexFresh, prenexNeg, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact ih a (by omega) hfo hnoS fr t ht
      · decide
    | existsV i a =>
      simp only [depth_existsV] at hd; simp only [toPrenexFresh, prenexExistsV] at ht
      have hnoS' : ∀ c, ¬ HasSConst c (a.substV i fr) := fun c hc => hnoS c (by
        clear hfo hnoS ih hd ht
        induction a with
        | mem _ _ | eq _ _ | adj _ _ => exact hc
        | or u v ihu ihv => exact hc.elim (fun h => Or.inl (ihu h)) (fun h => Or.inr (ihv h))
        | neg _ ihu | existsS _ _ ihu => exact ihu hc
        | existsV _ _ ihu =>
          simp only [substV_existsV] at hc
          split_ifs at hc <;> [exact hc; exact ihu hc])
      exact ih (a.substV i fr) (by simp; omega)
        ((show a.IsFO from hfo).substV i fr) hnoS' (fr + 1) t ht
    | existsS _ _ => exact hfo.elim

private theorem h_rpnRename : ∀ (ts : List QFreeToken) (ψ : MSOFormula),
    RpnWF ts ψ → (∀ t ∈ ts, t.tag ≠ 5) → (∀ t ∈ ts, t.tag ≠ 0) → ∀ σ : ℕ → ℕ,
    RpnWF (ts.map fun t => if t.tag ≤ 2 then ⟨t.tag, σ t.arg1, σ t.arg2⟩ else t)
      (renameVConst σ ψ) := by
  intro ts ψ hwf hno5 hno0 σ
  induction hwf with
  | mem i j => exact (hno0 ⟨0, i, j⟩ (by simp) rfl).elim
  | eq i j => simpa [renameVConst] using RpnWF.eq (σ i) (σ j)
  | adj i j => simpa [renameVConst] using RpnWF.adj (σ i) (σ j)
  | bot => exact (hno5 ⟨5, 0, 0⟩ (by simp) rfl).elim
  | or h₁ h₂ ih₁ ih₂ =>
    simpa [List.map_append, renameVConst] using
      RpnWF.or (ih₁ (fun t ht => hno5 t (by simp [ht])) (fun t ht => hno0 t (by simp [ht])))
               (ih₂ (fun t ht => hno5 t (by simp [ht])) (fun t ht => hno0 t (by simp [ht])))
  | neg h ih =>
    simpa [List.map_append, renameVConst] using
      RpnWF.neg (ih (fun t ht => hno5 t (by simp [ht])) (fun t ht => hno0 t (by simp [ht])))

private theorem hren_sem {V : Type*} : ∀ (σ : ℕ → ℕ) (φ : PrenexMSO) (ψ : MSOFormula),
    RpnWF φ.matrix ψ → (∀ x ∈ φ.quantifiers, x.isSet = false) →
    (∀ t ∈ φ.matrix, t.tag ≠ 0) → (∀ t ∈ φ.matrix, t.tag ≠ 5) →
    (∀ x ∈ φ.quantifiers, ∀ c, HasVConst c ψ → σ c = σ x.idx → c = x.idx) →
    ∀ (T : Triplet V),
      Models T (renamePrenexFO σ φ).toMSO ↔
        Models ⟨T.graph, T.label ∘ σ, T.color⟩ φ.toMSO := by
  intro σ φ ψ hwf hfo hno0 hno5 hinj T
  have hwf' : RpnWF (renamePrenexFO σ φ).matrix (renameVConst σ ψ) :=
    h_rpnRename φ.matrix ψ hwf hno5 hno0 σ
  rw [toMSO_eq_foldr, toMSO_eq_foldr, hwf.tokensToMSO_eq, hwf'.tokensToMSO_eq]
  dsimp only [renamePrenexFO]
  suffices ∀ (qs : List PrenexQuant), (∀ x ∈ qs, x.isSet = false) →
      (∀ x ∈ qs, ∀ c, HasVConst c ψ → σ c = σ x.idx → c = x.idx) →
      ∀ (T' : Triplet V),
        Models T' ((qs.map fun x => ⟨x.isSet, x.isUniversal, σ x.idx⟩).foldr applyQuant
          (renameVConst σ ψ)) ↔
        Models ⟨T'.graph, T'.label ∘ σ, T'.color⟩ (qs.foldr applyQuant ψ) from
    this φ.quantifiers hfo hinj T
  intro qs; induction qs with
  | nil =>
    intro hfo0 hinj0 T'; simp only [List.map_nil, List.foldr_nil]
    have hnv := hwf.noVars; have hqf := hwf.isQuantifierFree
    clear hwf hwf' hfo hno0 hno5 hinj hfo0 hinj0
    induction ψ with
    | mem y Y => cases y <;> cases Y <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | eq y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | adj y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | or a b iha ihb =>
      simp only [renameVConst, Models, iha hnv.1 hqf.1, ihb hnv.2 hqf.2]
    | neg a ih => simp only [renameVConst, Models, ih hnv hqf]
    | existsV _ _ _ | existsS _ _ _ => simp [] at hqf
  | cons x xs ih =>
    intro hfo' hinj' T'
    have hx0 : x.isSet = false := hfo' x (by simp)
    have hnv1 := noVars_applyQuant_foldr (xs.map fun r => ⟨r.isSet, r.isUniversal, σ r.idx⟩)
      hwf'.noVars
    have hnv2 := noVars_applyQuant_foldr xs hwf.noVars
    have hstep : ∀ v : V,
        Models ⟨T'.graph, (T'.updateLabel (σ x.idx) v).label ∘ σ, T'.color⟩
          (xs.foldr applyQuant ψ) ↔
        Models ((⟨T'.graph, T'.label ∘ σ, T'.color⟩ : Triplet V).updateLabel x.idx v)
          (xs.foldr applyQuant ψ) := by
      intro v
      refine models_congr_noVars _ hnv2 rfl (fun c hc => ?_) (fun _ _ => rfl)
      rw [hasVConst_applyQuant_foldr] at hc
      by_cases hcx : c = x.idx
      · subst hcx; simp
      · have hne : σ c ≠ σ x.idx := fun h => hcx (hinj' x (by simp) c hc h)
        simp [ hcx, hne]
    cases huni : x.isUniversal <;>
      simp only [List.map_cons, List.foldr_cons, applyQuant_eq_match, hx0, huni, models_existsV,
        models_forallV, substV_of_noVars hnv1, substV_of_noVars hnv2]
    · exact exists_congr fun v => (ih (fun r hr => hfo' r (by simp [hr]))
        (fun r hr => hinj' r (by simp [hr])) _).trans (hstep v)
    · exact forall_congr' fun v => (ih (fun r hr => hfo' r (by simp [hr]))
        (fun r hr => hinj' r (by simp [hr])) _).trans (hstep v)

private theorem hpeel {V : Type*} : ∀ (k : ℕ) (body : MSOFormula) (T : Triplet V), NoVars body →
    (Models T (((List.range k).map fun i => (⟨false, false, i⟩ : PrenexQuant)).foldr
      applyQuant body) ↔ ∃ f : Fin k → V, Models (updateLabelRange T k f) body) := by
  intro k body T hnv
  induction k generalizing body with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldr_nil, updateLabelRange_zero]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldr_append, List.map_singleton,
      List.foldr_cons, List.foldr_nil]
    have hnv' : NoVars (applyQuant ⟨false, false, k⟩ body) := hnv
    rw [ih _ hnv']
    constructor
    · rintro ⟨f, hf⟩
      simp only [applyQuant_eq_match, models_existsV, substV_of_noVars hnv] at hf
      obtain ⟨v, hv⟩ := hf
      refine ⟨Fin.snoc f v, ?_⟩
      have heq : updateLabelRange T (k + 1) (Fin.snoc f v) =
          (updateLabelRange T k f).updateLabel k v := by
        simp only [updateLabelRange_succ, Fin.snoc_last]
        congr 1
        exact congrArg (updateLabelRange T k) (funext fun i => by simp [Fin.snoc_castSucc])
      rwa [heq]
    · rintro ⟨f, hf⟩
      refine ⟨fun i => f i.castSucc, ?_⟩
      simp only [applyQuant_eq_match, models_existsV, substV_of_noVars hnv]
      exact ⟨f (Fin.last k), hf⟩

private theorem hpull_andL {V : Type*} [Nonempty V] : ∀ (qs : List PrenexQuant) (A B : MSOFormula),
    NoVars A → NoVars B →
    (∀ x ∈ qs, x.isSet = false ∧ ¬ HasVConst x.idx B) →
    ∀ T' : Triplet V,
      Models T' (qs.foldr applyQuant (MSOFormula.and A B)) ↔
        Models T' (qs.foldr applyQuant A) ∧ Models T' B := by
  intro qs A B hA hB hqs T'
  induction qs generalizing T' with
  | nil => simp [models_and]
  | cons x xs ih =>
    have hx := hqs x (by simp)
    have hxs : ∀ r ∈ xs, r.isSet = false ∧ ¬ HasVConst r.idx B := fun r hr => hqs r (by simp [hr])
    have hnv1 := noVars_applyQuant_foldr xs (show NoVars (MSOFormula.and A B) from ⟨hA, hB⟩)
    have hnv2 := noVars_applyQuant_foldr xs hA
    have hB_c : ∀ v : V, Models (T'.updateLabel x.idx v) B ↔ Models T' B := fun v =>
      models_congr_noVars B hB rfl
        (fun c hc => by simp [ show c ≠ x.idx from fun h => hx.2 (h ▸ hc)])
        (fun _ _ => rfl)
    cases huni : x.isUniversal <;>
      simp only [List.foldr_cons, applyQuant_eq_match, hx.1, huni, models_existsV, models_forallV,
        substV_of_noVars hnv1, substV_of_noVars hnv2, ih hxs, hB_c]
    · exact ⟨fun ⟨v, h1, h2⟩ => ⟨⟨v, h1⟩, h2⟩, fun ⟨⟨v, h1⟩, h2⟩ => ⟨v, h1, h2⟩⟩
    · exact ⟨fun h => ⟨fun v => (h v).1, (h (Classical.arbitrary V)).2⟩,
        fun ⟨h1, h2⟩ v => ⟨h1 v, h2⟩⟩

private theorem hfoldr_congr {V : Type*} : ∀ (qs : List PrenexQuant) (A B : MSOFormula),
    NoVars A → NoVars B → (∀ T' : Triplet V, Models T' A ↔ Models T' B) →
    ∀ T' : Triplet V, Models T' (qs.foldr applyQuant A) ↔ Models T' (qs.foldr applyQuant B) := by
  intro qs A B hA hB hAB T'
  induction qs generalizing T' with
  | nil => exact hAB T'
  | cons x xs ih =>
    have hnv1 := noVars_applyQuant_foldr xs hA; have hnv2 := noVars_applyQuant_foldr xs hB
    cases hst : x.isSet <;> cases huni : x.isUniversal <;>
      simp only [List.foldr_cons, applyQuant_eq_match, hst, huni, models_existsV, models_forallV,
        models_existsS, models_forallS, substV_of_noVars hnv1, substV_of_noVars hnv2,
        substS_of_noVars hnv1, substS_of_noVars hnv2]
    · exact exists_congr fun v => ih _
    · exact forall_congr' fun v => ih _
    · exact exists_congr fun S => ih _
    · exact forall_congr' fun S => ih _

private theorem hpull_andR {V : Type*} [Nonempty V] : ∀ (qs : List PrenexQuant) (B A : MSOFormula),
    NoVars B → NoVars A → (∀ x ∈ qs, x.isSet = false ∧ ¬ HasVConst x.idx B) →
    ∀ T' : Triplet V, Models T' (qs.foldr applyQuant (MSOFormula.and B A)) ↔
      Models T' B ∧ Models T' (qs.foldr applyQuant A) := fun qs B A hB hA hqs T' => by
  have hcomm : ∀ T'' : Triplet V,
      Models T'' (MSOFormula.and B A) ↔ Models T'' (MSOFormula.and A B) := fun _ => by
    simp only [models_and]; exact and_comm
  rw [hfoldr_congr qs _ _ (show NoVars (MSOFormula.and B A) from ⟨hB, hA⟩)
    (show NoVars (MSOFormula.and A B) from ⟨hA, hB⟩) hcomm, hpull_andL qs A B hA hB hqs]
  exact and_comm

private theorem hpull_orR {V : Type*} [Nonempty V] : ∀ (qs : List PrenexQuant) (B A : MSOFormula),
    NoVars B → NoVars A → (∀ x ∈ qs, x.isSet = false ∧ ¬ HasVConst x.idx B) →
    ∀ T' : Triplet V, Models T' (qs.foldr applyQuant (MSOFormula.or B A)) ↔
      Models T' B ∨ Models T' (qs.foldr applyQuant A) := by
  intro qs B A hB hA hqs T'
  induction qs generalizing T' with
  | nil => simp [models_or]
  | cons x xs ih =>
    have hx := hqs x (by simp)
    have hxs : ∀ r ∈ xs, r.isSet = false ∧ ¬ HasVConst r.idx B := fun r hr => hqs r (by simp [hr])
    have hnv1 := noVars_applyQuant_foldr xs (show NoVars (MSOFormula.or B A) from ⟨hB, hA⟩)
    have hnv2 := noVars_applyQuant_foldr xs hA
    have hB_c : ∀ v : V, Models (T'.updateLabel x.idx v) B ↔ Models T' B := fun v =>
      models_congr_noVars B hB rfl
        (fun c hc => by simp [ show c ≠ x.idx from fun h => hx.2 (h ▸ hc)])
        (fun _ _ => rfl)
    cases huni : x.isUniversal <;>
      simp only [List.foldr_cons, applyQuant_eq_match, hx.1, huni, models_existsV, models_forallV,
        substV_of_noVars hnv1, substV_of_noVars hnv2, ih hxs, hB_c]
    · exact ⟨fun ⟨v, h⟩ => h.imp_right fun h' => ⟨v, h'⟩,
        fun h => h.elim (fun hb => ⟨Classical.arbitrary V, Or.inl hb⟩)
          (fun ⟨v, ha⟩ => ⟨v, Or.inr ha⟩)⟩
    · exact ⟨fun h => by_cases Or.inl (fun hb => Or.inr fun v => (h v).resolve_left hb),
        fun h v => h.elim Or.inl fun ha => Or.inr (ha v)⟩

/-- Exact semantic equivalence of `phiCliquePrenex q` for `q ≥ 2` on any nonempty graph. -/
theorem models_phiCliquePrenex_of_two_le {V : Type*} [Nonempty V] (G : SimpleGraph V) {q : ℕ}
    (hq : 2 ≤ q) :
    ModelsGraph G (phiCliquePrenex q).toMSO ↔ ModelsGraph G (phiClique q) := by
  have hW_V2 : ∀ c, HasVConst c (phiW (.const 0) 2) → c < 2 := allVConstsBelow_sound (by decide)
  have hW_S0 : ∀ c, HasSConst c (phiW (.const 0) 2) → c < 0 := allSConstsBelow_sound (by decide)
  have hAdj_V10 : ∀ c, HasVConst c (phiAdj (.const 0) (.const 1) 10) → c < 10 :=
    allVConstsBelow_sound (by decide)
  have hAdj_S0 : ∀ c, HasSConst c (phiAdj (.const 0) (.const 1) 10) → c < 0 :=
    allSConstsBelow_sound (by decide)
  have hW_spec := toPrenexFresh_spec (V := V) _ (phiW (.const 0) 2) le_rfl 10 (by omega)
    ⟨fun c hc => (hW_V2 c hc).trans (by omega), fun c hc => (hW_S0 c hc).trans (by omega)⟩
    ⟨allVBindersBelow_sound (by decide), allSBindersBelow_sound (by decide)⟩
    (noConstCapture_of_disj (b := 2) hW_V2 (fun c hc => absurd (hW_S0 c hc) (by omega))
      (allVBindersGe_sound (by decide)))
  have hAdj_spec := toPrenexFresh_spec (V := V) _ (phiAdj (.const 0) (.const 1) 10) le_rfl 400
    (by omega)
    ⟨fun c hc => (hAdj_V10 c hc).trans (by omega), fun c hc => (hAdj_S0 c hc).trans (by omega)⟩
    ⟨allVBindersBelow_sound (by decide), allSBindersBelow_sound (by decide)⟩
    (noConstCapture_of_disj (b := 10) hAdj_V10 (fun c hc => absurd (hAdj_S0 c hc) (by omega))
      (allVBindersGe_sound (by decide)))
  obtain ⟨hW_fr, hW_q, ⟨ψW, hW_wf, hW_V, hW_S⟩, hW_mod⟩ := hW_spec
  obtain ⟨hAdj_fr, hAdj_q, ⟨ψAdj, hAdj_wf, hAdj_V, hAdj_S⟩, hAdj_mod⟩ := hAdj_spec
  have hW_fo : ∀ x ∈ phiWTemplate.quantifiers, x.isSet = false := by
    simpa [phiWTemplate, isFO_eq_all, List.all_eq_true] using
      isFO_toPrenexFresh (isFO_phiW (.const 0) 2) 10
  have hAdj_fo : ∀ x ∈ phiAdjTemplate.quantifiers, x.isSet = false := by
    simpa [phiAdjTemplate, isFO_eq_all, List.all_eq_true] using
      isFO_toPrenexFresh (isFO_phiAdj (.const 0) (.const 1) 10) 400
  have hW_no0 : ∀ t ∈ phiWTemplate.matrix, t.tag ≠ 0 :=
    hFO_no0 _ _ le_rfl (isFO_phiW (.const 0) 2) (fun c hc => absurd (hW_S0 c hc) (by omega)) 10
  have hAdj_no0 : ∀ t ∈ phiAdjTemplate.matrix, t.tag ≠ 0 :=
    hFO_no0 _ _ le_rfl (isFO_phiAdj (.const 0) (.const 1) 10)
      (fun c hc => absurd (hAdj_S0 c hc) (by omega)) 400
  have hW_no5 : ∀ t ∈ phiWTemplate.matrix, t.tag ≠ 5 :=
    toPrenexFresh_no5 _ _ le_rfl (by decide) 10
  have hAdj_no5 : ∀ t ∈ phiAdjTemplate.matrix, t.tag ≠ 5 :=
    toPrenexFresh_no5 _ _ le_rfl (by decide) 400
  -- RPN well-formedness for every sub-block and the full matrix of `phiCliquePrenex q`:
  have hwf_W_copy : ∀ i < q, RpnWF (renamePrenexFO (shiftW q i) phiWTemplate).matrix
      (renameVConst (shiftW q i) ψW) := fun i _ =>
    h_rpnRename phiWTemplate.matrix ψW hW_wf hW_no5 hW_no0 (shiftW q i)
  have hwf_Adj_copy : RpnWF (renamePrenexFO (shiftAdj q) phiAdjTemplate).matrix
      (renameVConst (shiftAdj q) ψAdj) :=
    h_rpnRename phiAdjTemplate.matrix ψAdj hAdj_wf hAdj_no5 hAdj_no0 (shiftAdj q)
  let tsW := (List.range q).map fun i => (renamePrenexFO (shiftW q i) phiWTemplate).matrix
  let ψsW := (List.range q).map fun i => renameVConst (shiftW q i) ψW
  obtain ⟨ψ_matW, hwf_matW, hnv_matW, hV_matW, _, hmod_matW⟩ :=
    rpnWF_rpnConj tsW ψsW (by simp [tsW, ψsW])
      (fun i hi => by
        have hi' : i < q := by simpa [tsW] using hi
        simpa [tsW, ψsW, hi'] using hwf_W_copy i hi')
  let nePairs := (List.range q).flatMap fun i =>
    ((List.range q).filter fun j => i < j).map fun j => (i, j)
  obtain ⟨ψ_matNe, hwf_matNe, hnv_matNe, hV_matNe, _, hmod_matNe⟩ :=
    rpnWF_rpnConj (nePairs.map fun p => [⟨1, p.1, p.2⟩, ⟨4, 0, 0⟩])
      (nePairs.map fun p => MSOFormula.ne (.const p.1) (.const p.2))
      (by simp) (fun i hi => by simp only [List.getElem_map]; exact RpnWF.neg (RpnWF.eq _ _))
  obtain ⟨ψ_matNeQ, hwf_matNeQ, hnv_matNeQ, hV_matNeQ, _, hmod_matNeQ⟩ :=
    rpnWF_rpnConj ((List.range q).map fun i => [⟨1, q, i⟩, ⟨4, 0, 0⟩])
      ((List.range q).map fun i => MSOFormula.ne (.const q) (.const i)) (by simp)
      (fun i hi => by simp only [List.getElem_map]; exact RpnWF.neg (RpnWF.eq _ _))
  obtain ⟨ψ_matNeQ1, hwf_matNeQ1, hnv_matNeQ1, hV_matNeQ1, _, hmod_matNeQ1⟩ :=
    rpnWF_rpnConj ((List.range q).map fun i => [⟨1, q + 1, i⟩, ⟨4, 0, 0⟩])
      ((List.range q).map fun i => MSOFormula.ne (.const (q + 1)) (.const i)) (by simp)
      (fun i hi => by simp only [List.getElem_map]; exact RpnWF.neg (RpnWF.eq _ _))
  let ψ_clause : MSOFormula :=
    MSOFormula.or ψ_matNeQ (MSOFormula.or ψ_matNeQ1
      (MSOFormula.or (MSOFormula.eq (.const q) (.const (q + 1)))
        (renameVConst (shiftAdj q) ψAdj)))
  have hwf_clause : RpnWF (rpnOr (rpnConj ((List.range q).map fun i => [⟨1, q, i⟩, ⟨4, 0, 0⟩]))
      (rpnOr (rpnConj ((List.range q).map fun i => [⟨1, q + 1, i⟩, ⟨4, 0, 0⟩]))
        (rpnOr [⟨1, q, q + 1⟩] (renamePrenexFO (shiftAdj q) phiAdjTemplate).matrix))) ψ_clause :=
    RpnWF.or hwf_matNeQ (RpnWF.or hwf_matNeQ1 (RpnWF.or (RpnWF.eq q (q + 1)) hwf_Adj_copy))
  have hwf_full : RpnWF (phiCliquePrenex q).matrix
      (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause)) := by
    have h1 : (phiCliquePrenex q).matrix = rpnAnd _ (rpnAnd _ _) := rfl
    have hmap_eq : ((List.range q).flatMap fun i =>
        ((List.range q).filter fun j => i < j).map fun j =>
          ([⟨1, i, j⟩, ⟨4, 0, 0⟩] : List QFreeToken)) =
        nePairs.map fun p => [⟨1, p.1, p.2⟩, ⟨4, 0, 0⟩] := by
      simp [nePairs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [h1, hmap_eq]
    simpa [rpnAnd, and_eq, List.append_assoc] using RpnWF.neg (RpnWF.or (RpnWF.neg hwf_matW)
      (RpnWF.neg (RpnWF.neg (RpnWF.or (RpnWF.neg hwf_matNe) (RpnWF.neg hwf_clause)))))
  -- Index-range facts for `qsW`, `qsAdj`, and `ψ_matW`, `ψ_matNe`, `ψ_matNeQ`, `ψ_matNeQ1`:
  let qsW := (List.range q).flatMap fun i => (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers
  let qsAdj := (renamePrenexFO (shiftAdj q) phiAdjTemplate).quantifiers
  have hqsW_lt : ∀ x ∈ qsW, q + 2 ≤ x.idx ∧ x.idx < q + 2 + phiWTemplateBound * q ∧
      x.isSet = false := by
    intro x hx
    simp only [qsW, List.mem_flatMap, List.mem_range, renamePrenexFO, List.mem_map] at hx
    obtain ⟨i, hi, r, hr, rfl⟩ := hx
    have hri := hW_q r hr
    have hshift : shiftW q i r.idx = q + 2 + phiWTemplateBound * i + r.idx := by
      simp [shiftW, show r.idx ≠ 0 by omega]
    have hmul : phiWTemplateBound * i + phiWTemplateBound ≤ phiWTemplateBound * q := by
      calc phiWTemplateBound * i + phiWTemplateBound = phiWTemplateBound * (i + 1) := by ring
        _ ≤ phiWTemplateBound * q := Nat.mul_le_mul_left _ hi
    dsimp only; rw [hshift]
    refine ⟨by omega, ?_, hW_fo r hr⟩
    dsimp [phiWTemplateBound] at hri hmul ⊢; omega
  have hqsAdj_ge : ∀ x ∈ qsAdj,
      q + 2 + phiWTemplateBound * (q + 1) + 400 ≤ x.idx ∧ x.isSet = false := by
    intro x hx
    simp only [qsAdj, renamePrenexFO, List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hri := hAdj_q r hr
    have hshift : shiftAdj q r.idx = q + 2 + phiWTemplateBound * (q + 1) + r.idx := by
      simp [shiftAdj, show r.idx ≠ 0 by omega, show r.idx ≠ 1 by omega]
    dsimp only; rw [hshift]; exact ⟨by omega, hAdj_fo r hr⟩
  have hV_W_lt : ∀ c, HasVConst c ψ_matW →
      c < q + 2 + phiWTemplateBound * q ∧ c ≠ q ∧ c ≠ q + 1 := by
    intro c hc
    rcases hV_matW c hc with rfl | ⟨i, hi, hci⟩
    · omega
    · have hi' : i < q := by simpa [ψsW] using hi
      simp only [ψsW, List.getElem_map, List.getElem_range] at hci
      obtain ⟨d, hd, rfl⟩ := hasVConst_renameVConst _ c ψW hci
      have hd_lt := (hW_V d hd).1
      by_cases hd0 : d = 0
      · subst hd0; simp [shiftW]; omega
      · have hsh : shiftW q i d = q + 2 + phiWTemplateBound * i + d := by simp [shiftW, hd0]
        have hmul : phiWTemplateBound * i + phiWTemplateBound ≤ phiWTemplateBound * q := by
          calc phiWTemplateBound * i + phiWTemplateBound = phiWTemplateBound * (i + 1) := by ring
            _ ≤ phiWTemplateBound * q := Nat.mul_le_mul_left _ hi'
        rw [hsh]; dsimp [phiWTemplateBound] at hd_lt hmul ⊢; omega
  have hV_Ne_lt : ∀ c, HasVConst c ψ_matNe → c < q := by
    intro c hc
    rcases hV_matNe c hc with rfl | ⟨i, hi, hci⟩
    · omega
    · simp only [List.getElem_map, MSOFormula.ne_eq] at hci
      have hmem : nePairs[i]'(by simpa using hi) ∈ nePairs := List.getElem_mem _
      simp only [nePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hmem
      obtain ⟨a, ha, b, ⟨hb, _⟩, heq⟩ := hmem
      rw [← heq] at hci; rcases hci with h | h <;> (have := AtomTerm.const.inj h; omega)
  have hV_NeQ_lt : ∀ c, HasVConst c ψ_matNeQ → c < q + 2 := fun c hc => by
    rcases hV_matNeQ c hc with rfl | ⟨i, hi, hci⟩
    · omega
    · have hi' : i < q := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, MSOFormula.ne_eq] at hci
      rcases hci with h | h <;> (have := AtomTerm.const.inj h; omega)
  have hV_NeQ1_lt : ∀ c, HasVConst c ψ_matNeQ1 → c < q + 2 := fun c hc => by
    rcases hV_matNeQ1 c hc with rfl | ⟨i, hi, hci⟩
    · omega
    · have hi' : i < q := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, MSOFormula.ne_eq] at hci
      rcases hci with h | h <;> (have := AtomTerm.const.inj h; omega)
  -- Step 1: Pull `[∀ q, ∀ q+1] ++ qsAdj` through `and ψ_matW (and ψ_matNe ψ_clause)`.
  let qPair : List PrenexQuant := [⟨false, true, q⟩, ⟨false, true, q + 1⟩]
  have hpull_inner : ∀ T' : Triplet V,
      Models T' ((qPair ++ qsAdj).foldr applyQuant
        (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause))) ↔
      Models T' (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe
        ((qPair ++ qsAdj).foldr applyQuant ψ_clause))) := fun T' => by
    have hdisj_Adj_WN : ∀ x ∈ qsAdj,
        x.isSet = false ∧ ¬ HasVConst x.idx (MSOFormula.and ψ_matW ψ_matNe) := fun x hx => by
      have hge := (hqsAdj_ge x hx).1
      refine ⟨(hqsAdj_ge x hx).2, fun hc => hc.elim (fun hc => ?_) (fun hc => ?_)⟩
      · have := (hV_W_lt x.idx hc).1
        have hmul : phiWTemplateBound * q + phiWTemplateBound = phiWTemplateBound * (q + 1) := by
          ring
        omega
      · have := hV_Ne_lt x.idx hc; omega
    have hno_q_WN : ∀ x ∈ qPair,
        x.isSet = false ∧ ¬ HasVConst x.idx (MSOFormula.and ψ_matW ψ_matNe) := fun x hx => by
      simp only [qPair, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨rfl, fun hc => hc.elim (fun hc => (hV_W_lt q hc).2.1 rfl)
          (fun hc => by have := hV_Ne_lt q hc; omega)⟩
      · exact ⟨rfl, fun hc => hc.elim (fun hc => (hV_W_lt (q + 1) hc).2.2 rfl)
          (fun hc => by have := hV_Ne_lt (q + 1) hc; omega)⟩
    have hdisj_all : ∀ x ∈ qPair ++ qsAdj,
        x.isSet = false ∧ ¬ HasVConst x.idx (MSOFormula.and ψ_matW ψ_matNe) := fun x hx =>
      (List.mem_append.mp hx).elim (hno_q_WN x) (hdisj_Adj_WN x)
    have hswap : ∀ T'' : Triplet V,
        Models T'' (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause)) ↔
        Models T'' (MSOFormula.and (MSOFormula.and ψ_matW ψ_matNe) ψ_clause) := fun _ => by
      simp only [models_and, and_assoc]
    rw [hfoldr_congr _ (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause))
        (MSOFormula.and (MSOFormula.and ψ_matW ψ_matNe) ψ_clause)
        ⟨hnv_matW, ⟨hnv_matNe, hwf_clause.noVars⟩⟩ ⟨⟨hnv_matW, hnv_matNe⟩, hwf_clause.noVars⟩
        hswap,
      hpull_andR _ (MSOFormula.and ψ_matW ψ_matNe) ψ_clause
        ⟨hnv_matW, hnv_matNe⟩ hwf_clause.noVars hdisj_all]
    simp only [models_and, and_assoc]
  -- Step 2: Rewrite LHS and RHS and peel `∃ 0 .. ∃ (q-1)`.
  rw [ModelsGraph, ModelsGraph, phiClique_eq, models_foldr_existsV_range]
  rw [toMSO_eq_foldr, hwf_full.tokensToMSO_eq]
  simp only [phiCliquePrenex, List.foldr_append]
  rw [hpeel q _ (Triplet.ofGraph G) (noVars_applyQuant_foldr _ (noVars_applyQuant_foldr _
    (noVars_applyQuant_foldr _ hwf_full.noVars)))]
  refine exists_congr fun f => ?_
  set T₀ := updateLabelRange (Triplet.ofGraph G) q f
  -- Rewrite inside `qsW.foldr applyQuant` via `hpull_inner`, then pull `qsW` onto `ψ_matW`!
  have hnv_rest : NoVars (MSOFormula.and ψ_matNe ((qPair ++ qsAdj).foldr applyQuant ψ_clause)) :=
    ⟨hnv_matNe, noVars_applyQuant_foldr _ hwf_clause.noVars⟩
  have hdisj_qsW_rest : ∀ x ∈ qsW,
      x.isSet = false ∧ ¬ HasVConst x.idx
        (MSOFormula.and ψ_matNe ((qPair ++ qsAdj).foldr applyQuant ψ_clause)) := by
    intro x hx
    obtain ⟨hge, hlt, hfo⟩ := hqsW_lt x hx
    refine ⟨hfo, fun hc => ?_⟩
    simp only [and_eq, HasVConst] at hc
    rcases hc with hc | hc
    · have := hV_Ne_lt x.idx hc; omega
    · rw [hasVConst_applyQuant_foldr] at hc
      rcases hc with hc | hc | hc | hc
      · have := hV_NeQ_lt x.idx hc; omega
      · have := hV_NeQ1_lt x.idx hc; omega
      · rcases hc with h | h <;> (have := AtomTerm.const.inj h; omega)
      · obtain ⟨d, hd, hd_eq⟩ := hasVConst_renameVConst _ x.idx ψAdj hc
        by_cases hd0 : d = 0
        · subst hd0; simp [shiftAdj] at hd_eq; omega
        · by_cases hd1 : d = 1
          · subst hd1; simp [shiftAdj] at hd_eq; omega
          · have hsh : shiftAdj q d = q + 2 + phiWTemplateBound * (q + 1) + d := by
              simp [shiftAdj, hd0, hd1]
            have hmul : phiWTemplateBound * q + phiWTemplateBound =
                phiWTemplateBound * (q + 1) := by ring
            rw [hsh] at hd_eq; omega
  have hLHS1 : Models T₀ (qsW.foldr applyQuant
      ((qPair ++ qsAdj).foldr applyQuant
        (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause)))) ↔
      Models T₀ (qsW.foldr applyQuant ψ_matW) ∧
        Models T₀ (MSOFormula.and ψ_matNe ((qPair ++ qsAdj).foldr applyQuant ψ_clause)) := by
    have hnvA : NoVars ((qPair ++ qsAdj).foldr applyQuant
        (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause))) :=
      noVars_applyQuant_foldr _ ⟨hnv_matW, ⟨hnv_matNe, hwf_clause.noVars⟩⟩
    have hnvB : NoVars (MSOFormula.and ψ_matW
        (MSOFormula.and ψ_matNe ((qPair ++ qsAdj).foldr applyQuant ψ_clause))) :=
      ⟨hnv_matW, hnv_rest⟩
    rw [hfoldr_congr qsW _ _ hnvA hnvB hpull_inner,
      hpull_andL qsW ψ_matW _ hnv_matW hnv_rest hdisj_qsW_rest]
  rw [show ([⟨false, true, q⟩, ⟨false, true, q + 1⟩] : List PrenexQuant) = qPair from rfl]
  rw [show qsW.foldr applyQuant (qPair.foldr applyQuant (qsAdj.foldr applyQuant
      (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause)))) =
    qsW.foldr applyQuant ((qPair ++ qsAdj).foldr applyQuant
      (MSOFormula.and ψ_matW (MSOFormula.and ψ_matNe ψ_clause))) by rw [List.foldr_append], hLHS1]
  -- Simplify RHS (`substVRange q` on `phiClique`'s body):
  have hsr_ne_var : ∀ (c a b : ℕ), a < c → b < c →
      substVRange c (ne (.var a) (.var b)) = ne (.const a) (.const b) := fun c a b ha hb => by
    simpa [ha, hb] using substVRange_ne c (.var a) (.var b)
  have hsr_ne_qa : ∀ (c r a : ℕ), c ≤ r → a < c →
      substVRange c (ne (.var r) (.var a)) = ne (.var r) (.const a) := fun c r a hcr ha => by
    simpa [ha, show ¬ r < c by omega] using substVRange_ne c (.var r) (.var a)
  rw [substVRange_and, substVRange_and, substVRange_conjList, substVRange_conjList,
    substVRange_forallV q q _ le_rfl, substVRange_forallV q (q + 1) _ (by omega),
    substVRange_or, substVRange_or, substVRange_or, substVRange_conjList, substVRange_conjList,
    substVRange_eq_ge q q le_rfl,
    substVRange_phiAdj q q (q + 1) (11 * q + 20) le_rfl (by omega) (by omega)]
  simp only [models_and]
  -- Match the three conjuncts: `W`, `ne`, and `∀ q, ∀ q+1, clause`!
  -- Conjunct 1: `qsW` on `ψ_matW` ↔ `∀ i < q, Models T₀ (phiW (.const i) (q + 10 + 10 * i))`.
  have hConj1 : Models T₀ (qsW.foldr applyQuant ψ_matW) ↔
      Models T₀ (conjList (((List.range q).map fun i => phiW (.var i) (q + 10 + 10 * i)).map
        (substVRange q))) := by
    -- Induct on `m ≤ q` so the first `m` blocks of `qsW` evaluate `m` copies of `phiW`.
    have hblock : ∀ (m : ℕ), m ≤ q → ∀ (T' : Triplet V) (B : MSOFormula), NoVars B →
        (∀ x ∈ ((List.range m).flatMap fun i =>
          (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers), ¬ HasVConst x.idx B) →
        (∀ i < m, ∀ c, HasVConst c (renameVConst (shiftW q i) ψW) →
          ∀ j < m, j ≠ i →
            ∀ x ∈ (renamePrenexFO (shiftW q j) phiWTemplate).quantifiers, c ≠ x.idx) →
        ∀ (hmat : MSOFormula), NoVars hmat →
          (∀ T'' : Triplet V, Models T'' hmat ↔
            (∀ i < m, Models T'' (renameVConst (shiftW q i) ψW)) ∧ Models T'' B) →
          (∀ c, HasVConst c hmat → HasVConst c B ∨
            ∃ i < m, HasVConst c (renameVConst (shiftW q i) ψW)) →
          (Models T' ((((List.range m).flatMap fun i =>
            (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers).foldr applyQuant hmat)) ↔
          (∀ i < m, Models T' (renamePrenexFO (shiftW q i) phiWTemplate).toMSO) ∧ Models T' B) := by
      intro m; induction m with
      | zero =>
        intro _ T' B _ _ _ _ _ hmod _
        simp only [List.range_zero, List.flatMap_nil, List.foldr_nil, hmod]
        exact ⟨fun ⟨_, hB⟩ => ⟨fun _ h => by omega, hB⟩, fun ⟨_, hB⟩ => ⟨fun _ h => by omega, hB⟩⟩
      | succ m ih =>
        intro hm T' B hnvB hBdisj hpair hmat hnvm hmod hVhm
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldr_append]
        let qsM := (renamePrenexFO (shiftW q m) phiWTemplate).quantifiers
        have hqsM_in : ∀ x ∈ qsM, x ∈ qsW := fun x hx => by
          simp only [qsW, List.mem_flatMap, List.mem_range]; exact ⟨m, by omega, hx⟩
        have hqsM_disj_prev : ∀ i < m, ∀ x ∈ qsM,
            x.isSet = false ∧ ¬ HasVConst x.idx (renameVConst (shiftW q i) ψW) :=
          fun i hi x hx => ⟨(hqsW_lt x (hqsM_in x hx)).2.2,
            fun hc => hpair i (by omega) x.idx hc m (by omega) (by omega) x hx rfl⟩
        have hqsM_disj_B : ∀ x ∈ qsM, x.isSet = false ∧ ¬ HasVConst x.idx B := fun x hx =>
          ⟨(hqsW_lt x (hqsM_in x hx)).2.2, hBdisj x (by
            simp only [List.mem_flatMap, List.mem_range]; exact ⟨m, by omega, hx⟩)⟩
        obtain ⟨ψ_prev, _, hnv_prev, hV_prev, _, hmod_prev⟩ :=
          rpnWF_rpnConj
            ((List.range m).map fun i => (renamePrenexFO (shiftW q i) phiWTemplate).matrix)
            ((List.range m).map fun i => renameVConst (shiftW q i) ψW) (by simp)
            (fun i hi => by
              have hi' : i < m := by simpa using hi
              simpa [hi'] using hwf_W_copy i (by omega))
        have hinner_eq : ∀ T'' : Triplet V,
            Models T'' hmat ↔ Models T''
              (MSOFormula.and (renameVConst (shiftW q m) ψW) (MSOFormula.and ψ_prev B)) := by
          intro T''
          rw [hmod, models_and, models_and, hmod_prev]
          refine ⟨fun ⟨h1, hB⟩ => ⟨h1 m (by omega), ⟨fun i hi => ?_, hB⟩⟩,
            fun ⟨hm1, hprev, hB⟩ => ⟨fun i hi => ?_, hB⟩⟩
          · have hi' : i < m := by simpa using hi
            simpa [hi'] using h1 i (by omega)
          · by_cases him : i = m
            · subst him; exact hm1
            · have hi' : i < m := by omega
              simpa [hi'] using hprev i (by simp [hi'])
        have hqsM_disj_PB : ∀ x ∈ qsM,
            x.isSet = false ∧ ¬ HasVConst x.idx (MSOFormula.and ψ_prev B) := fun x hx =>
          ⟨(hqsM_disj_B x hx).1, fun hc => hc.elim (fun hc => by
            rcases hV_prev x.idx hc with hx0 | ⟨i, hi, hci⟩
            · have := (hqsW_lt x (hqsM_in x hx)).1; omega
            · have hi' : i < m := by simpa using hi
              simp only [List.getElem_map, List.getElem_range] at hci
              exact (hqsM_disj_prev i hi' x hx).2 hci) (hqsM_disj_B x hx).2⟩
        have hstep_m : ∀ T'' : Triplet V,
            Models T'' (qsM.foldr applyQuant hmat) ↔
            Models T'' (MSOFormula.and (renamePrenexFO (shiftW q m) phiWTemplate).toMSO
              (MSOFormula.and ψ_prev B)) := fun T'' => by
          have hnv_m : NoVars (MSOFormula.and (renameVConst (shiftW q m) ψW)
              (MSOFormula.and ψ_prev B)) := ⟨(hwf_W_copy m (by omega)).noVars, ⟨hnv_prev, hnvB⟩⟩
          rw [hfoldr_congr qsM _ _ hnvm hnv_m hinner_eq,
            hpull_andL qsM (renameVConst (shiftW q m) ψW) (MSOFormula.and ψ_prev B)
              (hwf_W_copy m (by omega)).noVars ⟨hnv_prev, hnvB⟩ hqsM_disj_PB,
            models_and]
          simp only [toMSO_eq_foldr, qsM, (hwf_W_copy m (by omega)).tokensToMSO_eq, models_and]
        let B' := MSOFormula.and (renamePrenexFO (shiftW q m) phiWTemplate).toMSO B
        have hnvB' : NoVars B' := ⟨by
          simp only [toMSO_eq_foldr, (hwf_W_copy m (by omega)).tokensToMSO_eq]
          exact noVars_applyQuant_foldr _ (hwf_W_copy m (by omega)).noVars, hnvB⟩
        have hB'disj : ∀ x ∈ ((List.range m).flatMap fun i =>
            (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers), ¬ HasVConst x.idx B' := by
          intro x hx hc
          simp only [List.mem_flatMap, List.mem_range, renamePrenexFO, List.mem_map] at hx
          obtain ⟨i, hi, r, hr, rfl⟩ := hx
          rcases hc with hc | hc
          · simp only [HasVConst, toMSO_eq_foldr, (hwf_W_copy m (by omega)).tokensToMSO_eq,
              hasVConst_applyQuant_foldr] at hc
            exact hpair m (by omega) _ hc i (by omega) (by omega) _
              (by simp only [renamePrenexFO, List.mem_map]; exact ⟨r, hr, rfl⟩) rfl
          · exact hBdisj _ (by
              simp only [List.mem_flatMap, List.mem_range, renamePrenexFO, List.mem_map]
              exact ⟨i, by omega, r, hr, rfl⟩) hc
        have hmod_new : ∀ T'' : Triplet V,
            Models T'' (qsM.foldr applyQuant hmat) ↔
            (∀ i < m, Models T'' (renameVConst (shiftW q i) ψW)) ∧ Models T'' B' := fun T'' => by
          rw [hstep_m, models_and, models_and, hmod_prev, models_and]
          refine ⟨fun ⟨hm1, hprev, hB⟩ => ⟨fun i hi => ?_, ⟨hm1, hB⟩⟩,
            fun ⟨hprev, hm1, hB⟩ => ⟨hm1, fun i hi => ?_, hB⟩⟩
          · simpa [hi] using hprev i (by simp [hi])
          · have hi' : i < m := by simpa using hi
            simpa [hi'] using hprev i hi'
        have hV_new : ∀ c, HasVConst c (qsM.foldr applyQuant hmat) →
            HasVConst c B' ∨ ∃ i < m, HasVConst c (renameVConst (shiftW q i) ψW) := fun c hc => by
          rw [hasVConst_applyQuant_foldr] at hc
          rcases hVhm c hc with hB | ⟨i, hi, hci⟩
          · exact Or.inl (Or.inr hB)
          · by_cases him : i = m
            · left; left
              simp only [HasVConst, toMSO_eq_foldr, (hwf_W_copy m (by omega)).tokensToMSO_eq,
                hasVConst_applyQuant_foldr]
              rwa [← him]
            · exact Or.inr ⟨i, by omega, hci⟩
        rw [ih (by omega) T' B' hnvB' hB'disj
          (fun i hi c hc j hj => hpair i (by omega) c hc j (by omega))
          (qsM.foldr applyQuant hmat) (noVars_applyQuant_foldr _ hnvm) hmod_new hV_new]
        simp only [B', models_and]
        refine ⟨fun ⟨hprev, hm1, hB⟩ => ⟨fun i hi => ?_, hB⟩,
          fun ⟨hall, hB⟩ => ⟨fun i hi => hall i (by omega), hall m (by omega), hB⟩⟩
        by_cases him : i = m
        · subst him; exact hm1
        · exact hprev i (by omega)
    -- Apply `hblock q` with `B := top`:
    have hpair_q : ∀ i < q, ∀ c, HasVConst c (renameVConst (shiftW q i) ψW) →
        ∀ j < q, j ≠ i →
          ∀ x ∈ (renamePrenexFO (shiftW q j) phiWTemplate).quantifiers, c ≠ x.idx := by
      intro i hi c hc j hj hji x hx heq
      subst heq
      obtain ⟨d, hd, hd_eq⟩ := hasVConst_renameVConst _ x.idx ψW hc
      simp only [renamePrenexFO, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hri := hW_q r hr
      have hd_lt := (hW_V d hd).1
      have hsh_r : shiftW q j r.idx = q + 2 + phiWTemplateBound * j + r.idx := by
        simp [shiftW, show r.idx ≠ 0 by omega]
      by_cases hd0 : d = 0
      · subst hd0; simp [shiftW, show r.idx ≠ 0 by omega] at hd_eq; omega
      · have hsh_d : shiftW q i d = q + 2 + phiWTemplateBound * i + d := by simp [shiftW, hd0]
        rw [hsh_d, hsh_r] at hd_eq
        rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
        · have hmul : phiWTemplateBound * j + phiWTemplateBound ≤ phiWTemplateBound * i := by
            calc phiWTemplateBound * j + phiWTemplateBound = phiWTemplateBound * (j + 1) := by ring
              _ ≤ phiWTemplateBound * i := Nat.mul_le_mul_left _ hlt
          dsimp [phiWTemplateBound] at hd_eq hmul; omega
        · have hmul : phiWTemplateBound * i + phiWTemplateBound ≤ phiWTemplateBound * j := by
            calc phiWTemplateBound * i + phiWTemplateBound = phiWTemplateBound * (i + 1) := by ring
              _ ≤ phiWTemplateBound * j := Nat.mul_le_mul_left _ hgt
          dsimp [phiWTemplateBound] at hd_eq hmul; omega
    have htop_disj : ∀ x ∈ qsW, ¬ HasVConst x.idx MSOFormula.top := by
      intro x hx hc
      have := (hqsW_lt x hx).1
      simp [top_eq, HasVConst] at hc; omega
    have hblock_q := hblock q le_rfl T₀ MSOFormula.top (by simp [top_eq, NoVars])
      htop_disj hpair_q ψ_matW hnv_matW
      (fun T'' => by
        rw [hmod_matW]; simp only [models_top, and_true]
        refine ⟨fun h i hi => by simpa [ψsW, hi] using h i (by simp [ψsW, hi]), fun h i hi => ?_⟩
        have hi' : i < q := by simpa [ψsW] using hi
        simpa [ψsW, hi'] using h i hi')
      (fun c hc => by
        rcases hV_matW c hc with rfl | ⟨i, hi, hci⟩
        · left; simp [top_eq, HasVConst]
        · right; have hi' : i < q := by simpa [ψsW] using hi
          exact ⟨i, hi', by simpa [ψsW, hi'] using hci⟩)
    rw [hblock_q]
    simp only [models_top, and_true, models_conjList, List.mem_map, List.mem_range]
    have hW_copy_iff : ∀ i (hi : i < q),
        Models T₀ (renamePrenexFO (shiftW q i) phiWTemplate).toMSO ↔
          Models T₀ (substVRange q (phiW (.var i) (q + 10 + 10 * i))) := fun i hi => by
      rw [substVRange_phiW q i (q + 10 + 10 * i) hi (by omega),
        hren_sem (shiftW q i) phiWTemplate ψW hW_wf hW_fo hW_no0 hW_no5
          (fun x hx c hc heq => by
            have hxi := hW_q x hx; have hclt := (hW_V c hc).1
            by_cases hc0 : c = 0
            · subst hc0; simp [shiftW, show x.idx ≠ 0 by omega] at heq; omega
            · simp only [shiftW, show x.idx ≠ 0 by omega, hc0, beq_iff_eq, ite_false] at heq; omega)
          T₀]
      dsimp only [phiWTemplate]; rw [hW_mod]
      have hl_i : T₀.label i = some (f ⟨i, hi⟩) := by simp [T₀, updateLabelRange_label, hi]
      have hl_0 : (⟨T₀.graph, T₀.label ∘ shiftW q i, T₀.color⟩ : Triplet V).label 0 =
          some (f ⟨i, hi⟩) := by simpa [shiftW] using hl_i
      exact models_phiW_congr rfl (by omega) (by omega) hl_0 hl_i
    constructor
    · rintro h _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact (hW_copy_iff i hi).mp (h i hi)
    · exact fun h i hi => (hW_copy_iff i hi).mpr (h _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  -- Conjunct 2: `ψ_matNe` ↔ `conjList (nePairs.map (substVRange q))`.
  have hConj2 : Models T₀ ψ_matNe ↔
      Models T₀ (conjList (((List.range q).flatMap fun i =>
        ((List.range q).filter fun j => i < j).map fun j => ne (.var i) (.var j)).map
          (substVRange q))) := by
    rw [hmod_matNe, models_conjList]
    simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro h _ ⟨_, ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩, rfl⟩
      rw [hsr_ne_var q a b ha hb]
      have hmem : (a, b) ∈ nePairs := by
        simp only [nePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      have h1 := h idx (by simpa using hidx)
      simpa [heq] using h1
    · intro h idx hidx
      simp only [List.getElem_map]
      have hmem : nePairs[idx]'(by simpa using hidx) ∈ nePairs := List.getElem_mem _
      simp only [nePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hmem
      obtain ⟨a, ha, b, ⟨hb, hab⟩, heq⟩ := hmem
      rw [← heq]
      have h1 := h _ ⟨_, ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩, rfl⟩
      rwa [hsr_ne_var q a b ha hb] at h1
  -- Conjunct 3: `(qPair ++ qsAdj).foldr applyQuant ψ_clause` ↔ RHS `∀ q, ∀ q+1, ...`.
  have hConj3 :
      Models T₀ ((qPair ++ qsAdj).foldr applyQuant ψ_clause) ↔
      Models T₀ (forallV q (forallV (q + 1)
        (or (conjList (((List.range q).map fun i => ne (.var q) (.var i)).map (substVRange q)))
          (or (conjList
              (((List.range q).map fun i => ne (.var (q + 1)) (.var i)).map (substVRange q)))
            (or (eq (.var q) (.var (q + 1)))
              (phiAdj (.var q) (.var (q + 1)) (11 * q + 20))))))) := by
    have hdisj_Adj_cl : ∀ x ∈ qsAdj,
        x.isSet = false ∧ ¬ HasVConst x.idx (MSOFormula.or ψ_matNeQ
          (MSOFormula.or ψ_matNeQ1 (MSOFormula.eq (.const q) (.const (q + 1))))) := by
      intro x hx
      have hge := (hqsAdj_ge x hx).1
      refine ⟨(hqsAdj_ge x hx).2, fun hc => ?_⟩
      rcases hc with hc | hc | hc
      · have := hV_NeQ_lt x.idx hc; omega
      · have := hV_NeQ1_lt x.idx hc; omega
      · rcases hc with h | h <;> (have := AtomTerm.const.inj h; omega)
    have hnv_q1 : NoVars (forallV (q + 1) (qsAdj.foldr applyQuant ψ_clause)) :=
      noVars_applyQuant_foldr (⟨false, true, q + 1⟩ :: qsAdj) hwf_clause.noVars
    simp only [qPair, List.cons_append, List.nil_append, List.foldr_cons, applyQuant_eq_match,
      models_forallV, substV_of_noVars hnv_q1]
    refine forall_congr' fun u => ?_
    have hpush_f : ∀ φ : MSOFormula, (forallV (q + 1) φ).substV q q =
        forallV (q + 1) (φ.substV q q) := fun φ => by
      simp [forallV_eq]
    rw [hpush_f, models_forallV]
    refine forall_congr' fun v => ?_
    rw [substV_of_noVars (noVars_applyQuant_foldr qsAdj hwf_clause.noVars)]
    set T₂ := (T₀.updateLabel q u).updateLabel (q + 1) v
    -- Pull `qsAdj` onto `renameVConst (shiftAdj q) ψAdj` inside `ψ_clause`:
    have hswap_cl : ∀ T'' : Triplet V,
        Models T'' ψ_clause ↔
        Models T'' (MSOFormula.or (MSOFormula.or ψ_matNeQ
          (MSOFormula.or ψ_matNeQ1 (MSOFormula.eq (.const q) (.const (q + 1)))))
          (renameVConst (shiftAdj q) ψAdj)) := fun T'' => by
      simp only [ψ_clause, models_or, or_assoc]
    have hnv_cl_pref : NoVars (MSOFormula.or ψ_matNeQ
        (MSOFormula.or ψ_matNeQ1 (MSOFormula.eq (.const q) (.const (q + 1))))) :=
      ⟨hnv_matNeQ, ⟨hnv_matNeQ1, by simp [NoVars]⟩⟩
    rw [hfoldr_congr qsAdj ψ_clause (MSOFormula.or (MSOFormula.or ψ_matNeQ
        (MSOFormula.or ψ_matNeQ1 (MSOFormula.eq (.const q) (.const (q + 1)))))
        (renameVConst (shiftAdj q) ψAdj)) hwf_clause.noVars ⟨hnv_cl_pref, hwf_Adj_copy.noVars⟩
        hswap_cl, hpull_orR qsAdj _ _ hnv_cl_pref hwf_Adj_copy.noVars hdisj_Adj_cl]
    simp only [models_or]
    -- Match the four disjuncts of the clause:
    have hd_ne_aux : ∀ (r : ℕ) (ψm : MSOFormula)
        (hm : Models T₂ ψm ↔ ∀ i (hi : i < ((List.range q).map fun i =>
          MSOFormula.ne (.const r) (.const i)).length),
          Models T₂ (((List.range q).map fun i => MSOFormula.ne (.const r) (.const i))[i]'hi)),
        (r = q ∨ r = q + 1) →
        (Models T₂ ψm ↔
          Models T₂ (((conjList (((List.range q).map fun i => ne (.var r) (.var i)).map
            (substVRange q))).substV q q).substV (q + 1) (q + 1))) := by
      intro r ψm hm hr
      rw [hm, substV_conjList, substV_conjList, models_conjList]
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range]
      have hterm : ∀ i < q,
          (((substVRange q (ne (.var r) (.var i))).substV q q).substV (q + 1) (q + 1)) =
            ne (.const r) (.const i) := fun i hi => by
        rw [hsr_ne_qa q r i (by omega) hi]
        rcases hr with rfl | rfl <;> simp [substV_ne, AtomTerm.var.injEq]
      constructor
      · rintro h _ ⟨i, hi, rfl⟩
        rw [hterm i hi]; simpa [hi] using h i (by simp [hi])
      · intro h i hi
        have hi' : i < q := by simpa using hi
        have h1 := h _ ⟨i, hi', rfl⟩; rw [hterm i hi'] at h1; simpa [hi'] using h1
    have hd1 := hd_ne_aux q ψ_matNeQ (hmod_matNeQ T₂) (Or.inl rfl)
    have hd2 := hd_ne_aux (q + 1) ψ_matNeQ1 (hmod_matNeQ1 T₂) (Or.inr rfl)
    have hd3 : Models T₂ (MSOFormula.eq (.const q) (.const (q + 1))) ↔
        Models T₂ (((MSOFormula.eq (.var q) (.var (q + 1))).substV q q).substV (q + 1)
          (q + 1)) := by
      simp [ show (AtomTerm.var (q + 1) = .var q) ↔ False by
        simp [AtomTerm.var.injEq]]
    have hd4 : Models T₂ (qsAdj.foldr applyQuant (renameVConst (shiftAdj q) ψAdj)) ↔
        Models T₂ (((phiAdj (.var q) (.var (q + 1)) (11 * q + 20)).substV q q).substV
          (q + 1) (q + 1)) := by
      have htoMSO : qsAdj.foldr applyQuant (renameVConst (shiftAdj q) ψAdj) =
          (renamePrenexFO (shiftAdj q) phiAdjTemplate).toMSO := by
        simp only [toMSO_eq_foldr, qsAdj, hwf_Adj_copy.tokensToMSO_eq]
      rw [htoMSO, hren_sem (shiftAdj q) phiAdjTemplate ψAdj hAdj_wf hAdj_fo hAdj_no0 hAdj_no5
        (fun x hx c hc heq => by
          have hxi := hAdj_q x hx
          by_cases hc0 : c = 0
          · subst hc0
            simp [shiftAdj, show x.idx ≠ 0 by omega, show x.idx ≠ 1 by omega] at heq; omega
          · by_cases hc1 : c = 1
            · subst hc1
              simp [shiftAdj, show x.idx ≠ 0 by omega, show x.idx ≠ 1 by omega] at heq; omega
            · simp only [shiftAdj, show x.idx ≠ 0 by omega, show x.idx ≠ 1 by omega, hc0, hc1,
                beq_iff_eq, ite_false] at heq; omega)
        T₂]
      dsimp only [phiAdjTemplate]; rw [hAdj_mod]
      rw [substV_phiAdj q q (.var q) (.var (q + 1)) (11 * q + 20) (by omega),
        substV_phiAdj (q + 1) (q + 1) _ _ (11 * q + 20) (by omega)]
      simp only [show (AtomTerm.var (q + 1) = .var q) ↔ False by simp [AtomTerm.var.injEq],
        show (AtomTerm.const q = .var (q + 1)) ↔ False by simp, ite_true, ite_false]
      have hlq : T₂.label q = some u := by simp [T₂]
      have hlq1 : T₂.label (q + 1) = some v := by simp [T₂]
      have hl0 : (⟨T₂.graph, T₂.label ∘ shiftAdj q, T₂.color⟩ : Triplet V).label 0 = some u := by
        simpa [shiftAdj] using hlq
      have hl1 : (⟨T₂.graph, T₂.label ∘ shiftAdj q, T₂.color⟩ : Triplet V).label 1 = some v := by
        simpa [shiftAdj] using hlq1
      exact models_phiAdj_congr rfl (by omega) (by omega) (by omega) (by omega) hl0 hl1 hlq hlq1
    simp only [substV_eq, substV_or, models_or] at hd1 hd2 hd3 hd4 ⊢
    rw [hd1, hd2, hd3, hd4, or_assoc, or_assoc]
  rw [hConj1, hConj2, hConj3]

end Papers.arxiv_2109_10333
