module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alrubyli, Yazeed, "Natural Deduction
   Calculus for First-Order Logic", arXiv:2108.06015 (v1), https://arxiv.org/abs/2108.06015.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06015.Completeness

/-!
# Natural Deduction Calculus for First-Order Logic: Worked Examples and Non-Vacuity Benchmarks

This module formalizes the worked Fitch-style natural deduction derivations from Section 1
(Introduction) and Section 4 (Examples) of Yazeed Alrubyli, *Natural Deduction Calculus for
First-Order Logic* (`arXiv:2108.06015v1`), together with non-vacuity and separation benchmarks for
the natural deduction calculus, Henkin extensions, and canonical term models:

## Main declarations

- **Section 1 (Introduction — Lions, Milk, and Cat)**:
  - `propositional_not_ndProvable_third_atom`: given distinct 0-ary propositions $P, Q, R$ with
    $P \ne R$ and $Q \ne R$, $\{P, Q\} \nvdash R$ (propositional logic cannot derive $R$ from
    uninterpreted atomic propositions $P$ and $Q$).
  - `lions_drink_milk_step3`, `lions_drink_milk_fitch`, `lions_drink_milk_rel`: first-order Fitch
    derivation $\{\forall x\,(\mathrm{Lion}(x) \to \mathrm{Milk}(x)), \mathrm{Lion}(\mathrm{Cat})\}
    \vdash \mathrm{Milk}(\mathrm{Cat})$ via $\forall\mathrm{E}$ and $\to\mathrm{E}$.
- **Section 4.1 (Mortality and Socrates)**:
  - `ndProvable_all_not_of_not_ex`: natural deduction equivalence step
    $\Gamma \vdash \lnot\exists x\,M(x) \to \Gamma \vdash \forall x\,\lnot M(x)$.
  - `mortality_socrates_indirect`: 9-step Fitch indirect proof (proof by contradiction) of
    $\{\forall x\,(H(x) \to M(x)), H(s)\} \vdash \exists x\,M(x)$.
  - `mortality_socrates_direct`: 5-step Fitch direct proof of
    $\{\forall x\,(H(x) \to M(x)), H(s)\} \vdash \exists x\,M(x)$ via $\forall\mathrm{E}$,
    $\to\mathrm{E}$, and $\exists\mathrm{I}$.
  - `mortality_socrates_rel`: specialization to unary relation symbols
    $H, M \in L.\mathrm{Relations}\ 1$ and constant $s \in L.\mathrm{Constants}$.
- **Section 4.2 (Living Trees)**:
  - `ndProvable_ex_not_of_not_all`, `ndProvable_and_not_of_not_imp`: natural deduction quantifier
    and implication negation equivalences
    $\lnot\forall x\,\varphi(x) \vdash \exists x\,\lnot\varphi(x)$ and
    $\lnot(\alpha \to \beta) \vdash \alpha \land \lnot\beta$.
  - `living_trees_indirect`: 14-step Fitch indirect proof (proof by contradiction) of
    $\{\forall x\,(T(x) \to P(x)), \forall x\,(P(x) \to L(x))\} \vdash
    \forall x\,(T(x) \to L(x))$.
  - `living_trees_direct`: 9-step Fitch direct proof of
    $\{\forall x\,(T(x) \to P(x)), \forall x\,(P(x) \to L(x))\} \vdash \forall x\,(T(x) \to L(x))$
    via $\forall\mathrm{E}$, $\to\mathrm{E}$, $\to\mathrm{I}$, and $\forall\mathrm{I}$.
  - `living_trees_rel`: specialization to unary relation symbols
    $T, P, L_{\mathrm{rel}} \in L.\mathrm{Relations}\ 1$.
- **Section 4.3 (Cats and Rabbits)**:
  - `cats_and_rabbits_indirect`: Fitch indirect proof (proof by contradiction) of
    $\{\exists x\,F(x) \lor \exists x\,R(x)\} \vdash \exists x\,(F(x) \lor R(x))$.
  - `cats_and_rabbits_direct_left_branch`, `cats_and_rabbits_direct_right_branch`,
    `cats_and_rabbits_direct`, `cats_and_rabbits_comm`: Fitch direct proof of
    $\{\exists x\,F(x) \lor \exists x\,R(x)\} \vdash \exists x\,(F(x) \lor R(x))$ and
    $\{\exists x\,F(x) \lor \exists x\,R(x)\} \vdash \exists x\,(R(x) \lor F(x))$ via
    $\exists\mathrm{E}$, $\lor\mathrm{I}$, $\exists\mathrm{I}$, and $\lor\mathrm{E}$.
  - `cats_and_rabbits_rel`: specialization to unary relation symbols
    $F, R \in L.\mathrm{Relations}\ 1$.
- **Intended-domain non-vacuity and separation witnesses**:
  `ndProvable_top_empty`, `isConsistent_empty`, `not_isConsistent_singleton_bot`,
  `exists_maximallyConsistent_henkin_canonicalModel_empty`.

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 1 (Introduction, lines 56–102): `propositional_not_ndProvable_third_atom`,
    `lions_drink_milk_step3`, `lions_drink_milk_fitch`, `lions_drink_milk_rel`.
  - Section 4.1 (Mortality and Socrates, lines 975–1012): `ndProvable_all_not_of_not_ex`,
    `mortality_socrates_indirect`, `mortality_socrates_direct`, `mortality_socrates_rel`.
  - Section 4.2 (Living Trees, lines 1016–1058): `ndProvable_ex_not_of_not_all`,
    `ndProvable_and_not_of_not_imp`, `living_trees_indirect`, `living_trees_direct`,
    `living_trees_rel`.
  - Section 4.3 (Cats and Rabbits, lines 1060–1088): `cats_and_rabbits_indirect`,
    `cats_and_rabbits_direct_left_branch`, `cats_and_rabbits_direct_right_branch`,
    `cats_and_rabbits_direct`, `cats_and_rabbits_comm`, `cats_and_rabbits_rel`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

/-! ### 1. Section 1: Introduction — Propositional Contrast and the Lions / Milk / Cat Argument -/

section Section1_Introduction

variable {L : Language.{u, v}}

@[instance_reducible]
private def twoAtomStructure (P Q : L.Relations 0) :
    L.Structure (ULift.{max u v} PUnit) where
  funMap _ _ := ⟨PUnit.unit⟩
  RelMap {n} S _ := ∃ h : n = 0, (h ▸ S) = P ∨ (h ▸ S) = Q

/-- **Section 1 (Propositional Logic Contrast)**: In propositional logic (modeled as 0-ary
relation symbols $P, Q, R$ in a first-order language $L$), if $R$ is distinct from the premises
$P$ and $Q$, then $R$ is not derivable from $\{P, Q\}$. -/
theorem propositional_not_ndProvable_third_atom (P Q R : L.Relations 0)
    (hPR : P ≠ R) (hQR : Q ≠ R) :
    ¬ NDProvable ({BoundedFormula.rel P ![], BoundedFormula.rel Q ![]} : L.Theory)
      (BoundedFormula.rel R ![]) := by
  intro hprov
  let _ : L.Structure (ULift.{max u v} PUnit) := twoAtomStructure P Q
  have : Nonempty (ULift.{max u v} PUnit) := ⟨⟨PUnit.unit⟩⟩
  have hsound := hprov.soundness (M := ULift.{max u v} PUnit) default
  have hR : (BoundedFormula.rel R ![] : L.Sentence).Realize Empty.elim
      (default : Fin 0 → ULift.{max u v} PUnit) := by
    refine hsound ?_
    rintro ψ (rfl | rfl)
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  rcases hR with ⟨_, hRP | hRQ⟩
  · exact hPR hRP.symm
  · exact hQR hRQ.symm

/-- **Section 1 (Lions and Milk, Fitch Step 3 — $\forall\mathrm{E}$)**: From premise 1
$\forall x\,(\mathrm{Lion}(x) \to \mathrm{Milk}(x))$, universal elimination ($\forall\mathrm{E}$)
at $\mathrm{Cat}$ derives $\mathrm{Lion}(\mathrm{Cat}) \to \mathrm{Milk}(\mathrm{Cat})$. -/
theorem lions_drink_milk_step3 {Γ : L.Theory}
    (Lion Milk : L.BoundedFormula Empty 1) (Cat : L.Term (Empty ⊕ Fin 0))
    (h₁ : (Lion ⟹ Milk).all ∈ Γ) :
    NDProvable Γ (Lion.substIdxLast Cat ⟹ Milk.substIdxLast Cat) := by
  have helim := NDProvable.allElim Cat (.premise h₁)
  simpa only [BoundedFormula.substIdxLast_def, BoundedFormula.substIdx_imp] using helim

/-- **Section 1 (Lions and Milk, Complete Fitch Derivation)**: From premises
$\forall x\,(\mathrm{Lion}(x) \to \mathrm{Milk}(x))$ and $\mathrm{Lion}(\mathrm{Cat})$, natural
deduction derives $\mathrm{Milk}(\mathrm{Cat})$ via $\forall\mathrm{E}$ (line 3) followed by
$\to\mathrm{E}$ (line 4). -/
theorem lions_drink_milk_fitch (Lion Milk : L.BoundedFormula Empty 1)
    (Cat : L.Term (Empty ⊕ Fin 0)) :
    NDProvable ({(Lion ⟹ Milk).all, Lion.substIdxLast Cat} : L.Theory)
      (Milk.substIdxLast Cat) := by
  have h₃ : NDProvable ({(Lion ⟹ Milk).all, Lion.substIdxLast Cat} : L.Theory)
      (Lion.substIdxLast Cat ⟹ Milk.substIdxLast Cat) :=
    lions_drink_milk_step3 Lion Milk Cat (Set.mem_insert _ _)
  have h₂ : NDProvable ({(Lion ⟹ Milk).all, Lion.substIdxLast Cat} : L.Theory)
      (Lion.substIdxLast Cat) :=
    .premise (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact .impElim h₃ h₂

/-- Unary predicate application $P(x_0)$ as a 1-variable bounded formula. -/
def unaryPredFormula (P : L.Relations 1) : L.BoundedFormula Empty 1 :=
  BoundedFormula.rel P ![Term.var (.inr 0)]

/-- Definitional unfolding of `unaryPredFormula`. -/
theorem unaryPredFormula_def (P : L.Relations 1) :
    unaryPredFormula P = BoundedFormula.rel P ![Term.var (.inr 0)] := rfl

/-- Unary predicate application $P(c)$ at a constant $c$ as a sentence. -/
def unaryPredAtConst (P : L.Relations 1) (c : L.Constants) : L.Sentence :=
  BoundedFormula.rel P ![constTerm0 c]

/-- Definitional unfolding of `unaryPredAtConst`. -/
theorem unaryPredAtConst_def (P : L.Relations 1) (c : L.Constants) :
    unaryPredAtConst P c = BoundedFormula.rel P ![constTerm0 c] := rfl

@[simp]
theorem substLast_unaryPredFormula (P : L.Relations 1) (c : L.Constants) :
    (unaryPredFormula P).substIdxLast (constTerm0 c) = unaryPredAtConst P c := by
  simp only [unaryPredFormula, unaryPredAtConst, BoundedFormula.substIdxLast_def,
    BoundedFormula.substIdx_rel]
  congr 1; funext i
  rcases Fin.eq_zero i with rfl
  simp [constTerm0_def, Term.relabel]

/-- **Section 1 (Lions and Milk for Unary Predicates and a Constant)**: For unary relation symbols
$\mathrm{Lion}, \mathrm{Milk} \in L.\mathrm{Relations}\ 1$ and a constant
$\mathrm{Cat} \in L.\mathrm{Constants}$,
$\{\forall x\,(\mathrm{Lion}(x) \to \mathrm{Milk}(x)), \mathrm{Lion}(\mathrm{Cat})\} \vdash
\mathrm{Milk}(\mathrm{Cat})$. -/
theorem lions_drink_milk_rel (Lion Milk : L.Relations 1) (Cat : L.Constants) :
    NDSentenceProvable
      ({(unaryPredFormula Lion ⟹ unaryPredFormula Milk).all,
        unaryPredAtConst Lion Cat} : L.Theory)
      (unaryPredAtConst Milk Cat) := by
  have h := lions_drink_milk_fitch (unaryPredFormula Lion) (unaryPredFormula Milk)
    (constTerm0 Cat)
  simpa only [ndSentenceProvable_iff, substLast_unaryPredFormula] using h

end Section1_Introduction

/-! ### 2. Section 4.1: Mortality and Socrates -/

section Section4_1_MortalityAndSocrates

variable {L : Language.{u, v}}

/-- Natural deduction equivalence step ($\lnot\exists x\,M(x) \vdash \forall x\,\lnot M(x)$, line 4
of Section 4.1 Indirect Proof): from $\Gamma \vdash \lnot\exists x\,M(x)$, natural deduction
derives $\Gamma \vdash \forall x\,\lnot M(x)$. -/
theorem ndProvable_all_not_of_not_ex {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {M : L.BoundedFormula Empty (n + 1)} (h : NDProvable Γ M.ex.not) :
    NDProvable Γ M.not.all := by
  refine .allIntro (.notIntro ?_)
  have hlift : NDProvable (insert M (BoundedFormula.liftAt 1 n '' Γ))
      (M.ex.not.liftAt 1 n) :=
    NDProvable.reiterateSubproof M (.liftAt h)
  have hex : NDProvable (insert M (BoundedFormula.liftAt 1 n '' Γ))
      (M.liftAt 1 n).ex := by
    refine .exIntro (Term.var (.inr (Fin.last n))) ?_
    rw [substLast_liftAt0 M]
    exact .premise (Set.mem_insert M _)
  have hcast : M.ex.not.liftAt 1 n = (M.liftAt 1 n).ex.not := by
    simp only [BoundedFormula.ex, BoundedFormula.not, BoundedFormula.liftAt,
      BoundedFormula.mapTermRel, BoundedFormula.castLE_rfl]
    rfl
  rw [hcast] at hlift
  exact .botIntro hex hlift

/-- **Section 4.1 (Mortality and Socrates — Indirect Proof / Proof by Contradiction)**:
From premises $\forall x\,(H(x) \to M(x))$ and $H(s)$, assuming $\lnot\exists x\,M(x)$ (line 3)
derives $\forall x\,\lnot M(x)$ (line 4), $H(s) \to M(s)$ ($\forall\mathrm{E}$, line 5),
$\lnot M(s)$ ($\forall\mathrm{E}$, line 6), $M(s)$ ($\to\mathrm{E}$, line 7), and $\bot$ (line 8),
concluding $\exists x\,M(x)$ by $\lnot\mathrm{I}$ / proof by contradiction (line 9). -/
theorem mortality_socrates_indirect (H M : L.BoundedFormula Empty 1)
    (s : L.Term (Empty ⊕ Fin 0)) :
    NDProvable ({(H ⟹ M).all, H.substIdxLast s} : L.Theory) M.ex := by
  let Γ : L.Theory := {(H ⟹ M).all, H.substIdxLast s}
  let Γ' : L.Theory := insert M.ex.not Γ
  -- Line 3: Assumption ¬∃x M(x)
  have h₃ : NDProvable Γ' M.ex.not := .premise (Set.mem_insert _ _)
  -- Line 4: ∀x ¬M(x) (Def, 3)
  have h₄ : NDProvable Γ' M.not.all := ndProvable_all_not_of_not_ex h₃
  -- Line 5: H(s) → M(s) (∀E, 1)
  have h₅ : NDProvable Γ' (H.substIdxLast s ⟹ M.substIdxLast s) :=
    lions_drink_milk_step3 H M s (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  -- Line 6: ¬M(s) (∀E, 4)
  have h₆ : NDProvable Γ' (M.substIdxLast s).not := by
    have helim := NDProvable.allElim s h₄
    have hnot_eq : M.not.substIdxLast s = (M.substIdxLast s).not := by
      change (M.imp .falsum).substIdx le_rfl s = (M.substIdx le_rfl s).imp .falsum
      rw [BoundedFormula.substIdx_imp, BoundedFormula.substIdx_falsum]
    rwa [hnot_eq] at helim
  -- Line 7: M(s) (→E, 5, 2)
  have h₂ : NDProvable Γ' (H.substIdxLast s) :=
    .premise (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h₇ : NDProvable Γ' (M.substIdxLast s) := .impElim h₅ h₂
  -- Line 8: ⊥ (⊥, 6, 7)
  have h₈ : NDProvable Γ' ⊥ := .botIntro h₇ h₆
  -- Line 9: ∃x M(x) (¬I, 3-8)
  exact .byContra h₈

/-- **Section 4.1 (Mortality and Socrates — Direct Proof)**:
From premises $\forall x\,(H(x) \to M(x))$ (line 1) and $H(s)$ (line 2), natural deduction derives
$H(s) \to M(s)$ ($\forall\mathrm{E}$, line 3), $M(s)$ ($\to\mathrm{E}$, line 4), and
$\exists x\,M(x)$ ($\exists\mathrm{I}$, line 5). -/
theorem mortality_socrates_direct (H M : L.BoundedFormula Empty 1)
    (s : L.Term (Empty ⊕ Fin 0)) :
    NDProvable ({(H ⟹ M).all, H.substIdxLast s} : L.Theory) M.ex := by
  let Γ : L.Theory := {(H ⟹ M).all, H.substIdxLast s}
  -- Line 3: H(s) → M(s) (∀E, 1)
  have h₃ : NDProvable Γ (H.substIdxLast s ⟹ M.substIdxLast s) :=
    lions_drink_milk_step3 H M s (Set.mem_insert _ _)
  -- Line 2: H(s) (Premise)
  have h₂ : NDProvable Γ (H.substIdxLast s) :=
    .premise (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- Line 4: M(s) (→E, 3, 2)
  have h₄ : NDProvable Γ (M.substIdxLast s) := .impElim h₃ h₂
  -- Line 5: ∃x M(x) (∃I, 4)
  exact .exIntro s h₄

/-- **Section 4.1 (Mortality and Socrates for Unary Predicates and a Constant)**:
For unary relation symbols $H, M \in L.\mathrm{Relations}\ 1$ and a constant
$s \in L.\mathrm{Constants}$, $\{\forall x\,(H(x) \to M(x)), H(s)\} \vdash \exists x\,M(x)$. -/
theorem mortality_socrates_rel (H M : L.Relations 1) (s : L.Constants) :
    NDSentenceProvable
      ({(unaryPredFormula H ⟹ unaryPredFormula M).all, unaryPredAtConst H s} : L.Theory)
      (unaryPredFormula M).ex := by
  have h := mortality_socrates_direct (unaryPredFormula H) (unaryPredFormula M) (constTerm0 s)
  simpa only [ndSentenceProvable_iff, substLast_unaryPredFormula] using h

end Section4_1_MortalityAndSocrates

/-! ### 3. Section 4.2: Living Trees -/

section Section4_2_LivingTrees

variable {L : Language.{u, v}}

/-- Natural deduction equivalence step ($\lnot\forall x\,\varphi(x) \vdash
\exists x\,\lnot\varphi(x)$, line 4 of Section 4.2 Indirect Proof). -/
theorem ndProvable_ex_not_of_not_all {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty (n + 1)} (h : NDProvable Γ φ.all.not) :
    NDProvable Γ φ.not.ex := by
  refine .byContra ?_
  have hall_nn : NDProvable (insert φ.not.ex.not Γ) φ.not.not.all :=
    ndProvable_all_not_of_not_ex (.premise (Set.mem_insert _ _))
  have hall : NDProvable (insert φ.not.ex.not Γ) φ.all := by
    refine .allIntro ?_
    have hlift : NDProvable (BoundedFormula.liftAt 1 n '' insert φ.not.ex.not Γ)
        (φ.not.not.all.liftAt 1 n) := .liftAt hall_nn
    have hcast : φ.not.not.all.liftAt 1 n = (φ.not.not.liftAt 1 n).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at hlift
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last n))) hlift
    rw [substLast_liftAt0 φ.not.not] at helim
    exact .notElim helim
  exact .botIntro hall (NDProvable.reiterateSubproof φ.not.ex.not h)

/-- Natural deduction equivalence step ($\lnot(\alpha \to \beta) \vdash \alpha \land \lnot\beta$,
line 6 of Section 4.2 Indirect Proof). -/
theorem ndProvable_and_not_of_not_imp {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α β : L.BoundedFormula Empty n} (h : NDProvable Γ (α ⟹ β).not) :
    NDProvable Γ (α ⊓ β.not) := by
  have hα : NDProvable Γ α := by
    refine .byContra ?_
    have himp : NDProvable (insert α.not Γ) (α ⟹ β) := by
      refine .impIntro (.exFalso ?_)
      exact .botIntro (.premise (Set.mem_insert α _))
        (NDProvable.reiterateSubproof α (.premise (Set.mem_insert α.not Γ)))
    exact .botIntro himp (NDProvable.reiterateSubproof α.not h)
  have hnotβ : NDProvable Γ β.not := by
    refine .notIntro ?_
    have himp : NDProvable (insert β Γ) (α ⟹ β) :=
      .impIntro (NDProvable.reiterateSubproof α (.premise (Set.mem_insert β Γ)))
    exact .botIntro himp (NDProvable.reiterateSubproof β h)
  exact .andIntro hα hnotβ

/-- **Section 4.2 (Living Trees — Indirect Proof / Proof by Contradiction)**:
From premises $\forall x\,(T(x) \to P(x))$ (line 1) and $\forall x\,(P(x) \to L(x))$ (line 2),
assuming $\lnot\forall x\,(T(x) \to L(x))$ (line 3) derives $\exists x\,\lnot(T(x) \to L(x))$
(line 4), instantiates $\lnot(T(a) \to L(a))$ via $\exists\mathrm{E}$ (line 5), derives
$T(a) \land \lnot L(a)$ (line 6), instantiates $T(a) \to P(a)$ and $P(a) \to L(a)$ via
$\forall\mathrm{E}$ (lines 7–8), extracts $T(a)$, $P(a)$, $\lnot L(a)$, $L(a)$ via $\land\mathrm{E}$
and $\to\mathrm{E}$ (lines 9–12), derives $\bot$ (line 13), and concludes
$\forall x\,(T(x) \to L(x))$ by $\lnot\mathrm{I}$ / proof by contradiction (line 14). -/
theorem living_trees_indirect (T P Lf : L.BoundedFormula Empty 1) :
    NDProvable ({(T ⟹ P).all, (P ⟹ Lf).all} : L.Theory) (T ⟹ Lf).all := by
  let Γ : L.Theory := {(T ⟹ P).all, (P ⟹ Lf).all}
  let Γ' : L.Theory := insert (T ⟹ Lf).all.not Γ
  -- Line 3: Assumption ¬∀x (T(x) → L(x))
  have h₃ : NDProvable Γ' (T ⟹ Lf).all.not := .premise (Set.mem_insert _ _)
  -- Line 4: ∃x ¬(T(x) → L(x)) (Def, 3)
  have h₄ : NDProvable Γ' (T ⟹ Lf).not.ex := ndProvable_ex_not_of_not_all h₃
  -- Line 14: ∀x (T(x) → L(x)) (¬I, 3-13)
  refine .byContra ?_
  -- Line 5: ¬(T(a) → L(a)) (∃E, 4)
  refine .exElim ( ψ := (⊥ : L.Sentence) ) h₄ ?_
  let Δ : Set (L.BoundedFormula Empty 1) :=
    insert (T ⟹ Lf).not (BoundedFormula.liftAt 1 0 '' Γ')
  have h₅ : NDProvable Δ (T ⟹ Lf).not := .premise (Set.mem_insert _ _)
  -- Line 6: T(a) ∧ ¬L(a) (EQUIV, 5)
  have h₆ : NDProvable Δ (T ⊓ Lf.not) := ndProvable_and_not_of_not_imp h₅
  -- Line 7: T(a) → P(a) (∀E, 1)
  have h₇ : NDProvable Δ (T ⟹ P) := by
    have h₁ : NDProvable Δ ((T ⟹ P).all.liftAt 1 0) :=
      .premise (.inr ⟨(T ⟹ P).all, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩)
    have hcast : (T ⟹ P).all.liftAt 1 0 = ((T ⟹ P).liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₁
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₁
    rwa [substLast_liftAt0 (T ⟹ P)] at helim
  -- Line 8: P(a) → L(a) (∀E, 2)
  have h₈ : NDProvable Δ (P ⟹ Lf) := by
    have h₂ : NDProvable Δ ((P ⟹ Lf).all.liftAt 1 0) :=
      .premise (.inr ⟨(P ⟹ Lf).all,
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), rfl⟩)
    have hcast : (P ⟹ Lf).all.liftAt 1 0 = ((P ⟹ Lf).liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₂
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₂
    rwa [substLast_liftAt0 (P ⟹ Lf)] at helim
  -- Line 9: T(a) (∧E, 6)
  have h₉ : NDProvable Δ T := .andElimLeft h₆
  -- Line 10: P(a) (→E, 7, 9)
  have h₁₀ : NDProvable Δ P := .impElim h₇ h₉
  -- Line 11: ¬L(a) (∧E, 6)
  have h₁₁ : NDProvable Δ Lf.not := .andElimRight h₆
  -- Line 12: L(a) (→E, 8, 10)
  have h₁₂ : NDProvable Δ Lf := .impElim h₈ h₁₀
  -- Line 13: ⊥ (⊥, 11, 12)
  exact .botIntro h₁₂ h₁₁

/-- **Section 4.2 (Living Trees — Direct Proof)**:
From premises $\forall x\,(T(x) \to P(x))$ (line 1) and $\forall x\,(P(x) \to L(x))$ (line 2),
natural deduction instantiates $T(a) \to P(a)$ ($\forall\mathrm{E}$, line 3) and
$P(a) \to L(a)$ ($\forall\mathrm{E}$, line 4), assumes $T(a)$ (line 5), derives $P(a)$
($\to\mathrm{E}$, line 6) and $L(a)$ ($\to\mathrm{E}$, line 7), discharges $T(a) \to L(a)$
($\to\mathrm{I}$, line 8), and generalizes to $\forall x\,(T(x) \to L(x))$ ($\forall\mathrm{I}$,
line 9). -/
theorem living_trees_direct (T P Lf : L.BoundedFormula Empty 1) :
    NDProvable ({(T ⟹ P).all, (P ⟹ Lf).all} : L.Theory) (T ⟹ Lf).all := by
  let Γ : L.Theory := {(T ⟹ P).all, (P ⟹ Lf).all}
  let Δ : Set (L.BoundedFormula Empty 1) := BoundedFormula.liftAt 1 0 '' Γ
  -- Line 9: ∀x (T(x) → L(x)) (∀I, 8)
  refine .allIntro ?_
  -- Line 3: T(a) → P(a) (∀E, 1)
  have h₃ : NDProvable Δ (T ⟹ P) := by
    have h₁ : NDProvable Δ ((T ⟹ P).all.liftAt 1 0) :=
      .premise ⟨(T ⟹ P).all, Set.mem_insert _ _, rfl⟩
    have hcast : (T ⟹ P).all.liftAt 1 0 = ((T ⟹ P).liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₁
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₁
    rwa [substLast_liftAt0 (T ⟹ P)] at helim
  -- Line 4: P(a) → L(a) (∀E, 2)
  have h₄ : NDProvable Δ (P ⟹ Lf) := by
    have h₂ : NDProvable Δ ((P ⟹ Lf).all.liftAt 1 0) :=
      .premise ⟨(P ⟹ Lf).all, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
    have hcast : (P ⟹ Lf).all.liftAt 1 0 = ((P ⟹ Lf).liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₂
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₂
    rwa [substLast_liftAt0 (P ⟹ Lf)] at helim
  -- Line 8: T(a) → L(a) (→I, 5-7)
  refine .impIntro ?_
  -- Line 5: Assumption T(a)
  have h₅ : NDProvable (insert T Δ) T := .premise (Set.mem_insert T Δ)
  -- Line 6: P(a) (→E, 3, 5)
  have h₆ : NDProvable (insert T Δ) P :=
    .impElim (NDProvable.reiterateSubproof T h₃) h₅
  -- Line 7: L(a) (→E, 4, 6)
  exact .impElim (NDProvable.reiterateSubproof T h₄) h₆

/-- **Section 4.2 (Living Trees for Unary Predicates)**:
For unary relation symbols $T, P, L_{\mathrm{rel}} \in L.\mathrm{Relations}\ 1$,
$\{\forall x\,(T(x) \to P(x)), \forall x\,(P(x) \to L_{\mathrm{rel}}(x))\} \vdash
\forall x\,(T(x) \to L_{\mathrm{rel}}(x))$. -/
theorem living_trees_rel (T P Lrel : L.Relations 1) :
    NDSentenceProvable
      ({(unaryPredFormula T ⟹ unaryPredFormula P).all,
        (unaryPredFormula P ⟹ unaryPredFormula Lrel).all} : L.Theory)
      (unaryPredFormula T ⟹ unaryPredFormula Lrel).all :=
  living_trees_direct (unaryPredFormula T) (unaryPredFormula P) (unaryPredFormula Lrel)

end Section4_2_LivingTrees

/-! ### 4. Section 4.3: Cats and Rabbits -/

section Section4_3_CatsAndRabbits

variable {L : Language.{u, v}}

/-- **Section 4.3 (Cats and Rabbits — Indirect Proof / Proof by Contradiction)**:
From premise $\exists x\,F(x) \lor \exists x\,R(x)$ (line 1), assuming
$\lnot\exists x\,(F(x) \lor R(x))$ (line 2) derives $\forall x\,\lnot(F(x) \lor R(x))$ (line 4),
from which assuming $F(c)$ (line 3) or $R(c)$ yields $\lnot F(c)$ or $\lnot R(c)$ (line 5) and
$\bot$ (line 6), concluding $\exists x\,(F(x) \lor R(x))$ by $\lnot\mathrm{I}$ / proof by
contradiction (line 7). -/
theorem cats_and_rabbits_indirect (F R : L.BoundedFormula Empty 1) :
    NDProvable ({F.ex ⊔ R.ex} : L.Theory) (F ⊔ R).ex := by
  let Γ : L.Theory := {F.ex ⊔ R.ex}
  let Γ' : L.Theory := insert (F ⊔ R).ex.not Γ
  -- Line 2: Assumption ¬∃x (F(x) ∨ R(x))
  have h₂ : NDProvable Γ' (F ⊔ R).ex.not := .premise (Set.mem_insert _ _)
  -- Line 4: ∀x ¬(F(x) ∨ R(x)) (Def, 2)
  have h₄ : NDProvable Γ' (F ⊔ R).not.all := ndProvable_all_not_of_not_ex h₂
  -- Line 1: Premise ∃x F(x) ∨ ∃x R(x)
  have h₁ : NDProvable Γ' (F.ex ⊔ R.ex) :=
    .premise (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- Line 7: ∃x (F(x) ∨ R(x)) (¬I, 2-6)
  refine .byContra ?_
  refine NDProvable.orElimSubproof h₁ ?_ ?_
  · -- Branch ∃x F(x): instantiate F(c) and derive ¬(F(c) ∨ R(c)) and ¬F(c), hence ⊥
    refine .exElim ( ψ := (⊥ : L.Sentence) ) (.premise (Set.mem_insert _ _)) ?_
    let Δ₁ : Set (L.BoundedFormula Empty 1) :=
      insert F (BoundedFormula.liftAt 1 0 '' insert F.ex Γ')
    have h₄_lift : NDProvable Δ₁ ((F ⊔ R).not.all.liftAt 1 0) :=
      NDProvable.reiterateSubproof F (.liftAt (NDProvable.reiterateSubproof F.ex h₄))
    have hcast : (F ⊔ R).not.all.liftAt 1 0 = ((F ⊔ R).not.liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₄_lift
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₄_lift
    rw [substLast_liftAt0 (F ⊔ R).not] at helim
    have hFc : NDProvable Δ₁ F := .premise (Set.mem_insert F _)
    exact .botIntro (.orIntroLeft R hFc) helim
  · -- Branch ∃x R(x): instantiate R(c) and derive ¬(F(c) ∨ R(c)) and ¬R(c), hence ⊥
    refine .exElim ( ψ := (⊥ : L.Sentence) ) (.premise (Set.mem_insert _ _)) ?_
    let Δ₂ : Set (L.BoundedFormula Empty 1) :=
      insert R (BoundedFormula.liftAt 1 0 '' insert R.ex Γ')
    have h₄_lift : NDProvable Δ₂ ((F ⊔ R).not.all.liftAt 1 0) :=
      NDProvable.reiterateSubproof R (.liftAt (NDProvable.reiterateSubproof R.ex h₄))
    have hcast : (F ⊔ R).not.all.liftAt 1 0 = ((F ⊔ R).not.liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast] at h₄_lift
    have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h₄_lift
    rw [substLast_liftAt0 (F ⊔ R).not] at helim
    have hRc : NDProvable Δ₂ R := .premise (Set.mem_insert R _)
    exact .botIntro (.orIntroRight F hRc) helim

/-- **Section 4.3 (Cats and Rabbits — Direct Proof, Left Subproof Lines 2–5)**:
Assuming $\exists x\,F(x)$ (line 2), instantiate $F(c)$ ($\exists\mathrm{E}$, line 3), introduce
$F(c) \lor R(c)$ ($\lor\mathrm{I}$, line 4), and generalize to $\exists x\,(F(x) \lor R(x))$
($\exists\mathrm{I}$, line 5). -/
theorem cats_and_rabbits_direct_left_branch {Γ : L.Theory}
    (F R : L.BoundedFormula Empty 1) :
    NDProvable (insert F.ex Γ) (F ⊔ R).ex := by
  -- Line 3: F(c) (∃E, 2)
  refine .exElim (.premise (Set.mem_insert F.ex Γ)) ?_
  -- Line 4: F(c) ∨ R(c) (∨I, 3)
  have h₄ : NDProvable (insert F (BoundedFormula.liftAt 1 0 '' insert F.ex Γ)) (F ⊔ R) :=
    .orIntroLeft R (.premise (Set.mem_insert F _))
  -- Line 5: ∃x (F(x) ∨ R(x)) (∃I, 4)
  have hcast : ((F ⊔ R).ex.liftAt 1 0) = ((F ⊔ R).liftAt 1 0).ex := by
    change (((F ⊔ R).imp .falsum).all.imp .falsum).liftAt 1 0 =
      (((F ⊔ R).liftAt 1 0).imp .falsum).all.imp .falsum
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  rw [hcast]
  refine .exIntro (Term.var (.inr (Fin.last 0))) ?_
  rwa [substLast_liftAt0 (F ⊔ R)]

/-- **Section 4.3 (Cats and Rabbits — Direct Proof, Right Subproof)**:
Assuming $\exists x\,R(x)$, instantiate $R(c)$ ($\exists\mathrm{E}$), introduce $F(c) \lor R(c)$
($\lor\mathrm{I}$), and generalize to $\exists x\,(F(x) \lor R(x))$ ($\exists\mathrm{I}$). -/
theorem cats_and_rabbits_direct_right_branch {Γ : L.Theory}
    (F R : L.BoundedFormula Empty 1) :
    NDProvable (insert R.ex Γ) (F ⊔ R).ex := by
  refine .exElim (.premise (Set.mem_insert R.ex Γ)) ?_
  have h₄ : NDProvable (insert R (BoundedFormula.liftAt 1 0 '' insert R.ex Γ)) (F ⊔ R) :=
    .orIntroRight F (.premise (Set.mem_insert R _))
  have hcast : ((F ⊔ R).ex.liftAt 1 0) = ((F ⊔ R).liftAt 1 0).ex := by
    change (((F ⊔ R).imp .falsum).all.imp .falsum).liftAt 1 0 =
      (((F ⊔ R).liftAt 1 0).imp .falsum).all.imp .falsum
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  rw [hcast]
  refine .exIntro (Term.var (.inr (Fin.last 0))) ?_
  rwa [substLast_liftAt0 (F ⊔ R)]

/-- **Section 4.3 (Cats and Rabbits — Direct Proof)**:
From premise $\exists x\,F(x) \lor \exists x\,R(x)$, natural deduction derives
$\exists x\,(F(x) \lor R(x))$ by disjunction elimination ($\lor\mathrm{E}$) over the left and right
existential subproofs. -/
theorem cats_and_rabbits_direct (F R : L.BoundedFormula Empty 1) :
    NDProvable ({F.ex ⊔ R.ex} : L.Theory) (F ⊔ R).ex :=
  NDProvable.orElimSubproof (.premise (Set.mem_singleton _))
    (cats_and_rabbits_direct_left_branch F R)
    (cats_and_rabbits_direct_right_branch F R)

/-- **Section 4.3 (Cats and Rabbits — Commuted Conclusion)**:
From premise $\exists x\,F(x) \lor \exists x\,R(x)$ ("some cats have fur or some cats are
rabbits"), natural deduction also derives $\exists x\,(R(x) \lor F(x))$ ("some cats are rabbits or
have fur"). -/
theorem cats_and_rabbits_comm (F R : L.BoundedFormula Empty 1) :
    NDProvable ({F.ex ⊔ R.ex} : L.Theory) (R ⊔ F).ex := by
  have hswap : NDProvable ({F.ex ⊔ R.ex} : L.Theory) (R.ex ⊔ F.ex) :=
    NDProvable.orElimSubproof (.premise (Set.mem_singleton _))
      (.orIntroRight R.ex (.premise (Set.mem_insert _ _)))
      (.orIntroLeft F.ex (.premise (Set.mem_insert _ _)))
  exact hswap.cut
    ((cats_and_rabbits_direct R F).mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))

/-- **Section 4.3 (Cats and Rabbits for Unary Predicates)**:
For unary relation symbols $F, R \in L.\mathrm{Relations}\ 1$,
$\{\exists x\,F(x) \lor \exists x\,R(x)\} \vdash \exists x\,(F(x) \lor R(x))$. -/
theorem cats_and_rabbits_rel (F R : L.Relations 1) :
    NDSentenceProvable
      ({(unaryPredFormula F).ex ⊔ (unaryPredFormula R).ex} : L.Theory)
      (unaryPredFormula F ⊔ unaryPredFormula R).ex :=
  cats_and_rabbits_direct (unaryPredFormula F) (unaryPredFormula R)

end Section4_3_CatsAndRabbits

/-! ### 5. Non-Vacuity, Intended-Domain Instantiations, and Separation Benchmarks -/

section NonVacuityBenchmarks

variable {L : Language.{u, v}}

/-- The empty theory $\emptyset$ derives $\top$ in the natural deduction calculus. -/
theorem ndProvable_top_empty : NDProvable (∅ : L.Theory) (⊤ : L.Sentence) :=
  NDProvable.topIntro

/-- The empty theory $\emptyset$ in any first-order language $L$ is syntactically consistent in
natural deduction ($\emptyset \nvdash \bot$). -/
theorem isConsistent_empty : IsConsistent (∅ : L.Theory) := by
  intro hbot
  have hsound := (NDSentenceProvable.soundness hbot)
  have : Nonempty (ULift.{max u v} Unit) := ⟨⟨()⟩⟩
  let _ : L.Structure (ULift.{max u v} Unit) :=
    { funMap := fun _ _ ↦ ⟨()⟩
      RelMap := fun _ _ ↦ True }
  have : (ULift.{max u v} Unit) ⊨ (∅ : L.Theory) := by
    rw [Theory.model_iff]; intro φ hφ; exact hφ.elim
  exact hsound.realize_sentence (Theory.ModelType.of (∅ : L.Theory) (ULift.{max u v} Unit))

/-- The singleton theory $\{\bot\}$ is syntactically inconsistent ($\{\bot\} \vdash \bot$). -/
theorem not_isConsistent_singleton_bot : ¬ IsConsistent ({(⊥ : L.Sentence)} : L.Theory) :=
  fun h ↦ h (.premise (Set.mem_singleton ⊥))

/-- Concrete joint inhabitation of the Henkin tower, Lindenbaum's Lemma, and the Canonical
Closed-Term Model $\mathfrak{A} = \mathrm{CanonicalTermModel}(T_m)$ on the empty theory
$\emptyset$ over any first-order language $L$: there exists a maximally consistent Henkin extension
$T_m \supseteq T_\omega(\mathrm{Th}(\emptyset))$ in $L_\omega$ whose canonical closed-term model
`CanonicalTermModel T_m` is nonempty and satisfies $T_m$. -/
theorem exists_maximallyConsistent_henkin_canonicalModel_empty (L : Language.{u, v}) :
    ∃ T_m : (OmegaLanguage L).Theory,
      omegaTheory (deductiveClosure (∅ : L.Theory)) ⊆ T_m ∧
      IsMaximallyConsistentTheory T_m ∧
      IsHenkinTheory T_m ∧
      IsDeductivelyClosedTheory T_m ∧
      Nonempty (CanonicalTermModel T_m) ∧
      CanonicalTermModel T_m ⊨ T_m := by
  let T₀ : L.Theory := deductiveClosure (∅ : L.Theory)
  have hcons₀ : IsConsistent T₀ := (isConsistent_deductiveClosure_iff (∅ : L.Theory)).2
    isConsistent_empty
  have hcons_ω : IsConsistent (omegaTheory T₀) :=
    (isConservativeExtension_omegaTheory T₀).isConsistent_iff.2 hcons₀
  obtain ⟨T_m, hsub, hmax⟩ := lindenbaum_lemma (omegaTheory T₀) hcons_ω
  have hhenkin : IsHenkinTheory T_m := (isHenkinTheory_omegaTheory T₀).of_extension hsub
  exact ⟨T_m, hsub, hmax, hhenkin, hmax.isDeductivelyClosedTheory,
    hhenkin.nonempty_canonicalTermModel, canonicalTermModel_models_theory hmax hhenkin⟩

end NonVacuityBenchmarks

end Papers.arxiv_2108_06015
