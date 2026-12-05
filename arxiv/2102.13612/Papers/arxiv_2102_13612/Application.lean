module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Isomorphism

import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part 1): Isomorphic Inverse Hulls $H(S_{T_1}) \simeq* H(S_{T_2})$

This module formalizes the first part of Section 5 (*An application*, lines 536–596) of Beaupré,
Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. Transition matrices `appMatrix1` ($T_1$) and `appMatrix2` ($T_2$) on `Fin 3`.
2. Alternate idempotent set `appAltIdempotents`
   ($\mathcal{O}_2 = \{\theta_a \theta_a^{-1}, \theta_{cb} \theta_{cb}^{-1},
   \theta_c^{-1} \theta_c\}$) and verification of axioms (O1)–(O5)
   (`isMarkovIdempotentSet_appAltIdempotents`).
3. Generation of $H(S_{T_1})$ by the language of $\mathcal{O}_2$
   (`generatesWithZero_hullLanguage_appAltIdempotents`), recovery of $T_2$
   (`recoveredMatrix_appAltAlphabetEquiv`, `appHullLanguageEquivMarkovSemigroup2`), and the
   semigroup isomorphism $H(S_{T_1}) \simeq* H(S_{T_2})$ (`appMarkovInverseHullMulEquiv`).

See `ApplicationDynamics.lean` for the topological entropy separation showing $X_{T_1}$ and
$X_{T_2}$ are not conjugate, as well as the conjugate shifts $T_3, T_4$ with non-isomorphic
inverse hulls.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Transition Matrices $T_1, T_2$ and Domain Calculus in $H(S_T)$ (§5, lines 539–596) -/

/-- The transition matrix $T_1$ on $A_1 = \{a, b, c\}$ (`Fin 3`, Section 5, lines 540–547). -/
def appMatrix1 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 1, 1], ![1, 0, 1], ![0, 1, 0]]
@[simp] theorem appMatrix1_apply (i j : Fin 3) :
    appMatrix1 i j = Matrix.of ![![1, 1, 1], ![1, 0, 1], ![0, 1, 0]] i j := by rfl

/-- The transition matrix $T_2$ on $A_2 = \{x, y, z\}$ (`Fin 3`, Section 5, lines 589–596). -/
def appMatrix2 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 1, 1], ![1, 1, 0], ![0, 1, 0]]
@[simp] theorem appMatrix2_apply (i j : Fin 3) :
    appMatrix2 i j = Matrix.of ![![1, 1, 1], ![1, 1, 0], ![0, 1, 0]] i j := by rfl

theorem isZeroOne_appMatrix1 : appMatrix1.IsZeroOne := by
  rw [Matrix.isZeroOne_iff]; intro i j; simp only [appMatrix1_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem hasNoZeroRows_appMatrix1 : HasNoZeroRows appMatrix1 := by
  rw [hasNoZeroRows_iff]; intro a; simp only [appMatrix1_apply]
  fin_cases a; exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

theorem isZeroOne_appMatrix2 : appMatrix2.IsZeroOne := by
  rw [Matrix.isZeroOne_iff]; intro i j; simp only [appMatrix2_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem hasNoZeroRows_appMatrix2 : HasNoZeroRows appMatrix2 := by
  rw [hasNoZeroRows_iff]; intro a; simp only [appMatrix2_apply]
  fin_cases a; exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

section IdempotentDomainHelpers

variable {A : Type*} {T : Matrix A A ℕ}

/-- The underlying admissible word of a nonzero element of `MarkovSemigroup T`. -/
abbrev markovWord (x : NonzeroElem (MarkovSemigroup T)) : List A :=
  (MarkovSemigroup.languageEquivNonzero.symm x : List A)

theorem markovWord_mem (x : NonzeroElem (MarkovSemigroup T)) :
    markovWord x ∈ markovLanguage T := (MarkovSemigroup.languageEquivNonzero.symm x).2

theorem markovWord_ne_nil (x : NonzeroElem (MarkovSemigroup T)) : markovWord x ≠ [] :=
  ne_nil_of_mem_markovLanguage (markovWord_mem x)

@[simp] theorem markovWord_languageEquivNonzero (w : List A) (hw : w ∈ markovLanguage T) :
    markovWord (MarkovSemigroup.languageEquivNonzero ⟨w, hw⟩) = w := by
  change ((MarkovSemigroup.languageEquivNonzero.symm
    (MarkovSemigroup.languageEquivNonzero ⟨w, hw⟩) : markovLanguage T) : List A) = w
  rw [Equiv.symm_apply_apply]

theorem head_markovWord_languageEquivNonzero (a : A) (t : List A)
    (hw : (a :: t) ∈ markovLanguage T) :
    (markovWord (MarkovSemigroup.languageEquivNonzero ⟨a :: t, hw⟩)).head
      (markovWord_ne_nil _) = a := by
  have h := markovWord_languageEquivNonzero (a :: t) hw; simp [h]

theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide

theorem cons_mem_markovLanguage_iff (hrow : HasNoZeroRows T) (c : A)
    {u : List A} (hu : u ∈ markovLanguage T) :
    (c :: u) ∈ markovLanguage T ↔ T c (u.head (ne_nil_of_mem_markovLanguage hu)) = 1 := by
  rw [show c :: u = [c] ++ u from rfl,
    append_mem_markovLanguage_iff hrow (List.cons_ne_nil c []) (ne_nil_of_mem_markovLanguage hu)]
  simp [singleton_mem_markovLanguage hrow c, hu]

/-- Domain of an idempotent element of `MarkovInverseHull T` as a subset of `S_T \ {0}`. -/
abbrev idempotentDom (e : MarkovInverseHull T) : Set (NonzeroElem (MarkovSemigroup T)) :=
  (e : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom

theorem idempotentDom_def (e : MarkovInverseHull T) :
    idempotentDom e = (e : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom := rfl

theorem coe_eq_leftPartialId_idempotentDom {e : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) :
    (e : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) = leftPartialId (idempotentDom e) :=
  mem_idempotents_op_iff_eq_leftPartialId.mp
    ((InverseSubsemigroup.mem_idempotents_subtype_iff _).mp he)

theorem idempotent_eq_iff_idempotentDom_eq {e f : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) (hf : f ∈ idempotents (MarkovInverseHull T)) :
    e = f ↔ idempotentDom e = idempotentDom f := by
  rw [Subtype.ext_iff, coe_eq_leftPartialId_idempotentDom he,
    coe_eq_leftPartialId_idempotentDom hf, leftPartialId_inj]

theorem naturalLE_idempotent_iff_idempotentDom_subset {e f : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) (hf : f ∈ idempotents (MarkovInverseHull T)) :
    NaturalLE e f ↔ idempotentDom e ⊆ idempotentDom f := by
  rw [InverseSubsemigroup.naturalLE_subtype_iff, coe_eq_leftPartialId_idempotentDom he,
    coe_eq_leftPartialId_idempotentDom hf, naturalLE_leftPartialId_iff]

theorem naturalLT_idempotent_iff_idempotentDom_ssubset {e f : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) (hf : f ∈ idempotents (MarkovInverseHull T)) :
    NaturalLT e f ↔ idempotentDom e ⊂ idempotentDom f := by
  rw [naturalLT_iff, naturalLE_idempotent_iff_idempotentDom_subset he hf,
    Ne, idempotent_eq_iff_idempotentDom_eq he hf, Set.ssubset_iff_subset_ne]

theorem idempotentDom_zero : idempotentDom (0 : MarkovInverseHull T) = ∅ := by
  rw [idempotentDom, coe_zero_zeroInverseHull]; exact dom_zero_partialPerm

theorem idempotentDom_mul {e f : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) (hf : f ∈ idempotents (MarkovInverseHull T)) :
    idempotentDom (e * f) = idempotentDom e ∩ idempotentDom f := by
  refine leftPartialId_inj.mp ?_
  rw [← coe_eq_leftPartialId_idempotentDom (mul_mem_idempotents he hf),
    InverseSubsemigroup.coe_mul, coe_eq_leftPartialId_idempotentDom he,
    coe_eq_leftPartialId_idempotentDom hf, leftPartialId_mul_leftPartialId]

theorem idempotent_mul_eq_zero_iff_disjoint {e f : MarkovInverseHull T}
    (he : e ∈ idempotents (MarkovInverseHull T)) (hf : f ∈ idempotents (MarkovInverseHull T)) :
    e * f = 0 ↔ Disjoint (idempotentDom e) (idempotentDom f) := by
  rw [idempotent_eq_iff_idempotentDom_eq (mul_mem_idempotents he hf) zero_mem_idempotents,
    idempotentDom_mul he hf, idempotentDom_zero, Set.disjoint_iff_inter_eq_empty]

theorem idempotentDom_markovRangeIdempotent (hrow : HasNoZeroRows T) (a : A) :
    idempotentDom (markovRangeIdempotent hrow a) =
      {y : NonzeroElem (MarkovSemigroup T) | ∃ x ∈ markovLanguage T, markovWord y = a :: x} := by
  rw [idempotentDom, coe_markovRangeIdempotent, dom_unop_leftPartialId]

theorem idempotentDom_markovDomainIdempotent (hrow : HasNoZeroRows T) (a : A) :
    idempotentDom (markovDomainIdempotent hrow a) =
      {x : NonzeroElem (MarkovSemigroup T) | (a :: markovWord x) ∈ markovLanguage T} := by
  rw [← markovDomainProd_singleton hrow a, idempotentDom,
    dom_unop_markovDomainProd_of_ne_nil hrow (List.cons_ne_nil a [])]; ext x; simp

theorem idempotentDom_markovTheta_mul_star_self {u : List A} (hu : u ∈ markovLanguage T) :
    idempotentDom (markovTheta u hu * star (markovTheta u hu)) =
      {y : NonzeroElem (MarkovSemigroup T) | ∃ x ∈ markovLanguage T, markovWord y = u ++ x} := by
  rw [idempotentDom, markovTheta_mul_star_self, dom_unop_leftPartialId]

end IdempotentDomainHelpers

/-! ### 2. The Alternate Idempotent Set $\mathcal{O}_2 \subseteq H(S_{T_1})$ (§5, lines 576–587) -/

/-- The two-letter word $c b = [2, 1]$ belongs to $L_{T_1}$. -/
theorem word_cb_mem_appMatrix1 : ([2, 1] : List (Fin 3)) ∈ markovLanguage appMatrix1 := by
  rw [pair_mem_markovLanguage_iff hasNoZeroRows_appMatrix1, appMatrix1_apply]; rfl

/-- The generator $\theta_{cb} \in H(S_{T_1})$ associated with $c b = [2, 1] \in L_{T_1}$. -/
noncomputable def appThetaCB : MarkovInverseHull appMatrix1 :=
  markovTheta [2, 1] word_cb_mem_appMatrix1
theorem appThetaCB_def : appThetaCB = markovTheta [2, 1] word_cb_mem_appMatrix1 := by rfl

/-- The idempotent $e_x = \theta_a \theta_a^{-1} \in \mathcal{O}_2$ (Section 5, line 576). -/
noncomputable def appIdemEx : MarkovInverseHull appMatrix1 :=
  markovRangeIdempotent hasNoZeroRows_appMatrix1 0
theorem appIdemEx_def : appIdemEx = markovRangeIdempotent hasNoZeroRows_appMatrix1 0 := by rfl

/-- The idempotent $e_y = \theta_{cb} \theta_{cb}^{-1} \in \mathcal{O}_2$ (Section 5, line 576). -/
noncomputable def appIdemEy : MarkovInverseHull appMatrix1 := appThetaCB * star appThetaCB
theorem appIdemEy_def : appIdemEy = appThetaCB * star appThetaCB := by rfl

/-- The idempotent $e_z = \theta_c^{-1} \theta_c \in \mathcal{O}_2$ (Section 5, line 576). -/
noncomputable def appIdemEz : MarkovInverseHull appMatrix1 :=
  markovDomainIdempotent hasNoZeroRows_appMatrix1 2
theorem appIdemEz_def : appIdemEz = markovDomainIdempotent hasNoZeroRows_appMatrix1 2 := by rfl

/-- The alternate idempotent set
$\mathcal{O}_2 = \{\theta_a \theta_a^{-1}, \theta_{cb} \theta_{cb}^{-1}, \theta_c^{-1} \theta_c\}$
in $H(S_{T_1})$ (Section 5, line 576). -/
noncomputable def appAltIdempotents : Set (MarkovInverseHull appMatrix1) :=
  {appIdemEx, appIdemEy, appIdemEz}
theorem appAltIdempotents_def : appAltIdempotents = {appIdemEx, appIdemEy, appIdemEz} := by rfl

@[simp] theorem mem_appAltIdempotents_iff {e : MarkovInverseHull appMatrix1} :
    e ∈ appAltIdempotents ↔ e = appIdemEx ∨ e = appIdemEy ∨ e = appIdemEz := by
  simp [appAltIdempotents]

theorem appIdemEx_mem_idempotents : appIdemEx ∈ idempotents (MarkovInverseHull appMatrix1) :=
  markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 0

theorem appIdemEy_mem_idempotents : appIdemEy ∈ idempotents (MarkovInverseHull appMatrix1) :=
  mul_star_self_mem_idempotents appThetaCB

theorem appIdemEz_mem_idempotents : appIdemEz ∈ idempotents (MarkovInverseHull appMatrix1) :=
  markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2

theorem appAltIdempotents_subset_idempotents :
    appAltIdempotents ⊆ idempotents (MarkovInverseHull appMatrix1) := by
  rintro e (rfl | rfl | rfl)
  exacts [appIdemEx_mem_idempotents, appIdemEy_mem_idempotents, appIdemEz_mem_idempotents]

private lemma appMatrix1_zero_row (j : Fin 3) : appMatrix1 0 j = 1 := by
  rw [appMatrix1_apply]; fin_cases j <;> rfl
private lemma appMatrix1_one_row_iff (j : Fin 3) : appMatrix1 1 j = 1 ↔ j ≠ 1 := by
  rw [appMatrix1_apply]; fin_cases j <;> decide
private lemma appMatrix1_two_row_iff (j : Fin 3) : appMatrix1 2 j = 1 ↔ j = 1 := by
  rw [appMatrix1_apply]; fin_cases j <;> decide

private lemma idempotentDom_domain_zero_appMatrix1 :
    idempotentDom (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) = Set.univ := by
  rw [idempotentDom_markovDomainIdempotent]; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 0 (markovWord_mem x)]
  exact appMatrix1_zero_row _

private lemma idempotentDom_domain_one_appMatrix1 :
    idempotentDom (markovDomainIdempotent hasNoZeroRows_appMatrix1 1) =
      {x | (markovWord x).head (markovWord_ne_nil x) ≠ 1} := by
  rw [idempotentDom_markovDomainIdempotent]; ext x; simp only [Set.mem_ofPred_eq]
  rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 1 (markovWord_mem x),
    appMatrix1_one_row_iff]

private lemma idempotentDom_appIdemEz :
    idempotentDom appIdemEz = {x | (markovWord x).head (markovWord_ne_nil x) = 1} := by
  rw [appIdemEz_def, idempotentDom_markovDomainIdempotent]; ext x; simp only [Set.mem_ofPred_eq]
  rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 2 (markovWord_mem x),
    appMatrix1_two_row_iff]

private lemma idempotentDom_appIdemEx :
    idempotentDom appIdemEx = {y | ∃ x ∈ markovLanguage appMatrix1, markovWord y = 0 :: x} :=
  idempotentDom_markovRangeIdempotent hasNoZeroRows_appMatrix1 0

private lemma idempotentDom_appIdemEy :
    idempotentDom appIdemEy = {y | ∃ x ∈ markovLanguage appMatrix1, markovWord y = [2, 1] ++ x} :=
  idempotentDom_markovTheta_mul_star_self word_cb_mem_appMatrix1

private lemma word_aa_mem_appMatrix1 : ([0, 0] : List (Fin 3)) ∈ markovLanguage appMatrix1 := by
  rw [pair_mem_markovLanguage_iff hasNoZeroRows_appMatrix1, appMatrix1_apply]; rfl

private lemma elem_aa_mem_idempotentDom_appIdemEx :
    MarkovSemigroup.languageEquivNonzero ⟨[0, 0], word_aa_mem_appMatrix1⟩ ∈
      idempotentDom appIdemEx := by
  rw [idempotentDom_appIdemEx, Set.mem_ofPred_eq, markovWord_languageEquivNonzero]
  exact ⟨[0], singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 0, rfl⟩

private lemma elem_b_mem_idempotentDom_appIdemEz :
    MarkovSemigroup.languageEquivNonzero
      ⟨[1], singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 1⟩ ∈ idempotentDom appIdemEz := by
  rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq, head_markovWord_languageEquivNonzero]

private lemma head_eq_zero_of_mem_idempotentDom_appIdemEx
    {y : NonzeroElem (MarkovSemigroup appMatrix1)} (hy : y ∈ idempotentDom appIdemEx) :
    (markovWord y).head (markovWord_ne_nil y) = 0 := by
  rw [idempotentDom_appIdemEx, Set.mem_ofPred_eq] at hy; rcases hy with ⟨x, _, hyx⟩; simp [hyx]

private lemma head_eq_two_of_mem_idempotentDom_appIdemEy
    {y : NonzeroElem (MarkovSemigroup appMatrix1)} (hy : y ∈ idempotentDom appIdemEy) :
    (markovWord y).head (markovWord_ne_nil y) = 2 := by
  rw [idempotentDom_appIdemEy, Set.mem_ofPred_eq] at hy; rcases hy with ⟨x, _, hyx⟩; simp [hyx]

private lemma head_eq_two_of_mem_idempotentDom_range_two
    {y : NonzeroElem (MarkovSemigroup appMatrix1)}
    (hy : y ∈ idempotentDom (markovRangeIdempotent hasNoZeroRows_appMatrix1 2)) :
    (markovWord y).head (markovWord_ne_nil y) = 2 := by
  rw [idempotentDom_markovRangeIdempotent, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨x, _, hyx⟩; simp [hyx]

theorem appIdemEx_ne_zero : appIdemEx ≠ 0 :=
  markovRangeIdempotent_ne_zero hasNoZeroRows_appMatrix1 0

theorem appIdemEy_ne_zero : appIdemEy ≠ 0 := by
  rw [appIdemEy_def, Ne, mul_star_self_eq_zero_iff, appThetaCB_def]
  exact markovTheta_ne_zero hasNoZeroRows_appMatrix1 word_cb_mem_appMatrix1

theorem appIdemEz_ne_zero : appIdemEz ≠ 0 :=
  markovDomainIdempotent_ne_zero hasNoZeroRows_appMatrix1 2

theorem ne_zero_of_mem_appAltIdempotents {e : MarkovInverseHull appMatrix1}
    (he : e ∈ appAltIdempotents) : e ≠ 0 := by
  rcases he with rfl | rfl | rfl; exacts [appIdemEx_ne_zero, appIdemEy_ne_zero, appIdemEz_ne_zero]

theorem appIdemEx_mul_appIdemEy : appIdemEx * appIdemEy = 0 := by
  rw [idempotent_mul_eq_zero_iff_disjoint appIdemEx_mem_idempotents appIdemEy_mem_idempotents,
    Set.disjoint_left]; intro y hyx hyy
  exact absurd ((head_eq_zero_of_mem_idempotentDom_appIdemEx hyx).symm.trans
    (head_eq_two_of_mem_idempotentDom_appIdemEy hyy)) (by decide)

theorem appIdemEx_mul_appIdemEz : appIdemEx * appIdemEz = 0 := by
  rw [idempotent_mul_eq_zero_iff_disjoint appIdemEx_mem_idempotents appIdemEz_mem_idempotents,
    Set.disjoint_left]; intro y hyx hyz
  rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq] at hyz
  exact absurd ((head_eq_zero_of_mem_idempotentDom_appIdemEx hyx).symm.trans hyz) (by decide)

theorem appIdemEy_mul_appIdemEz : appIdemEy * appIdemEz = 0 := by
  rw [idempotent_mul_eq_zero_iff_disjoint appIdemEy_mem_idempotents appIdemEz_mem_idempotents,
    Set.disjoint_left]; intro y hyy hyz
  rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq] at hyz
  exact absurd ((head_eq_two_of_mem_idempotentDom_appIdemEy hyy).symm.trans hyz) (by decide)

/-- Axiom (O1) for $\mathcal{O}_2$: the elements of `appAltIdempotents` are mutually orthogonal
(Section 5, line 576). -/
theorem isMutuallyOrthogonal_appAltIdempotents : IsMutuallyOrthogonal appAltIdempotents := by
  have hcomm : ∀ {e f : MarkovInverseHull appMatrix1}, e ∈ appAltIdempotents →
      f ∈ appAltIdempotents → e * f = 0 → f * e = 0 := fun he hf h0 ↦
    (InverseSemigroup.comm_of_idempotent
      (mem_idempotents_iff.mp (appAltIdempotents_subset_idempotents hf))
      (mem_idempotents_iff.mp (appAltIdempotents_subset_idempotents he))).trans h0
  rw [isMutuallyOrthogonal_iff]; rintro e (rfl | rfl | rfl) f (rfl | rfl | rfl) hne
  exacts [(hne rfl).elim, appIdemEx_mul_appIdemEy, appIdemEx_mul_appIdemEz,
    hcomm (by simp) (by simp) appIdemEx_mul_appIdemEy, (hne rfl).elim, appIdemEy_mul_appIdemEz,
    hcomm (by simp) (by simp) appIdemEx_mul_appIdemEz,
    hcomm (by simp) (by simp) appIdemEy_mul_appIdemEz, (hne rfl).elim]

private lemma naturalLT_domain_zero_of_notMem {e : MarkovInverseHull appMatrix1}
    (he : e ∈ idempotents (MarkovInverseHull appMatrix1))
    {x : NonzeroElem (MarkovSemigroup appMatrix1)} (hx : x ∉ idempotentDom e) :
    NaturalLT e (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) := by
  rw [naturalLT_idempotent_iff_idempotentDom_ssubset he
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 0),
    idempotentDom_domain_zero_appMatrix1, Set.ssubset_univ_iff]
  exact fun hEq ↦ hx (hEq.symm ▸ Set.mem_univ x)

private lemma naturalLT_of_idempotentDom_subset_of_notMem {e f : MarkovInverseHull appMatrix1}
    (he : e ∈ idempotents (MarkovInverseHull appMatrix1))
    (hf : f ∈ idempotents (MarkovInverseHull appMatrix1))
    (hsub : idempotentDom e ⊆ idempotentDom f)
    {x : NonzeroElem (MarkovSemigroup appMatrix1)}
    (hxf : x ∈ idempotentDom f) (hxe : x ∉ idempotentDom e) : NaturalLT e f :=
  (naturalLT_idempotent_iff_idempotentDom_ssubset he hf).mpr
    (ssubset_iff_subset_not_subset.mpr ⟨hsub, fun h ↦ hxe (h hxf)⟩)

private abbrev appSingletonElem (a : Fin 3) : NonzeroElem (MarkovSemigroup appMatrix1) :=
  MarkovSemigroup.languageEquivNonzero
    ⟨[a], singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 a⟩

private lemma head_markovWord_appSingletonElem (a : Fin 3) :
    (markovWord (appSingletonElem a)).head (markovWord_ne_nil _) = a :=
  head_markovWord_languageEquivNonzero a []
    (singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 a)

private lemma naturalLT_appIdemEx_domain_zero :
    NaturalLT appIdemEx (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) :=
  naturalLT_domain_zero_of_notMem appIdemEx_mem_idempotents (x := appSingletonElem 1) fun h ↦ by
    have h0 := head_eq_zero_of_mem_idempotentDom_appIdemEx h
    rw [head_markovWord_appSingletonElem] at h0; exact absurd h0 (by decide)

private lemma naturalLT_appIdemEy_domain_zero :
    NaturalLT appIdemEy (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) :=
  naturalLT_domain_zero_of_notMem appIdemEy_mem_idempotents (x := appSingletonElem 1) fun h ↦ by
    have h2 := head_eq_two_of_mem_idempotentDom_appIdemEy h
    rw [head_markovWord_appSingletonElem] at h2; exact absurd h2 (by decide)

private lemma naturalLT_appIdemEz_domain_zero :
    NaturalLT appIdemEz (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) :=
  naturalLT_domain_zero_of_notMem appIdemEz_mem_idempotents (x := appSingletonElem 0) fun h ↦ by
    rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq, head_markovWord_appSingletonElem] at h
    exact absurd h (by decide)

private lemma naturalLT_appIdemEx_domain_one :
    NaturalLT appIdemEx (markovDomainIdempotent hasNoZeroRows_appMatrix1 1) :=
  naturalLT_of_idempotentDom_subset_of_notMem appIdemEx_mem_idempotents
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1)
    (fun _ hy ↦ by
      rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
        head_eq_zero_of_mem_idempotentDom_appIdemEx hy]; decide)
    (by rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
          head_markovWord_appSingletonElem (2 : Fin 3)]; decide)
    fun h ↦ by
      have h0 := head_eq_zero_of_mem_idempotentDom_appIdemEx h
      rw [head_markovWord_appSingletonElem] at h0; exact absurd h0 (by decide)

private lemma naturalLT_appIdemEy_domain_one :
    NaturalLT appIdemEy (markovDomainIdempotent hasNoZeroRows_appMatrix1 1) :=
  naturalLT_of_idempotentDom_subset_of_notMem appIdemEy_mem_idempotents
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1)
    (fun _ hy ↦ by
      rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
        head_eq_two_of_mem_idempotentDom_appIdemEy hy]; decide)
    (by rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
          head_markovWord_appSingletonElem (0 : Fin 3)]; decide)
    fun h ↦ by
      have h2 := head_eq_two_of_mem_idempotentDom_appIdemEy h
      rw [head_markovWord_appSingletonElem] at h2; exact absurd h2 (by decide)

private lemma naturalLT_appIdemEy_range_two :
    NaturalLT appIdemEy (markovRangeIdempotent hasNoZeroRows_appMatrix1 2) :=
  naturalLT_of_idempotentDom_subset_of_notMem appIdemEy_mem_idempotents
    (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2)
    (fun y hy ↦ by
      rw [idempotentDom_appIdemEy, Set.mem_ofPred_eq] at hy; rcases hy with ⟨x, _, hyx⟩
      rw [idempotentDom_markovRangeIdempotent, Set.mem_ofPred_eq]
      exact ⟨1 :: x, right_mem_markovLanguage_of_append (u := [2]) (List.cons_ne_nil 1 x)
        (hyx ▸ markovWord_mem y), hyx⟩)
    (x := MarkovSemigroup.languageEquivNonzero ⟨[2, 1], word_cb_mem_appMatrix1⟩)
    (by rw [idempotentDom_markovRangeIdempotent, Set.mem_ofPred_eq, markovWord_languageEquivNonzero]
        exact ⟨[1], singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 1, rfl⟩)
    fun hmem ↦ by
      rw [idempotentDom_appIdemEy, Set.mem_ofPred_eq, markovWord_languageEquivNonzero] at hmem
      rcases hmem with ⟨x, hx, hEq⟩
      exact ne_nil_of_mem_markovLanguage hx (by simpa using hEq.symm)

private lemma naturalLT_range_two_domain_one :
    NaturalLT (markovRangeIdempotent hasNoZeroRows_appMatrix1 2)
      (markovDomainIdempotent hasNoZeroRows_appMatrix1 1) :=
  naturalLT_of_idempotentDom_subset_of_notMem
    (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2)
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1)
    (fun _ hy ↦ by
      rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
        head_eq_two_of_mem_idempotentDom_range_two hy]; decide)
    (by rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
          head_markovWord_appSingletonElem (0 : Fin 3)]; decide)
    fun h ↦ by
      have h2 := head_eq_two_of_mem_idempotentDom_range_two h
      rw [head_markovWord_appSingletonElem] at h2; exact absurd h2 (by decide)

private lemma naturalLT_domain_one_domain_zero :
    NaturalLT (markovDomainIdempotent hasNoZeroRows_appMatrix1 1)
      (markovDomainIdempotent hasNoZeroRows_appMatrix1 0) :=
  naturalLT_domain_zero_of_notMem
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1)
    (x := appSingletonElem 1) fun hmem ↦ by
    rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
      head_markovWord_appSingletonElem] at hmem; exact hmem rfl

private lemma markovDomainProd_appMatrix1_classification (xs : List (Fin 3)) :
    markovDomainProd hasNoZeroRows_appMatrix1 xs = 0 ∨
    markovDomainProd hasNoZeroRows_appMatrix1 xs =
      markovDomainIdempotent hasNoZeroRows_appMatrix1 0 ∨
    markovDomainProd hasNoZeroRows_appMatrix1 xs =
      markovDomainIdempotent hasNoZeroRows_appMatrix1 1 ∨
    markovDomainProd hasNoZeroRows_appMatrix1 xs = appIdemEz := by
  have hd0 := markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 0
  have hd1 := markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1
  have hd2 := appIdemEz_mem_idempotents
  have hmul_d0 : ∀ e ∈ idempotents (MarkovInverseHull appMatrix1),
      markovDomainIdempotent hasNoZeroRows_appMatrix1 0 * e = e := fun e he ↦ by
    rw [idempotent_eq_iff_idempotentDom_eq (mul_mem_idempotents hd0 he) he,
      idempotentDom_mul hd0 he, idempotentDom_domain_zero_appMatrix1, Set.univ_inter]
  have hmul_d1_d2 : markovDomainIdempotent hasNoZeroRows_appMatrix1 1 * appIdemEz = 0 := by
    rw [idempotent_mul_eq_zero_iff_disjoint hd1 hd2, Set.disjoint_left]; intro x hx1 hx2
    rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq] at hx1
    rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq] at hx2; exact hx1 hx2
  induction xs with
  | nil => exact Or.inl (markovDomainProd_nil hasNoZeroRows_appMatrix1)
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rw [markovDomainProd_singleton]; rcases fin3_cases a with rfl | rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr appIdemEz_def.symm))]
    · rw [markovDomainProd_cons_of_ne_nil hasNoZeroRows_appMatrix1 a (List.cons_ne_nil b t')]
      rcases fin3_cases a with rfl | rfl | rfl
      · rwa [hmul_d0 _ (markovDomainProd_mem_idempotents hasNoZeroRows_appMatrix1 _)]
      · rcases ih with h0 | h0 | h1 | h2
        · rw [h0, mul_zero]; exact Or.inl rfl
        · rw [h0, InverseSemigroup.comm_of_idempotent (mem_idempotents_iff.mp hd1)
            (mem_idempotents_iff.mp hd0), hmul_d0 _ hd1]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [h1, mem_idempotents_iff.mp hd1]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [h2, hmul_d1_d2]; exact Or.inl rfl
      · rw [← appIdemEz_def]; rcases ih with h0 | h0 | h1 | h2
        · rw [h0, mul_zero]; exact Or.inl rfl
        · rw [h0, InverseSemigroup.comm_of_idempotent (mem_idempotents_iff.mp hd2)
            (mem_idempotents_iff.mp hd0), hmul_d0 _ hd2]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [h1, InverseSemigroup.comm_of_idempotent (mem_idempotents_iff.mp hd2)
            (mem_idempotents_iff.mp hd1), hmul_d1_d2]; exact Or.inl rfl
        · rw [h2, mem_idempotents_iff.mp hd2]; exact Or.inr (Or.inr (Or.inr rfl))

private lemma markovNormalForm_appMatrix1_classification (s : List (Fin 3))
    (hs : s ∈ markovLanguageWithOne appMatrix1) {xs : List (Fin 3)} (hxs : xs ≠ []) :
    let τ := markovNormalForm hasNoZeroRows_appMatrix1 s hs xs s hs
    τ = markovDomainIdempotent hasNoZeroRows_appMatrix1 0 ∨
    τ = markovDomainIdempotent hasNoZeroRows_appMatrix1 1 ∨
    τ = markovRangeIdempotent hasNoZeroRows_appMatrix1 2 ∨
    NaturalLE τ appIdemEx ∨ NaturalLE τ appIdemEy ∨ NaturalLE τ appIdemEz := by
  intro τ
  have hτ_idem := markovNormalForm_self_mem_idempotents hasNoZeroRows_appMatrix1 s hs xs
  by_cases hτ0 : τ = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hτ0 ▸ naturalLE_zero_left appIdemEx))))
  rcases s with _ | ⟨a, s'⟩
  · have hτ_eq := markovNormalForm_nil_nil hasNoZeroRows_appMatrix1 hs xs hs
    rcases markovDomainProd_appMatrix1_classification xs with h0 | hd0 | hd1 | hd2
    exacts [(hτ0 (hτ_eq.trans h0)).elim, Or.inl (hτ_eq.trans hd0),
      Or.inr (Or.inl (hτ_eq.trans hd1)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hτ_eq.trans hd2) ▸ NaturalLE.refl _)))))]
  · rcases fin3_cases a with rfl | rfl | rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [naturalLE_idempotent_iff_idempotentDom_subset hτ_idem appIdemEx_mem_idempotents]
      intro x hx
      rw [idempotentDom, dom_unop_markovNormalForm hasNoZeroRows_appMatrix1 _ hs hxs _ hs,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨u, hu, hxu, hsu, _⟩; rw [idempotentDom_appIdemEx, Set.mem_ofPred_eq]
      exact ⟨s' ++ u, right_mem_markovLanguage_of_append (u := [0])
        (List.append_ne_nil_of_right_ne_nil s' (ne_nil_of_mem_markovLanguage hu))
        (by simpa using hsu), by simpa [List.cons_append] using hxu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      rw [naturalLE_idempotent_iff_idempotentDom_subset hτ_idem appIdemEz_mem_idempotents]
      intro x hx
      rw [idempotentDom, dom_unop_markovNormalForm hasNoZeroRows_appMatrix1 _ hs hxs _ hs,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨u, _, hxu, _, _⟩; rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq]; simp [hxu]
    · rcases s' with _ | ⟨d, s''⟩
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [idempotent_eq_iff_idempotentDom_eq hτ_idem
          (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2)]
        have hdom_ne : (idempotentDom τ).Nonempty := by
          rwa [idempotentDom, ← ne_zero_iff_dom_unop_nonempty, ← coe_zero_zeroInverseHull,
            Ne, ← Subtype.ext_iff]
        rcases hdom_ne with ⟨x₀, hx₀⟩
        change x₀ ∈ (markovNormalForm hasNoZeroRows_appMatrix1 [2] hs xs [2] hs :
          (PartialPerm _)ᵐᵒᵖ).unop.dom at hx₀
        rw [dom_unop_markovNormalForm hasNoZeroRows_appMatrix1 [2] hs hxs [2] hs,
          Set.mem_ofPred_eq] at hx₀
        rcases hx₀ with ⟨u₀, hu₀, _, h2u₀, hxs_u₀⟩
        have hu₀_head : u₀.head (ne_nil_of_mem_markovLanguage hu₀) = 1 := by
          rwa [List.singleton_append, cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 2 hu₀,
            appMatrix1_two_row_iff] at h2u₀
        have hxs_ne1 : ∀ c ∈ xs, c ≠ 1 := fun c hc hc1 ↦ by
          have hcu₀ := hxs_u₀ c hc
          rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 c hu₀, hc1, hu₀_head,
            appMatrix1_apply] at hcu₀
          exact absurd hcu₀ (by decide)
        ext x
        change x ∈ (markovNormalForm hasNoZeroRows_appMatrix1 [2] hs xs [2] hs :
          (PartialPerm _)ᵐᵒᵖ).unop.dom ↔ _
        rw [dom_unop_markovNormalForm hasNoZeroRows_appMatrix1 [2] hs hxs [2] hs,
          idempotentDom_markovRangeIdempotent, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        refine ⟨fun ⟨u, hu, hxu, _, _⟩ ↦ ⟨u, hu, hxu⟩, fun ⟨u, hu, hxu⟩ ↦ ?_⟩
        have h2u : (2 :: u) ∈ markovLanguage appMatrix1 := hxu ▸ markovWord_mem x
        have hu_head : u.head (ne_nil_of_mem_markovLanguage hu) = 1 := by
          rwa [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 2 hu,
            appMatrix1_two_row_iff] at h2u
        refine ⟨u, hu, hxu, h2u, fun c hc ↦ ?_⟩
        rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 c hu, hu_head, appMatrix1_apply]
        rcases fin3_cases c with rfl | rfl | rfl; exacts [rfl, (hxs_ne1 _ hc rfl).elim, rfl]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        have hs_mem := (mem_markovLanguageWithOne_iff.mp hs).resolve_left (List.cons_ne_nil _ _)
        have hds''_mem :=
          right_mem_markovLanguage_of_append (u := [2]) (List.cons_ne_nil d s'') hs_mem
        have hd1 : d = 1 := by
          have h2d := (cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix1 2 hds''_mem).mp hs_mem
          rwa [List.head_cons, appMatrix1_two_row_iff] at h2d
        subst hd1
        rw [naturalLE_idempotent_iff_idempotentDom_subset hτ_idem appIdemEy_mem_idempotents]
        intro x hx
        rw [idempotentDom, dom_unop_markovNormalForm hasNoZeroRows_appMatrix1 _ hs hxs _ hs,
          Set.mem_ofPred_eq] at hx
        rcases hx with ⟨u, hu, hxu, hsu, _⟩; rw [idempotentDom_appIdemEy, Set.mem_ofPred_eq]
        exact ⟨s'' ++ u, right_mem_markovLanguage_of_append (u := [2, 1])
          (List.append_ne_nil_of_right_ne_nil s'' (ne_nil_of_mem_markovLanguage hu))
          (by simpa using hsu), by simpa [List.cons_append] using hxu⟩

private lemma appMatrix1_idempotent_classification {τ : MarkovInverseHull appMatrix1}
    (hτ : τ ∈ idempotents (MarkovInverseHull appMatrix1)) :
    τ = markovDomainIdempotent hasNoZeroRows_appMatrix1 0 ∨
    τ = markovDomainIdempotent hasNoZeroRows_appMatrix1 1 ∨
    τ = markovRangeIdempotent hasNoZeroRows_appMatrix1 2 ∨
    NaturalLE τ appIdemEx ∨ NaturalLE τ appIdemEy ∨ NaturalLE τ appIdemEz := by
  by_cases hτ0 : τ = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hτ0 ▸ naturalLE_zero_left appIdemEx))))
  · obtain ⟨s, hs, xs, hxs, rfl⟩ :=
      exists_idempotent_markovNormalForm_of_ne_zero hasNoZeroRows_appMatrix1 hτ hτ0
    exact markovNormalForm_appMatrix1_classification s hs hxs

/-- Axiom (O2) for $\mathcal{O}_2$: every idempotent of $H(S_{T_1})$ is comparable to some element
of `appAltIdempotents` (Section 5, line 576). -/
theorem comparable_appAltIdempotents {τ : MarkovInverseHull appMatrix1}
    (hτ : τ ∈ idempotents (MarkovInverseHull appMatrix1)) :
    ∃ f ∈ appAltIdempotents, NaturalLE τ f ∨ NaturalLE f τ := by
  rcases appMatrix1_idempotent_classification hτ with rfl | rfl | rfl | hx | hy | hz
  exacts [⟨appIdemEx, by simp, Or.inr naturalLT_appIdemEx_domain_zero.naturalLE⟩,
    ⟨appIdemEx, by simp, Or.inr naturalLT_appIdemEx_domain_one.naturalLE⟩,
    ⟨appIdemEy, by simp, Or.inr naturalLT_appIdemEy_range_two.naturalLE⟩,
    ⟨appIdemEx, by simp, Or.inl hx⟩, ⟨appIdemEy, by simp, Or.inl hy⟩,
    ⟨appIdemEz, by simp, Or.inl hz⟩]

/-- Exact classification of $\mathcal{O}_2^{\uparrow} \setminus \mathcal{O}_2$ in $H(S_{T_1})$
(Section 5, line 578). -/
theorem idempotentUpset_sdiff_appAltIdempotents_eq :
    idempotentUpset appAltIdempotents \ appAltIdempotents =
      {markovDomainIdempotent hasNoZeroRows_appMatrix1 0,
       markovDomainIdempotent hasNoZeroRows_appMatrix1 1,
       markovRangeIdempotent hasNoZeroRows_appMatrix1 2} := by
  ext τ
  rw [isMutuallyOrthogonal_appAltIdempotents.mem_upset_sdiff_iff
    appAltIdempotents_subset_idempotents (fun _ he ↦ ne_zero_of_mem_appAltIdempotents he)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hnot : ∀ {e f : MarkovInverseHull appMatrix1}, e ∈ appAltIdempotents →
      f ∈ appAltIdempotents → NaturalLT e τ → NaturalLE τ f → False := fun he hf hlt hle ↦
    have hEq := isMutuallyOrthogonal_appAltIdempotents.eq_of_naturalLE
      appAltIdempotents_subset_idempotents (fun _ hg ↦ ne_zero_of_mem_appAltIdempotents hg)
      he hf (hlt.naturalLE.trans hle)
    hlt.not_naturalLE (hEq ▸ hle)
  refine ⟨fun ⟨hτ, e, he, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases appMatrix1_idempotent_classification hτ with rfl | rfl | rfl | hx | hy | hz
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      (hnot he (by simp) hlt hx).elim, (hnot he (by simp) hlt hy).elim,
      (hnot he (by simp) hlt hz).elim]
  · rcases h with rfl | rfl | rfl
    exacts [⟨markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 0,
        appIdemEx, by simp, naturalLT_appIdemEx_domain_zero⟩,
      ⟨markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1,
        appIdemEx, by simp, naturalLT_appIdemEx_domain_one⟩,
      ⟨markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2,
        appIdemEy, by simp, naturalLT_appIdemEy_range_two⟩]

private lemma not_naturalLE_appIdemEz_domain_one :
    ¬ NaturalLE appIdemEz (markovDomainIdempotent hasNoZeroRows_appMatrix1 1) := by
  rw [naturalLE_idempotent_iff_idempotentDom_subset appIdemEz_mem_idempotents
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1)]
  intro hsub; have hmem := hsub elem_b_mem_idempotentDom_appIdemEz
  rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq,
    head_markovWord_languageEquivNonzero] at hmem; exact hmem rfl

private lemma not_naturalLE_appIdemEx_range_two :
    ¬ NaturalLE appIdemEx (markovRangeIdempotent hasNoZeroRows_appMatrix1 2) := by
  rw [naturalLE_idempotent_iff_idempotentDom_subset appIdemEx_mem_idempotents
    (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2)]
  intro hsub
  have h2 := head_eq_two_of_mem_idempotentDom_range_two (hsub elem_aa_mem_idempotentDom_appIdemEx)
  rw [head_markovWord_languageEquivNonzero] at h2; exact absurd h2 (by decide)

private lemma not_naturalLE_appIdemEz_range_two :
    ¬ NaturalLE appIdemEz (markovRangeIdempotent hasNoZeroRows_appMatrix1 2) := by
  rw [naturalLE_idempotent_iff_idempotentDom_subset appIdemEz_mem_idempotents
    (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2)]
  intro hsub
  have h2 := head_eq_two_of_mem_idempotentDom_range_two (hsub elem_b_mem_idempotentDom_appIdemEz)
  rw [head_markovWord_languageEquivNonzero] at h2; exact absurd h2 (by decide)

private lemma mul_eq_of_naturalLE_idempotents {e f : MarkovInverseHull appMatrix1}
    (he : e ∈ idempotents (MarkovInverseHull appMatrix1))
    (hf : f ∈ idempotents (MarkovInverseHull appMatrix1))
    (hle : NaturalLE e f) : e * f = e ∧ f * e = e :=
  ⟨((naturalLE_idempotent_iff_mul_eq he hf).mp hle).symm,
   ((naturalLE_idempotent_iff_eq_mul he).mp hle).symm⟩

private lemma upset_sdiff_mul_mem_appAltIdempotents {α β : MarkovInverseHull appMatrix1}
    (hα : α ∈ insert (0 : MarkovInverseHull appMatrix1)
      (idempotentUpset appAltIdempotents \ appAltIdempotents))
    (hβ : β ∈ insert (0 : MarkovInverseHull appMatrix1)
      (idempotentUpset appAltIdempotents \ appAltIdempotents)) :
    α * β ∈ insert (0 : MarkovInverseHull appMatrix1)
      (idempotentUpset appAltIdempotents \ appAltIdempotents) := by
  have hmem_idem : ∀ γ ∈ insert (0 : MarkovInverseHull appMatrix1)
      (idempotentUpset appAltIdempotents \ appAltIdempotents),
      γ ∈ idempotents (MarkovInverseHull appMatrix1) := by
    rintro γ (rfl | hγ); exacts [zero_mem_idempotents, (mem_idempotentUpset_iff.mp hγ.1).1]
  have hα_id := hmem_idem α hα; have hβ_id := hmem_idem β hβ
  have h10 := naturalLT_domain_one_domain_zero.naturalLE
  have h21 := naturalLT_range_two_domain_one.naturalLE; have h20 := h21.trans h10
  have htot : NaturalLE α β ∨ NaturalLE β α := by
    rw [idempotentUpset_sdiff_appAltIdempotents_eq] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl
    · exact Or.inl (naturalLE_zero_left β)
    · rcases hβ with rfl | rfl | rfl | rfl
      exacts [Or.inr (naturalLE_zero_left _), Or.inl (NaturalLE.refl _), Or.inr h10, Or.inr h20]
    · rcases hβ with rfl | rfl | rfl | rfl
      exacts [Or.inr (naturalLE_zero_left _), Or.inl h10, Or.inl (NaturalLE.refl _), Or.inr h21]
    · rcases hβ with rfl | rfl | rfl | rfl
      exacts [Or.inr (naturalLE_zero_left _), Or.inl h20, Or.inl h21, Or.inl (NaturalLE.refl _)]
  rcases htot with hle | hle
  · rwa [(mul_eq_of_naturalLE_idempotents hα_id hβ_id hle).1]
  · rwa [(mul_eq_of_naturalLE_idempotents hβ_id hα_id hle).2]

private lemma upset_sdiff_mul_appAltIdempotents_mem {α e : MarkovInverseHull appMatrix1}
    (hα : α ∈ idempotentUpset appAltIdempotents \ appAltIdempotents) (he : e ∈ appAltIdempotents) :
    α * e ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) ∧
    e * α ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) := by
  have hO_sub := subset_idempotentUpset appAltIdempotents_subset_idempotents
  have hd0 := markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 0
  have hd1 := markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 1
  have hr2 := markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix1 2
  have hex := appIdemEx_mem_idempotents; have hez := appIdemEz_mem_idempotents
  have hcomm_zero : ∀ {u v : MarkovInverseHull appMatrix1},
      u ∈ idempotents (MarkovInverseHull appMatrix1) →
      v ∈ idempotents (MarkovInverseHull appMatrix1) → u * v = 0 →
      u * v ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) ∧
      v * u ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) :=
    fun hu hv h0 ↦ ⟨Or.inl h0, Or.inl ((InverseSemigroup.comm_of_idempotent
      (mem_idempotents_iff.mp hv) (mem_idempotents_iff.mp hu)).trans h0)⟩
  have hle_mem : ∀ {u v : MarkovInverseHull appMatrix1},
      u ∈ appAltIdempotents → v ∈ idempotents (MarkovInverseHull appMatrix1) → NaturalLE u v →
      v * u ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) ∧
      u * v ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) :=
    fun hu hv hle ↦
      let hmul := mul_eq_of_naturalLE_idempotents (appAltIdempotents_subset_idempotents hu) hv hle
      ⟨Or.inr (hO_sub (hmul.2.symm ▸ hu)), Or.inr (hO_sub (hmul.1.symm ▸ hu))⟩
  rw [idempotentUpset_sdiff_appAltIdempotents_eq] at hα
  rcases hα with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl
  · exact hle_mem (by simp) hd0 naturalLT_appIdemEx_domain_zero.naturalLE
  · exact hle_mem (by simp) hd0 naturalLT_appIdemEy_domain_zero.naturalLE
  · exact hle_mem (by simp) hd0 naturalLT_appIdemEz_domain_zero.naturalLE
  · exact hle_mem (by simp) hd1 naturalLT_appIdemEx_domain_one.naturalLE
  · exact hle_mem (by simp) hd1 naturalLT_appIdemEy_domain_one.naturalLE
  · refine hcomm_zero hd1 hez ?_
    rw [idempotent_mul_eq_zero_iff_disjoint hd1 hez, Set.disjoint_left]; intro x hx1 hx2
    rw [idempotentDom_domain_one_appMatrix1, Set.mem_ofPred_eq] at hx1
    rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq] at hx2; exact hx1 hx2
  · refine hcomm_zero hr2 hex ?_
    rw [idempotent_mul_eq_zero_iff_disjoint hr2 hex, Set.disjoint_left]; intro x hxr hxx
    exact absurd ((head_eq_two_of_mem_idempotentDom_range_two hxr).symm.trans
      (head_eq_zero_of_mem_idempotentDom_appIdemEx hxx)) (by decide)
  · exact hle_mem (by simp) hr2 naturalLT_appIdemEy_range_two.naturalLE
  · refine hcomm_zero hr2 hez ?_
    rw [idempotent_mul_eq_zero_iff_disjoint hr2 hez, Set.disjoint_left]; intro x hxr hxz
    rw [idempotentDom_appIdemEz, Set.mem_ofPred_eq] at hxz
    exact absurd ((head_eq_two_of_mem_idempotentDom_range_two hxr).symm.trans hxz) (by decide)

private lemma upset_mul_mem_appAltIdempotents {α β : MarkovInverseHull appMatrix1}
    (hα : α ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents))
    (hβ : β ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents)) :
    α * β ∈ insert (0 : MarkovInverseHull appMatrix1) (idempotentUpset appAltIdempotents) := by
  rcases hα with rfl | hα; · rw [zero_mul]; exact Or.inl rfl
  rcases hβ with rfl | hβ; · rw [mul_zero]; exact Or.inl rfl
  by_cases hαO : α ∈ appAltIdempotents
  · by_cases hβO : β ∈ appAltIdempotents
    · by_cases hEq : α = β
      · subst hEq; rw [mem_idempotents_iff.mp (appAltIdempotents_subset_idempotents hαO)]
        exact Or.inr hα
      · rw [isMutuallyOrthogonal_iff.mp isMutuallyOrthogonal_appAltIdempotents hαO hβO hEq]
        exact Or.inl rfl
    · exact (upset_sdiff_mul_appAltIdempotents_mem ⟨hβ, hβO⟩ hαO).2
  · by_cases hβO : β ∈ appAltIdempotents
    · exact (upset_sdiff_mul_appAltIdempotents_mem ⟨hα, hαO⟩ hβO).1
    · rcases upset_sdiff_mul_mem_appAltIdempotents (Or.inr ⟨hα, hαO⟩) (Or.inr ⟨hβ, hβO⟩) with
        h0 | hup
      exacts [Or.inl h0, Or.inr hup.1]

private lemma eq_of_inter_principalDownset_eq_appAltIdempotents {α β : MarkovInverseHull appMatrix1}
    (hα : α ∈ idempotentUpset appAltIdempotents \ appAltIdempotents)
    (hβ : β ∈ idempotentUpset appAltIdempotents \ appAltIdempotents)
    (hinter : appAltIdempotents ∩ principalDownset α =
      appAltIdempotents ∩ principalDownset β) : α = β := by
  have hmem_iff : ∀ γ : MarkovInverseHull appMatrix1, ∀ e ∈ appAltIdempotents,
      e ∈ appAltIdempotents ∩ principalDownset γ ↔ NaturalLE e γ := fun γ e he ↦ by
    rw [Set.mem_inter_iff, mem_principalDownset_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨he, appAltIdempotents_subset_idempotents he, h⟩⟩
  have hiff : ∀ e ∈ appAltIdempotents, NaturalLE e α ↔ NaturalLE e β := fun e he ↦ by
    rw [← hmem_iff α e he, hinter, hmem_iff β e he]
  have hz_iff := hiff appIdemEz (by simp); have hx_iff := hiff appIdemEx (by simp)
  have hz0 := naturalLT_appIdemEz_domain_zero.naturalLE
  have hx1 := naturalLT_appIdemEx_domain_one.naturalLE
  rw [idempotentUpset_sdiff_appAltIdempotents_eq] at hα hβ
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
  exacts [rfl, (not_naturalLE_appIdemEz_domain_one (hz_iff.mp hz0)).elim,
    (not_naturalLE_appIdemEz_range_two (hz_iff.mp hz0)).elim,
    (not_naturalLE_appIdemEz_domain_one (hz_iff.mpr hz0)).elim, rfl,
    (not_naturalLE_appIdemEx_range_two (hx_iff.mp hx1)).elim,
    (not_naturalLE_appIdemEz_range_two (hz_iff.mpr hz0)).elim,
    (not_naturalLE_appIdemEx_range_two (hx_iff.mpr hx1)).elim, rfl]

private lemma eq_of_greenD_upset_sdiff_appAltIdempotents {α β : MarkovInverseHull appMatrix1}
    (hα : α ∈ idempotentUpset appAltIdempotents \ appAltIdempotents)
    (hβ : β ∈ idempotentUpset appAltIdempotents \ appAltIdempotents) (hD : GreenD α β) : α = β := by
  have hd_mem := markovDomainIdempotent_mem_upset_sdiff hasNoZeroRows_appMatrix1
  have hD_c := greenD_markovRangeIdempotent_markovDomainIdempotent hasNoZeroRows_appMatrix1 2
  have hD_eq := fun (i j : Fin 3) ↦ eq_of_greenD_of_mem_upset_sdiff_markovRangeIdempotents
    hasNoZeroRows_appMatrix1 (hd_mem i) (hd_mem j)
  have hd01 := naturalLT_domain_one_domain_zero.ne.symm
  have hd02 := naturalLT_appIdemEz_domain_zero.ne.symm
  have hd12 : markovDomainIdempotent hasNoZeroRows_appMatrix1 1 ≠
      markovDomainIdempotent hasNoZeroRows_appMatrix1 2 := fun hEq ↦
    not_naturalLE_appIdemEz_domain_one (hEq ▸ NaturalLE.refl _)
  rw [idempotentUpset_sdiff_appAltIdempotents_eq] at hα hβ
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
  exacts [rfl, (hd01 (hD_eq 0 1 hD)).elim, (hd02 (hD_eq 0 2 (hD.trans hD_c))).elim,
    (hd01 (hD_eq 0 1 hD.symm)).elim, rfl, (hd12 (hD_eq 1 2 (hD.trans hD_c))).elim,
    (hd02 (hD_eq 0 2 (hD.symm.trans hD_c))).elim, (hd12 (hD_eq 1 2 (hD.symm.trans hD_c))).elim,
    rfl]

/-- The alternate idempotent set $\mathcal{O}_2$ (`appAltIdempotents`) in $H(S_{T_1})$ satisfies
all Section 4 Markov idempotent axioms (O1)–(O5) (Section 5, lines 576–586). -/
theorem isMarkovIdempotentSet_appAltIdempotents : IsMarkovIdempotentSet appAltIdempotents where
  subset_idempotents := appAltIdempotents_subset_idempotents
  ne_zero _ he := ne_zero_of_mem_appAltIdempotents he
  orthogonal := isMutuallyOrthogonal_appAltIdempotents
  comparable _ he := comparable_appAltIdempotents he
  upset_mul_mem _ hα _ hβ := upset_mul_mem_appAltIdempotents hα hβ
  upset_sdiff_mul_mem _ hα _ hβ := upset_sdiff_mul_mem_appAltIdempotents hα hβ
  eq_of_inter_principalDownset_eq _ hα _ hβ hinter :=
    eq_of_inter_principalDownset_eq_appAltIdempotents hα hβ hinter
  eq_of_greenD _ _ _ hα _ hβ hDα hDβ :=
    eq_of_greenD_upset_sdiff_appAltIdempotents hα hβ (hDα.symm.trans hDβ)

/-! ### 3. Alphabet $A_2$, Generation of $H(S_{T_1})$, and Recovered Matrix $T_2$ -/

/-- The letter $x = \theta_a \in A_2$ associated with $\mathcal{O}_2$ (Section 5, line 588). -/
noncomputable def appLetterX : MarkovInverseHull appMatrix1 :=
  markovLetterTheta hasNoZeroRows_appMatrix1 0
theorem appLetterX_def : appLetterX = markovLetterTheta hasNoZeroRows_appMatrix1 0 := by rfl

/-- The letter $y = \theta_{cb} \in A_2$ associated with $\mathcal{O}_2$ (Section 5, line 588). -/
noncomputable def appLetterY : MarkovInverseHull appMatrix1 := appThetaCB
theorem appLetterY_def : appLetterY = appThetaCB := by rfl

/-- The letter $z = \theta_c^{-1} \in A_2$ associated with $\mathcal{O}_2$ (Section 5, line 588). -/
noncomputable def appLetterZ : MarkovInverseHull appMatrix1 :=
  star (markovLetterTheta hasNoZeroRows_appMatrix1 2)
theorem appLetterZ_def : appLetterZ = star (markovLetterTheta hasNoZeroRows_appMatrix1 2) := by rfl

@[simp] theorem appLetterX_mul_star_self : appLetterX * star appLetterX = appIdemEx := by
  rw [appLetterX_def, appIdemEx_def, markovRangeIdempotent_def]

@[simp] theorem star_appLetterX_mul_self :
    star appLetterX * appLetterX = markovDomainIdempotent hasNoZeroRows_appMatrix1 0 := by
  rw [appLetterX_def, markovDomainIdempotent_def]

@[simp] theorem appLetterY_mul_star_self : appLetterY * star appLetterY = appIdemEy := by rfl

@[simp] theorem star_appLetterY_mul_self :
    star appLetterY * appLetterY = markovDomainIdempotent hasNoZeroRows_appMatrix1 1 := by
  rw [appLetterY_def, appThetaCB_def]
  exact star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast
    hasNoZeroRows_appMatrix1 word_cb_mem_appMatrix1

@[simp] theorem appLetterZ_mul_star_self : appLetterZ * star appLetterZ = appIdemEz := by
  rw [appLetterZ_def, star_star, appIdemEz_def, markovDomainIdempotent_def]

@[simp] theorem star_appLetterZ_mul_self :
    star appLetterZ * appLetterZ = markovRangeIdempotent hasNoZeroRows_appMatrix1 2 := by
  rw [appLetterZ_def, star_star, markovRangeIdempotent_def]

theorem appLetterX_mem_hullAlphabet : appLetterX ∈ hullAlphabet appAltIdempotents := by
  rw [mem_hullAlphabet_iff, idempotentUpset_sdiff_appAltIdempotents_eq]; simp

theorem appLetterY_mem_hullAlphabet : appLetterY ∈ hullAlphabet appAltIdempotents := by
  rw [mem_hullAlphabet_iff, idempotentUpset_sdiff_appAltIdempotents_eq]; simp

theorem appLetterZ_mem_hullAlphabet : appLetterZ ∈ hullAlphabet appAltIdempotents := by
  rw [mem_hullAlphabet_iff, idempotentUpset_sdiff_appAltIdempotents_eq]; simp

/-- Recovery of $\theta_b = \theta_c^{-1} \theta_{cb} = z y$ from $A_2$ (Section 5, line 587). -/
theorem appLetterZ_mul_appLetterY :
    appLetterZ * appLetterY = markovLetterTheta hasNoZeroRows_appMatrix1 1 := by
  rw [appLetterZ_def, appLetterY_def, appThetaCB_def, markovLetterTheta_def, markovLetterTheta_def]
  exact star_markovTheta_mul_markovTheta_of_append_right hasNoZeroRows_appMatrix1
    (singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 2) word_cb_mem_appMatrix1
    (singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 1) rfl

private lemma markovLetterTheta_mem_closure_hullLanguage (a : Fin 3) :
    markovLetterTheta hasNoZeroRows_appMatrix1 a ∈
      InverseSubsemigroup.closure (hullLanguage appAltIdempotents) := by
  have hsub := (hullAlphabet_subset_hullLanguage isMarkovIdempotentSet_appAltIdempotents).trans
    InverseSubsemigroup.subset_closure
  have hx := hsub appLetterX_mem_hullAlphabet; have hy := hsub appLetterY_mem_hullAlphabet
  have hz := hsub appLetterZ_mem_hullAlphabet
  rcases fin3_cases a with rfl | rfl | rfl
  · exact hx
  · rw [← appLetterZ_mul_appLetterY]; exact (InverseSubsemigroup.closure _).mul_mem hz hy
  · have hEq : markovLetterTheta hasNoZeroRows_appMatrix1 2 = star appLetterZ := by
      rw [appLetterZ_def, star_star]
    rw [hEq]; exact (InverseSubsemigroup.closure _).star_mem hz

private lemma markovTheta_mem_closure_hullLanguage :
    ∀ (u : List (Fin 3)) (hu : u ∈ markovLanguage appMatrix1),
      markovTheta u hu ∈ InverseSubsemigroup.closure (hullLanguage appAltIdempotents)
  | [], hu => (ne_nil_of_mem_markovLanguage hu rfl).elim
  | [a], _ => by rw [← markovLetterTheta_def]; exact markovLetterTheta_mem_closure_hullLanguage a
  | a :: b :: t, hu => by
    have ha := singleton_mem_markovLanguage hasNoZeroRows_appMatrix1 a
    have hbt := right_mem_markovLanguage_of_append (u := [a]) (List.cons_ne_nil b t) hu
    have hmul : markovTheta (a :: b :: t) hu =
        markovLetterTheta hasNoZeroRows_appMatrix1 a * markovTheta (b :: t) hbt := by
      rw [markovLetterTheta_def, markovTheta_mul_markovTheta_of_mem ha hbt hu]; rfl
    rw [hmul]
    exact (InverseSubsemigroup.closure _).mul_mem (markovLetterTheta_mem_closure_hullLanguage a)
      (markovTheta_mem_closure_hullLanguage (b :: t) hbt)

private lemma markovDomainProd_mem_closure_hullLanguage :
    ∀ {xs : List (Fin 3)}, xs ≠ [] → markovDomainProd hasNoZeroRows_appMatrix1 xs ∈
      InverseSubsemigroup.closure (hullLanguage appAltIdempotents)
  | [], h => (h rfl).elim
  | [a], _ => by
    rw [markovDomainProd_singleton, markovDomainIdempotent_def]
    have ha := markovLetterTheta_mem_closure_hullLanguage a
    exact (InverseSubsemigroup.closure _).mul_mem ((InverseSubsemigroup.closure _).star_mem ha) ha
  | a :: b :: t, _ => by
    rw [markovDomainProd_cons_of_ne_nil hasNoZeroRows_appMatrix1 a (List.cons_ne_nil b t),
      markovDomainIdempotent_def]
    have ha := markovLetterTheta_mem_closure_hullLanguage a
    exact (InverseSubsemigroup.closure _).mul_mem
      ((InverseSubsemigroup.closure _).mul_mem ((InverseSubsemigroup.closure _).star_mem ha) ha)
      (markovDomainProd_mem_closure_hullLanguage (List.cons_ne_nil b t))

/-- The language $L_2$ defined by $\mathcal{O}_2$ generates $H(S_{T_1})$ with zero (Section 5,
lines 586–587). -/
theorem generatesWithZero_hullLanguage_appAltIdempotents :
    GeneratesWithZero (hullLanguage appAltIdempotents) := by
  rw [generatesWithZero_iff]; intro γ hγ
  obtain ⟨s, hs, xs, hxs, w, hw, rfl⟩ :=
    exists_markovNormalForm_of_ne_zero hasNoZeroRows_appMatrix1 hγ
  have hdom := markovDomainProd_mem_closure_hullLanguage hxs
  by_cases hs0 : s = []
  · subst hs0; by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_nil_nil]; exact hdom
    · have hw' := (mem_markovLanguageWithOne_iff.mp hw).resolve_left hw0
      rw [markovNormalForm_nil_of_mem hasNoZeroRows_appMatrix1 hs xs hw' hw]
      exact (InverseSubsemigroup.closure _).mul_mem hdom
        ((InverseSubsemigroup.closure _).star_mem (markovTheta_mem_closure_hullLanguage w hw'))
  · have hs' := (mem_markovLanguageWithOne_iff.mp hs).resolve_left hs0
    by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_of_mem_nil hasNoZeroRows_appMatrix1 hs' hs xs hw]
      exact (InverseSubsemigroup.closure _).mul_mem
        (markovTheta_mem_closure_hullLanguage s hs') hdom
    · have hw' := (mem_markovLanguageWithOne_iff.mp hw).resolve_left hw0
      rw [markovNormalForm_of_mem_of_mem hasNoZeroRows_appMatrix1 hs' hs xs hw' hw]
      exact (InverseSubsemigroup.closure _).mul_mem
        ((InverseSubsemigroup.closure _).mul_mem (markovTheta_mem_closure_hullLanguage s hs') hdom)
        ((InverseSubsemigroup.closure _).star_mem (markovTheta_mem_closure_hullLanguage w hw'))

/-- The alphabet $A_2$ associated with $\mathcal{O}_2$ is $\{\theta_a, \theta_{cb}, \theta_c^{-1}\}$
(Section 5, line 587). -/
theorem hullAlphabet_appAltIdempotents_eq :
    hullAlphabet appAltIdempotents = {appLetterX, appLetterY, appLetterZ} := by
  ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨fun ha ↦ ?_, ?_⟩
  · have hinj : ∀ {b}, b ∈ hullAlphabet appAltIdempotents → a * star a = b * star b → a = b :=
      fun hb hEq ↦ mul_star_injOn_hullAlphabet
        (isCombinatorial_markovInverseHull hasNoZeroRows_appMatrix1)
        isMarkovIdempotentSet_appAltIdempotents ha hb hEq
    rcases mem_appAltIdempotents_iff.mp (mem_hullAlphabet_iff.mp ha).2 with hEx | hEy | hEz
    exacts [Or.inl (hinj appLetterX_mem_hullAlphabet (hEx.trans appLetterX_mul_star_self.symm)),
      Or.inr (Or.inl (hinj appLetterY_mem_hullAlphabet (hEy.trans appLetterY_mul_star_self.symm))),
      Or.inr (Or.inr (hinj appLetterZ_mem_hullAlphabet (hEz.trans appLetterZ_mul_star_self.symm)))]
  · rintro (rfl | rfl | rfl)
    exacts [appLetterX_mem_hullAlphabet, appLetterY_mem_hullAlphabet, appLetterZ_mem_hullAlphabet]

/-- Explicit indexing $0 \mapsto x$, $1 \mapsto y$, $2 \mapsto z$ of
`hullAlphabet appAltIdempotents`. -/
noncomputable def appAltAlphabetMap : Fin 3 → hullAlphabet appAltIdempotents
  | 0 => ⟨appLetterX, appLetterX_mem_hullAlphabet⟩
  | 1 => ⟨appLetterY, appLetterY_mem_hullAlphabet⟩
  | 2 => ⟨appLetterZ, appLetterZ_mem_hullAlphabet⟩

@[simp] theorem coe_appAltAlphabetMap_zero :
    (appAltAlphabetMap 0 : MarkovInverseHull appMatrix1) = appLetterX := by rfl

@[simp] theorem coe_appAltAlphabetMap_one :
    (appAltAlphabetMap 1 : MarkovInverseHull appMatrix1) = appLetterY := by rfl

@[simp] theorem coe_appAltAlphabetMap_two :
    (appAltAlphabetMap 2 : MarkovInverseHull appMatrix1) = appLetterZ := by rfl

theorem bijective_appAltAlphabetMap : Function.Bijective appAltAlphabetMap := by
  refine ⟨fun i j hEq ↦ ?_, fun a ↦ ?_⟩
  · have hex_ne_ey : appIdemEx ≠ appIdemEy := fun h ↦
      appIdemEx_ne_zero ((mem_idempotents_iff.mp appIdemEx_mem_idempotents).symm.trans
        (h ▸ appIdemEx_mul_appIdemEy))
    have hex_ne_ez : appIdemEx ≠ appIdemEz := fun h ↦
      appIdemEx_ne_zero ((mem_idempotents_iff.mp appIdemEx_mem_idempotents).symm.trans
        (h ▸ appIdemEx_mul_appIdemEz))
    have hey_ne_ez : appIdemEy ≠ appIdemEz := fun h ↦
      appIdemEy_ne_zero ((mem_idempotents_iff.mp appIdemEy_mem_idempotents).symm.trans
        (h ▸ appIdemEy_mul_appIdemEz))
    have hran : (appAltAlphabetMap i : MarkovInverseHull appMatrix1) *
        star (appAltAlphabetMap i : MarkovInverseHull appMatrix1) =
      (appAltAlphabetMap j : MarkovInverseHull appMatrix1) *
        star (appAltAlphabetMap j : MarkovInverseHull appMatrix1) := by rw [hEq]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    exacts [rfl, (hex_ne_ey (by simpa using hran)).elim, (hex_ne_ez (by simpa using hran)).elim,
      (hex_ne_ey (by simpa using hran.symm)).elim, rfl, (hey_ne_ez (by simpa using hran)).elim,
      (hex_ne_ez (by simpa using hran.symm)).elim, (hey_ne_ez (by simpa using hran.symm)).elim,
      rfl]
  · have ha : a.1 ∈ ({appLetterX, appLetterY, appLetterZ} : Set (MarkovInverseHull appMatrix1)) :=
      hullAlphabet_appAltIdempotents_eq ▸ a.2
    rcases ha with h | h | h
    exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩]

/-- Equivalence `Fin 3 ≃ hullAlphabet appAltIdempotents` identifying $0, 1, 2$ with $x, y, z$
(Section 5, line 588). -/
noncomputable def appAltAlphabetEquiv : Fin 3 ≃ hullAlphabet appAltIdempotents :=
  Equiv.ofBijective appAltAlphabetMap bijective_appAltAlphabetMap

@[simp] theorem appAltAlphabetEquiv_apply (i : Fin 3) :
    appAltAlphabetEquiv i = appAltAlphabetMap i := by rfl

/-- The transition matrix recovered from $(H(S_{T_1}), \mathcal{O}_2)$ equals $T_2$ (`appMatrix2`,
Section 5, lines 588–596). -/
theorem recoveredMatrix_appAltAlphabetEquiv (i j : Fin 3) :
    recoveredMatrix appAltIdempotents (appAltAlphabetEquiv i) (appAltAlphabetEquiv j) =
      appMatrix2 i j := by
  have h1_iff : recoveredMatrix appAltIdempotents
      (appAltAlphabetEquiv i) (appAltAlphabetEquiv j) = 1 ↔
      NaturalLE ((appAltAlphabetMap j : MarkovInverseHull appMatrix1) *
        star (appAltAlphabetMap j : MarkovInverseHull appMatrix1))
      (star (appAltAlphabetMap i : MarkovInverseHull appMatrix1) *
        (appAltAlphabetMap i : MarkovInverseHull appMatrix1)) :=
    recoveredMatrix_eq_one_iff_naturalLE isMarkovIdempotentSet_appAltIdempotents
  have h0_of_not : ¬ NaturalLE ((appAltAlphabetMap j : MarkovInverseHull appMatrix1) *
        star (appAltAlphabetMap j : MarkovInverseHull appMatrix1))
      (star (appAltAlphabetMap i : MarkovInverseHull appMatrix1) *
        (appAltAlphabetMap i : MarkovInverseHull appMatrix1)) →
      recoveredMatrix appAltIdempotents (appAltAlphabetEquiv i) (appAltAlphabetEquiv j) = 0 :=
    fun hnot ↦ (isZeroOne_recoveredMatrix appAltIdempotents
      (appAltAlphabetEquiv i) (appAltAlphabetEquiv j)).resolve_right fun h1 ↦ hnot (h1_iff.mp h1)
  rw [appMatrix2_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  exacts [(h1_iff.mpr (by simpa using naturalLT_appIdemEx_domain_zero.naturalLE)).trans rfl,
    (h1_iff.mpr (by simpa using naturalLT_appIdemEy_domain_zero.naturalLE)).trans rfl,
    (h1_iff.mpr (by simpa using naturalLT_appIdemEz_domain_zero.naturalLE)).trans rfl,
    (h1_iff.mpr (by simpa using naturalLT_appIdemEx_domain_one.naturalLE)).trans rfl,
    (h1_iff.mpr (by simpa using naturalLT_appIdemEy_domain_one.naturalLE)).trans rfl,
    (h0_of_not (by simpa using not_naturalLE_appIdemEz_domain_one)).trans rfl,
    (h0_of_not (by simpa using not_naturalLE_appIdemEx_range_two)).trans rfl,
    (h1_iff.mpr (by simpa using naturalLT_appIdemEy_range_two.naturalLE)).trans rfl,
    (h0_of_not (by simpa using not_naturalLE_appIdemEz_range_two)).trans rfl]

/-- Isomorphism $L_2 \cup \{0\} \simeq* S_{T_2}$ between the hull language semigroup of
$\mathcal{O}_2$ and the Markov shift semigroup of $T_2$ (Section 5, lines 588–596). -/
noncomputable def appHullLanguageEquivMarkovSemigroup2 :
    HullLanguageSemigroup appAltIdempotents ≃* MarkovSemigroup appMatrix2 :=
  (hullLanguageSemigroupMulEquiv (isCombinatorial_markovInverseHull hasNoZeroRows_appMatrix1)
    isMarkovIdempotentSet_appAltIdempotents
    generatesWithZero_hullLanguage_appAltIdempotents).trans
  (markovSemigroupMulEquivOfEquiv appAltAlphabetEquiv.symm fun a b ↦ by
    have h := recoveredMatrix_appAltAlphabetEquiv
      (appAltAlphabetEquiv.symm a) (appAltAlphabetEquiv.symm b)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h)

/-- **Section 5, first main application (line 588)**: The inverse hulls $H(S_{T_1})$ and
$H(S_{T_2})$ of the non-conjugate Markov shifts $T_1$ and $T_2$ are isomorphic as semigroups. -/
noncomputable def appMarkovInverseHullMulEquiv :
    MarkovInverseHull appMatrix1 ≃* MarkovInverseHull appMatrix2 :=
  (hullToMarkovInverseHullMulEquiv (isCombinatorial_markovInverseHull hasNoZeroRows_appMatrix1)
    isMarkovIdempotentSet_appAltIdempotents
    generatesWithZero_hullLanguage_appAltIdempotents).trans
  (markovInverseHullMulEquivOfEquiv appAltAlphabetEquiv.symm fun a b ↦ by
    have h := recoveredMatrix_appAltAlphabetEquiv
      (appAltAlphabetEquiv.symm a) (appAltAlphabetEquiv.symm b)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h)

end Papers.arxiv_2102_13612
