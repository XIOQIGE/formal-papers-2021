module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.Defs
public import Papers.arxiv_2105_03359.FieldIdentities
public import Mathlib.LinearAlgebra.Basis.Basic

import Papers.arxiv_2105_03359.Straightening
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Superidentities of $UT_2$ over a Finite Field

This module formalizes the polynomial superidentities and relatively free graded basis for $UT_2(F)$
equipped with its canonical $\mathbb{Z}_2$-grading over a finite field $F$, in Lean with standard
axioms:
1. Canonical supergrading `ut2Grading`, `isSuperGrading_ut2Grading`, `instGradedAlgebraUt2Grading`.
2. Generating set `ut2SuperGen`, $T_2$-ideal `ut2SuperIdealI`, and `ut2SuperIdealI_le_superId`.
3. Spanning set `ut2SuperBasisSet` and `span_ut2SuperBasisSet_mod_I_eq_top`.
4. Parameter `UT2SuperParam`, `linearIndependent_ut2SuperBasisSet_mod_superId`,
   `superId_ut2_eq_ut2SuperIdealI`, `isT2Basis_ut2`, `ut2SuperQuotBasis`,
   `eq_zero_of_mem_span_ut2SuperBasisSet_of_mem_superId`, and `ZMod 2` / `ZMod 3` witnesses.

## Main declarations

- `Papers.arxiv_2105_03359.ut2Grading`, `Papers.arxiv_2105_03359.isSuperGrading_ut2Grading`,
  `Papers.arxiv_2105_03359.instGradedAlgebraUt2Grading`
- `Papers.arxiv_2105_03359.ut2SuperGen`, `Papers.arxiv_2105_03359.ut2SuperIdealI`,
  `Papers.arxiv_2105_03359.ut2SuperIdealI_le_superId`
- `Papers.arxiv_2105_03359.zIterCommPoly`, `Papers.arxiv_2105_03359.ut2SuperBasisSet`,
  `Papers.arxiv_2105_03359.span_ut2SuperBasisSet_mod_I_eq_top`
- `Papers.arxiv_2105_03359.UT2SuperParam`, `Papers.arxiv_2105_03359.ut2SuperParamPoly`,
  `Papers.arxiv_2105_03359.linearIndependent_ut2SuperBasisSet_mod_superId`,
  `Papers.arxiv_2105_03359.superId_ut2_eq_ut2SuperIdealI`,
  `Papers.arxiv_2105_03359.isT2Basis_ut2`, `Papers.arxiv_2105_03359.ut2SuperQuotBasis`,
  `Papers.arxiv_2105_03359.eq_zero_of_mem_span_ut2SuperBasisSet_of_mem_superId`

## Source correspondence

- Section 2 (`Superidentities of UT_2`, lines 273–382 of `artigoversaofinalarkiv.tex`):
  canonical grading (lines 276–279), Proposition 2.1 `\label{propo super ident}` (lines 282–292),
  Proposition 2.2 `\label{generators}` (lines 299–338), and Theorem 1 `\label{linear independence}`
  (lines 342–381).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Canonical supergrading `(UT_2^{(0)}, UT_2^{(1)})` on `UT 2 F` -/
section CanonicalGrading

/-- Canonical $\mathbb{Z}_2$-supergrading on `UT 2 F` with even component
$\mathrm{span}_F \{e_{00}, e_{11}\}$ and odd component $\mathrm{span}_F \{e_{01}\}$. -/
def ut2Grading (F : Type*) [CommRing F] : ZMod 2 → Submodule F (UT 2 F)
  | 0 => Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl}
  | 1 => Submodule.span F {elemMat F 0 1 (by decide)}

/-- Definitional formula for `ut2Grading`. -/
theorem ut2Grading_def (F : Type*) [CommRing F] (i : ZMod 2) :
    ut2Grading F i = match i with
      | 0 => Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl}
      | 1 => Submodule.span F {elemMat F 0 1 (by decide)} := rfl

/-- Even component `ut2Grading F 0` as the span of `e_{00}` and `e_{11}`. -/
@[simp, grind =]
theorem ut2Grading_zero (F : Type*) [CommRing F] :
    ut2Grading F 0 = Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl} := rfl

/-- Odd component `ut2Grading F 1` as the span of `e_{01}`. -/
@[simp, grind =]
theorem ut2Grading_one (F : Type*) [CommRing F] :
    ut2Grading F 1 = Submodule.span F {elemMat F 0 1 (by decide)} := rfl
private theorem ut2_entry_10_eq_zero {F : Type*} [CommRing F] (A : UT 2 F) :
    (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := (mem_UT_iff.mp A.2) (by decide : (0 : Fin 2) < 1)

/-- Characterization of membership in `ut2Grading F 0` as $a e_{00} + b e_{11}$. -/
theorem mem_ut2Grading_zero_iff {F : Type*} [CommRing F] {A : UT 2 F} :
    A ∈ ut2Grading F 0 ↔ ∃ a b : F, A = a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl := by
  rw [ut2Grading_zero, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Matrix-entry characterization of `ut2Grading F 0` via vanishing of the `(0, 1)` entry. -/
theorem mem_ut2Grading_zero_iff_entry {F : Type*} [CommRing F] {A : UT 2 F} :
    A ∈ ut2Grading F 0 ↔ (A : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
  rw [mem_ut2Grading_zero_iff]
  refine ⟨fun ⟨a, b, h⟩ ↦ by subst h; simp [Matrix.single], fun h01 ↦
    ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 0, (A : Matrix (Fin 2) (Fin 2) F) 1 1, ?_⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, h01, ut2_entry_10_eq_zero A]

/-- Characterization of membership in `ut2Grading F 1` as scalar multiples $c e_{01}$. -/
theorem mem_ut2Grading_one_iff {F : Type*} [CommRing F] {A : UT 2 F} :
    A ∈ ut2Grading F 1 ↔ ∃ c : F, A = c • elemMat F 0 1 (by decide) := by
  rw [ut2Grading_one, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩
private theorem mem_ut2Grading_one_iff_entry {F : Type*} [CommRing F] {A : UT 2 F} :
    A ∈ ut2Grading F 1 ↔
      (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
  rw [mem_ut2Grading_one_iff]
  refine ⟨fun ⟨c, h⟩ ↦ by subst h; simp [Matrix.single], fun ⟨h00, h11⟩ ↦
    ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 1, ?_⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, h00, h11, ut2_entry_10_eq_zero A]

/-- The off-diagonal elementary matrix `e_{01}` belongs to `ut2Grading F 1`. -/
theorem elemMat_01_mem_ut2Grading_one (F : Type*) [CommRing F] :
    elemMat F 0 1 (by decide) ∈ ut2Grading F 1 := Submodule.subset_span (Set.mem_singleton _)
/-- The multiplicative identity `1 : UT 2 F` belongs to `ut2Grading F 0`. -/
theorem one_mem_ut2Grading_zero (F : Type*) [CommRing F] :
    (1 : UT 2 F) ∈ ut2Grading F 0 := mem_ut2Grading_zero_iff_entry.mpr rfl

/-- `(ut2Grading F 0, ut2Grading F 1)` is a $\mathbb{Z}_2$-supergrading on `UT 2 F`. -/
theorem isSuperGrading_ut2Grading (F : Type*) [CommRing F] :
    IsSuperGrading F (ut2Grading F) := by
  refine ⟨fun A ↦ ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 0 • elemMat F 0 0 le_rfl +
        (A : Matrix (Fin 2) (Fin 2) F) 1 1 • elemMat F 1 1 le_rfl,
      mem_ut2Grading_zero_iff.mpr ⟨_, _, rfl⟩,
      (A : Matrix (Fin 2) (Fin 2) F) 0 1 • elemMat F 0 1 (by decide),
      mem_ut2Grading_one_iff.mpr ⟨_, rfl⟩, ?_⟩, ?_, fun i j x hx y hy ↦ ?_⟩
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, ut2_entry_10_eq_zero A]
  · rw [Submodule.disjoint_def]; intro A h0 h1
    have h01 := mem_ut2Grading_zero_iff_entry.mp h0
    obtain ⟨h00, h11⟩ := mem_ut2Grading_one_iff_entry.mp h1
    ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h11, ut2_entry_10_eq_zero A]
  · have hx10 := ut2_entry_10_eq_zero x; have hy10 := ut2_entry_10_eq_zero y
    fin_cases i <;> fin_cases j
    · change x * y ∈ ut2Grading F 0; rw [mem_ut2Grading_zero_iff_entry]
      simp [Matrix.mul_apply, Fin.sum_univ_two, mem_ut2Grading_zero_iff_entry.mp hx,
        mem_ut2Grading_zero_iff_entry.mp hy]
    · change x * y ∈ ut2Grading F 1; rw [mem_ut2Grading_one_iff_entry]
      obtain ⟨hy00, hy11⟩ := mem_ut2Grading_one_iff_entry.mp hy
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hy10, hy00, hy11]
    · change x * y ∈ ut2Grading F 1; rw [mem_ut2Grading_one_iff_entry]
      obtain ⟨hx00, hx11⟩ := mem_ut2Grading_one_iff_entry.mp hx
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hy10, hx00, hx11]
    · change x * y ∈ ut2Grading F 0; rw [mem_ut2Grading_zero_iff_entry]
      obtain ⟨hx00, _⟩ := mem_ut2Grading_one_iff_entry.mp hx
      obtain ⟨_, hy11⟩ := mem_ut2Grading_one_iff_entry.mp hy
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx00, hy11]

/-- Canonical Mathlib `GradedAlgebra` instance on `UT 2 F` induced by `ut2Grading F`. -/
noncomputable instance instGradedAlgebraUt2Grading (F : Type*) [CommRing F] :
    GradedAlgebra (ut2Grading F) :=
  gradedAlgebraOfIsSuperGrading (isSuperGrading_ut2Grading F) (one_mem_ut2Grading_zero F)
end CanonicalGrading

/-! ### 2. $T_2$-ideal generators and validity in $\mathrm{Id}^{\mathrm{gr}}(UT_2)$ -/
section GeneratorsAndValidity
/-- Three-element $T_2$-ideal generating set $\{z_0 z_1, [y_0, y_1], y_0^q - y_0\}$ for `UT 2 F`. -/
noncomputable def ut2SuperGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1),
    lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)),
    frobDiff F (NonUnitalFreeAlgebra.of (.y 0))}
/-- Definitional formula for `ut2SuperGen`. -/
theorem ut2SuperGen_def (F : Type*) [Field F] [Fintype F] :
    ut2SuperGen F = {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1),
      lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)),
      frobDiff F (NonUnitalFreeAlgebra.of (.y 0))} := rfl
/-- The $T_2$-ideal $I = \langle z_0 z_1, [y_0, y_1], y_0^q - y_0 \rangle_{T_2}$. -/
noncomputable def ut2SuperIdealI (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) := t2IdealSpan F (ut2SuperGen F)
/-- Definitional formula for `ut2SuperIdealI`. -/
theorem ut2SuperIdealI_def (F : Type*) [Field F] [Fintype F] :
    ut2SuperIdealI F = t2IdealSpan F (ut2SuperGen F) := rfl
private theorem diag_pow_ut2 {F : Type*} [CommRing F] (a b : F) {n : ℕ} (hn : 1 ≤ n) :
    (a • elemMat (n := 2) F 0 0 le_rfl + b • elemMat (n := 2) F 1 1 le_rfl) ^ n =
      a ^ n • elemMat (n := 2) F 0 0 le_rfl + b ^ n • elemMat (n := 2) F 1 1 le_rfl := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (by omega)]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, pow_succ, add_mul, mul_add] <;>
      ring
/-- The odd product $z_0 z_1$ is a polynomial superidentity of `(UT 2 F, ut2Grading F)`. -/
theorem zz_mem_superId_ut2 (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) ∈
      superId F (ut2Grading F) := by
  intro v hv; obtain ⟨c₀, hc₀⟩ := mem_ut2Grading_one_iff.mp (hv.2 0)
  obtain ⟨c₁, hc₁⟩ := mem_ut2Grading_one_iff.mp (hv.2 1)
  rw [map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, hc₀, hc₁]; simp
/-- The even commutator $[y_0, y_1]$ is a polynomial superidentity of `(UT 2 F, ut2Grading F)`. -/
theorem comm_y_mem_superId_ut2 (F : Type*) [CommRing F] :
    lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∈
      superId F (ut2Grading F) := by
  intro v hv; obtain ⟨a₀, b₀, h₀⟩ := mem_ut2Grading_zero_iff.mp (hv.1 0)
  obtain ⟨a₁, b₁, h₁⟩ := mem_ut2Grading_zero_iff.mp (hv.1 1)
  rw [map_lieBracket, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, h₀, h₁,
    lieBracket_def]
  ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, add_mul, mul_add, mul_comm]
/-- Over a finite field `F`, $y_0^{|F|} - y_0$ belongs to `superId F (ut2Grading F)`. -/
theorem frobDiff_y_mem_superId_ut2 (F : Type*) [Field F] [Fintype F] :
    frobDiff F (NonUnitalFreeAlgebra.of (.y 0)) ∈ superId F (ut2Grading F) := by
  intro v hv; obtain ⟨a, b, h₀⟩ := mem_ut2Grading_zero_iff.mp (hv.1 0)
  rw [map_frobDiff, NonUnitalFreeAlgebra.eval_of, frobDiff_eq_pow_sub, h₀,
    diag_pow_ut2 a b Fintype.card_pos, FiniteField.pow_card, FiniteField.pow_card, sub_self]
/-- Every generator in `ut2SuperGen F` belongs to `superId F (ut2Grading F)`. -/
theorem ut2SuperGen_subset_superId (F : Type*) [Field F] [Fintype F] :
    ut2SuperGen F ⊆ superId F (ut2Grading F) := by
  rintro f (rfl | rfl | rfl)
  · exact zz_mem_superId_ut2 F
  · exact comm_y_mem_superId_ut2 F
  · exact frobDiff_y_mem_superId_ut2 F
/-- The $T_2$-ideal `ut2SuperIdealI F` is contained in `superId F (ut2Grading F)`. -/
theorem ut2SuperIdealI_le_superId (F : Type*) [Field F] [Fintype F] :
    ut2SuperIdealI F ≤ superId F (ut2Grading F) :=
  (t2IdealSpan_le_iff (isT2Ideal_superId (isSuperGrading_ut2Grading F))).mpr
    (ut2SuperGen_subset_superId F)
end GeneratorsAndValidity

/-! ### 3. Basis set and quotient spanning modulo `ut2SuperIdealI F` -/
section SpanningModuloI
/-- Iterated commutator polynomial $[z_j, y_{j_1}^{(s_1)}, \ldots, y_{j_n}^{(s_n)}]$. -/
noncomputable def zIterCommPoly (F : Type*) [CommRing F] (j : ℕ) (js ss : List ℕ) :
    NonUnitalFreeAlgebra F SuperVar :=
  iterCommutatorSeq (NonUnitalFreeAlgebra.of (.z j))
    ((js.zip ss).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2))
/-- Definitional formula for `zIterCommPoly`. -/
theorem zIterCommPoly_def (F : Type*) [CommRing F] (j : ℕ) (js ss : List ℕ) :
    zIterCommPoly F j js ss = iterCommutatorSeq (NonUnitalFreeAlgebra.of (.z j))
      ((js.zip ss).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := rfl
@[simp, grind =]
theorem zIterCommPoly_nil_left (F : Type*) [CommRing F] (j : ℕ) (ss : List ℕ) :
    zIterCommPoly F j [] ss = NonUnitalFreeAlgebra.of (.z j) := rfl
@[simp, grind =]
theorem zIterCommPoly_nil_right (F : Type*) [CommRing F] (j : ℕ) (js : List ℕ) :
    zIterCommPoly F j js [] = NonUnitalFreeAlgebra.of (.z j) := by simp [zIterCommPoly_def]

/-- Every `zIterCommPoly F j js ss` belongs to `freeSuperGrading F 1`. -/
theorem zIterCommPoly_mem_freeSuperGrading_one (F : Type*) [CommRing F] (j : ℕ) (js ss : List ℕ) :
    zIterCommPoly F j js ss ∈ freeSuperGrading F 1 := by
  have hFG := isSuperGrading_freeSuperGrading F
  have hstep : ∀ (l : List (ℕ × ℕ)) {u : NonUnitalFreeAlgebra F SuperVar},
      u ∈ freeSuperGrading F 1 →
      iterCommutatorSeq u (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) ∈
        freeSuperGrading F 1 := by
    intro l; induction l with
    | nil => intro _ hu; exact hu
    | cons hd _ ih =>
      intro _ hu
      have hiter := hFG.iterCommutator_mem hu (of_y_mem_freeSuperGrading_zero F hd.1) hd.2
      rw [nsmul_zero, add_zero] at hiter; exact ih hiter
  exact hstep (js.zip ss) (of_z_mem_freeSuperGrading_one F j)

/-- Candidate linear basis set for $F\langle Y \cup Z\rangle / \mathrm{Id}^{\mathrm{gr}}(UT_2)$
over a finite field `F` of cardinality $q = |F|$. -/
def ut2SuperBasisSet (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (θ : ℕ),
    js.length = ss.length ∧ js.SortedLT ∧ (∀ e ∈ r, e < Fintype.card F) ∧
    (∀ s ∈ ss, s < Fintype.card F) ∧ (θ = 0 ∨ θ = 1) ∧ 1 ≤ r.sum + θ ∧
    f = fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) θ)}

/-- Definitional formula for `ut2SuperBasisSet`. -/
theorem ut2SuperBasisSet_def (F : Type*) [Field F] [Fintype F] :
    ut2SuperBasisSet F = {f | ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (θ : ℕ),
      js.length = ss.length ∧ js.SortedLT ∧ (∀ e ∈ r, e < Fintype.card F) ∧
      (∀ s ∈ ss, s < Fintype.card F) ∧ (θ = 0 ∨ θ = 1) ∧ 1 ≤ r.sum + θ ∧
      f = fromFreeAlgebra
        (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) θ)} := rfl

@[simp, grind =]
theorem mem_ut2SuperBasisSet_iff {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar} :
    f ∈ ut2SuperBasisSet F ↔ ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (θ : ℕ),
      js.length = ss.length ∧ js.SortedLT ∧ (∀ e ∈ r, e < Fintype.card F) ∧
      (∀ s ∈ ss, s < Fintype.card F) ∧ (θ = 0 ∨ θ = 1) ∧ 1 ≤ r.sum + θ ∧
      f = fromFreeAlgebra
        (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) θ) := Iff.rfl

private theorem mul_left_mem_I {F : Type*} [Field F] [Fintype F]
    (g : NonUnitalFreeAlgebra F SuperVar) {f : NonUnitalFreeAlgebra F SuperVar}
    (hf : f ∈ ut2SuperIdealI F) : g * f ∈ ut2SuperIdealI F :=
  (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).1 g f hf
private theorem mul_right_mem_I {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar} (hf : f ∈ ut2SuperIdealI F)
    (g : NonUnitalFreeAlgebra F SuperVar) : f * g ∈ ut2SuperIdealI F :=
  (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).2.1 f hf g
private theorem lieBracket_left_mem_I {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar} (hf : f ∈ ut2SuperIdealI F)
    (g : NonUnitalFreeAlgebra F SuperVar) : lieBracket f g ∈ ut2SuperIdealI F :=
  sub_mem (mul_right_mem_I hf g) (mul_left_mem_I g hf)
private theorem lieBracket_right_mem_I {F : Type*} [Field F] [Fintype F]
    (g : NonUnitalFreeAlgebra F SuperVar) {f : NonUnitalFreeAlgebra F SuperVar}
    (hf : f ∈ ut2SuperIdealI F) : lieBracket g f ∈ ut2SuperIdealI F :=
  sub_mem (mul_left_mem_I g hf) (mul_right_mem_I hf g)
private theorem iterCommutator_left_mem_I {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar} (hf : f ∈ ut2SuperIdealI F)
    (g : NonUnitalFreeAlgebra F SuperVar) (r : ℕ) :
    iterCommutator f g r ∈ ut2SuperIdealI F := by
  induction r with | zero => exact hf | succ _ ih => exact lieBracket_left_mem_I ih g

private theorem odd_mul_odd_mem_I {F : Type*} [Field F] [Fintype F]
    {a b : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 1) (hb : b ∈ freeSuperGrading F 1) :
    a * b ∈ ut2SuperIdealI F := by
  rw [ut2SuperIdealI_def]
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y _ => 0 | .z 0 => a | .z (_ + 1) => b
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun _ ↦ zero_mem _, fun j ↦ by cases j with | zero => exact ha | succ _ => exact hb⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) ∈
      t2IdealSpan F (ut2SuperGen F) := subset_t2IdealSpan _ (by simp [ut2SuperGen_def])
  simpa [σ] using (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).2.2
    (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen

private theorem even_lieBracket_even_mem_I {F : Type*} [Field F] [Fintype F]
    {a b : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 0) (hb : b ∈ freeSuperGrading F 0) :
    lieBracket a b ∈ ut2SuperIdealI F := by
  rw [ut2SuperIdealI_def]
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y 0 => a | .y (_ + 1) => b | .z _ => 0
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun i ↦ by cases i with | zero => exact ha | succ _ => exact hb, fun _ ↦ zero_mem _⟩
  have hgen : lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∈
      t2IdealSpan F (ut2SuperGen F) := subset_t2IdealSpan _ (by simp [ut2SuperGen_def])
  simpa [σ] using (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).2.2
    (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen

private theorem even_frobDiff_mem_I {F : Type*} [Field F] [Fintype F]
    {a : NonUnitalFreeAlgebra F SuperVar} (ha : a ∈ freeSuperGrading F 0) :
    frobDiff F a ∈ ut2SuperIdealI F := by
  rw [ut2SuperIdealI_def]
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y _ => a | .z _ => 0
  have hσ : IsSuperValuation (freeSuperGrading F) σ := ⟨fun _ ↦ ha, fun _ ↦ zero_mem _⟩
  have hgen : frobDiff F (NonUnitalFreeAlgebra.of (.y 0)) ∈ t2IdealSpan F (ut2SuperGen F) :=
    subset_t2IdealSpan _ (by simp [ut2SuperGen_def])
  simpa [σ] using (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).2.2
    (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen

private theorem lieBracket_iterCommutator_y_comm_mod_I {F : Type*} [Field F] [Fintype F]
    (a b s : ℕ) (w : NonUnitalFreeAlgebra F SuperVar) :
    lieBracket (iterCommutator w (NonUnitalFreeAlgebra.of (.y a)) s)
        (NonUnitalFreeAlgebra.of (.y b)) -
      iterCommutator (lieBracket w (NonUnitalFreeAlgebra.of (.y b)))
        (NonUnitalFreeAlgebra.of (.y a)) s ∈ ut2SuperIdealI F := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterCommutator_succ, iterCommutator_succ,
      lieBracket_jacobi _ (NonUnitalFreeAlgebra.of (SuperVar.y a))
        (NonUnitalFreeAlgebra.of (SuperVar.y b))]
    convert add_mem (lieBracket_left_mem_I ih (NonUnitalFreeAlgebra.of (SuperVar.y a)))
      (lieBracket_right_mem_I (iterCommutator w (NonUnitalFreeAlgebra.of (SuperVar.y a)) s)
        (even_lieBracket_even_mem_I (of_y_mem_freeSuperGrading_zero F a)
          (of_y_mem_freeSuperGrading_zero F b))) using 1
    rw [lieBracket_sub_left]; abel

private theorem iterCommutatorSeq_y_mem_I {F : Type*} [Field F] [Fintype F]
    (l : List (ℕ × ℕ)) {w : NonUnitalFreeAlgebra F SuperVar} (hw : w ∈ ut2SuperIdealI F) :
    iterCommutatorSeq w (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) ∈
      ut2SuperIdealI F := by
  induction l generalizing w with
  | nil => exact hw
  | cons hd _ ih => exact ih (iterCommutator_left_mem_I hw _ hd.2)

private theorem iterCommutatorSeq_y_sub {F : Type*} [CommRing F]
    (l : List (ℕ × ℕ)) (w₁ w₂ : NonUnitalFreeAlgebra F SuperVar) :
    iterCommutatorSeq w₁ (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) -
      iterCommutatorSeq w₂ (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) =
    iterCommutatorSeq (w₁ - w₂) (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := by
  induction l generalizing w₁ w₂ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, iterCommutatorSeq_cons]; rw [ih, ← iterCommutator_sub_left]

private theorem lieBracket_iterCommutatorSeq_y_comm_mod_I {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (l : List (ℕ × ℕ)) (u : NonUnitalFreeAlgebra F SuperVar) :
    lieBracket (iterCommutatorSeq u (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)))
        (NonUnitalFreeAlgebra.of (.y k)) -
      iterCommutatorSeq (lieBracket u (NonUnitalFreeAlgebra.of (.y k)))
        (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) ∈ ut2SuperIdealI F := by
  induction l generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, iterCommutatorSeq_cons]
    have h1 := ih (iterCommutator u (NonUnitalFreeAlgebra.of (.y hd.1)) hd.2)
    have h2 := iterCommutatorSeq_y_mem_I tl (lieBracket_iterCommutator_y_comm_mod_I hd.1 k hd.2 u)
    rw [← iterCommutatorSeq_y_sub] at h2
    have hsum := add_mem h1 h2; rwa [sub_add_sub_cancel] at hsum

private theorem insert_y_iterCommutatorSeq_mod_I {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    ∀ (js ss : List ℕ), js.length = ss.length → js.SortedLT → (∀ s ∈ ss, s < Fintype.card F) →
      ∃ (js' ss' : List ℕ), js'.length = ss'.length ∧ js'.SortedLT ∧
        (∀ x ∈ js', x = k ∨ x ∈ js) ∧ (∀ s' ∈ ss', s' < Fintype.card F) ∧
        ∀ u : NonUnitalFreeAlgebra F SuperVar,
          lieBracket (iterCommutatorSeq u
              ((js.zip ss).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)))
            (NonUnitalFreeAlgebra.of (.y k)) -
          iterCommutatorSeq u
            ((js'.zip ss').map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) ∈
            ut2SuperIdealI F
  | [], [], _, _, _ =>
    ⟨[k], [1], rfl, List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ k), by simp,
      by simp [Fintype.one_lt_card], fun _ ↦ by simp⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | j₀ :: js, s₀ :: ss, hlen, hsort, hlt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hsort
    have hjs_sort : js.SortedLT := List.sortedLT_iff_pairwise.mpr hsort.2
    have hs₀_lt : s₀ < Fintype.card F := hlt s₀ List.mem_cons_self
    have hss_lt : ∀ s ∈ ss, s < Fintype.card F := fun s hs ↦ hlt s (List.mem_cons_of_mem _ hs)
    rcases lt_trichotomy k j₀ with hkj₀ | rfl | hj₀k
    · have hnew_sort : (k :: j₀ :: js).SortedLT := List.sortedLT_iff_pairwise.mpr <|
        List.pairwise_cons.mpr ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hkj₀)
          (fun hx' ↦ hkj₀.trans (hsort.1 x hx')), List.pairwise_cons.mpr hsort⟩
      refine ⟨k :: j₀ :: js, 1 :: s₀ :: ss, by simp [hlen], hnew_sort,
        fun x hx ↦ (List.mem_cons.mp hx).imp_left id,
        fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ Fintype.one_lt_card) (hlt s),
        fun u ↦ ?_⟩
      simpa using lieBracket_iterCommutatorSeq_y_comm_mod_I k ((j₀ :: js).zip (s₀ :: ss)) u
    · by_cases hs1 : s₀ + 1 < Fintype.card F
      · refine ⟨k :: js, (s₀ + 1) :: ss, by simp [hlen],
          List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr hsort), fun _ hx ↦ Or.inr hx,
          fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ hs1) (hss_lt s), fun u ↦ ?_⟩
        simp only [List.zip_cons_cons, List.map_cons, iterCommutatorSeq_cons, iterCommutator_succ]
        exact lieBracket_iterCommutatorSeq_y_comm_mod_I k (js.zip ss) _
      · have hs_eq : s₀ + 1 = Fintype.card F := by omega
        refine ⟨k :: js, 1 :: ss, by simp [hlen],
          List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr hsort), fun _ hx ↦ Or.inr hx,
          fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ Fintype.one_lt_card) (hss_lt s),
          fun u ↦ ?_⟩
        simp only [List.zip_cons_cons, List.map_cons, iterCommutatorSeq_cons]
        have h1 := lieBracket_iterCommutatorSeq_y_comm_mod_I k (js.zip ss)
          (iterCommutator u (NonUnitalFreeAlgebra.of (.y k)) s₀)
        rw [← iterCommutator_succ, hs_eq] at h1
        have hsiderov : iterCommutator u (NonUnitalFreeAlgebra.of (.y k)) (Fintype.card F) -
            iterCommutator u (NonUnitalFreeAlgebra.of (.y k)) 1 ∈ ut2SuperIdealI F := by
          rw [iterCommutator_card_nonUnital, iterCommutator_one, ← lieBracket_sub_right]
          exact lieBracket_right_mem_I u (even_frobDiff_mem_I (of_y_mem_freeSuperGrading_zero F k))
        have h2 := iterCommutatorSeq_y_mem_I (js.zip ss) hsiderov
        rw [← iterCommutatorSeq_y_sub] at h2
        have hsum := add_mem h1 h2; rwa [sub_add_sub_cancel] at hsum
    · obtain ⟨js', ss', hlen', hsort', hmem', hlt', hsub'⟩ :=
        insert_y_iterCommutatorSeq_mod_I k js ss hlen hjs_sort hss_lt
      have hnew_sort : (j₀ :: js').SortedLT := List.sortedLT_iff_pairwise.mpr <|
        List.pairwise_cons.mpr ⟨fun x hx ↦ (hmem' x hx).elim (fun h ↦ h ▸ hj₀k) (hsort.1 x),
          List.sortedLT_iff_pairwise.mp hsort'⟩
      refine ⟨j₀ :: js', s₀ :: ss', by simp [hlen'], hnew_sort,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (h ▸ List.mem_cons_self))
          (fun hx' ↦ (hmem' x hx').imp_right (List.mem_cons_of_mem _)),
        fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ hs₀_lt) (hlt' s), fun u ↦ ?_⟩
      simp only [List.zip_cons_cons, List.map_cons, iterCommutatorSeq_cons]
      exact hsub' (iterCommutator u (NonUnitalFreeAlgebra.of (.y j₀)) s₀)

private noncomputable def zCommSpan (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F {g | ∃ (j : ℕ) (js ss : List ℕ), js.length = ss.length ∧ js.SortedLT ∧
    (∀ s ∈ ss, s < Fintype.card F) ∧ g = zIterCommPoly F j js ss}
private theorem zCommSpan_le_freeSuperGrading_one {F : Type*} [Field F] [Fintype F] :
    zCommSpan F ≤ freeSuperGrading F 1 :=
  Submodule.span_le.mpr fun _ ⟨j, js, ss, _, _, _, heq⟩ ↦
    heq ▸ zIterCommPoly_mem_freeSuperGrading_one F j js ss

private theorem lieBracket_of_mem_zCommSpan_sup_I {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ zCommSpan F ⊔ ut2SuperIdealI F)
    (w : SuperVar) : lieBracket u (NonUnitalFreeAlgebra.of w) ∈ zCommSpan F ⊔ ut2SuperIdealI F := by
  obtain ⟨z, hz, i, hi, rfl⟩ := Submodule.mem_sup.mp hu; clear hu; rw [lieBracket_add_left]
  refine add_mem ?_ (Submodule.mem_sup_right (lieBracket_left_mem_I hi _))
  cases w with
  | z k =>
    have hz1 := zCommSpan_le_freeSuperGrading_one hz
    have hk1 := of_z_mem_freeSuperGrading_one F k
    exact Submodule.mem_sup_right (sub_mem (odd_mul_odd_mem_I hz1 hk1) (odd_mul_odd_mem_I hk1 hz1))
  | y k =>
    induction hz using Submodule.span_induction with
    | zero => rw [lieBracket_zero_left]; exact zero_mem _
    | add _ _ _ _ iha ihb => rw [lieBracket_add_left]; exact add_mem iha ihb
    | smul c _ _ iha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ c iha
    | mem _ hg =>
      obtain ⟨j, js, ss, hlen, hsort, hlt, rfl⟩ := hg
      obtain ⟨js', ss', hlen', hsort', _, hlt', hsub⟩ :=
        insert_y_iterCommutatorSeq_mod_I (F := F) k js ss hlen hsort hlt
      have hgen : zIterCommPoly F j js' ss' ∈ zCommSpan F :=
        Submodule.subset_span ⟨j, js', ss', hlen', hsort', hlt', rfl⟩
      have hsum := add_mem (Submodule.mem_sup_left hgen)
        (Submodule.mem_sup_right (hsub (NonUnitalFreeAlgebra.of (.z j))))
      rwa [← zIterCommPoly_def, ← zIterCommPoly_def, add_sub_cancel] at hsum

private theorem varCommutator_mem_zCommSpan_sup_I {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F SuperVar} (hp : IsVarCommutator F p) :
    p ∈ zCommSpan F ⊔ ut2SuperIdealI F := by
  obtain ⟨l, hl, rfl⟩ := hp; rcases l with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · simp at hl
  · simp at hl
  · rw [varCommutator_def]
    have hfold : ∀ (xs : List SuperVar) {u : NonUnitalFreeAlgebra F SuperVar},
        u ∈ zCommSpan F ⊔ ut2SuperIdealI F →
        xs.foldl (fun a y ↦ a * NonUnitalFreeAlgebra.of y - NonUnitalFreeAlgebra.of y * a) u ∈
          zCommSpan F ⊔ ut2SuperIdealI F := by
      intro xs; induction xs with
      | nil => intro _ hu; exact hu
      | cons w _ ih => intro _ hu; exact ih (lieBracket_of_mem_zCommSpan_sup_I hu w)
    simp only [List.foldl_cons]; refine hfold rest ?_
    change lieBracket (NonUnitalFreeAlgebra.of x₁) (NonUnitalFreeAlgebra.of x₂) ∈ _
    have hz_base : ∀ j i : ℕ,
        lieBracket (NonUnitalFreeAlgebra.of (.z j)) (NonUnitalFreeAlgebra.of (.y i)) ∈
          zCommSpan F ⊔ ut2SuperIdealI F := fun j i ↦
      lieBracket_of_mem_zCommSpan_sup_I (Submodule.mem_sup_left (Submodule.subset_span
        ⟨j, [], [], rfl, List.sortedLT_nil, by simp, rfl⟩)) (.y i)
    cases x₁ with
    | y i₁ => cases x₂ with
      | y i₂ => exact Submodule.mem_sup_right (even_lieBracket_even_mem_I
          (of_y_mem_freeSuperGrading_zero F i₁) (of_y_mem_freeSuperGrading_zero F i₂))
      | z j => rw [lieBracket_anticomm]; exact neg_mem (hz_base j i₁)
    | z j => cases x₂ with
      | y i₂ => exact hz_base j i₂
      | z j₂ => exact Submodule.mem_sup_right (sub_mem
          (odd_mul_odd_mem_I (of_z_mem_freeSuperGrading_one F j)
            (of_z_mem_freeSuperGrading_one F j₂))
          (odd_mul_odd_mem_I (of_z_mem_freeSuperGrading_one F j₂)
            (of_z_mem_freeSuperGrading_one F j)))

private theorem comm_mul_comm_mem_I {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : NonUnitalFreeAlgebra F SuperVar}
    (hp₁ : IsVarCommutator F p₁) (hp₂ : IsVarCommutator F p₂) :
    p₁ * p₂ ∈ ut2SuperIdealI F := by
  obtain ⟨z₁, hz₁, i₁, hi₁, rfl⟩ := Submodule.mem_sup.mp (varCommutator_mem_zCommSpan_sup_I hp₁)
  obtain ⟨z₂, hz₂, i₂, hi₂, rfl⟩ := Submodule.mem_sup.mp (varCommutator_mem_zCommSpan_sup_I hp₂)
  rw [add_mul, mul_add, mul_add]
  exact add_mem
    (add_mem (odd_mul_odd_mem_I (zCommSpan_le_freeSuperGrading_one hz₁)
      (zCommSpan_le_freeSuperGrading_one hz₂)) (mul_left_mem_I _ hi₂))
    (add_mem (mul_right_mem_I hi₁ _) (mul_right_mem_I hi₁ _))

private theorem yPrefixPoly_append_singleton (F : Type*) [CommRing F] (r : List ℕ) (e : ℕ) :
    yPrefixPoly F SuperVar.y (r ++ [e]) =
      yPrefixPoly F SuperVar.y r * FreeAlgebra.ι F (.y r.length) ^ e := by
  rw [yPrefixPoly_def, yPrefixPoly_def, List.zipIdx_append, List.map_append, List.prod_append]; simp
private theorem yPrefixPoly_eq_one_of_sum_eq_zero (F : Type*) [CommRing F] {r : List ℕ}
    (hr : r.sum = 0) : yPrefixPoly F SuperVar.y r = 1 := by
  have hall : ∀ (s : List ℕ) (k : ℕ), s.sum = 0 →
      (((s.zipIdx k).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e).prod) = 1 := by
    intro s; induction s with
    | nil => intro _ _; rfl
    | cons _ tl ih =>
      intro k hs; simp only [List.sum_cons, Nat.add_eq_zero_iff] at hs; simp [hs.1, ih (k + 1) hs.2]
  exact hall r 0 hr
private theorem fromFreeAlgebra_yPrefixPoly_mul_optFactor_one (F : Type*) [CommRing F]
    {r : List ℕ} (hr : 1 ≤ r.sum) (p : NonUnitalFreeAlgebra F SuperVar) :
    fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor p 1) =
      fromFreeAlgebra (yPrefixPoly F SuperVar.y r) * p := by
  apply toFreeAlgebra_injective
  have hw_prod := wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r p 1 (by omega)
  have hw0 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r) 1 = 0 := by
    simpa using wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r (0 : NonUnitalFreeAlgebra F SuperVar)
      0 (by omega)
  rw [toFreeAlgebra_fromFreeAlgebra hw_prod, map_mul, toFreeAlgebra_fromFreeAlgebra hw0,
    optFactor_one]

private theorem exists_reduced_yPrefixPoly_of_sorted_y {F : Type*} [Field F] [Fintype F] :
    ∀ (ys : List ℕ), ys ≠ [] → ys.Pairwise (· ≤ ·) →
      ∃ r : List ℕ, 1 ≤ r.sum ∧ (∃ k ∈ ys, r.length ≤ k + 1) ∧ (∀ d ∈ r, d < Fintype.card F) ∧
        neProd ((ys.map SuperVar.y).map NonUnitalFreeAlgebra.of) -
          fromFreeAlgebra (yPrefixPoly F SuperVar.y r) ∈ ut2SuperIdealI F := by
  intro ys; induction ys using List.reverseRecOn with
  | nil => intro h; contradiction
  | append_singleton init i ih =>
    intro _ hpair; cases init with
    | nil =>
      let r := List.replicate i 0 ++ [1]
      refine ⟨r, by simp [r], ⟨i, by simp, by simp [r]⟩, fun d hd ↦
        (List.mem_append.mp hd).elim (fun h ↦ List.eq_of_mem_replicate h ▸ Fintype.card_pos)
          (fun h ↦ List.mem_singleton.mp h ▸ Fintype.one_lt_card), ?_⟩
      have h1 : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) = NonUnitalFreeAlgebra.of (.y i) := by
        rw [yPrefixPoly_append_singleton F (List.replicate i 0) 1,
          yPrefixPoly_eq_one_of_sum_eq_zero F (by simp), one_mul, List.length_replicate, pow_one,
          fromFreeAlgebra_ι]
      simp [h1]
    | cons i₀ init' =>
      have hinit_pair : (i₀ :: init').Pairwise (· ≤ ·) := (List.pairwise_append.mp hpair).1
      have hle_i : ∀ k ∈ i₀ :: init', k ≤ i := fun k hk ↦
        (List.pairwise_append.mp hpair).2.2 k hk i (List.mem_singleton.mpr rfl)
      obtain ⟨r₀, hr₀_sum, ⟨k, hk, hlen_k⟩, hr₀_lt, hmem₀⟩ :=
        ih (List.cons_ne_nil _ _) hinit_pair
      have hr₀_len : r₀.length ≤ i + 1 := hlen_k.trans (Nat.add_le_add_right (hle_i k hk) 1)
      have hstep1 : neProd (((i₀ :: init' ++ [i]).map SuperVar.y).map NonUnitalFreeAlgebra.of) -
          fromFreeAlgebra (yPrefixPoly F SuperVar.y r₀) * NonUnitalFreeAlgebra.of (.y i) ∈
          ut2SuperIdealI F := by
        rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          neProd_append_singleton_of_ne_nil (by simp), ← sub_mul]
        exact mul_right_mem_I hmem₀ _
      rcases Nat.lt_or_eq_of_le hr₀_len with hlt | heq_len
      · have hle : r₀.length ≤ i := Nat.lt_succ_iff.mp hlt
        let pad := r₀ ++ List.replicate (i - r₀.length) 0
        have hpad_poly : yPrefixPoly F SuperVar.y pad = yPrefixPoly F SuperVar.y r₀ := by
          have hrep : ∀ n : ℕ, ∀ b : List ℕ,
              yPrefixPoly F SuperVar.y (b ++ List.replicate n 0) = yPrefixPoly F SuperVar.y b := by
            intro n; induction n with
            | zero => intro _; simp
            | succ _ ihn => intro b; rw [List.replicate_succ', ← List.append_assoc,
                yPrefixPoly_append_singleton, pow_zero, mul_one, ihn]
          exact hrep (i - r₀.length) r₀
        have hpad_len : pad.length = i := by simp [pad]; omega
        refine ⟨pad ++ [1], by simp [pad], ⟨i, by simp, by simp [hpad_len]⟩, fun d hd ↦
          (List.mem_append.mp hd).elim (fun hdp ↦ (List.mem_append.mp hdp).elim (hr₀_lt d)
            (fun hd0 ↦ List.eq_of_mem_replicate hd0 ▸ Fintype.card_pos))
            (fun hd1 ↦ List.mem_singleton.mp hd1 ▸ Fintype.one_lt_card), ?_⟩
        have heq : fromFreeAlgebra (yPrefixPoly F SuperVar.y (pad ++ [1])) =
            fromFreeAlgebra (yPrefixPoly F SuperVar.y r₀) * NonUnitalFreeAlgebra.of (.y i) := by
          rw [yPrefixPoly_append_singleton F pad 1, hpad_poly, hpad_len, pow_one,
            ← toFreeAlgebra_of (x := SuperVar.y i), ← optFactor_one,
            fromFreeAlgebra_yPrefixPoly_mul_optFactor_one F hr₀_sum]
        rwa [heq]
      · have hex : ∃ pfx : List ℕ, ∃ e : ℕ, r₀ = pfx ++ [e] := by
          rcases hrev : r₀.reverse with _ | ⟨e, rev⟩
          · have h0 := List.reverse_eq_nil_iff.mp hrev; simp [h0] at heq_len
          · exact ⟨rev.reverse, e, by simpa using congrArg List.reverse hrev⟩
        obtain ⟨pfx, e, rfl⟩ := hex
        have hpfx_len : pfx.length = i := by simpa using heq_len
        have hpfx_lt : ∀ d ∈ pfx, d < Fintype.card F :=
          fun d hd ↦ hr₀_lt d (List.mem_append_left _ hd)
        have he_lt : e < Fintype.card F := hr₀_lt e (by simp)
        have hmul_eq : fromFreeAlgebra (yPrefixPoly F SuperVar.y (pfx ++ [e])) *
            NonUnitalFreeAlgebra.of (.y i) =
            fromFreeAlgebra (yPrefixPoly F SuperVar.y (pfx ++ [e + 1])) := by
          rw [yPrefixPoly_append_singleton F pfx (e + 1), pow_succ, ← mul_assoc,
            ← yPrefixPoly_append_singleton F pfx e, hpfx_len,
            ← toFreeAlgebra_of (x := SuperVar.y i), ← optFactor_one,
            fromFreeAlgebra_yPrefixPoly_mul_optFactor_one F hr₀_sum]
        by_cases he1 : e + 1 < Fintype.card F
        · refine ⟨pfx ++ [e + 1], by simp; omega, ⟨i, by simp, by simp [hpfx_len]⟩, fun d hd ↦
            (List.mem_append.mp hd).elim (hpfx_lt d) (fun h ↦ List.mem_singleton.mp h ▸ he1),
            by rwa [← hmul_eq]⟩
        · have he_q : e + 1 = Fintype.card F := by omega
          refine ⟨pfx ++ [1], by simp, ⟨i, by simp, by simp [hpfx_len]⟩, fun d hd ↦
            (List.mem_append.mp hd).elim (hpfx_lt d)
              (fun h ↦ List.mem_singleton.mp h ▸ Fintype.one_lt_card), ?_⟩
          rw [hmul_eq, he_q] at hstep1
          have hfrob_i := even_frobDiff_mem_I (of_y_mem_freeSuperGrading_zero F i)
          have hpow_q : FreeAlgebra.ι F (SuperVar.y i) ^ Fintype.card F =
              optFactor (nuPow (NonUnitalFreeAlgebra.of (.y i)) (Fintype.card F)) 1 := by
            rw [optFactor_one, map_nuPow, toFreeAlgebra_of, nuPow_eq_pow _ Fintype.card_pos]
          have hpow_1 : FreeAlgebra.ι F (SuperVar.y i) ^ 1 =
              optFactor (NonUnitalFreeAlgebra.of (.y i)) 1 := by
            rw [pow_one, optFactor_one, toFreeAlgebra_of]
          have hstep2 : fromFreeAlgebra (yPrefixPoly F SuperVar.y (pfx ++ [Fintype.card F])) -
              fromFreeAlgebra (yPrefixPoly F SuperVar.y (pfx ++ [1])) ∈ ut2SuperIdealI F := by
            rw [yPrefixPoly_append_singleton F pfx (Fintype.card F),
              yPrefixPoly_append_singleton F pfx 1, hpfx_len, hpow_q, hpow_1]
            rcases Nat.eq_zero_or_pos pfx.sum with hpfx0 | hpfx_pos
            · rw [yPrefixPoly_eq_one_of_sum_eq_zero F hpfx0, one_mul, one_mul, optFactor_one,
                optFactor_one, fromFreeAlgebra_toFreeAlgebra, fromFreeAlgebra_toFreeAlgebra]
              exact hfrob_i
            · rw [fromFreeAlgebra_yPrefixPoly_mul_optFactor_one F hpfx_pos,
                fromFreeAlgebra_yPrefixPoly_mul_optFactor_one F hpfx_pos, ← mul_sub]
              exact mul_left_mem_I _ hfrob_i
          have hsum := add_mem hstep1 hstep2; rwa [sub_add_sub_cancel] at hsum

private theorem split_sorted_superVar :
    ∀ (xs : List SuperVar), xs.Pairwise (· ≤ ·) →
      ∃ (ys zs : List ℕ), ys.Pairwise (· ≤ ·) ∧ xs = ys.map SuperVar.y ++ zs.map SuperVar.z
  | [], _ => ⟨[], [], List.Pairwise.nil, rfl⟩
  | .y i :: rest, hp => by
    rw [List.pairwise_cons] at hp; obtain ⟨ys, zs, hys, hrest⟩ := split_sorted_superVar rest hp.2
    refine ⟨i :: ys, zs, List.pairwise_cons.mpr ⟨fun k hk ↦ ?_, hys⟩, by simp [hrest]⟩
    exact SuperVar.y_le_y_iff.mp (hp.1 _ (hrest ▸ List.mem_append_left _ (List.mem_map_of_mem hk)))
  | .z j :: rest, hp => by
    rw [List.pairwise_cons] at hp
    have hall_z : ∀ (ms : List SuperVar), (∀ w ∈ ms, SuperVar.z j ≤ w) →
        ∃ zs' : List ℕ, ms = zs'.map SuperVar.z := by
      intro ms; induction ms with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons w tl ih =>
        intro hw; cases w with
        | y k => exact absurd (hw _ List.mem_cons_self) (SuperVar.not_z_le_y j k)
        | z k =>
          obtain ⟨zs', rfl⟩ := ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu))
          exact ⟨k :: zs', rfl⟩
    obtain ⟨zs', rfl⟩ := hall_z rest hp.1; exact ⟨[], j :: zs', List.Pairwise.nil, rfl⟩
private theorem neProd_z_ge_two_mem_I {F : Type*} [Field F] [Fintype F]
    (j₁ j₂ : ℕ) (zs : List ℕ) :
    neProd (((j₁ :: j₂ :: zs).map SuperVar.z).map (NonUnitalFreeAlgebra.of (R := F))) ∈
      ut2SuperIdealI F := by
  have hzz := odd_mul_odd_mem_I (of_z_mem_freeSuperGrading_one F j₁)
    (of_z_mem_freeSuperGrading_one F j₂)
  cases zs with
  | nil => simpa [neProd_cons_cons] using hzz
  | cons _ _ =>
    simp only [List.map_cons, neProd_cons_cons, ← mul_assoc]; exact mul_right_mem_I hzz _

/-- The quotient vector space $F\langle Y \cup Z\rangle / I$ modulo `ut2SuperIdealI F` is spanned
over `F` by the image of `ut2SuperBasisSet F`. -/
theorem span_ut2SuperBasisSet_mod_I_eq_top (F : Type*) [Field F] [Fintype F] :
    Submodule.span F ((ut2SuperIdealI F).mkQ '' ut2SuperBasisSet F) = ⊤ := by
  let M : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
    Submodule.span F (ut2SuperBasisSet F) ⊔ ut2SuperIdealI F
  have hzSpan_le_M : zCommSpan F ≤ M := Submodule.span_le.mpr fun _ ⟨j, js, ss, hlen, hs, hlt, e⟩ ↦
    e ▸ Submodule.mem_sup_left (Submodule.subset_span
      ⟨[], j, js, ss, 1, hlen, hs, by simp, hlt, Or.inr rfl, by decide, by simp⟩)
  have hy_mul_z_mem_M : ∀ {ys : List ℕ}, ys ≠ [] → ys.Pairwise (· ≤ ·) →
      ∀ {z : NonUnitalFreeAlgebra F SuperVar}, z ∈ zCommSpan F →
        neProd ((ys.map SuperVar.y).map NonUnitalFreeAlgebra.of) * z ∈ M := by
    intro ys hys hpair z hz
    obtain ⟨r, hr_sum, _, hr_lt, hred⟩ :=
      exists_reduced_yPrefixPoly_of_sorted_y (F := F) ys hys hpair
    have hrz_M : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) * z ∈ M := by
      refine Submodule.mem_sup_left ?_
      induction hz using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
      | smul c _ _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c iha
      | mem _ hg =>
        obtain ⟨j, js, ss, hlen, hsort, hlt, rfl⟩ := hg
        exact Submodule.subset_span ⟨r, j, js, ss, 1, hlen, hsort, hr_lt, hlt, Or.inr rfl,
          by omega, (fromFreeAlgebra_yPrefixPoly_mul_optFactor_one F hr_sum _).symm⟩
    have hdiff : neProd ((ys.map SuperVar.y).map NonUnitalFreeAlgebra.of) * z -
        fromFreeAlgebra (yPrefixPoly F SuperVar.y r) * z ∈ ut2SuperIdealI F := by
      rw [← sub_mul]; exact mul_right_mem_I hred z
    have hsum := add_mem hrz_M (Submodule.mem_sup_right hdiff); rwa [add_sub_cancel] at hsum
  suffices hM : M = ⊤ by
    rw [eq_top_iff]; rintro q -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (ut2SuperIdealI F) q
    obtain ⟨b, hb, i, hi, rfl⟩ := Submodule.mem_sup.mp (hM.symm ▸ Submodule.mem_top : f ∈ M)
    have hqi : (ut2SuperIdealI F).mkQ i = 0 :=
      (Submodule.Quotient.mk_eq_zero (ut2SuperIdealI F)).mpr hi
    change (ut2SuperIdealI F).mkQ (b + i) ∈ _
    rw [map_add, hqi, add_zero, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hb
  have hcomm_prod : ∀ (ps : List (NonUnitalFreeAlgebra F SuperVar)),
      2 ≤ ps.length → (∀ p ∈ ps, IsVarCommutator F p) → neProd ps ∈ ut2SuperIdealI F := by
    intro ps hlen hc
    rcases ps with _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have hp12 := comm_mul_comm_mem_I (hc p₁ List.mem_cons_self)
        (hc p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      cases rest with
      | nil => simpa [neProd_cons_cons] using hp12
      | cons _ _ => simp only [neProd_cons_cons, ← mul_assoc]; exact mul_right_mem_I hp12 _
  rw [eq_top_iff]; rintro f -
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, rfl⟩ := eq_sum_sorted_mul_commutators f
  refine add_mem (add_mem ?_ ?_) ?_
  · refine Submodule.span_le.mpr ?_ hf₁
    rintro _ ⟨xs, hxs, hpair, rfl⟩
    obtain ⟨ys, zs, hys_pair, rfl⟩ := split_sorted_superVar xs hpair
    rcases zs with _ | ⟨j, _ | ⟨j₂, zs'⟩⟩
    · simp only [List.map_nil, List.append_nil] at hxs ⊢
      obtain ⟨r, hr_sum, _, hr_lt, hred⟩ :=
        exists_reduced_yPrefixPoly_of_sorted_y (F := F) ys (fun h ↦ by simp [h] at hxs) hys_pair
      have hb : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) ∈ ut2SuperBasisSet F :=
        ⟨r, 0, [], [], 0, rfl, List.sortedLT_nil, hr_lt, by simp, Or.inl rfl, by omega, by simp⟩
      have hsum := add_mem (Submodule.mem_sup_left (Submodule.subset_span hb))
        (Submodule.mem_sup_right hred)
      rwa [add_sub_cancel] at hsum
    · have hz_j : NonUnitalFreeAlgebra.of (.z j) ∈ zCommSpan F :=
        Submodule.subset_span ⟨j, [], [], rfl, List.sortedLT_nil, by simp, rfl⟩
      cases ys with
      | nil => simpa using hzSpan_le_M hz_j
      | cons y₀ ys' =>
        rw [List.map_append, List.map_singleton, List.map_singleton,
          neProd_append_singleton_of_ne_nil (by simp)]
        exact hy_mul_z_mem_M (List.cons_ne_nil _ _) hys_pair hz_j
    · apply Submodule.mem_sup_right
      cases ys with
      | nil => simpa using neProd_z_ge_two_mem_I (F := F) j j₂ zs'
      | cons _ _ =>
        rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp)]
        exact mul_left_mem_I _ (neProd_z_ge_two_mem_I (F := F) j j₂ zs')
  · refine Submodule.span_le.mpr ?_ hf₂
    rintro _ ⟨ps, hps, hc, rfl⟩
    rcases ps with _ | ⟨p₁, _ | ⟨_, _⟩⟩
    · contradiction
    · exact sup_le hzSpan_le_M le_sup_right
        (varCommutator_mem_zCommSpan_sup_I (hc p₁ List.mem_cons_self))
    · exact Submodule.mem_sup_right (hcomm_prod _ (by simp) hc)
  · refine Submodule.span_le.mpr ?_ hf₃
    rintro _ ⟨xs, ps, hxs, hpair, hps, hc, rfl⟩
    rcases ps with _ | ⟨p₁, _ | ⟨_, _⟩⟩
    · contradiction
    · simp only [neProd_singleton]
      obtain ⟨z, hz, i, hi, hp₁_eq⟩ :=
        Submodule.mem_sup.mp (varCommutator_mem_zCommSpan_sup_I (hc p₁ List.mem_cons_self))
      rw [← hp₁_eq, mul_add]
      refine add_mem ?_ (Submodule.mem_sup_right (mul_left_mem_I _ hi))
      obtain ⟨ys, zs, hys_pair, rfl⟩ := split_sorted_superVar xs hpair
      cases zs with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hxs ⊢
        exact hy_mul_z_mem_M (fun h ↦ by simp [h] at hxs) hys_pair hz
      | cons j₀ zs' =>
        apply Submodule.mem_sup_right
        have hz_mul : neProd (((j₀ :: zs').map SuperVar.z).map
            (NonUnitalFreeAlgebra.of (R := F))) * z ∈ ut2SuperIdealI F := by
          cases zs' with
          | nil =>
            simpa using odd_mul_odd_mem_I (of_z_mem_freeSuperGrading_one F j₀)
              (zCommSpan_le_freeSuperGrading_one hz)
          | cons j₁ tl => exact mul_right_mem_I (neProd_z_ge_two_mem_I (F := F) j₀ j₁ tl) z
        cases ys with
        | nil => simpa using hz_mul
        | cons _ _ =>
          rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp), mul_assoc]
          exact mul_left_mem_I _ hz_mul
    · exact Submodule.mem_sup_right (mul_left_mem_I _ (hcomm_prod _ (by simp) hc))
end SpanningModuloI

/-! ### 4. Linear independence, $T_2$-basis theorem, and quotient `Module.Basis` -/
section LinearIndependenceAndBasis
/-- Duplicate-free index type parameterizing `ut2SuperBasisSet F`. -/
abbrev UT2SuperParam (F : Type*) [Fintype F] : Type :=
  BoundedNonemptyExp (Fintype.card F) ⊕
    ({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
      {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F})
/-- Canonical evaluation map from `UT2SuperParam F` onto `ut2SuperBasisSet F`. -/
noncomputable def ut2SuperParamPoly (F : Type*) [Field F] [Fintype F] :
    UT2SuperParam F → NonUnitalFreeAlgebra F SuperVar
  | .inl e => embedY F (boundedExpMonomial F e)
  | .inr (r, j, s) =>
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          optFactor (zIterCommPoly F j (s.1.support.sort (· ≤ ·))
            ((s.1.support.sort (· ≤ ·)).map s.1)) 1)
/-- Action of `ut2SuperParamPoly` on `Sum.inl`. -/
@[simp, grind =]
theorem ut2SuperParamPoly_inl (F : Type*) [Field F] [Fintype F]
    (e : BoundedNonemptyExp (Fintype.card F)) :
    ut2SuperParamPoly F (.inl e) = embedY F (boundedExpMonomial F e) := rfl
/-- Action of `ut2SuperParamPoly` on `Sum.inr`. -/
@[simp, grind =]
theorem ut2SuperParamPoly_inr (F : Type*) [Field F] [Fintype F]
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    ut2SuperParamPoly F (.inr (r, j, s)) =
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          optFactor (zIterCommPoly F j (s.1.support.sort (· ≤ ·))
            ((s.1.support.sort (· ≤ ·)).map s.1)) 1) := rfl
private abbrev BoundedExp (q : ℕ) := {e : ℕ →₀ ℕ // ∀ i, e i < q}
private theorem yPrefixPoly_map_range (F : Type*) [CommRing F] (e : ℕ →₀ ℕ) (N : ℕ) :
    yPrefixPoly F SuperVar.y ((List.range N).map e) =
      ((List.range N).map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i).prod := by
  have haux : ∀ (l : List ℕ) (k : ℕ), l = List.range' k l.length →
      (((l.map e).zipIdx k).map fun ⟨d, i⟩ ↦ FreeAlgebra.ι F (SuperVar.y i) ^ d) =
        l.map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons hd _ ih =>
      intro k hk; simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hk
      rcases hk with ⟨rfl, htl⟩; simp [ih (hd + 1) htl]
  rw [yPrefixPoly_def, haux (List.range N) 0 (by rw [List.length_range, List.range_eq_range'])]
private theorem prod_range_pow_eq_prod_sort (F : Type*) [CommRing F] (e : ℕ →₀ ℕ) {N : ℕ}
    (hN : ∀ i ∈ e.support, i < N) :
    ((List.range N).map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i).prod =
      ((e.support.sort (· ≤ ·)).map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i).prod := by
  have hfilt : ∀ l : List ℕ,
      (l.map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i).prod =
        ((l.filter (· ∈ e.support)).map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e i).prod := by
    intro l; induction l with
    | nil => rfl
    | cons i tl ih =>
      rw [List.map_cons, List.prod_cons, List.filter_cons]
      split_ifs with hi
      · rw [List.map_cons, List.prod_cons, ih]
      · have he0 : e i = 0 := Finsupp.notMem_support_iff.mp (by simpa using hi)
        rw [he0, pow_zero, one_mul, ih]
  rw [hfilt (List.range N)]
  have htoFinset : ((List.range N).filter (· ∈ e.support)).toFinset = e.support := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hN x hx, hx⟩⟩
  have hlist_eq : (List.range N).filter (· ∈ e.support) = e.support.sort (· ≤ ·) := by
    conv_rhs => rw [← htoFinset]
    exact ((List.toFinset_sort (· ≤ ·) (List.nodup_range.filter _)).mpr
      (List.pairwise_lt_range.filter _ |>.imp le_of_lt)).symm
  rw [hlist_eq]
private theorem embedY_boundedExpMonomial_eq_fromFreeAlgebra {F : Type*} [Field F] [Fintype F]
    (e : BoundedNonemptyExp (Fintype.card F)) :
    embedY F (boundedExpMonomial F e) =
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (e.1.support.sup id + 1)).map e.1)) := by
  let N := e.1.support.sup id + 1
  have hN : ∀ i ∈ e.1.support, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr e.ne_zero
  have hsum_pos : 1 ≤ ((List.range N).map e.1).sum :=
    le_trans (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀))
      (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr (hN i₀ hi₀))))
  have hw0 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y ((List.range N).map e.1)) 1 = 0 := by
    simpa using wordCoeff_one_eq_zero_of_sum_pos SuperVar.y ((List.range N).map e.1)
      (0 : NonUnitalFreeAlgebra F SuperVar) 0 (by omega)
  apply toFreeAlgebra_injective
  rw [toFreeAlgebra_fromFreeAlgebra hw0, yPrefixPoly_map_range F e.1 N,
    prod_range_pow_eq_prod_sort F e.1 hN]
  let is := e.1.support.sort (· ≤ ·)
  have his_ne : is ≠ [] := fun h ↦ e.ne_zero <| Finsupp.support_eq_empty.mp <|
    Finset.card_eq_zero.mp (by simpa [is, Finset.length_sort] using congrArg List.length h)
  have hpos : ∀ i ∈ is, 1 ≤ e.1 i := fun i hi ↦
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hi))
  rw [boundedExpMonomial_def, orderedCommMonomial_def, map_nonUnitalListProd, map_nonUnitalListProd]
  have hzip : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ e.1 i) →
      ((List.zipWith (fun i r ↦ nonUnitalPow (NonUnitalFreeAlgebra.of (R := F) i) r)
          l (l.map e.1)).map (embedY F)).map toFreeAlgebra =
        l.map (fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e.1 i) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons i tl ih =>
      intro hl
      rw [List.map_cons, List.zipWith_cons_cons, List.map_cons, List.map_cons, List.map_cons,
        map_nonUnitalPow, map_nonUnitalPow, embedY_of, toFreeAlgebra_of,
        nonUnitalPow_eq_pow _ (hl i List.mem_cons_self),
        ih (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk))]
  rw [hzip is hpos, nonUnitalListProd_eq_prod (by simpa using his_ne)]
private noncomputable def finsuppOfPairs : List (ℕ × ℕ) → (ℕ →₀ ℕ)
  | [] => 0
  | (k, d) :: tl => Finsupp.single k d + finsuppOfPairs tl
private theorem finsuppOfPairs_apply_not_mem {j : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, j ∉ l.map Prod.fst → finsuppOfPairs l j = 0
  | [], _ => rfl
  | (k, _) :: tl, hj => by
    have hjk : j ≠ k := fun hEq ↦ hj (hEq ▸ List.mem_cons_self)
    have hjtl : j ∉ tl.map Prod.fst := fun hmem ↦ hj (List.mem_cons_of_mem _ hmem)
    simp [finsuppOfPairs, Finsupp.single_eq_of_ne hjk, finsuppOfPairs_apply_not_mem hjtl]
private theorem map_finsuppOfPairs :
    ∀ {m : List (ℕ × ℕ)}, (m.map Prod.fst).Nodup →
      (m.map Prod.fst).map (finsuppOfPairs m) = m.map Prod.snd
  | [], _ => rfl
  | (k, d) :: tl, hm => by
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hm
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by simp [finsuppOfPairs, finsuppOfPairs_apply_not_mem hk], ?_⟩
    have hcongr : (tl.map Prod.fst).map (finsuppOfPairs ((k, d) :: tl)) =
        (tl.map Prod.fst).map (finsuppOfPairs tl) :=
      List.map_congr_left fun x hx ↦ by
        have hxk : x ≠ k := fun hEq ↦ hk (hEq ▸ hx)
        simp [finsuppOfPairs, Finsupp.single_eq_of_ne hxk]
    rw [hcongr, map_finsuppOfPairs hnd']
private theorem finsuppOfPairs_filter_pos :
    ∀ m : List (ℕ × ℕ), finsuppOfPairs m = finsuppOfPairs (m.filter (fun p ↦ p.2 ≠ 0))
  | [] => rfl
  | (_, 0) :: tl => by simp [finsuppOfPairs, finsuppOfPairs_filter_pos tl]
  | (_, _ + 1) :: tl => by simp [finsuppOfPairs, finsuppOfPairs_filter_pos tl]
private theorem finsuppOfPairs_lt {q : ℕ} (hq : 0 < q) :
    ∀ {m : List (ℕ × ℕ)}, (m.map Prod.fst).Nodup → (∀ p ∈ m, p.2 < q) →
      ∀ i : ℕ, finsuppOfPairs m i < q
  | [], _, _, _ => hq
  | (k, d) :: tl, hm, hbd, i => by
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hm
    by_cases hik : i = k
    · subst hik; simp [finsuppOfPairs, finsuppOfPairs_apply_not_mem hk, hbd _ List.mem_cons_self]
    · simp [finsuppOfPairs, Finsupp.single_eq_of_ne hik,
        finsuppOfPairs_lt hq hnd' (fun p hp ↦ hbd p (List.mem_cons_of_mem _ hp)) i]
private theorem yPrefixPoly_eq_finsuppOfPairs (F : Type*) [CommRing F] (r : List ℕ) :
    yPrefixPoly F SuperVar.y r =
      yPrefixPoly F SuperVar.y
        ((List.range ((finsuppOfPairs ((List.range r.length).zip r)).support.sup id + 1)).map
          (finsuppOfPairs ((List.range r.length).zip r))) := by
  let m := (List.range r.length).zip r; let e := finsuppOfPairs m
  have hfst : m.map Prod.fst = List.range r.length := List.map_fst_zip (by simp)
  have hsnd : m.map Prod.snd = r := List.map_snd_zip (by simp)
  have hnd : (m.map Prod.fst).Nodup := hfst ▸ List.nodup_range
  have hr_eq : r = (List.range r.length).map e := by
    have hm := map_finsuppOfPairs hnd; rwa [hfst, hsnd, eq_comm] at hm
  have hsupp : ∀ i ∈ e.support, i < r.length := fun i hi ↦ by
    by_contra hge; have hnot : i ∉ m.map Prod.fst := by rw [hfst, List.mem_range]; exact hge
    exact Finsupp.mem_support_iff.mp hi (finsuppOfPairs_apply_not_mem hnot)
  conv_lhs => rw [hr_eq]
  rw [yPrefixPoly_map_range, yPrefixPoly_map_range, prod_range_pow_eq_prod_sort F e hsupp,
    prod_range_pow_eq_prod_sort F e (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
private theorem zIterCommPoly_eq_finsuppOfPairs (F : Type*) [CommRing F] (j : ℕ)
    {js ss : List ℕ} (hlen : js.length = ss.length) (hsort : js.SortedLT) :
    zIterCommPoly F j js ss =
      zIterCommPoly F j ((finsuppOfPairs (js.zip ss)).support.sort (· ≤ ·))
        (((finsuppOfPairs (js.zip ss)).support.sort (· ≤ ·)).map
          (finsuppOfPairs (js.zip ss))) := by
  let l₀ := (js.zip ss).filter (fun p ↦ p.2 ≠ 0)
  have hseq_filt : zIterCommPoly F j js ss =
      iterCommutatorSeq (NonUnitalFreeAlgebra.of (.z j))
        (l₀.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := by
    have haux : ∀ (m : List (ℕ × ℕ)) (u : NonUnitalFreeAlgebra F SuperVar),
        iterCommutatorSeq u (m.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) =
          iterCommutatorSeq u
            ((m.filter (fun p ↦ p.2 ≠ 0)).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := by
      intro m; induction m with
      | nil => intro _; rfl
      | cons hd _ ih => intro u; rcases hd with ⟨_, _ | _⟩ <;> simp [ih]
    exact haux (js.zip ss) _
  have hl₀_pair : (l₀.map Prod.fst).Pairwise (· < ·) := by
    have hp := List.sortedLT_iff_pairwise.mp hsort
    rw [← List.map_fst_zip (le_of_eq hlen)] at hp
    exact (List.pairwise_map.mp hp).filter _ |> List.pairwise_map.mpr
  have hnd : (l₀.map Prod.fst).Nodup := hl₀_pair.imp ne_of_lt
  have hmap_val : (l₀.map Prod.fst).map (finsuppOfPairs l₀) = l₀.map Prod.snd :=
    map_finsuppOfPairs hnd
  have hsupp : (finsuppOfPairs l₀).support = (l₀.map Prod.fst).toFinset := by
    ext x; simp only [Finsupp.mem_support_iff, List.mem_toFinset]
    refine ⟨fun hx ↦ by by_contra hnot; exact hx (finsuppOfPairs_apply_not_mem hnot), fun hx ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hidx' : idx < l₀.length := by simpa using hidx
    have hget := congrArg (fun m : List ℕ ↦ m[idx]?) hmap_val
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx', Option.map_some,
      Option.some.injEq] at hget
    have hmem_l₀ : l₀[idx] ∈ (js.zip ss).filter (fun p ↦ p.2 ≠ 0) := List.getElem_mem hidx'
    have hflt := List.of_mem_filter hmem_l₀
    rw [List.getElem_map, hget]; exact decide_eq_true_eq.mp hflt
  have hsort_eq : (finsuppOfPairs l₀).support.sort (· ≤ ·) = l₀.map Prod.fst :=
    hsupp ▸ (List.toFinset_sort (· ≤ ·) hnd).mpr (hl₀_pair.imp le_of_lt)
  have hzip_self : ∀ m : List (ℕ × ℕ), (m.map Prod.fst).zip (m.map Prod.snd) = m := by
    intro m; induction m with | nil => rfl | cons _ _ ih => simp [ih]
  rw [finsuppOfPairs_filter_pos (js.zip ss), hseq_filt, zIterCommPoly_def, hsort_eq, hmap_val,
    hzip_self]

/-- The range of `ut2SuperParamPoly F` is precisely `ut2SuperBasisSet F`. -/
@[simp]
theorem range_ut2SuperParamPoly (F : Type*) [Field F] [Fintype F] :
    Set.range (ut2SuperParamPoly F) = ut2SuperBasisSet F := by
  ext f; refine ⟨?_, ?_⟩
  · rintro ⟨e | ⟨r, j, s⟩, rfl⟩
    · rw [ut2SuperParamPoly_inl, embedY_boundedExpMonomial_eq_fromFreeAlgebra]
      let r_list := (List.range (e.1.support.sup id + 1)).map e.1
      obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr e.ne_zero
      have hsum_pos : 1 ≤ r_list.sum :=
        le_trans (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀))
          (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi₀)))))
      refine ⟨r_list, 0, [], [], 0, rfl, List.sortedLT_nil, ?_, by simp, Or.inl rfl,
        by omega, by simp [r_list]⟩
      intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact e.apply_lt i
    · rw [ut2SuperParamPoly_inr]
      let r_list := (List.range (r.1.support.sup id + 1)).map r.1
      let js := s.1.support.sort (· ≤ ·)
      refine ⟨r_list, j, js, js.map s.1, 1, (List.length_map _).symm,
        Finset.sortedLT_sort s.1.support, ?_, ?_, Or.inr rfl, by omega, rfl⟩
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact r.2 i
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact s.2 i
  · rintro ⟨r, j, js, ss, θ, hlen, hsort, hr_lt, hs_lt, hθ, hpos, rfl⟩
    let er := finsuppOfPairs ((List.range r.length).zip r)
    have her_nd : (((List.range r.length).zip r).map Prod.fst).Nodup := by
      rw [List.map_fst_zip (by simp)]; exact List.nodup_range
    have he_lt : ∀ i : ℕ, er i < Fintype.card F := finsuppOfPairs_lt Fintype.card_pos her_nd
      (fun p hp ↦ hr_lt p.2 (List.of_mem_zip hp).2)
    rcases hθ with rfl | rfl
    · simp only [add_zero, optFactor_zero, mul_one] at hpos ⊢
      have he_ne : er ≠ 0 := fun hz ↦ by
        have hmap := map_finsuppOfPairs her_nd
        rw [List.map_fst_zip (by simp), List.map_snd_zip (by simp)] at hmap
        change (List.range r.length).map er = r at hmap; rw [hz] at hmap
        have hsum0 : r.sum = 0 := by
          rw [← hmap, List.sum_eq_zero_iff]; intro d hd
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; rfl
        omega
      refine ⟨.inl ⟨er, he_ne, he_lt⟩, ?_⟩
      rw [ut2SuperParamPoly_inl, embedY_boundedExpMonomial_eq_fromFreeAlgebra,
        ← yPrefixPoly_eq_finsuppOfPairs]
    · have hnd : ((js.zip ss).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (le_of_eq hlen)]
        exact (List.sortedLT_iff_pairwise.mp hsort).imp ne_of_lt
      have hs_zip_lt := finsuppOfPairs_lt Fintype.card_pos hnd
        (fun p hp ↦ hs_lt p.2 (List.of_mem_zip hp).2)
      refine ⟨.inr (⟨er, he_lt⟩, j, ⟨finsuppOfPairs (js.zip ss), hs_zip_lt⟩), ?_⟩
      rw [ut2SuperParamPoly_inr, ← yPrefixPoly_eq_finsuppOfPairs,
        ← zIterCommPoly_eq_finsuppOfPairs F j hlen hsort]
private theorem eval_ut2SuperParamPoly_inr {F : Type*} [Field F] [Fintype F]
    (v : SuperVar → UT 2 F) (r : BoundedExp (Fintype.card F)) (j : ℕ)
    (s : BoundedExp (Fintype.card F)) :
    NonUnitalFreeAlgebra.eval v (ut2SuperParamPoly F (.inr (r, j, s))) =
      FreeAlgebra.lift F v
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
        NonUnitalFreeAlgebra.eval v
          (zIterCommPoly F j (s.1.support.sort (· ≤ ·)) ((s.1.support.sort (· ≤ ·)).map s.1)) := by
  let P := yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
    optFactor (zIterCommPoly F j (s.1.support.sort (· ≤ ·))
      ((s.1.support.sort (· ≤ ·)).map s.1)) 1
  have hw0 : FreeAlgebra.wordCoeff P 1 = 0 :=
    wordCoeff_one_eq_zero_of_sum_pos SuperVar.y _ _ 1 (by omega)
  rw [ut2SuperParamPoly_inr, ← lift_toFreeAlgebra v, toFreeAlgebra_fromFreeAlgebra hw0]
  simp [P, lift_toFreeAlgebra]

/-- Over a finite field `F`, `ut2SuperParamPoly F` is `F`-linearly independent modulo
`superId F (ut2Grading F)`. -/
theorem linearIndependent_ut2SuperParamPoly_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F ((superId F (ut2Grading F)).mkQ ∘ ut2SuperParamPoly F) := by
  classical
  rw [linearIndependent_iff']; intro S c hc
  have hf_id : (∑ p ∈ S, c p • ut2SuperParamPoly F p) ∈ superId F (ut2Grading F) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (superId F (ut2Grading F)).mkQ (∑ p ∈ S, c p • ut2SuperParamPoly F p) = 0
    simpa [map_sum, map_smul] using hc
  let S₀ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₁ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hsplit_S : ∑ p ∈ S, c p • ut2SuperParamPoly F p =
      (∑ e ∈ S₀, c (.inl e) • ut2SuperParamPoly F (.inl e)) +
        (∑ t ∈ S₁, c (.inr t) • ut2SuperParamPoly F (.inr t)) := by
    have hdisj : Disjoint (S₀.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₁.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨_, _, hb⟩ := Finset.mem_map.mp hx₂; cases hb
    have hunion : S = S₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₁.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; cases x <;> simp [S₀, S₁]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
  have hc_inl : ∀ e ∈ S₀, c (.inl e) = 0 := by
    let gY : NonUnitalFreeAlgebra F ℕ := ∑ e ∈ S₀, c (.inl e) • boundedExpMonomial F e
    have hgY_id : gY ∈ NonUnitalAlgebra.ordinaryTIdeal F F ℕ := by
      rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff, NonUnitalAlgebra.satisfiesPoly_iff]; intro u
      let v : SuperVar → UT 2 F := fun x ↦
        match x with | .y i => u i • elemMat F 0 0 le_rfl | .z _ => 0
      have hv : IsSuperValuation (ut2Grading F) v :=
        ⟨fun i ↦ mem_ut2Grading_zero_iff.mpr ⟨u i, 0, by simp [v]⟩, fun _ ↦ zero_mem _⟩
      have heval_f := hf_id v hv; rw [hsplit_S, map_add] at heval_f
      have heval_h : NonUnitalFreeAlgebra.eval v
          (∑ t ∈ S₁, c (.inr t) • ut2SuperParamPoly F (.inr t)) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun ⟨r, j, s⟩ _ ↦ ?_
        rw [map_smul, eval_ut2SuperParamPoly_inr, zIterCommPoly_def, map_iterCommutatorSeq]
        simp [v]
      rw [heval_h, add_zero] at heval_f
      let emb00 : F →ₙₐ[F] UT 2 F :=
        { toFun := fun a ↦ a • elemMat F 0 0 le_rfl, map_zero' := by simp,
          map_add' := fun a b ↦ add_smul a b _, map_smul' := fun r a ↦ by simp [smul_smul],
          map_mul' := fun a b ↦ by
            ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, mul_comm] }
      have hg_eq : NonUnitalFreeAlgebra.eval v
          (∑ e ∈ S₀, c (.inl e) • ut2SuperParamPoly F (.inl e)) =
          emb00 (NonUnitalFreeAlgebra.eval u gY) := by
        have h1 : (∑ e ∈ S₀, c (.inl e) • ut2SuperParamPoly F (.inl e)) = embedY F gY := by
          simp [gY, map_sum, map_smul]
        rw [h1, embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
        have hcomp : v ∘ SuperVar.y = emb00 ∘ u := rfl
        rw [hcomp, ← NonUnitalFreeAlgebra.comp_eval, NonUnitalAlgHom.comp_apply]
      rw [hg_eq] at heval_f
      simpa [emb00, Matrix.single] using
        congrArg (fun M : UT 2 F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) heval_f
    have hmk0 : (NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ gY = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hgY_id
    have hsum0 : ∑ e ∈ S₀, c (.inl e) •
        ((NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ ∘ boundedExpMonomial F) e = 0 := by
      simpa [gY, map_sum, map_smul] using hmk0
    exact linearIndependent_iff'.mp (linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal F)
      S₀ (fun e ↦ c (.inl e)) hsum0
  have hh_id : (∑ t ∈ S₁, c (.inr t) • ut2SuperParamPoly F (.inr t)) ∈
      superId F (ut2Grading F) := by
    have hg0 : (∑ e ∈ S₀, c (.inl e) • ut2SuperParamPoly F (.inl e)) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by simp [hc_inl e he]
    rwa [hsplit_S, hg0, zero_add] at hf_id
  intro p hp; cases p with
  | inl e => exact hc_inl e (Finset.mem_preimage.mpr hp)
  | inr t₀ =>
    rcases t₀ with ⟨r₀, j₀, s₀⟩
    have ht₀ : (r₀, j₀, s₀) ∈ S₁ := Finset.mem_preimage.mpr hp
    let Sj := S₁.filter (fun t ↦ t.2.1 = j₀)
    let pairEmb : BoundedExp (Fintype.card F) × ℕ × BoundedExp (Fintype.card F) →
        ((ℕ ⊕ ℕ) →₀ ℕ) := fun t ↦ t.1.1.mapDomain Sum.inl + t.2.2.1.mapDomain Sum.inr
    have hpair_inl : ∀ t i, pairEmb t (.inl i) = t.1.1 i := fun t i ↦ by
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have hpair_inr : ∀ t i, pairEmb t (.inr i) = t.2.2.1 i := fun t i ↦ by
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
    have hpair_inj : Set.InjOn pairEmb ↑Sj := by
      rintro ⟨r₁, j₁, s₁⟩ ht₁ ⟨r₂, j₂, s₂⟩ ht₂ h12
      have hj₁ : j₁ = j₀ := (Finset.mem_filter.mp ht₁).2
      have hj₂ : j₂ = j₀ := (Finset.mem_filter.mp ht₂).2
      have hr : r₁ = r₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        simpa [hpair_inl] using DFunLike.congr_fun h12 (.inl i)
      have hs : s₁ = s₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        simpa [hpair_inr] using DFunLike.congr_fun h12 (.inr i)
      subst hj₁ hj₂ hr hs; rfl
    let T : Finset ((ℕ ⊕ ℕ) →₀ ℕ) := Sj.image pairEmb
    let α : ((ℕ ⊕ ℕ) →₀ ℕ) → F := fun d ↦
      if hd : ∃ t ∈ Sj, pairEmb t = d then c (.inr hd.choose) else 0
    have hα_apply : ∀ t ∈ Sj, α (pairEmb t) = c (.inr t) := fun t ht ↦ by
      dsimp only [α]; split_ifs with hex
      · exact congrArg (fun x ↦ c (.inr x)) (hpair_inj hex.choose_spec.1 ht hex.choose_spec.2)
      · exact absurd ⟨t, ht, rfl⟩ hex
    have hdeg : ∀ d ∈ T, ∀ u : ℕ ⊕ ℕ, d u < Fintype.card F := by
      intro d hd u; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hd
      cases u with
      | inl i => rw [hpair_inl]; exact t.1.2 i
      | inr i => rw [hpair_inr]; exact t.2.2.2 i
    have heval : ∀ w : ℕ ⊕ ℕ → F, ∑ d ∈ T, α d * d.prod (fun u k ↦ w u ^ k) = 0 := fun w ↦ by
      let a : ℕ → F := w ∘ Sum.inl; let b : ℕ → F := w ∘ Sum.inr
      let v : SuperVar → UT 2 F := fun x ↦ match x with
        | .y i => a i • elemMat F 0 0 le_rfl + (a i + b i) • elemMat F 1 1 le_rfl
        | .z j => if j = j₀ then elemMat F 0 1 (by decide) else 0
      have hv : IsSuperValuation (ut2Grading F) v :=
        ⟨fun i ↦ mem_ut2Grading_zero_iff.mpr ⟨a i, a i + b i, rfl⟩, fun _ ↦ by
          dsimp [v]; split_ifs
          · exact elemMat_01_mem_ut2Grading_one F
          · exact zero_mem _⟩
      have heval_h := hh_id v hv
      have hcomm_step : ∀ (i k : ℕ) (γ : F),
          iterCommutator (γ • elemMat F 0 1 (by decide)) (v (.y i)) k =
            (γ * b i ^ k) • elemMat F 0 1 (by decide) := by
        intro i k; induction k with
        | zero => intro _; simp
        | succ _ ih =>
          intro γ; rw [iterCommutator_succ, ih, lieBracket_smul_left]
          have hbrk : lieBracket (elemMat F 0 1 (by decide)) (v (.y i)) =
              b i • elemMat F 0 1 (by decide) := by
            rw [lieBracket_def]; dsimp [v]
            ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single, mul_add, add_mul]
          rw [hbrk, smul_smul, pow_succ, mul_assoc]
      have hz_eval : ∀ s : BoundedExp (Fintype.card F),
          NonUnitalFreeAlgebra.eval v
              (zIterCommPoly F j₀ (s.1.support.sort (· ≤ ·))
                ((s.1.support.sort (· ≤ ·)).map s.1)) =
            (s.1.prod fun i k ↦ b i ^ k) • elemMat F 0 1 (by decide) := fun s ↦ by
        rw [zIterCommPoly_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.eval_of]
        have hvz : v (.z j₀) = (1 : F) • elemMat F 0 1 (by decide) := by simp [v]
        rw [hvz]
        have hseq : ∀ (l : List ℕ) (γ : F),
            iterCommutatorSeq (γ • elemMat F 0 1 (by decide))
                (List.map (fun p ↦ (NonUnitalFreeAlgebra.eval v p.1, p.2))
                  (List.map (fun p ↦ (NonUnitalFreeAlgebra.of (R := F) (.y p.1), p.2))
                    (l.zip (l.map s.1)))) =
              (γ * (l.map fun i ↦ b i ^ s.1 i).prod) • elemMat F 0 1 (by decide) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons _ _ ih =>
            intro γ; simp only [List.map_cons, List.zip_cons_cons, iterCommutatorSeq_cons,
              NonUnitalFreeAlgebra.eval_of, hcomm_step, ih, List.prod_cons, mul_assoc]
        rw [hseq (s.1.support.sort (· ≤ ·)) (1 : F), one_mul, ← Multiset.prod_coe,
          ← Multiset.map_coe, Finset.sort_eq, Finsupp.prod]; rfl
      have hy_mul_e01 : ∀ (i d : ℕ) (β : F),
          v (.y i) ^ d * (β • elemMat F 0 1 (by decide)) =
            (a i ^ d * β) • elemMat F 0 1 (by decide) := by
        intro i d; induction d with
        | zero => intro _; simp
        | succ _ ih =>
          intro β; rw [pow_succ', mul_assoc, ih]
          have h1 : v (.y i) * elemMat F 0 1 (by decide) = a i • elemMat F 0 1 (by decide) := by
            dsimp [v]; ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single, add_mul]
          rw [mul_smul_comm, h1, smul_smul, pow_succ']; ring_nf
      have hpref_eval : ∀ (r : BoundedExp (Fintype.card F)) (β : F),
          FreeAlgebra.lift F v
              (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
            (β • elemMat F 0 1 (by decide)) =
          ((r.1.prod fun i k ↦ a i ^ k) * β) • elemMat F 0 1 (by decide) := fun r β ↦ by
        let N := r.1.support.sup id + 1
        rw [yPrefixPoly_map_range, map_list_prod, List.map_map]
        have hlist : ∀ (l : List ℕ) (γ : F),
            (l.map (⇑(FreeAlgebra.lift F v) ∘
                fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ r.1 i)).prod *
              (γ • elemMat F 0 1 (by decide)) =
            ((l.map fun i ↦ a i ^ r.1 i).prod * γ) • elemMat F 0 1 (by decide) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons _ _ ih =>
            intro γ; rw [List.map_cons, List.prod_cons, Function.comp_apply, map_pow,
              FreeAlgebra.lift_ι_apply, mul_assoc, ih, hy_mul_e01, List.map_cons, List.prod_cons,
              mul_assoc]
        rw [hlist (List.range N) β]
        have hprod_eq : ((List.range N).map fun i ↦ a i ^ r.1 i).prod =
            r.1.prod (fun i k ↦ a i ^ k) := by
          change ∏ i ∈ Finset.range N, a i ^ r.1 i = ∏ i ∈ r.1.support, a i ^ r.1 i
          refine (Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ hi ↦ ?_).symm
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hprod_eq]
      rw [map_sum] at heval_h
      have hfilter_sum :
          ∑ t ∈ S₁, NonUnitalFreeAlgebra.eval v (c (.inr t) • ut2SuperParamPoly F (.inr t)) =
            (∑ t ∈ Sj, c (.inr t) * (t.1.1.prod fun i k ↦ a i ^ k) *
              (t.2.2.1.prod fun i k ↦ b i ^ k)) • elemMat F 0 1 (by decide) := by
        rw [Finset.sum_smul]
        have hsub : ∑ t ∈ S₁, NonUnitalFreeAlgebra.eval v
              (c (.inr t) • ut2SuperParamPoly F (.inr t)) =
            ∑ t ∈ Sj, NonUnitalFreeAlgebra.eval v
              (c (.inr t) • ut2SuperParamPoly F (.inr t)) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨r, j, s⟩ ht hnot ↦ ?_).symm
          have hj_ne : j ≠ j₀ := fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨ht, hEq⟩)
          rw [map_smul, eval_ut2SuperParamPoly_inr, zIterCommPoly_def, map_iterCommutatorSeq]
          simp [v, hj_ne]
        rw [hsub]; refine Finset.sum_congr rfl fun ⟨r, j, s⟩ ht ↦ ?_
        have hj_eq : j = j₀ := (Finset.mem_filter.mp ht).2; subst hj_eq
        rw [map_smul, eval_ut2SuperParamPoly_inr, hz_eval, hpref_eval, smul_smul, mul_assoc]
      rw [hfilter_sum] at heval_h
      have h01 := congrArg (fun M : UT 2 F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) heval_h
      simp only [SetLike.val_smul, coe_elemMat, Matrix.smul_apply, Matrix.single_apply_same,
        smul_eq_mul, mul_one, ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
      rw [Finset.sum_image hpair_inj]
      have hcongr : ∑ t ∈ Sj, α (pairEmb t) * (pairEmb t).prod (fun u k ↦ w u ^ k) =
          ∑ t ∈ Sj, c (.inr t) * (t.1.1.prod fun i k ↦ a i ^ k) *
            (t.2.2.1.prod fun i k ↦ b i ^ k) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hα_apply t ht, mul_assoc]; congr 1; dsimp [pairEmb]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
          Finsupp.prod_mapDomain_index_inj Sum.inr_injective]; rfl
      rwa [hcongr]
    have hzero := coeff_eq_zero_of_sum_prod_pow_eq_zero α hdeg heval (pairEmb (r₀, j₀, s₀))
      (Finset.mem_image_of_mem pairEmb (Finset.mem_filter.mpr ⟨ht₀, rfl⟩))
    rwa [hα_apply (r₀, j₀, s₀) (Finset.mem_filter.mpr ⟨ht₀, rfl⟩)] at hzero

/-- `ut2SuperParamPoly F` is injective on `UT2SuperParam F`. -/
theorem ut2SuperParamPoly_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (ut2SuperParamPoly F) :=
  Function.Injective.of_comp (linearIndependent_ut2SuperParamPoly_mod_superId F).injective

/-- Canonical bijection between `UT2SuperParam F` and `ut2SuperBasisSet F`. -/
noncomputable def ut2SuperParamEquiv (F : Type*) [Field F] [Fintype F] :
    UT2SuperParam F ≃ ut2SuperBasisSet F :=
  (Equiv.ofInjective _ (ut2SuperParamPoly_injective F)).trans
    (Set.equivOfEq (range_ut2SuperParamPoly F))

@[simp, grind =]
theorem coe_ut2SuperParamEquiv_apply {F : Type*} [Field F] [Fintype F] (p : UT2SuperParam F) :
    (ut2SuperParamEquiv F p : NonUnitalFreeAlgebra F SuperVar) = ut2SuperParamPoly F p := by
  simp [ut2SuperParamEquiv]

/-- Over a finite field `F`, `ut2SuperBasisSet F` is `F`-linearly independent modulo
`superId F (ut2Grading F)`. -/
theorem linearIndependent_ut2SuperBasisSet_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((superId F (ut2Grading F)).mkQ ∘ Subtype.val : ut2SuperBasisSet F → _) := by
  refine (linearIndependent_equiv' (ut2SuperParamEquiv F) ?_).mp
    (linearIndependent_ut2SuperParamPoly_mod_superId F)
  ext p; simp

/-- `Submodule.span F (ut2SuperBasisSet F)` is disjoint from `superId F (ut2Grading F)`. -/
theorem disjoint_span_ut2SuperBasisSet_superId (F : Type*) [Field F] [Fintype F] :
    Disjoint (Submodule.span F (ut2SuperBasisSet F)) (superId F (ut2Grading F)) := by
  have hdisj := Submodule.range_ker_disjoint (linearIndependent_ut2SuperBasisSet_mod_superId F)
  rwa [Subtype.range_coe, Submodule.ker_mkQ] at hdisj

/-- Any linear combination of elements of `ut2SuperBasisSet F` lying in `superId F (ut2Grading F)`
is identically zero. -/
theorem eq_zero_of_mem_span_ut2SuperBasisSet_of_mem_superId
    {F : Type*} [Field F] [Fintype F] {f : NonUnitalFreeAlgebra F SuperVar}
    (hspan : f ∈ Submodule.span F (ut2SuperBasisSet F))
    (hid : f ∈ superId F (ut2Grading F)) : f = 0 :=
  (disjoint_span_ut2SuperBasisSet_superId F).le_bot ⟨hspan, hid⟩

/-- Over a finite field `F`, `superId F (ut2Grading F)` equals `ut2SuperIdealI F`. -/
theorem superId_ut2_eq_ut2SuperIdealI (F : Type*) [Field F] [Fintype F] :
    superId F (ut2Grading F) = ut2SuperIdealI F := by
  refine le_antisymm ?_ (ut2SuperIdealI_le_superId F); intro f hf
  have htop := span_ut2SuperBasisSet_mod_I_eq_top F; rw [← Submodule.map_span] at htop
  obtain ⟨f', hf'_span, hf'_eq⟩ := Submodule.mem_map.mp
    (htop.symm ▸ Submodule.mem_top : (ut2SuperIdealI F).mkQ f ∈ _)
  have hsub_I : f - f' ∈ ut2SuperIdealI F := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (ut2SuperIdealI F).mkQ (f - f') = 0; rw [map_sub, hf'_eq, sub_self]
  have hf'_id : f' ∈ superId F (ut2Grading F) := by
    have h := sub_mem hf (ut2SuperIdealI_le_superId F hsub_I); rwa [sub_sub_cancel] at h
  simpa [eq_zero_of_mem_span_ut2SuperBasisSet_of_mem_superId hf'_span hf'_id] using hsub_I

/-- Over a finite field `F`, `ut2SuperGen F` is a $T_2$-basis of `superId F (ut2Grading F)`. -/
theorem isT2Basis_ut2 (F : Type*) [Field F] [Fintype F] :
    IsT2Basis F (superId F (ut2Grading F)) (ut2SuperGen F) := superId_ut2_eq_ut2SuperIdealI F

/-- Linear `F`-basis of $F\langle Y \cup Z\rangle / \mathrm{Id}^{\mathrm{gr}}(UT_2)$ indexed by
`ut2SuperBasisSet F`. -/
noncomputable def ut2SuperQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis (ut2SuperBasisSet F) F
      (NonUnitalFreeAlgebra F SuperVar ⧸ superId F (ut2Grading F)) :=
  Module.Basis.mk (linearIndependent_ut2SuperBasisSet_mod_superId F) (by
    rw [Set.range_comp, Subtype.range_coe, superId_ut2_eq_ut2SuperIdealI F,
      span_ut2SuperBasisSet_mod_I_eq_top F])

/-- Action of `ut2SuperQuotBasis F` on a basis element `f : ut2SuperBasisSet F`. -/
@[simp, grind =]
theorem ut2SuperQuotBasis_apply {F : Type*} [Field F] [Fintype F] (f : ut2SuperBasisSet F) :
    ut2SuperQuotBasis F f = Submodule.Quotient.mk f.1 := Module.Basis.mk_apply _ _ f

/-- Every product of two odd homogeneous polynomials belongs to `superId F (ut2Grading F)`. -/
theorem mul_mem_superId_ut2_of_mem_freeSuperGrading_one {F : Type*} [CommRing F]
    {a b : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 1) (hb : b ∈ freeSuperGrading F 1) :
    a * b ∈ superId F (ut2Grading F) := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y _ => 0 | .z 0 => a | .z (_ + 1) => b
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun _ ↦ zero_mem _, fun j ↦ by cases j with | zero => exact ha | succ _ => exact hb⟩
  simpa [σ] using (isT2Ideal_superId (isSuperGrading_ut2Grading F)).2.2
    (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ (zz_mem_superId_ut2 F)

/-- Every product of two `zIterCommPoly` polynomials belongs to `superId F (ut2Grading F)`. -/
theorem zIterCommPoly_mul_zIterCommPoly_mem_superId_ut2 (F : Type*) [CommRing F]
    (j k : ℕ) (js ss ks ts : List ℕ) :
    zIterCommPoly F j js ss * zIterCommPoly F k ks ts ∈ superId F (ut2Grading F) :=
  mul_mem_superId_ut2_of_mem_freeSuperGrading_one
    (zIterCommPoly_mem_freeSuperGrading_one F j js ss)
    (zIterCommPoly_mem_freeSuperGrading_one F k ks ts)

/-- Every ordered $q$-commutator in even variables embeds via `embedY F` into
`superId F (ut2Grading F)`. -/
theorem embedY_mem_superId_ut2_of_isOrderedQCommutator {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p) :
    embedY F p ∈ superId F (ut2Grading F) := by
  apply ut2SuperIdealI_le_superId F
  have hseq_I : ∀ (l : List (NonUnitalFreeAlgebra F ℕ × ℕ)) {u : NonUnitalFreeAlgebra F ℕ},
      embedY F u ∈ ut2SuperIdealI F → embedY F (iterCommutatorSeq u l) ∈ ut2SuperIdealI F := by
    intro l; induction l with
    | nil => intro _ hu; exact hu
    | cons hd _ ih =>
      intro _ hu; rw [iterCommutatorSeq_cons]; refine ih ?_; rw [map_iterCommutator]
      exact iterCommutator_left_mem_I hu (embedY F hd.1) hd.2
  rcases hp with ⟨j₁, j₂, _, _, s₂, _, _, _, _, _, _, _, hs₂, _, _, rfl⟩ | ⟨l₁, _, _, _, _, rfl⟩
  · rw [qCommTypeI_def, iterCommutatorSeq_cons]; refine hseq_I _ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs₂; dsimp only
    rw [add_comm m 1, iterCommutator_add, iterCommutator_one, map_iterCommutator, map_lieBracket,
      embedY_of, embedY_of]
    exact iterCommutator_left_mem_I
      (even_lieBracket_even_mem_I (of_y_mem_freeSuperGrading_zero F j₁)
        (of_y_mem_freeSuperGrading_zero F j₂)) _ m
  · rw [qCommTypeII_def]; refine hseq_I _ ?_
    rw [map_frobDiff, embedY_of]; exact even_frobDiff_mem_I (of_y_mem_freeSuperGrading_zero F l₁)
end LinearIndependenceAndBasis

/-! ### 5. Concrete finite-field witnesses over `ZMod 2` and `ZMod 3` -/
section ConcreteWitnesses
/-- Concrete $T_2$-basis witness for `(UT 2 (ZMod 2), ut2Grading (ZMod 2))` and linear independence
of $y_0$, $z_0$, and $[z_0, y_0]$ modulo `superId (ZMod 2) (ut2Grading (ZMod 2))`. -/
theorem ut2_superId_witness_zmod2 :
    IsT2Basis (ZMod 2) (superId (ZMod 2) (ut2Grading (ZMod 2))) (ut2SuperGen (ZMod 2)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 2) (.y 0) * NonUnitalFreeAlgebra.of (.y 0) -
      NonUnitalFreeAlgebra.of (.y 0) ∈ superId (ZMod 2) (ut2Grading (ZMod 2)) ∧
    LinearIndependent (ZMod 2) ((superId (ZMod 2) (ut2Grading (ZMod 2))).mkQ ∘
      ![NonUnitalFreeAlgebra.of (R := ZMod 2) (.y 0),
        NonUnitalFreeAlgebra.of (R := ZMod 2) (.z 0),
        lieBracket (NonUnitalFreeAlgebra.of (R := ZMod 2) (.z 0))
          (NonUnitalFreeAlgebra.of (.y 0))]) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨isT2Basis_ut2 (ZMod 2), ?_, ?_⟩
  · simpa [frobDiff_def, hcard] using frobDiff_y_mem_superId_ut2 (ZMod 2)
  · have he1_ne : Finsupp.single (0 : ℕ) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have he1_lt : ∀ i : ℕ, Finsupp.single 0 1 i < Fintype.card (ZMod 2) := fun i ↦ by
      rw [hcard]; by_cases hi : i = 0; · subst hi; simp
      · rw [Finsupp.single_eq_of_ne hi]; decide
    have h0_lt : ∀ i : ℕ, (0 : ℕ →₀ ℕ) i < Fintype.card (ZMod 2) := fun _ ↦ Fintype.card_pos
    let p₀ : UT2SuperParam (ZMod 2) := .inl ⟨Finsupp.single 0 1, he1_ne, he1_lt⟩
    let p₁ : UT2SuperParam (ZMod 2) := .inr (⟨0, h0_lt⟩, 0, ⟨0, h0_lt⟩)
    let p₂ : UT2SuperParam (ZMod 2) := .inr (⟨0, h0_lt⟩, 0, ⟨Finsupp.single 0 1, he1_lt⟩)
    let idx : Fin 3 → UT2SuperParam (ZMod 2) := ![p₀, p₁, p₂]
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab | (
        exfalso
        have hs := congrArg (fun x : BoundedExp _ × ℕ × BoundedExp _ ↦ x.2.2.1) (Sum.inr.inj hab)
        exact he1_ne (by first | exact hs | exact hs.symm))
    have hli := (linearIndependent_ut2SuperParamPoly_mod_superId (ZMod 2)).comp idx hidx_inj
    have hfun : ((superId (ZMod 2) (ut2Grading (ZMod 2))).mkQ ∘ ut2SuperParamPoly (ZMod 2)) ∘ idx =
        (superId (ZMod 2) (ut2Grading (ZMod 2))).mkQ ∘
          ![NonUnitalFreeAlgebra.of (.y 0), NonUnitalFreeAlgebra.of (.z 0),
            lieBracket (NonUnitalFreeAlgebra.of (.z 0)) (NonUnitalFreeAlgebra.of (.y 0))] := by
      have hsupp : (Finsupp.single (0 : ℕ) 1).support = {0} := by ext x; simp
      ext k; fin_cases k
      · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply]
        dsimp [idx, p₀]; rw [boundedExpMonomial_def, hsupp]; simp
      · simp [idx, p₁, yPrefixPoly_def]
      · rw [Function.comp_apply, Function.comp_apply]; dsimp [idx, p₂]
        rw [yPrefixPoly_eq_one_of_sum_eq_zero (ZMod 2) (by simp), one_mul, optFactor_one,
          fromFreeAlgebra_toFreeAlgebra, hsupp]; simp [zIterCommPoly_def]
    rwa [hfun] at hli

/-- Concrete $T_2$-basis and exponent-sharpness witness over `ZMod 3`: $y_0^3 - y_0$ belongs to
`superId (ZMod 3) (ut2Grading (ZMod 3))`, whereas $y_0^2 - y_0$ does not. -/
theorem ut2_superId_witness_zmod3 :
    IsT2Basis (ZMod 3) (superId (ZMod 3) (ut2Grading (ZMod 3))) (ut2SuperGen (ZMod 3)) ∧
    nuPow (NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 0)) 3 -
      NonUnitalFreeAlgebra.of (.y 0) ∈ superId (ZMod 3) (ut2Grading (ZMod 3)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 0) * NonUnitalFreeAlgebra.of (.y 0) -
      NonUnitalFreeAlgebra.of (.y 0) ∉ superId (ZMod 3) (ut2Grading (ZMod 3)) := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨isT2Basis_ut2 (ZMod 3), ?_, ?_⟩
  · simpa [frobDiff_def, hcard] using frobDiff_y_mem_superId_ut2 (ZMod 3)
  · intro hmem
    let v : SuperVar → UT 2 (ZMod 3) := fun x ↦
      match x with | .y _ => (2 : ZMod 3) • elemMat (ZMod 3) 0 0 le_rfl | .z _ => 0
    have hv : IsSuperValuation (ut2Grading (ZMod 3)) v :=
      ⟨fun _ ↦ mem_ut2Grading_zero_iff.mpr ⟨2, 0, by simp [v]⟩, fun _ ↦ zero_mem _⟩
    have heval := hmem v hv; rw [map_sub, map_mul, NonUnitalFreeAlgebra.eval_of] at heval
    have h00_val : ((v (.y 0) * v (.y 0) - v (.y 0) : UT 2 (ZMod 3)) :
        Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = 2 := by
      dsimp [v]; change (2 : ZMod 3) * 1 * (2 * 1) + 2 * 0 * (2 * 0) - 2 * 1 = 2; decide
    rw [heval] at h00_val; exact absurd h00_val (by decide)
end ConcreteWitnesses
end Papers.arxiv_2105_03359
