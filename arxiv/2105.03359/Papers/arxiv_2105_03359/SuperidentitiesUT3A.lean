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

public import Papers.arxiv_2105_03359.CommutatorReductionQ
public import Papers.arxiv_2105_03359.SuperidentitiesUT2
public import Papers.arxiv_2105_03359.TriangularBasisSpan

/-!
# Grading $(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ on $UT_3$, $T_2$-Ideal $J$, and Quotient Spanning

This module formalizes the first part of Section 3 of Quispe Urure and Gouveia
(`arXiv:2105.03359v1`) on $UT_3(F)$ equipped with the elementary $\mathbb{Z}_2$-grading
$(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ over a finite field $F$, establishing the supergrading,
generator validity, commutator-product $Z$-degree bounds, and spanning of the quotient modulo $J$
(supporting `Papers.arxiv_2105_03359.SuperidentitiesUT3AThm`), under standard Lean axioms:

1. **The grading $(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ on `UT 3 F`**:
   `ut3GradingA`, coordinate characterizations `mem_ut3GradingA_zero_iff` and
   `mem_ut3GradingA_one_iff`, entry characterizations `mem_ut3GradingA_zero_iff_entry` and
   `mem_ut3GradingA_one_iff_entry`, `isSuperGrading_ut3GradingA`, and
   `instGradedAlgebraUt3GradingA`.
2. **Block homomorphisms, $T_2$-ideal $J$, Frobenius formula, and validity in
   $\mathrm{Id}(\mathcal{A})$**:
   `ut2ToUt3AEven`, `splitUt3AEven`, `ut3AGen`, `ut3AGen_eq_union`, `idealJ`, `idealM_le_idealJ`,
   `ut3GradingA_pow_card_sub_self`, `ut3AGen_subset_superId`, and `idealJ_le_superId`.
3. **Commutator product $Z$-degree analysis modulo $J$**:
   `zDeg_of_varCommutator_mul_notMem_idealJ`, `zDeg_of_isVarCommutator_mul_notMem_idealJ`, and
   `varCommutator_mul_mul_mem_idealJ`.
4. **Candidate basis `ut3ABasisSet` and quotient spanning modulo $J$**:
   `ut3ABasisSet`, `liftYFree`, and `span_ut3ABasisSet_mod_idealJ_eq_top`.

## Main declarations

- `Papers.arxiv_2105_03359.ut3GradingA`,
  `Papers.arxiv_2105_03359.mem_ut3GradingA_zero_iff`,
  `Papers.arxiv_2105_03359.mem_ut3GradingA_one_iff`,
  `Papers.arxiv_2105_03359.isSuperGrading_ut3GradingA`,
  `Papers.arxiv_2105_03359.instGradedAlgebraUt3GradingA`
- `Papers.arxiv_2105_03359.ut2ToUt3AEven`, `Papers.arxiv_2105_03359.splitUt3AEven`,
  `Papers.arxiv_2105_03359.ut3AGen`, `Papers.arxiv_2105_03359.idealJ`,
  `Papers.arxiv_2105_03359.idealM_le_idealJ`,
  `Papers.arxiv_2105_03359.ut3GradingA_pow_card_sub_self`,
  `Papers.arxiv_2105_03359.ut3AGen_subset_superId`,
  `Papers.arxiv_2105_03359.idealJ_le_superId`
- `Papers.arxiv_2105_03359.zDeg_of_varCommutator_mul_notMem_idealJ`,
  `Papers.arxiv_2105_03359.zDeg_of_isVarCommutator_mul_notMem_idealJ`,
  `Papers.arxiv_2105_03359.varCommutator_mul_mul_mem_idealJ`
- `Papers.arxiv_2105_03359.ut3ABasisSet`,
  `Papers.arxiv_2105_03359.span_ut3ABasisSet_mod_idealJ_eq_top`

## Source correspondence

- Section 3 (`Superidentities of UT_3 with the grading (A^(0), A^(1))`, lines 383–571 of
  `artigoversaofinalarkiv.tex`): grading definition (lines 390–394), Proposition 3.1
  `\label{propo superidentities A}` (lines 400–419), Equation (5) `\label{equation q commutator}`
  (lines 421–428), Lemma 3.4 `\label{lemma ppp}` (lines 522–538), and Proposition 3.5
  `\label{generators module J}` (lines 542–571). (Lemmas 3.2 and 3.3 are formalized in
  `CommutatorReduction.lean` and `CommutatorReductionQ.lean`; Theorem 2 and the subalgebra repair
  for lines 615–618 are formalized in `SuperidentitiesUT3AThm.lean`.)

## Formalization Notes

- None in lines 383–571; see `Papers/arxiv_2105_03359/SuperidentitiesUT3AThm.lean` for the
  graded-subalgebra discrepancy and repair in lines 615–618.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. The grading `(𝒜⁰, 𝒜¹)` on `UT 3 F` -/

section GradingA

/-- Elementary $\mathbb{Z}_2$-supergrading $(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ on `UT 3 F`
with even component $\mathrm{span}_F\{e_{00}, e_{11}, e_{22}, e_{12}\}$ and odd component
$\mathrm{span}_F\{e_{01}, e_{02}\}$. -/
def ut3GradingA (F : Type*) [CommRing F] : ZMod 2 → Submodule F (UT 3 F)
  | 0 => Submodule.span F
      {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl,
        elemMat F 1 2 (by decide)}
  | 1 => Submodule.span F {elemMat F 0 1 (by decide), elemMat F 0 2 (by decide)}

/-- Definitional formula for `ut3GradingA`. -/
theorem ut3GradingA_def (F : Type*) [CommRing F] (i : ZMod 2) :
    ut3GradingA F i = match i with
      | 0 => Submodule.span F
          {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl,
            elemMat F 1 2 (by decide)}
      | 1 => Submodule.span F {elemMat F 0 1 (by decide), elemMat F 0 2 (by decide)} := rfl

/-- Even component `ut3GradingA F 0` as the span of `e_{00}`, `e_{11}`, `e_{22}`, and `e_{12}`. -/
@[simp, grind =]
theorem ut3GradingA_zero (F : Type*) [CommRing F] :
    ut3GradingA F 0 = Submodule.span F
      {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl,
        elemMat F 1 2 (by decide)} := rfl

/-- Odd component `ut3GradingA F 1` as the span of `e_{01}` and `e_{02}`. -/
@[simp, grind =]
theorem ut3GradingA_one (F : Type*) [CommRing F] :
    ut3GradingA F 1 = Submodule.span F {elemMat F 0 1 (by decide), elemMat F 0 2 (by decide)} :=
  rfl

private theorem ut3_lower_eq_zero {F : Type*} [CommRing F] (A : UT 3 F) :
    (A : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 :=
  ⟨(mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 1),
   (mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 2),
   (mem_UT_iff.mp A.2) (by decide : (1 : Fin 3) < 2)⟩

/-- Entry characterization of `ut3GradingA F 0`: vanishing of the `(0, 1)` and `(0, 2)` entries. -/
theorem mem_ut3GradingA_zero_iff_entry {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingA F 0 ↔
      (A : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by
  refine ⟨fun hA ↦ ?_, fun ⟨h01, h02⟩ ↦ ?_⟩
  · let P : Submodule F (UT 3 F) :=
      { carrier := {B | (B : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 ∧
          (B : Matrix (Fin 3) (Fin 3) F) 0 2 = 0}
        zero_mem' := by simp
        add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨by simp [a1, b1], by simp [a2, b2]⟩
        smul_mem' := fun r _ ⟨a1, a2⟩ ↦ ⟨by simp [a1], by simp [a2]⟩ }
    have hle : ut3GradingA F 0 ≤ P := by
      rw [ut3GradingA_zero]
      refine Submodule.span_le.mpr ?_
      rintro B (rfl | rfl | rfl | rfl) <;> exact ⟨by simp [Matrix.single], by simp [Matrix.single]⟩
    exact hle hA
  · obtain ⟨h10, h20, h21⟩ := ut3_lower_eq_zero A
    have hdecomp : A =
        (A : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
          (A : Matrix (Fin 3) (Fin 3) F) 1 1 • elemMat F 1 1 le_rfl +
          (A : Matrix (Fin 3) (Fin 3) F) 2 2 • elemMat F 2 2 le_rfl +
          (A : Matrix (Fin 3) (Fin 3) F) 1 2 • elemMat F 1 2 (by decide) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, h01, h02, h10, h20, h21]
    rw [hdecomp, ut3GradingA_zero]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Coordinate characterization of `ut3GradingA F 0` as
$a e_{00} + b e_{11} + c e_{22} + d e_{12}$. -/
theorem mem_ut3GradingA_zero_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingA F 0 ↔
      ∃ a b c d : F,
        A = a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl +
          c • elemMat F 2 2 le_rfl + d • elemMat F 1 2 (by decide) := by
  rw [mem_ut3GradingA_zero_iff_entry]
  refine ⟨fun ⟨h01, h02⟩ ↦ ⟨(A : Matrix (Fin 3) (Fin 3) F) 0 0,
      (A : Matrix (Fin 3) (Fin 3) F) 1 1, (A : Matrix (Fin 3) (Fin 3) F) 2 2,
      (A : Matrix (Fin 3) (Fin 3) F) 1 2, ?_⟩,
    fun ⟨a, b, c, d, h⟩ ↦ by subst h; simp [Matrix.single]⟩
  obtain ⟨h10, h20, h21⟩ := ut3_lower_eq_zero A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, h01, h02, h10, h20, h21]

/-- Coordinate characterization of `ut3GradingA F 1` as $u e_{01} + v e_{02}$. -/
theorem mem_ut3GradingA_one_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingA F 1 ↔
      ∃ u v : F, A = u • elemMat F 0 1 (by decide) + v • elemMat F 0 2 (by decide) := by
  rw [ut3GradingA_one, Submodule.mem_span_pair]
  exact ⟨fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm⟩, fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm⟩⟩

/-- Entry characterization of `ut3GradingA F 1`: vanishing of the `(0, 0)`, `(1, 1)`, `(2, 2)`,
and `(1, 2)` entries. -/
theorem mem_ut3GradingA_one_iff_entry {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingA F 1 ↔
      (A : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) F) 1 1 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 ∧
        (A : Matrix (Fin 3) (Fin 3) F) 1 2 = 0 := by
  rw [mem_ut3GradingA_one_iff]
  refine ⟨fun ⟨u, v, h⟩ ↦ by subst h; simp [Matrix.single], fun ⟨h00, h11, h22, h12⟩ ↦
    ⟨(A : Matrix (Fin 3) (Fin 3) F) 0 1, (A : Matrix (Fin 3) (Fin 3) F) 0 2, ?_⟩⟩
  obtain ⟨h10, h20, h21⟩ := ut3_lower_eq_zero A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, h00, h11, h22, h12, h10, h20, h21]

/-- The off-diagonal elementary matrix `e_{01}` belongs to `ut3GradingA F 1`. -/
theorem elemMat_01_mem_ut3GradingA_one (F : Type*) [CommRing F] :
    elemMat F 0 1 (by decide) ∈ ut3GradingA F 1 :=
  Submodule.subset_span (by simp)

/-- The multiplicative identity `1 : UT 3 F` belongs to `ut3GradingA F 0`. -/
theorem one_mem_ut3GradingA_zero (F : Type*) [CommRing F] :
    (1 : UT 3 F) ∈ ut3GradingA F 0 :=
  mem_ut3GradingA_zero_iff_entry.mpr ⟨rfl, rfl⟩

/-- `(ut3GradingA F 0, ut3GradingA F 1)` is a $\mathbb{Z}_2$-supergrading on `UT 3 F`. -/
theorem isSuperGrading_ut3GradingA (F : Type*) [CommRing F] :
    IsSuperGrading F (ut3GradingA F) := by
  refine ⟨fun A ↦ ⟨(A : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
        (A : Matrix (Fin 3) (Fin 3) F) 1 1 • elemMat F 1 1 le_rfl +
        (A : Matrix (Fin 3) (Fin 3) F) 2 2 • elemMat F 2 2 le_rfl +
        (A : Matrix (Fin 3) (Fin 3) F) 1 2 • elemMat F 1 2 (by decide),
      mem_ut3GradingA_zero_iff.mpr ⟨_, _, _, _, rfl⟩,
      (A : Matrix (Fin 3) (Fin 3) F) 0 1 • elemMat F 0 1 (by decide) +
        (A : Matrix (Fin 3) (Fin 3) F) 0 2 • elemMat F 0 2 (by decide),
      mem_ut3GradingA_one_iff.mpr ⟨_, _, rfl⟩, ?_⟩, ?_, fun i j x hx y hy ↦ ?_⟩
  · obtain ⟨h10, h20, h21⟩ := ut3_lower_eq_zero A
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, h10, h20, h21]
  · rw [Submodule.disjoint_def]; intro A h0 h1
    obtain ⟨h01, h02⟩ := mem_ut3GradingA_zero_iff_entry.mp h0
    obtain ⟨h00, h11, h22, h12⟩ := mem_ut3GradingA_one_iff_entry.mp h1
    obtain ⟨h10, h20, h21⟩ := ut3_lower_eq_zero A
    ext r s
    fin_cases r <;> fin_cases s <;> simp [h00, h01, h02, h11, h12, h22, h10, h20, h21]
  · obtain ⟨hx10, hx20, hx21⟩ := ut3_lower_eq_zero x
    obtain ⟨hy10, hy20, hy21⟩ := ut3_lower_eq_zero y
    fin_cases i <;> fin_cases j
    · change x * y ∈ ut3GradingA F 0; rw [mem_ut3GradingA_zero_iff_entry]
      obtain ⟨hx01, hx02⟩ := mem_ut3GradingA_zero_iff_entry.mp hx
      obtain ⟨hy01, hy02⟩ := mem_ut3GradingA_zero_iff_entry.mp hy
      simp [Matrix.mul_apply, Fin.sum_univ_three, hx01, hx02, hy01, hy02, hy21]
    · change x * y ∈ ut3GradingA F 1; rw [mem_ut3GradingA_one_iff_entry]
      obtain ⟨hy00, hy11, hy22, hy12⟩ := mem_ut3GradingA_one_iff_entry.mp hy
      simp [Matrix.mul_apply, Fin.sum_univ_three, hx10, hx20, hx21, hy10, hy20, hy21,
        hy00, hy11, hy22, hy12]
    · change x * y ∈ ut3GradingA F 1; rw [mem_ut3GradingA_one_iff_entry]
      obtain ⟨hx00, hx11, hx22, hx12⟩ := mem_ut3GradingA_one_iff_entry.mp hx
      simp [Matrix.mul_apply, Fin.sum_univ_three, hx10, hx20, hx21, hy10, hy20, hy21,
        hx00, hx11, hx22, hx12]
    · change x * y ∈ ut3GradingA F 0; rw [mem_ut3GradingA_zero_iff_entry]
      obtain ⟨hx00, _, _, _⟩ := mem_ut3GradingA_one_iff_entry.mp hx
      obtain ⟨_, hy11, hy22, hy12⟩ := mem_ut3GradingA_one_iff_entry.mp hy
      simp [Matrix.mul_apply, Fin.sum_univ_three, hx00, hy21, hy11, hy22, hy12]

/-- Canonical Mathlib `GradedAlgebra` instance on `UT 3 F` induced by `ut3GradingA F`. -/
noncomputable instance instGradedAlgebraUt3GradingA (F : Type*) [CommRing F] :
    GradedAlgebra (ut3GradingA F) :=
  gradedAlgebraOfIsSuperGrading (isSuperGrading_ut3GradingA F) (one_mem_ut3GradingA_zero F)

end GradingA

/-! ### 2. Block embedding, $T_2$-ideal $J$, Frobenius formula, and validity in `superId` -/

section GeneratorsAndValidity

/-- Non-unital `F`-algebra embedding of `UT 2 F` into the lower-right $2 \times 2$ block
$\mathrm{span}_F\{e_{11}, e_{22}, e_{12}\} \subseteq \mathcal{A}^{(0)}$ of `UT 3 F`. -/
def ut2ToUt3AEven (F : Type*) [CommRing F] : UT 2 F →ₙₐ[F] UT 3 F where
  toFun M :=
    (M : Matrix (Fin 2) (Fin 2) F) 0 0 • elemMat F 1 1 le_rfl +
      (M : Matrix (Fin 2) (Fin 2) F) 1 1 • elemMat F 2 2 le_rfl +
      (M : Matrix (Fin 2) (Fin 2) F) 0 1 • elemMat F 1 2 (by decide)
  map_zero' := by simp
  map_add' M N := by
    simp only [Subalgebra.coe_add, Matrix.add_apply, add_smul]
    abel
  map_smul' r M := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, ← smul_smul,
      MonoidHom.id_apply, smul_add]
  map_mul' M N := by
    have hM : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
      (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
    have hN : (N : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
      (mem_UT_iff.mp N.2) (by decide : (0 : Fin 2) < 1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.single, hM, hN]

/-- Definitional formula for `ut2ToUt3AEven`. -/
theorem ut2ToUt3AEven_def (F : Type*) [CommRing F] (M : UT 2 F) :
    ut2ToUt3AEven F M =
      (M : Matrix (Fin 2) (Fin 2) F) 0 0 • elemMat F 1 1 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 1 1 • elemMat F 2 2 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 0 1 • elemMat F 1 2 (by decide) := rfl

/-- `ut2ToUt3AEven F` maps every matrix in `UT 2 F` into `ut3GradingA F 0`. -/
theorem ut2ToUt3AEven_mem_zero {F : Type*} [CommRing F] (M : UT 2 F) :
    ut2ToUt3AEven F M ∈ ut3GradingA F 0 :=
  mem_ut3GradingA_zero_iff.mpr ⟨0, (M : Matrix (Fin 2) (Fin 2) F) 0 0,
    (M : Matrix (Fin 2) (Fin 2) F) 1 1, (M : Matrix (Fin 2) (Fin 2) F) 0 1, by
      simp [ut2ToUt3AEven_def]⟩

/-- `ut2ToUt3AEven F` is injective. -/
theorem ut2ToUt3AEven_injective (F : Type*) [CommRing F] :
    Function.Injective (ut2ToUt3AEven F) := fun M N hMN ↦ by
  have hM10 : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
  have hN10 : (N : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    (mem_UT_iff.mp N.2) (by decide : (0 : Fin 2) < 1)
  have h00 : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = (N : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    simpa [ut2ToUt3AEven_def, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ (X : Matrix (Fin 3) (Fin 3) F) 1 1) hMN
  have h11 : (M : Matrix (Fin 2) (Fin 2) F) 1 1 = (N : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    simpa [ut2ToUt3AEven_def, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ (X : Matrix (Fin 3) (Fin 3) F) 2 2) hMN
  have h01 : (M : Matrix (Fin 2) (Fin 2) F) 0 1 = (N : Matrix (Fin 2) (Fin 2) F) 0 1 := by
    simpa [ut2ToUt3AEven_def, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ (X : Matrix (Fin 3) (Fin 3) F) 1 2) hMN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, hM10, hN10]

/-- Action of `ut2ToUt3AEven F` on `elemMat F 0 1`. -/
@[simp, grind =]
theorem ut2ToUt3AEven_elemMat_01 (F : Type*) [CommRing F] :
    ut2ToUt3AEven F (elemMat F 0 1 (by decide)) = elemMat F 1 2 (by decide) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ut2ToUt3AEven_def, Matrix.single]

/-- Block-diagonal non-unital `F`-algebra homomorphism `F × UT 2 F →ₙₐ[F] UT 3 F` identifying
`F × UT 2 F` with `ut3GradingA F 0`. -/
def splitUt3AEven (F : Type*) [CommRing F] : F × UT 2 F →ₙₐ[F] UT 3 F where
  toFun p := p.1 • elemMat F 0 0 le_rfl + ut2ToUt3AEven F p.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← smul_smul, map_smul,
      MonoidHom.id_apply, smul_add]
  map_mul' p q := by
    have h0_right : ∀ (a : F) (M : UT 2 F),
        (a • elemMat F (0 : Fin 3) 0 le_rfl) * ut2ToUt3AEven F M = 0 := fun a M ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ut2ToUt3AEven_def, Matrix.mul_apply, Matrix.single]
    have h0_left : ∀ (M : UT 2 F) (a : F),
        ut2ToUt3AEven F M * (a • elemMat F (0 : Fin 3) 0 le_rfl) = 0 := fun M a ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ut2ToUt3AEven_def, Matrix.mul_apply, Matrix.single]
    have h00 : (p.1 • elemMat F (0 : Fin 3) 0 le_rfl) * (q.1 • elemMat F 0 0 le_rfl) =
        (p.1 * q.1) • elemMat F 0 0 le_rfl := by
      rw [smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]; simp [smul_smul]
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, h0_right, h0_left, h00,
      add_zero, zero_add]

/-- Action of `splitUt3AEven F` on `(a, M)`. -/
@[simp, grind =]
theorem splitUt3AEven_apply {F : Type*} [CommRing F] (a : F) (M : UT 2 F) :
    splitUt3AEven F (a, M) = a • elemMat F 0 0 le_rfl + ut2ToUt3AEven F M := rfl

/-- Decomposition of $a e_{00} + b e_{11} + c e_{22} + d e_{12}$ via `splitUt3AEven F`. -/
theorem eq_splitUt3AEven {F : Type*} [CommRing F] (a b c d : F) :
    a • elemMat F (0 : Fin 3) 0 le_rfl + b • elemMat F 1 1 le_rfl +
        c • elemMat F 2 2 le_rfl + d • elemMat F 1 2 (by decide) =
      splitUt3AEven F (a, ut2TestMat F b (c - b) d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ut2ToUt3AEven_def, ut2TestMat_def, Matrix.single]

/-- Exact Frobenius formula on `ut3GradingA F 0` over a finite field `F` of cardinality $q = |F|$:
for $A = a e_{00} + b e_{11} + c e_{22} + d e_{12}$,
$A^q - A = d ((c - b)^{q - 1} - 1) e_{12}$. -/
theorem ut3GradingA_pow_card_sub_self {F : Type*} [Field F] [Fintype F] (a b c d : F) :
    (a • elemMat F (0 : Fin 3) 0 le_rfl + b • elemMat F 1 1 le_rfl +
        c • elemMat F 2 2 le_rfl + d • elemMat F 1 2 (by decide)) ^ Fintype.card F -
      (a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl +
        c • elemMat F 2 2 le_rfl + d • elemMat F 1 2 (by decide)) =
    (d * ((c - b) ^ (Fintype.card F - 1) - 1)) • elemMat F 1 2 (by decide) := by
  rw [← frobDiff_eq_pow_sub F, eq_splitUt3AEven a b c d, ← map_frobDiff F (splitUt3AEven F)]
  have hprod : frobDiff F (a, ut2TestMat F b (c - b) d) =
      ((0 : F), (d * ((c - b) ^ (Fintype.card F - 1) - 1)) • elemMat F 0 1 (by decide)) := by
    rw [frobDiff_eq_pow_sub F, Prod.pow_def, Prod.mk_sub_mk, FiniteField.pow_card, sub_self,
      ut2TestMat_pow_card_sub_self]
  rw [hprod]
  simp [map_smul]

/-- Seven-element generating set $\{z_0 z_1\} \cup \{w_1 z_0, w_1 w_2 \mid w_i \in \Omega_i\}$
for the superidentities of `(UT 3 F, ut3GradingA F)` over a finite field `F`. -/
noncomputable def ut3AGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} ∪ idealMGen F

/-- Definitional formula for `ut3AGen`. -/
theorem ut3AGen_def (F : Type*) [Field F] [Fintype F] :
    ut3AGen F =
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} ∪ idealMGen F := rfl

/-- Explicit three-way union presentation of `ut3AGen F`:
$\{z_0 z_1\} \cup \{w_1 z_0 \mid w_1 \in \Omega_1\} \cup \{w_1 w_2 \mid w_i \in \Omega_i\}$. -/
theorem ut3AGen_eq_union (F : Type*) [Field F] [Fintype F] :
    ut3AGen F =
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, f = w₁ * NonUnitalFreeAlgebra.of (.z 0)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂} :=
  (Set.union_assoc _ _ _).symm

/-- The $T_2$-ideal $J = \langle z_0 z_1, w_1 z_0, w_1 w_2 \mid w_i \in \Omega_i \rangle_{T_2}$
in `NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealJ (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  t2IdealSpan F (ut3AGen F)

/-- Definitional formula for `idealJ`. -/
theorem idealJ_def (F : Type*) [Field F] [Fintype F] :
    idealJ F = t2IdealSpan F (ut3AGen F) := rfl

/-- `idealJ F` is a $T_2$-ideal. -/
theorem isT2Ideal_idealJ (F : Type*) [Field F] [Fintype F] :
    IsT2Ideal F (idealJ F) :=
  isT2Ideal_t2IdealSpan F (ut3AGen F)

/-- The auxiliary $T_2$-ideal `idealM F` is contained in `idealJ F`. -/
theorem idealM_le_idealJ (F : Type*) [Field F] [Fintype F] :
    idealM F ≤ idealJ F :=
  t2IdealSpan_mono Set.subset_union_right

private theorem zz_span_le_idealJ (F : Type*) [Field F] [Fintype F] :
    t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} ≤ idealJ F :=
  t2IdealSpan_mono Set.subset_union_left

private theorem eval_omegaSetSuper_ut3A {F : Type*} [Field F] [Fintype F] (i : Fin 2)
    {w : NonUnitalFreeAlgebra F SuperVar} (hw : w ∈ omegaSetSuper F i)
    {v : SuperVar → UT 3 F} (hv : IsSuperValuation (ut3GradingA F) v) :
    ∃ α : F, NonUnitalFreeAlgebra.eval v w = α • elemMat F 1 2 (by decide) := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  rw [omegaSet_def] at hw₀
  rcases hw₀ with rfl | rfl
  · obtain ⟨a₁, b₁, c₁, d₁, h₁⟩ := mem_ut3GradingA_zero_iff.mp (hv.1 (2 * i.1))
    obtain ⟨a₂, b₂, c₂, d₂, h₂⟩ := mem_ut3GradingA_zero_iff.mp (hv.1 (2 * i.1 + 1))
    rw [map_lieBracket, embedY_of, embedY_of, map_lieBracket,
      NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, h₁, h₂,
      eq_splitUt3AEven a₁ b₁ c₁ d₁, eq_splitUt3AEven a₂ b₂ c₂ d₂, ← map_lieBracket]
    have hcomm : lieBracket (a₁, ut2TestMat F b₁ (c₁ - b₁) d₁)
        (a₂, ut2TestMat F b₂ (c₂ - b₂) d₂) =
        ((0 : F), (d₁ * (c₂ - b₂) - d₂ * (c₁ - b₁)) • elemMat F 0 1 (by decide)) := by
      refine Prod.ext ?_ ?_
      · change a₁ * a₂ - a₂ * a₁ = 0; ring
      · exact lieBracket_ut2TestMat b₁ (c₁ - b₁) d₁ b₂ (c₂ - b₂) d₂
    rw [hcomm]
    exact ⟨d₁ * (c₂ - b₂) - d₂ * (c₁ - b₁), by simp [map_smul]⟩
  · obtain ⟨a, b, c, d, h⟩ := mem_ut3GradingA_zero_iff.mp (hv.1 (2 * i.1 + 1))
    rw [map_frobDiff, embedY_of, map_frobDiff, NonUnitalFreeAlgebra.eval_of,
      frobDiff_eq_pow_sub F, h, ut3GradingA_pow_card_sub_self]
    exact ⟨_, rfl⟩

/-- Every generator in `ut3AGen F` is a polynomial superidentity of `(UT 3 F, ut3GradingA F)`. -/
theorem ut3AGen_subset_superId (F : Type*) [Field F] [Fintype F] :
    ut3AGen F ⊆ superId F (ut3GradingA F) := by
  rintro f (rfl | ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, rfl⟩) v hv
  · obtain ⟨u₀, v₀, h₀⟩ := mem_ut3GradingA_one_iff.mp (hv.2 0)
    obtain ⟨u₁, v₁, h₁⟩ := mem_ut3GradingA_one_iff.mp (hv.2 1)
    rw [map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, h₀, h₁]
    simp [add_mul, mul_add]
  · obtain ⟨α, hα⟩ := eval_omegaSetSuper_ut3A 0 hw₁ hv
    obtain ⟨u₀, v₀, hz⟩ := mem_ut3GradingA_one_iff.mp (hv.2 0)
    rw [map_mul, hα, NonUnitalFreeAlgebra.eval_of, hz]
    simp [mul_add]
  · obtain ⟨α₁, h₁⟩ := eval_omegaSetSuper_ut3A 0 hw₁ hv
    obtain ⟨α₂, h₂⟩ := eval_omegaSetSuper_ut3A 1 hw₂ hv
    rw [map_mul, h₁, h₂, smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]
    simp

/-- The $T_2$-ideal `idealJ F` is contained in `superId F (ut3GradingA F)`. -/
theorem idealJ_le_superId (F : Type*) [Field F] [Fintype F] :
    idealJ F ≤ superId F (ut3GradingA F) :=
  (t2IdealSpan_le_iff (isT2Ideal_superId (isSuperGrading_ut3GradingA F))).mpr
    (ut3AGen_subset_superId F)

end GeneratorsAndValidity

/-! ### 3. $Z$-degree analysis of commutator products modulo `idealJ` -/

section CommutatorProductZDegree

private theorem sum_zWeight_eq_countP_isZ :
    ∀ l : List SuperVar,
      (l.map fun v ↦ match v with | .y _ => 0 | .z _ => 1).sum = l.countP SuperVar.isZ
  | [] => rfl
  | .y _ :: tl => by simp [sum_zWeight_eq_countP_isZ tl]
  | .z _ :: tl => by
      simp only [List.map_cons, List.sum_cons, List.countP_cons, SuperVar.isZ_z, ↓reduceIte,
        sum_zWeight_eq_countP_isZ tl]
      omega

private theorem exists_map_y_of_countP_isZ_eq_zero :
    ∀ {l : List SuperVar}, l.countP SuperVar.isZ = 0 →
      (∀ v ∈ l, ∃ i : ℕ, v = .y i) ∧ ∃ ks : List ℕ, l = ks.map SuperVar.y
  | [], _ => ⟨by simp, [], rfl⟩
  | .y i :: tl, h => by
      rw [List.countP_cons_of_neg (by simp)] at h
      obtain ⟨hall, ks, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero h
      exact ⟨fun v hv ↦ (List.mem_cons.mp hv).elim (fun e ↦ ⟨i, e⟩) (hall v), i :: ks, rfl⟩
  | .z _ :: _, h => by simp at h

private theorem zDeg_mul_ge_of_zDeg_ge {R : Type*} [CommRing R]
    {f g : NonUnitalFreeAlgebra R SuperVar} {a b : ℕ}
    (hf : ∀ u : FreeSemigroup SuperVar, f.coeff u ≠ 0 → a ≤ zDegSemigroup u)
    (hg : ∀ v : FreeSemigroup SuperVar, g.coeff v ≠ 0 → b ≤ zDegSemigroup v) :
    ∀ w : FreeSemigroup SuperVar, (f * g).coeff w ≠ 0 → a + b ≤ zDegSemigroup w := by
  classical
  have hsingle_sum : ∀ p : NonUnitalFreeAlgebra R SuperVar,
      p = ∑ u ∈ p.coeff.support, MonoidAlgebra.single u (p.coeff u) := fun p ↦ by
    ext w
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hw : w ∈ p.coeff.support
    · rw [Finset.sum_eq_single w (fun u _ huw ↦ by simp [MonoidAlgebra.coeff_single, huw])
        (fun h ↦ absurd hw h)]
      simp
    · rw [Finset.sum_eq_zero (fun u hu ↦ by
        have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
        simp [MonoidAlgebra.coeff_single, huw])]
      exact Finsupp.notMem_support_iff.mp hw
  intro w hw
  have hprod : f * g = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
      MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) := by
    conv_lhs => rw [hsingle_sum f, hsingle_sum g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ MonoidAlgebra.single_mul_single u v _ _
  rw [hprod, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hu_ne
  obtain ⟨v, hv, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hv_ne
  by_cases huv : u * v = w
  · subst huv
    rw [zDegSemigroup_mul]
    exact Nat.add_le_add (hf u (Finsupp.mem_support_iff.mp hu))
      (hg v (Finsupp.mem_support_iff.mp hv))
  · simp [huv] at hv_ne

/-- If the product of two variable commutators `varCommutator F l₁` and `varCommutator F l₂`
(`2 ≤ l₁.length`, `2 ≤ l₂.length`) does not belong to `idealJ F`, then `l₁` has $Z$-degree `1` and
`l₂` contains only even variables in $Y$. -/
theorem zDeg_of_varCommutator_mul_notMem_idealJ {F : Type*} [Field F] [Fintype F]
    {l₁ l₂ : List SuperVar} (hl₁ : 2 ≤ l₁.length) (hl₂ : 2 ≤ l₂.length)
    (hnot : varCommutator F l₁ * varCommutator F l₂ ∉ idealJ F) :
    l₁.countP SuperVar.isZ = 1 ∧
      (l₁.map fun v ↦ match v with | .y _ => 0 | .z _ => 1).sum = 1 ∧
      (∀ w : FreeSemigroup SuperVar,
        (varCommutator F l₁).coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      (∀ v ∈ l₂, ∃ i : ℕ, v = .y i) := by
  let d₁ := l₁.countP SuperVar.isZ
  let d₂ := l₂.countP SuperVar.isZ
  have hsum_lt2 : d₁ + d₂ < 2 := by
    by_contra hge
    have hge2 : 2 ≤ d₁ + d₂ := Nat.le_of_not_lt hge
    refine hnot (zz_span_le_idealJ F (mem_t2IdealSpan_zz_of_zDeg_ge_two fun w hw ↦ ?_))
    exact le_trans hge2 (zDeg_mul_ge_of_zDeg_ge
      (fun u hu ↦ (zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hu).symm.le)
      (fun v hv ↦ (zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hv).symm.le) w hw)
  have hd₁_ne_zero : d₁ ≠ 0 := fun hd₁0 ↦ by
    obtain ⟨_, ks₁, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero hd₁0
    have hks₁ : IsVarCommutator F (varCommutator F ks₁) := ⟨ks₁, by simpa using hl₁, rfl⟩
    have hp₁ : varCommutator F (ks₁.map SuperVar.y) = embedY F (varCommutator F ks₁) := by
      rw [embedY_def, rename_varCommutator]
    rcases (by omega : d₂ = 0 ∨ d₂ = 1) with hd₂0 | hd₂1
    · obtain ⟨_, ks₂, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero hd₂0
      have hks₂ : IsVarCommutator F (varCommutator F ks₂) := ⟨ks₂, by simpa using hl₂, rfl⟩
      have hp₂ : varCommutator F (ks₂.map SuperVar.y) = embedY F (varCommutator F ks₂) := by
        rw [embedY_def, rename_varCommutator]
      rw [hp₁, hp₂] at hnot
      exact hnot (idealM_le_idealJ F (hks₁.embedY_mul_embedY_mem_idealM hks₂))
    · have hp₂_odd : varCommutator F l₂ ∈ freeSuperGrading F 1 := by
        rw [mem_freeSuperGrading_iff]
        intro w hw
        rw [zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw,
          show l₂.countP SuperVar.isZ = 1 from hd₂1, Nat.cast_one]
      rw [hp₁] at hnot
      exact hnot (idealM_le_idealJ F (hks₁.embedY_mul_mem_idealM hp₂_odd))
  have hd₁_eq : d₁ = 1 := by omega
  have hd₂_eq : d₂ = 0 := by omega
  exact ⟨hd₁_eq, (sum_zWeight_eq_countP_isZ l₁).trans hd₁_eq,
    fun w hw ↦ (zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw).trans hd₁_eq,
    (exists_map_y_of_countP_isZ_eq_zero hd₂_eq).1⟩

/-- Wrapper of `zDeg_of_varCommutator_mul_notMem_idealJ` for `IsVarCommutator` polynomials: if
`p₁ * p₂ ∉ idealJ F`, then `p₁` has $Z$-degree `1` and `p₂` is the `embedY F`-image of a
variable commutator in $Y$. -/
theorem zDeg_of_isVarCommutator_mul_notMem_idealJ {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : NonUnitalFreeAlgebra F SuperVar}
    (hp₁ : IsVarCommutator F p₁) (hp₂ : IsVarCommutator F p₂)
    (hnot : p₁ * p₂ ∉ idealJ F) :
    (∃ l₁ : List SuperVar, 2 ≤ l₁.length ∧ p₁ = varCommutator F l₁ ∧
        l₁.countP SuperVar.isZ = 1) ∧
      (∀ w : FreeSemigroup SuperVar, p₁.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      (∃ q₂ : NonUnitalFreeAlgebra F ℕ, IsVarCommutator F q₂ ∧ p₂ = embedY F q₂) := by
  obtain ⟨l₁, hl₁, rfl⟩ := hp₁
  obtain ⟨l₂, hl₂, rfl⟩ := hp₂
  obtain ⟨hc₁, _, hw₁, hall₂⟩ := zDeg_of_varCommutator_mul_notMem_idealJ hl₁ hl₂ hnot
  have hd₂ : l₂.countP SuperVar.isZ = 0 := by
    rw [List.countP_eq_zero]
    intro v hv
    obtain ⟨i, rfl⟩ := hall₂ v hv
    simp
  obtain ⟨_, ks₂, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero hd₂
  refine ⟨⟨l₁, hl₁, rfl, hc₁⟩, hw₁, ⟨varCommutator F ks₂, ⟨ks₂, by simpa using hl₂, rfl⟩, ?_⟩⟩
  rw [embedY_def, rename_varCommutator]

/-- Every product `p₁ * p₂ * p₃` of three variable commutators in $Y \cup Z$ belongs to `idealJ F`.
-/
theorem varCommutator_mul_mul_mem_idealJ {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ p₃ : NonUnitalFreeAlgebra F SuperVar}
    (hp₁ : IsVarCommutator F p₁) (hp₂ : IsVarCommutator F p₂)
    (hp₃ : IsVarCommutator F p₃) :
    p₁ * p₂ * p₃ ∈ idealJ F := by
  by_cases h12 : p₁ * p₂ ∈ idealJ F
  · exact (isT2Ideal_idealJ F).2.1 _ h12 p₃
  · obtain ⟨_, _, q₂, _, hp₂_eq⟩ := zDeg_of_isVarCommutator_mul_notMem_idealJ hp₁ hp₂ h12
    by_cases h23 : p₂ * p₃ ∈ idealJ F
    · rw [mul_assoc]
      exact (isT2Ideal_idealJ F).1 p₁ _ h23
    · obtain ⟨⟨l₂, _, hp₂_var, hc₂⟩, _, _⟩ :=
        zDeg_of_isVarCommutator_mul_notMem_idealJ hp₂ hp₃ h23
      by_cases hp₂_zero : p₂ = 0
      · simp [hp₂_zero]
      · obtain ⟨w, hw⟩ : ∃ w, p₂.coeff w ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hp₂_zero (by ext u; exact hall u)
        have hd0 : zDegSemigroup w = 0 := by
          have hmem : p₂ ∈ Set.range (embedY F) := ⟨q₂, hp₂_eq.symm⟩
          rw [range_embedY] at hmem
          exact hmem w hw
        have hd1 : zDegSemigroup w = 1 := by
          rw [hp₂_var] at hw
          exact (zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw).trans hc₂
        omega

end CommutatorProductZDegree

/-! ### 4. Candidate basis `ut3ABasisSet` and quotient spanning modulo `idealJ` -/

section SpanningModuloJ

/-- Candidate linear basis set for
$F\langle Y \cup Z\rangle / \mathrm{Id}(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ over a finite field
`F` of cardinality $q = |F|$, consisting of polynomials
$y_0^{r_0} \cdots y_{m-1}^{r_{m-1}} [z_j, y_{j_1}^{(s_1)}, \ldots, y_{j_n}^{(s_n)}]^{\theta_1}
p^{\theta_2}$ with $j_1 < \cdots < j_n$, $0 \le r_i, s_k < q$, `IsOrderedQCommutator F p`,
$\theta_1, \theta_2 \in \{0, 1\}$, and $\sum_i r_i + (\theta_1 + \theta_2) \ge 1$. -/
def ut3ABasisSet (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ₁ θ₂ : ℕ),
    js.length = ss.length ∧ js.SortedLT ∧
    (∀ e ∈ r, e < Fintype.card F) ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
    IsOrderedQCommutator F p ∧ (θ₁ = 0 ∨ θ₁ = 1) ∧ (θ₂ = 0 ∨ θ₂ = 1) ∧
    1 ≤ r.sum + (θ₁ + θ₂) ∧
    f = fromFreeAlgebra
      (yPrefixPoly F SuperVar.y r *
        (optFactor (zYIterComm F j (js.zip ss)) θ₁ * optFactor (embedY F p) θ₂))}

/-- Definitional formula for `ut3ABasisSet`. -/
theorem ut3ABasisSet_def (F : Type*) [Field F] [Fintype F] :
    ut3ABasisSet F =
      {f | ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ₁ θ₂ : ℕ),
        js.length = ss.length ∧ js.SortedLT ∧
        (∀ e ∈ r, e < Fintype.card F) ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
        IsOrderedQCommutator F p ∧ (θ₁ = 0 ∨ θ₁ = 1) ∧ (θ₂ = 0 ∨ θ₂ = 1) ∧
        1 ≤ r.sum + (θ₁ + θ₂) ∧
        f = fromFreeAlgebra
          (yPrefixPoly F SuperVar.y r *
            (optFactor (zYIterComm F j (js.zip ss)) θ₁ * optFactor (embedY F p) θ₂))} := rfl

@[simp, grind =]
theorem mem_ut3ABasisSet_iff {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar} :
    f ∈ ut3ABasisSet F ↔
      ∃ (r : List ℕ) (j : ℕ) (js ss : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ₁ θ₂ : ℕ),
        js.length = ss.length ∧ js.SortedLT ∧
        (∀ e ∈ r, e < Fintype.card F) ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
        IsOrderedQCommutator F p ∧ (θ₁ = 0 ∨ θ₁ = 1) ∧ (θ₂ = 0 ∨ θ₂ = 1) ∧
        1 ≤ r.sum + (θ₁ + θ₂) ∧
        f = fromFreeAlgebra
          (yPrefixPoly F SuperVar.y r *
            (optFactor (zYIterComm F j (js.zip ss)) θ₁ * optFactor (embedY F p) θ₂)) := Iff.rfl

/-- Unital `F`-algebra embedding `FreeAlgebra F ℕ →ₐ[F] FreeAlgebra F SuperVar` sending $i \mapsto
y_i$. -/
noncomputable def liftYFree (F : Type*) [CommRing F] :
    FreeAlgebra F ℕ →ₐ[F] FreeAlgebra F SuperVar :=
  FreeAlgebra.lift F (FreeAlgebra.ι F ∘ SuperVar.y)

/-- Compatibility of `liftYFree F` with `toFreeAlgebra` and `embedY F`. -/
theorem liftYFree_toFreeAlgebra {F : Type*} [CommRing F]
    (f : NonUnitalFreeAlgebra F ℕ) :
    liftYFree F (toFreeAlgebra f) = toFreeAlgebra (embedY F f) := by
  have hcomp : (liftYFree F).toNonUnitalAlgHom.comp toFreeAlgebra =
      toFreeAlgebra.comp (embedY F) :=
    NonUnitalFreeAlgebra.hom_ext fun i ↦ by
      change liftYFree F (toFreeAlgebra (NonUnitalFreeAlgebra.of i)) =
        toFreeAlgebra (embedY F (NonUnitalFreeAlgebra.of i))
      rw [toFreeAlgebra_of, embedY_of, toFreeAlgebra_of, liftYFree, FreeAlgebra.lift_ι_apply]
      rfl
  exact DFunLike.congr_fun hcomp f

/-- Compatibility of `embedY F` and `fromFreeAlgebra` on zero-constant-term polynomials. -/
theorem embedY_fromFreeAlgebra {F : Type*} [CommRing F] {g : FreeAlgebra F ℕ}
    (hg : FreeAlgebra.wordCoeff g 1 = 0) :
    embedY F (fromFreeAlgebra g) = fromFreeAlgebra (liftYFree F g) := by
  have h1 : toFreeAlgebra (embedY F (fromFreeAlgebra g)) = liftYFree F g := by
    rw [← liftYFree_toFreeAlgebra, toFreeAlgebra_fromFreeAlgebra hg]
  exact (fromFreeAlgebra_toFreeAlgebra _).symm.trans (congrArg fromFreeAlgebra h1)

/-- Action of `liftYFree F` on `yPrefixPoly F id r`. -/
theorem liftYFree_yPrefixPoly {F : Type*} [CommRing F] (r : List ℕ) :
    liftYFree F (yPrefixPoly F id r) = yPrefixPoly F SuperVar.y r := by
  rw [yPrefixPoly_def, yPrefixPoly_def, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨e, i⟩ _ ↦ ?_
  simp [liftYFree]

/-- Action of `liftYFree F` on `optFactor p θ`. -/
theorem liftYFree_optFactor {F : Type*} [CommRing F] (p : NonUnitalFreeAlgebra F ℕ)
    (θ : ℕ) :
    liftYFree F (optFactor p θ) = optFactor (embedY F p) θ := by
  rw [optFactor_def, optFactor_def, map_pow, liftYFree_toFreeAlgebra]

/-- When `r.sum = 0`, `yPrefixPoly R inj r = 1`. -/
theorem yPrefixPoly_eq_one_of_sum_zero {R X : Type*} [CommRing R] (inj : ℕ → X)
    {r : List ℕ} (hr : r.sum = 0) :
    yPrefixPoly R inj r = 1 := by
  have haux : ∀ (l : List ℕ) (k : ℕ), l.sum = 0 →
      (((l.zipIdx k).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι R (inj i) ^ e).prod) = 1 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e tl ih =>
      intro k hsum
      simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum
      rcases hsum with ⟨rfl, htl⟩
      simp [ih (k + 1) htl]
  exact haux r 0 hr

/-- `embedY F` maps `ut2OrdinaryBasisSet F` into `ut3ABasisSet F`. -/
theorem embedY_ut2OrdinaryBasisSet_subset {F : Type*} [Field F] [Fintype F] :
    embedY F '' ut2OrdinaryBasisSet F ⊆ ut3ABasisSet F := by
  rintro _ ⟨b, ⟨r, p, θ₂, hr_lt, hp, hθ₂, hpos, rfl⟩, rfl⟩
  have hw0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r * optFactor p θ₂) 1 = 0 :=
    wordCoeff_one_eq_zero_of_sum_pos id r p θ₂ hpos
  refine ⟨r, 0, [], [], p, 0, θ₂, rfl, List.sortedLT_nil, hr_lt, by simp, hp,
    Or.inl rfl, hθ₂, by simpa using hpos, ?_⟩
  rw [embedY_fromFreeAlgebra hw0, map_mul, liftYFree_yPrefixPoly, liftYFree_optFactor,
    optFactor_zero, one_mul]

private theorem embedY_tIdealSpanNU_subset_idealJ {F : Type*} [Field F] [Fintype F] :
    embedY F '' (tIdealSpanNU F (ut2OrdinaryGen F) : Set _) ⊆ idealJ F := by
  have hJ := isT2Ideal_idealJ F
  have hT : IsOrdinaryTIdeal F ((idealJ F).comap (nonUnitalAlgHomToLinearMap (embedY F))) := by
    refine ⟨fun g f hf ↦ ?_, fun f hf g ↦ ?_, fun φ f hf ↦ ?_⟩
    · change embedY F (g * f) ∈ idealJ F
      rw [map_mul]; exact hJ.1 _ _ hf
    · change embedY F (f * g) ∈ idealJ F
      rw [map_mul]; exact hJ.2.1 _ hf _
    · change embedY F (φ f) ∈ idealJ F
      let σ' : SuperVar → NonUnitalFreeAlgebra F SuperVar
        | .y i => embedY F (φ (NonUnitalFreeAlgebra.of i))
        | .z j => NonUnitalFreeAlgebra.of (.z j)
      have hσ' : IsSuperValuation (freeSuperGrading F) σ' :=
        ⟨fun i ↦ embedY_mem_freeSuperGrading_zero F _, of_z_mem_freeSuperGrading_one F⟩
      have hcomp : (NonUnitalFreeAlgebra.eval σ').comp (embedY F) = (embedY F).comp φ := by
        ext i; simp [embedY_def, σ']
      have heq := DFunLike.congr_fun hcomp f
      simp only [NonUnitalAlgHom.comp_apply] at heq
      rw [← heq]; exact hJ.2.2 _ (isSuperEndo_eval hσ') (embedY F f) hf
  have hgen : ut2OrdinaryGen F ⊆ (idealJ F).comap (nonUnitalAlgHomToLinearMap (embedY F)) := by
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    change embedY F (w₁ * w₂) ∈ idealJ F
    rw [map_mul]
    exact idealM_le_idealJ F (subset_t2IdealSpan _
      (Or.inr ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩))
  have hle := (tIdealSpanNU_le_iff hT).mpr hgen
  rintro _ ⟨f, hf, rfl⟩
  exact hle hf

private theorem embedY_mem_span_ut3ABasisSet_sup_idealJ {F : Type*} [Field F] [Fintype F]
    (h : NonUnitalFreeAlgebra F ℕ) :
    embedY F h ∈ Submodule.span F (ut3ABasisSet F) ⊔ idealJ F := by
  have htop : h ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔
      tIdealSpanNU F (ut2OrdinaryGen F) := by
    rw [span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top]; trivial
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  clear htop
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (embedY_tIdealSpanNU_subset_idealJ ⟨t, ht, rfl⟩))
  induction hb using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx => exact Submodule.subset_span (embedY_ut2OrdinaryBasisSet_subset ⟨x, hx, rfl⟩)

private noncomputable def z1BasisSpan (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F
    {g | ∃ (j : ℕ) (js ss : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ₂ : ℕ),
      js.length = ss.length ∧ js.SortedLT ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
      IsOrderedQCommutator F p ∧ (θ₂ = 0 ∨ θ₂ = 1) ∧
      g = fromFreeAlgebra
        (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) θ₂)}

private theorem z1BasisSpan_le_span_ut3ABasisSet {F : Type*} [Field F] [Fintype F] :
    z1BasisSpan F ≤ Submodule.span F (ut3ABasisSet F) :=
  Submodule.span_mono fun _ ⟨j, js, ss, p, θ₂, hlen, hsort, hlt, hp, hθ₂, hg⟩ ↦
    ⟨[], j, js, ss, p, 1, θ₂, hlen, hsort, by simp, hlt, hp, Or.inr rfl, hθ₂, by omega,
      by simpa [yPrefixPoly_nil] using hg⟩

private theorem z1BasisSpan_le_freeSuperGrading_one {F : Type*} [Field F] [Fintype F] :
    z1BasisSpan F ≤ freeSuperGrading F 1 := by
  have hFG := isSuperGrading_freeSuperGrading F
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, js, ss, p, θ₂, _, _, _, _, rfl | rfl, rfl⟩
  · simpa using zYIterComm_mem_freeSuperGrading_one F j (js.zip ss)
  · have hw0 : FreeAlgebra.wordCoeff
        (toFreeAlgebra (zYIterComm F j (js.zip ss)) * toFreeAlgebra (embedY F p)) 1 = 0 := by
      rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul]
    have hmul : fromFreeAlgebra
        (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) 1) =
        zYIterComm F j (js.zip ss) * embedY F p := by
      apply toFreeAlgebra_injective
      rw [optFactor_one, optFactor_one, toFreeAlgebra_fromFreeAlgebra hw0, map_mul]
    rw [hmul]
    simpa using hFG.mul_mem (zYIterComm_mem_freeSuperGrading_one F j (js.zip ss))
      (embedY_mem_freeSuperGrading_zero F p)

private theorem zYIterComm_mem_z1BasisSpan_sup_idealJ {F : Type*} [Field F] [Fintype F]
    (j : ℕ) {ys : List (ℕ × ℕ)} (hsort : (ys.map Prod.fst).SortedLT) :
    zYIterComm F j ys ∈ z1BasisSpan F ⊔ idealJ F := by
  let ys' := ys.filter fun p ↦ decide (1 ≤ p.2)
  have hsub : (ys'.map Prod.fst).Sublist (ys.map Prod.fst) := List.filter_sublist.map Prod.fst
  have hsort' : (ys'.map Prod.fst).SortedLT := (hsort.pairwise.sublist hsub).sortedLT
  have hpos' : ∀ s ∈ ys'.map Prod.snd, 1 ≤ s := by
    intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  rw [← zYIterComm_filter_pos F j ys]
  obtain ⟨ss, hss_len, hss_bnd, hmem⟩ := zYIterComm_mod_idealM_nat (F := F) j hsort' hpos'
  have hlen_fst : (ys'.map Prod.fst).length = ss.length := by simp [hss_len]
  have hmain : zYIterComm F j ((ys'.map Prod.fst).zip ss) ∈ z1BasisSpan F :=
    Submodule.subset_span ⟨j, ys'.map Prod.fst, ss, frobDiff F (NonUnitalFreeAlgebra.of 0), 0,
      hlen_fst, hsort', fun s hs ↦ (hss_bnd s hs).2, isOrderedQCommutator_frobDiff_of F 0,
      Or.inl rfl, by simp⟩
  have htail_le :
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
            ts.length = ys'.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
            IsOrderedQCommutator F p ∧
            q = zYIterComm F j ((ys'.map Prod.fst).zip ts) * embedY F p} ≤
      z1BasisSpan F := by
    refine Submodule.span_mono ?_
    rintro _ ⟨ts, p, hts_len, hts_lt, hp, rfl⟩
    have hw0 : FreeAlgebra.wordCoeff
        (toFreeAlgebra (zYIterComm F j ((ys'.map Prod.fst).zip ts)) *
          toFreeAlgebra (embedY F p)) 1 = 0 := by
      rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul]
    have hmul : zYIterComm F j ((ys'.map Prod.fst).zip ts) * embedY F p =
        fromFreeAlgebra (optFactor (zYIterComm F j ((ys'.map Prod.fst).zip ts)) 1 *
          optFactor (embedY F p) 1) := by
      apply toFreeAlgebra_injective
      rw [optFactor_one, optFactor_one, toFreeAlgebra_fromFreeAlgebra hw0, map_mul]
    exact ⟨j, ys'.map Prod.fst, ts, p, 1, by simp [hts_len], hsort', hts_lt, hp, Or.inr rfl, hmul⟩
  have herr : zYIterComm F j ys' - zYIterComm F j ((ys'.map Prod.fst).zip ss) ∈
      z1BasisSpan F ⊔ idealJ F :=
    (sup_le_sup htail_le (idealM_le_idealJ F)) hmem
  have hsum := add_mem herr (Submodule.mem_sup_left hmain)
  rwa [sub_add_cancel] at hsum

private theorem z1BasisSpan_mul_embedY_derived_mem {F : Type*} [Field F] [Fintype F]
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ z1BasisSpan F ⊔ idealJ F)
    {h : NonUnitalFreeAlgebra F ℕ} (hh : h ∈ derivedFreeLieSubmodule F) :
    z * embedY F h ∈ z1BasisSpan F ⊔ idealJ F := by
  have hJ := isT2Ideal_idealJ F
  obtain ⟨z₁, hz₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [add_mul]
  refine add_mem ?_ (Submodule.mem_sup_right (hJ.2.1 _ hj₁ _))
  obtain ⟨q₁, hq₁, l₁, hl₁, rfl⟩ :=
    Submodule.mem_sup.mp (derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega F hh)
  clear hh
  rw [map_add, mul_add]
  have hl₁_J : embedY F l₁ ∈ idealJ F :=
    idealM_le_idealJ F (t2IdealSpan_mono Set.subset_union_right
      (embedY_lieTIdealOmega_subset_t2IdealSpan F ⟨l₁, hl₁, rfl⟩))
  refine add_mem ?_ (Submodule.mem_sup_right (hJ.1 _ _ hl₁_J))
  clear hl₁ hl₁_J hj₁
  induction hz₁ using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem g hg =>
    obtain ⟨j, js, ss, p₀, θ₂, hlen, hsort, hlt, hp₀, rfl | rfl, rfl⟩ := hg
    · simp only [optFactor_one, optFactor_zero, mul_one, fromFreeAlgebra_toFreeAlgebra]
      induction hq₁ using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha
      | mem p hp =>
        have hw0 : FreeAlgebra.wordCoeff
            (toFreeAlgebra (zYIterComm F j (js.zip ss)) * toFreeAlgebra (embedY F p)) 1 = 0 := by
          rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul]
        have hmul : zYIterComm F j (js.zip ss) * embedY F p =
            fromFreeAlgebra (optFactor (zYIterComm F j (js.zip ss)) 1 *
              optFactor (embedY F p) 1) := by
          apply toFreeAlgebra_injective
          rw [optFactor_one, optFactor_one, toFreeAlgebra_fromFreeAlgebra hw0, map_mul]
        rw [hmul]
        exact Submodule.mem_sup_left (Submodule.subset_span
          ⟨j, js, ss, p, 1, hlen, hsort, hlt, hp.isOrderedQCommutator, Or.inr rfl, rfl⟩)
    · have hw0 : FreeAlgebra.wordCoeff
          (toFreeAlgebra (zYIterComm F j (js.zip ss)) * toFreeAlgebra (embedY F p₀)) 1 = 0 := by
        rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul]
      have hmul : fromFreeAlgebra
          (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p₀) 1) =
          zYIterComm F j (js.zip ss) * embedY F p₀ := by
        apply toFreeAlgebra_injective
        rw [optFactor_one, optFactor_one, toFreeAlgebra_fromFreeAlgebra hw0, map_mul]
      rw [hmul, mul_assoc]
      refine Submodule.mem_sup_right (hJ.1 _ _ ?_)
      induction hq₁ using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha
      | mem p hp =>
        exact idealM_le_idealJ F (hp₀.embedY_mul_embedY_mem_idealM hp.isOrderedQCommutator)

private theorem varCommutator_z_sorted_y_eq_zYIterComm {F : Type*} [CommRing F] (j : ℕ) :
    ∀ ks : List ℕ, ks.Pairwise (· ≤ ·) →
      ∃ ys : List (ℕ × ℕ), (ys.map Prod.fst).SortedLT ∧
        (∀ x ∈ ys.map Prod.fst, x ∈ ks) ∧
        varCommutator F (.z j :: ks.map SuperVar.y) = zYIterComm F j ys := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro _; exact ⟨[], List.sortedLT_nil, by simp, rfl⟩
  | append_singleton init k ih =>
    intro hpw
    have hinit_pw : init.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw).1
    have hle_k : ∀ x ∈ init, x ≤ k := fun x hx ↦
      (List.pairwise_append.mp hpw).2.2 x hx k List.mem_cons_self
    obtain ⟨ys₀, hys₀_sort, hys₀_mem, hys₀_eq⟩ := ih hinit_pw
    have hstep : varCommutator F (.z j :: (init ++ [k]).map SuperVar.y) =
        lieBracket (zYIterComm F j ys₀) (NonUnitalFreeAlgebra.of (.y k)) := by
      have hcons : (SuperVar.z j :: (init ++ [k]).map SuperVar.y) =
          (SuperVar.z j :: init.map SuperVar.y) ++ [SuperVar.y k] := by simp
      rw [hcons, varCommutator_append_singleton F (l := SuperVar.z j :: init.map SuperVar.y)
        (List.cons_ne_nil _ _) (SuperVar.y k), ← lieBracket_def, hys₀_eq]
    rcases ys₀.eq_nil_or_concat with rfl | ⟨ys_p, ⟨a, s⟩, rfl⟩
    · refine ⟨[(k, 1)], List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _), by simp, ?_⟩
      rw [hstep, zYIterComm_nil]
      rfl
    · rw [List.concat_eq_append] at hys₀_sort hys₀_mem hstep
      have ha_mem : a ∈ init := hys₀_mem a (by simp)
      have hak : a ≤ k := hle_k a ha_mem
      rcases eq_or_lt_of_le hak with rfl | hlt_ak
      · refine ⟨ys_p ++ [(a, s + 1)], by simpa using hys₀_sort,
          fun x hx ↦ List.mem_append_left _ (hys₀_mem x (by simpa using hx)), ?_⟩
        rw [hstep, zYIterComm_snoc, zYIterComm_snoc, iterCommutator_succ]
      · have hsort_new : (((ys_p ++ [(a, s)]) ++ [(k, 1)]).map Prod.fst).SortedLT := by
          rw [List.sortedLT_iff_pairwise] at hys₀_sort ⊢
          simp only [List.map_append, List.map_cons, List.map_nil] at hys₀_sort ⊢
          rw [List.pairwise_append]
          refine ⟨hys₀_sort, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton.mp hy]
          rcases List.mem_append.mp hx with hxp | hxa
          · exact lt_trans ((List.pairwise_append.mp hys₀_sort).2.2 x hxp a List.mem_cons_self)
              hlt_ak
          · exact List.mem_singleton.mp hxa ▸ hlt_ak
        refine ⟨(ys_p ++ [(a, s)]) ++ [(k, 1)], hsort_new, fun x hx ↦ ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hx
          rcases hx with h0 | rfl
          · exact List.mem_append_left _ (hys₀_mem x (by simpa using h0))
          · exact List.mem_append_right _ List.mem_cons_self
        · rw [hstep, ← iterCommutator_one (zYIterComm F j (ys_p ++ [(a, s)])),
            ← zYIterComm_snoc F j (ys_p ++ [(a, s)]) k 1]

private theorem sorted_list_zDeg_one_snoc :
    ∀ {l : List SuperVar}, l.Pairwise (· ≤ ·) → l.countP SuperVar.isZ = 1 →
      ∃ (ks : List ℕ) (j : ℕ), l = ks.map SuperVar.y ++ [.z j]
  | [], _, hc => by simp at hc
  | .y i :: tl, hpw, hc => by
      rw [List.countP_cons_of_neg (by simp)] at hc
      obtain ⟨ks, j, rfl⟩ := sorted_list_zDeg_one_snoc (List.pairwise_cons.mp hpw).2 hc
      exact ⟨i :: ks, j, by simp⟩
  | .z j :: tl, hpw, hc => by
      rw [List.countP_cons_of_pos (by simp)] at hc
      have htl0 : tl.countP SuperVar.isZ = 0 := by omega
      cases tl with
      | nil => exact ⟨[], j, rfl⟩
      | cons v _ =>
        have hzv : SuperVar.z j ≤ v := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
        cases v with
        | y k => exact absurd hzv (SuperVar.not_z_le_y j k)
        | z _ => simp at htl0

private theorem ordered_zDeg_one_mem_z1BasisSpan_sup_idealJ {F : Type*} [Field F] [Fintype F]
    {m : List SuperVar} (hm : IsOrderedVarList m) (hz : m.countP SuperVar.isZ = 1) :
    varCommutator F m ∈ z1BasisSpan F ⊔ idealJ F := by
  rcases m with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · cases hm
  · cases hm
  · obtain ⟨hx₂_lt, hpw⟩ := hm
    cases x₁ with
    | z j =>
      rw [List.countP_cons_of_pos (by simp)] at hz
      have hrest0 : (x₂ :: rest).countP SuperVar.isZ = 0 := by omega
      obtain ⟨_, ks, hks_eq⟩ := exists_map_y_of_countP_isZ_eq_zero hrest0
      rw [hks_eq] at hpw ⊢
      have hks_pw : ks.Pairwise (· ≤ ·) := List.pairwise_map.mp hpw |>
        List.Pairwise.imp (fun {a b} h ↦ SuperVar.y_le_y_iff.mp h)
      obtain ⟨ys, hys_sort, _, hys_eq⟩ :=
        varCommutator_z_sorted_y_eq_zYIterComm (F := F) j ks hks_pw
      rw [hys_eq]
      exact zYIterComm_mem_z1BasisSpan_sup_idealJ j hys_sort
    | y i₁ =>
      cases x₂ with
      | z j => exact absurd hx₂_lt (SuperVar.not_z_lt_y j i₁)
      | y i₂ =>
        rw [List.countP_cons_of_neg (by simp)] at hz
        obtain ⟨ks, j, hks_eq⟩ := sorted_list_zDeg_one_snoc hpw hz
        have hm_eq : SuperVar.y i₁ :: SuperVar.y i₂ :: rest =
            ((i₁ :: ks).map SuperVar.y) ++ [SuperVar.z j] := by
          simp only [List.map_cons, List.cons_append, List.cons.injEq, true_and]
          exact hks_eq
        have hks_ne : ks ≠ [] := by intro hnil; simp [hnil] at hks_eq
        have hvc : IsVarCommutator F (varCommutator F (i₁ :: ks)) :=
          ⟨i₁ :: ks, by cases ks with | nil => contradiction | cons _ _ => simp, rfl⟩
        have hmap_ne : (i₁ :: ks).map SuperVar.y ≠ [] := by simp
        have hbr : varCommutator F (SuperVar.y i₁ :: SuperVar.y i₂ :: rest) =
            lieBracket (embedY F (varCommutator F (i₁ :: ks)))
              (NonUnitalFreeAlgebra.of (.z j)) := by
          rw [hm_eq, varCommutator_append_singleton F hmap_ne (SuperVar.z j), ← lieBracket_def,
            embedY_def, rename_varCommutator]
        rw [hbr]
        have hmod : lieBracket (embedY F (varCommutator F (i₁ :: ks)))
              (NonUnitalFreeAlgebra.of (.z j)) +
            NonUnitalFreeAlgebra.of (.z j) * embedY F (varCommutator F (i₁ :: ks)) ∈ idealJ F :=
          idealM_le_idealJ F (hvc.lieBracket_embedY_add_mul_mem_idealM
            (of_z_mem_freeSuperGrading_one F j))
        have hz_j : NonUnitalFreeAlgebra.of (.z j) ∈ z1BasisSpan F ⊔ idealJ F :=
          Submodule.mem_sup_left (Submodule.subset_span ⟨j, [], [],
            frobDiff F (NonUnitalFreeAlgebra.of 0), 0, rfl, List.sortedLT_nil, by simp,
            isOrderedQCommutator_frobDiff_of F 0, Or.inl rfl, by simp⟩)
        have hprod_mem := z1BasisSpan_mul_embedY_derived_mem hz_j (Submodule.subset_span hvc)
        have hdiff := sub_mem (Submodule.mem_sup_right hmod) hprod_mem
        rwa [add_sub_cancel_right] at hdiff

private theorem neProd_ordered_mem_z1BasisSpan_sup_idealJ {F : Type*} [Field F] [Fintype F]
    {cs : List (NonUnitalFreeAlgebra F SuperVar)} (hcs_len : 2 ≤ cs.length)
    (hord : ∀ c ∈ cs, IsOrderedVarCommutator F c) :
    neProd cs ∈ z1BasisSpan F ⊔ idealJ F := by
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
  · simp at hcs_len
  · simp at hcs_len
  · cases rest with
    | nil =>
      simp only [neProd_cons_cons, neProd_singleton]
      by_cases hJ : c₁ * c₂ ∈ idealJ F
      · exact Submodule.mem_sup_right hJ
      · obtain ⟨m₁, hm₁, rfl⟩ := hord c₁ List.mem_cons_self
        obtain ⟨m₂, hm₂, rfl⟩ := hord c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hc₁, _, _, hall₂⟩ :=
          zDeg_of_varCommutator_mul_notMem_idealJ hm₁.two_le_length hm₂.two_le_length hJ
        have hd₂ : m₂.countP SuperVar.isZ = 0 := by
          rw [List.countP_eq_zero]
          intro v hv; obtain ⟨i, rfl⟩ := hall₂ v hv; simp
        obtain ⟨_, ks₂, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero hd₂
        have hc₂_eq : varCommutator F (ks₂.map SuperVar.y) = embedY F (varCommutator F ks₂) := by
          rw [embedY_def, rename_varCommutator]
        have hvc₂ : varCommutator F ks₂ ∈ derivedFreeLieSubmodule F :=
          Submodule.subset_span ⟨ks₂, by simpa using hm₂.two_le_length, rfl⟩
        rw [hc₂_eq]
        exact z1BasisSpan_mul_embedY_derived_mem
          (ordered_zDeg_one_mem_z1BasisSpan_sup_idealJ hm₁ hc₁) hvc₂
    | cons c₃ tl =>
      have h123 := varCommutator_mul_mul_mem_idealJ
        (hord c₁ List.mem_cons_self).isVarCommutator
        (hord c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).isVarCommutator
        (hord c₃
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).isVarCommutator
      cases tl with
      | nil =>
        simpa [neProd_cons_cons, mul_assoc] using Submodule.mem_sup_right h123
      | cons c₄ tl' =>
        have hsplit : c₁ :: c₂ :: c₃ :: c₄ :: tl' = [c₁, c₂, c₃] ++ (c₄ :: tl') := rfl
        rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp)]
        have hne3 : neProd [c₁, c₂, c₃] = c₁ * c₂ * c₃ := by simp [neProd_cons_cons, mul_assoc]
        rw [hne3]
        exact Submodule.mem_sup_right ((isT2Ideal_idealJ F).2.1 _ h123 _)

private theorem varCommutator_zDeg_one_mem_z1BasisSpan_sup_idealJ {F : Type*} [Field F] [Fintype F]
    {l : List SuperVar} (hl : 2 ≤ l.length) (hz : l.countP SuperVar.isZ = 1) :
    varCommutator F l ∈ z1BasisSpan F ⊔ idealJ F := by
  obtain ⟨v, hv_mem, hv_isZ⟩ := List.countP_pos_iff.mp (by omega : 0 < l.countP SuperVar.isZ)
  have hv_z : ∃ j : ℕ, v = .z j := by cases v with | y _ => simp at hv_isZ | z j => exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := hv_z
  obtain ⟨α, ys, h, g, _, hys_sort, _, _, hh, hg, _, hmod⟩ :=
    varCommutator_zDeg_one_mod_idealM (F := F) hl j hz hv_mem
  have ht1 : α • zYIterComm F j ys ∈ z1BasisSpan F ⊔ idealJ F :=
    Submodule.smul_mem _ α (zYIterComm_mem_z1BasisSpan_sup_idealJ j hys_sort)
  have hz_j : NonUnitalFreeAlgebra.of (.z j) ∈ z1BasisSpan F ⊔ idealJ F :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨j, [], [],
      frobDiff F (NonUnitalFreeAlgebra.of 0), 0, rfl, List.sortedLT_nil, by simp,
      isOrderedQCommutator_frobDiff_of F 0, Or.inl rfl, by simp⟩)
  have ht2 : NonUnitalFreeAlgebra.of (.z j) * embedY F h ∈ z1BasisSpan F ⊔ idealJ F :=
    z1BasisSpan_mul_embedY_derived_mem hz_j (by rwa [derivedFreeLieSubmodule_def])
  have ht3 : g ∈ z1BasisSpan F ⊔ idealJ F := by
    refine Submodule.span_le.mpr ?_ hg
    rintro _ ⟨cs, hcs_len, hord, rfl⟩
    exact neProd_ordered_mem_z1BasisSpan_sup_idealJ hcs_len hord
  have hsum := add_mem (Submodule.mem_sup_right (idealM_le_idealJ F hmod))
    (add_mem (add_mem ht1 ht2) ht3)
  rwa [sub_add_cancel] at hsum

private theorem embedY_mul_z1BasisSpan_mem {F : Type*} [Field F] [Fintype F]
    (h : NonUnitalFreeAlgebra F ℕ) {z : NonUnitalFreeAlgebra F SuperVar}
    (hz : z ∈ z1BasisSpan F ⊔ idealJ F) :
    embedY F h * z ∈ Submodule.span F (ut3ABasisSet F) ⊔ idealJ F := by
  have hJ := isT2Ideal_idealJ F
  have htop : h ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔
      tIdealSpanNU F (ut2OrdinaryGen F) := by
    rw [span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top]; trivial
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  clear htop
  obtain ⟨z₁, hz₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [map_add, add_mul, mul_add]
  have ht_J : embedY F t ∈ idealJ F := embedY_tIdealSpanNU_subset_idealJ ⟨t, ht, rfl⟩
  refine add_mem (add_mem ?_ (Submodule.mem_sup_right (hJ.1 _ _ hj₁)))
    (Submodule.mem_sup_right (hJ.2.1 _ ht_J _))
  clear ht ht_J hj₁
  induction hb using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem b₀ hb₀ =>
    obtain ⟨r, p₀, θ₀, hr_lt, hp₀, rfl | rfl, hpos₀, rfl⟩ := hb₀
    · simp only [add_zero, optFactor_zero, mul_one] at hpos₀ ⊢
      have hw_r0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r) 1 = 0 := by
        simpa using wordCoeff_one_eq_zero_of_sum_pos id r (0 : NonUnitalFreeAlgebra F ℕ) 0
          (by omega)
      have hw_ry0 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r) 1 = 0 := by
        simpa using wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r
          (0 : NonUnitalFreeAlgebra F SuperVar) 0 (by omega)
      rw [embedY_fromFreeAlgebra hw_r0, liftYFree_yPrefixPoly]
      induction hz₁ using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | mem g₀ hg₀ =>
        obtain ⟨j, js, ss, p, θ₂, hlen, hsort, hs_lt, hp, hθ₂, rfl⟩ := hg₀
        have hw_g0 : FreeAlgebra.wordCoeff
            (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) θ₂) 1 = 0 := by
          rw [optFactor_one, wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul]
        have hw_prod : FreeAlgebra.wordCoeff
            (yPrefixPoly F SuperVar.y r *
              (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) θ₂)) 1 = 0 := by
          rw [wordCoeff_mul_one, hw_ry0, zero_mul]
        have hmul_eq : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) *
              fromFreeAlgebra
                (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) θ₂) =
            fromFreeAlgebra (yPrefixPoly F SuperVar.y r *
              (optFactor (zYIterComm F j (js.zip ss)) 1 * optFactor (embedY F p) θ₂)) := by
          apply toFreeAlgebra_injective
          rw [map_mul, toFreeAlgebra_fromFreeAlgebra hw_ry0, toFreeAlgebra_fromFreeAlgebra hw_g0,
            toFreeAlgebra_fromFreeAlgebra hw_prod]
        rw [hmul_eq]
        exact Submodule.mem_sup_left (Submodule.subset_span
          ⟨r, j, js, ss, p, 1, θ₂, hlen, hsort, hr_lt, hs_lt, hp, Or.inr rfl, hθ₂,
            by omega, rfl⟩)
    · have hz₁_odd : z₁ ∈ freeSuperGrading F 1 := z1BasisSpan_le_freeSuperGrading_one hz₁
      have hpz_J : embedY F p₀ * z₁ ∈ idealJ F :=
        idealM_le_idealJ F (hp₀.embedY_mul_mem_idealM hz₁_odd)
      rcases Nat.eq_zero_or_pos r.sum with hr0 | hr_pos
      · have hy1 : yPrefixPoly F id r = 1 := yPrefixPoly_eq_one_of_sum_zero id hr0
        simpa [hy1] using Submodule.mem_sup_right hpz_J
      · have hw_r0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r) 1 = 0 := by
          simpa using wordCoeff_one_eq_zero_of_sum_pos id r (0 : NonUnitalFreeAlgebra F ℕ) 0
            (by omega)
        have hw_b0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r * optFactor p₀ 1) 1 = 0 :=
          wordCoeff_one_eq_zero_of_sum_pos id r p₀ 1 (by omega)
        have hb_mul : fromFreeAlgebra (yPrefixPoly F id r * optFactor p₀ 1) =
            fromFreeAlgebra (yPrefixPoly F id r) * p₀ := by
          apply toFreeAlgebra_injective
          rw [toFreeAlgebra_fromFreeAlgebra hw_b0, map_mul, toFreeAlgebra_fromFreeAlgebra hw_r0,
            optFactor_one]
        rw [hb_mul, map_mul, mul_assoc]
        exact Submodule.mem_sup_right (hJ.1 _ _ hpz_J)

private theorem split_sorted_superVar_ut3A :
    ∀ xs : List SuperVar, xs.Pairwise (· ≤ ·) →
      ∃ ys zs : List ℕ, ys.Pairwise (· ≤ ·) ∧ xs = ys.map SuperVar.y ++ zs.map SuperVar.z
  | [], _ => ⟨[], [], List.Pairwise.nil, rfl⟩
  | .y i :: tl, hpw => by
      obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpw
      obtain ⟨ys, zs, hys_pw, htl_eq⟩ := split_sorted_superVar_ut3A tl htl
      have hy_le : ∀ k ∈ ys, i ≤ k := fun k hk ↦
        SuperVar.y_le_y_iff.mp (hrel (.y k) (htl_eq ▸ List.mem_append_left _
          (List.mem_map_of_mem hk)))
      exact ⟨i :: ys, zs, List.pairwise_cons.mpr ⟨hy_le, hys_pw⟩, by simp [htl_eq]⟩
  | .z j :: tl, hpw => by
      obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpw
      obtain ⟨ys, zs, _, htl_eq⟩ := split_sorted_superVar_ut3A tl htl
      have hys_nil : ys = [] := by
        cases ys with
        | nil => rfl
        | cons i _ =>
          exact absurd (hrel (.y i) (htl_eq ▸ List.mem_append_left _ List.mem_cons_self))
            (SuperVar.not_z_le_y j i)
      subst hys_nil
      exact ⟨[], j :: zs, List.Pairwise.nil, by simp [htl_eq]⟩

private theorem neProd_z_ge_two_mem_idealJ {F : Type*} [Field F] [Fintype F]
    (j₁ j₂ : ℕ) (zs : List ℕ) :
    neProd (((j₁ :: j₂ :: zs).map SuperVar.z).map (NonUnitalFreeAlgebra.of (R := F))) ∈
      idealJ F := by
  have h01 : NonUnitalFreeAlgebra.of (R := F) (.z j₁) * NonUnitalFreeAlgebra.of (.z j₂) ∈
      idealJ F := by
    refine zz_span_le_idealJ F (mem_t2IdealSpan_zz_of_zDeg_ge_two fun w hw ↦ ?_)
    refine zDeg_mul_ge_of_zDeg_ge (a := 1) (b := 1) (fun u hu ↦ ?_) (fun v hv ↦ ?_) w hw
    · rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hu
      by_cases huv : FreeSemigroup.of (SuperVar.z j₁) = u
      · subst huv; simp
      · simp [huv] at hu
    · rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
      by_cases huv : FreeSemigroup.of (SuperVar.z j₂) = v
      · subst huv; simp
      · simp [huv] at hv
  cases zs with
  | nil => simpa [neProd_cons_cons] using h01
  | cons j₃ tl =>
    have hsplit : ((j₁ :: j₂ :: j₃ :: tl).map SuperVar.z).map
          (NonUnitalFreeAlgebra.of (R := F)) =
        [NonUnitalFreeAlgebra.of (.z j₁), NonUnitalFreeAlgebra.of (.z j₂)] ++
          ((j₃ :: tl).map SuperVar.z).map NonUnitalFreeAlgebra.of := rfl
    rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp)]
    simpa [neProd_cons_cons] using (isT2Ideal_idealJ F).2.1 _ h01 _

private theorem neProd_map_y_eq_embedY {F : Type*} [CommRing F] (ys : List ℕ) :
    neProd ((ys.map SuperVar.y).map (NonUnitalFreeAlgebra.of (R := F))) =
      embedY F (neProd (ys.map NonUnitalFreeAlgebra.of)) := by
  rw [embedY_def, map_neProd, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp

/-- Over a finite field `F`, the image of `ut3ABasisSet F` under `(idealJ F).mkQ` spans the entire
quotient `NonUnitalFreeAlgebra F SuperVar ⧸ idealJ F`. -/
theorem span_ut3ABasisSet_mod_idealJ_eq_top (F : Type*) [Field F] [Fintype F] :
    Submodule.span F ((idealJ F).mkQ '' ut3ABasisSet F) = ⊤ := by
  have hJ := isT2Ideal_idealJ F
  let M_sp := Submodule.span F (ut3ABasisSet F) ⊔ idealJ F
  suffices hM_top : M_sp = ⊤ by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hf : f ∈ M_sp := by rw [hM_top]; trivial
    obtain ⟨b, hb, j, hj, rfl⟩ := Submodule.mem_sup.mp hf
    have hmap : (idealJ F).mkQ (b + j) = (idealJ F).mkQ b := by
      change Submodule.Quotient.mk (b + j) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hj, add_zero]
    change (idealJ F).mkQ (b + j) ∈ _
    rw [hmap, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hb
  have hz1_le : z1BasisSpan F ⊔ idealJ F ≤ M_sp :=
    sup_le_sup z1BasisSpan_le_span_ut3ABasisSet le_rfl
  have hcomm_prod : ∀ ps : List (NonUnitalFreeAlgebra F SuperVar), ps ≠ [] →
      (∀ p ∈ ps, IsVarCommutator F p) →
      (∃ h ∈ derivedFreeLieSubmodule F, neProd ps = embedY F h) ∨
        neProd ps ∈ z1BasisSpan F ⊔ idealJ F := by
    intro ps hps hc
    rcases ps with _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩
    · contradiction
    · simp only [neProd_singleton]
      obtain ⟨l₁, hl₁, rfl⟩ := hc p₁ List.mem_cons_self
      rcases hcnt : l₁.countP SuperVar.isZ with _ | _ | k
      · obtain ⟨_, ks₁, rfl⟩ := exists_map_y_of_countP_isZ_eq_zero hcnt
        exact Or.inl ⟨varCommutator F ks₁,
          Submodule.subset_span ⟨ks₁, by simpa using hl₁, rfl⟩,
          by rw [embedY_def, rename_varCommutator]⟩
      · exact Or.inr (varCommutator_zDeg_one_mem_z1BasisSpan_sup_idealJ hl₁ hcnt)
      · refine Or.inr (Submodule.mem_sup_right (zz_span_le_idealJ F
          (mem_t2IdealSpan_zz_of_zDeg_ge_two fun w hw ↦ ?_)))
        rw [zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw, hcnt]
        omega
    · refine Or.inr ?_
      cases rest with
      | nil =>
        simp only [neProd_cons_cons, neProd_singleton]
        by_cases hpJ : p₁ * p₂ ∈ idealJ F
        · exact Submodule.mem_sup_right hpJ
        · obtain ⟨⟨l₁, hl₁, rfl, hc₁⟩, _, q₂, hq₂, rfl⟩ :=
            zDeg_of_isVarCommutator_mul_notMem_idealJ (hc p₁ List.mem_cons_self)
              (hc p₂ (List.mem_cons_of_mem _ List.mem_cons_self)) hpJ
          exact z1BasisSpan_mul_embedY_derived_mem
            (varCommutator_zDeg_one_mem_z1BasisSpan_sup_idealJ hl₁ hc₁)
            (Submodule.subset_span hq₂)
      | cons p₃ tl =>
        have h123 := varCommutator_mul_mul_mem_idealJ (hc p₁ List.mem_cons_self)
          (hc p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          (hc p₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        cases tl with
        | nil => simpa [neProd_cons_cons, mul_assoc] using Submodule.mem_sup_right h123
        | cons p₄ tl' =>
          have hsplit : p₁ :: p₂ :: p₃ :: p₄ :: tl' = [p₁, p₂, p₃] ++ (p₄ :: tl') := rfl
          rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp)]
          have hne3 : neProd [p₁, p₂, p₃] = p₁ * p₂ * p₃ := by simp [neProd_cons_cons, mul_assoc]
          rw [hne3]
          exact Submodule.mem_sup_right (hJ.2.1 _ h123 _)
  rw [eq_top_iff]
  rintro f -
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, rfl⟩ := eq_sum_sorted_mul_commutators f
  refine add_mem (add_mem ?_ ?_) ?_
  · refine Submodule.span_le.mpr ?_ hf₁
    rintro _ ⟨xs, hxs, hpw, rfl⟩
    obtain ⟨ys, zs, _, rfl⟩ := split_sorted_superVar_ut3A xs hpw
    rcases zs with _ | ⟨j, _ | ⟨j₂, zs'⟩⟩
    · simp only [List.map_nil, List.append_nil] at hxs ⊢
      rw [neProd_map_y_eq_embedY]
      exact embedY_mem_span_ut3ABasisSet_sup_idealJ _
    · have hz_j : NonUnitalFreeAlgebra.of (.z j) ∈ z1BasisSpan F ⊔ idealJ F :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨j, [], [],
          frobDiff F (NonUnitalFreeAlgebra.of 0), 0, rfl, List.sortedLT_nil, by simp,
          isOrderedQCommutator_frobDiff_of F 0, Or.inl rfl, by simp⟩)
      cases ys with
      | nil => simpa using hz1_le hz_j
      | cons i₀ ys' =>
        rw [List.map_append, List.map_singleton, List.map_singleton,
          neProd_append_singleton_of_ne_nil (by simp), neProd_map_y_eq_embedY]
        exact embedY_mul_z1BasisSpan_mem _ hz_j
    · apply Submodule.mem_sup_right
      cases ys with
      | nil => simpa using neProd_z_ge_two_mem_idealJ (F := F) j j₂ zs'
      | cons _ _ =>
        rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp)]
        exact hJ.1 _ _ (neProd_z_ge_two_mem_idealJ (F := F) j j₂ zs')
  · refine Submodule.span_le.mpr ?_ hf₂
    rintro _ ⟨ps, hps, hc, rfl⟩
    rcases hcomm_prod ps hps hc with ⟨h, _, hh⟩ | hz
    · rw [hh]; exact embedY_mem_span_ut3ABasisSet_sup_idealJ h
    · exact hz1_le hz
  · refine Submodule.span_le.mpr ?_ hf₃
    rintro _ ⟨xs, ps, hxs, hpw, hps, hc, rfl⟩
    obtain ⟨ys, zs, _, rfl⟩ := split_sorted_superVar_ut3A xs hpw
    rcases zs with _ | ⟨j, _ | ⟨j₂, zs'⟩⟩
    · simp only [List.map_nil, List.append_nil] at hxs ⊢
      rw [neProd_map_y_eq_embedY]
      rcases hcomm_prod ps hps hc with ⟨h, _, hh⟩ | hz
      · rw [hh, ← map_mul]
        exact embedY_mem_span_ut3ABasisSet_sup_idealJ _
      · exact embedY_mul_z1BasisSpan_mem _ hz
    · rcases hcomm_prod ps hps hc with ⟨h, hh_der, hh⟩ | hz
      · rw [hh]
        have hz_j : NonUnitalFreeAlgebra.of (.z j) ∈ z1BasisSpan F ⊔ idealJ F :=
          Submodule.mem_sup_left (Submodule.subset_span ⟨j, [], [],
            frobDiff F (NonUnitalFreeAlgebra.of 0), 0, rfl, List.sortedLT_nil, by simp,
            isOrderedQCommutator_frobDiff_of F 0, Or.inl rfl, by simp⟩)
        have hzy_mem := z1BasisSpan_mul_embedY_derived_mem hz_j hh_der
        cases ys with
        | nil => simpa using hz1_le hzy_mem
        | cons i₀ ys' =>
          rw [List.map_append, List.map_singleton, List.map_singleton,
            neProd_append_singleton_of_ne_nil (by simp), mul_assoc, neProd_map_y_eq_embedY]
          exact embedY_mul_z1BasisSpan_mem _ hzy_mem
      · obtain ⟨z₁, hz₁, j₁, hj₁, hps_eq⟩ := Submodule.mem_sup.mp hz
        rw [← hps_eq, mul_add]
        refine add_mem (Submodule.mem_sup_right ?_)
          (Submodule.mem_sup_right (hJ.1 _ _ hj₁))
        have hz₁_odd := z1BasisSpan_le_freeSuperGrading_one hz₁
        have hzz_J : NonUnitalFreeAlgebra.of (.z j) * z₁ ∈ idealJ F := by
          refine zz_span_le_idealJ F (mem_t2IdealSpan_zz_of_zDeg_ge_two fun w hw ↦ ?_)
          refine zDeg_mul_ge_of_zDeg_ge (a := 1) (b := 1) (fun u hu ↦ ?_) (fun v hv ↦ ?_) w hw
          · rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.coeff_single,
              Finsupp.single_apply] at hu
            by_cases huv : FreeSemigroup.of (SuperVar.z j) = u
            · subst huv; simp
            · simp [huv] at hu
          · have hv_mod := (mem_freeSuperGrading_iff.mp hz₁_odd) v hv
            by_contra hlt1
            have hv0 : zDegSemigroup v = 0 := by omega
            rw [hv0, Nat.cast_zero] at hv_mod
            exact absurd hv_mod (by decide)
        cases ys with
        | nil => simpa using hzz_J
        | cons _ _ =>
          rw [List.map_append, List.map_singleton, List.map_singleton,
            neProd_append_singleton_of_ne_nil (by simp), mul_assoc]
          exact hJ.1 _ _ hzz_J
    · apply Submodule.mem_sup_right
      have hz_ge2 := neProd_z_ge_two_mem_idealJ (F := F) j j₂ zs'
      cases ys with
      | nil => exact hJ.2.1 _ (by simpa using hz_ge2) _
      | cons _ _ =>
        rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp), mul_assoc]
        exact hJ.1 _ _ (hJ.2.1 _ hz_ge2 _)

end SpanningModuloJ

end Papers.arxiv_2105_03359
