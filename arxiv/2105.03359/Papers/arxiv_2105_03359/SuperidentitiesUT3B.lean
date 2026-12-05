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
public import Papers.arxiv_2105_03359.CommutatorReduction
public import Papers.arxiv_2105_03359.CommutatorReductionQ
public import Papers.arxiv_2105_03359.TriangularBasis

/-!
# Superidentities of $UT_3$ with Grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$: Ideals

This module formalizes the $\mathbb{Z}_2$-grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ on
$UT_3(F)$, the $T_2$-ideals $N$ and $Q$, validity of the generating superidentities in
$\mathrm{Id}(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$, the $Z$-degree-$1$ commutator reduction modulo
$N$ (both the source-discrepancy counterexample and the sharp repaired statement), and the
$Z$-degree constraints on non-vanishing commutator products modulo $Q$, in Lean with standard
axioms:

1. **Grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ on `UT 3 F`**: `ut3GradingB`, coordinate and
   entry characterizations `mem_ut3GradingB_zero_iff` and `mem_ut3GradingB_one_iff`, supergrading
   proof `isSuperGrading_ut3GradingB`, `instGradedAlgebraUt3GradingB`, and the ungraded embedding
   `ut2ToUt3BEven` into `ut3GradingB F 0`.
2. **Ideals $N$, $Q$, and validity in $\mathrm{Id}(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$**:
   `idealNGen`, `idealNGen_eq_union`, `idealN`, `idealM_le_idealN`, `ut3BGen`, `ut3BGen_eq_union`,
   `idealQ`, `idealN_le_idealQ`, `ut3BGen_subset_superId`, `idealN_le_superId`,
   `idealQ_le_superId`, and `embedY_mem_idealM_of_mem_tIdealSpanNU`.
3. **$Z$-degree-$1$ commutator reduction modulo $N$**: counterexample `not_pm_zYIterComm_mod_idealN`
   (and `not_pm_zYIterComm_mod_idealN_zmod2`) together with the sharp repaired reductions
   `varCommutator_zDeg_one_mod_idealN` and `isVarCommutator_zDeg_one_mod_idealN`.
4. **Commutator products modulo $Q$**: `zDeg_of_varCommutator_list_mul_notMem_idealQ`,
   `zDeg_of_varCommutator_mul_notMem_idealQ`, and `varCommutator_mul_mul_mem_idealQ`.

Degree-$2$ commutator reduction modulo $N$ and quotient spanning modulo $Q$ are proved in
`Papers/arxiv_2105_03359/SuperidentitiesUT3BSpan.lean`, and linear independence together with
$\mathrm{Id}(\mathcal{B}^{(0)}, \mathcal{B}^{(1)}) = Q$ in
`Papers/arxiv_2105_03359/SuperidentitiesUT3BThm.lean`.

## Main declarations

- `Papers.arxiv_2105_03359.ut3GradingB`, `Papers.arxiv_2105_03359.mem_ut3GradingB_zero_iff`,
  `Papers.arxiv_2105_03359.mem_ut3GradingB_one_iff`,
  `Papers.arxiv_2105_03359.isSuperGrading_ut3GradingB`,
  `Papers.arxiv_2105_03359.instGradedAlgebraUt3GradingB`,
  `Papers.arxiv_2105_03359.ut2ToUt3BEven`
- `Papers.arxiv_2105_03359.idealNGen`, `Papers.arxiv_2105_03359.idealN`,
  `Papers.arxiv_2105_03359.ut3BGen`, `Papers.arxiv_2105_03359.idealQ`,
  `Papers.arxiv_2105_03359.ut3BGen_subset_superId`, `Papers.arxiv_2105_03359.idealQ_le_superId`
- `Papers.arxiv_2105_03359.not_pm_zYIterComm_mod_idealN`,
  `Papers.arxiv_2105_03359.not_pm_zYIterComm_mod_idealN_zmod2`,
  `Papers.arxiv_2105_03359.varCommutator_zDeg_one_mod_idealN`,
  `Papers.arxiv_2105_03359.isVarCommutator_zDeg_one_mod_idealN`
- `Papers.arxiv_2105_03359.zDeg_of_varCommutator_list_mul_notMem_idealQ`,
  `Papers.arxiv_2105_03359.zDeg_of_varCommutator_mul_notMem_idealQ`,
  `Papers.arxiv_2105_03359.varCommutator_mul_mul_mem_idealQ`

## Source correspondence

- Section 4 (`Superidentities of UT_3 with the grading (B^(0), B^(1))`, lines 686–774 of
  `artigoversaofinalarkiv.tex`): grading definition (lines 390–394, 687–688), Proposition 4.1
  `\label{superidentities of B}` (lines 690–708), ideal $N$ (line 714), Lemma 4.2
  `\label{lemma one variable B}` (lines 717–727), ideal $Q$ (line 749), and Lemma 4.4
  `\label{lemma ppQ}` (lines 751–774).

## Formalization Notes

- In `arXiv:2105.03359v1`, Lemma 4.2 (`\label{lemma one variable B}`, lines 717–724) states the
  leading coefficient of $[z_j, y_1^{(s_1)}, \ldots, y_m^{(s_m)}]$ as $\pm 1$, overlooking the
  zero-coefficient case $\alpha = 0$: for $p = [y_2, y_1, z_1] \in N$, no choice of
  $\varepsilon \in \{1, -1\}$, $j, m \in \mathbb{N}$, exponents $s_i < q$, and $g$ in the span of
  products of at least two commutators satisfies
  $p \equiv \varepsilon [z_j, y_1^{(s_1)}, \ldots, y_m^{(s_m)}] + g \pmod N$
  (`not_pm_zYIterComm_mod_idealN`). Allowing $\alpha \in \{0, 1, -1\}$ repairs the lemma
  (`varCommutator_zDeg_one_mod_idealN`).
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Grading `(ℬ⁰, ℬ¹)` on `UT 3 F` and ungraded embedding of `UT 2 F` -/

section GradingB

/-- Elementary $\mathbb{Z}_2$-supergrading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ on `UT 3 F`
with even component $\mathrm{span}_F \{e_{00}, e_{11}, e_{22}, e_{02}\}$ and odd component
$\mathrm{span}_F \{e_{01}, e_{12}\}$. -/
def ut3GradingB (F : Type*) [CommRing F] : ZMod 2 → Submodule F (UT 3 F)
  | 0 => Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl,
      elemMat F 2 2 le_rfl, elemMat F 0 2 (by decide)}
  | 1 => Submodule.span F {elemMat F 0 1 (by decide), elemMat F 1 2 (by decide)}

/-- Definitional formula for `ut3GradingB`. -/
theorem ut3GradingB_def (F : Type*) [CommRing F] (i : ZMod 2) :
    ut3GradingB F i = match i with
      | 0 => Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl,
          elemMat F 2 2 le_rfl, elemMat F 0 2 (by decide)}
      | 1 => Submodule.span F {elemMat F 0 1 (by decide), elemMat F 1 2 (by decide)} := rfl

/-- Even component `ut3GradingB F 0` as the span of `e_{00}, e_{11}, e_{22}, e_{02}`. -/
@[simp, grind =]
theorem ut3GradingB_zero (F : Type*) [CommRing F] :
    ut3GradingB F 0 = Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl,
      elemMat F 2 2 le_rfl, elemMat F 0 2 (by decide)} := rfl

/-- Odd component `ut3GradingB F 1` as the span of `e_{01}, e_{12}`. -/
@[simp, grind =]
theorem ut3GradingB_one (F : Type*) [CommRing F] :
    ut3GradingB F 1 = Submodule.span F {elemMat F 0 1 (by decide), elemMat F 1 2 (by decide)} := rfl

private theorem ut3_lower_zero {F : Type*} [CommRing F] (A : UT 3 F) :
    (A : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 :=
  ⟨(mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 1),
    (mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 2),
    (mem_UT_iff.mp A.2) (by decide : (1 : Fin 3) < 2)⟩

private theorem mem_ut3GradingB_zero_iff_entry {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingB F 0 ↔
      (A : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) 1 2 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩
  · rw [ut3GradingB_zero] at h
    induction h using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ihx ihy => simp [ihx.1, ihx.2, ihy.1, ihy.2]
    | smul r x _ ihx => simp [ihx.1, ihx.2]
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> simp [Matrix.single]
  · obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
    have hEq : A = A.1 0 0 • elemMat F 0 0 le_rfl + A.1 1 1 • elemMat F 1 1 le_rfl +
        A.1 2 2 • elemMat F 2 2 le_rfl + A.1 0 2 • elemMat F 0 2 (by decide) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, h10, h20, h21, h01, h12]
    rw [hEq, ut3GradingB_zero]
    exact add_mem (add_mem
      (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Coordinate characterization of membership in `ut3GradingB F 0` as
$a e_{00} + b e_{11} + c e_{22} + d e_{02}$. -/
theorem mem_ut3GradingB_zero_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingB F 0 ↔ ∃ a b c d : F,
      A = a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl +
        c • elemMat F 2 2 le_rfl + d • elemMat F 0 2 (by decide) := by
  rw [mem_ut3GradingB_zero_iff_entry]
  refine ⟨fun ⟨h01, h12⟩ ↦ ⟨A.1 0 0, A.1 1 1, A.1 2 2, A.1 0 2, ?_⟩,
    fun ⟨a, b, c, d, h⟩ ↦ by subst h; simp [Matrix.single]⟩
  obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, h10, h20, h21, h01, h12]

private theorem mem_ut3GradingB_one_iff_entry {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingB F 1 ↔
      (A : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) 1 1 = 0 ∧
      (A : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11, h22, h02⟩ ↦ ?_⟩
  · rw [ut3GradingB_one] at h
    induction h using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ihx ihy => simp [ihx.1, ihx.2.1, ihx.2.2.1, ihx.2.2.2,
        ihy.1, ihy.2.1, ihy.2.2.1, ihy.2.2.2]
    | smul r x _ ihx => simp [ihx.1, ihx.2.1, ihx.2.2.1, ihx.2.2.2]
    | mem x hx => rcases hx with rfl | rfl <;> simp [Matrix.single]
  · obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
    have hEq : A = A.1 0 1 • elemMat F 0 1 (by decide) + A.1 1 2 • elemMat F 1 2 (by decide) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.single, h10, h20, h21, h00, h11, h22, h02]
    rw [hEq, ut3GradingB_one]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Coordinate characterization of membership in `ut3GradingB F 1` as $u e_{01} + v e_{12}$. -/
theorem mem_ut3GradingB_one_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ ut3GradingB F 1 ↔ ∃ u v : F,
      A = u • elemMat F 0 1 (by decide) + v • elemMat F 1 2 (by decide) := by
  rw [mem_ut3GradingB_one_iff_entry]
  refine ⟨fun ⟨h00, h11, h22, h02⟩ ↦ ⟨A.1 0 1, A.1 1 2, ?_⟩,
    fun ⟨u, v, h⟩ ↦ by subst h; simp [Matrix.single]⟩
  obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.single, h10, h20, h21, h00, h11, h22, h02]

/-- The multiplicative identity `1 : UT 3 F` belongs to `ut3GradingB F 0`. -/
theorem one_mem_ut3GradingB_zero (F : Type*) [CommRing F] :
    (1 : UT 3 F) ∈ ut3GradingB F 0 :=
  mem_ut3GradingB_zero_iff_entry.mpr ⟨rfl, rfl⟩

/-- `(ut3GradingB F 0, ut3GradingB F 1)` is a $\mathbb{Z}_2$-supergrading on `UT 3 F`. -/
theorem isSuperGrading_ut3GradingB (F : Type*) [CommRing F] :
    IsSuperGrading F (ut3GradingB F) := by
  refine ⟨fun A ↦ ⟨A.1 0 0 • elemMat F 0 0 le_rfl + A.1 1 1 • elemMat F 1 1 le_rfl +
        A.1 2 2 • elemMat F 2 2 le_rfl + A.1 0 2 • elemMat F 0 2 (by decide),
      mem_ut3GradingB_zero_iff.mpr ⟨_, _, _, _, rfl⟩,
      A.1 0 1 • elemMat F 0 1 (by decide) + A.1 1 2 • elemMat F 1 2 (by decide),
      mem_ut3GradingB_one_iff.mpr ⟨_, _, rfl⟩, ?_⟩, ?_, fun i j x hx y hy ↦ ?_⟩
  · obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.single, h10, h20, h21]
  · rw [Submodule.disjoint_def]; intro A h0 h1
    obtain ⟨h01, h12⟩ := mem_ut3GradingB_zero_iff_entry.mp h0
    obtain ⟨h00, h11, h22, h02⟩ := mem_ut3GradingB_one_iff_entry.mp h1
    obtain ⟨h10, h20, h21⟩ := ut3_lower_zero A
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [h00, h11, h22, h02, h01, h12, h10, h20, h21]
  · fin_cases i <;> fin_cases j
    · change x * y ∈ ut3GradingB F 0
      obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := mem_ut3GradingB_zero_iff.mp hx
      obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := mem_ut3GradingB_zero_iff.mp hy
      rw [mem_ut3GradingB_zero_iff_entry]; simp [Matrix.mul_apply, Matrix.single]
    · change x * y ∈ ut3GradingB F 1
      obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := mem_ut3GradingB_zero_iff.mp hx
      obtain ⟨u₂, v₂, rfl⟩ := mem_ut3GradingB_one_iff.mp hy
      rw [mem_ut3GradingB_one_iff_entry]; simp [Matrix.mul_apply, Matrix.single]
    · change x * y ∈ ut3GradingB F 1
      obtain ⟨u₁, v₁, rfl⟩ := mem_ut3GradingB_one_iff.mp hx
      obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := mem_ut3GradingB_zero_iff.mp hy
      rw [mem_ut3GradingB_one_iff_entry]; simp [Matrix.mul_apply, Matrix.single]
    · change x * y ∈ ut3GradingB F 0
      obtain ⟨u₁, v₁, rfl⟩ := mem_ut3GradingB_one_iff.mp hx
      obtain ⟨u₂, v₂, rfl⟩ := mem_ut3GradingB_one_iff.mp hy
      rw [mem_ut3GradingB_zero_iff_entry]; simp [Matrix.mul_apply, Matrix.single]

/-- Canonical Mathlib `GradedAlgebra` instance on `UT 3 F` induced by `ut3GradingB F`. -/
noncomputable instance instGradedAlgebraUt3GradingB (F : Type*) [CommRing F] :
    GradedAlgebra (ut3GradingB F) :=
  gradedAlgebraOfIsSuperGrading (isSuperGrading_ut3GradingB F) (one_mem_ut3GradingB_zero F)

/-- Ungraded `F`-algebra embedding `UT 2 F →ₙₐ[F] UT 3 F` mapping `e_{00} ↦ e_{00}`,
`e_{11} ↦ e_{22}`, and `e_{01} ↦ e_{02}` inside the even subalgebra `ut3GradingB F 0`. -/
def ut2ToUt3BEven (F : Type*) [CommRing F] : UT 2 F →ₙₐ[F] UT 3 F where
  toFun M := M.1 0 0 • elemMat F 0 0 le_rfl + M.1 1 1 • elemMat F 2 2 le_rfl +
    M.1 0 1 • elemMat F 0 2 (by decide)
  map_zero' := by simp
  map_add' M N := by simp only [Subalgebra.coe_add, Matrix.add_apply, add_smul]; abel
  map_smul' r M := by simp [smul_add, smul_smul]
  map_mul' M N := by
    have hM10 : M.1 1 0 = 0 := (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
    have hN10 : N.1 1 0 = 0 := (mem_UT_iff.mp N.2) (by decide : (0 : Fin 2) < 1)
    ext i j
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.single, hM10, hN10]

/-- Definitional formula for `ut2ToUt3BEven`. -/
theorem ut2ToUt3BEven_apply {F : Type*} [CommRing F] (M : UT 2 F) :
    ut2ToUt3BEven F M = M.1 0 0 • elemMat F 0 0 le_rfl + M.1 1 1 • elemMat F 2 2 le_rfl +
      M.1 0 1 • elemMat F 0 2 (by decide) := rfl

/-- `ut2ToUt3BEven F` is injective. -/
theorem ut2ToUt3BEven_injective (F : Type*) [CommRing F] :
    Function.Injective (ut2ToUt3BEven F) := fun M N hMN ↦ by
  have hM10 : M.1 1 0 = 0 := (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
  have hN10 : N.1 1 0 = 0 := (mem_UT_iff.mp N.2) (by decide : (0 : Fin 2) < 1)
  have h00 : M.1 0 0 = N.1 0 0 := by
    simpa [ut2ToUt3BEven_apply, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ X.1 0 0) hMN
  have h11 : M.1 1 1 = N.1 1 1 := by
    simpa [ut2ToUt3BEven_apply, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ X.1 2 2) hMN
  have h01 : M.1 0 1 = N.1 0 1 := by
    simpa [ut2ToUt3BEven_apply, Matrix.single] using
      congrArg (fun X : UT 3 F ↦ X.1 0 2) hMN
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, hM10, hN10]

/-- Every matrix in the image of `ut2ToUt3BEven F` lies in `ut3GradingB F 0`. -/
theorem ut2ToUt3BEven_mem_zero (F : Type*) [CommRing F] (M : UT 2 F) :
    ut2ToUt3BEven F M ∈ ut3GradingB F 0 :=
  mem_ut3GradingB_zero_iff.mpr ⟨M.1 0 0, 0, M.1 1 1, M.1 0 1, by simp [ut2ToUt3BEven_apply]⟩

end GradingB

/-! ### 2. $T_2$-ideals $N$ and $Q$ and superidentity validity in `(ℬ⁰, ℬ¹)` -/

section IdealsNAndQ

/-- Generator set $\{z_1 w_1, w_1 z_1, w_1 w_2 \mid w_i \in \Omega_i\}$ of the auxiliary
$T_2$-ideal $N$ in `NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealNGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ w₁ ∈ omegaSetSuper F 0, f = NonUnitalFreeAlgebra.of (.z 0) * w₁} ∪ idealMGen F

/-- Definitional formula for `idealNGen`. -/
theorem idealNGen_def (F : Type*) [Field F] [Fintype F] :
    idealNGen F =
      ({f | ∃ w₁ ∈ omegaSetSuper F 0, f = NonUnitalFreeAlgebra.of (.z 0) * w₁} ∪
        idealMGen F) := rfl

/-- Explicit three-family union formula `{w₁ z₁, z₁ w₁, w₁ w₂ | w_i ∈ Ω_i}` for `idealNGen F`. -/
theorem idealNGen_eq_union (F : Type*) [Field F] [Fintype F] :
    idealNGen F =
      {f | ∃ w₁ ∈ omegaSetSuper F 0, f = w₁ * NonUnitalFreeAlgebra.of (.z 0)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, f = NonUnitalFreeAlgebra.of (.z 0) * w₁} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂} := by
  ext f; simp only [idealNGen_def, idealMGen_def, Set.mem_union]; tauto

/-- The $T_2$-ideal $N = \langle w_1 z_1, z_1 w_1, w_1 w_2 \mid w_i \in \Omega_i \rangle_{T_2}$ of
`NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealN (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  t2IdealSpan F (idealNGen F)

/-- Definitional formula for `idealN`. -/
theorem idealN_def (F : Type*) [Field F] [Fintype F] :
    idealN F = t2IdealSpan F (idealNGen F) := rfl

/-- `idealN F` is a $T_2$-ideal. -/
theorem isT2Ideal_idealN (F : Type*) [Field F] [Fintype F] :
    IsT2Ideal F (idealN F) :=
  isT2Ideal_t2IdealSpan F (idealNGen F)

/-- Inclusion $M \subseteq N$ (`idealM F ≤ idealN F`). -/
theorem idealM_le_idealN (F : Type*) [Field F] [Fintype F] :
    idealM F ≤ idealN F :=
  t2IdealSpan_mono Set.subset_union_right

/-- Generating set $\{z_1 z_2 z_3, z_1 w_1, w_1 z_1, w_1 w_2 \mid w_i \in \Omega_i\}$ of
polynomial superidentities for `(UT 3 F, ut3GradingB F)`. -/
noncomputable def ut3BGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
      NonUnitalFreeAlgebra.of (.z 2)} ∪ idealNGen F

/-- Definitional formula for `ut3BGen`. -/
theorem ut3BGen_def (F : Type*) [Field F] [Fintype F] :
    ut3BGen F =
      ({NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
          NonUnitalFreeAlgebra.of (.z 2)} ∪ idealNGen F) := rfl

/-- Explicit four-family union formula for `ut3BGen F`. -/
theorem ut3BGen_eq_union (F : Type*) [Field F] [Fintype F] :
    ut3BGen F =
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
          NonUnitalFreeAlgebra.of (.z 2)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, f = NonUnitalFreeAlgebra.of (.z 0) * w₁} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, f = w₁ * NonUnitalFreeAlgebra.of (.z 0)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂} := by
  ext f; simp only [ut3BGen_def, idealNGen_def, idealMGen_def, Set.mem_union]; tauto

/-- The $T_2$-ideal $Q = \langle \mathrm{ut3BGen}\, F \rangle_{T_2}$ of
`NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealQ (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  t2IdealSpan F (ut3BGen F)

/-- Definitional formula for `idealQ`. -/
theorem idealQ_def (F : Type*) [Field F] [Fintype F] :
    idealQ F = t2IdealSpan F (ut3BGen F) := rfl

/-- `idealQ F` is a $T_2$-ideal. -/
theorem isT2Ideal_idealQ (F : Type*) [Field F] [Fintype F] :
    IsT2Ideal F (idealQ F) :=
  isT2Ideal_t2IdealSpan F (ut3BGen F)

/-- Inclusion $N \subseteq Q$ (`idealN F ≤ idealQ F`). -/
theorem idealN_le_idealQ (F : Type*) [Field F] [Fintype F] :
    idealN F ≤ idealQ F :=
  t2IdealSpan_mono Set.subset_union_right

/-- Inclusion $M \subseteq Q$ (`idealM F ≤ idealQ F`). -/
theorem idealM_le_idealQ (F : Type*) [Field F] [Fintype F] :
    idealM F ≤ idealQ F :=
  (idealM_le_idealN F).trans (idealN_le_idealQ F)

/-- Every polynomial whose nonzero words all have $Z$-degree at least `3` belongs to `idealQ F`. -/
theorem mem_idealQ_of_zDeg_ge_three {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F SuperVar}
    (hf : ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → 3 ≤ zDegSemigroup w) :
    f ∈ idealQ F :=
  t2IdealSpan_mono Set.subset_union_left (mem_t2IdealSpan_zzz_of_zDeg_ge_three hf)

private theorem orthog_add_pow {R : Type*} [Ring R] {x y : R} (hxy : x * y = 0) (hyx : y * x = 0) :
    ∀ {n : ℕ}, 1 ≤ n → (x + y) ^ n = x ^ n + y ^ n := by
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_pow_y : ∀ m : ℕ, x ^ (m + 1) * y = 0 := fun m ↦ by
      induction m with
      | zero => simpa using hxy
      | succ m _ => rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hy_pow_x : ∀ m : ℕ, y ^ (m + 1) * x = 0 := fun m ↦ by
      induction m with
      | zero => simpa using hyx
      | succ m _ => rw [pow_succ, mul_assoc, hyx, mul_zero]
    rw [pow_succ, ih (by omega), add_mul, mul_add, mul_add, hx_pow_y, hy_pow_x, add_zero, zero_add,
      ← pow_succ, ← pow_succ]

private theorem eval_omegaSetSuper_ut3B {F : Type*} [Field F] [Fintype F] (i : Fin 2)
    {w : NonUnitalFreeAlgebra F SuperVar} (hw : w ∈ omegaSetSuper F i)
    {v : SuperVar → UT 3 F} (hv : IsSuperValuation (ut3GradingB F) v) :
    ∃ γ : F, NonUnitalFreeAlgebra.eval v w = γ • elemMat F 0 2 (by decide) := by
  obtain ⟨u, hu, rfl⟩ := hw
  rw [omegaSet_def] at hu
  rcases hu with rfl | rfl
  · rw [map_lieBracket, embedY_of, embedY_of, map_lieBracket,
      NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of]
    obtain ⟨a₁, b₁, c₁, d₁, h₁⟩ := mem_ut3GradingB_zero_iff.mp (hv.1 (2 * i.1))
    obtain ⟨a₂, b₂, c₂, d₂, h₂⟩ := mem_ut3GradingB_zero_iff.mp (hv.1 (2 * i.1 + 1))
    refine ⟨a₁ * d₂ + d₁ * c₂ - (a₂ * d₁ + d₂ * c₁), ?_⟩
    rw [h₁, h₂, lieBracket_def]
    ext r s
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single] <;> ring
  · rw [map_frobDiff, embedY_of, map_frobDiff, NonUnitalFreeAlgebra.eval_of]
    obtain ⟨a, b, c, d, hA⟩ := mem_ut3GradingB_zero_iff.mp (hv.1 (2 * i.1 + 1))
    let M : UT 2 F := ut2TestMat F a (c - a) d
    let X : UT 3 F := ut2ToUt3BEven F M
    let Y : UT 3 F := b • elemMat F 1 1 le_rfl
    have hsplit : v (.y (2 * i.1 + 1)) = X + Y := by
      rw [hA]; dsimp [X, Y, M]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [ut2ToUt3BEven_apply, ut2TestMat_def, Matrix.single]
    have hXY : X * Y = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [X, Y, ut2ToUt3BEven_apply, Matrix.mul_apply, Matrix.single]
    have hYX : Y * X = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [X, Y, ut2ToUt3BEven_apply, Matrix.mul_apply, Matrix.single]
    have hYq : Y ^ Fintype.card F = Y := by
      have hb_pow : ∀ k : ℕ, 1 ≤ k → Y ^ k = (b ^ k) • elemMat F 1 1 le_rfl := by
        intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        induction m with
        | zero => simp [Y]
        | succ m ihm =>
          rw [pow_succ, ihm (by omega)]; dsimp [Y]
          rw [smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]
          simp [smul_smul, pow_succ]
      rw [hb_pow _ Fintype.card_pos, FiniteField.pow_card]
    have hXq : X ^ Fintype.card F - X =
        (d * ((c - a) ^ (Fintype.card F - 1) - 1)) • elemMat F 0 2 (by decide) := by
      have hnu : X ^ Fintype.card F - X = ut2ToUt3BEven F (frobDiff F M) := by
        rw [frobDiff_def, map_sub, map_nuPow, nuPow_eq_pow _ Fintype.card_pos]
      rw [hnu, frobDiff_eq_pow_sub, ut2TestMat_pow_card_sub_self]
      ext r s; fin_cases r <;> fin_cases s <;> simp [ut2ToUt3BEven_apply, Matrix.single]
    refine ⟨d * ((c - a) ^ (Fintype.card F - 1) - 1), ?_⟩
    rw [frobDiff_eq_pow_sub, hsplit, orthog_add_pow hXY hYX Fintype.card_pos, hYq,
      add_sub_add_right_eq_sub, hXq]

private theorem elemMat_02_mul_odd_eq_zero {F : Type*} [CommRing F] {D : UT 3 F}
    (hD : D ∈ ut3GradingB F 1) :
    elemMat F 0 2 (by decide) * D = 0 ∧ D * elemMat F 0 2 (by decide) = 0 := by
  obtain ⟨u, v, rfl⟩ := mem_ut3GradingB_one_iff.mp hD
  refine ⟨?_, ?_⟩ <;>
    (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Matrix.single])

/-- The triple odd product $z_0 z_1 z_2$ belongs to `superId F (ut3GradingB F)`. -/
theorem zzz_mem_superId_ut3B (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
      NonUnitalFreeAlgebra.of (.z 2) ∈ superId F (ut3GradingB F) := by
  intro v hv
  obtain ⟨u₀, v₀, h₀⟩ := mem_ut3GradingB_one_iff.mp (hv.2 0)
  obtain ⟨u₁, v₁, h₁⟩ := mem_ut3GradingB_one_iff.mp (hv.2 1)
  have hprod01 : v (.z 0) * v (.z 1) = (u₀ * v₁) • elemMat F 0 2 (by decide) := by
    rw [h₀, h₁]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Matrix.single]
  rw [map_mul, map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of,
    NonUnitalFreeAlgebra.eval_of, hprod01, smul_mul_assoc,
    (elemMat_02_mul_odd_eq_zero (hv.2 2)).1, smul_zero]

/-- Every generator in `idealNGen F` is a polynomial superidentity of `(UT 3 F, ut3GradingB F)`. -/
theorem idealNGen_subset_superId (F : Type*) [Field F] [Fintype F] :
    idealNGen F ⊆ superId F (ut3GradingB F) := by
  rintro f (⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, rfl⟩)
  · intro v hv
    obtain ⟨γ, hγ⟩ := eval_omegaSetSuper_ut3B 0 hw₁ hv
    rw [map_mul, NonUnitalFreeAlgebra.eval_of, hγ, mul_smul_comm,
      (elemMat_02_mul_odd_eq_zero (hv.2 0)).2, smul_zero]
  · intro v hv
    obtain ⟨γ, hγ⟩ := eval_omegaSetSuper_ut3B 0 hw₁ hv
    rw [map_mul, NonUnitalFreeAlgebra.eval_of, hγ, smul_mul_assoc,
      (elemMat_02_mul_odd_eq_zero (hv.2 0)).1, smul_zero]
  · intro v hv
    obtain ⟨γ₁, hγ₁⟩ := eval_omegaSetSuper_ut3B 0 hw₁ hv
    obtain ⟨γ₂, hγ₂⟩ := eval_omegaSetSuper_ut3B 1 hw₂ hv
    rw [map_mul, hγ₁, hγ₂, smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]
    simp

/-- `idealN F` is contained in `superId F (ut3GradingB F)`. -/
theorem idealN_le_superId (F : Type*) [Field F] [Fintype F] :
    idealN F ≤ superId F (ut3GradingB F) :=
  (t2IdealSpan_le_iff (isT2Ideal_superId (isSuperGrading_ut3GradingB F))).mpr
    (idealNGen_subset_superId F)

/-- Every generator in `ut3BGen F` is a polynomial superidentity of `(UT 3 F, ut3GradingB F)`. -/
theorem ut3BGen_subset_superId (F : Type*) [Field F] [Fintype F] :
    ut3BGen F ⊆ superId F (ut3GradingB F) := by
  rintro f (hzzz | hN)
  · rw [Set.mem_singleton_iff.mp hzzz]; exact zzz_mem_superId_ut3B F
  · exact idealNGen_subset_superId F hN

/-- `idealQ F` is contained in `superId F (ut3GradingB F)`. -/
theorem idealQ_le_superId (F : Type*) [Field F] [Fintype F] :
    idealQ F ≤ superId F (ut3GradingB F) :=
  (t2IdealSpan_le_iff (isT2Ideal_superId (isSuperGrading_ut3GradingB F))).mpr
    (ut3BGen_subset_superId F)

private theorem omega0_lie_mem_super (F : Type*) [Field F] [Fintype F] :
    lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∈
      omegaSetSuper F 0 :=
  ⟨lieBracket (NonUnitalFreeAlgebra.of 0) (NonUnitalFreeAlgebra.of 1),
    by rw [omegaSet_zero]; exact Set.mem_insert _ _, by simp⟩

private theorem omega0_frob_mem_super (F : Type*) [Field F] [Fintype F] :
    frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) ∈ omegaSetSuper F 0 :=
  ⟨frobDiff F (NonUnitalFreeAlgebra.of 1),
    by rw [omegaSet_zero]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩

/-- For any odd `z ∈ freeSuperGrading F 1` and even `u, v ∈ freeSuperGrading F 0`,
`z * lieBracket u v ∈ idealN F`. -/
theorem odd_mul_lieBracket_mem_idealN {F : Type*} [Field F] [Fintype F]
    {z u v : NonUnitalFreeAlgebra F SuperVar}
    (hz : z ∈ freeSuperGrading F 1) (hu : u ∈ freeSuperGrading F 0)
    (hv : v ∈ freeSuperGrading F 0) :
    z * lieBracket u v ∈ idealN F := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y 0 => u | .y (_ + 1) => v | .z _ => z
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun i ↦ by cases i with | zero => exact hu | succ _ => exact hv, fun _ ↦ hz⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) *
      lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∈ idealN F :=
    subset_t2IdealSpan _ (Or.inl ⟨_, omega0_lie_mem_super F, rfl⟩)
  simpa [σ] using (isT2Ideal_idealN F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ)
    _ hgen

/-- For any odd `z ∈ freeSuperGrading F 1` and even `u ∈ freeSuperGrading F 0`,
`z * frobDiff F u ∈ idealN F`. -/
theorem odd_mul_frobDiff_mem_idealN {F : Type*} [Field F] [Fintype F]
    {z u : NonUnitalFreeAlgebra F SuperVar}
    (hz : z ∈ freeSuperGrading F 1) (hu : u ∈ freeSuperGrading F 0) :
    z * frobDiff F u ∈ idealN F := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y _ => u | .z _ => z
  have hσ : IsSuperValuation (freeSuperGrading F) σ := ⟨fun _ ↦ hu, fun _ ↦ hz⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) *
      frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) ∈ idealN F :=
    subset_t2IdealSpan _ (Or.inl ⟨_, omega0_frob_mem_super F, rfl⟩)
  simpa [σ] using (isT2Ideal_idealN F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ)
    _ hgen

/-- Every variable commutator in `NonUnitalFreeAlgebra R X` can be written as `lieBracket a b`. -/
theorem IsVarCommutator.exists_lieBracket {R X : Type*} [CommRing R]
    {p : NonUnitalFreeAlgebra R X} (hp : IsVarCommutator R p) :
    ∃ a b : NonUnitalFreeAlgebra R X, p = lieBracket a b := by
  obtain ⟨l, hl, rfl⟩ := hp
  rcases hrev : l.reverse with _ | ⟨x, rev₀⟩
  · have : l = [] := List.reverse_eq_nil_iff.mp hrev; simp [this] at hl
  · have hl_eq : l = rev₀.reverse ++ [x] := by simpa using congrArg List.reverse hrev
    have hne : rev₀.reverse ≠ [] := fun h ↦ by simp [hl_eq, h] at hl
    exact ⟨varCommutator R rev₀.reverse, NonUnitalFreeAlgebra.of x, by
      rw [hl_eq, varCommutator_append_singleton R hne x, ← lieBracket_def]⟩

/-- For any `p` satisfying `IsVarCommutator F p` in $F\langle Y\rangle$ and odd
`z ∈ freeSuperGrading F 1`, `z * embedY F p ∈ idealN F`. -/
theorem IsVarCommutator.odd_mul_embedY_mem_idealN {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsVarCommutator F p)
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    z * embedY F p ∈ idealN F := by
  obtain ⟨a, b, rfl⟩ := hp.exists_lieBracket
  rw [map_lieBracket]
  exact odd_mul_lieBracket_mem_idealN hz
    (embedY_mem_freeSuperGrading_zero F a) (embedY_mem_freeSuperGrading_zero F b)

private theorem odd_mul_embedY_mem_idealN_of_mem_span {F : Type*} [Field F] [Fintype F]
    {h : NonUnitalFreeAlgebra F ℕ}
    (hh : h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q})
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    z * embedY F h ∈ idealN F := by
  induction hh using Submodule.span_induction with
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, mul_add]; exact (idealN F).add_mem iha ihb
  | smul r a _ iha => rw [map_smul, mul_smul_comm]; exact (idealN F).smul_mem r iha
  | mem p hp => exact hp.odd_mul_embedY_mem_idealN hz

private theorem iterCommutatorSeq_eq_or_lie {A : Type*} [NonUnitalRing A]
    (u₀ : A) (ls : List (A × ℕ)) :
    ((ls.map Prod.snd).sum = 0 ∧ iterCommutatorSeq u₀ ls = u₀) ∨
      (∃ a b : A, iterCommutatorSeq u₀ ls = lieBracket a b) := by
  induction ls using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | append_singleton init p ih =>
    rw [iterCommutatorSeq_append, iterCommutatorSeq_cons, iterCommutatorSeq_nil]
    rcases p with ⟨v, _ | k⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, iterCommutator_zero]
      exact ih
    · exact Or.inr ⟨iterCommutator (iterCommutatorSeq u₀ init) v k, v, rfl⟩

private theorem isOrderedQComm_lie_or_frob {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p) :
    (∃ a b : NonUnitalFreeAlgebra F ℕ, p = lieBracket a b) ∨
      (∃ a : NonUnitalFreeAlgebra F ℕ, p = frobDiff F a) := by
  rw [isOrderedQCommutator_def] at hp
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, _, _, _, _, _, _, hs₂, _, _, rfl⟩ |
      ⟨l₁, lt, _, _, _, rfl⟩
  · rw [qCommTypeI_def]
    rcases iterCommutatorSeq_eq_or_lie (NonUnitalFreeAlgebra.of (R := F) j₁)
        ((NonUnitalFreeAlgebra.of j₂, s₂) :: (NonUnitalFreeAlgebra.of j₁, s₁ - 1) ::
          (js.zip ss).map fun q ↦ (NonUnitalFreeAlgebra.of q.1, q.2)) with ⟨hsum, _⟩ | hlie
    · simp only [List.map_cons, List.sum_cons] at hsum; omega
    · exact Or.inl hlie
  · rw [qCommTypeII_def]
    rcases iterCommutatorSeq_eq_or_lie (frobDiff F (NonUnitalFreeAlgebra.of l₁))
        (lt.map fun q ↦ (NonUnitalFreeAlgebra.of (R := F) q.1, q.2)) with ⟨_, heq⟩ | hlie
    · exact Or.inr ⟨NonUnitalFreeAlgebra.of l₁, heq⟩
    · exact Or.inl hlie

/-- For any ordered $q$-commutator `p` in $F\langle Y\rangle$ and odd `z ∈ freeSuperGrading F 1`,
`z * embedY F p ∈ idealN F`. -/
theorem IsOrderedQCommutator.odd_mul_embedY_mem_idealN {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p)
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    z * embedY F p ∈ idealN F := by
  rcases isOrderedQComm_lie_or_frob hp with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · rw [map_lieBracket]
    exact odd_mul_lieBracket_mem_idealN hz
      (embedY_mem_freeSuperGrading_zero F a) (embedY_mem_freeSuperGrading_zero F b)
  · rw [map_frobDiff]
    exact odd_mul_frobDiff_mem_idealN hz (embedY_mem_freeSuperGrading_zero F a)

/-- For any ordinary polynomial identity `f` of `UT 2 F` in `tIdealSpanNU F (ut2OrdinaryGen F)`,
`embedY F f ∈ idealM F` (and hence in `idealN F` and `idealQ F`). -/
theorem embedY_mem_idealM_of_mem_tIdealSpanNU {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F ℕ} (hf : f ∈ tIdealSpanNU F (ut2OrdinaryGen F)) :
    embedY F f ∈ idealM F := by
  let I : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    (idealM F).comap
      ({ toFun := embedY F
         map_add' := map_add (embedY F)
         map_smul' := fun r x ↦ by simp } :
        NonUnitalFreeAlgebra F ℕ →ₗ[F] NonUnitalFreeAlgebra F SuperVar)
  have hI_ord : IsOrdinaryTIdeal F I := by
    refine ⟨fun g u hu ↦ ?_, fun u hu g ↦ ?_, fun φ u hu ↦ ?_⟩
    · change embedY F (g * u) ∈ idealM F
      rw [map_mul]; exact (isT2Ideal_idealM F).1 _ _ hu
    · change embedY F (u * g) ∈ idealM F
      rw [map_mul]; exact (isT2Ideal_idealM F).2.1 _ hu _
    · change embedY F (φ u) ∈ idealM F
      let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
        match x with | .y i => embedY F (φ (NonUnitalFreeAlgebra.of i)) | .z _ => 0
      have hσ : IsSuperValuation (freeSuperGrading F) σ :=
        ⟨fun i ↦ embedY_mem_freeSuperGrading_zero F _, fun _ ↦ (freeSuperGrading F 1).zero_mem⟩
      have hcomp : (NonUnitalFreeAlgebra.eval σ).comp (embedY F) = (embedY F).comp φ := by
        ext i; simp [σ]
      have hval := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ)
        (embedY F u) hu
      have heq : (NonUnitalFreeAlgebra.eval σ) (embedY F u) = embedY F (φ u) :=
        DFunLike.congr_fun hcomp u
      rwa [heq] at hval
  have hgen : ut2OrdinaryGen F ⊆ I := by
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    change embedY F (w₁ * w₂) ∈ idealM F
    rw [map_mul]
    exact subset_t2IdealSpan _ (Or.inr ⟨embedY F w₁, ⟨w₁, hw₁, rfl⟩,
      embedY F w₂, ⟨w₂, hw₂, rfl⟩, rfl⟩)
  exact ((tIdealSpanNU_le_iff hI_ord).mpr hgen) hf

end IdealsNAndQ

/-! ### 3. Degree-1 commutator reduction modulo $N$: counterexample and sharp repair -/

section DegreeOneReductionModN

/-- The $Z$-degree-$1$ commutator `[y_1, y_0, z_0]` belongs to `idealN F`. -/
theorem varCommutator_y1_y0_z0_mem_idealN (F : Type*) [Field F] [Fintype F] :
    varCommutator F [.y 1, .y 0, .z 0] ∈ idealN F := by
  have heq : varCommutator F [SuperVar.y 1, .y 0, .z 0] =
      lieBracket (NonUnitalFreeAlgebra.of (.y 1)) (NonUnitalFreeAlgebra.of (.y 0)) *
        NonUnitalFreeAlgebra.of (.z 0) -
      NonUnitalFreeAlgebra.of (.z 0) *
        lieBracket (NonUnitalFreeAlgebra.of (.y 1)) (NonUnitalFreeAlgebra.of (.y 0)) := by
    simp [varCommutator_def, lieBracket_def]
  rw [heq]
  exact (idealN F).sub_mem
    (idealM_le_idealN F (lieBracket_mul_odd_mem_idealM
      (of_y_mem_freeSuperGrading_zero F 1) (of_y_mem_freeSuperGrading_zero F 0)
      (of_z_mem_freeSuperGrading_one F 0)))
    (odd_mul_lieBracket_mem_idealN (of_z_mem_freeSuperGrading_one F 0)
      (of_y_mem_freeSuperGrading_zero F 1) (of_y_mem_freeSuperGrading_zero F 0))

/-- **Counterexample to the $\pm 1$ sign claim for $Z$-degree-$1$ commutators modulo $N$**:
over any finite field `F`, for the $Z$-degree-$1$ commutator `varCommutator F [.y 1, .y 0, .z 0]`,
no sign `ε ∈ {1, -1}`, indices `j, m : ℕ`, exponents `ss : List ℕ`, and `g` in the `F`-span of
products of at least two variable commutators make
`varCommutator F [.y 1, .y 0, .z 0] - (ε • zYIterComm F j ((List.range m).zip ss) + g)` a
superidentity of `(UT 3 F, ut3GradingB F)` (nor an element of `idealN F`). -/
theorem not_pm_zYIterComm_mod_idealN {F : Type*} [Field F] [Fintype F]
    {ε : F} (hε : ε ∈ ({1, -1} : Set F)) (j m : ℕ) {ss : List ℕ}
    (_hss_len : ss.length = m) (_hss_lt : ∀ s ∈ ss, s < Fintype.card F)
    {g : NonUnitalFreeAlgebra F SuperVar}
    (hg : g ∈ Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧ q = neProd cs}) :
    varCommutator F [.y 1, .y 0, .z 0] -
        (ε • zYIterComm F j ((List.range m).zip ss) + g) ∉
      superId F (ut3GradingB F) ∧
    varCommutator F [.y 1, .y 0, .z 0] -
        (ε • zYIterComm F j ((List.range m).zip ss) + g) ∉
      idealN F := by
  suffices hnot_id : varCommutator F [.y 1, .y 0, .z 0] -
      (ε • zYIterComm F j ((List.range m).zip ss) + g) ∉ superId F (ut3GradingB F) from
    ⟨hnot_id, fun hN ↦ hnot_id (idealN_le_superId F hN)⟩
  let v : SuperVar → UT 3 F := fun x ↦
    match x with
    | .y _ => elemMat F 1 1 le_rfl
    | .z k => if k = j then elemMat F 0 1 (by decide) else 0
  have hv : IsSuperValuation (ut3GradingB F) v :=
    ⟨fun _ ↦ mem_ut3GradingB_zero_iff.mpr ⟨0, 1, 0, 0, by simp [v]⟩,
      fun k ↦ by
        dsimp [v]; split_ifs
        · exact mem_ut3GradingB_one_iff.mpr ⟨1, 0, by simp⟩
        · exact (ut3GradingB F 1).zero_mem⟩
  have hsubalg : ∀ u : NonUnitalFreeAlgebra F SuperVar,
      ∃ a b : F, NonUnitalFreeAlgebra.eval v u =
        a • elemMat F 1 1 le_rfl + b • elemMat F 0 1 (by decide) := by
    let S : NonUnitalSubalgebra F (UT 3 F) :=
      { carrier := {M | ∃ a b : F, M = a • elemMat F 1 1 le_rfl + b • elemMat F 0 1 (by decide)}
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ + a₂, b₁ + b₂, by
          rw [h₁, h₂, add_smul, add_smul]; abel⟩
        smul_mem' := fun r _ ⟨a, b, h⟩ ↦ ⟨r * a, r * b, by
          rw [h, smul_add, smul_smul, smul_smul]⟩
        mul_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ * a₂, b₁ * a₂, by
          rw [h₁, h₂]
          ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Matrix.single]⟩ }
    intro u
    induction u using MonoidAlgebra.induction_linear with
    | zero => exact S.zero_mem
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | single w r =>
      rw [NonUnitalFreeAlgebra.eval_single]
      refine S.smul_mem r ?_
      induction w using FreeSemigroup.recOnMul with
      | ih1 x =>
        rw [FreeSemigroup.lift_of]
        cases x with
        | y _ => exact ⟨1, 0, by simp [v]⟩
        | z k =>
          dsimp [v]; split_ifs
          · exact ⟨0, 1, by simp⟩
          · exact ⟨0, 0, by simp⟩
      | ih2 x w' _ ih =>
        rw [map_mul, FreeSemigroup.lift_of]
        have hx : v x ∈ S := by
          cases x with
          | y _ => exact ⟨1, 0, by simp [v]⟩
          | z k =>
            dsimp [v]; split_ifs
            · exact ⟨0, 1, by simp⟩
            · exact ⟨0, 0, by simp⟩
        exact S.mul_mem hx ih
  have hcomm_e01 : ∀ {c : NonUnitalFreeAlgebra F SuperVar}, IsVarCommutator F c →
      ∃ β : F, NonUnitalFreeAlgebra.eval v c = β • elemMat F 0 1 (by decide) := by
    intro c hc
    obtain ⟨u₁, u₂, rfl⟩ := hc.exists_lieBracket
    obtain ⟨a₁, b₁, h₁⟩ := hsubalg u₁
    obtain ⟨a₂, b₂, h₂⟩ := hsubalg u₂
    refine ⟨b₁ * a₂ - b₂ * a₁, ?_⟩
    rw [map_lieBracket, h₁, h₂, lieBracket_def]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Matrix.single]; ring
  have hg_zero : NonUnitalFreeAlgebra.eval v g = 0 := by
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
    | mem q hq =>
      obtain ⟨cs, hlen, hcs, rfl⟩ := hq
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · obtain ⟨β₁, hβ₁⟩ := hcomm_e01 (hcs c₁ List.mem_cons_self)
        obtain ⟨β₂, hβ₂⟩ := hcomm_e01 (hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h12 : NonUnitalFreeAlgebra.eval v (c₁ * c₂) = 0 := by
          rw [map_mul, hβ₁, hβ₂, smul_mul_assoc, mul_smul_comm, elemMat_mul_elemMat]; simp
        cases rest with
        | nil => simpa [neProd_cons_cons] using h12
        | cons c₃ tl =>
          have hsplit : c₁ :: c₂ :: c₃ :: tl = [c₁, c₂] ++ (c₃ :: tl) := rfl
          rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), map_mul, neProd_cons_cons,
            neProd_singleton, h12, zero_mul]
  have hzy_eval : NonUnitalFreeAlgebra.eval v (zYIterComm F j ((List.range m).zip ss)) =
      elemMat F 0 1 (by decide) := by
    have hiter : ∀ s : ℕ,
        iterCommutator (elemMat F (0 : Fin 3) 1 (by decide)) (elemMat F 1 1 le_rfl) s =
          elemMat F 0 1 (by decide) := by
      intro s; induction s with
      | zero => rfl
      | succ s ih =>
        rw [iterCommutator_succ, ih, lieBracket_def, elemMat_mul_elemMat, elemMat_mul_elemMat]
        simp
    have hseq : ∀ ys : List (ℕ × ℕ),
        NonUnitalFreeAlgebra.eval v (zYIterComm F j ys) = elemMat F 0 1 (by decide) := by
      intro ys; rw [zYIterComm_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.eval_of]
      have hvz : v (.z j) = elemMat F 0 1 (by decide) := by simp [v]
      rw [hvz]
      induction ys with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, iterCommutatorSeq_cons, NonUnitalFreeAlgebra.eval_of, v,
          hiter hd.2, ih]
    exact hseq _
  have hp_zero : NonUnitalFreeAlgebra.eval v (varCommutator F [.y 1, .y 0, .z 0]) = 0 :=
    idealN_le_superId F (varCommutator_y1_y0_z0_mem_idealN F) v hv
  intro hid
  have heval := hid v hv
  rw [map_sub, map_add, map_smul, hp_zero, hzy_eval, hg_zero, add_zero, zero_sub] at heval
  have h01 := congrArg (fun M : UT 3 F ↦ M.1 0 1) heval
  simp only [Subalgebra.coe_neg, SetLike.val_smul, coe_elemMat, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one, ZeroMemClass.coe_zero,
    Matrix.zero_apply, neg_eq_zero] at h01
  rcases hε with rfl | rfl
  · exact one_ne_zero h01
  · exact neg_ne_zero.mpr one_ne_zero h01

/-- Concrete `ZMod 2` specialization of `not_pm_zYIterComm_mod_idealN`. -/
theorem not_pm_zYIterComm_mod_idealN_zmod2 (j m : ℕ) {ss : List ℕ}
    (hss_len : ss.length = m) (hss_lt : ∀ s ∈ ss, s < Fintype.card (ZMod 2))
    {g : NonUnitalFreeAlgebra (ZMod 2) SuperVar}
    (hg : g ∈ Submodule.span (ZMod 2)
      {q : NonUnitalFreeAlgebra (ZMod 2) SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra (ZMod 2) SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator (ZMod 2) c) ∧ q = neProd cs}) :
    varCommutator (ZMod 2) [.y 1, .y 0, .z 0] -
        (zYIterComm (ZMod 2) j ((List.range m).zip ss) + g) ∉
      idealN (ZMod 2) := by
  simpa using (not_pm_zYIterComm_mod_idealN (F := ZMod 2) (Or.inl rfl) j m hss_len hss_lt hg).2

private def densifyPairs (is ss : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun k ↦
    match (is.zip ss).find? (fun p ↦ p.1 == k) with
    | some p => p.2
    | none => 0

private theorem densifyPairs_length (is ss : List ℕ) (m : ℕ) :
    (densifyPairs is ss m).length = m := by simp [densifyPairs]

private theorem densifyPairs_lt {q : ℕ} (hq : 0 < q) (is ss : List ℕ)
    (hlt : ∀ s ∈ ss, s < q) (m : ℕ) :
    ∀ s ∈ densifyPairs is ss m, s < q := by
  intro s hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  cases hfind : (is.zip ss).find? (fun p ↦ p.1 == k) with
  | none => exact hq
  | some p => exact hlt p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).2

private theorem find?_zip_of_notMem {is ss : List ℕ} {k : ℕ} (hk : k ∉ is) :
    (is.zip ss).find? (fun p ↦ p.1 == k) = none := by
  rw [List.find?_eq_none]
  intro p hp
  have h1 : p.1 ∈ is := (List.of_mem_zip hp).1
  simp only [beq_iff_eq]; exact fun h ↦ hk (h ▸ h1)

private theorem zYIterComm_densify {F : Type*} [CommRing F] (j : ℕ)
    {is ss : List ℕ} (hlen : is.length = ss.length) (hsort : is.SortedLT) {m : ℕ}
    (hm : ∀ i ∈ is, i < m) :
    zYIterComm F j ((List.range m).zip (densifyPairs is ss m)) =
      zYIterComm F j (is.zip ss) := by
  have haux : ∀ (as bs : List ℕ) (ts : List ℕ),
      as.Pairwise (· < ·) → bs.Pairwise (· < ·) → bs.length = ts.length →
      (∀ i ∈ bs, i ∈ as) →
      (as.map fun k ↦ (k, match (bs.zip ts).find? (fun p ↦ p.1 == k) with
        | some p => p.2 | none => 0)).filter (fun p ↦ decide (1 ≤ p.2)) =
      (bs.zip ts).filter (fun p ↦ decide (1 ≤ p.2)) := by
    intro as
    induction as with
    | nil =>
      intro bs ts _ _ _ hmem
      cases bs with
      | nil => rfl
      | cons b _ => exact False.elim (List.not_mem_nil (hmem b List.mem_cons_self))
    | cons a as' ih =>
      intro bs ts has hbs hblen hmem
      obtain ⟨ha_lt, has'⟩ := List.pairwise_cons.mp has
      cases bs with
      | nil =>
        simp [List.zip_nil_left, List.find?_nil]
      | cons b bs' =>
        cases ts with
        | nil => simp at hblen
        | cons t ts' =>
          obtain ⟨hb_lt, hbs'⟩ := List.pairwise_cons.mp hbs
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hblen
          rcases List.mem_cons.mp (hmem b List.mem_cons_self) with rfl | hb_as'
          · have hnot : ∀ i ∈ bs', i ∈ as' := fun i hi ↦ by
              rcases List.mem_cons.mp (hmem i (List.mem_cons_of_mem _ hi)) with rfl | hi'
              · exact absurd (hb_lt i hi) (lt_irrefl _)
              · exact hi'
            have hcong : as'.map (fun k ↦ (k, match ((b :: bs').zip (t :: ts')).find?
                  (fun p ↦ p.1 == k) with | some p => p.2 | none => 0)) =
                as'.map (fun k ↦ (k, match (bs'.zip ts').find?
                  (fun p ↦ p.1 == k) with | some p => p.2 | none => 0)) := by
              refine List.map_congr_left fun k hk ↦ ?_
              have hne : b ≠ k := (ha_lt k hk).ne
              have hfind : ((b :: bs').zip (t :: ts')).find? (fun p ↦ p.1 == k) =
                  (bs'.zip ts').find? (fun p ↦ p.1 == k) := by
                rw [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
              rw [hfind]
            rw [List.map_cons, hcong]
            have hhead : ((b :: bs').zip (t :: ts')).find? (fun p ↦ p.1 == b) = some (b, t) := by
              rw [List.zip_cons_cons, List.find?_cons]; simp
            rw [hhead, List.filter_cons, List.zip_cons_cons, List.filter_cons,
              ih bs' ts' has' hbs' hblen hnot]
          · have ha_lt_b : a < b := ha_lt b hb_as'
            have ha_not : a ∉ b :: bs' := fun h ↦ by
              rcases List.mem_cons.mp h with rfl | h'
              · exact lt_irrefl _ ha_lt_b
              · exact lt_asymm ha_lt_b (hb_lt a h')
            have hsub' : ∀ i ∈ b :: bs', i ∈ as' := fun i hi ↦ by
              rcases List.mem_cons.mp (hmem i hi) with rfl | hi'
              · exact absurd hi ha_not
              · exact hi'
            rw [List.map_cons, find?_zip_of_notMem ha_not, List.filter_cons]
            simpa using ih (b :: bs') (t :: ts') has' hbs (by simp [hblen]) hsub'
  have hzip_dens : (List.range m).zip (densifyPairs is ss m) =
      (List.range m).map fun k ↦ (k, match (is.zip ss).find? (fun p ↦ p.1 == k) with
        | some p => p.2 | none => 0) := by
    apply List.ext_getElem (by simp [densifyPairs])
    intro idx _ _; simp [densifyPairs]
  rw [← zYIterComm_filter_pos, ← zYIterComm_filter_pos F j (is.zip ss), hzip_dens]
  congr 1
  exact haux (List.range m) is ss List.pairwise_lt_range hsort.pairwise hlen
    fun i hi ↦ List.mem_range.mpr (hm i hi)

/-- For every commutator `varCommutator F l` (`2 ≤ l.length`) of $Z$-degree `1` containing `.z j`,
there exist `α ∈ {0, 1, -1}`, `m ≥ 1`, exponents `ss : List ℕ` (`ss.length = m`,
`∀ s ∈ ss, s < |F|`), and `g` in the `F`-span of products of at least two ordered variable
commutators (all nonzero words of $Z$-degree `1`) such that
`varCommutator F l - (α • zYIterComm F j ((List.range m).zip ss) + g) ∈ idealN F`. -/
theorem varCommutator_zDeg_one_mod_idealN {F : Type*} [Field F] [Fintype F]
    {l : List SuperVar} (hl : 2 ≤ l.length) (j : ℕ)
    (hz : l.countP SuperVar.isZ = 1) (hj : SuperVar.z j ∈ l) :
    ∃ (α : F) (m : ℕ) (ss : List ℕ) (g : NonUnitalFreeAlgebra F SuperVar),
      α ∈ ({0, 1, -1} : Set F) ∧
      1 ≤ m ∧
      ss.length = m ∧
      (∀ s ∈ ss, s < Fintype.card F) ∧
      g ∈ Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs} ∧
      (∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      varCommutator F l - (α • zYIterComm F j ((List.range m).zip ss) + g) ∈ idealN F := by
  obtain ⟨α, ys, h, g, hα, hsort, hpos, _, hh, hg, hdeg, hmodM⟩ :=
    varCommutator_zDeg_one_mod_idealM (F := F) hl j hz hj
  obtain ⟨ss₀, hss₀_len, hss₀_bnd, hredQ⟩ := zYIterComm_mod_idealM_nat (F := F) j hsort hpos
  obtain ⟨err, herr_span, uM, huM, hdiff_eq⟩ := Submodule.mem_sup.mp hredQ
  have herr_N : err ∈ idealN F := by
    clear hdiff_eq
    induction herr_span using Submodule.span_induction with
    | zero => exact (idealN F).zero_mem
    | add a b _ _ ha hb => exact (idealN F).add_mem ha hb
    | smul c a _ ha => exact (idealN F).smul_mem c ha
    | mem q hq =>
      obtain ⟨ts, p, _, _, hp, rfl⟩ := hq
      exact hp.odd_mul_embedY_mem_idealN (zYIterComm_mem_freeSuperGrading_one F j _)
  have hzy_diff_N : zYIterComm F j ys - zYIterComm F j ((ys.map Prod.fst).zip ss₀) ∈ idealN F := by
    rw [← hdiff_eq]; exact (idealN F).add_mem herr_N (idealM_le_idealN F huM)
  have hzh_N : NonUnitalFreeAlgebra.of (.z j) * embedY F h ∈ idealN F :=
    odd_mul_embedY_mem_idealN_of_mem_span hh (of_z_mem_freeSuperGrading_one F j)
  let m := max 1 ((ys.map Prod.fst).foldr (fun x acc ↦ max (x + 1) acc) 0)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_gt : ∀ i ∈ ys.map Prod.fst, i < m := by
    have hfold : ∀ (ls : List ℕ), ∀ i ∈ ls, i < ls.foldr (fun x acc ↦ max (x + 1) acc) 0 := by
      intro ls; induction ls with
      | nil => intro _ hi; cases hi
      | cons a tl ih =>
        intro i hi; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hi with rfl | hi'
        · omega
        · have := ih i hi'; omega
    intro i hi; exact lt_of_lt_of_le (hfold _ i hi) (le_max_right _ _)
  let ss := densifyPairs (ys.map Prod.fst) ss₀ m
  have hss_lt : ∀ s ∈ ss, s < Fintype.card F :=
    densifyPairs_lt (Fintype.card_pos (α := F)) _ _ (fun s hs ↦ (hss₀_bnd s hs).2) m
  have hzy_eq : zYIterComm F j ((List.range m).zip ss) =
      zYIterComm F j ((ys.map Prod.fst).zip ss₀) :=
    zYIterComm_densify j (by simp [hss₀_len]) hsort hm_gt
  refine ⟨α, m, ss, g, hα, hm1, densifyPairs_length _ _ m, hss_lt, hg, hdeg, ?_⟩
  rw [hzy_eq]
  have hid : varCommutator F l - (α • zYIterComm F j ((ys.map Prod.fst).zip ss₀) + g) =
      (varCommutator F l - (α • zYIterComm F j ys + NonUnitalFreeAlgebra.of (.z j) * embedY F h +
        g)) + NonUnitalFreeAlgebra.of (.z j) * embedY F h +
      α • (zYIterComm F j ys - zYIterComm F j ((ys.map Prod.fst).zip ss₀)) := by
    rw [smul_sub]; abel
  rw [hid]
  exact (idealN F).add_mem ((idealN F).add_mem (idealM_le_idealN F hmodM) hzh_N)
    ((idealN F).smul_mem α hzy_diff_N)

/-- Wrapper of `varCommutator_zDeg_one_mod_idealN` for `p` satisfying `IsVarCommutator F p` of
$Z$-degree `1`. -/
theorem isVarCommutator_zDeg_one_mod_idealN {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F SuperVar} (j : ℕ)
    (hz : ∃ l : List SuperVar, 2 ≤ l.length ∧ p = varCommutator F l ∧
      l.countP SuperVar.isZ = 1 ∧ SuperVar.z j ∈ l) :
    ∃ (α : F) (m : ℕ) (ss : List ℕ) (g : NonUnitalFreeAlgebra F SuperVar),
      α ∈ ({0, 1, -1} : Set F) ∧ 1 ≤ m ∧ ss.length = m ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
      g ∈ Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs} ∧
      (∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      p - (α • zYIterComm F j ((List.range m).zip ss) + g) ∈ idealN F := by
  obtain ⟨l, hl, rfl, hcnt, hj⟩ := hz
  exact varCommutator_zDeg_one_mod_idealN hl j hcnt hj

end DegreeOneReductionModN

/-! ### 4. Commutator products modulo $Q$ and $Z$-degree homogeneity helpers -/

section CommutatorProductsModQ

/-- If `u` and `v` are homogeneous in `zDegSemigroup` of degrees `du` and `dv`, then every nonzero
word of `u * v` has `zDegSemigroup` equal to `du + dv`. -/
theorem coeff_mul_zDeg {F : Type*} [CommRing F]
    {u v : NonUnitalFreeAlgebra F SuperVar} {du dv : ℕ}
    (hu : ∀ w, u.coeff w ≠ 0 → zDegSemigroup w = du)
    (hv : ∀ w, v.coeff w ≠ 0 → zDegSemigroup w = dv)
    {w : FreeSemigroup SuperVar} (hw : (u * v).coeff w ≠ 0) :
    zDegSemigroup w = du + dv := by
  classical
  have hsum : ∀ f : NonUnitalFreeAlgebra F SuperVar,
      f = ∑ x ∈ f.coeff.support, MonoidAlgebra.single x (f.coeff x) := fun f ↦ by
    ext x; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x ∈ f.coeff.support
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [MonoidAlgebra.coeff_single, hyx])
        (fun h ↦ absurd hx h)]; simp
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [MonoidAlgebra.coeff_single, hyx]]
      exact Finsupp.notMem_support_iff.mp hx
  have hprod : u * v = ∑ w₁ ∈ u.coeff.support, ∑ w₂ ∈ v.coeff.support,
      MonoidAlgebra.single (w₁ * w₂) (u.coeff w₁ * v.coeff w₂) := by
    conv_lhs => rw [hsum u, hsum v]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ ↦ MonoidAlgebra.single_mul_single w₁ w₂ _ _
  rw [hprod, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w₁, hw₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
  obtain ⟨w₂, hw₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
  by_cases h12 : w₁ * w₂ = w
  · subst h12
    rw [zDegSemigroup_mul, hu w₁ (Finsupp.mem_support_iff.mp hw₁),
      hv w₂ (Finsupp.mem_support_iff.mp hw₂)]
  · simp [h12] at h2

/-- Every nonzero word of `neProd (ls.map (varCommutator F))` has `zDegSemigroup` equal to
`ls.flatten.countP SuperVar.isZ`. -/
theorem coeff_neProd_varComm_zDeg {F : Type*} [CommRing F]
    (ls : List (List SuperVar)) {w : FreeSemigroup SuperVar}
    (hw : (neProd (ls.map (varCommutator F))).coeff w ≠ 0) :
    zDegSemigroup w = ls.flatten.countP SuperVar.isZ := by
  induction ls generalizing w with
  | nil => simp at hw
  | cons l₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, neProd_singleton, List.flatten_cons,
        List.flatten_nil, List.append_nil] at hw ⊢
      exact zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw
    | cons l₂ tl =>
      rw [List.map_cons, List.map_cons, neProd_cons_cons, ← List.map_cons] at hw
      rw [List.flatten_cons, List.countP_append]
      exact coeff_mul_zDeg (fun _ h ↦ zDegSemigroup_eq_of_coeff_varCommutator_ne_zero h)
        (fun _ h ↦ ih h) hw

private theorem varCommutator_mem_freeSuperGrading {F : Type*} [CommRing F] (l : List SuperVar) :
    varCommutator F l ∈ freeSuperGrading F (l.countP SuperVar.isZ : ZMod 2) := by
  rw [mem_freeSuperGrading_iff]
  intro w hw
  rw [zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw]

private theorem zDeg_zero_varCommutator_mul_varCommutator_mem_idealN {F : Type*} [Field F]
    [Fintype F] {l₁ l₂ : List SuperVar} (hl₁ : 2 ≤ l₁.length) (hl₂ : 2 ≤ l₂.length)
    (hz₁ : l₁.countP SuperVar.isZ = 0) :
    varCommutator F l₁ * varCommutator F l₂ ∈ idealN F := by
  have h1_embed : ∃ p₁ : NonUnitalFreeAlgebra F ℕ,
      IsVarCommutator F p₁ ∧ varCommutator F l₁ = embedY F p₁ := by
    have hmap : ∃ ys : List ℕ, l₁ = ys.map SuperVar.y := by
      clear hl₁
      induction l₁ with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        cases x with
        | y i =>
          simp only [List.countP_cons, SuperVar.isZ_y, Bool.false_eq_true, ↓reduceIte] at hz₁
          obtain ⟨ys, rfl⟩ := ih hz₁; exact ⟨i :: ys, rfl⟩
        | z _ => simp at hz₁
    obtain ⟨ys, rfl⟩ := hmap
    exact ⟨varCommutator F ys, ⟨ys, by simpa using hl₁, rfl⟩,
      by rw [embedY_def, rename_varCommutator]⟩
  obtain ⟨p₁, hp₁, hp₁_eq⟩ := h1_embed
  rcases hrev : l₂.reverse with _ | ⟨x, rev₀⟩
  · have : l₂ = [] := List.reverse_eq_nil_iff.mp hrev; simp [this] at hl₂
  · have hl₂_eq : l₂ = rev₀.reverse ++ [x] := by simpa using congrArg List.reverse hrev
    have hne : rev₀.reverse ≠ [] := fun h ↦ by simp [hl₂_eq, h] at hl₂
    rw [hp₁_eq, hl₂_eq, varCommutator_append_singleton F hne x, ← lieBracket_def]
    rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1)
        ((rev₀.reverse.countP SuperVar.isZ : ℕ) : ZMod 2) with hu0 | hu1
    · have hu_even : varCommutator F rev₀.reverse ∈ freeSuperGrading F 0 :=
        hu0 ▸ varCommutator_mem_freeSuperGrading rev₀.reverse
      cases x with
      | y i =>
        obtain ⟨a₁, b₁, rfl⟩ := hp₁.exists_lieBracket
        rw [map_lieBracket]
        exact idealM_le_idealN F (lieBracket_mul_lieBracket_mem_idealM
          (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F b₁)
          hu_even (of_y_mem_freeSuperGrading_zero F i))
      | z k =>
        have hbr_odd : lieBracket (varCommutator F rev₀.reverse)
            (NonUnitalFreeAlgebra.of (.z k)) ∈ freeSuperGrading F 1 := by
          simpa using (isSuperGrading_freeSuperGrading F).lieBracket_mem hu_even
            (of_z_mem_freeSuperGrading_one F k)
        exact idealM_le_idealN F (hp₁.embedY_mul_mem_idealM hbr_odd)
    · have hu_odd : varCommutator F rev₀.reverse ∈ freeSuperGrading F 1 :=
        hu1 ▸ varCommutator_mem_freeSuperGrading rev₀.reverse
      cases x with
      | y i =>
        have hbr_odd : lieBracket (varCommutator F rev₀.reverse)
            (NonUnitalFreeAlgebra.of (.y i)) ∈ freeSuperGrading F 1 := by
          simpa using (isSuperGrading_freeSuperGrading F).lieBracket_mem hu_odd
            (of_y_mem_freeSuperGrading_zero F i)
        exact idealM_le_idealN F (hp₁.embedY_mul_mem_idealM hbr_odd)
      | z k =>
        rw [lieBracket_def, mul_sub, ← mul_assoc, ← mul_assoc]
        exact (idealN F).sub_mem
          ((isT2Ideal_idealN F).2.1 _ (idealM_le_idealN F (hp₁.embedY_mul_mem_idealM hu_odd)) _)
          ((isT2Ideal_idealN F).2.1 _
            (idealM_le_idealN F (hp₁.embedY_mul_mem_idealM (of_z_mem_freeSuperGrading_one F k))) _)

private theorem varCommutator_mul_zDeg_zero_varCommutator_mem_idealN {F : Type*} [Field F]
    [Fintype F] {l₁ l₂ : List SuperVar} (hl₁ : 2 ≤ l₁.length) (hl₂ : 2 ≤ l₂.length)
    (hz₂ : l₂.countP SuperVar.isZ = 0) :
    varCommutator F l₁ * varCommutator F l₂ ∈ idealN F := by
  have h2_embed : ∃ p₂ : NonUnitalFreeAlgebra F ℕ,
      IsVarCommutator F p₂ ∧ varCommutator F l₂ = embedY F p₂ := by
    have hmap : ∃ ys : List ℕ, l₂ = ys.map SuperVar.y := by
      clear hl₂
      induction l₂ with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        cases x with
        | y i =>
          simp only [List.countP_cons, SuperVar.isZ_y, Bool.false_eq_true, ↓reduceIte] at hz₂
          obtain ⟨ys, rfl⟩ := ih hz₂; exact ⟨i :: ys, rfl⟩
        | z _ => simp at hz₂
    obtain ⟨ys, rfl⟩ := hmap
    exact ⟨varCommutator F ys, ⟨ys, by simpa using hl₂, rfl⟩,
      by rw [embedY_def, rename_varCommutator]⟩
  obtain ⟨p₂, hp₂, hp₂_eq⟩ := h2_embed
  rcases hrev : l₁.reverse with _ | ⟨x, rev₀⟩
  · have : l₁ = [] := List.reverse_eq_nil_iff.mp hrev; simp [this] at hl₁
  · have hl₁_eq : l₁ = rev₀.reverse ++ [x] := by simpa using congrArg List.reverse hrev
    have hne : rev₀.reverse ≠ [] := fun h ↦ by simp [hl₁_eq, h] at hl₁
    rw [hp₂_eq, hl₁_eq, varCommutator_append_singleton F hne x, ← lieBracket_def]
    rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1)
        ((rev₀.reverse.countP SuperVar.isZ : ℕ) : ZMod 2) with hu0 | hu1
    · have hu_even : varCommutator F rev₀.reverse ∈ freeSuperGrading F 0 :=
        hu0 ▸ varCommutator_mem_freeSuperGrading rev₀.reverse
      cases x with
      | y i =>
        obtain ⟨a₂, b₂, rfl⟩ := hp₂.exists_lieBracket
        rw [map_lieBracket]
        exact idealM_le_idealN F (lieBracket_mul_lieBracket_mem_idealM
          hu_even (of_y_mem_freeSuperGrading_zero F i)
          (embedY_mem_freeSuperGrading_zero F a₂) (embedY_mem_freeSuperGrading_zero F b₂))
      | z k =>
        have hbr_odd : lieBracket (varCommutator F rev₀.reverse)
            (NonUnitalFreeAlgebra.of (.z k)) ∈ freeSuperGrading F 1 := by
          simpa using (isSuperGrading_freeSuperGrading F).lieBracket_mem hu_even
            (of_z_mem_freeSuperGrading_one F k)
        exact hp₂.odd_mul_embedY_mem_idealN hbr_odd
    · have hu_odd : varCommutator F rev₀.reverse ∈ freeSuperGrading F 1 :=
        hu1 ▸ varCommutator_mem_freeSuperGrading rev₀.reverse
      cases x with
      | y i =>
        have hbr_odd : lieBracket (varCommutator F rev₀.reverse)
            (NonUnitalFreeAlgebra.of (.y i)) ∈ freeSuperGrading F 1 := by
          simpa using (isSuperGrading_freeSuperGrading F).lieBracket_mem hu_odd
            (of_y_mem_freeSuperGrading_zero F i)
        exact hp₂.odd_mul_embedY_mem_idealN hbr_odd
      | z k =>
        rw [lieBracket_def, sub_mul, mul_assoc, mul_assoc]
        exact (idealN F).sub_mem
          ((isT2Ideal_idealN F).1 _ _ (hp₂.odd_mul_embedY_mem_idealN
            (of_z_mem_freeSuperGrading_one F k)))
          ((isT2Ideal_idealN F).1 _ _ (hp₂.odd_mul_embedY_mem_idealN hu_odd))

/-- If `varCommutator F l₁ * varCommutator F l₂ ∉ idealQ F` (`2 ≤ l₁.length`, `2 ≤ l₂.length`),
then both `l₁` and `l₂` have $Z$-degree `1`. -/
theorem zDeg_of_varCommutator_list_mul_notMem_idealQ {F : Type*} [Field F] [Fintype F]
    {l₁ l₂ : List SuperVar} (hl₁ : 2 ≤ l₁.length) (hl₂ : 2 ≤ l₂.length)
    (hnot : varCommutator F l₁ * varCommutator F l₂ ∉ idealQ F) :
    l₁.countP SuperVar.isZ = 1 ∧ l₂.countP SuperVar.isZ = 1 := by
  have hsum_le : l₁.countP SuperVar.isZ + l₂.countP SuperVar.isZ ≤ 2 := by
    by_contra hgt
    apply hnot
    refine mem_idealQ_of_zDeg_ge_three fun w hw ↦ ?_
    rw [coeff_mul_zDeg (fun _ h ↦ zDegSemigroup_eq_of_coeff_varCommutator_ne_zero h)
      (fun _ h ↦ zDegSemigroup_eq_of_coeff_varCommutator_ne_zero h) hw]
    omega
  have hz₁_ne0 : l₁.countP SuperVar.isZ ≠ 0 := fun h0 ↦
    hnot (idealN_le_idealQ F (zDeg_zero_varCommutator_mul_varCommutator_mem_idealN hl₁ hl₂ h0))
  have hz₂_ne0 : l₂.countP SuperVar.isZ ≠ 0 := fun h0 ↦
    hnot (idealN_le_idealQ F (varCommutator_mul_zDeg_zero_varCommutator_mem_idealN hl₁ hl₂ h0))
  omega

/-- If `p₁, p₂` satisfy `IsVarCommutator F` and `p₁ * p₂ ∉ idealQ F`, then both `p₁` and `p₂`
are homogeneous of $Z$-degree `1`. -/
theorem zDeg_of_varCommutator_mul_notMem_idealQ {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : NonUnitalFreeAlgebra F SuperVar}
    (hp₁ : IsVarCommutator F p₁) (hp₂ : IsVarCommutator F p₂)
    (hnot : p₁ * p₂ ∉ idealQ F) :
    (∀ w : FreeSemigroup SuperVar, p₁.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      (∀ w : FreeSemigroup SuperVar, p₂.coeff w ≠ 0 → zDegSemigroup w = 1) := by
  obtain ⟨l₁, hl₁, rfl⟩ := hp₁
  obtain ⟨l₂, hl₂, rfl⟩ := hp₂
  obtain ⟨h1, h2⟩ := zDeg_of_varCommutator_list_mul_notMem_idealQ hl₁ hl₂ hnot
  exact ⟨fun w hw ↦ h1 ▸ zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw,
    fun w hw ↦ h2 ▸ zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw⟩

/-- The product of any three variable commutators belongs to `idealQ F`. -/
theorem varCommutator_mul_mul_mem_idealQ {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ p₃ : NonUnitalFreeAlgebra F SuperVar}
    (hp₁ : IsVarCommutator F p₁) (hp₂ : IsVarCommutator F p₂) (hp₃ : IsVarCommutator F p₃) :
    p₁ * p₂ * p₃ ∈ idealQ F := by
  by_cases h12 : p₁ * p₂ ∈ idealQ F
  · exact (isT2Ideal_idealQ F).2.1 _ h12 _
  · by_cases h23 : p₂ * p₃ ∈ idealQ F
    · rw [mul_assoc]; exact (isT2Ideal_idealQ F).1 _ _ h23
    · obtain ⟨h1, h2⟩ := zDeg_of_varCommutator_mul_notMem_idealQ hp₁ hp₂ h12
      obtain ⟨_, h3⟩ := zDeg_of_varCommutator_mul_notMem_idealQ hp₂ hp₃ h23
      refine mem_idealQ_of_zDeg_ge_three fun w hw ↦ ?_
      have hdeg := coeff_mul_zDeg (fun _ h ↦ coeff_mul_zDeg h1 h2 h) h3 hw
      omega

end CommutatorProductsModQ

end Papers.arxiv_2105_03359
