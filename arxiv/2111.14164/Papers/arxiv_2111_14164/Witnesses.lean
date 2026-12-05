module

public import PaperLib.Algebra.NonAssociative.Axial.Matsuo
public import Papers.arxiv_2111_14164.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Intended-Domain Witnesses and Sharpness Counterexamples for Two-Sided Axial Algebras

Genuine non-degenerate algebraic witnesses for two-sided primitive axial algebras following Rowen
and Segev (`arXiv:2111.14164`):

1. Bridge from commutative primitive $\mathcal{J}(\eta)$-axes (`AxialAlgebra.IsPrimitiveAxis`) to
   two-sided primitive axes (`Papers.arxiv_2111_14164.IsPrimitiveAxis`) of Jordan type.
2. Three-dimensional commutative non-associative Matsuo / Norton--Sakuma algebra
   `AxialAlgebra.Matsuo3C`, showing that dimension $3$ is attained by a $2$-generated primitive
   axial algebra.
3. Two-dimensional non-commutative, non-associative, non-unital $2$-generated primitive axial
   algebra `Papers.arxiv_2111_14164.SkewTwoDim` with $a^2 = a$, $b^2 = b$,
   $a b = d a + l b$, and $b a = l a + d b$ for $l + d = 1$.
4. Two-dimensional non-Jordan-type single-axis algebra
   `Papers.arxiv_2111_14164.SingleAxisNonJordan`, demonstrating sharpness of the generating
   hypothesis in the Main Theorem part (2).

## Main declarations

- `Papers.arxiv_2111_14164.isPrimitiveAxis_of_comm_jordan`
- `Papers.arxiv_2111_14164.matsuo3C_isPrimitiveAxis_a0`,
  `Papers.arxiv_2111_14164.matsuo3C_isPrimitiveAxis_a1`,
  `Papers.arxiv_2111_14164.matsuo3C_isPrimitiveAxis_a2`,
  `Papers.arxiv_2111_14164.matsuo3C_adjoin_a0_a1_eq_top`,
  `Papers.arxiv_2111_14164.matsuo3C_finrank_eq_three`,
  `Papers.arxiv_2111_14164.matsuo3C_rat_witness`
- `Papers.arxiv_2111_14164.SkewTwoDim`,
  `Papers.arxiv_2111_14164.SkewTwoDim.isPrimitiveAxis_e0`,
  `Papers.arxiv_2111_14164.SkewTwoDim.isPrimitiveAxis_e1`,
  `Papers.arxiv_2111_14164.SkewTwoDim.adjoin_e0_e1_eq_top`,
  `Papers.arxiv_2111_14164.SkewTwoDim.finrank_eq_two`,
  `Papers.arxiv_2111_14164.SkewTwoDim.not_comm`,
  `Papers.arxiv_2111_14164.SkewTwoDim.not_assoc`,
  `Papers.arxiv_2111_14164.SkewTwoDim.no_left_one`,
  `Papers.arxiv_2111_14164.skewTwoDim_rat_witness`
- `Papers.arxiv_2111_14164.SingleAxisNonJordan`,
  `Papers.arxiv_2111_14164.SingleAxisNonJordan.isPrimitiveAxis_axisA`,
  `Papers.arxiv_2111_14164.SingleAxisNonJordan.not_isJordanType_axisA`,
  `Papers.arxiv_2111_14164.SingleAxisNonJordan.not_isPrimitiveAxialAlgebra`

## Source correspondence

- `main.tex`:
  - Introduction (Matsuo algebras) and `` (3)–(5) — `isPrimitiveAxis_of_comm_jordan`,
    `matsuo3C_isPrimitiveAxis_a0`, `matsuo3C_isPrimitiveAxis_a1`, `matsuo3C_isPrimitiveAxis_a2`,
    `matsuo3C_adjoin_a0_a1_eq_top`, `matsuo3C_finrank_eq_three`, `matsuo3C_rat_witness`
  - `` (1) — `SkewTwoDim`, `SkewTwoDim.isPrimitiveAxis_e0`,
    `SkewTwoDim.isPrimitiveAxis_e1`, `SkewTwoDim.adjoin_e0_e1_eq_top`, `SkewTwoDim.finrank_eq_two`,
    `SkewTwoDim.not_comm`, `SkewTwoDim.not_assoc`, `SkewTwoDim.no_left_one`,
    `skewTwoDim_rat_witness`
  - Main Theorem (2) sharpness — `SingleAxisNonJordan`, `SingleAxisNonJordan.isPrimitiveAxis_axisA`,
    `SingleAxisNonJordan.not_isJordanType_axisA`,
    `SingleAxisNonJordan.not_isPrimitiveAxialAlgebra`

## Formalization Notes

See `README.md#formalization-notes` (minor typographical note on `Definition 1.1(4)`,
`main.tex` line 399, where $A_{0,\lambda}$ is printed for $A_{0,\delta}$).
-/

public section

namespace Papers.arxiv_2111_14164

private lemma span_singleton_le_of_mem {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    {v : M} {P : Submodule F M} (hv : v ∈ P) : (F ∙ v) ≤ P := by
  rintro _ hx; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩; exact P.smul_mem r hv

private lemma isZ2Grading_spans {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {u w : A}
    (huu : u * u ∈ F ∙ u) (hww : w * w ∈ F ∙ u) (huw : u * w ∈ F ∙ w) (hwu : w * u ∈ F ∙ w) :
    IsZ2Grading (F ∙ u) (F ∙ w) := by
  rw [isZ2Grading_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y hx hy <;>
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩ <;>
    rcases Submodule.mem_span_singleton.mp hy with ⟨s, rfl⟩ <;>
    rw [smul_mul_assoc, mul_smul_comm]
  · exact Submodule.smul_mem _ r (Submodule.smul_mem _ s huu)
  · exact Submodule.smul_mem _ r (Submodule.smul_mem _ s hww)
  · exact Submodule.smul_mem _ r (Submodule.smul_mem _ s huw)
  · exact Submodule.smul_mem _ r (Submodule.smul_mem _ s hwu)

private lemma eigenspace_and_poly_of_decomp {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {T : Module.End F V} {l : F} {u w : V} (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hu_ne : u ≠ 0)
    (hw_ne : w ≠ 0) (hu : T u = u) (hw : T w = l • w)
    (hspan : ∀ v : V, ∃ r s : F, v = r • u + s • w) :
    Module.End.eigenspace T 1 = F ∙ u ∧ Module.End.eigenspace T 0 = ⊥ ∧
      Module.End.eigenspace T l = F ∙ w ∧ Polynomial.aeval T (axisPoly l) = 0 := by
  have hu_mem : u ∈ Module.End.eigenspace T 1 := by rw [Module.End.mem_eigenspace_iff, one_smul, hu]
  have hw_mem : w ∈ Module.End.eigenspace T l := Module.End.mem_eigenspace_iff.mpr hw
  have hlin : ∀ {r s : F}, r • u + s • w = 0 → r = 0 ∧ s = 0 := fun {r s} h0 ↦ by
    have hT : r • u + (s * l) • w = 0 := by simpa [hu, hw, smul_smul] using congrArg T h0
    have hsub : (s * (1 - l)) • w = 0 := by
      calc (s * (1 - l)) • w = (r • u + s • w) - (r • u + (s * l) • w) := by module
        _ = 0 := by rw [h0, hT, sub_zero]
    have hs : s = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)).resolve_right
      (sub_ne_zero.mpr hl1.symm)
    rw [hs, zero_smul, add_zero] at h0; exact ⟨(smul_eq_zero.mp h0).resolve_right hu_ne, hs⟩
  have hmem : ∀ {μ : F} {v : V}, v ∈ Module.End.eigenspace T μ →
      ∃ r s : F, v = r • u + s • w ∧ r * (1 - μ) = 0 ∧ s * (l - μ) = 0 := fun {μ v} hv ↦ by
    obtain ⟨r, s, rfl⟩ := hspan v
    have heq : (r * (1 - μ)) • u + (s * (l - μ)) • w = 0 := by
      calc (r * (1 - μ)) • u + (s * (l - μ)) • w
          = (r • u + (s * l) • w) - μ • (r • u + s • w) := by module
        _ = T (r • u + s • w) - μ • (r • u + s • w) := by simp [hu, hw, smul_smul]
        _ = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv)
    obtain ⟨hr, hs⟩ := hlin heq; exact ⟨r, s, rfl, hr, hs⟩
  refine ⟨le_antisymm (fun v hv ↦ ?_) (span_singleton_le_of_mem hu_mem),
    eq_bot_iff.mpr fun v hv ↦ ?_,
    le_antisymm (fun v hv ↦ ?_) (span_singleton_le_of_mem hw_mem), ?_⟩
  · obtain ⟨r, s, rfl, -, hs⟩ := hmem hv
    rw [(mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hl1), zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  · obtain ⟨r, s, rfl, hr, hs⟩ := hmem hv; rw [sub_zero] at hr hs
    rw [(mul_eq_zero.mp hr).resolve_right one_ne_zero, (mul_eq_zero.mp hs).resolve_right hl0,
      zero_smul, zero_smul, add_zero, Submodule.mem_bot]
  · obtain ⟨r, s, rfl, hr, -⟩ := hmem hv
    rw [(mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hl1.symm), zero_smul, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
  · rw [aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top T hl0 hl1, eq_top_iff]
    intro v _; obtain ⟨r, s, rfl⟩ := hspan v
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.smul_mem _ r hu_mem)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ s hw_mem))

/-! ### 1. Bridge from commutative primitive $\mathcal{J}(\eta)$-axes -/

section CommBridge

/-- In a commutative nonassociative `R`-algebra with `SMulCommClass R A A`, scalar multiplication
forms a scalar tower `IsScalarTower R A A`. -/
theorem isScalarTower_of_commRing {R A : Type*} [NonUnitalNonAssocCommRing A] [SMul R A]
    [SMulCommClass R A A] : IsScalarTower R A A :=
  ⟨fun r x y ↦ by simp only [smul_eq_mul]; rw [mul_comm (r • x) y, mul_smul_comm, mul_comm y x]⟩

/-- Every commutative primitive $\mathcal{J}(\eta)$-axis is a two-sided primitive axis of type
$(\eta, \eta)$ and of Jordan type. -/
theorem isPrimitiveAxis_of_comm_jordan {F A : Type*} [Field F] [NonUnitalNonAssocCommRing A]
    [Module F A] [SMulCommClass F A A] {η : F} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : AxialAlgebra.IsPrimitiveAxis (AxialAlgebra.jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    let _ : IsScalarTower F A A := isScalarTower_of_commRing
    IsPrimitiveAxis F η η a ∧ IsJordanType F η η a := by
  let _ : IsScalarTower F A A := isScalarTower_of_commRing
  have hmulR : LinearMap.mulRight F a = LinearMap.mulLeft F a := LinearMap.ext fun x ↦ mul_comm x a
  have hLeig : ∀ μ : F, leftEigenspace F a μ = AxialAlgebra.eigenspace F a μ := fun μ ↦ by
    rw [leftEigenspace_def, AxialAlgebra.eigenspace_def]
  have hReig : ∀ μ : F, rightEigenspace F a μ = leftEigenspace F a μ := fun μ ↦ by
    rw [rightEigenspace_def, leftEigenspace_def, hmulR]
  let G := AxialAlgebra.jordanFusionLaw η hη0 hη1
  have hpos : leftPosSubspace F a = AxialAlgebra.posSubspace G a := by
    rw [leftPosSubspace_def, AxialAlgebra.posSubspace_def, AxialAlgebra.jordanFusionLaw_pos,
      AxialAlgebra.eigenspaceSum_insert, AxialAlgebra.eigenspaceSum_singleton, hLeig, hLeig]
  have hneg : leftEigenspace F a η = AxialAlgebra.negSubspace G a := by
    rw [AxialAlgebra.negSubspace_def, AxialAlgebra.jordanFusionLaw_neg,
      AxialAlgebra.eigenspaceSum_singleton, hLeig]
  have hpolyL : Polynomial.aeval (LinearMap.mulLeft F a) (axisPoly η) = 0 := by
    rw [aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _ hη0 hη1, ← leftEigenspace_def,
      ← leftEigenspace_def, ← leftEigenspace_def, ← leftPosSubspace_def, hpos, hneg]
    exact AxialAlgebra.posSubspace_sup_negSubspace ha
  have hgradL : IsZ2Grading (leftPosSubspace F a) (leftEigenspace F a η) := by
    rw [isZ2Grading_iff, hpos, hneg]
    exact ⟨fun _ _ ↦ AxialAlgebra.mul_mem_posSubspace_of_pos_pos ha,
      fun _ _ ↦ AxialAlgebra.mul_mem_posSubspace_of_neg_neg ha,
      fun _ _ ↦ AxialAlgebra.mul_mem_negSubspace_of_pos_neg ha,
      fun _ _ ↦ AxialAlgebra.mul_mem_negSubspace_of_neg_pos ha⟩
  have hL : IsPrimitiveLeftAxis F η a :=
    (isPrimitiveLeftAxis_iff F).mpr ⟨(isLeftAxis_iff F).mpr
      ⟨hη0, hη1, ha.ne_zero, ha.mul_self, hpolyL, hgradL⟩, by rw [hLeig, ha.eigenspace_one]⟩
  have hR : IsPrimitiveRightAxis F η a :=
    (isPrimitiveRightAxis_iff F).mpr ⟨(isRightAxis_iff F).mpr
      ⟨hη0, hη1, ha.ne_zero, ha.mul_self, hmulR ▸ hpolyL, by
        rw [rightPosSubspace_def, hReig 1, hReig 0, ← leftPosSubspace_def, hReig η]; exact hgradL⟩,
      by rw [hReig 1, hLeig, ha.eigenspace_one]⟩
  have hbi_bot : ∀ {μ ν : F}, μ ≠ ν → biEigenspace F a μ ν = ⊥ := fun {μ ν} hne ↦ by
    rw [biEigenspace_def, hReig, hLeig, hLeig]; exact (AxialAlgebra.disjoint_eigenspace hne).eq_bot
  exact ⟨(isPrimitiveAxis_iff F).mpr ⟨hL, hR, hmulR ▸ Commute.refl _⟩,
    (isJordanType_iff F).mpr ⟨hbi_bot hη0, hbi_bot hη0.symm⟩⟩

end CommBridge

/-! ### 2. Three-dimensional commutative non-associative Matsuo witness -/

section MatsuoWitness
open AxialAlgebra
variable {F : Type*} [Field F]

/-- The basis idempotent `Matsuo3C.a0` is a two-sided primitive axis of type `(η, η)` and of
Jordan type. -/
theorem matsuo3C_isPrimitiveAxis_a0 [NeZero (2 : F)] {η : F} (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis F η η (Matsuo3C.a0 : Matsuo3C F η) ∧
      IsJordanType F η η (Matsuo3C.a0 : Matsuo3C F η) :=
  isPrimitiveAxis_of_comm_jordan (Matsuo3C.isPrimitiveAxis_a0 hη0 hη1)

/-- The basis idempotent `Matsuo3C.a1` is a two-sided primitive axis of type `(η, η)` and of
Jordan type. -/
theorem matsuo3C_isPrimitiveAxis_a1 [NeZero (2 : F)] {η : F} (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis F η η (Matsuo3C.a1 : Matsuo3C F η) ∧
      IsJordanType F η η (Matsuo3C.a1 : Matsuo3C F η) :=
  isPrimitiveAxis_of_comm_jordan (Matsuo3C.isPrimitiveAxis_a1 hη0 hη1)

/-- The basis idempotent `Matsuo3C.a2` is a two-sided primitive axis of type `(η, η)` and of
Jordan type. -/
theorem matsuo3C_isPrimitiveAxis_a2 [NeZero (2 : F)] {η : F} (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis F η η (Matsuo3C.a2 : Matsuo3C F η) ∧
      IsJordanType F η η (Matsuo3C.a2 : Matsuo3C F η) :=
  isPrimitiveAxis_of_comm_jordan (Matsuo3C.isPrimitiveAxis_a2 hη0 hη1)

/-- When $\eta \ne 0$ and $\mathrm{char}(F) \ne 2$, the Matsuo algebra `Matsuo3C F η` is generated
as a non-unital `F`-algebra by `{Matsuo3C.a0, Matsuo3C.a1}`. -/
theorem matsuo3C_adjoin_a0_a1_eq_top [NeZero (2 : F)] {η : F} (hη0 : η ≠ 0) :
    NonUnitalAlgebra.adjoin F ({Matsuo3C.a0, Matsuo3C.a1} : Set (Matsuo3C F η)) = ⊤ := by
  let S := NonUnitalAlgebra.adjoin F ({Matsuo3C.a0, Matsuo3C.a1} : Set (Matsuo3C F η))
  have ha0 : (Matsuo3C.a0 : Matsuo3C F η) ∈ S := NonUnitalAlgebra.subset_adjoin F (by simp)
  have ha1 : (Matsuo3C.a1 : Matsuo3C F η) ∈ S := NonUnitalAlgebra.subset_adjoin F (by simp)
  have h2η : (2⁻¹ * η : F) ≠ 0 := mul_ne_zero (inv_ne_zero (NeZero.ne (2 : F))) hη0
  have ha2_eq : (Matsuo3C.a2 : Matsuo3C F η) =
      Matsuo3C.a0 + Matsuo3C.a1 - (2⁻¹ * η)⁻¹ • (Matsuo3C.a0 * Matsuo3C.a1) := by
    rw [Matsuo3C.a0_mul_a1, inv_smul_smul₀ h2η]; abel
  have ha2 : (Matsuo3C.a2 : Matsuo3C F η) ∈ S :=
    ha2_eq ▸ sub_mem (add_mem ha0 ha1) (SMulMemClass.smul_mem _ (mul_mem ha0 ha1))
  rw [eq_top_iff]; intro x _
  have hx : x = x.c0 • Matsuo3C.a0 + x.c1 • Matsuo3C.a1 + x.c2 • Matsuo3C.a2 := by ext <;> simp
  exact hx ▸ add_mem (add_mem (SMulMemClass.smul_mem _ ha0) (SMulMemClass.smul_mem _ ha1))
    (SMulMemClass.smul_mem _ ha2)

/-- The Matsuo algebra `Matsuo3C F η` has dimension $3$ over `F`. -/
theorem matsuo3C_finrank_eq_three (η : F) : Module.finrank F (Matsuo3C F η) = 3 := by
  rw [Module.finrank_eq_card_basis (Matsuo3C.stdBasis (K := F) (η := η)), Fintype.card_fin]

/-- Concrete specialization over `ℚ` at $\eta = 3$: `Matsuo3C ℚ 3` is a $3$-dimensional,
non-associative, $2$-generated primitive axial algebra of Jordan type. -/
theorem matsuo3C_rat_witness :
    IsPrimitiveAxis ℚ (3 : ℚ) (3 : ℚ) (Matsuo3C.a0 : Matsuo3C ℚ 3) ∧
      IsJordanType ℚ (3 : ℚ) (3 : ℚ) (Matsuo3C.a0 : Matsuo3C ℚ 3) ∧
      IsPrimitiveAxis ℚ (3 : ℚ) (3 : ℚ) (Matsuo3C.a1 : Matsuo3C ℚ 3) ∧
      IsJordanType ℚ (3 : ℚ) (3 : ℚ) (Matsuo3C.a1 : Matsuo3C ℚ 3) ∧
      NonUnitalAlgebra.adjoin ℚ ({Matsuo3C.a0, Matsuo3C.a1} : Set (Matsuo3C ℚ 3)) = ⊤ ∧
      Module.finrank ℚ (Matsuo3C ℚ 3) = 3 ∧
      ((Matsuo3C.a0 : Matsuo3C ℚ 3) * Matsuo3C.a1) * Matsuo3C.a1 ≠
        Matsuo3C.a0 * (Matsuo3C.a1 * Matsuo3C.a1) := by
  obtain ⟨ha0, hj0⟩ := matsuo3C_isPrimitiveAxis_a0 (F := ℚ) (η := 3) (by norm_num) (by norm_num)
  obtain ⟨ha1, hj1⟩ := matsuo3C_isPrimitiveAxis_a1 (F := ℚ) (η := 3) (by norm_num) (by norm_num)
  refine ⟨ha0, hj0, ha1, hj1, matsuo3C_adjoin_a0_a1_eq_top (by norm_num),
    matsuo3C_finrank_eq_three 3, fun hassoc ↦ ?_⟩
  have hc0 := congrArg Matsuo3C.c0 hassoc
  simp only [Matsuo3C.mul_c0, Matsuo3C.mul_c1, Matsuo3C.mul_c2, Matsuo3C.a0_c0, Matsuo3C.a0_c1,
    Matsuo3C.a0_c2, Matsuo3C.a1_c0, Matsuo3C.a1_c1, Matsuo3C.a1_c2] at hc0
  norm_num at hc0
end MatsuoWitness

/-! ### 3. Two-dimensional non-commutative, non-associative, non-unital witness -/

/-- The two-dimensional non-commutative algebra $F e_0 \oplus F e_1$ with $e_0^2 = e_0$,
$e_1^2 = e_1$, $e_0 e_1 = d e_0 + l e_1$, and $e_1 e_0 = l e_0 + d e_1$. -/
@[ext] structure SkewTwoDim (F : Type*) (l d : F) where
  /-- Coordinate along $e_0$. -/
  c0 : F
  /-- Coordinate along $e_1$. -/
  c1 : F
namespace SkewTwoDim
section SMulOps
variable {F : Type*} {l d : F}
/-- Coordinate map `(c0, c1) ↦ (c0, c1) : F × F`. -/
def toPair (x : SkewTwoDim F l d) : F × F := (x.c0, x.c1)
/-- `SkewTwoDim.toPair` is injective. -/
theorem toPair_injective : Function.Injective (toPair (F := F) (l := l) (d := d)) :=
  fun _ _ h ↦ SkewTwoDim.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
/-- Componentwise scalar multiplication on `SkewTwoDim F l d`. -/
instance instSMul {S : Type*} [SMul S F] : SMul S (SkewTwoDim F l d) :=
  ⟨fun s x ↦ ⟨s • x.c0, s • x.c1⟩⟩
@[simp, grind =] theorem smul_c0 {S : Type*} [SMul S F] (s : S) (x : SkewTwoDim F l d) :
    (s • x).c0 = s • x.c0 := by rfl
@[simp, grind =] theorem smul_c1 {S : Type*} [SMul S F] (s : S) (x : SkewTwoDim F l d) :
    (s • x).c1 = s • x.c1 := by rfl
end SMulOps

section RingModule
variable {F : Type*} [CommRing F] {l d : F}
/-- Zero vector `(0, 0)` in `SkewTwoDim F l d`. -/
instance instZero : Zero (SkewTwoDim F l d) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `SkewTwoDim F l d`. -/
instance instAdd : Add (SkewTwoDim F l d) := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
/-- Componentwise negation on `SkewTwoDim F l d`. -/
instance instNeg : Neg (SkewTwoDim F l d) := ⟨fun x ↦ ⟨-x.c0, -x.c1⟩⟩
/-- Componentwise subtraction on `SkewTwoDim F l d`. -/
instance instSub : Sub (SkewTwoDim F l d) := ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
/-- Non-commutative multiplication on `SkewTwoDim F l d` defined by $e_0^2 = e_0$, $e_1^2 = e_1$,
$e_0 e_1 = d e_0 + l e_1$, and $e_1 e_0 = l e_0 + d e_1$. -/
instance instMul : Mul (SkewTwoDim F l d) :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0 + d * (x.c0 * y.c1) + l * (x.c1 * y.c0),
     x.c1 * y.c1 + l * (x.c0 * y.c1) + d * (x.c1 * y.c0)⟩⟩
@[simp, grind =] theorem zero_c0 : (0 : SkewTwoDim F l d).c0 = 0 := by rfl
@[simp, grind =] theorem zero_c1 : (0 : SkewTwoDim F l d).c1 = 0 := by rfl
@[simp, grind =] theorem add_c0 (x y : SkewTwoDim F l d) : (x + y).c0 = x.c0 + y.c0 := by rfl
@[simp, grind =] theorem add_c1 (x y : SkewTwoDim F l d) : (x + y).c1 = x.c1 + y.c1 := by rfl
@[simp, grind =] theorem neg_c0 (x : SkewTwoDim F l d) : (-x).c0 = -x.c0 := by rfl
@[simp, grind =] theorem neg_c1 (x : SkewTwoDim F l d) : (-x).c1 = -x.c1 := by rfl
@[simp, grind =] theorem sub_c0 (x y : SkewTwoDim F l d) : (x - y).c0 = x.c0 - y.c0 := by rfl
@[simp, grind =] theorem sub_c1 (x y : SkewTwoDim F l d) : (x - y).c1 = x.c1 - y.c1 := by rfl
@[simp, grind =] theorem mul_c0 (x y : SkewTwoDim F l d) :
    (x * y).c0 = x.c0 * y.c0 + d * (x.c0 * y.c1) + l * (x.c1 * y.c0) := by rfl
@[simp, grind =] theorem mul_c1 (x y : SkewTwoDim F l d) :
    (x * y).c1 = x.c1 * y.c1 + l * (x.c0 * y.c1) + d * (x.c1 * y.c0) := by rfl

/-- Additive abelian group structure on `SkewTwoDim F l d`. -/
instance instAddCommGroup : AddCommGroup (SkewTwoDim F l d) :=
  toPair_injective.addCommGroup toPair (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
/-- Non-unital non-associative ring structure on `SkewTwoDim F l d`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SkewTwoDim F l d) where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
/-- `F`-module structure on `SkewTwoDim F l d`. -/
instance instModule : Module F (SkewTwoDim F l d) :=
  Function.Injective.module F ⟨⟨toPair, by rfl⟩, fun _ _ ↦ by rfl⟩ toPair_injective
    fun _ _ ↦ by rfl
/-- Scalar multiplication commutes with multiplication in `SkewTwoDim F l d`. -/
instance instSMulCommClass : SMulCommClass F (SkewTwoDim F l d) (SkewTwoDim F l d) where
  smul_comm _ _ _ := by ext <;> simp <;> ring
/-- Scalar multiplication forms a scalar tower with multiplication in `SkewTwoDim F l d`. -/
instance instIsScalarTower : IsScalarTower F (SkewTwoDim F l d) (SkewTwoDim F l d) where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

/-- First standard basis idempotent $e_0 = (1, 0)$ of `SkewTwoDim F l d`. -/
def e0 : SkewTwoDim F l d := ⟨1, 0⟩
/-- Second standard basis idempotent $e_1 = (0, 1)$ of `SkewTwoDim F l d`. -/
def e1 : SkewTwoDim F l d := ⟨0, 1⟩
@[simp, grind =] theorem e0_c0 : (e0 : SkewTwoDim F l d).c0 = 1 := by rfl
@[simp, grind =] theorem e0_c1 : (e0 : SkewTwoDim F l d).c1 = 0 := by rfl
@[simp, grind =] theorem e1_c0 : (e1 : SkewTwoDim F l d).c0 = 0 := by rfl
@[simp, grind =] theorem e1_c1 : (e1 : SkewTwoDim F l d).c1 = 1 := by rfl

/-- Standard ordered `F`-basis `(e0, e1)` of `SkewTwoDim F l d`. -/
noncomputable def stdBasis : Module.Basis (Fin 2) F (SkewTwoDim F l d) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.c0, x.c1], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl, invFun := fun f ↦ ⟨f 0, f 1⟩,
      left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }
@[simp] theorem stdBasis_zero : stdBasis (0 : Fin 2) = (e0 : SkewTwoDim F l d) := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]
@[simp] theorem stdBasis_one : stdBasis (1 : Fin 2) = (e1 : SkewTwoDim F l d) := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

/-- Coordinate swap involution `(c0, c1) ↦ (c1, c0)` on `SkewTwoDim F l d`. -/
def swapEquiv : SkewTwoDim F l d ≃ₗ[F] SkewTwoDim F l d :=
  { toFun := fun x ↦ ⟨x.c1, x.c0⟩, map_add' := fun _ _ ↦ by ext <;> rfl,
    map_smul' := fun _ _ ↦ by ext <;> rfl, invFun := fun x ↦ ⟨x.c1, x.c0⟩,
    left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext <;> rfl }
/-- The coordinate swap `swapEquiv` is an algebra automorphism of `SkewTwoDim F l d`. -/
theorem swapEquiv_mul (x y : SkewTwoDim F l d) :
    swapEquiv (x * y) = swapEquiv x * swapEquiv y := by
  ext <;> simp only [swapEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    mul_c0, mul_c1] <;> ring
@[simp] theorem swapEquiv_e0 : swapEquiv (e0 : SkewTwoDim F l d) = e1 := by ext <;> rfl
@[simp] theorem swapEquiv_e1 : swapEquiv (e1 : SkewTwoDim F l d) = e0 := by ext <;> rfl

/-- Non-commutativity of `SkewTwoDim F l d` when $l \ne d$: $e_0 e_1 \ne e_1 e_0$. -/
theorem not_comm (hld : l ≠ d) :
    (e0 : SkewTwoDim F l d) * e1 ≠ e1 * e0 := fun h ↦ hld <| by
  simpa [mul_c0] using (congrArg c0 h).symm
end RingModule

section FieldProperties
variable {F : Type*} [Field F] {l d : F}

/-- `SkewTwoDim F l d` has dimension $2$ over `F`. -/
theorem finrank_eq_two : Module.finrank F (SkewTwoDim F l d) = 2 := by
  rw [Module.finrank_eq_card_basis (stdBasis (F := F) (l := l) (d := d)), Fintype.card_fin]

/-- `SkewTwoDim F l d` is generated as a non-unital `F`-algebra by `{e0, e1}`. -/
theorem adjoin_e0_e1_eq_top :
    NonUnitalAlgebra.adjoin F ({e0, e1} : Set (SkewTwoDim F l d)) = ⊤ := by
  let S := NonUnitalAlgebra.adjoin F ({e0, e1} : Set (SkewTwoDim F l d))
  have he0 : (e0 : SkewTwoDim F l d) ∈ S := NonUnitalAlgebra.subset_adjoin F (by simp)
  have he1 : (e1 : SkewTwoDim F l d) ∈ S := NonUnitalAlgebra.subset_adjoin F (by simp)
  rw [eq_top_iff]; intro x _
  exact (show x = x.c0 • e0 + x.c1 • e1 by ext <;> simp) ▸
    add_mem (SMulMemClass.smul_mem _ he0) (SMulMemClass.smul_mem _ he1)

/-- Non-associativity of `SkewTwoDim F l d` when $d \notin \{0, 1\}$. -/
theorem not_assoc (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    ((e0 : SkewTwoDim F l d) * e1) * e1 ≠ e0 * (e1 * e1) := fun h ↦ by
  have hc0 := congrArg c0 h
  simp only [mul_c0, mul_c1, e0_c0, e0_c1, e1_c0, e1_c1, mul_zero, mul_one, add_zero, zero_add]
    at hc0
  exact mul_ne_zero hd0 (sub_ne_zero.mpr hd1) (by linear_combination hc0)

private def negVec : SkewTwoDim F l d := ⟨-1, 1⟩
@[simp] private lemma negVec_c0 : (negVec : SkewTwoDim F l d).c0 = -1 := rfl
@[simp] private lemma negVec_c1 : (negVec : SkewTwoDim F l d).c1 = 1 := rfl

/-- When $l, d \notin \{0, 1\}$ and $l + d = 1$, `e0` is a two-sided primitive axis of type
`(l, d)` and of Jordan type in `SkewTwoDim F l d`. -/
theorem isPrimitiveAxis_e0 (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hsum : l + d = 1) :
    IsPrimitiveAxis F l d (e0 : SkewTwoDim F l d) ∧
      IsJordanType F l d (e0 : SkewTwoDim F l d) := by
  have he0_ne : (e0 : SkewTwoDim F l d) ≠ 0 := fun h ↦ one_ne_zero (congrArg c0 h)
  have hneg_ne : (negVec : SkewTwoDim F l d) ≠ 0 := fun h ↦ one_ne_zero (congrArg c1 h)
  have he0_sq : (e0 : SkewTwoDim F l d) * e0 = e0 := by ext <;> simp
  have hneg_sq : (negVec : SkewTwoDim F l d) * negVec = 0 := by
    ext <;> simp only [mul_c0, mul_c1, zero_c0, zero_c1, negVec_c0, negVec_c1] <;>
      linear_combination -hsum
  have he0_neg : (e0 : SkewTwoDim F l d) * negVec = l • negVec := by
    ext
    · simp only [mul_c0, smul_c0, e0_c0, e0_c1, negVec_c0, negVec_c1, smul_eq_mul]
      linear_combination hsum
    · simp
  have hneg_e0 : (negVec : SkewTwoDim F l d) * e0 = d • negVec := by
    ext
    · simp only [mul_c0, smul_c0, e0_c0, e0_c1, negVec_c0, negVec_c1, smul_eq_mul]
      linear_combination hsum
    · simp
  have hspan : ∀ x : SkewTwoDim F l d, ∃ r s : F, x = r • e0 + s • negVec :=
    fun x ↦ ⟨x.c0 + x.c1, x.c1, by ext <;> simp⟩
  obtain ⟨hL1, hL0, hLl, hLpoly⟩ := eigenspace_and_poly_of_decomp (T := LinearMap.mulLeft F e0)
    hl0 hl1 he0_ne hneg_ne he0_sq he0_neg hspan
  obtain ⟨hR1, hR0, hRd, hRpoly⟩ := eigenspace_and_poly_of_decomp (T := LinearMap.mulRight F e0)
    hd0 hd1 he0_ne hneg_ne he0_sq hneg_e0 hspan
  have hgrad : IsZ2Grading (F ∙ (e0 : SkewTwoDim F l d)) (F ∙ negVec) :=
    isZ2Grading_spans (by rw [he0_sq]; exact Submodule.mem_span_singleton_self _)
      (by rw [hneg_sq]; exact Submodule.zero_mem _)
      (by rw [he0_neg]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (by rw [hneg_e0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hL : IsPrimitiveLeftAxis F l (e0 : SkewTwoDim F l d) :=
    (isPrimitiveLeftAxis_iff F).mpr ⟨(isLeftAxis_iff F).mpr ⟨hl0, hl1, he0_ne, he0_sq, hLpoly, by
      rw [leftPosSubspace_def, leftEigenspace_def, leftEigenspace_def, leftEigenspace_def,
        hL1, hL0, hLl, sup_bot_eq]; exact hgrad⟩, by rw [leftEigenspace_def, hL1]⟩
  have hR : IsPrimitiveRightAxis F d (e0 : SkewTwoDim F l d) :=
    (isPrimitiveRightAxis_iff F).mpr ⟨(isRightAxis_iff F).mpr ⟨hd0, hd1, he0_ne, he0_sq, hRpoly, by
      rw [rightPosSubspace_def, rightEigenspace_def, rightEigenspace_def, rightEigenspace_def,
        hR1, hR0, hRd, sup_bot_eq]; exact hgrad⟩, by rw [rightEigenspace_def, hR1]⟩
  have hcomm : Commute (LinearMap.mulLeft F (e0 : SkewTwoDim F l d))
      (LinearMap.mulRight F (e0 : SkewTwoDim F l d)) := by
    apply LinearMap.ext; intro x; change e0 * (x * e0) = (e0 * x) * e0; ext
    · simp only [mul_c0, mul_c1, e0_c0, e0_c1]; linear_combination (d - l) * x.c1 * hsum
    · simp only [mul_c0, mul_c1, e0_c0, e0_c1]; ring
  have hj : IsJordanType F l d (e0 : SkewTwoDim F l d) := by
    rw [isJordanType_iff, biEigenspace_def, biEigenspace_def, leftEigenspace_def,
      leftEigenspace_def, rightEigenspace_def, rightEigenspace_def, hR0, hL0, inf_bot_eq,
      bot_inf_eq]
    exact ⟨rfl, rfl⟩
  exact ⟨(isPrimitiveAxis_iff F).mpr ⟨hL, hR, hcomm⟩, hj⟩

/-- When $l, d \notin \{0, 1\}$ and $l + d = 1$, `e1` is a two-sided primitive axis of type
`(l, d)` and of Jordan type in `SkewTwoDim F l d`. -/
theorem isPrimitiveAxis_e1 (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hsum : l + d = 1) :
    IsPrimitiveAxis F l d (e1 : SkewTwoDim F l d) ∧
      IsJordanType F l d (e1 : SkewTwoDim F l d) := by
  obtain ⟨ha0, hj0⟩ := isPrimitiveAxis_e0 (F := F) hl0 hl1 hd0 hd1 hsum
  exact ⟨swapEquiv_e0 (F := F) (l := l) (d := d) ▸ ha0.map_equiv swapEquiv swapEquiv_mul,
    swapEquiv_e0 (F := F) (l := l) (d := d) ▸ hj0.map_equiv swapEquiv swapEquiv_mul⟩

/-- When $d \ne 0$, `SkewTwoDim F l d` has no left multiplicative identity element. -/
theorem no_left_one (hd0 : d ≠ 0) :
    ¬ ∃ u : SkewTwoDim F l d, ∀ x : SkewTwoDim F l d, u * x = x := by
  rintro ⟨u, hu⟩
  have h00 := congrArg c0 (hu e0); have h01 := congrArg c1 (hu e0); have h10 := congrArg c0 (hu e1)
  simp only [mul_c0, mul_c1, e0_c0, e0_c1, e1_c0, e1_c1, mul_one, mul_zero, add_zero, zero_add]
    at h00 h01 h10
  have hu1 : u.c1 = 0 := (mul_eq_zero.mp h01).resolve_left hd0
  have hu0 : u.c0 = 1 := by simpa [hu1] using h00
  rw [hu0, mul_one] at h10; exact hd0 h10
end FieldProperties

end SkewTwoDim

/-- Concrete specialization over `ℚ` with $l = 2$ and $d = -1$: `SkewTwoDim ℚ 2 (-1)` is a
$2$-dimensional, non-commutative, non-associative, non-unital, $2$-generated primitive axial
algebra of Jordan type. -/
theorem skewTwoDim_rat_witness :
    IsPrimitiveAxis ℚ (2 : ℚ) (-1 : ℚ) (SkewTwoDim.e0 : SkewTwoDim ℚ 2 (-1)) ∧
      IsJordanType ℚ (2 : ℚ) (-1 : ℚ) (SkewTwoDim.e0 : SkewTwoDim ℚ 2 (-1)) ∧
      IsPrimitiveAxis ℚ (2 : ℚ) (-1 : ℚ) (SkewTwoDim.e1 : SkewTwoDim ℚ 2 (-1)) ∧
      IsJordanType ℚ (2 : ℚ) (-1 : ℚ) (SkewTwoDim.e1 : SkewTwoDim ℚ 2 (-1)) ∧
      NonUnitalAlgebra.adjoin ℚ ({SkewTwoDim.e0, SkewTwoDim.e1} : Set (SkewTwoDim ℚ 2 (-1))) = ⊤ ∧
      Module.finrank ℚ (SkewTwoDim ℚ 2 (-1)) = 2 ∧
      (SkewTwoDim.e0 : SkewTwoDim ℚ 2 (-1)) * SkewTwoDim.e1 ≠ SkewTwoDim.e1 * SkewTwoDim.e0 ∧
      ((SkewTwoDim.e0 : SkewTwoDim ℚ 2 (-1)) * SkewTwoDim.e1) * SkewTwoDim.e1 ≠
        SkewTwoDim.e0 * (SkewTwoDim.e1 * SkewTwoDim.e1) ∧
      ¬ ∃ u : SkewTwoDim ℚ 2 (-1), ∀ x, u * x = x := by
  obtain ⟨he0, hj0⟩ := SkewTwoDim.isPrimitiveAxis_e0 (F := ℚ) (l := 2) (d := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨he1, hj1⟩ := SkewTwoDim.isPrimitiveAxis_e1 (F := ℚ) (l := 2) (d := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨he0, hj0, he1, hj1, SkewTwoDim.adjoin_e0_e1_eq_top, SkewTwoDim.finrank_eq_two,
    SkewTwoDim.not_comm (by norm_num), SkewTwoDim.not_assoc (by norm_num) (by norm_num),
    SkewTwoDim.no_left_one (by norm_num)⟩

/-! ### 4. Two-dimensional non-Jordan-type single-axis sharpness witness -/

/-- The two-dimensional non-commutative algebra $F a \oplus F y$ with $a^2 = a$, $a y = 0$,
$y a = d y$, and $y^2 = 0$. -/
@[ext] structure SingleAxisNonJordan (F : Type*) (d : F) where
  /-- Coordinate along the axis $a$. -/
  c0 : F
  /-- Coordinate along the $(0, d)$-eigenvector $y$. -/
  c1 : F
namespace SingleAxisNonJordan
section SMulOps
variable {F : Type*} {d : F}
/-- Coordinate map `(c0, c1) ↦ (c0, c1) : F × F`. -/
def toPair (x : SingleAxisNonJordan F d) : F × F := (x.c0, x.c1)
/-- `SingleAxisNonJordan.toPair` is injective. -/
theorem toPair_injective : Function.Injective (toPair (F := F) (d := d)) :=
  fun _ _ h ↦ SingleAxisNonJordan.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
/-- Componentwise scalar multiplication on `SingleAxisNonJordan F d`. -/
instance instSMul {S : Type*} [SMul S F] : SMul S (SingleAxisNonJordan F d) :=
  ⟨fun s x ↦ ⟨s • x.c0, s • x.c1⟩⟩
@[simp, grind =] theorem smul_c0 {S : Type*} [SMul S F] (s : S) (x : SingleAxisNonJordan F d) :
    (s • x).c0 = s • x.c0 := by rfl
@[simp, grind =] theorem smul_c1 {S : Type*} [SMul S F] (s : S) (x : SingleAxisNonJordan F d) :
    (s • x).c1 = s • x.c1 := by rfl
end SMulOps

section RingModule
variable {F : Type*} [CommRing F] {d : F}
/-- Zero vector `(0, 0)` in `SingleAxisNonJordan F d`. -/
instance instZero : Zero (SingleAxisNonJordan F d) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `SingleAxisNonJordan F d`. -/
instance instAdd : Add (SingleAxisNonJordan F d) := ⟨fun x z ↦ ⟨x.c0 + z.c0, x.c1 + z.c1⟩⟩
/-- Componentwise negation on `SingleAxisNonJordan F d`. -/
instance instNeg : Neg (SingleAxisNonJordan F d) := ⟨fun x ↦ ⟨-x.c0, -x.c1⟩⟩
/-- Componentwise subtraction on `SingleAxisNonJordan F d`. -/
instance instSub : Sub (SingleAxisNonJordan F d) := ⟨fun x z ↦ ⟨x.c0 - z.c0, x.c1 - z.c1⟩⟩
/-- Multiplication on `SingleAxisNonJordan F d` defined by $a^2 = a$, $a y = 0$, $y a = d y$, and
$y^2 = 0$. -/
instance instMul : Mul (SingleAxisNonJordan F d) := ⟨fun x z ↦ ⟨x.c0 * z.c0, d * (x.c1 * z.c0)⟩⟩
@[simp, grind =] theorem zero_c0 : (0 : SingleAxisNonJordan F d).c0 = 0 := by rfl
@[simp, grind =] theorem zero_c1 : (0 : SingleAxisNonJordan F d).c1 = 0 := by rfl
@[simp, grind =] theorem add_c0 (x z : SingleAxisNonJordan F d) : (x + z).c0 = x.c0 + z.c0 := by rfl
@[simp, grind =] theorem add_c1 (x z : SingleAxisNonJordan F d) : (x + z).c1 = x.c1 + z.c1 := by rfl
@[simp, grind =] theorem neg_c0 (x : SingleAxisNonJordan F d) : (-x).c0 = -x.c0 := by rfl
@[simp, grind =] theorem neg_c1 (x : SingleAxisNonJordan F d) : (-x).c1 = -x.c1 := by rfl
@[simp, grind =] theorem sub_c0 (x z : SingleAxisNonJordan F d) : (x - z).c0 = x.c0 - z.c0 := by rfl
@[simp, grind =] theorem sub_c1 (x z : SingleAxisNonJordan F d) : (x - z).c1 = x.c1 - z.c1 := by rfl
@[simp, grind =] theorem mul_c0 (x z : SingleAxisNonJordan F d) : (x * z).c0 = x.c0 * z.c0 := by rfl
@[simp, grind =] theorem mul_c1 (x z : SingleAxisNonJordan F d) :
    (x * z).c1 = d * (x.c1 * z.c0) := by rfl

/-- Additive abelian group structure on `SingleAxisNonJordan F d`. -/
instance instAddCommGroup : AddCommGroup (SingleAxisNonJordan F d) :=
  toPair_injective.addCommGroup toPair (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
/-- Non-unital non-associative ring structure on `SingleAxisNonJordan F d`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SingleAxisNonJordan F d) where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
/-- `F`-module structure on `SingleAxisNonJordan F d`. -/
instance instModule : Module F (SingleAxisNonJordan F d) :=
  Function.Injective.module F ⟨⟨toPair, by rfl⟩, fun _ _ ↦ by rfl⟩ toPair_injective
    fun _ _ ↦ by rfl
/-- Scalar multiplication commutes with multiplication in `SingleAxisNonJordan F d`. -/
instance instSMulCommClass :
    SMulCommClass F (SingleAxisNonJordan F d) (SingleAxisNonJordan F d) where
  smul_comm _ _ _ := by ext <;> simp <;> ring
/-- Scalar multiplication forms a scalar tower with multiplication in `SingleAxisNonJordan F d`. -/
instance instIsScalarTower :
    IsScalarTower F (SingleAxisNonJordan F d) (SingleAxisNonJordan F d) where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

/-- The idempotent basis element $a = (1, 0)$ of `SingleAxisNonJordan F d`. -/
def axisA : SingleAxisNonJordan F d := ⟨1, 0⟩
/-- The $(0, d)$-eigenvector basis element $y = (0, 1)$ of `SingleAxisNonJordan F d`. -/
def vecY : SingleAxisNonJordan F d := ⟨0, 1⟩
@[simp, grind =] theorem axisA_c0 : (axisA : SingleAxisNonJordan F d).c0 = 1 := by rfl
@[simp, grind =] theorem axisA_c1 : (axisA : SingleAxisNonJordan F d).c1 = 0 := by rfl
@[simp, grind =] theorem vecY_c0 : (vecY : SingleAxisNonJordan F d).c0 = 0 := by rfl
@[simp, grind =] theorem vecY_c1 : (vecY : SingleAxisNonJordan F d).c1 = 1 := by rfl
end RingModule

section FieldProperties
variable {F : Type*} [Field F] {l d : F}

private lemma decomp_axisA_vecY (x : SingleAxisNonJordan F d) : x = x.c0 • axisA + x.c1 • vecY := by
  ext <;> simp

/-- For any $l, d \notin \{0, 1\}$, `axisA` is a two-sided primitive axis of type `(l, d)` in
`SingleAxisNonJordan F d`. -/
theorem isPrimitiveAxis_axisA (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    IsPrimitiveAxis F l d (axisA : SingleAxisNonJordan F d) := by
  have ha_ne : (axisA : SingleAxisNonJordan F d) ≠ 0 := fun h ↦ one_ne_zero (congrArg c0 h)
  have hy_ne : (vecY : SingleAxisNonJordan F d) ≠ 0 := fun h ↦ one_ne_zero (congrArg c1 h)
  have ha_sq : (axisA : SingleAxisNonJordan F d) * axisA = axisA := by ext <;> simp
  have hy_sq : (vecY : SingleAxisNonJordan F d) * vecY = 0 := by ext <;> simp
  have hay : (axisA : SingleAxisNonJordan F d) * vecY = 0 := by ext <;> simp
  have hya : (vecY : SingleAxisNonJordan F d) * axisA = d • vecY := by ext <;> simp
  have hspan : ∀ x : SingleAxisNonJordan F d, ∃ r s : F, x = r • axisA + s • vecY :=
    fun x ↦ ⟨x.c0, x.c1, decomp_axisA_vecY x⟩
  have ha_memL : (axisA : SingleAxisNonJordan F d) ∈ leftEigenspace F axisA 1 := by
    rw [mem_leftEigenspace_iff, ha_sq, one_smul]
  have hy_memL : (vecY : SingleAxisNonJordan F d) ∈ leftEigenspace F axisA 0 := by
    rw [mem_leftEigenspace_iff, hay, zero_smul]
  have hL1 : leftEigenspace F (axisA : SingleAxisNonJordan F d) 1 = F ∙ axisA := by
    refine le_antisymm (fun x hx ↦ ?_) (span_singleton_le_of_mem ha_memL)
    rw [mem_leftEigenspace_iff] at hx; have hc1 := congrArg c1 hx
    simp only [mul_c1, axisA_c1, zero_mul, mul_zero, one_smul] at hc1
    rw [decomp_axisA_vecY x, ← hc1, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨x.c0, rfl⟩
  have hLl : leftEigenspace F (axisA : SingleAxisNonJordan F d) l = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [mem_leftEigenspace_iff] at hx
    have hc0 := congrArg c0 hx; have hc1 := congrArg c1 hx
    simp only [mul_c0, mul_c1, smul_c0, smul_c1, axisA_c0, axisA_c1, one_mul, zero_mul,
      mul_zero, smul_eq_mul] at hc0 hc1
    have hx0 : x.c0 = 0 := (mul_eq_zero.mp (by linear_combination hc0 : (1 - l) * x.c0 = 0)
      ).resolve_left (sub_ne_zero.mpr hl1.symm)
    rw [Submodule.mem_bot]
    exact SingleAxisNonJordan.ext hx0 ((mul_eq_zero.mp hc1.symm).resolve_left hl0)
  obtain ⟨hR1, hR0, hRd, hRpoly⟩ := eigenspace_and_poly_of_decomp (T := LinearMap.mulRight F axisA)
    hd0 hd1 ha_ne hy_ne ha_sq hya hspan
  have hLpos_top : leftPosSubspace F (axisA : SingleAxisNonJordan F d) = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [decomp_axisA_vecY x, leftPosSubspace_def]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ ha_memL))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hy_memL))
  have hLpoly : Polynomial.aeval (LinearMap.mulLeft F (axisA : SingleAxisNonJordan F d))
      (axisPoly l) = 0 := by
    rw [aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top _ hl0 hl1, ← leftEigenspace_def,
      ← leftEigenspace_def, ← leftEigenspace_def, ← leftPosSubspace_def, hLpos_top, hLl, top_sup_eq]
  have hLgrad : IsZ2Grading (leftPosSubspace F (axisA : SingleAxisNonJordan F d))
      (leftEigenspace F axisA l) := by
    rw [isZ2Grading_iff, hLpos_top, hLl]
    refine ⟨fun _ _ _ _ ↦ trivial, ?_, ?_, ?_⟩ <;> intro x y hx hy
    · rw [Submodule.mem_bot] at hx; rw [hx, zero_mul]; trivial
    · rw [Submodule.mem_bot] at hy ⊢; rw [hy, mul_zero]
    · rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]
  have hRgrad : IsZ2Grading (rightPosSubspace F (axisA : SingleAxisNonJordan F d))
      (rightEigenspace F axisA d) := by
    rw [rightPosSubspace_def, rightEigenspace_def, rightEigenspace_def, rightEigenspace_def,
      hR1, hR0, hRd, sup_bot_eq]
    exact isZ2Grading_spans (by rw [ha_sq]; exact Submodule.mem_span_singleton_self _)
      (by rw [hy_sq]; exact Submodule.zero_mem _) (by rw [hay]; exact Submodule.zero_mem _)
      (by rw [hya]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hcomm : Commute (LinearMap.mulLeft F (axisA : SingleAxisNonJordan F d))
      (LinearMap.mulRight F (axisA : SingleAxisNonJordan F d)) := by
    apply LinearMap.ext; intro x; change axisA * (x * axisA) = (axisA * x) * axisA; ext <;> simp
  exact (isPrimitiveAxis_iff F).mpr
    ⟨(isPrimitiveLeftAxis_iff F).mpr
        ⟨(isLeftAxis_iff F).mpr ⟨hl0, hl1, ha_ne, ha_sq, hLpoly, hLgrad⟩, hL1⟩,
      (isPrimitiveRightAxis_iff F).mpr
        ⟨(isRightAxis_iff F).mpr ⟨hd0, hd1, ha_ne, ha_sq, hRpoly, hRgrad⟩,
          by rw [rightEigenspace_def, hR1]⟩,
      hcomm⟩

/-- The primitive axis `axisA` in `SingleAxisNonJordan F d` is *not* of Jordan type, because
`vecY ∈ biEigenspace F axisA 0 d` and `vecY ≠ 0`. -/
theorem not_isJordanType_axisA :
    ¬ IsJordanType F l d (axisA : SingleAxisNonJordan F d) := by
  intro hj
  have hy : (vecY : SingleAxisNonJordan F d) ∈ biEigenspace F axisA 0 d := by
    rw [mem_biEigenspace_iff]; constructor <;> (ext <;> simp)
  rw [((isJordanType_iff F).mp hj).2, Submodule.mem_bot] at hy
  exact one_ne_zero (congrArg c1 hy)

/-- When $d \ne 1$, `SingleAxisNonJordan F d` is *not* generated by primitive axes, demonstrating
that the generating hypothesis in the Main Theorem part (2) cannot be omitted. -/
theorem not_isPrimitiveAxialAlgebra (hd1 : d ≠ 1) :
    ¬ IsPrimitiveAxialAlgebra F (SingleAxisNonJordan F d) := by
  intro hA
  rcases (isPrimitiveAxialAlgebra_iff F (SingleAxisNonJordan F d)).mp hA with ⟨S, hS, htop⟩
  have ha_mem : (axisA : SingleAxisNonJordan F d) * axisA ∈ F ∙ axisA := by
    rw [show (axisA : SingleAxisNonJordan F d) * axisA = axisA by ext <;> simp]
    exact Submodule.mem_span_singleton_self _
  let B : NonUnitalSubalgebra F (SingleAxisNonJordan F d) :=
    { toSubmodule := F ∙ (axisA : SingleAxisNonJordan F d)
      mul_mem' := fun hx hz ↦
        (isZ2Grading_spans ha_mem ha_mem ha_mem ha_mem).mul_mem_pos_of_pos_pos hx hz }
  have hS_le : S ⊆ B := by
    intro x hx; obtain ⟨l', d', hx_ax⟩ := hS x hx
    have hc0 := congrArg c0 hx_ax.mul_self; have hc1 := congrArg c1 hx_ax.mul_self
    simp only [mul_c0, mul_c1] at hc0 hc1
    rcases mul_eq_zero.mp (by linear_combination hc0 : x.c0 * (x.c0 - 1) = 0) with hx0 | hx0
    · rw [hx0, mul_zero, mul_zero] at hc1
      exact absurd (SingleAxisNonJordan.ext hx0 hc1.symm) hx_ax.ne_zero
    · have hx0' : x.c0 = 1 := sub_eq_zero.mp hx0
      rw [hx0', mul_one] at hc1
      have hx1 : x.c1 = 0 := (mul_eq_zero.mp (by linear_combination hc1 : (d - 1) * x.c1 = 0)
        ).resolve_left (sub_ne_zero.mpr hd1)
      have hx_eq : x = axisA := SingleAxisNonJordan.ext hx0' hx1
      rw [hx_eq]; exact Submodule.mem_span_singleton_self _
  have hB_top : B = ⊤ := top_le_iff.mp (htop ▸ NonUnitalAlgebra.adjoin_le hS_le)
  have hy_mem : (vecY : SingleAxisNonJordan F d) ∈ F ∙ axisA :=
    show vecY ∈ B by rw [hB_top]; trivial
  rcases Submodule.mem_span_singleton.mp hy_mem with ⟨r, hr⟩
  have hr1 := congrArg c1 hr; simp only [smul_c1, axisA_c1, smul_zero, vecY_c1] at hr1
  exact zero_ne_one hr1
end FieldProperties

end SingleAxisNonJordan

/-- Concrete witness over `ℚ` with $\lambda = 2$ and $\delta = -1$: in
`SingleAxisNonJordan ℚ (-1)`, `axisA` is a primitive axis of type `(2, -1)` whose literal
$(\lambda, 0)$- and $(0, \lambda)$-eigenspaces vanish ($A_{2,0}(a) = A_{0,2}(a) = 0$), whereas its
$(0, \delta)$-eigenspace is non-zero ($A_{0,-1}(a) \ne 0$), separating $A_{0,\lambda}(a) = 0$ from
the Jordan-type condition $A_{0,\delta}(a) = 0$ when $\lambda \ne \delta$. -/
theorem singleAxisNonJordan_literal_subscripts_witness :
    IsPrimitiveAxis ℚ (2 : ℚ) (-1 : ℚ)
      (SingleAxisNonJordan.axisA : SingleAxisNonJordan ℚ (-1)) ∧
    biEigenspace ℚ (SingleAxisNonJordan.axisA : SingleAxisNonJordan ℚ (-1)) 2 0 = ⊥ ∧
    biEigenspace ℚ (SingleAxisNonJordan.axisA : SingleAxisNonJordan ℚ (-1)) 0 2 = ⊥ ∧
    biEigenspace ℚ (SingleAxisNonJordan.axisA : SingleAxisNonJordan ℚ (-1)) 0 (-1) ≠ ⊥ := by
  refine ⟨SingleAxisNonJordan.isPrimitiveAxis_axisA (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [eq_bot_iff]; intro x hx; rw [mem_biEigenspace_iff] at hx
    have h0 := congrArg SingleAxisNonJordan.c0 hx.1
    have h1 := congrArg SingleAxisNonJordan.c1 hx.1
    simp only [SingleAxisNonJordan.mul_c0, SingleAxisNonJordan.mul_c1,
      SingleAxisNonJordan.smul_c0, SingleAxisNonJordan.smul_c1, SingleAxisNonJordan.axisA_c0,
      SingleAxisNonJordan.axisA_c1, smul_eq_mul] at h0 h1
    rw [Submodule.mem_bot]
    exact SingleAxisNonJordan.ext
      (by simp only [SingleAxisNonJordan.zero_c0]; linear_combination -h0)
      (by simp only [SingleAxisNonJordan.zero_c1]; linear_combination -2⁻¹ * h1)
  · rw [eq_bot_iff]; intro x hx; rw [mem_biEigenspace_iff] at hx
    have h0 := congrArg SingleAxisNonJordan.c0 hx.1
    have h1 := congrArg SingleAxisNonJordan.c1 hx.2
    simp only [SingleAxisNonJordan.mul_c0, SingleAxisNonJordan.mul_c1,
      SingleAxisNonJordan.smul_c0, SingleAxisNonJordan.smul_c1, SingleAxisNonJordan.axisA_c0,
      smul_eq_mul] at h0 h1
    rw [Submodule.mem_bot]
    exact SingleAxisNonJordan.ext
      (by simp only [SingleAxisNonJordan.zero_c0]; linear_combination h0)
      (by simp only [SingleAxisNonJordan.zero_c1]; linear_combination -(3 : ℚ)⁻¹ * h1)
  · intro hbot
    have hy : (SingleAxisNonJordan.vecY : SingleAxisNonJordan ℚ (-1)) ∈
        biEigenspace ℚ SingleAxisNonJordan.axisA 0 (-1) := by
      rw [mem_biEigenspace_iff]; constructor <;> (ext <;> simp)
    rw [hbot, Submodule.mem_bot] at hy
    exact one_ne_zero (congrArg SingleAxisNonJordan.c1 hy)

end Papers.arxiv_2111_14164
