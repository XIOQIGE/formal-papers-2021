module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01113.ComplexStructures

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Special Complex Structures on $3$-Bihom-Lie Algebras

This module formalizes Sections 4.3–4.5 of Juan Li, Ying Hou, and Liangyun Chen, *Product and
complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`):

1. **Abelian complex structures**: `Bihom3LieAlgebra.IsAbelianComplexStructure`, implication to
   `IsComplexStructure`, abelianness of the deformed $3$-Bihom-Lie algebra
   `hJ.isComplexStructure.deformedAlgebra`, and complexification decomposition
   `exists_abelianComplexStructure_iff` into conjugate abelian Bihom subalgebras.
2. **Strong abelian complex structures**: `Bihom3LieAlgebra.IsStrongAbelianComplexStructure`,
   implications to `IsComplexStructure` and `IsAbelianComplexStructure`, the six mixed-bracket
   inclusions on `L_i` and `L_{-i}`, and `exists_strongAbelianComplexStructure_iff`.
3. **Perfect complex structures**: `Bihom3LieAlgebra.IsPerfectComplexStructure`, implication to
   `IsComplexStructure`, strict-to-perfect implication
   `IsStrictComplexStructure.isPerfectComplexStructure` under surjective twisting maps, the six
   parity-swapping mixed-bracket inclusions on `L_i` and `L_{-i}`, and
   `exists_perfectComplexStructure_iff`.

## Main declarations

- `Bihom3LieAlgebra.IsAbelianComplexStructure`,
  `Bihom3LieAlgebra.exists_abelianComplexStructure_iff`: abelian complex structures and
  complexification decompositions into abelian Bihom subalgebras.
- `Bihom3LieAlgebra.IsStrongAbelianComplexStructure`,
  `Bihom3LieAlgebra.exists_strongAbelianComplexStructure_iff`: strong abelian complex structures
  and closed mixed-bracket decompositions of `L_ℂ`.
- `Bihom3LieAlgebra.IsPerfectComplexStructure`,
  `Bihom3LieAlgebra.exists_perfectComplexStructure_iff`,
  `Bihom3LieAlgebra.IsStrictComplexStructure.isPerfectComplexStructure`: perfect complex structures,
  parity-swapping decompositions of `L_ℂ`, and strict-to-perfect implication.

## Source correspondence

From `main.tex` (Sections 4.3–4.5, `arXiv:2101.01113v1`):
- Prop. 4.11 (`\label{prop4.11}`, l. 741), Def. 4.12 (l. 763), Rem. 4.13 (`\label{re4.13}`, l. 768),
  Cor. 4.14 (l. 773): `IsAbelianComplexStructure.isComplexStructure`, `IsAbelianComplexStructure`,
  `IsAbelianComplexStructure.isAbelian_deformedAlgebra`, `exists_abelianComplexStructure_iff`
  (established via `phiEquiv_bracket` without requiring surjectivity of `α, β`).
- Prop. 4.15 (`\label{38}`, l. 805), Def. 4.16 (l. 825), Cor. 4.17 (l. 830):
  `IsStrongAbelianComplexStructure.isComplexStructure`, `IsStrongAbelianComplexStructure`,
  `exists_strongAbelianComplexStructure_iff`.
- Prop. 4.18 (`\label{39}`, l. 838), Def. 4.19 (l. 861), Cor. 4.20 (l. 866), Cor. 4.21 (l. 874):
  `IsPerfectComplexStructure.isComplexStructure`, `IsPerfectComplexStructure`,
  `exists_perfectComplexStructure_iff`, `IsStrictComplexStructure.isPerfectComplexStructure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

namespace Bihom3LieAlgebra

private theorem apply_sq_eq_neg {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]
    [Module R V] {J : Module.End R V} (hsq : J ^ 2 = -1) (w : V) : J (J w) = -w := by
  simpa [pow_two, mul_apply_eq_comp] using LinearMap.congr_fun hsq w

private theorem IsComplexStructure.iSubalgebra_isCompl {V : Type v} [AddCommGroup V]
    [Module ℝ V] {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V} (hC : L.IsComplexStructure J) :
    IsCompl hC.iSubalgebra.toSubmodule hC.negISubalgebra.toSubmodule := by
  rw [IsComplexStructure.iSubalgebra_toSubmodule, IsComplexStructure.negISubalgebra_toSubmodule]
  exact isCompl_eigenspace_I_neg_I J hC.1.1

private theorem IsComplexStructure.negISubalgebra_eq_map_conjEquiv {V : Type v} [AddCommGroup V]
    [Module ℝ V] {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V} (hC : L.IsComplexStructure J) :
    hC.negISubalgebra.toSubmodule =
      hC.iSubalgebra.toSubmodule.map (conjEquiv V).toLinearMap := by
  rw [IsComplexStructure.iSubalgebra_toSubmodule, IsComplexStructure.negISubalgebra_toSubmodule]
  exact eigenspace_neg_I_eq_map_conjEquiv J

private theorem exists_realEnd_of_isCompl {V : Type v} [AddCommGroup V] [Module ℝ V]
    {L : Bihom3LieAlgebra ℝ V} {Q P : BihomSubalgebra L.complexify}
    (hcompl : IsCompl Q.toSubmodule P.toSubmodule)
    (hPQ : P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap) :
    ∃ J : Module.End ℝ V,
      LinearMap.baseChange ℂ J = complexOfIsCompl hcompl ∧
      L.complexify.IsAlmostComplexStructure (complexOfIsCompl hcompl) :=
  ⟨restrictToReal (complexOfIsCompl hcompl) (complexOfIsCompl_conj hcompl hPQ),
    baseChange_restrictToReal _ _,
    (complexOfIsCompl_isComplexStructure hcompl).1⟩

/-! ### 1. Abelian Complex Structures -/

section Abelian

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- An *abelian complex structure* on a $3$-Bihom-Lie algebra `L` is an almost complex structure
`J` satisfying `[x, y, z] = [x, J y, J z] + [J x, y, J z] + [J x, J y, z]` for all `x, y, z`. -/
@[expose] def IsAbelianComplexStructure (L : Bihom3LieAlgebra R V) (J : Module.End R V) : Prop :=
  L.IsAlmostComplexStructure J ∧
  ∀ x y z : V,
    L.bracket x y z =
      L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z

/-- Definitional unfolding of `Bihom3LieAlgebra.IsAbelianComplexStructure`. -/
theorem isAbelianComplexStructure_def (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsAbelianComplexStructure J =
      (L.IsAlmostComplexStructure J ∧
        ∀ x y z : V,
          L.bracket x y z =
            L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsAbelianComplexStructure`. -/
@[simp, grind =]
theorem isAbelianComplexStructure_iff (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsAbelianComplexStructure J ↔
      L.IsAlmostComplexStructure J ∧
      ∀ x y z : V,
        L.bracket x y z =
          L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z :=
  Iff.rfl

/-- Every abelian complex structure on a $3$-Bihom-Lie algebra is a complex structure. -/
theorem IsAbelianComplexStructure.isComplexStructure {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsAbelianComplexStructure J) : L.IsComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1.1
  have h1 := hJ.2 (J x) (J y) (J z)
  simp only [hsq, map_neg, LinearMap.neg_apply, neg_neg] at h1
  have h2 := congrArg J (hJ.2 x y z)
  simp only [map_add] at h2
  rw [h2, h1]
  abel

end Abelian

section RealAbelian

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

/-- An abelian complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on
`L.complexify`. -/
theorem IsAbelianComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsAbelianComplexStructure J) :
    L.complexify.IsAbelianComplexStructure (J.baseChange ℂ) := by
  refine ⟨hJ.1.baseChange, fun X Y Z ↦ ?_⟩
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃
    simp [← tmul_add, hJ.2 x₁ x₂ x₃]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]; abel

/-- `J.baseChange ℂ` is an abelian complex structure on `L.complexify` if and only if `J` is an
abelian complex structure on `L`. -/
theorem isAbelianComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    L.complexify.IsAbelianComplexStructure (J.baseChange ℂ) ↔ L.IsAbelianComplexStructure J := by
  refine ⟨fun ⟨halm, hbr⟩ ↦
    ⟨(L.isAlmostComplexStructure_baseChange_iff J).mp halm, fun x y z ↦ ?_⟩,
    IsAbelianComplexStructure.baseChange⟩
  apply realEmbed_injective
  simpa [realEmbed_apply, ← tmul_add] using
    hbr ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)

/-- If `J` is an abelian complex structure on a real $3$-Bihom-Lie algebra `L`, then the deformed
$3$-Bihom-Lie algebra `(L, [·, ·, ·]_J, α, β)` is abelian. -/
theorem IsAbelianComplexStructure.isAbelian_deformedAlgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsAbelianComplexStructure J) :
    hJ.isComplexStructure.deformedAlgebra.IsAbelian := by
  rw [Bihom3LieAlgebra.isAbelian_iff]
  intro x y z
  simp only [IsComplexStructure.deformedAlgebra_bracket, deformedBracket_apply]
  have h0 :
      L.bracket x y z - L.bracket x (J y) (J z) -
        L.bracket (J x) y (J z) - L.bracket (J x) (J y) z = 0 := by
    rw [hJ.2 x y z]; abel
  rw [h0, smul_zero]

/-- A complex structure `J` on `L` is abelian if and only if the deformed $3$-Bihom-Lie algebra
`hJ.deformedAlgebra` is abelian. -/
theorem isAbelianComplexStructure_iff_isAbelian_deformedAlgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    L.IsAbelianComplexStructure J ↔ hJ.deformedAlgebra.IsAbelian := by
  refine ⟨fun hab ↦ hab.isAbelian_deformedAlgebra, fun hab ↦ ⟨hJ.1, fun x y z ↦ ?_⟩⟩
  have h0 : L.deformedBracket J x y z = 0 := by
    simpa [IsComplexStructure.deformedAlgebra_bracket] using hab x y z
  rw [deformedBracket_apply] at h0
  have hdiff :
      L.bracket x y z - L.bracket x (J y) (J z) -
        L.bracket (J x) y (J z) - L.bracket (J x) (J y) z = 0 := by
    have h4 := congrArg (fun v : V ↦ (4 : ℝ) • v) h0
    rw [smul_smul, show (4 : ℝ) * 4⁻¹ = 1 by norm_num, one_smul, smul_zero] at h4
    exact h4
  calc
    L.bracket x y z
        = (L.bracket x y z - L.bracket x (J y) (J z) -
            L.bracket (J x) y (J z) - L.bracket (J x) (J y) z) +
          (L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z) := by abel
    _ = L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z := by
          rw [hdiff, zero_add]

/-- The `+i`-eigenspace Bihom subalgebra of an abelian complex structure is abelian. -/
theorem IsAbelianComplexStructure.isAbelian_iSubalgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsAbelianComplexStructure J) :
    hJ.isComplexStructure.iSubalgebra.IsAbelian := by
  rw [BihomSubalgebra.isAbelian_iff]
  intro X hX Y hY Z hZ
  have hXe := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mp hX
  have hYe := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mp hY
  have hZe := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mp hZ
  let φ := phiEquiv J hJ.1.1
  let x := φ.symm ⟨X, hXe⟩
  let y := φ.symm ⟨Y, hYe⟩
  let z := φ.symm ⟨Z, hZe⟩
  have hx : (φ x).1 = X := congrArg Subtype.val (φ.apply_symm_apply ⟨X, hXe⟩)
  have hy : (φ y).1 = Y := congrArg Subtype.val (φ.apply_symm_apply ⟨Y, hYe⟩)
  have hz : (φ z).1 = Z := congrArg Subtype.val (φ.apply_symm_apply ⟨Z, hZe⟩)
  rw [← hx, ← hy, ← hz, hJ.isComplexStructure.phiEquiv_bracket]
  have hdef : L.deformedBracket J x.toReal y.toReal z.toReal = 0 := by
    simpa [IsComplexStructure.deformedAlgebra_bracket] using
      hJ.isAbelian_deformedAlgebra x.toReal y.toReal z.toReal
  rw [hdef]
  change (φ 0).1 = 0
  simp [map_zero]

/-- The `-i`-eigenspace Bihom subalgebra of an abelian complex structure is abelian. -/
theorem IsAbelianComplexStructure.isAbelian_negISubalgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsAbelianComplexStructure J) :
    hJ.isComplexStructure.negISubalgebra.IsAbelian := by
  rw [BihomSubalgebra.isAbelian_iff]
  intro X hX Y hY Z hZ
  rw [IsComplexStructure.mem_negISubalgebra, eigenspace_neg_I_eq_map_conjEquiv] at hX hY hZ
  rcases hX with ⟨X', hX', rfl⟩
  rcases hY with ⟨Y', hY', rfl⟩
  rcases hZ with ⟨Z', hZ', rfl⟩
  have hXi := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mpr hX'
  have hYi := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mpr hY'
  have hZi := (IsComplexStructure.mem_iSubalgebra hJ.isComplexStructure).mpr hZ'
  change L.complexify.bracket (conjEquiv V X') (conjEquiv V Y') (conjEquiv V Z') = 0
  rw [← conjEquiv_complexify_bracket,
    hJ.isAbelian_iSubalgebra X' hXi Y' hYi Z' hZi, map_zero]

private def abelianComplexGap (M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V))
    (T : Module.End ℂ (ℂ ⊗[ℝ] V)) (U V' W : ℂ ⊗[ℝ] V) : ℂ ⊗[ℝ] V :=
  M.bracket U V' W -
    (M.bracket U (T V') (T W) + M.bracket (T U) V' (T W) + M.bracket (T U) (T V') W)

private theorem abelianComplexGap_add₁ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U₁ U₂ V' W : ℂ ⊗[ℝ] V) :
    abelianComplexGap M T (U₁ + U₂) V' W =
      abelianComplexGap M T U₁ V' W + abelianComplexGap M T U₂ V' W := by
  simp only [abelianComplexGap, map_add, LinearMap.add_apply]; abel

private theorem abelianComplexGap_add₂ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V₁ V₂ W : ℂ ⊗[ℝ] V) :
    abelianComplexGap M T U (V₁ + V₂) W =
      abelianComplexGap M T U V₁ W + abelianComplexGap M T U V₂ W := by
  simp only [abelianComplexGap, map_add, LinearMap.add_apply]; abel

private theorem abelianComplexGap_add₃ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V' W₁ W₂ : ℂ ⊗[ℝ] V) :
    abelianComplexGap M T U V' (W₁ + W₂) =
      abelianComplexGap M T U V' W₁ + abelianComplexGap M T U V' W₂ := by
  simp only [abelianComplexGap, map_add]; abel

private theorem abelianComplexGap_of_pure {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {U V' W : ℂ ⊗[ℝ] V} {μ : ℂ}
    (h1 : T U = μ • U) (h2 : T V' = μ • V') (h3 : T W = μ • W)
    (hb : M.bracket U V' W = 0) :
    abelianComplexGap M T U V' W = 0 := by
  simp [abelianComplexGap, h1, h2, h3, hb]

private theorem abelianComplexGap_of_mixed {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {U V' W : ℂ ⊗[ℝ] V} {a₁ a₂ a₃ : ℂ}
    (h1 : T U = a₁ • U) (h2 : T V' = a₂ • V') (h3 : T W = a₃ • W)
    (hprod : a₃ * a₂ + a₃ * a₁ + a₂ * a₁ = 1) :
    abelianComplexGap M T U V' W = 0 := by
  simp only [abelianComplexGap, h1, h2, h3, map_smul, LinearMap.smul_apply, smul_smul]
  calc
    M.bracket U V' W -
        ((a₃ * a₂) • M.bracket U V' W + (a₃ * a₁) • M.bracket U V' W +
          (a₂ * a₁) • M.bracket U V' W)
        = (1 - (a₃ * a₂ + a₃ * a₁ + a₂ * a₁)) • M.bracket U V' W := by module
    _ = 0 := by rw [hprod, sub_self, zero_smul]

/-- A real $3$-Bihom-Lie algebra `L` admits an abelian complex structure if and only if its
complexification decomposes as `L_ℂ = Q ⊕ P` into two abelian Bihom subalgebras with `P = σ(Q)`. -/
theorem exists_abelianComplexStructure_iff (L : Bihom3LieAlgebra ℝ V) :
    Nonempty { J : Module.End ℝ V // L.IsAbelianComplexStructure J } ↔
      ∃ Q P : BihomSubalgebra L.complexify,
        IsCompl Q.toSubmodule P.toSubmodule ∧
        P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap ∧
        Q.IsAbelian ∧ P.IsAbelian := by
  constructor
  · rintro ⟨⟨J, hJ⟩⟩
    exact ⟨hJ.isComplexStructure.iSubalgebra, hJ.isComplexStructure.negISubalgebra,
      hJ.isComplexStructure.iSubalgebra_isCompl,
      hJ.isComplexStructure.negISubalgebra_eq_map_conjEquiv,
      hJ.isAbelian_iSubalgebra, hJ.isAbelian_negISubalgebra⟩
  · rintro ⟨Q, P, hcompl, hPQ, hAbQ, hAbP⟩
    obtain ⟨J, hJ_eq, halm⟩ := exists_realEnd_of_isCompl hcompl hPQ
    refine ⟨⟨J, (L.isAbelianComplexStructure_baseChange_iff J).mp ?_⟩⟩
    rw [hJ_eq]
    refine ⟨halm, fun X Y Z ↦ sub_eq_zero.mp ?_⟩
    apply trilinear_eq_of_isCompl hcompl
      (fun u v w ↦ abelianComplexGap L.complexify (complexOfIsCompl hcompl) u v w = 0)
    intro X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ X₃ hX₃ Y₃ hY₃
    have h111 := abelianComplexGap_of_pure
      (complexOfIsCompl_apply_left hcompl hX₁) (complexOfIsCompl_apply_left hcompl hX₂)
      (complexOfIsCompl_apply_left hcompl hX₃) (hAbQ X₁ hX₁ X₂ hX₂ X₃ hX₃)
    have h222 := abelianComplexGap_of_pure
      (complexOfIsCompl_apply_right hcompl hY₁) (complexOfIsCompl_apply_right hcompl hY₂)
      (complexOfIsCompl_apply_right hcompl hY₃) (hAbP Y₁ hY₁ Y₂ hY₂ Y₃ hY₃)
    have h211 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_right hcompl hY₁) (complexOfIsCompl_apply_left hcompl hX₂)
      (complexOfIsCompl_apply_left hcompl hX₃) (by simp [Complex.I_mul_I])
    have h121 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_left hcompl hX₁) (complexOfIsCompl_apply_right hcompl hY₂)
      (complexOfIsCompl_apply_left hcompl hX₃) (by simp [Complex.I_mul_I])
    have h221 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_right hcompl hY₁) (complexOfIsCompl_apply_right hcompl hY₂)
      (complexOfIsCompl_apply_left hcompl hX₃) (by simp [Complex.I_mul_I])
    have h112 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_left hcompl hX₁) (complexOfIsCompl_apply_left hcompl hX₂)
      (complexOfIsCompl_apply_right hcompl hY₃) (by simp [Complex.I_mul_I])
    have h212 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_right hcompl hY₁) (complexOfIsCompl_apply_left hcompl hX₂)
      (complexOfIsCompl_apply_right hcompl hY₃) (by simp [Complex.I_mul_I])
    have h122 := abelianComplexGap_of_mixed (M := L.complexify)
      (complexOfIsCompl_apply_left hcompl hX₁) (complexOfIsCompl_apply_right hcompl hY₂)
      (complexOfIsCompl_apply_right hcompl hY₃) (by simp [Complex.I_mul_I])
    simp only [abelianComplexGap_add₁, abelianComplexGap_add₂, abelianComplexGap_add₃,
      h111, h211, h121, h221, h112, h212, h122, h222, add_zero]

end RealAbelian

/-! ### 2. Strong Abelian Complex Structures -/

section StrongAbelian

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- A *strong abelian complex structure* on a $3$-Bihom-Lie algebra `L` is an almost complex
structure `J` satisfying `[x, y, z] = -J[Jx, y, z] - J[x, Jy, z] - J[x, y, Jz]` for all
`x, y, z`. -/
@[expose] def IsStrongAbelianComplexStructure (L : Bihom3LieAlgebra R V)
    (J : Module.End R V) : Prop :=
  L.IsAlmostComplexStructure J ∧
  ∀ x y z : V,
    L.bracket x y z =
      -J (L.bracket (J x) y z) - J (L.bracket x (J y) z) - J (L.bracket x y (J z))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsStrongAbelianComplexStructure`. -/
theorem isStrongAbelianComplexStructure_def (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsStrongAbelianComplexStructure J =
      (L.IsAlmostComplexStructure J ∧
        ∀ x y z : V,
          L.bracket x y z =
            -J (L.bracket (J x) y z) - J (L.bracket x (J y) z) - J (L.bracket x y (J z))) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsStrongAbelianComplexStructure`. -/
@[simp, grind =]
theorem isStrongAbelianComplexStructure_iff (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsStrongAbelianComplexStructure J ↔
      L.IsAlmostComplexStructure J ∧
      ∀ x y z : V,
        L.bracket x y z =
          -J (L.bracket (J x) y z) - J (L.bracket x (J y) z) - J (L.bracket x y (J z)) :=
  Iff.rfl

/-- Every strong abelian complex structure on a $3$-Bihom-Lie algebra is a complex structure. -/
theorem IsStrongAbelianComplexStructure.isComplexStructure {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsStrongAbelianComplexStructure J) : L.IsComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1.1
  have h1 := hJ.2 (J x) (J y) (J z)
  simp only [hsq, map_neg, LinearMap.neg_apply] at h1
  have h2 := congrArg J (hJ.2 x y z)
  simp only [map_sub, map_neg, hsq] at h2
  rw [h2, h1]
  abel

end StrongAbelian

section StrongAbelianField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field of characteristic `≠ 2`, every strong abelian complex structure is an abelian
complex structure. -/
theorem IsStrongAbelianComplexStructure.isAbelianComplexStructure [NeZero (2 : K)]
    {L : Bihom3LieAlgebra K V} {J : Module.End K V}
    (hJ : L.IsStrongAbelianComplexStructure J) : L.IsAbelianComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1.1
  let S : V := L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z
  have hJJJ : L.bracket (J x) (J y) (J z) = J S := by
    have h := hJ.2 (J x) (J y) (J z)
    simp only [hsq, map_neg, LinearMap.neg_apply] at h
    dsimp [S]; simp only [map_add]; rw [h]; abel
  have hJ_S : J (L.bracket (J x) (J y) (J z)) = -S := by rw [hJJJ, hsq]
  have h1 := hJ.2 x (J y) (J z)
  have h2 := hJ.2 (J x) y (J z)
  have h3 := hJ.2 (J x) (J y) z
  simp only [hsq, map_neg, LinearMap.neg_apply] at h1 h2 h3
  have h0 := hJ.2 x y z
  apply cancel_two_smul (K := K)
  calc
    (2 : K) • L.bracket x y z = L.bracket x y z + L.bracket x y z := two_smul K _
    _ = (S + S + S) -
          (L.bracket x (J y) (J z) + L.bracket (J x) y (J z) + L.bracket (J x) (J y) z) := by
          rw [h0, h1, h2, h3, hJ_S]; abel
    _ = (S + S + S) - S := rfl
    _ = S + S := by abel
    _ = (2 : K) • S := (two_smul K S).symm

end StrongAbelianField

section RealStrongAbelian

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

/-- A strong abelian complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on
`L.complexify`. -/
theorem IsStrongAbelianComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) :
    L.complexify.IsStrongAbelianComplexStructure (J.baseChange ℂ) := by
  refine ⟨hJ.1.baseChange, fun X Y Z ↦ ?_⟩
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃
    simp [← tmul_neg, ← tmul_sub, hJ.2 x₁ x₂ x₃]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]; abel

/-- `J.baseChange ℂ` is a strong abelian complex structure on `L.complexify` iff `J` is one on
`L`. -/
theorem isStrongAbelianComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V)
    (J : Module.End ℝ V) :
    L.complexify.IsStrongAbelianComplexStructure (J.baseChange ℂ) ↔
      L.IsStrongAbelianComplexStructure J := by
  refine ⟨fun ⟨halm, hbr⟩ ↦
    ⟨(L.isAlmostComplexStructure_baseChange_iff J).mp halm, fun x y z ↦ ?_⟩,
    IsStrongAbelianComplexStructure.baseChange⟩
  apply realEmbed_injective
  simpa [realEmbed_apply, ← tmul_neg, ← tmul_sub] using
    hbr ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)

private theorem strongAbelian_mem_eigenspace_of_sum {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {c : ℂ}
    {U V' W : ℂ ⊗[ℝ] V}
    (hsum : L.complexify.bracket (J.baseChange ℂ U) V' W +
      L.complexify.bracket U (J.baseChange ℂ V') W +
      L.complexify.bracket U V' (J.baseChange ℂ W) = c • L.complexify.bracket U V' W) :
    L.complexify.bracket U V' W ∈ Module.End.eigenspace (J.baseChange ℂ) c := by
  rw [Module.End.mem_eigenspace_iff]
  have hJC := hJ.baseChange
  have h38 := hJC.2 U V' W
  have heq : L.complexify.bracket U V' W = -(c • J.baseChange ℂ (L.complexify.bracket U V' W)) := by
    calc
      L.complexify.bracket U V' W
          = -J.baseChange ℂ (L.complexify.bracket (J.baseChange ℂ U) V' W +
              L.complexify.bracket U (J.baseChange ℂ V') W +
              L.complexify.bracket U V' (J.baseChange ℂ W)) := by
            rw [map_add, map_add, h38]; abel
      _ = -J.baseChange ℂ (c • L.complexify.bracket U V' W) := by rw [hsum]
      _ = -(c • J.baseChange ℂ (L.complexify.bracket U V' W)) := by rw [map_smul]
  calc
    J.baseChange ℂ (L.complexify.bracket U V' W)
        = J.baseChange ℂ (-(c • J.baseChange ℂ (L.complexify.bracket U V' W))) := by
          nth_rw 1 [heq]
    _ = -(c • J.baseChange ℂ (J.baseChange ℂ (L.complexify.bracket U V' W))) := by
          rw [map_neg, map_smul]
    _ = c • L.complexify.bracket U V' W := by
          rw [apply_sq_eq_neg hJC.1.1, smul_neg, neg_neg]

/-- For a strong abelian complex structure, `[L_i, L_i, L_{-i}] ⊆ L_i`. -/
theorem IsStrongAbelianComplexStructure.bracket_i_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {X₁ X₂ Y₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket X₁ X₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hX₁, Module.End.mem_eigenspace_iff.mp hX₂,
    Module.End.mem_eigenspace_iff.mp hY₃]
  simp only [neg_smul, map_neg, map_smul, LinearMap.smul_apply]; abel

/-- For a strong abelian complex structure, `[L_i, L_{-i}, L_i] ⊆ L_i`. -/
theorem IsStrongAbelianComplexStructure.bracket_i_neg_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {X₁ Y₂ X₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket X₁ Y₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hX₁, Module.End.mem_eigenspace_iff.mp hY₂,
    Module.End.mem_eigenspace_iff.mp hX₃]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]; abel

/-- For a strong abelian complex structure, `[L_{-i}, L_i, L_i] ⊆ L_i`. -/
theorem IsStrongAbelianComplexStructure.bracket_neg_i_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {Y₁ X₂ X₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket Y₁ X₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hY₁, Module.End.mem_eigenspace_iff.mp hX₂,
    Module.End.mem_eigenspace_iff.mp hX₃]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]; abel

/-- For a strong abelian complex structure, `[L_{-i}, L_{-i}, L_i] ⊆ L_{-i}`. -/
theorem IsStrongAbelianComplexStructure.bracket_neg_i_neg_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {Y₁ Y₂ X₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket Y₁ Y₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hY₁, Module.End.mem_eigenspace_iff.mp hY₂,
    Module.End.mem_eigenspace_iff.mp hX₃]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]; abel

/-- For a strong abelian complex structure, `[L_{-i}, L_i, L_{-i}] ⊆ L_{-i}`. -/
theorem IsStrongAbelianComplexStructure.bracket_neg_i_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {Y₁ X₂ Y₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket Y₁ X₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hY₁, Module.End.mem_eigenspace_iff.mp hX₂,
    Module.End.mem_eigenspace_iff.mp hY₃]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]; abel

/-- For a strong abelian complex structure, `[L_i, L_{-i}, L_{-i}] ⊆ L_{-i}`. -/
theorem IsStrongAbelianComplexStructure.bracket_i_neg_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrongAbelianComplexStructure J) {X₁ Y₂ Y₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket X₁ Y₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  apply strongAbelian_mem_eigenspace_of_sum hJ
  rw [Module.End.mem_eigenspace_iff.mp hX₁, Module.End.mem_eigenspace_iff.mp hY₂,
    Module.End.mem_eigenspace_iff.mp hY₃]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]; abel

private def strongAbelianGap (M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V))
    (T : Module.End ℂ (ℂ ⊗[ℝ] V)) (U V' W : ℂ ⊗[ℝ] V) : ℂ ⊗[ℝ] V :=
  M.bracket U V' W +
    (T (M.bracket (T U) V' W) + T (M.bracket U (T V') W) + T (M.bracket U V' (T W)))

private theorem strongAbelianGap_add₁ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U₁ U₂ V' W : ℂ ⊗[ℝ] V) :
    strongAbelianGap M T (U₁ + U₂) V' W =
      strongAbelianGap M T U₁ V' W + strongAbelianGap M T U₂ V' W := by
  simp only [strongAbelianGap, map_add, LinearMap.add_apply]; abel

private theorem strongAbelianGap_add₂ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V₁ V₂ W : ℂ ⊗[ℝ] V) :
    strongAbelianGap M T U (V₁ + V₂) W =
      strongAbelianGap M T U V₁ W + strongAbelianGap M T U V₂ W := by
  simp only [strongAbelianGap, map_add, LinearMap.add_apply]; abel

private theorem strongAbelianGap_add₃ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V' W₁ W₂ : ℂ ⊗[ℝ] V) :
    strongAbelianGap M T U V' (W₁ + W₂) =
      strongAbelianGap M T U V' W₁ + strongAbelianGap M T U V' W₂ := by
  simp only [strongAbelianGap, map_add]; abel

private theorem strongAbelianGap_of_pure {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {U V' W : ℂ ⊗[ℝ] V} {μ : ℂ}
    (h1 : T U = μ • U) (h2 : T V' = μ • V') (h3 : T W = μ • W)
    (hb : M.bracket U V' W = 0) :
    strongAbelianGap M T U V' W = 0 := by
  simp [strongAbelianGap, h1, h2, h3, hb]

private theorem strongAbelianGap_of_mixed {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {U V' W : ℂ ⊗[ℝ] V} {a₁ a₂ a₃ c : ℂ}
    (h1 : T U = a₁ • U) (h2 : T V' = a₂ • V') (h3 : T W = a₃ • W)
    (hb : T (M.bracket U V' W) = c • M.bracket U V' W)
    (hsum : 1 + (a₁ * c + a₂ * c + a₃ * c) = 0) :
    strongAbelianGap M T U V' W = 0 := by
  simp only [strongAbelianGap, h1, h2, h3, map_smul, LinearMap.smul_apply, hb, smul_smul]
  calc
    M.bracket U V' W +
        ((a₁ * c) • M.bracket U V' W + (a₂ * c) • M.bracket U V' W +
          (a₃ * c) • M.bracket U V' W)
        = (1 + (a₁ * c + a₂ * c + a₃ * c)) • M.bracket U V' W := by module
    _ = 0 := by rw [hsum, zero_smul]

/-- A real $3$-Bihom-Lie algebra `L` admits a strong abelian complex structure if and only if
`L_ℂ = Q ⊕ P` for abelian Bihom subalgebras `Q` and `P = σ(Q)` satisfying the six mixed-bracket
inclusions `[Q,Q,P], [Q,P,Q], [P,Q,Q] ⊆ Q` and `[P,P,Q], [P,Q,P], [Q,P,P] ⊆ P`. -/
theorem exists_strongAbelianComplexStructure_iff (L : Bihom3LieAlgebra ℝ V) :
    Nonempty { J : Module.End ℝ V // L.IsStrongAbelianComplexStructure J } ↔
      ∃ Q P : BihomSubalgebra L.complexify,
        IsCompl Q.toSubmodule P.toSubmodule ∧
        P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap ∧
        Q.IsAbelian ∧ P.IsAbelian ∧
        (∀ X₁ ∈ Q, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket X₁ X₂ Y₃ ∈ Q) ∧
        (∀ X₁ ∈ Q, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket X₁ Y₂ X₃ ∈ Q) ∧
        (∀ Y₁ ∈ P, ∀ X₂ ∈ Q, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ X₂ X₃ ∈ Q) ∧
        (∀ Y₁ ∈ P, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ Y₂ X₃ ∈ P) ∧
        (∀ Y₁ ∈ P, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket Y₁ X₂ Y₃ ∈ P) ∧
        (∀ X₁ ∈ Q, ∀ Y₂ ∈ P, ∀ Y₃ ∈ P, L.complexify.bracket X₁ Y₂ Y₃ ∈ P) := by
  constructor
  · rintro ⟨⟨J, hJ⟩⟩
    have hAb := hJ.isAbelianComplexStructure
    have hC := hAb.isComplexStructure
    let p := @IsComplexStructure.mem_iSubalgebra _ _ _ L J hC
    let m := @IsComplexStructure.mem_negISubalgebra _ _ _ L J hC
    exact ⟨hC.iSubalgebra, hC.negISubalgebra,
      hC.iSubalgebra_isCompl, hC.negISubalgebra_eq_map_conjEquiv,
      hAb.isAbelian_iSubalgebra, hAb.isAbelian_negISubalgebra,
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_i_i_neg_i_mem (p.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_i_neg_i_i_mem (p.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_neg_i_i_i_mem (m.mp h₁) (p.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_neg_i_neg_i_i_mem (m.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_neg_i_i_neg_i_mem (m.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_i_neg_i_neg_i_mem (p.mp h₁) (m.mp h₂) (m.mp h₃))⟩
  · rintro ⟨Q, P, hcompl, hPQ, hAbQ, hAbP, h112, h121, h211, h221, h212, h122⟩
    obtain ⟨J, hJ_eq, halm⟩ := exists_realEnd_of_isCompl hcompl hPQ
    let Jℂ := complexOfIsCompl hcompl
    refine ⟨⟨J, (L.isStrongAbelianComplexStructure_baseChange_iff J).mp ?_⟩⟩
    rw [hJ_eq]
    refine ⟨halm, fun X Y Z ↦ ?_⟩
    suffices hgap : strongAbelianGap L.complexify Jℂ X Y Z = 0 by
      calc
        L.complexify.bracket X Y Z
            = strongAbelianGap L.complexify Jℂ X Y Z +
                (-Jℂ (L.complexify.bracket (Jℂ X) Y Z) -
                  Jℂ (L.complexify.bracket X (Jℂ Y) Z) -
                  Jℂ (L.complexify.bracket X Y (Jℂ Z))) := by
              dsimp [strongAbelianGap]; abel
        _ = -Jℂ (L.complexify.bracket (Jℂ X) Y Z) -
              Jℂ (L.complexify.bracket X (Jℂ Y) Z) -
              Jℂ (L.complexify.bracket X Y (Jℂ Z)) := by
              rw [hgap, zero_add]
    apply trilinear_eq_of_isCompl hcompl (fun u v w ↦ strongAbelianGap L.complexify Jℂ u v w = 0)
    intro X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ X₃ hX₃ Y₃ hY₃
    let hL : ∀ {X}, X ∈ Q.toSubmodule → Jℂ X = Complex.I • X :=
      fun hX ↦ complexOfIsCompl_apply_left hcompl hX
    let hR : ∀ {Y}, Y ∈ P.toSubmodule → Jℂ Y = (-Complex.I) • Y :=
      fun hY ↦ complexOfIsCompl_apply_right hcompl hY
    have g111 := strongAbelianGap_of_pure (hL hX₁) (hL hX₂) (hL hX₃)
      (hAbQ X₁ hX₁ X₂ hX₂ X₃ hX₃)
    have g222 := strongAbelianGap_of_pure (hR hY₁) (hR hY₂) (hR hY₃)
      (hAbP Y₁ hY₁ Y₂ hY₂ Y₃ hY₃)
    have g112 := strongAbelianGap_of_mixed (hL hX₁) (hL hX₂) (hR hY₃)
      (hL (h112 X₁ hX₁ X₂ hX₂ Y₃ hY₃)) (by simp [Complex.I_mul_I])
    have g121 := strongAbelianGap_of_mixed (hL hX₁) (hR hY₂) (hL hX₃)
      (hL (h121 X₁ hX₁ Y₂ hY₂ X₃ hX₃)) (by simp [Complex.I_mul_I])
    have g211 := strongAbelianGap_of_mixed (hR hY₁) (hL hX₂) (hL hX₃)
      (hL (h211 Y₁ hY₁ X₂ hX₂ X₃ hX₃)) (by simp [Complex.I_mul_I])
    have g221 := strongAbelianGap_of_mixed (hR hY₁) (hR hY₂) (hL hX₃)
      (hR (h221 Y₁ hY₁ Y₂ hY₂ X₃ hX₃)) (by simp [Complex.I_mul_I])
    have g212 := strongAbelianGap_of_mixed (hR hY₁) (hL hX₂) (hR hY₃)
      (hR (h212 Y₁ hY₁ X₂ hX₂ Y₃ hY₃)) (by simp [Complex.I_mul_I])
    have g122 := strongAbelianGap_of_mixed (hL hX₁) (hR hY₂) (hR hY₃)
      (hR (h122 X₁ hX₁ Y₂ hY₂ Y₃ hY₃)) (by simp [Complex.I_mul_I])
    simp only [strongAbelianGap_add₁, strongAbelianGap_add₂, strongAbelianGap_add₃,
      g111, g211, g121, g221, g112, g212, g122, g222, add_zero]

end RealStrongAbelian

/-! ### 3. Perfect Complex Structures -/

section Perfect

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- A *perfect complex structure* on a $3$-Bihom-Lie algebra `L` is an almost complex structure
`J` satisfying `J [x, y, z] = -[J x, J y, J z]` for all `x, y, z`. -/
@[expose] def IsPerfectComplexStructure (L : Bihom3LieAlgebra R V) (J : Module.End R V) : Prop :=
  L.IsAlmostComplexStructure J ∧
  ∀ x y z : V, J (L.bracket x y z) = -L.bracket (J x) (J y) (J z)

/-- Definitional unfolding of `Bihom3LieAlgebra.IsPerfectComplexStructure`. -/
theorem isPerfectComplexStructure_def (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsPerfectComplexStructure J =
      (L.IsAlmostComplexStructure J ∧
        ∀ x y z : V, J (L.bracket x y z) = -L.bracket (J x) (J y) (J z)) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsPerfectComplexStructure`. -/
@[simp, grind =]
theorem isPerfectComplexStructure_iff (L : Bihom3LieAlgebra R V) (J : Module.End R V) :
    L.IsPerfectComplexStructure J ↔
      L.IsAlmostComplexStructure J ∧
      ∀ x y z : V, J (L.bracket x y z) = -L.bracket (J x) (J y) (J z) :=
  Iff.rfl

/-- Every perfect complex structure on a $3$-Bihom-Lie algebra is a complex structure. -/
theorem IsPerfectComplexStructure.isComplexStructure {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsPerfectComplexStructure J) : L.IsComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1.1
  rw [← hJ.2 x y z, hJ.2 (J x) (J y) z, hJ.2 x (J y) (J z), hJ.2 (J x) y (J z)]
  simp only [hsq, map_neg, LinearMap.neg_apply, neg_neg]
  abel

/-- When the twisting maps `α` and `β` are surjective, every strict complex structure on a
$3$-Bihom-Lie algebra is a perfect complex structure. -/
theorem IsStrictComplexStructure.isPerfectComplexStructure {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    L.IsPerfectComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq := apply_sq_eq_neg hJ.1.1 (L.bracket x y (J z))
  calc
    J (L.bracket x y z)
        = L.bracket x y (J z) := hJ.bracket_right hα hβ x y z
    _ = -J (J (L.bracket x y (J z))) := by rw [hsq, neg_neg]
    _ = -J (L.bracket x (J y) (J z)) := by rw [← hJ.bracket_mid hα hβ x y (J z)]
    _ = -L.bracket (J x) (J y) (J z) := by rw [hJ.2 x (J y) (J z)]

end Perfect

section RealPerfect

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

/-- A perfect complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on
`L.complexify`. -/
theorem IsPerfectComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsPerfectComplexStructure J) :
    L.complexify.IsPerfectComplexStructure (J.baseChange ℂ) := by
  refine ⟨hJ.1.baseChange, fun X Y Z ↦ ?_⟩
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃
    simp [← tmul_neg, hJ.2 x₁ x₂ x₃]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]; abel

/-- `J.baseChange ℂ` is a perfect complex structure on `L.complexify` iff `J` is one on `L`. -/
theorem isPerfectComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    L.complexify.IsPerfectComplexStructure (J.baseChange ℂ) ↔ L.IsPerfectComplexStructure J := by
  refine ⟨fun ⟨halm, hbr⟩ ↦
    ⟨(L.isAlmostComplexStructure_baseChange_iff J).mp halm, fun x y z ↦ ?_⟩,
    IsPerfectComplexStructure.baseChange⟩
  apply realEmbed_injective
  simpa [realEmbed_apply, ← tmul_neg] using
    hbr ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)

private theorem perfect_mem_eigenspace_of_prod {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsPerfectComplexStructure J) {a₁ a₂ a₃ c : ℂ} {U V' W : ℂ ⊗[ℝ] V}
    (h1 : J.baseChange ℂ U = a₁ • U) (h2 : J.baseChange ℂ V' = a₂ • V')
    (h3 : J.baseChange ℂ W = a₃ • W) (hprod : -(a₃ * (a₂ * a₁)) = c) :
    L.complexify.bracket U V' W ∈ Module.End.eigenspace (J.baseChange ℂ) c := by
  rw [Module.End.mem_eigenspace_iff, hJ.baseChange.2, h1, h2, h3]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← neg_smul, hprod]

/-- For a perfect complex structure, `[L_i, L_i, L_{-i}] ⊆ L_{-i}`. -/
theorem IsPerfectComplexStructure.bracket_i_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {X₁ X₂ Y₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket X₁ X₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hX₁)
    (Module.End.mem_eigenspace_iff.mp hX₂) (Module.End.mem_eigenspace_iff.mp hY₃)
    (by simp [Complex.I_mul_I])

/-- For a perfect complex structure, `[L_i, L_{-i}, L_i] ⊆ L_{-i}`. -/
theorem IsPerfectComplexStructure.bracket_i_neg_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {X₁ Y₂ X₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket X₁ Y₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hX₁)
    (Module.End.mem_eigenspace_iff.mp hY₂) (Module.End.mem_eigenspace_iff.mp hX₃)
    (by rw [mul_comm Complex.I (-Complex.I * Complex.I)]; simp [Complex.I_mul_I])

/-- For a perfect complex structure, `[L_{-i}, L_i, L_i] ⊆ L_{-i}`. -/
theorem IsPerfectComplexStructure.bracket_neg_i_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {Y₁ X₂ X₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket Y₁ X₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hY₁)
    (Module.End.mem_eigenspace_iff.mp hX₂) (Module.End.mem_eigenspace_iff.mp hX₃)
    (by rw [← mul_assoc, Complex.I_mul_I]; simp)

/-- For a perfect complex structure, `[L_{-i}, L_{-i}, L_i] ⊆ L_i`. -/
theorem IsPerfectComplexStructure.bracket_neg_i_neg_i_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {Y₁ Y₂ X₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket Y₁ Y₂ X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hY₁)
    (Module.End.mem_eigenspace_iff.mp hY₂) (Module.End.mem_eigenspace_iff.mp hX₃)
    (by simp [Complex.I_mul_I])

/-- For a perfect complex structure, `[L_{-i}, L_i, L_{-i}] ⊆ L_i`. -/
theorem IsPerfectComplexStructure.bracket_neg_i_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {Y₁ X₂ Y₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket Y₁ X₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hY₁)
    (Module.End.mem_eigenspace_iff.mp hX₂) (Module.End.mem_eigenspace_iff.mp hY₃)
    (by rw [← mul_assoc]; simp [Complex.I_mul_I])

/-- For a perfect complex structure, `[L_i, L_{-i}, L_{-i}] ⊆ L_i`. -/
theorem IsPerfectComplexStructure.bracket_i_neg_i_neg_i_mem {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsPerfectComplexStructure J) {X₁ Y₂ Y₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket X₁ Y₂ Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  perfect_mem_eigenspace_of_prod hJ (Module.End.mem_eigenspace_iff.mp hX₁)
    (Module.End.mem_eigenspace_iff.mp hY₂) (Module.End.mem_eigenspace_iff.mp hY₃)
    (by rw [← mul_assoc]; simp [Complex.I_mul_I])

private def perfectComplexGap (M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V))
    (T : Module.End ℂ (ℂ ⊗[ℝ] V)) (U V' W : ℂ ⊗[ℝ] V) : ℂ ⊗[ℝ] V :=
  T (M.bracket U V' W) + M.bracket (T U) (T V') (T W)

private theorem perfectComplexGap_add₁ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U₁ U₂ V' W : ℂ ⊗[ℝ] V) :
    perfectComplexGap M T (U₁ + U₂) V' W =
      perfectComplexGap M T U₁ V' W + perfectComplexGap M T U₂ V' W := by
  simp only [perfectComplexGap, map_add, LinearMap.add_apply]; abel

private theorem perfectComplexGap_add₂ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V₁ V₂ W : ℂ ⊗[ℝ] V) :
    perfectComplexGap M T U (V₁ + V₂) W =
      perfectComplexGap M T U V₁ W + perfectComplexGap M T U V₂ W := by
  simp only [perfectComplexGap, map_add, LinearMap.add_apply]; abel

private theorem perfectComplexGap_add₃ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (U V' W₁ W₂ : ℂ ⊗[ℝ] V) :
    perfectComplexGap M T U V' (W₁ + W₂) =
      perfectComplexGap M T U V' W₁ + perfectComplexGap M T U V' W₂ := by
  simp only [perfectComplexGap, map_add]; abel

private theorem perfectComplexGap_of_term {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {U V' W : ℂ ⊗[ℝ] V} {a₁ a₂ a₃ c : ℂ}
    (h1 : T U = a₁ • U) (h2 : T V' = a₂ • V') (h3 : T W = a₃ • W)
    (hb : T (M.bracket U V' W) = c • M.bracket U V' W)
    (hc : c + a₃ * (a₂ * a₁) = 0) :
    perfectComplexGap M T U V' W = 0 := by
  simp only [perfectComplexGap, h1, h2, h3, hb, map_smul, LinearMap.smul_apply, smul_smul]
  rw [← add_smul, hc, zero_smul]

/-- A real $3$-Bihom-Lie algebra `L` admits a perfect complex structure if and only if
`L_ℂ = Q ⊕ P` for Bihom subalgebras `Q` and `P = σ(Q)` satisfying the six parity-swapping
inclusions `[Q,Q,P], [Q,P,Q], [P,Q,Q] ⊆ P` and `[P,P,Q], [P,Q,P], [Q,P,P] ⊆ Q`. -/
theorem exists_perfectComplexStructure_iff (L : Bihom3LieAlgebra ℝ V) :
    Nonempty { J : Module.End ℝ V // L.IsPerfectComplexStructure J } ↔
      ∃ Q P : BihomSubalgebra L.complexify,
        IsCompl Q.toSubmodule P.toSubmodule ∧
        P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap ∧
        (∀ X₁ ∈ Q, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket X₁ X₂ Y₃ ∈ P) ∧
        (∀ X₁ ∈ Q, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket X₁ Y₂ X₃ ∈ P) ∧
        (∀ Y₁ ∈ P, ∀ X₂ ∈ Q, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ X₂ X₃ ∈ P) ∧
        (∀ Y₁ ∈ P, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ Y₂ X₃ ∈ Q) ∧
        (∀ Y₁ ∈ P, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket Y₁ X₂ Y₃ ∈ Q) ∧
        (∀ X₁ ∈ Q, ∀ Y₂ ∈ P, ∀ Y₃ ∈ P, L.complexify.bracket X₁ Y₂ Y₃ ∈ Q) := by
  constructor
  · rintro ⟨⟨J, hJ⟩⟩
    have hC := hJ.isComplexStructure
    let p := @IsComplexStructure.mem_iSubalgebra _ _ _ L J hC
    let m := @IsComplexStructure.mem_negISubalgebra _ _ _ L J hC
    exact ⟨hC.iSubalgebra, hC.negISubalgebra,
      hC.iSubalgebra_isCompl, hC.negISubalgebra_eq_map_conjEquiv,
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_i_i_neg_i_mem (p.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_i_neg_i_i_mem (p.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hJ.bracket_neg_i_i_i_mem (m.mp h₁) (p.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_neg_i_neg_i_i_mem (m.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_neg_i_i_neg_i_mem (m.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hJ.bracket_i_neg_i_neg_i_mem (p.mp h₁) (m.mp h₂) (m.mp h₃))⟩
  · rintro ⟨Q, P, hcompl, hPQ, h112, h121, h211, h221, h212, h122⟩
    obtain ⟨J, hJ_eq, halm⟩ := exists_realEnd_of_isCompl hcompl hPQ
    refine ⟨⟨J, (L.isPerfectComplexStructure_baseChange_iff J).mp ?_⟩⟩
    rw [hJ_eq]
    refine ⟨halm, fun X Y Z ↦ eq_neg_of_add_eq_zero_left ?_⟩
    apply trilinear_eq_of_isCompl hcompl
      (fun u v w ↦ perfectComplexGap L.complexify (complexOfIsCompl hcompl) u v w = 0)
    intro X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ X₃ hX₃ Y₃ hY₃
    let qL : ∀ {X}, X ∈ Q.toSubmodule → complexOfIsCompl hcompl X = Complex.I • X :=
      fun hX ↦ complexOfIsCompl_apply_left hcompl hX
    let pR : ∀ {Y}, Y ∈ P.toSubmodule → complexOfIsCompl hcompl Y = (-Complex.I) • Y :=
      fun hY ↦ complexOfIsCompl_apply_right hcompl hY
    have g111 := perfectComplexGap_of_term (qL hX₁) (qL hX₂) (qL hX₃)
      (qL (Q.bracket_mem hX₁ hX₂ hX₃)) (by simp [Complex.I_mul_I])
    have g222 := perfectComplexGap_of_term (pR hY₁) (pR hY₂) (pR hY₃)
      (pR (P.bracket_mem hY₁ hY₂ hY₃)) (by simp [Complex.I_mul_I])
    have g112 := perfectComplexGap_of_term (qL hX₁) (qL hX₂) (pR hY₃)
      (pR (h112 X₁ hX₁ X₂ hX₂ Y₃ hY₃)) (by rw [← mul_assoc]; simp [Complex.I_mul_I])
    have g121 := perfectComplexGap_of_term (qL hX₁) (pR hY₂) (qL hX₃)
      (pR (h121 X₁ hX₁ Y₂ hY₂ X₃ hX₃)) (by simp [Complex.I_mul_I])
    have g211 := perfectComplexGap_of_term (pR hY₁) (qL hX₂) (qL hX₃)
      (pR (h211 Y₁ hY₁ X₂ hX₂ X₃ hX₃)) (by simp [Complex.I_mul_I])
    have g221 := perfectComplexGap_of_term (pR hY₁) (pR hY₂) (qL hX₃)
      (qL (h221 Y₁ hY₁ Y₂ hY₂ X₃ hX₃)) (by rw [← mul_assoc]; simp [Complex.I_mul_I])
    have g212 := perfectComplexGap_of_term (pR hY₁) (qL hX₂) (pR hY₃)
      (qL (h212 Y₁ hY₁ X₂ hX₂ Y₃ hY₃)) (by rw [← mul_assoc]; simp [Complex.I_mul_I])
    have g122 := perfectComplexGap_of_term (qL hX₁) (pR hY₂) (pR hY₃)
      (qL (h122 X₁ hX₁ Y₂ hY₂ Y₃ hY₃)) (by simp [Complex.I_mul_I])
    simp only [perfectComplexGap_add₁, perfectComplexGap_add₂, perfectComplexGap_add₃,
      g111, g211, g121, g221, g112, g212, g122, g222, add_zero]

end RealPerfect

end Bihom3LieAlgebra

end Papers.arxiv_2101_01113
