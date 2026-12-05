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

/-!
# Complex Product Structures and Correspondence over `ℂ` on $3$-Bihom-Lie Algebras

This module formalizes Section 4.6 of Juan Li, Ying Hou, and Liangyun Chen, *Product and complex
structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`):

1. **Product vs. complex structures on complex $3$-Bihom-Lie algebras**: proof that if `E` is a
   product structure on a complex $3$-Bihom-Lie algebra `L`, then `J = i • E` is a `ℂ`-linear
   complex structure (`IsProductStructure.isComplexStructure_I_smul`), together with the adjusted
   converse (`IsComplexStructure.isProductStructure_neg_I_smul`) and characterization
   (`isProductStructure_iff_isComplexStructure_I_smul`,
   `isProductStructure_iff_isComplexStructure_I_smul_of_ne`) accounting for `E ≠ ±1`.
2. **Complex product structures**: `Bihom3LieAlgebra.IsComplexProductStructure`, eigenspace
   swapping `J(L₊) = L₋` and `J(L₋) = L₊` (`IsComplexProductStructure.map_plusSubmodule`,
   `IsComplexProductStructure.map_minusSubmodule`), and direct-sum characterizations
   `exists_complexProductStructure_iff` and `exists_complexProductStructure_iff_of_nontrivial`.

## Main declarations

- `Bihom3LieAlgebra.IsProductStructure.isComplexStructure_I_smul`,
  `Bihom3LieAlgebra.IsComplexStructure.isProductStructure_neg_I_smul`,
  `Bihom3LieAlgebra.isProductStructure_iff_isComplexStructure_I_smul`,
  `Bihom3LieAlgebra.isProductStructure_iff_isComplexStructure_I_smul_of_ne`: correspondence
  between product structures and `ℂ`-linear complex structures on complex $3$-Bihom-Lie algebras.
- `Bihom3LieAlgebra.IsComplexProductStructure`,
  `Bihom3LieAlgebra.IsComplexProductStructure.map_plusSubmodule`,
  `Bihom3LieAlgebra.IsComplexProductStructure.map_minusSubmodule`: complex product structures and
  their `±1`-eigenspace exchange properties.
- `Bihom3LieAlgebra.exists_complexProductStructure_iff`,
  `Bihom3LieAlgebra.exists_complexProductStructure_iff_of_nontrivial`: characterization of
  $3$-Bihom-Lie algebras admitting a complex product structure via `L = L₊ ⊕ L₋` with
  `J(L₊) = L₋`.

## Source correspondence

From `main.tex` (Section 4.6, `arXiv:2101.01113v1`):
- Prop. 4.23 (`\label{4.23}`, l. 945, repaired): `IsProductStructure.isComplexStructure_I_smul`,
  `IsComplexStructure.isProductStructure_neg_I_smul`,
  `isProductStructure_iff_isComplexStructure_I_smul`,
  `isProductStructure_iff_isComplexStructure_I_smul_of_ne`.
- Def. 4.24 (l. 967): `IsComplexProductStructure`.
- Rem. 4.25 (`\label{re4}`, l. 971): `IsComplexProductStructure.apply_mem_minusSubmodule`,
  `IsComplexProductStructure.apply_mem_plusSubmodule`,
  `IsComplexProductStructure.map_plusSubmodule`, `IsComplexProductStructure.map_minusSubmodule`.
- Thm. 4.26 (l. 977): `exists_complexProductStructure_iff`,
  `exists_complexProductStructure_iff_of_nontrivial`.

## Formalization notes

In Proposition 4.23 (`main.tex`, lines 945–948), the converse
implication requires `E ≠ 1` and `E ≠ -1` (equivalently `J ≠ ±i • 1`): Definition 3.1 excludes
`E = ±1` from almost product structures, whereas Definition 4.1 places no exclusion on `J = ±i • 1`
over `ℂ`. On any nontrivial complex $3$-Bihom-Lie algebra, `J = i • 1` is a complex structure while
`E = -i • J = 1` is not a product structure (see `Papers/arxiv-2101.01113/ComplexExamples.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

namespace Bihom3LieAlgebra

private theorem apply_sq_eq_neg {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]
    [Module R V] {J : Module.End R V} (hsq : J ^ 2 = -1) (w : V) : J (J w) = -w := by
  simpa [pow_two, mul_apply_eq_comp] using LinearMap.congr_fun hsq w

/-! ### 1. Product vs. Complex Structures on Complex $3$-Bihom-Lie Algebras -/

section ComplexAlgebraCorrespondence

variable {W : Type v} [AddCommGroup W] [Module ℂ W]

private theorem smul_three_bracket {L : Bihom3LieAlgebra ℂ W} (c : ℂ) (hc : c * c = -1)
    (u v w : W) :
    L.bracket (c • u) (c • v) (c • w) = (-c) • L.bracket u v w := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [hc, mul_neg, mul_one]

private theorem smul_two_end_bracket {L : Bihom3LieAlgebra ℂ W} {T : Module.End ℂ W}
    (c : ℂ) (hc : c * c = -1) (u v w : W) :
    c • T (L.bracket (c • u) (c • v) w) = (-c) • T (L.bracket u v w) ∧
    c • T (L.bracket u (c • v) (c • w)) = (-c) • T (L.bracket u v w) ∧
    c • T (L.bracket (c • u) v (c • w)) = (-c) • T (L.bracket u v w) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [hc, mul_neg, mul_one]

/-- On a complex $3$-Bihom-Lie algebra `L`, if `E` is a product structure then `J = i • E` is a
`ℂ`-linear complex structure. -/
theorem IsProductStructure.isComplexStructure_I_smul {L : Bihom3LieAlgebra ℂ W}
    {E : Module.End ℂ W} (hE : L.IsProductStructure E) :
    L.IsComplexStructure (Complex.I • E) := by
  let c : ℂ := Complex.I
  have hc : c * c = -1 := Complex.I_mul_I
  have hsq : (c • E) ^ 2 = -1 := by
    ext x
    have hEx := apply_sq_eq_self_of_sq_eq_one hE.1.1 x
    simp [pow_two, mul_apply_eq_comp, smul_smul, hc, hEx]
  have hα : L.alpha.comp (c • E) = (c • E).comp L.alpha := by
    rw [LinearMap.comp_smul, hE.1.2.2.2.1, LinearMap.smul_comp]
  have hβ : L.beta.comp (c • E) = (c • E).comp L.beta := by
    rw [LinearMap.comp_smul, hE.1.2.2.2.2, LinearMap.smul_comp]
  refine ⟨⟨hsq, hα, hβ⟩, fun x y z ↦ ?_⟩
  have ht1' : (c • E) (L.bracket ((c • E) x) ((c • E) y) z) =
      (-c) • E (L.bracket (E x) (E y) z) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := E) c hc (E x) (E y) z).1
  have ht2' : (c • E) (L.bracket x ((c • E) y) ((c • E) z)) =
      (-c) • E (L.bracket x (E y) (E z)) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := E) c hc x (E y) (E z)).2.1
  have ht3' : (c • E) (L.bracket ((c • E) x) y ((c • E) z)) =
      (-c) • E (L.bracket (E x) y (E z)) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := E) c hc (E x) y (E z)).2.2
  have h3 := smul_three_bracket (L := L) c hc (E x) (E y) (E z)
  rw [ht1', ht2', ht3']
  simp only [LinearMap.smul_apply]
  rw [h3, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    map_smul, neg_smul, neg_neg, hE.2 x y z]
  module

/-- On a complex $3$-Bihom-Lie algebra `L`, if `J` is a `ℂ`-linear complex structure with
`J ≠ ±i • 1`, then `E = (-i) • J` is a product structure on `L`. -/
theorem IsComplexStructure.isProductStructure_neg_I_smul {L : Bihom3LieAlgebra ℂ W}
    {J : Module.End ℂ W} (hJ : L.IsComplexStructure J)
    (hneI : J ≠ Complex.I • (1 : Module.End ℂ W))
    (hnenegI : J ≠ ((-Complex.I : ℂ) • (1 : Module.End ℂ W))) :
    L.IsProductStructure ((-Complex.I : ℂ) • J) := by
  let c : ℂ := -Complex.I
  have hc : c * c = -1 := by simp [c, Complex.I_mul_I]
  have hsq : (c • J) ^ 2 = 1 := by
    ext x
    have hJx := apply_sq_eq_neg hJ.1.1 x
    simp [pow_two, mul_apply_eq_comp, smul_smul, hc, hJx]
  have hne1 : c • J ≠ 1 := by
    intro h
    apply hneI
    have h1 := congrArg (fun T : Module.End ℂ W ↦ Complex.I • T) h
    simpa [c, smul_smul, Complex.I_mul_I] using h1
  have hneneg1 : c • J ≠ -1 := by
    intro h
    apply hnenegI
    have h1 := congrArg (fun T : Module.End ℂ W ↦ Complex.I • T) h
    simpa [c, smul_smul, Complex.I_mul_I, neg_smul] using h1
  have hα : L.alpha.comp (c • J) = (c • J).comp L.alpha := by
    rw [LinearMap.comp_smul, hJ.1.2.1, LinearMap.smul_comp]
  have hβ : L.beta.comp (c • J) = (c • J).comp L.beta := by
    rw [LinearMap.comp_smul, hJ.1.2.2, LinearMap.smul_comp]
  refine ⟨⟨hsq, hne1, hneneg1, hα, hβ⟩, fun x y z ↦ ?_⟩
  change (c • J) (L.bracket x y z) =
    L.bracket ((c • J) x) ((c • J) y) ((c • J) z) + L.bracket ((c • J) x) y z +
      L.bracket x ((c • J) y) z + L.bracket x y ((c • J) z) -
      (c • J) (L.bracket ((c • J) x) ((c • J) y) z) -
      (c • J) (L.bracket x ((c • J) y) ((c • J) z)) -
      (c • J) (L.bracket ((c • J) x) y ((c • J) z))
  have ht1' : (c • J) (L.bracket ((c • J) x) ((c • J) y) z) =
      (-c) • J (L.bracket (J x) (J y) z) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := J) c hc (J x) (J y) z).1
  have ht2' : (c • J) (L.bracket x ((c • J) y) ((c • J) z)) =
      (-c) • J (L.bracket x (J y) (J z)) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := J) c hc x (J y) (J z)).2.1
  have ht3' : (c • J) (L.bracket ((c • J) x) y ((c • J) z)) =
      (-c) • J (L.bracket (J x) y (J z)) := by
    simpa [LinearMap.smul_apply] using
      (smul_two_end_bracket (L := L) (T := J) c hc (J x) y (J z)).2.2
  have h3 := smul_three_bracket (L := L) c hc (J x) (J y) (J z)
  rw [ht1', ht2', ht3']
  simp only [LinearMap.smul_apply]
  rw [h3, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    map_smul, neg_smul, hJ.2 x y z]
  module

/-- Characterization of product structures on a complex $3$-Bihom-Lie algebra `L`: `E` is a
product structure on `L` if and only if `J = i • E` is a complex structure and `E ≠ ±1`. -/
theorem isProductStructure_iff_isComplexStructure_I_smul (L : Bihom3LieAlgebra ℂ W)
    (E : Module.End ℂ W) :
    L.IsProductStructure E ↔ L.IsComplexStructure (Complex.I • E) ∧ E ≠ 1 ∧ E ≠ -1 := by
  refine ⟨fun hE ↦ ⟨hE.isComplexStructure_I_smul, hE.1.2.1, hE.1.2.2.1⟩, ?_⟩
  rintro ⟨hJ, hne1, hneneg1⟩
  have hneI : Complex.I • E ≠ Complex.I • (1 : Module.End ℂ W) := fun h ↦ hne1 <| by
    have h1 := congrArg (fun T : Module.End ℂ W ↦ (-Complex.I : ℂ) • T) h
    simpa [smul_smul, Complex.I_mul_I] using h1
  have hnenegI : Complex.I • E ≠ (-Complex.I : ℂ) • (1 : Module.End ℂ W) := fun h ↦ hneneg1 <| by
    have h1 := congrArg (fun T : Module.End ℂ W ↦ (-Complex.I : ℂ) • T) h
    simpa [smul_smul, Complex.I_mul_I, neg_smul] using h1
  have hprod := hJ.isProductStructure_neg_I_smul hneI hnenegI
  have hEeq : (-Complex.I : ℂ) • (Complex.I • E) = E := by
    simp [smul_smul, Complex.I_mul_I]
  rwa [hEeq] at hprod

/-- For a non-scalar endomorphism `E ≠ ±1` on a complex $3$-Bihom-Lie algebra `L`, `E` is a product
structure if and only if `i • E` is a complex structure. -/
theorem isProductStructure_iff_isComplexStructure_I_smul_of_ne {L : Bihom3LieAlgebra ℂ W}
    {E : Module.End ℂ W} (hne1 : E ≠ 1) (hneneg1 : E ≠ -1) :
    L.IsProductStructure E ↔ L.IsComplexStructure (Complex.I • E) := by
  rw [L.isProductStructure_iff_isComplexStructure_I_smul E]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hne1, hneneg1⟩⟩

end ComplexAlgebraCorrespondence

/-! ### 2. Complex Product Structures -/

section ComplexProductStructure

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A *complex product structure* on a $3$-Bihom-Lie algebra `L` is a pair `(J, E)` consisting of a
complex structure `J` and a product structure `E` satisfying `J ∘ E = -E ∘ J`. -/
@[expose] def IsComplexProductStructure (L : Bihom3LieAlgebra K V)
    (J E : Module.End K V) : Prop :=
  L.IsComplexStructure J ∧ L.IsProductStructure E ∧ J.comp E = -E.comp J

/-- Definitional unfolding of `Bihom3LieAlgebra.IsComplexProductStructure`. -/
theorem isComplexProductStructure_def (L : Bihom3LieAlgebra K V) (J E : Module.End K V) :
    L.IsComplexProductStructure J E =
      (L.IsComplexStructure J ∧ L.IsProductStructure E ∧ J.comp E = -E.comp J) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsComplexProductStructure`. -/
@[simp, grind =]
theorem isComplexProductStructure_iff (L : Bihom3LieAlgebra K V) (J E : Module.End K V) :
    L.IsComplexProductStructure J E ↔
      L.IsComplexStructure J ∧ L.IsProductStructure E ∧ J.comp E = -E.comp J :=
  Iff.rfl

/-- For a complex product structure `(J, E)`, `J` maps the `+1` eigenspace `L₊` of `E` into the
`-1` eigenspace `L₋`. -/
theorem IsComplexProductStructure.apply_mem_minusSubmodule {L : Bihom3LieAlgebra K V}
    {J E : Module.End K V} (hJE : L.IsComplexProductStructure J E) {x : V}
    (hx : x ∈ plusSubmodule E) : J x ∈ minusSubmodule E := by
  rw [mem_plusSubmodule] at hx
  rw [mem_minusSubmodule]
  have hanti : J (E x) = -E (J x) := LinearMap.congr_fun hJE.2.2 x
  rw [hx] at hanti
  exact neg_eq_iff_eq_neg.mp hanti.symm

/-- For a complex product structure `(J, E)`, `J` maps the `-1` eigenspace `L₋` of `E` into the
`+1` eigenspace `L₊`. -/
theorem IsComplexProductStructure.apply_mem_plusSubmodule {L : Bihom3LieAlgebra K V}
    {J E : Module.End K V} (hJE : L.IsComplexProductStructure J E) {y : V}
    (hy : y ∈ minusSubmodule E) : J y ∈ plusSubmodule E := by
  rw [mem_minusSubmodule] at hy
  rw [mem_plusSubmodule]
  have hanti : J (E y) = -E (J y) := LinearMap.congr_fun hJE.2.2 y
  rw [hy, map_neg] at hanti
  exact neg_inj.mp hanti.symm

/-- For a complex product structure `(J, E)`, `J(L₊) = L₋`. -/
theorem IsComplexProductStructure.map_plusSubmodule {L : Bihom3LieAlgebra K V}
    {J E : Module.End K V} (hJE : L.IsComplexProductStructure J E) :
    (plusSubmodule E).map J = minusSubmodule E := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hJE.apply_mem_minusSubmodule hx
  · intro y hy
    refine ⟨-J y, (plusSubmodule E).neg_mem (hJE.apply_mem_plusSubmodule hy), ?_⟩
    rw [map_neg, apply_sq_eq_neg hJE.1.1.1 y, neg_neg]

/-- For a complex product structure `(J, E)`, `J(L₋) = L₊`. -/
theorem IsComplexProductStructure.map_minusSubmodule {L : Bihom3LieAlgebra K V}
    {J E : Module.End K V} (hJE : L.IsComplexProductStructure J E) :
    (minusSubmodule E).map J = plusSubmodule E := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hJE.apply_mem_plusSubmodule hy
  · intro x hx
    refine ⟨-J x, (minusSubmodule E).neg_mem (hJE.apply_mem_minusSubmodule hx), ?_⟩
    rw [map_neg, apply_sq_eq_neg hJE.1.1.1 x, neg_neg]

section CharNeTwo

variable [NeZero (2 : K)]

/-- A $3$-Bihom-Lie algebra `L` admits a complex product structure if and only if `L` admits a
complex structure `J` and a decomposition `L = L₊ ⊕ L₋` into non-trivial Bihom subalgebras with
`J(L₊) = L₋`. -/
theorem exists_complexProductStructure_iff (L : Bihom3LieAlgebra K V) :
    Nonempty { JE : Module.End K V × Module.End K V // L.IsComplexProductStructure JE.1 JE.2 } ↔
      ∃ (J : Module.End K V) (L₁ L₂ : BihomSubalgebra L),
        L.IsComplexStructure J ∧
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        L₁.toSubmodule.map J = L₂.toSubmodule := by
  constructor
  · rintro ⟨⟨⟨J, E⟩, hJE⟩⟩
    exact ⟨J, hJE.2.1.plusSubalgebra, hJE.2.1.minusSubalgebra, hJE.1,
      plusSubmodule_ne_bot hJE.2.1.1.1 hJE.2.1.1.2.2.1,
      minusSubmodule_ne_bot hJE.2.1.1.1 hJE.2.1.1.2.1,
      isCompl_plus_minus hJE.2.1.1.1,
      hJE.map_plusSubmodule⟩
  · rintro ⟨J, L₁, L₂, hJ, hL₁, hL₂, hcompl, hmap⟩
    let E := productMapOfIsCompl hcompl
    have hE : L.IsProductStructure E := isProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl
    refine ⟨⟨(J, E), hJ, hE, ?_⟩⟩
    ext z
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
    have hJx : J x ∈ L₂.toSubmodule := by rw [← hmap]; exact ⟨x, hx, rfl⟩
    have hJy : J y ∈ L₁.toSubmodule := by
      rcases (hmap ▸ hy) with ⟨x', hx', rfl⟩
      rw [apply_sq_eq_neg hJ.1.1 x']
      exact L₁.toSubmodule.neg_mem hx'
    simp only [E, LinearMap.comp_apply, LinearMap.neg_apply, map_add,
      productMapOfIsCompl_apply_left hcompl hx, productMapOfIsCompl_apply_right hcompl hy,
      productMapOfIsCompl_apply_right hcompl hJx, productMapOfIsCompl_apply_left hcompl hJy,
      map_neg]
    abel

/-- On a nontrivial $3$-Bihom-Lie algebra `L`, `L` admits a complex product structure if and only
if `L` admits a complex structure `J` and complementary Bihom subalgebras `L = L₊ ⊕ L₋` with
`J(L₊) = L₋`. -/
theorem exists_complexProductStructure_iff_of_nontrivial [Nontrivial V]
    (L : Bihom3LieAlgebra K V) :
    Nonempty { JE : Module.End K V × Module.End K V // L.IsComplexProductStructure JE.1 JE.2 } ↔
      ∃ (J : Module.End K V) (L₁ L₂ : BihomSubalgebra L),
        L.IsComplexStructure J ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        L₁.toSubmodule.map J = L₂.toSubmodule := by
  rw [L.exists_complexProductStructure_iff]
  refine ⟨fun ⟨J, L₁, L₂, hJ, _, _, hcompl, hmap⟩ ↦ ⟨J, L₁, L₂, hJ, hcompl, hmap⟩, ?_⟩
  rintro ⟨J, L₁, L₂, hJ, hcompl, hmap⟩
  have hL₁ : L₁.toSubmodule ≠ ⊥ := by
    intro hbot
    have hL₂bot : L₂.toSubmodule = ⊥ := by rw [← hmap, hbot, Submodule.map_bot]
    have htop : (⊤ : Submodule K V) = ⊥ := by
      rw [← hcompl.codisjoint.eq_top, hbot, hL₂bot, bot_sup_eq]
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvbot : v ∈ (⊥ : Submodule K V) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hvbot
    exact hv hvbot
  have hL₂ : L₂.toSubmodule ≠ ⊥ := by
    intro hbot
    apply hL₁
    rw [eq_bot_iff]
    intro x hx
    have hJxmem : J x ∈ (⊥ : Submodule K V) := hbot ▸ hmap ▸ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot] at hJxmem
    have hJJx := congrArg J hJxmem
    rw [apply_sq_eq_neg hJ.1.1 x, map_zero] at hJJx
    rw [Submodule.mem_bot]
    exact neg_eq_zero.mp hJJx
  exact ⟨J, L₁, L₂, hJ, hL₁, hL₂, hcompl, hmap⟩

end CharNeTwo

end ComplexProductStructure

end Bihom3LieAlgebra

end Papers.arxiv_2101_01113
