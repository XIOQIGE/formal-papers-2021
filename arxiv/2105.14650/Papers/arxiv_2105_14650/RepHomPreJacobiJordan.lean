module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, "Representations and
   O-operators of Hom-(pre)-Jacobi-Jordan algebras", arXiv:2105.14650 (v1),
   https://arxiv.org/abs/2105.14650. Original paper copyright (c) 2021 Sylvain Attan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14650.HomPreJacobiJordan

/-!
# Representations, Semidirect Products, and Duals of Left Hom-Pre-Jacobi–Jordan Algebras

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 631–831): representations of left
Hom-pre-Jacobi–Jordan algebras (``, ``), classical reduction at
$\alpha = \mathrm{id}$ and $\phi = \mathrm{id}$ (``, ``,
``), morphism pullbacks (``), regular and two-sided Hom-ideal
representations, $\beta^n$- and $\alpha^n$-twisting (``), semidirect products on
`HomAlgebra R (A × M)` (``), sub-adjacent representation $\rho + \lambda$ on
`H.plus` (``), dual and coadjoint representations on `Module.Dual R M`
(``, ``, ``), and witnesses on `leftPreJJHomAlg`.

## Main declarations

- `IsHomPreJJRepr`, `isHomPreJJRepr_def`, `isHomPreJJRepr_iff`, `isHomPreJJRepr_iff_pointwise`,
  `isHomPreJJRepr_ofNonUnitalAlg_iff`, `isHomPreJJRepr_of_classical`:
  representations of left Hom-pre-Jacobi–Jordan algebras and reduction at $\alpha = \mathrm{id}$,
  $\phi = \mathrm{id}$ (`main.tex`, lines 633–666).
- `IsHomPreJJRepr.of_homAlgHom`, `IsLeftHomPreJacobiJordan.isHomPreJJRepr_regular`,
  `homIdealRightAction`, `IsLeftHomPreJacobiJordan.isHomPreJJRepr_homIdeal`,
  `IsHomPreJJRepr.comp_pow`, `IsHomPreJJRepr.comp_twist_pow`,
  `IsLeftHomPreJacobiJordan.isHomPreJJRepr_regular_pow`:
  morphism pullbacks, regular/Hom-ideal actions, and $\beta^n$- / $\alpha^n$-twisting
  (`main.tex`, lines 668–715).
- `preJJSemidirectMul`, `preJJSemidirectMul_multiplicative_iff`, `preJJSemidirectHomAlg`,
  `IsHomPreJJRepr.semidirect_isLeftHomPreJacobiJordan`, `isHomPreJJRepr_iff_semidirect`,
  `preJJSemidirect_isLeftHomPreJacobiJordan_iff`, `isHomPreJJRepr_ofNonUnitalAlg_iff_semidirect`:
  semidirect product $A \ltimes V$ on `HomAlgebra R (A × M)` and its classical specialization
  (`main.tex`, lines 641–646 and 716–743).
- `IsHomPreJJRepr.toSubAdjacent`: sub-adjacent representation `(V, ρ + lam)` of `H.plus`
  (`main.tex`, lines 744–761).
- `dualAction_add`, `dualAction_neg`, `IsHomPreJJRepr.dual`,
  `IsLeftHomPreJacobiJordan.isHomPreJJRepr_coadjoint`,
  `IsLeftHomPreJacobiJordan.coadjointSemidirect_isLeftHomPreJacobiJordan`,
  `leftPreJJ_rep_witness`:
  dual representations on `Module.Dual R M`, coadjoint representations, coadjoint semidirect
  products, and non-vacuity witnesses on `leftPreJJHomAlg` (`main.tex`, lines 762–831).

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 631–831):
  - Lines 633–666 (``, ``, ``, ``,
    ``): classical and Hom-pre-Jacobi–Jordan representations and reduction.
  - Lines 668–715 (``, ``): morphism pullbacks, regular and two-sided
    Hom-ideal representations, and $\beta^n$- / $\alpha^n$-twisting.
  - Lines 641–646 and 716–743 (``): semidirect product characterization.
  - Lines 744–761 (``): sub-adjacent Hom-Jacobi–Jordan representation
    $\rho + \lambda$.
  - Lines 762–831 (``, ``, ``): dual representation,
    coadjoint representation, and coadjoint semidirect product.

## Formalization Notes

- Proposition `` (`main.tex`, lines 668–692) holds without assuming that `H₁` is a
  left Hom-pre-Jacobi–Jordan algebra (and lines 678, 680, 687, 689 contain typographical slips in
  the proof calculation).
- Lines 696–697 and 713–714 write $(A, \ast, \alpha)$ where the left Hom-pre-Jacobi–Jordan
  algebra is $(A, \cdot, \alpha)$, and line 728 repeats `(\ref{rppHJJ1})` twice in place of
  `(\ref{rHJJ1})` and `(\ref{rppHJJ1})`.
- Proposition `` (`main.tex`, lines 744–761) holds directly for any
  `IsHomPreJJRepr H V ρ lam` without assuming `IsLeftHomPreJacobiJordan H`.
- Theorem `` (`main.tex`, lines 778–781) writes the carrier as `V` instead of
  `V*` (`Module.Dual R M`), and regularity (invertibility) of `H.twist` is unnecessary:
  multiplicativity of `H` together with invertibility of `V.twist` (`φ : M ≃ₗ[R] M`) suffices.
  Line 824 also writes $x_1 \ast x_2$ instead of $x_1 \cdot x_2$ in the coadjoint semidirect
  product.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Representations of left Hom-pre-Jacobi–Jordan algebras and classical reduction -/

section Representations

section Defs

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- A representation `(V, ρ, lam)` of `H : HomAlgebra R A` consists of `V : HomModule R M` and
`ρ lam : A →ₗ[R] Module.End R M` with `IsHomJJRepr H.plus V ρ`, twist commutation
``, and compatibility ``. -/
@[expose] def IsHomPreJJRepr (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) : Prop :=
  IsHomJJRepr H.plus V ρ ∧
    (∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) ∧
    ∀ x y : A,
      lam (H.twist y) ∘ₗ lam x + lam (H.mul x y) ∘ₗ V.twist =
        -(lam (H.twist y) ∘ₗ ρ x) - ρ (H.twist x) ∘ₗ lam y

/-- Definitional unfolding of `IsHomPreJJRepr`. -/
theorem isHomPreJJRepr_def (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) :
    IsHomPreJJRepr H V ρ lam =
      (IsHomJJRepr H.plus V ρ ∧
        (∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) ∧
        ∀ x y : A,
          lam (H.twist y) ∘ₗ lam x + lam (H.mul x y) ∘ₗ V.twist =
            -(lam (H.twist y) ∘ₗ ρ x) - ρ (H.twist x) ∘ₗ lam y) :=
  rfl

/-- Characterization of `IsHomPreJJRepr`. -/
@[simp, grind =]
theorem isHomPreJJRepr_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} :
    IsHomPreJJRepr H V ρ lam ↔
      IsHomJJRepr H.plus V ρ ∧
        (∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) ∧
        ∀ x y : A,
          lam (H.twist y) ∘ₗ lam x + lam (H.mul x y) ∘ₗ V.twist =
            -(lam (H.twist y) ∘ₗ ρ x) - ρ (H.twist x) ∘ₗ lam y :=
  Iff.rfl

/-- Pointwise characterization of `IsHomPreJJRepr`. -/
theorem isHomPreJJRepr_iff_pointwise {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} :
    IsHomPreJJRepr H V ρ lam ↔
      (∀ (x : A) (v : M), V.twist (ρ x v) = ρ (H.twist x) (V.twist v)) ∧
        (∀ (x y : A) (v : M),
          ρ (H.mul x y + H.mul y x) (V.twist v) =
            -(ρ (H.twist x) (ρ y v)) - ρ (H.twist y) (ρ x v)) ∧
        (∀ (x : A) (v : M), V.twist (lam x v) = lam (H.twist x) (V.twist v)) ∧
        ∀ (x y : A) (v : M),
          lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v) =
            -(lam (H.twist y) (ρ x v)) - ρ (H.twist x) (lam y v) := by
  rw [isHomPreJJRepr_iff, isHomJJRepr_iff_pointwise]
  simp only [HomAlgebra.plus_twist, HomAlgebra.plus_mul_apply]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦
      ⟨h1, h2, fun x v ↦ DFunLike.congr_fun (h3 x) v,
        fun x y v ↦ DFunLike.congr_fun (h4 x y) v⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨⟨h1, h2⟩, fun x ↦ LinearMap.ext fun v ↦ h3 x v,
        fun x y ↦ LinearMap.ext fun v ↦ h4 x y v⟩⟩

/-- Projection to the sub-adjacent Hom-Jacobi–Jordan representation `IsHomJJRepr H.plus V ρ`. -/
theorem IsHomPreJJRepr.toIsHomJJRepr_plus {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) :
    IsHomJJRepr H.plus V ρ :=
  (isHomPreJJRepr_iff.mp hρ).1

/-- Twist commutation for the left action `ρ` in a Hom-pre-Jacobi–Jordan representation. -/
theorem IsHomPreJJRepr.comp_twist_left {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x : A) :
    V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist := by
  simpa using hρ.toIsHomJJRepr_plus.comp_twist x

/-- Pointwise twist commutation for the left action `ρ`. -/
theorem IsHomPreJJRepr.comp_twist_left_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x : A) (v : M) :
    V.twist (ρ x v) = ρ (H.twist x) (V.twist v) :=
  DFunLike.congr_fun (hρ.comp_twist_left x) v

/-- Anticommutator action compatibility for `ρ` in a Hom-pre-Jacobi–Jordan representation. -/
theorem IsHomPreJJRepr.plus_mul_comp {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x y : A) :
    ρ (H.mul x y + H.mul y x) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x := by
  simpa using hρ.toIsHomJJRepr_plus.map_mul_comp x y

/-- Pointwise anticommutator action compatibility for `ρ`. -/
theorem IsHomPreJJRepr.plus_mul_comp_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x y : A) (v : M) :
    ρ (H.mul x y + H.mul y x) (V.twist v) = -(ρ (H.twist x) (ρ y v)) - ρ (H.twist y) (ρ x v) :=
  DFunLike.congr_fun (hρ.plus_mul_comp x y) v

/-- Twist commutation for the right action `lam` (``). -/
theorem IsHomPreJJRepr.comp_twist_right {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x : A) :
    V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist :=
  (isHomPreJJRepr_iff.mp hρ).2.1 x

/-- Pointwise twist commutation for the right action `lam`. -/
theorem IsHomPreJJRepr.comp_twist_right_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x : A) (v : M) :
    V.twist (lam x v) = lam (H.twist x) (V.twist v) :=
  DFunLike.congr_fun (hρ.comp_twist_right x) v

/-- Compatibility condition `` for `lam` and `ρ`. -/
theorem IsHomPreJJRepr.mul_comp_twist_right {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x y : A) :
    lam (H.twist y) ∘ₗ lam x + lam (H.mul x y) ∘ₗ V.twist =
      -(lam (H.twist y) ∘ₗ ρ x) - ρ (H.twist x) ∘ₗ lam y :=
  (isHomPreJJRepr_iff.mp hρ).2.2 x y

/-- Pointwise compatibility condition `` for `lam` and `ρ`. -/
theorem IsHomPreJJRepr.mul_comp_twist_right_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (x y : A) (v : M) :
    lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v) =
      -(lam (H.twist y) (ρ x v)) - ρ (H.twist x) (lam y v) :=
  DFunLike.congr_fun (hρ.mul_comp_twist_right x y) v

/-- Reduction of `IsHomPreJJRepr` at $\alpha = \mathrm{id}_A$ and $\phi = \mathrm{id}_V$ to the
classical representation axioms `` and `` (`main.tex`,
lines 633–640 and 660–662). -/
theorem isHomPreJJRepr_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (ρ lam : A₀ →ₗ[R] Module.End R M) :
    IsHomPreJJRepr (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ lam ↔
      (∀ x y : A₀, ρ (x * y + y * x) = -(ρ x ∘ₗ ρ y) - ρ y ∘ₗ ρ x) ∧
        ∀ x y : A₀, lam y ∘ₗ lam x + lam (x * y) = -(lam y ∘ₗ ρ x) - ρ x ∘ₗ lam y := by
  rw [isHomPreJJRepr_iff_pointwise]
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦
      ⟨fun x y ↦ LinearMap.ext fun v ↦ by simpa using h2 x y v,
        fun x y ↦ LinearMap.ext fun v ↦ by simpa using h4 x y v⟩,
    fun ⟨h2, h4⟩ ↦ ⟨fun x v ↦ by simp, fun x y v ↦ by simpa using DFunLike.congr_fun (h2 x y) v,
      fun x v ↦ by simp, fun x y v ↦ by simpa using DFunLike.congr_fun (h4 x y) v⟩⟩

/-- Example (`main.tex`, lines 664–666): any representation `(M, ρ, lam)` of an ordinary left
pre-Jacobi–Jordan algebra `A₀` gives a representation `(HomModule.id R M, ρ, lam)` of
`HomAlgebra.ofNonUnitalAlg R A₀`. -/
theorem isHomPreJJRepr_of_classical {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hpre : ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)))
    {ρ lam : A₀ →ₗ[R] Module.End R M}
    (hrep : (∀ x y : A₀, ρ (x * y + y * x) = -(ρ x ∘ₗ ρ y) - ρ y ∘ₗ ρ x) ∧
      ∀ x y : A₀, lam y ∘ₗ lam x + lam (x * y) = -(lam y ∘ₗ ρ x) - ρ x ∘ₗ lam y) :
    IsLeftHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) ∧
      IsHomPreJJRepr (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ lam :=
  ⟨isLeftHomPreJacobiJordan_ofNonUnitalAlg_iff.mpr hpre,
    (isHomPreJJRepr_ofNonUnitalAlg_iff ρ lam).mpr hrep⟩

end Defs

section MorphismRegularAndTwist

variable {R A A₁ A₂ M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A₁]
  [AddCommGroup A₂] [AddCommGroup M] [Module R A] [Module R A₁] [Module R A₂] [Module R M]

/-- Proposition `` (`main.tex`, lines 668–692): a Hom-algebra morphism
`f : HomAlgebraHom H₁ H₂` into a left Hom-pre-Jacobi–Jordan algebra `H₂` induces a
representation of `H₁` on `H₂.toHomModule` via `x ↦ H₂.mul (f x)` and `x ↦ H₂.mul.flip (f x)`.
(`H₁` need not be left Hom-pre-Jacobi–Jordan.) -/
theorem IsHomPreJJRepr.of_homAlgHom {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    (hH₂ : IsLeftHomPreJacobiJordan H₂) (f : HomAlgebraHom H₁ H₂) :
    IsHomPreJJRepr H₁ H₂.toHomModule (H₂.mul.comp f.toLinearMap)
      (H₂.mul.flip.comp f.toLinearMap) := by
  have hcomm := (isLeftHomPreJacobiJordan_iff_antiCommutator H₂).mp hH₂
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x b ↦ ?_, fun x y b ↦ ?_,
      fun x b ↦ ?_, fun x y b ↦ ?_⟩
  · simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap,
      HomAlgebraHom.coe_toHomModuleHom, H₂.map_mul, f.map_twist]
  · simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap,
      HomAlgebraHom.coe_toHomModuleHom, f.map_add, f.map_mul, f.map_twist]
    exact hcomm (f x) (f y) b
  · simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap,
      HomAlgebraHom.coe_toHomModuleHom, LinearMap.flip_apply, H₂.map_mul, f.map_twist]
  · have hswap := hH₂.antiHomAssociator_swap b (f x) (f y)
    simp only [antiHomAssociator_apply] at hswap
    simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap,
      HomAlgebraHom.coe_toHomModuleHom, LinearMap.flip_apply, f.map_mul, f.map_twist]
    rw [hswap]
    abel

/-- Example 1 (`main.tex`, lines 696–697): the regular representation
`(H.toHomModule, H.mul, H.mul.flip)` of a left Hom-pre-Jacobi–Jordan algebra `H`. -/
theorem IsLeftHomPreJacobiJordan.isHomPreJJRepr_regular {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) :
    IsHomPreJJRepr H H.toHomModule H.mul H.mul.flip := by
  have h := IsHomPreJJRepr.of_homAlgHom hH (HomAlgebraHom.id H)
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x b ↦ ?_, fun x y b ↦ ?_,
      fun x b ↦ ?_, fun x y b ↦ ?_⟩
  · simp
  · simpa using h.plus_mul_comp_apply x y b
  · simp
  · simpa using h.mul_comp_twist_right_apply x y b

/-- Right multiplication action of `H` restricted to a right-invariant submodule `B`. -/
@[expose] def homIdealRightAction (H : HomAlgebra R A) (B : Submodule R A)
    (hBrmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul b a ∈ B) : A →ₗ[R] Module.End R B where
  toFun a :=
    { toFun := fun b ↦ ⟨H.mul b.1 a, hBrmul a b.2⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by simp)
      map_smul' := fun r b ↦ Subtype.ext (by simp) }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ Subtype.ext (map_add (H.mul b.1) a₁ a₂)
  map_smul' r a := LinearMap.ext fun b ↦ Subtype.ext (map_smul (H.mul b.1) r a)

/-- Definitional unfolding of `homIdealRightAction`. -/
theorem homIdealRightAction_def (H : HomAlgebra R A) (B : Submodule R A)
    (hBrmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul b a ∈ B) (a : A) :
    homIdealRightAction H B hBrmul a =
      { toFun := fun b ↦ ⟨H.mul b.1 a, hBrmul a b.2⟩
        map_add' := fun b₁ b₂ ↦ Subtype.ext (by simp)
        map_smul' := fun r b ↦ Subtype.ext (by simp) } :=
  rfl

/-- Evaluation of `homIdealRightAction`. -/
@[simp, grind =]
theorem homIdealRightAction_apply (H : HomAlgebra R A) (B : Submodule R A)
    (hBrmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul b a ∈ B) (a : A) (b : B) :
    (homIdealRightAction H B hBrmul a b : A) = H.mul b.1 a :=
  rfl

/-- Example 2 (`main.tex`, lines 698–700): any two-sided Hom-ideal `B` of a left
Hom-pre-Jacobi–Jordan algebra `H` inherits a representation of `H`. -/
theorem IsLeftHomPreJacobiJordan.isHomPreJJRepr_homIdeal {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) (B : Submodule R A)
    (hBtw : ∀ ⦃b : A⦄, b ∈ B → H.twist b ∈ B)
    (hBlmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul a b ∈ B)
    (hBrmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul b a ∈ B) :
    IsHomPreJJRepr H (homIdealTwist H.toHomModule B hBtw) (homIdealAction H B hBlmul)
      (homIdealRightAction H B hBrmul) := by
  have hreg := hH.isHomPreJJRepr_regular
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x b ↦ Subtype.ext ?_, fun x y b ↦ Subtype.ext ?_,
      fun x b ↦ Subtype.ext ?_, fun x y b ↦ Subtype.ext ?_⟩
  · simp
  · simpa using hreg.plus_mul_comp_apply x y b.1
  · simp
  · simpa using hreg.mul_comp_twist_right_apply x y b.1

/-- Proposition `` (`main.tex`, lines 703–706): composing `(V, ρ, lam)` with the
$n$-th iterate `β^n` of a self-morphism `β : HomAlgebraHom H H` preserves `IsHomPreJJRepr`. -/
theorem IsHomPreJJRepr.comp_pow {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam)
    (β : HomAlgebraHom H H) (n : ℕ) :
    IsHomPreJJRepr H V (ρ.comp (β.toLinearMap ^ n)) (lam.comp (β.toLinearMap ^ n)) := by
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x v ↦ ?_, fun x y v ↦ ?_,
      fun x v ↦ ?_, fun x y v ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hρ.comp_twist_left_apply, homAlgHom_pow_map_twist]
  · simp only [LinearMap.comp_apply]
    rw [map_add, homAlgHom_pow_map_mul, homAlgHom_pow_map_mul, hρ.plus_mul_comp_apply,
      homAlgHom_pow_map_twist, homAlgHom_pow_map_twist]
  · simp only [LinearMap.comp_apply]
    rw [hρ.comp_twist_right_apply, homAlgHom_pow_map_twist]
  · simp only [LinearMap.comp_apply]
    rw [homAlgHom_pow_map_twist, homAlgHom_pow_map_mul, hρ.mul_comp_twist_right_apply,
      homAlgHom_pow_map_twist]

/-- Twisting `(V, ρ, lam)` by `H.twist ^ n` preserves `IsHomPreJJRepr` (`main.tex`,
lines 705–706). -/
theorem IsHomPreJJRepr.comp_twist_pow {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) (n : ℕ) :
    IsHomPreJJRepr H V (ρ.comp (H.twist ^ n)) (lam.comp (H.twist ^ n)) :=
  hρ.comp_pow (twistHomAlgHom H) n

/-- Corollary (`main.tex`, lines 708–715): for every $n \in \mathbb{N}$,
$L^n(x)(y) = \alpha^n(x) \cdot y$ and $R^n(x)(y) = y \cdot \alpha^n(x)$ define a representation of
`H`. -/
theorem IsLeftHomPreJacobiJordan.isHomPreJJRepr_regular_pow {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) (n : ℕ) :
    IsHomPreJJRepr H H.toHomModule (H.mul.comp (H.twist ^ n)) (H.mul.flip.comp (H.twist ^ n)) :=
  hH.isHomPreJJRepr_regular.comp_twist_pow n

end MorphismRegularAndTwist

end Representations

/-! ### 2. Semidirect product on `HomAlgebra R (A × M)` and sub-adjacent representation -/

section SemidirectAndSubAdjacent

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Semidirect product bilinear multiplication `(x, u) ⋄ (y, v) = (x · y, ρ x v + lam y u)`
on `A × M` (`main.tex`, lines 721–725). -/
@[expose] def preJJSemidirectMul (H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M) :
    (A × M) →ₗ[R] (A × M) →ₗ[R] (A × M) where
  toFun p :=
    { toFun := fun q ↦ (H.mul p.1 q.1, ρ p.1 q.2 + lam q.1 p.2)
      map_add' := fun q₁ q₂ ↦ Prod.ext (map_add (H.mul p.1) q₁.1 q₂.1) (by simp; abel)
      map_smul' := fun r q ↦ Prod.ext (map_smul (H.mul p.1) r q.1) (by simp [smul_add]) }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp; abel)
  map_smul' r p := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp [smul_add])

/-- Definitional unfolding of `preJJSemidirectMul`. -/
theorem preJJSemidirectMul_def (H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M)
    (p q : A × M) :
    preJJSemidirectMul H ρ lam p q = (H.mul p.1 q.1, ρ p.1 q.2 + lam q.1 p.2) :=
  rfl

/-- Evaluation of `preJJSemidirectMul`. -/
@[simp, grind =]
theorem preJJSemidirectMul_apply (H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M)
    (p q : A × M) :
    preJJSemidirectMul H ρ lam p q = (H.mul p.1 q.1, ρ p.1 q.2 + lam q.1 p.2) :=
  rfl

/-- Multiplicativity of the direct-sum twist `H.toHomModule.prod V` with respect to
`preJJSemidirectMul H ρ lam` holds if and only if `V.twist` intertwines both `ρ` and `lam` with
`H.twist`. -/
theorem preJJSemidirectMul_multiplicative_iff (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) :
    (∀ p q : A × M,
      (H.toHomModule.prod V).twist (preJJSemidirectMul H ρ lam p q) =
        preJJSemidirectMul H ρ lam
          ((H.toHomModule.prod V).twist p) ((H.toHomModule.prod V).twist q)) ↔
      (∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) ∧
        ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist := by
  refine ⟨fun hm ↦ ⟨fun x ↦ LinearMap.ext fun v ↦ ?_, fun x ↦ LinearMap.ext fun v ↦ ?_⟩,
      fun ⟨h1, h2⟩ p q ↦ ?_⟩
  · have h := congrArg Prod.snd (hm (x, 0) (0, v))
    simpa using h
  · have h := congrArg Prod.snd (hm (0, v) (x, 0))
    simpa using h
  · simp only [HomModule.prod_twist_apply, preJJSemidirectMul_apply, map_add, H.map_mul]
    have hρ := DFunLike.congr_fun (h1 p.1) q.2
    have hlam := DFunLike.congr_fun (h2 q.1) p.2
    simp only [LinearMap.comp_apply] at hρ hlam
    exact Prod.ext rfl (congrArg₂ (· + ·) hρ hlam)

/-- Semidirect product multiplicative Hom-algebra $A \ltimes V$ as a `HomAlgebra R (A × M)`
(`main.tex`, ``, lines 716–725). -/
@[expose] def preJJSemidirectHomAlg (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    HomAlgebra R (A × M) where
  twist := (H.toHomModule.prod V).twist
  mul := preJJSemidirectMul H ρ lam
  map_mul' := (preJJSemidirectMul_multiplicative_iff H V ρ lam).mpr ⟨hcomp₁, hcomp₂⟩

/-- The underlying Hom-module of `preJJSemidirectHomAlg` is `H.toHomModule.prod V`. -/
@[simp, grind =]
theorem preJJSemidirectHomAlg_toHomModule (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).toHomModule = H.toHomModule.prod V := rfl

/-- Evaluation of the twist map of `preJJSemidirectHomAlg`. -/
@[simp, grind =]
theorem preJJSemidirectHomAlg_twist (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (p : A × M) :
    (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).twist p = (H.twist p.1, V.twist p.2) := rfl

/-- The multiplication map of `preJJSemidirectHomAlg` is `preJJSemidirectMul H ρ lam`. -/
theorem preJJSemidirectHomAlg_mul (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).mul = preJJSemidirectMul H ρ lam := rfl

/-- Evaluation of the multiplication of `preJJSemidirectHomAlg`. -/
@[simp, grind =]
theorem preJJSemidirectHomAlg_mul_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (p q : A × M) :
    (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).mul p q =
      (H.mul p.1 q.1, ρ p.1 q.2 + lam q.1 p.2) := rfl

private lemma preJJSemidirect_antiHomAssociator_iff (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hH : IsLeftHomPreJacobiJordan H) :
    (∀ a b c : A × M,
      antiHomAssociator (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂) a b c =
        -antiHomAssociator (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂) b a c) ↔
      (∀ x y : A,
        ρ (H.mul x y + H.mul y x) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x) ∧
        ∀ x y : A,
          lam (H.twist y) ∘ₗ lam x + lam (H.mul x y) ∘ₗ V.twist =
            -(lam (H.twist y) ∘ₗ ρ x) - ρ (H.twist x) ∘ₗ lam y := by
  refine ⟨fun hpre ↦ ⟨fun x y ↦ LinearMap.ext fun w ↦ ?_,
      fun x y ↦ LinearMap.ext fun v ↦ ?_⟩, fun ⟨h2, h4⟩ a b c ↦ ?_⟩
  · have h := congrArg Prod.snd (hpre (x, 0) (y, 0) (0, w))
    simp only [antiHomAssociator_apply, preJJSemidirectHomAlg_mul_apply,
      preJJSemidirectHomAlg_twist, map_zero, add_zero, Prod.snd_add, Prod.snd_neg] at h
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.mp h]; abel
  · have h := congrArg Prod.snd (hpre (x, 0) (0, v) (y, 0))
    simp only [antiHomAssociator_apply, preJJSemidirectHomAlg_mul_apply,
      preJJSemidirectHomAlg_twist, map_zero, zero_add, add_zero, Prod.snd_add,
      Prod.snd_neg] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.mp h]; abel
  · have hA := hH.antiHomAssociator_swap a.1 b.1 c.1
    have hw := DFunLike.congr_fun (h2 a.1 b.1) c.2
    have hv := DFunLike.congr_fun (h4 a.1 c.1) b.2
    have hu := DFunLike.congr_fun (h4 b.1 c.1) a.2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply] at hw hv hu
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at hw hv hu
    have hsum :
        (ρ (H.mul a.1 b.1 + H.mul b.1 a.1) (V.twist c.2) + ρ (H.twist b.1) (ρ a.1 c.2) +
            ρ (H.twist a.1) (ρ b.1 c.2)) +
          (lam (H.twist c.1) (lam a.1 b.2) + lam (H.mul a.1 c.1) (V.twist b.2) +
            ρ (H.twist a.1) (lam c.1 b.2) + lam (H.twist c.1) (ρ a.1 b.2)) +
          (lam (H.twist c.1) (lam b.1 a.2) + lam (H.mul b.1 c.1) (V.twist a.2) +
            ρ (H.twist b.1) (lam c.1 a.2) + lam (H.twist c.1) (ρ b.1 a.2)) = 0 := by
      rw [hw, hv, hu, zero_add, zero_add]
    simp only [antiHomAssociator_apply, preJJSemidirectHomAlg_mul_apply,
      preJJSemidirectHomAlg_twist, map_add] at hA ⊢
    refine Prod.ext hA ?_
    simp only [Prod.snd_neg, Prod.snd_add]
    rw [eq_neg_iff_add_eq_zero, ← hsum]
    simp only [map_add, LinearMap.add_apply]; abel

/-- Proposition `` (forward direction): if `H` is left Hom-pre-Jacobi–Jordan and
`hρ : IsHomPreJJRepr H V ρ lam`, then `preJJSemidirectHomAlg H V ρ lam ...` is a left
Hom-pre-Jacobi–Jordan algebra. -/
theorem IsHomPreJJRepr.semidirect_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M}
    (hH : IsLeftHomPreJacobiJordan H) (hρ : IsHomPreJJRepr H V ρ lam) :
    IsLeftHomPreJacobiJordan
      (preJJSemidirectHomAlg H V ρ lam hρ.comp_twist_left hρ.comp_twist_right) :=
  (isLeftHomPreJacobiJordan_iff _).mpr
    ((preJJSemidirect_antiHomAssociator_iff H V ρ lam hρ.comp_twist_left
      hρ.comp_twist_right hH).mpr
      ⟨hρ.plus_mul_comp, hρ.mul_comp_twist_right⟩)

/-- Proposition `` (`main.tex`, lines 716–743): `(V, ρ, lam)` is a representation
of a left Hom-pre-Jacobi–Jordan algebra `H` if and only if
`(A × M, preJJSemidirectMul H ρ lam, H.toHomModule.prod V)` forms a left Hom-pre-Jacobi–Jordan
algebra `S : HomAlgebra R (A × M)`. -/
theorem isHomPreJJRepr_iff_semidirect {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hH : IsLeftHomPreJacobiJordan H) :
    IsHomPreJJRepr H V ρ lam ↔
      ∃ S : HomAlgebra R (A × M),
        S.toHomModule = H.toHomModule.prod V ∧ S.mul = preJJSemidirectMul H ρ lam ∧
          IsLeftHomPreJacobiJordan S := by
  refine ⟨fun hρ ↦ ⟨preJJSemidirectHomAlg H V ρ lam hρ.comp_twist_left hρ.comp_twist_right,
      rfl, rfl, hρ.semidirect_isLeftHomPreJacobiJordan hH⟩, ?_⟩
  rintro ⟨S, htw, hmul, hS⟩
  have hcomp :
      (∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) ∧
        ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist := by
    refine (preJJSemidirectMul_multiplicative_iff H V ρ lam).mp fun p q ↦ ?_
    have hm := S.map_mul p q
    have htwp (z : A × M) : S.twist z = (H.toHomModule.prod V).twist z := by rw [htw]
    rw [htwp, htwp, htwp, hmul] at hm
    exact hm
  have heq : S = preJJSemidirectHomAlg H V ρ lam hcomp.1 hcomp.2 :=
    HomAlgebra.ext (congrArg HomModule.twist htw) hmul
  subst heq
  have hcond := (preJJSemidirect_antiHomAssociator_iff H V ρ lam hcomp.1 hcomp.2 hH).mp
    ((isLeftHomPreJacobiJordan_iff _).mp hS)
  exact isHomPreJJRepr_iff.mpr
    ⟨isHomJJRepr_iff.mpr ⟨hcomp.1, fun x y ↦ by simpa using hcond.1 x y⟩, hcomp.2, hcond.2⟩

/-- Equivalence form of `` when twist commutation hypotheses are given. -/
theorem preJJSemidirect_isLeftHomPreJacobiJordan_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hH : IsLeftHomPreJacobiJordan H)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    IsHomPreJJRepr H V ρ lam ↔
      IsLeftHomPreJacobiJordan (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂) := by
  refine ⟨fun hρ ↦ ?_,
      fun hS ↦ (isHomPreJJRepr_iff_semidirect hH).mpr
        ⟨preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂, rfl, rfl, hS⟩⟩
  obtain ⟨S, htw, hmul, hS⟩ := (isHomPreJJRepr_iff_semidirect hH).mp hρ
  have heq : S = preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂ :=
    HomAlgebra.ext (congrArg HomModule.twist htw) hmul
  exact heq ▸ hS

/-- Classical semidirect product characterization (`main.tex`, lines 641–646): `(M, ρ, lam)` is a
representation of an ordinary left pre-Jacobi–Jordan algebra `A₀` if and only if the untwisted
semidirect product `preJJSemidirectHomAlg (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ
lam` is a left Hom-pre-Jacobi–Jordan algebra. -/
theorem isHomPreJJRepr_ofNonUnitalAlg_iff_semidirect {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hpre : ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)))
    (ρ lam : A₀ →ₗ[R] Module.End R M) :
    ((∀ x y : A₀, ρ (x * y + y * x) = -(ρ x ∘ₗ ρ y) - ρ y ∘ₗ ρ x) ∧
      ∀ x y : A₀, lam y ∘ₗ lam x + lam (x * y) = -(lam y ∘ₗ ρ x) - ρ x ∘ₗ lam y) ↔
      IsLeftHomPreJacobiJordan
        (preJJSemidirectHomAlg (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ lam
          (fun _ ↦ LinearMap.ext fun _ ↦ rfl) (fun _ ↦ LinearMap.ext fun _ ↦ rfl)) := by
  have hH : IsLeftHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) :=
    isLeftHomPreJacobiJordan_ofNonUnitalAlg_iff.mpr hpre
  rw [← isHomPreJJRepr_ofNonUnitalAlg_iff ρ lam]
  exact preJJSemidirect_isLeftHomPreJacobiJordan_iff hH _ _

/-- Proposition `` (`main.tex`, lines 744–761): if `(V, ρ, lam)` is a representation
of a multiplicative Hom-algebra `H`, then `(V, ρ + lam)` is a representation of `H.plus`.
(This holds directly without assuming `IsLeftHomPreJacobiJordan H`.) -/
theorem IsHomPreJJRepr.toSubAdjacent {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hρ : IsHomPreJJRepr H V ρ lam) :
    IsHomJJRepr H.plus V (ρ + lam) := by
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x v ↦ ?_, fun x y v ↦ ?_⟩
  · simp only [HomAlgebra.plus_twist, LinearMap.add_apply, map_add,
      hρ.comp_twist_left_apply, hρ.comp_twist_right_apply]
  · have h1 := hρ.plus_mul_comp_apply x y v
    have h2 := hρ.mul_comp_twist_right_apply x y v
    have h3 := hρ.mul_comp_twist_right_apply y x v
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at h1 h2 h3
    have hsum : (ρ (H.mul x y + H.mul y x) (V.twist v) + ρ (H.twist y) (ρ x v) +
          ρ (H.twist x) (ρ y v)) +
        (lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v) +
          ρ (H.twist x) (lam y v) + lam (H.twist y) (ρ x v)) +
        (lam (H.twist x) (lam y v) + lam (H.mul y x) (V.twist v) +
          ρ (H.twist y) (lam x v) + lam (H.twist x) (ρ y v)) = 0 := by
      rw [h1, h2, h3, zero_add, zero_add]
    simp only [HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist, LinearMap.add_apply, map_add]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hsum]
    simp only [map_add, LinearMap.add_apply]
    abel

end SemidirectAndSubAdjacent

/-! ### 3. Dual and coadjoint representations and coadjoint semidirect product -/

section DualAndCoadjoint

section Dual

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- `dualAction` is additive in the representation map. -/
@[simp, grind =]
theorem dualAction_add (H : HomAlgebra R A) (ρ₁ ρ₂ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) :
    dualAction H (ρ₁ + ρ₂) φInv = dualAction H ρ₁ φInv + dualAction H ρ₂ φInv := by
  ext x ξ u; simp

/-- `dualAction` commutes with negation of the representation map. -/
@[simp, grind =]
theorem dualAction_neg (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) :
    dualAction H (-ρ) φInv = -dualAction H ρ φInv := by
  ext x ξ u; simp

/-- Theorem `` (`main.tex`, lines 778–808): if `(V, ρ, lam)` is a representation of
`H` with `V.twist = φ.toLinearMap` for `φ : M ≃ₗ[R] M`, then `Module.Dual R M` carries the dual
representation `(dualAction H ρ φ.symm.toLinearMap + dualAction H lam φ.symm.toLinearMap,
-dualAction H lam φ.symm.toLinearMap)` over `dualTwistHomModule φ.symm.toLinearMap`. -/
theorem IsHomPreJJRepr.dual {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {φ : M ≃ₗ[R] M}
    (hV : V.twist = φ.toLinearMap) (hρ : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction H ρ φ.symm.toLinearMap + dualAction H lam φ.symm.toLinearMap)
      (-dualAction H lam φ.symm.toLinearMap) := by
  have hsub : IsHomJJRepr H.plus (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction H ρ φ.symm.toLinearMap + dualAction H lam φ.symm.toLinearMap) := by
    have hd := hρ.toSubAdjacent.dual hV
    have heq : dualAction H.plus (ρ + lam) φ.symm.toLinearMap =
        dualAction H ρ φ.symm.toLinearMap + dualAction H lam φ.symm.toLinearMap := by
      ext x ξ u; simp
    rwa [heq] at hd
  have hcomm_rho : ∀ (z : A) (w : M), ρ z (φ.symm w) = φ.symm (ρ (H.twist z) w) := fun z w ↦ by
    have h1 := hρ.comp_twist_left_apply z (φ.symm w)
    rw [hV] at h1
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm h1)
  have hcomm_lam : ∀ (z : A) (w : M), lam z (φ.symm w) = φ.symm (lam (H.twist z) w) :=
    fun z w ↦ by
      have h1 := hρ.comp_twist_right_apply z (φ.symm w)
      rw [hV] at h1
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
      exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm h1)
  refine isHomPreJJRepr_iff.mpr
    ⟨hsub, fun x ↦ LinearMap.ext fun ξ ↦ LinearMap.ext fun u ↦ ?_,
      fun x y ↦ LinearMap.ext fun ξ ↦ LinearMap.ext fun u ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, dualTwistHomModule_twist,
      LinearMap.dualMap_apply, dualAction_apply_apply, LinearEquiv.coe_coe,
      hcomm_lam (H.twist x) u]
  · have hxy := hρ.mul_comp_twist_right_apply (H.twist x) (H.twist y) (φ.symm u)
    rw [hV] at hxy
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hxy
    have hmul : lam (H.mul (H.twist x) (H.twist y)) u =
        -(lam (H.twist (H.twist y)) (lam (H.twist x) (φ.symm u))) -
          lam (H.twist (H.twist y)) (ρ (H.twist x) (φ.symm u)) -
          ρ (H.twist (H.twist x)) (lam (H.twist y) (φ.symm u)) := by
      rw [eq_sub_iff_add_eq.mpr hxy]; abel
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.sub_apply, dualTwistHomModule_twist, LinearMap.dualMap_apply,
      dualAction_apply_apply, LinearEquiv.coe_coe, H.map_mul, hmul,
      hcomm_lam, hcomm_rho, map_sub, map_neg]
    abel

end Dual

section Coadjoint

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Corollary (`main.tex`, lines 809–817): the coadjoint representation of a regular left
Hom-pre-Jacobi–Jordan algebra `H` (with `H.twist = e.toLinearMap`) on `Module.Dual R A`. -/
theorem IsLeftHomPreJacobiJordan.isHomPreJJRepr_coadjoint {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) {e : A ≃ₗ[R] A} (he : H.twist = e.toLinearMap) :
    IsHomPreJJRepr H (dualTwistHomModule e.symm.toLinearMap)
      (dualAction H H.mul e.symm.toLinearMap + dualAction H H.mul.flip e.symm.toLinearMap)
      (-dualAction H H.mul.flip e.symm.toLinearMap) :=
  hH.isHomPreJJRepr_regular.dual he

/-- Corollary (`main.tex`, lines 819–831): the coadjoint semidirect product left
Hom-pre-Jacobi–Jordan algebra on `HomAlgebra R (A × Module.Dual R A)`. -/
theorem IsLeftHomPreJacobiJordan.coadjointSemidirect_isLeftHomPreJacobiJordan
    {H : HomAlgebra R A} (hH : IsLeftHomPreJacobiJordan H)
    {e : A ≃ₗ[R] A} (he : H.twist = e.toLinearMap) :
    IsLeftHomPreJacobiJordan
      (preJJSemidirectHomAlg H (dualTwistHomModule e.symm.toLinearMap)
        (dualAction H H.mul e.symm.toLinearMap + dualAction H H.mul.flip e.symm.toLinearMap)
        (-dualAction H H.mul.flip e.symm.toLinearMap)
        (hH.isHomPreJJRepr_coadjoint he).comp_twist_left
        (hH.isHomPreJJRepr_coadjoint he).comp_twist_right) :=
  (hH.isHomPreJJRepr_coadjoint he).semidirect_isLeftHomPreJacobiJordan hH

end Coadjoint

end DualAndCoadjoint

/-! ### 4. Concrete non-vacuity witness on `leftPreJJHomAlg` -/

section Witness

/-- Concrete non-vacuity witness on `leftPreJJHomAlg` (`ℚ × ℚ × ℚ × ℚ`) exercising
`isHomPreJJRepr_regular`, `preJJSemidirectHomAlg`, `toSubAdjacent`,
`isHomPreJJRepr_coadjoint`, and `coadjointSemidirect_isLeftHomPreJacobiJordan` with
`leftPreJJTwistEquiv`. -/
theorem leftPreJJ_rep_witness :
    let H := leftPreJJHomAlg
    let hH := leftPreJJ_witness.2.1
    let hreg := hH.isHomPreJJRepr_regular
    let hcoadj := hH.isHomPreJJRepr_coadjoint (e := leftPreJJTwistEquiv) rfl
    let S := preJJSemidirectHomAlg H H.toHomModule H.mul H.mul.flip
      hreg.comp_twist_left hreg.comp_twist_right
    let rhoStar := dualAction H H.mul leftPreJJTwistEquiv.symm.toLinearMap +
      dualAction H H.mul.flip leftPreJJTwistEquiv.symm.toLinearMap
    let lamStar := -dualAction H H.mul.flip leftPreJJTwistEquiv.symm.toLinearMap
    let SStar := preJJSemidirectHomAlg H (dualTwistHomModule leftPreJJTwistEquiv.symm.toLinearMap)
      rhoStar lamStar hcoadj.comp_twist_left hcoadj.comp_twist_right
    Nontrivial ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) ∧
      IsHomPreJJRepr H H.toHomModule H.mul H.mul.flip ∧
      IsHomJJRepr H.plus H.toHomModule (H.mul + H.mul.flip) ∧
      (∃ x y : ℚ × ℚ × ℚ × ℚ, (H.mul + H.mul.flip) x y ≠ 0) ∧
      IsLeftHomPreJacobiJordan S ∧
      S.twist ≠ LinearMap.id ∧
      (∃ a b : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ),
        (S.mul a b).1 ≠ 0 ∧ (S.mul a b).2 ≠ 0) ∧
      IsHomPreJJRepr H (dualTwistHomModule leftPreJJTwistEquiv.symm.toLinearMap)
        rhoStar lamStar ∧
      rhoStar ≠ 0 ∧
      lamStar ≠ 0 ∧
      IsLeftHomPreJacobiJordan SStar ∧
      ∃ p q : (ℚ × ℚ × ℚ × ℚ) × Module.Dual ℚ (ℚ × ℚ × ℚ × ℚ),
        (SStar.mul p q).2 ≠ 0 := by
  have hH : IsLeftHomPreJacobiJordan leftPreJJHomAlg := leftPreJJ_witness.2.1
  have hreg := hH.isHomPreJJRepr_regular
  have hcoadj := hH.isHomPreJJRepr_coadjoint (e := leftPreJJTwistEquiv) rfl
  let rhoStar := dualAction leftPreJJHomAlg leftPreJJHomAlg.mul
    leftPreJJTwistEquiv.symm.toLinearMap +
    dualAction leftPreJJHomAlg leftPreJJHomAlg.mul.flip leftPreJJTwistEquiv.symm.toLinearMap
  let lamStar := -dualAction leftPreJJHomAlg leftPreJJHomAlg.mul.flip
    leftPreJJTwistEquiv.symm.toLinearMap
  let e₀ : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 0)
  let e₁ : ℚ × ℚ × ℚ × ℚ := (0, 1, 0, 0)
  let e₂ : ℚ × ℚ × ℚ × ℚ := (0, 0, 1, 0)
  let ξ₃ : Module.Dual ℚ (ℚ × ℚ × ℚ × ℚ) :=
    { toFun := fun x ↦ x.2.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrhoStar_ne : rhoStar e₀ ξ₃ ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 e₂
    simp only [rhoStar, LinearMap.add_apply, dualAction_apply_apply, LinearEquiv.coe_coe,
      LinearMap.flip_apply, leftPreJJHomAlg_twist_apply, leftPreJJTwist_apply,
      leftPreJJHomAlg_mul_apply, leftPreJJMul_apply, leftPreJJTwistEquiv_symm_apply,
      LinearMap.zero_apply, e₀, e₂, ξ₃] at hval
    norm_num at hval
  have hlamStar_ne : lamStar e₀ ξ₃ ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 e₂
    simp only [lamStar, LinearMap.neg_apply, dualAction_apply_apply, LinearEquiv.coe_coe,
      LinearMap.flip_apply, leftPreJJHomAlg_twist_apply, leftPreJJTwist_apply,
      leftPreJJHomAlg_mul_apply, leftPreJJMul_apply, leftPreJJTwistEquiv_symm_apply,
      LinearMap.zero_apply, e₀, e₂, ξ₃] at hval
    norm_num at hval
  refine ⟨inferInstance, hreg, hreg.toSubAdjacent, ⟨e₂, e₀, fun h ↦ ?_⟩,
    hreg.semidirect_isLeftHomPreJacobiJordan hH, fun h ↦ ?_,
    ⟨(e₀, e₀), (e₁, e₁), ?_, ?_⟩, hcoadj, fun h ↦ ?_, fun h ↦ ?_,
    hH.coadjointSemidirect_isLeftHomPreJacobiJordan (e := leftPreJJTwistEquiv) rfl,
    ⟨(e₀, 0), (0, ξ₃), ?_⟩⟩
  · have h3 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.2) h
    simp [e₀, e₂] at h3
  · have h0 := congrArg (fun p : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ) ↦ p.1.1)
      (DFunLike.congr_fun h (e₀, 0))
    simp [e₀] at h0
  · intro h0; have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h0; simp [e₀, e₁] at h2
  · intro h0; have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h0; simp [e₀, e₁] at h2
  · apply hrhoStar_ne; simp [rhoStar, h]
  · apply hlamStar_ne; simp [lamStar, h]
  · intro h0; apply hrhoStar_ne; simpa [rhoStar] using h0

end Witness

end Papers.arxiv_2105_14650
