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

public import Papers.arxiv_2105_14650.OOperatorInducedPreJJ
public import Papers.arxiv_2105_14650.RepHomPreJacobiJordan

/-!
# $\mathcal{O}$-Operators and Nijenhuis Lifts of Left Hom-Pre-Jacobi–Jordan Algebras

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines
998–1102): $\mathcal{O}$-operators of left Hom-pre-Jacobi–Jordan algebras (``,
``), weight-zero Hom-Rota–Baxter specialization, direct-sum projection example,
passage to sub-adjacent Hom-Jacobi–Jordan $\mathcal{O}$-operators, graph subalgebras and
Rota–Baxter lifts on `preJJSemidirectHomAlg`, induced left Hom-pre-Jacobi–Jordan structures
`preJJOOperatorPreHomAlg` (``), Hom-Nijenhuis deformations and block lifts
(``), sub-adjacent Hom-Nijenhuis preservation, and a concrete non-vacuity witness
on `leftPreJJHomAlg`.

## Main declarations

- $\mathcal{O}$-operators, direct sum, and sub-adjacent passage (`main.tex`, lines 998–1021):
  `IsHomPreJJOOperator`, `isHomPreJJOOperator_def`, `isHomPreJJOOperator_iff`,
  `isHomRotaBaxterOp_zero_iff_isHomPreJJOOperator_regular`, `preJJDirectSumAction`,
  `preJJDirectSumFst`, `isHomPreJJRepr_directSum`, `isHomPreJJOOperator_directSumFst`,
  `IsHomPreJJOOperator.toSubAdjacent`.
- Graph subalgebra and Rota–Baxter lift (`main.tex`, lines 1022–1036):
  `isHomPreJJOOperator_iff_graph_closed`, `preJJOOperatorGraphHomAlg`,
  `preJJOOperatorGraphInclusion`, `IsLeftHomPreJacobiJordan.of_homAlgHom_injective`,
  `preJJOOperatorGraphHomAlg_isLeftHomPreJacobiJordan`,
  `isHomPreJJOOperator_iff_liftHat_isHomRotaBaxterOp`.
- Induced left Hom-pre-Jacobi–Jordan structure (`main.tex`, lines 1037–1059, ``):
  `preJJOOperatorPreMul`, `preJJOOperatorPreMul_multiplicative`, `preJJOOperatorPreHomAlg`,
  `IsHomPreJJOOperator.preHomAlg_isLeftHomPreJacobiJordan`,
  `IsHomPreJJOOperator.preHomAlg_plus_isHomJacobiJordan`, `preJJOOperatorPreToTargetHom`,
  `preJJOOperatorPrePlusToTargetPlusHom`.
- Nijenhuis deformations, block lifts, and sub-adjacent Nijenhuis (`main.tex`, lines 1060–1102,
  ``): `nijenhuisDeformHomAlg_antiHomAssociator`,
  `IsLeftHomPreJacobiJordan.nijenhuisDeform`,
  `isHomPreJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp`, `IsHomNijenhuisOp.plus`,
  `nijenhuisDeformHomAlg_plus`, `IsLeftHomPreJacobiJordan.nijenhuisDeform_plus_isHomJacobiJordan`.
- Concrete witness on `leftPreJJHomAlg`:
  `leftPreJJRotaBaxter`, `leftPreJJ_isHomRotaBaxterOp`, `leftPreJJ_isHomPreJJOOperator`,
  `leftPreJJ_oOperator_witness`.

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 998–1102):
  - Lines 998–1021 (``, ``): $\mathcal{O}$-operators, direct-sum
    example, and sub-adjacent $\mathcal{O}$-operator proposition.
  - Lines 1022–1036: graph subalgebra of $A \ltimes V$ and weight-zero Rota–Baxter lift
    $\widehat{T}$.
  - Lines 1037–1059 (``): induced left Hom-pre-Jacobi–Jordan algebra on $V$.
  - Lines 1060–1102 (``): Hom-Nijenhuis operators, deformed multiplication, block
    lift $N_T$, and sub-adjacent Hom-Jacobi–Jordan Nijenhuis operator.

## Formalization Notes

- Line 1003 (``) omits a closing parenthesis in `\lambda(T(v)u`.
- Lines 1006–1013 write `(V, \rho, \phi)` and `\rho_{A \oplus V}` without specifying the zero
  right action `\lambda_{A \oplus V} = 0` (`preJJDirectSumAction`,
  `isHomPreJJOOperator_directSumFst`), and lines 1024, 1031, 1034, 1039, 1078 likewise write
  `(V, \rho, \phi)` as shorthand for `(V, \rho, \lambda, \phi)`.
- Line 1069 writes `\ast_N : A \oplus A \to A` where the deformed multiplication
  `\cdot_N : A \times A \to A` (`nijenhuisDeformHomAlg`) is meant, and line 1100 writes
  `y \star N(x)` in place of `x \star N(y)` (`IsHomNijenhuisOp.plus`).
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. $\mathcal{O}$-operators, direct-sum example, and sub-adjacent passage -/

section OOperators

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- An $\mathcal{O}$-operator of `H : HomAlgebra R A` associated to `(V, ρ, lam)` is an
$R$-linear map `T : M →ₗ[R] A` satisfying `` and ``. -/
def IsHomPreJJOOperator (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) : Prop :=
  T ∘ₗ V.twist = H.twist ∘ₗ T ∧ ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + lam (T v) u)

/-- Definitional unfolding of `IsHomPreJJOOperator`. -/
theorem isHomPreJJOOperator_def (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) :
    IsHomPreJJOOperator H V ρ lam T =
      (T ∘ₗ V.twist = H.twist ∘ₗ T ∧
        ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + lam (T v) u)) := by
  rfl

/-- Characterization of `IsHomPreJJOOperator`. -/
@[simp, grind =]
theorem isHomPreJJOOperator_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} :
    IsHomPreJJOOperator H V ρ lam T ↔
      T ∘ₗ V.twist = H.twist ∘ₗ T ∧
        ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + lam (T v) u) := by
  exact Iff.rfl

/-- Twist commutation `` of an $\mathcal{O}$-operator. -/
theorem IsHomPreJJOOperator.comp_twist {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) : T ∘ₗ V.twist = H.twist ∘ₗ T :=
  (isHomPreJJOOperator_iff.mp hT).1

/-- Pointwise twist commutation of an $\mathcal{O}$-operator. -/
theorem IsHomPreJJOOperator.comp_twist_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) (v : M) : T (V.twist v) = H.twist (T v) :=
  DFunLike.congr_fun hT.comp_twist v

/-- Multiplicative identity `` of an $\mathcal{O}$-operator. -/
theorem IsHomPreJJOOperator.mul_eq {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) (u v : M) :
    H.mul (T u) (T v) = T (ρ (T u) v + lam (T v) u) :=
  (isHomPreJJOOperator_iff.mp hT).2 u v

/-- Weight-zero Hom-Rota–Baxter operators on `H` coincide with $\mathcal{O}$-operators
associated to the regular representation `(H.toHomModule, H.mul, H.mul.flip)`. -/
theorem isHomRotaBaxterOp_zero_iff_isHomPreJJOOperator_regular (H : HomAlgebra R A)
    (P : A →ₗ[R] A) :
    IsHomRotaBaxterOp H (0 : R) P ↔
      IsHomPreJJOOperator H H.toHomModule H.mul H.mul.flip P := by
  rw [isHomRotaBaxterOp_zero_iff, isHomPreJJOOperator_iff]
  rfl

/-- Direct-sum left action `ρ_{A ⊕ M}(a)(b, v) = (H.mul a b, ρ a v)` on `A × M` (`main.tex`,
lines 1008–1011). -/
def preJJDirectSumAction (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) :
    A →ₗ[R] Module.End R (A × M) where
  toFun a :=
    { toFun := fun p ↦ (H.mul a p.1, ρ a p.2)
      map_add' := fun p q ↦ Prod.ext (map_add (H.mul a) p.1 q.1) (map_add (ρ a) p.2 q.2)
      map_smul' := fun r p ↦ Prod.ext (map_smul (H.mul a) r p.1) (map_smul (ρ a) r p.2) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

/-- Definitional unfolding of `preJJDirectSumAction`. -/
theorem preJJDirectSumAction_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (a : A) (p : A × M) : preJJDirectSumAction H ρ a p = (H.mul a p.1, ρ a p.2) := by
  rfl

/-- Evaluation of `preJJDirectSumAction`. -/
@[simp, grind =]
theorem preJJDirectSumAction_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (a : A) (p : A × M) : preJJDirectSumAction H ρ a p = (H.mul a p.1, ρ a p.2) := by
  rfl

/-- First-coordinate projection `(A × M) →ₗ[R] A` (`main.tex`, line 1012). -/
def preJJDirectSumFst : (A × M) →ₗ[R] A :=
  LinearMap.fst R A M

/-- Definitional unfolding of `preJJDirectSumFst`. -/
theorem preJJDirectSumFst_def : (preJJDirectSumFst : (A × M) →ₗ[R] A) = LinearMap.fst R A M := by
  rfl

/-- Evaluation of `preJJDirectSumFst`. -/
@[simp, grind =]
theorem preJJDirectSumFst_apply (p : A × M) : (preJJDirectSumFst : (A × M) →ₗ[R] A) p = p.1 := by
  rfl

/-- `(H.toHomModule.prod V, preJJDirectSumAction H ρ, 0)` is a representation of any left
Hom-pre-Jacobi–Jordan algebra `H` when `IsHomJJRepr H.plus V ρ`. -/
theorem isHomPreJJRepr_directSum {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsLeftHomPreJacobiJordan H)
    (hρ : IsHomJJRepr H.plus V ρ) :
    IsHomPreJJRepr H (H.toHomModule.prod V) (preJJDirectSumAction H ρ) 0 := by
  have hcomm := (isLeftHomPreJacobiJordan_iff_antiCommutator H).mp hH
  refine isHomPreJJRepr_iff_pointwise.mpr
    ⟨fun x p ↦ Prod.ext (H.map_mul x p.1) (hρ.comp_twist_apply x p.2),
      fun x y p ↦ Prod.ext (hcomm x y p.1) (by simpa using hρ.map_mul_comp_apply x y p.2),
      fun _ _ ↦ Prod.ext (by simp) (by simp),
      fun _ _ _ ↦ Prod.ext (by simp) (by simp)⟩

/-- Direct-sum example (`main.tex`, lines 1006–1013): for a left Hom-pre-Jacobi–Jordan algebra `H`
and a representation `(V, ρ, lam)`, `(H.toHomModule.prod V, preJJDirectSumAction H ρ, 0)` is a
representation of `H` and `preJJDirectSumFst` is an $\mathcal{O}$-operator associated to it. -/
theorem isHomPreJJOOperator_directSumFst {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (hH : IsLeftHomPreJacobiJordan H)
    (hρ : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H (H.toHomModule.prod V) (preJJDirectSumAction H ρ) 0 ∧
      IsHomPreJJOOperator H (H.toHomModule.prod V) (preJJDirectSumAction H ρ) 0
        preJJDirectSumFst :=
  ⟨isHomPreJJRepr_directSum hH hρ.toIsHomJJRepr_plus,
    isHomPreJJOOperator_iff.mpr ⟨LinearMap.ext fun _ ↦ rfl, fun _ _ ↦ by simp⟩⟩

/-- Sub-adjacent passage (`main.tex`, lines 1018–1021): any $\mathcal{O}$-operator `T` of `H`
associated to `(V, ρ, lam)` is an $\mathcal{O}$-operator of `H.plus` associated to
`(V, ρ + lam)`. -/
theorem IsHomPreJJOOperator.toSubAdjacent {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) :
    IsHomJJOOperator H.plus V (ρ + lam) T := by
  refine isHomJJOOperator_iff.mpr ⟨hT.comp_twist, fun u v ↦ ?_⟩
  simp only [HomAlgebra.plus_mul_apply, LinearMap.add_apply, hT.mul_eq u v, hT.mul_eq v u,
    ← map_add]
  congr 1
  abel

end OOperators

/-! ### 2. Graph subalgebra and Rota–Baxter lift on `preJJSemidirectHomAlg` -/

section GraphAndRotaBaxterLift

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Characterization (`main.tex`, lines 1023–1027): `T : M →ₗ[R] A` is an $\mathcal{O}$-operator
of `H` associated to `(V, ρ, lam)` if and only if `jjOOperatorGraphSubmodule T` is closed under
the twist and multiplication of `preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂`. -/
theorem isHomPreJJOOperator_iff_graph_closed {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (T : M →ₗ[R] A) :
    IsHomPreJJOOperator H V ρ lam T ↔
      (∀ p ∈ jjOOperatorGraphSubmodule T,
        (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).twist p ∈
          jjOOperatorGraphSubmodule T) ∧
        ∀ p ∈ jjOOperatorGraphSubmodule T, ∀ q ∈ jjOOperatorGraphSubmodule T,
          (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).mul p q ∈
            jjOOperatorGraphSubmodule T := by
  rw [isHomPreJJOOperator_iff]
  refine ⟨fun ⟨htw, hmul⟩ ↦ ⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩,
    fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun v ↦
        ((mem_jjOOperatorGraphSubmodule_iff T _).mp (htw (T v, v) rfl)).symm,
      fun u v ↦ (mem_jjOOperatorGraphSubmodule_iff T _).mp (hmul (T u, u) rfl (T v, v) rfl)⟩⟩
  · rw [mem_jjOOperatorGraphSubmodule_iff] at hp ⊢
    simp only [preJJSemidirectHomAlg_twist, hp]
    exact (DFunLike.congr_fun htw p.2).symm
  · rw [mem_jjOOperatorGraphSubmodule_iff] at hp hq ⊢
    simp only [preJJSemidirectHomAlg_mul_apply, hp, hq]
    exact hmul p.2 q.2

/-- Graph Hom-algebra on `jjOOperatorGraphSubmodule T` induced by an $\mathcal{O}$-operator
`T` (`main.tex`, lines 1024–1027). -/
def preJJOOperatorGraphHomAlg {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T) :
    HomAlgebra R (jjOOperatorGraphSubmodule T) where
  twist := (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).twist.restrict
    ((isHomPreJJOOperator_iff_graph_closed hcomp₁ hcomp₂ T).mp hT).1
  mul := LinearMap.mk₂ R
    (fun p q ↦ ⟨(preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).mul p.1 q.1,
      ((isHomPreJJOOperator_iff_graph_closed hcomp₁ hcomp₂ T).mp hT).2 _ p.2 _ q.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul]))
  map_mul' p q := Subtype.ext
    ((preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).map_mul p.1 q.1)

/-- Evaluation of the twist map on `preJJOOperatorGraphHomAlg`. -/
@[simp, grind =]
theorem preJJOOperatorGraphHomAlg_twist_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T)
    (p : jjOOperatorGraphSubmodule T) :
    ((preJJOOperatorGraphHomAlg hcomp₁ hcomp₂ hT).twist p : A × M) =
      (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).twist p.1 := by
  rfl

/-- Evaluation of multiplication on `preJJOOperatorGraphHomAlg`. -/
@[simp, grind =]
theorem preJJOOperatorGraphHomAlg_mul_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T)
    (p q : jjOOperatorGraphSubmodule T) :
    ((preJJOOperatorGraphHomAlg hcomp₁ hcomp₂ hT).mul p q : A × M) =
      (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂).mul p.1 q.1 := by
  rfl

/-- Canonical Hom-algebra embedding of `preJJOOperatorGraphHomAlg` into
`preJJSemidirectHomAlg`. -/
def preJJOOperatorGraphInclusion {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T) :
    HomAlgebraHom (preJJOOperatorGraphHomAlg hcomp₁ hcomp₂ hT)
      (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂) where
  toLinearMap := (jjOOperatorGraphSubmodule T).subtype
  map_twist' _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `preJJOOperatorGraphInclusion`. -/
@[simp, grind =]
theorem preJJOOperatorGraphInclusion_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T)
    (p : jjOOperatorGraphSubmodule T) :
    preJJOOperatorGraphInclusion hcomp₁ hcomp₂ hT p = p.1 := by
  rfl

/-- Any multiplicative Hom-algebra admitting an injective Hom-algebra morphism into a left
Hom-pre-Jacobi–Jordan algebra is left Hom-pre-Jacobi–Jordan. -/
theorem IsLeftHomPreJacobiJordan.of_homAlgHom_injective {B : Type*} [AddCommGroup B] [Module R B]
    {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} (hH₂ : IsLeftHomPreJacobiJordan H₂)
    (f : HomAlgebraHom H₁ H₂) (hf : Function.Injective f) :
    IsLeftHomPreJacobiJordan H₁ := by
  rw [isLeftHomPreJacobiJordan_iff]
  intro x y z
  apply hf
  have hmap (a b c : A) :
      f (antiHomAssociator H₁ a b c) = antiHomAssociator H₂ (f a) (f b) (f c) := by
    simp only [antiHomAssociator_apply, f.map_add, f.map_mul, f.map_twist]
  rw [hmap, f.map_neg, hmap, hH₂.antiHomAssociator_swap (f x) (f y) (f z)]

/-- The graph Hom-algebra `preJJOOperatorGraphHomAlg` is a left Hom-pre-Jacobi–Jordan
subalgebra of `preJJSemidirectHomAlg`. -/
theorem preJJOOperatorGraphHomAlg_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M}
    (hH : IsLeftHomPreJacobiJordan H) (hρ : IsHomPreJJRepr H V ρ lam)
    {T : M →ₗ[R] A} (hT : IsHomPreJJOOperator H V ρ lam T) :
    IsLeftHomPreJacobiJordan
      (preJJOOperatorGraphHomAlg hρ.comp_twist_left hρ.comp_twist_right hT) :=
  (hρ.semidirect_isLeftHomPreJacobiJordan hH).of_homAlgHom_injective
    (preJJOOperatorGraphInclusion hρ.comp_twist_left hρ.comp_twist_right hT)
    Subtype.val_injective

/-- Rota–Baxter lift (`main.tex`, lines 1030–1036): `T : M →ₗ[R] A` is an $\mathcal{O}$-operator
of `H` associated to `(V, ρ, lam)` if and only if `jjLiftHat T` is a weight-zero
Hom-Rota–Baxter operator on `preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂`. -/
theorem isHomPreJJOOperator_iff_liftHat_isHomRotaBaxterOp {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (T : M →ₗ[R] A) :
    IsHomPreJJOOperator H V ρ lam T ↔
      IsHomRotaBaxterOp (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂) (0 : R)
        (jjLiftHat T) := by
  rw [isHomPreJJOOperator_iff, isHomRotaBaxterOp_zero_iff]
  refine ⟨fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun p ↦ Prod.ext (by
        simpa using DFunLike.congr_fun htw p.2) (by simp), fun p q ↦ by simp [hmul p.2 q.2]⟩,
    fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun v ↦ by
        simpa using congrArg Prod.fst (DFunLike.congr_fun htw (0, v)),
      fun u v ↦ by simpa using congrArg Prod.fst (hmul (0, u) (0, v))⟩⟩

end GraphAndRotaBaxterLift

/-! ### 3. Induced left Hom-pre-Jacobi–Jordan structure on `M` -/

section InducedLeftPreJJ

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Induced bilinear product `u ⊺ v := ρ (T u) v + lam (T v) u` on `M` (``,
`main.tex`, line 1041). -/
def preJJOOperatorPreMul (_H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M where
  toFun u :=
    { toFun := fun v ↦ ρ (T u) v + lam (T v) u
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r v ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
      RingHom.id_apply]

/-- Definitional unfolding of `preJJOOperatorPreMul`. -/
theorem preJJOOperatorPreMul_def (H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) (u v : M) :
    preJJOOperatorPreMul H ρ lam T u v = ρ (T u) v + lam (T v) u := by
  rfl

/-- Evaluation of `preJJOOperatorPreMul`. -/
@[simp, grind =]
theorem preJJOOperatorPreMul_apply (H : HomAlgebra R A) (ρ lam : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) (u v : M) :
    preJJOOperatorPreMul H ρ lam T u v = ρ (T u) v + lam (T v) u := by
  rfl

/-- Twist multiplicativity of `preJJOOperatorPreMul` under `hcomp₁`, `hcomp₂`, and
`T ∘ₗ V.twist = H.twist ∘ₗ T`. -/
theorem preJJOOperatorPreMul_multiplicative (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) (u v : M) :
    V.twist (preJJOOperatorPreMul H ρ lam T u v) =
      preJJOOperatorPreMul H ρ lam T (V.twist u) (V.twist v) := by
  have h1 := DFunLike.congr_fun (hcomp₁ (T u)) v
  have h2 := DFunLike.congr_fun (hcomp₂ (T v)) u
  have htu := DFunLike.congr_fun hTtw u
  have htv := DFunLike.congr_fun hTtw v
  simp only [LinearMap.comp_apply] at h1 h2 htu htv
  simp only [preJJOOperatorPreMul_apply, map_add, h1, h2, htu, htv]

/-- Induced multiplicative Hom-algebra `(M, preJJOOperatorPreMul H ρ lam T, V.twist)`
(``, `main.tex`, lines 1038–1046). -/
def preJJOOperatorPreHomAlg (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) : HomAlgebra R M where
  twist := V.twist
  mul := preJJOOperatorPreMul H ρ lam T
  map_mul' := preJJOOperatorPreMul_multiplicative H V ρ lam T hcomp₁ hcomp₂ hTtw

/-- Underlying Hom-module of `preJJOOperatorPreHomAlg`. -/
@[simp, grind =]
theorem preJJOOperatorPreHomAlg_toHomModule (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) :
    (preJJOOperatorPreHomAlg H V ρ lam T hcomp₁ hcomp₂ hTtw).toHomModule = V := by
  rfl

/-- Evaluation of the twist map of `preJJOOperatorPreHomAlg`. -/
@[grind =]
theorem preJJOOperatorPreHomAlg_twist (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) :
    (preJJOOperatorPreHomAlg H V ρ lam T hcomp₁ hcomp₂ hTtw).twist = V.twist := by
  rfl

/-- Evaluation of the multiplication of `preJJOOperatorPreHomAlg`. -/
@[simp, grind =]
theorem preJJOOperatorPreHomAlg_mul_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ lam : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) (u v : M) :
    (preJJOOperatorPreHomAlg H V ρ lam T hcomp₁ hcomp₂ hTtw).mul u v =
      ρ (T u) v + lam (T v) u := by
  rfl

/-- Proposition `` (`main.tex`, lines 1038–1059): for an $\mathcal{O}$-operator
`T` associated to a representation `(V, ρ, lam)` of `H`, `preJJOOperatorPreHomAlg` is a left
Hom-pre-Jacobi–Jordan algebra. (No left Hom-pre-Jacobi–Jordan assumption on `H` is needed.) -/
theorem IsHomPreJJOOperator.preHomAlg_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) (hρ : IsHomPreJJRepr H V ρ lam) :
    IsLeftHomPreJacobiJordan
      (preJJOOperatorPreHomAlg H V ρ lam T hρ.comp_twist_left hρ.comp_twist_right
        hT.comp_twist) := by
  refine (isLeftHomPreJacobiJordan_iff _).mpr fun u v w ↦ ?_
  have hTw (z : M) : T (V.twist z) = H.twist (T z) := hT.comp_twist_apply z
  have hr := hρ.plus_mul_comp_apply (T u) (T v) w
  have hl1 := hρ.mul_comp_twist_right_apply (T v) (T w) u
  have hl2 := hρ.mul_comp_twist_right_apply (T u) (T w) v
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at hr hl1 hl2
  have hsum :
      (ρ (H.mul (T u) (T v) + H.mul (T v) (T u)) (V.twist w) +
          ρ (H.twist (T v)) (ρ (T u) w) + ρ (H.twist (T u)) (ρ (T v) w)) +
        (lam (H.twist (T w)) (lam (T v) u) + lam (H.mul (T v) (T w)) (V.twist u) +
          ρ (H.twist (T v)) (lam (T w) u) + lam (H.twist (T w)) (ρ (T v) u)) +
        (lam (H.twist (T w)) (lam (T u) v) + lam (H.mul (T u) (T w)) (V.twist v) +
          ρ (H.twist (T u)) (lam (T w) v) + lam (H.twist (T w)) (ρ (T u) v)) = 0 := by
    rw [hr, hl1, hl2, zero_add, zero_add]
  rw [eq_neg_iff_add_eq_zero, ← hsum]
  simp only [antiHomAssociator_apply, preJJOOperatorPreHomAlg_mul_apply,
    preJJOOperatorPreHomAlg_twist]
  rw [← hT.mul_eq u v, ← hT.mul_eq v w, ← hT.mul_eq v u, ← hT.mul_eq u w]
  simp only [map_add, LinearMap.add_apply, hTw]
  abel

/-- Sub-adjacent Hom-Jacobi–Jordan structure on `(preJJOOperatorPreHomAlg ...).plus`. -/
theorem IsHomPreJJOOperator.preHomAlg_plus_isHomJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T) (hρ : IsHomPreJJRepr H V ρ lam) :
    IsHomJacobiJordan
      (preJJOOperatorPreHomAlg H V ρ lam T hρ.comp_twist_left hρ.comp_twist_right
        hT.comp_twist).plus :=
  (hT.preHomAlg_isLeftHomPreJacobiJordan hρ).plus_isHomJacobiJordan

/-- Proposition `` (morphism part, `main.tex`, lines 1043–1046): `T` is a
Hom-algebra morphism from `preJJOOperatorPreHomAlg` to `H`. -/
def preJJOOperatorPreToTargetHom {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    HomAlgebraHom (preJJOOperatorPreHomAlg H V ρ lam T hcomp₁ hcomp₂ hT.comp_twist) H where
  toLinearMap := T
  map_twist' u := hT.comp_twist_apply u
  map_mul' u v := (hT.mul_eq u v).symm

/-- Evaluation of `preJJOOperatorPreToTargetHom`. -/
@[simp, grind =]
theorem preJJOOperatorPreToTargetHom_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (u : M) :
    preJJOOperatorPreToTargetHom hT hcomp₁ hcomp₂ u = T u := by
  rfl

/-- Induced Hom-algebra morphism from `(preJJOOperatorPreHomAlg ...).plus` to `H.plus`. -/
def preJJOOperatorPrePlusToTargetPlusHom {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) :
    HomAlgebraHom (preJJOOperatorPreHomAlg H V ρ lam T hcomp₁ hcomp₂ hT.comp_twist).plus
      H.plus where
  toLinearMap := T
  map_twist' u := hT.comp_twist_apply u
  map_mul' u v := by
    simp only [HomAlgebra.plus_mul_apply, preJJOOperatorPreHomAlg_mul_apply, map_add, hT.mul_eq]

/-- Evaluation of `preJJOOperatorPrePlusToTargetPlusHom`. -/
@[simp, grind =]
theorem preJJOOperatorPrePlusToTargetPlusHom_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomPreJJOOperator H V ρ lam T)
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (u : M) :
    preJJOOperatorPrePlusToTargetPlusHom hT hcomp₁ hcomp₂ u = T u := by
  rfl

end InducedLeftPreJJ

/-! ### 4. Nijenhuis deformations, block lifts, and sub-adjacent Nijenhuis -/

section NijenhuisAndBlockLift

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Explicit expansion of the anti-Hom-associator of `nijenhuisDeformHomAlg H N hN` in terms of
`antiHomAssociator H`. -/
theorem nijenhuisDeformHomAlg_antiHomAssociator {H : HomAlgebra R A} {N : A →ₗ[R] A}
    (hN : IsHomNijenhuisOp H N) (x y z : A) :
    antiHomAssociator (nijenhuisDeformHomAlg H N hN) x y z =
      antiHomAssociator H (N x) (N y) z + antiHomAssociator H (N x) y (N z) +
        antiHomAssociator H x (N y) (N z) -
        N (antiHomAssociator H (N x) y z + antiHomAssociator H x (N y) z +
          antiHomAssociator H x y (N z)) +
        N (N (antiHomAssociator H x y z)) := by
  have htw (w : A) : N (H.twist w) = H.twist (N w) := DFunLike.congr_fun hN.1 w
  have hcrossL (a b c : A) :
      H.mul (N (H.mul a b)) (H.twist (N c)) =
        N (H.mul (N (H.mul a b)) (H.twist c)) + N (H.mul (H.mul a b) (H.twist (N c))) -
          N (N (H.mul (H.mul a b) (H.twist c))) := by
    rw [← htw c, hN.2 (H.mul a b) (H.twist c), map_sub, map_add, htw c]
  have hcrossR (a b c : A) :
      H.mul (H.twist (N a)) (N (H.mul b c)) =
        N (H.mul (H.twist (N a)) (H.mul b c)) + N (H.mul (H.twist a) (N (H.mul b c))) -
          N (N (H.mul (H.twist a) (H.mul b c))) := by
    rw [← htw a, hN.2 (H.twist a) (H.mul b c), map_sub, map_add, htw a]
  have hleft :
      (nijenhuisDeformHomAlg H N hN).mul ((nijenhuisDeformHomAlg H N hN).mul x y)
          ((nijenhuisDeformHomAlg H N hN).twist z) =
        H.mul (H.mul (N x) (N y)) (H.twist z) + H.mul (H.mul (N x) y) (H.twist (N z)) +
          H.mul (H.mul x (N y)) (H.twist (N z)) - N (H.mul (H.mul (N x) y) (H.twist z)) -
          N (H.mul (H.mul x (N y)) (H.twist z)) - N (H.mul (H.mul x y) (H.twist (N z))) +
          N (N (H.mul (H.mul x y) (H.twist z))) := by
    simp only [nijenhuisDeformHomAlg_mul_apply, nijenhuisDeformHomAlg_twist]
    rw [← hN.2 x y, htw z]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [hcrossL x y z]
    abel
  have hright :
      (nijenhuisDeformHomAlg H N hN).mul ((nijenhuisDeformHomAlg H N hN).twist x)
          ((nijenhuisDeformHomAlg H N hN).mul y z) =
        H.mul (H.twist (N x)) (H.mul (N y) z) + H.mul (H.twist (N x)) (H.mul y (N z)) +
          H.mul (H.twist x) (H.mul (N y) (N z)) - N (H.mul (H.twist (N x)) (H.mul y z)) -
          N (H.mul (H.twist x) (H.mul (N y) z)) - N (H.mul (H.twist x) (H.mul y (N z))) +
          N (N (H.mul (H.twist x) (H.mul y z))) := by
    simp only [nijenhuisDeformHomAlg_mul_apply, nijenhuisDeformHomAlg_twist]
    rw [← hN.2 y z, htw x]
    simp only [map_sub, map_add]
    rw [hcrossR x y z]
    abel
  simp only [antiHomAssociator_apply, hleft, hright, map_add]
  abel

/-- Nijenhuis deformation (``, `main.tex`, lines 1061–1075): if `H` is a left
Hom-pre-Jacobi–Jordan algebra and `N` is a Hom-Nijenhuis operator on `H`, then
`nijenhuisDeformHomAlg H N hN` is a left Hom-pre-Jacobi–Jordan algebra (and
`nijenhuisHomAlgHom H N hN` is a Hom-algebra morphism back to `H`). -/
theorem IsLeftHomPreJacobiJordan.nijenhuisDeform {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) {N : A →ₗ[R] A} (hN : IsHomNijenhuisOp H N) :
    IsLeftHomPreJacobiJordan (nijenhuisDeformHomAlg H N hN) := by
  refine (isLeftHomPreJacobiJordan_iff _).mpr fun x y z ↦ ?_
  have h1 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap (N x) (N y) z)
  have h2 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap (N x) y (N z))
  have h3 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x (N y) (N z))
  have h4 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap (N x) y z)
  have h5 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x (N y) z)
  have h6 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x y (N z))
  have h7 := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x y z)
  rw [eq_neg_iff_add_eq_zero]
  rw [nijenhuisDeformHomAlg_antiHomAssociator hN x y z,
    nijenhuisDeformHomAlg_antiHomAssociator hN y x z]
  have hsum :
      (antiHomAssociator H (N x) (N y) z + antiHomAssociator H (N y) (N x) z) +
        (antiHomAssociator H (N x) y (N z) + antiHomAssociator H y (N x) (N z)) +
        (antiHomAssociator H x (N y) (N z) + antiHomAssociator H (N y) x (N z)) -
        N ((antiHomAssociator H (N x) y z + antiHomAssociator H y (N x) z) +
          (antiHomAssociator H x (N y) z + antiHomAssociator H (N y) x z) +
          (antiHomAssociator H x y (N z) + antiHomAssociator H y x (N z))) +
        N (N (antiHomAssociator H x y z + antiHomAssociator H y x z)) = 0 := by
    rw [h1, h2, h3, h4, h5, h6, h7]
    simp
  rw [← hsum]
  simp only [map_add]
  abel

/-- Block Nijenhuis characterization (`main.tex`, lines 1077–1089): `T : M →ₗ[R] A` is an
$\mathcal{O}$-operator of `H` associated to `(V, ρ, lam)` if and only if `jjNijenhuisBlock T`
is a Hom-Nijenhuis operator on `preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂`. -/
theorem isHomPreJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M}
    (hcomp₁ : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hcomp₂ : ∀ x : A, V.twist ∘ₗ lam x = lam (H.twist x) ∘ₗ V.twist) (T : M →ₗ[R] A) :
    IsHomPreJJOOperator H V ρ lam T ↔
      IsHomNijenhuisOp (preJJSemidirectHomAlg H V ρ lam hcomp₁ hcomp₂)
        (jjNijenhuisBlock T) := by
  rw [isHomPreJJOOperator_iff_liftHat_isHomRotaBaxterOp hcomp₁ hcomp₂ T,
    isHomRotaBaxterOp_zero_iff, isHomNijenhuisOp_iff]
  exact and_congr Iff.rfl (forall₂_congr fun p q ↦ by simp [jjNijenhuisBlock_def])

/-- Sub-adjacent Hom-Nijenhuis preservation (`main.tex`, lines 1090–1102): any Hom-Nijenhuis
operator `N` on `H` is a Hom-Nijenhuis operator on `H.plus`. -/
theorem IsHomNijenhuisOp.plus {H : HomAlgebra R A} {N : A →ₗ[R] A}
    (hN : IsHomNijenhuisOp H N) : IsHomNijenhuisOp H.plus N := by
  refine isHomNijenhuisOp_iff.mpr ⟨hN.1, fun x y ↦ ?_⟩
  simp only [HomAlgebra.plus_mul_apply, hN.2 x y, hN.2 y x]
  rw [← map_add N]
  congr 1
  rw [map_add N]
  abel

/-- Taking the anticommutator `plus` Hom-algebra commutes with Hom-Nijenhuis deformation. -/
theorem nijenhuisDeformHomAlg_plus {H : HomAlgebra R A} {N : A →ₗ[R] A}
    (hN : IsHomNijenhuisOp H N) :
    (nijenhuisDeformHomAlg H N hN).plus = nijenhuisDeformHomAlg H.plus N hN.plus := by
  refine HomAlgebra.ext rfl (LinearMap.ext₂ fun x y ↦ ?_)
  simp only [HomAlgebra.plus_mul_apply, nijenhuisDeformHomAlg_mul_apply, map_add]
  abel

/-- The sub-adjacent Hom-algebra `(nijenhuisDeformHomAlg H N hN).plus` of the Nijenhuis
deformation of a left Hom-pre-Jacobi–Jordan algebra `H` is Hom-Jacobi–Jordan. -/
theorem IsLeftHomPreJacobiJordan.nijenhuisDeform_plus_isHomJacobiJordan {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) {N : A →ₗ[R] A} (hN : IsHomNijenhuisOp H N) :
    IsHomJacobiJordan (nijenhuisDeformHomAlg H N hN).plus :=
  (hH.nijenhuisDeform hN).plus_isHomJacobiJordan

end NijenhuisAndBlockLift

/-! ### 5. Concrete witness on `leftPreJJHomAlg` -/

section Witness

/-- Diagonal weight-zero Hom-Rota–Baxter operator
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, 2⁻¹ * x₂, 3⁻¹ * x₃)` on `leftPreJJHomAlg`. -/
def leftPreJJRotaBaxter : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) where
  toFun x := (x.1, x.2.1, (2 : ℚ)⁻¹ * x.2.2.1, (3 : ℚ)⁻¹ * x.2.2.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

/-- Definitional unfolding of `leftPreJJRotaBaxter`. -/
theorem leftPreJJRotaBaxter_def (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJRotaBaxter x = (x.1, x.2.1, (2 : ℚ)⁻¹ * x.2.2.1, (3 : ℚ)⁻¹ * x.2.2.2) := by
  rfl

/-- Coordinatewise evaluation of `leftPreJJRotaBaxter`. -/
@[simp, grind =]
theorem leftPreJJRotaBaxter_apply (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJRotaBaxter x = (x.1, x.2.1, (2 : ℚ)⁻¹ * x.2.2.1, (3 : ℚ)⁻¹ * x.2.2.2) := by
  rfl

/-- `leftPreJJRotaBaxter` is a weight-zero Hom-Rota–Baxter operator on `leftPreJJHomAlg`. -/
theorem leftPreJJ_isHomRotaBaxterOp :
    IsHomRotaBaxterOp leftPreJJHomAlg (0 : ℚ) leftPreJJRotaBaxter := by
  refine (isHomRotaBaxterOp_zero_iff leftPreJJHomAlg leftPreJJRotaBaxter).mpr
    ⟨LinearMap.ext fun x ↦ ?_, fun x y ↦ ?_⟩
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring

/-- `leftPreJJRotaBaxter` is an $\mathcal{O}$-operator on `leftPreJJHomAlg` associated to the
regular representation `(leftPreJJHomAlg.toHomModule, leftPreJJHomAlg.mul,
leftPreJJHomAlg.mul.flip)`. -/
theorem leftPreJJ_isHomPreJJOOperator :
    IsHomPreJJOOperator leftPreJJHomAlg leftPreJJHomAlg.toHomModule leftPreJJHomAlg.mul
      leftPreJJHomAlg.mul.flip leftPreJJRotaBaxter :=
  (isHomRotaBaxterOp_zero_iff_isHomPreJJOOperator_regular leftPreJJHomAlg
    leftPreJJRotaBaxter).mp leftPreJJ_isHomRotaBaxterOp

/-- Concrete non-vacuity witness on `leftPreJJHomAlg` exercising `leftPreJJRotaBaxter`,
`IsHomPreJJOOperator`, `preJJOOperatorPreHomAlg`, `preJJOOperatorGraphHomAlg`, `jjLiftHat`,
`jjNijenhuisBlock`, `nijenhuisDeformHomAlg`, and `IsHomNijenhuisOp.plus` with nontrivial nonzero
multiplications. -/
theorem leftPreJJ_oOperator_witness :
    let H := leftPreJJHomAlg
    let T := leftPreJJRotaBaxter
    let hH := leftPreJJ_witness.2.1
    let hreg := hH.isHomPreJJRepr_regular
    let hT := leftPreJJ_isHomPreJJOOperator
    let P := preJJOOperatorPreHomAlg H H.toHomModule H.mul H.mul.flip T
      hreg.comp_twist_left hreg.comp_twist_right hT.comp_twist
    let G := preJJOOperatorGraphHomAlg hreg.comp_twist_left hreg.comp_twist_right hT
    let S := preJJSemidirectHomAlg H H.toHomModule H.mul H.mul.flip
      hreg.comp_twist_left hreg.comp_twist_right
    let hN := (isHomPreJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp
      hreg.comp_twist_left hreg.comp_twist_right T).mp hT
    let SN := nijenhuisDeformHomAlg S (jjNijenhuisBlock T) hN
    T ≠ 0 ∧ T ≠ LinearMap.id ∧ IsHomRotaBaxterOp H (0 : ℚ) T ∧
      IsHomPreJJOOperator H H.toHomModule H.mul H.mul.flip T ∧
      IsLeftHomPreJacobiJordan P ∧ (∃ u v : ℚ × ℚ × ℚ × ℚ, P.mul u v ≠ 0) ∧
      IsLeftHomPreJacobiJordan G ∧ (∃ u v : jjOOperatorGraphSubmodule T, G.mul u v ≠ 0) ∧
      IsHomRotaBaxterOp S (0 : ℚ) (jjLiftHat T) ∧
      IsHomNijenhuisOp S (jjNijenhuisBlock T) ∧
      IsLeftHomPreJacobiJordan SN ∧
      (∃ p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ), SN.mul p q ≠ 0) ∧
      IsHomNijenhuisOp S.plus (jjNijenhuisBlock T) ∧
      IsHomJacobiJordan (nijenhuisDeformHomAlg S.plus (jjNijenhuisBlock T) hN.plus) := by
  have hH := leftPreJJ_witness.2.1
  have hreg := hH.isHomPreJJRepr_regular
  have hT := leftPreJJ_isHomPreJJOOperator
  have hN := (isHomPreJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp
    hreg.comp_twist_left hreg.comp_twist_right leftPreJJRotaBaxter).mp hT
  let e₀ : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 0)
  let e₁ : ℚ × ℚ × ℚ × ℚ := (0, 1, 0, 0)
  let e₂ : ℚ × ℚ × ℚ × ℚ := (0, 0, 1, 0)
  let ge₀ : jjOOperatorGraphSubmodule leftPreJJRotaBaxter := ⟨(leftPreJJRotaBaxter e₀, e₀), rfl⟩
  let ge₁ : jjOOperatorGraphSubmodule leftPreJJRotaBaxter := ⟨(leftPreJJRotaBaxter e₁, e₁), rfl⟩
  refine ⟨fun h0 ↦ ?_, fun hid ↦ ?_, leftPreJJ_isHomRotaBaxterOp, hT,
    hT.preHomAlg_isLeftHomPreJacobiJordan hreg, ⟨e₀, e₁, fun h ↦ ?_⟩,
    preJJOOperatorGraphHomAlg_isLeftHomPreJacobiJordan hH hreg hT, ⟨ge₀, ge₁, fun h ↦ ?_⟩,
    (isHomPreJJOOperator_iff_liftHat_isHomRotaBaxterOp
      hreg.comp_twist_left hreg.comp_twist_right leftPreJJRotaBaxter).mp hT,
    hN, (hreg.semidirect_isLeftHomPreJacobiJordan hH).nijenhuisDeform hN,
    ⟨(0, e₀), (0, e₁), fun h ↦ ?_⟩, hN.plus,
    nijenhuisDeformHomAlg_plus hN ▸
      (hreg.semidirect_isLeftHomPreJacobiJordan hH).nijenhuisDeform_plus_isHomJacobiJordan hN⟩
  · have h1 := congrArg Prod.fst (DFunLike.congr_fun h0 e₀)
    simp [e₀] at h1
  · have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) (DFunLike.congr_fun hid e₂)
    simp [e₂] at h2
  · have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h
    simp [e₀, e₁] at h2
  · have h2 := congrArg (fun u : jjOOperatorGraphSubmodule leftPreJJRotaBaxter ↦ u.1.1.2.2.1) h
    simp [ge₀, ge₁, e₀, e₁] at h2
  · have h2 := congrArg (fun p : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ) ↦ p.2.2.2.1) h
    simp [e₀, e₁] at h2

end Witness

end Papers.arxiv_2105_14650
