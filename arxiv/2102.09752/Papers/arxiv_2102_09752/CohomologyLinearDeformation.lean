module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2102_09752.TwistedRotaBaxter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cohomology and Linear Deformations of Twisted Relative Rota–Baxter Operators

This module formalizes Section 3 and Subsection 4.1 of Apurba Das and Shuangjian Guo, *Twisted
relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras* (`arXiv:2102.09752v1`),
in Lean with standard axioms. Section 3 and the algebraic constructions of Subsection 4.1 are
formulated over an arbitrary commutative ring `R` without finite-dimensionality hypotheses, while
the polynomial coefficient characterizations of linear deformations and their equivalences are
proved over any field `𝕜` of characteristic zero (strictly generalizing `ℂ`).

## Main declarations

- `Papers.«arxiv-2102.09752».inducedLact`, `Papers.«arxiv-2102.09752».inducedRact`,
  `Papers.«arxiv-2102.09752».inducedRhoRight`, `Papers.«arxiv-2102.09752».operatorBimodule`:
  representation `(L, \overline{ρ}^L, \overline{ρ}^R)` of `(V, ⁅·, ·⁆_K)` on `L` and operator
  commutator identities.
- `Papers.«arxiv-2102.09752».OperatorCochain`, `Papers.«arxiv-2102.09752».operatorDifferential`,
  `Papers.«arxiv-2102.09752».operatorDifferential_apply`,
  `Papers.«arxiv-2102.09752».operatorDifferential_comp_eq_zero`,
  `Papers.«arxiv-2102.09752».operatorCocycle`, `Papers.«arxiv-2102.09752».operatorCoboundary`,
  `Papers.«arxiv-2102.09752».OperatorCohomology`, `Papers.«arxiv-2102.09752».operatorD0`,
  `Papers.«arxiv-2102.09752».operatorD1`, `Papers.«arxiv-2102.09752».OperatorHL1`,
  `Papers.«arxiv-2102.09752».operatorCohomologyOneEquiv`: all-degree cochain complex and cohomology
  of `K`, expanded seven-part coboundary formula, and curried degree-`0`/`1` APIs.
- `Papers.«arxiv-2102.09752».GeneratesLinearDeformation`,
  `Papers.«arxiv-2102.09752».generatesLinearDeformation_iff`,
  `Papers.«arxiv-2102.09752».LinearDeformationsEquivalent`,
  `Papers.«arxiv-2102.09752».mkOperatorHL1_eq_of_linearDeformationsEquivalent`,
  `Papers.«arxiv-2102.09752».IsTrivialLinearDeformation`,
  `Papers.«arxiv-2102.09752».IsNijenhuisElem`, `Papers.«arxiv-2102.09752».nijenhuisSet`,
  `Papers.«arxiv-2102.09752».exists_nijenhuisSet_of_isTrivialLinearDeformation`: linear
  deformations, morphism equivalences, cohomology invariance, and Nijenhuis elements.
- `Papers.«arxiv-2102.09752».AffineComplex2`,
  `Papers.«arxiv-2102.09752».printed_eq_4_7_counterexample_complex`: finite-dimensional complex
  counterexample demonstrating the bracket-placement typographical discrepancy in `(4.7)`.

## Source correspondence

- `main.tex`, Section 3 (lines 378–474): `inducedLact`,
  `inducedRact`, `inducedRhoRight`, `operatorBimodule`, `OperatorCochain`, `operatorDifferential`,
  `operatorDifferential_apply`, `OperatorCohomology`, `operatorD0`, `operatorD1`, `OperatorHL1`.
- `main.tex`, Subsection 4.1 (lines 509–599):
  `GeneratesLinearDeformation`, `generatesLinearDeformation_iff`, `leftMulMap`, `linearPhi`,
  `linearPsi`, `LinearDeformationsEquivalent`, `linearPhi_map_lie_forall_iff`,
  `linearPsi_lact_forall_iff`, `linearPsi_ract_forall_iff`, `linearPsi_cocycle_forall_iff`,
  `linearPhi_comp_op_forall_iff`, `mkOperatorHL1_eq_of_linearDeformationsEquivalent`,
  `IsTrivialLinearDeformation`, `IsNijenhuisElem`, `nijenhuisSet`,
  `exists_nijenhuisSet_of_isTrivialLinearDeformation`.

## Formalization notes

- In Subsection 4.1, first equation of `(4.7)` (`main.tex` line 561, `arXiv:2102.09752v1`),
  expanding the `t`-coefficient of `\psi_t(H(y, z)) = H(\phi_t(y), \phi_t(z))` gives
  `H([x, y], z) + H(y, [x, z])` on the right-hand side rather than the printed
  `H(x, [y, z]) + H(y, [x, z])`. Both `linearPsi_cocycle_forall_iff` and `IsNijenhuisElem` use the
  repaired identity, and `printed_eq_4_7_counterexample_complex` constructs a finite-dimensional
  complex witness (`\mathrm{finrank}_{\mathbb{C}} L = 2`, `\mathrm{finrank}_{\mathbb{C}} V = 1`)
  satisfying all standing assumptions where `(\phi_t, \psi_t)` is a morphism for all `t : ℂ` while
  the literal printed equation fails at `y = (0, 1)`, `z = (1, 0)`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w

/-! ### Section 3: Cohomology of `H`-twisted relative Rota–Baxter operators -/

section OperatorBimoduleAndCohomology

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Induced left action `\overline{ρ}^L : V →ₗ[R] L →ₗ[R] L` given by
`inducedLact B H K u x = ⁅K u, x⁆ - K (B.ract u x) - K (H (K u) x)`. -/
def inducedLact (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : V →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun u x ↦ ⁅K u, x⁆ - K (B.ract u x) - K (H (K u) x))
    (fun _ _ _ ↦ by simp only [map_add, LeftLeibnizRing.add_lie, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LeftLeibnizAlgebra.smul_lie, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [LeftLeibnizRing.lie_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [LeftLeibnizAlgebra.lie_smul, map_smul, smul_sub])

/-- Pointwise evaluation formula for `inducedLact`. -/
@[simp, grind =] theorem inducedLact_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (u : V) (x : L) :
    inducedLact B H K u x = ⁅K u, x⁆ - K (B.ract u x) - K (H (K u) x) := rfl

/-- Induced right action `L →ₗ[R] V →ₗ[R] L` given by
`inducedRact B H K x u = ⁅x, K u⁆ - K (B.lact x u) - K (H x (K u))`. -/
def inducedRact (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : L →ₗ[R] V →ₗ[R] L :=
  LinearMap.mk₂ R (fun x u ↦ ⁅x, K u⁆ - K (B.lact x u) - K (H x (K u)))
    (fun _ _ _ ↦ by simp only [LeftLeibnizRing.add_lie, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [LeftLeibnizAlgebra.smul_lie, LinearMap.smul_apply, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub])

/-- Pointwise evaluation formula for `inducedRact`. -/
@[simp, grind =] theorem inducedRact_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (u : V) :
    inducedRact B H K x u = ⁅x, K u⁆ - K (B.lact x u) - K (H x (K u)) := rfl

/-- Operator-form induced right representation map `(inducedRact B H K).flip`. -/
def inducedRhoRight (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : V →ₗ[R] Module.End R L := (inducedRact B H K).flip

/-- Applying `inducedRhoRight B H K u` to `x` evaluates `inducedRact B H K x u`. -/
@[simp, grind =] theorem inducedRhoRight_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) (u : V) (x : L) :
    inducedRhoRight B H K u x = inducedRact B H K x u := rfl

private def semidirectProj (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) : TwistedSemidirect B H hH →ₗ[R] L where
  toFun p := p.1 - K p.2
  map_add' p q := by
    change (p.1 + q.1) - K (p.2 + q.2) = (p.1 - K p.2) + (q.1 - K q.2); rw [map_add]; abel
  map_smul' r p := by change r • p.1 - K (r • p.2) = r • (p.1 - K p.2); rw [map_smul, smul_sub]

private theorem semidirectProj_mk_zero (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (x : L) :
    semidirectProj B H hH K (TwistedSemidirect.mk (hH := hH) x 0) = x := by
  change x - K 0 = x; rw [map_zero, sub_zero]

private theorem semidirectProj_lie_right (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (p : TwistedSemidirect B H hH) (v : V) :
    semidirectProj B H hH K ⁅p, TwistedSemidirect.mk (hH := hH) (K v) v⁆ =
      inducedRact B H K (semidirectProj B H hH K p) v := by
  change (⁅p, TwistedSemidirect.mk (hH := hH) (K v) v⁆).1 -
      K (⁅p, TwistedSemidirect.mk (hH := hH) (K v) v⁆).2 = inducedRact B H K (p.1 - K p.2) v
  rw [TwistedSemidirect.fst_lie, TwistedSemidirect.snd_lie, TwistedSemidirect.fst_mk,
    TwistedSemidirect.snd_mk, inducedRact_apply]
  have hKwv := hK p.2 v
  simp only [LeftLeibnizRing.sub_lie, LinearMap.sub_apply, map_sub, map_add] at hKwv ⊢
  rw [hKwv]; abel

private theorem semidirectProj_lie_left (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (u : V) (p : TwistedSemidirect B H hH) :
    semidirectProj B H hH K ⁅TwistedSemidirect.mk (hH := hH) (K u) u, p⁆ =
      inducedLact B H K u (semidirectProj B H hH K p) := by
  change (⁅TwistedSemidirect.mk (hH := hH) (K u) u, p⁆).1 -
      K (⁅TwistedSemidirect.mk (hH := hH) (K u) u, p⁆).2 = inducedLact B H K u (p.1 - K p.2)
  rw [TwistedSemidirect.fst_lie, TwistedSemidirect.snd_lie, TwistedSemidirect.fst_mk,
    TwistedSemidirect.snd_mk, inducedLact_apply]
  have hKuw := hK u p.2
  simp only [LeftLeibnizRing.lie_sub, map_sub, map_add] at hKuw ⊢
  rw [hKuw]; abel

private abbrev graphMk (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (u : InducedLeibniz B H K hH hK) :
    TwistedSemidirect B H hH :=
  TwistedSemidirect.mk (hH := hH) (K ((InducedLeibniz.ofInducedLinear B H K hH hK).symm u))
    ((InducedLeibniz.ofInducedLinear B H K hH hK).symm u)

private theorem graphMk_lie (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (u v : InducedLeibniz B H K hH hK) :
    (⁅graphMk B H hH K hK u, graphMk B H hH K hK v⁆ : TwistedSemidirect B H hH) =
      graphMk B H hH K hK ⁅u, v⁆ := Prod.ext (hK _ _) rfl

/-- Representation `(L, \overline{ρ}^L, \overline{ρ}^R)` of `InducedLeibniz B H K hH hK` on `L`. -/
def operatorBimodule (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    LeibnizBimodule R (InducedLeibniz B H K hH hK) L where
  lact := (inducedLact B H K).comp (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap
  ract := (inducedRact B H K).compl₂ (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap
  lact_lact u v x := by
    have h := congrArg (semidirectProj B H hH K) (leibniz_lie
      (graphMk B H hH K hK u) (graphMk B H hH K hK v) (TwistedSemidirect.mk (hH := hH) x 0))
    rw [map_add, graphMk_lie B H hH K hK u v, semidirectProj_lie_left B H hH K hK,
      semidirectProj_lie_left B H hH K hK, semidirectProj_lie_left B H hH K hK,
      semidirectProj_lie_left B H hH K hK, semidirectProj_lie_left B H hH K hK,
      semidirectProj_mk_zero] at h; exact h
  lact_ract u v x := by
    have h := congrArg (semidirectProj B H hH K) (leibniz_lie
      (graphMk B H hH K hK u) (TwistedSemidirect.mk (hH := hH) x 0) (graphMk B H hH K hK v))
    rw [map_add, graphMk_lie B H hH K hK u v, semidirectProj_lie_left B H hH K hK,
      semidirectProj_lie_right B H hH K hK, semidirectProj_lie_right B H hH K hK,
      semidirectProj_lie_left B H hH K hK, semidirectProj_lie_right B H hH K hK,
      semidirectProj_mk_zero] at h; exact h
  ract_lie u v x := by
    have h := congrArg (semidirectProj B H hH K) (leibniz_lie
      (TwistedSemidirect.mk (hH := hH) x 0) (graphMk B H hH K hK u) (graphMk B H hH K hK v))
    rw [map_add, graphMk_lie B H hH K hK u v, semidirectProj_lie_right B H hH K hK,
      semidirectProj_lie_right B H hH K hK, semidirectProj_lie_right B H hH K hK,
      semidirectProj_lie_left B H hH K hK, semidirectProj_lie_right B H hH K hK,
      semidirectProj_mk_zero] at h; exact h

/-- Left action of `operatorBimodule` evaluates `inducedLact`. -/
@[simp] theorem operatorBimodule_lact_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (u : InducedLeibniz B H K hH hK) (x : L) :
    (operatorBimodule B H hH K hK).lact u x =
      inducedLact B H K ((InducedLeibniz.ofInduced B H K hH hK).symm u) x := rfl

/-- Right action of `operatorBimodule` evaluates `inducedRact`. -/
@[simp] theorem operatorBimodule_ract_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (x : L) (u : InducedLeibniz B H K hH hK) :
    (operatorBimodule B H hH K hK).ract x u =
      inducedRact B H K x ((InducedLeibniz.ofInduced B H K hH hK).symm u) := rfl

/-- Left-left commutator identity for `inducedLact` on the `K`-induced bracket. -/
theorem inducedLact_bracket (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (u v : V) :
    inducedLact B H K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) =
      (inducedLact B H K u).comp (inducedLact B H K v) -
        (inducedLact B H K v).comp (inducedLact B H K u) := by
  have h := rhoLeft_lie (operatorBimodule B H hH K hK)
    (InducedLeibniz.ofInduced B H K hH hK u) (InducedLeibniz.ofInduced B H K hH hK v)
  ext x; have hx := LinearMap.congr_fun h x
  simpa only [rhoLeft_apply, operatorBimodule_lact_apply, InducedLeibniz.symm_lie,
    Equiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply] using hx

/-- Left-right commutator identity for `inducedLact` and `inducedRhoRight`. -/
theorem inducedRhoRight_bracket_sub (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (u v : V) :
    inducedRhoRight B H K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) =
      (inducedLact B H K u).comp (inducedRhoRight B H K v) -
        (inducedRhoRight B H K v).comp (inducedLact B H K u) := by
  have h := rhoRight_lie_sub (operatorBimodule B H hH K hK)
    (InducedLeibniz.ofInduced B H K hH hK u) (InducedLeibniz.ofInduced B H K hH hK v)
  ext x; have hx := LinearMap.congr_fun h x
  simpa only [rhoRight_apply, rhoLeft_apply, operatorBimodule_lact_apply,
    operatorBimodule_ract_apply, InducedLeibniz.symm_lie, Equiv.symm_apply_apply,
    inducedRhoRight_apply, LinearMap.sub_apply, LinearMap.comp_apply] using hx

/-- Right-bracket composition identity for `inducedRhoRight` and `inducedLact`. -/
theorem inducedRhoRight_bracket_add (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (u v : V) :
    inducedRhoRight B H K (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) =
      (inducedRhoRight B H K v).comp (inducedRhoRight B H K u) +
        (inducedLact B H K u).comp (inducedRhoRight B H K v) := by
  have h := rhoRight_lie_add (operatorBimodule B H hH K hK)
    (InducedLeibniz.ofInduced B H K hH hK u) (InducedLeibniz.ofInduced B H K hH hK v)
  ext x; have hx := LinearMap.congr_fun h x
  simp only [rhoRight_apply, rhoLeft_apply, operatorBimodule_lact_apply,
    operatorBimodule_ract_apply, InducedLeibniz.symm_lie, Equiv.symm_apply_apply,
    inducedRhoRight_apply, LinearMap.add_apply, LinearMap.comp_apply] at hx ⊢
  rw [hx, add_comm]

end OperatorBimoduleAndCohomology

section OperatorCochainComplex

/-- Space `C^n(V, L)` of degree-`n` cochains `(Fin n → V) →ₘₗ[R] L` of `K : V →ₗ[R] L`. -/
abbrev OperatorCochain (R : Type u) (V : Type w) (L : Type v) [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup L] [Module R L] (n : ℕ) : Type (max w v) :=
  MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) L

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Canonical `R`-linear equivalence `OperatorCochain R V L 0 ≃ₗ[R] L`. -/
def operatorCochainZeroEquiv : OperatorCochain R V L 0 ≃ₗ[R] L where
  toFun f := f ![]
  invFun x := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ V) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext u; exact congrArg f (Subsingleton.elim ![] u)
  right_inv _ := rfl

/-- Evaluating `operatorCochainZeroEquiv f` gives `f ![]`. -/
@[simp] theorem operatorCochainZeroEquiv_apply (f : OperatorCochain R V L 0) :
    operatorCochainZeroEquiv f = f ![] := rfl

/-- Canonical `R`-linear equivalence `OperatorCochain R V L 1 ≃ₗ[R] (V →ₗ[R] L)`. -/
def operatorCochainOneEquiv : OperatorCochain R V L 1 ≃ₗ[R] (V →ₗ[R] L) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 1 ↦ V) L).trans
    (.congrRight operatorCochainZeroEquiv)

/-- Evaluating `operatorCochainOneEquiv f u` gives `f ![u]`. -/
@[simp] theorem operatorCochainOneEquiv_apply (f : OperatorCochain R V L 1) (u : V) :
    operatorCochainOneEquiv f u = f ![u] := rfl

/-- Evaluating `operatorCochainOneEquiv.symm g u` gives `g (u 0)`. -/
@[simp] theorem operatorCochainOneEquiv_symm_apply (g : V →ₗ[R] L) (u : Fin 1 → V) :
    operatorCochainOneEquiv.symm g u = g (u 0) := rfl

/-- Canonical `R`-linear equivalence `OperatorCochain R V L 2 ≃ₗ[R] (V →ₗ[R] V →ₗ[R] L)`. -/
def operatorCochainTwoEquiv : OperatorCochain R V L 2 ≃ₗ[R] (V →ₗ[R] V →ₗ[R] L) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ V) L).trans
    (.congrRight operatorCochainOneEquiv)

/-- Evaluating `operatorCochainTwoEquiv f u v` gives `f ![u, v]`. -/
@[simp] theorem operatorCochainTwoEquiv_apply (f : OperatorCochain R V L 2) (u v : V) :
    operatorCochainTwoEquiv f u v = f ![u, v] := rfl

/-- `R`-linear equivalence `OperatorCochain R V L n ≃ₗ[R] LPCochain R (InducedLeibniz ...) L n`. -/
def operatorCochainEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) :
    OperatorCochain R V L n ≃ₗ[R] LPCochain R (InducedLeibniz B H K hH hK) L n where
  toFun f := f.compLinearMap
    (fun _ ↦ (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap)
  invFun F := F.compLinearMap (fun _ ↦ (InducedLeibniz.ofInducedLinear B H K hH hK).toLinearMap)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by
    ext u; exact congrArg f (funext fun i ↦
      (InducedLeibniz.ofInducedLinear B H K hH hK).symm_apply_apply (u i))
  right_inv F := by
    ext x; exact congrArg F (funext fun i ↦
      (InducedLeibniz.ofInducedLinear B H K hH hK).apply_symm_apply (x i))

/-- Evaluating `operatorCochainEquiv` applies `f` after `(InducedLeibniz.ofInduced ...).symm`. -/
@[simp] theorem operatorCochainEquiv_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ)
    (f : OperatorCochain R V L n) (x : Fin n → InducedLeibniz B H K hH hK) :
    operatorCochainEquiv B H hH K hK n f x =
      f (fun i ↦ (InducedLeibniz.ofInduced B H K hH hK).symm (x i)) := rfl

/-- Evaluating `(operatorCochainEquiv ...).symm` applies `F` after `InducedLeibniz.ofInduced`. -/
@[simp] theorem operatorCochainEquiv_symm_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (F : LPCochain R (InducedLeibniz B H K hH hK) L n) (u : Fin n → V) :
    (operatorCochainEquiv B H hH K hK n).symm F u =
      F (fun i ↦ InducedLeibniz.ofInduced B H K hH hK (u i)) := rfl

/-- All-degree coboundary operator `∂_K^n : OperatorCochain R V L n →ₗ[R]
OperatorCochain R V L (n + 1)` of an `H`-twisted relative Rota–Baxter operator `K`. -/
def operatorDifferential (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) :
    OperatorCochain R V L n →ₗ[R] OperatorCochain R V L (n + 1) :=
  ((operatorCochainEquiv B H hH K hK (n + 1)).symm.toLinearMap.comp
    (lpDifferential (operatorBimodule B H hH K hK) n)).comp
    (operatorCochainEquiv B H hH K hK n).toLinearMap

/-- Compatibility of `operatorDifferential` with `lpDifferential` under `operatorCochainEquiv`. -/
@[simp] theorem operatorCochainEquiv_operatorDifferential (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (f : OperatorCochain R V L n) :
    operatorCochainEquiv B H hH K hK (n + 1) (operatorDifferential B H hH K hK n f) =
      lpDifferential (operatorBimodule B H hH K hK) n
        (operatorCochainEquiv B H hH K hK n f) :=
  (operatorCochainEquiv B H hH K hK (n + 1)).apply_symm_apply _

/-- Compact evaluation formula for `operatorDifferential` via `inducedLact` and `inducedRact`. -/
theorem operatorDifferential_apply_induced (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ)
    (f : OperatorCochain R V L n) (u : Fin (n + 1) → V) :
    operatorDifferential B H hH K hK n f u =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
          inducedLact B H K (u i.castSucc) (f (i.castSucc.removeNth u))) +
        (-1 : ℤ) ^ (n + 1) • inducedRact B H K (f (Fin.init u)) (u (Fin.last n)) +
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}, (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) •
          f (p.1.1.removeNth (Function.update u p.1.2
            (B.lact (K (u p.1.1)) (u p.1.2) + B.ract (u p.1.1) (K (u p.1.2)) +
              H (K (u p.1.1)) (K (u p.1.2))))) := by
  change lpDifferential (operatorBimodule B H hH K hK) n (operatorCochainEquiv B H hH K hK n f)
    (fun j ↦ InducedLeibniz.ofInduced B H K hH hK (u j)) = _
  rw [lpDifferential_apply]; rfl

/-- Expanded seven-part evaluation formula for `operatorDifferential` on `C^n(V, L)`. -/
theorem operatorDifferential_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ)
    (f : OperatorCochain R V L n) (u : Fin (n + 1) → V) :
    operatorDifferential B H hH K hK n f u =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • ⁅K (u i.castSucc), f (i.castSucc.removeNth u)⁆) -
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • K (B.ract (u i.castSucc) (f (i.castSucc.removeNth u)))) -
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • K (H (K (u i.castSucc)) (f (i.castSucc.removeNth u)))) +
        (-1 : ℤ) ^ (n + 1) • ⁅f (Fin.init u), K (u (Fin.last n))⁆ +
        (-1 : ℤ) ^ n • K (B.lact (f (Fin.init u)) (u (Fin.last n))) +
        (-1 : ℤ) ^ n • K (H (f (Fin.init u)) (K (u (Fin.last n)))) +
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}, (-1 : ℤ) ^ ((p.1.1 : ℕ) + 1) •
          f (p.1.1.removeNth (Function.update u p.1.2
            (B.lact (K (u p.1.1)) (u p.1.2) + B.ract (u p.1.1) (K (u p.1.2)) +
              H (K (u p.1.1)) (K (u p.1.2))))) := by
  rw [operatorDifferential_apply_induced]
  simp only [inducedLact_apply, inducedRact_apply, zsmul_sub, Finset.sum_sub_distrib, pow_succ,
    mul_neg_one, neg_smul]; abel

/-- Fundamental cochain complex identity `∂_K^{n+1} ∘ ∂_K^n = 0` in every degree `n : ℕ`. -/
@[simp] theorem operatorDifferential_comp_eq_zero (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) :
    (operatorDifferential B H hH K hK (n + 1)).comp (operatorDifferential B H hH K hK n) = 0 := by
  ext f : 1; apply (operatorCochainEquiv B H hH K hK (n + 2)).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    operatorCochainEquiv_operatorDifferential, lpDifferential_lpDifferential_apply]

/-- Pointwise cochain complex identity `∂_K^{n+1}(∂_K^n f) = 0`. -/
@[simp] theorem operatorDifferential_operatorDifferential_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (f : OperatorCochain R V L n) :
    operatorDifferential B H hH K hK (n + 1) (operatorDifferential B H hH K hK n f) = 0 :=
  DFunLike.congr_fun (operatorDifferential_comp_eq_zero B H hH K hK n) f

/-- Submodule `Z^n_K(V, L) = ker ∂_K^n` of degree-`n` cocycles of `K`. -/
def operatorCocycle (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) :
    Submodule R (OperatorCochain R V L n) := LinearMap.ker (operatorDifferential B H hH K hK n)

/-- Membership in `operatorCocycle B H hH K hK n` is equivalent to `∂_K^n f = 0`. -/
@[simp, grind =] theorem mem_operatorCocycle_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (f : OperatorCochain R V L n) :
    f ∈ operatorCocycle B H hH K hK n ↔ operatorDifferential B H hH K hK n f = 0 := Iff.rfl

/-- Submodule `B^n_K(V, L)` of degree-`n` coboundaries of `K`. -/
def operatorCoboundary (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    (n : ℕ) → Submodule R (OperatorCochain R V L n)
  | 0 => ⊥
  | m + 1 => LinearMap.range (operatorDifferential B H hH K hK m)

/-- In degree `0`, `operatorCoboundary` is `⊥`. -/
@[simp] theorem operatorCoboundary_zero (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    operatorCoboundary B H hH K hK 0 = ⊥ := rfl

/-- In degree `m + 1`, `operatorCoboundary` is `LinearMap.range (operatorDifferential ... m)`. -/
@[simp] theorem operatorCoboundary_succ (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (m : ℕ) :
    operatorCoboundary B H hH K hK (m + 1) =
      LinearMap.range (operatorDifferential B H hH K hK m) := rfl

/-- Every degree-`n` coboundary of `K` is a degree-`n` cocycle (`B^n_K(V, L) ≤ Z^n_K(V, L)`). -/
theorem operatorCoboundary_le_operatorCocycle (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    ∀ n : ℕ, operatorCoboundary B H hH K hK n ≤ operatorCocycle B H hH K hK n
  | 0 => bot_le
  | m + 1 => by
    rintro _ ⟨g, rfl⟩; exact operatorDifferential_operatorDifferential_apply B H hH K hK m g

/-- Degree-`n` cohomology `R`-module `H^n_K(V, L) = Z^n_K(V, L) / B^n_K(V, L)` of `K`. -/
def OperatorCohomology (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) : Type (max w v) :=
  operatorCocycle B H hH K hK n ⧸
    (operatorCoboundary B H hH K hK n).comap (operatorCocycle B H hH K hK n).subtype

/-- Additive commutative group structure on `OperatorCohomology B H hH K hK n`. -/
instance instAddCommGroupOperatorCohomology (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) : AddCommGroup (OperatorCohomology B H hH K hK n) := Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `OperatorCohomology B H hH K hK n`. -/
instance instModuleOperatorCohomology (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) : Module R (OperatorCohomology B H hH K hK n) := Submodule.Quotient.module _

/-- Cohomology class `[f] ∈ H^n_K(V, L)` of an operator `n`-cocycle `f`. -/
def mkOperatorCohomology (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) (f : OperatorCochain R V L n)
    (hf : operatorDifferential B H hH K hK n f = 0) : OperatorCohomology B H hH K hK n :=
  Submodule.Quotient.mk ⟨f, hf⟩

/-- An operator `n`-cocycle `f` represents `0` iff `f ∈ operatorCoboundary B H hH K hK n`. -/
@[simp] theorem mkOperatorCohomology_eq_zero_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (f : OperatorCochain R V L n) (hf : operatorDifferential B H hH K hK n f = 0) :
    mkOperatorCohomology B H hH K hK n f hf = 0 ↔ f ∈ operatorCoboundary B H hH K hK n :=
  Submodule.Quotient.mk_eq_zero _

/-- Two operator `n`-cocycles define the same cohomology class iff `f - g ∈ operatorCoboundary`. -/
theorem mkOperatorCohomology_eq_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ)
    (f g : OperatorCochain R V L n) (hf : operatorDifferential B H hH K hK n f = 0)
    (hg : operatorDifferential B H hH K hK n g = 0) :
    mkOperatorCohomology B H hH K hK n f hf = mkOperatorCohomology B H hH K hK n g hg ↔
      f - g ∈ operatorCoboundary B H hH K hK n := Submodule.Quotient.eq _

/-- `R`-linear isomorphism `OperatorCohomology ... n ≃ₗ[R] LPCohomology (operatorBimodule ...) n`.
-/
def operatorCohomologyEquivLP (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (n : ℕ) :
    OperatorCohomology B H hH K hK n ≃ₗ[R] LPCohomology (operatorBimodule B H hH K hK) n := by
  let eCocycle : operatorCocycle B H hH K hK n ≃ₗ[R]
      lpCocycle (operatorBimodule B H hH K hK) n :=
    { toFun := fun f ↦ ⟨operatorCochainEquiv B H hH K hK n f.1, by
        rw [mem_lpCocycle_iff, ← operatorCochainEquiv_operatorDifferential, f.2, map_zero]⟩
      invFun := fun F ↦ ⟨(operatorCochainEquiv B H hH K hK n).symm F.1, by
        apply (operatorCochainEquiv B H hH K hK (n + 1)).injective
        rw [map_zero, operatorCochainEquiv_operatorDifferential, LinearEquiv.apply_symm_apply]
        exact F.2⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul _ r f.1)
      left_inv := fun f ↦ Subtype.ext ((operatorCochainEquiv B H hH K hK n).symm_apply_apply f.1)
      right_inv := fun F ↦ Subtype.ext ((operatorCochainEquiv B H hH K hK n).apply_symm_apply F.1) }
  refine Submodule.Quotient.equiv _ _ eCocycle ?_; ext ⟨F, hF⟩
  cases n with
  | zero =>
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      operatorCoboundary_zero, lpCoboundary_zero, Submodule.mem_bot]
    exact ⟨by rintro ⟨⟨f, _⟩, rfl, hEq⟩; exact (congrArg Subtype.val hEq).symm.trans (map_zero _),
      fun hF0 ↦ ⟨0, rfl, Subtype.ext ((map_zero (operatorCochainEquiv B H hH K hK 0)).trans
        hF0.symm)⟩⟩
  | succ m =>
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      operatorCoboundary_succ, lpCoboundary_succ, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f, _⟩, ⟨g, rfl⟩, hEq⟩
      exact ⟨operatorCochainEquiv B H hH K hK m g, by
        rw [← operatorCochainEquiv_operatorDifferential]; exact congrArg Subtype.val hEq⟩
    · rintro ⟨G, hG⟩
      refine ⟨eCocycle.symm ⟨F, hF⟩, ⟨(operatorCochainEquiv B H hH K hK m).symm G, ?_⟩,
        eCocycle.apply_symm_apply ⟨F, hF⟩⟩
      apply (operatorCochainEquiv B H hH K hK (m + 1)).injective
      rw [operatorCochainEquiv_operatorDifferential, LinearEquiv.apply_symm_apply, hG]
      exact ((operatorCochainEquiv B H hH K hK (m + 1)).apply_symm_apply F).symm

/-- `operatorCohomologyEquivLP` sends `mkOperatorCohomology` to `mkLPCohomology`. -/
@[simp] theorem operatorCohomologyEquivLP_mk (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (n : ℕ) (f : OperatorCochain R V L n) (hf : operatorDifferential B H hH K hK n f = 0) :
    operatorCohomologyEquivLP B H hH K hK n (mkOperatorCohomology B H hH K hK n f hf) =
      mkLPCohomology (operatorBimodule B H hH K hK) n
        (operatorCochainEquiv B H hH K hK n f) (by
          rw [← operatorCochainEquiv_operatorDifferential, hf, map_zero]) := rfl

end OperatorCochainComplex

section CurriedLowDegreeOperatorCohomology

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Curried degree-`0` operator differential `operatorD0 B H K = -inducedRact B H K`. -/
def operatorD0 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : L →ₗ[R] V →ₗ[R] L := -inducedRact B H K

/-- Definitional equality unfolding `operatorD0`. -/
theorem operatorD0_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) :
    operatorD0 B H K = -inducedRact B H K := rfl

/-- Pointwise evaluation formula `operatorD0 B H K x u = -inducedRact B H K x u`. -/
@[simp, grind =] theorem operatorD0_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (u : V) : operatorD0 B H K x u = -inducedRact B H K x u := rfl

/-- Expanded formula `operatorD0 B H K x u = -⁅x, K u⁆ + K (B.lact x u) + K (H x (K u))`. -/
theorem operatorD0_apply_expanded (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (u : V) :
    operatorD0 B H K x u = -⁅x, K u⁆ + K (B.lact x u) + K (H x (K u)) := by
  simp only [operatorD0_apply, inducedRact_apply]; abel

/-- Curried degree-`1` operator differential `(V →ₗ[R] L) →ₗ[R] (V →ₗ[R] V →ₗ[R] L)`. -/
def operatorD1 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : (V →ₗ[R] L) →ₗ[R] V →ₗ[R] V →ₗ[R] L where
  toFun f := LinearMap.mk₂ R
    (fun u v ↦ inducedLact B H K u (f v) + inducedRact B H K (f u) v -
      f (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_add, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_add, map_smul, smul_add, smul_sub])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add,
      smul_sub]

/-- Pointwise evaluation formula for `operatorD1`. -/
@[simp, grind =] theorem operatorD1_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K f : V →ₗ[R] L) (u v : V) :
    operatorD1 B H K f u v = inducedLact B H K u (f v) + inducedRact B H K (f u) v -
      f (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) := rfl

/-- Explicit bracket-identity characterization of `operatorD1 B H K f = 0`. -/
theorem operatorD1_eq_zero_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K f : V →ₗ[R] L) :
    operatorD1 B H K f = 0 ↔ ∀ u v : V, ⁅K u, f v⁆ + ⁅f u, K v⁆ =
      f (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) +
        K (B.lact (f u) v + B.ract u (f v) + H (f u) (K v) + H (K u) (f v)) := by
  refine ⟨fun hf u v ↦ ?_, fun h ↦ ?_⟩
  · have huv : operatorD1 B H K f u v = 0 := by rw [hf]; rfl
    simp only [operatorD1_apply, inducedLact_apply, inducedRact_apply, map_add] at huv ⊢
    exact eq_of_sub_eq_zero (by rw [← huv]; abel)
  · ext u v; have huv := sub_eq_zero.mpr (h u v)
    simp only [operatorD1_apply, LinearMap.zero_apply, inducedLact_apply, inducedRact_apply,
      map_add] at huv ⊢
    rw [← huv]; abel

/-- Compatibility between `(operatorBimodule B H hH K hK).d0` and `operatorD0 B H K`. -/
theorem operatorBimodule_d0_eq (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (x : L) :
    (operatorBimodule B H hH K hK).d0 x =
      (operatorD0 B H K x).comp (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap := by
  ext; rfl

/-- Compatibility between `(operatorBimodule B H hH K hK).d1` and `operatorD1 B H K`. -/
theorem operatorBimodule_d1_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (f : V →ₗ[R] L)
    (u v : InducedLeibniz B H K hH hK) :
    (operatorBimodule B H hH K hK).d1
      (f.comp (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap) u v =
      operatorD1 B H K f ((InducedLeibniz.ofInduced B H K hH hK).symm u)
        ((InducedLeibniz.ofInduced B H K hH hK).symm v) := rfl

/-- Degree-`0` compatibility: `operatorDifferential ... 0` corresponds to `operatorD0 B H K`. -/
theorem operatorCochainOneEquiv_operatorDifferential_zero (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (f : OperatorCochain R V L 0) :
    operatorCochainOneEquiv (operatorDifferential B H hH K hK 0 f) =
      operatorD0 B H K (operatorCochainZeroEquiv f) := by
  ext u
  exact LinearMap.congr_fun (lpCochainOneEquiv_lpDifferential_zero
    (operatorBimodule B H hH K hK) (operatorCochainEquiv B H hH K hK 0 f))
    (InducedLeibniz.ofInduced B H K hH hK u)

/-- Degree-`1` compatibility: `operatorDifferential ... 1` corresponds to `operatorD1 B H K`. -/
theorem operatorCochainTwoEquiv_operatorDifferential_one (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (f : OperatorCochain R V L 1) :
    operatorCochainTwoEquiv (operatorDifferential B H hH K hK 1 f) =
      operatorD1 B H K (operatorCochainOneEquiv f) := by
  ext u v
  exact LinearMap.congr_fun (LinearMap.congr_fun (lpCochainTwoEquiv_lpDifferential_one
    (operatorBimodule B H hH K hK) (operatorCochainEquiv B H hH K hK 1 f))
    (InducedLeibniz.ofInduced B H K hH hK u)) (InducedLeibniz.ofInduced B H K hH hK v)

/-- Curried cochain complex identity `(operatorD1 B H K).comp (operatorD0 B H K) = 0`. -/
theorem operatorD1_comp_operatorD0 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    (operatorD1 B H K).comp (operatorD0 B H K) = 0 := by
  ext x u v
  exact LinearMap.congr_fun (LinearMap.congr_fun ((operatorBimodule B H hH K hK).d1_d0_apply x)
    (InducedLeibniz.ofInduced B H K hH hK u)) (InducedLeibniz.ofInduced B H K hH hK v)

/-- Pointwise curried identity `operatorD1 B H K (operatorD0 B H K x) = 0`. -/
theorem operatorD1_operatorD0_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (x : L) :
    operatorD1 B H K (operatorD0 B H K x) = 0 :=
  DFunLike.congr_fun (operatorD1_comp_operatorD0 B H hH K hK) x

/-- Curried first cohomology `R`-module `H^1_K(V, L) := (operatorBimodule B H hH K hK).HL1`. -/
def OperatorHL1 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) : Type (max w v) :=
  (operatorBimodule B H hH K hK).HL1

/-- Additive commutative group structure on `OperatorHL1 B H hH K hK`. -/
instance instAddCommGroupOperatorHL1 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    AddCommGroup (OperatorHL1 B H hH K hK) :=
  inferInstanceAs (AddCommGroup (operatorBimodule B H hH K hK).HL1)

/-- `R`-module structure on `OperatorHL1 B H hH K hK`. -/
instance instModuleOperatorHL1 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    Module R (OperatorHL1 B H hH K hK) :=
  inferInstanceAs (Module R (operatorBimodule B H hH K hK).HL1)

/-- Cohomology class `[f] ∈ OperatorHL1 B H hH K hK` of `f : V →ₗ[R] L` with `operatorD1 ... f = 0`.
-/
def mkOperatorHL1 (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (f : V →ₗ[R] L)
    (hf : operatorD1 B H K f = 0) : OperatorHL1 B H hH K hK :=
  (operatorBimodule B H hH K hK).mkHL1
    (f.comp (InducedLeibniz.ofInducedLinear B H K hH hK).symm.toLinearMap)
    (by ext u v; rw [operatorBimodule_d1_apply, hf]; rfl)

/-- A `1`-cocycle `f` represents `0` in `OperatorHL1` iff `f = operatorD0 B H K x` for some `x`. -/
@[simp] theorem mkOperatorHL1_eq_zero_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (f : V →ₗ[R] L)
    (hf : operatorD1 B H K f = 0) :
    mkOperatorHL1 B H hH K hK f hf = 0 ↔ ∃ x : L, f = operatorD0 B H K x := by
  change (operatorBimodule B H hH K hK).mkHL1 _ _ = 0 ↔ _
  rw [LeibnizBimodule.mkHL1_eq_zero_iff, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.ext fun u ↦
      (LinearMap.congr_fun hx (InducedLeibniz.ofInduced B H K hH hK u)).symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by ext; rw [hx]; rfl⟩⟩

/-- Two `1`-cocycles represent the same class in `OperatorHL1` iff `f - g = operatorD0 B H K x`. -/
theorem mkOperatorHL1_eq_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) (f g : V →ₗ[R] L)
    (hf : operatorD1 B H K f = 0) (hg : operatorD1 B H K g = 0) :
    mkOperatorHL1 B H hH K hK f hf = mkOperatorHL1 B H hH K hK g hg ↔
      ∃ x : L, f - g = operatorD0 B H K x := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ ↔ _
  rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.ext fun u ↦
      (LinearMap.congr_fun hx (InducedLeibniz.ofInduced B H K hH hK u)).symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.ext fun u ↦
      (LinearMap.congr_fun hx ((InducedLeibniz.ofInduced B H K hH hK).symm u)).symm⟩⟩

/-- Canonical `R`-linear equivalence `OperatorCohomology B H hH K hK 1 ≃ₗ[R] OperatorHL1 ...`. -/
def operatorCohomologyOneEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K) :
    OperatorCohomology B H hH K hK 1 ≃ₗ[R] OperatorHL1 B H hH K hK :=
  (operatorCohomologyEquivLP B H hH K hK 1).trans
    (lpCohomologyOneEquiv (operatorBimodule B H hH K hK))

/-- `operatorCohomologyOneEquiv` maps `mkOperatorCohomology ... 1` to `mkOperatorHL1`. -/
@[simp] theorem operatorCohomologyOneEquiv_mk (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (f : OperatorCochain R V L 1) (hf : operatorDifferential B H hH K hK 1 f = 0) :
    operatorCohomologyOneEquiv B H hH K hK (mkOperatorCohomology B H hH K hK 1 f hf) =
      mkOperatorHL1 B H hH K hK (operatorCochainOneEquiv f) (by
        rw [← operatorCochainTwoEquiv_operatorDifferential_one B H hH K hK, hf, map_zero]) := rfl

end CurriedLowDegreeOperatorCohomology

/-! ### Subsection 4.1: Linear deformations, equivalences, and Nijenhuis elements -/

section PolynomialCoeffHelpers

private theorem eq_zero_of_linear_quad_eq_zero {𝕜 : Type*} {M : Type*}
    [Field 𝕜] [CharZero 𝕜] [AddCommGroup M] [Module 𝕜 M] {c₁ c₂ : M}
    (h : ∀ t : 𝕜, t • c₁ + (t * t) • c₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ + c₂ = 0 := by simpa using h 1
  have hm1 : -c₁ + c₂ = 0 := by simpa using h (-1)
  have h2c₂ : (2 : 𝕜) • c₂ = 0 := by
    have hsum : (c₁ + c₂) + (-c₁ + c₂) = 0 := by rw [h1, hm1, add_zero]
    have htwo : ((1 : 𝕜) + 1) • c₂ = (c₁ + c₂) + (-c₁ + c₂) := by rw [add_smul, one_smul]; abel
    rwa [one_add_one_eq_two, hsum] at htwo
  have hc₂ : c₂ = 0 := (smul_eq_zero.mp h2c₂).resolve_left two_ne_zero
  rw [hc₂, add_zero] at h1; exact ⟨h1, hc₂⟩

private theorem eq_zero_of_cubic_eq_zero {𝕜 : Type*} {M : Type*}
    [Field 𝕜] [CharZero 𝕜] [AddCommGroup M] [Module 𝕜 M] {c₁ c₂ c₃ : M}
    (h : ∀ t : 𝕜, t • c₁ + (t * t) • c₂ + (t * t * t) • c₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h1 : c₁ + c₂ + c₃ = 0 := by simpa using h 1
  have hm1 : -c₁ + c₂ - c₃ = 0 := by simpa [sub_eq_add_neg, add_assoc] using h (-1)
  have h2c₂ : (2 : 𝕜) • c₂ = 0 := by
    have hsum : (c₁ + c₂ + c₃) + (-c₁ + c₂ - c₃) = 0 := by rw [h1, hm1, add_zero]
    have htwo : ((1 : 𝕜) + 1) • c₂ = (c₁ + c₂ + c₃) + (-c₁ + c₂ - c₃) := by
      rw [add_smul, one_smul]; abel
    rwa [one_add_one_eq_two, hsum] at htwo
  have hc₂ : c₂ = 0 := (smul_eq_zero.mp h2c₂).resolve_left two_ne_zero
  have hc₁ : c₁ = -c₃ := eq_neg_of_add_eq_zero_left (by simpa [hc₂] using h1)
  have h2 := h 2
  rw [hc₂, smul_zero, add_zero, hc₁, smul_neg, ← neg_smul, ← add_smul] at h2
  have h6 : (-2 + 2 * 2 * 2 : 𝕜) = ((6 : ℕ) : 𝕜) := by norm_num
  rw [h6] at h2
  have hc₃ : c₃ = 0 := (smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (by decide))
  rw [hc₃, neg_zero] at hc₁; exact ⟨hc₁, hc₂, hc₃⟩

private theorem eq_zero_of_quartic_eq_zero {𝕜 : Type*} {M : Type*}
    [Field 𝕜] [CharZero 𝕜] [AddCommGroup M] [Module 𝕜 M] {b₁ b₂ b₃ b₄ : M}
    (h : ∀ t : 𝕜, t • b₁ + (t * t) • b₂ + (t * t * t) • b₃ + (t * t * t * t) • b₄ = 0) :
    b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 ∧ b₄ = 0 := by
  have heven : ∀ t : 𝕜, (t * t) • b₂ + (t * t * t * t) • b₄ = 0 := fun t ↦ by
    have hsum : (t • b₁ + (t * t) • b₂ + (t * t * t) • b₃ + (t * t * t * t) • b₄) +
        ((-t) • b₁ + ((-t) * (-t)) • b₂ + ((-t) * (-t) * (-t)) • b₃ +
          ((-t) * (-t) * (-t) * (-t)) • b₄) = 0 := by rw [h t, h (-t), add_zero]
    have ht4 : (-t) * (-t) * (-t) * (-t) = t * t * t * t := by ring
    have ht3 : (-t) * (-t) * (-t) = -(t * t * t) := by ring
    have ht2 : (-t) * (-t) = t * t := by ring
    rw [ht4, ht3, ht2, neg_smul, neg_smul] at hsum
    have htwo : ((1 : 𝕜) + 1) • ((t * t) • b₂ + (t * t * t * t) • b₄) = 0 := by
      rw [add_smul, one_smul, ← hsum]; abel
    rw [one_add_one_eq_two] at htwo
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hb₂ : b₂ = -b₄ := eq_neg_of_add_eq_zero_left (by simpa using heven 1)
  have he2 := heven 2
  rw [hb₂, smul_neg, ← neg_smul, ← add_smul] at he2
  have h12 : (-(2 * 2) + 2 * 2 * 2 * 2 : 𝕜) = ((12 : ℕ) : 𝕜) := by norm_num
  rw [h12] at he2
  have hb₄ : b₄ = 0 := (smul_eq_zero.mp he2).resolve_left (Nat.cast_ne_zero.mpr (by decide))
  rw [hb₄, neg_zero] at hb₂
  have hcub : ∀ t : 𝕜, t • b₁ + (t * t) • (0 : M) + (t * t * t) • b₃ = 0 := fun t ↦ by
    have ht := h t; rw [hb₂, hb₄] at ht; simpa using ht
  rcases eq_zero_of_cubic_eq_zero hcub with ⟨hb₁, _, hb₃⟩
  exact ⟨hb₁, hb₂, hb₃, hb₄⟩

end PolynomialCoeffHelpers

section LinearDeformations

section CommRingLinearDeformations

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- `K₁ : V →ₗ[R] L` generates a linear deformation of `K` if `K + t • K₁` is `H`-twisted for all
`t : R`. -/
def GeneratesLinearDeformation (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ : V →ₗ[R] L) : Prop := ∀ t : R, IsTwistedRotaBaxterOp B H (K + t • K₁)

/-- Definitional equality unfolding `GeneratesLinearDeformation`. -/
theorem generatesLinearDeformation_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ : V →ₗ[R] L) :
    GeneratesLinearDeformation B H K K₁ = ∀ t : R, IsTwistedRotaBaxterOp B H (K + t • K₁) := rfl

/-- Quantified characterization of `GeneratesLinearDeformation B H K K₁`. -/
@[simp, grind =] theorem generatesLinearDeformation_forall_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K K₁ : V →ₗ[R] L) :
    GeneratesLinearDeformation B H K K₁ ↔ ∀ t : R, IsTwistedRotaBaxterOp B H (K + t • K₁) :=
  Iff.rfl

/-- Evaluating a linear deformation at `t = 0` recovers `IsTwistedRotaBaxterOp B H K`. -/
theorem GeneratesLinearDeformation.isTwistedRotaBaxterOp {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K K₁ : V →ₗ[R] L} (h : GeneratesLinearDeformation B H K K₁) :
    IsTwistedRotaBaxterOp B H K := by simpa using h 0

/-- `0` generates the undeformed linear deformation of any `H`-twisted operator `K`. -/
theorem generatesLinearDeformation_zero {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K) :
    GeneratesLinearDeformation B H K 0 := fun t ↦ by simpa using hK

private theorem linearDeformation_mismatch_expand (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K K₁ : V →ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K)
    (t : R) (u v : V) :
    ⁅(K + t • K₁) u, (K + t • K₁) v⁆ -
      (K + t • K₁) (B.lact ((K + t • K₁) u) v + B.ract u ((K + t • K₁) v) +
        H ((K + t • K₁) u) ((K + t • K₁) v)) =
      t • ((⁅K u, K₁ v⁆ + ⁅K₁ u, K v⁆) -
        (K₁ (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) +
          K (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K₁ u) (K v) + H (K u) (K₁ v)))) +
      (t * t) • (⁅K₁ u, K₁ v⁆ -
        (K₁ (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K u) (K₁ v) + H (K₁ u) (K v)) +
          K (H (K₁ u) (K₁ v)))) +
      (t * t * t) • (-K₁ (H (K₁ u) (K₁ v))) := by
  have hKuv := hK u v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LeftLeibnizRing.add_lie,
    LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, map_add,
    map_smul, smul_add, smul_sub, smul_neg, smul_smul] at hKuv ⊢
  rw [hKuv]; abel

/-- Over any commutative ring `R`, the linear, quadratic, and cubic compatibility conditions imply
`GeneratesLinearDeformation B H K K₁`. -/
theorem generatesLinearDeformation_of_conditions {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K K₁ : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K)
    (h1 : ∀ u v : V, ⁅K u, K₁ v⁆ + ⁅K₁ u, K v⁆ =
      K₁ (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) +
        K (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K₁ u) (K v) + H (K u) (K₁ v)))
    (h2 : ∀ u v : V, ⁅K₁ u, K₁ v⁆ =
      K₁ (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K u) (K₁ v) + H (K₁ u) (K v)) +
        K (H (K₁ u) (K₁ v)))
    (h3 : ∀ u v : V, K₁ (H (K₁ u) (K₁ v)) = 0) :
    GeneratesLinearDeformation B H K K₁ := fun t u v ↦ sub_eq_zero.mp <| by
  rw [linearDeformation_mismatch_expand B H K K₁ hK t u v, h1 u v, h2 u v, h3 u v]; simp

end CommRingLinearDeformations

section CharZeroFieldLinearDeformations

variable {𝕜 : Type u} {L : Type v} {V : Type w} [Field 𝕜] [CharZero 𝕜]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra 𝕜 L] [AddCommGroup V] [Module 𝕜 V]

/-- Over a characteristic-zero field `𝕜`, `K₁` generates a linear deformation of `K` iff the
linear, quadratic, and cubic compatibility identities hold. -/
theorem generatesLinearDeformation_iff {B : LeibnizBimodule 𝕜 L V} {H : L →ₗ[𝕜] L →ₗ[𝕜] V}
    {K K₁ : V →ₗ[𝕜] L} (hK : IsTwistedRotaBaxterOp B H K) :
    GeneratesLinearDeformation B H K K₁ ↔
      (∀ u v : V, ⁅K u, K₁ v⁆ + ⁅K₁ u, K v⁆ =
        K₁ (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) +
          K (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K₁ u) (K v) + H (K u) (K₁ v))) ∧
      (∀ u v : V, ⁅K₁ u, K₁ v⁆ =
        K₁ (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K u) (K₁ v) + H (K₁ u) (K v)) +
          K (H (K₁ u) (K₁ v))) ∧
      (∀ u v : V, K₁ (H (K₁ u) (K₁ v)) = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ generatesLinearDeformation_of_conditions hK h1 h2 h3⟩
  have hcub := fun u v ↦ eq_zero_of_cubic_eq_zero fun t ↦ by
    rw [← linearDeformation_mismatch_expand B H K K₁ hK t u v]; exact sub_eq_zero.mpr (h t u v)
  exact ⟨fun u v ↦ sub_eq_zero.mp (hcub u v).1,
    fun u v ↦ sub_eq_zero.mp (hcub u v).2.1, fun u v ↦ neg_eq_zero.mp (hcub u v).2.2⟩

/-- Over a characteristic-zero field `𝕜`, every linear deformation generator is a `1`-cocycle. -/
theorem operatorD1_eq_zero_of_generatesLinearDeformation {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} {K K₁ : V →ₗ[𝕜] L} (h : GeneratesLinearDeformation B H K K₁) :
    operatorD1 B H K K₁ = 0 :=
  (operatorD1_eq_zero_iff B H K K₁).mpr
    ((generatesLinearDeformation_iff h.isTwistedRotaBaxterOp).mp h).1

/-- Cohomology class `[K₁] ∈ OperatorHL1 B H hH K hK` of a linear deformation generator `K₁`. -/
def linearDeformationClass (B : LeibnizBimodule 𝕜 L V) (H : L →ₗ[𝕜] L →ₗ[𝕜] V) (hH : B.d2 H = 0)
    (K K₁ : V →ₗ[𝕜] L) (hK : IsTwistedRotaBaxterOp B H K)
    (h₁ : GeneratesLinearDeformation B H K K₁) : OperatorHL1 B H hH K hK :=
  mkOperatorHL1 B H hH K hK K₁ (operatorD1_eq_zero_of_generatesLinearDeformation h₁)

end CharZeroFieldLinearDeformations

end LinearDeformations

section EquivalenceAndNijenhuis

section CommRingEquivalenceAndNijenhuis

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Left multiplication map `L_x : L →ₗ[R] L` (`y ↦ ⁅x, y⁆`). -/
def leftMulMap (x : L) : L →ₗ[R] L := LeftLeibnizAlgebra.bracketBil R L x

/-- Applying `leftMulMap x` to `y` evaluates `⁅x, y⁆`. -/
@[simp, grind =] theorem leftMulMap_apply (x y : L) : leftMulMap (R := R) x y = ⁅x, y⁆ := rfl

/-- Infinitesimal family `φ_t = Id_L + t • L_x : L →ₗ[R] L` on `L`. -/
def linearPhi (x : L) (t : R) : L →ₗ[R] L := LinearMap.id + t • leftMulMap x

/-- Pointwise evaluation formula `linearPhi x t y = y + t • ⁅x, y⁆`. -/
@[simp, grind =] theorem linearPhi_apply (x : L) (t : R) (y : L) :
    linearPhi x t y = y + t • ⁅x, y⁆ := rfl

/-- Infinitesimal family `ψ_t = Id_V + t • (ρ^L(x) + H(x, K -)) : V →ₗ[R] V` on `V`. -/
def linearPsi (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (x : L) (t : R) : V →ₗ[R] V := LinearMap.id + t • (B.lact x + (H x).comp K)

/-- Pointwise evaluation formula `linearPsi B H K x t u = u + t • (B.lact x u + H x (K u))`. -/
@[simp, grind =] theorem linearPsi_apply (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (t : R) (u : V) :
    linearPsi B H K x t u = u + t • (B.lact x u + H x (K u)) := rfl

/-- Equivalence of two linear deformations `K + t • K₁` and `K + t • K'₁` via `(linearPhi x t,
linearPsi B H K x t)`. -/
def LinearDeformationsEquivalent (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ K'₁ : V →ₗ[R] L) : Prop :=
  ∃ x : L, ∀ t : R, ∃ hφ : ∀ y z : L, linearPhi x t ⁅y, z⁆ = ⁅linearPhi x t y, linearPhi x t z⁆,
    IsTwistedRotaBaxterHom B H (K + t • K₁) B H (K + t • K'₁)
      ⟨linearPhi x t, hφ⟩ (linearPsi B H K x t)

/-- Definitional equality unfolding `LinearDeformationsEquivalent`. -/
theorem linearDeformationsEquivalent_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ K'₁ : V →ₗ[R] L) :
    LinearDeformationsEquivalent B H K K₁ K'₁ =
      ∃ x : L, ∀ t : R,
        ∃ hφ : ∀ y z : L, linearPhi x t ⁅y, z⁆ = ⁅linearPhi x t y, linearPhi x t z⁆,
          IsTwistedRotaBaxterHom B H (K + t • K₁) B H (K + t • K'₁)
            ⟨linearPhi x t, hφ⟩ (linearPsi B H K x t) := rfl

/-- Simplification characterization of `LinearDeformationsEquivalent`. -/
@[simp, grind =] theorem linearDeformationsEquivalent_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K K₁ K'₁ : V →ₗ[R] L) :
    LinearDeformationsEquivalent B H K K₁ K'₁ ↔
      ∃ x : L, ∀ t : R,
        ∃ hφ : ∀ y z : L, linearPhi x t ⁅y, z⁆ = ⁅linearPhi x t y, linearPhi x t z⁆,
          IsTwistedRotaBaxterHom B H (K + t • K₁) B H (K + t • K'₁)
            ⟨linearPhi x t, hφ⟩ (linearPsi B H K x t) := Iff.rfl

/-- Reflexivity of `LinearDeformationsEquivalent` witnessed by `x = 0`. -/
theorem LinearDeformationsEquivalent.refl (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ : V →ₗ[R] L) : LinearDeformationsEquivalent B H K K₁ K₁ :=
  ⟨0, fun _ ↦ ⟨fun _ _ ↦ by simp, by ext; simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩⟩

private theorem linearPhi_map_lie_diff (x : L) (t : R) (y z : L) :
    ⁅linearPhi x t y, linearPhi x t z⁆ - linearPhi x t ⁅y, z⁆ = (t * t) • ⁅⁅x, y⁆, ⁅x, z⁆⁆ := by
  simp only [linearPhi_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
    LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, smul_smul, leibniz_lie x y z,
    smul_add]; abel

/-- `linearPhi x t` preserves brackets for all `t : R` iff `⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0` for all `y, z`. -/
theorem linearPhi_map_lie_forall_iff (x : L) :
    (∀ (t : R) (y z : L), linearPhi x t ⁅y, z⁆ = ⁅linearPhi x t y, linearPhi x t z⁆) ↔
      ∀ y z : L, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0 := by
  refine ⟨fun h y z ↦ ?_, fun h t y z ↦ ?_⟩
  · have h1 := sub_eq_zero.mpr (h 1 y z).symm
    rwa [linearPhi_map_lie_diff, mul_one, one_smul] at h1
  · symm; apply sub_eq_zero.mp; rw [linearPhi_map_lie_diff, h y z, smul_zero]

private theorem linearPsi_lact_diff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (t : R) (y : L) (u : V) :
    B.lact (linearPhi x t y) (linearPsi B H K x t u) - linearPsi B H K x t (B.lact y u) =
      t • (B.lact y (H x (K u)) - H x (K (B.lact y u))) +
        (t * t) • B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) := by
  simp only [linearPhi_apply, linearPsi_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, smul_add, smul_sub, smul_smul, B.lact_lact x y u]; abel

private theorem linearPsi_ract_diff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (t : R) (y : L) (u : V) :
    B.ract (linearPsi B H K x t u) (linearPhi x t y) - linearPsi B H K x t (B.ract u y) =
      t • (B.ract (H x (K u)) y - H x (K (B.ract u y))) +
        (t * t) • B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ := by
  simp only [linearPhi_apply, linearPsi_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, smul_add, smul_sub, smul_smul, B.lact_ract x y u]; abel

private theorem linearPsi_cocycle_diff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) (t : R) (y z : L) :
    H (linearPhi x t y) (linearPhi x t z) - linearPsi B H K x t (H y z) =
      t • ((H ⁅x, y⁆ z + H y ⁅x, z⁆) - (B.lact x (H y z) + H x (K (H y z)))) +
        (t * t) • H ⁅x, y⁆ ⁅x, z⁆ := by
  simp only [linearPhi_apply, linearPsi_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, smul_add, smul_sub, smul_smul]; abel

private theorem linearPhi_comp_op_diff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ K'₁ : V →ₗ[R] L) (x : L) (t : R) (u : V) :
    (K + t • K'₁) (linearPsi B H K x t u) - linearPhi x t ((K + t • K₁) u) =
      t • ((K (B.lact x u + H x (K u)) + K'₁ u) - (K₁ u + ⁅x, K u⁆)) +
        (t * t) • (K'₁ (B.lact x u + H x (K u)) - ⁅x, K₁ u⁆) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, linearPhi_apply, linearPsi_apply, map_add,
    map_smul, smul_add, smul_sub, smul_smul]; abel

/-- Equivalence between `K₁ - K'₁ = operatorD0 B H K x` and the linear intertwining identity. -/
theorem sub_eq_operatorD0_iff_first_intertwining (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K K₁ K'₁ : V →ₗ[R] L) (x : L) :
    K₁ - K'₁ = operatorD0 B H K x ↔
      ∀ u : V, K₁ u + ⁅x, K u⁆ = K (B.lact x u + H x (K u)) + K'₁ u := by
  refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
  · have hu := sub_eq_zero.mpr (LinearMap.congr_fun h u)
    simp only [LinearMap.sub_apply, operatorD0_apply, inducedRact_apply] at hu
    rw [map_add]; exact eq_of_sub_eq_zero (by rw [← hu]; abel)
  · ext u; have hu := sub_eq_zero.mpr (h u); rw [map_add] at hu
    simp only [LinearMap.sub_apply, operatorD0_apply, inducedRact_apply]
    exact eq_of_sub_eq_zero (by rw [← hu]; abel)

/-- A linear deformation `K + t • K₁` is trivial if it is equivalent to `K = K + t • 0`. -/
def IsTrivialLinearDeformation (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ : V →ₗ[R] L) : Prop :=
  GeneratesLinearDeformation B H K K₁ ∧ LinearDeformationsEquivalent B H K K₁ 0

/-- Definitional equality unfolding `IsTrivialLinearDeformation`. -/
theorem isTrivialLinearDeformation_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K K₁ : V →ₗ[R] L) :
    IsTrivialLinearDeformation B H K K₁ =
      (GeneratesLinearDeformation B H K K₁ ∧ LinearDeformationsEquivalent B H K K₁ 0) := rfl

/-- Simplification characterization of `IsTrivialLinearDeformation`. -/
@[simp, grind =] theorem isTrivialLinearDeformation_iff (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K K₁ : V →ₗ[R] L) :
    IsTrivialLinearDeformation B H K K₁ ↔
      GeneratesLinearDeformation B H K K₁ ∧ LinearDeformationsEquivalent B H K K₁ 0 := Iff.rfl

/-- `K₁ = 0` is a trivial linear deformation of any `H`-twisted `K`. -/
theorem isTrivialLinearDeformation_zero {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K) :
    IsTrivialLinearDeformation B H K 0 :=
  ⟨generatesLinearDeformation_zero hK, LinearDeformationsEquivalent.refl B H K 0⟩

/-- Nijenhuis element `x : L` associated with an `H`-twisted relative Rota–Baxter operator `K`,
with repaired cocycle identity `B.lact x (H y z) + H x (K (H y z)) = H ⁅x, y⁆ z + H y ⁅x, z⁆`. -/
def IsNijenhuisElem (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (x : L) : Prop :=
  (∀ u : V, ⁅x, inducedRact B H K x u⁆ = 0) ∧
    (∀ y z : L, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
    ((∀ (y : L) (u : V), H x (K (B.lact y u)) = B.lact y (H x (K u))) ∧
      (∀ (y : L) (u : V), B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) = 0)) ∧
    ((∀ (y : L) (u : V), H x (K (B.ract u y)) = B.ract (H x (K u)) y) ∧
      (∀ (y : L) (u : V), B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ = 0)) ∧
    ((∀ y z : L, B.lact x (H y z) + H x (K (H y z)) = H ⁅x, y⁆ z + H y ⁅x, z⁆) ∧
      (∀ y z : L, H ⁅x, y⁆ ⁅x, z⁆ = 0))

/-- Definitional equality unfolding `IsNijenhuisElem`. -/
theorem isNijenhuisElem_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) : IsNijenhuisElem B H K x =
      ((∀ u : V, ⁅x, inducedRact B H K x u⁆ = 0) ∧ (∀ y z : L, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
        ((∀ (y : L) (u : V), H x (K (B.lact y u)) = B.lact y (H x (K u))) ∧
          (∀ (y : L) (u : V), B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) = 0)) ∧
        ((∀ (y : L) (u : V), H x (K (B.ract u y)) = B.ract (H x (K u)) y) ∧
          (∀ (y : L) (u : V), B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ = 0)) ∧
        ((∀ y z : L, B.lact x (H y z) + H x (K (H y z)) = H ⁅x, y⁆ z + H y ⁅x, z⁆) ∧
          (∀ y z : L, H ⁅x, y⁆ ⁅x, z⁆ = 0))) := rfl

/-- Simplification characterization of `IsNijenhuisElem`. -/
@[simp, grind =] theorem isNijenhuisElem_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) : IsNijenhuisElem B H K x ↔
      (∀ u : V, ⁅x, inducedRact B H K x u⁆ = 0) ∧ (∀ y z : L, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) ∧
        ((∀ (y : L) (u : V), H x (K (B.lact y u)) = B.lact y (H x (K u))) ∧
          (∀ (y : L) (u : V), B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) = 0)) ∧
        ((∀ (y : L) (u : V), H x (K (B.ract u y)) = B.ract (H x (K u)) y) ∧
          (∀ (y : L) (u : V), B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ = 0)) ∧
        ((∀ y z : L, B.lact x (H y z) + H x (K (H y z)) = H ⁅x, y⁆ z + H y ⁅x, z⁆) ∧
          (∀ y z : L, H ⁅x, y⁆ ⁅x, z⁆ = 0)) := Iff.rfl

/-- `0 : L` is a Nijenhuis element associated with any `B`, `H`, and `K`. -/
theorem isNijenhuisElem_zero (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) :
    IsNijenhuisElem B H K 0 := by simp [IsNijenhuisElem]

/-- Closure of Nijenhuis elements under negation. -/
theorem IsNijenhuisElem.neg {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L}
    {x : L} (hx : IsNijenhuisElem B H K x) : IsNijenhuisElem B H K (-x) := by
  rcases hx with ⟨h0, halg, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩, ⟨hh1, hh2⟩⟩
  have hsum (u : V) : B.lact (-x) u + H (-x) (K u) = -(B.lact x u + H x (K u)) := by
    simp only [map_neg, LinearMap.neg_apply]; abel
  refine ⟨fun u ↦ by
      simp only [map_neg, LinearMap.neg_apply, LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg,
        neg_neg, h0 u],
    fun y z ↦ by simp only [LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, neg_neg, halg y z],
    ⟨fun y u ↦ by simp only [map_neg, LinearMap.neg_apply, hl1 y u], fun y u ↦ by
      rw [hsum u]
      simp only [LeftLeibnizRing.neg_lie, map_neg, LinearMap.neg_apply, neg_neg, hl2 y u]⟩,
    ⟨fun y u ↦ by simp only [map_neg, LinearMap.neg_apply, hr1 y u], fun y u ↦ by
      rw [hsum u]
      simp only [LeftLeibnizRing.neg_lie, map_neg, LinearMap.neg_apply, neg_neg, hr2 y u]⟩,
    ⟨fun y z ↦ by
      simp only [LeftLeibnizRing.neg_lie, map_neg, LinearMap.neg_apply]
      rw [← neg_add, ← neg_add, hh1 y z],
     fun y z ↦ by simp only [LeftLeibnizRing.neg_lie, map_neg, LinearMap.neg_apply, neg_neg,
       hh2 y z]⟩⟩

/-- Set `Nij(K) = {x : L | IsNijenhuisElem B H K x}` of Nijenhuis elements associated with `K`. -/
def nijenhuisSet (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) : Set L :=
  {x : L | IsNijenhuisElem B H K x}

/-- Definitional equality unfolding `nijenhuisSet`. -/
theorem nijenhuisSet_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) :
    nijenhuisSet B H K = {x : L | IsNijenhuisElem B H K x} := rfl

/-- Membership in `nijenhuisSet B H K` is `IsNijenhuisElem B H K x`. -/
@[simp, grind =] theorem mem_nijenhuisSet_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (x : L) : x ∈ nijenhuisSet B H K ↔ IsNijenhuisElem B H K x := Iff.rfl

/-- `0` belongs to `nijenhuisSet B H K`. -/
theorem zero_mem_nijenhuisSet (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) : (0 : L) ∈ nijenhuisSet B H K := isNijenhuisElem_zero B H K

/-- `nijenhuisSet B H K` is closed under negation. -/
theorem neg_mem_nijenhuisSet {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L}
    {x : L} (hx : x ∈ nijenhuisSet B H K) : -x ∈ nijenhuisSet B H K := hx.neg

/-- For `x ∈ Nij(K)`, `linearPhi x t` preserves the left Leibniz bracket for every `t : R`. -/
theorem IsNijenhuisElem.linearPhi_map_lie {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) (y z : L) :
    linearPhi x t ⁅y, z⁆ = ⁅linearPhi x t y, linearPhi x t z⁆ :=
  (linearPhi_map_lie_forall_iff x).mpr hx.2.1 t y z

/-- For `x ∈ Nij(K)`, `(linearPhi x t, linearPsi B H K x t)` intertwines `B.lact`. -/
theorem IsNijenhuisElem.linearPsi_lact {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) (y : L) (u : V) :
    linearPsi B H K x t (B.lact y u) = B.lact (linearPhi x t y) (linearPsi B H K x t u) := by
  symm; apply sub_eq_zero.mp
  rw [linearPsi_lact_diff, hx.2.2.1.1 y u, sub_self, smul_zero, zero_add, hx.2.2.1.2 y u, smul_zero]

/-- For `x ∈ Nij(K)`, `(linearPhi x t, linearPsi B H K x t)` intertwines `B.ract`. -/
theorem IsNijenhuisElem.linearPsi_ract {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) (y : L) (u : V) :
    linearPsi B H K x t (B.ract u y) = B.ract (linearPsi B H K x t u) (linearPhi x t y) := by
  symm; apply sub_eq_zero.mp
  rw [linearPsi_ract_diff, hx.2.2.2.1.1 y u, sub_self, smul_zero, zero_add, hx.2.2.2.1.2 y u,
    smul_zero]

/-- For `x ∈ Nij(K)`, `(linearPhi x t, linearPsi B H K x t)` intertwines `H`. -/
theorem IsNijenhuisElem.linearPsi_cocycle {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) (y z : L) :
    linearPsi B H K x t (H y z) = H (linearPhi x t y) (linearPhi x t z) := by
  symm; apply sub_eq_zero.mp
  rw [linearPsi_cocycle_diff, ← hx.2.2.2.2.1 y z, sub_self, smul_zero, zero_add,
    hx.2.2.2.2.2 y z, smul_zero]

/-- For `x ∈ Nij(K)`, `linearPhi x t ∘ (K + t • operatorD0 B H K x) = K ∘ linearPsi B H K x t`. -/
theorem IsNijenhuisElem.linearPhi_comp_operatorD0 {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) :
    (linearPhi x t).comp (K + t • operatorD0 B H K x) = K.comp (linearPsi B H K x t) := by
  ext u
  have hdiff := linearPhi_comp_op_diff B H K (operatorD0 B H K x) 0 x t u
  have hu1 := (sub_eq_operatorD0_iff_first_intertwining B H K (operatorD0 B H K x) 0 x).mp
    (sub_zero _) u
  have hu2 : (0 : V →ₗ[R] L) (B.lact x u + H x (K u)) - ⁅x, operatorD0 B H K x u⁆ = 0 := by
    simp only [LinearMap.zero_apply, zero_sub, operatorD0_apply, LeftLeibnizRing.lie_neg, neg_neg,
      hx.1 u]
  have hzero : (K + t • (0 : V →ₗ[R] L)) (linearPsi B H K x t u) -
      linearPhi x t ((K + t • operatorD0 B H K x) u) = 0 := by
    rw [hdiff, hu1, sub_self, smul_zero, zero_add, hu2, smul_zero]
  simpa using (sub_eq_zero.mp hzero).symm

/-- For `x ∈ Nij(K)`, `(linearPhi x t, linearPsi B H K x t)` is a morphism from
`K + t • operatorD0 B H K x` to `K + t • 0`. -/
theorem IsNijenhuisElem.isTwistedRotaBaxterHom_operatorD0 {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K : V →ₗ[R] L} {x : L} (hx : IsNijenhuisElem B H K x) (t : R) :
    IsTwistedRotaBaxterHom B H (K + t • operatorD0 B H K x) B H (K + t • 0)
      ⟨linearPhi x t, hx.linearPhi_map_lie t⟩ (linearPsi B H K x t) :=
  ⟨by simpa using hx.linearPhi_comp_operatorD0 t,
   hx.linearPsi_lact t, hx.linearPsi_ract t, hx.linearPsi_cocycle t⟩

end CommRingEquivalenceAndNijenhuis

section CharZeroFieldEquivalenceAndNijenhuis

variable {𝕜 : Type u} {L : Type v} {V : Type w} [Field 𝕜] [CharZero 𝕜]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra 𝕜 L] [AddCommGroup V] [Module 𝕜 V]

/-- Over a characteristic-zero field `𝕜`, `(linearPhi x t, linearPsi B H K x t)` intertwines
`B.lact` for all `t : 𝕜` iff the linear and quadratic left-action identities hold. -/
theorem linearPsi_lact_forall_iff (B : LeibnizBimodule 𝕜 L V) (H : L →ₗ[𝕜] L →ₗ[𝕜] V)
    (K : V →ₗ[𝕜] L) (x : L) :
    (∀ (t : 𝕜) (y : L) (u : V),
      linearPsi B H K x t (B.lact y u) = B.lact (linearPhi x t y) (linearPsi B H K x t u)) ↔
      (∀ (y : L) (u : V), H x (K (B.lact y u)) = B.lact y (H x (K u))) ∧
        (∀ (y : L) (u : V), B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ t y u ↦ ?_⟩
  · have hcoeff : ∀ (y : L) (u : V),
        B.lact y (H x (K u)) - H x (K (B.lact y u)) = 0 ∧
          B.lact ⁅x, y⁆ (B.lact x u + H x (K u)) = 0 := fun y u ↦
      eq_zero_of_linear_quad_eq_zero fun t ↦ by
        rw [← linearPsi_lact_diff]; exact sub_eq_zero.mpr (h t y u).symm
    exact ⟨fun y u ↦ (sub_eq_zero.mp (hcoeff y u).1).symm, fun y u ↦ (hcoeff y u).2⟩
  · symm; apply sub_eq_zero.mp
    rw [linearPsi_lact_diff, h1 y u, sub_self, smul_zero, zero_add, h2 y u, smul_zero]

/-- Over a characteristic-zero field `𝕜`, `(linearPhi x t, linearPsi B H K x t)` intertwines
`B.ract` for all `t : 𝕜` iff the linear and quadratic right-action identities hold. -/
theorem linearPsi_ract_forall_iff (B : LeibnizBimodule 𝕜 L V) (H : L →ₗ[𝕜] L →ₗ[𝕜] V)
    (K : V →ₗ[𝕜] L) (x : L) :
    (∀ (t : 𝕜) (y : L) (u : V),
      linearPsi B H K x t (B.ract u y) = B.ract (linearPsi B H K x t u) (linearPhi x t y)) ↔
      (∀ (y : L) (u : V), H x (K (B.ract u y)) = B.ract (H x (K u)) y) ∧
        (∀ (y : L) (u : V), B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ t y u ↦ ?_⟩
  · have hcoeff : ∀ (y : L) (u : V),
        B.ract (H x (K u)) y - H x (K (B.ract u y)) = 0 ∧
          B.ract (B.lact x u + H x (K u)) ⁅x, y⁆ = 0 := fun y u ↦
      eq_zero_of_linear_quad_eq_zero fun t ↦ by
        rw [← linearPsi_ract_diff]; exact sub_eq_zero.mpr (h t y u).symm
    exact ⟨fun y u ↦ (sub_eq_zero.mp (hcoeff y u).1).symm, fun y u ↦ (hcoeff y u).2⟩
  · symm; apply sub_eq_zero.mp
    rw [linearPsi_ract_diff, h1 y u, sub_self, smul_zero, zero_add, h2 y u, smul_zero]

/-- Over a characteristic-zero field `𝕜`, `(linearPhi x t, linearPsi B H K x t)` intertwines `H`
for all `t : 𝕜` iff the repaired linear and quadratic cocycle identities hold. -/
theorem linearPsi_cocycle_forall_iff (B : LeibnizBimodule 𝕜 L V) (H : L →ₗ[𝕜] L →ₗ[𝕜] V)
    (K : V →ₗ[𝕜] L) (x : L) :
    (∀ (t : 𝕜) (y z : L),
      linearPsi B H K x t (H y z) = H (linearPhi x t y) (linearPhi x t z)) ↔
      (∀ y z : L, B.lact x (H y z) + H x (K (H y z)) = H ⁅x, y⁆ z + H y ⁅x, z⁆) ∧
        (∀ y z : L, H ⁅x, y⁆ ⁅x, z⁆ = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ t y z ↦ ?_⟩
  · have hcoeff : ∀ y z : L,
        (H ⁅x, y⁆ z + H y ⁅x, z⁆) - (B.lact x (H y z) + H x (K (H y z))) = 0 ∧
          H ⁅x, y⁆ ⁅x, z⁆ = 0 := fun y z ↦
      eq_zero_of_linear_quad_eq_zero fun t ↦ by
        rw [← linearPsi_cocycle_diff]; exact sub_eq_zero.mpr (h t y z).symm
    exact ⟨fun y z ↦ (sub_eq_zero.mp (hcoeff y z).1).symm, fun y z ↦ (hcoeff y z).2⟩
  · symm; apply sub_eq_zero.mp
    rw [linearPsi_cocycle_diff, ← h1 y z, sub_self, smul_zero, zero_add, h2 y z, smul_zero]

/-- Over a characteristic-zero field `𝕜`, `linearPhi x t ∘ (K + t • K₁) =
(K + t • K'₁) ∘ linearPsi B H K x t` holds for all `t : 𝕜` iff the linear and quadratic
intertwining identities hold. -/
theorem linearPhi_comp_op_forall_iff (B : LeibnizBimodule 𝕜 L V) (H : L →ₗ[𝕜] L →ₗ[𝕜] V)
    (K K₁ K'₁ : V →ₗ[𝕜] L) (x : L) :
    (∀ t : 𝕜, (linearPhi x t).comp (K + t • K₁) = (K + t • K'₁).comp (linearPsi B H K x t)) ↔
      (∀ u : V, K₁ u + ⁅x, K u⁆ = K (B.lact x u + H x (K u)) + K'₁ u) ∧
        (∀ u : V, ⁅x, K₁ u⁆ = K'₁ (B.lact x u + H x (K u))) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ t ↦ ?_⟩
  · have hcoeff : ∀ u : V,
        (K (B.lact x u + H x (K u)) + K'₁ u) - (K₁ u + ⁅x, K u⁆) = 0 ∧
          K'₁ (B.lact x u + H x (K u)) - ⁅x, K₁ u⁆ = 0 := fun u ↦
      eq_zero_of_linear_quad_eq_zero fun t ↦ by
        rw [← linearPhi_comp_op_diff]
        exact sub_eq_zero.mpr (LinearMap.congr_fun (h t) u).symm
    exact ⟨fun u ↦ (sub_eq_zero.mp (hcoeff u).1).symm,
      fun u ↦ (sub_eq_zero.mp (hcoeff u).2).symm⟩
  · ext u; simp only [LinearMap.comp_apply]; symm; apply sub_eq_zero.mp
    rw [linearPhi_comp_op_diff, ← h1 u, sub_self, smul_zero, zero_add, h2 u, sub_self, smul_zero]

/-- Over a characteristic-zero field `𝕜`, operator intertwining implies
`K₁ - K'₁ = operatorD0 B H K x`. -/
theorem sub_eq_operatorD0_of_linearPhi_comp_op {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} {K K₁ K'₁ : V →ₗ[𝕜] L} {x : L}
    (h : ∀ t : 𝕜, (linearPhi x t).comp (K + t • K₁) = (K + t • K'₁).comp (linearPsi B H K x t)) :
    K₁ - K'₁ = operatorD0 B H K x :=
  (sub_eq_operatorD0_iff_first_intertwining B H K K₁ K'₁ x).mpr
    ((linearPhi_comp_op_forall_iff B H K K₁ K'₁ x).mp h).1

/-- Equivalent linear deformations of `K` define the same cohomology class in `OperatorHL1`. -/
theorem mkOperatorHL1_eq_of_linearDeformationsEquivalent {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} (hH : B.d2 H = 0) {K K₁ K'₁ : V →ₗ[𝕜] L}
    (hK : IsTwistedRotaBaxterOp B H K) (h₁ : GeneratesLinearDeformation B H K K₁)
    (h'₁ : GeneratesLinearDeformation B H K K'₁)
    (heq : LinearDeformationsEquivalent B H K K₁ K'₁) :
    mkOperatorHL1 B H hH K hK K₁ (operatorD1_eq_zero_of_generatesLinearDeformation h₁) =
      mkOperatorHL1 B H hH K hK K'₁ (operatorD1_eq_zero_of_generatesLinearDeformation h'₁) := by
  rcases heq with ⟨x, hx⟩; rw [mkOperatorHL1_eq_iff]
  exact ⟨x, sub_eq_operatorD0_of_linearPhi_comp_op fun t ↦ (hx t).2.1⟩

/-- Every trivial linear deformation `K + t • K₁` over a characteristic-zero field `𝕜` induces a
Nijenhuis element `x ∈ nijenhuisSet B H K` satisfying `K₁ = operatorD0 B H K x`. -/
theorem exists_nijenhuisSet_of_isTrivialLinearDeformation {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} {K K₁ : V →ₗ[𝕜] L} (htriv : IsTrivialLinearDeformation B H K K₁) :
    ∃ x ∈ nijenhuisSet B H K, K₁ = operatorD0 B H K x := by
  rcases htriv with ⟨_, x, hx⟩
  have hop_all : ∀ t : 𝕜,
      (linearPhi x t).comp (K + t • K₁) = (K + t • 0).comp (linearPsi B H K x t) :=
    fun t ↦ (hx t).2.1
  have hK₁ : K₁ = operatorD0 B H K x := by
    have hsub := sub_eq_operatorD0_of_linearPhi_comp_op hop_all; rwa [sub_zero] at hsub
  have hop_quad := ((linearPhi_comp_op_forall_iff B H K K₁ 0 x).mp hop_all).2
  refine ⟨x, ?_, hK₁⟩
  rw [mem_nijenhuisSet_iff, isNijenhuisElem_iff]
  refine ⟨fun u ↦ ?_, (linearPhi_map_lie_forall_iff x).mp fun t ↦ (hx t).1,
    (linearPsi_lact_forall_iff B H K x).mp fun t ↦ (hx t).2.2.1,
    (linearPsi_ract_forall_iff B H K x).mp fun t ↦ (hx t).2.2.2.1,
    (linearPsi_cocycle_forall_iff B H K x).mp fun t ↦ (hx t).2.2.2.2⟩
  have hu := hop_quad u; rw [hK₁] at hu
  simp only [operatorD0_apply, LeftLeibnizRing.lie_neg, LinearMap.zero_apply] at hu
  exact neg_eq_zero.mp hu

/-- Conversely, for `x ∈ Nij(K)` over a characteristic-zero field `𝕜`, `operatorD0 B H K x`
generates a trivial linear deformation of `K`. -/
theorem IsNijenhuisElem.isTrivialLinearDeformation_operatorD0 {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} {K : V →ₗ[𝕜] L} (hK : IsTwistedRotaBaxterOp B H K) {x : L}
    (hx : IsNijenhuisElem B H K x) :
    IsTrivialLinearDeformation B H K (operatorD0 B H K x) := by
  refine ⟨?_, ⟨x, fun t ↦ ⟨hx.linearPhi_map_lie t, hx.isTwistedRotaBaxterHom_operatorD0 t⟩⟩⟩
  have hφD_zero : ∀ (t : 𝕜) (u v : V),
      linearPhi x t (⁅(K + t • operatorD0 B H K x) u, (K + t • operatorD0 B H K x) v⁆ -
        (K + t • operatorD0 B H K x)
          (B.lact ((K + t • operatorD0 B H K x) u) v +
            B.ract u ((K + t • operatorD0 B H K x) v) +
            H ((K + t • operatorD0 B H K x) u) ((K + t • operatorD0 B H K x) v))) = 0 := by
    intro t u v
    have hcomp : ∀ w : V,
        linearPhi x t ((K + t • operatorD0 B H K x) w) = K (linearPsi B H K x t w) :=
      fun w ↦ LinearMap.congr_fun (hx.linearPhi_comp_operatorD0 t) w
    rw [map_sub, sub_eq_zero, hx.linearPhi_map_lie t, hcomp u, hcomp v, hcomp _, hK _ _]
    apply congrArg K; symm
    rw [map_add, map_add, hx.linearPsi_lact t, hx.linearPsi_ract t, hx.linearPsi_cocycle t,
      hcomp u, hcomp v]
  intro t u v
  let K₁ := operatorD0 B H K x
  let Δ₁ := (⁅K u, K₁ v⁆ + ⁅K₁ u, K v⁆) -
    (K₁ (B.lact (K u) v + B.ract u (K v) + H (K u) (K v)) +
      K (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K₁ u) (K v) + H (K u) (K₁ v)))
  let Δ₂ := ⁅K₁ u, K₁ v⁆ -
    (K₁ (B.lact (K₁ u) v + B.ract u (K₁ v) + H (K u) (K₁ v) + H (K₁ u) (K v)) +
      K (H (K₁ u) (K₁ v)))
  let Δ₃ := -K₁ (H (K₁ u) (K₁ v))
  have hquart : ∀ s : 𝕜,
      s • Δ₁ + (s * s) • (Δ₂ + ⁅x, Δ₁⁆) + (s * s * s) • (Δ₃ + ⁅x, Δ₂⁆) +
        (s * s * s * s) • ⁅x, Δ₃⁆ = 0 := fun s ↦ by
    have hs := hφD_zero s u v
    change linearPhi x s (⁅(K + s • K₁) u, (K + s • K₁) v⁆ -
      (K + s • K₁) (B.lact ((K + s • K₁) u) v + B.ract u ((K + s • K₁) v) +
        H ((K + s • K₁) u) ((K + s • K₁) v))) = 0 at hs
    rw [linearDeformation_mismatch_expand B H K K₁ hK s u v, linearPhi_apply] at hs
    change (s • Δ₁ + (s * s) • Δ₂ + (s * s * s) • Δ₃) +
      s • ⁅x, s • Δ₁ + (s * s) • Δ₂ + (s * s * s) • Δ₃⁆ = 0 at hs
    simp only [LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul, smul_add, smul_smul,
      ← mul_assoc] at hs ⊢
    rw [← hs]; abel
  rcases eq_zero_of_quartic_eq_zero hquart with ⟨hΔ₁, hΔ₂', hΔ₃', _⟩
  rw [hΔ₁, LeftLeibnizRing.lie_zero, add_zero] at hΔ₂'
  rw [hΔ₂', LeftLeibnizRing.lie_zero, add_zero] at hΔ₃'
  apply sub_eq_zero.mp; rw [linearDeformation_mismatch_expand B H K K₁ hK t u v]
  change t • Δ₁ + (t * t) • Δ₂ + (t * t * t) • Δ₃ = 0
  rw [hΔ₁, hΔ₂', hΔ₃', smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Characterization of trivial linear deformations over a characteristic-zero field `𝕜` via
`nijenhuisSet B H K`. -/
theorem isTrivialLinearDeformation_iff_exists_nijenhuisSet {B : LeibnizBimodule 𝕜 L V}
    {H : L →ₗ[𝕜] L →ₗ[𝕜] V} {K K₁ : V →ₗ[𝕜] L} (hK : IsTwistedRotaBaxterOp B H K) :
    IsTrivialLinearDeformation B H K K₁ ↔
      ∃ x ∈ nijenhuisSet B H K, K₁ = operatorD0 B H K x :=
  ⟨exists_nijenhuisSet_of_isTrivialLinearDeformation,
   by rintro ⟨x, hx, rfl⟩; exact hx.isTrivialLinearDeformation_operatorD0 hK⟩

end CharZeroFieldEquivalenceAndNijenhuis

end EquivalenceAndNijenhuis

/-! ### Finite-dimensional `ℂ`-counterexample to the literal printed cocycle-compatibility line -/

section ComplexCounterexample

/-- Two-dimensional complex affine Lie (hence left Leibniz) algebra on `ℂ × ℂ` with bracket
`⁅(a₁, a₂), (b₁, b₂)⁆ = (0, a₁ * b₂ - a₂ * b₁)`. -/
def AffineComplex2 : Type := ℂ × ℂ

/-- Additive commutative group structure on `AffineComplex2`. -/
instance instAddCommGroupAffineComplex2 : AddCommGroup AffineComplex2 :=
  inferInstanceAs (AddCommGroup (ℂ × ℂ))

/-- Complex vector space structure on `AffineComplex2`. -/
instance instModuleComplexAffineComplex2 : Module ℂ AffineComplex2 :=
  inferInstanceAs (Module ℂ (ℂ × ℂ))

/-- Finite-dimensionality of `AffineComplex2` over `ℂ`. -/
instance instFiniteDimensionalAffineComplex2 : FiniteDimensional ℂ AffineComplex2 :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ × ℂ))

/-- Bracket `⁅p, q⁆ = (0, p.1 * q.2 - p.2 * q.1)` on `AffineComplex2`. -/
instance instBracketAffineComplex2 : Bracket AffineComplex2 AffineComplex2 where
  bracket p q := (0, p.1 * q.2 - p.2 * q.1)

/-- Left Leibniz ring instance on `AffineComplex2`. -/
instance instLeftLeibnizRingAffineComplex2 : LeftLeibnizRing AffineComplex2 where
  add_lie p q r := Prod.ext (by change (0 : ℂ) = 0 + 0; ring)
    (by change (p.1 + q.1) * r.2 - (p.2 + q.2) * r.1 =
      (p.1 * r.2 - p.2 * r.1) + (q.1 * r.2 - q.2 * r.1); ring)
  lie_add p q r := Prod.ext (by change (0 : ℂ) = 0 + 0; ring)
    (by change p.1 * (q.2 + r.2) - p.2 * (q.1 + r.1) =
      (p.1 * q.2 - p.2 * q.1) + (p.1 * r.2 - p.2 * r.1); ring)
  leibniz_lie p q r := Prod.ext (by change (0 : ℂ) = 0 + 0; ring)
    (by change p.1 * (q.1 * r.2 - q.2 * r.1) - p.2 * 0 =
      (0 * r.2 - (p.1 * q.2 - p.2 * q.1) * r.1) + (q.1 * (p.1 * r.2 - p.2 * r.1) - q.2 * 0); ring)

/-- Complex left Leibniz algebra instance on `AffineComplex2`. -/
instance instLeftLeibnizAlgebraAffineComplex2 : LeftLeibnizAlgebra ℂ AffineComplex2 where
  smul_lie c p q := Prod.ext (by change (0 : ℂ) = c * 0; ring)
    (by change (c * p.1) * q.2 - (c * p.2) * q.1 = c * (p.1 * q.2 - p.2 * q.1); ring)
  lie_smul c p q := Prod.ext (by change (0 : ℂ) = c * 0; ring)
    (by change p.1 * (c * q.2) - p.2 * (c * q.1) = c * (p.1 * q.2 - p.2 * q.1); ring)

/-- `AffineComplex2` has complex dimension `2`. -/
theorem finrank_affineComplex2 : Module.finrank ℂ AffineComplex2 = 2 := by
  change Module.finrank ℂ (ℂ × ℂ) = 2; rw [Module.finrank_prod, Module.finrank_self]

/-- One-dimensional complex representation of `AffineComplex2` on `ℂ` with `lact (a₁, a₂) v =
a₁ * v` and `ract = 0`. -/
def affineComplex2Bimodule : LeibnizBimodule ℂ AffineComplex2 ℂ where
  lact := LinearMap.mk₂ ℂ (fun p v ↦ p.1 * v) (fun p q v ↦ add_mul p.1 q.1 v)
    (fun c p v ↦ mul_assoc c p.1 v) (fun p v w ↦ mul_add p.1 v w)
    (fun c p v ↦ mul_left_comm p.1 c v)
  ract := 0
  lact_lact p q v := by change p.1 * (q.1 * v) = 0 * v + q.1 * (p.1 * v); ring
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

/-- Complex bilinear `2`-cocycle `H(y, z) = y.2 * z.1` on `AffineComplex2` with values in `ℂ`. -/
def affineComplex2Cocycle : AffineComplex2 →ₗ[ℂ] AffineComplex2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun y z ↦ y.2 * z.1) (fun y₁ y₂ z ↦ add_mul y₁.2 y₂.2 z.1)
    (fun c y z ↦ mul_assoc c y.2 z.1) (fun y z₁ z₂ ↦ mul_add y.2 z₁.1 z₂.1)
    (fun c y z ↦ mul_left_comm y.2 c z.1)

/-- `affineComplex2Cocycle` is a Loday–Pirashvili `2`-cocycle (`d2 H = 0`). -/
@[simp] theorem d2_affineComplex2Cocycle :
    affineComplex2Bimodule.d2 affineComplex2Cocycle = 0 := by
  ext x y z
  change x.1 * (y.2 * z.1) - y.1 * (x.2 * z.1) - 0 - (x.1 * y.2 - x.2 * y.1) * z.1 +
    x.2 * 0 - y.2 * 0 = 0
  ring

/-- Distinguished element `x = (1, 0)` of `AffineComplex2`. -/
def affineComplex2Elem : AffineComplex2 := (1, 0)

/-- Finite-dimensional complex counterexample (`finrank_ℂ L = 2`, `finrank_ℂ V = 1`, `d2 H = 0`,
`K = 0` an `H`-twisted relative Rota–Baxter operator, and `(linearPhi x t, linearPsi ... x t)` a
morphism from `K` to `K` for every `t : ℂ`) refuting the literal printed identity
`B.lact x (H y z) + H x (K (H y z)) = H x ⁅y, z⁆ + H y ⁅x, z⁆` at `y = (0, 1)` and `z = (1, 0)`. -/
theorem printed_eq_4_7_counterexample_complex :
    (Module.finrank ℂ AffineComplex2 = 2 ∧ Module.finrank ℂ ℂ = 1) ∧
      (affineComplex2Bimodule.d2 affineComplex2Cocycle = 0 ∧
        IsTwistedRotaBaxterOp affineComplex2Bimodule affineComplex2Cocycle 0) ∧
      (∀ t : ℂ,
        ∃ hφ : ∀ y z : AffineComplex2,
            linearPhi affineComplex2Elem t ⁅y, z⁆ =
              ⁅linearPhi affineComplex2Elem t y, linearPhi affineComplex2Elem t z⁆,
          IsTwistedRotaBaxterHom affineComplex2Bimodule affineComplex2Cocycle 0
            affineComplex2Bimodule affineComplex2Cocycle 0
            ⟨linearPhi affineComplex2Elem t, hφ⟩
            (linearPsi affineComplex2Bimodule affineComplex2Cocycle 0 affineComplex2Elem t)) ∧
      (IsTrivialLinearDeformation affineComplex2Bimodule affineComplex2Cocycle 0 0 ∧
        affineComplex2Elem ∈ nijenhuisSet affineComplex2Bimodule affineComplex2Cocycle 0) ∧
      ¬ (∀ y z : AffineComplex2,
          affineComplex2Bimodule.lact affineComplex2Elem (affineComplex2Cocycle y z) +
            affineComplex2Cocycle affineComplex2Elem
              ((0 : ℂ →ₗ[ℂ] AffineComplex2) (affineComplex2Cocycle y z)) =
            affineComplex2Cocycle affineComplex2Elem ⁅y, z⁆ +
              affineComplex2Cocycle y ⁅affineComplex2Elem, z⁆) := by
  have hK0 : IsTwistedRotaBaxterOp affineComplex2Bimodule affineComplex2Cocycle 0 := by
    intro _ _; simp
  have hNij : IsNijenhuisElem affineComplex2Bimodule affineComplex2Cocycle 0
      affineComplex2Elem := by
    rw [isNijenhuisElem_iff]
    refine ⟨fun _ ↦ by simp [inducedRact_apply],
      fun y z ↦ Prod.ext rfl (by change (0 : ℂ) * (1 * z.2 - 0 * z.1) -
        (1 * y.2 - 0 * y.1) * 0 = 0; ring),
      ⟨fun y _ ↦ by change (0 : ℂ) * 0 = y.1 * (0 * 0); ring,
       fun _ u ↦ by change (0 : ℂ) * (1 * u + 0 * 0) = 0; ring⟩,
      ⟨fun _ _ ↦ by change (0 : ℂ) * 0 = 0; ring, fun _ _ ↦ rfl⟩,
      ⟨fun y z ↦ by
         change (1 : ℂ) * (y.2 * z.1) + 0 * 0 = (1 * y.2 - 0 * y.1) * z.1 + y.2 * 0; ring,
       fun y _ ↦ by change (1 * y.2 - 0 * y.1) * (0 : ℂ) = 0; ring⟩⟩
  have hhom : ∀ t : ℂ,
      ∃ hφ : ∀ y z : AffineComplex2,
          linearPhi affineComplex2Elem t ⁅y, z⁆ =
            ⁅linearPhi affineComplex2Elem t y, linearPhi affineComplex2Elem t z⁆,
        IsTwistedRotaBaxterHom affineComplex2Bimodule affineComplex2Cocycle 0
          affineComplex2Bimodule affineComplex2Cocycle 0
          ⟨linearPhi affineComplex2Elem t, hφ⟩
          (linearPsi affineComplex2Bimodule affineComplex2Cocycle 0 affineComplex2Elem t) :=
    fun t ↦ ⟨hNij.linearPhi_map_lie t, by ext; simp, hNij.linearPsi_lact t,
      hNij.linearPsi_ract t, hNij.linearPsi_cocycle t⟩
  refine ⟨⟨finrank_affineComplex2, Module.finrank_self ℂ⟩, ⟨d2_affineComplex2Cocycle, hK0⟩, hhom,
    ⟨⟨generatesLinearDeformation_zero hK0, ⟨affineComplex2Elem, fun t ↦ ?_⟩⟩, hNij⟩, ?_⟩
  · obtain ⟨hφ, hhom_t⟩ := hhom t; exact ⟨hφ, by simpa using hhom_t⟩
  · intro hprinted
    have hval := hprinted ((0, 1) : AffineComplex2) ((1, 0) : AffineComplex2)
    change (1 : ℂ) * (1 * 1) + 0 * 0 = 0 * 0 + 1 * 0 at hval; norm_num at hval

end ComplexCounterexample

end Papers.arxiv_2102_09752
