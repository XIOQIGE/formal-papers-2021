module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanshu Chakraborty, S. Eswara Rao,
   "Partial classification of irreducible modules for loop-Witt algebras", arXiv:2105.03722v1,
   https://arxiv.org/abs/2105.03722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.Witt.WeightClassification
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Loop-Witt Semidirect Product Lie Algebra and Evaluation Tensor Field Modules

This module formalizes the foundational definitions of Section 2(5) and Section 3 (Definition 3.1
and equations (3.1)–(3.2)) of Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* `Papers.arxiv_2105_03722.LoopWitt`: the loop-Witt semidirect product Lie algebra
  $\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$ over a commutative ring $K$ and a commutative
  associative unital $K$-algebra $B$, with Lie bracket $[X \otimes b, Y \otimes b'] = [X, Y] \otimes
  (b b')$ and canonical Lie isomorphism `LoopWitt.equivExtendScalars` onto Mathlib's scalar
  extension `B ⊗[K] wittSemiDirect K n`.
* `Papers.arxiv_2105_03722.loopCartan`: the embedded Cartan subalgebra $H \otimes 1 \subset \tau$,
  together with `Papers.arxiv_2105_03722.loopCartanEquiv` over a field $K$ when `Nontrivial B`.
* `Papers.arxiv_2105_03722.IsAssociativeLoopWittModule`: compatibility of a $\tau$-module $V$
  with an associative unital $(A \otimes_K B)$-module structure.
* `Papers.arxiv_2105_03722.IsLoopWittWeightModule`: diagonalizability of the action of
  `loopCartan K n B` on $V$ (Definition 3.1).
* `Papers.arxiv_2105_03722.evalWittLieHom` and
  `Papers.arxiv_2105_03722.EvalLarssonTensorField`: evaluation Lie homomorphism
  $\tau \toₗ⁅K⁆ A \rtimes \mathrm{Der}_K(A)$ and evaluation $\tau$-module on Larsson's tensor
  field module $F^\alpha(M)$ along $\eta : B \toₐ[K] K$, together with its weight-space
  decomposition and irreducibility for $M = L(\mu)$.

## Source correspondence

* Section 2(5), lines 119–120: `LoopWitt`, `LoopWitt.monomial`, `LoopWitt.deriv`, `loopCartan`.
* Section 3, Definition (lines 136–138): `IsLoopWittWeightModule`.
* Section 3, lines 139–144: `EvalLarssonTensorField`, `EvalLarssonTensorField.deriv_lie_tmul`,
  `EvalLarssonTensorField.monomial_lie_tmul`, `EvalLarssonTensorField.isLoopWittWeightModule`,
  `EvalLarssonTensorField.finiteDimensional_weightSpace`, `EvalLarssonTensorField.isIrreducible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

section LoopWittLieAlgebra

variable (K : Type*) (n : ℕ) (B : Type*) [CommRing K] [CommRing B] [Algebra K B]

/-- The loop-Witt semidirect product Lie algebra $\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$,
wrapped over the canonical tensor product `wittSemiDirect K n ⊗[K] B`. -/
@[ext]
structure LoopWitt where
  /-- The underlying element of $(A \rtimes \mathrm{Der}_K(A)) \otimes_K B$. -/
  toTensor : wittSemiDirect K n ⊗[K] B

namespace LoopWitt

noncomputable section

variable {K n B}

/-- Zero element of `LoopWitt K n B`. -/
instance : Zero (LoopWitt K n B) where zero := ⟨0⟩
/-- Addition on `LoopWitt K n B`. -/
instance : Add (LoopWitt K n B) where add x y := ⟨x.toTensor + y.toTensor⟩
/-- Negation on `LoopWitt K n B`. -/
instance : Neg (LoopWitt K n B) where neg x := ⟨-x.toTensor⟩
/-- Subtraction on `LoopWitt K n B`. -/
instance : Sub (LoopWitt K n B) where sub x y := ⟨x.toTensor - y.toTensor⟩
/-- Natural-number scalar multiplication on `LoopWitt K n B`. -/
instance : SMul ℕ (LoopWitt K n B) where smul m x := ⟨m • x.toTensor⟩
/-- Integer scalar multiplication on `LoopWitt K n B`. -/
instance : SMul ℤ (LoopWitt K n B) where smul m x := ⟨m • x.toTensor⟩
/-- Base-ring scalar multiplication on `LoopWitt K n B`. -/
instance : SMul K (LoopWitt K n B) where smul c x := ⟨c • x.toTensor⟩

/-- Additive commutative group structure on `LoopWitt K n B`. -/
instance : AddCommGroup (LoopWitt K n B) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ m a := by ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' m a := by ext; exact SubNegMonoid.zsmul_succ' m a.toTensor
  zsmul_neg' m a := by ext; exact SubNegMonoid.zsmul_neg' m a.toTensor
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

/-- $K$-module structure on `LoopWitt K n B`. -/
instance : Module K (LoopWitt K n B) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul c d a := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c a b := by ext; exact smul_add _ _ _
  add_smul c d a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

@[simp] theorem toTensor_zero : (0 : LoopWitt K n B).toTensor = 0 := rfl
@[simp] theorem toTensor_add (x y : LoopWitt K n B) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl
@[simp] theorem toTensor_sub (x y : LoopWitt K n B) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl
@[simp] theorem toTensor_neg (x : LoopWitt K n B) : (-x).toTensor = -x.toTensor := rfl
@[simp] theorem toTensor_smul (c : K) (x : LoopWitt K n B) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- The canonical $K$-linear equivalence `LoopWitt K n B ≃ₗ[K] wittSemiDirect K n ⊗[K] B`. -/
def linearEquiv : LoopWitt K n B ≃ₗ[K] wittSemiDirect K n ⊗[K] B where
  toFun := toTensor
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : LoopWitt K n B) : linearEquiv x = x.toTensor := by rfl
@[simp] theorem linearEquiv_symm_apply (t : wittSemiDirect K n ⊗[K] B) :
    linearEquiv.symm t = ⟨t⟩ := by rfl

/-- Pure tensor $X \otimes b \in (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$. -/
def tmul (X : wittSemiDirect K n) (b : B) : LoopWitt K n B := ⟨X ⊗ₜ[K] b⟩

@[simp] theorem toTensor_tmul (X : wittSemiDirect K n) (b : B) :
    (tmul X b).toTensor = X ⊗ₜ[K] b := by rfl

theorem tmul_zero_left (b : B) : tmul (0 : wittSemiDirect K n) b = 0 := by
  ext; exact TensorProduct.zero_tmul _ _

@[simp] theorem tmul_zero_right (X : wittSemiDirect K n) : tmul X (0 : B) = 0 := by
  ext; exact TensorProduct.tmul_zero _ _

theorem tmul_add_left (X Y : wittSemiDirect K n) (b : B) :
    tmul (X + Y) b = tmul X b + tmul Y b := by
  ext; exact TensorProduct.add_tmul _ _ _

theorem tmul_add_right (X : wittSemiDirect K n) (b₁ b₂ : B) :
    tmul X (b₁ + b₂) = tmul X b₁ + tmul X b₂ := by
  ext; exact TensorProduct.tmul_add _ _ _

theorem tmul_sub_left (X Y : wittSemiDirect K n) (b : B) :
    tmul (X - Y) b = tmul X b - tmul Y b := by
  ext; exact TensorProduct.sub_tmul _ _ _

theorem tmul_sub_right (X : wittSemiDirect K n) (b₁ b₂ : B) :
    tmul X (b₁ - b₂) = tmul X b₁ - tmul X b₂ := by
  ext; exact TensorProduct.tmul_sub _ _ _

theorem tmul_neg_left (X : wittSemiDirect K n) (b : B) :
    tmul (-X) b = -tmul X b := by
  ext; exact TensorProduct.neg_tmul _ _

theorem tmul_neg_right (X : wittSemiDirect K n) (b : B) :
    tmul X (-b) = -tmul X b := by
  ext; exact TensorProduct.tmul_neg _ _

theorem tmul_smul_left (c : K) (X : wittSemiDirect K n) (b : B) :
    tmul (c • X) b = c • tmul X b := by
  ext; exact TensorProduct.smul_tmul' _ _ _

theorem tmul_smul_right (c : K) (X : wittSemiDirect K n) (b : B) :
    tmul X (c • b) = c • tmul X b := by
  ext; exact TensorProduct.tmul_smul _ _ _

/-- Induction principle on `LoopWitt K n B` via pure tensors `tmul X b`. -/
theorem induction_on {motive : LoopWitt K n B → Prop} (x : LoopWitt K n B)
    (zero : motive 0) (tmul : ∀ X b, motive (tmul X b))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  by_cases hx : x = 0
  · subst hx; exact zero
  · clear hx
    rcases x with ⟨t⟩
    induction t using TensorProduct.inductionOn with
    | tmul X b => exact tmul X b
    | add t₁ t₂ h₁ h₂ => exact add ⟨t₁⟩ ⟨t₂⟩ h₁ h₂

private theorem comm_comm (t : B ⊗[K] wittSemiDirect K n) :
    (TensorProduct.comm K (wittSemiDirect K n) B)
      ((TensorProduct.comm K B (wittSemiDirect K n)) t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul b X => simp
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- Lie ring structure on `LoopWitt K n B`, transported from Mathlib's scalar extension
`B ⊗[K] wittSemiDirect K n`. -/
instance : LieRing (LoopWitt K n B) where
  bracket x y :=
    ⟨(TensorProduct.comm K B (wittSemiDirect K n))
      ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
        (TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor⁆⟩
  add_lie x y z := by apply LoopWitt.ext; simp [add_lie]
  lie_add x y z := by apply LoopWitt.ext; simp [lie_add]
  lie_self x := by apply LoopWitt.ext; simp [lie_self]
  leibniz_lie x y z := by
    apply LoopWitt.ext
    change (TensorProduct.comm K B (wittSemiDirect K n))
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
          (TensorProduct.comm K (wittSemiDirect K n) B)
            ((TensorProduct.comm K B (wittSemiDirect K n))
              ⁅(TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor,
                (TensorProduct.comm K (wittSemiDirect K n) B) z.toTensor⁆)⁆ =
      (TensorProduct.comm K B (wittSemiDirect K n))
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B)
            ((TensorProduct.comm K B (wittSemiDirect K n))
              ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
                (TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor⁆),
          (TensorProduct.comm K (wittSemiDirect K n) B) z.toTensor⁆ +
      (TensorProduct.comm K B (wittSemiDirect K n))
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor,
          (TensorProduct.comm K (wittSemiDirect K n) B)
            ((TensorProduct.comm K B (wittSemiDirect K n))
              ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
                (TensorProduct.comm K (wittSemiDirect K n) B) z.toTensor⁆)⁆
    simp only [comm_comm]
    rw [leibniz_lie, map_add]

/-- $K$-Lie algebra structure on `LoopWitt K n B`. -/
instance : LieAlgebra K (LoopWitt K n B) where
  lie_smul c x y := by
    apply LoopWitt.ext
    change (TensorProduct.comm K B (wittSemiDirect K n))
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
          (TensorProduct.comm K (wittSemiDirect K n) B) (c • y.toTensor)⁆ =
      c • (TensorProduct.comm K B (wittSemiDirect K n))
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
          (TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor⁆
    rw [_root_.map_smul, lie_smul, _root_.map_smul]

/-- Canonical $K$-Lie algebra equivalence between `LoopWitt K n B` and Mathlib's scalar extension
`B ⊗[K] wittSemiDirect K n`. -/
def equivExtendScalars : LoopWitt K n B ≃ₗ⁅K⁆ (B ⊗[K] wittSemiDirect K n) :=
  { linearEquiv.trans (TensorProduct.comm K (wittSemiDirect K n) B) with
    map_lie' := fun {x y} ↦ by
      change (TensorProduct.comm K (wittSemiDirect K n) B)
          ((TensorProduct.comm K B (wittSemiDirect K n))
            ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
              (TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor⁆) =
        ⁅(TensorProduct.comm K (wittSemiDirect K n) B) x.toTensor,
          (TensorProduct.comm K (wittSemiDirect K n) B) y.toTensor⁆
      exact comm_comm _ }

@[simp] theorem equivExtendScalars_tmul (X : wittSemiDirect K n) (b : B) :
    equivExtendScalars (tmul X b) = b ⊗ₜ[K] X := by rfl

@[simp] theorem equivExtendScalars_symm_tmul (b : B) (X : wittSemiDirect K n) :
    equivExtendScalars.symm (b ⊗ₜ[K] X) = tmul X b := by rfl

@[simp] theorem lie_tmul (X Y : wittSemiDirect K n) (b b' : B) :
    ⁅tmul X b, tmul Y b'⁆ = tmul ⁅X, Y⁆ (b * b') := by
  apply LoopWitt.ext
  change (TensorProduct.comm K B (wittSemiDirect K n))
      ⁅(TensorProduct.comm K (wittSemiDirect K n) B) (X ⊗ₜ[K] b),
        (TensorProduct.comm K (wittSemiDirect K n) B) (Y ⊗ₜ[K] b')⁆ =
    ⁅X, Y⁆ ⊗ₜ[K] (b * b')
  rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul K B (wittSemiDirect K n) (wittSemiDirect K n),
    TensorProduct.comm_tmul]

/-- The loop-Witt monomial $t^r b = t^r \otimes b \in \tau$ (Section 2(5)). -/
def monomial (r : Fin n → ℤ) (b : B) : LoopWitt K n B :=
  tmul (wittMonomial r) b

/-- The loop-Witt derivation $D(u, r) b = D(u, r) \otimes b \in \tau$ (Section 2(5)). -/
def deriv (u : Fin n → K) (r : Fin n → ℤ) (b : B) : LoopWitt K n B :=
  tmul (wittSemiDirectDeriv u r) b

/-- The coordinate loop-Witt derivation $D^i(r) b = D^i(r) \otimes b \in \tau$. -/
def basisDeriv (i : Fin n) (r : Fin n → ℤ) (b : B) : LoopWitt K n B :=
  tmul (wittSemiDirectBasisDeriv i r) b

theorem monomial_def (r : Fin n → ℤ) (b : B) :
    monomial (K := K) r b = tmul (wittMonomial r) b := by rfl

theorem deriv_def (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv u r b = tmul (wittSemiDirectDeriv u r) b := by rfl

theorem basisDeriv_def (i : Fin n) (r : Fin n → ℤ) (b : B) :
    basisDeriv (K := K) i r b = tmul (wittSemiDirectBasisDeriv i r) b := by rfl

@[simp] theorem monomial_zero_right (r : Fin n → ℤ) :
    monomial (K := K) r (0 : B) = 0 := tmul_zero_right _

@[simp] theorem deriv_zero_left (r : Fin n → ℤ) (b : B) :
    deriv (0 : Fin n → K) r b = 0 := by
  rw [deriv_def, wittSemiDirectDeriv_zero_left, tmul_zero_left]

@[simp] theorem deriv_zero_right (u : Fin n → K) (r : Fin n → ℤ) :
    deriv u r (0 : B) = 0 := tmul_zero_right _

theorem deriv_add_left (u v : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv (u + v) r b = deriv u r b + deriv v r b := by
  rw [deriv_def, wittSemiDirectDeriv_add_left, tmul_add_left, deriv_def, deriv_def]

theorem deriv_neg_left (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv (-u) r b = -deriv u r b := by
  rw [deriv_def, wittSemiDirectDeriv_def, wittDeriv_neg_left, wittInr_neg, tmul_neg_left,
    ← wittSemiDirectDeriv_def, deriv_def]

theorem deriv_smul_left (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv (c • u) r b = c • deriv u r b := by
  rw [deriv_def, wittSemiDirectDeriv_smul_left, tmul_smul_left, deriv_def]

theorem deriv_add_right (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    deriv u r (b₁ + b₂) = deriv u r b₁ + deriv u r b₂ :=
  tmul_add_right _ _ _

theorem deriv_sub_right (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    deriv u r (b₁ - b₂) = deriv u r b₁ - deriv u r b₂ :=
  tmul_sub_right _ _ _

theorem deriv_smul_right (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv u r (c • b) = c • deriv u r b :=
  tmul_smul_right _ _ _

theorem deriv_eq_sum (u : Fin n → K) (r : Fin n → ℤ) (b : B) :
    deriv u r b = ∑ i : Fin n, u i • basisDeriv i r b := by
  rw [deriv_def, wittSemiDirectDeriv_eq_sum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, tmul_zero_left]
  | cons i F _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, tmul_add_left, tmul_smul_left, ih, basisDeriv_def]

@[simp] theorem lie_monomial (r s : Fin n → ℤ) (b b' : B) :
    ⁅monomial (K := K) r b, monomial (K := K) s b'⁆ = 0 := by
  rw [monomial_def, monomial_def, lie_tmul, wittMonomial_def, wittMonomial_def,
    lie_wittInl, tmul_zero_left]

@[simp] theorem lie_deriv_monomial (u : Fin n → K) (r s : Fin n → ℤ) (b b' : B) :
    ⁅deriv (K := K) u r b, monomial (K := K) s b'⁆ =
      (u ⬝ᵥ fun i ↦ (s i : K)) • monomial (K := K) (r + s) (b * b') := by
  rw [deriv_def, monomial_def, lie_tmul, lie_wittSemiDirectDeriv_wittMonomial,
    tmul_smul_left, monomial_def]

@[simp] theorem lie_monomial_deriv (s : Fin n → ℤ) (b' : B) (u : Fin n → K)
    (r : Fin n → ℤ) (b : B) :
    ⁅monomial (K := K) s b', deriv (K := K) u r b⁆ =
      -((u ⬝ᵥ fun i ↦ (s i : K)) • monomial (K := K) (r + s) (b * b')) := by
  rw [← lie_skew, lie_deriv_monomial]

@[simp] theorem lie_deriv (u v : Fin n → K) (r s : Fin n → ℤ) (b b' : B) :
    ⁅deriv (K := K) u r b, deriv (K := K) v s b'⁆ =
      deriv (K := K) ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
        (r + s) (b * b') := by
  rw [deriv_def, deriv_def, lie_tmul, lie_wittSemiDirectDeriv, deriv_def]

/-- Every central element $t^0 \otimes b$ lies in the Lie center $Z(\tau)$ (Section 3, line 150). -/
theorem monomial_zero_mem_center (b : B) :
    monomial (K := K) (0 : Fin n → ℤ) b ∈ LieAlgebra.center K (LoopWitt K n B) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  induction x using LoopWitt.induction_on with
  | zero => exact zero_lie _
  | add x₁ x₂ hx₁ hx₂ => rw [add_lie, hx₁, hx₂, add_zero]
  | tmul X b' =>
    have hcen : ⁅X, wittMonomial (K := K) (0 : Fin n → ℤ)⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n)
        (wittMonomial 0)).mp (wittMonomial_zero_mem_center (K := K) (n := n)) X
    rw [monomial_def, lie_tmul, hcen, tmul_zero_left]

end

end LoopWitt

end LoopWittLieAlgebra

section CartanAndModuleClasses

variable (K : Type*) (n : ℕ) (B : Type*) [CommRing K] [CommRing B] [Algebra K B]

/-- The canonical Lie algebra homomorphism embedding $H = K t^0 \oplus \mathfrak{h}$ into
$\tau = (A \rtimes \mathrm{Der}_K(A)) \otimes_K B$ via $h \mapsto h \otimes 1$ (Section 2(5)). -/
noncomputable def loopCartanLieHom : wittSemiDirectCartan K n →ₗ⁅K⁆ LoopWitt K n B where
  toFun h := LoopWitt.tmul h.1 1
  map_add' h₁ h₂ := LoopWitt.tmul_add_left h₁.1 h₂.1 1
  map_smul' c h := LoopWitt.tmul_smul_left c h.1 1
  map_lie' := by
    intro h₁ h₂
    rw [LoopWitt.lie_tmul, mul_one]
    rfl

@[simp] theorem loopCartanLieHom_apply (h : wittSemiDirectCartan K n) :
    loopCartanLieHom K n B h = LoopWitt.tmul h.1 1 := by rfl

/-- The Cartan subalgebra $H \otimes 1 \subset \tau$ (Section 2(5)). -/
noncomputable def loopCartan : LieSubalgebra K (LoopWitt K n B) :=
  (loopCartanLieHom K n B).range

/-- Embedding of `wittSemiDirectCartan K n` into `loopCartan K n B`. -/
noncomputable def toLoopCartan (h : wittSemiDirectCartan K n) : loopCartan K n B :=
  ⟨loopCartanLieHom K n B h, ⟨h, rfl⟩⟩

@[simp] theorem coe_toLoopCartan (h : wittSemiDirectCartan K n) :
    (toLoopCartan K n B h : LoopWitt K n B) = LoopWitt.tmul h.1 1 := by rfl

theorem mem_loopCartan_iff {x : LoopWitt K n B} :
    x ∈ loopCartan K n B ↔
      ∃ (c : K) (u : Fin n → K),
        c • LoopWitt.monomial 0 1 + LoopWitt.deriv u 0 1 = x := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp h.2
    refine ⟨c, u, ?_⟩
    change c • LoopWitt.monomial 0 1 + LoopWitt.deriv u 0 1 = LoopWitt.tmul h.1 1
    rw [← hcu, LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left]
    rfl
  · rintro ⟨c, u, rfl⟩
    refine ⟨⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0,
      mem_wittSemiDirectCartan_iff.mpr ⟨c, u, rfl⟩⟩, ?_⟩
    change LoopWitt.tmul (c • wittMonomial 0 + wittSemiDirectDeriv u 0) 1 = _
    rw [LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left]
    rfl

/-- Compatibility class for a $\tau$-module $V$ whose restriction to $A \otimes_K B$ arises from an
associative unital $(A \otimes_K B)$-module structure (Section 3, line 148). -/
class IsAssociativeLoopWittModule (V : Type*) [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V] : Prop where
  /-- The Lie action of $a \otimes b \in A \otimes_K B \subset \tau$ coincides with the
  associative action of $a \otimes_K b$. -/
  tmul_wittInl_lie (a : AddMonoidAlgebra K (Fin n → ℤ)) (b : B) (v : V) :
    ⁅LoopWitt.tmul (wittInl a) b, v⁆ = (a ⊗ₜ[K] b) • v

/-- Definition 3.1 (`arXiv:2105.03722v1`, Section 3): a $\tau$-module $V$ is a *weight module* if
the action of the Cartan subalgebra $H \otimes 1$ (`loopCartan K n B`) on $V$ is diagonalizable,
i.e., the Cartan weight spaces of $V$ are independent and span $V$ internally. -/
def IsLoopWittWeightModule (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V] : Prop :=
  iSupIndep (fun lam : Module.Dual K (loopCartan K n B) ↦
    (LieModule.weightSpace V lam).toSubmodule) ∧
  (⨆ lam : Module.Dual K (loopCartan K n B),
    (LieModule.weightSpace V lam).toSubmodule) = ⊤

theorem isLoopWittWeightModule_def (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V] :
    IsLoopWittWeightModule K n B V ↔
      iSupIndep (fun lam : Module.Dual K (loopCartan K n B) ↦
        (LieModule.weightSpace V lam).toSubmodule) ∧
      (⨆ lam : Module.Dual K (loopCartan K n B),
        (LieModule.weightSpace V lam).toSubmodule) = ⊤ :=
  Iff.rfl

@[simp] theorem isLoopWittWeightModule_iff_isInternal (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [DecidableEq (Module.Dual K (loopCartan K n B))] :
    IsLoopWittWeightModule K n B V ↔
      DirectSum.IsInternal
        (fun lam : Module.Dual K (loopCartan K n B) ↦ LieModule.weightSpace V lam) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).symm

end CartanAndModuleClasses

section CartanEquivField

variable (K : Type*) (n : ℕ) (B : Type*) [Field K] [CommRing B] [Algebra K B] [Nontrivial B]

/-- Over a field $K$, when $B$ is nontrivial, `loopCartanLieHom K n B` is injective. -/
theorem loopCartanLieHom_injective : Function.Injective (loopCartanLieHom K n B) := by
  intro h₁ h₂ hEq
  have hsub : (h₁.1 - h₂.1) ⊗ₜ[K] (1 : B) = 0 := by
    rw [TensorProduct.sub_tmul, sub_eq_zero]
    exact congrArg LoopWitt.toTensor hEq
  by_contra hne
  exact TauCeti.tmul_ne_zero (fun h ↦ hne (Subtype.ext (sub_eq_zero.mp h)))
    (one_ne_zero (α := B)) hsub

/-- Lie algebra isomorphism $H \simeq H \otimes 1 \subset \tau$ over a field $K$ for nontrivial
$B$. -/
noncomputable def loopCartanEquiv : wittSemiDirectCartan K n ≃ₗ⁅K⁆ loopCartan K n B :=
  LieEquiv.ofInjective (loopCartanLieHom K n B) (loopCartanLieHom_injective K n B)

@[simp] theorem loopCartanEquiv_apply (h : wittSemiDirectCartan K n) :
    loopCartanEquiv K n B h = toLoopCartan K n B h := by rfl

@[simp] theorem loopCartanEquiv_symm_toLoopCartan (h : wittSemiDirectCartan K n) :
    (loopCartanEquiv K n B).symm (toLoopCartan K n B h) = h :=
  (loopCartanEquiv K n B).symm_apply_apply h

/-- The Cartan weight $\lambda_\alpha \in (H \otimes 1)^*$ corresponding to $\alpha \in K^n$. -/
noncomputable def loopCartanWeight (α : Fin n → K) : Module.Dual K (loopCartan K n B) :=
  (wittCartanWeight K n α).comp (loopCartanEquiv K n B).symm.toLinearMap

@[simp] theorem loopCartanWeight_apply_toLoopCartan (α : Fin n → K)
    (h : wittSemiDirectCartan K n) :
    loopCartanWeight K n B α (toLoopCartan K n B h) = wittCartanWeight K n α h := by
  simp [loopCartanWeight]

theorem loopCartanWeight_injective : Function.Injective (loopCartanWeight K n B) := by
  intro α β hEq
  apply wittCartanWeight_injective K n
  ext h
  have h1 := LinearMap.congr_fun hEq (toLoopCartan K n B h)
  simpa using h1

end CartanEquivField

section EvaluationModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation Lie algebra homomorphism $\mathrm{ev}_\eta : (A \rtimes \mathrm{Der}_K(A)) \otimes_K
B \toₗ⁅K⁆ A \rtimes \mathrm{Der}_K(A)$ sending $X \otimes b \mapsto \eta(b) X$ along a $K$-algebra
homomorphism $\eta : B \toₐ[K] K$ (Section 3, Remark 3.7). -/
noncomputable def evalWittLieHom {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B] (η : B →ₐ[K] K) :
    LoopWitt K n B →ₗ⁅K⁆ wittSemiDirect K n :=
  let f : LoopWitt K n B →ₗ[K] wittSemiDirect K n :=
    (TensorProduct.rid K (wittSemiDirect K n)).toLinearMap ∘ₗ
      LinearMap.lTensor (wittSemiDirect K n) η.toLinearMap ∘ₗ
      LoopWitt.linearEquiv.toLinearMap
  { f with
    map_lie' := fun {x y} ↦ by
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      induction x using LoopWitt.induction_on with
      | zero => rw [zero_lie, map_zero, zero_lie]
      | add x₁ x₂ hx₁ hx₂ => rw [add_lie, map_add, map_add, hx₁, hx₂, add_lie]
      | tmul X b =>
        induction y using LoopWitt.induction_on with
        | zero => rw [lie_zero, map_zero, lie_zero]
        | add y₁ y₂ hy₁ hy₂ => rw [lie_add, map_add, map_add, hy₁, hy₂, lie_add]
        | tmul Y b' =>
          rw [LoopWitt.lie_tmul]
          have htm : ∀ Z c, f (LoopWitt.tmul Z c) = η c • Z := fun Z c ↦ by
            dsimp [f]
            exact TensorProduct.rid_tmul (R := K) Z (η c)
          rw [htm, htm, htm, map_mul, smul_lie, lie_smul, smul_smul, mul_comm] }

@[simp] theorem evalWittLieHom_tmul {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B] (η : B →ₐ[K] K)
    (X : wittSemiDirect K n) (b : B) :
    evalWittLieHom η (LoopWitt.tmul X b) = η b • X := by
  change (TensorProduct.rid K (wittSemiDirect K n)) (X ⊗ₜ[K] η b) = η b • X
  exact TensorProduct.rid_tmul (R := K) X (η b)

/-- Evaluation $K$-algebra homomorphism $A \otimes_K B \toₐ[K] A$ sending $a \otimes b \mapsto
\eta(b) a$. -/
noncomputable def evalLaurentAlgHom {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B] (η : B →ₐ[K] K) :
    AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  Algebra.TensorProduct.lift (AlgHom.id K _)
    ((Algebra.ofId K (AddMonoidAlgebra K (Fin n → ℤ))).comp η)
    (fun a _ ↦ Commute.all a _)

@[simp] theorem evalLaurentAlgHom_tmul {K : Type*} {n : ℕ} {B : Type*}
    [CommRing K] [CommRing B] [Algebra K B] (η : B →ₐ[K] K)
    (a : AddMonoidAlgebra K (Fin n → ℤ)) (b : B) :
    evalLaurentAlgHom η (a ⊗ₜ[K] b) = η b • a := by
  dsimp [evalLaurentAlgHom]
  erw [Algebra.TensorProduct.lift_tmul]
  rw [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, mul_comm, ← Algebra.smul_def]

/-- Evaluation $\tau$-module $F^\alpha(M, \eta)$ obtained by pulling back Larsson's tensor field
module `LarssonTensorField K n M α` along `evalWittLieHom η` (Section 3, lines 139–144). -/
@[ext]
structure EvalLarssonTensorField (K : Type*) (n : ℕ) (B : Type*) (M : Type*)
    [CommRing K] [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    (α : Fin n → K) (η : B →ₐ[K] K) where
  /-- The underlying element of `LarssonTensorField K n M α`. -/
  toLarsson : LarssonTensorField K n M α

namespace EvalLarssonTensorField

noncomputable section

section BasicInstances

variable {K : Type*} {n : ℕ} {B : Type*} {M : Type*}
  [CommRing K] [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  {α : Fin n → K} {η : B →ₐ[K] K}

instance : Zero (EvalLarssonTensorField K n B M α η) where zero := ⟨0⟩
instance : Add (EvalLarssonTensorField K n B M α η) where
  add x y := ⟨x.toLarsson + y.toLarsson⟩
instance : Neg (EvalLarssonTensorField K n B M α η) where neg x := ⟨-x.toLarsson⟩
instance : Sub (EvalLarssonTensorField K n B M α η) where
  sub x y := ⟨x.toLarsson - y.toLarsson⟩
instance : SMul ℕ (EvalLarssonTensorField K n B M α η) where smul c x := ⟨c • x.toLarsson⟩
instance : SMul ℤ (EvalLarssonTensorField K n B M α η) where smul c x := ⟨c • x.toLarsson⟩
instance : SMul K (EvalLarssonTensorField K n B M α η) where smul c x := ⟨c • x.toLarsson⟩

instance : AddCommGroup (EvalLarssonTensorField K n B M α η) where
  add_assoc a b c := EvalLarssonTensorField.ext (add_assoc a.toLarsson b.toLarsson c.toLarsson)
  zero_add a := EvalLarssonTensorField.ext (zero_add a.toLarsson)
  add_zero a := EvalLarssonTensorField.ext (add_zero a.toLarsson)
  nsmul := (· • ·)
  nsmul_zero a := EvalLarssonTensorField.ext (zero_nsmul a.toLarsson)
  nsmul_succ c a := EvalLarssonTensorField.ext (succ_nsmul a.toLarsson c)
  zsmul := (· • ·)
  zsmul_zero' a := EvalLarssonTensorField.ext (zero_zsmul a.toLarsson)
  zsmul_succ' c a := EvalLarssonTensorField.ext (SubNegMonoid.zsmul_succ' c a.toLarsson)
  zsmul_neg' c a := EvalLarssonTensorField.ext (SubNegMonoid.zsmul_neg' c a.toLarsson)
  neg_add_cancel a := EvalLarssonTensorField.ext (neg_add_cancel a.toLarsson)
  add_comm a b := EvalLarssonTensorField.ext (add_comm a.toLarsson b.toLarsson)
  sub_eq_add_neg a b := EvalLarssonTensorField.ext (sub_eq_add_neg a.toLarsson b.toLarsson)

instance : Module K (EvalLarssonTensorField K n B M α η) where
  one_smul a := EvalLarssonTensorField.ext (one_smul K a.toLarsson)
  mul_smul c d a := EvalLarssonTensorField.ext (mul_smul c d a.toLarsson)
  smul_zero c := EvalLarssonTensorField.ext (smul_zero c)
  smul_add c a b := EvalLarssonTensorField.ext (smul_add c a.toLarsson b.toLarsson)
  add_smul c d a := EvalLarssonTensorField.ext (add_smul c d a.toLarsson)
  zero_smul a := EvalLarssonTensorField.ext (zero_smul K a.toLarsson)

@[simp] theorem toLarsson_zero : (0 : EvalLarssonTensorField K n B M α η).toLarsson = 0 := by rfl
@[simp] theorem toLarsson_add (x y : EvalLarssonTensorField K n B M α η) :
    (x + y).toLarsson = x.toLarsson + y.toLarsson := by rfl
@[simp] theorem toLarsson_sub (x y : EvalLarssonTensorField K n B M α η) :
    (x - y).toLarsson = x.toLarsson - y.toLarsson := by rfl
@[simp] theorem toLarsson_neg (x : EvalLarssonTensorField K n B M α η) :
    (-x).toLarsson = -x.toLarsson := by rfl
@[simp] theorem toLarsson_smul (c : K) (x : EvalLarssonTensorField K n B M α η) :
    (c • x).toLarsson = c • x.toLarsson := by rfl

/-- Canonical $K$-linear equivalence `LarssonTensorField K n M α ≃ₗ[K] EvalLarssonTensorField K
n B M α η`. -/
def linearEquiv :
    LarssonTensorField K n M α ≃ₗ[K] EvalLarssonTensorField K n B M α η where
  toFun v := ⟨v⟩
  invFun v := v.toLarsson
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (v : LarssonTensorField K n M α) :
    (linearEquiv (B := B) (η := η) v).toLarsson = v := by rfl

@[simp] theorem linearEquiv_symm_apply (v : EvalLarssonTensorField K n B M α η) :
    linearEquiv.symm v = v.toLarsson := by rfl

/-- Elementary tensor $v \otimes f$ inside `EvalLarssonTensorField K n B M α η`. -/
def tmul (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    EvalLarssonTensorField K n B M α η :=
  ⟨LarssonTensorField.tmul v f⟩

@[simp] theorem toLarsson_tmul (v : M) (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    (tmul (B := B) (α := α) (η := η) v f).toLarsson = LarssonTensorField.tmul v f := by rfl

/-- Associative $(A \otimes_K B)$-module structure on `EvalLarssonTensorField K n B M α η` pulled
back along `evalLaurentAlgHom η`. -/
instance :
    Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) (EvalLarssonTensorField K n B M α η) where
  smul r x := ⟨evalLaurentAlgHom η r • x.toLarsson⟩
  one_smul x := by
    apply EvalLarssonTensorField.ext
    change evalLaurentAlgHom η 1 • x.toLarsson = x.toLarsson
    rw [map_one, one_smul]
  mul_smul r s x := by
    apply EvalLarssonTensorField.ext
    change evalLaurentAlgHom η (r * s) • x.toLarsson =
      evalLaurentAlgHom η r • (evalLaurentAlgHom η s • x.toLarsson)
    rw [map_mul, mul_smul]
  smul_zero r := by apply EvalLarssonTensorField.ext; exact smul_zero _
  smul_add r x y := by apply EvalLarssonTensorField.ext; exact smul_add _ _ _
  add_smul r s x := by
    apply EvalLarssonTensorField.ext
    change evalLaurentAlgHom η (r + s) • x.toLarsson =
      evalLaurentAlgHom η r • x.toLarsson + evalLaurentAlgHom η s • x.toLarsson
    rw [map_add, add_smul]
  zero_smul x := by
    apply EvalLarssonTensorField.ext
    change evalLaurentAlgHom η 0 • x.toLarsson = 0
    rw [map_zero, zero_smul]

instance :
    IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B)
      (EvalLarssonTensorField K n B M α η) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    apply EvalLarssonTensorField.ext
    change evalLaurentAlgHom η (algebraMap K _ c) • x.toLarsson = c • x.toLarsson
    rw [AlgHom.commutes, algebraMap_smul]

end BasicInstances

section LieAction

variable {K : Type*} {n : ℕ} {B : Type*} {M : Type*}
  [CommRing K] [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
  {α : Fin n → K} {η : B →ₐ[K] K}

instance : LieRingModule (LoopWitt K n B) (EvalLarssonTensorField K n B M α η) where
  bracket x v := ⟨⁅evalWittLieHom η x, v.toLarsson⁆⟩
  add_lie x y v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η (x + y), v.toLarsson⁆ =
      ⁅evalWittLieHom η x, v.toLarsson⁆ + ⁅evalWittLieHom η y, v.toLarsson⁆
    rw [map_add, add_lie]
  lie_add x u v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η x, u.toLarsson + v.toLarsson⁆ =
      ⁅evalWittLieHom η x, u.toLarsson⁆ + ⁅evalWittLieHom η x, v.toLarsson⁆
    rw [lie_add]
  leibniz_lie x y v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η x, ⁅evalWittLieHom η y, v.toLarsson⁆⁆ =
      ⁅evalWittLieHom η ⁅x, y⁆, v.toLarsson⁆ +
        ⁅evalWittLieHom η y, ⁅evalWittLieHom η x, v.toLarsson⁆⁆
    rw [LieHom.map_lie, leibniz_lie]

instance : LieModule K (LoopWitt K n B) (EvalLarssonTensorField K n B M α η) where
  smul_lie c x v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η (c • x), v.toLarsson⁆ = c • ⁅evalWittLieHom η x, v.toLarsson⁆
    rw [_root_.map_smul, smul_lie]
  lie_smul c x v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η x, c • v.toLarsson⁆ = c • ⁅evalWittLieHom η x, v.toLarsson⁆
    rw [lie_smul]

instance : IsAssociativeLoopWittModule K n B (EvalLarssonTensorField K n B M α η) where
  tmul_wittInl_lie a b v := by
    apply EvalLarssonTensorField.ext
    change ⁅evalWittLieHom η (LoopWitt.tmul (wittInl a) b), v.toLarsson⁆ =
      (evalLaurentAlgHom η (a ⊗ₜ[K] b)) • v.toLarsson
    rw [evalWittLieHom_tmul, evalLaurentAlgHom_tmul, smul_lie,
      IsAssociativeWittSemiDirectModule.wittInl_lie, smul_assoc]

@[simp] theorem tmul_lie_apply (X : wittSemiDirect K n) (b : B)
    (v : EvalLarssonTensorField K n B M α η) :
    ⁅LoopWitt.tmul X b, v⁆ = η b • linearEquiv ⁅X, v.toLarsson⁆ := by
  apply EvalLarssonTensorField.ext
  change ⁅evalWittLieHom η (LoopWitt.tmul X b), v.toLarsson⁆ = η b • ⁅X, v.toLarsson⁆
  rw [evalWittLieHom_tmul, smul_lie]

/-- Explicit action of $t^r b$ on $v \otimes t^m$ in `EvalLarssonTensorField K n B M α η`
(Section 3, line 142). -/
@[simp] theorem monomial_lie_tmul (r m : Fin n → ℤ) (b : B) (v : M) :
    ⁅LoopWitt.monomial (K := K) r b,
        tmul (B := B) (α := α) (η := η) v (AddMonoidAlgebra.single m 1)⁆ =
      η b • tmul (B := B) (α := α) (η := η) v (AddMonoidAlgebra.single (m + r) 1) := by
  change ⁅LoopWitt.tmul (wittMonomial r) b, tmul v (AddMonoidAlgebra.single m 1)⁆ = _
  rw [tmul_lie_apply, toLarsson_tmul, LarssonTensorField.wittMonomial_lie_tmul]
  rfl

/-- Explicit action of $D(u, r) b$ on $v \otimes t^m$ in `EvalLarssonTensorField K n B M α η`
(Section 3, line 141). -/
theorem deriv_lie_tmul (u : Fin n → K) (r m : Fin n → ℤ) (b : B) (v : M) :
    ⁅LoopWitt.deriv u r b, tmul (B := B) (α := α) (η := η) v (AddMonoidAlgebra.single m 1)⁆ =
      η b •
        ((u ⬝ᵥ fun i ↦ (m i : K) + α i) •
            tmul (B := B) (α := α) (η := η) v (AddMonoidAlgebra.single (m + r) 1) +
          ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) •
            tmul (B := B) (α := α) (η := η) ⁅Matrix.single j i (1 : K), v⁆
              (AddMonoidAlgebra.single (m + r) 1)) := by
  change ⁅LoopWitt.tmul (wittSemiDirectDeriv u r) b, tmul v (AddMonoidAlgebra.single m 1)⁆ = _
  rw [tmul_lie_apply, toLarsson_tmul, LarssonTensorField.wittSemiDirectDeriv_lie_tmul]
  congr 1
  rw [_root_.map_add, _root_.map_smul, _root_.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.map_smul]
  rfl

end LieAction

section WeightAndIrreducibility

variable {K : Type*} {n : ℕ} {B : Type*} {M : Type*} {α : Fin n → K}
  [Field K] [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]

/-- Transport of Cartan weight spaces from `LarssonTensorField K n M α` to
`EvalLarssonTensorField K n B M α η`. -/
noncomputable def weightSpaceEquiv [Nontrivial B] (η : B →ₐ[K] K)
    (lam : Module.Dual K (loopCartan K n B)) :
    LieModule.weightSpace (LarssonTensorField K n M α)
        ((loopCartanEquiv K n B).symm.toLinearEquiv.dualMap.symm lam) ≃ₗ[K]
      LieModule.weightSpace (EvalLarssonTensorField K n B M α η) lam where
  toFun v := ⟨linearEquiv (v : LarssonTensorField K n M α), by
    rw [LieModule.mem_weightSpace]
    intro h
    obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
    subst hh₀
    have hv := (LieModule.mem_weightSpace _ (v : LarssonTensorField K n M α)).mp v.2 h₀
    rw [LieSubalgebra.coe_bracket_of_module] at hv ⊢
    change ⁅((loopCartanEquiv K n B h₀ : loopCartan K n B) : LoopWitt K n B),
        linearEquiv (v : LarssonTensorField K n M α)⁆ =
      lam (loopCartanEquiv K n B h₀) • linearEquiv (v : LarssonTensorField K n M α)
    rw [loopCartanEquiv_apply, coe_toLoopCartan, tmul_lie_apply, map_one, one_smul,
      linearEquiv_apply, hv]
    simp only [LinearEquiv.dualMap]
    rfl⟩
  invFun v := ⟨(v : EvalLarssonTensorField K n B M α η).toLarsson, by
    rw [LieModule.mem_weightSpace]
    intro h₀
    have hv := (LieModule.mem_weightSpace lam
      (v : EvalLarssonTensorField K n B M α η)).mp v.2 (toLoopCartan K n B h₀)
    rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan, tmul_lie_apply,
      map_one, one_smul] at hv
    have hv' := congrArg linearEquiv.symm hv
    simp only [LinearEquiv.symm_apply_apply, _root_.map_smul, linearEquiv_symm_apply] at hv'
    rw [LieSubalgebra.coe_bracket_of_module, hv']
    rfl⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- `EvalLarssonTensorField K n B M α η` is a weight module for `loopCartan K n B`
(Section 3, line 144). -/
theorem isLoopWittWeightModule (η : B →ₐ[K] K) :
    IsLoopWittWeightModule K n B (EvalLarssonTensorField K n B M α η) := by
  classical
  have _ : Nontrivial B := RingHom.domain_nontrivial η.toRingHom
  let eDual : Module.Dual K (wittSemiDirectCartan K n) ≃ₗ[K] Module.Dual K (loopCartan K n B) :=
    (loopCartanEquiv K n B).symm.toLinearEquiv.dualMap
  have hmap : ∀ lam : Module.Dual K (loopCartan K n B),
      (LieModule.weightSpace (EvalLarssonTensorField K n B M α η) lam).toSubmodule =
        ((LieModule.weightSpace (LarssonTensorField K n M α)
          (eDual.symm lam)).toSubmodule).map
            (linearEquiv (B := B) (η := η)).toLinearMap := fun lam ↦ by
    ext x
    simp only [LieSubmodule.mem_toSubmodule, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hx
      dsimp only [eDual]
      exact ⟨((weightSpaceEquiv η lam).symm ⟨x, hx⟩ : LarssonTensorField K n M α),
        ((weightSpaceEquiv η lam).symm ⟨x, hx⟩).2, by apply EvalLarssonTensorField.ext; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ((weightSpaceEquiv η lam) ⟨y, hy⟩).2
  have hdir := LarssonTensorField.isInternal_weightSpace (K := K) (n := n) (M := M) (α := α)
  change DirectSum.IsInternal
    (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦
      (LieModule.weightSpace (LarssonTensorField K n M α) lam).toSubmodule) at hdir
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hdir
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro lam
    rw [hmap lam, Submodule.disjoint_def]
    intro x hx hx_sup
    rcases hx with ⟨y, hy, rfl⟩
    have hy_sup : y ∈ ⨆ (μ : Module.Dual K (wittSemiDirectCartan K n))
        (_ : μ ≠ eDual.symm lam),
        (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule := by
      have hsub : ⨆ (ν : Module.Dual K (loopCartan K n B)) (_ : ν ≠ lam),
          (LieModule.weightSpace (EvalLarssonTensorField K n B M α η) ν).toSubmodule ≤
          Submodule.map (linearEquiv (B := B) (η := η)).toLinearMap
            (⨆ (μ : Module.Dual K (wittSemiDirectCartan K n)) (_ : μ ≠ eDual.symm lam),
              (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule) := by
        refine iSup₂_le fun ν hν ↦ ?_
        rw [hmap ν]
        refine Submodule.map_mono (le_iSup₂_of_le (eDual.symm ν)
          (fun h ↦ hν (eDual.symm.injective h)) le_rfl)
      obtain ⟨z, hz, hzx⟩ := hsub hx_sup
      have hzy : z = y := linearEquiv.injective hzx
      rwa [← hzy]
    have hy0 := (Submodule.disjoint_def.mp (iSupIndep_def.mp hdir.1 (eDual.symm lam))) y hy hy_sup
    rw [hy0, _root_.map_zero]
  · rw [eq_top_iff]
    intro x _
    have hx_mem : x.toLarsson ∈ ⨆ μ : Module.Dual K (wittSemiDirectCartan K n),
        (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule := by
      rw [hdir.2]; exact Submodule.mem_top
    have hle : Submodule.map (linearEquiv (B := B) (η := η)).toLinearMap
        (⨆ μ : Module.Dual K (wittSemiDirectCartan K n),
          (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule) ≤
        ⨆ lam : Module.Dual K (loopCartan K n B),
          (LieModule.weightSpace (EvalLarssonTensorField K n B M α η) lam).toSubmodule := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun μ ↦ ?_
      refine le_trans ?_ (Submodule.comap_mono (le_iSup _ (eDual μ)))
      intro y hy
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, hmap (eDual μ)]
      exact ⟨y, by simpa using hy, rfl⟩
    exact hle ⟨x.toLarsson, hx_mem, by apply EvalLarssonTensorField.ext; rfl⟩

/-- Every `loopCartan K n B`-weight space of `EvalLarssonTensorField K n B M α η` is
finite-dimensional whenever `FiniteDimensional K M` (Section 3, line 144). -/
theorem finiteDimensional_weightSpace [CharZero K] [FiniteDimensional K M] (η : B →ₐ[K] K)
    (lam : Module.Dual K (loopCartan K n B)) :
    FiniteDimensional K
      (LieModule.weightSpace (EvalLarssonTensorField K n B M α η) lam) := by
  classical
  have _ : Nontrivial B := RingHom.domain_nontrivial η.toRingHom
  let χ := (loopCartanEquiv K n B).symm.toLinearEquiv.dualMap.symm lam
  suffices hfin : FiniteDimensional K (LieModule.weightSpace (LarssonTensorField K n M α) χ) from
    (weightSpaceEquiv η lam).finiteDimensional
  by_cases hmem : ∃ m : Fin n → ℤ, χ = wittCartanWeight K n (α + fun i ↦ (m i : K))
  · rcases hmem with ⟨m, hm⟩
    rw [hm]
    infer_instance
  · have hbot : LieModule.weightSpace (LarssonTensorField K n M α) χ = ⊥ := by
      have hdir := LarssonTensorField.isInternal_weightSpace (K := K) (n := n) (M := M) (α := α)
      change DirectSum.IsInternal
        (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦
          (LieModule.weightSpace (LarssonTensorField K n M α) lam).toSubmodule) at hdir
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hdir
      have hspan : ∀ x : LarssonTensorField K n M α,
          x ∈ ⨆ m : Fin n → ℤ,
            (LieModule.weightSpace (LarssonTensorField K n M α)
              (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule := fun x ↦ by
        rcases x with ⟨ten⟩
        induction ten using TensorProduct.inductionOn with
        | tmul v f =>
          induction f using AddMonoidAlgebra.induction_linear with
          | zero =>
            have hz : (⟨v ⊗ₜ[K] (0 : AddMonoidAlgebra K (Fin n → ℤ))⟩ :
                LarssonTensorField K n M α) = 0 := by ext; simp
            rw [hz]; exact Submodule.zero_mem _
          | add f₁ f₂ hf₁ hf₂ =>
            have ha : (⟨v ⊗ₜ[K] (f₁ + f₂)⟩ : LarssonTensorField K n M α) =
                ⟨v ⊗ₜ[K] f₁⟩ + ⟨v ⊗ₜ[K] f₂⟩ := by ext; exact TensorProduct.tmul_add _ _ _
            rw [ha]; exact Submodule.add_mem _ hf₁ hf₂
          | single m c =>
            have hs : (⟨v ⊗ₜ[K] AddMonoidAlgebra.single m c⟩ : LarssonTensorField K n M α) =
                c • LarssonTensorField.tmul (α := α) v (AddMonoidAlgebra.single m 1) := by
              ext; rw [LarssonTensorField.toTensor_smul, LarssonTensorField.toTensor_tmul,
                ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hs]
            exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem m
              (LarssonTensorField.tmul_mem_weightSpace v m))
        | add a b ha hb => exact Submodule.add_mem _ ha hb
      rw [eq_bot_iff]
      intro x hx
      have hle : (⨆ m : Fin n → ℤ,
            (LieModule.weightSpace (LarssonTensorField K n M α)
              (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule) ≤
          ⨆ (μ : Module.Dual K (wittSemiDirectCartan K n)) (_ : μ ≠ χ),
            (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule :=
        iSup_le fun m ↦ le_iSup₂_of_le (wittCartanWeight K n (α + fun i ↦ (m i : K)))
          (fun heq ↦ hmem ⟨m, heq.symm⟩) le_rfl
      have hx_rest : x ∈ ⨆ (μ : Module.Dual K (wittSemiDirectCartan K n)) (_ : μ ≠ χ),
          (LieModule.weightSpace (LarssonTensorField K n M α) μ).toSubmodule :=
        hle (hspan x)
      exact (Submodule.disjoint_def.mp (iSupIndep_def.mp hdir.1 χ)) x hx hx_rest
    rw [hbot]
    infer_instance

/-- `EvalLarssonTensorField K n B M α η` has a nontrivial `loopCartan K n B`-weight space
whenever `M` is nontrivial. -/
theorem exists_nontrivial_weightSpace [CharZero K] [Nontrivial M] (η : B →ₐ[K] K) :
    ∃ lam : Module.Dual K (loopCartan K n B),
      Nontrivial (LieModule.weightSpace (EvalLarssonTensorField K n B M α η) lam) := by
  have _ : Nontrivial B := RingHom.domain_nontrivial η.toRingHom
  refine ⟨loopCartanWeight K n B α, ?_⟩
  have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
  have _ : Nontrivial (LieModule.weightSpace (LarssonTensorField K n M α)
      (wittCartanWeight K n α)) := by
    have e := LarssonTensorField.weightSpaceEquiv (K := K) (n := n) (M := M) (α := α) 0
    rw [h0] at e
    exact e.symm.toEquiv.nontrivial
  have hlam : ((loopCartanEquiv K n B).symm.toLinearEquiv.dualMap.symm
      (loopCartanWeight K n B α)) = wittCartanWeight K n α := by
    ext h₀
    change loopCartanWeight K n B α (loopCartanEquiv K n B h₀) = wittCartanWeight K n α h₀
    simp
  have e := weightSpaceEquiv (K := K) (n := n) (B := B) (M := M) (α := α) η
    (loopCartanWeight K n B α)
  rw [hlam] at e
  exact e.symm.toEquiv.nontrivial

/-- Irreducibility of `EvalLarssonTensorField K n B M α η` whenever `M` is an irreducible
$\mathfrak{gl}_n(K)$-module (Section 3, line 144). -/
theorem isIrreducible_of_isIrreducible [CharZero K] (η : B →ₐ[K] K)
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M] :
    LieModule.IsIrreducible K (LoopWitt K n B) (EvalLarssonTensorField K n B M α η) := by
  have _ : LieModule.IsIrreducible K (wittSemiDirect K n) (LarssonTensorField K n M α) :=
    LarssonTensorField.isIrreducible_larssonTensorField
  have _ : Nontrivial (LarssonTensorField K n M α) :=
    LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K n) _
  refine
    { exists_pair_ne := by
        obtain ⟨u, v, huv⟩ := exists_pair_ne (LarssonTensorField K n M α)
        refine ⟨⊥, ⊤, fun h ↦ huv ?_⟩
        have hm : linearEquiv (B := B) (η := η) (u - v) ∈
            (⊥ : LieSubmodule K (LoopWitt K n B) (EvalLarssonTensorField K n B M α η)) := by
          rw [h]; trivial
        rw [LieSubmodule.mem_bot] at hm
        exact sub_eq_zero.mp (linearEquiv.injective (hm.trans (_root_.map_zero _).symm))
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N₀ : LieSubmodule K (wittSemiDirect K n) (LarssonTensorField K n M α) :=
    { toSubmodule := N.toSubmodule.comap (linearEquiv (B := B) (η := η)).toLinearMap
      lie_mem := fun {X w} hw ↦ by
        change linearEquiv ⁅X, w⁆ ∈ N
        have hact : ⁅LoopWitt.tmul X (1 : B), linearEquiv (B := B) (η := η) w⁆ =
            linearEquiv (B := B) (η := η) ⁅X, w⁆ := by
          rw [tmul_lie_apply, map_one, one_smul]; rfl
        rw [← hact]
        exact N.lie_mem hw }
  rcases IsSimpleOrder.eq_bot_or_eq_top N₀ with hbot | htop
  · left
    ext x
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hx
      have hx' : x.toLarsson ∈ N₀ := by
        change linearEquiv (B := B) (η := η) x.toLarsson ∈ N
        exact hx
      rw [hbot, LieSubmodule.mem_bot] at hx'
      exact EvalLarssonTensorField.ext hx'
    · rintro rfl; exact N.zero_mem
  · right
    ext x
    simp only [LieSubmodule.mem_top, iff_true]
    have hx' : x.toLarsson ∈ N₀ := by rw [htop]; trivial
    exact hx'

/-- Irreducibility of `EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α η` for any
dominant integral weight $\mu \in K^n$ (Section 3, line 144). -/
theorem isIrreducible [CharZero K] {μ : Fin n → K} (η : B →ₐ[K] K)
    (hμ : TauCeti.IsGlDominantIntegral μ) :
    LieModule.IsIrreducible K (LoopWitt K n B)
      (EvalLarssonTensorField K n B (TauCeti.glIrreducible n μ) α η) := by
  have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (TauCeti.glIrreducible n μ) :=
    TauCeti.isIrreducible_glIrreducible hμ
  exact isIrreducible_of_isIrreducible η

end WeightAndIrreducibility

end

end EvalLarssonTensorField

end EvaluationModule

end Papers.arxiv_2105_03722
