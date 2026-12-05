module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy Bardakov, Mahender Singh, "A Wells
   type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation",
   arXiv:2102.12709, https://arxiv.org/abs/2102.12709. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12709.Cohomology
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel

/-!
# Automorphism Action on Linear Cycle Set Cohomology and Semidirect Action

Formalization of Section 3 (Proposition 3.1, Corollary 3.2, and Corollary 3.3), the Wells map
$\Theta_{[f, g]}$ of Section 4, and Proposition 5.1 of Bardakov--Singh, *A Wells type exact
sequence for non-degenerate unitary solutions of the Yang--Baxter equation*.

## Main declarations

- `Papers.arxiv_2102_12709.AddGroupAut`: the multiplicative group
  $\mathbf{Aut}(A) = \mathrm{Multiplicative}(\mathrm{AddAut}\, A)$ of additive automorphisms of an
  abelian group $A$.
- `Papers.arxiv_2102_12709.actZ2NF`, `Papers.arxiv_2102_12709.actZ2NG`,
  `Papers.arxiv_2102_12709.actZ2N`, `Papers.arxiv_2102_12709.instDistribMulActionZ2N`,
  `Papers.arxiv_2102_12709.actZ2N_mem_B2N`: action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$
  on normalized 2-cocycles $\mathrm{Z}_N^2(X; A)$ preserving $\mathrm{B}_N^2(X; A)$.
- `Papers.arxiv_2102_12709.instDistribMulActionH2N`,
  `Papers.arxiv_2102_12709.autProdActionH2N`,
  `Papers.arxiv_2102_12709.h2nMulAutHom`: Proposition 3.1 action of
  $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ by automorphisms on $\mathrm{H}_N^2(X; A)$.
- `Papers.arxiv_2102_12709.card_stabilizer_mul_card_h2n_ge`,
  `Papers.arxiv_2102_12709.card_h2n_ge_div_card_stabilizer`: Corollary 3.2 orbit-stabilizer
  lower bound on $|\mathrm{H}_N^2(X; A)|$.
- `Papers.arxiv_2102_12709.autMulEquivAddGroupAutOfIsTrivial`,
  `Papers.arxiv_2102_12709.card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge`,
  `Papers.arxiv_2102_12709.card_bilin_mul_card_stabilizer_mul_card_groupCohomologySymH2_ge`,
  `Papers.arxiv_2102_12709.card_symGroupH2_ge_div_card_bilin_mul_stabilizer`,
  `Papers.arxiv_2102_12709.card_groupCohomologySymH2_ge_div`: Corollary 3.3 lower bound on
  $|\mathbf{H}_{\mathrm{sym}}^2(G; A)|$ for finite abelian groups (multiplicative and exact
  rational division forms).
- `Papers.arxiv_2102_12709.wellsMap`, `Papers.arxiv_2102_12709.wellsMap_add_smul`,
  `Papers.arxiv_2102_12709.eq_wellsMap_iff`: the Wells map
  $\Theta_{[\alpha]} : \mathrm{Aut}(X) \times \mathbf{Aut}(A) \to \mathrm{H}_N^2(X; A)$.
- `Papers.arxiv_2102_12709.H2NSemidirect`,
  `Papers.arxiv_2102_12709.instMulActionH2NSemidirect`: Proposition 5.1 action of
  $\mathrm{H}_N^2(X; A) \rtimes (\mathrm{Aut}(X) \times \mathbf{Aut}(A))$ on
  $\mathrm{H}_N^2(X; A)$.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 3 (``,
  lines 327--401):
  - Proposition 3.1 ↔ `instDistribMulActionZ2N`, `actZ2N_mem_B2N`, `instDistribMulActionH2N`,
    `autProdActionH2N`, `h2nMulAutHom`.
  - Corollary 3.2 (``) ↔ `card_stabilizer_pos`,
    `card_stabilizer_dvd_card_autProd`, `card_stabilizer_mul_card_h2n_ge`,
    `card_h2n_ge_div_card_stabilizer`.
  - Corollary 3.3 ↔ `autMulEquivAddGroupAutOfIsTrivial`, `card_bilin_pos`,
    `card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge`,
    `card_bilin_mul_card_stabilizer_mul_card_groupCohomologySymH2_ge`,
    `card_symGroupH2_ge_div_card_bilin_mul_stabilizer`,
    `card_groupCohomologySymH2_ge_div`.
- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 4 (``,
  lines 414--420):
  - Wells map $\Theta_{[f, g]}$ ↔ `wellsMap`, `wellsMap_add_smul`, `eq_wellsMap_iff`.
- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 5 (``,
  lines 539--563):
  - Proposition 5.1 ↔ `H2NSemidirect`, `instMulActionH2NSemidirect`, `h2nSemidirect_smul_def`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12709

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section AddGroupAutAPI

/-- The automorphism group $\mathbf{Aut}(A)$ of an additive abelian group $A$, represented as
`Multiplicative (AddAut A)` so that composition `(θ₁ * θ₂).toAdd a = θ₁.toAdd (θ₂.toAdd a)` gives
a canonical `Group` instance matching `LeftBrace.lambda` and `Aut.toAddAutHom`. -/
abbrev AddGroupAut (A : Type*) [AddCommGroup A] := Multiplicative (AddAut A)

namespace AddGroupAut

variable {A : Type*} [AddCommGroup A]

theorem one_apply (a : A) : (1 : AddGroupAut A).toAdd a = a := rfl

theorem mul_apply (θ₁ θ₂ : AddGroupAut A) (a : A) :
    (θ₁ * θ₂).toAdd a = θ₁.toAdd (θ₂.toAdd a) := rfl

theorem inv_apply (θ : AddGroupAut A) (a : A) :
    θ⁻¹.toAdd a = θ.toAdd.symm a := rfl

theorem map_zero (θ : AddGroupAut A) : θ.toAdd 0 = 0 :=
  _root_.map_zero θ.toAdd

theorem map_add (θ : AddGroupAut A) (a b : A) :
    θ.toAdd (a + b) = θ.toAdd a + θ.toAdd b :=
  _root_.map_add θ.toAdd a b

theorem map_neg (θ : AddGroupAut A) (a : A) :
    θ.toAdd (-a) = -θ.toAdd a :=
  _root_.map_neg θ.toAdd a

theorem map_sub (θ : AddGroupAut A) (a b : A) :
    θ.toAdd (a - b) = θ.toAdd a - θ.toAdd b :=
  _root_.map_sub θ.toAdd a b

theorem apply_inv_apply (θ : AddGroupAut A) (a : A) :
    θ.toAdd (θ⁻¹.toAdd a) = a :=
  θ.toAdd.apply_symm_apply a

theorem inv_apply_apply (θ : AddGroupAut A) (a : A) :
    θ⁻¹.toAdd (θ.toAdd a) = a :=
  θ.toAdd.symm_apply_apply a

end AddGroupAut

end AddGroupAutAPI

section ActionOnCocycles

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- First component $^{(\phi, \theta)}f(x, y) = \theta(f(\phi^{-1}(x), \phi^{-1}(y)))$ of the
action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on 2-cochains. -/
def actZ2NF (p : Aut X × AddGroupAut A) (f : X × X → A) (q : X × X) : A :=
  p.2.toAdd (f (p.1⁻¹ q.1, p.1⁻¹ q.2))

/-- Second component $^{(\phi, \theta)}g(x, y) = \theta(g(\phi^{-1}(x), \phi^{-1}(y)))$ of the
action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on 2-cochains. -/
def actZ2NG (p : Aut X × AddGroupAut A) (g : X × X → A) (q : X × X) : A :=
  p.2.toAdd (g (p.1⁻¹ q.1, p.1⁻¹ q.2))

/-- Definitional equality for `actZ2NF`. -/
lemma actZ2NF_def (p : Aut X × AddGroupAut A) (f : X × X → A) (q : X × X) :
    actZ2NF p f q = p.2.toAdd (f (p.1⁻¹ q.1, p.1⁻¹ q.2)) := rfl

/-- Definitional equality for `actZ2NG`. -/
lemma actZ2NG_def (p : Aut X × AddGroupAut A) (g : X × X → A) (q : X × X) :
    actZ2NG p g q = p.2.toAdd (g (p.1⁻¹ q.1, p.1⁻¹ q.2)) := rfl

@[simp, grind =]
lemma actZ2NF_apply (p : Aut X × AddGroupAut A) (f : X × X → A) (x y : X) :
    actZ2NF p f (x, y) = p.2.toAdd (f (p.1⁻¹ x, p.1⁻¹ y)) := rfl

@[simp, grind =]
lemma actZ2NG_apply (p : Aut X × AddGroupAut A) (g : X × X → A) (x y : X) :
    actZ2NG p g (x, y) = p.2.toAdd (g (p.1⁻¹ x, p.1⁻¹ y)) := rfl

/-- The action of $(\phi, \theta) \in \mathrm{Aut}(X) \times \mathbf{Aut}(A)$ preserves
normalized 2-cocycles. -/
theorem actZ2N_isNormalizedTwoCocycle (p : Aut X × AddGroupAut A) {f g : X × X → A}
    (h : IsNormalizedTwoCocycle X A f g) :
    IsNormalizedTwoCocycle X A (actZ2NF p f) (actZ2NG p g) where
  g_symm x y := by
    simp only [actZ2NG_apply, h.g_symm]
  g_cocycle x y z := by
    simp only [actZ2NG_apply]
    rw [map_add, map_add, ← AddGroupAut.map_add, ← AddGroupAut.map_add, h.g_cocycle]
  f_add_left x y z := by
    simp only [actZ2NF_apply]
    rw [map_add, LinearCycleSetEquiv.map_sigma, LinearCycleSetEquiv.map_sigma,
      ← AddGroupAut.map_add, h.f_add_left]
  f_add_right x y z := by
    simp only [actZ2NF_apply, actZ2NG_apply]
    rw [map_add, LinearCycleSetEquiv.map_sigma, LinearCycleSetEquiv.map_sigma,
      ← AddGroupAut.map_sub, ← AddGroupAut.map_sub, ← AddGroupAut.map_sub, h.f_add_right]
  g_zero_zero := by
    simp only [actZ2NG_apply, map_zero, h.g_zero_zero]

/-- Action of $(\phi, \theta) \in \mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on a normalized
2-cocycle $c \in \mathrm{Z}_N^2(X; A)$. -/
def actZ2N (p : Aut X × AddGroupAut A) (c : Z2N X A) : Z2N X A where
  f := actZ2NF p c.f
  g := actZ2NG p c.g
  isNormalized := actZ2N_isNormalizedTwoCocycle p c.isNormalized

/-- Definitional equality for `actZ2N`. -/
lemma actZ2N_def (p : Aut X × AddGroupAut A) (c : Z2N X A) :
    actZ2N p c = ⟨actZ2NF p c.f, actZ2NG p c.g, actZ2N_isNormalizedTwoCocycle p c.isNormalized⟩ :=
  rfl

@[simp, grind =]
lemma actZ2N_f (p : Aut X × AddGroupAut A) (c : Z2N X A) :
    (actZ2N p c).f = actZ2NF p c.f := rfl

@[simp, grind =]
lemma actZ2N_g (p : Aut X × AddGroupAut A) (c : Z2N X A) :
    (actZ2N p c).g = actZ2NG p c.g := rfl

/-- Distributive left action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ by automorphisms on
$\mathrm{Z}_N^2(X; A)$. -/
instance instDistribMulActionZ2N :
    DistribMulAction (Aut X × AddGroupAut A) (Z2N X A) where
  smul := actZ2N
  one_smul c := by
    ext ⟨x, y⟩ <;> rfl
  mul_smul p₁ p₂ c := by
    ext ⟨x, y⟩
    · change (p₁.2 * p₂.2).toAdd (c.f ((p₁.1 * p₂.1)⁻¹ x, (p₁.1 * p₂.1)⁻¹ y)) =
        p₁.2.toAdd (p₂.2.toAdd (c.f (p₂.1⁻¹ (p₁.1⁻¹ x), p₂.1⁻¹ (p₁.1⁻¹ y))))
      simp only [mul_inv_rev, Aut.mul_apply, AddGroupAut.mul_apply]
    · change (p₁.2 * p₂.2).toAdd (c.g ((p₁.1 * p₂.1)⁻¹ x, (p₁.1 * p₂.1)⁻¹ y)) =
        p₁.2.toAdd (p₂.2.toAdd (c.g (p₂.1⁻¹ (p₁.1⁻¹ x), p₂.1⁻¹ (p₁.1⁻¹ y))))
      simp only [mul_inv_rev, Aut.mul_apply, AddGroupAut.mul_apply]
  smul_zero p := by
    ext ⟨x, y⟩
    · simp only [HSMul.hSMul, SMul.smul, actZ2N_f, actZ2NF_apply, Z2N.zero_f, Pi.zero_apply,
        AddGroupAut.map_zero]
    · simp only [HSMul.hSMul, SMul.smul, actZ2N_g, actZ2NG_apply, Z2N.zero_g, Pi.zero_apply,
        AddGroupAut.map_zero]
  smul_add p c₁ c₂ := by
    ext ⟨x, y⟩
    · simp only [HSMul.hSMul, SMul.smul, actZ2N_f, actZ2NF_apply, Z2N.add_f, Pi.add_apply,
        AddGroupAut.map_add]
    · simp only [HSMul.hSMul, SMul.smul, actZ2N_g, actZ2NG_apply, Z2N.add_g, Pi.add_apply,
        AddGroupAut.map_add]

@[simp, grind =]
theorem smul_z2n_f (p : Aut X × AddGroupAut A) (c : Z2N X A) (x y : X) :
    (p • c).f (x, y) = p.2.toAdd (c.f (p.1⁻¹ x, p.1⁻¹ y)) := rfl

@[simp, grind =]
theorem smul_z2n_g (p : Aut X × AddGroupAut A) (c : Z2N X A) (x y : X) :
    (p • c).g (x, y) = p.2.toAdd (c.g (p.1⁻¹ x, p.1⁻¹ y)) := rfl

/-- The action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on $\mathrm{Z}_N^2(X; A)$ preserves
the subgroup $\mathrm{B}_N^2(X; A)$ of normalized 2-coboundaries. -/
theorem actZ2N_mem_B2N (p : Aut X × AddGroupAut A) {c : Z2N X A} (hc : c ∈ B2N X A) :
    p • c ∈ B2N X A := by
  rcases hc with ⟨lam, h0, rfl⟩
  refine ⟨fun x ↦ p.2.toAdd (lam (p.1⁻¹ x)), by simp [h0], ?_⟩
  ext ⟨x, y⟩
  · change p.2.toAdd (lam (p.1⁻¹ (YangBaxter.CycleSet.sigma x y))) - p.2.toAdd (lam (p.1⁻¹ y)) =
      p.2.toAdd (lam (YangBaxter.CycleSet.sigma (p.1⁻¹ x) (p.1⁻¹ y)) - lam (p.1⁻¹ y))
    rw [LinearCycleSetEquiv.map_sigma, AddGroupAut.map_sub]
  · change p.2.toAdd (lam (p.1⁻¹ (x + y))) - p.2.toAdd (lam (p.1⁻¹ x)) -
        p.2.toAdd (lam (p.1⁻¹ y)) =
      p.2.toAdd (lam (p.1⁻¹ x + p.1⁻¹ y) - lam (p.1⁻¹ x) - lam (p.1⁻¹ y))
    rw [map_add, AddGroupAut.map_sub, AddGroupAut.map_sub]

/-- Additive endomorphism of $\mathrm{Z}_N^2(X; A)$ induced by
$p \in \mathrm{Aut}(X) \times \mathbf{Aut}(A)$. -/
def actZ2NAddHom (p : Aut X × AddGroupAut A) : Z2N X A →+ Z2N X A where
  toFun c := p • c
  map_zero' := smul_zero p
  map_add' c₁ c₂ := smul_add p c₁ c₂

/-- Induced additive endomorphism of $\mathrm{H}_N^2(X; A)$ for
$p \in \mathrm{Aut}(X) \times \mathbf{Aut}(A)$. -/
def actH2NAddHom (p : Aut X × AddGroupAut A) : H2N X A →+ H2N X A :=
  QuotientAddGroup.lift (B2N X A)
    ((QuotientAddGroup.mk' (B2N X A)).comp (actZ2NAddHom p))
    (fun c hc ↦ (QuotientAddGroup.eq_zero_iff (p • c)).mpr (actZ2N_mem_B2N p hc))

@[simp, grind =]
theorem actH2NAddHom_mk (p : Aut X × AddGroupAut A) (c : Z2N X A) :
    actH2NAddHom p (QuotientAddGroup.mk c : H2N X A) = QuotientAddGroup.mk (p • c) := rfl

/-- Proposition 3.1: The group $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ acts by automorphisms on
$\mathrm{H}_N^2(X; A)$ via $^{(\phi, \theta)}[f, g] = [^{(\phi, \theta)}(f, g)]$. -/
instance instDistribMulActionH2N :
    DistribMulAction (Aut X × AddGroupAut A) (H2N X A) where
  smul p x := actH2NAddHom p x
  one_smul x := Quotient.inductionOn' x fun c ↦ by
    change actH2NAddHom 1 (QuotientAddGroup.mk c : H2N X A) = QuotientAddGroup.mk c
    rw [actH2NAddHom_mk, one_smul]
  mul_smul p₁ p₂ x := Quotient.inductionOn' x fun c ↦ by
    change actH2NAddHom (p₁ * p₂) (QuotientAddGroup.mk c : H2N X A) =
      actH2NAddHom p₁ (actH2NAddHom p₂ (QuotientAddGroup.mk c : H2N X A))
    rw [actH2NAddHom_mk, actH2NAddHom_mk, actH2NAddHom_mk, mul_smul]
  smul_zero p := map_zero (actH2NAddHom p)
  smul_add p x y := map_add (actH2NAddHom p) x y

@[simp, grind =]
theorem smul_mk_h2n (p : Aut X × AddGroupAut A) (c : Z2N X A) :
    p • (QuotientAddGroup.mk c : H2N X A) = QuotientAddGroup.mk (p • c) := rfl

variable (X A)

/-- The action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on $\mathrm{H}_N^2(X; A)$ packaged as
a group homomorphism
$\mathrm{Aut}(X) \times \mathbf{Aut}(A) \to \mathbf{Aut}(\mathrm{H}_N^2(X; A))$. -/
def autProdActionH2N : Aut X × AddGroupAut A →* AddGroupAut (H2N X A) where
  toFun p := Multiplicative.ofAdd
    { toFun := fun x ↦ p • x
      invFun := fun x ↦ p⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul p x
      right_inv := fun x ↦ smul_inv_smul p x
      map_add' := fun x y ↦ smul_add p x y }
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext x
    change (1 : Aut X × AddGroupAut A) • x = x
    exact one_smul (Aut X × AddGroupAut A) x
  map_mul' p₁ p₂ := by
    apply Multiplicative.toAdd.injective
    ext x
    change (p₁ * p₂) • x = p₁ • (p₂ • x)
    exact mul_smul p₁ p₂ x

@[simp, grind =]
theorem autProdActionH2N_apply (p : Aut X × AddGroupAut A) (x : H2N X A) :
    (autProdActionH2N X A p).toAdd x = p • x := rfl

/-- The action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ on
$\mathrm{Multiplicative}(\mathrm{H}_N^2(X; A))$ packaged as a group homomorphism into `MulAut`
for forming `SemidirectProduct`. -/
def h2nMulAutHom : Aut X × AddGroupAut A →* MulAut (Multiplicative (H2N X A)) where
  toFun p :=
    { toFun := fun x ↦ Multiplicative.ofAdd (p • Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (p⁻¹ • Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd (p⁻¹ • (p • Multiplicative.toAdd x)) = x
        rw [inv_smul_smul]
        rfl
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd (p • (p⁻¹ • Multiplicative.toAdd x)) = x
        rw [smul_inv_smul]
        rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (p • (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (p • Multiplicative.toAdd x + p • Multiplicative.toAdd y)
        rw [smul_add] }
  map_one' := by
    ext x
    change (1 : Aut X × AddGroupAut A) • Multiplicative.toAdd x = Multiplicative.toAdd x
    exact one_smul _ _
  map_mul' p₁ p₂ := by
    ext x
    change (p₁ * p₂) • Multiplicative.toAdd x = p₁ • (p₂ • Multiplicative.toAdd x)
    exact mul_smul p₁ p₂ _

@[simp, grind =]
theorem h2nMulAutHom_apply (p : Aut X × AddGroupAut A) (x : Multiplicative (H2N X A)) :
    h2nMulAutHom X A p x = Multiplicative.ofAdd (p • Multiplicative.toAdd x) := rfl

end ActionOnCocycles

section FiniteLowerBound

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- Finiteness of $\mathrm{Z}_N^2(X; A)$ when $X$ and $A$ are finite. -/
instance instFiniteZ2N [Finite X] [Finite A] : Finite (Z2N X A) :=
  Finite.of_injective (fun c : Z2N X A ↦ (c.f, c.g)) fun _ _ h ↦
    Z2N.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Finiteness of $\mathrm{H}_N^2(X; A)$ when $X$ and $A$ are finite. -/
instance instFiniteH2N [Finite X] [Finite A] : Finite (H2N X A) :=
  Quotient.finite _

/-- Finiteness of $\mathrm{Aut}(X)$ when $X$ is finite. -/
instance instFiniteAut [Finite X] : Finite (Aut X) :=
  Finite.of_injective (fun e : Aut X ↦ (e : X → X)) fun _ _ h ↦
    LinearCycleSetEquiv.ext (congrFun h)

/-- Finiteness of $\mathbf{Aut}(A)$ when $A$ is finite. -/
local instance instFiniteAddGroupAut [Finite A] : Finite (AddGroupAut A) :=
  Finite.of_injective (fun θ : AddGroupAut A ↦ (θ.toAdd : A → A)) fun _ _ h ↦
    Multiplicative.toAdd.injective (AddEquiv.ext (congrFun h))

/-- The stabilizer of any class $[f, g] \in \mathrm{H}_N^2(X; A)$ in a finite product
$\mathrm{Aut}(X) \times \mathbf{Aut}(A)$ has strictly positive cardinality. -/
theorem card_stabilizer_pos [Finite X] [Finite A] (c : Z2N X A) :
    0 < Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
      (QuotientAddGroup.mk c : H2N X A)) := by
  let _ : Finite (MulAction.stabilizer (Aut X × AddGroupAut A)
    (QuotientAddGroup.mk c : H2N X A)) := Subtype.finite
  exact Nat.card_pos

/-- Lagrange divisibility for the stabilizer of $[f, g] \in \mathrm{H}_N^2(X; A)$ in
$\mathrm{Aut}(X) \times \mathbf{Aut}(A)$. -/
theorem card_stabilizer_dvd_card_autProd [Finite X] [Finite A] (c : Z2N X A) :
    Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
      (QuotientAddGroup.mk c : H2N X A)) ∣ Nat.card (Aut X × AddGroupAut A) := by
  let _ : Finite (MulAction.stabilizer (Aut X × AddGroupAut A)
    (QuotientAddGroup.mk c : H2N X A)) := Subtype.finite
  exact Subgroup.card_subgroup_dvd_card _

/-- Multiplicative orbit-stabilizer lower bound on second cohomology: for finite $X$ and $A$ and
any $(f, g) \in \mathrm{Z}_N^2(X; A)$,
$|(\mathrm{Aut}(X) \times \mathbf{Aut}(A))_{[f, g]}| \cdot |\mathrm{H}_N^2(X; A)| \ge
|\mathrm{Aut}(X) \times \mathbf{Aut}(A)|$. -/
theorem card_stabilizer_mul_card_h2n_ge [Finite X] [Finite A] (c : Z2N X A) :
    Nat.card (Aut X × AddGroupAut A) ≤
      Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
        (QuotientAddGroup.mk c : H2N X A)) * Nat.card (H2N X A) := by
  let x : H2N X A := QuotientAddGroup.mk c
  let S := MulAction.stabilizer (Aut X × AddGroupAut A) x
  have hlag : Nat.card S * S.index = Nat.card (Aut X × AddGroupAut A) := by
    rw [mul_comm]
    exact S.index_mul_card
  let φ : ((Aut X × AddGroupAut A) ⧸ S) → H2N X A :=
    Quotient.lift (fun g : Aut X × AddGroupAut A ↦ g • x) fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ S := (QuotientGroup.leftRel_apply).mp hrel
      have hact : (g₁⁻¹ * g₂) • x = x := hmem
      calc
        g₁ • x = g₁ • ((g₁⁻¹ * g₂) • x) := by rw [hact]
        _ = (g₁ * (g₁⁻¹ * g₂)) • x := by rw [← mul_smul]
        _ = g₂ • x := by rw [mul_inv_cancel_left]
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h ↦ ?_) hq
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    change (g₁⁻¹ * g₂) • x = x
    have h' : g₁ • x = g₂ • x := h
    rw [mul_smul, ← h', inv_smul_smul]
  have hle : S.index ≤ Nat.card (H2N X A) :=
    Nat.card_le_card_of_injective φ hinj
  calc
    Nat.card (Aut X × AddGroupAut A) = Nat.card S * S.index := hlag.symm
    _ ≤ Nat.card S * Nat.card (H2N X A) := Nat.mul_le_mul_left _ hle

/-- Orbit-stabilizer lower bound on second cohomology: for finite $X$ and $A$ and any
$(f, g) \in \mathrm{Z}_N^2(X; A)$,
$|\mathrm{H}_N^2(X; A)| \ge \frac{|\mathrm{Aut}(X) \times \mathbf{Aut}(A)|}
{|(\mathrm{Aut}(X) \times \mathbf{Aut}(A))_{[f, g]}|}$.
The division is exact by `card_stabilizer_dvd_card_autProd` and `card_stabilizer_pos`. -/
theorem card_h2n_ge_div_card_stabilizer [Finite X] [Finite A] (c : Z2N X A) :
    Nat.card (Aut X × AddGroupAut A) /
      Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
        (QuotientAddGroup.mk c : H2N X A)) ≤ Nat.card (H2N X A) :=
  Nat.div_le_of_le_mul (card_stabilizer_mul_card_h2n_ge c)

/-- For a trivial linear cycle set $X$, the forgetful embedding
$\mathrm{Aut}(X) \hookrightarrow \mathbf{Aut}(X, +)$ is an isomorphism of groups. -/
def autMulEquivAddGroupAutOfIsTrivial (hTriv : LinearCycleSet.IsTrivial X) :
    Aut X ≃* AddGroupAut X where
  toFun := Aut.toAddAutHom X
  invFun θ :=
    { toAddEquiv := θ.toAdd
      map_sigma' := fun x y ↦ by rw [hTriv, hTriv] }
  left_inv e := LinearCycleSetEquiv.ext fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem autMulEquivAddGroupAutOfIsTrivial_apply (hTriv : LinearCycleSet.IsTrivial X)
    (e : Aut X) (x : X) : (autMulEquivAddGroupAutOfIsTrivial hTriv e).toAdd x = e x := rfl

/-- Finiteness of $\mathrm{Bilin}(X \times X, A)$ when $X$ and $A$ are finite. -/
local instance instFiniteBilinMap {G : Type*} [AddCommGroup G] [Finite G] [Finite A] :
    Finite (LinearMap.BilinMap ℤ G A) :=
  Finite.of_injective (fun B : LinearMap.BilinMap ℤ G A ↦ fun p : G × G ↦ B p.1 p.2)
    fun _ _ h ↦ LinearMap.ext₂ fun x y ↦ congrFun h (x, y)

/-- Positivity of $|\mathrm{Bilin}(G \times G, A)|$ for finite abelian groups $G$ and $A$. -/
theorem card_bilin_pos {G : Type*} [AddCommGroup G] [Finite G] [Finite A] :
    0 < Nat.card (LinearMap.BilinMap ℤ G A) :=
  Nat.card_pos

/-- Finiteness of $\mathrm{SymGroupH2}\, G\, A$ when $G$ and $A$ are finite. -/
instance instFiniteSymGroupH2 {G : Type*} [AddCommGroup G] [Finite G] [Finite A] :
    Finite (SymGroupH2 G A) :=
  let _ : Finite (SymGroupZ2N G A) :=
    Finite.of_injective (fun g : SymGroupZ2N G A ↦ (g : G × G → A))
      fun _ _ h ↦ SymGroupZ2N.ext fun x y ↦ congrFun h (x, y)
  Quotient.finite _

/-- Multiplicative lower bound on symmetric group cohomology for any finite trivial linear cycle
set $X$ and finite abelian group $A$:
$|\mathbf{Aut}(X) \times \mathbf{Aut}(A)| \le
|\mathrm{Bilin}(X \times X, A)| \cdot |(\mathrm{Aut}(X) \times \mathbf{Aut}(A))_{[f, g]}| \cdot
|\mathbf{H}_{\mathrm{sym}}^2(X; A)|$. -/
theorem card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge [Finite X] [Finite A]
    (hTriv : LinearCycleSet.IsTrivial X) (c : Z2N X A) :
    Nat.card (AddGroupAut X × AddGroupAut A) ≤
      Nat.card (LinearMap.BilinMap ℤ X A) *
        Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N X A)) *
        Nat.card (SymGroupH2 X A) := by
  have hAut : Nat.card (AddGroupAut X × AddGroupAut A) = Nat.card (Aut X × AddGroupAut A) :=
    Nat.card_congr
      ((autMulEquivAddGroupAutOfIsTrivial hTriv).toEquiv.symm.prodCongr (Equiv.refl _))
  have hH2 : Nat.card (H2N X A) =
      Nat.card (LinearMap.BilinMap ℤ X A) * Nat.card (SymGroupH2 X A) := by
    rw [Nat.card_congr (trivialH2NEquiv X A hTriv).toEquiv, Nat.card_prod]
  have hbase := card_stabilizer_mul_card_h2n_ge c
  rw [hAut]
  calc
    Nat.card (Aut X × AddGroupAut A)
        ≤ Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
            (QuotientAddGroup.mk c : H2N X A)) * Nat.card (H2N X A) := hbase
    _ = Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
            (QuotientAddGroup.mk c : H2N X A)) *
          (Nat.card (LinearMap.BilinMap ℤ X A) * Nat.card (SymGroupH2 X A)) := by rw [hH2]
    _ = Nat.card (LinearMap.BilinMap ℤ X A) *
          Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
            (QuotientAddGroup.mk c : H2N X A)) *
          Nat.card (SymGroupH2 X A) := by
      rw [mul_left_comm, mul_assoc]

/-- Exact rational division lower bound on $|\mathbf{H}_{\mathrm{sym}}^2(G; A)|$ for finite
abelian groups $G$ and $A$ (viewing $G$ as the trivial linear cycle set
`TrivialLinearCycleSet` $G$) and $(f, g) \in \mathrm{Z}_N^2(G; A)$:
$|\mathbf{H}_{\mathrm{sym}}^2(G; A)| \ge
\frac{|\mathbf{Aut}(G) \times \mathbf{Aut}(A)|}
{|\mathrm{Bilin}(G \times G, A)| \cdot |(\mathbf{Aut}(G) \times \mathbf{Aut}(A))_{[f, g]}|}$. -/
theorem card_symGroupH2_ge_div_card_bilin_mul_stabilizer {G : Type*} [AddCommGroup G]
    [Finite G] [Finite A] (c : Z2N (TrivialLinearCycleSet G) A) :
    (Nat.card (AddGroupAut (TrivialLinearCycleSet G) × AddGroupAut A) : ℚ) /
      ((Nat.card (LinearMap.BilinMap ℤ (TrivialLinearCycleSet G) A) : ℚ) *
        (Nat.card (MulAction.stabilizer (Aut (TrivialLinearCycleSet G) × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N (TrivialLinearCycleSet G) A)) : ℚ)) ≤
      (Nat.card (SymGroupH2 (TrivialLinearCycleSet G) A) : ℚ) := by
  let _ : Finite (TrivialLinearCycleSet G) :=
    Finite.of_equiv G (TrivialLinearCycleSet.equiv G).symm
  have hpos : (0 : ℚ) <
      (Nat.card (LinearMap.BilinMap ℤ (TrivialLinearCycleSet G) A) : ℚ) *
        (Nat.card (MulAction.stabilizer (Aut (TrivialLinearCycleSet G) × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N (TrivialLinearCycleSet G) A)) : ℚ) :=
    mul_pos (Nat.cast_pos.mpr (card_bilin_pos (G := TrivialLinearCycleSet G) (A := A)))
      (Nat.cast_pos.mpr (card_stabilizer_pos c))
  rw [div_le_iff₀ hpos]
  have hnat := card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge
    (TrivialLinearCycleSet.isTrivial (G := G)) c
  have hrat : (Nat.card (AddGroupAut (TrivialLinearCycleSet G) × AddGroupAut A) : ℚ) ≤
      (Nat.card (LinearMap.BilinMap ℤ (TrivialLinearCycleSet G) A) : ℚ) *
        (Nat.card (MulAction.stabilizer (Aut (TrivialLinearCycleSet G) × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N (TrivialLinearCycleSet G) A)) : ℚ) *
        (Nat.card (SymGroupH2 (TrivialLinearCycleSet G) A) : ℚ) := by
    exact_mod_cast hnat
  simpa [mul_comm] using hrat

end FiniteLowerBound

/-- Multiplicative lower bound on Mathlib's `groupCohomologySymH2` for finite abelian groups
$G, A : \mathrm{Type}$. -/
theorem card_bilin_mul_card_stabilizer_mul_card_groupCohomologySymH2_ge
    {G A : Type} [AddCommGroup G] [AddCommGroup A] [Finite G] [Finite A]
    (c : Z2N (TrivialLinearCycleSet G) A) :
    Nat.card (AddGroupAut (TrivialLinearCycleSet G) × AddGroupAut A) ≤
      Nat.card (LinearMap.BilinMap ℤ (TrivialLinearCycleSet G) A) *
        Nat.card (MulAction.stabilizer (Aut (TrivialLinearCycleSet G) × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N (TrivialLinearCycleSet G) A)) *
        Nat.card (groupCohomologySymH2 (TrivialLinearCycleSet G) A) := by
  let _ : Finite (TrivialLinearCycleSet G) :=
    Finite.of_equiv G (TrivialLinearCycleSet.equiv G).symm
  rw [← Nat.card_congr (symGroupH2AddEquivGroupCohomology (TrivialLinearCycleSet G) A).toEquiv]
  exact card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge
    (TrivialLinearCycleSet.isTrivial (G := G)) c

/-- Exact rational division lower bound on Mathlib's `groupCohomologySymH2` for finite abelian
groups $G, A : \mathrm{Type}$. -/
theorem card_groupCohomologySymH2_ge_div {G A : Type} [AddCommGroup G] [AddCommGroup A]
    [Finite G] [Finite A] (c : Z2N (TrivialLinearCycleSet G) A) :
    (Nat.card (AddGroupAut (TrivialLinearCycleSet G) × AddGroupAut A) : ℚ) /
      ((Nat.card (LinearMap.BilinMap ℤ (TrivialLinearCycleSet G) A) : ℚ) *
        (Nat.card (MulAction.stabilizer (Aut (TrivialLinearCycleSet G) × AddGroupAut A)
          (QuotientAddGroup.mk c : H2N (TrivialLinearCycleSet G) A)) : ℚ)) ≤
      (Nat.card (groupCohomologySymH2 (TrivialLinearCycleSet G) A) : ℚ) := by
  rw [← Nat.card_congr (symGroupH2AddEquivGroupCohomology (TrivialLinearCycleSet G) A).toEquiv]
  exact card_symGroupH2_ge_div_card_bilin_mul_stabilizer c

section WellsMap

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- The Wells map $\Theta_{[\alpha]} : \mathrm{Aut}(X) \times \mathbf{Aut}(A) \to
\mathrm{H}_N^2(X; A)$ associated to a cohomology class $[\alpha] \in \mathrm{H}_N^2(X; A)$,
defined by $\Theta_{[\alpha]}(\phi, \theta) = [\alpha] - {}^{(\phi, \theta)}[\alpha]$, the unique
element satisfying $\Theta_{[\alpha]}(\phi, \theta) + {}^{(\phi, \theta)}[\alpha] = [\alpha]$. -/
def wellsMap (α : H2N X A) (p : Aut X × AddGroupAut A) : H2N X A :=
  α - p • α

/-- Definitional equality for `wellsMap`. -/
theorem wellsMap_def (α : H2N X A) (p : Aut X × AddGroupAut A) :
    wellsMap α p = α - p • α := rfl

@[simp, grind =]
theorem wellsMap_add_smul (α : H2N X A) (p : Aut X × AddGroupAut A) :
    wellsMap α p + p • α = α :=
  sub_add_cancel α (p • α)

/-- Uniqueness characterization (equation (4.2)): $\beta = \Theta_{[\alpha]}(p)$ if and only if
$\beta + {}^p[\alpha] = [\alpha]$. -/
theorem eq_wellsMap_iff (α β : H2N X A) (p : Aut X × AddGroupAut A) :
    β = wellsMap α p ↔ β + p • α = α :=
  eq_sub_iff_add_eq

@[simp, grind =]
theorem wellsMap_eq_zero_iff (α : H2N X A) (p : Aut X × AddGroupAut A) :
    wellsMap α p = 0 ↔ p • α = α := by
  rw [wellsMap_def, sub_eq_zero, eq_comm]

@[simp, grind =]
theorem wellsMap_one (α : H2N X A) : wellsMap α 1 = 0 := by
  rw [wellsMap_def, one_smul, sub_self]

end WellsMap

section SemidirectAction

variable (X A : Type*) [LinearCycleSet X] [AddCommGroup A]

/-- The semidirect product
$\mathrm{H}_N^2(X; A) \rtimes (\mathrm{Aut}(X) \times \mathbf{Aut}(A))$ of Section 5. -/
abbrev H2NSemidirect :=
  Multiplicative (H2N X A) ⋊[h2nMulAutHom X A] (Aut X × AddGroupAut A)

variable {X A}

/-- Proposition 5.1: The semidirect product
$\mathrm{H}_N^2(X; A) \rtimes (\mathrm{Aut}(X) \times \mathbf{Aut}(A))$ acts on
$\mathrm{H}_N^2(X; A)$ via
$^{[\alpha](\phi, \theta)}[\beta] = [\alpha] + {^{(\phi, \theta)}[\beta]}$. -/
instance instMulActionH2NSemidirect : MulAction (H2NSemidirect X A) (H2N X A) where
  smul g β := Multiplicative.toAdd g.left + g.right • β
  one_smul β := by
    change (0 : H2N X A) + (1 : Aut X × AddGroupAut A) • β = β
    rw [one_smul, zero_add]
  mul_smul g₁ g₂ β := by
    change Multiplicative.toAdd (g₁.left * h2nMulAutHom X A g₁.right g₂.left) +
        (g₁.right * g₂.right) • β =
      Multiplicative.toAdd g₁.left + g₁.right • (Multiplicative.toAdd g₂.left + g₂.right • β)
    have hmul : Multiplicative.toAdd (g₁.left * h2nMulAutHom X A g₁.right g₂.left) =
        Multiplicative.toAdd g₁.left + g₁.right • Multiplicative.toAdd g₂.left := rfl
    rw [hmul, smul_add, mul_smul, add_assoc]

@[simp, grind =]
theorem h2nSemidirect_smul_def (g : H2NSemidirect X A) (β : H2N X A) :
    g • β = Multiplicative.toAdd g.left + g.right • β := rfl

theorem h2nSemidirect_inl_smul (α β : H2N X A) :
    (SemidirectProduct.inl (Multiplicative.ofAdd α) : H2NSemidirect X A) • β = α + β := by
  change α + (1 : Aut X × AddGroupAut A) • β = α + β
  rw [one_smul]

theorem h2nSemidirect_inr_smul (p : Aut X × AddGroupAut A) (β : H2N X A) :
    (SemidirectProduct.inr p : H2NSemidirect X A) • β = p • β := by
  change (0 : H2N X A) + p • β = p • β
  rw [zero_add]

end SemidirectAction

section NonVacuityWitness

/-- Non-vacuity witness for Proposition 3.1, Corollary 3.2, and Proposition 5.1 on the concrete
nontrivial linear cycle set `ZMod4LinearCycleSet` with coefficients in `ZMod 2`. -/
theorem exists_nontrivial_h2n_action_and_semidirect :
    ∃ (X A : Type) (_ : LinearCycleSet X) (_ : AddCommGroup A) (_ : Finite X) (_ : Finite A),
      Nontrivial X ∧ Nontrivial A ∧
      ∀ c : Z2N X A,
        Nat.card (Aut X × AddGroupAut A) /
          Nat.card (MulAction.stabilizer (Aut X × AddGroupAut A)
            (QuotientAddGroup.mk c : H2N X A)) ≤ Nat.card (H2N X A) :=
  ⟨ZMod4LinearCycleSet, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun c ↦ card_h2n_ge_div_card_stabilizer c⟩

end NonVacuityWitness

end Papers.arxiv_2102_12709
