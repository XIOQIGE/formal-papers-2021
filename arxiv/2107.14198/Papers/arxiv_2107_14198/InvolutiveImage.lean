module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.PFilter
public import Papers.arxiv_2107_14198.Rasiowa
public import Papers.arxiv_2107_14198.Representation
public import Papers.arxiv_2107_14198.TermDefinable

/-!
# Involutive-Image Nelson Conucleus Algebras ($\mathcal{INCA}$)

This module formalizes Section 5.2 of Manuela Busaniche, Nikolaos Galatos, and Miguel Andrés
Marcos, *Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`), under standard Lean axioms:
dual-addition filter twist-products (`dualAddTwistProduct`, `integralDualAddTwistProduct`,
`mem_pfilter_iff_exists_dualAddTwist`), the variety $\mathcal{INCA}$ (`InvolutiveImageNCA`) and its
conucleus image $\mathbf{L}_A$, filter formulas (`incaFilterSet_eq`, plus the integrality analysis
of Lemma `\label{filterform}` and $\mathbf{Tw}(\mathbf{S}_3, e)$ counterexample), the
representation $\mathbf{A} \cong \mathbf{Tw}(\mathbf{L}_A, \imath, F_A)$ (`incaEquivDualAddTwist`),
categorical equivalence (`incaCyclicIFEquivalence`), and $\mathbf{Tw}(\mathbf{\L}_3, 0) \in
\mathcal{INCA}$ with non-term-definable conucleus (`exists_inca_conucleus_not_irlTerm_definable`).
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice
open NelsonConucleusAlgebra (conucleus Image invOneImage val_invOneImage
  isCyclicElement_invOneImage conucleus_idem conucleus_sup conucleus_inf conucleus_mul
  conucleus_one conucleus_mono conucleus_le conucleus_ldiv_left wldiv wldiv_def toImage
  toImage_inf toImage_sup toImage_mul toImage_one toImage_wldiv)
open InvolutiveResiduatedLattice (inv_sup inv_inf inv_antitone inv_eq_ldiv_inv_one
  ldiv_eq_inv_mul rdiv_eq_inv_mul dualAdd dualAdd_assoc dualAdd_comm dualAdd_inf_left
  dualAdd_inf_right dualAdd_mono_left dualAdd_mono_right dualAdd_inv_one_right
  inv_one_dualAdd_left dualAdd_eq_ldiv_inv dualAdd_eq_ldiv_ldiv_inv_one one_dualAdd)

universe u

/-! ### 1. Twist Products and Dualizing Elements -/

section DualAddTwist
variable {L : Type*} [InvolutiveResiduatedLattice L]

/-- Fundamental properties of dual addition $a \oplus b = {\sim}({\sim}b \cdot {\sim}a)$ on a
commutative involutive residuated lattice. -/
theorem dualAdd_comm_properties (hcomm : IsComm L) :
    (∀ a b c : L, dualAdd (dualAdd a b) c = dualAdd a (dualAdd b c)) ∧
      (∀ a b : L, dualAdd a b = dualAdd b a) ∧
      (∀ a b c : L, dualAdd a (b ⊓ c) = dualAdd a b ⊓ dualAdd a c) ∧
      (∀ {a b : L} (c : L), a ≤ b → dualAdd a c ≤ dualAdd b c) ∧
      (∀ i : L, dualAdd 1 i = ldiv (InvolutiveResiduatedLattice.inv 1) i) :=
  ⟨dualAdd_assoc, dualAdd_comm hcomm, dualAdd_inf_right,
    fun c hab ↦ dualAdd_mono_left hab c, one_dualAdd⟩

/-- The filter-determined subset $\mathrm{Tw}(L, \imath, F) = \{(a, b) \in \mathrm{Tw}(L, \imath) :
a \oplus b \in F\}$. -/
def dualAddTwistSet (i : L) (F : Order.PFilter L) : Set (Twist L i) :=
  {p | dualAdd p.fst p.snd ∈ F}
lemma dualAddTwistSet_def (i : L) (F : Order.PFilter L) :
    dualAddTwistSet i F = {p : Twist L i | dualAdd p.fst p.snd ∈ F} := by rfl
@[simp, grind =] lemma mem_dualAddTwistSet_iff {i : L} {F : Order.PFilter L} {p : Twist L i} :
    p ∈ dualAddTwistSet i F ↔ dualAdd p.fst p.snd ∈ F := by rfl

/-- Bijection between `dualAddTwistSet i F` and $\{(a, b) \in L \times L : a \cdot b \le \imath
\wedge a \oplus b \in F\}$ over a commutative involutive residuated lattice. -/
def dualAddTwistSetEquiv (hcomm : IsComm L) (i : L) (F : Order.PFilter L) :
    {p : Twist L i // p ∈ dualAddTwistSet i F} ≃
      {q : L × L // q.1 * q.2 ≤ i ∧ dualAdd q.1 q.2 ∈ F} where
  toFun p := ⟨(p.1.fst, p.1.snd), le_sup_left.trans p.1.mul_sup_mul_le, p.2⟩
  invFun q := ⟨Twist.mkOfCyclic (hcomm.isCyclicElement i) q.1.1 q.1.2 q.2.1, q.2.2⟩
  left_inv _ := Subtype.ext (Twist.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

private lemma dualAdd_le_dualAdd_mul_ldiv (hcomm : IsComm L) (a a' b' : L) :
    dualAdd a' b' ≤ dualAdd (a * a') (ldiv a b') := by
  rw [dualAdd_eq_ldiv_ldiv_inv_one, dualAdd_eq_ldiv_ldiv_inv_one,
    ResiduatedLattice.ldiv_ldiv a (ldiv (a * a') (InvolutiveResiduatedLattice.inv 1)) b']
  refine ResiduatedLattice.ldiv_anti_left ?_ b'; rw [le_ldiv_iff, ← mul_assoc, hcomm a' a]
  exact mul_ldiv_le (a * a') (InvolutiveResiduatedLattice.inv 1)

/-- For a commutative involutive residuated lattice $L$, $\imath \in L$, and a lattice filter
$F \subseteq L$ containing $1 \oplus \imath$, $\mathrm{Tw}(L, \imath, F)$ is a twist-product. -/
def dualAddTwistProduct (hcomm : IsComm L) (i : L) (F : Order.PFilter L) (hf : dualAdd 1 i ∈ F) :
    TwistProduct L (hcomm.isCyclicElement i) :=
  have hinv : ∀ {x : Twist L i}, x ∈ dualAddTwistSet i F →
      InvolutiveResiduatedLattice.inv x ∈ dualAddTwistSet i F := fun hx ↦ by
    rwa [mem_dualAddTwistSet_iff, Twist.fst_inv, Twist.snd_inv, dualAdd_comm hcomm]
  have hinf : ∀ {x y : Twist L i}, x ∈ dualAddTwistSet i F → y ∈ dualAddTwistSet i F →
      x ⊓ y ∈ dualAddTwistSet i F := fun {x y} hx hy ↦ by
    rw [mem_dualAddTwistSet_iff, Twist.fst_inf, Twist.snd_inf, dualAdd_inf_left]
    exact F.mem_of_le
      (inf_le_inf (dualAdd_mono_right x.fst le_sup_left) (dualAdd_mono_right y.fst le_sup_right))
      (F.inf_mem hx hy)
  have hmul : ∀ {x y : Twist L i}, x ∈ dualAddTwistSet i F → y ∈ dualAddTwistSet i F →
      x * y ∈ dualAddTwistSet i F := fun {x y} hx hy ↦ by
    rw [mem_dualAddTwistSet_iff, Twist.fst_mul, Twist.snd_mul,
      ← hcomm.ldiv_eq_rdiv x.fst y.snd, dualAdd_inf_right]
    have h₁ := dualAdd_le_dualAdd_mul_ldiv hcomm x.fst y.fst y.snd
    have h₂ : dualAdd x.fst x.snd ≤ dualAdd (x.fst * y.fst) (ldiv y.fst x.snd) := by
      rw [hcomm x.fst y.fst]; exact dualAdd_le_dualAdd_mul_ldiv hcomm y.fst x.fst x.snd
    exact F.mem_of_le (inf_le_inf h₁ h₂) (F.inf_mem hy hx)
  { carrier := dualAddTwistSet i F, inf_mem' := hinf, mul_mem' := hmul, inv_mem' := hinv
    sup_mem' := fun {x y} hx hy ↦ by
      have hdm : x ⊔ y = InvolutiveResiduatedLattice.inv
          (InvolutiveResiduatedLattice.inv x ⊓ InvolutiveResiduatedLattice.inv y) := by
        rw [inv_inf, InvolutiveResiduatedLattice.inv_inv, InvolutiveResiduatedLattice.inv_inv]
      exact hdm ▸ hinv (hinf (hinv hx) (hinv hy))
    one_mem' := by simpa only [mem_dualAddTwistSet_iff, Twist.fst_one, Twist.snd_one] using hf
    ldiv_mem' := fun {x y} hx hy ↦ ldiv_eq_inv_mul x y ▸ hinv (hmul (hinv hy) hx)
    rdiv_mem' := fun {x y} hx hy ↦ rdiv_eq_inv_mul y x ▸ hinv (hmul hy (hinv hx))
    range_twistConucleus_subset' := by
      rintro _ ⟨x, rfl⟩
      rw [mem_dualAddTwistSet_iff, fst_twistConucleus,
        snd_twistConucleus_of_cyclic (hcomm.isCyclicElement i),
        dualAdd_eq_ldiv_ldiv_inv_one, ResiduatedLattice.ldiv_ldiv]
      exact F.mem_of_le (one_dualAdd i ▸ ResiduatedLattice.ldiv_anti_left
        (mul_ldiv_le x.fst (InvolutiveResiduatedLattice.inv 1)) i) hf }
@[simp, grind =] lemma mem_dualAddTwistProduct_iff {hcomm : IsComm L} {i : L}
    {F : Order.PFilter L} {hf : dualAdd 1 i ∈ F} {p : Twist L i} :
    p ∈ dualAddTwistProduct hcomm i F hf ↔ dualAdd p.fst p.snd ∈ F := by rfl

theorem inv_one_le_of_isIntegral (hInt : IsIntegral L) (x : L) :
    InvolutiveResiduatedLattice.inv (1 : L) ≤ x := by
  simpa only [InvolutiveResiduatedLattice.inv_inv] using
    inv_antitone (hInt (InvolutiveResiduatedLattice.inv x))
theorem one_dualAdd_eq_one_of_isIntegral (hInt : IsIntegral L) (i : L) : dualAdd (1 : L) i = 1 :=
  (one_dualAdd i).trans <|
    le_antisymm (hInt _) (one_le_ldiv_iff.mpr (inv_one_le_of_isIntegral hInt i))
theorem one_mem_pfilter_of_isIntegral {M : Type*} [ResiduatedLattice M] (hInt : IsIntegral M)
    (F : Order.PFilter M) : (1 : M) ∈ F :=
  let ⟨x, hx⟩ := F.nonempty; F.mem_of_le (hInt x) hx
private lemma one_dualAdd_mem_of_isIntegral (hInt : IsIntegral L) (i : L) (F : Order.PFilter L) :
    dualAdd 1 i ∈ F := by
  rw [one_dualAdd_eq_one_of_isIntegral hInt i]; exact one_mem_pfilter_of_isIntegral hInt F

/-- The twist-product $\mathrm{Tw}(L, \imath, F)$ over an integral commutative involutive
residuated lattice $L$. -/
def integralDualAddTwistProduct (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    (F : Order.PFilter L) : TwistProduct L (hcomm.isCyclicElement i) :=
  dualAddTwistProduct hcomm i F (one_dualAdd_mem_of_isIntegral hInt i F)
@[simp, grind =] lemma mem_integralDualAddTwistProduct_iff {hcomm : IsComm L} {hInt : IsIntegral L}
    {i : L} {F : Order.PFilter L} {p : Twist L i} :
    p ∈ integralDualAddTwistProduct hcomm hInt i F ↔ dualAdd p.fst p.snd ∈ F := by rfl

/-- Filter recovery: in an integral commutative involutive residuated lattice $L$, $c \in F$ iff
$c = a \oplus b$ for some $(a, b) \in \mathrm{Tw}(L, \imath, F)$. -/
theorem mem_pfilter_iff_exists_dualAddTwist (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    (F : Order.PFilter L) (c : L) :
    c ∈ F ↔ ∃ p ∈ integralDualAddTwistProduct hcomm hInt i F, c = dualAdd p.fst p.snd := by
  refine ⟨fun hc ↦ ?_, fun ⟨p, hp, h⟩ ↦ h ▸ hp⟩
  have hmul : c * InvolutiveResiduatedLattice.inv 1 ≤ i :=
    (ResiduatedLattice.mul_le_mul_right (hInt c) _).trans
      ((one_mul (InvolutiveResiduatedLattice.inv (1 : L))).trans_le
        (inv_one_le_of_isIntegral hInt i))
  exact ⟨Twist.mkOfCyclic (hcomm.isCyclicElement i) c (InvolutiveResiduatedLattice.inv 1) hmul,
    by simpa only [mem_integralDualAddTwistProduct_iff, Twist.fst_mkOfCyclic,
      Twist.snd_mkOfCyclic, dualAdd_inv_one_right] using hc,
    by simp only [Twist.fst_mkOfCyclic, Twist.snd_mkOfCyclic, dualAdd_inv_one_right]⟩
end DualAddTwist

/-! ### 2. Involutive-Image Nelson Conucleus Algebras ($\mathcal{INCA}$) -/

/-- An involutive-image Nelson conucleus algebra (`InvolutiveImageNCA`, member of the variety
$\mathcal{INCA}$) is a commutative Nelson conucleus algebra with least element $\bot$ satisfying
`(IT1)` $\mathbf{n}(\mathbf{n}(\mathbf{n}(x) \backslash \bot) \backslash \bot) = \mathbf{n}(x)$. -/
@[ext]
class InvolutiveImageNCA (A : Type*) extends NelsonConucleusAlgebra A, OrderBot A where
  /-- Commutativity of monoidal multiplication: $x \cdot y = y \cdot x$. -/
  mul_comm : ∀ x y : A, x * y = y * x
  /-- Equation `(IT1)`: $\mathbf{n}(\mathbf{n}(\mathbf{n}(x) \backslash \bot) \backslash \bot) =
  \mathbf{n}(x)$. -/
  conucleus_bot_double_neg :
    ∀ x : A, conucleus (ldiv (conucleus (ldiv (conucleus x) ⊥)) ⊥) = conucleus x

namespace InvolutiveImageNCA
variable {A : Type*} [InvolutiveImageNCA A]
theorem isComm : IsComm A := mul_comm
theorem ldiv_eq_rdiv (x y : A) : ldiv x y = rdiv y x := (isComm (A := A)).ldiv_eq_rdiv x y
theorem le_inv_bot (x : A) : x ≤ InvolutiveResiduatedLattice.inv (⊥ : A) := by
  simpa only [InvolutiveResiduatedLattice.inv_inv] using
    inv_antitone (bot_le : (⊥ : A) ≤ InvolutiveResiduatedLattice.inv x)
theorem inv_bot_eq_ldiv_bot_bot : InvolutiveResiduatedLattice.inv (⊥ : A) = ldiv ⊥ ⊥ :=
  le_antisymm (Order.ResiduatedLatticeSemigroup.le_ldiv_bot_bot _) (le_inv_bot (ldiv ⊥ ⊥))
/-- Canonical `BoundedOrder` structure on an `InvolutiveImageNCA` with $\top = {\sim}\bot$. -/
@[instance_reducible] def toBoundedOrder : BoundedOrder A :=
  { top := InvolutiveResiduatedLattice.inv ⊥, le_top := le_inv_bot }
@[simp, grind =] theorem conucleus_bot : conucleus (⊥ : A) = ⊥ :=
  le_antisymm (conucleus_le ⊥) bot_le
@[simp, grind =] theorem conucleus_ldiv_bot_bot : conucleus (ldiv (⊥ : A) ⊥) = 1 := by
  have h := conucleus_bot_double_neg (1 : A)
  rwa [conucleus_one, ResiduatedLattice.ldiv_one_left, conucleus_bot] at h
@[simp, grind =] theorem conucleus_inv_bot :
    conucleus (InvolutiveResiduatedLattice.inv (⊥ : A)) = 1 := by
  rw [inv_bot_eq_ldiv_bot_bot, conucleus_ldiv_bot_bot]
theorem conucleus_le_one (x : A) : conucleus x ≤ 1 :=
  (conucleus_mono (le_inv_bot x)).trans_eq conucleus_inv_bot
instance instBoundedOrderImage : BoundedOrder (Image A) :=
  { bot := ⟨⊥, conucleus_bot⟩, bot_le x := bot_le (a := x.1)
    top := 1, le_top x := x.2.symm.trans_le (conucleus_le_one x.1) }
@[simp, grind =] lemma val_bot_image : (⊥ : Image A).1 = ⊥ := by rfl
lemma top_image_eq_one : (⊤ : Image A) = 1 := by rfl
@[simp, grind =] lemma toImage_bot_eq_bot : toImage (⊥ : A) = ⊥ := Subtype.ext conucleus_bot
@[simp, grind =] lemma toImage_inv_bot_eq_one :
    toImage (InvolutiveResiduatedLattice.inv (⊥ : A)) = 1 := Subtype.ext conucleus_inv_bot
theorem isComm_image : IsComm (Image A) := fun a b ↦ Subtype.ext (mul_comm a.1 b.1)
theorem isIntegral_image : IsIntegral (Image A) := fun a ↦ le_top (a := a)
theorem isDualizingElement_bot_image : IsDualizingElement (⊥ : Image A) := by
  rw [((isComm_image (A := A)).isCyclicElement (⊥ : Image A)).isDualizingElement_iff_ldiv_ldiv]
  intro a; apply Subtype.ext; change conucleus (ldiv (conucleus (ldiv a.1 ⊥)) ⊥) = a.1
  conv_lhs => rw [← a.2]
  exact (conucleus_bot_double_neg a.1).trans a.2
instance instInvolutiveResiduatedLatticeImage : InvolutiveResiduatedLattice (Image A) :=
  InvolutiveResiduatedLattice.ofCyclicDualizing (⊥ : Image A)
    ((isComm_image (A := A)).isCyclicElement ⊥) isDualizingElement_bot_image
lemma val_inv_image (a : Image A) :
    (InvolutiveResiduatedLattice.inv a).1 = conucleus (ldiv a.1 ⊥) := by rfl
theorem inv_one_image_eq_bot : InvolutiveResiduatedLattice.inv (1 : Image A) = ⊥ :=
  ResiduatedLattice.ldiv_one_left (⊥ : Image A)
theorem inv_inv_image (a : Image A) : ldiv (ldiv a ⊥) ⊥ = a := InvolutiveResiduatedLattice.inv_inv a
end InvolutiveImageNCA

/-! ### 3. Converse Twist Models, Morphisms & Idempotent-Conucleus Example -/

section ConverseTwist
variable {L : Type*} [InvolutiveResiduatedLattice L]

/-- Least element $({\sim}1, 1)$ of $\mathbf{Tw}(L, \imath)$ over integral commutative $L$. -/
@[expose] def twistBot (hcomm : IsComm L) (hInt : IsIntegral L) (i : L) : Twist L i :=
  Twist.mkOfCyclic (hcomm.isCyclicElement i) (InvolutiveResiduatedLattice.inv 1) 1
    ((mul_one (InvolutiveResiduatedLattice.inv (1 : L))).trans_le
      (inv_one_le_of_isIntegral hInt i))

@[simp, grind =] lemma fst_twistBot (hcomm : IsComm L) (hInt : IsIntegral L) (i : L) :
    (twistBot hcomm hInt i).fst = InvolutiveResiduatedLattice.inv 1 := by
  rw [twistBot, Twist.fst_mkOfCyclic]
@[simp, grind =] lemma snd_twistBot (hcomm : IsComm L) (hInt : IsIntegral L) (i : L) :
    (twistBot hcomm hInt i).snd = 1 := by rw [twistBot, Twist.snd_mkOfCyclic]

theorem fst_twistConucleus_ldiv_bot (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    {u : Twist L i} (hu : twistConucleus i u = u) :
    (twistConucleus i (ldiv u (twistBot hcomm hInt i))).fst =
      InvolutiveResiduatedLattice.inv u.fst := by
  have hsnd : u.snd = ldiv u.fst i := by
    conv_lhs => rw [← hu]
    rw [snd_twistConucleus_of_cyclic (hcomm.isCyclicElement i)]
  rw [fst_twistConucleus, Twist.fst_ldiv, fst_twistBot, snd_twistBot, hsnd,
    ResiduatedLattice.rdiv_one_right, ← inv_eq_ldiv_inv_one]
  refine inf_eq_left.mpr ?_; rw [inv_eq_ldiv_inv_one]
  exact ResiduatedLattice.ldiv_mono_right u.fst (inv_one_le_of_isIntegral hInt i)

theorem twistConucleus_bot_double_neg (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    (x : Twist L i) :
    twistConucleus i (ldiv (twistConucleus i (ldiv (twistConucleus i x) (twistBot hcomm hInt i)))
      (twistBot hcomm hInt i)) = twistConucleus i x := by
  have h1 := fst_twistConucleus_ldiv_bot hcomm hInt i (twistConucleus_idem i x)
  have h2 := fst_twistConucleus_ldiv_bot hcomm hInt i
    (twistConucleus_idem i (ldiv (twistConucleus i x) (twistBot hcomm hInt i)))
  rw [h1, fst_twistConucleus, InvolutiveResiduatedLattice.inv_inv] at h2
  exact Twist.ext (by rw [fst_twistConucleus, fst_twistConucleus, h2, fst_twistConucleus])
    (by rw [snd_twistConucleus, snd_twistConucleus, h2, fst_twistConucleus])

/-- Over any integral commutative involutive residuated lattice $L$ and $\imath \in L$,
$\mathbf{Tw}(L, \imath)$ forms an `InvolutiveImageNCA` with least element $({\sim}1, 1)$. -/
@[expose, instance_reducible]
def twistInvolutiveImageNCA (hcomm : IsComm L) (hInt : IsIntegral L) (i : L) :
    InvolutiveImageNCA (Twist L i) :=
  { twistCyclicNCA (hcomm.isCyclicElement i) with
    bot := twistBot hcomm hInt i, mul_comm := Twist.isComm hcomm i
    bot_le := fun x ↦ ⟨inv_one_le_of_isIntegral hInt x.fst, hInt x.snd⟩
    conucleus_bot_double_neg := twistConucleus_bot_double_neg hcomm hInt i }

instance instInvolutiveImageNCAIntegralDualAddTwistProduct (hcomm : IsComm L) (hInt : IsIntegral L)
    (i : L) (F : Order.PFilter L) : InvolutiveImageNCA (integralDualAddTwistProduct hcomm hInt i F)
  where
  bot := ⟨twistBot hcomm hInt i, by
    rw [mem_integralDualAddTwistProduct_iff, fst_twistBot, snd_twistBot, inv_one_dualAdd_left]
    exact one_mem_pfilter_of_isIntegral hInt F⟩
  bot_le x := ⟨inv_one_le_of_isIntegral hInt x.1.fst, hInt x.1.snd⟩
  mul_comm x y := Subtype.ext (Twist.isComm hcomm i x.1 y.1)
  conucleus_bot_double_neg x := Subtype.ext (twistConucleus_bot_double_neg hcomm hInt i x.1)

private lemma fst_val_bot_twistProd (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    (F : Order.PFilter L) :
    ((⊥ : integralDualAddTwistProduct hcomm hInt i F).1).fst = InvolutiveResiduatedLattice.inv 1 :=
  fst_twistBot hcomm hInt i
private lemma snd_val_bot_twistProd (hcomm : IsComm L) (hInt : IsIntegral L) (i : L)
    (F : Order.PFilter L) :
    ((⊥ : integralDualAddTwistProduct hcomm hInt i F).1).snd = 1 := snd_twistBot hcomm hInt i
end ConverseTwist

theorem isIntegral_of_himp_bot_himp_bot {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    (hneg : ∀ x : L, (x ⇨ ⊥) ⇨ ⊥ = x) : IsIntegral L := by
  have hone : (1 : L) = ⊤ := (hneg 1).symm.trans
    ((congrArg (· ⇨ ⊥) (CommResiduatedLattice.one_himp ⊥)).trans
      ResiduatedLattice.ldiv_bot_bot_eq_top)
  exact fun _ ↦ hone ▸ le_top

/-- Any bounded commutative residuated lattice $L$ satisfying $(x \Rightarrow \bot) \Rightarrow
\bot = x$ forms an `InvolutiveImageNCA` with $\mathbf{n}(x) = x$ and ${\sim}x = x \Rightarrow
\bot$. -/
@[expose, instance_reducible]
def commBoundedBotToINCA {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    (hneg : ∀ x : L, (x ⇨ ⊥) ⇨ ⊥ = x) : InvolutiveImageNCA L :=
  let hcyc := CommResiduatedLattice.isCyclicElement (⊥ : L)
  { InvolutiveResiduatedLattice.ofCyclicDualizing (⊥ : L) hcyc
      (hcyc.isDualizingElement_iff_ldiv_ldiv.mpr hneg) with
    bot := ⊥, bot_le := fun _ ↦ bot_le, conucleus := id
    isNelsonConucleus := isNelsonConucleus_iff.mpr ⟨isWeakUnitalConucleus_iff.mpr
      ⟨ResiduatedLatticeSemigroup.isWeakConucleus_iff.mpr
        ⟨⟨monotone_id, fun _ ↦ rfl, fun _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl⟩,
        fun x ↦ ⟨one_mul x, mul_one x⟩⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_sup_left⟩
    mul_comm := CommMonoid.mul_comm, conucleus_bot_double_neg := hneg }

/-- Bundled homomorphism in the variety $\mathcal{INCA}$, extending `NCAHom` with $f(\bot)=\bot$. -/
structure INCAHom (A B : Type*) [InvolutiveImageNCA A] [InvolutiveImageNCA B]
    extends NCAHom A B where
  /-- Preservation of the least element: $f(\bot) = \bot$. -/
  map_bot' : toFun ⊥ = ⊥
namespace INCAHom
variable {A B C : Type*} [InvolutiveImageNCA A] [InvolutiveImageNCA B] [InvolutiveImageNCA C]
instance instFunLike : FunLike (INCAHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact NCAHom.ext (congrFun h)
@[ext] theorem ext {f g : INCAHom A B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma toNCAHom_apply (f : INCAHom A B) (x : A) : f.toNCAHom x = f x := by rfl
@[simp, grind =] theorem map_inv (f : INCAHom A B) (x : A) :
    f (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (f x) := f.map_inv' x
@[simp, grind =] theorem map_conucleus (f : INCAHom A B) (x : A) :
    f (conucleus x) = conucleus (f x) := f.map_conucleus' x
@[simp, grind =] theorem map_bot (f : INCAHom A B) : f ⊥ = ⊥ := f.map_bot'
variable (A) in
/-- Identity $\mathcal{INCA}$-homomorphism on `A`. -/
protected def id : INCAHom A A := { NCAHom.id A with map_bot' := NCAHom.id_apply ⊥ }
@[simp, grind =] theorem id_apply (x : A) : INCAHom.id A x = x := NCAHom.id_apply x
/-- Composition of $\mathcal{INCA}$-homomorphisms. -/
def comp (g : INCAHom B C) (f : INCAHom A B) : INCAHom A C :=
  { g.toNCAHom.comp f.toNCAHom with
    map_bot' := (NCAHom.comp_apply g.toNCAHom f.toNCAHom ⊥).trans <| by
      rw [f.toNCAHom_apply, f.map_bot, g.toNCAHom_apply, g.map_bot] }
@[simp, grind =] theorem comp_apply (g : INCAHom B C) (f : INCAHom A B) (x : A) :
    g.comp f x = g (f x) := NCAHom.comp_apply g.toNCAHom f.toNCAHom x
@[simp] theorem comp_id (f : INCAHom A B) : f.comp (INCAHom.id A) = f := ext fun _ ↦ by simp
@[simp] theorem id_comp (f : INCAHom A B) : (INCAHom.id B).comp f = f := ext fun _ ↦ by simp
end INCAHom
/-- Bundled isomorphism in the variety $\mathcal{INCA}$, extending `NCAEquiv` with
$e(\bot) = \bot$. -/
structure INCAEquiv (A B : Type*) [InvolutiveImageNCA A] [InvolutiveImageNCA B]
    extends NCAEquiv A B where
  /-- Preservation of the least element: $e(\bot) = \bot$. -/
  map_bot' : toFun ⊥ = ⊥
namespace INCAEquiv
variable {A B : Type*} [InvolutiveImageNCA A] [InvolutiveImageNCA B]
instance instEquivLike : EquivLike (INCAEquiv A B) A B :=
  { coe e := e.toFun, inv e := e.invFun, left_inv e := e.left_inv, right_inv e := e.right_inv
    coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact NCAEquiv.ext (congrFun h₁) }
@[ext] theorem ext {e₁ e₂ : INCAEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `INCAHom` of an `INCAEquiv`. -/
def toINCAHom (e : INCAEquiv A B) : INCAHom A B :=
  { e.toNCAEquiv.toNCAHom with
    map_bot' := (NCAEquiv.toNCAHom_apply e.toNCAEquiv ⊥).trans e.map_bot' }
@[simp, grind =] lemma toINCAHom_apply (e : INCAEquiv A B) (x : A) : e.toINCAHom x = e x :=
  NCAEquiv.toNCAHom_apply e.toNCAEquiv x
@[simp, grind =] theorem map_bot (e : INCAEquiv A B) : e ⊥ = ⊥ := e.map_bot'
/-- Inverse $\mathcal{INCA}$-isomorphism. -/
def symm (e : INCAEquiv A B) : INCAEquiv B A :=
  { e.toNCAEquiv.symm with
    map_bot' := EquivLike.injective e.toNCAEquiv <| by
      change e.toNCAEquiv (e.toNCAEquiv.symm ⊥) = e ⊥; rw [NCAEquiv.apply_symm_apply, e.map_bot] }
@[simp, grind =] theorem symm_apply_apply (e : INCAEquiv A B) (x : A) : e.symm (e x) = x :=
  NCAEquiv.symm_apply_apply e.toNCAEquiv x
@[simp, grind =] theorem apply_symm_apply (e : INCAEquiv A B) (y : B) : e (e.symm y) = y :=
  NCAEquiv.apply_symm_apply e.toNCAEquiv y
/-- Construct an `INCAEquiv` from a bijective `INCAHom`. -/
noncomputable def ofBijective (f : INCAHom A B) (hf : Function.Bijective f) : INCAEquiv A B :=
  { InvolutiveResiduatedLatticeEquiv.ofBijective f.toInvolutiveResiduatedLatticeHom hf with
    map_conucleus' := f.map_conucleus, map_bot' := f.map_bot }
@[simp, grind =] theorem ofBijective_apply (f : INCAHom A B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := by rfl
end INCAEquiv

/-- Given a bounded commutative residuated lattice $L$ satisfying $(x \Rightarrow \bot) \Rightarrow
\bot = x$, the map $x \mapsto (x, x \Rightarrow \bot)$ embeds $L$ into $\mathbf{Tw}(L, \bot)$. -/
def commBoundedBotEmbedTwist {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    (hneg : ∀ x : L, (x ⇨ ⊥) ⇨ ⊥ = x) :
    @INCAHom L (Twist L ⊥) (commBoundedBotToINCA hneg)
      (@twistInvolutiveImageNCA L (commBoundedBotToINCA hneg).toInvolutiveResiduatedLattice
        (commBoundedBotToINCA hneg).isComm (isIntegral_of_himp_bot_himp_bot hneg) ⊥) :=
  let instL : InvolutiveImageNCA L := commBoundedBotToINCA hneg
  let hInt := isIntegral_of_himp_bot_himp_bot hneg
  let _ : InvolutiveImageNCA L := instL
  let _ : InvolutiveImageNCA (Twist L ⊥) := twistInvolutiveImageNCA instL.isComm hInt ⊥
  let fn : L → Twist L ⊥ := fun x ↦
    Twist.mkOfComm x (x ⇨ ⊥) (CommResiduatedLattice.mul_himp_le x ⊥)
  have hmul : ∀ x y : L, fn (x * y) = fn x * fn y := fun x y ↦ Twist.ext rfl <| by
    change (x * y) ⇨ ⊥ = (x ⇨ (y ⇨ ⊥)) ⊓ (y ⇨ (x ⇨ ⊥))
    have h1 : x ⇨ (y ⇨ ⊥) = (x * y) ⇨ ⊥ := by
      rw [mul_comm x y]; exact ResiduatedLattice.ldiv_ldiv y x ⊥
    have h2 : y ⇨ (x ⇨ ⊥) = (x * y) ⇨ ⊥ := ResiduatedLattice.ldiv_ldiv x y ⊥
    rw [h1, h2, inf_idem]
  { InvolutiveResiduatedLatticeHom.ofMulInv fn
      (fun x y ↦ Twist.ext rfl (ResiduatedLattice.sup_ldiv x y ⊥))
      (fun x y ↦ Twist.ext rfl (inv_inf x y)) hmul
      (Twist.ext rfl (CommResiduatedLattice.one_himp ⊥)) (fun x ↦ Twist.ext rfl (hneg x)) with
    map_conucleus' := fun x ↦ Twist.ext
      (by change x = (twistConucleus ⊥ (fn x)).fst; exact (fst_twistConucleus ⊥ (fn x)).symm)
      (by change x ⇨ ⊥ = (twistConucleus ⊥ (fn x)).snd
          rw [snd_twistConucleus_of_cyclic (CommResiduatedLattice.isCyclicElement ⊥)]; rfl)
    map_bot' := Twist.ext
      (by change (⊥ : L) = (twistBot instL.isComm hInt ⊥).fst
          rw [fst_twistBot]; exact (CommResiduatedLattice.one_himp ⊥).symm)
      (by change (⊥ : L) ⇨ ⊥ = (twistBot instL.isComm hInt ⊥).snd
          rw [snd_twistBot, ← hneg 1, CommResiduatedLattice.one_himp]) }

theorem commBoundedBotEmbedTwist_spec {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    (hneg : ∀ x : L, (x ⇨ ⊥) ⇨ ⊥ = x) :
    (∀ x : L, (commBoundedBotEmbedTwist hneg x).fst = x ∧
      (commBoundedBotEmbedTwist hneg x).snd = x ⇨ ⊥) ∧
      Function.Injective (commBoundedBotEmbedTwist hneg) := by
  have hc : ∀ x : L, (commBoundedBotEmbedTwist hneg x).fst = x ∧
      (commBoundedBotEmbedTwist hneg x).snd = x ⇨ ⊥ := fun _ ↦ ⟨rfl, rfl⟩
  exact ⟨hc, fun x y h ↦ (hc x).1.symm.trans ((congrArg Twist.fst h).trans (hc y).1)⟩

/-! ### 4. Filter Formulas and Lemma `\label{filterform}` -/

/-- The subset $F_A^{\bot} = \{\mathbf{n}(\mathbf{n}(\mathbf{n}(x) \backslash \bot) \backslash
{\sim}x) : x \in A\} \subseteq A_{\mathbf{n}}$ on a lower-bounded `NelsonConucleusAlgebra`. -/
def botFilterFormulaSet (A : Type*) [NelsonConucleusAlgebra A] [OrderBot A] : Set (Image A) :=
  {u | ∃ x : A,
    u = toImage (ldiv (conucleus (ldiv (conucleus x) ⊥)) (InvolutiveResiduatedLattice.inv x))}

theorem botFilterFormulaSet_subset_zeroConucleusInvSet (A : Type*) [NelsonConucleusAlgebra A]
    [OrderBot A] :
    botFilterFormulaSet A ⊆ {u : Image A |
      ∃ z : A, conucleus z = ⊥ ∧ u = toImage (InvolutiveResiduatedLattice.inv z)} := by
  rintro _ ⟨x, rfl⟩; refine ⟨x * conucleus (ldiv (conucleus x) ⊥), ?_, Subtype.ext ?_⟩
  · have hmul_bot : conucleus x * ldiv (conucleus x) ⊥ = ⊥ :=
      le_antisymm (mul_ldiv_le (conucleus x) ⊥) bot_le
    calc conucleus (x * conucleus (ldiv (conucleus x) ⊥))
        = conucleus x * conucleus (conucleus (ldiv (conucleus x) ⊥)) := conucleus_mul _ _
      _ = conucleus (conucleus x) * conucleus (ldiv (conucleus x) ⊥) := by
          rw [conucleus_idem, conucleus_idem]
      _ = conucleus (conucleus x * ldiv (conucleus x) ⊥) :=
          (conucleus_mul (conucleus x) (ldiv (conucleus x) ⊥)).symm
      _ = conucleus ⊥ := by rw [hmul_bot]
      _ = ⊥ := le_antisymm (conucleus_le ⊥) bot_le
  · change conucleus (ldiv (conucleus (ldiv (conucleus x) ⊥))
      (InvolutiveResiduatedLattice.inv x)) = conucleus _
    rw [ldiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv]

theorem isIntegral_image_iff_conucleus_ldiv_bot_bot_eq_one (A : Type*) [NelsonConucleusAlgebra A]
    [OrderBot A] : IsIntegral (Image A) ↔ conucleus (ldiv (⊥ : A) ⊥) = 1 := by
  refine ⟨fun hInt ↦ le_antisymm (hInt (toImage (ldiv ⊥ ⊥))) ?_, fun h1 u ↦ ?_⟩
  · rw [← conucleus_one (A := A)]; exact conucleus_mono (one_le_ldiv_iff.mpr le_rfl)
  · change u.1 ≤ 1; rw [← u.2, ← h1]
    exact conucleus_mono (Order.ResiduatedLatticeSemigroup.le_ldiv_bot_bot u.1)

theorem botFilterFormulaSet_eq_zeroConucleusInvSet_of_isIntegral_image (A : Type*)
    [NelsonConucleusAlgebra A] [OrderBot A] (hInt : IsIntegral (Image A)) :
    botFilterFormulaSet A = {u : Image A |
      ∃ z : A, conucleus z = ⊥ ∧ u = toImage (InvolutiveResiduatedLattice.inv z)} := by
  refine Set.Subset.antisymm (botFilterFormulaSet_subset_zeroConucleusInvSet A) ?_
  have h1 := (isIntegral_image_iff_conucleus_ldiv_bot_bot_eq_one A).mp hInt
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, by rw [hz, h1, ResiduatedLattice.ldiv_one_left]⟩

/-- Counterexample showing that without integrality of `Image A`, equality in Lemma
`\label{filterform}` fails on $\mathbf{Tw}(\mathbf{S}_3, e)$ at $z = (0, e)$. -/
theorem not_botFilterFormulaSet_eq_zeroConucleusInvSet_sugihara :
    let inst := twistCyclicNCA (CommResiduatedLattice.isCyclicElement SugiharaThree.unit)
    @botFilterFormulaSet (Twist SugiharaThree .unit) inst inferInstance ≠
      {u : @Image (Twist SugiharaThree .unit) inst | ∃ z : Twist SugiharaThree .unit,
        @conucleus _ inst z = ⊥ ∧
          u = @toImage _ inst (InvolutiveResiduatedLattice.inv z)} := by
  intro inst heq
  let _ : NelsonConucleusAlgebra (Twist SugiharaThree .unit) := inst
  let z₀ : Twist SugiharaThree .unit := ⟨.zero, .unit, by decide⟩
  have hz₀ : conucleus z₀ = ⊥ := Twist.ext
    (by rw [twistCyclicNCA_conucleus, fst_twistConucleus, Twist.fst_bot]; rfl)
    (by rw [twistCyclicNCA_conucleus, snd_twistConucleus, Twist.snd_bot]; decide)
  have hmem : toImage (InvolutiveResiduatedLattice.inv z₀) ∈
      botFilterFormulaSet (Twist SugiharaThree .unit) := heq.symm ▸ ⟨z₀, hz₀, rfl⟩
  rcases hmem with ⟨⟨a, b, hab⟩, hx⟩
  have hfst := congrArg (fun u ↦ u.1.fst) hx
  change (twistConucleus SugiharaThree.unit (InvolutiveResiduatedLattice.inv z₀)).fst =
    (twistConucleus SugiharaThree.unit (ldiv (twistConucleus SugiharaThree.unit
      (ldiv (twistConucleus SugiharaThree.unit ⟨a, b, hab⟩) ⊥))
      (InvolutiveResiduatedLattice.inv ⟨a, b, hab⟩))).fst at hfst
  simp only [z₀, fst_twistConucleus, snd_twistConucleus, Twist.fst_ldiv, Twist.fst_inv,
    Twist.snd_inv, Twist.fst_bot, Twist.snd_bot] at hfst
  cases a <;> cases b <;> exact absurd hfst (by decide)

/-- The canonical filter subset $F_A = \{\mathbf{n}(x) \oplus \mathbf{n}({\sim}x) : x \in A\}
\subseteq \mathbf{L}_A$ of an `InvolutiveImageNCA`. -/
def incaFilterSet (A : Type*) [InvolutiveImageNCA A] : Set (Image A) :=
  {u | ∃ x : A, u = dualAdd (toImage x) (toImage (InvolutiveResiduatedLattice.inv x))}
lemma incaFilterSet_def (A : Type*) [InvolutiveImageNCA A] :
    incaFilterSet A = {u : Image A |
      ∃ x : A, u = dualAdd (toImage x) (toImage (InvolutiveResiduatedLattice.inv x))} := by rfl
@[simp, grind =] lemma mem_incaFilterSet_iff {A : Type*} [InvolutiveImageNCA A] {u : Image A} :
    u ∈ incaFilterSet A ↔
      ∃ x : A, u = dualAdd (toImage x) (toImage (InvolutiveResiduatedLattice.inv x)) := by rfl

theorem dualAdd_toImage_inv_eq {A : Type*} [InvolutiveImageNCA A] (x : A) :
    dualAdd (toImage x) (toImage (InvolutiveResiduatedLattice.inv x)) =
        ldiv (InvolutiveResiduatedLattice.inv (toImage x))
          (toImage (InvolutiveResiduatedLattice.inv x)) ∧
      ldiv (InvolutiveResiduatedLattice.inv (toImage x))
          (toImage (InvolutiveResiduatedLattice.inv x)) =
        ldiv (ldiv (toImage x) ⊥) (toImage (InvolutiveResiduatedLattice.inv x)) ∧
      ldiv (ldiv (toImage x) ⊥) (toImage (InvolutiveResiduatedLattice.inv x)) =
        toImage (wldiv (wldiv x ⊥) (InvolutiveResiduatedLattice.inv x)) ∧
      toImage (wldiv (wldiv x ⊥) (InvolutiveResiduatedLattice.inv x)) =
        toImage (ldiv (conucleus (ldiv (conucleus x) ⊥))
          (InvolutiveResiduatedLattice.inv x)) := by
  refine ⟨dualAdd_eq_ldiv_inv _ _, rfl, ?_, by rw [wldiv_def, wldiv_def]⟩
  rw [← InvolutiveImageNCA.toImage_bot_eq_bot, ← toImage_wldiv, ← toImage_wldiv]

/-- In any `InvolutiveImageNCA`, $F_A = \{\mathbf{n}({\sim}z) : z \in A,\; \mathbf{n}(z)=\bot\}$. -/
theorem incaFilterSet_eq (A : Type*) [InvolutiveImageNCA A] :
    incaFilterSet A = {u : Image A |
      ∃ z : A, conucleus z = ⊥ ∧ u = toImage (InvolutiveResiduatedLattice.inv z)} := by
  have hbot : incaFilterSet A = botFilterFormulaSet A := by
    ext u; refine exists_congr fun x ↦ ?_
    have hd := dualAdd_toImage_inv_eq x; rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  exact hbot.trans <| botFilterFormulaSet_eq_zeroConucleusInvSet_of_isIntegral_image A
    InvolutiveImageNCA.isIntegral_image

/-! ### 5. Representation Theorem for $\mathcal{INCA}$ -/

/-- For every `InvolutiveImageNCA` $A$, the set $F_A \subseteq \mathbf{L}_A$ is a lattice filter. -/
theorem isPFilter_incaFilterSet (A : Type*) [InvolutiveImageNCA A] :
    Order.IsPFilter (incaFilterSet A) := by
  have hchar := incaFilterSet_eq A
  have hone : (1 : Image A) ∈ incaFilterSet A :=
    hchar ▸ ⟨⊥, InvolutiveImageNCA.conucleus_bot, InvolutiveImageNCA.toImage_inv_bot_eq_one.symm⟩
  have hinf : ∀ {a b : Image A}, a ∈ incaFilterSet A → b ∈ incaFilterSet A →
      a ⊓ b ∈ incaFilterSet A := fun {a b} ha hb ↦ by
    rw [hchar] at ha hb ⊢; rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
    exact ⟨x ⊔ y, by rw [conucleus_sup, hx, hy, sup_idem], by rw [inv_sup, toImage_inf]⟩
  have hup : ∀ {a b : Image A}, a ≤ b → a ∈ incaFilterSet A → b ∈ incaFilterSet A :=
    fun {a b} hab ha ↦ by
      rw [hchar] at ha ⊢; rcases ha with ⟨x, hx, rfl⟩
      refine ⟨InvolutiveResiduatedLattice.inv b.1 ⊓ x,
        le_antisymm ((conucleus_mono inf_le_right).trans_eq hx) bot_le, ?_⟩
      rw [inv_inf, InvolutiveResiduatedLattice.inv_inv, toImage_sup,
        show toImage b.1 = b from Subtype.ext b.2, sup_eq_left.mpr hab]
  exact Order.IsPFilter.of_def ⟨1, hone⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩) hup

/-- Bundled lattice filter $F_A$ (`Order.PFilter (Image A)`) of an `InvolutiveImageNCA`. -/
def incaPFilter (A : Type*) [InvolutiveImageNCA A] : Order.PFilter (Image A) :=
  (isPFilter_incaFilterSet A).toPFilter
@[simp, grind =] lemma mem_incaPFilter_iff {A : Type*} [InvolutiveImageNCA A] {u : Image A} :
    u ∈ incaPFilter A ↔ u ∈ incaFilterSet A := by rfl
theorem one_dualAdd_invOneImage_mem_incaPFilter (A : Type*) [InvolutiveImageNCA A] :
    dualAdd (1 : Image A) invOneImage ∈ incaPFilter A :=
  ⟨1, by rw [toImage_one]; exact congrArg (dualAdd (1 : Image A)) (Subtype.ext val_invOneImage)⟩

/-- Canonical twist-product $\mathbf{Tw}(\mathbf{L}_A, \imath, F_A)$ of an `InvolutiveImageNCA`. -/
abbrev incaTwistProduct (A : Type*) [InvolutiveImageNCA A] :
    TwistProduct (Image A) isCyclicElement_invOneImage :=
  integralDualAddTwistProduct (InvolutiveImageNCA.isComm_image (A := A))
    (InvolutiveImageNCA.isIntegral_image (A := A)) (invOneImage (A := A)) (incaPFilter A)

/-- For every `InvolutiveImageNCA` $A$, $\phi_A[A] = \mathrm{Tw}(\mathbf{L}_A, \imath, F_A)$. -/
theorem range_ncaPhi_eq_integralDualAddTwistProduct (A : Type*) [InvolutiveImageNCA A] :
    Set.range (ncaPhi A) = (incaTwistProduct A : Set (Twist (Image A) invOneImage)) := by
  ext p; simp only [Set.mem_range, SetLike.mem_coe, mem_integralDualAddTwistProduct_iff,
    mem_incaPFilter_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [show (ncaPhi A x).fst = toImage x from Subtype.ext (val_fst_ncaPhi x),
      show (ncaPhi A x).snd = toImage (InvolutiveResiduatedLattice.inv x) from
        Subtype.ext (val_snd_ncaPhi x)]
    exact ⟨x, rfl⟩
  · intro hp; rw [incaFilterSet_eq] at hp; rcases hp with ⟨w, hw0, hw⟩
    let a : Image A := p.fst; let b : Image A := p.snd
    have hab_le : a ≤ toImage (InvolutiveResiduatedLattice.inv b.1) := by
      have hxy : a.1 * b.1 ≤ (invOneImage (A := A)).1 := le_sup_left.trans p.mul_sup_mul_le
      have hmul : b.1 * a.1 ≤ InvolutiveResiduatedLattice.inv (1 : A) := by
        rw [InvolutiveImageNCA.mul_comm b.1 a.1]
        exact hxy.trans ((val_invOneImage (A := A)).trans_le
          (conucleus_le (InvolutiveResiduatedLattice.inv (1 : A))))
      change a.1 ≤ conucleus (InvolutiveResiduatedLattice.inv b.1); rw [← a.2]
      exact conucleus_mono (inv_eq_ldiv_inv_one b.1 ▸ (mul_le_iff_le_ldiv b.1 a.1 _).mp hmul)
    let u : A := conucleus (ldiv a.1 ⊥)
    have hu_img : toImage u = InvolutiveResiduatedLattice.inv a :=
      Subtype.ext (conucleus_idem (ldiv a.1 ⊥))
    let z : A := ldiv u w ⊓ InvolutiveResiduatedLattice.inv b.1
    have hfst : toImage z = a := by
      have huw : ldiv u w = wldiv u w := by rw [wldiv_def, conucleus_idem]
      rw [show z = wldiv u w ⊓ InvolutiveResiduatedLattice.inv b.1 by rw [← huw],
        toImage_inf, toImage_wldiv, hu_img, show toImage w = ⊥ from Subtype.ext hw0,
        ← InvolutiveImageNCA.inv_one_image_eq_bot, ← inv_eq_ldiv_inv_one,
        InvolutiveResiduatedLattice.inv_inv]
      exact inf_eq_left.mpr hab_le
    have hsnd : toImage (InvolutiveResiduatedLattice.inv z) = b := by
      have hinvz : InvolutiveResiduatedLattice.inv z =
          u * InvolutiveResiduatedLattice.inv w ⊔ b.1 := by
        change InvolutiveResiduatedLattice.inv (ldiv u w ⊓ InvolutiveResiduatedLattice.inv b.1) = _
        rw [inv_inf, InvolutiveResiduatedLattice.inv_inv, ldiv_eq_inv_mul,
          InvolutiveResiduatedLattice.inv_inv, InvolutiveImageNCA.mul_comm]
      rw [hinvz, toImage_sup, toImage_mul, hu_img, ← hw, show toImage b.1 = b from Subtype.ext b.2]
      exact sup_eq_right.mpr (dualAdd_eq_ldiv_inv a b ▸ mul_ldiv_le _ b)
    exact ⟨z, Twist.ext ((Subtype.ext (val_fst_ncaPhi z)).trans hfst)
      ((Subtype.ext (val_snd_ncaPhi z)).trans hsnd)⟩

/-- Canonical $\mathcal{INCA}$-homomorphism $A \to \mathbf{Tw}(\mathbf{L}_A, \imath, F_A)$. -/
def incaToDualAddTwistHom (A : Type*) [InvolutiveImageNCA A] : INCAHom A (incaTwistProduct A) :=
  let φ := ncaPhi A
  have hmem : ∀ x : A, φ x ∈ incaTwistProduct A := fun x ↦ by
    rw [← SetLike.mem_coe, ← range_ncaPhi_eq_integralDualAddTwistProduct A]; exact ⟨x, rfl⟩
  { toFun := fun x ↦ ⟨φ x, hmem x⟩, map_one' := Subtype.ext φ.map_one
    map_sup' := fun x y ↦ Subtype.ext (φ.map_sup x y)
    map_inf' := fun x y ↦ Subtype.ext (φ.map_inf x y)
    map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x y)
    map_ldiv' := fun x y ↦ Subtype.ext (φ.map_ldiv x y)
    map_rdiv' := fun x y ↦ Subtype.ext (φ.map_rdiv x y)
    map_inv' := fun x ↦ Subtype.ext (φ.map_inv x)
    map_conucleus' := fun x ↦ Subtype.ext (φ.map_conucleus x)
    map_bot' := Subtype.ext <| Twist.ext
      (Subtype.ext <| by
        rw [val_fst_ncaPhi, fst_val_bot_twistProd, InvolutiveImageNCA.conucleus_bot,
          InvolutiveImageNCA.inv_one_image_eq_bot, InvolutiveImageNCA.val_bot_image])
      (Subtype.ext <| by rw [val_snd_ncaPhi, snd_val_bot_twistProd,
        InvolutiveImageNCA.conucleus_inv_bot]; rfl) }
@[simp, grind =] lemma val_incaToDualAddTwistHom_apply {A : Type*} [InvolutiveImageNCA A] (x : A) :
    (incaToDualAddTwistHom A x).1 = ncaPhi A x := by rfl

/-- Representation theorem for $\mathcal{INCA}$: every `InvolutiveImageNCA` $A$ is isomorphic in
$\mathcal{INCA}$ to $\mathbf{Tw}(\mathbf{L}_A, \imath, F_A)$. -/
noncomputable def incaEquivDualAddTwist (A : Type*) [InvolutiveImageNCA A] :
    INCAEquiv A (incaTwistProduct A) :=
  INCAEquiv.ofBijective (incaToDualAddTwistHom A)
    ⟨fun _ _ h ↦ ncaPhi_injective A (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
      have hp' : p ∈ (incaTwistProduct A : Set _) := hp
      rw [← range_ncaPhi_eq_integralDualAddTwistProduct A] at hp'
      rcases hp' with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩⟩
@[simp, grind =] lemma val_incaEquivDualAddTwist_apply {A : Type*} [InvolutiveImageNCA A] (x : A) :
    (incaEquivDualAddTwist A x).1 = ncaPhi A x := by rfl

/-! ### 6. Categorical Equivalence and Non-Term-Definable Witness -/

section CategoricalEquivalence
open CategoryTheory
/-- Bundled object $(\mathbf{A}, \mathbf{n}, \bot)$ of the category $\mathcal{INCA}$. -/
structure INCAObj where
  /-- Underlying carrier type of the involutive-image Nelson conucleus algebra. -/
  carrier : Type u
  /-- `InvolutiveImageNCA` instance on `carrier`. -/
  [instINCA : InvolutiveImageNCA carrier]
namespace INCAObj
instance instCoeSort : CoeSort INCAObj.{u} (Type u) := ⟨INCAObj.carrier⟩
instance instInvolutiveImageNCACarrier (X : INCAObj.{u}) : InvolutiveImageNCA X.carrier :=
  X.instINCA
instance instCategory : Category.{u, u + 1} INCAObj.{u} :=
  { Hom X Y := INCAHom X.carrier Y.carrier, id X := INCAHom.id X.carrier
    comp f g := INCAHom.comp g f, id_comp _ := INCAHom.comp_id _, comp_id _ := INCAHom.id_comp _
    assoc _ _ _ := INCAHom.ext fun _ ↦ by simp }
instance instFunLikeHom (X Y : INCAObj.{u}) : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  INCAHom.instFunLike
@[ext] theorem hom_ext {X Y : INCAObj.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f x = g x) :
    f = g := INCAHom.ext h
@[simp] lemma id_eq (X : INCAObj.{u}) : (𝟙 X : X ⟶ X) = INCAHom.id X.carrier := by rfl
@[simp] lemma comp_eq {X Y Z : INCAObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = INCAHom.comp g f := by rfl
end INCAObj

/-- Promote an `INCAEquiv` between object carriers to a categorical isomorphism in `INCAObj`. -/
def INCAEquiv.toIso {X Y : INCAObj.{u}} (e : INCAEquiv X.carrier Y.carrier) : X ≅ Y :=
  { hom := e.toINCAHom, inv := e.symm.toINCAHom
    hom_inv_id := by apply INCAHom.ext; intro x; simp
    inv_hom_id := by apply INCAHom.ext; intro y; simp }

/-- Morphism $(L, \imath_1, F_1) \to (M, \imath_2, F_2)$ between pointed filtered involutive
residuated lattices. -/
structure CyclicIFHom (L M : Type*) [InvolutiveResiduatedLattice L]
    [InvolutiveResiduatedLattice M] (i : L) (j : M) (F : Order.PFilter L) (G : Order.PFilter M)
    extends InvolutiveResiduatedLatticeHom L M where
  /-- Preservation of the distinguished constant: $f(\imath_1) = \imath_2$. -/
  map_cyclic' : toFun i = j
  /-- Filter compatibility: $f[F_1] \subseteq F_2$. -/
  map_pfilter' : ∀ {a : L}, a ∈ F → toFun a ∈ G

namespace CyclicIFHom
variable {L M N : Type*} [InvolutiveResiduatedLattice L] [InvolutiveResiduatedLattice M]
  [InvolutiveResiduatedLattice N] {i : L} {j : M} {k : N}
  {F : Order.PFilter L} {G : Order.PFilter M} {H : Order.PFilter N}
instance instFunLike : FunLike (CyclicIFHom L M i j F G) L M :=
  { coe f := f.toFun, coe_injective f g h := by
      cases f; cases g; congr; exact InvolutiveResiduatedLatticeHom.ext (congrFun h) }
@[ext] theorem ext {f g : CyclicIFHom L M i j F G} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- Underlying `CyclicRLHom` of a `CyclicIFHom`. -/
def toCyclicRLHom (f : CyclicIFHom L M i j F G) : CyclicRLHom L M i j :=
  { f.toResiduatedLatticeHom with map_cyclic' := f.map_cyclic' }
@[simp, grind =] lemma toCyclicRLHom_apply (f : CyclicIFHom L M i j F G) (x : L) :
    f.toCyclicRLHom x = f x := by rfl
@[simp, grind =] theorem map_one (f : CyclicIFHom L M i j F G) : f 1 = 1 := f.map_one'
@[simp, grind =] theorem map_inv (f : CyclicIFHom L M i j F G) (x : L) :
    f (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (f x) := f.map_inv' x
@[simp, grind =] theorem map_dualAdd (f : CyclicIFHom L M i j F G) (x y : L) :
    f (dualAdd x y) = dualAdd (f x) (f y) := f.toInvolutiveResiduatedLatticeHom.map_dualAdd x y
@[simp, grind =] theorem map_cyclic (f : CyclicIFHom L M i j F G) : f i = j := f.map_cyclic'
theorem map_pfilter (f : CyclicIFHom L M i j F G) {a : L} (ha : a ∈ F) : f a ∈ G :=
  f.map_pfilter' ha
variable (L i F) in
/-- Identity morphism on $(L, \imath, F)$. -/
protected def id : CyclicIFHom L L i i F F :=
  { InvolutiveResiduatedLatticeHom.id L with map_cyclic' := rfl, map_pfilter' := fun ha ↦ ha }
@[simp, grind =] theorem id_apply (x : L) : CyclicIFHom.id L i F x = x := by rfl
/-- Composition of `CyclicIFHom` morphisms. -/
def comp (g : CyclicIFHom M N j k G H) (f : CyclicIFHom L M i j F G) : CyclicIFHom L N i k F H :=
  { g.toInvolutiveResiduatedLatticeHom.comp f.toInvolutiveResiduatedLatticeHom with
    map_cyclic' := by change g (f i) = k; rw [f.map_cyclic, g.map_cyclic]
    map_pfilter' := fun ha ↦ g.map_pfilter (f.map_pfilter ha) }
@[simp, grind =] theorem comp_apply (g : CyclicIFHom M N j k G H) (f : CyclicIFHom L M i j F G)
    (x : L) : g.comp f x = g (f x) := by rfl
end CyclicIFHom
/-- Isomorphism between pointed filtered involutive residuated lattices. -/
structure CyclicIFEquiv (L M : Type*) [InvolutiveResiduatedLattice L]
    [InvolutiveResiduatedLattice M] (i : L) (j : M) (F : Order.PFilter L) (G : Order.PFilter M)
    extends InvolutiveResiduatedLatticeEquiv L M where
  /-- Preservation of the distinguished constant: $e(\imath_1) = \imath_2$. -/
  map_cyclic' : toFun i = j
  /-- Exact filter correspondence: $a \in F_1 \iff e(a) \in F_2$. -/
  mem_pfilter_iff' : ∀ a : L, a ∈ F ↔ toFun a ∈ G
namespace CyclicIFEquiv
variable {L M : Type*} [InvolutiveResiduatedLattice L] [InvolutiveResiduatedLattice M]
  {i : L} {j : M} {F : Order.PFilter L} {G : Order.PFilter M}
/-- Forward `CyclicIFHom` of a `CyclicIFEquiv`. -/
def toCyclicIFHom (e : CyclicIFEquiv L M i j F G) : CyclicIFHom L M i j F G :=
  { e.toInvolutiveResiduatedLatticeEquiv.toInvolutiveResiduatedLatticeHom with
    map_cyclic' := e.map_cyclic', map_pfilter' := fun ha ↦ (e.mem_pfilter_iff' _).mp ha }
@[simp, grind =] lemma toCyclicIFHom_apply (e : CyclicIFEquiv L M i j F G) (x : L) :
    e.toCyclicIFHom x = e.toInvolutiveResiduatedLatticeEquiv x := by rfl
/-- Inverse `CyclicIFEquiv`. -/
def symm (e : CyclicIFEquiv L M i j F G) : CyclicIFEquiv M L j i G F :=
  have hr : ∀ y : M, e.toInvolutiveResiduatedLatticeEquiv
      (e.toInvolutiveResiduatedLatticeEquiv.symm y) = y := e.right_inv
  have heq : ∀ x : L, e.toFun x = e.toInvolutiveResiduatedLatticeEquiv x := fun _ ↦ rfl
  { e.toInvolutiveResiduatedLatticeEquiv.symm with
    map_cyclic' := EquivLike.injective e.toInvolutiveResiduatedLatticeEquiv <| by
      change e.toInvolutiveResiduatedLatticeEquiv
        (e.toInvolutiveResiduatedLatticeEquiv.symm j) = e.toInvolutiveResiduatedLatticeEquiv i
      rw [hr, ← heq, e.map_cyclic']
    mem_pfilter_iff' := fun b ↦ by
      have hiff := e.mem_pfilter_iff' (e.toInvolutiveResiduatedLatticeEquiv.symm b)
      rw [heq, hr] at hiff; exact hiff.symm }
end CyclicIFEquiv
/-- Bundled object $(\mathbf{L}, \imath, F)$ of $\mathcal{CIRL}_{\mathrm{cy}, F}$. -/
structure CyclicIFObj where
  /-- Underlying carrier type of the integral commutative involutive residuated lattice. -/
  carrier : Type u
  /-- `InvolutiveResiduatedLattice` instance on `carrier`. -/
  [instInvolutiveResiduatedLattice : InvolutiveResiduatedLattice carrier]
  /-- Commutativity of multiplication on `carrier`. -/
  isComm : IsComm carrier
  /-- Integrality (`∀ x, x ≤ 1`) of `carrier`. -/
  isIntegral : IsIntegral carrier
  /-- Distinguished element $\imath \in L$. -/
  cyclic : carrier
  /-- Distinguished lattice filter $F \subseteq L$. -/
  pfilter : Order.PFilter carrier
namespace CyclicIFObj
instance instCoeSort : CoeSort CyclicIFObj.{u} (Type u) := ⟨CyclicIFObj.carrier⟩
instance instInvolutiveResiduatedLatticeCarrier (X : CyclicIFObj.{u}) :
    InvolutiveResiduatedLattice X.carrier := X.instInvolutiveResiduatedLattice
/-- Underlying filter twist-product $\mathbf{Tw}(L, \imath, F)$ of $X \in \mathrm{CyclicIFObj}$. -/
abbrev twistProduct (X : CyclicIFObj.{u}) :
    TwistProduct X.carrier (X.isComm.isCyclicElement X.cyclic) :=
  integralDualAddTwistProduct X.isComm X.isIntegral X.cyclic X.pfilter
instance instCategory : Category.{u, u + 1} CyclicIFObj.{u} :=
  { Hom X Y := CyclicIFHom X.carrier Y.carrier X.cyclic Y.cyclic X.pfilter Y.pfilter
    id X := CyclicIFHom.id X.carrier X.cyclic X.pfilter, comp f g := CyclicIFHom.comp g f
    id_comp _ := CyclicIFHom.ext fun _ ↦ by simp, comp_id _ := CyclicIFHom.ext fun _ ↦ by simp
    assoc _ _ _ := CyclicIFHom.ext fun _ ↦ by simp }
instance instFunLikeHom (X Y : CyclicIFObj.{u}) : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  CyclicIFHom.instFunLike
@[ext] theorem hom_ext {X Y : CyclicIFObj.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f x = g x) :
    f = g := CyclicIFHom.ext h
@[simp] lemma id_eq (X : CyclicIFObj.{u}) :
    (𝟙 X : X ⟶ X) = CyclicIFHom.id X.carrier X.cyclic X.pfilter := by rfl
@[simp] lemma comp_eq {X Y Z : CyclicIFObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = CyclicIFHom.comp g f := by rfl
end CyclicIFObj
/-- Promote a `CyclicIFEquiv` to a categorical isomorphism in `CyclicIFObj`. -/
def CyclicIFEquiv.toIso {X Y : CyclicIFObj.{u}}
    (e : CyclicIFEquiv X.carrier Y.carrier X.cyclic Y.cyclic X.pfilter Y.pfilter) : X ≅ Y :=
  { hom := e.toCyclicIFHom, inv := e.symm.toCyclicIFHom
    hom_inv_id := by apply CyclicIFHom.ext; intro x; exact e.left_inv x
    inv_hom_id := by apply CyclicIFHom.ext; intro y; exact e.right_inv y }

/-- Functorial action on an $\mathcal{INCA}$-homomorphism $f : A \to B$, restricting $f$ to
$(\mathbf{L}_A, \imath_A, F_A) \to (\mathbf{L}_B, \imath_B, F_B)$. -/
def incaImageHom {A B : Type*} [InvolutiveImageNCA A] [InvolutiveImageNCA B] (f : INCAHom A B) :
    CyclicIFHom (Image A) (Image B) invOneImage invOneImage (incaPFilter A) (incaPFilter B) :=
  let rlHom := (conucleusImageHom f.toNCAHom).toResiduatedLatticeHom
  have hval : ∀ u : Image A, (rlHom u).1 = f u.1 := fun u ↦ val_conucleusImageHom f.toNCAHom u
  have hinv1 : rlHom (InvolutiveResiduatedLattice.inv (1 : Image A)) =
      InvolutiveResiduatedLattice.inv (1 : Image B) := by
    rw [InvolutiveImageNCA.inv_one_image_eq_bot, InvolutiveImageNCA.inv_one_image_eq_bot]
    exact Subtype.ext ((hval ⊥).trans f.map_bot)
  let irlHom := InvolutiveResiduatedLatticeHom.ofMapInvOne rlHom hinv1
  { irlHom with
    map_cyclic' := (conucleusImageHom f.toNCAHom).map_cyclic
    map_pfilter' := fun {u} hu ↦ by
      rw [mem_incaPFilter_iff, mem_incaFilterSet_iff] at hu ⊢; rcases hu with ⟨x, rfl⟩
      have hx : irlHom (toImage x) = toImage (f x) :=
        Subtype.ext ((hval (toImage x)).trans (f.map_conucleus x))
      have hix : irlHom (toImage (InvolutiveResiduatedLattice.inv x)) =
          toImage (InvolutiveResiduatedLattice.inv (f x)) :=
        Subtype.ext ((hval _).trans
          ((f.map_conucleus _).trans (congrArg conucleus (f.map_inv x))))
      exact ⟨f x, (irlHom.map_dualAdd _ _).trans (congrArg₂ dualAdd hx hix)⟩ }

@[simp, grind =] lemma val_incaImageHom {A B : Type*} [InvolutiveImageNCA A] [InvolutiveImageNCA B]
    (f : INCAHom A B) (u : Image A) : (incaImageHom f u).1 = f u.1 :=
  val_conucleusImageHom f.toNCAHom u
/-- The conucleus-image and filter functor $\mathcal{INCA} \to \mathcal{CIRL}_{\mathrm{cy}, F}$. -/
@[expose] def incaToCyclicIFFunctor : INCAObj.{u} ⥤ CyclicIFObj.{u} :=
  { obj A := ⟨Image A.carrier, InvolutiveImageNCA.isComm_image,
      InvolutiveImageNCA.isIntegral_image, invOneImage, incaPFilter A.carrier⟩
    map f := incaImageHom f
    map_id _ := by apply CyclicIFHom.ext; intro x; exact Subtype.ext (by simp)
    map_comp _ _ := by apply CyclicIFHom.ext; intro x; exact Subtype.ext (by simp) }

/-- Functorial action on $g : X \to Y$, mapping $(a, b) \mapsto (g(a), g(b))$ on twist-products. -/
def dualAddTwistMap {X Y : CyclicIFObj.{u}}
    (g : CyclicIFHom X.carrier Y.carrier X.cyclic Y.cyclic X.pfilter Y.pfilter) :
    INCAHom X.twistProduct Y.twistProduct :=
  let hi := X.isComm.isCyclicElement X.cyclic; let hj := Y.isComm.isCyclicElement Y.cyclic
  let _ : NelsonConucleusAlgebra (Twist X.carrier X.cyclic) := twistCyclicNCA hi
  let _ : NelsonConucleusAlgebra (Twist Y.carrier Y.cyclic) := twistCyclicNCA hj
  let tm := twistMap hi hj g.toCyclicRLHom
  have hmem : ∀ p : X.twistProduct, tm p.1 ∈ Y.twistProduct := fun p ↦ by
    rw [mem_integralDualAddTwistProduct_iff, fst_twistMap, snd_twistMap,
      CyclicIFHom.toCyclicRLHom_apply, CyclicIFHom.toCyclicRLHom_apply, ← g.map_dualAdd]
    exact g.map_pfilter p.2
  { toFun := fun p ↦ ⟨tm p.1, hmem p⟩, map_one' := Subtype.ext tm.map_one
    map_sup' := fun x y ↦ Subtype.ext (tm.map_sup x.1 y.1)
    map_inf' := fun x y ↦ Subtype.ext (tm.map_inf x.1 y.1)
    map_mul' := fun x y ↦ Subtype.ext (tm.map_mul x.1 y.1)
    map_ldiv' := fun x y ↦ Subtype.ext (tm.map_ldiv x.1 y.1)
    map_rdiv' := fun x y ↦ Subtype.ext (tm.map_rdiv x.1 y.1)
    map_inv' := fun x ↦ Subtype.ext (tm.map_inv x.1)
    map_conucleus' := fun x ↦ Subtype.ext (tm.map_conucleus x.1)
    map_bot' := Subtype.ext <| Twist.ext
      (by rw [fst_twistMap, CyclicIFHom.toCyclicRLHom_apply, fst_val_bot_twistProd,
            fst_val_bot_twistProd]
          exact (g.map_inv 1).trans (congrArg InvolutiveResiduatedLattice.inv g.map_one))
      (by rw [snd_twistMap, CyclicIFHom.toCyclicRLHom_apply, snd_val_bot_twistProd,
            snd_val_bot_twistProd]; exact g.map_one) }
@[simp, grind =] lemma fst_val_dualAddTwistMap {X Y : CyclicIFObj.{u}}
    (g : CyclicIFHom X.carrier Y.carrier X.cyclic Y.cyclic X.pfilter Y.pfilter)
    (p : X.twistProduct) : ((dualAddTwistMap g p).1).fst = g p.1.fst :=
  (fst_twistMap (X.isComm.isCyclicElement X.cyclic) (Y.isComm.isCyclicElement Y.cyclic)
    g.toCyclicRLHom p.1).trans (CyclicIFHom.toCyclicRLHom_apply g p.1.fst)
@[simp, grind =] lemma snd_val_dualAddTwistMap {X Y : CyclicIFObj.{u}}
    (g : CyclicIFHom X.carrier Y.carrier X.cyclic Y.cyclic X.pfilter Y.pfilter)
    (p : X.twistProduct) : ((dualAddTwistMap g p).1).snd = g p.1.snd :=
  (snd_twistMap (X.isComm.isCyclicElement X.cyclic) (Y.isComm.isCyclicElement Y.cyclic)
    g.toCyclicRLHom p.1).trans (CyclicIFHom.toCyclicRLHom_apply g p.1.snd)
/-- The filter twist-product functor $\mathcal{CIRL}_{\mathrm{cy}, F} \to \mathcal{INCA}$. -/
@[expose] def cyclicIFToINCAFunctor : CyclicIFObj.{u} ⥤ INCAObj.{u} :=
  { obj X := ⟨X.twistProduct⟩, map g := dualAddTwistMap g
    map_id _ := by apply INCAHom.ext; intro p; apply Subtype.ext; apply Twist.ext <;> simp
    map_comp _ _ := by apply INCAHom.ext; intro p; apply Subtype.ext; apply Twist.ext <;> simp }

/-- Counit isomorphism $(\mathbf{L}_{\mathrm{Tw}(L, \imath, F)}, \mathbf{n}({\sim}1),
F_{\mathrm{Tw}(L, \imath, F)}) \cong (\mathbf{L}, \imath, F)$. -/
def cyclicIFCounitEquiv (X : CyclicIFObj.{u}) :
    CyclicIFEquiv (Image X.twistProduct) X.carrier invOneImage X.cyclic
      (incaPFilter X.twistProduct) X.pfilter :=
  let hi := X.isComm.isCyclicElement X.cyclic
  let invFn : X.carrier → Image X.twistProduct := fun a ↦
    let t := Twist.mkOfCyclic hi a (ldiv a X.cyclic) (mul_ldiv_le a X.cyclic)
    have ht : twistConucleus X.cyclic t = t := Twist.ext (fst_twistConucleus X.cyclic t)
      ((snd_twistConucleus_of_cyclic hi t).trans
        (Twist.snd_mkOfCyclic hi a (ldiv a X.cyclic) (mul_ldiv_le a X.cyclic)).symm)
    ⟨⟨t, ht ▸ X.twistProduct.twistConucleus_mem t⟩, Subtype.ext ht⟩
  let eqv : Image X.twistProduct ≃ X.carrier :=
    { toFun := fun u ↦ u.1.1.fst, invFun := invFn
      left_inv := fun u ↦ Subtype.ext <| Subtype.ext <| Twist.ext
        (Twist.fst_mkOfCyclic hi u.1.1.fst (ldiv u.1.1.fst X.cyclic)
          (mul_ldiv_le u.1.1.fst X.cyclic))
        ((Twist.snd_mkOfCyclic hi u.1.1.fst (ldiv u.1.1.fst X.cyclic)
          (mul_ldiv_le u.1.1.fst X.cyclic)).trans
          ((snd_twistConucleus_of_cyclic hi u.1.1).symm.trans (congrArg (fun q ↦ q.1.snd) u.2)))
      right_inv := fun a ↦ Twist.fst_mkOfCyclic hi a (ldiv a X.cyclic) (mul_ldiv_le a X.cyclic) }
  let irlEquiv : InvolutiveResiduatedLatticeEquiv (Image X.twistProduct) X.carrier :=
    InvolutiveResiduatedLatticeEquiv.ofMulInvEquiv eqv (fun _ _ ↦ rfl)
      (fun u v ↦ by change (twistConucleus X.cyclic (u.1.1 ⊓ v.1.1)).fst = u.1.1.fst ⊓ v.1.1.fst
                    rw [fst_twistConucleus, Twist.fst_inf])
      (fun _ _ ↦ rfl) rfl
      (fun u ↦ fst_twistConucleus_ldiv_bot X.isComm X.isIntegral X.cyclic
        (congrArg Subtype.val u.2))
  { irlEquiv with
    map_cyclic' := by
      change ((invOneImage (A := X.twistProduct)).1.1).fst = X.cyclic
      rw [val_invOneImage, TwistProduct.val_conucleus, fst_twistConucleus]; rfl
    mem_pfilter_iff' := fun u ↦ by
      rw [mem_incaPFilter_iff, mem_incaFilterSet_iff,
        mem_pfilter_iff_exists_dualAddTwist X.isComm X.isIntegral X.cyclic X.pfilter]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx ▸ (irlEquiv.map_dualAdd _ _).trans (congrArg₂ dualAdd
        (fst_twistConucleus X.cyclic x.1)
        (fst_twistConucleus X.cyclic (InvolutiveResiduatedLattice.inv x.1)))⟩, ?_⟩
      rintro ⟨p, hp, heq⟩; refine ⟨⟨p, hp⟩, EquivLike.injective irlEquiv ?_⟩
      rw [irlEquiv.map_dualAdd]
      exact heq.trans (congrArg₂ dualAdd (fst_twistConucleus X.cyclic p).symm
        (fst_twistConucleus X.cyclic (InvolutiveResiduatedLattice.inv p)).symm) }
lemma cyclicIFCounitEquiv_apply (X : CyclicIFObj.{u}) (u : Image X.twistProduct) :
    (cyclicIFCounitEquiv X).toCyclicIFHom u = u.1.1.fst := by simp [cyclicIFCounitEquiv]; rfl

/-- Unit natural isomorphism $\mathbf{1}_{\mathcal{INCA}} \cong \mathbf{G} \circ \mathbf{F}$. -/
noncomputable def incaUnitNatIso :
    𝟭 INCAObj.{u} ≅ incaToCyclicIFFunctor.{u} ⋙ cyclicIFToINCAFunctor.{u} :=
  NatIso.ofComponents (fun A ↦ (incaEquivDualAddTwist A.carrier).toIso) fun {A B} f ↦ by
    cases A; cases B
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      incaToCyclicIFFunctor, cyclicIFToINCAFunctor, INCAEquiv.toIso]
    apply INCAHom.ext; intro x; apply Subtype.ext
    rw [INCAObj.comp_eq, INCAObj.comp_eq, INCAHom.comp_apply, INCAHom.comp_apply,
      INCAEquiv.toINCAHom_apply, INCAEquiv.toINCAHom_apply]
    apply Twist.ext <;> apply Subtype.ext
    · rw [val_incaEquivDualAddTwist_apply, val_fst_ncaPhi, fst_val_dualAddTwistMap,
        val_incaEquivDualAddTwist_apply, val_incaImageHom, val_fst_ncaPhi, f.map_conucleus]
    · rw [val_incaEquivDualAddTwist_apply, val_snd_ncaPhi, snd_val_dualAddTwistMap,
        val_incaEquivDualAddTwist_apply, val_incaImageHom, val_snd_ncaPhi,
        f.map_conucleus, f.map_inv]

/-- Counit natural isomorphism $\mathbf{F} \circ \mathbf{G} \cong
\mathbf{1}_{\mathcal{CIRL}_{\mathrm{cy}, F}}$. -/
def incaCounitNatIso :
    cyclicIFToINCAFunctor.{u} ⋙ incaToCyclicIFFunctor.{u} ≅ 𝟭 CyclicIFObj.{u} :=
  NatIso.ofComponents (fun X ↦ (cyclicIFCounitEquiv X).toIso) fun {X Y} g ↦ by
    cases X; cases Y
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      incaToCyclicIFFunctor, cyclicIFToINCAFunctor, CyclicIFEquiv.toIso]
    apply CyclicIFHom.ext; intro u
    rw [CyclicIFObj.comp_eq, CyclicIFObj.comp_eq, CyclicIFHom.comp_apply, CyclicIFHom.comp_apply,
      cyclicIFCounitEquiv_apply, cyclicIFCounitEquiv_apply, val_incaImageHom]
    exact fst_val_dualAddTwistMap g u.1

/-- Categorical equivalence between $\mathcal{INCA}$ (`INCAObj`) and `CyclicIFObj`. -/
noncomputable def incaCyclicIFEquivalence : INCAObj.{u} ≌ CyclicIFObj.{u} where
  functor := incaToCyclicIFFunctor
  inverse := cyclicIFToINCAFunctor
  unitIso := incaUnitNatIso
  counitIso := incaCounitNatIso
  functor_unitIso_comp A := by
    apply CyclicIFHom.ext; intro u; apply Subtype.ext
    let X : CyclicIFObj.{u} := incaToCyclicIFFunctor.obj A
    let u' : Image A.carrier := u
    let v : Image X.twistProduct := incaImageHom (incaEquivDualAddTwist A.carrier).toINCAHom u'
    change ((cyclicIFCounitEquiv X).toCyclicIFHom v).1 = u'.1
    rw [cyclicIFCounitEquiv_apply X v]
    change (((incaImageHom (incaEquivDualAddTwist A.carrier).toINCAHom u').1).1.fst).1 = u'.1
    rw [val_incaImageHom, INCAEquiv.toINCAHom_apply, val_incaEquivDualAddTwist_apply,
      val_fst_ncaPhi]
    exact u'.2
end CategoricalEquivalence

/-- Concrete six-element `InvolutiveImageNCA` structure on $\mathbf{Tw}(\mathbf{\L}_3, 0)$. -/
@[expose, instance_reducible]
def twistWajsbergZeroINCA : InvolutiveImageNCA (Twist WajsbergThree .zero) :=
  @twistInvolutiveImageNCA WajsbergThree
    (commBoundedBotToINCA WajsbergThree.himp_bot_himp_bot).toInvolutiveResiduatedLattice
    WajsbergThree.isComm WajsbergThree.isIntegral .zero
/-- In $\mathbf{Tw}(\mathbf{\L}_3, 0) \in \mathcal{INCA}$, $\mathbf{n}_{\mathrm{Tw}}$ is not
term-definable over its involutive residuated lattice reduct. -/
theorem not_irlTerm_definable_twistWajsbergZeroINCA :
    ¬ ∃ t : IRLTerm Unit, ∀ x : Twist WajsbergThree .zero,
      @IRLTerm.eval Unit (Twist WajsbergThree .zero)
        twistWajsbergZeroINCA.toInvolutiveResiduatedLattice (fun _ ↦ x) t =
        @conucleus (Twist WajsbergThree .zero) twistWajsbergZeroINCA.toNelsonConucleusAlgebra x :=
  not_exists_irlTerm_twistConucleus_wajsbergThree
/-- Witness that the Nelson conucleus of a finite nontrivial algebra in $\mathcal{INCA}$ need not
be term-definable over its involutive residuated lattice reduct. -/
theorem exists_inca_conucleus_not_irlTerm_definable :
    ∃ (A : Type) (_ : Fintype A) (_ : Nontrivial A) (inst : InvolutiveImageNCA A),
      ¬ ∃ t : IRLTerm Unit, ∀ x : A,
        @IRLTerm.eval Unit A inst.toInvolutiveResiduatedLattice (fun _ ↦ x) t =
          @conucleus A inst.toNelsonConucleusAlgebra x :=
  ⟨Twist WajsbergThree .zero, inferInstance,
    ⟨⟨⟨.zero, .one, by decide⟩, ⟨.one, .zero, by decide⟩,
      fun h ↦ absurd (congrArg Twist.fst h) (by decide)⟩⟩,
    twistWajsbergZeroINCA, not_irlTerm_definable_twistWajsbergZeroINCA⟩

end Papers.arxiv_2107_14198
