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
public import Papers.arxiv_2107_14198.Representation
public import Papers.arxiv_2107_14198.TermDefinable

/-!
# Sendlewski-Style Representation and Categorical Equivalence for Nelson-Type Algebras

Formalizes Section 5.1 (`main.tex:2030-2135`) of Busaniche, Galatos, and Marcos
(`arXiv:2107.14198v1`) under standard Lean axioms: `BrouwerianImage`, `ntProj`, `ntInvOne`,
`NelsonTypeAlgebra.wimp`, and Equation `(\ref{eq:implicadebil_inf})` (`main.tex:2036-2037,
2060-2064`); `IsDenseBrouwerian`, `IsBooleanFilter`, and `BooleanFilter` (`main.tex:2039`);
`sendlewskiTwistProduct` (`\label{NT1}`, `main.tex:2041-2057`); `ntFilterSet` and
`ntBooleanFilter` (`main.tex:2066-2099`); `ntEquivSendlewskiTwist` (`\label{NT2}`,
`main.tex:2102-2121`); and `ntCyclicBFEquivalence` (`\label{NTequivalence}`, `main.tex:2124-2133`),
plus $\mathbf{G}_3$ non-vacuity models. Note that the source preprint prints ${\bf L}_1, {\bf L}_2$
for ${\bf H}_1, {\bf H}_2$ in Lemma 36 (`main.tex:2126`).
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice CategoryTheory
open InvolutiveResiduatedLattice (inv_sup inv_inf inv_eq_ldiv_inv_one ldiv_eq_inv_mul
  rdiv_eq_inv_mul)

local prefix:max "∼" => InvolutiveResiduatedLattice.inv
universe u

/-! ### 1. Brouwerian Image and Weak Implication in Nelson-Type Algebras -/

/-- Brouwerian carrier $\mathbf{H}_{\mathbf{A}} = \{x \in A \mid (x \sqcap 1)^2 = x\}$ on $A$. -/
@[ext] structure BrouwerianImage (A : Type*) [NelsonTypeAlgebra A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Fixed-point identity $(x \sqcap 1)^2 = x$. -/
  sq_inf_one_eq : (val ⊓ 1) ^ 2 = val

namespace BrouwerianImage
/-- Bijection between `BrouwerianImage A` and `Image A` under `toNelsonConucleusAlgebra`. -/
def equivImage (A : Type*) [NelsonTypeAlgebra A] :
    BrouwerianImage A ≃
      @NelsonConucleusAlgebra.Image A NelsonTypeAlgebra.toNelsonConucleusAlgebra :=
  ⟨fun u ↦ ⟨u.val, u.sq_inf_one_eq⟩, fun v ↦ ⟨v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical Brouwerian algebra (`GeneralizedHeytingAlgebra`) structure on `BrouwerianImage A`. -/
instance instGeneralizedHeytingAlgebra (A : Type*) [NelsonTypeAlgebra A] :
    GeneralizedHeytingAlgebra (BrouwerianImage A) :=
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  let _ : GeneralizedHeytingAlgebra (NelsonConucleusAlgebra.Image A) :=
    NelsonConucleusAlgebra.imageGeneralizedHeytingAlgebra
      NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one
      NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_sq
  (equivImage A).generalizedHeytingAlgebra

section API
variable {A : Type*} [NelsonTypeAlgebra A]
@[simp, grind =] lemma val_equivImage_symm
    (v : @NelsonConucleusAlgebra.Image A NelsonTypeAlgebra.toNelsonConucleusAlgebra) :
    ((equivImage A).symm v).val = v.1 := by rfl
lemma le_iff_val_le {u v : BrouwerianImage A} : u ≤ v ↔ u.val ≤ v.val := by rfl
@[simp, grind =] lemma val_top : (⊤ : BrouwerianImage A).val = 1 := by rfl
@[simp, grind =] lemma val_sup (u v : BrouwerianImage A) : (u ⊔ v).val = u.val ⊔ v.val := by rfl
@[simp, grind =] lemma val_inf (u v : BrouwerianImage A) :
    (u ⊓ v).val = ((u.val ⊓ v.val) ⊓ 1) ^ 2 := by rfl
@[simp, grind =] lemma val_himp (u v : BrouwerianImage A) :
    (u ⇨ v).val = (ldiv u.val v.val ⊓ 1) ^ 2 := by rfl
end API
end BrouwerianImage

section NTProjCalculus
variable {A : Type*} [NelsonTypeAlgebra A]

/-- Conucleus projection $\pi : A \to \mathbf{H}_{\mathbf{A}}$ sending $x \mapsto (x \sqcap 1)^2$.
-/
def ntProj (x : A) : BrouwerianImage A :=
  ⟨(x ⊓ 1) ^ 2, NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.idempotent x⟩

lemma ntProj_def (x : A) :
    ntProj x = ⟨(x ⊓ 1) ^ 2, NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.idempotent x⟩ := by rfl
@[simp, grind =] lemma val_ntProj (x : A) : (ntProj x).val = (x ⊓ 1) ^ 2 := by rfl
@[simp, grind =] lemma ntProj_val (u : BrouwerianImage A) : ntProj u.val = u :=
  BrouwerianImage.ext u.sq_inf_one_eq
theorem ntProj_mono : Monotone (ntProj : A → BrouwerianImage A) :=
  fun _ _ h ↦ NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.monotone h

variable (A) in
/-- Distinguished element $\imath = ({\sim}1 \sqcap 1)^2$ in $\mathbf{H}_{\mathbf{A}}$. -/
def ntInvOne : BrouwerianImage A := ntProj (∼(1 : A))

lemma ntInvOne_def : ntInvOne A = ntProj (∼(1 : A)) := by rfl
@[simp, grind =] lemma val_ntInvOne : (ntInvOne A).val = (∼(1 : A) ⊓ 1) ^ 2 := by rfl

/-- Weak implication $x \Rightarrow y := (x \sqcap 1)^2 \backslash y$ on a Nelson-type algebra. -/
def NelsonTypeAlgebra.wimp (x y : A) : A := ldiv ((x ⊓ 1) ^ 2) y

lemma NelsonTypeAlgebra.wimp_def (x y : A) : NelsonTypeAlgebra.wimp x y = ldiv ((x ⊓ 1) ^ 2) y := by
  rfl

theorem NelsonTypeAlgebra.wimp_eq_wldiv_and_wrdiv (x y : A) :
    let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
    NelsonTypeAlgebra.wimp x y = NelsonConucleusAlgebra.wldiv x y ∧
      NelsonTypeAlgebra.wimp x y = NelsonConucleusAlgebra.wrdiv y x := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra; dsimp only
  rw [NelsonTypeAlgebra.wimp_def, NelsonConucleusAlgebra.wldiv_def,
    NelsonConucleusAlgebra.wrdiv_def, NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus]
  exact ⟨rfl, NelsonTypeAlgebra.isComm.ldiv_eq_rdiv ((x ⊓ 1) ^ 2) y⟩

theorem NelsonTypeAlgebra.inv_wimp (x y : A) :
    ∼(NelsonTypeAlgebra.wimp x y) = (x ⊓ 1) ^ 2 * ∼y := by
  rw [wimp_def, ldiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv, NelsonTypeAlgebra.mul_comm]

@[simp, grind =] theorem ntProj_one : ntProj (1 : A) = ⊤ :=
  BrouwerianImage.ext NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.map_one
@[simp, grind =] theorem ntProj_sq_inf_one (x : A) : ntProj ((x ⊓ 1) ^ 2) = ntProj x :=
  BrouwerianImage.ext (NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.idempotent x)
@[simp, grind =] theorem ntProj_sup (x y : A) : ntProj (x ⊔ y) = ntProj x ⊔ ntProj y :=
  BrouwerianImage.ext (NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.map_sup x y)
@[simp, grind =] theorem ntProj_inf (x y : A) : ntProj (x ⊓ y) = ntProj x ⊓ ntProj y :=
  BrouwerianImage.ext
    (NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.isWeakConucleus.map_inf_apply x y)

@[simp, grind =] theorem ntProj_mul (x y : A) : ntProj (x * y) = ntProj x ⊓ ntProj y := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  have hm := NelsonConucleusAlgebra.image_mul_eq_inf_of_conucleus_sq (A := A)
    NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one
    NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_sq
    ⟨(x ⊓ 1) ^ 2, NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.idempotent x⟩
    ⟨(y ⊓ 1) ^ 2, NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.idempotent y⟩
  exact BrouwerianImage.ext ((NelsonTypeAlgebra.mul_inf_one_sq x y).trans (congrArg Subtype.val hm))

@[simp, grind =] theorem ntProj_wimp (x y : A) :
    ntProj (NelsonTypeAlgebra.wimp x y) = ntProj x ⇨ ntProj y := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  exact BrouwerianImage.ext (NelsonConucleusAlgebra.conucleus_ldiv_left x y)

theorem ntProj_inv_sq_inf_one (y : A) : ntProj (∼((y ⊓ 1) ^ 2)) = ntProj y ⇨ ntInvOne A := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  apply BrouwerianImage.ext
  change NelsonConucleusAlgebra.conucleus (∼(NelsonConucleusAlgebra.conucleus y)) =
    NelsonConucleusAlgebra.conucleus
      (ldiv (NelsonConucleusAlgebra.conucleus y) (NelsonConucleusAlgebra.conucleus (∼1)))
  rw [inv_eq_ldiv_inv_one (NelsonConucleusAlgebra.conucleus y),
    NelsonConucleusAlgebra.conucleus_ldiv_left]

@[simp, grind =] theorem ntProj_inv_wimp (x y : A) :
    ntProj (∼(NelsonTypeAlgebra.wimp x y)) = ntProj x ⊓ ntProj (∼y) := by
  rw [NelsonTypeAlgebra.inv_wimp, ntProj_mul, ntProj_sq_inf_one]

theorem NelsonTypeAlgebra.conucleus_inv_wimp (x y : A) :
    (∼(NelsonTypeAlgebra.wimp x y) ⊓ 1) ^ 2 = (((x ⊓ 1) ^ 2 ⊓ ∼y) ⊓ 1) ^ 2 := by
  have h : ntProj (∼(NelsonTypeAlgebra.wimp x y)) = ntProj ((x ⊓ 1) ^ 2 ⊓ ∼y) := by
    rw [ntProj_inv_wimp, ntProj_inf, ntProj_sq_inf_one]
  exact congrArg BrouwerianImage.val h
end NTProjCalculus

/-! ### 2. Dense Elements and Boolean Filters on Brouwerian Algebras -/

section BooleanFilters
variable {H : Type*} [GeneralizedHeytingAlgebra H]

/-- An element of a Brouwerian algebra $H$ is dense if it has the form $x \sqcup (x \⇨ y)$. -/
def IsDenseBrouwerian (d : H) : Prop := ∃ x y : H, d = x ⊔ (x ⇨ y)

lemma isDenseBrouwerian_def (d : H) : IsDenseBrouwerian d = (∃ x y : H, d = x ⊔ (x ⇨ y)) := by rfl
@[simp, grind =] lemma isDenseBrouwerian_iff {d : H} :
    IsDenseBrouwerian d ↔ ∃ x y : H, d = x ⊔ (x ⇨ y) := by rfl

/-- Boolean filter predicate: lattice filter containing all dense elements $x \sqcup (x \⇨ y)$. -/
def IsBooleanFilter (F : Set H) : Prop := Order.IsPFilter F ∧ ∀ x y : H, x ⊔ (x ⇨ y) ∈ F

lemma isBooleanFilter_def (F : Set H) :
    IsBooleanFilter F = (Order.IsPFilter F ∧ ∀ x y : H, x ⊔ (x ⇨ y) ∈ F) := by rfl
@[simp, grind =] lemma isBooleanFilter_iff {F : Set H} :
    IsBooleanFilter F ↔ Order.IsPFilter F ∧ ∀ x y : H, x ⊔ (x ⇨ y) ∈ F := by rfl

theorem IsBooleanFilter.of_top_inf_le {F : Set H} (htop : (⊤ : H) ∈ F)
    (hinf : ∀ ⦃x y : H⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F)
    (hle : ∀ ⦃x y : H⦄, x ≤ y → x ∈ F → y ∈ F) (hdense : ∀ x y : H, x ⊔ (x ⇨ y) ∈ F) :
    IsBooleanFilter F :=
  ⟨Order.IsPFilter.of_def ⟨⊤, htop⟩ (fun _ hx _ hy ↦ ⟨_, hinf hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ hle hxy hx), hdense⟩

variable (H) in
/-- Bundled Boolean filter on a Brouwerian algebra $H$. -/
structure BooleanFilter extends Order.PFilter H where
  /-- Every dense element $x \sqcup (x \⇨ y)$ belongs to the filter. -/
  dense_mem' : ∀ x y : H, x ⊔ (x ⇨ y) ∈ toPFilter

namespace BooleanFilter
/-- `SetLike` instance viewing a `BooleanFilter H` as a subset of $H$. -/
instance instSetLike : SetLike (BooleanFilter H) H where
  coe F := (F.toPFilter : Set H)
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {F₁ F₂ : BooleanFilter H} (h : ∀ x : H, x ∈ F₁ ↔ x ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h
@[simp, grind =] lemma mem_toPFilter {F : BooleanFilter H} {x : H} : x ∈ F.toPFilter ↔ x ∈ F := by
  rfl
theorem isPFilter (F : BooleanFilter H) : Order.IsPFilter (F : Set H) := F.toPFilter.isPFilter
theorem isBooleanFilter (F : BooleanFilter H) : IsBooleanFilter (F : Set H) :=
  ⟨F.isPFilter, F.dense_mem'⟩
@[simp] theorem top_mem (F : BooleanFilter H) : (⊤ : H) ∈ F := F.toPFilter.top_mem
theorem inf_mem {F : BooleanFilter H} {x y : H} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.toPFilter.inf_mem hx hy
theorem mem_of_le {F : BooleanFilter H} {x y : H} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F :=
  F.toPFilter.mem_of_le hxy hx
theorem dense_mem (F : BooleanFilter H) (x y : H) : x ⊔ (x ⇨ y) ∈ F := F.dense_mem' x y
end BooleanFilter

/-- Promote an `IsBooleanFilter F` proof to a bundled `BooleanFilter H`. -/
def IsBooleanFilter.toBooleanFilter {F : Set H} (hF : IsBooleanFilter F) : BooleanFilter H :=
  ⟨hF.1.toPFilter, hF.2⟩

@[simp, grind =] lemma IsBooleanFilter.mem_toBooleanFilter {F : Set H} (hF : IsBooleanFilter F)
    {x : H} : x ∈ hF.toBooleanFilter ↔ x ∈ F := by rfl
end BooleanFilters

/-! ### 3. Twist-Products from Boolean Filters (`\label{NT1}`) -/

section SendlewskiTwistProduct
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice
variable {H : Type*} [GeneralizedHeytingAlgebra H]

/-- Sendlewski subset $\{(a, b) \in \mathrm{Tw}(H, \imath) \mid a \sqcup b \in F\}$. -/
def sendlewskiTwistSet (i : H) (F : BooleanFilter H) : Set (Twist H i) := {p | p.fst ⊔ p.snd ∈ F}

lemma sendlewskiTwistSet_def (i : H) (F : BooleanFilter H) :
    sendlewskiTwistSet i F = {p : Twist H i | p.fst ⊔ p.snd ∈ F} := by rfl
@[simp, grind =] lemma mem_sendlewskiTwistSet_iff {i : H} {F : BooleanFilter H} {p : Twist H i} :
    p ∈ sendlewskiTwistSet i F ↔ p.fst ⊔ p.snd ∈ F := by rfl

/-- Bijection between `sendlewskiTwistSet i F` and `{(a, b) : H × H // a ⊓ b ≤ i ∧ a ⊔ b ∈ F}`. -/
def sendlewskiTwistSetEquivProdSubtype (i : H) (F : BooleanFilter H) :
    {p : Twist H i // p ∈ sendlewskiTwistSet i F} ≃
      {ab : H × H // ab.1 ⊓ ab.2 ≤ i ∧ ab.1 ⊔ ab.2 ∈ F} where
  toFun p := ⟨(p.1.fst, p.1.snd), le_sup_left.trans p.1.mul_sup_mul_le, p.2⟩
  invFun ab := ⟨⟨ab.1.1, ab.1.2, by
    change (ab.1.1 ⊓ ab.1.2) ⊔ (ab.1.2 ⊓ ab.1.1) ≤ i
    rw [inf_comm ab.1.2 ab.1.1, sup_idem]; exact ab.2.1⟩, ab.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sendlewskiTwistSet_inv_mem {i : H} {F : BooleanFilter H} {p : Twist H i}
    (hp : p ∈ sendlewskiTwistSet i F) : ∼p ∈ sendlewskiTwistSet i F := by
  change p.snd ⊔ p.fst ∈ F; rwa [sup_comm]

private lemma sendlewskiTwistSet_inf_mem {i : H} {F : BooleanFilter H} {p q : Twist H i}
    (hp : p ∈ sendlewskiTwistSet i F) (hq : q ∈ sendlewskiTwistSet i F) :
    p ⊓ q ∈ sendlewskiTwistSet i F := by
  change (p.fst ⊓ q.fst) ⊔ (p.snd ⊔ q.snd) ∈ F; rw [sup_inf_right]
  exact F.mem_of_le (inf_le_inf (sup_le_sup_left le_sup_left p.fst)
    (sup_le_sup_left le_sup_right q.fst)) (F.inf_mem hp hq)

private lemma sendlewskiTwistSet_mul_mem {i : H} {F : BooleanFilter H} {p q : Twist H i}
    (hp : p ∈ sendlewskiTwistSet i F) (hq : q ∈ sendlewskiTwistSet i F) :
    p * q ∈ sendlewskiTwistSet i F := by
  let a := p.fst; let b := p.snd; let a' := q.fst; let b' := q.snd
  change (a ⊓ a') ⊔ ((a ⇨ b') ⊓ (a' ⇨ b)) ∈ F; rw [sup_inf_right, sup_inf_left, sup_inf_left]
  exact F.inf_mem
    (F.inf_mem (F.dense_mem a b') (F.mem_of_le (sup_le_sup_left le_himp a) hp))
    (F.inf_mem (F.mem_of_le (sup_le_sup_left le_himp a') hq) (F.dense_mem a' b))

/-- Twist-product $\mathrm{Tw}(H, \imath, F)$ over $(H, \imath)$ induced by a Boolean filter $F$. -/
def sendlewskiTwistProduct (i : H) (F : BooleanFilter H) :
    TwistProduct H (CommResiduatedLattice.isCyclicElement i) where
  carrier := sendlewskiTwistSet i F
  sup_mem' hp hq := by
    rw [← InvolutiveResiduatedLattice.inv_inv (_ ⊔ _), inv_sup]
    exact sendlewskiTwistSet_inv_mem (sendlewskiTwistSet_inf_mem
      (sendlewskiTwistSet_inv_mem hp) (sendlewskiTwistSet_inv_mem hq))
  inf_mem' := sendlewskiTwistSet_inf_mem
  mul_mem' := sendlewskiTwistSet_mul_mem
  one_mem' := by change ⊤ ⊔ i ∈ F; rw [top_sup_eq]; exact F.top_mem
  ldiv_mem' hp hq := by
    rw [ldiv_eq_inv_mul]
    exact sendlewskiTwistSet_inv_mem (sendlewskiTwistSet_mul_mem (sendlewskiTwistSet_inv_mem hq) hp)
  rdiv_mem' hp hq := by
    rw [rdiv_eq_inv_mul]
    exact sendlewskiTwistSet_inv_mem (sendlewskiTwistSet_mul_mem hq (sendlewskiTwistSet_inv_mem hp))
  inv_mem' := sendlewskiTwistSet_inv_mem
  range_twistConucleus_subset' := by
    rintro _ ⟨p, rfl⟩; change (twistConucleus i p).fst ⊔ (twistConucleus i p).snd ∈ F
    rw [fst_twistConucleus, snd_twistConucleus_of_cyclic (CommResiduatedLattice.isCyclicElement i)]
    exact F.dense_mem p.fst i

@[simp, grind =] lemma mem_sendlewskiTwistProduct_iff {i : H} {F : BooleanFilter H}
    {p : Twist H i} : p ∈ sendlewskiTwistProduct i F ↔ p.fst ⊔ p.snd ∈ F := by rfl

theorem sendlewskiTwistProduct_conucleus_le_one (i : H) (F : BooleanFilter H)
    (x : sendlewskiTwistProduct i F) : NelsonConucleusAlgebra.conucleus x ≤ 1 := by
  change twistConucleus i x.1 ≤ 1
  rw [Twist.le_iff, fst_twistConucleus,
    snd_twistConucleus_of_cyclic (CommResiduatedLattice.isCyclicElement i),
    Twist.fst_one, Twist.snd_one]
  exact ⟨le_top, le_himp_iff'.mpr inf_le_right⟩

theorem sendlewskiTwistProduct_conucleus_sq (i : H) (F : BooleanFilter H)
    (x : sendlewskiTwistProduct i F) :
    NelsonConucleusAlgebra.conucleus x ^ 2 = NelsonConucleusAlgebra.conucleus x := by
  have hi := CommResiduatedLattice.isCyclicElement i
  apply Subtype.ext; change (twistConucleus i x.1) ^ 2 = twistConucleus i x.1
  rw [sq, ← twistConucleus_mul hi]; apply Twist.ext
  · rw [fst_twistConucleus, fst_twistConucleus, Twist.fst_mul]; exact inf_idem x.1.fst
  · rw [snd_twistConucleus_of_cyclic hi, snd_twistConucleus_of_cyclic hi, Twist.fst_mul]
    change (x.1.fst ⊓ x.1.fst) ⇨ i = x.1.fst ⇨ i; rw [inf_idem]

/-- Canonical `NelsonTypeAlgebra` structure on `sendlewskiTwistProduct i F`. -/
instance instNelsonTypeAlgebraSendlewskiTwistProduct (i : H) (F : BooleanFilter H) :
    NelsonTypeAlgebra (sendlewskiTwistProduct i F) :=
  NelsonConucleusAlgebra.toNelsonTypeAlgebra
    (sendlewskiTwistProduct_conucleus_le_one i F) (sendlewskiTwistProduct_conucleus_sq i F)

theorem sendlewskiTwistProduct_sq_inf_one_eq_conucleus (i : H) (F : BooleanFilter H)
    (x : sendlewskiTwistProduct i F) : (x ⊓ 1) ^ 2 = NelsonConucleusAlgebra.conucleus x :=
  ((integral_conucleus_cases (sendlewskiTwistProduct_conucleus_le_one i F)).2.2
    (sendlewskiTwistProduct_conucleus_sq i F) x).symm
end SendlewskiTwistProduct

/-! ### 4. The Canonical Boolean Filter $F_A$ of a Nelson-Type Algebra -/

/-- The subset $F_A = \{\pi(x \sqcup {\sim}x) \mid x \in A\}$ of $\mathbf{H}_{\mathbf{A}}$. -/
def ntFilterSet (A : Type*) [NelsonTypeAlgebra A] : Set (BrouwerianImage A) :=
  {u | ∃ x : A, u = ntProj (x ⊔ ∼x)}

lemma ntFilterSet_def (A : Type*) [NelsonTypeAlgebra A] :
    ntFilterSet A = {u : BrouwerianImage A | ∃ x : A, u = ntProj (x ⊔ ∼x)} := by rfl
@[simp, grind =] lemma mem_ntFilterSet_iff {A : Type*} [NelsonTypeAlgebra A]
    {u : BrouwerianImage A} : u ∈ ntFilterSet A ↔ ∃ x : A, u = ntProj (x ⊔ ∼x) := by rfl

theorem ntFilterSet_eq_fixed_le (A : Type*) [NelsonTypeAlgebra A] :
    ntFilterSet A = {u : BrouwerianImage A | ∃ w : A, ∼w ≤ w ∧ u = ntProj w} := by
  ext u; refine ⟨?_, fun ⟨w, hw, hu⟩ ↦ ⟨w, hu.trans (by rw [sup_eq_left.mpr hw])⟩⟩
  rintro ⟨x, rfl⟩; refine ⟨x ⊔ ∼x, ?_, rfl⟩
  rw [inv_sup, InvolutiveResiduatedLattice.inv_inv]; exact inf_le_left.trans le_sup_right

theorem ntFilterSet_eq_image_le (A : Type*) [NelsonTypeAlgebra A] :
    ntFilterSet A = {u : BrouwerianImage A | ∃ z : A, ntProj (∼z) ≤ ntProj z ∧ u = ntProj z} := by
  rw [ntFilterSet_eq_fixed_le]; ext u
  refine ⟨fun ⟨w, hw, hu⟩ ↦ ⟨w, ntProj_mono hw, hu⟩, fun ⟨z, hz, hu⟩ ↦ ⟨z ⊔ ∼z, ?_, ?_⟩⟩
  · rw [inv_sup, InvolutiveResiduatedLattice.inv_inv]; exact inf_le_left.trans le_sup_right
  · rw [hu, ntProj_sup, sup_eq_left.mpr hz]

lemma mem_ntFilterSet_iff_exists_inv_le {A : Type*} [NelsonTypeAlgebra A] {u : BrouwerianImage A} :
    u ∈ ntFilterSet A ↔ ∃ w : A, ∼w ≤ w ∧ u = ntProj w := by rw [ntFilterSet_eq_fixed_le]; rfl

lemma mem_ntFilterSet_iff_exists_ntProj_inv_le {A : Type*} [NelsonTypeAlgebra A]
    {u : BrouwerianImage A} : u ∈ ntFilterSet A ↔ ∃ z : A, u = ntProj z ∧ ntProj (∼z) ≤ u := by
  rw [ntFilterSet_eq_image_le]
  exact ⟨fun ⟨z, hz, hu⟩ ↦ ⟨z, hu, hu ▸ hz⟩, fun ⟨z, hu, hz⟩ ↦ ⟨z, hu ▸ hz, hu⟩⟩

theorem isBooleanFilter_ntFilterSet (A : Type*) [NelsonTypeAlgebra A] :
    IsBooleanFilter (ntFilterSet A) := by
  refine IsBooleanFilter.of_top_inf_le ?_ ?_ ?_ ?_
  · have hinv1 : ∼(1 : A) ≤ 1 :=
      @inv_one_le_one_of_conucleus_le_one A NelsonTypeAlgebra.toNelsonConucleusAlgebra
        NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one
    exact ⟨1, by rw [sup_eq_left.mpr hinv1, ntProj_one]⟩
  · intro u v hu hv
    obtain ⟨w, hw, rfl⟩ := mem_ntFilterSet_iff_exists_inv_le.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_ntFilterSet_iff_exists_inv_le.mp hv
    let t : A := ∼(w ⊓ NelsonTypeAlgebra.wimp w (∼(w ⊔ z))) ⊓
      ∼(z ⊓ NelsonTypeAlgebra.wimp z (∼(w ⊔ z)))
    have ht_eq : t = (∼w ⊔ (w ⊓ 1) ^ 2 * (w ⊔ z)) ⊓ (∼z ⊔ (z ⊓ 1) ^ 2 * (w ⊔ z)) := by
      simp only [t, inv_inf, NelsonTypeAlgebra.inv_wimp, InvolutiveResiduatedLattice.inv_inv]
    have hinv_t : ∼t = (w ⊓ NelsonTypeAlgebra.wimp w (∼(w ⊔ z))) ⊔
        (z ⊓ NelsonTypeAlgebra.wimp z (∼(w ⊔ z))) := by
      dsimp only [t]
      rw [inv_inf, InvolutiveResiduatedLattice.inv_inv, InvolutiveResiduatedLattice.inv_inv]
    have hproj_inv_t : ntProj (∼t) = ntProj (∼w) ⊓ ntProj (∼z) := by
      rw [hinv_t, ntProj_sup, ntProj_inf, ntProj_inf, ntProj_wimp, ntProj_wimp, inf_himp_self,
        inf_himp_self, ← inf_sup_right, ← ntProj_sup, inv_sup, ntProj_inf]
      exact inf_eq_right.mpr
        (inf_le_left.trans ((ntProj_mono hw).trans (ntProj_mono le_sup_left)))
    have hproj_t : ntProj t = ntProj w ⊓ ntProj z := by
      rw [ht_eq, ntProj_inf, ntProj_sup, ntProj_sup, ntProj_mul, ntProj_mul, ntProj_sq_inf_one,
        ntProj_sq_inf_one, inf_eq_left.mpr (ntProj_mono le_sup_left),
        inf_eq_left.mpr (ntProj_mono le_sup_right), sup_eq_right.mpr (ntProj_mono hw),
        sup_eq_right.mpr (ntProj_mono hz)]
    refine mem_ntFilterSet_iff_exists_ntProj_inv_le.mpr ⟨t, hproj_t.symm, ?_⟩
    rw [hproj_inv_t]; exact inf_le_inf (ntProj_mono hw) (ntProj_mono hz)
  · intro u v huv hu
    obtain ⟨w, hw, rfl⟩ := mem_ntFilterSet_iff_exists_inv_le.mp hu
    exact mem_ntFilterSet_iff_exists_inv_le.mpr ⟨w ⊔ v.val,
      by rw [inv_sup]; exact inf_le_left.trans (hw.trans le_sup_left),
      by rw [ntProj_sup, ntProj_val, sup_eq_right.mpr huv]⟩
  · intro u v
    refine mem_ntFilterSet_iff_exists_ntProj_inv_le.mpr
      ⟨u.val ⊔ NelsonTypeAlgebra.wimp u.val v.val,
       by rw [ntProj_sup, ntProj_wimp, ntProj_val, ntProj_val], ?_⟩
    rw [inv_sup, ntProj_inf, ntProj_inv_wimp, ntProj_val]
    exact (inf_le_right.trans inf_le_left).trans le_sup_left

/-- Bundled canonical Boolean filter $F_A$ on $\mathbf{H}_{\mathbf{A}}$. -/
def ntBooleanFilter (A : Type*) [NelsonTypeAlgebra A] : BooleanFilter (BrouwerianImage A) :=
  (isBooleanFilter_ntFilterSet A).toBooleanFilter

@[simp, grind =] lemma mem_ntBooleanFilter_iff {A : Type*} [NelsonTypeAlgebra A]
    {u : BrouwerianImage A} : u ∈ ntBooleanFilter A ↔ u ∈ ntFilterSet A := by rfl

/-! ### 5. Sendlewski Representation Theorem (`\label{NT2}`) -/

section SendlewskiRepresentation
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- Isomorphism in $\mathcal{RL}_{\mathrm{cy}}$ between `Image A` and `BrouwerianImage A`. -/
def BrouwerianImage.cyclicRLEquivImage (A : Type*) [NelsonTypeAlgebra A] :
    let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
    CyclicRLEquiv (NelsonConucleusAlgebra.Image A) (BrouwerianImage A)
      NelsonConucleusAlgebra.invOneImage (ntInvOne A) :=
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  { toFun := (BrouwerianImage.equivImage A).symm, invFun := BrouwerianImage.equivImage A
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl
    map_one' := rfl, map_ldiv' := fun _ _ ↦ rfl
    map_mul' := fun x y ↦ BrouwerianImage.ext <| congrArg Subtype.val <|
      NelsonConucleusAlgebra.image_mul_eq_inf_of_conucleus_sq
        NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one
        NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_sq x y
    map_rdiv' := fun y x ↦ BrouwerianImage.ext <| congrArg Subtype.val <|
      (ResiduatedLattice.isComm_of_mul_eq_inf
        (NelsonConucleusAlgebra.image_mul_eq_inf_of_conucleus_sq (A := A)
          NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one
          NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_sq)).ldiv_eq_rdiv x y |>.symm
    map_cyclic' := BrouwerianImage.ext <| by
      rw [BrouwerianImage.val_equivImage_symm, NelsonConucleusAlgebra.val_invOneImage]; rfl }

/-- Representation homomorphism $\phi_{\mathbf{A}} : A \to \mathbf{Tw}(\mathbf{H}_{\mathbf{A}},
\imath)$ sending $x \mapsto (\pi(x), \pi({\sim}x))$. -/
def ntPhi (A : Type*) [NelsonTypeAlgebra A] :
    InvolutiveResiduatedLatticeHom A (Twist (BrouwerianImage A) (ntInvOne A)) :=
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  let h1 := NelsonConucleusAlgebra.isCyclicElement_invOneImage (A := A)
  let h2 := CommResiduatedLattice.isCyclicElement (ntInvOne A)
  let _ := twistCyclicNCA h1; let _ := twistCyclicNCA h2
  (twistMap h1 h2
    (BrouwerianImage.cyclicRLEquivImage A).toCyclicRLHom).toInvolutiveResiduatedLatticeHom.comp
    (ncaPhi A).toInvolutiveResiduatedLatticeHom

@[simp, grind =] lemma fst_ntPhi {A : Type*} [NelsonTypeAlgebra A] (x : A) :
    (ntPhi A x).fst = ntProj x := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  change (twistMap (NelsonConucleusAlgebra.isCyclicElement_invOneImage (A := A))
    (CommResiduatedLattice.isCyclicElement (ntInvOne A))
    (BrouwerianImage.cyclicRLEquivImage A).toCyclicRLHom (ncaPhi A x)).fst = ntProj x
  rw [fst_twistMap, CyclicRLEquiv.toCyclicRLHom_apply]; exact BrouwerianImage.ext (val_fst_ncaPhi x)

@[simp, grind =] lemma snd_ntPhi {A : Type*} [NelsonTypeAlgebra A] (x : A) :
    (ntPhi A x).snd = ntProj (∼x) := by
  let _ : NelsonConucleusAlgebra A := NelsonTypeAlgebra.toNelsonConucleusAlgebra
  change (twistMap (NelsonConucleusAlgebra.isCyclicElement_invOneImage (A := A))
    (CommResiduatedLattice.isCyclicElement (ntInvOne A))
    (BrouwerianImage.cyclicRLEquivImage A).toCyclicRLHom (ncaPhi A x)).snd = ntProj (∼x)
  rw [snd_twistMap, CyclicRLEquiv.toCyclicRLHom_apply]; exact BrouwerianImage.ext (val_snd_ncaPhi x)

theorem ntPhi_injective (A : Type*) [NelsonTypeAlgebra A] : Function.Injective (ntPhi A) :=
  fun _ _ h ↦ NelsonTypeAlgebra.isNelsonConucleus_sq_inf_one.eq_of_map_eq_and_map_inv_eq
    (by simpa only [fst_ntPhi, val_ntProj] using congrArg (fun p ↦ p.fst.val) h)
    (by simpa only [snd_ntPhi, val_ntProj] using congrArg (fun p ↦ p.snd.val) h)

theorem ntPhi_mem_sendlewskiTwistProduct {A : Type*} [NelsonTypeAlgebra A] (x : A) :
    ntPhi A x ∈ sendlewskiTwistProduct (ntInvOne A) (ntBooleanFilter A) := by
  rw [mem_sendlewskiTwistProduct_iff, mem_ntBooleanFilter_iff, mem_ntFilterSet_iff,
    fst_ntPhi, snd_ntPhi]
  exact ⟨x, (ntProj_sup x (∼x)).symm⟩

theorem range_ntPhi_eq_sendlewskiTwistSet (A : Type*) [NelsonTypeAlgebra A] :
    Set.range (ntPhi A) = sendlewskiTwistSet (ntInvOne A) (ntBooleanFilter A) := by
  ext p; refine ⟨by rintro ⟨x, rfl⟩; exact ntPhi_mem_sendlewskiTwistProduct x, fun hp ↦ ?_⟩
  let x : A := p.fst.val; let y : A := p.snd.val
  have hx : ntProj x = p.fst := ntProj_val p.fst; have hy : ntProj y = p.snd := ntProj_val p.snd
  have hxy_le : ntProj x ⊓ ntProj y ≤ ntInvOne A := by
    rw [hx, hy]; exact le_sup_left.trans p.mul_sup_mul_le
  have hx_le : ntProj x ≤ ntProj (∼((y ⊓ 1) ^ 2)) :=
    ntProj_inv_sq_inf_one y ▸ le_himp_iff.mpr hxy_le
  have hy_le : ntProj y ≤ ntProj (∼((x ⊓ 1) ^ 2)) :=
    ntProj_inv_sq_inf_one x ▸ le_himp_iff'.mpr hxy_le
  obtain ⟨w, hw⟩ : ∃ w : A, ntProj x ⊔ ntProj y = ntProj (w ⊔ ∼w) := by rw [hx, hy]; exact hp
  let z : A := ((w ⊓ ∼w) ⊔ ∼(NelsonTypeAlgebra.wimp x ((y ⊓ 1) ^ 2)) ⊔
    ∼(NelsonTypeAlgebra.wimp y ((x ⊓ 1) ^ 2))) ⊓ NelsonTypeAlgebra.wimp y ((x ⊓ 1) ^ 2)
  refine ⟨z, Twist.ext ?_ ?_⟩
  · rw [fst_ntPhi, ← hx]
    simp only [z, ntProj_inf, ntProj_sup, ntProj_inv_wimp, ntProj_wimp, ntProj_sq_inf_one,
      inf_eq_left.mpr hx_le, inf_eq_left.mpr hy_le]
    have hw_le : ntProj w ⊓ ntProj (∼w) ≤ ntProj x ⊔ ntProj y := by
      rw [hw, ntProj_sup]; exact inf_le_left.trans le_sup_left
    rw [sup_assoc, sup_eq_right.mpr hw_le, inf_sup_right, inf_eq_left.mpr le_himp, inf_himp_self,
      sup_eq_left.mpr inf_le_right]
  · rw [snd_ntPhi, ← hy]
    have hinv_z : ∼z = ((∼w ⊔ w) ⊓ NelsonTypeAlgebra.wimp x ((y ⊓ 1) ^ 2) ⊓
        NelsonTypeAlgebra.wimp y ((x ⊓ 1) ^ 2)) ⊔ ∼(NelsonTypeAlgebra.wimp y ((x ⊓ 1) ^ 2)) := by
      simp only [z, inv_inf, inv_sup, InvolutiveResiduatedLattice.inv_inv]
    rw [hinv_z, ntProj_sup, ntProj_inf, ntProj_inf, sup_comm (∼w) w, ← hw, ntProj_wimp,
      ntProj_wimp, ntProj_inv_wimp, ntProj_sq_inf_one, inf_eq_left.mpr hy_le]
    have h1 : (ntProj x ⊔ ntProj y) ⊓ (ntProj x ⇨ ntProj y) = ntProj y := by
      rw [inf_sup_right, inf_himp_self, inf_eq_left.mpr le_himp, sup_eq_right.mpr inf_le_right]
    rw [h1, inf_himp_self, sup_eq_right.mpr inf_le_left]

/-- Sendlewski isomorphism $A \cong \mathbf{Tw}(\mathbf{H}_{\mathbf{A}}, \imath, F_A)$. -/
noncomputable def ntEquivSendlewskiTwist (A : Type*) [NelsonTypeAlgebra A] :
    InvolutiveResiduatedLatticeEquiv A
      (sendlewskiTwistProduct (ntInvOne A) (ntBooleanFilter A)) :=
  InvolutiveResiduatedLatticeEquiv.ofBijective
    { toFun := fun x ↦ ⟨ntPhi A x, ntPhi_mem_sendlewskiTwistProduct x⟩
      map_sup' := fun x y ↦ Subtype.ext ((ntPhi A).map_sup x y)
      map_inf' := fun x y ↦ Subtype.ext ((ntPhi A).map_inf x y)
      map_mul' := fun x y ↦ Subtype.ext ((ntPhi A).map_mul x y)
      map_one' := Subtype.ext (ntPhi A).map_one
      map_ldiv' := fun x y ↦ Subtype.ext ((ntPhi A).map_ldiv x y)
      map_rdiv' := fun x y ↦ Subtype.ext ((ntPhi A).map_rdiv x y)
      map_inv' := fun x ↦ Subtype.ext ((ntPhi A).map_inv x) }
    ⟨fun _ _ h ↦ ntPhi_injective A (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ ⟨_, Subtype.ext ((Set.ext_iff.mp (range_ntPhi_eq_sendlewskiTwistSet A) p).mpr
       hp).choose_spec⟩⟩

@[simp, grind =] lemma val_ntEquivSendlewskiTwist {A : Type*} [NelsonTypeAlgebra A] (x : A) :
    (ntEquivSendlewskiTwist A x).1 = ntPhi A x := by rfl
end SendlewskiRepresentation

/-! ### 6. Morphism Lemmas and Categorical Equivalence (`\label{NTequivalence}`) -/

/-- Morphism $(H_1, \imath_1, F_1) \to (H_2, \imath_2, F_2)$ in $\mathcal{BF}_{\mathrm{cy}}$. -/
structure CyclicBFHom (H₁ H₂ : Type*) [GeneralizedHeytingAlgebra H₁] [GeneralizedHeytingAlgebra H₂]
    (i₁ : H₁) (i₂ : H₂) (F₁ : BooleanFilter H₁) (F₂ : BooleanFilter H₂)
    extends LatticeHom H₁ H₂ where
  /-- Preservation of top: $f(\top) = \top$. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of relative pseudocomplementation: $f(x \⇨ y) = f(x) \⇨ f(y)$. -/
  map_himp' : ∀ x y : H₁, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of the distinguished constant: $f(\imath_1) = \imath_2$. -/
  map_cyclic' : toFun i₁ = i₂
  /-- Inclusion of Boolean filters: $x \in F_1 \implies f(x) \in F_2$. -/
  map_mem_filter' : ∀ ⦃x : H₁⦄, x ∈ F₁ → toFun x ∈ F₂

namespace CyclicBFHom
variable {H₁ H₂ H₃ : Type*} [GeneralizedHeytingAlgebra H₁] [GeneralizedHeytingAlgebra H₂]
  [GeneralizedHeytingAlgebra H₃] {i₁ : H₁} {i₂ : H₂} {i₃ : H₃}
  {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂} {F₃ : BooleanFilter H₃}

/-- `FunLike` instance on `CyclicBFHom`. -/
instance instFunLike : FunLike (CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LatticeHom.ext (congrFun h)

@[ext] theorem ext {f g : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂} (h : ∀ x : H₁, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem map_sup (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) (x y : H₁) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] theorem map_inf (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) (x y : H₁) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] theorem map_top (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) : f ⊤ = ⊤ := f.map_top'
@[simp, grind =] theorem map_himp (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) (x y : H₁) :
    f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp, grind =] theorem map_cyclic (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) : f i₁ = i₂ := f.map_cyclic'
theorem map_mem_filter (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) {x : H₁} (hx : x ∈ F₁) : f x ∈ F₂ :=
  f.map_mem_filter' hx

/-- Underlying `CyclicRLHom` when $H_1, H_2$ are viewed as commutative residuated lattices. -/
def toCyclicRLHom (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) :
    let _ : CommResiduatedLattice H₁ := GeneralizedHeytingAlgebra.toCommResiduatedLattice
    let _ : CommResiduatedLattice H₂ := GeneralizedHeytingAlgebra.toCommResiduatedLattice
    CyclicRLHom H₁ H₂ i₁ i₂ :=
  let _ : CommResiduatedLattice H₁ := GeneralizedHeytingAlgebra.toCommResiduatedLattice
  let _ : CommResiduatedLattice H₂ := GeneralizedHeytingAlgebra.toCommResiduatedLattice
  ⟨⟨f, f.map_sup, f.map_inf, f.map_inf, f.map_top, f.map_himp, fun y x ↦ f.map_himp x y⟩,
   f.map_cyclic⟩

variable (H₁ i₁ F₁) in
/-- Identity morphism on $(H_1, \imath_1, F_1)$ in $\mathcal{BF}_{\mathrm{cy}}$. -/
protected def id : CyclicBFHom H₁ H₁ i₁ i₁ F₁ F₁ :=
  { LatticeHom.id H₁ with
    map_top' := rfl, map_himp' := fun _ _ ↦ rfl, map_cyclic' := rfl
    map_mem_filter' := fun _ hx ↦ hx }

@[simp, grind =] theorem id_apply (x : H₁) : CyclicBFHom.id H₁ i₁ F₁ x = x := by rfl

/-- Composition of morphisms in $\mathcal{BF}_{\mathrm{cy}}$. -/
def comp (g : CyclicBFHom H₂ H₃ i₂ i₃ F₂ F₃) (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) :
    CyclicBFHom H₁ H₃ i₁ i₃ F₁ F₃ :=
  { g.toLatticeHom.comp f.toLatticeHom with
    map_top' := by change g (f ⊤) = ⊤; rw [f.map_top, g.map_top]
    map_himp' := fun x y ↦ by change g (f (x ⇨ y)) = g (f x) ⇨ g (f y); rw [f.map_himp, g.map_himp]
    map_cyclic' := by change g (f i₁) = i₃; rw [f.map_cyclic, g.map_cyclic]
    map_mem_filter' := fun _ hx ↦ g.map_mem_filter (f.map_mem_filter hx) }

@[simp, grind =] theorem comp_apply (g : CyclicBFHom H₂ H₃ i₂ i₃ F₂ F₃)
    (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) (x : H₁) : g.comp f x = g (f x) := by rfl
@[simp] theorem comp_id (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) :
    f.comp (CyclicBFHom.id H₁ i₁ F₁) = f := ext fun _ ↦ by simp
@[simp] theorem id_comp (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) :
    (CyclicBFHom.id H₂ i₂ F₂).comp f = f := ext fun _ ↦ by simp
end CyclicBFHom

/-- Bundled object $(\mathbf{H}, \imath, F)$ of the category $\mathcal{BF}_{\mathrm{cy}}$. -/
structure CyclicBFObj where
  /-- Underlying Brouwerian algebra carrier. -/
  carrier : Type u
  /-- Brouwerian algebra instance on `carrier`. -/
  [instGeneralizedHeytingAlgebra : GeneralizedHeytingAlgebra carrier]
  /-- Distinguished cyclic element $\imath \in H$. -/
  cyclic : carrier
  /-- Distinguished Boolean filter $F \subseteq H$. -/
  filter : BooleanFilter carrier

namespace CyclicBFObj
/-- Brouwerian algebra structure on the carrier of `X : CyclicBFObj`. -/
instance instGeneralizedHeytingAlgebraCarrier (X : CyclicBFObj.{u}) :
    GeneralizedHeytingAlgebra X.carrier := X.instGeneralizedHeytingAlgebra

/-- Large category structure on $\mathcal{BF}_{\mathrm{cy}}$. -/
instance instCategory : Category.{u, u + 1} CyclicBFObj.{u} where
  Hom X Y := CyclicBFHom X.carrier Y.carrier X.cyclic Y.cyclic X.filter Y.filter
  id X := CyclicBFHom.id X.carrier X.cyclic X.filter
  comp f g := CyclicBFHom.comp g f
  id_comp _ := CyclicBFHom.comp_id _
  comp_id _ := CyclicBFHom.id_comp _
  assoc _ _ _ := CyclicBFHom.ext fun _ ↦ by simp

/-- `FunLike` instance on morphisms in `CyclicBFObj`. -/
instance instFunLikeHom (X Y : CyclicBFObj.{u}) : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  CyclicBFHom.instFunLike
@[ext] theorem hom_ext {X Y : CyclicBFObj.{u}} {f g : X ⟶ Y} (h : ∀ x : X.carrier, f x = g x) :
    f = g := CyclicBFHom.ext h
@[simp] lemma id_eq (X : CyclicBFObj.{u}) :
    (𝟙 X : X ⟶ X) = CyclicBFHom.id X.carrier X.cyclic X.filter := by rfl
@[simp] lemma comp_eq {X Y Z : CyclicBFObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = CyclicBFHom.comp g f := by rfl
end CyclicBFObj

/-- Bundled object $\mathbf{A}$ of the category $\mathcal{NT}$ of Nelson-type algebras. -/
structure NTObj where
  /-- Underlying carrier type of the Nelson-type algebra. -/
  carrier : Type u
  /-- Nelson-type algebra instance on `carrier`. -/
  [instNelsonTypeAlgebra : NelsonTypeAlgebra carrier]

namespace NTObj
/-- Nelson-type algebra structure on the carrier of `A : NTObj`. -/
instance instNelsonTypeAlgebraCarrier (A : NTObj.{u}) : NelsonTypeAlgebra A.carrier :=
  A.instNelsonTypeAlgebra

/-- Large category structure on $\mathcal{NT}$ with `InvolutiveResiduatedLatticeHom` morphisms. -/
instance instCategory : Category.{u, u + 1} NTObj.{u} where
  Hom A B := InvolutiveResiduatedLatticeHom A.carrier B.carrier
  id A := InvolutiveResiduatedLatticeHom.id A.carrier
  comp f g := InvolutiveResiduatedLatticeHom.comp g f
  id_comp _ := InvolutiveResiduatedLatticeHom.ext fun _ ↦ by simp
  comp_id _ := InvolutiveResiduatedLatticeHom.ext fun _ ↦ by simp
  assoc _ _ _ := InvolutiveResiduatedLatticeHom.ext fun _ ↦ by simp

/-- `FunLike` instance on morphisms in `NTObj`. -/
instance instFunLikeHom (A B : NTObj.{u}) : FunLike (A ⟶ B) A.carrier B.carrier :=
  InvolutiveResiduatedLatticeHom.instFunLike
@[ext] theorem hom_ext {A B : NTObj.{u}} {f g : A ⟶ B} (h : ∀ x : A.carrier, f x = g x) :
    f = g := InvolutiveResiduatedLatticeHom.ext h
@[simp] lemma id_eq (A : NTObj.{u}) :
    (𝟙 A : A ⟶ A) = InvolutiveResiduatedLatticeHom.id A.carrier := by rfl
@[simp] lemma comp_eq {A B C : NTObj.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g) = InvolutiveResiduatedLatticeHom.comp g f := by rfl
end NTObj

/-- Promote an `InvolutiveResiduatedLatticeEquiv` between Nelson-type algebras to an `NTObj` iso. -/
def ntEquivToIso {A B : NTObj.{u}}
    (e : InvolutiveResiduatedLatticeEquiv A.carrier B.carrier) : A ≅ B :=
  ⟨e.toInvolutiveResiduatedLatticeHom, e.symm.toInvolutiveResiduatedLatticeHom,
   by ext x; exact e.left_inv x, by ext y; exact e.right_inv y⟩

section MorphismLemmasAndEquivalence
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

section HomMaps
variable {H₁ H₂ : Type*} [GeneralizedHeytingAlgebra H₁] [GeneralizedHeytingAlgebra H₂]
  {i₁ : H₁} {i₂ : H₂} {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
  {A₁ A₂ : Type*} [NelsonTypeAlgebra A₁] [NelsonTypeAlgebra A₂]

/-- Induced algebraic homomorphism $\mathbf{Tw}(H_1, \imath_1, F_1) \to
\mathbf{Tw}(H_2, \imath_2, F_2)$ via $(a, b) \mapsto (f(a), f(b))$. -/
def sendlewskiTwistMap (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂) :
    InvolutiveResiduatedLatticeHom (sendlewskiTwistProduct i₁ F₁) (sendlewskiTwistProduct i₂ F₂) :=
  let hi₁ := CommResiduatedLattice.isCyclicElement i₁
  let hi₂ := CommResiduatedLattice.isCyclicElement i₂
  let _ := twistCyclicNCA hi₁; let _ := twistCyclicNCA hi₂
  let tf := twistMap hi₁ hi₂ f.toCyclicRLHom
  { toFun := fun x ↦ ⟨tf x.1, by
      change (tf x.1).fst ⊔ (tf x.1).snd ∈ F₂; rw [fst_twistMap, snd_twistMap]
      exact (f.map_sup x.1.fst x.1.snd) ▸ f.map_mem_filter x.2⟩
    map_sup' := fun x y ↦ Subtype.ext (tf.map_sup x.1 y.1)
    map_inf' := fun x y ↦ Subtype.ext (tf.map_inf x.1 y.1)
    map_mul' := fun x y ↦ Subtype.ext (tf.map_mul x.1 y.1)
    map_one' := Subtype.ext tf.map_one
    map_ldiv' := fun x y ↦ Subtype.ext (tf.map_ldiv x.1 y.1)
    map_rdiv' := fun x y ↦ Subtype.ext (tf.map_rdiv x.1 y.1)
    map_inv' := fun x ↦ Subtype.ext (tf.map_inv x.1) }

@[simp, grind =] lemma fst_val_sendlewskiTwistMap (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂)
    (x : sendlewskiTwistProduct i₁ F₁) : (sendlewskiTwistMap f x).1.fst = f x.1.fst :=
  fst_twistMap (CommResiduatedLattice.isCyclicElement i₁)
    (CommResiduatedLattice.isCyclicElement i₂) f.toCyclicRLHom x.1

@[simp, grind =] lemma snd_val_sendlewskiTwistMap (f : CyclicBFHom H₁ H₂ i₁ i₂ F₁ F₂)
    (x : sendlewskiTwistProduct i₁ F₁) : (sendlewskiTwistMap f x).1.snd = f x.1.snd :=
  snd_twistMap (CommResiduatedLattice.isCyclicElement i₁)
    (CommResiduatedLattice.isCyclicElement i₂) f.toCyclicRLHom x.1

private lemma map_sq_inf_one (φ : InvolutiveResiduatedLatticeHom A₁ A₂) (x : A₁) :
    φ ((x ⊓ 1) ^ 2) = (φ x ⊓ 1) ^ 2 := by rw [sq, φ.map_mul, φ.map_inf, φ.map_one, ← sq]

/-- Restriction of a Nelson-type algebra homomorphism $\varphi : A_1 \to A_2$ to
$(\mathbf{H}_{A_1}, \imath_{A_1}, F_{A_1}) \to (\mathbf{H}_{A_2}, \imath_{A_2}, F_{A_2})$. -/
def ntToCyclicBFHom (φ : InvolutiveResiduatedLatticeHom A₁ A₂) :
    CyclicBFHom (BrouwerianImage A₁) (BrouwerianImage A₂)
      (ntInvOne A₁) (ntInvOne A₂) (ntBooleanFilter A₁) (ntBooleanFilter A₂) where
  toFun u := ⟨φ u.val, by rw [← map_sq_inf_one, u.sq_inf_one_eq]⟩
  map_sup' u v := BrouwerianImage.ext (φ.map_sup u.val v.val)
  map_inf' u v := BrouwerianImage.ext <| by
    change φ (((u.val ⊓ v.val) ⊓ 1) ^ 2) = ((φ u.val ⊓ φ v.val) ⊓ 1) ^ 2
    rw [map_sq_inf_one, φ.map_inf]
  map_top' := BrouwerianImage.ext φ.map_one
  map_himp' u v := BrouwerianImage.ext <| by
    change φ ((ldiv u.val v.val ⊓ 1) ^ 2) = (ldiv (φ u.val) (φ v.val) ⊓ 1) ^ 2
    rw [map_sq_inf_one, φ.map_ldiv]
  map_cyclic' := BrouwerianImage.ext <| by
    change φ ((∼(1 : A₁) ⊓ 1) ^ 2) = (∼(1 : A₂) ⊓ 1) ^ 2; rw [map_sq_inf_one, φ.map_inv, φ.map_one]
  map_mem_filter' := by
    rintro u ⟨x, rfl⟩; refine ⟨φ x, BrouwerianImage.ext ?_⟩
    change φ (((x ⊔ ∼x) ⊓ 1) ^ 2) = ((φ x ⊔ ∼(φ x)) ⊓ 1) ^ 2
    rw [map_sq_inf_one, φ.map_sup, φ.map_inv]

@[simp, grind =] lemma val_ntToCyclicBFHom (φ : InvolutiveResiduatedLatticeHom A₁ A₂)
    (u : BrouwerianImage A₁) : (ntToCyclicBFHom φ u).val = φ u.val := by rfl
@[simp, grind =] lemma ntToCyclicBFHom_ntProj (φ : InvolutiveResiduatedLatticeHom A₁ A₂) (x : A₁) :
    ntToCyclicBFHom φ (ntProj x) = ntProj (φ x) := BrouwerianImage.ext (map_sq_inf_one φ x)
end HomMaps

/-- Functor $\mathcal{NT} \to \mathcal{BF}_{\mathrm{cy}}$ sending $\mathbf{A} \mapsto
(\mathbf{H}_{\mathbf{A}}, \imath, F_A)$. -/
@[expose] def ntToCyclicBFFunctor : NTObj.{u} ⥤ CyclicBFObj.{u} where
  obj A := ⟨BrouwerianImage A.carrier, ntInvOne A.carrier, ntBooleanFilter A.carrier⟩
  map φ := ntToCyclicBFHom φ
  map_id _ := CyclicBFHom.ext fun _ ↦ BrouwerianImage.ext (by simp)
  map_comp _ _ := CyclicBFHom.ext fun _ ↦ BrouwerianImage.ext (by simp)

/-- Functor $\mathcal{BF}_{\mathrm{cy}} \to \mathcal{NT}$ sending $(\mathbf{H}, \imath, F) \mapsto
\mathbf{Tw}(\mathbf{H}, \imath, F)$. -/
@[expose] def cyclicBFToNTFunctor : CyclicBFObj.{u} ⥤ NTObj.{u} where
  obj X := @NTObj.mk (sendlewskiTwistProduct X.cyclic X.filter)
    (instNelsonTypeAlgebraSendlewskiTwistProduct X.cyclic X.filter)
  map f := sendlewskiTwistMap f
  map_id _ := InvolutiveResiduatedLatticeHom.ext fun _ ↦ Subtype.ext (Twist.ext (by simp) (by simp))
  map_comp _ _ := InvolutiveResiduatedLatticeHom.ext fun _ ↦
    Subtype.ext (Twist.ext (by simp) (by simp))

/-- Unit natural isomorphism $\mathbf{1}_{\mathcal{NT}} \cong \mathbf{F} \⋙ \mathbf{G}$. -/
noncomputable def ntSendlewskiUnitNatIso :
    𝟭 NTObj.{u} ≅ ntToCyclicBFFunctor.{u} ⋙ cyclicBFToNTFunctor.{u} :=
  NatIso.ofComponents (fun A ↦ ntEquivToIso (ntEquivSendlewskiTwist A.carrier)) fun {A₁ A₂} φ ↦ by
    apply NTObj.hom_ext; intro x; apply Subtype.ext; apply Twist.ext
    · change (ntPhi A₂.carrier (φ x)).fst =
        (sendlewskiTwistMap (ntToCyclicBFHom φ) (ntEquivSendlewskiTwist A₁.carrier x)).1.fst
      rw [fst_ntPhi, fst_val_sendlewskiTwistMap, val_ntEquivSendlewskiTwist, fst_ntPhi,
        ntToCyclicBFHom_ntProj]
    · change (ntPhi A₂.carrier (φ x)).snd =
        (sendlewskiTwistMap (ntToCyclicBFHom φ) (ntEquivSendlewskiTwist A₁.carrier x)).1.snd
      rw [snd_ntPhi, snd_val_sendlewskiTwistMap, val_ntEquivSendlewskiTwist, snd_ntPhi,
        ← φ.map_inv, ntToCyclicBFHom_ntProj]

section CounitHelpers
variable {H : Type u} [GeneralizedHeytingAlgebra H] {i : H} {F : BooleanFilter H}

private lemma brouwerianImage_sendlewski_snd (u : BrouwerianImage (sendlewskiTwistProduct i F)) :
    u.val.1.snd = ldiv u.val.1.fst i := by
  have hu : (NelsonConucleusAlgebra.conucleus u.val).1 = u.val.1 := by
    rw [← sendlewskiTwistProduct_sq_inf_one_eq_conucleus]
    exact congrArg Subtype.val u.sq_inf_one_eq
  exact (congrArg Twist.snd hu).symm.trans
    (snd_twistConucleus_of_cyclic (CommResiduatedLattice.isCyclicElement i) u.val.1)

private lemma brouwerianImage_sendlewski_ext {u v : BrouwerianImage (sendlewskiTwistProduct i F)}
    (h : u.val.1.fst = v.val.1.fst) : u = v := by
  apply BrouwerianImage.ext; apply Subtype.ext; apply Twist.ext h
  rw [brouwerianImage_sendlewski_snd, brouwerianImage_sendlewski_snd, h]

private lemma fst_val_ntProj_sendlewski (q : sendlewskiTwistProduct i F) :
    (ntProj q).val.1.fst = q.1.fst := by
  rw [val_ntProj, sendlewskiTwistProduct_sq_inf_one_eq_conucleus, TwistProduct.val_conucleus,
    fst_twistConucleus]

private lemma fst_val_inf_sendlewski (u v : BrouwerianImage (sendlewskiTwistProduct i F)) :
    (u ⊓ v).val.1.fst = u.val.1.fst ⊓ v.val.1.fst := by
  rw [BrouwerianImage.val_inf, sendlewskiTwistProduct_sq_inf_one_eq_conucleus,
    TwistProduct.val_conucleus, fst_twistConucleus]; rfl

private lemma fst_val_himp_sendlewski (u v : BrouwerianImage (sendlewskiTwistProduct i F)) :
    (u ⇨ v).val.1.fst = u.val.1.fst ⇨ v.val.1.fst := by
  rw [BrouwerianImage.val_himp, sendlewskiTwistProduct_sq_inf_one_eq_conucleus,
    TwistProduct.val_conucleus, fst_twistConucleus]
  change (ldiv u.val.1 v.val.1).fst = ldiv u.val.1.fst v.val.1.fst
  rw [Twist.fst_ldiv, brouwerianImage_sendlewski_snd u, brouwerianImage_sendlewski_snd v]
  refine inf_eq_left.mpr ?_; rw [le_rdiv_iff, le_ldiv_iff, ← mul_assoc]
  exact (ResiduatedLattice.mul_le_mul_right (mul_ldiv_le _ _) _).trans (mul_ldiv_le _ _)

private lemma fst_val_ntInvOne_sendlewski :
    (ntInvOne (sendlewskiTwistProduct i F)).val.1.fst = i :=
  fst_val_ntProj_sendlewski (∼(1 : sendlewskiTwistProduct i F))

private def sendlewskiCounitHom (i : H) (F : BooleanFilter H) :
    CyclicBFHom (BrouwerianImage (sendlewskiTwistProduct i F)) H
      (ntInvOne (sendlewskiTwistProduct i F)) i
      (ntBooleanFilter (sendlewskiTwistProduct i F)) F where
  toFun u := u.val.1.fst
  map_sup' _ _ := rfl
  map_inf' := fst_val_inf_sendlewski
  map_top' := rfl
  map_himp' := fst_val_himp_sendlewski
  map_cyclic' := fst_val_ntInvOne_sendlewski
  map_mem_filter' := by rintro u ⟨q, rfl⟩; rw [fst_val_ntProj_sendlewski]; exact q.2

private def sendlewskiCounitInv (i : H) (F : BooleanFilter H) :
    CyclicBFHom H (BrouwerianImage (sendlewskiTwistProduct i F))
      i (ntInvOne (sendlewskiTwistProduct i F))
      F (ntBooleanFilter (sendlewskiTwistProduct i F)) :=
  let hi : IsCyclicElement i := CommResiduatedLattice.isCyclicElement i
  let mkElem (a : H) : BrouwerianImage (sendlewskiTwistProduct i F) :=
    let p : Twist H i := Twist.mkOfCyclic hi a (a ⇨ i) inf_himp_le
    ⟨⟨p, F.dense_mem a i⟩, by
      rw [sendlewskiTwistProduct_sq_inf_one_eq_conucleus]
      exact Subtype.ext (Twist.ext (fst_twistConucleus i p) (snd_twistConucleus_of_cyclic hi p))⟩
  { toFun := mkElem
    map_sup' := fun _ _ ↦ brouwerianImage_sendlewski_ext rfl
    map_inf' := fun a b ↦ brouwerianImage_sendlewski_ext
      (fst_val_inf_sendlewski (mkElem a) (mkElem b)).symm
    map_top' := brouwerianImage_sendlewski_ext rfl
    map_himp' := fun a b ↦ brouwerianImage_sendlewski_ext
      (fst_val_himp_sendlewski (mkElem a) (mkElem b)).symm
    map_cyclic' := brouwerianImage_sendlewski_ext fst_val_ntInvOne_sendlewski.symm
    map_mem_filter' := fun {c} hc ↦ by
      let p : Twist H i := Twist.mkOfCyclic hi c (c ⊓ i)
        (by change c ⊓ (c ⊓ i) ≤ i; exact inf_le_right.trans inf_le_right)
      let q : sendlewskiTwistProduct i F :=
        ⟨p, by change c ⊔ (c ⊓ i) ∈ F; rw [sup_inf_self]; exact hc⟩
      refine ⟨q, brouwerianImage_sendlewski_ext ?_⟩
      change c = (ntProj (q ⊔ ∼q)).val.1.fst; rw [fst_val_ntProj_sendlewski]
      exact (sup_inf_self (a := c) (b := i)).symm }
end CounitHelpers

/-- Component isomorphism $(\mathbf{F}\mathbf{G})(X) \cong X$ in $\mathcal{BF}_{\mathrm{cy}}$. -/
def sendlewskiCounitIso (X : CyclicBFObj.{u}) :
    (cyclicBFToNTFunctor.{u} ⋙ ntToCyclicBFFunctor.{u}).obj X ≅ X where
  hom := sendlewskiCounitHom X.cyclic X.filter
  inv := sendlewskiCounitInv X.cyclic X.filter
  hom_inv_id := by apply CyclicBFObj.hom_ext; intro u; exact brouwerianImage_sendlewski_ext rfl
  inv_hom_id := by apply CyclicBFObj.hom_ext; intro a; rfl

/-- Counit natural isomorphism $\mathbf{G} \⋙ \mathbf{F} \cong \mathbf{1}$ on
$\mathcal{BF}_{\mathrm{cy}}$. -/
def ntSendlewskiCounitNatIso :
    cyclicBFToNTFunctor.{u} ⋙ ntToCyclicBFFunctor.{u} ≅ 𝟭 CyclicBFObj.{u} :=
  NatIso.ofComponents sendlewskiCounitIso fun f ↦ by
    apply CyclicBFObj.hom_ext; intro u; exact fst_val_sendlewskiTwistMap f u.val

/-- Categorical equivalence between $\mathcal{NT}$ and $\mathcal{BF}_{\mathrm{cy}}$. -/
noncomputable def ntCyclicBFEquivalence : NTObj.{u} ≌ CyclicBFObj.{u} where
  functor := ntToCyclicBFFunctor
  inverse := cyclicBFToNTFunctor
  unitIso := ntSendlewskiUnitNatIso
  counitIso := ntSendlewskiCounitNatIso
  functor_unitIso_comp A := by
    apply CyclicBFObj.hom_ext; intro u; apply BrouwerianImage.ext
    change (ntPhi A.carrier u.val).fst.val = u.val
    rw [fst_ntPhi, val_ntProj]; exact u.sq_inf_one_eq
end MorphismLemmasAndEquivalence

/-! ### 7. Concrete Non-Vacuity Witnesses on $\mathbf{G}_3$ -/

section NonVacuity
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice
attribute [local instance] twistGodelMidNelsonTypeAlgebra

/-- Sendlewski representation isomorphism instantiated on $\mathbf{Tw}(\mathbf{G}_3, a)$. -/
noncomputable def twistGodelMidSendlewskiEquiv :
    InvolutiveResiduatedLatticeEquiv (Twist GodelThree .mid)
      (sendlewskiTwistProduct (ntInvOne (Twist GodelThree .mid))
        (ntBooleanFilter (Twist GodelThree .mid))) :=
  ntEquivSendlewskiTwist (Twist GodelThree .mid)

/-- Proper Boolean filter $F = \{a, 1\}$ on the three-element Gödel chain $\mathbf{G}_3$. -/
def godelProperBooleanFilter : BooleanFilter GodelThree :=
  (IsBooleanFilter.of_top_inf_le (F := {x : GodelThree | x ≠ .zero}) (by decide)
    (by intro x y hx hy; revert x y hx hy; decide)
    (by intro x y hxy hx; revert x y hxy hx; decide)
    (by intro x y; revert x y; decide)).toBooleanFilter

@[simp, grind =] lemma mem_godelProperBooleanFilter_iff {x : GodelThree} :
    x ∈ godelProperBooleanFilter ↔ x ≠ .zero := by rfl

/-- Decidable membership in `godelProperBooleanFilter`. -/
instance instDecidablePredGodelProperBooleanFilter :
    DecidablePred (· ∈ godelProperBooleanFilter) :=
  fun x ↦ decidable_of_iff (x ≠ .zero) mem_godelProperBooleanFilter_iff.symm

/-- Decidable membership in `sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter`. -/
instance instDecidablePredSendlewskiGodelProper :
    DecidablePred (· ∈ sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter) :=
  fun p ↦ decidable_of_iff (p.fst ⊔ p.snd ∈ godelProperBooleanFilter)
    mem_sendlewskiTwistProduct_iff.symm

theorem sendlewskiGodelProper_properties :
    GodelThree.zero ∉ godelProperBooleanFilter ∧
      Fintype.card (sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter) = 7 ∧
      Fintype.card (Twist GodelThree .mid) = 8 ∧
      ¬ IsIntegral (sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter) ∧
      ¬ InvolutiveResiduatedLattice.IsOdd
        (sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter) := by
  let e : sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter ≃
      {ab : GodelThree × GodelThree // ab.1 ⊓ ab.2 ≤ .mid ∧ ab.1 ⊔ ab.2 ≠ .zero} :=
    sendlewskiTwistSetEquivProdSubtype GodelThree.mid godelProperBooleanFilter
  refine ⟨by decide, (Fintype.card_congr e).trans (by decide), card_twist_godelThree.2.1, ?_, ?_⟩
  · intro hInt
    let x : sendlewskiTwistProduct GodelThree.mid godelProperBooleanFilter :=
      ⟨⟨.one, .zero, by decide⟩, mem_sendlewskiTwistProduct_iff.mpr (by decide)⟩
    have h : (1 : Twist GodelThree .mid).snd ≤ GodelThree.zero := (Twist.le_iff.mp (hInt x)).2
    rw [Twist.snd_one] at h
    exact absurd h (by decide)
  · intro hOdd
    have h := congrArg (fun p ↦ p.1.fst) hOdd
    change (InvolutiveResiduatedLattice.inv (1 : Twist GodelThree .mid)).fst =
      (1 : Twist GodelThree .mid).fst at h
    rw [Twist.fst_inv, Twist.snd_one, Twist.fst_one] at h
    exact absurd h (by decide)
end NonVacuity

end Papers.arxiv_2107_14198
