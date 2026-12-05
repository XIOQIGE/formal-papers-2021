module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.ResiduatedTwist.Twist
public import Papers.arxiv_2107_14198.FiniteModels

/-!
# Twist Localization, Motivating Varieties, and Natural Twist Conuclei

This module formalizes Sections 1 and 2 of Manuela Busaniche, Nikolaos Galatos, and Miguel Andrés
Marcos, *Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`):

1. **Section 1 & Section 2.1 bridges**: interdefinability and De Morgan laws in involutive
   residuated lattices, weak conucleus absorption identities `(C6)`–`(C7)`, positive idempotence
   of $(e, \imath)$ in $\mathbf{Tw}(\mathbf{L})$, downset and maximal-locus structure $M_\imath$ of
   $\mathrm{Tw}(L, \imath)$, and finite twist cardinalities from Figures 1–2.
2. **Section 2.2 motivating varieties**: Kalman residuated lattices (`KalmanResiduatedLattice`),
   Nelson residuated lattices (`NelsonResiduatedLattice`), and Nelson paraconsistent residuated
   lattices (`NPcLattice`), together with their canonical twist models $\mathbf{Tw}(\mathbf{L}, 1)$,
   $\mathbf{Tw}(\mathbf{H}, 0)$, and $\mathbf{Tw}(\mathbf{H}, 1)$.
3. **Section 2.3 natural conuclei on twist structures**: the operator
   $\mathbf{n}_{\mathrm{Tw}}(a, b) = (a, (\imath / a) \sqcap (a \backslash \imath))$ on
   $\mathbf{Tw}(\mathbf{L}, \imath)$, its homomorphic and conucleus properties for cyclic $\imath$,
   and a counterexample on $\mathbf{Tw}(\mathbf{2}, 0)$ documenting the typographical duplicate in
   part (2) of Lemma 10.

## Main declarations

- `Papers.arxiv_2107_14198.involution_properties`,
  `Papers.arxiv_2107_14198.weakConucleus_inf_and_div`,
  `Papers.arxiv_2107_14198.unitPair_positiveIdempotent_and_fixed_iff`,
  `Papers.arxiv_2107_14198.twist_downset_and_maximal`,
  `Papers.arxiv_2107_14198.card_twist_twoRL`,
  `Papers.arxiv_2107_14198.card_twist_wajsbergThree`,
  `Papers.arxiv_2107_14198.card_twist_godelThree`,
  `Papers.arxiv_2107_14198.card_twist_sugiharaThree`.
- `Papers.arxiv_2107_14198.KalmanResiduatedLattice`,
  `Papers.arxiv_2107_14198.twistKalmanResiduatedLattice`,
  `Papers.arxiv_2107_14198.NelsonResiduatedLattice`,
  `Papers.arxiv_2107_14198.twistNelsonResiduatedLattice`,
  `Papers.arxiv_2107_14198.NPcLattice`,
  `Papers.arxiv_2107_14198.NPcLattice.toKalmanResiduatedLattice`,
  `Papers.arxiv_2107_14198.twistNPcLattice`.
- `Papers.arxiv_2107_14198.twistConucleus`,
  `Papers.arxiv_2107_14198.twistConucleus_mul`,
  `Papers.arxiv_2107_14198.twistConucleus_sup`,
  `Papers.arxiv_2107_14198.twistConucleus_mul_sup_mul`,
  `Papers.arxiv_2107_14198.isWeakUnitalConucleus_twistConucleus`,
  `Papers.arxiv_2107_14198.not_forall_twistConucleus_sup_eq_self`.

## Source correspondence

From `main.tex` (`arXiv:2107.14198v1`):

- Section 1.2, Lemma 1 (`main.tex:146-152`): `involution_properties`.
- Section 1.3.1, Definition 2 (`main.tex:162-174`) and Lemma 3 (`main.tex:183-190`):
  `Order.ResiduatedLatticeSemigroup.IsWeakConucleus`, `ResiduatedLattice.IsWeakUnitalConucleus`,
  `weakConucleus_inf_and_div`.
- Section 2.1, Lemma 4 (`main.tex:232-237`), Theorem 5 (`main.tex:270-273`), Lemma 6
  (`main.tex:277-280`), and Figures 1–2:
  `unitPair_positiveIdempotent_and_fixed_iff`, `Order.Twist.instInvolutiveResiduatedLattice`,
  `twist_downset_and_maximal`, `card_twist_twoRL`, `card_twist_wajsbergThree`,
  `card_twist_godelThree`, `card_twist_sugiharaThree`.
- Section 2.2, Examples 7–9 (`main.tex:780-824`):
  `KalmanResiduatedLattice`, `twistKalmanResiduatedLattice`, `NelsonResiduatedLattice`,
  `twistNelsonResiduatedLattice`, `NPcLattice`, `NPcLattice.toKalmanResiduatedLattice`,
  `twistNPcLattice`.
- Section 2.3, Lemma 10 (`main.tex:844-852`):
  `twistConucleus`, `twistConucleus_mul`, `twistConucleus_sup`, `twistConucleus_mul_sup_mul`,
  `isWeakUnitalConucleus_twistConucleus`, `not_forall_twistConucleus_sup_eq_self`.

## Formalization notes

In Lemma 10 (Section 2.3, `main.tex:848` and `main.tex:863` of `arXiv:2107.14198v1`), item (2)
prints $\mathbf{n}_{\mathrm{Tw}}((a, b) \vee (c, d)) = \mathbf{n}_{\mathrm{Tw}}(a, b) \vee
\mathbf{n}_{\mathrm{Tw}}(a, b)$ instead of
$\mathbf{n}_{\mathrm{Tw}}((a, b) \vee (c, d)) = \mathbf{n}_{\mathrm{Tw}}(a, b) \vee
\mathbf{n}_{\mathrm{Tw}}(c, d)$ (documented in `README.md#formalization-notes` and refuted on
`Twist TwoRL .zero` by `not_forall_twistConucleus_sup_eq_self`).
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice

/-! ### 1. Preliminaries & Twist Localization Bridges -/

/-- Interdefinability of residuals and multiplication with involution, together with the De Morgan
laws on any involutive residuated lattice. -/
theorem involution_properties {A : Type*} [InvolutiveResiduatedLattice A] (x y : A) :
    (ldiv x y = InvolutiveResiduatedLattice.inv (InvolutiveResiduatedLattice.inv y * x) ∧
      rdiv y x = InvolutiveResiduatedLattice.inv (x * InvolutiveResiduatedLattice.inv y)) ∧
    (x * y = InvolutiveResiduatedLattice.inv (ldiv y (InvolutiveResiduatedLattice.inv x)) ∧
      x * y = InvolutiveResiduatedLattice.inv (rdiv (InvolutiveResiduatedLattice.inv y) x)) ∧
    (InvolutiveResiduatedLattice.inv (x ⊔ y) =
        InvolutiveResiduatedLattice.inv x ⊓ InvolutiveResiduatedLattice.inv y ∧
      InvolutiveResiduatedLattice.inv (x ⊓ y) =
        InvolutiveResiduatedLattice.inv x ⊔ InvolutiveResiduatedLattice.inv y) :=
  ⟨⟨InvolutiveResiduatedLattice.ldiv_eq_inv_mul x y,
    InvolutiveResiduatedLattice.rdiv_eq_inv_mul x y⟩,
   ⟨InvolutiveResiduatedLattice.mul_eq_inv_ldiv x y,
    InvolutiveResiduatedLattice.mul_eq_inv_rdiv x y⟩,
   ⟨InvolutiveResiduatedLattice.inv_sup x y, InvolutiveResiduatedLattice.inv_inf x y⟩⟩

/-- Meet and division absorption laws `(C6)` and `(C7)` for any weak conucleus $\delta$ on a
residuated lattice-ordered semigroup. -/
theorem weakConucleus_inf_and_div {S : Type*} [ResiduatedLatticeSemigroup S] {δ : S → S}
    (hδ : ResiduatedLatticeSemigroup.IsWeakConucleus δ) (x y : S) :
    δ (x ⊓ y) = δ (δ x ⊓ δ y) ∧
      δ (ResiduatedSemigroup.ldiv (δ x) y) = δ (ResiduatedSemigroup.ldiv (δ x) (δ y)) ∧
      δ (ResiduatedSemigroup.rdiv y (δ x)) = δ (ResiduatedSemigroup.rdiv (δ y) (δ x)) :=
  ⟨hδ.map_inf_apply x y, hδ.map_ldiv_apply_left x y, hδ.map_rdiv_apply_right y x⟩

/-- For any residuated lattice $L$ and $\imath \in L$, $(1, \imath)$ is a positive idempotent of
$\mathbf{Tw}(L)$ whose double-division conucleus fixes $(a, b)$ iff $ab \sqcup ba \le \imath$. -/
theorem unitPair_positiveIdempotent_and_fixed_iff {L : Type*} [ResiduatedLattice L] (i : L) :
    ResiduatedLatticeSemigroup.IsPositiveIdempotent (FullTwist.unitPair i) ∧
      ∀ p : FullTwist L,
        ResiduatedLatticeSemigroup.doubleDiv (FullTwist.unitPair i) p = p ↔
          p.fst * p.snd ⊔ p.snd * p.fst ≤ i :=
  ⟨FullTwist.isPositiveIdempotent_unitPair i, fun _ ↦ FullTwist.doubleDiv_unitPair_eq_self_iff⟩

/-- Downset, maximal-locus, and downward-closure decomposition of $\mathrm{Tw}(L, \imath)$
inside the direct product lattice $L \times L$. -/
theorem twist_downset_and_maximal {L : Type*} [ResiduatedLattice L] (i : L) :
    IsLowerSet (twistPairSet i) ∧
      (∀ p : L × L, Maximal (· ∈ twistPairSet i) p ↔ p ∈ twistMaximalLocus i) ∧
      twistPairSet i = {p : L × L | ∃ m ∈ twistMaximalLocus i, p ≤ m} :=
  ⟨isLowerSet_twistPairSet i, fun _ ↦ maximal_twistPairSet_iff,
   twistPairSet_eq_downClosure_twistMaximalLocus i⟩

/-- Cardinalities of all twist structures over the two-element Boolean residuated lattice
$\mathbf{2}$ (Figure 1, `\label{2_element_twists}`): $|\mathrm{Tw}(\mathbf{2}, 0)| = 3$ and
$|\mathrm{Tw}(\mathbf{2}, 1)| = 4$. -/
theorem card_twist_twoRL :
    Fintype.card (Twist TwoRL .zero) = 3 ∧ Fintype.card (Twist TwoRL .one) = 4 := by decide

/-- Cardinalities of all twist structures over the three-element Wajsberg chain $\mathbf{\L}_3$
(Figure 2, `\label{3_element_twists}`): $6$, $8$, and $9$. -/
theorem card_twist_wajsbergThree :
    Fintype.card (Twist WajsbergThree .zero) = 6 ∧
      Fintype.card (Twist WajsbergThree .mid) = 8 ∧
      Fintype.card (Twist WajsbergThree .one) = 9 := by decide

/-- Cardinalities of all twist structures over the three-element Gödel hoop $\mathbf{G}_3$
(Figure 2, `\label{3_element_twists}`): $5$, $8$, and $9$. -/
theorem card_twist_godelThree :
    Fintype.card (Twist GodelThree .zero) = 5 ∧
      Fintype.card (Twist GodelThree .mid) = 8 ∧
      Fintype.card (Twist GodelThree .one) = 9 := by decide

/-- Cardinalities of all twist structures over the three-element Sugihara monoid $\mathbf{S}_3$
(Figure 2, `\label{3_element_twists}`): $5$, $6$, and $9$. -/
theorem card_twist_sugiharaThree :
    Fintype.card (Twist SugiharaThree .zero) = 5 ∧
      Fintype.card (Twist SugiharaThree .unit) = 6 ∧
      Fintype.card (Twist SugiharaThree .top) = 9 := by decide

/-! ### 2. Motivating Examples (Kalman, Nelson, and Paraconsistent Nelson Lattices) -/

/-- A Kalman residuated lattice is a commutative residuated lattice satisfying `(K1)`–`(K5)`:
odd involution `(x ⇨ 1) ⇨ 1 = x`, negative-cone multiplicativity `(x * y) ⊓ 1 = (x ⊓ 1) * (y ⊓ 1)`,
implication decomposition `((x ⊓ 1) ⇨ y) ⊓ (x ⇨ (y ⊔ 1)) = x ⇨ y`, and the two $1$-distributivity
identities `1 ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y)` and `x ⊓ (y ⊔ 1) = (x ⊓ y) ⊔ (x ⊓ 1)`. -/
class KalmanResiduatedLattice (A : Type*) extends CommResiduatedLattice A where
  /-- `(K1)`: odd double-negation identity $(x \to 1) \to 1 = x$. -/
  himp_one_himp_one : ∀ x : A, (x ⇨ 1) ⇨ 1 = x
  /-- `(K2)`: $(x \cdot y) \sqcap 1 = (x \sqcap 1) \cdot (y \sqcap 1)$. -/
  mul_inf_one : ∀ x y : A, (x * y) ⊓ 1 = (x ⊓ 1) * (y ⊓ 1)
  /-- `(K3)`: Kalman implication decomposition $((x \sqcap 1) \to y) \sqcap (x \to (y \sqcup 1)) =
  x \to y$. -/
  kalman_himp : ∀ x y : A, ((x ⊓ 1) ⇨ y) ⊓ (x ⇨ (y ⊔ 1)) = x ⇨ y
  /-- `(K4)`: meet with $1$ distributes over join: $1 \sqcap (x \sqcup y) = (1 \sqcap x) \sqcup
  (1 \sqcap y)$. -/
  one_inf_sup : ∀ x y : A, 1 ⊓ (x ⊔ y) = (1 ⊓ x) ⊔ (1 ⊓ y)
  /-- `(K5)`: join with $1$ distributes under meet: $x \sqcap (y \sqcup 1) = (x \sqcap y) \sqcup
  (x \sqcap 1)$. -/
  inf_sup_one : ∀ x y : A, x ⊓ (y ⊔ 1) = (x ⊓ y) ⊔ (x ⊓ 1)

namespace KalmanResiduatedLattice

section Basic
variable {A : Type*} [KalmanResiduatedLattice A]

/-- Canonical involutive residuated lattice expansion of a `KalmanResiduatedLattice` with
${\sim}x = x \to 1$. -/
@[instance_reducible]
def toInvolutiveResiduatedLattice : InvolutiveResiduatedLattice A :=
  InvolutiveResiduatedLattice.ofCommOdd himp_one_himp_one

@[simp, grind =] lemma inv_apply (x : A) :
    @InvolutiveResiduatedLattice.inv A toInvolutiveResiduatedLattice x = x ⇨ 1 := by rfl

/-- Every Kalman residuated lattice is an odd involutive residuated lattice (${\sim}1 = 1$). -/
theorem isOdd : @InvolutiveResiduatedLattice.IsOdd A toInvolutiveResiduatedLattice :=
  InvolutiveResiduatedLattice.isOdd_ofCommOdd himp_one_himp_one

/-- Equivalence of the two forms of `(K3)` via contraposition:
$((y \to 1) \sqcap 1) \to (x \to 1) = x \to (y \sqcup 1)$. -/
theorem himp_inv_inf_one_eq (x y : A) :
    (((y ⇨ 1) ⊓ 1) ⇨ (x ⇨ 1)) = x ⇨ (y ⊔ 1) := by
  let inst := toInvolutiveResiduatedLattice (A := A)
  have h1 : (1 : A) ⇨ 1 = 1 := isOdd
  have hdm : (((y ⇨ 1) ⊓ 1) ⇨ 1) = y ⊔ 1 := by
    have := @InvolutiveResiduatedLattice.inv_inf A inst (y ⇨ 1) 1
    simpa only [inv_apply, himp_one_himp_one, h1] using this
  have hcp := @InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv A inst ((y ⇨ 1) ⊓ 1) x
  simpa only [CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.rdiv_eq_himp,
    inv_apply, hdm] using hcp

/-- Second form of `(K3)`: $((x \sqcap 1) \to y) \sqcap (((y \to 1) \sqcap 1) \to (x \to 1)) =
x \to y$. -/
theorem kalman_himp_inv (x y : A) :
    ((x ⊓ 1) ⇨ y) ⊓ (((y ⇨ 1) ⊓ 1) ⇨ (x ⇨ 1)) = x ⇨ y := by
  rw [himp_inv_inf_one_eq, kalman_himp]

end Basic

end KalmanResiduatedLattice

/-- For any integral commutative residuated lattice $L$, $\mathbf{Tw}(L, 1)$ is a Kalman residuated
lattice. -/
@[instance_reducible]
def twistKalmanResiduatedLattice {L : Type*} [CommResiduatedLattice L] (hInt : IsIntegral L) :
    KalmanResiduatedLattice (Twist L 1) :=
  let instCRL := Twist.toCommResiduatedLattice (L := L) 1
  have h1 : ∀ a : L, a ⇨ 1 = 1 := fun a ↦
    le_antisymm (hInt _) (CommResiduatedLattice.one_le_himp_iff.mpr (hInt a))
  { instCRL with
    himp_one_himp_one x := by
      apply Twist.ext
      · change ((x.fst ⇨ 1) ⊓ (1 ⇨ x.snd) ⇨ 1) ⊓ (1 ⇨ 1 * x.fst) = x.fst
        rw [h1, CommResiduatedLattice.one_himp, one_mul, inf_eq_right.mpr (hInt x.fst)]
      · change 1 * ((x.fst ⇨ 1) ⊓ (1 ⇨ x.snd)) = x.snd
        rw [one_mul, h1, CommResiduatedLattice.one_himp, inf_eq_right.mpr (hInt x.snd)]
    mul_inf_one x y := by
      apply Twist.ext
      · change (x.fst * y.fst) ⊓ 1 = (x.fst ⊓ 1) * (y.fst ⊓ 1)
        rw [inf_eq_left.mpr (hInt _), inf_eq_left.mpr (hInt x.fst), inf_eq_left.mpr (hInt y.fst)]
      · change ((x.fst ⇨ y.snd) ⊓ (y.fst ⇨ x.snd)) ⊔ 1 =
            ((x.fst ⊓ 1) ⇨ (y.snd ⊔ 1)) ⊓ ((y.fst ⊓ 1) ⇨ (x.snd ⊔ 1))
        rw [sup_eq_right.mpr (hInt _), sup_eq_right.mpr (hInt y.snd),
          sup_eq_right.mpr (hInt x.snd), h1, h1, inf_idem]
    kalman_himp x y := by
      apply Twist.ext
      · change (((x.fst ⊓ 1) ⇨ y.fst) ⊓ (y.snd ⇨ (x.snd ⊔ 1))) ⊓
            ((x.fst ⇨ (y.fst ⊔ 1)) ⊓ ((y.snd ⊓ 1) ⇨ x.snd)) =
            (x.fst ⇨ y.fst) ⊓ (y.snd ⇨ x.snd)
        rw [inf_eq_left.mpr (hInt x.fst), sup_eq_right.mpr (hInt x.snd),
          sup_eq_right.mpr (hInt y.fst), inf_eq_left.mpr (hInt y.snd), h1, h1,
          inf_eq_left.mpr (hInt _), inf_eq_right.mpr (hInt _)]
      · change (y.snd * (x.fst ⊓ 1)) ⊔ ((y.snd ⊓ 1) * x.fst) = y.snd * x.fst
        rw [inf_eq_left.mpr (hInt x.fst), inf_eq_left.mpr (hInt y.snd), sup_idem]
    one_inf_sup x y := by
      apply Twist.ext
      · change 1 ⊓ (x.fst ⊔ y.fst) = (1 ⊓ x.fst) ⊔ (1 ⊓ y.fst)
        rw [inf_eq_right.mpr (hInt _), inf_eq_right.mpr (hInt x.fst),
          inf_eq_right.mpr (hInt y.fst)]
      · change 1 ⊔ (x.snd ⊓ y.snd) = (1 ⊔ x.snd) ⊓ (1 ⊔ y.snd)
        rw [sup_eq_left.mpr (hInt _), sup_eq_left.mpr (hInt x.snd), sup_eq_left.mpr (hInt y.snd),
          inf_idem]
    inf_sup_one x y := by
      apply Twist.ext
      · change x.fst ⊓ (y.fst ⊔ 1) = (x.fst ⊓ y.fst) ⊔ (x.fst ⊓ 1)
        rw [sup_eq_right.mpr (hInt y.fst), inf_eq_left.mpr (hInt x.fst), sup_comm, sup_inf_self]
      · change x.snd ⊔ (y.snd ⊓ 1) = (x.snd ⊔ y.snd) ⊓ (x.snd ⊔ 1)
        rw [inf_eq_left.mpr (hInt y.snd), sup_eq_right.mpr (hInt x.snd),
          inf_eq_left.mpr (hInt _)] }

/-- A Nelson residuated lattice is a bounded integral commutative residuated lattice satisfying
`(NRL1)` $\neg\neg x = x$ and `(NRL2)` $(x^2 \to y) \sqcap ((\neg y)^2 \to \neg x) = x \to y$ for
$\neg x := x \to \bot$. -/
class NelsonResiduatedLattice (A : Type*) extends CommResiduatedLattice A, OrderBot A where
  /-- Integrality: $x \le 1$ for all $x \in A$. -/
  integral : ∀ x : A, x ≤ 1
  /-- `(NRL1)`: involutive negation $(x \to \bot) \to \bot = x$. -/
  neg_neg : ∀ x : A, (x ⇨ ⊥) ⇨ ⊥ = x
  /-- `(NRL2)`: Nelson implication identity $(x^2 \to y) \sqcap (((y \to \bot)^2) \to (x \to \bot))
  = x \to y$. -/
  nelson_himp : ∀ x y : A, (x ^ 2 ⇨ y) ⊓ ((y ⇨ ⊥) ^ 2 ⇨ (x ⇨ ⊥)) = x ⇨ y

/-- The three-element Wajsberg chain $\mathbf{\L}_3$ (`WajsbergThree`) is a non-degenerate
`NelsonResiduatedLattice`. -/
instance instNelsonResiduatedLatticeWajsbergThree : NelsonResiduatedLattice WajsbergThree where
  integral := WajsbergThree.isIntegral
  neg_neg := WajsbergThree.himp_bot_himp_bot
  nelson_himp x y := by rw [sq, sq]; cases x <;> cases y <;> decide

section BrouwerianTwistModels
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- For any Heyting algebra $H$ (viewed as a bounded commutative residuated lattice with
$x \cdot y = x \sqcap y$), $\mathbf{Tw}(H, 0)$ with bottom $(0, 1)$ is a Nelson residuated
lattice. -/
@[instance_reducible]
def twistNelsonResiduatedLattice {H : Type*} [HeytingAlgebra H] :
    NelsonResiduatedLattice (Twist H ⊥) := by
  let instCRL := Twist.toCommResiduatedLattice (L := H) ⊥
  let _ : BoundedOrder (Twist H ⊥) := Twist.instBoundedOrder (L := H) ⊥
  have htop : ldiv (⊥ : H) ⊥ = ⊤ := ResiduatedLattice.ldiv_bot_bot_eq_top
  have hdisj : ∀ z : Twist H ⊥, z.fst ⊓ z.snd ≤ ⊥ := fun z ↦ le_sup_left.trans z.mul_sup_mul_le
  have hneg : ∀ z : Twist H ⊥, ldiv z (⊥ : Twist H ⊥) = InvolutiveResiduatedLattice.inv z := by
    intro z
    have hz : z.snd ≤ z.fst ⇨ ⊥ := le_himp_iff'.mpr (hdisj z)
    apply Twist.ext
    · change (z.fst ⇨ ⊥) ⊓ (ldiv (⊥ : H) ⊥ ⇨ z.snd) = z.snd
      rw [htop, top_himp, inf_eq_right.mpr hz]
    · change ldiv (⊥ : H) ⊥ ⊓ z.fst = z.fst
      rw [htop, top_inf_eq]
  have hldiv_sq : ∀ u v : Twist H ⊥,
      ldiv (u * u) v =
        ⟨u.fst ⇨ v.fst, v.snd ⊓ u.fst, by
          change ((u.fst ⇨ v.fst) ⊓ (v.snd ⊓ u.fst)) ⊔ ((v.snd ⊓ u.fst) ⊓ (u.fst ⇨ v.fst)) ≤ ⊥
          rw [inf_comm (v.snd ⊓ u.fst), sup_idem]
          calc (u.fst ⇨ v.fst) ⊓ (v.snd ⊓ u.fst)
              = ((u.fst ⇨ v.fst) ⊓ u.fst) ⊓ v.snd := by ac_rfl
            _ = (v.fst ⊓ u.fst) ⊓ v.snd := by rw [himp_inf_self]
            _ ≤ v.fst ⊓ v.snd := inf_le_inf_right _ inf_le_left
            _ ≤ ⊥ := hdisj v⟩ := by
    intro u v
    have hu_himp : u.fst ⇨ u.snd = u.fst ⇨ ⊥ :=
      le_antisymm
        (le_himp_iff'.mpr (by rw [inf_himp_self]; exact hdisj u))
        (himp_le_himp_left bot_le)
    have hle : u.fst ⇨ v.fst ≤ v.snd ⇨ (u.fst ⇨ ⊥) := by
      rw [le_himp_iff', le_himp_iff']
      calc u.fst ⊓ (v.snd ⊓ (u.fst ⇨ v.fst))
          = (u.fst ⊓ (u.fst ⇨ v.fst)) ⊓ v.snd := by ac_rfl
        _ = (u.fst ⊓ v.fst) ⊓ v.snd := by rw [inf_himp_self]
        _ ≤ v.fst ⊓ v.snd := inf_le_inf_right _ inf_le_right
        _ ≤ ⊥ := hdisj v
    apply Twist.ext
    · change ((u.fst ⊓ u.fst) ⇨ v.fst) ⊓ (v.snd ⇨ ((u.fst ⇨ u.snd) ⊓ (u.fst ⇨ u.snd))) =
          u.fst ⇨ v.fst
      rw [inf_idem, inf_idem, hu_himp, inf_eq_left.mpr hle]
    · change v.snd ⊓ (u.fst ⊓ u.fst) = v.snd ⊓ u.fst
      rw [inf_idem]
  refine
    { instCRL, Twist.instBoundedOrder (L := H) ⊥ with
      integral := fun x ↦ ⟨le_top, bot_le⟩
      neg_neg := fun x ↦ by
        change ldiv (ldiv x ⊥) ⊥ = x
        rw [hneg, hneg, InvolutiveResiduatedLattice.inv_inv]
      nelson_himp := fun x y ↦ ?_ }
  rw [sq, sq]
  change ldiv (x * x) y ⊓ ldiv (ldiv y ⊥ * ldiv y ⊥) (ldiv x ⊥) = ldiv x y
  rw [hneg y, hneg x, hldiv_sq x y, hldiv_sq (InvolutiveResiduatedLattice.inv y)
    (InvolutiveResiduatedLattice.inv x)]
  apply Twist.ext
  · rfl
  · change (y.snd ⊓ x.fst) ⊔ (x.fst ⊓ y.snd) = y.snd ⊓ x.fst
    rw [inf_comm x.fst y.snd, sup_idem]

end BrouwerianTwistModels

/-- A Nelson paraconsistent residuated lattice (`NPcLattice`) is an odd distributive commutative
residuated lattice satisfying `(NPc1)`–`(NPc4)`. -/
class NPcLattice (A : Type*) extends CommResiduatedLattice A, IsDistrib A where
  /-- `(NPc1)`: odd involution $(x \to 1) \to 1 = x$. -/
  himp_one_himp_one : ∀ x : A, (x ⇨ 1) ⇨ 1 = x
  /-- `(NPc2)`: $(x \cdot y) \sqcap 1 = (x \sqcap 1) \cdot (y \sqcap 1)$. -/
  mul_inf_one : ∀ x y : A, (x * y) ⊓ 1 = (x ⊓ 1) * (y ⊓ 1)
  /-- `(NPc3)`: negative-cone idempotence $(x \sqcap 1)^2 = x \sqcap 1$. -/
  inf_one_sq : ∀ x : A, (x ⊓ 1) ^ 2 = x ⊓ 1
  /-- `(NPc4)`: $((x \sqcap 1) \to y) \sqcap (x \to (y \sqcup 1)) = x \to y$. -/
  npc_himp : ∀ x y : A, ((x ⊓ 1) ⇨ y) ⊓ (x ⇨ (y ⊔ 1)) = x ⇨ y

/-- Every Nelson paraconsistent residuated lattice is a Kalman residuated lattice. -/
@[instance_reducible]
def NPcLattice.toKalmanResiduatedLattice {A : Type*} [NPcLattice A] :
    KalmanResiduatedLattice A :=
  let instD : DistribLattice A := IsDistrib.toDistribLattice
  { himp_one_himp_one := NPcLattice.himp_one_himp_one
    mul_inf_one := NPcLattice.mul_inf_one
    kalman_himp := NPcLattice.npc_himp
    one_inf_sup := @inf_sup_left A instD 1
    inf_sup_one := fun x y ↦ @inf_sup_left A instD x y 1 }

/-- The three-element non-integral Sugihara monoid $\mathbf{S}_3$ (`SugiharaThree`) is a
`NPcLattice`. -/
instance instNPcLatticeSugiharaThree : NPcLattice SugiharaThree where
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  himp_one_himp_one := SugiharaThree.himp_one_himp_one
  mul_inf_one x y := by cases x <;> cases y <;> decide
  inf_one_sq x := by rw [sq]; cases x <;> decide
  npc_himp x y := by cases x <;> cases y <;> decide

/-- The three-element non-integral Sugihara monoid $\mathbf{S}_3$ (`SugiharaThree`) is a
`KalmanResiduatedLattice`. -/
instance instKalmanResiduatedLatticeSugiharaThree : KalmanResiduatedLattice SugiharaThree :=
  NPcLattice.toKalmanResiduatedLattice

section NPcTwistModels
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- For any Brouwerian algebra (`GeneralizedHeytingAlgebra`) $H$, $\mathbf{Tw}(H, 1)$ is a Nelson
paraconsistent residuated lattice. -/
@[instance_reducible]
def twistNPcLattice {H : Type*} [GeneralizedHeytingAlgebra H] :
    NPcLattice (Twist H ⊤) := by
  let instK := twistKalmanResiduatedLattice (L := H) (fun _ ↦ le_top)
  refine
    { instK.toCommResiduatedLattice, Twist.instIsDistrib (L := H) ⊤ with
      himp_one_himp_one := instK.himp_one_himp_one
      mul_inf_one := instK.mul_inf_one
      inf_one_sq := fun x ↦ ?_
      npc_himp := instK.kalman_himp }
  rw [sq]
  apply Twist.ext
  · change (x.fst ⊓ ⊤) ⊓ (x.fst ⊓ ⊤) = x.fst ⊓ ⊤
    rw [inf_idem]
  · change ((x.fst ⊓ ⊤) ⇨ (x.snd ⊔ ⊤)) ⊓ ((x.fst ⊓ ⊤) ⇨ (x.snd ⊔ ⊤)) = x.snd ⊔ ⊤
    rw [sup_top_eq, himp_top, inf_idem]

end NPcTwistModels

/-! ### 3. Natural Conuclei on Twist Structures (Section 2.3) -/

/-- The natural twist operator $\mathbf{n}_{\mathrm{Tw}}(a, b) = (a, (\imath / a) \sqcap
(a \backslash \imath))$ on $\mathbf{Tw}(L, \imath)$. -/
def twistConucleus {L : Type*} [ResiduatedLattice L] (i : L) (x : Twist L i) : Twist L i :=
  ⟨x.fst, twistPolar i x.fst, by
    rw [sup_comm, ← le_twistPolar_iff_mul_sup_mul_le]⟩

lemma twistConucleus_def {L : Type*} [ResiduatedLattice L] (i : L) (x : Twist L i) :
    twistConucleus i x =
      ⟨x.fst, twistPolar i x.fst, by rw [sup_comm, ← le_twistPolar_iff_mul_sup_mul_le]⟩ := by rfl

@[simp, grind =] lemma fst_twistConucleus {L : Type*} [ResiduatedLattice L] (i : L)
    (x : Twist L i) : (twistConucleus i x).fst = x.fst := by rfl

@[simp, grind =] lemma snd_twistConucleus {L : Type*} [ResiduatedLattice L] (i : L)
    (x : Twist L i) : (twistConucleus i x).snd = rdiv i x.fst ⊓ ldiv x.fst i := by rfl

/-- When $\imath \in L$ is cyclic, $\mathbf{n}_{\mathrm{Tw}}(a, b) = (a, a \backslash \imath)$. -/
theorem snd_twistConucleus_of_cyclic {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (x : Twist L i) :
    (twistConucleus i x).snd = ldiv x.fst i := by
  rw [snd_twistConucleus, ← twistPolar_def]
  exact hi.twistPolar_eq_ldiv x.fst

lemma twistConucleus_le_self {L : Type*} [ResiduatedLattice L] (i : L)
    (x : Twist L i) : twistConucleus i x ≤ x := by
  rw [Twist.le_iff, fst_twistConucleus, snd_twistConucleus, ← twistPolar_def]
  exact ⟨le_rfl, le_twistPolar_iff_mul_sup_mul_le.mpr (by rw [sup_comm]; exact x.3)⟩

@[simp, grind =] lemma twistConucleus_idem {L : Type*} [ResiduatedLattice L] (i : L)
    (x : Twist L i) : twistConucleus i (twistConucleus i x) = twistConucleus i x := by
  apply Twist.ext <;> simp

theorem twistConucleus_mono {L : Type*} [ResiduatedLattice L] (i : L) :
    Monotone (twistConucleus i) := by
  intro x y h
  rw [Twist.le_iff] at h ⊢
  simp only [fst_twistConucleus, snd_twistConucleus, ← twistPolar_def]
  exact ⟨h.1, twistPolar_antitone i h.1⟩

@[simp, grind =] theorem twistConucleus_one {L : Type*} [ResiduatedLattice L] (i : L) :
    twistConucleus i (1 : Twist L i) = 1 := by
  apply Twist.ext
  · simp
  · rw [snd_twistConucleus, ← twistPolar_def, Twist.fst_one, Twist.snd_one, twistPolar_one]

/-- For cyclic $\imath \in L$, $\mathbf{n}_{\mathrm{Tw}}$ preserves multiplication on
$\mathbf{Tw}(L, \imath)$. -/
theorem twistConucleus_mul {L : Type*} [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i)
    (x y : Twist L i) :
    twistConucleus i (x * y) = twistConucleus i x * twistConucleus i y := by
  apply Twist.ext
  · simp
  · rw [snd_twistConucleus_of_cyclic hi, Twist.snd_mul, snd_twistConucleus_of_cyclic hi,
      snd_twistConucleus_of_cyclic hi, fst_twistConucleus, fst_twistConucleus, Twist.fst_mul]
    have h1 : rdiv (ldiv y.fst i) x.fst = ldiv (x.fst * y.fst) i := by
      rw [hi y.fst, rdiv_rdiv, ← hi (x.fst * y.fst)]
    have h2 : ldiv y.fst (ldiv x.fst i) = ldiv (x.fst * y.fst) i := ldiv_ldiv x.fst y.fst i
    rw [h1, h2, inf_idem]

/-- For cyclic $\imath \in L$, $\mathbf{n}_{\mathrm{Tw}}$ preserves binary joins on
$\mathbf{Tw}(L, \imath)$ (repaired from the typographical duplicate $\mathbf{n}_{\mathrm{Tw}}(x)$
in `main.tex:848`). -/
theorem twistConucleus_sup {L : Type*} [ResiduatedLattice L] {i : L} (hi : IsCyclicElement i)
    (x y : Twist L i) :
    twistConucleus i (x ⊔ y) = twistConucleus i x ⊔ twistConucleus i y := by
  apply Twist.ext
  · simp
  · rw [snd_twistConucleus_of_cyclic hi, Twist.snd_sup, snd_twistConucleus_of_cyclic hi,
      snd_twistConucleus_of_cyclic hi, Twist.fst_sup, sup_ldiv]

/-- Counterexample on $\mathbf{Tw}(\mathbf{2}, 0)$: the literal equation
$\mathbf{n}_{\mathrm{Tw}}(x \vee y) = \mathbf{n}_{\mathrm{Tw}}(x) \vee \mathbf{n}_{\mathrm{Tw}}(x)$
printed in Lemma 10 (`main.tex:848`) fails at $x = (0, 1)$ and $y = (1, 0)$. -/
theorem not_forall_twistConucleus_sup_eq_self :
    ∃ (i : TwoRL) (_ : IsCyclicElement i) (x y : Twist TwoRL i),
      twistConucleus i (x ⊔ y) ≠ twistConucleus i x ⊔ twistConucleus i x := by
  refine ⟨TwoRL.zero, CommResiduatedLattice.isCyclicElement TwoRL.zero,
    ⟨TwoRL.zero, TwoRL.one, by decide⟩, ⟨TwoRL.one, TwoRL.zero, by decide⟩, ?_⟩
  intro h
  have hfst := congrArg Twist.fst h
  simp only [fst_twistConucleus, Twist.fst_sup, sup_idem] at hfst
  exact absurd hfst (by decide)

/-- For cyclic $\imath \in L$, $(\mathbf{n}_{\mathrm{Tw}}(x) \cdot y) \sqcup
(x \cdot \mathbf{n}_{\mathrm{Tw}}(y)) = x \cdot y$ holds on $\mathbf{Tw}(L, \imath)$. -/
theorem twistConucleus_mul_sup_mul {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) (x y : Twist L i) :
    twistConucleus i x * y ⊔ x * twistConucleus i y = x * y := by
  apply Twist.ext
  · simp only [Twist.fst_sup, Twist.fst_mul, fst_twistConucleus, sup_idem]
  · rw [Twist.snd_sup, Twist.snd_mul, Twist.snd_mul, Twist.snd_mul,
      fst_twistConucleus, fst_twistConucleus,
      snd_twistConucleus_of_cyclic hi, snd_twistConucleus_of_cyclic hi]
    have h1 : ldiv y.fst (ldiv x.fst i) = ldiv (x.fst * y.fst) i := ldiv_ldiv x.fst y.fst i
    have h2 : rdiv (ldiv y.fst i) x.fst = ldiv (x.fst * y.fst) i := by
      rw [hi y.fst, rdiv_rdiv, ← hi (x.fst * y.fst)]
    have hbound : rdiv y.snd x.fst ⊓ ldiv y.fst x.snd ≤ ldiv (x.fst * y.fst) i := by
      rw [le_ldiv_iff, mul_assoc]
      calc x.fst * (y.fst * (rdiv y.snd x.fst ⊓ ldiv y.fst x.snd))
          ≤ x.fst * (y.fst * ldiv y.fst x.snd) :=
            ResiduatedLattice.mul_le_mul_left
              (ResiduatedLattice.mul_le_mul_left inf_le_right y.fst) x.fst
        _ ≤ x.fst * x.snd :=
            ResiduatedLattice.mul_le_mul_left (mul_ldiv_le y.fst x.snd) x.fst
        _ ≤ i := le_sup_left.trans x.3
    rw [h1, h2]
    refine le_antisymm
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      (le_inf (le_inf inf_le_left hbound) (le_inf hbound inf_le_right))

/-- For cyclic $\imath \in L$, $\mathbf{n}_{\mathrm{Tw}}$ is a conucleus on
$\mathbf{Tw}(L, \imath)$. -/
theorem isWeakUnitalConucleus_twistConucleus {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) :
    IsWeakUnitalConucleus (twistConucleus i) :=
  ⟨⟨⟨twistConucleus_mono i, twistConucleus_idem i, twistConucleus_le_self i⟩,
    fun x y ↦ (twistConucleus_mul hi x y).symm.le⟩,
   fun x ↦ by rw [twistConucleus_one, one_mul, mul_one]; exact ⟨rfl, rfl⟩⟩

end Papers.arxiv_2107_14198
