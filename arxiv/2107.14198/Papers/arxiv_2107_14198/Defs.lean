module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2107_14198.MotivatingTwist

/-!
# Nelson Conuclei and the Variety $\mathcal{NCA}$

This module formalizes Section 3.1 of Manuela Busaniche, Nikolaos Galatos, and Miguel Andrés
Marcos, *Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`):

1. **Nelson conuclei (`IsNelsonConucleus`)**: conuclei satisfying `(T1)` join preservation,
   `(T2)` product preservation, and `(T3)` $x \cdot y \le \mathbf{n}(x) \cdot y \sqcup x \cdot
   \mathbf{n}(y)$; equivalence with `(T4)` $x \cdot y = \mathbf{n}(x) \cdot y \sqcup x \cdot
   \mathbf{n}(y)$; preservation of $1$; and the natural Nelson conucleus $\mathbf{n}_{\mathrm{Tw}}$
   on $\mathbf{Tw}(L, \imath)$ for cyclic $\imath$.
2. **Involutive division identities `(T5)` & cyclicity**: equivalence of `(T4)` with each of the
   four residual identities `(T5)`, cyclicity of $\mathbf{n}({\sim}1)$ in $\mathbf{A}_{\mathbf{n}}$,
   and the joint injectivity quasiequation $(\mathbf{n}(x), \mathbf{n}({\sim}x)) = (\mathbf{n}(y),
   \mathbf{n}({\sim}y)) \implies x = y$.
3. **Nelson conucleus algebras (`NelsonConucleusAlgebra`)**: the variety $\mathcal{NCA}$, the
   canonical twist model $(\mathbf{Tw}(L, \imath), \mathbf{n}_{\mathrm{Tw}})$, weak divisions
   $x \mathbin{\searrow} y = \mathbf{n}(x) \backslash y$ and
   $y \mathbin{\swarrow} x = y / \mathbf{n}(x)$ with `(T5')`, conucleus-image carrier
   `NelsonConucleusAlgebra.Image`, bundled morphisms `NCAHom` and `NCAEquiv`, and Figure 3
   conucleus-image cardinalities.

## Main declarations

- `Papers.arxiv_2107_14198.IsNelsonConucleus`,
  `Papers.arxiv_2107_14198.isNelsonConucleus_iff_mul_eq`,
  `Papers.arxiv_2107_14198.IsNelsonConucleus.map_one`,
  `Papers.arxiv_2107_14198.isNelsonConucleus_twistConucleus`.
- `Papers.arxiv_2107_14198.mul_eq_conucleus_sup_iff_ldiv`,
  `Papers.arxiv_2107_14198.mul_eq_conucleus_sup_iff_ldiv_inv`,
  `Papers.arxiv_2107_14198.mul_eq_conucleus_sup_iff_rdiv`,
  `Papers.arxiv_2107_14198.mul_eq_conucleus_sup_iff_rdiv_inv`,
  `Papers.arxiv_2107_14198.isCyclicElement_conucleus_inv_one`,
  `Papers.arxiv_2107_14198.IsNelsonConucleus.eq_of_map_eq_and_map_inv_eq`.
- `Papers.arxiv_2107_14198.NelsonConucleusAlgebra`,
  `Papers.arxiv_2107_14198.twistNelsonConucleusAlgebra`,
  `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.wldiv`,
  `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.wrdiv`,
  `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.Image`,
  `Papers.arxiv_2107_14198.NCAHom`, `Papers.arxiv_2107_14198.NCAEquiv`.

## Source correspondence

From `main.tex` (`arXiv:2107.14198v1`):

- Section 3.1, Lemma 11 (`main.tex:896-901`) and $\mathbf{n}(e) = e$ (`main.tex:902-903`):
  `IsNelsonConucleus`, `weakConucleus_mul_sup_le`, `isNelsonConucleus_iff_mul_eq`,
  `IsNelsonConucleus.map_one`.
- Section 3.1, Lemma 12 (`main.tex:907-910`) and Figure 3 (`main.tex:923-1443`):
  `isNelsonConucleus_twistConucleus`, `twistConucleusImageEquiv`, `card_twistConucleusImage`.
- Section 3.1, Lemma 13 (`main.tex:1450-1461`): `mul_eq_conucleus_sup_iff_ldiv`,
  `mul_eq_conucleus_sup_iff_ldiv_inv`, `mul_eq_conucleus_sup_iff_rdiv`,
  `mul_eq_conucleus_sup_iff_rdiv_inv`, `isCyclicElement_conucleus_inv_one`.
- Section 3.1, Lemma 14 (`main.tex:1488-1491`):
  `IsNelsonConucleus.le_iff_map_le_and_map_inv_le`,
  `IsNelsonConucleus.eq_of_map_eq_and_map_inv_eq`.
- Section 3.1, Theorem 15 (`main.tex:1505-1507`) and `(T5')` (`main.tex:1509-1517`):
  `NelsonConucleusAlgebra`, `twistNelsonConucleusAlgebra`,
  `NelsonConucleusAlgebra.wldiv`, `NelsonConucleusAlgebra.wrdiv`,
  `NelsonConucleusAlgebra.ldiv_eq_wldiv_inf_wrdiv`,
  `NelsonConucleusAlgebra.rdiv_eq_wrdiv_inf_wldiv`.
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice

/-! ### 1. Nelson Conuclei & Basic Calculus -/

/-- An operator $\mathbf{n} : A \to A$ on a residuated lattice $A$ is a Nelson conucleus if it is
a conucleus (`IsWeakUnitalConucleus`) satisfying `(T1)` $\mathbf{n}(x \sqcup y) = \mathbf{n}(x)
\sqcup \mathbf{n}(y)$, `(T2)` $\mathbf{n}(x \cdot y) = \mathbf{n}(x) \cdot \mathbf{n}(y)$, and
`(T3)` $x \cdot y \le \mathbf{n}(x) \cdot y \sqcup x \cdot \mathbf{n}(y)$. -/
def IsNelsonConucleus {A : Type*} [ResiduatedLattice A] (n : A → A) : Prop :=
  IsWeakUnitalConucleus n ∧
    (∀ x y : A, n (x ⊔ y) = n x ⊔ n y) ∧
    (∀ x y : A, n (x * y) = n x * n y) ∧
    (∀ x y : A, x * y ≤ n x * y ⊔ x * n y)

lemma isNelsonConucleus_def {A : Type*} [ResiduatedLattice A] (n : A → A) :
    IsNelsonConucleus n =
      (IsWeakUnitalConucleus n ∧
        (∀ x y : A, n (x ⊔ y) = n x ⊔ n y) ∧
        (∀ x y : A, n (x * y) = n x * n y) ∧
        (∀ x y : A, x * y ≤ n x * y ⊔ x * n y)) := by rfl

@[simp, grind =] lemma isNelsonConucleus_iff {A : Type*} [ResiduatedLattice A] {n : A → A} :
    IsNelsonConucleus n ↔
      IsWeakUnitalConucleus n ∧
        (∀ x y : A, n (x ⊔ y) = n x ⊔ n y) ∧
        (∀ x y : A, n (x * y) = n x * n y) ∧
        (∀ x y : A, x * y ≤ n x * y ⊔ x * n y) := Iff.rfl

/-- Every weak conucleus $\delta$ satisfies $\delta(x) \cdot y \sqcup x \cdot \delta(y) \le
x \cdot y$. -/
theorem weakConucleus_mul_sup_le {S : Type*} [ResiduatedLatticeSemigroup S] {δ : S → S}
    (hδ : ResiduatedLatticeSemigroup.IsWeakConucleus δ) (x y : S) :
    δ x * y ⊔ x * δ y ≤ x * y :=
  sup_le (ResiduatedSemigroup.mul_le_mul_right (hδ.isInteriorOperator.2.2 x) y)
    (ResiduatedSemigroup.mul_le_mul_left (hδ.isInteriorOperator.2.2 y) x)

/-- For a conucleus $\mathbf{n}$ satisfying `(T1)` and `(T2)`, $\mathbf{n}$ is a Nelson conucleus
iff `(T4)` $x \cdot y = \mathbf{n}(x) \cdot y \sqcup x \cdot \mathbf{n}(y)$ holds for all $x, y$. -/
theorem isNelsonConucleus_iff_mul_eq {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hc : IsWeakUnitalConucleus n)
    (hsup : ∀ x y : A, n (x ⊔ y) = n x ⊔ n y)
    (hmul : ∀ x y : A, n (x * y) = n x * n y) :
    IsNelsonConucleus n ↔ ∀ x y : A, x * y = n x * y ⊔ x * n y :=
  ⟨fun hn x y ↦ le_antisymm (hn.2.2.2 x y) (weakConucleus_mul_sup_le hc.isWeakConucleus x y),
   fun heq ↦ ⟨hc, hsup, hmul, fun x y ↦ (heq x y).le⟩⟩

namespace IsNelsonConucleus

section Residuated
variable {A : Type*} [ResiduatedLattice A] {n : A → A}

lemma isWeakUnitalConucleus (hn : IsNelsonConucleus n) : IsWeakUnitalConucleus n := hn.1
lemma isWeakConucleus (hn : IsNelsonConucleus n) : ResiduatedLatticeSemigroup.IsWeakConucleus n :=
  hn.1.isWeakConucleus
lemma isInteriorOperator (hn : IsNelsonConucleus n) : IsInteriorOperator n :=
  hn.1.isInteriorOperator
lemma monotone (hn : IsNelsonConucleus n) : Monotone n := hn.isInteriorOperator.1
lemma idempotent (hn : IsNelsonConucleus n) (x : A) : n (n x) = n x :=
  hn.isInteriorOperator.2.1 x
lemma apply_le (hn : IsNelsonConucleus n) (x : A) : n x ≤ x :=
  hn.isInteriorOperator.2.2 x
lemma map_sup (hn : IsNelsonConucleus n) (x y : A) : n (x ⊔ y) = n x ⊔ n y := hn.2.1 x y
lemma map_mul (hn : IsNelsonConucleus n) (x y : A) : n (x * y) = n x * n y := hn.2.2.1 x y
lemma mul_le_sup (hn : IsNelsonConucleus n) (x y : A) : x * y ≤ n x * y ⊔ x * n y :=
  hn.2.2.2 x y

/-- Equation `(T4)`: $x \cdot y = \mathbf{n}(x) \cdot y \sqcup x \cdot \mathbf{n}(y)$. -/
theorem mul_eq_sup (hn : IsNelsonConucleus n) (x y : A) : x * y = n x * y ⊔ x * n y :=
  le_antisymm (hn.mul_le_sup x y) (weakConucleus_mul_sup_le hn.isWeakConucleus x y)

/-- Every Nelson conucleus fixes the multiplicative identity: $\mathbf{n}(1) = 1$. -/
theorem map_one (hn : IsNelsonConucleus n) : n 1 = 1 := by
  calc n 1 = n 1 * 1 ⊔ 1 * n 1 := by rw [mul_one, one_mul, sup_idem]
    _ = 1 * 1 := (hn.mul_eq_sup 1 1).symm
    _ = 1 := mul_one 1

/-- Every Nelson conucleus is a unital `ResiduatedLattice.IsConucleus` with $\mathbf{n}(1) = 1$. -/
theorem isConucleus (hn : IsNelsonConucleus n) : IsConucleus n :=
  isConucleus_iff_isWeakUnitalConucleus_and_map_one.mpr ⟨hn.1, hn.map_one⟩

/-- Interior-operator order characterization: $\mathbf{n}(x) \le \mathbf{n}(y) \iff
\mathbf{n}(x) \le y$. -/
theorem apply_le_apply_iff (hn : IsNelsonConucleus n) {x y : A} : n x ≤ n y ↔ n x ≤ y :=
  ⟨fun h ↦ h.trans (hn.apply_le y), fun h ↦ by simpa only [hn.idempotent] using hn.monotone h⟩

end Residuated

end IsNelsonConucleus

/-- For any residuated lattice $L$ and cyclic element $\imath \in L$, $\mathbf{n}_{\mathrm{Tw}}$
is a Nelson conucleus on $\mathbf{Tw}(L, \imath)$. -/
theorem isNelsonConucleus_twistConucleus {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) :
    IsNelsonConucleus (twistConucleus i) :=
  (isNelsonConucleus_iff_mul_eq (isWeakUnitalConucleus_twistConucleus hi)
    (twistConucleus_sup hi) (twistConucleus_mul hi)).mpr
    fun x y ↦ (twistConucleus_mul_sup_mul hi x y).symm

/-! ### 2. Division Identities `(T5)`, Cyclicity, and Quasiequation -/

/-- Equivalence of `(T4)` with the first left-division identity of `(T5)`:
$x \backslash y = (\mathbf{n}(x) \backslash y) \sqcap ({\sim}x / \mathbf{n}({\sim}y))$. -/
theorem mul_eq_conucleus_sup_iff_ldiv {A : Type*} [InvolutiveResiduatedLattice A] {n : A → A} :
    (∀ x y : A, x * y = n x * y ⊔ x * n y) ↔
      (∀ x y : A, ldiv x y =
        ldiv (n x) y ⊓ rdiv (InvolutiveResiduatedLattice.inv x)
          (n (InvolutiveResiduatedLattice.inv y))) := by
  constructor
  · intro h x y
    rw [InvolutiveResiduatedLattice.ldiv_eq_inv_mul x y, h (InvolutiveResiduatedLattice.inv y) x,
      InvolutiveResiduatedLattice.inv_sup]
    have h1 : InvolutiveResiduatedLattice.inv (n (InvolutiveResiduatedLattice.inv y) * x) =
        rdiv (InvolutiveResiduatedLattice.inv x) (n (InvolutiveResiduatedLattice.inv y)) := by
      rw [InvolutiveResiduatedLattice.rdiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv]
    have h2 : InvolutiveResiduatedLattice.inv (InvolutiveResiduatedLattice.inv y * n x) =
        ldiv (n x) y := (InvolutiveResiduatedLattice.ldiv_eq_inv_mul (n x) y).symm
    rw [h1, h2, inf_comm]
  · intro h x y
    rw [InvolutiveResiduatedLattice.mul_eq_inv_ldiv x y,
      h y (InvolutiveResiduatedLattice.inv x), InvolutiveResiduatedLattice.inv_inf,
      ← InvolutiveResiduatedLattice.mul_eq_inv_ldiv x (n y),
      InvolutiveResiduatedLattice.inv_inv,
      ← InvolutiveResiduatedLattice.mul_eq_inv_rdiv (n x) y, sup_comm]

/-- Equivalence of `(T4)` with the second left-division identity of `(T5)`:
$x \backslash y = (\mathbf{n}(x) \backslash y) \sqcap (x \backslash {\sim}\mathbf{n}({\sim}y))$. -/
theorem mul_eq_conucleus_sup_iff_ldiv_inv {A : Type*} [InvolutiveResiduatedLattice A]
    {n : A → A} :
    (∀ x y : A, x * y = n x * y ⊔ x * n y) ↔
      (∀ x y : A, ldiv x y =
        ldiv (n x) y ⊓ ldiv x
          (InvolutiveResiduatedLattice.inv (n (InvolutiveResiduatedLattice.inv y)))) := by
  rw [mul_eq_conucleus_sup_iff_ldiv]
  refine forall₂_congr fun x y ↦ ?_
  rw [InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv x
    (n (InvolutiveResiduatedLattice.inv y))]

/-- Equivalence of `(T4)` with the first right-division identity of `(T5)`:
$y / x = (y / \mathbf{n}(x)) \sqcap (\mathbf{n}({\sim}y) \backslash {\sim}x)$. -/
theorem mul_eq_conucleus_sup_iff_rdiv {A : Type*} [InvolutiveResiduatedLattice A] {n : A → A} :
    (∀ x y : A, x * y = n x * y ⊔ x * n y) ↔
      (∀ x y : A, rdiv y x =
        rdiv y (n x) ⊓ ldiv (n (InvolutiveResiduatedLattice.inv y))
          (InvolutiveResiduatedLattice.inv x)) := by
  constructor
  · intro h x y
    rw [InvolutiveResiduatedLattice.rdiv_eq_inv_mul x y, h x (InvolutiveResiduatedLattice.inv y),
      InvolutiveResiduatedLattice.inv_sup]
    have h1 : InvolutiveResiduatedLattice.inv (n x * InvolutiveResiduatedLattice.inv y) =
        rdiv y (n x) := (InvolutiveResiduatedLattice.rdiv_eq_inv_mul (n x) y).symm
    have h2 : InvolutiveResiduatedLattice.inv (x * n (InvolutiveResiduatedLattice.inv y)) =
        ldiv (n (InvolutiveResiduatedLattice.inv y)) (InvolutiveResiduatedLattice.inv x) := by
      rw [InvolutiveResiduatedLattice.ldiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv]
    rw [h1, h2]
  · intro h x y
    rw [InvolutiveResiduatedLattice.mul_eq_inv_rdiv x y,
      h x (InvolutiveResiduatedLattice.inv y), InvolutiveResiduatedLattice.inv_inf,
      ← InvolutiveResiduatedLattice.mul_eq_inv_rdiv (n x) y,
      InvolutiveResiduatedLattice.inv_inv,
      ← InvolutiveResiduatedLattice.mul_eq_inv_ldiv x (n y)]

/-- Equivalence of `(T4)` with the second right-division identity of `(T5)`:
$y / x = (y / \mathbf{n}(x)) \sqcap ({\sim}\mathbf{n}({\sim}y) / x)$. -/
theorem mul_eq_conucleus_sup_iff_rdiv_inv {A : Type*} [InvolutiveResiduatedLattice A]
    {n : A → A} :
    (∀ x y : A, x * y = n x * y ⊔ x * n y) ↔
      (∀ x y : A, rdiv y x =
        rdiv y (n x) ⊓ rdiv
          (InvolutiveResiduatedLattice.inv (n (InvolutiveResiduatedLattice.inv y))) x) := by
  rw [mul_eq_conucleus_sup_iff_rdiv]
  refine forall₂_congr fun x y ↦ ?_
  rw [InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv
    (n (InvolutiveResiduatedLattice.inv y)) x]

/-- For any conucleus $\mathbf{n}$ on an involutive residuated lattice $A$, the element
$\mathbf{n}({\sim}1)$ is cyclic in the conucleus image $A_{\mathbf{n}}$. -/
theorem isCyclicElement_conucleus_inv_one {A : Type*} [InvolutiveResiduatedLattice A] {n : A → A}
    (hc : IsWeakUnitalConucleus n) :
    @IsCyclicElement (ConucleusImage n)
      (ConucleusImage.instResiduatedLatticeOfWeakUnital hc).toResiduatedLatticeOps
      ⟨n (InvolutiveResiduatedLattice.inv 1), hc.idempotent _⟩ := by
  let instImg : ResiduatedLattice (ConucleusImage n) :=
    ConucleusImage.instResiduatedLatticeOfWeakUnital hc
  intro x
  ext
  change n (ldiv x.1 (n (InvolutiveResiduatedLattice.inv 1))) =
    n (rdiv (n (InvolutiveResiduatedLattice.inv 1)) x.1)
  have hx : n x.1 = x.1 := x.2
  have hL := hc.isWeakConucleus.map_ldiv_apply_left x.1 (InvolutiveResiduatedLattice.inv 1)
  rw [ResiduatedSemigroup.ldiv_of_residuatedLattice,
    ResiduatedSemigroup.ldiv_of_residuatedLattice] at hL
  have hR := hc.isWeakConucleus.map_rdiv_apply_right (InvolutiveResiduatedLattice.inv 1) x.1
  rw [ResiduatedSemigroup.rdiv_of_residuatedLattice,
    ResiduatedSemigroup.rdiv_of_residuatedLattice] at hR
  calc n (ldiv x.1 (n (InvolutiveResiduatedLattice.inv 1)))
      = n (ldiv (n x.1) (n (InvolutiveResiduatedLattice.inv 1))) := by rw [hx]
    _ = n (ldiv (n x.1) (InvolutiveResiduatedLattice.inv 1)) := hL.symm
    _ = n (InvolutiveResiduatedLattice.inv (n x.1)) := by
        rw [← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one]
    _ = n (rdiv (InvolutiveResiduatedLattice.inv 1) (n x.1)) := by
        rw [InvolutiveResiduatedLattice.inv_eq_rdiv_inv_one]
    _ = n (rdiv (n (InvolutiveResiduatedLattice.inv 1)) (n x.1)) := hR
    _ = n (rdiv (n (InvolutiveResiduatedLattice.inv 1)) x.1) := by rw [hx]

namespace IsNelsonConucleus

section Involutive
variable {A : Type*} [InvolutiveResiduatedLattice A] {n : A → A}

/-- First left-division equation of `(T5)` for a Nelson conucleus on an involutive residuated
lattice. -/
theorem ldiv_eq_inf_rdiv (hn : IsNelsonConucleus n) (x y : A) :
    ldiv x y = ldiv (n x) y ⊓
      rdiv (InvolutiveResiduatedLattice.inv x) (n (InvolutiveResiduatedLattice.inv y)) :=
  mul_eq_conucleus_sup_iff_ldiv.mp hn.mul_eq_sup x y

/-- Second left-division equation of `(T5)`. -/
theorem ldiv_eq_inf_ldiv_inv (hn : IsNelsonConucleus n) (x y : A) :
    ldiv x y = ldiv (n x) y ⊓
      ldiv x (InvolutiveResiduatedLattice.inv (n (InvolutiveResiduatedLattice.inv y))) :=
  mul_eq_conucleus_sup_iff_ldiv_inv.mp hn.mul_eq_sup x y

/-- First right-division equation of `(T5)`. -/
theorem rdiv_eq_inf_ldiv (hn : IsNelsonConucleus n) (x y : A) :
    rdiv y x = rdiv y (n x) ⊓
      ldiv (n (InvolutiveResiduatedLattice.inv y)) (InvolutiveResiduatedLattice.inv x) :=
  mul_eq_conucleus_sup_iff_rdiv.mp hn.mul_eq_sup x y

/-- Second right-division equation of `(T5)`. -/
theorem rdiv_eq_inf_rdiv_inv (hn : IsNelsonConucleus n) (x y : A) :
    rdiv y x = rdiv y (n x) ⊓
      rdiv (InvolutiveResiduatedLattice.inv (n (InvolutiveResiduatedLattice.inv y))) x :=
  mul_eq_conucleus_sup_iff_rdiv_inv.mp hn.mul_eq_sup x y

/-- Order recovery: $x \le y \iff \mathbf{n}(x) \le \mathbf{n}(y) \wedge \mathbf{n}({\sim}y) \le
\mathbf{n}({\sim}x)$. -/
theorem le_iff_map_le_and_map_inv_le (hn : IsNelsonConucleus n) {x y : A} :
    x ≤ y ↔ n x ≤ n y ∧ n (InvolutiveResiduatedLattice.inv y) ≤
      n (InvolutiveResiduatedLattice.inv x) := by
  rw [hn.apply_le_apply_iff, hn.apply_le_apply_iff, ← one_le_ldiv_iff, hn.ldiv_eq_inf_rdiv,
    le_inf_iff, one_le_ldiv_iff, one_le_rdiv_iff]

/-- Quasiequation (`\label{quasiequation}`): if $\mathbf{n}(x) = \mathbf{n}(y)$ and
$\mathbf{n}({\sim}x) = \mathbf{n}({\sim}y)$, then $x = y$. -/
theorem eq_of_map_eq_and_map_inv_eq (hn : IsNelsonConucleus n) {x y : A}
    (h1 : n x = n y) (h2 : n (InvolutiveResiduatedLattice.inv x) =
      n (InvolutiveResiduatedLattice.inv y)) : x = y :=
  le_antisymm
    (hn.le_iff_map_le_and_map_inv_le.mpr ⟨h1.le, h2.symm.le⟩)
    (hn.le_iff_map_le_and_map_inv_le.mpr ⟨h1.symm.le, h2.le⟩)

end Involutive

end IsNelsonConucleus

/-! ### 3. Nelson Conucleus Algebras ($\mathcal{NCA}$) & Weak Divisions -/

/-- A Nelson conucleus algebra (`NelsonConucleusAlgebra`, member of the variety $\mathcal{NCA}$)
is an involutive residuated lattice $A$ equipped with a Nelson conucleus `conucleus : A → A`. -/
@[ext]
class NelsonConucleusAlgebra (A : Type*) extends InvolutiveResiduatedLattice A where
  /-- The Nelson conucleus $\mathbf{n} : A \to A$. -/
  conucleus : A → A
  /-- Proof that `conucleus` satisfies `(C1)`–`(C5)` and `(T1)`–`(T3)`. -/
  isNelsonConucleus : IsNelsonConucleus conucleus

namespace NelsonConucleusAlgebra

section API
variable {A : Type*} [NelsonConucleusAlgebra A]

@[simp, grind =] theorem conucleus_idem (x : A) : conucleus (conucleus x) = conucleus x :=
  isNelsonConucleus.idempotent x

theorem conucleus_le (x : A) : conucleus x ≤ x := isNelsonConucleus.apply_le x

theorem conucleus_mono : Monotone (conucleus : A → A) := isNelsonConucleus.monotone

@[simp, grind =] theorem conucleus_one : conucleus (1 : A) = 1 := isNelsonConucleus.map_one

@[simp, grind =] theorem conucleus_sup (x y : A) :
    conucleus (x ⊔ y) = conucleus x ⊔ conucleus y := isNelsonConucleus.map_sup x y

@[simp, grind =] theorem conucleus_mul (x y : A) :
    conucleus (x * y) = conucleus x * conucleus y := isNelsonConucleus.map_mul x y

theorem mul_eq_conucleus_sup (x y : A) :
    x * y = conucleus x * y ⊔ x * conucleus y := isNelsonConucleus.mul_eq_sup x y

theorem conucleus_inf (x y : A) :
    conucleus (x ⊓ y) = conucleus (conucleus x ⊓ conucleus y) :=
  isNelsonConucleus.isWeakConucleus.map_inf_apply x y

theorem conucleus_ldiv_left (x y : A) :
    conucleus (ldiv (conucleus x) y) = conucleus (ldiv (conucleus x) (conucleus y)) := by
  have h := isNelsonConucleus.isWeakConucleus.map_ldiv_apply_left x y
  rwa [ResiduatedSemigroup.ldiv_of_residuatedLattice,
    ResiduatedSemigroup.ldiv_of_residuatedLattice] at h

theorem conucleus_rdiv_right (y x : A) :
    conucleus (rdiv y (conucleus x)) = conucleus (rdiv (conucleus y) (conucleus x)) := by
  have h := isNelsonConucleus.isWeakConucleus.map_rdiv_apply_right y x
  rwa [ResiduatedSemigroup.rdiv_of_residuatedLattice,
    ResiduatedSemigroup.rdiv_of_residuatedLattice] at h

/-- Weak left division $x \dld y := \mathbf{n}(x) \backslash y$ on a Nelson conucleus algebra. -/
def wldiv (x y : A) : A := ldiv (conucleus x) y

lemma wldiv_def (x y : A) : wldiv x y = ldiv (conucleus x) y := by rfl

/-- Weak right division $y \drd x := y / \mathbf{n}(x)$ on a Nelson conucleus algebra. -/
def wrdiv (y x : A) : A := rdiv y (conucleus x)

lemma wrdiv_def (y x : A) : wrdiv y x = rdiv y (conucleus x) := by rfl

@[simp, grind =] theorem conucleus_wldiv (x y : A) :
    conucleus (wldiv x y) = conucleus (ldiv (conucleus x) (conucleus y)) := by
  rw [wldiv_def, conucleus_ldiv_left]

@[simp, grind =] theorem conucleus_wrdiv (y x : A) :
    conucleus (wrdiv y x) = conucleus (rdiv (conucleus y) (conucleus x)) := by
  rw [wrdiv_def, conucleus_rdiv_right]

/-- Left-division equation `(T5')`: $x \backslash y = (x \dld y) \sqcap ({\sim}x \drd {\sim}y)$. -/
theorem ldiv_eq_wldiv_inf_wrdiv (x y : A) :
    ldiv x y = wldiv x y ⊓
      wrdiv (InvolutiveResiduatedLattice.inv x) (InvolutiveResiduatedLattice.inv y) := by
  rw [wldiv_def, wrdiv_def]
  exact isNelsonConucleus.ldiv_eq_inf_rdiv x y

/-- Right-division equation `(T5')`: $y / x = (y \drd x) \sqcap ({\sim}y \dld {\sim}x)$. -/
theorem rdiv_eq_wrdiv_inf_wldiv (x y : A) :
    rdiv y x = wrdiv y x ⊓
      wldiv (InvolutiveResiduatedLattice.inv y) (InvolutiveResiduatedLattice.inv x) := by
  rw [wldiv_def, wrdiv_def]
  exact isNelsonConucleus.rdiv_eq_inf_ldiv x y

variable (A) in
/-- Conucleus-image carrier $A_{\mathbf{n}} = \mathbf{n}[A]$ of a `NelsonConucleusAlgebra`. -/
abbrev Image : Type _ :=
  ConucleusImage (conucleus (A := A))

/-- Canonical residuated lattice instance on $A_{\mathbf{n}}$. -/
instance instResiduatedLatticeImage : ResiduatedLattice (Image A) :=
  ConucleusImage.instResiduatedLattice isNelsonConucleus.isConucleus

/-- Distinguished cyclic element $\imath = \mathbf{n}({\sim}1)$ in $A_{\mathbf{n}}$. -/
def invOneImage : Image A :=
  ⟨conucleus (InvolutiveResiduatedLattice.inv 1), conucleus_idem _⟩

@[simp, grind =] lemma val_invOneImage :
    (invOneImage (A := A)).1 = conucleus (InvolutiveResiduatedLattice.inv 1) := by rfl

/-- Cyclicity of $\mathbf{n}({\sim}1)$ in $A_{\mathbf{n}}$. -/
theorem isCyclicElement_invOneImage : IsCyclicElement (invOneImage (A := A)) := by
  intro x
  ext
  exact congrArg Subtype.val
    (isCyclicElement_conucleus_inv_one (isNelsonConucleus (A := A)).1 x)

end API

end NelsonConucleusAlgebra

/-- Given any residuated lattice $L$ and cyclic element $\imath \in L$, the pair
$(\mathbf{Tw}(L, \imath), \mathbf{n}_{\mathrm{Tw}})$ is a Nelson conucleus algebra. -/
@[instance_reducible]
def twistNelsonConucleusAlgebra {L : Type*} [ResiduatedLattice L] {i : L}
    (hi : IsCyclicElement i) : NelsonConucleusAlgebra (Twist L i) where
  conucleus := twistConucleus i
  isNelsonConucleus := isNelsonConucleus_twistConucleus hi

@[simp, grind =] lemma twistNelsonConucleusAlgebra_conucleus {L : Type*} [ResiduatedLattice L]
    {i : L} (hi : IsCyclicElement i) (x : Twist L i) :
    @NelsonConucleusAlgebra.conucleus (Twist L i) (twistNelsonConucleusAlgebra hi) x =
      twistConucleus i x := by rfl

/-! ### 4. Bundled Morphisms of Nelson Conucleus Algebras -/

/-- Bundled homomorphism in the variety $\mathcal{NCA}$, preserving involutive residuated lattice
operations and the Nelson conucleus $\mathbf{n}$. -/
structure NCAHom (A B : Type*) [NelsonConucleusAlgebra A] [NelsonConucleusAlgebra B]
    extends InvolutiveResiduatedLatticeHom A B where
  /-- Preservation of the Nelson conucleus: $f(\mathbf{n}(x)) = \mathbf{n}(f(x))$. -/
  map_conucleus' : ∀ x : A,
    toFun (NelsonConucleusAlgebra.conucleus x) = NelsonConucleusAlgebra.conucleus (toFun x)

namespace NCAHom
variable {A B C : Type*} [NelsonConucleusAlgebra A] [NelsonConucleusAlgebra B]
  [NelsonConucleusAlgebra C]

/-- `FunLike` instance on `NCAHom A B`. -/
instance instFunLike : FunLike (NCAHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact InvolutiveResiduatedLatticeHom.ext (congrFun h)

@[ext] theorem ext {f g : NCAHom A B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma toInvolutiveResiduatedLatticeHom_apply (f : NCAHom A B) (x : A) :
    f.toInvolutiveResiduatedLatticeHom x = f x := by rfl
@[simp, grind =] theorem map_sup (f : NCAHom A B) (x y : A) : f (x ⊔ y) = f x ⊔ f y :=
  f.map_sup' x y
@[simp, grind =] theorem map_inf (f : NCAHom A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y :=
  f.map_inf' x y
@[simp, grind =] theorem map_mul (f : NCAHom A B) (x y : A) : f (x * y) = f x * f y :=
  f.map_mul' x y
@[simp, grind =] theorem map_one (f : NCAHom A B) : f 1 = 1 := f.map_one'
@[simp, grind =] theorem map_ldiv (f : NCAHom A B) (x y : A) :
    f (ldiv x y) = ldiv (f x) (f y) := f.map_ldiv' x y
@[simp, grind =] theorem map_rdiv (f : NCAHom A B) (x y : A) :
    f (rdiv x y) = rdiv (f x) (f y) := f.map_rdiv' x y
@[simp, grind =] theorem map_inv (f : NCAHom A B) (x : A) :
    f (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (f x) := f.map_inv' x
@[simp, grind =] theorem map_conucleus (f : NCAHom A B) (x : A) :
    f (NelsonConucleusAlgebra.conucleus x) = NelsonConucleusAlgebra.conucleus (f x) :=
  f.map_conucleus' x

variable (A) in
/-- Identity $\mathcal{NCA}$-homomorphism. -/
protected def id : NCAHom A A :=
  { InvolutiveResiduatedLatticeHom.id A with map_conucleus' _ := rfl }

@[simp, grind =] theorem id_apply (x : A) : NCAHom.id A x = x := by rfl

/-- Composition of $\mathcal{NCA}$-homomorphisms. -/
def comp (g : NCAHom B C) (f : NCAHom A B) : NCAHom A C :=
  { g.toInvolutiveResiduatedLatticeHom.comp f.toInvolutiveResiduatedLatticeHom with
    map_conucleus' x := by
      change g (f (NelsonConucleusAlgebra.conucleus x)) =
        NelsonConucleusAlgebra.conucleus (g (f x))
      rw [f.map_conucleus, g.map_conucleus] }

@[simp, grind =] theorem comp_apply (g : NCAHom B C) (f : NCAHom A B) (x : A) :
    g.comp f x = g (f x) := by rfl
@[simp] theorem comp_id (f : NCAHom A B) : f.comp (NCAHom.id A) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : NCAHom A B) : (NCAHom.id B).comp f = f := ext fun _ ↦ rfl

end NCAHom

/-- Bundled isomorphism in the variety $\mathcal{NCA}$. -/
structure NCAEquiv (A B : Type*) [NelsonConucleusAlgebra A] [NelsonConucleusAlgebra B]
    extends InvolutiveResiduatedLatticeEquiv A B where
  /-- Preservation of the Nelson conucleus: $e(\mathbf{n}(x)) = \mathbf{n}(e(x))$. -/
  map_conucleus' : ∀ x : A,
    toFun (NelsonConucleusAlgebra.conucleus x) = NelsonConucleusAlgebra.conucleus (toFun x)

namespace NCAEquiv
variable {A B C : Type*} [NelsonConucleusAlgebra A] [NelsonConucleusAlgebra B]
  [NelsonConucleusAlgebra C]

/-- `EquivLike` instance on `NCAEquiv A B`. -/
instance instEquivLike : EquivLike (NCAEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact InvolutiveResiduatedLatticeEquiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : NCAEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `NCAHom` of an `NCAEquiv`. -/
def toNCAHom (e : NCAEquiv A B) : NCAHom A B :=
  { e.toInvolutiveResiduatedLatticeEquiv.toInvolutiveResiduatedLatticeHom with
    map_conucleus' := e.map_conucleus' }

@[simp, grind =] lemma toNCAHom_apply (e : NCAEquiv A B) (x : A) : e.toNCAHom x = e x := by rfl
@[simp, grind =] theorem map_sup (e : NCAEquiv A B) (x y : A) : e (x ⊔ y) = e x ⊔ e y :=
  e.map_sup' x y
@[simp, grind =] theorem map_inf (e : NCAEquiv A B) (x y : A) : e (x ⊓ y) = e x ⊓ e y :=
  e.map_inf' x y
@[simp, grind =] theorem map_mul (e : NCAEquiv A B) (x y : A) : e (x * y) = e x * e y :=
  e.map_mul' x y
@[simp, grind =] theorem map_one (e : NCAEquiv A B) : e 1 = 1 := e.map_one'
@[simp, grind =] theorem map_ldiv (e : NCAEquiv A B) (x y : A) :
    e (ldiv x y) = ldiv (e x) (e y) := e.map_ldiv' x y
@[simp, grind =] theorem map_rdiv (e : NCAEquiv A B) (x y : A) :
    e (rdiv x y) = rdiv (e x) (e y) := e.map_rdiv' x y
@[simp, grind =] theorem map_inv (e : NCAEquiv A B) (x : A) :
    e (InvolutiveResiduatedLattice.inv x) = InvolutiveResiduatedLattice.inv (e x) := e.map_inv' x
@[simp, grind =] theorem map_conucleus (e : NCAEquiv A B) (x : A) :
    e (NelsonConucleusAlgebra.conucleus x) = NelsonConucleusAlgebra.conucleus (e x) :=
  e.map_conucleus' x

variable (A) in
/-- Identity $\mathcal{NCA}$-isomorphism. -/
def refl : NCAEquiv A A :=
  { InvolutiveResiduatedLatticeEquiv.refl A with map_conucleus' _ := rfl }

/-- Inverse $\mathcal{NCA}$-isomorphism. -/
def symm (e : NCAEquiv A B) : NCAEquiv B A :=
  have hr : ∀ z : B, e (e.toInvolutiveResiduatedLatticeEquiv.symm z) = z := e.right_inv
  { e.toInvolutiveResiduatedLatticeEquiv.symm with
    map_conucleus' y := EquivLike.injective e <| by
      change e (e.toInvolutiveResiduatedLatticeEquiv.symm
        (NelsonConucleusAlgebra.conucleus y)) =
        e (NelsonConucleusAlgebra.conucleus
          (e.toInvolutiveResiduatedLatticeEquiv.symm y))
      rw [e.map_conucleus, hr, hr] }

@[simp, grind =] theorem symm_apply_apply (e : NCAEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : NCAEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- Transitive composition of $\mathcal{NCA}$-isomorphisms. -/
def trans (e₁ : NCAEquiv A B) (e₂ : NCAEquiv B C) : NCAEquiv A C :=
  { e₁.toInvolutiveResiduatedLatticeEquiv.trans e₂.toInvolutiveResiduatedLatticeEquiv with
    map_conucleus' x := by
      change e₂ (e₁ (NelsonConucleusAlgebra.conucleus x)) =
        NelsonConucleusAlgebra.conucleus (e₂ (e₁ x))
      rw [e₁.map_conucleus, e₂.map_conucleus] }

/-- Construct an `NCAEquiv` from a bijective `NCAHom`. -/
noncomputable def ofBijective (f : NCAHom A B) (hf : Function.Bijective f) : NCAEquiv A B :=
  { InvolutiveResiduatedLatticeEquiv.ofBijective f.toInvolutiveResiduatedLatticeHom hf with
    map_conucleus' := f.map_conucleus }

end NCAEquiv

/-- Canonical bijection between the image of $\mathbf{n}_{\mathrm{Tw}}$ on $\mathbf{Tw}(L, \imath)$
and the base residuated lattice $L$, sending $(a, (\imath / a) \sqcap (a \backslash \imath))$ to
$a$. -/
def twistConucleusImageEquiv {L : Type*} [ResiduatedLattice L] (i : L) :
    ConucleusImage (twistConucleus i) ≃ L where
  toFun x := x.1.fst
  invFun a :=
    ⟨⟨a, twistPolar i a, by rw [sup_comm, ← le_twistPolar_iff_mul_sup_mul_le]⟩,
      by apply Twist.ext <;> simp [twistPolar_def]⟩
  left_inv x := Subtype.ext <| by
    rw [← x.2]
    apply Twist.ext <;> simp [twistPolar_def]
  right_inv _ := rfl

/-- In Figure 3 (`\label{23_element_twists}`), for any finite residuated lattice $L$ and
$\imath \in L$, the image of $\mathbf{n}_{\mathrm{Tw}}$ on $\mathbf{Tw}(L, \imath)$ has cardinality
$|L|$. -/
theorem card_twistConucleusImage {L : Type*} [ResiduatedLattice L] [Fintype L] (i : L)
    [Fintype (ConucleusImage (twistConucleus i))] :
    Fintype.card (ConucleusImage (twistConucleus i)) = Fintype.card L :=
  Fintype.card_congr (twistConucleusImageEquiv i)

end Papers.arxiv_2107_14198
