module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2107_14198.Defs

/-!
# Rasiowa-Style Presentation of Nelson Conucleus Algebras

Section 3.3 of Busaniche, Galatos, and Marcos, *Twist structures and Nelson conuclei*
(`arXiv:2107.14198v1`, lines 1652–1800):
1. **Weak-division homomorphism** (Lemma 20): `nelsonConucleusProj`, `imp_respects_congruence`,
   `NelsonConucleusAlgebra.toImage`, `toImage_wldiv`, `toImage_wrdiv`.
2. **Preorder $\preceq$, congruence $\theta$, and quotient isomorphism** (Lemma 21):
   `nelsonPreorder`, `nelsonPreorder_compat`, `nelsonThetaSetoid`, `nelsonThetaSetoid_eq_ker`,
   `instResiduatedLatticeQuotientTheta`, `quotientThetaEquivImage`.
3. **Implicational characterization of $\preceq$** (Lemma 22): `nelsonPreorder_iff_ldiv`,
   `nelsonPreorder_iff_rdiv`, `nelsonPreorder_iff_imp`, and `NelsonConucleusAlgebra` forms.
4. **Rasiowa-type algebras, unitality counterexample, and mutual term equivalence** (Theorems 23
   and 24): literal `(R1)`–`(R6)` (`RawRasiowaAlgebra`), `RawRasiowaQuot`, unitality
   counterexample on `FullTwist TwoRL` (`fullTwistTwoRawRasiowa`,
   `not_monoid_of_rawRasiowaAlgebra`; see `README.md#formalization-notes`), unital
   `RasiowaAlgebra`, `NelsonConucleusAlgebra.toRasiowaAlgebra`,
   `RasiowaAlgebra.toNelsonConucleusAlgebra`, `rasiowaEmbed`, and mutual term equivalence.
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice

/-! ### 1. Weak-Division Homomorphism Onto the Conucleus Image -/

/-- Canonical projection $x \mapsto \mathbf{n}(x)$ onto `ConucleusImage n`. -/
@[expose] def nelsonConucleusProj {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) (x : A) : ConucleusImage n := ⟨n x, hn.idempotent x⟩

/-- Homomorphism property of $x \mapsto \mathbf{n}(x)$ onto $A_{\mathbf{n}}$. -/
theorem imp_respects_congruence {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) :
    let _ := ConucleusImage.instResiduatedLattice hn.isConucleus
    (∀ x y, nelsonConucleusProj hn (x ⊓ y) = nelsonConucleusProj hn x ⊓ nelsonConucleusProj hn y) ∧
      (∀ x y, nelsonConucleusProj hn (x ⊔ y) =
        nelsonConucleusProj hn x ⊔ nelsonConucleusProj hn y) ∧
      (∀ x y, nelsonConucleusProj hn (x * y) =
        nelsonConucleusProj hn x * nelsonConucleusProj hn y) ∧
      nelsonConucleusProj hn 1 = 1 ∧
      (∀ x y, nelsonConucleusProj hn (ldiv (n x) y) =
        ldiv (nelsonConucleusProj hn x) (nelsonConucleusProj hn y)) ∧
      (∀ x y, nelsonConucleusProj hn (rdiv y (n x)) =
        rdiv (nelsonConucleusProj hn y) (nelsonConucleusProj hn x)) :=
  ⟨fun x y ↦ Subtype.ext (hn.isWeakConucleus.map_inf_apply x y),
   fun x y ↦ Subtype.ext (hn.map_sup x y), fun x y ↦ Subtype.ext (hn.map_mul x y),
   Subtype.ext hn.map_one, fun x y ↦ Subtype.ext (hn.isWeakConucleus.map_ldiv_left x y),
   fun x y ↦ Subtype.ext (hn.isWeakConucleus.map_rdiv_right y x)⟩

namespace NelsonConucleusAlgebra
variable {A : Type*} [NelsonConucleusAlgebra A]
/-- Canonical projection $x \mapsto \mathbf{n}(x)$ onto `NelsonConucleusAlgebra.Image A`. -/
@[expose] def toImage (x : A) : Image A := nelsonConucleusProj isNelsonConucleus x
@[simp, grind =] theorem toImage_inf (x y : A) : toImage (x ⊓ y) = toImage x ⊓ toImage y :=
  (imp_respects_congruence (isNelsonConucleus (A := A))).1 x y
@[simp, grind =] theorem toImage_sup (x y : A) : toImage (x ⊔ y) = toImage x ⊔ toImage y :=
  (imp_respects_congruence (isNelsonConucleus (A := A))).2.1 x y
@[simp, grind =] theorem toImage_mul (x y : A) : toImage (x * y) = toImage x * toImage y :=
  (imp_respects_congruence (isNelsonConucleus (A := A))).2.2.1 x y
@[simp, grind =] theorem toImage_one : toImage (1 : A) = 1 :=
  (imp_respects_congruence (isNelsonConucleus (A := A))).2.2.2.1
@[simp, grind =] theorem toImage_wldiv (x y : A) :
    toImage (wldiv x y) = ldiv (toImage x) (toImage y) := by
  rw [wldiv_def]; exact (imp_respects_congruence (isNelsonConucleus (A := A))).2.2.2.2.1 x y
@[simp, grind =] theorem toImage_wrdiv (y x : A) :
    toImage (wrdiv y x) = rdiv (toImage y) (toImage x) := by
  rw [wrdiv_def]; exact (imp_respects_congruence (isNelsonConucleus (A := A))).2.2.2.2.2 x y
end NelsonConucleusAlgebra

/-! ### 2. Preorder $\preceq$, Congruence $\theta$, and Quotient Isomorphism -/

/-- The preorder $x \preceq y :\Longleftrightarrow \mathbf{n}(x) \le \mathbf{n}(y)$. -/
@[expose] def nelsonPreorder {A : Type*} [LE A] (n : A → A) (x y : A) : Prop := n x ≤ n y
@[simp, grind =] lemma nelsonPreorder_iff {A : Type*} [LE A] {n : A → A} {x y : A} :
    nelsonPreorder n x y ↔ n x ≤ n y := Iff.rfl
theorem nelsonPreorder_iff_le {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) {x y : A} : nelsonPreorder n x y ↔ n x ≤ y := hn.apply_le_apply_iff
theorem nelsonPreorder_refl {A : Type*} [Preorder A] (n : A → A) (x : A) :
    nelsonPreorder n x x := le_rfl
theorem nelsonPreorder_trans {A : Type*} [Preorder A] {n : A → A} {x y z : A}
    (hxy : nelsonPreorder n x y) (hyz : nelsonPreorder n y z) : nelsonPreorder n x z :=
  hxy.trans hyz

section PreorderCompatibility
variable {A : Type*} [ResiduatedLattice A] {n : A → A}

theorem nelsonPreorder_wldiv (hn : IsNelsonConucleus n) {x x' y y' : A}
    (hx : nelsonPreorder n x x') (hy : nelsonPreorder n y y') :
    nelsonPreorder n (ldiv (n x') y) (ldiv (n x) y') := by
  rw [nelsonPreorder_iff, hn.isWeakConucleus.map_ldiv_left x' y,
    hn.isWeakConucleus.map_ldiv_left x y']
  exact hn.monotone ((ldiv_anti_left hx (n y)).trans (ldiv_mono_right (n x) hy))

theorem nelsonPreorder_wrdiv (hn : IsNelsonConucleus n) {x x' y y' : A}
    (hx : nelsonPreorder n x x') (hy : nelsonPreorder n y y') :
    nelsonPreorder n (rdiv y (n x')) (rdiv y' (n x)) := by
  rw [nelsonPreorder_iff, hn.isWeakConucleus.map_rdiv_right y x',
    hn.isWeakConucleus.map_rdiv_right y' x]
  exact hn.monotone ((rdiv_anti_right (n y) hx).trans (rdiv_mono_left hy (n x)))

/-- Preorder and operation compatibility of $\preceq$ on $\overline{\mathbf{A}}$. -/
theorem nelsonPreorder_compat (hn : IsNelsonConucleus n) :
    (∀ x : A, nelsonPreorder n x x) ∧
      (∀ {x y z : A}, nelsonPreorder n x y → nelsonPreorder n y z → nelsonPreorder n x z) ∧
      (∀ {x x' y y'}, nelsonPreorder n x x' → nelsonPreorder n y y' →
        nelsonPreorder n (x ⊔ y) (x' ⊔ y')) ∧
      (∀ {x x' y y'}, nelsonPreorder n x x' → nelsonPreorder n y y' →
        nelsonPreorder n (x ⊓ y) (x' ⊓ y')) ∧
      (∀ {x x' y y'}, nelsonPreorder n x x' → nelsonPreorder n y y' →
        nelsonPreorder n (x * y) (x' * y')) ∧
      (∀ {x x' y y'}, nelsonPreorder n x x' → nelsonPreorder n y y' →
        nelsonPreorder n (ldiv (n x') y) (ldiv (n x) y')) ∧
      (∀ {x x' y y'}, nelsonPreorder n x x' → nelsonPreorder n y y' →
        nelsonPreorder n (rdiv y (n x')) (rdiv y' (n x))) :=
  ⟨nelsonPreorder_refl n, nelsonPreorder_trans,
    fun hx hy ↦ by rw [nelsonPreorder_iff, hn.map_sup, hn.map_sup]; exact sup_le_sup hx hy,
    fun {x x' y y'} hx hy ↦ by
      rw [nelsonPreorder_iff, hn.isWeakConucleus.map_inf_apply x y,
        hn.isWeakConucleus.map_inf_apply x' y']; exact hn.monotone (inf_le_inf hx hy),
    fun hx hy ↦ by
      rw [nelsonPreorder_iff, hn.map_mul, hn.map_mul]; exact ResiduatedLattice.mul_mono hx hy,
    nelsonPreorder_wldiv hn, nelsonPreorder_wrdiv hn⟩

/-- Equivalence relation (`Setoid`) $\theta$ given by $\mathbf{n}(x) = \mathbf{n}(y)$. -/
@[expose] def nelsonThetaSetoid (hn : IsNelsonConucleus n) : Setoid A where
  r x y := (nelsonConucleusProj hn x).1 = (nelsonConucleusProj hn y).1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem nelsonThetaSetoid_iff_preorder (hn : IsNelsonConucleus n) {x y : A} :
    (nelsonThetaSetoid hn) x y ↔ nelsonPreorder n x y ∧ nelsonPreorder n y x := le_antisymm_iff
theorem nelsonThetaSetoid_eq_ker (hn : IsNelsonConucleus n) :
    nelsonThetaSetoid hn = Setoid.ker (nelsonConucleusProj hn) := by
  ext x y; exact Subtype.ext_iff.symm

/-- Congruence of $\theta$ with respect to $\sqcup$, $\sqcap$, $\cdot$, $\dld$, and $\drd$. -/
theorem nelsonThetaSetoid_congr (hn : IsNelsonConucleus n) :
    (∀ {x₁ x₂ y₁ y₂}, (nelsonThetaSetoid hn) x₁ x₂ → (nelsonThetaSetoid hn) y₁ y₂ →
        (nelsonThetaSetoid hn) (x₁ ⊔ y₁) (x₂ ⊔ y₂)) ∧
      (∀ {x₁ x₂ y₁ y₂}, (nelsonThetaSetoid hn) x₁ x₂ → (nelsonThetaSetoid hn) y₁ y₂ →
        (nelsonThetaSetoid hn) (x₁ ⊓ y₁) (x₂ ⊓ y₂)) ∧
      (∀ {x₁ x₂ y₁ y₂}, (nelsonThetaSetoid hn) x₁ x₂ → (nelsonThetaSetoid hn) y₁ y₂ →
        (nelsonThetaSetoid hn) (x₁ * y₁) (x₂ * y₂)) ∧
      (∀ {x₁ x₂ y₁ y₂}, (nelsonThetaSetoid hn) x₁ x₂ → (nelsonThetaSetoid hn) y₁ y₂ →
        (nelsonThetaSetoid hn) (ldiv (n x₁) y₁) (ldiv (n x₂) y₂)) ∧
      (∀ {x₁ x₂ y₁ y₂}, (nelsonThetaSetoid hn) x₁ x₂ → (nelsonThetaSetoid hn) y₁ y₂ →
        (nelsonThetaSetoid hn) (rdiv x₁ (n y₁)) (rdiv x₂ (n y₂))) := by
  have hc := nelsonPreorder_compat hn; simp only [nelsonThetaSetoid_iff_preorder hn]
  exact ⟨fun hx hy ↦ ⟨hc.2.2.1 hx.1 hy.1, hc.2.2.1 hx.2 hy.2⟩,
    fun hx hy ↦ ⟨hc.2.2.2.1 hx.1 hy.1, hc.2.2.2.1 hx.2 hy.2⟩,
    fun hx hy ↦ ⟨hc.2.2.2.2.1 hx.1 hy.1, hc.2.2.2.2.1 hx.2 hy.2⟩,
    fun hx hy ↦ ⟨nelsonPreorder_wldiv hn hx.2 hy.1, nelsonPreorder_wldiv hn hx.1 hy.2⟩,
    fun hx hy ↦ ⟨nelsonPreorder_wrdiv hn hy.2 hx.1, nelsonPreorder_wrdiv hn hy.1 hx.2⟩⟩

/-- Induced residuated lattice structure on the quotient $\overline{\mathbf{A}} / \theta$. -/
instance instResiduatedLatticeQuotientTheta (hn : IsNelsonConucleus n) :
    ResiduatedLattice (Quotient (nelsonThetaSetoid hn)) where
  le := Quotient.lift₂ (nelsonPreorder n) fun _ _ _ _ hx hy ↦ propext <| by
    change n _ = n _ at hx hy; rw [nelsonPreorder_iff, nelsonPreorder_iff, hx, hy]
  le_refl := Quotient.ind (nelsonPreorder_refl n)
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦ nelsonPreorder_trans
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound (le_antisymm h₁ h₂)
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ hx _ _ hy ↦ (nelsonThetaSetoid_congr hn).1 hx hy
  le_sup_left := Quotient.ind₂ fun x y ↦ hn.monotone (le_sup_left (a := x) (b := y))
  le_sup_right := Quotient.ind₂ fun x y ↦ hn.monotone (le_sup_right (a := x) (b := y))
  sup_le a b c := Quotient.inductionOn₃ a b c fun x y z h₁ h₂ ↦ by
    change n (x ⊔ y) ≤ n z; rw [hn.map_sup]; exact sup_le h₁ h₂
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ hx _ _ hy ↦ (nelsonThetaSetoid_congr hn).2.1 hx hy
  inf_le_left := Quotient.ind₂ fun x y ↦ hn.monotone (inf_le_left (a := x) (b := y))
  inf_le_right := Quotient.ind₂ fun x y ↦ hn.monotone (inf_le_right (a := x) (b := y))
  le_inf a b c := Quotient.inductionOn₃ a b c fun x y z h₁ h₂ ↦ by
    change n x ≤ n (y ⊓ z); rw [hn.isWeakConucleus.map_inf_apply y z]
    exact hn.apply_le_apply_iff.mpr (le_inf h₁ h₂)
  mul := Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ (nelsonThetaSetoid_congr hn).2.2.1 hx hy
  one := Quotient.mk (nelsonThetaSetoid hn) 1
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (show n (x * y * z) = n (x * (y * z)) by rw [mul_assoc])
  one_mul := Quotient.ind fun x ↦ Quotient.sound (show n (1 * x) = n x by rw [one_mul])
  mul_one := Quotient.ind fun x ↦ Quotient.sound (show n (x * 1) = n x by rw [mul_one])
  ldiv := Quotient.map₂ (fun x y ↦ ldiv (n x) y)
    fun _ _ hx _ _ hy ↦ (nelsonThetaSetoid_congr hn).2.2.2.1 hx hy
  rdiv := Quotient.map₂ (fun y x ↦ rdiv y (n x))
    fun _ _ hy _ _ hx ↦ (nelsonThetaSetoid_congr hn).2.2.2.2 hy hx
  mul_le_iff_le_rdiv a b c := Quotient.inductionOn₃ a b c fun x y z ↦ by
    change n (x * y) ≤ n z ↔ n x ≤ n (rdiv z (n y))
    rw [hn.apply_le_apply_iff, hn.apply_le_apply_iff, hn.map_mul, mul_le_iff_le_rdiv]
  mul_le_iff_le_ldiv a b c := Quotient.inductionOn₃ a b c fun x y z ↦ by
    change n (x * y) ≤ n z ↔ n y ≤ n (ldiv (n x) z)
    rw [hn.apply_le_apply_iff, hn.apply_le_apply_iff, hn.map_mul, mul_le_iff_le_ldiv]

/-- Canonical residuated lattice isomorphism $\overline{\mathbf{A}} / \theta \cong
\mathbf{A}_{\mathbf{n}}$. -/
def quotientThetaEquivImage (hn : IsNelsonConucleus n) :
    @ResiduatedLatticeEquiv (Quotient (nelsonThetaSetoid hn)) (ConucleusImage n)
      inferInstance (ConucleusImage.instResiduatedLattice hn.isConucleus).toResiduatedLatticeOps :=
  let _ := ConucleusImage.instResiduatedLattice hn.isConucleus
  have h := imp_respects_congruence hn
  { toFun := Quotient.lift (nelsonConucleusProj hn) fun _ _ hxy ↦ Subtype.ext hxy
    invFun := fun y ↦ Quotient.mk (nelsonThetaSetoid hn) y.1
    left_inv := Quotient.ind fun x ↦ Quotient.sound (hn.idempotent x)
    right_inv := fun y ↦ Subtype.ext y.2, map_sup' := Quotient.ind₂ fun x y ↦ by exact h.2.1 x y
    map_inf' := Quotient.ind₂ fun x y ↦ by exact h.1 x y
    map_mul' := Quotient.ind₂ fun x y ↦ by exact h.2.2.1 x y, map_one' := by exact h.2.2.2.1
    map_ldiv' := Quotient.ind₂ fun x y ↦ by exact h.2.2.2.2.1 x y
    map_rdiv' := Quotient.ind₂ fun y x ↦ by exact h.2.2.2.2.2 x y }
end PreorderCompatibility

/-! ### 3. Implicational Characterization of the Preorder $\preceq$ -/

/-- Left-division characterization of $x \preceq y$. -/
theorem nelsonPreorder_iff_ldiv {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) (x y : A) :
    n x ≤ n y ↔ ldiv (n (ldiv (n x) y)) (ldiv (n x) y) ≤ ldiv (n x) y := by
  rw [hn.apply_le_apply_iff]; refine ⟨fun hxy ↦ ?_, fun h ↦
    one_le_ldiv_iff.mp ((one_le_ldiv_iff.mpr (hn.apply_le (ldiv (n x) y))).trans h)⟩
  exact (ldiv_anti_left (hn.monotone (one_le_ldiv_iff.mpr hxy)) _).trans_eq
    ((ldiv_ldiv (n x) (n 1) y).trans (by rw [hn.isWeakUnitalConucleus.mul_map_one_apply x]))

/-- Right-division characterization of $x \preceq y$. -/
theorem nelsonPreorder_iff_rdiv {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) (x y : A) :
    n x ≤ n y ↔ rdiv (rdiv y (n x)) (n (rdiv y (n x))) ≤ rdiv y (n x) := by
  rw [hn.apply_le_apply_iff]; refine ⟨fun hxy ↦ ?_, fun h ↦
    one_le_rdiv_iff.mp ((one_le_rdiv_iff.mpr (hn.apply_le (rdiv y (n x)))).trans h)⟩
  exact (rdiv_anti_right _ (hn.monotone (one_le_rdiv_iff.mpr hxy))).trans_eq
    ((rdiv_rdiv (n 1) (n x) y).trans (by rw [hn.isWeakUnitalConucleus.map_one_mul_apply x]))

theorem nelsonPreorder_iff_imp {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) (x y : A) :
    (nelsonPreorder n x y ↔ ldiv (n (ldiv (n x) y)) (ldiv (n x) y) ≤ ldiv (n x) y) ∧
      (nelsonPreorder n x y ↔ rdiv (rdiv y (n x)) (n (rdiv y (n x))) ≤ rdiv y (n x)) :=
  ⟨nelsonPreorder_iff_ldiv hn x y, nelsonPreorder_iff_rdiv hn x y⟩
theorem NelsonConucleusAlgebra.nelsonPreorder_iff_wldiv {A : Type*} [NelsonConucleusAlgebra A]
    (x y : A) : nelsonPreorder conucleus x y ↔ wldiv (wldiv x y) (wldiv x y) ≤ wldiv x y := by
  rw [nelsonPreorder_iff, wldiv_def, wldiv_def]; exact nelsonPreorder_iff_ldiv isNelsonConucleus x y
theorem NelsonConucleusAlgebra.nelsonPreorder_iff_wrdiv {A : Type*} [NelsonConucleusAlgebra A]
    (x y : A) : nelsonPreorder conucleus x y ↔ wrdiv (wrdiv y x) (wrdiv y x) ≤ wrdiv y x := by
  rw [nelsonPreorder_iff, wrdiv_def, wrdiv_def]; exact nelsonPreorder_iff_rdiv isNelsonConucleus x y

/-! ### 4. Literal Rasiowa-Type Algebras `(R1)`–`(R6)` and Unitality Counterexample -/

/-- Implicational preorder formula $(x \dld y) \dld (x \dld y) \le x \dld y$. -/
@[expose] def rasiowaRel {A : Type*} [LE A] (wldiv : A → A → A) (x y : A) : Prop :=
  wldiv (wldiv x y) (wldiv x y) ≤ wldiv x y
@[simp, grind =] lemma rasiowaRel_iff {A : Type*} [LE A] {wldiv : A → A → A} {x y : A} :
    rasiowaRel wldiv x y ↔ wldiv (wldiv x y) (wldiv x y) ≤ wldiv x y := Iff.rfl
/-- Mutual-preorder equivalence formula $x \preceq y \wedge y \preceq x$. -/
@[expose] def rasiowaCong {A : Type*} [LE A] (wldiv : A → A → A) (x y : A) : Prop :=
  rasiowaRel wldiv x y ∧ rasiowaRel wldiv y x
@[simp, grind =] lemma rasiowaCong_iff {A : Type*} [LE A] {wldiv : A → A → A} {x y : A} :
    rasiowaCong wldiv x y ↔ rasiowaRel wldiv x y ∧ rasiowaRel wldiv y x := Iff.rfl

/-- Literal Rasiowa-type algebra satisfying `(R1)`–`(R6)` without assuming $1 \cdot x = x$ or
$x \cdot 1 = x$ on $A$ itself. -/
@[ext]
class RawRasiowaAlgebra (A : Type*) extends Lattice A, Mul A, One A where
  /-- Weak left division $x \dld y$. -/
  wldiv : A → A → A
  /-- Weak right division $y \drd x$ (numerator first, right divisor second). -/
  wrdiv : A → A → A
  /-- De Morgan involution ${\sim}x$. -/
  rinv : A → A
  /-- `(R1)` Double-negation law ${\sim}{\sim}x = x$. -/
  rinv_rinv (x : A) : rinv (rinv x) = x
  /-- `(R1)` De Morgan join law ${\sim}(x \sqcup y) = {\sim}x \sqcap {\sim}y$. -/
  rinv_sup (x y : A) : rinv (x ⊔ y) = rinv x ⊓ rinv y
  /-- `(R2)` Reflexivity of $x \preceq y$. -/
  rle_refl (x : A) : rasiowaRel wldiv x x
  /-- `(R2)` Transitivity of $x \preceq y$. -/
  rle_trans {x y z : A} : rasiowaRel wldiv x y → rasiowaRel wldiv y z → rasiowaRel wldiv x z
  /-- `(R2)` Equivalence of the $\dld$ and $\drd$ characterizations of $x \preceq y$. -/
  rle_iff_wrdiv (x y : A) : rasiowaRel wldiv x y ↔ wrdiv (wrdiv y x) (wrdiv y x) ≤ wrdiv y x
  /-- `(R3)` Congruence of $\theta$ with respect to $\sqcup$. -/
  rtheta_sup {x₁ x₂ y₁ y₂ : A} :
    rasiowaCong wldiv x₁ x₂ → rasiowaCong wldiv y₁ y₂ → rasiowaCong wldiv (x₁ ⊔ y₁) (x₂ ⊔ y₂)
  /-- `(R3)` Congruence of $\theta$ with respect to $\sqcap$. -/
  rtheta_inf {x₁ x₂ y₁ y₂ : A} :
    rasiowaCong wldiv x₁ x₂ → rasiowaCong wldiv y₁ y₂ → rasiowaCong wldiv (x₁ ⊓ y₁) (x₂ ⊓ y₂)
  /-- `(R3)` Congruence of $\theta$ with respect to $\cdot$. -/
  rtheta_mul {x₁ x₂ y₁ y₂ : A} :
    rasiowaCong wldiv x₁ x₂ → rasiowaCong wldiv y₁ y₂ → rasiowaCong wldiv (x₁ * y₁) (x₂ * y₂)
  /-- `(R3)` Congruence of $\theta$ with respect to $\dld$. -/
  rtheta_wldiv {x₁ x₂ y₁ y₂ : A} :
    rasiowaCong wldiv x₁ x₂ → rasiowaCong wldiv y₁ y₂ →
      rasiowaCong wldiv (wldiv x₁ y₁) (wldiv x₂ y₂)
  /-- `(R3)` Congruence of $\theta$ with respect to $\drd$. -/
  rtheta_wrdiv {x₁ x₂ y₁ y₂ : A} :
    rasiowaCong wldiv x₁ x₂ → rasiowaCong wldiv y₁ y₂ →
      rasiowaCong wldiv (wrdiv x₁ y₁) (wrdiv x₂ y₂)
  /-- `(R3)` Left unitality of $1$ modulo $\theta$. -/
  rtheta_one_mul (x : A) : rasiowaCong wldiv (1 * x) x
  /-- `(R3)` Right unitality of $1$ modulo $\theta$. -/
  rtheta_mul_one (x : A) : rasiowaCong wldiv (x * 1) x
  /-- `(R3)` Associativity of multiplication modulo $\theta$. -/
  rtheta_mul_assoc (x y z : A) : rasiowaCong wldiv (x * y * z) (x * (y * z))
  /-- `(R3)` Agreement of $\preceq$ with the quotient join order. -/
  rle_iff_rtheta_sup (x y : A) : rasiowaRel wldiv x y ↔ rasiowaCong wldiv (x ⊔ y) y
  /-- `(R3)` Agreement of $\preceq$ with the quotient meet order. -/
  rle_iff_rtheta_inf (x y : A) : rasiowaRel wldiv x y ↔ rasiowaCong wldiv (x ⊓ y) x
  /-- `(R3)` Left residuation law in $A / \theta$. -/
  rle_mul_iff_wldiv (x y z : A) : rasiowaRel wldiv (x * y) z ↔ rasiowaRel wldiv y (wldiv x z)
  /-- `(R3)` Right residuation law in $A / \theta$. -/
  rle_mul_iff_wrdiv (x y z : A) : rasiowaRel wldiv (x * y) z ↔ rasiowaRel wldiv x (wrdiv z y)
  /-- `(R4)` First residual congruence ${\sim}(x \dld y) \mathrel{\theta} ({\sim}y \cdot x)$. -/
  rtheta_rinv_wldiv (x y : A) : rasiowaCong wldiv (rinv (wldiv x y)) (rinv y * x)
  /-- `(R4)` Second residual congruence ${\sim}(y \drd x) \mathrel{\theta} (x \cdot {\sim}y)$. -/
  rtheta_rinv_wrdiv (x y : A) : rasiowaCong wldiv (rinv (wrdiv y x)) (x * rinv y)
  /-- `(R4)` Product congruence ${\sim}(x \cdot y) \mathrel{\theta}
  (y \dld {\sim}x) \sqcap ({\sim}y \drd x)$. -/
  rtheta_rinv_mul (x y : A) : rasiowaCong wldiv (rinv (x * y)) (wldiv y (rinv x) ⊓ wrdiv (rinv y) x)
  /-- `(R5)` Order determination $x \le y \iff x \preceq y \wedge {\sim}y \preceq {\sim}x$. -/
  le_iff_rle (x y : A) : x ≤ y ↔ rasiowaRel wldiv x y ∧ rasiowaRel wldiv (rinv y) (rinv x)
  /-- `(R6)` Symmetry of weak divisions into ${\sim}1$: $x \dld {\sim}1 = {\sim}1 \drd x$. -/
  wldiv_rinv_one (x : A) : wldiv x (rinv 1) = wrdiv (rinv 1) x

namespace RawRasiowaAlgebra
variable {A : Type*} [RawRasiowaAlgebra A]
/-- Preorder $x \preceq y$ on a `RawRasiowaAlgebra`. -/
abbrev rle (x y : A) : Prop := rasiowaRel wldiv x y
/-- Congruence $x \mathrel{\theta} y$ on a `RawRasiowaAlgebra`. -/
abbrev rtheta (x y : A) : Prop := rasiowaCong wldiv x y
@[simp, grind =] theorem rinv_rinv_eq (x : A) : rinv (rinv x) = x := rinv_rinv x
@[simp, grind =] theorem rinv_inf (x y : A) : rinv (x ⊓ y) = rinv x ⊔ rinv y := by
  have h := congrArg rinv (rinv_sup (rinv x) (rinv y))
  rw [rinv_rinv, rinv_rinv, rinv_rinv] at h; exact h.symm
theorem rtheta_refl (x : A) : rtheta x x := ⟨rle_refl x, rle_refl x⟩
theorem rtheta_symm {x y : A} (h : rtheta x y) : rtheta y x := ⟨h.2, h.1⟩
theorem rtheta_trans {x y z : A} (h₁ : rtheta x y) (h₂ : rtheta y z) : rtheta x z :=
  ⟨rle_trans h₁.1 h₂.1, rle_trans h₂.2 h₁.2⟩
variable (A) in
/-- Equivalence relation (`Setoid`) $\theta$ on a `RawRasiowaAlgebra` $A$. -/
@[expose] def rthetaSetoid : Setoid A := ⟨rtheta, rtheta_refl, rtheta_symm, rtheta_trans⟩
end RawRasiowaAlgebra

/-- Quotient carrier $\overline{\mathbf{A}} / \theta$ of a `RawRasiowaAlgebra` $A$. -/
abbrev RawRasiowaQuot (A : Type*) [RawRasiowaAlgebra A] : Type _ :=
  Quotient (RawRasiowaAlgebra.rthetaSetoid A)

namespace RawRasiowaQuot
variable {A : Type*} [RawRasiowaAlgebra A]
/-- Canonical quotient map $x \mapsto [x]$ into `RawRasiowaQuot A`. -/
@[expose] def mk (x : A) : RawRasiowaQuot A := Quotient.mk (RawRasiowaAlgebra.rthetaSetoid A) x
@[simp, grind =] theorem mk_eq_mk_iff {x y : A} : mk x = mk y ↔ RawRasiowaAlgebra.rtheta x y :=
  Quotient.eq

/-- Residuated lattice instance on `RawRasiowaQuot A` guaranteed by `(R2)` and `(R3)`. -/
instance instResiduatedLattice : ResiduatedLattice (RawRasiowaQuot A) where
  le := Quotient.lift₂ RawRasiowaAlgebra.rle fun _ _ _ _ hx hy ↦ propext
    ⟨fun h ↦ RawRasiowaAlgebra.rle_trans hx.2 (RawRasiowaAlgebra.rle_trans h hy.1),
      fun h ↦ RawRasiowaAlgebra.rle_trans hx.1 (RawRasiowaAlgebra.rle_trans h hy.2)⟩
  le_refl := Quotient.ind RawRasiowaAlgebra.rle_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ RawRasiowaAlgebra.rle_trans
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound (show RawRasiowaAlgebra.rtheta _ _
    from ⟨h₁, h₂⟩)
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ hx _ _ hy ↦ RawRasiowaAlgebra.rtheta_sup hx hy
  le_sup_left := Quotient.ind₂ fun x y ↦ by
    change rasiowaRel _ x _; rw [RawRasiowaAlgebra.rle_iff_rtheta_sup, ← sup_assoc, sup_idem]
    exact RawRasiowaAlgebra.rtheta_refl _
  le_sup_right := Quotient.ind₂ fun x y ↦ by
    change rasiowaRel _ y _
    rw [RawRasiowaAlgebra.rle_iff_rtheta_sup, sup_comm y, sup_assoc, sup_idem]
    exact RawRasiowaAlgebra.rtheta_refl _
  sup_le a b c := Quotient.inductionOn₃ a b c fun x y z h₁ h₂ ↦ by
    change rasiowaRel _ _ _ at h₁ h₂ ⊢; rw [RawRasiowaAlgebra.rle_iff_rtheta_sup] at h₁ h₂ ⊢
    simpa only [show (x ⊔ z) ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z by ac_rfl, sup_idem] using
      RawRasiowaAlgebra.rtheta_sup h₁ h₂
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ hx _ _ hy ↦ RawRasiowaAlgebra.rtheta_inf hx hy
  inf_le_left := Quotient.ind₂ fun x y ↦ by
    change rasiowaRel _ _ x
    rw [RawRasiowaAlgebra.rle_iff_rtheta_inf, show (x ⊓ y) ⊓ x = x ⊓ y by ac_rfl]
    exact RawRasiowaAlgebra.rtheta_refl _
  inf_le_right := Quotient.ind₂ fun x y ↦ by
    change rasiowaRel _ _ y; rw [RawRasiowaAlgebra.rle_iff_rtheta_inf, inf_assoc, inf_idem]
    exact RawRasiowaAlgebra.rtheta_refl _
  le_inf a b c := Quotient.inductionOn₃ a b c fun x y z h₁ h₂ ↦ by
    change rasiowaRel _ _ _ at h₁ h₂ ⊢; rw [RawRasiowaAlgebra.rle_iff_rtheta_inf] at h₁ h₂ ⊢
    simpa only [show (x ⊓ y) ⊓ (x ⊓ z) = x ⊓ (y ⊓ z) by ac_rfl, inf_idem] using
      RawRasiowaAlgebra.rtheta_inf h₁ h₂
  mul := Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ RawRasiowaAlgebra.rtheta_mul hx hy
  one := mk 1
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (RawRasiowaAlgebra.rtheta_mul_assoc x y z)
  one_mul := Quotient.ind fun x ↦ Quotient.sound (RawRasiowaAlgebra.rtheta_one_mul x)
  mul_one := Quotient.ind fun x ↦ Quotient.sound (RawRasiowaAlgebra.rtheta_mul_one x)
  ldiv := Quotient.map₂ RawRasiowaAlgebra.wldiv fun _ _ hx _ _ hy ↦
    RawRasiowaAlgebra.rtheta_wldiv hx hy
  rdiv := Quotient.map₂ RawRasiowaAlgebra.wrdiv fun _ _ hy _ _ hx ↦
    RawRasiowaAlgebra.rtheta_wrdiv hy hx
  mul_le_iff_le_rdiv a b c := Quotient.inductionOn₃ a b c RawRasiowaAlgebra.rle_mul_iff_wrdiv
  mul_le_iff_le_ldiv a b c := Quotient.inductionOn₃ a b c RawRasiowaAlgebra.rle_mul_iff_wldiv

@[simp, grind =] theorem mk_le_mk_iff {x y : A} : mk x ≤ mk y ↔ RawRasiowaAlgebra.rle x y := by rfl
@[simp, grind =] theorem mk_sup (x y : A) : mk (x ⊔ y) = mk x ⊔ mk y := by rfl
@[simp, grind =] theorem mk_inf (x y : A) : mk (x ⊓ y) = mk x ⊓ mk y := by rfl
@[simp, grind =] theorem mk_mul (x y : A) : mk (x * y) = mk x * mk y := by rfl
@[simp, grind =] theorem mk_one : mk (1 : A) = 1 := by rfl
@[simp, grind =] theorem mk_wldiv (x y : A) :
    mk (RawRasiowaAlgebra.wldiv x y) = ldiv (mk x) (mk y) := by rfl
@[simp, grind =] theorem mk_wrdiv (y x : A) :
    mk (RawRasiowaAlgebra.wrdiv y x) = rdiv (mk y) (mk x) := by rfl

/-- By `(R6)`, $[{\sim}1]$ is a cyclic element of `RawRasiowaQuot A`. -/
theorem isCyclicElement_mk_rinv_one :
    IsCyclicElement (mk (RawRasiowaAlgebra.rinv (1 : A))) :=
  Quotient.ind fun x ↦ by
    change ldiv (mk x) _ = rdiv _ (mk x)
    rw [← mk_wldiv, ← mk_wrdiv, RawRasiowaAlgebra.wldiv_rinv_one]

/-- Canonical `NelsonConucleusAlgebra` on
$\mathbf{Tw}(\overline{\mathbf{A}} / \theta, [{\sim}1])$. -/
instance instNelsonConucleusAlgebraTwist :
    NelsonConucleusAlgebra
      (Twist (RawRasiowaQuot A) (mk (RawRasiowaAlgebra.rinv (1 : A)))) where
  conucleus := twistConucleus (mk (RawRasiowaAlgebra.rinv (1 : A)))
  isNelsonConucleus := isNelsonConucleus_twistConucleus isCyclicElement_mk_rinv_one
end RawRasiowaQuot

/-! #### Unitality Counterexample on `FullTwist TwoRL` -/

private def ftWldiv (x y : FullTwist TwoRL) : FullTwist TwoRL := ⟨x.fst ⇨ y.fst, x.fst ⊓ y.snd⟩
private lemma ft_rasiowaRel_iff (x y : FullTwist TwoRL) :
    rasiowaRel ftWldiv x y ↔ x.fst ≤ y.fst := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rw [rasiowaRel_iff, FullTwist.le_iff]
  change (ftWldiv (ftWldiv ⟨a, b⟩ ⟨c, d⟩) (ftWldiv ⟨a, b⟩ ⟨c, d⟩)).fst ≤ _ ∧ _ ↔ a ≤ c
  cases a <;> cases b <;> cases c <;> cases d <;> decide
private lemma ft_rasiowaCong_iff (x y : FullTwist TwoRL) :
    rasiowaCong ftWldiv x y ↔ x.fst = y.fst := by
  rw [rasiowaCong_iff, ft_rasiowaRel_iff, ft_rasiowaRel_iff, le_antisymm_iff]
private lemma ft_congr {f : FullTwist TwoRL → FullTwist TwoRL → FullTwist TwoRL}
    {g : TwoRL → TwoRL → TwoRL} (hf : ∀ x y, (f x y).fst = g x.fst y.fst) {x₁ x₂ y₁ y₂}
    (hx : rasiowaCong ftWldiv x₁ x₂) (hy : rasiowaCong ftWldiv y₁ y₂) :
    rasiowaCong ftWldiv (f x₁ y₁) (f x₂ y₂) := by
  rw [ft_rasiowaCong_iff] at hx hy ⊢; rw [hf, hf, hx, hy]

/-- Four-element model of `(R1)`–`(R6)` on `FullTwist TwoRL` with $1 = (1, 0)$,
${\sim}(a, b) = (b, a)$, and $(a, b) \dld (c, d) = (c, d) \drd (a, b) =
(a \Rightarrow c, a \sqcap d)$. -/
@[instance_reducible]
def fullTwistTwoRawRasiowa : RawRasiowaAlgebra (FullTwist TwoRL) where
  one := ⟨.one, .zero⟩
  wldiv := ftWldiv
  wrdiv y x := ftWldiv x y
  rinv x := ⟨x.snd, x.fst⟩
  rinv_rinv _ := rfl
  rinv_sup _ _ := rfl
  rle_refl x := (ft_rasiowaRel_iff x x).mpr le_rfl
  rle_trans h₁ h₂ := (ft_rasiowaRel_iff _ _).mpr
    (((ft_rasiowaRel_iff _ _).mp h₁).trans ((ft_rasiowaRel_iff _ _).mp h₂))
  rle_iff_wrdiv _ _ := Iff.rfl
  rtheta_sup := ft_congr FullTwist.fst_sup
  rtheta_inf := ft_congr FullTwist.fst_inf
  rtheta_mul := ft_congr FullTwist.fst_mul
  rtheta_wldiv := ft_congr (g := (· ⇨ ·)) fun _ _ ↦ rfl
  rtheta_wrdiv := ft_congr (f := fun y x ↦ ftWldiv x y) (g := fun a b ↦ b ⇨ a) fun _ _ ↦ rfl
  rtheta_one_mul x := (ft_rasiowaCong_iff _ _).mpr (TwoRL.one_mul_eq x.fst)
  rtheta_mul_one x := (ft_rasiowaCong_iff _ _).mpr (TwoRL.mul_one_eq x.fst)
  rtheta_mul_assoc _ _ _ := (ft_rasiowaCong_iff _ _).mpr <| by
    simp only [FullTwist.fst_mul, mul_assoc]
  rle_iff_rtheta_sup _ _ := by
    simp only [ft_rasiowaRel_iff, ft_rasiowaCong_iff, FullTwist.fst_sup, sup_eq_right]
  rle_iff_rtheta_inf _ _ := by
    simp only [ft_rasiowaRel_iff, ft_rasiowaCong_iff, FullTwist.fst_inf, inf_eq_left]
  rle_mul_iff_wldiv _ _ _ := by
    rw [ft_rasiowaRel_iff, ft_rasiowaRel_iff, FullTwist.fst_mul]
    exact CommResiduatedLattice.mul_le_iff_le_himp
  rle_mul_iff_wrdiv _ _ _ := by
    rw [ft_rasiowaRel_iff, ft_rasiowaRel_iff, FullTwist.fst_mul, mul_comm]
    exact CommResiduatedLattice.mul_le_iff_le_himp
  rtheta_rinv_wldiv x y := (ft_rasiowaCong_iff _ _).mpr <| by
    change x.fst ⊓ y.snd = y.snd * x.fst; rw [TwoRL.mul_eq_inf, inf_comm]
  rtheta_rinv_wrdiv x y := (ft_rasiowaCong_iff _ _).mpr (TwoRL.mul_eq_inf x.fst y.snd).symm
  rtheta_rinv_mul x y := (ft_rasiowaCong_iff _ _).mpr <| by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    change (ResiduatedSemigroup.rdiv d a ⊓ ResiduatedSemigroup.ldiv c b) = _
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  le_iff_rle _ _ := by rw [FullTwist.le_iff, ft_rasiowaRel_iff, ft_rasiowaRel_iff]
  wldiv_rinv_one _ := rfl

/-- The quotient `RawRasiowaQuot (FullTwist TwoRL)` of `fullTwistTwoRawRasiowa` is isomorphic to
`TwoRL`. -/
def fullTwistTwoRawRasiowaQuotEquiv :
    @ResiduatedLatticeEquiv (@RawRasiowaQuot (FullTwist TwoRL) fullTwistTwoRawRasiowa) TwoRL
      (@RawRasiowaQuot.instResiduatedLattice (FullTwist TwoRL)
        fullTwistTwoRawRasiowa).toResiduatedLatticeOps inferInstance :=
  let instR := fullTwistTwoRawRasiowa
  let _ := @RawRasiowaQuot.instResiduatedLattice (FullTwist TwoRL) instR
  { toFun := Quotient.lift FullTwist.fst fun _ _ h ↦ (ft_rasiowaCong_iff _ _).mp h
    invFun := fun a ↦ @RawRasiowaQuot.mk (FullTwist TwoRL) instR ⟨a, .zero⟩
    left_inv := Quotient.ind fun _ ↦ Quotient.sound ((ft_rasiowaCong_iff _ _).mpr rfl)
    right_inv := fun _ ↦ rfl, map_sup' := Quotient.ind₂ fun _ _ ↦ by rfl
    map_inf' := Quotient.ind₂ fun _ _ ↦ by rfl, map_mul' := Quotient.ind₂ fun _ _ ↦ by rfl
    map_one' := by rfl
    map_ldiv' := Quotient.ind₂ fun x y ↦ (CommResiduatedLattice.ldiv_eq_himp x.fst y.fst).symm
    map_rdiv' := Quotient.ind₂ fun y x ↦ (CommResiduatedLattice.rdiv_eq_himp y.fst x.fst).symm }

/-- In `FullTwist TwoRL`, $(1, 0) \cdot (1, 1) = (1, 0) \ne (1, 1)$. -/
theorem fullTwistTwoRawRasiowa_one_mul_counterexample :
    (⟨.one, .zero⟩ : FullTwist TwoRL) * ⟨.one, .one⟩ = ⟨.one, .zero⟩ ∧
      (⟨.one, .zero⟩ : FullTwist TwoRL) * ⟨.one, .one⟩ ≠ ⟨.one, .one⟩ := by
  have h : (⟨.one, .zero⟩ : FullTwist TwoRL) * ⟨.one, .one⟩ = ⟨.one, .zero⟩ := by
    ext
    · rfl
    · change ResiduatedSemigroup.rdiv (.one : TwoRL) .one ⊓
          ResiduatedSemigroup.ldiv (.one : TwoRL) .zero = .zero
      decide
  exact ⟨h, fun hne ↦ absurd (congrArg FullTwist.snd (h.symm.trans hne)) (by decide)⟩

/-- Axioms `(R1)`–`(R6)` (`RawRasiowaAlgebra`) do not entail $1 \cdot x = x$ or $x \cdot 1 = x$. -/
theorem not_monoid_of_rawRasiowaAlgebra :
    (¬ ∀ (A : Type) [RawRasiowaAlgebra A] (x : A), (1 : A) * x = x) ∧
      (¬ ∀ (A : Type) [RawRasiowaAlgebra A] (x : A), x * (1 : A) = x) := by
  refine ⟨fun h ↦ fullTwistTwoRawRasiowa_one_mul_counterexample.2
    (@h (FullTwist TwoRL) fullTwistTwoRawRasiowa ⟨.one, .one⟩), fun h ↦ ?_⟩
  have hc := FullTwist.mul_comm_of_comm TwoRL.isComm (⟨.one, .one⟩ : FullTwist TwoRL) ⟨.one, .zero⟩
  exact fullTwistTwoRawRasiowa_one_mul_counterexample.2
    (hc.symm.trans (@h (FullTwist TwoRL) fullTwistTwoRawRasiowa ⟨.one, .one⟩))

/-! ### 5. Unital Rasiowa-Type Algebras, Twist Embedding, and Mutual Term Equivalence -/

/-- Unital Rasiowa-type algebra (`RasiowaAlgebra`), adding $1 \cdot x = x$ and $x \cdot 1 = x$. -/
@[ext]
class RasiowaAlgebra (A : Type*) extends RawRasiowaAlgebra A where
  /-- Left identity law $1 \cdot x = x$. -/
  one_mul (x : A) : 1 * x = x
  /-- Right identity law $x \cdot 1 = x$. -/
  mul_one (x : A) : x * 1 = x

/-- Every `NelsonConucleusAlgebra` $A$ forms a `RasiowaAlgebra` with $x \dld y = \mathbf{n}(x)
\backslash y$, $y \drd x = y / \mathbf{n}(x)$, and involution ${\sim}$. -/
@[instance_reducible]
def NelsonConucleusAlgebra.toRasiowaAlgebra {A : Type*} [NelsonConucleusAlgebra A] :
    RasiowaAlgebra A :=
  let hn : IsNelsonConucleus (conucleus (A := A)) := isNelsonConucleus
  have hrle : ∀ x y : A, rasiowaRel wldiv x y ↔ conucleus x ≤ conucleus y := fun _ _ ↦ by
    rw [rasiowaRel_iff, ← nelsonPreorder_iff_wldiv, nelsonPreorder_iff]
  have hrtheta : ∀ x y : A, rasiowaCong wldiv x y ↔ (nelsonThetaSetoid hn) x y := fun _ _ ↦ by
    rw [rasiowaCong_iff, hrle, hrle, nelsonThetaSetoid_iff_preorder hn, nelsonPreorder_iff,
      nelsonPreorder_iff]
  have toCg : ∀ {x y : A}, conucleus x = conucleus y → rasiowaCong wldiv x y :=
    fun h ↦ (hrtheta _ _).mpr h
  have hcg := nelsonThetaSetoid_congr hn
  { wldiv := wldiv, wrdiv := wrdiv, rinv := InvolutiveResiduatedLattice.inv
    rinv_rinv := InvolutiveResiduatedLattice.inv_inv
    rinv_sup := InvolutiveResiduatedLattice.inv_sup
    rle_refl := fun x ↦ (hrle x x).mpr le_rfl
    rle_trans := fun h₁ h₂ ↦ (hrle _ _).mpr (((hrle _ _).mp h₁).trans ((hrle _ _).mp h₂))
    rle_iff_wrdiv := fun _ _ ↦ by rw [hrle, ← nelsonPreorder_iff, nelsonPreorder_iff_wrdiv]
    rtheta_sup := fun hx hy ↦ toCg (hcg.1 ((hrtheta _ _).mp hx) ((hrtheta _ _).mp hy))
    rtheta_inf := fun hx hy ↦ toCg (hcg.2.1 ((hrtheta _ _).mp hx) ((hrtheta _ _).mp hy))
    rtheta_mul := fun hx hy ↦ toCg (hcg.2.2.1 ((hrtheta _ _).mp hx) ((hrtheta _ _).mp hy))
    rtheta_wldiv := fun hx hy ↦ toCg <| by
      rw [wldiv_def, wldiv_def]; exact hcg.2.2.2.1 ((hrtheta _ _).mp hx) ((hrtheta _ _).mp hy)
    rtheta_wrdiv := fun hx hy ↦ toCg <| by
      rw [wrdiv_def, wrdiv_def]; exact hcg.2.2.2.2 ((hrtheta _ _).mp hx) ((hrtheta _ _).mp hy)
    rtheta_one_mul := fun _ ↦ toCg (by rw [_root_.one_mul])
    rtheta_mul_one := fun _ ↦ toCg (by rw [_root_.mul_one])
    rtheta_mul_assoc := fun _ _ _ ↦ toCg (by rw [mul_assoc])
    rle_iff_rtheta_sup := fun x y ↦ by
      rw [hrle, hrtheta]; change conucleus x ≤ conucleus y ↔ conucleus (x ⊔ y) = conucleus y
      rw [conucleus_sup, sup_eq_right]
    rle_iff_rtheta_inf := fun x y ↦ by
      rw [hrle, hrtheta]; change conucleus x ≤ conucleus y ↔ conucleus (x ⊓ y) = conucleus x
      exact ⟨fun h ↦ by rw [conucleus_inf, inf_eq_left.mpr h, conucleus_idem],
        fun h ↦ h ▸ conucleus_mono inf_le_right⟩
    rle_mul_iff_wldiv := fun _ _ _ ↦ by
      rw [hrle, hrle, wldiv_def, hn.apply_le_apply_iff, hn.apply_le_apply_iff, conucleus_mul,
        mul_le_iff_le_ldiv]
    rle_mul_iff_wrdiv := fun _ _ _ ↦ by
      rw [hrle, hrle, wrdiv_def, hn.apply_le_apply_iff, hn.apply_le_apply_iff, conucleus_mul,
        mul_le_iff_le_rdiv]
    rtheta_rinv_wldiv := fun _ _ ↦ toCg <| by
      rw [wldiv_def, InvolutiveResiduatedLattice.ldiv_eq_inv_mul,
        InvolutiveResiduatedLattice.inv_inv, conucleus_mul, conucleus_idem, ← conucleus_mul]
    rtheta_rinv_wrdiv := fun _ _ ↦ toCg <| by
      rw [wrdiv_def, InvolutiveResiduatedLattice.rdiv_eq_inv_mul,
        InvolutiveResiduatedLattice.inv_inv, conucleus_mul, conucleus_idem, ← conucleus_mul]
    rtheta_rinv_mul := fun x y ↦ toCg <| by
      have hdiv := rdiv_eq_wrdiv_inf_wldiv x (InvolutiveResiduatedLattice.inv y)
      rw [InvolutiveResiduatedLattice.rdiv_eq_inv_mul, InvolutiveResiduatedLattice.inv_inv] at hdiv
      rw [hdiv, inf_comm]
    le_iff_rle := fun _ _ ↦ by rw [hrle, hrle]; exact hn.le_iff_map_le_and_map_inv_le
    wldiv_rinv_one := fun _ ↦ by
      rw [wldiv_def, wrdiv_def, ← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one,
        ← InvolutiveResiduatedLattice.inv_eq_rdiv_inv_one]
    one_mul := _root_.one_mul, mul_one := _root_.mul_one }

/-- Six-element Rasiowa-type algebra instance on $\mathbf{Tw}(\mathbf{\L}_3, 0)$. -/
instance instRasiowaAlgebraTwistWajsbergZero : RasiowaAlgebra (Twist WajsbergThree .zero) :=
  @NelsonConucleusAlgebra.toRasiowaAlgebra (Twist WajsbergThree .zero)
    (twistNelsonConucleusAlgebra (CommResiduatedLattice.isCyclicElement WajsbergThree.zero))

section ConverseConstruction
variable {A : Type*} [RasiowaAlgebra A]

private lemma mk_mul_mk_rinv_le (x : A) :
    RawRasiowaQuot.mk x * RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv x) ⊔
      RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv x) * RawRasiowaQuot.mk x ≤
      RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv (1 : A)) := by
  rw [RawRasiowaQuot.isCyclicElement_mk_rinv_one.mul_sup_mul_le_iff_mul_le, mul_le_iff_le_ldiv,
    ← RawRasiowaQuot.mk_wldiv,
    show RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv x) =
      RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv (1 * x)) by rw [RasiowaAlgebra.one_mul],
    RawRasiowaQuot.mk_eq_mk_iff.mpr (RawRasiowaAlgebra.rtheta_rinv_mul 1 x), RawRasiowaQuot.mk_inf]
  exact inf_le_left

/-- Canonical twist-representation map $h(x) = ([x], [{\sim}x])$ into
$\mathbf{Tw}(\overline{\mathbf{A}} / \theta, [{\sim}1])$. -/
def rasiowaToTwist (x : A) :
    Twist (RawRasiowaQuot A) (RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv (1 : A))) :=
  ⟨RawRasiowaQuot.mk x, RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv x), mk_mul_mk_rinv_le x⟩

@[simp, grind =] lemma fst_rasiowaToTwist (x : A) :
    (rasiowaToTwist x).fst = RawRasiowaQuot.mk x := by rfl
@[simp, grind =] lemma snd_rasiowaToTwist (x : A) :
    (rasiowaToTwist x).snd = RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv x) := by rfl

theorem rasiowaToTwist_le_iff {x y : A} : rasiowaToTwist x ≤ rasiowaToTwist y ↔ x ≤ y := by
  rw [Twist.le_iff, fst_rasiowaToTwist, fst_rasiowaToTwist, snd_rasiowaToTwist,
    snd_rasiowaToTwist, RawRasiowaQuot.mk_le_mk_iff, RawRasiowaQuot.mk_le_mk_iff,
    ← RawRasiowaAlgebra.le_iff_rle]

theorem rasiowaToTwist_injective : Function.Injective (rasiowaToTwist (A := A)) := fun _ _ h ↦
  le_antisymm (rasiowaToTwist_le_iff.mp h.le) (rasiowaToTwist_le_iff.mp h.symm.le)

private lemma rasiowaToTwist_sup (x y : A) :
    rasiowaToTwist (x ⊔ y) = rasiowaToTwist x ⊔ rasiowaToTwist y := by
  apply Twist.ext <;> simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, Twist.fst_sup,
    Twist.snd_sup, RawRasiowaAlgebra.rinv_sup, RawRasiowaQuot.mk_sup, RawRasiowaQuot.mk_inf]
private lemma rasiowaToTwist_inf (x y : A) :
    rasiowaToTwist (x ⊓ y) = rasiowaToTwist x ⊓ rasiowaToTwist y := by
  apply Twist.ext <;> simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, Twist.fst_inf,
    Twist.snd_inf, RawRasiowaAlgebra.rinv_inf, RawRasiowaQuot.mk_sup, RawRasiowaQuot.mk_inf]
private lemma rasiowaToTwist_rinv (x : A) :
    rasiowaToTwist (RawRasiowaAlgebra.rinv x) =
      InvolutiveResiduatedLattice.inv (rasiowaToTwist x) := by
  apply Twist.ext <;> simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, Twist.fst_inv,
    Twist.snd_inv, RawRasiowaAlgebra.rinv_rinv_eq]
private lemma rasiowaToTwist_mul (x y : A) :
    rasiowaToTwist (x * y) = rasiowaToTwist x * rasiowaToTwist y := by
  apply Twist.ext; · simp only [fst_rasiowaToTwist, Twist.fst_mul, RawRasiowaQuot.mk_mul]
  · rw [snd_rasiowaToTwist, Twist.snd_mul, fst_rasiowaToTwist, snd_rasiowaToTwist,
      fst_rasiowaToTwist, snd_rasiowaToTwist,
      RawRasiowaQuot.mk_eq_mk_iff.mpr (RawRasiowaAlgebra.rtheta_rinv_mul x y),
      RawRasiowaQuot.mk_inf, RawRasiowaQuot.mk_wldiv, RawRasiowaQuot.mk_wrdiv, inf_comm]
private lemma rasiowaToTwist_one : rasiowaToTwist (1 : A) = 1 := by
  apply Twist.ext <;> simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, Twist.fst_one,
    Twist.snd_one, RawRasiowaQuot.mk_one]
private lemma rasiowaToTwist_conucleus (x : A) :
    rasiowaToTwist (RawRasiowaAlgebra.rinv
      (RawRasiowaAlgebra.wldiv x (RawRasiowaAlgebra.rinv 1))) =
      twistConucleus (RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv (1 : A))) (rasiowaToTwist x) := by
  apply Twist.ext
  · rw [fst_rasiowaToTwist, fst_twistConucleus, fst_rasiowaToTwist,
      RawRasiowaQuot.mk_eq_mk_iff.mpr (RawRasiowaAlgebra.rtheta_rinv_wldiv x _),
      RawRasiowaAlgebra.rinv_rinv, RasiowaAlgebra.one_mul]
  · rw [snd_rasiowaToTwist, RawRasiowaAlgebra.rinv_rinv, RawRasiowaQuot.mk_wldiv,
      snd_twistConucleus_of_cyclic RawRasiowaQuot.isCyclicElement_mk_rinv_one, fst_rasiowaToTwist]

/-- Induced `InvolutiveResiduatedLattice` structure on a `RasiowaAlgebra` $A$. -/
@[instance_reducible]
def RasiowaAlgebra.toInvolutiveResiduatedLattice : InvolutiveResiduatedLattice A where
  one_mul := RasiowaAlgebra.one_mul
  mul_one := RasiowaAlgebra.mul_one
  mul_assoc _ _ _ := rasiowaToTwist_injective <| by simp only [rasiowaToTwist_mul, mul_assoc]
  ldiv x y := RawRasiowaAlgebra.rinv (RawRasiowaAlgebra.rinv y * x)
  rdiv y x := RawRasiowaAlgebra.rinv (x * RawRasiowaAlgebra.rinv y)
  mul_le_iff_le_rdiv _ _ _ := by
    rw [← rasiowaToTwist_le_iff, rasiowaToTwist_mul, mul_le_iff_le_rdiv, ← rasiowaToTwist_le_iff,
      rasiowaToTwist_rinv, rasiowaToTwist_mul, rasiowaToTwist_rinv,
      ← InvolutiveResiduatedLattice.rdiv_eq_inv_mul]
  mul_le_iff_le_ldiv _ _ _ := by
    rw [← rasiowaToTwist_le_iff, rasiowaToTwist_mul, mul_le_iff_le_ldiv, ← rasiowaToTwist_le_iff,
      rasiowaToTwist_rinv, rasiowaToTwist_mul, rasiowaToTwist_rinv,
      ← InvolutiveResiduatedLattice.ldiv_eq_inv_mul]
  inv := RawRasiowaAlgebra.rinv
  inv_inv := RawRasiowaAlgebra.rinv_rinv
  ldiv_inv_eq_rdiv_inv _ _ := by rw [RawRasiowaAlgebra.rinv_rinv, RawRasiowaAlgebra.rinv_rinv]

/-- Converse theorem: every `RasiowaAlgebra` $A$ forms a `NelsonConucleusAlgebra` under
$x \backslash y := {\sim}({\sim}y \cdot x)$, $y / x := {\sim}(x \cdot {\sim}y)$, and
$\mathbf{n}(x) := {\sim}(x \dld {\sim}1)$. -/
@[instance_reducible]
def RasiowaAlgebra.toNelsonConucleusAlgebra : NelsonConucleusAlgebra A :=
  let instIRL : InvolutiveResiduatedLattice A := RasiowaAlgebra.toInvolutiveResiduatedLattice
  let hi := @RawRasiowaQuot.isCyclicElement_mk_rinv_one A _
  let tw : A → A := fun x ↦
    RawRasiowaAlgebra.rinv (RawRasiowaAlgebra.wldiv x (RawRasiowaAlgebra.rinv 1))
  have htw := rasiowaToTwist_conucleus (A := A)
  have htw1 : tw 1 = 1 := rasiowaToTwist_injective <| by
    rw [htw, rasiowaToTwist_one, twistConucleus_one]
  have hsup : ∀ x y, tw (x ⊔ y) = tw x ⊔ tw y := fun _ _ ↦ rasiowaToTwist_injective <| by
    rw [htw, rasiowaToTwist_sup, twistConucleus_sup hi, rasiowaToTwist_sup, htw, htw]
  have hmul : ∀ x y, tw (x * y) = tw x * tw y := fun _ _ ↦ rasiowaToTwist_injective <| by
    rw [htw, rasiowaToTwist_mul, twistConucleus_mul hi, rasiowaToTwist_mul, htw, htw]
  { instIRL with
    conucleus := tw
    isNelsonConucleus := isNelsonConucleus_iff.mpr
      ⟨⟨⟨⟨fun _ _ h ↦ rasiowaToTwist_le_iff.mp <| by
            rw [htw, htw]; exact twistConucleus_mono _ (rasiowaToTwist_le_iff.mpr h),
          fun _ ↦ rasiowaToTwist_injective (by rw [htw, htw, twistConucleus_idem]),
          fun x ↦ rasiowaToTwist_le_iff.mp (htw x ▸ twistConucleus_le_self _ (rasiowaToTwist x))⟩,
          fun x y ↦ (hmul x y).symm.le⟩,
        fun _ ↦ by rw [htw1, RasiowaAlgebra.one_mul, RasiowaAlgebra.mul_one]; exact ⟨rfl, rfl⟩⟩,
        hsup, hmul, fun _ _ ↦ rasiowaToTwist_le_iff.mp <| by
          rw [rasiowaToTwist_mul, rasiowaToTwist_sup, rasiowaToTwist_mul, rasiowaToTwist_mul,
            htw, htw, twistConucleus_mul_sup_mul hi]⟩ }

/-- Bundled injective $\mathcal{NCA}$-homomorphism $h(x) = ([x], [{\sim}x])$. -/
def rasiowaEmbed :
    @NCAHom A (Twist (RawRasiowaQuot A) (RawRasiowaQuot.mk (RawRasiowaAlgebra.rinv (1 : A))))
      RasiowaAlgebra.toNelsonConucleusAlgebra inferInstance :=
  let _ : NelsonConucleusAlgebra A := RasiowaAlgebra.toNelsonConucleusAlgebra
  { InvolutiveResiduatedLatticeHom.ofMulInv rasiowaToTwist rasiowaToTwist_sup rasiowaToTwist_inf
      rasiowaToTwist_mul rasiowaToTwist_one rasiowaToTwist_rinv with
    map_conucleus' := rasiowaToTwist_conucleus }

@[simp, grind =] lemma rasiowaEmbed_apply (x : A) : rasiowaEmbed x = rasiowaToTwist x := by rfl
theorem rasiowaEmbed_injective : Function.Injective (rasiowaEmbed (A := A)) :=
  fun _ _ h ↦ rasiowaToTwist_injective h
end ConverseConstruction

/-! #### Mutual Term Equivalence Between `RasiowaAlgebra` and `NelsonConucleusAlgebra` -/

/-- Round-trip identity from `NelsonConucleusAlgebra` to `RasiowaAlgebra` and back. -/
theorem toNelsonConucleusAlgebra_toRasiowaAlgebra {A : Type*} (inst : NelsonConucleusAlgebra A) :
    @RasiowaAlgebra.toNelsonConucleusAlgebra A (@NelsonConucleusAlgebra.toRasiowaAlgebra A inst) =
      inst := by
  ext; all_goals try rfl
  case npow =>
    rename_i n y; induction n with
    | zero => exact (pow_zero y).symm
    | succ n ih =>
        change npowRec n y = y ^ n at ih
        change npowRec n y * y = y ^ (n + 1); rw [pow_succ, ih]
  case ldiv => rename_i x y; exact (InvolutiveResiduatedLattice.ldiv_eq_inv_mul x y).symm
  case rdiv => rename_i x y; exact (InvolutiveResiduatedLattice.rdiv_eq_inv_mul y x).symm
  case conucleus =>
    rename_i x
    change InvolutiveResiduatedLattice.inv
        (NelsonConucleusAlgebra.wldiv x (InvolutiveResiduatedLattice.inv 1)) = _
    rw [NelsonConucleusAlgebra.wldiv_def, ← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one,
      InvolutiveResiduatedLattice.inv_inv]

/-- In `RasiowaAlgebra.toNelsonConucleusAlgebra`, $\mathbf{n}(x) \backslash y = x \dld y$. -/
theorem toRasiowaAlgebra_toNelsonConucleusAlgebra_wldiv {A : Type*} [RasiowaAlgebra A] (x y : A) :
    @NelsonConucleusAlgebra.wldiv A RasiowaAlgebra.toNelsonConucleusAlgebra x y =
      RawRasiowaAlgebra.wldiv x y := by
  let _ : NelsonConucleusAlgebra A := RasiowaAlgebra.toNelsonConucleusAlgebra
  apply rasiowaEmbed_injective
  rw [NelsonConucleusAlgebra.wldiv_def, NCAHom.map_ldiv, NCAHom.map_conucleus, rasiowaEmbed_apply,
    rasiowaEmbed_apply, rasiowaEmbed_apply]
  change ldiv (twistConucleus _ (rasiowaToTwist x)) (rasiowaToTwist y) = _
  apply Twist.ext
  · rw [Twist.fst_ldiv, fst_twistConucleus,
      snd_twistConucleus_of_cyclic RawRasiowaQuot.isCyclicElement_mk_rinv_one]
    simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, RawRasiowaQuot.mk_wldiv]
    rw [inf_eq_left, le_rdiv_iff, le_ldiv_iff, ← mul_assoc]
    exact (ResiduatedLattice.mul_le_mul_right (mul_ldiv_le _ _) _).trans
      (le_sup_left.trans (rasiowaToTwist y).mul_sup_mul_le)
  · rw [Twist.snd_ldiv, fst_twistConucleus, fst_rasiowaToTwist, snd_rasiowaToTwist,
      snd_rasiowaToTwist, RawRasiowaQuot.mk_eq_mk_iff.mpr (RawRasiowaAlgebra.rtheta_rinv_wldiv x y),
      RawRasiowaQuot.mk_mul]

/-- In `RasiowaAlgebra.toNelsonConucleusAlgebra`, $y / \mathbf{n}(x) = y \drd x$. -/
theorem toRasiowaAlgebra_toNelsonConucleusAlgebra_wrdiv {A : Type*} [RasiowaAlgebra A] (y x : A) :
    @NelsonConucleusAlgebra.wrdiv A RasiowaAlgebra.toNelsonConucleusAlgebra y x =
      RawRasiowaAlgebra.wrdiv y x := by
  let _ : NelsonConucleusAlgebra A := RasiowaAlgebra.toNelsonConucleusAlgebra
  apply rasiowaEmbed_injective
  rw [NelsonConucleusAlgebra.wrdiv_def, NCAHom.map_rdiv, NCAHom.map_conucleus, rasiowaEmbed_apply,
    rasiowaEmbed_apply, rasiowaEmbed_apply]
  change rdiv (rasiowaToTwist y) (twistConucleus _ (rasiowaToTwist x)) = _
  apply Twist.ext
  · rw [Twist.fst_rdiv, fst_twistConucleus,
      snd_twistConucleus_of_cyclic RawRasiowaQuot.isCyclicElement_mk_rinv_one]
    simp only [fst_rasiowaToTwist, snd_rasiowaToTwist, RawRasiowaQuot.mk_wrdiv,
      RawRasiowaQuot.isCyclicElement_mk_rinv_one (RawRasiowaQuot.mk x)]
    rw [inf_eq_left, le_ldiv_iff, le_rdiv_iff, mul_assoc]
    exact (ResiduatedLattice.mul_le_mul_left (rdiv_mul_le _ _) _).trans
      (le_sup_right.trans (rasiowaToTwist y).mul_sup_mul_le)
  · rw [Twist.snd_rdiv, fst_twistConucleus, fst_rasiowaToTwist, snd_rasiowaToTwist,
      snd_rasiowaToTwist, RawRasiowaQuot.mk_eq_mk_iff.mpr (RawRasiowaAlgebra.rtheta_rinv_wrdiv x y),
      RawRasiowaQuot.mk_mul]

/-- Round-trip identity from `RasiowaAlgebra` to `NelsonConucleusAlgebra` and back. -/
theorem toRasiowaAlgebra_toNelsonConucleusAlgebra {A : Type*} (inst : RasiowaAlgebra A) :
    @NelsonConucleusAlgebra.toRasiowaAlgebra A (@RasiowaAlgebra.toNelsonConucleusAlgebra A inst) =
      inst := by
  ext; all_goals try rfl
  case wldiv => rename_i x y; exact @toRasiowaAlgebra_toNelsonConucleusAlgebra_wldiv A inst x y
  case wrdiv => rename_i x y; exact @toRasiowaAlgebra_toNelsonConucleusAlgebra_wrdiv A inst x y

/-- Mutual term equivalence between `RasiowaAlgebra A` and `NelsonConucleusAlgebra A`. -/
def rasiowaAlgebraEquivNelsonConucleusAlgebra (A : Type*) :
    RasiowaAlgebra A ≃ NelsonConucleusAlgebra A where
  toFun inst := @RasiowaAlgebra.toNelsonConucleusAlgebra A inst
  invFun inst := @NelsonConucleusAlgebra.toRasiowaAlgebra A inst
  left_inv := toRasiowaAlgebra_toNelsonConucleusAlgebra
  right_inv := toNelsonConucleusAlgebra_toRasiowaAlgebra

end Papers.arxiv_2107_14198
