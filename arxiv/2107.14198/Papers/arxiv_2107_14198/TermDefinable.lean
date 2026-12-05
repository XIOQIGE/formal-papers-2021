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

import Mathlib.Order.Zorn

/-!
# Algebras with a Term-Definable Nelson Conucleus

This module formalizes Section 4 of Manuela Busaniche, Nikolaos Galatos, and Miguel Andrés Marcos,
*Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`):

1. **Non-term-definability (`\label{notaterm}`)**: the five-element chain
   $\mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$ forms an involutive residuated lattice
   subalgebra of $\mathbf{Tw}(\mathbf{\L}_3, 0)$ while $\mathbf{n}_{\mathrm{Tw}}(a, 0) = (a, a)$
   escapes it, proving via `IRLTerm` that $\mathbf{n}_{\mathrm{Tw}}$ is not unary-term-definable.
2. **Defining terms, $3$-potency, and Kalman lattices (`\label{lem:integralcase}`,
   `\label{lem:3potency}`, `\label{Kalmanconucleus}`)**: universal bound
   $(x \sqcap 1)^2 \le \mathbf{n}(x)$, integral-image cases $\mathbf{n}(x) = x \sqcap 1$ and
   $\mathbf{n}(x) = (x \sqcap 1)^2$, $3$-potency $x^3 = x^2$, and characterization of Kalman
   residuated lattices inside $\mathcal{NCA}$.
3. **Nelson-type algebras $\mathcal{NT}$ (`\label{Nelsoncases}`)**: Brouwerian conucleus image,
   commutativity, and distributivity when $\mathbf{n}(x)^2 = \mathbf{n}(x) \le 1$; equivalence of
   `NelsonTypeAlgebra` with idempotent integral-image `NelsonConucleusAlgebra`; mutual term
   equivalences with `NelsonResiduatedLattice` (deriving lattice distributivity) and `NPcLattice`;
   and the separating model $\mathbf{Tw}(\mathbf{G}_3, a)$.
4. **The join variety $\mathcal{NT}_0$**: `NT0Algebra` axiomatized by
   $1 \le {\sim}1 \sqcup ({\sim}1 \backslash x)$, subdirectly irreducible dichotomy into integral
   or odd algebras, and Birkhoff subdirect representation of $\mathcal{NT}_0$.

## Main declarations

- `Papers.arxiv_2107_14198.WajsbergChain`, `Papers.arxiv_2107_14198.IRLTerm`,
  `Papers.arxiv_2107_14198.not_exists_irlTerm_twistConucleus_wajsbergThree`,
  `Papers.arxiv_2107_14198.integral_conucleus_cases`,
  `Papers.arxiv_2107_14198.pow_three_eq_sq_of_conucleus_sq`,
  `Papers.arxiv_2107_14198.KalmanResiduatedLattice.toNelsonConucleusAlgebra`,
  `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.toKalmanResiduatedLattice`,
  `Papers.arxiv_2107_14198.NelsonTypeAlgebra`,
  `Papers.arxiv_2107_14198.NelsonTypeAlgebra.toNelsonConucleusAlgebra`,
  `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.toNelsonTypeAlgebra`,
  `Papers.arxiv_2107_14198.nelsonResiduatedLatticeEquivIntegralNT`,
  `Papers.arxiv_2107_14198.npcLatticeEquivOddNT`,
  `Papers.arxiv_2107_14198.twistGodelMidNelsonTypeAlgebra`,
  `Papers.arxiv_2107_14198.NT0Algebra`,
  `Papers.arxiv_2107_14198.nt0Algebra_isIntegral_or_isOdd_of_bot_meetIrred`,
  `Papers.arxiv_2107_14198.nt0Algebra_subdirect_representation`,
  `Papers.arxiv_2107_14198.irlTerm_eq_in_nt0_iff_integral_and_odd`.

## Source correspondence

From `main.tex` (`arXiv:2107.14198v1`):

- Section 4, Example 25 (`main.tex:1808-1876`), Section 4.1, Lemmas 26–27 (`main.tex:1882-1929`),
  and Section 4.2, Lemmas 28–29, Theorem 30, and Lemmas 31–32 (`main.tex:1936-2025`).
-/

public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice

/-! ### 1. Non-Term-Definability Example (`\label{notaterm}`) -/

/-- The five-element subset $\mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$ of
`Twist WajsbergThree .zero` consisting of `(0, 1)`, `(0, a)`, `(0, 0)`, `(a, 0)`, and `(1, 0)`. -/
def wajsbergChainSet : Set (Twist WajsbergThree .zero) := {p | p ≠ ⟨.mid, .mid, by decide⟩}

lemma wajsbergChainSet_def :
    wajsbergChainSet = {p : Twist WajsbergThree .zero | p ≠ ⟨.mid, .mid, by decide⟩} := by rfl

@[simp, grind =] lemma mem_wajsbergChainSet_iff {p : Twist WajsbergThree .zero} :
    p ∈ wajsbergChainSet ↔ p ≠ ⟨.mid, .mid, by decide⟩ := by rfl

/-- Decidable membership in `wajsbergChainSet`. -/
instance instDecidablePredWajsbergChainSet : DecidablePred (· ∈ wajsbergChainSet) :=
  fun p ↦ decidable_of_iff (¬ (p.fst = .mid ∧ p.snd = .mid))
    ⟨fun h ↦ mem_wajsbergChainSet_iff.mpr fun hp ↦
        h ⟨congrArg Twist.fst hp, congrArg Twist.snd hp⟩,
     fun h ⟨h1, h2⟩ ↦ mem_wajsbergChainSet_iff.mp h (Twist.ext h1 h2)⟩

private lemma twist_wajsbergZero_ne_iff (p : Twist WajsbergThree .zero) :
    p ∈ wajsbergChainSet ↔ ¬ (p.fst = .mid ∧ p.snd = .mid) :=
  ⟨fun h ⟨h1, h2⟩ ↦ h (Twist.ext h1 h2),
   fun h hp ↦ h ⟨congrArg Twist.fst hp, congrArg Twist.snd hp⟩⟩

/-- The five-element chain carrier $\mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$. -/
abbrev WajsbergChain : Type := {p : Twist WajsbergThree .zero // p ∈ wajsbergChainSet}

namespace WajsbergChain

/-- Explicit five-element `Fintype` enumeration of `WajsbergChain` matching Figure 4. -/
instance instFintype : Fintype WajsbergChain :=
  Fintype.ofEquiv
    {ab : WajsbergThree × WajsbergThree //
      ab.1 * ab.2 ⊔ ab.2 * ab.1 ≤ .zero ∧ ¬ (ab.1 = .mid ∧ ab.2 = .mid)}
    { toFun := fun ab ↦ ⟨⟨ab.1.1, ab.1.2, ab.2.1⟩,
        mem_wajsbergChainSet_iff.mpr fun h ↦
          ab.2.2 ⟨congrArg Twist.fst h, congrArg Twist.snd h⟩⟩
      invFun := fun p ↦ ⟨(p.1.fst, p.1.snd), p.1.mul_sup_mul_le,
        fun ⟨h1, h2⟩ ↦ mem_wajsbergChainSet_iff.mp p.2 (Twist.ext h1 h2)⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Subtype.ext (Twist.ext rfl rfl) }

/-- `WajsbergChain` has cardinality $5$. -/
theorem card_eq : Fintype.card WajsbergChain = 5 :=
  (Fintype.card_congr
    { toFun := fun p ↦ (⟨(p.1.fst, p.1.snd), p.1.mul_sup_mul_le,
        fun ⟨h1, h2⟩ ↦ p.2 (Twist.ext h1 h2)⟩ :
        {ab : WajsbergThree × WajsbergThree //
          ab.1 * ab.2 ⊔ ab.2 * ab.1 ≤ .zero ∧ ¬ (ab.1 = .mid ∧ ab.2 = .mid)})
      invFun := fun ab ↦ ⟨⟨ab.1.1, ab.1.2, ab.2.1⟩,
        fun h ↦ ab.2.2 ⟨congrArg Twist.fst h, congrArg Twist.snd h⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Twist.ext rfl rfl)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl) }).trans (by decide)

theorem one_mem : (1 : Twist WajsbergThree .zero) ∈ wajsbergChainSet := fun h ↦
  absurd ((Twist.fst_one (L := WajsbergThree) (i := .zero)).symm.trans (congrArg Twist.fst h))
    (by decide)

section Closure
variable {x y : Twist WajsbergThree .zero}
theorem sup_mem (hx : x ∈ wajsbergChainSet) (hy : y ∈ wajsbergChainSet) :
    x ⊔ y ∈ wajsbergChainSet := by
  rw [twist_wajsbergZero_ne_iff] at hx hy ⊢
  rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
  simp only [Twist.fst_sup, Twist.snd_sup] at hx hy ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
theorem inf_mem (hx : x ∈ wajsbergChainSet) (hy : y ∈ wajsbergChainSet) :
    x ⊓ y ∈ wajsbergChainSet := by
  rw [twist_wajsbergZero_ne_iff] at hx hy ⊢
  rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
  simp only [Twist.fst_inf, Twist.snd_inf] at hx hy ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
theorem mul_mem (hx : x ∈ wajsbergChainSet) (hy : y ∈ wajsbergChainSet) :
    x * y ∈ wajsbergChainSet := by
  rw [twist_wajsbergZero_ne_iff] at hx hy ⊢
  rcases x with ⟨a, b, hab⟩; rcases y with ⟨c, d, hcd⟩
  simp only [Twist.fst_mul, Twist.snd_mul, CommResiduatedLattice.ldiv_eq_himp,
    CommResiduatedLattice.rdiv_eq_himp] at hx hy ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide
theorem inv_mem (hx : x ∈ wajsbergChainSet) :
    InvolutiveResiduatedLattice.inv x ∈ wajsbergChainSet := by
  rw [twist_wajsbergZero_ne_iff] at hx ⊢
  rcases x with ⟨a, b, hab⟩
  simp only [Twist.fst_inv, Twist.snd_inv] at hx ⊢
  cases a <;> cases b <;> revert hab hx <;> decide
theorem ldiv_mem (hx : x ∈ wajsbergChainSet) (hy : y ∈ wajsbergChainSet) :
    ldiv x y ∈ wajsbergChainSet :=
  (InvolutiveResiduatedLattice.ldiv_eq_inv_mul x y).symm ▸ inv_mem (mul_mem (inv_mem hy) hx)
theorem rdiv_mem (hx : x ∈ wajsbergChainSet) (hy : y ∈ wajsbergChainSet) :
    rdiv y x ∈ wajsbergChainSet :=
  (InvolutiveResiduatedLattice.rdiv_eq_inv_mul x y).symm ▸ inv_mem (mul_mem hx (inv_mem hy))
end Closure

/-- Induced `InvolutiveResiduatedLattice` subalgebra structure on `WajsbergChain`. -/
instance instInvolutiveResiduatedLattice : InvolutiveResiduatedLattice WajsbergChain :=
  { le := fun x y ↦ x.1 ≤ y.1, lt := fun x y ↦ x.1 < y.1
    le_refl := fun x ↦ le_refl x.1, le_trans := fun _ _ _ ↦ le_trans
    lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
    le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)
    sup := fun x y ↦ ⟨x.1 ⊔ y.1, sup_mem x.2 y.2⟩, sup_le := fun _ _ _ ↦ sup_le
    le_sup_left := fun _ _ ↦ le_sup_left, le_sup_right := fun _ _ ↦ le_sup_right
    inf := fun x y ↦ ⟨x.1 ⊓ y.1, inf_mem x.2 y.2⟩, le_inf := fun _ _ _ ↦ le_inf
    inf_le_left := fun _ _ ↦ inf_le_left, inf_le_right := fun _ _ ↦ inf_le_right
    mul := fun x y ↦ ⟨x.1 * y.1, mul_mem x.2 y.2⟩, one := ⟨1, one_mem⟩
    mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
    one_mul := fun x ↦ Subtype.ext (one_mul x.1), mul_one := fun x ↦ Subtype.ext (mul_one x.1)
    ldiv := fun x y ↦ ⟨ldiv x.1 y.1, ldiv_mem x.2 y.2⟩
    rdiv := fun y x ↦ ⟨rdiv y.1 x.1, rdiv_mem x.2 y.2⟩
    mul_le_iff_le_rdiv := fun x y z ↦ ResiduatedLattice.mul_le_iff_le_rdiv x.1 y.1 z.1
    mul_le_iff_le_ldiv := fun x y z ↦ ResiduatedLattice.mul_le_iff_le_ldiv x.1 y.1 z.1
    inv := fun x ↦ ⟨InvolutiveResiduatedLattice.inv x.1, inv_mem x.2⟩
    inv_inv := fun x ↦ Subtype.ext (InvolutiveResiduatedLattice.inv_inv x.1)
    ldiv_inv_eq_rdiv_inv := fun _ _ ↦
      Subtype.ext (InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv _ _) }

/-- `WajsbergChain` is linearly ordered (`(0, 1) < (0, a) < (0, 0) < (a, 0) < (1, 0)`). -/
theorem le_total (x y : WajsbergChain) : x ≤ y ∨ y ≤ x := by
  rcases x with ⟨⟨a, b, hab⟩, hx⟩; rcases y with ⟨⟨c, d, hcd⟩, hy⟩
  rw [twist_wajsbergZero_ne_iff] at hx hy
  change (⟨a, b, hab⟩ : Twist WajsbergThree .zero) ≤ ⟨c, d, hcd⟩ ∨
    (⟨c, d, hcd⟩ : Twist WajsbergThree .zero) ≤ ⟨a, b, hab⟩
  rw [Twist.le_iff, Twist.le_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> revert hab hcd hx hy <;> decide

end WajsbergChain

/-- Cardinality of the five-element subalgebra `WajsbergChain`. -/
theorem card_wajsbergChain : Fintype.card WajsbergChain = 5 := WajsbergChain.card_eq

/-- Canonical injective `InvolutiveResiduatedLatticeHom` embedding `WajsbergChain` into
`Twist WajsbergThree .zero` as an $\mathbf{n}_{\mathrm{Tw}}$-free subalgebra. -/
def wajsbergChainInclusion :
    InvolutiveResiduatedLatticeHom WajsbergChain (Twist WajsbergThree .zero) :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
   fun _ ↦ rfl⟩

@[simp, grind =] lemma wajsbergChainInclusion_apply (x : WajsbergChain) :
    wajsbergChainInclusion x = x.1 := by rfl

theorem wajsbergChainInclusion_injective : Function.Injective wajsbergChainInclusion :=
  fun _ _ h ↦ Subtype.ext h

/-- The element $(a, 0) \in \mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$ maps under
$\mathbf{n}_{\mathrm{Tw}}$ to $(a, a) \notin \mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$. -/
theorem twistConucleus_mid_zero_not_mem_wajsbergChainSet :
    (⟨.mid, .zero, by decide⟩ : Twist WajsbergThree .zero) ∈ wajsbergChainSet ∧
      twistConucleus WajsbergThree.zero (⟨.mid, .zero, by decide⟩ : Twist WajsbergThree .zero) =
        (⟨WajsbergThree.mid, WajsbergThree.mid, by decide⟩ : Twist WajsbergThree .zero) ∧
      twistConucleus WajsbergThree.zero (⟨.mid, .zero, by decide⟩ : Twist WajsbergThree .zero) ∉
        wajsbergChainSet := by
  have hmid : twistConucleus WajsbergThree.zero
      (⟨.mid, .zero, by decide⟩ : Twist WajsbergThree .zero) =
      (⟨WajsbergThree.mid, WajsbergThree.mid, by decide⟩ : Twist WajsbergThree .zero) := by
    apply Twist.ext <;> simp [snd_twistConucleus]
  exact ⟨fun h ↦ absurd (congrArg Twist.snd h) (by decide), hmid,
    by rw [hmid]; exact fun h ↦ h (Twist.ext rfl rfl)⟩

/-- First-order algebraic terms in the signature $(\sqcup, \sqcap, \cdot, 1, \backslash, /, {\sim})$
of involutive residuated lattices. -/
inductive IRLTerm (α : Type*) : Type _
  | var : α → IRLTerm α
  | one : IRLTerm α
  | sup : IRLTerm α → IRLTerm α → IRLTerm α
  | inf : IRLTerm α → IRLTerm α → IRLTerm α
  | mul : IRLTerm α → IRLTerm α → IRLTerm α
  | ldiv : IRLTerm α → IRLTerm α → IRLTerm α
  | rdiv : IRLTerm α → IRLTerm α → IRLTerm α
  | inv : IRLTerm α → IRLTerm α

namespace IRLTerm

section Eval
variable {α A : Type*} [InvolutiveResiduatedLattice A] (v : α → A)

/-- Evaluate an `IRLTerm α` in an involutive residuated lattice `A` under valuation `v : α → A`. -/
def eval : IRLTerm α → A
  | .var i => v i
  | .one => 1
  | .sup t₁ t₂ => eval t₁ ⊔ eval t₂
  | .inf t₁ t₂ => eval t₁ ⊓ eval t₂
  | .mul t₁ t₂ => eval t₁ * eval t₂
  | .ldiv t₁ t₂ => ResiduatedLatticeOps.ldiv (eval t₁) (eval t₂)
  | .rdiv t₁ t₂ => ResiduatedLatticeOps.rdiv (eval t₁) (eval t₂)
  | .inv t => InvolutiveResiduatedLattice.inv (eval t)

@[simp, grind =] lemma eval_var (i : α) : (IRLTerm.var i).eval v = v i := by rfl
@[simp, grind =] lemma eval_one : (IRLTerm.one : IRLTerm α).eval v = 1 := by rfl
@[simp, grind =] lemma eval_sup (t₁ t₂ : IRLTerm α) :
    (t₁.sup t₂).eval v = t₁.eval v ⊔ t₂.eval v := by rfl
@[simp, grind =] lemma eval_inf (t₁ t₂ : IRLTerm α) :
    (t₁.inf t₂).eval v = t₁.eval v ⊓ t₂.eval v := by rfl
@[simp, grind =] lemma eval_mul (t₁ t₂ : IRLTerm α) :
    (t₁.mul t₂).eval v = t₁.eval v * t₂.eval v := by rfl
@[simp, grind =] lemma eval_ldiv (t₁ t₂ : IRLTerm α) :
    (t₁.ldiv t₂).eval v = ResiduatedLatticeOps.ldiv (t₁.eval v) (t₂.eval v) := by rfl
@[simp, grind =] lemma eval_rdiv (t₁ t₂ : IRLTerm α) :
    (t₁.rdiv t₂).eval v = ResiduatedLatticeOps.rdiv (t₁.eval v) (t₂.eval v) := by rfl
@[simp, grind =] lemma eval_inv (t : IRLTerm α) :
    (t.inv).eval v = InvolutiveResiduatedLattice.inv (t.eval v) := by rfl

end Eval

/-- Homomorphisms of involutive residuated lattices commute with evaluation of `IRLTerm`. -/
theorem map_eval {α A B : Type*} [InvolutiveResiduatedLattice A] [InvolutiveResiduatedLattice B]
    (f : InvolutiveResiduatedLatticeHom A B) (v : α → A) :
    ∀ t : IRLTerm α, f (t.eval v) = t.eval (f ∘ v)
  | .var _ => rfl
  | .one => f.map_one
  | .sup t₁ t₂ => by rw [eval_sup, f.map_sup, map_eval f v t₁, map_eval f v t₂, eval_sup]
  | .inf t₁ t₂ => by rw [eval_inf, f.map_inf, map_eval f v t₁, map_eval f v t₂, eval_inf]
  | .mul t₁ t₂ => by rw [eval_mul, f.map_mul, map_eval f v t₁, map_eval f v t₂, eval_mul]
  | .ldiv t₁ t₂ => by rw [eval_ldiv, f.map_ldiv, map_eval f v t₁, map_eval f v t₂, eval_ldiv]
  | .rdiv t₁ t₂ => by rw [eval_rdiv, f.map_rdiv, map_eval f v t₁, map_eval f v t₂, eval_rdiv]
  | .inv t => by rw [eval_inv, f.map_inv, map_eval f v t, eval_inv]

end IRLTerm

/-- Example (`\label{notaterm}`, `main.tex:1808-1876`): the natural Nelson conucleus
$\mathbf{n}_{\mathrm{Tw}}$ on $\mathbf{Tw}(\mathbf{\L}_3, 0)$ is not definable by any unary term
in the language of involutive residuated lattices. -/
theorem not_exists_irlTerm_twistConucleus_wajsbergThree :
    ¬ ∃ t : IRLTerm Unit, ∀ x : Twist WajsbergThree .zero,
      t.eval (fun _ ↦ x) = twistConucleus WajsbergThree.zero x := by
  rintro ⟨t, ht⟩
  let x₀ : WajsbergChain :=
    ⟨⟨.mid, .zero, by decide⟩, twistConucleus_mid_zero_not_mem_wajsbergChainSet.1⟩
  have heval : (t.eval (fun _ ↦ x₀)).1 = twistConucleus WajsbergThree.zero x₀.1 := by
    calc (t.eval (fun _ ↦ x₀)).1 = wajsbergChainInclusion (t.eval (fun _ ↦ x₀)) := rfl
      _ = t.eval (fun _ ↦ x₀.1) := IRLTerm.map_eval wajsbergChainInclusion (fun _ ↦ x₀) t
      _ = twistConucleus WajsbergThree.zero x₀.1 := ht x₀.1
  exact twistConucleus_mid_zero_not_mem_wajsbergChainSet.2.2 (heval ▸ (t.eval (fun _ ↦ x₀)).2)

/-! ### 2. Defining Terms, $3$-Potency, and Kalman Residuated Lattices -/

/-- For any Nelson conucleus $\mathbf{n}$ on a residuated lattice $A$,
$(x \sqcap 1)^2 \le \mathbf{n}(x)$. -/
theorem IsNelsonConucleus.sq_inf_one_le {A : Type*} [ResiduatedLattice A] {n : A → A}
    (hn : IsNelsonConucleus n) (x : A) : (x ⊓ 1) ^ 2 ≤ n x := by
  rw [sq, hn.mul_eq_sup (x ⊓ 1) (x ⊓ 1)]
  exact sup_le
    ((ResiduatedLattice.mul_le_mul (hn.monotone inf_le_left) inf_le_right).trans_eq (mul_one _))
    ((ResiduatedLattice.mul_le_mul inf_le_right (hn.monotone inf_le_left)).trans_eq (one_mul _))

/-- In any `NelsonConucleusAlgebra`, $(x \sqcap 1)^2 \le \mathbf{n}(x)$ holds universally
(`\label{lem:integralcase}`). -/
theorem sq_inf_one_le_conucleus {A : Type*} [NelsonConucleusAlgebra A] (x : A) :
    (x ⊓ 1) ^ 2 ≤ NelsonConucleusAlgebra.conucleus x :=
  NelsonConucleusAlgebra.isNelsonConucleus.sq_inf_one_le x

/-- In a `NelsonConucleusAlgebra` satisfying $\mathbf{n}(x) \le 1$ for all $x$, the dualizing
constant satisfies ${\sim}1 \le 1$ (`main.tex:1898`). -/
theorem inv_one_le_one_of_conucleus_le_one {A : Type*} [NelsonConucleusAlgebra A]
    (hcon : ∀ x : A, NelsonConucleusAlgebra.conucleus x ≤ 1) :
    InvolutiveResiduatedLattice.inv (1 : A) ≤ 1 := by
  rw [← one_le_ldiv_iff, NelsonConucleusAlgebra.isNelsonConucleus.ldiv_eq_inf_rdiv]
  refine le_inf (one_le_ldiv_iff.mpr (hcon _)) ?_
  rw [InvolutiveResiduatedLattice.inv_inv]; exact one_le_rdiv_iff.mpr (hcon _)

/-- Lemma (`\label{lem:integralcase}`, `main.tex:1882-1905`): in any `NelsonConucleusAlgebra`
whose conucleus satisfies $\mathbf{n}(x) \le 1$ for all $x \in A$:
(1) $(x \sqcap 1)^2 \le \mathbf{n}(x) \le x \sqcap 1$;
(2) if $1 \le {\sim}1$, then $A$ is odd (${\sim}1 = 1$) and $\mathbf{n}(x) = x \sqcap 1$;
(3) if $\mathbf{n}(x)^2 = \mathbf{n}(x)$ for all $x$, then $\mathbf{n}(x) = (x \sqcap 1)^2$. -/
theorem integral_conucleus_cases {A : Type*} [NelsonConucleusAlgebra A]
    (hcon : ∀ x : A, NelsonConucleusAlgebra.conucleus x ≤ 1) :
    (∀ x : A, (x ⊓ 1) ^ 2 ≤ NelsonConucleusAlgebra.conucleus x ∧
      NelsonConucleusAlgebra.conucleus x ≤ x ⊓ 1) ∧
    (1 ≤ InvolutiveResiduatedLattice.inv (1 : A) →
      InvolutiveResiduatedLattice.IsOdd A ∧
        ∀ x : A, NelsonConucleusAlgebra.conucleus x = x ⊓ 1) ∧
    ((∀ x : A, NelsonConucleusAlgebra.conucleus x ^ 2 = NelsonConucleusAlgebra.conucleus x) →
      ∀ x : A, NelsonConucleusAlgebra.conucleus x = (x ⊓ 1) ^ 2) := by
  have hb : ∀ x : A, (x ⊓ 1) ^ 2 ≤ NelsonConucleusAlgebra.conucleus x ∧
      NelsonConucleusAlgebra.conucleus x ≤ x ⊓ 1 :=
    fun x ↦ ⟨sq_inf_one_le_conucleus x, le_inf (NelsonConucleusAlgebra.conucleus_le x) (hcon x)⟩
  refine ⟨hb, fun hone ↦ ?_, fun hsq x ↦ le_antisymm ?_ (hb x).1⟩
  · have hodd : InvolutiveResiduatedLattice.inv (1 : A) = 1 :=
      le_antisymm (inv_one_le_one_of_conucleus_le_one hcon) hone
    refine ⟨hodd, fun x ↦ le_antisymm (hb x).2 ?_⟩
    rw [← one_le_ldiv_iff, NelsonConucleusAlgebra.isNelsonConucleus.ldiv_eq_inf_rdiv]
    refine le_inf (one_le_ldiv_iff.mpr (NelsonConucleusAlgebra.conucleus_mono inf_le_left))
      (one_le_rdiv_iff.mpr ?_)
    calc NelsonConucleusAlgebra.conucleus
          (InvolutiveResiduatedLattice.inv (NelsonConucleusAlgebra.conucleus x))
        ≤ 1 := hcon _
      _ ≤ InvolutiveResiduatedLattice.inv x ⊔ InvolutiveResiduatedLattice.inv 1 :=
          hodd.symm.trans_le le_sup_right
      _ = InvolutiveResiduatedLattice.inv (x ⊓ 1) := (InvolutiveResiduatedLattice.inv_inf x 1).symm
  · rw [← hsq x, sq, sq]; exact ResiduatedLattice.mul_le_mul (hb x).2 (hb x).2

/-- Observation (`\label{lem:3potency}`, `main.tex:1908-1910`): if $A \in \mathcal{NCA}$ is
commutative and satisfies $\mathbf{n}(x)^2 = \mathbf{n}(x)$ (without assuming
$\mathbf{n}(x) \le 1$), then $A$ is $3$-potent ($x^3 = x^2$). -/
theorem pow_three_eq_sq_of_conucleus_sq {A : Type*} [NelsonConucleusAlgebra A] (hcomm : IsComm A)
    (hsq : ∀ x : A, NelsonConucleusAlgebra.conucleus x ^ 2 = NelsonConucleusAlgebra.conucleus x)
    (x : A) : x ^ 3 = x ^ 2 := by
  have hx2 : x ^ 2 = NelsonConucleusAlgebra.conucleus x * x := by
    rw [sq, NelsonConucleusAlgebra.mul_eq_conucleus_sup x x,
      hcomm x (NelsonConucleusAlgebra.conucleus x), sup_idem]
  calc x ^ 3 = (NelsonConucleusAlgebra.conucleus x * x) * x := by rw [pow_succ x 2, hx2]
    _ = (NelsonConucleusAlgebra.conucleus x * NelsonConucleusAlgebra.conucleus x) * x := by
        rw [mul_assoc, ← sq, hx2, mul_assoc]
    _ = x ^ 2 := by rw [← sq, hsq x, ← hx2]

/-- Iterated potency consequence of `pow_three_eq_sq_of_conucleus_sq`: $x^n = x^2$ for $n \ge 2$. -/
theorem pow_eq_sq_of_conucleus_sq {A : Type*} [NelsonConucleusAlgebra A] (hcomm : IsComm A)
    (hsq : ∀ x : A, NelsonConucleusAlgebra.conucleus x ^ 2 = NelsonConucleusAlgebra.conucleus x)
    (x : A) : ∀ {n : ℕ}, 2 ≤ n → x ^ n = x ^ 2
  | 0, hn | 1, hn => absurd hn (by decide)
  | 2, _ => rfl
  | n + 3, _ => by
    rw [pow_succ x (n + 2), pow_eq_sq_of_conucleus_sq hcomm hsq x (by omega), ← pow_succ x 2,
      pow_three_eq_sq_of_conucleus_sq hcomm hsq x]

/-- Forward part of Lemma `\label{Kalmanconucleus}` (`main.tex:1916-1921`): on any
`KalmanResiduatedLattice`, the term function $\mathbf{n}(x) = x \sqcap 1$ is a Nelson conucleus. -/
theorem KalmanResiduatedLattice.isNelsonConucleus_inf_one {A : Type*} [KalmanResiduatedLattice A] :
    IsNelsonConucleus (fun x : A ↦ x ⊓ 1) := by
  let instIRL : InvolutiveResiduatedLattice A :=
    InvolutiveResiduatedLattice.ofCommOdd KalmanResiduatedLattice.himp_one_himp_one
  have hcon : IsConucleus (fun x : A ↦ x ⊓ 1) :=
    ⟨⟨fun _ _ h ↦ inf_le_inf_right 1 h, fun x ↦ by dsimp only; rw [inf_assoc, inf_idem],
      fun _ ↦ inf_le_left⟩,
     fun x y ↦ (KalmanResiduatedLattice.mul_inf_one x y).symm.le, inf_idem 1⟩
  have hsup : ∀ x y : A, (x ⊔ y) ⊓ 1 = (x ⊓ 1) ⊔ (y ⊓ 1) :=
    fun x y ↦ by simpa only [inf_comm] using KalmanResiduatedLattice.one_inf_sup x y
  refine (isNelsonConucleus_iff_mul_eq hcon.isWeakUnitalConucleus hsup
    KalmanResiduatedLattice.mul_inf_one).mpr
    ((@mul_eq_conucleus_sup_iff_ldiv A instIRL _).mpr fun x y ↦ ?_)
  simpa only [CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.rdiv_eq_himp,
    InvolutiveResiduatedLattice.inv_ofCommOdd] using
    (KalmanResiduatedLattice.kalman_himp_inv x y).symm

/-- Every `KalmanResiduatedLattice` canonically forms a `NelsonConucleusAlgebra` with
${\sim}x = x \to 1$ and $\mathbf{n}(x) = x \sqcap 1$ (`\label{Kalmanconucleus}`). -/
@[expose, instance_reducible]
def KalmanResiduatedLattice.toNelsonConucleusAlgebra {A : Type*} [KalmanResiduatedLattice A] :
    NelsonConucleusAlgebra A :=
  { InvolutiveResiduatedLattice.ofCommOdd KalmanResiduatedLattice.himp_one_himp_one with
    conucleus x := x ⊓ 1
    isNelsonConucleus := KalmanResiduatedLattice.isNelsonConucleus_inf_one }

@[simp, grind =] lemma KalmanResiduatedLattice.toNelsonConucleusAlgebra_conucleus
    {A : Type*} [KalmanResiduatedLattice A] (x : A) :
    @NelsonConucleusAlgebra.conucleus A KalmanResiduatedLattice.toNelsonConucleusAlgebra x =
      x ⊓ 1 := by rfl

/-- Converse part of Lemma `\label{Kalmanconucleus}` (`main.tex:1922-1929`): any commutative
`NelsonConucleusAlgebra` satisfying $\mathbf{n}(x) \le 1$ and $1 \le {\sim}1$ is a
`KalmanResiduatedLattice`. -/
@[expose, instance_reducible]
def NelsonConucleusAlgebra.toKalmanResiduatedLattice {A : Type*} [inst : NelsonConucleusAlgebra A]
    (hcomm : IsComm A) (hcon_le : ∀ x : A, conucleus x ≤ 1)
    (hone_le : 1 ≤ InvolutiveResiduatedLattice.inv (1 : A)) : KalmanResiduatedLattice A :=
  let hc := (integral_conucleus_cases hcon_le).2.1 hone_le
  { inst.toLattice, inst.toMonoid with
    mul_comm := hcomm
    himp := inst.ldiv
    mul_le_iff_le_himp := inst.mul_le_iff_le_ldiv _ _ _
    himp_one_himp_one := hc.1.ldiv_ldiv_one
    mul_inf_one := fun x y ↦ by rw [← hc.2, conucleus_mul, hc.2, hc.2]
    kalman_himp := fun x y ↦ by
      have h := inst.isNelsonConucleus.ldiv_eq_inf_ldiv_inv x y
      rw [hc.2 x, hc.2 (InvolutiveResiduatedLattice.inv y), InvolutiveResiduatedLattice.inv_inf,
        InvolutiveResiduatedLattice.inv_inv, hc.1] at h
      exact h.symm
    one_inf_sup := fun x y ↦ by simpa only [inf_comm (1 : A), ← hc.2] using conucleus_sup x y
    inf_sup_one := fun x y ↦ by
      refine inst.isNelsonConucleus.eq_of_map_eq_and_map_inv_eq ?_ ?_
      · have hle : (x ⊓ y) ⊓ (1 : A) ≤ (x ⊓ 1) ⊓ 1 :=
          (inf_le_inf_right (1 : A) inf_le_left).trans (le_inf le_rfl inf_le_right)
        rw [hc.2, inf_assoc, inf_eq_right.mpr (le_sup_right : (1 : A) ≤ y ⊔ 1), conucleus_sup,
          hc.2, hc.2, sup_eq_right.mpr hle, inf_assoc, inf_idem]
      · rw [InvolutiveResiduatedLattice.inv_inf, InvolutiveResiduatedLattice.inv_sup, hc.1,
          conucleus_sup, hc.2, hc.2, inf_assoc, inf_idem, ← hc.2, ← hc.2, ← conucleus_sup, hc.2,
          InvolutiveResiduatedLattice.inv_sup, InvolutiveResiduatedLattice.inv_inf,
          InvolutiveResiduatedLattice.inv_inf, hc.1, hc.2, inf_assoc,
          inf_eq_right.mpr (le_sup_right : (1 : A) ≤ InvolutiveResiduatedLattice.inv x ⊔ 1)] }

/-! ### 3. Nelson-Type Algebras ($\mathcal{NT}$) -/

namespace NelsonConucleusAlgebra

/-- When $\mathbf{n}(x) \le 1$ and $\mathbf{n}(x)^2 = \mathbf{n}(x)$, multiplication on the
conucleus image $A_{\mathbf{n}}$ coincides with meet (`main.tex:1942-1947`). -/
theorem image_mul_eq_inf_of_conucleus_sq {A : Type*} [NelsonConucleusAlgebra A]
    (hcon_le : ∀ x : A, conucleus x ≤ 1) (hsq : ∀ x : A, conucleus x ^ 2 = conucleus x)
    (u v : Image A) : u * v = u ⊓ v := by
  ext; change u.1 * v.1 = conucleus (u.1 ⊓ v.1)
  refine le_antisymm ?_ ?_
  · have hle : u.1 * v.1 ≤ u.1 ⊓ v.1 :=
      le_inf ((ResiduatedLattice.mul_le_mul_left (v.2 ▸ hcon_le v.1) u.1).trans_eq (mul_one u.1))
        ((ResiduatedLattice.mul_le_mul_right (u.2 ▸ hcon_le u.1) v.1).trans_eq (one_mul v.1))
    have hfix : conucleus (u.1 * v.1) = u.1 * v.1 := by rw [conucleus_mul, u.2, v.2]
    exact hfix ▸ conucleus_mono hle
  · calc conucleus (u.1 ⊓ v.1) = conucleus (u.1 ⊓ v.1) * conucleus (u.1 ⊓ v.1) := by
          rw [← sq, hsq]
      _ ≤ conucleus u.1 * conucleus v.1 :=
          ResiduatedLattice.mul_le_mul (conucleus_mono inf_le_left) (conucleus_mono inf_le_right)
      _ = u.1 * v.1 := by rw [u.2, v.2]

/-- Brouwerian algebra (`GeneralizedHeytingAlgebra`) structure on $A_{\mathbf{n}}$ when
$\mathbf{n}(x) \le 1$ and $\mathbf{n}(x)^2 = \mathbf{n}(x)$ (`main.tex:1942`). -/
@[expose, instance_reducible]
def imageGeneralizedHeytingAlgebra {A : Type*} [NelsonConucleusAlgebra A]
    (hcon_le : ∀ x : A, conucleus x ≤ 1) (hsq : ∀ x : A, conucleus x ^ 2 = conucleus x) :
    GeneralizedHeytingAlgebra (Image A) :=
  ResiduatedLattice.toGeneralizedHeytingAlgebra (image_mul_eq_inf_of_conucleus_sq hcon_le hsq)

/-- Motivating Lemma (`main.tex:1936-1949`): if $A \in \mathcal{NCA}$ satisfies
$\mathbf{n}(x) \le 1$ and $\mathbf{n}(x)^2 = \mathbf{n}(x)$, then $\mathbf{n}(x) = (x \sqcap 1)^2$,
`(N1)` and `(N2)` hold, and $A$ is commutative, distributive, and satisfies
$((x \sqcup y) \sqcap 1)^2 = (x \sqcap 1)^2 \sqcup (y \sqcap 1)^2$. -/
theorem isComm_and_isDistrib_of_conucleus_sq {A : Type*} [NelsonConucleusAlgebra A]
    (hcon_le : ∀ x : A, conucleus x ≤ 1) (hsq : ∀ x : A, conucleus x ^ 2 = conucleus x) :
    (∀ x : A, conucleus x = (x ⊓ 1) ^ 2) ∧
      (∀ x y : A, x * y = (x ⊓ 1) ^ 2 * y ⊔ x * (y ⊓ 1) ^ 2) ∧
      (∀ x y : A, (x * y ⊓ 1) ^ 2 = (x ⊓ 1) ^ 2 * (y ⊓ 1) ^ 2) ∧
      IsComm A ∧ IsDistrib A ∧
      (∀ x y : A, ((x ⊔ y) ⊓ 1) ^ 2 = (x ⊓ 1) ^ 2 ⊔ (y ⊓ 1) ^ 2) := by
  have hcon : ∀ x : A, conucleus x = (x ⊓ 1) ^ 2 := (integral_conucleus_cases hcon_le).2.2 hsq
  have hcomm_img : IsComm (Image A) :=
    ResiduatedLattice.isComm_of_mul_eq_inf (image_mul_eq_inf_of_conucleus_sq hcon_le hsq)
  let instDImg : DistribLattice (Image A) :=
    (imageGeneralizedHeytingAlgebra hcon_le hsq).toDistribLattice
  let π : A → Image A := fun a ↦ ⟨conucleus a, conucleus_idem a⟩
  have hπ_sup : ∀ a b : A, π (a ⊔ b) = π a ⊔ π b := fun a b ↦ Subtype.ext (conucleus_sup a b)
  have hπ_inf : ∀ a b : A, π (a ⊓ b) = π a ⊓ π b := fun a b ↦ Subtype.ext (conucleus_inf a b)
  have hcomm : IsComm A := fun x y ↦ by
    refine isNelsonConucleus.eq_of_map_eq_and_map_inv_eq
      ((conucleus_mul x y).trans ((congrArg Subtype.val (hcomm_img (π x) (π y))).trans
        (conucleus_mul y x).symm)) ?_
    have hinv_mul : ∀ a b : A, π (InvolutiveResiduatedLattice.inv (a * b)) =
        ldiv (π b) (π (InvolutiveResiduatedLattice.inv a)) ⊓
          rdiv (π (InvolutiveResiduatedLattice.inv b)) (π a) := fun a b ↦ by
      rw [InvolutiveResiduatedLattice.mul_eq_inv_ldiv a b, InvolutiveResiduatedLattice.inv_inv,
        isNelsonConucleus.ldiv_eq_inf_rdiv, InvolutiveResiduatedLattice.inv_inv, hπ_inf]
      exact congrArg₂ (· ⊓ ·)
        (Subtype.ext (conucleus_ldiv_left b (InvolutiveResiduatedLattice.inv a)))
        (Subtype.ext (conucleus_rdiv_right (InvolutiveResiduatedLattice.inv b) a))
    change (π (InvolutiveResiduatedLattice.inv (x * y))).1 =
      (π (InvolutiveResiduatedLattice.inv (y * x))).1
    refine congrArg Subtype.val ?_
    rw [hinv_mul x y, hinv_mul y x, ← hcomm_img.ldiv_eq_rdiv, ← hcomm_img.ldiv_eq_rdiv, inf_comm]
  have hdist : IsDistrib A := ⟨fun x y z ↦
    (isNelsonConucleus.le_iff_map_le_and_map_inv_le).mpr ⟨by
      change (π ((x ⊔ y) ⊓ (x ⊔ z))).1 ≤ (π (x ⊔ (y ⊓ z))).1
      rw [hπ_inf, hπ_sup, hπ_sup, hπ_sup, hπ_inf]
      exact (@sup_inf_left (Image A) instDImg (π x) (π y) (π z)).symm.le, by
      change (π (InvolutiveResiduatedLattice.inv (x ⊔ (y ⊓ z)))).1 ≤
        (π (InvolutiveResiduatedLattice.inv ((x ⊔ y) ⊓ (x ⊔ z)))).1
      rw [InvolutiveResiduatedLattice.inv_sup, InvolutiveResiduatedLattice.inv_inf,
        InvolutiveResiduatedLattice.inv_inf, InvolutiveResiduatedLattice.inv_sup,
        InvolutiveResiduatedLattice.inv_sup, hπ_inf, hπ_sup, hπ_sup, hπ_inf, hπ_inf]
      exact (@inf_sup_left (Image A) instDImg (π (InvolutiveResiduatedLattice.inv x))
        (π (InvolutiveResiduatedLattice.inv y)) (π (InvolutiveResiduatedLattice.inv z))).le⟩⟩
  exact ⟨hcon, fun x y ↦ by simpa only [hcon] using mul_eq_conucleus_sup x y,
    fun x y ↦ by simpa only [hcon] using conucleus_mul x y, hcomm, hdist,
    fun x y ↦ by simpa only [hcon] using conucleus_sup x y⟩

end NelsonConucleusAlgebra

/-- The variety $\mathcal{NT}$ of **Nelson-type algebras** (`main.tex:1953-1959`): commutative,
distributive, involutive residuated lattices satisfying `(N1)`
$x \cdot y = (x \sqcap 1)^2 \cdot y \sqcup x \cdot (y \sqcap 1)^2$ and `(N2)`
$(x \cdot y \sqcap 1)^2 = (x \sqcap 1)^2 \cdot (y \sqcap 1)^2$. -/
@[ext]
class NelsonTypeAlgebra (A : Type*) extends InvolutiveResiduatedLattice A, IsDistrib A where
  /-- Commutativity of multiplication: $x \cdot y = y \cdot x$. -/
  mul_comm : ∀ x y : A, x * y = y * x
  /-- `(N1)`: $x \cdot y = (x \sqcap 1)^2 \cdot y \sqcup x \cdot (y \sqcap 1)^2$. -/
  nelson_mul : ∀ x y : A, x * y = (x ⊓ 1) ^ 2 * y ⊔ x * (y ⊓ 1) ^ 2
  /-- `(N2)`: $(x \cdot y \sqcap 1)^2 = (x \sqcap 1)^2 \cdot (y \sqcap 1)^2$. -/
  mul_inf_one_sq : ∀ x y : A, (x * y ⊓ 1) ^ 2 = (x ⊓ 1) ^ 2 * (y ⊓ 1) ^ 2

namespace NelsonTypeAlgebra

section Basic
variable {A : Type*} [inst : NelsonTypeAlgebra A]

/-- Every `NelsonTypeAlgebra` is commutative (`ResiduatedLattice.IsComm`). -/
theorem isComm : IsComm A := NelsonTypeAlgebra.mul_comm

/-- Underlying `CommResiduatedLattice` structure of a `NelsonTypeAlgebra`. -/
@[expose, instance_reducible]
def toCommResiduatedLattice : CommResiduatedLattice A :=
  { inst.toLattice, inst.toMonoid with
    mul_comm := inst.mul_comm, himp := inst.ldiv
    mul_le_iff_le_himp := inst.mul_le_iff_le_ldiv _ _ _ }

/-- Underlying `DistribLattice` structure of a `NelsonTypeAlgebra`. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice A := IsDistrib.toDistribLattice

/-- Negative-cone elements in any `NelsonTypeAlgebra` satisfy $u^3 = u^2$. -/
theorem pow_three_eq_sq_of_le_one {u : A} (hu : u ≤ 1) : u ^ 3 = u ^ 2 := by
  have h := nelson_mul u u
  rw [← sq u, inf_eq_left.mpr hu, mul_comm u (u ^ 2), sup_idem, ← pow_succ u 2] at h; exact h.symm

private lemma sq_inf_one_le_one (x : A) : (x ⊓ 1) ^ 2 ≤ 1 := by
  rw [sq]; exact (ResiduatedLattice.mul_le_mul inf_le_right inf_le_right).trans_eq (mul_one 1)

private lemma sq_sq_of_le_one {u : A} (hu : u ≤ 1) : (u ^ 2) ^ 2 = u ^ 2 := by
  have h3 := pow_three_eq_sq_of_le_one hu
  calc (u ^ 2) ^ 2 = u ^ 2 * (u * u) := by rw [sq (u ^ 2), ← sq u]
    _ = u ^ 2 := by rw [← mul_assoc, ← pow_succ u 2, h3, ← pow_succ u 2, h3]

/-- Lemma (`main.tex:1966-1975`): in any `NelsonTypeAlgebra`, $\mathbf{n}(x) = (x \sqcap 1)^2$ is
a Nelson conucleus. -/
theorem isNelsonConucleus_sq_inf_one : IsNelsonConucleus (fun x : A ↦ (x ⊓ 1) ^ 2) := by
  let instD : DistribLattice A := toDistribLattice
  have hcon : IsConucleus (fun x : A ↦ (x ⊓ 1) ^ 2) :=
    ⟨⟨fun _ _ h ↦ by
        dsimp only; rw [sq, sq]
        exact ResiduatedLattice.mul_le_mul (inf_le_inf_right 1 h) (inf_le_inf_right 1 h),
      fun x ↦ (congrArg (· ^ 2) (inf_eq_left.mpr (sq_inf_one_le_one x))).trans
        (sq_sq_of_le_one inf_le_right),
      fun x ↦ (sq (x ⊓ 1)).trans_le
        ((ResiduatedLattice.mul_le_mul inf_le_left inf_le_right).trans_eq (mul_one x))⟩,
     fun x y ↦ (mul_inf_one_sq x y).symm.le, by dsimp only; rw [inf_idem, one_pow]⟩
  have hsup : ∀ x y : A, ((x ⊔ y) ⊓ 1) ^ 2 = (x ⊓ 1) ^ 2 ⊔ (y ⊓ 1) ^ 2 := fun x y ↦ by
    let a := x ⊓ 1; let b := y ⊓ 1
    have ha : a ≤ 1 := inf_le_right; have hb : b ≤ 1 := inf_le_right
    rw [@inf_sup_right A instD x y 1]
    refine le_antisymm ?_
      (sup_le (by rw [sq, sq]; exact ResiduatedLattice.mul_le_mul le_sup_left le_sup_left)
        (by rw [sq, sq]; exact ResiduatedLattice.mul_le_mul le_sup_right le_sup_right))
    have hab : a * b ≤ a ^ 2 ⊔ b ^ 2 := by
      rw [nelson_mul a b, inf_eq_left.mpr ha, inf_eq_left.mpr hb]
      exact sup_le_sup ((ResiduatedLattice.mul_le_mul_left hb (a ^ 2)).trans_eq (mul_one _))
        ((ResiduatedLattice.mul_le_mul_right ha (b ^ 2)).trans_eq (one_mul _))
    rw [sq, sup_mul, mul_sup, mul_sup, ← sq a, ← sq b, mul_comm b a]
    exact sup_le (sup_le le_sup_left hab) (sup_le hab le_sup_right)
  exact (isNelsonConucleus_iff_mul_eq hcon.isWeakUnitalConucleus hsup mul_inf_one_sq).mpr nelson_mul

/-- Forward half of Theorem `\label{Nelsoncases}` (`main.tex:1979`): every `NelsonTypeAlgebra`
forms a `NelsonConucleusAlgebra` via $\mathbf{n}(x) = (x \sqcap 1)^2$. -/
@[expose, instance_reducible]
def toNelsonConucleusAlgebra : NelsonConucleusAlgebra A :=
  { inst.toInvolutiveResiduatedLattice with
    conucleus x := (x ⊓ 1) ^ 2, isNelsonConucleus := isNelsonConucleus_sq_inf_one }

@[simp, grind =] lemma toNelsonConucleusAlgebra_conucleus (x : A) :
    @NelsonConucleusAlgebra.conucleus A toNelsonConucleusAlgebra x = (x ⊓ 1) ^ 2 := by rfl

theorem toNelsonConucleusAlgebra_conucleus_le_one (x : A) :
    @NelsonConucleusAlgebra.conucleus A toNelsonConucleusAlgebra x ≤ 1 := sq_inf_one_le_one x

theorem toNelsonConucleusAlgebra_conucleus_sq (x : A) :
    (@NelsonConucleusAlgebra.conucleus A toNelsonConucleusAlgebra x) ^ 2 =
      @NelsonConucleusAlgebra.conucleus A toNelsonConucleusAlgebra x := sq_sq_of_le_one inf_le_right

/-- Every `NelsonTypeAlgebra` is $3$-potent: $x^3 = x^2$ (`main.tex:1964`). -/
theorem pow_three_eq_sq (x : A) : x ^ 3 = x ^ 2 :=
  @pow_three_eq_sq_of_conucleus_sq A toNelsonConucleusAlgebra isComm
    toNelsonConucleusAlgebra_conucleus_sq x

/-- For every $n \ge 2$, $x^n = x^2$ holds in $\mathcal{NT}$ (`main.tex:1964`). -/
theorem pow_eq_sq (x : A) {n : ℕ} (hn : 2 ≤ n) : x ^ n = x ^ 2 :=
  @pow_eq_sq_of_conucleus_sq A toNelsonConucleusAlgebra isComm
    toNelsonConucleusAlgebra_conucleus_sq x n hn

end Basic
end NelsonTypeAlgebra

/-- Converse half of Theorem `\label{Nelsoncases}` (`main.tex:1979`): every
`NelsonConucleusAlgebra` satisfying $\mathbf{n}(x) \le 1$ and $\mathbf{n}(x)^2 = \mathbf{n}(x)$
is a `NelsonTypeAlgebra` (deriving both commutativity and lattice distributivity). -/
@[expose, instance_reducible]
def NelsonConucleusAlgebra.toNelsonTypeAlgebra {A : Type*} [inst : NelsonConucleusAlgebra A]
    (hcon_le : ∀ x : A, conucleus x ≤ 1) (hsq : ∀ x : A, conucleus x ^ 2 = conucleus x) :
    NelsonTypeAlgebra A :=
  let hc := isComm_and_isDistrib_of_conucleus_sq hcon_le hsq
  { inst.toInvolutiveResiduatedLattice with
    le_sup_inf := hc.2.2.2.2.1.le_sup_inf, mul_comm := hc.2.2.2.1
    nelson_mul := hc.2.1, mul_inf_one_sq := hc.2.2.1 }

private lemma nelsonTypeAlgebra_eq_of_ops {A : Type*} (inst₁ inst₂ : NelsonTypeAlgebra A)
    (hlat : inst₁.toLattice = inst₂.toLattice) (hmon : inst₁.toMonoid = inst₂.toMonoid)
    (hldiv : @ResiduatedLatticeOps.ldiv A inst₁.toResiduatedLatticeOps =
      @ResiduatedLatticeOps.ldiv A inst₂.toResiduatedLatticeOps)
    (hrdiv : @ResiduatedLatticeOps.rdiv A inst₁.toResiduatedLatticeOps =
      @ResiduatedLatticeOps.rdiv A inst₂.toResiduatedLatticeOps)
    (hinv : @InvolutiveResiduatedLattice.inv A inst₁.toInvolutiveResiduatedLattice =
      @InvolutiveResiduatedLattice.inv A inst₂.toInvolutiveResiduatedLattice) :
    inst₁ = inst₂ := by
  have hops : inst₁.toResiduatedLatticeOps = inst₂.toResiduatedLatticeOps := by
    cases h1 : inst₁.toResiduatedLatticeOps; cases h2 : inst₂.toResiduatedLatticeOps
    rw [h1, h2] at hlat hmon hldiv hrdiv; dsimp only at hlat hmon hldiv hrdiv
    subst hlat hmon hldiv hrdiv; rfl
  have hrl : inst₁.toResiduatedLattice = inst₂.toResiduatedLattice := by
    cases h1 : inst₁.toResiduatedLattice; cases h2 : inst₂.toResiduatedLattice
    rw [h1, h2] at hops; dsimp only at hops; subst hops; rfl
  have hirl : inst₁.toInvolutiveResiduatedLattice = inst₂.toInvolutiveResiduatedLattice := by
    cases h1 : inst₁.toInvolutiveResiduatedLattice; cases h2 : inst₂.toInvolutiveResiduatedLattice
    rw [h1, h2] at hrl hinv; dsimp only at hrl hinv; subst hrl hinv; rfl
  cases inst₁; cases inst₂; dsimp only at hirl; subst hirl; rfl

private lemma nelsonConucleusAlgebra_eq {A : Type*} (inst₁ inst₂ : NelsonConucleusAlgebra A)
    (hirl : inst₁.toInvolutiveResiduatedLattice = inst₂.toInvolutiveResiduatedLattice)
    (hcon : inst₁.conucleus = inst₂.conucleus) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; dsimp only at hirl hcon; subst hirl hcon; rfl

/-- Theorem `\label{Nelsoncases}` (`main.tex:1979`) round-trip equivalence: `NelsonTypeAlgebra A`
is in bijection with `NelsonConucleusAlgebra A` structures satisfying
$\mathbf{n}(x)^2 = \mathbf{n}(x) \le 1$. -/
def nelsonTypeAlgebraEquivIdempotentIntegralNCA (A : Type*) :
    NelsonTypeAlgebra A ≃
      {inst : NelsonConucleusAlgebra A //
        (∀ x : A, @NelsonConucleusAlgebra.conucleus A inst x ≤ 1) ∧
          ∀ x : A, (@NelsonConucleusAlgebra.conucleus A inst x) ^ 2 =
            @NelsonConucleusAlgebra.conucleus A inst x} where
  toFun inst :=
    ⟨@NelsonTypeAlgebra.toNelsonConucleusAlgebra A inst,
      @NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_le_one A inst,
      @NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus_sq A inst⟩
  invFun s := @NelsonConucleusAlgebra.toNelsonTypeAlgebra A s.1 s.2.1 s.2.2
  left_inv _ := nelsonTypeAlgebra_eq_of_ops _ _ rfl rfl rfl rfl rfl
  right_inv := fun ⟨inst, hle, hsq⟩ ↦ Subtype.ext <|
    nelsonConucleusAlgebra_eq _ _ rfl
      (funext fun x ↦ ((@integral_conucleus_cases A inst hle).2.2 hsq x).symm)

/-- In any `NelsonResiduatedLattice`, the squaring map $x \mapsto x^2$ is a Nelson conucleus. -/
theorem NelsonResiduatedLattice.isNelsonConucleus_sq {A : Type*}
    [inst : NelsonResiduatedLattice A] : IsNelsonConucleus (fun x : A ↦ x ^ 2) := by
  have hcyc : IsCyclicElement (⊥ : A) := CommResiduatedLattice.isCyclicElement ⊥
  have hdual : IsDualizingElement (⊥ : A) :=
    (hcyc.isDualizingElement_iff_ldiv_ldiv).mpr inst.neg_neg
  let instIRL : InvolutiveResiduatedLattice A :=
    InvolutiveResiduatedLattice.ofCyclicDualizing ⊥ hcyc hdual
  have hmul_eq : ∀ x y : A, x * y = x ^ 2 * y ⊔ x * y ^ 2 := fun x y ↦ by
    have hn := inst.nelson_himp x (y ⇨ ⊥); rw [inst.neg_neg y] at hn
    have hinv := congrArg (· ⇨ (⊥ : A)) hn
    have hdm := @InvolutiveResiduatedLattice.inv_inf A instIRL (x ^ 2 ⇨ (y ⇨ ⊥)) (y ^ 2 ⇨ (x ⇨ ⊥))
    change ((x ^ 2 ⇨ (y ⇨ ⊥)) ⊓ (y ^ 2 ⇨ (x ⇨ ⊥))) ⇨ ⊥ =
      ((x ^ 2 ⇨ (y ⇨ ⊥)) ⇨ ⊥) ⊔ ((y ^ 2 ⇨ (x ⇨ ⊥)) ⇨ ⊥) at hdm
    have hrec : ∀ u v : A, ((u ⇨ (v ⇨ ⊥)) ⇨ ⊥) = u * v := fun u v ↦ by
      have hm := @InvolutiveResiduatedLattice.mul_eq_inv_ldiv A instIRL v u
      change v * u = (u ⇨ (v ⇨ ⊥)) ⇨ ⊥ at hm; rw [← hm, mul_comm]
    rw [hdm, hrec, hrec, hrec, mul_comm (y ^ 2) x] at hinv; exact hinv.symm
  have hx3 : ∀ x : A, x ^ 3 = x ^ 2 := fun x ↦ by
    have h := hmul_eq x x; rw [← sq x, mul_comm x (x ^ 2), sup_idem, ← pow_succ x 2] at h
    exact h.symm
  have hcon : IsConucleus (fun x : A ↦ x ^ 2) :=
    ⟨⟨fun _ _ h ↦ by dsimp only; rw [sq, sq]; exact ResiduatedLattice.mul_le_mul h h,
      fun x ↦ by
        calc (x ^ 2) ^ 2 = x ^ 2 * (x * x) := by rw [sq (x ^ 2), ← sq x]
          _ = x ^ 2 := by rw [← mul_assoc, ← pow_succ x 2, hx3 x, ← pow_succ x 2, hx3 x],
      fun x ↦ by
        dsimp only; rw [sq]
        exact (ResiduatedLattice.mul_le_mul_left (inst.integral x) x).trans_eq (mul_one x)⟩,
     fun x y ↦ (mul_pow x y 2).symm.le, one_pow 2⟩
  have hsup : ∀ x y : A, (x ⊔ y) ^ 2 = x ^ 2 ⊔ y ^ 2 := fun x y ↦ by
    refine le_antisymm ?_
      (sup_le (by rw [sq, sq]; exact ResiduatedLattice.mul_le_mul le_sup_left le_sup_left)
        (by rw [sq, sq]; exact ResiduatedLattice.mul_le_mul le_sup_right le_sup_right))
    have hxy : x * y ≤ x ^ 2 ⊔ y ^ 2 := by
      rw [hmul_eq x y]
      exact sup_le_sup
        ((ResiduatedLattice.mul_le_mul_left (inst.integral y) (x ^ 2)).trans_eq (mul_one _))
        ((ResiduatedLattice.mul_le_mul_right (inst.integral x) (y ^ 2)).trans_eq (one_mul _))
    rw [sq, sup_mul, mul_sup, mul_sup, ← sq x, ← sq y, mul_comm y x]
    exact sup_le (sup_le le_sup_left hxy) (sup_le hxy le_sup_right)
  exact (isNelsonConucleus_iff_mul_eq hcon.isWeakUnitalConucleus hsup
    (fun x y ↦ mul_pow x y 2)).mpr hmul_eq

/-- Every `NelsonResiduatedLattice` canonically forms an integral `NelsonTypeAlgebra` with
${\sim}x = x \to \bot$, deriving lattice distributivity (`IsDistrib A`) from `(NRL1)` and
`(NRL2)` (`main.tex:1986, 1991-1994`). -/
@[expose, instance_reducible]
def NelsonResiduatedLattice.toNelsonTypeAlgebra {A : Type*} [inst : NelsonResiduatedLattice A] :
    NelsonTypeAlgebra A :=
  let hcyc : IsCyclicElement (⊥ : A) := CommResiduatedLattice.isCyclicElement ⊥
  let hdual : IsDualizingElement (⊥ : A) :=
    (hcyc.isDualizingElement_iff_ldiv_ldiv).mpr inst.neg_neg
  let instNCA : NelsonConucleusAlgebra A :=
    { InvolutiveResiduatedLattice.ofCyclicDualizing ⊥ hcyc hdual with
      conucleus x := x ^ 2
      isNelsonConucleus := NelsonResiduatedLattice.isNelsonConucleus_sq }
  @NelsonConucleusAlgebra.toNelsonTypeAlgebra A instNCA
    (fun x ↦ inst.integral (x ^ 2))
    (fun x ↦ NelsonResiduatedLattice.isNelsonConucleus_sq.idempotent x)

theorem NelsonResiduatedLattice.toNelsonTypeAlgebra_isIntegral {A : Type*}
    [inst : NelsonResiduatedLattice A] :
    @IsIntegral A NelsonResiduatedLattice.toNelsonTypeAlgebra.toResiduatedLatticeOps :=
  inst.integral

/-- Every integral `NelsonTypeAlgebra` canonically forms a `NelsonResiduatedLattice` with
$\bot = {\sim}1$ and $x \to y = x \backslash y$ (`main.tex:1997`). -/
@[expose, instance_reducible]
def NelsonTypeAlgebra.toNelsonResiduatedLattice {A : Type*} [inst : NelsonTypeAlgebra A]
    (hInt : IsIntegral A) : NelsonResiduatedLattice A :=
  let botA : A := InvolutiveResiduatedLattice.inv 1
  { inst.toCommResiduatedLattice with
    bot := botA
    bot_le := fun x ↦ by
      simpa only [InvolutiveResiduatedLattice.inv_inv] using
        InvolutiveResiduatedLattice.inv_antitone (hInt (InvolutiveResiduatedLattice.inv x))
    integral := hInt
    neg_neg := fun x ↦ by
      change ldiv (ldiv x botA) botA = x
      rw [← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one,
        ← InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one, InvolutiveResiduatedLattice.inv_inv]
    nelson_himp := fun x y ↦ by
      change ldiv (x ^ 2) y ⊓ ldiv (ldiv y botA ^ 2) (ldiv x botA) = ldiv x y
      have h := (@NelsonConucleusAlgebra.isNelsonConucleus A
        inst.toNelsonConucleusAlgebra).ldiv_eq_inf_rdiv x y
      rw [NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus,
        NelsonTypeAlgebra.toNelsonConucleusAlgebra_conucleus, inf_eq_left.mpr (hInt x),
        inf_eq_left.mpr (hInt (InvolutiveResiduatedLattice.inv y)), ← inst.isComm.ldiv_eq_rdiv,
        InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one y,
        InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one x] at h
      exact h.symm }

private lemma nelsonResiduatedLattice_eq {A : Type*} (inst₁ inst₂ : NelsonResiduatedLattice A)
    (hcrl : inst₁.toCommResiduatedLattice = inst₂.toCommResiduatedLattice) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; dsimp only at hcrl; subst hcrl
  rename_i b₁ _ _ _ b₂ _ _ _; cases Subsingleton.elim b₁ b₂; rfl

/-- Lemma (`main.tex:1986`): mutual term equivalence between `NelsonResiduatedLattice A` and
integral `NelsonTypeAlgebra A` structures on any carrier `A`. -/
def nelsonResiduatedLatticeEquivIntegralNT (A : Type*) :
    NelsonResiduatedLattice A ≃
      {inst : NelsonTypeAlgebra A // @IsIntegral A inst.toResiduatedLatticeOps} where
  toFun inst := ⟨@NelsonResiduatedLattice.toNelsonTypeAlgebra A inst,
    @NelsonResiduatedLattice.toNelsonTypeAlgebra_isIntegral A inst⟩
  invFun s := @NelsonTypeAlgebra.toNelsonResiduatedLattice A s.1 s.2
  left_inv _ := nelsonResiduatedLattice_eq _ _ rfl
  right_inv := fun ⟨inst, _⟩ ↦ Subtype.ext <| nelsonTypeAlgebra_eq_of_ops _ _ rfl rfl rfl
    (funext fun z ↦ funext fun y ↦ inst.isComm.ldiv_eq_rdiv y z)
    (funext fun x ↦ (InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one x).symm)

/-- Every `NPcLattice` canonically forms an odd `NelsonTypeAlgebra` with ${\sim}x = x \to 1$
(`main.tex:1987, 2000`). -/
@[expose, instance_reducible]
def NPcLattice.toNelsonTypeAlgebra {A : Type*} [inst : NPcLattice A] : NelsonTypeAlgebra A :=
  let instK : KalmanResiduatedLattice A :=
    { inst.toCommResiduatedLattice with
      himp_one_himp_one := inst.himp_one_himp_one, mul_inf_one := inst.mul_inf_one
      kalman_himp := inst.npc_himp
      one_inf_sup := @inf_sup_left A IsDistrib.toDistribLattice 1
      inf_sup_one := fun x y ↦ @inf_sup_left A IsDistrib.toDistribLattice x y 1 }
  let instNCA := @KalmanResiduatedLattice.toNelsonConucleusAlgebra A instK
  { instNCA.toInvolutiveResiduatedLattice with
    le_sup_inf := inst.le_sup_inf, mul_comm := inst.mul_comm
    nelson_mul := fun x y ↦ by
      simpa only [KalmanResiduatedLattice.toNelsonConucleusAlgebra_conucleus, inst.inf_one_sq]
        using @NelsonConucleusAlgebra.mul_eq_conucleus_sup A instNCA x y
    mul_inf_one_sq := fun x y ↦ by
      rw [inst.inf_one_sq, inst.inf_one_sq, inst.inf_one_sq]; exact inst.mul_inf_one x y }

theorem NPcLattice.toNelsonTypeAlgebra_isOdd {A : Type*} [inst : NPcLattice A] :
    @InvolutiveResiduatedLattice.IsOdd A
      NPcLattice.toNelsonTypeAlgebra.toInvolutiveResiduatedLattice :=
  InvolutiveResiduatedLattice.isOdd_ofCommOdd inst.himp_one_himp_one

/-- Every odd `NelsonTypeAlgebra` canonically forms an `NPcLattice` (`main.tex:2002-2008`). -/
@[expose, instance_reducible]
def NelsonTypeAlgebra.toNPcLattice {A : Type*} [inst : NelsonTypeAlgebra A]
    (hOdd : InvolutiveResiduatedLattice.IsOdd A) : NPcLattice A :=
  let instNCA : NelsonConucleusAlgebra A := inst.toNelsonConucleusAlgebra
  let hle := inst.toNelsonConucleusAlgebra_conucleus_le_one
  let hone : (1 : A) ≤ InvolutiveResiduatedLattice.inv 1 := hOdd.symm.le
  let instK := @NelsonConucleusAlgebra.toKalmanResiduatedLattice A instNCA inst.isComm hle hone
  { instK.toCommResiduatedLattice with
    le_sup_inf := inst.le_sup_inf, himp_one_himp_one := instK.himp_one_himp_one
    mul_inf_one := instK.mul_inf_one, npc_himp := instK.kalman_himp
    inf_one_sq := ((@integral_conucleus_cases A instNCA hle).2.1 hone).2 }

/-- Lemma (`main.tex:1987`): mutual term equivalence between `NPcLattice A` and odd
`NelsonTypeAlgebra A` structures on any carrier `A`. -/
def npcLatticeEquivOddNT (A : Type*) :
    NPcLattice A ≃
      {inst : NelsonTypeAlgebra A //
        @InvolutiveResiduatedLattice.IsOdd A inst.toInvolutiveResiduatedLattice} where
  toFun inst :=
    ⟨@NPcLattice.toNelsonTypeAlgebra A inst, @NPcLattice.toNelsonTypeAlgebra_isOdd A inst⟩
  invFun s := @NelsonTypeAlgebra.toNPcLattice A s.1 s.2
  left_inv inst := by cases inst; rename_i c₁ _ _ _ _ _; cases c₁; rfl
  right_inv := fun ⟨inst, hOdd⟩ ↦ Subtype.ext <| nelsonTypeAlgebra_eq_of_ops _ _ rfl rfl rfl
    (funext fun z ↦ funext fun y ↦ inst.isComm.ldiv_eq_rdiv y z)
    (funext fun x ↦ (hOdd.inv_eq_ldiv_one x).symm)

section BrouwerianTwistNT
attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- Over any Brouwerian algebra (`GeneralizedHeytingAlgebra`) $H$ and $\imath \in H$,
$\mathbf{Tw}(H, \imath)$ is a `NelsonTypeAlgebra`. -/
@[expose, instance_reducible]
def twistNelsonTypeAlgebra {H : Type*} [GeneralizedHeytingAlgebra H] (i : H) :
    NelsonTypeAlgebra (Twist H i) :=
  let hi : IsCyclicElement i := CommResiduatedLattice.isCyclicElement i
  let instNCA : NelsonConucleusAlgebra (Twist H i) :=
    { conucleus := twistConucleus i, isNelsonConucleus := isNelsonConucleus_twistConucleus hi }
  @NelsonConucleusAlgebra.toNelsonTypeAlgebra (Twist H i) instNCA
    (fun x ↦ by
      change twistConucleus i x ≤ 1
      rw [Twist.le_iff, fst_twistConucleus, snd_twistConucleus_of_cyclic hi,
        Twist.fst_one, Twist.snd_one]
      exact ⟨le_top, le_himp_iff'.mpr inf_le_right⟩)
    (fun x ↦ by
      change (twistConucleus i x) ^ 2 = twistConucleus i x
      rw [sq, ← twistConucleus_mul hi]; apply Twist.ext
      · rw [fst_twistConucleus, fst_twistConucleus, Twist.fst_mul]; exact inf_idem x.fst
      · rw [snd_twistConucleus_of_cyclic hi, snd_twistConucleus_of_cyclic hi, Twist.fst_mul]
        change (x.fst ⊓ x.fst) ⇨ i = x.fst ⇨ i; rw [inf_idem])

end BrouwerianTwistNT

/-- Separating model (`main.tex:2010`): $\mathbf{Tw}(\mathbf{G}_3, a)$ is a `NelsonTypeAlgebra`. -/
@[expose, instance_reducible]
def twistGodelMidNelsonTypeAlgebra : NelsonTypeAlgebra (Twist GodelThree .mid) :=
  twistNelsonTypeAlgebra (H := GodelThree) .mid

/-- Separating witness (`main.tex:2010`): $\mathbf{Tw}(\mathbf{G}_3, a)$ belongs to $\mathcal{NT}$
yet is neither integral ($1 = (1, a) < (1, 0)$) nor odd ($1 = (1, a) \ne (a, 1) = {\sim}1$). -/
theorem not_isIntegral_and_not_isOdd_twistGodelMid :
    ¬ IsIntegral (Twist GodelThree .mid) ∧
      ¬ InvolutiveResiduatedLattice.IsOdd (Twist GodelThree .mid) :=
  ⟨fun hInt ↦ by
    have h := (Twist.le_iff.mp (hInt ⟨.one, .zero, by decide⟩)).2
    rw [Twist.snd_one] at h
    exact absurd h (by decide),
   fun hOdd ↦ absurd (Twist.isOdd_iff.mp hOdd) (by decide)⟩

/-! ### 4. The Join Variety $\mathcal{NT}_0$ and Subdirect Representation -/

/-- The variety $\mathcal{NT}_0$ (`main.tex:2014-2018`): Nelson-type algebras satisfying
`(N3)` $1 \le {\sim}1 \sqcup ({\sim}1 \backslash x)$ for all $x \in A$. -/
class NT0Algebra (A : Type*) extends NelsonTypeAlgebra A where
  /-- `(N3)`: $1 \le {\sim}1 \sqcup ({\sim}1 \backslash x)$ for all $x \in A$. -/
  one_le_inv_one_sup_ldiv : ∀ x : A,
    1 ≤ InvolutiveResiduatedLattice.inv 1 ⊔ ldiv (InvolutiveResiduatedLattice.inv 1) x

/-- Every integral `NelsonTypeAlgebra` belongs to $\mathcal{NT}_0$. -/
@[expose, instance_reducible]
def NelsonTypeAlgebra.toNT0AlgebraOfIsIntegral {A : Type*} [inst : NelsonTypeAlgebra A]
    (hInt : IsIntegral A) : NT0Algebra A :=
  { inst with
    one_le_inv_one_sup_ldiv := fun x ↦ le_trans (one_le_ldiv_iff.mpr <| by
      simpa only [InvolutiveResiduatedLattice.inv_inv] using
        InvolutiveResiduatedLattice.inv_antitone (hInt (InvolutiveResiduatedLattice.inv x)))
      le_sup_right }

/-- Every odd `NelsonTypeAlgebra` belongs to $\mathcal{NT}_0$. -/
@[expose, instance_reducible]
def NelsonTypeAlgebra.toNT0AlgebraOfIsOdd {A : Type*} [inst : NelsonTypeAlgebra A]
    (hOdd : InvolutiveResiduatedLattice.IsOdd A) : NT0Algebra A :=
  { inst with one_le_inv_one_sup_ldiv := fun _ ↦ hOdd.symm.le.trans le_sup_left }

/-- $\mathbf{Tw}(\mathbf{G}_3, a)$ fails `(N3)` at $x = (0, 1)$, witnessing
$\mathcal{NT}_0 \subsetneq \mathcal{NT}$. -/
theorem not_forall_nt0_axiom_twistGodelMid :
    ¬ ∀ x : Twist GodelThree .mid,
      1 ≤ InvolutiveResiduatedLattice.inv 1 ⊔ ldiv (InvolutiveResiduatedLattice.inv 1) x := by
  intro h
  have h1 := (Twist.le_iff.mp (h ⟨.zero, .one, by decide⟩)).1
  simp only [Twist.fst_one, Twist.fst_sup, Twist.fst_inv, Twist.snd_inv, Twist.snd_one,
    Twist.fst_ldiv, CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.rdiv_eq_himp] at h1
  exact absurd h1 (by decide)

/-- Every two-sided residuated lattice congruence $\theta \in \mathrm{Con}\,\mathbf{A}$ on an
involutive residuated lattice automatically preserves ${\sim}x = x \backslash {\sim}1$. -/
theorem rlCon_inv_compat {A : Type*} [InvolutiveResiduatedLattice A] (θ : RLCon A) {x y : A}
    (hxy : (x, y) ∈ θ) :
    (InvolutiveResiduatedLattice.inv x, InvolutiveResiduatedLattice.inv y) ∈ θ := by
  rw [InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one x,
    InvolutiveResiduatedLattice.inv_eq_ldiv_inv_one y]
  exact θ.isRLCongruence.2.2.1 hxy (θ.isLatticeCongruence.refl _)

private lemma mk_pow_two {A : Type*} [ResiduatedLattice A] (θ : RLCon A) (x : A) :
    QuotientRL.mk θ (x ^ 2) = (QuotientRL.mk θ x) ^ 2 := by rw [sq, QuotientRL.mk_mul, ← sq]

private lemma quotientRL_surjective {A : Type*} [ResiduatedLattice A] (θ : RLCon A) :
    Function.Surjective (QuotientRL.mk θ) := Quotient.exists_rep

/-- Quotient `NelsonTypeAlgebra` structure modulo any $\theta \in \mathrm{Con}\,\mathbf{A}$. -/
instance instNelsonTypeAlgebraQuotientRL {A : Type*} [NelsonTypeAlgebra A] (θ : RLCon A) :
    NelsonTypeAlgebra (QuotientRL θ) :=
  { QuotientRL.instResiduatedLattice θ with
    inv := Quotient.map InvolutiveResiduatedLattice.inv fun _ _ h ↦ rlCon_inv_compat θ h
    inv_inv u := by
      obtain ⟨x, rfl⟩ := quotientRL_surjective θ u
      exact congrArg (QuotientRL.mk θ) (InvolutiveResiduatedLattice.inv_inv x)
    ldiv_inv_eq_rdiv_inv u v := by
      rcases quotientRL_surjective θ u, quotientRL_surjective θ v with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      exact congrArg (QuotientRL.mk θ) (InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv x y)
    le_sup_inf u v w := by
      rcases quotientRL_surjective θ u, quotientRL_surjective θ v, quotientRL_surjective θ w with
        ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
      rw [← QuotientRL.mk_sup, ← QuotientRL.mk_sup, ← QuotientRL.mk_inf, ← QuotientRL.mk_inf,
        ← QuotientRL.mk_sup, QuotientRL.mk_le_mk_iff]
      exact θ.isLatticeCongruence.leModCon_of_le (IsDistrib.le_sup_inf x y z)
    mul_comm u v := by
      rcases quotientRL_surjective θ u, quotientRL_surjective θ v with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      rw [← QuotientRL.mk_mul, ← QuotientRL.mk_mul, NelsonTypeAlgebra.mul_comm]
    nelson_mul u v := by
      rcases quotientRL_surjective θ u, quotientRL_surjective θ v with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      rw [← QuotientRL.mk_mul, ← QuotientRL.mk_one, ← QuotientRL.mk_inf, ← QuotientRL.mk_inf,
        ← mk_pow_two, ← mk_pow_two, ← QuotientRL.mk_mul, ← QuotientRL.mk_mul, ← QuotientRL.mk_sup,
        ← NelsonTypeAlgebra.nelson_mul]
    mul_inf_one_sq u v := by
      rcases quotientRL_surjective θ u, quotientRL_surjective θ v with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      rw [← QuotientRL.mk_mul, ← QuotientRL.mk_one, ← QuotientRL.mk_inf, ← QuotientRL.mk_inf,
        ← QuotientRL.mk_inf, ← mk_pow_two, ← mk_pow_two, ← mk_pow_two, ← QuotientRL.mk_mul,
        ← NelsonTypeAlgebra.mul_inf_one_sq] }

/-- Quotient `NT0Algebra` structure modulo any $\theta \in \mathrm{Con}\,\mathbf{A}$. -/
instance instNT0AlgebraQuotientRL {A : Type*} [NT0Algebra A] (θ : RLCon A) :
    NT0Algebra (QuotientRL θ) where
  one_le_inv_one_sup_ldiv u := by
    obtain ⟨x, rfl⟩ := quotientRL_surjective θ u
    exact (QuotientRL.mk_le_mk_iff (θ := θ)).mpr
      (θ.isLatticeCongruence.leModCon_of_le (NT0Algebra.one_le_inv_one_sup_ldiv x))

/-- Canonical surjective `InvolutiveResiduatedLatticeHom` onto `QuotientRL θ`. -/
def NelsonTypeAlgebra.quotientMkHom {A : Type*} [NelsonTypeAlgebra A] (θ : RLCon A) :
    InvolutiveResiduatedLatticeHom A (QuotientRL θ) :=
  ⟨⟨QuotientRL.mk θ, QuotientRL.mk_sup θ, QuotientRL.mk_inf θ, QuotientRL.mk_mul θ,
    QuotientRL.mk_one θ, QuotientRL.mk_ldiv θ, QuotientRL.mk_rdiv θ⟩, fun _ ↦ rfl⟩

@[simp, grind =] lemma NelsonTypeAlgebra.quotientMkHom_apply {A : Type*} [NelsonTypeAlgebra A]
    (θ : RLCon A) (x : A) : NelsonTypeAlgebra.quotientMkHom θ x = QuotientRL.mk θ x := by rfl

theorem NelsonTypeAlgebra.quotientMkHom_surjective {A : Type*} [NelsonTypeAlgebra A]
    (θ : RLCon A) : Function.Surjective (NelsonTypeAlgebra.quotientMkHom θ) :=
  quotientRL_surjective θ

/-- Indexed direct product `NT0Algebra` instance. -/
instance instNT0AlgebraPi {ι : Type*} {B : ι → Type*} [∀ i, NT0Algebra (B i)] :
    NT0Algebra (∀ i, B i) :=
  { Pi.instResiduatedLattice with
    inv f i := InvolutiveResiduatedLattice.inv (f i)
    inv_inv f := funext fun i ↦ InvolutiveResiduatedLattice.inv_inv (f i)
    ldiv_inv_eq_rdiv_inv f g := funext fun i ↦
      InvolutiveResiduatedLattice.ldiv_inv_eq_rdiv_inv (f i) (g i)
    le_sup_inf f g h i := IsDistrib.le_sup_inf (f i) (g i) (h i)
    mul_comm f g := funext fun i ↦ NelsonTypeAlgebra.mul_comm (f i) (g i)
    nelson_mul f g := funext fun i ↦ NelsonTypeAlgebra.nelson_mul (f i) (g i)
    mul_inf_one_sq f g := funext fun i ↦ NelsonTypeAlgebra.mul_inf_one_sq (f i) (g i)
    one_le_inv_one_sup_ldiv f i := NT0Algebra.one_le_inv_one_sup_ldiv (f i) }

/-- Subdirectly irreducible dichotomy (`main.tex:2020-2025`): if $A \in \mathcal{NT}_0$ has a
meet-irreducible bottom congruence $\bot \in \mathrm{Con}\,\mathbf{A}$, then $A$ is either
integral or odd. -/
theorem nt0Algebra_isIntegral_or_isOdd_of_bot_meetIrred {A : Type*} [inst : NT0Algebra A]
    (hmI : ∀ c₁ c₂ : RLCon A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥) :
    IsIntegral A ∨ InvolutiveResiduatedLattice.IsOdd A := by
  let instD : DistribLattice A := inst.toDistribLattice
  have hinv_le : InvolutiveResiduatedLattice.inv (1 : A) ≤ 1 :=
    @inv_one_le_one_of_conucleus_le_one A inst.toNelsonConucleusAlgebra
      inst.toNelsonConucleusAlgebra_conucleus_le_one
  by_cases h1 : InvolutiveResiduatedLattice.inv (1 : A) ⊓ 1 = 1
  · exact Or.inr (le_antisymm hinv_le (inf_eq_right.mp h1))
  · refine Or.inl fun y ↦ ?_
    let x := InvolutiveResiduatedLattice.inv y
    have hsup : (InvolutiveResiduatedLattice.inv (1 : A) ⊓ 1) ⊔
        (ldiv (InvolutiveResiduatedLattice.inv 1) x ⊓ 1) = 1 := by
      rw [← @inf_sup_right A instD, inf_eq_right.mpr (NT0Algebra.one_le_inv_one_sup_ldiv x)]
    rcases eq_one_or_eq_one_of_sup_eq_one_of_bot_meetIrred inst.isComm hmI
        (inf_le_right : InvolutiveResiduatedLattice.inv (1 : A) ⊓ 1 ≤ 1)
        (inf_le_right : ldiv (InvolutiveResiduatedLattice.inv 1) x ⊓ 1 ≤ 1) hsup with hl | hr
    · exact absurd hl h1
    · exact InvolutiveResiduatedLattice.inv_le_inv_iff.mp (one_le_ldiv_iff.mp (inf_eq_right.mp hr))

private lemma mem_bot_rlCon_iff {A : Type*} [ResiduatedLattice A] {x y : A} :
    (x, y) ∈ (⊥ : RLCon A) ↔ x = y := by
  let diag : RLCon A :=
    ⟨{p : A × A | p.1 = p.2},
      ⟨⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
        fun _ _ _ _ ↦ congrArg₂ (· ⊔ ·), fun _ _ _ _ ↦ congrArg₂ (· ⊓ ·)⟩,
       fun _ _ _ _ ↦ congrArg₂ (· * ·), fun _ _ _ _ ↦ congrArg₂ ldiv,
       fun _ _ _ _ ↦ congrArg₂ rdiv⟩⟩
  exact ⟨fun h ↦ (bot_le : (⊥ : RLCon A) ≤ diag) h,
    fun h ↦ h ▸ (⊥ : RLCon A).isLatticeCongruence.refl x⟩

private def comapRLCon {A : Type*} [ResiduatedLattice A] (μ : RLCon A)
    (c : RLCon (QuotientRL μ)) : RLCon A :=
  ⟨{p : A × A | (QuotientRL.mk μ p.1, QuotientRL.mk μ p.2) ∈ c},
    ⟨⟨fun a ↦ c.isLatticeCongruence.refl (QuotientRL.mk μ a),
      fun _ _ h ↦ c.isLatticeCongruence.symm h, fun _ _ _ h₁ h₂ ↦ c.isLatticeCongruence.trans h₁ h₂,
      fun _ _ _ _ h₁ h₂ ↦ c.isLatticeCongruence.sup_compat h₁ h₂,
      fun _ _ _ _ h₁ h₂ ↦ c.isLatticeCongruence.inf_compat h₁ h₂⟩,
     fun _ _ _ _ h₁ h₂ ↦ c.isRLCongruence.2.1 h₁ h₂,
     fun _ _ _ _ h₁ h₂ ↦ c.isRLCongruence.2.2.1 h₁ h₂,
     fun _ _ _ _ h₁ h₂ ↦ c.isRLCongruence.2.2.2 h₁ h₂⟩⟩

private theorem exists_maximal_rlCon_avoiding {A : Type*} [ResiduatedLattice A] {x y : A}
    (hxy : x ≠ y) :
    ∃ μ : RLCon A, Maximal (fun θ : RLCon A ↦ (x, y) ∉ θ) μ ∧
      ∀ c₁ c₂ : RLCon (QuotientRL μ), c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥ := by
  let S : Set (RLCon A) := {θ : RLCon A | (x, y) ∉ θ}
  obtain ⟨μ, _, hmax⟩ := zorn_le_nonempty₀ S
    (fun C hCS hchain θ₀ hθ₀ ↦ by
      let U : Set (A × A) := {p : A × A | ∃ θ ∈ C, p ∈ θ}
      have bin {p₁ p₂ q : A × A} (F : ∀ θ : RLCon A, p₁ ∈ θ → p₂ ∈ θ → q ∈ θ)
          (h₁ : p₁ ∈ U) (h₂ : p₂ ∈ U) : q ∈ U := by
        rcases h₁, h₂ with ⟨⟨θ₁, h₁, hp₁⟩, ⟨θ₂, h₂, hp₂⟩⟩
        exact (hchain.total h₁ h₂).elim (fun hle ↦ ⟨θ₂, h₂, F θ₂ (hle hp₁) hp₂⟩)
          (fun hle ↦ ⟨θ₁, h₁, F θ₁ hp₁ (hle hp₂)⟩)
      have hU : IsRLCongruence U :=
        ⟨⟨fun a ↦ ⟨θ₀, hθ₀, θ₀.isLatticeCongruence.refl a⟩,
          fun _ _ ⟨θ, hθ, hp⟩ ↦ ⟨θ, hθ, θ.isLatticeCongruence.symm hp⟩,
          fun _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isLatticeCongruence.trans h₁ h₂,
          fun _ _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isLatticeCongruence.sup_compat h₁ h₂,
          fun _ _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isLatticeCongruence.inf_compat h₁ h₂⟩,
         fun _ _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isRLCongruence.2.1 h₁ h₂,
         fun _ _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isRLCongruence.2.2.1 h₁ h₂,
         fun _ _ _ _ ↦ bin fun θ h₁ h₂ ↦ θ.isRLCongruence.2.2.2 h₁ h₂⟩
      exact ⟨⟨U, hU⟩, fun ⟨θ, hθ, hmem⟩ ↦ hCS hθ hmem, fun θ hθ _ hp ↦ ⟨θ, hθ, hp⟩⟩)
    ⊥ (fun h ↦ hxy (mem_bot_rlCon_iff.mp h))
  refine ⟨μ, hmax, fun c₁ c₂ hinf ↦ ?_⟩
  by_contra hne; rw [not_or] at hne; rcases hne with ⟨hc₁, hc₂⟩
  have hmem_of_ne : ∀ {c : RLCon (QuotientRL μ)}, c ≠ ⊥ →
      (QuotientRL.mk μ x, QuotientRL.mk μ y) ∈ c := fun {c} hc ↦ by
    have hle : μ ≤ comapRLCon μ c := fun p hp ↦ by
      have heq : QuotientRL.mk μ p.1 = QuotientRL.mk μ p.2 := (QuotientRL.mk_eq_mk_iff μ).mpr hp
      change (QuotientRL.mk μ p.1, QuotientRL.mk μ p.2) ∈ c
      rw [heq]; exact c.isLatticeCongruence.refl _
    by_contra hnot
    have hsub : comapRLCon μ c ≤ μ := hmax.2 hnot hle
    refine hc (eq_bot_iff.mpr fun q hq ↦ ?_)
    rcases quotientRL_surjective μ q.1, quotientRL_surjective μ q.2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hq_ab : (QuotientRL.mk μ a, QuotientRL.mk μ b) ∈ c := by rwa [ha, hb]
    have hab : (a, b) ∈ μ := hsub hq_ab
    exact (mem_bot_rlCon_iff (x := q.1) (y := q.2)).mpr
      (by rw [← ha, ← hb, QuotientRL.mk_eq_mk_iff]; exact hab)
  have hboth : (QuotientRL.mk μ x, QuotientRL.mk μ y) ∈ c₁ ⊓ c₂ :=
    fun θ hθ ↦ hθ.elim (· ▸ hmem_of_ne hc₁) (· ▸ hmem_of_ne hc₂)
  rw [hinf, mem_bot_rlCon_iff, QuotientRL.mk_eq_mk_iff] at hboth
  exact hmax.1 hboth

/-- **Birkhoff subdirect representation of $\mathcal{NT}_0$** (`main.tex:2020-2025`): every
`NT0Algebra A` embeds via an injective `InvolutiveResiduatedLatticeHom` into a direct product of
`NT0Algebra` quotients `QuotientRL (θ i)` with surjective coordinate projections such that each
factor is either integral or odd. -/
theorem nt0Algebra_subdirect_representation.{u} (A : Type u) [NT0Algebra A] :
    ∃ (ι : Type u) (θ : ι → RLCon A)
      (f : InvolutiveResiduatedLatticeHom A (∀ i : ι, QuotientRL (θ i))),
      Function.Injective f ∧ (∀ i : ι, Function.Surjective fun a : A ↦ f a i) ∧
      (∀ i : ι, IsIntegral (QuotientRL (θ i)) ∨
        InvolutiveResiduatedLattice.IsOdd (QuotientRL (θ i))) := by
  let ι : Type u := {p : A × A // p.1 ≠ p.2}
  let θ : ι → RLCon A := fun i ↦ (exists_maximal_rlCon_avoiding i.2).choose
  have hθ : ∀ i : ι, Maximal (fun c : RLCon A ↦ (i.1.1, i.1.2) ∉ c) (θ i) ∧
      ∀ c₁ c₂ : RLCon (QuotientRL (θ i)), c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥ :=
    fun i ↦ (exists_maximal_rlCon_avoiding i.2).choose_spec
  let f : InvolutiveResiduatedLatticeHom A (∀ i : ι, QuotientRL (θ i)) :=
    ⟨⟨fun a i ↦ QuotientRL.mk (θ i) a,
      fun x y ↦ funext fun i ↦ QuotientRL.mk_sup (θ i) x y,
      fun x y ↦ funext fun i ↦ QuotientRL.mk_inf (θ i) x y,
      fun x y ↦ funext fun i ↦ QuotientRL.mk_mul (θ i) x y,
      funext fun i ↦ QuotientRL.mk_one (θ i),
      fun x y ↦ funext fun i ↦ QuotientRL.mk_ldiv (θ i) x y,
      fun x y ↦ funext fun i ↦ QuotientRL.mk_rdiv (θ i) x y⟩, fun _ ↦ rfl⟩
  refine ⟨ι, θ, f, fun x y hxy ↦ ?_, fun i ↦ quotientRL_surjective (θ i),
    fun i ↦ nt0Algebra_isIntegral_or_isOdd_of_bot_meetIrred (hθ i).2⟩
  by_contra hne
  let i : ι := ⟨(x, y), hne⟩
  exact (hθ i).1.1 ((QuotientRL.mk_eq_mk_iff (θ i)).mp (congrFun hxy i))

/-- Equational generation corollary (`main.tex:2020`): an identity $t_1 \approx t_2$ of
involutive residuated lattice terms holds in every `NT0Algebra` if and only if it holds in every
integral `NelsonTypeAlgebra` and every odd `NelsonTypeAlgebra`. -/
theorem irlTerm_eq_in_nt0_iff_integral_and_odd.{u, v} {α : Type v} (t₁ t₂ : IRLTerm α) :
    (∀ (A : Type u) [NT0Algebra A] (v : α → A), t₁.eval v = t₂.eval v) ↔
      (∀ (A : Type u) [NelsonTypeAlgebra A],
        IsIntegral A → ∀ v : α → A, t₁.eval v = t₂.eval v) ∧
      (∀ (A : Type u) [NelsonTypeAlgebra A],
        InvolutiveResiduatedLattice.IsOdd A → ∀ v : α → A, t₁.eval v = t₂.eval v) := by
  refine ⟨fun h ↦ ⟨fun A inst hInt v ↦ @h A (inst.toNT0AlgebraOfIsIntegral hInt) v,
    fun A inst hOdd v ↦ @h A (inst.toNT0AlgebraOfIsOdd hOdd) v⟩, fun ⟨hInt, hOdd⟩ A _ v ↦ ?_⟩
  obtain ⟨ι, θ, f, hfinj, _, hdich⟩ := nt0Algebra_subdirect_representation A
  refine hfinj ?_; rw [t₁.map_eval f v, t₂.map_eval f v]; funext i
  let πi : InvolutiveResiduatedLatticeHom (∀ j : ι, QuotientRL (θ j)) (QuotientRL (θ i)) :=
    ⟨⟨fun g ↦ g i, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
     fun _ ↦ rfl⟩
  change πi (t₁.eval (f ∘ v)) = πi (t₂.eval (f ∘ v)); rw [t₁.map_eval πi, t₂.map_eval πi]
  exact (hdich i).elim (fun hi ↦ hInt _ hi (πi ∘ f ∘ v)) (fun ho ↦ hOdd _ ho (πi ∘ f ∘ v))

end Papers.arxiv_2107_14198
