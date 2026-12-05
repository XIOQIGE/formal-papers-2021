module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Symmetric Ideals and Difference-Power Ideals

This module formalizes $\mathfrak{S}_\infty$-ideals and $\mathfrak{S}_\infty$-prime ideals in the
countable-variable polynomial ring $R = k[x_0, x_1, \dots]$, the symmetric difference-power ideals
$I(N) = \langle (x_i - x_j)^N \rangle$ together with homogeneity, properness, and lower degree
bounds, and the $n = 1$ ($N = 2$) non-primality witness via the four-squares difference identity.

## Main declarations

* `Papers.«arxiv-2112.10207».boundedPermSubgroup`,
  `Papers.«arxiv-2112.10207».iSup_boundedPermSubgroup_eq_finitary`: ascending union presentation
  $\mathfrak{S} = \bigcup_{n \in \mathbb{N}} \mathfrak{S}_n$ of `Equiv.Perm.finitary ℕ`.
* `Papers.«arxiv-2112.10207».IsSIdeal`, `Papers.«arxiv-2112.10207».IsSPrime`,
  `Papers.«arxiv-2112.10207».isSPrime_of_isPrime`: $\mathfrak{S}$-ideals and
  $\mathfrak{S}$-prime ideals in `MvPolynomial ℕ k`.
* `Papers.«arxiv-2112.10207».symmetricDiffIdeal`: the difference-power ideal
  $I(N) = \langle (x_i - x_j)^N \rangle$, with invariance, homogeneity, properness, and degree
  lower bounds (`pow_sub_X_notMem_symmetricDiffIdeal`).
* `Papers.«arxiv-2112.10207».four_squares_diff_identity`,
  `Papers.«arxiv-2112.10207».mul_rename_sub_mem_symmetricDiffIdeal_two`,
  `Papers.«arxiv-2112.10207».not_isSPrime_symmetricDiffIdeal_two`: explicit $N = 2$ non-primality
  witness.

## Source correspondence

* `main.tex` (`arXiv:2112.10207v1`), Section 1.1, ascending union
  $\mathfrak{S} = \bigcup_{n \in \mathbb{N}} \mathfrak{S}_n$: `boundedPermSubgroup`,
  `iSup_boundedPermSubgroup_eq_finitary`.
* Section 1.1, Definition 1.1 (`\label{def:sprime}`): `IsSIdeal`, `isSIdeal_iff_forall_perm`,
  `IsSPrime`, `isSPrime_of_isPrime`.
* Section 1.1 (`\label{theorem:NS}`, ideal definition and homogeneity/degree bounds):
  `symmetricDiffIdeal`, `isSIdeal_symmetricDiffIdeal`, `symmetricDiffIdeal_ne_top`,
  `pow_sub_X_notMem_symmetricDiffIdeal`.
* Section 1.2, Example 1.4 (`\label{n=1}`): `four_squares_diff_identity`,
  `mul_rename_sub_mem_symmetricDiffIdeal_two`, `not_isSPrime_symmetricDiffIdeal_two`.
-/

public section

namespace Papers.arxiv_2112_10207

/-! ### Ascending Union Presentation of the Finitary Symmetric Group -/

/-- The subgroup of permutations of `ℕ` fixing every index `i ≥ n`, isomorphic to the finite
symmetric group on `{0, ..., n - 1}`. -/
def boundedPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ : Equiv.Perm ℕ | ∀ i, n ≤ i → σ i = i}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ i hi := by simp [hσ i hi, hτ i hi]
  inv_mem' {σ} hσ i hi := by
    simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using (hσ i hi).symm

/-- Definitional unfolding of `boundedPermSubgroup`. -/
theorem boundedPermSubgroup_def (n : ℕ) :
    boundedPermSubgroup n =
      { carrier := {σ : Equiv.Perm ℕ | ∀ i, n ≤ i → σ i = i}
        one_mem' := fun _ _ ↦ rfl
        mul_mem' := fun {σ τ} hσ hτ i hi ↦ by simp [hσ i hi, hτ i hi]
        inv_mem' := fun {σ} hσ i hi ↦ by
          simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using (hσ i hi).symm } := by
  rfl

/-- Membership characterization for `boundedPermSubgroup`. -/
@[simp, grind =]
theorem mem_boundedPermSubgroup {n : ℕ} {σ : Equiv.Perm ℕ} :
    σ ∈ boundedPermSubgroup n ↔ ∀ i, n ≤ i → σ i = i := by
  rfl

/-- The subgroups `boundedPermSubgroup n` form an ascending chain in `Equiv.Perm ℕ`. -/
theorem boundedPermSubgroup_mono : Monotone boundedPermSubgroup := by
  intro m n hmn σ hσ i hi
  exact hσ i (le_trans hmn hi)

/-- Every bounded permutation subgroup is contained in the finitary symmetric group. -/
theorem boundedPermSubgroup_le_finitary (n : ℕ) :
    boundedPermSubgroup n ≤ Equiv.Perm.finitary ℕ := by
  intro σ hσ
  exact Equiv.Perm.mem_finitary.mpr (TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨n, hσ⟩)

/-- The finitary symmetric group on `ℕ` is the supremum of the ascending chain of finite
symmetric subgroups `boundedPermSubgroup n`. -/
theorem iSup_boundedPermSubgroup_eq_finitary :
    (⨆ n : ℕ, boundedPermSubgroup n) = Equiv.Perm.finitary ℕ := by
  refine le_antisymm (iSup_le boundedPermSubgroup_le_finitary) fun σ hσ ↦ ?_
  obtain ⟨n, hn⟩ :=
    TauCeti.eventually_eq_self_of_finite_compl_fixedBy (Equiv.Perm.mem_finitary.mp hσ)
  exact Subgroup.mem_iSup_of_mem n hn

/-! ### Equivariant Ideals and Equivariant Primality -/

/-- Renaming variables of `p` depends only on the restriction of the renaming map to `p.vars`. -/
theorem rename_congr_vars {k σ τ : Type*} [CommSemiring k] (f g : σ → τ)
    (p : MvPolynomial σ k) (hfg : ∀ x ∈ p.vars, f x = g x) :
    MvPolynomial.rename f p = MvPolynomial.rename g p := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  rw [← hq, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have hcomp : f ∘ (Subtype.val : p.vars → σ) = g ∘ Subtype.val := funext fun ⟨x, hx⟩ ↦ hfg x hx
  rw [hcomp]

/-- An ideal of `MvPolynomial ℕ k` is an $\mathfrak{S}$-ideal if it is closed under variable
permutations in the finitary symmetric group `Equiv.Perm.finitary ℕ`. -/
def IsSIdeal {k : Type*} [CommSemiring k] (I : Ideal (MvPolynomial ℕ k)) : Prop :=
  ∀ σ ∈ Equiv.Perm.finitary ℕ, ∀ f ∈ I, MvPolynomial.rename σ f ∈ I

/-- Definitional unfolding of `IsSIdeal`. -/
theorem isSIdeal_def {k : Type*} [CommSemiring k] (I : Ideal (MvPolynomial ℕ k)) :
    IsSIdeal I = ∀ σ ∈ Equiv.Perm.finitary ℕ, ∀ f ∈ I, MvPolynomial.rename σ f ∈ I := by
  rfl

/-- Logical characterization of `IsSIdeal`. -/
@[simp, grind =]
theorem isSIdeal_iff {k : Type*} [CommSemiring k] {I : Ideal (MvPolynomial ℕ k)} :
    IsSIdeal I ↔ ∀ σ ∈ Equiv.Perm.finitary ℕ, ∀ f ∈ I, MvPolynomial.rename σ f ∈ I := by
  rfl

/-- Because every polynomial in `MvPolynomial ℕ k` involves only finitely many variables,
invariance under `Equiv.Perm.finitary ℕ` is equivalent to invariance under all of
`Equiv.Perm ℕ`. -/
theorem isSIdeal_iff_forall_perm {k : Type*} [CommSemiring k] {I : Ideal (MvPolynomial ℕ k)} :
    IsSIdeal I ↔ ∀ σ : Equiv.Perm ℕ, ∀ f ∈ I, MvPolynomial.rename σ f ∈ I := by
  refine ⟨fun hI σ f hf ↦ ?_, fun hI σ _ f hf ↦ hI σ f hf⟩
  obtain ⟨τ, hτ_fin, hτ_eq⟩ :=
    Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset σ f.vars
  rw [← rename_congr_vars τ σ f hτ_eq]
  exact hI τ (Equiv.Perm.mem_finitary.mpr hτ_fin) f hf

/-- A proper $\mathfrak{S}$-ideal $\mathfrak{p}$ of `MvPolynomial ℕ k` is $\mathfrak{S}$-prime if
whenever $f \cdot \sigma(g) \in \mathfrak{p}$ for every finitary permutation $\sigma$, either
$f \in \mathfrak{p}$ or $g \in \mathfrak{p}$. -/
def IsSPrime {k : Type*} [CommSemiring k] (p : Ideal (MvPolynomial ℕ k)) : Prop :=
  p ≠ ⊤ ∧ IsSIdeal p ∧
    ∀ f g : MvPolynomial ℕ k,
      (∀ σ ∈ Equiv.Perm.finitary ℕ, f * MvPolynomial.rename σ g ∈ p) → f ∈ p ∨ g ∈ p

/-- Definitional unfolding of `IsSPrime`. -/
theorem isSPrime_def {k : Type*} [CommSemiring k] (p : Ideal (MvPolynomial ℕ k)) :
    IsSPrime p =
      (p ≠ ⊤ ∧ IsSIdeal p ∧
        ∀ f g : MvPolynomial ℕ k,
          (∀ σ ∈ Equiv.Perm.finitary ℕ, f * MvPolynomial.rename σ g ∈ p) → f ∈ p ∨ g ∈ p) := by
  rfl

/-- Logical characterization of `IsSPrime`. -/
@[simp, grind =]
theorem isSPrime_iff {k : Type*} [CommSemiring k] {p : Ideal (MvPolynomial ℕ k)} :
    IsSPrime p ↔
      p ≠ ⊤ ∧ IsSIdeal p ∧
        ∀ f g : MvPolynomial ℕ k,
          (∀ σ ∈ Equiv.Perm.finitary ℕ, f * MvPolynomial.rename σ g ∈ p) → f ∈ p ∨ g ∈ p := by
  rfl

/-- Every $\mathfrak{S}$-prime ideal is proper. -/
theorem IsSPrime.ne_top {k : Type*} [CommSemiring k] {p : Ideal (MvPolynomial ℕ k)}
    (hp : IsSPrime p) : p ≠ ⊤ :=
  hp.1

/-- Every $\mathfrak{S}$-prime ideal is an $\mathfrak{S}$-ideal. -/
theorem IsSPrime.isSIdeal {k : Type*} [CommSemiring k] {p : Ideal (MvPolynomial ℕ k)}
    (hp : IsSPrime p) : IsSIdeal p :=
  hp.2.1

/-- Every ordinary prime ideal that is closed under `Equiv.Perm.finitary ℕ` is $\mathfrak{S}$-prime.
-/
theorem isSPrime_of_isPrime {k : Type*} [CommSemiring k] {p : Ideal (MvPolynomial ℕ k)}
    (hp : p.IsPrime) (hS : IsSIdeal p) : IsSPrime p := by
  refine ⟨hp.ne_top, hS, fun f g hfg ↦ hp.mem_or_mem ?_⟩
  have h1 := hfg 1 (Subgroup.one_mem _)
  simpa using h1

/-! ### Symmetric Difference-Power Ideals and Homogeneous Degree Bounds -/

/-- The symmetric difference-power ideal $I(N) = \langle (x_i - x_j)^N \rangle$ in
`MvPolynomial ℕ k`. -/
noncomputable def symmetricDiffIdeal (k : Type*) [CommRing k] (N : ℕ) :
    Ideal (MvPolynomial ℕ k) :=
  Ideal.span { (MvPolynomial.X i - MvPolynomial.X j) ^ N | (i : ℕ) (j : ℕ) }

/-- Definitional unfolding of `symmetricDiffIdeal`. -/
theorem symmetricDiffIdeal_def (k : Type*) [CommRing k] (N : ℕ) :
    symmetricDiffIdeal k N =
      Ideal.span { (MvPolynomial.X i - MvPolynomial.X j) ^ N | (i : ℕ) (j : ℕ) } := by
  rfl

/-- Every generator $(x_i - x_j)^N$ belongs to `symmetricDiffIdeal k N`. -/
theorem pow_sub_mem_symmetricDiffIdeal (k : Type*) [CommRing k] (N i j : ℕ) :
    (MvPolynomial.X i - MvPolynomial.X j) ^ N ∈ symmetricDiffIdeal k N :=
  Ideal.subset_span ⟨i, j, rfl⟩

/-- The ideal `symmetricDiffIdeal k N` is closed under the action of `Equiv.Perm.finitary ℕ`. -/
theorem isSIdeal_symmetricDiffIdeal (k : Type*) [CommRing k] (N : ℕ) :
    IsSIdeal (symmetricDiffIdeal k N) := by
  rw [isSIdeal_iff_forall_perm]
  intro σ f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    simpa [map_pow, map_sub] using pow_sub_mem_symmetricDiffIdeal k N (σ i) (σ j)
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, Ideal.add_mem _ hx hy]
  | smul r x _ hx =>
    simpa [smul_eq_mul, map_mul] using Ideal.mul_mem_left _ (MvPolynomial.rename σ r) hx

private theorem isHomogeneous_pow_sub_X {k σ : Type*} [CommRing k] (i j : σ) (N : ℕ) :
    ((MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ k) ^ N).IsHomogeneous N := by
  have hsub : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ k).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X k i).sub (MvPolynomial.isHomogeneous_X k j)
  simpa only [one_mul] using hsub.pow N

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The ideal `symmetricDiffIdeal k N` is homogeneous with respect to total degree. -/
theorem isHomogeneous_symmetricDiffIdeal (k : Type*) [CommRing k] (N : ℕ) :
    (symmetricDiffIdeal k N).IsHomogeneous (MvPolynomial.homogeneousSubmodule ℕ k) := by
  refine Ideal.homogeneous_span _ _ fun x hx ↦ ?_
  obtain ⟨i, j, rfl⟩ := hx
  exact ⟨N, isHomogeneous_pow_sub_X i j N⟩

/-- For `1 ≤ N` over a nontrivial commutative ring, `symmetricDiffIdeal k N` is a proper ideal. -/
theorem symmetricDiffIdeal_ne_top (k : Type*) [CommRing k] [Nontrivial k] {N : ℕ} (hN : 1 ≤ N) :
    symmetricDiffIdeal k N ≠ ⊤ := by
  intro htop
  have hmem : (1 : MvPolynomial ℕ k) ∈ symmetricDiffIdeal k N := by rw [htop]; trivial
  have hconst : ∀ f ∈ symmetricDiffIdeal k N, MvPolynomial.constantCoeff f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨i, j, rfl⟩ := hx; simp [zero_pow (by omega : N ≠ 0)]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [smul_eq_mul, hx]
  exact one_ne_zero (by simpa using hconst 1 hmem : (1 : k) = 0)

/-- Every monomial occurring in the support of an element of `symmetricDiffIdeal k N` has total
degree at least `N`. -/
theorem le_degree_of_mem_support_of_mem_symmetricDiffIdeal {k : Type*} [CommRing k] {N : ℕ}
    {f : MvPolynomial ℕ k} (hf : f ∈ symmetricDiffIdeal k N) {e : ℕ →₀ ℕ} (he : e ∈ f.support) :
    N ≤ e.degree := by
  induction hf using Submodule.span_induction generalizing e with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    have hdeg := (isHomogeneous_pow_sub_X (k := k) i j N).degree_eq_sum_deg_support he
    rw [Finsupp.degree_apply]; omega
  | zero => simp at he
  | add x y _ _ hx hy =>
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hex | hey
    · exact hx hex
    · exact hy hey
  | smul r x _ hx =>
    rw [smul_eq_mul] at he
    obtain ⟨e₁, _, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r x he)
    rw [map_add]; exact le_trans (hx he₂) (Nat.le_add_left _ _)

/-- Every homogeneous component of degree strictly less than `N` of an element of
`symmetricDiffIdeal k N` vanishes. -/
theorem homogeneousComponent_eq_zero_of_mem_symmetricDiffIdeal {k : Type*} [CommRing k] {N d : ℕ}
    {f : MvPolynomial ℕ k} (hf : f ∈ symmetricDiffIdeal k N) (hd : d < N) :
    MvPolynomial.homogeneousComponent d f = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero' d f fun _ he ↦
    ne_of_gt (lt_of_lt_of_le hd (le_degree_of_mem_support_of_mem_symmetricDiffIdeal hf he))

/-- Over a nontrivial commutative ring, $(x_i - x_j)^d \neq 0$ whenever $i \neq j$. -/
theorem pow_sub_X_ne_zero (k : Type*) [CommRing k] [Nontrivial k] {i j : ℕ} (hij : i ≠ j)
    (d : ℕ) : ((MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ℕ k) ^ d) ≠ 0 := by
  intro hzero
  have hev := congrArg (MvPolynomial.eval fun v : ℕ ↦ if v = i then (1 : k) else 0) hzero
  simp only [map_pow, map_sub, MvPolynomial.eval_X, ↓reduceIte, hij.symm, sub_zero, one_pow,
    map_zero] at hev
  exact one_ne_zero hev

/-- Over a nontrivial commutative ring, $(x_i - x_j)^d \notin I(N)$ whenever $i \neq j$ and
$d < N$. -/
theorem pow_sub_X_notMem_symmetricDiffIdeal (k : Type*) [CommRing k] [Nontrivial k]
    {N d i j : ℕ} (hij : i ≠ j) (hd : d < N) :
    ((MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ℕ k) ^ d) ∉ symmetricDiffIdeal k N := by
  intro hmem
  have hcomp := homogeneousComponent_eq_zero_of_mem_symmetricDiffIdeal hmem hd
  rw [MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_pow_sub_X i j d)] at hcomp
  exact pow_sub_X_ne_zero k hij d hcomp

/-! ### Four-Squares Difference Identity and the $N = 2$ Case -/

/-- Algebraic identity expressing $-2(X - Y)(Z - W)$ as an alternating linear combination of four
squares of pairwise differences. -/
theorem four_squares_diff_identity {R : Type*} [CommRing R] (X Y Z W : R) :
    (X - Z) ^ 2 - (Y - Z) ^ 2 - (X - W) ^ 2 + (Y - W) ^ 2 = -2 * (X - Y) * (Z - W) := by ring

/-- Over a field of characteristic zero, $(x_1 - x_2) \cdot \sigma(x_1 - x_2) \in I(2)$ for every
permutation $\sigma$ of `ℕ`. -/
theorem mul_rename_sub_mem_symmetricDiffIdeal_two (k : Type*) [Field k] [CharZero k]
    (σ : Equiv.Perm ℕ) :
    (MvPolynomial.X 1 - MvPolynomial.X 2) *
        MvPolynomial.rename σ (MvPolynomial.X 1 - MvPolynomial.X 2) ∈ symmetricDiffIdeal k 2 := by
  set X : MvPolynomial ℕ k := MvPolynomial.X 1
  set Y : MvPolynomial ℕ k := MvPolynomial.X 2
  set Z : MvPolynomial ℕ k := MvPolynomial.X (σ 1)
  set W : MvPolynomial ℕ k := MvPolynomial.X (σ 2)
  rw [show MvPolynomial.rename σ (X - Y) = Z - W by simp [X, Y, Z, W, map_sub]]
  have hsum : (X - Z) ^ 2 - (Y - Z) ^ 2 - (X - W) ^ 2 + (Y - W) ^ 2 ∈ symmetricDiffIdeal k 2 :=
    Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _
      (pow_sub_mem_symmetricDiffIdeal k 2 1 (σ 1)) (pow_sub_mem_symmetricDiffIdeal k 2 2 (σ 1)))
      (pow_sub_mem_symmetricDiffIdeal k 2 1 (σ 2))) (pow_sub_mem_symmetricDiffIdeal k 2 2 (σ 2))
  have h2ne : (-2 : k) ≠ 0 := by norm_num
  have hscale :
      MvPolynomial.C (-2 : k)⁻¹ * ((X - Z) ^ 2 - (Y - Z) ^ 2 - (X - W) ^ 2 + (Y - W) ^ 2) =
        (X - Y) * (Z - W) := by
    rw [four_squares_diff_identity, show (-2 : MvPolynomial ℕ k) = MvPolynomial.C (-2 : k) from
      by simpa using (map_ofNat (MvPolynomial.C : k →+* MvPolynomial ℕ k) 2).symm,
      ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
  rw [← hscale]; exact Ideal.mul_mem_left _ _ hsum

/-- Over a field of characteristic zero, the even difference ideal $I(2)$ is not
$\mathfrak{S}$-prime, witnessed by $f = g = x_1 - x_2$. -/
theorem not_isSPrime_symmetricDiffIdeal_two (k : Type*) [Field k] [CharZero k] :
    ¬ IsSPrime (symmetricDiffIdeal k 2) := by
  intro hprime
  have hmem : (MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial ℕ k) ∈
      symmetricDiffIdeal k 2 := by
    rcases hprime.2.2 _ _ (fun σ _ ↦ mul_rename_sub_mem_symmetricDiffIdeal_two k σ) with h | h <;>
      exact h
  exact pow_sub_X_notMem_symmetricDiffIdeal k (N := 2) (d := 1) (i := 1) (j := 2) (by decide)
    (by omega) (by simpa using hmem)

end Papers.arxiv_2112_10207
