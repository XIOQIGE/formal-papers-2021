module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Height Function of Finite Posets and Preordered Sets

This module formalizes the height function of finite partially ordered sets and finite preordered
sets under standard Lean axioms, corresponding to the height construction and the order-theoretic
properties (``) in `main.tex`
(`arXiv:2105.02355v1`).

For a finite partially ordered set $(\Omega', \preceq)$, the height $h'(x) \in \mathbb{N}$ of an
element $x \in \Omega'$ is defined by well-founded recursion on $<$ via
$$h'(x) = 1 + \sup \{h'(y) \mid y < x\}$$
(with $\sup \emptyset = 0$). We establish that this agrees with the recursive minimal-element
characterization (elements of height $1$ are the minimal elements of $\Omega'$, and elements of
height $n + 1$ are the minimal elements of
$\Omega' \setminus \{y \mid h'(y) \in \{1, \dots, n\}\}$), is strictly monotone with respect to $<$,
and satisfies the intermediate value property on $\{1, \dots, h'(x)\}$.

For a finite preordered set $(\Omega, \le)$, the height $h : \Omega \to \mathbb{N}$ is defined by
composing the canonical quotient map $\pi : \Omega \to \Omega / {\sim}$ onto the antisymmetrization
with $h'$. When $\Omega$ is nonempty, the image of $h$ is $\{1, 2, \ldots, a\}$ where $a$ is the
maximum height attained on $\Omega$.

## Main declarations

- `Papers.arxiv_2105_02355.posetHeight`, `Papers.arxiv_2105_02355.posetHeight_eq`: recursive
  height function on a finite partial order and its finitary supremum equation.
- `Papers.arxiv_2105_02355.one_le_posetHeight`, `Papers.arxiv_2105_02355.posetHeight_pos`,
  `Papers.arxiv_2105_02355.posetHeight_lt_of_lt`, `Papers.arxiv_2105_02355.posetHeight_mono`:
  positivity and strict/weak monotonicity of poset height.
- `Papers.arxiv_2105_02355.posetHeight_eq_one_iff`,
  `Papers.arxiv_2105_02355.posetHeight_eq_succ_iff`,
  `Papers.arxiv_2105_02355.posetHeight_eq_succ_iff_isMin`,
  `Papers.arxiv_2105_02355.exists_posetHeight_eq_of_le`: inductive minimal-element
  characterization and intermediate value property for poset height.
- `Papers.arxiv_2105_02355.preorderHeight`, `Papers.arxiv_2105_02355.preorderHeight_def`,
  `Papers.arxiv_2105_02355.one_le_preorderHeight`, `Papers.arxiv_2105_02355.preorderHeight_pos`,
  `Papers.arxiv_2105_02355.preorderHeight_mono`: height function on a finite preorder via
  antisymmetrization.
- `Papers.arxiv_2105_02355.preorderHeight_lt_of_le_of_not_le`,
  `Papers.arxiv_2105_02355.not_le_of_preorderHeight_lt`: order-theoretic comparison properties
  (``).
- `Papers.arxiv_2105_02355.preorderMaxHeight`,
  `Papers.arxiv_2105_02355.one_le_preorderMaxHeight`,
  `Papers.arxiv_2105_02355.preorderHeight_le_preorderMaxHeight`,
  `Papers.arxiv_2105_02355.exists_preorderHeight_eq`,
  `Papers.arxiv_2105_02355.mem_range_preorderHeight_iff`: maximum height and exact range
  $\{1, \dots, a\}$ on finite nonempty preordered sets.

## Source correspondence

- `main.tex`:
  - Height of a finite poset and finite preordered set: `posetHeight`, `posetHeight_eq`,
    `posetHeight_eq_one_iff`, `posetHeight_eq_succ_iff`, `posetHeight_eq_succ_iff_isMin`,
    `preorderHeight`, `preorderHeight_def`.
  - `` (order-theoretic part): `preorderHeight_lt_of_le_of_not_le`,
    `not_le_of_preorderHeight_lt`.
  - Image $\{1, 2, \ldots, a\}$ of the height function: `preorderMaxHeight`,
    `exists_preorderHeight_eq`, `mem_range_preorderHeight_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

/-- Finiteness of the antisymmetrization of a finite preordered set. -/
scoped instance instFiniteAntisymmetrization {α : Type*} [Preorder α] [Finite α] :
    Finite (Antisymmetrization α (· ≤ ·)) :=
  Finite.of_surjective (toAntisymmetrization (· ≤ ·)) Quotient.mk_surjective

/-- The height function $h' : \Omega' \to \mathbb{N}$ of a finite partial order $\Omega'$,
defined recursively by $h'(x) = 1 + \sup \{h'(y) \mid y < x\}$ (with $\sup \emptyset = 0$). -/
noncomputable def posetHeight {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] : Ω' → ℕ :=
  WellFounded.fix wellFounded_lt fun x ih =>
    1 + (@Finset.filter Ω' (· < x) (Classical.decPred _)
      (@Finset.univ Ω' (Fintype.ofFinite Ω'))).attach.sup fun y =>
        ih y.1 ((@Finset.mem_filter Ω' (· < x) (Classical.decPred _)
          (@Finset.univ Ω' (Fintype.ofFinite Ω')) y.1).mp y.2).2

/-- Recursive characterization of the poset height function: for any element $x$ of a finite
partial order $\Omega'$, $h'(x) = 1 + \sup_{y < x} h'(y)$. -/
theorem posetHeight_eq {Ω' : Type*} [PartialOrder Ω'] [Fintype Ω'] [DecidableLT Ω'] (x : Ω') :
    posetHeight x = 1 + (Finset.univ.filter (· < x)).sup posetHeight := by
  conv_lhs =>
    rw [posetHeight, WellFounded.fix_eq]
    dsimp only
  congr 1
  rw [Finset.sup_attach]
  refine Finset.sup_congr ?_ fun _ _ => rfl
  ext y
  simp

/-- Every element of a finite partial order has height at least $1$. -/
@[simp]
theorem one_le_posetHeight {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] (x : Ω') :
    1 ≤ posetHeight x := by
  classical
  have := Fintype.ofFinite Ω'
  rw [posetHeight_eq]
  exact Nat.le_add_right 1 _

/-- Every element of a finite partial order has strictly positive height. -/
theorem posetHeight_pos {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] (x : Ω') :
    0 < posetHeight x :=
  one_le_posetHeight x

/-- The height function of a finite partial order is strictly monotone with respect to `<`:
if $x < y$, then $h'(x) < h'(y)$. -/
theorem posetHeight_lt_of_lt {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] {x y : Ω'}
    (h : x < y) : posetHeight x < posetHeight y := by
  classical
  have := Fintype.ofFinite Ω'
  rw [posetHeight_eq y]
  have hle : posetHeight x ≤ (Finset.univ.filter (· < y)).sup posetHeight :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  omega

/-- The height function of a finite partial order is monotone: if $x \le y$, then
$h'(x) \le h'(y)$. -/
@[gcongr, mono]
theorem posetHeight_mono {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] :
    Monotone (posetHeight (Ω' := Ω')) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (posetHeight_lt_of_lt hlt).le

/-- An element $x$ of a finite partial order has height $1$ if and only if $x$ is minimal. -/
theorem posetHeight_eq_one_iff {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] (x : Ω') :
    posetHeight x = 1 ↔ IsMin x := by
  refine ⟨fun hx y hyx => ?_, fun hmin => ?_⟩
  · by_contra hxy
    have hlt := posetHeight_lt_of_lt (lt_iff_le_not_ge.mpr ⟨hyx, hxy⟩)
    have h1 := one_le_posetHeight y
    omega
  · classical
    have := Fintype.ofFinite Ω'
    rw [posetHeight_eq]
    have hemp : Finset.univ.filter (· < x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hyx
      exact hyx.not_ge (hmin hyx.le)
    simp [hemp]

/-- Recursive characterization of elements of height $n + 1$: an element $x$ of a finite partial
order $\Omega'$ has height $n + 1$ if and only if $x$ does not have height in $\{1, \dots, n\}$ and
is minimal among all elements of $\Omega'$ whose height is not in $\{1, \dots, n\}$. -/
theorem posetHeight_eq_succ_iff {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] (x : Ω') (n : ℕ) :
    posetHeight x = n + 1 ↔
      posetHeight x ∉ Finset.Icc 1 n ∧ ∀ y : Ω', posetHeight y ∉ Finset.Icc 1 n → ¬ (y < x) := by
  refine ⟨fun hx => ⟨?_, fun y hy hyx => ?_⟩, fun ⟨hx, hmin⟩ => ?_⟩
  · rw [Finset.mem_Icc, hx]
    omega
  · have h1 := one_le_posetHeight y
    rw [Finset.mem_Icc] at hy
    have hlt := posetHeight_lt_of_lt hyx
    omega
  · classical
    have := Fintype.ofFinite Ω'
    have h1x := one_le_posetHeight x
    rw [Finset.mem_Icc] at hx
    have hxeq := posetHeight_eq x
    have hsup : (Finset.univ.filter (· < x)).sup posetHeight ≤ n := by
      refine Finset.sup_le fun y hy => ?_
      have hyx : y < x := (Finset.mem_filter.mp hy).2
      have hymem : posetHeight y ∈ Finset.Icc 1 n := by
        by_contra hynot
        exact hmin y hynot hyx
      exact (Finset.mem_Icc.mp hymem).2
    omega

/-- Elements of height $n + 1$ in a finite partial order $\Omega'$ are precisely the minimal
elements of the induced poset $\{y \in \Omega' \mid h'(y) \notin \{1, \dots, n\}\}$. -/
theorem posetHeight_eq_succ_iff_isMin {Ω' : Type*} [PartialOrder Ω'] [Finite Ω']
    (x : Ω') (n : ℕ) :
    posetHeight x = n + 1 ↔
      ∃ hx : posetHeight x ∉ Finset.Icc 1 n,
        IsMin (⟨x, hx⟩ : { y : Ω' // posetHeight y ∉ Finset.Icc 1 n }) := by
  rw [posetHeight_eq_succ_iff]
  refine ⟨fun ⟨hx, hmin⟩ => ⟨hx, fun ⟨y, hy⟩ hyx => ?_⟩,
    fun ⟨hx, hmin⟩ => ⟨hx, fun y hy hyx => ?_⟩⟩
  · change x ≤ y
    by_contra hxy
    exact hmin y hy (lt_of_le_not_ge hyx hxy)
  · exact hyx.not_ge (@hmin ⟨y, hy⟩ hyx.le)

/-- Intermediate value property for poset height: if $x$ is an element of a finite partial order
and $1 \le k \le h'(x)$, then there exists an element $y$ of height $k$. -/
theorem exists_posetHeight_eq_of_le {Ω' : Type*} [PartialOrder Ω'] [Finite Ω'] {x : Ω'} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ posetHeight x) : ∃ y : Ω', posetHeight y = k := by
  refine WellFounded.fix wellFounded_lt
    (C := fun x => k ≤ posetHeight x → ∃ y : Ω', posetHeight y = k)
    (fun x ih hk2 => ?_) x hk2
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · exact ⟨x, rfl⟩
  · classical
    have := Fintype.ofFinite Ω'
    have hxeq := posetHeight_eq x
    have hsne : (Finset.univ.filter (· < x)).Nonempty := by
      by_contra hsemp
      rw [Finset.not_nonempty_iff_eq_empty] at hsemp
      simp [hsemp] at hxeq
      omega
    obtain ⟨z, hzs, hzmax⟩ :=
      Finset.exists_max_image (Finset.univ.filter (· < x)) posetHeight hsne
    have hzx : z < x := (Finset.mem_filter.mp hzs).2
    have hsup : (Finset.univ.filter (· < x)).sup posetHeight ≤ posetHeight z :=
      Finset.sup_le hzmax
    exact ih z hzx (by omega)

/-- The height function $h : \Omega \to \mathbb{N}$ of a finite preordered set $\Omega$, defined
by composing the canonical projection $\Omega \to \Omega / {\sim}$ onto the antisymmetrization
with `posetHeight`. -/
noncomputable def preorderHeight {Ω : Type*} [Preorder Ω] [Finite Ω] (ω : Ω) : ℕ :=
  posetHeight (toAntisymmetrization (· ≤ ·) ω)

/-- Definitional unfolding of `preorderHeight`. -/
theorem preorderHeight_def {Ω : Type*} [Preorder Ω] [Finite Ω] (ω : Ω) :
    preorderHeight ω = posetHeight (toAntisymmetrization (· ≤ ·) ω) :=
  rfl

/-- Every element of a finite preordered set has height at least $1$. -/
@[simp]
theorem one_le_preorderHeight {Ω : Type*} [Preorder Ω] [Finite Ω] (ω : Ω) :
    1 ≤ preorderHeight ω :=
  one_le_posetHeight (toAntisymmetrization (· ≤ ·) ω)

/-- Every element of a finite preordered set has strictly positive height. -/
theorem preorderHeight_pos {Ω : Type*} [Preorder Ω] [Finite Ω] (ω : Ω) :
    0 < preorderHeight ω :=
  one_le_preorderHeight ω

/-- The height function of a finite preordered set is monotone: if $\omega \le \omega'$, then
$h(\omega) \le h(\omega')$. -/
@[gcongr, mono]
theorem preorderHeight_mono {Ω : Type*} [Preorder Ω] [Finite Ω] :
    Monotone (preorderHeight (Ω := Ω)) :=
  posetHeight_mono.comp toAntisymmetrization_mono

/-- Strict monotonicity of the preorder height function on non-equivalent comparable elements:
if $\omega \le \omega'$ and $\omega' \not\le \omega$, then $h(\omega) < h(\omega')$. -/
theorem preorderHeight_lt_of_le_of_not_le {Ω : Type*} [Preorder Ω] [Finite Ω] {ω ω' : Ω}
    (h1 : ω ≤ ω') (h2 : ¬ ω' ≤ ω) : preorderHeight ω < preorderHeight ω' :=
  posetHeight_lt_of_lt
    (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr (lt_iff_le_not_ge.mpr ⟨h1, h2⟩))

/-- Contrapositive order reflection for the preorder height function: if $h(\omega) < h(\omega')$,
then $\omega' \not\le \omega$. -/
theorem not_le_of_preorderHeight_lt {Ω : Type*} [Preorder Ω] [Finite Ω] {ω ω' : Ω}
    (h : preorderHeight ω < preorderHeight ω') : ¬ ω' ≤ ω :=
  fun hle => h.not_ge (preorderHeight_mono hle)

/-- The maximum height attained on a finite nonempty preordered set $\Omega$. -/
noncomputable def preorderMaxHeight (Ω : Type*) [Preorder Ω] [Finite Ω] [Nonempty Ω] : ℕ :=
  (@Finset.univ Ω (Fintype.ofFinite Ω)).sup'
    (@Finset.univ_nonempty Ω (Fintype.ofFinite Ω) ‹Nonempty Ω›)
    (preorderHeight (Ω := Ω))

private lemma preorderMaxHeight_eq_fintype {Ω : Type*} [Preorder Ω] [Fintype Ω] [Nonempty Ω] :
    preorderMaxHeight Ω = Finset.univ.sup' Finset.univ_nonempty (preorderHeight (Ω := Ω)) :=
  congrArg (fun ft : Fintype Ω =>
    (@Finset.univ Ω ft).sup' (@Finset.univ_nonempty Ω ft ‹Nonempty Ω›) (preorderHeight (Ω := Ω)))
    (Subsingleton.elim _ _)

/-- Every element $\omega$ of a finite nonempty preordered set $\Omega$ has height at most
`preorderMaxHeight Ω`. -/
theorem preorderHeight_le_preorderMaxHeight {Ω : Type*} [Preorder Ω] [Finite Ω] [Nonempty Ω]
    (ω : Ω) : preorderHeight ω ≤ preorderMaxHeight Ω := by
  have := Fintype.ofFinite Ω
  rw [preorderMaxHeight_eq_fintype]
  exact Finset.le_sup' (f := preorderHeight) (Finset.mem_univ ω)

/-- The maximum height of a finite nonempty preordered set is at least $1$. -/
@[simp]
theorem one_le_preorderMaxHeight (Ω : Type*) [Preorder Ω] [Finite Ω] [Nonempty Ω] :
    1 ≤ preorderMaxHeight Ω := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact (one_le_preorderHeight ω).trans (preorderHeight_le_preorderMaxHeight ω)

/-- Surjectivity onto $\{1, \dots, M\}$ where $M$ is the maximum height of $\Omega$: for every
natural number $i$ with $1 \le i \le M$, there exists $\omega \in \Omega$ of height $i$. -/
theorem exists_preorderHeight_eq {Ω : Type*} [Preorder Ω] [Finite Ω] [Nonempty Ω] {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ preorderMaxHeight Ω) : ∃ ω : Ω, preorderHeight ω = i := by
  have := Fintype.ofFinite Ω
  rw [preorderMaxHeight_eq_fintype] at hi2
  obtain ⟨ω_max, _, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Ω)) (preorderHeight (Ω := Ω))
  rw [hmax] at hi2
  obtain ⟨y, hy⟩ := exists_posetHeight_eq_of_le hi1 hi2
  exact ⟨ofAntisymmetrization (· ≤ ·) y, by
    rw [preorderHeight_def, toAntisymmetrization_ofAntisymmetrization, hy]⟩

/-- Characterization of the image of the preorder height function: $i$ lies in the range of
`preorderHeight` on a finite nonempty preordered set $\Omega$ if and only if
$1 \le i \le \mathrm{preorderMaxHeight}\;\Omega$. -/
theorem mem_range_preorderHeight_iff {Ω : Type*} [Preorder Ω] [Finite Ω] [Nonempty Ω] (i : ℕ) :
    i ∈ Set.range (preorderHeight (Ω := Ω)) ↔ 1 ≤ i ∧ i ≤ preorderMaxHeight Ω :=
  ⟨fun ⟨ω, hω⟩ => hω ▸ ⟨one_le_preorderHeight ω, preorderHeight_le_preorderMaxHeight ω⟩,
    fun ⟨hi1, hi2⟩ => exists_preorderHeight_eq hi1 hi2⟩

end Papers.arxiv_2105_02355
