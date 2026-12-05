module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald S. Passman, "On the counterexamples
   to the unit conjecture for group rings", arXiv:2108.06570, https://arxiv.org/abs/2108.06570.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The Promislow Group, Normal Free Abelian Subgroup, and Endomorphisms

This module formalizes the group-theoretic structure of the Hantzsche–Wendt / Promislow group
$\mathfrak{G} = \langle a, b \mid (a^2)^b = a^{-2},\, (b^2)^a = b^{-2} \rangle$ together with its
normal free abelian subgroup $\mathfrak{H} = \langle x, y, z \rangle$ of rank $3$ and index $4$
(where $x = a^2$, $y = b^2$, $z = c^2$ for $c = a b$), its Klein four-group quotient
$\mathfrak{G}/\mathfrak{H}$, torsion-freeness of $\mathfrak{G}$, the doubly infinite family of
injective coset-fixing endomorphisms $\sigma_{t,w} : \mathfrak{G} \to \mathfrak{G}$
($a \mapsto z^w z^{-t} a$, $b \mapsto z^w b$), additional odd-power coset-fixing endomorphisms, and
the automorphisms of $\mathfrak{G}$ permuting the non-identity cosets $\mathfrak{H} a$,
$\mathfrak{H} b$, and $\mathfrak{H} c$ transitively.

## Main declarations

* `Papers.arxiv_2108_06570.PromislowGroup`: the presented group
  $\mathfrak{G} = \langle a, b \mid (a^2)^b = a^{-2},\, (b^2)^a = b^{-2} \rangle$ under
  standard Lean axioms.
* `Papers.arxiv_2108_06570.genA`, `genB`, `genC`, `genX`, `genY`, `genZ`: canonical elements
  $a, b, c = a b, x = a^2, y = b^2, z = c^2 \in \mathfrak{G}$.
* `Papers.arxiv_2108_06570.promislowLift`, `promislowHom_ext`: universal property of
  $\mathfrak{G}$.
* `Papers.arxiv_2108_06570.abelianSubgroup`: the normal subgroup
  $\mathfrak{H} = \langle x, y, z \rangle \triangleleft \mathfrak{G}$.
* `Papers.arxiv_2108_06570.normalFormMap`, `normalFormMap_bijective`: bijective coset normal-form
  map $(\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}) \times \mathrm{Fin}\,4 \to \mathfrak{G}$.
* `Papers.arxiv_2108_06570.abelianSubgroupEquiv`: isomorphism
  $\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}) \simeq^* \mathfrak{H}$.
* `Papers.arxiv_2108_06570.quotientAbelianSubgroupEquiv`, `abelianSubgroup_index`,
  `isKleinFour_quotient_abelianSubgroup`: index-$4$ Klein four-group quotient
  $\mathfrak{G}/\mathfrak{H} \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
  \mathbb{Z}/2\mathbb{Z})$.
* `Papers.arxiv_2108_06570.isMulTorsionFree_promislowGroup`: torsion-freeness of $\mathfrak{G}$.
* `Papers.arxiv_2108_06570.promislowEndo`, `promislowEndo_injective`,
  `promislowEndo_surjective_iff`: the injective endomorphisms $\sigma_{t,w} : \mathfrak{G} \to
  \mathfrak{G}$ and characterization of surjectivity ($t = 0 \lor t = 1$).
* `Papers.arxiv_2108_06570.swapABAut`, `swapBCAut`, `cycleCosetsAut`,
  `exists_aut_coset_transitive`: automorphisms permuting the three non-identity cosets of
  $\mathfrak{H}$ transitively.

## Source correspondence

* Presentation of $\mathfrak{G}$, normal free abelian subgroup $\mathfrak{H} = \langle x, y, z
  \rangle$ of index $4$, Klein four-group quotient $\mathfrak{G}/\mathfrak{H}$, coset
  representatives $1, a, b, c = a b$, and torsion-freeness: `main.tex`, lines 60–62, 71, 77.
* Endomorphisms $\sigma : \mathfrak{G} \to \mathfrak{G}$ ($a \mapsto z^w z^{-t} a$,
  $b \mapsto z^w b$), action on $c, x, y, z$, injectivity on $\mathfrak{H}$ and $\mathfrak{G}$, and
  non-surjectivity in general: `main.tex`, Proposition 2 proof, lines 158–173.
* Transitive coset-permuting automorphisms and additional coset-fixing endomorphisms: `main.tex`,
  lines 191–193.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Group Presentation and Universal Property -/

/-- The two-element generator alphabet $\{a, b\}$ for the Promislow group $\mathfrak{G}$. -/
inductive PromislowGen : Type
  | a
  | b
  deriving DecidableEq, Repr

instance instFintypePromislowGen : Fintype PromislowGen where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- The first defining relator $b^{-1} a^2 b a^2$ encoding $(a^2)^b = a^{-2}$. -/
def relAB : FreeGroup PromislowGen :=
  (FreeGroup.of .b)⁻¹ * (FreeGroup.of .a) ^ 2 * FreeGroup.of .b * (FreeGroup.of .a) ^ 2

theorem relAB_def :
    relAB =
      (FreeGroup.of .b)⁻¹ * (FreeGroup.of .a) ^ 2 * FreeGroup.of .b * (FreeGroup.of .a) ^ 2 := by
  rfl

/-- The second defining relator $a^{-1} b^2 a b^2$ encoding $(b^2)^a = b^{-2}$. -/
def relBA : FreeGroup PromislowGen :=
  (FreeGroup.of .a)⁻¹ * (FreeGroup.of .b) ^ 2 * FreeGroup.of .a * (FreeGroup.of .b) ^ 2

theorem relBA_def :
    relBA =
      (FreeGroup.of .a)⁻¹ * (FreeGroup.of .b) ^ 2 * FreeGroup.of .a * (FreeGroup.of .b) ^ 2 := by
  rfl

/-- The set of defining relators $\{b^{-1} a^2 b a^2,\, a^{-1} b^2 a b^2\}$ of $\mathfrak{G}$. -/
def promislowRels : Set (FreeGroup PromislowGen) :=
  {relAB, relBA}

theorem promislowRels_def : promislowRels = {relAB, relBA} := by rfl

/-- The Promislow (Hantzsche–Wendt) group
$\mathfrak{G} = \langle a, b \mid (a^2)^b = a^{-2},\, (b^2)^a = b^{-2} \rangle$. -/
abbrev PromislowGroup : Type :=
  PresentedGroup promislowRels

/-- The first canonical generator $a \in \mathfrak{G}$. -/
def genA : PromislowGroup := PresentedGroup.of .a

theorem genA_def : genA = PresentedGroup.of .a := by rfl

/-- The second canonical generator $b \in \mathfrak{G}$. -/
def genB : PromislowGroup := PresentedGroup.of .b

theorem genB_def : genB = PresentedGroup.of .b := by rfl

/-- The product coset representative $c = a b \in \mathfrak{G}$. -/
def genC : PromislowGroup := genA * genB

theorem genC_def : genC = genA * genB := by rfl

/-- The generator $x = a^2$ of the free abelian subgroup $\mathfrak{H}$. -/
def genX : PromislowGroup := genA ^ 2

theorem genX_def : genX = genA ^ 2 := by rfl

/-- The generator $y = b^2$ of the free abelian subgroup $\mathfrak{H}$. -/
def genY : PromislowGroup := genB ^ 2

theorem genY_def : genY = genB ^ 2 := by rfl

/-- The generator $z = c^2 = (a b)^2$ of the free abelian subgroup $\mathfrak{H}$. -/
def genZ : PromislowGroup := genC ^ 2

theorem genZ_def : genZ = genC ^ 2 := by rfl

/-- The defining relation $(a^2)^b = a^{-2}$, written $b^{-1} x b = x^{-1}$. -/
theorem conj_genB_genX : genB⁻¹ * genX * genB = genX⁻¹ := by
  have hrel : PresentedGroup.mk promislowRels relAB = 1 :=
    PresentedGroup.one_of_mem (by simp [promislowRels])
  simp only [relAB, map_mul, map_inv, map_pow] at hrel
  exact eq_inv_of_mul_eq_one_left hrel

/-- The defining relation $(b^2)^a = b^{-2}$, written $a^{-1} y a = y^{-1}$. -/
theorem conj_genA_genY : genA⁻¹ * genY * genA = genY⁻¹ := by
  have hrel : PresentedGroup.mk promislowRels relBA = 1 :=
    PresentedGroup.one_of_mem (by simp [promislowRels])
  simp only [relBA, map_mul, map_inv, map_pow] at hrel
  exact eq_inv_of_mul_eq_one_left hrel

private theorem conj_inv_of_conj {G : Type*} [Group G] {g u : G} (h : g⁻¹ * u * g = u⁻¹) :
    g * u * g⁻¹ = u⁻¹ := by
  have h' : g * u⁻¹ * g⁻¹ = u := by
    calc g * u⁻¹ * g⁻¹ = g * (g⁻¹ * u * g) * g⁻¹ := by rw [h]
      _ = u := by group
  calc g * u * g⁻¹ = (g * u⁻¹ * g⁻¹)⁻¹ := by group
    _ = u⁻¹ := by rw [h']

/-- Conjugation of $x$ by $b^{-1}$ also inverts $x$: $b x b^{-1} = x^{-1}$. -/
theorem conj_genB_inv_genX : genB * genX * genB⁻¹ = genX⁻¹ :=
  conj_inv_of_conj conj_genB_genX

/-- Conjugation of $y$ by $a^{-1}$ also inverts $y$: $a y a^{-1} = y^{-1}$. -/
theorem conj_genA_inv_genY : genA * genY * genA⁻¹ = genY⁻¹ :=
  conj_inv_of_conj conj_genA_genY

/-- Universal property of $\mathfrak{G}$: any pair of elements $g_a, g_b$ in a group $G$ satisfying
$g_b^{-1} g_a^2 g_b = (g_a^2)^{-1}$ and $g_a^{-1} g_b^2 g_a = (g_b^2)^{-1}$ determines a group
homomorphism $\mathfrak{G} \to^* G$ sending $a \mapsto g_a$ and $b \mapsto g_b$. -/
def promislowLift {G : Type*} [Group G] (ga gb : G)
    (hab : gb⁻¹ * ga ^ 2 * gb = (ga ^ 2)⁻¹)
    (hba : ga⁻¹ * gb ^ 2 * ga = (gb ^ 2)⁻¹) : PromislowGroup →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .a => ga | .b => gb) <| by
    rintro r (rfl | rfl)
    · simp only [relAB, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [hab, inv_mul_cancel]
    · simp only [relBA, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [hba, inv_mul_cancel]

@[simp, grind =]
theorem promislowLift_genA {G : Type*} [Group G] (ga gb : G)
    (hab : gb⁻¹ * ga ^ 2 * gb = (ga ^ 2)⁻¹) (hba : ga⁻¹ * gb ^ 2 * ga = (gb ^ 2)⁻¹) :
    promislowLift ga gb hab hba genA = ga :=
  PresentedGroup.toGroup.of _

@[simp, grind =]
theorem promislowLift_genB {G : Type*} [Group G] (ga gb : G)
    (hab : gb⁻¹ * ga ^ 2 * gb = (ga ^ 2)⁻¹) (hba : ga⁻¹ * gb ^ 2 * ga = (gb ^ 2)⁻¹) :
    promislowLift ga gb hab hba genB = gb :=
  PresentedGroup.toGroup.of _

/-- Two group homomorphisms out of $\mathfrak{G}$ agreeing on $a$ and $b$ are equal. -/
@[ext]
theorem promislowHom_ext {G : Type*} [Group G] {φ ψ : PromislowGroup →* G}
    (ha : φ genA = ψ genA) (hb : φ genB = ψ genB) : φ = ψ := by
  ext g; cases g
  · exact ha
  · exact hb

/-! ### 2. Commutativity of $x, y, z$, Conjugation Table, and Multiplication Rules -/

private theorem commute_sq_of_conj_inv {G : Type*} [Group G] {g u : G}
    (h : g⁻¹ * u * g = u⁻¹) : Commute u (g ^ 2) := by
  have h2 : (g ^ 2)⁻¹ * u * g ^ 2 = u := by
    calc (g ^ 2)⁻¹ * u * g ^ 2 = g⁻¹ * (g⁻¹ * u * g) * g := by simp only [sq]; group
      _ = g⁻¹ * u⁻¹ * g := by rw [h]
      _ = (g⁻¹ * u * g)⁻¹ := by group
      _ = u := by rw [h, inv_inv]
  change u * g ^ 2 = g ^ 2 * u
  calc u * g ^ 2 = g ^ 2 * ((g ^ 2)⁻¹ * u * g ^ 2) := by group
    _ = g ^ 2 * u := by rw [h2]

/-- The elements $x = a^2$ and $y = b^2$ commute in $\mathfrak{G}$. -/
theorem commute_genX_genY : Commute genX genY :=
  commute_sq_of_conj_inv conj_genB_genX

/-- In $\mathfrak{G}$, $(b a)^2 = z^{-1}$ where $z = (a b)^2$. -/
theorem genB_mul_genA_sq_eq_genZ_inv : genB * genA * genB * genA = genZ⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have hb : genB * genY⁻¹ = genB⁻¹ := by simp only [genY, sq]; group
  calc genZ * (genB * genA * genB * genA)
      = genA * genB * (genA * genY * genA⁻¹) * genX * genB * genA := by
          simp only [genZ, genC, genX, genY, sq]; group
    _ = genA * (genB * genY⁻¹ * genX * genB) * genA := by rw [conj_genA_inv_genY]; group
    _ = genA * genX⁻¹ * genA := by rw [hb, conj_genB_genX]
    _ = 1 := by simp only [genX, sq]; group

/-- Conjugation of $z = c^2$ by $a$ inverts $z$: $a^{-1} z a = z^{-1}$. -/
theorem conj_genA_genZ : genA⁻¹ * genZ * genA = genZ⁻¹ := by
  rw [← genB_mul_genA_sq_eq_genZ_inv]; simp only [genZ, genC, sq]; group

/-- Conjugation of $z$ by $a^{-1}$ also inverts $z$: $a z a^{-1} = z^{-1}$. -/
theorem conj_genA_inv_genZ : genA * genZ * genA⁻¹ = genZ⁻¹ :=
  conj_inv_of_conj conj_genA_genZ

/-- Conjugation of $z$ by $b^{-1}$ inverts $z$: $b z b^{-1} = z^{-1}$. -/
theorem conj_genB_inv_genZ : genB * genZ * genB⁻¹ = genZ⁻¹ := by
  rw [← genB_mul_genA_sq_eq_genZ_inv]; simp only [genZ, genC, sq]; group

/-- Conjugation of $z$ by $b$ inverts $z$: $b^{-1} z b = z^{-1}$. -/
theorem conj_genB_genZ : genB⁻¹ * genZ * genB = genZ⁻¹ := by
  have h := conj_inv_of_conj (g := genB⁻¹) (by simpa using conj_genB_inv_genZ)
  simpa using h

/-- The elements $x = a^2$ and $z = c^2$ commute in $\mathfrak{G}$. -/
theorem commute_genX_genZ : Commute genX genZ :=
  (commute_sq_of_conj_inv conj_genA_genZ).symm

/-- The elements $y = b^2$ and $z = c^2$ commute in $\mathfrak{G}$. -/
theorem commute_genY_genZ : Commute genY genZ :=
  (commute_sq_of_conj_inv conj_genB_genZ).symm

/-- Conjugation of $x$ by $c = a b$ inverts $x$: $c^{-1} x c = x^{-1}$. -/
theorem conj_genC_genX : genC⁻¹ * genX * genC = genX⁻¹ := by
  have ha : genA⁻¹ * genX * genA = genX := by simp only [genX, sq]; group
  calc genC⁻¹ * genX * genC = genB⁻¹ * (genA⁻¹ * genX * genA) * genB := by simp only [genC]; group
    _ = genX⁻¹ := by rw [ha, conj_genB_genX]

/-- Conjugation of $y$ by $c = a b$ inverts $y$: $c^{-1} y c = y^{-1}$. -/
theorem conj_genC_genY : genC⁻¹ * genY * genC = genY⁻¹ := by
  have hb : genB⁻¹ * genY⁻¹ * genB = genY⁻¹ := by simp only [genY, sq]; group
  calc genC⁻¹ * genY * genC = genB⁻¹ * (genA⁻¹ * genY * genA) * genB := by simp only [genC]; group
    _ = genY⁻¹ := by rw [conj_genA_genY, hb]

/-- Conjugation of $z = c^2$ by $c$ fixes $z$: $c^{-1} z c = z$. -/
theorem conj_genC_genZ : genC⁻¹ * genZ * genC = genZ := by
  simp only [genZ, sq]; group

private theorem conj_zpow_of_conj_inv {G : Type*} [Group G] {g u : G}
    (h : g⁻¹ * u * g = u⁻¹) (k : ℤ) : g⁻¹ * u ^ k * g = u ^ (-k) := by
  have h' : g⁻¹ * u * (g⁻¹)⁻¹ = u⁻¹ := by simpa only [inv_inv] using h
  have hk := (conj_zpow (a := g⁻¹) (b := u) (i := k)).symm.trans (congrArg (· ^ k) h')
  simpa only [inv_inv, inv_zpow', zpow_neg] using hk

private theorem mul_zpow_of_conj_inv {G : Type*} [Group G] {g u : G}
    (h : g⁻¹ * u * g = u⁻¹) (k : ℤ) : g * u ^ k = u ^ (-k) * g := by
  have hk := conj_zpow_of_conj_inv h (-k)
  calc g * u ^ k = g * (g⁻¹ * u ^ (-k) * g) := by rw [hk, neg_neg]
    _ = u ^ (-k) * g := by group

private theorem zpow_mul_of_conj_inv {G : Type*} [Group G] {g u : G}
    (h : g⁻¹ * u * g = u⁻¹) (k : ℤ) : u ^ k * g = g * u ^ (-k) := by
  simpa using (mul_zpow_of_conj_inv h (-k)).symm

/-- Integer powers of $x = a^2$ commute with $a$. -/
theorem genA_mul_genX_zpow (i : ℤ) : genA * genX ^ i = genX ^ i * genA := by
  have hc : Commute genA genX := by change genA * genA ^ 2 = genA ^ 2 * genA; group
  exact (hc.zpow_right i).eq

theorem genB_mul_genX_zpow (i : ℤ) : genB * genX ^ i = genX ^ (-i) * genB :=
  mul_zpow_of_conj_inv conj_genB_genX i

theorem genC_mul_genX_zpow (i : ℤ) : genC * genX ^ i = genX ^ (-i) * genC :=
  mul_zpow_of_conj_inv conj_genC_genX i

theorem genA_mul_genY_zpow (j : ℤ) : genA * genY ^ j = genY ^ (-j) * genA :=
  mul_zpow_of_conj_inv conj_genA_genY j

/-- Integer powers of $y = b^2$ commute with $b$. -/
theorem genB_mul_genY_zpow (j : ℤ) : genB * genY ^ j = genY ^ j * genB := by
  have hc : Commute genB genY := by change genB * genB ^ 2 = genB ^ 2 * genB; group
  exact (hc.zpow_right j).eq

theorem genC_mul_genY_zpow (j : ℤ) : genC * genY ^ j = genY ^ (-j) * genC :=
  mul_zpow_of_conj_inv conj_genC_genY j

theorem conj_genA_genZ_zpow (k : ℤ) : genA⁻¹ * genZ ^ k * genA = genZ ^ (-k) :=
  conj_zpow_of_conj_inv conj_genA_genZ k

theorem genA_mul_genZ_zpow (k : ℤ) : genA * genZ ^ k = genZ ^ (-k) * genA :=
  mul_zpow_of_conj_inv conj_genA_genZ k

theorem genZ_zpow_mul_genA (k : ℤ) : genZ ^ k * genA = genA * genZ ^ (-k) :=
  zpow_mul_of_conj_inv conj_genA_genZ k

theorem conj_genB_genZ_zpow (k : ℤ) : genB⁻¹ * genZ ^ k * genB = genZ ^ (-k) :=
  conj_zpow_of_conj_inv conj_genB_genZ k

theorem genB_mul_genZ_zpow (k : ℤ) : genB * genZ ^ k = genZ ^ (-k) * genB :=
  mul_zpow_of_conj_inv conj_genB_genZ k

theorem genZ_zpow_mul_genB (k : ℤ) : genZ ^ k * genB = genB * genZ ^ (-k) :=
  zpow_mul_of_conj_inv conj_genB_genZ k

/-- Integer powers of $z = c^2$ commute with $c$. -/
theorem genC_mul_genZ_zpow (k : ℤ) : genC * genZ ^ k = genZ ^ k * genC := by
  have hc : Commute genC genZ := by change genC * genC ^ 2 = genC ^ 2 * genC; group
  exact (hc.zpow_right k).eq

theorem genZ_zpow_mul_genC (k : ℤ) : genZ ^ k * genC = genC * genZ ^ k :=
  (genC_mul_genZ_zpow k).symm

theorem genA_mul_genA : genA * genA = genX := (sq genA).symm
theorem genB_mul_genB : genB * genB = genY := (sq genB).symm
theorem genC_mul_genC : genC * genC = genZ := (sq genC).symm
theorem genA_mul_genB : genA * genB = genC := by rfl

/-- Right-coset multiplication rule $b a = x^{-1} y z^{-1} c$. -/
theorem genB_mul_genA : genB * genA = genX⁻¹ * genY * genZ⁻¹ * genC := by
  have hzc : genZ⁻¹ * genC = genB⁻¹ * genA⁻¹ := by simp only [genZ, genC, sq]; group
  have hxb : genX⁻¹ * genB = genB * genX := by
    simpa using (zpow_mul_of_conj_inv conj_genB_genX (-1)).trans (by simp)
  calc genB * genA = (genB * genX) * genA⁻¹ := by simp only [genX, sq]; group
    _ = genX⁻¹ * genB * genA⁻¹ := by rw [← hxb]
    _ = genX⁻¹ * genY * (genB⁻¹ * genA⁻¹) := by simp only [genY, sq]; group
    _ = genX⁻¹ * genY * genZ⁻¹ * genC := by rw [← hzc]; group

/-- Right-coset multiplication rule $c a = y^{-1} z b$. -/
theorem genC_mul_genA : genC * genA = genY⁻¹ * genZ * genB := by
  have hcy : genY⁻¹ * genC = genC * genY := by
    simpa using (zpow_mul_of_conj_inv conj_genC_genY (-1)).trans (by simp)
  have hay : genY * genA = genA * genY⁻¹ := by simpa using zpow_mul_of_conj_inv conj_genA_genY 1
  calc genC * genA = genC * (genA * genY⁻¹) * genY := by group
    _ = (genC * genY) * genA * genY := by rw [← hay]; group
    _ = genY⁻¹ * genC * genA * (genB * genB) := by rw [← hcy, ← genB_mul_genB]
    _ = genY⁻¹ * genZ * genB := by simp only [genZ, genC, sq]; group

/-- Right-coset multiplication rule $c b = y^{-1} a$. -/
theorem genC_mul_genB : genC * genB = genY⁻¹ * genA := by
  have hay : genA * genY = genY⁻¹ * genA := by simpa using mul_zpow_of_conj_inv conj_genA_genY 1
  calc genC * genB = genA * (genB * genB) := by simp only [genC, mul_assoc]
    _ = genY⁻¹ * genA := by rw [genB_mul_genB, hay]

/-- Right-coset multiplication rule $a c = x b$. -/
theorem genA_mul_genC : genA * genC = genX * genB := by
  calc genA * genC = (genA * genA) * genB := by simp only [genC, mul_assoc]
    _ = genX * genB := by rw [genA_mul_genA]

/-- Right-coset multiplication rule $b c = x^{-1} z^{-1} a$. -/
theorem genB_mul_genC : genB * genC = genX⁻¹ * genZ⁻¹ * genA := by
  have hyz : genZ⁻¹ * genY⁻¹ = genY⁻¹ * genZ⁻¹ :=
    (commute_genY_genZ.inv_left.inv_right.symm).eq
  calc genB * genC = (genB * genA) * genB := by simp only [genC, mul_assoc]
    _ = genX⁻¹ * genY * genZ⁻¹ * (genC * genB) := by rw [genB_mul_genA]; group
    _ = genX⁻¹ * genY * (genZ⁻¹ * genY⁻¹) * genA := by rw [genC_mul_genB]; group
    _ = genX⁻¹ * genZ⁻¹ * genA := by rw [hyz]; group

/-! ### 3. Normal Free Abelian Subgroup, Normal Form, Quotient, and Torsion-Freeness -/

/-- Monomial element $x^i y^j z^k \in \mathfrak{G}$ for $(i, j, k) \in \mathbb{Z}^3$. -/
def abelianElem (i j k : ℤ) : PromislowGroup :=
  genX ^ i * genY ^ j * genZ ^ k

theorem abelianElem_def (i j k : ℤ) : abelianElem i j k = genX ^ i * genY ^ j * genZ ^ k := by
  rfl

@[simp, grind =]
theorem abelianElem_zero : abelianElem 0 0 0 = 1 := by simp [abelianElem]

theorem abelianElem_one_zero_zero : abelianElem 1 0 0 = genX := by simp [abelianElem]
theorem abelianElem_zero_one_zero : abelianElem 0 1 0 = genY := by simp [abelianElem]
theorem abelianElem_zero_zero_one : abelianElem 0 0 1 = genZ := by simp [abelianElem]

/-- Multiplication rule $x^{i_1} y^{j_1} z^{k_1} \cdot x^{i_2} y^{j_2} z^{k_2} =
x^{i_1+i_2} y^{j_1+j_2} z^{k_1+k_2}$. -/
theorem abelianElem_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    abelianElem i₁ j₁ k₁ * abelianElem i₂ j₂ k₂ =
      abelianElem (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := by
  have hzx : genZ ^ k₁ * genX ^ i₂ = genX ^ i₂ * genZ ^ k₁ :=
    ((commute_genX_genZ.zpow_left i₂).zpow_right k₁).symm.eq
  have hyx : genY ^ j₁ * genX ^ i₂ = genX ^ i₂ * genY ^ j₁ :=
    ((commute_genX_genY.zpow_left i₂).zpow_right j₁).symm.eq
  have hzy : genZ ^ k₁ * genY ^ j₂ = genY ^ j₂ * genZ ^ k₁ :=
    ((commute_genY_genZ.zpow_left j₂).zpow_right k₁).symm.eq
  calc abelianElem i₁ j₁ k₁ * abelianElem i₂ j₂ k₂
      = genX ^ i₁ * genY ^ j₁ * (genZ ^ k₁ * genX ^ i₂) * genY ^ j₂ * genZ ^ k₂ := by
          simp only [abelianElem]; group
    _ = genX ^ i₁ * (genY ^ j₁ * genX ^ i₂) * (genZ ^ k₁ * genY ^ j₂) * genZ ^ k₂ := by
          rw [hzx]; group
    _ = (genX ^ i₁ * genX ^ i₂) * (genY ^ j₁ * genY ^ j₂) * (genZ ^ k₁ * genZ ^ k₂) := by
          rw [hyx, hzy]; group
    _ = abelianElem (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := by simp only [abelianElem, zpow_add]

theorem abelianElem_add (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    abelianElem (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) =
      abelianElem i₁ j₁ k₁ * abelianElem i₂ j₂ k₂ :=
  (abelianElem_mul i₁ j₁ k₁ i₂ j₂ k₂).symm

theorem abelianElem_inv (i j k : ℤ) :
    (abelianElem i j k)⁻¹ = abelianElem (-i) (-j) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [abelianElem_mul]; simp

theorem abelianElem_neg (i j k : ℤ) :
    abelianElem (-i) (-j) (-k) = (abelianElem i j k)⁻¹ :=
  (abelianElem_inv i j k).symm

theorem abelianElem_comm (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    Commute (abelianElem i₁ j₁ k₁) (abelianElem i₂ j₂ k₂) := by
  change abelianElem i₁ j₁ k₁ * abelianElem i₂ j₂ k₂ =
    abelianElem i₂ j₂ k₂ * abelianElem i₁ j₁ k₁
  rw [abelianElem_mul, abelianElem_mul, add_comm i₁, add_comm j₁, add_comm k₁]

theorem genA_mul_abelianElem (i j k : ℤ) :
    genA * abelianElem i j k = abelianElem i (-j) (-k) * genA := by
  calc genA * abelianElem i j k = (genA * genX ^ i) * genY ^ j * genZ ^ k := by
        simp only [abelianElem, mul_assoc]
    _ = genX ^ i * (genA * genY ^ j) * genZ ^ k := by rw [genA_mul_genX_zpow]; group
    _ = genX ^ i * genY ^ (-j) * (genA * genZ ^ k) := by rw [genA_mul_genY_zpow]; group
    _ = abelianElem i (-j) (-k) * genA := by rw [genA_mul_genZ_zpow]; simp [abelianElem, mul_assoc]

theorem genB_mul_abelianElem (i j k : ℤ) :
    genB * abelianElem i j k = abelianElem (-i) j (-k) * genB := by
  calc genB * abelianElem i j k = (genB * genX ^ i) * genY ^ j * genZ ^ k := by
        simp only [abelianElem, mul_assoc]
    _ = genX ^ (-i) * (genB * genY ^ j) * genZ ^ k := by rw [genB_mul_genX_zpow]; group
    _ = genX ^ (-i) * genY ^ j * (genB * genZ ^ k) := by rw [genB_mul_genY_zpow]; group
    _ = abelianElem (-i) j (-k) * genB := by rw [genB_mul_genZ_zpow]; simp [abelianElem, mul_assoc]

theorem genC_mul_abelianElem (i j k : ℤ) :
    genC * abelianElem i j k = abelianElem (-i) (-j) k * genC := by
  calc genC * abelianElem i j k = (genC * genX ^ i) * genY ^ j * genZ ^ k := by
        simp only [abelianElem, mul_assoc]
    _ = genX ^ (-i) * (genC * genY ^ j) * genZ ^ k := by rw [genC_mul_genX_zpow]; group
    _ = genX ^ (-i) * genY ^ (-j) * (genC * genZ ^ k) := by rw [genC_mul_genY_zpow]; group
    _ = abelianElem (-i) (-j) k * genC := by rw [genC_mul_genZ_zpow]; simp [abelianElem, mul_assoc]

theorem conj_genA_abelianElem (i j k : ℤ) :
    genA⁻¹ * abelianElem i j k * genA = abelianElem i (-j) (-k) := by
  calc genA⁻¹ * abelianElem i j k * genA
      = genA⁻¹ * (genA * abelianElem i (-j) (-k)) := by
          have h := genA_mul_abelianElem i (-j) (-k)
          simp only [neg_neg] at h
          rw [mul_assoc, ← h]
    _ = abelianElem i (-j) (-k) := by group

theorem conj_genB_abelianElem (i j k : ℤ) :
    genB⁻¹ * abelianElem i j k * genB = abelianElem (-i) j (-k) := by
  calc genB⁻¹ * abelianElem i j k * genB
      = genB⁻¹ * (genB * abelianElem (-i) j (-k)) := by
          have h := genB_mul_abelianElem (-i) j (-k)
          simp only [neg_neg] at h
          rw [mul_assoc, ← h]
    _ = abelianElem (-i) j (-k) := by group

theorem conj_genC_abelianElem (i j k : ℤ) :
    genC⁻¹ * abelianElem i j k * genC = abelianElem (-i) (-j) k := by
  calc genC⁻¹ * abelianElem i j k * genC
      = genC⁻¹ * (genC * abelianElem (-i) (-j) k) := by
          have h := genC_mul_abelianElem (-i) (-j) k
          simp only [neg_neg] at h
          rw [mul_assoc, ← h]
    _ = abelianElem (-i) (-j) k := by group

/-- The subgroup $\mathfrak{H} = \langle x, y, z \rangle \le \mathfrak{G}$. -/
def abelianSubgroup : Subgroup PromislowGroup :=
  Subgroup.closure {genX, genY, genZ}

theorem abelianSubgroup_def : abelianSubgroup = Subgroup.closure {genX, genY, genZ} := by rfl

theorem genX_mem_abelianSubgroup : genX ∈ abelianSubgroup := Subgroup.subset_closure (by simp)
theorem genY_mem_abelianSubgroup : genY ∈ abelianSubgroup := Subgroup.subset_closure (by simp)
theorem genZ_mem_abelianSubgroup : genZ ∈ abelianSubgroup := Subgroup.subset_closure (by simp)

theorem abelianElem_mem_abelianSubgroup (i j k : ℤ) :
    abelianElem i j k ∈ abelianSubgroup :=
  mul_mem (mul_mem (zpow_mem genX_mem_abelianSubgroup i) (zpow_mem genY_mem_abelianSubgroup j))
    (zpow_mem genZ_mem_abelianSubgroup k)

/-- An element of $\mathfrak{G}$ belongs to $\mathfrak{H}$ if and only if it has the form
$x^i y^j z^k$ for integers $i, j, k$. -/
theorem mem_abelianSubgroup_iff (g : PromislowGroup) :
    g ∈ abelianSubgroup ↔ ∃ i j k : ℤ, g = abelianElem i j k := by
  constructor
  · intro hg
    let S : Subgroup PromislowGroup :=
      { carrier := { u | ∃ i j k : ℤ, u = abelianElem i j k }
        one_mem' := ⟨0, 0, 0, abelianElem_zero.symm⟩
        mul_mem' := fun ⟨i₁, j₁, k₁, h₁⟩ ⟨i₂, j₂, k₂, h₂⟩ ↦
          ⟨i₁ + i₂, j₁ + j₂, k₁ + k₂, by rw [h₁, h₂, abelianElem_mul]⟩
        inv_mem' := fun ⟨i, j, k, h⟩ ↦ ⟨-i, -j, -k, by rw [h, abelianElem_inv]⟩ }
    have hle : abelianSubgroup ≤ S := by
      rw [abelianSubgroup, Subgroup.closure_le]
      rintro u (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, abelianElem_one_zero_zero.symm⟩
      · exact ⟨0, 1, 0, abelianElem_zero_one_zero.symm⟩
      · exact ⟨0, 0, 1, abelianElem_zero_zero_one.symm⟩
    exact hle hg
  · rintro ⟨i, j, k, rfl⟩
    exact abelianElem_mem_abelianSubgroup i j k

/-- Multiplication in $\mathfrak{H}$ is commutative. -/
theorem abelianSubgroup_mul_comm (u v : abelianSubgroup) : u * v = v * u := by
  rcases (mem_abelianSubgroup_iff u.1).mp u.2 with ⟨i₁, j₁, k₁, hu⟩
  rcases (mem_abelianSubgroup_iff v.1).mp v.2 with ⟨i₂, j₂, k₂, hv⟩
  ext; change u.1 * v.1 = v.1 * u.1; rw [hu, hv]
  exact (abelianElem_comm i₁ j₁ k₁ i₂ j₂ k₂).eq

instance instIsMulCommutativeAbelianSubgroup : IsMulCommutative abelianSubgroup :=
  ⟨⟨abelianSubgroup_mul_comm⟩⟩

/-- The canonical four right-coset representatives $(1, a, b, c)$ of $\mathfrak{H}$ in
$\mathfrak{G}$. -/
def promislowCosetRep : Fin 4 → PromislowGroup :=
  ![1, genA, genB, genC]

@[simp, grind =] theorem promislowCosetRep_zero : promislowCosetRep 0 = 1 := by rfl
@[simp, grind =] theorem promislowCosetRep_one : promislowCosetRep 1 = genA := by rfl
@[simp, grind =] theorem promislowCosetRep_two : promislowCosetRep 2 = genB := by rfl
@[simp, grind =] theorem promislowCosetRep_three : promislowCosetRep 3 = genC := by rfl

@[elab_as_elim]
private theorem fin4_cases {P : Fin 4 → Prop} (m : Fin 4)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : P m :=
  match m with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- The coset normal-form map $((i, j, k), m) \mapsto x^i y^j z^k r_m$ into $\mathfrak{G}$. -/
def normalFormMap : (ℤ × ℤ × ℤ) × Fin 4 → PromislowGroup :=
  fun ⟨⟨i, j, k⟩, m⟩ ↦ abelianElem i j k * promislowCosetRep m

@[simp, grind =]
theorem normalFormMap_apply (i j k : ℤ) (m : Fin 4) :
    normalFormMap ⟨⟨i, j, k⟩, m⟩ = abelianElem i j k * promislowCosetRep m := by rfl

private theorem mul_abelianElem_mem_range_normalFormMap {g : PromislowGroup}
    (hg : g ∈ Set.range normalFormMap) (i' j' k' : ℤ) :
    g * abelianElem i' j' k' ∈ Set.range normalFormMap := by
  rcases hg with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  induction m using fin4_cases
  · exact ⟨⟨⟨i + i', j + j', k + k'⟩, 0⟩, by simp [abelianElem_mul]⟩
  · refine ⟨⟨⟨i + i', j - j', k - k'⟩, 1⟩, ?_⟩
    simp only [normalFormMap_apply, promislowCosetRep_one]
    rw [mul_assoc, genA_mul_abelianElem, ← mul_assoc, abelianElem_mul]
    simp only [sub_eq_add_neg]
  · refine ⟨⟨⟨i - i', j + j', k - k'⟩, 2⟩, ?_⟩
    simp only [normalFormMap_apply, promislowCosetRep_two]
    rw [mul_assoc, genB_mul_abelianElem, ← mul_assoc, abelianElem_mul]
    simp only [sub_eq_add_neg]
  · refine ⟨⟨⟨i - i', j - j', k + k'⟩, 3⟩, ?_⟩
    simp only [normalFormMap_apply, promislowCosetRep_three]
    rw [mul_assoc, genC_mul_abelianElem, ← mul_assoc, abelianElem_mul]
    simp only [sub_eq_add_neg]

private theorem mul_genA_mem_range_normalFormMap {g : PromislowGroup}
    (hg : g ∈ Set.range normalFormMap) : g * genA ∈ Set.range normalFormMap := by
  rcases hg with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  induction m using fin4_cases
  · exact ⟨⟨⟨i, j, k⟩, 1⟩, by simp⟩
  · refine ⟨⟨⟨i + 1, j, k⟩, 0⟩, ?_⟩
    simp only [normalFormMap_apply, promislowCosetRep_zero, promislowCosetRep_one, mul_one]
    rw [mul_assoc, genA_mul_genA, ← abelianElem_one_zero_zero, abelianElem_mul, add_zero, add_zero]
  · refine ⟨⟨⟨i - 1, j + 1, k - 1⟩, 3⟩, ?_⟩
    have hba : genB * genA = abelianElem (-1) 1 (-1) * genC := by
      simpa [abelianElem] using genB_mul_genA
    simp only [normalFormMap_apply, promislowCosetRep_three, promislowCosetRep_two]
    rw [mul_assoc, hba, ← mul_assoc, abelianElem_mul]
    simp only [sub_eq_add_neg]
  · refine ⟨⟨⟨i, j - 1, k + 1⟩, 2⟩, ?_⟩
    have hca : genC * genA = abelianElem 0 (-1) 1 * genB := by
      simpa [abelianElem] using genC_mul_genA
    simp only [normalFormMap_apply, promislowCosetRep_two, promislowCosetRep_three]
    rw [mul_assoc, hca, ← mul_assoc, abelianElem_mul, add_zero]
    simp only [sub_eq_add_neg]

private theorem mul_genB_mem_range_normalFormMap {g : PromislowGroup}
    (hg : g ∈ Set.range normalFormMap) : g * genB ∈ Set.range normalFormMap := by
  rcases hg with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  induction m using fin4_cases
  · exact ⟨⟨⟨i, j, k⟩, 2⟩, by simp⟩
  · exact ⟨⟨⟨i, j, k⟩, 3⟩, by simp [genC, mul_assoc]⟩
  · refine ⟨⟨⟨i, j + 1, k⟩, 0⟩, ?_⟩
    simp only [normalFormMap_apply, promislowCosetRep_zero, promislowCosetRep_two, mul_one]
    rw [mul_assoc, genB_mul_genB, ← abelianElem_zero_one_zero, abelianElem_mul, add_zero, add_zero]
  · refine ⟨⟨⟨i, j - 1, k⟩, 1⟩, ?_⟩
    have hcb : genC * genB = abelianElem 0 (-1) 0 * genA := by
      simpa [abelianElem] using genC_mul_genB
    simp only [normalFormMap_apply, promislowCosetRep_one, promislowCosetRep_three]
    rw [mul_assoc, hcb, ← mul_assoc, abelianElem_mul, add_zero, add_zero]
    simp only [sub_eq_add_neg]

/-- Surjectivity of the coset normal-form map onto $\mathfrak{G}$. -/
theorem normalFormMap_surjective : Function.Surjective normalFormMap := by
  let stab : Subgroup PromislowGroup :=
    { carrier := { u | ∀ g ∈ Set.range normalFormMap,
          g * u ∈ Set.range normalFormMap ∧ g * u⁻¹ ∈ Set.range normalFormMap }
      one_mem' := fun g hg ↦ ⟨by simpa using hg, by simpa using hg⟩
      mul_mem' := fun {u₁ u₂} hu₁ hu₂ g hg ↦
        ⟨by rw [← mul_assoc]; exact (hu₂ _ (hu₁ g hg).1).1,
         by rw [mul_inv_rev, ← mul_assoc]; exact (hu₁ _ (hu₂ g hg).2).2⟩
      inv_mem' := fun {u} hu g hg ↦ by simpa using (hu g hg).symm }
  have hgen : ∀ j : PromislowGen, PresentedGroup.of j ∈ stab := by
    intro j; cases j
    · intro g hg
      change g * genA ∈ Set.range normalFormMap ∧ g * genA⁻¹ ∈ Set.range normalFormMap
      have ha_inv : genA⁻¹ = genA * abelianElem (-1) 0 0 := by
        simp only [abelianElem, genX, sq]; group
      exact ⟨mul_genA_mem_range_normalFormMap hg, by
        rw [ha_inv, ← mul_assoc]
        exact mul_abelianElem_mem_range_normalFormMap
          (mul_genA_mem_range_normalFormMap hg) (-1) 0 0⟩
    · intro g hg
      change g * genB ∈ Set.range normalFormMap ∧ g * genB⁻¹ ∈ Set.range normalFormMap
      have hb_inv : genB⁻¹ = genB * abelianElem 0 (-1) 0 := by
        simp only [abelianElem, genY, sq]; group
      exact ⟨mul_genB_mem_range_normalFormMap hg, by
        rw [hb_inv, ← mul_assoc]
        exact mul_abelianElem_mem_range_normalFormMap
          (mul_genB_mem_range_normalFormMap hg) 0 (-1) 0⟩
  intro g
  have h1 : (1 : PromislowGroup) ∈ Set.range normalFormMap := ⟨⟨⟨0, 0, 0⟩, 0⟩, by simp⟩
  simpa using (PresentedGroup.generated_by promislowRels stab hgen g 1 h1).1

/-! #### Crystallographic permutation representation for normal-form injectivity -/

private def permA : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.1 + 1, -p.2.1, 1 - p.2.2)
  invFun p := (p.1 - 1, -p.2.1, 1 - p.2.2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private def permB : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (1 - p.1, p.2.1 + 1, -p.2.2)
  invFun p := (1 - p.1, p.2.1 - 1, -p.2.2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private def transPerm (u v w : ℤ) : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.1 + u, p.2.1 + v, p.2.2 + w)
  invFun p := (p.1 - u, p.2.1 - v, p.2.2 - w)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private def transHom : Multiplicative (ℤ × ℤ × ℤ) →* Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun q := transPerm q.toAdd.1 q.toAdd.2.1 q.toAdd.2.2
  map_one' := by ext p <;> simp [transPerm]
  map_mul' q₁ q₂ := by ext p <;> dsimp [transPerm] <;> omega

private def hwAction : PromislowGroup →* Equiv.Perm (ℤ × ℤ × ℤ) :=
  promislowLift permA permB
    (by
      ext p <;>
        simp only [sq, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, permA, permB,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] <;>
        omega)
    (by
      ext p <;>
        simp only [sq, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, permA, permB,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] <;>
        omega)

private theorem hwAction_abelianElem (i j k : ℤ) :
    hwAction (abelianElem i j k) = transPerm (2 * i) (2 * j) (2 * k) := by
  have hx : hwAction genX = transHom (.ofAdd (2, 0, 0)) := by
    ext p <;>
      simp only [genX, sq, map_mul, hwAction, promislowLift_genA, Equiv.Perm.mul_apply, permA,
        transHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, transPerm, Equiv.coe_fn_mk] <;>
      omega
  have hy : hwAction genY = transHom (.ofAdd (0, 2, 0)) := by
    ext p <;>
      simp only [genY, sq, map_mul, hwAction, promislowLift_genB, Equiv.Perm.mul_apply, permB,
        transHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, transPerm, Equiv.coe_fn_mk] <;>
      omega
  have hz : hwAction genZ = transHom (.ofAdd (0, 0, 2)) := by
    ext p <;>
      simp only [genZ, genC, sq, map_mul, hwAction, promislowLift_genA, promislowLift_genB,
        Equiv.Perm.mul_apply, permA, permB, transHom, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd, transPerm, Equiv.coe_fn_mk] <;>
      omega
  have hmap : hwAction (abelianElem i j k) = transHom (.ofAdd (2 * i, 2 * j, 2 * k)) := by
    rw [abelianElem, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hx, hy, hz,
      ← transHom.map_zpow, ← transHom.map_zpow, ← transHom.map_zpow, ← transHom.map_mul,
      ← transHom.map_mul]
    congr 1
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_add]
    congr 1
    ext <;> dsimp <;> omega
  rw [hmap]; rfl

private theorem hwAction_normalForm_zero (i j k : ℤ) (m : Fin 4) :
    hwAction (normalFormMap ⟨⟨i, j, k⟩, m⟩) (0, 0, 0) =
      match m with
      | ⟨0, _⟩ => (2 * i, 2 * j, 2 * k)
      | ⟨1, _⟩ => (2 * i + 1, 2 * j, 2 * k + 1)
      | ⟨2, _⟩ => (2 * i + 1, 2 * j + 1, 2 * k)
      | ⟨3, _⟩ => (2 * i + 2, 2 * j - 1, 2 * k + 1) := by
  induction m using fin4_cases
  · simp [hwAction_abelianElem, transPerm]
  · rw [normalFormMap_apply, map_mul, Equiv.Perm.mul_apply, hwAction_abelianElem]
    simp only [promislowCosetRep_one, hwAction, promislowLift_genA, permA, transPerm,
      Equiv.coe_fn_mk]
    dsimp; ext <;> dsimp <;> omega
  · rw [normalFormMap_apply, map_mul, Equiv.Perm.mul_apply, hwAction_abelianElem]
    simp only [promislowCosetRep_two, hwAction, promislowLift_genB, permB, transPerm,
      Equiv.coe_fn_mk]
    dsimp; ext <;> dsimp <;> omega
  · rw [normalFormMap_apply, map_mul, Equiv.Perm.mul_apply, hwAction_abelianElem]
    simp only [promislowCosetRep_three, genC, map_mul, Equiv.Perm.mul_apply, hwAction,
      promislowLift_genA, promislowLift_genB, permA, permB, transPerm, Equiv.coe_fn_mk]
    dsimp; ext <;> dsimp <;> omega

/-- Injectivity of the coset normal-form map via the faithful crystallographic action on
$\mathbb{Z}^3$. -/
theorem normalFormMap_injective : Function.Injective normalFormMap := by
  rintro ⟨⟨i₁, j₁, k₁⟩, m₁⟩ ⟨⟨i₂, j₂, k₂⟩, m₂⟩ h
  have hact := congrArg (fun g ↦ hwAction g (0, 0, 0)) h
  rw [hwAction_normalForm_zero, hwAction_normalForm_zero] at hact
  revert hact
  induction m₁ using fin4_cases <;> induction m₂ using fin4_cases
  all_goals
    intro hact
    dsimp at hact
    simp only [Prod.mk.injEq] at hact ⊢
    first | exact ⟨⟨by omega, by omega, by omega⟩, trivial⟩ | (exfalso; omega)

/-- Bijectivity of the coset normal-form map
$(\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}) \times \mathrm{Fin}\,4 \to \mathfrak{G}$. -/
theorem normalFormMap_bijective : Function.Bijective normalFormMap :=
  ⟨normalFormMap_injective, normalFormMap_surjective⟩

/-- Equivalence between $(\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}) \times \mathrm{Fin}\,4$
and $\mathfrak{G}$ given by the coset normal form. -/
noncomputable def normalFormEquiv : (ℤ × ℤ × ℤ) × Fin 4 ≃ PromislowGroup :=
  Equiv.ofBijective normalFormMap normalFormMap_bijective

@[simp, grind =]
theorem normalFormEquiv_apply (p : (ℤ × ℤ × ℤ) × Fin 4) :
    normalFormEquiv p = normalFormMap p := by rfl

theorem normalFormMap_mem_abelianSubgroup_iff (i j k : ℤ) (m : Fin 4) :
    normalFormMap ⟨⟨i, j, k⟩, m⟩ ∈ abelianSubgroup ↔ m = 0 := by
  rw [mem_abelianSubgroup_iff]
  constructor
  · rintro ⟨i', j', k', h⟩
    have hinj : normalFormMap ⟨⟨i, j, k⟩, m⟩ = normalFormMap ⟨⟨i', j', k'⟩, 0⟩ := by simpa using h
    exact congrArg Prod.snd (normalFormMap_injective hinj)
  · rintro rfl; exact ⟨i, j, k, by simp⟩

/-- Injectivity of the free abelian parameterization $(i, j, k) \mapsto x^i y^j z^k$. -/
theorem abelianElem_injective :
    Function.Injective (fun p : ℤ × ℤ × ℤ ↦ abelianElem p.1 p.2.1 p.2.2) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hinj : normalFormMap ⟨⟨i₁, j₁, k₁⟩, 0⟩ = normalFormMap ⟨⟨i₂, j₂, k₂⟩, 0⟩ := by simpa using h
  exact congrArg Prod.fst (normalFormMap_injective hinj)

/-- The subgroup $\mathfrak{H} = \langle x, y, z \rangle$ is isomorphic to the free abelian group
$\mathbb{Z}^3$. -/
noncomputable def abelianSubgroupEquiv :
    Multiplicative (ℤ × ℤ × ℤ) ≃* abelianSubgroup :=
  MulEquiv.ofBijective
    (MonoidHom.mk'
      (fun q ↦
        ⟨abelianElem q.toAdd.1 q.toAdd.2.1 q.toAdd.2.2,
          abelianElem_mem_abelianSubgroup _ _ _⟩)
      (fun _ _ ↦ by ext; exact (abelianElem_mul _ _ _ _ _ _).symm))
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (abelianElem_injective (Subtype.ext_iff.mp h)),
     fun ⟨g, hg⟩ ↦ by
       rcases (mem_abelianSubgroup_iff g).mp hg with ⟨i, j, k, rfl⟩
       exact ⟨Multiplicative.ofAdd (i, j, k), rfl⟩⟩

@[simp, grind =]
theorem coe_abelianSubgroupEquiv_ofAdd (i j k : ℤ) :
    (abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k)) : PromislowGroup) =
      abelianElem i j k := by rfl

/-- Right-coset decomposition bijection $\mathfrak{H} \times \mathrm{Fin}\,4 \to \mathfrak{G}$,
$(h, m) \mapsto h r_m$. -/
theorem promislowCosetRep_mul_bijective :
    Function.Bijective
      (fun p : abelianSubgroup × Fin 4 ↦ (p.1 : PromislowGroup) * promislowCosetRep p.2) := by
  let e : (ℤ × ℤ × ℤ) × Fin 4 ≃ abelianSubgroup × Fin 4 :=
    Equiv.prodCongr (Multiplicative.ofAdd.trans abelianSubgroupEquiv.toEquiv) (Equiv.refl (Fin 4))
  have hcomp :
      (fun p : abelianSubgroup × Fin 4 ↦ (p.1 : PromislowGroup) * promislowCosetRep p.2) ∘ e =
        normalFormMap := by
    funext ⟨⟨i, j, k⟩, m⟩; simp [e]
  exact (e.bijective.of_comp_iff _).mp (hcomp.symm ▸ normalFormMap_bijective)

/-- Right-coset decomposition equivalence $\mathfrak{H} \times \mathrm{Fin}\,4 \simeq
\mathfrak{G}$. -/
noncomputable def promislowSubgroupNormalFormEquiv :
    abelianSubgroup × Fin 4 ≃ PromislowGroup :=
  Equiv.ofBijective _ promislowCosetRep_mul_bijective

@[simp, grind =]
theorem promislowSubgroupNormalFormEquiv_apply (h : abelianSubgroup) (m : Fin 4) :
    promislowSubgroupNormalFormEquiv (h, m) = (h : PromislowGroup) * promislowCosetRep m := by rfl

/-- The canonical Klein four-group quotient homomorphism
$\mathfrak{G} \to^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$
sending $a \mapsto (1, 0)$ and $b \mapsto (0, 1)$. -/
def parityHom : PromislowGroup →* Multiplicative (ZMod 2 × ZMod 2) :=
  promislowLift (.ofAdd (1, 0)) (.ofAdd (0, 1)) (by decide) (by decide)

@[simp, grind =] theorem parityHom_genA : parityHom genA = .ofAdd (1, 0) :=
  promislowLift_genA _ _ _ _

@[simp, grind =] theorem parityHom_genB : parityHom genB = .ofAdd (0, 1) :=
  promislowLift_genB _ _ _ _

@[simp, grind =] theorem parityHom_genC : parityHom genC = .ofAdd (1, 1) := by
  simp [genC, ← ofAdd_add]

@[simp, grind =] theorem parityHom_genX : parityHom genX = 1 := by
  simp only [genX, sq, map_mul, parityHom_genA, ← ofAdd_add]; decide

@[simp, grind =] theorem parityHom_genY : parityHom genY = 1 := by
  simp only [genY, sq, map_mul, parityHom_genB, ← ofAdd_add]; decide

@[simp, grind =] theorem parityHom_genZ : parityHom genZ = 1 := by
  simp only [genZ, sq, map_mul, parityHom_genC, ← ofAdd_add]; decide

@[simp, grind =] theorem parityHom_abelianElem (i j k : ℤ) :
    parityHom (abelianElem i j k) = 1 := by simp [abelianElem]

theorem parityHom_surjective : Function.Surjective parityHom := by
  intro q
  rcases Multiplicative.ofAdd.surjective q with ⟨⟨u, v⟩, rfl⟩
  fin_cases u <;> fin_cases v
  · exact ⟨1, by simp only [map_one]; decide⟩
  · exact ⟨genB, by simp only [parityHom_genB]; decide⟩
  · exact ⟨genA, by simp only [parityHom_genA]; decide⟩
  · exact ⟨genC, by simp only [parityHom_genC]; decide⟩

/-- The kernel of `parityHom` is precisely the subgroup $\mathfrak{H}$. -/
theorem ker_parityHom : parityHom.ker = abelianSubgroup := by
  ext g
  rcases normalFormMap_surjective g with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  rw [MonoidHom.mem_ker, normalFormMap_mem_abelianSubgroup_iff, normalFormMap_apply, map_mul,
    parityHom_abelianElem, one_mul]
  induction m using fin4_cases <;> simp

/-- The free abelian subgroup $\mathfrak{H}$ is normal in $\mathfrak{G}$. -/
instance instNormalAbelianSubgroup : abelianSubgroup.Normal := by
  rw [← ker_parityHom]; infer_instance

/-- Explicit isomorphism between $\mathfrak{G}/\mathfrak{H}$ and the Klein four-group
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def quotientAbelianSubgroupEquiv :
    PromislowGroup ⧸ abelianSubgroup ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  (QuotientGroup.congr abelianSubgroup parityHom.ker (MulEquiv.refl PromislowGroup)
    (by simp [ker_parityHom])).trans
    (QuotientGroup.quotientKerEquivOfSurjective parityHom parityHom_surjective)

@[simp, grind =]
theorem quotientAbelianSubgroupEquiv_mk (g : PromislowGroup) :
    quotientAbelianSubgroupEquiv (g : PromislowGroup ⧸ abelianSubgroup) = parityHom g := by rfl

/-- The subgroup $\mathfrak{H}$ has index $4$ in $\mathfrak{G}$. -/
theorem abelianSubgroup_index : abelianSubgroup.index = 4 := by
  change Nat.card (PromislowGroup ⧸ abelianSubgroup) = 4
  rw [Nat.card_congr quotientAbelianSubgroupEquiv.toEquiv]
  exact IsKleinFour.card_four

instance instFiniteIndexAbelianSubgroup : abelianSubgroup.FiniteIndex :=
  ⟨by rw [abelianSubgroup_index]; decide⟩

/-- The quotient $\mathfrak{G}/\mathfrak{H}$ is a Klein four-group. -/
instance isKleinFour_quotient_abelianSubgroup :
    IsKleinFour (PromislowGroup ⧸ abelianSubgroup) where
  card_four := abelianSubgroup_index
  exponent_two := by
    rw [Monoid.exponent_eq_of_mulEquiv quotientAbelianSubgroupEquiv]
    exact IsKleinFour.exponent_two

/-- The map $m \mapsto \mathfrak{H} r_m$ is a bijection from $\mathrm{Fin}\,4$ onto
$\mathfrak{G}/\mathfrak{H}$. -/
theorem promislowCosetRep_quotient_bijective :
    Function.Bijective
      (fun m : Fin 4 ↦ (promislowCosetRep m : PromislowGroup ⧸ abelianSubgroup)) := by
  have hf :
      Function.Bijective
        (Multiplicative.toAdd ∘ quotientAbelianSubgroupEquiv ∘
          fun m : Fin 4 ↦ (promislowCosetRep m : PromislowGroup ⧸ abelianSubgroup)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro m₁ m₂
    induction m₁ using fin4_cases <;> induction m₂ using fin4_cases
    all_goals intro h; simp only [Function.comp_apply, quotientAbelianSubgroupEquiv_mk,
      promislowCosetRep_zero, promislowCosetRep_one, promislowCosetRep_two,
      promislowCosetRep_three, map_one, parityHom_genA, parityHom_genB, parityHom_genC,
      toAdd_one, toAdd_ofAdd] at h
    all_goals try rfl
    all_goals revert h; decide
  refine ⟨fun _ _ h ↦ hf.1 (congrArg (Multiplicative.toAdd ∘ quotientAbelianSubgroupEquiv) h),
    fun q ↦ ?_⟩
  rcases hf.2 (Multiplicative.toAdd (quotientAbelianSubgroupEquiv q)) with ⟨m, hm⟩
  exact ⟨m, quotientAbelianSubgroupEquiv.injective (Multiplicative.toAdd.injective hm)⟩

/-- In $\mathfrak{G}$, $g^2 = 1$ implies $g = 1$. -/
theorem sq_eq_one_iff_promislowGroup (g : PromislowGroup) : g ^ 2 = 1 ↔ g = 1 := by
  refine ⟨fun hsq ↦ ?_, fun hg ↦ by simp [hg]⟩
  rcases normalFormMap_surjective g with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  revert hsq
  induction m using fin4_cases <;> intro hsq
  · have h0 : normalFormMap ⟨⟨2 * i, 2 * j, 2 * k⟩, 0⟩ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by
      calc normalFormMap ⟨⟨2 * i, 2 * j, 2 * k⟩, 0⟩
          = abelianElem i j k * abelianElem i j k := by simp [abelianElem_mul, two_mul]
        _ = (normalFormMap ⟨⟨i, j, k⟩, 0⟩) ^ 2 := by simp [sq]
        _ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by simpa using hsq
    have hinj := congrArg Prod.fst (normalFormMap_injective h0)
    simp only [Prod.mk.injEq] at hinj
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [hi, hj, hk]
  · have h1 : normalFormMap ⟨⟨2 * i + 1, 0, 0⟩, 0⟩ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by
      calc normalFormMap ⟨⟨2 * i + 1, 0, 0⟩, 0⟩
          = abelianElem i j k * abelianElem i (-j) (-k) * genX := by
              simp only [normalFormMap_apply, promislowCosetRep_zero, mul_one,
                ← abelianElem_one_zero_zero, abelianElem_mul]
              congr 1 <;> omega
        _ = abelianElem i j k * (genA * abelianElem i j k) * genA := by
              rw [genA_mul_abelianElem, ← genA_mul_genA]; group
        _ = (normalFormMap ⟨⟨i, j, k⟩, 1⟩) ^ 2 := by
              simp only [normalFormMap_apply, sq, promislowCosetRep_one]; group
        _ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by simpa using hsq
    have hinj := congrArg (fun p ↦ p.1.1) (normalFormMap_injective h1)
    dsimp at hinj; omega
  · have h2 : normalFormMap ⟨⟨0, 2 * j + 1, 0⟩, 0⟩ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by
      calc normalFormMap ⟨⟨0, 2 * j + 1, 0⟩, 0⟩
          = abelianElem i j k * abelianElem (-i) j (-k) * genY := by
              simp only [normalFormMap_apply, promislowCosetRep_zero, mul_one,
                ← abelianElem_zero_one_zero, abelianElem_mul]
              congr 1 <;> omega
        _ = abelianElem i j k * (genB * abelianElem i j k) * genB := by
              rw [genB_mul_abelianElem, ← genB_mul_genB]; group
        _ = (normalFormMap ⟨⟨i, j, k⟩, 2⟩) ^ 2 := by
              simp only [normalFormMap_apply, sq, promislowCosetRep_two]; group
        _ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by simpa using hsq
    have hinj := congrArg (fun p ↦ p.1.2.1) (normalFormMap_injective h2)
    dsimp at hinj; omega
  · have h3 : normalFormMap ⟨⟨0, 0, 2 * k + 1⟩, 0⟩ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by
      calc normalFormMap ⟨⟨0, 0, 2 * k + 1⟩, 0⟩
          = abelianElem i j k * abelianElem (-i) (-j) k * genZ := by
              simp only [normalFormMap_apply, promislowCosetRep_zero, mul_one,
                ← abelianElem_zero_zero_one, abelianElem_mul]
              congr 1 <;> omega
        _ = abelianElem i j k * (genC * abelianElem i j k) * genC := by
              rw [genC_mul_abelianElem, ← genC_mul_genC]; group
        _ = (normalFormMap ⟨⟨i, j, k⟩, 3⟩) ^ 2 := by
              simp only [normalFormMap_apply, sq, promislowCosetRep_three]; group
        _ = normalFormMap ⟨⟨0, 0, 0⟩, 0⟩ := by simpa using hsq
    have hinj := congrArg (fun p ↦ p.1.2.2) (normalFormMap_injective h3)
    dsimp at hinj; omega

/-- The Promislow group $\mathfrak{G}$ is torsion-free. -/
instance isMulTorsionFree_promislowGroup : IsMulTorsionFree PromislowGroup where
  eq_of_pow_eq_pow_of_commute n hn u v huv huvn := by
    have hpow : (u * v⁻¹) ^ n = 1 := by rw [huv.inv_right.mul_pow, inv_pow, huvn, mul_inv_cancel]
    set g := u * v⁻¹
    have hg2_mem : g ^ 2 ∈ abelianSubgroup := by
      rw [← ker_parityHom, MonoidHom.mem_ker, map_pow, sq]
      exact IsKleinFour.mul_self (parityHom g)
    rcases (mem_abelianSubgroup_iff (g ^ 2)).mp hg2_mem with ⟨i, j, k, hg2⟩
    have hg2n : (g ^ 2) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    have hq : (Multiplicative.ofAdd (i, j, k)) ^ n = 1 := by
      apply abelianSubgroupEquiv.injective
      rw [map_pow, map_one]; ext; simpa [← hg2] using hg2n
    have hq0 : Multiplicative.ofAdd (i, j, k) = 1 := (pow_eq_one_iff_left hn).mp hq
    have hg2_eq : g ^ 2 = 1 := by
      have := congrArg (fun x : abelianSubgroup ↦ (x : PromislowGroup))
        (congrArg abelianSubgroupEquiv hq0)
      simpa [← hg2] using this
    exact eq_of_mul_inv_eq_one ((sq_eq_one_iff_promislowGroup g).mp hg2_eq)

/-! ### 4. Endomorphisms $\sigma_{t,w}$ and Additional Coset-Fixing Endomorphisms -/

private theorem endo_ga_sq (t w : ℤ) : (genZ ^ w * genZ ^ (-t) * genA) ^ 2 = genX := by
  calc (genZ ^ w * genZ ^ (-t) * genA) ^ 2
      = genZ ^ (w + -t) * (genA * genZ ^ (w + -t)) * genA := by simp only [sq, ← zpow_add]; group
    _ = genZ ^ (w + -t) * genZ ^ (-(w + -t)) * (genA * genA) := by rw [genA_mul_genZ_zpow]; group
    _ = genX := by rw [genA_mul_genA]; group

private theorem endo_gb_sq (w : ℤ) : (genZ ^ w * genB) ^ 2 = genY := by
  calc (genZ ^ w * genB) ^ 2 = genZ ^ w * (genB * genZ ^ w) * genB := by simp only [sq]; group
    _ = genZ ^ w * genZ ^ (-w) * (genB * genB) := by rw [genB_mul_genZ_zpow]; group
    _ = genY := by rw [genB_mul_genB]; group

/-- The group endomorphism $\sigma_{t,w} : \mathfrak{G} \to^* \mathfrak{G}$ sending
$a \mapsto z^w z^{-t} a$ and $b \mapsto z^w b$. -/
def promislowEndo (t w : ℤ) : PromislowGroup →* PromislowGroup :=
  promislowLift (genZ ^ w * genZ ^ (-t) * genA) (genZ ^ w * genB)
    (by
      rw [endo_ga_sq]
      have hc := (commute_genX_genZ.zpow_right w).eq
      have hzx : genZ ^ (-w) * genX * genZ ^ w = genX := by
        calc genZ ^ (-w) * genX * genZ ^ w = genZ ^ (-w) * (genX * genZ ^ w) := by group
          _ = genZ ^ (-w) * (genZ ^ w * genX) := by rw [hc]
          _ = genX := by group
      calc (genZ ^ w * genB)⁻¹ * genX * (genZ ^ w * genB)
          = genB⁻¹ * (genZ ^ (-w) * genX * genZ ^ w) * genB := by group
        _ = genX⁻¹ := by rw [hzx, conj_genB_genX])
    (by
      rw [endo_gb_sq]
      have hc := (commute_genY_genZ.zpow_right (w + -t)).eq
      have hzy : genZ ^ (-(w + -t)) * genY * genZ ^ (w + -t) = genY := by
        calc genZ ^ (-(w + -t)) * genY * genZ ^ (w + -t)
            = genZ ^ (-(w + -t)) * (genY * genZ ^ (w + -t)) := by group
          _ = genZ ^ (-(w + -t)) * (genZ ^ (w + -t) * genY) := by rw [hc]
          _ = genY := by group
      calc (genZ ^ w * genZ ^ (-t) * genA)⁻¹ * genY * (genZ ^ w * genZ ^ (-t) * genA)
          = genA⁻¹ * (genZ ^ (-(w + -t)) * genY * genZ ^ (w + -t)) * genA := by group
        _ = genY⁻¹ := by rw [hzy, conj_genA_genY])

@[simp, grind =] theorem promislowEndo_genA (t w : ℤ) :
    promislowEndo t w genA = genZ ^ w * genZ ^ (-t) * genA := promislowLift_genA _ _ _ _

@[simp, grind =] theorem promislowEndo_genB (t w : ℤ) :
    promislowEndo t w genB = genZ ^ w * genB := promislowLift_genB _ _ _ _

@[simp, grind =] theorem promislowEndo_genC (t w : ℤ) :
    promislowEndo t w genC = genZ ^ (-t) * genC := by
  calc promislowEndo t w genC
      = (genZ ^ w * genZ ^ (-t)) * (genA * genZ ^ w) * genB := by
          simp only [genC, map_mul, promislowEndo_genA, promislowEndo_genB]; group
    _ = (genZ ^ w * genZ ^ (-t) * genZ ^ (-w)) * genC := by
          rw [genA_mul_genZ_zpow]; simp only [genC]; group
    _ = genZ ^ (-t) * genC := by simp only [← zpow_add]; congr 2; omega

@[simp, grind =] theorem promislowEndo_genX (t w : ℤ) :
    promislowEndo t w genX = genX := by simpa [genX] using endo_ga_sq t w

@[simp, grind =] theorem promislowEndo_genY (t w : ℤ) :
    promislowEndo t w genY = genY := by simpa [genY] using endo_gb_sq w

@[simp, grind =] theorem promislowEndo_genZ (t w : ℤ) :
    promislowEndo t w genZ = genZ ^ (1 - 2 * t) := by
  calc promislowEndo t w genZ = (genZ ^ (-t) * genC) ^ 2 := by simp [genZ]
    _ = genZ ^ (-t) * (genC * genZ ^ (-t)) * genC := by simp only [sq]; group
    _ = (genZ ^ (-t) * genZ ^ (-t)) * (genC * genC) := by rw [genC_mul_genZ_zpow]; group
    _ = genZ ^ (-t + -t) * genZ ^ (1 : ℤ) := by rw [genC_mul_genC, ← zpow_add, zpow_one]
    _ = genZ ^ (1 - 2 * t) := by rw [← zpow_add]; congr 1; omega

@[simp, grind =] theorem promislowEndo_abelianElem (t w i j k : ℤ) :
    promislowEndo t w (abelianElem i j k) = abelianElem i j ((1 - 2 * t) * k) := by
  simp [abelianElem, ← zpow_mul]

@[simp, grind =] theorem promislowEndo_zero_zero :
    promislowEndo 0 0 = MonoidHom.id PromislowGroup := by ext <;> simp

private def endoZShift (t w : ℤ) : Fin 4 → ℤ :=
  ![0, w - t, w, -t]

private theorem promislowEndo_normalFormMap (t w i j k : ℤ) (m : Fin 4) :
    promislowEndo t w (normalFormMap ⟨⟨i, j, k⟩, m⟩) =
      normalFormMap ⟨⟨i, j, (1 - 2 * t) * k + endoZShift t w m⟩, m⟩ := by
  induction m using fin4_cases
  · simp [endoZShift]
  · simp only [normalFormMap_apply, promislowCosetRep_one, map_mul, promislowEndo_abelianElem,
      promislowEndo_genA, endoZShift, Matrix.cons_val_one, Matrix.cons_val_zero]
    calc abelianElem i j ((1 - 2 * t) * k) * (genZ ^ w * genZ ^ (-t) * genA)
        = abelianElem i j ((1 - 2 * t) * k) * abelianElem 0 0 (w - t) * genA := by
            simp only [abelianElem, zpow_zero, one_mul, ← zpow_add, sub_eq_add_neg]; group
      _ = abelianElem i j ((1 - 2 * t) * k + (w - t)) * genA := by
            rw [abelianElem_mul, add_zero, add_zero]
  · simp only [normalFormMap_apply, promislowCosetRep_two, map_mul, promislowEndo_abelianElem,
      promislowEndo_genB, endoZShift, Matrix.cons_val_two]
    calc abelianElem i j ((1 - 2 * t) * k) * (genZ ^ w * genB)
        = abelianElem i j ((1 - 2 * t) * k) * abelianElem 0 0 w * genB := by
            simp only [abelianElem, zpow_zero, one_mul]; group
      _ = abelianElem i j ((1 - 2 * t) * k + w) * genB := by
            rw [abelianElem_mul, add_zero, add_zero]
  · have h3 : endoZShift t w 3 = -t := rfl
    simp only [normalFormMap_apply, promislowCosetRep_three, map_mul, promislowEndo_abelianElem,
      promislowEndo_genC, h3]
    calc abelianElem i j ((1 - 2 * t) * k) * (genZ ^ (-t) * genC)
        = abelianElem i j ((1 - 2 * t) * k) * abelianElem 0 0 (-t) * genC := by
            simp only [abelianElem, zpow_zero, one_mul]; group
      _ = abelianElem i j ((1 - 2 * t) * k + -t) * genC := by
            rw [abelianElem_mul, add_zero, add_zero]

/-- For all $t, w \in \mathbb{Z}$, $\sigma_{t,w}(g) \in \mathfrak{H} \iff g \in \mathfrak{H}$. -/
@[simp, grind =]
theorem promislowEndo_mem_abelianSubgroup_iff (t w : ℤ) (g : PromislowGroup) :
    promislowEndo t w g ∈ abelianSubgroup ↔ g ∈ abelianSubgroup := by
  rcases normalFormMap_surjective g with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  rw [promislowEndo_normalFormMap, normalFormMap_mem_abelianSubgroup_iff,
    normalFormMap_mem_abelianSubgroup_iff]

/-- Every endomorphism $\sigma_{t,w}$ fixes each coset of $\mathfrak{H}$ in $\mathfrak{G}$. -/
@[simp, grind =]
theorem promislowEndo_quotient_mk (t w : ℤ) (g : PromislowGroup) :
    (promislowEndo t w g : PromislowGroup ⧸ abelianSubgroup) =
      (g : PromislowGroup ⧸ abelianSubgroup) := by
  apply quotientAbelianSubgroupEquiv.injective
  have hcomp : parityHom.comp (promislowEndo t w) = parityHom := by ext <;> simp
  exact DFunLike.congr_fun hcomp g

/-- For every pair of integers $t, w$, the endomorphism $\sigma_{t,w} : \mathfrak{G} \to^*
\mathfrak{G}$ is injective. -/
theorem promislowEndo_injective (t w : ℤ) : Function.Injective (promislowEndo t w) := by
  intro g₁ g₂ h
  rcases normalFormMap_surjective g₁ with ⟨⟨⟨i₁, j₁, k₁⟩, m₁⟩, rfl⟩
  rcases normalFormMap_surjective g₂ with ⟨⟨⟨i₂, j₂, k₂⟩, m₂⟩, rfl⟩
  rw [promislowEndo_normalFormMap, promislowEndo_normalFormMap] at h
  rcases Prod.mk.inj (normalFormMap_injective h) with ⟨hijk, rfl⟩
  rcases Prod.mk.inj hijk with ⟨rfl, hjk⟩
  rcases Prod.mk.inj hjk with ⟨rfl, hk⟩
  have hne : (1 - 2 * t : ℤ) ≠ 0 := by omega
  rw [mul_left_cancel₀ hne (add_right_cancel hk)]

/-- The restricted injective endomorphism $\sigma_{t,w}|_{\mathfrak{H}} : \mathfrak{H} \to^*
\mathfrak{H}$. -/
def promislowEndoAbelian (t w : ℤ) : abelianSubgroup →* abelianSubgroup where
  toFun u := ⟨promislowEndo t w u.1, (promislowEndo_mem_abelianSubgroup_iff t w u.1).mpr u.2⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

@[simp, grind =]
theorem coe_promislowEndoAbelian (t w : ℤ) (u : abelianSubgroup) :
    (promislowEndoAbelian t w u : PromislowGroup) = promislowEndo t w u.1 := by rfl

theorem promislowEndoAbelian_injective (t w : ℤ) :
    Function.Injective (promislowEndoAbelian t w) := by
  intro u v h; ext
  exact promislowEndo_injective t w (by simpa using congrArg Subtype.val h)

/-- The endomorphism $\sigma_{t,w}$ is surjective if and only if $t = 0$ or $t = 1$. -/
theorem promislowEndo_surjective_iff (t w : ℤ) :
    Function.Surjective (promislowEndo t w) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hsurj
    rcases hsurj (normalFormMap ⟨⟨0, 0, 1⟩, 0⟩) with ⟨x, hx⟩
    rcases normalFormMap_surjective x with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
    rw [promislowEndo_normalFormMap] at hx
    rcases Prod.mk.inj (normalFormMap_injective hx) with ⟨hijk, rfl⟩
    have hk : (1 - 2 * t) * k = 1 := by
      simpa [endoZShift] using (Prod.mk.inj (Prod.mk.inj hijk).2).2
    have hunit : IsUnit (1 - 2 * t) := ⟨⟨1 - 2 * t, k, hk, mul_comm (1 - 2 * t) k ▸ hk⟩, rfl⟩
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega
  · intro ht g
    rcases normalFormMap_surjective g with ⟨⟨⟨i', j', k'⟩, m⟩, rfl⟩
    have hsq : (1 - 2 * t) * (1 - 2 * t) = 1 := by rcases ht with rfl | rfl <;> decide
    refine ⟨normalFormMap ⟨⟨i', j', (1 - 2 * t) * (k' - endoZShift t w m)⟩, m⟩, ?_⟩
    rw [promislowEndo_normalFormMap, ← mul_assoc, hsq, one_mul, sub_add_cancel]

/-- Concrete witness that $\sigma_{t,w}$ need not be surjective ($\sigma_{2,0}$ is not onto). -/
theorem not_surjective_promislowEndo_two_zero :
    ¬ Function.Surjective (promislowEndo 2 0) := by
  rw [promislowEndo_surjective_iff]; omega

/-- Additional family of coset-fixing endomorphisms $a \mapsto x^r a$, $b \mapsto y^s b$ scaling
$x$ and $y$ by odd powers $2r + 1$ and $2s + 1$. -/
def promislowOddPowEndo (r s : ℤ) : PromislowGroup →* PromislowGroup :=
  promislowLift (genX ^ r * genA) (genY ^ s * genB)
    (by
      have ha2 : (genX ^ r * genA) ^ 2 = genX ^ (2 * r + 1) := by
        calc (genX ^ r * genA) ^ 2 = genX ^ r * (genA * genX ^ r) * genA := by simp only [sq]; group
          _ = (genX ^ r * genX ^ r) * (genA * genA) := by rw [genA_mul_genX_zpow]; group
          _ = genX ^ (r + r) * genX ^ (1 : ℤ) := by rw [genA_mul_genA, ← zpow_add, zpow_one]
          _ = genX ^ (2 * r + 1) := by rw [← zpow_add]; congr 1; omega
      rw [ha2, ← zpow_neg]
      have hc := ((commute_genX_genY.zpow_left (2 * r + 1)).zpow_right s).eq
      have hyx : genY ^ (-s) * genX ^ (2 * r + 1) * genY ^ s = genX ^ (2 * r + 1) := by
        calc genY ^ (-s) * genX ^ (2 * r + 1) * genY ^ s
            = genY ^ (-s) * (genX ^ (2 * r + 1) * genY ^ s) := by group
          _ = genY ^ (-s) * (genY ^ s * genX ^ (2 * r + 1)) := by rw [hc]
          _ = genX ^ (2 * r + 1) := by group
      calc (genY ^ s * genB)⁻¹ * genX ^ (2 * r + 1) * (genY ^ s * genB)
          = genB⁻¹ * (genY ^ (-s) * genX ^ (2 * r + 1) * genY ^ s) * genB := by group
        _ = genX ^ (-(2 * r + 1)) := by
              rw [hyx]; exact conj_zpow_of_conj_inv conj_genB_genX (2 * r + 1))
    (by
      have hb2 : (genY ^ s * genB) ^ 2 = genY ^ (2 * s + 1) := by
        calc (genY ^ s * genB) ^ 2 = genY ^ s * (genB * genY ^ s) * genB := by simp only [sq]; group
          _ = (genY ^ s * genY ^ s) * (genB * genB) := by rw [genB_mul_genY_zpow]; group
          _ = genY ^ (s + s) * genY ^ (1 : ℤ) := by rw [genB_mul_genB, ← zpow_add, zpow_one]
          _ = genY ^ (2 * s + 1) := by rw [← zpow_add]; congr 1; omega
      rw [hb2, ← zpow_neg]
      have hc := ((commute_genX_genY.symm.zpow_left (2 * s + 1)).zpow_right r).eq
      have hxy : genX ^ (-r) * genY ^ (2 * s + 1) * genX ^ r = genY ^ (2 * s + 1) := by
        calc genX ^ (-r) * genY ^ (2 * s + 1) * genX ^ r
            = genX ^ (-r) * (genY ^ (2 * s + 1) * genX ^ r) := by group
          _ = genX ^ (-r) * (genX ^ r * genY ^ (2 * s + 1)) := by rw [hc]
          _ = genY ^ (2 * s + 1) := by group
      calc (genX ^ r * genA)⁻¹ * genY ^ (2 * s + 1) * (genX ^ r * genA)
          = genA⁻¹ * (genX ^ (-r) * genY ^ (2 * s + 1) * genX ^ r) * genA := by group
        _ = genY ^ (-(2 * s + 1)) := by
              rw [hxy]; exact conj_zpow_of_conj_inv conj_genA_genY (2 * s + 1))

@[simp, grind =]
theorem promislowOddPowEndo_genA (r s : ℤ) :
    promislowOddPowEndo r s genA = genX ^ r * genA :=
  promislowLift_genA _ _ _ _

@[simp, grind =]
theorem promislowOddPowEndo_genB (r s : ℤ) :
    promislowOddPowEndo r s genB = genY ^ s * genB :=
  promislowLift_genB _ _ _ _

@[simp, grind =]
theorem promislowOddPowEndo_quotient_mk (r s : ℤ) (g : PromislowGroup) :
    (promislowOddPowEndo r s g : PromislowGroup ⧸ abelianSubgroup) =
      (g : PromislowGroup ⧸ abelianSubgroup) := by
  apply quotientAbelianSubgroupEquiv.injective
  have hcomp : parityHom.comp (promislowOddPowEndo r s) = parityHom := by
    ext <;> simp [promislowOddPowEndo]
  exact DFunLike.congr_fun hcomp g

/-! ### 5. Automorphisms Permuting the Non-Identity Cosets Transitively -/

private def swapABHom : PromislowGroup →* PromislowGroup :=
  promislowLift genB genA
    (by rw [← genY_def]; exact conj_genA_genY)
    (by rw [← genX_def]; exact conj_genB_genX)

/-- The involutive automorphism of $\mathfrak{G}$ swapping $a \leftrightarrow b$ (and hence the
cosets $\mathfrak{H} a \leftrightarrow \mathfrak{H} b$ while fixing $\mathfrak{H} c$). -/
def swapABAut : MulAut PromislowGroup :=
  swapABHom.toMulEquiv swapABHom (by ext <;> simp [swapABHom]) (by ext <;> simp [swapABHom])

@[simp, grind =]
theorem swapABAut_genA : swapABAut genA = genB := by simp [swapABAut, swapABHom]

@[simp, grind =]
theorem swapABAut_genB : swapABAut genB = genA := by simp [swapABAut, swapABHom]

@[simp, grind =]
theorem swapABAut_symm : swapABAut.symm = swapABAut := by rfl

private def swapBCHom : PromislowGroup →* PromislowGroup :=
  promislowLift genA genC
    (by rw [← genX_def]; exact conj_genC_genX)
    (by rw [← genZ_def]; exact conj_genA_genZ)

private theorem invGenA_mul_genB_sq : (genA⁻¹ * genB) ^ 2 = genZ := by
  have ha_inv : genA⁻¹ * genB = genX⁻¹ * genC := by simp only [genX, genC, sq]; group
  have hcx : genC * genX⁻¹ = genX * genC := by
    simpa using mul_zpow_of_conj_inv conj_genC_genX (-1)
  calc (genA⁻¹ * genB) ^ 2
      = genX⁻¹ * (genC * genX⁻¹) * genC := by rw [ha_inv]; simp only [sq]; group
    _ = (genX⁻¹ * genX) * (genC * genC) := by rw [hcx]; group
    _ = genZ := by simp [genC_mul_genC]

private def swapBCInvHom : PromislowGroup →* PromislowGroup :=
  promislowLift genA (genA⁻¹ * genB)
    (by
      have hax : genA * genX * genA⁻¹ = genX := by simp only [genX, sq]; group
      calc (genA⁻¹ * genB)⁻¹ * genA ^ 2 * (genA⁻¹ * genB)
          = genB⁻¹ * (genA * genX * genA⁻¹) * genB := by simp only [genX]; group
        _ = (genA ^ 2)⁻¹ := by rw [hax, conj_genB_genX, genX])
    (by rw [invGenA_mul_genB_sq, conj_genA_genZ])

/-- The automorphism of $\mathfrak{G}$ fixing $a$ and sending $b \mapsto c = a b$ (swapping the
cosets $\mathfrak{H} b \leftrightarrow \mathfrak{H} c$ while fixing $\mathfrak{H} a$). -/
def swapBCAut : MulAut PromislowGroup :=
  swapBCHom.toMulEquiv swapBCInvHom
    (by ext <;> simp [swapBCHom, swapBCInvHom, genC])
    (by ext <;> simp [swapBCHom, swapBCInvHom, genC])

@[simp, grind =]
theorem swapBCAut_genA : swapBCAut genA = genA := by simp [swapBCAut, swapBCHom]

@[simp, grind =]
theorem swapBCAut_genB : swapBCAut genB = genC := by simp [swapBCAut, swapBCHom]

@[simp, grind =]
theorem swapBCAut_symm_genA : swapBCAut.symm genA = genA := by simp [swapBCAut, swapBCInvHom]

@[simp, grind =]
theorem swapBCAut_symm_genB : swapBCAut.symm genB = genA⁻¹ * genB := by
  simp [swapBCAut, swapBCInvHom]

/-- The $3$-cycle automorphism `swapABAut * swapBCAut` permuting the three non-identity cosets
$\mathfrak{H} a \mapsto \mathfrak{H} b \mapsto \mathfrak{H} c \mapsto \mathfrak{H} a$. -/
def cycleCosetsAut : MulAut PromislowGroup :=
  swapABAut * swapBCAut

theorem cycleCosetsAut_def : cycleCosetsAut = swapABAut * swapBCAut := by rfl

private theorem map_aut_abelianSubgroup_eq (τ : MulAut PromislowGroup)
    (hparity : ∀ g, parityHom (τ g) = 1 ↔ parityHom g = 1) :
    Subgroup.map τ.toMonoidHom abelianSubgroup = abelianSubgroup := by
  ext g
  simp only [Subgroup.mem_map, ← ker_parityHom, MonoidHom.mem_ker]
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (hparity u).mpr hu, fun hg ↦ ⟨τ.symm g, ?_, τ.apply_symm_apply g⟩⟩
  exact (hparity (τ.symm g)).mp (by simpa using hg)

/-- `swapABAut` preserves the normal free abelian subgroup $\mathfrak{H}$. -/
theorem map_swapABAut_abelianSubgroup :
    Subgroup.map swapABAut.toMonoidHom abelianSubgroup = abelianSubgroup := by
  let pSwap : Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    AddEquiv.toMultiplicative (AddEquiv.prodComm (M := ZMod 2) (N := ZMod 2))
  have hcomp : parityHom.comp swapABAut.toMonoidHom = pSwap.toMonoidHom.comp parityHom := by
    apply promislowHom_ext <;> simp [pSwap]
  refine map_aut_abelianSubgroup_eq swapABAut fun g ↦ ?_
  have hg := DFunLike.congr_fun hcomp g
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply] at hg
  rw [hg, map_eq_one_iff pSwap pSwap.injective]

/-- `swapBCAut` preserves the normal free abelian subgroup $\mathfrak{H}$. -/
theorem map_swapBCAut_abelianSubgroup :
    Subgroup.map swapBCAut.toMonoidHom abelianSubgroup = abelianSubgroup := by
  let shearEquiv : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2 :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 + p.2, p.2)
      left_inv := fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> decide
      right_inv := fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> decide
      map_add' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by refine Prod.ext ?_ rfl; dsimp; ring }
  let pShear : Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    AddEquiv.toMultiplicative shearEquiv
  have hcomp : parityHom.comp swapBCAut.toMonoidHom = pShear.toMonoidHom.comp parityHom := by
    apply promislowHom_ext
    · simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        swapBCAut_genA, parityHom_genA, pShear, shearEquiv, AddEquiv.toMultiplicative]
      decide
    · simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        swapBCAut_genB, parityHom_genB, parityHom_genC, pShear, shearEquiv,
        AddEquiv.toMultiplicative]
      decide
  refine map_aut_abelianSubgroup_eq swapBCAut fun g ↦ ?_
  have hg := DFunLike.congr_fun hcomp g
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply] at hg
  rw [hg, map_eq_one_iff pShear pShear.injective]

/-- `cycleCosetsAut` preserves the normal free abelian subgroup $\mathfrak{H}$. -/
theorem map_cycleCosetsAut_abelianSubgroup :
    Subgroup.map cycleCosetsAut.toMonoidHom abelianSubgroup = abelianSubgroup := by
  change Subgroup.map (swapABAut.toMonoidHom.comp swapBCAut.toMonoidHom) abelianSubgroup =
    abelianSubgroup
  rw [← Subgroup.map_map, map_swapBCAut_abelianSubgroup, map_swapABAut_abelianSubgroup]

/-- Every power of `cycleCosetsAut` preserves $\mathfrak{H}$. -/
theorem map_cycleCosetsAut_pow_abelianSubgroup (n : ℕ) :
    Subgroup.map (cycleCosetsAut ^ n).toMonoidHom abelianSubgroup = abelianSubgroup := by
  induction n with
  | zero =>
    change Subgroup.map (MonoidHom.id PromislowGroup) abelianSubgroup = abelianSubgroup
    exact Subgroup.map_id abelianSubgroup
  | succ k ih =>
    rw [pow_succ']
    change Subgroup.map (cycleCosetsAut.toMonoidHom.comp (cycleCosetsAut ^ k).toMonoidHom)
      abelianSubgroup = abelianSubgroup
    rw [← Subgroup.map_map, ih, map_cycleCosetsAut_abelianSubgroup]

@[simp, grind =]
theorem cycleCosetsAut_quotient_genA :
    (cycleCosetsAut genA : PromislowGroup ⧸ abelianSubgroup) =
      (genB : PromislowGroup ⧸ abelianSubgroup) := by
  apply quotientAbelianSubgroupEquiv.injective
  simp [cycleCosetsAut, MulAut.mul_apply]

@[simp, grind =]
theorem cycleCosetsAut_quotient_genB :
    (cycleCosetsAut genB : PromislowGroup ⧸ abelianSubgroup) =
      (genC : PromislowGroup ⧸ abelianSubgroup) := by
  apply quotientAbelianSubgroupEquiv.injective
  simp only [quotientAbelianSubgroupEquiv_mk, cycleCosetsAut, MulAut.mul_apply, swapBCAut_genB,
    genC, map_mul, swapABAut_genA, swapABAut_genB, parityHom_genB, parityHom_genA, ← ofAdd_add]
  decide

@[simp, grind =]
theorem cycleCosetsAut_quotient_genC :
    (cycleCosetsAut genC : PromislowGroup ⧸ abelianSubgroup) =
      (genA : PromislowGroup ⧸ abelianSubgroup) := by
  apply quotientAbelianSubgroupEquiv.injective
  simp only [quotientAbelianSubgroupEquiv_mk, cycleCosetsAut, MulAut.mul_apply, genC, map_mul,
    swapBCAut_genA, swapBCAut_genB, swapABAut_genA, swapABAut_genB, parityHom_genA,
    parityHom_genB, ← ofAdd_add]
  decide

/-- Helper converting subgroup invariance under $f$ into `H ≤ H.comap f`. -/
theorem le_comap_of_map_eq {G : Type*} [Group G] {H : Subgroup G} {f : G →* G}
    (hf : Subgroup.map f H = H) : H ≤ H.comap f :=
  fun _ hx ↦ hf ▸ Subgroup.mem_map_of_mem f hx

/-- The Promislow group $\mathfrak{G}$ admits automorphisms preserving $\mathfrak{H}$ whose induced
maps on $\mathfrak{G}/\mathfrak{H}$ act transitively on the three non-identity cosets
$\mathfrak{H} a$, $\mathfrak{H} b$, and $\mathfrak{H} c$. -/
theorem exists_aut_coset_transitive (q₁ q₂ : PromislowGroup ⧸ abelianSubgroup)
    (hq₁ : q₁ ≠ 1) (hq₂ : q₂ ≠ 1) :
    ∃ τ : MulAut PromislowGroup,
      ∃ hτ : Subgroup.map τ.toMonoidHom abelianSubgroup = abelianSubgroup,
        QuotientGroup.map abelianSubgroup abelianSubgroup τ.toMonoidHom
          (le_comap_of_map_eq hτ) q₁ = q₂ := by
  rcases promislowCosetRep_quotient_bijective.surjective q₁ with ⟨m₁, rfl⟩
  rcases promislowCosetRep_quotient_bijective.surjective q₂ with ⟨m₂, rfl⟩
  have hc2 (g h : PromislowGroup)
      (hp : parityHom ((cycleCosetsAut ^ 2) g) = parityHom h) :
      ((cycleCosetsAut ^ 2) g : PromislowGroup ⧸ abelianSubgroup) =
        (h : PromislowGroup ⧸ abelianSubgroup) :=
    quotientAbelianSubgroupEquiv.injective hp
  revert hq₁ hq₂
  induction m₁ using fin4_cases <;> induction m₂ using fin4_cases <;> intro hq₁ hq₂
  · exact False.elim (hq₁ (by simp))
  · exact False.elim (hq₁ (by simp))
  · exact False.elim (hq₁ (by simp))
  · exact False.elim (hq₁ (by simp))
  · exact False.elim (hq₂ (by simp))
  · exact ⟨cycleCosetsAut ^ 0, map_cycleCosetsAut_pow_abelianSubgroup 0, by simp⟩
  · exact ⟨cycleCosetsAut ^ 1, map_cycleCosetsAut_pow_abelianSubgroup 1, by simp⟩
  · refine ⟨cycleCosetsAut ^ 2, map_cycleCosetsAut_pow_abelianSubgroup 2, ?_⟩
    simp only [promislowCosetRep_one, promislowCosetRep_three, QuotientGroup.map_mk]
    refine hc2 genA genC ?_
    simp only [sq, MulAut.mul_apply, cycleCosetsAut, genC, map_mul, swapBCAut_genA,
      swapBCAut_genB, swapABAut_genA, swapABAut_genB, parityHom_genA, parityHom_genB, ← ofAdd_add]
    decide
  · exact False.elim (hq₂ (by simp))
  · refine ⟨cycleCosetsAut ^ 2, map_cycleCosetsAut_pow_abelianSubgroup 2, ?_⟩
    simp only [promislowCosetRep_two, promislowCosetRep_one, QuotientGroup.map_mk]
    refine hc2 genB genA ?_
    simp only [sq, MulAut.mul_apply, cycleCosetsAut, genC, map_mul, swapBCAut_genA,
      swapBCAut_genB, swapABAut_genA, swapABAut_genB, parityHom_genA, parityHom_genB, ← ofAdd_add]
    decide
  · exact ⟨cycleCosetsAut ^ 0, map_cycleCosetsAut_pow_abelianSubgroup 0, by simp⟩
  · exact ⟨cycleCosetsAut ^ 1, map_cycleCosetsAut_pow_abelianSubgroup 1, by simp⟩
  · exact False.elim (hq₂ (by simp))
  · exact ⟨cycleCosetsAut ^ 1, map_cycleCosetsAut_pow_abelianSubgroup 1, by simp⟩
  · refine ⟨cycleCosetsAut ^ 2, map_cycleCosetsAut_pow_abelianSubgroup 2, ?_⟩
    simp only [promislowCosetRep_three, promislowCosetRep_two, QuotientGroup.map_mk]
    refine hc2 genC genB ?_
    simp only [sq, MulAut.mul_apply, cycleCosetsAut, genC, map_mul, swapBCAut_genA,
      swapBCAut_genB, swapABAut_genA, swapABAut_genB, parityHom_genA, parityHom_genB, ← ofAdd_add]
    decide
  · exact ⟨cycleCosetsAut ^ 0, map_cycleCosetsAut_pow_abelianSubgroup 0, by simp⟩

end Papers.arxiv_2108_06570
