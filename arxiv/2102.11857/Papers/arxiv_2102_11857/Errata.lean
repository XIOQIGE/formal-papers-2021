module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "Bounded conjugacy
   classes, commutators, and approximate subgroups", arXiv:2102.11857,
   https://arxiv.org/abs/2102.11857, DOI: https://doi.org/10.1093/qmath/haab049. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.ApproximateSubgroup
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Papers.arxiv_2102_11857.GroupHelpers

/-!
# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups: Errata

This module constructs an explicit finite 2-group counterexample `CounterexampleGroup` of order
$2^{16} = 65536$ refuting the literal statement of `` in Section 4 of Pavel
Shumyatsky's paper *Bounded conjugacy classes, commutators, and approximate subgroups*
(`arXiv:2102.11857`), proved under standard Lean axioms.

Specifically, under all standing hypotheses of Section 4 ($A \le G$ an elementary abelian subgroup
of order $8$, hence a $1$-approximate subgroup with $E = \{1\}$ and $[G, \langle E \rangle] = 1
\le Z(H)$; $|[g, a]^G| \le 64$ for all $g \in G$, $a \in A$; $H = [G, \langle A \rangle]$;
$h_0 \in G$ and $a_0 \in A$ maximizing $|[h_0, a_0]^H| = m = 4$ with short-word conjugacy-class
cover $h : \mathrm{Fin}\, 4 \to H$; $V_0 = \mathrm{normalCore}(C_G(h_1, \dots, h_4))$; and
$S = [H, [G, a_0]]$), the literal inclusion $[H, [G, V_0 \cap \langle A \rangle]] \le S$ fails.

## Main declarations

- `Papers.arxiv_2102_11857.CounterexampleGroup`,
  `Papers.arxiv_2102_11857.instFintypeCounterexampleGroup`,
  `Papers.arxiv_2102_11857.instGroupCounterexampleGroup`,
  `Papers.arxiv_2102_11857.instNontrivialCounterexampleGroup`,
  `Papers.arxiv_2102_11857.counterexampleGroup_card`:
  a finite 2-group of order `65536 = 2 ^ 16` constructed from explicit $\mathbb{F}_2$-polynomial
  cocycles over five bit-tuple layers `(u, a, e, z, w)`.
- `Papers.arxiv_2102_11857.counterexampleA`, `Papers.arxiv_2102_11857.counterexampleE`,
  `Papers.arxiv_2102_11857.counterexampleH0`, `Papers.arxiv_2102_11857.counterexampleA0`,
  `Papers.arxiv_2102_11857.counterexampleA0_mem`,
  `Papers.arxiv_2102_11857.counterexampleCovers`:
  the concrete subgroup `A` of order `8` (`K = 1`, `E = {1}`) and maximal-class witnesses
  `h₀`, `a₀`, `h : Fin 4 → ↥H`.
- `Papers.arxiv_2102_11857.lemma_two_counterexample`,
  `Papers.arxiv_2102_11857.exists_lemma_two_counterexample`,
  `Papers.arxiv_2102_11857.not_covBySMul_zero_counterexampleA`,
  `Papers.arxiv_2102_11857.counterexample_commutator_H_ne_bot`:
  concrete and existential refutations of `` verifying every standing hypothesis of
  Section 4 under both left-conjugation and right-conjugation / commutator conventions, together
  with minimality of `K = 1` and non-triviality of `[H, H]`.

## Source correspondence

- `main.tex` (`arXiv:2102.11857`), Section 4, ``:
  - `Papers.arxiv_2102_11857.CounterexampleGroup`,
    `Papers.arxiv_2102_11857.lemma_two_counterexample`,
    `Papers.arxiv_2102_11857.exists_lemma_two_counterexample`.

## Formalization Notes

Refutes `` (`[H, [G, V_0 \cap \langle A \rangle]] \le S`) of `arXiv:2102.11857`,
Section 4, while `[H, [V_0, V_0 \cap \langle A \rangle]] \le S` and the coset-refined replacement
hold. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2102_11857

public section

open Subgroup
open scoped Pointwise commutatorElement

section GroupConstruction

/-- A finite 2-group of order `2 ^ 16 = 65536` constructed over five bit-tuple layers
`(u, a, e, z, w)`, refuting the literal inclusion `[H, [G, V₀ ∩ ⟨A⟩]] ≤ S` in ``. -/
@[ext] structure CounterexampleGroup where
  /-- Outer two-generator coordinates `(g₀, g₁)`. -/
  u : Bool × Bool
  /-- Subgroup `A = ⟨a₀, b, a₁⟩` coordinates. -/
  a : Bool × Bool × Bool
  /-- First commutator layer `[G, A]` coordinates `e₀..e₄`. -/
  e : Bool × Bool × Bool × Bool × Bool
  /-- Second central-extension layer coordinates `z₀..z₂`. -/
  z : Bool × Bool × Bool
  /-- Top central layer coordinates `w₀..w₂`. -/
  w : Bool × Bool × Bool
  deriving DecidableEq

/-- Finite type structure on `CounterexampleGroup` via equivalence to its coordinate tuple. -/
instance instFintypeCounterexampleGroup : Fintype CounterexampleGroup :=
  Fintype.ofEquiv
    ((Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool × Bool) ×
      (Bool × Bool × Bool) × (Bool × Bool × Bool))
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun x ↦ (x.u, x.a, x.e, x.z, x.w)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- The counterexample group `CounterexampleGroup` has order `65536 = 2 ^ 16`. -/
theorem counterexampleGroup_card : Fintype.card CounterexampleGroup = 65536 := by
  have heq : Fintype.card CounterexampleGroup =
      Fintype.card ((Bool × Bool) × (Bool × Bool × Bool) ×
        (Bool × Bool × Bool × Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
    Fintype.card_congr
      { toFun := fun x ↦ (x.u, x.a, x.e, x.z, x.w)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
        left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  rw [heq]
  simp only [Fintype.card_prod, Fintype.card_bool]

namespace CounterexampleGroup

/-- Zero element of `Bool × Bool`. -/
def z2 : Bool × Bool := (false, false)

/-- Zero element of `Bool × Bool × Bool`. -/
def z3 : Bool × Bool × Bool := (false, false, false)

/-- Zero element of `Bool × Bool × Bool × Bool × Bool`. -/
def z5 : Bool × Bool × Bool × Bool × Bool := (false, false, false, false, false)

/-- Coordinatewise XOR on `Bool × Bool`. -/
def xor2 (x y : Bool × Bool) : Bool × Bool := (xor x.1 y.1, xor x.2 y.2)

/-- Coordinatewise XOR on `Bool × Bool × Bool`. -/
def xor3 (x y : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

/-- Coordinatewise XOR on `Bool × Bool × Bool × Bool × Bool`. -/
def xor5 (x y : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2.1 y.2.2.1,
    xor x.2.2.2.1 y.2.2.2.1, xor x.2.2.2.2 y.2.2.2.2)

/-- First-layer commutator map `e(a, u)` from `A × U` into `Bool^5`. -/
def eAg (a : Bool × Bool × Bool) (u : Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  (a.1 && u.1,
    xor (a.2.1 && u.1) (a.2.1 && u.2),
    xor (a.1 && u.2) (a.2.1 && u.2),
    a.1 && u.2,
    a.2.2 && u.2)

/-- Second-layer quadratic cocycle `z(a, u)` from `A × U` into `Bool^3`. -/
def zAg (a : Bool × Bool × Bool) (u : Bool × Bool) : Bool × Bool × Bool :=
  (xor (a.1 && a.2.1 && u.1) (a.1 && a.2.1 && u.2),
    a.1 && a.2.1 && u.2,
    a.2.1 && a.2.2 && u.2)

/-- Top-layer polynomial cocycle `w(a, u)` from `A × U` into `Bool^3`. -/
def wAg (a : Bool × Bool × Bool) (u : Bool × Bool) : Bool × Bool × Bool :=
  (xor (a.1 && a.2.1 && u.2) (a.1 && a.2.1 && u.1 && u.2),
    xor (xor (a.1 && a.2.1 && u.1) (a.1 && a.2.1 && u.2)) (a.1 && a.2.1 && u.1 && u.2),
    a.2.1 && a.2.2 && u.2)

/-- Bilinear pairing `θ(u, z)` coupling outer generators with the `z`-layer. -/
def thetaUz (u : Bool × Bool) (z : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor (u.1 && z.1) (u.2 && z.1),
    xor (u.1 && z.2.1) (u.2 && z.1),
    u.2 && z.2.2)

/-- Bilinear pairing `ψ_z(a, e)` coupling `A` with the `e`-layer into `z`. -/
def psiZ (a : Bool × Bool × Bool) (e : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool :=
  (xor (xor (a.1 && e.2.1) (a.2.1 && e.1)) (a.2.1 && e.2.2.2.1),
    xor (xor (a.1 && e.2.2.1) (a.1 && e.2.2.2.1)) (a.2.1 && e.2.2.2.1),
    xor (xor (a.2.1 && e.2.2.2.2) (a.2.2 && e.2.2.1)) (a.2.2 && e.2.2.2.1))

/-- Bilinear pairing `ψ_w(a, e)` coupling `A` with the `e`-layer into `w`. -/
def psiW (a : Bool × Bool × Bool) (e : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool :=
  (a.1 && e.2.1,
    xor (a.1 && e.2.1) (a.2.1 && e.1),
    xor (a.2.2 && e.2.2.1) (a.2.2 && e.2.2.2.1))

/-- Bilinear commutator pairing `wPair(e₁, e₂)` on the `e`-layer into `w`. -/
def wPair (x y : Bool × Bool × Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor (x.2.1 && y.1) (x.2.2.2.1 && y.2.1),
    xor (xor (x.2.2.1 && y.1) (x.2.2.2.1 && y.1)) (x.2.2.2.1 && y.2.1),
    xor (x.2.2.2.2 && y.2.2.1) (x.2.2.2.2 && y.2.2.2.1))

/-- Identity element of `CounterexampleGroup`. -/
def oneG : CounterexampleGroup := ⟨z2, z3, z5, z3, z3⟩

/-- Group multiplication on `CounterexampleGroup` defined by the collected PC law. -/
def mulG (x y : CounterexampleGroup) : CounterexampleGroup :=
  let eag := eAg x.a y.u
  ⟨xor2 x.u y.u,
    xor3 x.a y.a,
    xor5 eag (xor5 x.e y.e),
    xor3 x.z (xor3 y.z (xor3 (psiZ y.a x.e) (xor3 (zAg x.a y.u) (psiZ y.a eag)))),
    xor3 x.w (xor3 y.w (xor3 (thetaUz y.u x.z) (xor3 (psiW y.a x.e)
      (xor3 (wAg x.a y.u) (xor3 (psiW y.a eag)
        (xor3 (wPair eag x.e) (wPair (xor5 eag x.e) y.e)))))))⟩

/-- Group inversion on `CounterexampleGroup` via two-step layer cancellation. -/
def invG (x : CounterexampleGroup) : CounterexampleGroup :=
  let p1 : CounterexampleGroup := ⟨x.u, x.a, z5, z3, z3⟩
  let r1 := mulG x p1
  let p2 : CounterexampleGroup := ⟨z2, z3, r1.e, r1.z, xor3 r1.w (wPair r1.e r1.e)⟩
  mulG p1 p2

private lemma xor2_assoc (x y z : Bool × Bool) :
    xor2 (xor2 x y) z = xor2 x (xor2 y z) := by decide +revert
private lemma xor2_comm (x y : Bool × Bool) : xor2 x y = xor2 y x := by decide +revert
private lemma xor2_self (x : Bool × Bool) : xor2 x x = z2 := by decide +revert
private lemma xor2_zero (x : Bool × Bool) : xor2 x z2 = x := by decide +revert
private lemma zero_xor2 (x : Bool × Bool) : xor2 z2 x = x := by decide +revert

private lemma xor3_assoc (x y z : Bool × Bool × Bool) :
    xor3 (xor3 x y) z = xor3 x (xor3 y z) := by decide +revert
private lemma xor3_comm (x y : Bool × Bool × Bool) : xor3 x y = xor3 y x := by decide +revert
private lemma xor3_self (x : Bool × Bool × Bool) : xor3 x x = z3 := by decide +revert
private lemma xor3_zero (x : Bool × Bool × Bool) : xor3 x z3 = x := by decide +revert
private lemma zero_xor3 (x : Bool × Bool × Bool) : xor3 z3 x = x := by decide +revert

private lemma xor5_assoc (x y z : Bool × Bool × Bool × Bool × Bool) :
    xor5 (xor5 x y) z = xor5 x (xor5 y z) := by
  rcases x with ⟨_, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _⟩
  rcases z with ⟨_, _, _, _, _⟩
  simp only [xor5, Bool.xor_assoc]

private lemma xor5_comm (x y : Bool × Bool × Bool × Bool × Bool) : xor5 x y = xor5 y x := by
  rcases x with ⟨_, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _⟩
  simp only [xor5, Prod.mk.injEq]
  exact ⟨Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _,
    Bool.xor_comm _ _, Bool.xor_comm _ _⟩

private lemma xor5_self (x : Bool × Bool × Bool × Bool × Bool) : xor5 x x = z5 := by
  rcases x with ⟨_, _, _, _, _⟩; simp only [xor5, z5, Bool.xor_self]

private lemma xor5_zero (x : Bool × Bool × Bool × Bool × Bool) : xor5 x z5 = x := by
  rcases x with ⟨_, _, _, _, _⟩; simp only [xor5, z5, Bool.xor_false]

private lemma zero_xor5 (x : Bool × Bool × Bool × Bool × Bool) : xor5 z5 x = x := by
  rcases x with ⟨_, _, _, _, _⟩; simp only [xor5, z5, Bool.false_xor]

private lemma eAg_add_left (a₁ a₂ : Bool × Bool × Bool) (u : Bool × Bool) :
    eAg (xor3 a₁ a₂) u = xor5 (eAg a₁ u) (eAg a₂ u) := by decide +revert

private lemma eAg_add_right (a : Bool × Bool × Bool) (u₁ u₂ : Bool × Bool) :
    eAg a (xor2 u₁ u₂) = xor5 (eAg a u₁) (eAg a u₂) := by decide +revert

private lemma eAg_zero_left (u : Bool × Bool) : eAg z3 u = z5 := by decide +revert
private lemma eAg_zero_right (a : Bool × Bool × Bool) : eAg a z2 = z5 := by decide +revert
private lemma zAg_zero_left (u : Bool × Bool) : zAg z3 u = z3 := by decide +revert
private lemma zAg_zero_right (a : Bool × Bool × Bool) : zAg a z2 = z3 := by decide +revert
private lemma wAg_zero_left (u : Bool × Bool) : wAg z3 u = z3 := by decide +revert
private lemma wAg_zero_right (a : Bool × Bool × Bool) : wAg a z2 = z3 := by decide +revert

private lemma thetaUz_add_left (u₁ u₂ : Bool × Bool) (z : Bool × Bool × Bool) :
    thetaUz (xor2 u₁ u₂) z = xor3 (thetaUz u₁ z) (thetaUz u₂ z) := by decide +revert

private lemma thetaUz_add_right (u : Bool × Bool) (z₁ z₂ : Bool × Bool × Bool) :
    thetaUz u (xor3 z₁ z₂) = xor3 (thetaUz u z₁) (thetaUz u z₂) := by decide +revert

private lemma thetaUz_zero_left (z : Bool × Bool × Bool) : thetaUz z2 z = z3 := by decide +revert
private lemma thetaUz_zero_right (u : Bool × Bool) : thetaUz u z3 = z3 := by decide +revert

private lemma psiZ_add_left (a₁ a₂ : Bool × Bool × Bool)
    (e : Bool × Bool × Bool × Bool × Bool) :
    psiZ (xor3 a₁ a₂) e = xor3 (psiZ a₁ e) (psiZ a₂ e) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases a₁ with ⟨_, _, _⟩; rcases a₂ with ⟨_, _, _⟩; rcases e with ⟨_, _, _, _, _⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (simp only [psiZ, xor3, Bool.and_xor_distrib_right]; ac_rfl)

private lemma psiZ_add_right (a : Bool × Bool × Bool)
    (e₁ e₂ : Bool × Bool × Bool × Bool × Bool) :
    psiZ a (xor5 e₁ e₂) = xor3 (psiZ a e₁) (psiZ a e₂) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases a with ⟨_, _, _⟩; rcases e₁ with ⟨_, _, _, _, _⟩; rcases e₂ with ⟨_, _, _, _, _⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (simp only [psiZ, xor3, xor5, Bool.and_xor_distrib_left]; ac_rfl)

private lemma psiZ_zero_left (e : Bool × Bool × Bool × Bool × Bool) : psiZ z3 e = z3 := by
  rcases e with ⟨_, _, _, _, _⟩; simp [psiZ, z3]

private lemma psiZ_zero_right (a : Bool × Bool × Bool) : psiZ a z5 = z3 := by decide +revert

private lemma psiW_add_left (a₁ a₂ : Bool × Bool × Bool)
    (e : Bool × Bool × Bool × Bool × Bool) :
    psiW (xor3 a₁ a₂) e = xor3 (psiW a₁ e) (psiW a₂ e) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases a₁ with ⟨_, _, _⟩; rcases a₂ with ⟨_, _, _⟩; rcases e with ⟨_, _, _, _, _⟩
  refine Prod.ext (by simp only [psiW, xor3, Bool.and_xor_distrib_right]) (Prod.ext ?_ ?_) <;>
    (simp only [psiW, xor3, Bool.and_xor_distrib_right]; ac_rfl)

private lemma psiW_add_right (a : Bool × Bool × Bool)
    (e₁ e₂ : Bool × Bool × Bool × Bool × Bool) :
    psiW a (xor5 e₁ e₂) = xor3 (psiW a e₁) (psiW a e₂) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases a with ⟨_, _, _⟩; rcases e₁ with ⟨_, _, _, _, _⟩; rcases e₂ with ⟨_, _, _, _, _⟩
  refine Prod.ext (by simp only [psiW, xor3, xor5, Bool.and_xor_distrib_left])
      (Prod.ext ?_ ?_) <;>
    (simp only [psiW, xor3, xor5, Bool.and_xor_distrib_left]; ac_rfl)

private lemma psiW_zero_left (e : Bool × Bool × Bool × Bool × Bool) : psiW z3 e = z3 := by
  rcases e with ⟨_, _, _, _, _⟩; simp [psiW, z3]

private lemma psiW_zero_right (a : Bool × Bool × Bool) : psiW a z5 = z3 := by decide +revert

private lemma wPair_add_left (x₁ x₂ y : Bool × Bool × Bool × Bool × Bool) :
    wPair (xor5 x₁ x₂) y = xor3 (wPair x₁ y) (wPair x₂ y) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases x₁ with ⟨_, _, _, _, _⟩; rcases x₂ with ⟨_, _, _, _, _⟩
  rcases y with ⟨_, _, _, _, _⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (simp only [wPair, xor3, xor5, Bool.and_xor_distrib_right]; ac_rfl)

private lemma wPair_add_right (x y₁ y₂ : Bool × Bool × Bool × Bool × Bool) :
    wPair x (xor5 y₁ y₂) = xor3 (wPair x y₁) (wPair x y₂) := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  rcases x with ⟨_, _, _, _, _⟩; rcases y₁ with ⟨_, _, _, _, _⟩
  rcases y₂ with ⟨_, _, _, _, _⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (simp only [wPair, xor3, xor5, Bool.and_xor_distrib_left]; ac_rfl)

private lemma wPair_zero_left (y : Bool × Bool × Bool × Bool × Bool) : wPair z5 y = z3 := by
  rcases y with ⟨_, _, _, _, _⟩; simp [wPair, z5, z3]

private lemma wPair_zero_right (x : Bool × Bool × Bool × Bool × Bool) : wPair x z5 = z3 := by
  rcases x with ⟨_, _, _, _, _⟩; simp [wPair, z5, z3]

private lemma hallWitt_wPair (ap : Bool × Bool × Bool) (upp : Bool × Bool)
    (e : Bool × Bool × Bool × Bool × Bool) :
    xor3 (thetaUz upp (psiZ ap e)) (wPair (eAg ap upp) e) = wPair e (eAg ap upp) := by
  decide +revert

private lemma cocycle_z (a : Bool × Bool × Bool) (up : Bool × Bool)
    (ap : Bool × Bool × Bool) (upp : Bool × Bool) :
    xor3 (xor3 (zAg a up) (psiZ ap (eAg a up))) (zAg (xor3 a ap) upp) =
      xor3 (xor3 (zAg ap upp) (zAg a (xor2 up upp))) (psiZ ap (eAg a (xor2 up upp))) := by
  decide +revert

private lemma cocycle_w (a : Bool × Bool × Bool) (up : Bool × Bool)
    (ap : Bool × Bool × Bool) (upp : Bool × Bool) :
    xor3
      (xor3
        (xor3 (xor3 (wAg a up) (psiW ap (eAg a up)))
          (thetaUz upp (xor3 (zAg a up) (psiZ ap (eAg a up)))))
        (wAg (xor3 a ap) upp))
      (wPair (eAg (xor3 a ap) upp) (eAg a up)) =
    xor3
      (xor3 (xor3 (wAg ap upp) (wAg a (xor2 up upp))) (psiW ap (eAg a (xor2 up upp))))
      (wPair (eAg a (xor2 up upp)) (eAg ap upp)) := by
  decide +revert

private lemma eAg_mul_helper (a₁ a₂ : Bool × Bool × Bool) (u₂ u₃ : Bool × Bool) :
    xor5 (eAg a₁ u₂) (eAg (xor3 a₁ a₂) u₃) = xor5 (eAg a₂ u₃) (eAg a₁ (xor2 u₂ u₃)) := by
  have : Std.Associative xor5 := ⟨xor5_assoc⟩
  have : Std.Commutative xor5 := ⟨xor5_comm⟩
  rw [eAg_add_left, eAg_add_right]
  ac_rfl

private lemma mulG_assoc (x y z : CounterexampleGroup) :
    mulG (mulG x y) z = mulG x (mulG y z) := by
  have h2a : Std.Associative xor2 := ⟨xor2_assoc⟩
  have h2c : Std.Commutative xor2 := ⟨xor2_comm⟩
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  have h5a : Std.Associative xor5 := ⟨xor5_assoc⟩
  have h5c : Std.Commutative xor5 := ⟨xor5_comm⟩
  rcases x with ⟨u₁, a₁, e₁, z₁, w₁⟩
  rcases y with ⟨u₂, a₂, e₂, z₂, w₂⟩
  rcases z with ⟨u₃, a₃, e₃, z₃, w₃⟩
  dsimp only [mulG]
  refine CounterexampleGroup.ext (by ac_rfl) (by ac_rfl) ?_ ?_ ?_
  · rw [eAg_add_left, eAg_add_right]; ac_rfl
  · dsimp only
    simp only [psiZ_add_left, psiZ_add_right]
    have hpsi :
        xor3 (psiZ a₃ (eAg a₁ u₂)) (psiZ a₃ (eAg (xor3 a₁ a₂) u₃)) =
          xor3 (psiZ a₃ (eAg a₂ u₃)) (psiZ a₃ (eAg a₁ (xor2 u₂ u₃))) := by
      rw [← psiZ_add_right, eAg_mul_helper, psiZ_add_right]
    have hcoc := cocycle_z a₁ u₂ a₂ u₃
    calc
      xor3 (xor3 z₁ (xor3 z₂ (xor3 (psiZ a₂ e₁) (xor3 (zAg a₁ u₂) (psiZ a₂ (eAg a₁ u₂))))))
          (xor3 z₃ (xor3 (xor3 (psiZ a₃ (eAg a₁ u₂)) (xor3 (psiZ a₃ e₁) (psiZ a₃ e₂)))
            (xor3 (zAg (xor3 a₁ a₂) u₃) (psiZ a₃ (eAg (xor3 a₁ a₂) u₃)))))
          = xor3 (xor3 z₁ (xor3 z₂ z₃))
              (xor3 (xor3 (psiZ a₂ e₁) (psiZ a₃ e₁))
                (xor3 (psiZ a₃ e₂)
                  (xor3 (xor3 (xor3 (zAg a₁ u₂) (psiZ a₂ (eAg a₁ u₂)))
                      (zAg (xor3 a₁ a₂) u₃))
                    (xor3 (psiZ a₃ (eAg a₁ u₂)) (psiZ a₃ (eAg (xor3 a₁ a₂) u₃)))))) := by ac_rfl
      _ = xor3 (xor3 z₁ (xor3 z₂ z₃))
            (xor3 (xor3 (psiZ a₂ e₁) (psiZ a₃ e₁))
              (xor3 (psiZ a₃ e₂)
                (xor3 (xor3 (xor3 (zAg a₂ u₃) (zAg a₁ (xor2 u₂ u₃)))
                    (psiZ a₂ (eAg a₁ (xor2 u₂ u₃))))
                  (xor3 (psiZ a₃ (eAg a₂ u₃)) (psiZ a₃ (eAg a₁ (xor2 u₂ u₃))))))) := by
        rw [hcoc, hpsi]
      _ = _ := by ac_rfl
  · dsimp only
    simp only [thetaUz_add_left, thetaUz_add_right, psiW_add_left, psiW_add_right,
      wPair_add_left, wPair_add_right]
    have hpsi3 :
        xor3 (psiW a₃ (eAg a₁ u₂)) (psiW a₃ (eAg (xor3 a₁ a₂) u₃)) =
          xor3 (psiW a₃ (eAg a₂ u₃)) (psiW a₃ (eAg a₁ (xor2 u₂ u₃))) := by
      rw [← psiW_add_right, eAg_mul_helper, psiW_add_right]
    have hwp3 :
        xor3 (wPair (eAg a₁ u₂) e₃) (wPair (eAg (xor3 a₁ a₂) u₃) e₃) =
          xor3 (wPair (eAg a₂ u₃) e₃) (wPair (eAg a₁ (xor2 u₂ u₃)) e₃) := by
      rw [← wPair_add_left, eAg_mul_helper, wPair_add_left]
    have hwp2 :
        xor3 (wPair (eAg a₁ u₂) e₂) (wPair (eAg (xor3 a₁ a₂) u₃) e₂) =
          xor3 (wPair (eAg a₂ u₃) e₂) (wPair (eAg a₁ (xor2 u₂ u₃)) e₂) := by
      rw [← wPair_add_left, eAg_mul_helper, wPair_add_left]
    have hwp1 :
        xor3 (wPair (eAg (xor3 a₁ a₂) u₃) e₁) (wPair (eAg a₁ u₂) e₁) =
          xor3 (wPair (eAg a₂ u₃) e₁)
            (xor3 (wPair (eAg a₁ u₂) e₁) (wPair (eAg a₁ u₃) e₁)) := by
      rw [eAg_add_left, wPair_add_left]; ac_rfl
    have hwp1R :
        wPair (eAg a₁ (xor2 u₂ u₃)) e₁ =
          xor3 (wPair (eAg a₁ u₂) e₁) (wPair (eAg a₁ u₃) e₁) := by
      rw [eAg_add_right, wPair_add_left]
    have hhw := hallWitt_wPair a₂ u₃ e₁
    have hcoc := cocycle_w a₁ u₂ a₂ u₃
    rw [thetaUz_add_right] at hcoc
    calc
      _ = xor3 (xor3 w₁ (xor3 w₂ w₃))
              (xor3 (xor3 (thetaUz u₂ z₁) (xor3 (thetaUz u₃ z₁) (thetaUz u₃ z₂)))
                (xor3 (xor3 (psiW a₂ e₁) (xor3 (psiW a₃ e₁) (psiW a₃ e₂)))
                  (xor3 (xor3 (wPair e₁ e₂) (xor3 (wPair e₁ e₃) (wPair e₂ e₃)))
                    (xor3 (xor3 (psiW a₃ (eAg a₁ u₂)) (psiW a₃ (eAg (xor3 a₁ a₂) u₃)))
                      (xor3 (xor3 (wPair (eAg a₁ u₂) e₃) (wPair (eAg (xor3 a₁ a₂) u₃) e₃))
                        (xor3 (xor3 (wPair (eAg a₁ u₂) e₂) (wPair (eAg (xor3 a₁ a₂) u₃) e₂))
                          (xor3 (xor3 (wPair (eAg (xor3 a₁ a₂) u₃) e₁) (wPair (eAg a₁ u₂) e₁))
                            (xor3 (thetaUz u₃ (psiZ a₂ e₁))
                              (xor3
                                (xor3
                                  (xor3 (xor3 (wAg a₁ u₂) (psiW a₂ (eAg a₁ u₂)))
                                    (xor3 (thetaUz u₃ (zAg a₁ u₂))
                                      (thetaUz u₃ (psiZ a₂ (eAg a₁ u₂)))))
                                  (wAg (xor3 a₁ a₂) u₃))
                                (wPair (eAg (xor3 a₁ a₂) u₃) (eAg a₁ u₂))))))))))) := by
        ac_rfl
      _ = xor3 (xor3 w₁ (xor3 w₂ w₃))
            (xor3 (xor3 (thetaUz u₂ z₁) (xor3 (thetaUz u₃ z₁) (thetaUz u₃ z₂)))
              (xor3 (xor3 (psiW a₂ e₁) (xor3 (psiW a₃ e₁) (psiW a₃ e₂)))
                (xor3 (xor3 (wPair e₁ e₂) (xor3 (wPair e₁ e₃) (wPair e₂ e₃)))
                  (xor3 (xor3 (psiW a₃ (eAg a₂ u₃)) (psiW a₃ (eAg a₁ (xor2 u₂ u₃))))
                    (xor3 (xor3 (wPair (eAg a₂ u₃) e₃) (wPair (eAg a₁ (xor2 u₂ u₃)) e₃))
                      (xor3 (xor3 (wPair (eAg a₂ u₃) e₂) (wPair (eAg a₁ (xor2 u₂ u₃)) e₂))
                        (xor3 (xor3 (wPair (eAg a₁ u₂) e₁) (wPair (eAg a₁ u₃) e₁))
                          (xor3 (xor3 (thetaUz u₃ (psiZ a₂ e₁)) (wPair (eAg a₂ u₃) e₁))
                            (xor3 (xor3 (wAg a₂ u₃) (wAg a₁ (xor2 u₂ u₃)))
                              (xor3 (psiW a₂ (eAg a₁ (xor2 u₂ u₃)))
                                (wPair (eAg a₁ (xor2 u₂ u₃)) (eAg a₂ u₃)))))))))))) := by
        rw [hpsi3, hwp3, hwp2, hwp1, hcoc]
        ac_rfl
      _ = xor3 (xor3 w₁ (xor3 w₂ w₃))
            (xor3 (xor3 (thetaUz u₂ z₁) (xor3 (thetaUz u₃ z₁) (thetaUz u₃ z₂)))
              (xor3 (xor3 (psiW a₂ e₁) (xor3 (psiW a₃ e₁) (psiW a₃ e₂)))
                (xor3 (xor3 (wPair e₁ e₂) (xor3 (wPair e₁ e₃) (wPair e₂ e₃)))
                  (xor3 (xor3 (psiW a₃ (eAg a₂ u₃)) (psiW a₃ (eAg a₁ (xor2 u₂ u₃))))
                    (xor3 (xor3 (wPair (eAg a₂ u₃) e₃) (wPair (eAg a₁ (xor2 u₂ u₃)) e₃))
                      (xor3 (xor3 (wPair (eAg a₂ u₃) e₂) (wPair (eAg a₁ (xor2 u₂ u₃)) e₂))
                        (xor3 (wPair (eAg a₁ (xor2 u₂ u₃)) e₁)
                          (xor3 (wPair e₁ (eAg a₂ u₃))
                            (xor3 (xor3 (wAg a₂ u₃) (wAg a₁ (xor2 u₂ u₃)))
                              (xor3 (psiW a₂ (eAg a₁ (xor2 u₂ u₃)))
                                (wPair (eAg a₁ (xor2 u₂ u₃)) (eAg a₂ u₃)))))))))))) := by
        rw [hhw, ← hwp1R]
      _ = _ := by ac_rfl

private lemma oneG_mul (x : CounterexampleGroup) : mulG oneG x = x := by
  rcases x with ⟨u, a, e, z, w⟩
  simp only [mulG, oneG, eAg_zero_left, zAg_zero_left, wAg_zero_left, psiZ_zero_right,
    psiW_zero_right, thetaUz_zero_right, wPair_zero_left, zero_xor2, zero_xor3, zero_xor5,
    xor3_zero, xor5_zero]

private lemma mulG_one (x : CounterexampleGroup) : mulG x oneG = x := by
  rcases x with ⟨u, a, e, z, w⟩
  simp only [mulG, oneG, eAg_zero_right, zAg_zero_right, wAg_zero_right, psiZ_zero_left,
    psiW_zero_left, thetaUz_zero_left, wPair_zero_left, wPair_zero_right,
    xor2_zero, xor3_zero, xor5_zero, zero_xor5]

private lemma mulG_invG_cancel (x : CounterexampleGroup) : mulG x (invG x) = oneG := by
  dsimp only [invG]
  rw [← mulG_assoc]
  set p1 : CounterexampleGroup := ⟨x.u, x.a, z5, z3, z3⟩
  set r1 := mulG x p1
  have hu1 : r1.u = z2 := xor2_self x.u
  have ha1 : r1.a = z3 := xor3_self x.a
  have hr1 : r1 = ⟨z2, z3, r1.e, r1.z, r1.w⟩ := CounterexampleGroup.ext hu1 ha1 rfl rfl rfl
  conv_lhs => arg 1; rw [hr1]
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  simp only [mulG, oneG, eAg_zero_left, zAg_zero_left, wAg_zero_left, psiZ_zero_left,
    psiW_zero_left, thetaUz_zero_left, wPair_zero_left,
    xor2_zero, zero_xor3, xor3_zero, zero_xor5, xor5_self, xor3_self,
    CounterexampleGroup.ext_iff, true_and]
  calc
    xor3 r1.w (xor3 (xor3 r1.w (wPair r1.e r1.e)) (wPair r1.e r1.e))
        = xor3 (xor3 r1.w r1.w) (xor3 (wPair r1.e r1.e) (wPair r1.e r1.e)) := by ac_rfl
    _ = z3 := by simp [xor3_self]

private lemma invG_mulG_cancel (x : CounterexampleGroup) : mulG (invG x) x = oneG := by
  let y := invG x
  have h1 : mulG x y = oneG := mulG_invG_cancel x
  have h2 : mulG y (invG y) = oneG := mulG_invG_cancel y
  calc
    mulG y x = mulG (mulG y x) oneG := (mulG_one _).symm
    _ = mulG (mulG y x) (mulG y (invG y)) := by rw [h2]
    _ = mulG y (mulG (mulG x y) (invG y)) := by simp only [mulG_assoc]
    _ = mulG y (mulG oneG (invG y)) := by rw [h1]
    _ = mulG y (invG y) := by rw [oneG_mul]
    _ = oneG := h2

end CounterexampleGroup

/-- Explicit `Group` instance on `CounterexampleGroup`. -/
instance instGroupCounterexampleGroup : Group CounterexampleGroup where
  mul := CounterexampleGroup.mulG
  mul_assoc := by exact CounterexampleGroup.mulG_assoc
  one := CounterexampleGroup.oneG
  one_mul := by exact CounterexampleGroup.oneG_mul
  mul_one := by exact CounterexampleGroup.mulG_one
  inv := CounterexampleGroup.invG
  inv_mul_cancel := by exact CounterexampleGroup.invG_mulG_cancel

/-- `CounterexampleGroup` is nontrivial. -/
instance instNontrivialCounterexampleGroup : Nontrivial CounterexampleGroup :=
  ⟨⟨1, ⟨(true, false), CounterexampleGroup.z3, CounterexampleGroup.z5,
    CounterexampleGroup.z3, CounterexampleGroup.z3⟩, by decide⟩⟩

end GroupConstruction

section CounterexampleData

open CounterexampleGroup

private def ceG1 : CounterexampleGroup := ⟨(false, true), z3, z5, z3, z3⟩
private def ceG01 : CounterexampleGroup := ⟨(true, true), z3, z5, z3, z3⟩
private def ceB : CounterexampleGroup := ⟨z2, (false, true, false), z5, z3, z3⟩
private def ceA1 : CounterexampleGroup := ⟨z2, (false, false, true), z5, z3, z3⟩

/-- The subgroup `A = ⟨a₀, b, a₁⟩` of order `8` in `CounterexampleGroup`, serving as a
`1`-approximate subgroup (`K = 1`). -/
def counterexampleA : Set CounterexampleGroup :=
  {x : CounterexampleGroup | x.u = (false, false) ∧
    x.e = (false, false, false, false, false) ∧
    x.z = (false, false, false) ∧
    x.w = (false, false, false)}

/-- Definitional unfolding of `counterexampleA`. -/
lemma counterexampleA_def :
    counterexampleA = {x : CounterexampleGroup | x.u = (false, false) ∧
      x.e = (false, false, false, false, false) ∧
      x.z = (false, false, false) ∧
      x.w = (false, false, false)} := by rfl

/-- Membership characterization for `counterexampleA`. -/
@[simp, grind =] lemma mem_counterexampleA_iff {x : CounterexampleGroup} :
    x ∈ counterexampleA ↔ x.u = (false, false) ∧
      x.e = (false, false, false, false, false) ∧
      x.z = (false, false, false) ∧
      x.w = (false, false, false) := Iff.rfl

/-- The singleton covering set `E = {1}` (`K = 1`) for `counterexampleA`. -/
def counterexampleE : Set CounterexampleGroup := {1}

/-- Definitional unfolding of `counterexampleE`. -/
lemma counterexampleE_def : counterexampleE = ({1} : Set CounterexampleGroup) := by rfl

/-- The witness element `h₀ = g₀ ∈ CounterexampleGroup` maximizing `|⁅h₀, a₀⁆^H| = 4`. -/
def counterexampleH0 : CounterexampleGroup := ⟨(true, false), z3, z5, z3, z3⟩

/-- The witness element `a₀ ∈ counterexampleA` maximizing `|⁅h₀, a₀⁆^H| = 4`. -/
def counterexampleA0 : CounterexampleGroup := ⟨z2, (true, false, false), z5, z3, z3⟩

/-- Membership `counterexampleA0 ∈ counterexampleA`. -/
theorem counterexampleA0_mem : counterexampleA0 ∈ counterexampleA := by
  simp [counterexampleA0, z2, z5, z3]

private lemma one_mem_counterexampleA : (1 : CounterexampleGroup) ∈ counterexampleA := by
  change oneG.u = _ ∧ oneG.e = _ ∧ oneG.z = _ ∧ oneG.w = _
  simp [oneG, z2, z5, z3]

private lemma mul_mem_counterexampleA {x y : CounterexampleGroup}
    (hx : x ∈ counterexampleA) (hy : y ∈ counterexampleA) : x * y ∈ counterexampleA := by
  rcases x with ⟨ux, ax, ex, zx, wx⟩
  rcases y with ⟨uy, ay, ey, zy, wy⟩
  simp only [mem_counterexampleA_iff] at hx hy ⊢
  change ux = z2 ∧ ex = z5 ∧ zx = z3 ∧ wx = z3 at hx
  change uy = z2 ∧ ey = z5 ∧ zy = z3 ∧ wy = z3 at hy
  rcases hx with ⟨rfl, rfl, rfl, rfl⟩
  rcases hy with ⟨rfl, rfl, rfl, rfl⟩
  change (mulG ⟨z2, ax, z5, z3, z3⟩ ⟨z2, ay, z5, z3, z3⟩).u = z2 ∧
    (mulG ⟨z2, ax, z5, z3, z3⟩ ⟨z2, ay, z5, z3, z3⟩).e = z5 ∧
    (mulG ⟨z2, ax, z5, z3, z3⟩ ⟨z2, ay, z5, z3, z3⟩).z = z3 ∧
    (mulG ⟨z2, ax, z5, z3, z3⟩ ⟨z2, ay, z5, z3, z3⟩).w = z3
  simp only [mulG, eAg_zero_right, zAg_zero_right, wAg_zero_right,
    psiZ_zero_right, psiW_zero_right, thetaUz_zero_right, wPair_zero_left,
    xor2_zero, xor3_zero, xor5_zero, and_self]

private lemma inv_mem_counterexampleA {x : CounterexampleGroup} (hx : x ∈ counterexampleA) :
    x⁻¹ ∈ counterexampleA := by
  rcases x with ⟨ux, ax, ex, zx, wx⟩
  simp only [mem_counterexampleA_iff] at hx ⊢
  change ux = z2 ∧ ex = z5 ∧ zx = z3 ∧ wx = z3 at hx
  rcases hx with ⟨rfl, rfl, rfl, rfl⟩
  change (invG ⟨z2, ax, z5, z3, z3⟩).u = z2 ∧ (invG ⟨z2, ax, z5, z3, z3⟩).e = z5 ∧
    (invG ⟨z2, ax, z5, z3, z3⟩).z = z3 ∧ (invG ⟨z2, ax, z5, z3, z3⟩).w = z3
  simp only [invG, mulG, eAg_zero_right, zAg_zero_right, wAg_zero_right,
    psiZ_zero_right, psiW_zero_right, thetaUz_zero_right, wPair_zero_right,
    xor3_zero, xor2_self, xor3_self, xor5_self, and_self]

private def counterexampleASubgroup : Subgroup CounterexampleGroup where
  carrier := counterexampleA
  one_mem' := one_mem_counterexampleA
  mul_mem' := mul_mem_counterexampleA
  inv_mem' := inv_mem_counterexampleA

private lemma mem_closure_counterexampleA_iff {x : CounterexampleGroup} :
    x ∈ Subgroup.closure counterexampleA ↔ x ∈ counterexampleA := by
  rw [show Subgroup.closure counterexampleA = counterexampleASubgroup from
    Subgroup.closure_eq counterexampleASubgroup]
  rfl

private def kerUA : Subgroup CounterexampleGroup where
  carrier := {x : CounterexampleGroup | x.u = z2 ∧ x.a = z3}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    change (mulG x y).u = z2 ∧ (mulG x y).a = z3
    simp only [mulG, hx.1, hy.1, hx.2, hy.2, xor2_zero, xor3_zero, and_self]
  inv_mem' {x} hx := by
    change (invG x).u = z2 ∧ (invG x).a = z3
    simp only [invG, mulG, hx.1, hx.2, xor2_zero, xor3_zero, and_self]

private lemma mem_kerUA_iff {x : CounterexampleGroup} : x ∈ kerUA ↔ x.u = z2 ∧ x.a = z3 :=
  Iff.rfl

private lemma mul_u_eq (x y : CounterexampleGroup) : (x * y).u = xor2 x.u y.u := by rfl
private lemma mul_a_eq (x y : CounterexampleGroup) : (x * y).a = xor3 x.a y.a := by rfl

private lemma inv_u_eq (x : CounterexampleGroup) : x⁻¹.u = x.u := by
  change (invG x).u = x.u; simp only [invG, mulG, xor2_zero]

private lemma inv_a_eq (x : CounterexampleGroup) : x⁻¹.a = x.a := by
  change (invG x).a = x.a; simp only [invG, mulG, xor3_zero]

private lemma commutatorElement_mem_kerUA (x y : CounterexampleGroup) : ⁅x, y⁆ ∈ kerUA := by
  rw [commutatorElement_def, mem_kerUA_iff]
  simp only [mul_u_eq, mul_a_eq, inv_u_eq, inv_a_eq]
  have h2a : Std.Associative xor2 := ⟨xor2_assoc⟩
  have h2c : Std.Commutative xor2 := ⟨xor2_comm⟩
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  constructor
  · calc
      xor2 (xor2 (xor2 x.u y.u) x.u) y.u = xor2 (xor2 x.u x.u) (xor2 y.u y.u) := by ac_rfl
      _ = z2 := by simp [xor2_self]
  · calc
      xor3 (xor3 (xor3 x.a y.a) x.a) y.a = xor3 (xor3 x.a x.a) (xor3 y.a y.a) := by ac_rfl
      _ = z3 := by simp [xor3_self]

private lemma commutator_top_closureA_le_kerUA :
    ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆ ≤ kerUA :=
  commutator_le.mpr fun g _ y _ ↦ commutatorElement_mem_kerUA g y

private lemma ceB_mem : ceB ∈ counterexampleA := by simp [ceB, z2, z5, z3]
private lemma ceA1_mem : ceA1 ∈ counterexampleA := by simp [ceA1, z2, z5, z3]

private def ceE1 : CounterexampleGroup := ⟨z2, z3, (false, true, false, false, false), z3, z3⟩
private def ceE2 : CounterexampleGroup := ⟨z2, z3, (false, false, true, false, false), z3, z3⟩
private def ceE12 : CounterexampleGroup := ⟨z2, z3, (false, true, true, false, false), z3, z3⟩

private lemma ceE1_eq : ceE1 = ⁅counterexampleH0, ceB⁆ := by decide
private lemma ceE2_eq : ceE2 = ⁅ceG01, ceB⁆ := by decide
private lemma ceE12_eq : ceE12 = ⁅ceG1, ceB⁆ := by decide
private lemma ceE1_eq_inv :
    ceE1 = counterexampleH0⁻¹ * ceB⁻¹ * counterexampleH0 * ceB := by decide
private lemma ceE2_eq_inv : ceE2 = ceG01⁻¹ * ceB⁻¹ * ceG01 * ceB := by decide
private lemma ceE12_eq_inv : ceE12 = ceG1⁻¹ * ceB⁻¹ * ceG1 * ceB := by decide

/-- The four `H`-conjugacy-class cover elements `[1, e₁, e₂, e₁ * e₂]` in
`H = ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆`. -/
def counterexampleCovers :
    Fin 4 → ↥⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆
  | 0 => 1
  | 1 => ⟨⟨z2, z3, (false, true, false, false, false), z3, z3⟩, by
      rw [show (⟨z2, z3, (false, true, false, false, false), z3, z3⟩ : CounterexampleGroup) =
        ⁅counterexampleH0, ceB⁆ from ceE1_eq]
      exact commutator_mem_commutator (mem_top _) (subset_closure ceB_mem)⟩
  | 2 => ⟨⟨z2, z3, (false, false, true, false, false), z3, z3⟩, by
      rw [show (⟨z2, z3, (false, false, true, false, false), z3, z3⟩ : CounterexampleGroup) =
        ⁅ceG01, ceB⁆ from ceE2_eq]
      exact commutator_mem_commutator (mem_top _) (subset_closure ceB_mem)⟩
  | 3 => ⟨⟨z2, z3, (false, true, true, false, false), z3, z3⟩, by
      rw [show (⟨z2, z3, (false, true, true, false, false), z3, z3⟩ : CounterexampleGroup) =
        ⁅ceG1, ceB⁆ from ceE12_eq]
      exact commutator_mem_commutator (mem_top _) (subset_closure ceB_mem)⟩

private lemma counterexampleCovers_inv (i : Fin 4) :
    (counterexampleCovers i)⁻¹ = counterexampleCovers i := by
  fin_cases i <;> apply Subtype.ext <;> decide

private lemma inv_e_eq (c : CounterexampleGroup) : c⁻¹.e = xor5 c.e (eAg c.a c.u) := by
  have he : (c * c⁻¹).e = (1 : CounterexampleGroup).e :=
    congrArg CounterexampleGroup.e (mul_inv_cancel c)
  change (mulG c c⁻¹).e = z5 at he
  simp only [mulG, inv_u_eq] at he
  have h5a : Std.Associative xor5 := ⟨xor5_assoc⟩
  have h5c : Std.Commutative xor5 := ⟨xor5_comm⟩
  calc
    c⁻¹.e = xor5 (xor5 c.e (eAg c.a c.u)) (xor5 (xor5 c.e (eAg c.a c.u)) c⁻¹.e) := by
      rw [← h5a.assoc, xor5_self, zero_xor5]
    _ = xor5 (xor5 c.e (eAg c.a c.u)) (xor5 (eAg c.a c.u) (xor5 c.e c⁻¹.e)) := by
      congr 1; ac_rfl
    _ = xor5 c.e (eAg c.a c.u) := by rw [he, xor5_zero]

private lemma inv_mem_kerUA {h : CounterexampleGroup} (hh : h ∈ kerUA) :
    h⁻¹ = ⟨z2, z3, h.e, h.z, xor3 h.w (wPair h.e h.e)⟩ := by
  rw [mem_kerUA_iff] at hh
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  refine inv_eq_of_mul_eq_one_right ?_
  change mulG h ⟨z2, z3, h.e, h.z, xor3 h.w (wPair h.e h.e)⟩ = oneG
  simp only [mulG, oneG, hh.1, hh.2, eAg_zero_right, zAg_zero_right, wAg_zero_right,
    psiZ_zero_left, psiW_zero_left, thetaUz_zero_left, wPair_zero_left,
    xor2_zero, zero_xor3, xor3_zero, zero_xor5, xor5_self, xor3_self,
    CounterexampleGroup.ext_iff, true_and]
  calc
    xor3 h.w (xor3 (xor3 h.w (wPair h.e h.e)) (wPair h.e h.e))
        = xor3 (xor3 h.w h.w) (xor3 (wPair h.e h.e) (wPair h.e h.e)) := by ac_rfl
    _ = z3 := by simp [xor3_self]

private lemma conj_kerUA_mem_and_e {x : CounterexampleGroup} (hx : x ∈ kerUA)
    (c : CounterexampleGroup) : c * x * c⁻¹ ∈ kerUA ∧ (c * x * c⁻¹).e = x.e := by
  rw [mem_kerUA_iff] at hx ⊢
  have h2a : Std.Associative xor2 := ⟨xor2_assoc⟩
  have h2c : Std.Commutative xor2 := ⟨xor2_comm⟩
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  have h5a : Std.Associative xor5 := ⟨xor5_assoc⟩
  have h5c : Std.Commutative xor5 := ⟨xor5_comm⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mul_u_eq, inv_u_eq, hx.1, xor2_zero, xor2_self]
  · simp only [mul_a_eq, inv_a_eq, hx.2, xor3_zero, xor3_self]
  · change (mulG (mulG c x) c⁻¹).e = x.e
    simp only [mulG, hx.1, hx.2, eAg_zero_right, zero_xor5, xor3_zero, inv_u_eq, inv_e_eq]
    calc
      xor5 (eAg c.a c.u) (xor5 (xor5 c.e x.e) (xor5 c.e (eAg c.a c.u)))
          = xor5 x.e (xor5 (xor5 (eAg c.a c.u) (eAg c.a c.u)) (xor5 c.e c.e)) := by ac_rfl
      _ = x.e := by simp [xor5_self, xor5_zero]

private lemma conj_mem_kerUA {h x : CounterexampleGroup} (hh : h ∈ kerUA) (hx : x ∈ kerUA) :
    h * x * h⁻¹ = ⟨z2, z3, x.e, x.z, xor3 x.w (xor3 (wPair h.e x.e) (wPair x.e h.e))⟩ := by
  have hinv := inv_mem_kerUA hh
  rw [mem_kerUA_iff] at hh hx
  change mulG (mulG h x) h⁻¹ = _
  rw [hinv]
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  have h5a : Std.Associative xor5 := ⟨xor5_assoc⟩
  have h5c : Std.Commutative xor5 := ⟨xor5_comm⟩
  simp only [mulG, hh.1, hh.2, hx.1, hx.2, eAg_zero_right, zAg_zero_right, wAg_zero_right,
    psiZ_zero_left, psiW_zero_left, thetaUz_zero_left, wPair_zero_left,
    zero_xor3, zero_xor5, xor2_zero, xor3_zero, wPair_add_left]
  refine CounterexampleGroup.ext rfl rfl ?_ ?_ ?_
  · calc
      xor5 (xor5 h.e x.e) h.e = xor5 x.e (xor5 h.e h.e) := by ac_rfl
      _ = x.e := by rw [xor5_self, xor5_zero]
  · calc
      xor3 (xor3 h.z x.z) h.z = xor3 x.z (xor3 h.z h.z) := by ac_rfl
      _ = x.z := by rw [xor3_self, xor3_zero]
  · calc
      xor3 (xor3 h.w (xor3 x.w (wPair h.e x.e)))
          (xor3 (xor3 h.w (wPair h.e h.e)) (xor3 (wPair h.e h.e) (wPair x.e h.e)))
          = xor3 x.w (xor3 (xor3 (xor3 h.w h.w) (xor3 (wPair h.e h.e) (wPair h.e h.e)))
              (xor3 (wPair h.e x.e) (wPair x.e h.e))) := by ac_rfl
      _ = xor3 x.w (xor3 (wPair h.e x.e) (wPair x.e h.e)) := by
        simp only [xor3_self, zero_xor3]

private lemma commutator_A_e_eq (g : CounterexampleGroup) {a : CounterexampleGroup}
    (ha : a ∈ counterexampleA) : ⁅g, a⁆.e = eAg a.a g.u := by
  have ha_inv : a⁻¹ = a := by
    rcases a with ⟨ua, aa, ea, za, wa⟩
    simp only [mem_counterexampleA_iff] at ha
    change ua = z2 ∧ ea = z5 ∧ za = z3 ∧ wa = z3 at ha
    rcases ha with ⟨rfl, rfl, rfl, rfl⟩
    refine inv_eq_of_mul_eq_one_right ?_
    change mulG ⟨z2, aa, z5, z3, z3⟩ ⟨z2, aa, z5, z3, z3⟩ = oneG
    simp [mulG, eAg_zero_right, zAg_zero_right, wAg_zero_right,
      psiZ_zero_right, psiW_zero_right, thetaUz_zero_right, wPair_zero_left,
      xor2_self, xor3_self, xor5_self, oneG]
  rw [commutatorElement_def, ha_inv]
  change (mulG (mulG (mulG g a) g⁻¹) a).e = eAg a.a g.u
  simp only [mem_counterexampleA_iff] at ha
  change a.u = z2 ∧ a.e = z5 ∧ a.z = z3 ∧ a.w = z3 at ha
  rcases ha with ⟨hau, hae, _, _⟩
  simp only [mulG, hau, hae, eAg_zero_right, zero_xor5, xor5_zero,
    inv_u_eq, inv_a_eq, inv_e_eq, eAg_add_left]
  have h5a : Std.Associative xor5 := ⟨xor5_assoc⟩
  have h5c : Std.Commutative xor5 := ⟨xor5_comm⟩
  calc
    xor5 (xor5 (eAg g.a g.u) (eAg a.a g.u)) (xor5 g.e (xor5 g.e (eAg g.a g.u)))
        = xor5 (eAg a.a g.u) (xor5 (xor5 (eAg g.a g.u) (eAg g.a g.u)) (xor5 g.e g.e)) := by
          ac_rfl
    _ = eAg a.a g.u := by simp [xor5_self, xor5_zero]

private def dot3 (c w : Bool × Bool × Bool) : Bool :=
  xor (xor (c.1 && w.1) (c.2.1 && w.2.1)) (c.2.2 && w.2.2)

private lemma exists_hyperplaneNormal (a : Bool × Bool × Bool) (u : Bool × Bool) :
    ∃ c : Bool × Bool × Bool, c ≠ z3 ∧
      ∀ eh : Bool × Bool × Bool × Bool × Bool,
        dot3 c (xor3 (wPair eh (eAg a u)) (wPair (eAg a u) eh)) = false := by
  let c : Bool × Bool × Bool :=
    if !u.2 then (false, false, true)
    else if !u.1 then (true, true, false)
    else (true, false, false)
  refine ⟨c, ?_, ?_⟩
  · rcases u with ⟨_ | _, _ | _⟩ <;> decide
  · rcases u with ⟨_ | _, _ | _⟩ <;> dsimp [c] <;> decide +revert

private lemma kerUA_conjClass_le_four_of_e_eq {H : Subgroup CounterexampleGroup} (hH : H ≤ kerUA)
    {x : ↥H} {a : Bool × Bool × Bool} {u : Bool × Bool}
    (he : (x : CounterexampleGroup).e = eAg a u) :
    (ConjClasses.mk x).carrier.Finite ∧ (ConjClasses.mk x).carrier.ncard ≤ 4 := by
  obtain ⟨c, hc_ne, hc_orth⟩ := exists_hyperplaneNormal a u
  let S : Set (Bool × Bool × Bool) := {w : Bool × Bool × Bool | dot3 c w = false}
  have hS_eq : S = ↑(Finset.univ.filter fun w : Bool × Bool × Bool ↦ dot3 c w = false) := by
    ext w; simp [S]
  have hfin_card :
      ∀ c' : Bool × Bool × Bool, c' ≠ z3 →
        (Finset.univ.filter fun w : Bool × Bool × Bool ↦ dot3 c' w = false).card = 4 := by
    decide
  have hS_card : S.ncard = 4 := by
    rw [hS_eq, Set.ncard_coe_finset]
    exact hfin_card c hc_ne
  let f : (ConjClasses.mk x).carrier → S := fun y ↦
    ⟨xor3 y.1.1.w x.1.w, by
      obtain ⟨h', hh'⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp y.2)).symm
      have hy_val : y.1.1 = h'.1 * x.1 * h'.1⁻¹ := congrArg Subtype.val hh'.symm
      have hconj := conj_mem_kerUA (hH h'.2) (hH x.2)
      rw [← hy_val] at hconj
      have hw : y.1.1.w = xor3 x.1.w (xor3 (wPair h'.1.e x.1.e) (wPair x.1.e h'.1.e)) :=
        congrArg CounterexampleGroup.w hconj
      change dot3 c (xor3 y.1.1.w x.1.w) = false
      have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
      have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
      rw [hw]
      have hcancel :
          xor3 (xor3 x.1.w (xor3 (wPair h'.1.e x.1.e) (wPair x.1.e h'.1.e))) x.1.w =
            xor3 (wPair h'.1.e x.1.e) (wPair x.1.e h'.1.e) := by
        calc
          _ = xor3 (xor3 x.1.w x.1.w) (xor3 (wPair h'.1.e x.1.e) (wPair x.1.e h'.1.e)) := by
            ac_rfl
          _ = _ := by rw [xor3_self, zero_xor3]
      rw [hcancel, he]
      exact hc_orth h'.1.e⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨y₁, hy₁H⟩, hy₁⟩ ⟨⟨y₂, hy₂H⟩, hy₂⟩ hfeq
    simp only [f, Subtype.mk.injEq] at hfeq
    obtain ⟨h₁, hh₁⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hy₁)).symm
    obtain ⟨h₂, hh₂⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hy₂)).symm
    have h1 := conj_mem_kerUA (hH h₁.2) (hH x.2)
    have h2 := conj_mem_kerUA (hH h₂.2) (hH x.2)
    have hy1_eq : y₁ = h₁.1 * x.1 * h₁.1⁻¹ := congrArg Subtype.val hh₁.symm
    have hy2_eq : y₂ = h₂.1 * x.1 * h₂.1⁻¹ := congrArg Subtype.val hh₂.symm
    rw [← hy1_eq] at h1
    rw [← hy2_eq] at h2
    have hw_eq : y₁.w = y₂.w := by
      have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
      calc
        y₁.w = xor3 (xor3 y₁.w x.1.w) x.1.w := by rw [h3a.assoc, xor3_self, xor3_zero]
        _ = xor3 (xor3 y₂.w x.1.w) x.1.w := by rw [hfeq]
        _ = y₂.w := by rw [h3a.assoc, xor3_self, xor3_zero]
    apply Subtype.ext; apply Subtype.ext
    exact CounterexampleGroup.ext
      ((congrArg CounterexampleGroup.u h1).trans (congrArg CounterexampleGroup.u h2).symm)
      ((congrArg CounterexampleGroup.a h1).trans (congrArg CounterexampleGroup.a h2).symm)
      ((congrArg CounterexampleGroup.e h1).trans (congrArg CounterexampleGroup.e h2).symm)
      ((congrArg CounterexampleGroup.z h1).trans (congrArg CounterexampleGroup.z h2).symm)
      hw_eq
  refine ⟨Finite.of_injective f hf_inj, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f hf_inj).trans_eq (by rw [Nat.card_coe_set_eq, hS_card])

private lemma c0_val_eq :
    ⁅counterexampleH0, counterexampleA0⁆ =
      ⟨z2, z3, (true, false, false, false, false), z3, z3⟩ := by
  decide

private lemma c0_conj_eq (b0 b1 : Bool) (eh : Bool × Bool × Bool × Bool × Bool)
    (h1 : eh.2.1 = b0) (h2 : xor eh.2.2.1 eh.2.2.2.1 = b1) :
    xor3 z3 (xor3 (wPair eh (true, false, false, false, false))
      (wPair (true, false, false, false, false) eh)) = (b0, b1, false) := by
  rcases eh with ⟨_, _, _, _, _⟩
  dsimp only at h1 h2
  subst h1 h2
  simp [wPair, xor3, z3]

private lemma ha0_cover_and_card :
    let H := ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆
    let c0 : ↥H := ⟨⁅counterexampleH0, counterexampleA0⁆,
      commutator_mem_commutator (mem_top counterexampleH0) (subset_closure counterexampleA0_mem)⟩
    (ConjClasses.mk c0).carrier =
      Set.range (fun i : Fin 4 ↦ counterexampleCovers i * c0 * (counterexampleCovers i)⁻¹) ∧
    (ConjClasses.mk c0).carrier =
      Set.range (fun i : Fin 4 ↦ (counterexampleCovers i)⁻¹ * c0 * counterexampleCovers i) ∧
    (ConjClasses.mk c0).carrier.ncard = 4 := by
  intro H c0
  have hcov_eq :
      (ConjClasses.mk c0).carrier =
        Set.range (fun i : Fin 4 ↦ counterexampleCovers i * c0 * (counterexampleCovers i)⁻¹) := by
    ext y
    constructor
    · intro hy
      obtain ⟨h', hh'⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
      have hy_val : y.1 = h'.1 * c0.1 * h'.1⁻¹ := congrArg Subtype.val hh'.symm
      have hconj := conj_mem_kerUA (commutator_top_closureA_le_kerUA h'.2)
        (commutator_top_closureA_le_kerUA c0.2)
      have hc0 : c0.1 = ⁅counterexampleH0, counterexampleA0⁆ := rfl
      rw [← hy_val, hc0, c0_val_eq] at hconj
      rcases hb0 : h'.1.e.2.1 with _ | _ <;>
        rcases hb1 : xor h'.1.e.2.2.1 h'.1.e.2.2.2.1 with _ | _
      · refine ⟨0, Subtype.ext ?_⟩
        rw [hconj, c0_conj_eq false false _ hb0 hb1]; decide
      · refine ⟨2, Subtype.ext ?_⟩
        rw [hconj, c0_conj_eq false true _ hb0 hb1]; decide
      · refine ⟨1, Subtype.ext ?_⟩
        rw [hconj, c0_conj_eq true false _ hb0 hb1]; decide
      · refine ⟨3, Subtype.ext ?_⟩
        rw [hconj, c0_conj_eq true true _ hb0 hb1]; decide
    · rintro ⟨i, rfl⟩
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨(counterexampleCovers i)⁻¹, by group⟩
  have hcov_inv :
      (ConjClasses.mk c0).carrier =
        Set.range (fun i : Fin 4 ↦ (counterexampleCovers i)⁻¹ * c0 * counterexampleCovers i) := by
    rw [hcov_eq]
    refine congrArg Set.range (funext fun i ↦ ?_)
    rw [counterexampleCovers_inv i]
  have hinj :
      Function.Injective (fun i : Fin 4 ↦
        counterexampleCovers i * c0 * (counterexampleCovers i)⁻¹) := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij' (by decide)
  refine ⟨hcov_eq, hcov_inv, ?_⟩
  rw [hcov_eq, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma ceB_mem_normalCore :
    ceB ∈ (centralizer (Set.range fun i : Fin 4 ↦
      (counterexampleCovers i : CounterexampleGroup))).normalCore := by
  rw [normalCore_eq_iInf_comap_conj, mem_iInf]
  intro g
  rw [mem_comap]
  change g * ceB * g⁻¹ ∈ centralizer (Set.range fun i : Fin 4 ↦
    (counterexampleCovers i : CounterexampleGroup))
  rw [mem_centralizer_iff]
  rintro _ ⟨i, rfl⟩
  have hcomm : Commute (counterexampleCovers i : CounterexampleGroup) (g * ceB * g⁻¹) ↔
      Commute (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g) ceB := by
    simp only [Commute, SemiconjBy]
    constructor <;> intro h
    · calc
        (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g) * ceB
            = g⁻¹ * ((counterexampleCovers i : CounterexampleGroup) * (g * ceB * g⁻¹)) * g := by
              group
        _ = g⁻¹ * ((g * ceB * g⁻¹) * (counterexampleCovers i : CounterexampleGroup)) * g := by
              rw [h]
        _ = ceB * (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g) := by group
    · calc
        (counterexampleCovers i : CounterexampleGroup) * (g * ceB * g⁻¹)
            = g * ((g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g) * ceB) * g⁻¹ := by
              group
        _ = g * (ceB * (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g)) * g⁻¹ := by
              rw [h]
        _ = (g * ceB * g⁻¹) * (counterexampleCovers i : CounterexampleGroup) := by group
  change Commute (counterexampleCovers i : CounterexampleGroup) (g * ceB * g⁻¹)
  rw [hcomm]
  change (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g) * ceB =
    ceB * (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g)
  have hker := conj_kerUA_mem_and_e
    (commutator_top_closureA_le_kerUA (counterexampleCovers i).2) g⁻¹
  have hinv_eq : g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * g =
      g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹ := by rw [inv_inv]
  rw [hinv_eq]
  have hk_ker : g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹ ∈ kerUA := hker.1
  have hk_e : (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹).e.1 = false ∧
      (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹).e.2.2.2.1 = false ∧
      (g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹).e.2.2.2.2 = false := by
    rw [hker.2]
    fin_cases i <;> decide
  set k := g⁻¹ * (counterexampleCovers i : CounterexampleGroup) * (g⁻¹)⁻¹
  rcases hk_ker with ⟨hku, hka⟩
  rcases hk_e with ⟨he0, he3, he4⟩
  rcases k with ⟨ku, ka, ⟨ke0, ke1, ke2, ke3, ke4⟩, kz, kw⟩
  dsimp only at hku hka he0 he3 he4
  subst hku hka he0 he3 he4
  change mulG ⟨z2, z3, (false, ke1, ke2, false, false), kz, kw⟩ ceB =
    mulG ceB ⟨z2, z3, (false, ke1, ke2, false, false), kz, kw⟩
  have hpsiZ : psiZ (false, true, false) (false, ke1, ke2, false, false) = z3 := by
    simp [psiZ, z3]
  have hpsiW : psiW (false, true, false) (false, ke1, ke2, false, false) = z3 := by
    simp [psiW, z3]
  simp only [mulG, ceB, eAg_zero_right, zAg_zero_right, wAg_zero_right,
    psiZ_zero_right, psiW_zero_right,
    thetaUz_zero_left, thetaUz_zero_right, wPair_zero_left, wPair_zero_right,
    hpsiZ, hpsiW, xor2_zero, xor3_zero, zero_xor3, xor5_zero, zero_xor5]

private def n0Subgroup : Subgroup CounterexampleGroup where
  carrier := {x : CounterexampleGroup |
    x.u = z2 ∧ x.a = z3 ∧ x.e = z5 ∧ x.z = z3 ∧ x.w.2.2 = false}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    change (mulG x y).u = z2 ∧ (mulG x y).a = z3 ∧ (mulG x y).e = z5 ∧
      (mulG x y).z = z3 ∧ (mulG x y).w.2.2 = false
    simp only [mulG, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4,
      eAg_zero_right, zAg_zero_right, wAg_zero_right, psiZ_zero_left, psiW_zero_left,
      thetaUz_zero_left, wPair_zero_left, xor2_zero, xor3_zero, xor5_zero, true_and]
    simp only [xor3, hx5, hy5, Bool.xor_false]
  inv_mem' {x} hx := by
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    change (invG x).u = z2 ∧ (invG x).a = z3 ∧ (invG x).e = z5 ∧
      (invG x).z = z3 ∧ (invG x).w.2.2 = false
    simp only [invG, mulG, hx1, hx2, hx3, hx4,
      eAg_zero_right, zAg_zero_right, wAg_zero_right, psiZ_zero_left, psiW_zero_left,
      thetaUz_zero_left, wPair_zero_left, xor2_zero, xor3_zero, zero_xor3, xor5_zero, true_and]
    exact hx5

private lemma mem_n0Subgroup_iff {x : CounterexampleGroup} :
    x ∈ n0Subgroup ↔ x.u = z2 ∧ x.a = z3 ∧ x.e = z5 ∧ x.z = z3 ∧ x.w.2.2 = false :=
  Iff.rfl

private def ka0Subgroup : Subgroup CounterexampleGroup where
  carrier := {x : CounterexampleGroup |
    x.u = z2 ∧ x.a = z3 ∧ x.e.2.1 = false ∧ x.e.2.2.2.2 = false ∧
      x.e.2.2.1 = x.e.2.2.2.1}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    change (mulG x y).u = z2 ∧ (mulG x y).a = z3 ∧ (mulG x y).e.2.1 = false ∧
      (mulG x y).e.2.2.2.2 = false ∧ (mulG x y).e.2.2.1 = (mulG x y).e.2.2.2.1
    simp only [mulG, hx1, hx2, hy1, hy2, eAg_zero_right, xor2_zero, xor3_zero,
      z5, xor5, hx3, hx4, hx5, hy3, hy4, hy5, Bool.xor_self, true_and]
  inv_mem' {x} hx := by
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [inv_u_eq, hx1]
    · rw [inv_a_eq, hx2]
    · rw [inv_e_eq, hx1, hx2, eAg_zero_right, xor5_zero, hx3]
    · rw [inv_e_eq, hx1, hx2, eAg_zero_right, xor5_zero, hx4]
    · rw [inv_e_eq, hx1, hx2, eAg_zero_right, xor5_zero, hx5]

private lemma mem_ka0Subgroup_iff {x : CounterexampleGroup} :
    x ∈ ka0Subgroup ↔
      x.u = z2 ∧ x.a = z3 ∧ x.e.2.1 = false ∧ x.e.2.2.2.2 = false ∧
        x.e.2.2.1 = x.e.2.2.2.1 :=
  Iff.rfl

private lemma comm_top_a0_le_ka0 :
    ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.zpowers counterexampleA0⁆ ≤ ka0Subgroup := by
  rw [commutator_zpowers_eq_closure ⊤ (by rw [normalizer_eq_top]; trivial), closure_le]
  rintro _ ⟨g, -, rfl⟩
  have hker := commutatorElement_mem_kerUA g counterexampleA0
  have he := commutator_A_e_eq g counterexampleA0_mem
  rw [mem_kerUA_iff] at hker
  change ⁅g, counterexampleA0⁆ ∈ ka0Subgroup
  rw [mem_ka0Subgroup_iff, he]
  refine ⟨hker.1, hker.2, ?_, ?_, ?_⟩
  · simp only [eAg, counterexampleA0, Bool.false_and, Bool.xor_self]
  · simp only [eAg, counterexampleA0, Bool.false_and]
  · simp only [eAg, counterexampleA0, Bool.false_and, Bool.true_and, Bool.xor_false]

private lemma comm_kerUA_ka0_le_n0 : ⁅kerUA, ka0Subgroup⁆ ≤ n0Subgroup := by
  rw [commutator_le]
  intro h hh k hk
  rw [mem_ka0Subgroup_iff] at hk
  have hk_ker : k ∈ kerUA := ⟨hk.1, hk.2.1⟩
  have hconj := conj_mem_kerUA hh hk_ker
  have hkinv := inv_mem_kerUA hk_ker
  have hcomm : ⁅h, k⁆ = (h * k * h⁻¹) * k⁻¹ := by
    rw [commutatorElement_def, mul_assoc, mul_assoc]
  rw [hcomm, hconj, hkinv]
  rcases hk with ⟨_, _, _, hke4, hke23⟩
  change mulG ⟨z2, z3, k.e, k.z, xor3 k.w (xor3 (wPair h.e k.e) (wPair k.e h.e))⟩
    ⟨z2, z3, k.e, k.z, xor3 k.w (wPair k.e k.e)⟩ ∈ n0Subgroup
  rw [mem_n0Subgroup_iff]
  have h3a : Std.Associative xor3 := ⟨xor3_assoc⟩
  have h3c : Std.Commutative xor3 := ⟨xor3_comm⟩
  simp only [mulG, eAg_zero_right, zAg_zero_right, wAg_zero_right, psiZ_zero_left,
    psiW_zero_left, thetaUz_zero_left, wPair_zero_left, xor2_zero, zero_xor3, xor3_zero,
    zero_xor5, xor5_self, xor3_self, true_and]
  have hw1 :
      xor3 (xor3 k.w (xor3 (wPair h.e k.e) (wPair k.e h.e)))
          (xor3 (xor3 k.w (wPair k.e k.e)) (wPair k.e k.e)) =
        xor3 (wPair h.e k.e) (wPair k.e h.e) := by
    calc
      _ = xor3 (xor3 (xor3 k.w k.w) (xor3 (wPair k.e k.e) (wPair k.e k.e)))
            (xor3 (wPair h.e k.e) (wPair k.e h.e)) := by ac_rfl
      _ = xor3 (wPair h.e k.e) (wPair k.e h.e) := by simp only [xor3_self, zero_xor3]
  rw [hw1]
  simp only [xor3, wPair, hke4, hke23, Bool.false_and, Bool.xor_self]

end CounterexampleData

section CounterexampleTheorems

open CounterexampleGroup

/-- **Concrete refutation of `` on `CounterexampleGroup`.** With `K = 1`, `m = 4`,
`n = 64`, `A = counterexampleA`, `E = {1}`, `h₀ = counterexampleH0`, `a₀ = counterexampleA0`,
and `h = counterexampleCovers`, every hypothesis of Section 4 of
`main.tex` holds, yet
`¬ (⁅H, ⁅(⊤ : Subgroup CounterexampleGroup), V₀ ⊓ Subgroup.closure counterexampleA⁆⁆ ≤ S)`. -/
theorem lemma_two_counterexample :
    let H := ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆
    let V₀ := (centralizer (Set.range fun i : Fin 4 ↦
      (counterexampleCovers i : CounterexampleGroup))).normalCore
    let S := ⁅H, ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.zpowers counterexampleA0⁆⁆
    let X : Set CounterexampleGroup := Group.conjugatesOfSet
      {c : CounterexampleGroup | ∃ g : CounterexampleGroup, ∃ a ∈ counterexampleA, ⁅g, a⁆ = c}
    let X_inv : Set CounterexampleGroup := Group.conjugatesOfSet
      {c : CounterexampleGroup | ∃ g : CounterexampleGroup,
        ∃ a ∈ counterexampleA, g⁻¹ * a⁻¹ * g * a = c}
    IsApproximateSubgroup (1 : ℝ) counterexampleA ∧
    counterexampleA⁻¹ = counterexampleA ∧
    counterexampleA * counterexampleA ⊆ counterexampleE * counterexampleA ∧
    counterexampleE.Finite ∧ counterexampleE.ncard ≤ 1 ∧
    ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleE⁆ ≤
      centralizer (H : Set CounterexampleGroup) ∧
    (∀ g : CounterexampleGroup, ∀ a ∈ counterexampleA,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ 64) ∧
    (ConjClasses.mk (⟨⁅counterexampleH0, counterexampleA0⁆,
      commutator_mem_commutator (mem_top counterexampleH0)
        (subset_closure counterexampleA0_mem)⟩ : ↥H)).carrier.ncard = 4 ∧
    (ConjClasses.mk (⟨⁅counterexampleH0, counterexampleA0⁆,
      commutator_mem_commutator (mem_top counterexampleH0)
        (subset_closure counterexampleA0_mem)⟩ : ↥H)).carrier =
      Set.range (fun i : Fin 4 ↦ counterexampleCovers i *
        ⟨⁅counterexampleH0, counterexampleA0⁆,
          commutator_mem_commutator (mem_top counterexampleH0)
            (subset_closure counterexampleA0_mem)⟩ *
        (counterexampleCovers i)⁻¹) ∧
    (ConjClasses.mk (⟨⁅counterexampleH0, counterexampleA0⁆,
      commutator_mem_commutator (mem_top counterexampleH0)
        (subset_closure counterexampleA0_mem)⟩ : ↥H)).carrier =
      Set.range (fun i : Fin 4 ↦ (counterexampleCovers i)⁻¹ *
        ⟨⁅counterexampleH0, counterexampleA0⁆,
          commutator_mem_commutator (mem_top counterexampleH0)
            (subset_closure counterexampleA0_mem)⟩ *
        counterexampleCovers i) ∧
    (∀ i : Fin 4, Monoid.setWordLength X (counterexampleCovers i : CounterexampleGroup) ≤ 4 - 1) ∧
    (∀ i : Fin 4,
      Monoid.setWordLength X_inv (counterexampleCovers i : CounterexampleGroup) ≤ 4 - 1) ∧
    (∀ (g b : CounterexampleGroup) (hb : b ∈ Subgroup.closure counterexampleA),
      (ConjClasses.mk (⟨⁅g, b⁆,
        commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, b⁆,
        commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.ncard ≤ 4) ∧
    ¬ (⁅H, ⁅(⊤ : Subgroup CounterexampleGroup), V₀ ⊓ Subgroup.closure counterexampleA⁆⁆ ≤ S) := by
  intro H V₀ S X X_inv
  have hA_sub : IsApproximateSubgroup (1 : ℝ) counterexampleA := by
    change IsApproximateSubgroup (1 : ℝ) (counterexampleASubgroup : Set CounterexampleGroup)
    exact IsApproximateSubgroup.subgroup
  have hA_inv : counterexampleA⁻¹ = counterexampleA := hA_sub.inv_eq_self
  have hA_cov : counterexampleA * counterexampleA ⊆ counterexampleE * counterexampleA := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    exact Set.mem_mul.mpr
      ⟨1, Set.mem_singleton 1, x * y, mul_mem_counterexampleA hx hy, one_mul _⟩
  have hE_fin : counterexampleE.Finite ∧ counterexampleE.ncard ≤ 1 :=
    ⟨Set.finite_singleton 1, (Set.ncard_singleton (1 : CounterexampleGroup)).le⟩
  have hE_cent :
      ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleE⁆ ≤
        centralizer (H : Set CounterexampleGroup) := by
    rw [counterexampleE_def, closure_singleton_one, commutator_bot_right]
    exact bot_le
  have hConj : ∀ g : CounterexampleGroup, ∀ a ∈ counterexampleA,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ 64 := by
    intro g a ha
    have hx_ker : ⁅g, a⁆ ∈ kerUA := commutatorElement_mem_kerUA g a
    let f : (ConjClasses.mk ⁅g, a⁆).carrier →
        (Bool × Bool × Bool) × (Bool × Bool × Bool) := fun y ↦ (y.1.z, y.1.w)
    have hf_inj : Function.Injective f := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      simp only [f, Prod.mk.injEq] at heq
      obtain ⟨c₁, hc₁⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp hy₁)).symm
      obtain ⟨c₂, hc₂⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp hy₂)).symm
      have h1 : y₁ ∈ kerUA ∧ y₁.e = ⁅g, a⁆.e := hc₁ ▸ conj_kerUA_mem_and_e hx_ker c₁
      have h2 : y₂ ∈ kerUA ∧ y₂.e = ⁅g, a⁆.e := hc₂ ▸ conj_kerUA_mem_and_e hx_ker c₂
      exact Subtype.ext (CounterexampleGroup.ext
        ((mem_kerUA_iff.mp h1.1).1.trans (mem_kerUA_iff.mp h2.1).1.symm)
        ((mem_kerUA_iff.mp h1.1).2.trans (mem_kerUA_iff.mp h2.1).2.symm)
        (h1.2.trans h2.2.symm) heq.1 heq.2)
    have hfin : Finite (ConjClasses.mk ⁅g, a⁆).carrier := Finite.of_injective f hf_inj
    refine ⟨hfin, ?_⟩
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective f hf_inj).trans_eq (by simp [Nat.card_eq_fintype_card])
  obtain ⟨hcov_eq, hcov_inv, ha₀_card⟩ := ha0_cover_and_card
  have hlen_X : ∀ i : Fin 4,
      Monoid.setWordLength X (counterexampleCovers i : CounterexampleGroup) ≤ 4 - 1 := by
    intro i
    fin_cases i
    · change Monoid.setWordLength X (1 : CounterexampleGroup) ≤ 4 - 1; simp
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE1, ⟨counterexampleH0, ceB, ceB_mem, ceE1_eq.symm⟩, IsConj.refl _⟩
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE2, ⟨ceG01, ceB, ceB_mem, ceE2_eq.symm⟩, IsConj.refl _⟩
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE12, ⟨ceG1, ceB, ceB_mem, ceE12_eq.symm⟩, IsConj.refl _⟩
  have hlen_Xinv : ∀ i : Fin 4,
      Monoid.setWordLength X_inv (counterexampleCovers i : CounterexampleGroup) ≤ 4 - 1 := by
    intro i
    fin_cases i
    · change Monoid.setWordLength X_inv (1 : CounterexampleGroup) ≤ 4 - 1; simp
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE1, ⟨counterexampleH0, ceB, ceB_mem, ceE1_eq_inv.symm⟩, IsConj.refl _⟩
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE2, ⟨ceG01, ceB, ceB_mem, ceE2_eq_inv.symm⟩, IsConj.refl _⟩
    · refine (Monoid.setWordLength_le_one_of_mem ?_).trans (by decide)
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨ceE12, ⟨ceG1, ceB, ceB_mem, ceE12_eq_inv.symm⟩, IsConj.refl _⟩
  have hm_bound : ∀ (g b : CounterexampleGroup) (hb : b ∈ Subgroup.closure counterexampleA),
      (ConjClasses.mk (⟨⁅g, b⁆, commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, b⁆,
        commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.ncard ≤ 4 := by
    intro g b hb
    exact kerUA_conjClass_le_four_of_e_eq commutator_top_closureA_le_kerUA
      (commutator_A_e_eq g (mem_closure_counterexampleA_iff.mp hb))
  have hnot_le :
      ¬ (⁅H, ⁅(⊤ : Subgroup CounterexampleGroup),
          V₀ ⊓ Subgroup.closure counterexampleA⁆⁆ ≤ S) := by
    intro hle
    have hS_le_n0 : S ≤ n0Subgroup :=
      (commutator_mono commutator_top_closureA_le_kerUA comm_top_a0_le_ka0).trans
        comm_kerUA_ka0_le_n0
    have hmem_H : ⁅ceG1, ceA1⁆ ∈ H :=
      commutator_mem_commutator (mem_top ceG1) (subset_closure ceA1_mem)
    have hmem_V0A : ceB ∈ V₀ ⊓ Subgroup.closure counterexampleA :=
      ⟨ceB_mem_normalCore, subset_closure ceB_mem⟩
    have hmem_comm : ⁅ceG1, ceB⁆ ∈
        ⁅(⊤ : Subgroup CounterexampleGroup), V₀ ⊓ Subgroup.closure counterexampleA⁆ :=
      commutator_mem_commutator (mem_top ceG1) hmem_V0A
    have hviol_mem : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆ ∈ S :=
      hle (commutator_mem_commutator hmem_H hmem_comm)
    have hviol_n0 : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆ ∈ n0Subgroup := hS_le_n0 hviol_mem
    have hw2 : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆.w.2.2 = true := by decide
    have hw2f : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆.w.2.2 = false :=
      (mem_n0Subgroup_iff.mp hviol_n0).2.2.2.2
    rw [hw2] at hw2f
    cases hw2f
  exact ⟨hA_sub, hA_inv, hA_cov, hE_fin.1, hE_fin.2, hE_cent, hConj, ha₀_card, hcov_eq,
    hcov_inv, hlen_X, hlen_Xinv, hm_bound, hnot_le⟩

/-- **Existential refutation of ``.** There exist a finite group `G`, positive integers
`1 ≤ K`, `1 ≤ m ≤ n`, a `K`-approximate subgroup `A` with covering set `E` (`|E| ≤ K`, `[G, ⟨E⟩] ≤
C_G(H)`), conjugacy-class bound `n`, and maximal `H`-conjugacy-class witnesses `h₀, a₀, h` such
that all hypotheses of Section 4 of `main.tex` hold, while
`[H, [G, V₀ ∩ ⟨A⟩]] ≤ S` fails. -/
theorem exists_lemma_two_counterexample :
    ∃ (G : Type) (_ : Group G) (K m n : ℕ) (A E : Set G) (h₀ a₀ : G)
        (h : Fin m → ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆),
      Finite G ∧ 1 ≤ K ∧ 1 ≤ m ∧ 1 ≤ n ∧ m ≤ n ∧
      IsApproximateSubgroup (K : ℝ) A ∧
      A⁻¹ = A ∧ A * A ⊆ E * A ∧ E.Finite ∧ E.ncard ≤ K ∧
      ⁅(⊤ : Subgroup G), Subgroup.closure E⁆ ≤
        centralizer ((⁅(⊤ : Subgroup G), Subgroup.closure A⁆ : Subgroup G) : Set G) ∧
      (∀ g : G, ∀ a ∈ A,
        (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) ∧
      ∃ ha₀ : a₀ ∈ A,
        (ConjClasses.mk (⟨⁅h₀, a₀⁆,
          commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
            ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆)).carrier.ncard = m ∧
        (ConjClasses.mk (⟨⁅h₀, a₀⁆,
          commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
            ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆)).carrier =
          Set.range (fun i : Fin m ↦ h i * ⟨⁅h₀, a₀⁆,
            commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ * (h i)⁻¹) ∧
        (ConjClasses.mk (⟨⁅h₀, a₀⁆,
          commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
            ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆)).carrier =
          Set.range (fun i : Fin m ↦ (h i)⁻¹ * ⟨⁅h₀, a₀⁆,
            commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ * h i) ∧
        (∀ i : Fin m, Monoid.setWordLength
          (Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c}) (h i : G) ≤ m - 1) ∧
        (∀ i : Fin m, Monoid.setWordLength
          (Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})
            (h i : G) ≤ m - 1) ∧
        (∀ (g b : G) (hb : b ∈ Subgroup.closure A),
          (ConjClasses.mk (⟨⁅g, b⁆,
            commutator_mem_commutator (mem_top g) hb⟩ :
              ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆)).carrier.Finite ∧
          (ConjClasses.mk (⟨⁅g, b⁆,
            commutator_mem_commutator (mem_top g) hb⟩ :
              ↥⁅(⊤ : Subgroup G), Subgroup.closure A⁆)).carrier.ncard ≤ m) ∧
        ¬ (⁅⁅(⊤ : Subgroup G), Subgroup.closure A⁆,
            ⁅(⊤ : Subgroup G),
              (centralizer (Set.range fun i : Fin m ↦ (h i : G))).normalCore ⊓
                Subgroup.closure A⁆⁆ ≤
           ⁅⁅(⊤ : Subgroup G), Subgroup.closure A⁆,
            ⁅(⊤ : Subgroup G), Subgroup.zpowers a₀⁆⁆) := by
  have h := lemma_two_counterexample
  exact ⟨CounterexampleGroup, inferInstance, 1, 4, 64, counterexampleA, counterexampleE,
    counterexampleH0, counterexampleA0, counterexampleCovers,
    inferInstance, le_rfl, by decide, by decide, by decide,
    by simpa only [Nat.cast_one] using h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, counterexampleA0_mem,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Minimality of `K = 1`: `counterexampleA ^ 2` cannot be covered by `0` left translates of
`counterexampleA`. -/
theorem not_covBySMul_zero_counterexampleA :
    ¬ CovBySMul CounterexampleGroup (0 : ℝ) (counterexampleA ^ 2) counterexampleA := by
  rintro ⟨E, hE_card, hE_cov⟩
  have hEc0 : E.card ≤ 0 := by exact_mod_cast hE_card
  have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hEc0)
  have h1 : (1 : CounterexampleGroup) ∈ counterexampleA ^ 2 := by
    rw [sq]; exact Set.mul_mem_mul one_mem_counterexampleA one_mem_counterexampleA
  have hcov := hE_cov h1
  simp [hE0] at hcov

/-- Non-triviality check: the commutator subgroup `[H, H]` in `CounterexampleGroup` is nontrivial,
so `CounterexampleGroup` witnesses both `Main1` and `Main2` with non-abelian `H`. -/
theorem counterexample_commutator_H_ne_bot :
    let H := ⁅(⊤ : Subgroup CounterexampleGroup), Subgroup.closure counterexampleA⁆
    ⁅H, H⁆ ≠ ⊥ := by
  intro H hbot
  have h1 : ⁅ceG1, ceA1⁆ ∈ H :=
    commutator_mem_commutator (mem_top ceG1) (subset_closure ceA1_mem)
  have h2 : ⁅ceG1, ceB⁆ ∈ H :=
    commutator_mem_commutator (mem_top ceG1) (subset_closure ceB_mem)
  have hmem : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆ ∈ (⊥ : Subgroup CounterexampleGroup) :=
    hbot ▸ commutator_mem_commutator h1 h2
  have heq : ⁅⁅ceG1, ceA1⁆, ⁅ceG1, ceB⁆⁆ = 1 := mem_bot.mp hmem
  exact absurd (congrArg (fun x : CounterexampleGroup ↦ x.w.2.2) heq) (by decide)

end CounterexampleTheorems

end

end Papers.arxiv_2102_11857
