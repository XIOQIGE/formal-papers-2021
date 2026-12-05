module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, Yunhe Sheng, "Representations
   and cohomologies of relative Rota-Baxter Lie algebras and applications", arXiv:2108.08294,
   https://arxiv.org/abs/2108.08294, DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08294.AbelianExtension

/-!
# Classification Bijection for Abelian Extensions of Relative Rota--Baxter Lie Algebras

This module formalizes the converse cocycle construction and `ℋ^2` classification theorem of
Section 4 (`arXiv:2108.08294`) over an arbitrary commutative ring `R` under standard Lean axioms:
the twisted extension `extOfTwoCocycle` attached to a 2-cocycle `c`, isomorphism invariance under
coboundaries (`extOfTwoCocycle_equiv_of_cohomologous`), and the classification bijections
`splitAbelianExtEquivSecondCohomology` and `abelianExtEquivSecondCohomology`.

## Main declarations

* `Papers.arxiv_2108_08294.TwistedLie`, `Papers.arxiv_2108_08294.TwistedMod`,
  `Papers.arxiv_2108_08294.extOfTwoCocycle`,
  `Papers.arxiv_2108_08294.equivExtOfTwoCocycle`,
  `Papers.arxiv_2108_08294.extOfTwoCocycle_equiv_of_cohomologous`.
* `Papers.arxiv_2108_08294.splitAbelianExtSetoid`,
  `Papers.arxiv_2108_08294.abelianExtSetoid`,
  `Papers.arxiv_2108_08294.splitAbelianExtEquivQuotient`,
  `Papers.arxiv_2108_08294.splitAbelianExtEquivSecondCohomology`,
  `Papers.arxiv_2108_08294.abelianExtEquivQuotient`,
  `Papers.arxiv_2108_08294.abelianExtEquivSecondCohomology`.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 4, ``,
lines 1090--1164):
* Theorem 4.6 (``, lines 1090--1163): `extOfTwoCocycle`,
  `extOfTwoCocycle_equiv_of_cohomologous`, `splitAbelianExtEquivQuotient`,
  `splitAbelianExtEquivSecondCohomology`, `abelianExtEquivQuotient`,
  `abelianExtEquivSecondCohomology`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

section Classification

universe u v w

section CocycleExtension

section AltHelpers

variable {R : Type u} [CommRing R]

private lemma alt1_add {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M [⋀^Fin 1]→ₗ[R] N) (x y : M) :
    φ ![x + y] = φ ![x] + φ ![y] := φ.map_vecCons_add Matrix.vecEmpty x y

private lemma alt1_sub {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M [⋀^Fin 1]→ₗ[R] N) (x y : M) :
    φ ![x - y] = φ ![x] - φ ![y] := by rw [eq_sub_iff_add_eq, ← alt1_add, sub_add_cancel]

private lemma alt1_smul {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M [⋀^Fin 1]→ₗ[R] N) (r : R) (x : M) :
    φ ![r • x] = r • φ ![x] := φ.map_vecCons_smul Matrix.vecEmpty r x

private lemma alt2_add_left {g h : Type*} [AddCommGroup g] [Module R g]
    [AddCommGroup h] [Module R h] (ω : g [⋀^Fin 2]→ₗ[R] h) (x y z : g) :
    ω ![x + y, z] = ω ![x, z] + ω ![y, z] := by
  have h1 : (![x, z] : Fin 2 → g) = Matrix.vecCons x ![z] := funext fun i ↦ by fin_cases i <;> rfl
  have h2 : (![y, z] : Fin 2 → g) = Matrix.vecCons y ![z] := funext fun i ↦ by fin_cases i <;> rfl
  have h3 : (![x + y, z] : Fin 2 → g) = Matrix.vecCons (x + y) ![z] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h3, h1, h2, ω.map_vecCons_add]

private lemma alt2_add_right {g h : Type*} [AddCommGroup g] [Module R g]
    [AddCommGroup h] [Module R h] (ω : g [⋀^Fin 2]→ₗ[R] h) (x y z : g) :
    ω ![x, y + z] = ω ![x, y] + ω ![x, z] := by
  have h0 : (![x, y + z] : Fin 2 → g) = Function.update ![x, z] 1 (y + z) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h1 : (![x, y] : Fin 2 → g) = Function.update ![x, z] 1 y :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h2 : (![x, z] : Fin 2 → g) = Function.update ![x, z] 1 z :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h0, ω.map_update_add, ← h1, ← h2]

private lemma alt2_smul_right {g h : Type*} [AddCommGroup g] [Module R g]
    [AddCommGroup h] [Module R h] (ω : g [⋀^Fin 2]→ₗ[R] h) (r : R) (x y : g) :
    ω ![x, r • y] = r • ω ![x, y] := by
  have h0 : (![x, r • y] : Fin 2 → g) = Function.update ![x, y] 1 (r • y) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h1 : (![x, y] : Fin 2 → g) = Function.update ![x, y] 1 y :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h0, ω.map_update_smul, ← h1]

private lemma alt2_diag {g h : Type*} [AddCommGroup g] [Module R g]
    [AddCommGroup h] [Module R h] (ω : g [⋀^Fin 2]→ₗ[R] h) (x : g) : ω ![x, x] = 0 :=
  ω.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma alt2_skew {g h : Type*} [AddCommGroup g] [Module R g]
    [AddCommGroup h] [Module R h] (ω : g [⋀^Fin 2]→ₗ[R] h) (x y : g) :
    ω ![y, x] = -ω ![x, y] := by
  have h := ω.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have h2 : ![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![y, x] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h2] at h; exact h

end AltHelpers

variable {R : Type u} {g V h W : Type v}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- Lie algebra `g ⊕_ω h` obtained by twisting `SemidirectLie g h` by a 2-cocycle `c`. -/
@[ext]
structure TwistedLie (c : LinearMap.ker (dRelRB T tau mu 2)) : Type v where
  /-- First component in `g`. -/
  fst : g
  /-- Second component in `h`. -/
  snd : h

namespace TwistedLie

variable {c : LinearMap.ker (dRelRB T tau mu 2)}

/-- Raw equivalence between `TwistedLie c` and `g × h`. -/
@[expose] def toProd : TwistedLie c ≃ g × h where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Additive group instance on `TwistedLie c`. -/
instance instAddCommGroup : AddCommGroup (TwistedLie c) := toProd.addCommGroup
/-- `R`-module instance on `TwistedLie c`. -/
instance instModule : Module R (TwistedLie c) :=
  { toProd with map_add' _ _ := rfl : TwistedLie c ≃+ g × h }.module R

/-- First component of `0 : TwistedLie c`. -/
@[simp, grind =] theorem zero_fst : (0 : TwistedLie c).fst = 0 := by rfl
/-- Second component of `0 : TwistedLie c`. -/
@[simp, grind =] theorem zero_snd : (0 : TwistedLie c).snd = 0 := by rfl
/-- First component of `x + y : TwistedLie c`. -/
@[simp, grind =] theorem add_fst (x y : TwistedLie c) : (x + y).fst = x.fst + y.fst := by rfl
/-- Second component of `x + y : TwistedLie c`. -/
@[simp, grind =] theorem add_snd (x y : TwistedLie c) : (x + y).snd = x.snd + y.snd := by rfl
/-- First component of `x - y : TwistedLie c`. -/
@[simp, grind =] theorem sub_fst (x y : TwistedLie c) : (x - y).fst = x.fst - y.fst := by rfl
/-- Second component of `x - y : TwistedLie c`. -/
@[simp, grind =] theorem sub_snd (x y : TwistedLie c) : (x - y).snd = x.snd - y.snd := by rfl
/-- First component of `-x : TwistedLie c`. -/
@[simp, grind =] theorem neg_fst (x : TwistedLie c) : (-x).fst = -x.fst := by rfl
/-- Second component of `-x : TwistedLie c`. -/
@[simp, grind =] theorem neg_snd (x : TwistedLie c) : (-x).snd = -x.snd := by rfl
/-- First component of `r • x : TwistedLie c`. -/
@[simp, grind =] theorem smul_fst (r : R) (x : TwistedLie c) :
    (r • x).fst = r • x.fst := by rfl
/-- Second component of `r • x : TwistedLie c`. -/
@[simp, grind =] theorem smul_snd (r : R) (x : TwistedLie c) :
    (r • x).snd = r • x.snd := by rfl

/-- Twisted Lie bracket on `TwistedLie c`. -/
instance instBracket : Bracket (TwistedLie c) (TwistedLie c) where
  bracket x y := ⟨⁅x.fst, y.fst⁆, ⁅x.fst, y.snd⁆ - ⁅y.fst, x.snd⁆ + c.1.1.1 ![x.fst, y.fst]⟩

/-- First component of `⁅x, y⁆ : TwistedLie c`. -/
@[simp, grind =] theorem lie_fst (x y : TwistedLie c) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := by rfl
/-- Second component of `⁅x, y⁆ : TwistedLie c`. -/
@[simp, grind =] theorem lie_snd (x y : TwistedLie c) :
    ⁅x, y⁆.snd = ⁅x.fst, y.snd⁆ - ⁅y.fst, x.snd⁆ + c.1.1.1 ![x.fst, y.fst] := by rfl

/-- `LieRing` instance on `TwistedLie c`. -/
instance instLieRing : LieRing (TwistedLie c) where
  add_lie x y z := by
    ext
    · exact add_lie x.fst y.fst z.fst
    · simp only [lie_snd, add_fst, add_snd, add_lie, lie_add]; rw [alt2_add_left]; abel
  lie_add x y z := by
    ext
    · exact lie_add x.fst y.fst z.fst
    · simp only [lie_snd, add_fst, add_snd, lie_add, add_lie]; rw [alt2_add_right]; abel
  lie_self x := by
    ext
    · exact lie_self x.fst
    · simp only [lie_snd, zero_snd, sub_self, zero_add]; exact alt2_diag c.1.1.1 x.fst
  leibniz_lie x y z := by
    have hce := ((mem_ker_dRelRB_two_iff T tau mu c.1).mp c.2).1 x.fst y.fst z.fst
    ext
    · exact leibniz_lie x.fst y.fst z.fst
    · have h1 := leibniz_lie x.fst y.fst z.snd
      have h2 := leibniz_lie x.fst z.fst y.snd
      have h3 := leibniz_lie y.fst z.fst x.snd
      simp only [lie_snd, lie_fst, add_snd, lie_add, lie_sub, h1, h2, h3,
        alt2_skew c.1.1.1 ⁅y.fst, z.fst⁆ x.fst, alt2_skew c.1.1.1 ⁅x.fst, z.fst⁆ y.fst]
      rw [← sub_eq_zero]; exact Eq.trans (by abel) hce

/-- `LieAlgebra` instance on `TwistedLie c`. -/
instance instLieAlgebra : LieAlgebra R (TwistedLie c) where
  lie_smul r x y := by
    ext
    · exact lie_smul r x.fst y.fst
    · simp only [lie_snd, smul_fst, smul_snd, lie_smul, smul_lie, smul_add, smul_sub]
      rw [alt2_smul_right]

end TwistedLie

/-- Lie module `V ⊕_ϖ W` over `TwistedLie c` determined by a 2-cocycle `c`. -/
@[ext]
structure TwistedMod (c : LinearMap.ker (dRelRB T tau mu 2)) : Type v where
  /-- First component in `V`. -/
  fst : V
  /-- Second component in `W`. -/
  snd : W

namespace TwistedMod

variable {c : LinearMap.ker (dRelRB T tau mu 2)}

/-- Raw equivalence between `TwistedMod c` and `V × W`. -/
@[expose] def toProd : TwistedMod c ≃ V × W where
  toFun m := (m.fst, m.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Additive group instance on `TwistedMod c`. -/
instance instAddCommGroup : AddCommGroup (TwistedMod c) := toProd.addCommGroup
/-- `R`-module instance on `TwistedMod c`. -/
instance instModule : Module R (TwistedMod c) :=
  { toProd with map_add' _ _ := rfl : TwistedMod c ≃+ V × W }.module R

/-- First component of `0 : TwistedMod c`. -/
@[simp, grind =] theorem zero_fst : (0 : TwistedMod c).fst = 0 := by rfl
/-- Second component of `0 : TwistedMod c`. -/
@[simp, grind =] theorem zero_snd : (0 : TwistedMod c).snd = 0 := by rfl
/-- First component of `m + n : TwistedMod c`. -/
@[simp, grind =] theorem add_fst (m n : TwistedMod c) : (m + n).fst = m.fst + n.fst := by rfl
/-- Second component of `m + n : TwistedMod c`. -/
@[simp, grind =] theorem add_snd (m n : TwistedMod c) : (m + n).snd = m.snd + n.snd := by rfl
/-- First component of `m - n : TwistedMod c`. -/
@[simp, grind =] theorem sub_fst (m n : TwistedMod c) : (m - n).fst = m.fst - n.fst := by rfl
/-- Second component of `m - n : TwistedMod c`. -/
@[simp, grind =] theorem sub_snd (m n : TwistedMod c) : (m - n).snd = m.snd - n.snd := by rfl
/-- First component of `-m : TwistedMod c`. -/
@[simp, grind =] theorem neg_fst (m : TwistedMod c) : (-m).fst = -m.fst := by rfl
/-- Second component of `-m : TwistedMod c`. -/
@[simp, grind =] theorem neg_snd (m : TwistedMod c) : (-m).snd = -m.snd := by rfl
/-- First component of `r • m : TwistedMod c`. -/
@[simp, grind =] theorem smul_fst (r : R) (m : TwistedMod c) :
    (r • m).fst = r • m.fst := by rfl
/-- Second component of `r • m : TwistedMod c`. -/
@[simp, grind =] theorem smul_snd (r : R) (m : TwistedMod c) :
    (r • m).snd = r • m.snd := by rfl

/-- Twisted action bracket of `TwistedLie c` on `TwistedMod c`. -/
instance instBracket : Bracket (TwistedLie c) (TwistedMod c) where
  bracket x m := ⟨⁅x.fst, m.fst⁆, ⁅x.fst, m.snd⁆ - mu m.fst x.snd + c.1.1.2 ![x.fst] m.fst⟩

/-- First component of `⁅x, m⁆ : TwistedMod c`. -/
@[simp, grind =] theorem lie_fst (x : TwistedLie c) (m : TwistedMod c) :
    ⁅x, m⁆.fst = ⁅x.fst, m.fst⁆ := by rfl
/-- Second component of `⁅x, m⁆ : TwistedMod c`. -/
@[simp, grind =] theorem lie_snd (x : TwistedLie c) (m : TwistedMod c) :
    ⁅x, m⁆.snd = ⁅x.fst, m.snd⁆ - mu m.fst x.snd + c.1.1.2 ![x.fst] m.fst := by rfl

/-- `LieRingModule` instance on `TwistedMod c`. -/
instance instLieRingModule : LieRingModule (TwistedLie c) (TwistedMod c) where
  add_lie x y m := by
    ext
    · exact add_lie x.fst y.fst m.fst
    · simp only [lie_snd, TwistedLie.add_fst, TwistedLie.add_snd, add_snd, add_lie, map_add]
      rw [alt1_add, LinearMap.add_apply]; abel
  lie_add x m n := by
    ext
    · exact lie_add x.fst m.fst n.fst
    · simp only [lie_snd, add_fst, add_snd, lie_add, map_add, LinearMap.add_apply]; abel
  leibniz_lie x y m := by
    have hdelta := ((mem_ker_dRelRB_two_iff T tau mu c.1).mp c.2).2.1 x.fst y.fst m.fst
    ext
    · exact leibniz_lie x.fst y.fst m.fst
    · have hl := leibniz_lie x.fst y.fst m.snd
      have hm1 := IsRelRotaBaxterRep.map_lie_mu (T := T) (tau := tau) (mu := mu) x.fst m.fst y.snd
      have hm2 := IsRelRotaBaxterRep.map_lie_mu (T := T) (tau := tau) (mu := mu) y.fst m.fst x.snd
      simp only [lie_snd, lie_fst, TwistedLie.lie_fst, TwistedLie.lie_snd, add_snd, map_add,
        map_sub, lie_add, lie_sub, hl, hm1, hm2]
      rw [← sub_eq_zero]; exact Eq.trans (by abel) hdelta

/-- `LieModule` instance on `TwistedMod c`. -/
instance instLieModule : LieModule R (TwistedLie c) (TwistedMod c) where
  smul_lie r x m := by
    ext
    · exact smul_lie r x.fst m.fst
    · simp only [lie_snd, TwistedLie.smul_fst, TwistedLie.smul_snd, smul_snd, smul_lie, map_smul,
        smul_add, smul_sub]
      rw [alt1_smul, LinearMap.smul_apply]
  lie_smul r x m := by
    ext
    · exact lie_smul r x.fst m.fst
    · simp only [lie_snd, smul_fst, smul_snd, lie_smul, map_smul, LinearMap.smul_apply,
        smul_add, smul_sub]

end TwistedMod

/-- Twisted operator `T̃ : TwistedMod c →ₗ[R] TwistedLie c` sending `(u, ξ) ↦ (T u, tau ξ + χ u)`.
-/
@[expose] def twistedOp (c : LinearMap.ker (dRelRB T tau mu 2)) :
    TwistedMod c →ₗ[R] TwistedLie c where
  toFun m := ⟨T m.fst, tau m.snd + c.1.2 ![m.fst]⟩
  map_add' m n := by
    apply TwistedLie.ext <;> simp only [TwistedLie.add_fst, TwistedLie.add_snd,
      TwistedMod.add_fst, TwistedMod.add_snd, map_add]
    rw [alt1_add]; abel
  map_smul' r m := by
    apply TwistedLie.ext <;> simp only [TwistedLie.smul_fst, TwistedLie.smul_snd,
      TwistedMod.smul_fst, TwistedMod.smul_snd, RingHom.id_apply, map_smul]
    rw [alt1_smul, smul_add]

/-- First component of `twistedOp c m`. -/
@[simp, grind =] theorem twistedOp_fst (c : LinearMap.ker (dRelRB T tau mu 2))
    (m : TwistedMod c) : (twistedOp c m).fst = T m.fst := by rfl
/-- Second component of `twistedOp c m`. -/
@[simp, grind =] theorem twistedOp_snd (c : LinearMap.ker (dRelRB T tau mu 2))
    (m : TwistedMod c) : (twistedOp c m).snd = tau m.snd + c.1.2 ![m.fst] := by rfl

/-- The twisted operator `twistedOp c` on `(TwistedLie c, TwistedMod c)` is a relative
Rota--Baxter operator when `c` is a 2-cocycle. -/
theorem isRelRotaBaxterOp_twistedOp (c : LinearMap.ker (dRelRB T tau mu 2)) :
    IsRelRotaBaxterOp (twistedOp c) where
  map_lie_relRB m n := by
    have h3 := ((mem_ker_dRelRB_two_iff T tau mu c.1).mp c.2).2.2 m.fst n.fst
    rw [alt1_sub c.1.2 ⁅T m.fst, n.fst⁆ ⁅T n.fst, m.fst⁆] at h3
    ext
    · exact IsRelRotaBaxterOp.map_lie_relRB (T := T) m.fst n.fst
    · have hm1 := IsRelRotaBaxterRep.map_lie_tau (T := T) (tau := tau) (mu := mu) m.fst n.snd
      have hm2 := IsRelRotaBaxterRep.map_lie_tau (T := T) (tau := tau) (mu := mu) n.fst m.snd
      simp only [twistedOp_fst, twistedOp_snd, TwistedLie.lie_snd, TwistedLie.sub_snd,
        TwistedMod.lie_fst, TwistedMod.lie_snd, map_sub, map_add, lie_add, hm1, hm2]
      rw [← sub_eq_zero]; exact Eq.trans (by abel) h3

section ExtConstruction

variable [LieRingModule h W] [LieModule R h W] [IsLieAbelian h] [LieModule.IsTrivial h W]

/-- Canonical inclusion `(h, W, tau) → (TwistedLie c, TwistedMod c, twistedOp c)`. -/
@[expose] def twistedInclHom (c : LinearMap.ker (dRelRB T tau mu 2)) :
    RelRBHom tau (twistedOp c) where
  toLieHom :=
    { toFun α := ⟨0, α⟩
      map_add' _ _ := by apply TwistedLie.ext <;> simp
      map_smul' _ _ := by apply TwistedLie.ext <;> simp
      map_lie' {α β} := by
        apply TwistedLie.ext
        · simp
        · simp [trivial_lie_zero h h α β, alt2_diag] }
  toLinearMap :=
    { toFun ξ := ⟨0, ξ⟩
      map_add' _ _ := by apply TwistedMod.ext <;> simp
      map_smul' _ _ := by apply TwistedMod.ext <;> simp }
  comp_eq := by
    ext ξ
    · simp [twistedOp_fst]
    · have h0 : c.1.2 ![0] = 0 := c.1.2.map_coord_zero 0 rfl
      simp [twistedOp_snd, h0]
  map_lie' α ξ := by
    apply TwistedMod.ext
    · simp
    · have h0 : c.1.1.2 ![0] = 0 := c.1.1.2.map_coord_zero 0 rfl
      simp [trivial_lie_zero h W α ξ, h0]

/-- Canonical projection `(TwistedLie c, TwistedMod c, twistedOp c) → (g, V, T)`. -/
@[expose] def twistedProjHom (c : LinearMap.ker (dRelRB T tau mu 2)) :
    RelRBHom (twistedOp c) T where
  toLieHom := { toFun z := z.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl, map_lie' := rfl }
  toLinearMap := { toFun m := m.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  comp_eq := by ext m; rfl
  map_lie' _ _ := rfl

/-- The twisted extension `E_c : RelRBExtension T tau` constructed from a 2-cocycle `c`. -/
@[expose] def extOfTwoCocycle (c : LinearMap.ker (dRelRB T tau mu 2)) :
    RelRBExtension.{u, v, v, v, v, v, v} T tau where
  gHat := TwistedLie c
  VHat := TwistedMod c
  instRelRBOp := isRelRotaBaxterOp_twistedOp c
  THat := twistedOp c
  inclHom := twistedInclHom c
  projHom := twistedProjHom c
  gExt :=
    { ker_eq_bot := by rw [LieHom.ker_eq_bot]; intro _ _ hEq; exact congrArg TwistedLie.snd hEq
      range_eq_top := by rw [LieHom.range_eq_top]; intro x; exact ⟨⟨x, 0⟩, rfl⟩
      exact := by
        ext z; refine ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hz ↦ ⟨z.snd, ?_⟩⟩
        apply TwistedLie.ext
        · exact hz.symm
        · rfl }
  vIncl_ker := by rw [LinearMap.ker_eq_bot]; intro _ _ hEq; exact congrArg TwistedMod.snd hEq
  vProj_range := by rw [LinearMap.range_eq_top]; intro u; exact ⟨⟨u, 0⟩, rfl⟩
  vExact := by
    ext m; refine ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hm ↦ ⟨m.snd, ?_⟩⟩
    apply TwistedMod.ext
    · exact hm.symm
    · rfl

@[simp] private lemma extOfTwoCocycle_gIncl_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (α : h) : (extOfTwoCocycle c).gIncl α = (⟨0, α⟩ : TwistedLie c) := rfl

@[simp] private lemma extOfTwoCocycle_vIncl_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (ξ : W) : (extOfTwoCocycle c).vIncl ξ = (⟨0, ξ⟩ : TwistedMod c) := rfl

@[simp] private lemma extOfTwoCocycle_gProj_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (z : TwistedLie c) : (extOfTwoCocycle c).gProj z = z.fst := rfl

@[simp] private lemma extOfTwoCocycle_vProj_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (m : TwistedMod c) : (extOfTwoCocycle c).vProj m = m.fst := rfl

@[simp] private lemma extOfTwoCocycle_THat_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (m : TwistedMod c) : (extOfTwoCocycle c).THat m = twistedOp c m := rfl

/-- Canonical section `x ↦ (x, 0)`, `u ↦ (u, 0)` of `extOfTwoCocycle c`. -/
def extOfTwoCocycleSection (c : LinearMap.ker (dRelRB T tau mu 2)) :
    RelRBSection (extOfTwoCocycle c) where
  sg :=
    { toFun x := (⟨x, 0⟩ : TwistedLie c)
      map_add' x y := by
        apply TwistedLie.ext
        · exact rfl
        · change (0 : h) = 0 + 0; exact (add_zero _).symm
      map_smul' r x := by
        apply TwistedLie.ext
        · exact rfl
        · change (0 : h) = r • (0 : h); exact (smul_zero r).symm }
  sV :=
    { toFun u := (⟨u, 0⟩ : TwistedMod c)
      map_add' u v := by
        apply TwistedMod.ext
        · exact rfl
        · change (0 : W) = 0 + 0; exact (add_zero _).symm
      map_smul' r u := by
        apply TwistedMod.ext
        · exact rfl
        · change (0 : W) = r • (0 : W); exact (smul_zero r).symm }
  gProj_comp_sg := by apply LinearMap.ext; intro _; rfl
  vProj_comp_sV := by apply LinearMap.ext; intro _; rfl

@[simp] private lemma extOfTwoCocycleSection_sg_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (x : g) : (extOfTwoCocycleSection c).sg x = (⟨x, 0⟩ : TwistedLie c) := rfl

@[simp] private lemma extOfTwoCocycleSection_sV_apply (c : LinearMap.ker (dRelRB T tau mu 2))
    (u : V) : (extOfTwoCocycleSection c).sV u = (⟨u, 0⟩ : TwistedMod c) := rfl

/-- The twisted extension `extOfTwoCocycle c` is abelian. -/
theorem extOfTwoCocycle_isAbelian (c : LinearMap.ker (dRelRB T tau mu 2)) :
    (extOfTwoCocycle c).IsAbelian := by
  rw [RelRBExtension.isAbelian_iff]; exact ⟨inferInstance, inferInstance⟩

/-- The twisted extension `extOfTwoCocycle c` induces `(⁅·, ·⁆_h, ⁅·, ·⁆_W, mu)`. -/
theorem extOfTwoCocycle_inducesRep (c : LinearMap.ker (dRelRB T tau mu 2)) :
    (extOfTwoCocycle c).InducesRep mu := by
  refine ⟨fun (z : TwistedLie c) α ↦ ?_, fun (z : TwistedLie c) ξ ↦ ?_,
      fun α (m : TwistedMod c) ↦ ?_⟩
  · have h0 : c.1.1.1 ![z.fst, 0] = 0 := c.1.1.1.map_coord_zero 1 rfl
    have hz : ⁅z, (⟨0, α⟩ : TwistedLie c)⁆ = (⟨0, ⁅z.fst, α⁆⟩ : TwistedLie c) := by
      apply TwistedLie.ext
      · rw [TwistedLie.lie_fst]; simp
      · rw [TwistedLie.lie_snd]; simp [zero_lie, h0]
    exact hz
  · have hm : ⁅z, (⟨0, ξ⟩ : TwistedMod c)⁆ = (⟨0, ⁅z.fst, ξ⁆⟩ : TwistedMod c) := by
      apply TwistedMod.ext
      · rw [TwistedMod.lie_fst]; simp
      · rw [TwistedMod.lie_snd]; simp
    exact hm
  · have h0 : c.1.1.2 ![0] = 0 := c.1.1.2.map_coord_zero 0 rfl
    have hm : ⁅(⟨0, α⟩ : TwistedLie c), m⁆ = -(⟨0, mu m.fst α⟩ : TwistedMod c) := by
      apply TwistedMod.ext
      · rw [TwistedMod.lie_fst, TwistedMod.neg_fst]; simp
      · rw [TwistedMod.lie_snd, TwistedMod.neg_snd]; simp [zero_lie, h0]
    exact hm

/-- Recovering the 2-cocycle `c` from the canonical section `extOfTwoCocycleSection c`. -/
theorem extOfTwoCocycleSection_twoCochain (c : LinearMap.ker (dRelRB T tau mu 2)) :
    (extOfTwoCocycleSection c).twoCochain = c.1 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext v; rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl]
    apply (extOfTwoCocycle c).gIncl_injective
    rw [RelRBSection.twoCochain_fst_fst, RelRBSection.gIncl_cocycleOmega,
      extOfTwoCocycle_gIncl_apply, extOfTwoCocycleSection_sg_apply,
      extOfTwoCocycleSection_sg_apply, extOfTwoCocycleSection_sg_apply]
    apply TwistedLie.ext
    · change ⁅v 0, v 1⁆ - ⁅v 0, v 1⁆ = 0; simp
    · change (⁅v 0, (0 : h)⁆ - ⁅v 1, (0 : h)⁆ + c.1.1.1 ![v 0, v 1]) - 0 = c.1.1.1 ![v 0, v 1]
      simp
  · ext v u; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
    apply (extOfTwoCocycle c).vIncl_injective
    rw [RelRBSection.twoCochain_fst_snd, RelRBSection.vIncl_cocycleVarpi,
      extOfTwoCocycle_vIncl_apply, extOfTwoCocycleSection_sg_apply,
      extOfTwoCocycleSection_sV_apply, extOfTwoCocycleSection_sV_apply]
    apply TwistedMod.ext
    · change ⁅v 0, u⁆ - ⁅v 0, u⁆ = 0; simp
    · change (⁅v 0, (0 : W)⁆ - mu u 0 + c.1.1.2 ![v 0] u) - 0 = c.1.1.2 ![v 0] u
      simp
  · ext v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
    apply (extOfTwoCocycle c).gIncl_injective
    rw [RelRBSection.twoCochain_snd, RelRBSection.gIncl_cocycleChi,
      extOfTwoCocycle_gIncl_apply, extOfTwoCocycleSection_sV_apply,
      extOfTwoCocycleSection_sg_apply, extOfTwoCocycle_THat_apply]
    apply TwistedLie.ext
    · change T (v 0) - T (v 0) = 0; simp
    · change (tau 0 + c.1.2 ![v 0]) - 0 = c.1.2 ![v 0]; simp

end ExtConstruction

section ExtEquiv

variable [LieRingModule h W] [LieModule R h W] [IsLieAbelian h]

private noncomputable def equivExtOfTwoCocycleLie
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    TwistedLie ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩ ≃ₗ⁅R⁆ E.gHat where
  toFun z := s.sg z.fst + E.gIncl z.snd
  invFun z := ⟨E.gProj z, E.liftH (z - s.sg (E.gProj z))
    (by rw [map_sub, s.gProj_sg, sub_self])⟩
  left_inv z := by
    apply TwistedLie.ext
    · simp
    · apply E.gIncl_injective
      simp only [map_add, E.gProj_gIncl, add_zero, s.gProj_sg, E.gIncl_liftH]; abel
  right_inv z := by simp
  map_add' z₁ z₂ := by
    change s.sg (z₁.fst + z₂.fst) + E.gIncl (z₁.snd + z₂.snd) = _
    simp only [map_add]; abel
  map_smul' r z := by
    change s.sg (r • z.fst) + E.gIncl (r • z.snd) = _
    simp only [map_smul, RingHom.id_apply, smul_add]
  map_lie' {z₁ z₂} := by
    have h1 := hrep.lie_gIncl (s.sg z₁.fst) z₂.snd
    have h2 := hrep.lie_gIncl (s.sg z₂.fst) z₁.snd
    simp only [s.gProj_sg] at h1 h2
    have hkill : ⁅E.gIncl z₁.snd, E.gIncl z₂.snd⁆ = 0 := by
      rw [← LieHom.map_lie, trivial_lie_zero h h, map_zero]
    rw [TwistedLie.lie_fst, TwistedLie.lie_snd, s.twoCochain_fst_fst]
    change s.sg ⁅z₁.fst, z₂.fst⁆ +
        E.gIncl (⁅z₁.fst, z₂.snd⁆ - ⁅z₂.fst, z₁.snd⁆ + s.cocycleOmega ![z₁.fst, z₂.fst]) =
      ⁅s.sg z₁.fst + E.gIncl z₁.snd, s.sg z₂.fst + E.gIncl z₂.snd⁆
    rw [add_lie, lie_add, lie_add, hkill, add_zero, ← lie_skew (E.gIncl z₁.snd) (s.sg z₂.fst)]
    simp only [map_add, map_sub, s.gIncl_cocycleOmega, ← h1, ← h2]; abel

private lemma equivExtOfTwoCocycleLie_apply
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (z : TwistedLie ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) :
    equivExtOfTwoCocycleLie E s hrep z = s.sg z.fst + E.gIncl z.snd := rfl

private noncomputable def equivExtOfTwoCocycleMod
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    TwistedMod ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩ ≃ₗ[R] E.VHat where
  toFun m := s.sV m.fst + E.vIncl m.snd
  invFun m := ⟨E.vProj m, E.liftW (m - s.sV (E.vProj m))
    (by rw [map_sub, s.vProj_sV, sub_self])⟩
  left_inv m := by
    apply TwistedMod.ext
    · simp
    · apply E.vIncl_injective
      simp only [map_add, E.vProj_vIncl, add_zero, s.vProj_sV, E.vIncl_liftW]; abel
  right_inv m := by simp
  map_add' m₁ m₂ := by
    change s.sV (m₁.fst + m₂.fst) + E.vIncl (m₁.snd + m₂.snd) = _
    simp only [map_add]; abel
  map_smul' r m := by
    change s.sV (r • m.fst) + E.vIncl (r • m.snd) = _
    simp only [map_smul, RingHom.id_apply, smul_add]

private lemma equivExtOfTwoCocycleMod_apply
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (m : TwistedMod ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) :
    equivExtOfTwoCocycleMod E s hrep m = s.sV m.fst + E.vIncl m.snd := rfl

private lemma equivExtOfTwoCocycle_comp_eq
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    E.THat ∘ₗ (equivExtOfTwoCocycleMod E s hrep).toLinearMap =
      (equivExtOfTwoCocycleLie E s hrep).toLieHom.toLinearMap ∘ₗ
        twistedOp ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩ := by
  ext m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, equivExtOfTwoCocycleMod_apply,
    equivExtOfTwoCocycleLie_apply, twistedOp_fst, twistedOp_snd, s.twoCochain_snd, map_add,
    map_add, E.inclHom.map_apply, s.gIncl_cocycleChi]; abel

variable [LieModule.IsTrivial h W]

private lemma equivExtOfTwoCocycle_map_lie
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (z : TwistedLie ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩)
    (m : TwistedMod ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) :
    equivExtOfTwoCocycleMod E s hrep ⁅z, m⁆ =
      ⁅equivExtOfTwoCocycleLie E s hrep z, equivExtOfTwoCocycleMod E s hrep m⁆ := by
  have h1 := hrep.lie_vIncl (s.sg z.fst) m.snd
  have h2 := hrep.gIncl_lie z.snd (s.sV m.fst)
  simp only [s.gProj_sg, s.vProj_sV] at h1 h2
  have hkill : ⁅E.gIncl z.snd, E.vIncl m.snd⁆ = 0 := by
    rw [← E.inclHom.map_lie, trivial_lie_zero h W, map_zero]
  rw [equivExtOfTwoCocycleMod_apply, TwistedMod.lie_fst, TwistedMod.lie_snd,
    s.twoCochain_fst_snd, equivExtOfTwoCocycleLie_apply, equivExtOfTwoCocycleMod_apply, add_lie,
    lie_add, lie_add, hkill, add_zero]
  simp only [map_add, map_sub, s.vIncl_cocycleVarpi, ← h1, h2]; abel

private noncomputable def equivExtOfTwoCocycleEquiv
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    RelRBEquiv (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩).THat E.THat :=
  show RelRBEquiv (twistedOp ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) E.THat from
  { toLieEquiv := equivExtOfTwoCocycleLie E s hrep
    toLinearEquiv := equivExtOfTwoCocycleMod E s hrep
    comp_eq := equivExtOfTwoCocycle_comp_eq E s hrep
    map_lie' := equivExtOfTwoCocycle_map_lie E s hrep }

private lemma equivExtOfTwoCocycleEquiv_toLieEquiv
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (z : TwistedLie ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) :
    (equivExtOfTwoCocycleEquiv E s hrep).toLieEquiv z = equivExtOfTwoCocycleLie E s hrep z := rfl

private lemma equivExtOfTwoCocycleEquiv_toLinearEquiv
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (m : TwistedMod ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) :
    (equivExtOfTwoCocycleEquiv E s hrep).toLinearEquiv m =
      equivExtOfTwoCocycleMod E s hrep m := rfl

private lemma equivExtOfTwoCocycleEquiv_gProj
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (x : (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩).gHat) :
    E.gProj ((equivExtOfTwoCocycleEquiv E s hrep).toLieEquiv x) =
      (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩).gProj x := by
  let z : TwistedLie ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩ := x
  change E.gProj (equivExtOfTwoCocycleLie E s hrep z) = z.fst
  rw [equivExtOfTwoCocycleLie_apply, map_add, s.gProj_sg, E.gProj_gIncl, add_zero]

private lemma equivExtOfTwoCocycleEquiv_vProj
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu)
    (x : (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩).VHat) :
    E.vProj ((equivExtOfTwoCocycleEquiv E s hrep).toLinearEquiv x) =
      (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩).vProj x := by
  let m : TwistedMod ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩ := x
  change E.vProj (equivExtOfTwoCocycleMod E s hrep m) = m.fst
  rw [equivExtOfTwoCocycleMod_apply, map_add, s.vProj_sV, E.vProj_vIncl, add_zero]

/-- Any abelian extension `E` inducing `mu` with a section `s` is isomorphic as an extension to
`extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩`. -/
noncomputable def equivExtOfTwoCocycle
    (E : RelRBExtension.{u, v, v, v, v, v, v} T tau)
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    RelRBExtEquiv (extOfTwoCocycle ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB hrep⟩) E where
  equiv := equivExtOfTwoCocycleEquiv E s hrep
  comp_incl := by
    refine RelRBHom.ext (LieHom.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
    · rw [RelRBHom.comp_toLieHom, LieHom.comp_apply, RelRBEquiv.toRelRBHom_toLieHom]
      exact show (equivExtOfTwoCocycleEquiv E s hrep).toLieEquiv ((extOfTwoCocycle _).gIncl x) =
        E.gIncl x by rw [extOfTwoCocycle_gIncl_apply, equivExtOfTwoCocycleEquiv_toLieEquiv,
          equivExtOfTwoCocycleLie_apply, map_zero, zero_add]
    · rw [RelRBHom.comp_toLinearMap, LinearMap.comp_apply, RelRBEquiv.toRelRBHom_toLinearMap]
      exact show (equivExtOfTwoCocycleEquiv E s hrep).toLinearEquiv
          ((extOfTwoCocycle _).vIncl x) = E.vIncl x by
        rw [extOfTwoCocycle_vIncl_apply, equivExtOfTwoCocycleEquiv_toLinearEquiv,
          equivExtOfTwoCocycleMod_apply, map_zero, zero_add]
  proj_comp := by
    refine RelRBHom.ext (LieHom.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
    · rw [RelRBHom.comp_toLieHom, LieHom.comp_apply, RelRBEquiv.toRelRBHom_toLieHom]
      exact equivExtOfTwoCocycleEquiv_gProj E s hrep x
    · rw [RelRBHom.comp_toLinearMap, LinearMap.comp_apply, RelRBEquiv.toRelRBHom_toLinearMap]
      exact equivExtOfTwoCocycleEquiv_vProj E s hrep x

/-- Cohomologous 2-cocycles `c` and `c'` yield isomorphic abelian extensions `extOfTwoCocycle c`
and `extOfTwoCocycle c'` via `(x, α) ↦ (x, N x + α)` and `(u, ξ) ↦ (u, S u + ξ)`. -/
def extOfTwoCocycle_equiv_of_cohomologous
    {c c' : LinearMap.ker (dRelRB T tau mu 2)}
    (b : relRBCochain R g V h W 1) (hb : dRelRB T tau mu 1 b = c.1 - c'.1) :
    RelRBExtEquiv (extOfTwoCocycle c) (extOfTwoCocycle c') where
  equiv :=
    { toLieEquiv :=
        { toFun (z : TwistedLie c) := (⟨z.fst, b.1.1 z.fst + z.snd⟩ : TwistedLie c')
          invFun (z : TwistedLie c') := (⟨z.fst, -b.1.1 z.fst + z.snd⟩ : TwistedLie c)
          left_inv z := by apply TwistedLie.ext <;> simp
          right_inv z := by apply TwistedLie.ext <;> simp
          map_add' (z₁ z₂ : TwistedLie c) := by
            apply TwistedLie.ext
            · rfl
            · change b.1.1 (z₁.fst + z₂.fst) + (z₁.snd + z₂.snd) =
                (b.1.1 z₁.fst + z₁.snd) + (b.1.1 z₂.fst + z₂.snd)
              rw [map_add]; abel
          map_smul' r (z : TwistedLie c) := by
            apply TwistedLie.ext
            · rfl
            · change b.1.1 (r • z.fst) + r • z.snd = r • (b.1.1 z.fst + z.snd)
              rw [map_smul, smul_add]
          map_lie' {z₁ z₂ : TwistedLie c} := by
            have hce := congrArg (fun d ↦ d.1.1 ![z₁.fst, z₂.fst]) hb
            rw [dRelRB_one_fst_fst_apply] at hce
            simp only [Prod.fst_sub, sub_apply] at hce
            apply TwistedLie.ext
            · rfl
            · change b.1.1 ⁅z₁.fst, z₂.fst⁆ + (⁅z₁.fst, z₂.snd⁆ - ⁅z₂.fst, z₁.snd⁆ +
                  c.1.1.1 ![z₁.fst, z₂.fst]) =
                ⁅z₁.fst, b.1.1 z₂.fst + z₂.snd⁆ - ⁅z₂.fst, b.1.1 z₁.fst + z₁.snd⁆ +
                  c'.1.1.1 ![z₁.fst, z₂.fst]
              simp only [lie_add]; rw [eq_comm, ← sub_eq_zero]
              exact Eq.trans (by abel) (sub_eq_zero.mpr hce) }
      toLinearEquiv :=
        { toFun (m : TwistedMod c) := (⟨m.fst, b.1.2 m.fst + m.snd⟩ : TwistedMod c')
          invFun (m : TwistedMod c') := (⟨m.fst, -b.1.2 m.fst + m.snd⟩ : TwistedMod c)
          left_inv m := by apply TwistedMod.ext <;> simp
          right_inv m := by apply TwistedMod.ext <;> simp
          map_add' (m₁ m₂ : TwistedMod c) := by
            apply TwistedMod.ext
            · rfl
            · change b.1.2 (m₁.fst + m₂.fst) + (m₁.snd + m₂.snd) =
                (b.1.2 m₁.fst + m₁.snd) + (b.1.2 m₂.fst + m₂.snd)
              rw [map_add]; abel
          map_smul' r (m : TwistedMod c) := by
            apply TwistedMod.ext
            · rfl
            · change b.1.2 (r • m.fst) + r • m.snd = r • (b.1.2 m.fst + m.snd)
              rw [map_smul, smul_add] }
      comp_eq := by
        ext (m : TwistedMod c)
        have hT := congrArg (fun d ↦ d.2 ![m.fst]) hb
        rw [dRelRB_one_snd_apply] at hT
        simp only [Prod.snd_sub, sub_apply] at hT
        apply TwistedLie.ext
        · rfl
        · change tau (b.1.2 m.fst + m.snd) + c'.1.2 ![m.fst] =
            b.1.1 (T m.fst) + (tau m.snd + c.1.2 ![m.fst])
          simp only [map_add]; rw [← sub_eq_zero]; exact Eq.trans (by abel) (sub_eq_zero.mpr hT)
      map_lie' (z : TwistedLie c) (m : TwistedMod c) := by
        have hW := congrArg (fun d ↦ d.1.2 ![z.fst] m.fst) hb
        rw [dRelRB_one_fst_snd_apply] at hW
        simp only [Prod.fst_sub, Prod.snd_sub, sub_apply, LinearMap.sub_apply] at hW
        apply TwistedMod.ext
        · rfl
        · change b.1.2 ⁅z.fst, m.fst⁆ + (⁅z.fst, m.snd⁆ - mu m.fst z.snd +
              c.1.1.2 ![z.fst] m.fst) =
            ⁅z.fst, b.1.2 m.fst + m.snd⁆ - mu m.fst (b.1.1 z.fst + z.snd) +
              c'.1.1.2 ![z.fst] m.fst
          simp only [lie_add, map_add]; rw [eq_comm, ← sub_eq_zero]
          exact Eq.trans (by abel) (sub_eq_zero.mpr hW) }
  comp_incl := by
    ext x
    · simp only [RelRBHom.comp_toLieHom, RelRBEquiv.toRelRBHom_toLieHom, LieHom.comp_apply]
      apply TwistedLie.ext
      · rfl
      · change b.1.1 0 + x = x; simp
    · simp only [RelRBHom.comp_toLinearMap, RelRBEquiv.toRelRBHom_toLinearMap,
        LinearMap.comp_apply]
      apply TwistedMod.ext
      · rfl
      · change b.1.2 0 + x = x; simp
  proj_comp := by
    ext x
    · simp only [RelRBHom.comp_toLieHom, RelRBEquiv.toRelRBHom_toLieHom, LieHom.comp_apply]
      rfl
    · simp only [RelRBHom.comp_toLinearMap, RelRBEquiv.toRelRBHom_toLinearMap,
        LinearMap.comp_apply]
      rfl

end ExtEquiv

end CocycleExtension

section Bijection

variable {R : Type u} {g V h W : Type v}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
  [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)

/-- A **split abelian extension** of `(g, V, T)` by `(h, W, tau)` inducing `mu`, with extended
carriers in universe `v`. -/
structure SplitAbelianExt : Type (max u (v + 1)) where
  /-- Underlying extension `E`. -/
  toExt : RelRBExtension.{u, v, v, v, v, v, v} T tau
  /-- Proof that `toExt` is abelian. -/
  isAbelian : toExt.IsAbelian
  /-- Proof that `toExt` induces `mu`. -/
  inducesRep : toExt.InducesRep mu
  /-- Existence of a linear section of `toExt`. -/
  hasSection : Nonempty (RelRBSection toExt)

/-- An **abelian extension** of `(g, V, T)` by `(h, W, tau)` inducing `mu`, with extended carriers
in universe `v`. -/
structure AbelianExt : Type (max u (v + 1)) where
  /-- Underlying extension `E`. -/
  toExt : RelRBExtension.{u, v, v, v, v, v, v} T tau
  /-- Proof that `toExt` is abelian. -/
  isAbelian : toExt.IsAbelian
  /-- Proof that `toExt` induces `mu`. -/
  inducesRep : toExt.InducesRep mu

/-- Equivalence of `SplitAbelianExt` via existence of a `RelRBExtEquiv`. -/
def splitAbelianExtSetoid : Setoid (SplitAbelianExt T tau mu) where
  r E₁ E₂ := Nonempty (RelRBExtEquiv E₁.toExt E₂.toExt)
  iseqv := ⟨fun E ↦ ⟨RelRBExtEquiv.refl E.toExt⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Equivalence of `AbelianExt` via existence of a `RelRBExtEquiv`. -/
def abelianExtSetoid : Setoid (AbelianExt T tau mu) where
  r E₁ E₂ := Nonempty (RelRBExtEquiv E₁.toExt E₂.toExt)
  iseqv := ⟨fun E ↦ ⟨RelRBExtEquiv.refl E.toExt⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

variable [IsLieAbelian h] [LieModule.IsTrivial h W]
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

private noncomputable def splitClassAux (E : SplitAbelianExt T tau mu) :
    LinearMap.ker (dRelRB T tau mu 2) ⧸
      LinearMap.range ((dRelRB T tau mu 1).codRestrict
        (LinearMap.ker (dRelRB T tau mu 2)) (dRelRB_dRelRB T tau mu 1)) :=
  let s := Classical.choice E.hasSection
  Submodule.Quotient.mk ⟨s.twoCochain, s.twoCochain_mem_ker_dRelRB E.inducesRep⟩

private lemma splitClassAux_sound {E₁ E₂ : SplitAbelianExt T tau mu}
    (hEq : Nonempty (RelRBExtEquiv E₁.toExt E₂.toExt)) :
    splitClassAux T tau mu E₁ = splitClassAux T tau mu E₂ := by
  obtain ⟨e⟩ := hEq
  let s₁ := Classical.choice E₁.hasSection
  let s₂ := Classical.choice E₂.hasSection
  dsimp only [splitClassAux]
  rw [cohomologyQuotientMk_eq_iff]
  refine ⟨RelRBSection.diffOneCochain (e.mapSection s₁) s₂, ?_⟩
  rw [← RelRBSection.twoCochain_sub_eq_dRelRB (e.mapSection s₁) s₂ E₂.inducesRep,
    e.mapSection_twoCochain]

private noncomputable def splitExtOfClassAux :
    (LinearMap.ker (dRelRB T tau mu 2) ⧸
      LinearMap.range ((dRelRB T tau mu 1).codRestrict
        (LinearMap.ker (dRelRB T tau mu 2)) (dRelRB_dRelRB T tau mu 1))) →
      Quotient (splitAbelianExtSetoid T tau mu) :=
  Quotient.lift
    (fun c : LinearMap.ker (dRelRB T tau mu 2) ↦
      Quotient.mk (splitAbelianExtSetoid T tau mu)
        { toExt := extOfTwoCocycle c
          isAbelian := extOfTwoCocycle_isAbelian c
          inducesRep := extOfTwoCocycle_inducesRep c
          hasSection := ⟨extOfTwoCocycleSection c⟩ })
    fun c c' hcc' ↦ by
      have hmk : (Submodule.Quotient.mk c :
          LinearMap.ker (dRelRB T tau mu 2) ⧸
            LinearMap.range ((dRelRB T tau mu 1).codRestrict
              (LinearMap.ker (dRelRB T tau mu 2)) (dRelRB_dRelRB T tau mu 1))) =
          Submodule.Quotient.mk c' := Quotient.sound hcc'
      obtain ⟨b, hb⟩ := (cohomologyQuotientMk_eq_iff T tau mu c c').mp hmk
      exact Quotient.sound ⟨extOfTwoCocycle_equiv_of_cohomologous b hb⟩

/-- **Classification theorem for split abelian extensions** over any commutative ring `R`:
isomorphism classes of split abelian extensions inducing `mu` are in bijection with the concrete
second cohomology quotient `ker (dRelRB 2) ⧸ range (dRelRB 1)`. -/
noncomputable def splitAbelianExtEquivQuotient :
    Quotient (splitAbelianExtSetoid T tau mu) ≃
      (LinearMap.ker (dRelRB T tau mu 2) ⧸
        LinearMap.range ((dRelRB T tau mu 1).codRestrict
          (LinearMap.ker (dRelRB T tau mu 2)) (dRelRB_dRelRB T tau mu 1))) where
  toFun := Quotient.lift (splitClassAux T tau mu) fun _ _ ↦ splitClassAux_sound T tau mu
  invFun := splitExtOfClassAux T tau mu
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h E =>
      apply Quotient.sound
      exact ⟨equivExtOfTwoCocycle E.toExt (Classical.choice E.hasSection) E.inducesRep⟩
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H c =>
      change splitClassAux T tau mu ⟨extOfTwoCocycle c, extOfTwoCocycle_isAbelian c,
        extOfTwoCocycle_inducesRep c, ⟨extOfTwoCocycleSection c⟩⟩ = Submodule.Quotient.mk c
      dsimp only [splitClassAux]
      rw [cohomologyQuotientMk_eq_iff]
      let s₀ : RelRBSection (extOfTwoCocycle c) := Classical.choice ⟨extOfTwoCocycleSection c⟩
      have hsub := RelRBSection.twoCochain_sub_eq_dRelRB (mu := mu) s₀
        (extOfTwoCocycleSection c) (extOfTwoCocycle_inducesRep c)
      rw [extOfTwoCocycleSection_twoCochain] at hsub
      exact ⟨_, hsub.symm⟩

/-- **Classification theorem for split abelian extensions** over any commutative ring `R` against
`cohomology T tau mu 2`. -/
noncomputable def splitAbelianExtEquivSecondCohomology :
    Quotient (splitAbelianExtSetoid T tau mu) ≃ cohomology T tau mu 2 :=
  (splitAbelianExtEquivQuotient T tau mu).trans (cohomologyEquivQuotient T tau mu 1).symm.toEquiv

/-- Canonical equivalence identifying `AbelianExt` and `SplitAbelianExt` when `g` and `V` are
projective `R`-modules (in particular, over any field). -/
noncomputable def abelianExtEquivSplit [Module.Projective R g] [Module.Projective R V] :
    Quotient (abelianExtSetoid T tau mu) ≃ Quotient (splitAbelianExtSetoid T tau mu) where
  toFun := Quotient.lift
    (fun E ↦ Quotient.mk (splitAbelianExtSetoid T tau mu)
      ⟨E.toExt, E.isAbelian, E.inducesRep, RelRBSection.nonempty E.toExt⟩)
    fun _ _ h ↦ Quotient.sound h
  invFun := Quotient.lift
    (fun E ↦ Quotient.mk (abelianExtSetoid T tau mu) ⟨E.toExt, E.isAbelian, E.inducesRep⟩)
    fun _ _ h ↦ Quotient.sound h
  left_inv q := by induction q using Quotient.inductionOn with | h _ => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h _ => rfl

/-- **Classification theorem for abelian extensions**: when `g` and `V` are
projective `R`-modules (in particular, over any field), isomorphism classes of abelian extensions
inducing `mu` are in bijection with `ker (dRelRB 2) ⧸ range (dRelRB 1)`. -/
noncomputable def abelianExtEquivQuotient [Module.Projective R g] [Module.Projective R V] :
    Quotient (abelianExtSetoid T tau mu) ≃
      (LinearMap.ker (dRelRB T tau mu 2) ⧸
        LinearMap.range ((dRelRB T tau mu 1).codRestrict
          (LinearMap.ker (dRelRB T tau mu 2)) (dRelRB_dRelRB T tau mu 1))) :=
  (abelianExtEquivSplit T tau mu).trans (splitAbelianExtEquivQuotient T tau mu)

/-- **Classification theorem for abelian extensions**: when `g` and `V` are projective `R`-modules
(in particular, over any field `K`), isomorphism classes of abelian extensions of `(g, V, T)` by
`(h, W, tau)` inducing `mu` are in bijection with `cohomology T tau mu 2`. -/
noncomputable def abelianExtEquivSecondCohomology
    [Module.Projective R g] [Module.Projective R V] :
    Quotient (abelianExtSetoid T tau mu) ≃ cohomology T tau mu 2 :=
  (abelianExtEquivQuotient T tau mu).trans (cohomologyEquivQuotient T tau mu 1).symm.toEquiv

end Bijection

end Classification

end Papers.arxiv_2108_08294
