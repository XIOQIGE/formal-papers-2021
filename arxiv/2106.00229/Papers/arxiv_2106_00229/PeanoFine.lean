module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Bottazzi, Mikhail G. Katz,
   "Infinitesimals via Cauchy sequences: Refining the classical equivalence", arXiv:2106.00229
   (v1), https://arxiv.org/abs/2106.00229, DOI: https://doi.org/10.1515/math-2021-0048. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ring

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Peano's Ring of *Fini* (Ends of Real Sequences)

This module formalizes Giuseppe Peano's 1910 construction of the *fini* (ends of functions
`ℕ → ℝ` modulo eventual equality) on Mathlib's canonical filter-germ carrier
`Filter.Germ (Filter.atTop : Filter ℕ) ℝ`, strictly inside `namespace Papers.arxiv_2106_00229`.

## Main declarations

* `Papers.arxiv_2106_00229.PeanoFini`, `Papers.arxiv_2106_00229.peanoFine`: Peano's ring
  $Pe = \{\mathrm{fine}(f) : \mathbb{N} \to \mathbb{R}\}$ (`\eqref{e11c}`) and Fréchet cofinite
  characterization (`peanoFine_eq_iff`, `peanoFine_eq_iff_cofinite`, Footnote 1).
* `Papers.arxiv_2106_00229.PeanoStrictLt`, `Papers.arxiv_2106_00229.PeanoLe`: Peano's
  eventual strict order `∀ᶠ n in Filter.atTop, f n < g n` and induced partial order
  `x = y ∨ PeanoStrictLt x y`, ring compatibility, strictness over `Germ.instPartialOrder`
  (`exists_lt_and_not_peanoStrictLt`), and non-totality (`exists_incomparable_peanoFini`).
* `Papers.arxiv_2106_00229.peanoOfRealOrderRingHom`: canonical injective ordered ring
  embedding `ℝ →+*o PeanoFini` via constant sequences.
* `Papers.arxiv_2106_00229.peanoNatCast`, `Papers.arxiv_2106_00229.peanoInvNat`,
  `Papers.arxiv_2106_00229.not_archimedean_peanoFini`,
  `Papers.arxiv_2106_00229.not_archimedean_peanoLe`,
  `Papers.arxiv_2106_00229.exists_zero_divisors_peanoFini`,
  `Papers.arxiv_2106_00229.not_isDomain_peanoFini`: infinite element $f(n) = n$, positive
  infinitesimal $g(n) = n^{-1}$, failure of the Archimedean property, and explicit complementary
  idempotent zero divisors.
-/

@[expose] public section

namespace Papers.arxiv_2106_00229

open Filter.Germ (inductionOn inductionOn₂ inductionOn₃)

/-! ### Carrier, constructor, eventual equality, and ring operations -/

/-- Peano's commutative ordered ring of *fini* (ends of real sequences), realized as the space of
germs of sequences `ℕ → ℝ` at `Filter.atTop`. -/
abbrev PeanoFini : Type :=
  Filter.Germ (Filter.atTop : Filter ℕ) ℝ

/-- Peano's end (*fine*) of a real sequence `f : ℕ → ℝ`, given by its germ at `Filter.atTop`. -/
abbrev peanoFine (f : ℕ → ℝ) : PeanoFini :=
  (f : Filter.Germ (Filter.atTop : Filter ℕ) ℝ)

/-- Every element of `PeanoFini` is the *fine* of some sequence `ℕ → ℝ`. -/
theorem peanoFine_surjective : Function.Surjective peanoFine :=
  Quot.mk_surjective

/-- The range of `peanoFine` is the entire space `PeanoFini`. -/
theorem range_peanoFine : Set.range peanoFine = Set.univ :=
  peanoFine_surjective.range_eq

/-- Two real sequences have equal *fini* if and only if they agree eventually for sufficiently
large indices. -/
theorem peanoFine_eq_iff {f g : ℕ → ℝ} :
    peanoFine f = peanoFine g ↔ ∀ᶠ n in Filter.atTop, f n = g n :=
  Filter.Germ.coe_eq

/-- Two real sequences have equal *fini* if and only if they agree modulo the Fréchet cofinite
filter on `ℕ`. -/
theorem peanoFine_eq_iff_cofinite {f g : ℕ → ℝ} :
    peanoFine f = peanoFine g ↔ f =ᶠ[Filter.cofinite] g := by
  rw [Nat.cofinite_eq_atTop]
  exact peanoFine_eq_iff

/-- The *fine* of the identically zero sequence is `0`. -/
theorem peanoFine_zero : peanoFine 0 = 0 :=
  rfl

/-- The *fine* of the constant sequence `1` is `1`. -/
theorem peanoFine_one : peanoFine 1 = 1 :=
  rfl

/-- Addition of *fini* is induced by pointwise addition of sequences. -/
theorem peanoFine_add (f g : ℕ → ℝ) : peanoFine f + peanoFine g = peanoFine (f + g) :=
  rfl

/-- Subtraction of *fini* is induced by pointwise subtraction of sequences. -/
theorem peanoFine_sub (f g : ℕ → ℝ) : peanoFine f - peanoFine g = peanoFine (f - g) :=
  rfl

/-- Negation of a *fine* is induced by pointwise negation of sequences. -/
theorem peanoFine_neg (f : ℕ → ℝ) : -peanoFine f = peanoFine (-f) :=
  rfl

/-- Multiplication of *fini* is induced by pointwise multiplication of sequences. -/
theorem peanoFine_mul (f g : ℕ → ℝ) : peanoFine f * peanoFine g = peanoFine (f * g) :=
  rfl

/-! ### Peano's eventual strict order and partial order structure -/

/-- Peano's eventual strict order on `PeanoFini`: `PeanoStrictLt x y` holds when representatives
`f, g : ℕ → ℝ` satisfy `f n < g n` eventually along `Filter.atTop`. -/
def PeanoStrictLt (x y : PeanoFini) : Prop :=
  Filter.Germ.LiftRel (· < ·) x y

/-- Definitional unfolding of `PeanoStrictLt` as `Filter.Germ.LiftRel (· < ·)`. -/
theorem peanoStrictLt_def (x y : PeanoFini) :
    PeanoStrictLt x y = Filter.Germ.LiftRel (· < ·) x y :=
  rfl

/-- On coerced sequences, `PeanoStrictLt` holds if and only if strict inequality holds eventually
at infinity. -/
@[simp]
theorem peanoStrictLt_coe_iff {f g : ℕ → ℝ} :
    PeanoStrictLt (f : PeanoFini) (g : PeanoFini) ↔ ∀ᶠ n in Filter.atTop, f n < g n :=
  Filter.Germ.liftRel_coe

/-- Characterization of `PeanoStrictLt` on `peanoFine` representatives via eventual strict
inequality. -/
theorem peanoStrictLt_peanoFine_iff {f g : ℕ → ℝ} :
    PeanoStrictLt (peanoFine f) (peanoFine g) ↔ ∀ᶠ n in Filter.atTop, f n < g n :=
  peanoStrictLt_coe_iff

/-- Peano's eventual strict order `PeanoStrictLt` is irreflexive. -/
theorem peanoStrictLt_irrefl (x : PeanoFini) : ¬ PeanoStrictLt x x :=
  inductionOn x fun f hf ↦ by
    obtain ⟨n, hn⟩ := (peanoStrictLt_coe_iff.mp hf).exists
    exact lt_irrefl (f n) hn

/-- Peano's eventual strict order `PeanoStrictLt` is transitive. -/
theorem PeanoStrictLt.trans {x y z : PeanoFini}
    (hxy : PeanoStrictLt x y) (hyz : PeanoStrictLt y z) : PeanoStrictLt x z :=
  inductionOn₃ x y z (fun _f _g _h hfg hgh ↦
    peanoStrictLt_coe_iff.mpr <|
      (peanoStrictLt_coe_iff.mp hfg).mp <|
        (peanoStrictLt_coe_iff.mp hgh).mono fun _n h₂ h₁ ↦ h₁.trans h₂) hxy hyz

/-- Peano's eventual strict order `PeanoStrictLt` is asymmetric. -/
theorem PeanoStrictLt.asymm {x y : PeanoFini} (h : PeanoStrictLt x y) : ¬ PeanoStrictLt y x :=
  fun hyx ↦ peanoStrictLt_irrefl x (h.trans hyx)

/-- Elements related by `PeanoStrictLt` are distinct. -/
theorem PeanoStrictLt.ne {x y : PeanoFini} (h : PeanoStrictLt x y) : x ≠ y :=
  fun hxy ↦ peanoStrictLt_irrefl x (hxy ▸ h)

/-- `PeanoStrictLt` equips `PeanoFini` with a scoped strict order structure. -/
scoped instance instIsStrictOrderPeanoStrictLt : IsStrictOrder PeanoFini PeanoStrictLt where
  irrefl := peanoStrictLt_irrefl
  trans _ _ _ := PeanoStrictLt.trans

/-- The partial order relation on `PeanoFini` directly induced by equality and Peano's eventual
strict order `PeanoStrictLt`. -/
def PeanoLe (x y : PeanoFini) : Prop :=
  x = y ∨ PeanoStrictLt x y

/-- Definitional unfolding of `PeanoLe` as `x = y ∨ PeanoStrictLt x y`. -/
theorem peanoLe_def (x y : PeanoFini) : PeanoLe x y = (x = y ∨ PeanoStrictLt x y) :=
  rfl

/-- Logical characterization of `PeanoLe` as equality or `PeanoStrictLt`. -/
theorem peanoLe_iff {x y : PeanoFini} : PeanoLe x y ↔ x = y ∨ PeanoStrictLt x y :=
  Iff.rfl

/-- `PeanoLe` is reflexive. -/
@[simp]
theorem peanoLe_refl (x : PeanoFini) : PeanoLe x x :=
  Or.inl rfl

/-- `PeanoLe` is antisymmetric. -/
theorem peanoLe_antisymm {x y : PeanoFini} (hxy : PeanoLe x y) (hyx : PeanoLe y x) : x = y := by
  rcases hxy with rfl | hlt
  · rfl
  · rcases hyx with rfl | hgt
    · rfl
    · exact (hlt.asymm hgt).elim

/-- `PeanoLe` is transitive. -/
theorem peanoLe_trans {x y z : PeanoFini} (hxy : PeanoLe x y) (hyz : PeanoLe y z) :
    PeanoLe x z := by
  rcases hxy with rfl | hlt
  · exact hyz
  · rcases hyz with rfl | hgt
    · exact Or.inr hlt
    · exact Or.inr (hlt.trans hgt)

/-- `PeanoLe` is a scoped partial order on `PeanoFini`. -/
scoped instance instIsPartialOrderPeanoLe : IsPartialOrder PeanoFini PeanoLe where
  refl := peanoLe_refl
  trans _ _ _ := peanoLe_trans
  antisymm _ _ := peanoLe_antisymm

/-- Eventual strict inequality implies `PeanoLe`. -/
theorem PeanoStrictLt.peanoLe {x y : PeanoFini} (h : PeanoStrictLt x y) : PeanoLe x y :=
  Or.inr h

/-- Peano's eventual strict inequality implies strict inequality in the eventual pointwise
`PartialOrder` on `PeanoFini`. -/
theorem PeanoStrictLt.lt {x y : PeanoFini} (h : PeanoStrictLt x y) : x < y := by
  have hle : x ≤ y :=
    inductionOn₂ x y (fun _f _g hfg ↦
      (peanoStrictLt_coe_iff.mp hfg).mono fun _n hn ↦ hn.le) h
  exact lt_of_le_of_ne hle h.ne

/-- `PeanoLe` implies eventual pointwise inequality `(· ≤ ·)` on `PeanoFini`. -/
theorem PeanoLe.le {x y : PeanoFini} (h : PeanoLe x y) : x ≤ y := by
  rcases h with rfl | hlt
  · exact le_rfl
  · exact hlt.lt.le

/-- `PeanoStrictLt` is compatible with left addition. -/
theorem PeanoStrictLt.add_left {x y : PeanoFini} (h : PeanoStrictLt x y) (z : PeanoFini) :
    PeanoStrictLt (z + x) (z + y) :=
  inductionOn₃ x y z (fun _f _g _k hfg ↦
    peanoStrictLt_coe_iff.mpr <|
      (peanoStrictLt_coe_iff.mp hfg).mono fun _n hn ↦ add_lt_add_right hn _) h

/-- `PeanoStrictLt` is compatible with right addition. -/
theorem PeanoStrictLt.add_right {x y : PeanoFini} (h : PeanoStrictLt x y) (z : PeanoFini) :
    PeanoStrictLt (x + z) (y + z) :=
  inductionOn₃ x y z (fun _f _g _k hfg ↦
    peanoStrictLt_coe_iff.mpr <|
      (peanoStrictLt_coe_iff.mp hfg).mono fun _n hn ↦ add_lt_add_left hn _) h

/-- `PeanoStrictLt` is preserved under pointwise addition of strict inequalities. -/
theorem PeanoStrictLt.add {w x y z : PeanoFini}
    (hwx : PeanoStrictLt w x) (hyz : PeanoStrictLt y z) :
    PeanoStrictLt (w + y) (x + z) :=
  (hwx.add_right y).trans (hyz.add_left x)

/-- `PeanoLe` is compatible with left addition. -/
theorem PeanoLe.add_left {x y : PeanoFini} (h : PeanoLe x y) (z : PeanoFini) :
    PeanoLe (z + x) (z + y) := by
  rcases h with rfl | hlt
  · exact peanoLe_refl _
  · exact (hlt.add_left z).peanoLe

/-- `PeanoLe` is compatible with right addition. -/
theorem PeanoLe.add_right {x y : PeanoFini} (h : PeanoLe x y) (z : PeanoFini) :
    PeanoLe (x + z) (y + z) := by
  rcases h with rfl | hlt
  · exact peanoLe_refl _
  · exact (hlt.add_right z).peanoLe

/-- Right multiplication by a `PeanoStrictLt`-positive germ preserves `PeanoStrictLt`. -/
theorem PeanoStrictLt.mul_pos {x y z : PeanoFini}
    (hz : PeanoStrictLt 0 z) (hxy : PeanoStrictLt x y) :
    PeanoStrictLt (x * z) (y * z) :=
  inductionOn₃ x y z (fun _f _g _k hk hfg ↦
    peanoStrictLt_coe_iff.mpr <|
      ((peanoStrictLt_coe_iff.mp hk).and (peanoStrictLt_coe_iff.mp hfg)).mono
        fun _n ⟨hnk, hnfg⟩ ↦ mul_lt_mul_of_pos_right hnfg hnk) hz hxy

/-- Left multiplication by a `PeanoStrictLt`-positive germ preserves `PeanoStrictLt`. -/
theorem PeanoStrictLt.pos_mul {x y z : PeanoFini}
    (hz : PeanoStrictLt 0 z) (hxy : PeanoStrictLt x y) :
    PeanoStrictLt (z * x) (z * y) := by
  rw [mul_comm z x, mul_comm z y]
  exact hz.mul_pos hxy

/-- Product of `PeanoLe`-nonnegative elements is `PeanoLe`-nonnegative. -/
theorem PeanoLe.mul_nonneg {x y : PeanoFini} (hx : PeanoLe 0 x) (hy : PeanoLe 0 y) :
    PeanoLe 0 (x * y) := by
  rcases hx with rfl | hx_pos
  · rw [zero_mul]
    exact peanoLe_refl 0
  · rcases hy with rfl | hy_pos
    · rw [mul_zero]
      exact peanoLe_refl 0
    · simpa only [mul_zero] using (hx_pos.pos_mul hy_pos).peanoLe

/-! ### Extension of `ℝ` via constant sequences -/

/-- Canonical ordered ring embedding of `ℝ` into `PeanoFini` sending each real number `r` to the
*fine* of the constant sequence `fun _ ↦ r`. -/
def peanoOfRealOrderRingHom : ℝ →+*o PeanoFini where
  toFun r := (r : PeanoFini)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' _ _ hrs := Filter.Germ.const_le hrs

/-- Definitional evaluation of `peanoOfRealOrderRingHom` as the constant-germ coercion. -/
theorem peanoOfRealOrderRingHom_def (r : ℝ) :
    peanoOfRealOrderRingHom r = (r : PeanoFini) :=
  rfl

/-- Evaluation of `peanoOfRealOrderRingHom` at `r : ℝ` as the *fine* of the constant sequence
`fun _ ↦ r`. -/
theorem peanoOfRealOrderRingHom_apply (r : ℝ) :
    peanoOfRealOrderRingHom r = peanoFine (fun _ ↦ r) :=
  rfl

/-- The constant-sequence ordered ring homomorphism `peanoOfRealOrderRingHom` is injective. -/
theorem peanoOfRealOrderRingHom_injective : Function.Injective peanoOfRealOrderRingHom :=
  fun _ _ h ↦ Filter.Germ.const_inj.mp h

/-- Constant germs in `PeanoFini` satisfy `PeanoStrictLt` if and only if the underlying real
numbers satisfy `(<)`. -/
@[simp]
theorem peanoStrictLt_const_iff {r s : ℝ} :
    PeanoStrictLt (r : PeanoFini) (s : PeanoFini) ↔ r < s :=
  Filter.Germ.liftRel_const_iff

/-- Constant germs in `PeanoFini` satisfy `PeanoLe` if and only if the underlying real numbers
satisfy `(≤)`. -/
@[simp]
theorem peanoLe_const_iff {r s : ℝ} :
    PeanoLe (r : PeanoFini) (s : PeanoFini) ↔ r ≤ s := by
  rw [peanoLe_iff, Filter.Germ.const_inj, peanoStrictLt_const_iff, le_iff_eq_or_lt]

/-- Constant germs in `PeanoFini` satisfy `(≤)` if and only if the underlying real numbers
satisfy `(≤)`. -/
theorem peanoConst_le_iff {r s : ℝ} :
    (r : PeanoFini) ≤ (s : PeanoFini) ↔ r ≤ s :=
  Filter.Germ.const_le_iff

/-- Constant germs in `PeanoFini` satisfy `(<)` if and only if the underlying real numbers
satisfy `(<)`. -/
theorem peanoConst_lt_iff {r s : ℝ} :
    (r : PeanoFini) < (s : PeanoFini) ↔ r < s := by
  rw [lt_iff_le_not_ge, Filter.Germ.const_le_iff, Filter.Germ.const_le_iff, ← lt_iff_le_not_ge]

/-- `peanoOfRealOrderRingHom` reflects and preserves `(≤)`. -/
@[simp]
theorem peanoOfRealOrderRingHom_le_iff {r s : ℝ} :
    peanoOfRealOrderRingHom r ≤ peanoOfRealOrderRingHom s ↔ r ≤ s :=
  Filter.Germ.const_le_iff

/-- `peanoOfRealOrderRingHom` reflects and preserves `(<)`. -/
@[simp]
theorem peanoOfRealOrderRingHom_lt_iff {r s : ℝ} :
    peanoOfRealOrderRingHom r < peanoOfRealOrderRingHom s ↔ r < s :=
  peanoConst_lt_iff

/-- `peanoOfRealOrderRingHom` reflects and preserves `PeanoStrictLt`. -/
@[simp]
theorem peanoStrictLt_peanoOfRealOrderRingHom_iff {r s : ℝ} :
    PeanoStrictLt (peanoOfRealOrderRingHom r) (peanoOfRealOrderRingHom s) ↔ r < s :=
  peanoStrictLt_const_iff

/-! ### Infinite element, positive infinitesimal, non-Archimedean property, and zero divisors -/

/-- The infinite element of `PeanoFini` represented by the sequence `n ↦ (n : ℝ)`. -/
def peanoNatCast : PeanoFini :=
  peanoFine (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `peanoNatCast`. -/
theorem peanoNatCast_def : peanoNatCast = peanoFine (fun n : ℕ ↦ (n : ℝ)) :=
  rfl

/-- The germ `peanoNatCast` eventually strictly dominates every constant real germ `r : ℝ`. -/
theorem peanoStrictLt_const_peanoNatCast (r : ℝ) :
    PeanoStrictLt (r : PeanoFini) peanoNatCast := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  exact peanoStrictLt_coe_iff.mpr <|
    Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans_le (Nat.cast_le.mpr hn)⟩

/-- Every constant real germ `r : ℝ` is strictly less than `peanoNatCast` in `PeanoFini`. -/
theorem const_lt_peanoNatCast (r : ℝ) : (r : PeanoFini) < peanoNatCast :=
  (peanoStrictLt_const_peanoNatCast r).lt

/-- The positive infinitesimal element of `PeanoFini` represented by `n ↦ (n : ℝ)⁻¹`. -/
noncomputable def peanoInvNat : PeanoFini :=
  peanoFine (fun n : ℕ ↦ (n : ℝ)⁻¹)

/-- Definitional unfolding of `peanoInvNat`. -/
theorem peanoInvNat_def : peanoInvNat = peanoFine (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  rfl

/-- The reciprocal germ `peanoInvNat` is strictly positive in Peano's eventual strict order. -/
theorem peanoStrictLt_zero_peanoInvNat : PeanoStrictLt 0 peanoInvNat := by
  refine peanoStrictLt_coe_iff.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact inv_pos.mpr (Nat.cast_pos.mpr hn)

/-- The reciprocal germ `peanoInvNat` is strictly positive in `PeanoFini`. -/
theorem peanoInvNat_pos : 0 < peanoInvNat :=
  peanoStrictLt_zero_peanoInvNat.lt

/-- For every positive real number `r`, `peanoInvNat` is eventually strictly less than `r`. -/
theorem peanoStrictLt_peanoInvNat_const {r : ℝ} (hr : 0 < r) :
    PeanoStrictLt peanoInvNat (r : PeanoFini) := by
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  refine peanoStrictLt_coe_iff.mpr (Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : r⁻¹ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr (by omega))
  exact (inv_lt_comm₀ hn_pos hr).mpr hlt

/-- For every positive real number `r`, `peanoInvNat < (r : PeanoFini)` in `PeanoFini`. -/
theorem peanoInvNat_lt_const {r : ℝ} (hr : 0 < r) : peanoInvNat < (r : PeanoFini) :=
  (peanoStrictLt_peanoInvNat_const hr).lt

/-- For every positive real number `r`, `peanoInvNat` lies strictly between `0` and `r`. -/
theorem peanoInvNat_pos_and_lt_const {r : ℝ} (hr : 0 < r) :
    0 < peanoInvNat ∧ peanoInvNat < (r : PeanoFini) :=
  ⟨peanoInvNat_pos, peanoInvNat_lt_const hr⟩

/-- The infinite germ `peanoNatCast` and positive infinitesimal `peanoInvNat` are multiplicative
inverses in `PeanoFini`. -/
@[simp]
theorem peanoNatCast_mul_peanoInvNat : peanoNatCast * peanoInvNat = 1 := by
  refine peanoFine_eq_iff.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_inv_cancel₀ hn_ne

/-- Every natural multiple `k • peanoInvNat` is eventually strictly bounded above by `1`. -/
theorem peanoStrictLt_nsmul_peanoInvNat_one (k : ℕ) :
    PeanoStrictLt (k • peanoInvNat) 1 := by
  change PeanoStrictLt (peanoFine (fun n : ℕ ↦ k • (n : ℝ)⁻¹)) (peanoFine (fun _ : ℕ ↦ 1))
  refine peanoStrictLt_coe_iff.mpr (Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  rw [nsmul_eq_mul]
  calc
    (k : ℝ) * (n : ℝ)⁻¹ < (n : ℝ) * (n : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_right hkn (inv_pos.mpr hn_pos)
    _ = 1 := mul_inv_cancel₀ hn_pos.ne'

/-- Peano's ordered ring `PeanoFini` is non-Archimedean. -/
theorem not_archimedean_peanoFini : ¬ Archimedean PeanoFini := by
  intro hArch
  obtain ⟨k, hk⟩ := Archimedean.arch (1 : PeanoFini) peanoInvNat_pos
  exact not_lt_of_ge hk (peanoStrictLt_nsmul_peanoInvNat_one k).lt

/-- No natural multiple of `peanoInvNat` dominates `1` under Peano's induced partial order
`PeanoLe`. -/
theorem not_peanoLe_one_nsmul_peanoInvNat (k : ℕ) : ¬ PeanoLe 1 (k • peanoInvNat) :=
  fun h ↦ not_lt_of_ge h.le (peanoStrictLt_nsmul_peanoInvNat_one k).lt

/-- Indicator germ of the even natural numbers in `PeanoFini`. -/
def peanoEvenIndicator : PeanoFini :=
  peanoFine (fun n : ℕ ↦ if Even n then 1 else 0)

/-- Indicator germ of the odd natural numbers in `PeanoFini`. -/
def peanoOddIndicator : PeanoFini :=
  peanoFine (fun n : ℕ ↦ if Even n then 0 else 1)

/-- Definitional unfolding of `peanoEvenIndicator`. -/
theorem peanoEvenIndicator_def :
    peanoEvenIndicator = peanoFine (fun n : ℕ ↦ if Even n then 1 else 0) :=
  rfl

/-- Definitional unfolding of `peanoOddIndicator`. -/
theorem peanoOddIndicator_def :
    peanoOddIndicator = peanoFine (fun n : ℕ ↦ if Even n then 0 else 1) :=
  rfl

/-- Representation of `peanoOddIndicator` using `Odd`. -/
theorem peanoOddIndicator_eq_ite_odd :
    peanoOddIndicator = peanoFine (fun n : ℕ ↦ if Odd n then 1 else 0) := by
  refine peanoFine_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [← Nat.not_even_iff_odd]
  split_ifs <;> rfl

/-- The even indicator germ `peanoEvenIndicator` is nonzero in `PeanoFini`. -/
theorem peanoEvenIndicator_ne_zero : peanoEvenIndicator ≠ 0 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (peanoFine_eq_iff.mp h)
  have h2N := hN (2 * N) (by omega)
  have heven : Even (2 * N) := ⟨N, two_mul N⟩
  simp only [heven, ↓reduceIte, one_ne_zero] at h2N

/-- The odd indicator germ `peanoOddIndicator` is nonzero in `PeanoFini`. -/
theorem peanoOddIndicator_ne_zero : peanoOddIndicator ≠ 0 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (peanoFine_eq_iff.mp h)
  have h2N1 := hN (2 * N + 1) (by omega)
  have hnot_even : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
  simp only [hnot_even, ↓reduceIte, one_ne_zero] at h2N1

/-- The even and odd indicator germs sum to `1` in `PeanoFini`. -/
@[simp]
theorem peanoEvenIndicator_add_peanoOddIndicator :
    peanoEvenIndicator + peanoOddIndicator = 1 := by
  refine peanoFine_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
  by_cases h : Even n <;> simp [h]

/-- The product of the even and odd indicator germs is `0` in `PeanoFini`. -/
@[simp]
theorem peanoEvenIndicator_mul_peanoOddIndicator :
    peanoEvenIndicator * peanoOddIndicator = 0 := by
  refine peanoFine_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
  by_cases h : Even n <;> simp [h]

/-- The even indicator germ is idempotent in `PeanoFini`. -/
@[simp]
theorem peanoEvenIndicator_mul_self :
    peanoEvenIndicator * peanoEvenIndicator = peanoEvenIndicator := by
  refine peanoFine_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
  by_cases h : Even n <;> simp [h]

/-- The odd indicator germ is idempotent in `PeanoFini`. -/
@[simp]
theorem peanoOddIndicator_mul_self :
    peanoOddIndicator * peanoOddIndicator = peanoOddIndicator := by
  refine peanoFine_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
  by_cases h : Even n <;> simp [h]

/-- `PeanoFini` contains nontrivial zero divisors. -/
theorem exists_zero_divisors_peanoFini :
    ∃ x y : PeanoFini, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨peanoEvenIndicator, peanoOddIndicator, peanoEvenIndicator_ne_zero,
    peanoOddIndicator_ne_zero, peanoEvenIndicator_mul_peanoOddIndicator⟩

/-- `PeanoFini` is not an integral domain. -/
theorem not_isDomain_peanoFini : ¬ IsDomain PeanoFini := by
  intro hDom
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_zero_divisors_peanoFini
  exact (mul_eq_zero.mp hxy).elim hx hy

/-! ### Strict separation of orders and failure of linearity -/

/-- Peano's eventual strict order `PeanoStrictLt` is strictly stronger than the strict inequality
`(<)` of the eventual pointwise `PartialOrder` on `PeanoFini`. -/
theorem exists_lt_and_not_peanoStrictLt :
    ∃ x y : PeanoFini, x < y ∧ ¬ PeanoStrictLt x y := by
  refine ⟨0, peanoEvenIndicator, ?_, ?_⟩
  · have hnonneg : (0 : PeanoFini) ≤ peanoEvenIndicator := by
      refine Filter.Eventually.of_forall fun n ↦ ?_
      by_cases h : Even n <;> simp [h]
    exact lt_of_le_of_ne hnonneg peanoEvenIndicator_ne_zero.symm
  · intro hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (peanoStrictLt_coe_iff.mp hlt)
    have h2N1 := hN (2 * N + 1) (by omega)
    have hnot_even : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
    simp only [hnot_even, ↓reduceIte, lt_self_iff_false] at h2N1

/-- The eventual pointwise `PartialOrder` on `PeanoFini` is not total: there exist incomparable
elements (witnessed by `n ↦ (-1 : ℝ) ^ n` and `0`). -/
theorem exists_incomparable_peanoFini :
    ∃ x y : PeanoFini, ¬ x ≤ y ∧ ¬ y ≤ x := by
  refine ⟨peanoFine (fun n : ℕ ↦ (-1 : ℝ) ^ n), 0, ?_, ?_⟩
  · intro hle
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.Germ.coe_le.mp hle)
    have h2N := hN (2 * N) (by omega)
    have heven : Even (2 * N) := ⟨N, two_mul N⟩
    rw [heven.neg_one_pow] at h2N
    exact absurd h2N (by norm_num)
  · intro hge
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.Germ.coe_le.mp hge)
    have h2N1 := hN (2 * N + 1) (by omega)
    have hodd : Odd (2 * N + 1) := ⟨N, rfl⟩
    rw [hodd.neg_one_pow] at h2N1
    exact absurd h2N1 (by norm_num)

/-- Peano's eventual strict order `PeanoStrictLt` is not trichotomous. -/
theorem exists_incomparable_peanoStrictLt :
    ∃ x y : PeanoFini, ¬ PeanoStrictLt x y ∧ ¬ PeanoStrictLt y x ∧ x ≠ y := by
  obtain ⟨x, y, hxy, hyx⟩ := exists_incomparable_peanoFini
  refine ⟨x, y, fun h ↦ hxy h.lt.le, fun h ↦ hyx h.lt.le, ?_⟩
  rintro rfl
  exact hxy le_rfl

/-- Peano's induced partial order `PeanoLe` is not linear. -/
theorem exists_incomparable_peanoLe :
    ∃ x y : PeanoFini, ¬ PeanoLe x y ∧ ¬ PeanoLe y x := by
  obtain ⟨x, y, hxy, hyx⟩ := exists_incomparable_peanoFini
  exact ⟨x, y, fun h ↦ hxy h.le, fun h ↦ hyx h.le⟩

end Papers.arxiv_2106_00229

end
