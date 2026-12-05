module

public import PaperLib.Algebra.Virasoro.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Loop-Virasoro Algebra, Triangular Decomposition, and Weight Modules

Constructs the loop-Virasoro algebra $\mathrm{Vir}_B = B \otimes_{\mathbb{C}} \mathrm{Vir}$ over
any commutative associative unital $\mathbb{C}$-algebra `B` using Mathlib's scalar-extension Lie
algebra `B ⊗[ℂ] LieAlgebra.Virasoro ℂ`, together with its generators, mode and central coordinate
extraction, triangular decomposition $\mathrm{Vir}_B = \mathrm{Vir}_B^- \oplus \mathrm{Vir}_B^0
\oplus \mathrm{Vir}_B^+$, Lie generation of $\mathrm{Vir}_B^+$ by degree-$1$ and degree-$2$ modes,
and the definitions and basic theory of weight modules and highest/lowest weight modules.

## Main declarations

* `Papers.arxiv_2112_13525.LoopVirasoro`, `Papers.arxiv_2112_13525.d`,
  `Papers.arxiv_2112_13525.c`, `Papers.arxiv_2112_13525.d₁`,
  `Papers.arxiv_2112_13525.c₁`, `Papers.arxiv_2112_13525.ofVirasoro`,
  `Papers.arxiv_2112_13525.lie_d`, `Papers.arxiv_2112_13525.lie_d_of_add_ne_zero`,
  `Papers.arxiv_2112_13525.lie_d_zero_d`, `Papers.arxiv_2112_13525.lie_c_left`,
  `Papers.arxiv_2112_13525.lie_c_right`, `Papers.arxiv_2112_13525.lie_d₁_d`,
  `Papers.arxiv_2112_13525.lie_d_add_right`, `Papers.arxiv_2112_13525.lie_d_smul_right`:
  carrier, generators, and commutation relations.
* `Papers.arxiv_2112_13525.toFinsupp`, `Papers.arxiv_2112_13525.modeCoeff`,
  `Papers.arxiv_2112_13525.centralCoeff`, `Papers.arxiv_2112_13525.eq_sum_d_add_c`,
  `Papers.arxiv_2112_13525.ext`, `Papers.arxiv_2112_13525.linearMap_ext_d_c`:
  coordinate decomposition into `(ℤ →₀ B) × B`.
* `Papers.arxiv_2112_13525.negSubalgebra`, `Papers.arxiv_2112_13525.zeroSubalgebra`,
  `Papers.arxiv_2112_13525.posSubalgebra`, `Papers.arxiv_2112_13525.borelSubalgebra`,
  `Papers.arxiv_2112_13525.instIsLieAbelianZeroSubalgebra`,
  `Papers.arxiv_2112_13525.borelSubalgebra_toSubmodule`,
  `Papers.arxiv_2112_13525.disjoint_zeroSubalgebra_posSubalgebra`,
  `Papers.arxiv_2112_13525.isCompl_negSubalgebra_borelSubalgebra`,
  `Papers.arxiv_2112_13525.bracket_borel_mem_pos`,
  `Papers.arxiv_2112_13525.posSubalgebra_eq_lieSpan_one_two`: triangular decomposition and
  generation.
* `Papers.arxiv_2112_13525.weightSpace`, `Papers.arxiv_2112_13525.IsWeightModule`,
  `Papers.arxiv_2112_13525.isWeightModule_iff_isInternal`,
  `Papers.arxiv_2112_13525.IsHighestWeightVector`,
  `Papers.arxiv_2112_13525.IsHighestWeightModule`,
  `Papers.arxiv_2112_13525.IsLowestWeightVector`,
  `Papers.arxiv_2112_13525.IsLowestWeightModule`, `Papers.arxiv_2112_13525.lie_mem_weightSpace`,
  `Papers.arxiv_2112_13525.lie_d_mem_weightSpace`,
  `Papers.arxiv_2112_13525.lie_c_mem_weightSpace`,
  `Papers.arxiv_2112_13525.isHighestWeightVector_iff_d_one_two`: weight-space formalism.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 2):
* Section 2(3): `LoopVirasoro`, `d`, `c`, `d₁`, `c₁`, `ofVirasoro`, `lie_d`,
  `negSubalgebra`, `zeroSubalgebra`, `posSubalgebra`, `borelSubalgebra`,
  `isCompl_negSubalgebra_borelSubalgebra`, `borelSubalgebra_toSubmodule`.
* Section 2(5), Definition 2.1: `weightSpace`, `IsWeightModule`, `IsHighestWeightVector`,
  `IsHighestWeightModule`, `IsLowestWeightVector`, `IsLowestWeightModule`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13525

open LieAlgebra

/-- The loop-Virasoro Lie algebra `Vir ⊗[ℂ] B`, realized via Mathlib's base change
`B ⊗[ℂ] LieAlgebra.Virasoro ℂ`. -/
abbrev LoopVirasoro (B : Type*) [CommRing B] [Algebra ℂ B] := B ⊗[ℂ] LieAlgebra.Virasoro ℂ

/-! ### 1. Carrier, Generators, and Lie Bracket -/

section Generators

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The loop-Virasoro Witt mode generator `d_n ⊗ b` (`n ∈ ℤ`, `b ∈ B`). -/
noncomputable def d (n : ℤ) (b : B) : LoopVirasoro B := b ⊗ₜ[ℂ] Virasoro.d ℂ n

/-- Definitional formula for `Papers.arxiv_2112_13525.d`. -/
theorem d_def (n : ℤ) (b : B) : d n b = b ⊗ₜ[ℂ] Virasoro.d ℂ n := by rfl

/-- The loop-Virasoro central generator `C ⊗ b` (`b ∈ B`). -/
noncomputable def c (b : B) : LoopVirasoro B := b ⊗ₜ[ℂ] Virasoro.c ℂ

/-- Definitional formula for `Papers.arxiv_2112_13525.c`. -/
theorem c_def (b : B) : c b = b ⊗ₜ[ℂ] Virasoro.c ℂ := by rfl

variable (B)

/-- The embedded Virasoro mode generator `d_n ⊗ 1` (`n ∈ ℤ`). -/
noncomputable def d₁ (n : ℤ) : LoopVirasoro B := d n (1 : B)

/-- Definitional formula for `Papers.arxiv_2112_13525.d₁`. -/
theorem d₁_def (n : ℤ) : d₁ B n = d n (1 : B) := by rfl

/-- The embedded Virasoro central element `C ⊗ 1`. -/
noncomputable def c₁ : LoopVirasoro B := c (1 : B)

/-- Definitional formula for `Papers.arxiv_2112_13525.c₁`. -/
theorem c₁_def : c₁ B = c (1 : B) := by rfl

/-- The canonical `ℂ`-Lie algebra embedding `Vir →ₗ⁅ℂ⁆ Vir_B` given by `x ↦ 1 ⊗ x`. -/
noncomputable def ofVirasoro : LieAlgebra.Virasoro ℂ →ₗ⁅ℂ⁆ LoopVirasoro B where
  toFun x := (1 : B) ⊗ₜ[ℂ] x
  map_add' x y := TensorProduct.tmul_add (1 : B) x y
  map_smul' r x := TensorProduct.tmul_smul r (1 : B) x
  map_lie' {x y} := by
    change (1 : B) ⊗ₜ[ℂ] ⁅x, y⁆ = ⁅(1 : B) ⊗ₜ[ℂ] x, (1 : B) ⊗ₜ[ℂ] y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- Definitional action of `ofVirasoro`. -/
theorem ofVirasoro_apply (x : LieAlgebra.Virasoro ℂ) :
    ofVirasoro B x = (1 : B) ⊗ₜ[ℂ] x := by rfl

@[simp, grind =] theorem ofVirasoro_d (n : ℤ) :
    ofVirasoro B (Virasoro.d ℂ n) = d₁ B n := by rfl

@[simp, grind =] theorem ofVirasoro_c :
    ofVirasoro B (Virasoro.c ℂ) = c₁ B := by rfl

variable {B}

@[simp, grind =] theorem d_zero (n : ℤ) : d n (0 : B) = 0 := TensorProduct.zero_tmul _ _
@[simp, grind =] theorem d_add (n : ℤ) (a b : B) : d n (a + b) = d n a + d n b :=
  TensorProduct.add_tmul a b _
@[simp, grind =] theorem d_neg (n : ℤ) (b : B) : d n (-b) = -d n b :=
  TensorProduct.neg_tmul b _
@[simp, grind =] theorem d_sub (n : ℤ) (a b : B) : d n (a - b) = d n a - d n b :=
  TensorProduct.sub_tmul a b _
@[simp, grind =] theorem d_smul (n : ℤ) (r : ℂ) (b : B) : d n (r • b) = r • d n b := by
  rw [d_def, d_def, TensorProduct.smul_tmul']

/-- Scalar action of `B` on `d n b` multiplies the `B`-coefficient. -/
@[grind =] theorem smul_d (n : ℤ) (a b : B) : a • d n b = d n (a * b) := by
  rw [d_def, d_def, TensorProduct.smul_tmul', smul_eq_mul]

@[simp, grind =] theorem c_zero : c (0 : B) = 0 := TensorProduct.zero_tmul _ _
@[simp, grind =] theorem c_add (a b : B) : c (a + b) = c a + c b := TensorProduct.add_tmul a b _
@[simp, grind =] theorem c_neg (b : B) : c (-b) = -c b := TensorProduct.neg_tmul b _
@[simp, grind =] theorem c_sub (a b : B) : c (a - b) = c a - c b := TensorProduct.sub_tmul a b _
@[simp, grind =] theorem c_smul (r : ℂ) (b : B) : c (r • b) = r • c b := by
  rw [c_def, c_def, TensorProduct.smul_tmul']

/-- Scalar action of `B` on `c b` multiplies the `B`-coefficient. -/
@[grind =] theorem smul_c (a b : B) : a • c b = c (a * b) := by
  rw [c_def, c_def, TensorProduct.smul_tmul', smul_eq_mul]

private lemma zsmul_tmul_aux (z : ℤ) (b : B) (x : Virasoro ℂ) :
    (z : ℤ) • (b ⊗ₜ[ℂ] x) = b ⊗ₜ[ℂ] (z • x) := by
  rw [← Int.cast_smul_eq_zsmul ℂ, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
    Int.cast_smul_eq_zsmul]

@[simp, grind =] theorem lie_c_left (b : B) (x : LoopVirasoro B) : ⁅c b, x⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    rw [c_def, LieAlgebra.ExtendScalars.bracket_tmul, Virasoro.lie_c_left, TensorProduct.tmul_zero]
  | add x y hx hy => rw [lie_add, hx, hy, add_zero]

@[simp, grind =] theorem lie_c_right (x : LoopVirasoro B) (b : B) : ⁅x, c b⁆ = 0 := by
  rw [← lie_skew, lie_c_left, neg_zero]

@[simp, grind =] theorem lie_c₁_left (x : LoopVirasoro B) : ⁅c₁ B, x⁆ = 0 := lie_c_left 1 x
@[simp, grind =] theorem lie_c₁_right (x : LoopVirasoro B) : ⁅x, c₁ B⁆ = 0 := lie_c_right x 1

/-- Commutation relation of Witt mode generators `d m a` and `d n b` in `LoopVirasoro B`. -/
@[simp, grind =] theorem lie_d (m n : ℤ) (a b : B) :
    ⁅d m a, d n b⁆ = (n - m) • d (m + n) (a * b) +
      if m + n = 0 then (algebraMap ℚ ℂ (Virasoro.centralCoeff m)) • c (a * b) else 0 := by
  rw [d_def, d_def, LieAlgebra.ExtendScalars.bracket_tmul, Virasoro.lie_d,
    TensorProduct.tmul_add, ← zsmul_tmul_aux, d_def]
  congr 1
  split_ifs with h
  · rw [TensorProduct.tmul_smul, c_def]
  · rw [TensorProduct.tmul_zero]

/-- Commutation relation of `d m a` and `d n b` when `m + n ≠ 0`. -/
theorem lie_d_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) (a b : B) :
    ⁅d m a, d n b⁆ = (n - m) • d (m + n) (a * b) := by
  simp [h]

/-- `d 0 a` acts on `d n b` with weight `n` and multiplies `B`-coefficients. -/
@[grind =] theorem lie_d_zero_d (n : ℤ) (a b : B) : ⁅d 0 a, d n b⁆ = n • d n (a * b) := by
  rw [lie_d, sub_zero, zero_add, Virasoro.centralCoeff_zero, map_zero, zero_smul, ite_self,
    add_zero]

/-- Commutation relation of opposite loop-Virasoro generators `d m a` and `d (-m) b`. -/
@[grind =] theorem lie_d_neg (m : ℤ) (a b : B) :
    ⁅d m a, d (-m) b⁆ = (-2 * m) • d 0 (a * b) +
      (algebraMap ℚ ℂ (Virasoro.centralCoeff m)) • c (a * b) := by
  rw [lie_d]; simp only [add_neg_cancel, ↓reduceIte]; congr 2; ring

/-- Commutation relation of embedded Witt generator `d₁ B m` and `d n b`. -/
@[simp, grind =] theorem lie_d₁_d (m n : ℤ) (b : B) :
    ⁅d₁ B m, d n b⁆ = (n - m) • d (m + n) b +
      if m + n = 0 then (algebraMap ℚ ℂ (Virasoro.centralCoeff m)) • c b else 0 := by
  rw [d₁_def, lie_d, one_mul]

/-- Commutation relation of `d m a` and embedded Witt generator `d₁ B n`. -/
@[simp, grind =] theorem lie_d_d₁ (m n : ℤ) (a : B) :
    ⁅d m a, d₁ B n⁆ = (n - m) • d (m + n) a +
      if m + n = 0 then (algebraMap ℚ ℂ (Virasoro.centralCoeff m)) • c a else 0 := by
  rw [d₁_def, lie_d, mul_one]

/-- Embedded `d₁ B 0` acts on `d n b` by `n • d n b`. -/
@[grind =] theorem lie_d₁_zero_d (n : ℤ) (b : B) : ⁅d₁ B 0, d n b⁆ = n • d n b := by
  rw [d₁_def, lie_d_zero_d, one_mul]

/-- Right additivity of the Lie bracket in the `B`-argument of `d`. -/
theorem lie_d_add_right (x : LoopVirasoro B) (n : ℤ) (a b : B) :
    ⁅x, d n (a + b)⁆ = ⁅x, d n a⁆ + ⁅x, d n b⁆ := by
  simp

/-- Right `ℂ`-linearity of the Lie bracket in the `B`-argument of `d`. -/
theorem lie_d_smul_right (x : LoopVirasoro B) (n : ℤ) (r : ℂ) (b : B) :
    ⁅x, d n (r • b)⁆ = r • ⁅x, d n b⁆ := by
  simp

end Generators

/-! ### 2. Coefficient Extraction and Coordinate Decomposition -/

section Coordinates

variable {B : Type*} [CommRing B] [Algebra ℂ B]

private def someEmb : ℤ ↪ Option ℤ := ⟨Option.some, Option.some_injective ℤ⟩

private lemma none_notMem_range_someEmb : (none : Option ℤ) ∉ Set.range someEmb := by
  rintro ⟨_, h⟩; cases h

private noncomputable def optionFinsuppEquiv :
    (Option ℤ →₀ B) ≃ₗ[ℂ] (ℤ →₀ B) × B where
  toFun f := (f.comapDomain Option.some (Option.some_injective ℤ).injOn, f none)
  invFun p := p.1.embDomain someEmb + Finsupp.single none p.2
  left_inv f := Finsupp.ext fun o ↦ by
    cases o with
    | none => simp [Finsupp.embDomain_of_notMem_range _ _ _ none_notMem_range_someEmb]
    | some n =>
      simpa [someEmb] using Finsupp.embDomain_apply_self someEmb
        (f.comapDomain Option.some (Option.some_injective ℤ).injOn) n
  right_inv p := Prod.ext (Finsupp.ext fun n ↦ by
    rw [Finsupp.comapDomain_apply]
    simpa [someEmb] using Finsupp.embDomain_apply_self someEmb p.1 n) (by
    simp [Finsupp.embDomain_of_notMem_range _ _ _ none_notMem_range_someEmb])
  map_add' _ _ := Prod.ext (Finsupp.ext fun _ ↦ rfl) rfl
  map_smul' _ _ := Prod.ext (Finsupp.ext fun _ ↦ rfl) rfl

private theorem optionFinsuppEquiv_symm_apply (p : (ℤ →₀ B) × B) :
    (optionFinsuppEquiv (B := B)).symm p = p.1.embDomain someEmb + Finsupp.single none p.2 := by
  rfl

/-- Canonical `ℂ`-linear equivalence `LoopVirasoro B ≃ₗ[ℂ] (ℤ →₀ B) × B` extracting mode and
central coefficients. -/
noncomputable def toFinsupp : LoopVirasoro B ≃ₗ[ℂ] (ℤ →₀ B) × B :=
  (TensorProduct.equivFinsuppOfBasisRight (Virasoro.basis ℂ)).trans optionFinsuppEquiv

@[simp, grind =] theorem toFinsupp_d (n : ℤ) (b : B) :
    toFinsupp (d n b) = (Finsupp.single n b, 0) := by
  rw [toFinsupp, LinearEquiv.trans_apply, d_def, TensorProduct.equivFinsuppOfBasisRight_apply_tmul,
    ← Virasoro.basis_some, Module.Basis.repr_self, Finsupp.mapRange_single]
  refine Prod.ext (Finsupp.ext fun m ↦ ?_) (by simp [optionFinsuppEquiv])
  simp only [optionFinsuppEquiv, LinearEquiv.coe_mk]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

@[simp, grind =] theorem toFinsupp_c (b : B) :
    toFinsupp (c b) = (0, b) := by
  rw [toFinsupp, LinearEquiv.trans_apply, c_def, TensorProduct.equivFinsuppOfBasisRight_apply_tmul,
    ← Virasoro.basis_none, Module.Basis.repr_self, Finsupp.mapRange_single]
  refine Prod.ext (Finsupp.ext fun m ↦ ?_) (by simp [optionFinsuppEquiv])
  simp [optionFinsuppEquiv]

/-- Inverse of `toFinsupp`: reconstructs an element of `LoopVirasoro B` from its mode and central
coefficients. -/
theorem toFinsupp_symm_apply (p : (ℤ →₀ B) × B) :
    toFinsupp.symm p = p.1.sum d + c p.2 := by
  rw [toFinsupp, LinearEquiv.symm_trans_apply, optionFinsuppEquiv_symm_apply, map_add,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index (by simp),
    Virasoro.basis_none, c_def]
  congr 1
  rw [Finsupp.sum_embDomain]
  exact Finsupp.sum_congr fun n _ ↦ by simp [someEmb, d_def]

/-- Linear functional extracting the `n`-th Witt mode coefficient (`n ∈ ℤ`) in `B`. -/
noncomputable def modeCoeff (n : ℤ) : LoopVirasoro B →ₗ[ℂ] B where
  toFun x := (toFinsupp x).1 n
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Linear functional extracting the central coefficient in `B`. -/
noncomputable def centralCoeff : LoopVirasoro B →ₗ[ℂ] B :=
  (LinearMap.snd ℂ (ℤ →₀ B) B).comp toFinsupp.toLinearMap

@[simp, grind =] theorem modeCoeff_d (m n : ℤ) (b : B) :
    modeCoeff m (d n b) = if m = n then b else 0 := by
  simp only [modeCoeff, LinearMap.coe_mk, AddHom.coe_mk, toFinsupp_d]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

@[simp, grind =] theorem modeCoeff_c (n : ℤ) (b : B) : modeCoeff n (c b) = 0 := by
  simp [modeCoeff]

@[simp, grind =] theorem centralCoeff_d (n : ℤ) (b : B) : centralCoeff (d n b) = 0 := by
  simp [centralCoeff]

@[simp, grind =] theorem centralCoeff_c (b : B) : centralCoeff (c b) = b := by
  simp [centralCoeff]

theorem modeCoeff_d₁ (m n : ℤ) :
    modeCoeff m (d₁ B n) = if m = n then 1 else 0 := by
  rw [d₁_def, modeCoeff_d]

theorem centralCoeff_d₁ (n : ℤ) : centralCoeff (d₁ B n) = 0 := by
  rw [d₁_def, centralCoeff_d]

theorem modeCoeff_c₁ (n : ℤ) : modeCoeff n (c₁ B) = 0 := by
  rw [c₁_def, modeCoeff_c]

theorem centralCoeff_c₁ : centralCoeff (c₁ B) = 1 := by
  rw [c₁_def, centralCoeff_c]

/-- Relates `modeCoeff` to the first coordinate of `toFinsupp`. -/
theorem modeCoeff_eq_toFinsupp (x : LoopVirasoro B) (n : ℤ) :
    modeCoeff n x = (toFinsupp x).1 n := by rfl

/-- Relates `centralCoeff` to the second coordinate of `toFinsupp`. -/
theorem centralCoeff_eq_toFinsupp (x : LoopVirasoro B) :
    centralCoeff x = (toFinsupp x).2 := by rfl

/-- Every element of `LoopVirasoro B` decomposes uniquely into a finite sum of modes plus a
central term. -/
theorem eq_sum_d_add_c (x : LoopVirasoro B) :
    x = (toFinsupp x).1.sum d + c (centralCoeff x) := by
  conv_lhs => rw [← toFinsupp.symm_apply_apply x]
  rw [toFinsupp_symm_apply, centralCoeff_eq_toFinsupp]

/-- Extensionality for `LoopVirasoro B` in terms of `modeCoeff` and `centralCoeff`. -/
@[ext] theorem ext {x y : LoopVirasoro B}
    (hm : ∀ n : ℤ, modeCoeff n x = modeCoeff n y)
    (hc : centralCoeff x = centralCoeff y) : x = y :=
  toFinsupp.injective (Prod.ext (Finsupp.ext hm) hc)

/-- Two `ℂ`-linear maps out of `LoopVirasoro B` agree if they agree on all `d n b` and `c b`. -/
theorem linearMap_ext_d_c {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : LoopVirasoro B →ₗ[ℂ] M}
    (hd : ∀ n : ℤ, ∀ b : B, f (d n b) = g (d n b))
    (hc : ∀ b : B, f (c b) = g (c b)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_sum_d_add_c x]
  simp only [map_add, Finsupp.sum, map_sum, hc]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ hd n _

end Coordinates

/-! ### 3. Triangular Decomposition and Generation -/

section Triangular

variable {B : Type*} [CommRing B] [Algebra ℂ B]

private lemma modeCoeff_lie_eq_zero {x y : LoopVirasoro B} {k : ℤ}
    (h : ∀ m ∈ (toFinsupp x).1.support, ∀ n ∈ (toFinsupp y).1.support, m + n ≠ k ∨ n = m) :
    modeCoeff k ⁅x, y⁆ = 0 := by
  conv_lhs => rw [eq_sum_d_add_c x, eq_sum_d_add_c y]
  rw [add_lie, lie_add, lie_add, lie_c_left, lie_c_right, lie_c_right, add_zero, add_zero,
    Finsupp.sum, Finsupp.sum, _root_.sum_lie, add_zero, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [_root_.lie_sum, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [lie_d, map_add, map_zsmul, modeCoeff_d]
  have hc0 : modeCoeff k (if m + n = 0 then
      algebraMap ℚ ℂ (Virasoro.centralCoeff m) • c ((toFinsupp x).1 m * (toFinsupp y).1 n)
      else 0) = 0 := by
    split_ifs <;> simp
  rw [hc0, add_zero]
  rcases h m hm n hn with hne | rfl
  · simp [hne.symm]
  · simp

private lemma centralCoeff_lie_eq_zero {x y : LoopVirasoro B}
    (h : ∀ m ∈ (toFinsupp x).1.support, m = 0 ∨ (toFinsupp y).1 (-m) = 0) :
    centralCoeff ⁅x, y⁆ = 0 := by
  conv_lhs => rw [eq_sum_d_add_c x, eq_sum_d_add_c y]
  rw [add_lie, lie_add, lie_add, lie_c_left, lie_c_right, lie_c_right, add_zero, add_zero,
    Finsupp.sum, Finsupp.sum, _root_.sum_lie, add_zero, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [_root_.lie_sum, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [lie_d, map_add, map_zsmul, centralCoeff_d, smul_zero, zero_add]
  split_ifs with hmn
  · rw [map_smul, centralCoeff_c]
    rcases h m hm with rfl | hy
    · simp
    · have hnm : n = -m := by omega
      subst hnm
      simp [hy]
  · simp

private lemma bracket_eq_zero_of_modeCoeff_ne_zero {x y : LoopVirasoro B}
    (hx : ∀ n : ℤ, n ≠ 0 → modeCoeff n x = 0) (hy : ∀ n : ℤ, n ≠ 0 → modeCoeff n y = 0) :
    ⁅x, y⁆ = 0 := by
  refine ext (fun k ↦ modeCoeff_lie_eq_zero fun m hm n hn ↦ Or.inr ?_)
    (centralCoeff_lie_eq_zero fun m hm ↦ Or.inl ?_)
  · have hm0 : m = 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m h)
    have hn0 : n = 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy n h)
    omega
  · exact by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m h)

private lemma bracket_modeCoeff_and_centralCoeff_of_nonneg {x y : LoopVirasoro B}
    (hx : ∀ n : ℤ, n < 0 → modeCoeff n x = 0) (hy : ∀ n : ℤ, n < 0 → modeCoeff n y = 0) :
    (∀ k : ℤ, k ≤ 0 → modeCoeff k ⁅x, y⁆ = 0) ∧ centralCoeff ⁅x, y⁆ = 0 := by
  refine ⟨fun k hk ↦ modeCoeff_lie_eq_zero fun m hm n hn ↦ ?_,
    centralCoeff_lie_eq_zero fun m hm ↦ ?_⟩
  · have hm0 : 0 ≤ m := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m (by omega))
    have hn0 : 0 ≤ n := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy n (by omega))
    by_cases hmn : m + n = k
    · exact Or.inr (by omega)
    · exact Or.inl hmn
  · have hm0 : 0 ≤ m := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m (by omega))
    rcases eq_or_lt_of_le hm0 with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (hy (-m) (by omega))

variable (B)

/-- The negative triangular Lie subalgebra `Vir_B^- = Vir^- ⊗ B`. -/
noncomputable def negSubalgebra : LieSubalgebra ℂ (LoopVirasoro B) where
  carrier := {x | (∀ n : ℤ, 0 ≤ n → modeCoeff n x = 0) ∧ centralCoeff x = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' hx hy := ⟨fun n hn ↦ by simp [hx.1 n hn, hy.1 n hn], by simp [hx.2, hy.2]⟩
  smul_mem' _ {_} hx := ⟨fun n hn ↦ by simp [hx.1 n hn], by simp [hx.2]⟩
  lie_mem' hx hy :=
    ⟨fun k hk ↦ modeCoeff_lie_eq_zero fun m hm n hn ↦ Or.inl <| by
      have : m < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
      have : n < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy.1 n (by omega))
      omega,
    centralCoeff_lie_eq_zero fun m hm ↦ Or.inr <|
      hy.1 (-m) (by
        have : m < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
        omega)⟩

/-- The degree-zero abelian Cartan Lie subalgebra `Vir_B^0 = Vir^0 ⊗ B`. -/
noncomputable def zeroSubalgebra : LieSubalgebra ℂ (LoopVirasoro B) where
  carrier := {x | ∀ n : ℤ, n ≠ 0 → modeCoeff n x = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' _ {_} hx n hn := by simp [hx n hn]
  lie_mem' hx hy := by
    rw [bracket_eq_zero_of_modeCoeff_ne_zero hx hy]
    intro _ _; simp

/-- The positive triangular Lie subalgebra `Vir_B^+ = Vir^+ ⊗ B`. -/
noncomputable def posSubalgebra : LieSubalgebra ℂ (LoopVirasoro B) where
  carrier := {x | (∀ n : ℤ, n ≤ 0 → modeCoeff n x = 0) ∧ centralCoeff x = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' hx hy := ⟨fun n hn ↦ by simp [hx.1 n hn, hy.1 n hn], by simp [hx.2, hy.2]⟩
  smul_mem' _ {_} hx := ⟨fun n hn ↦ by simp [hx.1 n hn], by simp [hx.2]⟩
  lie_mem' hx hy := bracket_modeCoeff_and_centralCoeff_of_nonneg
    (fun n hn ↦ hx.1 n (le_of_lt hn)) (fun n hn ↦ hy.1 n (le_of_lt hn))

/-- The Borel Lie subalgebra `Vir_B^0 ⊕ Vir_B^+`. -/
noncomputable def borelSubalgebra : LieSubalgebra ℂ (LoopVirasoro B) where
  carrier := {x | ∀ n : ℤ, n < 0 → modeCoeff n x = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' _ {_} hx n hn := by simp [hx n hn]
  lie_mem' hx hy n hn := (bracket_modeCoeff_and_centralCoeff_of_nonneg hx hy).1 n (le_of_lt hn)

variable {B}

@[grind =] theorem mem_negSubalgebra {x : LoopVirasoro B} :
    x ∈ negSubalgebra B ↔ (∀ n : ℤ, 0 ≤ n → modeCoeff n x = 0) ∧ centralCoeff x = 0 := by rfl

@[grind =] theorem mem_zeroSubalgebra {x : LoopVirasoro B} :
    x ∈ zeroSubalgebra B ↔ ∀ n : ℤ, n ≠ 0 → modeCoeff n x = 0 := by rfl

@[grind =] theorem mem_posSubalgebra {x : LoopVirasoro B} :
    x ∈ posSubalgebra B ↔ (∀ n : ℤ, n ≤ 0 → modeCoeff n x = 0) ∧ centralCoeff x = 0 := by rfl

@[grind =] theorem mem_borelSubalgebra {x : LoopVirasoro B} :
    x ∈ borelSubalgebra B ↔ ∀ n : ℤ, n < 0 → modeCoeff n x = 0 := by rfl

/-- `d n b` lies in `negSubalgebra B` whenever `n < 0`. -/
theorem d_mem_negSubalgebra {n : ℤ} (hn : n < 0) (b : B) : d n b ∈ negSubalgebra B :=
  ⟨fun m hm ↦ by simp [show m ≠ n by omega], centralCoeff_d n b⟩

@[simp, grind =] theorem d_mem_negSubalgebra_iff [Nontrivial B] (n : ℤ) :
    d₁ B n ∈ negSubalgebra B ↔ n < 0 :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : B) ≠ 0) (by simpa [d₁_def] using h.1 n (by omega)),
    fun hn ↦ d_mem_negSubalgebra hn 1⟩

/-- `d n b` lies in `posSubalgebra B` whenever `0 < n`. -/
theorem d_mem_posSubalgebra {n : ℤ} (hn : 0 < n) (b : B) : d n b ∈ posSubalgebra B :=
  ⟨fun m hm ↦ by simp [show m ≠ n by omega], centralCoeff_d n b⟩

@[simp, grind =] theorem d_mem_posSubalgebra_iff [Nontrivial B] (n : ℤ) :
    d₁ B n ∈ posSubalgebra B ↔ 0 < n :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : B) ≠ 0) (by simpa [d₁_def] using h.1 n (by omega)),
    fun hn ↦ d_mem_posSubalgebra hn 1⟩

/-- `d n b` lies in `borelSubalgebra B` whenever `0 ≤ n`. -/
theorem d_mem_borelSubalgebra {n : ℤ} (hn : 0 ≤ n) (b : B) : d n b ∈ borelSubalgebra B :=
  fun m hm ↦ by simp [show m ≠ n by omega]

@[simp, grind =] theorem d_mem_borelSubalgebra_iff [Nontrivial B] (n : ℤ) :
    d₁ B n ∈ borelSubalgebra B ↔ 0 ≤ n :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : B) ≠ 0) (by simpa [d₁_def] using h n (by omega)),
    fun hn ↦ d_mem_borelSubalgebra hn 1⟩

@[simp] theorem d_zero_mem_zeroSubalgebra (b : B) : d 0 b ∈ zeroSubalgebra B :=
  fun m hm ↦ by simp [hm]

@[simp] theorem c_mem_zeroSubalgebra (b : B) : c b ∈ zeroSubalgebra B :=
  fun _ _ ↦ by simp

@[simp] theorem c_mem_borelSubalgebra (b : B) : c b ∈ borelSubalgebra B :=
  fun _ _ ↦ by simp

variable (B)

@[simp] theorem d₁_zero_mem_zeroSubalgebra : d₁ B 0 ∈ zeroSubalgebra B :=
  d_zero_mem_zeroSubalgebra 1

@[simp] theorem c₁_mem_zeroSubalgebra : c₁ B ∈ zeroSubalgebra B :=
  c_mem_zeroSubalgebra 1

@[simp] theorem c₁_mem_borelSubalgebra : c₁ B ∈ borelSubalgebra B :=
  c_mem_borelSubalgebra 1

@[simp] theorem zeroSubalgebra_le_borelSubalgebra : zeroSubalgebra B ≤ borelSubalgebra B :=
  fun _ hx n hn ↦ hx n (ne_of_lt hn)

@[simp] theorem posSubalgebra_le_borelSubalgebra : posSubalgebra B ≤ borelSubalgebra B :=
  fun _ hx n hn ↦ hx.1 n (le_of_lt hn)

/-- The degree-zero Cartan subalgebra `zeroSubalgebra B` is abelian. -/
instance instIsLieAbelianZeroSubalgebra : IsLieAbelian (zeroSubalgebra B) where
  trivial x y := Subtype.ext (bracket_eq_zero_of_modeCoeff_ne_zero x.2 y.2)

/-- As `ℂ`-submodules, `borelSubalgebra B = zeroSubalgebra B ⊔ posSubalgebra B`. -/
theorem borelSubalgebra_toSubmodule :
    (borelSubalgebra B : Submodule ℂ (LoopVirasoro B)) =
      (zeroSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
        (posSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
  refine le_antisymm ?_ (sup_le (zeroSubalgebra_le_borelSubalgebra B)
    (posSubalgebra_le_borelSubalgebra B))
  intro x hx
  let xZero : LoopVirasoro B := d 0 (modeCoeff 0 x) + c (centralCoeff x)
  refine Submodule.mem_sup.mpr ⟨xZero,
    add_mem (d_zero_mem_zeroSubalgebra _) (c_mem_zeroSubalgebra _),
    x - xZero, ⟨fun n hn ↦ ?_, by simp [xZero]⟩, add_sub_cancel xZero x⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [xZero]
  · simp [xZero, hx n (by omega), hn0]

/-- The submodules `zeroSubalgebra B` and `posSubalgebra B` are disjoint. -/
theorem disjoint_zeroSubalgebra_posSubalgebra :
    Disjoint (zeroSubalgebra B : Submodule ℂ (LoopVirasoro B))
      (posSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
  rw [Submodule.disjoint_def]; intro x hxZero hxPos
  refine ext (fun n ↦ ?_) hxPos.2
  by_cases hn : n = 0
  · subst hn; exact hxPos.1 0 le_rfl
  · exact hxZero n hn

/-- `negSubalgebra B` and `borelSubalgebra B` are complementary `ℂ`-submodules of
`LoopVirasoro B`. -/
theorem isCompl_negSubalgebra_borelSubalgebra :
    IsCompl (negSubalgebra B : Submodule ℂ (LoopVirasoro B))
      (borelSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hxn hxb
    refine ext (fun n ↦ ?_) hxn.2
    by_cases hn : n < 0
    · exact hxb n hn
    · exact hxn.1 n (by omega)
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let xneg : LoopVirasoro B := toFinsupp.symm ((toFinsupp x).1.filter (· < 0), 0)
    have hxneg_mode (n : ℤ) : modeCoeff n xneg = if n < 0 then modeCoeff n x else 0 := by
      simp [xneg, modeCoeff_eq_toFinsupp, Finsupp.filter_apply]
    have hxneg_cent : centralCoeff xneg = 0 := by
      simp [xneg, centralCoeff_eq_toFinsupp]
    refine Submodule.mem_sup.mpr ⟨xneg, ⟨fun n hn ↦ by simp [hxneg_mode, show ¬ n < 0 by omega],
      hxneg_cent⟩, x - xneg, fun n hn ↦ by simp [hxneg_mode, hn], add_sub_cancel xneg x⟩

/-- `negSubalgebra B` and `borelSubalgebra B` span `LoopVirasoro B`. -/
theorem negSubalgebra_sup_borelSubalgebra_eq_top :
    (negSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
      (borelSubalgebra B : Submodule ℂ (LoopVirasoro B)) = ⊤ :=
  (isCompl_negSubalgebra_borelSubalgebra B).sup_eq_top

variable {B} in
/-- The derived bracket of `borelSubalgebra B` lands in `posSubalgebra B`. -/
theorem bracket_borel_mem_pos {x y : LoopVirasoro B}
    (hx : x ∈ borelSubalgebra B) (hy : y ∈ borelSubalgebra B) :
    ⁅x, y⁆ ∈ posSubalgebra B :=
  bracket_modeCoeff_and_centralCoeff_of_nonneg hx hy

private lemma inv_natCast_smul_zsmul {M : Type*} [AddCommGroup M] [Module ℂ M]
    {a : ℤ} (ha : a ≠ 0) (v : M) : ((a : ℂ)⁻¹) • (a • v) = v := by
  rw [← Int.cast_smul_eq_zsmul ℂ a v, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr ha),
    one_smul]

private lemma d_pos_mem_lieSpan_one_two (b : B) :
    ∀ n : ℕ, d ((n : ℤ) + 1) b ∈
      LieSubalgebra.lieSpan ℂ (LoopVirasoro B) {x | ∃ a : B, x = d 1 a ∨ x = d 2 a} := by
  set S := LieSubalgebra.lieSpan ℂ (LoopVirasoro B) {x | ∃ a : B, x = d 1 a ∨ x = d 2 a}
  have h1_one : d₁ B 1 ∈ S := LieSubalgebra.subset_lieSpan ⟨1, Or.inl rfl⟩
  have h1 : d 1 b ∈ S := LieSubalgebra.subset_lieSpan ⟨b, Or.inl rfl⟩
  have h2 : d 2 b ∈ S := LieSubalgebra.subset_lieSpan ⟨b, Or.inr rfl⟩
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simpa using h2
    | succ k =>
      have hne : (1 : ℤ) + ((k : ℤ) + 2) ≠ 0 := by omega
      have hnz : (k : ℤ) + 1 ≠ 0 := by omega
      have hbr : ⁅d₁ B 1, d ((k : ℤ) + 2) b⁆ = ((k : ℤ) + 1) • d ((k : ℤ) + 3) b := by
        simp only [lie_d₁_d, hne, ↓reduceIte, add_zero]
        rw [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by omega,
          show (1 : ℤ) + ((k : ℤ) + 2) = (k : ℤ) + 3 by omega]
      have hmem : d ((k : ℤ) + 3) b ∈ S := by
        rw [← inv_natCast_smul_zsmul hnz (d ((k : ℤ) + 3) b), ← hbr]
        exact S.smul_mem _ (S.lie_mem h1_one (by simpa [add_assoc] using ih))
      simpa [add_assoc] using hmem

/-- The positive subalgebra `posSubalgebra B` is generated as a `ℂ`-Lie subalgebra by
`{d 1 b, d 2 b : b ∈ B}`. -/
theorem posSubalgebra_eq_lieSpan_one_two :
    posSubalgebra B =
      LieSubalgebra.lieSpan ℂ (LoopVirasoro B) {x | ∃ b : B, x = d 1 b ∨ x = d 2 b} := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.mpr ?_)
  · intro x hx
    rw [eq_sum_d_add_c x, hx.2, c_zero, add_zero, Finsupp.sum]
    refine sum_mem fun m hm ↦ ?_
    have hm_pos : 0 < m := by_contra fun h ↦
      (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
    rw [show m = ((m - 1).toNat : ℤ) + 1 by omega]
    exact d_pos_mem_lieSpan_one_two B _ (m - 1).toNat
  · rintro _ ⟨b, rfl | rfl⟩
    · exact d_mem_posSubalgebra (by omega) b
    · exact d_mem_posSubalgebra (by omega) b

end Triangular

/-! ### 4. Weight Spaces, Weight Modules, and Highest/Lowest Weight Modules -/

section WeightModules

variable (B : Type*) [CommRing B] [Algebra ℂ B]
variable (V : Type*) [AddCommGroup V] [Module ℂ V]
  [LieRingModule (LoopVirasoro B) V] [LieModule ℂ (LoopVirasoro B) V]

/-- The `μ`-weight space of a `LoopVirasoro B`-module `V`, defined as the `μ`-eigenspace of
`d₁ B 0 = d_0 ⊗ 1`. -/
noncomputable def weightSpace (μ : ℂ) : Submodule ℂ V :=
  (LieModule.toEnd ℂ (LoopVirasoro B) V (d₁ B 0)).eigenspace μ

variable {B V}

/-- Definitional formula for `weightSpace B V μ`. -/
theorem weightSpace_def (μ : ℂ) :
    weightSpace B V μ = (LieModule.toEnd ℂ (LoopVirasoro B) V (d₁ B 0)).eigenspace μ := by rfl

@[simp, grind =] theorem mem_weightSpace_iff {v : V} {μ : ℂ} :
    v ∈ weightSpace B V μ ↔ ⁅d₁ B 0, v⁆ = μ • v := by
  rw [weightSpace_def, Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]

variable (B V)

/-- A `LoopVirasoro B`-module `V` is a **weight module** if `d₁ B 0` acts diagonalizably on `V`,
i.e. `⨆ μ : ℂ, weightSpace B V μ = ⊤`. -/
def IsWeightModule : Prop := ⨆ μ : ℂ, weightSpace B V μ = ⊤

variable {V}

/-- A vector `v : V` is a **highest weight vector** if it is a nonzero weight vector annihilated
by `posSubalgebra B`. -/
def IsHighestWeightVector (v : V) : Prop :=
  v ≠ 0 ∧ (∃ μ : ℂ, v ∈ weightSpace B V μ) ∧ ∀ x ∈ posSubalgebra B, ⁅x, v⁆ = 0

variable (V)

/-- A `LoopVirasoro B`-module `V` is a **highest weight module** if it contains a highest weight
vector. -/
def IsHighestWeightModule : Prop := ∃ v : V, IsHighestWeightVector B v

variable {V}

/-- A vector `v : V` is a **lowest weight vector** if it is a nonzero weight vector annihilated
by `negSubalgebra B`. -/
def IsLowestWeightVector (v : V) : Prop :=
  v ≠ 0 ∧ (∃ μ : ℂ, v ∈ weightSpace B V μ) ∧ ∀ x ∈ negSubalgebra B, ⁅x, v⁆ = 0

variable (V)

/-- A `LoopVirasoro B`-module `V` is a **lowest weight module** if it contains a lowest weight
vector. -/
def IsLowestWeightModule : Prop := ∃ v : V, IsLowestWeightVector B v

section

variable {B V}

/-- Characterization of `IsWeightModule B V`. -/
theorem isWeightModule_iff : IsWeightModule B V ↔ ⨆ μ : ℂ, weightSpace B V μ = ⊤ := by rfl

/-- Characterization of `IsHighestWeightVector B v`. -/
theorem isHighestWeightVector_iff {v : V} :
    IsHighestWeightVector B v ↔
      v ≠ 0 ∧ (∃ μ : ℂ, v ∈ weightSpace B V μ) ∧ ∀ x ∈ posSubalgebra B, ⁅x, v⁆ = 0 := by rfl

theorem IsHighestWeightVector.ne_zero {v : V} (hv : IsHighestWeightVector B v) : v ≠ 0 := hv.1

theorem IsHighestWeightVector.exists_mem_weightSpace {v : V} (hv : IsHighestWeightVector B v) :
    ∃ μ : ℂ, v ∈ weightSpace B V μ := hv.2.1

theorem IsHighestWeightVector.lie_eq_zero_of_mem_pos {v : V} (hv : IsHighestWeightVector B v)
    {x : LoopVirasoro B} (hx : x ∈ posSubalgebra B) : ⁅x, v⁆ = 0 := hv.2.2 x hx

/-- Characterization of `IsHighestWeightModule B V`. -/
theorem isHighestWeightModule_iff :
    IsHighestWeightModule B V ↔ ∃ v : V, IsHighestWeightVector B v := by rfl

/-- Characterization of `IsLowestWeightVector B v`. -/
theorem isLowestWeightVector_iff {v : V} :
    IsLowestWeightVector B v ↔
      v ≠ 0 ∧ (∃ μ : ℂ, v ∈ weightSpace B V μ) ∧ ∀ x ∈ negSubalgebra B, ⁅x, v⁆ = 0 := by rfl

/-- Characterization of `IsLowestWeightModule B V`. -/
theorem isLowestWeightModule_iff :
    IsLowestWeightModule B V ↔ ∃ v : V, IsLowestWeightVector B v := by rfl

end

/-- The weight spaces of `V` form an independent family of `ℂ`-submodules. -/
theorem iSupIndep_weightSpace : iSupIndep (fun μ : ℂ ↦ weightSpace B V μ) :=
  (LieModule.toEnd ℂ (LoopVirasoro B) V (d₁ B 0)).eigenspaces_iSupIndep

/-- A `LoopVirasoro B`-module is a weight module if and only if it decomposes internally as the
direct sum of its weight spaces. -/
theorem isWeightModule_iff_isInternal :
    IsWeightModule B V ↔ DirectSum.IsInternal (fun μ : ℂ ↦ weightSpace B V μ) :=
  ⟨fun h ↦ DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace B V) h,
   fun h ↦ h.submodule_iSup_eq_top⟩

variable {B V}

/-- If `x : LoopVirasoro B` is homogeneous of `d₁ B 0`-weight `ν` and `v` has weight `μ`, then
`⁅x, v⁆` has weight `μ + ν`. -/
theorem lie_mem_weightSpace {x : LoopVirasoro B} {ν μ : ℂ} {v : V}
    (hx : ⁅d₁ B 0, x⁆ = ν • x) (hv : v ∈ weightSpace B V μ) :
    ⁅x, v⁆ ∈ weightSpace B V (μ + ν) := by
  rw [mem_weightSpace_iff] at hv ⊢
  rw [leibniz_lie, hx, hv, smul_lie, lie_smul, add_smul, add_comm]

/-- Acting by `d n b` shifts weight spaces by `n`. -/
theorem lie_d_mem_weightSpace {n : ℤ} {b : B} {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ) :
    ⁅d n b, v⁆ ∈ weightSpace B V (μ + n) :=
  lie_mem_weightSpace (by rw [lie_d₁_zero_d, Int.cast_smul_eq_zsmul]) hv

/-- Acting by `c b` preserves each weight space. -/
theorem lie_c_mem_weightSpace {b : B} {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ) :
    ⁅c b, v⁆ ∈ weightSpace B V μ := by
  simpa using lie_mem_weightSpace (ν := 0) (by simp) hv

/-- Acting by any element of `zeroSubalgebra B` preserves each weight space. -/
theorem lie_zeroSubalgebra_mem_weightSpace {x : LoopVirasoro B} (hx : x ∈ zeroSubalgebra B)
    {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ) :
    ⁅x, v⁆ ∈ weightSpace B V μ := by
  have hcomm : ⁅d₁ B 0, x⁆ = 0 := by
    have h0 := (instIsLieAbelianZeroSubalgebra B).trivial
      ⟨d₁ B 0, d₁_zero_mem_zeroSubalgebra B⟩ ⟨x, hx⟩
    exact congrArg Subtype.val h0
  simpa using lie_mem_weightSpace (ν := 0) (by simp [hcomm]) hv

/-- A nonzero weight vector is a highest weight vector if and only if it is annihilated by
`d 1 b` and `d 2 b` for all `b : B`. -/
theorem isHighestWeightVector_iff_d_one_two {v : V} :
    IsHighestWeightVector B v ↔
      v ≠ 0 ∧ (∃ μ : ℂ, v ∈ weightSpace B V μ) ∧
        (∀ b : B, ⁅d 1 b, v⁆ = 0 ∧ ⁅d 2 b, v⁆ = 0) := by
  refine ⟨fun ⟨hne, hwt, hpos⟩ ↦ ⟨hne, hwt, fun b ↦
    ⟨hpos _ (d_mem_posSubalgebra (by omega) b), hpos _ (d_mem_posSubalgebra (by omega) b)⟩⟩,
    fun ⟨hne, hwt, hd⟩ ↦ ⟨hne, hwt, ?_⟩⟩
  let ann : LieSubalgebra ℂ (LoopVirasoro B) :=
    { carrier := {x | ⁅x, v⁆ = 0}
      zero_mem' := zero_lie v
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [add_lie, hx, hy, add_zero]
      smul_mem' := fun r x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [smul_lie, hx, smul_zero]
      lie_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_self] }
  have hle : posSubalgebra B ≤ ann := by
    rw [posSubalgebra_eq_lieSpan_one_two, LieSubalgebra.lieSpan_le]
    rintro _ ⟨b, rfl | rfl⟩
    · exact (hd b).1
    · exact (hd b).2
  exact fun x hx ↦ hle hx

/-- Lie module homomorphisms preserve weight spaces. -/
theorem lieModuleHom_map_mem_weightSpace {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopVirasoro B) W] [LieModule ℂ (LoopVirasoro B) W]
    (f : V →ₗ⁅ℂ,LoopVirasoro B⁆ W) {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ) :
    f v ∈ weightSpace B W μ := by
  rw [mem_weightSpace_iff] at hv ⊢
  rw [← f.map_lie, hv, map_smul]

/-- Quotient maps by a Lie submodule preserve weight spaces. -/
theorem quotient_mk_mem_weightSpace (N : LieSubmodule ℂ (LoopVirasoro B) V)
    {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ) :
    LieSubmodule.Quotient.mk' N v ∈ weightSpace B (V ⧸ N) μ :=
  lieModuleHom_map_mem_weightSpace (LieSubmodule.Quotient.mk' N) hv

/-- If a finite sum of weight vectors with distinct weights belongs to a Lie submodule `N`, then
every summand already belongs to `N`. -/
theorem mem_weightSpace_component_of_mem_lieSubmodule (N : LieSubmodule ℂ (LoopVirasoro B) V)
    {s : Finset ℂ} {f : ℂ → V} (hf : ∀ μ ∈ s, f μ ∈ weightSpace B V μ)
    (hsum : (∑ μ ∈ s, f μ) ∈ N) : ∀ μ ∈ s, f μ ∈ N := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => intro μ hμ; simp at hμ
  | @insert μ₀ s hμ₀ ih =>
    have hf' : ∀ μ ∈ s, f μ ∈ weightSpace B V μ := fun μ hμ ↦ hf μ (Finset.mem_insert_of_mem hμ)
    have h0 : f μ₀ ∈ weightSpace B V μ₀ := hf μ₀ (Finset.mem_insert_self μ₀ s)
    have hshift_mem : ⁅d₁ B 0, ∑ μ ∈ insert μ₀ s, f μ⁆ - μ₀ • (∑ μ ∈ insert μ₀ s, f μ) ∈ N :=
      N.sub_mem (N.lie_mem hsum) (N.smul_mem μ₀ hsum)
    have hshift_eq : ⁅d₁ B 0, ∑ μ ∈ insert μ₀ s, f μ⁆ - μ₀ • (∑ μ ∈ insert μ₀ s, f μ) =
        ∑ μ ∈ s, (μ - μ₀) • f μ := by
      rw [Finset.sum_insert hμ₀, lie_add, smul_add, _root_.lie_sum, Finset.smul_sum,
        mem_weightSpace_iff.mp h0, add_sub_add_comm, sub_self, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [mem_weightSpace_iff.mp (hf' μ hμ), sub_smul]
    rw [hshift_eq] at hshift_mem
    have hs_scaled := ih (fun μ hμ ↦ Submodule.smul_mem _ _ (hf' μ hμ)) hshift_mem
    have hs_mem : ∀ μ ∈ s, f μ ∈ N := fun μ hμ ↦ by
      have hne : μ - μ₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hμ₀ (h ▸ hμ)
      simpa [hne, smul_smul] using N.smul_mem (μ - μ₀)⁻¹ (hs_scaled μ hμ)
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · rw [Finset.sum_insert hμ₀] at hsum
      simpa using N.sub_mem hsum (N.sum_mem fun ν hν ↦ hs_mem ν hν)
    · exact hs_mem μ hμs

end WeightModules

end Papers.arxiv_2112_13525
