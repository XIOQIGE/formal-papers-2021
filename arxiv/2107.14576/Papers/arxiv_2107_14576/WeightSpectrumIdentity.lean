module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "On weight spectrum of
   linear codes", arXiv:2107.14576 (v1), https://arxiv.org/abs/2107.14576, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Weight Spectrum Identities and Generalized MacWilliams Formulas

This module formalizes Section 2 of Vladimir N. Potapov, *On weight spectrum of linear codes*
(`arXiv:2107.14576v1`), together with the discrete Fourier transform and Hamming weight-shell
sums over finite rings and finite fields needed throughout the paper.

## Main declarations

* `Papers.arxiv_2107_14576.weightSum`: Hamming weight-shell sum
  $A_k[f] = \sum_{\mathrm{wt}(x)=k} f(x)$.
* `Papers.arxiv_2107_14576.dotChar`, `Papers.arxiv_2107_14576.dotCharEquiv`,
  `Papers.arxiv_2107_14576.fourierTransform`, `Papers.arxiv_2107_14576.binaryFourierTransform`:
  normalized discrete Fourier transform $\widehat{f}$ on $\iota \to R$ and its real binary
  specialization.
* `Papers.arxiv_2107_14576.macWilliams_dual_weightDistribution` (`eqMW`): MacWilliams identity in
  Krawtchouk form expressing $|V^\perp|\,|\mathcal{A}_k(V)|$ via dual weight distributions.
* `Papers.arxiv_2107_14576.weightSum_fourierTransform_eq` (`c:eqMW`),
  `Papers.arxiv_2107_14576.generating_weightSum_fourierTransform` (`eqMW2`),
  `Papers.arxiv_2107_14576.generating_krawtchouk` (`eqMW4`):
  functional MacWilliams identities and Krawtchouk generating polynomial.
* `Papers.arxiv_2107_14576.sum_krawtchouk_eq` (`propKr`),
  `Papers.arxiv_2107_14576.krawtchouk_mul_weightShell_comm` (`eqMW3`):
  Krawtchouk column sum and weight-shell reciprocity.
* `Papers.arxiv_2107_14576.leontev_functional_identity` (`lemLeo`),
  `Papers.arxiv_2107_14576.leontev_subspace_identity` (`corLeont0`),
  `Papers.arxiv_2107_14576.leontev_binary_subspace_identity` (`eqLeont`):
  generalized and binary Leont'ev weight-spectrum identities.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2107.14576v1`):
* ``: `macWilliams_dual_weightDistribution`.
* ``: `TauCeti.krawtchouk_def`.
* ``: `weightSum_fourierTransform_eq`.
* ``: `generating_weightSum_fourierTransform`.
* ``: `generating_krawtchouk`.
* ``: `sum_krawtchouk_mul_card_eq`, `sum_krawtchouk_eq`.
* ``: `krawtchouk_mul_weightShell_comm`, `krawtchouk_mul_card_weightShell_comm`.
* ``: `leontev_functional_identity`.
* ``: `leontev_subspace_identity`.
* ``: `leontev_binary_subspace_identity`.

## Formalization Notes

None for the theorem statements in Section 2 (`main.tex:163` and `main.tex:249` contain minor
typographical slips writing $Q_2^n$ where $Q_q^n$ is intended; the formalization states these
results over arbitrary finite fields).
-/

public section

namespace Papers.arxiv_2107_14576

open Finset Matrix

/-! ### Hamming Weight-Shell Sums -/

section WeightSum

variable {ι R : Type*} [Fintype ι] [Fintype R] [Zero R] [DecidableEq R]

/-- The Hamming weight-$k$ sum $A_k[f] = \sum_{\mathrm{wt}(x)=k} f(x)$ of a complex-valued
function $f$ on $\iota \to R$. -/
@[expose] noncomputable def weightSum (f : (ι → R) → ℂ) (k : ℕ) : ℂ :=
  ∑ x ∈ TauCeti.weightShell ι R k, f x

/-- Definitional unfolding of `weightSum`. -/
theorem weightSum_def (f : (ι → R) → ℂ) (k : ℕ) :
    weightSum f k = ∑ x ∈ TauCeti.weightShell ι R k, f x :=
  rfl

/-- `weightSum` as a sum over all words filtered by `hammingNorm x = k`. -/
theorem weightSum_eq_sum_filter [DecidableEq ι] {k : ℕ}
    [DecidablePred fun x : ι → R ↦ hammingNorm x = k] (f : (ι → R) → ℂ) :
    weightSum f k = ∑ x : ι → R, if hammingNorm x = k then f x else 0 := by
  rw [weightSum_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [TauCeti.mem_weightShell]

/-- `weightSum` vanishes for weights exceeding the code length `Fintype.card ι`. -/
@[simp]
theorem weightSum_eq_zero_of_lt {f : (ι → R) → ℂ} {k : ℕ} (hk : Fintype.card ι < k) :
    weightSum f k = 0 := by
  simp [weightSum_def, TauCeti.weightShell_eq_empty_of_lt ι R hk]

/-- Summing `weightSum f k` over `k = 0, ..., Fintype.card ι` recovers the total sum of `f`. -/
theorem sum_weightSum_eq_sum [DecidableEq ι] (f : (ι → R) → ℂ) :
    ∑ k ∈ range (Fintype.card ι + 1), weightSum f k = ∑ x : ι → R, f x := by
  simp_rw [weightSum_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_biUnion, mem_range, TauCeti.mem_weightShell, mem_univ, iff_true]
    exact ⟨hammingNorm x, Nat.lt_succ_of_le (hammingNorm_le_card_fintype), rfl⟩
  · exact TauCeti.pairwiseDisjoint_weightShell ι R (range (Fintype.card ι + 1) : Set ℕ)

/-- For the indicator function of a set `S`, `weightSum` equals the weight distribution of `S`. -/
@[simp]
theorem weightSum_indicator (S : Set (ι → R)) (k : ℕ) :
    weightSum (S.indicator (1 : (ι → R) → ℂ)) k = ((S.weightDistribution k : ℕ) : ℂ) := by
  classical
  have hS : S.Finite := Set.toFinite S
  rw [weightSum_def, Set.weightDistribution_eq_card_filter hS k]
  have hsub :
      (Finset.univ.filter fun x : ι → R ↦ x ∈ S ∧ hammingNorm x = k) ⊆
        TauCeti.weightShell ι R k := by
    intro x hx
    rw [mem_filter] at hx
    rw [TauCeti.mem_weightShell]
    exact hx.2.2
  rw [← Finset.sum_subset hsub fun x hx hnx ↦ by
    rw [TauCeti.mem_weightShell] at hx
    rw [mem_filter, not_and] at hnx
    have hxS : x ∉ S := fun hmem ↦ hnx (mem_univ x) ⟨hmem, hx⟩
    simp [Set.indicator_of_notMem hxS]]
  have hfilter : Finset.univ.filter (fun x : ι → R ↦ x ∈ S ∧ hammingNorm x = k) =
      hS.toFinset.filter (fun x ↦ hammingNorm x = k) := by
    ext x
    simp
  rw [hfilter, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [mem_filter, Set.Finite.mem_toFinset] at hx
  simp [Set.indicator_of_mem hx.1]

end WeightSum

/-! ### Normalized Discrete Fourier Transform on Finite Rings and Finite Fields -/

section FourierTransform

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Additive character on `ι → R` induced by pairing with `z` via an additive character `ψ`. -/
@[expose] def dotChar (ψ : AddChar R ℂ) (z : ι → R) : AddChar (ι → R) ℂ where
  toFun x := ψ (x ⬝ᵥ z)
  map_zero_eq_one' := by simp [zero_dotProduct]
  map_add_eq_mul' x y := by simp [add_dotProduct, AddChar.map_add_eq_mul]

/-- Evaluation formula for `dotChar`. -/
@[simp, grind =]
theorem dotChar_apply (ψ : AddChar R ℂ) (z x : ι → R) :
    dotChar ψ z x = ψ (x ⬝ᵥ z) :=
  rfl

/-- `dotChar ψ 0` is the trivial additive character. -/
@[simp]
theorem dotChar_zero (ψ : AddChar R ℂ) : dotChar ψ (0 : ι → R) = 0 := by
  ext x
  simp

/-- `dotChar ψ` is additive in the frequency vector `z`. -/
@[simp]
theorem dotChar_add (ψ : AddChar R ℂ) (z₁ z₂ : ι → R) :
    dotChar ψ (z₁ + z₂) = dotChar ψ z₁ + dotChar ψ z₂ := by
  ext x
  simp [dotProduct_add, AddChar.map_add_eq_mul]

/-- `dotChar ψ` commutes with negation in the frequency vector `z`. -/
@[simp]
theorem dotChar_neg (ψ : AddChar R ℂ) (z : ι → R) :
    dotChar ψ (-z) = -dotChar ψ z := by
  ext x
  simp [dotProduct_neg]

/-- When `ψ` is primitive, `z ↦ dotChar ψ z` is injective. -/
theorem dotChar_injective {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) :
    Function.Injective (dotChar (ι := ι) ψ) := by
  classical
  intro z₁ z₂ h
  have hsub : dotChar ψ (z₁ - z₂) = 0 := by
    rw [sub_eq_add_neg, dotChar_add, dotChar_neg, h, add_neg_cancel]
  ext i
  by_contra hne
  have hprim := hψ (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hprim
  have h1 : dotChar ψ (z₁ - z₂) (Pi.single i t) = 1 := by
    rw [hsub]
    rfl
  simp only [dotChar_apply, dotProduct, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact ht (by simpa [mul_comm] using h1)

/-- For a primitive character `ψ` on a finite commutative ring `R`, `dotChar ψ` is an additive
isomorphism `(ι → R) ≃+ AddChar (ι → R) ℂ`. -/
@[expose] noncomputable def dotCharEquiv [DecidableEq ι] [Fintype R] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) : (ι → R) ≃+ AddChar (ι → R) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := dotChar ψ
       map_zero' := dotChar_zero ψ
       map_add' := dotChar_add ψ } : (ι → R) →+ AddChar (ι → R) ℂ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨dotChar_injective hψ, AddChar.card_eq.symm⟩)

@[simp]
theorem dotCharEquiv_apply [DecidableEq ι] [Fintype R] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (z : ι → R) :
    dotCharEquiv hψ z = dotChar ψ z :=
  rfl

variable [Fintype R]

variable (ι R) in
omit [CommRing R] in
/-- The normalization factor $q^{n/2} = \sqrt{|R|^{|\iota|}}$ as a complex number. -/
@[expose] noncomputable def fourierScale : ℂ :=
  ((Real.sqrt ((Fintype.card R : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)

omit [CommRing R] in
theorem fourierScale_def :
    fourierScale ι R = ((Real.sqrt ((Fintype.card R : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) :=
  rfl

theorem fourierScale_ne_zero : fourierScale ι R ≠ 0 := by
  rw [fourierScale_def, Complex.ofReal_ne_zero]
  exact ne_of_gt (Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _))

omit [CommRing R] in
theorem fourierScale_sq :
    fourierScale ι R ^ 2 = ((Fintype.card R : ℂ) ^ Fintype.card ι) := by
  rw [fourierScale_def, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

/-- Normalized discrete Fourier transform $\widehat{f}(z) = q^{-n/2} \sum_x f(x) \psi(x \cdot z)$
on $\iota \to R$ with respect to an additive character $\psi : R \to \mathbb{C}^\times$. -/
@[expose] noncomputable def fourierTransform [DecidableEq ι] (ψ : AddChar R ℂ)
    (f : (ι → R) → ℂ) (z : ι → R) : ℂ :=
  (fourierScale ι R)⁻¹ * ∑ x : ι → R, f x * ψ (x ⬝ᵥ z)

/-- Pointwise evaluation formula for `fourierTransform`. -/
theorem fourierTransform_apply [DecidableEq ι] (ψ : AddChar R ℂ)
    (f : (ι → R) → ℂ) (z : ι → R) :
    fourierTransform ψ f z = (fourierScale ι R)⁻¹ * ∑ x : ι → R, f x * ψ (x ⬝ᵥ z) :=
  rfl

/-- Evaluation of `fourierTransform` at `0`. -/
theorem fourierTransform_apply_zero [DecidableEq ι] (ψ : AddChar R ℂ) (f : (ι → R) → ℂ) :
    fourierTransform ψ f 0 = (fourierScale ι R)⁻¹ * ∑ x : ι → R, f x := by
  simp [fourierTransform_apply]

/-- Bridge between `fourierTransform` and `AddChar.dft`. -/
theorem fourierTransform_eq_inv_scale_mul_dft [DecidableEq ι] (ψ : AddChar R ℂ)
    (f : (ι → R) → ℂ) (z : ι → R) :
    fourierTransform ψ f z = (fourierScale ι R)⁻¹ * AddChar.dft f (dotChar ψ (-z)) := by
  rw [fourierTransform_apply, AddChar.dft_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [smul_eq_mul, mul_comm]

/-- Support cardinality equality between `fourierTransform ψ f` and `AddChar.dft f`. -/
theorem ncard_support_fourierTransform_eq_dft [DecidableEq ι] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (f : (ι → R) → ℂ) :
    (Function.support (fourierTransform ψ f)).ncard = (Function.support (AddChar.dft f)).ncard := by
  have hsupp : Function.support (fourierTransform ψ f) =
      {z : ι → R | dotCharEquiv hψ (-z) ∈ Function.support (AddChar.dft f)} := by
    ext z
    simp [Function.mem_support, fourierTransform_eq_inv_scale_mul_dft, fourierScale_ne_zero]
  rw [hsupp]
  let e : (ι → R) ≃ AddChar (ι → R) ℂ := (Equiv.neg (ι → R)).trans (dotCharEquiv hψ).toEquiv
  have he : {z : ι → R | dotCharEquiv hψ (-z) ∈ Function.support (AddChar.dft f)} =
      e ⁻¹' Function.support (AddChar.dft f) := rfl
  rw [he]
  exact Set.ncard_preimage_of_injective_subset_range e.injective
    (by simp [Set.range_eq_univ.mpr e.surjective])

/-- Involution/inversion formula $\widehat{\widehat{f}}(x) = f(-x)$ for `fourierTransform`. -/
theorem fourierTransform_fourierTransform_apply [DecidableEq ι] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (f : (ι → R) → ℂ) (x : ι → R) :
    fourierTransform ψ (fourierTransform ψ f) x = f (-x) := by
  have h := AddChar.dftInv_dft_apply f (-x)
  rw [AddChar.dftInv_apply] at h
  have hsum : (∑ χ : AddChar (ι → R) ℂ, χ (-x) • AddChar.dft f χ) =
      ∑ z : ι → R, ψ (z ⬝ᵥ x) * AddChar.dft f (dotChar ψ (-z)) := by
    let e : (ι → R) ≃ AddChar (ι → R) ℂ := (Equiv.neg (ι → R)).trans (dotCharEquiv hψ).toEquiv
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [e, smul_eq_mul, dotProduct_comm]
  have hcard : ((Fintype.card (ι → R) : ℕ) : ℂ) = fourierScale ι R ^ 2 := by
    rw [Fintype.card_fun, Nat.cast_pow, fourierScale_sq]
  rw [hsum, smul_eq_mul, hcard] at h
  rw [fourierTransform_apply]
  have hrhs : (fourierScale ι R)⁻¹ * ∑ z : ι → R, fourierTransform ψ f z * ψ (z ⬝ᵥ x) =
      (fourierScale ι R ^ 2)⁻¹ * ∑ z : ι → R, ψ (z ⬝ᵥ x) * AddChar.dft f (dotChar ψ (-z)) := by
    simp_rw [fourierTransform_eq_inv_scale_mul_dft]
    rw [Finset.mul_sum]
    have hterm : ∀ z : ι → R, (fourierScale ι R)⁻¹ *
        ((fourierScale ι R)⁻¹ * AddChar.dft f (dotChar ψ (-z)) * ψ (z ⬝ᵥ x)) =
        (fourierScale ι R ^ 2)⁻¹ * (ψ (z ⬝ᵥ x) * AddChar.dft f (dotChar ψ (-z))) := fun z ↦ by
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hrhs, h]

/-- Real-valued normalized binary Fourier transform on `ι → ZMod 2`. -/
@[expose] noncomputable def binaryFourierTransform [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ Fintype.card ι))⁻¹ *
    ∑ x : ι → ZMod 2, f x * if x ⬝ᵥ z = 0 then (1 : ℝ) else -1

theorem binaryFourierTransform_apply [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) :
    binaryFourierTransform f z = (Real.sqrt ((2 : ℝ) ^ Fintype.card ι))⁻¹ *
      ∑ x : ι → ZMod 2, f x * if x ⬝ᵥ z = 0 then (1 : ℝ) else -1 :=
  rfl

theorem zmodTwo_stdAddChar_eq (a : ZMod 2) :
    ZMod.stdAddChar a = ((if a = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
  fin_cases a
  · change ZMod.stdAddChar 0 = ↑(if (0 : ZMod 2) = 0 then (1 : ℝ) else -1)
    simp
  · change ZMod.stdAddChar ((1 : ℤ) : ZMod 2) = ↑(if (1 : ZMod 2) = 0 then (1 : ℝ) else -1)
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    rw [ZMod.stdAddChar_coe, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    have hpi : 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I := by
      norm_num
      ring
    rw [hpi, Complex.exp_pi_mul_I]
    norm_num

/-- Complex casting bridge from `binaryFourierTransform` to `fourierTransform ZMod.stdAddChar`. -/
theorem ofReal_binaryFourierTransform [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) :
    (binaryFourierTransform f z : ℂ) =
      fourierTransform ZMod.stdAddChar (fun x ↦ (f x : ℂ)) z := by
  rw [binaryFourierTransform_apply, fourierTransform_apply, fourierScale_def]
  simp only [ZMod.card, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, zmodTwo_stdAddChar_eq]

/-- Real binary Fourier transform is an involution: $\widehat{\widehat{f}} = f$. -/
theorem binaryFourierTransform_binaryFourierTransform [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) :
    binaryFourierTransform (binaryFourierTransform f) = f := by
  ext x
  apply Complex.ofReal_injective
  rw [ofReal_binaryFourierTransform]
  have hfn : (fun y : ι → ZMod 2 ↦ (binaryFourierTransform f y : ℂ)) =
      fourierTransform ZMod.stdAddChar (fun y ↦ (f y : ℂ)) :=
    funext (ofReal_binaryFourierTransform f)
  rw [hfn]
  have hinv := fourierTransform_fourierTransform_apply
    (ZMod.isPrimitive_stdAddChar 2) (fun y ↦ (f y : ℂ)) x
  have hneg : -x = x := by
    ext i
    exact CharTwo.neg_eq (x i)
  rw [hneg] at hinv
  exact hinv

end FourierTransform

/-! ### Section 2: MacWilliams, Krawtchouk, and Leont'ev Identities -/

section Section2

/-- Equation `eqMW`: MacWilliams identity in Krawtchouk form expressing
$|V^\perp|\,|\mathcal{A}_k(V)|$ in terms of the dual weight distribution. -/
theorem macWilliams_dual_weightDistribution {ι F : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] (V : TauCeti.LinearCode F ι) (k : ℕ) :
    (Nat.card (Submodule.euclideanDual V) : ℤ) * (V : Set (ι → F)).weightDistribution k =
      ∑ m ∈ range (Fintype.card ι + 1),
        ((Submodule.euclideanDual V : Set (ι → F)).weightDistribution m : ℤ) *
          TauCeti.krawtchouk (Nat.card F) (Fintype.card ι) k m := by
  simpa [Submodule.euclideanDual_euclideanDual] using
    TauCeti.natCard_mul_weightDistribution_euclideanDual k (Submodule.euclideanDual V)

/-- Character sum over the weight-$k$ shell equals the Krawtchouk value
$P_k(\mathrm{wt}(x); n, q)$. -/
theorem sum_addChar_dotProduct_weightShell {ι R : Type*} [Fintype ι]
    [CommRing R] [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (x : ι → R) (k : ℕ) :
    ∑ z ∈ TauCeti.weightShell ι R k, ψ (x ⬝ᵥ z) =
      (TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k (hammingNorm x) : ℂ) := by
  classical
  have hpoly := Submodule.sum_addChar_dotProduct_smul_weightMonomial (ι := ι) hψ x
  have heval := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℂ)]) hpoly
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, map_pow, map_add, map_sub, map_natCast, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_eq_algebraMap] at heval
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) heval
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hlhs : (∑ z : ι → R, (Polynomial.C (ψ (x ⬝ᵥ z)) *
      ((1 : Polynomial ℂ) ^ (Fintype.card ι - hammingNorm z) *
        (Polynomial.X : Polynomial ℂ) ^ hammingNorm z)).coeff k) =
      ∑ z ∈ TauCeti.weightShell ι R k, ψ (x ⬝ᵥ z) := by
    simp only [one_pow, one_mul, Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp [TauCeti.mem_weightShell, eq_comm]
  have hrhs : (((1 + (Fintype.card R - 1 : Polynomial ℂ) * Polynomial.X) ^
      (Fintype.card ι - hammingNorm x) * (1 - Polynomial.X) ^ hammingNorm x).coeff k) =
      (TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k (hammingNorm x) : ℂ) := by
    have hk := congrArg (Int.castRingHom ℂ)
      (TauCeti.coeff_krawtchouk_generating (Fintype.card R) (Fintype.card ι) k (hammingNorm x))
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_natCast, Polynomial.map_one, Polynomial.map_X] at hk
    simpa only [eq_intCast] using hk
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Equation `c:eqMW`: functional MacWilliams identity
$\widehat{A}_k[f] = q^{-n/2} \sum_{m=0}^n P_k(m; n, q) A_m[f]$. -/
theorem weightSum_fourierTransform_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (f : (ι → R) → ℂ) (k : ℕ) :
    weightSum (fourierTransform ψ f) k =
      (fourierScale ι R)⁻¹ * ∑ m ∈ range (Fintype.card ι + 1),
        (TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k m : ℂ) * weightSum f m := by
  rw [weightSum_def]
  simp_rw [fourierTransform_apply, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have h1 : (∑ x : ι → R, ∑ z ∈ TauCeti.weightShell ι R k, f x * ψ (x ⬝ᵥ z)) =
      ∑ x : ι → R, f x * (TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k
        (hammingNorm x) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, sum_addChar_dotProduct_weightShell hψ]
  rw [h1, ← sum_weightSum_eq_sum (fun x ↦ f x *
    (TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k (hammingNorm x) : ℂ))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [weightSum_def, weightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [TauCeti.mem_weightShell] at hx
  rw [hx, mul_comm]

/-- Equation `eqMW4`: generating polynomial identity for Krawtchouk values
$\sum_{k=0}^n P_k(m; n, q) z^k = (1 - z)^m (1 + (q-1)z)^{n-m}$ for $m \le n$. -/
theorem generating_krawtchouk {S : Type*} [CommRing S] (q n m : ℕ) (hm : m ≤ n) (z : S) :
    ∑ k ∈ range (n + 1), (TauCeti.krawtchouk q n k m : S) * z ^ k =
      (1 - z) ^ m * (1 + ((q : S) - 1) * z) ^ (n - m) := by
  let P : Polynomial ℤ := (1 + ((q : Polynomial ℤ) - 1) * Polynomial.X) ^ (n - m) *
    (1 - Polynomial.X) ^ m
  have hdeg : P.natDegree ≤ n := by
    have h1 : (1 + ((q : Polynomial ℤ) - 1) * Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      compute_degree!
    have h2 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      compute_degree!
    calc P.natDegree ≤
        ((1 + ((q : Polynomial ℤ) - 1) * Polynomial.X : Polynomial ℤ) ^ (n - m)).natDegree +
          ((1 - Polynomial.X : Polynomial ℤ) ^ m).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (n - m) * 1 + m * 1 :=
        Nat.add_le_add (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1))
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2))
      _ = n := by omega
  have hP : P = ∑ k ∈ range (n + 1),
      Polynomial.C (TauCeti.krawtchouk q n k m) * Polynomial.X ^ k := by
    rw [P.as_sum_range' (n + 1) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, TauCeti.coeff_krawtchouk_generating]
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom S) z) hP
  rw [← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom] at heval
  simp only [P, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_natCast,
    Polynomial.eval₂_C] at heval
  simp only [eq_intCast] at heval
  rw [mul_comm]
  exact heval.symm

/-- Equation `eqMW2`: polynomial/evaluation form of the functional MacWilliams identity. -/
theorem generating_weightSum_fourierTransform {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (f : (ι → R) → ℂ) (z : ℂ) :
    fourierScale ι R * ∑ k ∈ range (Fintype.card ι + 1),
        weightSum (fourierTransform ψ f) k * z ^ k =
      ∑ m ∈ range (Fintype.card ι + 1), weightSum f m *
        (1 - z) ^ m * (1 + ((Fintype.card R : ℂ) - 1) * z) ^ (Fintype.card ι - m) := by
  simp_rw [weightSum_fourierTransform_eq (ψ := ψ) hψ f, mul_assoc (fourierScale ι R)⁻¹,
    ← Finset.mul_sum, ← mul_assoc (fourierScale ι R), mul_inv_cancel₀ fourierScale_ne_zero,
    one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ Fintype.card ι := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hgen := generating_krawtchouk (S := ℂ) (Fintype.card R) (Fintype.card ι) m hm_le z
  simp_rw [mul_assoc]
  rw [mul_comm (weightSum f m), ← hgen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Cleared-denominator integer form of Proposition `propKr`:
$q \sum_{m=0}^n P_k(m; n, q) = \binom{n+1}{k+1} ((q-1)^{k+1} - (-1)^{k+1})$. -/
theorem sum_krawtchouk_mul_card_eq (q n k : ℕ) :
    (q : ℤ) * ∑ m ∈ range (n + 1), TauCeti.krawtchouk q n k m =
      ((n + 1).choose (k + 1) : ℤ) * (((q : ℤ) - 1) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) := by
  let A : Polynomial ℤ := 1 + ((q : Polynomial ℤ) - 1) * Polynomial.X
  let B : Polynomial ℤ := 1 - Polynomial.X
  have hdiff : A - B = Polynomial.C (q : ℤ) * Polynomial.X := by
    simp only [A, B, Polynomial.C_eq_natCast]
    ring
  have hgeom : (A - B) * ∑ m ∈ range (n + 1), A ^ m * B ^ (n - m) = A ^ (n + 1) - B ^ (n + 1) := by
    have := (Commute.all A B).mul_geom_sum₂ (n + 1)
    simpa [Nat.add_sub_cancel] using this
  have hsum_eq : ∑ m ∈ range (n + 1), B ^ m * A ^ (n - m) =
      ∑ m ∈ range (n + 1), A ^ m * B ^ (n - m) := by
    rw [← Finset.sum_range_reflect (fun m ↦ A ^ m * B ^ (n - m)) (n + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    simp [show n - (n - m) = m by omega, mul_comm]
  have hpoly : Polynomial.C (q : ℤ) * Polynomial.X *
      (∑ m ∈ range (n + 1), B ^ m * A ^ (n - m)) = A ^ (n + 1) - B ^ (n + 1) := by
    rw [hsum_eq, ← hdiff, hgeom]
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1)) hpoly
  have hlhs : (Polynomial.C (q : ℤ) * Polynomial.X *
      ∑ m ∈ range (n + 1), B ^ m * A ^ (n - m)).coeff (k + 1) =
      (q : ℤ) * ∑ m ∈ range (n + 1), TauCeti.krawtchouk q n k m := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm (B ^ m), ← TauCeti.coeff_krawtchouk_generating q n k m]
  have hAcoeff : (A ^ (n + 1)).coeff (k + 1) =
      ((n + 1).choose (k + 1) : ℤ) * ((q : ℤ) - 1) ^ (k + 1) := by
    have hA : A = Polynomial.C 1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X := by
      simp [A]
    rw [hA, TauCeti.coeff_C_add_C_mul_X_pow]
    simp [mul_comm]
  have hBcoeff : (B ^ (n + 1)).coeff (k + 1) =
      ((n + 1).choose (k + 1) : ℤ) * (-1 : ℤ) ^ (k + 1) := by
    have hB : B = Polynomial.C 1 + Polynomial.C (-1 : ℤ) * Polynomial.X := by
      simp [B, sub_eq_add_neg]
    rw [hB, TauCeti.coeff_C_add_C_mul_X_pow]
    simp [mul_comm]
  rw [hlhs, Polynomial.coeff_sub, hAcoeff, hBcoeff, ← mul_sub] at hcoeff
  exact hcoeff

/-- Proposition `propKr`: Krawtchouk column sum over $m = 0, \dots, n$:
$\sum_{m=0}^n P_k(m; n, q) = \frac{1}{q}\binom{n+1}{k+1}((q-1)^{k+1} - (-1)^{k+1})$
for $q \ge 1$. -/
theorem sum_krawtchouk_eq {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    ∑ m ∈ range (n + 1), (TauCeti.krawtchouk q n k m : K) =
      ((n + 1).choose (k + 1) : K) * (((q : K) - 1) ^ (k + 1) - (-1 : K) ^ (k + 1)) / q := by
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hq)
  apply (eq_div_iff hq0).mpr
  rw [mul_comm]
  exact_mod_cast sum_krawtchouk_mul_card_eq q n k

private lemma binomial_triple_symm (n m k s : ℕ) (hsm : s ≤ m) (hsk : s ≤ k) :
    n.choose m * (n - m).choose (k - s) * m.choose s =
      n.choose k * (n - k).choose (m - s) * k.choose s := by
  have step1 : n.choose m * m.choose s = n.choose s * (n - s).choose (m - s) := by
    rw [Nat.choose_mul hsm]
  have step2 : n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
    rw [Nat.choose_mul hsk]
  have step3 : (n - s).choose (m - s) * ((n - s) - (m - s)).choose (k - s) =
      (n - s).choose (k - s) * ((n - s) - (k - s)).choose (m - s) := by
    by_cases hsn : s ≤ n
    · by_cases hmsn : m ≤ n
      · by_cases hksn : k ≤ n
        · have hL : (n - s).choose (m - s) * ((n - s) - (m - s)).choose (k - s) =
              (n - s).choose (m - s + (k - s)) * (m - s + (k - s)).choose (m - s) := by
            rw [Nat.choose_mul (Nat.le_add_right (m - s) (k - s)), Nat.add_sub_cancel_left]
          have hR : (n - s).choose (k - s) * ((n - s) - (k - s)).choose (m - s) =
              (n - s).choose (k - s + (m - s)) * (k - s + (m - s)).choose (k - s) := by
            rw [Nat.choose_mul (Nat.le_add_right (k - s) (m - s)), Nat.add_sub_cancel_left]
          rw [hL, hR, Nat.add_comm (k - s) (m - s),
            Nat.choose_symm_add (a := m - s) (b := k - s)]
        · have hnlt : n - s < k - s := by omega
          have hnmlt : (n - s) - (m - s) < k - s := by omega
          simp [Nat.choose_eq_zero_of_lt hnlt, Nat.choose_eq_zero_of_lt hnmlt]
      · have hnlt : n - s < m - s := by omega
        have hnklt : (n - s) - (k - s) < m - s := by omega
        simp [Nat.choose_eq_zero_of_lt hnlt, Nat.choose_eq_zero_of_lt hnklt]
    · have hns0 : n - s = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hns0]
      simp [mul_comm]
  have hsub1 : (n - s) - (m - s) = n - m := by omega
  have hsub2 : (n - s) - (k - s) = n - k := by omega
  rw [hsub1, hsub2] at step3
  calc n.choose m * (n - m).choose (k - s) * m.choose s
      = (n.choose m * m.choose s) * (n - m).choose (k - s) := by ring
    _ = n.choose s * ((n - s).choose (m - s) * (n - m).choose (k - s)) := by rw [step1]; ring
    _ = n.choose s * ((n - s).choose (k - s) * (n - k).choose (m - s)) := by rw [step3]
    _ = (n.choose s * (n - s).choose (k - s)) * (n - k).choose (m - s) := by ring
    _ = (n.choose k * k.choose s) * (n - k).choose (m - s) := by rw [step2]
    _ = n.choose k * (n - k).choose (m - s) * k.choose s := by ring

/-- Equation `eqMW3`: Krawtchouk-shell reciprocity
$P_k(m; n, q) |\mathcal{A}_m(Q_q^n)| = P_m(k; n, q) |\mathcal{A}_k(Q_q^n)|$ for $q \ge 1$. -/
theorem krawtchouk_mul_weightShell_comm {q : ℕ} (hq : 1 ≤ q) (n k m : ℕ) :
    TauCeti.krawtchouk q n k m * ((n.choose m * (q - 1) ^ m : ℕ) : ℤ) =
      TauCeti.krawtchouk q n m k * ((n.choose k * (q - 1) ^ k : ℕ) : ℤ) := by
  simp only [TauCeti.krawtchouk_def, Finset.sum_mul]
  have hL : (∑ a ∈ range (k + 1),
      (-1 : ℤ) ^ a * ((q : ℤ) - 1) ^ (k - a) * (m.choose a : ℤ) * ((n - m).choose (k - a) : ℤ) *
        ((n.choose m * (q - 1) ^ m : ℕ) : ℤ)) =
      ∑ a ∈ range (min k m + 1),
        (-1 : ℤ) ^ a * ((q : ℤ) - 1) ^ (k - a) * ((q - 1 : ℕ) ^ m : ℤ) *
          ((n.choose m * (n - m).choose (k - a) * m.choose a : ℕ) : ℤ) := by
    rw [← Finset.sum_subset (range_mono (Nat.succ_le_succ (min_le_left k m)))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      push_cast; ring
    · intro a ha hna
      have hma : m < a := by
        rw [mem_range] at ha hna
        omega
      simp [Nat.choose_eq_zero_of_lt hma]
  have hR : (∑ a ∈ range (m + 1),
      (-1 : ℤ) ^ a * ((q : ℤ) - 1) ^ (m - a) * (k.choose a : ℤ) * ((n - k).choose (m - a) : ℤ) *
        ((n.choose k * (q - 1) ^ k : ℕ) : ℤ)) =
      ∑ a ∈ range (min k m + 1),
        (-1 : ℤ) ^ a * ((q : ℤ) - 1) ^ (m - a) * ((q - 1 : ℕ) ^ k : ℤ) *
          ((n.choose k * (n - k).choose (m - a) * k.choose a : ℕ) : ℤ) := by
    rw [← Finset.sum_subset (range_mono (Nat.succ_le_succ (min_le_right k m)))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      push_cast; ring
    · intro a ha hna
      have hka : k < a := by
        rw [mem_range] at ha hna
        omega
      simp [Nat.choose_eq_zero_of_lt hka]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hle : a ≤ min k m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hak : a ≤ k := le_trans hle (min_le_left k m)
  have ham : a ≤ m := le_trans hle (min_le_right k m)
  rw [binomial_triple_symm n m k a ham hak]
  obtain ⟨q', hq_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [hq_eq]
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  calc (-1 : ℤ) ^ a * (q' : ℤ) ^ (k - a) * (q' : ℤ) ^ m *
        ↑(n.choose k * (n - k).choose (m - a) * k.choose a)
      = (-1 : ℤ) ^ a * ((q' : ℤ) ^ (k - a + m)) *
          ↑(n.choose k * (n - k).choose (m - a) * k.choose a) := by rw [pow_add]; ring
    _ = (-1 : ℤ) ^ a * ((q' : ℤ) ^ (m - a + k)) *
          ↑(n.choose k * (n - k).choose (m - a) * k.choose a) := by
        rw [show k - a + m = m - a + k by omega]
    _ = (-1 : ℤ) ^ a * (q' : ℤ) ^ (m - a) * (q' : ℤ) ^ k *
          ↑(n.choose k * (n - k).choose (m - a) * k.choose a) := by rw [pow_add]; ring

/-- Equation `eqMW3` in weight-shell cardinality form:
$P_k(m; n, q)\,|\mathcal{A}_m(Q_q^n)| = P_m(k; n, q)\,|\mathcal{A}_k(Q_q^n)|$. -/
theorem krawtchouk_mul_card_weightShell_comm (ι R : Type*) [Fintype ι] [Fintype R] [Zero R]
    [DecidableEq R] (k m : ℕ) :
    TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) k m *
        ((TauCeti.weightShell ι R m).card : ℤ) =
      TauCeti.krawtchouk (Fintype.card R) (Fintype.card ι) m k *
        ((TauCeti.weightShell ι R k).card : ℤ) := by
  rw [TauCeti.card_weightShell, TauCeti.card_weightShell]
  exact krawtchouk_mul_weightShell_comm Fintype.card_pos (Fintype.card ι) k m

private lemma choose_succ_div_choose {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hm : m ≤ n) :
    ((n + 1).choose (m + 1) : K) / (n.choose m : K) = (n + 1 : K) / (m + 1 : K) := by
  have h1 : (n.choose m : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have h2 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm

/-- Lemma `lemLeo`: generalized functional Leont'ev identity
$\sum_{k=0}^n \frac{\widehat{A}_k[f]}{(q-1)^k \binom{n}{k}} =
\frac{(n+1)(q-1)}{q^{1+n/2}} \sum_{m=0}^n \frac{A_m[f]}{m+1}
\left(1 - \frac{(-1)^{m+1}}{(q-1)^{m+1}}\right)$. -/
theorem leontev_functional_identity {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R] [DecidableEq R] (hq : 2 ≤ Fintype.card R)
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (f : (ι → R) → ℂ) :
    ∑ k ∈ range (Fintype.card ι + 1),
        weightSum (fourierTransform ψ f) k /
          (((Fintype.card R : ℂ) - 1) ^ k * ((Fintype.card ι).choose k : ℂ)) =
      ((Fintype.card ι : ℂ) + 1) * ((Fintype.card R : ℂ) - 1) /
        ((Fintype.card R : ℂ) * fourierScale ι R) *
        ∑ m ∈ range (Fintype.card ι + 1),
          (weightSum f m / ((m : ℂ) + 1)) *
            (1 - (-1 : ℂ) ^ (m + 1) / ((Fintype.card R : ℂ) - 1) ^ (m + 1)) := by
  set n := Fintype.card ι
  set q := Fintype.card R
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenom_ne : ∀ k ≤ n, ((q : ℂ) - 1) ^ k * (n.choose k : ℂ) ≠ 0 := fun k hk ↦
    mul_ne_zero (pow_ne_zero k hq1) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  have hrec : ∀ k ≤ n, ∀ m ≤ n,
      (TauCeti.krawtchouk q n k m : ℂ) / (((q : ℂ) - 1) ^ k * (n.choose k : ℂ)) =
        (TauCeti.krawtchouk q n m k : ℂ) / (((q : ℂ) - 1) ^ m * (n.choose m : ℂ)) := by
    intro k hk m hm
    rw [div_eq_div_iff (hdenom_ne k hk) (hdenom_ne m hm)]
    have hZ := congrArg (Int.castRingHom ℂ)
      (krawtchouk_mul_weightShell_comm (by omega : 1 ≤ q) n k m)
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_one,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_one] at hZ
    linear_combination hZ
  calc ∑ k ∈ range (n + 1),
        weightSum (fourierTransform ψ f) k / (((q : ℂ) - 1) ^ k * (n.choose k : ℂ))
      = ∑ k ∈ range (n + 1), ∑ m ∈ range (n + 1),
          (fourierScale ι R)⁻¹ * (weightSum f m *
            ((TauCeti.krawtchouk q n k m : ℂ) / (((q : ℂ) - 1) ^ k * (n.choose k : ℂ)))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [weightSum_fourierTransform_eq hψ, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change (fourierScale ι R)⁻¹ * (↑(TauCeti.krawtchouk q n k m) * weightSum f m) *
          (((q : ℂ) - 1) ^ k * ↑(n.choose k))⁻¹ = _
        ring
    _ = ∑ m ∈ range (n + 1), (fourierScale ι R)⁻¹ * (weightSum f m /
          (((q : ℂ) - 1) ^ m * (n.choose m : ℂ)) *
          ∑ k ∈ range (n + 1), (TauCeti.krawtchouk q n m k : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [hrec k hk_le m hm_le]
        ring
    _ = ((n : ℂ) + 1) * ((q : ℂ) - 1) / ((q : ℂ) * fourierScale ι R) *
          ∑ m ∈ range (n + 1), (weightSum f m / ((m : ℂ) + 1)) *
            (1 - (-1 : ℂ) ^ (m + 1) / ((q : ℂ) - 1) ^ (m + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [sum_krawtchouk_eq (K := ℂ) (by omega : 1 ≤ q) n m]
        have hch := choose_succ_div_choose (K := ℂ) hm_le
        have hpow : ((q : ℂ) - 1) ^ (m + 1) = ((q : ℂ) - 1) * ((q : ℂ) - 1) ^ m := by
          rw [pow_succ']
        have hqm : ((q : ℂ) - 1) ^ m ≠ 0 := pow_ne_zero m hq1
        have hqmp : ((q : ℂ) - 1) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq1
        have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
        have hchn : (n.choose m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne'
        have hfsc : fourierScale ι R ≠ 0 := fourierScale_ne_zero
        field_simp
        have hch_mul : ((n + 1).choose (m + 1) : ℂ) * ((m : ℂ) + 1) =
            ((n : ℂ) + 1) * (n.choose m : ℂ) := by
          have := (div_eq_div_iff hchn hm1).mp hch
          linear_combination this
        calc weightSum f m * ↑((n + 1).choose (m + 1)) * ((q : ℂ) - 1) ^ (m + 1) *
              (((q : ℂ) - 1) ^ (m + 1) - (-1 : ℂ) ^ (m + 1)) * ((m : ℂ) + 1)
            = weightSum f m * (((n + 1).choose (m + 1) : ℂ) * ((m : ℂ) + 1)) *
                (((q : ℂ) - 1) * ((q : ℂ) - 1) ^ m) *
                (((q : ℂ) - 1) ^ (m + 1) - (-1 : ℂ) ^ (m + 1)) := by rw [← hpow]; ring
          _ = weightSum f m * ((q : ℂ) - 1) * ((q : ℂ) - 1) ^ m * (n.choose m : ℂ) *
                (((q : ℂ) - 1) ^ (m + 1) - (-1 : ℂ) ^ (m + 1)) * ((n : ℂ) + 1) := by
              rw [hch_mul]; ring

/-- Normalized Fourier transform of the indicator of a linear code `V`:
$\widehat{\mathbf{1}_V}(z) = |V|\,q^{-n/2}\,\mathbf{1}_{V^\perp}(z)$. -/
theorem fourierTransform_indicator_linearCode {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (V : TauCeti.LinearCode R ι) (z : ι → R) :
    fourierTransform ψ ((V : Set (ι → R)).indicator (1 : (ι → R) → ℂ)) z =
      (Nat.card V : ℂ) * (fourierScale ι R)⁻¹ *
        ((Submodule.euclideanDual V : Set (ι → R)).indicator (1 : (ι → R) → ℂ)) z := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [fourierTransform_apply]
  have hsum : (∑ x : ι → R, (V : Set (ι → R)).indicator (1 : (ι → R) → ℂ) x * ψ (x ⬝ᵥ z)) =
      ∑ x : V, ψ ((x : ι → R) ⬝ᵥ z) := by
    have hsplit : (∑ x : ι → R, (V : Set (ι → R)).indicator (1 : (ι → R) → ℂ) x * ψ (x ⬝ᵥ z)) =
        ∑ x ∈ Finset.univ.filter (fun x : ι → R ↦ x ∈ V), ψ (x ⬝ᵥ z) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ V <;> simp [hx]
    rw [hsplit, Finset.sum_subtype (F := ‹Fintype V›) _ fun _ ↦ by simp]
  rw [hsum, Submodule.sum_addChar_dotProduct hψ z, Nat.card_eq_fintype_card]
  by_cases hz : z ∈ Submodule.euclideanDual V <;> simp [hz, mul_comm]

/-- Weight sum of the Fourier transform of the indicator of a linear code `V`:
$\widehat{A}_k[\mathbf{1}_V] = |V|\,q^{-n/2}\,|\mathcal{A}_k(V^\perp)|$. -/
theorem weightSum_fourierTransform_indicator_linearCode {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (V : TauCeti.LinearCode R ι) (k : ℕ) :
    weightSum (fourierTransform ψ ((V : Set (ι → R)).indicator (1 : (ι → R) → ℂ))) k =
      (Nat.card V : ℂ) * (fourierScale ι R)⁻¹ *
        (((Submodule.euclideanDual V : Set (ι → R)).weightDistribution k : ℕ) : ℂ) := by
  rw [weightSum_def]
  simp_rw [fourierTransform_indicator_linearCode hψ V]
  rw [← Finset.mul_sum]
  congr 1
  simpa [weightSum_def] using weightSum_indicator (Submodule.euclideanDual V : Set (ι → R)) k

/-- Corollary `corLeont0`: generalized Leont'ev identity for any linear code $V \le (\iota \to F)$
over a finite field $F$ with $|F| = q$ and $|\iota| = n$. -/
theorem leontev_subspace_identity {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (V : TauCeti.LinearCode F ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
        ((V : Set (ι → F)).weightDistribution k : ℂ) /
          (((Fintype.card F : ℂ) - 1) ^ k * ((Fintype.card ι).choose k : ℂ)) =
      ((Fintype.card ι : ℂ) + 1) * ((Fintype.card F : ℂ) - 1) /
        ((Fintype.card F : ℂ) ^ (1 + Fintype.card ι - Module.finrank F V)) *
        ∑ k ∈ range (Fintype.card ι + 1),
          (((Submodule.euclideanDual V : Set (ι → F)).weightDistribution k : ℂ) / ((k : ℂ) + 1)) *
            (1 - (-1 : ℂ) ^ (k + 1) / ((Fintype.card F : ℂ) - 1) ^ (k + 1)) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hleo := leontev_functional_identity (ι := ι) (R := F) hq2 hψ
    ((Submodule.euclideanDual V : Set (ι → F)).indicator (1 : (ι → F) → ℂ))
  have hdim_le : Module.finrank F V ≤ n := by
    have := Submodule.finrank_add_finrank_euclideanDual V
    omega
  have hdim_dual : Module.finrank F (Submodule.euclideanDual V) = n - Module.finrank F V := by
    have := Submodule.finrank_add_finrank_euclideanDual V
    omega
  have hcard_dual : (Nat.card (Submodule.euclideanDual V) : ℂ) =
      (q : ℂ) ^ (n - Module.finrank F V) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hdim_dual]
    push_cast
    rfl
  simp_rw [weightSum_fourierTransform_indicator_linearCode hψ,
    Submodule.euclideanDual_euclideanDual, weightSum_indicator, hcard_dual] at hleo
  have hfactor : ∀ (a b c : ℂ), (a * (fourierScale ι F)⁻¹ * b) / c =
      (a * (fourierScale ι F)⁻¹) * (b / c) := fun a b c ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum] at hleo
  have hpow : (q : ℂ) ^ (1 + n - Module.finrank F V) =
      (q : ℂ) * (q : ℂ) ^ (n - Module.finrank F V) := by
    rw [show 1 + n - Module.finrank F V = 1 + (n - Module.finrank F V) by omega, pow_add, pow_one]
  have hscale_ne : ((q : ℂ) ^ (n - Module.finrank F V)) * (fourierScale ι F)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq0) (inv_ne_zero fourierScale_ne_zero)
  have hdiv := congrArg (· / (((q : ℂ) ^ (n - Module.finrank F V)) * (fourierScale ι F)⁻¹)) hleo
  simp only [mul_div_cancel_left₀ _ hscale_ne] at hdiv
  rw [hdiv, hpow]
  have hfsc : fourierScale ι F ≠ 0 := fourierScale_ne_zero
  have hqpow : (q : ℂ) ^ (n - Module.finrank F V) ≠ 0 := pow_ne_zero _ hq0
  have heq_const : ((Fintype.card ι : ℂ) + 1) * ((Fintype.card F : ℂ) - 1) /
      ((Fintype.card F : ℂ) * fourierScale ι F) /
      ((q : ℂ) ^ (n - Module.finrank F V) * (fourierScale ι F)⁻¹) =
      ((Fintype.card ι : ℂ) + 1) * ((Fintype.card F : ℂ) - 1) /
      ((Fintype.card F : ℂ) * (q : ℂ) ^ (n - Module.finrank F V)) := by
    change ((n : ℂ) + 1) * ((q : ℂ) - 1) / ((q : ℂ) * fourierScale ι F) /
      ((q : ℂ) ^ (n - Module.finrank F V) * (fourierScale ι F)⁻¹) =
      ((n : ℂ) + 1) * ((q : ℂ) - 1) / ((q : ℂ) * (q : ℂ) ^ (n - Module.finrank F V))
    field_simp
  rw [mul_div_right_comm, heq_const]

/-- Equation `eqLeont`: binary Leont'ev identity for $q = 2$ (Leont'ev, 2017):
$\sum_{k=0}^n \frac{|\mathcal{A}_k(V)|}{\binom{n}{k}} =
\frac{n+1}{2^{n - \dim V}} \sum_{2 \mid k} \frac{|\mathcal{A}_k(V^\perp)|}{k+1}$. -/
theorem leontev_binary_subspace_identity {ι : Type*} [Fintype ι]
    (V : TauCeti.LinearCode (ZMod 2) ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
        ((V : Set (ι → ZMod 2)).weightDistribution k : ℝ) / ((Fintype.card ι).choose k : ℝ) =
      ((Fintype.card ι : ℝ) + 1) / (2 : ℝ) ^ (Fintype.card ι - Module.finrank (ZMod 2) V) *
        ∑ k ∈ (range (Fintype.card ι + 1)).filter Even,
          ((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℝ) /
            ((k : ℝ) + 1) := by
  have hC := leontev_subspace_identity V
  have hdim_le : Module.finrank (ZMod 2) V ≤ Fintype.card ι := by
    have := Submodule.finrank_add_finrank_euclideanDual V
    omega
  simp only [ZMod.card, Nat.cast_ofNat] at hC
  have hre := congrArg Complex.re hC
  have hLHS : (∑ k ∈ range (Fintype.card ι + 1),
      ((V : Set (ι → ZMod 2)).weightDistribution k : ℂ) /
        (((2 : ℂ) - 1) ^ k * ((Fintype.card ι).choose k : ℂ))).re =
      ∑ k ∈ range (Fintype.card ι + 1),
        ((V : Set (ι → ZMod 2)).weightDistribution k : ℝ) / ((Fintype.card ι).choose k : ℝ) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h21 : ((2 : ℂ) - 1) ^ k = 1 := by norm_num
    rw [h21, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hRHS : (((Fintype.card ι : ℂ) + 1) * ((2 : ℂ) - 1) /
        ((2 : ℂ) ^ (1 + Fintype.card ι - Module.finrank (ZMod 2) V)) *
        ∑ k ∈ range (Fintype.card ι + 1),
          (((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℂ) /
            ((k : ℂ) + 1)) * (1 - (-1 : ℂ) ^ (k + 1) / ((2 : ℂ) - 1) ^ (k + 1))).re =
      ((Fintype.card ι : ℝ) + 1) / (2 : ℝ) ^ (Fintype.card ι - Module.finrank (ZMod 2) V) *
        ∑ k ∈ (range (Fintype.card ι + 1)).filter Even,
          ((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℝ) /
            ((k : ℝ) + 1) := by
    have hsimp : ((Fintype.card ι : ℂ) + 1) * ((2 : ℂ) - 1) /
        ((2 : ℂ) ^ (1 + Fintype.card ι - Module.finrank (ZMod 2) V)) *
        ∑ k ∈ range (Fintype.card ι + 1),
          (((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℂ) /
            ((k : ℂ) + 1)) * (1 - (-1 : ℂ) ^ (k + 1) / ((2 : ℂ) - 1) ^ (k + 1)) =
        ((((Fintype.card ι : ℝ) + 1) / (2 : ℝ) ^ (Fintype.card ι - Module.finrank (ZMod 2) V) *
          ∑ k ∈ (range (Fintype.card ι + 1)).filter Even,
            ((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℝ) /
              ((k : ℝ) + 1) : ℝ) : ℂ) := by
      have hpow : (2 : ℂ) ^ (1 + Fintype.card ι - Module.finrank (ZMod 2) V) =
          2 * (2 : ℂ) ^ (Fintype.card ι - Module.finrank (ZMod 2) V) := by
        rw [show 1 + Fintype.card ι - Module.finrank (ZMod 2) V =
          1 + (Fintype.card ι - Module.finrank (ZMod 2) V) by omega, pow_add, pow_one]
      rw [hpow]
      have h21 : ∀ k : ℕ, ((2 : ℂ) - 1) ^ (k + 1) = 1 := fun _ ↦ by norm_num
      simp_rw [h21, div_one]
      have h21' : ((2 : ℂ) - 1) = 1 := by norm_num
      rw [h21', mul_one]
      push_cast
      rw [Finset.sum_filter]
      have hterm : ∑ k ∈ range (Fintype.card ι + 1),
          ((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℂ) /
            ((k : ℂ) + 1) * (1 - (-1 : ℂ) ^ (k + 1)) =
          2 * ∑ k ∈ range (Fintype.card ι + 1),
            if Even k then
              ((Submodule.euclideanDual V : Set (ι → ZMod 2)).weightDistribution k : ℂ) /
                ((k : ℂ) + 1)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : Even k
        · obtain ⟨r, rfl⟩ := hk
          have hodd : (-1 : ℂ) ^ (r + r + 1) = -1 := by
            rw [← two_mul, pow_succ, pow_mul]
            norm_num
          simp [Even.add_self r, hodd]
          ring
        · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          obtain ⟨r, rfl⟩ := hodd
          have heven : (-1 : ℂ) ^ (2 * r + 1 + 1) = 1 := by
            rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]
            norm_num
          simp [hk, heven]
      rw [hterm]
      have h2ne : (2 : ℂ) ^ (Fintype.card ι - Module.finrank (ZMod 2) V) ≠ 0 :=
        pow_ne_zero _ two_ne_zero
      field_simp
    rw [hsimp, Complex.ofReal_re]
  rw [hLHS, hRHS] at hre
  exact hre

end Section2

end Papers.arxiv_2107_14576
