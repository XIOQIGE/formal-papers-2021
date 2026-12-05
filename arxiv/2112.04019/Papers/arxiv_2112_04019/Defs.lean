module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight hierarchy of the Kasami codes", arXiv:2112.04019 (v1),
   https://arxiv.org/abs/2112.04019, DOI: https://doi.org/10.1016/j.disc.2023.113774.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.InformationTheory.Coding.BSymbol.Support
public import PaperLib.InformationTheory.Coding.CyclicCode

import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Kasami Codes: Core Definitions, Finite-Field Tower Identities, and Cyclicity

Defines the binary Kasami code $C$ of block length $n = 2^{2m} - 1$ (`kasamiLength m`), the norm
primitive element $\eta = \mathrm{N}_{K/F}(\theta) = \theta^{2^m + 1}$ (`kasamiEta`), the encoding
linear map `kasamiWord` $(\alpha, \beta) \mapsto (\mathrm{Tr}_{2m}(\alpha \theta^i) +
\mathrm{Tr}_m(\beta \eta^i))_{i=1}^n$, the Kasami code `kasamiCode`, and the Kasami exponential sum
`kasamiCharSum` ($S(\alpha, β)$), together with finite-field tower identities and left/right
cyclic shift invariance (`leftCyclicShift_kasamiWord`, `isCyclicCode_kasamiCode`).

## Main declarations

* `Papers.arxiv_2112_04019.kasamiLength`, `Papers.arxiv_2112_04019.kasamiEta`.
* `Papers.arxiv_2112_04019.kasamiWord`, `Papers.arxiv_2112_04019.kasamiCode`.
* `Papers.arxiv_2112_04019.leftCyclicShift_kasamiWord`,
  `Papers.arxiv_2112_04019.leftCyclicShift_pow_kasamiWord`,
  `Papers.arxiv_2112_04019.isCyclicCode_kasamiCode`.
* `Papers.arxiv_2112_04019.kasamiCharSum`.

## Source correspondence

* `main.tex` (`arXiv:2112.04019v1`):
  * Section 2, Definition: `kasamiLength`, `kasamiEta`, `kasamiWord`, `kasamiCode`,
    `leftCyclicShift_kasamiWord`, `isCyclicCode_kasamiCode`.
  * Section 2, Lemma 2 (`\label{lem2}` exponential sum carrier): `kasamiCharSum`.
-/

public section

namespace Papers.arxiv_2112_04019

open Finset TauCeti

/-! ### Block length and finite-field preliminaries -/

/-- Block length `2 ^ (2 * m) - 1` of the Kasami code of parameter `m`. -/
def kasamiLength (m : ℕ) : ℕ := 2 ^ (2 * m) - 1

/-- Definitional expansion of `kasamiLength`. -/
theorem kasamiLength_def (m : ℕ) : kasamiLength m = 2 ^ (2 * m) - 1 := by
  rfl

/-- `kasamiLength m` is positive whenever `1 ≤ m`. -/
theorem kasamiLength_pos {m : ℕ} (hm : 1 ≤ m) : 0 < kasamiLength m := by
  have h4 : 4 ≤ 2 ^ (2 * m) := by
    calc
      4 = 2 ^ (2 * 1) := by norm_num
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [kasamiLength_def]
  omega

/-- `NeZero (kasamiLength m)` when `1 ≤ m`. -/
theorem neZero_kasamiLength {m : ℕ} (hm : 1 ≤ m) : NeZero (kasamiLength m) :=
  ⟨(kasamiLength_pos hm).ne'⟩

/-- Factoring `2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1)`. -/
theorem kasamiLength_eq_mul (m : ℕ) :
    kasamiLength m = (2 ^ m - 1) * (2 ^ m + 1) := by
  rw [kasamiLength_def, two_mul, pow_add]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have h2 : 1 ≤ 2 ^ m * 2 ^ m := Nat.mul_pos h1 h1
  zify [h1, h2]
  ring

private lemma charP_two_of_algebra (E : Type*) [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-- In a `ZMod 2`-algebra field, `(x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)`. -/
theorem add_pow_two_pow {E : Type*} [Field E] [Algebra (ZMod 2) E] (k : ℕ) (x y : E) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  have _ : CharP E 2 := charP_two_of_algebra E
  exact add_pow_char_pow (p := 2) (n := k) (x := x) (y := y)

section FieldFacts

variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]

/-- On `F` with `Fintype.card F = 2 ^ m`, `Module.finrank (ZMod 2) F = m`. -/
theorem finrank_zmod_two_eq (hF : Fintype.card F = 2 ^ m) :
    Module.finrank (ZMod 2) F = m := by
  have hpow := FiniteField.pow_finrank_eq_card 2 F
  rw [hF] at hpow
  exact Nat.pow_right_injective (by omega) hpow

/-- On `F` and `K` of cardinalities `2 ^ m` and `2 ^ (2 * m)` (`1 ≤ m`),
`Module.finrank F K = 2`. -/
theorem finrank_field_ext_eq_two (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) : Module.finrank F K = 2 := by
  have hm1 : Module.finrank (ZMod 2) F = m := finrank_zmod_two_eq hF
  have hm2 : Module.finrank (ZMod 2) K = 2 * m := finrank_zmod_two_eq hK
  have hmul := Module.finrank_mul_finrank (ZMod 2) F K
  rw [hm1, hm2] at hmul
  exact Nat.mul_left_cancel hm (hmul.trans (Nat.mul_comm 2 m))

omit [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] in
/-- On `F` with `Fintype.card F = 2 ^ m`, `Algebra.norm F x` maps into `K` as `x ^ (2 ^ m + 1)`. -/
theorem algebraMap_norm_eq_pow_succ (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (x : K) :
    algebraMap F K (Algebra.norm F x) = x ^ (2 ^ m + 1) := by
  have h2m : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := K) (x := x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hF, hK] at hnorm
  have hdiv : (2 ^ (2 * m) - 1) / (2 ^ m - 1) = 2 ^ m + 1 := by
    have hmul : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
      rw [← kasamiLength_def, kasamiLength_eq_mul, mul_comm]
    rw [hmul, Nat.mul_div_cancel _ (by omega)]
  rwa [hdiv] at hnorm

/-- On `K / F` of degree `2`, `algebraMap F K (Algebra.trace F K x) = x + x ^ (2 ^ m)`. -/
theorem algebraMap_trace_eq_add_pow (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + x ^ (2 ^ m) := by
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (K := F) (L := K) x
  rw [finrank_field_ext_eq_two hm hF hK, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.card_eq_fintype_card, hF] at htr
  simpa using htr

/-- For `z : F`, `Algebra.trace (ZMod 2) K (algebraMap F K z) = 0` because `[K : F] = 2`. -/
theorem trace_algebraMap_eq_zero (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (z : F) :
    Algebra.trace (ZMod 2) K (algebraMap F K z) = 0 := by
  rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := K)]
  have htr : Algebra.trace F K (algebraMap F K z) = 0 := by
    apply (algebraMap F K).injective
    rw [map_zero, algebraMap_trace_eq_add_pow hm hF hK, ← map_pow, ← hF, FiniteField.pow_card]
    have _ : CharP K 2 := charP_two_of_algebra K
    exact CharTwo.add_self_eq_zero _
  rw [htr, map_zero]

end FieldFacts

/-! ### Primitive elements, Kasami codewords, and Kasami codes -/

section KasamiDef

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- The element `η = Algebra.norm F θ : F`, which equals `θ ^ (2 ^ m + 1)` inside `K` and is a
primitive element of `F` whenever `θ` is a primitive element of `K`. -/
noncomputable def kasamiEta (θ : K) : F := Algebra.norm F θ

/-- Definitional expansion of `kasamiEta`. -/
theorem kasamiEta_def (θ : K) : kasamiEta F θ = Algebra.norm F θ := by
  rfl

end KasamiDef

section KasamiWordAndCode

variable {F K : Type*} [Field F] [Field K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]

/-- The `ZMod 2`-linear Kasami codeword encoding map
`c(α, β) = (Tr_{2m}(α θ^i) + Tr_m(β η^i))_{i=1}^{2^{2m}-1}`. -/
noncomputable def kasamiWord (m : ℕ) (θ : K) :
    K × F →ₗ[ZMod 2] (Fin (kasamiLength m) → ZMod 2) where
  toFun p i :=
    Algebra.trace (ZMod 2) K (p.1 * θ ^ ((i : ℕ) + 1)) +
      Algebra.trace (ZMod 2) F (p.2 * (kasamiEta F θ) ^ ((i : ℕ) + 1))
  map_add' p q := funext fun i ↦ by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add, Pi.add_apply]
    ring
  map_smul' a p := funext fun i ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, Algebra.smul_mul_assoc, map_smul, smul_add,
      Pi.smul_apply, RingHom.id_apply]

/-- Definitional expansion of `kasamiWord`. -/
theorem kasamiWord_def (m : ℕ) (θ : K) (p : K × F) :
    kasamiWord m (F := F) θ p = fun i : Fin (kasamiLength m) ↦
      Algebra.trace (ZMod 2) K (p.1 * θ ^ ((i : ℕ) + 1)) +
        Algebra.trace (ZMod 2) F (p.2 * (kasamiEta F θ) ^ ((i : ℕ) + 1)) := by
  rfl

/-- Coordinate evaluation of `kasamiWord`. -/
@[simp, grind =]
theorem kasamiWord_apply (m : ℕ) (θ : K) (α : K) (β : F) (i : Fin (kasamiLength m)) :
    kasamiWord m θ (α, β) i =
      Algebra.trace (ZMod 2) K (α * θ ^ ((i : ℕ) + 1)) +
        Algebra.trace (ZMod 2) F (β * (kasamiEta F θ) ^ ((i : ℕ) + 1)) := by
  rfl

/-- The binary Kasami code `C = { c(α, β) | α ∈ K, β ∈ F } ≤ Fin (2^(2m) - 1) → ZMod 2`. -/
noncomputable def kasamiCode (m : ℕ) (θ : K) :
    TauCeti.LinearCode (ZMod 2) (Fin (kasamiLength m)) :=
  LinearMap.range (kasamiWord m (F := F) θ)

/-- Definitional expansion of `kasamiCode`. -/
theorem kasamiCode_def (m : ℕ) (θ : K) :
    kasamiCode m (F := F) θ = LinearMap.range (kasamiWord m (F := F) θ) := by
  rfl

/-- Membership characterization of `kasamiCode`. -/
@[simp, grind =]
theorem mem_kasamiCode_iff {m : ℕ} {θ : K} {v : Fin (kasamiLength m) → ZMod 2} :
    v ∈ kasamiCode m (F := F) θ ↔ ∃ α : K, ∃ β : F, kasamiWord m θ (α, β) = v := by
  rw [kasamiCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨⟨α, β⟩, h⟩ ↦ ⟨α, β, h⟩, fun ⟨α, β, h⟩ ↦ ⟨(α, β), h⟩⟩

/-- Every `kasamiWord m θ (α, β)` belongs to `kasamiCode m θ`. -/
theorem kasamiWord_mem_kasamiCode (m : ℕ) (θ : K) (α : K) (β : F) :
    kasamiWord m θ (α, β) ∈ kasamiCode m (F := F) θ :=
  mem_kasamiCode_iff.mpr ⟨α, β, rfl⟩

end KasamiWordAndCode

section KasamiShifts

variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- Inside `K`, `kasamiEta F θ` equals `θ ^ (2 ^ m + 1)`. -/
theorem algebraMap_kasamiEta (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (θ : K) :
    algebraMap F K (kasamiEta F θ) = θ ^ (2 ^ m + 1) :=
  algebraMap_norm_eq_pow_succ hm hF hK θ

/-- Whenever `θ` is a primitive `(2 ^ (2 * m) - 1)`-th root of unity in `K`, `kasamiEta F θ`
is a primitive `(2 ^ m - 1)`-th root of unity in `F`. -/
theorem isPrimitiveRoot_kasamiEta (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    IsPrimitiveRoot (kasamiEta F θ) (2 ^ m - 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hdiv : 2 ^ m + 1 ∣ kasamiLength m := ⟨2 ^ m - 1, by rw [kasamiLength_eq_mul, mul_comm]⟩
  have hpow := hθ.pow_of_dvd (by omega) hdiv
  have hdiv_eq : kasamiLength m / (2 ^ m + 1) = 2 ^ m - 1 := by
    rw [kasamiLength_eq_mul, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv_eq, ← algebraMap_kasamiEta hm hF hK θ] at hpow
  exact (IsPrimitiveRoot.map_iff_of_injective (algebraMap F K).injective).mp hpow

/-- `kasamiEta F θ ≠ 0` when `θ` is primitive (`1 ≤ m`). -/
theorem kasamiEta_ne_zero (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    kasamiEta F θ ≠ 0 :=
  (isPrimitiveRoot_kasamiEta hm hF hK hθ).ne_zero (by
    have h2 : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega)

/-- `(kasamiEta F θ) ^ (kasamiLength m) = 1`. -/
theorem kasamiEta_pow_kasamiLength (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    (kasamiEta F θ) ^ kasamiLength m = 1 := by
  rw [kasamiLength_eq_mul, pow_mul, (isPrimitiveRoot_kasamiEta hm hF hK hθ).pow_eq_one, one_pow]

private lemma pow_mod_eq_pow_of_pow_one {E : Type*} [Monoid E] {n : ℕ} {z : E}
    (hz : z ^ n = 1) (k : ℕ) : z ^ (k % n) = z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]

/-- Left cyclic shift acts on `kasamiWord m θ (α, β)` by multiplying `(α, β)` by `(θ, η)`. -/
theorem leftCyclicShift_kasamiWord (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (α : K) (β : F) :
    (TauCeti.cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm (kasamiWord m θ (α, β)) =
      kasamiWord m θ (α * θ, β * kasamiEta F θ) := by
  have _ : NeZero (kasamiLength m) := neZero_kasamiLength hm
  have hθ_pow : θ ^ kasamiLength m = 1 := hθ.pow_eq_one
  have hη_pow : (kasamiEta F θ) ^ kasamiLength m = 1 :=
    kasamiEta_pow_kasamiLength hm hF hK hθ
  funext i
  rw [TauCeti.cyclicShiftEquiv_symm_apply, kasamiWord_apply, kasamiWord_apply,
    TauCeti.cyclicShiftPerm_apply_val]
  have hpow1 : θ ^ (((i : ℕ) + 1) % kasamiLength m + 1) = θ * θ ^ ((i : ℕ) + 1) := by
    rw [pow_succ, pow_mod_eq_pow_of_pow_one hθ_pow, mul_comm θ, pow_succ']
  have hpow2 : (kasamiEta F θ) ^ (((i : ℕ) + 1) % kasamiLength m + 1) =
      kasamiEta F θ * (kasamiEta F θ) ^ ((i : ℕ) + 1) := by
    rw [pow_succ, pow_mod_eq_pow_of_pow_one hη_pow, mul_comm (kasamiEta F θ), pow_succ']
  rw [hpow1, hpow2, ← mul_assoc, ← mul_assoc]

/-- Iterated left cyclic shifts multiply `(α, β)` by `(θ ^ t, η ^ t)`. -/
theorem leftCyclicShift_pow_kasamiWord (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (t : ℕ) (α : K) (β : F) :
    (((TauCeti.cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ t)
        (kasamiWord m θ (α, β))) =
      kasamiWord m θ (α * θ ^ t, β * (kasamiEta F θ) ^ t) := by
  induction t generalizing α β with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, leftCyclicShift_kasamiWord hm hF hK hθ,
      pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]

/-- The Kasami code `kasamiCode m θ` is cyclic. -/
theorem isCyclicCode_kasamiCode (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    TauCeti.IsCyclicCode (kasamiCode m (F := F) θ) := by
  have _ : NeZero (kasamiLength m) := neZero_kasamiLength hm
  intro v hv
  obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp hv
  have hθ_inv : θ ^ (kasamiLength m - 1) * θ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (kasamiLength_pos hm), hθ.pow_eq_one]
  have hη_inv : (kasamiEta F θ) ^ (kasamiLength m - 1) * kasamiEta F θ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (kasamiLength_pos hm),
      kasamiEta_pow_kasamiLength hm hF hK hθ]
  have hr : TauCeti.cyclicShift (ZMod 2) (kasamiLength m) (kasamiWord m θ (α, β)) =
      kasamiWord m θ (α * θ ^ (kasamiLength m - 1),
        β * (kasamiEta F θ) ^ (kasamiLength m - 1)) := by
    apply (TauCeti.cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm.injective
    rw [TauCeti.cyclicShift_def, LinearEquiv.coe_toLinearMap,
      (TauCeti.cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm_apply_apply,
      leftCyclicShift_kasamiWord hm hF hK hθ, mul_assoc, hθ_inv, mul_one,
      mul_assoc, hη_inv, mul_one]
  rw [hr]
  exact kasamiWord_mem_kasamiCode m θ _ _

end KasamiShifts

/-! ### Exponential sum `S(α, β)` carrier -/

section KasamiCharSumDef

variable (F K : Type*) [Field F] [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]

/-- The Kasami exponential sum
$S(\alpha, \beta) = \sum_{x \in K^\times} (-1)^{\mathrm{Tr}_{2m}(\alpha x) +
\mathrm{Tr}_m(\beta x^{q+1})}$, written with $x^{q+1} = \mathrm{N}_{K/F}(x)$. -/
noncomputable def kasamiCharSum (α : K) (β : F) : ℤ :=
  ∑ x : Kˣ, (-1 : ℤ) ^
    (Algebra.trace (ZMod 2) K (α * (x : K)) +
      Algebra.trace (ZMod 2) F (β * Algebra.norm F (x : K))).val

/-- Definitional expansion of `kasamiCharSum`. -/
theorem kasamiCharSum_def (α : K) (β : F) :
    kasamiCharSum F K α β = ∑ x : Kˣ, (-1 : ℤ) ^
      (Algebra.trace (ZMod 2) K (α * (x : K)) +
        Algebra.trace (ZMod 2) F (β * Algebra.norm F (x : K))).val := by
  rfl

end KasamiCharSumDef

end Papers.arxiv_2112_04019
