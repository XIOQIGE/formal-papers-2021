module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.NumberTheory.LocalField.Different.Wild
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.TotallyRamified
import TauCeti.RingTheory.Ideal.Inertia
import TauCeti.RingTheory.LocalRing.Pointwise

/-!
# Galois-Invariant Local Representatives

Let `E / F` be a finite Galois extension of nonarchimedean local fields with Galois group
`G = Gal(E / F)`, maximal ideal `𝓂[E]` of `𝒪[E]`, and residue quotient maps
`π_k : 𝒪[E] → 𝒪[E] ⧸ 𝓂[E] ^ k`. When `E / F` is wildly ramified, a single `G`-invariant set of
representatives of `𝒪[E] ⧸ 𝓂[E] ^ k` need not exist; instead, for any multiple `d` of `#G`, one
can find a constant `c` (independent of `k`) and a `G`-invariant finite subset `A ⊆ 𝒪[E]` whose
`G`-orbits are all free of size `#G`, such that `π_k` restricts to a `d`-to-`1` surjection from
`A` onto `𝒪[E] ⧸ 𝓂[E] ^ k` while `π_{k + c}` is injective on `A`.

For mixed-characteristic `p`-adic local fields, we also establish the sharp ramification bound on
the Galois displacement `v_E(α - σ α)` of an integral algebra generator `α` of `𝒪[E]` over `𝒪[F]`,
namely `v_E(α - σ α) ≤ e(E / p) / (p - 1) + 1`, and deduce the explicit upper bound
`c ≤ e(E / F) * (d + #G + e(F / p) / (p - 1) + 1)`. We include the explicit `2`-adic witness
`ℚ₂(√2) / ℚ₂`, where every integral algebra generator (including the unit generator `1 + √2`) has
Galois displacement valuation `3 > 2 = e(ℚ₂(√2) / 2) / (2 - 1)`, showing that the `+ 1` term in
the intermediate generator displacement bound is sharp.

## Main results

* `Papers.«arxiv-2101.08631».prop_galois_representatives`: existence of `G`-invariant `d`-to-`1`
  lifts of `𝒪[E] ⧸ 𝓂[E] ^ k` separated modulo `𝓂[E] ^ (k + c)` for general local fields.
* `Papers.«arxiv-2101.08631».injOn_quotient_mk_of_le`: monotonicity of injectivity modulo powers
  of `𝓂[E]`.
* `Papers.«arxiv-2101.08631».generator_displacement_le`: sharp upper bound
  `v_E(α - σ α) ≤ e(E / p) / (p - 1) + 1` for an integral algebra generator `α`.
* `Papers.«arxiv-2101.08631».ceil_add_div_ramificationIndex_le`: ceiling comparison showing that
  `#G + ⌈c₀ / e(E / F)⌉ ≤ #G + e(F / p) / (p - 1) + 1` holds whenever `c₀ ≤ e(E / p) / (p - 1) + 1`.
* `Papers.«arxiv-2101.08631».prop_galois_representatives_padic`: explicit `p`-adic bound on `c`.
* `Papers.«arxiv-2101.08631».erratum_dyadicSqrtTwo_displacement`,
  `Papers.«arxiv-2101.08631».erratum_dyadicSqrtTwo_counterexample`, and
  `Papers.«arxiv-2101.08631».dyadicSqrtTwo_galois_representatives`: explicit verification on
  `ℚ₂(√2) / ℚ₂` that every integral generator has displacement valuation `3 > 2`, and
  instantiation of the local representatives theorem on `ℚ₂(√2) / ℚ₂`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2101_08631

section ArithmeticHelpers

/-- Ceiling division bound: for `e ≥ 1` and `k : ℕ`, `k ≤ e * ((k + e - 1) / e)` and
`e * ((k + e - 1) / e) ≤ k + e - 1`. -/
private lemma le_mul_ceilDiv_and_mul_ceilDiv_le {k e : ℕ} (he : 0 < e) :
    k ≤ e * ((k + e - 1) / e) ∧ e * ((k + e - 1) / e) ≤ k + e - 1 := by
  have h1 : e * ((k + e - 1) / e) ≤ k + e - 1 := Nat.mul_div_le (k + e - 1) e
  have h2 : k + e - 1 < e * ((k + e - 1) / e) + e := by
    have hlt := @Nat.lt_div_mul_add (k + e - 1) e he
    rwa [mul_comm] at hlt
  omega

/-- For any prime `p` and positive integer `m`, `padicValNat p m * (p - 1) ≤ m - 1`. -/
private lemma padicValNat_mul_sub_one_le {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    padicValNat p m * (p - 1) ≤ m - 1 := by
  have hpow_le : p ^ padicValNat p m ≤ m := by
    rw [Nat.padicValNat_def]
    exact Nat.le_of_dvd hm (pow_multiplicity_dvd p m)
  have hind : ∀ k : ℕ, k * (p - 1) + 1 ≤ p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hp_sub : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
        have hmul : p ^ k + (p - 1) ≤ p ^ k * p := by nlinarith
        rw [Nat.succ_mul, pow_succ]
        omega
  have h := hind (padicValNat p m)
  omega

end ArithmeticHelpers

section GeneralLocalFields

private lemma sub_smul_ne_zero_of_adjoin_eq_top
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) : α - σ • α ≠ 0 := by
  intro h
  apply hσ
  have hzero : σ • α - α = 0 := by rw [← neg_sub, h, neg_zero]
  refine FaithfulSMul.eq_of_smul_eq_smul (α := 𝒪[E]) fun x ↦ sub_eq_zero.mp ?_
  exact zero_dvd_iff.mp (hzero ▸ TauCeti.smul_sub_dvd_smul_sub_of_adjoin_singleton_eq_top hα σ x)

private lemma addVal_uniformizer_pow_mul_one_sub_pow
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {θ : 𝒪[F]} (hθ : Irreducible θ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    IsDiscreteValuationRing.addVal 𝒪[F] (θ ^ n * (1 - θ ^ m)) = (n : ℕ∞) := by
  have hθ1 : IsDiscreteValuationRing.addVal 𝒪[F] θ = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer hθ
  have hlt : IsDiscreteValuationRing.addVal 𝒪[F] (1 : 𝒪[F]) <
      IsDiscreteValuationRing.addVal 𝒪[F] (-(θ ^ m)) := by
    rw [AddValuation.map_one, AddValuation.map_neg, AddValuation.map_pow, hθ1, nsmul_eq_mul,
      mul_one]
    exact_mod_cast hm
  have hunit : IsDiscreteValuationRing.addVal 𝒪[F] (1 - θ ^ m) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left _ hlt, AddValuation.map_one]
  rw [AddValuation.map_mul, AddValuation.map_pow, hθ1, nsmul_eq_mul, mul_one, hunit, add_zero]

private lemma le_addVal_algebraMap_uniformizer_pow_sub
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    {θ : 𝒪[F]} (hθ : Irreducible θ) (n j₁ j₂ : ℕ) :
    ((TauCeti.ramificationIndex F E * n : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal 𝒪[E]
        (algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + j₁)) - algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + j₂))) := by
  have hfac : algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + j₁)) - algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + j₂)) =
      algebraMap 𝒪[F] 𝒪[E] (θ ^ n * (θ ^ j₁ - θ ^ j₂)) := by
    rw [← map_sub, pow_add, pow_add, mul_sub]
  rw [hfac, TauCeti.addVal_algebraMap, AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer hθ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
    ← Nat.cast_mul]
  exact le_self_add

private lemma addVal_algebraMap_uniformizer_pow_sub_eq
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    {θ : 𝒪[F]} (hθ : Irreducible θ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    IsDiscreteValuationRing.addVal 𝒪[E]
        (algebraMap 𝒪[F] 𝒪[E] (θ ^ n) - algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + m))) =
      ((TauCeti.ramificationIndex F E * n : ℕ) : ℕ∞) := by
  have hfac : algebraMap 𝒪[F] 𝒪[E] (θ ^ n) - algebraMap 𝒪[F] 𝒪[E] (θ ^ (n + m)) =
      algebraMap 𝒪[F] 𝒪[E] (θ ^ n * (1 - θ ^ m)) := by
    rw [← map_sub, pow_add, mul_sub, mul_one]
  rw [hfac, TauCeti.addVal_algebraMap, addVal_uniformizer_pow_mul_one_sub_pow hθ n hm,
    nsmul_eq_mul, Nat.cast_mul]

private lemma choose_shift_exponent
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    (a₀ : 𝒪[E]) (k₀ : ℕ) :
    ∃ n₀ : ℕ, n₀ < Nat.card (E ≃ₐ[F] E) ∧
      ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
        IsDiscreteValuationRing.addVal 𝒪[E] (a₀ - σ • a₀) ≠
          ((TauCeti.ramificationIndex F E * (k₀ + n₀) : ℕ) : ℕ∞) +
            IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) := by
  classical
  let G := (E ≃ₐ[F] E)
  let e := TauCeti.ramificationIndex F E
  have he : 0 < e := TauCeti.ramificationIndex_pos
  let bad : G → Finset ℕ := fun σ ↦
    (Finset.range (Fintype.card G)).filter fun n ↦
      IsDiscreteValuationRing.addVal 𝒪[E] (a₀ - σ • a₀) =
        ((e * (k₀ + n) : ℕ) : ℕ∞) + IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)
  have hbad_le : ∀ σ ∈ (Finset.univ : Finset G).erase 1, (bad σ).card ≤ 1 := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hne : IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) ≠ ⊤ :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.2 (sub_smul_ne_zero_of_adjoin_eq_top hα hσ1)
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hne
    refine Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ ↦ ?_
    have hn₁' := (Finset.mem_filter.mp hn₁).2
    have hn₂' := (Finset.mem_filter.mp hn₂).2
    have heq := hn₁'.symm.trans hn₂'
    rw [← hv, ← Nat.cast_add, ← Nat.cast_add, ENat.natCast_inj] at heq
    have hmul : e * (k₀ + n₁) = e * (k₀ + n₂) := Nat.add_right_cancel heq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left he hmul)
  let allBad : Finset ℕ := ((Finset.univ : Finset G).erase 1).biUnion bad
  have hallBad_lt : allBad.card < (Finset.range (Fintype.card G)).card := by
    have h1 : allBad.card ≤ ∑ σ ∈ (Finset.univ : Finset G).erase 1, (bad σ).card :=
      Finset.card_biUnion_le
    have h2 : ∑ σ ∈ (Finset.univ : Finset G).erase 1, (bad σ).card ≤
        ∑ _σ ∈ (Finset.univ : Finset G).erase 1, 1 := Finset.sum_le_sum hbad_le
    have h3 : ∑ _σ ∈ (Finset.univ : Finset G).erase 1, 1 = Fintype.card G - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (1 : G))]
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    rw [Finset.card_range]
    omega
  have hnonempty : ((Finset.range (Fintype.card G)) \ allBad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact (Finset.card_le_card hempty).not_gt hallBad_lt
  obtain ⟨n₀, hn₀⟩ := hnonempty
  rw [Finset.mem_sdiff, Finset.mem_range] at hn₀
  refine ⟨n₀, by simpa [Nat.card_eq_fintype_card] using hn₀.1, fun σ hσ hbad ↦ ?_⟩
  apply hn₀.2
  refine Finset.mem_biUnion.2 ⟨σ, Finset.mem_erase.2 ⟨hσ, Finset.mem_univ σ⟩, ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hn₀.1, hbad⟩

private lemma exists_good_lift_of_generator
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    {c₀ : ℕ} (hc₀ : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat ≤ c₀)
    {θ : 𝒪[F]} (hθ : Irreducible θ) (k : ℕ)
    (x : 𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ k)) :
    let e := TauCeti.ramificationIndex F E
    let c₁ := Nat.card (E ≃ₐ[F] E) + (c₀ + e - 1) / e
    ∃ a : 𝒪[E], Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ k) a = x ∧
      ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
        IsDiscreteValuationRing.addVal 𝒪[E] (a - σ • a) < ((k + e * c₁ : ℕ) : ℕ∞) := by
  classical
  intro e c₁
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective x
  have he : 0 < e := TauCeti.ramificationIndex_pos
  let k₀ := (k + e - 1) / e
  have hk₀ := le_mul_ceilDiv_and_mul_ceilDiv_le (k := k) he
  obtain ⟨n₀, hn₀_lt, hn₀_ne⟩ := choose_shift_exponent hα a₀ k₀
  let a : 𝒪[E] := a₀ + algebraMap 𝒪[F] 𝒪[E] (θ ^ (n₀ + k₀)) * α
  refine ⟨a, ?_, fun σ hσ ↦ ?_⟩
  · rw [← ha₀, TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal, add_sub_cancel_left,
      AddValuation.map_mul, TauCeti.addVal_algebraMap, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_uniformizer hθ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      ← Nat.cast_mul]
    have hk_le : (k : ℕ∞) ≤ ((e * (n₀ + k₀) : ℕ) : ℕ∞) := by
      exact_mod_cast hk₀.1.trans (Nat.mul_le_mul_left e (Nat.le_add_left k₀ n₀))
    exact hk_le.trans le_self_add
  · have hdiff : a - σ • a =
        (a₀ - σ • a₀) + algebraMap 𝒪[F] 𝒪[E] (θ ^ (n₀ + k₀)) * (α - σ • α) := by
      rw [smul_add, smul_mul', smul_algebraMap]
      ring
    have hval2 : IsDiscreteValuationRing.addVal 𝒪[E]
        (algebraMap 𝒪[F] 𝒪[E] (θ ^ (n₀ + k₀)) * (α - σ • α)) =
        ((e * (k₀ + n₀) : ℕ) : ℕ∞) + IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) := by
      rw [AddValuation.map_mul, TauCeti.addVal_algebraMap, AddValuation.map_pow,
        IsDiscreteValuationRing.addVal_uniformizer hθ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
        ← Nat.cast_mul, add_comm n₀ k₀]
    have hne : IsDiscreteValuationRing.addVal 𝒪[E] (a₀ - σ • a₀) ≠
        IsDiscreteValuationRing.addVal 𝒪[E]
          (algebraMap 𝒪[F] 𝒪[E] (θ ^ (n₀ + k₀)) * (α - σ • α)) := by
      rw [hval2]
      exact hn₀_ne σ hσ
    have hle : IsDiscreteValuationRing.addVal 𝒪[E] (a - σ • a) ≤
        ((e * (k₀ + n₀) : ℕ) : ℕ∞) + IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) := by
      rw [hdiff, AddValuation.map_add_of_distinct_val _ hne, hval2]
      exact min_le_right _ _
    have hne_top : IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) ≠ ⊤ :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.2 (sub_smul_ne_zero_of_adjoin_eq_top hα hσ)
    have hval_le_c₀ : IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) ≤ (c₀ : ℕ∞) := by
      rw [← ENat.natCast_toNat hne_top]
      exact_mod_cast hc₀ σ hσ
    have hc₀_ceil := le_mul_ceilDiv_and_mul_ceilDiv_le (k := c₀) he
    have hlt_nat : e * (k₀ + n₀) + c₀ < k + e * c₁ := by
      have hn₀_le : n₀ ≤ Nat.card (E ≃ₐ[F] E) - 1 := Nat.le_pred_of_lt hn₀_lt
      have hG_pos : 1 ≤ Nat.card (E ≃ₐ[F] E) := Nat.card_pos
      have hG_mul : e * (Nat.card (E ≃ₐ[F] E) - 1) + e = e * Nat.card (E ≃ₐ[F] E) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hG_pos]
      have hc₁_def : e * c₁ = e * Nat.card (E ≃ₐ[F] E) + e * ((c₀ + e - 1) / e) := by
        dsimp [c₁]
        rw [Nat.mul_add]
      calc
        e * (k₀ + n₀) + c₀
            = e * k₀ + e * n₀ + c₀ := by ring
        _ ≤ (k + e - 1) + e * (Nat.card (E ≃ₐ[F] E) - 1) + e * ((c₀ + e - 1) / e) := by
            gcongr
            · exact hk₀.2
            · exact hc₀_ceil.1
        _ < k + e * c₁ := by omega
    calc
      IsDiscreteValuationRing.addVal 𝒪[E] (a - σ • a)
          ≤ ((e * (k₀ + n₀) : ℕ) : ℕ∞) + (c₀ : ℕ∞) :=
        hle.trans (add_le_add le_rfl hval_le_c₀)
      _ = ((e * (k₀ + n₀) + c₀ : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ < ((k + e * c₁ : ℕ) : ℕ∞) := by exact_mod_cast hlt_nat

private lemma exists_representatives_of_generator
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    {c₀ : ℕ} (hc₀ : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat ≤ c₀)
    {d : ℕ} (hd : Nat.card (E ≃ₐ[F] E) ∣ d) (k : ℕ) :
    let e := TauCeti.ramificationIndex F E
    let c₁ := Nat.card (E ≃ₐ[F] E) + (c₀ + e - 1) / e
    let c := e * (d + c₁)
    ∃ A : Finset 𝒪[E],
      (∀ σ : E ≃ₐ[F] E, ∀ a ∈ A, σ • a ∈ A) ∧
      (∀ a ∈ A, Nat.card (MulAction.orbit (E ≃ₐ[F] E) a) = Nat.card (E ≃ₐ[F] E)) ∧
      (∀ y : 𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ k),
        let _ := Classical.propDecidable
        (A.filter fun a ↦ Ideal.Quotient.mk _ a = y).card = d) ∧
      Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) A := by
  classical
  intro e c₁ c
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨∅, fun _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ rfl, by simp⟩
  obtain ⟨θ, hθ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have he : 0 < e := TauCeti.ramificationIndex_pos
  let k₀ := (k + e - 1) / e
  have hk₀ := le_mul_ceilDiv_and_mul_ceilDiv_le (k := k) he
  let G := (E ≃ₐ[F] E)
  let Q := 𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ k)
  let πk : 𝒪[E] →+* Q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ k)
  let πkc : 𝒪[E] →+* (𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) :=
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))
  let act : G → Q → Q := fun σ ↦
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal 𝒪[E] ^ k)
      (πk.comp (MulSemiringAction.toRingHom G 𝒪[E] σ))
      fun z hz ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact (TauCeti.IsLocalRing.smul_mem_maximalIdeal_pow_iff σ).2 hz
  let _ : MulAction G Q :=
    { smul := act
      one_smul := fun q ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        change πk ((1 : G) • z) = πk z
        rw [one_smul]
      mul_smul := fun σ τ q ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        change πk ((σ * τ) • z) = πk (σ • (τ • z))
        rw [mul_smul] }
  have hπk_smul : ∀ (σ : G) (z : 𝒪[E]), πk (σ • z) = σ • πk z := fun _ _ ↦ rfl
  have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (by
    rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
    exact pow_ne_zero k Nat.card_pos.ne')
  let _ := Fintype.ofFinite Q
  have hclaim : ∀ n : ℕ, ∀ X : Finset Q, X.card = n →
      (∀ σ : G, ∀ y ∈ X, σ • y ∈ X) →
      ∃ A : Finset 𝒪[E],
        (∀ σ : G, ∀ z ∈ A, σ • z ∈ A) ∧
        (∀ z ∈ A, Nat.card (MulAction.orbit G z) = Nat.card G) ∧
        (∀ y : Q, (A.filter fun z ↦ πk z = y).card = if y ∈ X then d else 0) ∧
        Set.InjOn πkc A := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro X hXn hXG
        rcases X.eq_empty_or_nonempty with rfl | ⟨x, hxX⟩
        · refine ⟨∅, fun _ _ h ↦ absurd h (Finset.notMem_empty _),
            fun _ h ↦ absurd h (Finset.notMem_empty _), fun y ↦ by simp, by simp⟩
        let orbX : Finset Q := (MulAction.orbit G x).toFinset
        let X' : Finset Q := X \ orbX
        have hX'G : ∀ σ : G, ∀ y ∈ X', σ • y ∈ X' := by
          intro σ y hy
          rw [Finset.mem_sdiff, Set.mem_toFinset] at hy ⊢
          refine ⟨hXG σ y hy.1, fun horb ↦ hy.2 ?_⟩
          obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp horb
          refine MulAction.mem_orbit_iff.mpr ⟨σ⁻¹ * τ, ?_⟩
          rw [mul_smul, hτ, inv_smul_smul]
        have hx_orb : x ∈ orbX := Set.mem_toFinset.mpr (MulAction.mem_orbit_self x)
        have hX'_lt : X'.card < n := by
          rw [← hXn]
          exact Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).2
              ⟨x, hxX, fun hx' ↦ (Finset.mem_sdiff.mp hx').2 hx_orb⟩)
        obtain ⟨A', hA'G, hA'orb, hA'card, hA'inj⟩ := ih X'.card hX'_lt X' rfl hX'G
        obtain ⟨a, ha_mk, ha_val⟩ := exists_good_lift_of_generator hα hc₀ hθ k x
        let s : ℕ := Nat.card (MulAction.stabilizer G x)
        have hs_dvd_G : s ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer G x)
        have hs_dvd_d : s ∣ d := dvd_trans hs_dvd_G hd
        have hs_pos : 0 < s := Nat.card_pos
        let m : ℕ := d / s
        have hm_le_d : m ≤ d := Nat.div_le_self d s
        have hsm : s * m = d := Nat.mul_div_cancel' hs_dvd_d
        let b : ℕ → 𝒪[E] := fun j ↦ a + algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + j))
        have hb_mk : ∀ j : ℕ, πk (b j) = x := fun j ↦ by
          rw [← ha_mk, TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal,
            add_sub_cancel_left, TauCeti.addVal_algebraMap, AddValuation.map_pow,
            IsDiscreteValuationRing.addVal_uniformizer hθ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
            ← Nat.cast_mul]
          have hkj : k ≤ e * (k₀ + c₁ + j) := hk₀.1.trans
            (Nat.mul_le_mul_left e ((Nat.le_add_right k₀ c₁).trans (Nat.le_add_right _ j)))
          exact_mod_cast hkj
        have hinj_pair : ∀ σ₁ σ₂ : G, ∀ j₁ j₂ : ℕ, j₁ < m → j₂ < m →
            πkc (σ₁ • b j₁) = πkc (σ₂ • b j₂) → σ₁ = σ₂ ∧ j₁ = j₂ := by
          intro σ₁ σ₂ j₁ j₂ hj₁ hj₂ hmk
          let σ : G := σ₂⁻¹ * σ₁
          have hmk' : ((k + c : ℕ) : ℕ∞) ≤
              IsDiscreteValuationRing.addVal 𝒪[E] (σ • b j₁ - b j₂) := by
            have hinv : σ • b j₁ - b j₂ = σ₂⁻¹ • (σ₁ • b j₁ - σ₂ • b j₂) := by
              dsimp [σ]
              rw [smul_sub, mul_smul, inv_smul_smul]
            have hmem1 : σ₁ • b j₁ - σ₂ • b j₂ ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c) :=
              Ideal.Quotient.eq.mp hmk
            have hmem2 : σ • b j₁ - b j₂ ∈ IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c) := by
              rw [hinv]
              exact (TauCeti.IsLocalRing.smul_mem_maximalIdeal_pow_iff σ₂⁻¹).2 hmem1
            exact TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hmem2
          have hsplit : σ • b j₁ - b j₂ = (σ • a - a) +
              (algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + j₁)) -
                algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + j₂))) := by
            dsimp [b]
            rw [smul_add, smul_algebraMap]
            ring
          have hσ_eq : σ = 1 := by
            by_contra hσ1
            have h1 : IsDiscreteValuationRing.addVal 𝒪[E] (σ • a - a) <
                ((k + e * c₁ : ℕ) : ℕ∞) := by
              rw [AddValuation.map_sub_swap]
              exact ha_val σ hσ1
            have h2 : ((k + e * c₁ : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[E]
                (algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + j₁)) -
                  algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + j₂))) := by
              have hle_k : ((k + e * c₁ : ℕ) : ℕ∞) ≤ ((e * (k₀ + c₁) : ℕ) : ℕ∞) := by
                have hle_nat : k + e * c₁ ≤ e * (k₀ + c₁) := by
                  rw [Nat.mul_add e k₀ c₁]
                  exact Nat.add_le_add_right hk₀.1 (e * c₁)
                exact_mod_cast hle_nat
              exact hle_k.trans (le_addVal_algebraMap_uniformizer_pow_sub hθ (k₀ + c₁) j₁ j₂)
            have hlt_terms := h1.trans_le h2
            have hval_eq : IsDiscreteValuationRing.addVal 𝒪[E] (σ • b j₁ - b j₂) =
                IsDiscreteValuationRing.addVal 𝒪[E] (σ • a - a) := by
              rw [hsplit]
              exact AddValuation.map_add_eq_of_lt_left _ hlt_terms
            have hle_kc : ((k + c : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[E] (σ • a - a) :=
              hval_eq ▸ hmk'
            have hlt_kc : IsDiscreteValuationRing.addVal 𝒪[E] (σ • a - a) <
                ((k + c : ℕ) : ℕ∞) := by
              have hle_c : k + e * c₁ ≤ k + c := by
                dsimp [c]
                exact Nat.add_le_add_left (Nat.mul_le_mul_left e (Nat.le_add_left c₁ d)) k
              exact h1.trans_le (by exact_mod_cast hle_c)
            exact (hlt_kc.trans_le hle_kc).false
          have hσ₁₂ : σ₁ = σ₂ := (inv_mul_eq_one.mp hσ_eq).symm
          refine ⟨hσ₁₂, ?_⟩
          by_contra hj12
          have hj_lt : ∀ u v : ℕ, u < v → v < m →
              IsDiscreteValuationRing.addVal 𝒪[E] (b u - b v) < ((k + c : ℕ) : ℕ∞) := by
            intro u v huv hvm
            have hdiff_uv : b u - b v = algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + u)) -
                algebraMap 𝒪[F] 𝒪[E] (θ ^ (k₀ + c₁ + u + (v - u))) := by
              dsimp [b]
              rw [show k₀ + c₁ + u + (v - u) = k₀ + c₁ + v by omega]
              ring
            rw [hdiff_uv, addVal_algebraMap_uniformizer_pow_sub_eq hθ (k₀ + c₁ + u)
              (Nat.sub_pos_of_lt huv)]
            have hu_le : u + 1 ≤ d := (huv.trans hvm).trans_le hm_le_d
            have hlt_nat : e * (k₀ + c₁ + u) < k + c := by
              have h1 : e * u + e = e * (u + 1) := by ring
              have h2 : e * (u + 1) ≤ e * d := Nat.mul_le_mul_left e hu_le
              have hpos : 0 < e * d := Nat.mul_pos he hd_pos
              calc
                e * (k₀ + c₁ + u) = e * k₀ + e * c₁ + e * u := by ring
                _ ≤ (k + e - 1) + e * c₁ + e * u := by gcongr; exact hk₀.2
                _ < k + e * d + e * c₁ := by omega
                _ = k + c := by dsimp [c]; ring
            exact_mod_cast hlt_nat
          rw [hσ_eq, one_smul] at hmk'
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact ((hj_lt j₁ j₂ hlt hj₂).trans_le hmk').false
          · exact hj12 rfl
          · rw [AddValuation.map_sub_swap] at hmk'
            exact ((hj_lt j₂ j₁ hgt hj₁).trans_le hmk').false
        let U : Finset (G × ℕ) := (Finset.univ : Finset G) ×ˢ Finset.range m
        let f : G × ℕ → 𝒪[E] := fun p ↦ p.1 • b p.2
        let S : Finset 𝒪[E] := U.image f
        have hf_inj : Set.InjOn f U := by
          intro p₁ hp₁ p₂ hp₂ hfp
          rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
            Finset.mem_range] at hp₁ hp₂
          have hmk : πkc (f p₁) = πkc (f p₂) := congrArg πkc hfp
          obtain ⟨h1, h2⟩ := hinj_pair p₁.1 p₂.1 p₁.2 p₂.2 hp₁.2 hp₂.2 hmk
          exact Prod.ext h1 h2
        have hS_orb : ∀ σ : G, ∀ j : ℕ, j < m →
            Nat.card (MulAction.orbit G (σ • b j)) = Nat.card G := by
          intro σ j hj
          have horb_eq : MulAction.orbit G (σ • b j) = Set.range (fun τ : G ↦ τ • b j) := by
            ext z
            simp only [MulAction.mem_orbit_iff, Set.mem_range]
            constructor
            · rintro ⟨τ, rfl⟩
              exact ⟨τ * σ, mul_smul τ σ (b j)⟩
            · rintro ⟨τ, rfl⟩
              exact ⟨τ * σ⁻¹, by rw [mul_smul, inv_smul_smul]⟩
          rw [horb_eq, Nat.card_range_of_injective]
          intro τ₁ τ₂ hτ
          exact (hinj_pair τ₁ τ₂ j j hj hj (congrArg πkc hτ)).1
        have hS_mk : ∀ p ∈ U, πk (f p) = p.1 • x := by
          intro p _
          dsimp [f]
          rw [hπk_smul, hb_mk p.2]
        have hdisj_mk : ∀ a' ∈ A', ∀ z ∈ S, πk a' ≠ πk z := by
          intro a' ha' z hz heq
          obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hz
          rw [hS_mk p hpU] at heq
          have hmem_filt : a' ∈ A'.filter fun w ↦ πk w = p.1 • x :=
            Finset.mem_filter.2 ⟨ha', heq⟩
          have hcard_pos : 0 < (A'.filter fun w ↦ πk w = p.1 • x).card :=
            Finset.card_pos.2 ⟨a', hmem_filt⟩
          rw [hA'card (p.1 • x)] at hcard_pos
          split_ifs at hcard_pos with hmemX'
          · exact (Finset.mem_sdiff.mp hmemX').2
              (Set.mem_toFinset.mpr (MulAction.mem_orbit_iff.mpr ⟨p.1, rfl⟩))
          · exact Nat.lt_irrefl 0 hcard_pos
        have hdisj : Disjoint A' S := by
          rw [Finset.disjoint_left]
          intro a' ha' ha'S
          exact hdisj_mk a' ha' a' ha'S rfl
        refine ⟨A' ∪ S, ?_, ?_, ?_, ?_⟩
        · intro σ z hz
          rcases Finset.mem_union.mp hz with hzA' | hzS
          · exact Finset.mem_union_left S (hA'G σ z hzA')
          · obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hzS
            rw [Finset.mem_product] at hpU
            exact Finset.mem_union_right A' (Finset.mem_image.2
              ⟨(σ * p.1, p.2), Finset.mem_product.2 ⟨Finset.mem_univ _, hpU.2⟩,
                by simp [f, mul_smul]⟩)
        · intro z hz
          rcases Finset.mem_union.mp hz with hzA' | hzS
          · exact hA'orb z hzA'
          · obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hzS
            rw [Finset.mem_product, Finset.mem_range] at hpU
            exact hS_orb p.1 p.2 hpU.2
        · intro y
          rw [Finset.filter_union, Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
          have hS_filt : (S.filter fun z ↦ πk z = y).card =
              if y ∈ orbX then d else 0 := by
            have himg_filt : S.filter (fun z ↦ πk z = y) =
                (U.filter fun p ↦ p.1 • x = y).image f := by
              ext z
              dsimp [S]
              simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨p, hpU, rfl⟩, hzy⟩
                refine ⟨p, ⟨hpU, ?_⟩, rfl⟩
                rwa [← hS_mk p hpU]
              · rintro ⟨p, ⟨hpU, hpy⟩, rfl⟩
                exact ⟨⟨p, hpU, rfl⟩, (hS_mk p hpU).trans hpy⟩
            rw [himg_filt, Finset.card_image_of_injOn
              (hf_inj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
            have hU_filt : U.filter (fun p ↦ p.1 • x = y) =
                (Finset.univ.filter fun σ : G ↦ σ • x = y) ×ˢ Finset.range m := by
              ext p
              dsimp [U]
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              tauto
            rw [hU_filt, Finset.card_product, Finset.card_range]
            split_ifs with hy_orb
            · obtain ⟨σ₀, hσ₀⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hy_orb)
              let eStab : MulAction.stabilizer G x ≃
                  {σ : G // σ ∈ Finset.univ.filter fun τ : G ↦ τ • x = y} :=
                { toFun := fun τ ↦ ⟨σ₀ * (τ : G),
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [mul_smul, τ.2, hσ₀]⟩⟩
                  invFun := fun σ ↦ ⟨σ₀⁻¹ * (σ : G), by
                    rw [MulAction.mem_stabilizer_iff, mul_smul, (Finset.mem_filter.1 σ.2).2,
                      ← hσ₀, inv_smul_smul]⟩
                  left_inv := fun τ ↦ Subtype.ext (inv_mul_cancel_left σ₀ (τ : G))
                  right_inv := fun σ ↦ Subtype.ext (mul_inv_cancel_left σ₀ (σ : G)) }
              have hG_filt : (Finset.univ.filter fun σ : G ↦ σ • x = y).card = s := by
                rw [← Fintype.card_coe (Finset.univ.filter fun σ : G ↦ σ • x = y)]
                exact (Fintype.card_congr eStab.symm).trans (Nat.card_eq_fintype_card).symm
              rw [hG_filt, hsm]
            · have hempty : Finset.univ.filter (fun σ : G ↦ σ • x = y) = ∅ := by
                ext σ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false]
                intro hσ
                exact hy_orb (Set.mem_toFinset.mpr (MulAction.mem_orbit_iff.mpr ⟨σ, hσ⟩))
              rw [hempty, Finset.card_empty, zero_mul]
          rw [hA'card y, hS_filt]
          by_cases hyX : y ∈ X <;> by_cases hyOrb : y ∈ orbX
          · have hyX' : y ∉ X' := fun h ↦ (Finset.mem_sdiff.mp h).2 hyOrb
            simp [hyX, hyOrb, hyX']
          · have hyX' : y ∈ X' := Finset.mem_sdiff.mpr ⟨hyX, hyOrb⟩
            simp [hyX, hyOrb, hyX']
          · obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hyOrb)
            exact absurd (hXG σ x hxX) hyX
          · have hyX' : y ∉ X' := fun h ↦ hyX (Finset.mem_sdiff.mp h).1
            simp [hyX, hyOrb, hyX']
        · intro z₁ hz₁ z₂ hz₂ hmk
          have hle_k : ((k : ℕ) : ℕ∞) ≤ ((k + c : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_right k c
          have hmk_k : πk z₁ = πk z₂ := by
            rw [TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal] at hmk ⊢
            exact hle_k.trans hmk
          rcases Finset.mem_union.mp hz₁ with hz₁A' | hz₁S <;>
            rcases Finset.mem_union.mp hz₂ with hz₂A' | hz₂S
          · exact hA'inj hz₁A' hz₂A' hmk
          · exact absurd hmk_k (hdisj_mk z₁ hz₁A' z₂ hz₂S)
          · exact absurd hmk_k.symm (hdisj_mk z₂ hz₂A' z₁ hz₁S)
          · obtain ⟨p₁, hp₁U, rfl⟩ := Finset.mem_image.mp hz₁S
            obtain ⟨p₂, hp₂U, rfl⟩ := Finset.mem_image.mp hz₂S
            rw [Finset.mem_product, Finset.mem_range] at hp₁U hp₂U
            obtain ⟨h1, h2⟩ := hinj_pair p₁.1 p₂.1 p₁.2 p₂.2 hp₁U.2 hp₂U.2 hmk
            exact congrArg f (Prod.ext h1 h2)
  obtain ⟨A, hAG, hAorb, hAcard, hAinj⟩ :=
    hclaim (Finset.univ : Finset Q).card Finset.univ rfl (fun _ _ _ ↦ Finset.mem_univ _)
  refine ⟨A, hAG, hAorb, fun y ↦ ?_, hAinj⟩
  simpa using hAcard y

/-- **Galois-invariant local representatives**: for a finite extension `E / F` of nonarchimedean
local fields with automorphism group `G = E ≃ₐ[F] E` and any multiple `d` of `#G`, there exists
`c` such that for every `k`, there is a `G`-invariant finite subset `A ⊆ 𝒪[E]` with all
`G`-orbits of size `#G` that maps `d`-to-`1` onto `𝒪[E] ⧸ 𝓂[E] ^ k` and injectively into
`𝒪[E] ⧸ 𝓂[E] ^ (k + c)`. -/
theorem prop_galois_representatives
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    {d : ℕ} (hd : Nat.card (E ≃ₐ[F] E) ∣ d) :
    ∃ c : ℕ, ∀ k : ℕ, ∃ A : Finset 𝒪[E],
      (∀ σ : E ≃ₐ[F] E, ∀ a ∈ A, σ • a ∈ A) ∧
      (∀ a ∈ A, Nat.card (MulAction.orbit (E ≃ₐ[F] E) a) = Nat.card (E ≃ₐ[F] E)) ∧
      (∀ y : 𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ k),
        let _ := Classical.propDecidable
        (A.filter fun a ↦ Ideal.Quotient.mk _ a = y).card = d) ∧
      Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) A := by
  classical
  obtain ⟨α, hα⟩ := TauCeti.exists_integerRing_adjoin_eq_top F E
  let c₀ : ℕ := ((Finset.univ : Finset (E ≃ₐ[F] E)).erase 1).sup
    (fun σ ↦ (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat)
  have hc₀ : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat ≤ c₀ := fun σ hσ ↦
    Finset.le_sup (f := fun τ : E ≃ₐ[F] E ↦
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - τ • α)).toNat)
      (Finset.mem_erase.2 ⟨hσ, Finset.mem_univ σ⟩)
  exact ⟨_, fun k ↦ exists_representatives_of_generator hα hc₀ hd k⟩

/-- Monotonicity of injectivity modulo powers of the maximal ideal: if `π_{k + c}` is injective on
`A` and `c ≤ c'`, then `π_{k + c'}` is also injective on `A`. -/
theorem injOn_quotient_mk_of_le
    {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {A : Set 𝒪[E]} {k c c' : ℕ} (hc : c ≤ c')
    (hinj : Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) A) :
    Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c'))) A := by
  intro a ha b hb hmk
  apply hinj ha hb
  rw [TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal] at hmk ⊢
  have hle : ((k + c : ℕ) : ℕ∞) ≤ ((k + c' : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.add_le_add_left hc k
  exact hle.trans hmk

end GeneralLocalFields

section PadicDisplacementBound

private lemma algebra_adjoin_intermediateField_eq_top
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (M : IntermediateField F E) [ValuativeRel M] [ValuativeExtension F M]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤) :
    Algebra.adjoin 𝒪[M] {α} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Algebra.adjoin 𝒪[F] {α} := hα ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨q, rfl⟩ := hy
  refine ⟨q.map (algebraMap 𝒪[F] 𝒪[M]), ?_⟩
  have hcomp : (algebraMap 𝒪[M] 𝒪[E]).comp (algebraMap 𝒪[F] 𝒪[M]) = algebraMap 𝒪[F] 𝒪[E] := by
    ext r
    rw [RingHom.comp_apply, Valuation.HasExtension.val_algebraMap,
      Valuation.HasExtension.val_algebraMap, Valuation.HasExtension.val_algebraMap,
      ← IsScalarTower.algebraMap_apply F M E]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
    Polynomial.eval₂_map, hcomp]

private lemma smul_sub_dvd_pow_smul_sub
    {G S R : Type*} [Group G] [CommRing S] [MulSemiringAction G S]
    [CommSemiring R] [Algebra R S] [SMulCommClass G R S]
    {α : S} (hα : Algebra.adjoin R {α} = ⊤) (σ : G) (n : ℕ) :
    σ • α - α ∣ (σ ^ n) • α - α := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : (σ ^ (n + 1)) • α - α =
          (σ • ((σ ^ n) • α) - (σ ^ n) • α) + ((σ ^ n) • α - α) := by
        rw [pow_succ', mul_smul]
        ring
      rw [hsplit]
      exact dvd_add
        (TauCeti.smul_sub_dvd_smul_sub_of_adjoin_singleton_eq_top hα σ ((σ ^ n) • α)) ih

/-- **Sharp `p`-adic generator displacement bound (integer form)**: for a Galois extension `E / F`
of nonarchimedean local fields where `E` is a finite `p`-adic extension, an integral algebra
generator `α` of `𝒪[E]` over `𝒪[F]`, and any nonidentity `σ ∈ Gal(E / F)`, the additive valuation
`v = (addVal 𝒪[E] (α - σ • α)).toNat` satisfies `(v - 1) * (p - 1) ≤ e(E / p)`. -/
theorem generator_displacement_nat_le
    {p : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [TauCeti.FinitePadicExtension E p]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ((IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat - 1) * (p - 1) ≤
      TauCeti.absoluteRamificationIndex E p := by
  classical
  let v : ℕ := (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat
  change (v - 1) * (p - 1) ≤ TauCeti.absoluteRamificationIndex E p
  rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
  · rw [hv0]
    simp
  have hne : IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.2 (sub_smul_ne_zero_of_adjoin_eq_top hα hσ)
  have hv_eq : IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α) = (v : ℕ∞) :=
    (ENat.natCast_toNat hne).symm
  have hσ_inertia : σ ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup F E 0 := by
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_iff_of_adjoin_singleton_eq_top hα]
    have hle1 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[E] (σ • α - α) := by
      rw [AddValuation.map_sub_swap, hv_eq]
      exact_mod_cast hv_pos
    simpa [pow_one] using
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr hle1
  let H : Subgroup (E ≃ₐ[F] E) := Subgroup.zpowers σ
  let M : IntermediateField F E := IntermediateField.fixedField H
  let _ : ValuativeRel M := TauCeti.finiteIntermediateFieldValuativeRel F E M
  let _ : TopologicalSpace M := TauCeti.finiteIntermediateFieldTopology F E M
  have _ : IsNonarchimedeanLocalField M :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField F E M
  have _ : ValuativeExtension F M :=
    TauCeti.finiteIntermediateField_valuativeExtension F E M
  have _ : IsGalois M E := IsGalois.tower_top_of_isGalois F M E
  have hαM : Algebra.adjoin 𝒪[M] {α} = ⊤ := algebra_adjoin_intermediateField_eq_top M hα
  have hτ_mem_H : ∀ τ : E ≃ₐ[M] E, τ.restrictScalars F ∈ H := fun τ ↦ by
    have hτ' := ((IntermediateField.subgroupEquivAlgEquiv H).symm τ).2
    have hcoe : τ.restrictScalars F = ((IntermediateField.subgroupEquivAlgEquiv H).symm τ :
        E ≃ₐ[F] E) := by
      ext x
      exact (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H τ).symm ▸ rfl
    rwa [hcoe]
  have hM_tot : TauCeti.IsTotallyRamified M E := by
    rw [← TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_top_iff]
    rw [eq_top_iff]
    intro τ _
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_iff_of_adjoin_singleton_eq_top hαM]
    have hτ0 : τ.restrictScalars F ∈
        TauCeti.LocalFieldsRamification.lowerRamificationGroup F E 0 :=
      (Subgroup.zpowers_le.2 hσ_inertia) (hτ_mem_H τ)
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_iff] at hτ0
    simpa [AlgEquiv.restrictScalars_smul_integerRing] using hτ0 α
  let m : ℕ := TauCeti.ramificationIndex M E
  have hm_card : m = Nat.card (E ≃ₐ[M] E) := by
    rw [TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank] at hM_tot
    dsimp [m]
    rw [hM_tot, IsGalois.card_aut_eq_finrank]
  have hm_ord : m = orderOf σ := by
    rw [hm_card, ← Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv,
      Nat.card_zpowers]
  have hm_ge2 : 2 ≤ m := by
    rw [hm_ord]
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    have hord_ne1 : orderOf σ ≠ 1 := orderOf_eq_one_iff.not.2 hσ
    omega
  have hm_pos : 0 < m := by omega
  have hterm_le : ∀ τ ∈ (Finset.univ : Finset (E ≃ₐ[M] E)).erase 1,
      (v : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[E] (τ • α - α) := by
    intro τ _
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hτ_mem_H τ)
    have hr_nat : ∃ n : ℕ, σ ^ r = σ ^ n := by
      have hk_pos : 0 < orderOf σ := hm_ord ▸ hm_pos
      have hmod : ((r % (orderOf σ : ℤ)).toNat : ℤ) = r % (orderOf σ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg r (by exact_mod_cast hk_pos.ne'))
      have hpow : σ ^ r = σ ^ (r % (orderOf σ : ℤ)).toNat := by
        nth_rw 1 [← Int.emod_add_mul_ediv r (orderOf σ)]
        rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one, ← hmod,
          zpow_natCast, Int.toNat_natCast]
      exact ⟨_, hpow⟩
    obtain ⟨n, hn⟩ := hr_nat
    have hdvd : σ • α - α ∣ τ • α - α := by
      rw [← AlgEquiv.restrictScalars_smul_integerRing (K := F) τ α, ← hr, hn]
      exact smul_sub_dvd_pow_smul_sub hα σ n
    rw [← hv_eq, AddValuation.map_sub_swap]
    exact IsDiscreteValuationRing.addVal_le_iff_dvd.2 hdvd
  have hdiff_ge : ((m - 1) * v : ℕ) ≤ TauCeti.differentExponent M E := by
    have hsum := TauCeti.natCast_differentExponent_eq_sum_addVal_smul_sub M E hαM
    have hle_sum : ∑ _τ ∈ (Finset.univ : Finset (E ≃ₐ[M] E)).erase 1, (v : ℕ∞) ≤
        (TauCeti.differentExponent M E : ℕ∞) := by
      rw [hsum]
      exact Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : E ≃ₐ[M] E)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← hm_card, nsmul_eq_mul, ← Nat.cast_mul]
      at hle_sum
    exact_mod_cast hle_sum
  have _ := TauCeti.FinitePadicExtension.charZero E p
  have hm_ne0 : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hwild := TauCeti.differentExponent_le_ramificationIndex_sub_one_add_natCastValuation
    (K := M) (L := E) hm_ne0
  have hval_m : TauCeti.natCastValuation E m hm_ne0 =
      TauCeti.absoluteRamificationIndex E p * padicValNat p m :=
    TauCeti.natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat E p m hm_pos.ne'
  have hcomb : (m - 1) * (v - 1) ≤ TauCeti.absoluteRamificationIndex E p * padicValNat p m := by
    have hle_total : (m - 1) * v ≤ m - 1 + TauCeti.natCastValuation E m hm_ne0 :=
      hdiff_ge.trans hwild
    rw [hval_m] at hle_total
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hp_le := padicValNat_mul_sub_one_le (Fact.out : p.Prime) hm_pos
  have hmul_p : (m - 1) * ((v - 1) * (p - 1)) ≤
      (m - 1) * TauCeti.absoluteRamificationIndex E p := by
    calc
      (m - 1) * ((v - 1) * (p - 1)) = ((m - 1) * (v - 1)) * (p - 1) := by ring
      _ ≤ (TauCeti.absoluteRamificationIndex E p * padicValNat p m) * (p - 1) :=
        Nat.mul_le_mul_right (p - 1) hcomb
      _ = TauCeti.absoluteRamificationIndex E p * (padicValNat p m * (p - 1)) := by ring
      _ ≤ TauCeti.absoluteRamificationIndex E p * (m - 1) :=
        Nat.mul_le_mul_left _ hp_le
      _ = (m - 1) * TauCeti.absoluteRamificationIndex E p := by ring
  exact Nat.le_of_mul_le_mul_left hmul_p (by omega)

/-- **Sharp `p`-adic generator displacement bound (real form)**: for a Galois extension `E / F` of
nonarchimedean local fields where `E` is a finite `p`-adic extension, an integral algebra generator
`α` of `𝒪[E]` over `𝒪[F]`, and any nonidentity `σ ∈ Gal(E / F)`,
`(addVal 𝒪[E] (α - σ • α)).toNat ≤ e(E / p) / (p - 1) + 1`. -/
theorem generator_displacement_le
    {p : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [TauCeti.FinitePadicExtension E p]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
    {α : 𝒪[E]} (hα : Algebra.adjoin 𝒪[F] {α} = ⊤)
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    ((IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat : ℝ) ≤
      (TauCeti.absoluteRamificationIndex E p : ℝ) / ((p : ℝ) - 1) + 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
  let v : ℕ := (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat
  rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
  · change (v : ℝ) ≤ _
    rw [hv0, Nat.cast_zero]
    positivity
  have hnat : (v - 1) * (p - 1) ≤ TauCeti.absoluteRamificationIndex E p :=
    generator_displacement_nat_le hα hσ
  have hreal : ((v : ℝ) - 1) * ((p : ℝ) - 1) ≤ (TauCeti.absoluteRamificationIndex E p : ℝ) := by
    have hcast : (((v - 1) * (p - 1) : ℕ) : ℝ) ≤ (TauCeti.absoluteRamificationIndex E p : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub hv_pos, Nat.cast_sub (Fact.out : p.Prime).pos,
      Nat.cast_one] at hcast
  have hdiv : (v : ℝ) - 1 ≤ (TauCeti.absoluteRamificationIndex E p : ℝ) / ((p : ℝ) - 1) :=
    (le_div_iff₀ hp_sub_pos).mpr hreal
  change (v : ℝ) ≤ _
  linarith

/-- Ceiling comparison for the `p`-adic representative bound: if `c₀ ≤ e(E / p) / (p - 1) + 1`,
then `#G + ⌈c₀ / e(E / F)⌉ ≤ #G + e(F / p) / (p - 1) + 1`. -/
theorem ceil_add_div_ramificationIndex_le
    {p : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [TauCeti.FinitePadicExtension F p] [TauCeti.FinitePadicExtension E p]
    [Algebra F E] [ValuativeExtension F E]
    [IsScalarTower ℚ_[p] F E]
    {c₀ : ℕ}
    (hc₀ : (c₀ : ℝ) ≤
      (TauCeti.absoluteRamificationIndex E p : ℝ) / ((p : ℝ) - 1) + 1) :
    ((Nat.card (E ≃ₐ[F] E) +
      (c₀ + TauCeti.ramificationIndex F E - 1) / TauCeti.ramificationIndex F E : ℕ) : ℝ) ≤
      (Nat.card (E ≃ₐ[F] E) : ℝ) +
        (TauCeti.absoluteRamificationIndex F p : ℝ) / ((p : ℝ) - 1) + 1 := by
  let e := TauCeti.ramificationIndex F E
  have he : 0 < e := TauCeti.ramificationIndex_pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
  rcases Nat.eq_zero_or_pos c₀ with rfl | hc₀_pos
  · have hzero : (0 + e - 1) / e = 0 := Nat.div_eq_of_lt (by omega)
    change ((Nat.card (E ≃ₐ[F] E) + (0 + e - 1) / e : ℕ) : ℝ) ≤ _
    rw [hzero, add_zero]
    have hnonneg : 0 ≤ (TauCeti.absoluteRamificationIndex F p : ℝ) / ((p : ℝ) - 1) + 1 := by
      positivity
    linarith
  have htower : TauCeti.absoluteRamificationIndex E p =
      e * TauCeti.absoluteRamificationIndex F p :=
    TauCeti.absoluteRamificationIndex_tower (K := F) p E
  have hmul_real : ((c₀ : ℝ) - 1) * ((p : ℝ) - 1) ≤
      ((e * TauCeti.absoluteRamificationIndex F p : ℕ) : ℝ) := by
    rw [← htower]
    exact (le_div_iff₀ hp_sub_pos).mp (by linarith)
  have hmul_nat : (c₀ - 1) * (p - 1) ≤ e * TauCeti.absoluteRamificationIndex F p := by
    have hcast : (((c₀ - 1) * (p - 1) : ℕ) : ℝ) ≤
        ((e * TauCeti.absoluteRamificationIndex F p : ℕ) : ℝ) := by
      rwa [Nat.cast_mul, Nat.cast_sub hc₀_pos, Nat.cast_sub (Fact.out : p.Prime).pos,
        Nat.cast_one]
    exact_mod_cast hcast
  let q := (c₀ - 1) / e
  have hceil : (c₀ + e - 1) / e = q + 1 := by
    rw [show c₀ + e - 1 = (c₀ - 1) + 1 * e by omega, Nat.add_mul_div_right (c₀ - 1) 1 he]
  have hq_nat : q * (p - 1) ≤ TauCeti.absoluteRamificationIndex F p := by
    have hmul_e : e * (q * (p - 1)) ≤ e * TauCeti.absoluteRamificationIndex F p := by
      calc
        e * (q * (p - 1)) = (q * e) * (p - 1) := by ring
        _ ≤ (c₀ - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) (Nat.div_mul_le_self (c₀ - 1) e)
        _ ≤ e * TauCeti.absoluteRamificationIndex F p := hmul_nat
    exact Nat.le_of_mul_le_mul_left hmul_e he
  have hq_real : (q : ℝ) ≤ (TauCeti.absoluteRamificationIndex F p : ℝ) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp_sub_pos]
    have hcast : ((q * (p - 1) : ℕ) : ℝ) ≤ (TauCeti.absoluteRamificationIndex F p : ℝ) := by
      exact_mod_cast hq_nat
    rwa [Nat.cast_mul, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one] at hcast
  change ((Nat.card (E ≃ₐ[F] E) + (c₀ + e - 1) / e : ℕ) : ℝ) ≤ _
  rw [hceil, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

/-- **Galois-invariant local representatives (`p`-adic explicit bound)**: when `E / F` is a Galois
extension of finite extensions of `ℚ_[p]`, one can choose `c` in `prop_galois_representatives` with
`c ≤ e(E / F) * (d + #G + e(F / p) / (p - 1) + 1)`. -/
theorem prop_galois_representatives_padic
    (p : ℕ) [Fact p.Prime]
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [TauCeti.FinitePadicExtension F p] [TauCeti.FinitePadicExtension E p]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
    [IsScalarTower ℚ_[p] F E]
    {d : ℕ} (hd : Nat.card (E ≃ₐ[F] E) ∣ d) :
    ∃ c : ℕ, (∀ k : ℕ, ∃ A : Finset 𝒪[E],
      (∀ σ : E ≃ₐ[F] E, ∀ a ∈ A, σ • a ∈ A) ∧
      (∀ a ∈ A, Nat.card (MulAction.orbit (E ≃ₐ[F] E) a) = Nat.card (E ≃ₐ[F] E)) ∧
      (∀ y : 𝒪[E] ⧸ (IsLocalRing.maximalIdeal 𝒪[E] ^ k),
        let _ := Classical.propDecidable
        (A.filter fun a ↦ Ideal.Quotient.mk _ a = y).card = d) ∧
      Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) A) ∧
      (c : ℝ) ≤ (TauCeti.ramificationIndex F E : ℝ) *
        ((d : ℝ) + (Nat.card (E ≃ₐ[F] E) : ℝ) +
          (TauCeti.absoluteRamificationIndex F p : ℝ) / ((p : ℝ) - 1) + 1) := by
  classical
  obtain ⟨α, hα⟩ := TauCeti.exists_integerRing_adjoin_eq_top F E
  let e := TauCeti.ramificationIndex F E
  let c₀ : ℕ := ((Finset.univ : Finset (E ≃ₐ[F] E)).erase 1).sup
    (fun σ ↦ (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat)
  have hc₀_mem : ∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat ≤ c₀ := fun σ hσ ↦
    Finset.le_sup (f := fun τ : E ≃ₐ[F] E ↦
      (IsDiscreteValuationRing.addVal 𝒪[E] (α - τ • α)).toNat)
      (Finset.mem_erase.2 ⟨hσ, Finset.mem_univ σ⟩)
  let c₁ := Nat.card (E ≃ₐ[F] E) + (c₀ + e - 1) / e
  let c := e * (d + c₁)
  refine ⟨c, fun k ↦ exists_representatives_of_generator hα hc₀_mem hd k, ?_⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
  have hc₀ : (c₀ : ℝ) ≤ (TauCeti.absoluteRamificationIndex E p : ℝ) / ((p : ℝ) - 1) + 1 := by
    by_cases hG : Nontrivial (E ≃ₐ[F] E)
    · obtain ⟨σ₀, hσ₀⟩ := exists_ne (1 : E ≃ₐ[F] E)
      have hne : ((Finset.univ : Finset (E ≃ₐ[F] E)).erase 1).Nonempty :=
        ⟨σ₀, Finset.mem_erase.2 ⟨hσ₀, Finset.mem_univ σ₀⟩⟩
      obtain ⟨σ, hσ_mem, hσ_eq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun τ : E ≃ₐ[F] E ↦ (IsDiscreteValuationRing.addVal 𝒪[E] (α - τ • α)).toNat)
      change (c₀ : ℝ) ≤ _
      rw [show c₀ = (IsDiscreteValuationRing.addVal 𝒪[E] (α - σ • α)).toNat from hσ_eq]
      exact generator_displacement_le hα (Finset.mem_erase.mp hσ_mem).1
    · have hempty : (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1 = ∅ := by
        ext σ
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
          not_not]
        by_contra hσ
        exact hG ⟨⟨σ, 1, hσ⟩⟩
      have hc₀_zero : c₀ = 0 := by
        dsimp [c₀]
        rw [hempty, Finset.sup_empty, bot_eq_zero]
      rw [hc₀_zero, Nat.cast_zero]
      positivity
  have hc₁ : (c₁ : ℝ) ≤ (Nat.card (E ≃ₐ[F] E) : ℝ) +
      (TauCeti.absoluteRamificationIndex F p : ℝ) / ((p : ℝ) - 1) + 1 :=
    ceil_add_div_ramificationIndex_le hc₀
  have hc_real : (c : ℝ) = (e : ℝ) * ((d : ℝ) + (c₁ : ℝ)) := by
    dsimp [c]
    push_cast
    ring
  rw [hc_real]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg e)

end PadicDisplacementBound

section DyadicSqrtTwoErratum

private lemma isUnit_dyadicSqrtTwo_one_add :
    IsUnit (1 + TauCeti.DyadicSqrtTwo.integerSqrtTwo) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have hsqrt : TauCeti.DyadicSqrtTwo.integerSqrtTwo ∈ 𝓂[TauCeti.DyadicSqrtTwo] :=
    TauCeti.DyadicSqrtTwo.irreducible_integerSqrtTwo.maximalIdeal_eq ▸
      Ideal.mem_span_singleton_self _
  have hone : (1 : 𝒪[TauCeti.DyadicSqrtTwo]) ∈ 𝓂[TauCeti.DyadicSqrtTwo] := by
    convert sub_mem hmem hsqrt using 1
    ring
  exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[TauCeti.DyadicSqrtTwo]).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

/-- The unit algebra generator `1 + √2` of `𝒪[ℚ₂(√2)]` over `𝒪[ℚ₂]`. -/
def dyadicSqrtTwo_unitGenerator : 𝒪[TauCeti.DyadicSqrtTwo]ˣ :=
  isUnit_dyadicSqrtTwo_one_add.unit

@[simp]
theorem coe_dyadicSqrtTwo_unitGenerator :
    (dyadicSqrtTwo_unitGenerator : 𝒪[TauCeti.DyadicSqrtTwo]) =
      1 + TauCeti.DyadicSqrtTwo.integerSqrtTwo :=
  IsUnit.unit_spec isUnit_dyadicSqrtTwo_one_add

/-- The unit `1 + √2` generates `𝒪[ℚ₂(√2)]` as an `𝒪[ℚ₂]`-algebra. -/
theorem adjoin_dyadicSqrtTwo_unitGenerator_eq_top :
    Algebra.adjoin 𝒪[ℚ_[2]] {(dyadicSqrtTwo_unitGenerator : 𝒪[TauCeti.DyadicSqrtTwo])} = ⊤ := by
  rw [eq_top_iff, ← TauCeti.DyadicSqrtTwo.adjoin_integerSqrtTwo_eq_top]
  refine Algebra.adjoin_le ?_
  rw [Set.singleton_subset_iff]
  have hsub : TauCeti.DyadicSqrtTwo.integerSqrtTwo =
      (dyadicSqrtTwo_unitGenerator : 𝒪[TauCeti.DyadicSqrtTwo]) - 1 := by
    rw [coe_dyadicSqrtTwo_unitGenerator, add_sub_cancel_left]
  rw [hsub]
  exact sub_mem (Algebra.subset_adjoin rfl) (one_mem _)

/-- **Dyadic generator displacement witness**: in `ℚ₂(√2) / ℚ₂`, `e(ℚ₂(√2) / 2) = 2`, and for
every integral algebra generator `α` of `𝒪[ℚ₂(√2)]` over `𝒪[ℚ₂]` and every nonidentity automorphism
`σ ∈ Gal(ℚ₂(√2) / ℚ₂)`, `addVal 𝒪[ℚ₂(√2)] (α - σ • α) = 3 > 2 = e(ℚ₂(√2) / 2) / (2 - 1)`. -/
theorem erratum_dyadicSqrtTwo_displacement
    {α : 𝒪[TauCeti.DyadicSqrtTwo]} (hα : Algebra.adjoin 𝒪[ℚ_[2]] {α} = ⊤)
    {σ : TauCeti.DyadicSqrtTwo ≃ₐ[ℚ_[2]] TauCeti.DyadicSqrtTwo} (hσ : σ ≠ 1) :
    IsDiscreteValuationRing.addVal 𝒪[TauCeti.DyadicSqrtTwo] (α - σ • α) = 3 ∧
      (TauCeti.absoluteRamificationIndex TauCeti.DyadicSqrtTwo 2 : ℝ) / ((2 : ℝ) - 1) <
        ((IsDiscreteValuationRing.addVal 𝒪[TauCeti.DyadicSqrtTwo] (α - σ • α)).toNat : ℝ) := by
  have hval : IsDiscreteValuationRing.addVal 𝒪[TauCeti.DyadicSqrtTwo] (α - σ • α) = 3 := by
    rw [AddValuation.map_sub_swap,
      ← TauCeti.IsLocalRing.lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hα σ,
      TauCeti.DyadicSqrtTwo.lowerIndex_of_ne_one hσ]
  refine ⟨hval, ?_⟩
  rw [hval, TauCeti.DyadicSqrtTwo.absoluteRamificationIndex_eq_two]
  norm_num

/-- Explicit unit generator witness for the dyadic displacement bound in `ℚ₂(√2) / ℚ₂`. -/
theorem erratum_dyadicSqrtTwo_counterexample :
    ∃ (u : 𝒪[TauCeti.DyadicSqrtTwo]ˣ)
      (σ : TauCeti.DyadicSqrtTwo ≃ₐ[ℚ_[2]] TauCeti.DyadicSqrtTwo),
      Algebra.adjoin 𝒪[ℚ_[2]] {(u : 𝒪[TauCeti.DyadicSqrtTwo])} = ⊤ ∧
      σ ≠ 1 ∧
      IsDiscreteValuationRing.addVal 𝒪[TauCeti.DyadicSqrtTwo]
        ((u : 𝒪[TauCeti.DyadicSqrtTwo]) - σ • (u : 𝒪[TauCeti.DyadicSqrtTwo])) = 3 ∧
      (TauCeti.absoluteRamificationIndex TauCeti.DyadicSqrtTwo 2 : ℝ) / ((2 : ℝ) - 1) = 2 := by
  have _ : Algebra.IsSeparable ℚ_[2] TauCeti.DyadicSqrtTwo :=
    TauCeti.Algebra.isSeparable_of_finrank_eq_two two_ne_zero TauCeti.DyadicSqrtTwo.finrank_eq_two
  obtain ⟨σ, hσ⟩ :=
    _root_.Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ_[2] TauCeti.DyadicSqrtTwo
  have hdisp :=
    (erratum_dyadicSqrtTwo_displacement adjoin_dyadicSqrtTwo_unitGenerator_eq_top hσ).1
  refine ⟨dyadicSqrtTwo_unitGenerator, σ, adjoin_dyadicSqrtTwo_unitGenerator_eq_top, hσ, hdisp,
    ?_⟩
  rw [TauCeti.DyadicSqrtTwo.absoluteRamificationIndex_eq_two]
  norm_num

/-- Intended-domain instantiation of `prop_galois_representatives_padic` on the wildly ramified
quadratic extension `ℚ₂(√2) / ℚ₂` with `d = 2 = [ℚ₂(√2) : ℚ₂]`. -/
theorem dyadicSqrtTwo_galois_representatives :
    ∃ c : ℕ, (∀ k : ℕ, ∃ A : Finset 𝒪[TauCeti.DyadicSqrtTwo],
      (∀ σ : TauCeti.DyadicSqrtTwo ≃ₐ[ℚ_[2]] TauCeti.DyadicSqrtTwo, ∀ a ∈ A, σ • a ∈ A) ∧
      (∀ a ∈ A, Nat.card (MulAction.orbit (TauCeti.DyadicSqrtTwo ≃ₐ[ℚ_[2]]
        TauCeti.DyadicSqrtTwo) a) = 2) ∧
      (∀ y : 𝒪[TauCeti.DyadicSqrtTwo] ⧸
        (IsLocalRing.maximalIdeal 𝒪[TauCeti.DyadicSqrtTwo] ^ k),
        let _ := Classical.propDecidable
        (A.filter fun a ↦ Ideal.Quotient.mk _ a = y).card = 2) ∧
      Set.InjOn (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal 𝒪[TauCeti.DyadicSqrtTwo] ^ (k + c))) A) ∧
      (c : ℝ) ≤ 12 := by
  have _ : Algebra.IsSeparable ℚ_[2] TauCeti.DyadicSqrtTwo :=
    TauCeti.Algebra.isSeparable_of_finrank_eq_two two_ne_zero TauCeti.DyadicSqrtTwo.finrank_eq_two
  have _ : IsGalois ℚ_[2] TauCeti.DyadicSqrtTwo :=
    _root_.Algebra.IsQuadraticExtension.isGalois ℚ_[2] TauCeti.DyadicSqrtTwo
  have hcard : Nat.card (TauCeti.DyadicSqrtTwo ≃ₐ[ℚ_[2]] TauCeti.DyadicSqrtTwo) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, TauCeti.DyadicSqrtTwo.finrank_eq_two]
  obtain ⟨c, hc_rep, hc_bd⟩ :=
    prop_galois_representatives_padic 2 ℚ_[2] TauCeti.DyadicSqrtTwo (d := 2) (dvd_of_eq hcard)
  refine ⟨c, fun k ↦ ?_, ?_⟩
  · obtain ⟨A, h1, h2, h3, h4⟩ := hc_rep k
    exact ⟨A, h1, fun a ha ↦ (h2 a ha).trans hcard, h3, h4⟩
  · rw [TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two, hcard,
      TauCeti.absoluteRamificationIndex_padic 2] at hc_bd
    norm_num at hc_bd
    exact_mod_cast hc_bd

end DyadicSqrtTwoErratum

end Papers.arxiv_2101_08631
