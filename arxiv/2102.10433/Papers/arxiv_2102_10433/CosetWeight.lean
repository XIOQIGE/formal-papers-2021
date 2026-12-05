module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Bai, Zhiyuan Yan, "A Novel Key
   Generation Scheme Using Quaternary PUF Responses and Wiretap Polar Coding", arXiv:2102.10433,
   https://arxiv.org/abs/2102.10433. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10433.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import CslibFrontier.Probability.Entropy
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.InformationTheory.Coding.MacWilliams.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Coset error-probability lemmas and Kløve's coset weight bound

This module proves the coding-theoretic lemmas in Section IV and the Appendix of Yonghong Bai
and Zhiyuan Yan, *A Novel Key Generation Scheme Using Quaternary PUF Responses and Wiretap
Polar Coding* (`arXiv:2102.10433`), stated first over an arbitrary finite field `F` and
specialized to quaternary codes (`|F| = 4`):

- **Lemma 2 (`\label{equal1}`, `main.tex:552-559`)**: `sum_cosetErrorProb_eq_one` and
  `lemma_equal1`, showing `∑_z \Fc_{z - C}(p₀) = 1`;
- **Weight enumerator & MacWilliams dual bridge** (`main.tex:576-577`):
  `cosetErrorProb_eq_aeval_weightEnumerator`, `cosetErrorProb_eq_eval_weightPolynomial`, and
  `card_pow_mul_cosetErrorProb_eq_sum_dual` via `TauCeti.InformationTheory.Coding.MacWilliams`;
- **Exact `q`-coset extension formula** (repairing the binary-style prose formula at
  `main.tex:392`): `cosetErrorProb_sup_span_singleton` and
  `cosetErrorProb_sup_span_singleton_quaternary`, giving
  `\Fc_{C'}(p₀) = (\Fc_C(p₀) + 3 \Fc_{g - C}(p₀)) / 4` over `GF(4)`;
- **Kløve's Theorem 1.19 (`main.tex:392, 577`)**: `cosetErrorProb_div_le_klove` and
  `cosetErrorProb_div_le_klove_quaternary`, proved unconditionally under standard Lean axioms;
- **Lemma 3 (`\label{l3}`, `main.tex:570-578`)**: `sum_cosetErrorProb_mul_logb_div_nonpos` and
  `lemma_l3`;
- **Lemma 4 (`\label{l4}`, `main.tex:584-597`)**: `sum_cosetErrorProb_mul_logb_div_le` and
  `lemma_l4`.
-/

public section

namespace Papers.arxiv_2102_10433

open Finset MvPolynomial TauCeti
open Cslib.Probability.PMF

/-! ### Lemma 2 (`\label{equal1}`): Coset error probabilities sum to 1 -/

/-- The `q`-ary symmetric channel error probabilities sum to `1` over all words `v : ι → F`. -/
theorem sum_channelErrorProb_eq_one {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Nontrivial F] [Fintype ι] [DecidableEq ι] (p₀ : ℝ) :
    ∑ v : ι → F, channelErrorProb F p₀ v = 1 := by
  simp_rw [channelErrorProb_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : ι) (a : F) ↦
    if a = 0 then p₀ else (1 - p₀) / ((Fintype.card F : ℝ) - 1))]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [↓reduceIte]
  have hcompl : ∑ x ∈ (Finset.univ.erase (0 : F)),
      (if x = 0 then p₀ else (1 - p₀) / ((Fintype.card F : ℝ) - 1)) =
      ((Fintype.card F : ℝ) - 1) * ((1 - p₀) / ((Fintype.card F : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hcompl_eq : ({0}ᶜ : Finset F) = Finset.univ.erase 0 := by
    ext x
    simp
  rw [hcompl_eq, hcompl]
  have hne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    have : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
    have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast this
    linarith
  field_simp [hne]
  ring

/-- **Lemma 2 (`\label{equal1}`, general `q`-ary form)**: for any linear code `C` over a finite
nontrivial ring `F` and any real `p₀`, `∑_z \Fc_{z - C}(p₀) = 1` (`main.tex:552-559`). -/
theorem sum_cosetErrorProb_eq_one {F ι : Type*} [Ring F] [Fintype F] [DecidableEq F]
    [Nontrivial F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) (p₀ : ℝ) :
    ∑ z : ι → F, cosetErrorProb (cosetShift z C) p₀ = 1 := by
  simp_rw [cosetErrorProb_cosetShift]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ c ∈ (C : Set (ι → F)).toFinite.toFinset,
      ∑ z : ι → F, channelErrorProb F p₀ (z - c) = 1 := by
    intro c _
    rw [Fintype.sum_equiv (Equiv.subRight c) (fun z ↦ channelErrorProb F p₀ (z - c))
      (fun v ↦ channelErrorProb F p₀ v) (fun _ ↦ rfl)]
    exact sum_channelErrorProb_eq_one p₀
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_card_finite_toFinset (C : Set (ι → F)).toFinite]
  have hpos : (Nat.card C : ℝ) ≠ 0 := by
    have hcard : 0 < Nat.card C := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨0, C.zero_mem⟩, Set.toFinite _⟩
    exact Nat.cast_ne_zero.mpr hcard.ne'
  exact inv_mul_cancel₀ hpos

/-- **Lemma 2 (`\label{equal1}`, quaternary specialization)** (`main.tex:552-556`): for a
quaternary linear code `C` over a 4-element field `F`, the quaternary coset error probabilities
`(1 / |C|) ∑_{v ∈ z - C} p₀^(N - w(v)) ((1 - p₀) / 3)^w(v)` sum to `1` over all `z : ι → F`. -/
theorem lemma_equal1 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] (hF : Fintype.card F = 4) (C : LinearCode F ι) (p₀ : ℝ) :
    ∑ z : ι → F, (Nat.card (cosetShift z C) : ℝ)⁻¹ *
      ∑ v ∈ (cosetShift z C).toFinite.toFinset,
        p₀ ^ (Fintype.card ι - hammingNorm v) * ((1 - p₀) / 3) ^ hammingNorm v = 1 := by
  have h := sum_cosetErrorProb_eq_one C p₀
  simpa only [cosetErrorProb_quaternary hF] using h

/-! ### Weight enumerator, weight polynomial, and MacWilliams dual identities -/

/-- Bridge between `cosetErrorProb` and `TauCeti`'s homogeneous weight enumerator
`Set.weightEnumerator`. -/
theorem cosetErrorProb_eq_aeval_weightEnumerator {F ι : Type*} [Fintype F] [Zero F]
    [DecidableEq F] [Fintype ι] (S : Set (ι → F)) (p₀ : ℝ) :
    cosetErrorProb S p₀ =
      (Nat.card S : ℝ)⁻¹ *
        MvPolynomial.aeval ![p₀, (1 - p₀) / ((Fintype.card F : ℝ) - 1)] S.weightEnumerator := by
  rw [cosetErrorProb_eq_inv_card_mul_sum]
  congr 1
  rw [Set.weightEnumerator_eq_sum S.toFinite, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [channelErrorProb_eq_pow_mul]

/-- Bridge between `cosetErrorProb` and `TauCeti`'s one-variable weight polynomial
`Set.weightPolynomial`: `\Fc_S(p₀) = |S|⁻¹ p₀^N A_S((1 - p₀) / ((q - 1) p₀))`
(`main.tex:576-577`). -/
theorem cosetErrorProb_eq_eval_weightPolynomial {F ι : Type*} [Fintype F] [Zero F]
    [DecidableEq F] [Fintype ι] (S : Set (ι → F)) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    cosetErrorProb S p₀ =
      (Nat.card S : ℝ)⁻¹ * p₀ ^ Fintype.card ι *
        Polynomial.aeval ((1 - p₀) / (((Fintype.card F : ℝ) - 1) * p₀)) S.weightPolynomial := by
  rw [cosetErrorProb_eq_aeval_weightEnumerator, ← Set.aeval_weightEnumerator]
  rw [mul_assoc]
  congr 1
  rw [Set.weightEnumerator_eq_sum S.toFinite, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.aeval_X, one_pow, one_mul]
  have hle : hammingNorm v ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hsub : p₀ ^ (Fintype.card ι - hammingNorm v) * p₀ ^ hammingNorm v =
      p₀ ^ Fintype.card ι := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [← hsub, mul_assoc, ← mul_pow, div_mul_eq_div_div, mul_div_cancel₀ _ hp₀]

/-- **MacWilliams dual representation of `\Fc_C(p₀)`**: for any linear code `C` over a finite
field `F` of size `q`, `q^N \Fc_C(p₀) = ∑_{u ∈ C⊥} ((q p₀ - 1) / (q - 1))^{w(u)}`. -/
theorem card_pow_mul_cosetErrorProb_eq_sum_dual {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (p₀ : ℝ) :
    (Fintype.card F : ℝ) ^ Fintype.card ι * cosetErrorProb (C : Set (ι → F)) p₀ =
      ∑ u ∈ (Submodule.euclideanDual C : Set (ι → F)).toFinite.toFinset,
        (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm u := by
  have hq_ne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    have : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
    have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast this
    linarith
  have hmac := Submodule.natCard_mul_weightEnumerator_euclideanDual (Submodule.euclideanDual C)
  rw [Submodule.euclideanDual_euclideanDual C] at hmac
  have heval := TauCeti.aeval_macWilliams_identity hmac (A := ℝ)
    p₀ ((1 - p₀) / ((Fintype.card F : ℝ) - 1))
  have hx : p₀ + ((Nat.card F : ℝ) - 1) * ((1 - p₀) / ((Fintype.card F : ℝ) - 1)) = 1 := by
    rw [Nat.card_eq_fintype_card]
    field_simp [hq_ne]
    ring
  have hy : p₀ - (1 - p₀) / ((Fintype.card F : ℝ) - 1) =
      ((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1) := by
    field_simp [hq_ne]
    ring
  rw [hx, hy] at heval
  have hdual_card : (Nat.card C : ℝ) * (Nat.card (Submodule.euclideanDual C) : ℝ) =
      (Fintype.card F : ℝ) ^ Fintype.card ι := by
    have h := Submodule.natCard_mul_natCard_euclideanDual C
    rw [Nat.card_eq_fintype_card (α := F)] at h
    exact_mod_cast h
  have hC_ne : (Nat.card C : ℝ) ≠ 0 := by
    have hcard : 0 < Nat.card C := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨0, C.zero_mem⟩, Set.toFinite _⟩
    exact Nat.cast_ne_zero.mpr hcard.ne'
  rw [cosetErrorProb_eq_aeval_weightEnumerator, ← hdual_card]
  have hcoe_card : Nat.card (C : Set (ι → F)) = Nat.card C := rfl
  rw [hcoe_card]
  have hcancel : (Nat.card C : ℝ) * (Nat.card (Submodule.euclideanDual C) : ℝ) *
      ((Nat.card C : ℝ)⁻¹ *
        MvPolynomial.aeval ![p₀, (1 - p₀) / ((Fintype.card F : ℝ) - 1)]
          (C : Set (ι → F)).weightEnumerator) =
      (Nat.card (Submodule.euclideanDual C) : ℝ) *
        MvPolynomial.aeval ![p₀, (1 - p₀) / ((Fintype.card F : ℝ) - 1)]
          (C : Set (ι → F)).weightEnumerator := by
    field_simp [hC_ne]
  rw [hcancel, heval,
    Set.weightEnumerator_eq_sum (Submodule.euclideanDual C : Set (ι → F)).toFinite, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- Monotonicity of `\Fc_C(p₀)` under code inclusion: if `C ≤ D` and `p₀ ∈ [1/q, 1]`, then
`\Fc_D(p₀) ≤ \Fc_C(p₀)`. -/
theorem cosetErrorProb_antitone {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C D : LinearCode F ι} (hCD : C ≤ D) {p₀ : ℝ}
    (hp0 : (Fintype.card F : ℝ)⁻¹ ≤ p₀) :
    cosetErrorProb (D : Set (ι → F)) p₀ ≤ cosetErrorProb (C : Set (ι → F)) p₀ := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hy_nonneg : 0 ≤ ((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1) := by
    have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
      have : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
      have : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast this
      linarith
    have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : 1 ≤ (Fintype.card F : ℝ) * p₀ := by
      have := mul_le_mul_of_nonneg_left hp0 hq0.le
      rwa [mul_inv_cancel₀ hq0.ne'] at this
    exact div_nonneg (sub_nonneg.mpr hmul) hq1.le
  refine le_of_mul_le_mul_left ?_ hq_pos
  rw [card_pow_mul_cosetErrorProb_eq_sum_dual D, card_pow_mul_cosetErrorProb_eq_sum_dual C]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦ pow_nonneg hy_nonneg _)
  intro u hu
  rw [Set.Finite.mem_toFinset] at hu ⊢
  exact Submodule.euclideanDual_antitone hCD hu

/-! ### Exact `q`-coset extension identity (repairing `main.tex:392`) -/

/-- Linear equivalence `F × C ≃ₗ[F] (C ⊔ span {g})` sending `(a, c)` to `a • g - c` for `g ∉ C`. -/
private noncomputable def prodCodeEquivSupSpan {F ι : Type*} [Field F]
    (C : LinearCode F ι) {g : ι → F} (hg : g ∉ C) :
    (F × C) ≃ₗ[F] ↥(C ⊔ Submodule.span F {g}) :=
  let lin : (F × C) →ₗ[F] ↥(C ⊔ Submodule.span F {g}) :=
    { toFun := fun ac ↦ ⟨ac.1 • g - ac.2.1, by
        have h1 : ac.1 • g ∈ C ⊔ Submodule.span F {g} :=
          Submodule.mem_sup_right (Submodule.smul_mem _ ac.1 (Submodule.subset_span rfl))
        have h2 : ac.2.1 ∈ C ⊔ Submodule.span F {g} := Submodule.mem_sup_left ac.2.2
        exact Submodule.sub_mem _ h1 h2⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x.1 + y.1) • g - (x.2.1 + y.2.1) = (x.1 • g - x.2.1) + (y.1 • g - y.2.1)
        rw [add_smul]
        abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        change (r * x.1) • g - r • x.2.1 = r • (x.1 • g - x.2.1)
        rw [smul_sub, smul_smul]) }
  LinearEquiv.ofBijective lin
    ⟨by
      rintro ⟨a₁, c₁, hc₁⟩ ⟨a₂, c₂, hc₂⟩ h
      have heq : a₁ • g - c₁ = a₂ • g - c₂ := congrArg Subtype.val h
      have hsub : (a₁ - a₂) • g = c₁ - c₂ := by
        rw [sub_smul]
        exact sub_eq_sub_iff_sub_eq_sub.mp heq
      have ha : a₁ = a₂ := by
        by_contra hne
        have hnz : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
        have hg_mem : g ∈ C := by
          have hc_mem : c₁ - c₂ ∈ C := C.sub_mem hc₁ hc₂
          have hsmul : (a₁ - a₂)⁻¹ • (c₁ - c₂) ∈ C := C.smul_mem _ hc_mem
          rw [← hsub, smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsmul
          exact hsmul
        exact hg hg_mem
      subst ha
      have hc : c₁ = c₂ := sub_right_injective heq
      exact Prod.ext rfl (Subtype.ext hc),
     by
      rintro ⟨v, hv⟩
      rw [Submodule.mem_sup] at hv
      obtain ⟨c, hc, w, hw, rfl⟩ := hv
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨a, rfl⟩ := hw
      refine ⟨(a, ⟨-c, C.neg_mem hc⟩), Subtype.ext ?_⟩
      change a • g - (-c) = c + a • g
      abel⟩

/-- **Exact `q`-coset extension identity**: when `g ∉ C` is adjoined to a linear code `C` over a
finite field `F` of size `q`, the enlarged code `C' = C ⊔ span {g}` partitions into `C` and `q - 1`
proper cosets `a • g - C` (`a ≠ 0`), all with the same coset error probability `\Fc_{g - C}(p₀)`, so
`\Fc_{C'}(p₀) = (\Fc_C(p₀) + (q - 1) \Fc_{g - C}(p₀)) / q`. -/
theorem cosetErrorProb_sup_span_singleton {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) {g : ι → F} (hg : g ∉ C) (p₀ : ℝ) :
    cosetErrorProb ((C ⊔ Submodule.span F {g} : LinearCode F ι) : Set (ι → F)) p₀ =
      (cosetErrorProb (C : Set (ι → F)) p₀ +
        ((Fintype.card F : ℝ) - 1) * cosetErrorProb (cosetShift g C) p₀) /
          (Fintype.card F : ℝ) := by
  classical
  let C' : LinearCode F ι := C ⊔ Submodule.span F {g}
  let e := prodCodeEquivSupSpan C hg
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype C' := Fintype.ofFinite C'
  have hcard : Nat.card C' = Fintype.card F * Nat.card C := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := F)]
  have hsum_C' : ∑ v ∈ (C' : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ v =
      ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ c +
        ((Fintype.card F : ℝ) - 1) *
          ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ (g - c) := by
    have hsub1 : ∑ v ∈ (C' : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ v =
        ∑ v : C', channelErrorProb F p₀ v.1 :=
      Finset.sum_subtype (C' : Set (ι → F)).toFinite.toFinset
        (fun _ ↦ Set.Finite.mem_toFinset _) (fun v ↦ channelErrorProb F p₀ v)
    rw [hsub1, ← Equiv.sum_comp e.toEquiv, Fintype.sum_prod_type, Fintype.sum_eq_add_sum_compl 0]
    simp only [LinearEquiv.coe_toEquiv]
    have hzero : ∑ c : C, channelErrorProb F p₀ (e (0, c)).1 =
        ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ c := by
      have h1 : ∀ c : C, channelErrorProb F p₀ (e (0, c)).1 = channelErrorProb F p₀ c.1 := by
        intro c
        change channelErrorProb F p₀ ((0 : F) • g - c.1) = _
        simp [channelErrorProb_neg]
      simp_rw [h1]
      exact (Finset.sum_subtype (C : Set (ι → F)).toFinite.toFinset
        (fun _ ↦ Set.Finite.mem_toFinset _) (fun v ↦ channelErrorProb F p₀ v)).symm
    have hnonzero : ∀ a ∈ ({0}ᶜ : Finset F),
        ∑ c : C, channelErrorProb F p₀ (e (a, c)).1 =
          ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ (g - c) := by
      intro a ha
      have ha0 : a ≠ 0 := by simpa using ha
      have hstep : ∑ c : C, channelErrorProb F p₀ (e (a, c)).1 =
          ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ (a • g - c) := by
        change ∑ c : C, channelErrorProb F p₀ (a • g - c.1) = _
        exact (Finset.sum_subtype (C : Set (ι → F)).toFinite.toFinset
          (fun _ ↦ Set.Finite.mem_toFinset _) (fun v ↦ channelErrorProb F p₀ (a • g - v))).symm
      rw [hstep]
      have hsmul := cosetErrorProb_cosetShift_smul ha0 g C p₀
      rw [cosetErrorProb_cosetShift, cosetErrorProb_cosetShift] at hsmul
      have hC_ne : (Nat.card C : ℝ) ≠ 0 := by
        have hpos : 0 < Nat.card C := by
          rw [Nat.card_pos_iff]
          exact ⟨⟨0, C.zero_mem⟩, Set.toFinite _⟩
        exact Nat.cast_ne_zero.mpr hpos.ne'
      exact mul_left_cancel₀ (inv_ne_zero hC_ne) hsmul
    rw [hzero, Finset.sum_congr rfl hnonzero, Finset.sum_const, nsmul_eq_mul]
    have hcard_compl : ({0}ᶜ : Finset F).card = Fintype.card F - 1 := by
      rw [Finset.card_compl, Finset.card_singleton]
    rw [hcard_compl, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [cosetErrorProb_eq_inv_card_mul_sum, cosetErrorProb_eq_inv_card_mul_sum,
    cosetErrorProb_cosetShift]
  have hcoe_C : Nat.card (C : Set (ι → F)) = Nat.card C := rfl
  have hcoe_C' : Nat.card (C' : Set (ι → F)) = Nat.card C' := rfl
  change (Nat.card (C' : Set (ι → F)) : ℝ)⁻¹ *
      ∑ v ∈ (C' : Set (ι → F)).toFinite.toFinset, channelErrorProb F p₀ v = _
  rw [hcoe_C', hcoe_C, hcard, Nat.cast_mul, hsum_C']
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC_ne : (Nat.card C : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.card C := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨0, C.zero_mem⟩, Set.toFinite _⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hq_ne, hC_ne]

/-- **Repaired quaternary mask-extension identity** (`main.tex:392`): over `GF(4)`, adjoining a
row `g ∉ C` produces four cosets and satisfies
`\Fc_{C'}(p₀) = (\Fc_C(p₀) + 3 \Fc_{g - C}(p₀)) / 4`. -/
theorem cosetErrorProb_sup_span_singleton_quaternary {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (hF : Fintype.card F = 4) (C : LinearCode F ι) {g : ι → F}
    (hg : g ∉ C) (p₀ : ℝ) :
    cosetErrorProb ((C ⊔ Submodule.span F {g} : LinearCode F ι) : Set (ι → F)) p₀ =
      (cosetErrorProb (C : Set (ι → F)) p₀ + 3 * cosetErrorProb (cosetShift g C) p₀) / 4 := by
  rw [cosetErrorProb_sup_span_singleton C hg p₀, hF]
  norm_num

/-! ### Low-weight dual separator and Kløve's Theorem 1.19 (`main.tex:392, 577`) -/

/-- For any linear code `C` of dimension `r` and any `z ∉ C`, there exists a dual word
`u ∈ C⊥ \ (C ⊔ span {z})⊥` of Hamming weight at most `r + 1`. -/
theorem exists_mem_euclideanDual_not_mem_sup_hammingNorm_le {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (C : LinearCode F ι) {z : ι → F} (hz : z ∉ C) :
    ∃ u : ι → F, u ∈ Submodule.euclideanDual C ∧
      u ∉ Submodule.euclideanDual (C ⊔ Submodule.span F {z}) ∧
      hammingNorm u ≤ Module.finrank F C + 1 := by
  classical
  let C' : LinearCode F ι := C ⊔ Submodule.span F {z}
  let e := prodCodeEquivSupSpan C hz
  have hfinrank_C' : Module.finrank F C' = Module.finrank F C + 1 := by
    have h : Module.finrank F (F × C) = Module.finrank F C' := LinearEquiv.finrank_eq e
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  -- Coordinate evaluation functionals `ev i : C' →ₗ[F] F`.
  let ev : ι → Module.Dual F C' := fun i ↦
    { toFun := fun v ↦ v.1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The dot-product pairing `(ι → F) →ₗ[F] Dual F C'` is surjective because its kernel is `C'⊥`.
  let pairing : (ι → F) →ₗ[F] Module.Dual F C' :=
    { toFun := fun u ↦
        { toFun := fun v ↦ u ⬝ᵥ v.1
          map_add' := fun v w ↦ dotProduct_add u v.1 w.1
          map_smul' := fun a v ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum,
              RingHom.id_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; exact add_dotProduct u₁ u₂ v.1
      map_smul' := fun a u ↦ by
        ext v; exact smul_dotProduct a u v.1 }
  have hker : LinearMap.ker pairing = Submodule.euclideanDual C' := by
    ext u
    simp only [LinearMap.mem_ker, Submodule.mem_euclideanDual']
    constructor
    · intro h v hv
      exact LinearMap.congr_fun h ⟨v, hv⟩
    · intro h
      ext ⟨v, hv⟩
      exact h v hv
  have hsurj : LinearMap.range pairing = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker pairing
    rw [hker, Module.finrank_fintype_fun_eq_card] at h1
    have h2 := Submodule.finrank_add_finrank_euclideanDual C'
    have h3 : Module.finrank F (Module.Dual F C') = Module.finrank F C' :=
      Subspace.dual_finrank_eq
    omega
  have hspan_ev : Submodule.span F (Set.range ev) = ⊤ := by
    refine top_unique fun φ _ ↦ ?_
    have hmem : φ ∈ LinearMap.range pairing := by rw [hsurj]; trivial
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hmem
    have hcomb : pairing u = ∑ i : ι, u i • ev i := by
      ext v
      simp [pairing, ev, dotProduct]
    rw [hcomb]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Extract a linearly independent subset `I ⊆ ι` whose evaluations span `Dual F C'`.
  obtain ⟨I, -, -, hspanI, hliI⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F ev) (Set.empty_subset Set.univ)
  have hspanI_top : Submodule.span F (ev '' I) = ⊤ := by
    rw [← hspan_ev, ← Set.image_univ]
    exact le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ I)))
      (Submodule.span_le.mpr hspanI)
  have hcardI : I.toFinset.card ≤ Module.finrank F C + 1 := by
    have hli' : LinearIndependent F (fun i : I.toFinset ↦ ev i.1) := by
      have : LinearIndepOn F ev (I.toFinset : Set ι) := by rwa [Set.coe_toFinset]
      exact this
    have hle := hli'.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq, hfinrank_C'] at hle
    exact hle
  -- Construct the functional `φ ∈ Dual F C'` killing `C` and sending `z` to `1`.
  let φ : Module.Dual F C' := (LinearMap.fst F F C).comp e.symm.toLinearMap
  have hφ_C : ∀ c (hc : c ∈ C), φ ⟨c, Submodule.mem_sup_left hc⟩ = 0 := by
    intro c hc
    have he0 : e (0, ⟨-c, C.neg_mem hc⟩) = ⟨c, Submodule.mem_sup_left hc⟩ := by
      apply Subtype.ext
      change (0 : F) • z - (-c) = c
      simp
    change (LinearMap.fst F F C) (e.symm ⟨c, Submodule.mem_sup_left hc⟩) = 0
    rw [← he0, LinearEquiv.symm_apply_apply]
    rfl
  have hφ_z : φ ⟨z, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩ = 1 := by
    have he1 : e (1, ⟨0, C.zero_mem⟩) =
        ⟨z, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩ := by
      apply Subtype.ext
      change (1 : F) • z - 0 = z
      simp
    change (LinearMap.fst F F C) (e.symm ⟨z, _⟩) = 1
    rw [← he1, LinearEquiv.symm_apply_apply]
    rfl
  -- Expand `φ` in `ev '' I`.
  have hφ_mem : φ ∈ Submodule.span F (ev '' I) := by rw [hspanI_top]; trivial
  rw [Finsupp.mem_span_image_iff_linearCombination] at hφ_mem
  obtain ⟨coeff, hcoeff_supp, hcoeff_eq⟩ := hφ_mem
  have hdot_eq : ∀ v : C', (fun i ↦ coeff i) ⬝ᵥ v.1 = φ v := by
    intro v
    rw [← hcoeff_eq, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  refine ⟨fun i ↦ coeff i, ?_, ?_, ?_⟩
  · -- `u ∈ C⊥`
    rw [Submodule.mem_euclideanDual']
    intro c hc
    rw [hdot_eq ⟨c, Submodule.mem_sup_left hc⟩, hφ_C c hc]
  · -- `u ∉ C'⊥`
    rw [Submodule.mem_euclideanDual']
    intro hmem
    have h0 := hmem z (Submodule.mem_sup_right (Submodule.subset_span rfl))
    rw [hdot_eq ⟨z, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩, hφ_z] at h0
    exact one_ne_zero h0
  · -- `hammingNorm u ≤ finrank F C + 1`
    have hsub : Finset.univ.filter (fun i : ι ↦ coeff i ≠ 0) ⊆ I.toFinset := by
      intro i hi
      rw [Set.mem_toFinset]
      exact hcoeff_supp (Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2)
    exact (Finset.card_le_card hsub).trans hcardI

/-- **Kløve's Theorem 1.19 (general `q`-ary linear codes)** (`main.tex:392, 577`): for a linear
code `C` of dimension `r` over a finite field `F` with `|F| = q`, any proper coset `z - C`
(`z ∉ C`), and any `p₀ ∈ [1/q, 1]`,
`\Fc_{z - C}(p₀) / \Fc_C(p₀) ≤ (1 - y^(r + 1)) / (1 + (q - 1) y^(r + 1))`,
where `y = (q p₀ - 1) / (q - 1)`. Proved unconditionally under standard Lean axioms. -/
theorem cosetErrorProb_div_le_klove {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) {z : ι → F} (hz : z ∉ C) {p₀ : ℝ}
    (hp0 : (Fintype.card F : ℝ)⁻¹ ≤ p₀) (hp1 : p₀ ≤ 1) :
    cosetErrorProb (cosetShift z C) p₀ / cosetErrorProb (C : Set (ι → F)) p₀ ≤
      (1 - (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
          (Module.finrank F C + 1)) /
        (1 + ((Fintype.card F : ℝ) - 1) *
          (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
            (Module.finrank F C + 1)) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  let y : ℝ := (q * p₀ - 1) / (q - 1)
  have hq_gt_one : (1 : ℝ) < q := by
    change (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hy0 : 0 ≤ y := by
    have hmul : 1 ≤ q * p₀ := by
      have := mul_le_mul_of_nonneg_left hp0 hq_pos.le
      rwa [mul_inv_cancel₀ hq_pos.ne'] at this
    exact div_nonneg (sub_nonneg.mpr hmul) hqm1_pos.le
  have hy1 : y ≤ 1 := by
    rw [div_le_one hqm1_pos]
    nlinarith
  let C' : LinearCode F ι := C ⊔ Submodule.span F {z}
  let D : Finset (ι → F) := (Submodule.euclideanDual C : Set (ι → F)).toFinite.toFinset
  let D' : Finset (ι → F) := (Submodule.euclideanDual C' : Set (ι → F)).toFinite.toFinset
  have hD'_sub : D' ⊆ D := by
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact Submodule.euclideanDual_antitone le_sup_left hu
  let A : ℝ := ∑ u ∈ D', y ^ hammingNorm u
  let B : ℝ := ∑ u ∈ D \ D', y ^ hammingNorm u
  have hA_pos : 0 < A := by
    have h0D' : (0 : ι → F) ∈ D' := (Set.Finite.mem_toFinset _).mpr (Submodule.zero_mem _)
    have hle : (1 : ℝ) ≤ A := by
      have hterm : y ^ hammingNorm (0 : ι → F) = 1 := by simp
      rw [← hterm]
      exact Finset.single_le_sum (fun u _ ↦ pow_nonneg hy0 _) h0D'
    linarith
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun u _ ↦ pow_nonneg hy0 _
  -- Express `q^N F_C(p₀) = A + B` and `q^N F_{C'}(p₀) = A`.
  have hFC : q ^ Fintype.card ι * cosetErrorProb (C : Set (ι → F)) p₀ = A + B := by
    have h := card_pow_mul_cosetErrorProb_eq_sum_dual C p₀
    change q ^ Fintype.card ι * cosetErrorProb (C : Set (ι → F)) p₀ = ∑ u ∈ D, y ^ hammingNorm u
      at h
    rw [h, ← Finset.sum_sdiff hD'_sub, add_comm]
  have hFC' : q ^ Fintype.card ι * cosetErrorProb (C' : Set (ι → F)) p₀ = A :=
    card_pow_mul_cosetErrorProb_eq_sum_dual C' p₀
  -- Express `q^N (q - 1) F_{z - C}(p₀) = (q - 1) A - B`.
  have hFshift :
      q ^ Fintype.card ι * ((q - 1) * cosetErrorProb (cosetShift z C) p₀) = (q - 1) * A - B := by
    have hext := cosetErrorProb_sup_span_singleton C hz p₀
    have hext' : q * cosetErrorProb (C' : Set (ι → F)) p₀ =
        cosetErrorProb (C : Set (ι → F)) p₀ + (q - 1) * cosetErrorProb (cosetShift z C) p₀ := by
      have := congrArg (q * ·) hext
      field_simp [hq_pos.ne'] at this
      linarith
    have hmul := congrArg (q ^ Fintype.card ι * ·) hext'
    have h1 : q ^ Fintype.card ι * (q * cosetErrorProb (C' : Set (ι → F)) p₀) = q * A := by
      rw [← mul_assoc, mul_comm (q ^ Fintype.card ι) q, mul_assoc, hFC']
    rw [h1, mul_add, hFC] at hmul
    linarith
  -- Bound `B ≥ (q - 1) y^(r + 1) A` using a low-weight dual separator `u₀ ∈ D \ D'`.
  obtain ⟨u₀, hu₀_dual, hu₀_not, hu₀_wt⟩ := exists_mem_euclideanDual_not_mem_sup_hammingNorm_le C hz
  have hB_ge : (q - 1) * y ^ (Module.finrank F C + 1) * A ≤ B := by
    -- Inject `({0}ᶜ : Finset F) × D'` into `D \ D'` via `(a, v) ↦ a • u₀ + v`.
    let φ : F × (ι → F) → ι → F := fun av ↦ av.1 • u₀ + av.2
    let dom : Finset (F × (ι → F)) := ({0}ᶜ : Finset F) ×ˢ D'
    have hmaps : ∀ av ∈ dom, φ av ∈ D \ D' := by
      rintro ⟨a, v⟩ hav
      simp only [dom, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton,
        Finset.mem_sdiff] at hav ⊢
      obtain ⟨ha0, hvD'⟩ := hav
      have hv_dual' : v ∈ Submodule.euclideanDual C' := (Set.Finite.mem_toFinset _).mp hvD'
      have hv_dual : v ∈ Submodule.euclideanDual C :=
        Submodule.euclideanDual_antitone le_sup_left hv_dual'
      refine ⟨(Set.Finite.mem_toFinset _).mpr
        (Submodule.add_mem _ (Submodule.smul_mem _ a hu₀_dual) hv_dual), ?_⟩
      intro hmem
      have hmem' : a • u₀ + v ∈ Submodule.euclideanDual C' := (Set.Finite.mem_toFinset _).mp hmem
      have hau₀ : a • u₀ ∈ Submodule.euclideanDual C' := by
        simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hmem' hv_dual'
      have hu₀_in : u₀ ∈ Submodule.euclideanDual C' := by
        have := Submodule.smul_mem _ a⁻¹ hau₀
        rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
      exact hu₀_not hu₀_in
    have hinj : Set.InjOn φ dom := by
      rintro ⟨a₁, v₁⟩ h₁ ⟨a₂, v₂⟩ h₂ heq
      simp only [Finset.mem_coe, dom, Finset.mem_product, Finset.mem_compl,
        Finset.mem_singleton] at h₁ h₂
      have hv₁ : v₁ ∈ Submodule.euclideanDual C' := (Set.Finite.mem_toFinset _).mp h₁.2
      have hv₂ : v₂ ∈ Submodule.euclideanDual C' := (Set.Finite.mem_toFinset _).mp h₂.2
      have hdiff : (a₁ - a₂) • u₀ = v₂ - v₁ := by
        change a₁ • u₀ + v₁ = a₂ • u₀ + v₂ at heq
        rw [sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
      have ha : a₁ = a₂ := by
        by_contra hne
        have hnz : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
        have hmem : u₀ ∈ Submodule.euclideanDual C' := by
          have := Submodule.smul_mem _ (a₁ - a₂)⁻¹ (Submodule.sub_mem _ hv₂ hv₁)
          rwa [← hdiff, smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
        exact hu₀_not hmem
      subst ha
      have hv : v₁ = v₂ := add_left_cancel heq
      exact Prod.ext rfl hv
    have hsum_le : ∑ av ∈ dom, y ^ hammingNorm (φ av) ≤ B := by
      have himg : ∑ av ∈ dom, y ^ hammingNorm (φ av) = ∑ u ∈ dom.image φ, y ^ hammingNorm u :=
        (Finset.sum_image (f := fun u ↦ y ^ hammingNorm u)
          (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦ pow_nonneg hy0 _)
      intro u hu
      obtain ⟨av, hav, rfl⟩ := Finset.mem_image.mp hu
      exact hmaps av hav
    have hterm_ge : ∀ av ∈ dom,
        y ^ (Module.finrank F C + 1) * y ^ hammingNorm av.2 ≤ y ^ hammingNorm (φ av) := by
      rintro ⟨a, v⟩ hav
      simp only [dom, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton] at hav
      have hwt_a : hammingNorm (a • u₀) = hammingNorm u₀ := by
        simp only [hammingNorm]
        congr 1; ext i; simp [hav.1]
      have hwt_le : hammingNorm (a • u₀ + v) ≤ Module.finrank F C + 1 + hammingNorm v := by
        calc hammingNorm (a • u₀ + v)
            ≤ hammingNorm (a • u₀) + hammingNorm v := TauCeti.hammingNorm_add_le _ _
          _ = hammingNorm u₀ + hammingNorm v := by rw [hwt_a]
          _ ≤ Module.finrank F C + 1 + hammingNorm v := Nat.add_le_add_right hu₀_wt _
      rw [← pow_add]
      exact pow_le_pow_of_le_one hy0 hy1 hwt_le
    calc (q - 1) * y ^ (Module.finrank F C + 1) * A
        = ∑ av ∈ dom, y ^ (Module.finrank F C + 1) * y ^ hammingNorm av.2 := by
          simp only [dom, Finset.sum_product, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          have hcard_compl : ({0}ᶜ : Finset F).card = Fintype.card F - 1 := by
            rw [Finset.card_compl, Finset.card_singleton]
          rw [hcard_compl, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          change (q - 1) * y ^ (Module.finrank F C + 1) * A =
            y ^ (Module.finrank F C + 1) * ((q - 1) * A)
          ring
      _ ≤ ∑ av ∈ dom, y ^ hammingNorm (φ av) := Finset.sum_le_sum hterm_ge
      _ ≤ B := hsum_le
  -- Combine into the target ratio inequality.
  have hratio_eq :
      cosetErrorProb (cosetShift z C) p₀ / cosetErrorProb (C : Set (ι → F)) p₀ =
        ((q - 1) * A - B) / ((q - 1) * (A + B)) := by
    have hqN_ne : q ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hAB_pos : 0 < A + B := by linarith
    have hFC_ne : cosetErrorProb (C : Set (ι → F)) p₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hFC
      linarith
    rw [div_eq_div_iff hFC_ne (mul_ne_zero hqm1_pos.ne' hAB_pos.ne')]
    have h1 : q ^ Fintype.card ι *
        (cosetErrorProb (cosetShift z C) p₀ * ((q - 1) * (A + B))) =
        q ^ Fintype.card ι * (((q - 1) * A - B) * cosetErrorProb (C : Set (ι → F)) p₀) := by
      calc q ^ Fintype.card ι *
            (cosetErrorProb (cosetShift z C) p₀ * ((q - 1) * (A + B)))
          = (q ^ Fintype.card ι * ((q - 1) * cosetErrorProb (cosetShift z C) p₀)) * (A + B) := by
            ring
        _ = ((q - 1) * A - B) * (q ^ Fintype.card ι * cosetErrorProb (C : Set (ι → F)) p₀) := by
            rw [hFshift, hFC]
        _ = q ^ Fintype.card ι * (((q - 1) * A - B) * cosetErrorProb (C : Set (ι → F)) p₀) := by
            ring
    exact mul_left_cancel₀ hqN_ne h1
  rw [hratio_eq]
  have hdenom1 : 0 < (q - 1) * (A + B) := mul_pos hqm1_pos (by linarith)
  have hdenom2 : 0 < 1 + (q - 1) * y ^ (Module.finrank F C + 1) := by
    have := mul_nonneg hqm1_pos.le (pow_nonneg hy0 (Module.finrank F C + 1))
    linarith
  rw [div_le_div_iff₀ hdenom1 hdenom2]
  have hkey : q * ((q - 1) * y ^ (Module.finrank F C + 1) * A) ≤ q * B :=
    mul_le_mul_of_nonneg_left hB_ge hq_pos.le
  nlinarith

/-- **Kløve's Theorem 1.19 (quaternary specialization, `main.tex:577`)**: for a quaternary linear
code `C` of dimension `r`, any proper coset `z - C` (`z ∉ C`), and `p₀ ∈ [1/4, 1]`,
`\Fc_{z - C}(p₀) / \Fc_C(p₀) ≤ (1 - ((4 p₀ - 1)/3)^(r+1)) / (1 + 3 ((4 p₀ - 1)/3)^(r+1)) ≤ 1`. -/
theorem cosetErrorProb_div_le_klove_quaternary {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (hF : Fintype.card F = 4) (C : LinearCode F ι) {z : ι → F} (hz : z ∉ C)
    {p₀ : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p₀) (hp1 : p₀ ≤ 1) :
    cosetErrorProb (cosetShift z C) p₀ / cosetErrorProb (C : Set (ι → F)) p₀ ≤
      (1 - ((4 * p₀ - 1) / 3) ^ (Module.finrank F C + 1)) /
        (1 + 3 * ((4 * p₀ - 1) / 3) ^ (Module.finrank F C + 1)) := by
  have hp0' : (Fintype.card F : ℝ)⁻¹ ≤ p₀ := by rw [hF]; norm_num; linarith
  have h := cosetErrorProb_div_le_klove C hz hp0' hp1
  rw [hF] at h
  norm_num at h ⊢
  exact h

/-- For any linear code `C`, any shift `z : ι → F`, and `p₀ ∈ [1/q, 1]`,
`\Fc_{z - C}(p₀) ≤ \Fc_C(p₀)` (`main.tex:392, 577`). -/
theorem cosetErrorProb_shift_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (z : ι → F) {p₀ : ℝ}
    (hp0 : (Fintype.card F : ℝ)⁻¹ ≤ p₀) (hp1 : p₀ ≤ 1) :
    cosetErrorProb (cosetShift z C) p₀ ≤ cosetErrorProb (C : Set (ι → F)) p₀ := by
  by_cases hz : z ∈ C
  · rw [cosetShift_of_mem hz]
  · have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp0_pos : 0 < p₀ := lt_of_lt_of_le (inv_pos.mpr hq_pos) hp0
    have hFC_pos : 0 < cosetErrorProb (C : Set (ι → F)) p₀ :=
      cosetErrorProb_pos_of_zero_mem C.zero_mem hp0_pos hp1
    have hklove := cosetErrorProb_div_le_klove C hz hp0 hp1
    have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
      have : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
      exact_mod_cast this
    have hy0 : 0 ≤ ((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1) := by
      have hmul : 1 ≤ (Fintype.card F : ℝ) * p₀ := by
        have := mul_le_mul_of_nonneg_left hp0 hq_pos.le
        rwa [mul_inv_cancel₀ hq_pos.ne'] at this
      exact div_nonneg (sub_nonneg.mpr hmul) (by linarith)
    have hpow0 : 0 ≤ (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
        (Module.finrank F C + 1) := pow_nonneg hy0 _
    have hle1 : (1 - (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
          (Module.finrank F C + 1)) /
        (1 + ((Fintype.card F : ℝ) - 1) *
          (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
            (Module.finrank F C + 1)) ≤ 1 := by
      have hden : 0 < 1 + ((Fintype.card F : ℝ) - 1) *
          (((Fintype.card F : ℝ) * p₀ - 1) / ((Fintype.card F : ℝ) - 1)) ^
            (Module.finrank F C + 1) := by nlinarith
      rw [div_le_one hden]
      nlinarith
    exact (div_le_one hFC_pos).mp (hklove.trans hle1)

/-! ### Lemma 3 (`\label{l3}`, `main.tex:570-578`) -/

/-- **Lemma 3 (`\label{l3}`, general `q`-ary form)**: for any linear code `C` over a finite field
`F` of size `q` and `p₀ ∈ [1/q, 1]`,
`∑_z \Fc_{z - C}(p₀) log₂(\Fc_{z - C}(p₀) / \Fc_C(p₀)) ≤ 0`. -/
theorem sum_cosetErrorProb_mul_logb_div_nonpos {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {p₀ : ℝ}
    (hp0 : (Fintype.card F : ℝ)⁻¹ ≤ p₀) (hp1 : p₀ ≤ 1) :
    ∑ z : ι → F, cosetErrorProb (cosetShift z C) p₀ *
      Real.logb 2 (cosetErrorProb (cosetShift z C) p₀ / cosetErrorProb (C : Set (ι → F)) p₀) ≤
        0 := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp0_pos : 0 < p₀ := lt_of_lt_of_le (inv_pos.mpr hq_pos) hp0
  have hFC_pos : 0 < cosetErrorProb (C : Set (ι → F)) p₀ :=
    cosetErrorProb_pos_of_zero_mem C.zero_mem hp0_pos hp1
  refine Finset.sum_nonpos fun z _ ↦ ?_
  have hz_nonneg : 0 ≤ cosetErrorProb (cosetShift z C) p₀ :=
    cosetErrorProb_nonneg _ hp0_pos.le hp1
  have hz_le : cosetErrorProb (cosetShift z C) p₀ ≤ cosetErrorProb (C : Set (ι → F)) p₀ :=
    cosetErrorProb_shift_le C z hp0 hp1
  have hlog : Real.logb 2
      (cosetErrorProb (cosetShift z C) p₀ / cosetErrorProb (C : Set (ι → F)) p₀) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (div_nonneg hz_nonneg hFC_pos.le)
      ((div_le_one hFC_pos).mpr hz_le)
  exact mul_nonpos_of_nonneg_of_nonpos hz_nonneg hlog

/-- **Lemma 3 (`\label{l3}`, quaternary specialization, `main.tex:570-573`)**: for a quaternary
linear code `C₂` and `1/4 ≤ p₀ ≤ 1`,
`∑_z \Fc_{z - C₂}(p₀) log₂(\Fc_{z - C₂}(p₀) / \Fc_{C₂}(p₀)) ≤ 0`. -/
theorem lemma_l3 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (hF : Fintype.card F = 4) (C₂ : LinearCode F ι) {p₀ : ℝ}
    (hp0 : (1 : ℝ) / 4 ≤ p₀) (hp1 : p₀ ≤ 1) :
    ∑ z : ι → F, cosetErrorProb (cosetShift z C₂) p₀ *
      Real.logb 2 (cosetErrorProb (cosetShift z C₂) p₀ / cosetErrorProb (C₂ : Set (ι → F)) p₀) ≤
        0 := by
  have hp0' : (Fintype.card F : ℝ)⁻¹ ≤ p₀ := by rw [hF]; norm_num; linarith
  exact sum_cosetErrorProb_mul_logb_div_nonpos C₂ hp0' hp1

/-! ### Lemma 4 (`\label{l4}`, `main.tex:584-597`) -/

/-- The coset error probability distribution `z ↦ \Fc_{z - C}(p₀)` packaged as a `PMF` on `ι → F`
for `p₀ ∈ [0, 1]`. -/
noncomputable def cosetErrorPMF {F ι : Type*} [Ring F] [Fintype F] [DecidableEq F] [Nontrivial F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) (p₀ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    PMF (ι → F) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (cosetErrorProb (cosetShift z C) p₀)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ cosetErrorProb_nonneg _ hp0 hp1),
      sum_cosetErrorProb_eq_one C p₀, ENNReal.ofReal_one])

/-- Real-valued mass of `cosetErrorPMF`. -/
theorem cosetErrorPMF_toReal {F ι : Type*} [Ring F] [Fintype F] [DecidableEq F] [Nontrivial F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (z : ι → F) :
    (cosetErrorPMF C p₀ hp0 hp1 z).toReal = cosetErrorProb (cosetShift z C) p₀ := by
  simp [cosetErrorPMF, ENNReal.toReal_ofReal (cosetErrorProb_nonneg _ hp0 hp1)]

/-- **Lemma 4 (`\label{l4}`, general `q`-ary form)**: for linear codes `C₁`, `C₂` over a finite
nontrivial ring `F` of size `q` and `p₀ ∈ (0, 1]`,
`∑_z \Fc_{z - C₁}(p₀) log₂(\Fc_{C₂}(p₀) / \Fc_{z - C₁}(p₀)) ≤ log₂(q^N \Fc_{C₂}(p₀))`. -/
theorem sum_cosetErrorProb_mul_logb_div_le {F ι : Type*} [Ring F] [Fintype F] [DecidableEq F]
    [Nontrivial F] [Fintype ι] [DecidableEq ι] (C₁ C₂ : LinearCode F ι) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∑ z : ι → F, cosetErrorProb (cosetShift z C₁) p₀ *
      Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀ / cosetErrorProb (cosetShift z C₁) p₀) ≤
        Real.logb 2 ((Fintype.card F : ℝ) ^ Fintype.card ι *
          cosetErrorProb (C₂ : Set (ι → F)) p₀) := by
  let μ := cosetErrorPMF C₁ p₀ hp0.le hp1
  have hC₂_pos : 0 < cosetErrorProb (C₂ : Set (ι → F)) p₀ :=
    cosetErrorProb_pos_of_zero_mem C₂.zero_mem hp0 hp1
  have hterm : ∀ z : ι → F,
      cosetErrorProb (cosetShift z C₁) p₀ *
        Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀ /
          cosetErrorProb (cosetShift z C₁) p₀) =
      (μ z).toReal * Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀) +
        (μ z).toReal * surprisal μ z := by
    intro z
    rw [cosetErrorPMF_toReal]
    by_cases hz : cosetErrorProb (cosetShift z C₁) p₀ = 0
    · simp [hz]
    · rw [surprisal, cosetErrorPMF_toReal, Real.logb_div hC₂_pos.ne' hz]
      ring
  have hsum : ∑ z : ι → F, cosetErrorProb (cosetShift z C₁) p₀ *
      Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀ /
        cosetErrorProb (cosetShift z C₁) p₀) =
      Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀) + entropy μ := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal μ, one_mul, entropy_eq_sum_surprisal]
  have hent : entropy μ ≤ Real.logb 2 ((Fintype.card F : ℝ) ^ Fintype.card ι) := by
    have h := entropy_le_log_card μ
    rw [Fintype.card_fun, Nat.cast_pow] at h
    exact h
  have hqN_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [hsum, Real.logb_mul hqN_pos.ne' hC₂_pos.ne']
  linarith

/-- **Lemma 4 (`\label{l4}`, quaternary specialization, `main.tex:584-588`)**: for quaternary
linear codes `C₁`, `C₂` and `p₀ ∈ (0, 1]`,
`∑_z \Fc_{z - C₁}(p₀) log₂(\Fc_{C₂}(p₀) / \Fc_{z - C₁}(p₀)) ≤ log₂(4^N \Fc_{C₂}(p₀))`. -/
theorem lemma_l4 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (hF : Fintype.card F = 4) (C₁ C₂ : LinearCode F ι) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∑ z : ι → F, cosetErrorProb (cosetShift z C₁) p₀ *
      Real.logb 2 (cosetErrorProb (C₂ : Set (ι → F)) p₀ / cosetErrorProb (cosetShift z C₁) p₀) ≤
        Real.logb 2 ((4 : ℝ) ^ Fintype.card ι * cosetErrorProb (C₂ : Set (ι → F)) p₀) := by
  have h := sum_cosetErrorProb_mul_logb_div_le C₁ C₂ hp0 hp1
  rw [hF] at h
  norm_cast at h ⊢

end Papers.arxiv_2102_10433
