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

public import Papers.arxiv_2102_10433.CosetWeight

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Secrecy leakage upper bound for quaternary PUF wiretap polar coding

This module completes the formalization of Section IV and the Appendix of Yonghong Bai and
Zhiyuan Yan, *A Novel Key Generation Scheme Using Quaternary PUF Responses and Wiretap Polar
Coding* (`arXiv:2102.10433`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Conditional and marginal wiretap channel output laws (`wiretapGivenSecretPMF_apply_toReal`,
  Eq. `(pzs0)` @ `main.tex:547`, `conditionalEntropy_jointSecretWiretapPMF` @ `main.tex:527`,
  `wiretapMarginalPMF_apply_toReal`, Eq. `(pz)` @ `main.tex:548`);
- The secrecy leakage decomposition (Eq. `(SL2)` @ `main.tex:564-567`,
  `secrecyLeakage_eq_sum_decomposition`);
- **Theorem 1 (`\label{thm}`, `main.tex:386-390`)**: `secrecyLeakage_le_qary` (general `q`-ary
  finite field) and `theorem_secrecyLeakage_bound` (exact quaternary specialization for
  `p₁ = p₂ = p₃ = (1 - p₀) / 3` and `p₀ ∈ [1/4, 1]`);
- **Section IV corollaries (`main.tex:392`)**: zero secrecy leakage when
  `p₀ = p₁ = p₂ = p₃ = 1/4` (`secrecyLeakage_eq_zero_of_uniform`), and monotonic reduction of
  the secrecy leakage upper bound when increasing the mask length
  (`secrecyLeakage_bound_addMaskIndex_le`, `secrecyLeakage_bound_antitone`);
- **Formalization note counterexample (`main.tex:392`)**:
  `counterexample_binary_average_formula_quaternary`, demonstrating on a non-degenerate
  `(2, 1)` quaternary repetition code at `p₀ = 1/2` that the binary-style two-coset average
  written in prose at `main.tex:392` does not equal `\Fc_{\mathcal{C}_2'}(p₀)` over `GF(4)`,
  while the repaired four-coset formula `(\Fc_{\mathcal{C}_2} + 3 \Fc_{g - \mathcal{C}_2}) / 4`
  holds identically;
- **Intended-domain joint non-vacuity witness**: `nonvacuity_wiretapPolarCode_gf4`, constructing
  a concrete length-4 Arikan wiretap polar code over `GF(4) = GaloisField 2 2` with `r = 1`
  mask symbol, `s = 1` secret symbol, `f = 2` frozen symbols, and biased symmetric PUF noise
  `p₀ = 1/2`, `p₁ = p₂ = p₃ = 1/6`.
-/

public section

namespace Papers.arxiv_2102_10433

open Finset Matrix TauCeti
open Cslib.Probability.PMF

/-! ### Conditional and marginal wiretap output distributions (Appendix Eqs. (pzs0), (pz)) -/

/-- Under symmetric `q`-ary PUF symbol noise (`p a = (1 - p 0) / (q - 1)` for `a ≠ 0`), the i.i.d.
noise vector probability mass equals `channelErrorProb F (p 0).toReal v`. -/
theorem wiretapNoisePMF_apply_toReal {F ι : Type*} [Fintype F] [Zero F] [DecidableEq F]
    [Fintype ι] {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (v : ι → F) :
    (WiretapPolarCode.wiretapNoisePMF ι p v).toReal = channelErrorProb F (p 0).toReal v := by
  rw [WiretapPolarCode.wiretapNoisePMF_apply, ENNReal.toReal_prod, channelErrorProb_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hvi : v i = 0
  · simp [hvi]
  · simp [hvi, hsym (v i) hvi]

/-- Helper: mapping a `PMF` by left translation `q ↦ x + q` evaluates at `z` to `μ (z - x)`. -/
private theorem pmf_map_add_left_apply {G : Type*} [AddCommGroup G] (μ : PMF G) (x z : G) :
    (μ.map fun q ↦ x + q) z = μ (z - x) := by
  change (μ.map (Equiv.addLeft x)) z = μ (z - x)
  rw [map_equiv_apply]
  simp [neg_add_eq_sub]

/-- Conditional probability formula (`main.tex:522-526`): given secret seed `s`,
`Pr{z | s} = \Fc_{z - s G_{\mathcal{S}} - \mathcal{C}_2}(p₀)`. -/
theorem wiretapGivenSecretPMF_apply_toReal {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (s : W.secretIdx → F) (z : ι → F) :
    (W.wiretapGivenSecretPMF p s z).toReal =
      cosetErrorProb (cosetShift (z - s ᵥ* W.secretGenerator) W.codeC2) (p 0).toReal := by
  classical
  rw [W.wiretapGivenSecretPMF_eq_bind, bind_apply_toReal]
  have hterm : ∀ m : W.maskIdx → F,
      ((uniformOfFintype (W.maskIdx → F)) m).toReal *
        (((WiretapPolarCode.wiretapNoisePMF ι p).map fun q ↦ W.encode s m + q) z).toReal =
      (Nat.card W.codeC2 : ℝ)⁻¹ *
        channelErrorProb F (p 0).toReal ((z - s ᵥ* W.secretGenerator) - m ᵥ* W.maskGenerator) := by
    intro m
    rw [pmf_map_add_left_apply, wiretapNoisePMF_apply_toReal hsym, W.encode_eq,
      uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_coe, W.natCard_codeC2]
    congr 2
    abel
  simp_rw [hterm, ← Finset.mul_sum]
  rw [cosetErrorProb_cosetShift]
  congr 1
  let enc := (Matrix.isGeneratorMatrix_generatedBy W.maskGenerator).encodingEquiv
    W.maskGenerator_row_linearIndependent
  let _ : Fintype W.codeC2 := Fintype.ofFinite W.codeC2
  have hsub : ∑ c ∈ (W.codeC2 : Set (ι → F)).toFinite.toFinset,
      channelErrorProb F (p 0).toReal ((z - s ᵥ* W.secretGenerator) - c) =
      ∑ c : W.codeC2, channelErrorProb F (p 0).toReal ((z - s ᵥ* W.secretGenerator) - c.1) :=
    Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _
  rw [hsub]
  let enc' : (W.maskIdx → F) ≃ₗ[F] W.codeC2 :=
    enc.trans (LinearEquiv.ofEq _ _ W.codeC2_eq_generatedBy.symm)
  rw [← Equiv.sum_comp enc'.toEquiv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hval : (enc'.toEquiv m : ι → F) = m ᵥ* W.maskGenerator := by
    simp only [enc', LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
    exact LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply _ _ m
  rw [hval]

/-- **Equation `(pzs0)` (`main.tex:547`)**: `Pr{z | s = 0} = \Fc_{z - \mathcal{C}_2}(p₀)`. -/
theorem wiretapGivenSecretPMF_zero_apply_toReal {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (z : ι → F) :
    (W.wiretapGivenSecretPMF p 0 z).toReal =
      cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal := by
  have h := wiretapGivenSecretPMF_apply_toReal W hsym 0 z
  simpa only [Matrix.zero_vecMul, sub_zero] using h

/-- Translation invariance of conditional entropy (`main.tex:527`):
`H(z | s) = H(z | s = 0)`. -/
theorem conditionalEntropy_jointSecretWiretapPMF {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) (p : PMF F) :
    conditionalEntropy (W.jointSecretWiretapPMF p) = entropy (W.wiretapGivenSecretPMF p 0) := by
  rw [W.jointSecretWiretapPMF_eq_bind, conditionalEntropy_bind_pair]
  have hent : ∀ s : W.secretIdx → F,
      entropy (W.wiretapGivenSecretPMF p s) = entropy (W.wiretapGivenSecretPMF p 0) := by
    intro s
    rw [W.wiretapGivenSecretPMF_eq_map_zero p s]
    exact entropy_map_of_injective _ (add_left_injective (s ᵥ* W.secretGenerator))
  simp_rw [hent, ← Finset.sum_mul, sum_toReal, one_mul]

/-- **Equation `(pz)` (`main.tex:529-535, 548`)**: the marginal output distribution of the wiretap
channel satisfies `Pr{z} = \Fc_{z - \mathcal{C}_1}(p₀)`. -/
theorem wiretapMarginalPMF_apply_toReal {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (z : ι → F) :
    (((W.jointSecretWiretapPMF p).map Prod.snd) z).toReal =
      cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal := by
  classical
  rw [W.jointSecretWiretapPMF_map_snd, bind_apply_toReal]
  have hterm : ∀ sm : (W.secretIdx → F) × (W.maskIdx → F),
      ((uniformOfFintype ((W.secretIdx → F) × (W.maskIdx → F))) sm).toReal *
        (((WiretapPolarCode.wiretapNoisePMF ι p).map fun q ↦ W.encode sm.1 sm.2 + q) z).toReal =
      (Nat.card W.codeC1 : ℝ)⁻¹ *
        channelErrorProb F (p 0).toReal (z - W.encode sm.1 sm.2) := by
    intro sm
    rw [pmf_map_add_left_apply, wiretapNoisePMF_apply_toReal hsym, uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, ← pow_add, add_comm W.secretIdx.card,
      W.natCard_codeC1]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [cosetErrorProb_cosetShift]
  congr 1
  let _ : Fintype W.codeC1 := Fintype.ofFinite W.codeC1
  have hsub : ∑ c ∈ (W.codeC1 : Set (ι → F)).toFinite.toFinset,
      channelErrorProb F (p 0).toReal (z - c) =
      ∑ c : W.codeC1, channelErrorProb F (p 0).toReal (z - c.1) :=
    Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _
  rw [hsub]
  let eC1 : ((W.secretIdx → F) × (W.maskIdx → F)) ≃ W.codeC1 :=
    Equiv.ofBijective _ W.encode_bijective_codeC1
  rw [← Equiv.sum_comp eC1]
  rfl

/-! ### Secrecy leakage decomposition (Appendix Eq. (SL2)) and Theorem 1 (`\label{thm}`) -/

/-- **Equation `(SL2)` (`main.tex:564-567`)**: exact decomposition of secrecy leakage into the
Lemma 2 and Lemma 3 sums whenever `0 < (p 0).toReal`. -/
theorem secrecyLeakage_eq_sum_decomposition {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (hp0_pos : 0 < (p 0).toReal) :
    W.secrecyLeakage p =
      ∑ z : ι → F, cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal *
        Real.logb 2 (cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal /
          cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal) +
      ∑ z : ι → F, cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal *
        Real.logb 2 (cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal /
          cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal) := by
  have hp1 : (p 0).toReal ≤ 1 := toReal_apply_le_one p 0
  have hFC2_pos : 0 < cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal :=
    cosetErrorProb_pos_of_zero_mem W.codeC2.zero_mem hp0_pos hp1
  rw [W.secrecyLeakage_eq_entropy_sub, conditionalEntropy_jointSecretWiretapPMF,
    entropy_eq_sum_surprisal, entropy_eq_sum_surprisal]
  have h1 : ∀ z : ι → F,
      cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal *
        Real.logb 2 (cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal /
          cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal) =
      -((W.wiretapGivenSecretPMF p 0 z).toReal * surprisal (W.wiretapGivenSecretPMF p 0) z) -
        cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal *
          Real.logb 2 (cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal) := by
    intro z
    rw [surprisal, wiretapGivenSecretPMF_zero_apply_toReal W hsym z]
    by_cases hz : cosetErrorProb (cosetShift z W.codeC2) (p 0).toReal = 0
    · simp [hz]
    · rw [Real.logb_div hz hFC2_pos.ne']
      ring
  have h2 : ∀ z : ι → F,
      cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal *
        Real.logb 2 (cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal /
          cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal) =
      cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal *
          Real.logb 2 (cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal) +
        (((W.jointSecretWiretapPMF p).map Prod.snd) z).toReal *
          surprisal ((W.jointSecretWiretapPMF p).map Prod.snd) z := by
    intro z
    rw [surprisal, wiretapMarginalPMF_apply_toReal W hsym z]
    by_cases hz : cosetErrorProb (cosetShift z W.codeC1) (p 0).toReal = 0
    · simp [hz]
    · rw [Real.logb_div hFC2_pos.ne' hz]
      ring
  simp_rw [h1, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul,
    sum_cosetErrorProb_eq_one W.codeC2 (p 0).toReal,
    sum_cosetErrorProb_eq_one W.codeC1 (p 0).toReal]
  ring

/-- **Theorem 1 (`\label{thm}`, general `q`-ary form)**: for a wiretap polar coding key generation
scheme over a finite field `F` of size `q`, if the per-cell PUF noise distribution `p` is
symmetric (`p a = (1 - p 0) / (q - 1)` for `a ≠ 0`) with `1/q ≤ p 0`, then
`SL = I(s; z) ≤ log₂(q^N \Fc_{\mathcal{C}_2}(p₀))`. -/
theorem secrecyLeakage_le_qary {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1))
    (hp0 : (Fintype.card F : ℝ)⁻¹ ≤ (p 0).toReal) :
    W.secrecyLeakage p ≤
      Real.logb 2 ((Fintype.card F : ℝ) ^ Fintype.card ι *
        cosetErrorProb (W.codeC2 : Set (ι → F)) (p 0).toReal) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp0_pos : 0 < (p 0).toReal := lt_of_lt_of_le (inv_pos.mpr hq_pos) hp0
  have hp1 : (p 0).toReal ≤ 1 := toReal_apply_le_one p 0
  rw [secrecyLeakage_eq_sum_decomposition W hsym hp0_pos]
  have hL2 := sum_cosetErrorProb_mul_logb_div_nonpos W.codeC2 hp0 hp1
  have hL3 := sum_cosetErrorProb_mul_logb_div_le W.codeC1 W.codeC2 hp0_pos hp1
  linarith

/-- **Theorem 1 (`\label{thm}`, `main.tex:386-390`)**: in the quaternary PUF wiretap polar coding
key generation scheme (`|F| = 4`), if `p₁ = p₂ = p₃ = (1 - p₀) / 3` and `p₀ ∈ [1/4, 1]`, then the
secrecy leakage `SL = I(s; z)` satisfies
`SL ≤ log₂[(4^N / |\mathcal{C}_2|) ∑_{v ∈ \mathcal{C}_2} p₀^(N - w(v)) ((1 - p₀) / 3)^w(v)]`. -/
theorem theorem_secrecyLeakage_bound {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (hF : Fintype.card F = 4) (W : WiretapPolarCode F ι) {p : PMF F}
    (hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / 3)
    (hp0 : (1 : ℝ) / 4 ≤ (p 0).toReal) :
    W.secrecyLeakage p ≤
      Real.logb 2 ((4 : ℝ) ^ Fintype.card ι / (Nat.card W.codeC2 : ℝ) *
        ∑ v ∈ (W.codeC2 : Set (ι → F)).toFinite.toFinset,
          (p 0).toReal ^ (Fintype.card ι - hammingNorm v) *
            ((1 - (p 0).toReal) / 3) ^ hammingNorm v) := by
  have hsym' : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / ((Fintype.card F : ℝ) - 1) := by
    intro a ha
    rw [hsym a ha, hF]
    norm_num
  have hp0' : (Fintype.card F : ℝ)⁻¹ ≤ (p 0).toReal := by
    rw [hF]
    norm_num
    linarith
  have h := secrecyLeakage_le_qary W hsym' hp0'
  rw [cosetErrorProb_quaternary hF, hF] at h
  have hcoe : Nat.card (W.codeC2 : Set (ι → F)) = Nat.card W.codeC2 := rfl
  rw [hcoe] at h
  simpa only [Nat.cast_ofNat, div_eq_mul_inv, mul_assoc] using h

/-! ### Section IV corollaries: zero leakage at uniformity and mask-length monotonicity -/

/-- When `p₀ = 1/4` over `GF(4)`, the Theorem 1 secrecy leakage upper bound evaluates to `0`
(`main.tex:392`). -/
theorem secrecyLeakage_bound_uniform_eq_zero {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (hF : Fintype.card F = 4) (C₂ : LinearCode F ι) :
    Real.logb 2 ((4 : ℝ) ^ Fintype.card ι *
      cosetErrorProb (C₂ : Set (ι → F)) (1 / 4)) = 0 := by
  rw [cosetErrorProb_quaternary hF]
  have hterm : ∀ v ∈ (C₂ : Set (ι → F)).toFinite.toFinset,
      ((1 : ℝ) / 4) ^ (Fintype.card ι - hammingNorm v) *
        ((1 - (1 : ℝ) / 4) / 3) ^ hammingNorm v = ((4 : ℝ) ^ Fintype.card ι)⁻¹ := by
    intro v _
    have h14 : (1 - (1 : ℝ) / 4) / 3 = (1 : ℝ) / 4 := by norm_num
    rw [h14, ← pow_add, Nat.sub_add_cancel hammingNorm_le_card_fintype, one_div, inv_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Nat.card_eq_card_finite_toFinset (C₂ : Set (ι → F)).toFinite]
  have hcard_ne : (Nat.card (C₂ : Set (ι → F)) : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.card (C₂ : Set (ι → F)) := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨0, C₂.zero_mem⟩, Set.toFinite _⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have h4N_ne : ((4 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  have hprod : (4 : ℝ) ^ Fintype.card ι *
      ((Nat.card (C₂ : Set (ι → F)) : ℝ)⁻¹ *
        ((Nat.card (C₂ : Set (ι → F)) : ℝ) * ((4 : ℝ) ^ Fintype.card ι)⁻¹)) = 1 := by
    field_simp [hcard_ne, h4N_ne]
  rw [hprod, Real.logb_one]

/-- When the quaternary PUF response is uniform (`p₀ = p₁ = p₂ = p₃ = 1/4`), the secrecy leakage is
identically `0` (`main.tex:392`). -/
theorem secrecyLeakage_eq_zero_of_uniform {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (hF : Fintype.card F = 4) (W : WiretapPolarCode F ι) :
    W.secrecyLeakage (uniformOfFintype F) = 0 := by
  classical
  have hp0 : ((uniformOfFintype F) (0 : F)).toReal = 1 / 4 := by
    rw [uniformOfFintype_apply, hF]
    norm_num
  have hsym : ∀ a : F, a ≠ 0 →
      ((uniformOfFintype F) a).toReal = (1 - ((uniformOfFintype F) (0 : F)).toReal) / 3 := by
    intro a _
    rw [uniformOfFintype_apply, hp0, hF]
    norm_num
  have hle := theorem_secrecyLeakage_bound hF W hsym (by rw [hp0])
  have hzero := secrecyLeakage_bound_uniform_eq_zero hF W.codeC2
  rw [cosetErrorProb_quaternary hF] at hzero
  have hcoe : Nat.card (W.codeC2 : Set (ι → F)) = Nat.card W.codeC2 := rfl
  rw [hcoe] at hzero
  have hbound0 : Real.logb 2 ((4 : ℝ) ^ Fintype.card ι / (Nat.card W.codeC2 : ℝ) *
      ∑ v ∈ (W.codeC2 : Set (ι → F)).toFinite.toFinset,
        ((uniformOfFintype F) (0 : F)).toReal ^ (Fintype.card ι - hammingNorm v) *
          ((1 - ((uniformOfFintype F) (0 : F)).toReal) / 3) ^ hammingNorm v) = 0 := by
    rw [hp0]
    simpa only [div_eq_mul_inv, mul_assoc] using hzero
  rw [hbound0] at hle
  exact le_antisymm hle (W.secrecyLeakage_nonneg _)

/-- Enlarging the mask code `C₂ ≤ C₂'` monotonically reduces the secrecy leakage upper bound
for all `p₀ ∈ [1/4, 1]` (`main.tex:392`). -/
theorem secrecyLeakage_bound_antitone {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (hF : Fintype.card F = 4) {C₂ C₂' : LinearCode F ι} (hsub : C₂ ≤ C₂')
    {p₀ : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p₀) (hp1 : p₀ ≤ 1) :
    Real.logb 2 ((4 : ℝ) ^ Fintype.card ι * cosetErrorProb (C₂' : Set (ι → F)) p₀) ≤
      Real.logb 2 ((4 : ℝ) ^ Fintype.card ι * cosetErrorProb (C₂ : Set (ι → F)) p₀) := by
  have hp0' : (Fintype.card F : ℝ)⁻¹ ≤ p₀ := by rw [hF]; norm_num; linarith
  have hpos_C₂' : 0 < (4 : ℝ) ^ Fintype.card ι * cosetErrorProb (C₂' : Set (ι → F)) p₀ :=
    mul_pos (by positivity) (cosetErrorProb_pos_of_zero_mem C₂'.zero_mem (by linarith) hp1)
  refine Real.logb_le_logb_of_le (by norm_num) hpos_C₂' ?_
  exact mul_le_mul_of_nonneg_left (cosetErrorProb_antitone hsub hp0') (by positivity)

/-- Adding one more mask symbol `i ∈ W.frozenIdx` to `W` reduces the Theorem 1 secrecy leakage
upper bound via the repaired four-coset formula
`\Fc_{\mathcal{C}_2'}(p₀) = (\Fc_{\mathcal{C}_2}(p₀) + 3 \Fc_{g - \mathcal{C}_2}(p₀)) / 4`
(`main.tex:392`). -/
theorem secrecyLeakage_bound_addMaskIndex_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (hF : Fintype.card F = 4) (W : WiretapPolarCode F ι)
    {i : ι} (hi : i ∈ W.frozenIdx) {p₀ : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p₀) (hp1 : p₀ ≤ 1) :
    Real.logb 2 ((4 : ℝ) ^ Fintype.card ι *
        cosetErrorProb ((W.addMaskIndex hi).codeC2 : Set (ι → F)) p₀) =
      Real.logb 2 ((4 : ℝ) ^ Fintype.card ι *
        ((cosetErrorProb (W.codeC2 : Set (ι → F)) p₀ +
          3 * cosetErrorProb (cosetShift (W.generator.row i) W.codeC2) p₀) / 4)) ∧
    Real.logb 2 ((4 : ℝ) ^ Fintype.card ι *
        cosetErrorProb ((W.addMaskIndex hi).codeC2 : Set (ι → F)) p₀) ≤
      Real.logb 2 ((4 : ℝ) ^ Fintype.card ι *
        cosetErrorProb (W.codeC2 : Set (ι → F)) p₀) := by
  have hcode := W.codeC2_addMaskIndex hi
  have hnot := W.row_notMem_codeC2_of_mem_frozenIdx hi
  refine ⟨?_, ?_⟩
  · rw [hcode, cosetErrorProb_sup_span_singleton_quaternary hF W.codeC2 hnot p₀]
  · exact secrecyLeakage_bound_antitone hF (hcode ▸ le_sup_left) hp0 hp1

/-! ### Formalization note counterexample (`main.tex:392`) -/

/-- **Counterexample to the binary-style two-coset average at `main.tex:392`**:
for any 4-element field `F`, the `(2, 1)` repetition code `C = span {(1, 1)} ≤ F^2` with added
row `g = (1, 0) ∉ C` and interior probability `p₀ = 1/2 ∈ (1/4, 1)` satisfies
`\Fc_{C'}(1/2) = 1/16 ≠ 5/72 = (\Fc_C(1/2) + \Fc_{g - C}(1/2)) / 2`, while the repaired
quaternary four-coset identity `\Fc_{C'}(1/2) = (\Fc_C(1/2) + 3 \Fc_{g - C}(1/2)) / 4` holds. -/
theorem counterexample_binary_average_formula_quaternary {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F = 4) :
    let C : LinearCode F (Fin 2) := Submodule.span F {fun _ : Fin 2 ↦ (1 : F)}
    let g : Fin 2 → F := ![1, 0]
    let C' : LinearCode F (Fin 2) := C ⊔ Submodule.span F {g}
    Module.finrank F C = 1 ∧ g ∉ C ∧
      cosetErrorProb (C' : Set (Fin 2 → F)) (1 / 2) ≠
        (cosetErrorProb (C : Set (Fin 2 → F)) (1 / 2) +
          cosetErrorProb (cosetShift g C) (1 / 2)) / 2 ∧
      cosetErrorProb (C' : Set (Fin 2 → F)) (1 / 2) =
        (cosetErrorProb (C : Set (Fin 2 → F)) (1 / 2) +
          3 * cosetErrorProb (cosetShift g C) (1 / 2)) / 4 := by
  classical
  let v₁ : Fin 2 → F := fun _ ↦ 1
  let C : LinearCode F (Fin 2) := Submodule.span F {v₁}
  let g : Fin 2 → F := ![1, 0]
  let C' : LinearCode F (Fin 2) := C ⊔ Submodule.span F {g}
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hfinrank : Module.finrank F C = 1 := finrank_span_singleton hv₁_ne
  have hg_not : g ∉ C := by
    intro hg
    rw [Submodule.mem_span_singleton] at hg
    obtain ⟨a, ha⟩ := hg
    have h0 : a = 1 := by simpa [v₁, g] using congrFun ha 0
    have h1 : a = 0 := by simpa [v₁, g] using congrFun ha 1
    exact one_ne_zero (h0.symm.trans h1)
  have hC'_top : C' = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : x = x 1 • v₁ + (x 0 - x 1) • g := by
      ext i
      fin_cases i <;> simp [v₁, g]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ (x 1) (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ (x 0 - x 1) (Submodule.subset_span rfl)))
  -- Compute `\Fc_{C'}(1/2) = 1/16`.
  have hFC' : cosetErrorProb (C' : Set (Fin 2 → F)) (1 / 2) = 1 / 16 := by
    rw [hC'_top, cosetErrorProb_eq_inv_card_mul_sum]
    have hfinset : ((⊤ : LinearCode F (Fin 2)) : Set (Fin 2 → F)).toFinite.toFinset =
        Finset.univ := by
      ext x; simp
    rw [hfinset, sum_channelErrorProb_eq_one, mul_one]
    have hcard : Nat.card ((⊤ : LinearCode F (Fin 2)) : Set (Fin 2 → F)) = 16 := by
      rw [show ((⊤ : LinearCode F (Fin 2)) : Set (Fin 2 → F)) = Set.univ from rfl,
        Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, hF,
        Fintype.card_fin]
      norm_num
    rw [hcard]
    norm_num
  -- Compute `\Fc_C(1/2) = 1/12`.
  have hFC : cosetErrorProb (C : Set (Fin 2 → F)) (1 / 2) = 1 / 12 := by
    rw [cosetErrorProb_quaternary hF]
    let eC : F ≃ C :=
      Equiv.ofBijective (fun a ↦ ⟨a • v₁, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩)
        ⟨fun a₁ a₂ h ↦ by
          have h0 := congrFun (congrArg Subtype.val h) 0
          simpa [v₁] using h0,
         fun ⟨x, hx⟩ ↦ by
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
          exact ⟨a, Subtype.ext ha⟩⟩
    have hcardC : Nat.card (C : Set (Fin 2 → F)) = 4 := by
      change Nat.card C = 4
      rw [← Nat.card_congr eC, Nat.card_eq_fintype_card, hF]
    let _ : Fintype C := Fintype.ofFinite C
    have hsumC : ∑ v ∈ (C : Set (Fin 2 → F)).toFinite.toFinset,
        ((1 : ℝ) / 2) ^ (Fintype.card (Fin 2) - hammingNorm v) *
          ((1 - (1 : ℝ) / 2) / 3) ^ hammingNorm v = 1 / 3 := by
      have hsubC : ∑ v ∈ (C : Set (Fin 2 → F)).toFinite.toFinset,
          ((1 : ℝ) / 2) ^ (Fintype.card (Fin 2) - hammingNorm v) *
            ((1 - (1 : ℝ) / 2) / 3) ^ hammingNorm v =
          ∑ c : C, ((1 : ℝ) / 2) ^ (Fintype.card (Fin 2) - hammingNorm c.1) *
            ((1 - (1 : ℝ) / 2) / 3) ^ hammingNorm c.1 :=
        Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _
      rw [hsubC, ← Equiv.sum_comp eC, Fintype.sum_eq_add_sum_compl 0]
      have h0 : hammingNorm (eC 0 : Fin 2 → F) = 0 := by
        change hammingNorm ((0 : F) • v₁) = 0
        simp
      have hnz : ∀ a ∈ ({0}ᶜ : Finset F), hammingNorm (eC a : Fin 2 → F) = 2 := by
        intro a ha
        have ha0 : a ≠ 0 := by simpa using ha
        change hammingNorm (a • v₁) = 2
        simp [hammingNorm, ha0, v₁]
      have hsum_compl : ∑ a ∈ ({0}ᶜ : Finset F),
          ((1 : ℝ) / 2) ^ (Fintype.card (Fin 2) - hammingNorm (eC a : Fin 2 → F)) *
            ((1 - (1 : ℝ) / 2) / 3) ^ hammingNorm (eC a : Fin 2 → F) = 1 / 12 := by
        rw [Finset.sum_congr rfl fun a ha ↦ by rw [hnz a ha], Finset.sum_const, nsmul_eq_mul,
          Finset.card_compl, Finset.card_singleton, hF, Fintype.card_fin]
        norm_num
      rw [h0, hsum_compl, Fintype.card_fin]
      norm_num
    rw [hcardC, hsumC]
    norm_num
  have hrep := cosetErrorProb_sup_span_singleton_quaternary hF C hg_not (1 / 2)
  have hFg : cosetErrorProb (cosetShift g C) (1 / 2) = 1 / 18 := by
    change cosetErrorProb (C' : Set (Fin 2 → F)) (1 / 2) = _ at hrep
    rw [hFC', hFC] at hrep
    linarith
  refine ⟨hfinrank, hg_not, ?_, hrep⟩
  rw [hFC', hFC, hFg]
  norm_num

/-! ### Intended-domain joint non-vacuity witness over `GF(4) = GaloisField 2 2` -/

/-- **Intended-domain joint non-vacuity witness**: there exists a concrete 4-element Galois field
`F = GF(4)`, a nontrivial length-4 wiretap polar code `W` (with the `4 × 4` Arikan polar transform
generator matrix, `r = 1` mask symbol, `s = 1` secret-seed symbol, and `f = 2` frozen symbols),
and a biased symmetric quaternary PUF distribution `p` (`p₀ = 1/2 ∈ (1/4, 1)`,
`p₁ = p₂ = p₃ = 1/6`), jointly satisfying all hypotheses of `theorem_secrecyLeakage_bound`,
`lemma_equal1`, `lemma_l3`, `lemma_l4`, `cosetErrorProb_div_le_klove_quaternary`,
`secrecyLeakage_bound_addMaskIndex_le`, and `counterexample_binary_average_formula_quaternary`. -/
theorem nonvacuity_wiretapPolarCode_gf4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (W : WiretapPolarCode F (Fin 4)) (p : PMF F),
      Fintype.card F = 4 ∧
      W.maskIdx.card = 1 ∧
      W.secretIdx.card = 1 ∧
      W.frozenIdx.card = 2 ∧
      (∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / 3) ∧
      (1 : ℝ) / 4 < (p 0).toReal ∧
      (p 0).toReal < 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  -- Length-4 Arikan polar transform matrix `[[1,0,0,0],[1,1,0,0],[1,0,1,0],[1,1,1,1]]`.
  let G : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of fun i j ↦ if j.1 = 0 ∨ j = i ∨ i.1 = 3 then 1 else 0
  have hlower : G.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : j ≠ i := ne_of_gt hlt
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact Fin.not_lt_zero i hlt
    have hi3 : i.1 ≠ 3 := by omega
    simp [G, hj0, hne, hi3]
  have hdet : G.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular G hlower]
    exact Finset.prod_eq_one fun i _ ↦ by simp [G]
  have hli : LinearIndependent F G.row := by
    have hunit : IsUnit G.det := by rw [hdet]; exact isUnit_one
    have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hunit
    obtain ⟨u, hu⟩ := hG_unit
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvm : c ᵥ* G = 0 := by
      ext j
      have hj := congrFun hc j
      simpa only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, Pi.zero_apply] using hj
    have hc0 : c = 0 := by
      have h1 := congrArg (· ᵥ* (↑u⁻¹ : Matrix (Fin 4) (Fin 4) F)) hvm
      rw [Matrix.vecMul_vecMul, ← hu, Units.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
      exact h1
    intro i
    exact congrFun hc0 i
  let W : WiretapPolarCode F (Fin 4) :=
    { generator := G
      row_linearIndependent := hli
      maskIdx := {3}
      secretIdx := {1}
      disjoint_mask_secret := by decide }
  let p : PMF F := PMF.ofFintype (fun a ↦ ENNReal.ofReal (if a = 0 then (1 : ℝ) / 2 else 1 / 6)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by split_ifs <;> norm_num),
      Fintype.sum_eq_add_sum_compl 0]
    simp only [↓reduceIte]
    have hcompl : ∑ a ∈ ({0}ᶜ : Finset F), (if a = 0 then (1 : ℝ) / 2 else 1 / 6) = 1 / 2 := by
      rw [Finset.sum_congr rfl fun a ha ↦ ite_eq_right (by simpa using ha), Finset.sum_const,
        nsmul_eq_mul, Finset.card_compl, Finset.card_singleton, hF]
      norm_num
    rw [hcompl]
    norm_num)
  have hp0_val : (p 0).toReal = 1 / 2 := by
    simp [p]
  have hsym : ∀ a : F, a ≠ 0 → (p a).toReal = (1 - (p 0).toReal) / 3 := by
    intro a ha
    rw [hp0_val]
    simp [p, ha]
    norm_num
  have hmask : W.maskIdx.card = 1 := Finset.card_singleton 3
  have hsec : W.secretIdx.card = 1 := Finset.card_singleton 1
  have hfrozen : W.frozenIdx.card = 2 := by
    rw [W.frozenIdx_eq]
    change (({3} ∪ {1} : Finset (Fin 4))ᶜ).card = 2
    decide
  refine ⟨F, inferInstance, inferInstance, inferInstance, W, p, hF, hmask, hsec,
    hfrozen, hsym, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2102_10433
