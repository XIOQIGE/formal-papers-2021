module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Bonisoli
public import Papers.arxiv_2112_04989.AssociatedHamming

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Parameters of Constant Rank-Profile Sum-Rank Codes

Formalization of Section 5.2 (`sec:extendHamm`, Subsection "Parameters of constant rank-profile
codes") of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of one-weight
codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean axioms.

## Main declarations

* `isEquidistantCode_associatedHammingCode_of_isConstantRankProfile`
  (Proposition 5.6 / `prop:constant_rank_profile_simplex`).
* `constantRankProfile_dvd_and_pos`, `constantRankProfile_weight_identity`
  (Corollary 5.7 / `cor:parameters`, proved via Bonisoli's classification of equidistant
  Hamming-metric linear codes).
* `constantRankProfile_example_three_two_two` (Example 5.8 / `exa:constantrankprofile`).

## Source correspondence

* `main.tex` (Section 5.2:
  Proposition `prop:constant_rank_profile_simplex`, Corollary `cor:parameters`,
  and Example `exa:constantrankprofile`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix
open scoped LinearAlgebra.Projectivization

section ConstantRankProfile

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- **Proposition 5.6 (`prop:constant_rank_profile_simplex`)**: if $C$ is a nondegenerate
$[(n_0, \dots, n_0), k]_{E/F}$ code with constant rank-profile $\mathbf{r}$, then any associated
Hamming-metric code $C^{\mathrm{H}}$ is an equidistant (constant-weight) Hamming code of weight
$\sum_{i=1}^t (|F|^{n_0} - |F|^{n_0 - r_i}) / (|F| - 1)$. -/
theorem isEquidistantCode_associatedHammingCode_of_isConstantRankProfile [DecidableEq E]
    {t n₀ : ℕ} {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n₀))}
    (hnd : IsVecSumRankNondegenerate F C)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r)
    {ι : Type*} [Fintype ι] {CH : TauCeti.LinearCode E ι}
    (hCH : IsAssociatedHammingCode F C CH) :
    TauCeti.IsEquidistantCode CH
      (∑ i : Fin t, (Fintype.card F ^ n₀ - Fintype.card F ^ (n₀ - r i)) /
        (Fintype.card F - 1)) := by
  classical
  obtain ⟨G, hG, hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  set M := extPointMultiset F E (systemOfGeneratorMatrix F G)
  have _ : Fintype (ℙ E (Fin (Module.finrank E C) → E)) := Fintype.ofFinite _
  have hinjG := vecMulLinear_injective_of_isGeneratorMatrix rfl hG
  refine TauCeti.IsEquidistantCode.of_isMonomialEquivalent ?_ hmon
  rw [TauCeti.isEquidistantCode_iff]
  intro w hw hw0
  obtain ⟨v, rfl⟩ := (TauCeti.PointMultiset.mem_toLinearCode M).mp hw
  have hv0 : v ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
  let c : VecSumRank E (fun _ : Fin t ↦ n₀) := vecFlatEquiv.symm (v ᵥ* blockMatrix G)
  have hcC : c ∈ C := by
    rw [← mem_flatCode_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    exact Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩
  have hc0 : c ≠ 0 := fun h0 ↦ hv0 <| hinjG <| by
    have h1 := congrArg vecFlatEquiv h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    simpa [Matrix.vecMulLinear_apply] using h1
  have hwt := hammingNorm_vecMul_extGeneratorMatrix_eq_rankList (F := F) hnd G hG v
  rw [vecMul_extGeneratorMatrix] at hwt
  rw [hwt]
  have hprof : vecRankList F c ∘ Tuple.sortDesc (vecRankList F c) = r := by
    rw [← vecRankProfile_def]; exact (isConstantRankProfile_def C r).mp hr c hcC hc0
  rw [← hprof]
  exact (Fintype.sum_equiv (Tuple.sortDesc (vecRankList F c))
    (fun i ↦ (Fintype.card F ^ n₀ -
      Fintype.card F ^ (n₀ - vecRankList F c (Tuple.sortDesc (vecRankList F c) i))) /
        (Fintype.card F - 1))
    (fun i ↦ (Fintype.card F ^ n₀ - Fintype.card F ^ (n₀ - vecRankList F c i)) /
      (Fintype.card F - 1))
    (fun _ ↦ rfl)).symm

omit [Field F] [Fintype F] [Finite E] [Algebra F E] in
private theorem replicatedSimplex_zero_eq_zero_of_fullLength
    {V ι : Type*} [AddCommGroup V] [Module E V]
    {C : TauCeti.LinearCode E ι} (hfull : ∀ j : ι, ∃ c ∈ C, c j ≠ 0)
    {l z : ℕ} (hmon : TauCeti.IsMonomialEquivalent C (TauCeti.replicatedSimplexCode E V l z)) :
    z = 0 := by
  by_contra hz
  obtain ⟨u, e, hmap⟩ := TauCeti.isMonomialEquivalent_iff.mp hmon
  let k₀ : Fin z := ⟨0, Nat.pos_of_ne_zero hz⟩
  obtain ⟨c, hcC, hcj⟩ := hfull (e.symm (Sum.inr k₀))
  have hmem : TauCeti.monomialEquiv u e c ∈ TauCeti.replicatedSimplexCode E V l z :=
    hmap ▸ Submodule.mem_map_of_mem hcC
  obtain ⟨φ, hφ⟩ := (TauCeti.mem_replicatedSimplexCode E V).mp hmem
  have h0 : TauCeti.monomialEquiv u e c (Sum.inr k₀) = 0 := by
    rw [← hφ, TauCeti.replicatedSimplexEvalLinearMap_apply_inr]
  rw [TauCeti.monomialEquiv_apply] at h0
  exact hcj ((mul_eq_zero.mp h0).resolve_left (u _).ne_zero)

private theorem bonisoli_parameters_for_constantRankProfile {t n₀ k : ℕ}
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n₀))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r) :
    ∃ l ≥ 1,
      t * Projectivization.qSum (Fintype.card F) n₀ =
        l * Projectivization.qSum (Nat.card E) k ∧
      ∑ i : Fin t, (Fintype.card F ^ n₀ - Fintype.card F ^ (n₀ - r i)) /
          (Fintype.card F - 1) =
        l * Nat.card E ^ (k - 1) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  subst hk
  let G := chooseBlockGenMatrix (C := C) rfl
  have hG := chooseBlockGenMatrix_spec (C := C) rfl
  set M := extPointMultiset F E (systemOfGeneratorMatrix F G)
  have _ : Fintype (ℙ E (Fin (Module.finrank E C) → E)) := Fintype.ofFinite _
  have hsys := isSumRankSystem_systemOfGeneratorMatrix hnd rfl hk1 G hG
  have hspan : M.IsSpanning := (extPointMultiset_isSpanning hsys).1
  have hfinM : Module.finrank E M.toLinearCode = Module.finrank E C :=
    M.finrank_toLinearCode hspan
  set w := ∑ i : Fin t,
    (Fintype.card F ^ n₀ - Fintype.card F ^ (n₀ - r i)) / (Fintype.card F - 1)
  have heq_w : TauCeti.IsEquidistantCode M.toLinearCode w :=
    isEquidistantCode_associatedHammingCode_of_isConstantRankProfile hnd hr
      (isAssociatedHammingCode_toLinearCode G hG)
  have hw_ne : w ≠ 0 := by
    have hMne : M.toLinearCode ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinM; omega
    obtain ⟨c, hc, hc0⟩ := M.toLinearCode.ne_bot_iff.mp hMne
    rw [← (TauCeti.isEquidistantCode_iff.mp heq_w) c hc hc0]
    exact (hammingNorm_pos_iff.mpr hc0).ne'
  obtain ⟨l, hl1, z, hw_eq, hmon⟩ :=
    heq_w.exists_isMonomialEquivalent_replicatedSimplexCode (by rw [hfinM]; exact hk1) hw_ne
  rw [hfinM] at hw_eq hmon
  have hz0 : z = 0 :=
    replicatedSimplex_zero_eq_zero_of_fullLength (M.exists_apply_ne_zero_of_coord) hmon
  subst hz0
  obtain ⟨_, e, _⟩ := TauCeti.isMonomialEquivalent_iff.mp hmon
  have hcard_eq : M.card = l * Projectivization.qSum (Nat.card E) (Module.finrank E C) := by
    have h1 := Fintype.card_congr e
    rw [M.card_coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      add_zero, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank E (Fin (Module.finrank E C) → E) (Module.finrank_fin_fun E),
      mul_comm] at h1
    exact h1
  have hMcard : M.card = t * Projectivization.qSum (Fintype.card F) n₀ := by
    have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
      (F := F) C).mp hnd G hG
    rw [card_extPointMultiset]
    have hconst : ∀ i : Fin t,
        (Fintype.card F ^ Module.finrank F (systemOfGeneratorMatrix F G i) - 1) /
          (Fintype.card F - 1) = Projectivization.qSum (Fintype.card F) n₀ := fun i ↦ by
      rw [systemOfGeneratorMatrix_apply, finrank_genBlockSubspace_eq (hli i),
        pow_sub_one_div_eq_qSum Fintype.one_lt_card]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card] at hw_eq
  exact ⟨l, hl1, hMcard.symm.trans hcard_eq, hw_eq⟩

private theorem natCard_extension_eq_pow :
    Nat.card E = Fintype.card F ^ Module.finrank F E := by
  rw [← Nat.card_eq_fintype_card]
  exact Module.natCard_eq_pow_finrank (K := F) (V := E)

private theorem bonisoli_length_product {t n₀ k l : ℕ}
    (hlen : t * Projectivization.qSum (Fintype.card F) n₀ =
      l * Projectivization.qSum (Nat.card E) k) :
    let q := Fintype.card F
    let m := Module.finrank F E
    ((q - 1) * (q ^ (k * m) - 1)) * l = t * (q ^ n₀ - 1) * (q ^ m - 1) := by
  dsimp only
  set q := Fintype.card F
  set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hE : Nat.card E = q ^ m := natCard_extension_eq_pow (F := F) (E := E)
  have hqE : (q ^ m - 1) * Projectivization.qSum (q ^ m) k = q ^ (k * m) - 1 := by
    have h1 := Projectivization.mul_sub_one_qSum (q ^ m) k (Nat.one_le_pow m q (by omega))
    rwa [← pow_mul, mul_comm m k] at h1
  have hqF : (q - 1) * Projectivization.qSum q n₀ = q ^ n₀ - 1 :=
    Projectivization.mul_sub_one_qSum q n₀ (by omega)
  rw [← hqE, ← hqF, ← hE]
  calc ((q - 1) * ((Nat.card E - 1) * Projectivization.qSum (Nat.card E) k)) * l
      = (q - 1) * (Nat.card E - 1) * (l * Projectivization.qSum (Nat.card E) k) := by ring
    _ = (q - 1) * (Nat.card E - 1) * (t * Projectivization.qSum q n₀) := by rw [← hlen]
    _ = t * ((q - 1) * Projectivization.qSum q n₀) * (Nat.card E - 1) := by ring

/-- **Corollary 5.7(1) (`cor:parameters`)**: for a nondegenerate constant rank-profile
$[(n_0, \dots, n_0), k]_{E/F}$ code with $k \ge 1$, letting $q = |F|$ and $m = [E : F]$,
$(q - 1)(q^{km} - 1)$ divides $t(q^{n_0} - 1)(q^m - 1)$ and the quotient $\ell$ is a positive
integer. -/
theorem constantRankProfile_dvd_and_pos {t n₀ k : ℕ}
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n₀))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r) :
    let q := Fintype.card F
    let m := Module.finrank F E
    (q - 1) * (q ^ (k * m) - 1) ∣ t * (q ^ n₀ - 1) * (q ^ m - 1) ∧
      1 ≤ (t * (q ^ n₀ - 1) * (q ^ m - 1)) / ((q - 1) * (q ^ (k * m) - 1)) := by
  dsimp only
  set q := Fintype.card F
  set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨l, hl1, hlen, _⟩ := bonisoli_parameters_for_constantRankProfile hnd hk hk1 hr
  have hprod := bonisoli_length_product (F := F) (E := E) hlen
  dsimp only at hprod
  have _ : Module.Finite F E := Module.Finite.of_finite
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hden_pos : 0 < (q - 1) * (q ^ (k * m) - 1) := by
    have hkm : 1 ≤ k * m := Nat.mul_pos hk1 hm_pos
    have hpow : 2 ≤ q ^ (k * m) := le_trans hq (Nat.le_self_pow (by omega) q)
    exact Nat.mul_pos (by omega) (by omega)
  refine ⟨⟨l, hprod.symm⟩, ?_⟩
  rw [← hprod, Nat.mul_div_right l hden_pos]
  exact hl1

/-- **Corollary 5.7(2) (`cor:parameters`)**: for a nondegenerate constant rank-profile
$[(n_0, \dots, n_0), k]_{E/F}$ code with $k \ge 1$ and constant rank-profile $\mathbf{r}$,
letting $q = |F|$ and $m = [E : F]$,
$t q^{m(k - 1)} (q^{n_0} - 1)(q^m - 1) = (q^{km} - 1)(t q^{n_0} - \sum_{i=1}^t q^{n_0 - r_i})$. -/
theorem constantRankProfile_weight_identity {t n₀ k : ℕ}
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ n₀))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r) :
    let q := Fintype.card F
    let m := Module.finrank F E
    t * q ^ (m * (k - 1)) * (q ^ n₀ - 1) * (q ^ m - 1) =
      (q ^ (k * m) - 1) * (t * q ^ n₀ - ∑ i : Fin t, q ^ (n₀ - r i)) := by
  dsimp only
  set q := Fintype.card F
  set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hE : Nat.card E = q ^ m := natCard_extension_eq_pow (F := F) (E := E)
  obtain ⟨l, _, hlen, hwt⟩ := bonisoli_parameters_for_constantRankProfile hnd hk hk1 hr
  have hprod := bonisoli_length_product (F := F) (E := E) hlen
  dsimp only at hprod
  have hsum_wt : (q - 1) * (l * q ^ (m * (k - 1))) =
      t * q ^ n₀ - ∑ i : Fin t, q ^ (n₀ - r i) := by
    have hpowE : Nat.card E ^ (k - 1) = q ^ (m * (k - 1)) := by rw [hE, ← pow_mul]
    rw [← hpowE, ← hwt, Finset.mul_sum]
    have hterm : ∑ i : Fin t, (q - 1) * ((q ^ n₀ - q ^ (n₀ - r i)) / (q - 1)) =
        ∑ i : Fin t, (q ^ n₀ - q ^ (n₀ - r i)) :=
      Finset.sum_congr rfl fun i _ ↦
        Nat.mul_div_cancel' (sub_one_dvd_pow_sub_pow hq (Nat.sub_le _ _))
    rw [hterm]
    have hadd_sum : (∑ i : Fin t, (q ^ n₀ - q ^ (n₀ - r i))) +
        ∑ i : Fin t, q ^ (n₀ - r i) = t * q ^ n₀ := by
      rw [← Finset.sum_add_distrib]
      have hterm2 : ∀ i : Fin t, (q ^ n₀ - q ^ (n₀ - r i)) + q ^ (n₀ - r i) = q ^ n₀ := fun i ↦
        Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
      simp_rw [hterm2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  calc t * q ^ (m * (k - 1)) * (q ^ n₀ - 1) * (q ^ m - 1)
      = (t * (q ^ n₀ - 1) * (q ^ m - 1)) * q ^ (m * (k - 1)) := by ring
    _ = ((q - 1) * (q ^ (k * m) - 1) * l) * q ^ (m * (k - 1)) := by rw [← hprod]
    _ = (q ^ (k * m) - 1) * ((q - 1) * (l * q ^ (m * (k - 1)))) := by ring
    _ = (q ^ (k * m) - 1) * (t * q ^ n₀ - ∑ i : Fin t, q ^ (n₀ - r i)) := by rw [hsum_wt]

private theorem example_three_two_two_div_and_sum {q t : ℕ} (hq : 2 ≤ q) (r : Fin t → ℕ)
    (hdvd : (q - 1) * (q ^ (2 * 2) - 1) ∣ t * (q ^ 3 - 1) * (q ^ 2 - 1))
    (hpos : 1 ≤ t * (q ^ 3 - 1) * (q ^ 2 - 1) / ((q - 1) * (q ^ (2 * 2) - 1)))
    (hid : t * q ^ (2 * (2 - 1)) * (q ^ 3 - 1) * (q ^ 2 - 1) =
      (q ^ (2 * 2) - 1) * (t * q ^ 3 - ∑ i : Fin t, q ^ (3 - r i))) :
    ∃ t' : ℕ, 1 ≤ t' ∧ t = (q ^ 2 + 1) * t' ∧
      ∑ i : Fin t, q ^ (3 - r i) = t' * (q ^ 3 + q ^ 2) := by
  have hq4 : q ^ (2 * 2) - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by
    zify [Nat.one_le_pow 2 q (by omega), Nat.one_le_pow (2 * 2) q (by omega)]; ring
  have hq3 : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]; ring
  have hq2_pos : 0 < q ^ 2 - 1 := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  rw [hq4, hq3] at hdvd hpos
  have hdvd' : q ^ 2 + 1 ∣ t * (q ^ 2 + q + 1) := by
    rw [show (q - 1) * ((q ^ 2 - 1) * (q ^ 2 + 1)) = ((q - 1) * (q ^ 2 - 1)) * (q ^ 2 + 1) by ring,
      show t * ((q - 1) * (q ^ 2 + q + 1)) * (q ^ 2 - 1) =
        ((q - 1) * (q ^ 2 - 1)) * (t * (q ^ 2 + q + 1)) by ring] at hdvd
    exact (mul_dvd_mul_iff_left (Nat.mul_pos (by omega) hq2_pos).ne').mp hdvd
  have hcop : Nat.Coprime (q ^ 2 + 1) (q ^ 2 + q + 1) := by
    rw [show q ^ 2 + q + 1 = q + (q ^ 2 + 1) by ring, Nat.coprime_add_self_right,
      show q ^ 2 + 1 = 1 + q * q by ring]
    exact (Nat.coprime_add_mul_right_left 1 q q).mpr (Nat.coprime_one_left q)
  obtain ⟨t', ht'⟩ := hcop.dvd_of_dvd_mul_right hdvd'
  have ht'_pos : 1 ≤ t' := by
    by_contra h0
    have ht0 : t = 0 := by rw [ht', show t' = 0 by omega, mul_zero]
    rw [ht0, zero_mul, zero_mul, Nat.zero_div] at hpos; omega
  set S_pow := ∑ i : Fin t, q ^ (3 - r i)
  refine ⟨t', ht'_pos, ht', ?_⟩
  have hid' : (q ^ 2 + 1) * ((q ^ 2 - 1) * (t' * q ^ 2 * (q ^ 3 - 1))) =
      (q ^ 2 + 1) * ((q ^ 2 - 1) * ((q ^ 2 + 1) * t' * q ^ 3 - S_pow)) := by
    have h1 : (q ^ 2 + 1) * t' * q ^ (2 * (2 - 1)) * (q ^ 3 - 1) * (q ^ 2 - 1) =
        (q ^ 2 - 1) * (q ^ 2 + 1) * ((q ^ 2 + 1) * t' * q ^ 3 - S_pow) := by
      rw [← hq4, ← ht']; exact hid
    calc (q ^ 2 + 1) * ((q ^ 2 - 1) * (t' * q ^ 2 * (q ^ 3 - 1)))
        = (q ^ 2 + 1) * t' * q ^ (2 * (2 - 1)) * (q ^ 3 - 1) * (q ^ 2 - 1) := by ring
      _ = (q ^ 2 - 1) * (q ^ 2 + 1) * ((q ^ 2 + 1) * t' * q ^ 3 - S_pow) := h1
      _ = (q ^ 2 + 1) * ((q ^ 2 - 1) * ((q ^ 2 + 1) * t' * q ^ 3 - S_pow)) := by ring
  have hsub_eq : (q ^ 2 + 1) * t' * q ^ 3 - S_pow = t' * q ^ 2 * (q ^ 3 - 1) :=
    Nat.eq_of_mul_eq_mul_left hq2_pos
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q ^ 2 + 1) hid').symm
  have hsum_le : S_pow ≤ (q ^ 2 + 1) * t' * q ^ 3 := by
    calc S_pow ≤ ∑ _i : Fin t, q ^ 3 :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ = (q ^ 2 + 1) * t' * q ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ht']
  zify [hsum_le, Nat.one_le_pow 3 q (by omega)] at hsub_eq ⊢
  linarith

omit [Fintype F] in
private theorem example_three_two_two_rank_vals {t : ℕ}
    (hm : Module.finrank F E = 2)
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ 3))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = 2)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r) :
    Antitone r ∧ ∀ j : Fin t, r j = 1 ∨ r j = 2 := by
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨c₀, hc₀C, hc₀0⟩ := C.ne_bot_iff.mp hCne
  have hr_eq_c₀ : vecRankProfile F c₀ = r := (isConstantRankProfile_def C r).mp hr c₀ hc₀C hc₀0
  refine ⟨hr_eq_c₀ ▸ antitone_vecRankProfile c₀, fun j ↦ ?_⟩
  have _ : Module.Finite F E := Module.Finite.of_finite
  let G := chooseBlockGenMatrix (C := C) hk
  have hG := chooseBlockGenMatrix_spec (C := C) hk
  have hc₀_gen : vecFlatEquiv c₀ ∈ (blockMatrix G).generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    exact mem_flatCode_iff.mpr (by simpa using hc₀C)
  obtain ⟨v₀, hv₀⟩ := Matrix.mem_generatedBy_iff.mp hc₀_gen
  have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hc₀0 <| vecFlatEquiv.injective <| by
    rw [map_zero, ← hv₀, h0, Matrix.zero_vecMul]
  let i₀ : Fin t := Tuple.sortDesc (vecRankList F c₀) j
  have hrj_eq : r j = vecRank F (c₀ i₀) := by rw [← hr_eq_c₀, vecRankProfile_def]; rfl
  have hblk : c₀ i₀ = v₀ ᵥ* G i₀ := by
    have h1 := congrArg vecFlatEquiv.symm hv₀
    rw [LinearEquiv.symm_apply_apply] at h1; rw [← h1]
    exact funext fun s ↦ by simp [vecMul, dotProduct]
  have hle2 : r j ≤ 2 := by rw [hrj_eq, ← hm]; exact vecRank_le_finrank (F := F) (c₀ i₀)
  have hdim_sum := vecRank_add_finrank_genBlockSubspace_inf_orthHyperplane hnd G hG v₀ i₀
  have hH_dimE : Module.finrank E (TauCeti.orthHyperplane v₀) = 1 := by
    have := TauCeti.finrank_orthHyperplane_add_one hv₀0; omega
  have hH_dimF : Module.finrank F ↥((TauCeti.orthHyperplane v₀).restrictScalars F) = 2 := by
    have hmul := Module.finrank_mul_finrank F E (TauCeti.orthHyperplane v₀)
    rw [hm, hH_dimE] at hmul; exact hmul.symm
  have hinter_le : Module.finrank F ↥(genBlockSubspace F (G i₀) ⊓
      (TauCeti.orthHyperplane v₀).restrictScalars F) ≤ 2 :=
    (Submodule.finrank_mono inf_le_right).trans_eq hH_dimF
  have hge1 : 1 ≤ r j := by rw [hrj_eq, hblk]; omega
  omega

private theorem example_three_two_two_counts_and_profile {q t t' : ℕ} (hq : 2 ≤ q)
    (ht' : t = (q ^ 2 + 1) * t') {r : Fin t → ℕ} (hr_anti : Antitone r)
    (hr_vals : ∀ j : Fin t, r j = 1 ∨ r j = 2)
    (hsum_pow : ∑ i : Fin t, q ^ (3 - r i) = t' * (q ^ 3 + q ^ 2)) :
    (Finset.univ.filter fun j : Fin t ↦ r j = 2).card = t' * q ^ 2 ∧
      (Finset.univ.filter fun j : Fin t ↦ r j = 1).card = t' ∧
      (∀ j : Fin t, r j = if j.1 < t' * q ^ 2 then 2 else 1) := by
  classical
  set S₁ := Finset.univ.filter fun j : Fin t ↦ r j = 1
  set S₂ := Finset.univ.filter fun j : Fin t ↦ r j = 2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hr_vals j
  have hcard' : S₁.card + S₂.card = (q ^ 2 + 1) * t' := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin, ht']
  have hpow_split : S₁.card * q ^ 2 + S₂.card * q = t' * (q ^ 3 + q ^ 2) := by
    have h1 : ∑ i ∈ S₁ ∪ S₂, q ^ (3 - r i) = t' * (q ^ 3 + q ^ 2) := by rw [hunion]; exact hsum_pow
    rw [Finset.sum_union hdisj] at h1
    have hS1 : ∑ i ∈ S₁, q ^ (3 - r i) = S₁.card * q ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ show q ^ (3 - r i) = q ^ 2 by
        rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, smul_eq_mul]
    have hS2 : ∑ i ∈ S₂, q ^ (3 - r i) = S₂.card * q := by
      rw [Finset.sum_congr rfl fun i hi ↦ show q ^ (3 - r i) = q by
        rw [(Finset.mem_filter.mp hi).2]; simp, Finset.sum_const, smul_eq_mul]
    rw [hS1, hS2] at h1; exact h1
  have h2 : S₁.card * q + S₂.card = t' * (q ^ 2 + q) :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by
      calc (S₁.card * q + S₂.card) * q = S₁.card * q ^ 2 + S₂.card * q := by ring
        _ = t' * (q ^ 3 + q ^ 2) := hpow_split
        _ = t' * (q ^ 2 + q) * q := by ring)
  have hS1_eq : S₁.card = t' := by
    have h3 : (q - 1) * S₁.card = (q - 1) * t' := by
      zify [show 1 ≤ q by omega] at h2 hcard' ⊢; nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) h3
  have hS2_eq : S₂.card = t' * q ^ 2 := by rw [hS1_eq] at hcard'; nlinarith
  refine ⟨hS2_eq, hS1_eq, fun j ↦ ?_⟩
  by_cases hj : j.1 < t' * q ^ 2
  · simp only [hj, ↓reduceIte]
    by_contra hne2
    have hrj1 : r j = 1 := (hr_vals j).resolve_right hne2
    have hsub : S₂ ⊆ Finset.univ.filter fun i : Fin t ↦ i.1 < j.1 := by
      intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      have := hr_anti (Fin.le_iff_val_le_val.mpr (by omega : j.1 ≤ i.1)); omega
    have hcard_lt : (Finset.univ.filter fun i : Fin t ↦ i.1 < j.1).card ≤ j.1 := by
      calc (Finset.univ.filter fun i : Fin t ↦ i.1 < j.1).card
          = ((Finset.univ.filter fun i : Fin t ↦ i.1 < j.1).image Fin.val).card :=
            (Finset.card_image_of_injOn fun _ _ _ _ h ↦ Fin.ext h).symm
        _ ≤ (Finset.range j.1).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = j.1 := Finset.card_range j.1
    have := (Finset.card_le_card hsub).trans hcard_lt; omega
  · simp only [hj, ↓reduceIte]
    by_contra hne1
    have hrj2 : r j = 2 := (hr_vals j).resolve_left hne1
    have hsup : Finset.univ.filter (fun i : Fin t ↦ i.1 ≤ j.1) ⊆ S₂ := by
      intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
      have := hr_anti (Fin.le_iff_val_le_val.mpr hi.2); rcases hr_vals i with h1 | h2 <;> omega
    have hcard_ge : j.1 + 1 ≤ (Finset.univ.filter fun i : Fin t ↦ i.1 ≤ j.1).card := by
      have himg : Finset.range (j.1 + 1) ⊆
          (Finset.univ.filter fun i : Fin t ↦ i.1 ≤ j.1).image Fin.val := fun x hx ↦ by
        have hxle : x ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        exact Finset.mem_image.mpr
          ⟨⟨x, lt_of_le_of_lt hxle j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxle⟩, rfl⟩
      calc j.1 + 1 = (Finset.range (j.1 + 1)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.univ.filter fun i : Fin t ↦ i.1 ≤ j.1).image Fin.val).card :=
          Finset.card_le_card himg
        _ ≤ (Finset.univ.filter fun i : Fin t ↦ i.1 ≤ j.1).card := Finset.card_image_le
    have := hcard_ge.trans (Finset.card_le_card hsup); omega

/-- **Example 5.8 (`exa:constantrankprofile`)**: for $n_0 = 3$, $k = 2$, and $[E : F] = 2$,
any nondegenerate $[(3, \dots, 3), 2]_{q^2/q}$ code with constant rank-profile $\mathbf{r}$
satisfies $t = (q^2 + 1) t'$ for some $t' \ge 1$, has $t' q^2$ entries of $\mathbf{r}$ equal to $2$
and $t'$ entries equal to $1$, and hence (since $\mathbf{r}$ is non-increasing) equals $2$ on the
first $t' q^2$ indices and $1$ on the remaining $t'$ indices. -/
theorem constantRankProfile_example_three_two_two {t : ℕ}
    (hm : Module.finrank F E = 2)
    {C : Submodule E (VecSumRank E (fun _ : Fin t ↦ 3))}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = 2)
    {r : Fin t → ℕ} (hr : IsConstantRankProfile F C r) :
    let q := Fintype.card F
    ∃ t' : ℕ, 1 ≤ t' ∧ t = (q ^ 2 + 1) * t' ∧
      (Finset.univ.filter fun j : Fin t ↦ r j = 2).card = t' * q ^ 2 ∧
      (Finset.univ.filter fun j : Fin t ↦ r j = 1).card = t' ∧
      (∀ j : Fin t, r j = if j.1 < t' * q ^ 2 then 2 else 1) := by
  dsimp only
  obtain ⟨hdvd, hpos⟩ :=
    constantRankProfile_dvd_and_pos (F := F) (E := E) hnd hk (by omega) hr
  have hid := constantRankProfile_weight_identity (F := F) (E := E) hnd hk (by omega) hr
  dsimp only at hdvd hpos hid
  rw [hm] at hdvd hpos hid
  obtain ⟨t', ht'_pos, ht', hsum_pow⟩ :=
    example_three_two_two_div_and_sum Fintype.one_lt_card r hdvd hpos hid
  obtain ⟨hr_anti, hr_vals⟩ := example_three_two_two_rank_vals hm hnd hk hr
  obtain ⟨hS2, hS1, hprof⟩ :=
    example_three_two_two_counts_and_profile Fintype.one_lt_card ht' hr_anti hr_vals hsum_pow
  exact ⟨t', ht'_pos, ht', hS2, hS1, hprof⟩

end ConstantRankProfile

end Papers.arxiv_2112_04989
