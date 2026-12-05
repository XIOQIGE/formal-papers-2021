module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.CoordChain

/-!
# Modified Matching, Magnetization Discrepancy, and Single-Site Coupling Steps

Formalizes the modified matching construction, magnetization discrepancy functionals, and
single-site coupled transition steps from Section 4 of Heejune Kim, *Cutoff phenomenon of the
Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`).

## Main declarations

- **Modified matching and discrepancy**:
  `IsModifiedMatching`, `isModifiedMatching_iff_forall_or`, `modifiedMatching`,
  `isModifiedMatching_modifiedMatching`, `magDiffY`, `weightedMagDiffY`,
  `card_disagree_eq_natAbs_of_isModifiedMatching`, `weightedMagDiffY_eq_zero_iff`,
  `weightedMagDiffY_le_totalVertices`.
- **Single-site coupling primitives**:
  `fourOutcomeStep`, `fourOutcomeStep_symm`, `fourOutcomeStep_nonneg`, `sum_fourOutcomeStep_snd`,
  `sum_fourOutcomeStep_fst`, `sum_fourOutcomeStep_mul`, `fourOutcomeStep_self_ge`,
  `exists_update_of_fourOutcomeStep_ne_zero`, `glauberMatrix_eq_sum_siteUpdate`,
  `posSpinCount_update_real`, `modMonotoneSiteStep`, `modMonotoneSiteStep_eq_four`,
  `sum_modMonotoneSiteStep_snd`, `sum_modMonotoneSiteStep_fst`, `indepSiteStep`,
  `indepSiteStep_eq_four`, `sum_indepSiteStep_snd`, `sum_indepSiteStep_fst`.

## Source correspondence

`main.tex` (`arXiv:2102.05279`), Section `\label{section4}`:
Definitions (Modified matching; Modified monotone update), magnetization discrepancy $Y_i$ and
$Y_{\mathrm{tot}}$, and single-site heat-bath transition decompositions.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Modified matching and magnetization discrepancy -/

section ModifiedMatching

/-- Blockwise vertex permutation `f` matching every `+1` spin of the smaller-magnetization
configuration on each part `i` to a `+1` spin of the larger-magnetization configuration. -/
def IsModifiedMatching {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) : Prop :=
  ∀ i : Fin m,
    (posSpinCount sizes σ' i ≤ posSpinCount sizes σ i →
      ∀ v : Fin (sizes i), σ' ⟨i, f i v⟩ ≤ σ ⟨i, v⟩) ∧
    (posSpinCount sizes σ i ≤ posSpinCount sizes σ' i →
      ∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, f i v⟩)

theorem isModifiedMatching_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    IsModifiedMatching sizes σ σ' f = ∀ i : Fin m,
      (posSpinCount sizes σ' i ≤ posSpinCount sizes σ i →
        ∀ v : Fin (sizes i), σ' ⟨i, f i v⟩ ≤ σ ⟨i, v⟩) ∧
      (posSpinCount sizes σ i ≤ posSpinCount sizes σ' i →
        ∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, f i v⟩) := by rfl

@[simp, grind =]
theorem isModifiedMatching_iff {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    IsModifiedMatching sizes σ σ' f ↔ ∀ i : Fin m,
      (posSpinCount sizes σ' i ≤ posSpinCount sizes σ i →
        ∀ v : Fin (sizes i), σ' ⟨i, f i v⟩ ≤ σ ⟨i, v⟩) ∧
      (posSpinCount sizes σ i ≤ posSpinCount sizes σ' i →
        ∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, f i v⟩) := by rfl

private lemma bool_not_true_le_false (h : true ≤ false) : False := by revert h; decide

private lemma filter_subset_of_forall_le {α : Type*} [Fintype α] {p q : α → Bool}
    (hle : ∀ v, p v ≤ q v) :
    (Finset.univ.filter fun v ↦ p v = true) ⊆ Finset.univ.filter fun v ↦ q v = true :=
  fun v hv ↦ by
    have hp := (Finset.mem_filter.mp hv).2; have hq := hle v; rw [hp] at hq
    cases hqv : q v
    · rw [hqv] at hq; exact (bool_not_true_le_false hq).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqv⟩

private lemma forall_eq_of_forall_le_of_card_le {α : Type*} [Fintype α] {p q : α → Bool}
    (hle : ∀ v, p v ≤ q v)
    (hcard : (Finset.univ.filter fun v ↦ q v = true).card ≤
      (Finset.univ.filter fun v ↦ p v = true).card) (v : α) : p v = q v := by
  have heq := Finset.eq_of_subset_of_card_le (filter_subset_of_forall_le hle) hcard
  have hiff : p v = true ↔ q v = true := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq v
  cases hp : p v <;> cases hq : q v <;> simp_all

/-- Pointwise-comparability characterization of `IsModifiedMatching`. -/
theorem isModifiedMatching_iff_forall_or {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    IsModifiedMatching sizes σ σ' f ↔ ∀ i : Fin m,
      (∀ v : Fin (sizes i), σ' ⟨i, f i v⟩ ≤ σ ⟨i, v⟩) ∨
        (∀ v : Fin (sizes i), σ ⟨i, v⟩ ≤ σ' ⟨i, f i v⟩) := by
  rw [isModifiedMatching_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦
    (le_total (posSpinCount sizes σ' i) (posSpinCount sizes σ i)).imp h1 h2, fun hor ↦ ?_⟩
  have hcnt_f : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ' ⟨i, f i v⟩ = true).card =
      posSpinCount sizes σ' i := by
    rw [← posSpinCount_blockPermConfig f σ' i, posSpinCount_eq_card_filter]; rfl
  rcases hor with h1 | h2
  · refine ⟨fun _ ↦ h1, fun hc v ↦ ?_⟩
    rw [← hcnt_f, posSpinCount_eq_card_filter] at hc
    rw [forall_eq_of_forall_le_of_card_le h1 hc v]
  · refine ⟨fun hc v ↦ ?_, fun _ ↦ h2⟩
    rw [← hcnt_f, posSpinCount_eq_card_filter] at hc
    rw [forall_eq_of_forall_le_of_card_le h2 hc v]

/-- Canonical modified matching of `σ` and `σ'` via canonical magnetization representatives. -/
noncomputable def modifiedMatching {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    ∀ i : Fin m, Equiv.Perm (Fin (sizes i)) :=
  fun i ↦ (Classical.choose (exists_blockPermConfig_eq_canon sizes σ) i).symm.trans
    (Classical.choose (exists_blockPermConfig_eq_canon sizes σ') i)

theorem modifiedMatching_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    modifiedMatching sizes σ σ' = fun i ↦
      (Classical.choose (exists_blockPermConfig_eq_canon sizes σ) i).symm.trans
        (Classical.choose (exists_blockPermConfig_eq_canon sizes σ') i) := by rfl

theorem isModifiedMatching_modifiedMatching {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    IsModifiedMatching sizes σ σ' (modifiedMatching sizes σ σ') := by
  rw [isModifiedMatching_iff, modifiedMatching_def]
  let π := Classical.choose (exists_blockPermConfig_eq_canon sizes σ)
  let π' := Classical.choose (exists_blockPermConfig_eq_canon sizes σ')
  have hπ := Classical.choose_spec (exists_blockPermConfig_eq_canon sizes σ)
  have hπ' := Classical.choose_spec (exists_blockPermConfig_eq_canon sizes σ')
  intro i
  have hv1 (v : Fin (sizes i)) :
      σ ⟨i, v⟩ = decide (((π i).symm v).1 < posSpinCount sizes σ i) := by
    have h := congrFun hπ ⟨i, (π i).symm v⟩
    rwa [blockPermConfig_apply, Equiv.apply_symm_apply, canonConfigOfMagState_def,
      ← posSpinCount_def] at h
  have hv2 (v : Fin (sizes i)) :
      σ' ⟨i, ((π i).symm.trans (π' i)) v⟩ =
        decide (((π i).symm v).1 < posSpinCount sizes σ' i) := by
    have h := congrFun hπ' ⟨i, (π i).symm v⟩
    rwa [blockPermConfig_apply, canonConfigOfMagState_def, ← posSpinCount_def] at h
  refine ⟨fun hle v ↦ ?_, fun hle v ↦ ?_⟩ <;> rw [hv1 v, hv2 v]
  · by_cases hk : ((π i).symm v).1 < posSpinCount sizes σ' i
    · simp [hk, lt_of_lt_of_le hk hle]
    · simp [hk]
  · by_cases hk : ((π i).symm v).1 < posSpinCount sizes σ i
    · simp [hk, lt_of_lt_of_le hk hle]
    · simp [hk]

theorem apply_eq_of_isModifiedMatching_of_posSpinCount_eq {m : ℕ} {sizes : Fin m → ℕ}
    {σ σ' : Config sizes} {f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))}
    (hf : IsModifiedMatching sizes σ σ' f) {i : Fin m}
    (hcnt : posSpinCount sizes σ i = posSpinCount sizes σ' i) (v : Fin (sizes i)) :
    σ' ⟨i, f i v⟩ = σ ⟨i, v⟩ := by
  rw [isModifiedMatching_iff] at hf
  exact le_antisymm ((hf i).1 hcnt.ge v) ((hf i).2 hcnt.le v)

/-- Unweighted per-block spin-count discrepancy $|u_i^\sigma - u_i^{\sigma'}|$. -/
def magDiffY {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) : ℝ :=
  |(posSpinCount sizes σ i : ℝ) - (posSpinCount sizes σ' i : ℝ)|

theorem magDiffY_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) :
    magDiffY sizes σ σ' i =
      |(posSpinCount sizes σ i : ℝ) - (posSpinCount sizes σ' i : ℝ)| := by rfl

@[simp, grind =]
theorem magDiffY_self {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    magDiffY sizes σ σ i = 0 := by simp [magDiffY_def]

theorem magDiffY_comm {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) :
    magDiffY sizes σ σ' i = magDiffY sizes σ' σ i := by
  rw [magDiffY_def, magDiffY_def, abs_sub_comm]

theorem magDiffY_nonneg {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) :
    0 ≤ magDiffY sizes σ σ' i := abs_nonneg _

theorem magDiffY_le_sizes {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) :
    magDiffY sizes σ σ' i ≤ (sizes i : ℝ) := by
  rw [magDiffY_def, abs_le]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (posSpinCount sizes σ i),
      Nat.cast_le (α := ℝ).mpr (posSpinCount_le sizes σ' i)],
    by linarith [Nat.cast_nonneg (α := ℝ) (posSpinCount sizes σ' i),
      Nat.cast_le (α := ℝ).mpr (posSpinCount_le sizes σ i)]⟩

/-- Real cast of the integer absolute difference of positive spin counts equals `magDiffY`. -/
theorem natAbs_posSpinCount_sub_cast {m : ℕ} (sizes : Fin m → ℕ)
    (σ σ' : Config sizes) (i : Fin m) :
    (Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) : ℝ) =
      magDiffY sizes σ σ' i := by
  rw [magDiffY_def]
  rcases le_total (posSpinCount sizes σ' i) (posSpinCount sizes σ i) with h | h
  · rw [show Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) =
      posSpinCount sizes σ i - posSpinCount sizes σ' i by omega,
      Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [show Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) =
      posSpinCount sizes σ' i - posSpinCount sizes σ i by omega,
      Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]

theorem blockMag_sub_eq_two_mul_posSpinCount_sub {m : ℕ} (sizes : Fin m → ℕ)
    (σ σ' : Config sizes) (i : Fin m) :
    blockMag sizes σ i - blockMag sizes σ' i =
      2 * ((posSpinCount sizes σ i : ℝ) - (posSpinCount sizes σ' i : ℝ)) /
        (totalVertices sizes : ℝ) := by
  rw [← magOfState_configToMagState sizes σ i, ← magOfState_configToMagState sizes σ' i,
    magOfState_def, magOfState_def, ← posSpinCount_def, ← posSpinCount_def, ← sub_div]
  congr 1; ring

theorem abs_blockMag_sub_eq_two_mul_magDiffY_div {m : ℕ} (sizes : Fin m → ℕ)
    (σ σ' : Config sizes) (i : Fin m) :
    |blockMag sizes σ i - blockMag sizes σ' i| =
      2 * magDiffY sizes σ σ' i / (totalVertices sizes : ℝ) := by
  rw [blockMag_sub_eq_two_mul_posSpinCount_sub, abs_div, abs_mul, abs_of_nonneg (by norm_num),
    Nat.abs_cast, ← magDiffY_def]

theorem magDiffY_eq_half_totalVertices_mul_abs_blockMag_sub {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (σ σ' : Config sizes) (i : Fin m) :
    magDiffY sizes σ σ' i =
      ((totalVertices sizes : ℝ) / 2) * |blockMag sizes σ i - blockMag sizes σ' i| := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [abs_blockMag_sub_eq_two_mul_magDiffY_div]; field_simp [hn0]

private lemma card_ne_eq_sub_of_forall_le {α : Type*} [Fintype α] {p q : α → Bool}
    (hle : ∀ v, p v ≤ q v) :
    (Finset.univ.filter fun v ↦ q v ≠ p v).card =
      (Finset.univ.filter fun v ↦ q v = true).card -
        (Finset.univ.filter fun v ↦ p v = true).card := by
  classical
  let P := Finset.univ.filter fun v ↦ p v = true
  let Q := Finset.univ.filter fun v ↦ q v = true
  have hdiff : (Finset.univ.filter fun v ↦ q v ≠ p v) = Q \ P := by
    ext v; have h1 := hle v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, P, Q]
    cases hp : p v <;> cases hq : q v
    · simp
    · simp
    · rw [hp, hq] at h1; exact (bool_not_true_le_false h1).elim
    · simp
  have hadd : (Q \ P).card + P.card = Q.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (filter_subset_of_forall_le hle)]
  rw [hdiff]; exact Nat.eq_sub_of_add_eq hadd

theorem card_disagree_eq_natAbs_of_isModifiedMatching {m : ℕ} (sizes : Fin m → ℕ)
    {σ σ' : Config sizes} {f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))}
    (hf : IsModifiedMatching sizes σ σ' f) (i : Fin m) :
    (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ ≠ σ' ⟨i, f i v⟩).card =
      Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) := by
  rw [isModifiedMatching_iff] at hf
  have hA := (posSpinCount_eq_card_filter sizes σ i).symm
  have hB : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ' ⟨i, f i v⟩ = true).card =
      posSpinCount sizes σ' i := by
    rw [← posSpinCount_blockPermConfig f σ' i, posSpinCount_eq_card_filter]; rfl
  rcases le_total (posSpinCount sizes σ' i) (posSpinCount sizes σ i) with hle | hge
  · rw [card_ne_eq_sub_of_forall_le ((hf i).1 hle), hA, hB]; omega
  · have hsym : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ ≠ σ' ⟨i, f i v⟩) =
        Finset.univ.filter fun v : Fin (sizes i) ↦ σ' ⟨i, f i v⟩ ≠ σ ⟨i, v⟩ := by
      ext v; simp [ne_comm]
    rw [hsym, card_ne_eq_sub_of_forall_le ((hf i).2 hge), hA, hB]; omega

theorem card_disagree_cast_eq_magDiffY_of_isModifiedMatching {m : ℕ} (sizes : Fin m → ℕ)
    {σ σ' : Config sizes} {f : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))}
    (hf : IsModifiedMatching sizes σ σ' f) (i : Fin m) :
    ((Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ ≠ σ' ⟨i, f i v⟩).card : ℝ) =
      magDiffY sizes σ σ' i := by
  rw [card_disagree_eq_natAbs_of_isModifiedMatching sizes hf i, natAbs_posSpinCount_sub_cast]

/-- Total Perron-weighted spin-count discrepancy
$Y_{\mathrm{tot}}(\sigma, \sigma') = \sum_{i=1}^m a_i |u_i^\sigma - u_i^{\sigma'}|$. -/
noncomputable def weightedMagDiffY {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) : ℝ :=
  ∑ i : Fin m, perronLeftVec (partProp sizes) i * magDiffY sizes σ σ' i

theorem weightedMagDiffY_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    weightedMagDiffY sizes σ σ' =
      ∑ i : Fin m, perronLeftVec (partProp sizes) i * magDiffY sizes σ σ' i := by rfl

@[simp, grind =]
theorem weightedMagDiffY_self {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    weightedMagDiffY sizes σ σ = 0 := by simp [weightedMagDiffY_def]

theorem weightedMagDiffY_comm {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    weightedMagDiffY sizes σ σ' = weightedMagDiffY sizes σ' σ := by
  simp only [weightedMagDiffY_def, magDiffY_comm sizes σ σ']

theorem weightedMagDiffY_nonneg {m : ℕ} {sizes : Fin m → ℕ} (hpos : ∀ i, 0 < sizes i)
    (σ σ' : Config sizes) : 0 ≤ weightedMagDiffY sizes σ σ' :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (perronLeftVec_pos (fun j ↦ partProp_pos (hpos j)) i).le (magDiffY_nonneg sizes σ σ' i)

theorem weightedMagDiffY_eq_zero_iff {m : ℕ} {sizes : Fin m → ℕ} (hpos : ∀ i, 0 < sizes i)
    (σ σ' : Config sizes) :
    weightedMagDiffY sizes σ σ' = 0 ↔ configToMagState sizes σ = configToMagState sizes σ' := by
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  rw [weightedMagDiffY_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (perronLeftVec_pos hp i).le (magDiffY_nonneg sizes σ σ' i))]
  refine ⟨fun h ↦ funext fun i ↦ Fin.ext ?_, fun h i _ ↦ ?_⟩
  · have hm0 := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (perronLeftVec_pos hp i).ne'
    rw [magDiffY_def, abs_eq_zero, sub_eq_zero] at hm0; exact (Nat.cast_inj (R := ℝ)).mp hm0
  · have hcnt : posSpinCount sizes σ i = posSpinCount sizes σ' i :=
      congrArg Fin.val (congrFun h i)
    rw [magDiffY_def, hcnt, sub_self, abs_zero, mul_zero]

theorem weightedMagDiffY_le_totalVertices {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) (σ σ' : Config sizes) :
    weightedMagDiffY sizes σ σ' ≤ (totalVertices sizes : ℝ) := by
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hsi_le (i : Fin m) : (sizes i : ℝ) ≤ (totalVertices sizes : ℝ) := by
    rw [totalVertices_def]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [weightedMagDiffY_def]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    ((magDiffY_le_sizes sizes σ σ' i).trans (hsi_le i))
    (perronLeftVec_pos hp i).le).trans_eq ?_
  rw [← Finset.sum_mul, sum_perronLeftVec_eq_one hm hp, one_mul]

end ModifiedMatching

/-! ### 2. Single-site coupled transition steps -/

section SingleSiteCouplingSteps

/-- Generic four-outcome single-site coupled transition weight at `u₁` in `σ` and `u₂` in `σ'`. -/
noncomputable def fourOutcomeStep {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (τ τ' : Config sizes) : ℝ :=
  (totalVertices sizes : ℝ)⁻¹ *
    ((if τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ true then wTT else 0) +
      (if τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ false then wTF else 0) +
      (if τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ true then wFT else 0) +
      (if τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ false then wFF else 0))

theorem fourOutcomeStep_def {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (τ τ' : Config sizes) :
    fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ true then wTT else 0) +
          (if τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ false then wTF else 0) +
          (if τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ true then wFT else 0) +
          (if τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ false then wFF
            else 0)) := by rfl

/-- Coordinate-swap symmetry of `fourOutcomeStep`. -/
theorem fourOutcomeStep_symm {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (τ τ' : Config sizes) :
    fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' =
      fourOutcomeStep sizes wTT wFT wTF wFF σ' σ u₂ u₁ τ' τ := by
  simp only [fourOutcomeStep_def, and_comm]; ring

/-- Nonnegativity of `fourOutcomeStep` under nonnegative outcome weights. -/
theorem fourOutcomeStep_nonneg {m : ℕ} (sizes : Fin m → ℕ)
    {wTT wTF wFT wFF : ℝ} (h1 : 0 ≤ wTT) (h2 : 0 ≤ wTF) (h3 : 0 ≤ wFT) (h4 : 0 ≤ wFF)
    (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes) (τ τ' : Config sizes) :
    0 ≤ fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' := by
  rw [fourOutcomeStep_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) <;> (split_ifs <;> linarith)

/-- Second-coordinate marginal sum of `fourOutcomeStep`. -/
theorem sum_fourOutcomeStep_snd {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (τ : Config sizes) :
    ∑ τ' : Config sizes, fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ u₁ true then wTT + wTF else 0) +
          (if τ = Function.update σ u₁ false then wFT + wFF else 0)) := by
  simp only [fourOutcomeStep_def, ← Finset.mul_sum]; congr 1
  have haux (b₁ b₂ : Bool) (c : ℝ) :
      (∑ τ' : Config sizes,
          if τ = Function.update σ u₁ b₁ ∧ τ' = Function.update σ' u₂ b₂ then c else 0) =
        if τ = Function.update σ u₁ b₁ then c else 0 := by
    by_cases hτ : τ = Function.update σ u₁ b₁ <;> simp [hτ]
  simp only [Finset.sum_add_distrib, haux]; split_ifs <;> ring

/-- First-coordinate marginal sum of `fourOutcomeStep`. -/
theorem sum_fourOutcomeStep_fst {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (τ' : Config sizes) :
    ∑ τ : Config sizes, fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ' = Function.update σ' u₂ true then wTT + wFT else 0) +
          (if τ' = Function.update σ' u₂ false then wTF + wFF else 0)) := by
  have hsym : (fun τ ↦ fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ') =
      (fun τ ↦ fourOutcomeStep sizes wTT wFT wTF wFF σ' σ u₂ u₁ τ' τ) :=
    funext fun τ ↦ fourOutcomeStep_symm sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ'
  rw [hsym]
  exact sum_fourOutcomeStep_snd sizes wTT wFT wTF wFF σ' σ u₂ u₁ τ'

/-- Weighted expectation of a pair observable under `fourOutcomeStep`. -/
theorem sum_fourOutcomeStep_mul {m : ℕ} (sizes : Fin m → ℕ)
    (wTT wTF wFT wFF : ℝ) (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes)
    (g : Config sizes × Config sizes → ℝ) :
    ∑ q : Config sizes × Config sizes,
        fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ q.1 q.2 * g q =
      (totalVertices sizes : ℝ)⁻¹ *
        (wTT * g (Function.update σ u₁ true, Function.update σ' u₂ true) +
          wTF * g (Function.update σ u₁ true, Function.update σ' u₂ false) +
          wFT * g (Function.update σ u₁ false, Function.update σ' u₂ true) +
          wFF * g (Function.update σ u₁ false, Function.update σ' u₂ false)) := by
  have hpair (b₁ b₂ : Bool) (c : ℝ) :
      ∑ q : Config sizes × Config sizes,
          (if q.1 = Function.update σ u₁ b₁ ∧ q.2 = Function.update σ' u₂ b₂ then c else 0) *
            g q =
        c * g (Function.update σ u₁ b₁, Function.update σ' u₂ b₂) := by
    have hrew (q : Config sizes × Config sizes) :
        (if q.1 = Function.update σ u₁ b₁ ∧ q.2 = Function.update σ' u₂ b₂ then c else 0) * g q =
          if q = (Function.update σ u₁ b₁, Function.update σ' u₂ b₂) then c * g q else 0 := by
      by_cases hq : q = (Function.update σ u₁ b₁, Function.update σ' u₂ b₂)
      · subst hq; simp
      · have hnot : ¬ (q.1 = Function.update σ u₁ b₁ ∧ q.2 = Function.update σ' u₂ b₂) :=
          fun h ↦ hq (Prod.ext h.1 h.2)
        simp [hq, hnot]
    simp_rw [hrew]; simp
  simp only [fourOutcomeStep_def, mul_assoc]; rw [← Finset.mul_sum]; congr 1
  simp only [add_mul, Finset.sum_add_distrib, hpair]

/-- Lower bound on `fourOutcomeStep` evaluated at the `(b₁, b₂)` updated pair. -/
theorem fourOutcomeStep_self_ge {m : ℕ} (sizes : Fin m → ℕ)
    {wTT wTF wFT wFF : ℝ} (h1 : 0 ≤ wTT) (h2 : 0 ≤ wTF) (h3 : 0 ≤ wFT) (h4 : 0 ≤ wFF)
    (σ σ' : Config sizes) (u₁ u₂ : MultipartiteVertex sizes) (b₁ b₂ : Bool) :
    (totalVertices sizes : ℝ)⁻¹ *
        (if b₁ then if b₂ then wTT else wTF else if b₂ then wFT else wFF) ≤
      fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂
        (Function.update σ u₁ b₁) (Function.update σ' u₂ b₂) := by
  rw [fourOutcomeStep_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, and_self] <;>
    split_ifs <;> linarith

/-- Any nonzero transition of `fourOutcomeStep` updates `(σ, σ')` at `(u₁, u₂)`. -/
theorem exists_update_of_fourOutcomeStep_ne_zero {m : ℕ} {sizes : Fin m → ℕ}
    {wTT wTF wFT wFF : ℝ} {σ σ' : Config sizes} {u₁ u₂ : MultipartiteVertex sizes}
    {τ τ' : Config sizes}
    (hne : fourOutcomeStep sizes wTT wTF wFT wFF σ σ' u₁ u₂ τ τ' ≠ 0) :
    ∃ b₁ b₂ : Bool, τ = Function.update σ u₁ b₁ ∧ τ' = Function.update σ' u₂ b₂ := by
  by_contra hall; push Not at hall; apply hne; rw [fourOutcomeStep_def]
  have h1 : ¬ (τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ true) :=
    fun h ↦ hall true true h.1 h.2
  have h2 : ¬ (τ = Function.update σ u₁ true ∧ τ' = Function.update σ' u₂ false) :=
    fun h ↦ hall true false h.1 h.2
  have h3 : ¬ (τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ true) :=
    fun h ↦ hall false true h.1 h.2
  have h4 : ¬ (τ = Function.update σ u₁ false ∧ τ' = Function.update σ' u₂ false) :=
    fun h ↦ hall false false h.1 h.2
  simp [h1, h2, h3, h4]

/-- Single-site heat-bath decomposition of the multipartite Ising Glauber transition matrix. -/
theorem glauberMatrix_eq_sum_siteUpdate {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ τ : Config sizes) :
    glauberMatrix sizes β σ τ =
      (totalVertices sizes : ℝ)⁻¹ * ∑ i : Fin m, ∑ v : Fin (sizes i),
        ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0)) := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [glauberMatrix_def, Matrix.uniformizedChain_apply]
  have h1 : (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ = (totalVertices sizes : ℝ)⁻¹ *
      ∑ _u : MultipartiteVertex sizes, if τ = σ then (1 : ℝ) else 0 := by
    by_cases hst : σ = τ
    · subst hst; simp only [Matrix.one_apply_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        card_multipartiteVertex, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
    · simp [Matrix.one_apply_ne hst, Ne.symm hst]
  rw [h1, isingGlauberGenerator_apply, ← mul_add, ← Finset.sum_add_distrib, Fintype.sum_sigma]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [isingSingleSiteGenerator_apply, isingGlauberFlipRate_multipartite]
  have hsame : Function.update σ ⟨i, v⟩ (σ ⟨i, v⟩) = σ := Function.update_eq_self _ _
  have hflip_eq := (isingFlipSite_def σ ⟨i, v⟩).symm
  cases hσ : σ ⟨i, v⟩ <;> simp only [hσ, Bool.not_false, Bool.not_true] at hsame hflip_eq <;>
    rw [hsame, hflip_eq] <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hf : τ = isingFlipSite σ ⟨i, v⟩
    · subst hf; simp [isingFlipSite_ne_self σ ⟨i, v⟩]
    · by_cases he : τ = σ
      · subst he; simp only [hf, ↓reduceIte]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hf, he]
  · by_cases hf : τ = isingFlipSite σ ⟨i, v⟩
    · subst hf; simp [isingFlipSite_ne_self σ ⟨i, v⟩]
    · by_cases he : τ = σ
      · subst he; simp only [hf, ↓reduceIte]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hf, he]

/-- Change in real-valued positive spin count of part `j` after updating site `⟨i, x⟩` to `b`. -/
theorem posSpinCount_update_real {m : ℕ} (sizes : Fin m → ℕ) (η : Config sizes)
    (i j : Fin m) (x : Fin (sizes i)) (b : Bool) :
    (posSpinCount sizes (Function.update η ⟨i, x⟩ b) j : ℝ) =
      (posSpinCount sizes η j : ℝ) +
        if j = i then (if b then 1 else 0) - (if η ⟨i, x⟩ then 1 else 0) else 0 := by
  have hdiff : (posSpinCount sizes (Function.update η ⟨i, x⟩ b) j : ℝ) -
        (posSpinCount sizes η j : ℝ) = ∑ u : Fin (sizes j),
        ((if Function.update η ⟨i, x⟩ b ⟨j, u⟩ then (1 : ℝ) else 0) -
          (if η ⟨j, u⟩ then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      ← posSpinCount_eq_card_filter, ← posSpinCount_eq_card_filter]
  rw [← sub_eq_iff_eq_add', hdiff]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    refine (Finset.sum_eq_single x (fun u _ hux ↦ ?_) (fun h ↦ (h (Finset.mem_univ x)).elim)).trans
      (by simp)
    simp [Function.update_of_ne (fun h : (⟨j, u⟩ : MultipartiteVertex sizes) = ⟨j, x⟩ ↦
      hux (by cases h; rfl))]
  · simp only [hji, ↓reduceIte]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [Function.update_of_ne (fun h : (⟨j, u⟩ : MultipartiteVertex sizes) = ⟨i, x⟩ ↦
      hji (congrArg Sigma.fst h))]

/-- Single-site coupled transition weight for the *modified monotone update* at `⟨i, v⟩` and
`⟨i, w⟩`. -/
noncomputable def modMonotoneSiteStep {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) : ℝ :=
  let q := rPlus β (meanField sizes σ i); let q' := rPlus β (meanField sizes σ' i)
  (totalVertices sizes : ℝ)⁻¹ *
    ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ true then
        min q q' else 0) +
      (if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ false then
        max (q - q') 0 else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ true then
        max (q' - q) 0 else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ false then
        1 - max q q' else 0))

theorem modMonotoneSiteStep_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) :
    modMonotoneSiteStep sizes β σ σ' i v w τ τ' =
      let q := rPlus β (meanField sizes σ i); let q' := rPlus β (meanField sizes σ' i)
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ true then
            min q q' else 0) +
          (if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ false then
            max (q - q') 0 else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ true then
            max (q' - q) 0 else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ false then
            1 - max q q' else 0)) := by rfl

/-- Expression of `modMonotoneSiteStep` in terms of `fourOutcomeStep`. -/
theorem modMonotoneSiteStep_eq_four {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) :
    modMonotoneSiteStep sizes β σ σ' i v w τ τ' = fourOutcomeStep sizes
      (min (rPlus β (meanField sizes σ i)) (rPlus β (meanField sizes σ' i)))
      (max (rPlus β (meanField sizes σ i) - rPlus β (meanField sizes σ' i)) 0)
      (max (rPlus β (meanField sizes σ' i) - rPlus β (meanField sizes σ i)) 0)
      (1 - max (rPlus β (meanField sizes σ i)) (rPlus β (meanField sizes σ' i)))
      σ σ' ⟨i, v⟩ ⟨i, w⟩ τ τ' := by rfl

theorem modMonotoneSiteStep_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) :
    0 ≤ modMonotoneSiteStep sizes β σ σ' i v w τ τ' := by
  rw [modMonotoneSiteStep_eq_four]
  refine fourOutcomeStep_nonneg sizes (le_min (rPlus_pos β _).le (rPlus_pos β _).le)
    (le_max_right _ _) (le_max_right _ _) ?_ σ σ' _ _ τ τ'
  linarith [max_le (rPlus_lt_one β (meanField sizes σ i)).le
    (rPlus_lt_one β (meanField sizes σ' i)).le]

/-- Second-coordinate marginal sum of `modMonotoneSiteStep`. -/
theorem sum_modMonotoneSiteStep_snd {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ : Config sizes) :
    ∑ τ' : Config sizes, modMonotoneSiteStep sizes β σ σ' i v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0)) := by
  simp_rw [modMonotoneSiteStep_eq_four]; rw [sum_fourOutcomeStep_snd]
  set q := rPlus β (meanField sizes σ i); set q' := rPlus β (meanField sizes σ' i)
  have hsum := rPlus_add_rMinus β (meanField sizes σ i)
  rcases le_total q q' with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right h, add_zero, show q' - q + (1 - q') = rMinus β (meanField sizes σ i) by linarith]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left h, show q' + (q - q') = q by ring,
      show 0 + (1 - q) = rMinus β (meanField sizes σ i) by linarith]

/-- First-coordinate marginal sum of `modMonotoneSiteStep`. -/
theorem sum_modMonotoneSiteStep_fst {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ' : Config sizes) :
    ∑ τ : Config sizes, modMonotoneSiteStep sizes β σ σ' i v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ' = Function.update σ' ⟨i, w⟩ true then rPlus β (meanField sizes σ' i) else 0) +
          (if τ' = Function.update σ' ⟨i, w⟩ false then
              rMinus β (meanField sizes σ' i) else 0)) := by
  have hsym (τ : Config sizes) : modMonotoneSiteStep sizes β σ σ' i v w τ τ' =
      modMonotoneSiteStep sizes β σ' σ i w v τ' τ := by
    simp only [modMonotoneSiteStep_eq_four, fourOutcomeStep_symm, min_comm, max_comm]
  simp_rw [hsym]; exact sum_modMonotoneSiteStep_snd sizes β σ' σ i w v τ'

/-- Single-step independent two-site heat-bath update at `⟨i, v⟩` of `σ` and `⟨j, w⟩` of `σ'`. -/
noncomputable def indepSiteStep {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ τ' : Config sizes) : ℝ :=
  let q := rPlus β (meanField sizes σ i); let r := rMinus β (meanField sizes σ i)
  let q' := rPlus β (meanField sizes σ' j); let r' := rMinus β (meanField sizes σ' j)
  (totalVertices sizes : ℝ)⁻¹ *
    ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨j, w⟩ true then
        q * q' else 0) +
      (if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨j, w⟩ false then
        q * r' else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨j, w⟩ true then
        r * q' else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨j, w⟩ false then
        r * r' else 0))

theorem indepSiteStep_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ τ' : Config sizes) :
    indepSiteStep sizes β σ σ' i j v w τ τ' =
      let q := rPlus β (meanField sizes σ i); let r := rMinus β (meanField sizes σ i)
      let q' := rPlus β (meanField sizes σ' j); let r' := rMinus β (meanField sizes σ' j)
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨j, w⟩ true then
            q * q' else 0) +
          (if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨j, w⟩ false then
            q * r' else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨j, w⟩ true then
            r * q' else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨j, w⟩ false then
            r * r' else 0)) := by rfl

/-- Expression of `indepSiteStep` in terms of `fourOutcomeStep`. -/
theorem indepSiteStep_eq_four {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ τ' : Config sizes) :
    indepSiteStep sizes β σ σ' i j v w τ τ' = fourOutcomeStep sizes
      (rPlus β (meanField sizes σ i) * rPlus β (meanField sizes σ' j))
      (rPlus β (meanField sizes σ i) * rMinus β (meanField sizes σ' j))
      (rMinus β (meanField sizes σ i) * rPlus β (meanField sizes σ' j))
      (rMinus β (meanField sizes σ i) * rMinus β (meanField sizes σ' j))
      σ σ' ⟨i, v⟩ ⟨j, w⟩ τ τ' := by rfl

theorem indepSiteStep_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ τ' : Config sizes) : 0 ≤ indepSiteStep sizes β σ σ' i j v w τ τ' := by
  rw [indepSiteStep_eq_four]
  exact fourOutcomeStep_nonneg sizes
    (mul_nonneg (rPlus_pos β _).le (rPlus_pos β _).le)
    (mul_nonneg (rPlus_pos β _).le (rMinus_pos β _).le)
    (mul_nonneg (rMinus_pos β _).le (rPlus_pos β _).le)
    (mul_nonneg (rMinus_pos β _).le (rMinus_pos β _).le) σ σ' _ _ τ τ'

/-- Second-coordinate marginal sum of `indepSiteStep`. -/
theorem sum_indepSiteStep_snd {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ : Config sizes) :
    ∑ τ' : Config sizes, indepSiteStep sizes β σ σ' i j v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0)) := by
  simp_rw [indepSiteStep_eq_four]; rw [sum_fourOutcomeStep_snd]
  rw [← mul_add, ← mul_add, rPlus_add_rMinus, mul_one, mul_one]

/-- First-coordinate marginal sum of `indepSiteStep`. -/
theorem sum_indepSiteStep_fst {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i j : Fin m) (v : Fin (sizes i)) (w : Fin (sizes j))
    (τ' : Config sizes) :
    ∑ τ : Config sizes, indepSiteStep sizes β σ σ' i j v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ' = Function.update σ' ⟨j, w⟩ true then rPlus β (meanField sizes σ' j) else 0) +
          (if τ' = Function.update σ' ⟨j, w⟩ false then
              rMinus β (meanField sizes σ' j) else 0)) := by
  simp_rw [indepSiteStep_eq_four]; rw [sum_fourOutcomeStep_fst]
  rw [← add_mul, ← add_mul, rPlus_add_rMinus, one_mul, one_mul]

end SingleSiteCouplingSteps

end Papers.arxiv_2102_05279
