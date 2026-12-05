module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12692.ParityExchangeDistillation
public import Papers.arxiv_2102_12692.PublicDiscussionCapacity

/-!
# Explicit $k = 1$ Secret-Key Protocol Witness for $n = 100, p = 0.7$

Chernoff tail bound for the binary symmetric channel joint distribution (`bscJointPMF`) and an
explicit, non-vacuous $k = 1$ interactive public-discussion secret-key protocol witness
(`exists_secretKey_protocol_n100_p07_witness`) achieving exact uniformity, exact transcript
independence, and agreement error $\varepsilon \le (21 / 25)^{50} \le 10^{-3}$ at $n = 100$ and
$p = 0.7$ (`BruenNewIdentities.tex`, `arXiv:2102.12692v1`, Section 6).

## Main declarations

- `Papers.«arxiv-2102.12692».exists_secretKey_protocol_n100_p07_witness`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`, Section 6,
`\label{section:ShannonLimitAppnsCrypt}`):
- Lines 767–772, 833–854: `exists_secretKey_protocol_n100_p07_witness`.

## Formalization notes

None in Section 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

section SecretKeyProtocolWitness

private lemma pmf_uniformFintype_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.uniformFintype_apply,
      Fintype.card_congr e]
  · intro x hx
    have hne : y ≠ e x := fun h ↦ hx (e.symm_apply_eq.mpr h).symm
    simp [hne]

private lemma pmf_uniformFintype_prod_toMeasure {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (PMF.uniformFintype (α × β)).toMeasure =
      (PMF.uniformFintype α).toMeasure.prod (PMF.uniformFintype β).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

private lemma bsc_chernoff_hammingDiff_le (n m : ℕ) (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) :
    (bscJointPMF n p hp0 hp1).toMeasure.real {ω | m ≤ (hammingDiffSet ω.1 ω.2).card} ≤
      (p + (1 - p) * t) ^ n / t ^ m := by
  classical
  let P := (bscJointPMF n p hp0 hp1).toMeasure
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htm_pos : 0 < t ^ m := pow_pos ht_pos m
  have hS : {ω : (Fin n → Bool) × (Fin n → Bool) | m ≤ (hammingDiffSet ω.1 ω.2).card} =
      ((Finset.univ.filter fun ω : (Fin n → Bool) × (Fin n → Bool) ↦
        m ≤ (hammingDiffSet ω.1 ω.2).card : Finset _) : Set _) := by
    ext ω; simp
  have hmarkov : P.real {ω | m ≤ (hammingDiffSet ω.1 ω.2).card} * t ^ m ≤
      ∑ ω : (Fin n → Bool) × (Fin n → Bool),
        P.real {ω} * t ^ (hammingDiffSet ω.1 ω.2).card := by
    have hP_sum : P.real {ω | m ≤ (hammingDiffSet ω.1 ω.2).card} =
        ∑ ω : (Fin n → Bool) × (Fin n → Bool),
          if m ≤ (hammingDiffSet ω.1 ω.2).card then P.real {ω} else 0 := by
      conv_lhs => rw [hS]
      rw [Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
      rfl
    rw [hP_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hω : m ≤ (hammingDiffSet ω.1 ω.2).card
    · simp only [hω, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hω) measureReal_nonneg
    · simp only [hω, ↓reduceIte, zero_mul]
      exact mul_nonneg measureReal_nonneg (pow_nonneg ht_pos.le _)
  have hpow_prod : ∀ x y : Fin n → Bool,
      t ^ (hammingDiffSet x y).card = ∏ i : Fin n, (if y i = x i then (1 : ℝ) else t) := by
    intro x y
    let S := hammingDiffSet x y
    have hS_sub : S ⊆ Finset.univ := Finset.subset_univ S
    rw [← Finset.prod_sdiff hS_sub]
    have h1 : ∏ i ∈ Finset.univ \ S, (if y i = x i then (1 : ℝ) else t) = 1 := by
      have hcongr : ∀ i ∈ Finset.univ \ S, (if y i = x i then (1 : ℝ) else t) = 1 := fun i hi ↦ by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hxy : x i = y i := by simpa [S, hammingDiffSet_def] using hnot
        simp [hxy]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const_one]
    have h2 : ∏ i ∈ S, (if y i = x i then (1 : ℝ) else t) = t ^ S.card := by
      have hcongr : ∀ i ∈ S, (if y i = x i then (1 : ℝ) else t) = t := fun i hi ↦ by
        have hxy : x i ≠ y i := by simpa [S, hammingDiffSet_def] using hi
        simp [Ne.symm hxy]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [h1, h2, one_mul]
  let φ : Bool × Bool → ℝ := fun ab ↦ (1 / 2 : ℝ) * (if ab.2 = ab.1 then p else (1 - p) * t)
  have hterm : ∀ ω : (Fin n → Bool) × (Fin n → Bool),
      P.real {ω} * t ^ (hammingDiffSet ω.1 ω.2).card =
        ∏ i : Fin n, φ (ω.1 i, ω.2 i) := fun ω ↦ by
    have hsing : P.real {ω} =
        (1 / 2 : ℝ) ^ n * ∏ i : Fin n, (if ω.2 i = ω.1 i then p else 1 - p) := by
      simpa [P, bscJointPMF_eq_inhomogBscJointPMF] using
        inhomogBsc_real_singleton (fun _ : Fin n ↦ p) (fun _ ↦ ⟨hp0, hp1⟩) ω.1 ω.2
    rw [hsing, hpow_prod ω.1 ω.2, mul_assoc, ← Finset.prod_mul_distrib,
      show (1 / 2 : ℝ) ^ n = ∏ _ : Fin n, (1 / 2 : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [φ]
    by_cases heq : ω.2 i = ω.1 i <;> simp [heq]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ω i ↦ (ω.1 i, ω.2 i)
      invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hexp : (∑ ω : (Fin n → Bool) × (Fin n → Bool),
      P.real {ω} * t ^ (hammingDiffSet ω.1 ω.2).card) = (p + (1 - p) * t) ^ n := by
    simp_rw [hterm]
    rw [← e.symm.sum_comp]
    have heval : ∀ z : Fin n → Bool × Bool,
        (∏ i : Fin n, φ ((e.symm z).1 i, (e.symm z).2 i)) = ∏ i : Fin n, φ (z i) := fun _ ↦ rfl
    simp_rw [heval, ← Fintype.prod_sum (fun (_ : Fin n) (ab : Bool × Bool) ↦ φ ab)]
    have hcoord : (∑ ab : Bool × Bool, φ ab) = p + (1 - p) * t := by
      dsimp only [φ]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
      simp
      ring
    simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (le_div_iff₀ htm_pos).mpr (hmarkov.trans_eq hexp)

private def predFin99 (i : Fin 100) (hi : i ≠ 0) : Fin 99 :=
  ⟨i.val - 1, by
    have := i.isLt
    have := Fin.val_ne_of_ne hi
    omega⟩

private lemma predFin99_succ (i : Fin 100) (hi : i ≠ 0) : (predFin99 i hi).succ = i :=
  Fin.ext (by have := Fin.val_ne_of_ne hi; simp [predFin99]; omega)

private lemma predFin99_succ_eq (x : Fin 99) (h : x.succ ≠ (0 : Fin 100)) :
    predFin99 x.succ h = x :=
  Fin.ext (by simp [predFin99])

private def witnessProtocol :
    PublicDiscussion (Fin 100 → Bool) (Fin 100 → Bool) (Unit × (Fin 99 → Bool)) :=
  PublicDiscussion.aliceStep PublicDiscussion.init fun a _ j ↦ a 0 != a j.succ

private lemma witnessProtocol_eval (a b : Fin 100 → Bool) :
    witnessProtocol.eval a b = ((), fun j : Fin 99 ↦ a 0 != a j.succ) := rfl

private def witnessKeyA : (Fin 100 → Bool) → (Unit × (Fin 99 → Bool)) → (Fin 1 → Bool) :=
  fun a _ _ ↦ a 0

private def witnessKeyB : (Fin 100 → Bool) → (Unit × (Fin 99 → Bool)) → (Fin 1 → Bool) :=
  fun b t _ ↦
    decide (50 ≤ (Finset.univ.filter fun i : Fin 100 ↦
      (if hi : i = 0 then b 0 else b i != t.2 (predFin99 i hi)) = true).card)

private def witnessEquiv : (Fin 100 → Bool) ≃ (Fin 1 → Bool) × (Unit × (Fin 99 → Bool)) where
  toFun := fun a ↦ (fun _ ↦ a 0, ((), fun j : Fin 99 ↦ a 0 != a j.succ))
  invFun := fun p i ↦ if hi : i = 0 then p.1 0 else p.1 0 != p.2.2 (predFin99 i hi)
  left_inv := fun a ↦ by
    ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceDIte, predFin99_succ]
      cases a 0 <;> cases a i <;> rfl
  right_inv := fun ⟨u, ⟨⟨⟩, s⟩⟩ ↦ by
    ext x
    · fin_cases x; rfl
    · have hne : x.succ ≠ (0 : Fin 100) := Fin.succ_ne_zero x
      simp only [hne, ↓reduceDIte, predFin99_succ_eq]
      cases u 0 <;> cases s x <;> rfl

private lemma pmf_uniformFintype_prod_map_fst {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.fst = PMF.uniformFintype α := by
  ext u
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      PMF.uniformFintype_apply, Fintype.card_prod]
    have hα0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hαT : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hβT : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hα0) (Or.inl hαT),
      mul_comm ((Fintype.card α : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel hβ0 hβT, one_mul]
  · intro v _ hvu; simp [hvu.symm]
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

private lemma witness_unif :
    (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map
        (fun ω ↦ witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2)) =
      PMF.uniformFintype (Fin 1 → Bool) := by
  have hmap_fst : (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map Prod.fst =
      PMF.uniformFintype (Fin 100 → Bool) := by
    rw [bscJointPMF_def, map_fst_channelJointPMF]
  have hfun : (fun ω : (Fin 100 → Bool) × (Fin 100 → Bool) ↦
      witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2)) =
      (Prod.fst ∘ witnessEquiv) ∘ Prod.fst := rfl
  have hcomp : (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map
      (fun ω ↦ witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2)) =
      (((PMF.uniformFintype (Fin 100 → Bool)).map witnessEquiv).map Prod.fst) := by
    rw [hfun, ← hmap_fst, PMF.map_comp, PMF.map_comp]
  rw [hcomp, pmf_uniformFintype_map_equiv witnessEquiv, pmf_uniformFintype_prod_map_fst]

private lemma witness_indep :
    (fun ω ↦ witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2))
        ⟂ᵢ[(bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure]
      (fun ω ↦ witnessProtocol.eval ω.1 ω.2) := by
  let P := (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hJ_map : P.map
      (fun ω ↦ (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2),
        witnessProtocol.eval ω.1 ω.2)) =
      (PMF.uniformFintype ((Fin 1 → Bool) × (Unit × (Fin 99 → Bool)))).toMeasure := by
    have hfun : (fun ω : (Fin 100 → Bool) × (Fin 100 → Bool) ↦
        (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2), witnessProtocol.eval ω.1 ω.2)) =
        witnessEquiv ∘ Prod.fst := rfl
    have hm : (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map
        (fun ω ↦ (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2),
          witnessProtocol.eval ω.1 ω.2)) =
        PMF.uniformFintype ((Fin 1 → Bool) × (Unit × (Fin 99 → Bool))) := by
      rw [hfun, ← PMF.map_comp, bscJointPMF_def, map_fst_channelJointPMF,
        pmf_uniformFintype_map_equiv witnessEquiv]
    have hmeas : Measurable (fun ω : (Fin 100 → Bool) × (Fin 100 → Bool) ↦
        (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2),
          witnessProtocol.eval ω.1 ω.2)) := Measurable.of_discrete
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ hmeas, hm]
  have hfst : P.map (fun ω ↦ witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2)) =
      (PMF.uniformFintype (Fin 1 → Bool)).toMeasure := by
    have heq : (fun ω : (Fin 100 → Bool) × (Fin 100 → Bool) ↦
        witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2)) =
        Prod.fst ∘ fun ω ↦ (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2),
          witnessProtocol.eval ω.1 ω.2) := rfl
    rw [heq, ← Measure.map_map measurable_fst Measurable.of_discrete, hJ_map,
      pmf_uniformFintype_prod_toMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : P.map (fun ω ↦ witnessProtocol.eval ω.1 ω.2) =
      (PMF.uniformFintype (Unit × (Fin 99 → Bool))).toMeasure := by
    have heq : (fun ω : (Fin 100 → Bool) × (Fin 100 → Bool) ↦
        witnessProtocol.eval ω.1 ω.2) =
        Prod.snd ∘ fun ω ↦ (witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2),
          witnessProtocol.eval ω.1 ω.2) := rfl
    rw [heq, ← Measure.map_map measurable_snd Measurable.of_discrete, hJ_map,
      pmf_uniformFintype_prod_toMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hJ_map, hfst, hsnd, pmf_uniformFintype_prod_toMeasure]

private lemma witness_err_subset :
    {ω : (Fin 100 → Bool) × (Fin 100 → Bool) |
      witnessKeyA ω.1 (witnessProtocol.eval ω.1 ω.2) ≠
        witnessKeyB ω.2 (witnessProtocol.eval ω.1 ω.2)} ⊆
      {ω | 50 ≤ (hammingDiffSet ω.1 ω.2).card} := by
  rintro ⟨a, b⟩ hne
  simp only [Set.mem_ofPred_eq] at hne ⊢
  let est : Fin 100 → Bool := fun i ↦ if hi : i = 0 then b 0 else b i != (a 0 != a i)
  have hest_eq : ∀ i : Fin 100,
      (if hi : i = 0 then b 0 else b i != (witnessProtocol.eval a b).2 (predFin99 i hi)) =
        est i := fun i ↦ by
    by_cases hi : i = 0
    · simp [hi, est]
    · simp only [hi, ↓reduceDIte, est, witnessProtocol_eval, predFin99_succ]
  have hest : ∀ i : Fin 100, (est i = a 0 ↔ a i = b i) := fun i ↦ by
    by_cases hi : i = 0
    · simp only [est, hi, ↓reduceDIte, eq_comm]
    · simp only [est, hi, ↓reduceDIte]
      cases a 0 <;> cases a i <;> cases b i <;> decide
  have hdiff_sub : ∀ i : Fin 100, (est i = true ↔
      if a 0 = false then a i ≠ b i else a i = b i) := fun i ↦ by
    have hi := hest i
    cases ha0 : a 0
    · simp only [ha0, ↓reduceIte] at hi ⊢
      cases he : est i <;> simp [he] at hi <;> simp [hi]
    · simp only [ha0, Bool.true_eq_false, ↓reduceIte] at hi ⊢
      exact hi
  have hcard_eq : (Finset.univ.filter fun i : Fin 100 ↦
      (if hi : i = 0 then b 0 else b i != (witnessProtocol.eval a b).2 (predFin99 i hi)) = true) =
      Finset.univ.filter fun i : Fin 100 ↦ est i = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hest_eq i]
  have hne0 : witnessKeyB b (witnessProtocol.eval a b) 0 ≠ a 0 := fun heq ↦
    hne (by funext i; fin_cases i; exact heq.symm)
  cases ha0 : a 0
  · have htrue : witnessKeyB b (witnessProtocol.eval a b) 0 = true := by
      rw [ha0] at hne0
      exact Bool.eq_true_of_ne_false hne0
    have hcard : 50 ≤ (Finset.univ.filter fun i : Fin 100 ↦ est i = true).card := by
      dsimp only [witnessKeyB] at htrue
      rw [hcard_eq] at htrue
      exact decide_eq_true_eq.mp htrue
    have hflt : (Finset.univ.filter fun i : Fin 100 ↦ est i = true) = hammingDiffSet a b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingDiffSet_def]
      simpa only [ha0, ↓reduceIte] using hdiff_sub i
    rwa [hflt] at hcard
  · have hfalse : witnessKeyB b (witnessProtocol.eval a b) 0 = false := by
      rw [ha0] at hne0
      exact Bool.eq_false_of_ne_true hne0
    have hcard : (Finset.univ.filter fun i : Fin 100 ↦ est i = true).card < 50 := by
      dsimp only [witnessKeyB] at hfalse
      rw [hcard_eq] at hfalse
      exact Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hfalse)
    have hflt : (Finset.univ.filter fun i : Fin 100 ↦ est i = true) =
        Finset.univ \ hammingDiffSet a b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        hammingDiffSet_def, not_ne_iff]
      simpa only [ha0, Bool.true_eq_false, ↓reduceIte] using hdiff_sub i
    have hcomp : (Finset.univ \ hammingDiffSet a b).card = 100 - (hammingDiffSet a b).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hflt, hcomp] at hcard
    have hle := hammingDiff_card_le a b
    omega

private lemma witness_chernoff_num :
    ((7 / 10 : ℝ) + (1 - 7 / 10) * (7 / 3)) ^ 100 / (7 / 3 : ℝ) ^ 50 ≤ 1 / 1000 := by
  have hbase : (7 / 10 : ℝ) + (1 - 7 / 10) * (7 / 3) = 7 / 5 := by norm_num
  have hstep : ((7 / 5 : ℝ) ^ 2) / (7 / 3 : ℝ) = 21 / 25 := by norm_num
  have h4 : (21 / 25 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
  have h12 : ((21 / 25 : ℝ) ^ 4) ^ 12 ≤ (1 / 2 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) h4 12
  have h2 : (21 / 25 : ℝ) ^ 2 ≤ 1 := by norm_num
  calc ((7 / 10 : ℝ) + (1 - 7 / 10) * (7 / 3)) ^ 100 / (7 / 3 : ℝ) ^ 50
      = ((7 / 5 : ℝ) ^ 2) ^ 50 / (7 / 3 : ℝ) ^ 50 := by
        rw [hbase, show (100 : ℕ) = 2 * 50 by rfl, pow_mul]
    _ = (((7 / 5 : ℝ) ^ 2) / (7 / 3 : ℝ)) ^ 50 := (div_pow _ _ _).symm
    _ = ((21 / 25 : ℝ) ^ 4) ^ 12 * (21 / 25 : ℝ) ^ 2 := by
        rw [hstep, show (50 : ℕ) = 4 * 12 + 2 by rfl, pow_add, pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ 12 * 1 := mul_le_mul h12 h2 (by norm_num) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num

/-- Non-vacuous $k = 1$ interactive secret-key witness at $n = 100$ and $p = 7 / 10$: Alice
broadcasts the 99 parity differences $a_0 \oplus a_{j+1}$, keeps $K_A = a_0$ (uniform and
independent of the transcript), and Bob decodes $K_B$ by majority vote over the 100 noisy
estimates of $a_0$, achieving error probability $\le (21 / 25)^{50} \le 1 / 1000$. -/
theorem exists_secretKey_protocol_n100_p07_witness :
    ∃ (k : ℕ) (τ : Type) (_ : Fintype τ) (_ : MeasurableSpace τ)
      (_ : MeasurableSingletonClass τ)
      (d : PublicDiscussion (Fin 100 → Bool) (Fin 100 → Bool) τ)
      (K_A K_B : (Fin 100 → Bool) → τ → (Fin k → Bool)),
      k = 1 ∧
      (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map
          (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) =
        PMF.uniformFintype (Fin k → Bool) ∧
      (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2))
          ⟂ᵢ[(bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure]
        (fun ω ↦ d.eval ω.1 ω.2) ∧
      (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure.real
          {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)} ≤ 1 / 1000 := by
  refine ⟨1, Unit × (Fin 99 → Bool), inferInstance, inferInstance, inferInstance,
    witnessProtocol, witnessKeyA, witnessKeyB, rfl, witness_unif, witness_indep, ?_⟩
  have hchernoff := bsc_chernoff_hammingDiff_le 100 50 (7 / 10) (7 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ((measureReal_mono witness_err_subset).trans hchernoff).trans witness_chernoff_num

end SecretKeyProtocolWitness

end Papers.arxiv_2102_12692

end
