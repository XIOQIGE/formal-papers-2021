module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09925.ErrataCounterexamples
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Direct Refutations of the Literal `≥` Inequality in Theorem 4 and Lemma 2

Larger-alphabet (`Bool × Fin 8`) four-node, two-group correlated sensor witnesses directly
refuting the literal `≥` inequality in the printed multiplicative formulas of Theorem 4
(``, eq. (12)) and Lemma 2 (``,
eq. (14)) of Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`), constructing a Slepian–Wolf
admissible rate allocation `R` with `totalRate R < printedDisjointProductBound` and
`totalRate R < printedDisjointMarkovProductBound` in both nats and base-2 bits.

## Main declarations

- `exists_printedDisjointProductBound_gt_admissible_totalRate`,
  `exists_printedDisjointProductBoundBits_gt_admissible_totalRate`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section V
(``):
- Theorem 4 (``, eq. (12)) and Lemma 2
  (``, eq. (14)):
  `exists_printedDisjointProductBound_gt_admissible_totalRate` (nats) and
  `exists_printedDisjointProductBoundBits_gt_admissible_totalRate` (bits).

## Formalization Notes

When $H(X_{i,1}) > 2$ and $H(X_{i,2} \mid X_{i,1}) > 2$ (`Bool × Fin 8` with
$H(X_{i,1}) = 4 \log 2$ and $H(X_{i,2} \mid X_{i,1}) = 3 \log 2$), the printed product exceeds
the joint entropy ($24 (\log 2)^2 > 14 \log 2$ in nats; $24 > 14$ in bits), directly refuting the
printed `≥` inequality `totalRate R ≥ printed`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

private def largeBaseMeasure : Measure (Bool × Fin 8 × Fin 8) :=
  (PMF.uniformFintype (Bool × Fin 8 × Fin 8)).toMeasure

private instance : IsProbabilityMeasure largeBaseMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

private def largeSrcA : Bool × Fin 8 × Fin 8 → Bool × Fin 8 :=
  fun z ↦ (z.1, z.2.1)

private def largeSrcB : Bool × Fin 8 × Fin 8 → Bool × Fin 8 :=
  fun z ↦ (z.1, z.2.2)

private lemma largeBaseMeasure_singleton (z : Bool × Fin 8 × Fin 8) :
    largeBaseMeasure {z} = (128 : ℝ≥0∞)⁻¹ := by
  rw [largeBaseMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

private lemma shannonEntropyRVReal_largeSrcA :
    shannonEntropyRVReal largeSrcA largeBaseMeasure = 4 * Real.log 2 := by
  have hm : Measurable largeSrcA := Measurable.of_discrete
  have : IsProbabilityMeasure (largeBaseMeasure.map largeSrcA) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsing : ∀ x : Bool × Fin 8,
      (largeBaseMeasure.map largeSrcA) {x} = (Fintype.card (Bool × Fin 8) : ℝ≥0∞)⁻¹ := fun x ↦ by
    have hpre : largeSrcA ⁻¹' {x} =
        ((Finset.univ.image (fun v : Fin 8 ↦ (x.1, x.2, v)) :
          Finset (Bool × Fin 8 × Fin 8)) : Set (Bool × Fin 8 × Fin 8)) := by
      ext ⟨b, u, v⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, largeSrcA]
      exact ⟨fun h ↦ ⟨v, Prod.ext (congrArg Prod.fst h).symm
          (Prod.ext (congrArg Prod.snd h).symm rfl)⟩,
        fun ⟨_, hv'⟩ ↦ Prod.ext (congrArg Prod.fst hv').symm
          (congrArg (fun p : Bool × Fin 8 × Fin 8 ↦ p.2.1) hv').symm⟩
    rw [Measure.map_apply hm (measurableSet_singleton x), hpre, ← sum_measure_singleton]
    have hinj : Function.Injective (fun v : Fin 8 ↦ (x.1, x.2, v)) := fun v₁ v₂ h ↦ by
      simpa using congrArg (fun p : Bool × Fin 8 × Fin 8 ↦ p.2.2) h
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    simp_rw [largeBaseMeasure_singleton]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
    simp; norm_num
  rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff _).mpr hsing,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hcard : ((2 * 8 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  ring

private lemma shannonEntropyRVReal_largeSrcB :
    shannonEntropyRVReal largeSrcB largeBaseMeasure = 4 * Real.log 2 := by
  have hm : Measurable largeSrcB := Measurable.of_discrete
  have : IsProbabilityMeasure (largeBaseMeasure.map largeSrcB) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsing : ∀ x : Bool × Fin 8,
      (largeBaseMeasure.map largeSrcB) {x} = (Fintype.card (Bool × Fin 8) : ℝ≥0∞)⁻¹ := fun x ↦ by
    have hpre : largeSrcB ⁻¹' {x} =
        ((Finset.univ.image (fun u : Fin 8 ↦ (x.1, u, x.2)) :
          Finset (Bool × Fin 8 × Fin 8)) : Set (Bool × Fin 8 × Fin 8)) := by
      ext ⟨b, u, v⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, largeSrcB]
      exact ⟨fun h ↦ ⟨u, Prod.ext (congrArg Prod.fst h).symm
          (Prod.ext rfl (congrArg Prod.snd h).symm)⟩,
        fun ⟨_, hu'⟩ ↦ Prod.ext (congrArg Prod.fst hu').symm
          (congrArg (fun p : Bool × Fin 8 × Fin 8 ↦ p.2.2) hu').symm⟩
    rw [Measure.map_apply hm (measurableSet_singleton x), hpre, ← sum_measure_singleton]
    have hinj : Function.Injective (fun u : Fin 8 ↦ (x.1, u, x.2)) := fun u₁ u₂ h ↦ by
      simpa using congrArg (fun p : Bool × Fin 8 × Fin 8 ↦ p.2.1) h
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    simp_rw [largeBaseMeasure_singleton]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
    simp; norm_num
  rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff _).mpr hsing,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hcard : ((2 * 8 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  ring

private lemma shannonEntropyRVReal_largePair :
    shannonEntropyRVReal (fun z ↦ (largeSrcA z, largeSrcB z)) largeBaseMeasure =
      7 * Real.log 2 := by
  let f : (Bool × Fin 8 × Fin 8) → (Bool × Fin 8) × (Bool × Fin 8) :=
    fun z ↦ (largeSrcA z, largeSrcB z)
  have hinj : Function.Injective f := by
    rintro ⟨b₁, u₁, v₁⟩ ⟨b₂, u₂, v₂⟩ h
    have hb : b₁ = b₂ := by simpa [f, largeSrcA] using congrArg (fun p ↦ p.1.1) h
    have hu : u₁ = u₂ := by simpa [f, largeSrcA] using congrArg (fun p ↦ p.1.2) h
    have hv : v₁ = v₂ := by simpa [f, largeSrcB] using congrArg (fun p ↦ p.2.2) h
    subst hb hu hv
    rfl
  have hmap : largeBaseMeasure.map f =
      ((PMF.uniformFintype (Bool × Fin 8 × Fin 8)).map f).toMeasure :=
    PMF.toMeasure_map f (PMF.uniformFintype (Bool × Fin 8 × Fin 8)) Measurable.of_discrete
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_of_injective _ hinj,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hcard : ((2 * (8 * 8) : ℕ) : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  ring

private lemma condEntropyRVReal_large :
    condEntropyRVReal largeSrcB largeSrcA largeBaseMeasure = 3 * Real.log 2 := by
  have hjoint := shannonEntropyRVReal_prod_eq_left
    (Measurable.of_discrete : Measurable largeSrcA).aemeasurable
    (Measurable.of_discrete : Measurable largeSrcB).aemeasurable
    (P := largeBaseMeasure)
  rw [shannonEntropyRVReal_largePair, shannonEntropyRVReal_largeSrcA] at hjoint
  linarith

private lemma mutualInfoRV_large :
    (mutualInfoRV largeSrcA largeSrcB largeBaseMeasure).toReal = Real.log 2 := by
  rw [mutualInfoRV_comm (Measurable.of_discrete : Measurable largeSrcA).aemeasurable
      (Measurable.of_discrete : Measurable largeSrcB).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (Measurable.of_discrete : Measurable largeSrcB).aemeasurable
      (Measurable.of_discrete : Measurable largeSrcA).aemeasurable,
    shannonEntropyRVReal_largeSrcB, condEntropyRVReal_large]
  ring

private lemma iIndepFun_two_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {β : Fin 2 → Type*}
    [∀ i, MeasurableSpace (β i)] {Y : ∀ i : Fin 2, Ω → β i} {P : Measure Ω}
    [IsProbabilityMeasure P] (h01 : Y 0 ⟂ᵢ[P] Y 1) : iIndepFun Y P := by
  rw [iIndepFun_iff]
  intro s f' hf'
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hs : s = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs
    rw [show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), f' i) = f' 0 ∩ f' 1 by ext ω; simp,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact h01.meas_inter (hf' 0 (by simp)) (hf' 1 (by simp))
  · have hs : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp
  · have hs : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp
  · have hs : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp

private lemma isDiscreteMarkovChain_two_of_card {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : n = 2) {β : Fin n → Type*} [∀ j, MeasurableSpace (β j)] {Y : ∀ j : Fin n, Ω → β j}
    (hY : ∀ j, Measurable (Y j)) {P : Measure Ω} [IsFiniteMeasure P] :
    IsDiscreteMarkovChain Y P := by
  subst hn
  rw [isDiscreteMarkovChain_iff]
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 0) = ∅ := by ext j; simp
  rw [hfilt, Finset.coe_empty, blockCondIndep_iff, blockSigma_empty]
  exact subsigmaCondIndep_bot_right _ _ (blockSigma_le _ fun j _ ↦ hY j)

private lemma shannonEntropyRVReal_comp {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α] [MeasurableSpace α] {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π)
    {f : Ω' → α} (hf : Measurable f) :
    shannonEntropyRVReal (f ∘ π) P = shannonEntropyRVReal f (P.map π) := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, ← Measure.map_map hf hπ]

private lemma mutualInfoRV_comp_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {π : Ω → Ω'}
    (hπ : Measurable π) {f : Ω' → α} (hf : Measurable f) {g : Ω' → β} (hg : Measurable g) :
    mutualInfoRV (f ∘ π) (g ∘ π) P = mutualInfoRV f g (P.map π) := by
  rw [mutualInfoRV_def, mutualInfoRV_def,
    show (fun ω ↦ ((f ∘ π) ω, (g ∘ π) ω)) = (fun z ↦ (f z, g z)) ∘ π from rfl,
    ← Measure.map_map (hf.prodMk hg) hπ]

private lemma condEntropyRVReal_comp_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π) {f : Ω' → α} (hf : Measurable f)
    {g : Ω' → β} (hg : Measurable g) :
    condEntropyRVReal (f ∘ π) (g ∘ π) P = condEntropyRVReal f g (P.map π) := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    show (fun ω ↦ ((f ∘ π) ω, (g ∘ π) ω)) = (fun z ↦ (f z, g z)) ∘ π from rfl,
    ← Measure.map_map (hf.prodMk hg) hπ]

/-- **Direct refutation of the literal `≥` inequality in Theorem 4 and Lemma 2 (nats)**: on a
four-node, two-group correlated sensor network `(P, X, T)` with alphabet `Bool × Fin 8`
(`H(X 0) = H(X 2) = 4 log 2 > 2`, `H(X 1 | X 0) = H(X 3 | X 2) = 3 log 2 > 2`,
`I(X 0; X 1) = I(X 2; X 3) = log 2 > 0`) satisfying `IsDisjointMarkovGrouping X P T`, there exists
a Slepian–Wolf admissible rate allocation `R` with `totalRate R = 14 log 2`, strictly smaller than
both `printedDisjointProductBound = 24 (log 2)^2` and
`printedDisjointMarkovProductBound = 24 (log 2)^2`. -/
theorem exists_printedDisjointProductBound_gt_admissible_totalRate :
    ∃ (P : Measure ((Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8)))
      (X : ∀ _ : Fin 4, (Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8) → Bool × Fin 8)
      (T : Fin 2 → Finset (Fin 4)) (hGM : IsDisjointMarkovGrouping X P T),
      IsProbabilityMeasure P ∧ (∀ m, Measurable (X m)) ∧
      T 0 = {0, 1} ∧ T 1 = {2, 3} ∧
      0 < (mutualInfoRV (X 0) (X 1) P).toReal ∧
      0 < (mutualInfoRV (X 2) (X 3) P).toReal ∧
      0 < condEntropyRVReal (X 1) (X 0) P ∧
      0 < condEntropyRVReal (X 3) (X 2) P ∧
      ∃ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P R ∧
        totalRate R < printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty ∧
        totalRate R < printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty := by
  let P : Measure ((Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8)) :=
    largeBaseMeasure.prod largeBaseMeasure
  let X : ∀ _ : Fin 4, (Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8) → Bool × Fin 8 :=
    fun m ↦ match m with
      | ⟨0, _⟩ => largeSrcA ∘ Prod.fst
      | ⟨1, _⟩ => largeSrcB ∘ Prod.fst
      | ⟨2, _⟩ => largeSrcA ∘ Prod.snd
      | ⟨3, _⟩ => largeSrcB ∘ Prod.snd
  let T : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  have hX : ∀ m, Measurable (X m) := fun _ ↦ Measurable.of_discrete
  have hT0 : T 0 = {0, 1} := rfl
  have hT1 : T 1 = {2, 3} := by simp [T]
  have hne : ∀ i : Fin 2, (T i).Nonempty := fun i ↦ by fin_cases i <;> decide
  have hdisj : Pairwise (Disjoint on T) := fun i j hij ↦ by
    dsimp only [Function.onFun]
    fin_cases i <;> fin_cases j <;> simp_all [T]
  have hcov : Finset.univ.biUnion T = Finset.univ := by ext m; fin_cases m <;> decide
  have hind : iIndepFun (fun i : Fin 2 ↦ coordBlock X (T i)) P := by
    let φ₀ : (Bool × Fin 8 × Fin 8) → (∀ _ : ↥(T 0), Bool × Fin 8) := fun z m ↦
      if m.1 = 0 then largeSrcA z else largeSrcB z
    let φ₁ : (Bool × Fin 8 × Fin 8) → (∀ _ : ↥(T 1), Bool × Fin 8) := fun z m ↦
      if m.1 = 2 then largeSrcA z else largeSrcB z
    have hcomp0 : coordBlock X (T 0) = φ₀ ∘ Prod.fst := by
      funext ω ⟨m, hm⟩; rw [hT0] at hm; fin_cases m <;> simp_all [coordBlock_apply, φ₀, X]
    have hcomp1 : coordBlock X (T 1) = φ₁ ∘ Prod.snd := by
      funext ω ⟨m, hm⟩; rw [hT1] at hm; fin_cases m <;> simp_all [coordBlock_apply, φ₁, X]
    refine iIndepFun_two_of_indepFun ?_
    rw [hcomp0, hcomp1]
    exact (indepFun_prod measurable_id measurable_id).comp
      Measurable.of_discrete Measurable.of_discrete
  have hMC : ∀ i : Fin 2, IsDiscreteMarkovChain (groupSources X (T i)) P := fun i ↦ by
    have hcard : (T i).card = 2 := by fin_cases i <;> decide
    exact isDiscreteMarkovChain_two_of_card hcard (measurable_groupSources hX (T i))
  have hG : IsDisjointGrouping X P T :=
    (isDisjointGrouping_iff X P T).mpr ⟨hne, hdisj, hcov, hind⟩
  have hGM : IsDisjointMarkovGrouping X P T := (isDisjointMarkovGrouping_iff X P T).mpr ⟨hG, hMC⟩
  have hfst : P.map Prod.fst = largeBaseMeasure := by
    change (largeBaseMeasure.prod largeBaseMeasure).map Prod.fst = largeBaseMeasure
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : P.map Prod.snd = largeBaseMeasure := by
    change (largeBaseMeasure.prod largeBaseMeasure).map Prod.snd = largeBaseMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h0 : shannonEntropyRVReal (X 0) P = 4 * Real.log 2 := by
    change shannonEntropyRVReal (largeSrcA ∘ Prod.fst) P = 4 * Real.log 2
    rw [shannonEntropyRVReal_comp measurable_fst Measurable.of_discrete, hfst,
      shannonEntropyRVReal_largeSrcA]
  have h2 : shannonEntropyRVReal (X 2) P = 4 * Real.log 2 := by
    change shannonEntropyRVReal (largeSrcA ∘ Prod.snd) P = 4 * Real.log 2
    rw [shannonEntropyRVReal_comp measurable_snd Measurable.of_discrete, hsnd,
      shannonEntropyRVReal_largeSrcA]
  have h10 : condEntropyRVReal (X 1) (X 0) P = 3 * Real.log 2 := by
    change condEntropyRVReal (largeSrcB ∘ Prod.fst) (largeSrcA ∘ Prod.fst) P = 3 * Real.log 2
    rw [condEntropyRVReal_comp_map measurable_fst Measurable.of_discrete Measurable.of_discrete,
      hfst, condEntropyRVReal_large]
  have h32 : condEntropyRVReal (X 3) (X 2) P = 3 * Real.log 2 := by
    change condEntropyRVReal (largeSrcB ∘ Prod.snd) (largeSrcA ∘ Prod.snd) P = 3 * Real.log 2
    rw [condEntropyRVReal_comp_map measurable_snd Measurable.of_discrete Measurable.of_discrete,
      hsnd, condEntropyRVReal_large]
  have hmi01 : 0 < (mutualInfoRV (X 0) (X 1) P).toReal := by
    change 0 < (mutualInfoRV (largeSrcA ∘ Prod.fst) (largeSrcB ∘ Prod.fst) P).toReal
    rw [mutualInfoRV_comp_map measurable_fst Measurable.of_discrete Measurable.of_discrete, hfst,
      mutualInfoRV_large]
    exact Real.log_pos one_lt_two
  have hmi23 : 0 < (mutualInfoRV (X 2) (X 3) P).toReal := by
    change 0 < (mutualInfoRV (largeSrcA ∘ Prod.snd) (largeSrcB ∘ Prod.snd) P).toReal
    rw [mutualInfoRV_comp_map measurable_snd Measurable.of_discrete Measurable.of_discrete, hsnd,
      mutualInfoRV_large]
    exact Real.log_pos one_lt_two
  have hce10_pos : 0 < condEntropyRVReal (X 1) (X 0) P := by
    rw [h10]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hce32_pos : 0 < condEntropyRVReal (X 3) (X 2) P := by
    rw [h32]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  let R : Fin 4 → ℝ := disjointCornerPoint X P T hGM.isDisjointGrouping.biUnion_eq
  have hR_adm : IsSlepianWolfAdmissible X P R :=
    isSlepianWolfAdmissible_disjointCornerPoint X P (fun m ↦ (hX m).aemeasurable) T
      hGM.isDisjointGrouping.biUnion_eq
  have hp0 := pair_condEntropy_sum_eq X P hX (by decide : (0 : Fin 4) < 1) hT0
    (hGM.isDisjointGrouping.nonempty 0)
  have hp1 := pair_condEntropy_sum_eq X P hX (by decide : (2 : Fin 4) < 3) hT1
    (hGM.isDisjointGrouping.nonempty 1)
  have hR_tot : totalRate R = 14 * Real.log 2 := by
    rw [totalRate_disjointCornerPoint X P (fun m ↦ (hX m).aemeasurable) T
        hGM.isDisjointGrouping.nonempty hGM.isDisjointGrouping.pairwise_disjoint
        hGM.isDisjointGrouping.biUnion_eq,
      disjointTotalRateBound_apply, Fin.sum_univ_two, hp0.1, hp0.2.1, hp1.1, hp1.2.1,
      h0, h2, h10, h32]
    ring
  have hprod_eq :
      printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty =
        24 * (Real.log 2) ^ 2 := by
    rw [printedDisjointProductBound_apply, Fin.sum_univ_two, hp0.1, hp0.2.1, hp1.1, hp1.2.1,
      h0, h2, h10, h32]
    ring
  have hmarkov_eq :
      printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty =
        24 * (Real.log 2) ^ 2 := by
    rw [printedDisjointMarkovProductBound_apply, Fin.sum_univ_two, hp0.1, hp0.2.2, hp1.1, hp1.2.2,
      h0, h2, h10, h32]
    ring
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp7 : Real.exp 7 < (2 : ℝ) ^ 12 := by
    calc Real.exp 7 = Real.exp ((7 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 7 := Real.exp_nat_mul 1 7
      _ < (3 : ℝ) ^ 7 := by gcongr
      _ < (2 : ℝ) ^ 12 := by norm_num
  have hlog2_gt : 7 < 12 * Real.log 2 := by
    have hlt := Real.log_lt_log (Real.exp_pos 7) hexp7
    rw [Real.log_exp, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hineq : 14 * Real.log 2 < 24 * (Real.log 2) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hlog2_gt (mul_pos zero_lt_two (Real.log_pos one_lt_two))
    linarith
  exact ⟨P, X, T, hGM, inferInstance, hX, hT0, hT1, hmi01, hmi23, hce10_pos, hce32_pos, R, hR_adm,
    by rw [hR_tot, hprod_eq]; exact hineq, by rw [hR_tot, hmarkov_eq]; exact hineq⟩

/-- **Direct refutation of the literal `≥` inequality in Theorem 4 and Lemma 2 (base-2 bits)**:
using the same four-node, two-group correlated sensor network `(P, X, T)` on alphabet
`Bool × Fin 8`, there exists a Slepian–Wolf admissible base-2 bit-rate allocation `R` with
`totalRate R = 14`, strictly smaller than `printedDisjointProductBoundBits = 24` and
`printedDisjointMarkovProductBoundBits = 24`. -/
theorem exists_printedDisjointProductBoundBits_gt_admissible_totalRate :
    ∃ (P : Measure ((Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8)))
      (X : ∀ _ : Fin 4, (Bool × Fin 8 × Fin 8) × (Bool × Fin 8 × Fin 8) → Bool × Fin 8)
      (T : Fin 2 → Finset (Fin 4)) (hGM : IsDisjointMarkovGrouping X P T),
      IsProbabilityMeasure P ∧ (∀ m, Measurable (X m)) ∧
      T 0 = {0, 1} ∧ T 1 = {2, 3} ∧
      0 < (mutualInfoRV (X 0) (X 1) P).toReal ∧
      0 < (mutualInfoRV (X 2) (X 3) P).toReal ∧
      0 < condEntropyRVReal (X 1) (X 0) P ∧
      0 < condEntropyRVReal (X 3) (X 2) P ∧
      ∃ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧
        totalRate R < printedDisjointProductBoundBits X P T hGM.isDisjointGrouping.nonempty ∧
        totalRate R <
          printedDisjointMarkovProductBoundBits X P T hGM.isDisjointGrouping.nonempty := by
  obtain ⟨P, X, T, hGM, hP, hX, hT0, hT1, hmi01, hmi23, hce10, hce32, R, hRadm, hlt1, hlt2⟩ :=
    exists_printedDisjointProductBound_gt_admissible_totalRate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hinv_gt : 1 < (Real.log 2)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hlog2]
    linarith
  have hprod_nn : 0 ≤ printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty := by
    rw [printedDisjointProductBound_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (shannonEntropyReal_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ condEntropyRVReal_nonneg _ _ _)
  have hmarkov_nn :
      0 ≤ printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty := by
    rw [printedDisjointMarkovProductBound_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (shannonEntropyReal_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ condEntropyRVReal_nonneg _ _ _)
  have hprod_bits :
      printedDisjointProductBoundBits X P T hGM.isDisjointGrouping.nonempty =
        (Real.log 2)⁻¹ *
          ((Real.log 2)⁻¹ * printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty) := by
    rw [printedDisjointProductBoundBits_apply, printedDisjointProductBound_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [shannonEntropyRVBits_apply, condEntropyRVBits_apply, ← Finset.mul_sum]
    ring
  have hmarkov_bits :
      printedDisjointMarkovProductBoundBits X P T hGM.isDisjointGrouping.nonempty =
        (Real.log 2)⁻¹ *
          ((Real.log 2)⁻¹ *
            printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty) := by
    rw [printedDisjointMarkovProductBoundBits_apply, printedDisjointMarkovProductBound_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [shannonEntropyRVBits_apply, condEntropyRVBits_apply, ← Finset.mul_sum]
    ring
  let R_bits : Fin 4 → ℝ := (Real.log 2)⁻¹ • R
  have hR_adm_bits : IsSlepianWolfAdmissible X P (Real.log 2 • R_bits) := by
    have hsmul : Real.log 2 • R_bits = R := by
      ext i; simp [R_bits, smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  refine ⟨P, X, T, hGM, hP, hX, hT0, hT1, hmi01, hmi23, hce10, hce32, R_bits, hR_adm_bits, ?_, ?_⟩
  · calc totalRate R_bits = (Real.log 2)⁻¹ * totalRate R := totalRate_smul _ _
      _ < (Real.log 2)⁻¹ * printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty :=
        mul_lt_mul_of_pos_left hlt1 hinv_pos
      _ = 1 * ((Real.log 2)⁻¹ *
          printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty) := by ring
      _ ≤ (Real.log 2)⁻¹ * ((Real.log 2)⁻¹ *
          printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty) :=
        mul_le_mul_of_nonneg_right hinv_gt.le (mul_nonneg hinv_pos.le hprod_nn)
      _ = printedDisjointProductBoundBits X P T hGM.isDisjointGrouping.nonempty := hprod_bits.symm
  · calc totalRate R_bits = (Real.log 2)⁻¹ * totalRate R := totalRate_smul _ _
      _ < (Real.log 2)⁻¹ *
          printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty :=
        mul_lt_mul_of_pos_left hlt2 hinv_pos
      _ = 1 * ((Real.log 2)⁻¹ *
          printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty) := by ring
      _ ≤ (Real.log 2)⁻¹ * ((Real.log 2)⁻¹ *
          printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty) :=
        mul_le_mul_of_nonneg_right hinv_gt.le (mul_nonneg hinv_pos.le hmarkov_nn)
      _ = printedDisjointMarkovProductBoundBits X P T hGM.isDisjointGrouping.nonempty :=
        hmarkov_bits.symm

end Papers.arxiv_2104_09925

end
