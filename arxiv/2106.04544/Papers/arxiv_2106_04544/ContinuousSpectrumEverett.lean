module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.EverettLimiting

@[expose] public section

namespace Papers.arxiv_2106_04544

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal InnerProductSpace LinearPMap

universe u v

variable {I : Type u}

section ContinuousSpectrumEverett

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Stagewise spectral probabilities, counting Loeb measure, and product Loeb measure -/

/-- Effective stage dimension `max (finrank ℂ (H_hyp.stage i)) 1`. -/
noncomputable def effStageDim {U : Ultrafilter I} (H_hyp : HyperfiniteSubspace U H) (i : I) : ℕ :=
  max (Module.finrank ℂ (H_hyp.stage i)) 1

lemma one_le_effStageDim {U : Ultrafilter I} (H_hyp : HyperfiniteSubspace U H) (i : I) :
    1 ≤ effStageDim H_hyp i :=
  le_max_right _ _

/-- Stagewise `k`-th eigenvalue of `A_hyp` (defaulting to `0` out of range). -/
noncomputable def stageEigenval {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) (i : I) (k : ℕ) : ℝ := by
  classical
  exact if h : FiniteDimensional ℂ (H_hyp.stage i) ∧ (A_hyp.op i).IsSymmetric then
    have : FiniteDimensional ℂ (H_hyp.stage i) := h.1
    if hk : k < Module.finrank ℂ (H_hyp.stage i) then
      h.2.eigenvalues rfl ⟨k, hk⟩
    else 0
  else 0

/-- Stagewise normalized Born spectral probabilities of a nearstandard state `φ` on
`Fin (effStageDim H_hyp i)` (falling back to point mass at `0` on degenerate stages). -/
noncomputable def stageSpecProb {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (i : I) (k : ℕ) : ℝ := by
  classical
  let φ_fin : finSubmodule H_hyp := ⟨φ, hx.1, hx.isFiniteNorm⟩
  exact if h : FiniteDimensional ℂ (H_hyp.stage i) ∧ (A_hyp.op i).IsSymmetric then
    have : FiniteDimensional ℂ (H_hyp.stage i) := h.1
    if hv : vecGermRep φ_fin i ∈ H_hyp.stage i then
      if _hnz : ‖(⟨vecGermRep φ_fin i, hv⟩ : H_hyp.stage i)‖ ≠ 0 then
        if hk : k < Module.finrank ℂ (H_hyp.stage i) then
          ‖(h.2.eigenvectorBasis rfl).repr ⟨vecGermRep φ_fin i, hv⟩ ⟨k, hk⟩‖ ^ 2 /
            ‖(⟨vecGermRep φ_fin i, hv⟩ : H_hyp.stage i)‖ ^ 2
        else 0
      else if k = 0 then 1 else 0
    else if k = 0 then 1 else 0
  else if k = 0 then 1 else 0

lemma stageSpecProb_nonneg {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (i : I) (k : ℕ) :
    0 ≤ stageSpecProb A_hyp hx i k := by
  dsimp only [stageSpecProb]
  split_ifs <;> positivity

lemma stageSpecProb_sum_eq_one {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (i : I) :
    ∑ k ∈ Finset.range (effStageDim H_hyp i), stageSpecProb A_hyp hx i k = 1 := by
  dsimp only [stageSpecProb, effStageDim]
  split_ifs with h hv hnz
  · have : FiniteDimensional ℂ (H_hyp.stage i) := h.1
    set n := Module.finrank ℂ (H_hyp.stage i)
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      have hsub : Subsingleton (H_hyp.stage i) := Module.finrank_zero_iff.mp h0'
      exact hnz (by simp [Subsingleton.elim (⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ :
        H_hyp.stage i) 0])
    have hmax : max n 1 = n := max_eq_left hn_pos
    rw [hmax]
    have hsum_range :
        (∑ k ∈ Finset.range n,
          if hk : k < n then
            ‖(h.2.eigenvectorBasis rfl).repr
              ⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ ⟨k, hk⟩‖ ^ 2 /
              ‖(⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ : H_hyp.stage i)‖ ^ 2
          else 0) =
        ∑ k : Fin n,
          ‖(h.2.eigenvectorBasis rfl).repr
            ⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ k‖ ^ 2 /
            ‖(⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ : H_hyp.stage i)‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt k.2)
    rw [hsum_range, ← Finset.sum_div]
    have hb := orthonormalBasis_norm_sum_sq (h.2.eigenvectorBasis rfl)
      (fun k ↦ (h.2.eigenvectorBasis rfl).repr
        ⟨vecGermRep ⟨φ, hx.1, hx.isFiniteNorm⟩ i, hv⟩ k)
    rw [(h.2.eigenvectorBasis rfl).sum_repr] at hb
    rw [← hb, div_self (pow_ne_zero 2 hnz)]
  · have h1 : 0 ∈ Finset.range (max (Module.finrank ℂ (H_hyp.stage i)) 1) :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    simp [Finset.sum_ite_eq', h1]
  · have h1 : 0 ∈ Finset.range (max (Module.finrank ℂ (H_hyp.stage i)) 1) :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    simp [Finset.sum_ite_eq', h1]
  · have h1 : 0 ∈ Finset.range (max (Module.finrank ℂ (H_hyp.stage i)) 1) :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    simp [Finset.sum_ite_eq', h1]

/-- Normalized hypernatural length `max (K i) 1`. -/
def effLen (K : I → ℕ) (i : I) : ℕ :=
  max (K i) 1

lemma one_le_effLen (K : I → ℕ) (i : I) : 1 ≤ effLen K i :=
  le_max_right _ _

/-- Loeb counting measure `η_L^K` on `[0, K)` inside `*ℕ`. -/
noncomputable def etaLoebMeasure (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete)
    (K : I → ℕ) :
    @Measure (Germ U.toFilter ℕ) (loebMeasurableSpace U ℕ) :=
  loebFintypeMeasure U hU (fun i ↦ Finset.range (effLen K i))
    (fun i _ ↦ 1 / (effLen K i : ℝ))
    (fun _ _ ↦ by positivity)
    (fun i ↦ by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpos : (effLen K i : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_effLen K i))
      field_simp [hpos])

/-- Embed a finite `effLen K i`-tuple `y : Fin (effLen K i) → Fin (effStageDim H_hyp i)` into
`ℕ → ℕ` by padding with `0` beyond `effLen K i`. -/
def padIndexSeq {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H} {K : I → ℕ} {i : I}
    (y : Fin (effLen K i) → Fin (effStageDim H_hyp i)) : ℕ → ℕ :=
  fun j ↦ if hj : j < effLen K i then (y ⟨j, hj⟩).1 else 0

/-- Stagewise finite support `I_i^{K_i}` of padded eigenvalue-index sequences. -/
noncomputable def seqIndexSupport {U : Ultrafilter I} (H_hyp : HyperfiniteSubspace U H)
    (K : I → ℕ) (i : I) : Finset (ℕ → ℕ) := by
  classical
  exact Finset.univ.image (padIndexSeq (H_hyp := H_hyp) (K := K) (i := i))

/-- Stagewise product weight `∏_{j < K_i} stageSpecProb(y(j))` on `ℕ → ℕ`. -/
noncomputable def seqIndexProdWeight {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (K : I → ℕ) (i : I) (y : ℕ → ℕ) : ℝ :=
  ∏ j : Fin (effLen K i), stageSpecProb A_hyp hx i (y j.1)

lemma seqIndexSupport_sum {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (K : I → ℕ) (i : I) :
    ∑ y ∈ seqIndexSupport H_hyp K i, seqIndexProdWeight A_hyp hx K i y = 1 := by
  classical
  dsimp only [seqIndexSupport]
  rw [Finset.sum_image]
  · have heq : ∀ y : Fin (effLen K i) → Fin (effStageDim H_hyp i),
        seqIndexProdWeight A_hyp hx K i (padIndexSeq y) =
          ∏ j : Fin (effLen K i), stageSpecProb A_hyp hx i (y j).1 := by
      intro y
      dsimp only [seqIndexProdWeight]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [padIndexSeq]
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt j.2)
    simp_rw [heq]
    have hsum1 : ∑ k : Fin (effStageDim H_hyp i), stageSpecProb A_hyp hx i k.1 = 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact stageSpecProb_sum_eq_one A_hyp hx i
    exact prod_weight_sum_eq_one (fun k : Fin (effStageDim H_hyp i) ↦ stageSpecProb A_hyp hx i k.1)
      hsum1
  · intro y₁ _ y₂ _ hxy
    ext j
    have h := congrFun hxy j.1
    dsimp only [padIndexSeq] at h
    split_ifs at h with hlt
    · exact h
    · exact False.elim (hlt j.2)

/-- Loeb product probability measure `ζ_L^{K, φ}` on `I^K` (`main.tex:480`). -/
noncomputable def zetaLoebMeasure (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} (A_hyp : InternalSelfAdjointOp H_hyp)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ) (K : I → ℕ) :
    @Measure (Germ U.toFilter (ℕ → ℕ)) (loebMeasurableSpace U (ℕ → ℕ)) :=
  loebFintypeMeasure U hU (seqIndexSupport H_hyp K) (seqIndexProdWeight A_hyp hx K)
    (fun i y ↦ Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1))
    (seqIndexSupport_sum A_hyp hx K)

/-- Internal stagewise hit set `{j < effLen K i : stageEigenval A_hyp i (y_i j) ∈ E_i}` inside
`*ℕ`. -/
def internalEigenHitSet {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) (K : I → ℕ) (y : I → ℕ → ℕ) (E : I → Set ℝ) :
    U.InternalSet ℕ :=
  ((fun i ↦ {j : ℕ | j < effLen K i ∧ stageEigenval A_hyp i (y i j) ∈ E i}) : U.InternalSet ℕ)

/-- Internal index interval `[0, effLen K)` inside `*ℕ`. -/
def internalIndexInterval (U : Ultrafilter I) (K : I → ℕ) : U.InternalSet ℕ :=
  ((fun i ↦ {k : ℕ | k < effLen K i}) : U.InternalSet ℕ)

/-- Stagewise eigenvalue map `j ↦ λ_{y(j)}` lifted to `*ℕ → *ℝ`. -/
noncomputable def internalTrajEigenval {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) (y : Germ U.toFilter (ℕ → ℕ))
    (j : Germ U.toFilter ℕ) : Germ U.toFilter ℝ :=
  ((fun i ↦ stageEigenval A_hyp i (Quot.out y i (Quot.out j i))) : Germ U.toFilter ℝ)

/-- The set `X_{F, K, y} = {j ∈ [0, K) : λ_{y(j)} ∈ st⁻¹(F)}` of trials along trajectory `y`
whose observed eigenvalues have standard part in `F ⊆ ℝ` (`main.tex:480`). -/
noncomputable def everettHitSet {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) (F : Set ℝ) (K : I → ℕ)
    (y : Germ U.toFilter (ℕ → ℕ)) : Set (Germ U.toFilter ℕ) :=
  Ultrafilter.InternalSet.toSet U (internalIndexInterval U K) ∩
    (internalTrajEigenval A_hyp y) ⁻¹' (stdPartPreimage U F)

/-! ### Compact exhaustion of `st⁻¹(C)` and Loeb measurability of `X_{F, K, y}` -/

lemma stdPartPreimage_isCompact_eq_iInter_thickening (U : Ultrafilter I)
    (hU : U.toFilter.IsCountablyIncomplete) {C : Set ℝ} (hC : IsCompact C) :
    stdPartPreimage U C =
      ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U
        ((fun _ : I ↦ Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C) : U.InternalSet ℝ) := by
  classical
  ext r
  refine Germ.inductionOn r fun f ↦ ?_
  rw [stdPartPreimage_def]
  simp only [Set.mem_ofPred_eq, Set.mem_iInter,
    Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨t, htC, hclose⟩ m
    rw [infinitesimallyClose_real_const_iff] at hclose
    have hm_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    filter_upwards [hclose (1 / ((m + 1 : ℕ) : ℝ)) hm_pos] with i hi
    refine ⟨t, htC, ?_⟩
    simpa [Real.dist_eq] using hi
  · intro hall
    by_cases hC_ne : C.Nonempty
    · obtain ⟨x₀, hx₀C⟩ := hC_ne
      obtain ⟨κ, hκ⟩ := (isCountablyIncomplete_iff_exists_tendsto_atTop U).mp hU
      let A : ℕ → Set I := fun m ↦
        {i : I | ∃ x ∈ C, dist (f i) x < 1 / ((m + 1 : ℕ) : ℝ)}
      have hA_mem : ∀ m : ℕ, A m ∈ U.toFilter := hall
      let B : ℕ → I → Prop :=
        Nat.rec (fun i ↦ i ∈ A 0) (fun m prev i ↦ prev i ∧ i ∈ A (m + 1))
      have hB_mem : ∀ m : ℕ, {i : I | B m i} ∈ U.toFilter := by
        intro m
        induction m with
        | zero => exact hA_mem 0
        | succ m ih => exact Filter.inter_mem ih (hA_mem (m + 1))
      have hB_anti : ∀ {m n : ℕ}, m ≤ n → ∀ i : I, B n i → B m i := by
        intro m n hmn
        induction hmn with
        | refl => intro _ h; exact h
        | step _ ih => intro i hi; exact ih i hi.1
      have hB_sub_A : ∀ (m : ℕ) (i : I), B m i → i ∈ A m := by
        intro m i hm
        cases m with
        | zero => exact hm
        | succ m => exact hm.2
      let N_idx : I → ℕ := fun i ↦
        (Finset.range (κ i + 1)).sup fun m ↦ @ite ℕ (B m i) (Classical.propDecidable _) m 0
      have hB_N : ∀ (i : I), B 0 i → B (N_idx i) i := by
        intro i hi0
        dsimp only [N_idx]
        refine Finset.sup_induction (p := fun k ↦ B k i) hi0 (fun a ha b hb ↦ ?_) (fun m _ ↦ ?_)
        · by_cases hab : a ≤ b
          · rwa [Nat.max_eq_right hab]
          · rwa [Nat.max_eq_left (Nat.le_of_not_ge hab)]
        · rcases Classical.em (B m i) with hm' | hm'
          · simp only [hm', ite_true]
          · simp only [hm', ite_false]
            exact hi0
      have hN_in_A : ∀ (i : I), B 0 i → i ∈ A (N_idx i) := fun i hi0 ↦
        hB_sub_A (N_idx i) i (hB_N i hi0)
      let g : I → ℝ := fun i ↦
        @dite ℝ (B 0 i) (Classical.propDecidable _) (fun hi ↦ (hN_in_A i hi).choose)
          (fun _ ↦ x₀)
      have hg_mem : ∀ i : I, g i ∈ C := by
        intro i
        dsimp only [g]
        rcases Classical.em (B 0 i) with hi | hi
        · simp only [hi, dite_true]
          exact (hN_in_A i hi).choose_spec.1
        · simp only [hi, dite_false]
          exact hx₀C
      have hg_dist : ∀ (i : I) (hi : B 0 i), dist (f i) (g i) < 1 / ((N_idx i + 1 : ℕ) : ℝ) := by
        intro i hi
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact (hN_in_A i hi).choose_spec.2
      have hC_map : C ∈ Filter.map g U.toFilter := by
        change ∀ᶠ i in U.toFilter, g i ∈ C
        filter_upwards with i
        exact hg_mem i
      obtain ⟨t, htC, ht_lim⟩ :=
        hC.ultrafilter_le_nhds (U.map g) (Filter.le_principal_iff.mpr hC_map)
      refine ⟨t, htC, (infinitesimallyClose_real_const_iff U f t).mpr ?_⟩
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      have hm' : 1 / ((m + 1 : ℕ) : ℝ) < ε / 2 := by
        simpa [Nat.cast_add, Nat.cast_one] using hm
      have hgt : ∀ᶠ i in U.toFilter, dist (g i) t < ε / 2 :=
        Metric.tendsto_nhds.mp ht_lim (ε / 2) (half_pos hε)
      filter_upwards [hB_mem m, tendsto_atTop.mp hκ m, hgt] with i him hκm hgti
      have hi0 : B 0 i := hB_anti (Nat.zero_le m) i him
      have hmN : m ≤ N_idx i := by
        have hle1 : (@ite ℕ (B m i) (Classical.propDecidable _) m 0) ≤ N_idx i :=
          Finset.le_sup (f := fun m ↦ @ite ℕ (B m i) (Classical.propDecidable _) m 0)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hκm))
        simp only [him, ite_true] at hle1
        exact hle1
      have hfg_i : dist (f i) (g i) < ε / 2 := by
        refine (hg_dist i hi0).trans ((div_le_div_of_nonneg_left zero_le_one (by positivity)
          ?_).trans_lt hm')
        exact_mod_cast Nat.succ_le_succ hmN
      have htri : dist (f i) t < ε := by
        linarith [dist_triangle (f i) (g i) t]
      simpa [Real.dist_eq] using htri
    · obtain ⟨i, x, hxC, _⟩ := (hall 0).exists
      exact False.elim (hC_ne ⟨x, hxC⟩)

lemma measurableSet_internalSet (U : Ultrafilter I) {α : Type*} (E : U.InternalSet α) :
    @MeasurableSet (Germ U.toFilter α) (loebMeasurableSpace U α)
      (Ultrafilter.InternalSet.toSet U E) :=
  MeasurableSpace.measurableSet_generateFrom ⟨E, rfl⟩

lemma stdPartPreimage_isClosed_eq_iUnion_isCompact (U : Ultrafilter I)
    {C : Set ℝ} (_hC : IsClosed C) :
    stdPartPreimage U C =
      ⋃ N : ℕ, stdPartPreimage U (C ∩ Metric.closedBall 0 ((N + 1 : ℕ) : ℝ)) := by
  ext r
  rw [stdPartPreimage_def]
  simp only [stdPartPreimage_def, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Metric.mem_closedBall, Real.dist_eq, sub_zero]
  constructor
  · rintro ⟨t, htC, hclose⟩
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    refine ⟨N, t, ⟨htC, ?_⟩, hclose⟩
    have hlt : |t| < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact hlt.le
  · rintro ⟨N, t, ⟨htC, _⟩, hclose⟩
    exact ⟨t, htC, hclose⟩

lemma measurable_internalTrajEigenval (U : Ultrafilter I)
    {H_hyp : HyperfiniteSubspace U H} (A_hyp : InternalSelfAdjointOp H_hyp)
    (y : Germ U.toFilter (ℕ → ℕ)) :
    @Measurable (Germ U.toFilter ℕ) (Germ U.toFilter ℝ)
      (loebMeasurableSpace U ℕ) (loebMeasurableSpace U ℝ)
      (internalTrajEigenval A_hyp y) := by
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  let : MeasurableSpace (Germ U.toFilter ℝ) := loebMeasurableSpace U ℝ
  refine measurable_generateFrom ?_
  rintro S ⟨E, rfl⟩
  let preE : U.InternalSet ℕ :=
    ((fun i ↦ {k : ℕ | stageEigenval A_hyp i (Quot.out y i k) ∈ internalRep E i}) :
      U.InternalSet ℕ)
  have hpre_eq : (internalTrajEigenval A_hyp y) ⁻¹' (Ultrafilter.InternalSet.toSet U E) =
      Ultrafilter.InternalSet.toSet U preE := by
    ext j
    refine Germ.inductionOn j fun f ↦ ?_
    have hrepE : ((internalRep E : I → Set ℝ) : U.InternalSet ℝ) = E := internalRep_coe E
    have hrepj : ∀ᶠ i in U.toFilter, Quot.out (f : Germ U.toFilter ℕ) i = f i :=
      Germ.coe_eq.mp (Quot.out_eq (f : Germ U.toFilter ℕ))
    simp only [Set.mem_preimage, internalTrajEigenval, preE,
      Ultrafilter.InternalSet.mem_toSet_iff]
    conv_lhs => rw [← hrepE]
    rw [Ultrafilter.internalMem_coe, Ultrafilter.internalMem_coe]
    constructor
    · intro h
      filter_upwards [h, hrepj] with i hi hj
      rwa [← hj]
    · intro h
      filter_upwards [h, hrepj] with i hi hj
      rwa [hj]
  rw [hpre_eq]
  exact measurableSet_internalSet U preE

theorem measurableSet_everettHitSet (U : Ultrafilter I)
    {H_hyp : HyperfiniteSubspace U H} (A_hyp : InternalSelfAdjointOp H_hyp)
    {F : Set ℝ} (hF : MeasurableSet F) (K : I → ℕ) (y : Germ U.toFilter (ℕ → ℕ)) :
    @MeasurableSet (Germ U.toFilter ℕ) (loebMeasurableSpace U ℕ)
      (everettHitSet A_hyp F K y) := by
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  exact (measurableSet_internalSet U (internalIndexInterval U K)).inter
    ((measurable_internalTrajEigenval U A_hyp y) (measurableSet_stdPartPreimage U hF))

lemma etaLoebMeasure_internalIndexInterval (U : Ultrafilter I)
    (hU : U.toFilter.IsCountablyIncomplete)
    (K : I → ℕ) :
    etaLoebMeasure U hU K (Ultrafilter.InternalSet.toSet U (internalIndexInterval U K)) = 1 := by
  classical
  rw [etaLoebMeasure, loebFintypeMeasure_internalSet, ← ENNReal.ofReal_one]
  congr 1
  have hev : ∀ᶠ i in U.toFilter,
      internalRep (internalIndexInterval U K) i = {k : ℕ | k < effLen K i} :=
    Germ.coe_eq.mp (internalRep_coe (internalIndexInterval U K))
  have hcongr : ∀ᶠ i in U.toFilter,
      (∑ x ∈ (Finset.range (effLen K i)).filter (· ∈ internalRep (internalIndexInterval U K) i),
        (1 / (effLen K i : ℝ))) = 1 := by
    filter_upwards [hev] with i hi
    have hfilt :
        (Finset.range (effLen K i)).filter (· ∈ internalRep (internalIndexInterval U K) i) =
        Finset.range (effLen K i) := by
      ext k
      simp [hi]
    rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpos : (effLen K i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_effLen K i))
    field_simp [hpos]
  exact tendsto_nhds_unique
    (tendsto_nhds_limUnder ⟨1, tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm)⟩)
    (tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm))

/-! ### Uniform empirical frequency concentration and continuous-spectrum Everett theorem -/

/-- Stagewise empirical frequency of an eigenvalue-index subset `S ⊆ Fin (effStageDim H_hyp i)`. -/
noncomputable def stageEmpIndexFreq {U : Ultrafilter I} (H_hyp : HyperfiniteSubspace U H)
    (K : I → ℕ) (i : I) (y : ℕ → ℕ) (S : Finset (Fin (effStageDim H_hyp i))) : ℝ := by
  classical
  exact ((Finset.univ.filter fun j : Fin (effLen K i) ↦ y j.1 ∈ S.image Fin.val).card : ℝ) /
    (effLen K i : ℝ)

/-- Internal good-trajectory set `Z_m` at tolerance `1 / (m + 1)` across all subsets
`S ⊆ Fin (effStageDim H_hyp i)` simultaneously (`main.tex:487`). -/
def goodTrajStageSet {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (K : I → ℕ) (m : ℕ) : U.InternalSet (ℕ → ℕ) :=
  ((fun i ↦ {y : ℕ → ℕ |
    (∀ j ≥ effLen K i, y j = 0) ∧
    (∀ j < effLen K i, y j < effStageDim H_hyp i) ∧
      ∀ S : Finset (Fin (effStageDim H_hyp i)),
        |stageEmpIndexFreq H_hyp K i y S - ∑ k ∈ S, stageSpecProb A_hyp hx i k.1| <
          1 / ((m + 1 : ℕ) : ℝ)}) : U.InternalSet (ℕ → ℕ))

/-- Trajectory set `Z = ⋂_{m : ℕ} Z_m` on which all internal relative frequencies converge
to the stagewise Born spectral probabilities. -/
def goodTrajSet {U : Ultrafilter I} {H_hyp : HyperfiniteSubspace U H}
    (A_hyp : InternalSelfAdjointOp H_hyp) {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (K : I → ℕ) : Set (Germ U.toFilter (ℕ → ℕ)) :=
  ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U (goodTrajStageSet A_hyp hx K m)

/-- Uniform hypernatural threshold `K₀(i) = 2^{d_i} (κ(i) + 1)^3 + 1` ensuring simultaneous
convergence across all `2^{d_i}` internal subsets of eigenvalues (`main.tex:483, 492`). -/
noncomputable def everettUniformThreshold (U : Ultrafilter I)
    (hU : U.toFilter.IsCountablyIncomplete)
    (H_hyp : HyperfiniteSubspace U H) (i : I) : ℕ :=
  2 ^ (effStageDim H_hyp i) * (((isCountablyIncomplete_iff_exists_tendsto_atTop U).mp hU).choose i +
    1) ^ 3 + 1

lemma zetaLoebMeasure_goodTrajSet_eq_one (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} (A_hyp : InternalSelfAdjointOp H_hyp)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ) {K : I → ℕ}
    (hK : ∀ᶠ i in U.toFilter, everettUniformThreshold U hU H_hyp i ≤ K i) :
    zetaLoebMeasure U hU A_hyp hx K (goodTrajSet A_hyp hx K) = 1 := by
  classical
  let : MeasurableSpace (Germ U.toFilter (ℕ → ℕ)) := loebMeasurableSpace U (ℕ → ℕ)
  let ζ := zetaLoebMeasure U hU A_hyp hx K
  have hmeas : ∀ m : ℕ,
      MeasurableSet (Ultrafilter.InternalSet.toSet U (goodTrajStageSet A_hyp hx K m)) :=
    fun m ↦ MeasurableSpace.measurableSet_generateFrom ⟨goodTrajStageSet A_hyp hx K m, rfl⟩
  have hanti : Antitone (fun m : ℕ ↦
      Ultrafilter.InternalSet.toSet U (goodTrajStageSet A_hyp hx K m)) := by
    intro m n hmn y
    refine Germ.inductionOn y fun f hy ↦ ?_
    simp only [goodTrajStageSet, Ultrafilter.InternalSet.mem_toSet_iff,
      Ultrafilter.internalMem_coe] at hy ⊢
    filter_upwards [hy] with i hi
    refine ⟨hi.1, hi.2.1, fun S ↦ (hi.2.2 S).trans_le ?_⟩
    gcongr
  have hone : ∀ m : ℕ,
      ζ (Ultrafilter.InternalSet.toSet U (goodTrajStageSet A_hyp hx K m)) = 1 := by
    intro m
    have happly := loebFintypeMeasure_internalSet U hU (seqIndexSupport H_hyp K)
      (seqIndexProdWeight A_hyp hx K)
      (fun i y ↦ Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1))
      (seqIndexSupport_sum A_hyp hx K) (goodTrajStageSet A_hyp hx K m)
    change loebFintypeMeasure U hU (seqIndexSupport H_hyp K) (seqIndexProdWeight A_hyp hx K)
      (fun i y ↦ Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1))
      (seqIndexSupport_sum A_hyp hx K)
      (Ultrafilter.InternalSet.toSet U (goodTrajStageSet A_hyp hx K m)) = 1
    rw [happly, ← ENNReal.ofReal_one]
    congr 1
    have hev_rep : ∀ᶠ i in U.toFilter,
        internalRep (goodTrajStageSet A_hyp hx K m) i = {y : ℕ → ℕ |
          (∀ j ≥ effLen K i, y j = 0) ∧
          (∀ j < effLen K i, y j < effStageDim H_hyp i) ∧
            ∀ S : Finset (Fin (effStageDim H_hyp i)),
              |stageEmpIndexFreq H_hyp K i y S - ∑ k ∈ S, stageSpecProb A_hyp hx i k.1| <
                1 / ((m + 1 : ℕ) : ℝ)} :=
      Germ.coe_eq.mp (internalRep_coe (goodTrajStageSet A_hyp hx K m))
    let κ : I → ℕ := ((isCountablyIncomplete_iff_exists_tendsto_atTop U).mp hU).choose
    have hκ : Tendsto κ U.toFilter atTop :=
      ((isCountablyIncomplete_iff_exists_tendsto_atTop U).mp hU).choose_spec
    have hlow : ∀ᶠ i in U.toFilter,
        1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3) ≤
          ∑ y ∈ (seqIndexSupport H_hyp K i).filter
              (· ∈ internalRep (goodTrajStageSet A_hyp hx K m) i),
            seqIndexProdWeight A_hyp hx K i y := by
      filter_upwards [hev_rep, hK] with i hrep hKi
      have htot := seqIndexSupport_sum A_hyp hx K i
      let d := effStageDim H_hyp i
      let L := effLen K i
      let w : Fin d → ℝ := fun k ↦ stageSpecProb A_hyp hx i k.1
      have hw_nn : ∀ k : Fin d, 0 ≤ w k := fun k ↦ stageSpecProb_nonneg A_hyp hx i k.1
      have hw_sum : ∑ k : Fin d, w k = 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        exact stageSpecProb_sum_eq_one A_hyp hx i
      have hne_d : Nonempty (Fin d) := ⟨⟨0, one_le_effStageDim H_hyp i⟩⟩
      let badS : Finset (Fin d) → Finset (Fin L → Fin d) := fun S ↦
        Finset.univ.filter fun t : Fin L → Fin d ↦
          1 / ((m + 1 : ℕ) : ℝ) ≤
            |((Finset.univ.filter fun j : Fin L ↦ t j ∈ S).card : ℝ) / (L : ℝ) - ∑ k ∈ S, w k|
      have hsub :
          (seqIndexSupport H_hyp K i).filter
              (· ∉ internalRep (goodTrajStageSet A_hyp hx K m) i) ⊆
            (Finset.univ.biUnion badS).image padIndexSeq := by
        intro y hy
        obtain ⟨hy_supp, hy_not⟩ := Finset.mem_filter.mp hy
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy_supp
        rw [hrep, Set.mem_ofPred_eq, not_and_or, not_and_or] at hy_not
        rcases hy_not with hbad_tail | hbad_range | hbad_freq
        · exfalso
          apply hbad_tail
          intro j hj
          dsimp only [padIndexSeq]
          split_ifs with hlt
          · omega
          · rfl
        · exfalso
          apply hbad_range
          intro j hj
          simp only [padIndexSeq, hj, ↓reduceDIte]
          exact (t ⟨j, hj⟩).2
        · push Not at hbad_freq
          obtain ⟨S, hS_ge⟩ := hbad_freq
          refine Finset.mem_image.mpr ⟨t, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, ?_⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
          have hcard_eq :
              (Finset.univ.filter fun j : Fin L ↦ padIndexSeq t j.1 ∈ S.image Fin.val).card =
              (Finset.univ.filter fun j : Fin L ↦ t j ∈ S).card := by
            congr 1
            ext j
            have hj_lt : j.1 < effLen K i := j.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, padIndexSeq, hj_lt,
              ↓reduceDIte, Finset.mem_image, Fin.val_inj, exists_eq_right, Fin.eta]
          dsimp only [stageEmpIndexFreq] at hS_ge
          rwa [hcard_eq] at hS_ge
      have hcompl :
          (∑ y ∈ (seqIndexSupport H_hyp K i).filter
              (· ∉ internalRep (goodTrajStageSet A_hyp hx K m) i),
            seqIndexProdWeight A_hyp hx K i y) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3) := by
        calc
          (∑ y ∈ (seqIndexSupport H_hyp K i).filter
              (· ∉ internalRep (goodTrajStageSet A_hyp hx K m) i),
            seqIndexProdWeight A_hyp hx K i y)
            ≤ ∑ y ∈ (Finset.univ.biUnion badS).image padIndexSeq,
                seqIndexProdWeight A_hyp hx K i y := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ ?_
              exact Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1)
          _ = ∑ t ∈ Finset.univ.biUnion badS, ∏ j : Fin L, w (t j) := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun t _ ↦ ?_
                dsimp only [seqIndexProdWeight, w]
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                simp only [padIndexSeq, j.2, ↓reduceDIte]
              · intro t₁ _ t₂ _ ht
                ext j
                have h := congrFun ht j.1
                simp only [padIndexSeq, j.2, ↓reduceDIte] at h
                exact h
          _ ≤ ∑ S : Finset (Fin d), ∑ t ∈ badS S, ∏ j : Fin L, w (t j) := by
              have hpoint : ∀ t ∈ Finset.univ.biUnion badS,
                  (∏ j : Fin L, w (t j)) ≤
                    ∑ S : Finset (Fin d), if t ∈ badS S then ∏ j : Fin L, w (t j) else 0 := by
                intro t ht
                obtain ⟨S₀, _, htS₀⟩ := Finset.mem_biUnion.mp ht
                have h1 := Finset.single_le_sum (s := Finset.univ)
                  (f := fun S : Finset (Fin d) ↦ if t ∈ badS S then ∏ j : Fin L, w (t j) else 0)
                  (fun S _ ↦ by
                    split_ifs <;> [exact Finset.prod_nonneg fun j _ ↦ hw_nn _; exact le_rfl])
                  (Finset.mem_univ S₀)
                simpa [htS₀] using h1
              calc
                (∑ t ∈ Finset.univ.biUnion badS, ∏ j : Fin L, w (t j))
                  ≤ ∑ t ∈ Finset.univ.biUnion badS,
                      ∑ S : Finset (Fin d), if t ∈ badS S then ∏ j : Fin L, w (t j) else 0 :=
                    Finset.sum_le_sum hpoint
                _ ≤ ∑ t : Fin L → Fin d,
                      ∑ S : Finset (Fin d), if t ∈ badS S then ∏ j : Fin L, w (t j) else 0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦
                      Finset.sum_nonneg fun S _ ↦ by
                        split_ifs <;> [exact Finset.prod_nonneg fun j _ ↦ hw_nn _; exact le_rfl]
                _ = ∑ S : Finset (Fin d),
                      ∑ t : Fin L → Fin d, if t ∈ badS S then ∏ j : Fin L, w (t j) else 0 :=
                    Finset.sum_comm
                _ = ∑ S : Finset (Fin d), ∑ t ∈ badS S, ∏ j : Fin L, w (t j) := by
                    refine Finset.sum_congr rfl fun S _ ↦ ?_
                    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ ≤ ∑ _S : Finset (Fin d), 1 / (4 * (L : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun S _ ↦ ?_
              exact prod_weight_chebyshev_le (n := L) (one_le_effLen K i) hw_nn hw_sum S
                (ε := 1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
          _ = (2 : ℝ) ^ d * (1 / (4 * (L : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              rfl
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3) := by
              have hK_bound : (2 : ℝ) ^ d * ((κ i + 1 : ℕ) : ℝ) ^ 3 ≤ (L : ℝ) := by
                have hnat : 2 ^ d * (κ i + 1) ^ 3 ≤ L := by
                  dsimp only [L, effLen, everettUniformThreshold, d, κ] at hKi ⊢
                  omega
                exact_mod_cast hnat
              have hL_pos : (0 : ℝ) < (L : ℝ) :=
                Nat.cast_pos.mpr (Nat.succ_le_iff.mp (one_le_effLen K i))
              have hκ_pos : (0 : ℝ) < ((κ i + 1 : ℕ) : ℝ) ^ 3 := by positivity
              have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              have hsimp1 :
                  (2 : ℝ) ^ d * (1 / (4 * (L : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2)) =
                    ((2 : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ 2) / (4 * (L : ℝ)) := by
                field_simp [hL_pos.ne', hm_pos.ne']
              rw [hsimp1, div_le_div_iff₀ (by positivity) (by positivity)]
              calc
                (2 : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ 2 * (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3)
                  = 4 * ((2 : ℝ) ^ d * ((κ i + 1 : ℕ) : ℝ) ^ 3) *
                      ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
                _ ≤ 4 * (L : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by gcongr
                _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (4 * (L : ℝ)) := by ring
      have hsplit := Finset.sum_filter_add_sum_filter_not (seqIndexSupport H_hyp K i)
        (· ∈ internalRep (goodTrajStageSet A_hyp hx K m) i)
        (f := seqIndexProdWeight A_hyp hx K i)
      rw [htot] at hsplit
      linarith
    have hhigh : ∀ᶠ i in U.toFilter,
        (∑ y ∈ (seqIndexSupport H_hyp K i).filter
            (· ∈ internalRep (goodTrajStageSet A_hyp hx K m) i),
          seqIndexProdWeight A_hyp hx K i y) ≤ 1 := by
      filter_upwards with i
      rw [← seqIndexSupport_sum A_hyp hx K i]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ (seqIndexSupport H_hyp K i)) fun y _ _ ↦ ?_
      exact Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1)
    have hlim_low : Tendsto (fun i ↦
        1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3))
        U.toFilter (𝓝 1) := by
      have hden : Tendsto (fun i ↦ 4 * ((κ i + 1 : ℕ) : ℝ) ^ 3) U.toFilter atTop := by
        rw [tendsto_atTop]
        intro B
        obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
        filter_upwards [tendsto_atTop.mp hκ N] with i hi
        have h1 : (1 : ℝ) ≤ ((κ i + 1 : ℕ) : ℝ) := by
          have : 1 ≤ κ i + 1 := Nat.succ_pos _
          exact_mod_cast this
        have hN_le : (N : ℝ) ≤ ((κ i + 1 : ℕ) : ℝ) := by
          have : N ≤ κ i + 1 := le_trans hi (Nat.le_succ _)
          exact_mod_cast this
        have hpow : ((κ i + 1 : ℕ) : ℝ) ≤ ((κ i + 1 : ℕ) : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (((κ i + 1 : ℕ) : ℝ) - 1)]
        linarith [le_max_left B 1]
      have hzero : Tendsto (fun i ↦
          ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * ((κ i + 1 : ℕ) : ℝ) ^ 3))
          U.toFilter (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hzero
    have hlim_val : Tendsto (fun i ↦
        ∑ y ∈ (seqIndexSupport H_hyp K i).filter
            (· ∈ internalRep (goodTrajStageSet A_hyp hx K m) i),
          seqIndexProdWeight A_hyp hx K i y) U.toFilter (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨1, hlim_val⟩) hlim_val
  rw [goodTrajSet, hanti.measure_iInter (fun m ↦ (hmeas m).nullMeasurableSet)
    ⟨0, by rw [hone 0]; exact ENNReal.one_ne_top⟩, iInf_congr hone]
  exact iInf_const

lemma etaLoebMeasure_internalEigenHitSet_eq_of_mem_goodTrajSet
    {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} {A_hyp : InternalSelfAdjointOp H_hyp}
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) {K : I → ℕ}
    {y : Germ U.toFilter (ℕ → ℕ)} (hy : y ∈ goodTrajSet A_hyp hx K)
    (E : U.InternalSet ℝ) :
    etaLoebMeasure U hU K
        (Ultrafilter.InternalSet.toSet U
          (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E))) =
      loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩
        (Ultrafilter.InternalSet.toSet U E) := by
  classical
  let φ_fin : finSubmodule H_hyp := ⟨φ, hx.1, hx.isFiniteNorm⟩
  rw [etaLoebMeasure, loebFintypeMeasure_internalSet, loebSpectralMeasure_internalSet]
  congr 1
  have hev_hit : ∀ᶠ i in U.toFilter,
      internalRep (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)) i =
        {j : ℕ | j < effLen K i ∧ stageEigenval A_hyp i (Quot.out y i j) ∈ internalRep E i} :=
    Germ.coe_eq.mp (internalRep_coe (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)))
  have hnorm_lim : Tendsto (fun i ↦ ‖vecGermRep φ_fin i‖ ^ 2) U.toFilter (𝓝 1) := by
    let z := stdPart H_hyp hx
    have hz_close : U.InfinitesimallyClose φ (z : Germ U.toFilter H) :=
      stdPart_infinitesimallyClose hx
    have hrep_coe : ((vecGermRep φ_fin : I → H) : Germ U.toFilter H) = φ := Quot.out_eq φ
    rw [← hrep_coe, U.infinitesimallyClose_iff] at hz_close
    obtain ⟨g, hg1, hg2⟩ := hz_close
    have hgz : g = z := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet z)
    subst hgz
    change ((fun i ↦ vecGermRep φ_fin i) : Germ U.toFilter H) ∈ U.monadSet z at hg1
    rw [U.coe_mem_monadSet_iff_tendsto_nhds] at hg1
    have hnorm1 : Tendsto (fun i ↦ ‖vecGermRep φ_fin i‖) U.toFilter (𝓝 1) := by
      have h0 := hg1.norm
      rwa [hunit] at h0
    simpa using hnorm1.pow 2
  have hvec_mem : ∀ᶠ i in U.toFilter, vecGermRep φ_fin i ∈ H_hyp.stage i := by
    have h1 : HyperfiniteSubspace.InternalMem φ_fin.1 H_hyp := φ_fin.2.1
    have hcoe : ((vecGermRep φ_fin : I → H) : Germ U.toFilter H) = φ_fin.1 := Quot.out_eq φ_fin.1
    rw [← hcoe, HyperfiniteSubspace.internalMem_coe] at h1
    exact h1
  have hdiff_zero : Tendsto (fun i ↦
      (∑ x ∈ (Finset.range (effLen K i)).filter
          (· ∈ internalRep (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)) i),
        (1 / (effLen K i : ℝ))) -
      (if hv : vecGermRep φ_fin i ∈ H_hyp.stage i then
        stageSpectralWeight (A_hyp.op i) ⟨vecGermRep φ_fin i, hv⟩ (internalRep E i)
      else 0)) U.toFilter (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hm' : 1 / ((m + 1 : ℕ) : ℝ) < ε / 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using hm
    have hym : ∀ᶠ i in U.toFilter,
        (∀ j ≥ effLen K i, Quot.out y i j = 0) ∧
        (∀ j < effLen K i, Quot.out y i j < effStageDim H_hyp i) ∧
          ∀ S : Finset (Fin (effStageDim H_hyp i)),
            |stageEmpIndexFreq H_hyp K i (Quot.out y i) S -
              ∑ k ∈ S, stageSpecProb A_hyp hx i k.1| < 1 / ((m + 1 : ℕ) : ℝ) := by
      have hm_mem := Set.mem_iInter.mp hy m
      simp only [goodTrajStageSet, Ultrafilter.InternalSet.mem_toSet_iff] at hm_mem
      have hy_coe : ((Quot.out y : I → ℕ → ℕ) : Germ U.toFilter (ℕ → ℕ)) = y := Quot.out_eq y
      rw [← hy_coe, Ultrafilter.internalMem_coe] at hm_mem
      exact hm_mem
    have hnorm_close : ∀ᶠ i in U.toFilter, |‖vecGermRep φ_fin i‖ ^ 2 - 1| < ε / 2 := by
      exact (Metric.tendsto_nhds.mp hnorm_lim (ε / 2) (half_pos hε)).mono
        fun i hi ↦ by simpa [Real.dist_eq] using hi
    have hnorm_half : ∀ᶠ i in U.toFilter, |‖vecGermRep φ_fin i‖ ^ 2 - 1| < 1 / 2 := by
      exact (Metric.tendsto_nhds.mp hnorm_lim (1 / 2) (by norm_num)).mono
        fun i hi ↦ by simpa [Real.dist_eq] using hi
    filter_upwards [hev_hit, hym, H_hyp.eventually_finiteDimensional, A_hyp.eventually_isSymmetric,
      hvec_mem, hnorm_close, hnorm_half] with i hhit ⟨_, hy_range, hyS⟩ hfd hsym hvi hnorm_i hhalf
    have hnz : ‖(⟨vecGermRep φ_fin i, hvi⟩ : H_hyp.stage i)‖ ≠ 0 := by
      intro h0
      have h0' : ‖vecGermRep φ_fin i‖ = 0 := h0
      rw [h0', sq, zero_mul, zero_sub, abs_neg, abs_one] at hhalf
      linarith
    set n := Module.finrank ℂ (H_hyp.stage i)
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      have hsub : Subsingleton (H_hyp.stage i) := Module.finrank_zero_iff.mp h0'
      exact hnz (by simp [Subsingleton.elim (⟨vecGermRep φ_fin i, hvi⟩ : H_hyp.stage i) 0])
    have hmax : effStageDim H_hyp i = n := max_eq_left hn_pos
    let S : Finset (Fin (effStageDim H_hyp i)) :=
      Finset.univ.filter fun k : Fin (effStageDim H_hyp i) ↦
        stageEigenval A_hyp i k.1 ∈ internalRep E i
    have h_emp_eq :
        (∑ x ∈ (Finset.range (effLen K i)).filter
            (· ∈ internalRep (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)) i),
          (1 / (effLen K i : ℝ))) =
        stageEmpIndexFreq H_hyp K i (Quot.out y i) S := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      dsimp only [stageEmpIndexFreq]
      congr 2
      have hcard1 :
          ((Finset.range (effLen K i)).filter
              (· ∈ internalRep (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)) i)).card =
            (Finset.univ.filter fun j : Fin (effLen K i) ↦
              stageEigenval A_hyp i (Quot.out y i j.1) ∈ internalRep E i).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
          (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
          (fun j hj ↦ ?_)
        · have hk' := (Finset.mem_filter.mp hk).2
          rw [hhit] at hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.2⟩
        · refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, rfl⟩
          rw [hhit]
          exact ⟨j.2, (Finset.mem_filter.mp hj).2⟩
      rw [hcard1]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S]
      constructor
      · intro hj
        exact ⟨⟨Quot.out y i j.1, hy_range j.1 j.2⟩, hj, rfl⟩
      · rintro ⟨a, ha, heq⟩
        rwa [← heq]
    have h_prob_eq :
        (∑ k ∈ S, stageSpecProb A_hyp hx i k.1) =
          stageSpectralWeight (A_hyp.op i) ⟨vecGermRep φ_fin i, hvi⟩ (internalRep E i) /
            ‖vecGermRep φ_fin i‖ ^ 2 := by
      rw [stageSpectralWeight_def]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩), Finset.sum_div]
      refine Finset.sum_bij
        (fun k (_ : k ∈ S) ↦ (⟨k.1, by rw [← hmax]; exact k.2⟩ : Fin n))
        (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k' hk' ↦ ?_)
        (fun k _ ↦ ?_)
      · have hk1 : stageEigenval A_hyp i k.1 ∈ internalRep E i := (Finset.mem_filter.mp hk).2
        have hk_lt : k.1 < Module.finrank ℂ (H_hyp.stage i) := by
          change k.1 < n
          rw [← hmax]
          exact k.2
        dsimp only [stageEigenval] at hk1
        rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩),
          dite_eq_left_of_eq_true (eq_true hk_lt)] at hk1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
      · have hk'_lt : k'.1 < effStageDim H_hyp i := by rw [hmax]; exact k'.2
        refine ⟨⟨k'.1, hk'_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext rfl⟩
        dsimp only [stageEigenval]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩),
          dite_eq_left_of_eq_true (eq_true k'.2)]
        exact (Finset.mem_filter.mp hk').2
      · have hk_lt : k.1 < Module.finrank ℂ (H_hyp.stage i) := by
          change k.1 < n
          rw [← hmax]
          exact k.2
        dsimp only [stageSpecProb]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩),
          dite_eq_left_of_eq_true (eq_true hvi),
          dite_eq_left_of_eq_true (eq_true hnz),
          dite_eq_left_of_eq_true (eq_true hk_lt)]
        rfl
    rw [dite_eq_left_of_eq_true (eq_true hvi), h_emp_eq, Real.dist_eq, sub_zero]
    set W := stageSpectralWeight (A_hyp.op i) ⟨vecGermRep φ_fin i, hvi⟩ (internalRep E i)
    set N2 := ‖vecGermRep φ_fin i‖ ^ 2
    have hW_nn : 0 ≤ W := stageSpectralWeight_nonneg _ _ _
    have hW_le : W ≤ N2 := stageSpectralWeight_le_norm_sq (A_hyp.op i)
      ⟨vecGermRep φ_fin i, hvi⟩ (internalRep E i)
    have hN2_pos : 0 < N2 := sq_pos_of_ne_zero hnz
    have hW_diff : |W / N2 - W| < ε / 2 := by
      have hid : W / N2 - W = (W / N2) * (1 - N2) := by
        field_simp [hN2_pos.ne']
      rw [hid, abs_mul, abs_of_nonneg (div_nonneg hW_nn hN2_pos.le), abs_sub_comm]
      calc
        (W / N2) * |N2 - 1| ≤ 1 * |N2 - 1| :=
          mul_le_mul_of_nonneg_right ((div_le_one hN2_pos).mpr hW_le) (abs_nonneg _)
        _ = |N2 - 1| := one_mul _
        _ < ε / 2 := hnorm_i
    calc
      |stageEmpIndexFreq H_hyp K i (Quot.out y i) S - W|
        ≤ |stageEmpIndexFreq H_hyp K i (Quot.out y i) S - ∑ k ∈ S, stageSpecProb A_hyp hx i k.1| +
            |∑ k ∈ S, stageSpecProb A_hyp hx i k.1 - W| := abs_sub_le _ _ _
      _ < 1 / ((m + 1 : ℕ) : ℝ) + ε / 2 := by
          have hyS' := hyS S
          rw [h_prob_eq] at hyS' ⊢
          exact add_lt_add hyS' hW_diff
      _ < ε / 2 + ε / 2 := add_lt_add_left hm' (ε / 2)
      _ = ε := add_halves ε
  let f_lhs : I → ℝ := fun i ↦
    ∑ x ∈ (Finset.range (effLen K i)).filter
      (· ∈ internalRep (internalEigenHitSet A_hyp K (Quot.out y) (internalRep E)) i),
      (1 / (effLen K i : ℝ))
  let g_rhs : I → ℝ := fun i ↦
    if hv : vecGermRep φ_fin i ∈ H_hyp.stage i then
      stageSpectralWeight (A_hyp.op i) ⟨vecGermRep φ_fin i, hv⟩ (intSetRep E i)
    else 0
  have hnorm_lt2 : ∀ᶠ i in U.toFilter, ‖vecGermRep φ_fin i‖ ^ 2 ≤ 2 := by
    have hlt := (Metric.tendsto_nhds.mp hnorm_lim 1 zero_lt_one)
    refine hlt.mono fun i hi ↦ ?_
    rw [Real.dist_eq, abs_lt] at hi
    linarith
  have hg_bd : Set.Icc (0 : ℝ) 2 ∈ Filter.map g_rhs U.toFilter := by
    change ∀ᶠ i in U.toFilter, g_rhs i ∈ Set.Icc (0 : ℝ) 2
    filter_upwards [hnorm_lt2] with i hi
    dsimp only [g_rhs]
    split_ifs with hv
    · refine ⟨stageSpectralWeight_nonneg _ _ _, ?_⟩
      exact (stageSpectralWeight_le_norm_sq _ _ _).trans hi
    · exact ⟨le_rfl, by norm_num⟩
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map g_rhs)
    (Filter.le_principal_iff.mpr hg_bd)
  have hfL : Tendsto f_lhs U.toFilter (𝓝 L) := by
    have hsum_t : Tendsto (fun i ↦ (f_lhs i - g_rhs i) + g_rhs i) U.toFilter (𝓝 (0 + L)) :=
      hdiff_zero.add hL
    simpa [f_lhs, g_rhs] using hsum_t
  exact (tendsto_nhds_unique (tendsto_nhds_limUnder ⟨L, hfL⟩) hfL).trans
    (tendsto_nhds_unique (tendsto_nhds_limUnder ⟨L, hL⟩) hL).symm

lemma etaLoebMeasure_everettHitSet_isCompact_eq
    {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} {A_hyp : InternalSelfAdjointOp H_hyp}
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) {K : I → ℕ}
    {y : Germ U.toFilter (ℕ → ℕ)} (hy : y ∈ goodTrajSet A_hyp hx K)
    {C : Set ℝ} (hC : IsCompact C) :
    etaLoebMeasure U hU K (everettHitSet A_hyp C K y) =
      loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩ (stdPartPreimage U C) := by
  classical
  let φ_fin : finSubmodule H_hyp := ⟨φ, hx.1, hx.isFiniteNorm⟩
  let Cm : ℕ → U.InternalSet ℝ := fun m ↦
    ((fun _ : I ↦ Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C) : U.InternalSet ℝ)
  let Hm : ℕ → U.InternalSet ℕ := fun m ↦
    internalEigenHitSet A_hyp K (Quot.out y) (internalRep (Cm m))
  have hCm_anti : Antitone fun m : ℕ ↦ Ultrafilter.InternalSet.toSet U (Cm m) := by
    intro m n hmn r
    refine Germ.inductionOn r fun f hf ↦ ?_
    simp only [Cm, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe] at hf ⊢
    refine hf.mono fun i hi ↦ Metric.thickening_mono ?_ C hi
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hHm_eq : everettHitSet A_hyp C K y =
      ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U (Hm m) := by
    ext j
    refine Germ.inductionOn j fun f ↦ ?_
    have hfj_ev : ∀ᶠ i in U.toFilter, Quot.out (f : Germ U.toFilter ℕ) i = f i :=
      Germ.coe_eq.mp (Quot.out_eq (f : Germ U.toFilter ℕ))
    simp only [everettHitSet, stdPartPreimage_isCompact_eq_iInter_thickening U hU hC,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Ultrafilter.InternalSet.mem_toSet_iff, internalIndexInterval, internalTrajEigenval,
      Hm, internalEigenHitSet]
    rw [Ultrafilter.internalMem_coe]
    constructor
    · rintro ⟨hfk, hfm⟩ m
      have hrep_m : ∀ᶠ i in U.toFilter,
          internalRep (Cm m) i = Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C :=
        Germ.coe_eq.mp (internalRep_coe (Cm m))
      have hm1 := hfm m
      simp only [Ultrafilter.internalMem_coe] at hm1
      rw [Ultrafilter.internalMem_coe]
      filter_upwards [hfk, hm1, hrep_m, hfj_ev] with i hi1 hi2 hi3 hi4
      refine ⟨hi1, ?_⟩
      rw [hi3, ← hi4]
      exact hi2
    · intro hall
      refine ⟨?_, fun m ↦ ?_⟩
      · have h0 := hall 0
        rw [Ultrafilter.internalMem_coe] at h0
        exact h0.mono fun _ hi ↦ hi.1
      · have hm0 := hall m
        have hrep_m : ∀ᶠ i in U.toFilter,
            internalRep (Cm m) i = Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C :=
          Germ.coe_eq.mp (internalRep_coe (Cm m))
        rw [Ultrafilter.internalMem_coe] at hm0
        simp only [Ultrafilter.internalMem_coe]
        filter_upwards [hm0, hrep_m, hfj_ev] with i hi1 hi2 hi3
        have hmem : stageEigenval A_hyp i (Quot.out y i (f i)) ∈ internalRep (Cm m) i := hi1.2
        rw [hi2] at hmem
        change stageEigenval A_hyp i (Quot.out y i (Quot.out (f : Germ U.toFilter ℕ) i)) ∈
          Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C
        rwa [hi3]
  have hHm_anti : Antitone fun m : ℕ ↦ Ultrafilter.InternalSet.toSet U (Hm m) := by
    intro m n hmn j
    refine Germ.inductionOn j fun f hf ↦ ?_
    have hrep_m : ∀ᶠ i in U.toFilter,
        internalRep (Cm m) i = Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) C :=
      Germ.coe_eq.mp (internalRep_coe (Cm m))
    have hrep_n : ∀ᶠ i in U.toFilter,
        internalRep (Cm n) i = Metric.thickening (1 / ((n + 1 : ℕ) : ℝ)) C :=
      Germ.coe_eq.mp (internalRep_coe (Cm n))
    simp only [Hm, internalEigenHitSet, Ultrafilter.InternalSet.mem_toSet_iff,
      Ultrafilter.internalMem_coe] at hf ⊢
    filter_upwards [hf, hrep_m, hrep_n] with i hi hrm hrn
    refine ⟨hi.1, ?_⟩
    rw [hrm]
    have hmem : stageEigenval A_hyp i (Quot.out y i (f i)) ∈
        Metric.thickening (1 / ((n + 1 : ℕ) : ℝ)) C := hrn ▸ hi.2
    exact Metric.thickening_mono
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)) C hmem
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  let : MeasurableSpace (Germ U.toFilter ℝ) := loebMeasurableSpace U ℝ
  rw [hHm_eq, stdPartPreimage_isCompact_eq_iInter_thickening U hU hC,
    hHm_anti.measure_iInter
      (fun m ↦ (measurableSet_internalSet U (Hm m)).nullMeasurableSet)
      ⟨0, by
        dsimp only [Hm]
        rw [etaLoebMeasure, loebFintypeMeasure_internalSet]
        exact ENNReal.ofReal_ne_top⟩,
    hCm_anti.measure_iInter
      (fun m ↦ (measurableSet_internalSet U (Cm m)).nullMeasurableSet)
      ⟨0, by
        rw [loebSpectralMeasure_internalSet]
        exact ENNReal.ofReal_ne_top⟩]
  refine iInf_congr fun m ↦ ?_
  exact etaLoebMeasure_internalEigenHitSet_eq_of_mem_goodTrajSet hU hx hunit hy (Cm m)

lemma etaLoebMeasure_everettHitSet_isClosed_eq
    {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} {A_hyp : InternalSelfAdjointOp H_hyp}
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) {K : I → ℕ}
    {y : Germ U.toFilter (ℕ → ℕ)} (hy : y ∈ goodTrajSet A_hyp hx K)
    {C : Set ℝ} (hC : IsClosed C) :
    etaLoebMeasure U hU K (everettHitSet A_hyp C K y) =
      loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩ (stdPartPreimage U C) := by
  let CN : ℕ → Set ℝ := fun N ↦ C ∩ Metric.closedBall 0 ((N + 1 : ℕ) : ℝ)
  have hCN_comp : ∀ N : ℕ, IsCompact (CN N) := fun N ↦
    (ProperSpace.isCompact_closedBall (0 : ℝ) ((N + 1 : ℕ) : ℝ)).inter_left hC
  have hCN_mono : Monotone CN := by
    intro m n hmn x hxN
    refine ⟨hxN.1, Metric.closedBall_subset_closedBall ?_ hxN.2⟩
    exact_mod_cast Nat.succ_le_succ hmn
  have hhit_union : everettHitSet A_hyp C K y = ⋃ N : ℕ, everettHitSet A_hyp (CN N) K y := by
    ext j
    simp only [everettHitSet, stdPartPreimage_isClosed_eq_iUnion_isCompact U hC,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, CN]
    exact ⟨fun ⟨h1, N, h2⟩ ↦ ⟨N, h1, h2⟩, fun ⟨N, h1, h2⟩ ↦ ⟨h1, N, h2⟩⟩
  have hstd_union : stdPartPreimage U C = ⋃ N : ℕ, stdPartPreimage U (CN N) :=
    stdPartPreimage_isClosed_eq_iUnion_isCompact U hC
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  let : MeasurableSpace (Germ U.toFilter ℝ) := loebMeasurableSpace U ℝ
  have hhit_mono : Monotone fun N : ℕ ↦ everettHitSet A_hyp (CN N) K y := by
    intro m n hmn j hj
    refine ⟨hj.1, ?_⟩
    obtain ⟨t, ht, hclose⟩ := hj.2
    exact ⟨t, hCN_mono hmn ht, hclose⟩
  have hstd_mono : Monotone fun N : ℕ ↦ stdPartPreimage U (CN N) := by
    intro m n hmn r ⟨t, ht, hclose⟩
    exact ⟨t, hCN_mono hmn ht, hclose⟩
  rw [hhit_union, hstd_union, hhit_mono.measure_iUnion, hstd_mono.measure_iUnion]
  refine iSup_congr fun N ↦ ?_
  exact etaLoebMeasure_everettHitSet_isCompact_eq hU hx hunit hy (hCN_comp N)

lemma disjoint_stdPartPreimage_compl (U : Ultrafilter I) (E : Set ℝ) :
    Disjoint (stdPartPreimage U E) (stdPartPreimage U Eᶜ) := by
  rw [Set.disjoint_left]
  intro r hr1 hr2
  refine Germ.inductionOn r (fun f hf1 hf2 ↦ ?_) hr1 hr2
  obtain ⟨t₁, ht₁E, h1⟩ := hf1
  obtain ⟨t₂, ht₂E, h2⟩ := hf2
  rw [infinitesimallyClose_real_const_iff] at h1 h2
  have heq : t₁ = t₂ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨i, hi1, hi2⟩ := ((h1 (ε / 2) (half_pos hε)).and (h2 (ε / 2) (half_pos hε))).exists
    rw [Real.dist_eq]
    have htri : |t₁ - t₂| ≤ |f i - t₁| + |f i - t₂| := by
      have : t₁ - t₂ = -(f i - t₁) + (f i - t₂) := by ring
      calc
        |t₁ - t₂| = |-(f i - t₁) + (f i - t₂)| := by rw [this]
        _ ≤ |-(f i - t₁)| + |f i - t₂| := abs_add_le _ _
        _ = |f i - t₁| + |f i - t₂| := by rw [abs_neg]
    linarith
  exact ht₂E (heq ▸ ht₁E)

lemma etaLoebMeasure_everettHitSet_isOpen_eq
    [CompleteSpace H] {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {A H_op : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {hH : IsSelfAdjoint H_op}
    (hFaith : IsFaithfulModel hU A_hyp H_op_hyp hA hH)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) {K : I → ℕ}
    {y : Germ U.toFilter (ℕ → ℕ)} (hy : y ∈ goodTrajSet A_hyp hx K)
    {O : Set ℝ} (hO : IsOpen O) :
    etaLoebMeasure U hU K (everettHitSet A_hyp O K y) =
      (A.realSpectralPVM hA).diag (stdPart H_hyp hx) O := by
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  let η := etaLoebMeasure U hU K
  let μ := (A.realSpectralPVM hA).diag (stdPart H_hyp hx)
  have huniv_eq :
      everettHitSet A_hyp Set.univ K y =
        everettHitSet A_hyp O K y ∪ everettHitSet A_hyp Oᶜ K y := by
    ext j
    rw [everettHitSet, everettHitSet, everettHitSet, stdPartPreimage_def, stdPartPreimage_def,
      stdPartPreimage_def]
    simp only [Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, t, hclose⟩
      by_cases htO : t ∈ O
      · exact Or.inl ⟨h1, t, htO, hclose⟩
      · exact Or.inr ⟨h1, t, htO, hclose⟩
    · rintro (⟨h1, t, _, hclose⟩ | ⟨h1, t, _, hclose⟩)
      · exact ⟨h1, t, hclose⟩
      · exact ⟨h1, t, hclose⟩
  have hdisj : Disjoint (everettHitSet A_hyp O K y) (everettHitSet A_hyp Oᶜ K y) := by
    rw [Set.disjoint_left]
    intro j hj1 hj2
    exact Set.disjoint_left.mp (disjoint_stdPartPreimage_compl U O) hj1.2 hj2.2
  have huniv_val : η (everettHitSet A_hyp Set.univ K y) = 1 := by
    rw [etaLoebMeasure_everettHitSet_isClosed_eq hU hx hunit hy isClosed_univ,
      hFaith.loeb_spectral_eq hx MeasurableSet.univ, (A.realSpectralPVM hA).diag_univ,
      ← ofReal_norm, hunit, ENNReal.ofReal_one, one_pow]
  have hcompl_val : η (everettHitSet A_hyp Oᶜ K y) = μ Oᶜ := by
    rw [etaLoebMeasure_everettHitSet_isClosed_eq hU hx hunit hy hO.isClosed_compl,
      hFaith.loeb_spectral_eq hx hO.isClosed_compl.measurableSet]
  have hadd1 : η (everettHitSet A_hyp O K y) + μ Oᶜ = 1 := by
    rw [← huniv_val, huniv_eq, ← hcompl_val]
    exact (measure_union hdisj
      (measurableSet_everettHitSet U A_hyp hO.isClosed_compl.measurableSet K y)).symm
  have hadd2 : μ O + μ Oᶜ = 1 := by
    rw [measure_add_measure_compl hO.measurableSet]
    dsimp only [μ]
    rw [(A.realSpectralPVM hA).diag_univ, ← ofReal_norm, hunit, ENNReal.ofReal_one, one_pow]
  have hfin : μ Oᶜ ≠ ⊤ := measure_ne_top μ Oᶜ
  exact (ENNReal.add_left_inj hfin).mp (hadd1.trans hadd2.symm)

theorem etaLoebMeasure_everettHitSet_eq_of_mem_goodTrajSet
    [CompleteSpace H] {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {A H_op : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {hH : IsSelfAdjoint H_op}
    (hFaith : IsFaithfulModel hU A_hyp H_op_hyp hA hH)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1) {K : I → ℕ}
    {y : Germ U.toFilter (ℕ → ℕ)} (hy : y ∈ goodTrajSet A_hyp hx K)
    {F : Set ℝ} (hF : MeasurableSet F) :
    etaLoebMeasure U hU K (everettHitSet A_hyp F K y) =
      (A.realSpectralPVM hA).diag (stdPart H_hyp hx) F := by
  let : MeasurableSpace (Germ U.toFilter ℕ) := loebMeasurableSpace U ℕ
  let η := etaLoebMeasure U hU K
  let μ := (A.realSpectralPVM hA).diag (stdPart H_hyp hx)
  have hmono : ∀ {E₁ E₂ : Set ℝ}, E₁ ⊆ E₂ →
      everettHitSet A_hyp E₁ K y ⊆ everettHitSet A_hyp E₂ K y := by
    intro E₁ E₂ hsub j ⟨h1, t, ht, hclose⟩
    exact ⟨h1, t, hsub ht, hclose⟩
  have hle_upper : η (everettHitSet A_hyp F K y) ≤ μ F := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨O, hFO, hO, hμO⟩ := F.exists_isOpen_lt_add (measure_ne_top μ F)
      (ENNReal.coe_pos.mpr hε).ne'
    calc
      η (everettHitSet A_hyp F K y) ≤ η (everettHitSet A_hyp O K y) := measure_mono (hmono hFO)
      _ = μ O := etaLoebMeasure_everettHitSet_isOpen_eq hU hFaith hx hunit hy hO
      _ ≤ μ F + ε := hμO.le
  have hle_lower : μ F ≤ η (everettHitSet A_hyp F K y) := by
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨C, hCF, hC, hμC⟩ := hF.exists_isCompact_lt_add (measure_ne_top μ F)
      (tsub_pos_of_lt hr).ne'
    have hrC : r < μ C := by
      have h1 : r + (μ F - r) < μ C + (μ F - r) := by
        rwa [add_tsub_cancel_of_le hr.le]
      exact (ENNReal.add_lt_add_iff_right (ENNReal.sub_ne_top (measure_ne_top μ F))).mp h1
    calc
      r < μ C := hrC
      _ = loebSpectralMeasure hU A_hyp ⟨φ, hx.1, hx.isFiniteNorm⟩ (stdPartPreimage U C) :=
          (hFaith.loeb_spectral_eq hx hC.measurableSet).symm
      _ = η (everettHitSet A_hyp C K y) :=
          (etaLoebMeasure_everettHitSet_isCompact_eq hU hx hunit hy hC).symm
      _ ≤ η (everettHitSet A_hyp F K y) := measure_mono (hmono hCF)
  exact le_antisymm hle_upper hle_lower

/-- **Theorem 4.2 (``, `main.tex:482-484`) — Continuous-Spectrum Everett
Relative Frequency Theorem**: if `(H_hyp, A_hyp, H_op_hyp)` is a faithful hyperfinite model of
`(H, A, H_op)` and `φ ∈ ns(H_hyp)` has unit standard part `‖st(φ)‖ = 1`, then for sufficiently
large hypernatural `K ≥ K₀`, for `ζ_L^{K, φ}`-almost every trajectory `y` and every Borel set
`F ⊆ ℝ`, the Loeb counting relative frequency `η_L^K({j < K : λ_{y(j)} ∈ st⁻¹(F)})` equals the
standard Born probability `μ^{A, st(φ)}(F)`. -/
theorem everett_continuous_spectrum_relative_frequency
    [CompleteSpace H] {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {A H_op : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {hH : IsSelfAdjoint H_op}
    (hFaith : IsFaithfulModel hU A_hyp H_op_hyp hA hH)
    {φ : Germ U.toFilter H} (hx : IsNearstandard H_hyp φ)
    (hunit : ‖stdPart H_hyp hx‖ = 1)
    {K : I → ℕ} (hK : ∀ᶠ i in U.toFilter, everettUniformThreshold U hU H_hyp i ≤ K i) :
    ∀ᵐ y ∂(zetaLoebMeasure U hU A_hyp hx K),
      ∀ {F : Set ℝ}, MeasurableSet F →
        etaLoebMeasure U hU K (everettHitSet A_hyp F K y) =
          (A.realSpectralPVM hA).diag (stdPart H_hyp hx) F := by
  classical
  let : MeasurableSpace (Germ U.toFilter (ℕ → ℕ)) := loebMeasurableSpace U (ℕ → ℕ)
  let ζ := zetaLoebMeasure U hU A_hyp hx K
  have hgood_meas : MeasurableSet (goodTrajSet A_hyp hx K) :=
    MeasurableSet.iInter fun m ↦ measurableSet_internalSet U (goodTrajStageSet A_hyp hx K m)
  have hgood_one : ζ (goodTrajSet A_hyp hx K) = 1 :=
    zetaLoebMeasure_goodTrajSet_eq_one U hU A_hyp hx hK
  have huniv_one : ζ Set.univ = 1 := by
    set E_univ : U.InternalSet (ℕ → ℕ) :=
      ((fun _ : I ↦ (Set.univ : Set (ℕ → ℕ))) : U.InternalSet (ℕ → ℕ))
    have huniv_int : (Set.univ : Set (Germ U.toFilter (ℕ → ℕ))) =
        Ultrafilter.InternalSet.toSet U E_univ := by
      ext y
      refine Germ.inductionOn y fun f ↦ ?_
      simp [E_univ, Ultrafilter.InternalSet.mem_toSet_iff]
    dsimp only [ζ, zetaLoebMeasure]
    rw [huniv_int, loebFintypeMeasure_internalSet U hU (seqIndexSupport H_hyp K)
      (seqIndexProdWeight A_hyp hx K)
      (fun i y ↦ Finset.prod_nonneg fun j _ ↦ stageSpecProb_nonneg A_hyp hx i (y j.1))
      (seqIndexSupport_sum A_hyp hx K) E_univ, ← ENNReal.ofReal_one]
    congr 1
    have hev : ∀ᶠ i in U.toFilter, internalRep E_univ i = Set.univ :=
      Germ.coe_eq.mp (internalRep_coe E_univ)
    have hsum1 : ∀ᶠ i in U.toFilter,
        (∑ y ∈ (seqIndexSupport H_hyp K i).filter (· ∈ internalRep E_univ i),
          seqIndexProdWeight A_hyp hx K i y) = 1 := by
      filter_upwards [hev] with i hi
      have hfilt : (seqIndexSupport H_hyp K i).filter (· ∈ internalRep E_univ i) =
          seqIndexSupport H_hyp K i := by
        ext y
        simp [hi]
      rw [hfilt, seqIndexSupport_sum]
    exact tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨1, tendsto_const_nhds.congr' (hsum1.mono fun _ h ↦ h.symm)⟩)
      (tendsto_const_nhds.congr' (hsum1.mono fun _ h ↦ h.symm))
  have hcompl_zero : ζ (goodTrajSet A_hyp hx K)ᶜ = 0 := by
    have hadd : ζ (goodTrajSet A_hyp hx K) + ζ (goodTrajSet A_hyp hx K)ᶜ = 1 := by
      rw [measure_add_measure_compl hgood_meas, huniv_one]
    rw [hgood_one] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hcompl_zero
  intro hgood
  apply hy
  intro F hF
  exact etaLoebMeasure_everettHitSet_eq_of_mem_goodTrajSet hU hFaith hx hunit hgood hF

end ContinuousSpectrumEverett

end Papers.arxiv_2106_04544

end
