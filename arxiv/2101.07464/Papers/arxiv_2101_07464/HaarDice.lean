module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.Householder
public import Papers.arxiv_2101_07464.Dynamics
public import Papers.arxiv_2101_07464.HaarDiceStep

/-!
# Householder Dice for Haar Orthogonal and Unitary Ensembles

Formalization of Section 3.3 and Section 3.4 (Haar unitary extension) of `arXiv:2101.07464`
(Yue M. Lu, "Householder Dice"): Lemma 1 (``), pointwise coupling
`` for Algorithm 2 (``, defined in `HaarDiceStep`), and Theorem 2
(``) over both `ℝ` and `ℂ`, proved under standard Lean axioms.

## Main declarations

* `lemma_haar_factorization`, `lemma_haar_factorization_real`, `lemma_haar_factorization_complex`,
  `lemma_haar_factorization_indep`: Lemma 1 (``).
* `haarRepMatrix_mulVec_eq`, `haarRep_one_direct`, `haarRep_two_direct_sub`, `haarRep_two_direct`,
  `haarRep_squareApplyMode_eq`, `squareDirectTrajectory_haarRep_eq`: small-step specializations
  and pointwise/pathwise coupling (``).
* `map_haarRep_eq`, `thm_haar`, `thm_haar_real`, `thm_haar_complex`, `hdHaarTrajectoryGeneral`,
  `thm_haar_general`, `thm_haar_real_general`, `thm_haar_complex_general`: distributional
  invariance and Theorem 2 (``).
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

/-! ### Lemma 1: Recursive Haar factorization (``) -/

section HaarFactorizationLemma

/-- At index `0`, `genHouseholderUnitary 0 v` coincides with `householderUnitUnitary v`. -/
@[simp] theorem genHouseholderUnitary_zero_eq_householderUnitUnitary {𝕜 : Type*} [RCLike 𝕜]
    {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    genHouseholderUnitary (0 : Fin (m + 1)) v = householderUnitUnitary v :=
  Subtype.ext <| by
    rw [coe_genHouseholderUnitary, coe_householderUnitUnitary,
      genHouseholder_zero_eq_householderUnit]

/-- Unified Lemma 1 (``): for any `U(m + 1)`-invariant probability
measure `μg` assigning zero mass to `{0}` and any deterministic `v : Fin (m + 1) → 𝕜`, pushing
`μg.prod (haarProb (U(m)))` forward under `(g, Q_m) ↦ H_0(g)⁻¹ * blk₁(Q_m) * H_0(v)` yields
`haarProb (U(m + 1))`. -/
theorem lemma_haar_factorization {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m : ℕ} {μg : Measure (Fin (m + 1) → 𝕜)}
    [IsProbabilityMeasure μg] (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.1.mulVec = μg)
    (v : Fin (m + 1) → 𝕜) :
    (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜))).map
        (fun p : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 ↦
          (genHouseholderUnitary 0 p.1)⁻¹ * cornerBlockOneUnitary m p.2 *
            genHouseholderUnitary 0 v) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := by
  simpa only [genHouseholderUnitary_zero_eq_householderUnitUnitary] using
    map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb
      hμg_zero hμg_inv (householderUnitUnitary v)

/-- Real Lemma 1 (``, ``): pushing
`(stdRealVecMeasure (m + 1)).prod (haarProb (O(m)))` forward under
`(g, Q_m) ↦ H_0(g) * blk₁(Q_m) * H_0(v)` equals `haarProb (O(m + 1))`. -/
theorem lemma_haar_factorization_real {m : ℕ} (v : Fin (m + 1) → ℝ) :
    ((stdRealVecMeasure (m + 1)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ))).map
        (fun p : (Fin (m + 1) → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
          genHouseholderUnitary 0 p.1 * cornerBlockOneUnitary m p.2 *
            genHouseholderUnitary 0 v) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℝ) := by
  simpa only [genHouseholderUnitary_inv_real] using
    lemma_haar_factorization (stdRealVecMeasure_singleton_zero m)
      map_mulVec_stdRealVecMeasure_unitary v

/-- Complex Lemma 1 (``, ``): pushing
`(stdComplexVecMeasure (m + 1)).prod (haarProb (U(m)))` forward under
`(g, Q_m) ↦ H_0(g)⁻¹ * blk₁(Q_m) * H_0(v)` equals `haarProb (U(m + 1))`. -/
theorem lemma_haar_factorization_complex {m : ℕ} (v : Fin (m + 1) → ℂ) :
    ((stdComplexVecMeasure (m + 1)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ))).map
        (fun p : (Fin (m + 1) → ℂ) × Matrix.unitaryGroup (Fin m) ℂ ↦
          (genHouseholderUnitary 0 p.1)⁻¹ * cornerBlockOneUnitary m p.2 *
            genHouseholderUnitary 0 v) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℂ) :=
  lemma_haar_factorization (stdComplexVecMeasure_singleton_zero m)
    map_mulVec_stdComplexVecMeasure_unitary v

/-- Lemma 1 with independent random `v ~ ν` (``). -/
theorem lemma_haar_factorization_indep {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m : ℕ} {ν : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure ν]
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg] (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.1.mulVec = μg) :
    (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map
        (fun x : (Fin (m + 1) → 𝕜) ×
            ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) ↦
          (genHouseholderUnitary 0 x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 *
            genHouseholderUnitary 0 x.1) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := by
  let V : (Fin (m + 1) → 𝕜) → Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun v ↦ householderUnitUnitary v
  have hV : Measurable V := measurable_householderUnitUnitary
  let F : (Fin (m + 1) → 𝕜) × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) →
      (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun x ↦ (x.1, (householderUnitUnitary x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 * V x.1)
  have hF : Measurable F := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_mul (measurable_unitaryGroup_mul
      (continuous_inv.measurable.comp (measurable_householderUnitUnitary.comp
        (measurable_fst.comp measurable_snd)))
      ((measurable_cornerBlockOneUnitary m).comp (measurable_snd.comp measurable_snd)))
      (hV.comp measurable_fst))
  have hcond := map_prod_snd_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul
    (ν := ν) hμg_zero hμg_inv hV
  have hcomp :
      (fun x : (Fin (m + 1) → 𝕜) × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) ↦
        (genHouseholderUnitary 0 x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 *
          genHouseholderUnitary 0 x.1) =
      Prod.snd ∘ F := by
    funext x; simp [F, V]
  rw [hcomp, ← Measure.map_map measurable_snd hF, hcond, Measure.map_snd_prod, measure_univ,
    one_smul]

end HaarFactorizationLemma

/-! ### Small-step invariant specializations and pathwise coupling (``) -/

section PathwiseCoupling

/-- First-step specialization `` when `mode 0 = .direct`. -/
theorem haarRep_one_direct {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (h1 : 1 ≤ T) (mode : Fin T → AccessMode) (hm0 : mode ⟨0, h1⟩ = .direct)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n 1)
    (Q_sub1 : Matrix.unitaryGroup (Fin (n - 1)) 𝕜) :
    let hn0 : 0 < n := lt_of_lt_of_le h1 hT
    haarRep hT mode f 1 h1 xInit g Q_sub1 =
      (genHouseholderUnitary ⟨0, hn0⟩ (g 0))⁻¹ * blockTailUnitary n 1 Q_sub1 *
        genHouseholderUnitary ⟨0, hn0⟩ (xInit ⟨d, by omega⟩) := by
  dsimp only
  let hn0 : 0 < n := lt_of_lt_of_le h1 hT
  rw [haarRep_step, haarRep_def, haarHDState_zero, haarRepMatrix_def]
  simp only [unitaryPrefixProdRight_zero, inv_one, one_mul, mul_one, hm0, haarStepSub_def,
    map_mul, map_inv, blockTailUnitary_tailBlockOneUnitary]
  have h0_g : blockTailUnitary (𝕜 := 𝕜) n 0
      (tailHouseholderUnitary hn0 (vecTail 0 (g (Fin.last 0)))) =
      genHouseholderUnitary ⟨0, hn0⟩ (g 0) :=
    blockTailUnitary_tailHouseholderUnitary ⟨0, hn0⟩ (g 0)
  have hp0 : haarStepP .direct (fun _ : ℕ ↦ (1 : Matrix.unitaryGroup (Fin n) 𝕜)) (fun _ ↦ 1) 0
      (if h : d + 0 < d + 1 then xInit ⟨d + 0, h⟩ else 0) = xInit ⟨d, by omega⟩ := by
    rw [haarStepP_def, unitaryPrefixProdRight_zero, Submonoid.coe_one, Matrix.one_mulVec]
    dsimp only; split_ifs with h
    · rfl
    · exact absurd (Nat.lt_succ_self d) h
  rw [hp0, h0_g, blockTailUnitary_tailHouseholderUnitary ⟨0, hn0⟩]

/-- Recursive block-tail decomposition `` at step `k = 1` when `mode 1 = .direct`. -/
theorem haarRep_two_direct_sub {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (h2 : 2 ≤ T) (mode : Fin T → AccessMode) (hm1 : mode ⟨1, h2⟩ = .direct)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n 2)
    (Q_sub2 : Matrix.unitaryGroup (Fin (n - 2)) 𝕜) :
    let st1 := haarHDState hT mode f xInit 1 (Nat.le_of_succ_le h2) (fun j ↦ g j.castSucc)
    let p1 := (unitaryPrefixProdRight st1.R 1).1 *ᵥ st1.x ⟨d + 1, by omega⟩
    let hn1 : 1 < n := lt_of_lt_of_le h2 hT
    haarRep hT mode f 2 h2 xInit g Q_sub2 =
      haarRep hT mode f 1 (Nat.le_of_succ_le h2) xInit (fun j ↦ g j.castSucc)
        ((tailHouseholderUnitary hn1 (vecTail 1 (g 1)))⁻¹ * tailBlockOneUnitary hn1 Q_sub2 *
          tailHouseholderUnitary hn1 (vecTail 1 p1)) := by
  dsimp only; rw [haarRep_step]; simp only [hm1, haarStepSub_def, haarStepP_def]; rfl

/-- Two-step expansion `` when `mode 0 = mode 1 = .direct`. -/
theorem haarRep_two_direct {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (h2 : 2 ≤ T) (mode : Fin T → AccessMode) (hm0 : mode ⟨0, by omega⟩ = .direct)
    (hm1 : mode ⟨1, h2⟩ = .direct)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n 2)
    (Q_sub2 : Matrix.unitaryGroup (Fin (n - 2)) 𝕜) :
    let hn0 : 0 < n := lt_of_lt_of_le (by omega : 1 ≤ T) hT
    let hn1 : 1 < n := lt_of_lt_of_le h2 hT
    let st1 := haarHDState hT mode f xInit 1 (Nat.le_of_succ_le h2) (fun j ↦ g j.castSucc)
    let p1 := (unitaryPrefixProdRight st1.R 1).1 *ᵥ st1.x ⟨d + 1, by omega⟩
    haarRep hT mode f 2 h2 xInit g Q_sub2 =
      (genHouseholderUnitary ⟨0, hn0⟩ (g 0))⁻¹ * (genHouseholderUnitary ⟨1, hn1⟩ (g 1))⁻¹ *
        blockTailUnitary n 2 Q_sub2 * genHouseholderUnitary ⟨1, hn1⟩ p1 *
        genHouseholderUnitary ⟨0, hn0⟩ (xInit ⟨d, by omega⟩) := by
  dsimp only
  let hn1 : 1 < n := lt_of_lt_of_le h2 hT
  let st1 := haarHDState hT mode f xInit 1 (Nat.le_of_succ_le h2) (fun j ↦ g j.castSucc)
  let p1 := (unitaryPrefixProdRight st1.R 1).1 *ᵥ st1.x ⟨d + 1, by omega⟩
  rw [haarRep_two_direct_sub hT h2 mode hm1 f xInit g Q_sub2,
    haarRep_one_direct hT (Nat.le_of_succ_le h2) mode hm0]
  simp only [map_mul, map_inv, blockTailUnitary_tailBlockOneUnitary]
  have h1_g : blockTailUnitary (𝕜 := 𝕜) n 1
      (tailHouseholderUnitary hn1 (vecTail 1 (g 1))) = genHouseholderUnitary ⟨1, hn1⟩ (g 1) :=
    blockTailUnitary_tailHouseholderUnitary ⟨1, hn1⟩ (g 1)
  have h1_p : blockTailUnitary (𝕜 := 𝕜) n 1
      (tailHouseholderUnitary hn1 (vecTail 1 p1)) = genHouseholderUnitary ⟨1, hn1⟩ p1 :=
    blockTailUnitary_tailHouseholderUnitary ⟨1, hn1⟩ p1
  rw [h1_g, h1_p]; simp only [mul_assoc]; rfl

private lemma suffixZero_of_genHouseholder {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (k : Fin n)
    (v : Fin n → 𝕜) : ∀ i : Fin n, k.1 + 1 ≤ i.1 → (genHouseholder k v *ᵥ v) i = 0 :=
  (suffixProj_mulVec_eq_zero_iff n (k.1 + 1) _).mp (suffixProj_succ_mulVec_genHouseholder k v)

/-- Single-step matrix-vector action of `haarRepMatrix`: if `L, R` are generalized Householder
reflectors and step `k` matches `x`, then `squareApplyMode (haarRepMatrix n T L R Q_sub).1 m x`
depends only on prefix reflectors up to `k + 1`. -/
theorem haarRepMatrix_mulVec_eq {𝕜 : Type*} [RCLike 𝕜] {n T : ℕ} (hT : T ≤ n)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (hL : ∀ j (hj : j < T), ∃ v, L j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hT⟩ v)
    (hR : ∀ j (hj : j < T), ∃ v, R j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hT⟩ v)
    (Q_sub : Matrix.unitaryGroup (Fin (n - T)) 𝕜) {k : ℕ} (hk : k < T) (x : Fin n → 𝕜)
    (m : AccessMode)
    (hLk : m = .adjoint → L k = genHouseholderUnitary ⟨k, lt_of_lt_of_le hk hT⟩
      ((unitaryPrefixProdRight L k).1 *ᵥ x))
    (hRk : m = .direct → R k = genHouseholderUnitary ⟨k, lt_of_lt_of_le hk hT⟩
      ((unitaryPrefixProdRight R k).1 *ᵥ x)) :
    squareApplyMode (haarRepMatrix n T L R Q_sub).1 m x =
      if m = .direct then
        ((unitaryPrefixProdRight L (k + 1))⁻¹ * R k).1 *ᵥ ((unitaryPrefixProdRight R k).1 *ᵥ x)
      else
        ((unitaryPrefixProdRight R (k + 1))⁻¹ * L k).1 *ᵥ
          ((unitaryPrefixProdRight L k).1 *ᵥ x) := by
  cases m
  · rw [squareApplyMode_direct, haarRepMatrix_def]
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ↓reduceIte]
    set p := (unitaryPrefixProdRight R k).1 *ᵥ x
    set w := (unitaryPrefixProdRight R (k + 1)).1 *ᵥ x
    have hw_eq : w = genHouseholder ⟨k, lt_of_lt_of_le hk hT⟩ p *ᵥ p := by
      rw [show w = (unitaryPrefixProdRight R (k + 1)).1 *ᵥ x from rfl,
        unitaryPrefixProdRight_step, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hRk rfl,
        coe_genHouseholderUnitary]
    have hw_zero : ∀ i : Fin n, k + 1 ≤ i.1 → w i = 0 := by
      rw [hw_eq]; exact suffixZero_of_genHouseholder ⟨k, lt_of_lt_of_le hk hT⟩ p
    have hR_eq : (unitaryPrefixProdRight R T).1 *ᵥ x = w := by
      rw [show w = (unitaryPrefixProdRight R (k + 1)).1 *ᵥ x from rfl,
        coe_unitaryPrefixProdRight, coe_unitaryPrefixProdRight]
      exact prefixProdRight_mulVec_eq_of_suffixZero hk _ x (by
        rw [← coe_unitaryPrefixProdRight]; exact hw_zero) fun j _hrj hjT u hu ↦ by
        obtain ⟨v, hv⟩ := hR j hjT
        rw [hv, coe_genHouseholderUnitary]
        exact genHouseholder_mulVec_of_suffixZero le_rfl v hu
    have hQ_eq : (blockTailUnitary (𝕜 := 𝕜) n T Q_sub).1 *ᵥ w = w := by
      rw [coe_blockTailUnitary]; exact blockTailMatrix_mulVec_of_suffixZero hk Q_sub.1 hw_zero
    have hL_eq : ((unitaryPrefixProdRight L T)⁻¹).1 *ᵥ w =
        ((unitaryPrefixProdRight L (k + 1))⁻¹).1 *ᵥ w := by
      rw [unitaryPrefixProdRight_inv, unitaryPrefixProdRight_inv, coe_unitaryPrefixProdLeft,
        coe_unitaryPrefixProdLeft]
      exact prefixProdLeft_mulVec_eq_of_suffixZero hk _ hw_zero fun j _hrj hjT u hu ↦ by
        obtain ⟨v, hv⟩ := hL j hjT
        rw [show ((L j)⁻¹).1 = (L j).1ᴴ from rfl, hv, coe_genHouseholderUnitary]
        exact genHouseholder_conjTranspose_mulVec_of_suffixZero le_rfl v hu
    rw [hR_eq, hQ_eq, hL_eq, hw_eq, hRk rfl, coe_genHouseholderUnitary]
  · rw [squareApplyMode_adjoint]
    have hinv : (haarRepMatrix n T L R Q_sub).1ᴴ = ((haarRepMatrix n T L R Q_sub)⁻¹).1 := rfl
    rw [hinv, haarRepMatrix_def, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
      ← map_inv (blockTailUnitary n T)]
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, reduceCtorEq, ↓reduceIte]
    set p := (unitaryPrefixProdRight L k).1 *ᵥ x
    set w := (unitaryPrefixProdRight L (k + 1)).1 *ᵥ x
    have hw_eq : w = genHouseholder ⟨k, lt_of_lt_of_le hk hT⟩ p *ᵥ p := by
      rw [show w = (unitaryPrefixProdRight L (k + 1)).1 *ᵥ x from rfl,
        unitaryPrefixProdRight_step, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hLk rfl,
        coe_genHouseholderUnitary]
    have hw_zero : ∀ i : Fin n, k + 1 ≤ i.1 → w i = 0 := by
      rw [hw_eq]; exact suffixZero_of_genHouseholder ⟨k, lt_of_lt_of_le hk hT⟩ p
    have hL_eq : (unitaryPrefixProdRight L T).1 *ᵥ x = w := by
      rw [show w = (unitaryPrefixProdRight L (k + 1)).1 *ᵥ x from rfl,
        coe_unitaryPrefixProdRight, coe_unitaryPrefixProdRight]
      exact prefixProdRight_mulVec_eq_of_suffixZero hk _ x (by
        rw [← coe_unitaryPrefixProdRight]; exact hw_zero) fun j _hrj hjT u hu ↦ by
        obtain ⟨v, hv⟩ := hL j hjT
        rw [hv, coe_genHouseholderUnitary]
        exact genHouseholder_mulVec_of_suffixZero le_rfl v hu
    have hQ_eq : (blockTailUnitary (𝕜 := 𝕜) n T Q_sub⁻¹).1 *ᵥ w = w := by
      rw [coe_blockTailUnitary]; exact blockTailMatrix_mulVec_of_suffixZero hk Q_sub⁻¹.1 hw_zero
    have hR_eq : ((unitaryPrefixProdRight R T)⁻¹).1 *ᵥ w =
        ((unitaryPrefixProdRight R (k + 1))⁻¹).1 *ᵥ w := by
      rw [unitaryPrefixProdRight_inv, unitaryPrefixProdRight_inv, coe_unitaryPrefixProdLeft,
        coe_unitaryPrefixProdLeft]
      exact prefixProdLeft_mulVec_eq_of_suffixZero hk _ hw_zero fun j _hrj hjT u hu ↦ by
        obtain ⟨v, hv⟩ := hR j hjT
        rw [show ((R j)⁻¹).1 = (R j).1ᴴ from rfl, hv, coe_genHouseholderUnitary]
        exact genHouseholder_conjTranspose_mulVec_of_suffixZero le_rfl v hu
    rw [hL_eq, hQ_eq, hR_eq, hw_eq, hLk rfl, coe_genHouseholderUnitary]

/-- Claim (b) (``): at every step `t : Fin T`, applying `(haarRep T ... Q_sub).1`
in mode `mode t` to `hdHaarTrajectory ... ⟨d + t.1, _⟩` matches `haarYOracle`. -/
theorem haarRep_squareApplyMode_eq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T)
    (Q_sub : Matrix.unitaryGroup (Fin (n - T)) 𝕜) (t : Fin T) :
    squareApplyMode (haarRep hT mode f T le_rfl xInit g Q_sub).1 (mode t)
        (hdHaarTrajectory hT mode f xInit g ⟨d + t.1, by omega⟩) =
      haarYOracle hT mode g t
        (fun j : Fin (d + t.1 + 1) ↦ hdHaarTrajectory hT mode f xInit g ⟨j.1, by omega⟩) := by
  set st := haarHDState hT mode f xInit T le_rfl g
  set st_k := haarHDState hT mode f xInit t.1 (Nat.le_of_lt t.isLt) (fun j ↦ g ⟨j.1, by omega⟩)
  set st_k1 := haarHDState hT mode f xInit (t.1 + 1) t.isLt (fun j ↦ g ⟨j.1, by omega⟩)
  have hpref_k := haarHDState_prefix_congr hT mode f xInit (Nat.le_of_lt t.isLt) le_rfl g
  have hpref_k1 := haarHDState_prefix_congr hT mode f xInit t.isLt le_rfl g
  dsimp only at hpref_k hpref_k1
  have hxt : st.x ⟨d + t.1, by omega⟩ = st_k.x ⟨d + t.1, by omega⟩ := hpref_k.1 _ le_rfl
  have hLk_pre : unitaryPrefixProdRight st.L t.1 = unitaryPrefixProdRight st_k.L t.1 :=
    unitaryPrefixProdRight_congr fun j hj ↦ (hpref_k.2 j hj).1
  have hRk_pre : unitaryPrefixProdRight st.R t.1 = unitaryPrefixProdRight st_k.R t.1 :=
    unitaryPrefixProdRight_congr fun j hj ↦ (hpref_k.2 j hj).2
  have hLk1_pre :
      unitaryPrefixProdRight st.L (t.1 + 1) = unitaryPrefixProdRight st_k1.L (t.1 + 1) :=
    unitaryPrefixProdRight_congr fun j hj ↦ (hpref_k1.2 j hj).1
  have hRk1_pre :
      unitaryPrefixProdRight st.R (t.1 + 1) = unitaryPrefixProdRight st_k1.R (t.1 + 1) :=
    unitaryPrefixProdRight_congr fun j hj ↦ (hpref_k1.2 j hj).2
  have hL_self : st.L t.1 = st_k1.L t.1 := (hpref_k1.2 t.1 (Nat.lt_succ_self t.1)).1
  have hR_self : st.R t.1 = st_k1.R t.1 := (hpref_k1.2 t.1 (Nat.lt_succ_self t.1)).2
  have hL_mem : ∀ j (hj : j < T),
      ∃ v, st.L j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hT⟩ v :=
    fun j hj ↦ (haarHDState_reflector_mem hT mode f xInit T le_rfl g j hj).1
  have hR_mem : ∀ j (hj : j < T),
      ∃ v, st.R j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hT⟩ v :=
    fun j hj ↦ (haarHDState_reflector_mem hT mode f xInit T le_rfl g j hj).2
  have hLk_eq : mode t = .adjoint →
      st.L t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hT⟩
        ((unitaryPrefixProdRight st.L t.1).1 *ᵥ st.x ⟨d + t.1, by omega⟩) := by
    intro hm; rw [hL_self]; dsimp only [st_k1]; rw [haarHDState_succ]; dsimp only
    rw [Function.update_self, haarStepL_def, hm]; dsimp only; rw [haarStepP_def]
    change genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hT⟩
        ((unitaryPrefixProdRight st_k.L t.1).1 *ᵥ st_k.x ⟨d + t.1, by omega⟩) = _
    rw [← hxt, ← hLk_pre]
  have hRk_eq : mode t = .direct →
      st.R t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hT⟩
        ((unitaryPrefixProdRight st.R t.1).1 *ᵥ st.x ⟨d + t.1, by omega⟩) := by
    intro hm; rw [hR_self]; dsimp only [st_k1]; rw [haarHDState_succ]; dsimp only
    rw [Function.update_self, haarStepR_def, hm]; dsimp only; rw [haarStepP_def]
    change genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hT⟩
        ((unitaryPrefixProdRight st_k.R t.1).1 *ᵥ st_k.x ⟨d + t.1, by omega⟩) = _
    rw [← hxt, ← hRk_pre]
  have hmain := haarRepMatrix_mulVec_eq hT st.L st.R hL_mem hR_mem Q_sub t.isLt
    (st.x ⟨d + t.1, by omega⟩) (mode t) hLk_eq hRk_eq
  have hlr : haarLRFromHist hT mode g t.1 (Nat.le_of_lt t.isLt)
      (fun j : Fin (d + t.1 + 1) ↦ hdHaarTrajectory hT mode f xInit g ⟨j.1, by omega⟩) =
      (st_k.L, st_k.R) := by
    refine haarLRFromHist_eq_haarHDState hT mode f xInit g t.1 (Nat.le_of_lt t.isLt) _ fun i ↦ ?_
    rw [hdHaarTrajectory_def]
    exact hpref_k.1 ⟨i.1, by omega⟩ (Nat.lt_succ_iff.mp i.isLt)
  rw [haarYOracle_def]; dsimp only; rw [hlr, hdHaarTrajectory_def, haarRep_def]
  change squareApplyMode (haarRepMatrix n T st.L st.R Q_sub).1 (mode t)
      (st.x ⟨d + t.1, by omega⟩) =
    haarStepY (mode t) st_k.L st_k.R t.1 (lt_of_lt_of_le t.isLt hT)
      (st.x ⟨d + t.1, by omega⟩) (g t)
  rw [hmain, hxt, haarStepY_def]
  cases hm : mode t <;> simp only [↓reduceIte, haarStepP_def, haarStepL_def, haarStepR_def]
  · rw [hRk_pre, hLk1_pre, hR_self]; dsimp only [st_k1]; rw [haarHDState_succ]; dsimp only
    simp only [hm, haarStepL_def, haarStepR_def, haarStepP_def, Function.update_self]; rfl
  · rw [hLk_pre, hRk1_pre, hL_self]; dsimp only [st_k1]; rw [haarHDState_succ]; dsimp only
    simp only [hm, haarStepL_def, haarStepR_def, haarStepP_def, Function.update_self]; rfl

/-- Pathwise coupling: for ALL `xInit, g, Q_sub`, running `squareDirectTrajectory` on
`(haarRep hT mode f T le_rfl xInit g Q_sub).1` yields `hdHaarTrajectory hT mode f xInit g`. -/
theorem squareDirectTrajectory_haarRep_eq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T)
    (Q_sub : Matrix.unitaryGroup (Fin (n - T)) 𝕜) :
    squareDirectTrajectory mode (haarRep hT mode f T le_rfl xInit g Q_sub).1 f xInit =
      hdHaarTrajectory hT mode f xInit g := by
  rw [hdHaarTrajectory_eq_squareOracleIterate]
  refine squareDirectTrajectory_eq_squareOracleIterate mode _ (haarYOracle hT mode g) f xInit ?_
  intro t; rw [← hdHaarTrajectory_eq_squareOracleIterate]
  exact haarRep_squareApplyMode_eq hT mode f xInit g Q_sub t

end PathwiseCoupling

/-! ### Distributional invariance and Theorem 2 (``) -/

section Theorem2

private lemma pi_singleton_zero_eq_zero {𝕜 : Type*} [Zero 𝕜] [MeasurableSpace 𝕜]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ {0} = 0) {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦ μ₀) ({0} : Set (Fin m → 𝕜)) = 0 := by
  rw [Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) hμ₀

/-- Claim (a): inductive Haar invariance of `haarRep k` for all `k ≤ T`. -/
theorem map_haarRep_eq {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀_zero : μ₀ {0} = 0)
    (hμ₀_inv : ∀ m (U : Matrix.unitaryGroup (Fin m) 𝕜),
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.1.mulVec = Measure.pi fun _ : Fin m ↦ μ₀)
    {ν : Measure (Fin (d + 1) → Fin n → 𝕜)} [SFinite ν] :
    ∀ (k : ℕ) (hk : k ≤ T),
      (ν.prod ((haarStepMeasurePrefix μ₀ n k).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - k)) 𝕜)))).map
          (fun x : (Fin (d + 1) → Fin n → 𝕜) ×
              (HaarStepVecs 𝕜 n k × Matrix.unitaryGroup (Fin (n - k)) 𝕜) ↦
            (x.1, haarRep hT mode f k hk x.1 x.2.1 x.2.2)) =
        ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜))
  | 0, hk => by
    let η : Measure (Matrix.unitaryGroup (Fin n) 𝕜) := TauCeti.haarProb _
    have hcomp :
        (fun x : (Fin (d + 1) → Fin n → 𝕜) ×
            (HaarStepVecs 𝕜 n 0 × Matrix.unitaryGroup (Fin (n - 0)) 𝕜) ↦
          (x.1, haarRep hT mode f 0 hk x.1 x.2.1 x.2.2)) =
        Prod.map id Prod.snd := by
      funext x; exact Prod.ext rfl (haarRep_zero hT mode f x.1 x.2.1 x.2.2)
    have hfst : ((haarStepMeasurePrefix μ₀ n 0).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - 0)) 𝕜))).map Prod.snd = η := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]; rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, hfst]
  | k + 1, hk1 => by
    let hk : k ≤ T := Nat.le_of_succ_le hk1
    let hk_n : k < n := lt_of_lt_of_le hk1 hT
    let α := (Fin (d + 1) → Fin n → 𝕜) × HaarStepVecs 𝕜 n k
    let να : Measure α := ν.prod (haarStepMeasurePrefix μ₀ n k)
    let μ_vec : Measure (Fin n → 𝕜) := Measure.pi fun _ : Fin n ↦ μ₀
    let μ_tail : Measure (Fin (n - k) → 𝕜) := Measure.pi fun _ : Fin (n - k) ↦ μ₀
    let η_k : Measure (Matrix.unitaryGroup (Fin (n - k)) 𝕜) := TauCeti.haarProb _
    let η_k1 : Measure (Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) := TauCeti.haarProb _
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ (Fin n → 𝕜)) (Fin.last k)
    have hmp_e : MeasurePreserving e (haarStepMeasurePrefix μ₀ n (k + 1))
        (μ_vec.prod (haarStepMeasurePrefix μ₀ n k)) := by
      rw [haarStepMeasurePrefix_def, haarStepMeasurePrefix_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ_vec) (Fin.last k)
    have hmp1 := (MeasurePreserving.id ν).prod (hmp_e.prod (MeasurePreserving.id η_k1))
    have hmp2 := (MeasurePreserving.id ν).prod
      ((Measure.measurePreserving_swap (μ := μ_vec) (ν := haarStepMeasurePrefix μ₀ n k)).prod
        (MeasurePreserving.id η_k1))
    have hmp3 := (MeasurePreserving.id ν).prod (measurePreserving_prodAssoc
      (haarStepMeasurePrefix μ₀ n k) μ_vec η_k1)
    have hmp4 := (measurePreserving_prodAssoc ν (haarStepMeasurePrefix μ₀ n k)
      (μ_vec.prod η_k1)).symm
    let rearr : (Fin (d + 1) → Fin n → 𝕜) ×
          (HaarStepVecs 𝕜 n (k + 1) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
        α × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
      ((MeasurableEquiv.prodAssoc (α := Fin (d + 1) → Fin n → 𝕜)
          (β := HaarStepVecs 𝕜 n k)
          (γ := (Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜)).symm ∘
        Prod.map id (MeasurableEquiv.prodAssoc (α := HaarStepVecs 𝕜 n k)
          (β := Fin n → 𝕜) (γ := Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜))) ∘
        (Prod.map id (Prod.map Prod.swap id) ∘ Prod.map id (Prod.map e id))
    have hrearr_mp : MeasurePreserving rearr
        (ν.prod ((haarStepMeasurePrefix μ₀ n (k + 1)).prod η_k1))
        (να.prod (μ_vec.prod η_k1)) := hmp4.comp (hmp3.comp (hmp2.comp hmp1))
    let tailProj : α × ((Fin n → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
        α × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :=
      Prod.map id (Prod.map (vecTail k) id)
    have htailProj_meas : Measurable tailProj :=
      measurable_id.prodMap ((measurable_vecTail k).prodMap measurable_id)
    have htailProj_map :
        (να.prod (μ_vec.prod η_k1)).map tailProj = να.prod (μ_tail.prod η_k1) := by
      rw [← Measure.map_prod_map _ _ measurable_id ((measurable_vecTail k).prodMap measurable_id),
        Measure.map_id, ← Measure.map_prod_map _ _ (measurable_vecTail k) measurable_id,
        Measure.map_id, map_vecTail_pi μ₀ n k]
    let p : α → Fin n → 𝕜 := fun a ↦
      let st := haarHDState hT mode f a.1 k hk a.2
      haarStepP (mode ⟨k, hk1⟩) st.L st.R k (st.x ⟨d + k, by omega⟩)
    have hst_meas := measurable_haarHDState hT mode f hf Prod.fst measurable_fst k hk Prod.snd
      measurable_snd
    have hp_meas : Measurable p := by
      have hxt : Measurable fun a : α ↦
          (haarHDState hT mode f a.1 k hk a.2).x ⟨d + k, by omega⟩ :=
        (measurable_pi_apply _).comp hst_meas.1
      exact measurable_haarStepP (mode ⟨k, hk1⟩) hst_meas.2.1 hst_meas.2.2 k hxt
    have hμ_tail_zero : μ_tail {0} = 0 := pi_singleton_zero_eq_zero hμ₀_zero (by omega)
    have hμ_tail_inv : ∀ U : Matrix.unitaryGroup (Fin (n - k)) 𝕜,
        μ_tail.map U.1.mulVec = μ_tail := hμ₀_inv (n - k)
    let stageStep : α × ((Fin (n - k) → 𝕜) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) →
        α × Matrix.unitaryGroup (Fin (n - k)) 𝕜 :=
      fun x ↦ match mode ⟨k, hk1⟩ with
        | .direct => (x.1, (tailHouseholderUnitary hk_n x.2.1)⁻¹ *
            tailBlockOneUnitary hk_n x.2.2 * tailHouseholderUnitary hk_n (vecTail k (p x.1)))
        | .adjoint => (x.1, (tailHouseholderUnitary hk_n (vecTail k (p x.1)))⁻¹ *
            tailBlockOneUnitary hk_n x.2.2 * tailHouseholderUnitary hk_n x.2.1)
    have hstageStep_meas : Measurable stageStep := by
      have hgk : Measurable fun x : α × ((Fin (n - k) → 𝕜) ×
          Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) ↦ tailHouseholderUnitary hk_n x.2.1 :=
        (measurable_tailHouseholderUnitary hk_n).comp (measurable_fst.comp measurable_snd)
      have hQ : Measurable fun x : α × ((Fin (n - k) → 𝕜) ×
          Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) ↦ tailBlockOneUnitary hk_n x.2.2 := by
        simp_rw [tailBlockOneUnitary_def]
        exact (unitaryGroupReindex _).symm.continuous.measurable.comp
          ((measurable_cornerBlockOneUnitary _).comp
            ((unitaryGroupReindex _).continuous.measurable.comp
              (measurable_snd.comp measurable_snd)))
      have hp_tail : Measurable fun x : α × ((Fin (n - k) → 𝕜) ×
          Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) ↦
          tailHouseholderUnitary hk_n (vecTail k (p x.1)) :=
        (measurable_tailHouseholderUnitary hk_n).comp
          ((measurable_vecTail k).comp (hp_meas.comp measurable_fst))
      cases hm : mode ⟨k, hk1⟩ <;> simp only [stageStep, hm]
      · exact measurable_fst.prodMk
          (measurable_unitaryGroup_mul
            (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hgk) hQ) hp_tail)
      · exact measurable_fst.prodMk
          (measurable_unitaryGroup_mul
            (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hp_tail) hQ) hgk)
    have hstageStep_map :
        (να.prod (μ_tail.prod η_k1)).map stageStep = να.prod η_k := by
      cases hm : mode ⟨k, hk1⟩
      · simpa only [stageStep, hm] using
          map_prod_snd_tail_householder_haar (ν := να) hk_n hp_meas hμ_tail_zero hμ_tail_inv
      · simpa only [stageStep, hm] using
          map_prod_snd_tail_householder_haar_right (ν := να) hk_n hp_meas hμ_tail_zero hμ_tail_inv
    let assocK : α × Matrix.unitaryGroup (Fin (n - k)) 𝕜 →
        (Fin (d + 1) → Fin n → 𝕜) ×
          (HaarStepVecs 𝕜 n k × Matrix.unitaryGroup (Fin (n - k)) 𝕜) :=
      MeasurableEquiv.prodAssoc
    have hassocK_mp : MeasurePreserving assocK (να.prod η_k)
        (ν.prod ((haarStepMeasurePrefix μ₀ n k).prod η_k)) :=
      measurePreserving_prodAssoc ν (haarStepMeasurePrefix μ₀ n k) η_k
    let applyIH : (Fin (d + 1) → Fin n → 𝕜) ×
          (HaarStepVecs 𝕜 n k × Matrix.unitaryGroup (Fin (n - k)) 𝕜) →
        (Fin (d + 1) → Fin n → 𝕜) × Matrix.unitaryGroup (Fin n) 𝕜 :=
      fun x ↦ (x.1, haarRep hT mode f k hk x.1 x.2.1 x.2.2)
    have happlyIH_meas : Measurable applyIH :=
      measurable_fst.prodMk (measurable_haarRep hT mode f hf k hk measurable_fst
        (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    have hcomp :
        (fun x : (Fin (d + 1) → Fin n → 𝕜) ×
            (HaarStepVecs 𝕜 n (k + 1) × Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) ↦
          (x.1, haarRep hT mode f (k + 1) hk1 x.1 x.2.1 x.2.2)) =
        applyIH ∘ assocK ∘ stageStep ∘ tailProj ∘ rearr := by
      funext ⟨xInit, ⟨g, Q_sub'⟩⟩
      have he_eq : e g = (g (Fin.last k), fun j : Fin k ↦ g j.castSucc) := by
        ext <;> simp [e, MeasurableEquiv.piFinSuccAbove]; rfl
      have hrearr : rearr (xInit, g, Q_sub') =
          ((xInit, fun j : Fin k ↦ g j.castSucc), (g (Fin.last k), Q_sub')) := by
        dsimp only [rearr, Function.comp_apply, Prod.map_apply, id_eq]; rw [he_eq]; rfl
      have hstep_apply : (applyIH ∘ assocK ∘ stageStep ∘ tailProj ∘ rearr) (xInit, g, Q_sub') =
          (xInit, haarRep hT mode f k hk xInit (fun j : Fin k ↦ g j.castSucc)
            (haarStepSub (mode ⟨k, hk1⟩) k hk_n
              (p (xInit, fun j : Fin k ↦ g j.castSucc)) (g (Fin.last k)) Q_sub')) := by
        dsimp only [Function.comp_apply]; rw [hrearr]
        dsimp only [tailProj, stageStep, assocK, applyIH, Prod.map_apply, id_eq]
        simp only [haarStepSub_def]; cases mode ⟨k, hk1⟩ <;> rfl
      rw [hstep_apply]; refine Prod.ext rfl ?_; rw [haarRep_step]
    rw [hcomp, ← Measure.map_map happlyIH_meas (hassocK_mp.measurable.comp
        (hstageStep_meas.comp (htailProj_meas.comp hrearr_mp.measurable))),
      ← Measure.map_map hassocK_mp.measurable (hstageStep_meas.comp (htailProj_meas.comp
        hrearr_mp.measurable)),
      ← Measure.map_map hstageStep_meas (htailProj_meas.comp hrearr_mp.measurable),
      ← Measure.map_map htailProj_meas hrearr_mp.measurable,
      hrearr_mp.map_eq, htailProj_map, hstageStep_map, hassocK_mp.map_eq]
    exact map_haarRep_eq hT mode f hf hμ₀_zero hμ₀_inv k hk

/-- Unified Theorem 2 (``) for `squareDirectTrajectory`. -/
theorem thm_haar {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (Fin (d + 1) → Fin n → 𝕜)) [IsProbabilityMeasure ν]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀_zero : μ₀ {0} = 0)
    (hμ₀_inv : ∀ m (U : Matrix.unitaryGroup (Fin m) 𝕜),
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.1.mulVec = Measure.pi fun _ : Fin m ↦ μ₀) :
    (ν.prod (haarStepMeasure μ₀ n T)).map (fun p ↦ hdHaarTrajectory hT mode f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜))).map
        (fun p ↦ squareDirectTrajectory mode p.2.1 f p.1) := by
  let ηT : Measure (Matrix.unitaryGroup (Fin (n - T)) 𝕜) := TauCeti.haarProb _
  let dir : (Fin (d + 1) → Fin n → 𝕜) × Matrix.unitaryGroup (Fin n) 𝕜 →
      Fin (T + d + 1) → Fin n → 𝕜 :=
    fun p ↦ squareDirectTrajectory mode p.2.1 f p.1
  have hdir_meas : Measurable dir := by
    have hsw : Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) × Matrix.unitaryGroup (Fin n) 𝕜 ↦
        (p.2.1, p.1) := (measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst
    exact (measurable_squareDirectTrajectory mode f hf).comp hsw
  let repMap : (Fin (d + 1) → Fin n → 𝕜) ×
        (HaarStepVecs 𝕜 n T × Matrix.unitaryGroup (Fin (n - T)) 𝕜) →
      (Fin (d + 1) → Fin n → 𝕜) × Matrix.unitaryGroup (Fin n) 𝕜 :=
    fun x ↦ (x.1, haarRep hT mode f T le_rfl x.1 x.2.1 x.2.2)
  have hrep_meas : Measurable repMap :=
    measurable_fst.prodMk (measurable_haarRep hT mode f hf T le_rfl measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hrep := map_haarRep_eq hT mode f hf hμ₀_zero hμ₀_inv (ν := ν) T le_rfl
  have h1 : (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜))).map dir =
      (ν.prod ((haarStepMeasurePrefix μ₀ n T).prod ηT)).map (dir ∘ repMap) := by
    rw [← hrep, Measure.map_map hdir_meas hrep_meas]
  have h2 : dir ∘ repMap =
      (fun p : (Fin (d + 1) → Fin n → 𝕜) × HaarStepVecs 𝕜 n T ↦
        hdHaarTrajectory hT mode f p.1 p.2) ∘ Prod.map id Prod.fst := by
    funext x; exact squareDirectTrajectory_haarRep_eq hT mode f x.1 x.2.1 x.2.2
  have hproj : (ν.prod ((haarStepMeasurePrefix μ₀ n T).prod ηT)).map (Prod.map id Prod.fst) =
      ν.prod (haarStepMeasure μ₀ n T) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul, haarStepMeasurePrefix_eq_haarStepMeasure]
  rw [h1, h2, ← Measure.map_map (measurable_hdHaarTrajectory hT mode f hf)
    (measurable_id.prodMap measurable_fst), hproj]

/-- Theorem 2 (``) over `ℝ` for `squareDirectTrajectory`: Algorithm 2 has the
exact same trajectory law as direct simulation with `Q ~ Haar(O(n))`. -/
theorem thm_haar_real {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → ℝ) → (Fin (d + 1) → Fin n → ℝ) → (Fin n → ℝ))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (Fin (d + 1) → Fin n → ℝ)) [IsProbabilityMeasure ν] :
    (ν.prod (haarStepMeasure (gaussianReal 0 1) n T)).map
        (fun p ↦ hdHaarTrajectory hT mode f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℝ))).map
        (fun p ↦ squareDirectTrajectory mode p.2.1 f p.1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact thm_haar hT mode f hf ν (measure_singleton 0) fun m U ↦ by
    rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure_unitary U

/-- Theorem 2 (``) over `ℂ` for `squareDirectTrajectory`: Algorithm 2 has the
exact same trajectory law as direct simulation with `Q ~ Haar(U(n))`. -/
theorem thm_haar_complex {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → ℂ) → (Fin (d + 1) → Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (Fin (d + 1) → Fin n → ℂ)) [IsProbabilityMeasure ν] :
    (ν.prod (haarStepMeasure stdComplexGaussian n T)).map
        (fun p ↦ hdHaarTrajectory hT mode f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))).map
        (fun p ↦ squareDirectTrajectory mode p.2.1 f p.1) :=
  thm_haar hT mode f hf ν stdComplexGaussian_singleton_zero fun m U ↦ by
    rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure_unitary U

/-- General `directTrajectory` (`m = n`) wrapper for Algorithm 2. -/
def hdHaarTrajectoryGeneral {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode) (g : HaarStepVecs 𝕜 n T) :
    TrajVec 𝕜 n n T d initMode mode finalMode :=
  let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
    fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
      (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
        (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
  let xInitSq : Fin (d + 1) → Fin n → 𝕜 :=
    fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
  fun i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm
    (hdHaarTrajectory hT mode fSq xInitSq g i)

/-- Definitional expansion of `hdHaarTrajectoryGeneral`. -/
theorem hdHaarTrajectoryGeneral_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode) (g : HaarStepVecs 𝕜 n T) :
    hdHaarTrajectoryGeneral hT f xInit g =
      let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
        fun t y win ↦ castVec
          (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
          (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
            (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm
            (win j)))
      let xInitSq : Fin (d + 1) → Fin n → 𝕜 :=
        fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
      fun i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm
        (hdHaarTrajectory hT mode fSq xInitSq g i) := (rfl)

/-- Theorem 2 (``) bridged to `directTrajectory` (`m = n`) for `RCLike 𝕜`. -/
theorem thm_haar_general {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {n T d : ℕ} (hT : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec 𝕜 n n T d initMode mode finalMode)) [IsProbabilityMeasure ν]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] (hμ₀_zero : μ₀ {0} = 0)
    (hμ₀_inv : ∀ m (U : Matrix.unitaryGroup (Fin m) 𝕜),
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.1.mulVec = Measure.pi fun _ : Fin m ↦ μ₀) :
    (ν.prod (haarStepMeasure μ₀ n T)).map (fun p ↦ hdHaarTrajectoryGeneral hT f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜))).map
        (fun p ↦ directTrajectory p.2.1 f p.1) := by
  let castInit : InitVec 𝕜 n n T d initMode mode finalMode → (Fin (d + 1) → Fin n → 𝕜) :=
    fun xInit i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
  let fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜) :=
    fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
      (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
        (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
  let castTraj : (Fin (T + d + 1) → Fin n → 𝕜) → TrajVec 𝕜 n n T d initMode mode finalMode :=
    fun x i ↦ castVec (trajDim_square n T d initMode mode finalMode i).symm (x i)
  have hcastInit : Measurable castInit :=
    measurable_pi_iff.mpr fun i ↦ (measurable_castVec _).comp (measurable_pi_apply i)
  have hfSq : ∀ t : Fin T, Measurable (Function.uncurry (fSq t)) := fun t ↦
    (measurable_castVec _).comp ((hf t).comp (((measurable_castVec _).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_castVec _).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  have hcastTraj : Measurable castTraj :=
    measurable_pi_iff.mpr fun i ↦ (measurable_castVec _).comp (measurable_pi_apply i)
  have hsq_meas : Measurable (fun p : (Fin (d + 1) → Fin n → 𝕜) × HaarStepVecs 𝕜 n T ↦
      hdHaarTrajectory hT mode fSq p.1 p.2) := measurable_hdHaarTrajectory hT mode fSq hfSq
  have hdir_meas : Measurable (fun p : (Fin (d + 1) → Fin n → 𝕜) × Matrix.unitaryGroup (Fin n) 𝕜 ↦
      squareDirectTrajectory mode p.2.1 fSq p.1) :=
    (measurable_squareDirectTrajectory mode fSq hfSq).comp
      ((measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst)
  have hν_prob : IsProbabilityMeasure (ν.map castInit) :=
    ⟨by rw [Measure.map_apply hcastInit MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hbase := thm_haar hT mode fSq hfSq (ν.map castInit) hμ₀_zero hμ₀_inv
  have hL_fun : (fun p : InitVec 𝕜 n n T d initMode mode finalMode × HaarStepVecs 𝕜 n T ↦
        hdHaarTrajectoryGeneral hT f p.1 p.2) =
      castTraj ∘ (fun p ↦ hdHaarTrajectory hT mode fSq p.1 p.2) ∘ Prod.map castInit id := by
    funext ⟨xInit, g⟩; rw [hdHaarTrajectoryGeneral_def]; rfl
  have hR_fun : (fun p : InitVec 𝕜 n n T d initMode mode finalMode ×
        Matrix.unitaryGroup (Fin n) 𝕜 ↦ directTrajectory p.2.1 f p.1) =
      castTraj ∘ (fun p ↦ squareDirectTrajectory mode p.2.1 fSq p.1) ∘ Prod.map castInit id := by
    funext ⟨xInit, Q⟩ i
    have heq := directTrajectory_square_eq Q.1 f xInit fSq (castInit xInit)
      (fun _ ↦ rfl) (fun t y win ↦ by simp [fSq]) i
    have heq' := congrArg (castVec (trajDim_square n T d initMode mode finalMode i).symm) heq
    rw [castVec_symm_castVec] at heq'
    exact heq'
  rw [hL_fun, hR_fun,
    ← Measure.map_map hcastTraj (hsq_meas.comp (hcastInit.prodMap measurable_id)),
    ← Measure.map_map hcastTraj (hdir_meas.comp (hcastInit.prodMap measurable_id)),
    ← Measure.map_map hsq_meas (hcastInit.prodMap measurable_id),
    ← Measure.map_map hdir_meas (hcastInit.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hcastInit measurable_id,
    ← Measure.map_prod_map _ _ hcastInit measurable_id,
    Measure.map_id, Measure.map_id, hbase]

/-- Real Theorem 2 (``) in general `directTrajectory` (`m = n`) form. -/
theorem thm_haar_real_general {n T d : ℕ} (hT : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℝ n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec ℝ n n T d initMode mode finalMode)) [IsProbabilityMeasure ν] :
    (ν.prod (haarStepMeasure (gaussianReal 0 1) n T)).map
        (fun p ↦ hdHaarTrajectoryGeneral hT f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℝ))).map
        (fun p ↦ directTrajectory p.2.1 f p.1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact thm_haar_general hT f hf ν (measure_singleton 0) fun m U ↦ by
    rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure_unitary U

/-- Complex Theorem 2 (``) in general `directTrajectory` (`m = n`) form. -/
theorem thm_haar_complex_general {n T d : ℕ} (hT : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℂ n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec ℂ n n T d initMode mode finalMode)) [IsProbabilityMeasure ν] :
    (ν.prod (haarStepMeasure stdComplexGaussian n T)).map
        (fun p ↦ hdHaarTrajectoryGeneral hT f p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))).map
        (fun p ↦ directTrajectory p.2.1 f p.1) :=
  thm_haar_general hT f hf ν stdComplexGaussian_singleton_zero fun m U ↦ by
    rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure_unitary U

end Theorem2

end Papers.arxiv_2101_07464
