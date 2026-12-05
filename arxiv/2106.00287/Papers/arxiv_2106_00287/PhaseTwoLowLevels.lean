module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.PhaseTwoNoise

import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Two Low-Degree Fourier Estimation and Correlation Maximization (Lemma 5.7)

Formalizes the reusable low-degree restriction Fourier table sampler `algLowDegRound`, the exact
Fourier restriction bridge `fourierCoeff_fz_eq_restrictOn`, and **Lemma 5.7**
(`algPhaseTwo`, `lemma_phase_two_correctness`, `main-no-comments.tex:1311-1367`) of Iyer, Tal, and
Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

/-! ### Reusable Low-Degree Restriction Table Sampler & Lemma 5.7 (`algPhaseTwo`) -/

section PhaseTwoAlgorithm

/-- Canonical duplicate-free list of subsets of `Fin k'` of size at most `ζ`. -/
public noncomputable def lowDegList (k' ζ : ℕ) : List (Finset (Fin k')) :=
  ((univ : Finset (Fin k')).powerset.filter fun S ↦ #S ≤ ζ).toList

public theorem mem_lowDegList {k' ζ : ℕ} {S : Finset (Fin k')} :
    S ∈ lowDegList k' ζ ↔ #S ≤ ζ := by
  simp [lowDegList]

public theorem nodup_lowDegList (k' ζ : ℕ) : (lowDegList k' ζ).Nodup :=
  Finset.nodup_toList _

public theorem length_lowDegList_le (k' ζ : ℕ) :
    (lowDegList k' ζ).length ≤ (ζ + 1) * max 1 (k' ^ ζ) := by
  rw [lowDegList, Finset.length_toList]
  have hpart : ((univ : Finset (Fin k')).powerset.filter fun S ↦ #S ≤ ζ) =
      (range (ζ + 1)).biUnion fun j ↦ (univ : Finset (Fin k')).powersetCard j := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
      mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨#S, h, rfl⟩, by rintro ⟨j, hj, rfl⟩; exact hj⟩
  rw [hpart]
  calc #((range (ζ + 1)).biUnion fun j ↦ (univ : Finset (Fin k')).powersetCard j)
      ≤ ∑ j ∈ range (ζ + 1), #((univ : Finset (Fin k')).powersetCard j) := card_biUnion_le
    _ = ∑ j ∈ range (ζ + 1), k'.choose j := by simp [card_powersetCard]
    _ ≤ ∑ _j ∈ range (ζ + 1), max 1 (k' ^ ζ) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ ζ := Nat.lt_succ_iff.mp (mem_range.mp hj)
        by_cases hk'0 : k' = 0
        · subst hk'0
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · simp
          · simp [Nat.choose_eq_zero_of_lt hj_pos]
        · have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk'0
          exact (nat_choose_le_pow k' j).trans
            ((Nat.pow_le_pow_right hk'1 hj_le).trans (le_max_right 1 _))
    _ = (ζ + 1) * max 1 (k' ^ ζ) := by simp

/-- Canonical duplicate-free list of subsets `U_idx ⊆ Fin m` containing `B_idx` of size `≤ k`. -/
public noncomputable def candSubsetsList {m : ℕ} (B_idx : Finset (Fin m)) (k : ℕ) :
    List (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powerset.filter fun U ↦ B_idx ⊆ U ∧ #U ≤ k).toList

public theorem mem_candSubsetsList {m k : ℕ} {B_idx U : Finset (Fin m)} :
    U ∈ candSubsetsList B_idx k ↔ B_idx ⊆ U ∧ #U ≤ k := by
  simp [candSubsetsList]

public theorem length_candSubsetsList_le {m : ℕ} (B_idx : Finset (Fin m)) (k : ℕ) :
    (candSubsetsList B_idx k).length ≤ (k + 1) * max 1 (m ^ k) := by
  rw [candSubsetsList, Finset.length_toList]
  have hsub : ((univ : Finset (Fin m)).powerset.filter fun U ↦ B_idx ⊆ U ∧ #U ≤ k) ⊆
      ((univ : Finset (Fin m)).powerset.filter fun U ↦ #U ≤ k) :=
    fun U hU ↦ mem_filter.mpr ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.2⟩
  exact (card_le_card hsub).trans (by
    simpa [lowDegList, Finset.length_toList] using length_lowDegList_le m k)

/-- Pure `List` argmax helper avoiding global `Classical` instance pollution. -/
public noncomputable def argmaxWithDefault {α : Type*} (score : α → ℝ) (default : α) :
    List α → α × ℝ
  | [] => (default, score default)
  | u :: us =>
    let best := argmaxWithDefault score default us
    @ite _ (best.2 ≤ score u) (Classical.propDecidable _) (u, score u) best

public theorem argmaxWithDefault_spec {α : Type*} (score : α → ℝ) (default : α) :
    ∀ l : List α,
      (argmaxWithDefault score default l).2 = score (argmaxWithDefault score default l).1 ∧
        ((argmaxWithDefault score default l).1 = default ∨
          (argmaxWithDefault score default l).1 ∈ l) ∧
        (∀ x ∈ l, score x ≤ (argmaxWithDefault score default l).2)
  | [] => ⟨rfl, Or.inl rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | u :: us => by
    obtain ⟨h1, h2, h3⟩ := argmaxWithDefault_spec score default us
    dsimp [argmaxWithDefault]
    by_cases hle : (argmaxWithDefault score default us).2 ≤ score u
    · rw [ite_eq_left hle]
      refine ⟨rfl, Or.inr List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_us
      · exact le_rfl
      · exact (h3 x hx_us).trans hle
    · rw [ite_eq_right hle]
      refine ⟨h1, ?_, fun x hx ↦ ?_⟩
      · rcases h2 with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem u hmem)
      · rcases List.mem_cons.mp hx with rfl | hx_us
        · linarith
        · exact h3 x hx_us

/-- Finite sample carrier for one Phase-Two restriction draw `zFull` and empirical Fourier trials
across all `#S ≤ ζ` subsets of `Fin k'`. -/
public abbrev LowDegRoundSample (m k' ζ m_in : ℕ) : Type :=
  (Fin m → Bool) × (Fin (lowDegList k' ζ).length → Fin m_in → (Fin k' → Bool) × Bool)

/-- Extract the empirical Fourier coefficient table from a `LowDegRoundSample`. -/
public noncomputable def roundFourierTable {m k' ζ m_in : ℕ}
    (ω : LowDegRoundSample m k' ζ m_in) (S : Finset (Fin k')) : ℝ :=
  let ls := lowDegList k' ζ
  ∑ idx : Fin ls.length,
    if ls.get idx = S then
      (∑ j : Fin m_in, signVal (ω.2 idx j).2 * chi ℝ S (ω.2 idx j).1) / (m_in : ℝ)
    else 0

/-- Single restriction + low-degree Fourier estimation round inside `WithCoordAlg ι m`. -/
@[expose] public noncomputable def algLowDegRound {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (B_idx : Finset (Fin m)) (ζ : ℕ) (η_fc δ_fc : ℝ) :
    WithCoordAlg ι m
      (LowDegRoundSample m #(univ \ B_idx) ζ (fourierSampleCount (η_fc / 2) δ_fc)) :=
  let rem := (univ : Finset (Fin m)) \ B_idx
  let k' := #rem
  let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
  let R_imp := samplingInnerReps m (η_fc / 4)
  let m_in := fourierSampleCount (η_fc / 2) δ_fc
  let ls := lowDegList k' ζ
  sampleUniform (Fin m → Bool) >>= fun zFull ↦
    let A_z : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
      fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
    (fun samples ↦ (zFull, samples)) <$>
      finMapM fun _idx : Fin ls.length ↦ replicateFin m_in (fourierBoundedTrial A_z)

/-- Exact Fourier correspondence between `f_z` on `Fin #(univ \ B_idx)` and `restrictOn B z F` on
`ι → Bool`. -/
public theorem fourierCoeff_fz_eq_restrictOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (B_idx : Finset (Fin m)) (z : ι → Bool) (S_rem : Finset (Fin #(univ \ B_idx))) :
    let rem := (univ : Finset (Fin m)) \ B_idx
    let e : Fin #rem ↪o Fin m := rem.orderEmbOfFin rfl
    let B := B_idx.image jFn
    fourierCoeff
      (fun x : Fin #rem → Bool ↦ implicitJunta f jFn (embedCoord e x (fun r ↦ z (jFn r))))
      S_rem =
    fourierCoeff (restrictOn B z (toRealSign f)) ((S_rem.image e).image jFn) := by
  intro rem e B
  set F := toRealSign f
  have hrem_img : univ.image e = rem := by
    refine eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hr
      exact Finset.orderEmbOfFin_mem rem rfl a
    · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
  have hexp_proj (Φ : (Fin #rem → Bool) → ℝ) :
      (𝔼 x' : Fin #rem → Bool, Φ x') = 𝔼 u : Fin m → Bool, Φ (fun a ↦ u (e a)) := by
    have h1 := expect_expect_embedCoord e.injective (fun u ↦ Φ (fun a ↦ u (e a)))
    have hpt (x' : Fin #rem → Bool) (u₀ : Fin m → Bool) :
        Φ (fun a ↦ embedCoord e x' u₀ (e a)) = Φ x' := by
      congr 1; ext a; exact embedCoord_apply_jFn e.injective x' u₀ a
    simp_rw [hpt, expect_const univ_nonempty] at h1
    exact h1
  change (𝔼 x' : Fin #rem → Bool,
    (𝔼 v : ι → Bool, F (embedCoord jFn (embedCoord e x' (fun r ↦ z (jFn r))) v)) *
      chi ℝ S_rem x') = _
  have dinner (u : Fin m → Bool) :
      (𝔼 v : ι → Bool,
        F (embedCoord jFn (embedCoord e (fun a ↦ u (e a)) (fun r ↦ z (jFn r))) v)) *
        chi ℝ S_rem (fun a ↦ u (e a)) =
      𝔼 v : ι → Bool,
        restrictOn B z F (embedCoord jFn u v) *
          chi ℝ ((S_rem.image e).image jFn) (embedCoord jFn u v) := by
    rw [expect_mul]
    refine expect_congr rfl fun v _ ↦ ?_
    congr 1
    · change F (embedCoord jFn _ v) = F (B.piecewise z (embedCoord jFn u v))
      congr 1; ext i
      by_cases hiS : i ∈ univ.image jFn
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hiS
        rw [embedCoord_apply_jFn hinj]
        by_cases hrB : r ∈ B_idx
        · have hjB : jFn r ∈ B := mem_image_of_mem jFn hrB
          have hr_not_rem : r ∉ univ.image e := by
            rw [hrem_img]; exact fun h ↦ (mem_sdiff.mp h).2 hrB
          rw [embedCoord_apply_not_mem e _ _ hr_not_rem, B.piecewise_eq_of_mem z _ hjB]
        · have hj_notB : jFn r ∉ B := by
            intro hB_mem
            obtain ⟨r', hr'B, heq⟩ := mem_image.mp hB_mem
            exact hrB (hinj heq ▸ hr'B)
          have hr_rem : r ∈ univ.image e := by
            rw [hrem_img]; exact mem_sdiff.mpr ⟨mem_univ r, hrB⟩
          obtain ⟨a, _, rfl⟩ := mem_image.mp hr_rem
          rw [embedCoord_apply_jFn e.injective, B.piecewise_eq_of_notMem z _ hj_notB,
            embedCoord_apply_jFn hinj]
      · have hi_notB : i ∉ B := fun h ↦ hiS (image_subset_image (subset_univ B_idx) h)
        rw [embedCoord_apply_not_mem jFn _ _ hiS, B.piecewise_eq_of_notMem z _ hi_notB,
          embedCoord_apply_not_mem jFn _ _ hiS]
    · rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image hinj.injOn,
        prod_image e.injective.injOn]
      exact prod_congr rfl fun a _ ↦ by rw [embedCoord_apply_jFn hinj]
  refine (hexp_proj _).trans ((expect_congr rfl fun u _ ↦ dinner u).trans ?_)
  exact expect_expect_embedCoord hinj
    (fun y ↦ restrictOn B z F y * chi ℝ ((S_rem.image e).image jFn) y)

/-- Standalone worst-case query bound for `algLowDegRound`. -/
public theorem isQueryBounded_algLowDegRound {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (B_idx : Finset (Fin m)) (ζ : ℕ) (η_fc δ_fc : ℝ) :
    ProbOracleComp.IsQueryBounded (algLowDegRound (ι := ι) m B_idx ζ η_fc δ_fc)
      ((lowDegList #(univ \ B_idx) ζ).length *
        (fourierSampleCount (η_fc / 2) δ_fc *
          (m + m ^ 2 * samplingInnerReps m (η_fc / 4) + 1))) := by
  dsimp [algLowDegRound]
  have hAq (zFull : Fin m → Bool) (x : Fin #(univ \ B_idx) → Bool) :
      ProbOracleComp.IsQueryBounded
        (algImplicitJunta (ι := ι) m (samplingInnerReps m (η_fc / 4))
          (embedCoord ((univ \ B_idx).orderEmbOfFin rfl) x zFull))
        (m + m ^ 2 * samplingInnerReps m (η_fc / 4) + 1) :=
    (isQueryBounded_algSampling m _ _).bind fun y ↦ isQueryBounded_queryFnCoord y
  simpa using (isQueryBounded_sampleUniform (Fin m → Bool)).bind fun zFull ↦
    isQueryBounded_map _ (isQueryBounded_finMapM fun _ ↦
      isQueryBounded_replicateFin _ (isQueryBounded_fourierBoundedTrial (hAq zFull)))

/-- Query bound, `zFull` marginal uniformity, and per-round Fourier estimation accuracy of
`algLowDegRound`. -/
public theorem algLowDegRound_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (B_idx : Finset (Fin m)) (ζ : ℕ) {η_fc δ_fc : ℝ} (hη : 0 < η_fc) (hδ : 0 < δ_fc) :
    let k' := #(univ \ B_idx)
    let e : Fin k' ↪o Fin m := ((univ : Finset (Fin m)) \ B_idx).orderEmbOfFin rfl
    let R_imp := samplingInnerReps m (η_fc / 4)
    let m_in := fourierSampleCount (η_fc / 2) δ_fc
    let ls := lowDegList k' ζ
    let pRound := evalWithCoord (algLowDegRound m B_idx ζ η_fc δ_fc) f jFn
    ProbOracleComp.IsQueryBounded (algLowDegRound (ι := ι) m B_idx ζ η_fc δ_fc)
        (ls.length * (m_in * (m + m ^ 2 * R_imp + 1))) ∧
      pRound.map Prod.fst = PMF.uniformOfFintype (Fin m → Bool) ∧
      (pRound.toOuterMeasure
        {ω : LowDegRoundSample m k' ζ m_in |
          ¬∀ S : Finset (Fin k'), #S ≤ ζ →
            |roundFourierTable ω S -
              fourierCoeff (fun x ↦ implicitJunta f jFn (embedCoord e x ω.1)) S| ≤ η_fc}).toReal ≤
        (ls.length : ℝ) * δ_fc := by
  intro k' e R_imp m_in ls pRound
  have hAq (zFull : Fin m → Bool) (x : Fin k' → Bool) :
      ProbOracleComp.IsQueryBounded
        (algImplicitJunta (ι := ι) m R_imp (embedCoord e x zFull))
        (m + m ^ 2 * R_imp + 1) :=
    (isQueryBounded_algSampling m R_imp _).bind fun y ↦ isQueryBounded_queryFnCoord y
  have hq : ProbOracleComp.IsQueryBounded (algLowDegRound (ι := ι) m B_idx ζ η_fc δ_fc)
      (ls.length * (m_in * (m + m ^ 2 * R_imp + 1))) :=
    isQueryBounded_algLowDegRound m B_idx ζ η_fc δ_fc
  have hfst : pRound.map Prod.fst = PMF.uniformOfFintype (Fin m → Bool) := by
    ext z₀
    dsimp [pRound, algLowDegRound]
    simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_sampleUniform,
      PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply, tsum_fintype]
    refine (sum_congr rfl (g := fun zFull ↦
      if z₀ = zFull then (PMF.uniformOfFintype (Fin m →
        Bool)) zFull else 0) fun zFull _ ↦ ?_).trans ?_
    · rw [PMF.map_apply]
      by_cases hz : z₀ = zFull
      · subst hz
        simp only [↓reduceIte, PMF.tsum_coe, mul_one]
      · simp only [hz, ↓reduceIte, tsum_zero, mul_zero]
    · simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  refine ⟨hq, hfst, ?_⟩
  set Handler := OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn)
  dsimp [pRound, algLowDegRound]
  simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_sampleUniform]
  rw [show (ls.length : ℝ) * δ_fc = 0 + (ls.length : ℝ) * δ_fc by ring]
  refine toOuterMeasure_bind_le_add (PMF.uniformOfFintype (Fin m → Bool)) _ Set.univ _
    (by simp) (by positivity) fun zFull _ ↦ ?_
  let f_z : (Fin k' → Bool) → ℝ := fun x ↦ implicitJunta f jFn (embedCoord e x zFull)
  let A_z : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
    fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
  let h_A : (Fin k' → Bool) → ℝ := fun x ↦ pmfSignExpect (evalWithCoord (A_z x) f jFn)
  have hAlg : IsRandomizedBoundedAlg (exactCoordHandler f jFn) h_A A_z :=
    isRandomizedBoundedAlg_of_prog (exactCoordHandler f jFn) A_z
  have hfc_diff (S : Finset (Fin k')) : |fourierCoeff h_A S - fourierCoeff f_z S| ≤ η_fc / 2 := by
    have hpt (x : Fin k' → Bool) : |h_A x - f_z x| ≤ 2 * (η_fc / 4) :=
      ((theorem_implicit_junta_access f hinj).2 (embedCoord e x zFull)
        (by positivity : 0 < η_fc / 4) le_rfl).2
    have hlin : fourierCoeff h_A S - fourierCoeff f_z S =
        𝔼 x : Fin k' → Bool, (h_A x - f_z x) * chi ℝ S x := by
      simp [fourierCoeff, sub_mul, expect_sub_distrib]
    rw [hlin]
    refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun _ ↦ η_fc / 2) fun x _ ↦ ?_).trans
      (expect_const univ_nonempty _).le)
    rw [abs_mul, chi, Finset.abs_prod]
    simpa using (hpt x).trans_eq (by ring)
  let GoodIdx (idx : Fin ls.length) : Set (Fin m_in → (Fin k' → Bool) × Bool) :=
    {sr | |(∑ j : Fin m_in, signVal (sr j).2 * chi ℝ (ls.get idx) (sr j).1) / (m_in : ℝ) -
      fourierCoeff h_A (ls.get idx)| < η_fc / 2}
  have hGoodIdx (idx : Fin ls.length) :
      ((OracleComp.evalWith Handler
        (replicateFin m_in (fourierBoundedTrial A_z))).toOuterMeasure
        (GoodIdx idx)ᶜ).toReal ≤ δ_fc := by
    have hest := (claim_estimate_fourier_bounded hAlg (hAq zFull) (ls.get idx)
      (by positivity : 0 < η_fc / 2) hδ le_rfl).2
    have hev := evalWith_estimateFourierBounded Handler A_z (ls.get idx) m_in
    rw [hev, PMF.toOuterMeasure_map_apply] at hest
    have hcompl : (GoodIdx idx)ᶜ =
        (fun sr : Fin m_in → (Fin k' → Bool) × Bool ↦
          (∑ j : Fin m_in, signVal (sr j).2 * chi ℝ (ls.get idx) (sr j).1) / (m_in : ℝ)) ⁻¹'
          {r | η_fc / 2 ≤ |r - fourierCoeff h_A (ls.get idx)|} := by
      ext sr; simp [GoodIdx]
    rwa [hcompl]
  rw [PMF.toOuterMeasure_map_apply]
  have hall := toOuterMeasure_finMapM_compl_le Handler
    (fun _ : Fin ls.length ↦ replicateFin m_in (fourierBoundedTrial A_z))
    GoodIdx hδ.le hGoodIdx
  refine le_trans ?_ hall
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun samples hbad hgood ↦ hbad ?_)
  intro S hS_le
  obtain ⟨idx₀, hidx₀⟩ := List.mem_iff_get.mp (mem_lowDegList.mpr hS_le)
  have hlookup : roundFourierTable (zFull, samples) S =
      (∑ j : Fin m_in, signVal (samples idx₀ j).2 * chi ℝ S (samples idx₀ j).1) / (m_in : ℝ) := by
    dsimp [roundFourierTable]
    rw [sum_eq_single idx₀]
    · exact ite_eq_left hidx₀
    · intro idx _ hne
      have hneS : ls.get idx ≠ S := by
        rw [← hidx₀]
        exact fun heq ↦ hne ((List.Nodup.get_inj_iff (nodup_lowDegList k' ζ)).mp heq)
      exact ite_eq_right hneS
    · intro hnot; exact absurd (mem_univ idx₀) hnot
  rw [hlookup]
  have h1 : |(∑ j : Fin m_in, signVal (samples idx₀ j).2 * chi ℝ S (samples idx₀ j).1) /
      (m_in : ℝ) - fourierCoeff h_A S| ≤ η_fc / 2 := by
    have hg : |(∑ j : Fin m_in, signVal (samples idx₀ j).2 *
        chi ℝ (ls.get idx₀) (samples idx₀ j).1) / (m_in : ℝ) -
        fourierCoeff h_A (ls.get idx₀)| < η_fc / 2 := hgood idx₀
    rw [← hidx₀]
    exact hg.le
  have h2 := hfc_diff S
  have htri := abs_add_le
    ((∑ j : Fin m_in, signVal (samples idx₀ j).2 * chi ℝ S (samples idx₀ j).1) /
      (m_in : ℝ) - fourierCoeff h_A S)
    (fourierCoeff h_A S - fourierCoeff f_z S)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Clamped low-degree noisy correlation score in `[0, 1]` on candidate `U_idx ⊆ Fin m`. -/
public noncomputable def phaseTwoCorrScore {m k' : ℕ}
    (e : Fin k' ↪o Fin m) (ζ : ℕ) (ρ : ℝ)
    (fc : Finset (Fin k') → ℝ) (U_idx : Finset (Fin m)) : ℝ :=
  let U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
  min 1 (𝔼 x : Fin k' → Bool,
    |∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ), fc S * (ρ ^ #S) * chi ℝ S x|)

/-- Worst-case `WithCoordAlg` query bound of `algPhaseTwo m k B_idx ε δ`. -/
@[expose] public noncomputable def phaseTwoQueryBound (m k : ℕ) (ε δ : ℝ) : ℕ :=
  if k = 0 then
    fourierSampleCount ε δ + 1
  else if 1 ≤ ε then
    0
  else
    let ζ := phaseTwoDegree k ε
    let M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
    let N_cand_max := (k + 1) * max 1 (m ^ k)
    let N_low_max := (ζ + 1) * max 1 (m ^ ζ)
    let t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
    let η_fc := ε / (2 * (M_ζ : ℝ))
    let δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
    let R_imp := samplingInnerReps m (η_fc / 4)
    let m_in := fourierSampleCount (η_fc / 2) δ_fc
    t_z * (N_low_max * (m_in * (m + m ^ 2 * R_imp + 1)))

/-- Phase-Two algorithm (`lemma:phase-two-correctness`, `main-no-comments.tex:1311-1333`):
samples `t_z` restrictions `zFull`, estimates all degree-`≤ ζ` Fourier coefficients of `f_z`, and
returns `(U_idx, c_est)` maximizing the empirical noisy low-degree junta correlation over
`B_idx ⊆ U_idx` of size `≤ k`. -/
@[expose] public noncomputable def algPhaseTwo {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (B_idx : Finset (Fin m)) (ε δ : ℝ) :
    WithCoordAlg ι m (Finset (Fin m) × ℝ) :=
  if _hk0 : k = 0 then
    let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
      fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
    (fun est ↦ (∅, min 1 |est|)) <$>
      estimateFourierBounded U0 ∅ (fourierSampleCount ε δ)
  else if _hε1 : 1 ≤ ε then
    pure (B_idx, 0)
  else
    let rem := (univ : Finset (Fin m)) \ B_idx
    let k' := #rem
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    let ζ := phaseTwoDegree k ε
    let ρ := phaseTwoNoise k ε
    let M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
    let N_cand_max := (k + 1) * max 1 (m ^ k)
    let N_low_max := (ζ + 1) * max 1 (m ^ ζ)
    let t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
    let η_fc := ε / (2 * (M_ζ : ℝ))
    let δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
    (fun rounds ↦
      let cEst (U_idx : Finset (Fin m)) : ℝ :=
        (∑ t : Fin t_z, phaseTwoCorrScore e ζ ρ (roundFourierTable (rounds t)) U_idx) / (t_z : ℝ)
      argmaxWithDefault cEst B_idx (candSubsetsList B_idx k)) <$>
      replicateFin t_z (algLowDegRound m B_idx ζ η_fc δ_fc)

public theorem phaseTwoQueryBound_of_one_le {m k : ℕ} (hk : k ≠ 0) {ε δ : ℝ} (hε : 1 ≤ ε) :
    phaseTwoQueryBound m k ε δ = 0 := by
  simp [phaseTwoQueryBound, hk, hε]

public theorem phaseTwoQueryBound_of_lt_one {m k : ℕ} (hk : k ≠ 0) {ε δ : ℝ} (hε : ¬1 ≤ ε) :
    phaseTwoQueryBound m k ε δ =
      let ζ := phaseTwoDegree k ε
      let M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
      let N_cand_max := (k + 1) * max 1 (m ^ k)
      let N_low_max := (ζ + 1) * max 1 (m ^ ζ)
      let t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
      let η_fc := ε / (2 * (M_ζ : ℝ))
      let δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
      let R_imp := samplingInnerReps m (η_fc / 4)
      let m_in := fourierSampleCount (η_fc / 2) δ_fc
      t_z * (N_low_max * (m_in * (m + m ^ 2 * R_imp + 1))) := by
  simp [phaseTwoQueryBound, hk, hε]

/-- Standalone worst-case query bound for `algPhaseTwo`. -/
public theorem isQueryBounded_algPhaseTwo {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (B_idx : Finset (Fin m)) (ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m k B_idx ε δ)
      (phaseTwoQueryBound m k ε δ) := by
  by_cases hk0 : k = 0
  · simp only [algPhaseTwo, phaseTwoQueryBound, hk0, ↓reduceDIte, ↓reduceIte]
    have hU0 (x : Fin 0 → Bool) :
        ProbOracleComp.IsQueryBounded
          ((fun _ : Fin 0 → Bool ↦ sampleUniform (ι → Bool) >>= queryFnCoord (m := m)) x) 1 := by
      simpa using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
        isQueryBounded_queryFnCoord y
    exact (isQueryBounded_map _ (isQueryBounded_estimateFourierBounded hU0 ∅ _)).mono
      (by omega)
  · by_cases hε1 : 1 ≤ ε
    · simp only [algPhaseTwo, phaseTwoQueryBound, hk0, hε1, ↓reduceDIte, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [algPhaseTwo, phaseTwoQueryBound, hk0, hε1, ↓reduceDIte, ↓reduceIte]
      set rem := (univ : Finset (Fin m)) \ B_idx
      set ζ := phaseTwoDegree k ε
      have hlow_le : (lowDegList #rem ζ).length ≤ (ζ + 1) * max 1 (m ^ ζ) :=
        (length_lowDegList_le #rem ζ).trans
          (Nat.mul_le_mul_left (ζ + 1)
            (max_le_max_left 1 (Nat.pow_le_pow_left (by simpa using card_le_univ rem) ζ)))
      exact isQueryBounded_map _ (isQueryBounded_replicateFin _
        ((isQueryBounded_algLowDegRound m B_idx ζ _ _).mono (Nat.mul_le_mul_right _ hlow_le)))

private theorem phaseTwoCorrScore_lip {m k k' ζ : ℕ}
    (e : Fin k' ↪o Fin m) {ρ : ℝ} (hρ_abs : |ρ| ≤ 1)
    {M_ζ : ℕ} (hMζ_def : M_ζ = ∑ j ∈ range (min k ζ + 1), k.choose j) (hMζ_pos : 1 ≤ M_ζ)
    {ε : ℝ} (hε0 : 0 < ε)
    (fc₁ fc₂ : Finset (Fin k') → ℝ)
    (hacc : ∀ S : Finset (Fin k'), #S ≤ ζ → |fc₁ S - fc₂ S| ≤ ε / (2 * (M_ζ : ℝ)))
    (U_idx : Finset (Fin m)) (hU_card : #U_idx ≤ k) :
    |phaseTwoCorrScore e ζ ρ fc₁ U_idx - phaseTwoCorrScore e ζ ρ fc₂ U_idx| ≤ ε / 2 := by
  set η_fc := ε / (2 * (M_ζ : ℝ))
  have hMζ_R : (0 : ℝ) < M_ζ := by exact_mod_cast hMζ_pos
  have hη_pos : 0 < η_fc := by positivity
  set U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
  have hUrem_k : #U_rem ≤ k := by
    have hsub : U_rem.image e ⊆ U_idx := by
      intro r hr; obtain ⟨a, ha, rfl⟩ := mem_image.mp hr; exact (mem_filter.mp ha).2
    rw [← card_image_of_injective U_rem e.injective]
    exact (card_le_card hsub).trans hU_card
  set P_filt := U_rem.powerset.filter fun S ↦ #S ≤ ζ
  have hP_card : #P_filt ≤ M_ζ := by
    have hbiU : P_filt = (range (min k ζ + 1)).biUnion
        fun j ↦ U_rem.powersetCard j := by
      ext S
      simp only [P_filt, mem_filter, mem_powerset, mem_biUnion, mem_range,
        mem_powersetCard, Nat.lt_succ_iff, le_min_iff]
      exact ⟨fun ⟨hSU, hSζ⟩ ↦ ⟨#S, ⟨(card_le_card hSU).trans hUrem_k, hSζ⟩, hSU, rfl⟩,
        by rintro ⟨j, ⟨_, hjζ⟩, hSU, rfl⟩; exact ⟨hSU, hjζ⟩⟩
    rw [hbiU, hMζ_def]
    exact card_biUnion_le.trans (sum_le_sum fun j _ ↦ by
      rw [card_powersetCard]; exact Nat.choose_le_choose j hUrem_k)
  have hmin_lip (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
    simp only [min_def]
    split_ifs <;> exact abs_le.mpr
      ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  dsimp [phaseTwoCorrScore]
  refine (hmin_lip _ _).trans ?_
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun _ ↦ ε / 2) fun x _ ↦ ?_).trans
    (expect_const univ_nonempty _).le)
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← sum_sub_distrib]
  calc |∑ S ∈ P_filt, (fc₁ S * ρ ^ #S * chi ℝ S x - fc₂ S * ρ ^ #S * chi ℝ S x)|
      ≤ ∑ S ∈ P_filt, |(fc₁ S - fc₂ S) * ρ ^ #S * chi ℝ S x| := by
        simp_rw [← sub_mul]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ P_filt, η_fc := by
        refine sum_le_sum fun S hS ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, chi_eq_prod_signVal, Finset.abs_prod]
        simp only [abs_signVal, prod_const_one, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ_abs)
          |>.trans (hacc S (mem_filter.mp hS).2)
    _ = (#P_filt : ℝ) * η_fc := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M_ζ : ℝ) * η_fc := mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) hη_pos.le
    _ = ε / 2 := by dsimp [η_fc]; field_simp

private theorem expect_phaseTwoCorrScore_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (B_idx : Finset (Fin m)) (ζ : ℕ) {ρ : ℝ} (hρ_abs : |ρ| ≤ 1)
    (U_idx : Finset (Fin m)) :
    let rem := (univ : Finset (Fin m)) \ B_idx
    let k' := #rem
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    (𝔼 zFull : Fin m → Bool,
      phaseTwoCorrScore e ζ ρ
        (fourierCoeff (fun x ↦ implicitJunta f jFn (embedCoord e x zFull))) U_idx) =
    𝔼 z : ι → Bool,
      corrWithClass
        (noiseOp ρ (lowDegreePart ζ (restrictOn (B_idx.image jFn) z (toRealSign f))))
        (juntasSub (U_idx.image jFn)) := by
  intro rem k' e
  set F := toRealSign f
  let f_z (zFull : Fin m → Bool) (x : Fin k' → Bool) : ℝ :=
    implicitJunta f jFn (embedCoord e x zFull)
  set B := B_idx.image jFn
  set U := U_idx.image jFn
  set U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
  have hrem_img : univ.image e = rem := by
    refine eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hr
      dsimp only [e]; exact Finset.orderEmbOfFin_mem rem rfl a
    · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
  have hUrem_img : (U_rem.image e).image jFn = U \ B := by
    ext i
    simp only [U_rem, U, B, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨r, ⟨a, haU, rfl⟩, rfl⟩
      refine ⟨⟨e a, haU, rfl⟩, ?_⟩
      rintro ⟨r', hr'B, heq⟩
      have hea_rem : e a ∈ rem := by dsimp only [e]; exact Finset.orderEmbOfFin_mem rem rfl a
      exact (mem_sdiff.mp hea_rem).2 (hinj heq ▸ hr'B)
    · rintro ⟨⟨r, hrU, rfl⟩, hj_notB⟩
      have hr_notB : r ∉ B_idx := fun hrB ↦ hj_notB ⟨r, hrB, rfl⟩
      have hr_rem : r ∈ univ.image e := by
        rw [hrem_img]; exact mem_sdiff.mpr ⟨mem_univ r, hr_notB⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hr_rem
      exact ⟨e a, ⟨a, hrU, rfl⟩, rfl⟩
  have hexp_z_eq :
      (𝔼 zFull : Fin m → Bool,
        phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) U_idx) =
      𝔼 z : ι → Bool,
        phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (fun r ↦ z (jFn r)))) U_idx := by
    have h1 := expect_expect_embedCoord hinj
      (fun z ↦ phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (fun r ↦ z (jFn r)))) U_idx)
    have hpt (zFull : Fin m → Bool) (z₀ : ι → Bool) :
        (fun r ↦ embedCoord jFn zFull z₀ (jFn r)) = zFull :=
      funext fun r ↦ embedCoord_apply_jFn hinj zFull z₀ r
    simp_rw [hpt, expect_const univ_nonempty] at h1
    exact h1
  rw [hexp_z_eq]
  refine expect_congr rfl fun z _ ↦ ?_
  have hle1 :
      (𝔼 x : Fin k' → Bool,
        |∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ),
          fourierCoeff (f_z (fun r ↦ z (jFn r))) S * ρ ^ #S * chi ℝ S x|) ≤ 1 := by
    set g_low : (Fin k' → Bool) → ℝ := fun x ↦
      ∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ),
        fourierCoeff (f_z (fun r ↦ z (jFn r))) S * ρ ^ #S * chi ℝ S x
    refine (expect_abs_le_sqrt_expect_sq g_low).trans ?_
    have hg_fc (T : Finset (Fin k')) :
        fourierCoeff g_low T =
          if T ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ) then
            fourierCoeff (f_z (fun r ↦ z (jFn r))) T * ρ ^ #T
          else 0 := by
      simp only [g_low, fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
      have hchi (S : Finset (Fin k')) :
          (𝔼 x, chi ℝ S x * chi ℝ T x) = if S = T then 1 else 0 := fourierCoeff_chi S T
      simp_rw [hchi, mul_ite, mul_one, mul_zero]
      exact sum_ite_eq' _ T _
    have hsq : 𝔼 x, g_low x ^ 2 ≤ 1 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq]
      simp_rw [hg_fc]
      calc (∑ T : Finset (Fin k'),
            (if T ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ) then
              fourierCoeff (f_z (fun r ↦ z (jFn r))) T * ρ ^ #T else 0) ^ 2)
          ≤ ∑ T : Finset (Fin k'), fourierCoeff (f_z (fun r ↦ z (jFn r))) T ^ 2 := by
            refine sum_le_sum fun T _ ↦ ?_
            split_ifs
            · rw [mul_pow]
              have hρT : |ρ ^ #T| ≤ 1 := by
                rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) hρ_abs
              exact mul_le_of_le_one_right (sq_nonneg _)
                (by nlinarith only [(abs_le.mp hρT).1, (abs_le.mp hρT).2])
            · simp [sq_nonneg]
        _ = 𝔼 x, f_z (fun r ↦ z (jFn r)) x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
        _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) := expect_le_expect fun x _ ↦ by
            have hb := abs_implicitJunta_le_one f jFn (embedCoord e x (fun r ↦ z (jFn r)))
            nlinarith only [(abs_le.mp hb).1, (abs_le.mp hb).2]
        _ = 1 := expect_const univ_nonempty 1
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  dsimp [phaseTwoCorrScore]
  rw [min_eq_right hle1, (claim_maximum_correlation_junta _ U).2.2]
  have hpull :
      (𝔼 y : ι → Bool,
        |projAvg U (noiseOp ρ (lowDegreePart ζ (restrictOn B z F))) y|) =
      𝔼 x : Fin k' → Bool,
        |∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ),
          fourierCoeff (f_z (fun r ↦ z (jFn r))) S * ρ ^ #S * chi ℝ S x| := by
    have hinj_comp : Function.Injective (jFn ∘ e) := hinj.comp e.injective
    rw [← expect_expect_embedCoord hinj_comp]
    have hpt (x : Fin k' → Bool) (w : ι → Bool) :
        projAvg U (noiseOp ρ (lowDegreePart ζ (restrictOn B z F)))
          (embedCoord (jFn ∘ e) x w) =
        ∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ),
          fourierCoeff (f_z (fun r ↦ z (jFn r))) S * ρ ^ #S * chi ℝ S x := by
      rw [projAvg_eq_sum_fourierCoeff]
      have hdep_B : DependsOn (restrictOn B z F) ((Bᶜ : Finset ι) : Set ι) :=
        dependsOn_restrictOn_compl B z F
      have himg_eq :
          (U_rem.powerset.filter fun S ↦ #S ≤ ζ).image (fun S ↦ (S.image e).image jFn) =
            U.powerset.filter fun T ↦ T ⊆ U \ B ∧ #T ≤ ζ := by
        ext T
        simp only [mem_image, mem_filter, mem_powerset]
        constructor
        · rintro ⟨S, ⟨hSU, hSζ⟩, rfl⟩
          have hSUB : (S.image e).image jFn ⊆ U \ B := by
            rw [← hUrem_img]
            exact image_subset_image (image_subset_image hSU)
          refine ⟨hSUB.trans sdiff_subset, hSUB, ?_⟩
          rwa [card_image_of_injective _ hinj, card_image_of_injective _ e.injective]
        · rintro ⟨_, hTUB, hTζ⟩
          rw [← hUrem_img, ← image_comp] at hTUB
          let S : Finset (Fin k') := univ.filter fun a ↦ (jFn ∘ e) a ∈ T
          have hS_sub : S ⊆ U_rem := by
            intro a ha
            obtain ⟨a', ha'U, heq⟩ := mem_image.mp (hTUB (mem_filter.mp ha).2)
            exact hinj_comp heq ▸ ha'U
          have hS_img : (S.image e).image jFn = T := by
            rw [← image_comp]
            ext i
            simp only [S, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha,
              fun hiT ↦ by
                obtain ⟨a, _, rfl⟩ := mem_image.mp (hTUB hiT)
                exact ⟨a, hiT, rfl⟩⟩
          have hS_card : #S ≤ ζ := by
            rwa [← hS_img, card_image_of_injective _ hinj,
              card_image_of_injective _ e.injective] at hTζ
          exact ⟨S, ⟨hS_sub, hS_card⟩, hS_img⟩
      have hsum_sub :
          (∑ T ∈ U.powerset,
            fourierCoeff (noiseOp ρ (lowDegreePart ζ (restrictOn B z F))) T *
              chi ℝ T (embedCoord (jFn ∘ e) x w)) =
          ∑ T ∈ U.powerset.filter (fun T ↦ T ⊆ U \ B ∧ #T ≤ ζ),
            fourierCoeff (noiseOp ρ (lowDegreePart ζ (restrictOn B z F))) T *
              chi ℝ T (embedCoord (jFn ∘ e) x w) := by
        symm
        refine sum_subset (filter_subset _ _) fun T hTU hnot ↦ ?_
        rw [fourierCoeff_noiseOp_eq, fourierCoeff_lowDegreePart]
        by_cases hTζ : #T ≤ ζ
        · have hnotUB : ¬(T ⊆ U \ B) := fun h ↦ hnot (mem_filter.mpr ⟨hTU, h, hTζ⟩)
          have hnotBc : ¬(T ⊆ Bᶜ) := fun hTc ↦ hnotUB fun i hi ↦
            mem_sdiff.mpr ⟨mem_powerset.mp hTU hi, mem_compl.mp (hTc hi)⟩
          rw [ite_eq_left hTζ, fourierCoeff_eq_zero_of_dependsOn hdep_B hnotBc]; ring
        · simp [hTζ]
      have hpow_U : (univ.filter fun S : Finset ι ↦ S ⊆ U) = U.powerset := by
        ext S; simp
      rw [hpow_U, hsum_sub, ← himg_eq, sum_image (by
        intro S₁ _ S₂ _ heq
        dsimp only at heq
        rw [← image_comp, ← image_comp] at heq
        ext a; have hmem := Finset.ext_iff.mp heq ((jFn ∘ e) a)
        simp only [mem_image, hinj_comp.eq_iff, exists_eq_right] at hmem
        exact hmem)]
      refine sum_congr rfl fun S hS ↦ ?_
      have hcardS : #((S.image e).image jFn) = #S := by
        rw [card_image_of_injective _ hinj, card_image_of_injective _ e.injective]
      rw [fourierCoeff_noiseOp_eq, fourierCoeff_lowDegreePart, hcardS,
        ite_eq_left (mem_filter.mp hS).2, ← fourierCoeff_fz_eq_restrictOn f hinj B_idx z S]
      have hchi_eq : chi ℝ ((S.image e).image jFn) (embedCoord (jFn ∘ e) x w) =
          chi ℝ S x := by
        rw [← image_comp, chi_eq_prod_signVal, chi_eq_prod_signVal,
          prod_image hinj_comp.injOn]
        exact prod_congr rfl fun a _ ↦ by rw [embedCoord_apply_jFn hinj_comp]
      rw [hchi_eq]; ring
    simp_rw [hpt, expect_const univ_nonempty]
  exact hpull.symm

/-- Lemma 5.7 (`lemma:phase-two-correctness`, `main-no-comments.tex:1311-1367`): for any
`#B_idx ≤ k`, `0 < ε`, `0 < δ`, and injective `jFn : Fin m → ι`, `algPhaseTwo m k B_idx ε δ` makes
at most `phaseTwoQueryBound m k ε δ` queries, always outputs `(U_idx, c_est)` with
`B_idx ⊆ U_idx` and `#U_idx ≤ k`, and with probability at least `1 - δ`:
(1) `c_est ≤ corrWithClass (toRealSign f) (juntasSub (U_idx.image jFn)) + 2 * ε` unconditionally;
and
(2) for every `T ⊆ univ.image jFn` of size `#T ≤ k` with `B_idx.image jFn ⊆ T` satisfying Eq. (3)
(`≤ ε² / 4` at `#S ≥ κ`), `corrWithClass (toRealSign f) (juntasSub T) - (16 / 5) * ε ≤ c_est`. -/
public theorem lemma_phase_two_correctness {ι : Type} [Fintype ι] [DecidableEq ι]
    {m k : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {B_idx : Finset (Fin m)} (hBk : #B_idx ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    let κ := max 1 (Nat.ceil (Real.sqrt (ε * (k : ℝ))))
    ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m k B_idx ε δ)
        (phaseTwoQueryBound m k ε δ) ∧
      ((evalWithCoord (algPhaseTwo m k B_idx ε δ) f jFn).toOuterMeasure
        {uc : Finset (Fin m) × ℝ |
          ¬(B_idx ⊆ uc.1 ∧ #uc.1 ≤ k ∧
            uc.2 ≤ corrWithClass (toRealSign f) (juntasSub (uc.1.image jFn)) + 2 * ε ∧
            ∀ T : Finset ι, B_idx.image jFn ⊆ T → T ⊆ univ.image jFn → #T ≤ k →
              (𝔼 z : ι → Bool,
                ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                  fourierCoeff (restrictOn (B_idx.image jFn) z (toRealSign f)) S ^ 2) ≤
                ε ^ 2 / 4 →
              corrWithClass (toRealSign f) (juntasSub T) - (16 / 5) * ε ≤ uc.2)}).toReal ≤ δ := by
  intro κ
  set F := toRealSign f
  by_cases hk0 : k = 0
  · subst hk0
    have hB_emp : B_idx = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hBk)
    subst hB_emp
    let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
      fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
    have hU0_q (x : Fin 0 → Bool) : ProbOracleComp.IsQueryBounded (U0 x) 1 := by
      simpa [U0] using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
        isQueryBounded_queryFnCoord y
    have hU0_alg : IsRandomizedBoundedAlg (exactCoordHandler f jFn)
        (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι → Bool, F y) U0 := by
      refine ⟨fun _ ↦ (abs_expect_le _ _).trans
        ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp)), fun _ ↦ ?_⟩
      dsimp [U0]
      change pmfSignExpect (evalWithCoord (sampleUniform (ι → Bool) >>= queryFnCoord) f jFn) = _
      rw [evalWithCoord_bind, evalWithCoord_sampleUniform]
      simp_rw [evalWithCoord_queryFnCoord]
      exact pmfSignExpect_uniform_bind_pure f
    have hest_sp := claim_estimate_fourier_bounded hU0_alg hU0_q ∅ hε0 hδ0 le_rfl
    have hq_tot : ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m 0 ∅ ε δ)
        (phaseTwoQueryBound m 0 ε δ) := isQueryBounded_algPhaseTwo m 0 ∅ ε δ
    refine ⟨hq_tot, ?_⟩
    simp only [algPhaseTwo, ↓reduceDIte, evalWithCoord_map, PMF.toOuterMeasure_map_apply]
    have hfc0 : fourierCoeff (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι → Bool, F y) ∅ = 𝔼 y : ι →
      Bool, F y := by
      simp [fourierCoeff]
    have hcorr_emp : corrWithClass F (juntasSub ∅) = |𝔼 y : ι → Bool, F y| := by
      rw [(claim_maximum_correlation_junta F ∅).2.2]
      simp_rw [projAvg_empty F, fourierCoeff_empty]
      exact expect_const univ_nonempty _
    refine le_trans ?_ hest_sp.2
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun est hbad ↦ ?_)
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le, hfc0] at hlt
    apply hbad
    dsimp only
    simp only [image_empty, hcorr_emp]
    have h1 : |min 1 |est| - (|𝔼 y : ι → Bool, F y|)| ≤ |est - 𝔼 y : ι → Bool, F y| := by
      have hc_le1 : |𝔼 y : ι → Bool, F y| ≤ 1 :=
        (abs_expect_le _ _).trans ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans
          (by simp))
      rcases le_total |est| 1 with hle1 | hge1
      · rw [min_eq_right hle1]; exact abs_abs_sub_abs_le _ _
      · rw [min_eq_left hge1, abs_of_nonneg (by linarith)]
        have := abs_abs_sub_abs_le est (𝔼 y : ι → Bool, F y)
        linarith [abs_le.mp this]
    refine ⟨Subset.rfl, le_rfl, by linarith [(abs_le.mp (h1.trans hlt.le)).2],
      fun T _ _ hT0 _ ↦ ?_⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hT0), hcorr_emp]
    linarith [(abs_le.mp (h1.trans hlt.le)).1]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hε1 : 1 ≤ ε
    · have hq0 : ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m k B_idx ε δ)
          (phaseTwoQueryBound m k ε δ) := isQueryBounded_algPhaseTwo m k B_idx ε δ
      refine ⟨hq0, ?_⟩
      simp only [algPhaseTwo, hk0, hε1, ↓reduceDIte, evalWithCoord_pure,
        PMF.toOuterMeasure_pure_apply]
      have hgood : (B_idx, (0 : ℝ)) ∉
          {uc : Finset (Fin m) × ℝ |
            ¬(B_idx ⊆ uc.1 ∧ #uc.1 ≤ k ∧
              uc.2 ≤ corrWithClass F (juntasSub (uc.1.image jFn)) + 2 * ε ∧
              ∀ T : Finset ι, B_idx.image jFn ⊆ T → T ⊆ univ.image jFn → #T ≤ k →
                (𝔼 z : ι → Bool,
                  ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                    fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
                  ε ^ 2 / 4 →
                corrWithClass F (juntasSub T) - (16 / 5) * ε ≤ uc.2)} := by
        simp only [Set.mem_ofPred_eq, not_not]
        have hc_nn (U : Finset ι) : 0 ≤ corrWithClass F (juntasSub U) := by
          rw [(claim_maximum_correlation_junta F U).2.2]
          exact expect_nonneg fun _ _ ↦ abs_nonneg _
        have hc_le1 (U : Finset ι) : corrWithClass F (juntasSub U) ≤ 1 := by
          rw [(claim_maximum_correlation_junta F U).2.2]
          refine (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
            (expect_const univ_nonempty 1).le
          exact abs_subsetProjection_le (fun y ↦ (abs_toRealSign f y).le) U x
        exact ⟨Subset.rfl, hBk, by linarith [hc_nn (B_idx.image jFn)],
          fun T _ _ _ _ ↦ by linarith [hc_le1 T]⟩
      rw [ite_eq_right hgood, ENNReal.toReal_zero]
      exact hδ0.le
    · push Not at hε1
      set rem := (univ : Finset (Fin m)) \ B_idx
      set k' := #rem
      have hk'_le : k' ≤ m := by simpa using card_le_univ rem
      let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
      set ζ := phaseTwoDegree k ε
      set ρ := phaseTwoNoise k ε
      set M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
      have hMζ_pos : 1 ≤ M_ζ := by
        have h0 : 0 ∈ range (min k ζ + 1) := mem_range.mpr (Nat.zero_lt_succ _)
        have := single_le_sum (f := fun j ↦ k.choose j) (fun _ _ ↦ Nat.zero_le _) h0
        simpa using this
      set N_cand_max := (k + 1) * max 1 (m ^ k)
      set N_low_max := (ζ + 1) * max 1 (m ^ ζ)
      have hNcand_pos : 1 ≤ N_cand_max := Nat.mul_pos (by omega) (by positivity)
      have hNlow_pos : 1 ≤ N_low_max := Nat.mul_pos (by omega) (by positivity)
      set t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
      have htz_pos : 1 ≤ t_z := le_max_left 1 _
      set η_fc := ε / (2 * (M_ζ : ℝ))
      have hη_pos : 0 < η_fc := by positivity
      set δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
      have hδfc_pos : 0 < δ_fc := by positivity
      set m_in := fourierSampleCount (η_fc / 2) δ_fc
      have hround_sp := algLowDegRound_spec f hinj B_idx ζ hη_pos hδfc_pos
      have hlow_le : (lowDegList k' ζ).length ≤ N_low_max :=
        (length_lowDegList_le k' ζ).trans
          (Nat.mul_le_mul_left (ζ + 1) (max_le_max_left 1 (Nat.pow_le_pow_left hk'_le ζ)))
      have hcand_le : (candSubsetsList B_idx k).length ≤ N_cand_max :=
        length_candSubsetsList_le B_idx k
      have hq_tot : ProbOracleComp.IsQueryBounded (algPhaseTwo (ι := ι) m k B_idx ε δ)
          (phaseTwoQueryBound m k ε δ) := by
        have hnot1 : ¬(1 ≤ ε) := not_le.mpr hε1
        simp only [algPhaseTwo, phaseTwoQueryBound, hk0, hnot1, ↓reduceDIte, ↓reduceIte]
        exact isQueryBounded_map _ (isQueryBounded_replicateFin t_z
          (hround_sp.1.mono (Nat.mul_le_mul_right _ hlow_le)))
      refine ⟨hq_tot, ?_⟩
      have hρ_abs : |ρ| ≤ 1 := abs_phaseTwoNoise_le_one hk1 hε1.le
      let f_z (zFull : Fin m → Bool) (x : Fin k' → Bool) : ℝ :=
        implicitJunta f jFn (embedCoord e x zFull)
      have hscore_lip (fc₁ fc₂ : Finset (Fin k') → ℝ)
          (hacc : ∀ S : Finset (Fin k'), #S ≤ ζ → |fc₁ S - fc₂ S| ≤ η_fc)
          (U_idx : Finset (Fin m)) (hU_card : #U_idx ≤ k) :
          |phaseTwoCorrScore e ζ ρ fc₁ U_idx - phaseTwoCorrScore e ζ ρ fc₂ U_idx| ≤ ε / 2 :=
        phaseTwoCorrScore_lip e hρ_abs rfl hMζ_pos hε0 fc₁ fc₂ hacc U_idx hU_card
      have htrue_exp_eq (U_idx : Finset (Fin m)) :
          (𝔼 zFull : Fin m → Bool,
            phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) U_idx) =
          𝔼 z : ι → Bool,
            corrWithClass
              (noiseOp ρ (lowDegreePart ζ (restrictOn (B_idx.image jFn) z F)))
              (juntasSub (U_idx.image jFn)) :=
        expect_phaseTwoCorrScore_eq f hinj B_idx ζ hρ_abs U_idx
      -- Probabilistic concentration over `replicateFin t_z`:
      have hnot1 : ¬(1 ≤ ε) := not_le.mpr hε1
      set pRound := evalWithCoord (algLowDegRound m B_idx ζ η_fc δ_fc) f jFn
      set pPi := Cslib.Probability.PMF.pi fun _ : Fin t_z ↦ pRound
      set cands := candSubsetsList B_idx k
      simp only [algPhaseTwo, hk0, hnot1, ↓reduceDIte]
      rw [evalWithCoord_map, evalWithCoord_replicateFin, PMF.toOuterMeasure_map_apply]
      change (pPi.toOuterMeasure _).toReal ≤ δ
      let AllFcGood : Set (Fin t_z → LowDegRoundSample m k' ζ m_in) :=
        {rounds | ∀ r : Fin t_z, ∀ S : Finset (Fin k'), #S ≤ ζ →
          |roundFourierTable (rounds r) S - fourierCoeff (f_z (rounds r).1) S| ≤ η_fc}
      have hFcBad : (pPi.toOuterMeasure AllFcGoodᶜ).toReal ≤ δ / 2 := by
        have hcompl : AllFcGoodᶜ =
            {rounds | ∃ r : Fin t_z, rounds r ∈
              {ω : LowDegRoundSample m k' ζ m_in |
                ¬∀ S : Finset (Fin k'), #S ≤ ζ →
                  |roundFourierTable ω S - fourierCoeff (f_z ω.1) S| ≤ η_fc}} := by
          ext rounds; simp only [AllFcGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
        rw [hcompl]
        have hmul := pi_exists_toOuterMeasure_le_mul pRound _ (by positivity) hround_sp.2.2 t_z
        refine hmul.trans ?_
        have hlow_R : ((lowDegList k' ζ).length : ℝ) ≤ N_low_max := by exact_mod_cast hlow_le
        calc (t_z : ℝ) * (((lowDegList k' ζ).length : ℝ) * δ_fc)
            ≤ (t_z : ℝ) * ((N_low_max : ℝ) * δ_fc) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlow_R hδfc_pos.le) (by positivity)
          _ = δ / 2 := by dsimp [δ_fc]; field_simp
      let AllZGood : Set (Fin t_z → LowDegRoundSample m k' ζ m_in) :=
        {rounds | ∀ idx : Fin cands.length,
          |(∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1))
              (cands.get idx)) / (t_z : ℝ) -
            𝔼 zFull : Fin m → Bool,
              phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) (cands.get idx)| ≤ ε / 2}
      have hZBad : (pPi.toOuterMeasure AllZGoodᶜ).toReal ≤ δ / 2 := by
        have hsingle_idx (idx : Fin cands.length) :
            (pPi.toOuterMeasure
              {rounds | ε / 2 ≤
                |(∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1))
                    (cands.get idx)) / (t_z : ℝ) -
                  𝔼 zFull : Fin m → Bool,
                    phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull))
                      (cands.get idx)|}).toReal ≤
              (δ / 2) / (N_cand_max : ℝ) := by
          let sc (ω : LowDegRoundSample m k' ζ m_in) : ℝ :=
            phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z ω.1)) (cands.get idx)
          have hsc_abs (ω : LowDegRoundSample m k' ζ m_in) : |sc ω| ≤ 1 := by
            have hnn : 0 ≤ sc ω := le_min zero_le_one (expect_nonneg fun _ _ ↦ abs_nonneg _)
            have hle1_sc : sc ω ≤ 1 := min_le_left 1 _
            exact abs_le.mpr ⟨by linarith, hle1_sc⟩
          have hmean_eq :
              (∑ ω : LowDegRoundSample m k' ζ m_in, (pRound ω).toReal * sc ω) =
                𝔼 zFull : Fin m → Bool,
                  phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) (cands.get idx) := by
            have h1 := Cslib.Probability.PMF.sum_map_mul pRound Prod.fst
              (fun zFull ↦ phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) (cands.get idx))
            rw [hround_sp.2.1, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul] at h1
            exact h1.symm
          have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
            (m := t_z) pRound sc hsc_abs (by positivity : 0 ≤ ε / 2)
          rw [hmean_eq] at hhoeff
          have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
          rw [ENNReal.toReal_ofReal (by positivity)] at htoR
          exact htoR.trans (two_mul_exp_neg_le_of_fourierSampleCount
            (by positivity : 0 < ε / 2) (by positivity) (le_max_right 1 _))
        have hcov : AllZGoodᶜ ⊆ ⋃ idx ∈ (univ : Finset (Fin cands.length)),
            {rounds : Fin t_z → LowDegRoundSample m k' ζ m_in |
              ε / 2 ≤
                |(∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1))
                    (cands.get idx)) / (t_z : ℝ) -
                  𝔼 zFull : Fin m → Bool,
                    phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) (cands.get idx)|} := by
          intro rounds hbad
          simp only [AllZGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hbad
          obtain ⟨idx, hgt⟩ := hbad
          exact Set.mem_biUnion (mem_univ idx) hgt.le
        have hbu := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hcov).trans
          (MeasureTheory.measure_biUnion_finset_le univ _)
        have htoR := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hbu
        rw [ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at htoR
        have hcand_R : (cands.length : ℝ) ≤ N_cand_max := by exact_mod_cast hcand_le
        calc (pPi.toOuterMeasure AllZGoodᶜ).toReal
            ≤ ∑ idx : Fin cands.length, (pPi.toOuterMeasure _).toReal := htoR
          _ ≤ ∑ _idx : Fin cands.length, ((δ / 2) / (N_cand_max : ℝ)) :=
              sum_le_sum fun idx _ ↦ hsingle_idx idx
          _ = (cands.length : ℝ) * ((δ / 2) / (N_cand_max : ℝ)) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (N_cand_max : ℝ) * ((δ / 2) / (N_cand_max : ℝ)) :=
              mul_le_mul_of_nonneg_right hcand_R (by positivity)
          _ = δ / 2 := mul_div_cancel₀ (δ / 2) (by positivity)
      -- Combine `AllFcGood ∩ AllZGood` via union bound (`≤ δ / 2 + δ / 2 = δ`):
      have hsub_union :
          ((fun rounds : Fin t_z → LowDegRoundSample m k' ζ m_in ↦
              let cEst (U_idx : Finset (Fin m)) : ℝ :=
                (∑ t : Fin t_z, phaseTwoCorrScore e ζ ρ
                  (roundFourierTable (rounds t)) U_idx) / (t_z : ℝ)
              argmaxWithDefault cEst B_idx cands) ⁻¹'
            {uc : Finset (Fin m) × ℝ |
              ¬(B_idx ⊆ uc.1 ∧ #uc.1 ≤ k ∧
                uc.2 ≤ corrWithClass F (juntasSub (uc.1.image jFn)) + 2 * ε ∧
                ∀ T : Finset ι, B_idx.image jFn ⊆ T → T ⊆ univ.image jFn → #T ≤ k →
                  (𝔼 z : ι → Bool,
                    ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                      fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
                    ε ^ 2 / 4 →
                  corrWithClass F (juntasSub T) - (16 / 5) * ε ≤ uc.2)}) ⊆
          AllFcGoodᶜ ∪ AllZGoodᶜ := by
        intro rounds hbad
        by_contra hboth
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hboth
        obtain ⟨hfc_g, hz_g⟩ := hboth
        apply hbad
        dsimp only
        let cEst (U_idx : Finset (Fin m)) : ℝ :=
          (∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (roundFourierTable (rounds r)) U_idx) / (t_z : ℝ)
        let cTrue (U_idx : Finset (Fin m)) : ℝ :=
          𝔼 zFull : Fin m → Bool, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z zFull)) U_idx
        have hacc_all (U_idx : Finset (Fin m)) (hBU : B_idx ⊆ U_idx) (hUk : #U_idx ≤ k) :
            |cEst U_idx - cTrue U_idx| ≤ ε := by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (mem_candSubsetsList.mpr ⟨hBU, hUk⟩)
          have h1 : |cEst U_idx -
              (∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1)) U_idx) /
                (t_z : ℝ)| ≤ ε / 2 := by
            dsimp [cEst]
            rw [← sub_div, abs_div, abs_of_pos (by dsimp [t_z]; positivity : (0 : ℝ) < t_z),
              div_le_iff₀ (by dsimp [t_z]; positivity)]
            rw [← sum_sub_distrib]
            calc |∑ r : Fin t_z, _|
                ≤ ∑ r : Fin t_z, |phaseTwoCorrScore e ζ ρ (roundFourierTable (rounds r)) U_idx -
                    phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1)) U_idx| :=
                  abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin t_z, (ε / 2) :=
                  sum_le_sum fun r _ ↦ hscore_lip _ _ (hfc_g r) U_idx hUk
              _ = (ε / 2) * (t_z : ℝ) := by
                  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          have h2 : |(∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ (fourierCoeff (f_z (rounds r).1))
              U_idx) / (t_z : ℝ) - cTrue U_idx| ≤ ε / 2 := by
            dsimp only [cTrue]
            rw [← hidx]
            exact hz_g idx
          have htri := abs_add_le
            (cEst U_idx - (∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ
              (fourierCoeff (f_z (rounds r).1)) U_idx) / (t_z : ℝ))
            ((∑ r : Fin t_z, phaseTwoCorrScore e ζ ρ
              (fourierCoeff (f_z (rounds r).1)) U_idx) / (t_z : ℝ) - cTrue U_idx)
          rw [sub_add_sub_cancel] at htri
          linarith
        obtain ⟨hbest_val, hbest_mem, hbest_max⟩ := argmaxWithDefault_spec cEst B_idx cands
        set U_out := (argmaxWithDefault cEst B_idx cands).1
        have hU_props : B_idx ⊆ U_out ∧ #U_out ≤ k := by
          rcases hbest_mem with hU_eq | hmem
          · rw [hU_eq]; exact ⟨Subset.rfl, hBk⟩
          · exact mem_candSubsetsList.mp hmem
        have hrest_bdd (z : ι → Bool) (x : ι → Bool) :
            |restrictOn (B_idx.image jFn) z F x| ≤ 1 :=
          (abs_toRealSign f _).le
        have hub_out : cEst U_out ≤ corrWithClass F (juntasSub (U_out.image jFn)) + 2 * ε := by
          have herr := (abs_le.mp (hacc_all U_out hU_props.1 hU_props.2)).2
          dsimp only [cTrue] at herr
          rw [htrue_exp_eq U_out] at herr
          have h55 (z : ι → Bool) :
              corrWithClass (noiseOp ρ (lowDegreePart ζ (restrictOn (B_idx.image jFn) z F)))
                (juntasSub (U_out.image jFn)) ≤
              corrWithClass (noiseOp ρ (restrictOn (B_idx.image jFn) z F))
                (juntasSub (U_out.image jFn)) + ε := by
            have hc := claim_cor_noise_to_cor_noise_low_deg hk1 hε0 hε1.le
              (h := restrictOn (B_idx.image jFn) z F)
              (hrest_bdd z) (U_out.image jFn)
            linarith [(abs_le.mp hc).1]
          have hl1 (z : ι → Bool) :
              corrWithClass (noiseOp ρ (restrictOn (B_idx.image jFn) z F))
                (juntasSub (U_out.image jFn)) ≤
              corrWithClass (restrictOn (B_idx.image jFn) z F) (juntasSub (U_out.image jFn)) := by
            rw [(claim_maximum_correlation_junta _ _).2.2,
              (claim_maximum_correlation_junta _ _).2.2]
            have hcomm : projAvg (U_out.image jFn) (noiseOp ρ (restrictOn (B_idx.image jFn) z F)) =
                noiseOp ρ (projAvg (U_out.image jFn) (restrictOn (B_idx.image jFn) z F)) := by
              ext x
              rw [← sum_fourierCoeff_mul_chi
                (projAvg (U_out.image jFn) (noiseOp ρ (restrictOn (B_idx.image jFn) z F))) x,
                ← sum_fourierCoeff_mul_chi
                (noiseOp ρ (projAvg (U_out.image jFn) (restrictOn (B_idx.image jFn) z F))) x]
              refine sum_congr rfl fun S _ ↦ ?_
              have hp (g : (ι → Bool) → ℝ) :
                  fourierCoeff (projAvg (U_out.image jFn) g) S =
                    if S ⊆ U_out.image jFn then fourierCoeff g S else 0 :=
                fourierCoeff_subsetProjection (U_out.image jFn) g S
              rw [hp, fourierCoeff_noiseOp_eq, fourierCoeff_noiseOp_eq, hp]
              split_ifs <;> ring
            rw [hcomm]
            exact fact_noise_op_l1_norm hρ_abs _
          have hne_univ : (univ : Finset (ι → Bool)).Nonempty := univ_nonempty
          have hexp_ub :
              (𝔼 z : ι → Bool,
                corrWithClass (noiseOp ρ (lowDegreePart ζ (restrictOn (B_idx.image jFn) z F)))
                  (juntasSub (U_out.image jFn))) ≤
              corrWithClass F (juntasSub (U_out.image jFn)) + ε := by
            rw [corrWithClass_eq_expect_restrictOn F (image_subset_image hU_props.1),
              ← expect_const hne_univ ε, ← expect_add_distrib]
            exact expect_le_expect fun z _ ↦ by linarith [h55 z, hl1 z]
          linarith
        refine ⟨hU_props.1, hU_props.2, hbest_val.trans_le hub_out,
          fun T hBT hTS hTk hmass ↦ ?_⟩
        let T_idx : Finset (Fin m) := univ.filter fun r ↦ jFn r ∈ T
        have hT_img : T_idx.image jFn = T := by
          ext i; simp only [T_idx, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hiT ↦ by obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS hiT); exact ⟨r, hiT, rfl⟩⟩
        have hBT_idx : B_idx ⊆ T_idx := fun r hr ↦
          mem_filter.mpr ⟨mem_univ r, hBT (mem_image_of_mem jFn hr)⟩
        have hTk_idx : #T_idx ≤ k := by rwa [← hT_img, card_image_of_injective T_idx hinj] at hTk
        have hT_mem : T_idx ∈ cands := mem_candSubsetsList.mpr ⟨hBT_idx, hTk_idx⟩
        have hmax_T : cEst T_idx ≤ (argmaxWithDefault cEst B_idx cands).2 := hbest_max T_idx hT_mem
        have herr_T := (abs_le.mp (hacc_all T_idx hBT_idx hTk_idx)).1
        dsimp only [cTrue] at herr_T
        rw [htrue_exp_eq T_idx, hT_img] at herr_T
        have hne_univ : (univ : Finset (ι → Bool)).Nonempty := univ_nonempty
        have h55_T :
            (𝔼 z : ι → Bool,
              corrWithClass (noiseOp ρ (restrictOn (B_idx.image jFn) z F)) (juntasSub T)) - ε ≤
            𝔼 z : ι → Bool,
              corrWithClass (noiseOp ρ (lowDegreePart ζ (restrictOn (B_idx.image jFn) z F)))
                (juntasSub T) := by
          rw [← expect_const hne_univ ε, ← expect_sub_distrib]
          refine expect_le_expect fun z _ ↦ ?_
          have hc := claim_cor_noise_to_cor_noise_low_deg hk1 hε0 hε1.le
            (h := restrictOn (B_idx.image jFn) z F)
            (hrest_bdd z) T
          linarith [(abs_le.mp hc).2]
        have h56_T := (abs_le.mp (claim_cor_to_cor_noise hk1 hε0 hε1.le f hBT hmass)).1
        rw [← corrWithClass_eq_expect_restrictOn F hBT] at h56_T
        linarith
      have hunion := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hsub_union).trans
        (MeasureTheory.measure_union_le AllFcGoodᶜ AllZGoodᶜ)
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hunion
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoR
      linarith

end PhaseTwoAlgorithm

end Papers.arxiv_2106_00287
