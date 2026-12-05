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

public import Papers.arxiv_2106_00287.ImprovedDMN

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
# Phase One: High-Level Subset Branching Process (§5.1)

Formalizes Algorithm 5 (`algPhaseOneBranch`, `main-no-comments.tex:1086-1115`), Claim 5.4
(`claim_prob_of_sample`, `main-no-comments.tex:1137-1174`), and Lemma 5.3
(`lemma_phase_one_correctness`, `main-no-comments.tex:1119-1125,1180-1191`) of Iyer, Tal, and
Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms. Query-complexity bounds (Claims 5.5a &
A.1) and the single-`z` node-sampling counterexample live in `PhaseTwoLowLevels.lean`.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section PhaseOne

/-! ### Finite Carrier of `κ`-Subsets and Post-Restriction Fourier Identities -/

/-- Finite type of `κ`-element subsets of `Fin k'`. -/
public abbrev KappaSubset (k' κ : ℕ) : Type :=
  {U : Finset (Fin k') // #U = κ}

/-- `KappaSubset k' κ` has cardinality `k'.choose κ`. -/
public theorem card_kappaSubset (k' κ : ℕ) :
    Fintype.card (KappaSubset k' κ) = k'.choose κ := by
  have hbij : (univ : Finset (KappaSubset k' κ)).image Subtype.val =
      (univ : Finset (Fin k')).powersetCard κ := by
    ext U
    simp only [mem_image, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hU ↦ ⟨⟨U, hU⟩, rfl⟩⟩
  rw [← card_univ, ← card_image_of_injective _ Subtype.val_injective, hbij, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- `KappaSubset k' κ` is nonempty whenever `κ ≤ k'`. -/
public theorem nonempty_kappaSubset {k' κ : ℕ} (h : κ ≤ k') : Nonempty (KappaSubset k' κ) := by
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k'))) (by simpa using h)
  exact ⟨⟨U, hU⟩⟩

/-- Expected high-level Fourier mass of `restrictOn B z F` inside `T \ B` (`B ⊆ T`) equals the
Fourier mass of `F` on `R ⊆ T` with `#(R \ B) ≥ κ` (`main-no-comments.tex:1151-1155`). -/
public theorem expect_restrictOn_fourier_ge_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) {B T : Finset ι} (hBT : B ⊆ T) (κ : ℕ) :
    (𝔼 z : ι → Bool, ∑ S with S ⊆ T \ B ∧ κ ≤ #S, fourierCoeff (restrictOn B z F) S ^ 2) =
      ∑ R with R ⊆ T ∧ κ ≤ #(R \ B), fourierCoeff F R ^ 2 := by
  rw [expect_sum_comm]
  have hterm (S : Finset ι) :
      (𝔼 z : ι → Bool, fourierCoeff (restrictOn B z F) S ^ 2) =
        ∑ R with R \ B = S, fourierCoeff F R ^ 2 := by
    have hrw (z : ι → Bool) :
        fourierCoeff (restrictOn B z F) S ^ 2 =
          fourierCoeff (fun x ↦ F (Bᶜ.piecewise x z)) S ^ 2 := by
      rw [restrictOn_eq_restrictCompl_compl]; rfl
    simp_rw [hrw]
    rw [expect_fourierCoeff_piecewise_sq]
    exact sum_congr (by ext R; simp [sdiff_eq_inter_compl]) fun _ _ ↦ rfl
  simp_rw [hterm]
  have hbiU :
      (univ.filter fun R : Finset ι ↦ R ⊆ T ∧ κ ≤ #(R \ B)) =
        (univ.filter fun S : Finset ι ↦ S ⊆ T \ B ∧ κ ≤ #S).biUnion
          fun S ↦ univ.filter fun R : Finset ι ↦ R \ B = S := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hRT, hcard⟩
      exact ⟨R \ B, ⟨sdiff_subset_sdiff hRT Subset.rfl, hcard⟩, rfl⟩
    · rintro ⟨S, ⟨hSTB, hcard⟩, rfl⟩
      refine ⟨fun i hiR ↦ ?_, hcard⟩
      by_cases hiB : i ∈ B
      · exact hBT hiB
      · exact (mem_sdiff.mp (hSTB (mem_sdiff.mpr ⟨hiR, hiB⟩))).1
  rw [hbiU, sum_biUnion]
  intro S₁ _ S₂ _ hne
  exact disjoint_filter.mpr fun R _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Strict-cutoff (`κ < #S`) post-restriction Fourier mass is at most the `κ ≤ #S` mass. -/
public theorem expect_restrictOn_fourier_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) (B T : Finset ι) (κ : ℕ) :
    (𝔼 z : ι → Bool, ∑ S with S ⊆ T \ B ∧ κ < #S, fourierCoeff (restrictOn B z F) S ^ 2) ≤
      𝔼 z : ι → Bool, ∑ S with S ⊆ T \ B ∧ κ ≤ #S, fourierCoeff (restrictOn B z F) S ^ 2 :=
  expect_le_expect fun _ _ ↦
    sum_le_sum_of_subset_of_nonneg
      (monotone_filter_right univ fun _ _ h ↦ ⟨h.1, h.2.le⟩)
      fun _ _ _ ↦ sq_nonneg _

/-! ### Algorithm 5 (`algPhaseOneBranch`) and Structural Invariants -/

/-- Branching width `r = ⌈40 * ln 10 / (min 2 ε)²⌉₊ + 1` in Algorithm 5
(`main-no-comments.tex:1092,1181`). -/
@[expose] public noncomputable def branchFactor (ε : ℝ) : ℕ :=
  Nat.ceil (40 * Real.log 10 / (min 2 ε) ^ 2) + 1

/-- Branching tree depth `N = 3 * (k / κ) + ⌈3 * ln(2 / δ)⌉₊ + 1` in Algorithm 5
(`main-no-comments.tex:1092,1095`). -/
@[expose] public noncomputable def branchDepth (k κ : ℕ) (δ : ℝ) : ℕ :=
  3 * (k / κ) + Nat.ceil (3 * Real.log (2 / δ)) + 1

public theorem branchFactor_pos (ε : ℝ) : 1 ≤ branchFactor ε := Nat.le_add_left 1 _

public theorem branchFactor_cast_add_one_le {ε : ℝ} (hε : 0 < ε) :
    ((branchFactor ε + 1 : ℕ) : ℝ) ≤ 40 * Real.log 10 / (min 2 ε) ^ 2 + 3 := by
  have hlog : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hεm : 0 < min 2 ε := lt_min (by norm_num) hε
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * Real.log 10 / (min 2 ε) ^ 2)).le
  dsimp [branchFactor]; push_cast; linarith

public theorem branchDepth_pos (k κ : ℕ) (δ : ℝ) : 1 ≤ branchDepth k κ δ := Nat.le_add_left 1 _

public theorem branchDepth_cast_le (k κ : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (branchDepth k κ δ : ℝ) ≤ 3 * ((k / κ : ℕ) : ℝ) + 3 * Real.log (2 / δ) + 2 := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * Real.log (2 / δ))).le
  dsimp [branchDepth]; push_cast; linarith

/-- Worst-case `WithCoordAlg` query count of one subset draw `algPhaseOneSingleSample`. -/
@[expose] public noncomputable def phaseOneSingleQueryBound
    (m k κ : ℕ) (ε δ : ℝ) : ℕ :=
  let ε_eff := min 2 ε
  let r_br := branchFactor ε
  let N_depth := branchDepth k κ δ
  let N_sub_max := m.choose κ
  let ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
  let δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
  let δ_imp := ε_acc / (8 * ((2 * κ * Nat.clog 2 (10 * k) : ℕ) + 1 : ℝ))
  let R_imp := samplingInnerReps m δ_imp
  (range (m + 1)).sup fun k' ↦
    lambdaSetEvalCount k k' κ (ε_acc / 2) δ_sample * (m + m ^ 2 * R_imp + 1)

/-- Worst-case `WithCoordAlg` query count of `algPhaseOneBranch m k κ ε δ`. -/
@[expose] public noncomputable def phaseOneTreeQueryBound
    (m k κ : ℕ) (ε δ : ℝ) : ℕ :=
  ((branchFactor ε + 1) ^ branchDepth k κ δ) * phaseOneSingleQueryBound m k κ ε δ

/-- Single independent `(z_j, M_j)` draw of size `κ` from `univ \ chosen` for Algorithm 5
(`main-no-comments.tex:1099-1106`). -/
public noncomputable def algPhaseOneSingleSample {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k κ : ℕ) (ε δ : ℝ) (chosen : Finset (Fin m)) :
    WithCoordAlg ι m (Finset (Fin m)) :=
  let rem := (univ : Finset (Fin m)) \ chosen
  let k' := #rem
  if hk' : κ ≤ k' then
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    let ε_eff := min 2 ε
    let r_br := branchFactor ε
    let N_depth := branchDepth k κ δ
    let N_sub_max := m.choose κ
    let ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
    let δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
    let δ_imp := ε_acc / (8 * ((2 * κ * Nat.clog 2 (10 * k) : ℕ) + 1 : ℝ))
    let R_imp := samplingInnerReps m δ_imp
    let Q_grid := Nat.ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) + 1
    have hne : Nonempty (KappaSubset k' κ) := nonempty_kappaSubset hk'
    sampleUniform (Fin m → Bool) >>= fun zFull ↦
      let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
        fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
      algLambdaEstimateSet A_round k κ (ε_acc / 2) δ_sample >>= fun lamEst ↦
        (fun u : KappaSubset k' κ ↦ u.1.image e) <$>
          @sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid
  else
    pure ∅

/-- Recursive branching tree of Algorithm 5 (`alg:phase-one-branch`,
`main-no-comments.tex:1095-1111`), collecting candidate subsets in `Finset (Finset (Fin m))`. -/
public noncomputable def algPhaseOneTree {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k κ : ℕ) (ε δ : ℝ) :
    ℕ → Finset (Fin m) → WithCoordAlg ι m (Finset (Finset (Fin m)))
  | 0, chosen => pure {chosen}
  | t + 1, chosen =>
    if k < #chosen + κ ∨ #(univ \ chosen) < κ then
      pure {chosen}
    else
      let r_br := branchFactor ε
      replicateFin r_br (algPhaseOneSingleSample m k κ ε δ chosen) >>= fun Ms ↦
        algPhaseOneTree m k κ ε δ t chosen >>= fun L₀ ↦
          (fun Ls : Fin r_br → Finset (Finset (Fin m)) ↦ L₀ ∪ univ.biUnion Ls) <$>
            finMapM fun j : Fin r_br ↦ algPhaseOneTree m k κ ε δ t (chosen ∪ Ms j)

/-- Algorithm 5 (`alg:phase-one-branch`, `main-no-comments.tex:1086-1115`): runs `algPhaseOneTree`
from `∅` to depth `branchDepth k κ δ`. -/
public noncomputable def algPhaseOneBranch {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k κ : ℕ) (ε δ : ℝ) : WithCoordAlg ι m (Finset (Finset (Fin m))) :=
  algPhaseOneTree m k κ ε δ (branchDepth k κ δ) ∅

/-- Worst-case query bound and support invariants of `algPhaseOneSingleSample`. -/
public theorem algPhaseOneSingleSample_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k κ : ℕ) (ε δ : ℝ) (chosen : Finset (Fin m)) :
    ProbOracleComp.IsQueryBounded (algPhaseOneSingleSample (ι := ι) m k κ ε δ chosen)
        (phaseOneSingleQueryBound m k κ ε δ) ∧
      ∀ (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (M : Finset (Fin m)),
        κ ≤ #(univ \ chosen) →
        evalWithCoord (algPhaseOneSingleSample m k κ ε δ chosen) f jFn M ≠ 0 →
        M ⊆ univ \ chosen ∧ #M = κ := by
  have hq :
      ProbOracleComp.IsQueryBounded (algPhaseOneSingleSample (ι := ι) m k κ ε δ chosen)
        (phaseOneSingleQueryBound m k κ ε δ) := by
    dsimp [algPhaseOneSingleSample]
    split_ifs with hk'
    · set rem := (univ : Finset (Fin m)) \ chosen
      set k' := #rem
      have hk'_le_m : k' ≤ m := by simpa using card_le_univ rem
      let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
      set ε_eff := min 2 ε
      set r_br := branchFactor ε
      set N_depth := branchDepth k κ δ
      set N_sub_max := m.choose κ
      set ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
      set δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
      set δ_imp := ε_acc / (8 * ((2 * κ * Nat.clog 2 (10 * k) : ℕ) + 1 : ℝ))
      set R_imp := samplingInnerReps m δ_imp
      set Q_grid := Nat.ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) + 1
      have hne : Nonempty (KappaSubset k' κ) := nonempty_kappaSubset hk'
      have hAq (zFull : Fin m → Bool) (x : Fin k' → Bool) :
          ProbOracleComp.IsQueryBounded
            (algImplicitJunta (ι := ι) m R_imp (embedCoord e x zFull))
            (m + m ^ 2 * R_imp + 1) :=
        (isQueryBounded_algSampling m R_imp _).bind fun y ↦ isQueryBounded_queryFnCoord y
      have hle_sup :
          lambdaSetEvalCount k k' κ (ε_acc / 2) δ_sample * (m + m ^ 2 * R_imp + 1) ≤
            phaseOneSingleQueryBound m k κ ε δ :=
        Finset.le_sup
          (f := fun t ↦ lambdaSetEvalCount k t κ (ε_acc / 2) δ_sample * (m + m ^ 2 * R_imp + 1))
          (mem_range.mpr (Nat.lt_succ_of_le hk'_le_m))
      have hbody_q : ProbOracleComp.IsQueryBounded
          (sampleUniform (Fin m → Bool) >>= fun zFull ↦
            let A_round := fun x ↦ algImplicitJunta (ι := ι) m R_imp (embedCoord e x zFull)
            algLambdaEstimateSet A_round k κ (ε_acc / 2) δ_sample >>= fun lamEst ↦
              (fun u ↦ u.1.image e) <$>
                @sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid)
          (0 + (lambdaSetEvalCount k k' κ (ε_acc / 2) δ_sample * (m + m ^ 2 * R_imp + 1) + 0)) :=
        (isQueryBounded_sampleUniform (Fin m → Bool)).bind fun zFull ↦
          (isQueryBounded_algLambdaEstimateSet (hAq zFull) k κ (ε_acc / 2) δ_sample).bind
            fun lamEst ↦ isQueryBounded_map _
              (@isQueryBounded_sampleProportional _ _ (KappaSubset k' κ) _ hne
                (fun u ↦ lamEst u.1) Q_grid)
      exact hbody_q.mono (by omega)
    · exact (OracleComp.IsCostBounded.pure ∅ 0).mono (Nat.zero_le _)
  refine ⟨hq, fun f jFn M hk' hsupp ↦ ?_⟩
  dsimp [algPhaseOneSingleSample] at hsupp
  rw [dite_eq_left hk'] at hsupp
  simp only [evalWithCoord_bind, evalWithCoord_map, PMF.bind_apply, PMF.map_apply] at hsupp
  set rem := (univ : Finset (Fin m)) \ chosen
  let e : Fin #rem ↪o Fin m := rem.orderEmbOfFin rfl
  by_contra hbad
  apply hsupp
  refine tsum_eq_zero_iff.mpr fun zFull ↦ mul_eq_zero_of_right _ ?_
  refine tsum_eq_zero_iff.mpr fun lamEst ↦ mul_eq_zero_of_right _ ?_
  refine tsum_eq_zero_iff.mpr fun u ↦ ?_
  split_ifs with heq
  · subst heq
    apply False.elim (hbad ⟨?_, ?_⟩)
    · intro x hx
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx
      exact Finset.orderEmbOfFin_mem rem rfl r
    · rw [card_image_of_injective u.1 e.injective, u.2]
  · rfl

/-- Worst-case query bound, cardinality bound, and `#B ≤ k` invariant of `algPhaseOneBranch`. -/
public theorem algPhaseOneBranch_query_and_invariants {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k κ : ℕ) (ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (algPhaseOneBranch (ι := ι) m k κ ε δ)
        (phaseOneTreeQueryBound m k κ ε δ) ∧
      ∀ (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (L : Finset (Finset (Fin m))),
        evalWithCoord (algPhaseOneBranch m k κ ε δ) f jFn L ≠ 0 →
        #L ≤ (branchFactor ε + 1) ^ branchDepth k κ δ ∧
          ∅ ∈ L ∧ ∀ B_idx ∈ L, #B_idx ≤ k := by
  set r := branchFactor ε
  set q1 := phaseOneSingleQueryBound m k κ ε δ
  have hsingle := fun c ↦ algPhaseOneSingleSample_spec (ι := ι) m k κ ε δ c
  have htree_q : ∀ (t : ℕ) (chosen : Finset (Fin m)),
      ProbOracleComp.IsQueryBounded (algPhaseOneTree (ι := ι) m k κ ε δ t chosen)
        (((r + 1) ^ t - 1) * q1) := by
    intro t; induction t with
    | zero =>
      intro chosen
      simpa [algPhaseOneTree] using OracleComp.IsCostBounded.pure ({chosen} : Finset _) 0
    | succ t hrec =>
      intro chosen
      dsimp [algPhaseOneTree]
      split_ifs with hstop
      · exact (OracleComp.IsCostBounded.pure ({chosen} : Finset _) 0).mono (Nat.zero_le _)
      · have hrep := isQueryBounded_replicateFin r (hsingle chosen).1
        have hstep := hrep.bind fun Ms ↦
          (hrec chosen).bind fun L₀ ↦
            isQueryBounded_map (fun Ls : Fin r → Finset (Finset (Fin m)) ↦ L₀ ∪ univ.biUnion Ls)
              (isQueryBounded_finMapM fun j : Fin r ↦ hrec (chosen ∪ Ms j))
        set P := (r + 1) ^ t
        have hP1 : 1 ≤ P := Nat.one_le_pow t (r + 1) (by positivity)
        have harith : r + ((P - 1) + r * (P - 1)) = (r + 1) ^ (t + 1) - 1 := by
          have hp : (r + 1) ^ (t + 1) = (r + 1) * P := pow_succ' (r + 1) t
          have hmul : (r + 1) * (P - 1) = (P - 1) + r * (P - 1) := by ring
          have hsub : (r + 1) * (P - 1) = (r + 1) * P - (r + 1) := Nat.mul_sub_one (r + 1) P
          have hge : r + 1 ≤ (r + 1) * P := le_mul_of_one_le_right (by positivity) hP1
          omega
        exact hstep.mono (le_of_eq (by dsimp [q1]; rw [← harith]; ring))
  have htree_inv (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
      ∀ (t : ℕ) (chosen : Finset (Fin m)) (hc_k : #chosen ≤ k) (L : Finset (Finset (Fin m))),
        evalWithCoord (algPhaseOneTree m k κ ε δ t chosen) f jFn L ≠ 0 →
        #L ≤ (r + 1) ^ t ∧ chosen ∈ L ∧ ∀ B_idx ∈ L, chosen ⊆ B_idx ∧ #B_idx ≤ k := by
    intro t; induction t with
    | zero =>
      intro chosen hc_k L hsupp
      simp only [algPhaseOneTree, evalWithCoord_pure, PMF.pure_apply] at hsupp
      split_ifs at hsupp with heq
      · subst heq
        refine ⟨by simp, mem_singleton_self _, fun B hB ↦ ?_⟩
        rw [mem_singleton.mp hB]
        exact ⟨Subset.rfl, hc_k⟩
      · exact absurd rfl hsupp
    | succ t ih_tree =>
      intro chosen hc_k L hsupp
      dsimp [algPhaseOneTree] at hsupp
      split_ifs at hsupp with hstop
      · simp only [evalWithCoord_pure, PMF.pure_apply] at hsupp
        split_ifs at hsupp with heq
        · subst heq
          refine ⟨Nat.one_le_pow _ _ (by positivity), mem_singleton_self _, fun B hB ↦ ?_⟩
          rw [mem_singleton.mp hB]
          exact ⟨Subset.rfl, hc_k⟩
        · exact absurd rfl hsupp
      · push Not at hstop
        obtain ⟨hck_le, hk'_ge⟩ := hstop
        simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_replicateFin,
          evalWithCoord_finMapM, PMF.bind_apply, PMF.map_apply] at hsupp
        have hex :
            ∃ (Ms : Fin r → Finset (Fin m)) (L₀ : Finset (Finset (Fin m)))
              (Ls : Fin r → Finset (Finset (Fin m))),
              (∀ j, evalWithCoord (algPhaseOneSingleSample m k κ ε δ chosen) f jFn (Ms j) ≠ 0) ∧
              evalWithCoord (algPhaseOneTree m k κ ε δ t chosen) f jFn L₀ ≠ 0 ∧
              (∀ j, evalWithCoord (algPhaseOneTree m k κ ε δ t (chosen ∪ Ms j)) f jFn (Ls j) ≠ 0) ∧
              L₀ ∪ univ.biUnion Ls = L := by
          by_contra hall
          push Not at hall
          apply hsupp
          refine tsum_eq_zero_iff.mpr fun Ms ↦ ?_
          by_cases hMs0 : (Cslib.Probability.PMF.pi fun _ : Fin r ↦
              evalWithCoord (algPhaseOneSingleSample m k κ ε δ chosen) f jFn) Ms = 0
          · rw [hMs0, zero_mul]
          · have hMs_each (j : Fin r) :
                evalWithCoord (algPhaseOneSingleSample m k κ ε δ chosen) f jFn (Ms j) ≠ 0 :=
              fun hj0 ↦ hMs0 (by
                rw [Cslib.Probability.PMF.pi_apply]; exact prod_eq_zero (mem_univ j) hj0)
            refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun L₀ ↦ ?_)
            by_cases hL₀0 : evalWithCoord (algPhaseOneTree m k κ ε δ t chosen) f jFn L₀ = 0
            · rw [hL₀0, zero_mul]
            · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun Ls ↦ ?_)
              by_cases hLs0 : (Cslib.Probability.PMF.pi fun j : Fin r ↦
                  evalWithCoord (algPhaseOneTree m k κ ε δ t (chosen ∪ Ms j)) f jFn) Ls = 0
              · rw [hLs0, ite_self]
              · have hLs_each (j : Fin r) :
                    evalWithCoord (algPhaseOneTree m k κ ε δ t (chosen ∪ Ms j)) f jFn (Ls j) ≠ 0 :=
                  fun hj0 ↦ hLs0 (by
                    rw [Cslib.Probability.PMF.pi_apply]; exact prod_eq_zero (mem_univ j) hj0)
                split_ifs with heq
                · exact absurd heq.symm (hall Ms L₀ Ls hMs_each hL₀0 hLs_each)
                · rfl
        obtain ⟨Ms, L₀, Ls, hMs, hL₀, hLs, rfl⟩ := hex
        obtain ⟨hc_L₀, hmem_L₀, hall_L₀⟩ := ih_tree chosen hc_k L₀ hL₀
        have hMs_card (j : Fin r) : #(chosen ∪ Ms j) ≤ k := by
          have hMj := (hsingle chosen).2 f jFn (Ms j) hk'_ge (hMs j)
          exact (card_union_le _ _).trans (by omega)
        have ih_j := fun j ↦ ih_tree (chosen ∪ Ms j) (hMs_card j) (Ls j) (hLs j)
        refine ⟨?_, mem_union_left _ hmem_L₀, fun B hB ↦ ?_⟩
        · calc #(L₀ ∪ univ.biUnion Ls)
              ≤ #L₀ + #(univ.biUnion Ls) := card_union_le _ _
            _ ≤ (r + 1) ^ t + ∑ j : Fin r, #(Ls j) :=
                Nat.add_le_add hc_L₀ card_biUnion_le
            _ ≤ (r + 1) ^ t + ∑ _j : Fin r, (r + 1) ^ t :=
                Nat.add_le_add_left (sum_le_sum fun j _ ↦ (ih_j j).1) _
            _ = (r + 1) ^ (t + 1) := by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
                ring
        · rcases mem_union.mp hB with hB0 | hBj
          · exact hall_L₀ B hB0
          · obtain ⟨j, _, hB_Lj⟩ := mem_biUnion.mp hBj
            obtain ⟨hsub_j, hk_j⟩ := (ih_j j).2.2 B hB_Lj
            exact ⟨subset_union_left.trans hsub_j, hk_j⟩
  refine ⟨(htree_q (branchDepth k κ δ) ∅).mono
    (Nat.mul_le_mul_right q1 (Nat.sub_le _ 1)),
    fun f jFn L hsupp ↦ ?_⟩
  obtain ⟨hcard, hmem, hall⟩ := htree_inv f jFn (branchDepth k κ δ) ∅ (by simp) L hsupp
  exact ⟨hcard, hmem, fun B hB ↦ (hall B hB).2⟩

/-! ### Claim 5.4 (`claim_prob_of_sample`) and Lemma 5.3 (`lemma_phase_one_correctness`) -/

/-- Instrumented single sample of Algorithm 5 carrying the `λ_U`-estimation accuracy flag `bad`. -/
public noncomputable def phaseOneSingleSampleWithBad {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) (jFn : Fin m → ι)
    (k κ : ℕ) (ε δ : ℝ) (chosen : Finset (Fin m)) :
    PMF (Finset (Fin m) × Bool) :=
  let rem := (univ : Finset (Fin m)) \ chosen
  let k' := #rem
  if hk' : κ ≤ k' then
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    let ε_eff := min 2 ε
    let r_br := branchFactor ε
    let N_depth := branchDepth k κ δ
    let N_sub_max := m.choose κ
    let ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
    let δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
    let δ_imp := ε_acc / (8 * ((2 * κ * Nat.clog 2 (10 * k) : ℕ) + 1 : ℝ))
    let R_imp := samplingInnerReps m δ_imp
    let Q_grid := Nat.ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) + 1
    have hne : Nonempty (KappaSubset k' κ) := nonempty_kappaSubset hk'
    (PMF.uniformOfFintype (Fin m → Bool)).bind fun zFull ↦
      let f_z : (Fin k' → Bool) → ℝ := fun x ↦ implicitJunta f jFn (embedCoord e x zFull)
      let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
        fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
      (evalWithCoord (algLambdaEstimateSet A_round k κ (ε_acc / 2) δ_sample) f jFn).bind
        fun lamEst ↦
          let b' : Bool :=
            decide (¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U f_z| ≤ ε_acc)
          (evalWithCoord
            (@sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid)
            f jFn).map fun u ↦ (u.1.image e, b')
  else
    PMF.pure (∅, false)

private theorem phaseOneSingleSampleWithBad_fst {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) (jFn : Fin m → ι)
    (k κ : ℕ) (ε δ : ℝ) (chosen : Finset (Fin m)) :
    (phaseOneSingleSampleWithBad f jFn k κ ε δ chosen).map Prod.fst =
      evalWithCoord (algPhaseOneSingleSample m k κ ε δ chosen) f jFn := by
  dsimp [phaseOneSingleSampleWithBad, algPhaseOneSingleSample]
  split_ifs with hk'
  · simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_sampleUniform,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  · simp [evalWithCoord_pure]

private theorem phaseOneSingleSampleWithBad_bad_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (k : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (chosen : Finset (Fin m)) :
    ((phaseOneSingleSampleWithBad f jFn k κ ε δ chosen).toOuterMeasure
      {sb | sb.2 = true}).toReal ≤
      δ / (2 * (branchDepth k κ δ : ℝ) * (branchFactor ε : ℝ)) := by
  set δ_sample := δ / (2 * (branchDepth k κ δ : ℝ) * (branchFactor ε : ℝ))
  have hbranch_pos : (0 : ℝ) < branchFactor ε := by dsimp [branchFactor]; positivity
  have hdepth_pos : (0 : ℝ) < branchDepth k κ δ := by dsimp [branchDepth]; positivity
  have hδ_sample : 0 < δ_sample := by positivity
  dsimp [phaseOneSingleSampleWithBad]
  split_ifs with hk'
  · set rem := (univ : Finset (Fin m)) \ chosen
    set k' := #rem
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    set ε_eff := min 2 ε
    have hε_eff : 0 < ε_eff := lt_min (by norm_num) hε
    set N_sub_max := m.choose κ
    set ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
    have hε_acc : 0 < ε_acc := by positivity
    set H := 2 * κ * Nat.clog 2 (10 * k)
    set δ_imp := ε_acc / (8 * ((H : ℝ) + 1))
    have hδ_imp : 0 < δ_imp := by positivity
    set R_imp := samplingInnerReps m δ_imp
    set Q_grid := Nat.ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) + 1
    have hne : Nonempty (KappaSubset k' κ) := nonempty_kappaSubset hk'
    refine (toOuterMeasure_bind_le_add (PMF.uniformOfFintype (Fin m → Bool)) _ Set.univ _
      (by simp) hδ_sample.le fun zFull _ ↦ ?_).trans_eq (zero_add δ_sample)
    let f_z : (Fin k' → Bool) → ℝ := fun x ↦ implicitJunta f jFn (embedCoord e x zFull)
    let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
      fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
    let h_A : (Fin k' → Bool) → ℝ :=
      fun x ↦ pmfSignExpect (evalWithCoord (A_round x) f jFn)
    have hAlg_A : IsRandomizedBoundedAlg (exactCoordHandler f jFn) h_A A_round :=
      isRandomizedBoundedAlg_of_prog (exactCoordHandler f jFn) A_round
    have hAq (x : Fin k' → Bool) :
        ProbOracleComp.IsQueryBounded (A_round x) (m + m ^ 2 * R_imp + 1) :=
      (isQueryBounded_algSampling m R_imp _).bind fun y ↦ isQueryBounded_queryFnCoord y
    have hlam_sp := lemma_lambda_U_correctness hAlg_A hAq k hκ
      (by positivity : 0 < ε_acc / 2) hδ_sample
    have hdiff_lam (U : Finset (Fin k')) (hU : #U = κ) :
        |lambdaSet k U h_A - lambdaSet k U f_z| ≤ ε_acc / 2 := by
      have hU_ne : U.Nonempty := card_pos.mp (by omega)
      have hpt_diff (x : Fin k' → Bool) : |h_A x - f_z x| ≤ 2 * δ_imp :=
        ((theorem_implicit_junta_access f hinj).2 (embedCoord e x zFull) hδ_imp le_rfl).2
      have hab := abs_lambdaSet_sub_le k hU_ne hAlg_A.abs_le_one
        (fun x ↦ abs_implicitJunta_le_one f jFn _) hpt_diff
      have hhor : lambdaSetHorizon k U = H := lambdaSetHorizon_of_card_eq k hU
      rw [hhor] at hab
      have heq_rhs : 2 * ((H : ℝ) + 1) * (2 * δ_imp) = ε_acc / 2 := by
        dsimp [δ_imp]
        have hne_h : ((H : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      linarith
    let GoodLam : Set (Finset (Fin k') → ℝ) :=
      {lamEst | ∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U h_A| ≤ ε_acc / 2}
    have hGoodLam_c : GoodLamᶜ =
        {lamEst | ¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U h_A| ≤ ε_acc / 2} :=
      rfl
    refine (toOuterMeasure_bind_le_add _ _ GoodLam _
      (hGoodLam_c ▸ hlam_sp.2) le_rfl fun lamEst hgood ↦ ?_).trans_eq (add_zero δ_sample)
    have hall_acc : ∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U f_z| ≤ ε_acc :=
      fun U hU ↦ by
        have h1 := hgood U hU
        have h2 := hdiff_lam U hU
        have htri := abs_add_le (lamEst U - lambdaSet k U h_A)
          (lambdaSet k U h_A - lambdaSet k U f_z)
        rw [sub_add_sub_cancel] at htri
        linarith
    have hb'_false :
        decide (¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U f_z| ≤ ε_acc) =
          false := decide_eq_false (not_not.mpr hall_acc)
    rw [PMF.toOuterMeasure_map_apply]
    have hempty :
        ((fun u : KappaSubset k' κ ↦
          (u.1.image e,
            decide (¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U f_z| ≤ ε_acc))) ⁻¹'
          {sb : Finset (Fin m) × Bool | sb.2 = true}) = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hb'_false, Bool.false_eq_true,
        Set.mem_empty_iff_false]
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  · have hnot : (∅, false) ∉ ({sb : Finset (Fin m) × Bool | sb.2 = true} : Set _) := by simp
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.toReal_zero]
    exact hδ_sample.le

/-- Claim 5.4 (`claim:prob-of-sample`, `main-no-comments.tex:1137-1174`): if
`chosen.image jFn = B ⊆ T`,
`T ⊆ univ.image jFn`, `#T ≤ k`, `1 ≤ κ ≤ k`, and the expected post-restriction Fourier mass of `f`
on `S ⊆ T \ B` of size `≥ κ` exceeds `ε² / 4`, then `phaseOneSingleSampleWithBad` lands in
`{sb | sb.2 = true ∨ (sb.1 ⊆ T_idx \ chosen ∧ #sb.1 = κ)}` (hence on the accuracy event `E`,
samples `κ` new coordinate oracles inside `T \ B`) with probability at least `ε² / 40`. -/
public theorem claim_prob_of_sample {ι : Type} [Fintype ι] [DecidableEq ι]
    {m k κ : ℕ} (hκ : 1 ≤ κ) (hκk : κ ≤ k)
    (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {chosen : Finset (Fin m)} {T : Finset ι}
    (hBT : chosen.image jFn ⊆ T) (hTS : T ⊆ univ.image jFn) (hTk : #T ≤ k)
    {ε δ : ℝ} (hε : 0 < ε)
    (hmass : ε ^ 2 / 4 <
      𝔼 z : ι → Bool,
        ∑ S with S ⊆ T \ chosen.image jFn ∧ κ ≤ #S,
          fourierCoeff (restrictOn (chosen.image jFn) z (toRealSign f)) S ^ 2) :
    let T_idx := univ.filter fun r : Fin m ↦ jFn r ∈ T
    ε ^ 2 / 40 ≤
      ((phaseOneSingleSampleWithBad f jFn k κ ε δ chosen).toOuterMeasure
        {sb : Finset (Fin m) × Bool |
          sb.2 = true ∨ (sb.1 ⊆ T_idx \ chosen ∧ #sb.1 = κ)}).toReal := by
  intro T_idx
  set F := toRealSign f
  set g := implicitJunta f jFn
  set B := chosen.image jFn
  have hmass_R : ε ^ 2 / 4 < ∑ R with R ⊆ T ∧ κ ≤ #(R \ B), fourierCoeff F R ^ 2 := by
    rwa [expect_restrictOn_fourier_ge_eq F hBT κ] at hmass
  have hparseval : ∑ R with R ⊆ T ∧ κ ≤ #(R \ B), fourierCoeff F R ^ 2 ≤ 1 := by
    calc ∑ R with R ⊆ T ∧ κ ≤ #(R \ B), fourierCoeff F R ^ 2
        ≤ ∑ R : Finset ι, fourierCoeff F R ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x, F x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq F).symm
      _ = 1 := by simp [F]
  have hε2 : ε ≤ 2 := by nlinarith [hε]
  have hε_eff_eq : min 2 ε = ε := min_eq_right hε2
  set ε_eff := min 2 ε
  have hε_eff : 0 < ε_eff := hε_eff_eq.symm ▸ hε
  have hT_img : T_idx.image jFn = T := by
    ext i
    simp only [T_idx, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
      fun hiT ↦ by
        obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS hiT)
        exact ⟨r, hiT, rfl⟩⟩
  have hT_idx_k : #T_idx ≤ k := by
    rwa [← hT_img, card_image_of_injective T_idx hinj] at hTk
  have hmass_W :
      (∑ W with W ⊆ T_idx ∧ κ ≤ #(W \ chosen), fourierCoeff g W ^ 2) =
        ∑ R with R ⊆ T ∧ κ ≤ #(R \ B), fourierCoeff F R ^ 2 := by
    have himg_filt :
        (univ.filter fun R : Finset ι ↦ R ⊆ T ∧ κ ≤ #(R \ B)) =
          (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∧ κ ≤ #(W \ chosen)).image
            (fun W ↦ W.image jFn) := by
      ext R
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hRT, hcard⟩
        let W := univ.filter fun r : Fin m ↦ jFn r ∈ R
        have hW_img : W.image jFn = R := by
          ext i
          simp only [W, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hiR ↦ by
              obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS (hRT hiR))
              exact ⟨r, hiR, rfl⟩⟩
        have hW_sub : W ⊆ T_idx := fun r hr ↦
          mem_filter.mpr ⟨mem_univ r, hRT (mem_filter.mp hr).2⟩
        have hsdiff_img : (W \ chosen).image jFn = R \ B := by
          rw [image_sdiff W chosen hinj, hW_img]
        have hcard_W : κ ≤ #(W \ chosen) := by
          rwa [← hsdiff_img, card_image_of_injective _ hinj] at hcard
        exact ⟨W, ⟨hW_sub, hcard_W⟩, hW_img⟩
      · rintro ⟨W, ⟨hWT, hcard⟩, rfl⟩
        have hWT_img : W.image jFn ⊆ T := by rw [← hT_img]; exact image_subset_image hWT
        have hsdiff_img : (W \ chosen).image jFn = W.image jFn \ B := image_sdiff W chosen hinj
        refine ⟨hWT_img, ?_⟩
        rwa [← hsdiff_img, card_image_of_injective _ hinj]
    have hinj_set : Function.Injective (fun W : Finset (Fin m) ↦ W.image jFn) :=
      fun W₁ W₂ h ↦ by
        ext r
        have := Finset.ext_iff.mp h (jFn r)
        simpa [hinj.eq_iff] using this
    rw [himg_filt, sum_image hinj_set.injOn]
    exact sum_congr rfl fun W _ ↦ by rw [fourierCoeff_implicitJunta f hinj W]
  have hmass_g : ε ^ 2 / 4 < ∑ W with W ⊆ T_idx ∧ κ ≤ #(W \ chosen), fourierCoeff g W ^ 2 := by
    rwa [hmass_W]
  set rem := (univ : Finset (Fin m)) \ chosen
  set k' := #rem
  have hk' : κ ≤ k' := by
    have hne_filt : (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∧
      κ ≤ #(W \ chosen)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hmass_g
      linarith [sq_pos_of_pos hε]
    obtain ⟨W₀, hW₀⟩ := hne_filt
    have hsub : W₀ \ chosen ⊆ rem := sdiff_subset_sdiff (subset_univ W₀) Subset.rfl
    exact (mem_filter.mp hW₀).2.2.trans (card_le_card hsub)
  have hk'_le_m : k' ≤ m := by simpa using card_le_univ rem
  dsimp [phaseOneSingleSampleWithBad]
  rw [dite_eq_left hk']
  let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
  have hne : Nonempty (KappaSubset k' κ) := nonempty_kappaSubset hk'
  set r_br := branchFactor ε
  set N_depth := branchDepth k κ δ
  set N_sub_max := m.choose κ
  set ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
  have hε_acc : 0 < ε_acc := by positivity
  set δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
  set δ_imp := ε_acc / (8 * ((2 * κ * Nat.clog 2 (10 * k) : ℕ) + 1 : ℝ))
  set R_imp := samplingInnerReps m δ_imp
  set Q_grid := Nat.ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) + 1
  set V := T_idx \ chosen
  set V_idx : Finset (Fin k') := univ.filter fun r ↦ e r ∈ V
  have hV_idx_k : #V_idx ≤ k := by
    have himg_sub : V_idx.image e ⊆ T_idx := by
      intro u hu
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hu
      exact (mem_sdiff.mp (mem_filter.mp hr).2).1
    rw [← card_image_of_injective V_idx e.injective]
    exact (card_le_card himg_sub).trans hT_idx_k
  set V_sub : Finset (KappaSubset k' κ) := univ.filter fun u ↦ u.1 ⊆ V_idx
  have hN_sub_le : (k'.choose κ : ℝ) ≤ max 1 (N_sub_max : ℝ) :=
    (Nat.cast_le.mpr (Nat.choose_le_choose κ hk'_le_m)).trans (le_max_right 1 _)
  have hV_sub_le : (#V_sub : ℝ) ≤ max 1 (N_sub_max : ℝ) :=
    (Nat.cast_le.mpr (by simpa [card_kappaSubset] using card_le_univ V_sub)).trans hN_sub_le
  let HitSet : Set (Finset (Fin m) × Bool) :=
    {sb | sb.2 = true ∨ (sb.1 ⊆ V ∧ #sb.1 = κ)}
  have hu_hit (u : KappaSubset k' κ) (hu : u ∈ V_sub) (b' : Bool) :
      (u.1.image e, b') ∈ HitSet := by
    right
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨r, hrU, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ((mem_filter.mp hu).2 hrU)).2
    · rw [card_image_of_injective u.1 e.injective, u.2]
  let f_z (zFull : Fin m → Bool) (x : Fin k' → Bool) : ℝ := g (embedCoord e x zFull)
  have hcond_lb (zFull : Fin m → Bool) (lamEst : Finset (Fin k') → ℝ) :
      ((1 / 8 : ℝ) * ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2) -
        ε_eff ^ 2 / 384 ≤
      (((evalWithCoord
          (@sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid)
          f jFn).map fun u ↦
            (u.1.image e,
              decide (¬∀ U : Finset (Fin k'), #U = κ →
                |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc))
        ).toOuterMeasure HitSet).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hall_acc :
        ∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc
    · have hsub_pre : (V_sub : Set (KappaSubset k' κ)) ⊆
          (fun u : KappaSubset k' κ ↦
            (u.1.image e,
              decide (¬∀ U : Finset (Fin k'), #U = κ →
                |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc))) ⁻¹' HitSet :=
        fun u hu ↦ hu_hit u hu _
      refine le_trans ?_ (ENNReal.toReal_mono
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_pre))
      have hsum_sub_eq (φ : Finset (Fin k') → ℝ) :
          (∑ u : KappaSubset k' κ, φ u.1) = ∑ U with #U = κ, φ U := by
        have hbij : (univ.filter fun U : Finset (Fin k') ↦ #U = κ) =
            (univ : Finset (KappaSubset k' κ)).image Subtype.val := by
          ext U
          simp only [mem_filter, mem_univ, true_and, mem_image]
          exact ⟨fun hU ↦ ⟨⟨U, hU⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.2⟩
        rw [hbij, sum_image Subtype.val_injective.injOn]
      have hsum_lam_ub : ∑ u : KappaSubset k' κ, lambdaSet k u.1 (f_z zFull) ≤ 3 := by
        have hpt_ub (u : KappaSubset k' κ) :
            lambdaSet k u.1 (f_z zFull) ≤ 3 * setNormInf u.1 (f_z zFull) :=
          (theorem_ninf_ub_lb_set (card_pos.mp (by rw [u.2]; omega))
            (u.2.trans_le hκk) (f_z zFull)).2
        calc ∑ u : KappaSubset k' κ, lambdaSet k u.1 (f_z zFull)
            ≤ ∑ u : KappaSubset k' κ, 3 * setNormInf u.1 (f_z zFull) :=
              sum_le_sum fun u _ ↦ hpt_ub u
          _ = 3 * ∑ U with #U = κ, setNormInf U (f_z zFull) := by
              rw [← mul_sum, hsum_sub_eq (fun U ↦ setNormInf U (f_z zFull))]
          _ = 3 * ∑ S with κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2 := by
              rw [sum_setNormalizedInfluence_card_eq κ (f_z zFull)]
          _ ≤ 3 * 1 := by
              gcongr
              calc ∑ S with κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2
                  ≤ ∑ S : Finset (Fin k'), fourierCoeff (f_z zFull) S ^ 2 :=
                    sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
                _ = 𝔼 x, f_z zFull x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
                _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) :=
                    expect_le_expect fun x _ ↦ by
                      have hb := abs_implicitJunta_le_one f jFn (embedCoord e x zFull)
                      have hsq : |f_z zFull x| ^ 2 ≤ 1 ^ 2 :=
                        pow_le_pow_left₀ (abs_nonneg _) hb 2
                      simpa [sq_abs] using hsq
                _ = 1 := expect_const univ_nonempty 1
          _ = 3 := mul_one 3
      have hε_eff_sq_le4 : ε_eff ^ 2 ≤ 4 := by
        have hle2 : ε_eff ≤ 2 := min_le_left 2 ε
        nlinarith [hε_eff.le]
      have hsub_acc : (k'.choose κ : ℝ) * ε_acc ≤ ε_eff ^ 2 / 96 := by
        dsimp [ε_acc]
        calc (k'.choose κ : ℝ) * (ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ)))
            ≤ max 1 (N_sub_max : ℝ) * (ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))) :=
              mul_le_mul_of_nonneg_right hN_sub_le (by positivity)
          _ = ε_eff ^ 2 / 96 := by
              have hne_m : max 1 (N_sub_max : ℝ) ≠ 0 := by positivity
              field_simp
      have hgrid_ub : (Fintype.card (KappaSubset k' κ) : ℝ) / (Q_grid : ℝ) ≤ ε_eff ^ 2 / 96 := by
        rw [card_kappaSubset]
        have hQ_ge : 96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2 ≤ Q_grid := by
          dsimp [Q_grid]; push_cast
          linarith [Nat.le_ceil (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2)]
        have hQ_pos : (0 : ℝ) < Q_grid := by positivity
        rw [div_le_iff₀ hQ_pos]
        calc (k'.choose κ : ℝ) ≤ max 1 (N_sub_max : ℝ) := hN_sub_le
          _ = (ε_eff ^ 2 / 96) * (96 * max 1 (N_sub_max : ℝ) / ε_eff ^ 2) := by
              have hne_e : ε_eff ^ 2 ≠ 0 := by positivity
              field_simp
          _ ≤ (ε_eff ^ 2 / 96) * (Q_grid : ℝ) :=
              mul_le_mul_of_nonneg_left hQ_ge (by positivity)
      have hB4 : (∑ u : KappaSubset k' κ, max 0 (lamEst u.1)) +
          (Fintype.card (KappaSubset k' κ) : ℝ) / (Q_grid : ℝ) ≤ 4 := by
        have hmax_sum : ∑ u : KappaSubset k' κ, max 0 (lamEst u.1) ≤
            (∑ u : KappaSubset k' κ, lambdaSet k u.1 (f_z zFull)) +
              (k'.choose κ : ℝ) * ε_acc := by
          have hpt (u : KappaSubset k' κ) :
              max 0 (lamEst u.1) ≤ lambdaSet k u.1 (f_z zFull) + ε_acc := by
            have hlam_nn : 0 ≤ lambdaSet k u.1 (f_z zFull) :=
              (mul_nonneg (by norm_num) (lowDegreeSetNormalizedInfluence_nonneg k u.1 _)).trans
                (theorem_ninf_ub_lb_set (card_pos.mp (by rw [u.2]; omega))
                  (u.2.trans_le hκk) (f_z zFull)).1
            refine max_le (by linarith) ?_
            linarith [(abs_le.mp (hall_acc u.1 u.2)).2]
          calc ∑ u : KappaSubset k' κ, max 0 (lamEst u.1)
              ≤ ∑ u : KappaSubset k' κ, (lambdaSet k u.1 (f_z zFull) + ε_acc) :=
                sum_le_sum fun u _ ↦ hpt u
            _ = (∑ u : KappaSubset k' κ, lambdaSet k u.1 (f_z zFull)) +
                  (k'.choose κ : ℝ) * ε_acc := by
                rw [sum_add_distrib, sum_const, card_univ, card_kappaSubset, nsmul_eq_mul]
        linarith
      have hprop := @sampleProportional_mem_prob_ge _ _ (exactCoordHandler f jFn)
        (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid (by dsimp [Q_grid]; omega)
        (B := 4) (by norm_num) hB4 V_sub
      refine le_trans ?_ hprop
      have hV_lb :
          (1 / 2 : ℝ) * (∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2) -
            ε_eff ^ 2 / 96 ≤ ∑ u ∈ V_sub, lamEst u.1 := by
        have h1 : ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2 ≤
            ∑ U with U ⊆ V_idx ∧ #U = κ, lowDegSetNormInf k U (f_z zFull) :=
          sum_fourierCoeff_sq_le_sum_lowDegreeSetNormalizedInfluence hV_idx_k (f_z zFull)
        have hV_sub_img : V_sub.image Subtype.val =
            univ.filter fun U : Finset (Fin k') ↦ U ⊆ V_idx ∧ #U = κ := by
          ext U
          simp only [V_sub, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.2⟩,
            fun ⟨hUV, hUκ⟩ ↦ ⟨⟨U, hUκ⟩, hUV, rfl⟩⟩
        have h2 : (1 / 2 : ℝ) *
            (∑ U with U ⊆ V_idx ∧ #U = κ, lowDegSetNormInf k U (f_z zFull)) ≤
            ∑ u ∈ V_sub, lambdaSet k u.1 (f_z zFull) := by
          rw [← hV_sub_img, sum_image Subtype.val_injective.injOn, mul_sum]
          exact sum_le_sum fun u _ ↦
            (theorem_ninf_ub_lb_set (card_pos.mp (by rw [u.2]; omega))
              (u.2.trans_le hκk) (f_z zFull)).1
        have h3 : (∑ u ∈ V_sub, lambdaSet k u.1 (f_z zFull)) - (#V_sub : ℝ) * ε_acc ≤
            ∑ u ∈ V_sub, lamEst u.1 := by
          have hpt (u : KappaSubset k' κ) :
              lambdaSet k u.1 (f_z zFull) - ε_acc ≤ lamEst u.1 := by
            linarith [(abs_le.mp (hall_acc u.1 u.2)).1]
          calc (∑ u ∈ V_sub, lambdaSet k u.1 (f_z zFull)) - (#V_sub : ℝ) * ε_acc
              = ∑ u ∈ V_sub, (lambdaSet k u.1 (f_z zFull) - ε_acc) := by
                rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ V_sub, lamEst u.1 := sum_le_sum fun u _ ↦ hpt u
        have hV_acc : (#V_sub : ℝ) * ε_acc ≤ ε_eff ^ 2 / 96 := by
          dsimp [ε_acc]
          calc (#V_sub : ℝ) * (ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ)))
              ≤ max 1 (N_sub_max : ℝ) * (ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))) :=
                mul_le_mul_of_nonneg_right hV_sub_le (by positivity)
            _ = ε_eff ^ 2 / 96 := by
                have hne_m : max 1 (N_sub_max : ℝ) ≠ 0 := by positivity
                field_simp
        linarith
      linarith
    · have hb'_true :
          decide (¬∀ U : Finset (Fin k'), #U = κ →
            |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc) = true :=
        decide_eq_true hall_acc
      have huniv_pre :
          ((fun u : KappaSubset k' κ ↦
            (u.1.image e,
              decide (¬∀ U : Finset (Fin k'), #U = κ →
                |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc))) ⁻¹' HitSet) = Set.univ := by
        ext u
        simp only [HitSet, Set.mem_preimage, Set.mem_ofPred_eq, hb'_true, true_or, Set.mem_univ]
      rw [huniv_pre]
      have hprob1 :
          ((evalWithCoord
            (@sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid)
            f jFn).toOuterMeasure Set.univ).toReal = 1 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        simp [Cslib.Probability.PMF.sum_toReal]
      rw [hprob1]
      have hparseval_fz :
          ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2 ≤ 1 := by
        calc ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2
            ≤ ∑ S : Finset (Fin k'), fourierCoeff (f_z zFull) S ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = 𝔼 x, f_z zFull x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
          _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) :=
              expect_le_expect fun x _ ↦ by
                have hb := abs_implicitJunta_le_one f jFn (embedCoord e x zFull)
                have hsq : |f_z zFull x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
                simpa [sq_abs] using hsq
          _ = 1 := expect_const univ_nonempty 1
      linarith [show (0 : ℝ) ≤ ε_eff ^ 2 / 384 by positivity]
  let val (zFull : Fin m → Bool) : ℝ :=
    max 0 (((1 / 8 : ℝ) * ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2) -
      ε_eff ^ 2 / 384)
  have hval_nn (zFull : Fin m → Bool) : 0 ≤ val zFull := le_max_left 0 _
  let pLam (zFull : Fin m → Bool) : PMF (Finset (Fin k') → ℝ) :=
    evalWithCoord (algLambdaEstimateSet
      (fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)) k κ (ε_acc / 2) δ_sample) f jFn
  let qInner (zFull : Fin m → Bool) (lamEst : Finset (Fin k') → ℝ) :
      PMF (Finset (Fin m) × Bool) :=
    (evalWithCoord
      (@sampleProportional _ _ (KappaSubset k' κ) _ hne (fun u ↦ lamEst u.1) Q_grid) f jFn).map
      fun u ↦
        (u.1.image e,
          decide (¬∀ U : Finset (Fin k'), #U = κ →
            |lamEst U - lambdaSet k U (f_z zFull)| ≤ ε_acc))
  have hle_lam (zFull : Fin m → Bool) :
      ENNReal.ofReal (val zFull) ≤ ((pLam zFull).bind (qInner zFull)).toOuterMeasure HitSet := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hpt (lamEst : Finset (Fin k') → ℝ) :
        ENNReal.ofReal (val zFull) ≤ (qInner zFull lamEst).toOuterMeasure HitSet :=
      (ENNReal.ofReal_le_iff_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
        (max_le ENNReal.toReal_nonneg (hcond_lb zFull lamEst))
    calc ENNReal.ofReal (val zFull)
        = (∑' lamEst, pLam zFull lamEst) * ENNReal.ofReal (val zFull) := by
          rw [(pLam zFull).tsum_coe, one_mul]
      _ = ∑' lamEst, pLam zFull lamEst * ENNReal.ofReal (val zFull) :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' lamEst, pLam zFull lamEst * (qInner zFull lamEst).toOuterMeasure HitSet :=
          tsum_le_tsum fun lamEst ↦ mul_le_mul_right (hpt lamEst) _
  have houter_enn :
      ∑ zFull : Fin m → Bool,
        PMF.uniformOfFintype (Fin m → Bool) zFull * ENNReal.ofReal (val zFull) ≤
      ((PMF.uniformOfFintype (Fin m → Bool)).bind fun zFull ↦
        (pLam zFull).bind (qInner zFull)).toOuterMeasure HitSet := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    exact sum_le_sum fun zFull _ ↦ mul_le_mul_right (hle_lam zFull) _
  have houter_real := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) houter_enn
  rw [ENNReal.toReal_sum fun zFull _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top] at houter_real
  have hsum_val :
      (∑ zFull : Fin m → Bool,
        (PMF.uniformOfFintype (Fin m → Bool) zFull * ENNReal.ofReal (val zFull)).toReal) =
      𝔼 zFull : Fin m → Bool, val zFull := by
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hval_nn _)]
    exact Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul val
  rw [hsum_val] at houter_real
  refine le_trans ?_ houter_real
  have hexp_ge :
      (𝔼 zFull : Fin m → Bool,
        (((1 / 8 : ℝ) * ∑ S with S ⊆ V_idx ∧ κ ≤ #S, fourierCoeff (f_z zFull) S ^ 2) -
          ε_eff ^ 2 / 384)) ≤
      𝔼 zFull : Fin m → Bool, val zFull :=
    expect_le_expect fun zFull _ ↦ le_max_right 0 _
  refine le_trans ?_ hexp_ge
  rw [expect_sub_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm]
  dsimp only [f_z]
  simp_rw [expect_fourierCoeff_embedCoord_sq e.injective g]
  have hrem_img : univ.image e = rem := by
    refine eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hu
      exact Finset.orderEmbOfFin_mem rem rfl r
    · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
  let projW (W : Finset (Fin m)) : Finset (Fin k') := univ.filter fun r ↦ e r ∈ W
  have hfib_sum :
      (∑ S with S ⊆ V_idx ∧ κ ≤ #S,
        ∑ W with projW W = S, fourierCoeff g W ^ 2) =
      ∑ W with projW W ⊆ V_idx ∧ κ ≤ #(projW W), fourierCoeff g W ^ 2 := by
    have hbiU :
        (univ.filter fun W : Finset (Fin m) ↦ projW W ⊆ V_idx ∧ κ ≤ #(projW W)) =
        (univ.filter fun S : Finset (Fin k') ↦ S ⊆ V_idx ∧ κ ≤ #S).biUnion
          fun S ↦ univ.filter fun W : Finset (Fin m) ↦ projW W = S := by
      ext W
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun h ↦ ⟨projW W, h, rfl⟩, by rintro ⟨S, hS, rfl⟩; exact hS⟩
    rw [hbiU, sum_biUnion]
    intro S₁ _ S₂ _ hne
    exact disjoint_filter.mpr fun W _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hfib_sum]
  have hsub_W :
      (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∧ κ ≤ #(W \ chosen)) ⊆
        univ.filter fun W : Finset (Fin m) ↦ projW W ⊆ V_idx ∧ κ ≤ #(projW W) := by
    intro W hW
    obtain ⟨_, hWT, hcard⟩ := mem_filter.mp hW
    have hproj_img : (projW W).image e = W \ chosen := by
      ext u
      simp only [projW, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨r, heW, rfl⟩
        exact ⟨heW, (mem_sdiff.mp (Finset.orderEmbOfFin_mem rem rfl r)).2⟩
      · rintro ⟨huW, huc⟩
        have hu_rem : u ∈ rem := mem_sdiff.mpr ⟨mem_univ u, huc⟩
        rw [← hrem_img] at hu_rem
        obtain ⟨r, _, rfl⟩ := mem_image.mp hu_rem
        exact ⟨r, huW, rfl⟩
    refine mem_filter.mpr ⟨mem_univ W, ?_, ?_⟩
    · intro r hr
      have heW : e r ∈ W := (mem_filter.mp hr).2
      have he_rem : e r ∈ rem := Finset.orderEmbOfFin_mem rem rfl r
      exact mem_filter.mpr ⟨mem_univ r, mem_sdiff.mpr ⟨hWT heW, (mem_sdiff.mp he_rem).2⟩⟩
    · rwa [← hproj_img, card_image_of_injective _ e.injective] at hcard
  have hmass_le :
      ∑ W with W ⊆ T_idx ∧ κ ≤ #(W \ chosen), fourierCoeff g W ^ 2 ≤
        ∑ W with projW W ⊆ V_idx ∧ κ ≤ #(projW W), fourierCoeff g W ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsub_W fun _ _ _ ↦ sq_nonneg _
  rw [hε_eff_eq]
  linarith [sq_nonneg ε]

private noncomputable def iterateStep {S : Type*} (step : S → PMF (S × Bool)) : ℕ → S → PMF S
  | 0, s => PMF.pure s
  | t + 1, s => ((step s).map Prod.fst).bind (iterateStep step t)

private theorem runChainWithBad_map_fst_eq_iterateStep {S : Type*} (step : S → PMF (S × Bool)) :
    ∀ (n : ℕ) (s : S) (bad : Bool),
      (runChainWithBad step n (s, bad)).map Prod.fst = iterateStep step n s
  | 0, s, _ => by simp [runChainWithBad, iterateStep]
  | n + 1, s, bad => by
    simp only [runChainWithBad, PMF.map_bind, iterateStep, PMF.bind_map, Function.comp_def]
    congr 1; funext ⟨s', b'⟩
    exact runChainWithBad_map_fst_eq_iterateStep step n s' (bad || b')

private theorem pi_map_fst {α : Type*} [Finite α] (r : ℕ) (p : PMF (α × Bool)) :
    (Cslib.Probability.PMF.pi fun _ : Fin r ↦ p).map (fun ω j ↦ (ω j).1) =
      Cslib.Probability.PMF.pi fun _ : Fin r ↦ p.map Prod.fst := by
  classical
  let _ := Fintype.ofFinite α
  ext Ms
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hfst (a : α) : (p.map Prod.fst) a = ∑ b : Bool, p (a, b) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [sum_add_distrib]
    simp
  simp_rw [hfst]
  rw [Fintype.prod_sum]
  let e : (Fin r → α × Bool) ≃ (Fin r → α) × (Fin r → Bool) :=
    { toFun := fun ω ↦ (fun j ↦ (ω j).1, fun j ↦ (ω j).2)
      invFun := fun mb j ↦ (mb.1 j, mb.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun mb ↦ if Ms = mb.1 then ∏ j, p (mb.1 j, mb.2 j) else 0)
    (fun ω ↦ by dsimp [e]; split_ifs <;> rfl)]
  rw [Fintype.sum_prod_type]
  have hrow (Ms' : Fin r → α) :
      (∑ bs : Fin r → Bool, if Ms = Ms' then ∏ j, p (Ms' j, bs j) else 0) =
        if Ms = Ms' then ∑ bs : Fin r → Bool, ∏ j, p (Ms' j, bs j) else 0 := by
    split_ifs <;> simp
  simp_rw [hrow]
  simp

/-- Union bound on `PMF.pi` for the existence of a trial landing in `B`. -/
public theorem pi_exists_toOuterMeasure_le_mul {α : Type*} [Finite α]
    (p : PMF α) (B : Set α) {q : ℝ} (hq0 : 0 ≤ q)
    (hB : (p.toOuterMeasure B).toReal ≤ q) :
    ∀ L : ℕ, ((Cslib.Probability.PMF.pi fun _ : Fin L ↦ p).toOuterMeasure
      {ω : Fin L → α | ∃ j, ω j ∈ B}).toReal ≤ (L : ℝ) * q
  | 0 => by
    have hempty : {ω : Fin 0 → α | ∃ j, ω j ∈ B} = ∅ := by ext ω; simp
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  | L + 1 => by
    classical
    let _ := Fintype.ofFinite α
    have hdecomp : (Cslib.Probability.PMF.pi fun _ : Fin (L + 1) ↦ p) =
        p.bind fun head ↦
          (Cslib.Probability.PMF.pi fun _ : Fin L ↦ p).map
            (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) := by
      ext ω
      simp only [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, PMF.map_apply]
      rw [Fin.prod_univ_succ, tsum_eq_single (ω 0)]
      · congr 1
        rw [tsum_eq_single (Fin.tail ω)]
        · have hcons : Fin.cons (α := fun _ ↦ α) (ω 0) (Fin.tail ω) = ω := Fin.cons_self_tail ω
          simp [hcons, Fin.tail]
        · intro tail htail
          have hne : ω ≠ Fin.cons (α := fun _ ↦ α) (ω 0) tail := fun heq ↦
            htail (by simpa [Fin.tail_cons] using (congrArg Fin.tail heq).symm)
          simp [hne]
      · intro head hhead
        simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
        right
        intro tail heq
        exfalso
        apply hhead
        simpa [Fin.cons_zero] using (congrArg (fun f ↦ f 0) heq).symm
    rw [hdecomp, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((L : ℝ) * q) q]
    refine toOuterMeasure_bind_le_add p _ Bᶜ _ (by simpa using hB) (by positivity) fun head hh ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun tail : Fin L → α ↦ Fin.cons (α := fun _ ↦ α) head tail) ⁻¹'
        {ω : Fin (L + 1) → α | ∃ j, ω j ∈ B} = {tail : Fin L → α | ∃ j, tail j ∈ B} := by
      ext tail
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      have hh' : head ∉ B := hh
      simp [hh']
    rw [hpre]
    exact pi_exists_toOuterMeasure_le_mul p B hq0 hB L

/-- Lemma 5.3 (`lemma:phase-one-correctness`, `main-no-comments.tex:1119-1125,1180-1191`):
for any `1 ≤ κ`, `0 < ε`, `0 < δ`, injective `jFn : Fin m → ι`, and `T ⊆ univ.image jFn` of size
`#T ≤ k`, `algPhaseOneBranch m k κ ε δ` uses at most `phaseOneTreeQueryBound m k κ ε δ` queries,
always returns a collection `L` of at most `(branchFactor ε + 1) ^ branchDepth k κ δ` subsets each
of size `≤ k`, and with probability at least `1 - δ` returns some `B_idx ∈ L`
(`B = B_idx.image jFn ⊆ T`) whose expected post-restriction Fourier mass at and above level `κ`
inside `T \ B` is at most `ε² / 4`. -/
public theorem lemma_phase_one_correctness {ι : Type} [Fintype ι] [DecidableEq ι]
    {m k κ : ℕ} (hκ : 1 ≤ κ)
    (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {T : Finset ι} (hTS : T ⊆ univ.image jFn) (hTk : #T ≤ k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ProbOracleComp.IsQueryBounded (algPhaseOneBranch (ι := ι) m k κ ε δ)
        (phaseOneTreeQueryBound m k κ ε δ) ∧
      ((evalWithCoord (algPhaseOneBranch m k κ ε δ) f jFn).toOuterMeasure
        {L : Finset (Finset (Fin m)) |
          ¬(#L ≤ (branchFactor ε + 1) ^ branchDepth k κ δ ∧
            (∀ B_idx ∈ L, #B_idx ≤ k) ∧
            ∃ B_idx ∈ L, B_idx.image jFn ⊆ T ∧
              (𝔼 z : ι → Bool,
                ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                  fourierCoeff (restrictOn (B_idx.image jFn) z (toRealSign f)) S ^ 2) ≤
                ε ^ 2 / 4)}).toReal ≤ δ := by
  obtain ⟨hq, hinv⟩ := algPhaseOneBranch_query_and_invariants (ι := ι) m k κ ε δ
  refine ⟨hq, ?_⟩
  by_cases hδ1 : 1 ≤ δ
  · exact ((ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one).trans hδ1
  · push Not at hδ1
    set F := toRealSign f
    set T_idx : Finset (Fin m) := univ.filter fun r ↦ jFn r ∈ T
    have hT_img : T_idx.image jFn = T := by
      ext i
      simp only [T_idx, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
        fun hiT ↦ by
          obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS hiT)
          exact ⟨r, hiT, rfl⟩⟩
    have hT_idx_k : #T_idx ≤ k := by
      rwa [← hT_img, card_image_of_injective T_idx hinj] at hTk
    let GoalSet : Set (Finset (Fin m)) :=
      {c | c ⊆ T_idx ∧
        (𝔼 z : ι → Bool,
          ∑ S with S ⊆ T \ c.image jFn ∧ κ ≤ #S,
            fourierCoeff (restrictOn (c.image jFn) z F) S ^ 2) ≤ ε ^ 2 / 4}
    set pOut := evalWithCoord (algPhaseOneBranch m k κ ε δ) f jFn
    have hred_om :
        pOut.toOuterMeasure
          {L : Finset (Finset (Fin m)) |
            ¬(#L ≤ (branchFactor ε + 1) ^ branchDepth k κ δ ∧
              (∀ B_idx ∈ L, #B_idx ≤ k) ∧
              ∃ B_idx ∈ L, B_idx.image jFn ⊆ T ∧
                (𝔼 z : ι → Bool,
                  ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                    fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
                  ε ^ 2 / 4)} ≤
        pOut.toOuterMeasure {L : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun L ↦ ?_
      by_cases hp0 : pOut L = 0
      · simp [Set.indicator_apply, hp0]
      · obtain ⟨hlen, _, hall_k⟩ := hinv f jFn L hp0
        by_cases hex : ∃ B_idx ∈ L, B_idx ∈ GoalSet
        · obtain ⟨B_idx, hBL, hc_sub, hmass⟩ := hex
          have hBT : B_idx.image jFn ⊆ T := by rw [← hT_img]; exact image_subset_image hc_sub
          have hnot_bad : L ∉ {L' : Finset (Finset (Fin m)) |
              ¬(#L' ≤ (branchFactor ε + 1) ^ branchDepth k κ δ ∧
                (∀ B_idx ∈ L', #B_idx ≤ k) ∧
                ∃ B_idx ∈ L', B_idx.image jFn ⊆ T ∧
                  (𝔼 z : ι → Bool,
                    ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ ≤ #S,
                      fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
                    ε ^ 2 / 4)} :=
            fun hbad ↦ hbad ⟨hlen, hall_k, B_idx, hBL, hBT, hmass⟩
          rw [Set.indicator_of_notMem hnot_bad]
          exact zero_le
        · have hmem_rhs : L ∈ {L' : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L', B_idx ∈ GoalSet} := hex
          rw [Set.indicator_of_mem hmem_rhs]
          exact Set.indicator_le_self _ _ L
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hred_om).trans ?_
    by_cases hκ_gt_k : k < κ
    · have hempty_goal : (∅ : Finset (Fin m)) ∈ GoalSet := by
        refine ⟨empty_subset T_idx, ?_⟩
        have hno_S (z : ι → Bool) :
            (∑ S with S ⊆ T \ (∅ : Finset (Fin m)).image jFn ∧ κ ≤ #S,
              fourierCoeff (restrictOn ((∅ : Finset (Fin m)).image jFn) z F) S ^ 2) = 0 := by
          refine sum_eq_zero fun S hS ↦ ?_
          obtain ⟨_, hST, hκS⟩ := mem_filter.mp hS
          simp only [image_empty, sdiff_empty] at hST
          have := (card_le_card hST).trans hTk
          omega
        simp_rw [hno_S]
        rw [expect_const univ_nonempty]
        positivity
      have h0_om : pOut.toOuterMeasure
          {L : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun L ↦ ?_
        by_cases hp0 : pOut L = 0
        · simp [Set.indicator_apply, hp0]
        · have hmem0 := (hinv f jFn L hp0).2.1
          have hnot : L ∉ {L' : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L', B_idx ∈ GoalSet} :=
            fun h ↦ h ⟨∅, hmem0, hempty_goal⟩
          rw [Set.indicator_of_notMem hnot]
      rw [h0_om]
      simp [hδ.le]
    · have hκk : κ ≤ k := not_lt.mp hκ_gt_k
      let S_sub := {c : Finset (Fin m) // c ⊆ T_idx}
      let GoalSub : Set S_sub := {s | s.1 ∈ GoalSet}
      let cnt (s : S_sub) : ℕ := #s.1 / κ
      set r_br := branchFactor ε
      set N_depth := branchDepth k κ δ
      set δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
      let pickIdx (c : Finset (Fin m)) (Ms : Fin r_br → Finset (Fin m)) : Option (Fin r_br) :=
        (List.finRange r_br).find? fun j ↦ decide (Ms j ⊆ T_idx \ c ∧ #(Ms j) = κ)
      let nextSub (s : S_sub) (Ms : Fin r_br → Finset (Fin m)) : S_sub :=
        match pickIdx s.1 Ms with
        | none => s
        | some j₀ =>
          if hsub : Ms j₀ ⊆ T_idx \ s.1 then
            ⟨s.1 ∪ Ms j₀, union_subset s.2 (hsub.trans sdiff_subset)⟩
          else s
      let canonStep (s : S_sub) : PMF (S_sub × Bool) :=
        if k < #s.1 + κ ∨ #(univ \ s.1) < κ then
          PMF.pure (s, false)
        else
          (Cslib.Probability.PMF.pi fun _ : Fin r_br ↦
            phaseOneSingleSampleWithBad f jFn k κ ε δ s.1).map
            fun ω ↦
              (nextSub s (fun j ↦ (ω j).1),
                decide (∃ j : Fin r_br, (ω j).2 = true))
      have hstop_goal (s : S_sub) (hstop : k < #s.1 + κ ∨ #(univ \ s.1) < κ) :
          s.1 ∈ GoalSet := by
        refine ⟨s.2, ?_⟩
        have hlt_κ : #(T \ s.1.image jFn) < κ := by
          have hsdiff_eq : T \ s.1.image jFn = (T_idx \ s.1).image jFn := by
            rw [← hT_img, image_sdiff T_idx s.1 hinj]
          rw [hsdiff_eq, card_image_of_injective _ hinj]
          rcases hstop with hk_lt | hrem_lt
          · have hadd : #(T_idx \ s.1) + #s.1 = #T_idx := by
              rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset s.2]
            omega
          · exact (card_le_card (sdiff_subset_sdiff (subset_univ T_idx) Subset.rfl)).trans_lt
              hrem_lt
        have h0 (z : ι → Bool) :
            (∑ S with S ⊆ T \ s.1.image jFn ∧ κ ≤ #S,
              fourierCoeff (restrictOn (s.1.image jFn) z F) S ^ 2) = 0 := by
          refine sum_eq_zero fun S hS ↦ ?_
          obtain ⟨_, hST, hκS⟩ := mem_filter.mp hS
          exact absurd ((card_le_card hST).trans_lt hlt_κ) (not_lt.mpr hκS)
        simp_rw [h0]
        rw [expect_const univ_nonempty]
        positivity
      have hdom : ∀ (t : ℕ) (s : S_sub),
          ((evalWithCoord (algPhaseOneTree m k κ ε δ t s.1) f jFn).toOuterMeasure
            {L : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet}).toReal ≤
          ((iterateStep canonStep t s).toOuterMeasure GoalSubᶜ).toReal := by
        intro t; induction t with
        | zero =>
          intro s
          simp only [algPhaseOneTree, evalWithCoord_pure, iterateStep,
            PMF.toOuterMeasure_pure_apply]
          by_cases hsG : s.1 ∈ GoalSet
          · have h1 : ({s.1} : Finset _) ∉
                {L : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet} :=
              fun h ↦ h ⟨s.1, mem_singleton_self _, hsG⟩
            have h2 : s ∉ GoalSubᶜ := fun h ↦ h hsG
            rw [ite_eq_right h1, ite_eq_right h2]
          · have h1 : ({s.1} : Finset _) ∈
                {L : Finset (Finset (Fin m)) | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet} := by simp [hsG]
            have h2 : s ∈ GoalSubᶜ := hsG
            rw [ite_eq_left h1, ite_eq_left h2]
        | succ t ih_dom =>
          intro s
          let NoGoal : Set (Finset (Finset (Fin m))) := {L | ¬∃ B_idx ∈ L, B_idx ∈ GoalSet}
          by_cases hstop : k < #s.1 + κ ∨ #(univ \ s.1) < κ
          · have hs_goal := hstop_goal s hstop
            have h1 : ({s.1} : Finset _) ∉ NoGoal :=
              fun h ↦ h ⟨s.1, mem_singleton_self _, hs_goal⟩
            dsimp [algPhaseOneTree]
            rw [ite_eq_left hstop, evalWithCoord_pure, PMF.toOuterMeasure_pure_apply,
              ite_eq_right h1, ENNReal.toReal_zero]
            exact ENNReal.toReal_nonneg
          · have hstep_fst : (canonStep s).map Prod.fst =
                (Cslib.Probability.PMF.pi fun _ : Fin r_br ↦
                  evalWithCoord (algPhaseOneSingleSample m k κ ε δ s.1) f jFn).map (nextSub s) := by
              dsimp [canonStep]
              rw [ite_eq_right hstop, PMF.map_comp]
              have hcomp : Prod.fst ∘
                  (fun ω : Fin r_br → Finset (Fin m) × Bool ↦
                    (nextSub s (fun j ↦ (ω j).1), decide (∃ j : Fin r_br, (ω j).2 = true))) =
                  nextSub s ∘ (fun ω j ↦ (ω j).1) := rfl
              rw [hcomp, ← PMF.map_comp, pi_map_fst]
              simp_rw [phaseOneSingleSampleWithBad_fst]
            change ((evalWithCoord (algPhaseOneTree m k κ ε δ (t + 1) s.1) f jFn).toOuterMeasure
                NoGoal).toReal ≤
              (((canonStep s).map Prod.fst |>.bind (iterateStep canonStep t)).toOuterMeasure
                GoalSubᶜ).toReal
            rw [hstep_fst, PMF.bind_map]
            dsimp [algPhaseOneTree]
            rw [ite_eq_right hstop]
            simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_replicateFin]
            set pMs := Cslib.Probability.PMF.pi fun _ : Fin r_br ↦
              evalWithCoord (algPhaseOneSingleSample m k κ ε δ s.1) f jFn
            refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
            rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
            refine tsum_le_tsum fun Ms ↦ mul_le_mul_right ?_ (pMs Ms)
            set pL₀ := evalWithCoord (algPhaseOneTree m k κ ε δ t s.1) f jFn
            set pLs := evalWithCoord
              (finMapM fun j : Fin r_br ↦ algPhaseOneTree m k κ ε δ t (s.1 ∪ Ms j)) f jFn
            have hih_enn (s' : S_sub) :
                (evalWithCoord (algPhaseOneTree m k κ ε δ t s'.1) f jFn).toOuterMeasure
                  NoGoal ≤
                (iterateStep canonStep t s').toOuterMeasure GoalSubᶜ := by
              rw [← ENNReal.toReal_le_toReal
                (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
              exact ih_dom s'
            dsimp only [Function.comp_def]
            cases hopt : pickIdx s.1 Ms with
            | none =>
              have hnext : nextSub s Ms = s := by simp only [nextSub, hopt]
              rw [hnext]
              refine le_trans ?_ (hih_enn s)
              rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
              refine tsum_le_tsum fun L₀ ↦ ?_
              by_cases hL₀_ng : L₀ ∈ NoGoal
              · rw [Set.indicator_of_mem hL₀_ng]
                exact mul_le_of_le_one_right zero_le
                  (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
              · rw [Set.indicator_of_notMem hL₀_ng, PMF.toOuterMeasure_map_apply]
                have hempty : (fun Ls : Fin r_br → Finset (Finset (Fin m)) ↦
                    L₀ ∪ univ.biUnion Ls) ⁻¹' NoGoal = ∅ := by
                  ext Ls
                  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                  intro hng
                  apply hL₀_ng
                  exact fun ⟨B, hBL₀, hBG⟩ ↦ hng ⟨B, mem_union_left _ hBL₀, hBG⟩
                rw [hempty, MeasureTheory.measure_empty, mul_zero]
            | some j₀ =>
              have hmem := List.find?_some hopt
              have hsub_j₀ : Ms j₀ ⊆ T_idx \ s.1 := (of_decide_eq_true hmem).1
              let s' : S_sub := ⟨s.1 ∪ Ms j₀, union_subset s.2 (hsub_j₀.trans sdiff_subset)⟩
              have hnext : nextSub s Ms = s' := by
                simp only [nextSub, hopt, hsub_j₀, ↓reduceDIte, s']
              rw [hnext]
              refine le_trans ?_ (hih_enn s')
              have hproj : pLs.map (fun Ls ↦ Ls j₀) =
                  evalWithCoord (algPhaseOneTree m k κ ε δ t s'.1) f jFn :=
                finMapM_map_eval
                  (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn)) _ j₀
              rw [← hproj, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
              have hpt (L₀ : Finset (Finset (Fin m))) :
                  (pLs.map (fun Ls ↦ L₀ ∪ univ.biUnion Ls)).toOuterMeasure NoGoal ≤
                    pLs.toOuterMeasure ((fun Ls ↦ Ls j₀) ⁻¹' NoGoal) := by
                rw [PMF.toOuterMeasure_map_apply]
                refine MeasureTheory.measure_mono fun Ls hng ⟨B, hBLj, hBG⟩ ↦ ?_
                exact hng ⟨B, mem_union_right _ (mem_biUnion.mpr ⟨j₀, mem_univ j₀, hBLj⟩), hBG⟩
              calc (∑' L₀, pL₀ L₀ *
                    (pLs.map (fun Ls ↦ L₀ ∪ univ.biUnion Ls)).toOuterMeasure NoGoal)
                  ≤ ∑' L₀, pL₀ L₀ * pLs.toOuterMeasure ((fun Ls ↦ Ls j₀) ⁻¹' NoGoal) :=
                    tsum_le_tsum fun L₀ ↦ mul_le_mul_right (hpt L₀) (pL₀ L₀)
                _ = pLs.toOuterMeasure ((fun Ls ↦ Ls j₀) ⁻¹' NoGoal) := by
                    rw [ENNReal.tsum_mul_right, pL₀.tsum_coe, one_mul]
      have hnextSub_sub (s : S_sub) (Ms : Fin r_br → Finset (Fin m)) :
          s.1 ⊆ (nextSub s Ms).1 := by
        cases hopt : pickIdx s.1 Ms with
        | none => simp only [nextSub, hopt, Subset.rfl]
        | some j₀ =>
          simp only [nextSub, hopt]
          split_ifs <;> simp
      have hcanon_sub (s : S_sub) (sb : S_sub × Bool) (hnz : canonStep s sb ≠ 0) :
          s.1 ⊆ sb.1.1 := by
        dsimp [canonStep] at hnz
        split_ifs at hnz with hstop
        · rw [PMF.pure_apply] at hnz
          split_ifs at hnz with heq
          · subst heq; exact Subset.rfl
          · exact absurd rfl hnz
        · rw [PMF.map_apply] at hnz
          by_contra hnot
          apply hnz
          refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
          split_ifs with heq
          · exact absurd (heq ▸ hnextSub_sub s (fun j ↦ (ω j).1)) hnot
          · rfl
      have hGoal_mono (s s' : S_sub) (hsG : s ∈ GoalSub)
          (hnz : canonStep s (s', false) ≠ 0) : s' ∈ GoalSub := by
        have hsub := hcanon_sub s (s', false) hnz
        refine ⟨s'.2, ?_⟩
        have hBT' : s'.1.image jFn ⊆ T := by rw [← hT_img]; exact image_subset_image s'.2
        have hBT : s.1.image jFn ⊆ T := by rw [← hT_img]; exact image_subset_image s.2
        rw [expect_restrictOn_fourier_ge_eq F hBT' κ]
        have hsG_R := hsG.2
        rw [expect_restrictOn_fourier_ge_eq F hBT κ] at hsG_R
        refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _).trans hsG_R
        intro R hR
        obtain ⟨_, hRT, hcard⟩ := mem_filter.mp hR
        refine mem_filter.mpr ⟨mem_univ R, hRT, hcard.trans (card_le_card ?_)⟩
        exact sdiff_subset_sdiff Subset.rfl (image_subset_image hsub)
      have hcnt_mono (s s' : S_sub) (hnz : canonStep s (s', false) ≠ 0) :
          cnt s ≤ cnt s' :=
        Nat.div_le_div_right (card_le_card (hcanon_sub s (s', false) hnz))
      have hr_pos : (0 : ℝ) < r_br := by dsimp [r_br, branchFactor]; positivity
      have hN_pos : (0 : ℝ) < N_depth := by dsimp [N_depth, branchDepth]; positivity
      set δ_step := δ / (2 * (N_depth : ℝ))
      have hbad_le (s : S_sub) :
          ((canonStep s).toOuterMeasure {sb | sb.2 = true}).toReal ≤ δ_step := by
        dsimp [canonStep]
        split_ifs with hstop
        · rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp), ENNReal.toReal_zero]
          positivity
        · rw [PMF.toOuterMeasure_map_apply]
          have hpre :
              ((fun ω : Fin r_br → Finset (Fin m) × Bool ↦
                (nextSub s (fun j ↦ (ω j).1), decide (∃ j : Fin r_br, (ω j).2 = true))) ⁻¹'
                {sb : S_sub × Bool | sb.2 = true}) =
              {ω | ∃ j : Fin r_br, ω j ∈ {mb : Finset (Fin m) × Bool | mb.2 = true}} := by
            ext ω; simp
          rw [hpre]
          have hmul := pi_exists_toOuterMeasure_le_mul
            (phaseOneSingleSampleWithBad f jFn k κ ε δ s.1)
            {mb | mb.2 = true} (by positivity)
            (phaseOneSingleSampleWithBad_bad_le f hinj k hκ hε hδ s.1) r_br
          refine hmul.trans_eq ?_
          have hbr_ne : (branchFactor ε : ℝ) ≠ 0 := by dsimp [branchFactor]; positivity
          have hdp_ne : (branchDepth k κ δ : ℝ) ≠ 0 := by dsimp [branchDepth]; positivity
          dsimp [δ_sample, δ_step, r_br, N_depth]
          field_simp
      have hprog (s : S_sub) (hs_notG : s ∉ GoalSub) :
          9 / 10 ≤ ((canonStep s).toOuterMeasure
            {sb : S_sub × Bool | sb.2 = true ∨ sb.1 ∈ GoalSub ∨ cnt s + 1 ≤ cnt sb.1}).toReal := by
        have hstop : ¬(k < #s.1 + κ ∨ #(univ \ s.1) < κ) :=
          fun h ↦ hs_notG (hstop_goal s h)
        have hmass_gt : ε ^ 2 / 4 <
            𝔼 z : ι → Bool,
              ∑ S with S ⊆ T \ s.1.image jFn ∧ κ ≤ #S,
                fourierCoeff (restrictOn (s.1.image jFn) z F) S ^ 2 := by
          by_contra hle
          exact hs_notG ⟨s.2, not_lt.mp hle⟩
        have hBT : s.1.image jFn ⊆ T := by rw [← hT_img]; exact image_subset_image s.2
        have hparseval :
            (𝔼 z : ι → Bool,
              ∑ S with S ⊆ T \ s.1.image jFn ∧ κ ≤ #S,
                fourierCoeff (restrictOn (s.1.image jFn) z F) S ^ 2) ≤ 1 := by
          rw [expect_restrictOn_fourier_ge_eq F hBT κ]
          exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
            (fact_parseval_bool f).le
        have hε2 : ε ≤ 2 := by nlinarith [hε]
        have hmin_ε : min 2 ε = ε := min_eq_right hε2
        set p1 := phaseOneSingleSampleWithBad f jFn k κ ε δ s.1
        let SingleHit : Set (Finset (Fin m) × Bool) :=
          {mb | mb.2 = true ∨ (mb.1 ⊆ T_idx \ s.1 ∧ #mb.1 = κ)}
        have hhit_lb : ε ^ 2 / 40 ≤ (p1.toOuterMeasure SingleHit).toReal :=
          claim_prob_of_sample hκ hκk f hinj hBT hTS hTk hε hmass_gt
        have hcompl1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p1 SingleHit
        have hmiss1 : (p1.toOuterMeasure SingleHitᶜ).toReal ≤ Real.exp (-(ε ^ 2 / 40)) := by
          have h1 : (p1.toOuterMeasure SingleHitᶜ).toReal ≤ 1 - ε ^ 2 / 40 := by linarith
          exact h1.trans (by linarith [Real.add_one_le_exp (-(ε ^ 2 / 40))])
        have hpow := pi_forall_toOuterMeasure_le_pow p1 SingleHitᶜ
          (Real.exp_pos _).le hmiss1 r_br
        have hexp_10 : Real.exp (-(ε ^ 2 / 40)) ^ r_br ≤ 1 / 10 := by
          rw [← Real.exp_nat_mul]
          have hceil : 40 * Real.log 10 / ε ^ 2 ≤ r_br := by
            have hle := Nat.le_ceil (40 * Real.log 10 / (min 2 ε) ^ 2)
            have hr_eq : Nat.ceil (40 * Real.log 10 / (min 2 ε) ^ 2) + 1 = r_br := rfl
            rw [hmin_ε] at hle hr_eq
            rw [← hr_eq]
            push_cast
            linarith
          rw [div_le_iff₀ (by positivity)] at hceil
          rw [show (1 / 10 : ℝ) = Real.exp (-Real.log 10) by
            rw [← Real.log_inv, Real.exp_log (by norm_num)]; norm_num]
          exact Real.exp_le_exp.mpr (by linarith)
        set pPi := Cslib.Probability.PMF.pi fun _ : Fin r_br ↦ p1
        let AnyHit : Set (Fin r_br → Finset (Fin m) × Bool) := {ω | ∃ j, ω j ∈ SingleHit}
        have hAnyHit_c : AnyHitᶜ = {ω | ∀ j, ω j ∈ SingleHitᶜ} := by ext ω; simp [AnyHit]
        have hcompl_pi := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl pPi AnyHit
        rw [hAnyHit_c] at hcompl_pi
        have h9_10 : 9 / 10 ≤ (pPi.toOuterMeasure AnyHit).toReal := by
          have := hpow.trans hexp_10
          linarith
        dsimp [canonStep]
        rw [ite_eq_right hstop, PMF.toOuterMeasure_map_apply]
        refine h9_10.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono fun ω hω ↦ ?_))
        obtain ⟨j₁, hj₁⟩ := hω
        by_cases hbad_any : ∃ j : Fin r_br, (ω j).2 = true
        · exact Or.inl (decide_eq_true hbad_any)
        · have hj₁_good : (ω j₁).1 ⊆ T_idx \ s.1 ∧ #(ω j₁).1 = κ := by
            rcases hj₁ with hb | hg
            · exact absurd ⟨j₁, hb⟩ hbad_any
            · exact hg
          right; right
          cases hopt : pickIdx s.1 (fun j ↦ (ω j).1) with
          | none =>
            exfalso
            have hnone := List.find?_eq_none.mp hopt j₁ (List.mem_finRange j₁)
            exact hnone (decide_eq_true hj₁_good)
          | some j₀ =>
            have hmem := List.find?_some hopt
            obtain ⟨hsub₀, hcard₀⟩ := of_decide_eq_true hmem
            have hnext_val : (nextSub s (fun j ↦ (ω j).1)).1 = s.1 ∪ (ω j₀).1 := by
              simp [nextSub, hopt, hsub₀]
            have hdisj : Disjoint s.1 ((ω j₀).1) :=
              disjoint_left.mpr fun x hxs hxm ↦ (mem_sdiff.mp (hsub₀ hxm)).2 hxs
            dsimp [cnt]
            rw [hnext_val, card_union_of_disjoint hdisj, hcard₀,
              Nat.add_div_right #s.1 hκ]
      have hcap (s : S_sub) (_ : s ∉ GoalSub) : cnt s ≤ k / κ :=
        Nat.div_le_div_right ((card_le_card s.2).trans hT_idx_k)
      let s₀ : S_sub := ⟨∅, empty_subset T_idx⟩
      have hdom₀ := hdom N_depth s₀
      rw [← runChainWithBad_map_fst_eq_iterateStep canonStep N_depth s₀ false,
        PMF.toOuterMeasure_map_apply] at hdom₀
      have hchain := (runChainWithBad_not_goal_le canonStep cnt GoalSub
        (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1) (by positivity)
        hbad_le hGoal_mono hcnt_mono hprog hcap N_depth s₀).2
      have hpre_eq : Prod.fst ⁻¹' GoalSubᶜ = {sb : S_sub × Bool | sb.1 ∉ GoalSub} := rfl
      rw [hpre_eq] at hdom₀
      refine hdom₀.trans (hchain.trans ?_)
      have h1 : (N_depth : ℝ) * δ_step = δ / 2 := by
        dsimp [δ_step]; field_simp
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
      have hN_lb : 3 * ((k / κ : ℕ) : ℝ) + 3 * Real.log (2 / δ) ≤ N_depth := by
        have hceil := Nat.le_ceil (3 * Real.log (2 / δ))
        dsimp [N_depth, branchDepth]
        push_cast
        linarith
      have hexp_le : Real.exp (((k / κ : ℕ) : ℝ) - (N_depth : ℝ) * (9 / 10) / 2) ≤ δ / 2 := by
        rw [show δ / 2 = Real.exp (-Real.log (2 / δ)) by
          rw [← Real.log_inv, show (2 / δ)⁻¹ = δ / 2 by field_simp,
            Real.exp_log (by positivity)]]
        refine Real.exp_le_exp.mpr ?_
        have hkκ_nn : (0 : ℝ) ≤ (k / κ : ℕ) := Nat.cast_nonneg _
        linarith
      linarith

end PhaseOne

end Papers.arxiv_2106_00287
