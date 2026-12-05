module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.NashEquilibrium
public import Papers.arxiv_2105_12431.PlayerOptimization

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-Action Chains and Monotone Upper-Action Structure

Formalization of the first half of Section 4.2 and Appendices A.5 and A.6 of Kordonis, Lagos,
and Papavassilopoulos (`arXiv:2105.12431v1`) under standard Lean axioms:

- Pointwise partial order `actionLe` ($\preceq$) on actions and active-action chain structure
  `isChain_activeActionSet_of_isNashEquilibrium` (equation (15)).
- Maximal chains `IsMaxChainExtreme` in $\tilde{U} = \{u_m, u_M\}^N$, permutation bijection
  `exists_perm_chainOfPerm_eq_of_isMaxChainExtreme`, chain length `card_eq_of_isMaxChainExtreme`
  ($N + 1$), total count `card_maxChainsExtreme` ($N!$), and Nash equilibrium support bound
  `card_activeActionSet_le_of_isNashEquilibrium` (Lemma 1).
- Monotone upper-action sets `upperActionSet` ($\mathbb{I}_k$), fractions `upperFraction`
  ($\rho_k$), threshold index sets `indexGeSet` ($\mathbb{K}_k$), sorting permutation `rhoPerm`,
  canonical actions `canonicalAction` ($\bar{v}^n$, equation (16)), and all four parts of
  Proposition 4: `upperActionSet_subset_or_subset`, `ae_eq_of_upperFraction_eq`,
  `upperActionSet_chain_ae`, `indexGeSet_antitone`, and `canonicalAction_ae_on_layer`.

## Main declarations

- `Papers.arxiv_2105_12431.actionLe`, `Papers.arxiv_2105_12431.activeActionSet`,
  `Papers.arxiv_2105_12431.isChain_activeActionSet_of_isNashEquilibrium`.
- `Papers.arxiv_2105_12431.IsChainExtreme`, `Papers.arxiv_2105_12431.IsMaxChainExtreme`,
  `Papers.arxiv_2105_12431.permAction`, `Papers.arxiv_2105_12431.chainOfPerm`,
  `Papers.arxiv_2105_12431.isMaxChainExtreme_chainOfPerm`,
  `Papers.arxiv_2105_12431.bot_mem_of_isMaxChainExtreme`,
  `Papers.arxiv_2105_12431.top_mem_of_isMaxChainExtreme`,
  `Papers.arxiv_2105_12431.exists_perm_chainOfPerm_eq_of_isMaxChainExtreme`,
  `Papers.arxiv_2105_12431.card_eq_of_isMaxChainExtreme`,
  `Papers.arxiv_2105_12431.maxChainsExtreme`,
  `Papers.arxiv_2105_12431.card_maxChainsExtreme`,
  `Papers.arxiv_2105_12431.card_activeActionSet_le_of_isNashEquilibrium`.
- `Papers.arxiv_2105_12431.IsMonotoneExtremeProfile`,
  `Papers.arxiv_2105_12431.upperActionSet`, `Papers.arxiv_2105_12431.upperFraction`,
  `Papers.arxiv_2105_12431.indexGeSet`, `Papers.arxiv_2105_12431.rhoPerm`,
  `Papers.arxiv_2105_12431.canonicalAction`,
  `Papers.arxiv_2105_12431.upperActionSet_subset_or_subset`,
  `Papers.arxiv_2105_12431.ae_eq_of_upperFraction_eq`,
  `Papers.arxiv_2105_12431.upperActionSet_chain_ae`,
  `Papers.arxiv_2105_12431.indexGeSet_antitone`,
  `Papers.arxiv_2105_12431.canonicalAction_ae_on_layer`.

## Source correspondence

- Section 4.2 and Appendices A.5–A.6 (`dynamicGame_.tex:373-431, 786-829`).
-/

open MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2105_12431

private lemma continuousOn_sum_finset_ro {X ι : Type*} [TopologicalSpace X] {A : Set X}
    {s : Finset ι} {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivWithinAt_sum_finset_ro {ι : Type*} {s : Finset ι}
    {f f' : ι → ℝ → ℝ} {A : Set ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i x) A x) :
    HasDerivWithinAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i x) A x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivWithinAt_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma t_castSucc_le_succ_ro (P : GameParams) (k : Fin P.N) :
    P.t k.castSucc ≤ P.t k.succ := (P.ht_strictMono Fin.castSucc_lt_succ).le

private lemma mem_Icc_zero_T_of_mem_Icc_t (P : GameParams) (k : Fin P.N) {s : ℝ}
    (hs : s ∈ Icc (P.t k.castSucc) (P.t k.succ)) : s ∈ Icc 0 P.T :=
  ⟨le_trans (P.ht0 ▸ P.ht_strictMono.monotone (Fin.zero_le _)) hs.1,
   le_trans hs.2 (P.htN ▸ P.ht_strictMono.monotone (Fin.le_last _))⟩

private lemma stateI_eq_zero_of_I0_eq_zero (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (hI0 : ∀ j : Fin P.M, P.I0 j = 0) :
    ∀ τ ∈ Icc 0 P.T, ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)), stateI P π τ j l = 0 := by
  let S : ℝ → ℝ := fun τ ↦ ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), stateI P π τ j l
  let K : ℝ := (P.M : ℝ) * (2 ^ P.N : ℝ) * P.r
  have hS_step : ∀ (k : Fin P.N), S (P.t k.castSucc) = 0 →
      ∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ), S τ = 0 := fun k hSk τ hτ ↦ by
    have hS_cont : ContinuousOn S (Icc (P.t k.castSucc) (P.t k.succ)) :=
      continuousOn_sum_finset_ro fun j _ ↦ continuousOn_sum_finset_ro fun l _ ↦
        (continuousOn_stateI P π j l).mono fun _ hs ↦ mem_Icc_zero_T_of_mem_Icc_t P k hs
    let f' : Fin P.M → Fin (2 ^ P.N) → ℝ → ℝ := fun j l s ↦
      P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s - P.α j * stateI P π s j l
    let S' : ℝ → ℝ := fun s ↦ ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), f' j l s
    have hS_deriv : ∀ s ∈ Ico (P.t k.castSucc) (P.t k.succ),
        HasDerivWithinAt S (S' s) (Ici s) s := fun s hs ↦
      (hasDerivWithinAt_sum_finset_ro (s := Finset.univ)
        (f := fun j x ↦ ∑ l : Fin (2 ^ P.N), stateI P π x j l)
        (f' := fun j x ↦ ∑ l : Fin (2 ^ P.N), f' j l x) fun j _ ↦
        hasDerivWithinAt_sum_finset_ro (s := Finset.univ)
          (f := fun l x ↦ stateI P π x j l) (f' := f' j) fun l _ ↦
          hasDerivWithinAt_stateI P hπ k j l ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (P.t k.succ), Iio_mem_nhds hs.2, fun _ hu ↦ ⟨le_trans hs.1 hu.2, hu.1.le⟩⟩)
    have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := S) (f' := S') (δ := 0) (K := K)
      (ε := 0) (a := P.t k.castSucc) (b := P.t k.succ) hS_cont
      (fun s hs _r hr ↦ (hS_deriv s hs).liminf_right_slope_le hr) hSk.le (fun s hs ↦ by
        have hs0T := mem_Icc_zero_T_of_mem_Icc_t P k ⟨hs.1, hs.2.le⟩
        have hIf_nn : 0 ≤ instIfDist P π k s := by
          rw [instIfDist_def]; exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg ((mem_distSet_iff.mp hπ).1 j l)
              (stateI_nonneg P hπ hs0T j l)) (extremeVec_pos P l k).le
        have hIf_le : instIfDist P π k s ≤ S s := by
          rw [instIfDist_def]; refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          have h1 := mul_le_of_le_one_left (stateI_nonneg P hπ hs0T j l)
            (apply_le_one_of_mem_distSet hπ j l)
          have h2 := mul_le_of_le_one_right (mul_nonneg ((mem_distSet_iff.mp hπ).1 j l)
            (stateI_nonneg P hπ hs0T j l)) (extremeVec_le_one P l k); linarith
        calc S' s ≤ ∑ _j : Fin P.M, ∑ _l : Fin (2 ^ P.N), P.r * S s :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ by
                dsimp only [f']
                have ha_nn := mul_nonneg (P.hα_pos j).le (stateI_nonneg P hπ hs0T j l)
                have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (extremeVec_le_one P l k) P.hr.le)
                  (stateS_le_one P hπ hs0T j l) (stateS_nonneg P hπ hs0T j l)
                  (mul_nonneg P.hr.le zero_le_one)
                have hprod2 := mul_le_mul (by linarith : P.r * extremeVec P l k *
                  stateS P π s j l ≤ P.r) hIf_le hIf_nn P.hr.le; linarith
          _ = K * S s + 0 := by dsimp [K]; simp; ring) τ hτ
    simp only [gronwallBound, zero_mul, zero_add, zero_div, ite_self] at hgron
    linarith [show 0 ≤ S τ from Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      stateI_nonneg P hπ (mem_Icc_zero_T_of_mem_Icc_t P k hτ) j l]
  have hgrid : ∀ (n : ℕ) (hn : n ≤ P.N), S (P.t ⟨n, Nat.lt_succ_of_le hn⟩) = 0 := fun n ↦ by
    induction n with
    | zero => intro hn; dsimp only [S]
              rw [(Fin.ext rfl : (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (P.N + 1)) = 0), P.ht0]
              simp [hI0]
    | succ n ih =>
        intro hn; let kn : Fin P.N := ⟨n, hn⟩
        rw [(Fin.ext rfl : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (P.N + 1)) = kn.succ)]
        exact hS_step kn (ih (Nat.le_of_succ_le hn)) (P.t kn.succ)
          ⟨t_castSucc_le_succ_ro P kn, le_rfl⟩
  intro τ hτ j l
  have hS0 : S τ = 0 := by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · rw [← P.htN]; exact hgrid P.N le_rfl
    · obtain ⟨k, hk1, hk2⟩ := P.exists_mem_Ico_t ⟨hτ.1, hlt⟩
      exact hS_step k (hgrid k.val k.isLt.le) τ ⟨hk1, hk2.le⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    Finset.sum_nonneg fun l' _ ↦ stateI_nonneg P hπ hτ j' l').mp hS0
  exact ((Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
    stateI_nonneg P hπ hτ j l').mp (hall j (Finset.mem_univ j))) l (Finset.mem_univ l)

private lemma IfStepDist_eq_zero_of_I0_eq_zero (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (hI0 : ∀ j : Fin P.M, P.I0 j = 0) (k : Fin P.N) : IfStepDist P π k = 0 := by
  rw [IfStepDist_eq_integral P hπ k,
    intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le (t_castSucc_le_succ_ro P k)] at hτ
  simp [instIfDist_def,
    stateI_eq_zero_of_I0_eq_zero P hπ hI0 τ (mem_Icc_zero_T_of_mem_Icc_t P k hτ)]

public section

/-- Optimal auxiliary cost at extreme index `l` implies `IsMinOn` for `auxCost` on `ActionSpace P`
when `IfStepDist P π k > 0`. -/
lemma isMinOn_auxCost_of_costVec_eq_minTypeCost_pos (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hIf : ∀ k, 0 < IfStepDist P π k)
    {j : Fin P.M} {l : Fin (2 ^ P.N)} (hopt : costVec P π (j, l) = minTypeCost P π j) :
    IsMinOn (auxCost P.r (P.bParam j) (ubarStepDist P π) (IfStepDist P π))
      (ActionSpace P) (extremeVec P l) := by
  have hcont : ContinuousOn (auxCost P.r (P.bParam j) (ubarStepDist P π) (IfStepDist P π))
      (ActionSpace P) := by
    rw [(funext (auxCost_def _ _ _ _) : auxCost P.r (P.bParam j) (ubarStepDist P π)
      (IfStepDist P π) = fun u ↦ -P.bParam j * Real.exp (-P.r * ∑ k, u k * IfStepDist P π k) -
        ∑ k, u k * ubarStepDist P π k)]
    have hsum_c : ∀ c : Fin P.N → ℝ, ContinuousOn (fun u : Fin P.N → ℝ ↦ ∑ k, u k * c k)
        (ActionSpace P) := fun c ↦ continuousOn_sum_finset_ro fun k _ ↦
      (continuous_apply k).continuousOn.mul continuousOn_const
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hsum_c _)))).sub (hsum_c _)
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_actionSpace P).exists_isMinOn (nonempty_actionSpace P) hcont
  have huStar_ext := mem_extremeActionSpace_of_isMinOn_auxCost P (P.bParam_pos j)
    (ubarStepDist P π) hIf huStar_mem huStar_min
  rw [← range_extremeVec P] at huStar_ext; obtain ⟨lStar, rfl⟩ := huStar_ext
  intro v hv
  have hle : auxCost P.r (P.bParam j) (ubarStepDist P π) (IfStepDist P π) (extremeVec P l) ≤
      auxCost P.r (P.bParam j) (ubarStepDist P π) (IfStepDist P π) (extremeVec P lStar) := by
    rw [← costVec_apply, ← costVec_apply, hopt]; exact minTypeCost_le P π j lStar
  exact le_trans hle (huStar_min hv)

/-- When all initial infected masses vanish, any optimal extreme action equals `u_M`. -/
lemma extremeVec_eq_u_M_of_I0_eq_zero (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (hI0 : ∀ j : Fin P.M, P.I0 j = 0) {j : Fin P.M} {l : Fin (2 ^ P.N)}
    (hopt : costVec P π (j, l) = minTypeCost P π j) : extremeVec P l = fun _ ↦ P.u_M := by
  have huM_ext : (fun _ : Fin P.N ↦ P.u_M) ∈ ExtremeActionSpace P := fun _ ↦ Or.inr rfl
  rw [← range_extremeVec P] at huM_ext; obtain ⟨lM, hlM⟩ := huM_ext
  have hle : costVec P π (j, l) ≤ costVec P π (j, lM) := hopt ▸ minTypeCost_le P π j lM
  simp only [costVec_apply, auxCost_def, IfStepDist_eq_zero_of_I0_eq_zero P hπ hI0,
    mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one, hlM] at hle
  have hsum_nn : ∀ k ∈ Finset.univ, 0 ≤ (P.u_M - extremeVec P l k) * ubarStepDist P π k :=
    fun k _ ↦ mul_nonneg (sub_nonneg.mpr (extremeVec_le_u_M P l k)) (ubarStepDist_pos P hπ k).le
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp (le_antisymm
    (by simp only [sub_mul, Finset.sum_sub_distrib]; linarith) (Finset.sum_nonneg hsum_nn))
  ext k; rcases mul_eq_zero.mp (hall k (Finset.mem_univ k)) with h0 | hu0
  exacts [by linarith, absurd hu0 (ubarStepDist_pos P hπ k).ne']

/-! ### 1. Pointwise Partial Order and Active Action Chain (`\eqref{V_def}`) -/

/-- Pointwise partial order $u \preceq v \iff \forall k,\ u_k \le v_k$
(`\label{ReductionSubsec}`). -/
def actionLe {N : ℕ} (u v : Fin N → ℝ) : Prop := ∀ k : Fin N, u k ≤ v k
lemma actionLe_def {N : ℕ} (u v : Fin N → ℝ) :
    actionLe u v = ∀ k : Fin N, u k ≤ v k := by delta actionLe; rfl
@[simp] lemma actionLe_iff {N : ℕ} {u v : Fin N → ℝ} :
    actionLe u v ↔ ∀ k : Fin N, u k ≤ v k := by delta actionLe; rfl
lemma actionLe_refl {N : ℕ} (u : Fin N → ℝ) : actionLe u u := fun _ ↦ le_rfl
lemma actionLe_trans {N : ℕ} {u v w : Fin N → ℝ}
    (huv : actionLe u v) (hvw : actionLe v w) : actionLe u w := fun k ↦ le_trans (huv k) (hvw k)
lemma actionLe_antisymm {N : ℕ} {u v : Fin N → ℝ} (huv : actionLe u v) (hvu : actionLe v u) :
    u = v := funext fun k ↦ le_antisymm (huv k) (hvu k)

/-- Set $\mathcal{V} = \{v^l \in \tilde{U} : \exists j,\ \pi_{(j, l)} > 0\}$ (`\eqref{V_def}`). -/
noncomputable def activeActionSet (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) : Finset (Fin P.N → ℝ) := by
  classical
  exact (Finset.univ.filter fun l : Fin (2 ^ P.N) ↦ ∃ j : Fin P.M, 0 < π (j, l)).image
    (extremeVec P)

@[simp] lemma mem_activeActionSet_iff {P : GameParams}
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} {u : Fin P.N → ℝ} :
    u ∈ activeActionSet P π ↔
      ∃ l : Fin (2 ^ P.N), (∃ j : Fin P.M, 0 < π (j, l)) ∧ extremeVec P l = u := by
  classical
  simp [activeActionSet]

lemma activeActionSet_subset_extremeActionSpace (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    ∀ u ∈ activeActionSet P π, u ∈ ExtremeActionSpace P := fun _ hu ↦ by
  obtain ⟨l, _, rfl⟩ := mem_activeActionSet_iff.mp hu; exact extremeVec_mem_extremeActionSpace P l

/-- At any Nash equilibrium $\pi$, $\mathcal{V}$ is a chain under `actionLe`
(`\label{ReductionSubsec}`). -/
theorem isChain_activeActionSet_of_isNashEquilibrium (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hNE : IsNashEquilibrium P π) :
    IsChain actionLe (activeActionSet P π : Set (Fin P.N → ℝ)) := by
  intro u₁ hu₁ u₂ hu₂ _; rw [Finset.mem_coe, mem_activeActionSet_iff] at hu₁ hu₂
  obtain ⟨l₁, ⟨j₁, hj₁⟩, rfl⟩ := hu₁; obtain ⟨l₂, ⟨j₂, hj₂⟩, rfl⟩ := hu₂
  obtain ⟨hπ, hopt⟩ := isNashEquilibrium_iff.mp hNE
  have hopt₁ := hopt j₁ l₁ hj₁; have hopt₂ := hopt j₂ l₂ hj₂
  by_cases hI0 : ∃ j₀ : Fin P.M, 0 < P.I0 j₀
  · have hIf := IfStepDist_pos P hπ hI0
    have hm₁ := isMinOn_auxCost_of_costVec_eq_minTypeCost_pos P hIf hopt₁
    have hm₂ := isMinOn_auxCost_of_costVec_eq_minTypeCost_pos P hIf hopt₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact Or.inr (optimal_action_antitone_in_b P (P.bParam_pos j₁) (P.bParam_strictMono hlt)
        (ubarStepDist P π) hIf (extremeVec_mem_actionSpace P l₁) hm₁
        (extremeVec_mem_actionSpace P l₂) hm₂)
    · exact optimal_action_comparable_of_eq_b P (P.bParam_pos j₁) (ubarStepDist P π) hIf
        (extremeVec_mem_actionSpace P l₂) hm₂ (extremeVec_mem_actionSpace P l₁) hm₁
    · exact Or.inl (optimal_action_antitone_in_b P (P.bParam_pos j₂) (P.bParam_strictMono hgt)
        (ubarStepDist P π) hIf (extremeVec_mem_actionSpace P l₂) hm₂
        (extremeVec_mem_actionSpace P l₁) hm₁)
  · push Not at hI0
    have hall0 : ∀ j : Fin P.M, P.I0 j = 0 := fun j ↦ le_antisymm (hI0 j) (P.hI0_nonneg j)
    rw [extremeVec_eq_u_M_of_I0_eq_zero P hπ hall0 hopt₁,
      extremeVec_eq_u_M_of_I0_eq_zero P hπ hall0 hopt₂]; exact Or.inl (actionLe_refl _)

/-! ### 2. Maximal Chains in $\tilde{U}$ and Active Action Bound (`\label{ChainLem}`) -/

/-- Predicate asserting that `C` is a chain of extreme actions in $\tilde{U}$ under `actionLe`. -/
def IsChainExtreme (P : GameParams) (C : Finset (Fin P.N → ℝ)) : Prop :=
  (∀ u ∈ C, u ∈ ExtremeActionSpace P) ∧ IsChain actionLe (C : Set (Fin P.N → ℝ))
@[simp] lemma isChainExtreme_iff {P : GameParams} {C : Finset (Fin P.N → ℝ)} :
    IsChainExtreme P C ↔
      (∀ u ∈ C, u ∈ ExtremeActionSpace P) ∧ IsChain actionLe (C : Set (Fin P.N → ℝ)) := by
  delta IsChainExtreme; rfl

/-- Predicate asserting that `C` is a maximal chain in $\tilde{U}$ (`\label{ChainLem}`). -/
def IsMaxChainExtreme (P : GameParams) (C : Finset (Fin P.N → ℝ)) : Prop :=
  IsChainExtreme P C ∧ ∀ C' : Finset (Fin P.N → ℝ), IsChainExtreme P C' → C ⊆ C' → C' = C
@[simp] lemma isMaxChainExtreme_iff {P : GameParams} {C : Finset (Fin P.N → ℝ)} :
    IsMaxChainExtreme P C ↔ IsChainExtreme P C ∧
      ∀ C' : Finset (Fin P.N → ℝ), IsChainExtreme P C' → C ⊆ C' → C' = C := by
  delta IsMaxChainExtreme; rfl

/-- Action at step `r : Fin (P.N + 1)` along the maximal chain generated by $\sigma \in S_N$. -/
def permAction (P : GameParams) (σ : Equiv.Perm (Fin P.N))
    (r : Fin (P.N + 1)) (k : Fin P.N) : ℝ :=
  if (σ.symm k).val < r.val then P.u_M else P.u_m
@[simp] lemma permAction_zero (P : GameParams) (σ : Equiv.Perm (Fin P.N)) :
    permAction P σ 0 = fun _ ↦ P.u_m := by ext k; simp [permAction]
@[simp] lemma permAction_last (P : GameParams) (σ : Equiv.Perm (Fin P.N)) :
    permAction P σ (Fin.last P.N) = fun _ ↦ P.u_M := by ext k; simp [permAction]
lemma permAction_mem_extremeActionSpace (P : GameParams) (σ : Equiv.Perm (Fin P.N))
    (r : Fin (P.N + 1)) : permAction P σ r ∈ ExtremeActionSpace P := fun k ↦ by
  dsimp [permAction]; split_ifs <;> simp
lemma actionLe_permAction (P : GameParams) (σ : Equiv.Perm (Fin P.N))
    {r₁ r₂ : Fin (P.N + 1)} (hr : r₁ ≤ r₂) :
    actionLe (permAction P σ r₁) (permAction P σ r₂) := fun k ↦ by
  dsimp [permAction]; split_ifs with h1 h2 h2
  exacts [le_rfl, absurd (lt_of_lt_of_le h1 hr) h2, P.hu_lt.le, le_rfl]

private noncomputable def highCount (P : GameParams) (u : Fin P.N → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin P.N ↦ u k = P.u_M).card

private lemma highCount_lt_succ (P : GameParams) (u : Fin P.N → ℝ) :
    highCount P u ∈ Finset.range (P.N + 1) := by
  classical
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp)))

private lemma highSet_subset_of_actionLe (P : GameParams) {u v : Fin P.N → ℝ}
    [DecidablePred fun k : Fin P.N ↦ u k = P.u_M]
    [DecidablePred fun k : Fin P.N ↦ v k = P.u_M]
    (hv : v ∈ ExtremeActionSpace P) (huv : actionLe u v) :
    (Finset.univ.filter fun k : Fin P.N ↦ u k = P.u_M) ⊆
      Finset.univ.filter fun k : Fin P.N ↦ v k = P.u_M := fun k hk ↦ by
  rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ k, ?_⟩
  rcases hv k with hvm | hvM; exacts [by linarith [hk.2, huv k, P.hu_lt], hvM]

private lemma highCount_le_of_actionLe (P : GameParams) {u v : Fin P.N → ℝ}
    (hv : v ∈ ExtremeActionSpace P) (huv : actionLe u v) : highCount P u ≤ highCount P v := by
  classical
  exact Finset.card_le_card (highSet_subset_of_actionLe P hv huv)

private lemma eq_of_actionLe_of_highCount_eq (P : GameParams) {u v : Fin P.N → ℝ}
    (hu : u ∈ ExtremeActionSpace P) (hv : v ∈ ExtremeActionSpace P)
    (huv : actionLe u v) (hcard : highCount P u = highCount P v) : u = v := by
  classical
  have heqSet := Finset.eq_of_subset_of_card_le (highSet_subset_of_actionLe P hv huv) hcard.symm.le
  ext k; have hk_iff : u k = P.u_M ↔ v k = P.u_M := by
    simpa [Finset.mem_filter] using Finset.ext_iff.mp heqSet k
  rcases hu k with hum | huM
  · have hnv : v k ≠ P.u_M := fun h ↦ absurd (hk_iff.mpr h) (by linarith [P.hu_lt])
    rcases hv k with hvm | hvM; exacts [hum.trans hvm.symm, absurd hvM hnv]
  · rw [huM, hk_iff.mp huM]

private lemma card_chainExtreme_le (P : GameParams) {C : Finset (Fin P.N → ℝ)}
    (hC : IsChainExtreme P C) : C.card ≤ P.N + 1 := by
  classical
  have hinj : Set.InjOn (highCount P) (C : Set (Fin P.N → ℝ)) := fun u hu v hv hcard ↦ by
    rcases eq_or_ne u v with rfl | hne; · rfl
    rcases hC.2 hu hv hne with huv | hvu
    · exact eq_of_actionLe_of_highCount_eq P (hC.1 u hu) (hC.1 v hv) huv hcard
    · exact (eq_of_actionLe_of_highCount_eq P (hC.1 v hv) (hC.1 u hu) hvu hcard.symm).symm
  calc C.card = (C.image (highCount P)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (P.N + 1)).card := Finset.card_le_card fun n hn ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hn; exact highCount_lt_succ P u
    _ = P.N + 1 := Finset.card_range _

private lemma highCount_permAction (P : GameParams) (σ : Equiv.Perm (Fin P.N))
    (r : Fin (P.N + 1)) : highCount P (permAction P σ r) = r.val := by
  classical
  have hfilter : (Finset.univ.filter fun k : Fin P.N ↦ permAction P σ r k = P.u_M) =
      (Finset.univ.filter fun m : Fin P.N ↦ m.val < r.val).image σ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
    · intro hk; dsimp only [permAction] at hk; split_ifs at hk with hlt
      exacts [⟨σ.symm k, hlt, σ.apply_symm_apply k⟩, by linarith [P.hu_lt]]
    · rintro ⟨m, hm, rfl⟩; simp [permAction, hm]
  have himg : ((Finset.univ.filter fun m : Fin P.N ↦ m.val < r.val).image Fin.val) =
      Finset.range r.val := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm,
      fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx (Nat.lt_succ_iff.mp r.isLt)⟩, hx, rfl⟩⟩
  dsimp only [highCount]; rw [hfilter, Finset.card_image_of_injective _ σ.injective,
    ← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Maximal chain in $\tilde{U}$ induced by a permutation $\sigma \in S_N$. -/
noncomputable def chainOfPerm (P : GameParams) (σ : Equiv.Perm (Fin P.N)) :
    Finset (Fin P.N → ℝ) := by
  classical
  exact Finset.univ.image (permAction P σ)

lemma card_chainOfPerm (P : GameParams) (σ : Equiv.Perm (Fin P.N)) :
    (chainOfPerm P σ).card = P.N + 1 := by
  classical
  have hinj : Function.Injective (permAction P σ) := fun r₁ r₂ h ↦ Fin.ext <| by
    have hc := congrArg (highCount P) h; rwa [highCount_permAction, highCount_permAction] at hc
  dsimp only [chainOfPerm]; rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Every `chainOfPerm P σ` is a maximal chain in $\tilde{U}$. -/
theorem isMaxChainExtreme_chainOfPerm (P : GameParams) (σ : Equiv.Perm (Fin P.N)) :
    IsMaxChainExtreme P (chainOfPerm P σ) := by
  classical
  refine ⟨⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ _ ↦ ?_⟩, fun C' hC' hsub ↦ ?_⟩
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact permAction_mem_extremeActionSpace P σ r
  · rw [Finset.mem_coe] at hu₁ hu₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu₁; obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    rcases le_total r₁ r₂ with h12 | h21
    exacts [Or.inl (actionLe_permAction P σ h12), Or.inr (actionLe_permAction P σ h21)]
  · refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_chainOfPerm]; exact card_chainExtreme_le P hC'

private lemma injective_chainOfPerm (P : GameParams) : Function.Injective (chainOfPerm P) := by
  classical
  intro σ₁ σ₂ heq
  have hstep : ∀ r : Fin (P.N + 1), permAction P σ₁ r = permAction P σ₂ r := fun r ↦ by
    have hmem : permAction P σ₁ r ∈ chainOfPerm P σ₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hmem
    have hcard : r'.val = r.val := by
      have hc := congrArg (highCount P) hr'
      rwa [highCount_permAction, highCount_permAction] at hc
    exact (Fin.ext hcard ▸ hr').symm
  ext m
  have h1 := congr_fun (hstep m.succ) (σ₁ m); have h2 := congr_fun (hstep m.castSucc) (σ₁ m)
  simp only [permAction, Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc,
    lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false, ↓reduceIte] at h1 h2
  split_ifs at h1 h2 with hlt1 hlt2
  exacts [by linarith [P.hu_lt], congrArg Fin.val (σ₂.symm_apply_eq.mp (Fin.ext (by omega))),
    by omega, by linarith [P.hu_lt]]

private lemma mem_of_isMaxChainExtreme_of_forall_comp (P : GameParams) {C : Finset (Fin P.N → ℝ)}
    (hC : IsMaxChainExtreme P C) {w : Fin P.N → ℝ} (hw : w ∈ ExtremeActionSpace P)
    (hcomp : ∀ u ∈ C, actionLe w u ∨ actionLe u w) : w ∈ C := by
  classical
  have hins : IsChainExtreme P (insert w C) := ⟨fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hzC; exacts [hw, hC.1.1 z hzC],
    fun z₁ hz₁ z₂ hz₂ hne ↦ by
      rw [Finset.coe_insert, Set.mem_insert_iff] at hz₁ hz₂
      rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with rfl | hz₂
      exacts [absurd rfl hne, hcomp z₂ hz₂, (hcomp z₁ hz₁).symm, hC.1.2 hz₁ hz₂ hne]⟩
  rw [← hC.2 _ hins (Finset.subset_insert w C)]; exact Finset.mem_insert_self w C

theorem bot_mem_of_isMaxChainExtreme (P : GameParams) {C : Finset (Fin P.N → ℝ)}
    (hC : IsMaxChainExtreme P C) : (fun _ : Fin P.N ↦ P.u_m) ∈ C :=
  mem_of_isMaxChainExtreme_of_forall_comp P hC (fun _ ↦ Or.inl rfl) fun u hu ↦
    Or.inl fun k ↦ (extremeActionSpace_subset_actionSpace P (hC.1.1 u hu) k).1

theorem top_mem_of_isMaxChainExtreme (P : GameParams) {C : Finset (Fin P.N → ℝ)}
    (hC : IsMaxChainExtreme P C) : (fun _ : Fin P.N ↦ P.u_M) ∈ C :=
  mem_of_isMaxChainExtreme_of_forall_comp P hC (fun _ ↦ Or.inr rfl) fun u hu ↦
    Or.inr fun k ↦ (extremeActionSpace_subset_actionSpace P (hC.1.1 u hu) k).2

private lemma exists_flip_of_highCount_lt (P : GameParams) {u v : Fin P.N → ℝ}
    (hu : u ∈ ExtremeActionSpace P) (hv : v ∈ ExtremeActionSpace P)
    (hlt : highCount P u < highCount P v) : ∃ k : Fin P.N, u k = P.u_m ∧ v k = P.u_M := by
  by_contra hno; push Not at hno
  have hvu : actionLe v u := fun k ↦ by
    rcases hu k with hum | huM
    · rcases hv k with hvm | hvM; exacts [(hvm.trans hum.symm).le, absurd hvM (hno k hum)]
    · rw [huM]; exact (extremeActionSpace_subset_actionSpace P hv k).2
  have := highCount_le_of_actionLe P hu hvu; omega

/-- Every maximal chain in $\tilde{U}$ equals `chainOfPerm P σ` for some $\sigma \in S_N$
(`\label{ProofChainLem}`). -/
theorem exists_perm_chainOfPerm_eq_of_isMaxChainExtreme (P : GameParams)
    {C : Finset (Fin P.N → ℝ)} (hC : IsMaxChainExtreme P C) :
    ∃ σ : Equiv.Perm (Fin P.N), chainOfPerm P σ = C := by
  classical
  have hle_of_hcard : ∀ {x y : Fin P.N → ℝ}, x ∈ C → y ∈ C →
      highCount P x ≤ highCount P y → actionLe x y := fun {x y} hx hy hc ↦ by
    rcases eq_or_ne x y with rfl | hne; · exact actionLe_refl _
    rcases hC.1.2 hx hy hne with h1 | h2
    · exact h1
    · rw [eq_of_actionLe_of_highCount_eq P (hC.1.1 _ hy) (hC.1.1 _ hx) h2
        (le_antisymm (highCount_le_of_actionLe P (hC.1.1 _ hx) h2) hc)]
      exact actionLe_refl _
  have hsurj : ∀ d : ℕ, d ≤ P.N → ∃ u ∈ C, highCount P u = d := by
    intro d; induction d with
    | zero => intro _; exact ⟨fun _ ↦ P.u_m, bot_mem_of_isMaxChainExtreme P hC,
        by simp [highCount, P.hu_lt.ne]⟩
    | succ d ih =>
        intro hd; obtain ⟨u, huC, hdu⟩ := ih (Nat.le_of_succ_le hd)
        let upper := C.filter fun v ↦ d < highCount P v
        have hupper_ne : upper.Nonempty := ⟨fun _ ↦ P.u_M, Finset.mem_filter.mpr
          ⟨top_mem_of_isMaxChainExtreme P hC, by
            have htop : highCount P (fun _ : Fin P.N ↦ P.u_M) = P.N := by simp [highCount]
            omega⟩⟩
        obtain ⟨v, hv_up, hv_min⟩ := upper.exists_min_image (highCount P) hupper_ne
        obtain ⟨hvC, hdv⟩ := Finset.mem_filter.mp hv_up
        by_cases hvd1 : highCount P v = d + 1; · exact ⟨v, hvC, hvd1⟩
        exfalso; obtain ⟨k₀, huk₀, hvk₀⟩ :=
          exists_flip_of_highCount_lt P (hC.1.1 u huC) (hC.1.1 v hvC) (by omega)
        let w := Function.update u k₀ P.u_M
        have hw_ext : w ∈ ExtremeActionSpace P := fun k ↦ by
          by_cases hk : k = k₀
          exacts [by subst hk; simp [w],
            by simp only [w, Function.update_of_ne hk]; exact hC.1.1 u huC k]
        have huw : actionLe u w := fun k ↦ by
          by_cases hk : k = k₀
          exacts [by subst hk; simp [w, huk₀, P.hu_lt.le], by simp [w, Function.update_of_ne hk]]
        have hwv : actionLe w v := fun k ↦ by
          by_cases hk : k = k₀
          exacts [by subst hk; simp [w, hvk₀],
            by simp only [w, Function.update_of_ne hk]; exact hle_of_hcard huC hvC (by omega) k]
        have hwC : w ∈ C := mem_of_isMaxChainExtreme_of_forall_comp P hC hw_ext fun z hzC ↦ by
          by_cases hzu : highCount P z ≤ d
          · exact Or.inr (actionLe_trans (hle_of_hcard hzC huC (by omega)) huw)
          · exact Or.inl (actionLe_trans hwv
              (hle_of_hcard hvC hzC (hv_min z (Finset.mem_filter.mpr ⟨hzC, by omega⟩))))
        have hhw : highCount P w = d + 1 := by
          have hfilt : (Finset.univ.filter fun k : Fin P.N ↦ w k = P.u_M) =
              insert k₀ (Finset.univ.filter fun k : Fin P.N ↦ u k = P.u_M) := by
            ext k; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hk : k = k₀; exacts [by subst hk; simp, by simp [hk]]
          dsimp only [highCount] at hdu ⊢
          rw [hfilt, Finset.card_insert_of_notMem, hdu]; simp [Finset.mem_filter, huk₀, P.hu_lt.ne]
        have := hv_min w (Finset.mem_filter.mpr ⟨hwC, by omega⟩); omega
  choose uSeq huSeqC huSeqCard using
    fun r : Fin (P.N + 1) ↦ hsurj r.val (Nat.lt_succ_iff.mp r.isLt)
  have huSeq_mono : ∀ r₁ r₂ : Fin (P.N + 1), r₁ ≤ r₂ → actionLe (uSeq r₁) (uSeq r₂) :=
    fun r₁ r₂ hr ↦ hle_of_hcard (huSeqC r₁) (huSeqC r₂) (by rw [huSeqCard, huSeqCard]; exact hr)
  choose f hf_m hf_M using fun m : Fin P.N ↦ exists_flip_of_highCount_lt P
    (hC.1.1 _ (huSeqC m.castSucc)) (hC.1.1 _ (huSeqC m.succ))
    (by rw [huSeqCard, huSeqCard]; simp)
  have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hact := huSeq_mono m₁.succ m₂.castSucc (Nat.succ_le_of_lt hlt) (f m₁)
      rw [hf_M m₁, heq, hf_m m₂] at hact; linarith [P.hu_lt]
    · rfl
    · have hact := huSeq_mono m₂.succ m₁.castSucc (Nat.succ_le_of_lt hgt) (f m₂)
      rw [hf_M m₂, ← heq, hf_m m₁] at hact; linarith [P.hu_lt]
  let σ : Equiv.Perm (Fin P.N) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hu_eq_perm : ∀ r : Fin (P.N + 1), uSeq r = permAction P σ r := fun r ↦ by
    refine (eq_of_actionLe_of_highCount_eq P (permAction_mem_extremeActionSpace P σ r)
      (hC.1.1 (uSeq r) (huSeqC r)) ?_ (by rw [huSeqCard, highCount_permAction])).symm
    intro k; dsimp [permAction]; split_ifs with hlt
    · let m : Fin P.N := σ.symm k
      have hm_eq : f m = k := (Equiv.ofBijective_apply f _ m).symm.trans (σ.apply_symm_apply k)
      have hact : uSeq m.succ (f m) ≤ uSeq r (f m) :=
        hm_eq.symm ▸ huSeq_mono m.succ r (Nat.succ_le_of_lt hlt) k
      rwa [hf_M m, hm_eq] at hact
    · exact (extremeActionSpace_subset_actionSpace P (hC.1.1 (uSeq r) (huSeqC r)) k).1
  refine ⟨σ, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; rw [← hu_eq_perm r]; exact huSeqC r
  · rw [card_chainOfPerm]; exact card_chainExtreme_le P hC.1

/-- Every maximal chain `C` in $\tilde{U}$ has cardinality $N + 1$ (`\label{ChainLem}`). -/
theorem card_eq_of_isMaxChainExtreme (P : GameParams) {C : Finset (Fin P.N → ℝ)}
    (hC : IsMaxChainExtreme P C) : C.card = P.N + 1 := by
  obtain ⟨σ, rfl⟩ := exists_perm_chainOfPerm_eq_of_isMaxChainExtreme P hC
  exact card_chainOfPerm P σ

/-- Finite set of all maximal chains in $\tilde{U}$ under `actionLe`. -/
noncomputable def maxChainsExtreme (P : GameParams) : Finset (Finset (Fin P.N → ℝ)) := by
  classical
  exact Finset.univ.image (chainOfPerm P)

@[simp] lemma mem_maxChainsExtreme_iff {P : GameParams} {C : Finset (Fin P.N → ℝ)} :
    C ∈ maxChainsExtreme P ↔ IsMaxChainExtreme P C := by
  classical
  simp only [maxChainsExtreme, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨σ, rfl⟩; exact isMaxChainExtreme_chainOfPerm P σ,
    exists_perm_chainOfPerm_eq_of_isMaxChainExtreme P⟩

/-- There are exactly $N!$ maximal chains in $\tilde{U}$ (`\label{ChainLem}`). -/
theorem card_maxChainsExtreme (P : GameParams) :
    (maxChainsExtreme P).card = Nat.factorial P.N := by
  dsimp only [maxChainsExtreme]
  rw [Finset.card_image_of_injective _ (injective_chainOfPerm P), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- At any Nash equilibrium $\pi$, at most $N + 1$ distinct extreme actions are played
(`\label{ChainLem}`). -/
theorem card_activeActionSet_le_of_isNashEquilibrium (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hNE : IsNashEquilibrium P π) :
    (activeActionSet P π).card ≤ P.N + 1 :=
  card_chainExtreme_le P
    ⟨activeActionSet_subset_extremeActionSpace P π,
     isChain_activeActionSet_of_isNashEquilibrium P hNE⟩

/-! ### 3. Monotone Upper-Action Structure (`\label{Monot_rho}`) -/

/-- Measurable bang-bang population profile on $[0, 1)$ satisfying Proposition 2 across $b^i$. -/
def IsMonotoneExtremeProfile (P : GameParams) (u : ℝ → Fin P.N → ℝ) : Prop :=
  (∀ i ∈ Ico (0 : ℝ) 1, u i ∈ ExtremeActionSpace P) ∧
  (∀ k : Fin P.N, Measurable (fun i ↦ u i k)) ∧
  (∀ i₁ ∈ Ico (0 : ℝ) 1, ∀ i₂ ∈ Ico (0 : ℝ) 1,
    (P.bParam (P.typeOf i₁) < P.bParam (P.typeOf i₂) → ∀ k : Fin P.N, u i₂ k ≤ u i₁ k) ∧
    (P.bParam (P.typeOf i₁) = P.bParam (P.typeOf i₂) →
      (∀ k : Fin P.N, u i₂ k ≤ u i₁ k) ∨ (∀ k : Fin P.N, u i₁ k ≤ u i₂ k)))

@[simp] lemma isMonotoneExtremeProfile_iff {P : GameParams} {u : ℝ → Fin P.N → ℝ} :
    IsMonotoneExtremeProfile P u ↔
      (∀ i ∈ Ico (0 : ℝ) 1, u i ∈ ExtremeActionSpace P) ∧
      (∀ k : Fin P.N, Measurable (fun i ↦ u i k)) ∧
      (∀ i₁ ∈ Ico (0 : ℝ) 1, ∀ i₂ ∈ Ico (0 : ℝ) 1,
        (P.bParam (P.typeOf i₁) < P.bParam (P.typeOf i₂) → ∀ k : Fin P.N, u i₂ k ≤ u i₁ k) ∧
        (P.bParam (P.typeOf i₁) = P.bParam (P.typeOf i₂) →
          (∀ k : Fin P.N, u i₂ k ≤ u i₁ k) ∨ (∀ k : Fin P.N, u i₁ k ≤ u i₂ k))) := by
  delta IsMonotoneExtremeProfile; rfl

/-- Set $\mathbb{I}_k = \{i \in [0, 1) : u^i_k = u_M\}$ (`\label{ReductionSubsec}`). -/
def upperActionSet (P : GameParams) (u : ℝ → Fin P.N → ℝ) (k : Fin P.N) : Set ℝ :=
  {i ∈ Ico (0 : ℝ) 1 | u i k = P.u_M}

@[simp] lemma mem_upperActionSet_iff {P : GameParams} {u : ℝ → Fin P.N → ℝ} {k : Fin P.N} {i : ℝ} :
    i ∈ upperActionSet P u k ↔ i ∈ Ico (0 : ℝ) 1 ∧ u i k = P.u_M := by delta upperActionSet; rfl

lemma measurableSet_upperActionSet (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : ∀ k : Fin P.N, Measurable (fun i ↦ u i k)) (k : Fin P.N) :
    MeasurableSet (upperActionSet P u k) :=
  measurableSet_Ico.inter ((hu k) (measurableSet_singleton P.u_M))

/-- Fraction $\rho_k = \mu(\mathbb{I}_k)$ (`\label{ReductionSubsec}`). -/
noncomputable def upperFraction (P : GameParams) (u : ℝ → Fin P.N → ℝ) (k : Fin P.N) : ℝ :=
  volume.real (upperActionSet P u k)

lemma upperFraction_def (P : GameParams) (u : ℝ → Fin P.N → ℝ) (k : Fin P.N) :
    upperFraction P u k = volume.real (upperActionSet P u k) := by delta upperFraction; rfl

lemma upperFraction_mem_Icc (P : GameParams) (u : ℝ → Fin P.N → ℝ) (k : Fin P.N) :
    upperFraction P u k ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (fun _ (hi : _ ∈ upperActionSet P u k) ↦ hi.1)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans_eq
    (by simp [Real.volume_real_Ico])⟩

/-- Set $\mathbb{K}_k = \{k' : \rho_{k'} \ge \rho_k\}$ (`\label{ReductionSubsec}`). -/
def indexGeSet (P : GameParams) (ρ : Fin P.N → ℝ) (k : Fin P.N) : Set (Fin P.N) :=
  {k' : Fin P.N | ρ k ≤ ρ k'}

@[simp] lemma mem_indexGeSet_iff {P : GameParams} {ρ : Fin P.N → ℝ} {k k' : Fin P.N} :
    k' ∈ indexGeSet P ρ k ↔ ρ k ≤ ρ k' := by delta indexGeSet; rfl

/-- Sorting permutation $k_0, \dots, k_{N-1}$ ordering $\rho_{k_0} \le \dots \le \rho_{k_{N-1}}$
(`\label{ReductionSubsec}`). -/
noncomputable def rhoPerm (P : GameParams) (ρ : Fin P.N → ℝ) : Equiv.Perm (Fin P.N) :=
  Tuple.sort ρ

lemma monotone_rhoPerm (P : GameParams) (ρ : Fin P.N → ℝ) :
    Monotone (fun n : Fin P.N ↦ ρ (rhoPerm P ρ n)) := Tuple.monotone_sort ρ

/-- Canonical extreme actions $\bar{v}^n$ for $n \in \{0, \dots, N\}$ (`\eqref{Actions_}`). -/
noncomputable def canonicalAction (P : GameParams) (ρ : Fin P.N → ℝ)
    (n : Fin (P.N + 1)) (k : Fin P.N) : ℝ := by
  classical
  exact if h : n.val < P.N then
    if k ∈ indexGeSet P ρ (rhoPerm P ρ ⟨n.val, h⟩) then P.u_M else P.u_m
  else P.u_m

@[simp] lemma canonicalAction_castSucc_apply (P : GameParams) (ρ : Fin P.N → ℝ) (m k : Fin P.N) :
    canonicalAction P ρ m.castSucc k = if ρ (rhoPerm P ρ m) ≤ ρ k then P.u_M else P.u_m := by
  classical
  simp [canonicalAction]

@[simp] lemma canonicalAction_last_apply (P : GameParams) (ρ : Fin P.N → ℝ) (k : Fin P.N) :
    canonicalAction P ρ (Fin.last P.N) k = P.u_m := by simp [canonicalAction]

lemma canonicalAction_mem_extremeActionSpace (P : GameParams) (ρ : Fin P.N → ℝ)
    (n : Fin (P.N + 1)) : canonicalAction P ρ n ∈ ExtremeActionSpace P := fun k ↦ by
  dsimp [canonicalAction]; split_ifs <;> simp

lemma actionLe_canonicalAction_succ (P : GameParams) (ρ : Fin P.N → ℝ) (n : Fin P.N) :
    actionLe (canonicalAction P ρ n.succ) (canonicalAction P ρ n.castSucc) := fun k ↦ by
  rw [canonicalAction_castSucc_apply]
  by_cases hn : n.val + 1 < P.N
  · let n' : Fin P.N := ⟨n.val + 1, hn⟩
    rw [(Fin.ext rfl : n.succ = n'.castSucc), canonicalAction_castSucc_apply]
    have hmono := monotone_rhoPerm P ρ (show n ≤ n' from Nat.le_succ n.val)
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd (le_trans hmono h1) h2, P.hu_lt.le, le_rfl]
  · rw [(Fin.ext (by have := n.isLt; simp; omega) : n.succ = Fin.last P.N),
      canonicalAction_last_apply]
    split_ifs; exacts [P.hu_lt.le, le_rfl]

/-- Proposition 4(i) (`\label{Monot_rho}`): $\mathbb{I}_k \subseteq \mathbb{I}_{k'}$ or
$\mathbb{I}_{k'} \subseteq \mathbb{I}_k$. -/
theorem upperActionSet_subset_or_subset (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) (k k' : Fin P.N) :
    upperActionSet P u k ⊆ upperActionSet P u k' ∨
      upperActionSet P u k' ⊆ upperActionSet P u k := by
  by_contra hnot; push Not at hnot
  obtain ⟨i₁, hi₁_in, hi₁_not⟩ := Set.not_subset.mp hnot.1
  obtain ⟨i₂, hi₂_in, hi₂_not⟩ := Set.not_subset.mp hnot.2
  have hi₁_m : u i₁ k' = P.u_m :=
    (hu.1 i₁ hi₁_in.1 k').resolve_right fun h ↦ hi₁_not ⟨hi₁_in.1, h⟩
  have hi₂_m : u i₂ k = P.u_m :=
    (hu.1 i₂ hi₂_in.1 k).resolve_right fun h ↦ hi₂_not ⟨hi₂_in.1, h⟩
  rcases lt_trichotomy (P.bParam (P.typeOf i₁)) (P.bParam (P.typeOf i₂)) with hlt | heq | hgt
  · have hle := (hu.2.2 i₁ hi₁_in.1 i₂ hi₂_in.1).1 hlt k'; rw [hi₂_in.2, hi₁_m] at hle
    linarith [P.hu_lt]
  · rcases (hu.2.2 i₁ hi₁_in.1 i₂ hi₂_in.1).2 heq with h21 | h12
    · have hle := h21 k'; rw [hi₂_in.2, hi₁_m] at hle; linarith [P.hu_lt]
    · have hle := h12 k; rw [hi₁_in.2, hi₂_m] at hle; linarith [P.hu_lt]
  · have hle := (hu.2.2 i₂ hi₂_in.1 i₁ hi₁_in.1).1 hgt k; rw [hi₁_in.2, hi₂_m] at hle
    linarith [P.hu_lt]

lemma volume_upperActionSet_lt_top (P : GameParams) (u : ℝ → Fin P.N → ℝ)
    (k : Fin P.N) : volume (upperActionSet P u k) < ⊤ :=
  lt_of_le_of_lt (measure_mono fun _ (hi : _ ∈ upperActionSet P u k) ↦ hi.1)
    (by simp [Real.volume_Ico])

lemma volume_diff_eq_zero_of_subset_of_upperFraction_eq (P : GameParams)
    {u : ℝ → Fin P.N → ℝ} (hu : IsMonotoneExtremeProfile P u) {k k' : Fin P.N}
    (hsub : upperActionSet P u k ⊆ upperActionSet P u k')
    (heq : upperFraction P u k = upperFraction P u k') :
    volume (upperActionSet P u k' \ upperActionSet P u k) = 0 := by
  have hfin := volume_upperActionSet_lt_top P u k
  have hvol_eq : volume (upperActionSet P u k) = volume (upperActionSet P u k') := by
    rw [← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_toReal (volume_upperActionSet_lt_top P u k').ne]
    exact congrArg ENNReal.ofReal heq
  rw [measure_sdiff hsub (measurableSet_upperActionSet P hu.2.1 k).nullMeasurableSet hfin.ne,
    hvol_eq, tsub_self]

lemma volume_upperActionSet_diff_eq_zero (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) {m₁ m₂ : Fin P.N} (hm : m₁ ≤ m₂) :
    volume (upperActionSet P u (rhoPerm P (upperFraction P u) m₁) \
      upperActionSet P u (rhoPerm P (upperFraction P u) m₂)) = 0 := by
  set ρ := upperFraction P u; set σ := rhoPerm P ρ
  rcases upperActionSet_subset_or_subset P hu (σ m₁) (σ m₂) with h12 | h21
  · rw [Set.sdiff_eq_empty.mpr h12]; simp
  · exact volume_diff_eq_zero_of_subset_of_upperFraction_eq P hu h21
      (le_antisymm (measureReal_mono h21 (volume_upperActionSet_lt_top P u (σ m₁)).ne)
        (monotone_rhoPerm P ρ hm))

/-- Proposition 4(ii) (`\label{Monot_rho}`): if $\rho_k = \rho_{k'}$, then $u^i_k = u^i_{k'}$
almost everywhere on $[0, 1)$. -/
theorem ae_eq_of_upperFraction_eq (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) {k k' : Fin P.N}
    (heq : upperFraction P u k = upperFraction P u k') :
    volume.real {i ∈ Ico (0 : ℝ) 1 | u i k = u i k'} = 1 ∧
      ∀ᵐ i ∂volume.restrict (Ico (0 : ℝ) 1), u i k = u i k' := by
  let D : Set ℝ := {i ∈ Ico (0 : ℝ) 1 | u i k ≠ u i k'}
  have hsub_null : ∀ {a b : Fin P.N}, upperActionSet P u a ⊆ upperActionSet P u b →
      upperFraction P u a = upperFraction P u b →
      {i ∈ Ico (0 : ℝ) 1 | u i a ≠ u i b} ⊆ upperActionSet P u b \ upperActionSet P u a :=
    fun {a b} hab _ i hi ↦ by
      have hbM : u i b = P.u_M := (hu.1 i hi.1 b).resolve_left fun hbm ↦ by
        rcases hu.1 i hi.1 a with ham | haM
        exacts [hi.2 (ham.trans hbm.symm), by linarith [P.hu_lt, (hab ⟨hi.1, haM⟩).2]]
      exact ⟨⟨hi.1, hbM⟩, fun hia ↦ hi.2 (hia.2.trans (hab hia).2.symm)⟩
  have hdiff_zero : volume D = 0 := by
    rcases upperActionSet_subset_or_subset P hu k k' with h12 | h21
    · exact measure_mono_null (hsub_null h12 heq)
        (volume_diff_eq_zero_of_subset_of_upperFraction_eq P hu h12 heq)
    · exact measure_mono_null (fun i hi ↦ hsub_null h21 heq.symm ⟨hi.1, hi.2.symm⟩)
        (volume_diff_eq_zero_of_subset_of_upperFraction_eq P hu h21 heq.symm)
  have hD_meas : MeasurableSet D :=
    measurableSet_Ico.inter (measurableSet_eq_fun (hu.2.1 k) (hu.2.1 k')).compl
  have hcompl : {i ∈ Ico (0 : ℝ) 1 | u i k = u i k'} = Ico (0 : ℝ) 1 \ D := by
    ext i; simp only [D, Set.mem_ofPred_eq, mem_sdiff]; tauto
  refine ⟨?_, ?_⟩
  · have hD_ne : volume D ≠ ⊤ := by rw [hdiff_zero]; exact ENNReal.zero_ne_top
    rw [hcompl, measureReal_def,
      measure_sdiff (fun _ (hi : _ ∈ D) ↦ hi.1) hD_meas.nullMeasurableSet hD_ne,
      hdiff_zero, tsub_zero, ← measureReal_def]
    simp [Real.volume_real_Ico]
  · rw [ae_restrict_iff' measurableSet_Ico]
    refine measure_mono_null (fun i hi ↦ ?_) hdiff_zero
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hi; exact ⟨hi.1, hi.2⟩

/-- Proposition 4(iii), first half (`\label{Monot_rho}`): $\mu(\mathbb{I}_k) = \rho_k$ and
$\mu(\mathbb{I}_{k_{m_1}} \setminus \mathbb{I}_{k_{m_2}}) = 0$ for $m_1 \le m_2$. -/
theorem upperActionSet_chain_ae (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) :
    (∀ k : Fin P.N, volume.real (upperActionSet P u k) = upperFraction P u k) ∧
      ∀ {m₁ m₂ : Fin P.N}, m₁ ≤ m₂ →
        volume.real (upperActionSet P u (rhoPerm P (upperFraction P u) m₁) \
          upperActionSet P u (rhoPerm P (upperFraction P u) m₂)) = 0 :=
  ⟨fun k ↦ (upperFraction_def P u k).symm, fun hm ↦ by
    rw [measureReal_def, volume_upperActionSet_diff_eq_zero P hu hm]; simp⟩

/-- Proposition 4(iii), second half (`\label{Monot_rho}`): $\mathbb{K}_{k_{m_2}} \subseteq
\mathbb{K}_{k_{m_1}}$ for $m_1 \le m_2$. -/
theorem indexGeSet_antitone (P : GameParams) (ρ : Fin P.N → ℝ) {m₁ m₂ : Fin P.N} (hm : m₁ ≤ m₂) :
    indexGeSet P ρ (rhoPerm P ρ m₂) ⊆ indexGeSet P ρ (rhoPerm P ρ m₁) :=
  fun _ hk ↦ le_trans (monotone_rhoPerm P ρ hm) hk

/-- Proposition 4(iv) (`\label{Monot_rho}`): on each sorted layer, $u^i = \bar{v}^n$ almost
everywhere. -/
theorem canonicalAction_ae_on_layer (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) :
    let ρ := upperFraction P u
    let σ := rhoPerm P ρ
    (∀ᵐ i ∂volume.restrict (upperActionSet P u (σ ⟨0, P.hN⟩)),
      u i = canonicalAction P ρ 0) ∧
    (∀ (m : Fin P.N) (hm : m.val + 1 < P.N),
      ∀ᵐ i ∂volume.restrict (upperActionSet P u (σ ⟨m.val + 1, hm⟩) \ upperActionSet P u (σ m)),
        u i = canonicalAction P ρ (⟨m.val + 1, hm⟩ : Fin P.N).castSucc) ∧
    (∀ᵐ i ∂volume.restrict
        (Ico (0 : ℝ) 1 \ upperActionSet P u (σ ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩)),
      u i = canonicalAction P ρ (Fin.last P.N)) := by
  dsimp only; set ρ := upperFraction P u; set σ := rhoPerm P ρ
  let N₀ : Set ℝ := ⋃ (p : Fin P.N × Fin P.N),
    (if p.1 ≤ p.2 then upperActionSet P u (σ p.1) \ upperActionSet P u (σ p.2) else ∅) ∪
    (if ρ (σ p.1) = ρ (σ p.2) then
      upperActionSet P u (σ p.2) \ upperActionSet P u (σ p.1) else ∅)
  have hN₀_zero : volume N₀ = 0 := measure_iUnion_null fun p ↦ measure_union_null
    (by split_ifs with hp; exacts [volume_upperActionSet_diff_eq_zero P hu hp, by simp])
    (by split_ifs with heq
        · rcases upperActionSet_subset_or_subset P hu (σ p.1) (σ p.2) with h12 | h21
          exacts [volume_diff_eq_zero_of_subset_of_upperFraction_eq P hu h12 heq,
            by rw [Set.sdiff_eq_empty.mpr h21]; simp]
        · simp)
  have hgood : ∀ {i} (_ : i ∈ Ico (0 : ℝ) 1 \ N₀) {m₁ m₂ : Fin P.N}, m₁ ≤ m₂ →
      i ∈ upperActionSet P u (σ m₁) → i ∈ upperActionSet P u (σ m₂) :=
    fun {i} hi {m₁ m₂} hm hi₁ ↦ by
      by_contra hi₂; apply hi.2; exact mem_iUnion.mpr ⟨(m₁, m₂), Or.inl (by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]; exact ⟨hi₁, hi₂⟩)⟩
  have hstrict_of_sdiff : ∀ {i} (_ : i ∈ Ico (0 : ℝ) 1 \ N₀) {m₁ m₂ : Fin P.N}, m₁ ≤ m₂ →
      i ∈ upperActionSet P u (σ m₂) → i ∉ upperActionSet P u (σ m₁) →
      ρ (σ m₁) < ρ (σ m₂) := fun {i} hi {m₁ m₂} hm hi₂ hnot₁ ↦
    lt_of_le_of_ne (monotone_rhoPerm P ρ hm) fun heq ↦ hi.2 (mem_iUnion.mpr ⟨(m₁, m₂), Or.inr (by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]; exact ⟨hi₂, hnot₁⟩)⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_restrict_iff' (measurableSet_upperActionSet P hu.2.1 _)]
    refine measure_mono_null (fun i hi ↦ ?_) hN₀_zero
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hi; by_contra hnot; apply hi.2; ext k
    have h0_le : (⟨0, P.hN⟩ : Fin P.N) ≤ σ.symm k := Fin.le_def.mpr (Nat.zero_le _)
    have hi_m := hgood ⟨hi.1.1, hnot⟩ h0_le hi.1; rw [σ.apply_symm_apply] at hi_m
    have hle0 : ρ (σ ⟨0, P.hN⟩) ≤ ρ k := by simpa [σ] using monotone_rhoPerm P ρ h0_le
    rw [hi_m.2, (Fin.ext rfl : (0 : Fin (P.N + 1)) = (⟨0, P.hN⟩ : Fin P.N).castSucc),
      canonicalAction_castSucc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle0 h]
  · intro m hm; let m' : Fin P.N := ⟨m.val + 1, hm⟩
    rw [ae_restrict_iff' ((measurableSet_upperActionSet P hu.2.1 _).diff
      (measurableSet_upperActionSet P hu.2.1 _))]
    refine measure_mono_null (fun i hi ↦ ?_) hN₀_zero
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hi; by_contra hnot; apply hi.2; ext k
    rw [canonicalAction_castSucc_apply]; let r : Fin P.N := σ.symm k
    rcases le_or_gt r m with hrm | hmr
    · have hum : u i k = P.u_m := (hu.1 i hi.1.1.1 k).resolve_right fun huM ↦
        hi.1.2 (hgood ⟨hi.1.1.1, hnot⟩ hrm ⟨hi.1.1.1, by simpa [r] using huM⟩)
      have hlt_rho : ρ k < ρ (σ m') := lt_of_le_of_lt
        (by simpa [r, σ] using monotone_rhoPerm P ρ hrm)
        (hstrict_of_sdiff ⟨hi.1.1.1, hnot⟩ (Nat.le_succ m.val) hi.1.1 hi.1.2)
      rw [hum, ite_eq_right_iff.mpr fun h ↦ absurd h hlt_rho.not_ge]
    · have hm'_le : m' ≤ r := Fin.le_def.mpr (by have : m.val < r.val := hmr; simp [m']; omega)
      have hin_r := hgood ⟨hi.1.1.1, hnot⟩ hm'_le hi.1.1; rw [σ.apply_symm_apply] at hin_r
      have hge_rho : ρ (σ m') ≤ ρ k := by simpa [r, σ] using monotone_rhoPerm P ρ hm'_le
      rw [hin_r.2, ite_eq_left_iff.mpr fun h ↦ absurd hge_rho h]
  · rw [ae_restrict_iff' (measurableSet_Ico.diff (measurableSet_upperActionSet P hu.2.1 _))]
    refine measure_mono_null (fun i hi ↦ ?_) hN₀_zero
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hi; by_contra hnot; apply hi.2; ext k
    rw [canonicalAction_last_apply]; let mL : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩
    have hr_le : σ.symm k ≤ mL := Fin.le_def.mpr (by have := (σ.symm k).isLt; simp [mL]; omega)
    exact (hu.1 i hi.1.1 k).resolve_right fun huM ↦
      hi.1.2 (hgood ⟨hi.1.1, hnot⟩ hr_le ⟨hi.1.1, by rw [σ.apply_symm_apply]; exact huM⟩)

end

end Papers.arxiv_2105_12431
