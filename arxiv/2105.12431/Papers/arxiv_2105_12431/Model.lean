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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Social Distancing Game: Model, Parameters, and Cost Equivalence

This module formalizes Section 2 of Kordonis, Lagos, and Papavassilopoulos
(`arXiv:2105.12431v1`), setting up the multi-type continuum-player epidemic social distancing
game under standing Assumptions 1–5:

- `GameParams`: the standing parameters $(M, N, r, \kappa, u_m, u_M, T)$, time partition
  $0 = t_0 < t_1 < \dots < t_N = T$ (Assumption 2), player-type partition
  $0 = \bar{i}_0 < \bar{i}_1 < \dots < \bar{i}_M = 1$ (Assumption 1), type-dependent initial
  states $(S^j(0), I^j(0))$, infection disutilities $G^j > 0$, sociability weights $s^j > 0$,
  removal rates $\alpha^j > 0$, and strict monotonicity $b_1 < b_2 < \dots < b_M$ of
  $b_j = S^j(0) G^j / s^j$ (Assumption 4).
- `paperSymmetricParams` and `paperSixTypeParams`: concrete instantiations from the paper's
  single-type and six-type numerical parameter sets, establishing joint consistency of all standing
  assumptions.
- `ActionSpace` ($U = [u_m, u_M]^N$), `ExtremeActionSpace` ($\tilde{U} = \{u_m, u_M\}^N$),
  `AdmissibleProfile` (Borel measurable piecewise-constant action profiles on $[0, 1)$,
  Assumption 3), continuous-time mean action `meanActionAt` (equation (4)), shifted mean
  action `ubarAt` (equation (5)), and stepwise summaries `meanAction`, `ubarStep`.
- `playerCost` ($J^i$, equation (6)) and `auxCost` ($\tilde{J}^i$, equation (7)), together
  with `isMinOn_playerCost_iff_isMinOn_auxCost` proving that minimizing $J^i$ over $U$ is
  equivalent to minimizing $\tilde{J}^i$ over $U$.

## Main declarations

- `Papers.arxiv_2105_12431.GameParams`: parameter structure for Assumptions 1, 2, and 4.
- `Papers.arxiv_2105_12431.paperSymmetricParams`,
  `Papers.arxiv_2105_12431.paperSixTypeParams`: non-vacuity parameter witnesses.
- `Papers.arxiv_2105_12431.GameParams.typeOf`, `Papers.arxiv_2105_12431.GameParams.typeMass`,
  `Papers.arxiv_2105_12431.GameParams.dt`, `Papers.arxiv_2105_12431.GameParams.bParam`:
  type-partition and step-size accessors.
- `Papers.arxiv_2105_12431.ActionSpace`, `Papers.arxiv_2105_12431.ExtremeActionSpace`,
  `Papers.arxiv_2105_12431.AdmissibleProfile`, `Papers.arxiv_2105_12431.meanActionAt`,
  `Papers.arxiv_2105_12431.ubarAt`, `Papers.arxiv_2105_12431.ubarStep`.
- `Papers.arxiv_2105_12431.auxCost`, `Papers.arxiv_2105_12431.playerCost`,
  `Papers.arxiv_2105_12431.isMinOn_playerCost_iff_isMinOn_auxCost`: auxiliary and original
  player cost functions and their optimization equivalence.

## Source correspondence

- Section 2 (`dynamicGame_.tex:147-245`): `GameParams`,
  `ActionSpace`, `ExtremeActionSpace`, `AdmissibleProfile`, `meanActionAt`, `ubarAt`, `ubarStep`,
  `playerCost`, `auxCost`, `isMinOn_playerCost_iff_isMinOn_auxCost`.
-/

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2105_12431

private lemma sum_fin_succ_sub : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub n (fun k ↦ f k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.succ_last] at ih ⊢
    linarith

public section

/-- Standing parameters of the continuum-player epidemic social distancing game satisfying
Assumptions 1, 2, and 4 of `arXiv:2105.12431v1` (`\label{Sec_Model}`). -/
@[ext]
structure GameParams where
  /-- Number of player types $M \ge 1$. -/
  M : ℕ
  /-- Number of decision intervals $N \ge 1$. -/
  N : ℕ
  /-- Positivity of the number of player types. -/
  hM : 0 < M
  /-- Positivity of the number of decision intervals. -/
  hN : 0 < N
  /-- Transmission rate constant $r > 0$. -/
  r : ℝ
  /-- Baseline desire to socialize $\kappa > 0$. -/
  κ : ℝ
  /-- Minimum mandatory socialization level $u_m > 0$. -/
  u_m : ℝ
  /-- Government-imposed maximum socialization level $u_M$. -/
  u_M : ℝ
  /-- Time horizon $T > 0$. -/
  T : ℝ
  /-- Positivity of $r$. -/
  hr : 0 < r
  /-- Positivity of $\kappa$. -/
  hκ : 0 < κ
  /-- Positivity of $u_m$. -/
  hum : 0 < u_m
  /-- Non-degeneracy $u_m < u_M$ of the action interval. -/
  hu_lt : u_m < u_M
  /-- Upper bound $u_M \le 1$. -/
  huM : u_M ≤ 1
  /-- Positivity of the time horizon $T$. -/
  hT : 0 < T
  /-- Decision grid points $0 = t_0 < t_1 < \dots < t_N = T$ (Assumption 2). -/
  t : Fin (N + 1) → ℝ
  /-- Initial time $t_0 = 0$. -/
  ht0 : t 0 = 0
  /-- Terminal time $t_N = T$. -/
  htN : t (Fin.last N) = T
  /-- Strict monotonicity of the decision grid $t_0 < t_1 < \dots < t_N$. -/
  ht_strictMono : StrictMono t
  /-- Type partition thresholds $0 = \bar{i}_0 < \bar{i}_1 < \dots < \bar{i}_M = 1$
  (Assumption 1). -/
  ibar : Fin (M + 1) → ℝ
  /-- Left endpoint $\bar{i}_0 = 0$. -/
  hibar0 : ibar 0 = 0
  /-- Right endpoint $\bar{i}_M = 1$. -/
  hibarM : ibar (Fin.last M) = 1
  /-- Strict monotonicity of the type partition thresholds. -/
  hibar_strictMono : StrictMono ibar
  /-- Initial susceptible probability $S^j(0)$ for each type $j$. -/
  S0 : Fin M → ℝ
  /-- Initial infected probability $I^j(0)$ for each type $j$. -/
  I0 : Fin M → ℝ
  /-- Strict positivity of initial susceptible probability $S^j(0) > 0$. -/
  hS0_pos : ∀ j, 0 < S0 j
  /-- Non-negativity of initial infected probability $I^j(0) \ge 0$. -/
  hI0_nonneg : ∀ j, 0 ≤ I0 j
  /-- Initial compartment sum bound $S^j(0) + I^j(0) \le 1$. -/
  hSI0_le : ∀ j, S0 j + I0 j ≤ 1
  /-- Infection disutility weight $G^j > 0$ for each type $j$. -/
  G : Fin M → ℝ
  /-- Sociability utility weight $s^j > 0$ for each type $j$. -/
  s : Fin M → ℝ
  /-- Removal rate $\alpha^j > 0$ for each type $j$. -/
  α : Fin M → ℝ
  /-- Positivity of $G^j$. -/
  hG_pos : ∀ j, 0 < G j
  /-- Positivity of $s^j$. -/
  hs_pos : ∀ j, 0 < s j
  /-- Positivity of $\alpha^j$. -/
  hα_pos : ∀ j, 0 < α j
  /-- Strict ordering $b_1 < b_2 < \dots < b_M$ of $b_j = S^j(0) G^j / s^j$ (Assumption 4). -/
  hb_strictMono : StrictMono (fun j ↦ S0 j * G j / s j)

namespace GameParams

/-- Mass $m_j = \bar{i}_j - \bar{i}_{j-1}$ of players of type $j \in \{0, \dots, M-1\}$. -/
@[expose] def typeMass (P : GameParams) (j : Fin P.M) : ℝ :=
  P.ibar j.succ - P.ibar j.castSucc

/-- Definitional equality for `typeMass`. -/
lemma typeMass_def (P : GameParams) (j : Fin P.M) :
    P.typeMass j = P.ibar j.succ - P.ibar j.castSucc :=
  rfl

/-- Every player type has strictly positive mass $m_j > 0$. -/
lemma typeMass_pos (P : GameParams) (j : Fin P.M) : 0 < P.typeMass j :=
  sub_pos.mpr (P.hibar_strictMono Fin.castSucc_lt_succ)

/-- The type masses sum to $1$: $\sum_{j=0}^{M-1} m_j = 1$. -/
@[simp]
lemma sum_typeMass (P : GameParams) : ∑ j : Fin P.M, P.typeMass j = 1 := by
  simp only [typeMass_def, sum_fin_succ_sub, P.hibar0, P.hibarM, sub_zero]

/-- Length $\Delta t_k = t_{k+1} - t_k$ of the $k$-th decision interval $[t_k, t_{k+1})$. -/
@[expose] def dt (P : GameParams) (k : Fin P.N) : ℝ :=
  P.t k.succ - P.t k.castSucc

/-- Definitional equality for `dt`. -/
lemma dt_def (P : GameParams) (k : Fin P.N) :
    P.dt k = P.t k.succ - P.t k.castSucc :=
  rfl

/-- Every decision interval has strictly positive duration $\Delta t_k > 0$. -/
lemma dt_pos (P : GameParams) (k : Fin P.N) : 0 < P.dt k :=
  sub_pos.mpr (P.ht_strictMono Fin.castSucc_lt_succ)

/-- The decision interval lengths sum to $T$: $\sum_{k=0}^{N-1} \Delta t_k = T$. -/
@[simp]
lemma sum_dt (P : GameParams) : ∑ k : Fin P.N, P.dt k = P.T := by
  simp only [dt_def, sum_fin_succ_sub, P.ht0, P.htN, sub_zero]

/-- Composite vulnerability-to-sociability parameter $b_j = S^j(0) G^j / s^j$ for type $j$. -/
@[expose] noncomputable def bParam (P : GameParams) (j : Fin P.M) : ℝ :=
  P.S0 j * P.G j / P.s j

/-- Definitional equality for `bParam`. -/
lemma bParam_def (P : GameParams) (j : Fin P.M) :
    P.bParam j = P.S0 j * P.G j / P.s j :=
  rfl

/-- Every player type has strictly positive composite parameter $b_j > 0$. -/
lemma bParam_pos (P : GameParams) (j : Fin P.M) : 0 < P.bParam j :=
  div_pos (mul_pos (P.hS0_pos j) (P.hG_pos j)) (P.hs_pos j)

/-- Strict monotonicity $b_0 < b_1 < \dots < b_{M-1}$ of the type parameter `bParam`. -/
lemma bParam_strictMono (P : GameParams) : StrictMono P.bParam :=
  P.hb_strictMono

/-- Type index $j \in \{0, \dots, M-1\}$ of an agent $i \in [0, 1)$ satisfying
$\bar{i}_j \le i < \bar{i}_{j+1}$ (defaulting to type `0` outside $[0, 1)$). -/
noncomputable def typeOf (P : GameParams) (i : ℝ) : Fin P.M := by
  classical
  exact if h : ∃ j : Fin P.M, P.ibar j.castSucc ≤ i ∧ i < P.ibar j.succ then
    Classical.choose h
  else
    ⟨0, P.hM⟩

/-- Existence of a unique type interval $[\bar{i}_j, \bar{i}_{j+1})$ containing any
$i \in [0, 1)$. -/
lemma exists_mem_Ico_ibar (P : GameParams) {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) :
    ∃ j : Fin P.M, P.ibar j.castSucc ≤ i ∧ i < P.ibar j.succ := by
  obtain ⟨hi0, hi1⟩ := hi
  have hiM : i < P.ibar (Fin.last P.M) := by simpa [P.hibarM] using hi1
  let n₀ := Nat.find (p := fun n ↦ ∃ hn : n < P.M + 1, i < P.ibar ⟨n, hn⟩)
    ⟨P.M, Nat.lt_succ_self P.M, hiM⟩
  have hn₀_spec : ∃ hn : n₀ < P.M + 1, i < P.ibar ⟨n₀, hn⟩ :=
    Nat.find_spec (p := fun n ↦ ∃ hn : n < P.M + 1, i < P.ibar ⟨n, hn⟩) _
  obtain ⟨hn₀_lt, hi_lt⟩ := hn₀_spec
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq : n₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hi0_lt : i < P.ibar 0 := by
      convert hi_lt using 2
      exact Fin.ext heq.symm
    have h0_eq : P.ibar 0 = 0 := P.hibar0
    linarith
  let j : Fin P.M := ⟨n₀ - 1, by omega⟩
  refine ⟨j, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min (p := fun n ↦ ∃ hn : n < P.M + 1, i < P.ibar ⟨n, hn⟩)
      (m := n₀ - 1) _ (by omega)
    exact hmin ⟨by omega, hlt⟩
  · have hsucc : j.succ = ⟨n₀, hn₀_lt⟩ := by
      ext
      simp [j, Nat.sub_add_cancel hn₀_pos]
    rwa [hsucc]

/-- For $i \in [0, 1)$, `P.typeOf i` locates $i$ inside $[\bar{i}_j, \bar{i}_{j+1})$. -/
lemma mem_Ico_ibar_typeOf (P : GameParams) {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) :
    i ∈ Ico (P.ibar (P.typeOf i).castSucc) (P.ibar (P.typeOf i).succ) := by
  classical
  have hex := P.exists_mem_Ico_ibar hi
  dsimp only [typeOf]
  split_ifs
  exact Classical.choose_spec hex

/-- If $i \in [\bar{i}_j, \bar{i}_{j+1})$, then `P.typeOf i = j`. -/
lemma typeOf_eq_of_mem_Ico (P : GameParams) (j : Fin P.M) {i : ℝ}
    (hi : i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ)) :
    P.typeOf i = j := by
  have hi01 : i ∈ Ico (0 : ℝ) 1 := by
    refine ⟨le_trans ?_ hi.1, lt_of_lt_of_le hi.2 ?_⟩
    · rw [← P.hibar0]; exact P.hibar_strictMono.monotone (Fin.zero_le _)
    · rw [← P.hibarM]; exact P.hibar_strictMono.monotone (Fin.le_last _)
  have hmem := P.mem_Ico_ibar_typeOf hi01
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (P.typeOf i).succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
    have h1 : P.ibar (P.typeOf i).succ ≤ P.ibar j.castSucc := P.hibar_strictMono.monotone hle
    linarith [hmem.2, hi.1]
  · have hle : j.succ ≤ (P.typeOf i).castSucc := Nat.succ_le_of_lt hgt
    have h1 : P.ibar j.succ ≤ P.ibar (P.typeOf i).castSucc := P.hibar_strictMono.monotone hle
    linarith [hmem.1, hi.2]

/-- The type interval $[\bar{i}_j, \bar{i}_{j+1})$ is contained in $[0, 1)$. -/
lemma Ico_ibar_subset_Ico_zero_one (P : GameParams) (j : Fin P.M) :
    Ico (P.ibar j.castSucc) (P.ibar j.succ) ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  refine ⟨le_trans ?_ hx.1, lt_of_lt_of_le hx.2 ?_⟩
  · rw [← P.hibar0]; exact P.hibar_strictMono.monotone (Fin.zero_le _)
  · rw [← P.hibarM]; exact P.hibar_strictMono.monotone (Fin.le_last _)

/-- On $[0, 1)$, the preimage of `{j}` under `P.typeOf` is exactly $[\bar{i}_j, \bar{i}_{j+1})$. -/
lemma Ico_inter_typeOf_preimage (P : GameParams) (j : Fin P.M) :
    Ico (0 : ℝ) 1 ∩ P.typeOf ⁻¹' {j} = Ico (P.ibar j.castSucc) (P.ibar j.succ) := by
  ext i
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨hi, hEq⟩ ↦ hEq ▸ P.mem_Ico_ibar_typeOf hi, fun hi ↦ ?_⟩
  exact ⟨P.Ico_ibar_subset_Ico_zero_one j hi, P.typeOf_eq_of_mem_Ico j hi⟩

/-- `P.typeOf` is Borel measurable. -/
lemma measurable_typeOf (P : GameParams) : Measurable P.typeOf := by
  refine measurable_to_countable' fun j ↦ ?_
  have hpre : P.typeOf ⁻¹' {j} =
      (if j = ⟨0, P.hM⟩ then (Ico (0 : ℝ) 1)ᶜ else ∅) ∪
        Ico (P.ibar j.castSucc) (P.ibar j.succ) := by
    ext i
    simp only [mem_preimage, mem_singleton_iff, mem_union]
    by_cases hi : i ∈ Ico (0 : ℝ) 1
    · have hnotin : i ∉ (if j = ⟨0, P.hM⟩ then (Ico (0 : ℝ) 1)ᶜ else (∅ : Set ℝ)) := by
        split_ifs <;> simp [hi]
      simp only [hnotin, false_or]
      refine ⟨fun hEq ↦ hEq ▸ P.mem_Ico_ibar_typeOf hi, fun hmem ↦ P.typeOf_eq_of_mem_Ico j hmem⟩
    · have hdef : P.typeOf i = ⟨0, P.hM⟩ := by
        classical
        have hno : ¬ ∃ j' : Fin P.M, P.ibar j'.castSucc ≤ i ∧ i < P.ibar j'.succ := by
          rintro ⟨j', h1, h2⟩
          exact hi (P.Ico_ibar_subset_Ico_zero_one j' ⟨h1, h2⟩)
        dsimp only [typeOf]
        split_ifs
        rfl
      have hnotin2 : i ∉ Ico (P.ibar j.castSucc) (P.ibar j.succ) :=
        fun hm ↦ hi (P.Ico_ibar_subset_Ico_zero_one j hm)
      simp only [hnotin2, or_false]
      by_cases hj : j = ⟨0, P.hM⟩
      · subst hj; simp [hdef, hi]
      · simp [hj, hdef, Ne.symm hj]
  rw [hpre]
  refine MeasurableSet.union ?_ measurableSet_Ico
  split_ifs
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.empty

/-- Lebesgue measure of the set of players of type $j$ equals $m_j$. -/
lemma volume_type_eq (P : GameParams) (j : Fin P.M) :
    volume (Ico (0 : ℝ) 1 ∩ P.typeOf ⁻¹' {j}) = ENNReal.ofReal (P.typeMass j) := by
  rw [P.Ico_inter_typeOf_preimage j, Real.volume_Ico, typeMass_def]

/-- Individual initial susceptible probability $S^i(0) = S^{\mathrm{type}(i)}(0)$. -/
@[expose] noncomputable def S0Agent (P : GameParams) (i : ℝ) : ℝ := P.S0 (P.typeOf i)

/-- Individual initial infected probability $I^i(0) = I^{\mathrm{type}(i)}(0)$. -/
@[expose] noncomputable def I0Agent (P : GameParams) (i : ℝ) : ℝ := P.I0 (P.typeOf i)

/-- Individual infection disutility $G^i = G^{\mathrm{type}(i)}$. -/
@[expose] noncomputable def GAgent (P : GameParams) (i : ℝ) : ℝ := P.G (P.typeOf i)

/-- Individual sociability weight $s^i = s^{\mathrm{type}(i)}$. -/
@[expose] noncomputable def sAgent (P : GameParams) (i : ℝ) : ℝ := P.s (P.typeOf i)

/-- Individual removal rate $\alpha^i = \alpha^{\mathrm{type}(i)}$. -/
@[expose] noncomputable def αAgent (P : GameParams) (i : ℝ) : ℝ := P.α (P.typeOf i)

/-- Individual composite parameter $b^i = b_{\mathrm{type}(i)} = S^i(0) G^i / s^i$. -/
@[expose] noncomputable def bAgent (P : GameParams) (i : ℝ) : ℝ := P.bParam (P.typeOf i)

/-- Identity $b^i = S^i(0) G^i / s^i$ for every agent $i$. -/
lemma bAgent_eq (P : GameParams) (i : ℝ) :
    P.bAgent i = P.S0Agent i * P.GAgent i / P.sAgent i :=
  rfl

/-- Positivity of $b^i$ for every agent $i$. -/
lemma bAgent_pos (P : GameParams) (i : ℝ) : 0 < P.bAgent i :=
  P.bParam_pos (P.typeOf i)

/-- Measurability of $S^\cdot(0)$. -/
lemma measurable_S0Agent (P : GameParams) : Measurable P.S0Agent :=
  (measurable_of_finite P.S0).comp P.measurable_typeOf

/-- Measurability of $I^\cdot(0)$. -/
lemma measurable_I0Agent (P : GameParams) : Measurable P.I0Agent :=
  (measurable_of_finite P.I0).comp P.measurable_typeOf

/-- Measurability of $\alpha^\cdot$. -/
lemma measurable_αAgent (P : GameParams) : Measurable P.αAgent :=
  (measurable_of_finite P.α).comp P.measurable_typeOf

/-- Decision interval index $k \in \{0, \dots, N-1\}$ for $\tau \in [0, T)$ satisfying
$t_k \le \tau < t_{k+1}$ (defaulting to `0` outside $[0, T)$). -/
noncomputable def stepOfTime (P : GameParams) (τ : ℝ) : Fin P.N := by
  classical
  exact if h : ∃ k : Fin P.N, P.t k.castSucc ≤ τ ∧ τ < P.t k.succ then
    Classical.choose h
  else
    ⟨0, P.hN⟩

/-- Existence of a decision interval $[t_k, t_{k+1})$ containing any $\tau \in [0, T)$. -/
lemma exists_mem_Ico_t (P : GameParams) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) P.T) :
    ∃ k : Fin P.N, P.t k.castSucc ≤ τ ∧ τ < P.t k.succ := by
  obtain ⟨hτ0, hτT⟩ := hτ
  have hτN : τ < P.t (Fin.last P.N) := by simpa [P.htN] using hτT
  let n₀ := Nat.find (p := fun n ↦ ∃ hn : n < P.N + 1, τ < P.t ⟨n, hn⟩)
    ⟨P.N, Nat.lt_succ_self P.N, hτN⟩
  have hn₀_spec : ∃ hn : n₀ < P.N + 1, τ < P.t ⟨n₀, hn⟩ :=
    Nat.find_spec (p := fun n ↦ ∃ hn : n < P.N + 1, τ < P.t ⟨n, hn⟩) _
  obtain ⟨hn₀_lt, hτ_lt⟩ := hn₀_spec
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq : n₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hτ0_lt : τ < P.t 0 := by
      convert hτ_lt using 2
      exact Fin.ext heq.symm
    have h0_eq : P.t 0 = 0 := P.ht0
    linarith
  let k : Fin P.N := ⟨n₀ - 1, by omega⟩
  refine ⟨k, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min (p := fun n ↦ ∃ hn : n < P.N + 1, τ < P.t ⟨n, hn⟩)
      (m := n₀ - 1) _ (by omega)
    exact hmin ⟨by omega, hlt⟩
  · have hsucc : k.succ = ⟨n₀, hn₀_lt⟩ := by
      ext
      simp [k, Nat.sub_add_cancel hn₀_pos]
    rwa [hsucc]

/-- For $\tau \in [0, T)$, `P.stepOfTime τ` locates $\tau$ inside $[t_k, t_{k+1})$. -/
lemma mem_Ico_t_stepOfTime (P : GameParams) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) P.T) :
    τ ∈ Ico (P.t (P.stepOfTime τ).castSucc) (P.t (P.stepOfTime τ).succ) := by
  classical
  have hex := P.exists_mem_Ico_t hτ
  dsimp only [stepOfTime]
  split_ifs
  exact Classical.choose_spec hex

/-- If $\tau \in [t_k, t_{k+1})$, then `P.stepOfTime τ = k`. -/
lemma stepOfTime_eq_of_mem_Ico (P : GameParams) (k : Fin P.N) {τ : ℝ}
    (hτ : τ ∈ Ico (P.t k.castSucc) (P.t k.succ)) :
    P.stepOfTime τ = k := by
  have hτ0T : τ ∈ Ico (0 : ℝ) P.T := by
    refine ⟨le_trans ?_ hτ.1, lt_of_lt_of_le hτ.2 ?_⟩
    · rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
    · rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hmem := P.mem_Ico_t_stepOfTime hτ0T
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (P.stepOfTime τ).succ ≤ k.castSucc := Nat.succ_le_of_lt hlt
    have h1 : P.t (P.stepOfTime τ).succ ≤ P.t k.castSucc := P.ht_strictMono.monotone hle
    linarith [hmem.2, hτ.1]
  · have hle : k.succ ≤ (P.stepOfTime τ).castSucc := Nat.succ_le_of_lt hgt
    have h1 : P.t k.succ ≤ P.t (P.stepOfTime τ).castSucc := P.ht_strictMono.monotone hle
    linarith [hmem.1, hτ.2]

end GameParams

/-- Feasible action hypercube $U = [u_m, u_M]^N$ for an individual player (`\label{Sec_Model}`). -/
@[expose] def ActionSpace (P : GameParams) : Set (Fin P.N → ℝ) :=
  {u | ∀ k, P.u_m ≤ u k ∧ u k ≤ P.u_M}

/-- Definitional equality for `ActionSpace`. -/
lemma actionSpace_def (P : GameParams) :
    ActionSpace P = {u | ∀ k, P.u_m ≤ u k ∧ u k ≤ P.u_M} :=
  rfl

/-- Membership characterization for `ActionSpace`. -/
@[simp]
lemma mem_actionSpace_iff {P : GameParams} {u : Fin P.N → ℝ} :
    u ∈ ActionSpace P ↔ ∀ k, P.u_m ≤ u k ∧ u k ≤ P.u_M :=
  Iff.rfl

/-- `ActionSpace P` equals the product box `Set.pi univ (fun _ ↦ Set.Icc P.u_m P.u_M)`. -/
lemma actionSpace_eq_univ_pi (P : GameParams) :
    ActionSpace P = Set.univ.pi (fun _ : Fin P.N ↦ Icc P.u_m P.u_M) := by
  ext u
  simp [ActionSpace, mem_Icc, Pi.le_def, forall_and]

/-- `ActionSpace P` is nonempty (e.g., the constant $u_m$ strategy lies in $U$). -/
lemma nonempty_actionSpace (P : GameParams) : (ActionSpace P).Nonempty :=
  ⟨fun _ ↦ P.u_m, fun _ ↦ ⟨le_rfl, le_of_lt P.hu_lt⟩⟩

/-- `ActionSpace P` is convex. -/
lemma convex_actionSpace (P : GameParams) : Convex ℝ (ActionSpace P) := by
  rw [actionSpace_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- `ActionSpace P` is compact. -/
lemma isCompact_actionSpace (P : GameParams) : IsCompact (ActionSpace P) := by
  rw [actionSpace_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Extreme (bang-bang) action set $\tilde{U} = \{u_m, u_M\}^N$ (`\label{EquProp}`). -/
@[expose] def ExtremeActionSpace (P : GameParams) : Set (Fin P.N → ℝ) :=
  {u | ∀ k, u k = P.u_m ∨ u k = P.u_M}

/-- Definitional equality for `ExtremeActionSpace`. -/
lemma extremeActionSpace_def (P : GameParams) :
    ExtremeActionSpace P = {u | ∀ k, u k = P.u_m ∨ u k = P.u_M} :=
  rfl

/-- Membership characterization for `ExtremeActionSpace`. -/
@[simp]
lemma mem_extremeActionSpace_iff {P : GameParams} {u : Fin P.N → ℝ} :
    u ∈ ExtremeActionSpace P ↔ ∀ k, u k = P.u_m ∨ u k = P.u_M :=
  Iff.rfl

/-- Every extreme action lies in the feasible action set: $\tilde{U} \subseteq U$. -/
lemma extremeActionSpace_subset_actionSpace (P : GameParams) :
    ExtremeActionSpace P ⊆ ActionSpace P := by
  intro u hu k
  rcases hu k with h | h <;> rw [h]
  · exact ⟨le_rfl, le_of_lt P.hu_lt⟩
  · exact ⟨le_of_lt P.hu_lt, le_rfl⟩

/-- Canonical encoding of binary vectors `Fin P.N → Bool` into $\tilde{U} = \{u_m, u_M\}^N$. -/
def decodeExtremeAction (P : GameParams) (b : Fin P.N → Bool) : Fin P.N → ℝ :=
  fun k ↦ if b k then P.u_M else P.u_m

/-- Every decoded binary vector belongs to $\tilde{U}$. -/
lemma decodeExtremeAction_mem (P : GameParams) (b : Fin P.N → Bool) :
    decodeExtremeAction P b ∈ ExtremeActionSpace P := by
  intro k
  by_cases hk : b k <;> simp [decodeExtremeAction, hk]

/-- Injectivity of `decodeExtremeAction P` when $u_m < u_M$. -/
lemma injective_decodeExtremeAction (P : GameParams) :
    Function.Injective (decodeExtremeAction P) := by
  intro b₁ b₂ h
  ext k
  have hk := congr_fun h k
  by_cases h1 : b₁ k <;> by_cases h2 : b₂ k <;> simp [decodeExtremeAction, h1, h2] at hk ⊢
  · linarith [P.hu_lt]
  · linarith [P.hu_lt]

/-- `ExtremeActionSpace P` is the exact range of `decodeExtremeAction P`. -/
lemma range_decodeExtremeAction (P : GameParams) :
    Set.range (decodeExtremeAction P) = ExtremeActionSpace P := by
  ext u
  simp only [mem_range, mem_extremeActionSpace_iff]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    exact decodeExtremeAction_mem P b
  · classical
    refine ⟨fun k ↦ decide (u k = P.u_M), funext fun k ↦ ?_⟩
    rcases hu k with hm | hM
    · simp [decodeExtremeAction, hm, ne_of_lt P.hu_lt]
    · simp [decodeExtremeAction, hM]

/-- `ExtremeActionSpace P` is finite and has cardinality $2^N$. -/
lemma finite_extremeActionSpace (P : GameParams) : (ExtremeActionSpace P).Finite := by
  rw [← range_decodeExtremeAction]
  exact Set.finite_range _

/-- Exact cardinality $\lvert\tilde{U}\rvert = 2^N$. -/
lemma ncard_extremeActionSpace (P : GameParams) :
    (ExtremeActionSpace P).ncard = 2 ^ P.N := by
  rw [← range_decodeExtremeAction, Set.ncard_range_of_injective (injective_decodeExtremeAction P)]
  simp

/-- Piecewise-constant continuous-time control signal induced by $u \in \mathbb{R}^N$. -/
noncomputable def evalAction (P : GameParams) (u : Fin P.N → ℝ) (τ : ℝ) : ℝ :=
  u (P.stepOfTime τ)

/-- Definitional expansion of `evalAction`. -/
lemma evalAction_def (P : GameParams) (u : Fin P.N → ℝ) (τ : ℝ) :
    evalAction P u τ = u (P.stepOfTime τ) := by
  rfl

/-- On $[t_k, t_{k+1})$, `evalAction P u τ` equals `u k`. -/
lemma evalAction_eq_of_mem_Ico (P : GameParams) (u : Fin P.N → ℝ) (k : Fin P.N) {τ : ℝ}
    (hτ : τ ∈ Ico (P.t k.castSucc) (P.t k.succ)) :
    evalAction P u τ = u k := by
  simp [evalAction, P.stepOfTime_eq_of_mem_Ico k hτ]

/-- Admissible population strategy profile $(u^\cdot_k)_{k=0}^{N-1}$ on $[0, 1)$ satisfying
Assumptions 2 and 3 (`\label{Sec_Model}`). -/
structure AdmissibleProfile (P : GameParams) where
  /-- Action vector $u^i \in \mathbb{R}^N$ of agent $i \in \mathbb{R}$. -/
  act : ℝ → Fin P.N → ℝ
  /-- Feasibility $u^i \in U = [u_m, u_M]^N$ for every $i \in [0, 1)$. -/
  mem_actionSpace : ∀ i ∈ Ico (0 : ℝ) 1, act i ∈ ActionSpace P
  /-- Borel measurability of $i \mapsto u^i$ (Assumption 3). -/
  measurable_act : Measurable act

/-- Mean population action $\tilde{u}_k = \int_{[0, 1)} u^i_k \, \mu(di)$ on interval $k$
(`\eqref{u_tilde}`). -/
noncomputable def meanAction (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) : ℝ :=
  ∫ i in Ico (0 : ℝ) 1, prof.act i k

/-- Definitional equality for `meanAction`. -/
lemma meanAction_def (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    meanAction P prof k = ∫ i in Ico (0 : ℝ) 1, prof.act i k := by
  rfl

/-- Integrated shifted mean action $\bar{u}_k = \int_{t_k}^{t_{k+1}} (\kappa + \tilde{u}(t)) \, dt
= \Delta t_k (\kappa + \tilde{u}_k)$ (`\eqref{u_bar_def}`). -/
noncomputable def ubarStep (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) : ℝ :=
  P.dt k * (P.κ + meanAction P prof k)

/-- Definitional equality for `ubarStep`. -/
lemma ubarStep_def (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    ubarStep P prof k = P.dt k * (P.κ + meanAction P prof k) := by
  rfl

/-- Strict positivity $\bar{u}_k > 0$ for every admissible profile. -/
lemma ubarStep_pos (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    0 < ubarStep P prof k := by
  have hnonneg : 0 ≤ meanAction P prof k := by
    refine setIntegral_nonneg measurableSet_Ico fun i hi ↦ ?_
    exact le_trans (le_of_lt P.hum) (prof.mem_actionSpace i hi k).1
  exact mul_pos (P.dt_pos k) (by linarith [P.hκ])

/-- Continuous-time mean population action $\tilde{u}(\tau) = \int_{[0, 1)} u^i(\tau) \, \mu(di)$
at time $\tau \in [0, T]$ (`\eqref{u_tilde}`). -/
noncomputable def meanActionAt (P : GameParams) (prof : AdmissibleProfile P) (τ : ℝ) : ℝ :=
  ∫ i in Ico (0 : ℝ) 1, evalAction P (prof.act i) τ

/-- Definitional equality for `meanActionAt`. -/
lemma meanActionAt_def (P : GameParams) (prof : AdmissibleProfile P) (τ : ℝ) :
    meanActionAt P prof τ = ∫ i in Ico (0 : ℝ) 1, evalAction P (prof.act i) τ := by
  rfl

/-- On $[t_k, t_{k+1})$, `meanActionAt P prof` equals the step mean `meanAction P prof k`. -/
lemma meanActionAt_eqOn_Ico (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    EqOn (meanActionAt P prof) (fun _ ↦ meanAction P prof k) (Ico (P.t k.castSucc) (P.t k.succ)) :=
  fun _ hτ ↦ setIntegral_congr_fun measurableSet_Ico fun i _ ↦
    evalAction_eq_of_mem_Ico P (prof.act i) k hτ

/-- Continuous-time shifted mean action $\bar{u}(\tau) = \kappa + \tilde{u}(\tau)$
(`\eqref{u_bar_def}`). -/
noncomputable def ubarAt (P : GameParams) (prof : AdmissibleProfile P) (τ : ℝ) : ℝ :=
  P.κ + meanActionAt P prof τ

/-- Definitional equality for `ubarAt`. -/
lemma ubarAt_def (P : GameParams) (prof : AdmissibleProfile P) (τ : ℝ) :
    ubarAt P prof τ = P.κ + meanActionAt P prof τ := by
  rfl

/-- On $[t_k, t_{k+1})$, `ubarAt P prof` equals the constant `P.κ + meanAction P prof k`. -/
lemma ubarAt_eqOn_Ico (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    EqOn (ubarAt P prof) (fun _ ↦ P.κ + meanAction P prof k)
      (Ico (P.t k.castSucc) (P.t k.succ)) := fun _ hτ ↦ by
  rw [ubarAt_def, meanActionAt_eqOn_Ico P prof k hτ]

/-- If `f` agrees with `g` on the open interval `(a, b)` (`a ≤ b`) and `g` is interval integrable
on `[a, b]`, then `f` is interval integrable on `[a, b]`. -/
lemma intervalIntegrable_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioo a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  refine hg.congr_fun_ae ?_
  have hne : ∀ᵐ τ ∂volume, τ ≠ b := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hne] with τ hτ hτb
  exact (hfg ⟨hτ.1, lt_of_le_of_ne hτ.2 hτb⟩).symm

/-- If `f` agrees with `g` on `(a, b)` (`a ≤ b`), then `∫ τ in a..b, f τ = ∫ τ in a..b, g τ`. -/
lemma intervalIntegral_congr_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioo a b)) :
    ∫ τ in a..b, f τ = ∫ τ in a..b, g τ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ τ ∂volume, τ ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with τ hτb hτ
  rw [uIoc_of_le hab] at hτ
  exact hfg ⟨hτ.1, lt_of_le_of_ne hτ.2 hτb⟩

/-- Any function interval-integrable on each subinterval `[t_k, t_{k+1}]` satisfies
$\int_0^T f(\tau)\,d\tau = \sum_{k=0}^{N-1} \int_{t_k}^{t_{k+1}} f(\tau)\,d\tau$. -/
lemma integral_eq_sum_intervalIntegral (P : GameParams) {f : ℝ → ℝ}
    (hf : ∀ k : Fin P.N, IntervalIntegrable f volume (P.t k.castSucc) (P.t k.succ)) :
    ∫ τ in (0 : ℝ)..P.T, f τ =
      ∑ k : Fin P.N, ∫ τ in (P.t k.castSucc)..(P.t k.succ), f τ := by
  have haux : ∀ (n : ℕ) (hn : n ≤ P.N),
      IntervalIntegrable f volume 0 (P.t ⟨n, Nat.lt_succ_of_le hn⟩) ∧
      ∫ τ in (0 : ℝ)..(P.t ⟨n, Nat.lt_succ_of_le hn⟩), f τ =
        ∑ k : Fin n,
          ∫ τ in (P.t (⟨k.1, lt_of_lt_of_le k.isLt hn⟩ : Fin P.N).castSucc)..
            (P.t (⟨k.1, lt_of_lt_of_le k.isLt hn⟩ : Fin P.N).succ), f τ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have ht0 : P.t ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := P.ht0
      rw [ht0]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      intro hn
      have hn' : n ≤ P.N := Nat.le_of_succ_le hn
      obtain ⟨hint_prev, hsum_prev⟩ := ih hn'
      let km : Fin P.N := ⟨n, hn⟩
      have hcast : km.castSucc = ⟨n, Nat.lt_succ_of_le hn'⟩ := rfl
      have hsucc : km.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      have hint_prev' : IntervalIntegrable f volume 0 (P.t km.castSucc) := by
        rwa [hcast]
      have hint_km : IntervalIntegrable f volume 0 (P.t km.succ) :=
        hint_prev'.trans (hf km)
      refine ⟨by rwa [← hsucc], ?_⟩
      rw [← hsucc, ← intervalIntegral.integral_add_adjacent_intervals hint_prev' (hf km),
        hcast, hsum_prev, Fin.sum_univ_castSucc]
      rfl
  have hN := (haux P.N le_rfl).2
  have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
  rw [htN_eq] at hN
  exact hN

/-- Stepwise integrated shifted mean action agrees with `\eqref{u_bar_def}` on `[t_k, t_{k+1}]`:
$\bar{u}_k = \int_{t_k}^{t_{k+1}} \bar{u}(\tau)\,d\tau$ (line 219). -/
lemma ubarStep_eq_integral_ubarAt (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    ubarStep P prof k = ∫ τ in (P.t k.castSucc)..(P.t k.succ), ubarAt P prof τ := by
  have hab : P.t k.castSucc ≤ P.t k.succ := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
  rw [intervalIntegral_congr_eqOn_Ioo hab (fun _ hτ ↦
    ubarAt_eqOn_Ico P prof k ⟨le_of_lt hτ.1, hτ.2⟩), intervalIntegral.integral_const,
    smul_eq_mul, ← P.dt_def]
  rfl

/-- Continuous-time mean-action payoff integral $\int_0^T u(\tau) \tilde{u}(\tau)\,d\tau$
equals $\sum_{k=0}^{N-1} \Delta t_k u_k \tilde{u}_k$. -/
lemma integral_evalAction_mul_meanActionAt (P : GameParams) (prof : AdmissibleProfile P)
    (u : Fin P.N → ℝ) :
    ∫ τ in (0 : ℝ)..P.T, evalAction P u τ * meanActionAt P prof τ =
      ∑ k : Fin P.N, P.dt k * (u k * meanAction P prof k) := by
  have heqOn : ∀ k : Fin P.N,
      EqOn (fun τ ↦ evalAction P u τ * meanActionAt P prof τ)
        (fun _ ↦ u k * meanAction P prof k) (Ioo (P.t k.castSucc) (P.t k.succ)) := by
    intro k τ hτ
    dsimp only
    have hτ' : τ ∈ Ico (P.t k.castSucc) (P.t k.succ) := ⟨le_of_lt hτ.1, hτ.2⟩
    rw [evalAction_eq_of_mem_Ico P u k hτ', meanActionAt_eqOn_Ico P prof k hτ']
  rw [integral_eq_sum_intervalIntegral P fun k ↦ intervalIntegrable_of_eqOn_Ioo
    (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k) intervalIntegrable_const]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_congr_eqOn_Ioo (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k),
    intervalIntegral.integral_const, smul_eq_mul, ← P.dt_def]

/-- Continuous-time desire-to-socialize integral $\int_0^T \kappa u(\tau)\,d\tau$
equals $\sum_{k=0}^{N-1} \Delta t_k \kappa u_k$. -/
lemma integral_evalAction_mul_kappa (P : GameParams) (u : Fin P.N → ℝ) :
    ∫ τ in (0 : ℝ)..P.T, P.κ * evalAction P u τ =
      ∑ k : Fin P.N, P.dt k * (P.κ * u k) := by
  have heqOn : ∀ k : Fin P.N,
      EqOn (fun τ ↦ P.κ * evalAction P u τ)
        (fun _ ↦ P.κ * u k) (Ioo (P.t k.castSucc) (P.t k.succ)) := by
    intro k τ hτ
    dsimp only
    rw [evalAction_eq_of_mem_Ico P u k ⟨le_of_lt hτ.1, hτ.2⟩]
  rw [integral_eq_sum_intervalIntegral P fun k ↦ intervalIntegrable_of_eqOn_Ioo
    (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k) intervalIntegrable_const]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_congr_eqOn_Ioo (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k),
    intervalIntegral.integral_const, smul_eq_mul, ← P.dt_def]

/-- Continuous-time shifted action integral $\int_0^T u(\tau) \bar{u}(\tau)\,d\tau$
equals $\sum_{k=0}^{N-1} u_k \bar{u}_k$ (`\eqref{nonlinear_costs}`). -/
lemma integral_evalAction_mul_ubarAt (P : GameParams) (prof : AdmissibleProfile P)
    (u : Fin P.N → ℝ) :
    ∫ τ in (0 : ℝ)..P.T, evalAction P u τ * ubarAt P prof τ =
      ∑ k : Fin P.N, u k * ubarStep P prof k := by
  have heqOn : ∀ k : Fin P.N,
      EqOn (fun τ ↦ evalAction P u τ * ubarAt P prof τ)
        (fun _ ↦ u k * (P.κ + meanAction P prof k)) (Ioo (P.t k.castSucc) (P.t k.succ)) := by
    intro k τ hτ
    dsimp only
    have hτ' : τ ∈ Ico (P.t k.castSucc) (P.t k.succ) := ⟨le_of_lt hτ.1, hτ.2⟩
    rw [evalAction_eq_of_mem_Ico P u k hτ', ubarAt_eqOn_Ico P prof k hτ']
  rw [integral_eq_sum_intervalIntegral P fun k ↦ intervalIntegrable_of_eqOn_Ioo
    (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k) intervalIntegrable_const]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_congr_eqOn_Ioo (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k),
    intervalIntegral.integral_const, smul_eq_mul, ← P.dt_def, ubarStep]
  ring

/-- Auxiliary individual cost function (`\eqref{AuxilCost}`):
$$\tilde{J}^i(u) = -b^i \exp\!\left(-r \sum_{k=0}^{N-1} u_k I^f_k\right)
  - \sum_{k=0}^{N-1} u_k \bar{u}_k.$$ -/
@[expose] noncomputable def auxCost {N : ℕ} (r b : ℝ) (ubar If u : Fin N → ℝ) : ℝ :=
  -b * Real.exp (-r * ∑ k : Fin N, u k * If k) - ∑ k : Fin N, u k * ubar k

/-- Definitional equality for `auxCost`. -/
lemma auxCost_def {N : ℕ} (r b : ℝ) (ubar If u : Fin N → ℝ) :
    auxCost r b ubar If u =
      -b * Real.exp (-r * ∑ k : Fin N, u k * If k) - ∑ k : Fin N, u k * ubar k :=
  rfl

/-- Original individual cost function (`\eqref{nonlinear_costs}`):
$$J^i(u) = G^i \left(1 - S^i(0) \exp\!\left(-r \sum_{k=0}^{N-1} u_k I^f_k\right)\right)
  - s^i \sum_{k=0}^{N-1} u_k \bar{u}_k.$$ -/
@[expose] noncomputable def playerCost {N : ℕ} (G s r S0 : ℝ) (ubar If u : Fin N → ℝ) : ℝ :=
  G * (1 - S0 * Real.exp (-r * ∑ k : Fin N, u k * If k)) - s * ∑ k : Fin N, u k * ubar k

/-- Definitional equality for `playerCost`. -/
lemma playerCost_def {N : ℕ} (G s r S0 : ℝ) (ubar If u : Fin N → ℝ) :
    playerCost G s r S0 ubar If u =
      G * (1 - S0 * Real.exp (-r * ∑ k : Fin N, u k * If k)) - s * ∑ k : Fin N, u k * ubar k :=
  rfl

/-- Exact affine relation $J^i(u) = G^i + s^i \tilde{J}^i(u)$ with $b^i = S^i(0) G^i / s^i$
(`s ≠ 0`). -/
lemma playerCost_eq_add_mul_auxCost {N : ℕ} {G s r S0 : ℝ} (hs : s ≠ 0)
    (ubar If u : Fin N → ℝ) :
    playerCost G s r S0 ubar If u = G + s * auxCost r (S0 * G / s) ubar If u := by
  simp only [playerCost, auxCost]
  field_simp [hs]
  ring

/-- Equivalence of minimizing $J^i$ over $U$ and minimizing $\tilde{J}^i$ over $U$
(`\eqref{aux_opt_pr}`). -/
lemma isMinOn_playerCost_iff_isMinOn_auxCost {N : ℕ} {G s r S0 : ℝ} (hs : 0 < s)
    {U : Set (Fin N → ℝ)} (ubar If u : Fin N → ℝ) :
    IsMinOn (playerCost G s r S0 ubar If) U u ↔
      IsMinOn (auxCost r (S0 * G / s) ubar If) U u := by
  simp only [isMinOn_iff, playerCost_eq_add_mul_auxCost (ne_of_gt hs)]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have h1 := h v hv
    have h2 : s * auxCost r (S0 * G / s) ubar If u ≤ s * auxCost r (S0 * G / s) ubar If v := by
      linarith
    exact (mul_le_mul_iff_of_pos_left hs).mp h2
  · have h1 := h v hv
    nlinarith

/-- Non-vacuity witness from Section 5.1 (`\label{Single_type_Num_sect}`): symmetric single-type
game with $M = 1$, $N = 13$, $r = 0.4$, $\alpha = 1/6$, $u_m = 0.4$, $u_M = 0.75$, $T = 13$,
$I_0 = 0.01$, $\kappa = 3$, and $b = 200$. -/
noncomputable def paperSymmetricParams : GameParams where
  M := 1
  N := 13
  hM := by decide
  hN := by decide
  r := 2 / 5
  κ := 3
  u_m := 2 / 5
  u_M := 3 / 4
  T := 13
  hr := by norm_num
  hκ := by norm_num
  hum := by norm_num
  hu_lt := by norm_num
  huM := by norm_num
  hT := by norm_num
  t := fun k ↦ (k : ℝ)
  ht0 := by norm_num
  htN := by norm_num
  ht_strictMono := fun a b hab ↦ Nat.cast_lt.mpr hab
  ibar := fun j ↦ (j : ℝ)
  hibar0 := by norm_num
  hibarM := by norm_num
  hibar_strictMono := fun a b hab ↦ Nat.cast_lt.mpr hab
  S0 := fun _ ↦ 99 / 100
  I0 := fun _ ↦ 1 / 100
  hS0_pos := fun _ ↦ by norm_num
  hI0_nonneg := fun _ ↦ by norm_num
  hSI0_le := fun _ ↦ by norm_num
  G := fun _ ↦ 20000 / 99
  s := fun _ ↦ 1
  α := fun _ ↦ 1 / 6
  hG_pos := fun _ ↦ by norm_num
  hs_pos := fun _ ↦ by norm_num
  hα_pos := fun _ ↦ by norm_num
  hb_strictMono := fun a b hab ↦ by
    have : a = b := Subsingleton.elim a b
    exact absurd this (ne_of_lt hab)

/-- Non-vacuity witness from Section 5.2 (`\label{Many_type_Num_sect}`): six-type game with
$M = 6$, $N = 52$, $G = (100, 200, 400, 800, 1600, 3200)$, $s = 1$, $I_0 = 10^{-4}$, $u_M = 0.8$. -/
noncomputable def paperSixTypeParams : GameParams where
  M := 6
  N := 52
  hM := by decide
  hN := by decide
  r := 2 / 5
  κ := 3
  u_m := 2 / 5
  u_M := 4 / 5
  T := 52
  hr := by norm_num
  hκ := by norm_num
  hum := by norm_num
  hu_lt := by norm_num
  huM := by norm_num
  hT := by norm_num
  t := fun k ↦ (k : ℝ)
  ht0 := by norm_num
  htN := by norm_num
  ht_strictMono := fun a b hab ↦ Nat.cast_lt.mpr hab
  ibar := ![0, 1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10, 1]
  hibar0 := by norm_num
  hibarM := by norm_num
  hibar_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  S0 := fun _ ↦ 9999 / 10000
  I0 := fun _ ↦ 1 / 10000
  hS0_pos := fun _ ↦ by norm_num
  hI0_nonneg := fun _ ↦ by norm_num
  hSI0_le := fun _ ↦ by norm_num
  G := ![100, 200, 400, 800, 1600, 3200]
  s := fun _ ↦ 1
  α := fun _ ↦ 1 / 6
  hG_pos := fun j ↦ by fin_cases j <;> norm_num
  hs_pos := fun _ ↦ by norm_num
  hα_pos := fun _ ↦ by norm_num
  hb_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

end

end Papers.arxiv_2105_12431
