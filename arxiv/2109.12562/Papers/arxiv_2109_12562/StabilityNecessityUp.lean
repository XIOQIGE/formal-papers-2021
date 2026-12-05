module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilityNecessity
public import Papers.arxiv_2109_12562.StabilityNecessityDown

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2109_12562.StabilitySufficiency
import Papers.arxiv_2109_12562.StabilitySufficiencyAux

/-!
# Stability Necessity: Uplink and Combined Necessary Conditions

Proves the general causal-policy uplink necessary condition `necessary_uplink_of_isMeanSquareStable`
and the combined bottleneck condition `necessary_stability_condition_repaired` for
`arXiv:2109.12562v5` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2109.12562».necessary_uplink_of_isMeanSquareStable`
- `Papers.«arxiv-2109.12562».necessary_stability_condition_repaired`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  Section III, Theorem 1(b), uplink and combined necessity bounds (detailed proof deferred to [28]
  in `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Uplink necessary condition (`necessary_uplink_of_isMeanSquareStable`) -/

section UplinkNecessity

private noncomputable def truncRun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (t₀ : ℕ) (ω : Ω) (k : ℕ) : SimState net :=
  simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
    (fun t j ↦ if decide (j ≠ i ∨ t < t₀) then R.w j t ω else 0)
    (fun t j ↦ if decide (j ≠ i ∨ t < t₀) then R.v j (t + 1) ω else 0)
    (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω) k

private def upEvent {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r j : ℕ) : Set Ω :=
  if j = 0 then {ω | lastTrueOpt (fun t ↦ clBeta π R xhat0 buf0 i t ω) r = none}
  else {ω | lastTrueOpt (fun t ↦ clBeta π R xhat0 buf0 i t ω) r = some (j - 1)}

private lemma upEvent_succ {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {r j : ℕ} (hjr : j ≤ r) :
    upEvent π R xhat0 buf0 i (r + 1) j =
      upEvent π R xhat0 buf0 i r j ∩ {ω | clBeta π R xhat0 buf0 i r ω = false} := by
  ext ω; simp only [upEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [↓reduceIte, lastTrueOpt_none_iff]
    refine ⟨fun h ↦ ⟨fun a ha ↦ h a (Nat.lt_succ_of_lt ha), h r (Nat.lt_succ_self r)⟩,
      fun ⟨h1, h2⟩ a ha ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl <;> [exact h1 a hlt; exact h2]
  · simp only [hj0, ↓reduceIte, lastTrueOpt_some_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨by omega, h1, fun a ha1 ha2 ↦ h2 a ha1 (Nat.lt_succ_of_lt ha2)⟩,
        h2 r (by omega) (Nat.lt_succ_self r)⟩,
      fun ⟨⟨ha0, h1, h2⟩, hr⟩ ↦ ⟨by omega, h1, fun a ha1 ha2 ↦ ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha2 with hlt | rfl <;> [exact h2 a ha1 hlt; exact hr]

private lemma upEvent_factors_past {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r j : ℕ) :
    ∃ A : Set ((idx : pastShockIndices net r) → WncsShockType net idx.1),
      MeasurableSet A ∧
        upEvent π R xhat0 buf0 i r j = shockRestr R (pastShockIndices net r) ⁻¹' A := by
  have hβ : ∀ t : Fin r, ∃ f : ((idx : pastShockIndices net r) → WncsShockType net idx.1) → Bool,
      Measurable f ∧ (fun ω ↦ clBeta π R xhat0 buf0 i t.1 ω) =
        f ∘ shockRestr R (pastShockIndices net r) := fun t ↦
    clBeta_factors_of_mem π R xhat0 buf0 (pastShockIndices_mono net (Nat.le_of_lt t.2))
      (fun m ↦ mem_pastShockIndices_chS m i t.2)
  choose fb hfb_m hfb_eq using hβ
  have hfb_pw : ∀ (t : Fin r) (ω : Ω),
      clBeta π R xhat0 buf0 i t.1 ω = fb t (shockRestr R (pastShockIndices net r) ω) :=
    fun t ω ↦ congrFun (hfb_eq t) ω
  let vec : ((idx : pastShockIndices net r) → WncsShockType net idx.1) → Fin r → Bool :=
    fun p t ↦ fb t p
  have hvec : Measurable vec := Measurable.of_eval fun t ↦ hfb_m t
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨vec ⁻¹' {b | ∀ t : Fin r, b t = false}, hvec .of_discrete, ?_⟩
    ext ω; simp only [upEvent, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, vec]
    refine ⟨fun h t ↦ ?_, fun h t ht ↦ ?_⟩
    · rw [← hfb_pw t ω]; exact h t.1 t.2
    · have h1 := h ⟨t, ht⟩; rw [← hfb_pw ⟨t, ht⟩ ω] at h1; exact h1
  · by_cases hjr : j ≤ r
    · let s₀ : Fin r := ⟨j - 1, by omega⟩
      refine ⟨vec ⁻¹' {b | b s₀ = true ∧ ∀ t : Fin r, s₀.1 < t.1 → b t = false},
        hvec .of_discrete, ?_⟩
      ext ω; simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, vec]
      refine ⟨fun ⟨_, hs, hno⟩ ↦ ⟨?_, fun t ht ↦ ?_⟩,
        fun ⟨hs, hno⟩ ↦ ⟨by omega, ?_, fun t ht1 ht2 ↦ ?_⟩⟩
      · rw [← hfb_pw s₀ ω]; exact hs
      · rw [← hfb_pw t ω]; exact hno t.1 ht t.2
      · rw [← hfb_pw s₀ ω] at hs; exact hs
      · have h1 := hno ⟨t, ht2⟩ ht1; rw [← hfb_pw ⟨t, ht2⟩ ω] at h1; exact h1
    · refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext ω; simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_empty_iff_false,
        Set.mem_preimage, Set.mem_ofPred_eq, iff_false, not_and]
      intro h _; omega

private lemma upEvent_pairwiseDisjoint {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (upEvent π R xhat0 buf0 i r) := by
  intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
  dsimp only [upEvent, Set.mem_ofPred_eq] at ha hb
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · exact hab (ha0.trans hb0.symm)
  · simp only [ha0, hb0, ↓reduceIte] at ha hb
    change lastTrueOpt _ r = none at ha; change lastTrueOpt _ r = some _ at hb
    rw [ha] at hb; cases hb
  · simp only [ha0, hb0, ↓reduceIte] at ha hb
    change lastTrueOpt _ r = some _ at ha; change lastTrueOpt _ r = none at hb
    rw [ha] at hb; cases hb
  · simp only [ha0, hb0, ↓reduceIte] at ha hb
    change lastTrueOpt _ r = some _ at ha; change lastTrueOpt _ r = some _ at hb
    have heq := Option.some.inj (ha.symm.trans hb)
    exact hab (by omega)

private lemma upEvent_sum_prob {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r : ℕ) :
    ∑ j ∈ Finset.Icc 0 r, P.real (upEvent π R xhat0 buf0 i r j) = 1 := by
  have := R.hProb
  have hnull : ∀ j ∈ Finset.Icc 0 r, NullMeasurableSet (upEvent π R xhat0 buf0 i r j) P :=
    fun j _ ↦ nullMeasurableSet_of_setFactors (upEvent_factors_past π R xhat0 buf0 i r j)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 r : Set ℕ) (upEvent π R xhat0 buf0 i r) :=
    (upEvent_pairwiseDisjoint π R xhat0 buf0 i r).subset (Set.subset_univ _)
  have huniv : Set.univ ⊆ ⋃ j ∈ Finset.Icc 0 r, upEvent π R xhat0 buf0 i r j := by
    intro ω _
    cases hopt : lastTrueOpt (fun t ↦ clBeta π R xhat0 buf0 i t ω) r with
    | none => exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le r⟩,
        by simp [upEvent, hopt]⟩
    | some s =>
      obtain ⟨hsr, _, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hopt
      exact Set.mem_iUnion₂.mpr ⟨s + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        by simp [upEvent, hopt]⟩
  have hsum := setIntegral_eq_sum_inter hnull hdisj MeasurableSet.univ.nullMeasurableSet huniv
    (integrable_const (1 : ℝ))
  simp only [Set.univ_inter, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] at hsum
  exact hsum.symm

private lemma upEvent_shrink_pow {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {j m k : ℕ} (hjm : j ≤ m) (hmk : m ≤ k) :
    (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun f ↦ net.xiSBar f i)) ^ (k - m) *
        P.real (upEvent π R xhat0 buf0 i m j) ≤
      P.real (upEvent π R xhat0 buf0 i k j) := by
  let ξs := Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun f ↦ net.xiSBar f i)
  have hξs_nn : 0 ≤ ξs := Finset.le_inf' _ _ fun f _ ↦ (net.xiSBar_mem_Icc f i).1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := shrink_uplink_step π R xhat0 buf0 i (m + d)
      (upEvent_factors_past π R xhat0 buf0 i (m + d) j)
    rw [← upEvent_succ π R xhat0 buf0 i (by omega)] at hstep
    rw [← add_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hξs_nn).trans hstep

private noncomputable def truncShockSet (net : WncsNetwork) (i : Fin net.N) (t₀ k : ℕ) :
    Finset (WncsShockIdx net.N net.M) := by
  classical
  exact pastShockIndices net k \
    ((Finset.Ico t₀ k).image (fun m ↦ (Sum.inr (Sum.inl (i, m)) : WncsShockIdx net.N net.M)) ∪
     (Finset.Ico t₀ k).image (fun m ↦ (Sum.inr (Sum.inr (Sum.inl (i, m))) :
       WncsShockIdx net.N net.M)))

private lemma mem_truncShockSet_iff (net : WncsNetwork) (i : Fin net.N) (t₀ k : ℕ)
    (x : WncsShockIdx net.N net.M) :
    x ∈ truncShockSet net i t₀ k ↔
      x ∈ pastShockIndices net k ∧
        (∀ m ∈ Finset.Ico t₀ k, x ≠ Sum.inr (Sum.inl (i, m))) ∧
        (∀ m ∈ Finset.Ico t₀ k, x ≠ Sum.inr (Sum.inr (Sum.inl (i, m)))) := by
  classical
  unfold truncShockSet
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or, not_exists]
  exact ⟨fun ⟨hx, hw, hv⟩ ↦
      ⟨hx, fun m hm h ↦ hw m ⟨hm, h.symm⟩, fun m hm h ↦ hv m ⟨hm, h.symm⟩⟩,
    fun ⟨hx, hw, hv⟩ ↦
      ⟨hx, fun m ⟨hm, h⟩ ↦ hw m hm h.symm, fun m ⟨hm, h⟩ ↦ hv m hm h.symm⟩⟩

private lemma mem_truncShockSet_init (net : WncsNetwork) (i : Fin net.N) (t₀ k : ℕ) :
    (Sum.inl () : WncsShockIdx net.N net.M) ∈ truncShockSet net i t₀ k :=
  (mem_truncShockSet_iff net i t₀ k _).mpr
    ⟨mem_pastShockIndices_init net k, fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩

private lemma mem_truncShockSet_w {net : WncsNetwork} {i j : Fin net.N} {t₀ t k : ℕ}
    (htk : t < k) (hmask : decide (j ≠ i ∨ t < t₀) = true) :
    (Sum.inr (Sum.inl (j, t)) : WncsShockIdx net.N net.M) ∈ truncShockSet net i t₀ k := by
  simp only [decide_eq_true_eq] at hmask
  refine (mem_truncShockSet_iff net i t₀ k _).mpr
    ⟨mem_pastShockIndices_w j htk, fun m hm h ↦ ?_, fun _ _ h ↦ (by cases h)⟩
  cases h; rcases hmask with hji | hlt
  · exact hji rfl
  · exact (Finset.mem_Ico.mp hm).1.not_gt hlt

private lemma mem_truncShockSet_v {net : WncsNetwork} {i j : Fin net.N} {t₀ t k : ℕ}
    (htk : t < k) (hmask : decide (j ≠ i ∨ t < t₀) = true) :
    (Sum.inr (Sum.inr (Sum.inl (j, t))) : WncsShockIdx net.N net.M) ∈
      truncShockSet net i t₀ k := by
  simp only [decide_eq_true_eq] at hmask
  refine (mem_truncShockSet_iff net i t₀ k _).mpr
    ⟨mem_pastShockIndices_v j htk, fun _ _ h ↦ (by cases h), fun m hm h ↦ ?_⟩
  cases h; rcases hmask with hji | hlt
  · exact hji rfl
  · exact (Finset.mem_Ico.mp hm).1.not_gt hlt

private lemma mem_truncShockSet_chS (net : WncsNetwork) (i : Fin net.N) (m : Fin net.M)
    (j : Fin net.N) {t₀ t k : ℕ} (htk : t < k) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))) : WncsShockIdx net.N net.M) ∈
      truncShockSet net i t₀ k :=
  (mem_truncShockSet_iff net i t₀ k _).mpr
    ⟨mem_pastShockIndices_chS m j htk, fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩

private lemma mem_truncShockSet_chC (net : WncsNetwork) (i : Fin net.N) (m : Fin net.M)
    (j : Fin net.N) {t₀ t k : ℕ} (htk : t < k) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))) : WncsShockIdx net.N net.M) ∈
      truncShockSet net i t₀ k :=
  (mem_truncShockSet_iff net i t₀ k _).mpr
    ⟨mem_pastShockIndices_chC m j htk, fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩

private lemma notMem_truncShockSet_w {net : WncsNetwork} (i : Fin net.N) {t₀ m k : ℕ}
    (hm1 : t₀ ≤ m) (hm2 : m < k) :
    (Sum.inr (Sum.inl (i, m)) : WncsShockIdx net.N net.M) ∉ truncShockSet net i t₀ k :=
  fun h ↦ ((mem_truncShockSet_iff net i t₀ k _).mp h).2.1 m (Finset.mem_Ico.mpr ⟨hm1, hm2⟩) rfl

private lemma memLp_truncRun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (t₀ t : ℕ) :
    (∀ i' j, MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω t).x i' j) 2 P) ∧
    (∀ i' j, MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω t).xs i' j) 2 P) ∧
    (∀ i' j, MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω t).xhat i' j) 2 P) ∧
    (∀ i' r j, MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω t).bufPrev i' r j) 2 P) := by
  have := R.hProb
  let maskW : ℕ → Fin net.N → Bool := fun s i' ↦ decide (i' ≠ i ∨ s < t₀)
  let maskV : ℕ → Fin net.N → Bool := fun s i' ↦ decide (i' ≠ i ∨ s < t₀)
  let act (s : ℕ) (ω : Ω) : SchedAction net.N net.M :=
    π.choose s fun a : Fin s ↦ (truncRun π R xhat0 buf0 i t₀ ω s).obs a
  let beta (s : ℕ) (i' : Fin net.N) (ω : Ω) : Bool :=
    match (act s ω).uplinkFreq i' with | some m => R.chS m i' s ω | none => false
  let gamma (s : ℕ) (i' : Fin net.N) (ω : Ω) : Bool :=
    match (act s ω).downlinkFreq i' with | some m => R.chC m i' s ω | none => false
  have hobs_aem : ∀ s, AEMeasurable (fun ω (a : Fin s) ↦
      (truncRun π R xhat0 buf0 i t₀ ω s).obs a) P := fun s ↦ by
    obtain ⟨_, fobs, hfobs, hfEq⟩ := maskedSimRun_x_obs_factors π R xhat0 buf0 i s
      (pastShockIndices net s) maskW maskV (mem_pastShockIndices_init net s)
      (fun _ ht j _ ↦ mem_pastShockIndices_w j ht) (fun _ ht j _ ↦ mem_pastShockIndices_v j ht)
      (fun _ ht m j ↦ mem_pastShockIndices_chS m j ht)
      (fun _ ht m j ↦ mem_pastShockIndices_chC m j ht)
    change AEMeasurable (fun ω ↦ (fun ω (a : Fin s) ↦
      (truncRun π R xhat0 buf0 i t₀ ω s).obs a) ω) P
    dsimp only [truncRun, maskW, maskV]; rw [hfEq]
    exact hfobs.comp_aemeasurable (aemeasurable_shockRestr R _)
  have hact_aem : ∀ s, let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
      AEMeasurable (act s) P := fun s ↦ by
    let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
    let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
    have hm : Measurable (fun h : Fin s → ControllerObs net ↦ π.choose s h) :=
      measurable_to_countable fun h ↦ π.measurable_choose s (π.choose s h)
    exact hm.comp_aemeasurable (hobs_aem s)
  have hlink_aem : ∀ (freq : SchedAction net.N net.M → Fin net.N → Option (Fin net.M))
      (ch : Fin net.M → Fin net.N → ℕ → Ω → Bool)
      (hch : ∀ m i' s, Measurable (ch m i' s)) (s : ℕ) (i' : Fin net.N),
      AEMeasurable (fun ω ↦ match freq (act s ω) i' with
        | some m => ch m i' s ω | none => false) P := by
    intro freq ch hch s i'
    let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
    let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
    let ψ : SchedAction net.N net.M × (Fin net.M → Bool) → Bool := fun p ↦
      match freq p.1 i' with | some m => p.2 m | none => false
    have hψ : Measurable ψ := Measurable.of_discrete
    exact hψ.comp_aemeasurable ((hact_aem s).prodMk (AEMeasurable.of_eval fun m ↦
      (hch m i' s).aemeasurable))
  have hmem_ite : ∀ {b : Ω → Bool} {f g : Ω → ℝ}, AEMeasurable b P →
      MemLp f 2 P → MemLp g 2 P → MemLp (fun ω ↦ if b ω then f ω else g ω) 2 P := by
    intro b f g hb hf hg
    have hae : AEStronglyMeasurable (fun ω ↦ if b ω then f ω else g ω) P := by
      have heq : (fun ω ↦ if b ω then f ω else g ω) =
          fun ω ↦ (if b ω then (1 : ℝ) else 0) * f ω + (if b ω then (0 : ℝ) else 1) * g ω := by
        ext ω; cases b ω <;> simp
      rw [heq]
      refine ((Measurable.ite (measurableSet_singleton true) measurable_const
        measurable_const).comp_aemeasurable hb |>.aestronglyMeasurable.mul
        hf.aestronglyMeasurable).add ?_
      exact ((Measurable.ite (measurableSet_singleton true) measurable_const
        measurable_const).comp_aemeasurable hb |>.aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
    refine (hf.norm.add hg.norm).mono' hae (Eventually.of_forall fun ω ↦ ?_)
    cases b ω <;> simp
  induction t with
  | zero =>
    dsimp only [truncRun]; simp only [simRun_zero]
    have hx0 : ∀ i' j, MemLp (fun ω ↦ R.x0 i' ω j) 2 P :=
      fun i' j ↦ memLp_x0_of_init R hInit i' j
    refine ⟨hx0, fun i' j ↦ (hx0 i' j).sub (R.hes0_L2 i' j),
      fun i' j ↦ memLp_const _, fun i' r j ↦ memLp_const _⟩
  | succ t ih =>
    obtain ⟨hxk, hxsk, hxhatk, hbufk⟩ := ih
    have hgamma : ∀ i', AEMeasurable (gamma t i') P :=
      fun i' ↦ hlink_aem SchedAction.downlinkFreq R.chC R.hchC_meas t i'
    have hbeta : ∀ i', AEMeasurable (beta t i') P :=
      fun i' ↦ hlink_aem SchedAction.uplinkFreq R.chS R.hchS_meas t i'
    have hbufNext : ∀ i' r j,
        MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i' r j) 2 P := by
      intro i' r j
      have hite : (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i' r j) =
          fun ω ↦ if gamma t i' ω then
            predictiveCmd (net.plants i') ((truncRun π R xhat0 buf0 i t₀ ω t).xhat i') r j
          else
            shiftBuffer (net.plants i') ((truncRun π R xhat0 buf0 i t₀ ω t).bufPrev i') r j := by
        ext ω; dsimp only [truncRun]; rw [simRun_succ, simStep_def]; dsimp only
        rw [apply_ite (fun f : Fin (net.plants i').v → Fin (net.plants i').m → ℝ ↦ f r j)]; rfl
      rw [hite]; refine hmem_ite (hgamma i') ?_ ?_
      · simpa [predictiveCmd_apply] using memLp_mulVec
          ((net.plants i').Ktilde * (net.plants i').phi ^ (r : ℕ)) (hxhatk i') j
      · simp only [shiftBuffer_apply]; split_ifs with hr
        · exact hbufk i' ⟨(r : ℕ) + 1, hr⟩ j
        · exact memLp_const 0
    have huNext : ∀ i' j,
        MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
          ⟨0, (net.plants i').hv⟩ j) 2 P := fun i' j ↦ hbufNext i' ⟨0, (net.plants i').hv⟩ j
    have hxNext : ∀ i' j, MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).x i' j) 2 P := by
      intro i' j
      have heq : (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).x i' j) = fun ω ↦
          ((net.plants i').A *ᵥ (truncRun π R xhat0 buf0 i t₀ ω t).x i' +
            (net.plants i').B *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
              ⟨0, (net.plants i').hv⟩ +
            if maskW t i' then R.w i' t ω else 0) j := by
        ext ω; dsimp only [truncRun, maskW]; simp only [simRun_succ, simStep_def]
      rw [heq]
      have hw : MemLp (fun ω ↦ (if maskW t i' then R.w i' t ω else 0) j) 2 P := by
        by_cases hm : maskW t i' = true
        · simp only [hm, ↓reduceIte]; exact R.memLp_w i' t j
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]; exact memLp_const 0
      exact ((memLp_mulVec (net.plants i').A (hxk i') j).add
        (memLp_mulVec (net.plants i').B (huNext i') j)).add hw
    have hxhatNext : ∀ i' j,
        MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).xhat i' j) 2 P := by
      intro i' j
      have heq : (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).xhat i' j) =
          fun ω ↦ if beta t i' ω then
            ((net.plants i').A *ᵥ (truncRun π R xhat0 buf0 i t₀ ω t).xs i' +
              (net.plants i').B *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
                ⟨0, (net.plants i').hv⟩) j
          else ((net.plants i').A *ᵥ (truncRun π R xhat0 buf0 i t₀ ω t).xhat i' +
              (net.plants i').B *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
                ⟨0, (net.plants i').hv⟩) j := by
        ext ω; dsimp only [truncRun]; simp only [simRun_succ, simStep_def]
        rw [apply_ite (fun v : Fin (net.plants i').n → ℝ ↦ v j)]; rfl
      rw [heq]
      exact hmem_ite (hbeta i')
        ((memLp_mulVec (net.plants i').A (hxsk i') j).add
          (memLp_mulVec (net.plants i').B (huNext i') j))
        ((memLp_mulVec (net.plants i').A (hxhatk i') j).add
          (memLp_mulVec (net.plants i').B (huNext i') j))
    have hxsNext : ∀ i' j,
        MemLp (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).xs i' j) 2 P := by
      intro i' j
      have hxPred : ∀ r, MemLp (fun ω ↦ ((net.plants i').A *ᵥ
          (truncRun π R xhat0 buf0 i t₀ ω t).xs i' + (net.plants i').B *ᵥ
          (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i' ⟨0, (net.plants i').hv⟩) r) 2 P :=
        fun r ↦ (memLp_mulVec (net.plants i').A (hxsk i') r).add
          (memLp_mulVec (net.plants i').B (huNext i') r)
      have hy : ∀ r, MemLp (fun ω ↦ ((net.plants i').C *ᵥ
          (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).x i' +
          if maskV t i' then R.v i' (t + 1) ω else 0) r) 2 P :=
        fun r ↦ (memLp_mulVec (net.plants i').C (hxNext i') r).add (by
          by_cases hm : maskV t i' = true
          · simp only [hm, ↓reduceIte]; exact R.memLp_v i' (t + 1) r
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]; exact memLp_const 0)
      have heq : (fun ω ↦ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).xs i' j) = fun ω ↦
          (((net.plants i').A *ᵥ (truncRun π R xhat0 buf0 i t₀ ω t).xs i' +
            (net.plants i').B *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
              ⟨0, (net.plants i').hv⟩) +
            (net.plants i').steadyGain *ᵥ
              (((net.plants i').C *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).x i' +
                if maskV t i' then R.v i' (t + 1) ω else 0) -
               (net.plants i').C *ᵥ ((net.plants i').A *ᵥ (truncRun π R xhat0 buf0 i t₀ ω t).xs i' +
                 (net.plants i').B *ᵥ (truncRun π R xhat0 buf0 i t₀ ω (t + 1)).bufPrev i'
                   ⟨0, (net.plants i').hv⟩))) j := by
        ext ω; dsimp only [truncRun, maskV, maskW]; simp only [simRun_succ, simStep_def]
      rw [heq]
      exact (hxPred j).add (memLp_mulVec (net.plants i').steadyGain
        (fun r ↦ (hy r).sub (memLp_mulVec (net.plants i').C hxPred r)) j)
    exact ⟨hxNext, hxsNext, hxhatNext, hbufNext⟩

private lemma uplink_trunc_eq {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k j : ℕ) (hjk : j ≤ k) (ω : Ω) :
    let t₀ := j - 1
    let run t := simRun net π xhat0 buf0 (fun j' ↦ (R.x0 j' ω, R.es0 j' ω))
      (fun s j' ↦ R.w j' s ω) (fun s j' ↦ R.v j' (s + 1) ω)
      (fun s m j' ↦ R.chS m j' s ω) (fun s m j' ↦ R.chC m j' s ω) t
    let trun := truncRun π R xhat0 buf0 i t₀ ω
    let P_trun : Prop := if j = 0 then ∀ r < k, ((trun k).obs r i).1 = false
      else ((trun k).obs t₀ i).1 = true ∧ ∀ r, t₀ < r → r < k → ((trun k).obs r i).1 = false
    (ω ∈ upEvent π R xhat0 buf0 i k j ↔ P_trun) ∧
    (ω ∈ upEvent π R xhat0 buf0 i k j →
      (run k).x i = (trun k).x i +
        ∑ m ∈ Finset.Ico t₀ k, (net.plants i).A ^ (k - 1 - m) *ᵥ R.w i m ω) := by
  dsimp only
  let t₀ := j - 1
  let run t := simRun net π xhat0 buf0 (fun j' ↦ (R.x0 j' ω, R.es0 j' ω))
    (fun s j' ↦ R.w j' s ω) (fun s j' ↦ R.v j' (s + 1) ω)
    (fun s m j' ↦ R.chS m j' s ω) (fun s m j' ↦ R.chC m j' s ω) t
  let trun t := truncRun π R xhat0 buf0 i t₀ ω t
  have hprefix : ∀ t ≤ t₀, run t = trun t := fun t ht ↦
    simRun_congr net π xhat0 buf0 _ _ _ _ _ _ _ _ _ _ rfl
      (fun s hs ↦ by ext i'; simp [decide_eq_true (Or.inr (lt_of_lt_of_le hs ht))])
      (fun s hs ↦ by ext i'; simp [decide_eq_true (Or.inr (lt_of_lt_of_le hs ht))])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hinv_step : ∀ (t : ℕ),
      (∀ s < t, (run t).obs s = (trun t).obs s) →
      (run t).xhat = (trun t).xhat → (run t).bufPrev = (trun t).bufPrev →
      (∀ i' ≠ i, (run t).x i' = (trun t).x i' ∧ (run t).xs i' = (trun t).xs i') →
      (t < t₀ ∨ (t = t₀ ∧ j ≠ 0) ∨ clBeta π R xhat0 buf0 i t ω = false) →
      (∀ s < t + 1, (run (t + 1)).obs s = (trun (t + 1)).obs s) ∧
      (run (t + 1)).xhat = (trun (t + 1)).xhat ∧
      (run (t + 1)).bufPrev = (trun (t + 1)).bufPrev ∧
      (∀ i' ≠ i, (run (t + 1)).x i' = (trun (t + 1)).x i' ∧
        (run (t + 1)).xs i' = (trun (t + 1)).xs i') ∧
      ((run (t + 1)).x i - (trun (t + 1)).x i =
        (net.plants i).A *ᵥ ((run t).x i - (trun t).x i) +
          if t < t₀ then 0 else R.w i t ω) := by
    intro t hobs hxhat hbuf hother hxs_ok
    have hrun1 : run (t + 1) = simStep net π t (run t) (fun m j' ↦ R.chS m j' t ω)
        (fun m j' ↦ R.chC m j' t ω) (fun j' ↦ R.w j' t ω) (fun j' ↦ R.v j' (t + 1) ω) :=
      simRun_succ _ _ _ _ _ _ _ _ _ _
    have htrun1 : trun (t + 1) = simStep net π t (trun t) (fun m j' ↦ R.chS m j' t ω)
        (fun m j' ↦ R.chC m j' t ω)
        (fun j' ↦ if decide (j' ≠ i ∨ t < t₀) then R.w j' t ω else 0)
        (fun j' ↦ if decide (j' ≠ i ∨ t < t₀) then R.v j' (t + 1) ω else 0) :=
      simRun_succ _ _ _ _ _ _ _ _ _ _
    have hact : π.choose t (fun s : Fin t ↦ (run t).obs s) =
        π.choose t (fun s : Fin t ↦ (trun t).obs s) := by
      congr 1; funext s; exact hobs s.1 s.2
    have hact_cl :
        π.choose t (fun s : Fin t ↦ (run t).obs s) = clAction π R xhat0 buf0 t ω := by
      rw [clAction_def]; congr 1; funext s
      exact (simRun_eq_closedLoop π R xhat0 buf0 ω t).2.2.2.1 s.1 s.2
    have hbuf_eq : (run (t + 1)).bufPrev = (trun (t + 1)).bufPrev := by
      ext i' r a
      rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
      rw [← hact, hxhat, hbuf]
    have hx_other : ∀ i' ≠ i, (run (t + 1)).x i' = (trun (t + 1)).x i' := by
      intro i' hi'
      rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
      simp only [decide_eq_true (Or.inl hi'), ↓reduceIte]
      rw [← hact, (hother i' hi').1, hbuf, hxhat]
    have hxs_other : ∀ i' ≠ i, (run (t + 1)).xs i' = (trun (t + 1)).xs i' := by
      intro i' hi'
      rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
      simp only [decide_eq_true (Or.inl hi'), ↓reduceIte]
      rw [← hact, hxhat, hbuf, (hother i' hi').1, (hother i' hi').2]
    have hxs_if : (if clBeta π R xhat0 buf0 i t ω then (run t).xs i else 0) =
        (if clBeta π R xhat0 buf0 i t ω then (trun t).xs i else 0) ∧
        (if clBeta π R xhat0 buf0 i t ω then (net.plants i).A *ᵥ (run t).xs i
          else (net.plants i).A *ᵥ (run t).xhat i) =
        (if clBeta π R xhat0 buf0 i t ω then (net.plants i).A *ᵥ (trun t).xs i
          else (net.plants i).A *ᵥ (trun t).xhat i) := by
      rcases hxs_ok with hlt | ⟨rfl, _⟩ | hfalse
      · have heq := hprefix t (by omega); simp [heq]
      · have heq := hprefix t₀ le_rfl; simp [heq]
      · simp [hfalse, hxhat]
    have hact_tr : (π.choose t fun s : Fin t ↦ (trun t).obs s) =
        clAction π R xhat0 buf0 t ω :=
      hact.symm.trans hact_cl
    refine ⟨fun s hs ↦ ?_, ?_, hbuf_eq, fun i' hi' ↦ ⟨hx_other i' hi', hxs_other i' hi'⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
        simp only [hlt.ne, ↓reduceIte, hobs s hlt]
      · rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
        simp only [↓reduceIte, hact_cl, hact_tr]; funext i'
        by_cases hi' : i' = i
        · subst hi'
          have hxs1 := hxs_if.1
          rw [clBeta_def] at hxs1
          cases hup : (clAction π R xhat0 buf0 s ω).uplinkFreq i' with
          | none => simp only [hup] at hxs1 ⊢; simp
          | some m =>
            simp only [hup] at hxs1 ⊢
            exact Prod.ext rfl (Prod.ext rfl hxs1)
        · rw [(hother i' hi').2]
    · ext i' a
      rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
      simp only [hact_cl, hact_tr, hbuf, hxhat]
      by_cases hi' : i' = i
      · subst hi'
        have hxs2 := hxs_if.2
        rw [clBeta_def] at hxs2
        cases hup : (clAction π R xhat0 buf0 t ω).uplinkFreq i' with
        | none => simp only [hup] at hxs2 ⊢; simp
        | some m =>
          simp only [hup] at hxs2 ⊢
          by_cases hch : R.chS m i' t ω = true
          · simp only [hch, ↓reduceIte, Pi.add_apply]; congr 1
            simpa [hch] using congrFun hxs2 a
          · simp [hch]
      · rw [(hother i' hi').2]
    · rw [hrun1, htrun1, simStep_def, simStep_def]; dsimp only
      simp only [hact_cl, hact_tr, hxhat, hbuf]
      by_cases hlt : t < t₀
      · simp [hlt, hprefix t (by omega), sub_self, mulVec_zero, add_zero]
      · rw [ite_eq_right hlt,
          ite_eq_right (show ¬ decide (i ≠ i ∨ t < t₀) = true by simp [hlt]), add_zero]
        rw [mulVec_sub]; ext a; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hfwd : ∀ (m : ℕ), m ≤ k →
      (if j = 0 then ∀ r < m, clBeta π R xhat0 buf0 i r ω = false
       else t₀ < m → clBeta π R xhat0 buf0 i t₀ ω = true ∧
         ∀ r, t₀ < r → r < m → clBeta π R xhat0 buf0 i r ω = false) →
      (∀ s < m, (run m).obs s = (trun m).obs s) ∧
      (run m).xhat = (trun m).xhat ∧ (run m).bufPrev = (trun m).bufPrev ∧
      (∀ i' ≠ i, (run m).x i' = (trun m).x i' ∧ (run m).xs i' = (trun m).xs i') ∧
      ((run m).x i - (trun m).x i =
        ∑ a ∈ Finset.Ico t₀ m, (net.plants i).A ^ (m - 1 - a) *ᵥ R.w i a ω) := by
    intro m; induction m with
    | zero =>
      intro _ _
      simp [run, trun, truncRun, simRun_zero]
    | succ m ih =>
      intro hm1 hcond
      have hcond' : (if j = 0 then ∀ r < m, clBeta π R xhat0 buf0 i r ω = false
          else t₀ < m → clBeta π R xhat0 buf0 i t₀ ω = true ∧
            ∀ r, t₀ < r → r < m → clBeta π R xhat0 buf0 i r ω = false) := by
        split_ifs with hj0
        · simp only [hj0, ↓reduceIte] at hcond
          intro r hr; exact hcond r (Nat.lt_succ_of_lt hr)
        · simp only [hj0, ↓reduceIte] at hcond
          intro hm
          exact ⟨(hcond (by omega)).1, fun r hr1 hr2 ↦ (hcond (by omega)).2 r hr1 (by omega)⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega) hcond'
      have hxs : m < t₀ ∨ (m = t₀ ∧ j ≠ 0) ∨ clBeta π R xhat0 buf0 i m ω = false := by
        by_cases hmt : m < t₀
        · exact Or.inl hmt
        · by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte] at hcond
            exact Or.inr (Or.inr (hcond m (Nat.lt_succ_self m)))
          · rcases eq_or_lt_of_le (Nat.le_of_not_lt hmt) with hme | hgt
            · exact Or.inr (Or.inl ⟨hme.symm, hj0⟩)
            · simp only [hj0, ↓reduceIte] at hcond
              exact Or.inr (Or.inr ((hcond (by omega)).2 m hgt (Nat.lt_succ_self m)))
      obtain ⟨g1, g2, g3, g4, g5⟩ := hinv_step m h1 h2 h3 h4 hxs
      refine ⟨g1, g2, g3, g4, ?_⟩
      rw [g5, h5, Matrix.mulVec_sum]
      by_cases hmt : m < t₀
      · simp [hmt, Finset.Ico_eq_empty_iff.mpr (by omega : ¬ t₀ < m)]
      · have hm_ge : t₀ ≤ m := Nat.le_of_not_lt hmt
        simp only [hmt, ↓reduceIte]
        rw [show Finset.Ico t₀ (m + 1) = insert m (Finset.Ico t₀ m) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ham : a < m := (Finset.mem_Ico.mp ha).2
        rw [mulVec_mulVec, ← pow_succ', show m - 1 - a + 1 = m - a by omega]
  have hobs_iff : ∀ (m : ℕ), m ≤ k →
      (if j = 0 then ∀ r < m, ((trun m).obs r i).1 = false
       else t₀ < m → ((trun m).obs t₀ i).1 = true ∧
         ∀ r, t₀ < r → r < m → ((trun m).obs r i).1 = false) →
      (∀ s < m, (run m).obs s = (trun m).obs s) ∧
      (run m).xhat = (trun m).xhat ∧ (run m).bufPrev = (trun m).bufPrev ∧
      (∀ i' ≠ i, (run m).x i' = (trun m).x i' ∧ (run m).xs i' = (trun m).xs i') := by
    intro m; induction m with
    | zero =>
      intro _ _
      simp [run, trun, truncRun, simRun_zero]
    | succ m ih =>
      intro hm1 hcond
      have htrun1 : trun (m + 1) = simStep net π m (trun m) (fun m' j' ↦ R.chS m' j' m ω)
          (fun m' j' ↦ R.chC m' j' m ω)
          (fun j' ↦ if decide (j' ≠ i ∨ m < t₀) then R.w j' m ω else 0)
          (fun j' ↦ if decide (j' ≠ i ∨ m < t₀) then R.v j' (m + 1) ω else 0) :=
        simRun_succ _ _ _ _ _ _ _ _ _ _
      have hcond' : (if j = 0 then ∀ r < m, ((trun m).obs r i).1 = false
          else t₀ < m → ((trun m).obs t₀ i).1 = true ∧
            ∀ r, t₀ < r → r < m → ((trun m).obs r i).1 = false) := by
        split_ifs with hj0
        · simp only [hj0, ↓reduceIte] at hcond
          intro r hr
          have h0 := hcond r (Nat.lt_succ_of_lt hr)
          rw [htrun1, simStep_def] at h0; dsimp only at h0
          simpa [hr.ne] using h0
        · simp only [hj0, ↓reduceIte] at hcond
          intro hm
          have h1 := (hcond (by omega)).1; have h2 := (hcond (by omega)).2
          rw [htrun1, simStep_def] at h1; dsimp only at h1
          refine ⟨by simpa [hm.ne] using h1, fun r hr1 hr2 ↦ ?_⟩
          have h2' := h2 r hr1 (Nat.lt_succ_of_lt hr2)
          rw [htrun1, simStep_def] at h2'; dsimp only at h2'
          simpa [hr2.ne] using h2'
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hcond'
      have hact : π.choose m (fun s : Fin m ↦ (run m).obs s) =
          π.choose m (fun s : Fin m ↦ (trun m).obs s) := by
        congr 1; funext s; exact h1 s.1 s.2
      have hact_cl : π.choose m (fun s : Fin m ↦ (run m).obs s) =
          clAction π R xhat0 buf0 m ω := by
        rw [clAction_def]; congr 1; funext s
        exact (simRun_eq_closedLoop π R xhat0 buf0 ω m).2.2.2.1 s.1 s.2
      have hbeta_eq : ((trun (m + 1)).obs m i).1 = clBeta π R xhat0 buf0 i m ω := by
        rw [htrun1, simStep_def]; dsimp only
        simp only [↓reduceIte, ← hact, hact_cl, clBeta_def]
        cases (clAction π R xhat0 buf0 m ω).uplinkFreq i <;> rfl
      have hxs : m < t₀ ∨ (m = t₀ ∧ j ≠ 0) ∨ clBeta π R xhat0 buf0 i m ω = false := by
        by_cases hmt : m < t₀
        · exact Or.inl hmt
        · by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte] at hcond
            exact Or.inr (Or.inr (hbeta_eq ▸ hcond m (Nat.lt_succ_self m)))
          · rcases eq_or_lt_of_le (Nat.le_of_not_lt hmt) with hme | hgt
            · exact Or.inr (Or.inl ⟨hme.symm, hj0⟩)
            · simp only [hj0, ↓reduceIte] at hcond
              exact Or.inr (Or.inr (hbeta_eq ▸ (hcond (by omega)).2 m hgt (Nat.lt_succ_self m)))
      obtain ⟨g1, g2, g3, g4, _⟩ := hinv_step m h1 h2 h3 h4 hxs
      exact ⟨g1, g2, g3, g4⟩
  have hmem_iff : ω ∈ upEvent π R xhat0 buf0 i k j ↔
      if j = 0 then ∀ r < k, ((trun k).obs r i).1 = false
      else ((trun k).obs t₀ i).1 = true ∧ ∀ r, t₀ < r → r < k → ((trun k).obs r i).1 = false := by
    have hcl_obs : ∀ r < k, ((run k).obs r i).1 = clBeta π R xhat0 buf0 i r ω := fun r hr ↦ by
      rw [(simRun_eq_closedLoop π R xhat0 buf0 ω k).2.2.2.1 r hr, clState_obs_lt _ _ _ _ _ hr]
    constructor
    · intro hω
      have hcond : if j = 0 then ∀ r < k, clBeta π R xhat0 buf0 i r ω = false
          else t₀ < k → clBeta π R xhat0 buf0 i t₀ ω = true ∧
            ∀ r, t₀ < r → r < k → clBeta π R xhat0 buf0 i r ω = false := by
        by_cases hj0 : j = 0
        · simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_ofPred_eq] at hω
          simp only [hj0, ↓reduceIte]; exact hω
        · simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_ofPred_eq] at hω
          simp only [hj0, ↓reduceIte]; exact fun _ ↦ ⟨hω.2.1, hω.2.2⟩
      have hobs := (hfwd k le_rfl hcond).1
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at hcond ⊢
        intro r hr; rw [← hobs r hr, hcl_obs r hr]; exact hcond r hr
      · have htk : t₀ < k := by dsimp only [t₀]; omega
        simp only [hj0, ↓reduceIte] at hcond ⊢
        refine ⟨?_, fun r hr1 hr2 ↦ ?_⟩
        · rw [← hobs t₀ htk, hcl_obs t₀ htk]; exact (hcond htk).1
        · rw [← hobs r hr2, hcl_obs r hr2]; exact (hcond htk).2 r hr1 hr2
    · intro htr
      have htr' : if j = 0 then ∀ r < k, ((trun k).obs r i).1 = false
          else t₀ < k → ((trun k).obs t₀ i).1 = true ∧
            ∀ r, t₀ < r → r < k → ((trun k).obs r i).1 = false := by
        by_cases hj0 : j = 0 <;> simp_all
      have hobs := (hobs_iff k le_rfl htr').1
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at htr
        simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_ofPred_eq]
        intro r hr; rw [← hcl_obs r hr, hobs r hr]; exact htr r hr
      · have htk : t₀ < k := by dsimp only [t₀]; omega
        simp only [hj0, ↓reduceIte] at htr
        simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_ofPred_eq]
        exact ⟨htk, by rw [← hcl_obs t₀ htk, hobs t₀ htk]; exact htr.1,
          fun r hr1 hr2 ↦ by rw [← hcl_obs r hr2, hobs r hr2]; exact htr.2 r hr1 hr2⟩
  refine ⟨hmem_iff, fun hω ↦ ?_⟩
  have hcond : if j = 0 then ∀ r < k, clBeta π R xhat0 buf0 i r ω = false
      else t₀ < k → clBeta π R xhat0 buf0 i t₀ ω = true ∧
        ∀ r, t₀ < r → r < k → clBeta π R xhat0 buf0 i r ω = false := by
    by_cases hj0 : j = 0
    · simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_ofPred_eq] at hω
      simp only [hj0, ↓reduceIte]; exact hω
    · simp only [upEvent, hj0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_ofPred_eq] at hω
      simp only [hj0, ↓reduceIte]; exact fun _ ↦ ⟨hω.2.1, hω.2.2⟩
  have hdiff := (hfwd k le_rfl hcond).2.2.2.2
  rw [show (run k).x i = (trun k).x i + ((run k).x i - (trun k).x i) by abel, hdiff]

private lemma uplink_event_integral_ge {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (μ : ℂ) (v : Fin (net.plants i).n → ℂ)
    (heig : ((net.plants i).A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v)
    (k j : ℕ) (hjk : j ≤ k) :
    let Z ω := v ⬝ᵥ (fun j' ↦ (clPlant π R xhat0 buf0 i k ω j' : ℂ))
    let qv := (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re
    qv * P.real (upEvent π R xhat0 buf0 i k j) *
        ∑ m ∈ Finset.Ico (j - 1) k, (‖μ‖ ^ 2) ^ (k - 1 - m) ≤
      ∫ ω in upEvent π R xhat0 buf0 i k j, ‖Z ω‖ ^ 2 ∂P := by
  classical
  dsimp only
  let t₀ := j - 1
  let Z ω := v ⬝ᵥ (fun j' ↦ (clPlant π R xhat0 buf0 i k ω j' : ℂ))
  let qv := (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re
  let St := truncShockSet net i t₀ k
  let S_step (r : ℕ) : Finset (WncsShockIdx net.N net.M) :=
    St ∪ (Finset.Ico t₀ r).image fun m ↦ (Sum.inr (Sum.inl (i, m)) : WncsShockIdx net.N net.M)
  let trun ω := truncRun π R xhat0 buf0 i t₀ ω k
  let X_base ω : ℂ := v ⬝ᵥ (fun j' ↦ ((trun ω).x i j' : ℂ))
  let η m ω : ℂ := v ⬝ᵥ (fun j' ↦ (R.w i m ω j' : ℂ))
  let X_step (r : ℕ) (ω : Ω) : ℂ :=
    X_base ω + ∑ m ∈ Finset.Ico t₀ r, μ ^ (k - 1 - m) * η m ω
  have hfac_trunc := maskedSimRun_x_obs_factors π R xhat0 buf0 i k St
    (fun s i' ↦ decide (i' ≠ i ∨ s < t₀)) (fun s i' ↦ decide (i' ≠ i ∨ s < t₀))
    (mem_truncShockSet_init net i t₀ k) (fun _ ht j' hm ↦ mem_truncShockSet_w ht hm)
    (fun _ ht j' hm ↦ mem_truncShockSet_v ht hm)
    (fun _ ht m j' ↦ mem_truncShockSet_chS net i m j' ht)
    (fun _ ht m j' ↦ mem_truncShockSet_chC net i m j' ht)
  obtain ⟨fx, hfx_m, hfx_eq⟩ := hfac_trunc.1
  obtain ⟨fobs, hfobs_m, hfobs_eq⟩ := hfac_trunc.2
  have hU_fac : ∃ A : Set ((idx : St) → WncsShockType net idx.1), MeasurableSet A ∧
      upEvent π R xhat0 buf0 i k j = shockRestr R St ⁻¹' A := by
    let _ : MeasurableSpace (Fin k → ControllerObs net) := inferInstance
    let pred : (Fin k → ControllerObs net) → Prop := fun obs ↦
      if hj0 : j = 0 then ∀ r : Fin k, (obs r i).1 = false
      else (obs ⟨t₀, by dsimp only [t₀]; omega⟩ i).1 = true ∧
        ∀ r : Fin k, t₀ < r.1 → (obs r i).1 = false
    have hpred : MeasurableSet {obs : Fin k → ControllerObs net | pred obs} := by
      let bfun : (Fin k → ControllerObs net) → Bool := fun obs ↦
        if hj0 : j = 0 then decide (∀ r : Fin k, (obs r i).1 = false)
        else decide ((obs ⟨t₀, by dsimp only [t₀]; omega⟩ i).1 = true ∧
          ∀ r : Fin k, t₀ < r.1 → (obs r i).1 = false)
      have hbfun : Measurable bfun := by
        let _ : MeasurableSpace Bool := ⊤
        by_cases hj0 : j = 0
        · simp only [bfun, hj0, ↓reduceDIte]
          have hfin : Measurable (fun obs : Fin k → ControllerObs net ↦
              fun r : Fin k ↦ (obs r i).1) :=
            Measurable.of_eval fun r ↦ measurable_fst.comp
              ((measurable_pi_apply i).comp (measurable_pi_apply r))
          exact (Measurable.of_discrete (f := fun v : Fin k → Bool ↦
            decide (∀ r, v r = false))).comp hfin
        · simp only [bfun, hj0, ↓reduceDIte]
          have hfin : Measurable (fun obs : Fin k → ControllerObs net ↦
              fun r : Fin k ↦ (obs r i).1) :=
            Measurable.of_eval fun r ↦ measurable_fst.comp
              ((measurable_pi_apply i).comp (measurable_pi_apply r))
          exact (Measurable.of_discrete (f := fun v : Fin k → Bool ↦
            decide (v ⟨t₀, by dsimp only [t₀]; omega⟩ = true ∧
              ∀ r, t₀ < r.1 → v r = false))).comp hfin
      have hset : {obs | pred obs} = bfun ⁻¹' {true} := by
        ext obs; dsimp only [pred, bfun, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hj0 : j = 0 <;> simp [hj0]
      rw [hset]; exact hbfun (measurableSet_singleton true)
    refine ⟨fobs ⁻¹' {obs | pred obs}, hfobs_m hpred, ?_⟩
    ext ω; rw [(uplink_trunc_eq π R xhat0 buf0 i k j hjk ω).1]
    have h1 : fobs (shockRestr R St ω) = fun r : Fin k ↦ (trun ω).obs r :=
      (congrFun hfobs_eq ω).symm
    change _ ↔ fobs (shockRestr R St ω) ∈ {obs | pred obs}
    rw [Set.mem_ofPred_eq, h1]; dsimp only [pred]
    split_ifs with hj0
    · exact ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩
    · exact ⟨fun ⟨h1', h2'⟩ ↦ ⟨h1', fun r hr ↦ h2' r.1 hr r.2⟩,
        fun ⟨h1', h2'⟩ ↦ ⟨h1', fun r hr1 hr2 ↦ h2' ⟨r, hr2⟩ hr1⟩⟩
  have hX_base_L2 : MemLp X_base 2 P := by
    have hL2 := (memLp_truncRun π R hInit xhat0 buf0 i t₀ k).1 i
    simp only [X_base, dotProduct]
    exact memLp_finsetSum Finset.univ fun j' _ ↦
      (Complex.ofRealCLM.comp_memLp' (hL2 j')).const_mul _
  have hX_base_fac : ∃ g : ((idx : St) → WncsShockType net idx.1) → ℂ,
      Measurable g ∧ X_base = g ∘ shockRestr R St := by
    let φ : (Fin (net.plants i).n → ℝ) → ℂ := fun x ↦ v ⬝ᵥ (fun j' ↦ (x j' : ℂ))
    have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun j' _ ↦
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j'))
    refine ⟨φ ∘ fx, hφ.comp hfx_m, ?_⟩
    ext ω; dsimp only [X_base, φ, Function.comp_apply]; exact congrArg (fun fn ↦ φ (fn ω)) hfx_eq
  have hX_step_prop : ∀ r, t₀ ≤ r → r ≤ k →
      MemLp (X_step r) 2 P ∧
      (∃ g : ((idx : S_step r) → WncsShockType net idx.1) → ℂ,
        Measurable g ∧ X_step r = g ∘ shockRestr R (S_step r)) := by
    intro r htr hrk
    induction r with
    | zero =>
      have ht0 : t₀ = 0 := by omega
      have hX_eq : X_step 0 = X_base := by ext ω; simp [X_step, ht0]
      have hS_eq : S_step 0 = St := by
        dsimp only [S_step]; rw [Finset.Ico_eq_empty (by omega), Finset.image_empty,
          Finset.union_empty]
      rw [hX_eq, hS_eq]; exact ⟨hX_base_L2, hX_base_fac⟩
    | succ r ih =>
      by_cases hlt : r < t₀
      · have heq : t₀ = r + 1 := by omega
        have hX_eq : X_step (r + 1) = X_base := by ext ω; simp [X_step, heq]
        have hS_eq : S_step (r + 1) = St := by
          dsimp only [S_step]; rw [Finset.Ico_eq_empty (by omega)]; simp
        rw [hX_eq, hS_eq]; exact ⟨hX_base_L2, hX_base_fac⟩
      · obtain ⟨ih_L2, ih_fac⟩ := ih (by omega) (by omega)
        obtain ⟨hη_L2, _, _⟩ := eta_moments R i v r
        have hL2' : MemLp (X_step (r + 1)) 2 P := by
          have heq : X_step (r + 1) = fun ω ↦ X_step r ω + μ ^ (k - 1 - r) * η r ω := by
            ext ω; simp only [X_step, Finset.sum_Ico_succ_top (show t₀ ≤ r by omega), add_assoc]
          rw [heq]; exact ih_L2.add (hη_L2.const_mul _)
        have hsub : S_step r ⊆ S_step (r + 1) := Finset.union_subset_union_right
          (Finset.image_subset_image (Finset.Ico_subset_Ico_right (Nat.le_succ r)))
        obtain ⟨g₀, hg₀_m, hg₀_eq⟩ := factors_of_subset R hsub ih_fac
        let idxR : S_step (r + 1) := ⟨Sum.inr (Sum.inl (i, r)), by
          simp only [S_step, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
          exact Or.inr ⟨r, ⟨by omega, Nat.lt_succ_self r⟩, rfl⟩⟩
        let g₁ : ((idx : S_step (r + 1)) → WncsShockType net idx.1) → ℂ := fun p ↦
          g₀ p + μ ^ (k - 1 - r) * (v ⬝ᵥ fun j' ↦ ((p idxR j' : ℝ) : ℂ))
        have hg₁_m : Measurable g₁ := hg₀_m.add (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun j' _ ↦ measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply j').comp (measurable_pi_apply idxR)))))
        refine ⟨hL2', g₁, hg₁_m, ?_⟩
        ext ω; simp only [X_step, g₁, Function.comp_apply,
          Finset.sum_Ico_succ_top (show t₀ ≤ r by omega)]
        have hg₀_pw := congrFun hg₀_eq ω
        simp only [Function.comp_apply] at hg₀_pw
        rw [← hg₀_pw]; simp [idxR, shockRestr_apply, necShockFun_w, η, X_step, add_assoc]
  have hstep_bound : ∀ r, t₀ ≤ r → r ≤ k →
      qv * P.real (upEvent π R xhat0 buf0 i k j) *
          (∑ m ∈ Finset.Ico t₀ r, (‖μ‖ ^ 2) ^ (k - 1 - m)) ≤
        ∫ ω in upEvent π R xhat0 buf0 i k j, ‖X_step r ω‖ ^ 2 ∂P := by
    intro r htr hrk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htr
    induction m with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero]
      exact setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    | succ m ih =>
      have hrk' : t₀ + m ≤ k := by omega
      have hSsub : St ⊆ S_step (t₀ + m) := Finset.subset_union_left
      have hU_step := setFactors_of_subset R hSsub hU_fac
      have hnot : (Sum.inr (Sum.inl (i, t₀ + m)) : WncsShockIdx net.N net.M) ∉
          S_step (t₀ + m) := by
        simp only [S_step, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_exists]
        refine ⟨notMem_truncShockSet_w i (by omega) (by omega), fun a ⟨_, h⟩ ↦ ?_⟩
        cases h; omega
      obtain ⟨hX_L2, hX_fac⟩ := hX_step_prop (t₀ + m) (Nat.le_add_right _ _) hrk'
      obtain ⟨hη_L2, hη_mean, hη_var⟩ := eta_moments R i v (t₀ + m)
      have hY_L2 : MemLp (fun ω ↦ μ ^ (k - 1 - (t₀ + m)) * η (t₀ + m) ω) 2 P :=
        hη_L2.const_mul _
      have hY_mean : ∫ ω, μ ^ (k - 1 - (t₀ + m)) * η (t₀ + m) ω ∂P = 0 := by
        rw [integral_const_mul, hη_mean, mul_zero]
      have hY_fac : ∃ g : WncsShockType net (Sum.inr (Sum.inl (i, t₀ + m))) → ℂ,
          Measurable g ∧
          (fun ω ↦ μ ^ (k - 1 - (t₀ + m)) * η (t₀ + m) ω) =
            g ∘ necShockFun R (Sum.inr (Sum.inl (i, t₀ + m))) := by
        let g : (Fin (net.plants i).n → ℝ) → ℂ := fun w ↦
          μ ^ (k - 1 - (t₀ + m)) * (v ⬝ᵥ fun j' ↦ (w j' : ℂ))
        refine ⟨g, measurable_const.mul (Finset.measurable_sum Finset.univ fun j' _ ↦
          measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j'))), ?_⟩
        rw [necShockFun_w]; rfl
      have hInd := setIntegral_norm_sq_add_of_indep R hnot hU_step hX_fac hY_fac hX_L2 hY_L2
        hY_mean 1
      simp only [one_mul, norm_one, one_pow] at hInd
      have hX_succ : ∀ ω, X_step (t₀ + (m + 1)) ω =
          X_step (t₀ + m) ω + μ ^ (k - 1 - (t₀ + m)) * η (t₀ + m) ω := fun ω ↦ by
        simp only [X_step, ← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₀ m)]
      have hY_sq : ∫ ω, ‖μ ^ (k - 1 - (t₀ + m)) * η (t₀ + m) ω‖ ^ 2 ∂P =
          (‖μ‖ ^ 2) ^ (k - 1 - (t₀ + m)) * qv := by
        simp_rw [norm_mul, norm_pow, mul_pow, integral_const_mul]
        dsimp only [η, qv]
        rw [hη_var, pow_right_comm]
      simp_rw [hX_succ]
      rw [hInd, hY_sq]
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₀ m), mul_add]
      have hih := ih (Nat.le_add_right t₀ m) hrk'
      linarith [show P.real (upEvent π R xhat0 buf0 i k j) *
          ((‖μ‖ ^ 2) ^ (k - 1 - (t₀ + m)) * qv) =
        qv * P.real (upEvent π R xhat0 buf0 i k j) * (‖μ‖ ^ 2) ^ (k - 1 - (t₀ + m)) by ring]
  have hfinal := hstep_bound k (by dsimp only [t₀]; omega) le_rfl
  have hcongr : ∫ ω in upEvent π R xhat0 buf0 i k j, ‖X_step k ω‖ ^ 2 ∂P =
      ∫ ω in upEvent π R xhat0 buf0 i k j, ‖Z ω‖ ^ 2 ∂P := by
    refine setIntegral_congr_fun₀ (nullMeasurableSet_of_setFactors hU_fac) fun ω hω ↦ ?_
    have hrun := (uplink_trunc_eq π R xhat0 buf0 i k j hjk ω).2 hω
    have hcl := (simRun_eq_closedLoop π R xhat0 buf0 ω k).1 i
    have hZ_eq : Z ω = X_step k ω := by
      dsimp only [Z, X_step, X_base]
      rw [← hcl, hrun]
      have hx_add : ∀ (a b : Fin (net.plants i).n → ℝ),
          v ⬝ᵥ (fun j' ↦ ((a + b) j' : ℂ)) =
            v ⬝ᵥ (fun j' ↦ (a j' : ℂ)) + v ⬝ᵥ (fun j' ↦ (b j' : ℂ)) := fun a b ↦ by
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hx_add]
      congr 1
      have hdot_sum : ∀ (S' : Finset ℕ) (f : ℕ → Fin (net.plants i).n → ℝ),
          v ⬝ᵥ (fun j' ↦ ((∑ m ∈ S', f m) j' : ℂ)) =
            ∑ m ∈ S', v ⬝ᵥ (fun j' ↦ (f m j' : ℂ)) := by
        intro S' f
        simp only [dotProduct, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hdot_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hv_pow : ∀ (q : ℕ) (z : Fin (net.plants i).n → ℝ),
          v ⬝ᵥ (fun j' ↦ (((net.plants i).A ^ q *ᵥ z) j' : ℂ)) =
            μ ^ q * (v ⬝ᵥ fun j' ↦ (z j' : ℂ)) := by
        intro q z; induction q generalizing z with
        | zero => simp
        | succ q ih =>
          rw [pow_succ, ← mulVec_mulVec, ih ((net.plants i).A *ᵥ z)]
          have h1 := complex_vec_dot_step (net.plants i).A v μ heig z 0
          have h0 : (v ⬝ᵥ fun j ↦ ((0 : Fin (net.plants i).n → ℝ) j : ℂ)) = 0 := by
            simp [dotProduct]
          rw [add_zero, h0, add_zero] at h1
          rw [h1]; ring
      exact hv_pow (k - 1 - m) (R.w i m ω)
    rw [hZ_eq]
  rwa [hcongr] at hfinal

/-- **Uplink necessary condition**: under any causal policy stabilizing `net` in mean square,
every plant `i` satisfies $\rho(\mathbf{A}_i)^2 \min_m \bar{\xi}^s_{m,i} < 1$. -/
theorem necessary_uplink_of_isMeanSquareStable {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hMSS : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω))
    (i : Fin net.N) :
    plantSpectralRadius (net.plants i) ^ 2 *
      Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiSBar m i) < 1 := by
  classical
  have := R.hProb
  have hInit := hasBoundedInitEnergy_of_isMeanSquareStable π R xhat0 buf0 hMSS
  let Pl := net.plants i
  let hm_ne : (Finset.univ : Finset (Fin net.M)).Nonempty := ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩
  let ξsMin := Finset.univ.inf' hm_ne (fun m ↦ net.xiSBar m i)
  by_contra! hge
  have : Nonempty (Fin Pl.n) := Fin.pos_iff_nonempty.mp Pl.hn
  obtain ⟨μ, v, hv, hμ_norm, heig⟩ := exists_left_eigenvector_norm_eq_matSpectralRadius Pl.A
  have hμ_sq : ‖μ‖ ^ 2 = plantSpectralRadius Pl ^ 2 := by
    rw [hμ_norm, plantSpectralRadius_apply]
  let qv := (star v ⬝ᵥ ((Pl.Qw.map Complex.ofRealHom) *ᵥ v)).re
  have hqv_pos : 0 < qv :=
    re_star_dotProduct_mulVec_pos_of_isControllable Pl.hCtrlW Pl.hQw hv heig
  let Z (k : ℕ) (ω : Ω) : ℂ := v ⬝ᵥ (fun j ↦ (clPlant π R xhat0 buf0 i k ω j : ℂ))
  have hZ_L2 : ∀ k, MemLp (Z k) 2 P := fun k ↦ complex_vec_dot_memLp π R hInit xhat0 buf0 i v k
  have hZ_int : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P :=
    fun k ↦ integrable_norm_sq_of_memLp (hZ_L2 k)
  have hge_q : 1 ≤ ‖μ‖ ^ 2 * ξsMin := by simpa only [hμ_sq] using hge
  have hCes_grow : ∀ k : ℕ, qv * (k : ℝ) ≤ ∫ ω, ‖Z k ω‖ ^ 2 ∂P := by
    intro k
    have hE_null : ∀ j ∈ Finset.Icc 0 k, NullMeasurableSet (upEvent π R xhat0 buf0 i k j) P :=
      fun j _ ↦ nullMeasurableSet_of_setFactors (upEvent_factors_past π R xhat0 buf0 i k j)
    have hE_disj : Set.PairwiseDisjoint (Finset.Icc 0 k : Set ℕ) (upEvent π R xhat0 buf0 i k) :=
      (upEvent_pairwiseDisjoint π R xhat0 buf0 i k).subset (Set.subset_univ _)
    have h1 := setIntegral_mono_disjoint_sum hE_null hE_disj (hZ_int k) (fun _ ↦ sq_nonneg _)
    have h2 : ∑ j ∈ Finset.Icc 0 k, qv * P.real (upEvent π R xhat0 buf0 i k j) *
          ∑ m ∈ Finset.Ico (j - 1) k, (‖μ‖ ^ 2) ^ (k - 1 - m) ≤
        ∑ j ∈ Finset.Icc 0 k, ∫ ω in upEvent π R xhat0 buf0 i k j, ‖Z k ω‖ ^ 2 ∂P :=
      Finset.sum_le_sum fun j hj ↦ uplink_event_integral_ge π R hInit xhat0 buf0 i μ v heig k j
        (Finset.mem_Icc.mp hj).2
    have hswap : (∑ j ∈ Finset.Icc 0 k, ∑ m ∈ Finset.Ico (j - 1) k,
          P.real (upEvent π R xhat0 buf0 i k j) * (‖μ‖ ^ 2) ^ (k - 1 - m)) =
        ∑ m ∈ Finset.range k, (‖μ‖ ^ 2) ^ (k - 1 - m) *
          ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) := by
      rw [Finset.sum_sigma' (Finset.Icc 0 k) (fun j ↦ Finset.Ico (j - 1) k)
          (fun j m ↦ P.real (upEvent π R xhat0 buf0 i k j) * (‖μ‖ ^ 2) ^ (k - 1 - m)),
        Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _,
        Finset.sum_sigma' (Finset.range k) (fun m ↦ Finset.Icc 0 (m + 1))
          (fun m j ↦ (‖μ‖ ^ 2) ^ (k - 1 - m) * P.real (upEvent π R xhat0 buf0 i k j))]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun p _ ↦ mul_comm _ _)
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_range] at hp ⊢
        omega
      · cases p₁; cases p₂; cases h; rfl
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_range] at hq ⊢
        omega
    have hm_ge : ∀ m ∈ Finset.range k,
        1 ≤ (‖μ‖ ^ 2) ^ (k - 1 - m) *
          ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) := by
      intro m hm
      have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hsum_j : ξsMin ^ (k - 1 - m) ≤
          ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) := by
        calc ξsMin ^ (k - 1 - m)
            = ξsMin ^ (k - (m + 1)) * ∑ j ∈ Finset.Icc 0 (m + 1),
                P.real (upEvent π R xhat0 buf0 i (m + 1) j) := by
              rw [upEvent_sum_prob, mul_one, show k - 1 - m = k - (m + 1) by omega]
          _ = ∑ j ∈ Finset.Icc 0 (m + 1),
                ξsMin ^ (k - (m + 1)) * P.real (upEvent π R xhat0 buf0 i (m + 1) j) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) :=
              Finset.sum_le_sum fun j hj ↦
                upEvent_shrink_pow π R xhat0 buf0 i (Finset.mem_Icc.mp hj).2 hmk
      have hpow_ge : 1 ≤ (‖μ‖ ^ 2) ^ (k - 1 - m) * ξsMin ^ (k - 1 - m) := by
        rw [← mul_pow]; exact one_le_pow₀ hge_q
      exact hpow_ge.trans (mul_le_mul_of_nonneg_left hsum_j (pow_nonneg (sq_nonneg _) _))
    have hsum_k : (k : ℝ) ≤ ∑ m ∈ Finset.range k, (‖μ‖ ^ 2) ^ (k - 1 - m) *
        ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) := by
      have h1 := Finset.sum_le_sum hm_ge; simpa using h1
    have hrw : (∑ j ∈ Finset.Icc 0 k, qv * P.real (upEvent π R xhat0 buf0 i k j) *
          ∑ m ∈ Finset.Ico (j - 1) k, (‖μ‖ ^ 2) ^ (k - 1 - m)) =
        qv * ∑ j ∈ Finset.Icc 0 k, ∑ m ∈ Finset.Ico (j - 1) k,
          P.real (upEvent π R xhat0 buf0 i k j) * (‖μ‖ ^ 2) ^ (k - 1 - m) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    calc qv * (k : ℝ)
        ≤ qv * ∑ m ∈ Finset.range k, (‖μ‖ ^ 2) ^ (k - 1 - m) *
            ∑ j ∈ Finset.Icc 0 (m + 1), P.real (upEvent π R xhat0 buf0 i k j) :=
          mul_le_mul_of_nonneg_left hsum_k hqv_pos.le
      _ = qv * ∑ j ∈ Finset.Icc 0 k, ∑ m ∈ Finset.Ico (j - 1) k,
            P.real (upEvent π R xhat0 buf0 i k j) * (‖μ‖ ^ 2) ^ (k - 1 - m) := by rw [hswap]
      _ = ∑ j ∈ Finset.Icc 0 k, qv * P.real (upEvent π R xhat0 buf0 i k j) *
            ∑ m ∈ Finset.Ico (j - 1) k, (‖μ‖ ^ 2) ^ (k - 1 - m) := hrw.symm
      _ ≤ ∑ j ∈ Finset.Icc 0 k, ∫ ω in upEvent π R xhat0 buf0 i k j, ‖Z k ω‖ ^ 2 ∂P := h2
      _ ≤ ∫ ω, ‖Z k ω‖ ^ 2 ∂P := h1
  obtain ⟨hInt, C, hC⟩ := (isMeanSquareStable_iff_exists_bound _ _ _).mp hMSS i
  let Vnorm : ℝ := ∑ j : Fin Pl.n, ‖v j‖ ^ 2
  have hVnorm_nn : 0 ≤ Vnorm := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCes_Z : ∀ K : ℕ, 1 ≤ K →
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ Vnorm * C := by
    intro K hK
    have hterm : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤
        Vnorm * ∫ ω, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P := fun k ↦ by
      rw [← integral_const_mul]
      exact integral_mono (hZ_int k) ((hInt k).const_mul Vnorm)
        fun ω ↦ dotProduct_complex_norm_sq_le v (clPlant π R xhat0 buf0 i k ω)
    have hsum : ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤
        Vnorm * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖Z k ω‖ ^ 2 ∂P
        ≤ (K : ℝ)⁻¹ * (Vnorm * ∑ k ∈ Finset.Icc 1 K,
            ∫ ω, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg K))
      _ = Vnorm * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K,
            ∫ ω, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P) := by ring
      _ ≤ Vnorm * C := mul_le_mul_of_nonneg_left (hC K hK) hVnorm_nn
  exact false_of_cesaro_bdd_linear_growth (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hCes_Z 0 (c₀ := 0) hqv_pos fun k _ ↦ by simpa using hCes_grow k

/-- **Combined necessary stability condition (Theorem 1(b))**: under any causal policy
stabilizing `net` in mean square, every plant `i` satisfies both the uplink and downlink
packet-error bottleneck bounds
$\rho(\mathbf{A}_i)^2 \max(\min_m \bar{\xi}^s_{m,i}, \min_m \bar{\xi}^c_{m,i}) < 1$. -/
theorem necessary_stability_condition_repaired {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hMSS : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω))
    (i : Fin net.N) :
    plantSpectralRadius (net.plants i) ^ 2 *
        max (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiSBar m i))
          (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i)) < 1 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  exact max_lt (necessary_uplink_of_isMeanSquareStable π R xhat0 buf0 hMSS i)
    (necessary_downlink_of_isMeanSquareStable π R xhat0 buf0 hMSS i)

end UplinkNecessity

end Papers.arxiv_2109_12562
