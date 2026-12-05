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
public import Papers.arxiv_2109_12562.MdpDefs
public import Papers.arxiv_2109_12562.MdpLaw
public import Papers.arxiv_2109_12562.StabilitySufficiency

import Papers.arxiv_2109_12562.StabilitySufficiencyAux

/-!
# Post-Warm-Up Channel Cylinders and Deterministic Open-Loop Trajectory Proxies

Provides the channel-event factorization/probability formula (`chanSeqEvent_factors_and_prob`)
and deterministic open-loop tuple coupling (`detLoopTuple`, `detLoop_eq`,
`detLoopTuple_data_factors`, `cl_eq_detLoop_of_agree`) used by `MdpCoupling.lean` to decouple
closed-loop trajectories on channel cylinders from Gaussian disturbance data shocks.

## Main declarations

- `Papers.«arxiv-2109.12562».chanSeqEvent_factors_and_prob`.
- `Papers.«arxiv-2109.12562».detLoopTuple`, `Papers.«arxiv-2109.12562».detLoop_eq`.
- `Papers.«arxiv-2109.12562».detLoopTuple_data_factors`,
  `Papers.«arxiv-2109.12562».cl_eq_detLoop_of_agree`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`, Section IV-C):
  deterministic open-loop sample-path equivalence on ACK cylinders.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Channel-sequence cylinder factorization and probability -/

section ChannelCylinderProb

/-- Factorization and exact probability of a deterministic post-warm-up channel-ACK sequence on
`[k₀, k₀ + r + 1)`. -/
lemma chanSeqEvent_factors_and_prob {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (k₀ r : ℕ)
    (act : Fin (r + 1) → SchedAction net.N net.M) (bg : Fin r → Fin net.N → Bool × Bool)
    (γr : Fin net.N → Bool) :
    let Epost : Set Ω := {ω |
      (∀ q : Fin r, ∀ i : Fin net.N,
        schedBeta R (act q.castSucc) (k₀ + q.1) i ω = (bg q i).1 ∧
        schedGamma R (act q.castSucc) (k₀ + q.1) i ω = (bg q i).2) ∧
      (∀ i : Fin net.N, schedGamma R (act (Fin.last r)) (k₀ + r) i ω = γr i)}
    (∃ A : Set ((idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) → WncsShockType net idx.1),
      MeasurableSet A ∧
      Epost = (fun ω (idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) ↦
        localShockFun R idx.1 ω) ⁻¹' A) ∧
    P.real Epost =
      (∏ q : Fin r, ∏ i : Fin net.N,
        (plantBetaPMF net (act q.castSucc) i (bg q i).1).toReal *
          (plantGammaPMF net (act q.castSucc) i (bg q i).2).toReal) *
      (∏ i : Fin net.N, (plantGammaPMF net (act (Fin.last r)) i (γr i)).toReal) := by
  classical
  have := R.hProb
  intro Epost
  have hmemS : ∀ (q : Fin (r + 1)) (m : Fin net.M) (i : Fin net.N),
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k₀ + q.1)))) : WncsShockIdx net.N net.M) ∈
        chanTimeRangeIndices net k₀ (k₀ + r + 1) := fun q m i ↦
    (mem_chanTimeRangeIndices_iff _ _ _ _).mpr ⟨Nat.le_add_right k₀ _, by omega⟩
  have hmemC : ∀ (q : Fin (r + 1)) (m : Fin net.M) (i : Fin net.N),
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k₀ + q.1)))) : WncsShockIdx net.N net.M) ∈
        chanTimeRangeIndices net k₀ (k₀ + r + 1) := fun q m i ↦
    (mem_chanTimeRangeIndices_iff _ _ _ _).mpr ⟨Nat.le_add_right k₀ _, by omega⟩
  have hfac : ∃ A : Set ((idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) →
        WncsShockType net idx.1),
      MeasurableSet A ∧
      Epost = (fun ω (idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) ↦
        localShockFun R idx.1 ω) ⁻¹' A := by
    let pS (q : Fin r) (i : Fin net.N)
        (p : (idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) → WncsShockType net idx.1) :
        Bool :=
      match (act q.castSucc).uplinkFreq i with
      | some m => p ⟨_, hmemS q.castSucc m i⟩
      | none => false
    let pC (q : Fin (r + 1)) (i : Fin net.N)
        (p : (idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) → WncsShockType net idx.1) :
        Bool :=
      match (act q).downlinkFreq i with
      | some m => p ⟨_, hmemC q m i⟩
      | none => false
    let A : Set ((idx : chanTimeRangeIndices net k₀ (k₀ + r + 1)) → WncsShockType net idx.1) :=
      {p | (∀ q : Fin r, ∀ i : Fin net.N,
          pS q i p = (bg q i).1 ∧ pC q.castSucc i p = (bg q i).2) ∧
        (∀ i : Fin net.N, pC (Fin.last r) i p = γr i)}
    have hpS_meas : ∀ q i, Measurable (pS q i) := fun q i ↦ by
      dsimp only [pS]; cases (act q.castSucc).uplinkFreq i
      · exact measurable_const
      · exact measurable_pi_apply _
    have hpC_meas : ∀ q i, Measurable (pC q i) := fun q i ↦ by
      dsimp only [pC]; cases (act q).downlinkFreq i
      · exact measurable_const
      · exact measurable_pi_apply _
    have hA_meas : MeasurableSet A := by
      have hA_eq : A = (⋂ q : Fin r, ⋂ i : Fin net.N,
          ((pS q i) ⁻¹' {(bg q i).1} ∩ (pC q.castSucc i) ⁻¹' {(bg q i).2})) ∩
          (⋂ i : Fin net.N, (pC (Fin.last r) i) ⁻¹' {γr i}) := by
        ext p; simp [A]
      rw [hA_eq]
      exact (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun i ↦
        ((hpS_meas q i (measurableSet_singleton _)).inter
          (hpC_meas q.castSucc i (measurableSet_singleton _)))).inter
        (MeasurableSet.iInter fun i ↦ hpC_meas (Fin.last r) i (measurableSet_singleton _))
    have hpS_eq : ∀ q i ω,
        pS q i (fun idx ↦ localShockFun R idx.1 ω) =
          schedBeta R (act q.castSucc) (k₀ + q.1) i ω := fun q i ω ↦ by
      rw [schedBeta_def]; dsimp only [pS]
      cases (act q.castSucc).uplinkFreq i with
      | none => rfl
      | some m => exact localShockFun_chS R m i (k₀ + q.1) ω
    have hpC_eq : ∀ q i ω,
        pC q i (fun idx ↦ localShockFun R idx.1 ω) =
          schedGamma R (act q) (k₀ + q.1) i ω := fun q i ω ↦ by
      rw [schedGamma_def]; dsimp only [pC]
      cases (act q).downlinkFreq i with
      | none => rfl
      | some m => exact localShockFun_chC R m i (k₀ + q.1) ω
    refine ⟨A, hA_meas, ?_⟩
    ext ω
    simp only [Epost, A, Set.mem_preimage, Set.mem_ofPred_eq, hpS_eq, hpC_eq,
      Fin.val_castSucc, Fin.val_last]
  refine ⟨hfac, ?_⟩
  by_cases hvalid :
      (∀ q : Fin r, ∀ i : Fin net.N,
        ((act q.castSucc).uplinkFreq i = none → (bg q i).1 = false) ∧
        ((act q.castSucc).downlinkFreq i = none → (bg q i).2 = false)) ∧
      (∀ i : Fin net.N, (act (Fin.last r)).downlinkFreq i = none → γr i = false)
  · let ι := Fin r × Fin net.N ⊕ Fin r × Fin net.N ⊕ Fin net.N
    let loc : ι → Bool × Fin net.M × Fin net.N × ℕ
      | Sum.inl (q, i) =>
          (false, ((act q.castSucc).uplinkFreq i).getD ⟨0, net.hM⟩, i, k₀ + q.1)
      | Sum.inr (Sum.inl (q, i)) =>
          (true, ((act q.castSucc).downlinkFreq i).getD ⟨0, net.hM⟩, i, k₀ + q.1)
      | Sum.inr (Sum.inr i) =>
          (true, ((act (Fin.last r)).downlinkFreq i).getD ⟨0, net.hM⟩, i, k₀ + r)
    let tgt : ι → Bool
      | Sum.inl (q, i) => (bg q i).1
      | Sum.inr (Sum.inl (q, i)) => (bg q i).2
      | Sum.inr (Sum.inr i) => γr i
    let isAct : ι → Bool
      | Sum.inl (q, i) => ((act q.castSucc).uplinkFreq i).isSome
      | Sum.inr (Sum.inl (q, i)) => ((act q.castSucc).downlinkFreq i).isSome
      | Sum.inr (Sum.inr i) => ((act (Fin.last r)).downlinkFreq i).isSome
    let S : Finset ι := Finset.univ.filter fun u ↦ isAct u = true
    have hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
        ((loc u₁).1, (loc u₁).2.2.1, (loc u₁).2.2.2) =
          ((loc u₂).1, (loc u₂).2.2.1, (loc u₂).2.2.2) → u₁ = u₂ := by
      rintro (⟨q₁, i₁⟩ | ⟨q₁, i₁⟩ | i₁) _ (⟨q₂, i₂⟩ | ⟨q₂, i₂⟩ | i₂) _ h
      · simp only [loc, Prod.mk.injEq] at h
        have hq : q₁.1 = q₂.1 := by simpa using h.2.2
        exact congrArg Sum.inl (Prod.ext (Fin.ext hq) h.2.1)
      · simp [loc] at h
      · simp [loc] at h
      · simp [loc] at h
      · simp only [loc, Prod.mk.injEq] at h
        have hq : q₁.1 = q₂.1 := by simpa using h.2.2
        exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext hq) h.2.1)
      · simp only [loc, Prod.mk.injEq] at h
        exfalso; have := q₁.isLt; omega
      · simp [loc] at h
      · simp only [loc, Prod.mk.injEq] at h
        exfalso; have := q₂.isLt; omega
      · simp only [loc, Prod.mk.injEq] at h
        exact congrArg (Sum.inr ∘ Sum.inr) h.2.1
    have hE_eq : Epost = {ω | ∀ u ∈ S,
        (if (loc u).1 then R.chC (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω
         else R.chS (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω) = tgt u} := by
      ext ω
      simp only [Epost, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hbg, hγ⟩ (⟨q, i⟩ | ⟨q, i⟩ | i) hact
        · have h1 := (hbg q i).1
          rcases hu : (act q.castSucc).uplinkFreq i with _ | m
          · simp [isAct, hu] at hact
          · simpa [loc, tgt, hu] using h1
        · have h2 := (hbg q i).2
          rcases hd : (act q.castSucc).downlinkFreq i with _ | m
          · simp [isAct, hd] at hact
          · simpa [loc, tgt, hd] using h2
        · have h3 := hγ i
          rcases hd : (act (Fin.last r)).downlinkFreq i with _ | m
          · simp [isAct, hd] at hact
          · simpa [loc, tgt, hd] using h3
      · intro h
        refine ⟨fun q i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
        · rcases hu : (act q.castSucc).uplinkFreq i with _ | m
          · simp [(hvalid.1 q i).1 hu, hu]
          · simpa [loc, tgt, hu] using h (Sum.inl (q, i)) (by simp [isAct, hu])
        · rcases hd : (act q.castSucc).downlinkFreq i with _ | m
          · simp [(hvalid.1 q i).2 hd, hd]
          · simpa [loc, tgt, hd] using h (Sum.inr (Sum.inl (q, i))) (by simp [isAct, hd])
        · rcases hd : (act (Fin.last r)).downlinkFreq i with _ | m
          · simp [hvalid.2 i hd, hd]
          · simpa [loc, tgt, hd] using h (Sum.inr (Sum.inr i)) (by simp [isAct, hd])
    have hprob := finset_chan_prob R loc tgt S hinj
    rw [hE_eq, hprob]
    let fprod : ι → ℝ := fun u ↦ if u ∈ S then
      P.real {ω | (if (loc u).1 then R.chC (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω
        else R.chS (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω) = tgt u} else 1
    have hprod_univ : (∏ u ∈ S, P.real {ω | (if (loc u).1 then
          R.chC (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω
          else R.chS (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω) = tgt u}) =
        ∏ u : ι, fprod u := by
      rw [show (∏ u ∈ S, P.real {ω | (if (loc u).1 then
            R.chC (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω
            else R.chS (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω) = tgt u}) =
          ∏ u ∈ S, fprod u from Finset.prod_congr rfl fun u hu ↦ by simp [fprod, hu]]
      exact Finset.prod_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [fprod, hu]
    rw [hprod_univ]
    change (∏ u : (Fin r × Fin net.N) ⊕ (Fin r × Fin net.N) ⊕ Fin net.N, fprod u) = _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Fintype.prod_prod_type, ← mul_assoc]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      · dsimp only [fprod, S]
        rcases hu : (act q.castSucc).uplinkFreq i with _ | m
        · simp [isAct, hu, plantBetaPMF_toReal_eq, (hvalid.1 q i).1 hu]
        · simp [isAct, hu, loc, tgt, chS_probReal_eq, plantBetaPMF_toReal_eq]
      · dsimp only [fprod, S]
        rcases hd : (act q.castSucc).downlinkFreq i with _ | m
        · simp [isAct, hd, plantGammaPMF_toReal_eq, (hvalid.1 q i).2 hd]
        · simp [isAct, hd, loc, tgt, chC_probReal_eq, plantGammaPMF_toReal_eq]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [fprod, S]
      rcases hd : (act (Fin.last r)).downlinkFreq i with _ | m
      · simp [isAct, hd, plantGammaPMF_toReal_eq, hvalid.2 i hd]
      · simp [isAct, hd, loc, tgt, chC_probReal_eq, plantGammaPMF_toReal_eq]
  · have hnot : (∃ q : Fin r, ∃ i : Fin net.N,
        ((act q.castSucc).uplinkFreq i = none ∧ (bg q i).1 = true) ∨
        ((act q.castSucc).downlinkFreq i = none ∧ (bg q i).2 = true)) ∨
        (∃ i : Fin net.N, (act (Fin.last r)).downlinkFreq i = none ∧ γr i = true) := by
      by_cases h1 : ∀ q : Fin r, ∀ i : Fin net.N,
          ((act q.castSucc).uplinkFreq i = none → (bg q i).1 = false) ∧
          ((act q.castSucc).downlinkFreq i = none → (bg q i).2 = false)
      · right; by_contra h2; apply hvalid; refine ⟨h1, fun i hi ↦ ?_⟩
        by_contra hγt; exact h2 ⟨i, hi, Bool.eq_true_of_not_eq_false hγt⟩
      · left; by_contra h3; apply h1; intro q i
        refine ⟨fun hu ↦ ?_, fun hd ↦ ?_⟩
        · by_contra hbt; exact h3 ⟨q, i, Or.inl ⟨hu, Bool.eq_true_of_not_eq_false hbt⟩⟩
        · by_contra hgt; exact h3 ⟨q, i, Or.inr ⟨hd, Bool.eq_true_of_not_eq_false hgt⟩⟩
    have hEempty : Epost = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hbg, hγ⟩
      rcases hnot with ⟨q, i, (⟨hu, hbt⟩ | ⟨hd, hgt⟩)⟩ | ⟨i, hd, hgt⟩
      · have h1 := (hbg q i).1
        simp only [schedBeta_def, hu] at h1
        exact Bool.false_ne_true (h1.symm ▸ hbt)
      · have h2 := (hbg q i).2
        simp only [schedGamma_def, hd] at h2
        exact Bool.false_ne_true (h2.symm ▸ hgt)
      · have h3 := hγ i
        simp only [schedGamma_def, hd] at h3
        exact Bool.false_ne_true (h3.symm ▸ hgt)
    have hzero :
        (∏ q : Fin r, ∏ i : Fin net.N,
          (plantBetaPMF net (act q.castSucc) i (bg q i).1).toReal *
            (plantGammaPMF net (act q.castSucc) i (bg q i).2).toReal) *
        (∏ i : Fin net.N, (plantGammaPMF net (act (Fin.last r)) i (γr i)).toReal) = 0 := by
      rcases hnot with ⟨q, i, (⟨hu, hbt⟩ | ⟨hd, hgt⟩)⟩ | ⟨i, hd, hgt⟩
      · have hb0 : (plantBetaPMF net (act q.castSucc) i (bg q i).1).toReal = 0 := by
          rw [plantBetaPMF_toReal_eq, hu, hbt]; simp
        have hi0 : (∏ i' : Fin net.N,
            (plantBetaPMF net (act q.castSucc) i' (bg q i').1).toReal *
              (plantGammaPMF net (act q.castSucc) i' (bg q i').2).toReal) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hb0])
        rw [Finset.prod_eq_zero (Finset.mem_univ q) hi0, zero_mul]
      · have hg0 : (plantGammaPMF net (act q.castSucc) i (bg q i).2).toReal = 0 := by
          rw [plantGammaPMF_toReal_eq, hd, hgt]; simp
        have hi0 : (∏ i' : Fin net.N,
            (plantBetaPMF net (act q.castSucc) i' (bg q i').1).toReal *
              (plantGammaPMF net (act q.castSucc) i' (bg q i').2).toReal) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hg0])
        rw [Finset.prod_eq_zero (Finset.mem_univ q) hi0, zero_mul]
      · have hg0 : (plantGammaPMF net (act (Fin.last r)) i (γr i)).toReal = 0 := by
          rw [plantGammaPMF_toReal_eq, hd, hgt]; simp
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hg0, mul_zero]
    rw [hEempty, measureReal_empty, hzero]

end ChannelCylinderProb

/-! ### Deterministic open-loop plant/controller trajectories and data-shock factorization -/

section DetOpenLoopProxy

/-- Deterministic open-loop tuple `(x, x^s, xhat, buf)` driven by fixed sequences `(w, v, β, γ)`.
-/
noncomputable def detLoopTuple (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    ℕ → (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.v → Fin P.m → ℝ)
  | 0 => (x₀, xs₀, xhat₀, if γ 0 then predictiveCmd P xhat₀ else shiftBuffer P buf₀)
  | k + 1 =>
    let c := detLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ k
    let uk := c.2.2.2 ⟨0, P.hv⟩
    let xk1 := P.A *ᵥ c.1 + P.B *ᵥ uk + w k
    let xP := P.A *ᵥ c.2.1 + P.B *ᵥ uk
    let xh := if β k then xP else P.A *ᵥ c.2.2.1 + P.B *ᵥ uk
    (xk1, xP + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xP), xh,
      if γ (k + 1) then predictiveCmd P xh else shiftBuffer P c.2.2.2)

/-- Agreement of `detLoopTuple` with `plantState`, `sensorEstimate`, `remoteEstimate`, and
`appliedControl`. -/
lemma detLoop_eq (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    let tup := detLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ
    let u k := (tup k).2.2.2 ⟨0, P.hv⟩
    (∀ k, (tup k).1 = plantState P x₀ u w k) ∧
      (∀ k, (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k) ∧
      (∀ k, (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k) ∧
      (∀ k, u k = appliedControl P buf₀ (fun m ↦ (tup m).2.2.1) γ k) := by
  intro tup u
  have hm : ∀ k, (tup k).1 = plantState P x₀ u w k ∧ (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k
      ∧ (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k ∧
      (tup k).2.2.2 = controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [tup, detLoopTuple, plantState_zero]
      · simp [tup, detLoopTuple, sensorEstimate_zero]
      · simp [tup, detLoopTuple, remoteEstimate_zero]
      · simp [tup, detLoopTuple, controlBuffer_zero, remoteEstimate_zero]
    | succ k ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change P.A *ᵥ (tup k).1 + P.B *ᵥ u k + w k = plantState P x₀ u w (k + 1)
        rw [plantState_succ, ih.1]
      · change P.A *ᵥ (tup k).2.1 + P.B *ᵥ u k + P.steadyGain *ᵥ
            (P.C *ᵥ (P.A *ᵥ (tup k).1 + P.B *ᵥ u k + w k) + v (k + 1) -
              P.C *ᵥ (P.A *ᵥ (tup k).2.1 + P.B *ᵥ u k)) =
            sensorEstimate P x₀ xs₀ u w v (k + 1)
        rw [sensorEstimate_succ, plantState_succ, ih.1, ih.2.1]
      · change (if β k then P.A *ᵥ (tup k).2.1 + P.B *ᵥ u k
            else P.A *ᵥ (tup k).2.2.1 + P.B *ᵥ u k) =
            remoteEstimate P x₀ xs₀ xhat₀ u w v β (k + 1)
        rw [remoteEstimate_succ, ih.2.1, ih.2.2.1]
      · have hu_eq : controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k ⟨0, P.hv⟩ =
            u k := (congr_fun ih.2.2.2 ⟨0, P.hv⟩).symm
        change (if γ (k + 1) then predictiveCmd P
              (if β k then P.A *ᵥ (tup k).2.1 + P.B *ᵥ u k
               else P.A *ᵥ (tup k).2.2.1 + P.B *ᵥ u k)
            else shiftBuffer P (tup k).2.2.2) =
            controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ (k + 1)
        rw [controlBuffer_succ, remoteEstimate_succ, ih.2.1, ih.2.2.1, ih.2.2.2]
  exact ⟨fun k ↦ (hm k).1, fun k ↦ (hm k).2.1, fun k ↦ (hm k).2.2.1, fun k ↦ by
    rw [show (fun m ↦ (tup m).2.2.1) = remoteEstimate P x₀ xs₀ xhat₀ u w v β from
      funext fun m ↦ (hm m).2.2.1, appliedControl_apply, ← (hm k).2.2.2]⟩

/-- Data-shock measurability factorization of `detLoopTuple` up to horizon `K`. -/
lemma detLoopTuple_data_factors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N)
    (xhat₀ : Fin (net.plants i).n → ℝ) (buf₀ : Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (β γ : ℕ → Bool) (K : ℕ) :
    ∀ k ≤ K,
      ∃ f : ((idx : dataShockIndices net K) → WncsShockType net idx.1) →
          (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ) ×
          (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).v → Fin (net.plants i).m → ℝ),
        Measurable f ∧ ∀ ω,
          detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) xhat₀ buf₀
            (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k =
            f (fun idx ↦ localShockFun R idx.1 ω) := by
  intro k hk
  induction k with
  | zero =>
    let idx0 : dataShockIndices net K := ⟨Sum.inl (), mem_dataShockIndices_init net K⟩
    have h0 : Measurable (fun p : (idx : dataShockIndices net K) → WncsShockType net idx.1 ↦
        ((p idx0 i).1, (p idx0 i).1 - (p idx0 i).2, xhat₀,
          if γ 0 then predictiveCmd (net.plants i) xhat₀
          else shiftBuffer (net.plants i) buf₀)) := by
      have hx0 : Measurable (fun p : (idx : dataShockIndices net K) → WncsShockType net idx.1 ↦
          (p idx0 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp (measurable_pi_apply idx0))
      have hes0 : Measurable (fun p : (idx : dataShockIndices net K) → WncsShockType net idx.1 ↦
          (p idx0 i).2) :=
        measurable_snd.comp ((measurable_pi_apply i).comp (measurable_pi_apply idx0))
      exact hx0.prodMk ((hx0.sub hes0).prodMk (measurable_const.prodMk measurable_const))
    exact ⟨_, h0, fun ω ↦ by simp [detLoopTuple, idx0]⟩
  | succ k ih =>
    obtain ⟨g, hg, hgeq⟩ := ih (by omega)
    let gx := fun p ↦ (g p).1
    let gxs := fun p ↦ (g p).2.1
    let gxhat := fun p ↦ (g p).2.2.1
    let gbuf := fun p ↦ (g p).2.2.2
    have hgx : Measurable gx := measurable_fst.comp hg
    have hgxs : Measurable gxs := (measurable_fst.comp measurable_snd).comp hg
    have hgxhat : Measurable gxhat :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hg
    have hgbuf : Measurable gbuf :=
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hg
    let gu := fun p ↦ gbuf p ⟨0, (net.plants i).hv⟩
    have hgu : Measurable gu :=
      Measurable.comp (measurable_pi_apply (⟨0, (net.plants i).hv⟩ : Fin (net.plants i).v)) hgbuf
    let idxW : dataShockIndices net K :=
      ⟨Sum.inr (Sum.inl (i, k)), mem_dataShockIndices_w i hk⟩
    let idxV : dataShockIndices net K :=
      ⟨Sum.inr (Sum.inr (Sum.inl (i, k))), mem_dataShockIndices_v i hk⟩
    let xNext := fun p ↦ (net.plants i).A *ᵥ gx p + (net.plants i).B *ᵥ gu p + p idxW
    have hxNext : Measurable xNext :=
      ((measurable_mulVec (net.plants i).A hgx).add
        (measurable_mulVec (net.plants i).B hgu)).add (measurable_pi_apply idxW)
    let xP := fun p ↦ (net.plants i).A *ᵥ gxs p + (net.plants i).B *ᵥ gu p
    have hxP : Measurable xP :=
      (measurable_mulVec (net.plants i).A hgxs).add (measurable_mulVec (net.plants i).B hgu)
    let xsNext := fun p ↦
      xP p + (net.plants i).steadyGain *ᵥ
        ((net.plants i).C *ᵥ xNext p + p idxV - (net.plants i).C *ᵥ xP p)
    have hxsNext : Measurable xsNext :=
      hxP.add (measurable_mulVec (net.plants i).steadyGain
        (((measurable_mulVec (net.plants i).C hxNext).add (measurable_pi_apply idxV)).sub
          (measurable_mulVec (net.plants i).C hxP)))
    let xhNext := fun p ↦
      if β k then xP p else (net.plants i).A *ᵥ gxhat p + (net.plants i).B *ᵥ gu p
    have hxhNext : Measurable xhNext := by
      dsimp only [xhNext]
      by_cases hβ : β k
      · simp only [hβ, ↓reduceIte]; exact hxP
      · simp only [hβ, Bool.false_eq_true, ↓reduceIte]
        exact (measurable_mulVec (net.plants i).A hgxhat).add
          (measurable_mulVec (net.plants i).B hgu)
    let bufNext := fun p ↦
      if γ (k + 1) then predictiveCmd (net.plants i) (xhNext p)
      else shiftBuffer (net.plants i) (gbuf p)
    have hbufNext : Measurable bufNext := by
      dsimp only [bufNext]
      by_cases hγ : γ (k + 1)
      · simp only [hγ, ↓reduceIte]
        refine Measurable.of_eval fun j ↦ ?_
        simp only [predictiveCmd_apply]
        exact measurable_mulVec _ hxhNext
      · simp only [hγ, Bool.false_eq_true, ↓reduceIte]
        refine Measurable.of_eval fun j ↦ ?_
        simp only [shiftBuffer_apply]
        split_ifs with hj
        · exact (measurable_pi_apply ⟨(j : ℕ) + 1, hj⟩).comp hgbuf
        · exact measurable_const
    refine ⟨fun p ↦ (xNext p, xsNext p, xhNext p, bufNext p),
      hxNext.prodMk (hxsNext.prodMk (hxhNext.prodMk hbufNext)), fun ω ↦ ?_⟩
    simp only [detLoopTuple, hgeq ω, xNext, xsNext, xhNext, bufNext, xP, gu, gx, gxs, gxhat, gbuf,
      idxW, idxV, localShockFun_w, localShockFun_v]

/-- Pathwise agreement between closed-loop trajectories and `detLoopTuple` whenever ACKs match.
-/
lemma cl_eq_detLoop_of_agree {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (ω : Ω) (β γ : ℕ → Bool) (K : ℕ)
    (hβ : ∀ t < K, clBeta π R xhat0 buf0 i t ω = β t)
    (hγ : ∀ t ≤ K, clGamma π R xhat0 buf0 i t ω = γ t) :
    ∀ k ≤ K,
      clPlant π R xhat0 buf0 i k ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k).1 ∧
      clSensorEst π R xhat0 buf0 i k ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k).2.1 ∧
      clRemoteEst π R xhat0 buf0 i k ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k).2.2.1 ∧
      clBuf π R xhat0 buf0 i k ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k).2.2.2 := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [clPlant_eq_plantState, plantState_zero]; rfl
    · rw [clSensorEst_eq_sensorEstimate, sensorEstimate_zero]; rfl
    · rw [clRemoteEst_eq_remoteEstimate, remoteEstimate_zero]; rfl
    · rw [clBuf_eq_controlBuffer, controlBuffer_zero, clRemoteEst_eq_remoteEstimate,
        remoteEstimate_zero, hγ 0 (Nat.zero_le K)]
      rfl
  | succ k ih =>
    obtain ⟨ihx, ihxs, ihxhat, ihbuf⟩ := ih (by omega)
    have hclk_u : clControl π R xhat0 buf0 i k ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ k).2.2.2 ⟨0, (net.plants i).hv⟩ := by
      rw [clControl_eq_appliedControl, appliedControl_apply, ← clBuf_eq_controlBuffer, ihbuf]
    have hxNext : clPlant π R xhat0 buf0 i (k + 1) ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (k + 1)).1 := by
      rw [clPlant_eq_plantState, plantState_succ, ← clPlant_eq_plantState, ihx, hclk_u]
      rfl
    have hxhNext : clRemoteEst π R xhat0 buf0 i (k + 1) ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (k + 1)).2.2.1 := by
      rw [clRemoteEst_eq_remoteEstimate, remoteEstimate_succ, ← clSensorEst_eq_sensorEstimate,
        ← clRemoteEst_eq_remoteEstimate, ihxs, ihxhat, hclk_u, hβ k (by omega)]
      rfl
    have hxsNext : clSensorEst π R xhat0 buf0 i (k + 1) ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (k + 1)).2.1 := by
      rw [clSensorEst_eq_sensorEstimate, sensorEstimate_succ, ← clSensorEst_eq_sensorEstimate,
        ← clPlant_eq_plantState, hxNext, ihxs, hclk_u]
      rfl
    have hbufNext : clBuf π R xhat0 buf0 i (k + 1) ω =
        (detLoopTuple (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
          (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (k + 1)).2.2.2 := by
      rw [clBuf_eq_controlBuffer, controlBuffer_succ, ← clBuf_eq_controlBuffer,
        hxhNext, ihbuf, hγ (k + 1) hk]
      rfl
    exact ⟨hxNext, hxsNext, hxhNext, hbufNext⟩

end DetOpenLoopProxy

end Papers.arxiv_2109_12562
