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

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2109_12562.StabilitySufficiencyAux

/-!
# Stability Necessity: Downlink Necessary Condition and Cesàro Helpers

Proves the Cesàro linear-growth contradiction helper, shared complex eigenvector projection
lemmas, and the general causal-policy downlink necessary condition
`necessary_downlink_of_isMeanSquareStable` for `arXiv:2109.12562v5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.12562».false_of_cesaro_bdd_linear_growth`
- `Papers.«arxiv-2109.12562».hasBoundedInitEnergy_of_isMeanSquareStable`
- `Papers.«arxiv-2109.12562».necessary_downlink_of_isMeanSquareStable`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  Section III, Theorem 1(b), downlink necessity bound (detailed proof deferred to [28] in
  `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Cesàro contradiction, MSS helpers, and shared complex projection helpers -/

section NecessityHelpers

/-- Contradiction between Cesàro boundedness of a nonnegative sequence and linear lower growth
starting at some index `k₀`. -/
lemma false_of_cesaro_bdd_linear_growth {f : ℕ → ℝ} {C : ℝ}
    (hf_nn : ∀ k, 0 ≤ f k)
    (hCes : ∀ K : ℕ, 1 ≤ K → (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f k ≤ C)
    (k₀ : ℕ) {c₀ c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlin : ∀ k : ℕ, k₀ ≤ k → c₀ + c₁ * ((k - k₀ : ℕ) : ℝ) ≤ f k) : False := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((2 * max C 0 + 1 - c₀) / c₁)
  let N₁ : ℕ := max k₀ 1 + d
  have hN₁_k₀ : k₀ ≤ N₁ := le_trans (le_max_left k₀ 1) (Nat.le_add_right _ _)
  have hN₁_pos : 1 ≤ N₁ := le_trans (le_max_right k₀ 1) (Nat.le_add_right _ _)
  have hd_sub : (d : ℝ) ≤ ((N₁ - k₀ : ℕ) : ℝ) := by
    exact_mod_cast show d ≤ N₁ - k₀ by dsimp only [N₁]; have := le_max_left k₀ 1; omega
  have hlower : 2 * max C 0 + 1 ≤ c₀ + c₁ * ((N₁ - k₀ : ℕ) : ℝ) := by
    have hd' : 2 * max C 0 + 1 - c₀ < c₁ * (d : ℝ) := by
      have h := (div_lt_iff₀ hc₁).mp hd; linarith
    have hmul : c₁ * (d : ℝ) ≤ c₁ * ((N₁ - k₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hd_sub hc₁.le
    linarith
  let K : ℕ := 2 * N₁
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hN₁_real : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
  have hsub : Finset.Icc N₁ K ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_left hN₁_pos
  have hsum_sub : ∑ k ∈ Finset.Icc N₁ K, f k ≤ ∑ k ∈ Finset.Icc 1 K, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nn k
  have hterm : ∀ k ∈ Finset.Icc N₁ K, 2 * max C 0 + 1 ≤ f k := by
    intro k hk
    have hk1 : N₁ ≤ k := (Finset.mem_Icc.mp hk).1
    have hsubk : ((N₁ - k₀ : ℕ) : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) := by
      exact_mod_cast show N₁ - k₀ ≤ k - k₀ by omega
    have h1 := hlin k (hN₁_k₀.trans hk1)
    linarith [mul_le_mul_of_nonneg_left hsubk hc₁.le]
  have hcard : N₁ ≤ (Finset.Icc N₁ K).card := by rw [Nat.card_Icc]; dsimp only [K]; omega
  have hsum_low : (N₁ : ℝ) * (2 * max C 0 + 1) ≤ ∑ k ∈ Finset.Icc N₁ K, f k := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (N₁ : ℝ) * (2 * max C 0 + 1) ≤ ((Finset.Icc N₁ K).card : ℝ) * (2 * max C 0 + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith [le_max_right C 0])
    exact h2.trans h1
  have havg : max C 0 + 1 / 2 ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f k := by
    have h1 : (K : ℝ)⁻¹ * ((N₁ : ℝ) * (2 * max C 0 + 1)) ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f k :=
      mul_le_mul_of_nonneg_left (hsum_low.trans hsum_sub) (inv_nonneg.mpr hK_real.le)
    have hK_eq : (K : ℝ) = 2 * (N₁ : ℝ) := by push_cast [K]; rfl
    have heq : (K : ℝ)⁻¹ * ((N₁ : ℝ) * (2 * max C 0 + 1)) = max C 0 + 1 / 2 := by
      rw [hK_eq]; field_simp [hN₁_real.ne']
    linarith
  linarith [hCes K hK_pos, le_max_left C 0]

/-- Mean-square stability of closed-loop plant trajectories implies `HasBoundedInitEnergy`. -/
lemma hasBoundedInitEnergy_of_isMeanSquareStable {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hMSS : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω)) : HasBoundedInitEnergy R := by
  refine (hasBoundedInitEnergy_iff_integrable_dotProduct R).mpr fun i ↦ ?_
  have hInt := ((isMeanSquareStable_iff_exists_bound _ _ _).mp hMSS i).1 0
  simpa [clPlant_eq_plantState, plantState_zero] using hInt

/-- One-step complex left-eigenvector projection identity. -/
lemma complex_vec_dot_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℂ) (μ : ℂ)
    (heig : (A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v)
    (x w : Fin n → ℝ) :
    v ⬝ᵥ (fun j ↦ ((A *ᵥ x + w) j : ℂ)) =
      μ * (v ⬝ᵥ (fun j ↦ (x j : ℂ))) + v ⬝ᵥ (fun j ↦ (w j : ℂ)) := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  let xC : Fin n → ℂ := fun j ↦ (x j : ℂ)
  let wC : Fin n → ℂ := fun j ↦ (w j : ℂ)
  have hAx : (fun j ↦ ((A *ᵥ x) j : ℂ)) = AC *ᵥ xC := by
    ext j; simp [AC, xC, mulVec, dotProduct]
  have hadd : (fun j ↦ ((A *ᵥ x + w) j : ℂ)) = AC *ᵥ xC + wC := by
    ext j; simp only [Pi.add_apply, Complex.ofReal_add]
    exact congrArg (· + wC j) (congrFun hAx j)
  rw [hadd, dotProduct_add, dotProduct_mulVec,
    show v ᵥ* AC = ACᵀ *ᵥ v from by ext j; simp [vecMul, mulVec, dotProduct, mul_comm],
    heig, smul_dotProduct, smul_eq_mul]

/-- $L^2$ integrability of a complex linear functional of the closed-loop plant state. -/
lemma complex_vec_dot_memLp {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (v : Fin (net.plants i).n → ℂ) (k : ℕ) :
    MemLp (fun ω ↦ v ⬝ᵥ (fun j ↦ (clPlant π R xhat0 buf0 i k ω j : ℂ))) 2 P := by
  simp only [dotProduct]
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  exact (Complex.ofRealCLM.comp_memLp' (memLp_clPlant π R hInit xhat0 buf0 i k j)).const_mul (v j)

/-- Past-shock measurability factorization of a complex linear functional of `clPlant`. -/
lemma complex_vec_dot_factors_past {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (v : Fin (net.plants i).n → ℂ) (k : ℕ) :
    ∃ g : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → ℂ,
      Measurable g ∧
      (fun ω ↦ v ⬝ᵥ (fun j ↦ (clPlant π R xhat0 buf0 i k ω j : ℂ))) =
        g ∘ shockRestr R (pastShockIndices net k) := by
  obtain ⟨fx, hfx, hEq⟩ := clPlant_factors_past π R xhat0 buf0 i k
  let φ : (Fin (net.plants i).n → ℝ) → ℂ := fun x ↦ v ⬝ᵥ (fun j ↦ (x j : ℂ))
  have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))
  refine ⟨φ ∘ fx, hφ.comp hfx, ?_⟩
  ext ω; simp [φ, congrArg (fun fn ↦ fn ω) hEq]

/-- Squared norm of an $L^2$ function is integrable. -/
lemma integrable_norm_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (hf.norm.integrable_mul hf.norm).congr (Eventually.of_forall fun ω ↦ by simp [sq])

/-- Congruence of set integrals on a null-measurable set. -/
lemma setIntegral_congr_fun₀ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set Ω} (hs : NullMeasurableSet s P)
    {f g : Ω → E} (h : ∀ ω ∈ s, f ω = g ω) :
    ∫ ω in s, f ω ∂P = ∫ ω in s, g ω ∂P := by
  rw [← integral_indicator₀ hs, ← integral_indicator₀ hs]
  congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [hω, h]

end NecessityHelpers

/-! ### Downlink necessary condition (`necessary_downlink_of_isMeanSquareStable`) -/

section DownlinkNecessity

private lemma clControl_zero_of_no_gamma_suffix {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {t r : ℕ} (htv : t + (net.plants i).v ≤ r + 1) (ω : Ω)
    (hγ : ∀ a, t ≤ a → a ≤ r → clGamma π R xhat0 buf0 i a ω = false) :
    clControl π R xhat0 buf0 i r ω = 0 := by
  let Pl := net.plants i
  have hv1 : 1 ≤ Pl.v := Pl.hv
  let γ := fun a ↦ clGamma π R xhat0 buf0 i a ω
  rw [clControl_eq_appliedControl]
  by_cases hrec : ∃ a ≤ r, γ a = true
  · have hno : ∀ a, t ≤ a → a ≤ r → γ a = false := hγ
    have hex : ∃ s < t, s ≤ r ∧ γ s = true ∧ ∀ a, s < a → a ≤ r → γ a = false := by
      classical
      let S := (Finset.Icc 0 r).filter fun a ↦ γ a = true
      obtain ⟨a₀, ha₀r, ha₀⟩ := hrec
      have hS : S.Nonempty :=
        ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha₀r⟩, ha₀⟩⟩
      let s := S.max' hS
      have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hsr : s ≤ r := (Finset.mem_Icc.mp hs_mem.1).2
      have hst : s < t := by
        by_contra hle
        exact absurd hs_mem.2 (by rw [hno s (by omega) hsr]; decide)
      refine ⟨s, hst, hsr, hs_mem.2, fun a hsa har ↦ ?_⟩
      by_contra hfalse
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, har⟩,
        Bool.eq_true_of_not_eq_false hfalse⟩
      have := Finset.le_max' S a haS
      omega
    obtain ⟨s, hst, hsr, hs, hnos⟩ := hex
    have hlt_a : Pl.v < actuatorAoi 2 γ r := by
      have haoi : ∀ d, (∀ a, s < a → a ≤ s + d → γ a = false) →
          actuatorAoi 2 γ (s + d) = d + 1 := by
        intro d hd
        induction d with
        | zero => rcases s with _ | s <;> simp [hs]
        | succ d ih =>
          have hfalse : γ (s + d + 1) = false := hd (s + d + 1) (by omega) le_rfl
          rw [← add_assoc, actuatorAoi_succ]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih fun a ha1 ha2 ↦ hd a ha1 (by omega)]
      have hrs : s + (r - s) = r := by omega
      have h := haoi (r - s) fun a ha1 ha2 ↦ hnos a ha1 (hrs ▸ ha2)
      rw [hrs] at h
      dsimp only [Pl] at *
      omega
    rw [appliedControl_eq Pl (buf0 i) _ 2 γ hrec,
      Pl.phi_pow_eq_zero_of_le (by omega), Matrix.mul_zero, zero_mulVec]
  · push Not at hrec
    have hall : ∀ a ≤ r, γ a = false := fun a ha ↦ Bool.eq_false_iff.mpr (hrec a ha)
    have hbuf : ∀ a ≤ r, ∀ j : Fin Pl.v,
        controlBuffer Pl (buf0 i) (fun t' ↦ clRemoteEst π R xhat0 buf0 i t' ω) γ a j =
          if h : (j : ℕ) + a + 1 < Pl.v then buf0 i ⟨(j : ℕ) + a + 1, h⟩ else 0 := by
      intro a ha
      induction a with
      | zero =>
        intro j
        rw [controlBuffer_zero]
        simp only [hall 0 ha, Bool.false_eq_true, ↓reduceIte, shiftBuffer_apply]
      | succ a ih =>
        intro j
        rw [controlBuffer_succ]
        simp only [hall (a + 1) ha, Bool.false_eq_true, ↓reduceIte, shiftBuffer_apply]
        split_ifs with hj1 hj2
        · have := ih (by omega) ⟨(j : ℕ) + 1, hj1⟩
          have hlt' : (j : ℕ) + 1 + a + 1 < Pl.v := by omega
          simpa [hlt', hj2, show (j : ℕ) + 1 + a + 1 = (j : ℕ) + (a + 1) + 1 by omega] using this
        · have := ih (by omega) ⟨(j : ℕ) + 1, hj1⟩
          have hnot' : ¬((j : ℕ) + 1 + a + 1 < Pl.v) := by omega
          simpa [hnot'] using this
        · exfalso; omega
        · rfl
    rw [appliedControl_apply, hbuf r le_rfl ⟨0, Pl.hv⟩]
    have hnot : ¬(r + 1 < Pl.v) := by dsimp only [Pl] at *; omega
    simp [hnot]

private def dnEvent {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r t : ℕ) : Set Ω :=
  if t = 0 then {ω | lastTrueOpt (fun a ↦ clGamma π R xhat0 buf0 i a ω) r = none}
  else {ω | lastTrueOpt (fun a ↦ clGamma π R xhat0 buf0 i a ω) r = some (t - 1)}

private lemma dnEvent_succ {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {r t : ℕ} (htr : t ≤ r) :
    dnEvent π R xhat0 buf0 i (r + 1) t =
      dnEvent π R xhat0 buf0 i r t ∩ {ω | clGamma π R xhat0 buf0 i r ω = false} := by
  ext ω; simp only [dnEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte, lastTrueOpt_none_iff]
    refine ⟨fun h ↦ ⟨fun a ha ↦ h a (Nat.lt_succ_of_lt ha), h r (Nat.lt_succ_self r)⟩,
      fun ⟨h1, h2⟩ a ha ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl <;> [exact h1 a hlt; exact h2]
  · simp only [ht0, ↓reduceIte, lastTrueOpt_some_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨by omega, h1, fun a ha1 ha2 ↦ h2 a ha1 (Nat.lt_succ_of_lt ha2)⟩,
        h2 r (by omega) (Nat.lt_succ_self r)⟩,
      fun ⟨⟨ha0, h1, h2⟩, hr⟩ ↦ ⟨by omega, h1, fun a ha1 ha2 ↦ ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha2 with hlt | rfl <;> [exact h2 a ha1 hlt; exact hr]

private lemma dnEvent_factors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r t : ℕ) :
    ∃ A : Set ((idx : pastShockIndices net r) → WncsShockType net idx.1),
      MeasurableSet A ∧
        dnEvent π R xhat0 buf0 i r t = shockRestr R (pastShockIndices net r) ⁻¹' A := by
  have hγ : ∀ a : Fin r, ∃ f : ((idx : pastShockIndices net r) → WncsShockType net idx.1) → Bool,
      Measurable f ∧ (fun ω ↦ clGamma π R xhat0 buf0 i a.1 ω) =
        f ∘ shockRestr R (pastShockIndices net r) := fun a ↦
    clGamma_factors_of_mem π R xhat0 buf0 (pastShockIndices_mono net (Nat.le_of_lt a.2))
      (fun m ↦ mem_pastShockIndices_chC m i a.2)
  choose fg hfg_m hfg_eq using hγ
  have hfg_pw : ∀ (a : Fin r) (ω : Ω),
      clGamma π R xhat0 buf0 i a.1 ω = fg a (shockRestr R (pastShockIndices net r) ω) :=
    fun a ω ↦ congrFun (hfg_eq a) ω
  let vec : ((idx : pastShockIndices net r) → WncsShockType net idx.1) → Fin r → Bool :=
    fun p a ↦ fg a p
  have hvec : Measurable vec := Measurable.of_eval fun a ↦ hfg_m a
  by_cases ht0 : t = 0
  · subst ht0
    let A : Set ((idx : pastShockIndices net r) → WncsShockType net idx.1) :=
      vec ⁻¹' {b | ∀ a : Fin r, b a = false}
    refine ⟨A, hvec .of_discrete, ?_⟩
    ext ω; simp only [dnEvent, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, A, vec]
    refine ⟨fun h a ↦ ?_, fun h a ha ↦ ?_⟩
    · rw [← hfg_pw a ω]; exact h a.1 a.2
    · have ha' := h ⟨a, ha⟩; rw [← hfg_pw ⟨a, ha⟩ ω] at ha'; exact ha'
  · by_cases htr : t ≤ r
    · let s₀ : Fin r := ⟨t - 1, by omega⟩
      let A : Set ((idx : pastShockIndices net r) → WncsShockType net idx.1) :=
        vec ⁻¹' {b | b s₀ = true ∧ ∀ a : Fin r, s₀.1 < a.1 → b a = false}
      refine ⟨A, hvec .of_discrete, ?_⟩
      ext ω; simp only [dnEvent, ht0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, A, vec]
      refine ⟨fun ⟨_, hs, hno⟩ ↦ ⟨?_, fun a ha ↦ ?_⟩,
          fun ⟨hs, hno⟩ ↦ ⟨by omega, ?_, fun a ha1 ha2 ↦ ?_⟩⟩
      · rw [← hfg_pw s₀ ω]; exact hs
      · rw [← hfg_pw a ω]; exact hno a.1 ha a.2
      · rw [← hfg_pw s₀ ω] at hs; exact hs
      · have := hno ⟨a, ha2⟩ ha1; rw [← hfg_pw ⟨a, ha2⟩ ω] at this; exact this
    · refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext ω; simp only [dnEvent, ht0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_empty_iff_false,
        Set.mem_preimage, Set.mem_ofPred_eq, iff_false, not_and]
      intro h _; omega

private lemma dnEvent_all_false_union {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r v : ℕ) :
    (⋃ t ∈ Finset.Icc 0 (r - v), dnEvent π R xhat0 buf0 i r t) =
      {ω | ∀ a, r - v ≤ a → a < r → clGamma π R xhat0 buf0 i a ω = false} := by
  ext ω; simp only [Set.mem_iUnion, Finset.mem_Icc, zero_le, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, htrv, ht⟩ a ha1 ha2
    by_cases ht0 : t = 0
    · simp only [dnEvent, ht0, ↓reduceIte, lastTrueOpt_none_iff] at ht; exact ht a ha2
    · simp only [dnEvent, ht0, ↓reduceIte, lastTrueOpt_some_iff] at ht
      exact ht.2.2 a (by omega) ha2
  · intro hall
    cases hopt : lastTrueOpt (fun a ↦ clGamma π R xhat0 buf0 i a ω) r with
    | none => exact ⟨0, Nat.zero_le _, by simp [dnEvent, hopt]⟩
    | some s =>
      obtain ⟨hsr, hs, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hopt
      have hslt : s < r - v := by
        by_contra hle
        exact absurd (hall s (by omega) hsr) (by simp [hs])
      exact ⟨s + 1, by omega, by simp [dnEvent, hopt]⟩

private lemma dnEvent_pairwiseDisjoint {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (r : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (dnEvent π R xhat0 buf0 i r) := by
  intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
  dsimp only [dnEvent, Set.mem_ofPred_eq] at ha hb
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

private lemma dn_window_prob_ge {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (a d : ℕ) :
    (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i)) ^ d ≤
      P.real {ω | ∀ t, a ≤ t → t < a + d → clGamma π R xhat0 buf0 i t ω = false} := by
  have := R.hProb
  let ξc := Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i)
  have hξc_nn : 0 ≤ ξc := Finset.le_inf' _ _ fun m _ ↦ (net.xiCBar_mem_Icc m i).1
  induction d with
  | zero =>
    have huniv :
        {ω | ∀ t, a ≤ t → t < a + 0 → clGamma π R xhat0 buf0 i t ω = false} = Set.univ := by
      ext ω; simp only [add_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro t ht1 ht2; omega
    rw [pow_zero, huniv, probReal_univ]
  | succ d ih =>
    let S := {ω | ∀ t, a ≤ t → t < a + d → clGamma π R xhat0 buf0 i t ω = false}
    have hS_fac : ∃ A : Set ((idx : pastShockIndices net (a + d)) → WncsShockType net idx.1),
        MeasurableSet A ∧ S = shockRestr R (pastShockIndices net (a + d)) ⁻¹' A := by
      have hγ : ∀ t : Fin d, ∃ f : ((idx : pastShockIndices net (a + d)) →
          WncsShockType net idx.1) → Bool,
          Measurable f ∧ (fun ω ↦ clGamma π R xhat0 buf0 i (a + t.1) ω) =
            f ∘ shockRestr R (pastShockIndices net (a + d)) := fun t ↦
        clGamma_factors_of_mem π R xhat0 buf0 (pastShockIndices_mono net (by omega))
          (fun m ↦ mem_pastShockIndices_chC m i (by omega))
      choose fg hfg_m hfg_eq using hγ
      have hfg_pw : ∀ (t : Fin d) (ω : Ω),
          clGamma π R xhat0 buf0 i (a + t.1) ω =
            fg t (shockRestr R (pastShockIndices net (a + d)) ω) :=
        fun t ω ↦ congrFun (hfg_eq t) ω
      let vec : ((idx : pastShockIndices net (a + d)) → WncsShockType net idx.1) →
          Fin d → Bool := fun p t ↦ fg t p
      refine ⟨vec ⁻¹' {b | ∀ t, b t = false}, (Measurable.of_eval hfg_m) .of_discrete, ?_⟩
      ext ω; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, vec]
      refine ⟨fun h t ↦ ?_, fun h t ht1 ht2 ↦ ?_⟩
      · rw [← hfg_pw t ω]; exact h (a + t.1) (Nat.le_add_right a t.1) (by omega)
      · have h1 := h ⟨t - a, by omega⟩; rw [← hfg_pw ⟨t - a, by omega⟩ ω] at h1
        simpa [show a + (t - a) = t by omega] using h1
    have hstep := shrink_downlink_step π R xhat0 buf0 i (a + d) hS_fac
      ⟨fun _ ↦ 1, measurable_const, rfl⟩ (integrable_const 1) (fun _ ↦ zero_le_one)
    have hstep' : ξc * P.real S ≤
        P.real (S ∩ {ω | clGamma π R xhat0 buf0 i (a + d) ω = false}) := by
      simpa [ξc, setIntegral_const, smul_eq_mul, mul_one] using hstep
    have heq : S ∩ {ω | clGamma π R xhat0 buf0 i (a + d) ω = false} =
        {ω | ∀ t, a ≤ t → t < a + (d + 1) → clGamma π R xhat0 buf0 i t ω = false} := by
      ext ω; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ t ht1 ht2 ↦ ?_,
        fun h ↦ ⟨fun t ht1 ht2 ↦ h t ht1 (by omega), h (a + d) (by omega) (by omega)⟩⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht2) with hlt | rfl
      · exact h1 t ht1 hlt
      · exact h2
    rw [heq] at hstep'
    calc ξc ^ (d + 1) = ξc * ξc ^ d := by rw [pow_succ']
      _ ≤ ξc * P.real S := mul_le_mul_of_nonneg_left ih hξc_nn
      _ ≤ P.real {ω | ∀ t, a ≤ t → t < a + (d + 1) → clGamma π R xhat0 buf0 i t ω = false} :=
        hstep'

private lemma dn_step_lower {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (μ : ℂ) (v : Fin (net.plants i).n → ℂ)
    (heig : ((net.plants i).A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v)
    {r t : ℕ} (htr : t ≤ r) (htv : t + (net.plants i).v ≤ r + 1) :
    let Z k ω := v ⬝ᵥ (fun j ↦ (clPlant π R xhat0 buf0 i k ω j : ℂ))
    let qv := (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re
    let ξc := Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i)
    ‖μ‖ ^ 2 * ξc * ∫ ω in dnEvent π R xhat0 buf0 i r t, ‖Z r ω‖ ^ 2 ∂P +
        qv * P.real (dnEvent π R xhat0 buf0 i (r + 1) t) ≤
      ∫ ω in dnEvent π R xhat0 buf0 i (r + 1) t, ‖Z (r + 1) ω‖ ^ 2 ∂P := by
  classical
  dsimp only
  let Z k ω := v ⬝ᵥ (fun j ↦ (clPlant π R xhat0 buf0 i k ω j : ℂ))
  let η ω := v ⬝ᵥ (fun j ↦ (R.w i r ω j : ℂ))
  let qv := (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re
  let ξc := Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i)
  let S : Finset (WncsShockIdx net.N net.M) := pastShockIndices net r ∪
    Finset.univ.image fun m ↦ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, r)))) :
      WncsShockIdx net.N net.M)
  have hS_sub : pastShockIndices net r ⊆ S := Finset.subset_union_left
  have hnotW : (Sum.inr (Sum.inl (i, r)) : WncsShockIdx net.N net.M) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists]
    exact ⟨notMem_pastShockIndices_w i le_rfl, fun m h ↦ by cases h⟩
  obtain ⟨AE, hAE_m, hAE_eq⟩ := dnEvent_factors π R xhat0 buf0 i r t
  obtain ⟨fγ, hfγ_m, hfγ_eq⟩ := clGamma_factors_of_mem π R xhat0 buf0 hS_sub
    (fun m ↦ by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨m, rfl⟩)
  obtain ⟨AE', hAE'_m, hAE'_eq⟩ := setFactors_of_subset R hS_sub ⟨AE, hAE_m, hAE_eq⟩
  have hEv_fac : ∃ A : Set ((idx : S) → WncsShockType net idx.1), MeasurableSet A ∧
      dnEvent π R xhat0 buf0 i (r + 1) t = shockRestr R S ⁻¹' A := by
    refine ⟨AE' ∩ fγ ⁻¹' {false}, hAE'_m.inter (hfγ_m (measurableSet_singleton false)), ?_⟩
    rw [dnEvent_succ π R xhat0 buf0 i htr, hAE'_eq]
    ext ω; simp [congrArg (fun fn ↦ fn ω) hfγ_eq]
  have hZ_fac := factors_of_subset R hS_sub (complex_vec_dot_factors_past π R xhat0 buf0 i v r)
  have hZ_L2 := complex_vec_dot_memLp π R hInit xhat0 buf0 i v r
  obtain ⟨hη_L2, hη_mean, hη_var⟩ := eta_moments R i v r
  have hη_fac : ∃ g : WncsShockType net (Sum.inr (Sum.inl (i, r))) → ℂ,
      Measurable g ∧ η = g ∘ necShockFun R (Sum.inr (Sum.inl (i, r))) := by
    let g : (Fin (net.plants i).n → ℝ) → ℂ := fun w ↦ v ⬝ᵥ (fun j ↦ (w j : ℂ))
    have hg : Measurable g := Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))
    refine ⟨g, hg, ?_⟩
    rw [necShockFun_w]; rfl
  have hInd := setIntegral_norm_sq_add_of_indep R hnotW hEv_fac hZ_fac hη_fac hZ_L2 hη_L2 hη_mean μ
  rw [hη_var] at hInd
  have hZ_congr : ∫ ω in dnEvent π R xhat0 buf0 i (r + 1) t, ‖Z (r + 1) ω‖ ^ 2 ∂P =
      ∫ ω in dnEvent π R xhat0 buf0 i (r + 1) t, ‖μ * Z r ω + η ω‖ ^ 2 ∂P := by
    refine setIntegral_congr_fun₀ (nullMeasurableSet_of_setFactors hEv_fac) fun ω hω ↦ ?_
    have hγ_all : ∀ a, t ≤ a → a ≤ r → clGamma π R xhat0 buf0 i a ω = false := by
      intro a ha1 ha2
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [dnEvent, ↓reduceIte, lastTrueOpt_none_iff, Set.mem_ofPred_eq] at hω
        exact hω a (by omega)
      · simp only [dnEvent, ht0, ↓reduceIte, lastTrueOpt_some_iff, Set.mem_ofPred_eq] at hω
        exact hω.2.2 a (by omega) (by omega)
    have hu0 := clControl_zero_of_no_gamma_suffix π R xhat0 buf0 i htv ω hγ_all
    have hx_eq : clPlant π R xhat0 buf0 i (r + 1) ω =
        (net.plants i).A *ᵥ clPlant π R xhat0 buf0 i r ω + R.w i r ω := by
      rw [clPlant_eq_plantState, plantState_succ, ← clPlant_eq_plantState, hu0, mulVec_zero,
        add_zero]
    dsimp only [Z, η]
    rw [hx_eq, complex_vec_dot_step (net.plants i).A v μ heig]
  have hshrink := shrink_downlink_step π R xhat0 buf0 i r ⟨AE, hAE_m, hAE_eq⟩
    (by
      obtain ⟨g, hg, hgEq⟩ := complex_vec_dot_factors_past π R xhat0 buf0 i v r
      exact ⟨fun p ↦ ‖g p‖ ^ 2, (continuous_norm.pow 2).measurable.comp hg,
        by ext ω; simp [congrArg (fun fn ↦ fn ω) hgEq]⟩)
    (integrable_norm_sq_of_memLp hZ_L2) (fun _ ↦ sq_nonneg _)
  rw [← dnEvent_succ π R xhat0 buf0 i htr] at hshrink
  rw [hZ_congr, hInd]
  have hmul : ‖μ‖ ^ 2 * (ξc * ∫ ω in dnEvent π R xhat0 buf0 i r t, ‖Z r ω‖ ^ 2 ∂P) ≤
      ‖μ‖ ^ 2 * ∫ ω in dnEvent π R xhat0 buf0 i (r + 1) t, ‖Z r ω‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_left hshrink (sq_nonneg _)
  linarith [show ‖μ‖ ^ 2 * ξc * ∫ ω in dnEvent π R xhat0 buf0 i r t, ‖Z r ω‖ ^ 2 ∂P =
    ‖μ‖ ^ 2 * (ξc * ∫ ω in dnEvent π R xhat0 buf0 i r t, ‖Z r ω‖ ^ 2 ∂P) by ring,
    show qv * P.real (dnEvent π R xhat0 buf0 i (r + 1) t) =
      P.real (dnEvent π R xhat0 buf0 i (r + 1) t) * qv by ring]

/-- **Downlink necessary condition**: under any causal policy stabilizing `net` in mean square,
every plant `i` satisfies $\rho(\mathbf{A}_i)^2 \min_m \bar{\xi}^c_{m,i} < 1$. -/
theorem necessary_downlink_of_isMeanSquareStable {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hMSS : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω))
    (i : Fin net.N) :
    plantSpectralRadius (net.plants i) ^ 2 *
      Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i) < 1 := by
  classical
  have := R.hProb
  have hInit := hasBoundedInitEnergy_of_isMeanSquareStable π R xhat0 buf0 hMSS
  let Pl := net.plants i
  let hm_ne : (Finset.univ : Finset (Fin net.M)).Nonempty := ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩
  let ξcMin := Finset.univ.inf' hm_ne (fun m ↦ net.xiCBar m i)
  have hξc_nn : 0 ≤ ξcMin := Finset.le_inf' _ _ fun m _ ↦ (net.xiCBar_mem_Icc m i).1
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
  let I (r t : ℕ) : ℝ := ∫ ω in dnEvent π R xhat0 buf0 i r t, ‖Z r ω‖ ^ 2 ∂P
  have hI_nn : ∀ r t, 0 ≤ I r t :=
    fun r t ↦ setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hge_q : 1 ≤ ‖μ‖ ^ 2 * ξcMin := by simpa only [hμ_sq] using hge
  have hI_sum : ∀ t k : ℕ, t + Pl.v ≤ k →
      qv * ∑ r' ∈ Finset.Icc (t + Pl.v) k, P.real (dnEvent π R xhat0 buf0 i r' t) ≤ I k t := by
    intro t k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hv1 : 1 ≤ Pl.v := Pl.hv
      obtain ⟨r, hr⟩ : ∃ r, t + Pl.v = r + 1 := ⟨t + Pl.v - 1, by omega⟩
      have htv' : t + (net.plants i).v ≤ r + 1 := by dsimp only [Pl] at *; omega
      have hst := dn_step_lower π R hInit xhat0 buf0 i μ v heig (r := r) (t := t)
        (by dsimp only [Pl] at *; omega) htv'
      dsimp only at hst
      rw [← hr] at hst
      have h1 : 0 ≤ ‖μ‖ ^ 2 * ξcMin * I r t :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hξc_nn) (hI_nn r t)
      linarith
    | succ m ih =>
      have hk1 : t + Pl.v ≤ t + Pl.v + m := Nat.le_add_right _ m
      have hIcc : Finset.Icc (t + Pl.v) (t + Pl.v + (m + 1)) =
          insert (t + Pl.v + (m + 1)) (Finset.Icc (t + Pl.v) (t + Pl.v + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add]
      have htv' : t + (net.plants i).v ≤ t + Pl.v + m + 1 := by dsimp only [Pl] at *; omega
      have hst := dn_step_lower π R hInit xhat0 buf0 i μ v heig
        (r := t + Pl.v + m) (t := t) (by omega) htv'
      dsimp only at hst
      have h1 : I (t + Pl.v + m) t ≤ ‖μ‖ ^ 2 * ξcMin * I (t + Pl.v + m) t :=
        le_mul_of_one_le_left (hI_nn _ t) hge_q
      have hih := ih hk1
      rw [show t + Pl.v + m + 1 = t + Pl.v + (m + 1) by omega] at hst
      linarith
  have hCes_grow : ∀ k : ℕ, Pl.v ≤ k →
      qv * ξcMin ^ Pl.v * ((k + 1 - Pl.v : ℕ) : ℝ) ≤ ∫ ω, ‖Z k ω‖ ^ 2 ∂P := by
    intro k hk
    have hE_null : ∀ t ∈ Finset.Icc 0 (k - Pl.v),
        NullMeasurableSet (dnEvent π R xhat0 buf0 i k t) P := fun t _ ↦
      nullMeasurableSet_of_setFactors (dnEvent_factors π R xhat0 buf0 i k t)
    have hE_disj : Set.PairwiseDisjoint (Finset.Icc 0 (k - Pl.v) : Set ℕ)
        (dnEvent π R xhat0 buf0 i k) :=
      (dnEvent_pairwiseDisjoint π R xhat0 buf0 i k).subset (Set.subset_univ _)
    have h1 := setIntegral_mono_disjoint_sum hE_null hE_disj (hZ_int k) (fun _ ↦ sq_nonneg _)
    have h2 : qv * ∑ t ∈ Finset.Icc 0 (k - Pl.v),
          ∑ r' ∈ Finset.Icc (t + Pl.v) k, P.real (dnEvent π R xhat0 buf0 i r' t) ≤
        ∑ t ∈ Finset.Icc 0 (k - Pl.v), I k t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht ↦ hI_sum t k (by have := (Finset.mem_Icc.mp ht).2; omega)
    have hswap :
        (∑ t ∈ Finset.Icc 0 (k - Pl.v),
          ∑ r' ∈ Finset.Icc (t + Pl.v) k, P.real (dnEvent π R xhat0 buf0 i r' t)) =
        ∑ r' ∈ Finset.Icc Pl.v k,
          ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) := by
      rw [Finset.sum_sigma' (Finset.Icc 0 (k - Pl.v)) (fun t ↦ Finset.Icc (t + Pl.v) k)
          (fun t r' ↦ P.real (dnEvent π R xhat0 buf0 i r' t)),
        Finset.sum_sigma' (Finset.Icc Pl.v k) (fun r' ↦ Finset.Icc 0 (r' - Pl.v))
          (fun r' t ↦ P.real (dnEvent π R xhat0 buf0 i r' t))]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun p _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
      · cases p₁; cases p₂; cases h; rfl
      · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega
    have hr'_ge : ∀ r' ∈ Finset.Icc Pl.v k,
        ξcMin ^ Pl.v ≤ ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) := by
      intro r' hr'
      have hvr' : Pl.v ≤ r' := (Finset.mem_Icc.mp hr').1
      have hnull : ∀ t ∈ Finset.Icc 0 (r' - Pl.v),
          NullMeasurableSet (dnEvent π R xhat0 buf0 i r' t) P := fun t _ ↦
        nullMeasurableSet_of_setFactors (dnEvent_factors π R xhat0 buf0 i r' t)
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 (r' - Pl.v) : Set ℕ)
          (dnEvent π R xhat0 buf0 i r') :=
        (dnEvent_pairwiseDisjoint π R xhat0 buf0 i r').subset (Set.subset_univ _)
      have hU_null : NullMeasurableSet
          (⋃ a ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' a) P :=
        NullMeasurableSet.biUnion (Finset.Icc 0 (r' - Pl.v)).countable_toSet hnull
      have hU := setIntegral_eq_sum_inter hnull hdisj hU_null Set.Subset.rfl
        (integrable_const (1 : ℝ))
      have hinter : ∀ t ∈ Finset.Icc 0 (r' - Pl.v),
          (⋃ a ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' a) ∩
            dnEvent π R xhat0 buf0 i r' t = dnEvent π R xhat0 buf0 i r' t := fun t ht ↦
        Set.inter_eq_right.mpr fun _ hω ↦ Set.mem_iUnion₂.mpr ⟨t, ht, hω⟩
      have hsum_real :
          ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) =
            P.real (⋃ a ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' a) := by
        symm
        calc P.real (⋃ a ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' a)
            = ∫ _ in ⋃ a ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' a,
                (1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_one]
          _ = ∑ t ∈ Finset.Icc 0 (r' - Pl.v),
                ∫ _ in dnEvent π R xhat0 buf0 i r' t, (1 : ℝ) ∂P := by
              rw [hU]; exact Finset.sum_congr rfl fun t ht ↦ by rw [hinter t ht]
          _ = ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) := by
              exact Finset.sum_congr rfl fun t _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [hsum_real]
      change P.real (⋃ t ∈ Finset.Icc 0 (r' - Pl.v), dnEvent π R xhat0 buf0 i r' t) ≥ _
      rw [dnEvent_all_false_union π R xhat0 buf0 i r' Pl.v]
      have hw := dn_window_prob_ge π R xhat0 buf0 i (r' - Pl.v) Pl.v
      rwa [show r' - Pl.v + Pl.v = r' by omega] at hw
    have hsum_r' : ((k + 1 - Pl.v : ℕ) : ℝ) * ξcMin ^ Pl.v ≤
        ∑ r' ∈ Finset.Icc Pl.v k,
          ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) := by
      have h1 := Finset.sum_le_sum hr'_ge
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      exact h1
    calc qv * ξcMin ^ Pl.v * ((k + 1 - Pl.v : ℕ) : ℝ)
        = qv * (((k + 1 - Pl.v : ℕ) : ℝ) * ξcMin ^ Pl.v) := by ring
      _ ≤ qv * ∑ r' ∈ Finset.Icc Pl.v k,
            ∑ t ∈ Finset.Icc 0 (r' - Pl.v), P.real (dnEvent π R xhat0 buf0 i r' t) :=
          mul_le_mul_of_nonneg_left hsum_r' hqv_pos.le
      _ = qv * ∑ t ∈ Finset.Icc 0 (k - Pl.v),
            ∑ r' ∈ Finset.Icc (t + Pl.v) k, P.real (dnEvent π R xhat0 buf0 i r' t) := by rw [hswap]
      _ ≤ ∑ t ∈ Finset.Icc 0 (k - Pl.v), I k t := h2
      _ ≤ ∫ ω, ‖Z k ω‖ ^ 2 ∂P := h1
  have hξc_pos : 0 < ξcMin := by
    by_contra! hle
    have h0 : ξcMin = 0 := le_antisymm hle hξc_nn
    rw [h0, mul_zero] at hge_q
    linarith
  obtain ⟨hInt, C, hC⟩ := (isMeanSquareStable_iff_exists_bound _ _ _).mp hMSS i
  let Vnorm : ℝ := ∑ j : Fin Pl.n, ‖v j‖ ^ 2
  have hVnorm_nn : 0 ≤ Vnorm := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCes_Z : ∀ K : ℕ, 1 ≤ K →
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ Vnorm * C := by
    intro K hK
    have hterm : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤
        Vnorm * ∫ ω, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P := by
      intro k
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
    hCes_Z Pl.v (c₀ := qv * ξcMin ^ Pl.v) (mul_pos hqv_pos (pow_pos hξc_pos Pl.v)) fun k hk ↦ by
    have h1 := hCes_grow k hk
    have hk_eq : ((k + 1 - Pl.v : ℕ) : ℝ) = ((k - Pl.v : ℕ) : ℝ) + 1 := by
      exact_mod_cast show k + 1 - Pl.v = (k - Pl.v) + 1 by omega
    rw [hk_eq, mul_add, mul_one, add_comm] at h1
    exact h1

end DownlinkNecessity

end Papers.arxiv_2109_12562
