module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.ActionElimination

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Discounted Threshold Structure and Value-Difference Inequalities

Formalization of Section IV, Lemma 3, Lemma 4,
Corollary 1, and Lemma 5, together with Appendices E–G,
of `arXiv:2108.06007v1`.

## Main declarations

- **Threshold definitions**: `iThreshold0`, `iThreshold0Pos`, `jThreshold0`, `one_le_jThreshold0`,
  `iThresholdAlpha`, `one_le_iThresholdAlpha`, `iThresholdAlpha_le_iThreshold0Pos`.
- **Lemma 3 (`\label{lemma:i0}`, Eqs. (21)–(22))**: `dpPolicy3Ext_ne_retransmit_of_ge`,
  `dpPolicy3Ext_eq_succ_of_ge`, `dpVal3Ext_eq_succ_of_ge`.
- **Lemma 4 (`\label{lemma:j0}`, Eqs. (23)–(24))**: `exists_dpThreshold_of_ge_j0`,
  `dpVal3Ext_sub_of_ge_j0`.
- **Corollary 1 (`\label{coro:i0j0}`, Eqs. (25)–(28))**:
  `optDiscPolicy3Ext_ne_retransmit_of_ge`, `optDiscPolicy3Ext_eq_succ_of_ge`,
  `optDiscVal3Ext_eq_succ_of_ge`, `optDiscPolicy3Ext_threshold_of_ge_j0`,
  `optDiscVal3Ext_sub_of_ge_j0`.
- **Concavity and Lemma 5 (`\label{lemma:LD}`, Eqs. (30)–(31), (38)–(39))**:
  `dpVal3Ext_concave_j`, `optDiscVal3Ext_concave_j`, `horizDiff`, `diagDiff`,
  `diagDiff_antitone`, `horizDiff_eq_succ_of_ge_j0`, `horizDiff_lt_diagDiff_of_ge_j0`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section IV
`\label{sec:threshold}` and Appendices E–G).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Threshold Definitions -/

/-- Critical AoIT threshold `i₀ = ⌈ω E_s / (α (1 - p))⌉` above which retransmission is
dominated by sense-and-transmit. -/
noncomputable def iThreshold0 (params : StatusUpdateParams) (α : ℝ) : ℕ :=
  Nat.ceil (params.ω * params.eS / (α * (1 - params.p)))

theorem iThreshold0_def (params : StatusUpdateParams) (α : ℝ) :
    iThreshold0 params α = Nat.ceil (params.ω * params.eS / (α * (1 - params.p))) := by
  unfold iThreshold0; rfl

@[simp]
theorem iThreshold0_apply (params : StatusUpdateParams) (α : ℝ) :
    iThreshold0 params α = Nat.ceil (params.ω * params.eS / (α * (1 - params.p))) := by
  unfold iThreshold0; rfl

/-- Positive AoIT threshold `max 1 i₀` ensuring validity on the state space `i ≥ 1`. -/
noncomputable def iThreshold0Pos (params : StatusUpdateParams) (α : ℝ) : ℕ :=
  max 1 (iThreshold0 params α)

theorem iThreshold0Pos_def (params : StatusUpdateParams) (α : ℝ) :
    iThreshold0Pos params α = max 1 (iThreshold0 params α) := by
  unfold iThreshold0Pos; rfl

@[simp]
theorem iThreshold0Pos_apply (params : StatusUpdateParams) (α : ℝ) :
    iThreshold0Pos params α =
      max 1 (Nat.ceil (params.ω * params.eS / (α * (1 - params.p)))) := by
  unfold iThreshold0Pos iThreshold0; rfl

theorem one_le_iThreshold0Pos (params : StatusUpdateParams) (α : ℝ) :
    1 ≤ iThreshold0Pos params α := by
  rw [iThreshold0Pos_def]; exact le_max_left 1 _

theorem iThreshold0_le_iThreshold0Pos (params : StatusUpdateParams) (α : ℝ) :
    iThreshold0 params α ≤ iThreshold0Pos params α := by
  rw [iThreshold0Pos_def]; exact le_max_right 1 _

/-- Critical AoIR threshold `j₀ = ⌈(ω E_t + ω E_s) / (α (1 - p))⌉` above which sleeping is
dominated by sense-and-transmit. -/
noncomputable def jThreshold0 (params : StatusUpdateParams) (α : ℝ) : ℕ :=
  Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p)))

theorem jThreshold0_def (params : StatusUpdateParams) (α : ℝ) :
    jThreshold0 params α =
      Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) := by
  unfold jThreshold0; rfl

@[simp]
theorem jThreshold0_apply (params : StatusUpdateParams) (α : ℝ) :
    jThreshold0 params α =
      Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) := by
  unfold jThreshold0; rfl

/-- For `0 < α`, the AoIR threshold `j₀` is at least `1`. -/
theorem one_le_jThreshold0 (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 < α) :
    1 ≤ jThreshold0 params α := by
  rw [jThreshold0_def, Nat.one_le_ceil_iff]
  exact div_pos (by nlinarith [params.hω, params.heT, params.heS])
    (mul_pos hα0 (sub_pos.mpr params.hp1))

/-! ### Private `argMin3` and Monotone Value-Function Helpers -/

private lemma mul_one_sub_p_ge_of_ge_i0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) {i : ℕ} (hi : iThreshold0 params α ≤ i) :
    params.ω * params.eS ≤ α * (1 - params.p) * (i : ℝ) := by
  have hden : 0 < α * (1 - params.p) := mul_pos hα0 (sub_pos.mpr params.hp1)
  rw [iThreshold0_def] at hi
  linarith [(div_le_iff₀ hden).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi))]

private lemma mul_one_sub_p_ge_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) {j : ℕ} (hj : jThreshold0 params α ≤ j) :
    params.ω * params.eT + params.ω * params.eS ≤ α * (1 - params.p) * (j : ℝ) := by
  have hden : 0 < α * (1 - params.p) := mul_pos hα0 (sub_pos.mpr params.hp1)
  rw [jThreshold0_def] at hj
  linarith [(div_le_iff₀ hden).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))]

private lemma v_le_of_le_i {V : ℕ → ℕ → ℝ} (hmi : ∀ a b, V a b ≤ V (a + 1) b)
    {a b : ℕ} (hab : a ≤ b) (j : ℕ) : V a j ≤ V b j := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (hmi k j)

private lemma v_le_of_le_j {V : ℕ → ℕ → ℝ} (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b)
    (i : ℕ) {a b : ℕ} (hab : a ≤ b) : V i a ≤ V i b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => linarith [hmj i k]

private lemma le_v_sub_of_le {V : ℕ → ℕ → ℝ} (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b)
    (c : ℕ) {a b : ℕ} (hab : a ≤ b) : (b : ℝ) - (a : ℝ) ≤ V c b - V c a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k _ ih => have := hmj c k; push_cast; linarith

private lemma argMin3_ne_of_lt_prio {q : ReducedAction → ℝ} {a : ReducedAction}
    (b : ReducedAction) (h : q b ≤ q a) (hp : a.priority < b.priority) :
    argMin3 q ≠ a := fun hu ↦ by
  have hle := argMin3_le q b; rw [hu] at hle
  have hpr := argMin3_prio q (u := b) (by rw [hu]; linarith)
  rw [hu] at hpr; omega

private lemma argMin3_eq_senseTransmit {q : ReducedAction → ℝ}
    (h1 : q .senseTransmit ≤ q .retransmit) (h0 : q .senseTransmit ≤ q .sleep) :
    argMin3 q = .senseTransmit := by
  cases hu : argMin3 q
  · exact absurd hu (argMin3_ne_of_lt_prio .senseTransmit h0 (by simp))
  · exact absurd hu (argMin3_ne_of_lt_prio .senseTransmit h1 (by simp))
  · rfl

private lemma argMin3_eq_retransmit {q : ReducedAction → ℝ}
    (h2 : q .retransmit < q .senseTransmit) (h0 : q .retransmit ≤ q .sleep) :
    argMin3 q = .retransmit := by
  cases hu : argMin3 q
  · exact absurd hu (argMin3_ne_of_lt_prio .retransmit h0 (by simp))
  · rfl
  · have := argMin3_le q .retransmit; rw [hu] at this; linarith

private lemma argMin3_ne_retransmit_of_sleep_lt {q : ReducedAction → ℝ}
    (h : q .sleep < q .retransmit) : argMin3 q ≠ .retransmit := fun hu ↦ by
  have := argMin3_le q .sleep; rw [hu] at this; linarith

private lemma argMin3_congr_pair {q₁ q₂ : ReducedAction → ℝ} {a : ReducedAction}
    (b : ReducedAction) (h1 : argMin3 q₁ ≠ a) (h2 : argMin3 q₂ ≠ a)
    (ha : a ≠ .senseTransmit) (hb : b ≠ .senseTransmit) (hab : a ≠ b)
    (heq : q₁ b - q₁ .senseTransmit = q₂ b - q₂ .senseTransmit) :
    argMin3 q₁ = argMin3 q₂ := by
  have hiff : ∀ q, argMin3 q ≠ a → (argMin3 q = .senseTransmit ↔ q .senseTransmit ≤ q b) :=
    fun q hna ↦ ⟨fun h ↦ by simpa [h] using argMin3_le q b, fun hle ↦ by
      have hp : b.priority < ReducedAction.senseTransmit.priority := by cases b <;> simp_all
      have hnb := argMin3_ne_of_lt_prio .senseTransmit hle hp
      cases hu : argMin3 q <;> cases a <;> cases b <;> simp_all⟩
  have hst : argMin3 q₁ = .senseTransmit ↔ argMin3 q₂ = .senseTransmit := by
    rw [hiff q₁ h1, hiff q₂ h2]; constructor <;> intro <;> linarith
  cases hu1 : argMin3 q₁ <;> cases hu2 : argMin3 q₂ <;> cases a <;> cases b <;> simp_all

private lemma qVal3Ext_ne_retransmit_of_mono (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) {V : ℕ → ℕ → ℝ} (hmi : ∀ a b, V a b ≤ V (a + 1) b)
    (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b) {i j : ℕ}
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    argMin3 (qVal3Ext params α V i j) ≠ .retransmit := by
  rcases hge with hi0 | hji
  · refine argMin3_ne_of_lt_prio .senseTransmit ?_ (by simp)
    simp only [qVal3Ext_senseTransmit, qVal3Ext_retransmit]
    have hi_m := v_le_of_le_i hmi (Nat.le_add_left 1 i) (j + 1)
    have hj_d := le_v_sub_of_le hmj 1 (Nat.le_add_left 1 i)
    have hii_m := v_le_of_le_i hmi (Nat.le_add_left 1 i) (i + 1)
    have ht1 := mul_le_mul_of_nonneg_left hi_m (mul_nonneg hα0.le params.hp0.le)
    have ht2 := mul_le_mul_of_nonneg_left (by push_cast at hj_d; linarith :
      V 1 1 + (i : ℝ) ≤ V (i + 1) (i + 1)) (mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le))
    linarith [mul_one_sub_p_ge_of_ge_i0 params hα0 hi0]
  · apply argMin3_ne_retransmit_of_sleep_lt
    simp only [qVal3Ext_sleep, qVal3Ext_retransmit]
    have hmul := mul_le_mul_of_nonneg_left (v_le_of_le_j hmj (i + 1) (Nat.succ_le_succ hji))
      (mul_pos hα0 (sub_pos.mpr params.hp1)).le
    linarith [mul_pos params.hω params.heT]

private lemma qVal3Ext_senseTransmit_le_sleep_of_mono (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) {V : ℕ → ℕ → ℝ} (hmi : ∀ a b, V a b ≤ V (a + 1) b)
    (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b) (i : ℕ) {j : ℕ}
    (hj : jThreshold0 params α ≤ j) :
    qVal3Ext params α V i j .senseTransmit ≤ qVal3Ext params α V i j .sleep := by
  simp only [qVal3Ext_senseTransmit, qVal3Ext_sleep]
  have hmono_i := v_le_of_le_i hmi (Nat.le_add_left 1 i) (j + 1)
  have hj_d := le_v_sub_of_le hmj 1 (Nat.le_add_left 1 j)
  have ht1 := mul_le_mul_of_nonneg_left hmono_i (mul_nonneg hα0.le params.hp0.le)
  have ht2 := mul_le_mul_of_nonneg_left (by push_cast at hj_d; linarith :
    V 1 1 + (j : ℝ) ≤ V (i + 1) (j + 1)) (mul_nonneg hα0.le (sub_nonneg.mpr params.hp1.le))
  linarith [mul_one_sub_p_ge_of_ge_j0 params hα0 hj]

private lemma qVal3Ext_retransmit_sub_senseTransmit_mono_i (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) {V : ℕ → ℕ → ℝ} (hmi : ∀ a b, V a b ≤ V (a + 1) b)
    (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (j : ℕ) :
    qVal3Ext params α V i₁ j .retransmit - qVal3Ext params α V i₁ j .senseTransmit ≤
      qVal3Ext params α V i₂ j .retransmit - qVal3Ext params α V i₂ j .senseTransmit := by
  simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit]
  have h1 := v_le_of_le_i hmi (Nat.succ_le_succ hi) (j + 1)
  have h2 := (v_le_of_le_i hmi (Nat.succ_le_succ hi) (i₁ + 1)).trans
    (v_le_of_le_j hmj (i₂ + 1) (Nat.succ_le_succ hi))
  have ht1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0 params.hp0.le)
  have ht2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 (sub_nonneg.mpr params.hp1.le))
  linarith

private lemma qVal3Ext_threshold_of_mono (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) {V : ℕ → ℕ → ℝ} (hmi : ∀ a b, V a b ≤ V (a + 1) b)
    (hmj : ∀ a b, 1 ≤ V a (b + 1) - V a b) {j jref : ℕ} (hj : jThreshold0 params α ≤ j)
    (href : ∀ i, 1 ≤ i →
      qVal3Ext params α V i j .retransmit - qVal3Ext params α V i j .senseTransmit =
      qVal3Ext params α V i jref .retransmit - qVal3Ext params α V i jref .senseTransmit)
    (hne : {i : ℕ | 1 ≤ i ∧
      qVal3Ext params α V i jref .senseTransmit ≤
        qVal3Ext params α V i jref .retransmit}.Nonempty)
    {i : ℕ} (hi : 1 ≤ i) :
    argMin3 (qVal3Ext params α V i j) =
      if i < sInf {k : ℕ | 1 ≤ k ∧
        qVal3Ext params α V k jref .senseTransmit ≤ qVal3Ext params α V k jref .retransmit}
      then .retransmit else .senseTransmit := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧
    qVal3Ext params α V k jref .senseTransmit ≤ qVal3Ext params α V k jref .retransmit}
  have hshift := href i hi
  have hsleep := qVal3Ext_senseTransmit_le_sleep_of_mono params hα0 hmi hmj i hj
  split_ifs with hilt
  · have hnot : i ∉ S := fun hm ↦ (Nat.sInf_le hm).not_gt hilt
    have hlt0 : qVal3Ext params α V i jref .retransmit <
        qVal3Ext params α V i jref .senseTransmit := by
      by_contra hle; exact hnot ⟨hi, not_lt.mp hle⟩
    exact argMin3_eq_retransmit (by linarith) (by linarith)
  · have hmono := qVal3Ext_retransmit_sub_senseTransmit_mono_i params hα0.le hmi hmj
      (Nat.le_of_not_lt hilt) jref
    have hspec := (Nat.sInf_mem hne).2
    exact argMin3_eq_senseTransmit (by linarith) hsleep

private lemma dpVal3Ext_one_eq (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    dpVal3Ext params α 1 i j = (j : ℝ) := by
  have hωS := mul_nonneg params.hω.le params.heS
  have hωT := mul_nonneg params.hω.le params.heT.le
  refine le_antisymm (by simpa using dpVal3Ext_succ_le params α 0 i j .sleep) ?_
  rw [dpVal3Ext_succ]
  cases dpPolicy3Ext params α 0 i j <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma dpVal3Ext_mono_i_le (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α) (n : ℕ) :
    ∀ a b, dpVal3Ext params α n a b ≤ dpVal3Ext params α n (a + 1) b := fun a b ↦ by
  linarith [dpVal3Ext_mono_i params hα0 n a b]

private lemma dpVal3Ext_mono_j_one (params : StatusUpdateParams) {α : ℝ} (hα0 : 0 ≤ α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ a b, 1 ≤ dpVal3Ext params α n a (b + 1) - dpVal3Ext params α n a b :=
  fun a b ↦ dpVal3Ext_mono_j params hα0 hn a b

/-! ### Lemma 3 (`\label{lemma:i0}`, Eqs. (21)–(22)) -/

private lemma dp_lemma_i0_aux (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m : ℕ) :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → iThreshold0 params α ≤ i ∨ j ≤ i →
      dpPolicy3Ext params α m i j ≠ .retransmit ∧
      dpPolicy3Ext params α m i j = dpPolicy3Ext params α m (i + 1) j) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → iThreshold0 params α ≤ i ∨ j ≤ i →
      dpVal3Ext params α (m + 1) i j = dpVal3Ext params α (m + 1) (i + 1) j) := by
  induction m with
  | zero =>
    have h0 : ∀ i j, dpPolicy3Ext params α 0 i j ≠ .retransmit := fun i j ↦ by
      apply argMin3_ne_retransmit_of_sleep_lt
      simp only [qVal3Ext_sleep, qVal3Ext_retransmit, dpVal3Ext_zero, mul_zero, add_zero]
      nlinarith [params.hω, params.heT]
    refine ⟨fun i j _ _ _ ↦ ⟨h0 i j, ?_⟩, fun i j _ _ _ ↦ ?_⟩
    · exact argMin3_congr_pair .sleep (h0 i j) (h0 (i + 1) j)
        (by simp) (by simp) (by simp) (by simp)
    · rw [dpVal3Ext_one_eq, dpVal3Ext_one_eq]
  | succ k ih =>
    rcases ih with ⟨_, ih_val⟩
    have hne : ∀ i j : ℕ, iThreshold0 params α ≤ i ∨ j ≤ i →
        dpPolicy3Ext params α (k + 1) i j ≠ .retransmit := fun i j hge ↦
      qVal3Ext_ne_retransmit_of_mono params hα0
        (dpVal3Ext_mono_i_le params hα0.le (k + 1))
        (dpVal3Ext_mono_j_one params hα0.le (Nat.succ_pos k)) hge
    have heq_pol : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → iThreshold0 params α ≤ i ∨ j ≤ i →
        dpPolicy3Ext params α (k + 1) i j = dpPolicy3Ext params α (k + 1) (i + 1) j := by
      intro i j hi hj hge
      refine argMin3_congr_pair .sleep (hne i j hge)
        (hne (i + 1) j (hge.imp Nat.le_succ_of_le Nat.le_succ_of_le))
        (by simp) (by simp) (by simp) ?_
      have hv := ih_val (i + 1) (j + 1) (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
        (hge.imp Nat.le_succ_of_le Nat.succ_le_succ)
      simp only [qVal3Ext_sleep, qVal3Ext_senseTransmit]; rw [hv]
    refine ⟨fun i j hi hj hge ↦ ⟨hne i j hge, heq_pol i j hi hj hge⟩,
      fun i j hi hj hge ↦ ?_⟩
    have hv := ih_val (i + 1) (j + 1) (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
      (hge.imp Nat.le_succ_of_le Nat.succ_le_succ)
    rw [dpVal3Ext_succ, dpVal3Ext_succ, ← heq_pol i j hi hj hge]
    cases hu : dpPolicy3Ext params α (k + 1) i j with
    | sleep => simp [qVal3Ext_sleep, hv]
    | retransmit => exact absurd hu (hne i j hge)
    | senseTransmit => simp [qVal3Ext_senseTransmit]

/-- Under `i ≥ i₀` or `i ≥ j`, the finite-horizon 3-action greedy policy never selects
`.retransmit` (`\label{lemma:i0}`, Eq. (21)). -/
theorem dpPolicy3Ext_ne_retransmit_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    dpPolicy3Ext params α m i j ≠ .retransmit :=
  (dp_lemma_i0_aux params hα0 m).1 i j hi hj hge |>.1

/-- Under `i ≥ i₀` or `i ≥ j`, the finite-horizon 3-action greedy policy is invariant under
`i ↦ i + 1` (`\label{lemma:i0}`, Eq. (21)). -/
theorem dpPolicy3Ext_eq_succ_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    dpPolicy3Ext params α m i j = dpPolicy3Ext params α m (i + 1) j :=
  (dp_lemma_i0_aux params hα0 m).1 i j hi hj hge |>.2

/-- Under `i ≥ i₀` or `i ≥ j`, the finite-horizon 3-action value function is invariant under
`i ↦ i + 1` (`\label{lemma:i0}`, Eq. (22)). -/
theorem dpVal3Ext_eq_succ_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    dpVal3Ext params α (m + 1) i j = dpVal3Ext params α (m + 1) (i + 1) j :=
  (dp_lemma_i0_aux params hα0 m).2 i j hi hj hge

/-! ### Lemma 4 (`\label{lemma:j0}`, Eqs. (23)–(24)) -/

private lemma dpPolicy3Ext_ne_sleep_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m i : ℕ) {j : ℕ} (hj : jThreshold0 params α ≤ j) :
    dpPolicy3Ext params α (m + 1) i j ≠ .sleep :=
  argMin3_ne_of_lt_prio .senseTransmit
    (qVal3Ext_senseTransmit_le_sleep_of_mono params hα0
      (dpVal3Ext_mono_i_le params hα0.le (m + 1))
      (dpVal3Ext_mono_j_one params hα0.le (Nat.succ_pos m)) i hj) (by simp)

/-- Finite-horizon value-difference identity for `j ≥ j₀` (`\label{lemma:j0}`, Eq. (24)). -/
theorem dpVal3Ext_sub_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (m j : ℕ) (hj : jThreshold0 params α ≤ j) :
    ∀ i : ℕ, 1 ≤ i →
      dpVal3Ext params α (m + 2) i (j + 1) - dpVal3Ext params α (m + 2) i j =
        (1 - (α * params.p) ^ (m + 2)) / (1 - α * params.p) := by
  have hαp1 : 1 - α * params.p ≠ 0 := by nlinarith [params.hp0, params.hp1]
  induction m generalizing j with
  | zero =>
    intro i _
    have hns0 := dpPolicy3Ext_ne_sleep_of_ge_j0 params hα0 0 i hj
    have hns1 := dpPolicy3Ext_ne_sleep_of_ge_j0 params hα0 0 i (Nat.le_succ_of_le hj)
    have heq_pol : dpPolicy3Ext params α 1 i j = dpPolicy3Ext params α 1 i (j + 1) := by
      refine argMin3_congr_pair .retransmit hns0 hns1 (by simp) (by simp) (by simp) ?_
      simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit, dpVal3Ext_one_eq]; ring
    rw [dpVal3Ext_succ, dpVal3Ext_succ, ← heq_pol]
    cases hu : dpPolicy3Ext params α 1 i j with
    | sleep => exact absurd hu hns0
    | retransmit => simp only [qVal3Ext_retransmit, dpVal3Ext_one_eq]; push_cast; field_simp; ring
    | senseTransmit =>
      simp only [qVal3Ext_senseTransmit, dpVal3Ext_one_eq]; push_cast; field_simp; ring
  | succ k ih =>
    intro i hi
    have hns0 := dpPolicy3Ext_ne_sleep_of_ge_j0 params hα0 (k + 1) i hj
    have hns1 := dpPolicy3Ext_ne_sleep_of_ge_j0 params hα0 (k + 1) i (Nat.le_succ_of_le hj)
    have hsub_i := ih (j + 1) (Nat.le_succ_of_le hj) (i + 1) (Nat.le_succ_of_le hi)
    have hsub_1 := ih (j + 1) (Nat.le_succ_of_le hj) 1 le_rfl
    have heq_pol : dpPolicy3Ext params α (k + 2) i j =
        dpPolicy3Ext params α (k + 2) i (j + 1) := by
      refine argMin3_congr_pair .retransmit hns0 hns1 (by simp) (by simp) (by simp) ?_
      simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit]
      have hd := congrArg (α * params.p * ·) (hsub_i.trans hsub_1.symm)
      linarith
    rw [dpVal3Ext_succ, dpVal3Ext_succ, ← heq_pol]
    cases hu : dpPolicy3Ext params α (k + 2) i j with
    | sleep => exact absurd hu hns0
    | retransmit =>
      rw [qVal3Ext_retransmit, qVal3Ext_retransmit, eq_add_of_sub_eq hsub_i]
      push_cast; field_simp; ring
    | senseTransmit =>
      rw [qVal3Ext_senseTransmit, qVal3Ext_senseTransmit, eq_add_of_sub_eq hsub_1]
      push_cast; field_simp; ring

/-- Finite-horizon threshold structure for `j ≥ j₀` (`\label{lemma:j0}`, Eq. (23)). -/
theorem exists_dpThreshold_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (m j : ℕ) (hj : jThreshold0 params α ≤ j) :
    ∃ i_n : ℕ, 1 ≤ i_n ∧ i_n ≤ iThreshold0Pos params α ∧
      ∀ i : ℕ, 1 ≤ i →
        dpPolicy3Ext params α (m + 1) i j = if i < i_n then .retransmit else .senseTransmit := by
  classical
  have h1j : 1 ≤ j := (one_le_jThreshold0 params hα0).trans hj
  have hnr := dpPolicy3Ext_ne_retransmit_of_ge params hα0 (m + 1) (iThreshold0Pos params α) j
    (one_le_iThreshold0Pos params α) h1j (Or.inl (iThreshold0_le_iThreshold0Pos params α))
  have hns := dpPolicy3Ext_ne_sleep_of_ge_j0 params hα0 m (iThreshold0Pos params α) hj
  have hpol : dpPolicy3Ext params α (m + 1) (iThreshold0Pos params α) j = .senseTransmit := by
    cases hu : dpPolicy3Ext params α (m + 1) (iThreshold0Pos params α) j <;> simp_all
  have hq : qVal3Ext params α (dpVal3Ext params α (m + 1)) (iThreshold0Pos params α) j
        .senseTransmit ≤
      qVal3Ext params α (dpVal3Ext params α (m + 1)) (iThreshold0Pos params α) j .retransmit := by
    have hle := argMin3_le (qVal3Ext params α (dpVal3Ext params α (m + 1))
      (iThreshold0Pos params α) j) .retransmit
    exact hpol ▸ hle
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧
    qVal3Ext params α (dpVal3Ext params α (m + 1)) k j .senseTransmit ≤
      qVal3Ext params α (dpVal3Ext params α (m + 1)) k j .retransmit}
  have hmem : iThreshold0Pos params α ∈ S := ⟨one_le_iThreshold0Pos params α, hq⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  exact ⟨sInf S, (Nat.sInf_mem hne).1, Nat.sInf_le hmem, fun i hi ↦
    qVal3Ext_threshold_of_mono params hα0 (dpVal3Ext_mono_i_le params hα0.le (m + 1))
      (dpVal3Ext_mono_j_one params hα0.le (Nat.succ_pos m)) hj (fun _ _ ↦ rfl) hne hi⟩

/-! ### Corollary 1 (`\label{coro:i0j0}`, Eqs. (25)–(28)) -/

private lemma optDiscVal3Ext_mono_i_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ a b, optDiscVal3Ext params α a b ≤ optDiscVal3Ext params α (a + 1) b := fun a b ↦ by
  linarith [optDiscVal3Ext_mono_i params hα0 hα1 a b]

private lemma optDiscVal3Ext_mono_j_one (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ a b, 1 ≤ optDiscVal3Ext params α a (b + 1) - optDiscVal3Ext params α a b :=
  fun a b ↦ optDiscVal3Ext_mono_j params hα0 hα1 a b

/-- Under `i ≥ i₀` or `i ≥ j`, the infinite-horizon 3-action optimal policy never selects
`.retransmit` (`\label{coro:i0j0}`, Eq. (25)). -/
theorem optDiscPolicy3Ext_ne_retransmit_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    optDiscPolicy3Ext params α i j ≠ .retransmit := by
  rw [optDiscPolicy3Ext_def]
  exact qVal3Ext_ne_retransmit_of_mono params hα0
    (optDiscVal3Ext_mono_i_le params hα0.le hα1) (optDiscVal3Ext_mono_j_one params hα0.le hα1) hge

/-- Under `i ≥ i₀` or `i ≥ j`, the infinite-horizon 3-action value function is invariant under
`i ↦ i + 1` (`\label{coro:i0j0}`, Eq. (26)). -/
theorem optDiscVal3Ext_eq_succ_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    optDiscVal3Ext params α i j = optDiscVal3Ext params α (i + 1) j := by
  have h1 := ((tendsto_dpVal3Ext params hα0.le hα1 i j).comp
    (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ dpVal3Ext_eq_succ_of_ge params hα0 m i j hi hj
      hge
  exact tendsto_nhds_unique h1
    ((tendsto_dpVal3Ext params hα0.le hα1 (i + 1) j).comp (Filter.tendsto_add_atTop_nat 1))

/-- Under `i ≥ i₀` or `i ≥ j`, the infinite-horizon 3-action optimal policy is invariant under
`i ↦ i + 1` (`\label{coro:i0j0}`, Eq. (25)). -/
theorem optDiscPolicy3Ext_eq_succ_of_ge (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hge : iThreshold0 params α ≤ i ∨ j ≤ i) :
    optDiscPolicy3Ext params α i j = optDiscPolicy3Ext params α (i + 1) j := by
  have hne1 := optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 i j hge
  have hne2 := optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 (i + 1) j
    (hge.imp Nat.le_succ_of_le Nat.le_succ_of_le)
  simp only [optDiscPolicy3Ext_def] at hne1 hne2 ⊢
  refine argMin3_congr_pair .sleep hne1 hne2 (by simp) (by simp) (by simp) ?_
  have hv := optDiscVal3Ext_eq_succ_of_ge params hα0 hα1 (i + 1) (j + 1)
    (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) (hge.imp Nat.le_succ_of_le Nat.succ_le_succ)
  simp only [qVal3Ext_sleep, qVal3Ext_senseTransmit]; rw [hv]

/-- Infinite-horizon value-difference identity for `j ≥ j₀` (`\label{coro:i0j0}`, Eq. (28)). -/
theorem optDiscVal3Ext_sub_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) (hj : jThreshold0 params α ≤ j)
    (i : ℕ) (hi : 1 ≤ i) :
    optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j = 1 / (1 - α * params.p) := by
  have h1 := (tendsto_dpVal3Ext params hα0.le hα1 i (j + 1)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := (tendsto_dpVal3Ext params hα0.le hα1 i j).comp (Filter.tendsto_add_atTop_nat 2)
  have hsub := (h1.sub h2).congr fun m ↦ dpVal3Ext_sub_of_ge_j0 params hα0 hα1 m j hj i hi
  have hαp1 : α * params.p < 1 := by nlinarith [params.hp0, params.hp1]
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (α * params.p) ^ (m + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hα0.le params.hp0.le) hαp1).comp
      (Filter.tendsto_add_atTop_nat 2)
  have hrhs : Filter.Tendsto (fun m : ℕ ↦ (1 - (α * params.p) ^ (m + 2)) / (1 - α * params.p))
      Filter.atTop (nhds (1 / (1 - α * params.p))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hpow).div_const (1 - α * params.p)
  exact tendsto_nhds_unique hsub hrhs

/-- Optimal discounted AoIT threshold `i_α` (`\label{coro:i0j0}`, Eq. (27)), defined as the
smallest `i ≥ 1` at which `senseTransmit` beats or ties `retransmit` at `j = j₀`. -/
noncomputable def iThresholdAlpha (params : StatusUpdateParams) (α : ℝ) : ℕ :=
  max 1 (sInf {i : ℕ | 1 ≤ i ∧
    qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .senseTransmit ≤
      qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .retransmit})

theorem iThresholdAlpha_def (params : StatusUpdateParams) (α : ℝ) :
    iThresholdAlpha params α =
      max 1 (sInf {i : ℕ | 1 ≤ i ∧
        qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .senseTransmit ≤
          qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .retransmit}) := by
  unfold iThresholdAlpha; rfl

@[simp]
theorem iThresholdAlpha_apply (params : StatusUpdateParams) (α : ℝ) :
    iThresholdAlpha params α =
      max 1 (sInf {i : ℕ | 1 ≤ i ∧
        (Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) : ℝ) +
          params.ω * (params.eT + params.eS) +
          α * params.p * optDiscVal3Ext params α 1
            (Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) +
              1) +
          α * (1 - params.p) * optDiscVal3Ext params α 1 1 ≤
        (Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) : ℝ) +
          params.ω * params.eT +
          α * params.p * optDiscVal3Ext params α (i + 1)
            (Nat.ceil ((params.ω * params.eT + params.ω * params.eS) / (α * (1 - params.p))) +
              1) +
          α * (1 - params.p) * optDiscVal3Ext params α (i + 1) (i + 1)}) := by
  unfold iThresholdAlpha jThreshold0
  simp only [qVal3Ext_senseTransmit, qVal3Ext_retransmit]

private lemma exists_iThresholdAlpha_witness (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    qVal3Ext params α (optDiscVal3Ext params α) (iThreshold0Pos params α)
        (jThreshold0 params α) .senseTransmit ≤
      qVal3Ext params α (optDiscVal3Ext params α) (iThreshold0Pos params α)
        (jThreshold0 params α) .retransmit := by
  have hnr := optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 (iThreshold0Pos params α)
    (jThreshold0 params α) (Or.inl (iThreshold0_le_iThreshold0Pos params α))
  have hns : optDiscPolicy3Ext params α (iThreshold0Pos params α) (jThreshold0 params α) ≠
      .sleep := by
    rw [optDiscPolicy3Ext_def]
    exact argMin3_ne_of_lt_prio .senseTransmit (qVal3Ext_senseTransmit_le_sleep_of_mono params hα0
      (optDiscVal3Ext_mono_i_le params hα0.le hα1)
      (optDiscVal3Ext_mono_j_one params hα0.le hα1) _ le_rfl) (by simp)
  have hpol : optDiscPolicy3Ext params α (iThreshold0Pos params α) (jThreshold0 params α) =
      .senseTransmit := by
    cases hu : optDiscPolicy3Ext params α (iThreshold0Pos params α) (jThreshold0 params α) <;>
      simp_all
  have hle := argMin3_le (qVal3Ext params α (optDiscVal3Ext params α)
    (iThreshold0Pos params α) (jThreshold0 params α)) .retransmit
  rw [← optDiscPolicy3Ext_def, hpol] at hle; exact hle

/-- Positivity `1 ≤ i_α` of the discounted threshold. -/
theorem one_le_iThresholdAlpha (params : StatusUpdateParams) (α : ℝ) :
    1 ≤ iThresholdAlpha params α := by
  rw [iThresholdAlpha_def]; exact le_max_left 1 _

/-- Upper bound `i_α ≤ max 1 i₀`. -/
theorem iThresholdAlpha_le_iThreshold0Pos (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    iThresholdAlpha params α ≤ iThreshold0Pos params α := by
  rw [iThresholdAlpha_def]
  exact max_le (one_le_iThreshold0Pos params α) (Nat.sInf_le ⟨one_le_iThreshold0Pos params α,
    exists_iThresholdAlpha_witness params hα0 hα1⟩)

private lemma opt_retransmit_sub_senseTransmit_eq_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {i j : ℕ} (hi : 1 ≤ i) (hj : jThreshold0 params α ≤ j) :
    qVal3Ext params α (optDiscVal3Ext params α) i j .retransmit -
      qVal3Ext params α (optDiscVal3Ext params α) i j .senseTransmit =
    qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .retransmit -
      qVal3Ext params α (optDiscVal3Ext params α) i (jThreshold0 params α) .senseTransmit := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1 := optDiscVal3Ext_sub_of_ge_j0 params hα0 hα1 (k + 1) (Nat.le_succ_of_le hk)
      (i + 1) (Nat.le_succ_of_le hi)
    have h2 := optDiscVal3Ext_sub_of_ge_j0 params hα0 hα1 (k + 1) (Nat.le_succ_of_le hk) 1 le_rfl
    have hmul := congrArg (α * params.p * ·) (by linarith :
      optDiscVal3Ext params α (i + 1) (k + 2) - optDiscVal3Ext params α 1 (k + 2) =
      optDiscVal3Ext params α (i + 1) (k + 1) - optDiscVal3Ext params α 1 (k + 1))
    simp only [qVal3Ext_retransmit, qVal3Ext_senseTransmit] at ih ⊢; linarith

/-- Infinite-horizon threshold structure for `j ≥ j₀` (`\label{coro:i0j0}`, Eq. (27)). -/
theorem optDiscPolicy3Ext_threshold_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) (hj : jThreshold0 params α ≤ j)
    (i : ℕ) (hi : 1 ≤ i) :
    optDiscPolicy3Ext params α i j =
      if i < iThresholdAlpha params α then .retransmit else .senseTransmit := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧
    qVal3Ext params α (optDiscVal3Ext params α) k (jThreshold0 params α) .senseTransmit ≤
      qVal3Ext params α (optDiscVal3Ext params α) k (jThreshold0 params α) .retransmit}
  have hne : S.Nonempty := ⟨iThreshold0Pos params α, one_le_iThreshold0Pos params α,
    exists_iThresholdAlpha_witness params hα0 hα1⟩
  rw [optDiscPolicy3Ext_def, iThresholdAlpha_def, max_eq_right (Nat.sInf_mem hne).1]
  exact qVal3Ext_threshold_of_mono params hα0 (optDiscVal3Ext_mono_i_le params hα0.le hα1)
    (optDiscVal3Ext_mono_j_one params hα0.le hα1) hj
    (fun _ hk ↦ opt_retransmit_sub_senseTransmit_eq_of_ge_j0 params hα0 hα1 hk hj) hne hi

/-! ### Concavity and Lemma 5 (`\label{lemma:LD}`, Eqs. (30)–(31), (38)–(39)) -/

/-- Discrete concavity of finite-horizon 3-action DP values in `j` (`\label{lemma:LD}`,
Eq. (38)). -/
theorem dpVal3Ext_concave_j (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (n i j : ℕ) :
    dpVal3Ext params α n i (j + 2) - dpVal3Ext params α n i (j + 1) ≤
      dpVal3Ext params α n i (j + 1) - dpVal3Ext params α n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ k ih =>
    have hp0 := params.hp0.le
    rw [dpVal3Ext_succ params α k i (j + 1)]
    cases hu : dpPolicy3Ext params α k i (j + 1) with
    | sleep =>
      have h2 := dpVal3Ext_succ_le params α k i (j + 2) .sleep
      have h0 := dpVal3Ext_succ_le params α k i j .sleep
      have hih := ih (i + 1) (j + 1)
      simp only [qVal3Ext_sleep] at h2 h0 ⊢; push_cast at h2 h0 ⊢; nlinarith
    | retransmit =>
      have h2 := dpVal3Ext_succ_le params α k i (j + 2) .retransmit
      have h0 := dpVal3Ext_succ_le params α k i j .retransmit
      have hm := mul_le_mul_of_nonneg_left (ih (i + 1) (j + 1)) (mul_nonneg hα0 hp0)
      simp only [qVal3Ext_retransmit] at h2 h0 ⊢; push_cast at h2 h0 hm ⊢; linarith
    | senseTransmit =>
      have h2 := dpVal3Ext_succ_le params α k i (j + 2) .senseTransmit
      have h0 := dpVal3Ext_succ_le params α k i j .senseTransmit
      have hm := mul_le_mul_of_nonneg_left (ih 1 (j + 1)) (mul_nonneg hα0 hp0)
      simp only [qVal3Ext_senseTransmit] at h2 h0 ⊢; push_cast at h2 h0 hm ⊢; linarith

/-- Discrete concavity of infinite-horizon 3-action optimal values in `j` (`\label{lemma:LD}`,
Eq. (39)). -/
theorem optDiscVal3Ext_concave_j (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscVal3Ext params α i (j + 2) - optDiscVal3Ext params α i (j + 1) ≤
      optDiscVal3Ext params α i (j + 1) - optDiscVal3Ext params α i j :=
  le_of_tendsto_of_tendsto
    ((tendsto_dpVal3Ext params hα0 hα1 i (j + 2)).sub
      (tendsto_dpVal3Ext params hα0 hα1 i (j + 1)))
    ((tendsto_dpVal3Ext params hα0 hα1 i (j + 1)).sub (tendsto_dpVal3Ext params hα0 hα1 i j))
    (Filter.Eventually.of_forall fun n ↦ dpVal3Ext_concave_j params hα0 n i j)

/-- Horizontal first difference `L_α(i, j) = J_α(i + 1, j) - J_α(i, j)`. -/
noncomputable def horizDiff (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) : ℝ :=
  optDiscVal3Ext params α (i + 1) j - optDiscVal3Ext params α i j

theorem horizDiff_def (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    horizDiff params α i j = optDiscVal3Ext params α (i + 1) j - optDiscVal3Ext params α i j := by
  unfold horizDiff; rfl

@[simp]
theorem horizDiff_apply (params : StatusUpdateParams) (α : ℝ) (i j : ℕ) :
    horizDiff params α i j = optDiscVal3Ext params α (i + 1) j - optDiscVal3Ext params α i j := by
  unfold horizDiff; rfl

/-- Diagonal first difference `D_α(i) = J_α(i + 1, i + 1) - J_α(i, i)`. -/
noncomputable def diagDiff (params : StatusUpdateParams) (α : ℝ) (i : ℕ) : ℝ :=
  optDiscVal3Ext params α (i + 1) (i + 1) - optDiscVal3Ext params α i i

theorem diagDiff_def (params : StatusUpdateParams) (α : ℝ) (i : ℕ) :
    diagDiff params α i =
      optDiscVal3Ext params α (i + 1) (i + 1) - optDiscVal3Ext params α i i := by
  unfold diagDiff; rfl

@[simp]
theorem diagDiff_apply (params : StatusUpdateParams) (α : ℝ) (i : ℕ) :
    diagDiff params α i =
      optDiscVal3Ext params α (i + 1) (i + 1) - optDiscVal3Ext params α i i := by
  unfold diagDiff; rfl

/-- Diagonal differences are nonincreasing: `D_α(i + 1) ≤ D_α(i)` (`\label{lemma:LD}`,
Eq. (30)). -/
theorem diagDiff_antitone (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i : ℕ) (hi : 1 ≤ i) :
    diagDiff params α (i + 1) ≤ diagDiff params α i := by
  rw [diagDiff_def, diagDiff_def]
  have heq1 := optDiscVal3Ext_eq_succ_of_ge params hα0 hα1 (i + 1) (i + 1)
    (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hi) (Or.inr le_rfl)
  have heq2 := optDiscVal3Ext_eq_succ_of_ge params hα0 hα1 i i hi hi (Or.inr le_rfl)
  have heq3 := optDiscVal3Ext_eq_succ_of_ge params hα0 hα1 (i + 1) i
    (Nat.le_succ_of_le hi) hi (Or.inr (Nat.le_succ i))
  have hconc := optDiscVal3Ext_concave_j params hα0.le hα1 (i + 2) i
  linarith

/-- For `j ≥ j₀`, horizontal differences are constant in `j` (`\label{lemma:LD}`, Eq. (31)). -/
theorem horizDiff_eq_succ_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hj : jThreshold0 params α ≤ j) :
    horizDiff params α i j = horizDiff params α i (j + 1) := by
  rw [horizDiff_def, horizDiff_def]
  have h1 := optDiscVal3Ext_sub_of_ge_j0 params hα0 hα1 j hj i hi
  have h2 := optDiscVal3Ext_sub_of_ge_j0 params hα0 hα1 j hj (i + 1) (Nat.le_succ_of_le hi)
  linarith

/-- For `j ≥ j₀`, horizontal differences are strictly bounded by diagonal differences:
`L_α(i, j) < D_α(i)` (`\label{lemma:LD}`, Eq. (31)). -/
theorem horizDiff_lt_diagDiff_of_ge_j0 (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : ℕ) (hi : 1 ≤ i) (hj : jThreshold0 params α ≤ j) :
    horizDiff params α i j < diagDiff params α i := by
  have hdiag_ge : ∀ k : ℕ, 1 ≤ diagDiff params α k := fun k ↦ by
    rw [diagDiff_def]
    linarith [optDiscVal3Ext_mono_i params hα0.le hα1 k k,
      optDiscVal3Ext_mono_j params hα0.le hα1 (k + 1) k]
  have hbase : ∀ k j', iThresholdAlpha params α ≤ k → jThreshold0 params α ≤ j' →
      horizDiff params α k j' < diagDiff params α k := fun k j' hk hj' ↦ by
    have h1k : 1 ≤ k := (one_le_iThresholdAlpha params α).trans hk
    have hp1 := optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 j' hj' k h1k
    have hp2 := optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 j' hj' (k + 1)
      (Nat.le_succ_of_le h1k)
    split_ifs at hp1 hp2 <;> try omega
    have hv1 := optDiscVal3Ext_bellman params hα0.le hα1 k j'
    have hv2 := optDiscVal3Ext_bellman params hα0.le hα1 (k + 1) j'
    rw [hp1, qVal3Ext_senseTransmit] at hv1; rw [hp2, qVal3Ext_senseTransmit] at hv2
    rw [horizDiff_def, hv1, hv2, sub_self]; linarith [hdiag_ge k]
  have hdown : ∀ d k j', 1 ≤ k → iThresholdAlpha params α ≤ k + d →
      jThreshold0 params α ≤ j' → horizDiff params α k j' < diagDiff params α k := by
    intro d
    induction d with
    | zero => intro k j' _ hk hj'; exact hbase k j' (by omega) hj'
    | succ d ih =>
      intro k j' hk hkd hj'
      by_cases hge : iThresholdAlpha params α ≤ k
      · exact hbase k j' hge hj'
      · have hih := ih (k + 1) (j' + 1) (Nat.le_succ_of_le hk) (by omega) (Nat.le_succ_of_le hj')
        have hpol := optDiscPolicy3Ext_threshold_of_ge_j0 params hα0 hα1 j' hj' k hk
        split_ifs at hpol <;> try omega
        have hvk := optDiscVal3Ext_bellman params hα0.le hα1 k j'
        rw [hpol] at hvk
        have hvk1 := optDiscVal3Ext_le_qVal3Ext params hα0.le hα1 (k + 1) j' .retransmit
        have hstep : horizDiff params α k j' ≤
            α * params.p * horizDiff params α (k + 1) (j' + 1) +
            α * (1 - params.p) * diagDiff params α (k + 1) := by
          rw [horizDiff_def, horizDiff_def, diagDiff_def, hvk]
          simp only [qVal3Ext_retransmit] at hvk1 ⊢; linarith
        have ha := mul_lt_mul_of_pos_left hih (mul_pos hα0 params.hp0)
        have hα_lt : α * diagDiff params α (k + 1) < diagDiff params α (k + 1) := by
          nlinarith [hdiag_ge (k + 1)]
        linarith [diagDiff_antitone params hα0 hα1 k hk]
  exact hdown (iThresholdAlpha params α - i) i j hi (by omega) hj

end Papers.arxiv_2108_06007
