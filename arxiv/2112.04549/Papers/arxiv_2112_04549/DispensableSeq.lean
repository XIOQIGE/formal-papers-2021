module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.DispensableTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level Dispensable-Edge Sequences (Lemma 6 and Remark 1)

Formalizes the multi-level locally tree-like sequences `M, g_i, f_i, L_i` and **Lemma 6**
(`\label{lem:dispensable}`, `main.tex:491-549`) together with the sharpened **Remark 1**
(`\label{remark:extra-work}`, `main.tex:678-685`) parameterizations:

* `dispHalfSet`, `dispEdgeCount`, `two_mul_dispEdgeCount`, `dispEdgeCount_le_dispCount`:
  exact count of dispensable edges incident to `U_{≤ L}` and its bound by `dispCount`.
* `dispLevelsM`, `dispSeqG`, `dispSeqF`, `dispSeqL`, `paperDg`, `paperDf`, `remarkDg`, `remarkDf`.
* `DispParamSpec`, `paperDispSpec`, `remarkDispSpec`: unified growth-rate interface.
* `lemma_dispensable_param`, `lemma_dispensable`, `lemma_dispensable_remark`.
-/

public section

open Filter Finset
open scoped Topology Nat

namespace Papers.arxiv_2112_04549

/-! ### Dispensable edges incident to `U_{≤ L}` and parity -/

section DispensableCounts

/-- Half-edges of dispensable edges incident to `U_{≤ L}` in the completed BFS exploration. -/
noncomputable def dispHalfSet {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L : ℕ) :
    Finset (Fin n × Fin Δ) := by
  classical
  exact (exploreFinal C v w).dispEdges.filter fun p ↦
    p.1 ∈ U_le C v w L ∨ (C.val p).1 ∈ U_le C v w L

theorem mem_dispHalfSet {n Δ : ℕ} {C : Config n Δ} {v w : Fin n} {L : ℕ} {p : Fin n × Fin Δ} :
    p ∈ dispHalfSet C v w L ↔
      p ∈ (exploreFinal C v w).dispEdges ∧ (p.1 ∈ U_le C v w L ∨ (C.val p).1 ∈ U_le C v w L) := by
  classical
  simp [dispHalfSet]

/-- Number of dispensable edges incident to `U_{≤ L}` in the completed BFS exploration. -/
noncomputable def dispEdgeCount {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L : ℕ) : ℕ :=
  (dispHalfSet C v w L).card / 2

private theorem even_card_of_fixed_point_free_invol {α : Type*}
    (f : α → α) : ∀ (S : Finset α),
    (∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) → Even S.card := by
  classical
  intro S
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    intro hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hN; exact ⟨0, by simp⟩
    · obtain ⟨hfxS, hfxne, hffx⟩ := hinv x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_mem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfxne, hfxS⟩
      have hcard : S'.card + 2 = S.card := by
        have h1 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem hfx_mem
        have h2 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
        have hpos : 2 ≤ S.card := by
          have : ({x, f x} : Finset α) ⊆ S := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have h2le := Finset.card_le_card this
          rwa [Finset.card_pair hfxne.symm] at h2le
        omega
      have hinv' : ∀ y ∈ S', f y ∈ S' ∧ f y ≠ y ∧ f (f y) = y := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        obtain ⟨hfyS, hfyne, hffy⟩ := hinv y hy2.2
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfyS⟩⟩, hfyne, hffy⟩
        · intro heq
          have : y = x := by rw [← hffy, heq, hffx]
          exact hy2.1 this
        · intro heq
          have : y = f x := by rw [← hffy, heq]
          exact hy1.1 this
      obtain ⟨k, hk⟩ := ih S'.card (by omega) S' rfl hinv'
      exact ⟨k + 1, by omega⟩

theorem two_mul_dispEdgeCount {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L : ℕ) :
    2 * dispEdgeCount C v w L = (dispHalfSet C v w L).card := by
  classical
  have heven : Even (dispHalfSet C v w L).card := by
    refine even_card_of_fixed_point_free_invol (fun p ↦ C.val p) (dispHalfSet C v w L) ?_
    intro p hp
    obtain ⟨hp_d, hor⟩ := Finset.mem_filter.mp hp
    refine ⟨Finset.mem_filter.mpr ⟨exploreFinal_disp_symm C v w hp_d, ?_⟩,
      C.apply_ne p, C.apply_apply p⟩
    rw [C.apply_apply]
    exact hor.symm
  obtain ⟨k, hk⟩ := heven
  unfold dispEdgeCount
  omega

theorem dispEdgeCount_le_dispCount {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L f : ℕ)
    (hf : Δ * (U_le C v w L).card ≤ f) :
    dispEdgeCount C v w L ≤ (exploreState C v w f).dispCount := by
  have h1 := card_dispEdges_incident_U_le_le C v w L f hf
  have h2 := two_mul_dispEdgeCount C v w L
  change (dispHalfSet C v w L).card ≤ 2 * (exploreState C v w f).dispCount at h1
  omega

end DispensableCounts

/-! ### Sequences, growth-rate interface, and Lemma 6 -/

section DispensableLemma

/-- Number of neighborhood levels `M = ⌈log2 (log2 n)⌉₊` (`main.tex:493`). -/
noncomputable def dispLevelsM (n : ℕ) : ℕ := ⌈log2 (log2 (n : ℝ))⌉₊

/-- Parameterized dispensable-edge threshold sequence `{g_i}` (`main.tex:503-504`). -/
noncomputable def dispSeqG (D_g : ℕ → ℝ) (n i : ℕ) : ℕ :=
  if i ≤ 1 then 3 else ⌈(n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 1)) / D_g n⌉₊

/-- Parameterized edge-budget sequence `{f_i}` (`main.tex:503, 505`). -/
noncomputable def dispSeqF (D_f : ℕ → ℝ) (n i : ℕ) : ℕ :=
  if i ≤ 1 then ⌈(n : ℝ) ^ (1 / 8 : ℝ)⌉₊ else ⌈(n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2)) / D_f n⌉₊

/-- Parameterized neighborhood-depth sequence `{L_i}` (`main.tex:506`). -/
noncomputable def dispSeqL (Δ : ℕ) (D_f : ℕ → ℝ) (n i : ℕ) : ℕ :=
  ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF D_f n i : ℝ)⌉₊ - 6

/-- Standard Lemma 6 denominator `D_g(n) = (log2 n)^(1/2)` (`main.tex:504`). -/
noncomputable def paperDg (n : ℕ) : ℝ := (log2 (n : ℝ)) ^ (1 / 2 : ℝ)

/-- Standard Lemma 6 denominator `D_f(n) = (log2 n)^(1/3)` (`main.tex:505`). -/
noncomputable def paperDf (n : ℕ) : ℝ := (log2 (n : ℝ)) ^ (1 / 3 : ℝ)

/-- Remark 1 denominator `D_g(n) = (log2 (log2 n))^(2 + 3ε/4)` (`main.tex:678-685`). -/
noncomputable def remarkDg (ε : ℝ) (n : ℕ) : ℝ := (log2 (log2 (n : ℝ))) ^ (2 + 3 * ε / 4)

/-- Remark 1 denominator `D_f(n) = (log2 (log2 n))^(1 + ε/2)` (`main.tex:678-685`). -/
noncomputable def remarkDf (ε : ℝ) (n : ℕ) : ℝ := (log2 (log2 (n : ℝ))) ^ (1 + ε / 2)

/-- Unified growth-rate specification for `(D_g, D_f, B)` powering both Lemma 6 and Remark 1. -/
structure DispParamSpec where
  /-- Outer dispensable-density denominator `D_g(n)` (paper: `√(log₂ n)`). -/
  D_g : ℕ → ℝ
  /-- Inner dispensable-density denominator `D_f(n)` (paper: `(log₂ n)^(1/3)`). -/
  D_f : ℕ → ℝ
  /-- Distinguishability threshold denominator `B(n)` (paper: `log₂ n`). -/
  B : ℕ → ℝ
  hDf_top : Tendsto D_f atTop atTop
  hDg_le : ∀ᶠ n : ℕ in atTop, D_g n ≤ (n : ℝ) ^ (1 / 16 : ℝ)
  hDf_le_Dg : ∀ᶠ n : ℕ in atTop, D_f n ≤ D_g n
  hprop1 : Tendsto (fun n : ℕ ↦ (dispLevelsM n : ℝ) * D_f n / D_g n) atTop (𝓝 0)
  hprop3 : Tendsto (fun n : ℕ ↦ D_g n / (D_f n) ^ 2) atTop (𝓝 0)
  hB_pos : ∀ᶠ n : ℕ in atTop, 0 < B n
  hprop2 : Tendsto (fun n : ℕ ↦ D_f n / B n) atTop (𝓝 0)

private theorem nat_le_ceil_of_le {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) : k ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α := ℝ)).mp (h.trans (Nat.le_ceil x))

/-- Elementary `ℕ` inequality `2 * Δ^2 ≤ (Δ - 2) * (Δ - 1)^5` for `Δ ≥ 3` (`main.tex:526`). -/
private theorem two_mul_sq_le_sub_mul_pow_five {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    2 * Δ ^ 2 ≤ (Δ - 2) * (Δ - 1) ^ 5 := by
  have h1 : Δ ≤ 2 * (Δ - 1) := by omega
  have h2 : 8 ≤ (Δ - 1) ^ 3 := by
    have : 2 ≤ Δ - 1 := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (Δ - 1) ^ 3 := Nat.pow_le_pow_left this 3
  have h3 : 2 * Δ ^ 2 ≤ (Δ - 1) ^ 5 := by
    calc 2 * Δ ^ 2 ≤ 2 * (2 * (Δ - 1)) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)
      _ = 8 * (Δ - 1) ^ 2 := by ring
      _ ≤ (Δ - 1) ^ 3 * (Δ - 1) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = (Δ - 1) ^ 5 := by ring
  calc 2 * Δ ^ 2 ≤ 1 * (Δ - 1) ^ 5 := by simpa using h3
    _ ≤ (Δ - 2) * (Δ - 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)

/-- `log2 n → ∞` as `n → ∞`. -/
theorem tendsto_log2_nat : Tendsto (fun n : ℕ ↦ log2 (n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (fun n : ℕ ↦ log2 (n : ℝ)) = fun n : ℕ ↦ Real.log (n : ℝ) / Real.log 2 := by
    ext n; exact log2_eq_div_log _
  rw [heq]
  exact hlog.atTop_div_const hpos

/-- `log2 (log2 n) → ∞` as `n → ∞`. -/
theorem tendsto_log2_log2_nat :
    Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ))) atTop atTop := by
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (log2 (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log2_nat
  have heq : (fun n : ℕ ↦ log2 (log2 (n : ℝ))) =
      fun n : ℕ ↦ Real.log (log2 (n : ℝ)) / Real.log 2 := by
    ext n; exact log2_eq_div_log _
  rw [heq]
  exact h1.atTop_div_const hpos

private theorem log2_le_self_of_two_le {x : ℝ} (hx : 2 ≤ x) : log2 x ≤ x := by
  rw [log2_eq_div_log]
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : Real.log x ≤ x / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at this
    linarith [Real.log_two_lt_d9]
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by nlinarith)

private theorem tendsto_inv_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]

private theorem tendsto_log2_div_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ log2 (n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have heq : (fun n : ℕ ↦ log2 (n : ℝ) / (n : ℝ) ^ r) =
      fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ r) / Real.log 2 := by
    ext n; rw [log2_eq_div_log]; ring
  rw [heq]
  simpa using h1.div_const (Real.log 2)

private theorem tendsto_log2_log2_div_log2_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ log2 (log2 (n : ℝ)) / (log2 (n : ℝ)) ^ r) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (log2 (n : ℝ)) / (log2 (n : ℝ)) ^ r) atTop (𝓝 0) :=
    h0.comp tendsto_log2_nat
  have heq : (fun n : ℕ ↦ log2 (log2 (n : ℝ)) / (log2 (n : ℝ)) ^ r) =
      fun n : ℕ ↦ (Real.log (log2 (n : ℝ)) / (log2 (n : ℝ)) ^ r) / Real.log 2 := by
    ext n; rw [log2_eq_div_log]; ring
  rw [heq]
  simpa using h1.div_const (Real.log 2)

private theorem tendsto_dispLevelsM_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (dispLevelsM n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (log2 (n : ℝ) + 1) / (n : ℝ) ^ r) ?_ ?_
  · filter_upwards [tendsto_log2_nat.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
      with n hlog hn
    have hM_le : (dispLevelsM n : ℝ) ≤ log2 (log2 (n : ℝ)) + 1 := by
      unfold dispLevelsM
      exact (Nat.ceil_lt_add_one (log2_nonneg (by linarith))).le
    have hll_le : log2 (log2 (n : ℝ)) ≤ log2 (n : ℝ) := log2_le_self_of_two_le hlog
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h1 := tendsto_log2_div_rpow_nat hr
    have h2 := tendsto_inv_rpow_nat hr
    have heq : (fun n : ℕ ↦ (log2 (n : ℝ) + 1) / (n : ℝ) ^ r) =
        fun n : ℕ ↦ log2 (n : ℝ) / (n : ℝ) ^ r + 1 / (n : ℝ) ^ r := by ext n; ring
    rw [heq]
    simpa using h1.add h2

private theorem tendsto_half_pow_n_sixteenth :
    Tendsto (fun n : ℕ ↦
      (dispLevelsM n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ 2) atTop (𝓝 0) := by
  let C : ℝ := ((64 ! : ℕ) : ℝ) / (Real.log 2) ^ 64
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ C * ((dispLevelsM n : ℝ) / (n : ℝ) ^ (2 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set u : ℝ := (n : ℝ) ^ (1 / 16 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
    have hexp_ge : (Real.log 2 * u) ^ 64 / ((64 ! : ℕ) : ℝ) ≤ Real.exp (Real.log 2 * u) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 64
    have hhalf_eq : (1 / 2 : ℝ) ^ u = (Real.exp (Real.log 2 * u))⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv,
        ← Real.exp_neg]
      congr 1; ring
    have hu64 : u ^ 64 = (n : ℝ) ^ 4 := by
      calc u ^ 64 = ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (64 : ℝ) := (Real.rpow_natCast u 64).symm
        _ = (n : ℝ) ^ ((1 / 16 : ℝ) * 64) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (4 : ℝ) := by norm_num
        _ = (n : ℝ) ^ 4 := Real.rpow_natCast (n : ℝ) 4
    have hhalf_le : (1 / 2 : ℝ) ^ u ≤ C / (n : ℝ) ^ 4 := by
      rw [hhalf_eq]
      have hfac_pos : (0 : ℝ) < ((64 ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 64)
      have hden_pos : 0 < (Real.log 2 * u) ^ 64 / ((64 ! : ℕ) : ℝ) := by positivity
      refine (inv_anti₀ hden_pos hexp_ge).trans_eq ?_
      rw [inv_div, mul_pow, hu64]
      dsimp only [C]; field_simp
    rw [Real.norm_of_nonneg (by positivity)]
    calc (dispLevelsM n : ℝ) * (1 / 2 : ℝ) ^ u * (n : ℝ) ^ 2
        ≤ (dispLevelsM n : ℝ) * (C / (n : ℝ) ^ 4) * (n : ℝ) ^ 2 := by gcongr
      _ = C * ((dispLevelsM n : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by
          rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 from Real.rpow_natCast (n : ℝ) 2]
          field_simp
  · simpa using (tendsto_dispLevelsM_div_rpow (r := 2) (by norm_num)).const_mul C

/-- Standard Lemma 6 parameter bundle (`main.tex:504-505`). -/
noncomputable def paperDispSpec : DispParamSpec where
  D_g := paperDg
  D_f := paperDf
  B := fun n ↦ log2 (n : ℝ)
  hDf_top := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_log2_nat
  hDg_le := by
    filter_upwards [(tendsto_log2_div_rpow_nat (r := 1 / 8) (by norm_num)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_log2_nat.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hlt hlog hn1
    have h1 : log2 (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := (div_le_one (by positivity)).mp hlt.le
    calc paperDg n = (log2 (n : ℝ)) ^ (1 / 2 : ℝ) := rfl
      _ ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h1 (by norm_num)
      _ = (n : ℝ) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  hDf_le_Dg := by
    filter_upwards [tendsto_log2_nat.eventually_ge_atTop 1] with n hlog
    exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  hprop1 := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (log2 (log2 (n : ℝ)) + 1) / (log2 (n : ℝ)) ^ (1 / 6 : ℝ)) ?_ ?_
    · filter_upwards [tendsto_log2_nat.eventually_ge_atTop 2,
        tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hlog hll
      have hM : (dispLevelsM n : ℝ) ≤ log2 (log2 (n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      have hdiv : paperDf n / paperDg n = ((log2 (n : ℝ)) ^ (1 / 6 : ℝ))⁻¹ := by
        unfold paperDf paperDg
        rw [← Real.rpow_sub (by linarith), ← Real.rpow_neg (by linarith)]
        norm_num
      rw [Real.norm_of_nonneg (by unfold paperDf paperDg; positivity), mul_div_assoc, hdiv,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hM (by positivity)
    · have h1 := tendsto_log2_log2_div_log2_rpow (r := 1 / 6) (by norm_num)
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (log2 (n : ℝ)) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (log2 (n : ℝ)) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp tendsto_log2_nat
        refine h0.congr' ?_
        filter_upwards [tendsto_log2_nat.eventually_ge_atTop 1] with n hlog
        rw [Real.rpow_neg (by linarith), ← one_div]
      have heq : (fun n : ℕ ↦ (log2 (log2 (n : ℝ)) + 1) / (log2 (n : ℝ)) ^ (1 / 6 : ℝ)) =
          fun n : ℕ ↦ log2 (log2 (n : ℝ)) / (log2 (n : ℝ)) ^ (1 / 6 : ℝ) +
            1 / (log2 (n : ℝ)) ^ (1 / 6 : ℝ) := by ext n; ring
      rw [heq]; simpa using h1.add h2
  hprop3 := by
    have ht : Tendsto (fun n : ℕ ↦ (log2 (n : ℝ)) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp tendsto_log2_nat
    refine ht.congr' ?_
    filter_upwards [tendsto_log2_nat.eventually_ge_atTop 1] with n hlog
    unfold paperDg paperDf
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_sub (by linarith)]
    norm_num
  hB_pos := tendsto_log2_nat.eventually_gt_atTop 0
  hprop2 := by
    have ht : Tendsto (fun n : ℕ ↦ (log2 (n : ℝ)) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp tendsto_log2_nat
    refine ht.congr' ?_
    filter_upwards [tendsto_log2_nat.eventually_ge_atTop 1] with n hlog
    unfold paperDf
    calc (log2 (n : ℝ)) ^ (-(2 / 3 : ℝ))
        = (log2 (n : ℝ)) ^ ((1 / 3 : ℝ) - 1) := by norm_num
      _ = (log2 (n : ℝ)) ^ (1 / 3 : ℝ) / (log2 (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_sub (by linarith) _ _
      _ = (log2 (n : ℝ)) ^ (1 / 3 : ℝ) / log2 (n : ℝ) := by rw [Real.rpow_one]

theorem paperDispSpec_B (n : ℕ) : paperDispSpec.B n = log2 (n : ℝ) := by rfl

/-- Remark 1 parameter bundle (`main.tex:678-685`). -/
noncomputable def remarkDispSpec {ε : ℝ} (hε : 0 < ε) : DispParamSpec where
  D_g := remarkDg ε
  D_f := remarkDf ε
  B := fun n ↦ (log2 (log2 (n : ℝ))) ^ (2 + ε)
  hDf_top := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 + ε / 2)).comp tendsto_log2_log2_nat
  hDg_le := by
    let α : ℝ := 2 + 3 * ε / 4
    have hα_pos : 0 < α := by positivity
    have hr_pos : 0 < 1 / (16 * α) := by positivity
    filter_upwards [(tendsto_log2_div_rpow_nat hr_pos).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_log2_nat.eventually_ge_atTop 2,
      tendsto_log2_log2_nat.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
      with n hlt hlog hll hn1
    have h1 : log2 (log2 (n : ℝ)) ≤ (n : ℝ) ^ (1 / (16 * α)) :=
      (log2_le_self_of_two_le hlog).trans ((div_le_one (by positivity)).mp hlt.le)
    calc remarkDg ε n = (log2 (log2 (n : ℝ))) ^ α := rfl
      _ ≤ ((n : ℝ) ^ (1 / (16 * α))) ^ α := Real.rpow_le_rpow (by linarith) h1 hα_pos.le
      _ = (n : ℝ) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; field_simp [hα_pos.ne']
  hDf_le_Dg := by
    filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hll
    exact Real.rpow_le_rpow_of_exponent_le hll (by linarith)
  hprop1 := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ 2 * (log2 (log2 (n : ℝ))) ^ (-(ε / 4))) ?_ ?_
    · filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hll
      have hM : (dispLevelsM n : ℝ) ≤ 2 * log2 (log2 (n : ℝ)) := by
        unfold dispLevelsM
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ log2 (log2 (n : ℝ)) by linarith)
        linarith
      have hdiv : remarkDf ε n / remarkDg ε n = (log2 (log2 (n : ℝ))) ^ (-1 - ε / 4) := by
        unfold remarkDf remarkDg
        rw [← Real.rpow_sub (by linarith)]
        congr 1; ring
      rw [Real.norm_of_nonneg (by unfold remarkDf remarkDg; positivity), mul_div_assoc, hdiv]
      calc (dispLevelsM n : ℝ) * (log2 (log2 (n : ℝ))) ^ (-1 - ε / 4)
          ≤ (2 * log2 (log2 (n : ℝ))) * (log2 (log2 (n : ℝ))) ^ (-1 - ε / 4) := by gcongr
        _ = 2 * ((log2 (log2 (n : ℝ))) ^ (1 : ℝ) * (log2 (log2 (n : ℝ))) ^ (-1 - ε / 4)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (log2 (log2 (n : ℝ))) ^ (-(ε / 4)) := by
            rw [← Real.rpow_add (by linarith)]; congr 2; ring
    · simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < ε / 4 by positivity)).comp
        tendsto_log2_log2_nat).const_mul 2
  hprop3 := by
    have ht : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (-(ε / 4))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < ε / 4 by positivity)).comp tendsto_log2_log2_nat
    refine ht.congr' ?_
    filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hll
    unfold remarkDg remarkDf
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_sub (by linarith)]
    congr 1; ring
  hB_pos := by
    filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hll
    exact Real.rpow_pos_of_pos (by linarith) _
  hprop2 := by
    have ht : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (-(1 + ε / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + ε / 2 by positivity)).comp tendsto_log2_log2_nat
    refine ht.congr' ?_
    filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 1] with n hll
    unfold remarkDf
    rw [← Real.rpow_sub (by linarith)]
    congr 1; ring

theorem remarkDispSpec_B {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (remarkDispSpec hε).B n = (log2 (log2 (n : ℝ))) ^ (2 + ε) := by rfl

/-- **Unified parameterized Lemma 6 (`\label{lem:dispensable}` + `\label{remark:extra-work}`)**:
for any `S : DispParamSpec` and `Δ ≥ 3`, the sequences `g = dispSeqG S.D_g`, `f = dispSeqF S.D_f`,
`L = dispSeqL Δ S.D_f` satisfy monotonicity and all 3 properties of `\label{lem:dispensable}`. -/
theorem lemma_dispensable_param {Δ : ℕ} (hΔ : 3 ≤ Δ) (S : DispParamSpec) :
    (∀ᶠ n : ℕ in atTop,
      2 ≤ dispLevelsM n ∧ 1 ≤ dispSeqL Δ S.D_f n 1 ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ dispLevelsM n →
        dispSeqG S.D_g n i ≤ dispSeqG S.D_g n j ∧
        dispSeqF S.D_f n i ≤ dispSeqF S.D_f n j ∧
        dispSeqL Δ S.D_f n i ≤ dispSeqL Δ S.D_f n j)) ∧
    (∀ n, dispSeqG S.D_g n 1 = 3) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 2 (dispLevelsM n),
      (dispSeqG S.D_g n i : ℝ) ≤
        ε * (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (i - 1))) / (dispLevelsM n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ + 2 ≤
        dispSeqL Δ S.D_f n (dispLevelsM n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | ∃ i ∈ Finset.Icc 1 (dispLevelsM n),
            dispSeqG S.D_g n i ≤ dispEdgeCount C v w (dispSeqL Δ S.D_f n i)}).toReal ≤
          ε / (n : ℝ) ^ 2) := by
  have hbase_gt : (1 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < Δ - 1)
  have hbase_pos : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by linarith
  have hDf_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ S.D_f n := S.hDf_top.eventually_ge_atTop 1
  have hDg_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ S.D_g n := by
    filter_upwards [hDf_ge1, S.hDf_le_Dg] with n h1 h2; linarith
  have hM_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ dispLevelsM n := by
    filter_upwards [tendsto_log2_log2_nat.eventually_ge_atTop 2] with n h
    exact nat_le_ceil_of_le (by norm_cast)
  have hn16_big : ∀ᶠ n : ℕ in atTop,
      max (3 : ℝ) ((((Δ - 1 : ℕ) : ℝ) ^ 8)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop _
  have hf_ge_pow8 : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i →
      (((Δ - 1 : ℕ) : ℝ) ^ 8) ≤ (dispSeqF S.D_f n i : ℝ) := by
    filter_upwards [hn16_big, hDf_ge1, S.hDf_le_Dg, S.hDg_le, eventually_ge_atTop (2 : ℕ)]
      with n hn16 hDf1 hDfDg hDg16 hn2 i hi
    have hpow8_le : (((Δ - 1 : ℕ) : ℝ) ^ 8) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      (le_max_right _ _).trans hn16
    by_cases hi1 : i ≤ 1
    · unfold dispSeqF; simp only [hi1, ↓reduceIte]
      have h1 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      exact (hpow8_le.trans h1).trans (Nat.le_ceil _)
    · unfold dispSeqF; simp only [hi1, ↓reduceIte]
      have hexp : (1 / 8 : ℝ) ≤ 1 - 7 / (2 : ℝ) ^ (i + 2) := by
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
          have : 3 ≤ i + 2 := by omega
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (2 : ℝ) ^ (i + 2) := pow_le_pow_right₀ (by norm_num) this
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
        linarith
      have hpow_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp
      have hdiv_ge : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2)) / S.D_f n := by
        have hDf_le16 : S.D_f n ≤ (n : ℝ) ^ (1 / 16 : ℝ) := hDfDg.trans hDg16
        have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        rw [le_div_iff₀ (by linarith)]
        calc (n : ℝ) ^ (1 / 16 : ℝ) * S.D_f n
            ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 8 : ℝ) := hsq
          _ ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2)) := hpow_le
      exact (hpow8_le.trans hdiv_ge).trans (Nat.le_ceil _)
  have hL_ge_log : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i →
      8 ≤ ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ)⌉₊ ∧
      1 ≤ dispSeqL Δ S.D_f n i ∧
      Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ) - 6 ≤ (dispSeqL Δ S.D_f n i : ℝ) ∧
      (dispSeqL Δ S.D_f n i : ℝ) <
        Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ) - 5 := by
    filter_upwards [hf_ge_pow8] with n hf8 i hi
    have hlog_ge8 : (8 : ℝ) ≤ Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ) := by
      have h8eq : (8 : ℝ) = Real.logb ((Δ - 1 : ℕ) : ℝ) (((Δ - 1 : ℕ) : ℝ) ^ 8) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hbase_gt, mul_one]; norm_num
      rw [h8eq]
      exact Real.logb_le_logb_of_le hbase_gt (by positivity) (hf8 i hi)
    have hceil_ge8 : 8 ≤ ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ)⌉₊ :=
      nat_le_ceil_of_le (by norm_cast)
    have hL_eq : (dispSeqL Δ S.D_f n i : ℝ) =
        (⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ)⌉₊ : ℝ) - 6 := by
      unfold dispSeqL; rw [Nat.cast_sub (by omega)]; norm_num
    refine ⟨hceil_ge8, by unfold dispSeqL; omega, ?_, ?_⟩
    · rw [hL_eq]; linarith [Nat.le_ceil (Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ))]
    · rw [hL_eq]
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.logb ((Δ - 1 : ℕ) : ℝ)
        (dispSeqF S.D_f n i : ℝ) by linarith)
      linarith
  refine ⟨?_, fun n ↦ by simp [dispSeqG], ?_, ?_, ?_⟩
  · -- Monotonicity + M ≥ 2 + L_1 ≥ 1
    filter_upwards [hM_ge2, hL_ge_log, hDf_ge1, S.hDf_le_Dg, S.hDg_le, hn16_big,
      eventually_ge_atTop (2 : ℕ)] with n hM hL hDf1 hDfDg hDg16 hn16 hn2
    refine ⟨hM, (hL 1 le_rfl).2.1, fun i j hi hij hjM ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hg_mono : dispSeqG S.D_g n i ≤ dispSeqG S.D_g n j := by
      unfold dispSeqG
      by_cases hi1 : i ≤ 1
      · simp only [hi1, ↓reduceIte]
        by_cases hj1 : j ≤ 1
        · simp only [hj1, ↓reduceIte, le_refl]
        · simp only [hj1, ↓reduceIte]
          have hexp : (1 / 8 : ℝ) ≤ 1 - 7 / (2 : ℝ) ^ (j + 1) := by
            have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
              have : 3 ≤ j + 1 := by omega
              calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
                _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) this
            have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
            linarith
          have hpow_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (j + 1)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
          have hge3 : (3 : ℝ) ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (j + 1)) / S.D_g n := by
            have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
            have h1 : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := (le_max_left _ _).trans hn16
            have hDg0 : 0 ≤ S.D_g n := by linarith
            rw [le_div_iff₀ (by linarith)]
            calc (3 : ℝ) * S.D_g n ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
              _ = (n : ℝ) ^ (1 / 8 : ℝ) := hsq
              _ ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (j + 1)) := hpow_le
          exact nat_le_ceil_of_le (by simpa using hge3)
      · have hj1 : ¬ j ≤ 1 := by omega
        simp only [hi1, hj1, ↓reduceIte]
        refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by linarith))
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
        linarith
    have hf_mono : dispSeqF S.D_f n i ≤ dispSeqF S.D_f n j := by
      unfold dispSeqF
      by_cases hi1 : i ≤ 1
      · simp only [hi1, ↓reduceIte]
        by_cases hj1 : j ≤ 1
        · simp only [hj1, ↓reduceIte, le_refl]
        · simp only [hj1, ↓reduceIte]
          refine Nat.ceil_mono ?_
          have hexp : (9 / 16 : ℝ) ≤ 1 - 7 / (2 : ℝ) ^ (j + 2) := by
            have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
              have : 4 ≤ j + 2 := by omega
              calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
                _ ≤ (2 : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by norm_num) this
            have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
            linarith
          have hpow_le : (n : ℝ) ^ (9 / 16 : ℝ) ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (j + 2)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
          have hDf_le16 : S.D_f n ≤ (n : ℝ) ^ (1 / 16 : ℝ) := hDfDg.trans hDg16
          rw [le_div_iff₀ (by linarith)]
          calc (n : ℝ) ^ (1 / 8 : ℝ) * S.D_f n
              ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
            _ = (n : ℝ) ^ (3 / 16 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
            _ ≤ (n : ℝ) ^ (9 / 16 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            _ ≤ (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (j + 2)) := hpow_le
      · have hj1 : ¬ j ≤ 1 := by omega
        simp only [hi1, hj1, ↓reduceIte]
        refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (by linarith))
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
        linarith
    have hL_mono : dispSeqL Δ S.D_f n i ≤ dispSeqL Δ S.D_f n j := by
      unfold dispSeqL
      refine Nat.sub_le_sub_right (Nat.ceil_mono ?_) 6
      have hfi_pos : (0 : ℝ) < (dispSeqF S.D_f n i : ℝ) := by
        unfold dispSeqF
        split_ifs
        · exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
        · exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (by positivity) (by linarith)))
      exact Real.logb_le_logb_of_le hbase_gt hfi_pos (by exact_mod_cast hf_mono)
    exact ⟨hg_mono, hf_mono, hL_mono⟩
  · -- Property 1: g_i * M ≤ ε * (Δ - 1)^(L_{i-1}) uniformly over i ∈ [2, M]
    intro ε hε
    let δ : ℝ := ε / (2 * (((Δ - 1 : ℕ) : ℝ) ^ 6))
    have hδ : 0 < δ := by positivity
    have hsmall : ∀ᶠ n : ℕ in atTop, (dispLevelsM n : ℝ) * S.D_f n / S.D_g n ≤ δ :=
      (S.hprop1.eventually (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
    filter_upwards [hM_ge2, hL_ge_log, hDf_ge1, hDg_ge1, S.hDg_le, hn16_big, hsmall,
      eventually_ge_atTop (2 : ℕ)] with n hM hL hDf1 hDg1 hDg16 hn16 hsm hn2 i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hM_pos : (0 : ℝ) < (dispLevelsM n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hM_pos]
    set A : ℝ := (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 1))
    have hA_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ A := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
        have : 3 ≤ i + 1 := by omega
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) this
      have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
      linarith
    have hA_div_ge1 : (1 : ℝ) ≤ A / S.D_g n := by
      have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by linarith [(le_max_left _ _).trans hn16]
      rw [le_div_iff₀ (by linarith)]
      calc 1 * S.D_g n ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
        _ = (n : ℝ) ^ (1 / 8 : ℝ) := hsq
        _ ≤ A := hA_ge
    have hgi_le : (dispSeqG S.D_g n i : ℝ) ≤ 2 * (A / S.D_g n) := by
      unfold dispSeqG
      simp only [show ¬ i ≤ 1 by omega, ↓reduceIte]
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ A / S.D_g n by linarith)
      linarith
    have hfprev_ge : A / S.D_f n ≤ (dispSeqF S.D_f n (i - 1) : ℝ) := by
      unfold dispSeqF
      by_cases hi2' : i - 1 ≤ 1
      · simp only [hi2', ↓reduceIte]
        have hi_eq : i = 2 := by omega
        have hA_eq : A = (n : ℝ) ^ (1 / 8 : ℝ) := by dsimp only [A]; rw [hi_eq]; norm_num
        rw [hA_eq]
        exact (div_le_self (by positivity) hDf1).trans (Nat.le_ceil _)
      · simp only [hi2', ↓reduceIte]
        have heq : i - 1 + 2 = i + 1 := by omega
        rw [heq]
        exact Nat.le_ceil (A / S.D_f n)
    have hpow_ge : (dispSeqF S.D_f n (i - 1) : ℝ) / (((Δ - 1 : ℕ) : ℝ) ^ 6) ≤
        (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (i - 1))) := by
      have hLge := (hL (i - 1) (by omega)).2.2.1
      have hfp_pos : (0 : ℝ) < (dispSeqF S.D_f n (i - 1) : ℝ) := by
        have : 0 < A / S.D_f n := div_pos (by positivity) (by linarith)
        linarith
      calc (dispSeqF S.D_f n (i - 1) : ℝ) / (((Δ - 1 : ℕ) : ℝ) ^ 6)
          = ((Δ - 1 : ℕ) : ℝ) ^ (Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (i - 1) : ℝ)) /
              (((Δ - 1 : ℕ) : ℝ) ^ (6 : ℝ)) := by
            rw [Real.rpow_logb hbase_pos hbase_gt.ne' hfp_pos,
              show (((Δ - 1 : ℕ) : ℝ) ^ (6 : ℝ)) = ((Δ - 1 : ℕ) : ℝ) ^ 6 by
                exact_mod_cast Real.rpow_natCast ((Δ - 1 : ℕ) : ℝ) 6]
        _ = ((Δ - 1 : ℕ) : ℝ) ^
              (Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (i - 1) : ℝ) - 6) :=
            (Real.rpow_sub hbase_pos _ _).symm
        _ ≤ ((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (i - 1) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_gt.le hLge
        _ = (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (i - 1))) := Real.rpow_natCast _ _
    calc (dispSeqG S.D_g n i : ℝ) * (dispLevelsM n : ℝ)
        ≤ (2 * (A / S.D_g n)) * (dispLevelsM n : ℝ) := by gcongr
      _ = 2 * ((dispLevelsM n : ℝ) * S.D_f n / S.D_g n) * (A / S.D_f n) := by
          field_simp [show S.D_f n ≠ 0 by linarith, show S.D_g n ≠ 0 by linarith]
      _ ≤ 2 * δ * (dispSeqF S.D_f n (i - 1) : ℝ) := by
          have hA_nn : 0 ≤ A / S.D_f n := div_nonneg (by positivity) (by linarith)
          exact mul_le_mul (by gcongr) hfprev_ge hA_nn (by positivity)
      _ = ε * ((dispSeqF S.D_f n (i - 1) : ℝ) / (((Δ - 1 : ℕ) : ℝ) ^ 6)) := by
          dsimp only [δ]; field_simp
      _ ≤ ε * (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (i - 1))) := by gcongr
  · -- Property 2: L_M ≥ ⌈log_{Δ-1}(3 n / B n)⌉₊ + 2
    let c0 : ℝ := (2 : ℝ) ^ (-7 / 4 : ℝ) / ((3 : ℝ) * (((Δ - 1 : ℕ) : ℝ) ^ 8))
    have hc0 : 0 < c0 := by positivity
    have hsm : ∀ᶠ n : ℕ in atTop, S.D_f n / S.B n ≤ c0 :=
      (S.hprop2.eventually (gt_mem_nhds hc0)).mono fun _ h ↦ h.le
    filter_upwards [hM_ge2, hL_ge_log, hDf_ge1, S.hB_pos, hsm,
      tendsto_log2_nat.eventually_ge_atTop 2, eventually_ge_atTop (16 : ℕ)]
      with n hM hL hDf1 hBp hsm_n hlog2_ge2 hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2pow : 4 * log2 (n : ℝ) ≤ (2 : ℝ) ^ (dispLevelsM n + 2) := by
      have hM_ge : log2 (log2 (n : ℝ)) ≤ (dispLevelsM n : ℝ) := Nat.le_ceil _
      have h1 : log2 (n : ℝ) ≤ (2 : ℝ) ^ (dispLevelsM n) := by
        calc log2 (n : ℝ)
            = (2 : ℝ) ^ (Real.logb 2 (log2 (n : ℝ))) :=
              (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
          _ = (2 : ℝ) ^ (log2 (log2 (n : ℝ))) := by rw [← log2_eq_logb]
          _ ≤ (2 : ℝ) ^ (dispLevelsM n : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_ge
          _ = (2 : ℝ) ^ (dispLevelsM n) := Real.rpow_natCast 2 _
      rw [pow_add]
      linarith
    have hpow_ge : (2 : ℝ) ^ (-7 / 4 : ℝ) * (n : ℝ) ≤
        (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (dispLevelsM n + 2)) := by
      have hexp : 1 - 7 / (4 * log2 (n : ℝ)) ≤ 1 - 7 / (2 : ℝ) ^ (dispLevelsM n + 2) := by
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num)
          (show (0 : ℝ) < 4 * log2 (n : ℝ) by linarith) h2pow
        linarith
      have h1 : (n : ℝ) ^ (1 - 7 / (4 * log2 (n : ℝ))) = (2 : ℝ) ^ (-7 / 4 : ℝ) * (n : ℝ) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        rw [div_eq_mul_inv, mul_comm (n : ℝ), ← Real.exp_neg]
        congr 1; congr 1
        rw [log2_eq_div_log]
        field_simp
      rw [← h1]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp
    have hfM_ge : (((Δ - 1 : ℕ) : ℝ) ^ 8) * ((3 : ℝ) * (n : ℝ) / S.B n) ≤
        (dispSeqF S.D_f n (dispLevelsM n) : ℝ) := by
      unfold dispSeqF
      simp only [show ¬ dispLevelsM n ≤ 1 by omega, ↓reduceIte]
      refine le_trans ?_ (Nat.le_ceil _)
      have h1 : S.D_f n ≤ c0 * S.B n := (div_le_iff₀ hBp).mp hsm_n
      have h2 : (((Δ - 1 : ℕ) : ℝ) ^ 8) * ((3 : ℝ) * (n : ℝ) / S.B n) * S.D_f n ≤
          (2 : ℝ) ^ (-7 / 4 : ℝ) * (n : ℝ) := by
        calc (((Δ - 1 : ℕ) : ℝ) ^ 8) * ((3 : ℝ) * (n : ℝ) / S.B n) * S.D_f n
            ≤ (((Δ - 1 : ℕ) : ℝ) ^ 8) * ((3 : ℝ) * (n : ℝ) / S.B n) * (c0 * S.B n) := by gcongr
          _ = (2 : ℝ) ^ (-7 / 4 : ℝ) * (n : ℝ) := by
              dsimp only [c0]; field_simp [hBp.ne']
      exact (le_div_iff₀ (by linarith)).mpr (h2.trans hpow_ge)
    have hlog_ge : Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n) + 8 ≤
        Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ) := by
      have h3nB_pos : (0 : ℝ) < (3 : ℝ) * (n : ℝ) / S.B n := by positivity
      calc Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n) + 8
          = Real.logb ((Δ - 1 : ℕ) : ℝ) (((Δ - 1 : ℕ) : ℝ) ^ 8) +
              Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n) := by
            rw [Real.logb_pow, Real.logb_self_eq_one hbase_gt, mul_one, add_comm]; norm_num
        _ = Real.logb ((Δ - 1 : ℕ) : ℝ)
              ((((Δ - 1 : ℕ) : ℝ) ^ 8) * ((3 : ℝ) * (n : ℝ) / S.B n)) :=
            (Real.logb_mul (by positivity) h3nB_pos.ne').symm
        _ ≤ Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ) :=
            Real.logb_le_logb_of_le hbase_gt (by positivity) hfM_ge
    have hceil_ge : ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ + 8 ≤
        ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ)⌉₊ := by
      have h8le : 8 ≤ ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ)⌉₊ :=
        (hL (dispLevelsM n) (by omega)).1
      have hsub : ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ ≤
          ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ)⌉₊ - 8 := by
        refine Nat.ceil_le.mpr ?_
        rw [Nat.cast_sub h8le]
        have := Nat.le_ceil (Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n (dispLevelsM n) : ℝ))
        norm_num; linarith
      omega
    unfold dispSeqL
    omega
  · -- Property 3: P[∃ i ∈ [1, M], g_i ≤ dispEdgeCount C v w (L_i)] ≤ ε / n^2
    intro ε hε
    have h1_tend : Tendsto (fun n : ℕ ↦ (8 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul ((8 * Real.exp 1 / 3) ^ 3)
    have h1_ev : ∀ᶠ n : ℕ in atTop,
        (8 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε / 2 :=
      (h1_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).mono fun _ h ↦ h.le
    have h2_ev : ∀ᶠ n : ℕ in atTop,
        (dispLevelsM n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ 2 ≤ ε / 2 :=
      (tendsto_half_pow_n_sixteenth.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).mono
        fun _ h ↦ h.le
    have hratio_ev : ∀ᶠ n : ℕ in atTop, 8 * Real.exp 1 * (S.D_g n / (S.D_f n) ^ 2) ≤ 1 / 2 := by
      have ht := S.hprop3.const_mul (8 * Real.exp 1)
      rw [mul_zero] at ht
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    have hDf_big : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ S.D_f n := S.hDf_top.eventually_ge_atTop 8
    have hn_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) + 4 ≤ (n : ℝ) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (4 : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) + 4 * (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
        have ha := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 8 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul 4
        have hb := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul 4
        simpa using ha.add hb
      filter_upwards [(h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))),
        eventually_ge_atTop (1 : ℕ)] with n hlt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hmul : ((4 : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) + 4 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ≤
          1 * (n : ℝ) := mul_le_mul_of_nonneg_right hlt.le hn_pos.le
      have hsimp : ((4 : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) + 4 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) =
          4 * (n : ℝ) ^ (1 / 8 : ℝ) + 4 := by
        rw [add_mul, mul_assoc, mul_assoc]
        have h1 : (n : ℝ) ^ (-(7 / 8 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
          calc (n : ℝ) ^ (-(7 / 8 : ℝ)) * (n : ℝ)
              = (n : ℝ) ^ (-(7 / 8 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (-(7 / 8 : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (1 / 8 : ℝ) := by norm_num
        have h2 : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) = 1 := by
          rw [Real.rpow_neg_one, inv_mul_cancel₀ hn_pos.ne']
        rw [h1, h2, mul_one]
      linarith
    filter_upwards [hM_ge2, hf_ge_pow8, hL_ge_log, hDf_big, S.hDf_le_Dg, S.hDg_le, hn16_big,
      h1_ev, h2_ev, hratio_ev, hn_big, eventually_ge_atTop (16 : ℕ)] with
      n hM hf8 hL hDf8 hDfDg hDg16 hn16 h1_b h2_b hrat hnbig hn16_nat heven _ v w
    classical
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hΔ_le_pow8 : (Δ : ℝ) ≤ (((Δ - 1 : ℕ) : ℝ) ^ 8) := by
      have hnat : Δ ≤ (Δ - 1) ^ 8 := by
        have h2 : 2 ≤ (Δ - 1) ^ 7 := by
          have : 2 ≤ Δ - 1 := by omega
          calc 2 ≤ 2 ^ 7 := by norm_num
            _ ≤ (Δ - 1) ^ 7 := Nat.pow_le_pow_left this 7
        calc Δ ≤ 2 * (Δ - 1) := by omega
          _ ≤ (Δ - 1) ^ 7 * (Δ - 1) := Nat.mul_le_mul_right _ h2
          _ = (Δ - 1) ^ 8 := by ring
      exact_mod_cast hnat
    have hunion :
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | ∃ i ∈ Finset.Icc 1 (dispLevelsM n),
            dispSeqG S.D_g n i ≤ dispEdgeCount C v w (dispSeqL Δ S.D_f n i)}).toReal ≤
        ∑ i ∈ Finset.Icc 1 (dispLevelsM n),
          ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
            {C | dispSeqG S.D_g n i ≤
              (exploreState C v w (dispSeqF S.D_f n i)).dispCount}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_cast
      refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
      intro C hC
      obtain ⟨i, hi, hge⟩ := (Finset.mem_filter.mp hC).2
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hLt := (hL i hi1).2.2.2
      have hU_le_fi : Δ * (U_le C v w (dispSeqL Δ S.D_f n i)).card ≤ dispSeqF S.D_f n i := by
        have h1 := card_U_le_mul_le hΔ C v w (dispSeqL Δ S.D_f n i)
        have h2 := two_mul_sq_le_sub_mul_pow_five hΔ
        have hpow5 : ((Δ - 1 : ℕ) ^ (dispSeqL Δ S.D_f n i + 5) : ℕ) ≤ dispSeqF S.D_f n i := by
          have hltR : (((Δ - 1 : ℕ) ^ (dispSeqL Δ S.D_f n i + 5) : ℕ) : ℝ) <
              (dispSeqF S.D_f n i : ℝ) := by
            have hfp : (0 : ℝ) < (dispSeqF S.D_f n i : ℝ) :=
              lt_of_lt_of_le (by positivity) (hf8 i hi1)
            calc (((Δ - 1 : ℕ) ^ (dispSeqL Δ S.D_f n i + 5) : ℕ) : ℝ)
                = ((Δ - 1 : ℕ) : ℝ) ^ ((dispSeqL Δ S.D_f n i : ℝ) + 5) := by
                  rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
              _ < ((Δ - 1 : ℕ) : ℝ) ^
                    (Real.logb ((Δ - 1 : ℕ) : ℝ) (dispSeqF S.D_f n i : ℝ)) :=
                  Real.rpow_lt_rpow_of_exponent_lt hbase_gt (by linarith)
              _ = (dispSeqF S.D_f n i : ℝ) := Real.rpow_logb hbase_pos hbase_gt.ne' hfp
          exact_mod_cast hltR.le
        have h3 : (Δ - 2) * (Δ * (U_le C v w (dispSeqL Δ S.D_f n i)).card) ≤
            (Δ - 2) * dispSeqF S.D_f n i := by
          calc (Δ - 2) * (Δ * (U_le C v w (dispSeqL Δ S.D_f n i)).card)
              = Δ * ((Δ - 2) * (U_le C v w (dispSeqL Δ S.D_f n i)).card) := by ring
            _ ≤ Δ * (2 * Δ * (Δ - 1) ^ dispSeqL Δ S.D_f n i) := Nat.mul_le_mul_left Δ h1
            _ = (2 * Δ ^ 2) * (Δ - 1) ^ dispSeqL Δ S.D_f n i := by ring
            _ ≤ ((Δ - 2) * (Δ - 1) ^ 5) * (Δ - 1) ^ dispSeqL Δ S.D_f n i :=
                Nat.mul_le_mul_right _ h2
            _ = (Δ - 2) * (Δ - 1) ^ (dispSeqL Δ S.D_f n i + 5) := by rw [pow_add]; ring
            _ ≤ (Δ - 2) * dispSeqF S.D_f n i := Nat.mul_le_mul_left _ hpow5
        exact Nat.le_of_mul_le_mul_left h3 (by omega)
      have hdisp_le := dispEdgeCount_le_dispCount C v w (dispSeqL Δ S.D_f n i)
        (dispSeqF S.D_f n i) hU_le_fi
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge.trans hdisp_le⟩⟩
    have hsplit : Finset.Icc 1 (dispLevelsM n) = insert 1 (Finset.Icc 2 (dispLevelsM n)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not_mem : 1 ∉ Finset.Icc 2 (dispLevelsM n) := by simp
    have hterm1 :
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | dispSeqG S.D_g n 1 ≤ (exploreState C v w (dispSeqF S.D_f n 1)).dispCount}).toReal ≤
        (ε / 2) / (n : ℝ) ^ 2 := by
      have hf1_ge_Δ : Δ ≤ dispSeqF S.D_f n 1 := by exact_mod_cast hΔ_le_pow8.trans (hf8 1 le_rfl)
      have hf1_le : (dispSeqF S.D_f n 1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        unfold dispSeqF; simp only [le_refl, ↓reduceIte]
        have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) by positivity)]
      have h4f1 : 4 * dispSeqF S.D_f n 1 ≤ Δ * n := by
        have h1 : (4 * (dispSeqF S.D_f n 1 : ℝ)) ≤ (Δ * n : ℝ) := by
          have hΔ3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have h8 : 4 * (2 * (n : ℝ) ^ (1 / 8 : ℝ)) ≤ 3 * (n : ℝ) := by linarith
          nlinarith
        exact_mod_cast h1
      have htail := prob_dispCount_ge_le_exp (by omega : 1 ≤ Δ) v w
        (f := dispSeqF S.D_f n 1) (g := 3) (by omega) hf1_ge_Δ h4f1 heven
      have hg1 : dispSeqG S.D_g n 1 = 3 := by simp [dispSeqG]
      rw [hg1]
      refine htail.trans ?_
      have hbase : 2 * Real.exp 1 * (dispSeqF S.D_f n 1 : ℝ) ^ 2 / (3 * (n : ℝ)) ≤
          (8 * Real.exp 1 / 3) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hsq : (dispSeqF S.D_f n 1 : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          calc (dispSeqF S.D_f n 1 : ℝ) ^ 2
              ≤ (2 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
            _ = 4 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℝ) := by
                rw [mul_pow, Real.rpow_two]; norm_num
            _ = 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        calc 2 * Real.exp 1 * (dispSeqF S.D_f n 1 : ℝ) ^ 2 / (3 * (n : ℝ))
            ≤ 2 * Real.exp 1 * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (3 * (n : ℝ)) := by gcongr
          _ = (8 * Real.exp 1 / 3) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (8 * Real.exp 1 / 3) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
              rw [← Real.rpow_sub hn_pos]; norm_num
      calc (2 * Real.exp 1 * (dispSeqF S.D_f n 1 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) * (n : ℝ))) ^ 3
          ≤ ((8 * Real.exp 1 / 3) * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 := by push_cast; gcongr
        _ = ((8 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ))) / (n : ℝ) ^ 2 := by
            rw [mul_pow]
            have hp : ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 * (n : ℝ) ^ 2 = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast (n : ℝ) 2,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
              norm_num
            rw [eq_div_iff (by positivity)]
            calc (8 * Real.exp 1 / 3) ^ 3 * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 * (n : ℝ) ^ 2
                = (8 * Real.exp 1 / 3) ^ 3 * (((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 * (n : ℝ) ^ 2) := by
                  ring
              _ = (8 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hp]
        _ ≤ (ε / 2) / (n : ℝ) ^ 2 := by gcongr
    have hterm_ge2 : ∀ i ∈ Finset.Icc 2 (dispLevelsM n),
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | dispSeqG S.D_g n i ≤ (exploreState C v w (dispSeqF S.D_f n i)).dispCount}).toReal ≤
        (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hDf_pos : (0 : ℝ) < S.D_f n := by linarith
      have hDg_pos : (0 : ℝ) < S.D_g n := by linarith
      set Ai : ℝ := (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2))
      set Bi : ℝ := (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 1))
      have hAi_sq : Ai ^ 2 = Bi * (n : ℝ) := by
        dsimp only [Ai, Bi]
        calc ((n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2))) ^ 2
            = ((n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ = (n : ℝ) ^ ((1 - 7 / (2 : ℝ) ^ (i + 2)) * 2) := (Real.rpow_mul hn_pos.le _ _).symm
          _ = (n : ℝ) ^ ((1 - 7 / (2 : ℝ) ^ (i + 1)) + 1) := by
              congr 1; rw [pow_succ]; field_simp; ring
          _ = (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 1)) * (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_add hn_pos _ _
          _ = (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 1)) * (n : ℝ) := by rw [Real.rpow_one]
      have hBi_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ Bi := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
          have : 3 ≤ i + 1 := by omega
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) this
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
        linarith
      have hgi_ge_n16 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (dispSeqG S.D_g n i : ℝ) := by
        unfold dispSeqG; simp only [show ¬ i ≤ 1 by omega, ↓reduceIte]
        refine le_trans ?_ (Nat.le_ceil _)
        have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [le_div_iff₀ hDg_pos]
        calc (n : ℝ) ^ (1 / 16 : ℝ) * S.D_g n
            ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 8 : ℝ) := hsq
          _ ≤ Bi := hBi_ge
      have hgi_ge1 : 1 ≤ dispSeqG S.D_g n i := by
        have : (1 : ℝ) ≤ (dispSeqG S.D_g n i : ℝ) :=
          (by linarith [(le_max_left _ _).trans hn16] : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)).trans
            hgi_ge_n16
        exact_mod_cast this
      have hfi_ge_Δ : Δ ≤ dispSeqF S.D_f n i := by
        exact_mod_cast hΔ_le_pow8.trans (hf8 i (by omega))
      have hAi_div_ge1 : (1 : ℝ) ≤ Ai / S.D_f n := by
        have hAi_ge : Bi ≤ Ai := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
          have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (i + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 by norm_num) (by positivity) hpow
          linarith
        have hDf16 : S.D_f n ≤ (n : ℝ) ^ (1 / 16 : ℝ) := hDfDg.trans hDg16
        have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [le_div_iff₀ hDf_pos]
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by linarith [(le_max_left _ _).trans hn16]
        calc 1 * S.D_f n ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 8 : ℝ) := hsq
          _ ≤ Ai := hBi_ge.trans hAi_ge
      have hfi_le : (dispSeqF S.D_f n i : ℝ) ≤ 2 * (Ai / S.D_f n) := by
        unfold dispSeqF; simp only [show ¬ i ≤ 1 by omega, ↓reduceIte]
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Ai / S.D_f n by linarith)
        linarith
      have h4fi : 4 * dispSeqF S.D_f n i ≤ Δ * n := by
        have hAi_le_n : Ai ≤ (n : ℝ) := by
          dsimp only [Ai]
          calc (n : ℝ) ^ (1 - 7 / (2 : ℝ) ^ (i + 2))
              ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
                  (sub_le_self 1 (by positivity))
            _ = (n : ℝ) := Real.rpow_one _
        have h1 : (4 * (dispSeqF S.D_f n i : ℝ)) ≤ (Δ * n : ℝ) := by
          have hΔ3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have h2 : (dispSeqF S.D_f n i : ℝ) ≤ (n : ℝ) / 4 := by
            calc (dispSeqF S.D_f n i : ℝ) ≤ 2 * (Ai / S.D_f n) := hfi_le
              _ ≤ 2 * ((n : ℝ) / 8) := by gcongr
              _ = (n : ℝ) / 4 := by ring
          nlinarith
        exact_mod_cast h1
      have htail := prob_dispCount_ge_le_exp (by omega : 1 ≤ Δ) v w hgi_ge1 hfi_ge_Δ h4fi heven
      refine htail.trans ?_
      have hgi_ge_Bi : Bi / S.D_g n ≤ (dispSeqG S.D_g n i : ℝ) := by
        unfold dispSeqG; simp only [show ¬ i ≤ 1 by omega, ↓reduceIte]; exact Nat.le_ceil _
      have hbase_le : 2 * Real.exp 1 * (dispSeqF S.D_f n i : ℝ) ^ 2 /
          ((dispSeqG S.D_g n i : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
        have hBi_pos : 0 < Bi := by positivity
        calc 2 * Real.exp 1 * (dispSeqF S.D_f n i : ℝ) ^ 2 /
              ((dispSeqG S.D_g n i : ℝ) * (n : ℝ))
            ≤ 2 * Real.exp 1 * (2 * (Ai / S.D_f n)) ^ 2 / ((Bi / S.D_g n) * (n : ℝ)) := by
              gcongr
          _ = 8 * Real.exp 1 * (S.D_g n / (S.D_f n) ^ 2) * (Ai ^ 2 / (Bi * (n : ℝ))) := by
              field_simp [hDf_pos.ne', hDg_pos.ne', hBi_pos.ne', hn_pos.ne']; ring
          _ = 8 * Real.exp 1 * (S.D_g n / (S.D_f n) ^ 2) := by
              rw [hAi_sq, div_self (by positivity), mul_one]
          _ ≤ 1 / 2 := hrat
      calc (2 * Real.exp 1 * (dispSeqF S.D_f n i : ℝ) ^ 2 /
              ((dispSeqG S.D_g n i : ℝ) * (n : ℝ))) ^ dispSeqG S.D_g n i
          ≤ (1 / 2 : ℝ) ^ dispSeqG S.D_g n i := by gcongr
        _ = (1 / 2 : ℝ) ^ (dispSeqG S.D_g n i : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hgi_ge_n16
    calc ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
            {C | ∃ i ∈ Finset.Icc 1 (dispLevelsM n),
              dispSeqG S.D_g n i ≤ dispEdgeCount C v w (dispSeqL Δ S.D_f n i)}).toReal
        ≤ ∑ i ∈ Finset.Icc 1 (dispLevelsM n),
            ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
              {C | dispSeqG S.D_g n i ≤
                (exploreState C v w (dispSeqF S.D_f n i)).dispCount}).toReal := hunion
      _ = ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
            {C | dispSeqG S.D_g n 1 ≤ (exploreState C v w (dispSeqF S.D_f n 1)).dispCount}).toReal +
          ∑ i ∈ Finset.Icc 2 (dispLevelsM n),
            ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
              {C | dispSeqG S.D_g n i ≤
                (exploreState C v w (dispSeqF S.D_f n i)).dispCount}).toReal := by
          rw [hsplit, Finset.sum_insert h1_not_mem]
      _ ≤ (ε / 2) / (n : ℝ) ^ 2 +
          ∑ _i ∈ Finset.Icc 2 (dispLevelsM n), (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) :=
          add_le_add hterm1 (Finset.sum_le_sum hterm_ge2)
      _ ≤ (ε / 2) / (n : ℝ) ^ 2 +
          (dispLevelsM n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) ^ (1 / 16 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 2 (dispLevelsM n)).card ≤ dispLevelsM n := by
            rw [Nat.card_Icc]; omega
          gcongr
      _ ≤ (ε / 2) / (n : ℝ) ^ 2 + (ε / 2) / (n : ℝ) ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          exact h2_b
      _ = ε / (n : ℝ) ^ 2 := by ring

/-- **Lemma 6 (`\label{lem:dispensable}`, `main.tex:491-500`)**: standard paper sequences. -/
theorem lemma_dispensable {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (∀ᶠ n : ℕ in atTop,
      2 ≤ dispLevelsM n ∧ 1 ≤ dispSeqL Δ paperDf n 1 ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ dispLevelsM n →
        dispSeqG paperDg n i ≤ dispSeqG paperDg n j ∧
        dispSeqF paperDf n i ≤ dispSeqF paperDf n j ∧
        dispSeqL Δ paperDf n i ≤ dispSeqL Δ paperDf n j)) ∧
    (∀ n, dispSeqG paperDg n 1 = 3) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 2 (dispLevelsM n),
      (dispSeqG paperDg n i : ℝ) ≤
        ε * (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ paperDf n (i - 1))) / (dispLevelsM n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / log2 (n : ℝ))⌉₊ + 2 ≤
        dispSeqL Δ paperDf n (dispLevelsM n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | ∃ i ∈ Finset.Icc 1 (dispLevelsM n),
            dispSeqG paperDg n i ≤ dispEdgeCount C v w (dispSeqL Δ paperDf n i)}).toReal ≤
          ε / (n : ℝ) ^ 2) :=
  lemma_dispensable_param hΔ paperDispSpec

/-- **Remark 1 (`\label{remark:extra-work}`, `main.tex:678-685`)**: sharpened sequences achieving
`L_M ≥ ⌈log_{Δ-1}(3 n / (log2 (log2 n))^(2 + ε))⌉ + 2` for any `ε > 0`. -/
theorem lemma_dispensable_remark {Δ : ℕ} (hΔ : 3 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop,
      2 ≤ dispLevelsM n ∧ 1 ≤ dispSeqL Δ (remarkDf ε) n 1 ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ dispLevelsM n →
        dispSeqG (remarkDg ε) n i ≤ dispSeqG (remarkDg ε) n j ∧
        dispSeqF (remarkDf ε) n i ≤ dispSeqF (remarkDf ε) n j ∧
        dispSeqL Δ (remarkDf ε) n i ≤ dispSeqL Δ (remarkDf ε) n j)) ∧
    (∀ n, dispSeqG (remarkDg ε) n 1 = 3) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 2 (dispLevelsM n),
      (dispSeqG (remarkDg ε) n i : ℝ) ≤
        δ * (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ (remarkDf ε) n (i - 1))) / (dispLevelsM n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      ⌈Real.logb ((Δ - 1 : ℕ) : ℝ)
          ((3 : ℝ) * (n : ℝ) / (log2 (log2 (n : ℝ))) ^ (2 + ε))⌉₊ + 2 ≤
        dispSeqL Δ (remarkDf ε) n (dispLevelsM n)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | ∃ i ∈ Finset.Icc 1 (dispLevelsM n),
            dispSeqG (remarkDg ε) n i ≤
              dispEdgeCount C v w (dispSeqL Δ (remarkDf ε) n i)}).toReal ≤
          δ / (n : ℝ) ^ 2) :=
  lemma_dispensable_param hΔ (remarkDispSpec hε)

end DispensableLemma

end Papers.arxiv_2112_04549
