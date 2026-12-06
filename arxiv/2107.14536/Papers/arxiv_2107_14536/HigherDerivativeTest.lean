module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2107_14536.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Van der Corput's Higher-Derivative Exponential Sum Bound

This module formalizes the $(q + 2)$-th derivative exponential sum test on dyadic intervals
$(X, 2X]$ for Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika*
(2021), `arXiv:2107.14536v1`.

## Main declarations

- `Papers.arxiv_2107_14536.exists_higher_deriv_stdExp_bound_within`: $(q + 2)$-th derivative
  bound formulated with `iteratedDerivWithin r f (Set.Ioc X (2 * X))` and per-order constants.
- `Papers.arxiv_2107_14536.exists_higher_deriv_stdExp_bound`: $(q + 2)$-th derivative bound
  formulated with `iteratedDeriv r f` and per-order constants $c_1(r), c_2(r)$.
- `Papers.arxiv_2107_14536.exists_higher_deriv_stdExp_bound_uniform`: scalar-constant
  specialization with $0 < c_1 \le c_2$.

## Source correspondence

- `main.tex` (`\label{lemma2.4.1}`, `\label{eq2.4.2}`):
  `exists_higher_deriv_stdExp_bound_within`, `exists_higher_deriv_stdExp_bound`,
  `exists_higher_deriv_stdExp_bound_uniform`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open scoped BigOperators

/-! ### Calculus and mean-value helpers on open intervals -/

private lemma pos_of_continuousOn_Ioo_of_pos_at {a b x₀ : ℝ} {g : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hg0 : 0 < g x₀) (hg : ContinuousOn g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0) : ∀ x ∈ Set.Ioo a b, 0 < g x := fun x hx ↦ by
  by_contra! hle0
  have hlt0 : g x < 0 := lt_of_le_of_ne hle0 (hne x hx)
  rcases le_total x x₀ with hle | hle
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
      (hg.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hg0.le⟩
    exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
      (hg.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hg0.le⟩
    exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hg : ContinuousOn g (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |g x| ∧ |g x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ g x ∧ g x ≤ U) ∨ (∀ x ∈ Set.Ioo a b, -U ≤ g x ∧ g x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  have hx₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hgt := pos_of_continuousOn_Ioo_of_pos_at (g := fun t ↦ -g t) hx₀ (by linarith)
      hg.neg (fun y hy hz ↦ hne y hy (neg_eq_zero.mp hz)) x hx
    have hb := hbd x hx; rw [abs_of_neg (by linarith)] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hb := hbd x hx
    rwa [abs_of_pos (pos_of_continuousOn_Ioo_of_pos_at hx₀ hpos hg hne x hx)] at hb

private lemma continuousOn_iteratedDeriv_Ioo {a b : ℝ} {k r : ℕ} {f : ℝ → ℝ}
    (hr : r ≤ k) (hcd : ContDiffOn ℝ (k : ℕ) f (Set.Ioo a b)) :
    ContinuousOn (iteratedDeriv r f) (Set.Ioo a b) :=
  (hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hr) isOpen_Ioo.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

private lemma exists_iteratedDeriv_succ_eq_diff {a b x δ : ℝ} {k r : ℕ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hr : r < k) (hcd : ContDiffOn ℝ (k : ℕ) f (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a (b - δ)) :
    ∃ ξ ∈ Set.Ioo a b,
      iteratedDeriv r f (x + δ) - iteratedDeriv r f x = δ * iteratedDeriv (r + 1) f ξ := by
  have hsub : Set.Icc x (x + δ) ⊆ Set.Ioo a b := fun y hy ↦
    ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 (by linarith [hx.2])⟩
  have hdiff : DifferentiableOn ℝ (iteratedDeriv r f) (Set.Ioo a b) :=
    (hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast hr) isOpen_Ioo.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv r f) (by linarith : x < x + δ)
    ((continuousOn_iteratedDeriv_Ioo hr.le hcd).mono hsub)
    (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub))
  rw [← iteratedDeriv_succ, show x + δ - x = δ by ring, eq_div_iff hδ.ne'] at hslope
  exact ⟨ξ, hsub ⟨hξ.1.le, hξ.2.le⟩, by linarith⟩

private lemma contDiffOn_shift_sub_Ioo {a b δ : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hcd : ContDiffOn ℝ (k : ℕ) f (Set.Ioo a b)) :
    ContDiffOn ℝ (k : ℕ) (fun t ↦ f (t + δ) - f t) (Set.Ioo a (b - δ)) :=
  (hcd.comp (contDiff_fun_id.add contDiff_const).contDiffOn
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub
    (hcd.mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩)

private lemma iteratedDeriv_shift_sub {a b δ : ℝ} {k r : ℕ} {f : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hr : r ≤ k) (hcd : ContDiffOn ℝ (k : ℕ) f (Set.Ioo a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a (b - δ)) :
    iteratedDeriv r (fun t ↦ f (t + δ) - f t) x =
      iteratedDeriv r f (x + δ) - iteratedDeriv r f x := by
  have hf0 : ContDiffAt ℝ r f x :=
    (hcd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx.1, by linarith [hx.2]⟩)).of_le (by exact_mod_cast hr)
  have hf1 : ContDiffAt ℝ r (fun t ↦ f (t + δ)) x :=
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], by linarith [hx.2]⟩)).of_le
      (by exact_mod_cast hr)).comp x (contDiffAt_id.add contDiffAt_const)
  rw [iteratedDeriv_fun_sub hf1 hf0, iteratedDeriv_comp_add_const]

private lemma exists_second_diff_eq_iteratedDeriv_two {a b : ℝ} {M N m : ℕ} {f : ℝ → ℝ}
    (hsub : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Ioo a b) (hm : m ∈ Finset.Ico M (N - 1))
    (hcd : ContDiffOn ℝ (2 : ℕ) f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      (f ((m + 2 : ℕ) : ℝ) - f ((m + 1 : ℕ) : ℝ)) -
        (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) = iteratedDeriv 2 f c := by
  rw [Finset.mem_Ico] at hm
  have hm_mem : (m : ℝ) ∈ Set.Ioo a b :=
    hsub ⟨by exact_mod_cast hm.1, by exact_mod_cast (show m ≤ N by omega)⟩
  have hm2_mem : ((m + 2 : ℕ) : ℝ) ∈ Set.Ioo a b :=
    hsub ⟨by exact_mod_cast (show M ≤ m + 2 by omega), by exact_mod_cast (show m + 2 ≤ N by omega)⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := exists_iteratedDeriv_succ_eq_diff (a := a) (b := b - 1)
    (f := fun t ↦ f (t + 1) - f t) (k := 2) (r := 0) one_pos (by decide)
    (contDiffOn_shift_sub_Ioo zero_le_one hcd)
    ⟨hm_mem.1, by push_cast at hm2_mem; linarith [hm2_mem.2]⟩
  rw [iteratedDeriv_zero, one_mul, iteratedDeriv_shift_sub zero_le_one (by decide) hcd hξ₁] at h1
  obtain ⟨c, hc, h2⟩ := exists_iteratedDeriv_succ_eq_diff (k := 2) (r := 1) one_pos (by decide)
    hcd hξ₁
  refine ⟨c, hc, ?_⟩
  rw [one_mul] at h2
  rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 by push_cast; ring]
  linarith

/-! ### Base case ($q = 0$): second-derivative bound under $C^2$ regularity -/

private lemma norm_sum_fiber_second_deriv {M N : ℕ} {φ : ℕ → ℝ} {lam2 θ : ℝ} (k : ℤ)
    (hlam2 : 0 < lam2) (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2) (hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2)
    (hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2)
    (hmono_lo : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → (φ (n₁ + 1) - φ n₁) + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ φ (n₂ + 1) - φ n₂) :
    ‖∑ n ∈ (Finset.Ico (M + 1) N).filter (fun n ↦ ⌊(φ (n + 1) - φ n) + θ⌋ = k),
        CircleMethod.stdExp (φ n)‖ ≤ 9 / Real.sqrt lam2 := by
  set Δ : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n
  set S : Finset ℕ := Finset.Ico (M + 1) N
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  have hmono_Δ : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    linarith [hmono_lo n₁ hn₁ n₂ hn₂ hle, show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 by positivity]
  set Fk := S.filter fun n ↦ ⌊Δ n + θ⌋ = k
  set Bk := Fk.filter fun n ↦ Δ n ≤ (k : ℝ) + θ
  set Gk := Fk.filter fun n ↦ ¬ Δ n ≤ (k : ℝ) + θ
  have hsplit : ∑ n ∈ Fk, CircleMethod.stdExp (φ n) =
      (∑ n ∈ Bk, CircleMethod.stdExp (φ n)) + ∑ n ∈ Gk, CircleMethod.stdExp (φ n) :=
    (Finset.sum_filter_add_sum_filter_not Fk (fun n ↦ Δ n ≤ (k : ℝ) + θ) _).symm
  have hB_norm : ‖∑ n ∈ Bk, CircleMethod.stdExp (φ n)‖ ≤ 1 / Real.sqrt lam2 + 1 := by
    have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
      rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
        2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2
        by rw [Real.mul_self_sqrt hlam2.le]]
      exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
    have hcard : (Bk.card : ℝ) ≤ 2 * θ / lam2 + 1 := by
      by_cases hne : Bk.Nonempty
      · let u := Bk.min' hne; let v := Bk.max' hne
        have hu := Finset.mem_filter.mp (Finset.min'_mem Bk hne)
        have hv := Finset.mem_filter.mp (Finset.max'_mem Bk hne)
        have huF := Finset.mem_filter.mp hu.1; have hvF := Finset.mem_filter.mp hv.1
        have huv : u ≤ v := Finset.min'_le _ _ (Finset.max'_mem Bk hne)
        have hsub_uv : Bk ⊆ Finset.Icc u v := fun n hn ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
        have hcv : (Bk.card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
          have h1 := (Finset.card_le_card hsub_uv).trans (by rw [Nat.card_Icc])
          exact_mod_cast h1.trans_eq (by omega)
        have hu_lo : (k : ℝ) ≤ Δ u + θ := by rw [← huF.2]; exact Int.floor_le _
        have hvu : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
          (le_div_iff₀ hlam2).mpr (by linarith [hv.2, hmono_lo u huF.1 v hvF.1 huv])
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    exact ((norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])).trans
      (hcard.trans (by linarith))
  have hG_norm : ‖∑ n ∈ Gk, CircleMethod.stdExp (φ n)‖ ≤ 5 + 2 / Real.sqrt lam2 := by
    by_cases hne : Gk.Nonempty
    · let u₀ := Gk.min' hne; let v := Gk.max' hne
      have hu₀ := Finset.mem_filter.mp (Finset.min'_mem Gk hne)
      have hv := Finset.mem_filter.mp (Finset.max'_mem Gk hne)
      have hu₀F := Finset.mem_filter.mp hu₀.1; have hvF := Finset.mem_filter.mp hv.1
      have hu₀_S := Finset.mem_Ico.mp hu₀F.1; have hv_S := Finset.mem_Ico.mp hvF.1
      have hu₀_lo : (k : ℝ) + θ < Δ u₀ := not_le.mp hu₀.2
      have hv_hi : Δ v + θ < (k : ℝ) + 1 := by rw [← hvF.2]; exact Int.lt_floor_add_one _
      have hG_eq : Gk = Finset.Ioc (u₀ - 1) v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le Gk n hn; omega, Finset.le_max' Gk n hn⟩, fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_S : n ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hn_lo : (k : ℝ) + θ < Δ n :=
          lt_of_lt_of_le hu₀_lo (hmono_Δ u₀ hu₀F.1 n hn_S (by omega))
        have hn_hi : Δ n + θ < (k : ℝ) + 1 :=
          lt_of_le_of_lt (by linarith [hmono_Δ n hn_S v hvF.1 hn.2]) hv_hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hn_S, Int.floor_eq_iff.mpr ⟨by linarith, hn_hi⟩⟩, not_le.mpr hn_lo⟩
      rw [hG_eq]
      refine (CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl fun n₁ hn₁ n₂ hn₂ hle ↦ ?_)).trans (by linarith)
      · have hn_Gk : n ∈ Gk := by rw [hG_eq, Finset.mem_Ioc]; rw [Finset.mem_Ico] at hn; omega
        have hn' := Finset.mem_filter.mp hn_Gk
        have hhi : Δ n + θ < (k : ℝ) + 1 := by
          rw [← (Finset.mem_filter.mp hn'.1).2]; exact Int.lt_floor_add_one _
        exact ⟨(not_le.mp hn'.2).le, by linarith⟩
      · rw [Finset.mem_Ico] at hn₁ hn₂
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  have h6 : 6 ≤ 6 * (1 / Real.sqrt lam2) := le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
  rw [hsplit]
  linarith [norm_add_le (∑ n ∈ Bk, CircleMethod.stdExp (φ n)) (∑ n ∈ Gk, CircleMethod.stdExp (φ n)),
    show 1 / Real.sqrt lam2 + 2 / Real.sqrt lam2 + 6 * (1 / Real.sqrt lam2) =
      9 / Real.sqrt lam2 by ring]

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1),
      lam2 ≤ (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n))
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1),
      (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n) ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  set Δ : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_half : θ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam2 by positivity]
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro _ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂; obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo : lam2 ≤ Δ (n₁ + r + 1) - Δ (n₁ + r) := hstep_lo (n₁ + r) hmem
      have hhi : Δ (n₁ + r + 1) - Δ (n₁ + r) ≤ U2 := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa only [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr <|
    lt_of_mul_lt_mul_right (a0 := hsqrt_pos.le)
      (by rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt) |>.le
  set S : Finset ℕ := Finset.Ico (M + 1) N
  set κ : ℕ → ℤ := fun n ↦ ⌊Δ n + θ⌋
  set Ks : Finset ℤ := Finset.Icc (κ (M + 1)) (κ (N - 1))
  have hM_S : M + 1 ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hN_S : N - 1 ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmono_Δ : ∀ n₁ ∈ S, ∀ n₂ ∈ S, n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    linarith [(hmono_pair n₁ hn₁ n₂ hn₂ hle).1,
      show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 by positivity]
  have hmaps : ∀ n ∈ S, κ n ∈ Ks := fun n hn ↦ by
    have hn' := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by linarith [hmono_Δ (M + 1) hM_S n hn hn'.1]),
      Int.floor_mono (by linarith [hmono_Δ n hn (N - 1) hN_S (by omega)])⟩
  have hfiber : ∀ k ∈ Ks,
      ‖∑ n ∈ S.filter (fun n ↦ κ n = k), CircleMethod.stdExp (φ n)‖ ≤ 9 / Real.sqrt lam2 :=
    fun k _ ↦ norm_sum_fiber_second_deriv k hlam2 hθ_pos hθ_half hθ_le_sqrt hinv_θ_le
      hone_le_inv_sqrt fun n₁ hn₁ n₂ hn₂ hle ↦ (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hk_le : κ (M + 1) ≤ κ (N - 1) := (Finset.mem_Icc.mp (hmaps (M + 1) hM_S)).2
    have hcard_eq : (Ks.card : ℝ) = ((κ (N - 1) - κ (M + 1) : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc]
      have hc : (((κ (N - 1) + 1 - κ (M + 1)).toNat : ℕ) : ℝ) =
          ((κ (N - 1) + 1 - κ (M + 1) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hc]; push_cast; ring
    have hspan := (hmono_pair (M + 1) hM_S (N - 1) hN_S (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    rw [hcard_eq]; push_cast
    nlinarith [Int.floor_le (Δ (N - 1) + θ), Int.sub_one_lt_floor (Δ (M + 1) + θ),
      lt_of_lt_of_le hlam2 hlam2_le_U2]
  rw [show Finset.Ioc M N = insert N S by
    ext n; simp only [S, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp [S]), ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_Ks : ‖∑ k ∈ Ks, ∑ n ∈ S.filter (fun n ↦ κ n = k), CircleMethod.stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (9 / Real.sqrt lam2) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hfiber)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have htri := (norm_add_le (CircleMethod.stdExp (φ N))
    (∑ k ∈ Ks, ∑ n ∈ S.filter (fun n ↦ κ n = k), CircleMethod.stdExp (φ n))).trans_eq
      (by rw [CircleMethod.norm_stdExp])
  have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
  have h19 : 1 / Real.sqrt lam2 + 18 / Real.sqrt lam2 ≤ 28 / Real.sqrt lam2 := by
    rw [show 1 / Real.sqrt lam2 + 18 / Real.sqrt lam2 = 19 / Real.sqrt lam2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
  linarith [hone_le_inv_sqrt, h19,
    show (((N - M : ℕ) : ℝ) * U2 + 2) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 18 / Real.sqrt lam2 by ring]

private lemma norm_sum_stdExp_le_first_deriv_pos_d2 {a b : ℝ} {M N : ℕ} {g : ℝ → ℝ}
    {lam1 U1 : ℝ} (hMN : M + 2 < N) (hsub : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Ioo a b)
    (hlam1 : 0 < lam1) (hU1_le : U1 ≤ 1 / 4) (hcd : ContDiffOn ℝ (2 : ℕ) g (Set.Ioo a b))
    (hd1 : ∀ x ∈ Set.Ioo a b, lam1 ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ U1)
    (hd2 : ∀ x ∈ Set.Ioo a b, 0 ≤ iteratedDeriv 2 g x) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + 1 / lam1 := by
  have hM_mem : (M : ℝ) ∈ Set.Ioo a b := hsub ⟨le_rfl, by exact_mod_cast (show M ≤ N by omega)⟩
  have hlam1_half : lam1 ≤ 1 / 2 := by linarith [(hd1 M hM_mem).1, (hd1 M hM_mem).2]
  have hd1_sign := const_sign_of_continuousOn_Ioo (lt_trans hM_mem.1 hM_mem.2) hlam1
    (continuousOn_iteratedDeriv_Ioo (by decide) hcd) hd1
  have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) := by
    have hstep : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
        g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) := by
      intro d; induction d with
      | zero => intro _ _ _; simp
      | succ r ih =>
        intro n₁ hn₁ hn₂
        obtain ⟨c, hc, hceq⟩ := exists_second_diff_eq_iteratedDeriv_two hsub
          (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
        have ih' := ih n₁ hn₁ (by omega)
        rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega, show n₁ + (r + 1) = n₁ + r + 1 by omega]
        linarith [hd2 c hc]
    intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hstep d n₁ hn₁.1 hn₂.2
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Ioo a b, g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = iteratedDeriv 1 g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hn_mem : (n : ℝ) ∈ Set.Ioo a b :=
      hsub ⟨by exact_mod_cast (show M ≤ n by omega), by exact_mod_cast (show n ≤ N by omega)⟩
    have hn1_mem : ((n + 1 : ℕ) : ℝ) ∈ Set.Ioo a b :=
      hsub ⟨by exact_mod_cast (show M ≤ n + 1 by omega), by exact_mod_cast hn.2⟩
    obtain ⟨ξ, hξ, hs⟩ := exists_iteratedDeriv_succ_eq_diff (k := 2) (r := 0) one_pos (by decide)
      hcd ⟨hn_mem.1, by push_cast at hn1_mem; linarith [hn1_mem.2]⟩
    rw [iteratedDeriv_zero, one_mul, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hs
    exact ⟨ξ, hξ, hs⟩
  rcases hd1_sign with hd1_pos | hd1_neg
  · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam1 hlam1_half
      (fun n hn ↦ ?_) (Or.inl hmono_Δ)
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
    rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
  · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam1 hlam1_half
      (fun n hn ↦ ?_) (Or.inl hmono_Δ)
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
    rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩

private lemma base_case_pos_d2 {c₁ c₂ X F a b : ℝ} {g : ℝ → ℝ} {M M₂ : ℕ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hX : 1 ≤ X) (hF : 0 < F) (hMN : M + 2 < M₂)
    (hba : b - a ≤ X) (hsub : Set.Icc (M : ℝ) (M₂ : ℝ) ⊆ Set.Ioo a b)
    (hcd : ContDiffOn ℝ (2 : ℕ) g (Set.Ioo a b))
    (hd1 : ∀ x ∈ Set.Ioo a b,
      c₁ * (F / X) ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂ * (F / X))
    (hd2 : ∀ x ∈ Set.Ioo a b,
      c₁ * (F / X ^ 2) ≤ iteratedDeriv 2 g x ∧ iteratedDeriv 2 g x ≤ c₂ * (F / X ^ 2)) :
    ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (g n)‖ ≤
      (130 * c₂ / Real.sqrt c₁) * Real.sqrt F + (1 / c₁) * (F⁻¹ * X) + 1 := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hX_pos : 0 < X := by linarith
  set lam2 : ℝ := c₁ * (F / X ^ 2); set U2 : ℝ := c₂ * (F / X ^ 2)
  have hlam2_pos : 0 < lam2 := by positivity
  by_cases hsmall : c₂ * (F / X) ≤ 1 / 4
  · have hkl := norm_sum_stdExp_le_first_deriv_pos_d2 hMN hsub (by positivity) hsmall hcd hd1
      fun x hx ↦ hlam2_pos.le.trans (hd2 x hx).1
    rw [show 1 / (c₁ * (F / X)) = (1 / c₁) * (F⁻¹ * X) by field_simp [hc₁.ne', hF.ne', hX_pos.ne']]
      at hkl
    linarith [show 0 ≤ (130 * c₂ / Real.sqrt c₁) * Real.sqrt F by positivity]
  push Not at hsmall
  have hM_mem : (M : ℝ) ∈ Set.Ioo a b := hsub ⟨le_rfl, by exact_mod_cast (show M ≤ M₂ by omega)⟩
  have hM₂_mem : (M₂ : ℝ) ∈ Set.Ioo a b := hsub ⟨by exact_mod_cast (show M ≤ M₂ by omega), le_rfl⟩
  have hlen_le : ((M₂ - M : ℕ) : ℝ) ≤ 2 * X := by
    rw [Nat.cast_sub (by omega : M ≤ M₂)]; linarith [hM_mem.1, hM₂_mem.2]
  have hsqrt_lam2 : Real.sqrt lam2 = Real.sqrt c₁ * Real.sqrt F / X := by
    dsimp [lam2]; rw [Real.sqrt_mul hc₁.le, Real.sqrt_div hF.le, Real.sqrt_sq hX_pos.le,
      mul_div_assoc]
  have hU_div : U2 / Real.sqrt lam2 = (c₂ / Real.sqrt c₁) * Real.sqrt F / X := by
    dsimp [U2]; rw [hsqrt_lam2]
    have hFs : F / Real.sqrt F = Real.sqrt F :=
      (div_eq_iff (Real.sqrt_pos.mpr hF).ne').mpr (Real.mul_self_sqrt hF.le).symm
    calc c₂ * (F / X ^ 2) / (Real.sqrt c₁ * Real.sqrt F / X)
        = (c₂ / Real.sqrt c₁) * (F / Real.sqrt F) / X := by
          field_simp [hX_pos.ne', (Real.sqrt_pos.mpr hc₁).ne', (Real.sqrt_pos.mpr hF).ne']
      _ = (c₂ / Real.sqrt c₁) * Real.sqrt F / X := by rw [hFs]
  by_cases hU2_big : Real.sqrt lam2 ≤ U2
  · have htriv : ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (g n)‖ ≤
        (2 * c₂ / Real.sqrt c₁) * Real.sqrt F := by
      calc ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (g n)‖
          ≤ ((M₂ - M : ℕ) : ℝ) * (U2 / Real.sqrt lam2) :=
            ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc, CircleMethod.norm_stdExp])).trans
              (le_mul_of_one_le_right (Nat.cast_nonneg _)
                ((one_le_div (Real.sqrt_pos.mpr hlam2_pos)).mpr hU2_big))
        _ ≤ (2 * X) * ((c₂ / Real.sqrt c₁) * Real.sqrt F / X) := by
            rw [hU_div]; exact mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ = (2 * c₂ / Real.sqrt c₁) * Real.sqrt F := by field_simp [hX_pos.ne']
    have hc_le : 2 * c₂ / Real.sqrt c₁ ≤ 130 * c₂ / Real.sqrt c₁ :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith [htriv.trans (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg F)),
      show 0 ≤ (1 / c₁) * (F⁻¹ * X) by positivity]
  push Not at hU2_big
  have hm_in : ∀ m ∈ Finset.Ico (M + 1) (M₂ - 1), m ∈ Finset.Ico M (M₂ - 1) := fun m hm ↦
    Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hm).1], (Finset.mem_Ico.mp hm).2⟩
  have hMN_bound := norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n) hMN hlam2_pos hU2_big
    (fun m hm ↦ by
      obtain ⟨c, hc, heq⟩ := exists_second_diff_eq_iteratedDeriv_two hsub (hm_in m hm) hcd
      linarith [(hd2 c hc).1])
    (fun m hm ↦ by
      obtain ⟨c, hc, heq⟩ := exists_second_diff_eq_iteratedDeriv_two hsub (hm_in m hm) hcd
      linarith [(hd2 c hc).2])
  have hterm1 : 9 * ((M₂ - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
      (18 * c₂ / Real.sqrt c₁) * Real.sqrt F := by
    rw [mul_div_assoc, hU_div]
    calc 9 * ((M₂ - M : ℕ) : ℝ) * ((c₂ / Real.sqrt c₁) * Real.sqrt F / X)
        ≤ 9 * (2 * X) * ((c₂ / Real.sqrt c₁) * Real.sqrt F / X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen_le (by norm_num))
            (by positivity)
      _ = (18 * c₂ / Real.sqrt c₁) * Real.sqrt F := by field_simp [hX_pos.ne']; ring
  have hterm2 : 28 / Real.sqrt lam2 ≤ (112 * c₂ / Real.sqrt c₁) * Real.sqrt F := by
    have hFX : X / Real.sqrt F ≤ 4 * c₂ * Real.sqrt F := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hF), mul_assoc, Real.mul_self_sqrt hF.le]
      rw [← mul_div_assoc, lt_div_iff₀ hX_pos] at hsmall; linarith
    rw [hsqrt_lam2, show 28 / (Real.sqrt c₁ * Real.sqrt F / X) =
      (28 / Real.sqrt c₁) * (X / Real.sqrt F) by
      field_simp [hX_pos.ne', (Real.sqrt_pos.mpr hc₁).ne', (Real.sqrt_pos.mpr hF).ne']]
    exact (mul_le_mul_of_nonneg_left hFX (by positivity)).trans_eq (by ring)
  linarith [hMN_bound, hterm1, hterm2, show 0 ≤ (1 / c₁) * (F⁻¹ * X) by positivity,
    show (18 * c₂ / Real.sqrt c₁) * Real.sqrt F + (112 * c₂ / Real.sqrt c₁) * Real.sqrt F =
      (130 * c₂ / Real.sqrt c₁) * Real.sqrt F by ring]

private lemma base_case_second_deriv_Ioo {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (X F a b : ℝ) (f : ℝ → ℝ) (M₁ M₂ : ℕ),
      1 ≤ X → 0 < F → b - a ≤ X →
      Set.Icc ((M₁ + 1 : ℕ) : ℝ) (M₂ : ℝ) ⊆ Set.Ioo a b →
      ContDiffOn ℝ (2 : ℕ) f (Set.Ioo a b) →
      (∀ r ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Set.Ioo a b,
        c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ))) →
      ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f n)‖ ≤
        C₀ * (F ^ (1 / ((2 : ℝ) ^ 2 - 2)) * X ^ (1 - (2 : ℝ) / ((2 : ℝ) ^ 2 - 2)) + F⁻¹ * X) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set C_vdc : ℝ := 130 * c₂ / Real.sqrt c₁
  set C₀ : ℝ := C_vdc + 1 / c₁ + 4
  refine ⟨C₀, by positivity, fun X F a b f M₁ M₂ hX hF hba hsub hcd hderivs ↦ ?_⟩
  rw [show (1 : ℝ) / ((2 : ℝ) ^ 2 - 2) = 1 / 2 by norm_num,
    show (1 : ℝ) - (2 : ℝ) / ((2 : ℝ) ^ 2 - 2) = 0 by norm_num, Real.rpow_zero, mul_one,
    ← Real.sqrt_eq_rpow F]
  have hrhs_ge_one : 1 ≤ Real.sqrt F + F⁻¹ * X := by
    rcases le_or_gt 1 F with hF1 | hF1
    · linarith [Real.one_le_sqrt.mpr hF1, show 0 ≤ F⁻¹ * X by positivity]
    · nlinarith [(one_lt_inv₀ hF).mpr hF1, Real.sqrt_nonneg F]
  set M : ℕ := M₁ + 1
  by_cases hMN : M₂ ≤ M + 2
  · have hcard : ((Finset.Ioc M₁ M₂).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show M₂ - M₁ ≤ 3 by dsimp [M] at hMN; omega)
    have hC₀_ge : 4 ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ C_vdc + 1 / c₁ by positivity]
    exact ((norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])).trans
      (hcard.trans (by nlinarith))
  push Not at hMN
  rw [show Finset.Ioc M₁ M₂ = insert M (Finset.Ioc M M₂) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖CircleMethod.stdExp (f M) + ∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (f n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (f n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [CircleMethod.norm_stdExp])
  have hd1_bd : ∀ x ∈ Set.Ioo a b,
      c₁ * (F / X) ≤ |iteratedDeriv 1 f x| ∧ |iteratedDeriv 1 f x| ≤ c₂ * (F / X) := fun x hx ↦ by
    simpa only [Nat.cast_one, zpow_neg_one, div_eq_mul_inv, mul_assoc] using
      hderivs 1 (by decide) x hx
  have hd2_bd : ∀ x ∈ Set.Ioo a b, c₁ * (F / X ^ 2) ≤ |iteratedDeriv 2 f x| ∧
      |iteratedDeriv 2 f x| ≤ c₂ * (F / X ^ 2) := fun x hx ↦ by
    simpa only [show (-(2 : ℕ) : ℤ) = -2 by decide, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, mul_assoc, div_eq_mul_inv] using
      hderivs 2 (by decide) x hx
  have hM_mem : (M : ℝ) ∈ Set.Ioo a b := hsub ⟨le_rfl, by exact_mod_cast (show M ≤ M₂ by omega)⟩
  have htail : ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (f n)‖ ≤
      C_vdc * Real.sqrt F + (1 / c₁) * (F⁻¹ * X) + 1 := by
    rcases const_sign_of_continuousOn_Ioo (lt_trans hM_mem.1 hM_mem.2) (by positivity)
      (continuousOn_iteratedDeriv_Ioo le_rfl hcd) hd2_bd with hpos | hneg
    · exact base_case_pos_d2 hc₁ hc₁₂ hX hF hMN hba hsub hcd hd1_bd hpos
    · rw [show ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (f n)‖ =
          ‖∑ n ∈ Finset.Ioc M M₂, CircleMethod.stdExp (-f n)‖ by
        rw [← norm_star, star_sum]
        exact congrArg norm (Finset.sum_congr rfl fun n _ ↦ CircleMethod.star_stdExp (f n))]
      exact base_case_pos_d2 (g := fun t ↦ -f t) hc₁ hc₁₂ hX hF hMN hba hsub hcd.neg
        (fun x hx ↦ by rw [iteratedDeriv_fun_neg, abs_neg]; exact hd1_bd x hx) fun x hx ↦ by
          rw [iteratedDeriv_fun_neg]
          exact ⟨by linarith [(hneg x hx).2], by linarith [(hneg x hx).1]⟩
  linarith [show 0 ≤ C_vdc * (F⁻¹ * X) + (1 / c₁) * Real.sqrt F by positivity,
    show C₀ * (Real.sqrt F + F⁻¹ * X) = C_vdc * Real.sqrt F + (1 / c₁) * (F⁻¹ * X) +
      (C_vdc * (F⁻¹ * X) + (1 / c₁) * Real.sqrt F) + 4 * (Real.sqrt F + F⁻¹ * X) by
      dsimp [C₀]; ring]

/-! ### Exponent identities and inductive Weyl--van der Corput step -/

private lemma two_pow_add_two_ge_four (q : ℕ) : (4 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by
  exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 2 ≤ 2 ^ (q + 2))

private lemma main_term_le_succ_of_le_threshold (q : ℕ) {X F : ℝ} (hX : 1 ≤ X) (hF : 0 < F)
    (hF_le : F ≤ X ^ ((q : ℝ) + 1 + 2 / (2 : ℝ) ^ (q + 2))) :
    F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) * X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) ≤
      F ^ (1 / ((2 : ℝ) ^ (q + 3) - 2)) *
        X ^ (1 - ((q + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 3) - 2)) := by
  set Q : ℝ := (2 : ℝ) ^ (q + 2)
  have hQ4 : 4 ≤ Q := two_pow_add_two_ge_four q
  have hQ_pos : 0 < Q := by linarith
  have hQ1_pos : 0 < Q - 1 := by linarith
  have hQ2_pos : 0 < Q - 2 := by linarith
  have h2Q2_pos : 0 < 2 * Q - 2 := by linarith
  have hX_pos : 0 < X := by linarith
  set e : ℝ := Q / ((Q - 2) * (2 * Q - 2))
  have hpow : F ^ e ≤ X ^ ((((q : ℝ) + 1) * Q + 2) / ((Q - 2) * (2 * Q - 2))) :=
    (Real.rpow_le_rpow hF.le hF_le (by dsimp [e]; positivity)).trans_eq <| by
      rw [← Real.rpow_mul hX_pos.le]; congr 1; dsimp [e]
      field_simp [hQ_pos.ne', hQ1_pos.ne', hQ2_pos.ne', h2Q2_pos.ne']
  rw [show (2 : ℝ) ^ (q + 3) = 2 * Q by dsimp [Q]; ring]
  have hF_split : F ^ (1 / (Q - 2)) = F ^ e * F ^ (1 / (2 * Q - 2)) := by
    rw [← Real.rpow_add hF]; congr 1; dsimp [e]
    field_simp [hQ1_pos.ne', hQ2_pos.ne', h2Q2_pos.ne']; ring
  have hX_split : X ^ ((((q : ℝ) + 1) * Q + 2) / ((Q - 2) * (2 * Q - 2))) *
      X ^ (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) = X ^ (1 - ((q + 3 : ℕ) : ℝ) / (2 * Q - 2)) := by
    rw [← Real.rpow_add hX_pos]; congr 1; push_cast
    field_simp [hQ1_pos.ne', hQ2_pos.ne', h2Q2_pos.ne']; ring
  rw [hF_split, mul_comm (F ^ e), mul_assoc, ← hX_split]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)

private lemma self_le_main_term_succ_of_ge_top (q : ℕ) {X F : ℝ} (hX : 1 ≤ X)
    (hF_ge : X ^ ((q + 3 : ℕ) : ℝ) ≤ F) :
    X ≤ F ^ (1 / ((2 : ℝ) ^ (q + 3) - 2)) *
      X ^ (1 - ((q + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 3) - 2)) := by
  set D : ℝ := (2 : ℝ) ^ (q + 3) - 2
  have hD_pos : 0 < D := by dsimp [D]; linarith [two_pow_add_two_ge_four (q + 1)]
  have hX_pos : 0 < X := by linarith
  have h1 : X ^ (((q + 3 : ℕ) : ℝ) / D) ≤ F ^ (1 / D) := by
    rw [show ((q + 3 : ℕ) : ℝ) / D = ((q + 3 : ℕ) : ℝ) * (1 / D) by ring, Real.rpow_mul hX_pos.le]
    exact Real.rpow_le_rpow (by positivity) hF_ge (by positivity)
  calc X = X ^ (((q + 3 : ℕ) : ℝ) / D) * X ^ (1 - ((q + 3 : ℕ) : ℝ) / D) := by
          conv_lhs => rw [← Real.rpow_one X]
          rw [← Real.rpow_add hX_pos]; congr 1; ring
    _ ≤ F ^ (1 / D) * X ^ (1 - ((q + 3 : ℕ) : ℝ) / D) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma vdc_step_rpow_bounds (q : ℕ) {X F : ℝ} (hX : 1 ≤ X) (hF : 0 < F)
    (hF_gt : X ^ ((q : ℝ) + 1 + 2 / (2 : ℝ) ^ (q + 2)) < F)
    (hF_lt : F < X ^ ((q + 3 : ℕ) : ℝ)) :
    let Q : ℝ := (2 : ℝ) ^ (q + 2)
    let H_real : ℝ := X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) / F ^ (1 / (Q - 1))
    let M_main : ℝ := F ^ (1 / (2 * Q - 2)) * X ^ (1 - ((q + 3 : ℕ) : ℝ) / (2 * Q - 2))
    1 < H_real ∧ H_real < X ∧ X ^ 2 / H_real = M_main ^ 2 ∧
      X * (H_real * F / X) ^ (1 / (Q - 2)) * X ^ (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) =
        M_main ^ 2 ∧ X ^ 3 / F ≤ M_main ^ 2 := by
  intro Q H_real M_main
  have hQ4 : 4 ≤ Q := two_pow_add_two_ge_four q
  have hQ_pos : 0 < Q := by linarith
  have hQ1_pos : 0 < Q - 1 := by linarith
  have hQ2_pos : 0 < Q - 2 := by linarith
  have hX_pos : 0 < X := by linarith
  have hFp_pos : 0 < F ^ (1 / (Q - 1)) := Real.rpow_pos_of_pos hF _
  have hM_sq : M_main ^ 2 = F ^ (1 / (Q - 1)) * X ^ (2 - ((q + 3 : ℕ) : ℝ) / (Q - 1)) := by
    dsimp [M_main]; rw [mul_pow, ← Real.rpow_natCast (F ^ _), ← Real.rpow_natCast (X ^ _),
      ← Real.rpow_mul hF.le, ← Real.rpow_mul hX_pos.le]
    have h2Q : 2 * Q - 2 = 2 * (Q - 1) := by ring
    rw [show 1 / (2 * Q - 2) * ((2 : ℕ) : ℝ) = 1 / (Q - 1) by
        push_cast; rw [h2Q]; field_simp [hQ1_pos.ne'],
      show (1 - ((q + 3 : ℕ) : ℝ) / (2 * Q - 2)) * ((2 : ℕ) : ℝ) =
        2 - ((q + 3 : ℕ) : ℝ) / (Q - 1) by push_cast; rw [h2Q]; field_simp [hQ1_pos.ne']]
  have hH_gt1 : 1 < H_real := (one_lt_div hFp_pos).mpr <|
    (Real.rpow_lt_rpow hF.le hF_lt (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hX_pos.le, mul_one_div])
  have hH_ltX : H_real < X := by
    dsimp [H_real]; rw [div_lt_iff₀ hFp_pos]
    have h1 := Real.rpow_lt_rpow (by positivity) hF_gt (show 0 < 1 / (Q - 1) by positivity)
    rw [← Real.rpow_mul hX_pos.le] at h1
    refine (?_ : X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) ≤
      X * X ^ (((q : ℝ) + 1 + 2 / Q) * (1 / (Q - 1)))).trans_lt (mul_lt_mul_of_pos_left h1 hX_pos)
    conv_rhs => lhs; rw [← Real.rpow_one X]
    rw [← Real.rpow_add hX_pos]; refine Real.rpow_le_rpow_of_exponent_le hX ?_
    have hsub_eq : 1 + ((q : ℝ) + 1 + 2 / Q) * (1 / (Q - 1)) - ((q + 3 : ℕ) : ℝ) / (Q - 1) =
        (Q - 2) / Q := by push_cast; field_simp [hQ_pos.ne', hQ1_pos.ne']; ring
    linarith [show 0 ≤ (Q - 2) / Q by positivity]
  have hid1 : X ^ 2 / H_real = M_main ^ 2 := by
    dsimp [H_real]; rw [hM_sq, div_div_eq_mul_div, mul_comm (X ^ 2), mul_div_assoc]; congr 1
    rw [show X ^ (2 : ℕ) = X ^ (2 : ℝ) by norm_num, ← Real.rpow_sub hX_pos]
  have hid2 : X * (H_real * F / X) ^ (1 / (Q - 2)) *
      X ^ (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) = M_main ^ 2 := by
    have hHF : H_real * F / X =
        F ^ ((Q - 2) / (Q - 1)) * X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1) - 1) := by
      dsimp [H_real]
      have hF1 : F / F ^ (1 / (Q - 1)) = F ^ ((Q - 2) / (Q - 1)) := by
        conv_lhs => lhs; rw [← Real.rpow_one F]
        rw [← Real.rpow_sub hF]; congr 1; field_simp [hQ1_pos.ne']; ring
      have hX1 : X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) / X = X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1) - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_sub hX_pos]
      rw [show X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) / F ^ (1 / (Q - 1)) * F / X =
        (F / F ^ (1 / (Q - 1))) * (X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) / X) by ring, hF1, hX1]
    rw [hM_sq, hHF, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hF.le, ← Real.rpow_mul hX_pos.le]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one X]
    rw [mul_left_comm (X ^ (1 : ℝ)), mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
      show (Q - 2) / (Q - 1) * (1 / (Q - 2)) = 1 / (Q - 1) by field_simp [hQ1_pos.ne', hQ2_pos.ne'],
      show 1 + (((q + 3 : ℕ) : ℝ) / (Q - 1) - 1) * (1 / (Q - 2)) +
        (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) = 2 - ((q + 3 : ℕ) : ℝ) / (Q - 1) by
        push_cast; field_simp [hQ1_pos.ne', hQ2_pos.ne']; ring]
  have hid3 : X ^ 3 / F ≤ M_main ^ 2 := by
    have hXF : X ^ (1 + ((q : ℝ) + 2) / Q) ≤ F :=
      (Real.rpow_le_rpow_of_exponent_le hX <| by
        have := div_le_self (Nat.cast_nonneg q) (show (1 : ℝ) ≤ Q by linarith)
        linarith [show 1 + ((q : ℝ) + 2) / Q = 1 + (q : ℝ) / Q + 2 / Q by ring]).trans hF_gt.le
    have hpow := Real.rpow_le_rpow (by positivity) hXF (show 0 ≤ Q / (Q - 1) by positivity)
    rw [← Real.rpow_mul hX_pos.le,
      show (1 + ((q : ℝ) + 2) / Q) * (Q / (Q - 1)) = 1 + ((q + 3 : ℕ) : ℝ) / (Q - 1) by
        push_cast; field_simp [hQ_pos.ne', hQ1_pos.ne']; ring,
      show Q / (Q - 1) = 1 + 1 / (Q - 1) by field_simp [hQ1_pos.ne']; ring,
      Real.rpow_add hF, Real.rpow_one] at hpow
    rw [hM_sq, div_le_iff₀ hF,
      show F ^ (1 / (Q - 1)) * X ^ (2 - ((q + 3 : ℕ) : ℝ) / (Q - 1)) * F =
        (F * F ^ (1 / (Q - 1))) * X ^ (2 - ((q + 3 : ℕ) : ℝ) / (Q - 1)) by ring,
      show X ^ (3 : ℕ) = X ^ (1 + ((q + 3 : ℕ) : ℝ) / (Q - 1)) *
        X ^ (2 - ((q + 3 : ℕ) : ℝ) / (Q - 1)) by
        rw [show X ^ (3 : ℕ) = X ^ (3 : ℝ) by norm_num, ← Real.rpow_add hX_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  exact ⟨hH_gt1, hH_ltX, hid1, hid2, hid3⟩

private lemma shift_deriv_bounds_of_succ {q : ℕ} {c₁ c₂ X F a b : ℝ} {f : ℝ → ℝ} {h : ℕ}
    (hX_pos : 0 < X) (hh_pos : (0 : ℝ) < h) (hcd : ContDiffOn ℝ (q + 3 : ℕ) f (Set.Ioo a b))
    (hderivs : ∀ r ∈ Finset.Icc 1 (q + 3), ∀ x ∈ Set.Ioo a b,
      c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
        |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ))) :
    ∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioo a (b - (h : ℝ)),
      c₁ * ((h : ℝ) * F / X) * X ^ (-(r : ℤ)) ≤
        |iteratedDeriv r (fun t ↦ f (t + (h : ℝ)) - f t) x| ∧
      |iteratedDeriv r (fun t ↦ f (t + (h : ℝ)) - f t) x| ≤
        c₂ * ((h : ℝ) * F / X) * X ^ (-(r : ℤ)) := fun r hr x hx ↦ by
  rw [Finset.mem_Icc] at hr
  obtain ⟨ξ, hξ, hmvt⟩ := exists_iteratedDeriv_succ_eq_diff hh_pos (show r < q + 3 by omega) hcd hx
  have hbd_ξ := hderivs (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ξ hξ
  have hzpow : X ^ (-((r + 1 : ℕ) : ℤ)) = X⁻¹ * X ^ (-(r : ℤ)) := by
    rw [show (-((r + 1 : ℕ) : ℤ) : ℤ) = -1 + -(r : ℤ) by omega,
      zpow_add₀ hX_pos.ne', zpow_neg_one]
  rw [iteratedDeriv_shift_sub hh_pos.le (show r ≤ q + 3 by omega) hcd hx, hmvt, abs_mul,
    abs_of_pos hh_pos]
  exact ⟨by rw [show c₁ * ((h : ℝ) * F / X) * X ^ (-(r : ℤ)) =
      (h : ℝ) * (c₁ * F * X ^ (-((r + 1 : ℕ) : ℤ))) by rw [hzpow, div_eq_mul_inv]; ring]
            exact mul_le_mul_of_nonneg_left hbd_ξ.1 hh_pos.le,
    by rw [show c₂ * ((h : ℝ) * F / X) * X ^ (-(r : ℤ)) =
      (h : ℝ) * (c₂ * F * X ^ (-((r + 1 : ℕ) : ℤ))) by rw [hzpow, div_eq_mul_inv]; ring]
       exact mul_le_mul_of_nonneg_left hbd_ξ.2 hh_pos.le⟩

private lemma vdc_step_mid_regime {q : ℕ} {c₁ c₂ Cq X F a b : ℝ} {f : ℝ → ℝ} {M₁ M₂ : ℕ}
    (hCq_pos : 0 < Cq) (hX : 1 ≤ X) (hF : 0 < F) (hba : b - a ≤ X)
    (hlen_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * X)
    (hsub : Set.Icc ((M₁ + 1 : ℕ) : ℝ) (M₂ : ℝ) ⊆ Set.Ioo a b)
    (hcd : ContDiffOn ℝ (q + 3 : ℕ) f (Set.Ioo a b))
    (hderivs : ∀ r ∈ Finset.Icc 1 (q + 3), ∀ x ∈ Set.Ioo a b,
      c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
        |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ)))
    (hF_low : X ^ ((q : ℝ) + 1 + 2 / (2 : ℝ) ^ (q + 2)) < F)
    (hF_high : F < X ^ ((q + 3 : ℕ) : ℝ))
    (hCq : ∀ (X F a b : ℝ) (f : ℝ → ℝ) (M₁ M₂ : ℕ), 1 ≤ X → 0 < F → b - a ≤ X →
      Set.Icc ((M₁ + 1 : ℕ) : ℝ) (M₂ : ℝ) ⊆ Set.Ioo a b →
      ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioo a b) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioo a b,
        c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ))) →
      ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f n)‖ ≤
        Cq * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
          X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) + F⁻¹ * X)) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f m)‖ ≤ Real.sqrt (12 + 12 * Cq) *
      (F ^ (1 / ((2 : ℝ) ^ (q + 3) - 2)) *
        X ^ (1 - ((q + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 3) - 2))) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set Q : ℝ := (2 : ℝ) ^ (q + 2)
  set M_main : ℝ :=
    F ^ (1 / ((2 : ℝ) ^ (q + 3) - 2)) * X ^ (1 - ((q + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 3) - 2))
  have hvdc_alg := vdc_step_rpow_bounds q hX hF hF_low hF_high
  dsimp only at hvdc_alg
  rw [← show (2 : ℝ) ^ (q + 3) = 2 * Q by dsimp [Q]; ring] at hvdc_alg
  rcases hvdc_alg with ⟨hH_gt1, hH_ltX, hid1, hid2, hid3⟩
  set H_real : ℝ := X ^ (((q + 3 : ℕ) : ℝ) / (Q - 1)) / F ^ (1 / (Q - 1))
  have hH_pos_r : 0 < H_real := lt_trans zero_lt_one hH_gt1
  set H : ℕ := ⌊H_real⌋₊
  have hH1 : 1 ≤ H := (Nat.le_floor_iff hH_pos_r.le).mpr (by exact_mod_cast hH_gt1.le)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hH_le : (H : ℝ) ≤ H_real := Nat.floor_le hH_pos_r.le
  have hH_gt_half : H_real < 2 * (H : ℝ) := by
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hfl := Nat.lt_floor_add_one H_real
    linarith only [h1, hfl]
  have hwvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M₁) (M₂ := M₂) (ξ := fun m ↦ CircleMethod.stdExp (f m)) hH1
  have hlenH : ((M₂ - M₁ : ℕ) + H : ℝ) ≤ 3 * X := by linarith only [hlen_le, hH_le, hH_ltX]
  have hdiag : (((M₂ - M₁ : ℕ) + H : ℝ) / H) *
      ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (f m)‖ ^ 2 ≤ 12 * M_main ^ 2 := by
    rw [show (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (f m)‖ ^ 2) =
        ((M₂ - M₁ : ℕ) : ℝ) by simp [CircleMethod.norm_stdExp, Nat.card_Ioc]]
    calc (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ((M₂ - M₁ : ℕ) : ℝ)
        ≤ (3 * X / H) * (2 * X) := mul_le_mul
          (div_le_div_of_nonneg_right hlenH hH_pos.le) hlen_le (Nat.cast_nonneg _) (by positivity)
      _ ≤ 6 * (2 * (X ^ 2 / H_real)) := by
          rw [show (3 * X / H) * (2 * X) = 6 * (X ^ 2 / H) by ring]; gcongr
          rw [div_le_iff₀ hH_pos, show 2 * (X ^ 2 / H_real) * H = X ^ 2 * (2 * H / H_real) by ring]
          exact le_mul_of_one_le_right (sq_nonneg X) ((one_le_div hH_pos_r).mpr hH_gt_half.le)
      _ = 12 * M_main ^ 2 := by rw [hid1]; ring
  set B_h : ℝ := Cq * ((H_real * F / X) ^ (1 / (Q - 2)) *
    X ^ (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) + X ^ 2 / F)
  have hshift_each : ∀ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
        CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re ≤
      B_h := by
    intro h hh; rw [Finset.mem_Ico] at hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have hh_le_H : (h : ℝ) ≤ H := Nat.cast_le.mpr hh.2.le
    set gh : ℝ → ℝ := fun t ↦ f (t + (h : ℝ)) - f t
    have h1 : (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
          CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re ≤
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (gh m)‖ :=
      (Complex.re_le_norm _).trans_eq (congrArg norm (Finset.sum_congr rfl fun m _ ↦ by
        rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; dsimp [gh]; push_cast; ring_nf))
    have hre_le : (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
          CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re ≤
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (gh m)‖ :=
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ((div_le_one hH_pos).mpr hh_le_H))).trans
        (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity)))
    have hsub_h : Set.Icc ((M₁ + 1 : ℕ) : ℝ) ((M₂ - h : ℕ) : ℝ) ⊆ Set.Ioo a (b - (h : ℝ)) := by
      intro x hx
      have hlt_Mh : M₁ + 1 ≤ M₂ - h := by exact_mod_cast hx.1.trans hx.2
      have hp2 := hsub ⟨by exact_mod_cast (show M₁ + 1 ≤ M₂ by omega), le_rfl⟩
      have hsub_cast := Nat.cast_sub (R := ℝ) (show h ≤ M₂ by omega)
      exact ⟨lt_of_lt_of_le (hsub ⟨le_rfl, by exact_mod_cast (show M₁ + 1 ≤ M₂ by omega)⟩).1 hx.1,
        by linarith only [hx.2, hp2.2, hsub_cast]⟩
    set Fh : ℝ := (h : ℝ) * F / X
    have hFh_pos : 0 < Fh := by positivity
    have hih_h := hCq X Fh a (b - (h : ℝ)) gh M₁ (M₂ - h) hX hFh_pos
      (by linarith only [hba, hh_pos]) hsub_h
      (contDiffOn_shift_sub_Ioo hh_pos.le
        (hcd.of_le (by exact_mod_cast (show q + 2 ≤ q + 3 by omega))))
      (shift_deriv_bounds_of_succ hX_pos hh_pos hcd hderivs)
    have hQ2_pos : 0 < Q - 2 := by have h4 := two_pow_add_two_ge_four q; linarith only [h4]
    have hFh_pow : Fh ^ (1 / (Q - 2)) ≤ (H_real * F / X) ^ (1 / (Q - 2)) :=
      Real.rpow_le_rpow hFh_pos.le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hh_le_H.trans hH_le) hF.le)
          hX_pos.le) (by positivity)
    have hFh_inv : Fh⁻¹ * X ≤ X ^ 2 / F := by
      dsimp [Fh]; rw [show ((h : ℝ) * F / X)⁻¹ * X = (X ^ 2 / F) / (h : ℝ) by
        field_simp [hh_pos.ne', hF.ne', hX_pos.ne']]
      exact div_le_self (by positivity) (by exact_mod_cast hh.1)
    exact hre_le.trans <| hih_h.trans <| mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hFh_pow (by positivity)) hFh_inv) hCq_pos.le
  have hoff : (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
      (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
        CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re ≤
      12 * Cq * M_main ^ 2 := by
    have hB_nn : 0 ≤ B_h := by positivity
    have hsum_le : ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
        CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re ≤
        (H : ℝ) * B_h :=
      (Finset.sum_le_sum hshift_each).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) hB_nn
    calc _ ≤ (6 * X / H) * ((H : ℝ) * B_h) := by
          by_cases hs : 0 ≤ ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) *
              (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
                CircleMethod.stdExp (f ((m + h : ℕ) : ℝ)) * star (CircleMethod.stdExp (f m))).re
          · exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hlenH]) hH_pos.le)
              hsum_le hs (by positivity)
          · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hs)).trans
              (by positivity)
      _ = 6 * Cq * (X * (H_real * F / X) ^ (1 / (Q - 2)) *
            X ^ (1 - ((q + 2 : ℕ) : ℝ) / (Q - 2)) + X ^ 3 / F) := by
          dsimp [B_h]; field_simp [hH_pos.ne']
      _ ≤ 12 * Cq * M_main ^ 2 :=
          (mul_le_mul_of_nonneg_left (add_le_add hid2.le hid3) (by positivity)).trans_eq
            (by dsimp only [M_main]; ring)
  have hsq : ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f m)‖ ^ 2 ≤
      (Real.sqrt (12 + 12 * Cq) * M_main) ^ 2 :=
    (hwvdc.trans (add_le_add hdiag hoff)).trans_eq
      (by rw [mul_pow (Real.sqrt (12 + 12 * Cq)) M_main, Real.sq_sqrt (by positivity)]; ring)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_higher_deriv_bound_subinterval (q : ℕ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X F a b : ℝ) (f : ℝ → ℝ) (M₁ M₂ : ℕ),
      1 ≤ X → 0 < F → b - a ≤ X →
      Set.Icc ((M₁ + 1 : ℕ) : ℝ) (M₂ : ℝ) ⊆ Set.Ioo a b →
      ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioo a b) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioo a b,
        c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ))) →
      ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f n)‖ ≤
        C * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
          X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) + F⁻¹ * X) := by
  induction q with
  | zero => exact base_case_second_deriv_Ioo hc₁ hc₁₂
  | succ q ih =>
    obtain ⟨Cq, hCq_pos, hCq⟩ := ih
    set C : ℝ := max (max Cq 2) (Real.sqrt (12 + 12 * Cq))
    have hC_pos : 0 < C := lt_of_lt_of_le hCq_pos ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨C, hC_pos, fun X F a b f M₁ M₂ hX hF hba hsub hcd hderivs ↦ ?_⟩
    set M_main : ℝ :=
      F ^ (1 / ((2 : ℝ) ^ (q + 3) - 2)) * X ^ (1 - ((q + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 3) - 2))
    have hFX_nn : 0 ≤ F⁻¹ * X := by positivity
    have hlen_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * X := by
      by_cases hlt : M₁ < M₂
      · have h1 := hsub ⟨le_rfl, by exact_mod_cast hlt⟩
        have h2 := hsub ⟨by exact_mod_cast hlt, le_rfl⟩
        rw [Nat.cast_sub hlt.le]; push_cast at h1; linarith only [h1.1, h2.2, hba, hX]
      · rw [Nat.sub_eq_zero_of_le (not_lt.mp hlt), Nat.cast_zero]; positivity
    by_cases hF_low : F ≤ X ^ ((q : ℝ) + 1 + 2 / (2 : ℝ) ^ (q + 2))
    · have hprev := hCq X F a b f M₁ M₂ hX hF hba hsub
        (hcd.of_le (by exact_mod_cast (show q + 2 ≤ q + 3 by omega)))
        (fun r hr ↦ hderivs r (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩))
      exact hprev.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (main_term_le_succ_of_le_threshold q hX hF hF_low) le_rfl) hCq_pos.le).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
    push Not at hF_low
    by_cases hF_high : X ^ ((q + 3 : ℕ) : ℝ) ≤ F
    · have htriv : ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (f n)‖ ≤ 2 * X :=
        ((norm_sum_le _ _).trans_eq
          (by simp [Nat.card_Ioc, CircleMethod.norm_stdExp])).trans hlen_le
      exact (htriv.trans (mul_le_mul_of_nonneg_left
        (self_le_main_term_succ_of_ge_top q hX hF_high) zero_le_two)).trans
        (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
          (le_add_of_nonneg_right hFX_nn) (by positivity) hC_pos.le)
    push Not at hF_high
    exact (vdc_step_mid_regime hCq_pos hX hF hba hlen_le hsub hcd hderivs hF_low hF_high hCq).trans
      (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right hFX_nn) (by positivity) hC_pos.le)

/-! ### Global dyadic interval extension and public theorems -/

private lemma nat_add_two_le_two_pow : ∀ q : ℕ, q + 4 ≤ 2 ^ (q + 2)
  | 0 => by decide
  | q + 1 => by
    have ih := nat_add_two_le_two_pow q
    rw [show q + 1 + 2 = q + 2 + 1 by omega, pow_succ]; omega

private lemma half_le_higher_deriv_rhs (q : ℕ) {X F : ℝ} (hX : 1 / 2 ≤ X) (hF : 0 < F) :
    1 / 2 ≤ F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
        X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) + F⁻¹ * X := by
  have hX_pos : 0 < X := by linarith
  set D : ℝ := (2 : ℝ) ^ (q + 2) - 2
  have hD_pos : 0 < D := by dsimp [D]; linarith [two_pow_add_two_ge_four q]
  set β : ℝ := 1 - ((q + 2 : ℕ) : ℝ) / D
  have hβ_nn : 0 ≤ β := by
    have h4 : ((q + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by exact_mod_cast nat_add_two_le_two_pow q
    refine sub_nonneg.mpr ((div_le_one hD_pos).mpr ?_)
    dsimp [D]; push_cast at h4 ⊢; linarith
  rcases le_or_gt 1 F with hF1 | hF1
  · have hF_pow : 1 ≤ F ^ (1 / D) := Real.one_le_rpow hF1 (by positivity)
    have hX_pow : 1 / 2 ≤ X ^ β := by
      rcases le_or_gt X 1 with hX1 | hX1
      · exact hX.trans <| (Real.rpow_one X).symm.trans_le <|
          Real.rpow_le_rpow_of_exponent_ge hX_pos hX1 (sub_le_self 1 (by positivity))
      · linarith [Real.one_le_rpow hX1.le hβ_nn]
    nlinarith [show 0 ≤ F⁻¹ * X by positivity]
  · nlinarith [(one_lt_inv₀ hF).mpr hF1, show 0 ≤ F ^ (1 / D) * X ^ β by positivity]

private lemma exists_higher_deriv_bound_Ioo_per_order (q : ℕ) {c₁ c₂ : ℕ → ℝ}
    (hc : ∀ r ∈ Finset.Icc 1 (q + 2), 0 < c₁ r ∧ c₁ r ≤ c₂ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X F : ℝ) (f : ℝ → ℝ),
      0 < X → 0 < F → ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioo X (2 * X)) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioo X (2 * X),
        c₁ r * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ r * F * X ^ (-(r : ℤ))) →
      ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (f x)‖ ≤
        C * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
          X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) + F⁻¹ * X) := by
  have h1_mem : 1 ∈ Finset.Icc 1 (q + 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hne : (Finset.Icc 1 (q + 2)).Nonempty := ⟨1, h1_mem⟩
  set c₁_min : ℝ := (Finset.Icc 1 (q + 2)).inf' hne c₁
  set c₂_max : ℝ := (Finset.Icc 1 (q + 2)).sup' hne c₂
  have hc₁_pos : 0 < c₁_min := (Finset.lt_inf'_iff hne).mpr fun r hr ↦ (hc r hr).1
  have hc₁₂ : c₁_min ≤ c₂_max :=
    (Finset.inf'_le c₁ h1_mem).trans ((hc 1 h1_mem).2.trans (Finset.le_sup' c₂ h1_mem))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_higher_deriv_bound_subinterval q hc₁_pos hc₁₂
  refine ⟨C₀ + 4, by positivity, fun X F f hX hF hcd hderivs ↦ ?_⟩
  set R : ℝ := F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
    X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) + F⁻¹ * X
  rcases lt_or_ge X (1 / 2) with hX_half | hX_half
  · rw [Nat.floor_eq_zero.mpr (by linarith : 2 * X < 1), Finset.Ioc_eq_empty_of_le (Nat.zero_le _),
      Finset.sum_empty, norm_zero]; positivity
  have hR_half : 1 / 2 ≤ R := half_le_higher_deriv_rhs q hX_half hF
  by_cases hgap : ⌊2 * X⌋₊ ≤ ⌊X⌋₊ + 1
  · have hcard : ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ 1 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show ⌊2 * X⌋₊ - ⌊X⌋₊ ≤ 1 by omega)
    exact ((norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])).trans
      (hcard.trans (by nlinarith only [hR_half, hC₀_pos]))
  push Not at hgap
  set N₀ : ℕ := ⌊2 * X⌋₊
  have hX1 : 1 ≤ X := by
    have h2 : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show 2 ≤ N₀ by omega)
    linarith [Nat.floor_le (show 0 ≤ 2 * X by positivity)]
  rw [show Finset.Ioc ⌊X⌋₊ N₀ = insert N₀ (Finset.Ioc ⌊X⌋₊ (N₀ - 1)) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega)]
  have hsub : Set.Icc ((⌊X⌋₊ + 1 : ℕ) : ℝ) ((N₀ - 1 : ℕ) : ℝ) ⊆ Set.Ioo X (2 * X) := fun y hy ↦ by
    have hlo : X < ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X
    have hhi : ((N₀ - 1 : ℕ) : ℝ) < 2 * X := by
      rw [Nat.cast_sub (by omega : 1 ≤ N₀), Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ 2 * X by positivity)]
    exact ⟨lt_of_lt_of_le hlo hy.1, lt_of_le_of_lt hy.2 hhi⟩
  have hmain := hC₀ X F X (2 * X) f ⌊X⌋₊ (N₀ - 1) hX1 hF (by linarith) hsub hcd fun r hr x hx ↦ by
    obtain ⟨hlo, hhi⟩ := hderivs r hr x hx
    have hsc : 0 ≤ F * X ^ (-(r : ℤ)) := mul_nonneg hF.le (zpow_nonneg hX.le _)
    exact ⟨by rw [mul_assoc]; rw [mul_assoc] at hlo
              exact (mul_le_mul_of_nonneg_right (Finset.inf'_le c₁ hr) hsc).trans hlo,
      by rw [mul_assoc]; rw [mul_assoc] at hhi
         exact hhi.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' c₂ hr) hsc)⟩
  have htri := (norm_add_le (CircleMethod.stdExp (f N₀))
    (∑ x ∈ Finset.Ioc ⌊X⌋₊ (N₀ - 1), CircleMethod.stdExp (f x))).trans_eq
      (by rw [CircleMethod.norm_stdExp])
  nlinarith only [htri, hmain, hR_half, hC₀_pos]

/-- **Van der Corput's $(q + 2)$-th derivative exponential sum bound** (within-interval form): for
every integer $q \ge 0$ and per-order positive implied constants $0 < c_1(r) \le c_2(r)$
($1 \le r \le q + 2$), there exists a constant $C > 0$ depending only on $q$ and $c_1, c_2$ such
that for all $X > 0$, $F > 0$, and every $C^{q + 2}$ function $f : \mathbb{R} \to \mathbb{R}$ on
$(X, 2X]$ whose within-interval derivatives satisfy
$c_1(r) F X^{-r} \le |f^{(r)}(x)| \le c_2(r) F X^{-r}$ for $1 \le r \le q + 2$ and
$x \in (X, 2X]$,
$$\left|\sum_{X < x \le 2X} e(f(x))\right| \le
C \Bigl(F^{1 / (2^{q + 2} - 2)} X^{1 - (q + 2) / (2^{q + 2} - 2)} + F^{-1} X\Bigr).$$ -/
theorem exists_higher_deriv_stdExp_bound_within (q : ℕ) {c₁ c₂ : ℕ → ℝ}
    (hc : ∀ r ∈ Finset.Icc 1 (q + 2), 0 < c₁ r ∧ c₁ r ≤ c₂ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X F : ℝ) (f : ℝ → ℝ),
      0 < X → 0 < F →
      ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioc X (2 * X)) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioc X (2 * X),
        c₁ r * F * X ^ (-(r : ℤ)) ≤ |iteratedDerivWithin r f (Set.Ioc X (2 * X)) x| ∧
          |iteratedDerivWithin r f (Set.Ioc X (2 * X)) x| ≤ c₂ r * F * X ^ (-(r : ℤ))) →
      ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (f x)‖ ≤
        C * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
            X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) +
          F⁻¹ * X) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_higher_deriv_bound_Ioo_per_order q hc
  refine ⟨C, hC_pos, fun X F f hX hF hcd hderivs ↦
    hC X F f hX hF (hcd.mono Set.Ioo_subset_Ioc_self) fun r hr x hx ↦ ?_⟩
  have hcd_x : ContDiffAt ℝ r f x :=
    (hcd.contDiffAt (Ioc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast (Finset.mem_Icc.mp hr).2)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc X (2 * X)) hcd_x ⟨hx.1, hx.2.le⟩]
  exact hderivs r hr x ⟨hx.1, hx.2.le⟩

/-- **Van der Corput's $(q + 2)$-th derivative exponential sum bound**: for every integer $q \ge 0$
and per-order positive implied constants $0 < c_1(r) \le c_2(r)$ ($1 \le r \le q + 2$), there
exists a constant $C > 0$ depending only on $q$ and $c_1, c_2$ such that for all $X > 0$, $F > 0$,
and every $C^{q + 2}$ function $f : \mathbb{R} \to \mathbb{R}$ on $(X, 2X]$ satisfying
$c_1(r) F X^{-r} \le |f^{(r)}(x)| \le c_2(r) F X^{-r}$ for $1 \le r \le q + 2$ and
$x \in (X, 2X]$,
$$\left|\sum_{X < x \le 2X} e(f(x))\right| \le
C \Bigl(F^{1 / (2^{q + 2} - 2)} X^{1 - (q + 2) / (2^{q + 2} - 2)} + F^{-1} X\Bigr).$$ -/
theorem exists_higher_deriv_stdExp_bound (q : ℕ) {c₁ c₂ : ℕ → ℝ}
    (hc : ∀ r ∈ Finset.Icc 1 (q + 2), 0 < c₁ r ∧ c₁ r ≤ c₂ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X F : ℝ) (f : ℝ → ℝ),
      0 < X → 0 < F →
      ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioc X (2 * X)) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioc X (2 * X),
        c₁ r * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ r * F * X ^ (-(r : ℤ))) →
      ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (f x)‖ ≤
        C * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
            X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) +
          F⁻¹ * X) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_higher_deriv_bound_Ioo_per_order q hc
  exact ⟨C, hC_pos, fun X F f hX hF hcd hderivs ↦
    hC X F f hX hF (hcd.mono Set.Ioo_subset_Ioc_self) fun r hr x hx ↦
      hderivs r hr x ⟨hx.1, hx.2.le⟩⟩

/-- Uniform-constant specialization of van der Corput's $(q + 2)$-th derivative exponential sum
bound with scalar implied constants $0 < c_1 \le c_2$ across $1 \le r \le q + 2$. -/
theorem exists_higher_deriv_stdExp_bound_uniform (q : ℕ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X F : ℝ) (f : ℝ → ℝ),
      0 < X → 0 < F →
      ContDiffOn ℝ (q + 2 : ℕ) f (Set.Ioc X (2 * X)) →
      (∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioc X (2 * X),
        c₁ * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r f x| ∧
          |iteratedDeriv r f x| ≤ c₂ * F * X ^ (-(r : ℤ))) →
      ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (f x)‖ ≤
        C * (F ^ (1 / ((2 : ℝ) ^ (q + 2) - 2)) *
            X ^ (1 - ((q + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (q + 2) - 2)) +
          F⁻¹ * X) :=
  exists_higher_deriv_stdExp_bound q (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂) fun _ _ ↦ ⟨hc₁, hc₁₂⟩

end Papers.arxiv_2107_14536
