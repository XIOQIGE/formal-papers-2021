module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.SubspaceCounting
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Schur Test No-Cloning for Subspace States

Proves two unconditional information-theoretic no-cloning bounds for `ℤ₂`-subspace states using an
elementary weighted Schur test (no spectral decomposition or Choi matrices):

* `no_cloning_subspace_avg`: for `k ≥ 6` and any linear contraction `V`, the average two-copy
  full-verification acceptance probability over uniform `k`-subspaces of `ℤ₂^{2k}` is at most
  `32 · 2^{-k}`.
* `no_cloning_relative_subspace_avg`: for `k ≥ 6`, `k ≤ d`, and fixed subspaces `C, D ≤ ℤ₂^{2d}`
  with `dim C = dim D = d + k` and `D⊥ ≤ C`, the average two-copy acceptance probability over
  uniform `d`-subspaces `D⊥ ≤ A ≤ C` is at most `32 · 2^{-k}` (in particular `≤ 1/8` at `k = 8`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum
open scoped BigOperators

/-! ### Weighted Schur test row-sum bound -/

/-- One-step summation bound in the weighted Schur test: summing over a single vector `b ∈ ℤ₂^{2k}`
weighted by `2^{-k · (Δ dim(U ⊔ B) + Δ dim B)}`. -/
private theorem weighted_schur_step_bound {k : ℕ} (U B : SubspaceZ2 (2 * k))
    (f : Vec (2 * k) → ℝ) {M₀ M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf0 : ∀ b ∈ B, f b ≤ M₀)
    (hf1 : ∀ b ∈ U ⊔ B, b ∉ B → f b ≤ M₁)
    (hf2 : ∀ b ∉ U ⊔ B, f b ≤ M₂) :
    ∑ b : Vec (2 * k),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2) ↥(U ⊔ (B ⊔ Submodule.span (ZMod 2) {b})) -
          Module.finrank (ZMod 2) ↥(U ⊔ B)) +
        (Module.finrank (ZMod 2) ↥(B ⊔ Submodule.span (ZMod 2) {b}) -
          Module.finrank (ZMod 2) B))) * f b ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) B * M₀ +
        (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B) * (2 : ℝ)⁻¹ ^ k * M₁ + M₂ := by
  classical
  have hdim_add : ∀ (S : SubspaceZ2 (2 * k)) (b : Vec (2 * k)),
      b ∉ S → Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {b}) =
        Module.finrank (ZMod 2) S + 1 := by
    intro S b hb
    have hdisj : Disjoint S (Submodule.span (ZMod 2) {b}) := by
      rw [Submodule.disjoint_def]
      intro y hyS hyb
      rw [Submodule.mem_span_singleton] at hyb
      rcases hyb with ⟨c, rfl⟩
      have hz2 : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hz2 with rfl | rfl
      · simp
      · rw [one_smul] at hyS; exact absurd hyS hb
    have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({b} : Set (Vec (2 * k)))) = 1 :=
      finrank_span_singleton (fun h0 => hb (h0 ▸ S.zero_mem))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) {b})
    rw [hdisj.eq_bot, finrank_bot, add_zero, hspan] at hmod
    exact hmod
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun b : Vec (2 * k) => b ∈ B)]
  rw [← sum_filter_add_sum_filter_not (Finset.univ.filter fun b : Vec (2 * k) => b ∉ B)
    (fun b : Vec (2 * k) => b ∈ U ⊔ B)]
  rw [← add_assoc]
  have hS0 : ∑ b ∈ Finset.univ.filter (fun b : Vec (2 * k) => b ∈ B),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2) ↥(U ⊔ (B ⊔ Submodule.span (ZMod 2) {b})) -
          Module.finrank (ZMod 2) ↥(U ⊔ B)) +
        (Module.finrank (ZMod 2) ↥(B ⊔ Submodule.span (ZMod 2) {b}) -
          Module.finrank (ZMod 2) B))) * f b ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) B * M₀ := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Vec (2 * k) => b ∈ B), _
        ≤ ∑ _b ∈ Finset.univ.filter (fun b : Vec (2 * k) => b ∈ B), M₀ := by
          refine sum_le_sum fun b hb => ?_
          have hbB : b ∈ B := (mem_filter.mp hb).2
          have hBeq : B ⊔ Submodule.span (ZMod 2) {b} = B :=
            sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbB))
          rw [hBeq, Nat.sub_self, Nat.sub_self, add_zero, mul_zero, pow_zero, one_mul]
          exact hf0 b hbB
      _ = (2 : ℝ) ^ Module.finrank (ZMod 2) B * M₀ := by
          rw [sum_const, nsmul_eq_mul, card_filter_mem_subspaceZ2 B]
          norm_cast
  have hS1 : ∑ b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
        (fun b : Vec (2 * k) => b ∈ U ⊔ B),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2) ↥(U ⊔ (B ⊔ Submodule.span (ZMod 2) {b})) -
          Module.finrank (ZMod 2) ↥(U ⊔ B)) +
        (Module.finrank (ZMod 2) ↥(B ⊔ Submodule.span (ZMod 2) {b}) -
          Module.finrank (ZMod 2) B))) * f b ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B) * (2 : ℝ)⁻¹ ^ k * M₁ := by
    calc ∑ b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
          (fun b : Vec (2 * k) => b ∈ U ⊔ B), _
        ≤ ∑ _b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
            (fun b : Vec (2 * k) => b ∈ U ⊔ B), (2 : ℝ)⁻¹ ^ k * M₁ := by
          refine sum_le_sum fun b hb => ?_
          rcases mem_filter.mp hb with ⟨hb1, hbUB⟩
          have hbB : b ∉ B := (mem_filter.mp hb1).2
          have hUBeq : U ⊔ (B ⊔ Submodule.span (ZMod 2) {b}) = U ⊔ B := by
            rw [← sup_assoc]
            exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbUB))
          rw [hUBeq, Nat.sub_self, zero_add, hdim_add B b hbB, Nat.add_sub_cancel_left, mul_one]
          exact mul_le_mul_of_nonneg_left (hf1 b hbUB hbB) (by positivity)
      _ ≤ (#(Finset.univ.filter (fun b : Vec (2 * k) => b ∈ U ⊔ B)) : ℝ) *
            ((2 : ℝ)⁻¹ ^ k * M₁) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hM₁)
          exact_mod_cast card_le_card
            (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩)
      _ = (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B) * (2 : ℝ)⁻¹ ^ k * M₁ := by
          rw [card_filter_mem_subspaceZ2 (U ⊔ B), ← mul_assoc]
          norm_cast
  have hS2 : ∑ b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
        (fun b : Vec (2 * k) => b ∉ U ⊔ B),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2) ↥(U ⊔ (B ⊔ Submodule.span (ZMod 2) {b})) -
          Module.finrank (ZMod 2) ↥(U ⊔ B)) +
        (Module.finrank (ZMod 2) ↥(B ⊔ Submodule.span (ZMod 2) {b}) -
          Module.finrank (ZMod 2) B))) * f b ≤ M₂ := by
    calc ∑ b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
          (fun b : Vec (2 * k) => b ∉ U ⊔ B), _
        ≤ ∑ _b ∈ (Finset.univ.filter (fun b : Vec (2 * k) => b ∉ B)).filter
            (fun b : Vec (2 * k) => b ∉ U ⊔ B), (2 : ℝ)⁻¹ ^ (2 * k) * M₂ := by
          refine sum_le_sum fun b hb => ?_
          rcases mem_filter.mp hb with ⟨hb1, hbUB⟩
          have hbB : b ∉ B := (mem_filter.mp hb1).2
          have h1 : Module.finrank (ZMod 2) ↥(U ⊔ (B ⊔ Submodule.span (ZMod 2) {b})) =
              Module.finrank (ZMod 2) ↥(U ⊔ B) + 1 := by
            rw [← sup_assoc]; exact hdim_add (U ⊔ B) b hbUB
          have h2 : Module.finrank (ZMod 2) ↥(B ⊔ Submodule.span (ZMod 2) {b}) =
              Module.finrank (ZMod 2) B + 1 := hdim_add B b hbB
          rw [h1, h2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
            show k * (1 + 1) = 2 * k by omega]
          exact mul_le_mul_of_nonneg_left (hf2 b hbUB) (by positivity)
      _ ≤ (#(Finset.univ : Finset (Vec (2 * k))) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * k) * M₂) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hM₂)
          exact_mod_cast card_le_card (subset_univ _)
      _ = M₂ := by
          have hcard : (#(Finset.univ : Finset (Vec (2 * k))) : ℝ) = (2 : ℝ) ^ (2 * k) := by
            rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast
          rw [hcard, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  linarith

/-- Three-step weighted Schur row-sum bound: for `k ≥ 6` and any subspace `U ≤ ℤ₂^{2k}` with
`dim U ≤ 3`, the weighted sum over triples `b = (b₁, b₂, b₃) ∈ (ℤ₂^{2k})³` is at most `32`. -/
private theorem weighted_schur_triple_sum_le {k : ℕ} (hk : 6 ≤ k) (U : SubspaceZ2 (2 * k))
    (hU : Module.finrank (ZMod 2) U ≤ 3) :
    ∑ b : Vec (2 * k) × Vec (2 * k) × Vec (2 * k),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
            ↥(U ⊔ Submodule.span (ZMod 2) ({b.1, b.2.1, b.2.2} : Set (Vec (2 * k)))) -
          Module.finrank (ZMod 2) U) +
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({b.1, b.2.1, b.2.2} : Set (Vec (2 * k)))))) ≤ 32 := by
  classical
  have h2k : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hinv6 : (2 : ℝ)⁻¹ ^ 6 = 1 / 64 := by norm_num
  have hstep3 : ∀ (B₂ : SubspaceZ2 (2 * k)),
      Module.finrank (ZMod 2) B₂ ≤ 2 →
      ∑ b₃ : Vec (2 * k),
        (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
              ↥(U ⊔ (B₂ ⊔ Submodule.span (ZMod 2) {b₃})) -
            Module.finrank (ZMod 2) ↥(U ⊔ B₂)) +
          (Module.finrank (ZMod 2) ↥(B₂ ⊔ Submodule.span (ZMod 2) {b₃}) -
            Module.finrank (ZMod 2) B₂))) ≤
        (2 : ℝ) ^ Module.finrank (ZMod 2) B₂ + 3 / 2 := by
    intro B₂ hB₂
    have h := weighted_schur_step_bound U B₂ (fun _ => (1 : ℝ)) zero_le_one zero_le_one
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    simp only [mul_one] at h
    have hdimUB : Module.finrank (ZMod 2) ↥(U ⊔ B₂) ≤ 5 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U B₂; omega
    have hpowUB : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₂) ≤ 32 := by
      have : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₂) ≤ (2 : ℝ) ^ 5 :=
        pow_le_pow_right₀ (by norm_num) hdimUB
      linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
    have hmid : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₂) * (2 : ℝ)⁻¹ ^ k ≤ 1 / 2 := by
      calc (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₂) * (2 : ℝ)⁻¹ ^ k
          ≤ 32 * (2 : ℝ)⁻¹ ^ 6 := mul_le_mul hpowUB h2k (by positivity) (by norm_num)
        _ = 1 / 2 := by rw [hinv6]; norm_num
    linarith
  have hstep2 : ∀ (B₁ : SubspaceZ2 (2 * k)),
      Module.finrank (ZMod 2) B₁ ≤ 1 →
      ∑ b₂ : Vec (2 * k), ∑ b₃ : Vec (2 * k),
        (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
              ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) -
            Module.finrank (ZMod 2) ↥(U ⊔ B₁)) +
          (Module.finrank (ZMod 2)
              ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) -
            Module.finrank (ZMod 2) B₁))) ≤
        if Module.finrank (ZMod 2) B₁ = 0 then 7 else 14 := by
    intro B₁ hB₁
    have hfact : ∀ b₂ : Vec (2 * k),
        ∑ b₃ : Vec (2 * k),
          (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
                ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) -
              Module.finrank (ZMod 2) ↥(U ⊔ B₁)) +
            (Module.finrank (ZMod 2)
                ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) -
              Module.finrank (ZMod 2) B₁))) =
        (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
              ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂})) -
            Module.finrank (ZMod 2) ↥(U ⊔ B₁)) +
          (Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) -
            Module.finrank (ZMod 2) B₁))) *
        ∑ b₃ : Vec (2 * k),
          (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
                ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) -
              Module.finrank (ZMod 2) ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂}))) +
            (Module.finrank (ZMod 2)
                ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) -
              Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂})))) := by
      intro b₂
      rw [mul_sum]
      refine sum_congr rfl fun b₃ _ => ?_
      rw [← pow_add]
      congr 1
      have h1 : Module.finrank (ZMod 2) ↥(U ⊔ B₁) ≤
          Module.finrank (ZMod 2) ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂})) :=
        Submodule.finrank_mono (sup_le_sup_left le_sup_left U)
      have h2 : Module.finrank (ZMod 2) ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂})) ≤
          Module.finrank (ZMod 2)
            ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) :=
        Submodule.finrank_mono (sup_le_sup_left le_sup_left U)
      have h3 : Module.finrank (ZMod 2) B₁ ≤
          Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) :=
        Submodule.finrank_mono le_sup_left
      have h4 : Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤
          Module.finrank (ZMod 2)
            ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) :=
        Submodule.finrank_mono le_sup_left
      rw [← mul_add]; congr 1; omega
    simp_rw [hfact]
    have hdimUB₁ : Module.finrank (ZMod 2) ↥(U ⊔ B₁) ≤ 4 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U B₁; omega
    have hpowUB₁ : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) * (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
      have hle : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) ≤ 16 := by
        have : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) ≤ (2 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) hdimUB₁
        linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
      calc (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) * (2 : ℝ)⁻¹ ^ k
          ≤ 16 * (2 : ℝ)⁻¹ ^ 6 := mul_le_mul hle h2k (by positivity) (by norm_num)
        _ = 1 / 4 := by rw [hinv6]; norm_num
    have hdim_sup1 : ∀ b₂ : Vec (2 * k),
        Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤
          Module.finrank (ZMod 2) B₁ + 1 := by
      intro b₂
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq B₁ (Submodule.span (ZMod 2) {b₂})
      have hsp : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({b₂} : Set (Vec (2 * k)))) ≤ 1 := by
        by_cases h0 : b₂ = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton h0).le
      omega
    split_ifs with h0
    · have h := weighted_schur_step_bound U B₁
        (fun b₂ => ∑ b₃ : Vec (2 * k),
          (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
                ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) -
              Module.finrank (ZMod 2) ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂}))) +
            (Module.finrank (ZMod 2)
                ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) -
              Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂})))))
        (M₀ := 5 / 2) (M₁ := 7 / 2) (M₂ := 7 / 2) (by norm_num) (by norm_num)
        (fun b₂ hb₂ => by
          have heq : B₁ ⊔ Submodule.span (ZMod 2) {b₂} = B₁ :=
            sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb₂))
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) (by rw [heq]; omega)
          have hpow : (2 : ℝ) ^ Module.finrank (ZMod 2)
              ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) = 1 := by
            rw [heq, h0, pow_zero]
          linarith)
        (fun b₂ _ _ => by
          have hle1 : Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 1 := by
            have := hdim_sup1 b₂; omega
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) (by omega)
          have hp : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 2 := by
            simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle1
          linarith)
        (fun b₂ _ => by
          have hle1 : Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 1 := by
            have := hdim_sup1 b₂; omega
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) (by omega)
          have hp : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 2 := by
            simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle1
          linarith)
      refine h.trans ?_
      rw [h0, pow_zero, one_mul]
      have hmid : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) * (2 : ℝ)⁻¹ ^ k * (7 / 2) ≤
          (1 / 4) * (7 / 2) := mul_le_mul_of_nonneg_right hpowUB₁ (by norm_num)
      linarith
    · have h1 : Module.finrank (ZMod 2) B₁ = 1 := by omega
      have h := weighted_schur_step_bound U B₁
        (fun b₂ => ∑ b₃ : Vec (2 * k),
          (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
                ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃})) -
              Module.finrank (ZMod 2) ↥(U ⊔ (B₁ ⊔ Submodule.span (ZMod 2) {b₂}))) +
            (Module.finrank (ZMod 2)
                ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂} ⊔ Submodule.span (ZMod 2) {b₃}) -
              Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂})))))
        (M₀ := 7 / 2) (M₁ := 11 / 2) (M₂ := 11 / 2) (by norm_num) (by norm_num)
        (fun b₂ hb₂ => by
          have heq : B₁ ⊔ Submodule.span (ZMod 2) {b₂} = B₁ :=
            sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb₂))
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) (by rw [heq]; omega)
          have hpow : (2 : ℝ) ^ Module.finrank (ZMod 2)
              ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) = 2 := by
            rw [heq, h1, pow_one]
          linarith)
        (fun b₂ _ _ => by
          have hle2 : Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 2 := by
            have := hdim_sup1 b₂; omega
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) hle2
          have hp : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 4 := by
            have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle2
            linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
          linarith)
        (fun b₂ _ => by
          have hle2 : Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 2 := by
            have := hdim_sup1 b₂; omega
          have hs := hstep3 (B₁ ⊔ Submodule.span (ZMod 2) {b₂}) hle2
          have hp : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(B₁ ⊔ Submodule.span (ZMod 2) {b₂}) ≤ 4 := by
            have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hle2
            linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
          linarith)
      refine h.trans ?_
      rw [h1, pow_one]
      have hmid : (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(U ⊔ B₁) * (2 : ℝ)⁻¹ ^ k * (11 / 2) ≤
          (1 / 4) * (11 / 2) := mul_le_mul_of_nonneg_right hpowUB₁ (by norm_num)
      linarith
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hrewrite : ∀ b₁ : Vec (2 * k),
      ∑ b₂ : Vec (2 * k), ∑ b₃ : Vec (2 * k),
        (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
              ↥(U ⊔ Submodule.span (ZMod 2) ({b₁, b₂, b₃} : Set (Vec (2 * k)))) -
            Module.finrank (ZMod 2) U) +
          Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) ({b₁, b₂, b₃} : Set (Vec (2 * k)))))) =
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
            ↥(U ⊔ ((⊥ : SubspaceZ2 (2 * k)) ⊔ Submodule.span (ZMod 2) {b₁})) -
          Module.finrank (ZMod 2) ↥(U ⊔ (⊥ : SubspaceZ2 (2 * k)))) +
        (Module.finrank (ZMod 2) ↥((⊥ : SubspaceZ2 (2 * k)) ⊔ Submodule.span (ZMod 2) {b₁}) -
          Module.finrank (ZMod 2) (⊥ : SubspaceZ2 (2 * k))))) *
      ∑ b₂ : Vec (2 * k), ∑ b₃ : Vec (2 * k),
        (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
              ↥(U ⊔ (Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
                Submodule.span (ZMod 2) {b₃})) -
            Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {b₁})) +
          (Module.finrank (ZMod 2)
              ↥(Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
                Submodule.span (ZMod 2) {b₃}) -
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k))))))) := by
    intro b₁
    rw [mul_sum]
    refine sum_congr rfl fun b₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b₃ _ => ?_
    rw [← pow_add]
    congr 1
    have hsp : Submodule.span (ZMod 2) ({b₁, b₂, b₃} : Set (Vec (2 * k))) =
        Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
          Submodule.span (ZMod 2) {b₃} := by
      rw [Set.insert_eq, Submodule.span_union, Set.insert_eq, Submodule.span_union, sup_assoc]
    rw [hsp, bot_sup_eq, sup_bot_eq, finrank_bot, Nat.sub_zero]
    have h1 : Module.finrank (ZMod 2) U ≤
        Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {b₁}) :=
      Submodule.finrank_mono le_sup_left
    have h2 : Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {b₁}) ≤
        Module.finrank (ZMod 2)
          ↥(U ⊔ (Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
            Submodule.span (ZMod 2) {b₃})) :=
      Submodule.finrank_mono (sup_le_sup_left (le_trans le_sup_left le_sup_left) U)
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k)))) ≤
        Module.finrank (ZMod 2)
          ↥(Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
            Submodule.span (ZMod 2) {b₃}) :=
      Submodule.finrank_mono (le_trans le_sup_left le_sup_left)
    rw [← mul_add]; congr 1; omega
  simp_rw [hrewrite]
  have h1 := weighted_schur_step_bound U (⊥ : SubspaceZ2 (2 * k))
    (fun b₁ => ∑ b₂ : Vec (2 * k), ∑ b₃ : Vec (2 * k),
      (2 : ℝ)⁻¹ ^ (k * ((Module.finrank (ZMod 2)
            ↥(U ⊔ (Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
              Submodule.span (ZMod 2) {b₃})) -
          Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {b₁})) +
        (Module.finrank (ZMod 2)
            ↥(Submodule.span (ZMod 2) {b₁} ⊔ Submodule.span (ZMod 2) {b₂} ⊔
              Submodule.span (ZMod 2) {b₃}) -
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k))))))))
    (M₀ := 7) (M₁ := 14) (M₂ := 14) (by norm_num) (by norm_num)
    (fun b₁ hb₁ => by
      have hb0 : b₁ = 0 := (Submodule.mem_bot (ZMod 2)).mp hb₁
      have hsp0 : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k)))) = 0 := by
        rw [hb0, Submodule.span_zero_singleton, finrank_bot]
      have hs := hstep2 (Submodule.span (ZMod 2) {b₁}) (by omega)
      simpa [hsp0] using hs)
    (fun b₁ _ hb₁ => by
      have hb0 : b₁ ≠ 0 := fun h => hb₁ (h ▸ Submodule.zero_mem _)
      have hdim1 : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k)))) = 1 :=
        finrank_span_singleton hb0
      have hs := hstep2 (Submodule.span (ZMod 2) {b₁}) hdim1.le
      simpa [hdim1] using hs)
    (fun b₁ hb₁ => by
      have hb0 : b₁ ≠ 0 := fun h => hb₁ (h ▸ Submodule.zero_mem _)
      have hdim1 : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({b₁} : Set (Vec (2 * k)))) = 1 :=
        finrank_span_singleton hb0
      have hs := hstep2 (Submodule.span (ZMod 2) {b₁}) hdim1.le
      simpa [hdim1] using hs)
  refine h1.trans ?_
  rw [finrank_bot, pow_zero, one_mul, sup_bot_eq]
  have hpowU : (2 : ℝ) ^ Module.finrank (ZMod 2) U * (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
    have hle : (2 : ℝ) ^ Module.finrank (ZMod 2) U ≤ 8 := by
      have : (2 : ℝ) ^ Module.finrank (ZMod 2) U ≤ (2 : ℝ) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) hU
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    calc (2 : ℝ) ^ Module.finrank (ZMod 2) U * (2 : ℝ)⁻¹ ^ k
        ≤ 8 * (2 : ℝ)⁻¹ ^ 6 := mul_le_mul hle h2k (by positivity) (by norm_num)
      _ = 1 / 8 := by rw [hinv6]; norm_num
  have hmid : (2 : ℝ) ^ Module.finrank (ZMod 2) U * (2 : ℝ)⁻¹ ^ k * 14 ≤ (1 / 8) * 14 :=
    mul_le_mul_of_nonneg_right hpowU (by norm_num)
  linarith

/-! ### Weighted Schur test no-cloning on `subspacesOfDim (2 * k) k` -/

/-- **Weighted Schur test no-cloning for uniform `k`-subspaces of `ℤ₂^{2k}`**: for `k ≥ 6` and
any linear contraction `V : ℂ^{2^{2k}} → ℂ^{2^{2k}} ⊗ ℂ^{2^{2k}} ⊗ ℂ^W`, the average two-copy
acceptance probability over uniformly random `k`-subspaces `B ≤ ℤ₂^{2k}` is at most `32 · 2^{-k}`.
-/
theorem no_cloning_subspace_avg {k : ℕ} (hk : 6 ≤ k) {W : Type*} [Fintype W]
    (V : EuclideanSpace ℂ (Vec (2 * k)) →ₗ[ℂ]
      EuclideanSpace ℂ (Vec (2 * k) × Vec (2 * k) × W))
    (hV : ∀ ψ, ‖V ψ‖ ≤ ‖ψ‖) :
    (#(subspacesOfDim (2 * k) k) : ℝ)⁻¹ *
        ∑ B ∈ subspacesOfDim (2 * k) k, twoCopyAcceptProb B (V (subspaceState B)) ≤
      32 * (2 : ℝ)⁻¹ ^ k := by
  classical
  set T := Vec (2 * k) × Vec (2 * k) × Vec (2 * k)
  let v : T → EuclideanSpace ℂ W := fun a =>
    WithLp.toLp 2 fun w => (V (ket a.1)).ofLp (a.2.1, a.2.2, w)
  have hv_sum : ∑ a : T, ‖v a‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
    have h1 : ∑ a : T, ‖v a‖ ^ 2 = ∑ u : Vec (2 * k), ‖V (ket u)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [h1]
    calc ∑ u : Vec (2 * k), ‖V (ket u)‖ ^ 2
        ≤ ∑ _u : Vec (2 * k), (1 : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          have hle := hV (ket u)
          rw [norm_ket] at hle
          exact ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hle).trans_eq (one_pow 2)
      _ = (2 : ℝ) ^ (2 * k) := by
          rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin]; norm_cast
  have hprobB : ∀ B ∈ subspacesOfDim (2 * k) k,
      twoCopyAcceptProb B (V (subspaceState B)) =
        (2 : ℝ)⁻¹ ^ (3 * k) *
          ∑ a : T, ∑ b : T,
            if (a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)
            then (inner ℂ (v a) (v b)).re else 0 := by
    intro B hB
    have hdimB : Module.finrank (ZMod 2) B = k := mem_subspacesOfDim.mp hB
    rw [twoCopyAcceptProb_eq_sum_w]
    have hlin : V (subspaceState B) =
        (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) • ∑ u ∈ Finset.univ.filter (· ∈ B), V (ket u) := by
      rw [subspaceState_eq_sum_ket B, hdimB, map_smul, map_sum]
    have hinner_w : ∀ w : W,
        ∑ x : Vec (2 * k), ∑ y : Vec (2 * k),
          star ((subspaceState B).ofLp x * (subspaceState B).ofLp y) *
            (V (subspaceState B)).ofLp (x, y, w) =
        (((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ) *
          ∑ a ∈ Finset.univ.filter (fun a : T => a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B),
            (v a).ofLp w := by
      intro w
      rw [hlin]
      have hsumV : ∀ x y : Vec (2 * k),
          ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) •
            ∑ u ∈ Finset.univ.filter (· ∈ B), V (ket u)).ofLp (x, y, w) =
          (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
            ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w) := by
        intro x y
        simp only [PiLp.smul_apply, smul_eq_mul]
        congr 1
        induction (Finset.univ.filter (· ∈ B)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      simp_rw [hsumV]
      have hfactor : ∑ x : Vec (2 * k), ∑ y : Vec (2 * k),
          star ((subspaceState B).ofLp x * (subspaceState B).ofLp y) *
            ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
              ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w)) =
          (((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ) *
            ∑ u ∈ Finset.univ.filter (· ∈ B),
              ∑ x ∈ Finset.univ.filter (· ∈ B),
                ∑ y ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w) := by
        have hstep : ∀ x y : Vec (2 * k),
            star ((subspaceState B).ofLp x * (subspaceState B).ofLp y) *
              ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
                ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w)) =
            if x ∈ B ∧ y ∈ B then
              (((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ) *
                ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w)
            else 0 := by
          intro x y
          simp only [subspaceState_apply, hdimB]
          by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
          · simp only [hx, hy, ↓reduceIte, and_self, ← Complex.ofReal_mul, Complex.star_def,
              Complex.conj_ofReal, ← mul_assoc]
            congr 1; push_cast; ring
          · simp [hx, hy]
          · simp [hx, hy]
          · simp [hx, hy]
        simp_rw [hstep]
        have hfilt : ∑ x : Vec (2 * k), ∑ y : Vec (2 * k),
            (if x ∈ B ∧ y ∈ B then
              (((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ) *
                ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w)
            else 0) =
            ∑ x ∈ Finset.univ.filter (· ∈ B), ∑ y ∈ Finset.univ.filter (· ∈ B),
              (((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ) *
                ∑ u ∈ Finset.univ.filter (· ∈ B), (V (ket u)).ofLp (x, y, w) := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ B
          · simp only [hx, true_and, ↓reduceIte, sum_filter]
          · simp [hx]
        rw [hfilt]
        simp_rw [← mul_sum]
        congr 1
        have hswap1 : ∀ x : Vec (2 * k),
            ∑ y ∈ Finset.univ.filter (· ∈ B), ∑ u ∈ Finset.univ.filter (· ∈ B),
              (V (ket u)).ofLp (x, y, w) =
            ∑ u ∈ Finset.univ.filter (· ∈ B), ∑ y ∈ Finset.univ.filter (· ∈ B),
              (V (ket u)).ofLp (x, y, w) := fun _ => Finset.sum_comm
        simp_rw [hswap1]
        exact Finset.sum_comm
      rw [hfactor]
      congr 1
      symm
      rw [sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ B
      · simp only [hu, true_and, ↓reduceIte]
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ B
        · simp only [hx, true_and, ↓reduceIte]
          rw [sum_filter]
        · simp [hx]
      · simp [hu]
    simp_rw [hinner_w, norm_mul, mul_pow, ← mul_sum]
    have hcoeff : ‖(((Real.sqrt (2 ^ k))⁻¹ ^ 3 : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ ^ (3 * k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm 3 2, pow_mul,
        inv_pow, Real.sq_sqrt (by positivity), ← inv_pow, ← pow_mul, mul_comm k 3]
    rw [hcoeff]
    congr 1
    set S_B : Finset T := Finset.univ.filter (fun a : T => a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B)
    have hvec : ∑ w : W, ‖∑ a ∈ S_B, (v a).ofLp w‖ ^ 2 = ‖∑ a ∈ S_B, v a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun w _ => ?_
      congr 2
      induction S_B using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    rw [hvec]
    have hre : ‖∑ a ∈ S_B, v a‖ ^ 2 = (inner ℂ (∑ a ∈ S_B, v a) (∑ b ∈ S_B, v b)).re := by
      rw [show (∑ b ∈ S_B, v b) = ∑ a ∈ S_B, v a from rfl]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hre, sum_inner]
    simp_rw [inner_sum, Complex.re_sum]
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B
    · simp only [ha, true_and, ↓reduceIte]
      rw [sum_filter]
    · simp [ha]
  rw [sum_congr rfl hprobB, ← mul_sum, mul_left_comm]
  let dSpan : T → ℕ := fun a =>
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a.1, a.2.1, a.2.2} : Set (Vec (2 * k))))
  let dPair : T → T → ℕ := fun a b =>
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({a.1, a.2.1, a.2.2} : Set (Vec (2 * k))) ⊔
      Submodule.span (ZMod 2) ({b.1, b.2.1, b.2.2} : Set (Vec (2 * k))))
  have hswap : (#(subspacesOfDim (2 * k) k) : ℝ)⁻¹ *
      ∑ B ∈ subspacesOfDim (2 * k) k, ∑ a : T, ∑ b : T,
        (if (a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)
          then (inner ℂ (v a) (v b)).re else 0) ≤
      ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (‖v a‖ * ‖v b‖) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := subspacesOfDim (2 * k) k) (t := (Finset.univ : Finset T))]
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    set Uab : SubspaceZ2 (2 * k) :=
      Submodule.span (ZMod 2) ({a.1, a.2.1, a.2.2} : Set (Vec (2 * k))) ⊔
        Submodule.span (ZMod 2) ({b.1, b.2.1, b.2.2} : Set (Vec (2 * k)))
    have hmem_iff : ∀ B : SubspaceZ2 (2 * k),
        ((a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)) ↔ Uab ≤ B := by
      intro B
      simp only [Uab, sup_le_iff, Submodule.span_le, Set.subset_def, Set.mem_insert_iff,
        Set.mem_singleton_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩⟩
        exact ⟨fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption,
          fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨hA, hB⟩
        exact ⟨⟨hA _ (Or.inl rfl), hA _ (Or.inr (Or.inl rfl)), hA _ (Or.inr (Or.inr rfl))⟩,
          ⟨hB _ (Or.inl rfl), hB _ (Or.inr (Or.inl rfl)), hB _ (Or.inr (Or.inr rfl))⟩⟩
    have hsum_eq : (#(subspacesOfDim (2 * k) k) : ℝ)⁻¹ *
        ∑ B ∈ subspacesOfDim (2 * k) k,
          (if (a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)
            then (inner ℂ (v a) (v b)).re else 0) =
        ((#((subspacesOfDim (2 * k) k).filter (Uab ≤ ·)) : ℝ) /
          (#(subspacesOfDim (2 * k) k) : ℝ)) * (inner ℂ (v a) (v b)).re := by
      have h1 : ∑ B ∈ subspacesOfDim (2 * k) k,
          (if (a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)
            then (inner ℂ (v a) (v b)).re else 0) =
          (#((subspacesOfDim (2 * k) k).filter (Uab ≤ ·)) : ℝ) * (inner ℂ (v a) (v b)).re := by
        simp_rw [hmem_iff]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [h1, div_eq_inv_mul, mul_assoc]
    rw [hsum_eq]
    have hre_le : (inner ℂ (v a) (v b)).re ≤ ‖v a‖ * ‖v b‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (v a) (v b))
    have hp_le := prob_subspace_contains_le Uab
    have hp_nn : (0 : ℝ) ≤ (#((subspacesOfDim (2 * k) k).filter (Uab ≤ ·)) : ℝ) /
        (#(subspacesOfDim (2 * k) k) : ℝ) := by positivity
    calc ((#((subspacesOfDim (2 * k) k).filter (Uab ≤ ·)) : ℝ) /
            (#(subspacesOfDim (2 * k) k) : ℝ)) * (inner ℂ (v a) (v b)).re
        ≤ ((#((subspacesOfDim (2 * k) k).filter (Uab ≤ ·)) : ℝ) /
            (#(subspacesOfDim (2 * k) k) : ℝ)) * (‖v a‖ * ‖v b‖) :=
          mul_le_mul_of_nonneg_left hre_le hp_nn
      _ ≤ (2 : ℝ)⁻¹ ^ (k * dPair a b) * (‖v a‖ * ‖v b‖) :=
          mul_le_mul_of_nonneg_right hp_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let w : T → ℝ := fun a => (2 : ℝ)⁻¹ ^ (k * dSpan a)
  have hw_pos : ∀ a : T, 0 < w a := fun a => by dsimp only [w]; positivity
  have hamgm : ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (‖v a‖ * ‖v b‖) ≤
      ∑ a : T, ‖v a‖ ^ 2 * ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) := by
    have hpt : ∀ a b : T,
        (2 : ℝ)⁻¹ ^ (k * dPair a b) * (‖v a‖ * ‖v b‖) ≤
          (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) * ‖v a‖ ^ 2 +
            (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w a / w b) * ‖v b‖ ^ 2) := by
      intro a b
      have hwa : 0 < w a := hw_pos a
      have hwb : 0 < w b := hw_pos b
      have hsq : 0 ≤ (Real.sqrt (w b / w a) * ‖v a‖ - Real.sqrt (w a / w b) * ‖v b‖) ^ 2 :=
        sq_nonneg _
      have hprod : Real.sqrt (w b / w a) * Real.sqrt (w a / w b) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hwb.le hwa.le)]
        have : w b / w a * (w a / w b) = 1 := by field_simp [hwa.ne', hwb.ne']
        rw [this, Real.sqrt_one]
      have h1 : ‖v a‖ * ‖v b‖ ≤
          (1 / 2 : ℝ) * ((w b / w a) * ‖v a‖ ^ 2 + (w a / w b) * ‖v b‖ ^ 2) := by
        have hexp : (Real.sqrt (w b / w a) * ‖v a‖ - Real.sqrt (w a / w b) * ‖v b‖) ^ 2 =
            (w b / w a) * ‖v a‖ ^ 2 + (w a / w b) * ‖v b‖ ^ 2 - 2 * (‖v a‖ * ‖v b‖) := by
          have hsq1 : Real.sqrt (w b / w a) ^ 2 = w b / w a :=
            Real.sq_sqrt (div_nonneg hwb.le hwa.le)
          have hsq2 : Real.sqrt (w a / w b) ^ 2 = w a / w b :=
            Real.sq_sqrt (div_nonneg hwa.le hwb.le)
          calc (Real.sqrt (w b / w a) * ‖v a‖ - Real.sqrt (w a / w b) * ‖v b‖) ^ 2
              = Real.sqrt (w b / w a) ^ 2 * ‖v a‖ ^ 2 +
                  Real.sqrt (w a / w b) ^ 2 * ‖v b‖ ^ 2 -
                  2 * (Real.sqrt (w b / w a) * Real.sqrt (w a / w b)) * (‖v a‖ * ‖v b‖) := by ring
            _ = _ := by rw [hsq1, hsq2, hprod, mul_one]
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k * dPair a b) by positivity)
      linarith
    have hsum_le : ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (‖v a‖ * ‖v b‖) ≤
        (1 / 2 : ℝ) * (∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) * ‖v a‖ ^ 2 +
          ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w a / w b) * ‖v b‖ ^ 2) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      have := hpt a b; linarith
    have hsymm : ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w a / w b) * ‖v b‖ ^ 2 =
        ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) * ‖v a‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      have hd : dPair a b = dPair b a := by dsimp only [dPair]; rw [sup_comm]
      rw [hd]
    rw [hsymm] at hsum_le
    have hfactor : ∑ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) * ‖v a‖ ^ 2 =
        ∑ a : T, ‖v a‖ ^ 2 * ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => by ring
    linarith
  have hrow : ∀ a : T, ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) ≤ 32 := by
    intro a
    set Ua : SubspaceZ2 (2 * k) := Submodule.span (ZMod 2) ({a.1, a.2.1, a.2.2} : Set (Vec (2 * k)))
    have hUa : Module.finrank (ZMod 2) Ua ≤ 3 := by
      have h1 : Ua = Submodule.span (ZMod 2) {a.1} ⊔ Submodule.span (ZMod 2) {a.2.1} ⊔
          Submodule.span (ZMod 2) {a.2.2} := by
        simp only [Ua, Set.insert_eq, Submodule.span_union, sup_assoc]
      have hs : ∀ x : Vec (2 * k),
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x} : Set (Vec (2 * k)))) ≤ 1 := by
        intro x; by_cases h0 : x = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton h0).le
      have hm1 := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) ({a.1} : Set (Vec (2 * k))))
        (Submodule.span (ZMod 2) ({a.2.1} : Set (Vec (2 * k))))
      have hm2 := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) ({a.1} : Set (Vec (2 * k))) ⊔
          Submodule.span (ZMod 2) ({a.2.1} : Set (Vec (2 * k))))
        (Submodule.span (ZMod 2) ({a.2.2} : Set (Vec (2 * k))))
      rw [h1]; have := hs a.1; have := hs a.2.1; have := hs a.2.2; omega
    have hterm : ∀ b : T,
        (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) =
          (2 : ℝ)⁻¹ ^ (k * ((dPair a b - dSpan a) + dSpan b)) := by
      intro b
      dsimp only [w]
      have hle : dSpan a ≤ dPair a b := Submodule.finrank_mono le_sup_left
      rw [mul_div_assoc', ← pow_add, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ)⁻¹ (by norm_num) (by
        exact le_trans (Nat.mul_le_mul_left k hle) (Nat.le_add_right _ _))]
      congr 1
      have : k * dSpan a ≤ k * dPair a b := Nat.mul_le_mul_left k hle
      rw [mul_add, Nat.mul_sub_left_distrib]
      omega
    simp_rw [hterm]
    exact weighted_schur_triple_sum_le hk Ua hUa
  calc (2 : ℝ)⁻¹ ^ (3 * k) *
        ((#(subspacesOfDim (2 * k) k) : ℝ)⁻¹ *
          ∑ B ∈ subspacesOfDim (2 * k) k, ∑ a : T, ∑ b : T,
            if (a.1 ∈ B ∧ a.2.1 ∈ B ∧ a.2.2 ∈ B) ∧ (b.1 ∈ B ∧ b.2.1 ∈ B ∧ b.2.2 ∈ B)
            then (inner ℂ (v a) (v b)).re else 0)
      ≤ (2 : ℝ)⁻¹ ^ (3 * k) *
          ∑ a : T, ‖v a‖ ^ 2 * ∑ b : T, (2 : ℝ)⁻¹ ^ (k * dPair a b) * (w b / w a) :=
        mul_le_mul_of_nonneg_left (hswap.trans hamgm) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ (3 * k) * ∑ a : T, ‖v a‖ ^ 2 * 32 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
    _ = 32 * (2 : ℝ)⁻¹ ^ (3 * k) * ∑ a : T, ‖v a‖ ^ 2 := by rw [← sum_mul]; ring
    _ ≤ 32 * (2 : ℝ)⁻¹ ^ (3 * k) * (2 : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hv_sum (by positivity)
    _ = 32 * (2 : ℝ)⁻¹ ^ k := by
        rw [show 3 * k = k + 2 * k by omega, pow_add, mul_assoc]
        congr 1
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

/-! ### Relative `(C, D)`-sandwiched no-cloning -/

/-- Split `Vec (2 * d)` into `(Vec (d - k), Vec (2 * k), Vec (d - k))` when `k ≤ d`. -/
private def splitVecEquiv {d k : ℕ} (hkd : k ≤ d) :
    Vec (2 * d) ≃ Vec (d - k) × Vec (2 * k) × Vec (d - k) where
  toFun x :=
    (fun i => x ⟨i.1, by omega⟩,
     fun j => x ⟨(d - k) + j.1, by omega⟩,
     fun l => x ⟨(d + k) + l.1, by omega⟩)
  invFun t i :=
    if h1 : i.1 < d - k then t.1 ⟨i.1, h1⟩
    else if h2 : i.1 < d + k then t.2.1 ⟨i.1 - (d - k), by omega⟩
    else t.2.2 ⟨i.1 - (d + k), by have := i.isLt; omega⟩
  left_inv x := by
    ext i
    dsimp
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := by
    rintro ⟨u, v, w⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [i.2]
    · ext j
      have h1 : ¬ (d - k) + j.1 < d - k := by omega
      have h2 : (d - k) + j.1 < d + k := by have := j.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · ext l
      have h1 : ¬ (d + k) + l.1 < d - k := by omega
      have h2 : ¬ (d + k) + l.1 < d + k := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Lift a `k`-subspace `B ≤ ℤ₂^{2k}` to the `d`-subspace `Vec (d-k) × B × {0}` inside
`ℤ₂^{2d}` sandwiched between `stdCoordSubspace (2*d) (d-k)` and `stdCoordSubspace (2*d) (d+k)`. -/
private def liftMiddleSubspace {d k : ℕ} (hkd : k ≤ d) (B : SubspaceZ2 (2 * k)) :
    SubspaceZ2 (2 * d) where
  carrier := {x : Vec (2 * d) |
    (splitVecEquiv hkd x).2.1 ∈ B ∧ (splitVecEquiv hkd x).2.2 = 0}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · have hadd : (splitVecEquiv hkd (x + y)).2.1 =
          (splitVecEquiv hkd x).2.1 + (splitVecEquiv hkd y).2.1 := by ext j; rfl
      rw [hadd]; exact B.add_mem hx.1 hy.1
    · ext l; change x _ + y _ = 0
      have h1 := congrFun hx.2 l; have h2 := congrFun hy.2 l
      change x _ = 0 at h1; change y _ = 0 at h2; simp [h1, h2]
  zero_mem' := ⟨B.zero_mem, rfl⟩
  smul_mem' c {x} hx := by
    refine ⟨?_, ?_⟩
    · have hsm : (splitVecEquiv hkd (c • x)).2.1 = c • (splitVecEquiv hkd x).2.1 := by ext j; rfl
      rw [hsm]; exact B.smul_mem c hx.1
    · ext l; change c * x _ = 0
      have h1 := congrFun hx.2 l; change x _ = 0 at h1; simp [h1]

private theorem finrank_liftMiddleSubspace {d k : ℕ} (hkd : k ≤ d) (B : SubspaceZ2 (2 * k)) :
    Module.finrank (ZMod 2) (liftMiddleSubspace hkd B) =
      (d - k) + Module.finrank (ZMod 2) B := by
  let e : (Vec (d - k) × B) ≃ₗ[ZMod 2] liftMiddleSubspace hkd B :=
    { toFun := fun p =>
        ⟨(splitVecEquiv hkd).symm (p.1, p.2.1, 0), by
          change ((splitVecEquiv hkd ((splitVecEquiv hkd).symm (p.1, p.2.1, 0))).2.1 ∈ B ∧
            (splitVecEquiv hkd ((splitVecEquiv hkd).symm (p.1, p.2.1, 0))).2.2 = 0)
          rw [Equiv.apply_symm_apply]; exact ⟨p.2.2, rfl⟩⟩
      invFun := fun x =>
        ((splitVecEquiv hkd x.1).1, ⟨(splitVecEquiv hkd x.1).2.1, x.2.1⟩)
      map_add' := fun p q => by
        apply Subtype.ext; ext i
        simp only [Submodule.coe_add, Pi.add_apply, splitVecEquiv, Equiv.coe_fn_symm_mk]
        split_ifs <;> simp
      map_smul' := fun c p => by
        apply Subtype.ext; ext i
        simp only [SetLike.val_smul, Pi.smul_apply, splitVecEquiv, Equiv.coe_fn_symm_mk,
          RingHom.id_apply]
        split_ifs <;> simp
      left_inv := fun ⟨u, ⟨v, hv⟩⟩ =>
        Prod.ext (by simp) (Subtype.ext (by simp))
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have h0 : ((splitVecEquiv hkd x).1, (splitVecEquiv hkd x).2.1, (0 : Vec (d - k))) =
            splitVecEquiv hkd x := by rw [← hx.2]
        change (splitVecEquiv hkd).symm _ = x
        rw [h0, Equiv.symm_apply_apply] }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- **Relative `(C, D)`-sandwiched no-cloning**: conditioned on `C, D ≤ ℤ₂^{2d}` with
`dim C = dim D = d + k` and `D⊥ ≤ C` (`k ≥ 6`, `k ≤ d`), any linear contraction
`V : ℂ^{2^{2d}} → ℂ^{2^{2d}} ⊗ ℂ^{2^{2d}} ⊗ ℂ^W` has average two-copy acceptance probability at
most `32 · 2^{-k}` over all `d`-subspaces `A` with `D⊥ ≤ A ≤ C`. -/
theorem no_cloning_relative_subspace_avg {d k : ℕ} (hk : 6 ≤ k) (hkd : k ≤ d)
    {W : Type*} [Fintype W] {C D : SubspaceZ2 (2 * d)}
    [DecidablePred (fun A => orthComplement D ≤ A ∧ A ≤ C)]
    (hC : Module.finrank (ZMod 2) C = d + k)
    (hD : Module.finrank (ZMod 2) D = d + k)
    (hDC : orthComplement D ≤ C)
    (V : EuclideanSpace ℂ (Vec (2 * d)) →ₗ[ℂ]
      EuclideanSpace ℂ (Vec (2 * d) × Vec (2 * d) × W))
    (hV : ∀ ψ, ‖V ψ‖ ≤ ‖ψ‖) :
    (#((subspacesOfDim (2 * d) d).filter (fun A => orthComplement D ≤ A ∧ A ≤ C)) : ℝ)⁻¹ *
        ∑ A ∈ (subspacesOfDim (2 * d) d).filter (fun A => orthComplement D ≤ A ∧ A ≤ C),
          twoCopyAcceptProb A (V (subspaceState A)) ≤
      32 * (2 : ℝ)⁻¹ ^ k := by
  classical
  have hDperp : Module.finrank (ZMod 2) (orthComplement D) = d - k := by
    have := finrank_add_finrank_orthComplement D; omega
  obtain ⟨M, hML, hMC⟩ := exists_gl_mapSubspace_flag (n := 2 * d) (a := d - k) (b := d + k)
    (by omega) (by omega) hDperp hC hDC
  set F := (subspacesOfDim (2 * d) d).filter (fun A => orthComplement D ≤ A ∧ A ≤ C)
  let φ : SubspaceZ2 (2 * k) → SubspaceZ2 (2 * d) := fun B =>
    mapSubspace M (liftMiddleSubspace hkd B)
  have hφ_mem : ∀ B ∈ subspacesOfDim (2 * k) k, φ B ∈ F := by
    intro B hB
    have hdimB : Module.finrank (ZMod 2) B = k := mem_subspacesOfDim.mp hB
    refine mem_filter.mpr ⟨mem_subspacesOfDim.mpr ?_, ?_, ?_⟩
    · rw [finrank_mapSubspace, finrank_liftMiddleSubspace, hdimB]; omega
    · rw [← hML]
      intro x hx
      rw [mem_mapSubspace_iff] at hx ⊢
      refine ⟨?_, ?_⟩
      · have h0 : (splitVecEquiv hkd ((M⁻¹).val *ᵥ x)).2.1 = 0 := by
          ext j; exact mem_stdCoordSubspace_iff.mp hx ⟨(d - k) + j.1, by have := j.isLt; omega⟩
            (by dsimp; omega)
        rw [h0]; exact B.zero_mem
      · ext l; exact mem_stdCoordSubspace_iff.mp hx ⟨(d + k) + l.1, by have := l.isLt; omega⟩
          (by dsimp; omega)
    · rw [← hMC]
      intro x hx
      rw [mem_mapSubspace_iff] at hx ⊢
      rw [mem_stdCoordSubspace_iff]
      intro i hi
      have hiLt := i.isLt
      have h0 := congrFun hx.2 ⟨i.1 - (d + k), by omega⟩
      have hidx : (⟨(d + k) + (i.1 - (d + k)), by omega⟩ : Fin (2 * d)) = i :=
        Fin.ext (by dsimp; omega)
      simpa [splitVecEquiv, hidx] using h0
  have hφ_inj : ∀ B₁ ∈ subspacesOfDim (2 * k) k, ∀ B₂ ∈ subspacesOfDim (2 * k) k,
      φ B₁ = φ B₂ → B₁ = B₂ := by
    intro B₁ _ B₂ _ h
    have h' : liftMiddleSubspace hkd B₁ = liftMiddleSubspace hkd B₂ := by
      have := congrArg (mapSubspace M⁻¹) h
      simpa [φ, ← mapSubspace_mul] using this
    ext v
    have hv := congrArg (fun S : SubspaceZ2 (2 * d) => (splitVecEquiv hkd).symm (0, v, 0) ∈ S) h'
    simpa [liftMiddleSubspace, Equiv.apply_symm_apply] using eq_iff_iff.mp hv
  have hφ_surj : ∀ A ∈ F, ∃ B, ∃ (_ : B ∈ subspacesOfDim (2 * k) k), φ B = A := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAdim, hDA, hAC⟩
    set A' := mapSubspace M⁻¹ A
    have hL' : stdCoordSubspace (2 * d) (d - k) ≤ A' := by
      intro x hx
      rw [mem_mapSubspace_iff, inv_inv]
      apply hDA
      rw [← hML, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hx
    have hC' : A' ≤ stdCoordSubspace (2 * d) (d + k) := by
      intro x hx
      have hxC : M.val *ᵥ x ∈ C := hAC ((mem_mapSubspace_iff M⁻¹ A x).mp hx |> fun h => by
        simpa [inv_inv] using h)
      rw [← hMC, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec] at hxC
      exact hxC
    let B : SubspaceZ2 (2 * k) :=
      { carrier := {v : Vec (2 * k) | (splitVecEquiv hkd).symm (0, v, 0) ∈ A'}
        add_mem' := fun {u v} hu hv => by
          change (splitVecEquiv hkd).symm (0, u + v, 0) ∈ A'
          have hadd : (splitVecEquiv hkd).symm (0, u + v, 0) =
              (splitVecEquiv hkd).symm (0, u, 0) + (splitVecEquiv hkd).symm (0, v, 0) := by
            ext i; simp only [splitVecEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply]
            split_ifs <;> simp
          rw [hadd]; exact A'.add_mem hu hv
        zero_mem' := by
          change (splitVecEquiv hkd).symm (0, (0 : Vec (2 * k)), 0) ∈ A'
          have h0 : (splitVecEquiv hkd).symm (0, (0 : Vec (2 * k)), 0) = 0 := by
            ext i; simp only [splitVecEquiv, Equiv.coe_fn_symm_mk, Pi.zero_apply]; split_ifs <;> rfl
          rw [h0]; exact A'.zero_mem
        smul_mem' := fun c {v} hv => by
          change (splitVecEquiv hkd).symm (0, c • v, 0) ∈ A'
          have hsm : (splitVecEquiv hkd).symm (0, c • v, 0) =
              c • (splitVecEquiv hkd).symm (0, v, 0) := by
            ext i; simp only [splitVecEquiv, Equiv.coe_fn_symm_mk, Pi.smul_apply]
            split_ifs <;> simp
          rw [hsm]; exact A'.smul_mem c hv }
    have hA'_eq : liftMiddleSubspace hkd B = A' := by
      ext x
      set x₁ := (splitVecEquiv hkd).symm ((splitVecEquiv hkd x).1, 0, 0)
      set x₂ := (splitVecEquiv hkd).symm (0, (splitVecEquiv hkd x).2.1, 0)
      set x₃ := (splitVecEquiv hkd).symm (0, 0, (splitVecEquiv hkd x).2.2)
      have hdecomp : x = x₁ + x₂ + x₃ := by
        ext i; simp only [x₁, x₂, x₃, splitVecEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
          Pi.add_apply]
        have hi := i.isLt
        split_ifs with h1 h2
        · simp
        · have hidx : (⟨(d - k) + (i.1 - (d - k)), by omega⟩ : Fin (2 * d)) = i :=
            Fin.ext (by dsimp; omega)
          simp [hidx]
        · have hidx : (⟨(d + k) + (i.1 - (d + k)), by omega⟩ : Fin (2 * d)) = i :=
            Fin.ext (by dsimp; omega)
          simp [hidx]
      have hfirst : x₁ ∈ A' := by
        apply hL'
        rw [mem_stdCoordSubspace_iff]
        intro i hi
        simp [x₁, splitVecEquiv, Nat.not_lt.mpr hi]
      constructor
      · intro hx
        have hthird : x₃ = 0 := by
          dsimp only [x₃]; rw [hx.2]
          ext i; simp only [splitVecEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
        rw [hdecomp, hthird, add_zero]
        exact A'.add_mem hfirst hx.1
      · intro hx
        have hlast : (splitVecEquiv hkd x).2.2 = 0 := by
          ext l
          exact mem_stdCoordSubspace_iff.mp (hC' hx)
            ⟨(d + k) + l.1, by have := l.isLt; omega⟩ (by dsimp; omega)
        have hthird : x₃ = 0 := by
          dsimp only [x₃]; rw [hlast]
          ext i; simp only [splitVecEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
        refine ⟨?_, hlast⟩
        have heq : x₂ = x + x₁ := by
          rw [hdecomp, hthird, add_zero]
          ext i
          have h2 : ∀ a b : ZMod 2, b = a + b + a := fun a b => by
            rw [add_comm a b, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          exact h2 (x₁ i) (x₂ i)
        change x₂ ∈ A'
        rw [heq]; exact A'.add_mem hx hfirst
    have hdimB : Module.finrank (ZMod 2) B = k := by
      have h1 := finrank_liftMiddleSubspace hkd B
      rw [hA'_eq, finrank_mapSubspace, mem_subspacesOfDim.mp hAdim] at h1
      omega
    refine ⟨B, mem_subspacesOfDim.mpr hdimB, ?_⟩
    simp only [φ, hA'_eq, A', ← mapSubspace_mul, mul_inv_cancel, mapSubspace_one]
  let c0 : ℂ := (((Real.sqrt (2 ^ (d - k)))⁻¹ : ℝ) : ℂ)
  let Emid0 : EuclideanSpace ℂ (Vec (2 * k)) →ₗ[ℂ] EuclideanSpace ℂ (Vec (2 * d)) :=
    { toFun := fun ψ => WithLp.toLp 2 fun x =>
        if (splitVecEquiv hkd x).2.2 = 0 then c0 * ψ.ofLp (splitVecEquiv hkd x).2.1 else 0
      map_add' := fun ψ₁ ψ₂ => by
        ext x
        simp only [PiLp.add_apply]
        split_ifs <;> simp [mul_add]
      map_smul' := fun c ψ => by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> [ring; simp] }
  let Emid : EuclideanSpace ℂ (Vec (2 * k)) →ₗ[ℂ] EuclideanSpace ℂ (Vec (2 * d)) :=
    (matrixUnitary M).toLinearMap.comp Emid0
  have hEmid_norm : ∀ ψ, ‖Emid ψ‖ = ‖ψ‖ := by
    intro ψ
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖matrixUnitary M (Emid0 ψ)‖ ^ 2 = ‖ψ‖ ^ 2
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_equiv (splitVecEquiv hkd) (fun x => ‖(Emid0 ψ).ofLp x‖ ^ 2)
      (fun t => ‖if t.2.2 = 0 then c0 * ψ.ofLp t.2.1 else 0‖ ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Vec (d - k), ∀ v : Vec (2 * k),
        ∑ w : Vec (d - k), ‖if w = 0 then c0 * ψ.ofLp v else 0‖ ^ 2 =
          ((2 : ℝ) ^ (d - k))⁻¹ * ‖ψ.ofLp v‖ ^ 2 := by
      intro u v
      rw [sum_eq_single (0 : Vec (d - k)) (fun w _ hw => by simp [hw]) (by simp)]
      simp only [↓reduceIte, norm_mul, mul_pow, c0, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ (d - k) by positivity)]
    have hsum_inner : ∑ u : Vec (d - k), ∑ v : Vec (2 * k), ∑ w : Vec (d - k),
        ‖if w = 0 then c0 * ψ.ofLp v else 0‖ ^ 2 =
        ∑ _u : Vec (d - k), ∑ v : Vec (2 * k), ((2 : ℝ) ^ (d - k))⁻¹ * ‖ψ.ofLp v‖ ^ 2 :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => hinner u v
    rw [hsum_inner]
    simp only [← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    have hpow : (((2 ^ (d - k) : ℕ) : ℝ) * ((2 : ℝ) ^ (d - k))⁻¹) = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (d - k))⁻¹, hpow, one_mul]
  have hEmid_state : ∀ B ∈ subspacesOfDim (2 * k) k,
      Emid (subspaceState B) = subspaceState (φ B) := by
    intro B hB
    have hdimB : Module.finrank (ZMod 2) B = k := mem_subspacesOfDim.mp hB
    rw [show φ B = mapSubspace M (liftMiddleSubspace hkd B) from rfl,
      ← matrixUnitary_subspaceState]
    change matrixUnitary M (Emid0 (subspaceState B)) = matrixUnitary M _
    congr 1
    ext x
    simp only [Emid0, LinearMap.coe_mk, AddHom.coe_mk, subspaceState_apply,
      finrank_liftMiddleSubspace, hdimB]
    have hmem : x ∈ liftMiddleSubspace hkd B ↔
        (splitVecEquiv hkd x).2.1 ∈ B ∧ (splitVecEquiv hkd x).2.2 = 0 := Iff.rfl
    rw [hmem]
    by_cases h1 : (splitVecEquiv hkd x).2.1 ∈ B <;> by_cases h2 : (splitVecEquiv hkd x).2.2 = 0
    · simp only [h1, h2, ↓reduceIte, and_self, c0, ← Complex.ofReal_mul]
      congr 1
      rw [pow_add, Real.sqrt_mul (by positivity), mul_inv]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  let Pmid : EuclideanSpace ℂ (Vec (2 * d) × Vec (2 * d) × W) →ₗ[ℂ]
      EuclideanSpace ℂ (Vec (2 * k) × Vec (2 * k) × W) :=
    { toFun := fun Φ => WithLp.toLp 2 fun q =>
        c0 * c0 * ∑ u₁ : Vec (d - k), ∑ u₂ : Vec (d - k),
          Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                  M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)
      map_add' := fun Φ₁ Φ₂ => by
        ext ⟨x, y, w⟩
        simp only [PiLp.add_apply, sum_add_distrib, mul_add]
      map_smul' := fun c Φ => by
        ext ⟨x, y, w⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_sum]; ring }
  have hPmid_norm : ∀ Φ, ‖Pmid Φ‖ ≤ ‖Φ‖ := by
    intro Φ
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL : ∑ q : Vec (2 * k) × Vec (2 * k) × W, ‖(Pmid Φ).ofLp q‖ ^ 2 ≤
        ∑ q : Vec (2 * k) × Vec (2 * k) × W, ∑ u₁ : Vec (d - k), ∑ u₂ : Vec (d - k),
          ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                   M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)‖ ^ 2 := by
      refine sum_le_sum fun q _ => ?_
      change ‖c0 * c0 * ∑ u₁, ∑ u₂, _‖ ^ 2 ≤ _
      rw [norm_mul, mul_pow]
      have hc0 : ‖c0 * c0‖ ^ 2 = (((2 : ℝ) ^ (d - k)) * ((2 : ℝ) ^ (d - k)))⁻¹ := by
        simp only [c0, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ (d - k) by positivity), mul_inv]
      rw [hc0]
      have hcs := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Vec (d - k) × Vec (d - k))))
        (f := fun u => ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u.1, q.1, 0),
                                M.val *ᵥ (splitVecEquiv hkd).symm (u.2, q.2.1, 0), q.2.2)‖)
      have htri : ‖∑ u₁ : Vec (d - k), ∑ u₂ : Vec (d - k),
            Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                    M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)‖ ≤
          ∑ u : Vec (d - k) × Vec (d - k),
            ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u.1, q.1, 0),
                     M.val *ᵥ (splitVecEquiv hkd).symm (u.2, q.2.1, 0), q.2.2)‖ := by
        rw [Fintype.sum_prod_type]
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      have hsq_tri := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).mpr htri
      have hcard : (#(Finset.univ : Finset (Vec (d - k) × Vec (d - k))) : ℝ) =
          (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (d - k) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        norm_cast
      rw [hcard] at hcs
      have hprod_eq : ∑ u : Vec (d - k) × Vec (d - k),
            ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u.1, q.1, 0),
                     M.val *ᵥ (splitVecEquiv hkd).symm (u.2, q.2.1, 0), q.2.2)‖ ^ 2 =
          ∑ u₁ : Vec (d - k), ∑ u₂ : Vec (d - k),
            ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                     M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)‖ ^ 2 :=
        Fintype.sum_prod_type _
      rw [hprod_eq] at hcs
      calc (((2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (d - k))⁻¹) *
              ‖∑ u₁, ∑ u₂, Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)‖ ^ 2
          ≤ (((2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (d - k))⁻¹) *
              (((2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (d - k)) *
                ∑ u₁, ∑ u₂, ‖Φ.ofLp (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
                  M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsq_tri.trans hcs) (by positivity)
        _ = _ := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine hL.trans ?_
    let eM : Vec (2 * d) ≃ Vec (d - k) × Vec (2 * k) × Vec (d - k) :=
      { toFun := fun x => splitVecEquiv hkd ((M⁻¹).val *ᵥ x)
        invFun := fun t => M.val *ᵥ (splitVecEquiv hkd).symm t
        left_inv := fun x => by simp [mulVec_mulVec]
        right_inv := fun t => by simp [mulVec_mulVec] }
    let eAll : (Vec (2 * d) × Vec (2 * d) × W) ≃
        ((Vec (2 * k) × Vec (2 * k) × W) × (Vec (d - k) × Vec (d - k)) ×
          (Vec (d - k) × Vec (d - k))) :=
      { toFun := fun p =>
          (((eM p.1).2.1, (eM p.2.1).2.1, p.2.2),
           ((eM p.1).1, (eM p.2.1).1),
           ((eM p.1).2.2, (eM p.2.1).2.2))
        invFun := fun r =>
          (eM.symm (r.2.1.1, r.1.1, r.2.2.1), eM.symm (r.2.1.2, r.1.2.1, r.2.2.2), r.1.2.2)
        left_inv := fun ⟨x, y, w⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · exact eM.symm_apply_apply x
          · exact eM.symm_apply_apply y
        right_inv := fun ⟨⟨x₂, y₂, w⟩, ⟨u₁, u₂⟩, ⟨l₁, l₂⟩⟩ => by
          simp only [Equiv.apply_symm_apply] }
    rw [Fintype.sum_equiv eAll (fun p => ‖Φ.ofLp p‖ ^ 2)
      (fun r => ‖Φ.ofLp (eAll.symm r)‖ ^ 2) (fun p => by simp)]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_le_sum fun q _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_le_sum fun u₁ _ => ?_
    refine sum_le_sum fun u₂ _ => ?_
    have h0 : (M.val *ᵥ (splitVecEquiv hkd).symm (u₁, q.1, 0),
        M.val *ᵥ (splitVecEquiv hkd).symm (u₂, q.2.1, 0), q.2.2) =
        eAll.symm (q, (u₁, u₂), (0, 0)) := rfl
    rw [h0]
    exact single_le_sum
      (f := fun l : Vec (d - k) × Vec (d - k) => ‖Φ.ofLp (eAll.symm (q, (u₁, u₂), l))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ ((0 : Vec (d - k)), (0 : Vec (d - k))))
  have hPmid_prob : ∀ B ∈ subspacesOfDim (2 * k) k, ∀ Φ,
      twoCopyAcceptProb (φ B) Φ = twoCopyAcceptProb B (Pmid Φ) := by
    intro B hB Φ
    rw [twoCopyAcceptProb_eq_sum_w, twoCopyAcceptProb_eq_sum_w]
    refine sum_congr rfl fun w _ => ?_
    congr 2
    let eM : Vec (2 * d) ≃ Vec (d - k) × Vec (2 * k) × Vec (d - k) :=
      { toFun := fun x => splitVecEquiv hkd ((M⁻¹).val *ᵥ x)
        invFun := fun t => M.val *ᵥ (splitVecEquiv hkd).symm t
        left_inv := fun x => by simp [mulVec_mulVec]
        right_inv := fun t => by simp [mulVec_mulVec] }
    rw [Fintype.sum_equiv eM
      (fun x => ∑ y : Vec (2 * d),
        star ((subspaceState (φ B)).ofLp x * (subspaceState (φ B)).ofLp y) * Φ.ofLp (x, y, w))
      (fun t₁ => ∑ y : Vec (2 * d),
        star ((subspaceState (φ B)).ofLp (eM.symm t₁) * (subspaceState (φ B)).ofLp y) *
          Φ.ofLp (eM.symm t₁, y, w))
      (fun x => by simp)]
    have hinner : ∀ t₁, ∑ y : Vec (2 * d),
        star ((subspaceState (φ B)).ofLp (eM.symm t₁) * (subspaceState (φ B)).ofLp y) *
          Φ.ofLp (eM.symm t₁, y, w) =
        ∑ t₂, star ((subspaceState (φ B)).ofLp (eM.symm t₁) *
          (subspaceState (φ B)).ofLp (eM.symm t₂)) *
          Φ.ofLp (eM.symm t₁, eM.symm t₂, w) := fun t₁ =>
      Fintype.sum_equiv eM _ _ (fun y => by simp)
    simp_rw [hinner]
    have hval : ∀ t : Vec (d - k) × Vec (2 * k) × Vec (d - k),
        (subspaceState (φ B)).ofLp (eM.symm t) =
          if t.2.2 = 0 then c0 * (subspaceState B).ofLp t.2.1 else 0 := by
      intro t
      rw [← hEmid_state B hB]
      change (matrixUnitary M (Emid0 (subspaceState B))).ofLp
        (M.val *ᵥ (splitVecEquiv hkd).symm t) = _
      rw [matrixUnitary_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]
      change (if (splitVecEquiv hkd ((splitVecEquiv hkd).symm t)).2.2 = 0 then
          c0 * (subspaceState B).ofLp (splitVecEquiv hkd ((splitVecEquiv hkd).symm t)).2.1
        else 0) = _
      rw [Equiv.apply_symm_apply]
    simp_rw [hval]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h0_sum : ∀ u₁ : Vec (d - k), ∀ x₂ : Vec (2 * k),
        ∑ l₁ : Vec (d - k), ∑ u₂ : Vec (d - k), ∑ y₂ : Vec (2 * k), ∑ l₂ : Vec (d - k),
          star ((if l₁ = 0 then c0 * (subspaceState B).ofLp x₂ else 0) *
                (if l₂ = 0 then c0 * (subspaceState B).ofLp y₂ else 0)) *
            Φ.ofLp (eM.symm (u₁, x₂, l₁), eM.symm (u₂, y₂, l₂), w) =
        ∑ u₂ : Vec (d - k), ∑ y₂ : Vec (2 * k),
          star ((c0 * (subspaceState B).ofLp x₂) * (c0 * (subspaceState B).ofLp y₂)) *
            Φ.ofLp (eM.symm (u₁, x₂, 0), eM.symm (u₂, y₂, 0), w) := by
      intro u₁ x₂
      rw [sum_eq_single (0 : Vec (d - k)) (fun l₁ _ hl₁ => by simp [hl₁]) (by simp)]
      refine sum_congr rfl fun u₂ _ => sum_congr rfl fun y₂ _ => ?_
      rw [sum_eq_single (0 : Vec (d - k)) (fun l₂ _ hl₂ => by simp [hl₂]) (by simp)]
      simp
    simp_rw [h0_sum]
    have hrearr : ∑ u₁ : Vec (d - k), ∑ x₂ : Vec (2 * k), ∑ u₂ : Vec (d - k), ∑ y₂ : Vec (2 * k),
          star ((c0 * (subspaceState B).ofLp x₂) * (c0 * (subspaceState B).ofLp y₂)) *
            Φ.ofLp (eM.symm (u₁, x₂, 0), eM.symm (u₂, y₂, 0), w) =
        ∑ x₂ : Vec (2 * k), ∑ y₂ : Vec (2 * k),
          star ((subspaceState B).ofLp x₂ * (subspaceState B).ofLp y₂) *
            (c0 * c0 * ∑ u₁ : Vec (d - k), ∑ u₂ : Vec (d - k),
              Φ.ofLp (eM.symm (u₁, x₂, 0), eM.symm (u₂, y₂, 0), w)) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x₂ _ => ?_
      have hswap_inner : ∀ u₁ : Vec (d - k),
          ∑ u₂ : Vec (d - k), ∑ y₂ : Vec (2 * k),
            star ((c0 * (subspaceState B).ofLp x₂) * (c0 * (subspaceState B).ofLp y₂)) *
              Φ.ofLp (eM.symm (u₁, x₂, 0), eM.symm (u₂, y₂, 0), w) =
          ∑ y₂ : Vec (2 * k), ∑ u₂ : Vec (d - k),
            star ((c0 * (subspaceState B).ofLp x₂) * (c0 * (subspaceState B).ofLp y₂)) *
              Φ.ofLp (eM.symm (u₁, x₂, 0), eM.symm (u₂, y₂, 0), w) := fun _ => Finset.sum_comm
      simp_rw [hswap_inner]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y₂ _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => ?_
      have hc0_star : star c0 = c0 := by simp [c0]
      simp only [star_mul, hc0_star]
      ring
    exact hrearr
  let Vred : EuclideanSpace ℂ (Vec (2 * k)) →ₗ[ℂ]
      EuclideanSpace ℂ (Vec (2 * k) × Vec (2 * k) × W) := Pmid.comp (V.comp Emid)
  have hVred : ∀ ψ, ‖Vred ψ‖ ≤ ‖ψ‖ := fun ψ =>
    (hPmid_norm _).trans ((hV _).trans_eq (hEmid_norm ψ))
  have hcard_eq : #F = #(subspacesOfDim (2 * k) k) :=
    (Finset.card_bij (fun B _ => φ B) hφ_mem hφ_inj hφ_surj).symm
  have hsum_eq : ∑ A ∈ F, twoCopyAcceptProb A (V (subspaceState A)) =
      ∑ B ∈ subspacesOfDim (2 * k) k, twoCopyAcceptProb B (Vred (subspaceState B)) := by
    symm
    refine Finset.sum_bij (fun B _ => φ B) hφ_mem hφ_inj hφ_surj fun B hB => ?_
    change twoCopyAcceptProb B (Pmid (V (Emid (subspaceState B)))) = _
    rw [hEmid_state B hB, ← hPmid_prob B hB]
  rw [hcard_eq, hsum_eq]
  exact no_cloning_subspace_avg hk Vred hVred

end Papers.arxiv_2110_09733
