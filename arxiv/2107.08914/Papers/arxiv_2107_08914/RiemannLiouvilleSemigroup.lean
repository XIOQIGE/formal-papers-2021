module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08914.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Partial Semigroup Property of Riemann–Liouville Fractional Differential Operators

Formalizes Subsection 3.1 of N. D. Cong (`arXiv:2107.08914`), establishing the partial semigroup
properties of the Riemann–Liouville fractional differential operator ${}^{RL}D_a^\alpha$ on
continuous Banach-space-valued functions over $[a, b]$ as well as sharpness counterexamples
showing where continuous or $L^1$ Riemann–Liouville differentiability fails.

## Main declarations

- `Papers.arxiv_2107_08914.thm_RL1_part1`,
  `Papers.arxiv_2107_08914.thm_RL1_part1_iii`,
  `Papers.arxiv_2107_08914.thm_RL1_part2`: partial semigroup property for orders in $(0, 1]$ and
  its converse composition theorem.
- `Papers.arxiv_2107_08914.thm_RL2_part1`, `Papers.arxiv_2107_08914.thm_RL2_part2`:
  higher-order partial semigroup property for $\alpha > 1$ (integer-gap and sub-unit-remainder
  regimes).
- `Papers.arxiv_2107_08914.prp_RL3_i`, `Papers.arxiv_2107_08914.prp_RL3_ii`: sharpness
  counterexamples $(t - a)^{\alpha - \lfloor \alpha \rfloor}$ outside the partial semigroup
  regimes.
- `Papers.arxiv_2107_08914.rem_RL_left_eq_zero`: left-endpoint vanishing $f(a) = 0$ for
  continuously RL $\alpha$-differentiable functions with $0 < \alpha < 1$.

## Source correspondence

* `main.tex` (`arXiv:2107.08914`, Subsection 3.1):
  - Theorem 3 (`\label{thm.RL1}`) Part I(i)-(ii): `thm_RL1_part1`.
  - Theorem 3 (`\label{thm.RL1}`) Part I(iii): `thm_RL1_part1_iii`.
  - Theorem 3 (`\label{thm.RL1}`) Part II: `thm_RL1_part2`.
  - Theorem 4 (`\label{thm.RL2}`) (i)-(ii): `thm_RL2_part1`, `thm_RL2_part2`.
  - Proposition 5 (`\label{prp.RL3}`) (i)-(ii): `prp_RL3_i`, `prp_RL3_ii`.
  - Remark 6 (`\label{rem.RL}`) (i): `rem_RL_left_eq_zero`.

## Formalization notes

None for Subsection 3.1. (In the proof of Theorem 4(ii), the paper writes
$\alpha_2 < \alpha_1$ where $\alpha_2 = \beta + \gamma \le \alpha_1$ also includes the endpoint
$\beta + \gamma = \alpha - \lfloor \alpha \rfloor$, which holds by Part I.)
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_08914

/-! ### 1. Ceiling, Higher-Derivative, and Order-(0, 1) Helpers -/

private lemma nat_ceil_eq_one_of_pos_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Nat.ceil x = 1 :=
  (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hx0, by simpa using hx1⟩

private lemma nat_ceil_add_natCast {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) :
    Nat.ceil (β + (d : ℝ)) = Nat.ceil β + d := by
  apply le_antisymm
  · refine Nat.ceil_le.mpr ?_
    have hle := Nat.le_ceil β
    push_cast
    linarith
  · set m := Nat.ceil (β + (d : ℝ))
    have hdm : d ≤ m := Nat.le_of_not_lt fun hlt ↦ by
      have h1 : β + (d : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have h2 : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      linarith
    have hβ_le : β ≤ ((m - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdm]
      linarith [Nat.le_ceil (β + (d : ℝ))]
    have hceil_le : Nat.ceil β ≤ m - d := Nat.ceil_le.mpr hβ_le
    omega

private lemma contDiffOn_and_iteratedDerivWithin_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) :
    ∀ (n d : ℕ) {g : ℝ → E}, ContDiffOn ℝ ((n + d : ℕ) : ℕ∞ω) g (Icc a b) →
      ContDiffOn ℝ (d : ℕ∞ω) (iteratedDerivWithin n g (Icc a b)) (Icc a b) ∧
        ∀ x ∈ Icc a b,
          iteratedDerivWithin d (iteratedDerivWithin n g (Icc a b)) (Icc a b) x =
            iteratedDerivWithin (n + d) g (Icc a b) x
  | 0, d, g, hg => by
    rw [iteratedDerivWithin_zero, zero_add]
    exact ⟨by simpa [zero_add] using hg, fun _ _ ↦ rfl⟩
  | n + 1, d, g, hg => by
    have hunique := uniqueDiffOn_Icc hab
    have hdg_cd : ContDiffOn ℝ ((n + d : ℕ) : ℕ∞ω) (derivWithin g (Icc a b)) (Icc a b) := by
      have hg' : ContDiffOn ℝ (((n + d : ℕ) : ℕ∞ω) + 1) g (Icc a b) := by
        simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hg
      exact hg'.derivWithin hunique le_rfl
    obtain ⟨ih_cd, ih_eq⟩ := contDiffOn_and_iteratedDerivWithin_add hab n d hdg_cd
    have hfun : iteratedDerivWithin (n + 1) g (Icc a b) =
        iteratedDerivWithin n (derivWithin g (Icc a b)) (Icc a b) :=
      iteratedDerivWithin_succ'
    rw [hfun]
    refine ⟨ih_cd, fun x hx ↦ ?_⟩
    rw [ih_eq x hx, show n + 1 + d = n + d + 1 by omega, iteratedDerivWithin_succ']

/-! ### 2. Partial Semigroup Property for Riemann–Liouville Operators -/

/-- Partial semigroup property of Riemann–Liouville fractional differential operators for orders
$0 \le \beta < \alpha < 1$: if $f \in C([a, b])$ is continuously RL $\alpha$-differentiable on
$[a, b]$, then $f$ is continuously RL $\beta$-differentiable with $({}^{RL}D_a^\beta f)(a) = 0$,
and ${}^{RL}D_a^\beta f$ is continuously RL $(\alpha - \beta)$-differentiable with
${}^{RL}D_a^{\alpha - \beta}({}^{RL}D_a^\beta f) = {}^{RL}D_a^\alpha f$ on $[a, b]$. -/
theorem thm_RL1_part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α β a b : ℝ} {f : ℝ → E} (hβ0 : 0 ≤ β) (hβα : β < α) (hα1 : α < 1) (hab : a < b)
    (hf : IsContRLDiffOn α a b f) :
    IsContRLDiffOn β a b f ∧
      ContinuousOn (rlDerivWithin β a b f) (Icc a b) ∧
      rlDerivWithin β a b f a = 0 ∧
      IsContRLDiffOn (α - β) a b (rlDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        rlDerivWithin (α - β) a b (rlDerivWithin β a b f) x = rlDerivWithin α a b f x := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ0 hβα
  have hceil_α : Nat.ceil α = 1 := nat_ceil_eq_one_of_pos_le_one hα0 hα1.le
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn
  set g : ℝ → E := rlIntegral (1 - α) a f
  have hg_cd1 : ContDiffOn ℝ 1 g (Icc a b) := by
    simpa [g, hceil_α] using hf.contDiffOn_rlIntegral
  have hga : g a = 0 := rlIntegral_same (sub_pos.mpr hα1) a f
  set dg : ℝ → E := derivWithin g (Icc a b)
  have hαβ_pos : 0 < α - β := sub_pos.mpr hβα
  obtain ⟨hJg_cd1, hJg_der⟩ :=
    derivWithin_rlIntegral_eq_rlIntegral_derivWithin hαβ_pos.le hab hg_cd1 hga
  have hJ_eq : EqOn (rlIntegral (1 - β) a f) (rlIntegral (α - β) a g) (Icc a b) := fun x hx ↦ by
    dsimp only [g]
    rw [rlIntegral_rlIntegral hαβ_pos.le (sub_pos.mpr hα1).le hf_cont hx,
      show (α - β) + (1 - α) = 1 - β by ring]
  have h1β_cd1 : ContDiffOn ℝ 1 (rlIntegral (1 - β) a f) (Icc a b) := hJg_cd1.congr hJ_eq
  have hf1_eq : EqOn (rlDerivWithin β a b f) (rlIntegral (α - β) a dg) (Icc a b) := fun x hx ↦ by
    have hd_eq :
        derivWithin (rlIntegral (1 - β) a f) (Icc a b) x = rlIntegral (α - β) a dg x := by
      rw [derivWithin_congr hJ_eq (hJ_eq hx), hJg_der x hx]
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · rw [rlDerivWithin_zero_order, ← derivWithin_rlIntegral_one hab hf_cont hx]
      simpa using hd_eq
    · have hceil_β : Nat.ceil β = 1 := nat_ceil_eq_one_of_pos_le_one hβ_pos (hβα.trans hα1).le
      rw [rlDerivWithin_def, hceil_β, Nat.cast_one, iteratedDerivWithin_one]
      exact hd_eq
  have hβ_rl : IsContRLDiffOn β a b f := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · exact isContRLDiffOn_zero_iff.mpr hf_cont
    · have hceil_β : Nat.ceil β = 1 := nat_ceil_eq_one_of_pos_le_one hβ_pos (hβα.trans hα1).le
      rw [isContRLDiffOn_iff]
      refine ⟨hβ0, hf_cont, ?_⟩
      simpa [hceil_β] using h1β_cd1
  have hf1_cont : ContinuousOn (rlDerivWithin β a b f) (Icc a b) :=
    hβ_rl.continuousOn_rlDerivWithin hab
  have hf1_a : rlDerivWithin β a b f a = 0 := by
    rw [hf1_eq ⟨le_rfl, hab.le⟩, rlIntegral_same hαβ_pos]
  have hdg_cont : ContinuousOn dg (Icc a b) :=
    hg_cd1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hαβ1 : α - β < 1 := by linarith
  have hceil_αβ : Nat.ceil (α - β) = 1 := nat_ceil_eq_one_of_pos_le_one hαβ_pos hαβ1.le
  have hJ_f1_eq : EqOn (rlIntegral (1 - (α - β)) a (rlDerivWithin β a b f)) g (Icc a b) :=
    fun x hx ↦ by
      rw [rlIntegral_congr (hf1_eq.mono (Icc_subset_Icc_right hx.2)) hx.1,
        rlIntegral_rlIntegral (sub_nonneg.mpr hαβ1.le) hαβ_pos.le hdg_cont hx,
        show 1 - (α - β) + (α - β) = 1 by ring, rlIntegral_one_derivWithin hg_cd1 hx, hga,
        sub_zero]
  have hf1_rl : IsContRLDiffOn (α - β) a b (rlDerivWithin β a b f) := by
    rw [isContRLDiffOn_iff]
    refine ⟨hαβ_pos.le, hf1_cont, ?_⟩
    simpa [hceil_αβ] using hg_cd1.congr hJ_f1_eq
  refine ⟨hβ_rl, hf1_cont, hf1_a, hf1_rl, fun x hx ↦ ?_⟩
  rw [rlDerivWithin_def, hceil_αβ, Nat.cast_one, iteratedDerivWithin_one,
    derivWithin_congr hJ_f1_eq (hJ_f1_eq hx), rlDerivWithin_def, hceil_α, Nat.cast_one,
    iteratedDerivWithin_one]

/-- Endpoint-derivative case of the partial semigroup property: if $f \in C^1([a, b])$ with
$f(a) = 0$ and $0 \le \beta \le 1$, then $f$ is continuously RL $\beta$-differentiable,
${}^{RL}D_a^\beta f$ is continuously RL $(1 - \beta)$-differentiable, and
${}^{RL}D_a^{1 - \beta}({}^{RL}D_a^\beta f) = Df$ on $[a, b]$. -/
theorem thm_RL1_part1_iii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {β a b : ℝ} {f : ℝ → E} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hfa : f a = 0) :
    IsContRLDiffOn β a b f ∧
      ContinuousOn (rlDerivWithin β a b f) (Icc a b) ∧
      IsContRLDiffOn (1 - β) a b (rlDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        rlDerivWithin (1 - β) a b (rlDerivWithin β a b f) x = derivWithin f (Icc a b) x := by
  obtain ⟨hrl, hder⟩ := isContRLDiffOn_of_contDiffOn_one_at_left hβ0 hβ1 hab hf hfa
  have hf1_cont : ContinuousOn (rlDerivWithin β a b f) (Icc a b) :=
    hrl.continuousOn_rlDerivWithin hab
  refine ⟨hrl, hf1_cont, ?_⟩
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hf1_eq : rlDerivWithin 0 a b f = f := by ext x; exact rlDerivWithin_zero_order a b f x
    rw [sub_zero, hf1_eq, isContRLDiffOn_one_iff]
    exact ⟨hf, fun x _ ↦ rlDerivWithin_one a b f x⟩
  · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt
    · rw [sub_self, isContRLDiffOn_zero_iff]
      refine ⟨hf1_cont, fun x _ ↦ ?_⟩
      rw [rlDerivWithin_zero_order, rlDerivWithin_one]
    · have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
      have h1β_lt : 1 - β < 1 := by linarith
      have hceil_1β : Nat.ceil (1 - β) = 1 := nat_ceil_eq_one_of_pos_le_one h1β_pos h1β_lt.le
      have hdf_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
        hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
      have hf1_eq : EqOn (rlDerivWithin β a b f) (rlIntegral (1 - β) a (derivWithin f (Icc a b)))
          (Icc a b) := fun x hx ↦ hder x hx
      have hJ_eq : EqOn (rlIntegral (1 - (1 - β)) a (rlDerivWithin β a b f)) f (Icc a b) :=
        fun x hx ↦ by
          rw [rlIntegral_congr (hf1_eq.mono (Icc_subset_Icc_right hx.2)) hx.1,
            rlIntegral_rlIntegral (sub_nonneg.mpr h1β_lt.le) h1β_pos.le hdf_cont hx,
            show 1 - (1 - β) + (1 - β) = 1 by ring, rlIntegral_one_derivWithin hf hx, hfa,
            sub_zero]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [isContRLDiffOn_iff]
        refine ⟨h1β_pos.le, hf1_cont, ?_⟩
        simpa [hceil_1β] using hf.congr hJ_eq
      · rw [rlDerivWithin_def, hceil_1β, Nat.cast_one, iteratedDerivWithin_one,
          derivWithin_congr hJ_eq (hJ_eq hx)]

/-- Converse partial semigroup property for Riemann–Liouville fractional differential operators:
if $0 < \beta < 1$, $\gamma > 0$, $h$ is continuously RL $\beta$-differentiable on $[a, b]$, and
$h_1 := {}^{RL}D_a^\beta h$ is continuously RL $\gamma$-differentiable on $[a, b]$, then $h$ is
continuously RL $(\beta + \gamma)$-differentiable and
${}^{RL}D_a^\gamma ({}^{RL}D_a^\beta h) = {}^{RL}D_a^{\beta + \gamma} h$ on $[a, b]$. -/
theorem thm_RL1_part2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {β γ a b : ℝ} {h : ℝ → E} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hab : a < b)
    (hh : IsContRLDiffOn β a b h) (hh1 : IsContRLDiffOn γ a b (rlDerivWithin β a b h)) :
    IsContRLDiffOn (β + γ) a b h ∧
      ∀ x ∈ Icc a b,
        rlDerivWithin γ a b (rlDerivWithin β a b h) x = rlDerivWithin (β + γ) a b h x := by
  have hunique := uniqueDiffOn_Icc hab
  have hh_cont : ContinuousOn h (Icc a b) := hh.continuousOn
  have hceil_β : Nat.ceil β = 1 := nat_ceil_eq_one_of_pos_le_one hβ0 hβ1.le
  set g : ℝ → E := rlIntegral (1 - β) a h
  have hg_cd1 : ContDiffOn ℝ 1 g (Icc a b) := by
    simpa [g, hceil_β] using hh.contDiffOn_rlIntegral
  have hga : g a = 0 := rlIntegral_same (sub_pos.mpr hβ1) a h
  set h₁ : ℝ → E := rlDerivWithin β a b h
  have hh1_eq : EqOn (derivWithin g (Icc a b)) h₁ (Icc a b) := fun x _ ↦ by
    dsimp only [h₁, g]
    rw [rlDerivWithin_def, hceil_β, Nat.cast_one, iteratedDerivWithin_one]
  set k : ℕ := Nat.ceil γ
  have hkγ_nn : 0 ≤ (k : ℝ) - γ := sub_nonneg.mpr (Nat.le_ceil γ)
  set G : ℝ → E := rlIntegral ((k : ℝ) - γ) a h₁
  have hG_cdk : ContDiffOn ℝ k G (Icc a b) := hh1.contDiffOn_rlIntegral
  obtain ⟨hJg_cd1, hJg_der⟩ :=
    derivWithin_rlIntegral_eq_rlIntegral_derivWithin hkγ_nn hab hg_cd1 hga
  set F : ℝ → E := rlIntegral (((k + 1 : ℕ) : ℝ) - (β + γ)) a h
  have hFG_eq : EqOn F (rlIntegral ((k : ℝ) - γ) a g) (Icc a b) := fun x hx ↦ by
    dsimp only [F, g]
    rw [rlIntegral_rlIntegral hkγ_nn (sub_pos.mpr hβ1).le hh_cont hx,
      show (k : ℝ) - γ + (1 - β) = ((k + 1 : ℕ) : ℝ) - (β + γ) by push_cast; ring]
  have hF_cd1 : ContDiffOn ℝ 1 F (Icc a b) := hJg_cd1.congr hFG_eq
  have hdF_eq : EqOn (derivWithin F (Icc a b)) G (Icc a b) := fun x hx ↦ by
    rw [derivWithin_congr hFG_eq (hFG_eq hx), hJg_der x hx]
    exact rlIntegral_congr (hh1_eq.mono (Icc_subset_Icc_right hx.2)) hx.1
  have hceil_lo : k ≤ Nat.ceil (β + γ) := Nat.ceil_mono (by linarith)
  have hceil_hi : Nat.ceil (β + γ) ≤ k + 1 :=
    Nat.ceil_le.mpr (by have := Nat.le_ceil γ; push_cast; linarith)
  rcases Nat.eq_or_lt_of_le hceil_hi with hceil_eq | hceil_lt
  · have hF_cdk1 : ContDiffOn ℝ (k + 1 : ℕ) F (Icc a b) := by
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hunique]
      exact ⟨hF_cd1.differentiableOn (by simp), fun h ↦ by simp at h, hG_cdk.congr hdF_eq⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isContRLDiffOn_iff]
      refine ⟨by positivity, hh_cont, ?_⟩
      rw [hceil_eq]; exact hF_cdk1
    · rw [rlDerivWithin_def, rlDerivWithin_def, hceil_eq, iteratedDerivWithin_succ',
        iteratedDerivWithin_congr hdF_eq hx]
  · have hceil_eq : Nat.ceil (β + γ) = k := by omega
    have hle : β + γ ≤ (k : ℝ) := by
      simpa [hceil_eq] using Nat.le_ceil (β + γ)
    have hkβγ_nn : 0 ≤ (k : ℝ) - (β + γ) := sub_nonneg.mpr hle
    set H : ℝ → E := rlIntegral ((k : ℝ) - (β + γ)) a h
    have hH_cont : ContinuousOn H (Icc a b) := continuousOn_rlIntegral hkβγ_nn hab.le hh_cont
    have hFH_eq : EqOn F (rlIntegral 1 a H) (Icc a b) := fun x hx ↦ by
      dsimp only [F, H]
      rw [rlIntegral_rlIntegral zero_le_one hkβγ_nn hh_cont hx,
        show 1 + ((k : ℝ) - (β + γ)) = ((k + 1 : ℕ) : ℝ) - (β + γ) by push_cast; ring]
    have hHG_eq : EqOn H G (Icc a b) := fun x hx ↦ by
      rw [← derivWithin_rlIntegral_one hab hH_cont hx, ← derivWithin_congr hFH_eq (hFH_eq hx),
        hdF_eq hx]
    have hH_cdk : ContDiffOn ℝ k H (Icc a b) := hG_cdk.congr hHG_eq
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isContRLDiffOn_iff]
      refine ⟨by positivity, hh_cont, ?_⟩
      simpa [hceil_eq] using hH_cdk
    · rw [rlDerivWithin_def, rlDerivWithin_def, hceil_eq, iteratedDerivWithin_congr hHG_eq hx]

/-- Higher-order partial semigroup property (integer-gap case): for $\alpha > 1$ and
$0 \le \beta < \alpha$ with $\alpha - \beta = d \in \mathbb{N}$, if $f$ is continuously RL
$\alpha$-differentiable on $[a, b]$, then $f$ is continuously RL $\beta$-differentiable,
${}^{RL}D_a^\beta f$ is continuously RL $(\alpha - \beta)$-differentiable, and
$D^d({}^{RL}D_a^\beta f) = {}^{RL}D_a^\alpha f$ on $[a, b]$. -/
theorem thm_RL2_part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β a b : ℝ} {d : ℕ} {f : ℝ → E} (_hα : 1 < α) (hab : a < b)
    (hf : IsContRLDiffOn α a b f) (hβ0 : 0 ≤ β) (_hβα : β < α) (hd : α - β = (d : ℝ)) :
    IsContRLDiffOn β a b f ∧
      ContinuousOn (rlDerivWithin β a b f) (Icc a b) ∧
      IsContRLDiffOn (α - β) a b (rlDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        iteratedDerivWithin d (rlDerivWithin β a b f) (Icc a b) x = rlDerivWithin α a b f x := by
  have hα_eq : α = β + (d : ℝ) := by linarith
  have hceil_eq : Nat.ceil α = Nat.ceil β + d := by rw [hα_eq, nat_ceil_add_natCast hβ0 d]
  have hexp_eq : (Nat.ceil α : ℝ) - α = (Nat.ceil β : ℝ) - β := by
    rw [hceil_eq, hα_eq]; push_cast; ring
  have hg_cd : ContDiffOn ℝ ((Nat.ceil β + d : ℕ) : ℕ∞ω)
      (rlIntegral ((Nat.ceil β : ℝ) - β) a f) (Icc a b) := by
    have h := hf.contDiffOn_rlIntegral; rw [hexp_eq, hceil_eq] at h; exact h
  have hβ_rl : IsContRLDiffOn β a b f :=
    isContRLDiffOn_iff.mpr
      ⟨hβ0, hf.continuousOn, hg_cd.of_le (by exact_mod_cast Nat.le_add_right (Nat.ceil β) d)⟩
  have hf1_cont : ContinuousOn (rlDerivWithin β a b f) (Icc a b) :=
    hβ_rl.continuousOn_rlDerivWithin hab
  obtain ⟨hf1_cd, hf1_der⟩ := contDiffOn_and_iteratedDerivWithin_add hab (Nat.ceil β) d hg_cd
  have hrl_eq : rlDerivWithin β a b f =
      iteratedDerivWithin (Nat.ceil β) (rlIntegral ((Nat.ceil β : ℝ) - β) a f) (Icc a b) :=
    funext fun x ↦ rlDerivWithin_def β a b f x
  have hf1_cd' : ContDiffOn ℝ d (rlDerivWithin β a b f) (Icc a b) := by rwa [hrl_eq]
  refine ⟨hβ_rl, hf1_cont, ?_, fun x hx ↦ ?_⟩
  · rw [hd, isContRLDiffOn_natCast_iff]
    exact hf1_cd'
  · rw [hrl_eq, hf1_der x hx, rlDerivWithin_def, hexp_eq, hceil_eq]

/-- Higher-order partial semigroup property (sub-unit-remainder case): for $\alpha > 1$ and
$0 \le \beta < \alpha - \lfloor \alpha \rfloor$, if $f$ is continuously RL
$\alpha$-differentiable on $[a, b]$, then $f$ is continuously RL $\beta$-differentiable with
$({}^{RL}D_a^\beta f)(a) = 0$, ${}^{RL}D_a^\beta f$ is continuously RL $\gamma$-differentiable
for all $0 < \gamma \le \alpha - \lfloor \alpha \rfloor - \beta$, and
${}^{RL}D_a^\gamma ({}^{RL}D_a^\beta f) = {}^{RL}D_a^{\beta + \gamma} f$ on $[a, b]$. -/
theorem thm_RL2_part2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α β γ a b : ℝ} {f : ℝ → E} (hα : 1 < α) (hab : a < b)
    (hf : IsContRLDiffOn α a b f) (hβ0 : 0 ≤ β) (hβ_lt : β < α - (Nat.floor α : ℝ))
    (hγ0 : 0 < γ) (hγ_le : β + γ ≤ α - (Nat.floor α : ℝ)) :
    IsContRLDiffOn β a b f ∧
      ContinuousOn (rlDerivWithin β a b f) (Icc a b) ∧
      rlDerivWithin β a b f a = 0 ∧
      IsContRLDiffOn γ a b (rlDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        rlDerivWithin γ a b (rlDerivWithin β a b f) x = rlDerivWithin (β + γ) a b f x := by
  set α₁ : ℝ := α - (Nat.floor α : ℝ)
  have hα₁_pos : 0 < α₁ := lt_of_le_of_lt hβ0 hβ_lt
  have hα₁_lt_one : α₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one α)
  have hfl_ge : 1 ≤ Nat.floor α := Nat.le_floor (by norm_num; linarith)
  have hα₁_lt_α : α₁ < α := by
    have hfl_pos : (0 : ℝ) < (Nat.floor α : ℝ) := by exact_mod_cast hfl_ge
    dsimp only [α₁]
    linarith
  have hα₁_rl : IsContRLDiffOn α₁ a b f :=
    (thm_RL2_part1 hα hab hf hα₁_pos.le hα₁_lt_α (by dsimp only [α₁]; ring)).1
  have hβγ_rl : IsContRLDiffOn (β + γ) a b f := by
    rcases eq_or_lt_of_le hγ_le with h_eq | h_lt
    · rwa [h_eq]
    · exact (thm_RL1_part1 (by positivity) h_lt hα₁_lt_one hab hα₁_rl).1
  have hβγ_lt_one : β + γ < 1 := lt_of_le_of_lt hγ_le hα₁_lt_one
  have h_sub : (β + γ) - β = γ := by ring
  simpa only [h_sub] using thm_RL1_part1 hβ0 (by linarith) hβγ_lt_one hab hβγ_rl

/-! ### 3. Sharpness Counterexamples and Left-Endpoint Vanishing -/

private lemma rpow_sub_continuousOn_and_isContRLDiffOn {α a b : ℝ} (hα : 1 ≤ α) (hab : a < b) :
    let c : ℝ := α - (Nat.floor α : ℝ)
    ContinuousOn (fun t : ℝ ↦ (t - a) ^ c) (Icc a b) ∧
      IsContRLDiffOn α a b (fun t : ℝ ↦ (t - a) ^ c) ∧
      ContinuousOn (rlDerivWithin α a b (fun t : ℝ ↦ (t - a) ^ c)) (Icc a b) := by
  intro c
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hc1 : c < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one α)
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (t - a) ^ c) (Icc a b) :=
    ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hc0).continuousOn
  have hf_rl : IsContRLDiffOn α a b (fun t : ℝ ↦ (t - a) ^ c) := by
    rw [isContRLDiffOn_iff]
    refine ⟨by linarith, hf_cont, ?_⟩
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · have hα_eq : α = (Nat.floor α : ℝ) := by linarith
      have hexp : (Nat.ceil α : ℝ) - α = 0 := by rw [hα_eq, Nat.ceil_natCast, sub_self]
      have hfun : rlIntegral ((Nat.ceil α : ℝ) - α) a (fun t : ℝ ↦ (t - a) ^ c) =
          fun _ ↦ (1 : ℝ) := by
        ext t; rw [hexp, rlIntegral_zero_order, ← hc_eq, Real.rpow_zero]
      rw [hfun]
      exact contDiffOn_const
    · have hceil : Nat.ceil α = Nat.floor α + 1 :=
        (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hexp : (Nat.ceil α : ℝ) - α = 1 - c := by
        rw [hceil]
        dsimp only [c]
        push_cast
        ring
      have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
      have hcongr : EqOn (rlIntegral ((Nat.ceil α : ℝ) - α) a (fun t : ℝ ↦ (t - a) ^ c))
          (fun x : ℝ ↦ Real.Gamma (c + 1) * (x - a)) (Icc a b) := fun x hx ↦ by
        rw [hexp]
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · dsimp only
          rw [rlIntegral_same h1c_pos, sub_self, mul_zero]
        · rw [rlIntegral_sub_rpow h1c_pos (by linarith) hax,
            show (1 - c) + c + 1 = 2 by ring, show (1 - c) + c = 1 by ring,
            show (2 : ℝ) = (1 : ℝ) + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
            mul_one, div_one, Real.rpow_one]
      have haff : ContDiffOn ℝ (Nat.ceil α) (fun x : ℝ ↦ Real.Gamma (c + 1) * (x - a))
          (Icc a b) :=
        contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)
      exact haff.congr hcongr
  exact ⟨hf_cont, hf_rl, hf_rl.continuousOn_rlDerivWithin hab⟩

private lemma not_isContRLDiffOn_and_not_isRLDiffOn_rpow {c δ a b : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hcδ : c < δ) (hnotnat : ∀ n : ℕ, δ - c ≠ (n : ℝ))
    (hab : a < b) :
    ¬ IsContRLDiffOn δ a b (fun t : ℝ ↦ (t - a) ^ c) ∧
      (c + 1 < δ → ¬ IsRLDiffOn δ a b (fun t : ℝ ↦ (t - a) ^ c)) := by
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ c
  set m : ℕ := Nat.ceil δ
  set G : ℝ → ℝ := rlIntegral ((m : ℝ) - δ) a f
  have hG_der : ∃ C : ℝ, C ≠ 0 ∧ ∀ t ∈ Ioo a b, iteratedDeriv m G t = C * (t - a) ^ (c - δ) := by
    by_cases hnat : ∃ n : ℕ, δ = (n : ℝ)
    · obtain ⟨n, rfl⟩ := hnat
      have hc_ne : c ≠ 0 := fun h ↦ hnotnat n (by rw [h, sub_zero])
      have hm_eq : m = n := Nat.ceil_natCast n
      have hG_eq : G = f := by
        ext t
        dsimp only [G]
        rw [hm_eq, sub_self, rlIntegral_zero_order]
      refine ⟨∏ k ∈ Finset.range n, (c - (k : ℝ)), ?_, fun t ht ↦ ?_⟩
      · refine Finset.prod_ne_zero_iff.mpr fun k _ h ↦ ?_
        have hck : c = (k : ℝ) := sub_eq_zero.mp h
        rcases k with _ | k
        · exact hc_ne (by simpa using hck)
        · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
      · rw [hG_eq, hm_eq]
        exact iteratedDeriv_sub_rpow n c ht.1
    · push Not at hnat
      have hm_gt : δ < (m : ℝ) := lt_of_le_of_ne (Nat.le_ceil δ) (fun h ↦ hnat m h)
      have hGamma : ∀ k : ℕ, c + 1 - δ ≠ -(k : ℝ) := fun k h ↦
        hnotnat (k + 1) (by push_cast; linarith)
      have hG_eq : ∀ t ∈ Ioo a b,
          iteratedDeriv m G t =
            Real.Gamma (c + 1) / Real.Gamma (c + 1 - δ) * (t - a) ^ (c - δ) := fun t ht ↦ by
        have hev : G =ᶠ[𝓝 t] riemannLiouvilleIntegral ((m : ℝ) - δ) a f := by
          filter_upwards [Ioi_mem_nhds ht.1] with y hy
          exact rlIntegral_of_pos (sub_pos.mpr hm_gt) a f y
        rw [hev.iteratedDeriv_eq m, ← riemannLiouvilleDerivOrder_def m δ a f t]
        exact riemannLiouvilleDerivOrder_sub_rpow ht.1 (by linarith) hm_gt hGamma
      have hC_ne : Real.Gamma (c + 1) / Real.Gamma (c + 1 - δ) ≠ 0 :=
        div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_ne_zero hGamma)
      exact ⟨Real.Gamma (c + 1) / Real.Gamma (c + 1 - δ), hC_ne, hG_eq⟩
  obtain ⟨C, hC_ne, hG_eq⟩ := hG_der
  have hnot_cont : ¬ IsContRLDiffOn δ a b f := by
    intro hrl
    have hcd : ContDiffOn ℝ m G (Icc a b) := hrl.contDiffOn_rlIntegral
    have hcont : ContinuousOn (iteratedDerivWithin m G (Icc a b)) (Icc a b) :=
      hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hC_abs : 0 < |C| := abs_pos.mpr hC_ne
    set K : ℝ := max (M / |C|) 0 + 1
    have hK_pos : 0 < K := by positivity
    have hδc_pos : 0 < δ - c := sub_pos.mpr hcδ
    set u : ℝ := min ((b - a) / 2) (K ^ (-1 / (δ - c)))
    have hu_pos : 0 < u := lt_min (half_pos (sub_pos.mpr hab)) (Real.rpow_pos_of_pos hK_pos _)
    have hu_lt : u < b - a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hab))
    have hmem_oo : a + u ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hmem_cc : a + u ∈ Icc a b := Ioo_subset_Icc_self hmem_oo
    have hder_eq : iteratedDerivWithin m G (Icc a b) (a + u) = iteratedDeriv m G (a + u) :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hcd.contDiffAt (Icc_mem_nhds hmem_oo.1 hmem_oo.2)) hmem_cc
    have hnorm : ‖iteratedDerivWithin m G (Icc a b) (a + u)‖ ≤ M := hM (a + u) hmem_cc
    rw [hder_eq, hG_eq (a + u) hmem_oo, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hnorm
    have hle_K : u ^ (c - δ) ≤ M / |C| := (le_div_iff₀' hC_abs).mpr hnorm
    have hK_le : K ≤ u ^ (c - δ) := by
      have hu_le : u ≤ K ^ (-1 / (δ - c)) := min_le_right _ _
      have hpow : (K ^ (-1 / (δ - c))) ^ (c - δ) ≤ u ^ (c - δ) :=
        Real.rpow_le_rpow_of_nonpos hu_pos hu_le (by linarith)
      have hsimp : (K ^ (-1 / (δ - c))) ^ (c - δ) = K := by
        rw [← Real.rpow_mul hK_pos.le, show (-1 / (δ - c)) * (c - δ) = 1 by
          field_simp [hδc_pos.ne']; ring, Real.rpow_one]
      rwa [hsimp] at hpow
    have hM_lt : M / |C| < K := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    linarith
  refine ⟨hnot_cont, fun hc1δ hrl ↦ ?_⟩
  rw [isRLDiffOn_iff] at hrl
  rcases hrl.2.2 with h0 | ⟨_, hint⟩
  · linarith
  · have hint_pow : IntegrableOn (fun t : ℝ ↦ (t - a) ^ (c - δ)) (Ioo a b) := by
      have hcongr : IntegrableOn (fun t : ℝ ↦ C * (t - a) ^ (c - δ)) (Ioo a b) :=
        hint.congr_fun (fun t ht ↦ hG_eq t ht) measurableSet_Ioo
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC_ne) _).mp hcongr
    let b' : ℝ := min b (a + 1)
    have hba' : a < b' := lt_min hab (by linarith)
    have hsub : Ioo a b' ⊆ Ioo a b := Ioo_subset_Ioo_right (min_le_left _ _)
    have hdom : IntegrableOn (fun t : ℝ ↦ (t - a) ^ (c - δ)) (Ioo a b') :=
      hint_pow.mono_set hsub
    have hinv_int : IntegrableOn (fun t : ℝ ↦ (t - a)⁻¹) (Ioo a b') := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t - a)⁻¹) (volume.restrict (Ioo a b')) :=
        (((continuousOn_id (s := Ioo a b')).sub continuousOn_const).inv₀
          fun (t : ℝ) (ht : t ∈ Ioo a b') ↦ (sub_pos.mpr ht.1).ne').aestronglyMeasurable
          measurableSet_Ioo
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have hta1 : t - a ≤ 1 := by linarith [ht.2.trans_le (min_le_right b (a + 1))]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hta.le), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hta hta1 (by linarith : c - δ ≤ -1)
    have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 (b' - a) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hba'.le).mpr hinv_int
      simpa [sub_eq_add_neg] using h1.comp_sub_right (-a)
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · linarith
    · exact h1 (by rw [uIcc_of_le (sub_pos.mpr hba').le]; exact ⟨le_rfl, (sub_pos.mpr hba').le⟩)

/-- Sharpness counterexample for higher-order downward RL differentiability: for $\alpha \ge 1$
and $\alpha - \lfloor \alpha \rfloor < \beta < \alpha$ with $\alpha - \beta \notin \mathbb{N}$,
the function $f(t) = (t - a)^{\alpha - \lfloor \alpha \rfloor}$ is continuously RL
$\alpha$-differentiable with continuous RL $\alpha$-derivative on $[a, b]$, yet not continuously
RL $\beta$-differentiable; moreover, if $\beta > \alpha - \lfloor \alpha \rfloor + 1$, it is
not RL $\beta$-differentiable in the $L^1$ sense. -/
theorem prp_RL3_i {α β a b : ℝ} (hα : 1 ≤ α) (hβ0 : 0 < β) (hβα : β < α)
    (hnotnat : ∀ n : ℕ, α - β ≠ (n : ℝ)) (hβ_gt : α - (Nat.floor α : ℝ) < β) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ IsContRLDiffOn α a b f ∧
      ContinuousOn (rlDerivWithin α a b f) (Icc a b) ∧ ¬ IsContRLDiffOn β a b f ∧
      (α - (Nat.floor α : ℝ) + 1 < β → ¬ IsRLDiffOn β a b f) := by
  set c : ℝ := α - (Nat.floor α : ℝ)
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hc1 : c < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one α)
  have hβc_notnat : ∀ n : ℕ, β - c ≠ (n : ℝ) := fun n h ↦ by
    have hn_lt : (n : ℝ) < (Nat.floor α : ℝ) := by dsimp only [c] at h; linarith
    have hn : n < Nat.floor α := Nat.cast_lt.mp hn_lt
    refine hnotnat (Nat.floor α - n) ?_
    rw [Nat.cast_sub hn.le]
    dsimp only [c] at h
    linarith
  obtain ⟨hf_cont, hf_rl, hf_der_cont⟩ := rpow_sub_continuousOn_and_isContRLDiffOn hα hab
  obtain ⟨hnot_cont, hnot_l1⟩ :=
    not_isContRLDiffOn_and_not_isRLDiffOn_rpow hc0 hc1 hβ_gt hβc_notnat hab
  exact ⟨fun t ↦ (t - a) ^ c, hf_cont, hf_rl, hf_der_cont, hnot_cont, hnot_l1⟩

/-- Sharpness counterexample for higher-order RL composition: for $\alpha > 1$,
$0 \le \beta < \alpha - \lfloor \alpha \rfloor$, and $\gamma > \alpha - \lfloor \alpha \rfloor
- \beta$ with $(\beta + \gamma) - (\alpha - \lfloor \alpha \rfloor) \notin \mathbb{N}$, the
function $f(t) = (t - a)^{\alpha - \lfloor \alpha \rfloor}$ is continuously RL
$\alpha$-differentiable and continuously RL $\beta$-differentiable on $[a, b]$, yet
${}^{RL}D_a^\beta f$ is not continuously RL $\gamma$-differentiable on $[a, b]$. -/
theorem prp_RL3_ii {α β γ a b : ℝ} (hα : 1 < α) (hβ0 : 0 ≤ β)
    (hβ_lt : β < α - (Nat.floor α : ℝ)) (hγ_gt : α - (Nat.floor α : ℝ) - β < γ)
    (hnotnat : ∀ n : ℕ, (β + γ) - (α - (Nat.floor α : ℝ)) ≠ (n : ℝ)) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ IsContRLDiffOn α a b f ∧
      IsContRLDiffOn β a b f ∧ ContinuousOn (rlDerivWithin β a b f) (Icc a b) ∧
      ¬ IsContRLDiffOn γ a b (rlDerivWithin β a b f) := by
  set c : ℝ := α - (Nat.floor α : ℝ)
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hc1 : c < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one α)
  have hfl_ge : 1 ≤ Nat.floor α := Nat.le_floor (by norm_num; linarith)
  have hc_lt_α : c < α := by
    have hfl_pos : (0 : ℝ) < (Nat.floor α : ℝ) := by exact_mod_cast hfl_ge
    dsimp only [c]
    linarith
  obtain ⟨hf_cont, hf_rl, _⟩ := rpow_sub_continuousOn_and_isContRLDiffOn hα.le hab
  have hc_rl : IsContRLDiffOn c a b (fun t ↦ (t - a) ^ c) :=
    (thm_RL2_part1 hα hab hf_rl hc0 hc_lt_α (by dsimp only [c]; ring)).1
  obtain ⟨hβ_rl, hf1_cont, _, _, _⟩ := thm_RL1_part1 hβ0 hβ_lt hc1 hab hc_rl
  refine ⟨fun t ↦ (t - a) ^ c, hf_cont, hf_rl, hβ_rl, hf1_cont, ?_⟩
  intro hγ_rl
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hf1_eq : rlDerivWithin 0 a b (fun t ↦ (t - a) ^ c) = fun t ↦ (t - a) ^ c := by
      ext t; exact rlDerivWithin_zero_order a b _ t
    rw [hf1_eq] at hγ_rl
    have hγ_notnat : ∀ n : ℕ, γ - c ≠ (n : ℝ) := fun n h ↦
      hnotnat n (by simpa only [zero_add] using h)
    exact (not_isContRLDiffOn_and_not_isRLDiffOn_rpow hc0 hc1 (by linarith) hγ_notnat hab).1
      hγ_rl
  · have hγ0 : 0 < γ := by linarith
    have hβγ_rl : IsContRLDiffOn (β + γ) a b (fun t ↦ (t - a) ^ c) :=
      (thm_RL1_part2 hβ_pos (hβ_lt.trans hc1) hγ0 hab hβ_rl hγ_rl).1
    exact (not_isContRLDiffOn_and_not_isRLDiffOn_rpow hc0 hc1 (by linarith) hnotnat hab).1
      hβγ_rl

/-- Left-endpoint vanishing: if $0 < \alpha < 1$ and $f$ is continuously RL
$\alpha$-differentiable on $[a, b]$ ($a < b$), then $f(a) = 0$. -/
theorem rem_RL_left_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} {f : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hab : a < b)
    (hf : IsContRLDiffOn α a b f) : f a = 0 := by
  have ha := (thm_RL1_part1 le_rfl hα0 hα1 hab hf).2.2.1
  rwa [rlDerivWithin_zero_order] at ha

end Papers.arxiv_2107_08914
