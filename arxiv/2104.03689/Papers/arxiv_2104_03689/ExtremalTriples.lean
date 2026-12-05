/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2104_03689.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Superlevel Sets, Admissible Triples, and Positive Extremals

Formalizes the setup and first lemmas of Section 4.1 (`GSWW_arxiv_v2.tex:751–943`) of Grafke,
Scholtes, Wagner, and Westdickenberg (`arXiv:2104.03689v2`), setting up the Caffarelli–Spruck
convexity argument for superlevel sets `S_c = {x ∈ Q_p | c < u(x)}` of Steiner-symmetric
solutions on `Q_p = (-p/2, p/2)^d`:

* `superlevelSet`, `HypothesisH1`, `HypothesisH2`: superlevel sets `S_c` and standing geometric
  and nonlinearity hypotheses `(H1)` and `(H2)` (`f(c_*) ≥ 0` and `f'(c) > 0` on `(c_*, u(0))`).
* `AdmissibleTriples`, `tripleGap`, `admissibleTriples_nonempty`,
  `convex_superlevel_iff_tripleGap_nonpos`, `quasiconcaveOn_superlevelSet_iff`:
  characterization of superlevel convexity and quasiconcavity via `F ≤ 0`.
* `IsPositiveExtremal`, `exists_positiveExtremal`: limit triples
  `(x₀, y₀, z₀)` maximizing `tripleGap` when `sup F > 0`.
* `positiveExtremal_x0_ne_y0`, `positiveExtremal_y0_ne_z0`, `positiveExtremal_t0_mem_Ioc`,
  `positiveExtremal_y0_ne_zero`, and
  `positiveExtremal_mem_superlevel` (`\label{convex21}`: `y₀, z₀, x₀ ∈ S_{c_*}`, proved
  unconditionally from Steiner symmetry and `(H1)` without any PDE hypothesis).

## Formalization notes

None in this module; see `Papers/arxiv_2104_03689/README.md` for Section 4.1 notes.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

/-! ### Superlevel Sets and Hypotheses (H1) and (H2) -/

/-- Strict superlevel set `S_c = {x ∈ Q_p | c < u(x)}` of `u` inside the fundamental cube `Q_p`. -/
def superlevelSet {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ fundamentalCube d p | c < u x}

/-- Membership characterization for `superlevelSet`. -/
@[simp] theorem mem_superlevelSet_iff {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ superlevelSet p u c ↔ x ∈ fundamentalCube d p ∧ c < u x :=
  Iff.rfl

/-- Every superlevel set is contained in the fundamental cube. -/
theorem superlevelSet_subset_fundamentalCube {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) : superlevelSet p u c ⊆ fundamentalCube d p := fun _ hx ↦ hx.1

/-- Superlevel sets are antitone in the level parameter `c`. -/
theorem superlevelSet_subset_of_le {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : superlevelSet p u c₂ ⊆ superlevelSet p u c₁ :=
  fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hc hx.2⟩

/-- If `u` is continuous on `fundamentalCube d p`, then `superlevelSet p u c` is open. -/
theorem isOpen_superlevelSet {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (fundamentalCube d p)) (c : ℝ) : IsOpen (superlevelSet p u c) :=
  hu.isOpen_inter_preimage (isOpen_fundamentalCube d p) isOpen_Ioi

/-- The fundamental cube `(-p/2, p/2)^d` is bounded in `ℝ^d`. -/
theorem isBounded_fundamentalCube (d : ℕ) (p : ℝ) : Bornology.IsBounded (fundamentalCube d p) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨Real.sqrt d * max (p / 2) 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * max (p / 2) 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, (max (p / 2) 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_max_of_le_left (hx i).le) 2
      _ = (d : ℝ) * (max (p / 2) 0) ^ 2 := by simp
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg d) (le_max_right (p / 2) 0)]

/-- The closure of any superlevel set `superlevelSet p u c` is compact. -/
theorem isCompact_closure_superlevelSet (d : ℕ) (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) : IsCompact (closure (superlevelSet p u c)) :=
  ((isBounded_fundamentalCube d p).subset
    (superlevelSet_subset_fundamentalCube p u c)).isCompact_closure

/-- Values of `u` on `closure (superlevelSet p u c)` are at least `c` when `u` is continuous on
`fundamentalCube d p` and `closure (superlevelSet p u c) ⊆ fundamentalCube d p`. -/
theorem le_of_mem_closure_superlevelSet {d : ℕ} {p c : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (fundamentalCube d p))
    (hclos : closure (superlevelSet p u c) ⊆ fundamentalCube d p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (superlevelSet p u c)) : c ≤ u x := by
  have hcont := hu.continuousAt ((isOpen_fundamentalCube d p).mem_nhds (hclos hx))
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
  exact ge_of_tendsto' (hcont.tendsto.comp hseq_lim) fun n ↦ (hseq_mem n).2.le

/-- Hypothesis **(H1)**: `c_*` lies strictly between `inf u` and `u(0)`, `S_{c_*}` is convex with
closure contained in `Q_p`, and every frontier point `z₀ ∈ ∂S_{c_*}` admits an interior touching
ball `B_R(y) ⊆ S_{c_*}` with `z₀ ∈ ∂B_R(y)`. -/
def HypothesisH1 {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c_star : ℝ) : Prop :=
  c_star < u 0 ∧ (∃ y ∈ fundamentalCube d p, u y < c_star) ∧ Convex ℝ (superlevelSet p u c_star) ∧
  closure (superlevelSet p u c_star) ⊆ fundamentalCube d p ∧
  ∀ z₀ ∈ frontier (superlevelSet p u c_star),
    ∃ (y : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R ∧ Metric.ball y R ⊆ superlevelSet p u c_star ∧ z₀ ∈ Metric.sphere y R

/-- Hypothesis **(H2)** (`arXiv:2104.03689v2`, `\label{rhs}` / `GSWW_arxiv_v2.tex:774–778`):
`f` is smooth and satisfies `f(c_*) ≥ 0` and `f'(c) > 0` for all `c ∈ (c_*, u(0))`. -/
def HypothesisH2 {d : ℕ} (_p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ) (c_star : ℝ) :
    Prop :=
  ContDiff ℝ ∞ f ∧ 0 ≤ f c_star ∧ ∀ c ∈ Set.Ioo c_star (u 0), 0 < deriv f c

/-- Under `HypothesisH2`, `f` is strictly increasing on `[c_*, u(0)]`. -/
theorem hypothesisH2_strictMonoOn {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → ℝ} {c_star : ℝ} (hH2 : HypothesisH2 p u f c_star) :
    StrictMonoOn f (Set.Icc c_star (u 0)) :=
  strictMonoOn_of_deriv_pos (convex_Icc c_star (u 0)) hH2.1.continuous.continuousOn fun s hs ↦ by
    rw [interior_Icc] at hs
    exact hH2.2.2 s hs

/-- Under `HypothesisH2`, `0 < f(c)` for every `c ∈ (c_*, u(0)]`. -/
theorem hypothesisH2_pos_of_mem_Ioc {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → ℝ} {c_star : ℝ} (hH2 : HypothesisH2 p u f c_star) {c : ℝ}
    (hc : c ∈ Set.Ioc c_star (u 0)) : 0 < f c := by
  have hmono := hypothesisH2_strictMonoOn hH2
  have hlt : f c_star < f c :=
    hmono (Set.left_mem_Icc.mpr (hc.1.le.trans hc.2)) (Set.Ioc_subset_Icc_self hc) hc.1
  linarith [hH2.2.1]

/-! ### Admissible Triples and Quasiconcavity (Lemma 4.6) -/

/-- Set `𝒜` of admissible collinear triples `(x, y, z)` with `x, y ∈ S_{c_*}`, `z = t x + (1 - t) y`
for some `t ∈ (0, 1)`, and `u(z) < u(x)`. -/
def AdmissibleTriples {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c_star : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {q | q.1 ∈ superlevelSet p u c_star ∧ q.2.1 ∈ superlevelSet p u c_star ∧
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, q.2.2 = t • q.1 + (1 - t) • q.2.1) ∧ u q.2.2 < u q.1}

/-- Membership characterization for `AdmissibleTriples`. -/
@[simp] theorem mem_admissibleTriples_iff {d : ℕ} {p c_star : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    q ∈ AdmissibleTriples p u c_star ↔ q.1 ∈ superlevelSet p u c_star ∧
      q.2.1 ∈ superlevelSet p u c_star ∧
      (∃ t ∈ Set.Ioo (0 : ℝ) 1, q.2.2 = t • q.1 + (1 - t) • q.2.1) ∧ u q.2.2 < u q.1 := Iff.rfl

/-- Objective functional `F(x, y, z) := u(y) - u(z)` on triples `(x, y, z)`. -/
def tripleGap {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  u q.2.1 - u q.2.2

/-- Unfolding lemma for `tripleGap`. -/
@[simp] theorem tripleGap_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) : tripleGap u (x, y, z) = u y - u z := rfl

/-- For `d ≥ 1` and `p > 0`, `AdmissibleTriples p u c_star` is nonempty whenever `u` is Steiner
symmetric at the origin and `c_star < u 0`. -/
theorem admissibleTriples_nonempty {d : ℕ} (hd : 1 ≤ d) {p c_star : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hc : c_star < u 0) : (AdmissibleTriples p u c_star).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ superlevelSet p u c_star :=
    ⟨zero_mem_fundamentalCube hp, hc⟩
  obtain ⟨r, hrpos, hrball⟩ :=
    Metric.isOpen_iff.mp (isOpen_superlevelSet hu.1.continuousOn c_star) 0 h0
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hmem : ∀ s : ℝ, 0 < s → s < r → s • e ∈ superlevelSet p u c_star := fun s hs0 hsr ↦
    hrball (by rwa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_pos hs0])
  have hz := hmem (r / 4) (by linarith) (by linarith)
  have hz_eq : (r / 4) • e =
      ((1 : ℝ) / 2) • (0 : EuclideanSpace ℝ (Fin d)) + (1 - (1 : ℝ) / 2) • ((r / 2) • e) := by
    simp only [smul_zero, zero_add, smul_smul]; congr 1; ring
  exact ⟨(0, (r / 2) • e, (r / 4) • e), h0, hmem (r / 2) (by linarith) (by linarith),
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hz_eq⟩,
    by simpa using hu.2.2.2.1 e he 0 (r / 4) le_rfl (by linarith) hz.1⟩

/-- **Lemma 4.6**: Convexity of all superlevel sets `S_c` for
`c_* ≤ c ≤ u(0)` is equivalent to `tripleGap u q ≤ 0` for every admissible triple `q`. -/
theorem convex_superlevel_iff_tripleGap_nonpos {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hc : c_star ≤ u 0) :
    (∀ c ∈ Set.Icc c_star (u 0), Convex ℝ (superlevelSet p u c)) ↔
      ∀ q ∈ AdmissibleTriples p u c_star, tripleGap u q ≤ 0 := by
  constructor
  · intro hconv q ⟨hx, hy, ⟨t, ht, hz⟩, huzx⟩
    by_contra hlt; push Not at hlt; simp only [tripleGap, sub_pos] at hlt
    have hux0 : u q.1 ≤ u 0 := by
      by_cases hx0 : q.1 = 0; · simp [hx0]
      · exact (hu.2.2.1 q.1 hx.1 hx0).le
    let c : ℝ := max (u q.2.2) c_star
    have hzc : q.2.2 ∈ superlevelSet p u c := hz ▸
      hconv c ⟨le_max_right _ _, max_le (by linarith) hc⟩ ⟨hx.1, max_lt huzx hx.2⟩
        ⟨hy.1, max_lt hlt hy.2⟩ ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    exact lt_irrefl (u q.2.2) (lt_of_le_of_lt (le_max_left _ _) hzc.2)
  · intro hadm c hc_mem x hx y hy a b ha hb hab
    refine ⟨convex_fundamentalCube d p hx.1 hy.1 ha hb hab, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy.2
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; subst hab; simpa using hx.2
      · by_cases huxz : u x ≤ u (a • x + b • y)
        · exact lt_of_lt_of_le hx.2 huxz
        · push Not at huxz
          have hgap := hadm (x, y, a • x + b • y)
            ⟨⟨hx.1, lt_of_le_of_lt hc_mem.1 hx.2⟩, ⟨hy.1, lt_of_le_of_lt hc_mem.1 hy.2⟩,
              ⟨a, ⟨ha', by linarith⟩, by rw [show b = 1 - a by linarith]⟩, huxz⟩
          simp only [tripleGap, sub_nonpos] at hgap; exact lt_of_lt_of_le hy.2 hgap

/-- Quasiconcavity of `u` on `S_{c_*}` is equivalent to convexity of all superlevel sets
`S_c` for `c_* ≤ c ≤ u(0)`. -/
theorem quasiconcaveOn_superlevelSet_iff {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hc : c_star ≤ u 0) :
    QuasiconcaveOn ℝ (superlevelSet p u c_star) u ↔
      ∀ c ∈ Set.Icc c_star (u 0), Convex ℝ (superlevelSet p u c) := by
  constructor
  · intro hqc c hc_mem
    have heq : superlevelSet p u c = {x ∈ superlevelSet p u c_star | c < u x} := by
      ext x; simp only [mem_superlevelSet_iff, mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨⟨hx.1, lt_of_le_of_lt hc_mem.1 hx.2⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1, hx.2⟩⟩
    rw [heq]; exact hqc.convex_gt c
  · intro hconv
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨hconv c_star ⟨le_rfl, hc⟩, fun x hx y hy a b ha hb hab ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hux0 : u x ≤ u 0 := by
      by_cases hx0 : x = 0; · simp [hx0]
      · exact (hu.2.2.1 x hx.1 hx0).le
    let c : ℝ := max (u (a • x + b • y)) c_star
    have hzc : a • x + b • y ∈ superlevelSet p u c :=
      hconv c ⟨le_max_right _ _, max_le (by linarith [min_le_left (u x) (u y)]) hc⟩
        ⟨hx.1, max_lt (lt_of_lt_of_le hlt (min_le_left _ _)) hx.2⟩
        ⟨hy.1, max_lt (lt_of_lt_of_le hlt (min_le_right _ _)) hy.2⟩ ha hb hab
    exact lt_irrefl _ (lt_of_le_of_lt (le_max_left _ _) hzc.2)

/-! ### Positive Extremals and Non-Degeneracy (Definition 4.7 – Lemma 4.10) -/

/-- **Definition 4.7**: A triple `q₀ = (x₀, y₀, z₀)` is a *positive extremal*
if it is the limit of a maximizing sequence in `AdmissibleTriples p u c_star` with
`x₀, y₀, z₀ ∈ closure (superlevelSet p u c_star)`, `z₀ = t₀ x₀ + (1 - t₀) y₀` for some
`t₀ ∈ [0, 1]`, `u(z₀) ≤ u(x₀)`, and `0 < tripleGap u q₀ = sup_{q ∈ 𝒜} tripleGap u q`. -/
def IsPositiveExtremal {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c_star : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Prop :=
  (∃ seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (∀ k, seq k ∈ AdmissibleTriples p u c_star) ∧
    Filter.Tendsto seq Filter.atTop (nhds q₀) ∧
    Filter.Tendsto (fun k ↦ tripleGap u (seq k)) Filter.atTop (nhds (tripleGap u q₀))) ∧
  q₀.1 ∈ closure (superlevelSet p u c_star) ∧ q₀.2.1 ∈ closure (superlevelSet p u c_star) ∧
  q₀.2.2 ∈ closure (superlevelSet p u c_star) ∧
  (∃ t₀ ∈ Set.Icc (0 : ℝ) 1, q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) ∧
  u q₀.2.2 ≤ u q₀.1 ∧ 0 < tripleGap u q₀ ∧
  ∀ q ∈ AdmissibleTriples p u c_star, tripleGap u q ≤ tripleGap u q₀

/-- Existence of a positive extremal triple when `sup_{q ∈ 𝒜} tripleGap u q > 0`, obtained by
extracting a convergent subsequence in the compact product `(closure S_{c_*})^3 × [0, 1]`. -/
theorem exists_positiveExtremal {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    (hex : ∃ q ∈ AdmissibleTriples p u c_star, 0 < tripleGap u q) :
    ∃ q₀, IsPositiveExtremal p u c_star q₀ := by
  let S : Set ℝ := tripleGap u '' AdmissibleTriples p u c_star
  obtain ⟨q_ex, hq_ex, hgap_ex⟩ := hex
  have hSne : S.Nonempty := ⟨tripleGap u q_ex, q_ex, hq_ex, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨u 0 - c_star, ?_⟩
    rintro _ ⟨q, ⟨hx, hy, ⟨t, ht, hz⟩, _⟩, rfl⟩
    have hzc : q.2.2 ∈ superlevelSet p u c_star :=
      hz ▸ hH1.2.2.1 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    have huy0 : u q.2.1 ≤ u 0 := by
      by_cases hy0 : q.2.1 = 0; · simp [hy0]
      · exact (hu.2.2.1 q.2.1 hy.1 hy0).le
    simp only [tripleGap]; linarith [hzc.2]
  set M : ℝ := sSup S
  have hM_pos : 0 < M := lt_of_lt_of_le hgap_ex (le_csSup hSbdd ⟨q_ex, hq_ex, rfl⟩)
  have hex_seq : ∀ k : ℕ, ∃ q ∈ AdmissibleTriples p u c_star,
      M - 1 / ((k : ℝ) + 1) < tripleGap u q := fun k ↦ by
    have hpos1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨q, hq, rfl⟩, hval⟩ := exists_lt_of_lt_csSup hSne (by linarith : M - _ < M)
    exact ⟨q, hq, hval⟩
  choose seq hseq_adm hseq_gt using hex_seq
  choose tseq htseq_mem htseq_eq using fun k ↦ (hseq_adm k).2.2.1
  let C := closure (superlevelSet p u c_star)
  have hC_comp : IsCompact C := isCompact_closure_superlevelSet d p u c_star
  obtain ⟨⟨x₀, y₀, z₀, t₀⟩, ⟨hx₀C, hy₀C, hz₀C, ht₀Icc⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hC_comp.prod (hC_comp.prod (hC_comp.prod isCompact_Icc))).tendsto_subseq
      (x := fun k : ℕ ↦ ((seq k).1, (seq k).2.1, (seq k).2.2, tseq k)) fun k ↦ by
      obtain ⟨hx, hy, ⟨t, ht, hz⟩, _⟩ := hseq_adm k
      have hz_mem : (seq k).2.2 ∈ superlevelSet p u c_star :=
        hz ▸ hH1.2.2.1 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
      exact ⟨subset_closure hx, subset_closure hy, subset_closure hz_mem,
        Ioo_subset_Icc_self (htseq_mem k)⟩
  have hx_lim : Tendsto (fun k ↦ (seq (φ k)).1) atTop (nhds x₀) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hy_lim : Tendsto (fun k ↦ (seq (φ k)).2.1) atTop (nhds y₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hz_lim : Tendsto (fun k ↦ (seq (φ k)).2.2) atTop (nhds z₀) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
  have ht_lim : Tendsto (fun k ↦ tseq (φ k)) atTop (nhds t₀) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
  have hz₀_eq : z₀ = t₀ • x₀ + (1 - t₀) • y₀ := by
    have hcomb := (ht_lim.smul hx_lim).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul hy_lim)
    rw [show (fun k ↦ (seq (φ k)).2.2) =
      fun k ↦ tseq (φ k) • (seq (φ k)).1 + (1 - tseq (φ k)) • (seq (φ k)).2.1
      from funext fun k ↦ htseq_eq (φ k)] at hz_lim
    exact tendsto_nhds_unique hz_lim hcomb
  have hopen := isOpen_fundamentalCube d p
  have hclos := hH1.2.2.2.1
  have hux_cont := hu.1.continuousOn.continuousAt (hopen.mem_nhds (hclos hx₀C))
  have huy_cont := hu.1.continuousOn.continuousAt (hopen.mem_nhds (hclos hy₀C))
  have huz_cont := hu.1.continuousOn.continuousAt (hopen.mem_nhds (hclos hz₀C))
  have hgap_lim1 : Tendsto (fun k ↦ tripleGap u (seq (φ k))) atTop
      (nhds (tripleGap u (x₀, y₀, z₀))) :=
    (huy_cont.tendsto.comp hy_lim).sub (huz_cont.tendsto.comp hz_lim)
  have hgap_lim2 : Tendsto (fun k ↦ tripleGap u (seq (φ k))) atTop (nhds M) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h1)
      tendsto_const_nhds (fun k ↦ (hseq_gt (φ k)).le)
      (fun k ↦ le_csSup hSbdd ⟨seq (φ k), hseq_adm (φ k), rfl⟩)
  have hgap_eq := tendsto_nhds_unique hgap_lim1 hgap_lim2
  refine ⟨(x₀, y₀, z₀), ⟨fun k ↦ seq (φ k), fun k ↦ hseq_adm (φ k),
    hx_lim.prodMk_nhds (hy_lim.prodMk_nhds hz_lim), hgap_lim1⟩,
    hx₀C, hy₀C, hz₀C, ⟨t₀, ht₀Icc, hz₀_eq⟩,
    le_of_tendsto_of_tendsto' (huz_cont.tendsto.comp hz_lim) (hux_cont.tendsto.comp hx_lim)
      (fun k ↦ (hseq_adm (φ k)).2.2.2.le),
    by linarith, fun q hq ↦ hgap_eq ▸ le_csSup hSbdd ⟨q, hq, rfl⟩⟩

/-- **Remark 4.8, part 1**: For any positive extremal `(x₀, y₀, z₀)`,
`x₀ ≠ y₀`. -/
theorem positiveExtremal_x0_ne_y0 {d : ℕ} {p c_star : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : q₀.1 ≠ q₀.2.1 := by
  intro hxy; rcases hq₀.2.2.2.2.1 with ⟨t₀, _, hz₀⟩
  have hzy : q₀.2.2 = q₀.2.1 := by rw [hz₀, hxy, ← add_smul, add_sub_cancel, one_smul]
  have hgap0 : tripleGap u q₀ = 0 := by simp [tripleGap, hzy]
  linarith [hq₀.2.2.2.2.2.2.1]

/-- **Remark 4.8, part 2**: For any positive extremal `(x₀, y₀, z₀)`,
`y₀ ≠ z₀`. -/
theorem positiveExtremal_y0_ne_z0 {d : ℕ} {p c_star : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : q₀.2.1 ≠ q₀.2.2 := by
  intro hyz; have hgap0 : tripleGap u q₀ = 0 := by simp [tripleGap, hyz]
  linarith [hq₀.2.2.2.2.2.2.1]

/-- **Remark 4.8, part 3**: The convex combination weight `t₀ ∈ [0, 1]`
satisfying `z₀ = t₀ x₀ + (1 - t₀) y₀` for a positive extremal satisfies `t₀ ∈ (0, 1]`. -/
theorem positiveExtremal_t0_mem_Ioc {d : ℕ} {p c_star : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) :
    t₀ ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ht₀.2⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
  · exact absurd (by simp [hz₀]) (positiveExtremal_y0_ne_z0 hq₀)
  · exact hpos

/-- Coordinate reflection CLM across `{xᵢ = 0}`. -/
private def reflectCoordCLM {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 (Function.update (WithLp.ofLp y) i (-(WithLp.ofLp y i)))
  map_add' y z := by ext j; by_cases hij : j = i <;> simp [hij, Function.update_of_ne, add_comm]
  map_smul' c y := by ext j; by_cases hij : j = i <;> simp [hij, Function.update_of_ne]

/-- Helper: for any Steiner-symmetric function `u` at `0`, the radial outward directional
derivative `∂_{x/‖x‖} u(x)` is strictly negative at every nonzero `x ∈ fundamentalCube d p`. -/
private theorem fderiv_radial_neg_of_ne_zero {d : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ fundamentalCube d p) (hx0 : x ≠ 0) :
    fderiv ℝ u x (‖x‖⁻¹ • x) < 0 := by
  have hopen := isOpen_fundamentalCube d p
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i : Fin d, b i = EuclideanSpace.single i 1 := fun i ↦ by simp [b]
  have hpos_of_neg : ∀ i : Fin d, x i < 0 → 0 < fderiv ℝ u x (b i) := fun i hneg ↦ by
    have hx' : reflectCoordCLM i x ∈ fundamentalCube d p := update_neg_mem_fundamentalCube hx i
    have hx'i : 0 < (reflectCoordCLM i x) i := by
      simp only [reflectCoordCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Function.update_self]; linarith
    have hfd_neg : fderiv ℝ u (reflectCoordCLM i x) (b i) < 0 := by
      rw [hb]; exact hu.2.2.2.2.2.1 i (reflectCoordCLM i x) hx' hx'i
    have heven : ∀ᶠ y in 𝓝 x, u (reflectCoordCLM i y) = u y := by
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hu.2.1 i y hy
    have hdiff' := (hu.1.contDiffAt (hopen.mem_nhds hx')).differentiableAt (by simp)
    have hchain := hdiff'.hasFDerivAt.comp x (reflectCoordCLM i).hasFDerivAt
    have hval := congrFun (congrArg DFunLike.coe
      (hchain.fderiv.symm.trans (Filter.EventuallyEq.fderiv_eq heven))) (b i)
    have hrefl_bi : reflectCoordCLM i (b i) = -b i := by
      ext j; by_cases hij : j = i <;> simp [reflectCoordCLM, b, hij]
    simp only [ContinuousLinearMap.comp_apply, hrefl_bi, map_neg] at hval; linarith
  have hcoord_nonpos : ∀ i : Fin d, x i * fderiv ℝ u x (b i) ≤ 0 := fun i ↦ by
    rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hpos_of_neg i hneg).le
    · simp [hzero]
    · rw [hb]; exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hu.2.2.2.2.2.1 i x hx hpos).le
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (PiLp.ext hall)
  have hi₀_lt : x i₀ * fderiv ℝ u x (b i₀) < 0 := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · exact mul_neg_of_neg_of_pos hneg (hpos_of_neg i₀ hneg)
    · rw [hb]; exact mul_neg_of_pos_of_neg hpos (hu.2.2.2.2.2.1 i₀ x hx hpos)
  have hsum_lt : ∑ i : Fin d, x i * fderiv ℝ u x (b i) < 0 := by
    rw [← (by simp : (∑ _i : Fin d, (0 : ℝ)) = 0)]
    exact Finset.sum_lt_sum (fun i _ ↦ hcoord_nonpos i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
  have hrepr : fderiv ℝ u x x = ∑ i : Fin d, x i * fderiv ℝ u x (b i) := by
    conv_lhs => arg 2; rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, b, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  rw [map_smul, smul_eq_mul, hrepr]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hx0)) hsum_lt

/-- Shared MVT slope contradiction for Lemmas 4.9 and 4.10: if `seq` is a sequence of admissible
triples converging to `(x₀, y₀, x₀)` with `x₀ ∈ fundamentalCube d p` and `x₀ ≠ y₀`, then
`0 ≤ fderiv ℝ u x₀ (‖x₀ - y₀‖⁻¹ • (x₀ - y₀))`. -/
private theorem nonneg_fderiv_lim_of_seq_eq_endpoints {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    {seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hseq_adm : ∀ k, seq k ∈ AdmissibleTriples p u c_star)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hx₀_cube : x₀ ∈ fundamentalCube d p) (hxy_ne : x₀ ≠ y₀)
    (hx_lim : Tendsto (fun k ↦ (seq k).1) atTop (nhds x₀))
    (hy_lim : Tendsto (fun k ↦ (seq k).2.1) atTop (nhds y₀))
    (hz_lim : Tendsto (fun k ↦ (seq k).2.2) atTop (nhds x₀)) :
    0 ≤ fderiv ℝ u x₀ (‖x₀ - y₀‖⁻¹ • (x₀ - y₀)) := by
  have hopen := isOpen_fundamentalCube d p
  have hxy0_ne : x₀ - y₀ ≠ 0 := sub_ne_zero.mpr hxy_ne
  have hxy_lim := hx_lim.sub hy_lim
  have hek_lim := (hxy_lim.norm.inv₀ (norm_ne_zero_iff.mpr hxy0_ne)).smul hxy_lim
  have hex_wk : ∀ᶠ k in atTop, ∃ w : EuclideanSpace ℝ (Fin d),
      ‖w - (seq k).1‖ ≤ ‖(seq k).1 - (seq k).2.2‖ ∧
      0 < fderiv ℝ u w (‖(seq k).1 - (seq k).2.1‖⁻¹ • ((seq k).1 - (seq k).2.1)) := by
    filter_upwards [hxy_lim.eventually_ne hxy0_ne] with k hxy_ne
    obtain ⟨tk, htk, hzk⟩ := (hseq_adm k).2.2.1
    have hxk_sub_zk : (seq k).1 - (seq k).2.2 = (1 - tk) • ((seq k).1 - (seq k).2.1) := by
      rw [hzk]; module
    have h1mtk : 0 < 1 - tk := sub_pos.mpr htk.2
    have hxz_ne : (seq k).1 - (seq k).2.2 ≠ 0 := hxk_sub_zk ▸ smul_ne_zero h1mtk.ne' hxy_ne
    have hdir_eq : ‖(seq k).1 - (seq k).2.2‖⁻¹ • ((seq k).1 - (seq k).2.2) =
        ‖(seq k).1 - (seq k).2.1‖⁻¹ • ((seq k).1 - (seq k).2.1) := by
      rw [hxk_sub_zk, norm_smul, Real.norm_eq_abs, abs_of_pos h1mtk, mul_inv, smul_smul]
      congr 1; field_simp [h1mtk.ne']
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (seq k).2.2 + s • ((seq k).1 - (seq k).2.2)
    have hzk_cube : (seq k).2.2 ∈ fundamentalCube d p :=
      hzk ▸ convex_fundamentalCube d p (hseq_adm k).1.1 (hseq_adm k).2.1.1
        htk.1.le h1mtk.le (add_sub_cancel tk 1)
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ fundamentalCube d p := fun s hs ↦ by
      rw [show γ s = s • (seq k).1 + (1 - s) • (seq k).2.2 by simp only [γ]; module]
      exact convex_fundamentalCube d p (hseq_adm k).1.1 hzk_cube hs.1 (sub_nonneg.mpr hs.2)
        (add_sub_cancel s 1)
    have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (u ∘ γ) (fderiv ℝ u (γ s) ((seq k).1 - (seq k).2.2)) s := fun s hs ↦
      ((hu.1.contDiffAt (hopen.mem_nhds (hγ_mem s hs))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((((hasDerivAt_id s).smul_const ((seq k).1 - (seq k).2.2)).const_add
          (seq k).2.2).congr_deriv (by simp))
    obtain ⟨s, hs, hslp⟩ := exists_hasDerivAt_eq_slope (u ∘ γ)
      (fun s ↦ fderiv ℝ u (γ s) ((seq k).1 - (seq k).2.2)) zero_lt_one
      (fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hγ_deriv s (Ioo_subset_Icc_self hs))
    refine ⟨γ s, ?_, ?_⟩
    · rw [show γ s - (seq k).1 = -(1 - s) • ((seq k).1 - (seq k).2.2) by simp only [γ]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sub_pos.mpr hs.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
    · rw [← hdir_eq, map_smul, smul_eq_mul]
      simp only [Function.comp_apply, γ, zero_smul, add_zero, one_smul, sub_zero, div_one] at hslp
      rw [add_sub_cancel] at hslp; rw [hslp]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hxz_ne)) (sub_pos.mpr (hseq_adm k).2.2.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hex_wk
  choose wk hwk_dist hwk_pos using hN
  have hwk_lim : Tendsto (fun n ↦ wk (n + N) (Nat.le_add_left N n)) atTop (nhds x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n ↦ ‖(seq (n + N)).1 - (seq (n + N)).2.2‖ + ‖(seq (n + N)).1 - x₀‖)
        atTop (nhds 0) := by
      simpa using ((hx_lim.sub hz_lim).norm.comp (tendsto_add_atTop_nat N)).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).comp (tendsto_add_atTop_nat N))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    have htri := norm_add_le (wk (n + N) (Nat.le_add_left N n) - (seq (n + N)).1)
      ((seq (n + N)).1 - x₀)
    have hdist := hwk_dist (n + N) (Nat.le_add_left N n)
    rw [sub_add_sub_cancel] at htri; linarith
  have hfd_cont : ContinuousAt (fderiv ℝ u) x₀ :=
    ((hu.1.contDiffAt (hopen.mem_nhds hx₀_cube)).fderiv_right (m := 1) (by simp)).continuousAt
  have hpair_lim := (hfd_cont.tendsto.comp hwk_lim).prodMk_nhds
    (hek_lim.comp (tendsto_add_atTop_nat N))
  exact ge_of_tendsto' ((isBoundedBilinearMap_apply.continuous.tendsto _).comp hpair_lim)
    fun n ↦ (hwk_pos (n + N) (Nat.le_add_left N n)).le

/-- **Lemma 4.9**: For any positive extremal `(x₀, y₀, z₀)`, `y₀ ≠ 0`. -/
theorem positiveExtremal_y0_ne_zero {d : ℕ} {p c_star : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : q₀.2.1 ≠ 0 := by
  intro hy₀
  have hx₀_ne : q₀.1 ≠ 0 := hy₀ ▸ positiveExtremal_x0_ne_y0 hq₀
  have hx₀_cube : q₀.1 ∈ fundamentalCube d p := hH1.2.2.2.1 hq₀.2.1
  rcases hq₀.2.2.2.2.1 with ⟨t₀, ht₀Icc, hz₀_eq⟩
  have ht₀Ioc := positiveExtremal_t0_mem_Ioc hq₀ ht₀Icc hz₀_eq
  have hz₀_sim : q₀.2.2 = t₀ • q₀.1 := by simp [hz₀_eq, hy₀]
  rcases lt_or_eq_of_le ht₀Ioc.2 with ht₀_lt | rfl
  · let e₀ : EuclideanSpace ℝ (Fin d) := ‖q₀.1‖⁻¹ • q₀.1
    have hnorm_pos : 0 < ‖q₀.1‖ := norm_pos_iff.mpr hx₀_ne
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hx₀_ray : q₀.1 = ‖q₀.1‖ • e₀ := by simp [e₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hz₀_ray : q₀.2.2 = (t₀ * ‖q₀.1‖) • e₀ := by conv_lhs => rw [hz₀_sim, hx₀_ray, smul_smul]
    have hray := hu.2.2.2.1 e₀ he₀ (t₀ * ‖q₀.1‖) ‖q₀.1‖ (mul_nonneg ht₀Ioc.1.le hnorm_pos.le)
      (mul_lt_of_lt_one_left hnorm_pos ht₀_lt) (hx₀_ray ▸ hx₀_cube)
    rw [← hz₀_ray, ← hx₀_ray] at hray; linarith [hq₀.2.2.2.2.2.1]
  · obtain ⟨seq, hseq_adm, hseq_lim, _⟩ := hq₀.1
    have hnonneg := nonneg_fderiv_lim_of_seq_eq_endpoints hu hseq_adm hx₀_cube hx₀_ne
      ((continuous_fst.tendsto _).comp hseq_lim)
      (hy₀ ▸ ((continuous_fst.comp continuous_snd).tendsto _).comp hseq_lim)
      ((by simp [hz₀_sim] : q₀.2.2 = q₀.1) ▸
        ((continuous_snd.comp continuous_snd).tendsto _).comp hseq_lim)
    simp only [sub_zero] at hnonneg; linarith [fderiv_radial_neg_of_ne_zero hu hx₀_cube hx₀_ne]

/-- Helper for Lemma 4.10: if `z₀ = bCenter + R • n` lies on `sphere bCenter R` (`R > 0`, `‖n‖ = 1`)
and `u z₀ ≤ u w` for all `w ∈ sphere bCenter R`, then `fderiv ℝ u z₀ w = ⟪n, w⟫ * fderiv ℝ u z₀ n`
for every `w`. -/
private theorem fderiv_eq_inner_mul_normal_on_sphere {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {bCenter n : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (hn : ‖n‖ = 1) (hdiff : DifferentiableAt ℝ u (bCenter + R • n))
    (hsphere : ∀ w ∈ Metric.sphere bCenter R, u (bCenter + R • n) ≤ u w)
    (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ u (bCenter + R • n) w = inner ℝ n w * fderiv ℝ u (bCenter + R • n) n := by
  let z₀ := bCenter + R • n
  have horth : ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ n v = 0 → fderiv ℝ u z₀ v = 0 := by
    intro v hv
    by_cases hv0 : v = 0; · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let vhat : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have hvhat_norm : ‖vhat‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun s ↦ bCenter + R • (Real.cos s • n + Real.sin s • vhat)
      have hγ_sph : ∀ s : ℝ, γ s ∈ Metric.sphere bCenter R := fun s ↦ by
        rw [Metric.mem_sphere, dist_eq_norm,
          show γ s - bCenter = R • (Real.cos s • n + Real.sin s • vhat) by simp [γ],
          norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        have hsq : ‖Real.cos s • n + Real.sin s • vhat‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, hn, hvhat_norm, one_pow, mul_one, mul_one,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          simp only [vhat, inner_smul_right, hv, mul_zero]; nlinarith [Real.cos_sq_add_sin_sq s]
        nlinarith [norm_nonneg (Real.cos s • n + Real.sin s • vhat)]
      have hγ0 : γ 0 = z₀ := by simp [γ, z₀]
      have hmin : IsLocalMin (u ∘ γ) 0 := Filter.Eventually.of_forall fun s ↦ by
        simp only [Function.comp_apply, hγ0]; exact hsphere (γ s) (hγ_sph s)
      have hγ_deriv : HasDerivAt γ (R • vhat) 0 := by
        have h1 := ((Real.hasDerivAt_cos 0).smul_const n).add
          ((Real.hasDerivAt_sin 0).smul_const vhat)
        simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at h1
        exact ((h1.const_smul R).const_add bCenter).congr_deriv (by simp)
      have h0 : fderiv ℝ u z₀ (R • vhat) = 0 := by
        have hd := ((by simpa [hγ0, z₀] using hdiff :
          DifferentiableAt ℝ u (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
        rw [hγ0] at hd; exact hmin.hasDerivAt_eq_zero hd
      have hv_eq : v = (‖v‖ / R) • (R • vhat) := by
        simp only [vhat, smul_smul]; field_simp [hR.ne', hv_pos.ne']; simp
      rw [hv_eq, map_smul, h0, smul_zero]
  let w_perp := w - inner ℝ n w • n
  have hw_perp : inner ℝ n w_perp = 0 := by simp [w_perp, inner_sub_right, inner_smul_right, hn]
  calc fderiv ℝ u z₀ w
      = fderiv ℝ u z₀ (inner ℝ n w • n + w_perp) := by simp [w_perp]
    _ = inner ℝ n w * fderiv ℝ u z₀ n := by
        rw [map_add, map_smul, smul_eq_mul, horth w_perp hw_perp, add_zero]

/-- **Lemma 4.10**: For any positive extremal `q₀ = (x₀, y₀, z₀)`, all three
points `y₀`, `z₀`, and `x₀` lie in the open superlevel set `superlevelSet p u c_star`. -/
theorem positiveExtremal_mem_superlevel {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : q₀.2.1 ∈ superlevelSet p u c_star ∧
      q₀.2.2 ∈ superlevelSet p u c_star ∧ q₀.1 ∈ superlevelSet p u c_star := by
  have hopen := isOpen_fundamentalCube d p
  have hclos := hH1.2.2.2.1
  have hS_open := isOpen_superlevelSet hu.1.continuousOn c_star
  have huz_ge := le_of_mem_closure_superlevelSet hu.1.continuousOn hclos hq₀.2.2.2.1
  have hgap : 0 < u q₀.2.1 - u q₀.2.2 := hq₀.2.2.2.2.2.2.1
  have hy₀_mem : q₀.2.1 ∈ superlevelSet p u c_star := ⟨hclos hq₀.2.2.1, by linarith⟩
  have hz₀_mem : q₀.2.2 ∈ superlevelSet p u c_star := by
    by_contra hz₀_not
    have hz₀_front : q₀.2.2 ∈ frontier (superlevelSet p u c_star) := by
      rw [frontier, hS_open.interior_eq]; exact ⟨hq₀.2.2.2.1, hz₀_not⟩
    have huz_eq : u q₀.2.2 = c_star := le_antisymm
      (by by_contra hgt; push Not at hgt; exact hz₀_not ⟨hclos hq₀.2.2.2.1, hgt⟩) huz_ge
    rcases hq₀.2.2.2.2.1 with ⟨t₀, ht₀Icc, hz₀_comb⟩
    have ht₀Ioc := positiveExtremal_t0_mem_Ioc hq₀ ht₀Icc hz₀_comb
    have ht₀_eq : t₀ = 1 := by
      by_contra ht₀_ne
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀Ioc.2 ht₀_ne
      obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hS_open q₀.2.1 hy₀_mem
      have ht₀_pos : 0 < t₀ := ht₀Ioc.1
      have h1mt : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
      obtain ⟨x', hx'_mem, hx'_dist⟩ :=
        Metric.mem_closure_iff.mp hq₀.2.1 _ (by positivity : 0 < ((1 - t₀) / t₀) * r)
      let y' : EuclideanSpace ℝ (Fin d) := q₀.2.1 - (t₀ / (1 - t₀)) • (x' - q₀.1)
      have hy'_ball : y' ∈ Metric.ball q₀.2.1 r := by
        rw [dist_comm, dist_eq_norm] at hx'_dist
        rw [Metric.mem_ball, dist_eq_norm,
          show y' - q₀.2.1 = -(t₀ / (1 - t₀)) • (x' - q₀.1) by simp [y'],
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht₀_pos h1mt)]
        exact (mul_lt_mul_of_pos_left hx'_dist (div_pos ht₀_pos h1mt)).trans_eq
          (by field_simp [ht₀_pos.ne', h1mt.ne'])
      have hz'_comb : q₀.2.2 = t₀ • x' + (1 - t₀) • y' := by
        rw [hz₀_comb]; simp only [y', smul_sub, smul_smul]
        rw [show (1 - t₀) * (t₀ / (1 - t₀)) = t₀ by field_simp [h1mt.ne']]; module
      exact hz₀_not (hz'_comb ▸ hH1.2.2.1 hx'_mem (hrball hy'_ball) ht₀_pos.le h1mt.le
        (add_sub_cancel t₀ 1))
    have hxz : q₀.1 = q₀.2.2 := by simp [hz₀_comb, ht₀_eq]
    obtain ⟨bCenter, R, hR, hball_sub, hz₀_sph⟩ := hH1.2.2.2.2 q₀.2.2 hz₀_front
    set n : EuclideanSpace ℝ (Fin d) := R⁻¹ • (q₀.2.2 - bCenter) with hn_def
    have hn_norm : ‖n‖ = 1 := by
      rw [hn_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        mem_sphere_iff_norm.mp hz₀_sph, inv_mul_cancel₀ hR.ne']
    have hz₀_eq_n : bCenter + R • n = q₀.2.2 := by
      simp only [hn_def, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
    have hclosedBall_sub : Metric.closedBall bCenter R ⊆ closure (superlevelSet p u c_star) :=
      closure_ball bCenter hR.ne' ▸ closure_mono hball_sub
    have hz₀_cube : q₀.2.2 ∈ fundamentalCube d p := hclos hq₀.2.2.2.1
    have hfderiv_sph : ∀ w : EuclideanSpace ℝ (Fin d),
        fderiv ℝ u q₀.2.2 w = inner ℝ n w * fderiv ℝ u q₀.2.2 n := fun w ↦ by
      rw [← hz₀_eq_n]
      exact fderiv_eq_inner_mul_normal_on_sphere hR hn_norm
        (hz₀_eq_n ▸ (hu.1.contDiffAt (hopen.mem_nhds hz₀_cube)).differentiableAt (by simp))
        (fun y hy ↦ by
          rw [hz₀_eq_n, huz_eq]
          exact le_of_mem_closure_superlevelSet hu.1.continuousOn hclos
            (hclosedBall_sub (sphere_subset_closedBall hy)))
        w
    have hopf_neg : fderiv ℝ u q₀.2.2 n < 0 := by
      have hz₀_ne0 : q₀.2.2 ≠ 0 := fun h0 ↦ by rw [h0] at huz_eq; linarith [hH1.1]
      obtain ⟨y_low, hy_low_cube, hy_low_lt⟩ := hH1.2.1
      have hfd_ne0 : fderiv ℝ u q₀.2.2 ≠ 0 := by
        rw [ne_eq, hu.2.2.2.2.2.2 q₀.2.2 hz₀_cube]
        rintro (h0 | hmin)
        · exact hz₀_ne0 h0
        · linarith [hmin y_low hy_low_cube]
      have hfd_n_ne0 : fderiv ℝ u q₀.2.2 n ≠ 0 := fun hn0 ↦ hfd_ne0 <| by
        ext w; rw [hfderiv_sph w, hn0, mul_zero, zero_apply]
      have hdiff_z : DifferentiableAt ℝ u q₀.2.2 :=
        (hu.1.contDiffAt (hopen.mem_nhds hz₀_cube)).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ ↦ u (q₀.2.2 + t • n)) (fderiv ℝ u q₀.2.2 n) 0 := by
        have hfd0 : HasFDerivAt u (fderiv ℝ u q₀.2.2) (q₀.2.2 + (0 : ℝ) • n) := by
          simpa using hdiff_z.hasFDerivAt
        exact hfd0.comp_hasDerivAt 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add q₀.2.2)
      have hleft := hline.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Iio (0 : ℝ)) ↦ ht.ne)
      simp only [zero_add, zero_smul, add_zero] at hleft
      have hev_nonpos : ∀ᶠ t : ℝ in 𝓝[<] 0, t⁻¹ • (u (q₀.2.2 + t • n) - u q₀.2.2) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hR)] with t ht
        have hmem_ball : q₀.2.2 + t • n ∈ Metric.ball bCenter R := by
          rw [Metric.mem_ball, dist_eq_norm,
            show q₀.2.2 + t • n - bCenter = (R + t) • n by rw [← hz₀_eq_n]; module,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), hn_norm, mul_one]
          linarith [ht.2]
        have hgt : u q₀.2.2 < u (q₀.2.2 + t • n) := huz_eq ▸ (hball_sub hmem_ball).2
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le) (sub_nonneg.mpr hgt.le)
      exact lt_of_le_of_ne (le_of_tendsto hleft hev_nonpos) hfd_n_ne0
    have hinner_pos : 0 < inner ℝ n (q₀.2.2 - q₀.2.1) := by
      by_contra hle; push Not at hle
      obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hS_open q₀.2.1 hy₀_mem
      let y₁ : EuclideanSpace ℝ (Fin d) := q₀.2.1 + (ε / 2) • n
      have hy₁_mem : y₁ ∈ superlevelSet p u c_star := hεball (by
        rw [Metric.mem_ball, dist_eq_norm, show y₁ - q₀.2.1 = (ε / 2) • n by simp [y₁],
          norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn_norm, mul_one]; linarith)
      have hy₁_inner : 0 < inner ℝ n (y₁ - q₀.2.2) := by
        rw [show y₁ - q₀.2.2 = (ε / 2) • n - (q₀.2.2 - q₀.2.1) by simp only [y₁]; module,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn_norm]; linarith
      let D : ℝ := ‖y₁ - q₀.2.2‖ ^ 2 + 1
      have hD_pos : 0 < D := by positivity
      set s : ℝ := (R * inner ℝ n (y₁ - q₀.2.2)) / D with hs_def
      have hs_pos : 0 < s := by rw [hs_def]; exact div_pos (mul_pos hR hy₁_inner) hD_pos
      set x₁ : EuclideanSpace ℝ (Fin d) := q₀.2.2 - s • (y₁ - q₀.2.2) with hx₁_def
      have hx₁_ball : x₁ ∈ Metric.ball bCenter R := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hRn_norm : ‖R • n‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn_norm, mul_one]
        have hsq : ‖x₁ - bCenter‖ ^ 2 < R ^ 2 := by
          rw [show x₁ - bCenter = R • n - s • (y₁ - q₀.2.2) by rw [hx₁_def, ← hz₀_eq_n]; abel,
            norm_sub_sq_real, hRn_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow]
          have hs_bound : s * ‖y₁ - q₀.2.2‖ ^ 2 < R * inner ℝ n (y₁ - q₀.2.2) :=
            (mul_lt_mul_of_pos_left (lt_add_one _) hs_pos).trans_eq
              (by rw [hs_def]; exact div_mul_cancel₀ _ hD_pos.ne')
          nlinarith [mul_lt_mul_of_pos_left hs_bound hs_pos, mul_pos hR (mul_pos hs_pos hy₁_inner)]
        nlinarith [norm_nonneg (x₁ - bCenter)]
      set t : ℝ := s / (1 + s) with ht_def
      have h1ps_pos : 0 < 1 + s := by linarith
      have ht_pos : 0 < t := by rw [ht_def]; exact div_pos hs_pos h1ps_pos
      have h1mt_pos : 0 < 1 - t := by
        rw [show 1 - t = 1 / (1 + s) by rw [ht_def, one_sub_div h1ps_pos.ne']; ring]
        exact div_pos zero_lt_one h1ps_pos
      have hz₀_comb' : q₀.2.2 = t • y₁ + (1 - t) • x₁ := by
        rw [ht_def, hx₁_def]
        have hc : (1 - s / (1 + s)) * s = s / (1 + s) := by rw [one_sub_div h1ps_pos.ne']; ring
        calc q₀.2.2
            = (s / (1 + s) + (1 - s / (1 + s))) • q₀.2.2 +
                (s / (1 + s) - (1 - s / (1 + s)) * s) • (y₁ - q₀.2.2) := by
                rw [hc, sub_self, zero_smul, add_zero, add_sub_cancel, one_smul]
          _ = (s / (1 + s)) • y₁ + (1 - s / (1 + s)) • (q₀.2.2 - s • (y₁ - q₀.2.2)) := by module
      exact hz₀_not (hz₀_comb' ▸ hH1.2.2.1 hy₁_mem (hball_sub hx₁_ball) ht_pos.le h1mt_pos.le
        (add_sub_cancel t 1))
    have hfd_neg : fderiv ℝ u q₀.2.2 (q₀.2.2 - q₀.2.1) < 0 := by
      rw [hfderiv_sph]; exact mul_neg_of_pos_of_neg hinner_pos hopf_neg
    obtain ⟨seq, hseq_adm, hseq_lim, _⟩ := hq₀.1
    have hyz_ne : q₀.2.2 - q₀.2.1 ≠ 0 := sub_ne_zero.mpr (positiveExtremal_y0_ne_z0 hq₀).symm
    have hnonneg := nonneg_fderiv_lim_of_seq_eq_endpoints hu hseq_adm (hclos hq₀.2.2.2.1)
      (positiveExtremal_y0_ne_z0 hq₀).symm (hxz ▸ (continuous_fst.tendsto _).comp hseq_lim)
      (((continuous_fst.comp continuous_snd).tendsto _).comp hseq_lim)
      (((continuous_snd.comp continuous_snd).tendsto _).comp hseq_lim)
    rw [map_smul, smul_eq_mul] at hnonneg
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hyz_ne)) hfd_neg]
  exact ⟨hy₀_mem, hz₀_mem, ⟨hclos hq₀.2.1, lt_of_lt_of_le hz₀_mem.2 hq₀.2.2.2.2.2.1⟩⟩
end Papers.arxiv_2104_03689
