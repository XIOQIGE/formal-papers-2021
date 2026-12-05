module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.SmoothHistograms
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Fintype.Grid
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window `L₂` Estimation via Smooth Histograms (`lem:ams`, `arXiv:2109.01635`)

Formalizes **Lemma `lem:ams`** (`main.tex:371-378`) of Braverman–Wei–Zhou (`arXiv:2109.01635`):
a Braverman–Ostrovsky smooth histogram of shared-seed `Cslib.Streaming.amsSketch` instances that
simultaneously outputs a `C = 17 / 16` approximation to `‖freqVec ((activeWindow W s).filter mask)‖`
across all suffixes `W` (and all intermediate prefixes `s.take u`) for any universe mask
`mask : Fin n → Bool` (with the unmasked case `mask = fun _ ↦ true` giving Lemma `lem:ams`
directly) using `O(log m · log(m / δ))` AMS counters (`O(log² n)` words, `O(log³ n)` bits for
`m = poly(n)` and `δ = 1 / poly(n)`).

## Main definitions

- `Papers.arxiv_2109_01635.slidingWindowAMSAlgMasked`, `slidingWindowAMSAlg`,
  `slidingWindowAMS`: deterministic (seed-indexed) and randomized sliding-window `L₂`
  smooth-histogram algorithms (masked and unmasked).
- `Papers.arxiv_2109_01635.IsGoodAMSSeedMasked`, `IsGoodAMSSeed`: simultaneous interval
  accuracy events for a shared seed.

## Main results

- `Papers.arxiv_2109_01635.slidingWindowAMS_correct_of_good_masked`,
  `slidingWindowAMS_correct_of_good`: simultaneous `(211 / 200)`-accuracy (hence `17 / 16`) across
  all prefixes and window sizes on any good seed.
- `Papers.arxiv_2109_01635.dens_badAMSSeedMasked_le`, `dens_badAMSSeed_le`,
  `solves_slidingWindowAMS`, `spaceLE_slidingWindowAMS`: high-probability correctness and memory
  bound for Lemma `lem:ams`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Cslib.Probability Finset
open scoped BigOperators

/-- Inner averaging width `k = 96,000,000` for AMS sketches at accuracy `η₀ = 1 / 4000`, so
`6 ≤ k * η₀²`. -/
@[expose]
def amsInnerK : ℕ := 96000000

theorem amsInnerK_eq : amsInnerK = 96000000 := rfl

/-- Accuracy `η₀ = 1 / 4000` of each inner AMS sketch. -/
noncomputable def amsEta0 : ℝ := 1 / 4000

/-- Smooth-histogram pruning threshold `θ = 1 / 1000`. -/
noncomputable def amsTheta : ℝ := 1 / 1000

/-- Resulting smoothness parameter `δ₁ = 13 / 10000`. -/
noncomputable def amsDelta1 : ℝ := 13 / 10000

/-- Geometric decay ratio `γ = 1001 / 1000` between checkpoints two steps apart. -/
@[expose]
noncomputable def amsDecayGamma : ℝ := 1001 / 1000

theorem amsDecayGamma_eq : amsDecayGamma = 1001 / 1000 := rfl

/-- Seed type for the shared-seed sliding-window AMS smooth histogram. -/
abbrev AMSWindowSeed (n r : ℕ) : Type :=
  Fin (2 * r) → Fin amsInnerK → TrinomialSignSeed n 4

/-- Counter array stored at each smooth-histogram checkpoint. -/
abbrev AMSWindowCounters (r : ℕ) : Type :=
  Fin (2 * r) → Fin amsInnerK → ℤ

/-- State of the sliding-window `L₂` smooth histogram: `(currentTime, buckets)` where each bucket
stores `(startTime, amsCounters)` with `buckets.length ≤ K_max`. -/
abbrev AMSWindowState (r : ℕ) : Type :=
  ℕ × List (ℕ × AMSWindowCounters r)

/-- Evaluate the median-of-means `F₂` estimate from an AMS counter array. -/
noncomputable def amsCounterEstimate {r : ℕ} (C : AMSWindowCounters r) : ℝ :=
  Cslib.median fun i ↦ 𝔼 l, ((C i l : ℤ) : ℝ) ^ 2

/-- Pruning predicate for the sliding-window `L₂` smooth histogram. -/
def keepAMS {r : ℕ} (b₁ b₂ : ℕ × AMSWindowCounters r) : Prop :=
  amsCounterEstimate b₁.2 ≤ (1 + amsTheta) ^ 2 * amsCounterEstimate b₂.2

/-- Masked deterministic sliding-window `L₂` smooth-histogram algorithm given universe mask
`mask : Fin n → Bool`, shared AMS seed `ω`, and hard bucket cap `K_max`. On `mask a = false`,
global time increments while sketch buckets stay unchanged, preserving exact sliding-window
expiration timestamps. -/
noncomputable def slidingWindowAMSAlgMasked (n r K_max : ℕ) (mask : Fin n → Bool)
    (ω : AMSWindowSeed n r) :
    Algorithm (AMSWindowState r) (Fin n) (ℕ → ℝ) where
  init := (0, [])
  update q a := by
    classical
    if mask a then
      let stepCounters (C : AMSWindowCounters r) : AMSWindowCounters r :=
        fun i l ↦ C i l + signOfFin2 (trinomialSignHash n 4 (ω i l) a)
      let bs' := (q.2.map fun b ↦ (b.1, stepCounters b.2)) ++ [(q.1, stepCounters 0)]
      exact (q.1 + 1, (pruneRightmost keepAMS bs').take K_max)
    else
      exact (q.1 + 1, q.2)
  output q W :=
    if W = 0 ∨ q.1 = 0 then 0
    else
      let start := q.1 - W
      match q.2.find? (fun b ↦ decide (start ≤ b.1)) with
      | some b => Real.sqrt (max 0 (amsCounterEstimate b.2) / (1 + amsEta0))
      | none => 0

/-- Deterministic sliding-window `L₂` smooth-histogram algorithm (`lem:ams`, `main.tex:371-378`)
given shared AMS seed `ω` and hard bucket cap `K_max`. On query `W : ℕ`, it outputs `F`
approximating `‖freqVec (activeWindow W s)‖` within `C = 17 / 16`. -/
noncomputable def slidingWindowAMSAlg (n r K_max : ℕ) (ω : AMSWindowSeed n r) :
    Algorithm (AMSWindowState r) (Fin n) (ℕ → ℝ) :=
  slidingWindowAMSAlgMasked n r K_max (fun _ ↦ true) ω

/-- Randomized sliding-window `L₂` smooth-histogram algorithm (`lem:ams`, `main.tex:371-378`). -/
noncomputable def slidingWindowAMS (n r K_max : ℕ) :
    Randomized (AMSWindowState r) (Fin n) (ℕ → ℝ) :=
  (PMF.uniformOfFintype (AMSWindowSeed n r)).map (slidingWindowAMSAlg n r K_max)

/-- A seed `ω` is good for `(mask, s)` if the AMS sketch with seed `ω` estimates `F₂` within
`amsEta0 * F₂` on every masked contiguous segment `(listSeg s a b).filter mask`. -/
def IsGoodAMSSeedMasked {n r : ℕ} (mask : Fin n → Bool) (s : List (Fin n))
    (ω : AMSWindowSeed n r) : Prop :=
  ∀ a b, a < b → b ≤ s.length →
    |(amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
        ((listSeg s a b).filter mask) -
      (freqMoment 2 ((listSeg s a b).filter mask) : ℝ)| ≤
      amsEta0 * (freqMoment 2 ((listSeg s a b).filter mask) : ℝ)

/-- Unmasked good-seed predicate for Lemma `lem:ams`. -/
def IsGoodAMSSeed {n r : ℕ} (s : List (Fin n)) (ω : AMSWindowSeed n r) : Prop :=
  ∀ a b, a < b → b ≤ s.length →
    |(amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run (listSeg s a b) -
        (freqMoment 2 (listSeg s a b) : ℝ)| ≤
      amsEta0 * (freqMoment 2 (listSeg s a b) : ℝ)

theorem isGoodAMSSeedMasked_true_iff {n r : ℕ} (s : List (Fin n)) (ω : AMSWindowSeed n r) :
    IsGoodAMSSeedMasked (fun _ ↦ true) s ω ↔ IsGoodAMSSeed s ω := by
  simp [IsGoodAMSSeedMasked, IsGoodAMSSeed]

theorem isGoodAMSSeedMasked_prefix {n r : ℕ} {mask : Fin n → Bool} {s : List (Fin n)}
    {ω : AMSWindowSeed n r} (hgood : IsGoodAMSSeedMasked mask s ω) {u : ℕ} (hu : u ≤ s.length) :
    IsGoodAMSSeedMasked mask (s.take u) ω := by
  intro a b hab hb
  have hbu : b ≤ u := by
    simp only [List.length_take, Nat.min_eq_left hu] at hb
    exact hb
  have hseg : listSeg (s.take u) a b = listSeg s a b := listSeg_take_of_le s hbu
  rw [hseg]
  exact hgood a b hab (hbu.trans hu)

theorem isGoodAMSSeed_prefix {n r : ℕ} {s : List (Fin n)} {ω : AMSWindowSeed n r}
    (hgood : IsGoodAMSSeed s ω) {u : ℕ} (hu : u ≤ s.length) :
    IsGoodAMSSeed (s.take u) ω := by
  rw [← isGoodAMSSeedMasked_true_iff] at hgood ⊢
  exact isGoodAMSSeedMasked_prefix hgood hu

private theorem amsCounterEstimate_eq_run {n r : ℕ} (ω : AMSWindowSeed n r) (t : List (Fin n)) :
    amsCounterEstimate
      (fun i l ↦ (t.map fun a ↦ signOfFin2 (trinomialSignHash n 4 (ω i l) a)).sum) =
      (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run t := by
  rw [Algorithm.run, state_amsSketch, output_amsSketch, amsCounterEstimate]

/-- Helper: filtering a subsegment of an empty-filtered segment is also empty. -/
theorem filter_listSeg_eq_nil_of_sub {α : Type*} (p : α → Bool) (s : List α)
    {a b c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hempty : (listSeg s a b).filter p = []) :
    (listSeg s c d).filter p = [] := by
  have h1 : listSeg s a b = listSeg s a c ++ listSeg s c d ++ listSeg s d b := by
    rw [listSeg_append_listSeg s hac hcd, listSeg_append_listSeg s (hac.trans hcd) hdb]
  rw [h1, List.filter_append, List.filter_append] at hempty
  simp only [List.append_eq_nil_iff] at hempty
  exact hempty.1.2

private structure AMSInvMasked {n r : ℕ} (mask : Fin n → Bool) (ω : AMSWindowSeed n r)
    (s : List (Fin n)) (q : AMSWindowState r) : Prop where
  time_eq : q.1 = s.length
  entries : ∀ b ∈ q.2, b.1 < s.length ∧ (s.drop b.1).filter mask ≠ [] ∧
    b.2 = fun i l ↦ (((s.drop b.1).filter mask).map fun a ↦
      signOfFin2 (trinomialSignHash n 4 (ω i l) a)).sum
  sorted : (q.2.map Prod.fst).Pairwise (· < ·)
  first_eq : s.filter mask ≠ [] → ∃ t₀ C, q.2.head? = some (t₀, C) ∧
    (listSeg s 0 t₀).filter mask = []
  last_eq : s.filter mask ≠ [] → ∃ t₁ C, q.2.getLast? = some (t₁, C) ∧
    (listSeg s (t₁ + 1) s.length).filter mask = []
  chain : q.2.IsChain fun b₁ b₂ ↦
    (listSeg s (b₁.1 + 1) b₂.1).filter mask = [] ∨
      ∃ c, b₂.1 < c ∧ c ≤ s.length ∧
        ‖freqVec ((listSeg s b₁.1 c).filter mask)‖ ≤
          (1 + amsDelta1) * ‖freqVec ((listSeg s b₂.1 c).filter mask)‖

private theorem ams_good_bounds_masked {n r : ℕ} {mask : Fin n → Bool} {s : List (Fin n)}
    {ω : AMSWindowSeed n r} (hgood : IsGoodAMSSeedMasked mask s ω) {a b : ℕ}
    (hab : a < b) (hb : b ≤ s.length) :
    (1 - amsEta0) * ‖freqVec ((listSeg s a b).filter mask)‖ ^ 2 ≤
        (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
          ((listSeg s a b).filter mask) ∧
      (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
          ((listSeg s a b).filter mask) ≤
        (1 + amsEta0) * ‖freqVec ((listSeg s a b).filter mask)‖ ^ 2 := by
  have h := abs_le.mp (hgood a b hab hb)
  rw [← norm_freqVec_sq] at h
  constructor <;> linarith

private theorem amsInvMasked_state_of_good {n r K K_max : ℕ} {mask : Fin n → Bool}
    {ω : AMSWindowSeed n r} {s : List (Fin n)} (hgood : IsGoodAMSSeedMasked mask s ω)
    (hK : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K) (hKmax : 2 * K ≤ K_max) :
    AMSInvMasked mask ω s ((slidingWindowAMSAlgMasked n r K_max mask ω).state s) := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [Algorithm.state, slidingWindowAMSAlgMasked],
      by simp [Algorithm.state, slidingWindowAMSAlgMasked],
      fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
      by simp [Algorithm.state, slidingWindowAMSAlgMasked]⟩
  | append_singleton s a ih =>
    have hgood_s : IsGoodAMSSeedMasked mask s ω := by
      have htake : (s ++ [a]).take s.length = s := by simp
      have hg := isGoodAMSSeedMasked_prefix hgood (u := s.length) (by simp)
      rwa [htake] at hg
    have hK_s : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K := by
      have hle : (s.length : ℝ) ^ 2 ≤ ((s ++ [a]).length : ℝ) ^ 2 := by
        have hlen : (s.length : ℝ) ≤ ((s ++ [a]).length : ℝ) := by simp
        nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
      exact hle.trans_lt hK
    have ihs := ih hgood_s hK_s
    have hst : (slidingWindowAMSAlgMasked n r K_max mask ω).state (s ++ [a]) =
        (slidingWindowAMSAlgMasked n r K_max mask ω).update
          ((slidingWindowAMSAlgMasked n r K_max mask ω).state s) a := by
      rw [Algorithm.state_append]; rfl
    rw [hst]
    set q := (slidingWindowAMSAlgMasked n r K_max mask ω).state s
    have htime := ihs.time_eq
    by_cases hma : mask a = true
    · let stepCounters (C : AMSWindowCounters r) : AMSWindowCounters r :=
        fun i l ↦ C i l + signOfFin2 (trinomialSignHash n 4 (ω i l) a)
      let bs' : List (ℕ × AMSWindowCounters r) :=
        (q.2.map fun b ↦ (b.1, stepCounters b.2)) ++ [(q.1, stepCounters 0)]
      have hupd : (slidingWindowAMSAlgMasked n r K_max mask ω).update q a =
          (q.1 + 1, (pruneRightmost keepAMS bs').take K_max) := by
        simp [slidingWindowAMSAlgMasked, hma, stepCounters, bs']
      rw [hupd]
      have hent_bs' : ∀ b ∈ bs', b.1 < (s ++ [a]).length ∧
          ((s ++ [a]).drop b.1).filter mask ≠ [] ∧
          b.2 = fun i l ↦ ((((s ++ [a]).drop b.1).filter mask).map fun x ↦
            signOfFin2 (trinomialSignHash n 4 (ω i l) x)).sum := by
        intro b hb
        simp only [bs', List.mem_append, List.mem_map, List.mem_singleton] at hb
        rcases hb with ⟨b₀, hb₀, rfl⟩ | rfl
        · obtain ⟨hlt, _, hcnt⟩ := ihs.entries b₀ hb₀
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [List.drop_append_of_le_length hlt.le, List.filter_append]
            simp [hma]
          · funext i l
            simp only [stepCounters, hcnt, List.drop_append_of_le_length hlt.le, List.filter_append,
              List.filter_cons, hma, ↓reduceIte, List.filter_nil, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
        · refine ⟨by simp [htime], ?_, ?_⟩
          · rw [htime, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
            simp [hma]
          · funext i l
            simp [stepCounters, htime, hma]
      have hsorted_bs' : (bs'.map Prod.fst).Pairwise (· < ·) := by
        have hmap : bs'.map Prod.fst = q.2.map Prod.fst ++ [q.1] := by
          simp [bs', List.map_map, Function.comp_def]
        rw [hmap, List.pairwise_append]
        refine ⟨ihs.sorted, List.pairwise_singleton _ _, ?_⟩
        intro t ht t' ht'
        simp only [List.mem_singleton] at ht'
        subst ht'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        rw [htime]
        exact (ihs.entries b hb).1
      have hpr_len : (pruneRightmost keepAMS bs').length ≤ K_max := by
        set pr := pruneRightmost keepAMS bs'
        have hle2K : pr.length ≤ 2 * K := by
          by_contra hgt
          push Not at hgt
          have hpr_ent : ∀ b ∈ pr, b.1 < (s ++ [a]).length ∧
              ((s ++ [a]).drop b.1).filter mask ≠ [] ∧
              amsCounterEstimate b.2 =
                (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
                  ((listSeg (s ++ [a]) b.1 (s ++ [a]).length).filter mask) := by
            intro b hb
            obtain ⟨hlt, hne, hcnt⟩ := hent_bs' b ((pruneRightmost_sublist keepAMS bs').subset hb)
            refine ⟨hlt, hne, ?_⟩
            rw [hcnt, listSeg_self_length, amsCounterEstimate_eq_run]
          have hskip : ∀ (i : ℕ) (hi : i + 2 < pr.length),
              amsDecayGamma *
                  ‖freqVec ((listSeg (s ++ [a]) (pr[i + 2]).1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
                ‖freqVec ((listSeg (s ++ [a]) (pr[i]).1 (s ++ [a]).length).filter mask)‖ ^ 2 := by
            intro i hi
            have hnot := pruneRightmost_skip_not_keep keepAMS bs' i hi
            simp only [keepAMS, not_le] at hnot
            obtain ⟨hlt1, -, heq1⟩ := hpr_ent (pr[i]) (List.getElem_mem _)
            obtain ⟨hlt2, -, heq2⟩ := hpr_ent (pr[i + 2]) (List.getElem_mem _)
            rw [heq1, heq2] at hnot
            have hb1 := ams_good_bounds_masked hgood hlt1 le_rfl
            have hb2 := ams_good_bounds_masked hgood hlt2 le_rfl
            have hrat : amsDecayGamma * (1 + amsEta0) ≤ (1 + amsTheta) ^ 2 * (1 - amsEta0) := by
              norm_num [amsDecayGamma, amsEta0, amsTheta]
            have hnn2 :
                0 ≤ ‖freqVec ((listSeg (s ++ [a]) (pr[i + 2]).1 (s ++ [a]).length).filter mask)‖ ^
                  2 :=
              sq_nonneg _
            have h1 : (1 + amsTheta) ^ 2 * (1 - amsEta0) *
                ‖freqVec ((listSeg (s ++ [a]) (pr[i + 2]).1 (s ++ [a]).length).filter mask)‖ ^ 2 <
                (1 + amsEta0) *
                  ‖freqVec ((listSeg (s ++ [a]) (pr[i]).1 (s ++ [a]).length).filter mask)‖ ^ 2 := by
              nlinarith [hb1.2, hb2.1, hnot, show (0 : ℝ) < (1 + amsTheta) ^ 2 by
                norm_num [amsTheta]]
            have h2 : amsDecayGamma * (1 + amsEta0) *
                ‖freqVec ((listSeg (s ++ [a]) (pr[i + 2]).1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
                (1 + amsTheta) ^ 2 * (1 - amsEta0) *
                ‖freqVec ((listSeg (s ++ [a]) (pr[i + 2]).1 (s ++ [a]).length).filter mask)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hrat hnn2
            have hpos_e : (0 : ℝ) < 1 + amsEta0 := by norm_num [amsEta0]
            nlinarith
          have hgeom := geom_growth_of_skip pr
            (fun b ↦ ‖freqVec ((listSeg (s ++ [a]) b.1 (s ++ [a]).length).filter mask)‖ ^ 2)
            (by norm_num [amsDecayGamma]) hskip K (by omega)
          have hne_last := (hpr_ent (pr[2 * K]) (List.getElem_mem _)).2.1
          have hge1 : (1 : ℝ) ≤
              ‖freqVec ((listSeg (s ++ [a]) (pr[2 * K]).1 (s ++ [a]).length).filter mask)‖ ^ 2 := by
            rw [listSeg_self_length]
            have h1 := one_le_norm_freqVec_of_ne_nil hne_last
            nlinarith
          have hle_m2 :
              ‖freqVec ((listSeg (s ++ [a]) (pr[0]).1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
                ((s ++ [a]).length : ℝ) ^ 2 := by
            have h1 := norm_freqVec_sq_le_len_sq
              ((listSeg (s ++ [a]) (pr[0]).1 (s ++ [a]).length).filter mask)
            have hlen :
                (((listSeg (s ++ [a]) (pr[0]).1 (s ++ [a]).length).filter mask).length : ℝ) ≤
                  ((s ++ [a]).length : ℝ) := by
              exact_mod_cast (List.length_filter_le _ _).trans (listSeg_length_le _ _ _)
            nlinarith [Nat.cast_nonneg (α := ℝ)
              ((listSeg (s ++ [a]) (pr[0]).1 (s ++ [a]).length).filter mask).length]
          have hpow_le : amsDecayGamma ^ K ≤ ((s ++ [a]).length : ℝ) ^ 2 := by
            calc amsDecayGamma ^ K = amsDecayGamma ^ K * 1 := (mul_one _).symm
              _ ≤ amsDecayGamma ^ K *
                  ‖freqVec ((listSeg (s ++ [a]) (pr[2 * K]).1 (s ++ [a]).length).filter mask)‖ ^
                    2 :=
                  mul_le_mul_of_nonneg_left hge1 (pow_nonneg (by norm_num [amsDecayGamma]) K)
              _ ≤ ‖freqVec ((listSeg (s ++ [a]) (pr[0]).1 (s ++ [a]).length).filter mask)‖ ^ 2 :=
                  hgeom
              _ ≤ ((s ++ [a]).length : ℝ) ^ 2 := hle_m2
          linarith
        exact hle2K.trans hKmax
      rw [List.take_of_length_le hpr_len]
      have hch_bs' : bs'.IsChain fun b₁ b₂ ↦
          (listSeg (s ++ [a]) (b₁.1 + 1) b₂.1).filter mask = [] ∨
            ∃ c, b₂.1 < c ∧ c ≤ (s ++ [a]).length ∧
              ‖freqVec ((listSeg (s ++ [a]) b₁.1 c).filter mask)‖ ≤
                (1 + amsDelta1) * ‖freqVec ((listSeg (s ++ [a]) b₂.1 c).filter mask)‖ := by
        let f : ℕ × AMSWindowCounters r → ℕ × AMSWindowCounters r :=
          fun b ↦ (b.1, stepCounters b.2)
        have hch_map : (q.2.map f).IsChain fun b₁ b₂ ↦
            (listSeg (s ++ [a]) (b₁.1 + 1) b₂.1).filter mask = [] ∨
              ∃ c, b₂.1 < c ∧ c ≤ (s ++ [a]).length ∧
                ‖freqVec ((listSeg (s ++ [a]) b₁.1 c).filter mask)‖ ≤
                  (1 + amsDelta1) * ‖freqVec ((listSeg (s ++ [a]) b₂.1 c).filter mask)‖ := by
          rw [List.isChain_map]
          have hch_mem : ∀ (i : ℕ) (hi : i + 1 < q.2.length),
              ((listSeg s ((q.2[i]).1 + 1) (q.2[i + 1]).1).filter mask = [] ∨
                ∃ c, (q.2[i + 1]).1 < c ∧ c ≤ s.length ∧
                  ‖freqVec ((listSeg s (q.2[i]).1 c).filter mask)‖ ≤
                    (1 + amsDelta1) * ‖freqVec ((listSeg s (q.2[i + 1]).1 c).filter mask)‖) →
              (listSeg (s ++ [a]) ((f q.2[i]).1 + 1) (f q.2[i + 1]).1).filter mask = [] ∨
                ∃ c, (f q.2[i + 1]).1 < c ∧ c ≤ (s ++ [a]).length ∧
                  ‖freqVec ((listSeg (s ++ [a]) (f q.2[i]).1 c).filter mask)‖ ≤
                    (1 + amsDelta1) * ‖freqVec ((listSeg (s ++ [a]) (f q.2[i + 1]).1 c).filter
                      mask)‖ := by
            intro i hi h
            have hlt2 := (ihs.entries (q.2[i + 1]) (List.getElem_mem _)).1
            rcases h with h1 | ⟨c, hltc, hlec, hnorm⟩
            · left
              simp only [f, listSeg_append_singleton_of_le s a hlt2.le]
              exact h1
            · right
              refine ⟨c, hltc, hlec.trans (by simp), ?_⟩
              simp only [f, listSeg_append_singleton_of_le s a hlec]
              exact hnorm
          rw [List.isChain_iff_getElem]
          exact fun i hi ↦ hch_mem i hi ((List.isChain_iff_getElem.mp ihs.chain) i hi)
        rw [List.isChain_append]
        refine ⟨hch_map, List.isChain_singleton _, ?_⟩
        intro b₁ hb₁ b₂ hb₂
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb₂
        subst hb₂
        rw [List.getLast?_map] at hb₁
        by_cases hsf : s.filter mask = []
        · have hqnil : q.2 = [] := by
            cases hq2 : q.2 with
            | nil => rfl
            | cons b tl =>
              have hne := (ihs.entries b (by simp [hq2])).2.1
              have hdrop : (s.drop b.1).filter mask = [] := by
                rw [← listSeg_self_length]
                exact filter_listSeg_eq_nil_of_sub mask s (Nat.zero_le _)
                  (ihs.entries b (by simp [hq2])).1.le le_rfl
                  (by simpa [listSeg_self_length] using hsf)
              exact absurd hdrop hne
          rw [hqnil] at hb₁
          simp at hb₁
        · obtain ⟨t₁, C_last, hlast, htail⟩ := ihs.last_eq hsf
          rw [hlast] at hb₁
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hb₁
          subst hb₁
          left
          simp only [htime, listSeg_append_singleton_of_le s a le_rfl]
          exact htail
      refine ⟨by simp [htime], ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        exact hent_bs' b ((pruneRightmost_sublist keepAMS bs').subset hb)
      · exact hsorted_bs'.sublist ((pruneRightmost_sublist keepAMS bs').map Prod.fst)
      · intro _
        rw [pruneRightmost_head?]
        by_cases hsf : s.filter mask = []
        · have hqnil : q.2 = [] := by
            cases hq2 : q.2 with
            | nil => rfl
            | cons b tl =>
              have hne := (ihs.entries b (by simp [hq2])).2.1
              have hdrop : (s.drop b.1).filter mask = [] := by
                rw [← listSeg_self_length]
                exact filter_listSeg_eq_nil_of_sub mask s (Nat.zero_le _)
                  (ihs.entries b (by simp [hq2])).1.le le_rfl
                  (by simpa [listSeg_self_length] using hsf)
              exact absurd hdrop hne
          refine ⟨s.length, stepCounters 0, by simp [bs', hqnil, htime], ?_⟩
          rw [listSeg_append_singleton_of_le s a le_rfl, listSeg_self_length, List.drop_zero]
          exact hsf
        · obtain ⟨t₀, C0, hhead, hpre⟩ := ihs.first_eq hsf
          cases hq2 : q.2 with
          | nil => rw [hq2] at hhead; simp at hhead
          | cons b0 rest =>
            rw [hq2, List.head?_cons] at hhead
            injection hhead with hb0
            subst hb0
            have ht0_lt := (ihs.entries (t₀, C0) (by simp [hq2])).1
            refine ⟨t₀, stepCounters C0, by simp [bs', hq2], ?_⟩
            rw [listSeg_append_singleton_of_le s a ht0_lt.le]
            exact hpre
      · intro _
        rw [pruneRightmost_getLast?]
        refine ⟨s.length, stepCounters 0, by simp [bs', htime], ?_⟩
        rw [show s.length + 1 = (s ++ [a]).length from by simp, listSeg_self_length,
          List.drop_length, List.filter_nil]
      · have hpr_ch := pruneRightmost_chain (keep := keepAMS) hch_bs'
        rw [List.isChain_iff_getElem] at hpr_ch ⊢
        intro i hi
        dsimp only at hi ⊢
        rcases hpr_ch i hi with h_old | h_keep
        · exact h_old
        · right
          set b₁ := (pruneRightmost keepAMS bs')[i]
          set b₂ := (pruneRightmost keepAMS bs')[i + 1]
          have hb1_ent :=
            hent_bs' b₁ ((pruneRightmost_sublist keepAMS bs').subset (List.getElem_mem _))
          have hb2_ent :=
            hent_bs' b₂ ((pruneRightmost_sublist keepAMS bs').subset (List.getElem_mem _))
          refine ⟨(s ++ [a]).length, hb2_ent.1, le_rfl, ?_⟩
          have heq1 : amsCounterEstimate b₁.2 =
              (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
                ((listSeg (s ++ [a]) b₁.1 (s ++ [a]).length).filter mask) := by
            rw [hb1_ent.2.2, listSeg_self_length, amsCounterEstimate_eq_run]
          have heq2 : amsCounterEstimate b₂.2 =
              (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
                ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask) := by
            rw [hb2_ent.2.2, listSeg_self_length, amsCounterEstimate_eq_run]
          have hkeep' : amsCounterEstimate b₁.2 ≤ (1 + amsTheta) ^ 2 * amsCounterEstimate b₂.2 :=
            h_keep
          rw [heq1, heq2] at hkeep'
          have hb1 := ams_good_bounds_masked hgood hb1_ent.1 le_rfl
          have hb2 := ams_good_bounds_masked hgood hb2_ent.1 le_rfl
          have hsq : ‖freqVec ((listSeg (s ++ [a]) b₁.1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
              ((1 + amsDelta1) *
                ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖) ^ 2 := by
            have hconst : (1 + amsTheta) ^ 2 * (1 + amsEta0) ≤
                (1 + amsDelta1) ^ 2 * (1 - amsEta0) := by
              norm_num [amsTheta, amsEta0, amsDelta1]
            have hpos1 : (0 : ℝ) < 1 - amsEta0 := by norm_num [amsEta0]
            have hnn2 :
                0 ≤ ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖ ^ 2 :=
              sq_nonneg _
            have hmul1 :
                (1 - amsEta0) *
                    ‖freqVec ((listSeg (s ++ [a]) b₁.1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
                  (1 + amsTheta) ^ 2 * (1 + amsEta0) *
                    ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖ ^ 2 := by
              nlinarith [hb1.1, hb2.2, hkeep', show (0 : ℝ) < (1 + amsTheta) ^ 2 by
                norm_num [amsTheta]]
            have hmul2 :
                (1 + amsTheta) ^ 2 * (1 + amsEta0) *
                    ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖ ^ 2 ≤
                  (1 + amsDelta1) ^ 2 * (1 - amsEta0) *
                    ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hconst hnn2
            nlinarith
          have hmul_nn : 0 ≤ (1 + amsDelta1) *
              ‖freqVec ((listSeg (s ++ [a]) b₂.1 (s ++ [a]).length).filter mask)‖ :=
            mul_nonneg (by norm_num [amsDelta1]) (norm_nonneg _)
          nlinarith [norm_nonneg
            (freqVec ((listSeg (s ++ [a]) b₁.1 (s ++ [a]).length).filter mask))]
    · have hma_f : mask a = false := Bool.eq_false_iff.mpr hma
      have hupd : (slidingWindowAMSAlgMasked n r K_max mask ω).update q a = (q.1 + 1, q.2) := by
        simp [slidingWindowAMSAlgMasked, hma_f]
      rw [hupd]
      refine ⟨by simp [htime], ?_, ihs.sorted, ?_, ?_, ?_⟩
      · intro b hb
        obtain ⟨hlt, hne, hcnt⟩ := ihs.entries b hb
        have hdrop : ((s ++ [a]).drop b.1).filter mask = (s.drop b.1).filter mask := by
          rw [List.drop_append_of_le_length hlt.le, List.filter_append]
          simp [hma_f]
        exact ⟨by simp; omega, hdrop ▸ hne, hdrop ▸ hcnt⟩
      · intro hne_sa
        have hne_s : s.filter mask ≠ [] := by
          rw [List.filter_append] at hne_sa; simpa [hma_f] using hne_sa
        obtain ⟨t₀, C, hhead, hpre⟩ := ihs.first_eq hne_s
        have ht0_lt := (ihs.entries (t₀, C) (List.mem_of_head? hhead)).1
        refine ⟨t₀, C, hhead, ?_⟩
        rw [listSeg_append_singleton_of_le s a ht0_lt.le]
        exact hpre
      · intro hne_sa
        have hne_s : s.filter mask ≠ [] := by
          rw [List.filter_append] at hne_sa; simpa [hma_f] using hne_sa
        obtain ⟨t₁, C, hlast, htail⟩ := ihs.last_eq hne_s
        have ht1_lt := (ihs.entries (t₁, C) (List.mem_of_getLast? hlast)).1
        refine ⟨t₁, C, hlast, ?_⟩
        rw [listSeg_self_length, List.drop_append_of_le_length (by omega), List.filter_append]
        simp only [List.filter_cons, hma_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.append_nil, ← listSeg_self_length]
        exact htail
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hlt2 := (ihs.entries (q.2[i + 1]) (List.getElem_mem _)).1
        rcases (List.isChain_iff_getElem.mp ihs.chain) i hi with h1 | ⟨c, hltc, hlec, hnorm⟩
        · left
          rw [listSeg_append_singleton_of_le s a hlt2.le]
          exact h1
        · right
          refine ⟨c, hltc, hlec.trans (by simp), ?_⟩
          rw [listSeg_append_singleton_of_le s a hlec, listSeg_append_singleton_of_le s a hlec]
          exact hnorm

/-- **Lemma `lem:ams` (Masked deterministic correctness on any good seed)**:
If `ω` is a good AMS seed for `(mask, s)` and `K_max ≥ 2 * K` with `s.length² < (1001 / 1000) ^ K`,
then for EVERY prefix `s.take u` (`u ≤ s.length`) and EVERY window query `W : ℕ`, the output `F`
of `slidingWindowAMSAlgMasked n r K_max mask ω` satisfies
`F ≤ ‖freqVec ((activeWindow W (s.take u)).filter mask)‖ ≤ (211 / 200) * F`. -/
theorem slidingWindowAMS_correct_of_good_masked {n r K K_max : ℕ} {mask : Fin n → Bool}
    {ω : AMSWindowSeed n r} {s : List (Fin n)} (hgood : IsGoodAMSSeedMasked mask s ω)
    (hK : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K) (hKmax : 2 * K ≤ K_max)
    {u : ℕ} (hu : u ≤ s.length) (W : ℕ) :
    let F := (slidingWindowAMSAlgMasked n r K_max mask ω).run (s.take u) W
    F ≤ ‖freqVec ((activeWindow W (s.take u)).filter mask)‖ ∧
      ‖freqVec ((activeWindow W (s.take u)).filter mask)‖ ≤ (211 / 200 : ℝ) * F := by
  set t := s.take u
  have hgood_t : IsGoodAMSSeedMasked mask t ω := isGoodAMSSeedMasked_prefix hgood hu
  have hKt : (t.length : ℝ) ^ 2 < amsDecayGamma ^ K := by
    have hle : (t.length : ℝ) ≤ (s.length : ℝ) := by
      exact_mod_cast (List.length_take_le u s).trans hu
    have hsq : (t.length : ℝ) ^ 2 ≤ (s.length : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) t.length]
    exact hsq.trans_lt hK
  have hinv := amsInvMasked_state_of_good hgood_t hKt hKmax
  set q := (slidingWindowAMSAlgMasked n r K_max mask ω).state t
  have hrun : (slidingWindowAMSAlgMasked n r K_max mask ω).run t W =
      if W = 0 ∨ q.1 = 0 then 0
      else
        match q.2.find? (fun b ↦ decide (q.1 - W ≤ b.1)) with
        | some b => Real.sqrt (max 0 (amsCounterEstimate b.2) / (1 + amsEta0))
        | none => 0 := rfl
  dsimp only
  rw [hrun]
  by_cases hzero : W = 0 ∨ q.1 = 0
  · simp only [hzero, ↓reduceIte]
    have hempty : activeWindow W t = [] := by
      rcases hzero with rfl | hq0
      · exact activeWindow_zero t
      · have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.time_eq]; exact hq0)
        rw [ht0]
        exact activeWindow_nil W
    rw [hempty, List.filter_nil, freqVec_nil]
    simp
  · simp only [hzero, ↓reduceIte]
    push Not at hzero
    obtain ⟨hW_ne, hq1_ne⟩ := hzero
    set start := q.1 - W
    have hstart_eq : start = t.length - W := by dsimp only [start]; rw [hinv.time_eq]
    have hstart_lt : start < t.length := by
      have htime := hinv.time_eq
      dsimp only [start]
      omega
    have hact : activeWindow W t = t.drop start := by
      rw [activeWindow_eq_drop, hstart_eq]
    rw [hact]
    by_cases hwin_empty : (t.drop start).filter mask = []
    · have hfind_none : q.2.find? (fun b ↦ decide (start ≤ b.1)) = none := by
        rw [List.find?_eq_none]
        intro b hb
        simp only [decide_eq_true_eq]
        intro hle
        obtain ⟨hlt, hne, _⟩ := hinv.entries b hb
        have hem : (t.drop b.1).filter mask = [] := by
          rw [← listSeg_self_length]
          exact filter_listSeg_eq_nil_of_sub mask t hle hlt.le le_rfl
            (by rwa [listSeg_self_length])
        exact hne hem
      rw [hfind_none, hwin_empty, freqVec_nil]
      simp
    · have ht_ne : t.filter mask ≠ [] := by
        intro hnil
        have : (t.drop start).filter mask = [] := by
          rw [← listSeg_self_length]
          exact filter_listSeg_eq_nil_of_sub mask t (Nat.zero_le _) hstart_lt.le le_rfl
            (by simpa [listSeg_self_length] using hnil)
        exact hwin_empty this
      obtain ⟨t₁, C_last, hlast, htail⟩ := hinv.last_eq ht_ne
      have hstart_le_t1 : start ≤ t₁ := by
        by_contra hgt
        push Not at hgt
        have : (t.drop start).filter mask = [] := by
          rw [← listSeg_self_length]
          exact filter_listSeg_eq_nil_of_sub mask t (by omega) hstart_lt.le le_rfl htail
        exact hwin_empty this
      have hex_match : ∃ b ∈ q.2, decide (start ≤ b.1) = true :=
        ⟨(t₁, C_last), List.mem_of_getLast? hlast, by simp [hstart_le_t1]⟩
      obtain ⟨b, hfind⟩ : ∃ b, q.2.find? (fun b ↦ decide (start ≤ b.1)) = some b := by
        cases hf : q.2.find? (fun b ↦ decide (start ≤ b.1)) with
        | some b => exact ⟨b, rfl⟩
        | none =>
          obtain ⟨x, hx, hdec⟩ := hex_match
          exact absurd hdec (by simp [List.find?_eq_none.mp hf x hx])
      rw [hfind]
      have hb_mem : b ∈ q.2 := List.mem_of_find?_eq_some hfind
      have hb_ent := hinv.entries b hb_mem
      have hF_est : amsCounterEstimate b.2 =
          (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
            ((listSeg t b.1 t.length).filter mask) := by
        rw [hb_ent.2.2, listSeg_self_length, amsCounterEstimate_eq_run]
      have hb_bds := ams_good_bounds_masked hgood_t hb_ent.1 le_rfl
      have hnn_est : 0 ≤ amsCounterEstimate b.2 := by
        rw [hF_est]
        have h1 : 0 ≤ (1 - amsEta0) * ‖freqVec ((listSeg t b.1 t.length).filter mask)‖ ^ 2 :=
          mul_nonneg (by norm_num [amsEta0]) (sq_nonneg _)
        linarith [hb_bds.1]
      set F := Real.sqrt (max 0 (amsCounterEstimate b.2) / (1 + amsEta0))
      have hF_eq : F = Real.sqrt (amsCounterEstimate b.2 / (1 + amsEta0)) := by
        simp only [F, max_eq_right hnn_est]
      have hF_le_b : F ≤ ‖freqVec ((t.drop b.1).filter mask)‖ := by
        rw [hF_eq, ← listSeg_self_length t b.1]
        have hdiv : amsCounterEstimate b.2 / (1 + amsEta0) ≤
            ‖freqVec ((listSeg t b.1 t.length).filter mask)‖ ^ 2 := by
          rw [hF_est, div_le_iff₀ (by norm_num [amsEta0])]
          linarith [hb_bds.2]
        calc Real.sqrt (amsCounterEstimate b.2 / (1 + amsEta0))
            ≤ Real.sqrt (‖freqVec ((listSeg t b.1 t.length).filter mask)‖ ^ 2) :=
              Real.sqrt_le_sqrt hdiv
          _ = ‖freqVec ((listSeg t b.1 t.length).filter mask)‖ := Real.sqrt_sq (norm_nonneg _)
      have hb_le_F : ‖freqVec ((t.drop b.1).filter mask)‖ ≤
          Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) * F := by
        rw [hF_eq, ← listSeg_self_length t b.1]
        have hsq : ‖freqVec ((listSeg t b.1 t.length).filter mask)‖ ^ 2 ≤
            ((1 + amsEta0) / (1 - amsEta0)) * (amsCounterEstimate b.2 / (1 + amsEta0)) := by
          rw [hF_est]
          have hpos1 : (0 : ℝ) < 1 - amsEta0 := by norm_num [amsEta0]
          have hpos2 : (0 : ℝ) < 1 + amsEta0 := by norm_num [amsEta0]
          have hcancel : (1 + amsEta0) / (1 - amsEta0) *
              ((amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
                ((listSeg t b.1 t.length).filter mask) / (1 + amsEta0)) =
              (amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
                ((listSeg t b.1 t.length).filter mask) / (1 - amsEta0) := by
            field_simp [hpos1.ne', hpos2.ne']
          rw [hcancel, le_div_iff₀ hpos1]
          linarith [hb_bds.1]
        calc ‖freqVec ((listSeg t b.1 t.length).filter mask)‖
            = Real.sqrt (‖freqVec ((listSeg t b.1 t.length).filter mask)‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (((1 + amsEta0) / (1 - amsEta0)) *
                (amsCounterEstimate b.2 / (1 + amsEta0))) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) *
                Real.sqrt (amsCounterEstimate b.2 / (1 + amsEta0)) :=
              Real.sqrt_mul (by norm_num [amsEta0]) _
      have hrat_simple : Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) ≤ 211 / 200 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num [amsEta0]
      rcases find?_bracket_of_sorted Prod.fst hinv.sorted hfind with
        ⟨hhead, hle⟩ | ⟨i, hi, hget, hlt, hle⟩
      · obtain ⟨t₀, C0, h0, hpre⟩ := hinv.first_eq ht_ne
        rw [hhead] at h0
        injection h0 with hb0
        have hb1_eq : b.1 = t₀ := congrArg Prod.fst hb0
        have hgap : (listSeg t start b.1).filter mask = [] :=
          filter_listSeg_eq_nil_of_sub mask t (Nat.zero_le _) hle (by omega) hpre
        have heq_filt : (t.drop start).filter mask = (t.drop b.1).filter mask := by
          have hsplit : t.drop start = listSeg t start b.1 ++ t.drop b.1 := by
            rw [← listSeg_self_length t start, ← listSeg_self_length t b.1]
            exact (listSeg_append_listSeg t hle hb_ent.1.le).symm
          rw [hsplit, List.filter_append, hgap, List.nil_append]
        rw [heq_filt]
        exact ⟨hF_le_b, hb_le_F.trans (mul_le_mul_of_nonneg_right hrat_simple (Real.sqrt_nonneg _))⟩
      · have hb_le_start :
            ‖freqVec ((t.drop b.1).filter mask)‖ ≤ ‖freqVec ((t.drop start).filter mask)‖ := by
          have hsplit : t.drop start = listSeg t start b.1 ++ t.drop b.1 := by
            rw [← listSeg_self_length t start, ← listSeg_self_length t b.1]
            exact (listSeg_append_listSeg t hle hb_ent.1.le).symm
          rw [hsplit, List.filter_append]
          exact norm_freqVec_le_append_right _ _
        refine ⟨hF_le_b.trans hb_le_start, ?_⟩
        by_cases heq : start = b.1
        · rw [heq]
          exact hb_le_F.trans (mul_le_mul_of_nonneg_right hrat_simple (Real.sqrt_nonneg _))
        · have hstart_lt_b : start < b.1 := Nat.lt_of_le_of_ne hle heq
          set bp := q.2[i]
          have hch := (List.isChain_iff_getElem.mp hinv.chain) i hi
          rw [hget] at hch
          rcases hch with hgap_all | ⟨c, hbc, hct, hsm_c⟩
          · have hbp_eq : q.2[i] = bp := rfl
            rw [hbp_eq] at hgap_all
            have hgap : (listSeg t start b.1).filter mask = [] :=
              filter_listSeg_eq_nil_of_sub mask t (by omega) hle le_rfl hgap_all
            have heq_filt : (t.drop start).filter mask = (t.drop b.1).filter mask := by
              have hsplit : t.drop start = listSeg t start b.1 ++ t.drop b.1 := by
                rw [← listSeg_self_length t start, ← listSeg_self_length t b.1]
                exact (listSeg_append_listSeg t hle hb_ent.1.le).symm
              rw [hsplit, List.filter_append, hgap, List.nil_append]
            rw [heq_filt]
            exact hb_le_F.trans (mul_le_mul_of_nonneg_right hrat_simple (Real.sqrt_nonneg _))
          · have hsm_t : ‖freqVec ((t.drop bp.1).filter mask)‖ ≤
                (1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2)) *
                  ‖freqVec ((t.drop b.1).filter mask)‖ := by
              have h1 : listSeg t bp.1 c = listSeg t bp.1 b.1 ++ listSeg t b.1 c :=
                (listSeg_append_listSeg t (by omega) hbc.le).symm
              have h2 : t.drop bp.1 = listSeg t bp.1 b.1 ++ listSeg t b.1 c ++
                  listSeg t c t.length := by
                rw [h1.symm, listSeg_append_listSeg t (by omega) hct, listSeg_self_length]
              have h3 : t.drop b.1 = listSeg t b.1 c ++ listSeg t c t.length := by
                rw [listSeg_append_listSeg t hbc.le hct, listSeg_self_length]
              rw [h2, h3, List.filter_append, List.filter_append, List.filter_append,
                freqVec_append, freqVec_append, freqVec_append,
                add_comm (freqVec ((listSeg t bp.1 b.1).filter mask))]
              have hsm_c' :
                  ‖freqVec ((listSeg t b.1 c).filter mask) +
                    freqVec ((listSeg t bp.1 b.1).filter mask)‖ ≤
                    (1 + amsDelta1) * ‖freqVec ((listSeg t b.1 c).filter mask)‖ := by
                rw [add_comm, ← freqVec_append, ← List.filter_append, ← h1]
                exact hsm_c
              exact (l2_smooth_general (by norm_num [amsDelta1])
                (fun _ ↦ by simp [freqVec_apply]) (fun _ ↦ by simp [freqVec_apply])
                (fun _ ↦ by simp [freqVec_apply]) hsm_c').2
            have hstart_le_bp :
                ‖freqVec ((t.drop start).filter mask)‖ ≤ ‖freqVec ((t.drop bp.1).filter mask)‖ := by
              have hsplit : t.drop bp.1 = listSeg t bp.1 start ++ t.drop start := by
                rw [← listSeg_self_length t bp.1, ← listSeg_self_length t start]
                exact (listSeg_append_listSeg t hlt.le hstart_lt.le).symm
              rw [hsplit, List.filter_append]
              exact norm_freqVec_le_append_right _ _
            have hcoef : (1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2)) *
                Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) ≤ 211 / 200 := by
              have hsq1 : Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2) ≤ 52 / 1000 := by
                rw [Real.sqrt_le_left (by norm_num)]
                norm_num [amsDelta1]
              have hsq2 : ((1 + (52 / 1000 : ℝ)) *
                  Real.sqrt ((1 + amsEta0) / (1 - amsEta0))) ^ 2 ≤ (211 / 200 : ℝ) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num [amsEta0])]
                norm_num [amsEta0]
              have hprod2 : (1 + (52 / 1000 : ℝ)) * Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) ≤
                  211 / 200 := by
                nlinarith [Real.sqrt_nonneg ((1 + amsEta0) / (1 - amsEta0))]
              have hmul := mul_le_mul_of_nonneg_right (by linarith :
                1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2) ≤ 1 + (52 / 1000 : ℝ))
                (Real.sqrt_nonneg ((1 + amsEta0) / (1 - amsEta0)))
              exact hmul.trans hprod2
            calc ‖freqVec ((t.drop start).filter mask)‖
                ≤ ‖freqVec ((t.drop bp.1).filter mask)‖ := hstart_le_bp
              _ ≤ (1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2)) *
                    ‖freqVec ((t.drop b.1).filter mask)‖ := hsm_t
              _ ≤ (1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2)) *
                    (Real.sqrt ((1 + amsEta0) / (1 - amsEta0)) * F) :=
                  mul_le_mul_of_nonneg_left hb_le_F (by positivity)
              _ = ((1 + Real.sqrt (2 * amsDelta1 + amsDelta1 ^ 2)) *
                    Real.sqrt ((1 + amsEta0) / (1 - amsEta0))) * F := by ring
              _ ≤ (211 / 200 : ℝ) * F := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

/-- **Lemma `lem:ams` (Deterministic correctness on any good seed, `main.tex:371-378`)**:
If `ω` is a good AMS seed for `s` and `K_max ≥ 2 * K` with `s.length² < (1001 / 1000) ^ K`, then
for EVERY prefix `s.take u` (`u ≤ s.length`) and EVERY window query `W : ℕ`, the output `F` of
`slidingWindowAMSAlg n r K_max ω` satisfies
`F ≤ ‖freqVec (activeWindow W (s.take u))‖ ≤ (211 / 200) * F` (and hence `≤ (17 / 16) * F`). -/
theorem slidingWindowAMS_correct_of_good {n r K K_max : ℕ} {ω : AMSWindowSeed n r}
    {s : List (Fin n)} (hgood : IsGoodAMSSeed s ω)
    (hK : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K) (hKmax : 2 * K ≤ K_max)
    {u : ℕ} (hu : u ≤ s.length) (W : ℕ) :
    let F := (slidingWindowAMSAlg n r K_max ω).run (s.take u) W
    F ≤ ‖freqVec (activeWindow W (s.take u))‖ ∧
      ‖freqVec (activeWindow W (s.take u))‖ ≤ (211 / 200 : ℝ) * F := by
  have h := slidingWindowAMS_correct_of_good_masked (mask := fun _ ↦ true)
    ((isGoodAMSSeedMasked_true_iff s ω).mpr hgood) hK hKmax hu W
  simpa [slidingWindowAMSAlg] using h

/-- Union bound over all contiguous sub-intervals `[a, b)` of `s` (masked): the fraction of bad
AMS seeds is at most `s.length ^ 2 * (8 / 9) ^ r`. -/
theorem dens_badAMSSeedMasked_le {n r : ℕ} (mask : Fin n → Bool) (s : List (Fin n))
    [DecidablePred fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeedMasked mask s ω] :
    (dens (Finset.univ.filter fun ω : AMSWindowSeed n r ↦
        ¬IsGoodAMSSeedMasked mask s ω) : ℝ) ≤
      (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r := by
  classical
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range s.length ×ˢ Finset.Icc 1 s.length).filter fun p ↦ p.1 < p.2
  let badPair (p : ℕ × ℕ) : Finset (AMSWindowSeed n r) :=
    Finset.univ.filter fun ω ↦
      amsEta0 * (freqMoment 2 ((listSeg s p.1 p.2).filter mask) : ℝ) <
        |(amsSketch (trinomialSignHash n 4) signOfFin2 r amsInnerK ω).run
            ((listSeg s p.1 p.2).filter mask) -
          (freqMoment 2 ((listSeg s p.1 p.2).filter mask) : ℝ)|
  have hsub : (Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeedMasked mask s ω) ⊆
      pairs.biUnion badPair := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGoodAMSSeedMasked, not_forall,
      not_le] at hω
    obtain ⟨a, b, hab, hb, hgt⟩ := hω
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega, hb⟩, hab⟩
    · simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hgt
  have hpair_dens : ∀ p ∈ pairs, (dens (badPair p) : ℝ) ≤ (8 / 9 : ℝ) ^ r := fun p _ ↦
    dens_amsSketch_error_le (isKWiseIndependentHash_trinomialSignHash n 4) signOfFin2_sq
      sum_signOfFin2 (η := amsEta0) (by norm_num [amsEta0])
      (by norm_num [amsInnerK, amsEta0]) ((listSeg s p.1 p.2).filter mask)
  have hpairs_card : pairs.card ≤ s.length ^ 2 := by
    calc pairs.card
        ≤ (Finset.range s.length ×ˢ Finset.Icc 1 s.length).card := Finset.card_filter_le _ _
      _ = s.length * s.length := by simp [Finset.card_product]
      _ = s.length ^ 2 := (sq s.length).symm
  have hstep1 :
      (dens (Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeedMasked mask s ω) : ℝ) ≤
        (dens (pairs.biUnion badPair) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_mono hsub)
  have hstep2 : (dens (pairs.biUnion badPair) : ℝ) ≤ ∑ p ∈ pairs, (dens (badPair p) : ℝ) := by
    simp only [Finset.nnratCast_dens]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_biUnion_le
  calc (dens (Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeedMasked mask s ω) : ℝ)
      ≤ ∑ p ∈ pairs, (dens (badPair p) : ℝ) := hstep1.trans hstep2
    _ ≤ ∑ _p ∈ pairs, (8 / 9 : ℝ) ^ r := Finset.sum_le_sum hpair_dens
    _ = (pairs.card : ℝ) * (8 / 9 : ℝ) ^ r := by simp [Finset.sum_const]
    _ ≤ (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hpairs_card

/-- Union bound over all contiguous sub-intervals `[a, b)` of `s`: the fraction of bad AMS seeds
is at most `s.length ^ 2 * (8 / 9) ^ r`. -/
theorem dens_badAMSSeed_le {n r : ℕ} (s : List (Fin n))
    [DecidablePred fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeed s ω] :
    (dens (Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeed s ω) : ℝ) ≤
      (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r := by
  classical
  have h := dens_badAMSSeedMasked_le (r := r) (fun _ ↦ true) s
  refine (le_of_eq (by congr 2; ext ω; simp [isGoodAMSSeedMasked_true_iff])).trans h

theorem slidingWindowAMSAlgMasked_run_nonneg {n r K_max : ℕ} (mask : Fin n → Bool)
    (ω : AMSWindowSeed n r) (s : List (Fin n)) (W : ℕ) :
    0 ≤ (slidingWindowAMSAlgMasked n r K_max mask ω).run s W := by
  change 0 ≤ if W = 0 ∨ ((slidingWindowAMSAlgMasked n r K_max mask ω).state s).1 = 0 then 0
    else
      match ((slidingWindowAMSAlgMasked n r K_max mask ω).state s).2.find? _ with
      | some b => Real.sqrt (max 0 (amsCounterEstimate b.2) / (1 + amsEta0))
      | none => 0
  split_ifs
  · exact le_rfl
  · split
    · exact Real.sqrt_nonneg _
    · exact le_rfl

theorem slidingWindowAMSAlg_run_nonneg {n r K_max : ℕ} (ω : AMSWindowSeed n r)
    (s : List (Fin n)) (W : ℕ) :
    0 ≤ (slidingWindowAMSAlg n r K_max ω).run s W :=
  slidingWindowAMSAlgMasked_run_nonneg (fun _ ↦ true) ω s W

/-- **Lemma `lem:ams` (Randomized correctness, `main.tex:371-378`)**:
On every stream of length at most `m`, `slidingWindowAMS n r K_max` simultaneously outputs
`F ≤ ‖freqVec (activeWindow W s)‖ ≤ (17 / 16) * F` for all `W : ℕ` with error probability at most
`δ`, whenever `m² < (1001 / 1000) ^ K`, `2 * K ≤ K_max`, and `m² * (8 / 9) ^ r ≤ δ`. -/
theorem solves_slidingWindowAMS {n r K K_max m : ℕ} {δ : ℝ}
    (hK : (m : ℝ) ^ 2 < amsDecayGamma ^ K) (hKmax : 2 * K ≤ K_max)
    (hδ : (m : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r ≤ δ) :
    (slidingWindowAMS n r K_max).Solves δ
      (fun s out ↦ ∀ W : ℕ,
        out W ≤ ‖freqVec (activeWindow W s)‖ ∧
          ‖freqVec (activeWindow W s)‖ ≤ (17 / 16 : ℝ) * out W) m := by
  classical
  intro s hs
  rw [slidingWindowAMS, Randomized.errorProb_map_uniformOfFintype]
  have hsub :
      (Finset.univ.filter fun ω : AMSWindowSeed n r ↦
          ¬∀ W : ℕ, (slidingWindowAMSAlg n r K_max ω).run s W ≤ ‖freqVec (activeWindow W s)‖ ∧
            ‖freqVec (activeWindow W s)‖ ≤
              (17 / 16 : ℝ) * (slidingWindowAMSAlg n r K_max ω).run s W) ⊆
        Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeed s ω := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro hgood
    apply hω
    intro W
    have hKs : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K := by
      have h1 : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
      have h2 : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
      exact h2.trans_lt hK
    have hcor := slidingWindowAMS_correct_of_good hgood hKs hKmax (u := s.length) le_rfl W
    rw [List.take_length] at hcor
    refine ⟨hcor.1, hcor.2.trans ?_⟩
    have hF_nn := slidingWindowAMSAlg_run_nonneg (K_max := K_max) ω s W
    nlinarith
  have hlen2 : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have h1 : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
    nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
  calc (dens _ : ℝ)
      ≤ (dens (Finset.univ.filter fun ω : AMSWindowSeed n r ↦ ¬IsGoodAMSSeed s ω) : ℝ) :=
        NNRat.cast_le.mpr (Finset.dens_mono hsub)
    _ ≤ (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r := dens_badAMSSeed_le s
    _ ≤ (m : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hlen2 (by positivity)
    _ ≤ δ := hδ

/-- Every reachable state of `slidingWindowAMSAlgMasked` on streams of length `≤ m` has time `≤ m`,
at most `K_max` buckets, timestamps `< m`, and all counters in `[-m, m]`. -/
theorem slidingWindowAMSAlgMasked_state_bounds {n r K_max : ℕ} (mask : Fin n → Bool)
    (ω : AMSWindowSeed n r) (s : List (Fin n)) :
    let q := (slidingWindowAMSAlgMasked n r K_max mask ω).state s
    q.1 = s.length ∧ q.2.length ≤ K_max ∧
      ∀ b ∈ q.2, b.1 < s.length ∧ ∀ i l, |b.2 i l| ≤ (s.length : ℤ) := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, Nat.zero_le _, by simp [Algorithm.state, slidingWindowAMSAlgMasked]⟩
  | append_singleton s a ih =>
    have hst : (slidingWindowAMSAlgMasked n r K_max mask ω).state (s ++ [a]) =
        (slidingWindowAMSAlgMasked n r K_max mask ω).update
          ((slidingWindowAMSAlgMasked n r K_max mask ω).state s) a := by
      rw [Algorithm.state_append]; rfl
    rw [hst]
    set q := (slidingWindowAMSAlgMasked n r K_max mask ω).state s
    obtain ⟨htime, hlen, hent⟩ := ih
    by_cases hma : mask a = true
    · let stepCounters (C : AMSWindowCounters r) : AMSWindowCounters r :=
        fun i l ↦ C i l + signOfFin2 (trinomialSignHash n 4 (ω i l) a)
      let bs' := (q.2.map fun b ↦ (b.1, stepCounters b.2)) ++ [(q.1, stepCounters 0)]
      have hupd : (slidingWindowAMSAlgMasked n r K_max mask ω).update q a =
          (q.1 + 1, (pruneRightmost keepAMS bs').take K_max) := by
        simp [slidingWindowAMSAlgMasked, hma, stepCounters, bs']
      rw [hupd]
      refine ⟨by simp [htime], List.length_take_le _ _, fun b hb ↦ ?_⟩
      have hb_pr : b ∈ pruneRightmost keepAMS bs' := List.mem_of_mem_take hb
      have hb_bs' : b ∈ bs' := (pruneRightmost_sublist keepAMS bs').subset hb_pr
      simp only [bs', List.mem_append, List.mem_map, List.mem_singleton] at hb_bs'
      rcases hb_bs' with ⟨b₀, hb₀, rfl⟩ | rfl
      · obtain ⟨hlt, hbdd⟩ := hent b₀ hb₀
        refine ⟨by simp; omega, fun i l ↦ ?_⟩
        have h1 : |b₀.2 i l + signOfFin2 (trinomialSignHash n 4 (ω i l) a)| ≤
            |b₀.2 i l| + |signOfFin2 (trinomialSignHash n 4 (ω i l) a)| := abs_add_le _ _
        have h2 := abs_signOfFin2 (trinomialSignHash n 4 (ω i l) a)
        have h3 := hbdd i l
        simp only [stepCounters, List.length_append, List.length_singleton, Nat.cast_add,
          Nat.cast_one]
        omega
      · refine ⟨by simp [htime], fun i l ↦ ?_⟩
        simp only [stepCounters, Pi.zero_apply, zero_add, List.length_append, List.length_singleton,
          Nat.cast_add, Nat.cast_one]
        have h2 := abs_signOfFin2 (trinomialSignHash n 4 (ω i l) a)
        omega
    · have hma_f : mask a = false := Bool.eq_false_iff.mpr hma
      have hupd : (slidingWindowAMSAlgMasked n r K_max mask ω).update q a = (q.1 + 1, q.2) := by
        simp [slidingWindowAMSAlgMasked, hma_f]
      rw [hupd]
      refine ⟨by simp [htime], hlen, fun b hb ↦ ?_⟩
      obtain ⟨hlt, hbdd⟩ := hent b hb
      exact ⟨by simp; omega, fun i l ↦ (hbdd i l).trans (by simp)⟩

theorem slidingWindowAMSAlg_state_bounds {n r K_max : ℕ} (ω : AMSWindowSeed n r)
    (s : List (Fin n)) :
    let q := (slidingWindowAMSAlg n r K_max ω).state s
    q.1 = s.length ∧ q.2.length ≤ K_max ∧
      ∀ b ∈ q.2, b.1 < s.length ∧ ∀ i l, |b.2 i l| ≤ (s.length : ℤ) :=
  slidingWindowAMSAlgMasked_state_bounds (fun _ ↦ true) ω s

/-- **Lemma `lem:ams` (Space bound, `main.tex:377`)**:
`slidingWindowAMS n r K_max` stores at most `K_max` checkpoints, each holding `2 * r * amsInnerK`
counters in `[-m, m]` (`O(log m · log(m / δ))` counters = `O(log² n)` words, `O(log³ n)` bits),
and uses at most `b` bits of memory whenever
`(m + 1) * (K_max + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_max ≤ 2 ^ b`. -/
theorem spaceLE_slidingWindowAMS {n r K_max m b : ℕ}
    (hb : (m + 1) * (K_max + 1) *
      ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_max ≤ 2 ^ b) :
    (slidingWindowAMS n r K_max).SpaceLE m b := by
  classical
  intro A hA
  rw [slidingWindowAMS, PMF.support_map] at hA
  obtain ⟨ω, -, rfl⟩ := hA
  let Cset : Finset (AMSWindowCounters r) :=
    Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let Bset : Finset (ℕ × AMSWindowCounters r) := Finset.range (m + 1) ×ˢ Cset
  let T : Finset (AMSWindowState r) := Finset.range (m + 1) ×ˢ boundedLists Bset K_max
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨htime, hlen, hent⟩ := slidingWindowAMSAlg_state_bounds (K_max := K_max) ω s
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    refine ⟨by omega, mem_boundedLists hlen fun c hc ↦ ?_⟩
    obtain ⟨hlt, hbdd⟩ := hent c hc
    simp only [Bset, Cset, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
      Finset.mem_Icc]
    refine ⟨by omega, fun i l ↦ ?_⟩
    have h1 := abs_le.mp (hbdd i l)
    omega
  · have hC : Cset.card = (2 * m + 1) ^ (2 * r * amsInnerK) := by
      dsimp only [Cset]
      rw [Fintype.card_piFinset_Icc, Fintype.card_fin, Fintype.card_fin]
    have hB : Bset.card = (m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK) := by
      simp [Bset, Finset.card_product, Finset.card_range, hC]
    have hB_pos : 1 ≤ Bset.card := by
      rw [hB]
      exact Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) _)
    have hbl := card_boundedLists_le Bset K_max
    rw [max_eq_left hB_pos, hB] at hbl
    calc T.card = (m + 1) * (boundedLists Bset K_max).card := by
          simp [T, Finset.card_product, Finset.card_range]
      _ ≤ (m + 1) * ((K_max + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_max) :=
          Nat.mul_le_mul_left (m + 1) hbl
      _ = (m + 1) * (K_max + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_max := by
          ring
      _ ≤ 2 ^ b := hb

end Papers.arxiv_2109_01635
