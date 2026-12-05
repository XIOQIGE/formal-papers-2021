module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.AgeTestFunctions

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Space of Marks $(\mathcal{A}, \rho)$

Formalization of the space of finite age multisets `MarkSpace σ` equipped with the series metric
$\rho$, uniqueness of finite age multisets from the exponential test family $w_{k,n}$, coincidence
of the $\rho$-metric topology with the weak topology of counting measures on `CompactAge`, and its
completeness, local compactness, separability, and Polish / standard Borel structure.

## Main declarations

- **Uniqueness of mark multisets**: `Papers.arxiv_2112_04992.eq_of_sum_markTestW_eq`.
- **Mark space & metric**: `Papers.arxiv_2112_04992.MarkSpace`,
  `Papers.arxiv_2112_04992.markMult`, `Papers.arxiv_2112_04992.markCard`,
  `Papers.arxiv_2112_04992.markDistPart`, `Papers.arxiv_2112_04992.summable_markDist`,
  `Papers.arxiv_2112_04992.markDist`, `Papers.arxiv_2112_04992.markSpace_dist_def`,
  `Papers.arxiv_2112_04992.markSpace_dist_ge_of_card_ne`.
- **Weak topology & Polish structure**: `Papers.arxiv_2112_04992.markWeakTopology`,
  `Papers.arxiv_2112_04992.topologicalSpace_markSpace_eq_weak`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.1 lines 365–459):
- `\label{uM1pn}`, `\label{uM3}`: `eq_of_sum_markTestW_eq`.
- `\label{uM6}`, `\label{uM2pn}`: `MarkSpace`, `markMult`, `markDistPart`, `summable_markDist`,
  `markDist`, `markWeakTopology`, `topologicalSpace_markSpace_eq_weak`, `CompleteSpace`,
  `LocallyCompactSpace`, `SeparableSpace`, `PolishSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Uniqueness of finite age multisets from $w_{k,n}$ -/

private lemma multiset_split_count (c : Multiset ℝ≥0) (x : ℝ≥0) :
    c = Multiset.replicate (c.count x) x + c.filter (· ≠ x) := by
  classical
  ext y; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy, Ne.symm hy]

private lemma analyticOnNhd_sum_cexp (n : ℕ+) (a : Multiset ℝ≥0) :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦
      (a.map (fun α ↦ Complex.exp (-ζ * (markTestU n α : ℂ)))).sum) Set.univ := by
  induction a using Multiset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | cons α s ih =>
    simpa [Pi.add_def, Multiset.map_cons, Multiset.sum_cons] using
      (((analyticOnNhd_id.neg).mul analyticOnNhd_const).cexp :
        AnalyticOnNhd ℂ (fun ζ : ℂ ↦ Complex.exp (-ζ * (markTestU n α : ℂ))) Set.univ).add ih

private lemma eq_of_forall_real_sum_exp_markTestU {b b' : Multiset ℝ≥0}
    (hb : ∀ α ∈ b, 0 < α) (hb' : ∀ α ∈ b', 0 < α)
    (h : ∀ (ζ : ℝ) (n : ℕ+), (b.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum =
      (b'.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum) : b = b' := by
  classical
  have h_ind : ∀ (N : ℕ) (b b' : Multiset ℝ≥0), b.card + b'.card ≤ N →
      (∀ α ∈ b, 0 < α) → (∀ α ∈ b', 0 < α) →
      (∀ (ζ : ℝ) (n : ℕ+), (b.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum =
        (b'.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum) → b = b' := by
    intro N; induction N with
    | zero =>
      intro b b' hcard _ _ _
      rw [Multiset.card_eq_zero.mp (by omega : b.card = 0),
        Multiset.card_eq_zero.mp (by omega : b'.card = 0)]
    | succ N ih =>
      intro b b' hcard hb hb' hsum
      by_cases hemp : b = 0 ∧ b' = 0
      · rw [hemp.1, hemp.2]
      · have hne : (b.toFinset ∪ b'.toFinset).Nonempty := by
          rcases not_and_or.mp hemp with hb0 | hb'0
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hb0
            exact ⟨x, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx)⟩
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hb'0
            exact ⟨x, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)⟩
        let αb : ℝ≥0 := (b.toFinset ∪ b'.toFinset).min' hne
        have hαb_mem : αb ∈ b ∨ αb ∈ b' := by
          simpa [αb, Finset.mem_union, Multiset.mem_toFinset] using
            Finset.min'_mem (b.toFinset ∪ b'.toFinset) hne
        have hαb_pos_r : 0 < (αb : ℝ) := NNReal.coe_pos.mpr (hαb_mem.elim (hb αb) (hb' αb))
        let n : ℕ+ := ⟨Nat.floor (2 / (αb : ℝ) ^ 3) + 1, Nat.succ_pos _⟩
        have hn_gt : 2 < (n : ℝ) * (αb : ℝ) ^ 3 := by
          have hfl := Nat.lt_floor_add_one (2 / (αb : ℝ) ^ 3)
          rw [show (n : ℝ) = (Nat.floor (2 / (αb : ℝ) ^ 3) : ℝ) + 1 by simp [n]]
          exact (div_lt_iff₀ (by positivity)).mp hfl
        have hlim_aux : ∀ (c : Multiset ℝ≥0), (∀ α ∈ c, αb ≤ α) →
            Filter.Tendsto (fun ζ : ℝ ↦ Real.exp (ζ * markTestU n αb) *
                (c.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum)
              Filter.atBot (𝓝 (c.count αb : ℝ)) := by
          intro c hc; induction c using Multiset.induction_on with
          | empty => simp
          | cons α s ihs =>
            have hterm : Filter.Tendsto (fun ζ : ℝ ↦
                Real.exp (ζ * markTestU n αb) * Real.exp (-ζ * markTestU n α))
                Filter.atBot (𝓝 (if α = αb then (1 : ℝ) else 0)) := by
              simp_rw [show ∀ ζ : ℝ, Real.exp (ζ * markTestU n αb) * Real.exp (-ζ * markTestU n α) =
                Real.exp (ζ * (markTestU n αb - markTestU n α)) from fun ζ ↦ by
                  rw [← Real.exp_add]; congr 1; ring]
              by_cases h_eq : α = αb
              · subst h_eq; simp
              · have h_lt := lt_of_le_of_ne (hc α (Multiset.mem_cons_self _ _)) (Ne.symm h_eq)
                have hpow := pow_le_pow_left₀ αb.coe_nonneg
                  (show (αb : ℝ) ≤ α by exact_mod_cast h_lt.le) 3
                have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (n : ℕ))
                have h_diff_pos := sub_pos.mpr (strictAntiOn_markTestU n hn_gt
                  (show 2 < (n : ℝ) * (α : ℝ) ^ 3 by linarith [hn_gt, hmul]) h_lt)
                have h_tend : Filter.Tendsto
                    (fun ζ : ℝ ↦ Real.exp (ζ * (markTestU n αb - markTestU n α)))
                    Filter.atBot (𝓝 0) := Real.tendsto_exp_atBot.comp
                  (Filter.Tendsto.atBot_mul_const h_diff_pos Filter.tendsto_id)
                simpa only [h_eq, ↓reduceIte] using h_tend
            have h_all := hterm.add (ihs fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx))
            rw [show (fun ζ : ℝ ↦ Real.exp (ζ * markTestU n αb) *
                  ((α ::ₘ s).map (fun x ↦ Real.exp (-ζ * markTestU n x))).sum) =
                fun ζ : ℝ ↦ Real.exp (ζ * markTestU n αb) * Real.exp (-ζ * markTestU n α) +
                  Real.exp (ζ * markTestU n αb) *
                    (s.map (fun x ↦ Real.exp (-ζ * markTestU n x))).sum from
              funext fun ζ ↦ by simp [Multiset.map_cons, Multiset.sum_cons, mul_add]]
            convert h_all using 2
            by_cases h_eq : α = αb
            · subst h_eq; simp [Multiset.count_cons_self, add_comm]
            · simp [Multiset.count_cons_of_ne (Ne.symm h_eq), h_eq]
        have hlim_b := hlim_aux b fun α hα ↦
          Finset.min'_le _ _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hα))
        have hlim_b' := hlim_aux b' fun α hα ↦
          Finset.min'_le _ _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hα))
        have hcount : b.count αb = b'.count αb := Nat.cast_injective (tendsto_nhds_unique
          ((show (fun ζ : ℝ ↦ Real.exp (ζ * markTestU n αb) *
              (b.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum) = fun ζ : ℝ ↦
            Real.exp (ζ * markTestU n αb) * (b'.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum
            from funext fun ζ ↦ by rw [hsum ζ n]) ▸ hlim_b) hlim_b')
        have hcount_pos : 0 < b.count αb :=
          hαb_mem.elim (Multiset.count_pos.mpr) fun h1 ↦ hcount ▸ Multiset.count_pos.mpr h1
        let b₁ : Multiset ℝ≥0 := b.filter (· ≠ αb); let b'₁ : Multiset ℝ≥0 := b'.filter (· ≠ αb)
        have hb_s : b = Multiset.replicate (b.count αb) αb + b₁ := multiset_split_count b αb
        have hb'_s : b' = Multiset.replicate (b'.count αb) αb + b'₁ := multiset_split_count b' αb
        have hb₁_card : b₁.card + b'₁.card ≤ N := by
          have hb_c : b.card = b.count αb + b₁.card := by
            conv_lhs => rw [hb_s, Multiset.card_add, Multiset.card_replicate]
          have hb'_c : b'.card = b'.count αb + b'₁.card := by
            conv_lhs => rw [hb'_s, Multiset.card_add, Multiset.card_replicate]
          omega
        have hsum₁ : ∀ (ζ : ℝ) (m : ℕ+), (b₁.map (fun α ↦ Real.exp (-ζ * markTestU m α))).sum =
            (b'₁.map (fun α ↦ Real.exp (-ζ * markTestU m α))).sum := by
          intro ζ m; have h0 := hsum ζ m
          conv_lhs at h0 => rw [hb_s, Multiset.map_add, Multiset.sum_add]
          conv_rhs at h0 => rw [hb'_s, Multiset.map_add, Multiset.sum_add]
          rw [hcount] at h0; exact add_left_cancel h0
        have hrec := ih b₁ b'₁ hb₁_card (fun α hα ↦ hb α (Multiset.mem_filter.mp hα).1)
          (fun α hα ↦ hb' α (Multiset.mem_filter.mp hα).1) hsum₁
        conv_lhs => rw [hb_s]
        conv_rhs => rw [hb'_s]
        rw [hcount, hrec]
  exact h_ind (b.card + b'.card) b b' le_rfl hb hb' h

/-- Uniqueness of finite age multisets from the sums of test functions $w_{k,n}$. -/
theorem eq_of_sum_markTestW_eq (σ : AgeExponentSeq) {a a' : Multiset ℝ≥0}
    (h : ∀ k n : ℕ+, (a.map (markTestW σ k n)).sum = (a'.map (markTestW σ k n)).sum) :
    a = a' := by
  classical
  have h_sum_coe : ∀ (r : ℝ) (n : ℕ+) (c : Multiset ℝ≥0),
      (c.map (fun α ↦ Complex.exp (-((r : ℂ)) * (markTestU n α : ℂ)))).sum =
        (((c.map (fun α ↦ Real.exp (-r * markTestU n α))).sum : ℝ) : ℂ) := by
    intro r n c; induction c using Multiset.induction_on with
    | empty => simp
    | cons α s ihs =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add, ihs]
      congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h_all : ∀ (ζ : ℝ) (n : ℕ+), (a.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum =
      (a'.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum := by
    intro ζ n
    let F : ℂ → ℂ := fun z ↦ (a.map (fun α ↦ Complex.exp (-z * (markTestU n α : ℂ)))).sum -
        (a'.map (fun α ↦ Complex.exp (-z * (markTestU n α : ℂ)))).sum
    have hF_sig : ∀ k : ℕ+, F (σ k : ℂ) = 0 := fun k ↦ by
      have hk := h k n
      simp_rw [markTestW_def] at hk
      simp only [F, h_sum_coe (σ k) n a, h_sum_coe (σ k) n a']
      exact_mod_cast (sub_eq_zero.mpr hk :
        (a.map (fun x ↦ Real.exp (-σ k * markTestU n x))).sum -
          (a'.map (fun x ↦ Real.exp (-σ k * markTestU n x))).sum = 0)
    have h_tend : Filter.Tendsto (fun k : ℕ+ ↦ (σ k : ℂ)) Filter.atTop (𝓝[≠] (σ.upper : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.comp σ.tendsto_upper)
        (Filter.Eventually.of_forall fun k ↦ Complex.ofReal_inj.ne.mpr (seq_lt_upper σ k).ne)
    have h_freq : ∃ᶠ z in 𝓝[≠] (σ.upper : ℂ), F z = 0 := by
      rw [Filter.frequently_iff]; intro s hs
      obtain ⟨k, hk⟩ := (h_tend.eventually_mem hs).exists; exact ⟨σ k, hk, hF_sig k⟩
    have hF_zeta : F (ζ : ℂ) = 0 := (((analyticOnNhd_sum_cexp n a).sub
      (analyticOnNhd_sum_cexp n a')).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ (σ.upper : ℂ)) h_freq) (Set.mem_univ (ζ : ℂ))
    simp only [F, h_sum_coe ζ n a, h_sum_coe ζ n a', sub_eq_zero] at hF_zeta
    exact Complex.ofReal_injective hF_zeta
  have hlim_zero : ∀ (c : Multiset ℝ≥0),
      Filter.Tendsto (fun ζ : ℝ ↦ (c.map (fun α ↦ Real.exp (-ζ * markTestU 1 α))).sum)
        Filter.atTop (𝓝 (c.count 0 : ℝ)) := by
    intro c; induction c using Multiset.induction_on with
    | empty => simp
    | cons α s ihs =>
      have hterm : Filter.Tendsto (fun ζ : ℝ ↦ Real.exp (-ζ * markTestU 1 α))
          Filter.atTop (𝓝 (if α = 0 then (1 : ℝ) else 0)) := by
        by_cases hα : α = 0
        · subst hα; simp
        · have hu_pos := markTestU_pos_of_pos (n := 1) (pos_iff_ne_zero.mpr hα)
          have h_tend : Filter.Tendsto (fun ζ : ℝ ↦ Real.exp (-(ζ * markTestU 1 α)))
              Filter.atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.atTop_mul_const hu_pos Filter.tendsto_id))
          rw [show (fun ζ : ℝ ↦ Real.exp (-ζ * markTestU 1 α)) =
            fun ζ : ℝ ↦ Real.exp (-(ζ * markTestU 1 α)) from funext fun ζ ↦ by ring_nf]
          simpa only [hα, ↓reduceIte] using h_tend
      simp only [Multiset.map_cons, Multiset.sum_cons]; convert hterm.add ihs using 2
      by_cases hα : α = 0
      · subst hα; simp [Multiset.count_cons_self, add_comm]
      · simp [Multiset.count_cons_of_ne (Ne.symm hα), hα]
  have hcount0 : a.count 0 = a'.count 0 := Nat.cast_injective (tendsto_nhds_unique (hlim_zero a) (by
    rw [show (fun ζ : ℝ ↦ (a.map (fun α ↦ Real.exp (-ζ * markTestU 1 α))).sum) =
      fun ζ : ℝ ↦ (a'.map (fun α ↦ Real.exp (-ζ * markTestU 1 α))).sum from
      funext fun ζ ↦ h_all ζ 1]; exact hlim_zero a'))
  let b : Multiset ℝ≥0 := a.filter (· ≠ 0)
  let b' : Multiset ℝ≥0 := a'.filter (· ≠ 0)
  have ha_split : a = Multiset.replicate (a.count 0) 0 + b := multiset_split_count a 0
  have ha'_split : a' = Multiset.replicate (a'.count 0) 0 + b' := multiset_split_count a' 0
  have hb_sum : ∀ (ζ : ℝ) (n : ℕ+), (b.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum =
      (b'.map (fun α ↦ Real.exp (-ζ * markTestU n α))).sum := by
    intro ζ n; have h0 := h_all ζ n
    conv_lhs at h0 => rw [ha_split, Multiset.map_add, Multiset.sum_add]
    conv_rhs at h0 => rw [ha'_split, Multiset.map_add, Multiset.sum_add]
    rw [hcount0] at h0; exact add_left_cancel h0
  conv_lhs => rw [ha_split]
  conv_rhs => rw [ha'_split]
  rw [hcount0]; congr 1
  exact eq_of_forall_real_sum_exp_markTestU
    (fun α hα ↦ pos_iff_ne_zero.mpr (Multiset.mem_filter.mp hα).2)
    (fun α hα ↦ pos_iff_ne_zero.mpr (Multiset.mem_filter.mp hα).2) hb_sum

/-! ### Space of marks `(𝒜, ρ)` -/

/-- The space of marks $\mathcal{A}$, consisting of finite multisets of nonnegative ages equipped
with the metric parametrized by an `AgeExponentSeq`. -/
@[ext]
structure MarkSpace (σ : AgeExponentSeq) where
  /-- Underlying finite multiset of ages. -/
  ages : Multiset ℝ≥0

/-- Empty mark configuration $\varnothing \in \mathcal{A}$. -/
instance (σ : AgeExponentSeq) : EmptyCollection (MarkSpace σ) := ⟨⟨0⟩⟩

/-- Default empty mark configuration. -/
instance (σ : AgeExponentSeq) : Inhabited (MarkSpace σ) := ⟨∅⟩

@[simp, grind =] theorem MarkSpace.ages_empty (σ : AgeExponentSeq) :
    (∅ : MarkSpace σ).ages = 0 := by rfl

@[simp, grind =] theorem MarkSpace.ages_eq_zero_iff {σ : AgeExponentSeq} {a : MarkSpace σ} :
    a.ages = 0 ↔ a = ∅ :=
  ⟨fun h ↦ MarkSpace.ext h, fun h ↦ h ▸ rfl⟩

/-- Multiplicity $n_a(\alpha)$ of age `α` in a mark configuration `a : MarkSpace σ`. -/
def markMult {σ : AgeExponentSeq} (a : MarkSpace σ) (α : ℝ≥0) : ℕ :=
  a.ages.count α

/-- Definitional unfolding of `markMult`. -/
theorem markMult_def {σ : AgeExponentSeq} (a : MarkSpace σ) (α : ℝ≥0) :
    markMult a α = a.ages.count α := by rfl

@[simp, grind =] theorem markMult_empty (σ : AgeExponentSeq) (α : ℝ≥0) :
    markMult (∅ : MarkSpace σ) α = 0 := by simp [markMult_def]

/-- Total cardinality $|a|$ of ages in a mark configuration `a : MarkSpace σ`. -/
def markCard {σ : AgeExponentSeq} (a : MarkSpace σ) : ℕ :=
  a.ages.card

/-- Definitional unfolding of `markCard`. -/
theorem markCard_def {σ : AgeExponentSeq} (a : MarkSpace σ) :
    markCard a = a.ages.card := by rfl

@[simp, grind =] theorem markCard_empty (σ : AgeExponentSeq) :
    markCard (∅ : MarkSpace σ) = 0 := by simp [markCard_def]

@[simp, grind =] theorem markCard_eq_zero_iff {σ : AgeExponentSeq} {a : MarkSpace σ} :
    markCard a = 0 ↔ a = ∅ := by
  simp [markCard_def]

/-- Component difference $\rho_{k,n}(a, a') = |\sum_{\alpha \in a} w_{k,n}(\alpha) -
\sum_{\alpha \in a'} w_{k,n}(\alpha)|$. -/
def markDistPart (σ : AgeExponentSeq) (k n : ℕ+) (a a' : MarkSpace σ) : ℝ :=
  |(a.ages.map (markTestW σ k n)).sum - (a'.ages.map (markTestW σ k n)).sum|

/-- Definitional unfolding of `markDistPart`. -/
theorem markDistPart_def (σ : AgeExponentSeq) (k n : ℕ+) (a a' : MarkSpace σ) :
    markDistPart σ k n a a' =
      |(a.ages.map (markTestW σ k n)).sum - (a'.ages.map (markTestW σ k n)).sum| := by rfl

/-- Summability of `2 ^ (-k)` over `k : ℕ+`. -/
theorem summable_two_zpow_neg_pnat : Summable fun k : ℕ+ ↦ (2 : ℝ) ^ (- (k : ℕ) : ℤ) := by
  have hs : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := ((summable_geometric_of_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)).congr fun n ↦ by ring
  let e : ℕ+ ≃ ℕ := ⟨fun k ↦ (k : ℕ) - 1, fun n ↦ ⟨n + 1, Nat.succ_pos _⟩,
    fun k ↦ PNat.coe_inj.mp (Nat.sub_add_cancel k.pos), fun n ↦ Nat.add_sub_cancel n 1⟩
  rw [← e.symm.summable_iff]; convert hs using 1; ext n
  have hcoe : ((e.symm n : ℕ+) : ℕ) = n + 1 := rfl
  simp [hcoe, zpow_neg, zpow_natCast, one_div]

/-- Summability of `2 ^ (-(k + n))` over `(k, n) : ℕ+ × ℕ+`. -/
theorem summable_two_zpow_neg_prod :
    Summable fun p : ℕ+ × ℕ+ ↦ (2 : ℝ) ^ (- ((p.1 + p.2 : ℕ+) : ℕ) : ℤ) := by
  convert summable_two_zpow_neg_pnat.mul_of_nonneg summable_two_zpow_neg_pnat
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) using 1
  ext ⟨k, n⟩
  have hk_add : -(((k + n : ℕ+) : ℕ) : ℤ) = -((k : ℕ) : ℤ) + -((n : ℕ) : ℤ) := by
    simp [PNat.add_coe]; omega
  rw [hk_add, zpow_add₀ (by norm_num)]

/-- Summability of the defining series for `markDist`. -/
theorem summable_markDist (σ : AgeExponentSeq) (a a' : MarkSpace σ) :
    Summable fun p : ℕ+ × ℕ+ ↦ (2 : ℝ) ^ (-(p.1 + p.2 : ℕ) : ℤ) *
      (markDistPart σ p.1 p.2 a a' / (1 + markDistPart σ p.1 p.2 a a')) := by
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) summable_two_zpow_neg_prod
  · have hnn : 0 ≤ markDistPart σ p.1 p.2 a a' := abs_nonneg _; positivity
  · have hnn : 0 ≤ markDistPart σ p.1 p.2 a a' := abs_nonneg _
    have hle : markDistPart σ p.1 p.2 a a' / (1 + markDistPart σ p.1 p.2 a a') ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    rw [show (2 : ℝ) ^ (-(p.1 + p.2 : ℕ) : ℤ) = (2 : ℝ) ^ (-((p.1 + p.2 : ℕ+) : ℕ) : ℤ) by
      simp [PNat.add_coe]]
    exact mul_le_of_le_one_right (by positivity) hle

/-- Metric $\rho(a, a')$ on `MarkSpace σ`. -/
def markDist (σ : AgeExponentSeq) (a a' : MarkSpace σ) : ℝ :=
  ∑' p : ℕ+ × ℕ+, (2 : ℝ) ^ (-(p.1 + p.2 : ℕ) : ℤ) *
    (markDistPart σ p.1 p.2 a a' / (1 + markDistPart σ p.1 p.2 a a'))

/-- Definitional unfolding of `markDist`. -/
theorem markDist_def (σ : AgeExponentSeq) (a a' : MarkSpace σ) :
    markDist σ a a' = ∑' p : ℕ+ × ℕ+, (2 : ℝ) ^ (-(p.1 + p.2 : ℕ) : ℤ) *
      (markDistPart σ p.1 p.2 a a' / (1 + markDistPart σ p.1 p.2 a a')) := by rfl

/-- Subadditivity of $x \mapsto \frac{x}{1 + x}$ on $[0, \infty)$. -/
theorem div_one_add_le_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxyz : x ≤ y + z) : x / (1 + x) ≤ y / (1 + y) + z / (1 + z) := by
  have h1 : x / (1 + x) ≤ (y + z) / (1 + (y + z)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  calc x / (1 + x) ≤ (y + z) / (1 + (y + z)) := h1
    _ = y / (1 + (y + z)) + z / (1 + (y + z)) := by ring
    _ ≤ y / (1 + y) + z / (1 + z) := add_le_add (by gcongr; linarith) (by gcongr; linarith)

/-- Metric space structure on `MarkSpace σ`. -/
instance (σ : AgeExponentSeq) : MetricSpace (MarkSpace σ) where
  dist := markDist σ
  dist_self a := by simp [markDist_def, markDistPart_def]
  dist_comm a a' := by
    simp only [markDist_def, markDistPart_def]; congr 1 with p; rw [abs_sub_comm]
  dist_triangle a b c := by
    simp only [markDist_def]
    refine ((summable_markDist σ a c).tsum_le_tsum (fun p ↦ ?_)
      ((summable_markDist σ a b).add (summable_markDist σ b c))).trans_eq
      ((summable_markDist σ a b).tsum_add (summable_markDist σ b c))
    have hfrac := div_one_add_le_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (show markDistPart σ p.1 p.2 a c ≤ markDistPart σ p.1 p.2 a b + markDistPart σ p.1 p.2 b c
        from abs_sub_le _ _ _)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  eq_of_dist_eq_zero {a a'} h := by
    refine MarkSpace.ext (eq_of_sum_markTestW_eq σ fun k n ↦ ?_); by_contra hne
    have hpart_pos : 0 < markDistPart σ k n a a' := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hterm_pos : 0 < (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) *
        (markDistPart σ k n a a' / (1 + markDistPart σ k n a a')) := by positivity
    have hle : (2 : ℝ) ^ (-(k + n : ℕ) : ℤ) *
        (markDistPart σ k n a a' / (1 + markDistPart σ k n a a')) ≤ markDist σ a a' :=
      (summable_markDist σ a a').le_tsum (k, n) fun p _ ↦ by
        have : 0 ≤ markDistPart σ p.1 p.2 a a' := abs_nonneg _; positivity
    linarith

/-- Definitional formula for `dist` on `MarkSpace σ`. -/
theorem markSpace_dist_def (σ : AgeExponentSeq) (a a' : MarkSpace σ) :
    dist a a' = markDist σ a a' := by rfl

/-- Weak topology on `MarkSpace σ` induced by evaluation against continuous functions on
`CompactAge`. -/
@[instance_reducible]
def markWeakTopology (σ : AgeExponentSeq) : TopologicalSpace (MarkSpace σ) :=
  TopologicalSpace.induced
    (fun (a : MarkSpace σ) (w : C(CompactAge, ℝ)) ↦
      (a.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum)
    inferInstance

/-- Marks of distinct cardinalities lie at distance at least `1 / 8`. -/
theorem markSpace_dist_ge_of_card_ne {σ : AgeExponentSeq} {a a' : MarkSpace σ}
    (h : a.ages.card ≠ a'.ages.card) : (1 : ℝ) / 8 ≤ dist a a' := by
  have h11 : (1 : ℝ) ≤ markDistPart σ 1 1 a a' := by
    rw [markDistPart_def]
    have hsum : ∀ c : Multiset ℝ≥0, (c.map (markTestW σ 1 1)).sum = (c.card : ℝ) := by
      intro c; induction c using Multiset.induction_on with
      | empty => simp
      | cons α s _ => simp [Multiset.map_cons, Multiset.sum_cons, add_comm]
    rw [hsum, hsum]
    rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · have h1 : (a.ages.card : ℝ) + 1 ≤ (a'.ages.card : ℝ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (neg_le_abs _)
    · have h1 : (a'.ages.card : ℝ) + 1 ≤ (a.ages.card : ℝ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (le_abs_self _)
  have hfrac : (1 : ℝ) / 2 ≤ markDistPart σ 1 1 a a' / (1 + markDistPart σ 1 1 a a') := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hterm : (1 : ℝ) / 8 ≤ (2 : ℝ) ^ (-(((1 : ℕ+) + (1 : ℕ+) : ℕ) : ℤ)) *
      (markDistPart σ 1 1 a a' / (1 + markDistPart σ 1 1 a a')) := by
    rw [show (2 : ℝ) ^ (-(((1 : ℕ+) + (1 : ℕ+) : ℕ) : ℤ)) = (1 : ℝ) / 4 by norm_num]; linarith
  exact hterm.trans (by
    rw [markSpace_dist_def, markDist_def]
    exact (summable_markDist σ a a').le_tsum ((1 : ℕ+), (1 : ℕ+)) fun p _ ↦ by
      have : 0 ≤ markDistPart σ p.1 p.2 a a' := abs_nonneg _; positivity)

private def markFiberMap (σ : AgeExponentSeq) (m : ℕ) (f : Fin m → CompactAge) : MarkSpace σ :=
  ⟨Multiset.ofList (List.ofFn fun i ↦ (f i).toNNReal)⟩

private lemma markFiberMap_range (σ : AgeExponentSeq) (m : ℕ) :
    Set.range (markFiberMap σ m) = {a : MarkSpace σ | a.ages.card = m} := by
  ext a; constructor
  · rintro ⟨f, rfl⟩; simp [markFiberMap]
  · intro ha; obtain ⟨l, hl⟩ := Quotient.exists_rep a.ages
    have hcard : l.length = m := by simpa [← hl] using ha
    refine ⟨fun i ↦ CompactAge.ofNNReal (l.get (i.cast hcard.symm)), MarkSpace.ext ?_⟩
    simp only [markFiberMap, ← hl, Multiset.quot_mk_to_coe, Multiset.coe_eq_coe]
    have hlist : (List.ofFn fun i : Fin m ↦ l.get (i.cast hcard.symm)) = l :=
      List.ext_getElem (by simp [hcard]) fun i _ _ ↦ by simp
    rw [show (List.ofFn fun i : Fin m ↦ (CompactAge.ofNNReal
        (l.get (i.cast hcard.symm))).toNNReal) =
        List.ofFn fun i : Fin m ↦ l.get (i.cast hcard.symm) from rfl, hlist]

private structure WeakMark (σ : AgeExponentSeq) where
  toMark : MarkSpace σ

private instance (σ : AgeExponentSeq) : TopologicalSpace (WeakMark σ) :=
  TopologicalSpace.induced
    (fun (a : WeakMark σ) (w : C(CompactAge, ℝ)) ↦
      (a.toMark.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum)
    inferInstance

private lemma continuous_toMark_weak (σ : AgeExponentSeq) :
    Continuous[inferInstance, markWeakTopology σ] WeakMark.toMark := by
  rw [markWeakTopology, continuous_induced_rng]
  exact continuous_induced_dom

private lemma continuous_mk_weak (σ : AgeExponentSeq) :
    Continuous[markWeakTopology σ, inferInstance] WeakMark.mk := by
  rw [continuous_induced_rng]
  exact continuous_induced_dom

private lemma continuous_markFiberMap_weak (σ : AgeExponentSeq) (m : ℕ) :
    Continuous (fun f : Fin m → CompactAge ↦ WeakMark.mk (markFiberMap σ m f)) := by
  rw [continuous_induced_rng, continuous_pi_iff]; intro w
  change Continuous fun f : Fin m → CompactAge ↦
    ((markFiberMap σ m f).ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum
  rw [show (fun f : Fin m → CompactAge ↦ ((markFiberMap σ m f).ages.map
      (fun α ↦ w (CompactAge.ofNNReal α))).sum) = fun f : Fin m → CompactAge ↦ ∑ i : Fin m, w (f i)
    from funext fun f ↦ by simp [markFiberMap, List.map_ofFn, List.sum_ofFn]]
  exact _root_.continuous_finsetSum Finset.univ fun i _ ↦ w.continuous.comp (continuous_apply i)

private lemma isCompact_fiber_weak (σ : AgeExponentSeq) (m : ℕ) :
    IsCompact {a : WeakMark σ | a.toMark.ages.card = m} := by
  have h_range : Set.range (fun f : Fin m → CompactAge ↦ WeakMark.mk (markFiberMap σ m f)) =
      {a : WeakMark σ | a.toMark.ages.card = m} := by
    ext ⟨a⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, WeakMark.mk.injEq]
    refine ⟨fun ⟨f, hf⟩ ↦ by subst hf; simp [markFiberMap], fun ha ↦ ?_⟩
    change a ∈ Set.range (markFiberMap σ m); rw [markFiberMap_range σ m]; exact ha
  rw [← h_range]; exact isCompact_range (continuous_markFiberMap_weak σ m)

private lemma isOpen_fiber_metric (σ : AgeExponentSeq) (m : ℕ) :
    IsOpen {a : MarkSpace σ | a.ages.card = m} := by
  rw [Metric.isOpen_iff]; intro a ha; refine ⟨1 / 8, by norm_num, fun b hb ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ha ⊢; rw [← ha]; by_contra hne
  have := markSpace_dist_ge_of_card_ne (Ne.symm hne); rw [Metric.mem_ball, dist_comm] at hb
  linarith

private lemma continuous_toMark_weak_to_metric (σ : AgeExponentSeq) :
    Continuous (WeakMark.toMark : WeakMark σ → MarkSpace σ) := by
  have hdist_cont : ∀ a₀ : MarkSpace σ, Continuous (fun a : WeakMark σ ↦ dist a.toMark a₀) := by
    intro a₀; simp_rw [markSpace_dist_def, markDist_def]
    refine continuous_tsum (fun p ↦ ?_) summable_two_zpow_neg_prod fun p a ↦ ?_
    · let w : C(CompactAge, ℝ) := ⟨_, (isContAgeDiff_markTestW σ p.1 p.2).continuous⟩
      have hsum_cont : Continuous (fun a : WeakMark σ ↦
          (a.toMark.ages.map (markTestW σ p.1 p.2)).sum) := by
        change Continuous fun a : WeakMark σ ↦
          (a.toMark.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum
        exact (continuous_apply w).comp (continuous_induced_dom (t := Pi.topologicalSpace)
          (f := fun (a : WeakMark σ) (w : C(CompactAge, ℝ)) ↦
            (a.toMark.ages.map (fun α ↦ w (CompactAge.ofNNReal α))).sum))
      have hpart_cont : Continuous (fun a : WeakMark σ ↦ markDistPart σ p.1 p.2 a.toMark a₀) :=
        (hsum_cont.sub continuous_const).abs
      exact continuous_const.mul (hpart_cont.div (continuous_const.add hpart_cont) fun a ↦ by
        have : 0 ≤ markDistPart σ p.1 p.2 a.toMark a₀ := abs_nonneg _; positivity)
    · have hnn : 0 ≤ markDistPart σ p.1 p.2 a.toMark a₀ := abs_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : markDistPart σ p.1 p.2 a.toMark a₀ / (1 + markDistPart σ p.1 p.2 a.toMark a₀) ≤
          1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [show (2 : ℝ) ^ (-(p.1 + p.2 : ℕ) : ℤ) = (2 : ℝ) ^ (-((p.1 + p.2 : ℕ+) : ℕ) : ℤ) by
        simp [PNat.add_coe]]
      exact mul_le_of_le_one_right (by positivity) hle
  rw [continuous_def]; intro U hU; rw [isOpen_iff_forall_mem_open]; intro a₀ ha₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a₀.toMark ha₀
  refine ⟨WeakMark.toMark ⁻¹' Metric.ball a₀.toMark ε, Set.preimage_mono hball, ?_,
    Metric.mem_ball_self hε⟩
  rw [show WeakMark.toMark ⁻¹' Metric.ball a₀.toMark ε = (fun a : WeakMark σ ↦
      dist a.toMark a₀.toMark) ⁻¹' Set.Iio ε from Set.ext fun a ↦ by simp [Metric.mem_ball]]
  exact isOpen_Iio.preimage (hdist_cont a₀.toMark)

/-- The metric topology on `MarkSpace σ` coincides with the weak topology `markWeakTopology σ`. -/
theorem topologicalSpace_markSpace_eq_weak (σ : AgeExponentSeq) :
    (inferInstance : TopologicalSpace (MarkSpace σ)) = markWeakTopology σ := by
  have hle_weak : markWeakTopology σ ≤ (inferInstance : TopologicalSpace (MarkSpace σ)) := by
    rw [TopologicalSpace.le_def]; intro U hU
    exact @IsOpen.preimage (MarkSpace σ) (WeakMark σ) (markWeakTopology σ) inferInstance
      WeakMark.mk (continuous_mk_weak σ) (WeakMark.toMark ⁻¹' U)
      ((continuous_toMark_weak_to_metric σ).isOpen_preimage U hU)
  refine le_antisymm ?_ hle_weak
  rw [TopologicalSpace.le_def]; intro U hU
  rw [show U = ⋃ m : ℕ, U ∩ {a : MarkSpace σ | a.ages.card = m} by ext a; simp]
  refine isOpen_iUnion fun m ↦ ?_
  let S : Set (WeakMark σ) := {a : WeakMark σ | a.toMark.ages.card = m}
  let T : Set (MarkSpace σ) := {a : MarkSpace σ | a.ages.card = m}
  have hS_cpt : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_fiber_weak σ m)
  let e : S ≃ T := ⟨fun a ↦ ⟨a.1.toMark, a.2⟩, fun b ↦ ⟨WeakMark.mk b.1, b.2⟩,
    fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hf_cont : Continuous e :=
    ((continuous_toMark_weak_to_metric σ).comp continuous_subtype_val).subtype_mk _
  have hsymm_cont : Continuous e.symm := continuous_iff_isClosed.mpr fun C hC ↦ by
    rw [show e.symm ⁻¹' C = e '' C from Set.ext fun y ↦ ⟨fun hy ↦ ⟨e.symm y, hy,
      e.apply_symm_apply y⟩, fun ⟨_, hx, hxy⟩ ↦ hxy ▸ (by simpa [e] using hx)⟩]
    exact (hC.isCompact.image hf_cont).isClosed
  have hpre_weak : IsOpen ((fun a : S ↦ a.1.toMark) ⁻¹' U) :=
    @IsOpen.preimage S (MarkSpace σ) inferInstance (markWeakTopology σ) (fun a : S ↦ a.1.toMark)
      (@Continuous.comp S (WeakMark σ) (MarkSpace σ) inferInstance inferInstance
        (markWeakTopology σ) _ _ (continuous_toMark_weak σ) continuous_subtype_val) U hU
  have hpre_metric : IsOpen ((Subtype.val : T → MarkSpace σ) ⁻¹' U) := hpre_weak.preimage hsymm_cont
  rw [← show (Subtype.val : T → MarkSpace σ) '' ((Subtype.val : T → MarkSpace σ) ⁻¹' U) = U ∩ T from
    Set.ext fun a ↦ ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨hx, x.2⟩, fun ⟨hu, ht⟩ ↦ ⟨⟨a, ht⟩, hu, rfl⟩⟩]
  exact (isOpen_fiber_metric σ m).isOpenEmbedding_subtypeVal.isOpenMap _ hpre_metric

private lemma isCompact_fiber_metric (σ : AgeExponentSeq) (m : ℕ) :
    IsCompact {a : MarkSpace σ | a.ages.card = m} := by
  rw [← show WeakMark.toMark '' {a : WeakMark σ | a.toMark.ages.card = m} =
      {a : MarkSpace σ | a.ages.card = m} from Set.ext fun a ↦
    ⟨fun ⟨⟨_⟩, hx, h⟩ ↦ h ▸ hx, fun ha ↦ ⟨WeakMark.mk a, ha, rfl⟩⟩]
  exact (isCompact_fiber_weak σ m).image (continuous_toMark_weak_to_metric σ)

/-- `MarkSpace σ` is a complete metric space. -/
instance (σ : AgeExponentSeq) : CompleteSpace (MarkSpace σ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 8) (by norm_num)
  have h_mem : ∀ n ≥ N, u n ∈ {a : MarkSpace σ | a.ages.card = (u N).ages.card} := fun n hn ↦ by
    by_contra hne
    linarith [hN n hn N le_rfl, markSpace_dist_ge_of_card_ne (a := u n) (a' := u N) hne]
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_fiber_metric σ (u N).ages.card).isSeqCompact
    (fun n ↦ h_mem (n + N) (Nat.le_add_left N n))
  exact ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hu (hφ_mono.add_const N).tendsto_atTop
    (by simpa [Function.comp_def, Nat.add_comm] using hφ_lim)⟩

/-- `MarkSpace σ` is locally compact. -/
instance (σ : AgeExponentSeq) : LocallyCompactSpace (MarkSpace σ) := by
  have : WeaklyLocallyCompactSpace (MarkSpace σ) := ⟨fun a ↦ ⟨{b | b.ages.card = a.ages.card},
    isCompact_fiber_metric σ a.ages.card, (isOpen_fiber_metric σ a.ages.card).mem_nhds rfl⟩⟩
  infer_instance

/-- `MarkSpace σ` is separable. -/
instance (σ : AgeExponentSeq) : TopologicalSpace.SeparableSpace (MarkSpace σ) := by
  rw [← TopologicalSpace.isSeparable_univ_iff, show (Set.univ : Set (MarkSpace σ)) =
    ⋃ m : ℕ, {a : MarkSpace σ | a.ages.card = m} by ext a; simp]
  refine TopologicalSpace.IsSeparable.iUnion fun m ↦ ?_
  rw [← markFiberMap_range σ m]
  exact TopologicalSpace.isSeparable_range
    ((continuous_toMark_weak_to_metric σ).comp (continuous_markFiberMap_weak σ m))

/-- `MarkSpace σ` is a Polish space. -/
instance (σ : AgeExponentSeq) : PolishSpace (MarkSpace σ) := inferInstance

/-- Borel measurable space on `MarkSpace σ`. -/
instance (σ : AgeExponentSeq) : MeasurableSpace (MarkSpace σ) := borel (MarkSpace σ)

/-- `MarkSpace σ` carries its Borel $\sigma$-algebra. -/
instance (σ : AgeExponentSeq) : BorelSpace (MarkSpace σ) := ⟨rfl⟩

end

end Papers.arxiv_2112_04992
