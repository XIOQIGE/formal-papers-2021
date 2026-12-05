module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_10943.HilbertSchmidtProj
public import Papers.arxiv_2102_10943.JumpPartition

/-!
# Coalescing Constancy Intervals (Lemma 2.3 / `lem:coalescing`)

This module formalizes Lemma 2.3 (`lem:coalescing`) of Vitalii Konarovskyi's preprint *On Number
of Particles in Coalescing-Fragmentating Wasserstein Dynamics* (`arXiv:2102.10943`): when a
continuous path `f ∈ C([0, ∞), L₂↑)` has constant finite distinct-values count `♯(f t) = n` on
`[a, b]` (`a < b`), every point `u₀ ∈ [0, 1]` has a subinterval `[α, β] ⊆ [a, b]` (`α < β`) and
neighborhoods `[u₁, u₀)`, `[u₀, u₂)` on which `f_t` is constant for all `t ∈ [α, β]`.

## Main declarations

* `Papers.«arxiv-2102.10943».lem_coalescing_interior`
* `Papers.«arxiv-2102.10943».lem_coalescing_zero`
* `Papers.«arxiv-2102.10943».lem_coalescing_one`

## Source correspondence

* `Konarovskyi.tex`, Section 2 (`lem:coalescing` parts `(i)` and
  `(ii)`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

private lemma jump_min_gap_pos {n : ℕ} (hn_pos : 0 < n) {q₀ : Fin (n + 1) → ℝ}
    (hq₀_mono : StrictMono q₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i : Fin n, δ₀ ≤ q₀ i.succ - q₀ i.castSucc := by
  have hne : (Finset.univ.image fun j : Fin n ↦ q₀ j.succ - q₀ j.castSucc).Nonempty :=
    ⟨q₀ (Fin.succ ⟨0, hn_pos⟩) - q₀ (Fin.castSucc ⟨0, hn_pos⟩),
      Finset.mem_image.mpr ⟨⟨0, hn_pos⟩, Finset.mem_univ _, rfl⟩⟩
  let δ₀ : ℝ := (Finset.univ.image fun j : Fin n ↦ q₀ j.succ - q₀ j.castSucc).min' hne
  have ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨δ₀, (sub_pos.mpr (hq₀_mono (Fin.castSucc_lt_succ (i := j)))).trans_eq hj,
    fun i ↦ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

private lemma jump_tube_of_const_count {f : C(ℝ≥0, L2Monotone)} {a b : ℝ≥0}
    {n m : ℕ} (hm_pos : 0 < m) (hmn : m + 1 = n) (t₀ : ℝ≥0) (ht₀ : t₀ ∈ Set.Ioo a b)
    {q₀ : Fin (n + 1) → ℝ} (hq₀_mono : StrictMono q₀) (hq₀_0 : q₀ 0 = 0)
    (hq₀_n : q₀ ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hq₀_jump : ∀ (k : Fin n) (_ : 0 < k.1),
      q₀ k.castSucc ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) (q₀ k.castSucc),
        rightContVersion (f t₀).1 u < rightContVersion (f t₀).1 (q₀ k.castSucc))
    {δ : ℝ} (hδ : 0 < δ) (hδ_gap : ∀ i : Fin n, 3 * δ ≤ q₀ i.succ - q₀ i.castSucc) :
    let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
    (∀ j : Fin m, 0 < p j - δ) ∧
    (∀ j : Fin m, p j + δ < 1) ∧
    (∀ {j₁ j₂ : Fin m}, j₁ < j₂ → p j₁ + δ < p j₂ - δ) ∧
    ∃ β : ℝ≥0, t₀ < β ∧ β ≤ b ∧
      ∀ t ∈ Set.Icc t₀ β, t ∈ Set.Ioo a b ∧
        ∃ uJ vJ : Fin m → ℝ,
          (∀ j, uJ j ∈ Set.Ioo (p j - δ) (p j + δ)) ∧
          (∀ j, vJ j ∈ Set.Ioo (p j - δ) (p j + δ)) ∧
          (∀ j, uJ j < vJ j) ∧
          (∀ j, rightContVersion (f t).1 (uJ j) < rightContVersion (f t).1 (vJ j)) := by
  intro p
  have hn_pos : 0 < n := by omega
  have hp_a0 (j : Fin m) : 0 < p j - δ := by
    have h0q := hδ_gap ⟨0, hn_pos⟩
    have h1p : q₀ (Fin.succ ⟨0, hn_pos⟩) ≤ p j :=
      hq₀_mono.monotone (by simp [Fin.le_def])
    have h0eq : q₀ (Fin.castSucc ⟨0, hn_pos⟩) = 0 := by simpa using hq₀_0
    rw [h0eq, sub_zero] at h0q
    linarith [hδ]
  have hp_b1 (j : Fin m) : p j + δ < 1 := by
    have hnq := hδ_gap ⟨m, by omega⟩
    have hp_le : p j ≤ q₀ (Fin.castSucc ⟨m, by omega⟩) :=
      hq₀_mono.monotone (by simp [Fin.le_def])
    have hneq : q₀ (Fin.succ ⟨m, by omega⟩) = 1 := by
      convert hq₀_n using 2
      ext; simp [hmn]
    rw [hneq] at hnq
    linarith [hδ]
  have hp_sep {j₁ j₂ : Fin m} (hj : j₁ < j₂) : p j₁ + δ < p j₂ - δ := by
    let i₁ : Fin n := ⟨j₁.1 + 1, by omega⟩
    have hgap := hδ_gap i₁
    have hq_le : q₀ i₁.succ ≤ p j₂ := by
      refine hq₀_mono.monotone (Fin.le_def.mpr ?_)
      change j₁.1 + 1 + 1 ≤ j₂.1 + 1
      exact Nat.succ_le_of_lt (Nat.add_lt_add_right (Fin.lt_def.mp hj) 1)
    have hp1 : q₀ i₁.castSucc = p j₁ := rfl
    rw [hp1] at hgap
    linarith [hδ]
  have hp_strict (j : Fin m) : 0 < ⟪(f t₀).1, testStep (p j - δ) (p j + δ)⟫_ℝ := by
    refine inner_testStep_pos_of_strict (f t₀).2 (hp_a0 j).le (by linarith [hδ]) (hp_b1 j).le ?_
    have hlt_val := (hq₀_jump ⟨j.1 + 1, by omega⟩ (Nat.succ_pos j.1)).2
      (p j - δ / 2) ⟨(hp_a0 j).trans (by linarith [hδ]), by change p j - δ / 2 < p j; linarith [hδ]⟩
    exact ⟨p j - δ / 2, ⟨by linarith [hδ], by linarith [hδ]⟩,
      p j, ⟨by linarith [hδ], by linarith [hδ]⟩, hlt_val.ne⟩
  have hopen (j : Fin m) :
      ∀ᶠ t in 𝓝 t₀, 0 < ⟪(f t).1, testStep (p j - δ) (p j + δ)⟫_ℝ := by
    have hcont : Continuous fun t : ℝ≥0 ↦ ⟪(f t).1, testStep (p j - δ) (p j + δ)⟫_ℝ :=
      (continuous_const.inner (continuous_subtype_val.comp f.continuous)).congr
        fun t ↦ real_inner_comm _ _
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (hp_strict j))
  have hall_ev : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Ioo a b ∧
      ∀ j : Fin m, 0 < ⟪(f t).1, testStep (p j - δ) (p j + δ)⟫_ℝ :=
    Filter.Eventually.and (Ioo_mem_nhds ht₀.1 ht₀.2) (eventually_all.mpr hopen)
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  let β : ℝ≥0 := ⟨(t₀ : ℝ) + r / 2, by positivity⟩
  have ht₀β : t₀ < β := by change (t₀ : ℝ) < (t₀ : ℝ) + r / 2; linarith
  have hβ_in : β ∈ Set.Ioo a b := by
    have hmem := hr_ball (y := β) (by
      change |(t₀ : ℝ) + r / 2 - (t₀ : ℝ)| < r
      have hsub : (t₀ : ℝ) + r / 2 - (t₀ : ℝ) = r / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hr)]; linarith)
    exact hmem.1
  refine ⟨hp_a0, hp_b1, hp_sep, β, ht₀β, hβ_in.2.le, fun t ht ↦ ?_⟩
  have ht_ab : t ∈ Set.Ioo a b := ⟨ht₀.1.trans_le ht.1, ht.2.trans_lt hβ_in.2⟩
  have htdist : dist t t₀ < r := by
    change |(t : ℝ) - (t₀ : ℝ)| < r
    have h1 : (t₀ : ℝ) ≤ t := ht.1
    have h2 : (t : ℝ) ≤ (t₀ : ℝ) + r / 2 := ht.2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have ht_good := hr_ball htdist
  have hjump_ex (j : Fin m) := exists_jump_in_interval (hp_a0 j) (by linarith [hδ])
    (hp_b1 j) (ht_good.2 j)
  choose uJ vJ huJ hvJ huvJ hjumpJ using hjump_ex
  exact ⟨ht_ab, uJ, vJ, huJ, hvJ, huvJ, hjumpJ⟩

private lemma jump_tube_gaps_at {f : C(ℝ≥0, L2Monotone)} {t : ℝ≥0} {n m : ℕ}
    (hm_pos : 0 < m) (hmn : m + 1 = n) (ht_card : distinctValuesCount (f t).1 = n)
    {p : Fin m → ℝ} {δ : ℝ} (hp_a0 : ∀ j, 0 < p j - δ) (hp_b1 : ∀ j, p j + δ < 1)
    (hp_sep : ∀ {j₁ j₂ : Fin m}, j₁ < j₂ → p j₁ + δ < p j₂ - δ)
    {uJ vJ : Fin m → ℝ} (huJ : ∀ j, uJ j ∈ Set.Ioo (p j - δ) (p j + δ))
    (hvJ : ∀ j, vJ j ∈ Set.Ioo (p j - δ) (p j + δ)) (huvJ : ∀ j, uJ j < vJ j)
    (hjumpJ : ∀ j, rightContVersion (f t).1 (uJ j) < rightContVersion (f t).1 (vJ j)) :
    (∀ j : Fin m, ∀ hsucc : j.1 + 1 < m,
      rightContVersion (f t).1 (vJ j) = rightContVersion (f t).1 (uJ ⟨j.1 + 1, hsucc⟩)) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      rightContVersion (f t).1 (uJ ⟨0, hm_pos⟩) ≤ rightContVersion (f t).1 x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (uJ ⟨0, hm_pos⟩),
      rightContVersion (f t).1 x = rightContVersion (f t).1 (uJ ⟨0, hm_pos⟩)) ∧
    (∀ x ∈ Set.Ico (vJ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) 1,
      rightContVersion (f t).1 x =
        rightContVersion (f t).1 (vJ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)) := by
  have hcard_t : ((rightContVersion (f t).1) '' Set.Ioo 0 1).encard = n := by
    simpa [distinctValuesCount_def] using ht_card
  exact constOn_gaps_of_strict_jumps (monotoneOn_rightContVersion (f t).2)
    hm_pos hmn hcard_t uJ vJ (fun j ↦ (hp_a0 j).trans (huJ j).1)
    (fun j ↦ (hvJ j).2.trans (hp_b1 j)) huvJ
    (fun {j₁ j₂} hj ↦ (hvJ j₁).2.trans ((hp_sep hj).trans (huJ j₂).1)) hjumpJ

private lemma midpoint_mem_Ioo {a b : ℝ≥0} (hab : a < b) :
    (⟨((a : ℝ) + b) / 2, by positivity⟩ : ℝ≥0) ∈ Set.Ioo a b := by
  change (a : ℝ) < ((a : ℝ) + b) / 2 ∧ ((a : ℝ) + b) / 2 < b
  have hab_r : (a : ℝ) < b := hab
  exact ⟨by linarith, by linarith⟩

private lemma jump_tube_of_const_count_third {f : C(ℝ≥0, L2Monotone)} {a b : ℝ≥0}
    {n m : ℕ} (hn_pos : 0 < n) (hm_pos : 0 < m) (hmn : m + 1 = n)
    (t₀ : ℝ≥0) (ht₀ : t₀ ∈ Set.Ioo a b)
    {q₀ : Fin (n + 1) → ℝ} (hq₀_mono : StrictMono q₀) (hq₀_0 : q₀ 0 = 0)
    (hq₀_n : q₀ ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hq₀_jump : ∀ (k : Fin n) (_ : 0 < k.1),
      q₀ k.castSucc ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) (q₀ k.castSucc),
        rightContVersion (f t₀).1 u < rightContVersion (f t₀).1 (q₀ k.castSucc)) :
    let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
    ∃ δ : ℝ, 0 < δ ∧
      (∀ j : Fin m, 0 < p j - δ) ∧
      (∀ j : Fin m, p j + δ < 1) ∧
      (∀ {j₁ j₂ : Fin m}, j₁ < j₂ → p j₁ + δ < p j₂ - δ) ∧
      ∃ β : ℝ≥0, t₀ < β ∧ β ≤ b ∧
        ∀ t ∈ Set.Icc t₀ β, t ∈ Set.Ioo a b ∧
          ∃ uJ vJ : Fin m → ℝ,
            (∀ j, uJ j ∈ Set.Ioo (p j - δ) (p j + δ)) ∧
            (∀ j, vJ j ∈ Set.Ioo (p j - δ) (p j + δ)) ∧
            (∀ j, uJ j < vJ j) ∧
            (∀ j, rightContVersion (f t).1 (uJ j) < rightContVersion (f t).1 (vJ j)) := by
  obtain ⟨δ₀, hδ₀_pos, hgap_q⟩ := jump_min_gap_pos hn_pos hq₀_mono
  refine ⟨δ₀ / 3, by positivity, ?_⟩
  exact jump_tube_of_const_count hm_pos hmn t₀ ht₀ hq₀_mono hq₀_0 hq₀_n hq₀_jump
    (by positivity) fun i ↦ by linarith [hgap_q i]

/-- Interior case (`(i)`) of **Lemma 2.3 (`lem:coalescing`)**: if `f ∈ C([0, ∞), L₂↑)` has
constant finite distinct-values count on `[a, b]` (`a < b`), then every `u₀ ∈ (0, 1)` admits
`u₁ < u₀ < u₂` in `(0, 1)` and `α < β` in `[a, b]` such that `f_t` is constant on `[u₁, u₀)`
and on `[u₀, u₂)` for every `t ∈ [α, β]`. -/
theorem lem_coalescing_interior {f : C(ℝ≥0, L2Monotone)} {a b : ℝ≥0} (hab : a < b)
    (hconst : ∃ n : ℕ, ∀ t ∈ Set.Icc a b, distinctValuesCount (f t).1 = n)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u₁ u₂ : ℝ, ∃ α β : ℝ≥0,
      0 < u₁ ∧ u₁ < u₀ ∧ u₀ < u₂ ∧ u₂ < 1 ∧ a ≤ α ∧ α < β ∧ β ≤ b ∧
      ∀ t ∈ Set.Icc α β,
        (∃ c₁ : ℝ, ∀ x ∈ Set.Ico u₁ u₀, rightContVersion (f t).1 x = c₁) ∧
        (∃ c₂ : ℝ, ∀ x ∈ Set.Ico u₀ u₂, rightContVersion (f t).1 x = c₂) := by
  obtain ⟨n, hn⟩ := hconst
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hn_pos : 0 < n := by
    have h1 := distinctValuesCount_pos (f a).1
    rw [hn a ha_mem] at h1
    exact Nat.one_le_cast.mp h1
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hn1 : n = 1
  · subst hn1
    let u₁ : ℝ := u₀ / 2
    let u₂ : ℝ := (u₀ + 1) / 2
    refine ⟨u₁, u₂, a, b, by dsimp [u₁]; linarith [hu₀.1], by dsimp [u₁]; linarith [hu₀.1],
      by dsimp [u₂]; linarith [hu₀.2], by dsimp [u₂]; linarith [hu₀.2], le_rfl, hab, le_rfl,
      fun t ht ↦ ?_⟩
    have hcard1 : ((rightContVersion (f t).1) '' Set.Ioo 0 1).encard = 1 := by
      simpa [distinctValuesCount_def] using hn t ht
    obtain ⟨c, hc⟩ := Set.encard_eq_one.mp hcard1
    have hconst_all (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : rightContVersion (f t).1 x = c := by
      have : rightContVersion (f t).1 x ∈ ({c} : Set ℝ) := hc ▸ ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mp this
    exact ⟨⟨c, fun x hx ↦ hconst_all x ⟨(by dsimp [u₁] at hx; linarith [hx.1, hu₀.1]),
        hx.2.trans hu₀.2⟩⟩,
      ⟨c, fun x hx ↦ hconst_all x ⟨hu₀.1.trans_le hx.1,
        (by dsimp [u₂] at hx; linarith [hx.2, hu₀.2])⟩⟩⟩
  · have hn_ge2 : 2 ≤ n := by omega
    let m : ℕ := n - 1
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hmn : m + 1 = n := by dsimp [m]; omega
    by_cases h_inside : ∃ t₀ ∈ Set.Ioo a b,
        ¬ ∀ x ∈ Set.Ioo (0 : ℝ) u₀, rightContVersion (f t₀).1 x < rightContVersion (f t₀).1 u₀
    · obtain ⟨t₀, ht₀, hnot_jump⟩ := h_inside
      have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨ht₀.1.le, ht₀.2.le⟩
      obtain ⟨_, _, q₀, _, hq₀_mono, hq₀_0, hq₀_n, _, hq₀_jump⟩ :=
        exists_jump_partition_of_distinctValuesCount_eq (f t₀).2 (hn t₀ ht₀_mem)
      have hex_k : ∃ k : Fin n, u₀ ∈ Set.Ioo (q₀ k.castSucc) (q₀ k.succ) := by
        have hne_fil : (Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Fin.castSucc_zero, hq₀_0]; exact hu₀.1.le⟩⟩
        let j := (Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀).max' hne_fil
        have hj_le : q₀ j.castSucc ≤ u₀ := (Finset.mem_filter.mp (Finset.max'_mem _ hne_fil)).2
        have hj_lt : u₀ < q₀ j.succ := by
          by_cases hlast : j.1 + 1 = n
          · have hsucc_eq : j.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
            rw [hsucc_eq, hq₀_n]; exact hu₀.2
          · have hj1_lt : j.1 + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt j.2) hlast
            let j1 : Fin n := ⟨j.1 + 1, hj1_lt⟩
            by_contra hge
            have hmem1 : j1 ∈ Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
            have hle_max := Finset.le_max' _ j1 hmem1
            exact absurd hle_max (not_le.mpr (show j < j1 from Nat.lt_succ_self j.1))
        refine ⟨j, ?_, hj_lt⟩
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · exfalso
          by_cases hj0 : j.1 = 0
          · have hj_eq : j.castSucc = 0 := Fin.ext hj0
            rw [hj_eq, hq₀_0] at heq; linarith [hu₀.1]
          · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
            have hjp := hq₀_jump j hjpos
            rw [heq] at hjp
            exact hnot_jump hjp.2.2
        · exact hlt
      obtain ⟨k₀, hk₀_mem⟩ := hex_k
      obtain ⟨δ₀, hδ₀_pos, hgap_q⟩ := jump_min_gap_pos hn_pos hq₀_mono
      let δ : ℝ := min (δ₀ / 3) (min (u₀ - q₀ k₀.castSucc) (q₀ k₀.succ - u₀) / 2)
      have hδ : 0 < δ := by
        have h1 : 0 < u₀ - q₀ k₀.castSucc := sub_pos.mpr hk₀_mem.1
        have h2 : 0 < q₀ k₀.succ - u₀ := sub_pos.mpr hk₀_mem.2
        exact lt_min (by positivity) (by positivity)
      have hδ_gap (i : Fin n) : 3 * δ ≤ q₀ i.succ - q₀ i.castSucc := by
        have h1 : δ ≤ δ₀ / 3 := min_le_left _ _
        linarith [hgap_q i]
      let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
      obtain ⟨hp_a0, hp_b1, hp_sep, β, hαβ, hβb, htube⟩ :=
        jump_tube_of_const_count hm_pos hmn t₀ ht₀ hq₀_mono hq₀_0 hq₀_n
          (fun k hk ↦ let hk' := hq₀_jump k hk; ⟨hk'.1, hk'.2.2⟩) hδ hδ_gap
      let α : ℝ≥0 := t₀
      let u₁' : ℝ := u₀ - δ / 2
      let u₁ : ℝ := u₀ - δ / 4
      let u₂ : ℝ := u₀ + δ / 2
      have hδ_le_u0 : δ ≤ (u₀ - q₀ k₀.castSucc) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hδ_le_u1 : δ ≤ (q₀ k₀.succ - u₀) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      have hu₁'_pos : 0 < u₁' := by
        have hq_nn : 0 ≤ q₀ k₀.castSucc := by
          rw [← hq₀_0]; exact hq₀_mono.monotone (Fin.zero_le _)
        dsimp [u₁']; linarith [hδ]
      have hu₁_pos : 0 < u₁ := by dsimp [u₁, u₁'] at *; linarith [hδ]
      have hu₁'_lt : u₁' < u₁ := by dsimp [u₁', u₁]; linarith [hδ]
      have hu₁_lt : u₁ < u₀ := by dsimp [u₁]; linarith [hδ]
      have hu₂_gt : u₀ < u₂ := by dsimp [u₂]; linarith [hδ]
      have hu₂_lt1 : u₂ < 1 := by
        have hq_le1 : q₀ k₀.succ ≤ 1 := by
          rw [← hq₀_n]; exact hq₀_mono.monotone (Fin.le_last _)
        dsimp [u₂]; linarith [hδ]
      refine ⟨u₁, u₂, α, β, hu₁_pos, hu₁_lt, hu₂_gt, hu₂_lt1, ht₀.1.le, hαβ, hβb, fun t ht ↦ ?_⟩
      obtain ⟨_, uJ, vJ, huJ, hvJ, huvJ, hjumpJ⟩ := htube t ht
      have hgaps := jump_tube_gaps_at hm_pos hmn
        (hn t ⟨ht.1.trans' ht₀.1.le, ht.2.trans hβb⟩) hp_a0 hp_b1 hp_sep huJ hvJ huvJ hjumpJ
      have hconst_uv : ∃ c, ∀ x ∈ Set.Ioo u₁' u₂, rightContVersion (f t).1 x = c := by
        by_cases hk0_zero : k₀.1 = 0
        · have hu2_le_uJ : u₂ ≤ uJ ⟨0, hm_pos⟩ := by
            have hp0 : p ⟨0, hm_pos⟩ = q₀ k₀.succ := by
              apply congrArg q₀; ext; simp [hk0_zero, Fin.succ]
            have h1 : u₂ ≤ q₀ k₀.succ - δ := by dsimp [u₂]; linarith [hδ]
            have h2 : p ⟨0, hm_pos⟩ - δ < uJ ⟨0, hm_pos⟩ := (huJ ⟨0, hm_pos⟩).1
            linarith
          refine ⟨rightContVersion (f t).1 (uJ ⟨0, hm_pos⟩), fun x hx ↦ ?_⟩
          exact hgaps.2.2.1 x ⟨hu₁'_pos.trans hx.1, hx.2.trans_le hu2_le_uJ⟩
        · have hk0_pos : 0 < k₀.1 := Nat.pos_of_ne_zero hk0_zero
          let jm1 : Fin m := ⟨k₀.1 - 1, by omega⟩
          have hjm1_succ : jm1.1 + 1 = k₀.1 := Nat.sub_add_cancel hk0_pos
          have hv_le_u1' : vJ jm1 ≤ u₁' := by
            have hpm : p jm1 = q₀ k₀.castSucc := by apply congrArg q₀; ext; exact hjm1_succ
            have h1 : q₀ k₀.castSucc + δ ≤ u₁' := by dsimp [u₁']; linarith [hδ]
            have h2 : vJ jm1 < p jm1 + δ := (hvJ jm1).2
            linarith
          by_cases hk0_last : k₀.1 = m
          · have hjm1_eq : jm1 = ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
              Fin.ext (by simp [jm1, hk0_last])
            refine ⟨rightContVersion (f t).1 (vJ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩),
              fun x hx ↦ ?_⟩
            have hv_le' : vJ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ ≤ u₁' := hjm1_eq ▸ hv_le_u1'
            exact hgaps.2.2.2 x ⟨hv_le'.trans hx.1.le, hx.2.trans hu₂_lt1⟩
          · have hk0_lt_m : k₀.1 < m := lt_of_le_of_ne (by omega) hk0_last
            let j0 : Fin m := ⟨k₀.1, hk0_lt_m⟩
            have hu2_le_uJ : u₂ ≤ uJ j0 := by
              have hp0 : p j0 = q₀ k₀.succ := by apply congrArg q₀; ext; simp [j0]
              have h1 : u₂ ≤ q₀ k₀.succ - δ := by dsimp [u₂]; linarith [hδ]
              have h2 : p j0 - δ < uJ j0 := (huJ j0).1
              linarith
            refine ⟨rightContVersion (f t).1 (vJ jm1), fun x hx ↦ ?_⟩
            have hge := monotoneOn_rightContVersion (f t).2
              ⟨(hp_a0 jm1).trans ((huJ jm1).1.trans (huvJ jm1)),
                (hvJ jm1).2.trans (hp_b1 jm1)⟩
              ⟨hu₁'_pos.trans hx.1, hx.2.trans hu₂_lt1⟩ (hv_le_u1'.trans hx.1.le)
            have hle := monotoneOn_rightContVersion (f t).2
              ⟨hu₁'_pos.trans hx.1, hx.2.trans hu₂_lt1⟩
              ⟨(hp_a0 j0).trans (huJ j0).1, ((huvJ j0).trans (hvJ j0).2).trans (hp_b1 j0)⟩
              (hx.2.le.trans hu2_le_uJ)
            have heqv := hgaps.1 jm1 (hjm1_succ ▸ hk0_lt_m)
            have hjm1_eq : (⟨jm1.1 + 1, hjm1_succ ▸ hk0_lt_m⟩ : Fin m) = j0 := Fin.ext hjm1_succ
            rw [hjm1_eq] at heqv
            linarith
      obtain ⟨c, hc⟩ := hconst_uv
      exact ⟨⟨c, fun x hx ↦ hc x ⟨hu₁'_lt.trans_le hx.1, hx.2.trans hu₂_gt⟩⟩,
        ⟨c, fun x hx ↦ hc x ⟨(hu₁'_lt.trans hu₁_lt).trans_le hx.1, hx.2⟩⟩⟩
    · push Not at h_inside
      let t₀ : ℝ≥0 := ⟨((a : ℝ) + b) / 2, by positivity⟩
      have ht₀ : t₀ ∈ Set.Ioo a b := midpoint_mem_Ioo hab
      have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨ht₀.1.le, ht₀.2.le⟩
      have hjump_u0 (t : ℝ≥0) (ht : t ∈ Set.Ioo a b) :
          ∀ x ∈ Set.Ioo (0 : ℝ) u₀, rightContVersion (f t).1 x < rightContVersion (f t).1 u₀ :=
        h_inside t ht
      obtain ⟨_, _, q₀, _, hq₀_mono, hq₀_0, hq₀_n, hq₀_const, hq₀_jump⟩ :=
        exists_jump_partition_of_distinctValuesCount_eq (f t₀).2 (hn t₀ ht₀_mem)
      have hex_k : ∃ k₀ : Fin m, u₀ = q₀ ⟨k₀.1 + 1, by omega⟩ := by
        have hne_fil : (Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Fin.castSucc_zero, hq₀_0]; exact hu₀.1.le⟩⟩
        let j := (Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀).max' hne_fil
        have hj_le : q₀ j.castSucc ≤ u₀ := (Finset.mem_filter.mp (Finset.max'_mem _ hne_fil)).2
        have hj_lt : u₀ < q₀ j.succ := by
          by_cases hlast : j.1 + 1 = n
          · have hsucc_eq : j.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
            rw [hsucc_eq, hq₀_n]; exact hu₀.2
          · have hj1_lt : j.1 + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt j.2) hlast
            let j1 : Fin n := ⟨j.1 + 1, hj1_lt⟩
            by_contra hge
            have hmem1 : j1 ∈ Finset.univ.filter fun j : Fin n ↦ q₀ j.castSucc ≤ u₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
            exact absurd (Finset.le_max' _ j1 hmem1)
              (not_le.mpr (show j < j1 from Nat.lt_succ_self j.1))
        have heq_u0 : u₀ = q₀ j.castSucc := by
          rcases eq_or_lt_of_le hj_le with heq | hlt
          · exact heq.symm
          · exfalso
            let mid := (q₀ j.castSucc + u₀) / 2
            have hq_nn : 0 ≤ q₀ j.castSucc := by
              rw [← hq₀_0]; exact hq₀_mono.monotone (Fin.zero_le _)
            have hmid_mem : mid ∈ Set.Ico (q₀ j.castSucc) (q₀ j.succ) ∩ Set.Ioo 0 1 :=
              ⟨⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩,
                ⟨by dsimp [mid]; linarith [hu₀.1], by dsimp [mid]; linarith [hu₀.2]⟩⟩
            have hu0_mem : u₀ ∈ Set.Ico (q₀ j.castSucc) (q₀ j.succ) ∩ Set.Ioo 0 1 :=
              ⟨⟨hj_le, hj_lt⟩, hu₀⟩
            have h1 := hq₀_const j mid hmid_mem
            have h2 := hq₀_const j u₀ hu0_mem
            have hlt_v := hjump_u0 t₀ ht₀ mid ⟨hmid_mem.2.1, by dsimp [mid]; linarith⟩
            linarith
        have hj0 : j.1 ≠ 0 := by
          intro hj0
          have hj_eq : j.castSucc = 0 := Fin.ext hj0
          rw [hj_eq, hq₀_0] at heq_u0; linarith [hu₀.1]
        have hq_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = j.castSucc := by
          ext; simp; omega
        exact ⟨⟨j.1 - 1, by omega⟩, hq_eq ▸ heq_u0⟩
      obtain ⟨k₀, hk₀_eq⟩ := hex_k
      let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
      obtain ⟨δ, hδ, hp_a0, hp_b1, hp_sep, β, hαβ, hβb, htube⟩ :=
        jump_tube_of_const_count_third hn_pos hm_pos hmn t₀ ht₀ hq₀_mono hq₀_0 hq₀_n
          (fun k hk ↦ let hk' := hq₀_jump k hk; ⟨hk'.1, hk'.2.2⟩)
      let α : ℝ≥0 := t₀
      let u₁ : ℝ := u₀ - δ / 2
      let u₂ : ℝ := u₀ + δ / 2
      have hpk : p k₀ = u₀ := hk₀_eq.symm
      have hu₁_pos : 0 < u₁ := by
        have h1 : 0 < p k₀ - δ := hp_a0 k₀
        dsimp [u₁]; linarith [h1, hpk, hδ]
      have hu₁_lt : u₁ < u₀ := by dsimp [u₁]; linarith [hδ]
      have hu₂_gt : u₀ < u₂ := by dsimp [u₂]; linarith [hδ]
      have hu₂_lt1 : u₂ < 1 := by
        have h1 : p k₀ + δ < 1 := hp_b1 k₀
        dsimp [u₂]; linarith [h1, hpk, hδ]
      refine ⟨u₁, u₂, α, β, hu₁_pos, hu₁_lt, hu₂_gt, hu₂_lt1, ht₀.1.le, hαβ, hβb, fun t ht ↦ ?_⟩
      obtain ⟨ht_ab, uJ, vJ, huJ, hvJ, huvJ, hjumpJ⟩ := htube t ht
      have hcard_t : ((rightContVersion (f t).1) '' Set.Ioo 0 1).encard = n := by
        simpa [distinctValuesCount_def] using hn t ⟨ht.1.trans' ht₀.1.le, ht.2.trans hβb⟩
      have h_for_x (x : ℝ) (hx : x ∈ Set.Ico u₁ u₀) := by
        let u' : Fin m → ℝ := fun j ↦ if j = k₀ then x else uJ j
        let v' : Fin m → ℝ := fun j ↦ if j = k₀ then u₀ else vJ j
        have hx_in_pk0 : x ∈ Set.Ioo (p k₀ - δ) (p k₀ + δ) := by
          rw [hpk]; exact ⟨by dsimp [u₁] at hx; linarith [hx.1, hδ], hx.2.trans (by linarith [hδ])⟩
        have hu0_in_pk0 : u₀ ∈ Set.Ioo (p k₀ - δ) (p k₀ + δ) := by
          rw [hpk]; exact ⟨by linarith [hδ], by linarith [hδ]⟩
        have hu'_mem (j : Fin m) : u' j ∈ Set.Ioo (p j - δ) (p j + δ) := by
          by_cases hj : j = k₀
          · subst hj; simpa [u'] using hx_in_pk0
          · simpa [u', hj] using huJ j
        have hv'_mem (j : Fin m) : v' j ∈ Set.Ioo (p j - δ) (p j + δ) := by
          by_cases hj : j = k₀
          · subst hj; simpa [v'] using hu0_in_pk0
          · simpa [v', hj] using hvJ j
        have huv' (j : Fin m) : u' j < v' j := by
          by_cases hj : j = k₀
          · subst hj; simpa [u', v'] using hx.2
          · simpa [u', v', hj] using huvJ j
        have hjump' (j : Fin m) :
            rightContVersion (f t).1 (u' j) < rightContVersion (f t).1 (v' j) := by
          by_cases hj : j = k₀
          · subst hj; simpa [u', v'] using hjump_u0 t ht_ab x ⟨hu₁_pos.trans_le hx.1, hx.2⟩
          · simpa [u', v', hj] using hjumpJ j
        exact constOn_gaps_of_strict_jumps (monotoneOn_rightContVersion (f t).2)
          hm_pos hmn hcard_t u' v' (fun j ↦ (hp_a0 j).trans (hu'_mem j).1)
          (fun j ↦ (hv'_mem j).2.trans (hp_b1 j)) huv'
          (fun {j₁ j₂} hj ↦ (hv'_mem j₁).2.trans ((hp_sep hj).trans (hu'_mem j₂).1)) hjump'
      refine ⟨?_, ?_⟩
      · refine ⟨rightContVersion (f t).1 u₁, fun x hx ↦ ?_⟩
        by_cases hk0_zero : k₀.1 = 0
        · have hx_min := (h_for_x x hx).2.1
          have hu1_min := (h_for_x u₁ ⟨le_rfl, hu₁_lt⟩).2.1
          have hk0_eq0 : k₀ = ⟨0, hm_pos⟩ := Fin.ext hk0_zero
          have h1 : rightContVersion (f t).1 x ≤ rightContVersion (f t).1 u₁ := by
            have := hx_min u₁ ⟨hu₁_pos, hu₁_lt.trans hu₀.2⟩
            simpa [hk0_eq0] using this
          have h2 : rightContVersion (f t).1 u₁ ≤ rightContVersion (f t).1 x := by
            have := hu1_min x ⟨hu₁_pos.trans_le hx.1, hx.2.trans hu₀.2⟩
            simpa [hk0_eq0] using this
          exact le_antisymm h1 h2
        · have hk0_pos : 0 < k₀.1 := Nat.pos_of_ne_zero hk0_zero
          let jm1 : Fin m := ⟨k₀.1 - 1, by omega⟩
          have hjm1_succ : jm1.1 + 1 = k₀.1 := Nat.sub_add_cancel hk0_pos
          have hjm1_lt : jm1 < k₀ := by change k₀.1 - 1 < k₀.1; omega
          have hjm1_ne : jm1 ≠ k₀ := Fin.ne_of_lt hjm1_lt
          have hx_gap := (h_for_x x hx).1 jm1 (hjm1_succ ▸ k₀.2)
          have hu1_gap := (h_for_x u₁ ⟨le_rfl, hu₁_lt⟩).1 jm1 (hjm1_succ ▸ k₀.2)
          have hjm1_eq : (⟨jm1.1 + 1, hjm1_succ ▸ k₀.2⟩ : Fin m) = k₀ := Fin.ext hjm1_succ
          rw [hjm1_eq] at hx_gap hu1_gap
          simpa [hjm1_ne] using hx_gap.symm.trans hu1_gap
      · refine ⟨rightContVersion (f t).1 u₀, fun y hy ↦ ?_⟩
        have h_u1 := h_for_x u₁ ⟨le_rfl, hu₁_lt⟩
        by_cases hk0_last : k₀.1 = m - 1
        · have hk0_eq : k₀ = ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ := Fin.ext hk0_last
          have hy_ge : (if (⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ : Fin m) = k₀
              then u₀ else vJ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) ≤ y := by
            simpa [hk0_eq] using hy.1
          simpa [hk0_eq] using h_u1.2.2.2 y ⟨hy_ge, hy.2.trans hu₂_lt1⟩
        · have hk0_lt : k₀.1 + 1 < m := by omega
          let k1 : Fin m := ⟨k₀.1 + 1, hk0_lt⟩
          have hk1_ne : k1 ≠ k₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [k1] at this
          have hsep : u₂ ≤ uJ k1 := by
            have h1 := hp_sep (show k₀ < k1 by simp [Fin.lt_def, k1])
            have h2 := (huJ k1).1
            dsimp [u₂]; linarith [h1, h2, hpk, hδ]
          have hge := monotoneOn_rightContVersion (f t).2 hu₀ ⟨hu₀.1.trans_le hy.1,
            hy.2.trans hu₂_lt1⟩ hy.1
          have hle := monotoneOn_rightContVersion (f t).2 ⟨hu₀.1.trans_le hy.1,
            hy.2.trans hu₂_lt1⟩ ⟨(hp_a0 k1).trans (huJ k1).1,
              ((huvJ k1).trans (hvJ k1).2).trans (hp_b1 k1)⟩ (hy.2.le.trans hsep)
          have heqv := h_u1.1 k₀ hk0_lt
          have hk0_eq_k1 : (⟨k₀.1 + 1, hk0_lt⟩ : Fin m) = k1 := rfl
          rw [hk0_eq_k1] at heqv
          simp only [↓reduceIte, hk1_ne] at heqv
          linarith

/-- Boundary case (`(ii)`, `u₀ = 0`) of **Lemma 2.3 (`lem:coalescing`)**. -/
theorem lem_coalescing_zero {f : C(ℝ≥0, L2Monotone)} {a b : ℝ≥0} (hab : a < b)
    (hconst : ∃ n : ℕ, ∀ t ∈ Set.Icc a b, distinctValuesCount (f t).1 = n) :
    ∃ u₂ : ℝ, ∃ α β : ℝ≥0,
      0 < u₂ ∧ u₂ < 1 ∧ a ≤ α ∧ α < β ∧ β ≤ b ∧
      ∀ t ∈ Set.Icc α β, ∃ c : ℝ, ∀ x ∈ Set.Ioo 0 u₂, rightContVersion (f t).1 x = c := by
  obtain ⟨n, hn⟩ := hconst
  have hn_pos : 0 < n := by
    have h1 := distinctValuesCount_pos (f a).1
    rw [hn a ⟨le_rfl, hab.le⟩] at h1
    exact Nat.one_le_cast.mp h1
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1 / 2, a, b, by norm_num, by norm_num, le_rfl, hab, le_rfl, fun t ht ↦ ?_⟩
    have hcard1 : ((rightContVersion (f t).1) '' Set.Ioo 0 1).encard = 1 := by
      simpa [distinctValuesCount_def] using hn t ht
    obtain ⟨c, hc⟩ := Set.encard_eq_one.mp hcard1
    refine ⟨c, fun x hx ↦ ?_⟩
    exact Set.mem_singleton_iff.mp (hc ▸ ⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩, rfl⟩)
  · have hn_ge2 : 2 ≤ n := by omega
    let m : ℕ := n - 1
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hmn : m + 1 = n := by dsimp [m]; omega
    let t₀ : ℝ≥0 := ⟨((a : ℝ) + b) / 2, by positivity⟩
    have ht₀ : t₀ ∈ Set.Ioo a b := midpoint_mem_Ioo hab
    obtain ⟨_, _, q₀, _, hq₀_mono, hq₀_0, hq₀_n, _, hq₀_jump⟩ :=
      exists_jump_partition_of_distinctValuesCount_eq (f t₀).2 (hn t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
    obtain ⟨δ, hδ, hp_a0, hp_b1, hp_sep, β, hαβ, hβb, htube⟩ :=
      jump_tube_of_const_count_third hn_pos hm_pos hmn t₀ ht₀ hq₀_mono hq₀_0 hq₀_n
        (fun k hk ↦ let hk' := hq₀_jump k hk; ⟨hk'.1, hk'.2.2⟩)
    let u₂ : ℝ := p ⟨0, hm_pos⟩ - δ
    have hu₂_lt1 : u₂ < 1 := by
      have h1 := hp_b1 ⟨0, hm_pos⟩
      dsimp [u₂]; linarith [h1, hδ]
    refine ⟨u₂, t₀, β, hp_a0 _, hu₂_lt1, ht₀.1.le, hαβ, hβb, fun t ht ↦ ?_⟩
    obtain ⟨_, uJ, vJ, huJ, hvJ, huvJ, hjumpJ⟩ := htube t ht
    have hgaps := jump_tube_gaps_at hm_pos hmn
      (hn t ⟨ht.1.trans' ht₀.1.le, ht.2.trans hβb⟩) hp_a0 hp_b1 hp_sep huJ hvJ huvJ hjumpJ
    refine ⟨rightContVersion (f t).1 (uJ ⟨0, hm_pos⟩), fun x hx ↦ ?_⟩
    exact hgaps.2.2.1 x ⟨hx.1, hx.2.trans (huJ ⟨0, hm_pos⟩).1⟩

/-- Boundary case (`(ii)`, `u₀ = 1`) of **Lemma 2.3 (`lem:coalescing`)**. -/
theorem lem_coalescing_one {f : C(ℝ≥0, L2Monotone)} {a b : ℝ≥0} (hab : a < b)
    (hconst : ∃ n : ℕ, ∀ t ∈ Set.Icc a b, distinctValuesCount (f t).1 = n) :
    ∃ u₁ : ℝ, ∃ α β : ℝ≥0,
      0 < u₁ ∧ u₁ < 1 ∧ a ≤ α ∧ α < β ∧ β ≤ b ∧
      ∀ t ∈ Set.Icc α β, ∃ c : ℝ, ∀ x ∈ Set.Ico u₁ 1, rightContVersion (f t).1 x = c := by
  obtain ⟨n, hn⟩ := hconst
  have hn_pos : 0 < n := by
    have h1 := distinctValuesCount_pos (f a).1
    rw [hn a ⟨le_rfl, hab.le⟩] at h1
    exact Nat.one_le_cast.mp h1
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1 / 2, a, b, by norm_num, by norm_num, le_rfl, hab, le_rfl, fun t ht ↦ ?_⟩
    have hcard1 : ((rightContVersion (f t).1) '' Set.Ioo 0 1).encard = 1 := by
      simpa [distinctValuesCount_def] using hn t ht
    obtain ⟨c, hc⟩ := Set.encard_eq_one.mp hcard1
    refine ⟨c, fun x hx ↦ ?_⟩
    exact Set.mem_singleton_iff.mp (hc ▸ ⟨x, ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩, rfl⟩)
  · have hn_ge2 : 2 ≤ n := by omega
    let m : ℕ := n - 1
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hmn : m + 1 = n := by dsimp [m]; omega
    let t₀ : ℝ≥0 := ⟨((a : ℝ) + b) / 2, by positivity⟩
    have ht₀ : t₀ ∈ Set.Ioo a b := midpoint_mem_Ioo hab
    obtain ⟨_, _, q₀, _, hq₀_mono, hq₀_0, hq₀_n, _, hq₀_jump⟩ :=
      exists_jump_partition_of_distinctValuesCount_eq (f t₀).2 (hn t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    let p : Fin m → ℝ := fun j ↦ q₀ ⟨j.1 + 1, by omega⟩
    obtain ⟨δ, hδ, hp_a0, hp_b1, hp_sep, β, hαβ, hβb, htube⟩ :=
      jump_tube_of_const_count_third hn_pos hm_pos hmn t₀ ht₀ hq₀_mono hq₀_0 hq₀_n
        (fun k hk ↦ let hk' := hq₀_jump k hk; ⟨hk'.1, hk'.2.2⟩)
    let jl : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    let u₁ : ℝ := p jl + δ
    have hu₁_pos : 0 < u₁ := by
      have h1 := hp_a0 jl
      dsimp [u₁]; linarith [h1, hδ]
    refine ⟨u₁, t₀, β, hu₁_pos, hp_b1 jl, ht₀.1.le, hαβ, hβb, fun t ht ↦ ?_⟩
    obtain ⟨_, uJ, vJ, huJ, hvJ, huvJ, hjumpJ⟩ := htube t ht
    have hgaps := jump_tube_gaps_at hm_pos hmn
      (hn t ⟨ht.1.trans' ht₀.1.le, ht.2.trans hβb⟩) hp_a0 hp_b1 hp_sep huJ hvJ huvJ hjumpJ
    refine ⟨rightContVersion (f t).1 (vJ jl), fun x hx ↦ ?_⟩
    exact hgaps.2.2.2 x ⟨(hvJ jl).2.le.trans hx.1, hx.2⟩

end Papers.arxiv_2102_10943
