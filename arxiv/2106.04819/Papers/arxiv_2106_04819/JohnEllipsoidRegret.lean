module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04819.CuttingPlaneGeometry
public import Papers.arxiv_2106_04819.Reduction

/-!
# John Ellipsoid Cutting-Plane Regret (`thm:expdlogd`)

This module formalizes the `exp(O(d log d))` cutting-plane regret bound for querying the center
of the John ellipsoid (`thm:expdlogd`, `cutting_planes.tex:40-82`) and its instantiation via
`thm:reduction` (`intro.tex:18, 87`) from Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias,
Pasin Manurangsi, Renato Paes Leme, and Jon Schneider, *Contextual Recommendations and Low-Regret
Cutting-Plane Algorithms* (`arXiv:2106.04819v1`).

## Main declarations

- `Papers.arxiv_2106_04819.john_ellipsoid_cutting_plane_regret`: `25000 * d ^ (2 * (d + 1))`
  regret bound for querying `johnEllipsoidCenter (knowledgeSetSeq p v t)`.
- `Papers.arxiv_2106_04819.historyKnowledgeSet`,
  `Papers.arxiv_2106_04819.historyKnowledgeSet_properties`,
  `Papers.arxiv_2106_04819.johnEllipsoidRule`: history-based cutting-plane algorithm querying
  `johnEllipsoidCenter`.
- `Papers.arxiv_2106_04819.john_ellipsoid_rule_cutting_plane_regret`: adaptive-oracle version
  of `thm:expdlogd`.
- `Papers.arxiv_2106_04819.contextual_rec_john_ellipsoid_regret`: concrete contextual
  recommendation algorithm with `exp(O(d log d))` regret (`intro.tex:18, 87`).

## Source correspondence

- `cutting_planes.tex:40-82` (`thm:expdlogd`):
  `john_ellipsoid_cutting_plane_regret`, `johnEllipsoidRule`,
  `john_ellipsoid_rule_cutting_plane_regret`.
- `intro.tex:18, 87`:
  `contextual_rec_john_ellipsoid_regret`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Dyadic-scale John-ellipsoid regret in full-dimensional subspaces -/

section ExpDLogD

private lemma sum_nat_add_two_mul_half_pow (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j =
      6 - ((J : ℝ) + 4) * (1 / 2 : ℝ) ^ J := by
  induction J with
  | zero => simp; norm_num
  | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

private lemma dyadic_cutting_plane_regret_in_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} {L : ℕ → Set E} {c : ℕ → E} {g : ℕ → ℝ} {w : E}
    (hL_body : ∀ k ≤ m, Convex.IsConvexBody (L k))
    (hL_anti : ∀ k < m, L (k + 1) ⊆ L k)
    (hL0_sub : L 0 ⊆ Metric.closedBall (0 : E) 2)
    (hw_mem : w ∈ L m)
    (hc_john : ∀ k < m, ∃ A : E ≃ₗ[ℝ] E,
      A (c k) +ᵥ Metric.closedBall (0 : E) 1 ⊆ A '' L k ∧
      A '' L k ⊆ A (c k) +ᵥ ((Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1))
    (hstep : ∀ k < m, (g k ≤ 0 ∧ L (k + 1) = L k) ∨
      ∃ u : E, ‖u‖ = 1 ∧ g k ≤ Convex.width (L k) u ∧
        L (k + 1) = L k ∩ {y | 0 ≤ ⟪u, y - c k⟫_ℝ}) :
    ∑ k ∈ Finset.range m, g k ≤
      12000 * (Module.finrank ℝ E : ℝ) ^ (2 * (Module.finrank ℝ E + 1)) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdn_ge : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
  have hdn1_ge : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hn)
  have hL_le_zero : ∀ k ≤ m, L k ⊆ L 0 := by
    intro k hk; induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hL_anti k (by omega)).trans (ih (by omega))
  let S_act : Finset ℕ := (Finset.range m).filter (fun k ↦ ¬ (g k ≤ 0 ∧ L (k + 1) = L k))
  have hsum_le_act : ∑ k ∈ Finset.range m, g k ≤ ∑ k ∈ S_act, g k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m)
      (fun k ↦ ¬ (g k ≤ 0 ∧ L (k + 1) = L k))]
    have hnonpos : ∑ k ∈ (Finset.range m).filter
        (fun k ↦ ¬ ¬ (g k ≤ 0 ∧ L (k + 1) = L k)), g k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ (not_not.mp (Finset.mem_filter.mp hk).2).1
    linarith
  have hact_ex : ∀ k ∈ S_act, ∃ u : E, ‖u‖ = 1 ∧ g k ≤ Convex.width (L k) u ∧
      L (k + 1) = L k ∩ {y | 0 ≤ ⟪u, y - c k⟫_ℝ} := by
    intro k hk; simp only [S_act, Finset.mem_filter, Finset.mem_range] at hk
    exact (hstep k hk.1).resolve_left hk.2
  choose u_act hu_norm hg_le_w hL_next using hact_ex
  have hw_bounds : ∀ (k : ℕ) (hk : k ∈ S_act),
      0 < Convex.width (L k) (u_act k hk) ∧ Convex.width (L k) (u_act k hk) ≤ 4 := by
    intro k hk; have hkm : k < m := (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hbody := hL_body k hkm.le
    refine ⟨hbody.width_pos_of_norm_eq_one (hu_norm k hk), ?_⟩
    rw [Convex.width_def]; rcases (L k).eq_empty_or_nonempty with hemp | hKne
    · simp [hemp]
    · have habs_le2 : ∀ z ∈ L k, |⟪u_act k hk, z⟫_ℝ| ≤ 2 := fun z hz ↦ by
        have hz2 : ‖z‖ ≤ 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hL0_sub (hL_le_zero k hkm.le hz)
        calc |⟪u_act k hk, z⟫_ℝ| ≤ ‖u_act k hk‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ = ‖z‖ := by rw [hu_norm k hk, one_mul]
          _ ≤ 2 := hz2
      have hinf_ge : (-2 : ℝ) ≤ sInf ((fun z : E ↦ ⟪u_act k hk, z⟫_ℝ) '' L k) :=
        le_csInf (hKne.image _) fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (abs_le.mp (habs_le2 z hz)).1
      refine sub_le_iff_le_add.mpr (csSup_le (hKne.image _) fun _ ⟨x, hx, hxeq⟩ ↦ ?_)
      rw [← hxeq]; linarith [(abs_le.mp (habs_le2 x hx)).2]
  have hex_j : ∀ (k : ℕ) (hk : k ∈ S_act),
      ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) <
        Convex.width (L k) (u_act k hk) / (100 * (n : ℝ) ^ (n + 1)) := by
    intro k hk
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
      (div_pos (hw_bounds k hk).1 (by positivity : (0 : ℝ) < 100 * (n : ℝ) ^ (n + 1)))
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨j,
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self j)).trans hj⟩
  let j_act : ∀ k ∈ S_act, ℕ := fun k hk ↦ Nat.find (hex_j k hk)
  have hj_spec : ∀ (k : ℕ) (hk : k ∈ S_act),
      (1 / 2 : ℝ) ^ (j_act k hk + 1) <
        Convex.width (L k) (u_act k hk) / (100 * (n : ℝ) ^ (n + 1)) ∧
      Convex.width (L k) (u_act k hk) / (100 * (n : ℝ) ^ (n + 1)) ≤
        (1 / 2 : ℝ) ^ (j_act k hk) := by
    intro k hk; refine ⟨Nat.find_spec (hex_j k hk), ?_⟩
    cases hj0 : j_act k hk with
    | zero =>
      rw [pow_zero]; have hw4 := (hw_bounds k hk).2
      have hden : (100 : ℝ) ≤ 100 * (n : ℝ) ^ (n + 1) := by linarith
      rw [div_le_one (by positivity)]; linarith
    | succ j' =>
      have hmin := Nat.find_min (hex_j k hk) (show j' < j_act k hk by omega)
      push Not at hmin; exact hmin
  let j_fn : ℕ → ℕ := fun k ↦ if hk : k ∈ S_act then j_act k hk else 0
  let J : ℕ := S_act.sup j_fn
  have hbucket_sum : ∑ k ∈ S_act, g k =
      ∑ j ∈ Finset.range (J + 1), ∑ k ∈ S_act.filter (fun k ↦ j_fn k = j), g k := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hk ↦ ⟨j_fn k, Nat.lt_succ_of_le (Finset.le_sup hk), hk, rfl⟩,
        fun ⟨_, _, hk, _⟩ ↦ hk⟩
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro k hki hkj
      simp only [Finset.mem_filter] at hki hkj; exact hij (hki.2.symm.trans hkj.2)
  have hbucket_bound : ∀ j : ℕ,
      ∑ k ∈ S_act.filter (fun k ↦ j_fn k = j), g k ≤
        2000 * (n : ℝ) ^ (2 * (n + 1)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := by
    intro j; let B_j := S_act.filter (fun k ↦ j_fn k = j); let r : ℝ := (1 / 2) ^ j
    have hr_pos : 0 < r := by positivity
    have hr_le_one : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    let Φ : Set E → ℝ := fun S ↦ volume.real (S + r • Metric.closedBall (0 : E) 1)
    have hΦ_mono : ∀ k < m, Φ (L (k + 1)) ≤ Φ (L k) := fun k hk ↦
      ENNReal.toReal_mono
        (((hL_body k hk.le).isCompact.add
          ((isCompact_closedBall (0 : E) 1).smul r)).measure_lt_top.ne)
        (measure_mono (add_subset_add_right (hL_anti k hk)))
    have hΦ_contract : ∀ k ∈ B_j,
        Φ (L (k + 1)) ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) * Φ (L k) := by
      intro k hkB; simp only [B_j, Finset.mem_filter] at hkB; obtain ⟨hkS, hjk⟩ := hkB
      have hkm : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
      have hbody := hL_body k hkm.le; let u := u_act k hkS
      have hu : ‖u‖ = 1 := hu_norm k hkS
      have hw_pos : 0 < Convex.width (L k) u := (hw_bounds k hkS).1
      have h_lo : (1 / 2 : ℝ) ^ (j + 1) <
          Convex.width (L k) u / (100 * (n : ℝ) ^ (n + 1)) := by
        have h1 := (hj_spec k hkS).1
        have hjeq : j_act k hkS = j := by simpa [j_fn, hkS] using hjk
        rwa [hjeq] at h1
      have hr_le_w : r ≤ Convex.width (L k) u / (50 * (n : ℝ) ^ (n + 1)) := by
        have h2 : r / 2 = (1 / 2 : ℝ) ^ (j + 1) := by dsimp [r]; rw [pow_succ]; ring
        have h3 : r / 2 < Convex.width (L k) u / (100 * (n : ℝ) ^ (n + 1)) := h2 ▸ h_lo
        have h4 : Convex.width (L k) u / (100 * (n : ℝ) ^ (n + 1)) * 2 =
            Convex.width (L k) u / (50 * (n : ℝ) ^ (n + 1)) := by ring
        linarith
      let K_pos := L k ∩ {y | 0 ≤ ⟪u, y - c k⟫_ℝ}
      let K_neg := L k ∩ {y | ⟪u, y - c k⟫_ℝ ≤ 0}
      let K_zero := L k ∩ {y | ⟪u, y - c k⟫_ℝ = 0}
      have hLk1_eq : L (k + 1) = K_pos := hL_next k hkS
      have hunion : (K_pos + r • Metric.closedBall (0 : E) 1) ∪
          (K_neg + r • Metric.closedBall (0 : E) 1) = L k + r • Metric.closedBall (0 : E) 1 := by
        ext z; simp only [mem_union, mem_add, K_pos, K_neg, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun ⟨x, hx, b, hb, hxb⟩ ↦ ?_⟩
        · rcases h with ⟨x, ⟨hx, _⟩, b, hb, hxb⟩ | ⟨x, ⟨hx, _⟩, b, hb, hxb⟩
          exacts [⟨x, hx, b, hb, hxb⟩, ⟨x, hx, b, hb, hxb⟩]
        · rcases le_total 0 ⟪u, x - c k⟫_ℝ with hle | hge
          exacts [Or.inl ⟨x, ⟨hx, hle⟩, b, hb, hxb⟩, Or.inr ⟨x, ⟨hx, hge⟩, b, hb, hxb⟩]
      have hinter_sub : (K_pos + r • Metric.closedBall (0 : E) 1) ∩
          (K_neg + r • Metric.closedBall (0 : E) 1) ⊆ K_zero + r • Metric.closedBall (0 : E) 1 := by
        rintro z ⟨⟨x₁, ⟨hx₁, h1⟩, _, ⟨b₁, hb₁, rfl⟩, hzeq₁⟩,
          ⟨x₂, ⟨hx₂, h2⟩, _, ⟨b₂, hb₂, rfl⟩, hzeq₂⟩⟩
        change 0 ≤ ⟪u, x₁ - c k⟫_ℝ at h1; change ⟪u, x₂ - c k⟫_ℝ ≤ 0 at h2
        let α₁ : ℝ := ⟪u, x₁ - c k⟫_ℝ; let α₂ : ℝ := -⟪u, x₂ - c k⟫_ℝ
        have hα₁ : 0 ≤ α₁ := h1; have hα₂ : 0 ≤ α₂ := by dsimp [α₂]; linarith
        rcases eq_or_lt_of_le (add_nonneg hα₁ hα₂) with hzero | hpos
        · have hx₁_eq : ⟪u, x₁ - c k⟫_ℝ = 0 := by linarith
          exact ⟨x₁, ⟨hx₁, hx₁_eq⟩, r • b₁, ⟨b₁, hb₁, rfl⟩, hzeq₁⟩
        · let θ₁ : ℝ := α₂ / (α₁ + α₂); let θ₂ : ℝ := α₁ / (α₁ + α₂)
          have hθ₁ : 0 ≤ θ₁ := div_nonneg hα₂ hpos.le; have hθ₂ : 0 ≤ θ₂ := div_nonneg hα₁ hpos.le
          have hθsum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; rw [← add_div, add_comm, div_self hpos.ne']
          let x₀ : E := θ₁ • x₁ + θ₂ • x₂
          have hx₀L : x₀ ∈ L k := hbody.convex hx₁ hx₂ hθ₁ hθ₂ hθsum
          have hx₀_inner : ⟪u, x₀ - c k⟫_ℝ = 0 := by
            have hsub : x₀ - c k = θ₁ • (x₁ - c k) + θ₂ • (x₂ - c k) := by
              dsimp [x₀]; calc θ₁ • x₁ + θ₂ • x₂ - c k
                  = θ₁ • x₁ + θ₂ • x₂ - (θ₁ + θ₂) • c k := by rw [hθsum, one_smul]
                _ = θ₁ • (x₁ - c k) + θ₂ • (x₂ - c k) := by module
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
            dsimp [θ₁, θ₂, α₁, α₂]; field_simp [hpos.ne']; ring
          let b₀ : E := θ₁ • b₁ + θ₂ • b₂
          have hb₀ : b₀ ∈ Metric.closedBall (0 : E) 1 :=
            (convex_closedBall (0 : E) 1) hb₁ hb₂ hθ₁ hθ₂ hθsum
          refine ⟨x₀, ⟨hx₀L, hx₀_inner⟩, r • b₀, ⟨b₀, hb₀, rfl⟩, ?_⟩
          have hz_comb : z = θ₁ • z + θ₂ • z := by rw [← add_smul, hθsum, one_smul]
          dsimp only at hzeq₁ hzeq₂
          calc x₀ + r • b₀ = θ₁ • (x₁ + r • b₁) + θ₂ • (x₂ + r • b₂) := by dsimp [x₀, b₀]; module
            _ = θ₁ • z + θ₂ • z := by rw [hzeq₁, hzeq₂]
            _ = z := hz_comb.symm
      have hK_neg_comp : IsCompact (K_neg + r • Metric.closedBall (0 : E) 1) :=
        (hbody.isCompact.inter_right (isClosed_le (continuous_const.inner
          (continuous_id.sub continuous_const)) continuous_const)).add
          ((isCompact_closedBall (0 : E) 1).smul r)
      have hK_pos_comp : IsCompact (K_pos + r • Metric.closedBall (0 : E) 1) :=
        (hbody.isCompact.inter_right (isClosed_le continuous_const (continuous_const.inner
          (continuous_id.sub continuous_const)))).add
          ((isCompact_closedBall (0 : E) 1).smul r)
      have hK_zero_comp : IsCompact (K_zero + r • Metric.closedBall (0 : E) 1) :=
        (hbody.isCompact.inter_right (isClosed_eq (continuous_const.inner
          (continuous_id.sub continuous_const)) continuous_const)).add
          ((isCompact_closedBall (0 : E) 1).smul r)
      have hsum_Φ : Φ K_pos + Φ K_neg ≤ Φ (L k) + Φ K_zero := by
        have hmeas := measure_union_add_inter (μ := volume)
          (K_pos + r • Metric.closedBall (0 : E) 1) hK_neg_comp.isClosed.measurableSet
        rw [hunion] at hmeas
        have hinter_le : volume.real ((K_pos + r • Metric.closedBall (0 : E) 1) ∩
            (K_neg + r • Metric.closedBall (0 : E) 1)) ≤ Φ K_zero :=
          ENNReal.toReal_mono hK_zero_comp.measure_lt_top.ne (measure_mono hinter_sub)
        have hto := congrArg ENNReal.toReal hmeas
        rw [ENNReal.toReal_add
            ((hbody.isCompact.add ((isCompact_closedBall (0 : E) 1).smul r)).measure_lt_top.ne)
            (ne_top_of_le_ne_top hK_zero_comp.measure_lt_top.ne (measure_mono hinter_sub)),
          ENNReal.toReal_add hK_pos_comp.measure_lt_top.ne hK_neg_comp.measure_lt_top.ne] at hto
        change Φ (L k) + volume.real ((K_pos + r • Metric.closedBall (0 : E) 1) ∩
          (K_neg + r • Metric.closedBall (0 : E) 1)) = Φ K_pos + Φ K_neg at hto; linarith
      have hcone : Φ K_zero ≤ (1 / (25 * (n : ℝ) ^ n)) * Φ (L k) := by
        have hK_zero_eq : K_zero = L k ∩ {x | ⟪x, u⟫_ℝ = ⟪c k, u⟫_ℝ} := by
          ext x; simp only [K_zero, mem_inter_iff, mem_ofPred_eq, inner_sub_right, sub_eq_zero]
          exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [real_inner_comm u x, real_inner_comm u (c k)]⟩,
            fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [real_inner_comm x u, real_inner_comm (c k) u]⟩⟩
        have hcone0 :=
          Convex.volumeReal_inter_hyperplane_add_closedBall_le hbody hu ⟪c k, u⟫_ℝ hr_pos.le
        change Φ (L k ∩ {x | ⟪x, u⟫_ℝ = ⟪c k, u⟫_ℝ}) ≤
          (2 * r * (n : ℝ) / Convex.width (L k) u) * Φ (L k) at hcone0; rw [hK_zero_eq]
        have hcoeff : 2 * r * (n : ℝ) / Convex.width (L k) u ≤ 1 / (25 * (n : ℝ) ^ n) := by
          rw [div_le_div_iff₀ hw_pos (by positivity)]
          have hmul : 2 * r * (n : ℝ) * (25 * (n : ℝ) ^ n) = 50 * (n : ℝ) ^ (n + 1) * r := by
            rw [pow_succ]; ring
          rw [hmul]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * (n : ℝ) ^ (n + 1))).mp hr_le_w
          linarith
        exact hcone0.trans (mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg)
      obtain ⟨A, hA_in, hA_out⟩ := hc_john k hkm
      have hratio0 := john_ellipsoid_halfspace_ratio_in_space hn hA_in hA_out u hr_pos.le
      dsimp only at hratio0; rw [A.symm_apply_apply (c k)] at hratio0
      change Φ K_pos ≤ (1 - 1 / (10 * (n : ℝ) ^ n)) * (Φ K_pos + Φ K_neg) at hratio0
      have h10_nonneg : 0 ≤ 1 - 1 / (10 * (n : ℝ) ^ n) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hcomb : Φ K_pos ≤
          (1 - 1 / (10 * (n : ℝ) ^ n)) * (1 + 1 / (25 * (n : ℝ) ^ n)) * Φ (L k) := by
        calc Φ K_pos ≤ (1 - 1 / (10 * (n : ℝ) ^ n)) * (Φ K_pos + Φ K_neg) := hratio0
          _ ≤ (1 - 1 / (10 * (n : ℝ) ^ n)) * (Φ (L k) + Φ K_zero) :=
              mul_le_mul_of_nonneg_left hsum_Φ h10_nonneg
          _ ≤ (1 - 1 / (10 * (n : ℝ) ^ n)) * (Φ (L k) + (1 / (25 * (n : ℝ) ^ n)) * Φ (L k)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hcone _) h10_nonneg
          _ = (1 - 1 / (10 * (n : ℝ) ^ n)) * (1 + 1 / (25 * (n : ℝ) ^ n)) * Φ (L k) := by ring
      have hprod : (1 - 1 / (10 * (n : ℝ) ^ n)) * (1 + 1 / (25 * (n : ℝ) ^ n)) ≤
          1 - 1 / (20 * (n : ℝ) ^ n) := by
        have hdiff : (1 - 1 / (20 * (n : ℝ) ^ n)) -
            (1 - 1 / (10 * (n : ℝ) ^ n)) * (1 + 1 / (25 * (n : ℝ) ^ n)) =
            (5 * (n : ℝ) ^ n + 2) / (500 * ((n : ℝ) ^ n) ^ 2) := by
          have hdn_pos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
          field_simp [hdn_pos.ne']; ring
        have hpos : 0 ≤ (5 * (n : ℝ) ^ n + 2) / (500 * ((n : ℝ) ^ n) ^ 2) := by positivity
        linarith
      rw [hLk1_eq]; exact hcomb.trans (mul_le_mul_of_nonneg_right hprod measureReal_nonneg)
    have h10_pos : 0 < 1 - 1 / (20 * (n : ℝ) ^ n) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hΦ_iter : ∀ t ≤ m,
        Φ (L t) ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) ^ ((B_j.filter (· < t)).card) * Φ (L 0) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hfilter : B_j.filter (· < t + 1) =
            if t ∈ B_j then insert t (B_j.filter (· < t)) else B_j.filter (· < t) := by
          ext x; simp only [Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
          split_ifs with htB <;> simp only [Finset.mem_insert, Finset.mem_filter]
          · exact ⟨(by rintro ⟨hxB, hxt | rfl⟩; exacts [Or.inr ⟨hxB, hxt⟩, Or.inl rfl]),
              (by rintro (rfl | ⟨hxB, hxt⟩); exacts [⟨htB, Or.inr rfl⟩, ⟨hxB, Or.inl hxt⟩])⟩
          · exact ⟨fun ⟨hxB, h⟩ ↦ ⟨hxB, h.resolve_right fun htx ↦ htB (htx ▸ hxB)⟩,
              fun ⟨hxB, hxt⟩ ↦ ⟨hxB, Or.inl hxt⟩⟩
        split_ifs at hfilter with htB
        · rw [hfilter, Finset.card_insert_of_notMem (by simp), pow_succ']
          calc Φ (L (t + 1)) ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) * Φ (L t) := hΦ_contract t htB
            _ ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) *
                ((1 - 1 / (20 * (n : ℝ) ^ n)) ^ (B_j.filter (· < t)).card * Φ (L 0)) :=
                mul_le_mul_of_nonneg_left (ih (by omega)) h10_pos.le
            _ = (1 - 1 / (20 * (n : ℝ) ^ n)) *
                (1 - 1 / (20 * (n : ℝ) ^ n)) ^ (B_j.filter (· < t)).card * Φ (L 0) := by ring
        · rw [hfilter]; exact (hΦ_mono t (by omega)).trans (ih (by omega))
    have hΦ_m := hΦ_iter m le_rfl
    have hfilter_m : B_j.filter (· < m) = B_j := by
      ext k; simp only [B_j, Finset.mem_filter, S_act, Finset.mem_range]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.1⟩⟩
    rw [hfilter_m] at hΦ_m
    have hvol_B1_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
      (Convex.isConvexBody_closedBall (0 : E) one_pos).volumeReal_pos
    have hΦ_low : r ^ n * volume.real (Metric.closedBall (0 : E) 1) ≤ Φ (L m) := by
      have hsub : w +ᵥ (r • Metric.closedBall (0 : E) 1) ⊆
          L m + r • Metric.closedBall (0 : E) 1 := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨w, hw_mem, z, hz, by simp⟩
      have hle := ENNReal.toReal_mono
        (((hL_body m le_rfl).isCompact.add
          ((isCompact_closedBall (0 : E) 1).smul r)).measure_lt_top (μ := volume)).ne
        (measure_mono hsub)
      have hv : volume.real (w +ᵥ (r • Metric.closedBall (0 : E) 1)) =
          r ^ n * volume.real (Metric.closedBall (0 : E) 1) := by
        rw [measureReal_def, measure_vadd, ← measureReal_def,
          Convex.volumeReal_smul_nonneg hr_pos.le]
      rw [← measureReal_def, ← measureReal_def, hv] at hle; exact hle
    have hΦ_high : Φ (L 0) ≤ (3 : ℝ) ^ n * volume.real (Metric.closedBall (0 : E) 1) := by
      have hsub : L 0 + r • Metric.closedBall (0 : E) 1 ⊆
          (3 : ℝ) • Metric.closedBall (0 : E) 1 := by
        rw [smul_closedBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ 3)]
        rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
        have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hL0_sub hx
        have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        calc ‖x + r • z‖ ≤ ‖x‖ + ‖r • z‖ := norm_add_le x (r • z)
          _ = ‖x‖ + r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          _ ≤ 2 + 1 * 1 := by nlinarith
          _ = 3 := by norm_num
      have hle := ENNReal.toReal_mono
        (((isCompact_closedBall (0 : E) 1).smul (3 : ℝ)).measure_lt_top (μ := volume)).ne
        (measure_mono hsub)
      rw [← measureReal_def, ← measureReal_def,
        Convex.volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hle
      exact hle
    have hpow_le : r ^ n ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card * (3 : ℝ) ^ n := by
      have h1 : r ^ n * volume.real (Metric.closedBall (0 : E) 1) ≤
          (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card * (3 : ℝ) ^ n *
            volume.real (Metric.closedBall (0 : E) 1) := by
        calc r ^ n * volume.real (Metric.closedBall (0 : E) 1) ≤ Φ (L m) := hΦ_low
          _ ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card * Φ (L 0) := hΦ_m
          _ ≤ (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card *
              ((3 : ℝ) ^ n * volume.real (Metric.closedBall (0 : E) 1)) :=
              mul_le_mul_of_nonneg_left hΦ_high (pow_nonneg h10_pos.le _)
          _ = (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card * (3 : ℝ) ^ n *
              volume.real (Metric.closedBall (0 : E) 1) := by ring
      exact le_of_mul_le_mul_right h1 hvol_B1_pos
    have hexp_le : (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card ≤
        Real.exp (-((B_j.card : ℝ) / (20 * (n : ℝ) ^ n))) := by
      have h1 := Real.add_one_le_exp (-(1 / (20 * (n : ℝ) ^ n))); rw [neg_add_eq_sub] at h1
      calc (1 - 1 / (20 * (n : ℝ) ^ n)) ^ B_j.card
          ≤ (Real.exp (-(1 / (20 * (n : ℝ) ^ n)))) ^ B_j.card := pow_le_pow_left₀ h10_pos.le h1 _
        _ = Real.exp ((B_j.card : ℝ) * -(1 / (20 * (n : ℝ) ^ n))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((B_j.card : ℝ) / (20 * (n : ℝ) ^ n))) := by ring_nf
    have hrn_eq : r ^ n = Real.exp (-((j : ℝ) * (n : ℝ) * Real.log 2)) := by
      dsimp [r]; rw [one_div, ← pow_mul, inv_pow, ← Nat.cast_mul, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h3n_eq : (3 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hcard_le : (B_j.card : ℝ) ≤ 20 * (n : ℝ) ^ (n + 1) * ((j : ℝ) + 2) := by
      have hexp_ineq : Real.exp (-((j : ℝ) * (n : ℝ) * Real.log 2)) ≤
          Real.exp (-((B_j.card : ℝ) / (20 * (n : ℝ) ^ n)) + (n : ℝ) * Real.log 3) := by
        rw [Real.exp_add, ← hrn_eq, ← h3n_eq]
        exact hpow_le.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
      have hlog_ineq := Real.exp_le_exp.mp hexp_ineq
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr he2.le
      have hlog3_le : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hjn_nn : (0 : ℝ) ≤ (j : ℝ) * (n : ℝ) := by positivity
      have h1 : (j : ℝ) * (n : ℝ) * Real.log 2 ≤ (j : ℝ) * (n : ℝ) := by nlinarith
      have h2 : (n : ℝ) * Real.log 3 ≤ (n : ℝ) * 2 := by nlinarith
      have hdiv_le : (B_j.card : ℝ) / (20 * (n : ℝ) ^ n) ≤ (n : ℝ) * ((j : ℝ) + 2) := by linarith
      calc (B_j.card : ℝ) ≤ (n : ℝ) * ((j : ℝ) + 2) * (20 * (n : ℝ) ^ n) :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < 20 * (n : ℝ) ^ n)).mp hdiv_le
        _ = 20 * (n : ℝ) ^ (n + 1) * ((j : ℝ) + 2) := by rw [pow_succ]; ring
    have hg_each : ∀ k ∈ B_j, g k ≤ 100 * (n : ℝ) ^ (n + 1) * r := by
      intro k hkB; simp only [B_j, Finset.mem_filter] at hkB; obtain ⟨hkS, hjk⟩ := hkB
      have h2 := (hj_spec k hkS).2
      rw [(by simpa [j_fn, hkS] using hjk : j_act k hkS = j)] at h2
      have hw_le := (div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (n : ℝ) ^ (n + 1))).mp h2
      exact (hg_le_w k hkS).trans (hw_le.trans_eq (mul_comm r _))
    calc ∑ k ∈ B_j, g k ≤ ∑ _k ∈ B_j, (100 * (n : ℝ) ^ (n + 1) * r) := Finset.sum_le_sum hg_each
      _ = (B_j.card : ℝ) * (100 * (n : ℝ) ^ (n + 1) * r) := by simp
      _ ≤ (20 * (n : ℝ) ^ (n + 1) * ((j : ℝ) + 2)) * (100 * (n : ℝ) ^ (n + 1) * r) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2000 * (n : ℝ) ^ (2 * (n + 1)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := by
          dsimp [r]; rw [two_mul, pow_add]; ring
  calc ∑ k ∈ Finset.range m, g k ≤ ∑ k ∈ S_act, g k := hsum_le_act
    _ = ∑ j ∈ Finset.range (J + 1), ∑ k ∈ S_act.filter (fun k ↦ j_fn k = j), g k := hbucket_sum
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          2000 * (n : ℝ) ^ (2 * (n + 1)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun j _ ↦ hbucket_bound j
    _ = 2000 * (n : ℝ) ^ (2 * (n + 1)) * (6 - ((J : ℝ) + 4) * (1 / 2 : ℝ) ^ J) := by
        rw [← Finset.mul_sum, sum_nat_add_two_mul_half_pow J]
    _ ≤ 12000 * (n : ℝ) ^ (2 * (n + 1)) := by
        have htail : 0 ≤ ((J : ℝ) + 4) * (1 / 2 : ℝ) ^ J := by positivity
        nlinarith [pow_nonneg hn_pos.le (2 * (n + 1))]

/-- `exp(O(d log d))` cutting-plane regret bound (`thm:expdlogd`, `cutting_planes.tex:40-82`):
for any dimension `1 ≤ d`, hidden point `wStar ∈ unitBall d`, and horizon `T : ℕ`, if at every
round `t` the learner queries `p t = johnEllipsoidCenter (knowledgeSetSeq p v t)` and the
separation oracle returns `v t ∈ unitSphere d` with `0 ≤ ⟪wStar - p t, v t⟫_ℝ`, then
`cuttingPlaneRegret wStar p v T ≤ 25000 * (d : ℝ) ^ (2 * (d + 1))`. -/
theorem john_ellipsoid_cutting_plane_regret {d : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {p v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t, p t = johnEllipsoidCenter (knowledgeSetSeq p v t))
    (hv : ∀ t, v t ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p t, v t⟫_ℝ) (T : ℕ) :
    cuttingPlaneRegret wStar p v T ≤ 25000 * (d : ℝ) ^ (2 * (d + 1)) := by
  classical
  let dimK : ℕ → ℕ := fun t ↦ Module.finrank ℝ (vectorSpan ℝ (knowledgeSetSeq p v t))
  have hdim_le : ∀ t, dimK t ≤ d := fun t ↦ by
    simpa only [dimK, finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (knowledgeSetSeq p v t))
  have hdim_anti : Antitone dimK := fun _ _ hst ↦
    Submodule.finrank_mono (vectorSpan_mono ℝ (knowledgeSetSeq_antitone p v hst))
  have hwStar_mem : ∀ t, wStar ∈ knowledgeSetSeq p v t := fun t ↦
    mem_knowledgeSetSeq hwStar fun s _ ↦ (hv s).2
  have hsum_split : cuttingPlaneRegret wStar p v T =
      ∑ d' ∈ Finset.range (d + 1), ∑ t ∈ (Finset.range T).filter (fun t ↦ dimK t = d'),
        ⟪wStar - p t, v t⟫_ℝ := by
    rw [cuttingPlaneRegret_def, ← Finset.sum_biUnion]
    · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ht ↦ ⟨dimK t, Nat.lt_succ_of_le (hdim_le t), ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t hti htj
      simp only [Finset.mem_filter] at hti htj; exact hij (hti.2.symm.trans htj.2)
  have hzero_dim : ∑ t ∈ (Finset.range T).filter (fun t ↦ dimK t = 0),
      ⟪wStar - p t, v t⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    have hbot : vectorSpan ℝ (knowledgeSetSeq p v t) = ⊥ := Submodule.finrank_eq_zero.mp ht.2
    have hpt_mem : p t ∈ knowledgeSetSeq p v t := hp t ▸ johnEllipsoidCenter_mem
      (knowledgeSetSeq_convex p v t) (knowledgeSetSeq_compact p v t) ⟨wStar, hwStar_mem t⟩
    have hvsub : p t -ᵥ wStar ∈ vectorSpan ℝ (knowledgeSetSeq p v t) :=
      vsub_mem_vectorSpan ℝ hpt_mem (hwStar_mem t)
    rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
    rw [hvsub, sub_self, inner_zero_left]
  have hpos_dim : ∀ d' ∈ Finset.Icc 1 d,
      ∑ t ∈ (Finset.range T).filter (fun t ↦ dimK t = d'), ⟪wStar - p t, v t⟫_ℝ ≤
        12002 * (d' : ℝ) ^ (2 * (d' + 1)) := by
    intro d' hd'; simp only [Finset.mem_Icc] at hd'
    let F_d' := (Finset.range T).filter (fun t ↦ dimK t = d')
    change ∑ t ∈ F_d', ⟪wStar - p t, v t⟫_ℝ ≤ 12002 * (d' : ℝ) ^ (2 * (d' + 1))
    rcases F_d'.eq_empty_or_nonempty with hemp | hFne
    · rw [hemp, Finset.sum_empty]; positivity
    · let a : ℕ := F_d'.min' hFne; let b : ℕ := F_d'.max' hFne
      have ha_mem : a ∈ F_d' := Finset.min'_mem F_d' hFne
      have hb_mem : b ∈ F_d' := Finset.max'_mem F_d' hFne
      have ha_dim : dimK a = d' := (Finset.mem_filter.mp ha_mem).2
      have hb_dim : dimK b = d' := (Finset.mem_filter.mp hb_mem).2
      have hb_lt_T : b < T := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
      have hF_eq : F_d' = Finset.Icc a b := by
        ext t; simp only [F_d', Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        refine ⟨fun ⟨htT, htd⟩ ↦
          ⟨Finset.min'_le F_d' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, htd⟩),
            Finset.le_max' F_d' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, htd⟩)⟩,
          fun ⟨hat, htb⟩ ↦ ⟨lt_of_le_of_lt htb hb_lt_T,
            le_antisymm ((hdim_anti hat).trans_eq ha_dim) (hb_dim.symm.trans_le (hdim_anti htb))⟩⟩
      let m : ℕ := b - a; have hab : a ≤ b := Finset.min'_le F_d' b hb_mem
      have hIcc_split : Finset.Icc a b = insert b ((Finset.range m).image (fun k ↦ a + k)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hat, htb⟩ ↦ (eq_or_lt_of_le htb).imp id fun hlt ↦ ⟨t - a, by omega, by omega⟩,
          by rintro (rfl | ⟨k, hk, rfl⟩) <;> omega⟩
      have hb_notMem : b ∉ (Finset.range m).image (fun k ↦ a + k) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]; intro k hk hkb; omega
      rw [hF_eq, hIcc_split, Finset.sum_insert hb_notMem,
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hb_regret : ⟪wStar - p b, v b⟫_ℝ ≤ 2 := by
        have hpb : p b ∈ unitBall d := knowledgeSetSeq_subset_unitBall p v b
          (hp b ▸ johnEllipsoidCenter_mem (knowledgeSetSeq_convex p v b)
            (knowledgeSetSeq_compact p v b) ⟨wStar, hwStar_mem b⟩)
        calc ⟪wStar - p b, v b⟫_ℝ ≤ ‖wStar - p b‖ * ‖v b‖ := real_inner_le_norm _ _
          _ = ‖wStar - p b‖ := by rw [mem_unitSphere_iff.mp (hv b).1, mul_one]
          _ ≤ 2 := norm_sub_le_two_of_mem_unitBall hwStar hpb
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ (knowledgeSetSeq p v a)
      have hW_dim : Module.finrank ℝ W = d' := ha_dim
      have hW_pos : 1 ≤ Module.finrank ℝ W := by omega
      have hW_eq : ∀ k ≤ m, vectorSpan ℝ (knowledgeSetSeq p v (a + k)) = W := fun k hk ↦
        Submodule.eq_of_le_of_finrank_eq
          (vectorSpan_mono ℝ (knowledgeSetSeq_antitone p v (Nat.le_add_right a k)))
          ((le_antisymm ((hdim_anti (Nat.le_add_right a k)).trans_eq ha_dim)
            (hb_dim.symm.trans_le (hdim_anti (by omega)))).trans hW_dim.symm)
      let L : ℕ → Set W := fun k ↦ subspaceSet W wStar (knowledgeSetSeq p v (a + k))
      have hL_body : ∀ k ≤ m, Convex.IsConvexBody (L k) := fun k hk ↦ by
        have hbody0 := isConvexBody_subspaceSet (knowledgeSetSeq_convex p v (a + k))
          (knowledgeSetSeq_compact p v (a + k)) (hwStar_mem (a + k))
        rwa [hW_eq k hk] at hbody0
      have hL_anti : ∀ k < m, L (k + 1) ⊆ L k := fun k hk _ hy ↦
        mem_subspaceSet_iff.mpr
          (knowledgeSetSeq_antitone p v (by omega : a + k ≤ a + (k + 1))
            (mem_subspaceSet_iff.mp hy))
      have hL0_sub : L 0 ⊆ Metric.closedBall (0 : W) 2 := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy_mem : wStar + (y : EuclideanSpace ℝ (Fin d)) ∈ unitBall d :=
          knowledgeSetSeq_subset_unitBall p v (a + 0) (mem_subspaceSet_iff.mp hy)
        have hsub : (y : EuclideanSpace ℝ (Fin d)) =
            (wStar + (y : EuclideanSpace ℝ (Fin d))) - wStar := by abel
        simpa [AddSubgroupClass.coe_norm] using
          (by rw [hsub]; exact norm_sub_le_two_of_mem_unitBall hy_mem hwStar :
            ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 2)
      have hw_mem : (0 : W) ∈ L m := by
        rw [mem_subspaceSet_iff]
        simpa using hwStar_mem (a + m)
      have hc_mem_W : ∀ k < m, p (a + k) - wStar ∈ W := fun k hk ↦ by
        have hpk : p (a + k) ∈ knowledgeSetSeq p v (a + k) := hp (a + k) ▸
          johnEllipsoidCenter_mem (knowledgeSetSeq_convex p v (a + k))
            (knowledgeSetSeq_compact p v (a + k)) ⟨wStar, hwStar_mem (a + k)⟩
        have hmem : p (a + k) -ᵥ wStar ∈ vectorSpan ℝ (knowledgeSetSeq p v (a + k)) :=
          vsub_mem_vectorSpan ℝ hpk (hwStar_mem (a + k))
        rwa [hW_eq k hk.le] at hmem
      let c : ℕ → W := fun k ↦ if hk : k < m then ⟨p (a + k) - wStar, hc_mem_W k hk⟩ else 0
      have hc_john : ∀ k < m, ∃ A : W ≃ₗ[ℝ] W,
          A (c k) +ᵥ Metric.closedBall (0 : W) 1 ⊆ A '' L k ∧
          A '' L k ⊆ A (c k) +ᵥ ((Module.finrank ℝ W : ℝ) • Metric.closedBall (0 : W) 1) := by
        intro k hk; have hWk := hW_eq k hk.le
        have hnt_k : Nontrivial (vectorSpan ℝ (knowledgeSetSeq p v (a + k))) := by
          rw [hWk]; exact Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) hW_pos
        obtain ⟨c', A₀, hc'_eq, hA₀_in, hA₀_out⟩ := exists_subspace_john_ellipsoid
          (knowledgeSetSeq_convex p v (a + k)) (knowledgeSetSeq_compact p v (a + k))
          ⟨wStar, hwStar_mem (a + k)⟩ hnt_k
        let eW : vectorSpan ℝ (knowledgeSetSeq p v (a + k)) ≃ₗᵢ[ℝ] W :=
          LinearIsometryEquiv.ofEq _ _ hWk
        let hS_ak : Convex ℝ (knowledgeSetSeq p v (a + k)) ∧
            IsCompact (knowledgeSetSeq p v (a + k)) ∧ (knowledgeSetSeq p v (a + k)).Nonempty :=
          ⟨knowledgeSetSeq_convex p v (a + k), knowledgeSetSeq_compact p v (a + k),
            ⟨wStar, hwStar_mem (a + k)⟩⟩
        let x₀ := hS_ak.2.2.some
        have hx₀_mem : x₀ ∈ knowledgeSetSeq p v (a + k) := hS_ak.2.2.some_mem
        have hx₀_sub : x₀ - wStar ∈ W := by
          have hm : x₀ -ᵥ wStar ∈ vectorSpan ℝ (knowledgeSetSeq p v (a + k)) :=
            vsub_mem_vectorSpan ℝ hx₀_mem (hwStar_mem (a + k))
          rwa [hWk] at hm
        let shift : W := ⟨x₀ - wStar, hx₀_sub⟩
        let A : W ≃ₗ[ℝ] W := eW.symm.toLinearEquiv.trans (A₀.trans eW.toLinearEquiv)
        have hck_eq : c k = shift + eW c' := by
          apply Subtype.ext; simp only [c, hk, shift, Submodule.coe_add]
          change p (a + k) - wStar = x₀ - wStar + (c' : EuclideanSpace ℝ (Fin d))
          rw [hp (a + k), hc'_eq]; abel
        have hLk_eq : L k = shift +ᵥ (eW '' subspaceSet
            (vectorSpan ℝ (knowledgeSetSeq p v (a + k))) x₀ (knowledgeSetSeq p v (a + k))) := by
          ext y; simp only [L, mem_subspaceSet_iff, mem_vadd_set, mem_image, vadd_eq_add]
          refine ⟨fun hy ↦ ?_, ?_⟩
          · have hzW' : ((y - shift : W) : EuclideanSpace ℝ (Fin d)) ∈
                vectorSpan ℝ (knowledgeSetSeq p v (a + k)) := by
              rw [hWk]; exact W.sub_mem y.2 shift.2
            refine ⟨eW ⟨((y - shift : W) : EuclideanSpace ℝ (Fin d)), hzW'⟩,
              ⟨⟨((y - shift : W) : EuclideanSpace ℝ (Fin d)), hzW'⟩, ?_, rfl⟩, ?_⟩
            · change x₀ + ((y - shift : W) : EuclideanSpace ℝ (Fin d)) ∈
                knowledgeSetSeq p v (a + k)
              have heq : x₀ + ((y - shift : W) : EuclideanSpace ℝ (Fin d)) =
                  wStar + (y : EuclideanSpace ℝ (Fin d)) := by
                simp only [shift, Submodule.coe_sub]; abel
              rwa [heq]
            · apply Subtype.ext
              change (shift : EuclideanSpace ℝ (Fin d)) +
                ((y - shift : W) : EuclideanSpace ℝ (Fin d)) = (y : EuclideanSpace ℝ (Fin d))
              rw [Submodule.coe_sub]; abel
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            have heq : wStar + ((shift + eW z : W) : EuclideanSpace ℝ (Fin d)) =
                x₀ + (z : EuclideanSpace ℝ (Fin d)) := by
              change wStar + (x₀ - wStar + (z : EuclideanSpace ℝ (Fin d))) =
                x₀ + (z : EuclideanSpace ℝ (Fin d)); abel
            rwa [heq]
        have hA_apply (w : W) : A w = eW (A₀ (eW.symm w)) := rfl
        have hAck : A (c k) = A shift + eW (A₀ c') := by
          rw [hck_eq, map_add, hA_apply (eW c'), eW.symm_apply_apply]
        have hALk : A '' L k = A shift +ᵥ (eW '' (A₀ '' subspaceSet
            (vectorSpan ℝ (knowledgeSetSeq p v (a + k))) x₀ (knowledgeSetSeq p v (a + k)))) := by
          rw [hLk_eq]; ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
            exact ⟨eW (A₀ z), ⟨A₀ z, ⟨z, hz, rfl⟩, rfl⟩,
              by rw [map_add, hA_apply (eW z), eW.symm_apply_apply]⟩
          · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
            exact ⟨shift + eW z, ⟨eW z, ⟨z, hz, rfl⟩, rfl⟩,
              by rw [map_add, hA_apply (eW z), eW.symm_apply_apply]⟩
        refine ⟨A, ?_, ?_⟩
        · rw [hAck, hALk]; rintro _ ⟨y, hy, rfl⟩
          have hy' : eW.symm y ∈ Metric.closedBall (0 : _) 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy
          obtain ⟨u₀, hu₀_and⟩ := hA₀_in ⟨eW.symm y, hy', rfl⟩
          obtain ⟨hu₀, hAu₀⟩ := hu₀_and
          refine ⟨eW (A₀ u₀), ⟨A₀ u₀, ⟨u₀, hu₀, rfl⟩, rfl⟩, ?_⟩
          have h1 : eW (A₀ u₀) = eW (A₀ c') + y := by
            simpa [vadd_eq_add, map_add, eW.apply_symm_apply] using congrArg eW hAu₀
          change A shift + eW (A₀ u₀) = (A shift + eW (A₀ c')) + y; rw [h1, add_assoc]
        · rw [hAck, hALk]; rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
          obtain ⟨y₀, hy₀_and⟩ := hA₀_out ⟨z, hz, rfl⟩
          obtain ⟨hy₀, hAz⟩ := hy₀_and
          obtain ⟨w₀, hw₀, rfl⟩ := hy₀
          let d_k : ℝ := Module.finrank ℝ ↥(vectorSpan ℝ (knowledgeSetSeq p v (a + k)))
          have hdim_eq : d_k = (Module.finrank ℝ W : ℝ) := by
            dsimp only [d_k]; exact_mod_cast congrArg
              (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ S) hWk
          refine ⟨eW (d_k • w₀), ⟨eW w₀,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀,
            by rw [← hdim_eq, map_smul]⟩, ?_⟩
          have h1 : eW (A₀ c') + eW (d_k • w₀) = eW (A₀ z) := by
            simpa [d_k, vadd_eq_add, map_add] using congrArg eW hAz
          change (A shift + eW (A₀ c')) + eW (d_k • w₀) = A shift + eW (A₀ z)
          rw [add_assoc, h1]
      let g : ℕ → ℝ := fun k ↦ ⟪wStar - p (a + k), v (a + k)⟫_ℝ
      have hstep : ∀ k < m, (g k ≤ 0 ∧ L (k + 1) = L k) ∨
          ∃ u : W, ‖u‖ = 1 ∧ g k ≤ Convex.width (L k) u ∧
            L (k + 1) = L k ∩ {y | 0 ≤ ⟪u, y - c k⟫_ℝ} := by
        intro k hk
        let vk : EuclideanSpace ℝ (Fin d) := v (a + k)
        let vkW : EuclideanSpace ℝ (Fin d) := W.starProjection vk
        have hinner_proj : ∀ y : W, ⟪(⟨vkW, W.starProjection_apply_mem vk⟩ : W), y⟫_ℝ =
            ⟪vk, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun y ↦ by
          have horth : ⟪vk - vkW, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
            Submodule.inner_left_of_mem_orthogonal y.2 (W.sub_starProjection_mem_orthogonal vk)
          change ⟪vkW, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪vk, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ
          rw [inner_sub_left] at horth; linarith
        have hck_coe : ((c k : W) : EuclideanSpace ℝ (Fin d)) = p (a + k) - wStar := by
          simp [c, hk]
        by_cases hvk0 : vkW = 0
        · left; refine ⟨?_, ?_⟩
          · dsimp only [g]
            have h0 : ⟪vk, (c k : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
              rw [← hinner_proj (c k)]; simp [vkW, hvk0]
            rw [hck_coe, inner_sub_right] at h0
            have hcomm1 : ⟪wStar, vk⟫_ℝ = ⟪vk, wStar⟫_ℝ := real_inner_comm _ _
            have hcomm2 : ⟪p (a + k), vk⟫_ℝ = ⟪vk, p (a + k)⟫_ℝ := real_inner_comm _ _
            have hneg : ⟪wStar - p (a + k), vk⟫_ℝ = 0 := by rw [inner_sub_left]; linarith
            linarith
          · ext y; simp only [L, mem_subspaceSet_iff, Nat.add_succ, knowledgeSetSeq_succ,
              mem_inter_iff, mem_halfspaceCut_iff, and_iff_left_iff_imp]; intro _
            have h0 : ⟪vk, ((y - c k : W) : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
              rw [← hinner_proj (y - c k)]; simp [vkW, hvk0]
            have heq : wStar + (y : EuclideanSpace ℝ (Fin d)) - p (a + k) =
                ((y - c k : W) : EuclideanSpace ℝ (Fin d)) := by
              rw [Submodule.coe_sub, hck_coe]; abel
            rw [heq]; change 0 ≤ ⟪((y - c k : W) : EuclideanSpace ℝ (Fin d)), vk⟫_ℝ
            rw [real_inner_comm vk, h0]
        · right
          let uW : W := ‖vkW‖⁻¹ • ⟨vkW, W.starProjection_apply_mem vk⟩
          have hvkW_pos : 0 < ‖vkW‖ := norm_pos_iff.mpr hvk0
          have huW_norm : ‖uW‖ = 1 := by
            dsimp [uW]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvkW_pos.le)]
            change ‖vkW‖⁻¹ * ‖vkW‖ = 1; exact inv_mul_cancel₀ hvkW_pos.ne'
          have hvkW_le_one : ‖vkW‖ ≤ 1 :=
            (W.norm_starProjection_apply_le vk).trans_eq (mem_unitSphere_iff.mp (hv (a + k)).1)
          refine ⟨uW, huW_norm, ?_, ?_⟩
          · have h0_mem : (0 : W) ∈ L k := by
              rw [mem_subspaceSet_iff]; simpa using hwStar_mem (a + k)
            have hck_mem : c k ∈ L k := by
              rw [mem_subspaceSet_iff, hck_coe, add_sub_cancel, hp (a + k)]
              exact johnEllipsoidCenter_mem (knowledgeSetSeq_convex p v (a + k))
                (knowledgeSetSeq_compact p v (a + k)) ⟨wStar, hwStar_mem (a + k)⟩
            have hgk_eq : g k = ‖vkW‖ * ⟪uW, (0 : W) - c k⟫_ℝ := by
              dsimp only [g, uW]
              rw [inner_smul_left, RCLike.conj_to_real, hinner_proj ((0 : W) - c k),
                Submodule.coe_sub, Submodule.coe_zero, zero_sub, hck_coe, neg_sub,
                ← mul_assoc, mul_inv_cancel₀ hvkW_pos.ne', one_mul, real_inner_comm]
            have hinner_nn : 0 ≤ ⟪uW, (0 : W) - c k⟫_ℝ :=
              nonneg_of_mul_nonneg_right (hgk_eq ▸ (hv (a + k)).2) hvkW_pos
            have hle_w : ⟪uW, (0 : W) - c k⟫_ℝ ≤ Convex.width (L k) uW := by
              rw [inner_sub_right]
              exact Convex.inner_sub_inner_le_width (hL_body k hk.le).isBounded h0_mem hck_mem uW
            nlinarith
          · ext y; simp only [L, mem_subspaceSet_iff, Nat.add_succ, knowledgeSetSeq_succ,
              mem_inter_iff, mem_halfspaceCut_iff]; refine and_congr_right fun _ ↦ ?_
            have heq : wStar + (y : EuclideanSpace ℝ (Fin d)) - p (a + k) =
                ((y - c k : W) : EuclideanSpace ℝ (Fin d)) := by
              rw [Submodule.coe_sub, hck_coe]; abel
            rw [heq]; change 0 ≤ ⟪((y - c k : W) : EuclideanSpace ℝ (Fin d)), vk⟫_ℝ ↔ _
            rw [real_inner_comm vk, ← hinner_proj (y - c k)]
            dsimp only [uW, Set.mem_ofPred_eq]; rw [inner_smul_left, RCLike.conj_to_real]
            exact ⟨fun h ↦ mul_nonneg (inv_nonneg.mpr hvkW_pos.le) h,
              fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hvkW_pos)⟩
      have hdyad := dyadic_cutting_plane_regret_in_space hW_pos hL_body hL_anti hL0_sub
        hw_mem hc_john hstep
      rw [hW_dim] at hdyad
      have hd'_pow : (1 : ℝ) ≤ (d' : ℝ) ^ (2 * (d' + 1)) := one_le_pow₀ (by exact_mod_cast hd'.1)
      dsimp only [g] at hdyad; linarith
  have hsum_Icc : ∑ d' ∈ Finset.Icc 1 d, 12002 * (d' : ℝ) ^ (2 * (d' + 1)) ≤
      25000 * (d : ℝ) ^ (2 * (d + 1)) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsplit : Finset.Icc 1 d = insert d (Finset.Ico 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ d' ∈ Finset.Ico 1 d, 12002 * (d' : ℝ) ^ (2 * (d' + 1)) ≤
        12002 * (d : ℝ) ^ (2 * (d + 1)) := by
      have hle_each : ∀ d' ∈ Finset.Ico 1 d,
          12002 * (d' : ℝ) ^ (2 * (d' + 1)) ≤ 12002 * (d : ℝ) ^ (2 * d) := fun d' hd' ↦ by
        simp only [Finset.mem_Ico] at hd'
        calc 12002 * (d' : ℝ) ^ (2 * (d' + 1))
            ≤ 12002 * (d : ℝ) ^ (2 * (d' + 1)) := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd'.2.le) _) (by norm_num)
          _ ≤ 12002 * (d : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hd_ge1 (by omega)) (by norm_num)
      have hpow_rel : (d : ℝ) * (d : ℝ) ^ (2 * d) ≤ (d : ℝ) ^ (2 * (d + 1)) := by
        have hd2_ge : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hd2_ge (by positivity)).trans_eq
          (by rw [← pow_add]; congr 1; omega)
      have hsum_le : ∑ d' ∈ Finset.Ico 1 d, 12002 * (d' : ℝ) ^ (2 * (d' + 1)) ≤
          ((Finset.Ico 1 d).card : ℝ) * (12002 * (d : ℝ) ^ (2 * d)) :=
        (Finset.sum_le_sum hle_each).trans_eq (by simp)
      have hcard_le : ((Finset.Ico 1 d).card : ℝ) * (12002 * (d : ℝ) ^ (2 * d)) ≤
          (d : ℝ) * (12002 * (d : ℝ) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by simp : (Finset.Ico 1 d).card ≤ d)) (by positivity)
      have hmul_le := mul_le_mul_of_nonneg_left hpow_rel (by norm_num : (0 : ℝ) ≤ 12002)
      linarith [show (d : ℝ) * (12002 * (d : ℝ) ^ (2 * d)) =
        12002 * ((d : ℝ) * (d : ℝ) ^ (2 * d)) by ring]
    linarith [pow_nonneg hd_pos.le (2 * (d + 1))]
  have hrange_split : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsum_split, hrange_split, Finset.sum_insert (by simp), hzero_dim, zero_add]
  exact (Finset.sum_le_sum hpos_dim).trans hsum_Icc

end ExpDLogD

/-! ### 2. History-based John ellipsoid rule and contextual recommendation corollary -/

section HistoryRule

/-- Knowledge set reconstructed from a cutting-plane interaction history `hist`. -/
noncomputable def historyKnowledgeSet {d : ℕ}
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  hist.foldl (fun K pair ↦ K ∩ halfspaceCut pair.1 pair.2) (unitBall d)

theorem historyKnowledgeSet_def {d : ℕ}
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    historyKnowledgeSet hist =
      hist.foldl (fun K pair ↦ K ∩ halfspaceCut pair.1 pair.2) (unitBall d) := by rfl

theorem historyKnowledgeSet_nil {d : ℕ} :
    historyKnowledgeSet ([] : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      unitBall d := by
  rw [historyKnowledgeSet_def]; rfl

theorem historyKnowledgeSet_append_singleton {d : ℕ}
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    historyKnowledgeSet (hist ++ [(p, v)]) = historyKnowledgeSet hist ∩ halfspaceCut p v := by
  simp [historyKnowledgeSet_def, List.foldl_append]

/-- For every cutting-plane rule `alg` and adaptive oracle `oracle`, `historyKnowledgeSet` along
the trajectory coincides with `knowledgeSetSeq`. -/
theorem historyKnowledgeSet_cuttingPlaneHistory {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    historyKnowledgeSet (cuttingPlaneHistory alg oracle t) =
      knowledgeSetSeq (cuttingPlaneQuery alg oracle) (cuttingPlaneResponse alg oracle) t := by
  induction t with
  | zero => simp [cuttingPlaneHistory_zero, historyKnowledgeSet_nil, knowledgeSetSeq_zero]
  | succ t ih =>
    rw [cuttingPlaneHistory_succ, historyKnowledgeSet_append_singleton, ih, knowledgeSetSeq_succ,
      ← cuttingPlaneQuery_def alg oracle t, ← cuttingPlaneResponse_def alg oracle t]

/-- Cutting-plane query rule returning the John ellipsoid center of `historyKnowledgeSet hist`. -/
noncomputable def johnEllipsoidRule (d : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  johnEllipsoidCenter (historyKnowledgeSet hist)

theorem johnEllipsoidRule_def (d : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    johnEllipsoidRule d hist = johnEllipsoidCenter (historyKnowledgeSet hist) := by rfl

/-- Convexity, compactness, membership of `wStar`, and containment in `unitBall d` for
`historyKnowledgeSet hist` along a valid cutting-plane history. -/
theorem historyKnowledgeSet_properties {d : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ pair ∈ hist, 0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ) :
    Convex ℝ (historyKnowledgeSet hist) ∧ IsCompact (historyKnowledgeSet hist) ∧
      wStar ∈ historyKnowledgeSet hist ∧ historyKnowledgeSet hist ⊆ unitBall d := by
  induction hist using List.reverseRecOn with
  | nil =>
    rw [historyKnowledgeSet_nil]
    exact ⟨convex_unitBall d, isCompact_unitBall d, hwStar, Subset.rfl⟩
  | append_singleton hist pair ih =>
    obtain ⟨hc, hcp, hw, hsub⟩ := ih fun q hq ↦ hcut q (List.mem_append.mpr (Or.inl hq))
    have hpair : 0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ :=
      hcut pair (List.mem_append.mpr (Or.inr (List.mem_singleton_self pair)))
    rw [historyKnowledgeSet_append_singleton]
    exact ⟨hc.inter (convex_halfspaceCut pair.1 pair.2),
      hcp.inter_right (isClosed_halfspaceCut pair.1 pair.2), ⟨hw, mem_halfspaceCut_iff.mpr hpair⟩,
      inter_subset_left.trans hsub⟩

/-- Whenever `historyKnowledgeSet hist` contains `wStar ∈ unitBall d`, `johnEllipsoidRule d hist`
lies in `unitBall d`. -/
theorem johnEllipsoidRule_mem_unitBall_of_valid {d : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ pair ∈ hist, 0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ) :
    johnEllipsoidRule d hist ∈ unitBall d := by
  obtain ⟨hc, hcp, hw, hsub⟩ := historyKnowledgeSet_properties hwStar hcut
  exact hsub (johnEllipsoidCenter_mem hc hcp ⟨wStar, hw⟩)

/-- Adaptive strong-oracle form of `thm:expdlogd`: running `johnEllipsoidRule d` against any
valid adaptive strong separation oracle incurs cutting-plane regret at most
`25000 * d ^ (2 * (d + 1))` on every horizon `T`. -/
theorem john_ellipsoid_rule_cutting_plane_regret {d : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (horacle : ∀ hist, IsValidStrongOracle wStar (oracle hist)) (T : ℕ) :
    cuttingPlaneRegret wStar (cuttingPlaneQuery (johnEllipsoidRule d) oracle)
      (cuttingPlaneResponse (johnEllipsoidRule d) oracle) T ≤
      25000 * (d : ℝ) ^ (2 * (d + 1)) := by
  have htraj : ∀ t,
      (∀ pair ∈ cuttingPlaneHistory (johnEllipsoidRule d) oracle t,
        0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ) ∧
      cuttingPlaneQuery (johnEllipsoidRule d) oracle t ∈ unitBall d ∧
      cuttingPlaneResponse (johnEllipsoidRule d) oracle t ∈ unitSphere d ∧
      0 ≤ ⟪wStar - cuttingPlaneQuery (johnEllipsoidRule d) oracle t,
        cuttingPlaneResponse (johnEllipsoidRule d) oracle t⟫_ℝ := by
    intro t; induction t with
    | zero =>
      have h0 : ∀ pair ∈ cuttingPlaneHistory (johnEllipsoidRule d) oracle 0,
          0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ := by simp
      have hp0 : cuttingPlaneQuery (johnEllipsoidRule d) oracle 0 ∈ unitBall d := by
        rw [cuttingPlaneQuery_def]; exact johnEllipsoidRule_mem_unitBall_of_valid hwStar h0
      have hv0 := isValidStrongOracle_iff.mp
        (horacle (cuttingPlaneHistory (johnEllipsoidRule d) oracle 0)) _ hp0
      rw [cuttingPlaneResponse_def]
      exact ⟨h0, hp0, hv0.1, hv0.2⟩
    | succ t ih =>
      obtain ⟨ht_cut, ht_p, ht_vs, ht_vi⟩ := ih
      have ht1_cut : ∀ pair ∈ cuttingPlaneHistory (johnEllipsoidRule d) oracle (t + 1),
          0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ := by
        intro pair hmem
        rw [cuttingPlaneHistory_succ, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact ht_cut pair hmem
        · rw [← cuttingPlaneQuery_def (johnEllipsoidRule d) oracle t,
            ← cuttingPlaneResponse_def (johnEllipsoidRule d) oracle t]
          exact ht_vi
      have hp1 : cuttingPlaneQuery (johnEllipsoidRule d) oracle (t + 1) ∈ unitBall d := by
        rw [cuttingPlaneQuery_def]; exact johnEllipsoidRule_mem_unitBall_of_valid hwStar ht1_cut
      have hv1 := isValidStrongOracle_iff.mp
        (horacle (cuttingPlaneHistory (johnEllipsoidRule d) oracle (t + 1))) _ hp1
      rw [cuttingPlaneResponse_def]
      exact ⟨ht1_cut, hp1, hv1.1, hv1.2⟩
  exact john_ellipsoid_cutting_plane_regret hd hwStar
    (fun t ↦ by
      rw [cuttingPlaneQuery_def, johnEllipsoidRule_def, historyKnowledgeSet_cuttingPlaneHistory])
    (fun t ↦ ⟨(htraj t).2.2.1, (htraj t).2.2.2⟩) T

/-- Contextual recommendation with `exp(O(d log d))` regret (`intro.tex:18, 87`, combining
`thm:reduction` with `thm:expdlogd`): running the reduction with `johnEllipsoidRule d` achieves
deterministic contextual recommendation regret at most `50000 * d ^ (2 * (d + 1))`. -/
theorem contextual_rec_john_ellipsoid_regret {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) :
    contextualRecRegret wStar xStar
      (contextualRecOfCuttingPlane (johnEllipsoidRule d) X xStar) T ≤
      50000 * (d : ℝ) ^ (2 * (d + 1)) := by
  have hred := reduction_to_cutting_plane_deterministic hXc hXne hXsub hxStar (johnEllipsoidRule d)
    (ρ := 25000 * (d : ℝ) ^ (2 * (d + 1))) (by positivity)
    (fun T' _ oracle horacle ↦ by
      have h := john_ellipsoid_rule_cutting_plane_regret hd hwStar oracle horacle T'
      have hq : cuttingPlaneQuery (johnEllipsoidRule d) oracle =
          fun k ↦ johnEllipsoidRule d (cuttingPlaneHistory (johnEllipsoidRule d) oracle k) :=
        funext fun k ↦ cuttingPlaneQuery_def _ _ k
      have hr : cuttingPlaneResponse (johnEllipsoidRule d) oracle =
          fun k ↦ oracle (cuttingPlaneHistory (johnEllipsoidRule d) oracle k)
            (johnEllipsoidRule d (cuttingPlaneHistory (johnEllipsoidRule d) oracle k)) :=
        funext fun k ↦ by rw [cuttingPlaneResponse_def, cuttingPlaneQuery_def]
      rwa [hq, hr] at h)
  linarith

end HistoryRule

end Papers.arxiv_2106_04819
