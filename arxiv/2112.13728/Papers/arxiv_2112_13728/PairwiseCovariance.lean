module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.ComponentBounds
public import Papers.arxiv_2112_13728.UnicyclicPairExpectations

/-!
# Pairwise Limiting Covariance of Recentered Wishart Trace Statistics

This module combines the uniform Type 1 and Type 2 walk-pair expectation asymptotics from
`TreePairExpectations` and `UnicyclicPairExpectations`, the higher-excess component bounds from
`ComponentBounds`, and the bipartite walk-pair enumeration theorems from
`PaperLib.Probability.StochasticWishart.WalkCount` via a Bolzano--Weierstrass subsequence
argument on the overlap fractions to establish the exact pairwise limiting covariance `Σ_{i j}` of
recentered truncated Wishart trace statistics.

## Main declarations

- `Papers.arxiv_2112_13728.tendsto_card_treePair_div_pow_of_tendsto_mul`: subsequence-compactness
  lift of Type 1 tree-pair counts under product-only overlap convergence
  `((R₁ ∩ R₂).card / L) * ((C₁ ∩ C₂).card / L) → θ`.
- `Papers.arxiv_2112_13728.tendsto_card_unicyclicPair_div_pow_of_tendsto_mul`:
  subsequence-compactness lift of Type 2 unicyclic-pair counts under product-only overlap
  convergence.
- `Papers.arxiv_2112_13728.tendsto_integral_mul_recenteredWishartTraceStat`: convergence of
  `𝔼[\widetilde{W}_{i, p₁}^{(L)} \widetilde{W}_{j, p₂}^{(L)}]` to `wishartLimCovEntry`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, decomposition of
  `𝔼[Z_{w₁} Z_{w₂}]` into Type 1 tree pairs, Type 2 unicyclic pairs, and `O(L^{2τ - 1})`
  higher-excess terms yielding `Σ_{i j}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Bolzano--Weierstrass Subsequence Lift for Product-Only Overlap Limits -/

section SubsequenceOverlapLift

private lemma tendsto_natFloor_mul_div_atTop {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ ↦ (⌊c * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) atTop (𝓝 c) := by
  have hsub : Tendsto (fun M : ℕ ↦ (⌊c * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) - c) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcm : 0 ≤ c * (M : ℝ) := mul_nonneg hc hMpos.le
    have hle : (⌊c * (M : ℝ)⌋₊ : ℝ) ≤ c * (M : ℝ) := Nat.floor_le hcm
    have hlt : c * (M : ℝ) < (⌊c * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hMpos]
      have h1 : (-(1 / (M : ℝ)) + c) * (M : ℝ) = c * (M : ℝ) - 1 := by
        field_simp [hMpos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hMpos]
      have h2 : (c + 1 / (M : ℝ)) * (M : ℝ) = c * (M : ℝ) + 1 := by field_simp [hMpos.ne']
      linarith
  simpa using hsub.add (tendsto_const_nhds (x := c))

private noncomputable def interpPool (R : ℕ → Finset ℕ) (m : ℕ → ℕ) (c : ℝ) (M : ℕ) :
    Finset ℕ := by
  classical
  exact if M ∈ Set.range m then R M else Finset.range ⌊c * (M : ℝ)⌋₊

private noncomputable def interpPoolSecond (R₂ : ℕ → Finset ℕ) (m : ℕ → ℕ) (c₁ c₂ c₁₂ : ℝ)
    (M : ℕ) : Finset ℕ := by
  classical
  exact if M ∈ Set.range m then R₂ M
    else Finset.range ⌊c₁₂ * (M : ℝ)⌋₊ ∪
      (Finset.range (⌊c₂ * (M : ℝ)⌋₊ - ⌊c₁₂ * (M : ℝ)⌋₊)).image (· + ⌊c₁ * (M : ℝ)⌋₊)

private lemma interpPool_of_mem {R : ℕ → Finset ℕ} {m : ℕ → ℕ} {c : ℝ} {M : ℕ}
    (hM : M ∈ Set.range m) :
    interpPool R m c M = R M := by
  classical
  simp [interpPool, hM]

private lemma interpPoolSecond_of_mem {R₂ : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {c₁ c₂ c₁₂ : ℝ} {M : ℕ} (hM : M ∈ Set.range m) :
    interpPoolSecond R₂ m c₁ c₂ c₁₂ M = R₂ M := by
  classical
  simp [interpPoolSecond, hM]

private lemma card_interpPool_of_notMem {R : ℕ → Finset ℕ} {m : ℕ → ℕ} {c : ℝ} {M : ℕ}
    (hM : M ∉ Set.range m) :
    (interpPool R m c M).card = ⌊c * (M : ℝ)⌋₊ := by
  classical
  simp [interpPool, hM]

private lemma card_interpPoolSecond_of_notMem {R₂ : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {c₁ c₂ c₁₂ : ℝ} (hc₁ : c₁₂ ≤ c₁) (hc₁₂ : c₁₂ ≤ c₂) {M : ℕ} (hM : M ∉ Set.range m) :
    (interpPoolSecond R₂ m c₁ c₂ c₁₂ M).card = ⌊c₂ * (M : ℝ)⌋₊ := by
  classical
  simp only [interpPoolSecond, hM, ↓reduceIte]
  have hle1 : ⌊c₁₂ * (M : ℝ)⌋₊ ≤ ⌊c₁ * (M : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg M))
  have hle : ⌊c₁₂ * (M : ℝ)⌋₊ ≤ ⌊c₂ * (M : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hc₁₂ (Nat.cast_nonneg M))
  rw [Finset.card_union_of_disjoint, Finset.card_range, Finset.card_image_of_injective _
    (add_left_injective _), Finset.card_range]
  · omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    omega

private lemma card_interpPool_inter_of_notMem {R₁ R₂ : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {c₁ c₂ c₁₂ : ℝ} (hc₁₂ : c₁₂ ≤ c₁) {M : ℕ} (hM : M ∉ Set.range m) :
    (interpPool R₁ m c₁ M ∩ interpPoolSecond R₂ m c₁ c₂ c₁₂ M).card = ⌊c₁₂ * (M : ℝ)⌋₊ := by
  classical
  simp only [interpPool, interpPoolSecond, hM, ↓reduceIte]
  have hle : ⌊c₁₂ * (M : ℝ)⌋₊ ≤ ⌊c₁ * (M : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hc₁₂ (Nat.cast_nonneg M))
  have heq : Finset.range ⌊c₁ * (M : ℝ)⌋₊ ∩
      (Finset.range ⌊c₁₂ * (M : ℝ)⌋₊ ∪
        (Finset.range (⌊c₂ * (M : ℝ)⌋₊ - ⌊c₁₂ * (M : ℝ)⌋₊)).image (· + ⌊c₁ * (M : ℝ)⌋₊)) =
      Finset.range ⌊c₁₂ * (M : ℝ)⌋₊ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx1, hx12 | ⟨y, _, rfl⟩⟩
      · exact hx12
      · omega
    · intro hx12
      exact ⟨lt_of_lt_of_le hx12 hle, Or.inl hx12⟩
  rw [heq, Finset.card_range]

private lemma exists_subseq_overlap_limits
    (R₁ R₂ C₁ C₂ : ℕ → Finset ℕ) {μ₁ ν₁ μ₂ ν₂ θ : ℝ}
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC₁ : Tendsto (fun L : ℕ ↦ ((C₁ L).card : ℝ) / L) atTop (𝓝 ν₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hC₂ : Tendsto (fun L : ℕ ↦ ((C₂ L).card : ℝ) / L) atTop (𝓝 ν₂))
    (hProd : Tendsto (fun L : ℕ ↦
      (((R₁ L ∩ R₂ L).card : ℝ) / L) * (((C₁ L ∩ C₂ L).card : ℝ) / L)) atTop (𝓝 θ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (m : ℕ → ℕ) (μ₁₂ ν₁₂ : ℝ),
      StrictMono m ∧ (∃ k : ℕ → ℕ, StrictMono k ∧ m = φ ∘ k) ∧
      0 ≤ μ₁₂ ∧ μ₁₂ ≤ μ₁ ∧ μ₁₂ ≤ μ₂ ∧
      0 ≤ ν₁₂ ∧ ν₁₂ ≤ ν₁ ∧ ν₁₂ ≤ ν₂ ∧
      μ₁₂ * ν₁₂ = θ ∧
      Tendsto (fun n : ℕ ↦ ((R₁ (m n) ∩ R₂ (m n)).card : ℝ) / (m n)) atTop (𝓝 μ₁₂) ∧
      Tendsto (fun n : ℕ ↦ ((C₁ (m n) ∩ C₂ (m n)).card : ℝ) / (m n)) atTop (𝓝 ν₁₂) := by
  have hμ₁_nn : 0 ≤ μ₁ := ge_of_tendsto' hR₁ fun _ ↦ by positivity
  have hν₁_nn : 0 ≤ ν₁ := ge_of_tendsto' hC₁ fun _ ↦ by positivity
  have ev_R₁ := (Metric.tendsto_nhds.mp hR₁ 1 zero_lt_one).and (eventually_ge_atTop 1)
  have ev_C₁ := Metric.tendsto_nhds.mp hC₁ 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ev_R₁.and ev_C₁)
  let Kset : Set (ℝ × ℝ) := Set.Icc 0 (μ₁ + 1) ×ˢ Set.Icc 0 (ν₁ + 1)
  have hK : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  let x : ℕ → ℝ × ℝ := fun n ↦
    (((R₁ (φ (n + N₀)) ∩ R₂ (φ (n + N₀))).card : ℝ) / (φ (n + N₀)),
     ((C₁ (φ (n + N₀)) ∩ C₂ (φ (n + N₀))).card : ℝ) / (φ (n + N₀)))
  have hx_mem : ∀ n : ℕ, x n ∈ Kset := fun n ↦ by
    have hφ_ge : N₀ ≤ φ (n + N₀) := le_trans (Nat.le_add_left N₀ n) (hφ.id_le _)
    obtain ⟨⟨hR₁_bd, hL1⟩, hC₁_bd⟩ := hN₀ (φ (n + N₀)) hφ_ge
    have hLpos : (0 : ℝ) < (φ (n + N₀) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, abs_lt] at hR₁_bd hC₁_bd
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · calc
        ((R₁ (φ (n + N₀)) ∩ R₂ (φ (n + N₀))).card : ℝ) / (φ (n + N₀))
            ≤ ((R₁ (φ (n + N₀))).card : ℝ) / (φ (n + N₀)) :=
              div_le_div_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hLpos.le
        _ ≤ μ₁ + 1 := by linarith
    · calc
        ((C₁ (φ (n + N₀)) ∩ C₂ (φ (n + N₀))).card : ℝ) / (φ (n + N₀))
            ≤ ((C₁ (φ (n + N₀))).card : ℝ) / (φ (n + N₀)) :=
              div_le_div_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hLpos.le
        _ ≤ ν₁ + 1 := by linarith
  obtain ⟨⟨μ₁₂, ν₁₂⟩, hmem_lim, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hx_mem
  let k : ℕ → ℕ := fun n ↦ ψ n + N₀
  have hk_mono : StrictMono k := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
  let m : ℕ → ℕ := φ ∘ k
  have hm_mono : StrictMono m := hφ.comp hk_mono
  have hm_tendsto : Tendsto m atTop atTop := hm_mono.tendsto_atTop
  have hR₁₂_lim : Tendsto (fun n : ℕ ↦ ((R₁ (m n) ∩ R₂ (m n)).card : ℝ) / (m n)) atTop (𝓝 μ₁₂) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hC₁₂_lim : Tendsto (fun n : ℕ ↦ ((C₁ (m n) ∩ C₂ (m n)).card : ℝ) / (m n)) atTop (𝓝 ν₁₂) :=
    (continuous_snd.tendsto _).comp hψ_lim
  have hμ₁₂_nn : 0 ≤ μ₁₂ := hmem_lim.1.1
  have hν₁₂_nn : 0 ≤ ν₁₂ := hmem_lim.2.1
  have hμ₁₂_le1 : μ₁₂ ≤ μ₁ := le_of_tendsto_of_tendsto' hR₁₂_lim (hR₁.comp hm_tendsto) fun n ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)
  have hμ₁₂_le2 : μ₁₂ ≤ μ₂ := le_of_tendsto_of_tendsto' hR₁₂_lim (hR₂.comp hm_tendsto) fun n ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (Nat.cast_nonneg _)
  have hν₁₂_le1 : ν₁₂ ≤ ν₁ := le_of_tendsto_of_tendsto' hC₁₂_lim (hC₁.comp hm_tendsto) fun n ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)
  have hν₁₂_le2 : ν₁₂ ≤ ν₂ := le_of_tendsto_of_tendsto' hC₁₂_lim (hC₂.comp hm_tendsto) fun n ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (Nat.cast_nonneg _)
  have hprod_eq : μ₁₂ * ν₁₂ = θ :=
    tendsto_nhds_unique (hR₁₂_lim.mul hC₁₂_lim) (hProd.comp hm_tendsto)
  exact ⟨m, μ₁₂, ν₁₂, hm_mono, ⟨k, hk_mono, rfl⟩,
    hμ₁₂_nn, hμ₁₂_le1, hμ₁₂_le2, hν₁₂_nn, hν₁₂_le1, hν₁₂_le2, hprod_eq, hR₁₂_lim, hC₁₂_lim⟩

private lemma tendsto_interpPool_card_div
    (R₁ R₂ : ℕ → Finset ℕ) (m : ℕ → ℕ) (hm : StrictMono m)
    {μ₁ μ₂ μ₁₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₁₂ : 0 ≤ μ₁₂)
    (h12_1 : μ₁₂ ≤ μ₁) (h12_2 : μ₁₂ ≤ μ₂)
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hR₁₂ : Tendsto (fun n : ℕ ↦ ((R₁ (m n) ∩ R₂ (m n)).card : ℝ) / (m n)) atTop (𝓝 μ₁₂)) :
    Tendsto (fun M : ℕ ↦ ((interpPool R₁ m μ₁ M).card : ℝ) / M) atTop (𝓝 μ₁) ∧
    Tendsto (fun M : ℕ ↦ ((interpPoolSecond R₂ m μ₁ μ₂ μ₁₂ M).card : ℝ) / M) atTop (𝓝 μ₂) ∧
    Tendsto (fun M : ℕ ↦
      ((interpPool R₁ m μ₁ M ∩ interpPoolSecond R₂ m μ₁ μ₂ μ₁₂ M).card : ℝ) / M) atTop (𝓝 μ₁₂) := by
  classical
  have hfl1 := tendsto_natFloor_mul_div_atTop hμ₁
  have hfl2 := tendsto_natFloor_mul_div_atTop hμ₂
  have hfl12 := tendsto_natFloor_mul_div_atTop hμ₁₂
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds] at hR₁ hfl1 ⊢
    intro δ hδ
    filter_upwards [hR₁ δ hδ, hfl1 δ hδ] with M hM1 hM2
    by_cases hmem : M ∈ Set.range m
    · simpa [interpPool, hmem] using hM1
    · simpa [card_interpPool_of_notMem hmem] using hM2
  · rw [Metric.tendsto_nhds] at hR₂ hfl2 ⊢
    intro δ hδ
    filter_upwards [hR₂ δ hδ, hfl2 δ hδ] with M hM1 hM2
    by_cases hmem : M ∈ Set.range m
    · simpa [interpPoolSecond, hmem] using hM1
    · simpa [card_interpPoolSecond_of_notMem h12_1 h12_2 hmem] using hM2
  · rw [Metric.tendsto_nhds] at hR₁₂ hfl12 ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hR₁₂ δ hδ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hfl12 δ hδ)
    refine eventually_atTop.mpr ⟨max (m N₁) N₂, fun M hM ↦ ?_⟩
    by_cases hmem : M ∈ Set.range m
    · rcases hmem with ⟨n, rfl⟩
      have hn1 : N₁ ≤ n := by
        by_contra hlt; push Not at hlt
        have := hm hlt
        omega
      simpa [interpPool, interpPoolSecond] using hN₁ n hn1
    · rw [card_interpPool_inter_of_notMem h12_1 hmem]
      exact hN₂ M ((le_max_right _ _).trans hM)

/-- **Type 1 tree-pair count under product-only overlap convergence**: if row/column pool aspect
ratios converge to `(μ₁, ν₁)` and `(μ₂, ν₂)` and `((R₁ ∩ R₂).card / L) * ((C₁ ∩ C₂).card / L) → θ`,
then the normalized count of Type 1 tree pairs converges to
`p₁ * p₂ * θ * W_{p₁, 1}(μ₁, ν₁) * W_{p₂, 1}(μ₂, ν₂)`. -/
theorem tendsto_card_treePair_div_pow_of_tendsto_mul
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (R₁ R₂ C₁ C₂ : ℕ → Finset ℕ)
    [DecidablePred fun w :
      BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂ ↦ IsTreePair w.1 w.2]
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ}
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC₁ : Tendsto (fun L : ℕ ↦ ((C₁ L).card : ℝ) / L) atTop (𝓝 ν₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hC₂ : Tendsto (fun L : ℕ ↦ ((C₂ L).card : ℝ) / L) atTop (𝓝 ν₂))
    (hProd : Tendsto (fun L : ℕ ↦
      (((R₁ L ∩ R₂ L).card : ℝ) / L) * (((C₁ L ∩ C₂ L).card : ℝ) / L)) atTop (𝓝 θ)) :
    Tendsto (fun L : ℕ ↦
      (((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂))
      atTop
      (𝓝 ((p₁ : ℝ) * p₂ * θ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂)) := by
  have hμ₁_nn : 0 ≤ μ₁ := ge_of_tendsto' hR₁ fun _ ↦ by positivity
  have hν₁_nn : 0 ≤ ν₁ := ge_of_tendsto' hC₁ fun _ ↦ by positivity
  have hμ₂_nn : 0 ≤ μ₂ := ge_of_tendsto' hR₂ fun _ ↦ by positivity
  have hν₂_nn : 0 ≤ ν₂ := ge_of_tendsto' hC₂ fun _ ↦ by positivity
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ_mono, hφψ_mono⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨m, μ₁₂, ν₁₂, hm_mono, ⟨k, hk_mono, hm_eq⟩, hμ₁₂_nn, hμ₁₂_1, hμ₁₂_2,
    hν₁₂_nn, hν₁₂_1, hν₁₂_2, hprod_eq, hR₁₂_lim, hC₁₂_lim⟩ :=
    exists_subseq_overlap_limits R₁ R₂ C₁ C₂ hR₁ hC₁ hR₂ hC₂ hProd hφψ_mono
  obtain ⟨hR₁', hR₂', hR₁₂'⟩ := tendsto_interpPool_card_div R₁ R₂ m hm_mono
    hμ₁_nn hμ₂_nn hμ₁₂_nn hμ₁₂_1 hμ₁₂_2 hR₁ hR₂ hR₁₂_lim
  obtain ⟨hC₁', hC₂', hC₁₂'⟩ := tendsto_interpPool_card_div C₁ C₂ m hm_mono
    hν₁_nn hν₂_nn hν₁₂_nn hν₁₂_1 hν₁₂_2 hC₁ hC₂ hC₁₂_lim
  have hfull := tendsto_card_treePair_div_pow hp₁ hp₂
    (interpPool R₁ m μ₁) (interpPoolSecond R₂ m μ₁ μ₂ μ₁₂)
    (interpPool C₁ m ν₁) (interpPoolSecond C₂ m ν₁ ν₂ ν₁₂)
    hR₁' hC₁' hR₂' hC₂' hR₁₂' hC₁₂'
  have hsub := hfull.comp hm_mono.tendsto_atTop
  have heq_sub :
      ((fun M : ℕ ↦
        (((walksOn (interpPool R₁ m μ₁ M) (interpPool C₁ m ν₁ M) p₁ ×ˢ
            walksOn (interpPoolSecond R₂ m μ₁ μ₂ μ₁₂ M)
              (interpPoolSecond C₂ m ν₁ ν₂ ν₁₂ M) p₂).filter fun w ↦
            IsTreePair w.1 w.2).card : ℝ) / (M : ℝ) ^ (p₁ + p₂)) ∘ m) =
      fun n : ℕ ↦
        (((walksOn (R₁ (φ (ψ (k n)))) (C₁ (φ (ψ (k n)))) p₁ ×ˢ
            walksOn (R₂ (φ (ψ (k n)))) (C₂ (φ (ψ (k n)))) p₂).filter fun w ↦
          IsTreePair w.1 w.2).card : ℝ) / (φ (ψ (k n)) : ℝ) ^ (p₁ + p₂) := by
    ext n
    have hmem : m n ∈ Set.range m := Set.mem_range_self n
    have hmn : m n = φ (ψ (k n)) := congrFun hm_eq n
    dsimp only [Function.comp_apply]
    rw [interpPool_of_mem hmem, interpPool_of_mem hmem,
      interpPoolSecond_of_mem hmem, interpPoolSecond_of_mem hmem, hmn]
  rw [heq_sub] at hsub
  have hlim_eq :
      (p₁ : ℝ) * p₂ * μ₁₂ * ν₁₂ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂ =
      (p₁ : ℝ) * p₂ * θ *
        narayanaWalkWeight p₁ 1 μ₁ ν₁ * narayanaWalkWeight p₂ 1 μ₂ ν₂ := by
    rw [← hprod_eq]; ring
  rw [hlim_eq] at hsub
  exact ⟨ψ ∘ k, hsub⟩

/-- **Type 2 unicyclic-pair count under product-only overlap convergence**: for each
`2 ≤ r ≤ min p₁ p₂`, under product-only overlap convergence
`((R₁ ∩ R₂).card / L) * ((C₁ ∩ C₂).card / L) → θ`, the normalized count of Type 2 unicyclic
pairs converges to `(2 * p₁ * p₂ / r) * θ ^ r * W_{p₁, r}(μ₁, ν₁) * W_{p₂, r}(μ₂, ν₂)`. -/
theorem tendsto_card_unicyclicPair_div_pow_of_tendsto_mul
    {p₁ p₂ r : ℕ} (hr2 : 2 ≤ r) (hrp1 : r ≤ p₁) (hrp2 : r ≤ p₂)
    (R₁ R₂ C₁ C₂ : ℕ → Finset ℕ)
    [DecidablePred fun w :
      BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂ ↦ IsUnicyclicPairAt w.1 w.2 r]
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ}
    (hR₁ : Tendsto (fun L : ℕ ↦ ((R₁ L).card : ℝ) / L) atTop (𝓝 μ₁))
    (hC₁ : Tendsto (fun L : ℕ ↦ ((C₁ L).card : ℝ) / L) atTop (𝓝 ν₁))
    (hR₂ : Tendsto (fun L : ℕ ↦ ((R₂ L).card : ℝ) / L) atTop (𝓝 μ₂))
    (hC₂ : Tendsto (fun L : ℕ ↦ ((C₂ L).card : ℝ) / L) atTop (𝓝 ν₂))
    (hProd : Tendsto (fun L : ℕ ↦
      (((R₁ L ∩ R₂ L).card : ℝ) / L) * (((C₁ L ∩ C₂ L).card : ℝ) / L)) atTop (𝓝 θ)) :
    Tendsto (fun L : ℕ ↦
      (((walksOn (R₁ L) (C₁ L) p₁ ×ˢ walksOn (R₂ L) (C₂ L) p₂).filter fun w ↦
        IsUnicyclicPairAt w.1 w.2 r).card : ℝ) / (L : ℝ) ^ (p₁ + p₂))
      atTop
      (𝓝 ((2 * (p₁ : ℝ) * p₂ / r) * θ ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂)) := by
  have hμ₁_nn : 0 ≤ μ₁ := ge_of_tendsto' hR₁ fun _ ↦ by positivity
  have hν₁_nn : 0 ≤ ν₁ := ge_of_tendsto' hC₁ fun _ ↦ by positivity
  have hμ₂_nn : 0 ≤ μ₂ := ge_of_tendsto' hR₂ fun _ ↦ by positivity
  have hν₂_nn : 0 ≤ ν₂ := ge_of_tendsto' hC₂ fun _ ↦ by positivity
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ_mono, hφψ_mono⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨m, μ₁₂, ν₁₂, hm_mono, ⟨k, hk_mono, hm_eq⟩, hμ₁₂_nn, hμ₁₂_1, hμ₁₂_2,
    hν₁₂_nn, hν₁₂_1, hν₁₂_2, hprod_eq, hR₁₂_lim, hC₁₂_lim⟩ :=
    exists_subseq_overlap_limits R₁ R₂ C₁ C₂ hR₁ hC₁ hR₂ hC₂ hProd hφψ_mono
  obtain ⟨hR₁', hR₂', hR₁₂'⟩ := tendsto_interpPool_card_div R₁ R₂ m hm_mono
    hμ₁_nn hμ₂_nn hμ₁₂_nn hμ₁₂_1 hμ₁₂_2 hR₁ hR₂ hR₁₂_lim
  obtain ⟨hC₁', hC₂', hC₁₂'⟩ := tendsto_interpPool_card_div C₁ C₂ m hm_mono
    hν₁_nn hν₂_nn hν₁₂_nn hν₁₂_1 hν₁₂_2 hC₁ hC₂ hC₁₂_lim
  have hfull := tendsto_card_unicyclicPair_div_pow hr2 hrp1 hrp2
    (interpPool R₁ m μ₁) (interpPoolSecond R₂ m μ₁ μ₂ μ₁₂)
    (interpPool C₁ m ν₁) (interpPoolSecond C₂ m ν₁ ν₂ ν₁₂)
    hR₁' hC₁' hR₂' hC₂' hR₁₂' hC₁₂'
  have hsub := hfull.comp hm_mono.tendsto_atTop
  have heq_sub :
      ((fun M : ℕ ↦
        (((walksOn (interpPool R₁ m μ₁ M) (interpPool C₁ m ν₁ M) p₁ ×ˢ
            walksOn (interpPoolSecond R₂ m μ₁ μ₂ μ₁₂ M)
              (interpPoolSecond C₂ m ν₁ ν₂ ν₁₂ M) p₂).filter fun w ↦
            IsUnicyclicPairAt w.1 w.2 r).card : ℝ) / (M : ℝ) ^ (p₁ + p₂)) ∘ m) =
      fun n : ℕ ↦
        (((walksOn (R₁ (φ (ψ (k n)))) (C₁ (φ (ψ (k n)))) p₁ ×ˢ
            walksOn (R₂ (φ (ψ (k n)))) (C₂ (φ (ψ (k n)))) p₂).filter fun w ↦
          IsUnicyclicPairAt w.1 w.2 r).card : ℝ) / (φ (ψ (k n)) : ℝ) ^ (p₁ + p₂) := by
    ext n
    have hmem : m n ∈ Set.range m := Set.mem_range_self n
    have hmn : m n = φ (ψ (k n)) := congrFun hm_eq n
    dsimp only [Function.comp_apply]
    rw [interpPool_of_mem hmem, interpPool_of_mem hmem,
      interpPoolSecond_of_mem hmem, interpPoolSecond_of_mem hmem, hmn]
  rw [heq_sub] at hsub
  have hlim_eq :
      (2 * (p₁ : ℝ) * p₂ / r) * (μ₁₂ * ν₁₂) ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂ =
      (2 * (p₁ : ℝ) * p₂ / r) * θ ^ r *
        narayanaWalkWeight p₁ r μ₁ ν₁ * narayanaWalkWeight p₂ r μ₂ ν₂ := by
    rw [← hprod_eq]
  rw [hlim_eq] at hsub
  exact ⟨ψ ∘ k, hsub⟩

end SubsequenceOverlapLift

/-! ### Higher-Excess Walk-Pair Vanishing and Pairwise Limiting Covariance -/

section PairwiseCovarianceLimit

private lemma walksOn_mono {R₁ R₂ C₁ C₂ : Finset ℕ} (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (p : ℕ) :
    walksOn R₁ C₁ p ⊆ walksOn R₂ C₂ p := by
  intro w hw
  rw [mem_walksOn] at hw ⊢
  exact ⟨hw.1.trans hR, hw.2.trans hC⟩

private lemma tendsto_higherExcessPair_sum_zero {k p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {μ ν : Fin k → ℝ}
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (i j : Fin k)
    [DecidablePred fun w : BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂ ↦
      ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2] :
    Tendsto (fun L : ℕ ↦
      (L : ℝ)⁻¹ ^ (p₁ + p₂) *
        ∑ w ∈ (walksOn (rowPool (ρ i L)) (colPool (γ i L)) p₁ ×ˢ
          walksOn (rowPool (ρ j L)) (colPool (γ j L)) p₂).filter (fun w ↦
            ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2),
          |∫ ω,
              centeredWalkMonomial P
                (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w.1 ω *
              centeredWalkMonomial P
                (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w.2 ω ∂P|)
      atTop (𝓝 0) := by
  classical
  have hε : 0 < ε := (hZ_mom i).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  have hτ_half : τ < 1 / 2 := truncTau_lt_half hε
  obtain ⟨BRi, hBRi⟩ := exists_nat_le_mul_of_tendsto_div (hm i)
  obtain ⟨BRj, hBRj⟩ := exists_nat_le_mul_of_tendsto_div (hm j)
  obtain ⟨BCi, hBCi⟩ := exists_nat_le_mul_of_tendsto_div (hn i)
  obtain ⟨BCj, hBCj⟩ := exists_nat_le_mul_of_tendsto_div (hn j)
  let Bpool : ℝ := max BRi 0 + max BRj 0 + max BCi 0 + max BCj 0 + 1
  have hBpool_nn : 0 ≤ Bpool := by dsimp [Bpool]; positivity
  let q2 : Fin 2 → ℕ := Fin.cases p₁ (fun _ ↦ p₂)
  let idx2 : Fin 2 → Fin k := Fin.cases i (fun _ ↦ j)
  have hq2_0 : q2 0 = p₁ := rfl
  have hq2_1 : q2 1 = p₂ := rfl
  have hidx2_0 : idx2 0 = i := rfl
  have hidx2_1 : idx2 1 = j := rfl
  have hq2_pos : ∀ s : Fin 2, 0 < q2 s := fun s ↦ by
    fin_cases s
    · change 0 < p₁; omega
    · change 0 < p₂; omega
  obtain ⟨KC, hKC_nn, hKC_bd⟩ := scaled_component_expectation_le hZ_ind hZ_mom idx2 hq2_pos
    (C := (Finset.univ : Finset (Fin 2))) (by simp)
  let Ctot : ℝ := ((p₁ + p₂ : ℕ) : ℝ) * KC *
    (Bpool + 1) ^ (p₁ + p₂) * ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂))
  have hexp_pos : 0 < 1 - 2 * τ := by linarith
  have hlim0 : Tendsto (fun L : ℕ ↦ Ctot * (L : ℝ) ^ (2 * τ - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-(1 - 2 * τ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    have heq_exp : -(1 - 2 * τ) = 2 * τ - 1 := by ring
    rw [heq_exp] at hrpow
    simpa only [mul_zero] using hrpow.const_mul Ctot
  refine squeeze_zero' (Eventually.of_forall fun L ↦ by positivity) ?_ hlim0
  filter_upwards [hBRi, hBRj, hBCi, hBCj, eventually_ge_atTop 1] with L hbi hbj hci hcj hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  let A : Fin k → ℕ → ℕ → Ω → 𝔽 := fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ
  have hA_ind : IsJointDysonEntryArray A P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hA_bd : ∀ idx a b ω, ‖A idx a b ω‖ ≤ 2 * (L : ℝ) ^ τ :=
    fun idx a b ω ↦ (hZ_mom idx).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
  have hA_zero : ∀ idx a b, ∫ ω, A idx a b ω ∂P = 0 :=
    fun idx a b ↦ integral_recenteredTruncArray_eq_zero (P := P) (hZ_mom idx).2.2.1 (L : ℝ) τ a b
  let Rpool := rowPool (ρ i L) ∪ rowPool (ρ j L)
  let Cpool := colPool (γ i L) ∪ colPool (γ j L)
  have hpool_card : (Rpool.card + Cpool.card : ℝ) ≤ Bpool * (L : ℝ) := by
    have h1 : Rpool.card ≤ (rowPool (ρ i L)).card + (rowPool (ρ j L)).card :=
      Finset.card_union_le _ _
    have h2 : Cpool.card ≤ (colPool (γ i L)).card + (colPool (γ j L)).card :=
      Finset.card_union_le _ _
    rw [card_rowPool, card_rowPool] at h1
    rw [card_colPool, card_colPool] at h2
    have h1r : (Rpool.card : ℝ) ≤ (m i L : ℝ) + (m j L : ℝ) := by exact_mod_cast h1
    have h2r : (Cpool.card : ℝ) ≤ (n i L : ℝ) + (n j L : ℝ) := by exact_mod_cast h2
    have hm1 : BRi * (L : ℝ) ≤ max BRi 0 * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le
    have hm2 : BRj * (L : ℝ) ≤ max BRj 0 * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le
    have hn1 : BCi * (L : ℝ) ≤ max BCi 0 * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le
    have hn2 : BCj * (L : ℝ) ≤ max BCj 0 * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le
    dsimp [Bpool]
    linarith
  let S_bad := (walksOn (rowPool (ρ i L)) (colPool (γ i L)) p₁ ×ˢ
    walksOn (rowPool (ρ j L)) (colPool (γ j L)) p₂).filter fun w ↦
      ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2
  have hterm_le (w : BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂) (hw : w ∈ S_bad) :
      (L : ℝ)⁻¹ ^ (p₁ + p₂) *
        |∫ ω, centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω ∂P| ≤
      ∑ V ∈ Finset.range (p₁ + p₂),
        if (w.1.vertexFinset ∪ w.2.vertexFinset).card = V then
          KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))
        else 0 := by
    let wf : ∀ s : Fin 2, BipartiteClosedWalk ℕ ℕ (q2 s) := Fin.cases w.1 (fun _ ↦ w.2)
    have hwf0 : wf 0 = w.1 := rfl
    have hwf1 : wf 1 = w.2 := rfl
    have hprod2 : (fun ω ↦ ∏ s : Fin 2, centeredWalkMonomial P (A (idx2 s)) (wf s) ω) =
        fun ω ↦ centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω := by
      ext ω
      rw [Fin.prod_univ_two]
      rfl
    by_cases hdisj : Disjoint w.1.edgeFinset w.2.edgeFinset
    · -- Disjoint edge supports factor into `𝔼[Z_{w₁}] * 𝔼[Z_{w₂}] = 0`
      have hint0 :
          ∫ ω, centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω ∂P = 0 := by
        have hrel01 : ¬ edgeSharingRel wf 0 1 := by
          intro hrel
          rw [edgeSharingRel_def, hwf0, hwf1] at hrel
          exact hrel hdisj
        have hcomp0 : edgeSharingComponent wf Finset.univ 0 = {0} := by
          ext x; simp only [mem_edgeSharingComponent, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          refine ⟨fun hr ↦ ?_, fun hx ↦ hx ▸ Relation.ReflTransGen.refl⟩
          induction hr with
          | refl => rfl
          | @tail b c _ hbc ih =>
            subst ih
            fin_cases c
            · rfl
            · exact absurd hbc hrel01
        have hcomp1 : edgeSharingComponent wf Finset.univ 1 = {1} := by
          ext x; simp only [mem_edgeSharingComponent, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          refine ⟨fun hr ↦ ?_, fun hx ↦ hx ▸ Relation.ReflTransGen.refl⟩
          induction hr with
          | refl => rfl
          | @tail b c _ hbc ih =>
            subst ih
            fin_cases c
            · exact absurd (edgeSharingRel_symm wf hbc) hrel01
            · rfl
        have hcomp_eq : componentSet wf = {{0}, {1}} := by
          ext C; simp only [mem_componentSet, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨s, rfl⟩
            fin_cases s
            · exact Or.inl hcomp0
            · exact Or.inr hcomp1
          · rintro (rfl | rfl)
            · exact ⟨0, hcomp0⟩
            · exact ⟨1, hcomp1⟩
        rw [← hprod2, integral_prod_centeredWalkMonomial_eq_prod_componentSet hA_ind idx2 wf,
          hcomp_eq, Finset.prod_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
        simp only [Finset.prod_singleton]
        rw [integral_centeredWalkMonomial_eq_zero (hA_ind.2.1 _) (hA_bd _) (wf 0), zero_mul]
      rw [hint0, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · by_cases huniq : ∃ e ∈ unionEdgeFinset wf Finset.univ, totalEdgeMult wf Finset.univ e = 1
      · rcases huniq with ⟨e₀, _, he₀⟩
        have hint0 :
            ∫ ω, centeredWalkMonomial P (A i) w.1 ω *
              centeredWalkMonomial P (A j) w.2 ω ∂P = 0 := by
          rw [← hprod2]
          exact integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge hA_ind (by positivity)
            hA_bd hA_zero idx2 wf he₀
        rw [hint0, abs_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · push Not at huniq
        have hmult2 : ∀ e ∈ unionEdgeFinset wf Finset.univ, 2 ≤ totalEdgeMult wf Finset.univ e := by
          intro e he
          have hpos : 0 < totalEdgeMult wf Finset.univ e :=
            (mem_unionEdgeFinset_iff_pos wf Finset.univ e).mp he
          have hne1 := huniq e he
          omega
        have huniv_pair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
          ext z; fin_cases z <;> simp
        have hconn : IsEdgeConnectedFamily wf Finset.univ := by
          rw [huniv_pair]
          refine (isEdgeConnectedFamily_pair_iff wf (by decide : (0 : Fin 2) ≠ 1)).mpr ?_
          rw [edgeSharingRel_def, hwf0, hwf1]
          exact hdisj
        have hunionV : unionVertexFinset wf Finset.univ = w.1.vertexFinset ∪ w.2.vertexFinset := by
          ext v; simp only [unionVertexFinset_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_union]
          constructor
          · rintro ⟨s, hs⟩; fin_cases s
            · exact Or.inl hs
            · exact Or.inr hs
          · rintro (h1 | h2)
            · exact ⟨0, h1⟩
            · exact ⟨1, h2⟩
        have hQ_eq : (∑ s ∈ (Finset.univ : Finset (Fin 2)), q2 s) = p₁ + p₂ := by
          rw [Fin.sum_univ_two, hq2_0, hq2_1]
        have hV_le : (w.1.vertexFinset ∪ w.2.vertexFinset).card ≤ p₁ + p₂ := by
          have hle := hconn.card_unionVertexFinset_le (by simp) (fun s _ ↦ hq2_pos s) hmult2
          rwa [hunionV, hQ_eq] at hle
        have hV_ne : (w.1.vertexFinset ∪ w.2.vertexFinset).card ≠ p₁ + p₂ := by
          intro heq
          have hcls := IsEdgeConnectedFamily.tree_or_unicyclic_of_card_pair
            (w := wf) (by decide : (0 : Fin 2) ≠ 1)
            (hq2_pos 0) (hq2_pos 1) (huniv_pair ▸ hconn)
            (huniv_pair ▸ hmult2)
            (by
              have hpairV : unionVertexFinset wf {0, 1} = w.1.vertexFinset ∪ w.2.vertexFinset := by
                rw [← huniv_pair, hunionV]
              rw [hpairV, heq, hq2_0, hq2_1])
          have hnot := (Finset.mem_filter.mp hw).2
          rw [hwf0, hwf1] at hcls
          exact hcls.elim hnot.1 hnot.2
        have hV_lt : (w.1.vertexFinset ∪ w.2.vertexFinset).card < p₁ + p₂ :=
          lt_of_le_of_ne hV_le hV_ne
        let V := (w.1.vertexFinset ∪ w.2.vertexFinset).card
        have hbd := hKC_bd wf hconn hL
        have hV_eq : (unionVertexFinset wf Finset.univ).card = V := congrArg Finset.card hunionV
        have hD_ge1 : (1 : ℝ) ≤
            (((∑ s ∈ (Finset.univ : Finset (Fin 2)), (q2 s : ℤ)) - (V : ℤ) : ℤ) : ℝ) := by
          have hcast : ((∑ s ∈ (Finset.univ : Finset (Fin 2)), (q2 s : ℤ)) - (V : ℤ)) =
              ((p₁ + p₂ : ℤ) - (V : ℤ)) := by
            rw [Fin.sum_univ_two, hq2_0, hq2_1]
          rw [hcast]
          exact_mod_cast (show 1 ≤ (p₁ + p₂ : ℤ) - (V : ℤ) by omega)
        have hexp_le : (2 * τ - 1) *
            (((∑ s ∈ (Finset.univ : Finset (Fin 2)), (q2 s : ℤ)) -
              (unionVertexFinset wf Finset.univ).card : ℤ) : ℝ) -
            ((unionVertexFinset wf Finset.univ).card : ℝ) ≤ 2 * τ - 1 - (V : ℝ) := by
          rw [hV_eq]
          nlinarith
        have hpow_le : (L : ℝ) ^ ((2 * τ - 1) *
            (((∑ s ∈ (Finset.univ : Finset (Fin 2)), (q2 s : ℤ)) -
              (unionVertexFinset wf Finset.univ).card : ℤ) : ℝ) -
            ((unionVertexFinset wf Finset.univ).card : ℝ)) ≤
            (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
        rw [hQ_eq] at hbd
        rw [Finset.sum_eq_single V]
        · simp only [V, ↓reduceIte]
          calc
            (L : ℝ)⁻¹ ^ (p₁ + p₂) *
                |∫ ω, centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω ∂P|
                = (L : ℝ)⁻¹ ^ (p₁ + p₂) *
                    |∫ ω, (∏ s : Fin 2, centeredWalkMonomial P (A (idx2 s)) (wf s) ω) ∂P| := by
                  simp_rw [hprod2]
            _ ≤ KC * (L : ℝ) ^ ((2 * τ - 1) *
                  (((∑ s ∈ (Finset.univ : Finset (Fin 2)), (q2 s : ℤ)) -
                    (unionVertexFinset wf Finset.univ).card : ℤ) : ℝ) -
                  ((unionVertexFinset wf Finset.univ).card : ℝ)) := hbd
            _ ≤ KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow_le hKC_nn
        · intro V' _ hne; simp [V, hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hV_lt) hnot
  -- Sum over `w ∈ S_bad` and swap the finite sum over `V ∈ Finset.range (p₁ + p₂)`
  calc
    (L : ℝ)⁻¹ ^ (p₁ + p₂) *
        ∑ w ∈ S_bad,
          |∫ ω, centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω ∂P|
        = ∑ w ∈ S_bad, (L : ℝ)⁻¹ ^ (p₁ + p₂) *
            |∫ ω, centeredWalkMonomial P (A i) w.1 ω * centeredWalkMonomial P (A j) w.2 ω ∂P| := by
          rw [Finset.mul_sum]
    _ ≤ ∑ w ∈ S_bad, ∑ V ∈ Finset.range (p₁ + p₂),
          if (w.1.vertexFinset ∪ w.2.vertexFinset).card = V then
            KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))
          else 0 := Finset.sum_le_sum fun w hw ↦ hterm_le w hw
    _ = ∑ V ∈ Finset.range (p₁ + p₂),
          ((S_bad.filter fun w ↦ (w.1.vertexFinset ∪ w.2.vertexFinset).card = V).card : ℝ) *
            (KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          simp [Finset.sum_ite]
    _ ≤ ∑ V ∈ Finset.range (p₁ + p₂),
          (KC * (Bpool + 1) ^ (p₁ + p₂) *
            ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂))) * (L : ℝ) ^ (2 * τ - 1) := by
          refine Finset.sum_le_sum fun V hV ↦ ?_
          have hV_lt : V < p₁ + p₂ := Finset.mem_range.mp hV
          let emb : (BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂) ↪
              (∀ s : Fin 2, BipartiteClosedWalk ℕ ℕ (q2 s)) :=
            ⟨fun w ↦ Fin.cases w.1 (fun _ ↦ w.2), fun w w' h ↦ by
              have h0 : w.1 = w'.1 := congrFun h 0
              have h1 : w.2 = w'.2 := congrFun h 1
              exact Prod.ext h0 h1⟩
          have hsub_fam :
              ((S_bad.filter fun w ↦ (w.1.vertexFinset ∪ w.2.vertexFinset).card = V).map emb) ⊆
              (Fintype.piFinset fun s : Fin 2 ↦ walksOn Rpool Cpool (q2 s)).filter fun wf ↦
                (unionVertexFinset wf Finset.univ).card ≤ V := by
            intro wf hwf
            rcases Finset.mem_map.mp hwf with ⟨w, hw, rfl⟩
            rcases Finset.mem_filter.mp hw with ⟨hwS, hwV⟩
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hwS).1 with ⟨hw1, hw2⟩
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦ ?_, ?_⟩
            · fin_cases s
              · exact walksOn_mono Finset.subset_union_left Finset.subset_union_left p₁ hw1
              · exact walksOn_mono Finset.subset_union_right Finset.subset_union_right p₂ hw2
            · have hunionV : unionVertexFinset (emb w) Finset.univ =
                  w.1.vertexFinset ∪ w.2.vertexFinset := by
                ext v; simp only [unionVertexFinset_def, Finset.mem_biUnion, Finset.mem_univ,
                  true_and, Finset.mem_union]
                constructor
                · rintro ⟨s, hs⟩; fin_cases s
                  · exact Or.inl hs
                  · exact Or.inr hs
                · rintro (h1 | h2)
                  · exact ⟨0, h1⟩
                  · exact ⟨1, h2⟩
              rw [hunionV, hwV]
          have hcard_le := (Finset.card_map emb).symm.trans_le
            ((Finset.card_le_card hsub_fam).trans
              (card_walkFamily_le_of_card_unionVertexFinset_le q2 Rpool Cpool V))
          have hcard_cast :
              ((S_bad.filter fun w ↦ (w.1.vertexFinset ∪ w.2.vertexFinset).card = V).card : ℝ) ≤
                (Bpool + 1) ^ (p₁ + p₂) *
                  ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂)) * (L : ℝ) ^ (V : ℝ) := by
            have h1 : (Rpool.card + Cpool.card + 1 : ℝ) ≤ (Bpool + 1) * (L : ℝ) := by
              nlinarith
            have h2 : ((V : ℝ) + 1) ≤ ((p₁ + p₂ : ℝ) + 1) := by
              have : (V : ℝ) ≤ (p₁ + p₂ : ℝ) := by exact_mod_cast hV_lt.le
              linarith
            have hsum_q : (∑ s : Fin 2, q2 s) = p₁ + p₂ := by rw [Fin.sum_univ_two, hq2_0, hq2_1]
            have hcast0 :
                ((S_bad.filter fun w ↦ (w.1.vertexFinset ∪ w.2.vertexFinset).card = V).card : ℝ) ≤
                  ((Rpool.card + Cpool.card + 1 : ℝ)) ^ V *
                    ((V : ℝ) + 1) ^ (2 * ∑ s : Fin 2, q2 s) := by
              exact_mod_cast hcard_le
            calc
              _ ≤ ((Bpool + 1) * (L : ℝ)) ^ V *
                    ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂)) := by
                  rw [hsum_q] at hcast0
                  exact hcast0.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 V)
                    (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity))
              _ = (Bpool + 1) ^ V *
                    ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂)) * (L : ℝ) ^ V := by
                  rw [mul_pow]; ring
              _ ≤ (Bpool + 1) ^ (p₁ + p₂) *
                    ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂)) * (L : ℝ) ^ (V : ℝ) := by
                  rw [Real.rpow_natCast]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (by linarith) hV_lt.le)
                      (by positivity)) (pow_nonneg hLpos.le _)
          have hpow_comb : (L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)) =
              (L : ℝ) ^ (2 * τ - 1) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          calc
            ((S_bad.filter fun w ↦ (w.1.vertexFinset ∪ w.2.vertexFinset).card = V).card : ℝ) *
                (KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)))
                ≤ ((Bpool + 1) ^ (p₁ + p₂) *
                    ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂)) * (L : ℝ) ^ (V : ℝ)) *
                  (KC * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard_cast (by positivity)
            _ = (KC * (Bpool + 1) ^ (p₁ + p₂) *
                  ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂))) *
                ((L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) := by ring
            _ = (KC * (Bpool + 1) ^ (p₁ + p₂) *
                  ((p₁ + p₂ : ℝ) + 1) ^ (2 * (p₁ + p₂))) * (L : ℝ) ^ (2 * τ - 1) := by
                rw [hpow_comb]
    _ = Ctot * (L : ℝ) ^ (2 * τ - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [Ctot]; ring

/-- **Pairwise limiting covariance of recentered truncated Wishart trace statistics**: for any
`p : Fin k → ℕ` with `1 ≤ p i` and `1 ≤ p j`, under positive aspect ratios `μ_i, ν_i > 0` and
overlap-ratio convergence
`(m_{ij}(L) * n_{ij}(L) * L^2) / (m_i(L) * n_i(L) * m_j(L) * n_j(L)) → θ_{ij}`, the covariance
`𝔼[\widetilde{W}_{i, p_i}^{(L)} \widetilde{W}_{j, p_j}^{(L)}]` converges to
`wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) (p i) (p j)`. -/
theorem tendsto_integral_mul_recenteredWishartTraceStat {k : ℕ} {p : Fin k → ℕ}
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j)))
    (i j : Fin k) (hp₁ : 1 ≤ p i) (hp₂ : 1 ≤ p j) :
    Tendsto (fun L : ℕ ↦
      ∫ ω,
        recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
        recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j ∂P)
      atTop
      (𝓝 (wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) (p i) (p j))) := by
  classical
  set p₁ := p i
  set p₂ := p j
  let τ := truncTau ε
  let Ai : ℕ → ℕ → ℕ → Ω → 𝔽 := fun L ↦ recenteredTruncArray (Z i) P (L : ℝ) τ
  let Aj : ℕ → ℕ → ℕ → Ω → 𝔽 := fun L ↦ recenteredTruncArray (Z j) P (L : ℝ) τ
  let Spair : ℕ → Finset (BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂) := fun L ↦
    walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) p₁ ×ˢ
      walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) p₂
  let fcov : ℕ → (BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂) → ℝ := fun L w ↦
    ∫ ω, centeredWalkMonomial P (Ai L) w.1 ω * centeredWalkMonomial P (Aj L) w.2 ω ∂P
  let θ_prod : ℝ := θ i j * μ i * ν i * μ j * ν j
  have hθ_prod : Tendsto (fun L : ℕ ↦
      (((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) / L) *
      (((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) / L)) atTop (𝓝 θ_prod) := by
    have h1 := tendsto_overlap_mul_div_sq (hm i) (hn i) (hm j) (hn j)
      (hμ i) (hν i) (hμ j) (hν j) (hθ i j)
    refine h1.congr fun L ↦ ?_
    ring
  -- Rewrite the expectation as `(L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ Spair L, fcov L w`
  have hexp_eq : ∀ᶠ L : ℕ in atTop,
      (∫ ω,
        recenteredWishartTraceVector P Z τ rIdx cIdx p L ω i *
        recenteredWishartTraceVector P Z τ rIdx cIdx p L ω j ∂P) =
      (L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ Spair L, fcov L w := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hAi_bd := (hZ_mom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom i).1).le
    have hAj_bd := (hZ_mom j).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom j).1).le
    have hAi_meas := fun a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ) τ a b
    have hAj_meas := fun a b ↦ measurable_recenteredTruncArray (hZ_mom j).2.2.1 P (L : ℝ) τ a b
    have hpt (ω : Ω) :
        recenteredWishartTraceVector P Z τ rIdx cIdx p L ω i *
        recenteredWishartTraceVector P Z τ rIdx cIdx p L ω j =
        (L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ Spair L,
          centeredWalkMonomial P (Ai L) w.1 ω * centeredWalkMonomial P (Aj L) w.2 ω := by
      rw [recenteredWishartTraceVector_apply, recenteredWishartTraceVector_apply,
        centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hAi_meas hAi_bd
          (rIdx i L) (cIdx i L) (L : ℝ) (by omega : 0 < p i) ω,
        centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hAj_meas hAj_bd
          (rIdx j L) (cIdx j L) (L : ℝ) (by omega : 0 < p j) ω]
      dsimp [Spair, Ai, Aj, p₁, p₂]
      rw [mul_mul_mul_comm, ← pow_add, Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum (Spair L) fun w _ ↦ ?_]
    refine Integrable.of_bound
      ((measurable_centeredWalkMonomial P hAi_meas w.1).mul
        (measurable_centeredWalkMonomial P hAj_meas w.2)).aestronglyMeasurable
      ((2 * (2 * (L : ℝ) ^ τ) ^ (2 * p₁)) * (2 * (2 * (L : ℝ) ^ τ) ^ (2 * p₂)))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_centeredWalkMonomial_le hAi_meas hAi_bd w.1 ω)
          (abs_centeredWalkMonomial_le hAj_meas hAj_bd w.2 ω) (abs_nonneg _) (by positivity))
  -- Partition `Spair L` into Type 1, Type 2 (`r ∈ Icc 2 (min p₁ p₂)`), and higher-excess pairs
  let I_r : Finset ℕ := Finset.Icc 2 (min p₁ p₂)
  have hpart (L : ℕ) :
      ∑ w ∈ Spair L, fcov L w =
        (∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w) +
        (∑ r ∈ I_r, ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), fcov L w) +
        (∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2),
          fcov L w) := by
    have hunic_iff (w : BipartiteClosedWalk ℕ ℕ p₁ × BipartiteClosedWalk ℕ ℕ p₂) :
        IsUnicyclicPair w.1 w.2 ↔ ∃ r ∈ I_r, IsUnicyclicPairAt w.1 w.2 r := by
      simp only [isUnicyclicPair_def, I_r, Finset.mem_Icc, le_min_iff]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ⟨hr.1, hr.2.1, hr.2.2.1⟩, hr⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
    have hunic_disj :
        (I_r : Set ℕ).PairwiseDisjoint fun r ↦
          (Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp hw1).2.2.2.2.2.2.1
      have h2 := (Finset.mem_filter.mp hw2).2.2.2.2.2.2.1
      omega
    have hunic_bi :
        (Spair L).filter (fun w ↦ IsUnicyclicPair w.1 w.2) =
          I_r.biUnion fun r ↦ (Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r := by
      ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, hunic_iff]
      tauto
    have hsplit1 :
        ∑ w ∈ Spair L, fcov L w =
          (∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w) +
          (∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2), fcov L w) :=
      (Finset.sum_filter_add_sum_filter_not (Spair L) (fun w ↦ IsTreePair w.1 w.2) (fcov L)).symm
    have hsplit2 :
        ∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2), fcov L w =
          (∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2 ∧ IsUnicyclicPair w.1 w.2),
            fcov L w) +
          (∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2),
            fcov L w) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2))
        (fun w ↦ IsUnicyclicPair w.1 w.2) (fcov L)]
      simp [Finset.filter_filter]
    have hclean_u :
        (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2 ∧ IsUnicyclicPair w.1 w.2) =
          (Spair L).filter (fun w ↦ IsUnicyclicPair w.1 w.2) := by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hs, _, hu⟩ ↦ ⟨hs, hu⟩, fun ⟨hs, hu⟩ ↦ ⟨hs, hu.not_isTreePair, hu⟩⟩
    rw [hsplit1, hsplit2, hclean_u, hunic_bi, Finset.sum_biUnion hunic_disj]
    ring
  -- Type 1 limit
  have hT_lim :
      Tendsto (fun L : ℕ ↦
        (L : ℝ)⁻¹ ^ (p₁ + p₂) *
          ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w)
        atTop
        (𝓝 (((p₁ : ℝ) * p₂ * θ_prod *
            narayanaWalkWeight p₁ 1 (μ i) (ν i) * narayanaWalkWeight p₂ 1 (μ j) (ν j)) *
          (c₂ i j - 1))) := by
    have hcnt := tendsto_card_treePair_div_pow_of_tendsto_mul (p₁ := p₁) (p₂ := p₂)
      (by omega) (by omega)
      (fun L ↦ rowPool (rIdx i L)) (fun L ↦ rowPool (rIdx j L))
      (fun L ↦ colPool (cIdx i L)) (fun L ↦ colPool (cIdx j L))
      (by simpa [card_rowPool] using hm i) (by simpa [card_colPool] using hn i)
      (by simpa [card_rowPool] using hm j) (by simpa [card_colPool] using hn j) hθ_prod
    have hcnt_bdd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
        (((Spair L).filter fun w ↦ IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂) ≤ C := by
      refine ⟨|(p₁ : ℝ) * p₂ * θ_prod *
          narayanaWalkWeight p₁ 1 (μ i) (ν i) * narayanaWalkWeight p₂ 1 (μ j) (ν j)| + 2,
        by positivity, ?_⟩
      filter_upwards [Metric.tendsto_nhds.mp hcnt 1 zero_lt_one] with L hL
      rw [Real.dist_eq, abs_lt] at hL
      linarith [le_abs_self ((p₁ : ℝ) * p₂ * θ_prod *
        narayanaWalkWeight p₁ 1 (μ i) (ν i) * narayanaWalkWeight p₂ 1 (μ j) (ν j))]
    rcases hcnt_bdd with ⟨Ccnt, hCcnt_pos, ev_cnt⟩
    have hmain := hcnt.mul (tendsto_const_nhds (x := c₂ i j - 1))
    rw [Metric.tendsto_nhds] at hmain ⊢
    intro δ hδ
    have ev_v := tendsto_treePair_centeredWalkMonomial_cov hp₁ hp₂ hZ_ind hZ_mom hZ_cov i j
      (δ / (2 * Ccnt)) (by positivity)
    filter_upwards [hmain (δ / 2) (half_pos hδ), ev_cnt, ev_v, eventually_ge_atTop 1] with L
      hm_L hc_L hv_L hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff :
        |(L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w -
          ((((Spair L).filter fun w ↦ IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂)) *
            (c₂ i j - 1)| ≤ δ / 2 := by
      have heq :
          (L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w -
            ((((Spair L).filter fun w ↦ IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂)) *
              (c₂ i j - 1) =
          (L : ℝ)⁻¹ ^ (p₁ + p₂) *
            ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), (fcov L w - (c₂ i j - 1)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_inv_mul]
        ring
      rw [heq, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hLpos) _)]
      calc
        (L : ℝ)⁻¹ ^ (p₁ + p₂) *
            |∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), (fcov L w - (c₂ i j - 1))|
            ≤ (L : ℝ)⁻¹ ^ (p₁ + p₂) *
              ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), |fcov L w - (c₂ i j - 1)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (L : ℝ)⁻¹ ^ (p₁ + p₂) *
              ∑ _w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), (δ / (2 * Ccnt)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun w hw ↦
                  (hv_L w.1 w.2 (Finset.mem_filter.mp hw).2).le) (by positivity)
        _ = ((((Spair L).filter fun w ↦ IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂)) *
              (δ / (2 * Ccnt)) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_inv_mul]; ring
        _ ≤ Ccnt * (δ / (2 * Ccnt)) := mul_le_mul_of_nonneg_right hc_L (by positivity)
        _ = δ / 2 := by field_simp [hCcnt_pos.ne']
    have htri := abs_sub_le
      ((L : ℝ)⁻¹ ^ (p₁ + p₂) * ∑ w ∈ (Spair L).filter (fun w ↦ IsTreePair w.1 w.2), fcov L w)
      (((((Spair L).filter fun w ↦ IsTreePair w.1 w.2).card : ℝ) / (L : ℝ) ^ (p₁ + p₂)) *
        (c₂ i j - 1))
      (((p₁ : ℝ) * p₂ * θ_prod *
        narayanaWalkWeight p₁ 1 (μ i) (ν i) * narayanaWalkWeight p₂ 1 (μ j) (ν j)) * (c₂ i j - 1))
    rw [Real.dist_eq] at hm_L ⊢
    linarith
  -- Type 2 limit for each `r ∈ I_r`
  have hU_lim :
      Tendsto (fun L : ℕ ↦
        ∑ r ∈ I_r, (L : ℝ)⁻¹ ^ (p₁ + p₂) *
          ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), fcov L w)
        atTop
        (𝓝 (∑ r ∈ I_r,
          ((2 * (p₁ : ℝ) * p₂ / r) * θ_prod ^ r *
            narayanaWalkWeight p₁ r (μ i) (ν i) * narayanaWalkWeight p₂ r (μ j) (ν j)) *
          ((1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r))) := by
    refine tendsto_finsetSum I_r fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr2, hrmin⟩
    rcases le_min_iff.mp hrmin with ⟨hrp1, hrp2⟩
    have hcnt := tendsto_card_unicyclicPair_div_pow_of_tendsto_mul hr2 hrp1 hrp2
      (fun L ↦ rowPool (rIdx i L)) (fun L ↦ rowPool (rIdx j L))
      (fun L ↦ colPool (cIdx i L)) (fun L ↦ colPool (cIdx j L))
      (by simpa [card_rowPool] using hm i) (by simpa [card_colPool] using hn i)
      (by simpa [card_rowPool] using hm j) (by simpa [card_colPool] using hn j) hθ_prod
    let c_cnt := (2 * (p₁ : ℝ) * p₂ / r) * θ_prod ^ r *
      narayanaWalkWeight p₁ r (μ i) (ν i) * narayanaWalkWeight p₂ r (μ j) (ν j)
    let c_val := (1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r
    have hcnt_bdd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
        (((Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card : ℝ) /
          (L : ℝ) ^ (p₁ + p₂) ≤ C := by
      refine ⟨|c_cnt| + 2, by positivity, ?_⟩
      filter_upwards [Metric.tendsto_nhds.mp hcnt 1 zero_lt_one] with L hL
      rw [Real.dist_eq, abs_lt] at hL
      linarith [le_abs_self c_cnt]
    rcases hcnt_bdd with ⟨Ccnt, hCcnt_pos, ev_cnt⟩
    have hmain := hcnt.mul (tendsto_const_nhds (x := c_val))
    rw [Metric.tendsto_nhds] at hmain ⊢
    intro δ hδ
    have ev_v := tendsto_unicyclicPair_centeredWalkMonomial_cov (p₁ := p₁) (p₂ := p₂)
      hr2 hZ_ind hZ_mom hZ_cov i j (δ / (2 * Ccnt)) (by positivity)
    filter_upwards [hmain (δ / 2) (half_pos hδ), ev_cnt, ev_v, eventually_ge_atTop 1] with L
      hm_L hc_L hv_L hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff :
        |(L : ℝ)⁻¹ ^ (p₁ + p₂) *
            ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), fcov L w -
          ((((Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card : ℝ) /
            (L : ℝ) ^ (p₁ + p₂)) * c_val| ≤ δ / 2 := by
      have heq :
          (L : ℝ)⁻¹ ^ (p₁ + p₂) *
              ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), fcov L w -
            ((((Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card : ℝ) /
              (L : ℝ) ^ (p₁ + p₂)) * c_val =
          (L : ℝ)⁻¹ ^ (p₁ + p₂) *
            ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), (fcov L w - c_val) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_inv_mul]
        ring
      rw [heq, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hLpos) _)]
      calc
        (L : ℝ)⁻¹ ^ (p₁ + p₂) *
            |∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), (fcov L w - c_val)|
            ≤ (L : ℝ)⁻¹ ^ (p₁ + p₂) *
              ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), |fcov L w - c_val| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (L : ℝ)⁻¹ ^ (p₁ + p₂) *
              ∑ _w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), (δ / (2 * Ccnt)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun w hw ↦
                  (hv_L w.1 w.2 (Finset.mem_filter.mp hw).2).le) (by positivity)
        _ = ((((Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card : ℝ) /
              (L : ℝ) ^ (p₁ + p₂)) * (δ / (2 * Ccnt)) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_inv_mul]; ring
        _ ≤ Ccnt * (δ / (2 * Ccnt)) := mul_le_mul_of_nonneg_right hc_L (by positivity)
        _ = δ / 2 := by field_simp [hCcnt_pos.ne']
    have htri := abs_sub_le
      ((L : ℝ)⁻¹ ^ (p₁ + p₂) *
        ∑ w ∈ (Spair L).filter (fun w ↦ IsUnicyclicPairAt w.1 w.2 r), fcov L w)
      (((((Spair L).filter fun w ↦ IsUnicyclicPairAt w.1 w.2 r).card : ℝ) /
        (L : ℝ) ^ (p₁ + p₂)) * c_val)
      (c_cnt * c_val)
    rw [Real.dist_eq] at hm_L ⊢
    linarith
  -- Higher-excess limit → 0
  have hR_lim :
      Tendsto (fun L : ℕ ↦
        (L : ℝ)⁻¹ ^ (p₁ + p₂) *
          ∑ w ∈ (Spair L).filter (fun w ↦ ¬ IsTreePair w.1 w.2 ∧ ¬ IsUnicyclicPair w.1 w.2),
            fcov L w)
        atTop (𝓝 0) := by
    have habs_lim := tendsto_higherExcessPair_sum_zero (p₁ := p₁) (p₂ := p₂) hp₁ hp₂
      hZ_ind hZ_mom hm hn rIdx cIdx i j
    refine squeeze_zero_norm' ?_ habs_lim
    refine Eventually.of_forall fun L ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hcomb := (hT_lim.add hU_lim).add hR_lim
  have hlim_id :
      ((p₁ : ℝ) * p₂ * θ_prod *
          narayanaWalkWeight p₁ 1 (μ i) (ν i) * narayanaWalkWeight p₂ 1 (μ j) (ν j)) *
        (c₂ i j - 1) +
      (∑ r ∈ I_r,
        ((2 * (p₁ : ℝ) * p₂ / r) * θ_prod ^ r *
          narayanaWalkWeight p₁ r (μ i) (ν i) * narayanaWalkWeight p₂ r (μ j) (ν j)) *
        ((1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r)) + 0 =
      wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) p₁ p₂ := by
    rw [wishartLimCovEntry_def, add_zero, Finset.mul_sum]
    dsimp [I_r, θ_prod]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      ring
  rw [hlim_id] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hexp_eq] with L hL
  rw [hL, hpart L, mul_add, mul_add, ← Finset.mul_sum]

end PairwiseCovarianceLimit

end Papers.arxiv_2112_13728
