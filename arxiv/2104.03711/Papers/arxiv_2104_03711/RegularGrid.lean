module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Stegehuis, Lotte Weedage, "Degree
   distributions in AB random geometric graphs", arXiv:2104.03711,
   https://arxiv.org/abs/2104.03711, DOI: https://doi.org/10.1016/j.physa.2021.126460. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.SpherePacking.PlanarHexCovering
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2104_03711.VoronoiOrder
public import TauCeti.Probability.PointProcess.Poisson.Construction

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Regular Grid Higher-Order Voronoi Areas and AB Random Geometric Graph Degrees

Exact $k$-nearest site counts off equidistant bisectors, the mixed-Poisson density degree integral,
and the one-dimensional regular grid and two-dimensional hexagonal torus and planar lattice models
for $k$-connected $AB$ random geometric graphs.

## Main declarations

- `ncard_voronoiCellLe_of_finite`, `ncard_voronoiCellLe_range`,
  `prob_abPointCount_prod_of_hasLaw_withDensity`,
  `measurable_abDegree_prod`,
  `hasLaw_abDegree_prod_of_const_area`.
- `regularGrid1D`, `voronoiAreaOrder_volume_regularGrid1D`,
  `voronoiAreaOrder_volume_regularGrid1D_eq_succ`,
  `voronoiAreaLe_volume_regularGrid1D`,
  `hasLaw_abDegree_regularGrid1D`,
  `prob_abDegree_regularGrid1D_eq`,
  `hasLaw_abDegree_regularGrid1D_randomSite`,
  `hasLaw_abDegree_regularGrid1D_of_mul_eq_one`,
  `not_hasLaw_abDegree_regularGrid1D_poissonMeasure_spacing`,
  `not_hasLaw_abDegree_regularGrid1D_randomSite_poissonMeasure_spacing`.
- `sum_voronoiAreaOrder_eq_univ`, `voronoiAreaOrder_eq_div_ncard`,
  `voronoiAreaOrder_eq_succ_of_transitive`,
  `voronoiAreaLe_eq_mul_div_ncard`,
  `hasLaw_abDegree_uniformOn_of_transitive`,
  `prob_abDegree_uniformOn_of_transitive`,
  `integral_sq_abDegree_uniformOn_of_transitive`,
  `variance_abDegree_uniformOn_of_transitive`,
  `coeffOfVariation_abDegree_uniformOn_of_transitive`,
  `coeffOfVariation_abDegree_uniformOn_strictAnti_of_transitive`.
- `planarHexTorusAreaMeasure`,
  `voronoiAreaOrder_planarHexSubdivCosets`,
  `voronoiAreaOrder_planarHexSubdivCosets_eq_succ`,
  `hasLaw_abDegree_planarHexSubdivCosets`,
  `prob_abDegree_planarHexSubdivCosets_eq`,
  `coeffOfVariation_abDegree_planarHexSubdivCosets`,
  `hasLaw_and_coeffOfVariation_abDegree_planarHexSubdivCosets_three`,
  `voronoiAreaOrder_volume_scaledPlanarHexLattice`,
  `voronoiAreaOrder_volume_scaledPlanarHexLattice_eq_succ`,
  `voronoiAreaLe_volume_scaledPlanarHexLattice`,
  `hasLaw_abDegree_scaledPlanarHexLattice`.

## Source correspondence

- `main.tex` (`arXiv:2104.03711v1`):
  - `\label{eq:degree_distribution}` (`main.tex:208–218`): `ncard_voronoiCellLe_of_finite`,
    `ncard_voronoiCellLe_range`,
    `prob_abPointCount_prod_of_hasLaw_withDensity`.
  - `\label{th:1dimhexagonal}` (`main.tex:237–282`): `regularGrid1D`,
    `voronoiAreaOrder_volume_regularGrid1D_eq_succ`,
    `voronoiAreaLe_volume_regularGrid1D`,
    `hasLaw_abDegree_regularGrid1D`,
    `hasLaw_abDegree_regularGrid1D_randomSite`,
    `hasLaw_abDegree_regularGrid1D_of_mul_eq_one`.
  - `\label{lem:2dhexagonalarea}`,
    `\label{eq:cv1}` (`main.tex:284–342`): `sum_voronoiAreaOrder_eq_univ`,
    `voronoiAreaOrder_eq_div_ncard`,
    `voronoiAreaOrder_eq_succ_of_transitive`,
    `voronoiAreaLe_eq_mul_div_ncard`,
    `hasLaw_abDegree_uniformOn_of_transitive`,
    `prob_abDegree_uniformOn_of_transitive`,
    `integral_sq_abDegree_uniformOn_of_transitive`,
    `variance_abDegree_uniformOn_of_transitive`,
    `coeffOfVariation_abDegree_uniformOn_of_transitive`,
    `coeffOfVariation_abDegree_uniformOn_strictAnti_of_transitive`,
    `voronoiAreaOrder_planarHexSubdivCosets_eq_succ`,
    `hasLaw_abDegree_planarHexSubdivCosets`,
    `coeffOfVariation_abDegree_planarHexSubdivCosets`,
    `voronoiAreaOrder_volume_scaledPlanarHexLattice_eq_succ`,
    `hasLaw_abDegree_scaledPlanarHexLattice`.

## Formalization Notes

- In `main.tex` (`arXiv:2104.03711v1`), lines 241–247, the one-dimensional regular grid degree
  parameter is written as $d$
  rather than $\lambda_A k d$: each $k$-th order cell has length $d$, so the cumulative $\le k$-th
  order cell has length $k d$ and the Poisson user count with intensity $\lambda_A$ has rate
  $\lambda_A k d$ (matching $d$ when $\lambda_A k = 1$). At $\lambda_A = 1$, $d = 1$, and $k = 2$,
  the degree has law $\mathrm{Poisson}(2)$ rather than $\mathrm{Poisson}(1)$
  (`not_hasLaw_abDegree_regularGrid1D_poissonMeasure_spacing`,
  `not_hasLaw_abDegree_regularGrid1D_randomSite_poissonMeasure_spacing`).
-/

public section

namespace Papers.arxiv_2104_03711

open EuclideanGeometry Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Pointwise ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Exact $k$-Nearest Site Count and Density Degree Integral -/

section NearestSiteCount

variable {E : Type*} [PseudoMetricSpace E]

private lemma ncard_voronoiCellLe_of_forall_exists {B : Set E} {k : ℕ} {y : E}
    (hex : ∀ j, 1 ≤ j → j ≤ k → ∃ b ∈ B, y ∈ voronoiCellOrder B j b) :
    {b ∈ B | y ∈ voronoiCellLe B k b}.ncard = k := by
  let g : E → ℕ := fun b ↦ (ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b}).toNat + 1
  have hg : ∀ {b j}, y ∈ voronoiCellOrder B j b → g b = j := fun hyj ↦ by
    have h := mem_voronoiCellOrder_iff.1 hyj
    dsimp only [g]; rw [h.2.2.2, ENat.toNat_natCast]; have := h.1; omega
  have hbij : Set.BijOn g {b ∈ B | y ∈ voronoiCellLe B k b} (Finset.Icc 1 k : Set ℕ) := by
    refine ⟨fun b ⟨_, hy⟩ ↦ ?_, fun b₁ ⟨_, hy₁⟩ b₂ ⟨_, hy₂⟩ hgeq ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Set.mem_iUnion₂.1 (voronoiCellLe_eq_biUnion_voronoiCellOrder B k b ▸ hy) with
        ⟨j, hj, hyj⟩
      rwa [Finset.mem_coe, hg hyj]
    · rcases Set.mem_iUnion₂.1 (voronoiCellLe_eq_biUnion_voronoiCellOrder B k b₁ ▸ hy₁) with
        ⟨j₁, _, h₁⟩
      rcases Set.mem_iUnion₂.1 (voronoiCellLe_eq_biUnion_voronoiCellOrder B k b₂ ▸ hy₂) with
        ⟨j₂, _, h₂⟩
      have hjeq : j₁ = j₂ := (hg h₁).symm.trans (hgeq.trans (hg h₂))
      subst hjeq; by_contra hne
      exact Set.disjoint_left.1 (disjoint_voronoiCellOrder_of_ne_site B j₁ hne) h₁ h₂
    · rw [Finset.mem_coe, Finset.mem_Icc] at hj; obtain ⟨b, hbB, hyj⟩ := hex j hj.1 hj.2
      exact ⟨b, ⟨hbB, voronoiCellLe_eq_biUnion_voronoiCellOrder B k b ▸
        Set.mem_biUnion (Finset.mem_Icc.2 hj) hyj⟩, hg hyj⟩
  rw [hbij.ncard_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- For finite $B \subseteq E$, $k \le \lvert B \rvert$, and $y \in E$ off pairwise bisectors of
$B$, $y \in \mathrm{voronoiCellLe}(B, k, b)$ holds for exact cardinality $k$ sites $b \in B$. -/
theorem ncard_voronoiCellLe_of_finite {B : Set E} (hB : B.Finite) {k : ℕ} (hk : k ≤ B.ncard)
    {y : E} (hdist : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → dist y b₁ ≠ dist y b₂) :
    {b ∈ B | y ∈ voronoiCellLe B k b}.ncard = k :=
  ncard_voronoiCellLe_of_forall_exists fun _ hj1 hjk ↦
    let ⟨b, hb, _⟩ := existsUnique_mem_voronoiCellOrder_of_finite hB hj1 (hjk.trans hk) hdist
    ⟨b, hb.1, hb.2⟩

/-- For strictly monotone $B : \mathbb{Z} \to \mathbb{R}$ with $B(\pm\infty) = \pm\infty$, every
$y \in \mathbb{R}$ off midpoints $(B_i + B_j) / 2$ ($i \ne j$) belongs to
`voronoiCellLe (Set.range B) k b` for exact cardinality $k$ sites $b \in \mathrm{range}(B)$. -/
theorem ncard_voronoiCellLe_range {B : ℤ → ℝ} (hmono : StrictMono B)
    (hbot : Tendsto B atBot atBot) (htop : Tendsto B atTop atTop) (k : ℕ) {y : ℝ}
    (hdist : ∀ i j : ℤ, i ≠ j → y ≠ (B i + B j) / 2) :
    {b ∈ Set.range B | y ∈ voronoiCellLe (Set.range B) k b}.ncard = k :=
  ncard_voronoiCellLe_of_forall_exists fun _ hj1 _ ↦
    let ⟨i, hyi, _⟩ := existsUnique_mem_voronoiCellOrder_range hmono hbot htop hj1 hdist
    ⟨B i, ⟨i, rfl⟩, hyi⟩

end NearestSiteCount

/-- Mixed-Poisson density degree integral: when $N_A$ has intensity $\lambda_A \mu$ ($\lambda_A \ge
0$) and $\omega_B \mapsto \mu(V(\omega_B))$ has density $f$ supported on $(0, \infty)$ under $P_B$,
$\mathbb{P}(D = n) = \int_0^\infty \frac{(\lambda_A x)^n}{n!} e^{-\lambda_A x} f(x)\,dx$. -/
theorem prob_abPointCount_prod_of_hasLaw_withDensity {Ω_A Ω_B E : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_B] [MeasurableSpace E] {P_A : Measure Ω_A}
    {P_B : Measure Ω_B} [IsProbabilityMeasure P_B] {N_A : Ω_A → Measure E} {μ : Measure E}
    {lam_A : ℝ} (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {V : Ω_B → Set E} (hV : ∀ ω_B, MeasurableSet (V ω_B) ∧ μ (V ω_B) ≠ ⊤)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hX : HasLaw (fun ω_B ↦ μ.real (V ω_B)) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P_B)
    {D : Ω_A × Ω_B → ℕ} (hD_meas : Measurable D)
    (hD_ae : D =ᵐ[P_A.prod P_B] fun p ↦ abPointCount N_A (V p.2) p.1) (n : ℕ) :
    (P_A.prod P_B).real {p | D p = n} =
      ∫ x in Set.Ioi (0 : ℝ), ((lam_A * x) ^ n / n.factorial * Real.exp (-(lam_A * x))) * f x := by
  have hlaw := hasLaw_abPointCount_prod hN hlam hV hX.aemeasurable hD_meas hD_ae
  rw [hX.map_eq] at hlaw; change (P_A.prod P_B).real (D ⁻¹' {n}) = _
  rw [← map_measureReal_apply hD_meas (measurableSet_singleton n), hlaw.map_eq]
  exact mixedPoissonMeasure_withDensity_real_singleton hf_meas hf_nonneg hf_zero hlam n

/-- Joint measurability of $(\omega_A, \omega_B) \mapsto \mathrm{abDegree}(N_A, B, k,
b(\omega_B), \omega_A)$ for countable $B \subseteq E$ and measurable $N_A$ and $b$. -/
theorem measurable_abDegree_prod {Ω_A Ω_B E : Type*} [MeasurableSpace Ω_A] [MeasurableSpace Ω_B]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {N_A : Ω_A → Measure E} (hN : Measurable N_A) {B : Set E} (hB : B.Countable) (k : ℕ)
    {b_fn : Ω_B → E} (hb : Measurable b_fn) :
    Measurable (fun p : Ω_A × Ω_B ↦ abDegree N_A B k (b_fn p.2) p.1) := by
  have hcount : Countable B := hB.to_subtype
  have hbase : Measurable (fun q : Ω_A × E ↦ abDegree N_A B k q.2 q.1) := fun s _ ↦ by
    have hunion_meas : MeasurableSet (⋃ b : B, (abDegree N_A B k b.1 ⁻¹' s) ×ˢ {(b.1 : E)}) :=
      MeasurableSet.iUnion fun b ↦
        (measurable_abDegree hN hB k b.1 .of_discrete).prod (measurableSet_singleton b.1)
    by_cases h0 : (0 : ℕ) ∈ s
    · rw [show (fun q : Ω_A × E ↦ abDegree N_A B k q.2 q.1) ⁻¹' s =
          (Set.univ ×ˢ Bᶜ) ∪ ⋃ b : B, (abDegree N_A B k b.1 ⁻¹' s) ×ˢ {(b.1 : E)} from
        Set.ext fun ⟨ω, x⟩ ↦ by
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
            Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
          by_cases hx : x ∈ B
          · exact ⟨fun h ↦ Or.inr ⟨x, hx, h, rfl⟩,
              fun h ↦ h.elim (fun h' ↦ False.elim (h' hx)) fun ⟨_, _, h', heq⟩ ↦ heq ▸ h'⟩
          · rw [abDegree_of_notMem N_A hx k ω]; exact ⟨fun _ ↦ Or.inl hx, fun _ ↦ h0⟩]
      exact (MeasurableSet.univ.prod hB.measurableSet.compl).union hunion_meas
    · rw [show (fun q : Ω_A × E ↦ abDegree N_A B k q.2 q.1) ⁻¹' s =
          ⋃ b : B, (abDegree N_A B k b.1 ⁻¹' s) ×ˢ {(b.1 : E)} from
        Set.ext fun ⟨ω, x⟩ ↦ by
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
            Subtype.exists]
          by_cases hx : x ∈ B
          · exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
          · rw [abDegree_of_notMem N_A hx k ω]
            exact ⟨fun h ↦ False.elim (h0 h), fun ⟨_, hbB, _, heq⟩ ↦ False.elim (hx (heq ▸ hbB))⟩]
      exact hunion_meas
  exact hbase.comp (measurable_fst.prodMk (hb.comp measurable_snd))

/-- If $b(\omega_B) \in B$ holds $P_B$-a.s. on countable $B \subseteq E$ with constant finite
cumulative area $X_{\le k}(b) = A$, then $(\omega_A, \omega_B) \mapsto \mathrm{abDegree}(N_A, B, k,
b(\omega_B), \omega_A)$ has law $\mathrm{Poisson}(\lambda_A A)$ under $P_A \otimes P_B$. -/
theorem hasLaw_abDegree_prod_of_const_area {Ω_A Ω_B E : Type*} [MeasurableSpace Ω_A]
    [MeasurableSpace Ω_B] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] {P_A : Measure Ω_A} {P_B : Measure Ω_B} [IsProbabilityMeasure P_B]
    {N_A : Ω_A → Measure E} {μ : Measure E} {lam_A A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB : B.Countable) (k : ℕ) {b_fn : Ω_B → E}
    (hb_meas : Measurable b_fn) (hb_mem : ∀ᵐ ω_B ∂P_B, b_fn ω_B ∈ B)
    (hfin : ∀ b ∈ B, μ (voronoiCellLe B k b) ≠ ⊤)
    (harea : ∀ b ∈ B, voronoiAreaLe μ B k b = A) :
    HasLaw (fun p : Ω_A × Ω_B ↦ abDegree N_A B k (b_fn p.2) p.1)
      (poissonMeasure (Real.toNNReal (lam_A * A))) (P_A.prod P_B) := by
  let V : Ω_B → Set E := fun ω_B ↦ voronoiCellLe B k (b_fn ω_B)
  have hV : ∀ ω_B, MeasurableSet (V ω_B) ∧ μ (V ω_B) ≠ ⊤ := fun ω_B ↦ by
    refine ⟨measurableSet_voronoiCellLe_of_countable hB k (b_fn ω_B), ?_⟩
    by_cases hmem : b_fn ω_B ∈ B
    · exact hfin _ hmem
    · dsimp only [V]; rw [voronoiCellLe_of_notMem hmem]; simp
  have hae_A : (fun ω_B ↦ μ.real (V ω_B)) =ᵐ[P_B] fun _ ↦ A := by
    filter_upwards [hb_mem] with ω_B hmem
    rw [← voronoiAreaLe_def]; exact harea _ hmem
  have hlaw := hasLaw_abPointCount_prod hN hlam hV (measurable_const.aemeasurable.congr hae_A.symm)
    (measurable_abDegree_prod hN.measurable hB k hb_meas)
    (ae_of_all _ fun p ↦ abDegree_def N_A B k (b_fn p.2) p.1)
  have hmap_B : P_B.map (fun ω_B ↦ μ.real (V ω_B)) = Measure.dirac A := by
    rw [Measure.map_congr hae_A, Measure.map_const, measure_univ, one_smul]
  rwa [hmap_B, Measure.map_dirac' (by fun_prop), TauCeti.Probability.mixedPoissonMeasure_dirac]
    at hlaw


/-! ### 2. One-Dimensional Regular Grid -/


/-- The one-dimensional regular grid $B_i = b_0 + i d$ ($i \in \mathbb{Z}$). -/
def regularGrid1D (b₀ d : ℝ) (i : ℤ) : ℝ := b₀ + (i : ℝ) * d
lemma regularGrid1D_def (b₀ d : ℝ) : regularGrid1D b₀ d = fun i : ℤ ↦ b₀ + (i : ℝ) * d := by rfl
@[simp, grind =]
lemma regularGrid1D_apply (b₀ d : ℝ) (i : ℤ) : regularGrid1D b₀ d i = b₀ + (i : ℝ) * d := by rfl
/-- Measurability of `regularGrid1D b₀ d`. -/
@[fun_prop]
theorem measurable_regularGrid1D (b₀ d : ℝ) : Measurable (regularGrid1D b₀ d) := by
  rw [regularGrid1D_def]; fun_prop
/-- Consecutive points in `regularGrid1D b₀ d` satisfy $B_i - B_{i-1} = d$. -/
theorem regularGrid1D_sub_pred (b₀ d : ℝ) (i : ℤ) :
    regularGrid1D b₀ d i - regularGrid1D b₀ d (i - 1) = d := by
  simp only [regularGrid1D_apply, Int.cast_sub, Int.cast_one]; ring
/-- For $d > 0$, `regularGrid1D b₀ d` is strictly monotone on $\mathbb{Z}$. -/
theorem strictMono_regularGrid1D (b₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    StrictMono (regularGrid1D b₀ d) := fun i j hij ↦ by
  simp only [regularGrid1D_apply]; have : (i : ℝ) < (j : ℝ) := Int.cast_lt.2 hij; nlinarith
/-- For $d > 0$, `regularGrid1D b₀ d i` tends to $-\infty$ as $i \to -\infty$. -/
theorem tendsto_regularGrid1D_atBot (b₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (regularGrid1D b₀ d) atBot atBot :=
  Filter.tendsto_atBot_atBot.2 fun C ↦ ⟨⌊(C - b₀) / d⌋, fun i hi ↦ by
    simp only [regularGrid1D_apply]
    have := (le_div_iff₀ hd).1 ((Int.cast_le.2 hi).trans (Int.floor_le _)); linarith⟩
/-- For $d > 0$, `regularGrid1D b₀ d i` tends to $+\infty$ as $i \to +\infty$. -/
theorem tendsto_regularGrid1D_atTop (b₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (regularGrid1D b₀ d) atTop atTop :=
  Filter.tendsto_atTop_atTop.2 fun C ↦ ⟨⌈(C - b₀) / d⌉, fun i hi ↦ by
    simp only [regularGrid1D_apply]
    have := (div_le_iff₀ hd).1 ((Int.le_ceil _).trans (Int.cast_le.2 hi)); linarith⟩



/-- For $d > 0$ and $k \ge 1$, every $k$-th order Voronoi cell of `regularGrid1D b₀ d` has
Lebesgue length $d$. -/
theorem voronoiAreaOrder_volume_regularGrid1D (b₀ : ℝ) {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk : 1 ≤ k) (i : ℤ) :
    voronoiAreaOrder volume (Set.range (regularGrid1D b₀ d)) k
      (regularGrid1D b₀ d i) = d := by
  rw [voronoiAreaOrder_volume_range (strictMono_regularGrid1D b₀ hd) hk i]
  simp only [regularGrid1D_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  ring
/-- Equality of consecutive higher-order Voronoi lengths $X_k(i) = X_{k+1}(i)$ ($k \ge 1$) in
`regularGrid1D b₀ d` ($d > 0$). -/
theorem voronoiAreaOrder_volume_regularGrid1D_eq_succ (b₀ : ℝ) {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk : 1 ≤ k) (i : ℤ) :
    voronoiAreaOrder volume (Set.range (regularGrid1D b₀ d)) k
        (regularGrid1D b₀ d i) =
      voronoiAreaOrder volume (Set.range (regularGrid1D b₀ d)) (k + 1)
        (regularGrid1D b₀ d i) := by
  rw [voronoiAreaOrder_volume_regularGrid1D b₀ hd hk i,
    voronoiAreaOrder_volume_regularGrid1D b₀ hd (by omega) i]
/-- For $d > 0$ and every $k \in \mathbb{N}$, the cumulative $\le k$-th order Voronoi cell of
`regularGrid1D b₀ d` has Lebesgue length $k d$. -/
theorem voronoiAreaLe_volume_regularGrid1D (b₀ : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) (i : ℤ) :
    voronoiAreaLe volume (Set.range (regularGrid1D b₀ d)) k
      (regularGrid1D b₀ d i) = (k : ℝ) * d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [voronoiAreaLe_volume_range (strictMono_regularGrid1D b₀ hd) hk i]
    simp only [regularGrid1D_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring



private lemma volume_voronoiCellLe_regularGrid1D_ne_top (b₀ : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ)
    (i : ℤ) : volume (voronoiCellLe (Set.range (regularGrid1D b₀ d)) k
      (regularGrid1D b₀ d i)) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (voronoiCellLe_range_subset_Ioo
        (strictMono_regularGrid1D b₀ hd) hk i))

/-- Deterministic-site degree law in `regularGrid1D b₀ d` ($d > 0$): under a homogeneous Poisson
user process of intensity $\lambda_A \ge 0$, the degree of $B_i$ has law
$\mathrm{Poisson}(\lambda_A k d)$. -/
theorem hasLaw_abDegree_regularGrid1D {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {lam_A : ℝ} (b₀ : ℝ) {d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) (k : ℕ) (i : ℤ) :
    HasLaw (abDegree N_A (Set.range (regularGrid1D b₀ d)) k (regularGrid1D b₀ d i))
      (poissonMeasure (Real.toNNReal (lam_A * ((k : ℝ) * d)))) P_A := by
  simpa only [voronoiAreaLe_volume_regularGrid1D b₀ hd k i] using
    hasLaw_abDegree hN hlam (Set.countable_range _) k (regularGrid1D b₀ d i)
      (volume_voronoiCellLe_regularGrid1D_ne_top b₀ hd k i)

/-- Deterministic-site degree probability mass function in `regularGrid1D b₀ d` ($d > 0$). -/
theorem prob_abDegree_regularGrid1D_eq {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {lam_A : ℝ} (b₀ : ℝ) {d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) (k : ℕ) (i : ℤ) (n : ℕ) :
    P_A.real {ω | abDegree N_A (Set.range (regularGrid1D b₀ d)) k
        (regularGrid1D b₀ d i) ω = n} =
      (lam_A * ((k : ℝ) * d)) ^ n / n.factorial * Real.exp (-(lam_A * ((k : ℝ) * d))) := by
  simpa only [voronoiAreaLe_volume_regularGrid1D b₀ hd k i] using
    prob_abDegree_eq hN hlam (Set.countable_range _) k (regularGrid1D b₀ d i)
      (volume_voronoiCellLe_regularGrid1D_ne_top b₀ hd k i) n

/-- Joint measurability of the $k$-connectivity degree of a randomly chosen grid index $I(\omega_B)$
in `regularGrid1D b₀ d`. -/
theorem measurable_abDegree_regularGrid1D_randomSite {Ω_A Ω_B : Type*} [MeasurableSpace Ω_A]
    [MeasurableSpace Ω_B] {N_A : Ω_A → Measure ℝ} (hN : Measurable N_A) (b₀ d : ℝ) (k : ℕ)
    {I : Ω_B → ℤ} (hI : Measurable I) :
    Measurable (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range (regularGrid1D b₀ d)) k
      (regularGrid1D b₀ d (I p.2)) p.1) :=
  measurable_abDegree_prod hN (Set.countable_range _) k
    ((measurable_regularGrid1D b₀ d).comp hI)

/-- Repaired one-dimensional regular-grid degree law for a randomly chosen grid point $B_{I}$: for
any probability space $(\Omega_B, P_B)$ and measurable index $I : \Omega_B \to \mathbb{Z}$, the
degree of $B_{I}$ under $P_A \otimes P_B$ has law $\mathrm{Poisson}(\lambda_A k d)$. -/
theorem hasLaw_abDegree_regularGrid1D_randomSite {Ω_A Ω_B : Type*} [MeasurableSpace Ω_A]
    [MeasurableSpace Ω_B] {P_A : Measure Ω_A} {P_B : Measure Ω_B} [IsProbabilityMeasure P_B]
    {N_A : Ω_A → Measure ℝ} {lam_A : ℝ} (b₀ : ℝ) {d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) (k : ℕ) {I : Ω_B → ℤ} (hI : Measurable I) :
    HasLaw (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range (regularGrid1D b₀ d)) k
        (regularGrid1D b₀ d (I p.2)) p.1)
      (poissonMeasure (Real.toNNReal (lam_A * ((k : ℝ) * d)))) (P_A.prod P_B) :=
  hasLaw_abDegree_prod_of_const_area hN hlam (Set.countable_range _) k
    ((measurable_regularGrid1D b₀ d).comp hI) (ae_of_all _ fun ω_B ↦ ⟨I ω_B, rfl⟩)
    (fun _ ⟨i, h⟩ ↦ h ▸ volume_voronoiCellLe_regularGrid1D_ne_top b₀ hd k i)
    (fun _ ⟨i, h⟩ ↦ h ▸ voronoiAreaLe_volume_regularGrid1D b₀ hd k i)

/-- Under the unit-product normalization $\lambda_A k = 1$, the degree of a randomly chosen site in
`regularGrid1D b₀ d` ($d > 0$) has law $\mathrm{Poisson}(d)$. -/
theorem hasLaw_abDegree_regularGrid1D_of_mul_eq_one {Ω_A Ω_B : Type*} [MeasurableSpace Ω_A]
    [MeasurableSpace Ω_B] {P_A : Measure Ω_A} {P_B : Measure Ω_B} [IsProbabilityMeasure P_B]
    {N_A : Ω_A → Measure ℝ} {lam_A : ℝ} (b₀ : ℝ) {d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) {k : ℕ} (hscale : lam_A * (k : ℝ) = 1) {I : Ω_B → ℤ} (hI : Measurable I) :
    HasLaw (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range (regularGrid1D b₀ d)) k
        (regularGrid1D b₀ d (I p.2)) p.1)
      (poissonMeasure (Real.toNNReal d)) (P_A.prod P_B) := by
  have hmul : lam_A * ((k : ℝ) * d) = d := by linear_combination d * hscale
  simpa only [hmul] using hasLaw_abDegree_regularGrid1D_randomSite b₀ hd hN hlam k hI

private lemma isPoissonRandomMeasure_poissonLaw_unit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    TauCeti.Probability.IsPoissonRandomMeasure μ.poissonLaw id (ENNReal.ofReal 1 • μ) := by
  rw [ENNReal.ofReal_one, one_smul]
  exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw μ hf)

private lemma poissonMeasure_two_ne_one : poissonMeasure 2 ≠ poissonMeasure 1 := fun heq ↦ by
  have h0 := congrArg (fun ν : Measure ℕ ↦ ν.real {0}) heq
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
    TauCeti.Probability.poissonMeasure_real_singleton_zero] at h0
  have hexp := Real.exp_injective h0; norm_num at hexp

/-- At unit user intensity $\lambda_A = 1$, unit grid spacing $d = 1$, and connectivity $k = 2$,
the degree at site $0$ in `regularGrid1D 0 1` under `(volume : Measure ℝ).poissonLaw` has law
$\mathrm{Poisson}(2)$. -/
theorem hasLaw_abDegree_regularGrid1D_unit_two :
    HasLaw (abDegree id (Set.range (regularGrid1D 0 1)) 2 (regularGrid1D 0 1 0))
      (poissonMeasure 2) (volume : Measure ℝ).poissonLaw := by
  have h := hasLaw_abDegree_regularGrid1D 0 (d := 1) (by norm_num)
    (isPoissonRandomMeasure_poissonLaw_unit (volume : Measure ℝ)) (by norm_num) 2 0
  have hr : Real.toNNReal ((1 : ℝ) * ((2 : ℕ) * (1 : ℝ))) = 2 := by ext; simp
  simpa only [hr] using h

/-- At unit user intensity $\lambda_A = 1$, unit grid spacing $d = 1$, and connectivity $k = 2$,
the degree at site $0$ in `regularGrid1D 0 1` has law $\mathrm{Poisson}(2)$ rather than
$\mathrm{Poisson}(1)$. -/
theorem not_hasLaw_abDegree_regularGrid1D_poissonMeasure_spacing :
    ¬ HasLaw (abDegree id (Set.range (regularGrid1D 0 1)) 2 (regularGrid1D 0 1 0))
      (poissonMeasure 1) (volume : Measure ℝ).poissonLaw := fun h1 ↦
  poissonMeasure_two_ne_one (hasLaw_abDegree_regularGrid1D_unit_two.map_eq.symm.trans h1.map_eq)

/-- At unit user intensity $\lambda_A = 1$, unit grid spacing $d = 1$, and connectivity $k = 2$,
the degree of a site chosen uniformly from $\{0, 1\} \subset \mathbb{Z}$ in `regularGrid1D 0 1` has
law $\mathrm{Poisson}(2)$. -/
theorem hasLaw_abDegree_regularGrid1D_randomSite_unit_two :
    HasLaw (fun p : Measure ℝ × ℤ ↦ abDegree id (Set.range (regularGrid1D 0 1)) 2
        (regularGrid1D 0 1 p.2) p.1)
      (poissonMeasure 2) ((volume : Measure ℝ).poissonLaw.prod (uniformOn ({0, 1} : Set ℤ))) := by
  let _ : IsProbabilityMeasure (uniformOn ({0, 1} : Set ℤ)) :=
    isProbabilityMeasure_uniformOn (by simp) ⟨0, by simp⟩
  have h := hasLaw_abDegree_regularGrid1D_randomSite (P_B := uniformOn ({0, 1} : Set ℤ)) 0
    (d := 1) (by norm_num) (isPoissonRandomMeasure_poissonLaw_unit (volume : Measure ℝ))
    (by norm_num) 2 measurable_id
  have hr : Real.toNNReal ((1 : ℝ) * ((2 : ℕ) * (1 : ℝ))) = 2 := by ext; simp
  simpa only [hr, id_eq] using h

/-- At unit user intensity $\lambda_A = 1$, unit grid spacing $d = 1$, and connectivity $k = 2$,
the degree of a site chosen uniformly from $\{0, 1\} \subset \mathbb{Z}$ in `regularGrid1D 0 1` has
law $\mathrm{Poisson}(2)$ rather than $\mathrm{Poisson}(1)$. -/
theorem not_hasLaw_abDegree_regularGrid1D_randomSite_poissonMeasure_spacing :
    ¬ HasLaw (fun p : Measure ℝ × ℤ ↦ abDegree id (Set.range (regularGrid1D 0 1)) 2
        (regularGrid1D 0 1 p.2) p.1)
      (poissonMeasure 1) ((volume : Measure ℝ).poissonLaw.prod (uniformOn ({0, 1} : Set ℤ))) :=
  fun h1 ↦ poissonMeasure_two_ne_one
    (hasLaw_abDegree_regularGrid1D_randomSite_unit_two.map_eq.symm.trans h1.map_eq)


/-! ### 3. Equal-Areas Lemma and Finite Symmetric Site Configurations -/

section FiniteTransitiveAreas

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Transitive measure-preserving self-isometries of a countable site set $B \subseteq E$ force
equal $k$-th order Voronoi areas $X_k(b_1) = X_k(b_2)$ across $b_1, b_2 \in B$. -/
theorem voronoiAreaOrder_eq_of_transitive (μ : Measure E) {B : Set E} (hB : B.Countable)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    (k : ℕ) {b₁ b₂ : E} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    voronoiAreaOrder μ B k b₁ = voronoiAreaOrder μ B k b₂ := by
  obtain ⟨e, he_mp, he_B, he_b⟩ := htrans b₁ hb₁ b₂ hb₂
  have h := voronoiAreaOrder_image_isometryEquiv_of_countable e he_mp hB k b₁
  rw [he_B, he_b] at h; exact h.symm

/-- For finite $B \subseteq E$ with $\mu$-null pairwise bisectors under a finite measure $\mu$, the
$k$-th order Voronoi areas ($1 \le k \le \lvert B \rvert$) sum to $\mu(E)$. -/
theorem sum_voronoiAreaOrder_eq_univ (μ : Measure E) [IsFiniteMeasure μ] {B : Set E}
    (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ B.ncard) :
    ∑ b ∈ hB_fin.toFinset, voronoiAreaOrder μ B k b = μ.real Set.univ := by
  simp_rw [voronoiAreaOrder_def]
  rw [← measureReal_biUnion_finset
    (fun b₁ _ b₂ _ hne ↦ disjoint_voronoiCellOrder_of_ne_site B k hne)
    (fun b _ ↦ measurableSet_voronoiCellOrder_of_countable hB_fin.countable k b)
    (fun _ _ ↦ measure_ne_top μ _),
    show (⋃ b ∈ hB_fin.toFinset, voronoiCellOrder B k b) =
      ⋃ b ∈ B, voronoiCellOrder B k b by
      ext; simp only [Set.mem_iUnion, hB_fin.mem_toFinset]]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (eventually_iff_exists_mem.2
    ⟨⋃ b ∈ B, voronoiCellOrder B k b, ?_, fun _ hy ↦ ⟨fun _ ↦ trivial, fun _ ↦ hy⟩⟩))
  rw [mem_ae_iff]
  have hcompl_sub : (⋃ b ∈ B, voronoiCellOrder B k b)ᶜ ⊆
      ⋃ b₁ ∈ B, ⋃ b₂ ∈ B \ {b₁}, {y : E | dist y b₁ = dist y b₂} := fun y hy ↦ by
    by_contra hnot
    exact hy (mem_biUnion_voronoiCellOrder_of_finite hB_fin hk1 hkN fun b₁ hb₁ b₂ hb₂
      hne h_eq ↦ hnot (Set.mem_biUnion hb₁
        (Set.mem_biUnion ⟨hb₂, fun h ↦ hne (Set.mem_singleton_iff.1 h).symm⟩ h_eq)))
  refine measure_mono_null hcompl_sub ?_
  rw [measure_biUnion_null_iff hB_fin.countable]; intro b₁ hb₁
  rw [measure_biUnion_null_iff hB_fin.sdiff.countable]; rintro b₂ ⟨hb₂, hne⟩
  exact hbis b₁ hb₁ b₂ hb₂ fun h ↦ hne (Set.mem_singleton_iff.2 h.symm)

/-- For finite $B \subseteq E$ with $\mu$-null pairwise bisectors and transitive measure-preserving
self-isometries, $X_k(b) = \mu(E) / \lvert B \rvert$ ($1 \le k \le \lvert B \rvert$, $b \in B$). -/
theorem voronoiAreaOrder_eq_div_ncard (μ : Measure E) [IsFiniteMeasure μ] {B : Set E}
    (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ B.ncard) {b : E} (hb : b ∈ B) :
    voronoiAreaOrder μ B k b = μ.real Set.univ / (B.ncard : ℝ) := by
  have hsum := sum_voronoiAreaOrder_eq_univ μ hB_fin hbis hk1 hkN
  have hconst : ∑ b' ∈ hB_fin.toFinset, voronoiAreaOrder μ B k b' =
      (B.ncard : ℝ) * voronoiAreaOrder μ B k b := by
    rw [Finset.sum_congr rfl fun b' hb' ↦
      voronoiAreaOrder_eq_of_transitive μ hB_fin.countable htrans k (hB_fin.mem_toFinset.1 hb') hb,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card B hB_fin]
  have hN_pos : (0 : ℝ) < (B.ncard : ℝ) := Nat.cast_pos.2 (hk1.trans hkN)
  rw [eq_div_iff hN_pos.ne', mul_comm, ← hconst, hsum]

/-- Equal-areas lemma for finite transitive site sets ($1 \le k$, $k + 1 \le \lvert B \rvert$,
$b \in B$): $X_k(b) = X_{k+1}(b)$. -/
theorem voronoiAreaOrder_eq_succ_of_transitive (μ : Measure E) [IsFiniteMeasure μ] {B : Set E}
    (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ B.ncard) {b : E} (hb : b ∈ B) :
    voronoiAreaOrder μ B k b = voronoiAreaOrder μ B (k + 1) b := by
  rw [voronoiAreaOrder_eq_div_ncard μ hB_fin hbis htrans hk1 (by omega) hb,
    voronoiAreaOrder_eq_div_ncard μ hB_fin hbis htrans (by omega) hkN hb]

/-- Cumulative Voronoi area for finite transitive $B$ ($k \le \lvert B \rvert$, $b \in B$):
$X_{\le k}(b) = k \mu(E) / \lvert B \rvert$. -/
theorem voronoiAreaLe_eq_mul_div_ncard (μ : Measure E) [IsFiniteMeasure μ] {B : Set E}
    (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hkN : k ≤ B.ncard) {b : E} (hb : b ∈ B) :
    voronoiAreaLe μ B k b = (k : ℝ) * μ.real Set.univ / (B.ncard : ℝ) := by
  rw [voronoiAreaLe_eq_sum_voronoiAreaOrder_of_isFiniteMeasure μ hB_fin.countable k b,
    Finset.sum_congr rfl fun j hj ↦ voronoiAreaOrder_eq_div_ncard μ hB_fin hbis htrans
      (Finset.mem_Icc.1 hj).1 ((Finset.mem_Icc.1 hj).2.trans hkN) hb,
    Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_div_assoc]

end FiniteTransitiveAreas

section FiniteTransitiveDegrees

variable {Ω_A E : Type*} [MeasurableSpace Ω_A]
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]

private lemma hasLaw_cast_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → ℕ} {r : ℝ≥0} (hD : HasLaw D (poissonMeasure r) P) :
    HasLaw (fun ω ↦ (D ω : ℝ)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P :=
  (hasLaw_map (P := poissonMeasure r) (X := (Nat.cast : ℕ → ℝ))
    Measurable.of_discrete.aemeasurable).fun_comp hD

/-- Degree law of $b \sim \mathrm{uniformOn}(B)$ in a finite transitive configuration
$B \subseteq E$ ($k \le \lvert B \rvert$):
$\mathrm{Poisson}(\lambda_A k \mu(E) / \lvert B \rvert)$. -/
theorem hasLaw_abDegree_uniformOn_of_transitive {P_A : Measure Ω_A} {N_A : Ω_A → Measure E}
    {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB_fin : B.Finite) (hB_ne : B.Nonempty)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hkN : k ≤ B.ncard) :
    HasLaw (fun p : Ω_A × E ↦ abDegree N_A B k p.2 p.1)
      (poissonMeasure (Real.toNNReal (lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)))))
      (P_A.prod (uniformOn B)) := by
  let _ : IsProbabilityMeasure (uniformOn B) := isProbabilityMeasure_uniformOn hB_fin hB_ne
  have hae_B : ∀ᵐ b ∂uniformOn B, b ∈ B := by
    rw [ae_iff, show {b : E | b ∉ B} = Bᶜ by rfl, uniformOn_eq_zero_iff hB_fin]
    exact Set.inter_compl_self B
  exact hasLaw_abDegree_prod_of_const_area hN hlam hB_fin.countable k measurable_id hae_B
    (fun _ _ ↦ measure_ne_top μ _)
    (fun _ hb ↦ voronoiAreaLe_eq_mul_div_ncard μ hB_fin hbis htrans hkN hb)

/-- Point-mass formula for the degree of $b \sim \mathrm{uniformOn}(B)$ in a finite transitive
configuration ($k \le \lvert B \rvert$). -/
theorem prob_abDegree_uniformOn_of_transitive {P_A : Measure Ω_A} {N_A : Ω_A → Measure E}
    {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB_fin : B.Finite) (hB_ne : B.Nonempty)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hkN : k ≤ B.ncard) (n : ℕ) :
    (P_A.prod (uniformOn B)).real {p : Ω_A × E | abDegree N_A B k p.2 p.1 = n} =
      (lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ))) ^ n / n.factorial *
        Real.exp (-(lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)))) := by
  have hr : 0 ≤ lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_nonneg hlam (div_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (Nat.cast_nonneg B.ncard))
  have hlaw := hasLaw_abDegree_uniformOn_of_transitive hN hlam hB_fin hB_ne hbis htrans hkN
  have hmeas : Measurable (fun p : Ω_A × E ↦ abDegree N_A B k p.2 p.1) :=
    measurable_abDegree_prod hN.measurable hB_fin.countable k (b_fn := id) measurable_id
  change (P_A.prod (uniformOn B)).real ((fun p : Ω_A × E ↦ abDegree N_A B k p.2 p.1) ⁻¹' {n}) = _
  rw [← map_measureReal_apply hmeas (measurableSet_singleton n), hlaw.map_eq,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ hr]; ring

/-- Second raw moment $\mathbb{E}[D_B^2] = r (1 + r)$ for $b \sim \mathrm{uniformOn}(B)$ in a finite
transitive configuration, with $r = \lambda_A k \mu(E) / \lvert B \rvert$. -/
theorem integral_sq_abDegree_uniformOn_of_transitive {P_A : Measure Ω_A} {N_A : Ω_A → Measure E}
    {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB_fin : B.Finite) (hB_ne : B.Nonempty)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hkN : k ≤ B.ncard) :
    ∫ p : Ω_A × E, (abDegree N_A B k p.2 p.1 : ℝ) ^ 2 ∂P_A.prod (uniformOn B) =
      (lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ))) *
        (1 + lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ))) := by
  have hr : 0 ≤ lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_nonneg hlam (div_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (Nat.cast_nonneg B.ncard))
  have hlawR := hasLaw_cast_of_hasLaw_poissonMeasure
    (hasLaw_abDegree_uniformOn_of_transitive hN hlam hB_fin hB_ne hbis htrans hkN)
  have hint := hlawR.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [Function.comp_def] at hint
  rw [hint, TauCeti.Probability.integral_sq_map_cast_poissonMeasure, Real.coe_toNNReal _ hr]; ring

/-- Variance $\mathrm{Var}(D_B) = \lambda_A k \mu(E) / \lvert B \rvert$ for $b \sim
\mathrm{uniformOn}(B)$ in a finite transitive configuration. -/
theorem variance_abDegree_uniformOn_of_transitive {P_A : Measure Ω_A} {N_A : Ω_A → Measure E}
    {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB_fin : B.Finite) (hB_ne : B.Nonempty)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hkN : k ≤ B.ncard) :
    variance (fun p : Ω_A × E ↦ (abDegree N_A B k p.2 p.1 : ℝ)) (P_A.prod (uniformOn B)) =
      lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) := by
  have hr : 0 ≤ lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_nonneg hlam (div_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (Nat.cast_nonneg B.ncard))
  have hlawR := hasLaw_cast_of_hasLaw_poissonMeasure
    (hasLaw_abDegree_uniformOn_of_transitive hN hlam hB_fin hB_ne hbis htrans hkN)
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlawR, Real.coe_toNNReal _ hr]

/-- Coefficient of variation $c_V(D_B) = (\lambda_A k \mu(E) / \lvert B \rvert)^{-1/2}$ for
$1 \le k \le \lvert B \rvert$, $\lambda_A > 0$, and $\mu(E) > 0$. -/
theorem coeffOfVariation_abDegree_uniformOn_of_transitive {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure E} {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 < lam_A) (hμ : 0 < μ.real Set.univ) {B : Set E} (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ B.ncard) :
    coeffOfVariation (fun p : Ω_A × E ↦ (abDegree N_A B k p.2 p.1 : ℝ)) (P_A.prod (uniformOn B)) =
      (lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  have hB_pos : 0 < B.ncard := hk1.trans hkN
  have hr_pos : 0 < lam_A * ((k : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_pos hlam (div_pos (mul_pos (Nat.cast_pos.2 hk1) hμ) (Nat.cast_pos.2 hB_pos))
  have hlawR := hasLaw_cast_of_hasLaw_poissonMeasure
    (hasLaw_abDegree_uniformOn_of_transitive hN hlam.le hB_fin ((Set.ncard_pos hB_fin).1 hB_pos)
      hbis htrans hkN)
  rw [coeffOfVariation_eq_of_hasLaw hlawR,
    coeffOfVariation_id_map_cast_poissonMeasure (Real.toNNReal_pos.2 hr_pos),
    Real.coe_toNNReal _ hr_pos.le]

/-- Strict decrease of $c_V(D_B)$ in the connectivity parameter $k$ ($1 \le k_1 < k_2 \le
\lvert B \rvert$). -/
theorem coeffOfVariation_abDegree_uniformOn_strictAnti_of_transitive {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure E} {μ : Measure E} [IsFiniteMeasure μ] {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 < lam_A) (hμ : 0 < μ.real Set.univ) {B : Set E} (hB_fin : B.Finite)
    (hbis : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → μ {y : E | dist y b₁ = dist y b₂} = 0)
    (htrans : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ e : E ≃ᵢ E, MeasurePreserving e μ μ ∧ e '' B = B ∧ e b₁ = b₂)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ B.ncard) :
    coeffOfVariation (fun p : Ω_A × E ↦ (abDegree N_A B k₂ p.2 p.1 : ℝ)) (P_A.prod (uniformOn B)) <
      coeffOfVariation (fun p : Ω_A × E ↦ (abDegree N_A B k₁ p.2 p.1 : ℝ))
        (P_A.prod (uniformOn B)) := by
  rw [coeffOfVariation_abDegree_uniformOn_of_transitive hN hlam hμ hB_fin hbis htrans
      (by omega) hk₂,
    coeffOfVariation_abDegree_uniformOn_of_transitive hN hlam hμ hB_fin hbis htrans
      hk₁ (by omega)]
  have hN_pos : (0 : ℝ) < (B.ncard : ℝ) := Nat.cast_pos.2 (hk₁.trans (hk₁₂.le.trans hk₂))
  have hr₁_pos : 0 < lam_A * ((k₁ : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_pos hlam (div_pos (mul_pos (Nat.cast_pos.2 hk₁) hμ) hN_pos)
  have hlt : lam_A * ((k₁ : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) <
      lam_A * ((k₂ : ℝ) * μ.real Set.univ / (B.ncard : ℝ)) :=
    mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hk₁₂) hμ) hN_pos) hlam
  exact Real.rpow_lt_rpow_of_neg hr₁_pos hlt (by norm_num)

end FiniteTransitiveDegrees

/-! ### 4. Two-Dimensional Hexagonal Quotient Torus -/


private lemma volume_bisector_eq_zero {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    volume {y : EuclideanSpace ℝ (Fin 2) | dist y u = dist y v} = 0 := by
  let w : EuclideanSpace ℝ (Fin 2) := v - u
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {z | ⟪z, w⟫ = 0}
      add_mem' := fun {a b} ha hb ↦ by rw [Set.mem_ofPred_eq, inner_add_left, ha, hb, add_zero]
      zero_mem' := by rw [Set.mem_ofPred_eq, inner_zero_left]
      smul_mem' := fun c {a} ha ↦ by rw [Set.mem_ofPred_eq, real_inner_smul_left, ha, mul_zero] }
  have hK_ne_top : K ≠ ⊤ := fun htop ↦
    sub_ne_zero.2 huv.symm (inner_self_eq_zero.1 (htop ▸ Submodule.mem_top))
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (u + v)
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | dist y u = dist y v} ⊆
      (fun y ↦ y + (-m)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 2))) := fun y hy ↦ by
    rw [Set.mem_ofPred_eq, dist_eq_norm, dist_eq_norm] at hy
    have hsq : ‖y - u‖ ^ 2 = ‖y - v‖ ^ 2 := by rw [hy]
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
    have hlin : 2 * ⟪y, v - u⟫ = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by rw [inner_sub_right]; linarith
    have hm : 2 * ⟪m, v - u⟫ = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
      dsimp only [m]
      rw [real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]; ring
    change ⟪y + (-m), w⟫ = 0; dsimp only [w]; rw [inner_add_left, inner_neg_left]; linarith
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]; exact Measure.addHaar_submodule volume K hK_ne_top

private lemma isClosed_of_isSpherePacking {X : Type*} [MetricSpace X] {r : ℝ} {S : Set X}
    (hS : IsSpherePacking r S) : IsClosed S :=
  closure_subset_iff_isClosed.1 fun x hx ↦ by
    obtain ⟨u, huS, hxu⟩ := Metric.mem_closure_iff.1 hx r hS.pos
    rcases eq_or_ne x u with rfl | hne
    · exact huS
    · obtain ⟨v, hvS, hxv⟩ := Metric.mem_closure_iff.1 hx (min r (dist x u))
        (lt_min hS.pos (dist_pos.2 hne))
      have hpack := hS.dist_le huS hvS fun h ↦ (lt_min_iff.1 (h ▸ hxv)).2.false
      have htri : dist u v < 2 * r := (dist_triangle_left u v x).trans_lt
        ((add_lt_add hxu (lt_min_iff.1 hxv).1).trans_eq (by ring))
      linarith

/-- `planarHexAddSubgroup` is closed in $\mathbb{R}^2$, endowing `PlanarHexTorus` with a
`NormedAddCommGroup` structure. -/
local instance instIsClosedPlanarHexAddSubgroup :
    IsClosed (planarHexAddSubgroup : Set (EuclideanSpace ℝ (Fin 2))) :=
  isClosed_of_isSpherePacking isSpherePacking_planarHexLattice
/-- Every open subset of `PlanarHexTorus` is measurable in the quotient $\sigma$-algebra. -/
local instance instOpensMeasurableSpacePlanarHexTorus : OpensMeasurableSpace PlanarHexTorus :=
  opensMeasurableSpace_iff_forall_measurableSet.2 fun _ hs ↦
    (hs.preimage QuotientAddGroup.continuous_mk).measurableSet

/-- Pairwise equidistant bisectors in `PlanarHexTorus` have `planarHexTorusMeasure` zero. -/
theorem planarHexTorusMeasure_bisector_eq_zero {b₁ b₂ : PlanarHexTorus} (hne : b₁ ≠ b₂) :
    planarHexTorusMeasure {y : PlanarHexTorus | dist y b₁ = dist y b₂} = 0 := by
  obtain ⟨x₁, rfl⟩ := planarHexQuotMk_surjective b₁
  obtain ⟨x₂, rfl⟩ := planarHexQuotMk_surjective b₂
  rw [planarHexTorusMeasure_apply (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet]
  have hpre_sub : planarHexQuotMk ⁻¹'
        {y : PlanarHexTorus | dist y (planarHexQuotMk x₁) = dist y (planarHexQuotMk x₂)} ⊆
      ⋃ p : planarHexAddSubgroup × planarHexAddSubgroup,
        {x : EuclideanSpace ℝ (Fin 2) | dist x (x₁ + p.1.1) = dist x (x₂ + p.2.1)} := fun x hx ↦ by
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hx
    have hnorm : ∀ z, dist (planarHexQuotMk x) (planarHexQuotMk z) =
        Metric.infDist (x - z) planarHexAddSubgroup := fun z ↦ by
      rw [dist_eq_norm, ← map_sub, planarHexQuotMk_def, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.norm_mk]
    obtain ⟨l₁, hl₁_mem, hl₁_eq⟩ := instIsClosedPlanarHexAddSubgroup.exists_infDist_eq_dist
      ⟨0, zero_mem_planarHexLattice⟩ (x - x₁)
    obtain ⟨l₂, hl₂_mem, hl₂_eq⟩ := instIsClosedPlanarHexAddSubgroup.exists_infDist_eq_dist
      ⟨0, zero_mem_planarHexLattice⟩ (x - x₂)
    exact Set.mem_iUnion.2 ⟨(⟨l₁, hl₁_mem⟩, ⟨l₂, hl₂_mem⟩), by
      rw [Set.mem_ofPred_eq, dist_eq_norm, dist_eq_norm, ← sub_sub, ← sub_sub, ← dist_eq_norm,
        ← dist_eq_norm, ← hl₁_eq, ← hl₂_eq, ← hnorm, ← hnorm, hx]⟩
  refine measure_mono_null (Set.inter_subset_left.trans hpre_sub)
    (measure_iUnion_null fun p ↦ volume_bisector_eq_zero fun heq ↦ hne ?_)
  rw [planarHexQuotMk_eq_iff, show x₁ - x₂ = p.2.1 - p.1.1 by
    calc x₁ - x₂ = (x₁ + p.1.1) - (x₂ + p.2.1) + (p.2.1 - p.1.1) := by abel
      _ = p.2.1 - p.1.1 := by rw [heq, sub_self, zero_add]]
  exact sub_mem_euclideanLatticeOfMatrix p.2.2 p.1.2

/-- Transitive measure-preserving self-isometries of `planarHexSubdivCosets m` ($m \ge 1$) on
`PlanarHexTorus`. -/
theorem exists_isometryEquiv_planarHexSubdivCosets {m : ℕ} (hm : 1 ≤ m)
    {b₁ b₂ : PlanarHexTorus} (hb₁ : b₁ ∈ (planarHexSubdivCosets m : Set PlanarHexTorus))
    (hb₂ : b₂ ∈ (planarHexSubdivCosets m : Set PlanarHexTorus)) :
    ∃ e : PlanarHexTorus ≃ᵢ PlanarHexTorus,
      MeasurePreserving e planarHexTorusMeasure planarHexTorusMeasure ∧
        e '' (planarHexSubdivCosets m : Set PlanarHexTorus) =
          (planarHexSubdivCosets m : Set PlanarHexTorus) ∧ e b₁ = b₂ := by
  have hmp : MeasurePreserving (IsometryEquiv.constVAdd (b₂ - b₁))
      planarHexTorusMeasure planarHexTorusMeasure := by
    have hmeas : Measurable (IsometryEquiv.constVAdd (b₂ - b₁) : PlanarHexTorus → PlanarHexTorus) :=
      by
        obtain ⟨t, ht⟩ := planarHexQuotMk_surjective (b₂ - b₁); rw [← ht]
        change Measurable (((planarHexQuotMk t + ·) : PlanarHexTorus → PlanarHexTorus) ∘
          planarHexQuotMk)
        rw [show ((planarHexQuotMk t + ·) ∘ planarHexQuotMk) =
          planarHexQuotMk ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ t + x) by ext x; simp [map_add]]
        exact measurable_planarHexQuotMk.comp (measurable_const.add measurable_id)
    exact ⟨hmeas, Measure.ext fun s hs ↦
      (Measure.map_apply hmeas hs).trans (planarHexTorusMeasure_preimage_add_left (b₂ - b₁) hs)⟩
  refine ⟨IsometryEquiv.constVAdd (b₂ - b₁), hmp, ?_, sub_add_cancel b₂ b₁⟩
  rw [← image_planarHexQuotMk_scaledPlanarHexLattice (by omega : 0 < m)] at hb₁ hb₂ ⊢
  rcases hb₁ with ⟨u₁, hu₁, rfl⟩; rcases hb₂ with ⟨u₂, hu₂, rfl⟩
  ext z; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨(u₂ - u₁) + v,
      add_mem_scaledPlanarHexLattice (sub_mem_scaledPlanarHexLattice hu₂ hu₁) hv, ?_⟩
    change planarHexQuotMk (u₂ - u₁ + v) =
      (planarHexQuotMk u₂ - planarHexQuotMk u₁) + planarHexQuotMk v; rw [map_add, map_sub]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨planarHexQuotMk (v - (u₂ - u₁)), ⟨v - (u₂ - u₁),
      sub_mem_scaledPlanarHexLattice hv (sub_mem_scaledPlanarHexLattice hu₂ hu₁), rfl⟩, ?_⟩
    change (planarHexQuotMk u₂ - planarHexQuotMk u₁) + planarHexQuotMk (v - (u₂ - u₁)) =
      planarHexQuotMk v; rw [← map_sub, ← map_add, add_sub_cancel]

/-- Area-normalized Lebesgue measure on `PlanarHexTorus` scaled to total area $A_{\mathrm{tot}}$. -/
noncomputable def planarHexTorusAreaMeasure (A_tot : ℝ) : Measure PlanarHexTorus :=
  ENNReal.ofReal (A_tot / (2 * Real.sqrt 3)) • planarHexTorusMeasure
lemma planarHexTorusAreaMeasure_def (A_tot : ℝ) :
    planarHexTorusAreaMeasure A_tot =
      ENNReal.ofReal (A_tot / (2 * Real.sqrt 3)) • planarHexTorusMeasure := by rfl
@[simp]
lemma planarHexTorusAreaMeasure_two_mul_sqrt_three :
    planarHexTorusAreaMeasure (2 * Real.sqrt 3) = planarHexTorusMeasure := by
  have hpos : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  rw [planarHexTorusAreaMeasure_def, div_self hpos, ENNReal.ofReal_one, one_smul]
/-- `planarHexTorusAreaMeasure A_tot` is a finite measure on `PlanarHexTorus`. -/
instance instIsFiniteMeasurePlanarHexTorusAreaMeasure (A_tot : ℝ) :
    IsFiniteMeasure (planarHexTorusAreaMeasure A_tot) where
  measure_univ_lt_top := by
    rw [planarHexTorusAreaMeasure_def, smul_apply, smul_eq_mul, planarHexTorusMeasure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
/-- For $A_{\mathrm{tot}} \ge 0$, `planarHexTorusAreaMeasure A_tot` has total real measure
$A_{\mathrm{tot}}$. -/
@[simp, grind =]
theorem planarHexTorusAreaMeasure_real_univ {A_tot : ℝ} (hA : 0 ≤ A_tot) :
    (planarHexTorusAreaMeasure A_tot).real Set.univ = A_tot := by
  have h3 : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  rw [measureReal_def, planarHexTorusAreaMeasure_def, smul_apply, smul_eq_mul,
    planarHexTorusMeasure_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hA h3.le),
    ENNReal.toReal_ofReal h3.le, div_mul_cancel₀ A_tot h3.ne']

private lemma planarHexTorusAreaMeasure_bisector_eq_zero (A_tot : ℝ)
    {b₁ b₂ : PlanarHexTorus} (hne : b₁ ≠ b₂) :
    planarHexTorusAreaMeasure A_tot {y : PlanarHexTorus | dist y b₁ = dist y b₂} = 0 := by
  rw [planarHexTorusAreaMeasure_def, smul_apply, smul_eq_mul,
    planarHexTorusMeasure_bisector_eq_zero hne, mul_zero]
private lemma exists_isometryEquiv_planarHexSubdivCosets_areaMeasure (A_tot : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (b₁ : PlanarHexTorus) (hb₁ : b₁ ∈ (planarHexSubdivCosets m : Set PlanarHexTorus))
    (b₂ : PlanarHexTorus) (hb₂ : b₂ ∈ (planarHexSubdivCosets m : Set PlanarHexTorus)) :
    ∃ e : PlanarHexTorus ≃ᵢ PlanarHexTorus,
      MeasurePreserving e (planarHexTorusAreaMeasure A_tot) (planarHexTorusAreaMeasure A_tot) ∧
        e '' (planarHexSubdivCosets m : Set PlanarHexTorus) =
          (planarHexSubdivCosets m : Set PlanarHexTorus) ∧ e b₁ = b₂ := by
  obtain ⟨e, he_mp, he_B, he_b⟩ := exists_isometryEquiv_planarHexSubdivCosets hm hb₁ hb₂
  exact ⟨e, he_mp.smul_measure _, he_B, he_b⟩
private lemma ncard_coe_planarHexSubdivCosets {m : ℕ} (hm : 1 ≤ m) :
    (planarHexSubdivCosets m : Set PlanarHexTorus).ncard = m ^ 2 := by
  rw [Set.ncard_coe_finset, card_planarHexSubdivCosets (by omega : 0 < m)]

/-- Every $k$-th order Voronoi cell ($1 \le k \le m^2$) of `planarHexSubdivCosets m` ($m \ge 1$)
under `planarHexTorusAreaMeasure A_tot` ($A_{\mathrm{tot}} \ge 0$) has area
$A_{\mathrm{tot}} / m^2$. -/
theorem voronoiAreaOrder_planarHexSubdivCosets {A_tot : ℝ} (hA : 0 ≤ A_tot) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m ^ 2) {b : PlanarHexTorus}
    (hb : b ∈ planarHexSubdivCosets m) :
    voronoiAreaOrder (planarHexTorusAreaMeasure A_tot)
      (planarHexSubdivCosets m : Set PlanarHexTorus) k b = A_tot / ((m ^ 2 : ℕ) : ℝ) := by
  have hncard := ncard_coe_planarHexSubdivCosets hm
  rw [voronoiAreaOrder_eq_div_ncard (planarHexTorusAreaMeasure A_tot) (Finset.finite_toSet _)
      (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
      (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
      hk1 (hncard.symm ▸ hkm) hb, planarHexTorusAreaMeasure_real_univ hA, hncard]

/-- Equal-areas lemma on `PlanarHexTorus` ($m \ge 1$, $1 \le k$, $k + 1 \le m^2$,
$b \in \mathrm{planarHexSubdivCosets}(m)$): $X_k(b) = X_{k+1}(b)$. -/
theorem voronoiAreaOrder_planarHexSubdivCosets_eq_succ (A_tot : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m ^ 2) {b : PlanarHexTorus}
    (hb : b ∈ planarHexSubdivCosets m) :
    voronoiAreaOrder (planarHexTorusAreaMeasure A_tot)
        (planarHexSubdivCosets m : Set PlanarHexTorus) k b =
      voronoiAreaOrder (planarHexTorusAreaMeasure A_tot)
        (planarHexSubdivCosets m : Set PlanarHexTorus) (k + 1) b :=
  voronoiAreaOrder_eq_succ_of_transitive (planarHexTorusAreaMeasure A_tot) (Finset.finite_toSet _)
    (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
    (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
    hk1 ((ncard_coe_planarHexSubdivCosets hm).symm ▸ hkm) hb

/-- Cumulative Voronoi area ($k \le m^2$) on `planarHexSubdivCosets m` ($m \ge 1$,
$A_{\mathrm{tot}} \ge 0$): $X_{\le k}(b) = k A_{\mathrm{tot}} / m^2$. -/
theorem voronoiAreaLe_planarHexSubdivCosets {A_tot : ℝ} (hA : 0 ≤ A_tot) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hkm : k ≤ m ^ 2) {b : PlanarHexTorus} (hb : b ∈ planarHexSubdivCosets m) :
    voronoiAreaLe (planarHexTorusAreaMeasure A_tot)
      (planarHexSubdivCosets m : Set PlanarHexTorus) k b = (k : ℝ) * A_tot / ((m ^ 2 : ℕ) : ℝ) := by
  have hncard := ncard_coe_planarHexSubdivCosets hm
  rw [voronoiAreaLe_eq_mul_div_ncard (planarHexTorusAreaMeasure A_tot) (Finset.finite_toSet _)
      (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
      (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
      (hncard.symm ▸ hkm) hb, planarHexTorusAreaMeasure_real_univ hA, hncard]

/-- Two-dimensional hexagonal torus degree law ($m \ge 1$, $k \le m^2$, $A_{\mathrm{tot}} \ge 0$,
$\lambda_A \ge 0$): $\mathrm{Poisson}(\lambda_A k A_{\mathrm{tot}} / m^2)$. -/
theorem hasLaw_abDegree_planarHexSubdivCosets {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure PlanarHexTorus} {lam_A A_tot : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A
      (ENNReal.ofReal lam_A • planarHexTorusAreaMeasure A_tot))
    (hlam : 0 ≤ lam_A) (hA : 0 ≤ A_tot) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hkm : k ≤ m ^ 2) :
    HasLaw (fun p : Ω_A × PlanarHexTorus ↦
        abDegree N_A (planarHexSubdivCosets m : Set PlanarHexTorus) k p.2 p.1)
      (poissonMeasure (Real.toNNReal (lam_A * ((k : ℝ) * A_tot / ((m ^ 2 : ℕ) : ℝ)))))
      (P_A.prod (uniformOn (planarHexSubdivCosets m : Set PlanarHexTorus))) := by
  have hncard := ncard_coe_planarHexSubdivCosets hm
  have hne : (planarHexSubdivCosets m : Set PlanarHexTorus).Nonempty :=
    (Set.ncard_pos (Finset.finite_toSet _)).1 (by rw [hncard]; positivity)
  simpa only [planarHexTorusAreaMeasure_real_univ hA, hncard] using
    hasLaw_abDegree_uniformOn_of_transitive hN hlam (Finset.finite_toSet _) hne
      (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
      (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
      (hncard.symm ▸ hkm)

/-- Point-mass formula for the degree of a uniformly randomly chosen site in
`planarHexSubdivCosets m` ($m \ge 1$, $k \le m^2$, $A_{\mathrm{tot}} \ge 0$, $\lambda_A \ge 0$). -/
theorem prob_abDegree_planarHexSubdivCosets_eq {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure PlanarHexTorus} {lam_A A_tot : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A
      (ENNReal.ofReal lam_A • planarHexTorusAreaMeasure A_tot))
    (hlam : 0 ≤ lam_A) (hA : 0 ≤ A_tot) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hkm : k ≤ m ^ 2) (n : ℕ) :
    (P_A.prod (uniformOn (planarHexSubdivCosets m : Set PlanarHexTorus))).real
        {p : Ω_A × PlanarHexTorus |
          abDegree N_A (planarHexSubdivCosets m : Set PlanarHexTorus) k p.2 p.1 = n} =
      (lam_A * ((k : ℝ) * A_tot / ((m ^ 2 : ℕ) : ℝ))) ^ n / n.factorial *
        Real.exp (-(lam_A * ((k : ℝ) * A_tot / ((m ^ 2 : ℕ) : ℝ)))) := by
  have hncard := ncard_coe_planarHexSubdivCosets hm
  have hne : (planarHexSubdivCosets m : Set PlanarHexTorus).Nonempty :=
    (Set.ncard_pos (Finset.finite_toSet _)).1 (by rw [hncard]; positivity)
  simpa only [planarHexTorusAreaMeasure_real_univ hA, hncard] using
    prob_abDegree_uniformOn_of_transitive hN hlam (Finset.finite_toSet _) hne
      (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
      (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
      (hncard.symm ▸ hkm) n

/-- Coefficient of variation $c_V = (\lambda_A k A_{\mathrm{tot}} / m^2)^{-1/2}$ on
`planarHexSubdivCosets m` ($m \ge 1$, $1 \le k \le m^2$, $\lambda_A > 0$,
$A_{\mathrm{tot}} > 0$). -/
theorem coeffOfVariation_abDegree_planarHexSubdivCosets {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure PlanarHexTorus} {lam_A A_tot : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A
      (ENNReal.ofReal lam_A • planarHexTorusAreaMeasure A_tot))
    (hlam : 0 < lam_A) (hA : 0 < A_tot) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m ^ 2) :
    coeffOfVariation (fun p : Ω_A × PlanarHexTorus ↦
        (abDegree N_A (planarHexSubdivCosets m : Set PlanarHexTorus) k p.2 p.1 : ℝ))
      (P_A.prod (uniformOn (planarHexSubdivCosets m : Set PlanarHexTorus))) =
      (lam_A * ((k : ℝ) * A_tot / ((m ^ 2 : ℕ) : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  have hncard := ncard_coe_planarHexSubdivCosets hm
  have hμ_pos : 0 < (planarHexTorusAreaMeasure A_tot).real Set.univ := by
    rw [planarHexTorusAreaMeasure_real_univ hA.le]; exact hA
  simpa only [planarHexTorusAreaMeasure_real_univ hA.le, hncard] using
    coeffOfVariation_abDegree_uniformOn_of_transitive hN hlam hμ_pos (Finset.finite_toSet _)
      (fun _ _ _ _ hne ↦ planarHexTorusAreaMeasure_bisector_eq_zero A_tot hne)
      (exists_isometryEquiv_planarHexSubdivCosets_areaMeasure A_tot hm)
      hk1 (hncard.symm ▸ hkm)

/-- Unconditional concrete instantiation on the $3 \times 3$ hexagonal torus subdivision ($N = 9$
sites, $k = 2$, $\lambda_A = 1$, $A_{\mathrm{tot}} = 2\sqrt{3}$). -/
theorem hasLaw_and_coeffOfVariation_abDegree_planarHexSubdivCosets_three :
    (planarHexSubdivCosets 3 : Set PlanarHexTorus).ncard = 9 ∧
      HasLaw (fun p : Measure PlanarHexTorus × PlanarHexTorus ↦
          abDegree id (planarHexSubdivCosets 3 : Set PlanarHexTorus) 2 p.2 p.1)
        (poissonMeasure (Real.toNNReal (4 * Real.sqrt 3 / 9)))
        (planarHexTorusMeasure.poissonLaw.prod
          (uniformOn (planarHexSubdivCosets 3 : Set PlanarHexTorus))) ∧
      coeffOfVariation (fun p : Measure PlanarHexTorus × PlanarHexTorus ↦
          (abDegree id (planarHexSubdivCosets 3 : Set PlanarHexTorus) 2 p.2 p.1 : ℝ))
        (planarHexTorusMeasure.poissonLaw.prod
          (uniformOn (planarHexSubdivCosets 3 : Set PlanarHexTorus))) =
        (4 * Real.sqrt 3 / 9) ^ (-(1 / 2 : ℝ)) := by
  have hncard : (planarHexSubdivCosets 3 : Set PlanarHexTorus).ncard = 9 := by
    rw [ncard_coe_planarHexSubdivCosets (by decide : 1 ≤ 3)]; norm_num
  have hA : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  have hN : TauCeti.Probability.IsPoissonRandomMeasure planarHexTorusMeasure.poissonLaw id
      (ENNReal.ofReal 1 • planarHexTorusAreaMeasure (2 * Real.sqrt 3)) := by
    rw [planarHexTorusAreaMeasure_two_mul_sqrt_three]
    exact isPoissonRandomMeasure_poissonLaw_unit planarHexTorusMeasure
  have hrate : (1 : ℝ) * ((2 : ℕ) * (2 * Real.sqrt 3) / ((3 ^ 2 : ℕ) : ℝ)) =
      4 * Real.sqrt 3 / 9 := by push_cast; ring
  refine ⟨hncard, ?_, ?_⟩
  · have hlaw := hasLaw_abDegree_planarHexSubdivCosets hN (by norm_num) hA.le
      (by decide : 1 ≤ 3) (by decide : 2 ≤ 3 ^ 2)
    rwa [hrate] at hlaw
  · have hcv := coeffOfVariation_abDegree_planarHexSubdivCosets hN (by norm_num) hA
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3 ^ 2)
    rwa [hrate] at hcv


/-! ### 5. Infinite Two-Dimensional Planar Hexagonal Lattice in $\mathbb{R}^2$ -/


private lemma countable_scaledPlanarHexLattice (d : ℝ) :
    (scaledPlanarHexLattice d).Countable := by
  rw [scaledPlanarHexLattice_def, euclideanLatticeOfMatrix_def]; exact Set.countable_range _

private lemma finite_planarHexLattice_inter_closedBall (y : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (planarHexLattice ∩ Metric.closedBall y R).Finite := by
  let M : ℕ := ⌈‖y‖ + max R 0⌉₊
  let box : Finset (Fin 2 → ℤ) :=
    (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image fun p ↦ ![p.1, p.2]
  refine ((Finset.finite_toSet box).image (euclideanLatticePoint planarHexMatrix)).subset ?_
  rintro _ ⟨⟨z, rfl⟩, hxB⟩; rw [Metric.mem_closedBall, dist_eq_norm] at hxB
  have hnorm : ‖euclideanLatticePoint planarHexMatrix z‖ ≤ (M : ℝ) := by
    calc ‖euclideanLatticePoint planarHexMatrix z‖
        = ‖(euclideanLatticePoint planarHexMatrix z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖euclideanLatticePoint planarHexMatrix z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + ‖y‖ := add_le_add hxB le_rfl
      _ ≤ ‖y‖ + max R 0 := by linarith [le_max_left R 0]
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hsq : 4 * ((z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2) ≤ (M : ℝ) ^ 2 := by
    have hnsq : ‖euclideanLatticePoint planarHexMatrix z‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (euclideanLatticePoint planarHexMatrix z)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnsq
    simp only [euclideanLatticePoint_apply, planarHexMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Real.norm_eq_abs, sq_abs] at hnsq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hz0_sq : (z 0 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((z 0 : ℝ) + (z 1 : ℝ)), sq_nonneg (z 1 : ℝ)]
  have hz1_sq : (z 1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((z 0 : ℝ) + (z 1 : ℝ)), sq_nonneg (z 0 : ℝ)]
  refine ⟨![z 0, z 1], Finset.mem_coe.2 (Finset.mem_image.2 ⟨(z 0, z 1), Finset.mem_product.2
    ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast (by nlinarith : -(M : ℝ) ≤ (z 0 : ℝ)),
      by exact_mod_cast (by nlinarith : (z 0 : ℝ) ≤ (M : ℝ))⟩,
     Finset.mem_Icc.2 ⟨by exact_mod_cast (by nlinarith : -(M : ℝ) ≤ (z 1 : ℝ)),
      by exact_mod_cast (by nlinarith : (z 1 : ℝ) ≤ (M : ℝ))⟩⟩, rfl⟩),
    by congr 1; ext i; fin_cases i <;> rfl⟩

private lemma mem_biUnion_voronoiCellOrder_planarHexLattice {k : ℕ} (hk1 : 1 ≤ k)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hdist : ∀ b₁ ∈ planarHexLattice, ∀ b₂ ∈ planarHexLattice, b₁ ≠ b₂ → dist y b₁ ≠ dist y b₂) :
    y ∈ ⋃ b ∈ planarHexLattice, voronoiCellOrder planarHexLattice k b := by
  let R : ℝ := ‖y‖ + 2 * (k : ℝ)
  let W : Set (EuclideanSpace ℝ (Fin 2)) := planarHexLattice ∩ Metric.closedBall y R
  have hW_fin : W.Finite := finite_planarHexLattice_inter_closedBall y R
  let f : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ euclideanLatticePoint planarHexMatrix ![(j : ℤ), 0]
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Int.ofNat.inj (congrFun (euclideanLatticePoint_injective det_planarHexMatrix_ne_zero h) 0)
  have hf_mem : f '' (Finset.range k : Set ℕ) ⊆ W := by
    rintro _ ⟨j, hj, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨⟨![(j : ℤ), 0], rfl⟩, Metric.mem_closedBall.2 ?_⟩
    have hfj_sq : ‖f j‖ ^ 2 = (2 * (j : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [f, euclideanLatticePoint_apply, planarHexMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_natCast, Int.cast_zero, Real.norm_eq_abs, sq_abs]; ring
    have hfj_norm : ‖f j‖ = 2 * (j : ℝ) := by
      have : 0 ≤ 2 * (j : ℝ) := by positivity
      nlinarith [norm_nonneg (f j)]
    have hjR : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hj.le
    rw [dist_eq_norm]; exact (norm_sub_le (f j) y).trans (by linarith)
  have hkW : k ≤ W.ncard := by
    have hle := Set.ncard_le_ncard hf_mem hW_fin
    rwa [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range] at hle
  obtain ⟨b, ⟨hbW, hyW⟩, _⟩ := existsUnique_mem_voronoiCellOrder_of_finite hW_fin hk1 hkW
    (fun b₁ hb₁ b₂ hb₂ hne ↦ hdist b₁ hb₁.1 b₂ hb₂.1 hne)
  have hdist_le_R : dist y b ≤ R := Metric.mem_closedBall'.1 hbW.2
  refine Set.mem_biUnion hbW.1 ?_
  rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred] at hyW ⊢
  refine ⟨hk1, hbW.1, fun b' hb' hne ↦ hdist b' hb' b hbW.1 hne, ?_⟩
  rw [show {b' : EuclideanSpace ℝ (Fin 2) | b' ∈ planarHexLattice ∧ dist y b' < dist y b} =
      {b' : EuclideanSpace ℝ (Fin 2) | b' ∈ W ∧ dist y b' < dist y b} from Set.ext fun _ ↦
    ⟨fun ⟨hb'L, hlt⟩ ↦ ⟨⟨hb'L, Metric.mem_closedBall'.2 (hlt.le.trans hdist_le_R)⟩, hlt⟩,
     fun ⟨hb'W, hlt⟩ ↦ ⟨hb'W.1, hlt⟩⟩]
  exact hyW.2.2.2

private lemma volume_voronoiCellOrder_planarHexLattice {k : ℕ} (hk1 : 1 ≤ k)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ planarHexLattice) :
    volume (voronoiCellOrder planarHexLattice k b) = ENNReal.ofReal (2 * Real.sqrt 3) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := voronoiCellOrder planarHexLattice k 0
  have hshift : ∀ a ∈ planarHexLattice, a +ᵥ S = voronoiCellOrder planarHexLattice k a :=
    fun a ha ↦ by
      have heq_L : (IsometryEquiv.constVAdd a) '' planarHexLattice = planarHexLattice :=
        Set.ext fun z ↦ ⟨fun ⟨u, hu, h⟩ ↦ h ▸ add_mem_euclideanLatticeOfMatrix ha hu,
          fun hz ↦ ⟨z - a, sub_mem_euclideanLatticeOfMatrix hz ha, add_sub_cancel a z⟩⟩
      have himg := voronoiCellOrder_image_isometryEquiv (IsometryEquiv.constVAdd a)
        planarHexLattice k 0
      have ha0 : (IsometryEquiv.constVAdd a) (0 : EuclideanSpace ℝ (Fin 2)) = a := add_zero a
      rw [heq_L, ha0] at himg
      have hcoe : ⇑(IsometryEquiv.constVAdd a :
        EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) = (a +ᵥ ·) := rfl
      rw [hcoe, Set.image_vadd] at himg; exact himg
  have hS_meas : MeasurableSet S := measurableSet_voronoiCellOrder_of_countable
    (scaledPlanarHexLattice_two ▸ countable_scaledPlanarHexLattice 2) k 0
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun g : planarHexAddSubgroup ↦ g +ᵥ S) := fun g₁ g₂ hne ↦ by
    dsimp only [Function.onFun]
    change AEDisjoint volume ((g₁ : EuclideanSpace ℝ (Fin 2)) +ᵥ S)
      ((g₂ : EuclideanSpace ℝ (Fin 2)) +ᵥ S)
    rw [hshift g₁.1 g₁.2, hshift g₂.1 g₂.2]
    exact (disjoint_voronoiCellOrder_of_ne_site planarHexLattice k
      (fun h ↦ hne (Subtype.ext h))).aedisjoint
  have hvol0 : volume S = ENNReal.ofReal (2 * Real.sqrt 3) := by
    rw [← planarHexTorusMeasure_image_eq_volume hS_meas hdisj]
    have hcompl_zero : planarHexTorusMeasure (planarHexQuotMk '' S)ᶜ = 0 := by
      rw [planarHexTorusMeasure_apply (measurableSet_image_planarHexQuotMk hS_meas).compl]
      have hsub : planarHexQuotMk ⁻¹' (planarHexQuotMk '' S)ᶜ ⊆
          ⋃ g₁ : planarHexAddSubgroup, ⋃ g₂ : {g : planarHexAddSubgroup // g ≠ g₁},
            {y : EuclideanSpace ℝ (Fin 2) | dist y g₁.1 = dist y g₂.1.1} := fun y hy ↦ by
        by_contra hnot
        have hy_mem := mem_biUnion_voronoiCellOrder_planarHexLattice hk1 fun b₁ hb₁ b₂ hb₂ hne
          heq ↦ hnot (Set.mem_iUnion.2 ⟨⟨b₁, hb₁⟩, Set.mem_iUnion.2
            ⟨⟨⟨b₂, hb₂⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩, heq⟩⟩)
        rcases Set.mem_iUnion₂.1 hy_mem with ⟨a, ha, hya⟩
        rw [← hshift a ha, Set.mem_vadd_set] at hya; rcases hya with ⟨s, hsS, rfl⟩
        rw [Set.mem_preimage, Set.mem_compl_iff] at hy
        exact hy ⟨s, hsS, by rw [vadd_eq_add, map_add, planarHexQuotMk_eq_zero_iff.2 ha, zero_add]⟩
      exact measure_mono_null (Set.inter_subset_left.trans hsub)
        (measure_iUnion_null fun g₁ ↦ measure_iUnion_null fun g₂ ↦
          volume_bisector_eq_zero fun h ↦ g₂.2 (Subtype.ext h.symm))
    rw [show planarHexTorusMeasure (planarHexQuotMk '' S) = planarHexTorusMeasure Set.univ by
      rw [← measure_add_measure_compl (measurableSet_image_planarHexQuotMk hS_meas),
        hcompl_zero, add_zero], planarHexTorusMeasure_univ]
  rw [← hshift b hb, measure_vadd, hvol0]

private lemma voronoiCellOrder_smul {c : ℝ} (hc : 0 < c)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (b : EuclideanSpace ℝ (Fin 2)) :
    voronoiCellOrder (c • B) k (c • b) = c • voronoiCellOrder B k b := by
  have hbij : Function.Bijective (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) :=
    ⟨fun _ _ h ↦ by simpa [hc.ne'] using congrArg (c⁻¹ • ·) h,
     fun y ↦ ⟨c⁻¹ • y, smul_inv_smul₀ hc.ne' y⟩⟩
  ext z; obtain ⟨y, rfl⟩ := hbij.2 z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_smul_smul₀ hc.ne',
    mem_voronoiCellOrder_iff, mem_voronoiCellOrder_iff,
    Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_smul_smul₀ hc.ne',
    ← Set.encard_ofPred, ← Set.encard_ofPred]
  have himg_closer :
      {b' : EuclideanSpace ℝ (Fin 2) | b' ∈ c • B ∧ dist (c • y) b' < dist (c • y) (c • b)} =
        (c • ·) '' {b' : EuclideanSpace ℝ (Fin 2) | b' ∈ B ∧ dist y b' < dist y b} := by
    ext u; obtain ⟨v, rfl⟩ := hbij.2 u
    simp only [Set.mem_ofPred_eq, Set.mem_image, hbij.1.eq_iff, exists_eq_right,
      Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_smul_smul₀ hc.ne', dist_smul₀,
      Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc]
  rw [himg_closer, hbij.1.encard_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · intro h b' hb' hne
    have h' := h (c • b') ⟨b', hb', rfl⟩ (hbij.1.ne hne)
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hc.le] at h'
    exact fun heq ↦ h' (congrArg (c * ·) heq)
  · rintro h _ ⟨b', hb', rfl⟩ hne
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hc.le]
    exact fun heq ↦ h b' hb' (fun hb'b ↦ hne (congrArg (c • ·) hb'b)) (mul_left_cancel₀ hc.ne' heq)

private lemma volume_voronoiCellOrder_scaledPlanarHexLattice {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk1 : 1 ≤ k) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    volume (voronoiCellOrder (scaledPlanarHexLattice d) k b) =
      ENNReal.ofReal (Real.sqrt 3 / 2 * d ^ 2) := by
  rw [scaledPlanarHexLattice_eq_smul] at hb ⊢; rcases hb with ⟨u, hu, rfl⟩
  have hc : 0 < d / 2 := half_pos hd
  rw [voronoiCellOrder_smul hc planarHexLattice k u, Measure.addHaar_smul_of_nonneg volume hc.le,
    finrank_euclideanSpace_fin, volume_voronoiCellOrder_planarHexLattice hk1 hu,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Every $k$-th order Voronoi cell ($k \ge 1$) of $b \in A_2(d)$ in `scaledPlanarHexLattice d`
($d > 0$) has exact Lebesgue area $\frac{\sqrt{3}}{2} d^2$. -/
theorem voronoiAreaOrder_volume_scaledPlanarHexLattice {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk1 : 1 ≤ k) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    voronoiAreaOrder volume (scaledPlanarHexLattice d) k b = Real.sqrt 3 / 2 * d ^ 2 := by
  rw [voronoiAreaOrder_def, measureReal_def,
    volume_voronoiCellOrder_scaledPlanarHexLattice hd hk1 hb, ENNReal.toReal_ofReal (by positivity)]
/-- Equal-areas lemma for `scaledPlanarHexLattice d` ($d > 0$): for every $b \in A_2(d)$ and every
$k \ge 1$, $X_k(b) = X_{k+1}(b)$. -/
theorem voronoiAreaOrder_volume_scaledPlanarHexLattice_eq_succ {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk1 : 1 ≤ k) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    voronoiAreaOrder volume (scaledPlanarHexLattice d) k b =
      voronoiAreaOrder volume (scaledPlanarHexLattice d) (k + 1) b := by
  rw [voronoiAreaOrder_volume_scaledPlanarHexLattice hd hk1 hb,
    voronoiAreaOrder_volume_scaledPlanarHexLattice hd (by omega) hb]
/-- Every cumulative $\le k$-th order Voronoi cell ($k \in \mathbb{N}$) of $b \in A_2(d)$ in
`scaledPlanarHexLattice d` ($d > 0$) has Lebesgue area $k \cdot \frac{\sqrt{3}}{2} d^2$. -/
theorem voronoiAreaLe_volume_scaledPlanarHexLattice {d : ℝ} (hd : 0 < d) (k : ℕ)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    voronoiAreaLe volume (scaledPlanarHexLattice d) k b =
      (k : ℝ) * (Real.sqrt 3 / 2 * d ^ 2) := by
  rw [voronoiAreaLe_eq_sum_voronoiAreaOrder volume (countable_scaledPlanarHexLattice d) k b]
  · rw [Finset.sum_congr rfl fun j hj ↦
        voronoiAreaOrder_volume_scaledPlanarHexLattice hd (Finset.mem_Icc.1 hj).1 hb,
      Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
  · intro j hj
    rw [volume_voronoiCellOrder_scaledPlanarHexLattice hd (Finset.mem_Icc.1 hj).1 hb]
    exact ENNReal.ofReal_ne_top



private lemma volume_voronoiCellLe_scaledPlanarHexLattice_ne_top {d : ℝ} (hd : 0 < d) (k : ℕ)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    volume (voronoiCellLe (scaledPlanarHexLattice d) k b) ≠ ⊤ := by
  rw [voronoiCellLe_eq_biUnion_voronoiCellOrder]
  refine (measure_biUnion_lt_top (Finset.finite_toSet _) fun j hj ↦ ?_).ne
  rw [volume_voronoiCellOrder_scaledPlanarHexLattice hd
    (Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).1 hb]
  exact ENNReal.ofReal_lt_top

/-- Degree law in `scaledPlanarHexLattice d` ($d > 0$): for every $b \in A_2(d)$ and $k \in
\mathbb{N}$, the degree of $b$ under a homogeneous Poisson user process of intensity
$\lambda_A \ge 0$ has law $\mathrm{Poisson}\!\left(\lambda_A k \frac{\sqrt{3}}{2} d^2\right)$. -/
theorem hasLaw_abDegree_scaledPlanarHexLattice {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure (EuclideanSpace ℝ (Fin 2))} {lam_A d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) (k : ℕ) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d) :
    HasLaw (abDegree N_A (scaledPlanarHexLattice d) k b)
      (poissonMeasure (Real.toNNReal (lam_A * ((k : ℝ) * (Real.sqrt 3 / 2 * d ^ 2))))) P_A := by
  simpa only [voronoiAreaLe_volume_scaledPlanarHexLattice hd k hb] using
    hasLaw_abDegree hN hlam (countable_scaledPlanarHexLattice d) k b
      (volume_voronoiCellLe_scaledPlanarHexLattice_ne_top hd k hb)

/-- Point-mass formula for the $k$-connectivity degree of $b \in A_2(d)$ in
`scaledPlanarHexLattice d` ($d > 0$). -/
theorem prob_abDegree_scaledPlanarHexLattice_eq {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure (EuclideanSpace ℝ (Fin 2))} {lam_A d : ℝ} (hd : 0 < d)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam : 0 ≤ lam_A) (k : ℕ) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ scaledPlanarHexLattice d)
    (n : ℕ) :
    P_A.real {ω | abDegree N_A (scaledPlanarHexLattice d) k b ω = n} =
      (lam_A * ((k : ℝ) * (Real.sqrt 3 / 2 * d ^ 2))) ^ n / n.factorial *
        Real.exp (-(lam_A * ((k : ℝ) * (Real.sqrt 3 / 2 * d ^ 2)))) := by
  simpa only [voronoiAreaLe_volume_scaledPlanarHexLattice hd k hb] using
    prob_abDegree_eq hN hlam (countable_scaledPlanarHexLattice d) k b
      (volume_voronoiCellLe_scaledPlanarHexLattice_ne_top hd k hb) n


end Papers.arxiv_2104_03711

end
