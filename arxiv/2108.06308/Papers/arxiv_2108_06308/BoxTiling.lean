module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.CoverJoin

/-!
# Cover Degree Preliminaries, Box Tiling, and Width Characterization of Mean Dimension

Section 2.3–2.4 topological-dimension and mean-dimension results for continuous
$\mathbb{Z}^k$-actions on compact metric spaces:

1. **Section 2.3 cover-degree and width-dimension lemmas**: closed-cover order equivalence and
   compact-metric compatible-map characterization (Lemma 2.1), subadditivity (Lemma 2.2), and
   $\lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, d) = \dim(X)$.
2. **Multidimensional box tiling and Fekete convergence**: existence of the limit in
   `meanDimCover`, finiteness `meanDimCover ≠ ⊤`, and infimum characterizations over cubes
   $[-N, N]^k$ and anisotropic boxes $[-N, N]^{k - 1} \times [-M, M]$.
3. **Dynamical width-dimension characterizations and finite-dimensional vanishing**: equality of
   `meanDim k X` with the $\varepsilon \to 0^+$ limit of both `liminf` and `limsup` of
   $\mathrm{Widim}_\varepsilon(X, d^T_{[-N, N]^k}) / (2N + 1)^k$, and `meanDim k X = 0` when
   `HasFiniteCoveringDim X`.

## Main declarations

- `Papers.arxiv_2108_06308.coverDeg_eq_sInf_isClosed_paper`,
  `Papers.arxiv_2108_06308.exists_isClosed_refinement_coverOrd_eq_coverDeg_paper`,
  `Papers.arxiv_2108_06308.coverDeg_le_iff_exists_compactMetric_isCoverCompatible_paper`,
  `Papers.arxiv_2108_06308.coverDeg_le_iff_exists_compactMetric_coveringDim_eq_paper`,
  `Papers.arxiv_2108_06308.coverDeg_coverJoin_le_paper`,
  `Papers.arxiv_2108_06308.tendsto_widim_nhds_of_coveringDim_eq_paper`,
  `Papers.arxiv_2108_06308.tendsto_widim_atTop_of_coveringDim_eq_top_paper`,
  `Papers.arxiv_2108_06308.iSup_widim_eq_coveringDim_paper`.
- `Papers.arxiv_2108_06308.tendsto_coverDeg_intCube_div`,
  `Papers.arxiv_2108_06308.meanDimCover_ne_top`,
  `Papers.arxiv_2108_06308.meanDimCover_eq_iInf_intCube`,
  `Papers.arxiv_2108_06308.meanDimCover_eq_iInf_intBox`.
- `Papers.arxiv_2108_06308.iSup_liminf_dynWidim_div_eq_iSup_liminf_coverDeg_div`,
  `Papers.arxiv_2108_06308.meanDim_eq_widim_limit`,
  `Papers.arxiv_2108_06308.tendsto_liminf_dynWidim_intCube_nhdsGT`,
  `Papers.arxiv_2108_06308.tendsto_limsup_dynWidim_intCube_nhdsGT`,
  `Papers.arxiv_2108_06308.meanDim_eq_zero_of_hasFiniteCoveringDim`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Sections 2.3–2.4
& Section 3, lines 148–167 and 215–222):

- Lemma 2.1 (lines 150–154):
  `coverDeg_eq_sInf_isClosed_paper`, `exists_isClosed_refinement_coverOrd_eq_coverDeg_paper`,
  `coverDeg_le_iff_exists_compactMetric_isCoverCompatible_paper`,
  `coverDeg_le_iff_exists_compactMetric_coveringDim_eq_paper`.
- Lemma 2.2 (line 156): `coverDeg_coverJoin_le_paper`.
- Width-dimension limit (line 158): `tendsto_widim_nhds_of_coveringDim_eq_paper`,
  `tendsto_widim_atTop_of_coveringDim_eq_top_paper`, `iSup_widim_eq_coveringDim_paper`.
- Subsection 2.4, Equation `(2.1)` (lines 161–167):
  `tendsto_coverDeg_intCube_div`, `meanDimCover_eq_iInf_intCube`, `meanDim_eq_widim_limit`,
  `tendsto_liminf_dynWidim_intCube_nhdsGT`, `tendsto_limsup_dynWidim_intCube_nhdsGT`,
  `meanDim_eq_zero_of_hasFiniteCoveringDim`.
- Anisotropic box infimum identity (lines 215–222): `meanDimCover_eq_iInf_intBox`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section CoverDegreePrelims

/-- **Lemma `lem:orderclosedcover` (1) (infimum form)**: for a finite open cover `α` of a metric
space `X`, `coverDeg α` equals the minimum of `coverOrd β` over all finite closed covers `β` of `X`
refining `α`. -/
theorem coverDeg_eq_sInf_isClosed_paper {X : Type*} [MetricSpace X]
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = Set.univ) :
    TopologicalSpace.coverDeg α =
      sInf {n : ℕ | ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧ (⋃ F ∈ β, F) = Set.univ ∧
        TopologicalSpace.Refines β α ∧ TopologicalSpace.coverOrd β ≤ n} :=
  TopologicalSpace.coverDeg_eq_sInf_isClosed hαo hαc

/-- **Lemma `lem:orderclosedcover` (1) (attainment form)**: for every finite open cover `α` of a
metric space `X`, there exists a finite closed cover `β` of `X` refining `α` with
`coverOrd β = coverDeg α`. -/
theorem exists_isClosed_refinement_coverOrd_eq_coverDeg_paper {X : Type*} [MetricSpace X]
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = Set.univ) :
    ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧ (⋃ F ∈ β, F) = Set.univ ∧
      TopologicalSpace.Refines β α ∧ TopologicalSpace.coverOrd β = TopologicalSpace.coverDeg α :=
  TopologicalSpace.exists_isClosed_refinement_coverOrd_eq_coverDeg hαo hαc

/-- **Lemma `lem:orderclosedcover` (2) (`HasCoveringDimLE` form)**: for a finite open cover `α` of
a metric space `X`, `coverDeg α ≤ l` iff there exist a compact metric space `P` of covering
dimension `≤ l` and a continuous `α`-compatible map `f : X → P`. -/
theorem coverDeg_le_iff_exists_compactMetric_isCoverCompatible_paper {X : Type*} [MetricSpace X]
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = Set.univ) {l : ℕ} :
    TopologicalSpace.coverDeg α ≤ l ↔
      ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P),
        HasCoveringDimLE P l ∧
          ∃ f : X → P, Continuous f ∧ TopologicalSpace.IsCoverCompatible α f :=
  TopologicalSpace.coverDeg_le_iff_exists_compactMetric_isCoverCompatible hαo hαc

/-- **Lemma `lem:orderclosedcover` (2) (exact-dimension form)**: for a finite open cover `α` of a
nonempty metric space `X`, `coverDeg α ≤ l` iff there exist a compact metric space `P` with
`coveringDim P = l` and a continuous `α`-compatible map `f : X → P`. -/
theorem coverDeg_le_iff_exists_compactMetric_coveringDim_eq_paper {X : Type*} [MetricSpace X]
    [Nonempty X] {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U)
    (hαc : (⋃ U ∈ α, U) = Set.univ) {l : ℕ} :
    TopologicalSpace.coverDeg α ≤ l ↔
      ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P),
        coveringDim P = l ∧
          ∃ f : X → P, Continuous f ∧ TopologicalSpace.IsCoverCompatible α f :=
  TopologicalSpace.coverDeg_le_iff_exists_compactMetric_coveringDim_eq hαo hαc

/-- **Lemma `lem:subadditivedegree`**: for finite open covers `𝒰` and `𝒱` of a metric space `X`,
`coverDeg (coverJoin 𝒰 𝒱) ≤ coverDeg 𝒰 + coverDeg 𝒱`. -/
theorem coverDeg_coverJoin_le_paper {X : Type*} [MetricSpace X]
    {𝒰 𝒱 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ)
    (h𝒱o : ∀ V ∈ 𝒱, IsOpen V) (h𝒱c : (⋃ V ∈ 𝒱, V) = Set.univ) :
    TopologicalSpace.coverDeg (TopologicalSpace.coverJoin 𝒰 𝒱) ≤
      TopologicalSpace.coverDeg 𝒰 + TopologicalSpace.coverDeg 𝒱 :=
  TopologicalSpace.coverDeg_coverJoin_le h𝒰o h𝒰c h𝒱o h𝒱c

/-- Small-scale limit $\lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, d) = \dim(X)$ in the
finite-dimensional case `coveringDim X = n`. -/
theorem tendsto_widim_nhds_of_coveringDim_eq_paper {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (hdim : coveringDim X = n) :
    Filter.Tendsto (fun ε ↦ PaperLib.Metric.widthDim X ε) (𝓝[>] (0 : ℝ)) (𝓝 n) :=
  PaperLib.Metric.tendsto_widthDim_nhds_of_coveringDim_eq hdim

/-- Small-scale divergence $\lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, d) = +\infty$
when `coveringDim X = ⊤`. -/
theorem tendsto_widim_atTop_of_coveringDim_eq_top_paper {X : Type*} [MetricSpace X] [CompactSpace X]
    (htop : coveringDim X = ⊤) :
    Filter.Tendsto (fun ε ↦ PaperLib.Metric.widthDim X ε) (𝓝[>] (0 : ℝ)) Filter.atTop :=
  PaperLib.Metric.tendsto_widthDim_atTop_of_coveringDim_eq_top htop

/-- Unified identity $\sup_{\varepsilon > 0} \mathrm{Widim}_\varepsilon(X, d) = \dim(X)$ on any
nonempty compact metric space `X`. -/
theorem iSup_widim_eq_coveringDim_paper (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (⨆ ε : Set.Ioi (0 : ℝ), ((PaperLib.Metric.widthDim X ε.1 : ℕ) : WithBot ℕ∞)) =
      coveringDim X :=
  PaperLib.Metric.iSup_widthDim_eq_coveringDim X

end CoverDegreePrelims

section BoxTilingAndMeanDim

private def piIntBox {k : ℕ} (A : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (-(A j : ℤ)) (A j)

private lemma card_piIntBox {k : ℕ} (A : Fin k → ℕ) :
    (piIntBox A).card = ∏ j : Fin k, (2 * A j + 1) := by
  rw [piIntBox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  omega

private lemma intCube_eq_piIntBox (k N : ℕ) :
    Dynamics.intCube k N = piIntBox (fun _ ↦ N) := by
  ext u
  rw [Dynamics.mem_intCube_iff, piIntBox, Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ Finset.mem_Icc.symm

private lemma intBox_eq_piIntBox {k : ℕ} (i : Fin k) (N M : ℕ) :
    intBox k i N M = piIntBox (fun j ↦ if j = i then M else N) := by
  ext u
  rw [mem_intBox_iff, piIntBox, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hi, hne⟩ j
    by_cases hj : j = i
    · subst hj; simpa using Finset.mem_Icc.mpr hi
    · simpa [hj] using Finset.mem_Icc.mpr (hne j hj)
  · intro h
    refine ⟨Finset.mem_Icc.mp (by simpa using h i), fun j hj ↦ ?_⟩
    exact Finset.mem_Icc.mp (by simpa [hj] using h j)

private lemma icc_subset_biUnion_icc_image (a b : ℕ) :
    Finset.Icc (-(a : ℤ)) a ⊆
      (Finset.range ((2 * a + (2 * b + 1)) / (2 * b + 1))).biUnion fun t ↦
        (Finset.Icc (-(b : ℤ)) b).image
          fun w ↦ w + (-(a : ℤ) + (b : ℤ) + (t : ℤ) * ((2 * b + 1 : ℕ) : ℤ)) := by
  intro z hz
  obtain ⟨hza_lo, hza_hi⟩ := Finset.mem_Icc.mp hz
  let L : ℕ := 2 * b + 1
  let m : ℕ := (2 * a + L) / L
  have hL_pos : 0 < L := by dsimp [L]; omega
  let d : ℕ := (z + a).toNat
  have hd_cast : (d : ℤ) = z + a := Int.toNat_of_nonneg (by omega)
  have hd_le : d ≤ 2 * a := by omega
  have hmod_lt : (2 * a + L) % L < L := Nat.mod_lt _ hL_pos
  have hmL_gt : 2 * a < m * L := by
    have hmL : m * L + (2 * a + L) % L = 2 * a + L := Nat.div_add_mod' (2 * a + L) L
    have hmod' : (2 * a + L) % L < 2 * b + 1 := hmod_lt
    omega
  have hd_lt_mul : d < L * m := by rw [mul_comm]; omega
  have ht_lt : d / L < m := Nat.div_lt_of_lt_mul hd_lt_mul
  let t : ℕ := d / L
  let w : ℤ := ((d % L : ℕ) : ℤ) - (b : ℤ)
  have hrem_lt : d % L < 2 * b + 1 := by
    have h := Nat.mod_lt d hL_pos
    dsimp [L] at h
    exact h
  have hw_mem : w ∈ Finset.Icc (-(b : ℤ)) b := by
    rw [Finset.mem_Icc]
    dsimp [w]
    omega
  refine Finset.mem_biUnion.mpr
    ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨w, hw_mem, ?_⟩⟩
  have hdiv_int : ((t : ℤ) * ((2 * b + 1 : ℕ) : ℤ)) + ((d % L : ℕ) : ℤ) = (d : ℤ) := by
    have h1 := Nat.div_add_mod d L
    have h2 : ((d / L) * L + d % L : ℤ) = (d : ℤ) := by
      exact_mod_cast (by linarith : (d / L) * L + d % L = d)
    dsimp [t, L] at h2 ⊢
    exact h2
  dsimp [w]
  push_cast at hdiv_int ⊢
  linarith [hd_cast, hdiv_int]

private lemma piIntBox_subset_biUnion_image {k : ℕ} (A B : Fin k → ℕ) :
    let L : Fin k → ℕ := fun j ↦ 2 * B j + 1
    let m : Fin k → ℕ := fun j ↦ (2 * A j + L j) / L j
    let T : Finset (Fin k → ℕ) := Fintype.piFinset fun j ↦ Finset.range (m j)
    let shift : (Fin k → ℕ) → (Fin k → ℤ) := fun t j ↦
      -(A j : ℤ) + (B j : ℤ) + (t j : ℤ) * (L j : ℤ)
    piIntBox A ⊆ T.biUnion fun t ↦ (piIntBox B).image (· + shift t) := by
  intro L m T shift u hu
  rw [piIntBox, Fintype.mem_piFinset] at hu
  have hex : ∀ j : Fin k, ∃ t ∈ Finset.range (m j), ∃ w ∈ Finset.Icc (-(B j : ℤ)) (B j),
      w + (-(A j : ℤ) + (B j : ℤ) + (t : ℤ) * (L j : ℤ)) = u j := fun j ↦ by
    have hz := Finset.mem_biUnion.mp (icc_subset_biUnion_icc_image (A j) (B j) (hu j))
    obtain ⟨t, ht, hw⟩ := hz
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hw
    exact ⟨t, ht, w, hw_mem, hw_eq⟩
  choose t ht w hw_mem hweq using hex
  refine Finset.mem_biUnion.mpr ⟨t, (Fintype.mem_piFinset.mpr ht), ?_⟩
  refine Finset.mem_image.mpr ⟨w, (Fintype.mem_piFinset.mpr hw_mem), ?_⟩
  ext j
  exact hweq j

private lemma coverDeg_dynCoverJoin_piIntBox_le {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (A B : Fin k → ℕ) {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox A) 𝒰) : ℝ) / ((piIntBox A).card : ℝ) ≤
      (∏ j : Fin k, (1 + ((2 * B j + 1 : ℕ) : ℝ) / ((2 * A j + 1 : ℕ) : ℝ))) *
        ((TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) /
          ((piIntBox B).card : ℝ)) := by
  let L : Fin k → ℕ := fun j ↦ 2 * B j + 1
  let m : Fin k → ℕ := fun j ↦ (2 * A j + L j) / L j
  let T : Finset (Fin k → ℕ) := Fintype.piFinset fun j ↦ Finset.range (m j)
  let shift : (Fin k → ℕ) → (Fin k → ℤ) := fun t j ↦
    -(A j : ℤ) + (B j : ℤ) + (t j : ℤ) * (L j : ℤ)
  have hsub := piIntBox_subset_biUnion_image A B
  have hdeg_le :
      TopologicalSpace.coverDeg (dynCoverJoin (piIntBox A) 𝒰) ≤
        (∏ j : Fin k, m j) * TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) := by
    calc
      TopologicalSpace.coverDeg (dynCoverJoin (piIntBox A) 𝒰)
          ≤ TopologicalSpace.coverDeg
              (dynCoverJoin (T.biUnion fun t ↦ (piIntBox B).image (· + shift t)) 𝒰) :=
            coverDeg_dynCoverJoin_subset_le hsub h𝒰o h𝒰c
      _ ≤ ∑ t ∈ T, TopologicalSpace.coverDeg
              (dynCoverJoin ((piIntBox B).image (· + shift t)) 𝒰) :=
            coverDeg_dynCoverJoin_biUnion_le T _ h𝒰o h𝒰c
      _ = ∑ _t ∈ T, TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) :=
            Finset.sum_congr rfl fun t _ ↦ coverDeg_dynCoverJoin_translate (piIntBox B) (shift t) 𝒰
      _ = T.card * TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (∏ j : Fin k, m j) * TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) := by
            rw [Fintype.card_piFinset]
            simp [Finset.card_range]
  have hdeg_real :
      (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox A) 𝒰) : ℝ) ≤
        (∏ j : Fin k, (m j : ℝ)) *
          (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) := by
    exact_mod_cast hdeg_le
  have hcardA_pos : (0 : ℝ) < (piIntBox A).card := by
    rw [card_piIntBox]
    exact_mod_cast Finset.prod_pos fun j _ ↦ show 0 < 2 * A j + 1 by omega
  have hcardB_pos : (0 : ℝ) < (piIntBox B).card := by
    rw [card_piIntBox]
    exact_mod_cast Finset.prod_pos fun j _ ↦ show 0 < 2 * B j + 1 by omega
  have hterm_le : ∀ j : Fin k,
      ((m j : ℝ) * ((L j : ℕ) : ℝ)) / ((2 * A j + 1 : ℕ) : ℝ) ≤
        1 + ((L j : ℕ) : ℝ) / ((2 * A j + 1 : ℕ) : ℝ) := fun j ↦ by
    have hA_pos : (0 : ℝ) < ((2 * A j + 1 : ℕ) : ℝ) := by positivity
    have hmul_nat : m j * L j ≤ (2 * A j + 1) + L j :=
      (Nat.div_mul_le_self (2 * A j + L j) (L j)).trans (by omega)
    have hmul_real : (m j : ℝ) * ((L j : ℕ) : ℝ) ≤
        ((2 * A j + 1 : ℕ) : ℝ) + ((L j : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    rw [div_le_iff₀ hA_pos, add_mul, one_mul, div_mul_cancel₀ _ hA_pos.ne']
    exact hmul_real
  have hprod_le :
      (∏ j : Fin k, ((m j : ℝ) * ((L j : ℕ) : ℝ)) / ((2 * A j + 1 : ℕ) : ℝ)) ≤
        ∏ j : Fin k, (1 + ((L j : ℕ) : ℝ) / ((2 * A j + 1 : ℕ) : ℝ)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ hterm_le j
  have hprod_eq :
      (∏ j : Fin k, ((m j : ℝ) * ((L j : ℕ) : ℝ)) / ((2 * A j + 1 : ℕ) : ℝ)) =
        ((∏ j : Fin k, (m j : ℝ)) * ((piIntBox B).card : ℝ)) / ((piIntBox A).card : ℝ) := by
    rw [card_piIntBox, card_piIntBox]
    dsimp only [L]
    push_cast
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  calc
    (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox A) 𝒰) : ℝ) / ((piIntBox A).card : ℝ)
        ≤ ((∏ j : Fin k, (m j : ℝ)) *
            (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ)) /
              ((piIntBox A).card : ℝ) :=
          div_le_div_of_nonneg_right hdeg_real hcardA_pos.le
    _ = (((∏ j : Fin k, (m j : ℝ)) * ((piIntBox B).card : ℝ)) / ((piIntBox A).card : ℝ)) *
          ((TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) /
            ((piIntBox B).card : ℝ)) := by
          field_simp [hcardA_pos.ne', hcardB_pos.ne']
    _ = (∏ j : Fin k, ((m j : ℝ) * ((L j : ℕ) : ℝ)) / ((2 * A j + 1 : ℕ) : ℝ)) *
          ((TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) /
            ((piIntBox B).card : ℝ)) := by
          rw [hprod_eq]
    _ ≤ (∏ j : Fin k, (1 + ((L j : ℕ) : ℝ) / ((2 * A j + 1 : ℕ) : ℝ))) *
          ((TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) /
            ((piIntBox B).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)

private lemma tendsto_coverDeg_intCube_div_real {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    let a : ℕ → ℝ := fun N ↦
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) /
        (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ)
    Filter.Tendsto a Filter.atTop (𝓝 (sInf (Set.range a))) := by
  intro a
  have ha_nonneg : ∀ N, 0 ≤ a N := fun N ↦ by dsimp [a]; positivity
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨N, rfl⟩; exact ha_nonneg N⟩
  let L : ℝ := sInf (Set.range a)
  have hL_le : ∀ N, L ≤ a N := fun N ↦ csInf_le hbdd ⟨N, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨N₀, rfl⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty a) (by linarith : L < L + ε / 2)
  have hlim_fac :
      Filter.Tendsto
        (fun N : ℕ ↦
          (1 + ((2 * N₀ + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ k * a N₀)
        Filter.atTop (𝓝 ((1 + 0) ^ k * a N₀)) := by
    refine Filter.Tendsto.mul (Filter.Tendsto.pow ?_ k) tendsto_const_nhds
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    have h2N : Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    refine h2N.congr fun N ↦ by push_cast; rfl
  rw [add_zero, one_pow, one_mul] at hlim_fac
  have hev : ∀ᶠ N in Filter.atTop,
      (1 + ((2 * N₀ + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ k * a N₀ < L + ε :=
    hlim_fac.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun N hNM ↦ ?_⟩
  have hbox := coverDeg_dynCoverJoin_piIntBox_le (k := k) (fun _ : Fin k ↦ N)
    (fun _ : Fin k ↦ N₀) h𝒰o h𝒰c
  have hcard_eq : ∀ n : ℕ, (piIntBox (fun _ : Fin k ↦ n)).card = (2 * n + 1) ^ k := fun n ↦ by
    rw [card_piIntBox, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha_le : a N ≤ (1 + ((2 * N₀ + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ k * a N₀ := by
    simpa [a, ← intCube_eq_piIntBox, hcard_eq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hbox
  have hN_lt : a N < L + ε := ha_le.trans_lt (hM N hNM)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hL_le N], by linarith⟩

private lemma ofReal_div_natCast_pow {k : ℕ} (d n : ℕ) (hn : n ≠ 0) :
    ENNReal.ofReal ((d : ℝ) / ((n ^ k : ℕ) : ℝ)) = (d : ℝ≥0∞) / ((n : ℝ≥0∞) ^ k) := by
  have hpow_ne : (n ^ k : ℕ) ≠ 0 := pow_ne_zero k hn
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hpow_ne),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_pow]

private lemma meanDimCover_eq_ofReal_sInf {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    let a : ℕ → ℝ := fun N ↦
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) /
        (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ)
    meanDimCover k X 𝒰 = ENNReal.ofReal (sInf (Set.range a)) := by
  intro a
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_coverDeg_intCube_div_real (k := k) h𝒰o h𝒰c)
  have heq :
      (fun N : ℕ ↦
        (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞)) =
        fun N : ℕ ↦ ENNReal.ofReal (a N) := by
    ext N; exact (ofReal_div_natCast_pow _ (2 * N + 1) (by omega)).symm
  rw [meanDimCover_def, heq]
  exact ht.liminf_eq

/-- Existence of the limit defining `meanDimCover k X 𝒰`: for any continuous `ℤ^k`-action on a
pseudometric space `X` and any finite open cover `𝒰`, the sequence
`coverDeg (dynCoverJoin (intCube k N) 𝒰) / (2N + 1)^k` converges in `ℝ≥0∞` to
`meanDimCover k X 𝒰`. -/
theorem tendsto_coverDeg_intCube_div {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
      Filter.atTop (𝓝 (meanDimCover k X 𝒰)) := by
  let a : ℕ → ℝ := fun N ↦
    (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) /
      (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ)
  have htend_enn := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_coverDeg_intCube_div_real (k := k) h𝒰o h𝒰c)
  have heq :
      (fun N : ℕ ↦
        (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞)) =
        fun N : ℕ ↦ ENNReal.ofReal (a N) := by
    ext N; exact (ofReal_div_natCast_pow _ (2 * N + 1) (by omega)).symm
  rw [heq, meanDimCover_eq_ofReal_sInf (k := k) h𝒰o h𝒰c]
  exact htend_enn

/-- For any finite open cover `𝒰`, `meanDimCover k X 𝒰` is finite (`≠ ⊤`). -/
theorem meanDimCover_ne_top {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    meanDimCover k X 𝒰 ≠ ⊤ := by
  rw [meanDimCover_eq_ofReal_sInf (k := k) h𝒰o h𝒰c]
  exact ENNReal.ofReal_ne_top

/-- Infimum formula for `meanDimCover` over all cubes `[-N, N]^k`. -/
theorem meanDimCover_eq_iInf_intCube {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    meanDimCover k X 𝒰 =
      ⨅ N : ℕ,
        (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) := by
  let a : ℕ → ℝ := fun N ↦
    (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ) /
      (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ)
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨N, rfl⟩; dsimp [a]; positivity⟩
  have hlim_eq := meanDimCover_eq_ofReal_sInf (k := k) h𝒰o h𝒰c
  refine le_antisymm ?_ ?_
  · refine le_iInf fun N ↦ ?_
    rw [hlim_eq, ← ofReal_div_natCast_pow _ (2 * N + 1) (by omega)]
    exact ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨N, rfl⟩)
  · refine ge_of_tendsto (tendsto_coverDeg_intCube_div (k := k) h𝒰o h𝒰c)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    exact iInf_le (fun M : ℕ ↦
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k M) 𝒰) : ℝ≥0∞) /
        ((2 * M + 1 : ℕ) ^ k : ℝ≥0∞)) N

/-- Anisotropic box infimum formula for `meanDimCover`: for any coordinate `i : Fin k`,
$\mathrm{mdim}(X, T; \mathcal{U}) = \inf_{N, M \ge 1}
\frac{\mathcal{D}(\bigvee_{n \in [-N, N]^{k - 1} \times [-M, M]} T^n \mathcal{U})}
{(2N + 1)^{k - 1}(2M + 1)}$. -/
theorem meanDimCover_eq_iInf_intBox {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (i : Fin k) {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    meanDimCover k X 𝒰 =
      ⨅ (N : ℕ) (M : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ M),
        (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i N M) 𝒰) : ℝ≥0∞) /
          (((2 * N + 1 : ℕ) ^ (k - 1) * (2 * M + 1 : ℕ) : ℕ) : ℝ≥0∞) := by
  let a : ℕ → ℝ := fun n ↦
    (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k n) 𝒰) : ℝ) /
      (((2 * n + 1 : ℕ) ^ k : ℕ) : ℝ)
  have htend_real := tendsto_coverDeg_intCube_div_real (k := k) h𝒰o h𝒰c
  have htend_enn := tendsto_coverDeg_intCube_div (k := k) h𝒰o h𝒰c
  have hlim_eq := meanDimCover_eq_ofReal_sInf (k := k) h𝒰o h𝒰c
  refine le_antisymm ?_ ?_
  · refine le_iInf fun N ↦ le_iInf fun M ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
    let B : Fin k → ℕ := fun j ↦ if j = i then M else N
    let rhs_real : ℝ :=
      (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i N M) 𝒰) : ℝ) /
        (((2 * N + 1) ^ (k - 1) * (2 * M + 1) : ℕ) : ℝ)
    have hbox_le : ∀ n : ℕ,
        a n ≤ (1 + ((2 * max N M + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ k * rhs_real := by
      intro n
      have h1 := coverDeg_dynCoverJoin_piIntBox_le (k := k) (fun _ : Fin k ↦ n) B h𝒰o h𝒰c
      have hcardA : (piIntBox (fun _ : Fin k ↦ n)).card = (2 * n + 1) ^ k := by
        rw [card_piIntBox, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have ha_eq :
          a n = (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox (fun _ : Fin k ↦ n)) 𝒰) : ℝ) /
            ((piIntBox (fun _ : Fin k ↦ n)).card : ℝ) := by
        dsimp only [a]; rw [intCube_eq_piIntBox, hcardA]
      have hrhs_eq :
          rhs_real = (TopologicalSpace.coverDeg (dynCoverJoin (piIntBox B) 𝒰) : ℝ) /
            ((piIntBox B).card : ℝ) := by
        dsimp only [rhs_real]; rw [← intBox_eq_piIntBox i N M, card_intBox]
      have hprod_bound :
          (∏ j : Fin k, (1 + ((2 * B j + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ))) ≤
            (1 + ((2 * max N M + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ k := by
        calc
          (∏ j : Fin k, (1 + ((2 * B j + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))
              ≤ ∏ _j : Fin k, (1 + ((2 * max N M + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
                gcongr
                dsimp [B]
                split_ifs <;> omega
          _ = (1 + ((2 * max N M + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ k := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ha_eq, hrhs_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right hprod_bound (by positivity))
    have htend_rhs :
        Filter.Tendsto
          (fun n : ℕ ↦
            (1 + ((2 * max N M + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ k * rhs_real)
          Filter.atTop (𝓝 ((1 + 0) ^ k * rhs_real)) := by
      refine Filter.Tendsto.mul (Filter.Tendsto.pow ?_ k) tendsto_const_nhds
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      exact h2n.congr fun n ↦ by push_cast; rfl
    rw [add_zero, one_pow, one_mul] at htend_rhs
    have hle_real : sInf (Set.range a) ≤ rhs_real :=
      le_of_tendsto_of_tendsto htend_real htend_rhs (Filter.Eventually.of_forall hbox_le)
    rw [hlim_eq]
    have hrhs_enn :
        ENNReal.ofReal rhs_real =
          (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i N M) 𝒰) : ℝ≥0∞) /
            (((2 * N + 1 : ℕ) ^ (k - 1) * (2 * M + 1 : ℕ) : ℕ) : ℝ≥0∞) := by
      have hpos : 0 < (2 * N + 1) ^ (k - 1) * (2 * M + 1) :=
        Nat.mul_pos (pow_pos (by omega) _) (by omega)
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [← hrhs_enn]
    exact ENNReal.ofReal_le_ofReal hle_real
  · refine ge_of_tendsto htend_enn ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have h1 :
        (⨅ (a : ℕ) (b : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b),
          (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i a b) 𝒰) : ℝ≥0∞) /
            (((2 * a + 1 : ℕ) ^ (k - 1) * (2 * b + 1 : ℕ) : ℕ) : ℝ≥0∞)) ≤
          (TopologicalSpace.coverDeg (dynCoverJoin (intBox k i N N) 𝒰) : ℝ≥0∞) /
            (((2 * N + 1 : ℕ) ^ (k - 1) * (2 * N + 1 : ℕ) : ℕ) : ℝ≥0∞) :=
      (iInf_le _ N).trans <| (iInf_le _ N).trans <| (iInf_le _ hN).trans (iInf_le _ hN)
    have hpow : (2 * N + 1 : ℕ) ^ (k - 1) * (2 * N + 1 : ℕ) = (2 * N + 1 : ℕ) ^ k := by
      have hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fin.pos i)
      conv_rhs => rw [← hk, pow_succ]
    simpa [intBox_self_eq_intCube, hpow] using h1

/-- General equality between the $\varepsilon \to 0^+$ supremum of `liminf` dynamical width
dimension ratios and the open-cover supremum of `liminf` cover-degree ratios for any sequence of
nonempty symmetric finite subsets $\Omega_N = -\Omega_N \subseteq \mathbb{Z}^k$. -/
theorem iSup_liminf_dynWidim_div_eq_iSup_liminf_coverDeg_div {k : ℕ} {X : Type*}
    [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (Ω : ℕ → Finset (Fin k → ℤ)) (hΩ : ∀ N, (Ω N).Nonempty)
    (hSymm : ∀ N, ∀ n ∈ Ω N, -n ∈ Ω N) (w : ℕ → ℝ≥0∞) :
    (⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.liminf (fun N : ℕ ↦ (dynWidim (X := X) (Ω N) (hΩ N) ε : ℝ≥0∞) / w N)
          Filter.atTop) =
      ⨆ (𝒰 : Finset (Set X)) (_ : (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ),
        Filter.liminf
          (fun N : ℕ ↦ (TopologicalSpace.coverDeg (dynCoverJoin (Ω N) 𝒰) : ℝ≥0∞) / w N)
          Filter.atTop := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨𝒰, h𝒰o, h𝒰c, hmesh⟩ := PaperLib.Metric.exists_finset_openCover_mesh_lt (X := X) hε
    refine le_iSup₂_of_le 𝒰 ⟨h𝒰o, h𝒰c⟩ ?_
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr
      (dynWidim_le_coverDeg_dynCoverJoin_of_coverMesh_lt (hΩ N) (hSymm N) h𝒰o h𝒰c hε hmesh)) _
  · refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
    obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
      (fun U : 𝒰 ↦ h𝒰o U.1 U.2) fun x _ ↦ by
        obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ x)
        exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
    refine le_iSup₂_of_le lam hlam ?_
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr
      (coverDeg_dynCoverJoin_le_widim_of_lebesgue (hΩ N) (hSymm N) h𝒰o h𝒰c hlam fun x ↦
        let ⟨U, hU⟩ := hleb x (Set.mem_univ x); ⟨U.1, U.2, hU⟩)) _

/-- Width-dimension supremum characterization of `meanDim k X`:
$\mathrm{mdim}(X, \mathbb{Z}^k, T) = \sup_{\varepsilon > 0} \liminf_{N \to \infty}
\frac{\mathrm{Widim}_\varepsilon(X, d^T_{[-N, N]^k})}{(2N + 1)^k}$. -/
theorem meanDim_eq_widim_limit (k : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] :
    meanDim k X =
      ⨆ (ε : ℝ) (_ : 0 < ε),
        Filter.liminf
          (fun N : ℕ ↦
            (dynWidim (X := X) (Dynamics.intCube k N) (intCube_nonempty k N) ε : ℝ≥0∞) /
              ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
          Filter.atTop := by
  rw [meanDim_def]
  simp_rw [meanDimCover_def]
  exact (iSup_liminf_dynWidim_div_eq_iSup_liminf_coverDeg_div (X := X) (Dynamics.intCube k)
    (intCube_nonempty k) (fun _ _ hn ↦ neg_mem_intCube hn)
    (fun N ↦ ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))).symm

private lemma tendsto_nhdsGT_iSup_of_antitone (g : ℝ → ℝ≥0∞)
    (hanti : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → g ε₂ ≤ g ε₁) :
    Filter.Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), g ε)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hgt⟩ := lt_iSup_iff.mp ha
    obtain ⟨hpos, hlt⟩ := lt_iSup_iff.mp hgt
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) fun ε ⟨hε_pos, hε_lt⟩ ↦
      hlt.trans_le (hanti hε_pos hε_lt.le)
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (le_iSup₂ (f := fun δ _ ↦ g δ) ε hε).trans_lt hb

/-- Small-scale limit $\lim_{\varepsilon \to 0^+} \liminf_{N \to \infty}
\frac{\mathrm{Widim}_\varepsilon(X, d^T_{[-N, N]^k})}{(2N + 1)^k} = \mathrm{mdim}(X, \mathbb{Z}^k,
T)$. -/
theorem tendsto_liminf_dynWidim_intCube_nhdsGT (k : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] :
    Filter.Tendsto
      (fun ε : ℝ ↦
        Filter.liminf
          (fun N : ℕ ↦
            (dynWidim (X := X) (Dynamics.intCube k N) (intCube_nonempty k N) ε : ℝ≥0∞) /
              ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
          Filter.atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 (meanDim k X)) := by
  rw [meanDim_eq_widim_limit]
  exact tendsto_nhdsGT_iSup_of_antitone _ fun hε₁ hle ↦
    Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦
      ENNReal.div_le_div_right (Nat.cast_le.mpr
        (dynWidim_antitone (Dynamics.intCube k N) (intCube_nonempty k N) hε₁ hle)) _)

/-- Small-scale limit $\lim_{\varepsilon \to 0^+} \limsup_{N \to \infty}
\frac{\mathrm{Widim}_\varepsilon(X, d^T_{[-N, N]^k})}{(2N + 1)^k} = \mathrm{mdim}(X, \mathbb{Z}^k,
T)$. -/
theorem tendsto_limsup_dynWidim_intCube_nhdsGT (k : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] :
    Filter.Tendsto
      (fun ε : ℝ ↦
        Filter.limsup
          (fun N : ℕ ↦
            (dynWidim (X := X) (Dynamics.intCube k N) (intCube_nonempty k N) ε : ℝ≥0∞) /
              ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))
          Filter.atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 (meanDim k X)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_liminf_dynWidim_intCube_nhdsGT k X) tendsto_const_nhds
    (Filter.Eventually.of_forall fun _ ↦ Filter.liminf_le_limsup) ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
  obtain ⟨𝒰, h𝒰o, h𝒰c, hmesh⟩ := PaperLib.Metric.exists_finset_openCover_mesh_lt (X := X) hε
  have hle : ∀ N : ℕ,
      (dynWidim (X := X) (Dynamics.intCube k N) (intCube_nonempty k N) ε : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) ≤
        (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) := fun N ↦
    ENNReal.div_le_div_right (Nat.cast_le.mpr
      (dynWidim_le_coverDeg_dynCoverJoin_of_coverMesh_lt (intCube_nonempty k N)
        (fun _ hn ↦ neg_mem_intCube hn) h𝒰o h𝒰c hε hmesh)) _
  exact ((Filter.limsup_le_limsup (Filter.Eventually.of_forall hle)).trans_eq
    (tendsto_coverDeg_intCube_div h𝒰o h𝒰c).limsup_eq).trans
    (le_iSup₂ (f := fun W _ ↦ meanDimCover k X W) 𝒰 ⟨h𝒰o, h𝒰c⟩)

/-- For $k \ge 1$ and finite $c \neq \top$, $c / (2N + 1)^k \to 0$ in `ℝ≥0∞` as $N \to \infty$. -/
theorem tendsto_div_two_mul_add_one_pow_zero {k : ℕ} (hk : 1 ≤ k) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
  have h2N : Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  have hpow :
      Filter.Tendsto (fun N : ℕ ↦ (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) h2N
    push_cast
    exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by omega)
  have hinv_real :
      Filter.Tendsto (fun N : ℕ ↦ ((((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hinv_enn :
      Filter.Tendsto (fun N : ℕ ↦ (((2 * N + 1 : ℕ) ^ k : ℝ≥0∞))⁻¹) Filter.atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hinv_real
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hpos : (0 : ℝ) < (((2 * N + 1 : ℕ) ^ k : ℕ) : ℝ) := by positivity
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast, Nat.cast_pow]
  simpa [div_eq_mul_inv, mul_zero] using ENNReal.Tendsto.const_mul hinv_enn (Or.inr hc)

/-- Every continuous $\mathbb{Z}^k$-action ($k \ge 1$) on a space with finite covering dimension
has zero mean dimension. -/
theorem meanDim_eq_zero_of_hasFiniteCoveringDim {k : ℕ} (hk : 1 ≤ k) {X : Type*}
    [TopologicalSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (hdim : HasFiniteCoveringDim X) :
    meanDim k X = 0 := by
  obtain ⟨d, hd⟩ := hdim
  rw [meanDim_def]
  refine iSup₂_eq_bot.mpr fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
  rw [meanDimCover_def]
  have hle : ∀ N : ℕ,
      (TopologicalSpace.coverDeg (dynCoverJoin (Dynamics.intCube k N) 𝒰) : ℝ≥0∞) /
          ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) ≤
        (d : ℝ≥0∞) / ((2 * N + 1 : ℕ) ^ k : ℝ≥0∞) := fun N ↦
    ENNReal.div_le_div_right (Nat.cast_le.mpr (TopologicalSpace.coverDeg_le_of_hasCoveringDimLE hd
      (isOpen_mem_dynCoverJoin _ h𝒰o) (biUnion_dynCoverJoin_eq_univ _ h𝒰c))) _
  have htend := tendsto_div_two_mul_add_one_pow_zero hk (ENNReal.natCast_ne_top d)
  exact le_bot_iff.mp ((Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)).trans_eq
    htend.liminf_eq)

end BoxTilingAndMeanDim

end Papers.arxiv_2108_06308
