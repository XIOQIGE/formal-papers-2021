module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Mikula, Michal Kollar, Aneta A.
   Ozvat, Martin Ambroz, Lucia Cahojova, Ivan Jarolimek, Jozef Sibik, Maria Sibikova, "Natural
   Numerical Networks for Natura 2000 habitats classification by satellite images",
   arXiv:2108.04327, https://arxiv.org/abs/2108.04327. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Whitening.PCAOptimality
public import Papers.arxiv_2108_04327.StoppingAndRelevancy

/-!
# Natural Numerical Networks: Spectral Feature Pipeline, PCA Scaling, and Relevancy Maps

Formalization of Sections 2.3–2.5 and 3.1 of Mikula et al. (`arXiv:2108.04327`) in Lean with
standard axioms: integer boundary reflection padding, Chebyshev pixel squares, Sentinel-2 NDVI
channel construction, 72-dimensional patch summary statistics, empirical covariance PCA
dimensionality reduction with variance-capture optimality, coordinatewise `[0, 1]^2` min-max
scaling, per-cluster and multi-scale relevancy maps, leave-one-out parameter grid tuning,
unclassifiable region topology optimization, Table 2 numerical accuracy verification, shrunk
interior mean relevancy, and an end-to-end `4 × 4` multi-band pipeline witness.

## Main declarations

- Image, reflection, Chebyshev squares, NDVI (§2.3): `reflectIndex`, `reflectPixel`,
  `chebyshevSquare`, `mem_chebyshevSquare_iff`, `card_chebyshevSquare`, `ndvi`, `ndvi_mem_Icc`,
  `appendNdviPixel`, `appendNdviChannel`.
- Window stats & 72-D features (§2.3): `patchValues`, `windowMean`, `windowStdDev`, `windowMin`,
  `windowMax`, `windowMin_le_windowMean`, `windowMean_le_windowMax`, `windowStdDev_eq_zero_iff`,
  `windowStat`, `featureVec`, `featureVec72`, `sentinelFeatureVec72`.
- PCA & `[0, 1]^2` scaling (§2.3, §2.5): `sampleMeanVec`, `sampleCovMatrix`,
  `isSymm_sampleCovMatrix`, `isHermitian_sampleCovMatrix`, `posSemidef_sampleCovMatrix`,
  `exists_pcaProjection`, `linearProject`, `pcaTransform`, `pcaProject2D`,
  `pcaProject2D_variance_optimal`, `scaleCoord01`, `boxMin2D`, `boxMax2D`, `normalizeBox2D`,
  `normalizeBox2D_mem_Icc`, `normalizeBox2D_attains_zero_one`, `normalizeBox2D_affine_invariant`.
- Relevancy maps, LOO tuning, shrunk interior (§2.4–2.5, §3.1): `relevancyMapValue`,
  `relevancyMapValue_mem_Icc`, `relevancyMapValue_eq_zero_of_ne`, `radii345`, `finalRelevancyMap`,
  `finalRelevancyMap_mem_Icc`, `IsUnclassifiable`, `IsLooCorrect`, `IsLooIncorrect`,
  `loo_partition_card_eq`, `looCorrectCount`, `looSuccessRate`, `exists_max_looCorrectCount`,
  `kGrid`, `deltaGrid`, `paramGrid2D`, `card_paramGrid2D`,
  `looSuccessRate_lt_of_ssubset_not_correct`, `table2_lds125_spec`, `table2_lds125adj_spec`,
  `table2_lds118_spec`, `table2_successRate_strictMono`, `shrunkInterior`,
  `chebyshevSquare_subset_of_mem_shrunkInterior`, `interiorMeanRelevancy`.
- End-to-end witness: `witnessImg17`, `witness_end_to_end_pipeline`.

## Source correspondence (`NatNets.tex`, `arXiv:2108.04327`)

- §2.3 Channels, NDVI, 72-D stats (lines 369–386): `chebyshevSquare`, `ndvi`,
  `appendNdviChannel`, `windowMean`, `windowStdDev`, `windowMin`, `windowMax`, `featureVec72`.
- §2.4 Reflection & relevancy maps `` (lines 388–398): `reflectIndex`,
  `reflectPixel`, `relevancyMapValue`.
- §2.5 PCA, `[0, 1]^2` scaling, LOO grid, ``, `` (lines
  400–445): `sampleCovMatrix`, `exists_pcaProjection`, `pcaProject2D`,
  `pcaProject2D_variance_optimal`, `normalizeBox2D`, `IsLooCorrect`, `looCorrectCount`,
  `looSuccessRate`, `paramGrid2D`, `IsUnclassifiable`, `looSuccessRate_lt_of_ssubset_not_correct`,
  `table2_lds125_spec`, `table2_lds125adj_spec`, `table2_lds118_spec`.
- §3.1 Multi-scale map `` & shrunk interior (lines 447–516): `radii345`,
  `finalRelevancyMap`, `shrunkInterior`, `interiorMeanRelevancy`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2108_04327

/-! ### Image Grid, Reflection Padding, Chebyshev Squares, and NDVI (§2.3–2.4) -/

section ImageGridAndNDVI

/-- Half-sample symmetric boundary reflection mapping any integer index `i : ℤ` into `Fin n`
for a nonempty range (`[NeZero n]`), acting as the identity on `[0, n)` and reflecting across
`-1/2` (`-1 ↦ 0`) and `n - 1/2` (`n ↦ n - 1`) with period `2 * n`. -/
def reflectIndex (n : ℕ) [NeZero n] (i : ℤ) : Fin n :=
  let m : ℕ := (i % (2 * (n : ℤ))).toNat
  if h : m < n then ⟨m, h⟩ else ⟨2 * n - 1 - m, by
    have hn := NeZero.pos n; have h2n : (0 : ℤ) < 2 * n := by omega
    have h0 := Int.emod_nonneg i h2n.ne'; have h1 := Int.emod_lt_of_pos i h2n
    have hm : (m : ℤ) = i % (2 * (n : ℤ)) := Int.toNat_of_nonneg h0
    omega⟩

lemma val_reflectIndex (n : ℕ) [NeZero n] (i : ℤ) : (reflectIndex n i).1 =
    let m := (i % (2 * (n : ℤ))).toNat; if m < n then m else 2 * n - 1 - m := by
  dsimp only [reflectIndex]; split_ifs <;> rfl

/-- In-bounds identity: for `i < n`, `reflectIndex n (i : ℤ) = ⟨i, hi⟩`. -/
@[simp, grind =] theorem reflectIndex_coe {n : ℕ} [NeZero n] {i : ℕ} (hi : i < n) :
    reflectIndex n (i : ℤ) = ⟨i, hi⟩ := by
  ext; rw [val_reflectIndex]
  have hm : ((i : ℤ) % (2 * (n : ℤ))).toNat = i := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg i) (by omega), Int.toNat_natCast]
  dsimp only; split_ifs with h <;> [exact hm; exact absurd (hm.symm ▸ hi) h]

/-- Reflection symmetry across `-1/2`: `reflectIndex n (-1 - i) = reflectIndex n i`. -/
theorem reflectIndex_neg_sub_one (n : ℕ) [NeZero n] (i : ℤ) :
    reflectIndex n (-1 - i) = reflectIndex n i := by
  have hn := NeZero.pos n; have h2n : (0 : ℤ) < 2 * n := by omega
  have hi0 := Int.emod_nonneg i h2n.ne'; have hi1 := Int.emod_lt_of_pos i h2n
  have hmod : (-1 - i) % (2 * (n : ℤ)) = 2 * n - 1 - i % (2 * (n : ℤ)) := by
    have hq : -1 - i = (2 * (n : ℤ) - 1 - i % (2 * (n : ℤ))) +
        (-1 - i / (2 * (n : ℤ))) * (2 * (n : ℤ)) := by rw [Int.emod_def]; ring
    rw [hq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hm' : ((-1 - i) % (2 * (n : ℤ))).toNat = 2 * n - 1 - (i % (2 * (n : ℤ))).toNat := by
    rw [hmod]; omega
  ext; rw [val_reflectIndex, val_reflectIndex]; dsimp only; rw [hm']; split_ifs <;> omega

/-- Reflection symmetry across `n - 1/2`: `reflectIndex n (2 * n - 1 - i) = reflectIndex n i`. -/
theorem reflectIndex_reflect_upper (n : ℕ) [NeZero n] (i : ℤ) :
    reflectIndex n (2 * (n : ℤ) - 1 - i) = reflectIndex n i := by
  have hmod : (2 * (n : ℤ) - 1 - i) % (2 * (n : ℤ)) = (-1 - i) % (2 * (n : ℤ)) := by
    rw [show (2 * (n : ℤ) - 1 - i) = (-1 - i) + 1 * (2 * (n : ℤ)) by ring,
      Int.add_mul_emod_self_right]
  rw [← reflectIndex_neg_sub_one n i]; ext; rw [val_reflectIndex, val_reflectIndex]
  dsimp only; rw [hmod]

/-- Boundary value at `-1`: `reflectIndex n (-1) = ⟨0, NeZero.pos n⟩`. -/
@[simp] theorem reflectIndex_neg_one (n : ℕ) [NeZero n] :
    reflectIndex n (-1) = ⟨0, NeZero.pos n⟩ := by
  simpa using (reflectIndex_neg_sub_one n 0).trans (reflectIndex_coe (NeZero.pos n))

/-- Lower-boundary reflection for `k < n`: `reflectIndex n (-1 - k) = ⟨k, hk⟩`. -/
theorem reflectIndex_neg_one_sub {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    reflectIndex n (-1 - (k : ℤ)) = ⟨k, hk⟩ := by rw [reflectIndex_neg_sub_one, reflectIndex_coe hk]

/-- Upper-boundary reflection for `k < n`: `reflectIndex n (n + k) = ⟨n - 1 - k, ...⟩`. -/
theorem reflectIndex_nat_add {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    reflectIndex n ((n : ℤ) + k) = ⟨n - 1 - k, by omega⟩ := by
  rw [show (n : ℤ) + k = 2 * (n : ℤ) - 1 - ((n - 1 - k : ℕ) : ℤ) by omega,
    reflectIndex_reflect_upper, reflectIndex_coe (by omega)]

/-- Boundary value at `n`: `reflectIndex n n = ⟨n - 1, ...⟩`. -/
@[simp] theorem reflectIndex_self (n : ℕ) [NeZero n] :
    reflectIndex n (n : ℤ) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  simpa using reflectIndex_nat_add (NeZero.pos n)

/-- Periodicity of `reflectIndex` with period `2 * n`. -/
theorem reflectIndex_add_two_mul (n : ℕ) [NeZero n] (i : ℤ) :
    reflectIndex n (i + 2 * (n : ℤ)) = reflectIndex n i := by
  have hmod : (i + 2 * (n : ℤ)) % (2 * (n : ℤ)) = i % (2 * (n : ℤ)) := by
    rw [show i + 2 * (n : ℤ) = i + 1 * (2 * (n : ℤ)) by ring, Int.add_mul_emod_self_right]
  ext; rw [val_reflectIndex, val_reflectIndex]; dsimp only; rw [hmod]

/-- Reflection map of integer pixel coordinates `q : ℤ × ℤ` into a bounded `M × N` image grid. -/
def reflectPixel {M N : ℕ} [NeZero M] [NeZero N] (q : ℤ × ℤ) : Fin M × Fin N :=
  (reflectIndex M q.1, reflectIndex N q.2)
lemma reflectPixel_def {M N : ℕ} [NeZero M] [NeZero N] (q : ℤ × ℤ) :
    reflectPixel q = (reflectIndex M q.1, reflectIndex N q.2) := rfl
@[simp, grind =] lemma reflectPixel_apply {M N : ℕ} [NeZero M] [NeZero N] (q : ℤ × ℤ) :
    reflectPixel q = (reflectIndex M q.1, reflectIndex N q.2) := rfl
lemma reflectPixel_coe {M N : ℕ} [NeZero M] [NeZero N] {i j : ℕ} (hi : i < M)
    (hj : j < N) : reflectPixel (M := M) (N := N) (i, j) = (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [reflectPixel_apply, hi, hj]

/-- Discrete Chebyshev square `A(p, r) = [p₁ - r, p₁ + r] × [p₂ - r, p₂ + r]` in `ℤ × ℤ`. -/
def chebyshevSquare (p : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (p.1 - (r : ℤ)) (p.1 + r)) ×ˢ (Finset.Icc (p.2 - (r : ℤ)) (p.2 + r))
lemma chebyshevSquare_def (p : ℤ × ℤ) (r : ℕ) : chebyshevSquare p r =
    (Finset.Icc (p.1 - (r : ℤ)) (p.1 + r)) ×ˢ (Finset.Icc (p.2 - (r : ℤ)) (p.2 + r)) := rfl

/-- Membership in `chebyshevSquare p r` iff the 2D Chebyshev distance to `p` is at most `r`. -/
@[simp, grind =] theorem mem_chebyshevSquare_iff (p q : ℤ × ℤ) (r : ℕ) :
    q ∈ chebyshevSquare p r ↔ max (q.1 - p.1).natAbs (q.2 - p.2).natAbs ≤ r := by
  rw [chebyshevSquare_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, max_le_iff]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Equivalence between `chebyshevSquare p r` and `chebyshevDistZ ![q.1, q.2] ![p.1, p.2] ≤ r`. -/
theorem mem_chebyshevSquare_iff_chebyshevDistZ (p q : ℤ × ℤ) (r : ℕ) :
    q ∈ chebyshevSquare p r ↔ chebyshevDistZ ![q.1, q.2] ![p.1, p.2] ≤ r := by
  rw [mem_chebyshevSquare_iff, chebyshevDistZ_le_iff, max_le_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> simpa using ‹_›,
    fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩

/-- Every `chebyshevSquare p r` is nonempty since it contains its center `p`. -/
theorem chebyshevSquare_nonempty (p : ℤ × ℤ) (r : ℕ) : (chebyshevSquare p r).Nonempty :=
  ⟨p, (mem_chebyshevSquare_iff p p r).mpr (by simp)⟩

/-- Cardinality of `chebyshevSquare p r` equals `(2 * r + 1) ^ 2`. -/
@[simp, grind =] theorem card_chebyshevSquare (p : ℤ × ℤ) (r : ℕ) :
    (chebyshevSquare p r).card = (2 * r + 1) ^ 2 := by
  rw [chebyshevSquare_def, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show (p.1 + (r : ℤ) + 1 - (p.1 - (r : ℤ))).toNat = 2 * r + 1 by omega,
    show (p.2 + (r : ℤ) + 1 - (p.2 - (r : ℤ))).toNat = 2 * r + 1 by omega, sq]

/-- Normalized Difference Vegetation Index (NDVI): `(nir - red) / (nir + red)`. -/
noncomputable def ndvi (red nir : ℝ) : ℝ := (nir - red) / (nir + red)
lemma ndvi_def (red nir : ℝ) : ndvi red nir = (nir - red) / (nir + red) := rfl
@[simp, grind =] lemma ndvi_apply (red nir : ℝ) : ndvi red nir = (nir - red) / (nir + red) := rfl

/-- For nonnegative reflectances with `0 < nir + red`, `ndvi red nir` lies in `[-1, 1]`. -/
theorem ndvi_mem_Icc {red nir : ℝ} (hred : 0 ≤ red) (hnir : 0 ≤ nir) (hpos : 0 < nir + red) :
    ndvi red nir ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ndvi_apply, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]; constructor <;> linarith

/-- Constant-reflectance edge case `nir = 0` with `0 < red`: `ndvi red 0 = -1`. -/
theorem ndvi_eq_neg_one_of_nir_zero {red : ℝ} (hred : 0 < red) : ndvi red 0 = -1 := by
  rw [ndvi_apply, zero_sub, zero_add, neg_div, div_self hred.ne']
/-- Constant-reflectance edge case `red = 0` with `0 < nir`: `ndvi 0 nir = 1`. -/
theorem ndvi_eq_one_of_red_zero {nir : ℝ} (hnir : 0 < nir) : ndvi 0 nir = 1 := by
  rw [ndvi_apply, sub_zero, add_zero, div_self hnir.ne']
/-- Equal-reflectance edge case `red = nir`: `ndvi r r = 0`. -/
theorem ndvi_self (r : ℝ) : ndvi r r = 0 := by rw [ndvi_apply, sub_self, zero_div]
/-- Scale invariance of `ndvi` under nonzero scaling of both bands. -/
theorem ndvi_const_mul {c : ℝ} (hc : c ≠ 0) (red nir : ℝ) :
    ndvi (c * red) (c * nir) = ndvi red nir := by
  rw [ndvi_apply, ndvi_apply, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc]

/-- Appends the NDVI channel as index `17` (`Fin.last 17`) to a 17-channel Sentinel-2 pixel. -/
noncomputable def appendNdviPixel (redIdx nirIdx : Fin 17) (px : Fin 17 → ℝ) : Fin 18 → ℝ :=
  Fin.snoc px (ndvi (px redIdx) (px nirIdx))
lemma appendNdviPixel_def (redIdx nirIdx : Fin 17) (px : Fin 17 → ℝ) :
    appendNdviPixel redIdx nirIdx px = Fin.snoc px (ndvi (px redIdx) (px nirIdx)) := rfl
@[simp, grind =] theorem appendNdviPixel_castSucc (redIdx nirIdx : Fin 17) (px : Fin 17 → ℝ)
    (c : Fin 17) : appendNdviPixel redIdx nirIdx px c.castSucc = px c := Fin.snoc_castSucc _ _ _
@[simp, grind =] theorem appendNdviPixel_last (redIdx nirIdx : Fin 17) (px : Fin 17 → ℝ) :
    appendNdviPixel redIdx nirIdx px 17 = ndvi (px redIdx) (px nirIdx) :=
  Fin.snoc_last (α := fun _ ↦ ℝ) _ px

/-- Appends the NDVI channel as band `17` to every pixel of a 17-channel `M × N` image. -/
noncomputable def appendNdviChannel {M N : ℕ} (redIdx nirIdx : Fin 17)
    (img : Fin M → Fin N → Fin 17 → ℝ) : Fin M → Fin N → Fin 18 → ℝ :=
  fun i j ↦ appendNdviPixel redIdx nirIdx (img i j)
lemma appendNdviChannel_def {M N : ℕ} (redIdx nirIdx : Fin 17) (img : Fin M → Fin N → Fin 17 → ℝ) :
    appendNdviChannel redIdx nirIdx img = fun i j ↦ appendNdviPixel redIdx nirIdx (img i j) := rfl
@[simp, grind =] theorem appendNdviChannel_castSucc {M N : ℕ} (redIdx nirIdx : Fin 17)
    (img : Fin M → Fin N → Fin 17 → ℝ) (i : Fin M) (j : Fin N) (c : Fin 17) :
    appendNdviChannel redIdx nirIdx img i j c.castSucc = img i j c :=
  appendNdviPixel_castSucc redIdx nirIdx (img i j) c
@[simp, grind =] theorem appendNdviChannel_last {M N : ℕ} (redIdx nirIdx : Fin 17)
    (img : Fin M → Fin N → Fin 17 → ℝ) (i : Fin M) (j : Fin N) :
    appendNdviChannel redIdx nirIdx img i j 17 = ndvi (img i j redIdx) (img i j nirIdx) :=
  appendNdviPixel_last redIdx nirIdx (img i j)

end ImageGridAndNDVI

/-! ### Window Summary Statistics and 72-D Feature Space (§2.3) -/

section WindowStatsAndFeatureVec72

/-- Boundary-reflected channel values on `chebyshevSquare (p.1, p.2) r` around `p`. -/
def patchValues {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : chebyshevSquare (p.1.1, p.2.1) r → ℝ :=
  fun q ↦ let rp := reflectPixel (M := M) (N := N) q.1; img rp.1 rp.2 c
lemma patchValues_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : patchValues img p r c =
      fun q ↦ let rp := reflectPixel (M := M) (N := N) q.1; img rp.1 rp.2 c := rfl
@[simp, grind =] lemma patchValues_apply {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C)
    (q : chebyshevSquare (p.1.1, p.2.1) r) :
    patchValues img p r c q = img (reflectIndex M q.1.1) (reflectIndex N q.1.2) c := rfl

/-- Mean of channel `c` over the boundary-reflected Chebyshev square around `p` of radius `r`. -/
noncomputable def windowMean {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : ℝ :=
  ProbabilityTheory.sampleMean (patchValues img p r c)
lemma windowMean_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMean img p r c = ProbabilityTheory.sampleMean (patchValues img p r c) := rfl

/-- Standard deviation of channel `c` over the boundary-reflected Chebyshev square around `p`. -/
noncomputable def windowStdDev {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : ℝ :=
  ProbabilityTheory.sampleStdDev (patchValues img p r c)
lemma windowStdDev_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStdDev img p r c = ProbabilityTheory.sampleStdDev (patchValues img p r c) := rfl

/-- Minimum of channel `c` over the nonempty boundary-reflected Chebyshev square around `p`. -/
noncomputable def windowMin {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : ℝ :=
  (chebyshevSquare (p.1.1, p.2.1) r).inf' (chebyshevSquare_nonempty _ r)
    fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c
lemma windowMin_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : windowMin img p r c =
      (chebyshevSquare (p.1.1, p.2.1) r).inf' (chebyshevSquare_nonempty _ r)
        fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c := rfl

/-- Maximum of channel `c` over the nonempty boundary-reflected Chebyshev square around `p`. -/
noncomputable def windowMax {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : ℝ :=
  (chebyshevSquare (p.1.1, p.2.1) r).sup' (chebyshevSquare_nonempty _ r)
    fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c
lemma windowMax_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : windowMax img p r c =
      (chebyshevSquare (p.1.1, p.2.1) r).sup' (chebyshevSquare_nonempty _ r)
        fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c := rfl

private lemma windowMean_eq_finsetSampleMean {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMean img p r c = ProbabilityTheory.finsetSampleMean (chebyshevSquare (p.1.1, p.2.1) r)
      fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c := by
  rw [windowMean_def, ProbabilityTheory.sampleMean_apply,
    ProbabilityTheory.finsetSampleMean_apply, Fintype.card_coe]
  exact congrArg (· / _) (Finset.sum_coe_sort (chebyshevSquare (p.1.1, p.2.1) r)
    fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c)

/-- Lower bound `windowMin ≤ windowMean` on every reflected Chebyshev square. -/
theorem windowMin_le_windowMean {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMin img p r c ≤ windowMean img p r c := by
  rw [windowMean_eq_finsetSampleMean, ProbabilityTheory.finsetSampleMean_apply, windowMin_def]
  have hpos : (0 : ℝ) < (chebyshevSquare (p.1.1, p.2.1) r).card :=
    Nat.cast_pos.mpr (chebyshevSquare_nonempty _ r).card_pos
  rw [le_div_iff₀ hpos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun q hq ↦
    Finset.inf'_le (fun z : ℤ × ℤ ↦ img (reflectIndex M z.1) (reflectIndex N z.2) c) hq

/-- Upper bound `windowMean ≤ windowMax` on every reflected Chebyshev square. -/
theorem windowMean_le_windowMax {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMean img p r c ≤ windowMax img p r c := by
  rw [windowMean_eq_finsetSampleMean, ProbabilityTheory.finsetSampleMean_apply, windowMax_def]
  have hpos : (0 : ℝ) < (chebyshevSquare (p.1.1, p.2.1) r).card :=
    Nat.cast_pos.mpr (chebyshevSquare_nonempty _ r).card_pos
  rw [div_le_iff₀ hpos, mul_comm _ ((chebyshevSquare (p.1.1, p.2.1) r).card : ℝ),
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun q hq ↦
    Finset.le_sup' (fun z : ℤ × ℤ ↦ img (reflectIndex M z.1) (reflectIndex N z.2) c) hq

/-- Combined ordering `windowMin ≤ windowMax` on every reflected Chebyshev square. -/
theorem windowMin_le_windowMax {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMin img p r c ≤ windowMax img p r c :=
  (windowMin_le_windowMean img p r c).trans (windowMean_le_windowMax img p r c)

/-- Nonnegativity of `windowStdDev`. -/
theorem windowStdDev_nonneg {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : 0 ≤ windowStdDev img p r c :=
  ProbabilityTheory.sampleStdDev_nonneg _

/-- `windowStdDev` vanishes iff the channel is constant across the reflected patch. -/
theorem windowStdDev_eq_zero_iff {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStdDev img p r c = 0 ↔
      ∀ q₁ ∈ chebyshevSquare (p.1.1, p.2.1) r, ∀ q₂ ∈ chebyshevSquare (p.1.1, p.2.1) r,
        img (reflectIndex M q₁.1) (reflectIndex N q₁.2) c =
          img (reflectIndex M q₂.1) (reflectIndex N q₂.2) c := by
  rw [windowStdDev_def, ProbabilityTheory.sampleStdDev_eq_zero_iff]
  exact ⟨fun h q₁ hq₁ q₂ hq₂ ↦ h ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩, fun h q₁ q₂ ↦ h q₁.1 q₁.2 q₂.1 q₂.2⟩

/-- `0 < windowStdDev` iff the channel takes at least two distinct values on the patch. -/
theorem windowStdDev_pos_iff {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    0 < windowStdDev img p r c ↔
      ∃ q₁ ∈ chebyshevSquare (p.1.1, p.2.1) r, ∃ q₂ ∈ chebyshevSquare (p.1.1, p.2.1) r,
        img (reflectIndex M q₁.1) (reflectIndex N q₁.2) c ≠
          img (reflectIndex M q₂.1) (reflectIndex N q₂.2) c := by
  rw [windowStdDev_def, ProbabilityTheory.sampleStdDev_pos_iff]
  exact ⟨fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, h⟩ ↦ ⟨q₁, hq₁, q₂, hq₂, h⟩,
    fun ⟨q₁, hq₁, q₂, hq₂, h⟩ ↦ ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, h⟩⟩

/-- `windowMin = windowMax` iff the channel is constant across the reflected patch. -/
theorem windowMin_eq_windowMax_iff {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowMin img p r c = windowMax img p r c ↔
      ∀ q₁ ∈ chebyshevSquare (p.1.1, p.2.1) r, ∀ q₂ ∈ chebyshevSquare (p.1.1, p.2.1) r,
        img (reflectIndex M q₁.1) (reflectIndex N q₁.2) c =
          img (reflectIndex M q₂.1) (reflectIndex N q₂.2) c := by
  let f : ℤ × ℤ → ℝ := fun q ↦ img (reflectIndex M q.1) (reflectIndex N q.2) c
  refine ⟨fun heq q₁ hq₁ q₂ hq₂ ↦ ?_, fun hc ↦ ?_⟩
  · have := Finset.inf'_le f hq₁; have := Finset.le_sup' f hq₁
    have := Finset.inf'_le f hq₂; have := Finset.le_sup' f hq₂
    change windowMin img p r c ≤ f q₁ at *
    linarith [windowMin_def img p r c, windowMax_def img p r c]
  · obtain ⟨q₀, hq₀⟩ := chebyshevSquare_nonempty (p.1.1, p.2.1) r
    refine le_antisymm (windowMin_le_windowMax img p r c) ?_
    rw [windowMax_def, windowMin_def, Finset.sup'_le_iff]; intro q hq; rw [hc q hq q₀ hq₀]
    exact Finset.le_inf' (chebyshevSquare_nonempty _ r) f fun q₂ hq₂ ↦ (hc q₀ hq₀ q₂ hq₂).le

/-- Selector for the four patch summary statistics: `0 ↦ mean`, `1 ↦ stdDev`, `2 ↦ min`,
`3 ↦ max`. -/
noncomputable def windowStat {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) (c : Fin C) : Fin 4 → ℝ
  | 0 => windowMean img p r c | 1 => windowStdDev img p r c
  | 2 => windowMin img p r c | 3 => windowMax img p r c
@[simp, grind =] lemma windowStat_zero {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStat img p r c 0 = windowMean img p r c := rfl
@[simp, grind =] lemma windowStat_one {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStat img p r c 1 = windowStdDev img p r c := rfl
@[simp, grind =] lemma windowStat_two {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStat img p r c 2 = windowMin img p r c := rfl
@[simp, grind =] lemma windowStat_three {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) :
    windowStat img p r c 3 = windowMax img p r c := rfl

/-- Feature vector of dimension `C * 4` formed by the four window summary statistics across
all `C` channels on the Chebyshev square `A(p, r)` via `finProdFinEquiv`. -/
noncomputable def featureVec {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) : EuclideanSpace ℝ (Fin (C * 4)) :=
  WithLp.toLp 2 fun k ↦ let cs := finProdFinEquiv.symm k; windowStat img p r cs.1 cs.2
lemma featureVec_def {M N C : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin C → ℝ)
    (p : Fin M × Fin N) (r : ℕ) : featureVec img p r = WithLp.toLp 2 fun k ↦
      let cs := finProdFinEquiv.symm k; windowStat img p r cs.1 cs.2 := rfl
@[simp, grind =] theorem featureVec_apply {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) (s : Fin 4) :
    featureVec img p r (finProdFinEquiv (c, s)) = windowStat img p r c s := by
  rw [featureVec_def]
  change windowStat img p r (finProdFinEquiv.symm (finProdFinEquiv (c, s))).1
    (finProdFinEquiv.symm (finProdFinEquiv (c, s))).2 = windowStat img p r c s
  rw [Equiv.symm_apply_apply]

/-- 72-dimensional feature vector (`18 * 4 = 72`) of an 18-channel multispectral image patch. -/
noncomputable def featureVec72 {M N : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin 18 → ℝ)
    (p : Fin M × Fin N) (r : ℕ) : EuclideanSpace ℝ (Fin (18 * 4)) := featureVec img p r
lemma featureVec72_def {M N : ℕ} [NeZero M] [NeZero N] (img : Fin M → Fin N → Fin 18 → ℝ)
    (p : Fin M × Fin N) (r : ℕ) : featureVec72 img p r = featureVec img p r := rfl
@[simp, grind =] theorem featureVec72_apply {M N : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin 18 → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin 18) (s : Fin 4) :
    featureVec72 img p r (finProdFinEquiv (c, s)) = windowStat img p r c s :=
  featureVec_apply img p r c s

/-- End-to-end 72-dimensional Sentinel-2 feature vector extracted from a 17-channel BOA image by
appending the NDVI channel from bands `redIdx` and `nirIdx`. -/
noncomputable def sentinelFeatureVec72 {M N : ℕ} [NeZero M] [NeZero N] (redIdx nirIdx : Fin 17)
    (img : Fin M → Fin N → Fin 17 → ℝ) (p : Fin M × Fin N) (r : ℕ) :
    EuclideanSpace ℝ (Fin (18 * 4)) := featureVec72 (appendNdviChannel redIdx nirIdx img) p r
lemma sentinelFeatureVec72_def {M N : ℕ} [NeZero M] [NeZero N] (redIdx nirIdx : Fin 17)
    (img : Fin M → Fin N → Fin 17 → ℝ) (p : Fin M × Fin N) (r : ℕ) :
    sentinelFeatureVec72 redIdx nirIdx img p r =
      featureVec72 (appendNdviChannel redIdx nirIdx img) p r := rfl

end WindowStatsAndFeatureVec72

/-! ### Empirical Covariance, PCA 2D Projection, and `[0, 1]^2` Scaling (§2.3, §2.5) -/

section PCACovarianceAndScaling

/-- Empirical sample mean vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sampleMeanVec {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ProbabilityTheory.sampleMean (fun v ↦ X v i)
lemma sampleMeanVec_def {V : Type*} [Fintype V] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) :
    sampleMeanVec X = WithLp.toLp 2 fun i ↦ ProbabilityTheory.sampleMean (fun v ↦ X v i) := rfl
@[simp, grind =] lemma sampleMeanVec_apply {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sampleMeanVec X i = ProbabilityTheory.sampleMean (fun v ↦ X v i) := rfl

/-- On any nonempty sample `V`, `sampleMeanVec X` agrees with `Finset.centroid ℝ Finset.univ X`.
-/
theorem sampleMeanVec_eq_centroid {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : sampleMeanVec X = Finset.univ.centroid ℝ X := by
  have hcent := Finset.univ.centroid_vsub_eq_smul_sum_vsub ℝ (p := X) Finset.univ_nonempty 0
  simp only [vsub_eq_sub, sub_zero] at hcent; rw [hcent]; ext i
  have hsum : (∑ x : V, X x) i = ∑ x : V, X x i :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) X Finset.univ
  simp only [sampleMeanVec_apply, ProbabilityTheory.sampleMean_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.card_univ, div_eq_inv_mul, hsum]

/-- Empirical covariance matrix `S_{ij} = sampleCovariance (v ↦ X v i) (v ↦ X v j)` in
`Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def sampleCovMatrix {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.sampleCovariance (fun v ↦ X v i) (fun v ↦ X v j)
lemma sampleCovMatrix_def {V : Type*} [Fintype V] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X =
      Matrix.of fun i j ↦ ProbabilityTheory.sampleCovariance (fun v ↦ X v i) (fun v ↦ X v j) := rfl
@[simp, grind =] lemma sampleCovMatrix_apply {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sampleCovMatrix X i j =
      ProbabilityTheory.sampleCovariance (fun v ↦ X v i) (fun v ↦ X v j) := rfl

/-- Symmetry of the empirical covariance matrix `sampleCovMatrix X`. -/
theorem isSymm_sampleCovMatrix {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : (sampleCovMatrix X).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, ProbabilityTheory.sampleCovariance_comm]

/-- Hermiticity of the empirical covariance matrix `sampleCovMatrix X`. -/
theorem isHermitian_sampleCovMatrix {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : (sampleCovMatrix X).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, ProbabilityTheory.sampleCovariance_comm]

/-- Positive semidefiniteness of the empirical covariance matrix `sampleCovMatrix X`. -/
theorem posSemidef_sampleCovMatrix {V : Type*} [Fintype V] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) : (sampleCovMatrix X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sampleCovMatrix X) fun x ↦ ?_
  let c : Fin d → V → ℝ := fun i v ↦ ProbabilityTheory.centerVec (fun w ↦ X w i) v
  have hquad : star x ⬝ᵥ ((sampleCovMatrix X) *ᵥ x) =
      (∑ v : V, (∑ i : Fin d, x i * c i v) ^ 2) / (Fintype.card V : ℝ) := by
    simp only [dotProduct, star_trivial, Matrix.mulVec_apply_eq_sum, sampleCovMatrix_apply,
      ProbabilityTheory.sampleCovariance_eq_sum_centerVec]
    calc ∑ i : Fin d, x i * ∑ j : Fin d, ((∑ v : V, c i v * c j v) / (Fintype.card V : ℝ)) * x j
        = ∑ i : Fin d, ∑ j : Fin d, (∑ v : V, (x i * c i v) * (x j * c j v)) /
            (Fintype.card V : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show x i * ((∑ v : V, c i v * c j v) / (Fintype.card V : ℝ) * x j) =
              ((x i * ∑ v : V, c i v * c j v) * x j) / (Fintype.card V : ℝ) by ring,
            Finset.mul_sum, Finset.sum_mul]
          exact congrArg (· / _) (Finset.sum_congr rfl fun v _ ↦ by ring)
      _ = (∑ i : Fin d, ∑ v : V, ∑ j : Fin d, (x i * c i v) * (x j * c j v)) /
            (Fintype.card V : ℝ) := by
          simp_rw [← Finset.sum_div]; exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm)
      _ = (∑ v : V, (∑ i : Fin d, x i * c i v) ^ 2) / (Fintype.card V : ℝ) := by
          rw [Finset.sum_comm]
          exact congrArg (· / _) (Finset.sum_congr rfl fun v _ ↦ by rw [sq, Finset.sum_mul_sum])
  rw [hquad]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Every eigenvalue in a sorted eigendecomposition of a positive semidefinite real matrix is
nonnegative. -/
theorem eigenvalues_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (heig : Matrix.IsSortedEigenDecomp S lam U) (i : ι) : 0 ≤ lam i := by
  have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hdiag : (Uᵀ * S * U) i i = lam i := by
    rw [heig.2.2, show Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U =
      (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) by simp [Matrix.mul_assoc], hUtU, one_mul, mul_one]
    simp
  let col : ι → ℝ := fun j ↦ U j i
  have hquad : star col ⬝ᵥ (S *ᵥ col) = lam i := by
    rw [← hdiag, Matrix.mul_apply]; simp only [dotProduct, star_trivial, Matrix.mulVec_apply_eq_sum,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, col]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      ring
  rw [← hquad]; exact hS.dotProduct_mulVec_nonneg col

/-- Existence of a sorted orthonormal PCA eigendecomposition `(lam, U)` of `sampleCovMatrix X`
with `lam` antitone, `0 ≤ lam i`, and `U ∈ orthogonalGroup (Fin d) ℝ`. -/
theorem exists_pcaProjection {V : Type*} [Fintype V] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ),
      Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U ∧ ∀ i, 0 ≤ lam i :=
  let ⟨lam, U, heig⟩ := (isHermitian_sampleCovMatrix X).exists_isSortedEigenDecomp
  ⟨lam, U, heig, eigenvalues_nonneg_of_posSemidef (posSemidef_sampleCovMatrix X) heig⟩

/-- Centered linear change of basis `x ↦ Q *ᵥ (x - μ)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linearProject {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Q *ᵥ ⇑(x - μ))
lemma linearProject_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (μ x : EuclideanSpace ℝ (Fin d)) :
    linearProject Q μ x = WithLp.toLp 2 (Q *ᵥ ⇑(x - μ)) := rfl
@[simp, grind =] lemma linearProject_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    linearProject Q μ x i = ∑ j : Fin d, Q i j * (x j - μ j) := by
  simp [linearProject_def, Matrix.mulVec_apply_eq_sum]

/-- Full PCA coordinate change `x ↦ Uᵀ *ᵥ (x - μ)` into the principal-component basis. -/
noncomputable def pcaTransform {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := linearProject Uᵀ μ x
lemma pcaTransform_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (μ x : EuclideanSpace ℝ (Fin d)) :
    pcaTransform U μ x = linearProject Uᵀ μ x := rfl
@[simp, grind =] lemma pcaTransform_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pcaTransform U μ x i = ∑ j : Fin d, U j i * (x j - μ j) := by
  simp [pcaTransform_def, linearProject_apply, Matrix.transpose_apply]

/-- Orthogonal 2-component PCA projection extracting the first two principal coordinates `0, 1`
(for `2 ≤ d`). -/
noncomputable def pcaProject2D {d : ℕ} (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j ↦ pcaTransform U μ x (Fin.castLE hd j)
lemma pcaProject2D_def {d : ℕ} (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    pcaProject2D hd U μ x = WithLp.toLp 2 fun j ↦ pcaTransform U μ x (Fin.castLE hd j) := rfl
@[simp, grind =] lemma pcaProject2D_apply {d : ℕ} (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) (j : Fin 2) :
    pcaProject2D hd U μ x j = pcaTransform U μ x (Fin.castLE hd j) := rfl

private lemma centerVec_linearProject {V : Type*} [Fintype V] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : V → EuclideanSpace ℝ (Fin d)) (i : Fin d) (v : V) :
    ProbabilityTheory.centerVec (fun w ↦ linearProject Q μ (X w) i) v =
      ∑ k : Fin d, Q i k * ProbabilityTheory.centerVec (fun w ↦ X w k) v := by
  have hlin : (fun w ↦ linearProject Q μ (X w) i) =
      fun w ↦ (∑ k : Fin d, Q i k * X w k) + (-(∑ k : Fin d, Q i k * μ k)) := by
    ext w; simp only [linearProject_apply, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hlin, ProbabilityTheory.centerVec_add_const, ProbabilityTheory.centerVec_apply,
    ProbabilityTheory.sampleMean_apply]
  have hmean : (∑ w : V, ∑ k : Fin d, Q i k * X w k) / (Fintype.card V : ℝ) =
      ∑ k : Fin d, Q i k * ProbabilityTheory.sampleMean (fun w ↦ X w k) := by
    rw [Finset.sum_comm, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, mul_div_assoc, ProbabilityTheory.sampleMean_apply]
  rw [hmean, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ProbabilityTheory.centerVec_apply, mul_sub]

/-- Covariance transformation law: `sampleCovMatrix (v ↦ linearProject Q μ (X v)) = Q * S * Qᵀ`.
-/
theorem sampleCovMatrix_linearProject {V : Type*} [Fintype V] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : V → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix (fun v ↦ linearProject Q μ (X v)) = Q * sampleCovMatrix X * Qᵀ := by
  ext i j; rw [sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
    Matrix.mul_apply]; simp_rw [centerVec_linearProject]
  have hswap : ∀ v : V, (∑ k : Fin d, Q i k * ProbabilityTheory.centerVec (fun w ↦ X w k) v) *
        (∑ l : Fin d, Q j l * ProbabilityTheory.centerVec (fun w ↦ X w l) v) =
      ∑ l : Fin d, ∑ k : Fin d, Q i k * (ProbabilityTheory.centerVec (fun w ↦ X w k) v *
        ProbabilityTheory.centerVec (fun w ↦ X w l) v) * Q j l := fun v ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hswap]; rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_div, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : ∑ v : V, Q i k * (ProbabilityTheory.centerVec (fun w ↦ X w k) v *
      ProbabilityTheory.centerVec (fun w ↦ X w l) v) * Q j l = (Q i k * Q j l) * ∑ v : V,
        ProbabilityTheory.centerVec (fun w ↦ X w k) v *
        ProbabilityTheory.centerVec (fun w ↦ X w l) v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hs, sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_eq_sum_centerVec]; ring

/-- Sample variance of the `i`-th coordinate under `linearProject Q μ` equals
`Matrix.pcaCompVec (sampleCovMatrix X) Q i`. -/
theorem sampleVariance_linearProject_coord {V : Type*} [Fintype V] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : V → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ProbabilityTheory.sampleVariance (fun v ↦ linearProject Q μ (X v) i) =
      Matrix.pcaCompVec (sampleCovMatrix X) Q i := by
  rw [← ProbabilityTheory.sampleCovariance_self, ← sampleCovMatrix_apply,
    sampleCovMatrix_linearProject, Matrix.pcaCompVec_apply]

/-- For a sorted eigendecomposition `IsSortedEigenDecomp (sampleCovMatrix X) lam U`,
`pcaTransform U μ` diagonalizes `sampleCovMatrix` to `Matrix.diagonal lam`. -/
theorem sampleCovMatrix_pcaTransform {V : Type*} [Fintype V] {d : ℕ}
    {X : V → EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U) (μ : EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix (fun v ↦ pcaTransform U μ (X v)) = Matrix.diagonal lam := by
  have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
  rw [show (fun v ↦ pcaTransform U μ (X v)) = fun v ↦ linearProject Uᵀ μ (X v) from rfl,
    sampleCovMatrix_linearProject]
  conv_lhs => rhs; rw [Matrix.transpose_transpose]
  calc Uᵀ * sampleCovMatrix X * U
      = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by rw [heig.2.2]; simp [Matrix.mul_assoc]
    _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]

/-- Variance of the `i`-th coordinate of `pcaTransform U μ` equals `lam i`. -/
theorem sampleVariance_pcaTransform_coord {V : Type*} [Fintype V] {d : ℕ}
    {X : V → EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U)
    (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ProbabilityTheory.sampleVariance (fun v ↦ pcaTransform U μ (X v) i) = lam i := by
  rw [← ProbabilityTheory.sampleCovariance_self, ← sampleCovMatrix_apply,
    sampleCovMatrix_pcaTransform heig μ, Matrix.diagonal_apply_eq]

private lemma sum_filter_lt_two_eq {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < 2), f i = ∑ j : Fin 2, f (Fin.castLE hd j) := by
  have hset : Finset.univ.filter (fun i : Fin d ↦ i.1 < 2) = {Fin.castLE hd 0, Fin.castLE hd 1} :=
    by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_castLE]; omega
  rw [hset, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp at this),
    Fin.sum_univ_two]

/-- Total captured variance of `pcaProject2D` equals `lam 0 + lam 1`. -/
theorem pcaProject2D_variance_sum_eq {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    {X : V → EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U) (μ : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin 2, ProbabilityTheory.sampleVariance (fun v ↦ pcaProject2D hd U μ (X v) j) =
      lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ := by
  rw [Fin.sum_univ_two]
  simp only [pcaProject2D_apply, sampleVariance_pcaTransform_coord heig μ]; rfl

/-- **PCA 2-component variance-capture optimality**: for `2 ≤ d` and any sorted eigendecomposition
`IsSortedEigenDecomp (sampleCovMatrix X) lam U`, `pcaProject2D` captures maximal variance
`lam 0 + lam 1` among all 2-dimensional orthogonal projections induced by
`Q ∈ orthogonalGroup (Fin d) ℝ`. -/
theorem pcaProject2D_variance_optimal {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    {X : V → EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin 2, ProbabilityTheory.sampleVariance
        (fun v ↦ linearProject Q μ (X v) (Fin.castLE hd j)) ≤
      ∑ j : Fin 2, ProbabilityTheory.sampleVariance (fun v ↦ pcaProject2D hd U μ (X v) j) := by
  simp_rw [sampleVariance_linearProject_coord]
  rw [← sum_filter_lt_two_eq hd (Matrix.pcaCompVec (sampleCovMatrix X) Q)]
  refine (heig.pcaCompVec_prefix_sum_le hQ hd).trans_eq ?_
  rw [sum_filter_lt_two_eq hd lam, Fin.sum_univ_two, pcaProject2D_variance_sum_eq hd heig μ]; rfl

/-- Coordinatewise min-max rescaling onto `[0, 1]`, returning `0` on degenerate range `lo = hi`. -/
noncomputable def scaleCoord01 (lo hi x : ℝ) : ℝ := if lo = hi then 0 else (x - lo) / (hi - lo)
lemma scaleCoord01_def (lo hi x : ℝ) :
    scaleCoord01 lo hi x = if lo = hi then 0 else (x - lo) / (hi - lo) := rfl
@[simp, grind =] lemma scaleCoord01_apply (lo hi x : ℝ) :
    scaleCoord01 lo hi x = if lo = hi then 0 else (x - lo) / (hi - lo) := rfl

/-- Whenever `lo ≤ x ≤ hi`, `scaleCoord01 lo hi x ∈ [0, 1]`. -/
theorem scaleCoord01_mem_Icc {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    scaleCoord01 lo hi x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [scaleCoord01_apply]; split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) heq)
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
lemma scaleCoord01_left (lo hi : ℝ) : scaleCoord01 lo hi lo = 0 := by
  rw [scaleCoord01_apply]; split_ifs <;> simp
lemma scaleCoord01_right {lo hi : ℝ} (hne : lo ≠ hi) : scaleCoord01 lo hi hi = 1 := by
  rw [scaleCoord01_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    div_self (sub_ne_zero.mpr hne.symm)]

/-- Minimum value of coordinate `i : Fin 2` across a nonempty finite 2D dataset. -/
noncomputable def boxMin2D {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun v ↦ X v i
/-- Maximum value of coordinate `i : Fin 2` across a nonempty finite 2D dataset. -/
noncomputable def boxMax2D {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v ↦ X v i
lemma boxMin2D_le {V : Type*} [Fintype V] [Nonempty V] (X : V → EuclideanSpace ℝ (Fin 2))
    (v : V) (i : Fin 2) : boxMin2D X i ≤ X v i := Finset.inf'_le (fun w ↦ X w i) (Finset.mem_univ v)
lemma le_boxMax2D {V : Type*} [Fintype V] [Nonempty V] (X : V → EuclideanSpace ℝ (Fin 2))
    (v : V) (i : Fin 2) : X v i ≤ boxMax2D X i := Finset.le_sup' (fun w ↦ X w i) (Finset.mem_univ v)
private lemma exists_boxMin2D {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ∃ v₀, boxMin2D X i = X v₀ i :=
  let ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ (fun v ↦ X v i) Finset.univ_nonempty
  ⟨v₀, le_antisymm (boxMin2D_le X v₀ i) (Finset.le_inf' _ _ fun v hv ↦ hv₀ v hv)⟩
private lemma exists_boxMax2D {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ∃ v₁, boxMax2D X i = X v₁ i :=
  let ⟨v₁, _, hv₁⟩ := Finset.exists_max_image Finset.univ (fun v ↦ X v i) Finset.univ_nonempty
  ⟨v₁, le_antisymm (Finset.sup'_le _ _ fun v hv ↦ hv₁ v hv) (le_boxMax2D X v₁ i)⟩

/-- Coordinatewise min-max normalization of an arbitrary point `x : EuclideanSpace ℝ (Fin 2)`
relative to the bounding box `[boxMin2D X, boxMax2D X]`. -/
noncomputable def normalizeBox2DPoint {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ scaleCoord01 (boxMin2D X i) (boxMax2D X i) (x i)
/-- Coordinatewise min-max normalization mapping each vertex `v : V` of a nonempty 2D dataset
into `[0, 1]^2`. -/
noncomputable def normalizeBox2D {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  normalizeBox2DPoint X (X v)
lemma normalizeBox2D_def {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (v : V) : normalizeBox2D X v =
      WithLp.toLp 2 fun i ↦ scaleCoord01 (boxMin2D X i) (boxMax2D X i) (X v i) := rfl
@[simp, grind =] lemma normalizeBox2D_apply {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (v : V) (i : Fin 2) :
    normalizeBox2D X v i = scaleCoord01 (boxMin2D X i) (boxMax2D X i) (X v i) := rfl
/-- Every coordinate of `normalizeBox2D X v` lies in `[0, 1]`. -/
theorem normalizeBox2D_mem_Icc {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (v : V) (i : Fin 2) :
    normalizeBox2D X v i ∈ Set.Icc (0 : ℝ) 1 :=
  scaleCoord01_mem_Icc (boxMin2D_le X v i) (le_boxMax2D X v i)

/-- When coordinate `i` of `X` is nonconstant (`∃ v₁ v₂, X v₁ i ≠ X v₂ i`), `normalizeBox2D X`
attains both `0` and `1` in coordinate `i`. -/
theorem normalizeBox2D_attains_zero_one {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) {i : Fin 2} (hnonconst : ∃ v₁ v₂, X v₁ i ≠ X v₂ i) :
    (∃ v₀, normalizeBox2D X v₀ i = 0) ∧ (∃ v₁, normalizeBox2D X v₁ i = 1) := by
  obtain ⟨v₀, hmin⟩ := exists_boxMin2D X i; obtain ⟨v₁, hmax⟩ := exists_boxMax2D X i
  have hne : boxMin2D X i ≠ boxMax2D X i := fun heq ↦ by
    obtain ⟨w₁, w₂, hwne⟩ := hnonconst
    have := boxMin2D_le X w₁ i; have := le_boxMax2D X w₁ i
    have := boxMin2D_le X w₂ i; have := le_boxMax2D X w₂ i; exact hwne (by linarith)
  exact ⟨⟨v₀, by rw [normalizeBox2D_apply, hmin, scaleCoord01_left]⟩,
    ⟨v₁, by rw [normalizeBox2D_apply, ← hmax, scaleCoord01_right hne]⟩⟩

/-- Positive coordinatewise affine invariance of `normalizeBox2D`: rescaling coordinate `i` by
`a i > 0` and shifting by `b i` leaves `normalizeBox2D` unchanged. -/
theorem normalizeBox2D_affine_invariant {V : Type*} [Fintype V] [Nonempty V]
    (X : V → EuclideanSpace ℝ (Fin 2)) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    normalizeBox2D (fun v ↦ WithLp.toLp 2 fun i ↦ a i * X v i + b i) = normalizeBox2D X := by
  let Y : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ WithLp.toLp 2 fun i ↦ a i * X v i + b i
  have hmin : ∀ i, boxMin2D Y i = a i * boxMin2D X i + b i := fun i ↦ le_antisymm
    (by obtain ⟨v₀, hX⟩ := exists_boxMin2D X i; rw [hX]; exact boxMin2D_le Y v₀ i)
    (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ by
      change a i * boxMin2D X i + b i ≤ a i * X v i + b i
      exact add_le_add_left (mul_le_mul_of_nonneg_left (boxMin2D_le X v i) (ha i).le) (b i))
  have hmax : ∀ i, boxMax2D Y i = a i * boxMax2D X i + b i := fun i ↦ le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ by
      change a i * X v i + b i ≤ a i * boxMax2D X i + b i
      exact add_le_add_left (mul_le_mul_of_nonneg_left (le_boxMax2D X v i) (ha i).le) (b i))
    (by obtain ⟨v₁, hX⟩ := exists_boxMax2D X i; rw [hX]; exact le_boxMax2D Y v₁ i)
  ext v i; simp only [normalizeBox2D_apply, scaleCoord01_apply]
  change (if boxMin2D Y i = boxMax2D Y i then (0 : ℝ)
      else (Y v i - boxMin2D Y i) / (boxMax2D Y i - boxMin2D Y i)) = _
  rw [hmin i, hmax i]
  change (if a i * boxMin2D X i + b i = a i * boxMax2D X i + b i then (0 : ℝ)
      else ((a i * X v i + b i) - (a i * boxMin2D X i + b i)) /
        ((a i * boxMax2D X i + b i) - (a i * boxMin2D X i + b i))) = _
  by_cases heqX : boxMin2D X i = boxMax2D X i
  · simp [heqX]
  · have heqY : a i * boxMin2D X i + b i ≠ a i * boxMax2D X i + b i := fun h ↦
      heqX (mul_left_cancel₀ (ha i).ne' (add_right_cancel h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h heqY, ite_eq_right_iff.mpr fun h ↦ absurd h heqX,
      show (a i * X v i + b i) - (a i * boxMin2D X i + b i) = a i * (X v i - boxMin2D X i) by ring,
      show (a i * boxMax2D X i + b i) - (a i * boxMin2D X i + b i) =
        a i * (boxMax2D X i - boxMin2D X i) by ring, mul_div_mul_left _ _ (ha i).ne']

end PCACovarianceAndScaling

/-! ### Relevancy Maps, LOO Tuning, Unclassifiable Regions, and Shrunk Interior (§2.4–2.5, §3.1) -/

section RelevancyMapsAndLearningOptimization

/-- Per-cluster relevancy map `M_i(p)` (``): equals
`relevancyCoeff cls X_T H lam (w_T p) (w_0 p)` when `w_T p` is classified into cluster `i`, and
`0` otherwise. -/
noncomputable def relevancyMapValue {V P : Type*} [Fintype V] {N_C k : ℕ}
    (cls : V → Fin N_C) (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    (w_T w_0 : P → EuclideanSpace ℝ (Fin k)) (i : Fin N_C) (p : P) : ℝ := by classical
  exact if IsClassifiedInto cls X_T H (w_T p) i then
    relevancyCoeff cls X_T H lam (w_T p) (w_0 p) else 0
lemma relevancyMapValue_def {V P : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ) (w_T w_0 : P → EuclideanSpace ℝ (Fin k))
    (i : Fin N_C) (p : P) : relevancyMapValue cls X_T H lam w_T w_0 i p = (by classical
      exact if IsClassifiedInto cls X_T H (w_T p) i then
        relevancyCoeff cls X_T H lam (w_T p) (w_0 p) else 0) := rfl

/-- When `w_T p` is classified into cluster `i`, `relevancyMapValue` equals `relevancyCoeff`. -/
theorem relevancyMapValue_eq_of_isClassifiedInto {V P : Type*} [Fintype V] {N_C k : ℕ}
    (cls : V → Fin N_C) (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    (w_T w_0 : P → EuclideanSpace ℝ (Fin k)) {i : Fin N_C} {p : P}
    (hi : IsClassifiedInto cls X_T H (w_T p) i) : relevancyMapValue cls X_T H lam w_T w_0 i p =
      relevancyCoeff cls X_T H lam (w_T p) (w_0 p) := by classical
  rw [relevancyMapValue_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- When `w_T p` is not classified into cluster `i`, `relevancyMapValue` vanishes. -/
theorem relevancyMapValue_eq_zero_of_not_isClassifiedInto {V P : Type*} [Fintype V] {N_C k : ℕ}
    (cls : V → Fin N_C) (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    (w_T w_0 : P → EuclideanSpace ℝ (Fin k)) {i : Fin N_C} {p : P}
    (hnot : ¬ IsClassifiedInto cls X_T H (w_T p) i) :
    relevancyMapValue cls X_T H lam w_T w_0 i p = 0 := by classical
  rw [relevancyMapValue_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- When `w_T p` is an outlier, `relevancyMapValue` vanishes for every cluster `i`. -/
theorem relevancyMapValue_of_isOutlier {V P : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ) (w_T w_0 : P → EuclideanSpace ℝ (Fin k))
    (i : Fin N_C) {p : P} (hout : IsOutlier X_T H (w_T p)) :
    relevancyMapValue cls X_T H lam w_T w_0 i p = 0 :=
  relevancyMapValue_eq_zero_of_not_isClassifiedInto cls X_T H lam w_T w_0 fun h ↦
    not_isOutlier_of_isClassifiedInto h hout

/-- For `0 < lam`, `relevancyMapValue` always lies in `[0, 1]`. -/
theorem relevancyMapValue_mem_Icc {V P : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w_T w_0 : P → EuclideanSpace ℝ (Fin k)) (i : Fin N_C) (p : P) :
    relevancyMapValue cls X_T H lam w_T w_0 i p ∈ Set.Icc (0 : ℝ) 1 := by classical
  rw [relevancyMapValue_def]; split_ifs
  · exact relevancyCoeff_mem_Icc cls X_T H hlam (w_T p) (w_0 p)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Disjointness across clusters: if all nearest training points of `w_T p` share the same label,
then `relevancyMapValue ... i p > 0` forces `relevancyMapValue ... j p = 0` for every `j ≠ i`. -/
theorem relevancyMapValue_eq_zero_of_ne {V P : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ) (w_T w_0 : P → EuclideanSpace ℝ (Fin k))
    {i j : Fin N_C} {p : P} (hij : j ≠ i)
    (hagree : ∀ v₁ v₂, (∀ u, ‖w_T p - X_T v₁‖ ≤ ‖w_T p - X_T u‖) →
      (∀ u, ‖w_T p - X_T v₂‖ ≤ ‖w_T p - X_T u‖) → cls v₁ = cls v₂)
    (hpos : 0 < relevancyMapValue cls X_T H lam w_T w_0 i p) :
    relevancyMapValue cls X_T H lam w_T w_0 j p = 0 := by classical
  have hi : IsClassifiedInto cls X_T H (w_T p) i := by
    by_contra hnot
    rw [relevancyMapValue_eq_zero_of_not_isClassifiedInto cls X_T H lam w_T w_0 hnot] at hpos
    exact lt_irrefl 0 hpos
  exact relevancyMapValue_eq_zero_of_not_isClassifiedInto cls X_T H lam w_T w_0 fun hj ↦
    hij (isClassifiedInto_unique_of_minimizers_agree hj hi hagree)

/-- Default Chebyshev window radius set `{3, 4, 5}` used for multi-scale relevancy maps. -/
def radii345 : Finset ℕ := {3, 4, 5}
lemma radii345_nonempty : radii345.Nonempty := ⟨3, by decide⟩
lemma card_radii345 : radii345.card = 3 := by decide

/-- Final multi-scale relevancy map `M_i^f(p) = max_{r ∈ R} M_i^r(p)` (``)
over a nonempty finite set of radii `R`. -/
def finalRelevancyMap {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) (p : P) : ℝ := R.sup' hR fun r ↦ M i r p
lemma finalRelevancyMap_def {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) (p : P) :
    finalRelevancyMap R hR M i p = R.sup' hR fun r ↦ M i r p := rfl

/-- Scale dominance: for every `r ∈ R`, `M i r p ≤ finalRelevancyMap R hR M i p`. -/
theorem le_finalRelevancyMap {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) {r : ℕ} (hr : r ∈ R) (p : P) :
    M i r p ≤ finalRelevancyMap R hR M i p := Finset.le_sup' (fun s ↦ M i s p) hr

/-- Upper bound on `finalRelevancyMap` from uniform per-scale upper bounds. -/
theorem finalRelevancyMap_le {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) (p : P) {C : ℝ} (hC : ∀ r ∈ R, M i r p ≤ C) :
    finalRelevancyMap R hR M i p ≤ C := Finset.sup'_le hR (fun r ↦ M i r p) hC

/-- Range preservation: if every `r ∈ R` gives `M i r p ∈ [0, 1]`, then so does `finalRelevancyMap`.
-/
theorem finalRelevancyMap_mem_Icc {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) (p : P)
    (hIcc : ∀ r ∈ R, M i r p ∈ Set.Icc (0 : ℝ) 1) :
    finalRelevancyMap R hR M i p ∈ Set.Icc (0 : ℝ) 1 :=
  have ⟨r₀, hr₀⟩ := hR; ⟨(hIcc r₀ hr₀).1.trans (le_finalRelevancyMap R hR M i hr₀ p),
    finalRelevancyMap_le R hR M i p fun r hr ↦ (hIcc r hr).2⟩

/-- Range preservation for `finalRelevancyMap` built from `relevancyMapValue` when `0 < lam`. -/
theorem finalRelevancyMap_relevancyMapValue_mem_Icc {V P : Type*} [Fintype V] {N_C k : ℕ}
    (R : Finset ℕ) (hR : R.Nonempty) (cls : V → Fin N_C)
    (X_T : ℕ → V → EuclideanSpace ℝ (Fin k)) (H : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (w_T w_0 : ℕ → P → EuclideanSpace ℝ (Fin k)) (i : Fin N_C) (p : P) :
    finalRelevancyMap R hR (fun j r q ↦ relevancyMapValue cls (X_T r) H lam (w_T r) (w_0 r) j q)
      i p ∈ Set.Icc (0 : ℝ) 1 := finalRelevancyMap_mem_Icc R hR _ i p fun r _ ↦
  relevancyMapValue_mem_Icc cls (X_T r) H hlam (w_T r) (w_0 r) i p

/-- When all scale maps are nonnegative on `R`, `finalRelevancyMap R hR M i p = 0` iff every scale
`r ∈ R` vanishes at `p`. -/
theorem finalRelevancyMap_eq_zero_iff {N_C : ℕ} {P : Type*} (R : Finset ℕ) (hR : R.Nonempty)
    (M : Fin N_C → ℕ → P → ℝ) (i : Fin N_C) (p : P) (hnn : ∀ r ∈ R, 0 ≤ M i r p) :
    finalRelevancyMap R hR M i p = 0 ↔ ∀ r ∈ R, M i r p = 0 :=
  ⟨fun hz r hr ↦ le_antisymm (hz ▸ le_finalRelevancyMap R hR M i hr p) (hnn r hr),
   fun hz ↦ have ⟨r₀, hr₀⟩ := hR; le_antisymm (finalRelevancyMap_le R hR M i p fun r hr ↦
     (hz r hr).le) ((hnn r₀ hr₀).trans (le_finalRelevancyMap R hR M i hr₀ p))⟩

/-- Unclassifiable region predicate (``): a segmented area `S` of cluster
`a` is unclassifiable over scale set `R` when `M a r p = 0` for every `p ∈ S` and `r ∈ R`. -/
def IsUnclassifiable {N_C : ℕ} {P : Type*} (M : Fin N_C → ℕ → P → ℝ)
    (a : Fin N_C) (S : Finset P) (R : Finset ℕ) : Prop := ∀ p ∈ S, ∀ r ∈ R, M a r p = 0
lemma isUnclassifiable_def {N_C : ℕ} {P : Type*} (M : Fin N_C → ℕ → P → ℝ) (a : Fin N_C)
    (S : Finset P) (R : Finset ℕ) :
    IsUnclassifiable M a S R = (∀ p ∈ S, ∀ r ∈ R, M a r p = 0) := rfl
@[simp, grind =] lemma isUnclassifiable_iff {N_C : ℕ} {P : Type*} (M : Fin N_C → ℕ → P → ℝ)
    (a : Fin N_C) (S : Finset P) (R : Finset ℕ) :
    IsUnclassifiable M a S R ↔ ∀ p ∈ S, ∀ r ∈ R, M a r p = 0 := Iff.rfl

/-- Characterization of unclassifiable regions via `finalRelevancyMap`. -/
theorem isUnclassifiable_iff_final_zero {N_C : ℕ} {P : Type*} (M : Fin N_C → ℕ → P → ℝ)
    (a : Fin N_C) (S : Finset P) (R : Finset ℕ) (hR : R.Nonempty)
    (hnn : ∀ p ∈ S, ∀ r ∈ R, 0 ≤ M a r p) :
    IsUnclassifiable M a S R ↔ ∀ p ∈ S, finalRelevancyMap R hR M a p = 0 := by
  rw [isUnclassifiable_iff]
  exact forall₂_congr fun p hp ↦ (finalRelevancyMap_eq_zero_iff R hR M a p (hnn p hp)).symm

/-- Specialization of `isUnclassifiable_iff_final_zero` to `relevancyMapValue` when `0 < lam`. -/
theorem isUnclassifiable_relevancyMapValue_iff_final_zero {V P : Type*} [Fintype V] {N_C k : ℕ}
    (cls : V → Fin N_C) (X_T : ℕ → V → EuclideanSpace ℝ (Fin k)) (H : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (w_T w_0 : ℕ → P → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (S : Finset P) (R : Finset ℕ) (hR : R.Nonempty) :
    IsUnclassifiable (fun j r q ↦ relevancyMapValue cls (X_T r) H lam (w_T r) (w_0 r) j q) a S R ↔
      ∀ p ∈ S, finalRelevancyMap R hR
        (fun j r q ↦ relevancyMapValue cls (X_T r) H lam (w_T r) (w_0 r) j q) a p = 0 :=
  isUnclassifiable_iff_final_zero _ a S R hR fun p _ r _ ↦
    (relevancyMapValue_mem_Icc cls (X_T r) H hlam (w_T r) (w_0 r) a p).1

/-- Leave-one-out (`LOO`) correct classification predicate: holding out vertex `v` from `V`, the
evolved query state `x_wT v` is classified via `IsClassifiedInto` into its true cluster `cls v`
among the remaining labeled vertices `{u : V // u ≠ v}`. -/
def IsLooCorrect {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T_rem : (v : V) → {u : V // u ≠ v} → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_wT : V → EuclideanSpace ℝ (Fin k)) (v : V) : Prop :=
  IsClassifiedInto (fun u : {u : V // u ≠ v} ↦ cls u.1) (X_T_rem v) H (x_wT v) (cls v)
lemma isLooCorrect_def {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T_rem : (v : V) → {u : V // u ≠ v} → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_wT : V → EuclideanSpace ℝ (Fin k)) (v : V) : IsLooCorrect cls X_T_rem H x_wT v =
      IsClassifiedInto (fun u : {u : V // u ≠ v} ↦ cls u.1) (X_T_rem v) H (x_wT v) (cls v) := rfl

/-- Leave-one-out incorrect classification predicate: `x_wT v` is classified into some cluster
`b ≠ cls v`. -/
def IsLooIncorrect {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T_rem : (v : V) → {u : V // u ≠ v} → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_wT : V → EuclideanSpace ℝ (Fin k)) (v : V) : Prop :=
  ∃ b, b ≠ cls v ∧ IsClassifiedInto (fun u : {u : V // u ≠ v} ↦ cls u.1) (X_T_rem v) H (x_wT v) b
lemma isLooIncorrect_def {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T_rem : (v : V) → {u : V // u ≠ v} → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_wT : V → EuclideanSpace ℝ (Fin k)) (v : V) : IsLooIncorrect cls X_T_rem H x_wT v =
      (∃ b, b ≠ cls v ∧
        IsClassifiedInto (fun u : {u : V // u ≠ v} ↦ cls u.1) (X_T_rem v) H (x_wT v) b) := rfl

/-- Three-way partition of LOO outcomes when `2 ≤ Fintype.card V` and nearest neighbors agree
on labels at every held-out point: `correct + incorrect + outliers = Fintype.card V`. -/
theorem loo_partition_card_eq {V : Type*} [Fintype V] {N_C k : ℕ} (hV : 2 ≤ Fintype.card V)
    (cls : V → Fin N_C) (X_T_rem : (v : V) → {u : V // u ≠ v} → EuclideanSpace ℝ (Fin k))
    (H : ℝ) (x_wT : V → EuclideanSpace ℝ (Fin k))
    (hagree : ∀ v (u₁ u₂ : {u : V // u ≠ v}),
      (∀ w, ‖x_wT v - X_T_rem v u₁‖ ≤ ‖x_wT v - X_T_rem v w‖) →
      (∀ w, ‖x_wT v - X_T_rem v u₂‖ ≤ ‖x_wT v - X_T_rem v w‖) → cls u₁.1 = cls u₂.1) : (by
      classical
      exact (Finset.univ.filter fun v ↦ IsLooCorrect cls X_T_rem H x_wT v).card +
        (Finset.univ.filter fun v ↦ IsLooIncorrect cls X_T_rem H x_wT v).card +
        (Finset.univ.filter fun v ↦ IsOutlier (X_T_rem v) H (x_wT v)).card =
        Fintype.card V) := by classical
  let sC := Finset.univ.filter fun v ↦ IsLooCorrect cls X_T_rem H x_wT v
  let sI := Finset.univ.filter fun v ↦ IsLooIncorrect cls X_T_rem H x_wT v
  let sO := Finset.univ.filter fun v ↦ IsOutlier (X_T_rem v) H (x_wT v)
  have hnonemp : ∀ v : V, Nonempty {u : V // u ≠ v} := fun v ↦ by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
      by_contra hne; exact hemp.false ⟨a, fun h ↦ hemp.false ⟨b, Ne.symm (h ▸ hne)⟩⟩
    omega
  have hdCI : Disjoint sC sI := Finset.disjoint_filter.mpr fun v _ hc ⟨b, hne, hb⟩ ↦
    hne (isClassifiedInto_unique_of_minimizers_agree hb hc (hagree v))
  have hdCO : Disjoint sC sO := Finset.disjoint_filter.mpr fun _ _ hc ho ↦
    not_isOutlier_of_isClassifiedInto hc ho
  have hdIO : Disjoint sI sO := Finset.disjoint_filter.mpr fun _ _ ⟨_, _, hb⟩ ho ↦
    not_isOutlier_of_isClassifiedInto hb ho
  have hunion : sC ∪ sI ∪ sO = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sC, sI, sO]
    by_cases ho : IsOutlier (X_T_rem v) H (x_wT v)
    · exact Or.inr ho
    · have := hnonemp v
      obtain ⟨b, hb⟩ := (exists_isClassifiedInto_iff_not_isOutlier
        (fun u : {u : V // u ≠ v} ↦ cls u.1) (X_T_rem v) H (x_wT v)).mpr ho
      exact Or.inl (if hbc : b = cls v then Or.inl (by rw [isLooCorrect_def, ← hbc]; exact hb)
        else Or.inr ⟨b, hbc, hb⟩)
  rw [← Finset.card_union_of_disjoint hdCI, ← Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hdCO, hdIO⟩), hunion, Finset.card_univ]

/-- Number of correctly classified observations `N_B` in a dataset `S : Finset V`. -/
noncomputable def looCorrectCount {V : Type*} (S : Finset V) (correct : V → Prop) : ℕ := by
  classical
  exact (S.filter correct).card
lemma looCorrectCount_def {V : Type*} (S : Finset V) (correct : V → Prop) :
    looCorrectCount S correct = (by classical exact (S.filter correct).card) := rfl
lemma looCorrectCount_le_card {V : Type*} (S : Finset V) (correct : V → Prop) :
    looCorrectCount S correct ≤ S.card := by classical
  exact Finset.card_filter_le S correct

/-- Leave-one-out success rate `N_B / N_V` over a finite dataset `S : Finset V`. -/
noncomputable def looSuccessRate {V : Type*} (S : Finset V) (correct : V → Prop) : ℝ :=
  (looCorrectCount S correct : ℝ) / (S.card : ℝ)
lemma looSuccessRate_def {V : Type*} (S : Finset V) (correct : V → Prop) :
    looSuccessRate S correct = (looCorrectCount S correct : ℝ) / (S.card : ℝ) := rfl

/-- `looSuccessRate S correct` lies in `[0, 1]`. -/
theorem looSuccessRate_mem_Icc {V : Type*} (S : Finset V) (correct : V → Prop) :
    looSuccessRate S correct ∈ Set.Icc (0 : ℝ) 1 := by
  rw [looSuccessRate_def, Set.mem_Icc]; refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (looCorrectCount_le_card S _))

/-- Existence of a parameter tuple in a nonempty finite grid `grid` maximizing `looCorrectCount`.
-/
theorem exists_max_looCorrectCount {V Θ : Type*} (S : Finset V) (grid : Finset Θ)
    (hgrid : grid.Nonempty) (eval : Θ → V → Prop) :
    ∃ θ_opt ∈ grid, ∀ θ ∈ grid, looCorrectCount S (eval θ) ≤ looCorrectCount S (eval θ_opt) :=
  Finset.exists_max_image grid (fun θ ↦ looCorrectCount S (eval θ)) hgrid

/-- Existence of a parameter tuple in a nonempty finite grid `grid` maximizing `looSuccessRate`. -/
theorem exists_max_looSuccessRate {V Θ : Type*} (S : Finset V) (grid : Finset Θ)
    (hgrid : grid.Nonempty) (eval : Θ → V → Prop) :
    ∃ θ_opt ∈ grid, ∀ θ ∈ grid, looSuccessRate S (eval θ) ≤ looSuccessRate S (eval θ_opt) :=
  let ⟨θ_opt, hmem, hmax⟩ := exists_max_looCorrectCount S grid hgrid eval
  ⟨θ_opt, hmem, fun θ hθ ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmax θ hθ))
    (Nat.cast_nonneg _)⟩

/-- Discrete tuning grid for `K₁, K₂ ∈ {100, 200, ..., 5000}` (50 values with step 100). -/
noncomputable def kGrid : Finset ℝ := (Finset.Icc (1 : ℕ) 50).image fun m : ℕ ↦ (m : ℝ) * 100
/-- Discrete tuning grid for `δ ∈ {0.001, 0.002, ..., 0.1}` (100 values with step 0.001). -/
noncomputable def deltaGrid : Finset ℝ := (Finset.Icc (1 : ℕ) 100).image fun m : ℕ ↦ (m : ℝ) / 1000
/-- Full 3-parameter tuning grid `kGrid ×ˢ (kGrid ×ˢ deltaGrid)` over `(K₁, K₂, δ)`. -/
noncomputable def paramGrid2D : Finset (ℝ × ℝ × ℝ) := kGrid ×ˢ (kGrid ×ˢ deltaGrid)

lemma card_kGrid : kGrid.card = 50 := by
  rw [kGrid, Finset.card_image_of_injective]; · simp
  · intro a b hab; dsimp only at hab; exact @Nat.cast_injective ℝ _ _ _ _ (by linarith)
lemma card_deltaGrid : deltaGrid.card = 100 := by
  rw [deltaGrid, Finset.card_image_of_injective]; · simp
  · intro a b hab; dsimp only at hab; exact @Nat.cast_injective ℝ _ _ _ _ (by linarith)
/-- Total discrete parameter grid cardinality: `50 * 50 * 100 = 250000`. -/
theorem card_paramGrid2D : paramGrid2D.card = 250000 := by
  rw [paramGrid2D, Finset.card_product, Finset.card_product, card_kGrid, card_deltaGrid]

/-- All three reported optimal parameter tuples from `LDS125`, `LDS125adj`, and `LDS118` belong to
`paramGrid2D`. -/
theorem optimal_params_mem_paramGrid2D :
    ((2800 : ℝ), (4700 : ℝ), (0.004 : ℝ)) ∈ paramGrid2D ∧
      ((4600 : ℝ), (1700 : ℝ), (0.002 : ℝ)) ∈ paramGrid2D ∧
      ((3100 : ℝ), (1500 : ℝ), (0.003 : ℝ)) ∈ paramGrid2D := by
  simp only [paramGrid2D, Finset.mem_product, kGrid, deltaGrid, Finset.mem_image, Finset.mem_Icc]
  exact ⟨⟨⟨28, by omega, by norm_num⟩, ⟨47, by omega, by norm_num⟩, ⟨4, by omega, by norm_num⟩⟩,
    ⟨⟨46, by omega, by norm_num⟩, ⟨17, by omega, by norm_num⟩, ⟨2, by omega, by norm_num⟩⟩,
    ⟨⟨31, by omega, by norm_num⟩, ⟨15, by omega, by norm_num⟩, ⟨3, by omega, by norm_num⟩⟩⟩

/-- **Topology optimization (count preservation)**: removing observations in `S \ S'` that were
not correctly classified while preserving remaining classifications guarantees
`looCorrectCount S correct ≤ looCorrectCount S' correct'`. -/
theorem looCorrectCount_le_of_subset_not_correct {V : Type*} {S S' : Finset V}
    {correct correct' : V → Prop} (hrem : ∀ v ∈ S, v ∉ S' → ¬ correct v)
    (hpres : ∀ v ∈ S', correct v → correct' v) :
    looCorrectCount S correct ≤ looCorrectCount S' correct' := by classical
  refine Finset.card_le_card fun v hv ↦ ?_; rw [Finset.mem_filter] at hv ⊢
  have hvS' : v ∈ S' := by by_contra hnot; exact hrem v hv.1 hnot hv.2
  exact ⟨hvS', hpres v hvS' hv.2⟩

/-- **Topology optimization (success-rate monotonicity)**: under `S' ⊆ S` with `S'.Nonempty`,
removing only non-correctly-classified entries never decreases `looSuccessRate`. -/
theorem looSuccessRate_le_of_subset_not_correct {V : Type*} {S S' : Finset V} (hsub : S' ⊆ S)
    (hS' : S'.Nonempty) {correct correct' : V → Prop} (hrem : ∀ v ∈ S, v ∉ S' → ¬ correct v)
    (hpres : ∀ v ∈ S', correct v → correct' v) :
    looSuccessRate S correct ≤ looSuccessRate S' correct' := by
  have hle : S'.card ≤ S.card := Finset.card_le_card hsub
  have hS'p : (0 : ℝ) < S'.card := Nat.cast_pos.mpr hS'.card_pos
  rw [looSuccessRate_def, looSuccessRate_def,
    div_le_div_iff₀ (lt_of_lt_of_le hS'p (Nat.cast_le.mpr hle)) hS'p]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (looCorrectCount_le_of_subset_not_correct
    hrem hpres)) hS'p.le).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle)
      (Nat.cast_nonneg _))

/-- **Topology optimization (strict success-rate improvement)**: if `S' ⊂ S` is nonempty, every
removed entry in `S \ S'` was not correctly classified, remaining correct entries stay correct,
and `0 < looCorrectCount S correct`, then `looSuccessRate S correct < looSuccessRate S' correct'`.
-/
theorem looSuccessRate_lt_of_ssubset_not_correct {V : Type*} {S S' : Finset V} (hssub : S' ⊂ S)
    (hS' : S'.Nonempty) {correct correct' : V → Prop} (hrem : ∀ v ∈ S, v ∉ S' → ¬ correct v)
    (hpres : ∀ v ∈ S', correct v → correct' v) (hpos : 0 < looCorrectCount S correct) :
    looSuccessRate S correct < looSuccessRate S' correct' := by
  have hcnt := looCorrectCount_le_of_subset_not_correct hrem hpres
  have hlt : S'.card < S.card := Finset.card_lt_card hssub
  have hS'p : (0 : ℝ) < S'.card := Nat.cast_pos.mpr hS'.card_pos
  rw [looSuccessRate_def, looSuccessRate_def,
    div_lt_div_iff₀ (lt_trans hS'p (Nat.cast_lt.mpr hlt)) hS'p]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) hS'p.le).trans_lt
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr (lt_of_lt_of_le hpos hcnt)))

/-- Sharpness edge case for `looSuccessRate_lt_of_ssubset_not_correct`: if `looCorrectCount = 0`
and `correct' = correct`, removing unclassifiable entries keeps `looSuccessRate` at `0`. -/
theorem exists_looSuccessRate_eq_zero_of_ssubset :
    ∃ (S S' : Finset (Fin 3)) (correct : Fin 3 → Prop),
      S' ⊂ S ∧ S'.Nonempty ∧ (∀ v ∈ S, v ∉ S' → ¬ correct v) ∧
      looCorrectCount S correct = 0 ∧ looSuccessRate S correct = looSuccessRate S' correct := by
  refine ⟨Finset.univ, {0, 1}, fun _ ↦ False, by decide, ⟨0, by decide⟩, fun _ _ _ h ↦ h, ?_, ?_⟩
  · classical simp [looCorrectCount_def]
  · classical simp [looSuccessRate_def, looCorrectCount_def]

/-- Exact arithmetic verification of Table 2 (``), row 1 (`LDS125`). -/
theorem table2_lds125_spec : 105 + 16 + 4 = 125 ∧ (105 : ℝ) / 125 = 0.84 := by norm_num
/-- Exact arithmetic verification of Table 2 (``), row 2 (`LDS125adj`). -/
theorem table2_lds125adj_spec : 113 + 10 + 2 = 125 ∧ (113 : ℝ) / 125 = 0.904 := by norm_num
/-- Exact arithmetic verification of Table 2 (``), row 3 (`LDS118`). -/
theorem table2_lds118_spec :
    117 + 0 + 1 = 118 ∧ (0.9915 : ℝ) < (117 : ℝ) / 118 ∧ (117 : ℝ) / 118 < 0.9916 := by norm_num
/-- Strict increase of Table 2 learning success rates across the three stages. -/
theorem table2_successRate_strictMono :
    (105 : ℝ) / 125 < 113 / 125 ∧ (113 : ℝ) / 125 < 117 / 118 := by norm_num

/-- Shrunk interior of a finite region `S : Finset (Fin k → ℤ)` at Chebyshev margin `r`:
the set of pixels `p ∈ S` whose Chebyshev distance to every pixel outside `S` exceeds `r`. -/
noncomputable def shrunkInterior {k : ℕ} (S : Finset (Fin k → ℤ)) (r : ℕ) :
    Finset (Fin k → ℤ) := by classical exact S.filter fun p ↦ ∀ q, q ∉ S → r < chebyshevDistZ p q
lemma shrunkInterior_def {k : ℕ} (S : Finset (Fin k → ℤ)) (r : ℕ) : shrunkInterior S r =
    (by classical exact S.filter fun p ↦ ∀ q, q ∉ S → r < chebyshevDistZ p q) := rfl
@[simp, grind =] theorem mem_shrunkInterior_iff {k : ℕ} (S : Finset (Fin k → ℤ)) (r : ℕ)
    (p : Fin k → ℤ) :
    p ∈ shrunkInterior S r ↔ p ∈ S ∧ ∀ q, q ∉ S → r < chebyshevDistZ p q := by classical
  rw [shrunkInterior_def, Finset.mem_filter]
lemma shrunkInterior_subset {k : ℕ} (S : Finset (Fin k → ℤ)) (r : ℕ) :
    shrunkInterior S r ⊆ S := by classical exact Finset.filter_subset _ S

/-- Geometric characterization of `shrunkInterior`: `p ∈ shrunkInterior S r` iff the entire
closed Chebyshev ball `{q | chebyshevDistZ p q ≤ r}` is contained in `S`. -/
theorem mem_shrunkInterior_iff_ball_subset {k : ℕ} (S : Finset (Fin k → ℤ)) (r : ℕ)
    (p : Fin k → ℤ) : p ∈ shrunkInterior S r ↔ ∀ q, chebyshevDistZ p q ≤ r → q ∈ S := by
  rw [mem_shrunkInterior_iff]
  refine ⟨fun ⟨_, hout⟩ q hle ↦ by by_contra h; exact absurd (hout q h) (not_lt_of_ge hle),
    fun hb ↦ ⟨hb p (by simp), fun q hq ↦ by by_contra hle; exact hq (hb q (not_lt.mp hle))⟩⟩

/-- 2D square containment theorem: a pixel `p : Fin 2 → ℤ` belongs to `shrunkInterior S r` iff
the entire Chebyshev square `chebyshevSquare (p 0, p 1) r` is contained in `S`. -/
theorem chebyshevSquare_subset_of_mem_shrunkInterior (S : Finset (Fin 2 → ℤ)) (r : ℕ)
    (p : Fin 2 → ℤ) :
    p ∈ shrunkInterior S r ↔ ∀ q ∈ chebyshevSquare (p 0, p 1) r, ![q.1, q.2] ∈ S := by
  rw [mem_shrunkInterior_iff_ball_subset]
  have hp_eq : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  refine ⟨fun hb q hq ↦ hb ![q.1, q.2] (by
      rw [chebyshevDistZ_comm, ← hp_eq]
      exact (mem_chebyshevSquare_iff_chebyshevDistZ _ q r).mp hq),
    fun hsq q hq ↦ by
      have hq_eq : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      simpa [hq_eq] using hsq (q 0, q 1) (by
        rw [mem_chebyshevSquare_iff_chebyshevDistZ, chebyshevDistZ_comm, hp_eq, hq_eq]
        exact hq)⟩

/-- Antitonicity of `shrunkInterior` in the radius `r`: larger margins produce smaller interiors. -/
theorem shrunkInterior_anti {k : ℕ} (S : Finset (Fin k → ℤ)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    shrunkInterior S r₂ ⊆ shrunkInterior S r₁ := fun p hp ↦ by
  rw [mem_shrunkInterior_iff] at hp ⊢; exact ⟨hp.1, fun q hq ↦ lt_of_le_of_lt hr (hp.2 q hq)⟩

@[simp] theorem shrunkInterior_zero {k : ℕ} (S : Finset (Fin k → ℤ)) :
    shrunkInterior S 0 = S := by
  ext p; rw [mem_shrunkInterior_iff]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq ↦ by
    by_contra h0
    exact hq (((chebyshevDistZ_eq_zero_iff p q).mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))) ▸ hp)⟩⟩

/-- Mean relevancy computed over `shrunkInterior S r` via `ProbabilityTheory.finsetSampleMean`. -/
noncomputable def interiorMeanRelevancy {k : ℕ} (M : (Fin k → ℤ) → ℝ) (S : Finset (Fin k → ℤ))
    (r : ℕ) : ℝ := ProbabilityTheory.finsetSampleMean (shrunkInterior S r) M
lemma interiorMeanRelevancy_def {k : ℕ} (M : (Fin k → ℤ) → ℝ) (S : Finset (Fin k → ℤ)) (r : ℕ) :
    interiorMeanRelevancy M S r = ProbabilityTheory.finsetSampleMean (shrunkInterior S r) M := rfl

/-- If `M p ∈ [0, 1]` on `shrunkInterior S r`, then `interiorMeanRelevancy M S r ∈ [0, 1]`. -/
theorem interiorMeanRelevancy_mem_Icc {k : ℕ} (M : (Fin k → ℤ) → ℝ) (S : Finset (Fin k → ℤ))
    (r : ℕ) (hIcc : ∀ p ∈ shrunkInterior S r, M p ∈ Set.Icc (0 : ℝ) 1) :
    interiorMeanRelevancy M S r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [interiorMeanRelevancy_def, ProbabilityTheory.finsetSampleMean_apply]
  rcases (shrunkInterior S r).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hpos : (0 : ℝ) < ((shrunkInterior S r).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun p hp ↦ (hIcc p hp).1) hpos.le,
      (div_le_one hpos).mpr ((Finset.sum_le_sum fun p hp ↦ (hIcc p hp).2).trans_eq (by simp))⟩

/-- Pointwise comparison on a nonempty shrunk interior yields strict monotonicity of
`interiorMeanRelevancy`. -/
theorem interiorMeanRelevancy_lt_of_lt {k : ℕ} (M₁ M₂ : (Fin k → ℤ) → ℝ) (S : Finset (Fin k → ℤ))
    (r : ℕ) (hne : (shrunkInterior S r).Nonempty)
    (hlt : ∀ p ∈ shrunkInterior S r, M₁ p < M₂ p) :
    interiorMeanRelevancy M₁ S r < interiorMeanRelevancy M₂ S r := by
  rw [interiorMeanRelevancy_def, interiorMeanRelevancy_def,
    ProbabilityTheory.finsetSampleMean_apply, ProbabilityTheory.finsetSampleMean_apply]
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty hne hlt)
    (Nat.cast_pos.mpr hne.card_pos)

end RelevancyMapsAndLearningOptimization

/-! ### Concrete End-to-End Pipeline Witness -/

section EndToEndWitness

/-- Concrete `4 × 4` 17-channel Sentinel-2 test image (`redIdx = 0`, `nirIdx = 1`). -/
noncomputable def witnessImg17 : Fin 4 → Fin 4 → Fin 17 → ℝ := fun i j c ↦
  if c = 0 then 1 else if c = 1 then (if i = 0 ∨ i = 3 then 3 else 1)
  else if c = 2 then (if i.1 < 2 then 0 else 2)
  else if c = 3 then (if j.1 < 2 then 0 else 1) else 0

/-- 18-channel image produced from `witnessImg17` via `appendNdviChannel 0 1`. -/
noncomputable def witnessImg18 : Fin 4 → Fin 4 → Fin 18 → ℝ := appendNdviChannel 0 1 witnessImg17
/-- Four corner pixels `(0, 0), (0, 3), (3, 0), (3, 3)` of the `4 × 4` image. -/
def witnessCornerPixels : Fin 4 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 3) | 2 => (3, 0) | 3 => (3, 3)
/-- 72-dimensional feature vectors extracted at radius `r = 1` around the 4 corner pixels. -/
noncomputable def witnessFeatures : Fin 4 → EuclideanSpace ℝ (Fin (18 * 4)) :=
  fun v ↦ sentinelFeatureVec72 0 1 witnessImg17 (witnessCornerPixels v) 1

private lemma witness_ndvi_vals (i j : Fin 4) :
    witnessImg18 i j 17 = if i = 0 ∨ i = 3 then 1 / 2 else 0 := by
  simp only [witnessImg18, appendNdviChannel_last, witnessImg17, Fin.isValue, Fin.reduceEq,
    ite_false, ite_true, ndvi_apply]; split_ifs <;> norm_num
private lemma witness_lt2 {z : ℤ} (h0 : -1 ≤ z) (h1 : z ≤ 1) : (reflectIndex 4 z).1 < 2 := by
  have h : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases h with rfl | rfl | rfl <;> decide
private lemma witness_ge2 {z : ℤ} (h0 : 2 ≤ z) (h1 : z ≤ 4) : ¬ (reflectIndex 4 z).1 < 2 := by
  have h : z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases h with rfl | rfl | rfl <;> decide

private lemma witness_patch_band2 (v : Fin 4) (q : ℤ × ℤ)
    (hq : q ∈ chebyshevSquare ((witnessCornerPixels v).1.1, (witnessCornerPixels v).2.1) 1) :
    witnessImg18 (reflectIndex 4 q.1) (reflectIndex 4 q.2) 2 = if v.1 < 2 then 0 else 2 := by
  rw [mem_chebyshevSquare_iff, max_le_iff] at hq; have hq1 := hq.1
  rw [witnessImg18, show (2 : Fin 18) = (2 : Fin 17).castSucc from rfl,
    appendNdviChannel_castSucc]; simp only [witnessImg17, Fin.reduceEq, ite_false]
  fin_cases v <;> [
    (change (q.1 - 0).natAbs ≤ 1 at hq1; simp [witness_lt2 (z := q.1) (by omega) (by omega)]);
    (change (q.1 - 0).natAbs ≤ 1 at hq1; simp [witness_lt2 (z := q.1) (by omega) (by omega)]);
    (change (q.1 - 3).natAbs ≤ 1 at hq1; simp [witness_ge2 (z := q.1) (by omega) (by omega)]);
    (change (q.1 - 3).natAbs ≤ 1 at hq1; simp [witness_ge2 (z := q.1) (by omega) (by omega)])]
private lemma witness_patch_band3 (v : Fin 4) (q : ℤ × ℤ)
    (hq : q ∈ chebyshevSquare ((witnessCornerPixels v).1.1, (witnessCornerPixels v).2.1) 1) :
    witnessImg18 (reflectIndex 4 q.1) (reflectIndex 4 q.2) 3 = if v = 0 ∨ v = 2 then 0 else 1 := by
  rw [mem_chebyshevSquare_iff, max_le_iff] at hq; have hq2 := hq.2
  rw [witnessImg18, show (3 : Fin 18) = (3 : Fin 17).castSucc from rfl,
    appendNdviChannel_castSucc]; simp only [witnessImg17, Fin.reduceEq, ite_false]
  fin_cases v <;> [
    (change (q.2 - 0).natAbs ≤ 1 at hq2; simp [witness_lt2 (z := q.2) (by omega) (by omega)]);
    (change (q.2 - 3).natAbs ≤ 1 at hq2; simp [witness_ge2 (z := q.2) (by omega) (by omega)]);
    (change (q.2 - 0).natAbs ≤ 1 at hq2; simp [witness_lt2 (z := q.2) (by omega) (by omega)]);
    (change (q.2 - 3).natAbs ≤ 1 at hq2; simp [witness_ge2 (z := q.2) (by omega) (by omega)])]
private lemma witness_windowMean_const {M N C : ℕ} [NeZero M] [NeZero N]
    (img : Fin M → Fin N → Fin C → ℝ) (p : Fin M × Fin N) (r : ℕ) (c : Fin C) (val : ℝ)
    (hconst : ∀ q ∈ chebyshevSquare (p.1.1, p.2.1) r,
      img (reflectIndex M q.1) (reflectIndex N q.2) c = val) : windowMean img p r c = val := by
  rw [windowMean_eq_finsetSampleMean, ProbabilityTheory.finsetSampleMean_apply,
    Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (chebyshevSquare_nonempty _ r).card_ne_zero)]
private lemma witnessFeatures_8 (v : Fin 4) : witnessFeatures v 8 = if v.1 < 2 then 0 else 2 := by
  rw [(by decide : (8 : Fin (18 * 4)) = finProdFinEquiv (2, 0)), witnessFeatures,
    sentinelFeatureVec72_def, featureVec72_apply, windowStat_zero]
  exact witness_windowMean_const witnessImg18 (witnessCornerPixels v) 1 2 _ (witness_patch_band2 v)
private lemma witnessFeatures_12 (v : Fin 4) :
    witnessFeatures v 12 = if v = 0 ∨ v = 2 then 0 else 1 := by
  rw [(by decide : (12 : Fin (18 * 4)) = finProdFinEquiv (3, 0)), witnessFeatures,
    sentinelFeatureVec72_def, featureVec72_apply, windowStat_zero]
  exact witness_windowMean_const witnessImg18 (witnessCornerPixels v) 1 3 _ (witness_patch_band3 v)

private lemma witness_cov_diag_pos :
    sampleCovMatrix witnessFeatures 8 8 = 1 ∧ sampleCovMatrix witnessFeatures 12 12 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
      Fin.sum_univ_four, Fintype.card_fin]
    have hm : ProbabilityTheory.sampleMean (fun w ↦ witnessFeatures w 8) = 1 := by
      simp_rw [witnessFeatures_8, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four,
        Fintype.card_fin]; norm_num
    simp_rw [ProbabilityTheory.centerVec_apply, hm, witnessFeatures_8]; norm_num
  · rw [sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_eq_sum_centerVec,
      Fin.sum_univ_four, Fintype.card_fin]
    have hm : ProbabilityTheory.sampleMean (fun w ↦ witnessFeatures w 12) = 1 / 2 := by
      simp_rw [witnessFeatures_12, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four,
        Fintype.card_fin]; norm_num
    simp_rw [ProbabilityTheory.centerVec_apply, hm, witnessFeatures_12]; norm_num

/-- End-to-end pipeline witness on a `4 × 4` 17-channel multispectral image:
1. NDVI construction gives nonconstant patch values (`0 < windowStdDev`) on band `17`.
2. `sampleCovMatrix witnessFeatures` is non-degenerate (`8, 8` entry `1`, `12, 12` entry `1/4`)
   and admits a sorted PCA decomposition `(lam, U)` with `1 ≤ lam 0`, optimal 2D captured
   variance among all `Q ∈ O(72)`, and `[0, 1]^2`-bounded `normalizeBox2D`.
3. On the 2D feature cloud `!₂[-1, -1/2], !₂[-1, 1/2], !₂[1, -1/2], !₂[1, 1/2]`, `pcaProject2D`
   captures optimal variance `5 / 4` and `normalizeBox2D` attains the four corners of `[0, 1]^2`.
4. Relative to two clusters `!₂[0, 1/2]` and `!₂[1, 1/2]` (`H = 0.1, λ = 12`), `relevancyMapValue`
   and `finalRelevancyMap` separate cluster `0` (`= 1`) from unclassifiable cluster `1` (`= 0`)
   and outliers (`= 0`), with `shrunkInterior S 3` of card `4` and `interiorMeanRelevancy = 1`. -/
theorem witness_end_to_end_pipeline :
    0 < windowStdDev witnessImg18 (0, 0) 1 17 ∧
      (sampleCovMatrix witnessFeatures 8 8 = 1 ∧
        sampleCovMatrix witnessFeatures 12 12 = 1 / 4) ∧
      (∃ (lam : Fin 72 → ℝ) (U : Matrix (Fin 72) (Fin 72) ℝ),
        Matrix.IsSortedEigenDecomp (sampleCovMatrix witnessFeatures) lam U ∧ 1 ≤ lam 0 ∧
          (∀ Q ∈ Matrix.orthogonalGroup (Fin 72) ℝ,
            ∑ j : Fin 2, ProbabilityTheory.sampleVariance
              (fun v ↦ linearProject Q (sampleMeanVec witnessFeatures)
                (witnessFeatures v) (Fin.castLE (by decide : 2 ≤ 72) j)) ≤
              ∑ j : Fin 2, ProbabilityTheory.sampleVariance
                (fun v ↦ pcaProject2D (by decide : 2 ≤ 72) U
                  (sampleMeanVec witnessFeatures) (witnessFeatures v) j)) ∧
          ∀ v i, normalizeBox2D (fun w ↦ pcaProject2D (by decide : 2 ≤ 72) U
            (sampleMeanVec witnessFeatures) (witnessFeatures w)) v i ∈ Set.Icc (0 : ℝ) 1) ∧
      (let Y : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
          ![!₂[-1, -1 / 2], !₂[-1, 1 / 2], !₂[1, -1 / 2], !₂[1, 1 / 2]]
        let norm2D := normalizeBox2D (fun v ↦ pcaProject2D (le_refl 2) 1 (sampleMeanVec Y) (Y v))
        (∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
          ∑ j : Fin 2, ProbabilityTheory.sampleVariance
            (fun v ↦ linearProject Q (sampleMeanVec Y) (Y v) j) ≤ 5 / 4) ∧
        norm2D 0 = !₂[0, 0] ∧ norm2D 1 = !₂[0, 1] ∧
        norm2D 2 = !₂[1, 0] ∧ norm2D 3 = !₂[1, 1]) ∧
      (let cls : Fin 2 → Fin 2 := ![0, 1]
        let X_T : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1 / 2], !₂[1, 1 / 2]]
        let S : Finset (Fin 2 → ℤ) :=
          (Finset.Icc 0 7 ×ˢ Finset.Icc 0 7).image fun z : ℤ × ℤ ↦ ![z.1, z.2]
        let w_T : ℕ → (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) := fun _ p ↦
          if p ∈ S then !₂[0, 1 / 2] else !₂[1 / 2, 1 / 2]
        let M : Fin 2 → ℕ → (Fin 2 → ℤ) → ℝ := fun i r p ↦
          relevancyMapValue cls X_T 0.1 12 (w_T r) (w_T r) i p
        (shrunkInterior S 3).card = 4 ∧
          interiorMeanRelevancy (finalRelevancyMap radii345 radii345_nonempty M 0) S 3 = 1 ∧
          IsUnclassifiable M 1 S radii345 ∧ M 0 3 ![8, 8] = 0) := by
  have hstd : 0 < windowStdDev witnessImg18 (0, 0) 1 17 := by
    rw [windowStdDev_pos_iff]
    refine ⟨(-1, 0), (mem_chebyshevSquare_iff _ _ _).mpr (by decide), (1, 0),
      (mem_chebyshevSquare_iff _ _ _).mpr (by decide), ?_⟩
    rw [reflectIndex_neg_one 4, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      reflectIndex_coe (by decide : 1 < 4), show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      reflectIndex_coe (by decide : 0 < 4), witness_ndvi_vals, witness_ndvi_vals]; norm_num
  refine ⟨hstd, witness_cov_diag_pos, ?_, ?_, ?_⟩
  · obtain ⟨lam, U, heig, _⟩ := exists_pcaProjection witnessFeatures
    have hU : U * Uᵀ = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff] at h
    have hrow : ∑ k : Fin 72, U 8 k * U 8 k = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 72) (Fin 72) ℝ ↦ M 8 8) hU
    have hcov : sampleCovMatrix witnessFeatures 8 8 = ∑ k : Fin 72, (U 8 k * U 8 k) * lam k := by
      rw [heig.2.2, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    have hlam0 : 1 ≤ lam 0 := by
      rw [← witness_cov_diag_pos.1, hcov]
      calc ∑ k : Fin 72, (U 8 k * U 8 k) * lam k
          ≤ ∑ k : Fin 72, (U 8 k * U 8 k) * lam 0 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (heig.2.1 (Fin.zero_le k)) (mul_self_nonneg _)
        _ = lam 0 := by rw [← Finset.sum_mul, hrow, one_mul]
    exact ⟨lam, U, heig, hlam0, fun Q hQ ↦ pcaProject2D_variance_optimal (by decide : 2 ≤ 72)
      heig hQ _, fun v i ↦ normalizeBox2D_mem_Icc _ v i⟩
  · dsimp only
    let Y : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[-1, -1 / 2], !₂[-1, 1 / 2], !₂[1, -1 / 2], !₂[1, 1 / 2]]
    have hY2 : Y 2 = !₂[1, -1 / 2] := rfl; have hY3 : Y 3 = !₂[1, 1 / 2] := rfl
    have hmeanY : sampleMeanVec Y = 0 := by ext j; fin_cases j <;> simp only [sampleMeanVec_apply,
      ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin, hY2, hY3, Y,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, PiLp.zero_apply] <;> norm_num
    have hcovY : sampleCovMatrix Y = Matrix.diagonal ![1, 1 / 4] := by
      ext i j; rw [sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_eq_sum_centerVec]
      fin_cases i <;> fin_cases j <;> simp only [ProbabilityTheory.centerVec_apply,
        ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin, hY2, hY3, Y,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, Matrix.diagonal_apply,
        Fin.isValue, ite_true] <;> norm_num
    have heigY : Matrix.IsSortedEigenDecomp (sampleCovMatrix Y) ![1, 1 / 4] 1 := by
      refine ⟨by rw [Matrix.mem_orthogonalGroup_iff']; simp, fun i j hij ↦ ?_, by simp [hcovY]⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
    have hprojY : ∀ v, pcaProject2D (le_refl 2) 1 (sampleMeanVec Y) (Y v) = Y v := fun v ↦ by
      ext j; simp [pcaProject2D_apply, pcaTransform_apply, hmeanY, Matrix.one_apply]
    have hvarY : ∑ j : Fin 2, ProbabilityTheory.sampleVariance
        (fun v ↦ pcaProject2D (le_refl 2) 1 (sampleMeanVec Y) (Y v) j) = 5 / 4 := by
      rw [pcaProject2D_variance_sum_eq (le_refl 2) heigY]; norm_num
    have hmin0 : boxMin2D Y 0 = -1 := le_antisymm ((boxMin2D_le Y 0 0).trans_eq (by
      simp [Y, WithLp.ofLp_toLp])) (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ by
        fin_cases v <;> simp [Y, WithLp.ofLp_toLp])
    have hmax0 : boxMax2D Y 0 = 1 := le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ by
        fin_cases v <;> simp [Y, WithLp.ofLp_toLp])
      ((by simp [hY2, WithLp.ofLp_toLp] : (1 : ℝ) ≤ Y 2 0).trans (le_boxMax2D Y 2 0))
    have hmin1 : boxMin2D Y 1 = -1 / 2 := le_antisymm ((boxMin2D_le Y 0 1).trans_eq (by
      simp [Y, WithLp.ofLp_toLp])) (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ by
        fin_cases v <;> simp [Y, WithLp.ofLp_toLp] <;> norm_num)
    have hmax1 : boxMax2D Y 1 = 1 / 2 := le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun
        v _ ↦ by fin_cases v <;> simp [Y, WithLp.ofLp_toLp] <;> norm_num)
      ((by simp [Y, WithLp.ofLp_toLp] : (1 / 2 : ℝ) ≤ Y 1 1).trans (le_boxMax2D Y 1 1))
    have hnorm_eq : normalizeBox2D (fun v ↦ pcaProject2D (le_refl 2) 1 (sampleMeanVec Y) (Y v)) =
        normalizeBox2D Y := congrArg normalizeBox2D (funext hprojY)
    refine ⟨fun Q hQ ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hle := pcaProject2D_variance_optimal (le_refl 2) heigY hQ (sampleMeanVec Y)
      rw [hvarY] at hle; simpa only [Fin.castLE_refl] using hle
    all_goals
      rw [hnorm_eq]; ext j; have hj : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hj with hj0 | hj1
      · have : j = 0 := Fin.ext hj0; subst this; rw [normalizeBox2D_apply, scaleCoord01_apply,
          hmin0, hmax0]
        simp only [Y, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      · have : j = 1 := Fin.ext hj1; subst this; rw [normalizeBox2D_apply, scaleCoord01_apply,
          hmin1, hmax1]
        simp only [Y, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · dsimp only
    let cls : Fin 2 → Fin 2 := ![0, 1]
    let X_T : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1 / 2], !₂[1, 1 / 2]]
    let S : Finset (Fin 2 → ℤ) :=
      (Finset.Icc 0 7 ×ˢ Finset.Icc 0 7).image fun z : ℤ × ℤ ↦ ![z.1, z.2]
    let w_T : ℕ → (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) := fun _ p ↦
      if p ∈ S then !₂[0, 1 / 2] else !₂[1 / 2, 1 / 2]
    let M : Fin 2 → ℕ → (Fin 2 → ℤ) → ℝ := fun i r p ↦
      relevancyMapValue cls X_T 0.1 12 (w_T r) (w_T r) i p
    have hmemS : ∀ p : Fin 2 → ℤ, p ∈ S ↔ (0 ≤ p 0 ∧ p 0 ≤ 7) ∧ (0 ≤ p 1 ∧ p 1 ≤ 7) := fun p ↦ by
      simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
        fun h ↦ ⟨(p 0, p 1), h, by ext i; fin_cases i <;> rfl⟩⟩
    have hshr : shrunkInterior S 3 =
        (Finset.Icc 3 4 ×ˢ Finset.Icc 3 4).image fun z : ℤ × ℤ ↦ ![z.1, z.2] := by
      ext p; rw [mem_shrunkInterior_iff_ball_subset]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
      refine ⟨fun hb ↦ ?_, fun ⟨z, hz, hzp⟩ q hq ↦ by
        subst hzp; rw [chebyshevDistZ_le_iff] at hq; have hq0 := hq 0; have hq1 := hq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hq1; rw [hmemS]; omega⟩
      have := (hmemS p).mp (hb p (by simp))
      have hn : ∀ a b : ℤ, (p 0 - a).natAbs ≤ 3 → (p 1 - b).natAbs ≤ 3 →
          (0 ≤ a ∧ a ≤ 7) ∧ (0 ≤ b ∧ b ≤ 7) := fun a b ha hb' ↦ (hmemS ![a, b]).mp (hb ![a, b]
        ((chebyshevDistZ_le_iff _ _ _).mpr fun i ↦ by
          fin_cases i <;> [exact (by simpa using ha); exact (by simpa using hb')]))
      have := hn (p 0 - 3) (p 1) (by omega) (by omega); have := hn (p 0 + 3) (p 1) (by omega)
        (by omega); have := hn (p 0) (p 1 - 3) (by omega) (by omega); have := hn (p 0) (p 1 + 3)
          (by omega) (by omega)
      exact ⟨(p 0, p 1), ⟨by omega, by omega⟩, by ext i; fin_cases i <;> rfl⟩
    have hcard : (shrunkInterior S 3).card = 4 := by
      rw [hshr, Finset.card_image_of_injective _ (fun a b h ↦ Prod.ext
        (by simpa [Matrix.cons_val_zero] using congrArg (fun f : Fin 2 → ℤ ↦ f 0) h)
        (by simpa [Matrix.cons_val_one] using congrArg (fun f : Fin 2 → ℤ ↦ f 1) h)),
        Finset.card_product]; decide
    have hnorm01 : ‖(!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 1 / 2]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    have hcls0 : ∀ r (p : Fin 2 → ℤ), p ∈ S → IsClassifiedInto cls X_T 0.1 (w_T r p) 0 ∧
        (∀ b, IsClassifiedInto cls X_T 0.1 (w_T r p) b → b = 0) := fun r p hp ↦ by
      have hw : w_T r p = !₂[0, 1 / 2] := ite_eq_left_iff.mpr fun h ↦ absurd hp h
      refine ⟨⟨0, rfl, by rw [hw]; simp [X_T]; norm_num, fun u ↦ by rw [hw]; simp [X_T]⟩,
        fun b hb ↦ ?_⟩
      obtain ⟨v, hcls, hvlt, -⟩ := hb; have hv : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases hv with hv0 | hv1
      · have : v = 0 := Fin.ext hv0; subst this; exact hcls.symm
      · have : v = 1 := Fin.ext hv1; subst this; simp only [X_T, Matrix.cons_val_one,
          Matrix.cons_val_zero, hw] at hvlt; rw [hnorm01] at hvlt; norm_num at hvlt
    have hM0_in : ∀ r (p : Fin 2 → ℤ), p ∈ S → M 0 r p = 1 := fun r p hp ↦ by
      obtain ⟨h0, hu⟩ := hcls0 r p hp
      have hw : w_T r p = !₂[0, 1 / 2] := ite_eq_left_iff.mpr fun h ↦ absurd hp h
      have hcent0 : clusterCentroid (ProbabilityTheory.voronoiCluster Finset.univ cls 0) X_T =
          !₂[0, 1 / 2] := by
        rw [show ProbabilityTheory.voronoiCluster Finset.univ cls 0 = {0} from by
          ext v; fin_cases v <;> simp [cls], clusterCentroid_eq_smul_sum (by simp)]; simp [X_T]
      rw [show M 0 r p = relevancyMapValue cls X_T 0.1 12 (w_T r) (w_T r) 0 p from rfl,
        relevancyMapValue_eq_of_isClassifiedInto cls X_T 0.1 12 (w_T r) (w_T r) h0,
        relevancyCoeff_eq_of_isClassifiedInto cls X_T 0.1 12 (w_T r p) h0 hu,
        relevancyOfCluster_apply, distToAssignedCentroid_apply, hcent0, hw, sub_self, norm_zero,
        linearRelevancy_zero_left, rescaledLogistic_one (by norm_num)]
    have hmean1 : interiorMeanRelevancy (finalRelevancyMap radii345 radii345_nonempty M 0) S 3 =
        1 := by
      rw [interiorMeanRelevancy_def, ProbabilityTheory.finsetSampleMean_apply]
      have hsum : ∑ p ∈ shrunkInterior S 3, finalRelevancyMap radii345 radii345_nonempty M 0 p =
          ∑ _p ∈ shrunkInterior S 3, (1 : ℝ) := Finset.sum_congr rfl fun p hp ↦ le_antisymm
        (finalRelevancyMap_le radii345 radii345_nonempty M 0 p fun r _ ↦
          (hM0_in r p (shrunkInterior_subset S 3 hp)).le) ((hM0_in 3 p (shrunkInterior_subset S 3
          hp)).ge.trans (le_finalRelevancyMap radii345 radii345_nonempty M 0
          (by decide : 3 ∈ radii345) p))
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (Nat.cast_ne_zero.mpr (by rw [hcard]; norm_num))]
    have hunclass : IsUnclassifiable M 1 S radii345 := fun p hp r _ ↦
      relevancyMapValue_eq_zero_of_not_isClassifiedInto cls X_T 0.1 12 (w_T r) (w_T r)
        fun h1 ↦ absurd ((hcls0 r p hp).2 1 h1) (by decide)
    have hout : M 0 3 ![8, 8] = 0 := by
      have hnotS : (![8, 8] : Fin 2 → ℤ) ∉ S := by rw [hmemS]; norm_num
      refine relevancyMapValue_of_isOutlier cls X_T 0.1 12 (w_T 3) (w_T 3) 0 fun u ↦ ?_
      rw [show w_T 3 ![8, 8] = !₂[1 / 2, 1 / 2] from ite_eq_right_iff.mpr fun h ↦ absurd h hnotS]
      fin_cases u <;> simp only [X_T] <;> rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;>
        exact Real.le_sqrt_of_sq_le (by norm_num)
    exact ⟨hcard, hmean1, hunclass, hout⟩

end EndToEndWitness

end Papers.arxiv_2108_04327
