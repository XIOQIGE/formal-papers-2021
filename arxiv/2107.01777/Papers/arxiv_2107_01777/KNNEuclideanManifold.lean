module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01777.BumpGrid
public import Papers.arxiv_2107_01777.KNNUniformUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Euclidean Absolutely Continuous and Implicit Manifold $k$NN Uniform Rates

Formalizes the Euclidean open-ball VC dimension and shattering coefficient bound
$S(n) \le 2 n^{D+1} + 2$, sharp open-ball covering number bounds for the unit cube $[0, 1]^d$ and
its Lipschitz images in $\mathbb{R}^D$, dense-covariate guarantees under lower-bounded densities
and Lipschitz pushforwards, Corollary 16 (`corrollary:euclidean_AC_uniform_rate`,
`main.tex:522-531`), and the Implicit Manifold Corollary (`appendix.tex:776-782`) of Singh and Khim,
*Optimal Binary Classification Beyond Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `hasVCDimLe_openBallClass_euclidean`, `ballShatteringCoeff_euclidean_le`,
  `ballShatteringCoeff_subtype_le_ambient`, `ballShatteringCoeff_subtype_le`: VC dimension
  $\le D + 1$ of open balls in $\mathbb{R}^D$ via Radon's theorem and the Sauer–Shelah bound
  $S(n) \le 2 n^{D+1} + 2$ on $\mathbb{R}^D$ and every subset $S \subseteq \mathbb{R}^D$.
- `UnitCube`, `coveringNumber_unitCube_le`, `coveringNumber_le_of_surjective_lipschitz`,
  `coveringNumber_surj_lipschitz_image_le`, `coveringNumber_lipschitz_image_le`: sharp open-ball
  covering bounds for $[0, 1]^d$ and $L_T$-Lipschitz images $T([0, 1]^d) \subseteq \mathbb{R}^D$.
- `erratum_implicit_manifold_covering_counterexample`: counterexample ($d = D = 1$,
  $T(z) = 10 z$, $\varepsilon = 1$) refuting the literal claim
  $N(\varepsilon) \le (2/\varepsilon)^d$ in `appendix.tex:779`.
- `uniformUnitCubeMeasure`, `isDenseCovariates_unitCube_of_density_lower`,
  `isDenseCovariates_unitCube_of_withDensity`, `isDenseCovariates_uniformUnitCubeMeasure`,
  `isDenseCovariates_lipschitz_image`: dense-covariate bounds on $[0, 1]^d$ and Lipschitz images.
- `knn_uniform_rate_implicit_manifold_surj`, `knn_uniform_rate_implicit_manifold`,
  `knn_uniform_rate_euclidean_ac`, `knn_uniform_rate_euclidean_ac_withDensity`,
  `knn_uniform_rate_euclidean_ac_nonvacuous`: the Implicit Manifold Corollary, Corollary 16, and
  a concrete non-vacuity witness on `uniformUnitCubeMeasure d`.

## Source correspondence

- `main.tex:522-531` (Corollary 16, `corrollary:euclidean_AC_uniform_rate`).
- `appendix.tex:776-782` (Implicit Manifold Corollary).

## Formalization Notes

- `appendix.tex:779` ($N(\varepsilon) \le (2/\varepsilon)^d$ for $X = T([0, 1]^d)$): disproved by
  `erratum_implicit_manifold_covering_counterexample` ($T(z) = 10 z$ on $[0, 1]$ needs at least
  $6$ open unit balls while $(2/1)^1 = 2$). Repaired sharply by `coveringNumber_lipschitz_image_le`
  ($N(\varepsilon) \le (\lfloor L_T \sqrt{d} / (2\varepsilon) \rfloor + 1)^d$), preserving the full
  asymptotic rate of the Implicit Manifold Corollary.
-/

public section

namespace Papers.arxiv_2107_01777

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Section 1: Euclidean Open-Ball VC Dimension and Shattering Coefficient -/

section EuclideanShattering

/-- Open balls in `EuclideanSpace ℝ (Fin D)` have VC dimension at most `D + 1`. -/
theorem hasVCDimLe_openBallClass_euclidean (D : ℕ) :
    ProbabilityTheory.HasVCDimLe (openBallClass (EuclideanSpace ℝ (Fin D))) (D + 1) := by
  classical
  rw [ProbabilityTheory.hasVCDimLe_iff]
  intro S hScard hshat
  let E := EuclideanSpace ℝ (Fin D)
  let f : S → E := Subtype.val
  have hcard_S : Fintype.card S = D + 2 := by simpa using hScard
  have hdep : ¬ AffineIndependent ℝ f :=
    (finrank_vectorSpan_le_iff_not_affineIndependent (k := ℝ) f hcard_S).mp
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (n := D)))
  obtain ⟨I, y, hyI, hyIc⟩ := Convex.radon_partition hdep
  have hI_sub : f '' I ⊆ (S : Set E) := by rintro _ ⟨s, -, rfl⟩; exact s.2
  have hIc_sub : f '' Iᶜ ⊆ (S : Set E) := by rintro _ ⟨s, -, rfl⟩; exact s.2
  obtain ⟨B₁, hB₁_mem, hB₁_eq⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hI_sub
  obtain ⟨B₂, hB₂_mem, hB₂_eq⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hIc_sub
  obtain ⟨c₁, r₁, hr₁, rfl⟩ := mem_openBallClass_iff.mp hB₁_mem
  obtain ⟨c₂, r₂, hr₂, rfl⟩ := mem_openBallClass_iff.mp hB₂_mem
  let L : E → ℝ := fun x =>
    -2 * @inner ℝ E _ x (c₁ - c₂) + (‖c₁‖ ^ 2 - r₁ ^ 2 - ‖c₂‖ ^ 2 + r₂ ^ 2)
  have hL_eq : ∀ x : E, L x = (‖x - c₁‖ ^ 2 - r₁ ^ 2) - (‖x - c₂‖ ^ 2 - r₂ ^ 2) := fun x => by
    dsimp only [L]; rw [norm_sub_sq_real x c₁, norm_sub_sq_real x c₂, inner_sub_right]; ring
  have hL_comb : ∀ (x z : E) (a b : ℝ), a + b = 1 →
      L (a • x + b • z) = a * L x + b * L z := fun x z a b hab => by
    dsimp only [L]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination -(‖c₁‖ ^ 2 - r₁ ^ 2 - ‖c₂‖ ^ 2 + r₂ ^ 2) * hab
  have hconv_lt : Convex ℝ { x : E | L x < 0 } := fun x hx z hz a b ha hb hab => by
    change L (a • x + b • z) < 0; rw [hL_comb x z a b hab]
    change L x < 0 at hx; change L z < 0 at hz
    rcases lt_or_eq_of_le ha with h | rfl
    · nlinarith only [h, hb, hx, hz]
    · nlinarith only [hab, hz]
  have hconv_gt : Convex ℝ { x : E | 0 < L x } := fun x hx z hz a b ha hb hab => by
    change 0 < L (a • x + b • z); rw [hL_comb x z a b hab]
    change 0 < L x at hx; change 0 < L z at hz
    rcases lt_or_eq_of_le ha with h | rfl
    · nlinarith only [h, hb, hx, hz]
    · nlinarith only [hab, hz]
  have hsub_lt : f '' I ⊆ { x : E | L x < 0 } := by
    rintro _ ⟨s, hsI, rfl⟩
    change L s.1 < 0; rw [hL_eq s.1]
    have h1 : s.1 ∈ (S : Set E) ∩ Metric.ball c₁ r₁ := hB₁_eq.symm ▸ ⟨s, hsI, rfl⟩
    have hmem1 : s.1 ∈ Metric.ball c₁ r₁ := h1.2
    have hnot2 : s.1 ∉ Metric.ball c₂ r₂ := fun hmem2 => by
      have h2 : s.1 ∈ f '' Iᶜ := hB₂_eq ▸ ⟨s.2, hmem2⟩
      rcases h2 with ⟨s', hs'Ic, hs'eq⟩
      exact hs'Ic (Subtype.ext hs'eq ▸ hsI)
    rw [Metric.mem_ball, dist_eq_norm] at hmem1 hnot2; push Not at hnot2
    nlinarith only [hmem1, hnot2, hr₁, hr₂, norm_nonneg (s.1 - c₁), norm_nonneg (s.1 - c₂)]
  have hsub_gt : f '' Iᶜ ⊆ { x : E | 0 < L x } := by
    rintro _ ⟨s, hsIc, rfl⟩
    change 0 < L s.1; rw [hL_eq s.1]
    have h2 : s.1 ∈ (S : Set E) ∩ Metric.ball c₂ r₂ := hB₂_eq.symm ▸ ⟨s, hsIc, rfl⟩
    have hmem2 : s.1 ∈ Metric.ball c₂ r₂ := h2.2
    have hnot1 : s.1 ∉ Metric.ball c₁ r₁ := fun hmem1 => by
      have h1 : s.1 ∈ f '' I := hB₁_eq ▸ ⟨s.2, hmem1⟩
      rcases h1 with ⟨s', hs'I, hs'eq⟩
      exact hsIc (Subtype.ext hs'eq ▸ hs'I)
    rw [Metric.mem_ball, dist_eq_norm] at hmem2 hnot1; push Not at hnot1
    nlinarith only [hmem2, hnot1, hr₁, hr₂, norm_nonneg (s.1 - c₁), norm_nonneg (s.1 - c₂)]
  have hy_lt : L y < 0 := convexHull_min hsub_lt hconv_lt hyI
  have hy_gt : 0 < L y := convexHull_min hsub_gt hconv_gt hyIc
  linarith

private lemma sum_choose_le_two_mul_pow_add_two (n d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), n.choose k) ≤ 2 * n ^ d + 2 := by
  match n with
  | 0 =>
    have hsum : (∑ k ∈ Finset.range (d + 1), (0 : ℕ).choose k) = 1 := by
      rw [Finset.sum_range_succ']; simp
    omega
  | 1 =>
    have hle : (∑ k ∈ Finset.range (d + 1), (1 : ℕ).choose k) ≤
        ∑ k ∈ Finset.range (max (d + 1) 2), (1 : ℕ).choose k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    have hsum : (∑ k ∈ Finset.range 2, (1 : ℕ).choose k) =
        ∑ k ∈ Finset.range (max (d + 1) 2), (1 : ℕ).choose k := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk; exact Nat.choose_eq_zero_of_lt (by omega)
    have hval : (∑ k ∈ Finset.range 2, (1 : ℕ).choose k) = 2 := by
      norm_num [Finset.sum_range_succ]
    have h1pow : (1 : ℕ) ^ d = 1 := one_pow d
    omega
  | n + 2 =>
    have hchoose : ∀ k : ℕ, (n + 2).choose k ≤ (n + 2) ^ k := fun k =>
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
        ((Nat.descFactorial_eq_factorial_mul_choose (n + 2) k).symm.trans_le
          (Nat.descFactorial_le_pow (n + 2) k))
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), (n + 2) ^ k) ≤ 2 * (n + 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hmul : 2 * (n + 2) ^ m ≤ (n + 2) * (n + 2) ^ m :=
          Nat.mul_le_mul_right _ (by omega)
        have hpow : (n + 2) * (n + 2) ^ m = (n + 2) ^ (m + 1) := by rw [pow_succ']
        omega
    exact (Finset.sum_le_sum fun k _ => hchoose k).trans
      ((hgeom d).trans (Nat.le_add_right _ 2))

/-- Open-ball shattering coefficient bound in `EuclideanSpace ℝ (Fin D)`:
`S(n) ≤ 2 * n ^ (D + 1) + 2` for all `D, n : ℕ`. -/
theorem ballShatteringCoeff_euclidean_le (D n : ℕ) :
    ballShatteringCoeff (EuclideanSpace ℝ (Fin D)) n ≤ 2 * n ^ (D + 1) + 2 := by
  rw [ballShatteringCoeff_def]
  exact ((hasVCDimLe_openBallClass_euclidean D).growthFunction_le_sum_choose n).trans
    (sum_choose_le_two_mul_pow_add_two n (D + 1))

/-- Open-ball shattering coefficients are monotone under passing to a metric subspace. -/
theorem ballShatteringCoeff_subtype_le_ambient {X : Type*} [PseudoMetricSpace X] (S : Set X)
    (n : ℕ) : ballShatteringCoeff S n ≤ ballShatteringCoeff X n := by
  rw [ballShatteringCoeff_le_iff]
  intro xs
  have hsub : ProbabilityTheory.tupleTrace (openBallClass S) xs ⊆
      ProbabilityTheory.tupleTrace (openBallClass X) (Subtype.val ∘ xs) := by
    intro I hI
    rw [ProbabilityTheory.mem_tupleTrace_iff] at hI ⊢
    rcases hI with ⟨B, hB, hIiff⟩
    rcases mem_openBallClass_iff.mp hB with ⟨c, ε, hε, rfl⟩
    exact ⟨Metric.ball c.1 ε, mem_openBallClass_iff.mpr ⟨c.1, ε, hε, rfl⟩,
      fun i => (hIiff i).trans Iff.rfl⟩
  exact (Finset.card_le_card hsub).trans (card_tupleTrace_openBallClass_le (Subtype.val ∘ xs))

/-- Open-ball shattering coefficient bound on any subset `S ⊆ EuclideanSpace ℝ (Fin D)`:
`S(n) ≤ 2 * n ^ (D + 1) + 2`. -/
theorem ballShatteringCoeff_subtype_le {D : ℕ} (S : Set (EuclideanSpace ℝ (Fin D))) (n : ℕ) :
    ballShatteringCoeff S n ≤ 2 * n ^ (D + 1) + 2 :=
  (ballShatteringCoeff_subtype_le_ambient S n).trans (ballShatteringCoeff_euclidean_le D n)

end EuclideanShattering

/-! ### Section 2: Unit Cube Covering Numbers, Lipschitz Images, and Erratum Counterexample -/

section CoveringNumbers

/-- The `d`-dimensional unit cube `[0, 1]^d` as a subtype of `EuclideanSpace ℝ (Fin d)`. -/
abbrev UnitCube (d : ℕ) := { x : EuclideanSpace ℝ (Fin d) // x ∈ minimaxCube d }

/-- Sharp open-ball covering number bound for the unit cube `UnitCube d`:
`N(ε) ≤ (⌊√d / (2 * ε)⌋₊ + 1) ^ d` for every `d : ℕ` and `ε > 0`. -/
theorem coveringNumber_unitCube_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    coveringNumber (UnitCube d) ε ≤ ((⌊Real.sqrt d / (2 * ε)⌋₊ + 1) ^ d : ℕ) := by
  classical
  let m : ℕ := ⌊Real.sqrt d / (2 * ε)⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hrad_lt : Real.sqrt d / (2 * (m : ℝ)) < ε := by
    have hlt : Real.sqrt d / (2 * ε) < (m : ℝ) := by
      dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (Real.sqrt d / (2 * ε))
    rw [div_lt_iff₀ (by positivity)] at hlt ⊢; linarith
  let s : Finset (UnitCube d) :=
    Finset.univ.image fun j : Fin d → Fin m =>
      (⟨bumpCenter d m j, bumpCenter_mem_minimaxCube j⟩ : UnitCube d)
  have hcard : s.card ≤ m ^ d :=
    Finset.card_image_le.trans_eq (by simp)
  have hcov : (Set.univ : Set (UnitCube d)) ⊆ ⋃ c ∈ s, Metric.ball c ε := by
    intro x _
    let idx : Fin d → Fin m := fun i => ⟨min (m - 1) ⌊(m : ℝ) * x.1 i⌋₊, by omega⟩
    refine mem_iUnion₂.mpr ⟨⟨bumpCenter d m idx, bumpCenter_mem_minimaxCube idx⟩,
      Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, EuclideanSpace.dist_eq]
    have hcoord : ∀ i : Fin d, dist (x.1 i) (bumpCenter d m idx i) ^ 2 ≤
        (1 / (2 * (m : ℝ))) ^ 2 := fun i => by
      have hxi := mem_minimaxCube.mp x.2 i
      rw [bumpCenter_apply, Real.dist_eq]
      have habs : |x.1 i - (2 * (idx i : ℝ) + 1) / (2 * (m : ℝ))| ≤ 1 / (2 * (m : ℝ)) := by
        by_cases hlt : ⌊(m : ℝ) * x.1 i⌋₊ < m
        · have hidx : (idx i : ℕ) = ⌊(m : ℝ) * x.1 i⌋₊ := by dsimp only [idx]; omega
          rw [hidx, abs_le]
          have hlo := Nat.floor_le (mul_nonneg hm_rpos.le hxi.1)
          have hhi := Nat.lt_floor_add_one ((m : ℝ) * x.1 i)
          constructor
          · rw [show -(1 / (2 * (m : ℝ))) = -(1 : ℝ) / (2 * (m : ℝ)) by ring,
              le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]; linarith
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith
        · push Not at hlt
          have hle1 := (Nat.le_floor_iff (mul_nonneg hm_rpos.le hxi.1)).mp hlt
          have hx1 : x.1 i = 1 := by nlinarith only [hle1, hxi.2, hm_rpos]
          have hidx : (idx i : ℕ) = m - 1 := by dsimp only [idx]; omega
          rw [hx1, hidx, Nat.cast_sub hm_pos, Nat.cast_one,
            show (1 : ℝ) - (2 * ((m : ℝ) - 1) + 1) / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) by
              field_simp [hm_rpos.ne']; ring,
            abs_of_pos (by positivity)]
      nlinarith only [habs, abs_nonneg (x.1 i - (2 * (idx i : ℝ) + 1) / (2 * (m : ℝ)))]
    have hsum : ∑ i : Fin d, dist (x.1 i) (bumpCenter d m idx i) ^ 2 ≤
        (d : ℝ) * (1 / (2 * (m : ℝ))) ^ 2 :=
      (Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp)
    calc Real.sqrt (∑ i : Fin d, dist (x.1 i) (bumpCenter d m idx i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) / (2 * (m : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring
      _ < ε := hrad_lt
  exact (coveringNumber_le_card_of_cover hcov).trans (by exact_mod_cast hcard)

/-- Covering numbers are bounded above under surjective `L`-Lipschitz maps (`L > 0`). -/
theorem coveringNumber_le_of_surjective_lipschitz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {L : ℝ≥0} (hsurj : Function.Surjective f)
    (hlip : LipschitzWith L f) (hL : 0 < L) {ε : ℝ} :
    coveringNumber Y ε ≤ coveringNumber X (ε / (L : ℝ)) := by
  classical
  rcases eq_or_lt_of_le (le_top : coveringNumber X (ε / (L : ℝ)) ≤ ⊤) with htop | hlt
  · rw [htop]; exact le_top
  · obtain ⟨s, hscard, hscov⟩ := exists_finset_ball_cover_of_coveringNumber_lt_top hlt
    have himg : (Set.univ : Set Y) ⊆ ⋃ y ∈ s.image f, Metric.ball y ε := by
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      rcases mem_iUnion₂.mp (hscov (mem_univ x)) with ⟨c, hc, hxc⟩
      refine mem_iUnion₂.mpr ⟨f c, Finset.mem_image_of_mem f hc, ?_⟩
      rw [Metric.mem_ball] at hxc ⊢
      have hL_pos : (0 : ℝ) < (L : ℝ) := hL
      calc dist (f x) (f c) ≤ (L : ℝ) * dist x c := hlip.dist_le_mul x c
        _ < (L : ℝ) * (ε / (L : ℝ)) := mul_lt_mul_of_pos_left hxc hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    calc coveringNumber Y ε ≤ ((s.image f).card : ℕ∞) := coveringNumber_le_card_of_cover himg
      _ ≤ (s.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
      _ = coveringNumber X (ε / (L : ℝ)) := hscard

/-- Sharp open-ball covering number bound for any surjective `L_T`-Lipschitz image of `UnitCube d`.
Holds for all `L_T : ℝ≥0` (including `L_T = 0`). -/
theorem coveringNumber_surj_lipschitz_image_le {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {L_T : ℝ≥0} {T : UnitCube d → Y} (hsurj : Function.Surjective T) (hT : LipschitzWith L_T T)
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumber Y ε ≤ ((⌊(L_T : ℝ) * Real.sqrt d / (2 * ε)⌋₊ + 1) ^ d : ℕ) := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ L_T) with hL0 | hLpos
  · subst hL0
    let z₀ : UnitCube d := ⟨0, mem_minimaxCube.mpr fun _ => by simp⟩
    have hcov : (Set.univ : Set Y) ⊆ ⋃ y ∈ ({T z₀} : Finset Y), Metric.ball y ε := by
      intro y _; obtain ⟨z, rfl⟩ := hsurj y
      refine mem_iUnion₂.mpr ⟨T z₀, Finset.mem_singleton_self _, ?_⟩
      rw [Metric.mem_ball]
      have hdist0 : dist (T z) (T z₀) ≤ 0 := by simpa using hT.dist_le_mul z z₀
      linarith [dist_nonneg (x := T z) (y := T z₀)]
    simpa using (coveringNumber_le_card_of_cover hcov)
  · have hL_pos : (0 : ℝ) < (L_T : ℝ) := hLpos
    have h1 := coveringNumber_le_of_surjective_lipschitz hsurj hT hLpos (ε := ε)
    have h2 := coveringNumber_unitCube_le d (div_pos hε hL_pos)
    have heq : Real.sqrt (d : ℝ) / (2 * (ε / (L_T : ℝ))) =
        (L_T : ℝ) * Real.sqrt (d : ℝ) / (2 * ε) := by
      field_simp [hL_pos.ne', hε.ne']
    exact h1.trans (by simpa only [heq] using h2)

/-- Sharp open-ball covering number bound for the range `Set.range T` of an `L_T`-Lipschitz map
`T : UnitCube d → EuclideanSpace ℝ (Fin D)`. -/
theorem coveringNumber_lipschitz_image_le {d D : ℕ} {L_T : ℝ≥0}
    {T : UnitCube d → EuclideanSpace ℝ (Fin D)} (hT : LipschitzWith L_T T)
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumber (Set.range T) ε ≤ ((⌊(L_T : ℝ) * Real.sqrt d / (2 * ε)⌋₊ + 1) ^ d : ℕ) :=
  coveringNumber_surj_lipschitz_image_le Set.rangeFactorization_surjective hT hε

/-- **Erratum counterexample (`appendix.tex:779`)**: for `d = 1`, `D = 1`, and the `10`-Lipschitz
map `T(z) = 10 • z` on `[0, 1]`, the range `T([0, 1])` has open `1`-covering number at least `6`,
refuting the unscaled claim `N(ε) ≤ (2 / ε)^d` (which gives `(2 / 1)^1 = 2`). -/
theorem erratum_implicit_manifold_covering_counterexample :
    ∃ (T : UnitCube 1 → EuclideanSpace ℝ (Fin 1)),
      LipschitzWith 10 T ∧
      (6 : ℕ∞) ≤ coveringNumber (Set.range T) 1 ∧
      coveringNumber (Set.range T) 1 < ⊤ ∧
      ((2 : ℝ) / 1) ^ (1 : ℕ) < ((coveringNumber (Set.range T) 1).toNat : ℝ) := by
  classical
  let T : UnitCube 1 → EuclideanSpace ℝ (Fin 1) := fun z => (10 : ℝ) • z.1
  have hT_lip : LipschitzWith 10 T := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    change dist ((10 : ℝ) • x.1) ((10 : ℝ) • y.1) ≤ ((10 : ℝ≥0) : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  let pt : Fin 6 → Set.range T := fun i =>
    let z : UnitCube 1 :=
      ⟨WithLp.toLp 2 (fun _ : Fin 1 => (i : ℝ) / 5), mem_minimaxCube.mpr fun _ =>
        ⟨by positivity,
          (div_le_one (by norm_num)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩⟩
    ⟨T z, Set.mem_range_self z⟩
  have hpt_val : ∀ i : Fin 6, (pt i).1 0 = 2 * (i : ℝ) := fun i => by
    change ((10 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => (i : ℝ) / 5)) 0 = 2 * (i : ℝ)
    simp only [PiLp.smul_apply, smul_eq_mul]
    change (10 : ℝ) * ((i : ℝ) / 5) = 2 * (i : ℝ); ring
  have hpt_dist : ∀ i j : Fin 6, dist (pt i) (pt j) = 2 * |(i : ℝ) - (j : ℝ)| := fun i j => by
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_one, hpt_val, Real.dist_eq]
    rw [Real.sqrt_sq (abs_nonneg _), show 2 * (i : ℝ) - 2 * (j : ℝ) = 2 * ((i : ℝ) - (j : ℝ)) by
      ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpt_inj : Function.Injective pt := fun i j hij => by
    have h0 : dist (pt i) (pt j) = 0 := by rw [hij, dist_self]
    rw [hpt_dist] at h0
    have heq : (i : ℝ) = (j : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    exact Fin.ext (by exact_mod_cast heq)
  let P : Finset (Set.range T) := Finset.univ.image pt
  have hP_card : P.card = 6 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have hP_sep : Metric.IsSeparatedBy (2 : ℝ) (P : Set (Set.range T)) := by
    rw [Metric.isSeparatedBy_iff]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg pt h)
    have hnat : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
    rw [hpt_dist]; linarith
  have hcov_ge : (6 : ℕ∞) ≤ coveringNumber (Set.range T) 1 := by
    rw [coveringNumber_def]
    calc (6 : ℕ∞) = (P.card : ℕ∞) := by rw [hP_card]; rfl
      _ ≤ Metric.openCoveringNumber (Set.univ : Set (Set.range T)) 1 :=
        Metric.finset_card_le_openCoveringNumber_of_isSeparatedBy (Set.subset_univ _)
          hP_sep (by norm_num)
  have hcov_lt_top : coveringNumber (Set.range T) 1 < ⊤ :=
    (coveringNumber_lipschitz_image_le hT_lip zero_lt_one).trans_lt (ENat.natCast_lt_top _)
  have hreal : (6 : ℝ) ≤ ((coveringNumber (Set.range T) 1).toNat : ℝ) := by
    exact_mod_cast (by simpa using ENat.toNat_le_toNat hcov_ge hcov_lt_top.ne :
      6 ≤ (coveringNumber (Set.range T) 1).toNat)
  have htwo : ((2 : ℝ) / 1) ^ (1 : ℕ) = 2 := by norm_num
  exact ⟨T, hT_lip, hcov_ge, hcov_lt_top, by linarith⟩

end CoveringNumbers

/-! ### Section 3: Uniform Cube Measure and Dense Covariates -/

section DenseCovariatesCube

/-- Canonical uniform Lebesgue probability measure on the subtype `UnitCube d`. -/
noncomputable def uniformUnitCubeMeasure (d : ℕ) : Measure (UnitCube d) :=
  Measure.comap Subtype.val volume

theorem uniformUnitCubeMeasure_def (d : ℕ) :
    uniformUnitCubeMeasure d = Measure.comap Subtype.val volume := by rfl

theorem uniformUnitCubeMeasure_apply {d : ℕ} {s : Set (UnitCube d)} (hs : MeasurableSet s) :
    uniformUnitCubeMeasure d s = volume (Subtype.val '' s) := by
  have himg : ∀ t : Set (UnitCube d), MeasurableSet t → MeasurableSet (Subtype.val '' t) :=
    fun _ ht =>
      (MeasurableEmbedding.subtype_coe (measurableSet_minimaxCube d)).measurableSet_image.mpr ht
  rw [uniformUnitCubeMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective himg
    volume hs]

instance instIsProbabilityMeasureUniformUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformUnitCubeMeasure d) :=
  ⟨by rw [uniformUnitCubeMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ,
    volume_minimaxCube]⟩

theorem map_val_uniformUnitCubeMeasure (d : ℕ) :
    (uniformUnitCubeMeasure d).map Subtype.val = uniformCubeMeasure d := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    uniformUnitCubeMeasure_apply (hs.preimage measurable_subtype_coe),
    uniformCubeMeasure_def, Measure.restrict_apply hs, Subtype.image_preimage_coe, Set.inter_comm]

/-- Any probability measure `PZ` on `UnitCube d` (`1 ≤ d`) whose mass on measurable sets is bounded
below by `c₀` times Lebesgue volume satisfies `IsDenseCovariates` with
`p_* = c₀ / (2 * √d) ^ d`, `ε^* = 1`, and dimension `d`. -/
theorem isDenseCovariates_unitCube_of_density_lower {d : ℕ} (hd : 1 ≤ d)
    {PZ : Measure (UnitCube d)} [IsProbabilityMeasure PZ] {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ s : Set (UnitCube d), MeasurableSet s →
      ENNReal.ofReal c₀ * volume (Subtype.val '' s) ≤ PZ s) :
    IsDenseCovariates PZ (c₀ / (2 * Real.sqrt d) ^ d) 1 (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  rw [isDenseCovariates_def]
  refine ⟨by positivity, zero_lt_one, hd_pos, fun x ε hε hε1 => ?_⟩
  let s : ℝ := ε / (2 * Real.sqrt (d : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 := by
    dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let a : Fin d → ℝ := fun i => if x.1 i ≤ 1 / 2 then x.1 i else x.1 i - s
  let b : Fin d → ℝ := fun i => if x.1 i ≤ 1 / 2 then x.1 i + s else x.1 i
  let B : Set (EuclideanSpace ℝ (Fin d)) := { y | ∀ i : Fin d, y i ∈ Set.Icc (a i) (b i) }
  have hba : ∀ i : Fin d, b i - a i = s := fun i => by dsimp only [a, b]; split_ifs <;> ring
  have hB_sub : B ⊆ Subtype.val '' Metric.ball x ε := by
    intro y hy
    have hy_cube : y ∈ minimaxCube d := mem_minimaxCube.mpr fun i => by
      have hxi := mem_minimaxCube.mp x.2 i; have hyi := hy i
      dsimp only [a, b] at hyi
      split_ifs at hyi with hhalf
      · exact ⟨hxi.1.trans hyi.1, hyi.2.trans (by linarith)⟩
      · push Not at hhalf
        exact ⟨(by linarith : (0 : ℝ) ≤ x.1 i - s).trans hyi.1, hyi.2.trans hxi.2⟩
    refine ⟨⟨y, hy_cube⟩, ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, EuclideanSpace.dist_eq]
    have hcoord : ∀ i : Fin d, dist (y i) (x.1 i) ^ 2 ≤ s ^ 2 := fun i => by
      have hyi := hy i; dsimp only [a, b] at hyi; rw [Real.dist_eq]
      have habs : |y i - x.1 i| ≤ s := by
        rw [abs_le]; split_ifs at hyi <;> constructor <;> linarith [hyi.1, hyi.2]
      nlinarith only [habs, abs_nonneg (y i - x.1 i)]
    have hsum : ∑ i : Fin d, dist (y i) (x.1 i) ^ 2 ≤ (d : ℝ) * s ^ 2 :=
      (Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp)
    calc Real.sqrt (∑ i : Fin d, dist (y i) (x.1 i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * s ^ 2) := Real.sqrt_le_sqrt hsum
      _ = ε / 2 := by
          rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hs_pos.le]
          dsimp only [s]; field_simp [hsqrt_pos.ne']
      _ < ε := half_lt_self hε
  have hvol_B : volume B = ENNReal.ofReal (s ^ d) := by
    rw [volume_euclideanBox a b]
    simp only [hba, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hs_pos.le]
  have hmeas_le : ENNReal.ofReal (c₀ * s ^ d) ≤ PZ (Metric.ball x ε) := by
    calc ENNReal.ofReal (c₀ * s ^ d)
        = ENNReal.ofReal c₀ * volume B := by rw [ENNReal.ofReal_mul hc₀.le, hvol_B]
      _ ≤ ENNReal.ofReal c₀ * volume (Subtype.val '' Metric.ball x ε) := by gcongr
      _ ≤ PZ (Metric.ball x ε) := hlow (Metric.ball x ε) isOpen_ball.measurableSet
  have hreal_le : c₀ * s ^ d ≤ PZ.real (Metric.ball x ε) := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono (measure_ne_top PZ _) hmeas_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  refine le_trans (le_of_eq ?_) hreal_le
  rw [Real.rpow_natCast]; dsimp only [s]; rw [div_pow]; ring

/-- Specialization of `isDenseCovariates_unitCube_of_density_lower` to a Radon–Nikodym density
`(uniformUnitCubeMeasure d).withDensity f` bounded below a.e. by `c₀ > 0`. -/
theorem isDenseCovariates_unitCube_of_withDensity {d : ℕ} (hd : 1 ≤ d)
    {f : UnitCube d → ℝ≥0∞} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf : ∀ᵐ z ∂(uniformUnitCubeMeasure d), ENNReal.ofReal c₀ ≤ f z)
    [IsProbabilityMeasure ((uniformUnitCubeMeasure d).withDensity f)] :
    IsDenseCovariates ((uniformUnitCubeMeasure d).withDensity f)
      (c₀ / (2 * Real.sqrt d) ^ d) 1 (d : ℝ) := by
  refine isDenseCovariates_unitCube_of_density_lower hd hc₀ fun s hs => ?_
  rw [withDensity_apply f hs, ← uniformUnitCubeMeasure_apply hs, ← setLIntegral_const]
  exact setLIntegral_mono_ae' hs (hf.mono fun _ hz _ => hz)

/-- The uniform Lebesgue measure `uniformUnitCubeMeasure d` (`1 ≤ d`) satisfies
`IsDenseCovariates` with `p_* = 1 / (2 * √d) ^ d`, `ε^* = 1`, and dimension `d`. -/
theorem isDenseCovariates_uniformUnitCubeMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsDenseCovariates (uniformUnitCubeMeasure d) (1 / (2 * Real.sqrt d) ^ d) 1 (d : ℝ) :=
  isDenseCovariates_unitCube_of_density_lower hd zero_lt_one fun s hs => by
    rw [ENNReal.ofReal_one, one_mul, uniformUnitCubeMeasure_apply hs]

/-- Pushforward of a dense covariate distribution under a surjective `L_T`-Lipschitz map
(`0 < L_T`) preserves `IsDenseCovariates` with `p_*' = p_* / L_T ^ d` and
`ε^*' = L_T * ε^*`. -/
theorem isDenseCovariates_lipschitz_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {PZ : Measure X} [IsFiniteMeasure PZ] {pStar epsStar d : ℝ} {L_T : ℝ≥0} {T : X → Y}
    (hdense : IsDenseCovariates PZ pStar epsStar d) (hsurj : Function.Surjective T)
    (hT : LipschitzWith L_T T) (hL : 0 < L_T) :
    IsDenseCovariates (PZ.map T) (pStar / (L_T : ℝ) ^ d) ((L_T : ℝ) * epsStar) d := by
  obtain ⟨hp, heps, hd, hlow⟩ := (isDenseCovariates_def PZ pStar epsStar d).mp hdense
  have hL_pos : (0 : ℝ) < (L_T : ℝ) := hL
  rw [isDenseCovariates_def]
  refine ⟨by positivity, by positivity, hd, fun y ε hε hε_le => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj y
  have hpre : Metric.ball z (ε / (L_T : ℝ)) ⊆ T ⁻¹' Metric.ball (T z) ε := fun z' hz' => by
    rw [Metric.mem_ball] at hz'
    rw [mem_preimage, Metric.mem_ball]
    calc dist (T z') (T z) ≤ (L_T : ℝ) * dist z' z := hT.dist_le_mul z' z
      _ < (L_T : ℝ) * (ε / (L_T : ℝ)) := mul_lt_mul_of_pos_left hz' hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hmap_eq : (PZ.map T).real (Metric.ball (T z) ε) = PZ.real (T ⁻¹' Metric.ball (T z) ε) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply hT.continuous.measurable isOpen_ball.measurableSet]
  rw [hmap_eq]
  have hlow_z := hlow z (ε / (L_T : ℝ)) (div_pos hε hL_pos)
    ((div_le_iff₀ hL_pos).mpr (by linarith))
  refine le_trans (le_of_eq ?_) (hlow_z.trans (measureReal_mono hpre))
  rw [Real.div_rpow hε.le hL_pos.le]; ring

end DenseCovariatesCube

/-! ### Section 4: Implicit Manifold Corollary and Corollary 16 -/

section UniformRateCorollaries

private lemma tendsto_nat_mul_exp_neg_rpow {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-a * (n : ℝ) ^ γ)) atTop (nhds 0) := by
  let m : ℕ := ⌊1 / γ⌋₊ + 1
  have hm_gt : (1 : ℝ) < (m : ℝ) * γ :=
    (div_lt_iff₀ hγ).mp (by dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (1 / γ))
  have hdom : Tendsto (fun n : ℕ =>
      ((m.factorial : ℝ) / a ^ m) * (n : ℝ) ^ (1 - (m : ℝ) * γ)) atTop (nhds 0) := by
    have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - (m : ℝ) * γ)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (m : ℝ) * γ - 1)).comp
        tendsto_natCast_atTop_atTop).congr fun n => by
          dsimp only [Function.comp_apply]; congr 1; ring
    simpa using hrpow.const_mul ((m.factorial : ℝ) / a ^ m)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hdom
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_le : Real.exp (-a * (n : ℝ) ^ γ) ≤ (m.factorial : ℝ) / (a * (n : ℝ) ^ γ) ^ m := by
    rw [show -a * (n : ℝ) ^ γ = -(a * (n : ℝ) ^ γ) by ring, Real.exp_neg,
      le_div_iff₀ (by positivity)]
    have h2 : (a * (n : ℝ) ^ γ) ^ m ≤ Real.exp (a * (n : ℝ) ^ γ) * (m.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp _ (by positivity) m)
    calc (Real.exp (a * (n : ℝ) ^ γ))⁻¹ * (a * (n : ℝ) ^ γ) ^ m
        ≤ (Real.exp (a * (n : ℝ) ^ γ))⁻¹ * (Real.exp (a * (n : ℝ) ^ γ) * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (m.factorial : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  calc (n : ℝ) * Real.exp (-a * (n : ℝ) ^ γ)
      ≤ (n : ℝ) * ((m.factorial : ℝ) / (a * (n : ℝ) ^ γ) ^ m) :=
        mul_le_mul_of_nonneg_left hexp_le hn_pos.le
    _ = ((m.factorial : ℝ) / a ^ m) * ((n : ℝ) / ((n : ℝ) ^ γ) ^ m) := by rw [mul_pow]; ring
    _ = ((m.factorial : ℝ) / a ^ m) * (n : ℝ) ^ (1 - (m : ℝ) * γ) := by
        congr 1
        rw [← Real.rpow_natCast ((n : ℝ) ^ γ), ← Real.rpow_mul hn_pos.le,
          Real.rpow_sub hn_pos, Real.rpow_one, mul_comm γ (m : ℝ)]

/-- Compact algebraic identities linking `kStar = n^(2α/A) * s^(d/A) * r^(-d/A)` and
`rate = (s / n)^(α/A) * r^((α + d)/A)` where `A = 2α + d` and `u = s / (n * r)`. -/
private lemma kStar_rate_algebra {α d n s r cr : ℝ}
    (hα : 0 < α) (hd : 0 < d) (hn : 0 < n) (hs : 0 < s) (hr : 0 < r) (hcr : 0 < cr)
    (hrn : cr * (s / n) ≤ r) :
    let A := 2 * α + d
    let kStar := n ^ (2 * α / A) * s ^ (d / A) * r ^ (-d / A)
    let rate := (s / n) ^ (α / A) * r ^ ((α + d) / A)
    kStar / n = (s / (n * r)) ^ (d / A) ∧
    r * (kStar / n) ^ (α / d) = rate ∧
    Real.sqrt (r * s / kStar) = rate ∧
    s / kStar ≤ (cr⁻¹) ^ (α / A) * rate := by
  intro A kStar rate
  let u : ℝ := s / (n * r)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hkdiv : kStar / n = u ^ (d / A) := by
    have h1 : kStar / n = n ^ (-d / A) * s ^ (d / A) * r ^ (-d / A) := by
      dsimp only [kStar]
      have hexp : 2 * α / A - 1 = -d / A := by dsimp only [A]; field_simp [hA.ne']; ring
      rw [mul_div_right_comm, mul_div_right_comm, ← Real.rpow_sub_one hn.ne', hexp]
    rw [h1]; dsimp only [u]
    rw [Real.div_rpow hs.le (by positivity), Real.mul_rpow hn.le hr.le,
      neg_div, Real.rpow_neg hn.le, Real.rpow_neg hr.le]; ring
  have hrate_u : r * u ^ (α / A) = rate := by
    dsimp only [u, rate]
    rw [show s / (n * r) = (s / n) / r by ring, Real.div_rpow (by positivity) hr.le]
    have hcomb : r / r ^ (α / A) = r ^ ((α + d) / A) := by
      calc r / r ^ (α / A) = r ^ (1 : ℝ) / r ^ (α / A) := by rw [Real.rpow_one]
        _ = r ^ (1 - α / A) := (Real.rpow_sub hr 1 (α / A)).symm
        _ = r ^ ((α + d) / A) := by congr 1; dsimp only [A]; field_simp [hA.ne']; ring
    calc r * ((s / n) ^ (α / A) / r ^ (α / A))
        = (s / n) ^ (α / A) * (r / r ^ (α / A)) := by ring
      _ = (s / n) ^ (α / A) * r ^ ((α + d) / A) := by rw [hcomb]
  have hbias : r * (kStar / n) ^ (α / d) = rate := by
    rw [hkdiv, ← Real.rpow_mul hu.le,
      show d / A * (α / d) = α / A by field_simp [hd.ne', hA.ne'], hrate_u]
  have hs_div : s / kStar = r * u ^ (2 * α / A) := by
    have h1 : s / kStar = r * (u / (kStar / n)) := by
      dsimp only [u]; field_simp [hn.ne', hr.ne']
    rw [h1, hkdiv]
    congr 1
    calc u / u ^ (d / A) = u ^ (1 : ℝ) / u ^ (d / A) := by rw [Real.rpow_one]
      _ = u ^ (1 - d / A) := (Real.rpow_sub hu 1 (d / A)).symm
      _ = u ^ (2 * α / A) := by congr 1; dsimp only [A]; field_simp [hA.ne']; ring
  have hsqrt : Real.sqrt (r * s / kStar) = rate := by
    have hsq : r * s / kStar = rate ^ 2 := by
      rw [mul_div_assoc, hs_div, ← hrate_u, mul_pow, ← Real.rpow_natCast (u ^ _),
        ← Real.rpow_mul hu.le, show α / A * (2 : ℕ) = 2 * α / A by push_cast; ring]
      ring
    rw [hsq, Real.sqrt_sq hrate.le]
  have hlin : s / kStar ≤ (cr⁻¹) ^ (α / A) * rate := by
    have hu_le : u ≤ cr⁻¹ := by
      dsimp only [u]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hcr]
      have hmul := mul_le_mul_of_nonneg_right hrn hn.le
      rw [mul_assoc, div_mul_cancel₀ _ hn.ne'] at hmul; linarith
    have hu_split : u ^ (2 * α / A) = u ^ (α / A) * u ^ (α / A) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    rw [hs_div, hu_split, show r * (u ^ (α / A) * u ^ (α / A)) = u ^ (α / A) * (r * u ^ (α / A))
      by ring, hrate_u]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.le hu_le (by positivity)) hrate.le
  exact ⟨hkdiv, hbias, hsqrt, hlin⟩

/-- Unconditional Bernstein uniform variance bound with trivial `[0, r]` bias, used when
`k / n > p_* (ε^*)^d / 2`. -/
private lemma knn_uniform_error_trivial_bias {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {PX : Measure X} [IsProbabilityMeasure PX] {r δ : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n) (hδ : 0 < δ) (hδ1 : δ < 1)
    (huci : IsUniformClassImbalance η ζ r) (hholder : IsHolderReg ζ L α) :
    have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
    let bound : ℝ :=
      r + 2 / (3 * (k : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ) +
      Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ))
    (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real
        { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ≤ δ := by
  have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
  have : Nonempty X := nonempty_of_isProbabilityMeasure PX
  have hM : 1 ≤ ballShatteringCoeff X n ^ 2 := by
    have := one_le_ballShatteringCoeff X n; nlinarith only [this]
  obtain ⟨hε₀_pos, hε₀_le, hε₀_eq⟩ := bernstein_quadratic_inversion hk_pos huci.r_pos hδ hM hδ1
  set ε₀ := Real.log (2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) / δ) / (3 * (k : ℝ)) +
    Real.sqrt ((Real.log (2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) / δ) / (3 * (k : ℝ))) ^ 2 +
      2 * r * Real.log (2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) / δ) / (k : ℝ))
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => p.1 ⊆ p.2 ∧ p.1.card ≤ k ∧ k ≤ p.2.card
  let V : Set ((Fin n → X) × (Fin n → Bool)) :=
    ⋃ q ∈ pairs,
      (({ xs : Fin n → X | q.1 ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs } ∩
        { xs : Fin n → X | q.2 ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs }) ×ˢ
        Set.univ) ∩
      { p : (Fin n → X) × (Fin n → Bool) |
        ε₀ < |(1 / (k : ℝ)) * (∑ i ∈ knnPairSet k q.1 q.2, η (p.1 i)) -
              (1 / (k : ℝ)) *
                (∑ i ∈ knnPairSet k q.1 q.2, if p.2 i then (1 : ℝ) else 0)| }
  have hV_meas : MeasurableSet V := by
    refine Finset.measurableSet_biUnion pairs fun q _ => ?_
    refine (((measurableSet_mem_tupleTrace_openBallClass q.1).inter
      (measurableSet_mem_tupleTrace_openBallClass q.2)).prod MeasurableSet.univ).inter ?_
    have h1 : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
        (1 / (k : ℝ)) * ∑ i ∈ knnPairSet k q.1 q.2, η (p.1 i)) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        hη_meas.comp ((measurable_pi_apply i).comp measurable_fst))
    have h2 : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
        (1 / (k : ℝ)) * ∑ i ∈ knnPairSet k q.1 q.2, if p.2 i then (1 : ℝ) else 0) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
          ((measurable_pi_apply i).comp measurable_snd))
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (h1.sub h2))
  have hV_prob : (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real V ≤ δ := by
    let Bval : ℝ := 2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) *
      Real.exp (-(k : ℝ) * ε₀ ^ 2 / (2 * (r + ε₀ / 3)))
    suffices hV_B : (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real V ≤ Bval from
      hV_B.trans_eq hε₀_eq
    rw [measureReal_def, knnSampleMeasure_def, Measure.compProd_apply hV_meas]
    have hslice : ∀ xs : Fin n → X,
        piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc xs (Prod.mk xs ⁻¹' V) ≤
          ENNReal.ofReal Bval := fun xs => by
      let T := ProbabilityTheory.tupleTrace (openBallClass X) xs
      let Q := pairs.filter fun q => q.1 ∈ T ∧ q.2 ∈ T
      let ℱ : Finset (Finset (Fin n)) := Q.image fun q => knnPairSet k q.1 q.2
      have hpre_sub : Prod.mk xs ⁻¹' V ⊆ { ys : Fin n → Bool | ∃ I ∈ ℱ,
          ε₀ < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
                (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } := fun ys hys => by
        rcases mem_iUnion₂.mp hys with ⟨q, hq, ⟨⟨hq1, hq2⟩, _⟩, hlt⟩
        exact ⟨knnPairSet k q.1 q.2,
          Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩, hlt⟩
      have hℱ_card_eq : ∀ I ∈ ℱ, I.card = k := fun I hI => by
        rcases Finset.mem_image.mp hI with ⟨q, hq, rfl⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h1, h2, h3⟩
        exact knnPairSet_card h1 h2 h3
      have hℱ_le : (ℱ.card : ℝ) ≤ ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) := by
        have hnat : ℱ.card ≤ ballShatteringCoeff X n ^ 2 := calc
          ℱ.card ≤ Q.card := Finset.card_image_le
          _ ≤ (T ×ˢ T).card := Finset.card_le_card fun q hq =>
              Finset.mem_product.mpr (Finset.mem_filter.mp hq).2
          _ = T.card ^ 2 := by rw [Finset.card_product, sq]
          _ ≤ ballShatteringCoeff X n ^ 2 :=
              Nat.pow_le_pow_left (card_tupleTrace_openBallClass_le xs) 2
        exact_mod_cast hnat
      have hbound_real : (piCondBernoulliLaw η huci.eta_mem_Icc xs).real (Prod.mk xs ⁻¹' V) ≤
          Bval :=
        (measureReal_mono hpre_sub).trans
          ((knn_variance_finset_union_bound hk_pos xs ℱ hℱ_card_eq huci.r_pos huci.r_le_one
            huci.eta_mem_Icc_r hε₀_pos).trans (by dsimp only [Bval]; gcongr))
      rw [piCondBernoulliKernel_apply,
        ← ENNReal.ofReal_toReal (measure_ne_top (piCondBernoulliLaw η huci.eta_mem_Icc xs) _),
        ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hbound_real
    have hint_le := (lintegral_mono hslice).trans_eq (by simp :
      ∫⁻ _xs, ENNReal.ofReal Bval ∂(Measure.pi fun _ : Fin n => PX) = ENNReal.ofReal Bval)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsub :
      { p : (Fin n → X) × (Fin n → Bool) | ∃ x : X,
        r + 2 / (3 * (k : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ) +
        Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ)) <
        |η x - knnRegressor k hk p.1 p.2 x| } ⊆ V := by
    rintro ⟨xs, ys⟩ ⟨x, hgt⟩
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hbias : |η x - knnSmoothMean k hk xs η x| ≤ r := by
      have hsm_nn : 0 ≤ knnSmoothMean k hk xs η x := by
        rw [knnSmoothMean_def]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => (huci.eta_mem_Icc_r (xs i)).1)
      have hsm_le : knnSmoothMean k hk xs η x ≤ r := by
        rw [knnSmoothMean_def]
        have hsum : ∑ i ∈ knnSet k hk xs x, η (xs i) ≤ (k : ℝ) * r :=
          (Finset.sum_le_sum fun i _ => (huci.eta_mem_Icc_r (xs i)).2).trans_eq
            (by simp [knnSet_card])
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
          (by field_simp [hk_rpos.ne'])
      rw [abs_le]; constructor <;> linarith [(huci.eta_mem_Icc_r x).1, (huci.eta_mem_Icc_r x).2]
    have htri : |η x - knnRegressor k hk xs ys x| ≤
        |η x - knnSmoothMean k hk xs η x| +
          |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (η x - knnSmoothMean k hk xs η x)
          (knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x)
    have hε₀_le' : ε₀ ≤
        2 / (3 * (k : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ) +
        Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ)) := by
      simpa only [Nat.cast_pow] using hε₀_le
    have hvar_gt : ε₀ < |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| := by linarith
    obtain ⟨A, B, hA, hB, hAB, hAk, hkB, hEq⟩ := exists_pair_tupleTrace_knnSet hk xs x
    rw [knnSmoothMean_def, knnRegressor_def, hEq] at hvar_gt
    exact mem_iUnion₂.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hAk, hkB⟩,
      ⟨⟨hA, hB⟩, trivial⟩, hvar_gt⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hV_prob

private lemma covering_tail_bound {S : Type*} [PseudoMetricSpace S] {d n k : ℕ}
    {pStar Ccov : ℝ} (hd_nat : 1 ≤ d) (hn1 : 1 ≤ n) (hk_pos : 0 < k)
    (hp : 0 < pStar) (hCcov : 0 ≤ Ccov)
    (hcov : ∀ ε : ℝ, 0 < ε → coveringNumber S ε ≤ ((⌊Ccov / ε⌋₊ + 1) ^ d : ℕ)) :
    ((coveringNumber S ((2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / (d : ℝ)))).toNat : ℝ) ≤
      (1 + Ccov * (pStar / 2) ^ (1 / (d : ℝ))) ^ d * (n : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / (d : ℝ))
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hcov_le : ((coveringNumber S ρ₀).toNat : ℝ) ≤ (1 + Ccov / ρ₀) ^ d := by
    have hnat : (coveringNumber S ρ₀).toNat ≤ (⌊Ccov / ρ₀⌋₊ + 1) ^ d :=
      (ENat.toNat_le_toNat (hcov ρ₀ hρ₀_pos) (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
    have hreal : ((coveringNumber S ρ₀).toNat : ℝ) ≤ ((⌊Ccov / ρ₀⌋₊ : ℝ) + 1) ^ d := by
      exact_mod_cast hnat
    exact hreal.trans (pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.floor_le (div_nonneg hCcov hρ₀_pos.le)]) d)
  have hinv_ρ₀ : 1 / ρ₀ ≤ (pStar / 2) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) := by
    have hfrac : 2 / (pStar * (n : ℝ)) ≤ 2 * (k : ℝ) / (pStar * (n : ℝ)) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    refine (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) hfrac (by positivity))).trans_eq ?_
    rw [one_div, ← Real.inv_rpow (by positivity), inv_div,
      show pStar * (n : ℝ) / 2 = (pStar / 2) * (n : ℝ) by ring,
      Real.mul_rpow (by positivity) hn_pos.le]
  have hbase_le : 1 + Ccov / ρ₀ ≤
      (1 + Ccov * (pStar / 2) ^ (1 / (d : ℝ))) * (n : ℝ) ^ (1 / (d : ℝ)) := by
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hCmul : Ccov / ρ₀ ≤ Ccov * (pStar / 2) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left hinv_ρ₀ hCcov).trans_eq (by ring)
    nlinarith only [hn_rpow_ge1, hCmul]
  calc ((coveringNumber S ρ₀).toNat : ℝ)
      ≤ ((1 + Ccov * (pStar / 2) ^ (1 / (d : ℝ))) * (n : ℝ) ^ (1 / (d : ℝ))) ^ d :=
        hcov_le.trans (pow_le_pow_left₀ (by positivity) hbase_le d)
    _ = (1 + Ccov * (pStar / 2) ^ (1 / (d : ℝ))) ^ d * (n : ℝ) := by
        rw [mul_pow]; congr 1
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          one_div_mul_cancel hd.ne', Real.rpow_one]

private lemma log_shattering_le_euclidean {D n : ℕ} (S : Set (EuclideanSpace ℝ (Fin D)))
    [Nonempty S] {δ' : ℝ} (hn3 : 3 ≤ n) (hδ'_pos : 0 < δ') (hδ'_half : δ' ≤ 1 / 2) :
    0 ≤ Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') ∧
    Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') ≤
      (Real.log (32 / δ') + 2 * ((D : ℝ) + 1)) * Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hS1 : (1 : ℝ) ≤ (ballShatteringCoeff S n : ℝ) := by
    exact_mod_cast one_le_ballShatteringCoeff S n
  have hS_pos : (0 : ℝ) < (ballShatteringCoeff S n : ℝ) := by linarith
  have hSsq1 : (1 : ℝ) ≤ (ballShatteringCoeff S n : ℝ) ^ 2 := one_le_pow₀ hS1
  have hnn : 0 ≤ Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') :=
    Real.log_nonneg (by rw [one_le_div hδ'_pos]; linarith)
  have hS_le : (ballShatteringCoeff S n : ℝ) ≤ 4 * (n : ℝ) ^ (D + 1) := by
    have hnat := ballShatteringCoeff_subtype_le S n
    have h1 : (1 : ℕ) ≤ n ^ (D + 1) := Nat.one_le_pow _ _ hn1
    exact_mod_cast (show ballShatteringCoeff S n ≤ 4 * n ^ (D + 1) by omega)
  have harg_le : 2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ' ≤
      (32 / δ') * (n : ℝ) ^ (2 * (D + 1)) := by
    have hsq : (ballShatteringCoeff S n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (2 * (D + 1)) := by
      calc (ballShatteringCoeff S n : ℝ) ^ 2
          ≤ (4 * (n : ℝ) ^ (D + 1)) ^ 2 := by nlinarith only [hS_pos, hS_le]
        _ = 16 * (n : ℝ) ^ (2 * (D + 1)) := by rw [mul_pow, ← pow_mul]; ring
    rw [div_le_iff₀ hδ'_pos]
    calc 2 * (ballShatteringCoeff S n : ℝ) ^ 2
        ≤ 2 * (16 * (n : ℝ) ^ (2 * (D + 1))) := by linarith
      _ = 32 / δ' * (n : ℝ) ^ (2 * (D + 1)) * δ' := by field_simp [hδ'_pos.ne']; ring
  have hlog32_nn : 0 ≤ Real.log (32 / δ') :=
    Real.log_nonneg (by rw [one_le_div hδ'_pos]; linarith)
  refine ⟨hnn, ?_⟩
  calc Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')
      ≤ Real.log ((32 / δ') * (n : ℝ) ^ (2 * (D + 1))) := Real.log_le_log (by positivity) harg_le
    _ = Real.log (32 / δ') + ((2 * (D + 1) : ℕ) : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ Real.log (32 / δ') * Real.log (n : ℝ) + 2 * ((D : ℝ) + 1) * Real.log (n : ℝ) := by
        have hcast : ((2 * (D + 1) : ℕ) : ℝ) = 2 * ((D : ℝ) + 1) := by push_cast; ring
        rw [hcast]; nlinarith only [hlog32_nn, hlog_ge1]
    _ = (Real.log (32 / δ') + 2 * ((D : ℝ) + 1)) * Real.log (n : ℝ) := by ring

/-- Shared Euclidean-subset asymptotic uniform rate theorem. -/
private theorem knn_uniform_rate_euclidean_subset {D d : ℕ} (hd_nat : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin D))} {PX : Measure S} [IsProbabilityMeasure PX]
    {pStar epsStar Ccov c₁ c₂ : ℝ} {L α : ℝ≥0}
    {η ζ : ℕ → S → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hCcov : 0 ≤ Ccov) (hc₁ : 0 < c₁)
    (hdense : IsDenseCovariates PX pStar epsStar (d : ℝ))
    (hcov : ∀ ε : ℝ, 0 < ε → coveringNumber S ε ≤ ((⌊Ccov / ε⌋₊ + 1) ^ d : ℕ))
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * (α : ℝ) + (d : ℝ)))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : S, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  intro δ hδ
  have : Nonempty S := nonempty_of_isProbabilityMeasure PX
  have : TopologicalSpace.SeparableSpace S := hdense.separableSpace
  obtain ⟨hp, heps, hd, -⟩ := (isDenseCovariates_def PX pStar epsStar (d : ℝ)).mp hdense
  have hα_pos : (0 : ℝ) < (α : ℝ) := (hholder 0).alpha_pos
  let A : ℝ := 2 * (α : ℝ) + (d : ℝ)
  have hA_pos : 0 < A := by positivity
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_lt1 : δ' < 1 := hδ'_le_half.trans_lt (by norm_num)
  let Klog : ℝ := Real.log (32 / δ') + 2 * ((D : ℝ) + 1)
  have hKlog_pos : 0 < Klog := by
    have : 0 ≤ Real.log (32 / δ') := Real.log_nonneg (by rw [one_le_div hδ'_pos]; linarith)
    dsimp only [Klog]; positivity
  let cr : ℝ := c₁ ^ (A / (d : ℝ))
  have hcr_pos : 0 < cr := Real.rpow_pos_of_pos hc₁ _
  let c₂' : ℝ := max c₂ c₁
  have hc₂'_pos : 0 < c₂' := hc₁.trans_le (le_max_right c₂ c₁)
  let q : ℝ := pStar * epsStar ^ (d : ℝ) / (2 * c₂')
  have hq_pos : 0 < q := by positivity
  let C_bias : ℝ :=
    max ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (2 * c₂' / pStar) ^ ((α : ℝ) / (d : ℝ)))
      ((1 / q) ^ ((α : ℝ) / (d : ℝ)))
  have hCbias_nn : 0 ≤ C_bias := le_trans (by positivity) (le_max_right _ _)
  let C : ℝ := C_bias + 2 * Klog / (3 * c₁) * (cr⁻¹) ^ ((α : ℝ) / A) +
    Real.sqrt (2 * Klog / c₁) + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  let Bcov : ℝ := (1 + Ccov * (pStar / 2) ^ (1 / (d : ℝ))) ^ d
  have htail_tendsto : Tendsto (fun n : ℕ =>
      Bcov * ((n : ℝ) * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (2 * (α : ℝ) / A)))) atTop (nhds 0) := by
    simpa using (tendsto_nat_mul_exp_neg_rpow (a := c₁ / 4) (γ := 2 * (α : ℝ) / A)
      (by positivity) (by positivity)).const_mul Bcov
  have hev_tail : ∀ᶠ (n : ℕ) in atTop,
      Bcov * ((n : ℝ) * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (2 * (α : ℝ) / A))) ≤ δ / 2 :=
    htail_tendsto.eventually (ge_mem_nhds (half_pos hδ))
  filter_upwards [hk_asymp, hev_tail, eventually_ge_atTop 3] with n ⟨hk1, hk2⟩ htail_n hn3
  have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hr_pos : 0 < r n := (huci n).r_pos
  set s : ℝ := Real.log (n : ℝ)
  set kStar : ℝ := (n : ℝ) ^ (2 * (α : ℝ) / A) * s ^ ((d : ℝ) / A) * (r n) ^ (-(d : ℝ) / A)
  have hkStar_pos : 0 < kStar := by positivity
  have hk_rpos : (0 : ℝ) < (k n : ℝ) := (mul_pos hc₁ hkStar_pos).trans_le hk1
  have hk_pos : 0 < k n := by exact_mod_cast hk_rpos
  have hk2' : (k n : ℝ) ≤ c₂' * kStar :=
    hk2.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ c₁) hkStar_pos.le)
  set rate : ℝ := (s / (n : ℝ)) ^ ((α : ℝ) / A) * (r n) ^ (((α : ℝ) + (d : ℝ)) / A)
  have hrate_pos : 0 < rate := by positivity
  have hkStar_div_n : kStar / (n : ℝ) = (s / ((n : ℝ) * r n)) ^ ((d : ℝ) / A) :=
    (kStar_rate_algebra hα_pos hd hn_pos hlog_pos hr_pos (by positivity : (0 : ℝ) < r n / (s / n))
      (by rw [div_mul_cancel₀ _ (by positivity)])).1
  have hrn_ge : cr * (s / (n : ℝ)) ≤ r n := by
    have hk_div_le : (k n : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast hk_le n)
    have hpow_le : (s / ((n : ℝ) * r n)) ^ ((d : ℝ) / A) ≤ c₁⁻¹ := by
      have h1 : c₁ * (kStar / (n : ℝ)) ≤ 1 := by
        have := div_le_div_of_nonneg_right hk1 hn_pos.le
        rw [mul_div_assoc] at this; exact this.trans hk_div_le
      rw [hkStar_div_n] at h1; rw [inv_eq_one_div, le_div_iff₀ hc₁]; linarith
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ A / (d : ℝ))
    rw [← Real.rpow_mul (by positivity),
      show (d : ℝ) / A * (A / (d : ℝ)) = 1 by field_simp [hd.ne', hA_pos.ne'],
      Real.rpow_one, Real.inv_rpow hc₁.le, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) hcr_pos] at h1
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]; linarith
  obtain ⟨-, hbias_id, hsqrt_id, hlin_le⟩ :=
    kStar_rate_algebra hα_pos hd hn_pos hlog_pos hr_pos hcr_pos hrn_ge
  change r n * (kStar / (n : ℝ)) ^ ((α : ℝ) / (d : ℝ)) = rate at hbias_id
  change Real.sqrt (r n * s / kStar) = rate at hsqrt_id
  change s / kStar ≤ (cr⁻¹) ^ ((α : ℝ) / A) * rate at hlin_le
  obtain ⟨hlogS_nn, hlogS_le⟩ := log_shattering_le_euclidean S hn3 hδ'_pos hδ'_le_half
  change Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') ≤ Klog * s at hlogS_le
  have ht2 : 2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') ≤
      (2 * Klog / (3 * c₁) * (cr⁻¹) ^ ((α : ℝ) / A)) * rate := by
    have hdiv : 2 / (3 * (k n : ℝ)) ≤ 2 / (3 * (c₁ * kStar)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc _ ≤ 2 / (3 * (c₁ * kStar)) * (Klog * s) :=
            mul_le_mul hdiv hlogS_le hlogS_nn (by positivity)
      _ = (2 * Klog / (3 * c₁)) * (s / kStar) := by field_simp [hc₁.ne', hkStar_pos.ne']
      _ ≤ (2 * Klog / (3 * c₁)) * ((cr⁻¹) ^ ((α : ℝ) / A) * rate) :=
          mul_le_mul_of_nonneg_left hlin_le (by positivity)
      _ = _ := by ring
  have ht3 : Real.sqrt (2 * r n / (k n : ℝ) *
        Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')) ≤
      Real.sqrt (2 * Klog / c₁) * rate := by
    have hinner : 2 * r n / (k n : ℝ) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') ≤
        (2 * Klog / c₁) * (r n * s / kStar) := by
      have h1 : 2 * r n / (k n : ℝ) ≤ 2 * r n / (c₁ * kStar) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hk1
      exact (mul_le_mul h1 hlogS_le hlogS_nn (by positivity)).trans_eq
        (by field_simp [hc₁.ne', hkStar_pos.ne'])
    calc _ ≤ Real.sqrt ((2 * Klog / c₁) * (r n * s / kStar)) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (2 * Klog / c₁) * rate := by rw [Real.sqrt_mul (by positivity), hsqrt_id]
  by_cases hkn : (k n : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ (d : ℝ) / 2
  · have hmain := (knn_uniform_error_bound hk_pos (hk_le n) hδ'_pos hdense
      (huci n) (hholder n) hkn).1
    have ht1 : (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
        (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / (d : ℝ)) ≤ C_bias * rate := by
      have hle : 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤ (2 * c₂' / pStar) * (kStar / (n : ℝ)) :=
        (show 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤ 2 * (c₂' * kStar) / (pStar * (n : ℝ)) by
          gcongr).trans_eq (by ring)
      have hpow : (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / (d : ℝ)) ≤
          (2 * c₂' / pStar) ^ ((α : ℝ) / (d : ℝ)) * (kStar / (n : ℝ)) ^ ((α : ℝ) / (d : ℝ)) :=
        (Real.rpow_le_rpow (by positivity) hle (by positivity)).trans_eq
          (Real.mul_rpow (by positivity) (by positivity))
      calc _ ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
              ((2 * c₂' / pStar) ^ ((α : ℝ) / (d : ℝ)) *
                (kStar / (n : ℝ)) ^ ((α : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (2 * c₂' / pStar) ^ ((α : ℝ) / (d : ℝ))) * rate := by
            rw [← hbias_id]; ring
        _ ≤ C_bias * rate := mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_pos.le
    have hbound_le :
        (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
          (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / (d : ℝ)) +
        2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') +
        Real.sqrt (2 * r n / (k n : ℝ) *
          Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')) ≤ C * rate := by
      dsimp only [C]; linarith only [ht1, ht2, ht3, hrate_pos]
    have hk_lower : c₁ * (n : ℝ) ^ (2 * (α : ℝ) / A) ≤ (k n : ℝ) := by
      have hs1 : (1 : ℝ) ≤ s ^ ((d : ℝ) / A) := Real.one_le_rpow hlog_ge1 (by positivity)
      have hr1 : (1 : ℝ) ≤ (r n) ^ (-(d : ℝ) / A) := by
        rw [neg_div, Real.rpow_neg hr_pos.le]
        exact (one_le_inv₀ (by positivity)).mpr
          (Real.rpow_le_one hr_pos.le (huci n).r_le_one (by positivity))
      have hks : (n : ℝ) ^ (2 * (α : ℝ) / A) ≤ kStar := by
        dsimp only [kStar]
        have h1 : (1 : ℝ) ≤ s ^ ((d : ℝ) / A) * (r n) ^ (-(d : ℝ) / A) :=
          by nlinarith only [hs1, hr1]
        have h2 : 0 < (n : ℝ) ^ (2 * (α : ℝ) / A) := Real.rpow_pos_of_pos hn_pos _
        nlinarith only [h1, h2]
      exact (mul_le_mul_of_nonneg_left hks hc₁.le).trans hk1
    have htail_cov :
        ((coveringNumber S ((2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / (d : ℝ)))).toNat : ℝ) *
          Real.exp (-(k n : ℝ) / 4) ≤ δ / 2 := by
      have hcov_B := covering_tail_bound hd_nat hn1 hk_pos hp hCcov hcov
      have hexp_le : Real.exp (-(k n : ℝ) / 4) ≤
          Real.exp (-(c₁ / 4) * (n : ℝ) ^ (2 * (α : ℝ) / A)) :=
        Real.exp_le_exp.mpr (by linarith only [hk_lower])
      calc _ ≤ (Bcov * (n : ℝ)) * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (2 * (α : ℝ) / A)) :=
            mul_le_mul hcov_B hexp_le (by positivity) (by positivity)
        _ = Bcov * ((n : ℝ) * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (2 * (α : ℝ) / A))) := by ring
        _ ≤ δ / 2 := htail_n
    have hmono :
        (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : S, C * rate < |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤
        (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : S,
            (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
              (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / (d : ℝ)) +
            2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') +
            Real.sqrt (2 * r n / (k n : ℝ) *
              Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')) <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } :=
      measureReal_mono (fun p ⟨x, hx⟩ => ⟨x, hbound_le.trans_lt hx⟩) (measure_ne_top _ _)
    exact hmono.trans (hmain.trans (by linarith only [htail_cov, hδ'_le]))
  · push Not at hkn
    have hq_lt : q < (s / ((n : ℝ) * r n)) ^ ((d : ℝ) / A) := by
      have h2 : (k n : ℝ) / (n : ℝ) ≤ c₂' * (kStar / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hk2' hn_pos.le
      rw [hkStar_div_n] at h2
      dsimp only [q]; rw [div_lt_iff₀ (by positivity)]; linarith only [hkn, h2]
    have hr_le_bias : r n ≤ C_bias * rate := by
      have hpow := Real.rpow_le_rpow hq_pos.le hq_lt.le
        (by positivity : (0 : ℝ) ≤ (α : ℝ) / (d : ℝ))
      rw [← hkStar_div_n] at hpow
      have hmul : q ^ ((α : ℝ) / (d : ℝ)) * r n ≤ rate := by
        rw [← hbias_id]; nlinarith only [hpow, hr_pos]
      have hdiv : r n ≤ (1 / q) ^ ((α : ℝ) / (d : ℝ)) * rate := by
        rw [one_div, Real.inv_rpow hq_pos.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith only [hmul]
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_pos.le)
    have hbound_le :
        r n + 2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') +
        Real.sqrt (2 * r n / (k n : ℝ) *
          Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')) ≤ C * rate := by
      dsimp only [C]; linarith only [hr_le_bias, ht2, ht3, hrate_pos]
    have htriv := knn_uniform_error_trivial_bias (PX := PX) hk_pos (hk_le n) hδ'_pos hδ'_lt1
      (huci n) (hholder n)
    have hmono :
        (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : S, C * rate < |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤
        (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : S,
            r n + 2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ') +
            Real.sqrt (2 * r n / (k n : ℝ) *
              Real.log (2 * ((ballShatteringCoeff S n : ℝ) ^ 2) / δ')) <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } :=
      measureReal_mono (fun p ⟨x, hx⟩ => ⟨x, hbound_le.trans_lt hx⟩) (measure_ne_top _ _)
    exact hmono.trans (htriv.trans (by linarith only [hδ'_le, hδ]))

/-- **Implicit Manifold Corollary (surjective form)**: for any subset
`Y ⊆ EuclideanSpace ℝ (Fin D)`, any probability measure `PZ` on `UnitCube d` (`1 ≤ d`) with
density bounded below by `c₀ > 0`, and any surjective `L_T`-Lipschitz map `T : UnitCube d → Y`,
the pushforward covariate law `PX = PZ.map T` achieves the intrinsic-dimension $k$NN uniform rate
`O_P(((log n)/n)^(α/(2α+d)) * r_n^((α+d)/(2α+d)))`. -/
theorem knn_uniform_rate_implicit_manifold_surj {d D : ℕ} (hd : 1 ≤ d)
    {Y : Set (EuclideanSpace ℝ (Fin D))} {PZ : Measure (UnitCube d)} [IsProbabilityMeasure PZ]
    {c₀ c₁ c₂ : ℝ} {L_T L α : ℝ≥0} {T : UnitCube d → Y}
    {η ζ : ℕ → Y → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlow : ∀ s : Set (UnitCube d), MeasurableSet s →
      ENNReal.ofReal c₀ * volume (Subtype.val '' s) ≤ PZ s)
    (hT_surj : Function.Surjective T) (hT_lip : LipschitzWith L_T T)
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * (α : ℝ) + (d : ℝ)))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))
      (knnSampleMeasure (PZ.map T) n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : Y, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  let L_T' : ℝ≥0 := max L_T 1
  have hL_T'_pos : 0 < L_T' := lt_of_lt_of_le zero_lt_one (le_max_right L_T 1)
  have hT_lip' : LipschitzWith L_T' T := hT_lip.weaken (le_max_left L_T 1)
  have : IsProbabilityMeasure (PZ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_lip.continuous.measurable.aemeasurable).mpr
      inferInstance
  have hdense_Y := isDenseCovariates_lipschitz_image
    (isDenseCovariates_unitCube_of_density_lower hd hc₀ hlow) hT_surj hT_lip' hL_T'_pos
  have hcov_Y : ∀ ε : ℝ, 0 < ε →
      coveringNumber Y ε ≤ ((⌊((L_T' : ℝ) * Real.sqrt d / 2) / ε⌋₊ + 1) ^ d : ℕ) := fun ε hε => by
    rw [div_div]; exact coveringNumber_surj_lipschitz_image_le hT_surj hT_lip' hε
  exact knn_uniform_rate_euclidean_subset hd (by positivity) hc₁ hdense_Y hcov_Y
    huci hholder hk_le hk_asymp

/-- **Implicit Manifold Corollary (`appendix.tex:776-782`)**: if `Z` is a `[0, 1]^d`-valued random
variable (`1 ≤ d`) with density lower bounded by `c₀ > 0` and `X = T(Z)` for an `L_T`-Lipschitz
map `T : [0, 1]^d → ℝ^D`, then for
`k_n ≍ n^(2α/(2α+d)) (log n)^(d/(2α+d)) r_n^(-d/(2α+d))`,
`‖η_n - η̂_{k_n}‖_∞ = O_P(((log n)/n)^(α/(2α+d)) * r_n^((α+d)/(2α+d)))`, depending only on the
intrinsic dimension `d` rather than the ambient dimension `D`. -/
theorem knn_uniform_rate_implicit_manifold {d D : ℕ} (hd : 1 ≤ d)
    {PZ : Measure (UnitCube d)} [IsProbabilityMeasure PZ]
    {c₀ c₁ c₂ : ℝ} {L_T L α : ℝ≥0} {T : UnitCube d → EuclideanSpace ℝ (Fin D)}
    {η ζ : ℕ → Set.range T → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlow : ∀ s : Set (UnitCube d), MeasurableSet s →
      ENNReal.ofReal c₀ * volume (Subtype.val '' s) ≤ PZ s)
    (hT_lip : LipschitzWith L_T T)
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * (α : ℝ) + (d : ℝ)))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))
      (knnSampleMeasure (PZ.map (Set.rangeFactorization T)) n (η n) hη_meas
          (huci n).eta_mem_Icc).real
          { p | ∃ x : Set.range T, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ :=
  knn_uniform_rate_implicit_manifold_surj hd hc₀ hc₁ hlow Set.rangeFactorization_surjective hT_lip
    huci hholder hk_le hk_asymp

/-- **Corollary 16 (`corrollary:euclidean_AC_uniform_rate`, `main.tex:522-531`)**: on the unit cube
`UnitCube d` (`1 ≤ d`) equipped with a probability measure `PX` whose density is bounded below by
`c₀ > 0`, tuning `k_n ≍ n^(2α/(2α+d)) (log n)^(d/(2α+d)) r_n^(-d/(2α+d))` achieves
`‖η_n - η̂_{k_n}‖_∞ = O_P(((log n)/n)^(α/(2α+d)) * r_n^((α+d)/(2α+d)))`.
Derived directly from `knn_uniform_rate_implicit_manifold_surj` with `T = id`. -/
theorem knn_uniform_rate_euclidean_ac {d : ℕ} (hd : 1 ≤ d)
    {PX : Measure (UnitCube d)} [IsProbabilityMeasure PX]
    {c₀ c₁ c₂ : ℝ} {L α : ℝ≥0}
    {η ζ : ℕ → UnitCube d → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlow : ∀ s : Set (UnitCube d), MeasurableSet s →
      ENNReal.ofReal c₀ * volume (Subtype.val '' s) ≤ PX s)
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * (α : ℝ) + (d : ℝ)))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : UnitCube d, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  simpa only [Measure.map_id] using
    knn_uniform_rate_implicit_manifold_surj (T := (id : UnitCube d → UnitCube d)) (L_T := 1)
      hd hc₀ hc₁ hlow Function.surjective_id LipschitzWith.id huci hholder hk_le hk_asymp

/-- Explicit `withDensity` specialization of Corollary 16 (`corrollary:euclidean_AC_uniform_rate`,
`main.tex:522-531`) when `PX = (uniformUnitCubeMeasure d).withDensity f` with `f ≥ c₀ > 0` a.e. -/
theorem knn_uniform_rate_euclidean_ac_withDensity {d : ℕ} (hd : 1 ≤ d)
    {f : UnitCube d → ℝ≥0∞} {c₀ c₁ c₂ : ℝ} {L α : ℝ≥0}
    {η ζ : ℕ → UnitCube d → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hf : ∀ᵐ z ∂(uniformUnitCubeMeasure d), ENNReal.ofReal c₀ ≤ f z)
    [IsProbabilityMeasure ((uniformUnitCubeMeasure d).withDensity f)]
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * (α : ℝ) + (d : ℝ)))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((α : ℝ) / (2 * (α : ℝ) + (d : ℝ))) *
        (r n) ^ (((α : ℝ) + (d : ℝ)) / (2 * (α : ℝ) + (d : ℝ)))
      (knnSampleMeasure ((uniformUnitCubeMeasure d).withDensity f) n (η n) hη_meas
          (huci n).eta_mem_Icc).real
          { p | ∃ x : UnitCube d, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ :=
  knn_uniform_rate_euclidean_ac hd hc₀ hc₁ (fun s hs => by
    rw [withDensity_apply f hs, ← uniformUnitCubeMeasure_apply hs, ← setLIntegral_const]
    exact setLIntegral_mono_ae' hs (hf.mono fun _ hz _ => hz))
    huci hholder hk_le hk_asymp

end UniformRateCorollaries

/-! ### Section 5: Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness instantiating Corollary 16 (`knn_uniform_rate_euclidean_ac`) on
`uniformUnitCubeMeasure d` (`1 ≤ d`) with the non-constant `1`-Lipschitz regression profile
`ζ(x) = x₀`, vanishing UCI schedule `r_n = (n + 1)^(-1/2) → 0`, and asymptotically optimal
`k_n = min n (⌊kStar n⌋₊ + 1)`. -/
theorem knn_uniform_rate_euclidean_ac_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    ∃ (η ζ : ℕ → UnitCube d → ℝ) (r : ℕ → ℝ) (k : ℕ → ℕ) (hk_le : ∀ n, k n ≤ n)
      (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
      (hholder : ∀ n, IsHolderReg (ζ n) 1 1),
      Tendsto r atTop (nhds 0) ∧
      (∀ n, ∃ x y : UnitCube d, ζ n x ≠ ζ n y) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
        have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
        let rate := (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (2 * (1 : ℝ) + (d : ℝ))) *
          (r n) ^ (((1 : ℝ) + (d : ℝ)) / (2 * (1 : ℝ) + (d : ℝ)))
        (knnSampleMeasure (uniformUnitCubeMeasure d) n (η n) hη_meas
            (huci n).eta_mem_Icc).real
            { p | ∃ x : UnitCube d, C * rate <
              |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  let i₀ : Fin d := ⟨0, hd⟩
  let ζ : ℕ → UnitCube d → ℝ := fun _ x => x.1 i₀
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)
  let η : ℕ → UnitCube d → ℝ := fun n x => r n * ζ n x
  let A : ℝ := 2 * (1 : ℝ) + (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let kStar : ℕ → ℝ := fun n =>
    (n : ℝ) ^ (2 * (1 : ℝ) / A) * (Real.log (n : ℝ)) ^ ((d : ℝ) / A) * (r n) ^ (-(d : ℝ) / A)
  let k : ℕ → ℕ := fun n => min n (⌊kStar n⌋₊ + 1)
  have hk_le : ∀ n, k n ≤ n := fun n => min_le_left _ _
  let x₀ : UnitCube d := ⟨0, mem_minimaxCube.mpr fun _ => by simp⟩
  let x₁ : UnitCube d := ⟨WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)),
    mem_minimaxCube.mpr fun _ => by simp⟩
  have huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n) := fun n => by
    rw [isUniformClassImbalance_def]
    refine ⟨⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)⟩,
      fun x => mem_minimaxCube.mp x.2 i₀, le_antisymm ?_ ?_, fun _ => rfl⟩
    · exact csSup_le ⟨ζ n x₀, Set.mem_range_self x₀⟩
        (by rintro _ ⟨x, rfl⟩; exact (mem_minimaxCube.mp x.2 i₀).2)
    · exact le_csSup ⟨1, by rintro _ ⟨x, rfl⟩; exact (mem_minimaxCube.mp x.2 i₀).2⟩ ⟨x₁, rfl⟩
  have hholder : ∀ n, IsHolderReg (ζ n) 1 1 := fun n => by
    rw [isHolderReg_def]
    refine ⟨⟨zero_lt_one, le_rfl⟩, fun x y => ?_⟩
    simp only [ENNReal.coe_one, one_mul, NNReal.coe_one, ENNReal.rpow_one]
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simpa [ζ, Real.norm_eq_abs] using PiLp.norm_apply_le (x.1 - y.1) i₀
  have hr_tendsto : Tendsto r atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun n => by
        dsimp only [Function.comp_apply, r]; congr 1; ring
  have hkStar_div_tendsto : Tendsto (fun n : ℕ => kStar n / (n : ℝ)) atTop (nhds 0) := by
    have hinner : Tendsto (fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) * r n)) atTop (nhds 0) := by
      have hdom : Tendsto (fun n : ℕ => (4 * Real.sqrt 2) * (n : ℝ) ^ (-(1 : ℝ) / 4))
          atTop (nhds 0) := by
        simpa [neg_div] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul (4 * Real.sqrt 2)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        positivity
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
          rw [Real.log_rpow hn_pos] at h1; linarith
        have hinv_r : (r n)⁻¹ ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          dsimp only [r]
          rw [neg_div, Real.rpow_neg (by positivity), inv_inv]
          calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            _ = Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Real.mul_rpow (by norm_num) hn_pos.le, ← Real.sqrt_eq_rpow]
        calc Real.log (n : ℝ) / ((n : ℝ) * r n)
            = Real.log (n : ℝ) * (r n)⁻¹ / (n : ℝ) := by ring
          _ ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) *
                (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hlog_le hinv_r (inv_nonneg.mpr (by positivity)) (by positivity))
                hn_pos.le
          _ = (4 * Real.sqrt 2) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [show (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) /
                    (n : ℝ) =
                  (4 * Real.sqrt 2) *
                    ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) by ring]
              congr 1
              rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; congr 1; norm_num
    have hpow : Tendsto (fun n : ℕ =>
        (Real.log (n : ℝ) / ((n : ℝ) * r n)) ^ ((d : ℝ) / A)) atTop (nhds 0) := by
      have hcont := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (d : ℝ) / A)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at hcont
      exact hcont.comp hinner
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      exact lt_of_lt_of_le zero_lt_one (by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith)))
    exact (kStar_rate_algebra zero_lt_one hd_pos hn_pos hlog_pos (huci n).r_pos
      (by positivity : (0 : ℝ) < r n / (Real.log (n : ℝ) / (n : ℝ)))
      (by rw [div_mul_cancel₀ _ (by positivity)])).1.symm
  have hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kS := (n : ℝ) ^ (2 * ((1 : ℝ≥0) : ℝ) / (2 * ((1 : ℝ≥0) : ℝ) + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * ((1 : ℝ≥0) : ℝ) + (d : ℝ))) *
        (r n) ^ (-(d : ℝ) / (2 * ((1 : ℝ≥0) : ℝ) + (d : ℝ)))
      1 * kS ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ 2 * kS := by
    have hev_half : ∀ᶠ (n : ℕ) in atTop, kStar n / (n : ℝ) ≤ 1 / 2 :=
      hkStar_div_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev_half, eventually_ge_atTop 3] with n hhalf hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have hkS_ge1 : 1 ≤ kStar n := by
      dsimp only [kStar]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * (1 : ℝ) / A) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((d : ℝ) / A) :=
        Real.one_le_rpow hlog_ge1 (by positivity)
      have h3 : (1 : ℝ) ≤ (r n) ^ (-(d : ℝ) / A) := by
        rw [neg_div, Real.rpow_neg (huci n).r_pos.le]
        exact (one_le_inv₀ (by positivity)).mpr
          (Real.rpow_le_one (huci n).r_pos.le (huci n).r_le_one (by positivity))
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hfloor_le_n : ⌊kStar n⌋₊ + 1 ≤ n := by
      have hkS_le : kStar n ≤ (n : ℝ) / 2 := by
        have := (div_le_iff₀ hn_pos).mp hhalf; linarith
      exact_mod_cast (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ kStar n)] :
        ((⌊kStar n⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    have hk_eq : k n = ⌊kStar n⌋₊ + 1 := min_eq_right hfloor_le_n
    change 1 * kStar n ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ 2 * kStar n
    rw [hk_eq]; push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (kStar n)],
      by linarith [Nat.floor_le (by linarith : 0 ≤ kStar n)]⟩
  refine ⟨η, ζ, r, k, hk_le, huci, hholder, hr_tendsto,
    fun _ => ⟨x₀, x₁, by change (0 : ℝ) ≠ 1; norm_num⟩, ?_⟩
  simpa only [NNReal.coe_one] using
    knn_uniform_rate_euclidean_ac (PX := uniformUnitCubeMeasure d) (L := 1) (α := 1)
      hd zero_lt_one zero_lt_one
      (fun s hs => by rw [ENNReal.ofReal_one, one_mul, uniformUnitCubeMeasure_apply hs])
      huci hholder hk_le hk_asymp

end NonVacuity

end Papers.arxiv_2107_01777
