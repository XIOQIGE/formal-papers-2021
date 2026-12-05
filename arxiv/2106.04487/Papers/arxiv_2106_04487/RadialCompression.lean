module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.MultipoleExpansion

import Mathlib.Analysis.Analytic.Binomial

/-!
# Separable Radial Rank Compression and Inverse-Power Kernel Collapse

Formalizes the separable radial rank definition `HasRadialRankAtMost` (Section A.4,
`\label{eq:f_g}`), the parity-based general upper bound `radialRankBound`, the Gegenbauer
generating function Taylor coefficient identity for `(1 - 2 t x + t^2)^(-α)`, general
vanishing and rank bounds `s + 1` for shifted inverse-power kernels `K(r) = r^(-m)` in
dimensions `d = 2s + m + 2`, exact rank-1 collapse of `K(r) = r^(-(d-2))` (including 3D
Coulomb `1/r`), and the 3D harmonic dimension formula `harmonicDim_three` (`|\mathcal{H}_k| =
2k + 1`) of Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform* (`arXiv:2106.04487v1`).

## Main declarations

* `Papers.arxiv_2106_04487.radialGegenbauerRFactor`,
  `Papers.arxiv_2106_04487.radialGegenbauerPartial_eq_sum_even`: even-step reindexing of
  `\overline{\mathcal{K}}_p^{(k)}(r', r)`.
* `Papers.arxiv_2106_04487.HasRadialRankAtMost`,
  `Papers.arxiv_2106_04487.HasHarmonicRadialRankAtMost`,
  `Papers.arxiv_2106_04487.hasHarmonicRadialRankAtMost_iff`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_radialRankBound`: separable radial rank
  `\mathcal{R}_k` and general bound `\lfloor (p - k + 2) / 2 \rfloor`.
* `Papers.arxiv_2106_04487.gegenbauer_generating_fn_iteratedDeriv`: Taylor coefficients of
  `(1 - 2 t x + t^2)^(-α)` equal `C_j^{(α)}(x)`.
* `Papers.arxiv_2106_04487.radialGegenbauerTerm_inv_pow_eq_zero_of_lt`,
  `Papers.arxiv_2106_04487.radialGegenbauerTerm_inv_pow_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_pow_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_pow_shift`: shifted inverse-power
  rank `s + 1` and exact rank-1 collapse for `r^(-(d-2))` (`d ≥ 3`).
* `Papers.arxiv_2106_04487.radialGegenbauerTerm_inv_three`,
  `Papers.arxiv_2106_04487.radialGegenbauerPartial_inv_three`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_three`,
  `Papers.arxiv_2106_04487.harmonicDim_three`: 3D `1/r` exact collapse and `|\mathcal{H}_k|`.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - Section A.4 `\label{eq:f_g}` and `\lfloor (p - k + 2)/2 \rfloor` bound (lines 1234–1241):
    `HasRadialRankAtMost`, `HasHarmonicRadialRankAtMost`, `hasRadialRankAtMost_radialRankBound`.
  - Section A.4 `1/r` collapse (lines 1237–1239) and Table 1 rows 1–3 (`1/r`, `1/r^2`, `1/r^3` in
    `d = 2s + m + 2`, lines 1179–1181): `hasRadialRankAtMost_inv_pow_dim`,
    `hasRadialRankAtMost_inv_pow_shift`, `hasRadialRankAtMost_inv_three`.
-/

public section

open Finset
open scoped RealInnerProductSpace Nat Topology

namespace Papers.arxiv_2106_04487

section RadialRank

/-- Target-radius factor of the `(k, j)` radial Gegenbauer term `\overline{\mathcal{K}}_j^{(k)}`
at `r : ℝ`, factoring out `r' ^ j`. -/
noncomputable def radialGegenbauerRFactor (K : ℝ → ℝ) (d k j : ℕ) (r : ℝ) : ℝ :=
  if j = 0 then (if k = 0 then K r else 0)
  else ∑ m ∈ Finset.Icc 1 j,
    iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tBarCoeff d k j m

/-- Unfolding equation for `radialGegenbauerRFactor`. -/
theorem radialGegenbauerRFactor_def (K : ℝ → ℝ) (d k j : ℕ) (r : ℝ) :
    radialGegenbauerRFactor K d k j r =
      if j = 0 then (if k = 0 then K r else 0)
      else ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tBarCoeff d k j m := by
  rfl

/-- Factorization `radialGegenbauerTerm K d k j r' r = r' ^ j * radialGegenbauerRFactor K d k j r`.
-/
theorem radialGegenbauerTerm_eq_pow_mul_rFactor (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) :
    radialGegenbauerTerm K d k j r' r = r' ^ j * radialGegenbauerRFactor K d k j r := by
  rw [radialGegenbauerTerm_def, radialGegenbauerRFactor_def]
  rcases eq_or_ne j 0 with rfl | hj <;> simp [*]

/-- Vanishing of `radialGegenbauerRFactor` when `j < k`. -/
theorem radialGegenbauerRFactor_of_gt {K : ℝ → ℝ} {d k j : ℕ} (h : j < k) (r : ℝ) :
    radialGegenbauerRFactor K d k j r = 0 := by
  rw [radialGegenbauerRFactor_def]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [show k ≠ 0 by omega]
  · simp [hj, tBarCoeff_of_gt h]

/-- Vanishing of `radialGegenbauerRFactor` when `j - k` is odd (for `k ≤ j`). -/
theorem radialGegenbauerRFactor_of_odd_diff {K : ℝ → ℝ} {d k j : ℕ} (hkj : k ≤ j)
    (hodd : (j - k) % 2 ≠ 0) (r : ℝ) :
    radialGegenbauerRFactor K d k j r = 0 := by
  rw [radialGegenbauerRFactor_def]
  rcases eq_or_ne j 0 with rfl | hj
  · omega
  · simp [hj, tBarCoeff_of_odd_diff hodd]

/-- Vanishing of `radialGegenbauerPartial` when `p < k`. -/
theorem radialGegenbauerPartial_of_lt (K : ℝ → ℝ) (d : ℕ) {p k : ℕ} (hpk : p < k)
    (r' r : ℝ) : radialGegenbauerPartial K d p k r' r = 0 := by
  rw [radialGegenbauerPartial_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Even-step reindexing of `radialGegenbauerPartial`: for `k ≤ p`, only indices `j = k + 2 * s`
(`s : Fin ((p - k) / 2 + 1)`) contribute to the sum. -/
theorem radialGegenbauerPartial_eq_sum_even (K : ℝ → ℝ) (d : ℕ) {p k : ℕ} (hkp : k ≤ p)
    (r' r : ℝ) :
    radialGegenbauerPartial K d p k r' r =
      ∑ s : Fin ((p - k) / 2 + 1),
        r' ^ (k + 2 * s.1) * radialGegenbauerRFactor K d k (k + 2 * s.1) r := by
  rw [radialGegenbauerPartial_def]
  have hfil : (Finset.Icc k p).filter (fun j ↦ (j - k) % 2 = 0) =
      (Finset.univ : Finset (Fin ((p - k) / 2 + 1))).image (fun s ↦ k + 2 * s.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hkj, hjp⟩, hev⟩
      have hs : 2 * ((j - k) / 2) = j - k := by omega
      have hs_le : (j - k) / 2 < (p - k) / 2 + 1 :=
        Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      refine ⟨⟨(j - k) / 2, hs_le⟩, ?_⟩
      dsimp only
      omega
    · rintro ⟨⟨s, hs⟩, rfl⟩
      have h2s : 2 * s ≤ p - k := by
        have := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hs)
        omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show k + 2 * s - k = 2 * s by omega]
      omega
  have hdrop : ∑ j ∈ Finset.Icc k p, radialGegenbauerTerm K d k j r' r =
      ∑ j ∈ (Finset.Icc k p).filter (fun j ↦ (j - k) % 2 = 0),
        radialGegenbauerTerm K d k j r' r := by
    refine (Finset.sum_filter_of_ne fun j hj hne ↦ ?_).symm
    rw [Finset.mem_Icc] at hj
    by_contra hodd
    apply hne
    rw [radialGegenbauerTerm_eq_pow_mul_rFactor,
      radialGegenbauerRFactor_of_odd_diff hj.1 hodd r, mul_zero]
  rw [hdrop, hfil, Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [radialGegenbauerTerm_eq_pow_mul_rFactor]
  · intro a _ b _ hab
    dsimp only at hab
    exact Fin.ext (by omega)

/-- Separable radial rank at most `R` (`\label{eq:f_g}`): `\overline{\mathcal{K}}_p^{(k)}(r', r)`
admits an `R`-term factorization `\sum_{i=1}^R F_i(r) G_i(r')` for all `r' : ℝ` and `0 < r`. -/
def HasRadialRankAtMost (K : ℝ → ℝ) (d p k R : ℕ) : Prop :=
  ∃ F G : Fin R → ℝ → ℝ, ∀ r' r : ℝ, 0 < r →
    radialGegenbauerPartial K d p k r' r = ∑ i : Fin R, F i r * G i r'

/-- Unfolding equation for `HasRadialRankAtMost`. -/
theorem hasRadialRankAtMost_def (K : ℝ → ℝ) (d p k R : ℕ) :
    HasRadialRankAtMost K d p k R ↔
      ∃ F G : Fin R → ℝ → ℝ, ∀ r' r : ℝ, 0 < r →
        radialGegenbauerPartial K d p k r' r = ∑ i : Fin R, F i r * G i r' := by
  rfl

/-- Monotonicity of `HasRadialRankAtMost` with respect to the rank bound `R`. -/
theorem hasRadialRankAtMost_mono {K : ℝ → ℝ} {d p k R₁ R₂ : ℕ} (hR : R₁ ≤ R₂)
    (h : HasRadialRankAtMost K d p k R₁) : HasRadialRankAtMost K d p k R₂ := by
  rcases h with ⟨F, G, hFG⟩
  refine ⟨fun i r ↦ if hi : i.1 < R₁ then F ⟨i.1, hi⟩ r else 0,
    fun i r' ↦ if hi : i.1 < R₁ then G ⟨i.1, hi⟩ r' else 0, fun r' r hr ↦ ?_⟩
  rw [hFG r' r hr]
  have hsum : ∑ i : Fin R₂,
      (if hi : i.1 < R₁ then F ⟨i.1, hi⟩ r else 0) *
        (if hi : i.1 < R₁ then G ⟨i.1, hi⟩ r' else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin R₂)).filter (fun i : Fin R₂ ↦ i.1 < R₁),
        (if hi : i.1 < R₁ then F ⟨i.1, hi⟩ r else 0) *
          (if hi : i.1 < R₁ then G ⟨i.1, hi⟩ r' else 0) := by
    refine (Finset.sum_filter_of_ne fun i _ hi ↦ ?_).symm
    by_contra hlt; apply hi; simp [hlt]
  rw [hsum]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, lt_of_lt_of_le i.2 hR⟩) ?_ ?_ ?_ ?_
  · intro i _; simp [i.2]
  · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  · rintro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨⟨i, hmem⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.2]

/-- Separable radial rank at most `R` in the spherical-harmonic normalization
`\mathcal{K}_p^{(k)}`. -/
def HasHarmonicRadialRankAtMost (K : ℝ → ℝ) (d p k R : ℕ) : Prop :=
  ∃ F G : Fin R → ℝ → ℝ, ∀ r' r : ℝ, 0 < r →
    radialHarmonicPartial K d p k r' r = ∑ i : Fin R, F i r * G i r'

/-- Unfolding equation for `HasHarmonicRadialRankAtMost`. -/
theorem hasHarmonicRadialRankAtMost_def (K : ℝ → ℝ) (d p k R : ℕ) :
    HasHarmonicRadialRankAtMost K d p k R ↔
      ∃ F G : Fin R → ℝ → ℝ, ∀ r' r : ℝ, 0 < r →
        radialHarmonicPartial K d p k r' r = ∑ i : Fin R, F i r * G i r' := by
  rfl

/-- Equivalence between `HasHarmonicRadialRankAtMost` and `HasRadialRankAtMost` for `3 ≤ d`,
via `additionNormConst d k > 0`. -/
theorem hasHarmonicRadialRankAtMost_iff (K : ℝ → ℝ) {d : ℕ} (hd : 3 ≤ d) (p k R : ℕ) :
    HasHarmonicRadialRankAtMost K d p k R ↔ HasRadialRankAtMost K d p k R := by
  have hpart : ∀ r' r : ℝ,
      radialHarmonicPartial K d p k r' r =
        additionNormConst d k * radialGegenbauerPartial K d p k r' r := fun r' r ↦ by
    rw [radialHarmonicPartial_def, radialGegenbauerPartial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ radialHarmonicTerm_eq_additionNormConst_mul k j r' r
  have hz_pos : 0 < additionNormConst d k := additionNormConst_pos hd k
  constructor
  · rintro ⟨F, G, hFG⟩
    refine ⟨fun i r ↦ (additionNormConst d k)⁻¹ * F i r, G, fun r' r hr ↦ ?_⟩
    have heq := hFG r' r hr
    rw [hpart r' r] at heq
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← heq, inv_mul_cancel_left₀ hz_pos.ne']
  · rintro ⟨F, G, hFG⟩
    refine ⟨fun i r ↦ additionNormConst d k * F i r, G, fun r' r hr ↦ ?_⟩
    rw [hpart r' r, hFG r' r hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- General parity upper bound (`neurips_2021.tex` line 1240):
`HasRadialRankAtMost K d p k (radialRankBound p k)` holds for every kernel `K`, dimension `d`,
truncation order `p`, and degree `k`, where `radialRankBound p k = ⌊(p - k + 2) / 2⌋`. -/
theorem hasRadialRankAtMost_radialRankBound (K : ℝ → ℝ) (d p k : ℕ) :
    HasRadialRankAtMost K d p k (radialRankBound p k) := by
  rw [radialRankBound_eq_div_add_one]
  by_cases hkp : k ≤ p
  · refine ⟨fun s r ↦ radialGegenbauerRFactor K d k (k + 2 * s.1) r,
      fun s r' ↦ r' ^ (k + 2 * s.1), fun r' r _ ↦ ?_⟩
    rw [radialGegenbauerPartial_eq_sum_even K d hkp r' r]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun r' r _ ↦ ?_⟩
    rw [radialGegenbauerPartial_of_lt K d (by omega) r' r]
    simp

/-- Harmonic-normalized general parity upper bound for `3 ≤ d`. -/
theorem hasHarmonicRadialRankAtMost_radialRankBound (K : ℝ → ℝ) {d : ℕ} (hd : 3 ≤ d) (p k : ℕ) :
    HasHarmonicRadialRankAtMost K d p k (radialRankBound p k) :=
  (hasHarmonicRadialRankAtMost_iff K hd p k (radialRankBound p k)).mpr
    (hasRadialRankAtMost_radialRankBound K d p k)

end RadialRank

section GegenbauerGeneratingAndInversePower

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ)
    (x : ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ (↑n) (f i) x) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcd1 : ContDiffAt ℝ (↑n) (f a) x := hf a (Finset.mem_insert_self a s)
    have hcd2 : ContDiffAt ℝ (↑n) (fun t ↦ ∑ i ∈ s, f i t) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) =
        fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum, iteratedDeriv_fun_add hcd1 hcd2, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma contDiffAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (↑(n + 1)) f x) : ContDiffAt ℝ (↑n) (deriv f) x := by
  have h1 : ContDiffAt ℝ (↑n) (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp x h1
  have heq : (fun y : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f y)) = deriv f := by
    ext y; exact fderiv_apply_one_eq_deriv
  exact heq ▸ h2

private lemma iteratedDeriv_comp_eq_zero_of_le :
    ∀ (N : ℕ) (ϕ ψ : ℝ → ℝ),
      (∀ n : ℕ, ContDiffAt ℝ (↑n) ϕ 0) → (∀ n : ℕ, ContDiffAt ℝ (↑n) ψ 0) → ψ 0 = 0 →
      (∀ k ≤ N, iteratedDeriv k ϕ 0 = 0) →
      ∀ j ≤ N, iteratedDeriv j (ϕ ∘ ψ) 0 = 0
  | 0, ϕ, ψ, _, _, hψ0, hϕ, j, hj => by
    obtain rfl : j = 0 := by omega
    have h0 := hϕ 0 le_rfl
    rw [iteratedDeriv_zero] at h0
    simp [Function.comp_apply, hψ0, h0]
  | N + 1, ϕ, ψ, hϕ_cd, hψ_cd, hψ0, hϕ, 0, _ => by
    have h0 := hϕ 0 (by omega)
    rw [iteratedDeriv_zero] at h0
    simp [Function.comp_apply, hψ0, h0]
  | N + 1, ϕ, ψ, hϕ_cd, hψ_cd, hψ0, hϕ, j + 1, hj => by
    have hϕ_ev : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ ϕ y :=
      ((hϕ_cd 1).eventually (by decide)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
    have hψ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t :=
      ((hψ_cd 1).eventually (by decide)).mono fun t ht ↦ ht.differentiableAt one_ne_zero
    have hcomp_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ϕ (ψ t) := by
      have hcont : ContinuousAt ψ 0 := (hψ_cd 0).continuousAt
      rw [← hψ0] at hϕ_ev
      exact hcont.eventually hϕ_ev
    have hderiv_ev :
        deriv (ϕ ∘ ψ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv ϕ (ψ t) * deriv ψ t := by
      filter_upwards [hcomp_diff, hψ_ev] with t ht1 ht2
      exact (ht1.hasDerivAt.comp t ht2.hasDerivAt).deriv
    have hdϕ : ∀ n : ℕ, ContDiffAt ℝ (↑n) (deriv ϕ) 0 :=
      fun n ↦ contDiffAt_deriv_of_contDiffAt (hϕ_cd (n + 1))
    have hdψ : ∀ n : ℕ, ContDiffAt ℝ (↑n) (deriv ψ) 0 :=
      fun n ↦ contDiffAt_deriv_of_contDiffAt (hψ_cd (n + 1))
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq j hderiv_ev]
    have hcd1 : ContDiffAt ℝ (↑j) (fun t ↦ deriv ϕ (ψ t)) 0 := by
      have hdp : ContDiffAt ℝ (↑j) (deriv ϕ) (ψ 0) := by rw [hψ0]; exact hdϕ j
      exact hdp.comp 0 (hψ_cd j)
    rw [show (fun t ↦ deriv ϕ (ψ t) * deriv ψ t) =
      (fun t ↦ deriv ϕ (ψ t)) * deriv ψ from rfl, iteratedDeriv_mul hcd1 (hdψ j)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hih := iteratedDeriv_comp_eq_zero_of_le N (deriv ϕ) ψ hdϕ hψ_cd hψ0
      (fun k hk ↦ by rw [← iteratedDeriv_succ']; exact hϕ (k + 1) (by omega)) i (by omega)
    change ↑(j.choose i) * iteratedDeriv i (deriv ϕ ∘ ψ) 0 *
      iteratedDeriv (j - i) (deriv ψ) 0 = 0
    rw [hih, mul_zero, zero_mul]

private lemma gegenbauer_quad_derivs (x : ℝ) :
    let p : ℝ → ℝ := fun t ↦ 1 - 2 * t * x + t ^ 2
    iteratedDeriv 0 p 0 = 1 ∧ iteratedDeriv 1 p 0 = -2 * x ∧ iteratedDeriv 2 p 0 = 2 ∧
      ∀ k : ℕ, iteratedDeriv (k + 3) p 0 = 0 := by
  intro p
  have hp_eq : p = fun t : ℝ ↦ (1 : ℝ) + (-2 * x) * t + t ^ 2 := by
    ext t; dsimp [p]; ring
  have hid (n : ℕ) : iteratedDeriv n p 0 =
      iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) 0 +
        (-2 * x) * iteratedDeriv n (fun t : ℝ ↦ t) 0 +
        iteratedDeriv n (fun t : ℝ ↦ t ^ 2) 0 := by
    rw [hp_eq]
    have hcd1 : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ (1 : ℝ) + (-2 * x) * t) 0 := by fun_prop
    have hcd2 : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ t ^ 2) 0 := by fun_prop
    have hcd0 : ContDiffAt ℝ (↑n) (fun _ : ℝ ↦ (1 : ℝ)) 0 := by fun_prop
    have hcdl : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ (-2 * x) * t) 0 := by fun_prop
    rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_fun_add hcd0 hcdl,
      iteratedDeriv_const_mul_field]
  refine ⟨by simp [p], ?_, ?_, ?_⟩
  · rw [hid 1, iteratedDeriv_const, iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · rw [hid 2, iteratedDeriv_const, iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · intro k
    rw [hid (k + 3), iteratedDeriv_const, iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
    simp [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]

private lemma gegenbauer_lin_derivs (α x : ℝ) :
    let q : ℝ → ℝ := fun t ↦ 2 * α * (x - t)
    iteratedDeriv 0 q 0 = 2 * α * x ∧ iteratedDeriv 1 q 0 = -(2 * α) ∧
      ∀ k : ℕ, iteratedDeriv (k + 2) q 0 = 0 := by
  intro q
  have hq_eq : q = fun t : ℝ ↦ (2 * α * x) + (-(2 * α)) * t := by
    ext t; dsimp [q]; ring
  have hid (n : ℕ) : iteratedDeriv n q 0 =
      iteratedDeriv n (fun _ : ℝ ↦ 2 * α * x) 0 +
        (-(2 * α)) * iteratedDeriv n (fun t : ℝ ↦ t) 0 := by
    rw [hq_eq]
    have hcd0 : ContDiffAt ℝ (↑n) (fun _ : ℝ ↦ 2 * α * x) 0 := by fun_prop
    have hcdl : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ (-(2 * α)) * t) 0 := by fun_prop
    rw [iteratedDeriv_fun_add hcd0 hcdl]
    conv_lhs => rhs; rw [iteratedDeriv_const_mul_field]
  refine ⟨by simp [q], ?_, ?_⟩
  · rw [hid 1, iteratedDeriv_const, iteratedDeriv_fun_id_zero]
    norm_num
  · intro k
    rw [hid (k + 2), iteratedDeriv_const, iteratedDeriv_fun_id_zero]
    simp [show k + 2 ≠ 1 by omega]

private lemma contDiffAt_quad_rpow (α x : ℝ) (n : ℕ) :
    ContDiffAt ℝ (↑n) (fun t : ℝ ↦ (1 - 2 * t * x + t ^ 2) ^ (-α)) 0 :=
  (Real.contDiffAt_rpow_const (Or.inl (by norm_num))).comp 0 (by fun_prop)

private lemma hasDerivAt_quad_rpow (α x t : ℝ) (ht : 0 < 1 - 2 * t * x + t ^ 2) :
    HasDerivAt (fun s : ℝ ↦ (1 - 2 * s * x + s ^ 2) ^ (-α))
      (2 * α * (x - t) * (1 - 2 * t * x + t ^ 2) ^ (-α - 1)) t := by
  have hdp : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * x + s ^ 2) (-2 * x + 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * x * s) (-(2 * x)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (2 * x))
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * x * s + s ^ 2) (-(2 * x) + 2 * t) t :=
      h1.fun_add (by simpa using hasDerivAt_pow 2 t)
    have heq : (fun s : ℝ ↦ 1 - 2 * x * s + s ^ 2) = fun s ↦ 1 - 2 * s * x + s ^ 2 := by
      ext s; ring
    have hder : -(2 * x) + 2 * t = -2 * x + 2 * t := by ring
    rw [heq, hder] at h2
    exact h2
  have hdr : HasDerivAt (fun y : ℝ ↦ y ^ (-α))
      ((-α) * (1 - 2 * t * x + t ^ 2) ^ (-α - 1)) (1 - 2 * t * x + t ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  rw [show 2 * α * (x - t) * (1 - 2 * t * x + t ^ 2) ^ (-α - 1) =
    (-α * (1 - 2 * t * x + t ^ 2) ^ (-α - 1)) * (-2 * x + 2 * t) by ring]
  exact hdr.comp t hdp

/-- **Gegenbauer generating function Taylor coefficients**: for all `α, x : ℝ` and `j : ℕ`,
`(iteratedDeriv j (fun t ↦ (1 - 2 * t * x + t^2)^(-α)) 0) / j! = C_j^{(α)}(x)`. -/
theorem gegenbauer_generating_fn_iteratedDeriv (α x : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (1 - 2 * t * x + t ^ 2) ^ (-α)) 0 / (j.factorial : ℝ) =
      (Polynomial.gegenbauerPoly ℝ α j).eval x := by
  let p : ℝ → ℝ := fun t ↦ 1 - 2 * t * x + t ^ 2
  let q : ℝ → ℝ := fun t ↦ 2 * α * (x - t)
  let f : ℝ → ℝ := fun t ↦ (p t) ^ (-α)
  have hp_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < p t :=
    (show ContinuousAt p 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num [p]))
  have hode_ev : (fun t ↦ p t * deriv f t) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ q t * f t := by
    filter_upwards [hp_pos_ev] with t ht
    rw [(hasDerivAt_quad_rpow α x t ht).deriv]
    have hpow : p t * (p t) ^ (-α - 1) = f t := by
      dsimp only [f]
      conv_lhs => lhs; rw [← Real.rpow_one (p t)]
      rw [← Real.rpow_add ht, show (1 : ℝ) + (-α - 1) = -α by ring]
    calc p t * (2 * α * (x - t) * p t ^ (-α - 1))
        = (p t * p t ^ (-α - 1)) * (2 * α * (x - t)) := by ring
      _ = q t * f t := by rw [hpow]; dsimp only [q]; ring
  obtain ⟨hp0, hp1, hp2, hp3⟩ := gegenbauer_quad_derivs x
  obtain ⟨hq0, hq1, hq2⟩ := gegenbauer_lin_derivs α x
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | k
    · simp
    · have h0 := hode_ev.eq_of_nhds
      rw [show p 0 = 1 by simp [p], one_mul, show f 0 = 1 by simp [f, p], mul_one] at h0
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one,
        Polynomial.gegenbauerPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        iteratedDeriv_one]
      simpa [f, p, q] using h0
    · have hdiff := Filter.EventuallyEq.iteratedDeriv_eq (k + 1) hode_ev
      have hcdp : ContDiffAt ℝ (↑(k + 1)) p 0 := by fun_prop
      have hcdq : ContDiffAt ℝ (↑(k + 1)) q 0 := by fun_prop
      have hcdf : ContDiffAt ℝ (↑(k + 1)) f 0 := contDiffAt_quad_rpow α x (k + 1)
      have hcdf' : ContDiffAt ℝ (↑(k + 1)) (deriv f) 0 :=
        contDiffAt_deriv_of_contDiffAt (contDiffAt_quad_rpow α x (k + 2))
      change iteratedDeriv (k + 1) (p * deriv f) 0 = iteratedDeriv (k + 1) (q * f) 0 at hdiff
      rw [iteratedDeriv_mul hcdp hcdf', iteratedDeriv_mul hcdq hcdf] at hdiff
      have hrhs : ∑ i ∈ Finset.range (k + 2),
            ↑((k + 1).choose i) * iteratedDeriv i q 0 * iteratedDeriv (k + 1 - i) f 0 =
          2 * α * x * iteratedDeriv (k + 1) f 0 -
            2 * α * ((k + 1 : ℕ) : ℝ) * iteratedDeriv k f 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.add_sub_cancel_right]
        have hzero : ∑ i ∈ Finset.range k,
            ↑((k + 1).choose (i + 2)) * iteratedDeriv (i + 2) q 0 *
              iteratedDeriv (k + 1 - (i + 2)) f 0 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hq2 i, mul_zero, zero_mul]
        rw [hzero, zero_add, hq0, hq1, Nat.choose_one_right]; ring
      have hlhs : ∑ i ∈ Finset.range (k + 2),
            ↑((k + 1).choose i) * iteratedDeriv i p 0 *
              iteratedDeriv (k + 1 - i) (deriv f) 0 =
          iteratedDeriv (k + 2) f 0 -
            2 * ((k + 1 : ℕ) : ℝ) * x * iteratedDeriv (k + 1) f 0 +
            ((k + 1 : ℕ) : ℝ) * (k : ℝ) * iteratedDeriv k f 0 := by
        rcases k with _ | m
        · rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_one_right, Nat.sub_self,
            ← iteratedDeriv_succ']
          dsimp only [p]
          rw [hp0, hp1]
          push_cast; ring
        · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
          have hzero : ∑ i ∈ Finset.range m,
              ↑((m + 2).choose (i + 3)) * iteratedDeriv (i + 3) p 0 *
                iteratedDeriv (m + 2 - (i + 3)) (deriv f) 0 = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hp3 i, mul_zero, zero_mul]
          rw [hzero, zero_add]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            Nat.add_sub_cancel_right, show m + 2 - 2 = m by omega, ← iteratedDeriv_succ']
          dsimp only [p]
          rw [hp0, hp1, hp2, show ((m + 2).choose 1 : ℝ) = ((m + 2 : ℕ) : ℝ) by
            rw [Nat.choose_one_right]]
          have hch2 : ((m + 2).choose 2 : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
            have h := Nat.choose_two_right (m + 2)
            rw [show m + 2 - 1 = m + 1 by omega] at h
            have hdiv : 2 ∣ (m + 2) * (m + 1) := by
              rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
              · exact ⟨(r + 1) * (r + r + 1), by ring⟩
              · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
            have hc : (2 * ((m + 2).choose 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by rw [h, Nat.mul_div_cancel' hdiv] :
                2 * ((m + 2).choose 2) = (m + 2) * (m + 1))
            linarith
          rw [hch2]; push_cast; ring
      rw [hlhs, hrhs] at hdiff
      have ih1 : iteratedDeriv (k + 1) f 0 =
          ((k + 1).factorial : ℝ) * (Polynomial.gegenbauerPoly ℝ α (k + 1)).eval x := by
        rw [mul_comm]
        exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp
          (ih (k + 1) (by omega))
      have ih0 : iteratedDeriv k f 0 =
          (k.factorial : ℝ) * (Polynomial.gegenbauerPoly ℝ α k).eval x := by
        rw [mul_comm]
        exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp (ih k (by omega))
      have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ α k x
      have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac2 : ((k + 2).factorial : ℝ) =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, hfac1]; ring
      have hden : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [ih1, ih0, hfac1] at hdiff
      push_cast at hdiff hfac2
      rw [div_eq_iff hden, hfac2]
      linear_combination hdiff + ((k : ℝ) + 1) * (k.factorial : ℝ) * hrec

private lemma gegenbauerPoly_shift_formula (lam : ℝ) (n : ℕ) :
    ((n : ℝ) + lam) • Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        if n < 2 then 0 else Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 2)) := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub]
  let p : ℝ → ℝ := fun t ↦ 1 - 2 * t * x + t ^ 2
  let f₀ : ℝ → ℝ := fun t ↦ (p t) ^ (-lam)
  let f₁ : ℝ → ℝ := fun t ↦ (p t) ^ (-(lam + 1))
  have hp_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < p t :=
    (show ContinuousAt p 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num [p]))
  have hid_ev : (fun t ↦ lam * (1 - t ^ 2) * f₁ t) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ lam * f₀ t + t * deriv f₀ t := by
    filter_upwards [hp_pos_ev] with t ht
    rw [(hasDerivAt_quad_rpow lam x t ht).deriv]
    have hp1 : p t * f₁ t = f₀ t := by
      dsimp only [f₀, f₁]
      conv_lhs => lhs; rw [← Real.rpow_one (p t)]
      rw [← Real.rpow_add ht, show (1 : ℝ) + -(lam + 1) = -lam by ring]
    have hp2 : (p t) ^ (-lam - 1) = f₁ t := by dsimp only [f₁]; congr 1; ring
    rw [hp2, ← hp1]
    have halg : 1 - t ^ 2 = p t + 2 * t * (x - t) := by dsimp only [p]; ring
    rw [halg]; ring
  have hdiff := Filter.EventuallyEq.iteratedDeriv_eq n hid_ev
  have hL : iteratedDeriv n (fun t ↦ lam * (1 - t ^ 2) * f₁ t) 0 =
      lam * (iteratedDeriv n f₁ 0 -
        if n < 2 then 0 else ((n : ℝ) * ((n : ℝ) - 1) * iteratedDeriv (n - 2) f₁ 0)) := by
    have hfn : (fun t : ℝ ↦ lam * (1 - t ^ 2) * f₁ t) =
        fun t ↦ lam * f₁ t - lam * (t ^ 2 * f₁ t) := by ext t; ring
    have hcd_f1 : ContDiffAt ℝ (↑n) f₁ 0 := contDiffAt_quad_rpow (lam + 1) x n
    have hcd_sq : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ t ^ 2) 0 := by fun_prop
    rw [hfn, iteratedDeriv_fun_sub (contDiffAt_const.mul hcd_f1)
        (contDiffAt_const.mul (hcd_sq.mul hcd_f1)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have hmul : iteratedDeriv n (fun t ↦ t ^ 2 * f₁ t) 0 =
        if n < 2 then 0 else (n : ℝ) * ((n : ℝ) - 1) * iteratedDeriv (n - 2) f₁ 0 := by
      change iteratedDeriv n ((fun t : ℝ ↦ t ^ 2) * f₁) 0 = _
      rw [iteratedDeriv_mul hcd_sq hcd_f1]
      rcases lt_or_ge n 2 with hn2 | hn2
      · simp only [hn2, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hin : i < 2 := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
        rw [iteratedDeriv_fun_pow_zero, ite_eq_right (by omega), Nat.cast_zero, mul_zero,
          zero_mul]
      · simp only [show ¬ (n < 2) by omega, ↓reduceIte]
        rw [Finset.sum_eq_single 2]
        · rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
          have hch : (n.choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            have h := Nat.choose_two_right n
            have hdiv : 2 ∣ n * (n - 1) := by
              rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
              · exact ⟨r * (r + r - 1), by ring⟩
              · refine ⟨(2 * r + 1) * r, ?_⟩
                rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring
            have hcast : ((n * (n - 1) : ℕ) : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) := by
              exact_mod_cast (by rw [h, Nat.mul_div_cancel' hdiv] :
                n * (n - 1) = 2 * n.choose 2)
            rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
            push_cast at hcast ⊢; norm_num; linarith
          rw [hch]
        · intro i _ hi2
          rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi2, Nat.cast_zero, mul_zero, zero_mul]
        · intro h2; exfalso; exact h2 (Finset.mem_range.mpr (by omega))
    rw [hmul, ← mul_sub]
  have hR : iteratedDeriv n (fun t ↦ lam * f₀ t + t * deriv f₀ t) 0 =
      lam * iteratedDeriv n f₀ 0 + (n : ℝ) * iteratedDeriv n f₀ 0 := by
    have hcd0 : ContDiffAt ℝ (↑n) f₀ 0 := contDiffAt_quad_rpow lam x n
    have hcd0' : ContDiffAt ℝ (↑n) (deriv f₀) 0 :=
      contDiffAt_deriv_of_contDiffAt (contDiffAt_quad_rpow lam x (n + 1))
    have hid : ContDiffAt ℝ (↑n) (fun t : ℝ ↦ t) 0 := by fun_prop
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul hcd0) (hid.mul hcd0'),
      iteratedDeriv_const_mul_field]
    congr 1
    change iteratedDeriv n ((fun t : ℝ ↦ t) * deriv f₀) 0 = _
    rw [iteratedDeriv_mul hid hcd0']
    rcases n with _ | m
    · simp
    · rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_fun_id_zero, ← iteratedDeriv_succ']
      · intro i _ hi1; rw [iteratedDeriv_fun_id_zero, ite_eq_right hi1, mul_zero, zero_mul]
      · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
  rw [hL, hR] at hdiff
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf₀_ev := (div_eq_iff hfn).mp (gegenbauer_generating_fn_iteratedDeriv lam x n)
  have hf₁_ev := (div_eq_iff hfn).mp (gegenbauer_generating_fn_iteratedDeriv (lam + 1) x n)
  rw [hf₀_ev, hf₁_ev] at hdiff
  rcases lt_or_ge n 2 with hn2 | hn2
  · simp only [hn2, ↓reduceIte, Polynomial.eval_zero, sub_zero] at hdiff ⊢
    apply mul_right_cancel₀ hfn; linear_combination -hdiff
  · simp only [show ¬ (n < 2) by omega, ↓reduceIte] at hdiff ⊢
    have hfm2 := (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2)))).mp
      (gegenbauer_generating_fn_iteratedDeriv (lam + 1) x (n - 2))
    have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
      have hn_eq : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub hn2]; norm_num
      conv_lhs => rw [show n = (n - 2) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul]
      push_cast
      rw [hn_eq]; ring
    rw [hfm2] at hdiff
    apply mul_right_cancel₀ hfn
    rw [hfac_n] at hdiff ⊢
    linear_combination -hdiff

private lemma exists_gegenbauerPoly_shift_expansion (lam : ℝ) (hlam : 0 < lam) (s j : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k : ℕ, k + 2 * s < j → c k = 0) ∧
      Polynomial.gegenbauerPoly ℝ lam j =
        ∑ k ∈ Finset.range (j + 1),
          Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ (lam + (s : ℝ)) k := by
  induction s with
  | zero =>
    refine ⟨fun k ↦ if k = j then 1 else 0, fun k hk ↦ ite_eq_right (by omega), ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hj; exfalso; exact hj (Finset.mem_range.mpr (by omega))
  | succ s ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    let α := lam + (s : ℝ)
    let w : ℕ → ℝ := fun k ↦ c k * α / ((k : ℝ) + α)
    let d : ℕ → ℝ := fun k ↦ w k - if k + 2 ≤ j then w (k + 2) else 0
    refine ⟨d, fun k hk ↦ ?_, ?_⟩
    · have h1 : c k = 0 := hc0 k (by omega)
      have h2 : ¬ (k + 2 ≤ j) ∨ c (k + 2) = 0 := by
        by_cases hkj : k + 2 ≤ j
        · exact Or.inr (hc0 (k + 2) (by omega))
        · exact Or.inl hkj
      dsimp only [d, w]
      rcases h2 with hkj | hc2
      · simp [h1, hkj]
      · simp [h1, hc2]
    · rw [hc]
      have hshift : ∀ k ∈ Finset.range (j + 1),
          Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ α k =
            Polynomial.C (w k) * Polynomial.gegenbauerPoly ℝ (α + 1) k -
            if k < 2 then 0 else
              Polynomial.C (w k) * Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2) := by
        intro k _
        have hpos : (k : ℝ) + α ≠ 0 := by dsimp [α]; positivity
        have hsf := gegenbauerPoly_shift_formula α k
        rw [Polynomial.smul_eq_C_mul] at hsf
        have hinv : Polynomial.gegenbauerPoly ℝ α k =
            Polynomial.C (α / ((k : ℝ) + α)) *
              (Polynomial.gegenbauerPoly ℝ (α + 1) k -
                if k < 2 then 0 else Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2)) := by
          apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hpos)
          rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hpos, hsf]
        rw [hinv, show Polynomial.C (c k) * (Polynomial.C (α / ((k : ℝ) + α)) *
            (Polynomial.gegenbauerPoly ℝ (α + 1) k -
              if k < 2 then 0 else Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2))) =
            Polynomial.C (w k) * (Polynomial.gegenbauerPoly ℝ (α + 1) k -
              if k < 2 then 0 else Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2)) by
          dsimp only [w]; rw [← mul_assoc, ← map_mul]; congr 2; ring]
        rcases lt_or_ge k 2 with hk2 | hk2 <;> simp [hk2, mul_sub]
      rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib]
      have hsub :
          ∑ k ∈ Finset.range (j + 1),
            (if k < 2 then (0 : Polynomial ℝ) else
              Polynomial.C (w k) * Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2)) =
          ∑ k ∈ Finset.range (j + 1),
            (if k + 2 ≤ j then
              Polynomial.C (w (k + 2)) * Polynomial.gegenbauerPoly ℝ (α + 1) k else 0) := by
        have hL :
            ∑ k ∈ Finset.range (j + 1),
              (if k < 2 then (0 : Polynomial ℝ) else
                Polynomial.C (w k) * Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2)) =
            ∑ k ∈ (Finset.range (j + 1)).filter (fun k ↦ 2 ≤ k),
              Polynomial.C (w k) * Polynomial.gegenbauerPoly ℝ (α + 1) (k - 2) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp_all <;> omega
        have hR :
            ∑ k ∈ Finset.range (j + 1),
              (if k + 2 ≤ j then
                Polynomial.C (w (k + 2)) * Polynomial.gegenbauerPoly ℝ (α + 1) k else 0) =
            ∑ k ∈ (Finset.range (j + 1)).filter (fun k ↦ k + 2 ≤ j),
              Polynomial.C (w (k + 2)) * Polynomial.gegenbauerPoly ℝ (α + 1) k := by
          rw [Finset.sum_filter]
        rw [hL, hR]
        refine Finset.sum_nbij' (fun k ↦ k - 2) (fun k ↦ k + 2) ?_ ?_ ?_ ?_ ?_ <;>
          intro k hk <;> simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        · omega
        · omega
        · omega
        · omega
        · rw [show k - 2 + 2 = k by omega]
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show lam + ((s + 1 : ℕ) : ℝ) = α + 1 by dsimp [α]; push_cast; ring]
      dsimp only [d]; split_ifs <;> simp [map_sub, sub_mul]

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma gegenbauerPoly_linearIndependent (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (c : ℕ → ℝ)
    (hsum : ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k = 0) :
    ∀ k ≤ N, c k = 0 := by
  have hdesc : ∀ d : ℕ, ∀ m ≤ N, N - d ≤ m → c m = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm hge
      have hmN : m = N := by omega
      rw [hmN]
      have hcoef := congrArg (fun P : Polynomial ℝ ↦ P.coeff N) hsum
      rw [Polynomial.coeff_zero, poly_coeff_sum, Finset.sum_range_succ] at hcoef
      have hlow : ∑ i ∈ Finset.range N,
          (Polynomial.C (c i) * Polynomial.gegenbauerPoly ℝ lam i).coeff N = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_gegenbauerPoly hlam i).symm ▸ hiN), mul_zero]
      rw [hlow, zero_add, Polynomial.coeff_C_mul] at hcoef
      have htop : (Polynomial.gegenbauerPoly ℝ lam N).coeff N ≠ 0 := by
        have hlc : (Polynomial.gegenbauerPoly ℝ lam N).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr fun hz ↦
            (Polynomial.eval_one_gegenbauerPoly_pos hlam N).ne' (by rw [hz, Polynomial.eval_zero])
        rwa [Polynomial.leadingCoeff, Polynomial.natDegree_gegenbauerPoly hlam N] at hlc
      exact (mul_eq_zero.mp hcoef).resolve_right htop
    | succ d ih =>
      intro m hm hge
      by_cases hm_gt : N - d ≤ m
      · exact ih m hm hm_gt
      · have hm_eq : m = N - (d + 1) := by omega
        have hsub : ∑ i ∈ Finset.range (N + 1),
              Polynomial.C (c i) * Polynomial.gegenbauerPoly ℝ lam i =
            ∑ i ∈ Finset.range (m + 1),
              Polynomial.C (c i) * Polynomial.gegenbauerPoly ℝ lam i := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi_not ↦ ?_).symm
          rw [Finset.mem_range] at hi hi_not
          have hci : c i = 0 := ih i (by omega) (by omega)
          simp [hci]
        have hcoef := congrArg (fun P : Polynomial ℝ ↦ P.coeff m) (hsub.symm.trans hsum)
        rw [Polynomial.coeff_zero, poly_coeff_sum, Finset.sum_range_succ] at hcoef
        have hlow : ∑ i ∈ Finset.range m,
            (Polynomial.C (c i) * Polynomial.gegenbauerPoly ℝ lam i).coeff m = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : i < m := Finset.mem_range.mp hi
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_gegenbauerPoly hlam i).symm ▸ him), mul_zero]
        rw [hlow, zero_add, Polynomial.coeff_C_mul] at hcoef
        have htop : (Polynomial.gegenbauerPoly ℝ lam m).coeff m ≠ 0 := by
          have hlc : (Polynomial.gegenbauerPoly ℝ lam m).leadingCoeff ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr fun hz ↦
              (Polynomial.eval_one_gegenbauerPoly_pos hlam m).ne' (by rw [hz, Polynomial.eval_zero])
          rwa [Polynomial.leadingCoeff, Polynomial.natDegree_gegenbauerPoly hlam m] at hlc
        exact (mul_eq_zero.mp hcoef).resolve_right htop
  intro k hk
  exact hdesc N k hk (by omega)

private lemma radialGegenbauerTerm_inv_pow_scale (m d k j : ℕ) (r' : ℝ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerTerm (fun y : ℝ ↦ (y ^ m)⁻¹) d k j r' r =
      r' ^ j * (r ^ m)⁻¹ * r ^ (-(j : ℤ)) *
        radialGegenbauerTerm (fun y : ℝ ↦ (y ^ m)⁻¹) d k j 1 1 := by
  let K : ℝ → ℝ := fun y ↦ (y ^ m)⁻¹
  rcases eq_or_ne j 0 with rfl | hj
  · by_cases hk : k = 0 <;> simp [hk]
  · have hK_cd : ContDiffOn ℝ (↑⊤) K (Set.Ioi 0) :=
      (contDiffOn_id.pow m).inv fun y hy ↦ pow_ne_zero m (Set.mem_Ioi.mp hy).ne'
    have hscale : ∀ n : ℕ, r ^ n * iteratedDeriv n K r = (r ^ m)⁻¹ * iteratedDeriv n K 1 := by
      intro n
      have hmaps : Set.MapsTo (fun u : ℝ ↦ r * u) (Set.Ioi 0) (Set.Ioi 0) :=
        fun u hu ↦ mul_pos hr (Set.mem_Ioi.mp hu)
      have h1 := iteratedDerivWithin_comp_const_smul (n := n) (Set.mem_Ioi.mpr one_pos)
        (uniqueDiffOn_Ioi 0) (hK_cd.of_le le_top) r hmaps
      have hcongr : Set.EqOn (fun u : ℝ ↦ K (r * u)) (fun u : ℝ ↦ (r ^ m)⁻¹ * K u)
          (Set.Ioi 0) := by
        intro u _
        dsimp only [K]
        rw [mul_pow, mul_inv]
      have h2 := iteratedDerivWithin_congr (n := n) hcongr (Set.mem_Ioi.mpr one_pos)
      rw [iteratedDerivWithin_const_mul (Set.mem_Ioi.mpr one_pos) (uniqueDiffOn_Ioi 0)
        (r ^ m)⁻¹ ((hK_cd.of_le le_top).contDiffWithinAt (Set.mem_Ioi.mpr one_pos))] at h2
      have hk1 : ContDiffAt ℝ (↑n) K 1 :=
        (hK_cd.of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds one_pos)
      have hkr : ContDiffAt ℝ (↑n) K r :=
        (hK_cd.of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds hr)
      rw [h2, smul_eq_mul, mul_one,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0) hk1 one_pos,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0) hkr hr] at h1
      exact h1.symm
    rw [radialGegenbauerTerm_def, radialGegenbauerTerm_def]
    simp only [hj, ↓reduceIte, one_pow, one_zpow, mul_one, one_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn_eq : iteratedDeriv n K r * r ^ ((n : ℤ) - (j : ℤ)) =
        (r ^ m)⁻¹ * r ^ (-(j : ℤ)) * iteratedDeriv n K 1 := by
      have hpow : r ^ ((n : ℤ) - (j : ℤ)) = r ^ (-(j : ℤ)) * r ^ n := by
        rw [← zpow_natCast r n, ← zpow_add₀ hr.ne', add_comm]; rfl
      calc iteratedDeriv n K r * r ^ ((n : ℤ) - (j : ℤ))
          = iteratedDeriv n K r * (r ^ (-(j : ℤ)) * r ^ n) := by rw [hpow]
        _ = r ^ (-(j : ℤ)) * (r ^ n * iteratedDeriv n K r) := by ring
        _ = r ^ (-(j : ℤ)) * ((r ^ m)⁻¹ * iteratedDeriv n K 1) := by rw [hscale n]
        _ = (r ^ m)⁻¹ * r ^ (-(j : ℤ)) * iteratedDeriv n K 1 := by ring
    rw [hn_eq]; ring

private lemma gegenbauer_inv_pow_matching {m : ℕ} (hm : 1 ≤ m) (s j : ℕ) (hj : 1 ≤ j) (x : ℝ) :
    (Polynomial.gegenbauerPoly ℝ ((m : ℝ) / 2) j).eval x =
      ∑ k ∈ Finset.range (j + 1),
        radialGegenbauerTerm (fun y : ℝ ↦ (y ^ m)⁻¹) (2 * s + m + 2) k j 1 1 *
          (Polynomial.gegenbauerPoly ℝ (alphaOfDim (2 * s + m + 2)) k).eval x := by
  let K : ℝ → ℝ := fun y ↦ (y ^ m)⁻¹
  let d : ℕ := 2 * s + m + 2
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hK_cd : ContDiffOn ℝ (↑j) K {y | y ≠ 0} :=
    (contDiffOn_id.pow m).inv fun y hy ↦ pow_ne_zero m hy
  have hg_ev : (fun ε : ℝ ↦ K (1 * Real.sqrt (1 + ε))) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ (1 + ε) ^ (-((m : ℝ) / 2)) := by
    have hpos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + ε :=
      (show ContinuousAt (fun ε : ℝ ↦ 1 + ε) 0 by fun_prop).eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < (fun ε : ℝ ↦ 1 + ε) 0))
    filter_upwards [hpos] with ε hε
    dsimp only [K]
    rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + ε) ^ (1 / 2 : ℝ)) m,
      ← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]
    congr 1; ring
  let g : ℝ → ℝ := fun ε ↦ K (1 * Real.sqrt (1 + ε))
  have hg_cd : ∀ n : ℕ, ContDiffAt ℝ (↑n) g 0 := fun n ↦ by
    have h1 : ContDiffAt ℝ (↑n) (fun ε : ℝ ↦ (1 + ε) ^ (-((m : ℝ) / 2))) 0 :=
      (Real.contDiffAt_rpow_const (p := -((m : ℝ) / 2))
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).comp (n := (n : WithTop ℕ∞)) 0 (by fun_prop)
    exact h1.congr_of_eventuallyEq hg_ev
  let ψ : ℝ → ℝ := fun t ↦ epsOfAngle t 1 x
  have hψ_eq : ψ = fun t : ℝ ↦ (t / 1) * (t / 1 - 2 * x) := by
    ext t; dsimp only [ψ]; rw [epsOfAngle_def]
  let ϕ : ℝ → ℝ := fun ε ↦
    g ε - ∑ n ∈ Finset.range (j + 1), ε ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0
  have hψ_cd : ∀ n : ℕ, ContDiffAt ℝ (↑n) ψ 0 := fun n ↦ by rw [hψ_eq]; fun_prop
  have hϕ_cd : ∀ n : ℕ, ContDiffAt ℝ (↑n) ϕ 0 := fun n ↦ by
    refine (hg_cd n).sub ?_
    exact ContDiffAt.sum fun i _ ↦ (((contDiffAt_id.pow i).div_const _).mul contDiffAt_const)
  have hϕ_zero : ∀ k ≤ j, iteratedDeriv k ϕ 0 = 0 := by
    intro k hk
    have hcd_sum : ContDiffAt ℝ (↑k)
        (fun ε ↦ ∑ n ∈ Finset.range (j + 1), ε ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0)
        0 := ContDiffAt.sum fun i _ ↦ (((contDiffAt_id.pow i).div_const _).mul contDiffAt_const)
    dsimp only [ϕ]
    rw [iteratedDeriv_fun_sub (hg_cd k) hcd_sum,
      iteratedDeriv_finset_sum (Finset.range (j + 1))
        (fun i ε ↦ ε ^ i / (i.factorial : ℝ) * iteratedDeriv i g 0) k 0
        (fun i _ ↦ by fun_prop)]
    have hsum_k : ∑ n ∈ Finset.range (j + 1),
          iteratedDeriv k (fun ε : ℝ ↦ ε ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0) 0 =
        iteratedDeriv k g 0 := by
      have hdiv_rw : ∀ n : ℕ,
          (fun ε : ℝ ↦ ε ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0) =
            fun ε : ℝ ↦ ε ^ n * ((n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0) :=
        fun n ↦ by ext ε; ring
      rw [Finset.sum_eq_single k]
      · rw [hdiv_rw, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl,
          ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
      · intro n _ hnk
        rw [hdiv_rw, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero,
          ite_eq_right hnk.symm, Nat.cast_zero, zero_mul]
      · intro hk_not; exfalso; exact hk_not (Finset.mem_range.mpr (by omega))
    rw [hsum_k, sub_self]
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [epsOfAngle_def]; ring
  have hcomp0 := iteratedDeriv_comp_eq_zero_of_le j ϕ ψ hϕ_cd hψ_cd hψ0 hϕ_zero j le_rfl
  have hcomp_ev : (ϕ ∘ ψ) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (1 - 2 * t * x + t ^ 2) ^ (-((m : ℝ) / 2)) -
        ∑ n ∈ Finset.range (j + 1),
          (epsOfAngle t 1 x) ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0 := by
    have htend : Filter.Tendsto ψ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [hψ0] using (hψ_cd 0).continuousAt.tendsto
    filter_upwards [htend.eventually hg_ev] with t ht
    dsimp only [Function.comp_apply, ϕ, g]
    rw [ht, show 1 + ψ t = 1 - 2 * t * x + t ^ 2 by
      dsimp only [ψ]; rw [epsOfAngle_def]; ring]
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hcomp_ev] at hcomp0
  have hcd_lhs : ContDiffAt ℝ (↑j)
      (fun t ↦ ∑ n ∈ Finset.range (j + 1),
        (epsOfAngle t 1 x) ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0) 0 :=
    ContDiffAt.sum fun n _ ↦ (((hψ_cd j).pow n).div_const _).mul contDiffAt_const
  rw [iteratedDeriv_fun_sub (contDiffAt_quad_rpow ((m : ℝ) / 2) x j) hcd_lhs, sub_eq_zero]
    at hcomp0
  have hrear : (fun t : ℝ ↦ ∑ n ∈ Finset.range (j + 1),
        (epsOfAngle t 1 x) ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0) =
      fun t : ℝ ↦ K 1 + ∑ k ∈ Finset.range (2 * j + 1), gegenbauerEval d k x *
        ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
          if (j' - k) % 2 = 0 then
            t ^ j' * ∑ m' ∈ Finset.Icc 1 (min j' j),
              iteratedDeriv m' K 1 * (1 : ℝ) ^ ((m' : ℤ) - (j' : ℤ)) *
                ∑ n ∈ Finset.Icc (max ((j' + k) / 2) m') (min j' j),
                  cosChangeCoeff d k (2 * n - j') * (-2 : ℝ) ^ (2 * n - j') *
                    ((n.choose (2 * n - j') : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m'
          else 0 := by
    ext t
    exact taylor_partial_eq_gegenbauer_rearranged hd one_pos j hK_cd
  let cTerm : ℕ → ℕ → ℝ := fun k j' ↦
    if (j' - k) % 2 = 0 then
      ∑ m' ∈ Finset.Icc 1 (min j' j),
        iteratedDeriv m' K 1 * (1 : ℝ) ^ ((m' : ℤ) - (j' : ℤ)) *
          ∑ n ∈ Finset.Icc (max ((j' + k) / 2) m') (min j' j),
            cosChangeCoeff d k (2 * n - j') * (-2 : ℝ) ^ (2 * n - j') *
              ((n.choose (2 * n - j') : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m'
    else 0
  have hrhs_deriv : iteratedDeriv j (fun t : ℝ ↦ K 1 +
        ∑ k ∈ Finset.range (2 * j + 1), gegenbauerEval d k x *
          ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
            if (j' - k) % 2 = 0 then t ^ j' * cTerm k j' else 0) 0 =
      (j.factorial : ℝ) * ∑ k ∈ Finset.range (j + 1),
        radialGegenbauerTerm K d k j 1 1 *
          (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k).eval x := by
    have hcd_sum : ContDiffAt ℝ (↑j)
        (fun t : ℝ ↦ ∑ k ∈ Finset.range (2 * j + 1), gegenbauerEval d k x *
          ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
            if (j' - k) % 2 = 0 then t ^ j' * cTerm k j' else 0) 0 :=
      ContDiffAt.sum fun _ _ ↦
        contDiffAt_const.mul (ContDiffAt.sum fun _ _ ↦ by split_ifs <;> fun_prop)
    rw [iteratedDeriv_fun_add contDiffAt_const hcd_sum,
      iteratedDeriv_const, ite_eq_right (by omega), zero_add,
      iteratedDeriv_finset_sum _ _ j 0 (fun _ _ ↦
        contDiffAt_const.mul (ContDiffAt.sum fun _ _ ↦ by split_ifs <;> fun_prop))]
    have hterm : ∀ k ∈ Finset.range (2 * j + 1),
        iteratedDeriv j (fun t : ℝ ↦ gegenbauerEval d k x *
          ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
            if (j' - k) % 2 = 0 then t ^ j' * cTerm k j' else 0) 0 =
        (j.factorial : ℝ) *
          (if k ≤ j then radialGegenbauerTerm K d k j 1 1 * gegenbauerEval d k x else 0) := by
      intro k _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_finset_sum _ _ j 0
        (fun _ _ ↦ by split_ifs <;> fun_prop)]
      by_cases hkj : k ≤ j
      · simp only [hkj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · by_cases hev : (j - k) % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
            have hrad : radialGegenbauerTerm K d k j 1 1 = cTerm k j := by
              rw [radialGegenbauerTerm_def]
              simp only [show j ≠ 0 by omega, ↓reduceIte, one_pow, one_mul]
              dsimp only [cTerm]
              simp only [hev, ↓reduceIte, min_self]
              refine Finset.sum_congr rfl fun m' hm' ↦ ?_
              rw [Finset.mem_Icc] at hm'
              rw [tBarCoeff_def]
              simp only [hkj, hev, hm'.1, hm'.2, and_self, ↓reduceIte, one_zpow, mul_one]
            rw [hrad]; ring
          · simp only [hev, ↓reduceIte, iteratedDeriv_const, ite_self, mul_zero]
            rw [radialGegenbauerTerm_eq_pow_mul_rFactor,
              radialGegenbauerRFactor_of_odd_diff hkj hev 1, mul_zero, zero_mul, mul_zero]
        · intro j' _ hj'
          by_cases hev : (j' - k) % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
            rw [ite_eq_right hj'.symm, Nat.cast_zero, zero_mul]
          · simp [hev]
        · intro hj_not; exfalso; apply hj_not; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [hkj, ↓reduceIte, mul_zero]
        have hzero : ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
            iteratedDeriv j (fun t : ℝ ↦ if (j' - k) % 2 = 0 then t ^ j' * cTerm k j' else 0) 0 =
            0 := by
          refine Finset.sum_eq_zero fun j' hj' ↦ ?_
          have hj'_ge : k ≤ j' := by have := (Finset.mem_Icc.mp hj').1; omega
          by_cases hev : (j' - k) % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
            rw [ite_eq_right (by omega), Nat.cast_zero, zero_mul]
          · simp [hev]
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
    have hsplit_sum :
        ∑ k ∈ Finset.range (2 * j + 1), (j.factorial : ℝ) *
          (if k ≤ j then radialGegenbauerTerm K d k j 1 1 * gegenbauerEval d k x else 0) =
        ∑ k ∈ Finset.range (j + 1), (j.factorial : ℝ) *
          (radialGegenbauerTerm K d k j 1 1 * gegenbauerEval d k x) := by
      have h1 : ∑ k ∈ Finset.range (2 * j + 1), (j.factorial : ℝ) *
            (if k ≤ j then radialGegenbauerTerm K d k j 1 1 * gegenbauerEval d k x else 0) =
          ∑ k ∈ Finset.range (j + 1), (j.factorial : ℝ) *
            (if k ≤ j then radialGegenbauerTerm K d k j 1 1 * gegenbauerEval d k x else 0) := by
        refine (Finset.sum_subset (Finset.range_mono (show j + 1 ≤ 2 * j + 1 by omega))
          fun k _ hk_not ↦ ?_).symm
        rw [Finset.mem_range] at hk_not
        simp [show ¬ (k ≤ j) by omega]
      rw [h1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hkj]
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gegenbauerEval_def]
  have hrear' : iteratedDeriv j (fun t : ℝ ↦ ∑ n ∈ Finset.range (j + 1),
        (epsOfAngle t 1 x) ^ n / (n.factorial : ℝ) * iteratedDeriv n g 0) 0 =
      iteratedDeriv j (fun t : ℝ ↦ K 1 + ∑ k ∈ Finset.range (2 * j + 1), gegenbauerEval d k x *
        ∑ j' ∈ Finset.Icc (max 1 k) (2 * j),
          if (j' - k) % 2 = 0 then t ^ j' * cTerm k j' else 0) 0 := by
    rw [hrear]
    congr 1; ext t; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp only [cTerm]
    split_ifs <;> rfl
  rw [hrear', hrhs_deriv] at hcomp0
  dsimp only [K] at hcomp0
  have hgen := gegenbauer_generating_fn_iteratedDeriv ((m : ℝ) / 2) x j
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hcomp0, mul_div_cancel_left₀ _ hjf] at hgen
  exact hgen.symm

/-- Vanishing of `radialGegenbauerTerm (fun y ↦ (y ^ m)⁻¹) (2 * s + m + 2) k j r' r` whenever
`k + 2 * s < j` (`1 ≤ m`, `0 < r`). -/
theorem radialGegenbauerTerm_inv_pow_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) (s k j : ℕ)
    (hk : k + 2 * s < j) (r' : ℝ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerTerm (fun y : ℝ ↦ (y ^ m)⁻¹) (2 * s + m + 2) k j r' r = 0 := by
  have hj : 1 ≤ j := by omega
  let d : ℕ := 2 * s + m + 2
  have hlam : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hα : alphaOfDim d = (m : ℝ) / 2 + (s : ℝ) := by
    rw [alphaOfDim_def]
    dsimp only [d]
    push_cast
    ring
  obtain ⟨c, hc0, hc⟩ := exists_gegenbauerPoly_shift_expansion ((m : ℝ) / 2) hlam s j
  have hpoly : ∑ k' ∈ Finset.range (j + 1),
      Polynomial.C (c k' - radialGegenbauerTerm (fun y : ℝ ↦ (y ^ m)⁻¹) d k' j 1 1) *
        Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k' = 0 := by
    refine Polynomial.funext fun x ↦ ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    have hL := congrArg (Polynomial.eval x) hc
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, ← hα] at hL
    rw [← hL]
    exact gegenbauer_inv_pow_matching hm s j hj x
  have hlin := gegenbauerPoly_linearIndependent (alphaOfDim d)
    (alphaOfDim_pos (by dsimp [d]; omega)) j _ hpoly
  have hcoeff := sub_eq_zero.mp (hlin k (by omega))
  rw [hc0 k hk] at hcoeff
  rw [radialGegenbauerTerm_inv_pow_scale m d k j r' hr, ← hcoeff, mul_zero]

/-- Exact diagonal collapse of `radialGegenbauerTerm (fun y ↦ (y ^ (d - 2))⁻¹) d k j r' r`
for `d ≥ 3` and `0 < r`: only `j = k` survives, giving `r' ^ k / r ^ (k + d - 2)`. -/
theorem radialGegenbauerTerm_inv_pow_dim {d : ℕ} (hd : 3 ≤ d) (k j : ℕ) (r' : ℝ)
    {r : ℝ} (hr : 0 < r) :
    radialGegenbauerTerm (fun y : ℝ ↦ (y ^ (d - 2))⁻¹) d k j r' r =
      if j = k then r' ^ k / r ^ (k + d - 2) else 0 := by
  have hdeq : d = 2 * 0 + (d - 2) + 2 := by omega
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have h := radialGegenbauerTerm_inv_pow_eq_zero_of_lt (by omega : 1 ≤ d - 2) 0 k j
      (by omega) r' hr
    rw [← hdeq] at h
    simp [h, show j ≠ k by omega]
  · simp only [↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.zero_add, pow_zero, one_div, radialGegenbauerTerm_zero, ↓reduceIte]
    · have hmatch : ∑ k' ∈ Finset.range (k + 1),
          Polynomial.C ((if k' = k then 1 else 0) -
            radialGegenbauerTerm (fun y : ℝ ↦ (y ^ (d - 2))⁻¹) d k' k 1 1) *
            Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k' = 0 := by
        refine Polynomial.funext fun x ↦ ?_
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_zero, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        have h1 : ∑ k' ∈ Finset.range (k + 1),
            (if k' = k then (1 : ℝ) else 0) *
              (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x =
            (Polynomial.gegenbauerPoly ℝ (((d - 2 : ℕ) : ℝ) / 2) k).eval x := by
          rw [Finset.sum_eq_single k]
          · rw [ite_eq_left rfl, one_mul, alphaOfDim_def, Nat.cast_sub (by omega : 2 ≤ d)]
            push_cast
            rfl
          · intro k' _ hk'; simp [hk']
          · intro hk_not; exfalso; exact hk_not (Finset.mem_range.mpr (by omega))
        rw [h1]
        have gm := gegenbauer_inv_pow_matching (m := d - 2) (by omega) 0 k (by omega) x
        rwa [← hdeq] at gm
      have hlin := gegenbauerPoly_linearIndependent (alphaOfDim d) (alphaOfDim_pos hd) k _ hmatch
      have hkk : radialGegenbauerTerm (fun y : ℝ ↦ (y ^ (d - 2))⁻¹) d k k 1 1 = 1 :=
        (sub_eq_zero.mp (hlin k le_rfl)).symm.trans (ite_eq_left rfl)
      rw [radialGegenbauerTerm_inv_pow_scale (d - 2) d k k r' hr, hkk, mul_one,
        zpow_neg, zpow_natCast, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add,
        show d - 2 + k = k + d - 2 by omega]
  · rw [radialGegenbauerTerm_of_gt hjk r' r, ite_eq_right (by omega)]

/-- Exact collapse of `radialGegenbauerPartial` for `K(r) = (r ^ (d - 2))⁻¹` (`3 ≤ d`, `0 < r`). -/
theorem radialGegenbauerPartial_inv_pow_dim {d : ℕ} (hd : 3 ≤ d) (p k : ℕ) (r' : ℝ)
    {r : ℝ} (hr : 0 < r) :
    radialGegenbauerPartial (fun y : ℝ ↦ (y ^ (d - 2))⁻¹) d p k r' r =
      if k ≤ p then r' ^ k / r ^ (k + d - 2) else 0 := by
  by_cases hkp : k ≤ p
  · simp only [hkp, ↓reduceIte, radialGegenbauerPartial_def]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      rw [radialGegenbauerTerm_inv_pow_dim hd k j r' hr, ite_eq_right hj])
      (fun hk_not ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkp⟩) hk_not),
      radialGegenbauerTerm_inv_pow_dim hd k k r' hr, ite_eq_left rfl]
  · simp only [hkp, ↓reduceIte]
    exact radialGegenbauerPartial_of_lt _ d (by omega) r' r

/-- Rank-1 collapse for `K(r) = (r ^ (d - 2))⁻¹` in every dimension `d ≥ 3`. -/
theorem hasRadialRankAtMost_inv_pow_dim {d : ℕ} (hd : 3 ≤ d) (p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ (y ^ (d - 2))⁻¹) d p k 1 := by
  refine ⟨fun _ r ↦ if k ≤ p then (r ^ (k + d - 2))⁻¹ else 0, fun _ r' ↦ r' ^ k,
    fun r' r hr ↦ ?_⟩
  rw [radialGegenbauerPartial_inv_pow_dim hd p k r' hr, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-- General shifted inverse-power rank bound (`s + 1` in dimension `2 * s + m + 2`, `1 ≤ m`). -/
theorem hasRadialRankAtMost_inv_pow_shift {m : ℕ} (hm : 1 ≤ m) (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ (y ^ m)⁻¹) (2 * s + m + 2) p k (s + 1) := by
  let K : ℝ → ℝ := fun y ↦ (y ^ m)⁻¹
  let d : ℕ := 2 * s + m + 2
  by_cases hkp : k ≤ p
  · refine ⟨fun t r ↦ if k + 2 * t.1 ≤ p then radialGegenbauerRFactor K d k (k + 2 * t.1) r else 0,
      fun t r' ↦ if k + 2 * t.1 ≤ p then r' ^ (k + 2 * t.1) else 0, fun r' r hr ↦ ?_⟩
    rw [radialGegenbauerPartial_eq_sum_even K d hkp r' r]
    have hsplit_lhs :
        (∑ t : Fin ((p - k) / 2 + 1),
          r' ^ (k + 2 * t.1) * radialGegenbauerRFactor K d k (k + 2 * t.1) r) =
        ∑ t ∈ (Finset.univ : Finset (Fin ((p - k) / 2 + 1))).filter (fun t ↦ t.1 ≤ s),
          r' ^ (k + 2 * t.1) * radialGegenbauerRFactor K d k (k + 2 * t.1) r := by
      refine (Finset.sum_filter_of_ne fun t _ ht ↦ ?_).symm
      by_contra h0
      apply ht
      have hterm := radialGegenbauerTerm_inv_pow_eq_zero_of_lt hm s k (k + 2 * t.1)
        (by omega) r' hr
      dsimp only [K, d] at hterm ⊢
      rw [radialGegenbauerTerm_eq_pow_mul_rFactor] at hterm
      have hrf : radialGegenbauerRFactor (fun y : ℝ ↦ (y ^ m)⁻¹) (2 * s + m + 2)
          k (k + 2 * t.1) r = 0 := by
        by_contra hne
        have hr0 : r' ^ (k + 2 * t.1) = 0 := (mul_eq_zero.mp hterm).resolve_right hne
        exact absurd (by dsimp only [K, d]; rw [hr0, zero_mul]) ht
      rw [hrf, mul_zero]
    have hsplit_rhs :
        (∑ t : Fin (s + 1),
          (if k + 2 * t.1 ≤ p then radialGegenbauerRFactor K d k (k + 2 * t.1) r else 0) *
            (if k + 2 * t.1 ≤ p then r' ^ (k + 2 * t.1) else 0)) =
        ∑ t ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun t ↦ k + 2 * t.1 ≤ p),
          r' ^ (k + 2 * t.1) * radialGegenbauerRFactor K d k (k + 2 * t.1) r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_lhs, hsplit_rhs]
    refine Finset.sum_bij (fun t ht ↦ ⟨t.1, by
      have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
    · intro t ht
      have ht_le : k + 2 * t.1 ≤ p := by have := t.2; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht_le
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · rintro ⟨t, ht⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have ht_bd : t < (p - k) / 2 + 1 := by
        have h2t : 2 * t ≤ p - k := by omega
        exact Nat.lt_succ_of_le (by have := Nat.div_le_div_right (c := 2) h2t; omega)
      refine ⟨⟨t, ht_bd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show (⟨t, ht_bd⟩ : Fin ((p - k) / 2 + 1)).1 ≤ s by dsimp only; omega⟩, rfl⟩
    · intro _ _; rfl
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun r' r _ ↦ ?_⟩
    rw [radialGegenbauerPartial_of_lt K d (by omega) r' r]
    simp

end GegenbauerGeneratingAndInversePower

section ElectrostaticAndTableOne

/-- Exact 3D Coulomb radial Gegenbauer term: for `K(r) = r⁻¹`, `d = 3`, and `0 < r`,
`radialGegenbauerTerm (fun r ↦ r⁻¹) 3 k j r' r = if j = k then r' ^ k / r ^ (k + 1) else 0`. -/
theorem radialGegenbauerTerm_inv_three (k j : ℕ) (r' : ℝ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerTerm (fun y : ℝ ↦ y⁻¹) 3 k j r' r =
      if j = k then r' ^ k / r ^ (k + 1) else 0 := by
  have hK : (fun y : ℝ ↦ y⁻¹) = fun y ↦ (y ^ (3 - 2))⁻¹ := by ext y; simp
  rw [hK, show k + 1 = k + 3 - 2 by omega]
  exact radialGegenbauerTerm_inv_pow_dim (d := 3) (by omega) k j r' hr

/-- Exact 3D Coulomb radial Gegenbauer partial sum (for `k ≤ p`, `0 < r`):
`\overline{\mathcal{K}}_p^{(k)}(r', r) = r' ^ k / r ^ (k + 1)`. -/
theorem radialGegenbauerPartial_inv_three {p k : ℕ} (hkp : k ≤ p) (r' : ℝ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerPartial (fun y : ℝ ↦ y⁻¹) 3 p k r' r = r' ^ k / r ^ (k + 1) := by
  have hK : (fun y : ℝ ↦ y⁻¹) = fun y ↦ (y ^ (3 - 2))⁻¹ := by ext y; simp
  rw [hK, show k + 1 = k + 3 - 2 by omega]
  have h := radialGegenbauerPartial_inv_pow_dim (d := 3) (by omega) p k r' hr
  rwa [ite_eq_left hkp] at h

/-- Rank-1 collapse for 3D Coulomb potential `K(r) = r⁻¹` (`neurips_2021.tex` line 1238). -/
theorem hasRadialRankAtMost_inv_three (p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ y⁻¹) 3 p k 1 := by
  have hK : (fun y : ℝ ↦ y⁻¹) = fun y ↦ (y ^ (3 - 2))⁻¹ := by ext y; simp
  rw [hK]
  exact hasRadialRankAtMost_inv_pow_dim (d := 3) (by omega) p k

/-- Exact 3D spherical harmonic count `|\mathcal{H}_k| = 2k + 1`. -/
theorem harmonicDim_three (k : ℕ) : harmonicDim 3 k = 2 * k + 1 := by
  rcases k with _ | _ | e
  · simp
  · simp
  · rw [harmonicDim_add_two]
    have h1 : (e + 3 + 1).choose (e + 2) = (e + 4).choose 2 := by
      rw [show e + 3 + 1 = e + 4 by omega, ← Nat.choose_symm (by omega : e + 2 ≤ e + 4),
        show e + 4 - (e + 2) = 2 by omega]
    have h2 : (e + 3 - 1).choose e = (e + 2).choose 2 := by
      rw [show e + 3 - 1 = e + 2 by omega, ← Nat.choose_symm (by omega : e ≤ e + 2),
        show e + 2 - e = 2 by omega]
    have h3 : (e + 4).choose 2 = (e + 3) + (e + 2) + (e + 2).choose 2 := by
      rw [show e + 4 = (e + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        show e + 3 = (e + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [h1, h2, h3]
    omega

end ElectrostaticAndTableOne

end Papers.arxiv_2106_04487

