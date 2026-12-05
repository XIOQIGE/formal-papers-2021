module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.SubsetMag
public import Papers.arxiv_2102_05279.Variance

/-!
# Second-Moment Subset Bounds and Good-State Burn-In

This module completes Proposition `\thlabel{expectedmagbound}` in Section 3 and formalizes the
Section 4 burn-in bound (`\eqref{distance}`) to the good-configuration set `goodConfigs` from
Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime* (`arXiv:2102.05279`):

1. **Second-moment, variance, and absolute-moment bounds for `halfSubMag`**:
   $O(n)$ second-moment and variance bounds and $O(\sqrt{n})$ absolute-moment bounds, both for
   general decay bounds $g_n^t \le K / \sqrt{n}$ (`*_of_pow_le`) and at or after `cutoffTime`
   (`vecExpect_pow_glauberMatrix_halfSubMag_sq_le`, `vecVar_pow_glauberMatrix_halfSubMag_le`,
   `vecExpect_pow_glauberMatrix_abs_halfSubMag_le`).
2. **Burn-in to good configurations**: the linear burn-in time bound
   `pow_perronEigenvalue_le_sqrt_div_eight_of_le`, Chebyshev exit bound
   `sum_pow_glauberMatrix_compl_goodConfigs_le`, and total-variation decomposition
   `glauberMaxTvDist_add_le_goodConfigs_add_div`.

## Main declarations

- `vecExpect_pow_glauberMatrix_halfSubMag_sq_le_of_pow_le`
- `vecVar_pow_glauberMatrix_halfSubMag_le_of_pow_le`
- `vecExpect_pow_glauberMatrix_abs_halfSubMag_le_of_pow_le`
- `vecExpect_pow_glauberMatrix_halfSubMag_sq_le`
- `vecVar_pow_glauberMatrix_halfSubMag_le`
- `vecExpect_pow_glauberMatrix_abs_halfSubMag_le`
- `pow_perronEigenvalue_le_sqrt_div_eight_of_le`
- `sum_pow_glauberMatrix_compl_goodConfigs_le`
- `glauberMaxTvDist_add_le_goodConfigs_add_div`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{section3}`, `\thlabel{expectedmagbound}`:
  `vecExpect_pow_glauberMatrix_halfSubMag_sq_le`,
  `vecVar_pow_glauberMatrix_halfSubMag_le`,
  `vecExpect_pow_glauberMatrix_abs_halfSubMag_le`.
- Section `\label{section4}`, Equation `\eqref{distance}`:
  `sum_pow_glauberMatrix_compl_goodConfigs_le`,
  `glauberMaxTvDist_add_le_goodConfigs_add_div`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix ProbabilityTheory
open scoped BigOperators

section ExpectedMagMoments

/-- **$O(n)$ second-moment bound for `halfSubMag`** whenever `g_n^t ≤ K / √n`:
$$\mathbb{E}_\sigma[M_t(B)^2] \le \Bigl(\frac{1}{2} +
  \frac{2 m (\max_j a_j)^2}{(\min_j a_j)^2\,\upsilon} + 2 K^2\Bigr)\,n.$$ -/
theorem vecExpect_pow_glauberMatrix_halfSubMag_sq_le_of_pow_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ} {K : ℝ}
    (hg : perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t ≤
      K / Real.sqrt (totalVertices sizes : ℝ)) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2) ≤
      (1 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * K ^ 2) *
        (totalVertices sizes : ℝ) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hamin_pos : 0 < perronLeftMin hm (partProp sizes) := perronLeftMin_pos hm hp
  set μ_top := (glauberMatrix sizes β ^ t) (topConfig sizes)
  have hP := (isStochasticMatrix_glauberMatrix hn β).pow t
  have hμ_top : IsProbDist μ_top := ⟨hP.nonneg _, hP.row_sum _⟩
  have hvar_univ : vecVar μ_top (halfSubMag sizes i Finset.univ) ≤
      ((m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) := by
    have h1 : vecVar μ_top (halfSubMag sizes i Finset.univ) =
        ((totalVertices sizes : ℝ) / 2) ^ 2 * vecVar μ_top (fun τ ↦ blockMag sizes τ i) := by
      rw [← vecVar_const_mul μ_top ((totalVertices sizes : ℝ) / 2) (fun τ ↦ blockMag sizes τ i)]
      congr 1
      ext τ
      exact halfSubMag_univ_eq_mul_blockMag sizes i τ
    have h2 : vecVar μ_top (fun τ ↦ blockMag sizes τ i) ≤
        ∑ j : Fin m, vecVar μ_top (fun τ ↦ blockMag sizes τ j) :=
      Finset.single_le_sum
        (f := fun j : Fin m ↦ vecVar μ_top (fun τ ↦ blockMag sizes τ j))
        (fun j _ ↦ vecVar_nonneg (hP.nonneg _) _) (Finset.mem_univ i)
    have h3 := sum_vecVar_pow_glauberMatrix_blockMag_le hm hpos hβ hυ (topConfig sizes) t
    rw [h1]
    calc ((totalVertices sizes : ℝ) / 2) ^ 2 * vecVar μ_top (fun τ ↦ blockMag sizes τ i)
        ≤ ((totalVertices sizes : ℝ) / 2) ^ 2 *
            (4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
              (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
                (totalVertices sizes : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
      _ = ((m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
            (totalVertices sizes : ℝ) := by
          field_simp [hn_pos.ne', hamin_pos.ne', hυ.ne']
          ring
  have hmean_sq_univ : vecExpect μ_top (halfSubMag sizes i Finset.univ) ^ 2 ≤
      K ^ 2 * (totalVertices sizes : ℝ) := by
    have habs := abs_vecExpect_pow_glauberMatrix_halfSubMag_le hpos hβ i Finset.univ
      (topConfig sizes) t
    simp only [Finset.card_univ, Fintype.card_fin] at habs
    have hrhs_le : (sizes i : ℝ) *
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t /
          Real.sqrt (partProp sizes i) ≤
        K * Real.sqrt (totalVertices sizes : ℝ) := by
      rw [← totalVertices_mul_partProp hn i]
      have hsp_pos : 0 < Real.sqrt (partProp sizes i) := Real.sqrt_pos.mpr (hp i)
      have hsp_le1 : Real.sqrt (partProp sizes i) ≤ 1 :=
        Real.sqrt_le_one.mpr (partProp_le_one sizes i)
      have hsimp : (totalVertices sizes : ℝ) * partProp sizes i *
            perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t /
            Real.sqrt (partProp sizes i) =
          (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
            perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
        have hsq := Real.mul_self_sqrt (hp i).le
        calc (totalVertices sizes : ℝ) * partProp sizes i *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t /
                Real.sqrt (partProp sizes i)
            = (totalVertices sizes : ℝ) *
                (Real.sqrt (partProp sizes i) * Real.sqrt (partProp sizes i)) *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t /
                Real.sqrt (partProp sizes i) := by rw [hsq]
          _ = (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
              field_simp [hsp_pos.ne']
      rw [hsimp]
      calc (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
              perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t
          ≤ (totalVertices sizes : ℝ) * 1 * (K / Real.sqrt (totalVertices sizes : ℝ)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hsp_le1 hn_pos.le) hg
              (pow_nonneg (perronEigenvalue_nonneg _ hn hβ) t) (by positivity)
        _ = K * Real.sqrt (totalVertices sizes : ℝ) := by
            have hsn : Real.sqrt (totalVertices sizes : ℝ) *
                Real.sqrt (totalVertices sizes : ℝ) = (totalVertices sizes : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            have hsn0 : Real.sqrt (totalVertices sizes : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr hn_pos).ne'
            calc (totalVertices sizes : ℝ) * 1 * (K / Real.sqrt (totalVertices sizes : ℝ))
                = (Real.sqrt (totalVertices sizes : ℝ) *
                    Real.sqrt (totalVertices sizes : ℝ)) *
                    (K / Real.sqrt (totalVertices sizes : ℝ)) := by rw [hsn, mul_one]
              _ = K * Real.sqrt (totalVertices sizes : ℝ) := by field_simp [hsn0]
    have habs_le := habs.trans hrhs_le
    rw [← sq_abs]
    calc |vecExpect μ_top (halfSubMag sizes i Finset.univ)| ^ 2
        ≤ (K * Real.sqrt (totalVertices sizes : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = K ^ 2 * (totalVertices sizes : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have huniv_sq : vecExpect μ_top (fun τ ↦ halfSubMag sizes i Finset.univ τ ^ 2) =
      vecVar μ_top (halfSubMag sizes i Finset.univ) +
        vecExpect μ_top (halfSubMag sizes i Finset.univ) ^ 2 := by
    linarith [vecVar_eq_vecExpect_sq_sub hμ_top (halfSubMag sizes i Finset.univ)]
  have htop_B := vecExpect_pow_glauberMatrix_topConfig_halfSubMag_sq_le_univ hpos β t i B
  have h2top := vecExpect_pow_glauberMatrix_halfSubMag_sq_le_two_mul_topConfig hpos hβ i B σ t
  dsimp only [μ_top] at hvar_univ hmean_sq_univ huniv_sq
  calc vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2)
      ≤ 2 * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (fun τ ↦ halfSubMag sizes i B τ ^ 2) := h2top
    _ ≤ 2 * ((totalVertices sizes : ℝ) / 4 +
          (vecVar ((glauberMatrix sizes β ^ t) (topConfig sizes))
              (halfSubMag sizes i Finset.univ) +
            vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
              (halfSubMag sizes i Finset.univ) ^ 2)) := by linarith
    _ ≤ 2 * ((totalVertices sizes : ℝ) / 4 +
          (((m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
            (totalVertices sizes : ℝ) + K ^ 2 * (totalVertices sizes : ℝ))) := by gcongr
    _ = (1 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * K ^ 2) *
          (totalVertices sizes : ℝ) := by ring

/-- **$O(n)$ variance bound for `halfSubMag`** whenever `g_n^t ≤ K / √n`. -/
theorem vecVar_pow_glauberMatrix_halfSubMag_le_of_pow_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ} {K : ℝ}
    (hg : perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t ≤
      K / Real.sqrt (totalVertices sizes : ℝ)) :
    vecVar ((glauberMatrix sizes β ^ t) σ) (halfSubMag sizes i B) ≤
      (1 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * K ^ 2) *
        (totalVertices sizes : ℝ) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hP := (isStochasticMatrix_glauberMatrix hn β).pow t
  have hμ : IsProbDist ((glauberMatrix sizes β ^ t) σ) := ⟨hP.nonneg σ, hP.row_sum σ⟩
  have hle : vecVar ((glauberMatrix sizes β ^ t) σ) (halfSubMag sizes i B) ≤
      vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
    rw [vecVar_eq_vecExpect_sq_sub hμ]
    linarith [sq_nonneg (vecExpect ((glauberMatrix sizes β ^ t) σ) (halfSubMag sizes i B))]
  exact hle.trans
    (vecExpect_pow_glauberMatrix_halfSubMag_sq_le_of_pow_le hm hpos hβ hυ i B σ hg)

/-- **$O(\sqrt{n})$ absolute-moment bound for `halfSubMag`** whenever `g_n^t ≤ K / √n`. -/
theorem vecExpect_pow_glauberMatrix_abs_halfSubMag_le_of_pow_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ} {K : ℝ}
    (hg : perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t ≤
      K / Real.sqrt (totalVertices sizes : ℝ)) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ |halfSubMag sizes i B τ|) ≤
      Real.sqrt (1 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * K ^ 2) *
        Real.sqrt (totalVertices sizes : ℝ) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hP := (isStochasticMatrix_glauberMatrix hn β).pow t
  have hμ : IsProbDist ((glauberMatrix sizes β ^ t) σ) := ⟨hP.nonneg σ, hP.row_sum σ⟩
  have hexp_nn : 0 ≤ vecExpect ((glauberMatrix sizes β ^ t) σ)
      (fun τ ↦ |halfSubMag sizes i B τ|) :=
    Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hP.nonneg σ τ) (abs_nonneg _)
  have hcs : vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ |halfSubMag sizes i B τ|) ^ 2 ≤
      vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
    have hvar := vecVar_nonneg (hP.nonneg σ) (fun τ ↦ |halfSubMag sizes i B τ|)
    rw [vecVar_eq_vecExpect_sq_sub hμ] at hvar
    simp only [sq_abs] at hvar
    linarith
  set C : ℝ := 1 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
    (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * K ^ 2
  have hC_nn : 0 ≤ C := by
    have := perronLeftMin_pos hm hp
    dsimp only [C]; positivity
  calc vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ |halfSubMag sizes i B τ|)
      = Real.sqrt (vecExpect ((glauberMatrix sizes β ^ t) σ)
          (fun τ ↦ |halfSubMag sizes i B τ|) ^ 2) := (Real.sqrt_sq hexp_nn).symm
    _ ≤ Real.sqrt (vecExpect ((glauberMatrix sizes β ^ t) σ)
          (fun τ ↦ halfSubMag sizes i B τ ^ 2)) := Real.sqrt_le_sqrt hcs
    _ ≤ Real.sqrt (C * (totalVertices sizes : ℝ)) :=
        Real.sqrt_le_sqrt
          (vecExpect_pow_glauberMatrix_halfSubMag_sq_le_of_pow_le hm hpos hβ hυ i B σ hg)
    _ = Real.sqrt C * Real.sqrt (totalVertices sizes : ℝ) := Real.sqrt_mul hC_nn _

/-- **$O(n)$ second-moment bound for `halfSubMag` at and after `cutoffTime`**
(Proposition `\thlabel{expectedmagbound}` in `arXiv:2102.05279`). -/
theorem vecExpect_pow_glauberMatrix_halfSubMag_sq_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ}
    (ht : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t : ℝ)) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2) ≤
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) := by
  have hg := pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le
    (totalVertices_pos hm hpos) hβ hυ ht
  have h1 := vecExpect_pow_glauberMatrix_halfSubMag_sq_le_of_pow_le hm hpos hβ hυ i B σ hg
  linarith

/-- **$O(n)$ variance bound for `halfSubMag` at and after `cutoffTime`**
(Proposition `\thlabel{expectedmagbound}`, second bound in `arXiv:2102.05279`). -/
theorem vecVar_pow_glauberMatrix_halfSubMag_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ}
    (ht : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t : ℝ)) :
    vecVar ((glauberMatrix sizes β ^ t) σ) (halfSubMag sizes i B) ≤
      (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        (totalVertices sizes : ℝ) := by
  have hg := pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le
    (totalVertices_pos hm hpos) hβ hυ ht
  have h1 := vecVar_pow_glauberMatrix_halfSubMag_le_of_pow_le hm hpos hβ hυ i B σ hg
  linarith

/-- **$O(\sqrt{n})$ absolute-moment bound for `halfSubMag` at and after `cutoffTime`**
(Proposition `\thlabel{expectedmagbound}`, third bound in `arXiv:2102.05279`). -/
theorem vecExpect_pow_glauberMatrix_abs_halfSubMag_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (i : Fin m) (B : Finset (Fin (sizes i)))
    (σ : Config sizes) {t : ℕ}
    (ht : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t : ℝ)) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ |halfSubMag sizes i B τ|) ≤
      Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β)) *
        Real.sqrt (totalVertices sizes : ℝ) := by
  have hg := pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le
    (totalVertices_pos hm hpos) hβ hυ ht
  have h1 := vecExpect_pow_glauberMatrix_abs_halfSubMag_le_of_pow_le hm hpos hβ hυ i B σ hg
  have heq : (1 / 2 : ℝ) + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) + 2 * 1 ^ 2 =
      5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β) := by ring
  rwa [heq] at h1

end ExpectedMagMoments

section GoodConfigsBurnIn

private lemma sum_filter_le_vecVar_div_sq {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (f : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) (A : Finset Ω)
    (hA : ∀ x ∈ A, δ ≤ |f x - vecExpect μ f|) :
    ∑ x ∈ A, μ x ≤ vecVar μ f / δ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hδ)]
  calc (∑ x ∈ A, μ x) * δ ^ 2 = ∑ x ∈ A, μ x * δ ^ 2 := Finset.sum_mul ..
    _ ≤ ∑ x ∈ A, μ x * (f x - vecExpect μ f) ^ 2 := by
        refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg x)
        rw [← sq_abs (f x - vecExpect μ f)]
        exact pow_le_pow_left₀ hδ.le (hA x hx) 2
    _ ≤ vecVar μ f := by
        rw [vecVar_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun x _ _ ↦ mul_nonneg (hμ.nonneg x) (sq_nonneg _)

/-- Sufficient linear burn-in time ensuring `perronEigenvalue p n β ^ t₀ ≤ √(p i) / 8` for all
blocks `i : Fin m`. -/
theorem pow_perronEigenvalue_le_sqrt_div_eight_of_le {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) (hυ : 0 < upsilon p β) {t₀ : ℕ}
    (ht₀ : (Real.log (8 / Real.sqrt (partPropMin hm p)) / upsilon p β) * (n : ℝ) ≤ (t₀ : ℝ))
    (i : Fin m) :
    perronEigenvalue p n β ^ t₀ ≤ Real.sqrt (p i) / 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpmin_pos : 0 < partPropMin hm p := partPropMin_pos hm hp
  have hsp_pos : 0 < Real.sqrt (partPropMin hm p) := Real.sqrt_pos.mpr hpmin_pos
  have hg_nn : 0 ≤ perronEigenvalue p n β := perronEigenvalue_nonneg p hn hβ
  have hexp_le : -(t₀ : ℝ) * upsilon p β / (n : ℝ) ≤
      -Real.log (8 / Real.sqrt (partPropMin hm p)) := by
    have hmul := mul_le_mul_of_nonneg_right ht₀ (div_nonneg hυ.le hn_pos.le)
    have hsimp : (Real.log (8 / Real.sqrt (partPropMin hm p)) / upsilon p β) * (n : ℝ) *
        (upsilon p β / (n : ℝ)) = Real.log (8 / Real.sqrt (partPropMin hm p)) := by
      field_simp [hυ.ne', hn_pos.ne']
    rw [hsimp, mul_div_assoc'] at hmul
    rw [neg_mul, neg_div]
    exact neg_le_neg hmul
  calc perronEigenvalue p n β ^ t₀
      ≤ Real.exp (-upsilon p β / (n : ℝ)) ^ t₀ :=
        pow_le_pow_left₀ hg_nn (perronEigenvalue_le_exp p n β) t₀
    _ = Real.exp (-(t₀ : ℝ) * upsilon p β / (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (8 / Real.sqrt (partPropMin hm p))) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.sqrt (partPropMin hm p) / 8 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ Real.sqrt (p i) / 8 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (partPropMin_le hm p i)) (by positivity)

/-- **Chebyshev burn-in bound to `goodConfigs`** (first display above `\eqref{distance}` in
`arXiv:2102.05279`): when `g_n^{t_0} ≤ √(p_i) / 8` for all `i`,
$$\mathbb{P}_\sigma(\sigma_{t_0} \notin \tilde\Omega)
  \le \frac{16}{(\min_i p_i)^2} \sum_{i=1}^m \mathrm{Var}_{P^{t_0}(\sigma, \cdot)}(S^{(i)}_{t_0}).$$
-/
theorem sum_pow_glauberMatrix_compl_goodConfigs_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (σ : Config sizes)
    {t₀ : ℕ}
    (ht₀ : ∀ i : Fin m, perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₀ ≤
      Real.sqrt (partProp sizes i) / 8) :
    ∑ τ ∈ (goodConfigs sizes)ᶜ, (glauberMatrix sizes β ^ t₀) σ τ ≤
      (16 / partPropMin hm (partProp sizes) ^ 2) *
        ∑ i : Fin m, vecVar ((glauberMatrix sizes β ^ t₀) σ) (fun τ ↦ blockMag sizes τ i) := by
  classical
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hpmin_pos : 0 < partPropMin hm (partProp sizes) := partPropMin_pos hm hp
  set μ := (glauberMatrix sizes β ^ t₀) σ
  have hP := (isStochasticMatrix_glauberMatrix hn β).pow t₀
  have hμ : IsProbDist μ := ⟨hP.nonneg σ, hP.row_sum σ⟩
  have hmean_le (i : Fin m) :
      |vecExpect μ (fun τ ↦ blockMag sizes τ i)| ≤ partProp sizes i / 4 := by
    have huniv_eq : vecExpect μ (halfSubMag sizes i Finset.univ) =
        ((totalVertices sizes : ℝ) / 2) * vecExpect μ (fun τ ↦ blockMag sizes τ i) := by
      rw [← vecExpect_smul_right]
      congr 1
      ext τ
      exact halfSubMag_univ_eq_mul_blockMag sizes i τ
    have habs := abs_vecExpect_pow_glauberMatrix_halfSubMag_le hpos hβ i Finset.univ σ t₀
    simp only [Finset.card_univ, Fintype.card_fin] at habs
    rw [huniv_eq, abs_mul, abs_of_pos (half_pos hn_pos)] at habs
    have hsp_pos : 0 < Real.sqrt (partProp sizes i) := Real.sqrt_pos.mpr (hp i)
    have hrhs : (sizes i : ℝ) *
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₀ /
          Real.sqrt (partProp sizes i) ≤
        ((totalVertices sizes : ℝ) / 2) * (partProp sizes i / 4) := by
      rw [← totalVertices_mul_partProp hn i]
      calc (totalVertices sizes : ℝ) * partProp sizes i *
              perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₀ /
              Real.sqrt (partProp sizes i)
          ≤ (totalVertices sizes : ℝ) * partProp sizes i * (Real.sqrt (partProp sizes i) / 8) /
              Real.sqrt (partProp sizes i) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ht₀ i) (mul_nonneg hn_pos.le (hp i).le)) hsp_pos.le
        _ = ((totalVertices sizes : ℝ) / 2) * (partProp sizes i / 4) := by
            field_simp [hsp_pos.ne']; ring
    have hmul := habs.trans hrhs
    exact le_of_mul_le_mul_left hmul (half_pos hn_pos)
  set δ : ℝ := partPropMin hm (partProp sizes) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let badSet (i : Fin m) : Finset (Config sizes) :=
    Finset.univ.filter fun τ ↦ δ ≤ |blockMag sizes τ i - vecExpect μ (fun η ↦ blockMag sizes η i)|
  have hsub : (goodConfigs sizes)ᶜ ⊆ Finset.univ.biUnion badSet := by
    intro τ hτ
    have hnot : ¬ IsGoodConfig sizes τ := by
      simpa [mem_goodConfigs] using Finset.mem_compl.mp hτ
    rw [isGoodConfig_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ?_⟩⟩
    have h1 := hmean_le i
    have h2 := partPropMin_le hm (partProp sizes) i
    have htri := abs_sub_abs_le_abs_sub (blockMag sizes τ i)
      (vecExpect μ (fun η ↦ blockMag sizes η i))
    dsimp only [δ]
    linarith
  calc ∑ τ ∈ (goodConfigs sizes)ᶜ, μ τ
      ≤ ∑ τ ∈ Finset.univ.biUnion badSet, μ τ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦ hμ.nonneg τ
    _ ≤ ∑ τ ∈ Finset.univ.biUnion badSet, ∑ i : Fin m, (if τ ∈ badSet i then μ τ else 0) := by
        refine Finset.sum_le_sum fun τ hτ ↦ ?_
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hτ
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            0 ≤ if τ ∈ badSet j then μ τ else 0 :=
          fun j _ ↦ by split_ifs <;> [exact hμ.nonneg τ; exact le_rfl]
        calc μ τ = if τ ∈ badSet i then μ τ else 0 := by simp [hi]
          _ ≤ ∑ j : Fin m, (if τ ∈ badSet j then μ τ else 0) :=
              Finset.single_le_sum hnonneg (Finset.mem_univ i)
    _ ≤ ∑ τ : Config sizes, ∑ i : Fin m, (if τ ∈ badSet i then μ τ else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun τ _ _ ↦
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hμ.nonneg τ; exact le_rfl]
    _ = ∑ i : Fin m, ∑ τ : Config sizes, (if τ ∈ badSet i then μ τ else 0) := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ τ ∈ badSet i, μ τ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext τ
        simp
    _ ≤ ∑ i : Fin m, vecVar μ (fun η ↦ blockMag sizes η i) / δ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sum_filter_le_vecVar_div_sq hμ _ hδ_pos (badSet i)
          fun τ hτ ↦ (Finset.mem_filter.mp hτ).2
    _ = (16 / partPropMin hm (partProp sizes) ^ 2) *
          ∑ i : Fin m, vecVar μ (fun η ↦ blockMag sizes η i) := by
        rw [← Finset.sum_div]
        dsimp only [δ]
        field_simp [hpmin_pos.ne']
        ring

/-- **Good-configurations total-variation burn-in bound** (Equation `\eqref{distance}` in
`arXiv:2102.05279`): for `0 < m`, `2 ≤ sizes i`, `0 ≤ β`, `0 < upsilon (partProp sizes) β`, and
`g_n^{t_0} ≤ √(p_i) / 8` for all `i`,
$$d_n(t_0 + t) \le \max_{\sigma \in \tilde\Omega}
  \|\mathbb{P}_\sigma(\sigma_t \in \cdot) - \mu\|_{\mathrm{TV}}
  + \frac{64 m (\max_i a_i)^2}{(\min_i p_i)^2 (\min_i a_i)^2 \upsilon n}.$$ -/
theorem glauberMaxTvDist_add_le_goodConfigs_add_div {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (h2 : ∀ i : Fin m, 2 ≤ sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) {t₀ : ℕ}
    (ht₀ : ∀ i : Fin m, perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₀ ≤
      Real.sqrt (partProp sizes i) / 8) (t : ℕ) :
    glauberMaxTvDist sizes β (t₀ + t) ≤
      (goodConfigs sizes).sup' (goodConfigs_nonempty h2)
          (fun σ ↦ tvDistVec ((glauberMatrix sizes β ^ t) σ) (gibbsVec sizes β)) +
        64 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (partPropMin hm (partProp sizes) ^ 2 * perronLeftMin hm (partProp sizes) ^ 2 *
            upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
  have hpos : ∀ i : Fin m, 0 < sizes i := fun i ↦ lt_of_lt_of_le zero_lt_two (h2 i)
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hpmin_pos : 0 < partPropMin hm (partProp sizes) := partPropMin_pos hm hp
  have hamin_pos : 0 < perronLeftMin hm (partProp sizes) := perronLeftMin_pos hm hp
  have hexit_le (σ : Config sizes) :
      ∑ τ ∈ (goodConfigs sizes)ᶜ, (glauberMatrix sizes β ^ t₀) σ τ ≤
        64 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (partPropMin hm (partProp sizes) ^ 2 * perronLeftMin hm (partProp sizes) ^ 2 *
            upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
    calc ∑ τ ∈ (goodConfigs sizes)ᶜ, (glauberMatrix sizes β ^ t₀) σ τ
        ≤ (16 / partPropMin hm (partProp sizes) ^ 2) *
            ∑ i : Fin m, vecVar ((glauberMatrix sizes β ^ t₀) σ) (fun τ ↦ blockMag sizes τ i) :=
          sum_pow_glauberMatrix_compl_goodConfigs_le hm hpos hβ σ ht₀
      _ ≤ (16 / partPropMin hm (partProp sizes) ^ 2) *
            (4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
              (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
                (totalVertices sizes : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (sum_vecVar_pow_glauberMatrix_blockMag_le hm hpos hβ hυ σ t₀) (by positivity)
      _ = 64 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (partPropMin hm (partProp sizes) ^ 2 * perronLeftMin hm (partProp sizes) ^ 2 *
              upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
          have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp [hpmin_pos.ne', hamin_pos.ne', hυ.ne', hn0]
          ring
  refine (glauberMaxTvDist_add_le_goodConfigs hn h2 β t₀ t).trans ?_
  exact add_le_add_right (Finset.sup'_le _ _ fun σ _ ↦ hexit_le σ) _

end GoodConfigsBurnIn

end Papers.arxiv_2102_05279
