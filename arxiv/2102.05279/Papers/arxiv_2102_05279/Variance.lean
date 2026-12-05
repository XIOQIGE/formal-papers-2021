module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.Contraction
public import Papers.arxiv_2102_05279.SpectralPerturb

/-!
# Uniform Magnetization Variance Bounds

This module formalizes the Section 3 uniform variance bounds (`\thlabel{magvariancebound}`) from
Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime* (`arXiv:2102.05279`):

1. **One-step and $t$-step Perron-weighted variance bounds**: specialization of
   `Matrix.sup'_vecL2Var_pow_le` to the lumped magnetization chain `magMatrix`, establishing the
   $O(1 / n^2)$ one-step bound `vecL2Var_magMatrix_perronLeftVec_mul_le` and the time-uniform
   $O(1 / n)$ bound `vecL2Var_pow_magMatrix_perronLeftVec_mul_le`.
2. **Coordinatewise and Glauber variance bounds**: time-uniform $O(1 / n)$ variance bounds
   `sum_vecVar_pow_magMatrix_le` and `sum_vecVar_pow_glauberMatrix_blockMag_le` via
   `configToMagState` lumpability (`vecVar_pow_glauberMatrix_comp_configToMagState`).
3. **$\ell^1$ and Perron-weighted scalar variance corollaries**:
   `vecVar_pow_magMatrix_sum_abs_le`, `vecVar_pow_magMatrix_sum_perronLeftVec_mul_le`, and
   `vecVar_pow_magMatrix_sum_perronLeftVec_mul_le_div`.

## Main declarations

- `vecVar_const_mul`
- `vecL2Var_magMatrix_perronLeftVec_mul_le`
- `vecL2Var_pow_magMatrix_perronLeftVec_mul_le`
- `sum_vecVar_pow_magMatrix_le`
- `vecVar_pow_glauberMatrix_comp_configToMagState`
- `sum_vecVar_pow_glauberMatrix_blockMag_le`
- `vecVar_pow_magMatrix_sum_abs_le`
- `vecVar_pow_magMatrix_sum_perronLeftVec_mul_le`
- `vecVar_pow_magMatrix_sum_perronLeftVec_mul_le_div`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{section3}`, `\thlabel{variancebound}` & `\thlabel{magvariancebound}`:
  `vecL2Var_magMatrix_perronLeftVec_mul_le`, `vecL2Var_pow_magMatrix_perronLeftVec_mul_le`,
  `sum_vecVar_pow_magMatrix_le`, `sum_vecVar_pow_glauberMatrix_blockMag_le`,
  `vecVar_pow_magMatrix_sum_abs_le`, `vecVar_pow_magMatrix_sum_perronLeftVec_mul_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix ProbabilityTheory
open scoped BigOperators

section MagVarianceBound

/-- Scaling identity $\mathrm{Var}_\mu(c f) = c^2\,\mathrm{Var}_\mu(f)$. -/
theorem vecVar_const_mul {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    vecVar μ (fun x ↦ c * f x) = c ^ 2 * vecVar μ f := by
  have hexp : vecExpect μ (fun x ↦ c * f x) = c * vecExpect μ f :=
    vecExpect_smul_right μ c f
  rw [vecVar_def, vecVar_def, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private lemma vecVar_le_vecExpect_sq_sub_const {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (f : Ω → ℝ) (c : ℝ) :
    vecVar μ f ≤ vecExpect μ (fun x ↦ (f x - c) ^ 2) := by
  let E : ℝ := vecExpect μ f
  have hE : ∑ x : Ω, μ x * f x = E := (vecExpect_apply μ f).symm
  have hid : vecExpect μ (fun x ↦ (f x - c) ^ 2) = vecVar μ f + (E - c) ^ 2 := by
    rw [vecVar_def, vecExpect_apply]
    have hterm (x : Ω) : μ x * (f x - c) ^ 2 =
        μ x * (f x - E) ^ 2 + 2 * (E - c) * (μ x * f x) -
          (2 * (E - c) * E - (E - c) ^ 2) * μ x := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hμ.sum_eq_one, hE]
    change ∑ x : Ω, μ x * (f x - E) ^ 2 + 2 * (E - c) * E -
        (2 * (E - c) * E - (E - c) ^ 2) * 1 =
      ∑ x : Ω, μ x * (f x - E) ^ 2 + (E - c) ^ 2
    ring
  linarith [sq_nonneg (E - c)]

private lemma vecExpect_le_of_support_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {f : Ω → ℝ} {M : ℝ} (hf : ∀ x : Ω, μ x ≠ 0 → f x ≤ M) :
    vecExpect μ f ≤ M := by
  rw [vecExpect_apply]
  calc ∑ x : Ω, μ x * f x
      ≤ ∑ x : Ω, μ x * M := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : μ x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (hf x hx) (hμ.nonneg x)
    _ = M := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

/-- **One-step Perron-weighted variance bound**: in a single Glauber step at most one block
magnetization changes by $\pm 2 / n$, yielding
$$\mathrm{Var}_{P_{\mathrm{mag}}(s, \cdot)}(\mathbf{a} \circ \mathbf{S}_1)
  \le \frac{4\,(\max_i a_i)^2}{n^2}.$$ -/
theorem vecL2Var_magMatrix_perronLeftVec_mul_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) (β : ℝ) (s : MagState sizes) :
    vecL2Var (magMatrix sizes β s)
        (fun u i ↦ perronLeftVec (partProp sizes) i * magOfState sizes u i) ≤
      4 * perronLeftMax hm (partProp sizes) ^ 2 / (totalVertices sizes : ℝ) ^ 2 := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hPmag := isStochasticMatrix_magMatrix hn β
  have hμ_mag : IsProbDist (magMatrix sizes β s) := ⟨hPmag.nonneg s, hPmag.row_sum s⟩
  set a := perronLeftVec (partProp sizes)
  set σ : Config sizes := canonConfigOfMagState sizes s
  have hPgl := isStochasticMatrix_glauberMatrix hn β
  have hμ_gl : IsProbDist (glauberMatrix sizes β σ) := ⟨hPgl.nonneg σ, hPgl.row_sum σ⟩
  have hvar_le : vecL2Var (magMatrix sizes β s) (fun u i ↦ a i * magOfState sizes u i) ≤
      vecExpect (magMatrix sizes β s)
        (fun u ↦ ∑ i : Fin m, (a i * magOfState sizes u i - a i * magOfState sizes s i) ^ 2) := by
    rw [vecL2Var_def]
    refine (Finset.sum_le_sum fun i _ ↦
      vecVar_le_vecExpect_sq_sub_const hμ_mag
        (fun u ↦ a i * magOfState sizes u i) (a i * magOfState sizes s i)).trans_eq ?_
    simp only [vecExpect_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hlump : vecExpect (magMatrix sizes β s)
        (fun u ↦ ∑ i : Fin m, (a i * magOfState sizes u i - a i * magOfState sizes s i) ^ 2) =
      vecExpect (glauberMatrix sizes β σ)
        (fun τ ↦ ∑ i : Fin m, (a i * blockMag sizes τ i - a i * blockMag sizes σ i) ^ 2) := by
    have h1 := vecExpect_pow_glauberMatrix_comp_configToMagState sizes β 1 σ
      (fun u ↦ ∑ i : Fin m, (a i * magOfState sizes u i - a i * magOfState sizes s i) ^ 2)
    rw [pow_one, pow_one, configToMagState_canonConfigOfMagState] at h1
    rw [← h1]
    refine congrArg (vecExpect (glauberMatrix sizes β σ)) (funext fun τ ↦ ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs_bm : magOfState sizes s i = blockMag sizes σ i := by
      rw [← magOfState_configToMagState sizes σ i, configToMagState_canonConfigOfMagState]
    rw [magOfState_configToMagState, hs_bm]
  rw [hlump] at hvar_le
  refine hvar_le.trans (vecExpect_le_of_support_le hμ_gl fun τ hτ ↦ ?_)
  by_cases hστ : σ = τ
  · subst hστ
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  · have hd_lt : hammingDist σ τ < 2 := by
      by_contra hd_ge; push Not at hd_ge
      rw [glauberMatrix_def] at hτ
      exact hτ (uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist
        β (multipartiteCoupling sizes) 0 (totalVertices sizes : ℝ) hd_ge)
    have hd1 : hammingDist σ τ = 1 := by
      have := hammingDist_pos.mpr hστ
      omega
    obtain ⟨⟨j, v⟩, rfl⟩ := hammingDist_eq_one_iff.mp hd1
    rw [Finset.sum_eq_single j]
    · rw [blockMag_isingFlipSite_eq]
      have hsub : a j * (blockMag sizes σ j -
          2 * isingSpin (σ ⟨j, v⟩) / (totalVertices sizes : ℝ)) -
          a j * blockMag sizes σ j =
          -2 * a j * isingSpin (σ ⟨j, v⟩) / (totalVertices sizes : ℝ) := by ring
      rw [hsub, div_pow, show (-2 * a j * isingSpin (σ ⟨j, v⟩)) ^ 2 =
        4 * a j ^ 2 * isingSpin (σ ⟨j, v⟩) ^ 2 by ring, isingSpin_sq, mul_one]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (sq_nonneg _)
      exact pow_le_pow_left₀ (perronLeftVec_pos hp j).le
        (le_perronLeftMax hm (partProp sizes) j) 2
    · intro i _ hij
      rw [blockMag_isingFlipSite_ne sizes σ hij v, sub_self, zero_pow (by omega)]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- **$t$-step Perron-weighted variance bound** specializing Lemma `\thlabel{variancebound}`
(`Matrix.sup'_vecL2Var_pow_le`) to `magMatrix sizes β`:
for `0 < m`, `0 < sizes i`, `0 ≤ β`, and `0 < upsilon (partProp sizes) β`,
$$\mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}(\mathbf{a} \circ \mathbf{S}_t)
  \le \frac{4 m (\max_i a_i)^2}{n^2}\,\min\!\bigl(t, (1 - g^2)^{-1}\bigr)
  \le \frac{4 m (\max_i a_i)^2}{\upsilon n}.$$ -/
theorem vecL2Var_pow_magMatrix_perronLeftVec_mul_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (s : MagState sizes) (t : ℕ) :
    vecL2Var ((magMatrix sizes β ^ t) s)
        (fun u i ↦ perronLeftVec (partProp sizes) i * magOfState sizes u i) ≤
      4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  set p := partProp sizes
  set a := perronLeftVec p
  set g := perronEigenvalue p (totalVertices sizes) β
  have hP := isStochasticMatrix_magMatrix hn β
  have hg0 : 0 ≤ g := perronEigenvalue_nonneg p hn hβ
  have hg1 : g < 1 := perronEigenvalue_lt_one hn hυ
  have hcontract : ∀ k : ℕ, ∀ x y : MagState sizes,
      ∑ i : Fin m, |vecExpect ((magMatrix sizes β ^ k) x) (fun u ↦ a i * magOfState sizes u i) -
          vecExpect ((magMatrix sizes β ^ k) y) (fun u ↦ a i * magOfState sizes u i)| ≤
        g ^ k * ∑ i : Fin m, |a i * magOfState sizes x i - a i * magOfState sizes y i| := by
    intro k x y
    simp_rw [show ∀ (w : MagState sizes) (i : Fin m),
        vecExpect ((magMatrix sizes β ^ k) w) (fun u ↦ a i * magOfState sizes u i) =
          a i * vecExpect ((magMatrix sizes β ^ k) w) (fun u ↦ magOfState sizes u i)
      from fun w i ↦ vecExpect_smul_right _ (a i) _]
    exact sum_abs_perronLeftVec_mul_vecExpect_pow_magMatrix_sub_le hm hpos hβ x y k
  have hsup := Matrix.sup'_vecL2Var_pow_le hP (fun u i ↦ a i * magOfState sizes u i)
    hg0 hg1 hcontract t
  have hv1 : Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ vecL2Var (magMatrix sizes β x) (fun u i ↦ a i * magOfState sizes u i)) ≤
      4 * perronLeftMax hm p ^ 2 / (totalVertices sizes : ℝ) ^ 2 :=
    Finset.sup'_le _ _ fun x _ ↦ vecL2Var_magMatrix_perronLeftVec_mul_le hm hpos β x
  have h1g2_ge : upsilon p β / (totalVertices sizes : ℝ) ≤ 1 - g ^ 2 := by
    have h1g : 1 - g = upsilon p β / (totalVertices sizes : ℝ) := by
      dsimp only [g]; rw [perronEigenvalue_eq_one_sub_upsilon_div]; ring
    calc upsilon p β / (totalVertices sizes : ℝ)
        = (1 - g) * 1 := by rw [h1g, mul_one]
      _ ≤ (1 - g) * (1 + g) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hg1.le)
      _ = 1 - g ^ 2 := by ring
  have hmin_le : min (t : ℝ) (1 - g ^ 2)⁻¹ ≤ (totalVertices sizes : ℝ) / upsilon p β := by
    refine (min_le_right _ _).trans ?_
    have hdiv_pos : 0 < upsilon p β / (totalVertices sizes : ℝ) := div_pos hυ hn_pos
    calc (1 - g ^ 2)⁻¹
        ≤ (upsilon p β / (totalVertices sizes : ℝ))⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le hdiv_pos h1g2_ge) hdiv_pos).mpr h1g2_ge
      _ = (totalVertices sizes : ℝ) / upsilon p β := inv_div _ _
  have hmin_nn : 0 ≤ min (t : ℝ) (1 - g ^ 2)⁻¹ :=
    le_min (Nat.cast_nonneg t) (inv_nonneg.mpr (by nlinarith))
  calc vecL2Var ((magMatrix sizes β ^ t) s) (fun u i ↦ a i * magOfState sizes u i)
      ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun x ↦ vecL2Var ((magMatrix sizes β ^ t) x) (fun u i ↦ a i * magOfState sizes u i)) :=
        Finset.le_sup'
          (fun x ↦ vecL2Var ((magMatrix sizes β ^ t) x) (fun u i ↦ a i * magOfState sizes u i))
          (Finset.mem_univ s)
    _ ≤ (m : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun x ↦ vecL2Var (magMatrix sizes β x) (fun u i ↦ a i * magOfState sizes u i)) *
          min (t : ℝ) (1 - g ^ 2)⁻¹ := hsup
    _ ≤ (m : ℝ) * (4 * perronLeftMax hm p ^ 2 / (totalVertices sizes : ℝ) ^ 2) *
          ((totalVertices sizes : ℝ) / upsilon p β) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hv1 (Nat.cast_nonneg m)) hmin_le hmin_nn ?_
        positivity
    _ = 4 * (m : ℝ) * perronLeftMax hm p ^ 2 / (upsilon p β * (totalVertices sizes : ℝ)) := by
        field_simp [hn_pos.ne', hυ.ne']

/-- **Uniform variance bound for the magnetization chain** (Proposition `\thlabel{magvariancebound}`
in `arXiv:2102.05279`): for `0 < m`, `0 < sizes i`, `0 ≤ β`, and `0 < upsilon (partProp sizes) β`,
$$\sum_{i=1}^m \mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}(S^{(i)}_t)
  \le \frac{4 m (\max_i a_i)^2}{(\min_i a_i)^2\,\upsilon\,n}.$$ -/
theorem sum_vecVar_pow_magMatrix_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (s : MagState sizes) (t : ℕ) :
    ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) ≤
      4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
          (totalVertices sizes : ℝ)) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hP := (isStochasticMatrix_magMatrix hn β).pow t
  have hamin_pos : 0 < perronLeftMin hm (partProp sizes) := perronLeftMin_pos hm hp
  have hamin_sq : 0 < perronLeftMin hm (partProp sizes) ^ 2 := sq_pos_of_pos hamin_pos
  have hmul : perronLeftMin hm (partProp sizes) ^ 2 *
      ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) ≤
      vecL2Var ((magMatrix sizes β ^ t) s)
        (fun u i ↦ perronLeftVec (partProp sizes) i * magOfState sizes u i) := by
    rw [vecL2Var_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [vecVar_const_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hamin_pos.le (perronLeftMin_le hm (partProp sizes) i) 2)
      (vecVar_nonneg (hP.nonneg s) _)
  have hbound := hmul.trans (vecL2Var_pow_magMatrix_perronLeftVec_mul_le hm hpos hβ hυ s t)
  rw [le_div_iff₀ (mul_pos (mul_pos hamin_sq hυ) (Nat.cast_pos.mpr hn))]
  rw [le_div_iff₀ (mul_pos hυ (Nat.cast_pos.mpr hn))] at hbound
  linarith [show (∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) *
      (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
        (totalVertices sizes : ℝ)) =
    (perronLeftMin hm (partProp sizes) ^ 2 *
      ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) *
      (upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) by ring]

/-- Lumpability of `vecVar` along `configToMagState`. -/
theorem vecVar_pow_glauberMatrix_comp_configToMagState {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (t : ℕ) (σ : Config sizes) (f : MagState sizes → ℝ) :
    vecVar ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ f (configToMagState sizes τ)) =
      vecVar ((magMatrix sizes β ^ t) (configToMagState sizes σ)) f := by
  have hexp := vecExpect_pow_glauberMatrix_comp_configToMagState sizes β t σ f
  have hvar := vecExpect_pow_glauberMatrix_comp_configToMagState sizes β t σ
    (fun u ↦ (f u - vecExpect ((magMatrix sizes β ^ t) (configToMagState sizes σ)) f) ^ 2)
  rw [vecVar_def, vecVar_def, hexp, ← vecExpect_def, hvar, vecExpect_def]

/-- **Uniform variance bound for Glauber block magnetizations** (Proposition
`\thlabel{magvariancebound}`, configuration-chain form): for `0 < m`, `0 < sizes i`, `0 ≤ β`, and
`0 < upsilon (partProp sizes) β`,
$$\sum_{i=1}^m \mathrm{Var}_{P^t(\sigma, \cdot)}(S^{(i)}(\sigma_t))
  \le \frac{4 m (\max_i a_i)^2}{(\min_i a_i)^2\,\upsilon\,n}.$$ -/
theorem sum_vecVar_pow_glauberMatrix_blockMag_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (σ : Config sizes) (t : ℕ) :
    ∑ i : Fin m, vecVar ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ blockMag sizes τ i) ≤
      4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
          (totalVertices sizes : ℝ)) := by
  have heq (i : Fin m) :
      vecVar ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ blockMag sizes τ i) =
        vecVar ((magMatrix sizes β ^ t) (configToMagState sizes σ))
          (fun u ↦ magOfState sizes u i) := by
    simpa [magOfState_configToMagState] using
      vecVar_pow_glauberMatrix_comp_configToMagState sizes β t σ (fun u ↦ magOfState sizes u i)
  simp_rw [heq]
  exact sum_vecVar_pow_magMatrix_le hm hpos hβ hυ (configToMagState sizes σ) t

private lemma vecVar_abs_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (g : Ω → ℝ) : vecVar μ (fun x ↦ |g x|) ≤ vecVar μ g := by
  rw [vecVar_eq_half_sum_sq_sub hμ, vecVar_eq_half_sum_sq_sub hμ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ.nonneg x) (hμ.nonneg y))
  rw [← sq_abs (|g x| - |g y|), ← sq_abs (g x - g y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (g x) (g y)) 2

private lemma vecVar_sum_le_card_mul_sum {Ω : Type*} [Fintype Ω] {m : ℕ} {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (f : Ω → Fin m → ℝ) :
    vecVar μ (fun x ↦ ∑ i : Fin m, f x i) ≤
      (m : ℝ) * ∑ i : Fin m, vecVar μ (fun x ↦ f x i) := by
  rw [vecVar_eq_half_sum_sq_sub hμ, ← vecL2Var_def, vecL2Var_eq_half_sum_sq_sub hμ]
  have hpull : (m : ℝ) * ((1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, μ x * μ y *
        ∑ i : Fin m, (f x i - f y i) ^ 2) =
      (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, μ x * μ y *
        ((m : ℝ) * ∑ i : Fin m, (f x i - f y i) ^ 2) := by
    simp only [Finset.mul_sum]; ring_nf
  rw [hpull]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ.nonneg x) (hμ.nonneg y))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ f x i - f y i)
  simpa [Finset.sum_sub_distrib] using hcs

/-- **Variance of $\|\mathbf{S}_t\|_1$**: for `0 < totalVertices sizes`,
$$\mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}\!\Bigl(\sum_{i=1}^m |S^{(i)}_t|\Bigr)
  \le m \sum_{i=1}^m \mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}(S^{(i)}_t).$$ -/
theorem vecVar_pow_magMatrix_sum_abs_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (s : MagState sizes) (t : ℕ) :
    vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ ∑ i : Fin m, |magOfState sizes u i|) ≤
      (m : ℝ) * ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) := by
  have hP := (isStochasticMatrix_magMatrix hn β).pow t
  have hμ : IsProbDist ((magMatrix sizes β ^ t) s) := ⟨hP.nonneg s, hP.row_sum s⟩
  calc vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ ∑ i : Fin m, |magOfState sizes u i|)
      ≤ (m : ℝ) * ∑ i : Fin m,
          vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ |magOfState sizes u i|) :=
        vecVar_sum_le_card_mul_sum hμ (fun u i ↦ |magOfState sizes u i|)
    _ ≤ (m : ℝ) * ∑ i : Fin m,
          vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ vecVar_abs_le hμ _)
          (Nat.cast_nonneg m)

/-- **Variance of the Perron-weighted magnetization sum $\sum_i a_i S^{(i)}_t$**:
for `0 < m` and `0 < sizes i`,
$$\mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}\!\Bigl(\sum_{i=1}^m a_i S^{(i)}_t\Bigr)
  \le m \sum_{i=1}^m \mathrm{Var}_{P_{\mathrm{mag}}^t(s, \cdot)}(S^{(i)}_t).$$ -/
theorem vecVar_pow_magMatrix_sum_perronLeftVec_mul_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) (β : ℝ) (s : MagState sizes) (t : ℕ) :
    vecVar ((magMatrix sizes β ^ t) s)
        (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i) ≤
      (m : ℝ) * ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hP := (isStochasticMatrix_magMatrix hn β).pow t
  have hμ : IsProbDist ((magMatrix sizes β ^ t) s) := ⟨hP.nonneg s, hP.row_sum s⟩
  calc vecVar ((magMatrix sizes β ^ t) s)
          (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i)
      ≤ (m : ℝ) * ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s)
          (fun u ↦ perronLeftVec (partProp sizes) i * magOfState sizes u i) :=
        vecVar_sum_le_card_mul_sum hμ _
    _ ≤ (m : ℝ) * ∑ i : Fin m,
          vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg m)
        rw [vecVar_const_mul]
        have hai_le : perronLeftVec (partProp sizes) i ≤ 1 :=
          (le_perronLeftMax hm (partProp sizes) i).trans (perronLeftMax_le_one hm hp)
        have hsq_le : perronLeftVec (partProp sizes) i ^ 2 ≤ 1 := by
          nlinarith [perronLeftVec_pos hp i]
        exact (mul_le_mul_of_nonneg_right hsq_le (vecVar_nonneg (hP.nonneg s) _)).trans_eq
          (one_mul _)

/-- Explicit $4 m^2 / (\upsilon n)$ bound on the variance of $\sum_i a_i S^{(i)}_t$ without
any $(\min_i a_i)^{-2}$ factor. -/
theorem vecVar_pow_magMatrix_sum_perronLeftVec_mul_le_div {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (s : MagState sizes) (t : ℕ) :
    vecVar ((magMatrix sizes β ^ t) s)
        (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i) ≤
      4 * (m : ℝ) ^ 2 / (upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hP := (isStochasticMatrix_magMatrix hn β).pow t
  have hμ : IsProbDist ((magMatrix sizes β ^ t) s) := ⟨hP.nonneg s, hP.row_sum s⟩
  have hamax_sq : perronLeftMax hm (partProp sizes) ^ 2 ≤ 1 := by
    have hle := perronLeftMax_le_one hm hp
    have hpos_max := perronLeftMax_pos hm hp
    nlinarith
  calc vecVar ((magMatrix sizes β ^ t) s)
          (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i)
      ≤ (m : ℝ) * vecL2Var ((magMatrix sizes β ^ t) s)
          (fun u i ↦ perronLeftVec (partProp sizes) i * magOfState sizes u i) := by
        rw [vecL2Var_def]
        exact vecVar_sum_le_card_mul_sum hμ _
    _ ≤ (m : ℝ) * (4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
          (upsilon (partProp sizes) β * (totalVertices sizes : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (vecL2Var_pow_magMatrix_perronLeftVec_mul_le hm hpos hβ hυ s t) (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * (4 * (m : ℝ) * 1 /
          (upsilon (partProp sizes) β * (totalVertices sizes : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
          (Nat.cast_nonneg m)
        exact mul_le_mul_of_nonneg_left hamax_sq (by positivity)
    _ = 4 * (m : ℝ) ^ 2 / (upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by ring

end MagVarianceBound

end Papers.arxiv_2102_05279
