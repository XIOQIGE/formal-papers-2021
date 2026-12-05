module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06920.CoveringHelpers
public import Papers.arxiv_2109_06920.CriticalCovering
public import Papers.arxiv_2109_06920.SingularLoci

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2109_06920.SigmaJacobian

/-!
# Source Discrepancy Counterexamples

Explicit counterexamples on canonical slice-regular, biquaternionic, and $\mathbb{C}^4$ carriers
satisfying all standing hypotheses of A. Altavilla and S. Mongodi, *Slice regular functions as
covering maps and global $\star$-roots* (`arXiv:2109.06920`):

1. **Corollary 3.3 (`\label{cor_mult}`)**: omitting $\mathrm{Im}(z) \ne 0$ fails at real points;
   the identity slice regular function $f(q) = q$ has invertible real Fréchet derivative at
   $q = 0 = \pi(0, i)$, whereas $\Phi_{f(0)} \circ F(z) = z^2$ has analytic vanishing order $2 > 1$
   at $z = 0$ (`erratum_cor_mult_counterexample`).
2. **Lemma 4.1 (`\label{lmm_jacobianpower}`)**: omitting the exponent $(k - 1)$ on $N(z)^2$ in
   $k^2 N(z)^2 [p_1^{k-1}(z_0, \underline{z}^2)]^2$ fails for $k = 3$ both at $z = (2, 0, 0, 0)$
   and inside $\Omega_3$ at $z = (2, 1, 0, 0)$ (`erratum_lmm_jacobianpower_counterexample`,
   `erratum_lmm_jacobianpower_omegaPaperK_counterexample`).
3. **Remark 4.2**: writing $-\|p\|^2 + \|q\|^2 = 1$ instead of $\|p\|^2 - \|q\|^2 = 1$ for
   $p + \sqrt{-1}\,q \in \mathcal{S}$ fails at $p = i$, $q = 0$
   (`erratum_remark_complexUnitSphere_sign_counterexample`).
4. **Codomain $\Omega$ and domain $\Omega_k$ in Sections 4--6**:
   - $\sigma_k(\Omega_k) \not\subseteq \Omega$ for $k = 2$ at $(1, 1, 0, 0)$ and for odd $k = 3$ at
     $(\sqrt{3}, 1, 0, 0)$ (`erratum_sigmaMap_not_mapsTo_omegaPaper_even`,
     `erratum_sigmaMap_not_mapsTo_omegaPaper_odd`, `erratum_sigmaMap_not_mapsTo_omegaPaper`);
   - for $g(q) = q^2$ on $\mathbb{H}$, $i \in \mathbb{H} \setminus C(g)$ yet its real-coordinate
     embedding $(0, 1, 0, 0)$ misses $\Omega$ (`erratum_real_pow_codomain_misses_pure_imag`);
   - for $k = 3$ and $\eta = e^{2\pi i / 3} \in U_3$, the lifted deck rotation $A_\eta$ does not
     preserve $\rho^{-1}(\Omega_3)$ (`erratum_rotAction_not_preserving_omegaPaper`).
5. **Remark 4.4 bullet 3 (`\label{remomegaslice}`) and Remark 4.5**:
   - constant $f \equiv 1$ has $f^{\mathsf{s}} = 1 \ne 0$ and $f_0 = 1 \ne 0$ yet
     $\phi(F(z)) \notin \Omega$ (`erratum_remomegaslice_bullet3_counterexample`);
   - $\sigma_2$ on $V_{-1}$ and $V_\infty$ carries factors $2^{k-1} = 2$ and $k = 2$, refuting
     $\sigma_k(z_0, \underline{z}) = z_0^{k-1}(z_0, \underline{z})$
     (`erratum_rem_V_neg_one_factor_counterexample`, `erratum_rem_V_inf_factor_counterexample`).
6. **Example 5.2 (`\label{exsubdolo}`, v1 vs. v2) and Example 6.2**:
   - in arXiv v2 (`main_revised__2_.tex:1290`), Example 5.2 includes the factor $\sqrt{2}/2$ in
     $R(q) = \frac{\sqrt{2}}{2}[q(1 + k) - i + j]$; `erratum_exsubdolo_missing_sqrt2_factor`
     verifies that the scaled $g_1^{\mathrm{norm}}$ satisfies $(g_1^{\mathrm{norm}})^{\star 2} = f$
     while the unscaled $R(q)$ from arXiv v1 gives $g_1^{\star 2} = 2 f \ne f$;
   - in Example 6.2 (`main_revised__2_.tex:1455`), at $q = i \in \mathbb{H} \setminus \mathbb{R}$,
     the normalized square root $g_1$ satisfies $g_1(i) = 0 \in \mathbb{R}$ (so
     $\mathcal{J}(g_1(i))$ degenerates) even though $(g_1)_v^{\mathsf{s}}(i) = 1/2 \ne 0$ and
     $(g_1)_v(i) \ne 0$ (`erratum_ex62_sliceJ_composition_witness`).

## Source correspondence

`main_revised__2_.tex` (lines 565, 717, 779, 844, 900, 992--994, 1264--1290, 1455). All proofs use
standard Lean axioms.
-/

public section

open Function Matrix Set
open scoped Quaternion Real RealInnerProductSpace

namespace Papers.arxiv_2109_06920

/-! ### 1. Erratum 1: Corollary 3.3 (`\label{cor_mult}`) at real points -/

section ErratumCorMult

/-- Stem function $F_{\mathrm{id}}(z) = z \cdot 1 = \langle z, 0, 0, 0 \rangle$ inducing the
identity slice regular function $f(q) = q$ on $\mathbb{H}$. -/
def idStem (z : ℂ) : ℍ[ℂ] :=
  (z : ℍ[ℂ])

/-- Definitional unfolding of `idStem`. -/
theorem idStem_def : idStem = fun z : ℂ ↦ (z : ℍ[ℂ]) := by rfl

@[simp, grind =]
theorem idStem_apply (z : ℂ) : idStem z = (z : ℍ[ℂ]) := by rfl

/-- `idStem` is a stem function on `Set.univ`. -/
theorem isStemFunction_idStem : IsStemFunction Set.univ idStem := fun z _ ↦ by
  ext <;> simp

/-- `idStem` is a holomorphic stem function on `Set.univ`. -/
theorem isHolomorphicStem_idStem : IsHolomorphicStem Set.univ idStem := by
  rw [isHolomorphicStem_iff, differentiableOn_pi]
  intro m
  fin_cases m
  · change DifferentiableOn ℂ (fun z : ℂ ↦ z) Set.univ
    exact differentiableOn_id
  · simp [phiLinearEquiv_apply_one]
  · simp [phiLinearEquiv_apply_two]
  · simp [phiLinearEquiv_apply_three]

/-- The slice function induced by `idStem` is the identity map on $\mathbb{H}$. -/
@[simp]
theorem induceSlice_idStem (q : ℍ) : induceSlice idStem q = q := by
  by_cases hq : ‖q.im‖ = 0
  · have him : q.im = 0 := norm_eq_zero.mp hq
    conv_rhs => rw [← Quaternion.re_add_im q, him, add_zero]
    simp [induceSlice_def, hq]
  · rw [induceSlice_def, idStem_apply, Quaternion.realPart_coe, Quaternion.imagPart_coe,
      Quaternion.mul_coe_eq_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, Quaternion.re_add_im]

/-- Counterexample to the literal real-point case of Corollary 3.3 (`main_revised__2_.tex` line
565):
for $F = \mathrm{idStem}$ on $U_0 = \mathbb{C}$, $z = 0$, and $I = i \in \mathbb{S}$, the induced
slice regular function $f(q) = q$ has invertible real differential at $q = \pi(0, i) = 0$, yet
$\Phi_{f(0)} \circ F(z) = z^2$ has analytic vanishing order $2 > 1$ (and zero complex derivative)
at $z = 0$. -/
theorem erratum_cor_mult_counterexample :
    let U₀ : Set ℂ := Set.univ
    let z : ℂ := 0
    let I : ℍ := ⟨0, 1, 0, 0⟩
    IsOpen U₀ ∧
      IsConjSymmetric U₀ ∧
      IsStemFunction U₀ idStem ∧
      IsHolomorphicStem U₀ idStem ∧
      z ∈ U₀ ∧
      I ∈ Quaternion.imaginaryUnitSphere ∧
      (∀ q : ℍ, induceSlice idStem q = q) ∧
      (fderiv ℝ (induceSlice idStem) (sliceEvalC z I)).IsInvertible ∧
      (fun ζ : ℂ ↦ phiZq (induceSlice idStem (sliceEvalC z I)) (idStem ζ)) = (fun ζ : ℂ ↦ ζ ^ 2) ∧
      analyticOrderAt (fun ζ : ℂ ↦ phiZq (induceSlice idStem (sliceEvalC z I)) (idStem ζ)) z = 2 ∧
      (1 : ℕ∞) <
        analyticOrderAt (fun ζ : ℂ ↦ phiZq (induceSlice idStem (sliceEvalC z I)) (idStem ζ)) z ∧
      deriv (fun ζ : ℂ ↦ phiZq (induceSlice idStem (sliceEvalC z I)) (idStem ζ)) z = 0 := by
  intro U₀ z I
  have hsym : IsConjSymmetric U₀ := fun _ _ ↦ trivial
  have hI : I ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  have hq0 : sliceEvalC z I = 0 := by simp [z]
  have hind : induceSlice idStem = id := funext induceSlice_idStem
  have hinv : (fderiv ℝ (induceSlice idStem) (sliceEvalC z I)).IsInvertible := by
    rw [hind, hq0, (hasFDerivAt_id (0 : ℍ)).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℍ, rfl⟩
  have hphi : (fun ζ : ℂ ↦ phiZq (induceSlice idStem (sliceEvalC z I)) (idStem ζ)) =
      fun ζ : ℂ ↦ ζ ^ 2 := by
    funext ζ
    rw [hq0, induceSlice_idStem, phiZq_apply, Fin.sum_univ_four]
    simp [idStem_apply]
  have hord : analyticOrderAt (fun ζ : ℂ ↦ ζ ^ 2) (0 : ℂ) = 2 := by
    have h := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := 2)
    have hfun : ((· - (0 : ℂ)) ^ 2) = fun ζ : ℂ ↦ ζ ^ 2 := by funext ζ; simp
    rwa [hfun] at h
  refine ⟨isOpen_univ, hsym, isStemFunction_idStem, isHolomorphicStem_idStem, trivial, hI,
    induceSlice_idStem, hinv, hphi, ?_, ?_, ?_⟩
  · rw [hphi]; exact hord
  · rw [hphi, hord]; norm_num
  · rw [hphi]
    simp [z]

end ErratumCorMult

/-! ### 2. Erratum 2: Lemma 4.1 (`\label{lmm_jacobianpower}`) exponent on $N(z)^2$ -/

section ErratumJacobian

/-- Counterexample to the literal exponent in Lemma 4.1 (`main_revised__2_.tex` lines 717 and
779) at $k = 3$
and $z = (2, 0, 0, 0)$: $\det D\sigma_3(z) = 20736$, whereas the formula
$k^2 N(z)^2 [p_1^{k-1}(z_0, \underline{z}^2)]^2$ evaluates to $5184 \ne 20736$. -/
theorem erratum_lmm_jacobianpower_counterexample :
    let k : ℕ := 3
    let z : Fin 4 → ℂ := ![2, 0, 0, 0]
    LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) = 20736 ∧
      (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 = 5184 ∧
      LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) ≠
        (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 := by
  intro k z
  have hv : vecSq z = 0 := by simp [z, vecSq_def]
  have hq : quadNormSq z = 4 := by norm_num [z, quadNormSq_def, hv]
  have hp1 : p1Poly 3 (z 0) (vecSq z) = 12 := by
    rw [hv, p1Poly_zero_right (by omega : 1 ≤ 3)]
    norm_num [z]
  have hdet : LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) = 20736 := by
    rw [det_fderiv_sigmaMap (by omega : 1 ≤ k) z]
    dsimp only [k]
    rw [hq, hp1]
    norm_num
  have hrhs : (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 = 5184 := by
    dsimp only [k]
    rw [hq, hp1]
    norm_num
  exact ⟨hdet, hrhs, by rw [hdet, hrhs]; norm_num⟩

/-- Counterexample to the literal exponent in Lemma 4.1 inside the covering domain $\Omega_3$:
at $z = (2, 1, 0, 0) \in \Omega_3$, $\det D\sigma_3(z) = 27225 \ne 5445$. -/
theorem erratum_lmm_jacobianpower_omegaPaperK_counterexample :
    let k : ℕ := 3
    let z : Fin 4 → ℂ := ![2, 1, 0, 0]
    z ∈ omegaPaperK k ∧
      LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) = 27225 ∧
      (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 = 5445 ∧
      LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) ≠
        (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 := by
  intro k z
  have hv : vecSq z = 1 := by norm_num [z, vecSq_def]
  have hq : quadNormSq z = 5 := by norm_num [z, quadNormSq_def, hv]
  have hp1 : p1Poly 3 (z 0) (vecSq z) = 11 := by
    norm_num [z, hv, p1Poly_succ, p0Poly_succ]
  have hz : z ∈ omegaPaperK k := by
    rw [mem_omegaPaperK_iff, mem_omegaPrimeK_iff, mem_omegaPaper_iff]
    dsimp only [k]
    rw [hp1, hv, hq]
    norm_num [z]
  have hdet : LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) = 27225 := by
    rw [det_fderiv_sigmaMap (by omega : 1 ≤ k) z]
    dsimp only [k]
    rw [hq, hp1]
    norm_num
  have hrhs : (k : ℂ) ^ 2 * quadNormSq z * p1Poly k (z 0) (vecSq z) ^ 2 = 5445 := by
    dsimp only [k]
    rw [hq, hp1]
    norm_num
  exact ⟨hz, hdet, hrhs, by rw [hdet, hrhs]; norm_num⟩

end ErratumJacobian

/-! ### 3. Erratum 3: Remark 4.2 sign in the real/imaginary norm equation for $\mathcal{S}$ -/

section ErratumComplexUnitSphere

/-- Counterexample to the sign in Remark 4.2 (`main_revised__2_.tex` line 844): for $p = i \in
\mathbb{H}$ and
$q = 0 \in \mathbb{H}$, both $p$ and $q$ are pure imaginary and $p + \sqrt{-1}\,q \in \mathcal{S}$
with $\langle p, q \rangle = 0$ and $\|p\|^2 - \|q\|^2 = 1$, whereas
$-\|p\|^2 + \|q\|^2 = -1 \ne 1$. -/
theorem erratum_remark_complexUnitSphere_sign_counterexample :
    let p : ℍ := ⟨0, 1, 0, 0⟩
    let q : ℍ := 0
    p.re = 0 ∧
      q.re = 0 ∧
      phiLinearEquiv (Quaternion.toComplex p + Complex.I • Quaternion.toComplex q) ∈
        complexUnitSphere ∧
      ⟪p, q⟫ = 0 ∧
      ‖p‖ ^ 2 - ‖q‖ ^ 2 = 1 ∧
      -‖p‖ ^ 2 + ‖q‖ ^ 2 = -1 ∧
      -‖p‖ ^ 2 + ‖q‖ ^ 2 ≠ 1 := by
  intro p q
  have hp_re : p.re = 0 := rfl
  have hq_re : q.re = 0 := rfl
  have hp_norm : ‖p‖ = 1 :=
    Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere
  have hq_norm : ‖q‖ = 0 := norm_zero
  have hmem : phiLinearEquiv (Quaternion.toComplex p + Complex.I • Quaternion.toComplex q) ∈
      complexUnitSphere := by
    rw [mem_complexUnitSphere_iff_norm_sq_sub_and_inner hp_re hq_re, hp_norm, hq_norm]
    simp [q]
  refine ⟨hp_re, hq_re, hmem, by simp [q], ?_, ?_, ?_⟩ <;> norm_num [hp_norm, hq_norm]

end ErratumComplexUnitSphere

/-! ### 4. Erratum 4: Literal domains $\Omega$ and $\Omega_k$ in Sections 4--6 -/

section ErratumOmegaDomains

/-- Even-$k$ counterexample ($k = 2$) showing $\sigma_2(\Omega_2) \not\subseteq \Omega$:
$z = (1, 1, 0, 0) \in \Omega_2$, yet $\sigma_2(z) = (0, 2, 0, 0) \notin \Omega$ because its scalar
coordinate vanishes (while $\sigma_2(z) \in \widetilde{\Omega}$). -/
theorem erratum_sigmaMap_not_mapsTo_omegaPaper_even :
    let z : Fin 4 → ℂ := ![1, 1, 0, 0]
    z ∈ omegaPaperK 2 ∧
      sigmaMap 2 z = ![0, 2, 0, 0] ∧
      sigmaMap 2 z ∈ omegaTilde ∧
      sigmaMap 2 z ∉ omegaPaper := by
  intro z
  have hv : vecSq z = 1 := by norm_num [z, vecSq_def]
  have hq : quadNormSq z = 2 := by norm_num [z, quadNormSq_def, hv]
  have hp0 : p0Poly 2 (z 0) (vecSq z) = 0 := by norm_num [z, hv, p0Poly_succ, p1Poly_succ]
  have hp1 : p1Poly 2 (z 0) (vecSq z) = 2 := by norm_num [z, hv, p1Poly_succ, p0Poly_succ]
  have hz : z ∈ omegaPaperK 2 := by
    rw [mem_omegaPaperK_iff, mem_omegaPrimeK_iff, mem_omegaPaper_iff, hp1, hv, hq]
    norm_num [z]
  have hsig : sigmaMap 2 z = ![0, 2, 0, 0] := by
    ext i
    fin_cases i
    · change sigmaMap 2 z 0 = 0
      rw [sigmaMap_zero_coord, hp0]
    · simpa [sigmaMap_one_coord, z] using hp1
    · simp [sigmaMap_two_coord, z]
    · simp [sigmaMap_three_coord, z]
  have htilde : sigmaMap 2 z ∈ omegaTilde := by
    rw [hsig, mem_omegaTilde_iff]
    norm_num [quadNormSq_def, vecSq_def]
  have hnot : sigmaMap 2 z ∉ omegaPaper := by
    rw [hsig, mem_omegaPaper_iff]
    norm_num
  exact ⟨hz, hsig, htilde, hnot⟩

/-- Odd-$k$ counterexample ($k = 3$) showing $\sigma_3(\Omega_3) \not\subseteq \Omega$:
$z = (\sqrt{3}, 1, 0, 0) \in \Omega_3$, yet $\sigma_3(z) = (0, 8, 0, 0) \notin \Omega$ because its
scalar coordinate vanishes (while $\sigma_3(z) \in \widetilde{\Omega}$). -/
theorem erratum_sigmaMap_not_mapsTo_omegaPaper_odd :
    let z : Fin 4 → ℂ := ![(Real.sqrt 3 : ℂ), 1, 0, 0]
    Odd 3 ∧
      z ∈ omegaPaperK 3 ∧
      sigmaMap 3 z = ![0, 8, 0, 0] ∧
      sigmaMap 3 z ∈ omegaTilde ∧
      sigmaMap 3 z ∉ omegaPaper := by
  intro z
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv : vecSq z = 1 := by norm_num [z, vecSq_def]
  have hq : quadNormSq z = 4 := by
    rw [quadNormSq_def, hv]
    change (Real.sqrt 3 : ℂ) ^ 2 + 1 = 4
    rw [hsq3]; norm_num
  have hp0 : p0Poly 3 (z 0) (vecSq z) = 0 := by
    simp only [z, hv, Matrix.cons_val_zero, p0Poly_succ, p1Poly_succ, p0Poly_zero, p1Poly_zero]
    linear_combination (Real.sqrt 3 : ℂ) * hsq3
  have hp1 : p1Poly 3 (z 0) (vecSq z) = 8 := by
    simp only [z, hv, Matrix.cons_val_zero, p1Poly_succ, p0Poly_succ, p0Poly_zero, p1Poly_zero]
    linear_combination 3 * hsq3
  have hz : z ∈ omegaPaperK 3 := by
    rw [mem_omegaPaperK_iff, mem_omegaPrimeK_iff, mem_omegaPaper_iff, hp1, hv, hq]
    refine ⟨⟨one_ne_zero, by norm_num⟩, one_ne_zero, by norm_num, ?_⟩
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsig : sigmaMap 3 z = ![0, 8, 0, 0] := by
    ext i
    fin_cases i
    · change sigmaMap 3 z 0 = 0
      rw [sigmaMap_zero_coord, hp0]
    · simpa [sigmaMap_one_coord, z] using hp1
    · simp [sigmaMap_two_coord, z]
    · simp [sigmaMap_three_coord, z]
  have htilde : sigmaMap 3 z ∈ omegaTilde := by
    rw [hsig, mem_omegaTilde_iff]
    norm_num [quadNormSq_def, vecSq_def]
  have hnot : sigmaMap 3 z ∉ omegaPaper := by
    rw [hsig, mem_omegaPaper_iff]
    norm_num
  exact ⟨⟨1, rfl⟩, hz, hsig, htilde, hnot⟩

/-- Combined failure of `Set.MapsTo (sigmaMap k) (omegaPaperK k) omegaPaper` for both $k = 2$ and
$k = 3$ (`main_revised__2_.tex`, Proposition 4.3, Theorem 4.4). -/
theorem erratum_sigmaMap_not_mapsTo_omegaPaper :
    ¬ Set.MapsTo (sigmaMap 2) (omegaPaperK 2) omegaPaper ∧
      ¬ Set.MapsTo (sigmaMap 3) (omegaPaperK 3) omegaPaper := by
  obtain ⟨hz2, -, -, hnot2⟩ := erratum_sigmaMap_not_mapsTo_omegaPaper_even
  obtain ⟨-, hz3, -, -, hnot3⟩ := erratum_sigmaMap_not_mapsTo_omegaPaper_odd
  exact ⟨fun h ↦ hnot2 (h hz2), fun h ↦ hnot3 (h hz3)⟩

/-- Counterexample to the proof step $\mathbb{H} \setminus C(g) = h(\mathbb{R}^4 \cap \Omega)$ in
Theorem 5.4 (`main_revised__2_.tex`) for $g(q) = q^2$:
$g$ is induced by `stemPow idStem 2` on $U_0 = \mathbb{C}$, the pure imaginary unit
$q_0 = i \in \mathbb{H}$ is a regular value ($q_0 \notin C(g)$), yet its real-coordinate vector
$\phi(q_0) = (0, 1, 0, 0)$ does not lie in $\Omega$ (whereas it does lie in $\widetilde{\Omega}$).
-/
theorem erratum_real_pow_codomain_misses_pure_imag :
    let F₂ : ℂ → ℍ[ℂ] := stemPow idStem 2
    let g : ℍ → ℍ := fun q ↦ q ^ 2
    let q₀ : ℍ := ⟨0, 1, 0, 0⟩
    IsStemFunction Set.univ F₂ ∧
      IsHolomorphicStem Set.univ F₂ ∧
      induceSlice F₂ = g ∧
      q₀ ∉ criticalValues Set.univ g ∧
      phiLinearEquiv (Quaternion.toComplex q₀) ∈ omegaTilde ∧
      phiLinearEquiv (Quaternion.toComplex q₀) ∉ omegaPaper := by
  intro F₂ g q₀
  have hsym : IsConjSymmetric (Set.univ : Set ℂ) := fun _ _ ↦ trivial
  have hF₂ : IsStemFunction Set.univ F₂ := isStemFunction_stemPow isStemFunction_idStem 2
  have hhol₂ : IsHolomorphicStem Set.univ F₂ :=
    isHolomorphicStem_stemPow isHolomorphicStem_idStem 2
  have hax : axialDomain (Set.univ : Set ℂ) = Set.univ := by
    ext q
    simp only [mem_univ, iff_true]
    exact (mem_axialDomain_iff_re_norm_im hsym).mpr trivial
  have hind : induceSlice F₂ = g := by
    funext q
    obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
    set z : ℂ := ⟨q.re, ‖q.im‖⟩
    have hq_eval : sliceEvalC z I = q := by simpa [sliceEvalC_eq_sliceEmbed, z] using hIq
    rw [← hq_eval, induceSlice_sliceEvalC hF₂ (mem_univ z) hI]
    change biquatEval ((z : ℍ[ℂ]) ^ 2) I = sliceEvalC z I ^ 2
    rw [← Quaternion.coe_pow, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed,
      sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_pow hI]
  have hnot_crit : q₀ ∉ criticalValues Set.univ g := by
    intro hcrit
    rw [mem_criticalValues_iff] at hcrit
    rcases hcrit with ⟨q, hqcrit, hgq⟩
    rw [mem_criticalPoints_iff] at hqcrit
    rcases hqcrit with ⟨hqU, hsing⟩
    rw [← hind] at hsing
    by_cases hqim : q.im = 0
    · have hq_eq : q = (q.re : ℍ) := by
        conv_lhs => rw [← Quaternion.re_add_im q, hqim, add_zero]
      have hsq : q ^ 2 = ((q.re ^ 2 : ℝ) : ℍ) := by
        conv_lhs => rw [hq_eq]
        rw [sq, ← Quaternion.coe_mul, ← sq]
      have himI := congrArg QuaternionAlgebra.imI (hsq.symm.trans hgq)
      have h0 : (((q.re ^ 2 : ℝ) : ℍ)).imI = 0 := Quaternion.imI_coe (q.re ^ 2)
      rw [h0] at himI
      norm_num [q₀] at himI
    · obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
      set z : ℂ := ⟨q.re, ‖q.im‖⟩
      have hzim : z.im ≠ 0 := by simp [z, hqim]
      have hq_eval : sliceEvalC z I = q := by simpa [sliceEvalC_eq_sliceEmbed, z] using hIq
      rw [← hq_eval] at hsing
      have hF₂_z : F₂ z = (z ^ 2 : ℂ) := by
        rw [show F₂ z = (z : ℍ[ℂ]) ^ 2 from rfl, Quaternion.coe_pow]
      have hF₂_im : (F₂ z).imagPart = (2 * q.re * ‖q.im‖) • (1 : ℍ) := by
        rw [hF₂_z, Quaternion.imagPart_coe]
        ext <;> simp [z, sq]
        ring
      have hre_ne : q.re ≠ 0 := by
        intro hre0
        have hqp : q.re = 0 := hre0
        have hpur : q.im = q := by ext <;> simp [hqp]
        have hsq : q ^ 2 = -(q.normSq : ℍ) := by simpa only [hpur] using Quaternion.im_sq q
        have himI := congrArg QuaternionAlgebra.imI (hsq.symm.trans hgq)
        simp [q₀] at himI
      have hB_ne : (F₂ z).imagPart ≠ 0 := by
        rw [hF₂_im]
        exact smul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hre_ne)
          (norm_ne_zero_iff.mpr hqim)) one_ne_zero
      have hderiv_z : stemDeriv F₂ z = ((2 * z : ℂ) : ℍ[ℂ]) := by
        have hF₂_phi : (fun w : ℂ ↦ phiLinearEquiv (F₂ w)) = fun w : ℂ ↦ ![w ^ 2, 0, 0, 0] := by
          funext w
          have hw : F₂ w = ((w ^ 2 : ℂ) : ℍ[ℂ]) := by
            rw [show F₂ w = (w : ℍ[ℂ]) ^ 2 from rfl, Quaternion.coe_pow]
          ext m; fin_cases m
          · change (F₂ w).re = w ^ 2; rw [hw, Quaternion.re_coe]
          · change (F₂ w).imI = 0; rw [hw, Quaternion.imI_coe]
          · change (F₂ w).imJ = 0; rw [hw, Quaternion.imJ_coe]
          · change (F₂ w).imK = 0; rw [hw, Quaternion.imK_coe]
        have hhd : HasDerivAt (fun w : ℂ ↦ phiLinearEquiv (F₂ w)) ![2 * z, 0, 0, 0] z := by
          rw [hF₂_phi]
          refine hasDerivAt_iff_hasFDerivAt.mpr ?_
          have hL : ContinuousLinearMap.toSpanSingleton ℂ (![2 * z, 0, 0, 0] : Fin 4 → ℂ) =
              ContinuousLinearMap.pi fun m : Fin 4 ↦
                ContinuousLinearMap.toSpanSingleton ℂ ((![2 * z, 0, 0, 0] : Fin 4 → ℂ) m) := by
            ext m; simp
          rw [hL, hasFDerivAt_pi]
          intro m
          fin_cases m
          · simpa [hasDerivAt_iff_hasFDerivAt] using (hasDerivAt_pow 2 z).hasFDerivAt
          · simpa [hasDerivAt_iff_hasFDerivAt] using (hasDerivAt_const z (0 : ℂ)).hasFDerivAt
          · simpa [hasDerivAt_iff_hasFDerivAt] using (hasDerivAt_const z (0 : ℂ)).hasFDerivAt
          · simpa [hasDerivAt_iff_hasFDerivAt] using (hasDerivAt_const z (0 : ℂ)).hasFDerivAt
        rw [stemDeriv_def, hhd.deriv]
        ext <;> simp
      have hsing_iff := (not_isInvertible_fderiv_induceSlice_iff isOpen_univ hsym hF₂ hhol₂
        (mem_univ z) hzim hI).mp hsing
      rcases hsing_iff with hB0 | hd0 | ⟨-, hanti⟩
      · exact hB_ne hB0
      · rw [hderiv_z] at hd0
        have hz0 : (2 : ℂ) * z = 0 := by simpa using congrArg QuaternionAlgebra.re hd0
        exact hzim (by rw [(mul_eq_zero.mp hz0).resolve_left two_ne_zero, Complex.zero_im])
      · rw [hderiv_z, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed, hF₂_im] at hanti
        set c : ℝ := 2 * q.re * ‖q.im‖
        have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hre_ne) (norm_ne_zero_iff.mpr hqim)
        have hinv_one : (c • (1 : ℍ))⁻¹ = c⁻¹ • (1 : ℍ) := by
          apply inv_eq_of_mul_eq_one_right
          rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]
        rw [hinv_one, mul_smul_comm, mul_one] at hanti
        have hre_anti := ((mem_antiCommSubspace_iff_re_and_inner hI _).mp hanti).1
        rw [Quaternion.re_smul, Quaternion.re_sliceEmbed hI] at hre_anti
        have hre_eq : c⁻¹ * (2 * q.re) = 0 := by
          simpa [z] using hre_anti
        rcases mul_eq_zero.mp hre_eq with hcinv | h2re
        · exact inv_ne_zero hc hcinv
        · exact hre_ne ((mul_eq_zero.mp h2re).resolve_left two_ne_zero)
  have htilde : phiLinearEquiv (Quaternion.toComplex q₀) ∈ omegaTilde := by
    rw [mem_omegaTilde_iff]
    norm_num [q₀, vecSq_def, quadNormSq_def]
  have hnot_paper : phiLinearEquiv (Quaternion.toComplex q₀) ∉ omegaPaper := by
    rw [mem_omegaPaper_iff]
    simp [q₀]
  exact ⟨hF₂, hhol₂, hind, hnot_crit, htilde, hnot_paper⟩

/-- Counterexample showing that for odd $k = 3$ and the primitive cube root of unity
$\eta = e^{2\pi i / 3}$, the rotation $A_\eta$ from Proposition 6.2 (`main_revised__2_.tex`)
does not
preserve the paper's literal lifted domain $W_3 = \rho^{-1}(\Omega_3)$ (whereas it does preserve
$\widetilde{W}_3 = \rho^{-1}(\widetilde{\Omega}_3)$): for $u = (-\sqrt{3}, 1)$ and
$s = e_1 \in \mathcal{S}$, $(u, s) \in \rho^{-1}(\Omega_3)$, yet $(A_\eta u, s)$ has first
coordinate $0$ and therefore leaves $\rho^{-1}(\Omega_3)$. -/
theorem erratum_rotAction_not_preserving_omegaPaper :
    let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let p : (Fin 2 → ℂ) × ↥complexUnitSphere :=
      (![-(Real.sqrt 3 : ℂ), 1], ⟨![(0 : ℂ), 1, 0, 0], e1_mem_complexUnitSphere⟩)
    η ^ 3 = 1 ∧
      η ≠ 1 ∧
      rhoMap p ∈ omegaPaperK 3 ∧
      rhoMap (rotMat η *ᵥ p.1, p.2) ∈ omegaTildeK 3 ∧
      rhoMap (rotMat η *ᵥ p.1, p.2) ∉ omegaPaperK 3 := by
  intro η p
  have hη_alg : η = (-1 / 2 : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : η = Complex.cos (((2 * Real.pi / 3 : ℝ) : ℂ)) +
        Complex.sin (((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
      have harg :
          (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) = _
      rw [harg]
      exact Complex.exp_mul_I _
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have hη_re : η.re = -1 / 2 := by
    rw [hη_alg]; simp
  have hη_im : η.im = Real.sqrt 3 / 2 := by
    rw [hη_alg]; simp
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hη3 : η ^ 3 = 1 := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hη_ne : η ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    rw [hη_re] at hre
    norm_num at hre
  have hp_rho : rhoMap p = ![-(Real.sqrt 3 : ℂ), 1, 0, 0] := by
    ext i; fin_cases i <;> simp [p]
  have hp_mem : rhoMap p ∈ omegaPaperK 3 := by
    rw [hp_rho, mem_omegaPaperK_iff, mem_omegaPrimeK_iff, mem_omegaPaper_iff]
    have hv : vecSq ![-(Real.sqrt 3 : ℂ), 1, 0, 0] = 1 := by norm_num [vecSq_def]
    have hq : quadNormSq ![-(Real.sqrt 3 : ℂ), 1, 0, 0] = 4 := by
      rw [quadNormSq_def, hv]
      change (-(Real.sqrt 3 : ℂ)) ^ 2 + 1 = 4
      rw [neg_sq, hsq3]; norm_num
    have hp1 : p1Poly 3 (-(Real.sqrt 3 : ℂ)) 1 = 8 := by
      simp only [p1Poly_succ, p0Poly_succ, p0Poly_zero, p1Poly_zero]
      linear_combination 3 * hsq3
    rw [hv, hq]
    simp only [Matrix.cons_val_zero, hp1]
    refine ⟨⟨one_ne_zero, by norm_num⟩, one_ne_zero, by norm_num, neg_ne_zero.mpr ?_⟩
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrot0 : (rotMat η *ᵥ p.1) 0 = 0 := by
    rw [rotMat_mulVec_zero, hη_re, hη_im]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hrot1 : (rotMat η *ᵥ p.1) 1 = -2 := by
    rw [rotMat_mulVec_one, hη_re, hη_im]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination -hsq3 / 2
  have hrot_rho : rhoMap (rotMat η *ᵥ p.1, p.2) = ![0, -2, 0, 0] := by
    ext i; fin_cases i <;> simp [p, hrot0, hrot1]
  have htilde : rhoMap (rotMat η *ᵥ p.1, p.2) ∈ omegaTildeK 3 := by
    rw [hrot_rho, mem_omegaTildeK_iff]
    norm_num [vecSq_def, quadNormSq_def, p1Poly_succ, p0Poly_succ]
  have hnot_paper : rhoMap (rotMat η *ᵥ p.1, p.2) ∉ omegaPaperK 3 := by
    rw [hrot_rho, mem_omegaPaperK_iff, mem_omegaPaper_iff]
    norm_num
  exact ⟨hη3, hη_ne, hp_mem, htilde, hnot_paper⟩

end ErratumOmegaDomains

/-! ### 5. Erratum 5: Remark 4.4 bullet 3 (`\label{remomegaslice}`) and Remark 4.5 -/

section ErratumRemarksSection4

/-- Counterexample to the literal characterization in Remark 4.4 bullet 3
(`main_revised__2_.tex` line 900):
for the constant slice regular function $f \equiv 1$ (`F = fun _ ↦ 1`), at $z = 0$ and $I = i$,
$f^{\mathsf{s}}(\pi(0, i)) \ne 0$ and $f_0(\pi(0, i)) \ne 0$, yet $\phi(F(0)) \notin \Omega$
because $f_v^{\mathsf{s}}(\pi(0, i)) = 0$. -/
theorem erratum_remomegaslice_bullet3_counterexample :
    let F : ℂ → ℍ[ℂ] := fun _ ↦ 1
    let I : ℍ := ⟨0, 1, 0, 0⟩
    IsStemFunction Set.univ F ∧
      IsHolomorphicStem Set.univ F ∧
      I ∈ Quaternion.imaginaryUnitSphere ∧
      Quaternion.sliceSymmetrize (induceSlice F) (sliceEvalC 0 I) ≠ 0 ∧
      induceSlice (stemScalarPart F) (sliceEvalC 0 I) ≠ 0 ∧
      phiLinearEquiv (F 0) ∉ omegaPaper := by
  intro F I
  have hI : I ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  obtain ⟨hF, hfs, hf0, hnot⟩ := not_mem_omegaPaper_const_one_witness 0 hI
  exact ⟨hF, isHolomorphicStem_const Set.univ 1, hI, hfs, hf0, hnot⟩

/-- Counterexample to Remark 4.5 on $V_{-1}$ (`main_revised__2_.tex` lines 992--993): at $k = 2$ and
$z = (1, i, 0, 0) \in V_{-1}$, $\sigma_2(z) = 2 z \ne z_0^{2-1} z$. -/
theorem erratum_rem_V_neg_one_factor_counterexample :
    let z : Fin 4 → ℂ := ![1, Complex.I, 0, 0]
    z ∈ locusV (-1) ∧ sigmaMap 2 z = (2 : ℂ) • z ∧ sigmaMap 2 z ≠ (z 0 ^ (2 - 1)) • z :=
  sigmaMap_locusV_neg_one_factor_witness

/-- Counterexample to Remark 4.5 on $V_\infty$ (`main_revised__2_.tex` line 994): at $k = 2$ and
$z = (1, 1, i, 0) \in V_\infty$, $\sigma_2(z) = (1, 2, 2i, 0) \ne z_0^{2-1} z$. -/
theorem erratum_rem_V_inf_factor_counterexample :
    let z : Fin 4 → ℂ := ![1, 1, Complex.I, 0]
    z ∈ locusVInf ∧ sigmaMap 2 z = ![1, 2, 2 * Complex.I, 0] ∧
      sigmaMap 2 z ≠ (z 0 ^ (2 - 1)) • z :=
  sigmaMap_locusVInf_factor_witness

end ErratumRemarksSection4

/-! ### 6. Example 5.2 (`\label{exsubdolo}`, v1 vs. v2) and Example 6.2 -/

section ErratumExamples

/-- Target stem function $F(z) = (z^2, -z, -z, 1)$ of Example 5.2 (`main_revised__2_.tex` line
1260), inducing
$f(q) = q^2 - q(i + j) + k$. -/
def exSubdoloF (z : ℂ) : ℍ[ℂ] :=
  phiLinearEquiv.symm ![z ^ 2, -z, -z, 1]

/-- Definitional unfolding of `exSubdoloF`. -/
theorem exSubdoloF_def :
    exSubdoloF = fun z : ℂ ↦ phiLinearEquiv.symm ![z ^ 2, -z, -z, 1] := by rfl

@[simp, grind =]
theorem exSubdoloF_apply (z : ℂ) : exSubdoloF z = ⟨z ^ 2, -z, -z, 1⟩ := by rfl

/-- `exSubdoloF` is a stem function on `Set.univ`. -/
theorem isStemFunction_exSubdoloF : IsStemFunction Set.univ exSubdoloF := fun z _ ↦ by
  ext <;> simp [sq]

/-- Stem function of $q(1 + k) - i + j$ (the unscaled factor from arXiv v1 Example 5.2, scaled by
$\sqrt{2}/2$ in `main_revised__2_.tex` line 1290), namely
$z \mapsto (z, -1, 1, z)$. -/
def exSubdoloRStem (z : ℂ) : ℍ[ℂ] :=
  ⟨z, -1, 1, z⟩

/-- Definitional unfolding of `exSubdoloRStem`. -/
theorem exSubdoloRStem_def : exSubdoloRStem = fun z : ℂ ↦ (⟨z, -1, 1, z⟩ : ℍ[ℂ]) := by rfl

@[simp, grind =]
theorem exSubdoloRStem_apply (z : ℂ) : exSubdoloRStem z = ⟨z, -1, 1, z⟩ := by rfl

/-- `exSubdoloRStem` is a stem function on `Set.univ`. -/
theorem isStemFunction_exSubdoloRStem : IsStemFunction Set.univ exSubdoloRStem := fun z _ ↦ by
  ext <;> simp

/-- `induceSlice exSubdoloRStem` evaluates to $q(1 + k) - i + j$ for every $q \in \mathbb{H}$. -/
theorem induceSlice_exSubdoloRStem (q : ℍ) :
    induceSlice exSubdoloRStem q =
      q * ((1 : ℍ) + ⟨0, 0, 0, 1⟩) - ⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ := by
  by_cases hq : ‖q.im‖ = 0
  · have him : q.im = 0 := norm_eq_zero.mp hq
    have h1 : q.imI = 0 := by simpa using congrArg QuaternionAlgebra.imI him
    have h2 : q.imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ him
    have h3 : q.imK = 0 := by simpa using congrArg QuaternionAlgebra.imK him
    ext <;> simp [induceSlice_def, hq, h1, h2, h3]
  · have him_norm : (‖q.im‖⁻¹ • q.im) * ⟨‖q.im‖, 0, 0, ‖q.im‖⟩ = q.im * ⟨1, 0, 0, 1⟩ := by
      have hscale : (⟨‖q.im‖, 0, 0, ‖q.im‖⟩ : ℍ) = ‖q.im‖ • ⟨1, 0, 0, 1⟩ := by ext <;> simp
      rw [hscale, smul_mul_smul_comm, inv_mul_cancel₀ hq, one_smul]
    rw [induceSlice_def]
    have hrp : (exSubdoloRStem ⟨q.re, ‖q.im‖⟩).realPart = ⟨q.re, -1, 1, q.re⟩ := by ext <;> simp
    have hip : (exSubdoloRStem ⟨q.re, ‖q.im‖⟩).imagPart = ⟨‖q.im‖, 0, 0, ‖q.im‖⟩ := by
      ext <;> simp
    rw [hrp, hip, him_norm]
    ext <;> simp <;> ring

/-- Unnormalized Peirce stem function corresponding to $-R_0(q) \star \ell_+ + R_0(q) \star \ell_-$
with unscaled $R_0(q) = q(1 + k) - i + j$ (the arXiv v1 formula, corrected in `main_revised__2_.tex`
line 1290 by scaling with $\sqrt{2}/2$):
$z \mapsto (i, i z, i z, -i)$ on $\mathbb{C}^+$ and $(-i, -i z, -i z, i)$ on $\mathbb{C}^-$. -/
noncomputable def exSubdoloRawG1 (z : ℂ) : ℍ[ℂ] :=
  if 0 < z.im then ⟨Complex.I, Complex.I * z, Complex.I * z, -Complex.I⟩
  else if z.im < 0 then ⟨-Complex.I, -Complex.I * z, -Complex.I * z, Complex.I⟩
  else 0

/-- Definitional unfolding of `exSubdoloRawG1`. -/
theorem exSubdoloRawG1_def (z : ℂ) :
    exSubdoloRawG1 z =
      if 0 < z.im then ⟨Complex.I, Complex.I * z, Complex.I * z, -Complex.I⟩
      else if z.im < 0 then ⟨-Complex.I, -Complex.I * z, -Complex.I * z, Complex.I⟩
      else 0 := by rfl

@[simp, grind =]
theorem exSubdoloRawG1_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    exSubdoloRawG1 z = ⟨Complex.I, Complex.I * z, Complex.I * z, -Complex.I⟩ := by
  simp [exSubdoloRawG1_def, hz]

@[simp, grind =]
theorem exSubdoloRawG1_of_im_neg {z : ℂ} (hz : z.im < 0) :
    exSubdoloRawG1 z = ⟨-Complex.I, -Complex.I * z, -Complex.I * z, Complex.I⟩ := by
  have hnp : ¬ 0 < z.im := not_lt.mpr hz.le
  simp [exSubdoloRawG1_def, hnp, hz]

/-- `exSubdoloRawG1` is a stem function on $\mathbb{C} \setminus \mathbb{R}$. -/
theorem isStemFunction_exSubdoloRawG1 :
    IsStemFunction {z : ℂ | z.im ≠ 0} exSubdoloRawG1 := by
  intro z hz
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hspos : 0 < (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    rw [exSubdoloRawG1_of_im_neg hneg, exSubdoloRawG1_of_im_pos hspos]
    ext <;> simp
  · exact absurd hzero hz
  · have hsneg : (star z).im < 0 := by simp only [Complex.star_def, Complex.conj_im]; linarith
    rw [exSubdoloRawG1_of_im_pos hpos, exSubdoloRawG1_of_im_neg hsneg]
    ext <;> simp

/-- Normalized stem function $G_1(z) = \frac{\sqrt{2}}{2} G_1^{\mathrm{raw}}(z)$ matching lines
1264 and 1290 of `main_revised__2_.tex`. -/
noncomputable def exSubdoloNormG1 (z : ℂ) : ℍ[ℂ] :=
  (Real.sqrt 2 / 2 : ℝ) • exSubdoloRawG1 z

/-- Definitional unfolding of `exSubdoloNormG1`. -/
theorem exSubdoloNormG1_def :
    exSubdoloNormG1 = fun z : ℂ ↦ (Real.sqrt 2 / 2 : ℝ) • exSubdoloRawG1 z := by rfl

@[simp, grind =]
theorem exSubdoloNormG1_apply (z : ℂ) :
    exSubdoloNormG1 z = (Real.sqrt 2 / 2 : ℝ) • exSubdoloRawG1 z := by rfl

/-- `exSubdoloNormG1` is a stem function on $\mathbb{C} \setminus \mathbb{R}$. -/
theorem isStemFunction_exSubdoloNormG1 :
    IsStemFunction {z : ℂ | z.im ≠ 0} exSubdoloNormG1 :=
  isStemFunction_exSubdoloRawG1.real_smul (Real.sqrt 2 / 2)

private noncomputable def localStemJ (z : ℂ) : ℍ[ℂ] :=
  if 0 < z.im then (Complex.I : ℍ[ℂ]) else if z.im < 0 then -(Complex.I : ℍ[ℂ]) else 0

private lemma isStemFunction_localStemJ :
    IsStemFunction {z : ℂ | z.im ≠ 0} localStemJ := by
  intro z hz
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hspos : 0 < (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    have hnp : ¬ 0 < z.im := not_lt.mpr hneg.le
    simp only [localStemJ, hspos, ↓reduceIte, hnp, hneg]
    ext <;> simp
  · exact absurd hzero hz
  · have hsneg : (star z).im < 0 := by simp only [Complex.star_def, Complex.conj_im]; linarith
    have hsnp : ¬ 0 < (star z).im := not_lt.mpr hsneg.le
    simp only [localStemJ, hpos, ↓reduceIte, hsnp, hsneg]
    ext <;> simp

private lemma induceSlice_localStemJ {q : ℍ} (hq : q ∈ axialDomain {z : ℂ | z.im ≠ 0}) :
    induceSlice localStemJ q = ‖q.im‖⁻¹ • q.im := by
  have hsym : IsConjSymmetric {z : ℂ | z.im ≠ 0} := fun z hz ↦ by
    change (star z).im ≠ 0; simp only [Complex.star_def, Complex.conj_im, neg_ne_zero]; exact hz
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ {z : ℂ | z.im ≠ 0} :=
    (mem_axialDomain_iff_re_norm_im hsym).mp hq
  have hpos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg q.im) (Ne.symm hz)
  simp [induceSlice_def, localStemJ, hpos]

/-- Comparison of the unscaled Peirce formula (arXiv v1) and the $\sqrt{2}/2$-scaled Peirce
formula in Example 5.2 (`main_revised__2_.tex` lines 1264 and 1290): on $U = \mathbb{H} \setminus
\mathbb{R}$, the unscaled combination $-R_0(q) \star \ell_+ + R_0(q) \star \ell_-$ equals
`induceSlice exSubdoloRawG1`, whose $\star$-square is $2 f$ rather than $f$ (witnessed concretely
at $q = 1 + i$, where $g_1^{\star 2}(1 + i) \ne f(1 + i)$), whereas scaling by $\sqrt{2}/2$ (as in
v2) recovers $(g_1^{\mathrm{norm}})^{\star 2} = f$. -/
theorem erratum_exsubdolo_missing_sqrt2_factor :
    let U₀ : Set ℂ := {z : ℂ | z.im ≠ 0}
    let q₀ : ℍ := ⟨1, 1, 0, 0⟩
    (∀ z ∈ U₀, stemPow exSubdoloRawG1 2 z = (2 : ℝ) • exSubdoloF z) ∧
      (∀ z ∈ U₀, stemPow exSubdoloNormG1 2 z = exSubdoloF z) ∧
      (∀ q ∈ axialDomain U₀,
        induceSlice exSubdoloRawG1 q =
          Quaternion.sliceMul (fun p ↦ -induceSlice exSubdoloRStem p)
            (fun p ↦ (2⁻¹ : ℝ) • ((1 : ℍ) - (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩)) q +
          Quaternion.sliceMul (induceSlice exSubdoloRStem)
            (fun p ↦ (2⁻¹ : ℝ) • ((1 : ℍ) + (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩)) q) ∧
      q₀ ∈ axialDomain U₀ ∧
      sliceStarPow (induceSlice exSubdoloRawG1) 2 q₀ = (2 : ℝ) • induceSlice exSubdoloF q₀ ∧
      sliceStarPow (induceSlice exSubdoloRawG1) 2 q₀ ≠ induceSlice exSubdoloF q₀ ∧
      (∀ q ∈ axialDomain U₀,
        sliceStarPow (induceSlice exSubdoloNormG1) 2 q = induceSlice exSubdoloF q) := by
  intro U₀ q₀
  have hsym : IsConjSymmetric U₀ := fun z hz ↦ by
    change (star z).im ≠ 0; simp only [Complex.star_def, Complex.conj_im, neg_ne_zero]; exact hz
  have hsq_raw : ∀ z ∈ U₀, stemPow exSubdoloRawG1 2 z = (2 : ℝ) • exSubdoloF z := by
    intro z hz
    have hpos_sq : (⟨Complex.I, Complex.I * z, Complex.I * z, -Complex.I⟩ : ℍ[ℂ]) ^ 2 =
        (2 : ℝ) • exSubdoloF z := by
      rw [sq, exSubdoloF_apply]
      ext
      · simp; linear_combination -(2 * z ^ 2) * Complex.I_sq
      · simp; linear_combination (2 * z) * Complex.I_sq
      · simp; linear_combination (2 * z) * Complex.I_sq
      · simp; ring
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · rw [stemPow_apply, exSubdoloRawG1_of_im_neg hneg]
      have hneg_eq : (⟨-Complex.I, -Complex.I * z, -Complex.I * z, Complex.I⟩ : ℍ[ℂ]) =
          -(⟨Complex.I, Complex.I * z, Complex.I * z, -Complex.I⟩ : ℍ[ℂ]) := by
        ext <;> simp
      rw [hneg_eq, neg_sq, hpos_sq]
    · exact absurd hzero hz
    · rw [stemPow_apply, exSubdoloRawG1_of_im_pos hpos, hpos_sq]
  have hsq_norm : ∀ z ∈ U₀, stemPow exSubdoloNormG1 2 z = exSubdoloF z := by
    intro z hz
    have h2 : (Real.sqrt 2 / 2 : ℝ) ^ 2 * 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    calc stemPow exSubdoloNormG1 2 z
        = (Real.sqrt 2 / 2 : ℝ) ^ 2 • stemPow exSubdoloRawG1 2 z := by
          rw [stemPow_apply, stemPow_apply, exSubdoloNormG1_apply, smul_pow]
      _ = ((Real.sqrt 2 / 2 : ℝ) ^ 2 * 2) • exSubdoloF z := by rw [hsq_raw z hz, smul_smul]
      _ = exSubdoloF z := by rw [h2, one_smul]
  let iBiquat : ℍ[ℂ] := Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)
  let Lplus : ℂ → ℍ[ℂ] := fun z ↦ (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - localStemJ z * iBiquat)
  let Lminus : ℂ → ℍ[ℂ] := fun z ↦ (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + localStemJ z * iBiquat)
  have hLplus_stem : IsStemFunction U₀ Lplus := by
    refine IsStemFunction.real_smul (2⁻¹ : ℝ) (IsStemFunction.sub (fun _ _ ↦ by simp) ?_)
    exact isStemFunction_localStemJ.mul (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩)
  have hLminus_stem : IsStemFunction U₀ Lminus := by
    refine IsStemFunction.real_smul (2⁻¹ : ℝ) (IsStemFunction.add (fun _ _ ↦ by simp) ?_)
    exact isStemFunction_localStemJ.mul (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩)
  have hpeirce_stem : ∀ z ∈ U₀,
      exSubdoloRawG1 z =
        stemMul (fun w ↦ -exSubdoloRStem w) Lplus z + stemMul exSubdoloRStem Lminus z := by
    intro z hz
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · have hnp : ¬ 0 < z.im := not_lt.mpr hneg.le
      simp only [exSubdoloRawG1_of_im_neg hneg, stemMul_apply, Lplus, Lminus, localStemJ,
        hnp, hneg, ↓reduceIte, exSubdoloRStem_apply, iBiquat]
      ext <;> simp <;> ring
    · exact absurd hzero hz
    · simp only [exSubdoloRawG1_of_im_pos hpos, stemMul_apply, Lplus, Lminus, localStemJ,
        hpos, ↓reduceIte, exSubdoloRStem_apply, iBiquat]
      ext <;> simp <;> ring
  have hconst_i : ∀ p : ℍ, induceSlice (fun _ : ℂ ↦ iBiquat) p = ⟨0, 1, 0, 0⟩ := fun p ↦ by
    rw [induceSlice_def]; ext <;> simp [iBiquat]
  have hconst_one : ∀ p : ℍ, induceSlice (fun _ : ℂ ↦ (1 : ℍ[ℂ])) p = 1 := fun p ↦ by
    rw [induceSlice_def]; simp
  have hJpres : IsSlicePreservingStem U₀ localStemJ := fun z _ ↦ by
    rw [mem_range_ofId_iff_im_eq_zero]
    simp only [localStemJ]
    split_ifs <;> simp
  have hmulJ : ∀ p ∈ axialDomain U₀,
      induceSlice (fun z ↦ localStemJ z * iBiquat) p = (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩ := by
    intro p hp
    change induceSlice (stemMul localStemJ (fun _ ↦ iBiquat)) p = _
    rw [induceSlice_mul_eq_sliceMul hsym isStemFunction_localStemJ
      (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩) hp,
      sliceMul_eq_mul_of_isSlicePreservingStem_left hsym isStemFunction_localStemJ
        (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩) hJpres hp,
      induceSlice_localStemJ hp, hconst_i p]
  have hLplus_ind : Set.EqOn (induceSlice Lplus)
      (fun p : ℍ ↦ (2⁻¹ : ℝ) • ((1 : ℍ) - (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩))
      (axialDomain U₀) := by
    intro p hp
    change induceSlice (fun z ↦ (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + -(localStemJ z * iBiquat))) p = _
    rw [induceSlice_real_smul, induceSlice_add, induceSlice_neg, hconst_one p, hmulJ p hp,
      ← sub_eq_add_neg]
  have hLminus_ind : Set.EqOn (induceSlice Lminus)
      (fun p : ℍ ↦ (2⁻¹ : ℝ) • ((1 : ℍ) + (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩))
      (axialDomain U₀) := by
    intro p hp
    change induceSlice (fun z ↦ (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + localStemJ z * iBiquat)) p = _
    rw [induceSlice_real_smul, induceSlice_add, hconst_one p, hmulJ p hp]
  have hsliceMul_congr_right {f g₁ g₂ : ℍ → ℍ} (hg : Set.EqOn g₁ g₂ (axialDomain U₀))
      {q : ℍ} (hq : q ∈ axialDomain U₀) :
      Quaternion.sliceMul f g₁ q = Quaternion.sliceMul f g₂ q := by
    by_cases hfq : f q = 0
    · rw [Quaternion.sliceMul_of_eq_zero hfq, Quaternion.sliceMul_of_eq_zero hfq]
    · obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
      set z : ℂ := ⟨q.re, ‖q.im‖⟩
      have hz : z ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
      set a := f q
      set L : ℍ := a⁻¹ * I * a
      have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
      have hL : L ∈ Quaternion.imaginaryUnitSphere := by
        rw [Quaternion.mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one]
        calc L * L = a⁻¹ * (I * (a * a⁻¹) * I) * a := by simp only [L, mul_assoc]
          _ = a⁻¹ * (I * I) * a := by rw [mul_inv_cancel₀ hfq, mul_one, mul_assoc]
          _ = -1 := by rw [hII, mul_neg_one, neg_mul, inv_mul_cancel₀ hfq]
      have hconj : a⁻¹ * q * a = sliceEvalC z L := by
        simpa only [inv_inv, hIq, sliceEvalC_eq_sliceEmbed] using
          Quaternion.conj_sliceEmbed_of_conj_eq (inv_ne_zero hfq) (by rw [inv_inv] :
            a⁻¹ * I * (a⁻¹)⁻¹ = L) z
      have hmem_conj : a⁻¹ * q * a ∈ axialDomain U₀ := ⟨z, hz, L, hL, hconj.symm⟩
      rw [Quaternion.sliceMul_def, Quaternion.sliceMul_def,
        show (f q)⁻¹ * q * f q = a⁻¹ * q * a from rfl, hg hmem_conj]
  have hpeirce_slice : ∀ q ∈ axialDomain U₀,
      induceSlice exSubdoloRawG1 q =
        Quaternion.sliceMul (fun p ↦ -induceSlice exSubdoloRStem p)
          (fun p ↦ (2⁻¹ : ℝ) • ((1 : ℍ) - (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩)) q +
        Quaternion.sliceMul (induceSlice exSubdoloRStem)
          (fun p ↦ (2⁻¹ : ℝ) • ((1 : ℍ) + (‖p.im‖⁻¹ • p.im) * ⟨0, 1, 0, 0⟩)) q := by
    intro q hq
    obtain ⟨z, hz, I, hI, rfl⟩ := hq
    have hq_mem : sliceEvalC z I ∈ axialDomain U₀ := ⟨z, hz, I, hI, rfl⟩
    have hR : IsStemFunction U₀ exSubdoloRStem := isStemFunction_exSubdoloRStem.mono (subset_univ _)
    have hsum_stem : IsStemFunction U₀
        (fun w ↦ stemMul (fun u ↦ -exSubdoloRStem u) Lplus w + stemMul exSubdoloRStem Lminus w) :=
      (isStemFunction_stemMul hR.neg hLplus_stem).add (isStemFunction_stemMul hR hLminus_stem)
    calc induceSlice exSubdoloRawG1 (sliceEvalC z I)
        = biquatEval (exSubdoloRawG1 z) I :=
          induceSlice_sliceEvalC isStemFunction_exSubdoloRawG1 hz hI
      _ = biquatEval (stemMul (fun u ↦ -exSubdoloRStem u) Lplus z +
            stemMul exSubdoloRStem Lminus z) I := by rw [hpeirce_stem z hz]
      _ = induceSlice (fun w ↦ stemMul (fun u ↦ -exSubdoloRStem u) Lplus w +
            stemMul exSubdoloRStem Lminus w) (sliceEvalC z I) :=
          (induceSlice_sliceEvalC hsum_stem hz hI).symm
      _ = Quaternion.sliceMul (induceSlice fun u ↦ -exSubdoloRStem u) (induceSlice Lplus)
            (sliceEvalC z I) +
          Quaternion.sliceMul (induceSlice exSubdoloRStem) (induceSlice Lminus)
            (sliceEvalC z I) := by
          rw [induceSlice_add, induceSlice_mul_eq_sliceMul hsym hR.neg hLplus_stem hq_mem,
            induceSlice_mul_eq_sliceMul hsym hR hLminus_stem hq_mem]
      _ = _ := by
          have hneg_eq : (induceSlice fun u ↦ -exSubdoloRStem u) =
              fun p ↦ -induceSlice exSubdoloRStem p := funext (induceSlice_neg exSubdoloRStem)
          rw [hneg_eq, hsliceMul_congr_right hLplus_ind hq_mem,
            hsliceMul_congr_right hLminus_ind hq_mem]
  have hI₀ : (⟨0, 1, 0, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
    Quaternion.imI_mem_imaginaryUnitSphere
  have hz₀ : (1 + Complex.I) ∈ U₀ := by simp [U₀]
  have hq₀_eq : sliceEvalC (1 + Complex.I) ⟨0, 1, 0, 0⟩ = q₀ := by
    ext <;> simp [q₀]
  have hq₀_mem : q₀ ∈ axialDomain U₀ := ⟨1 + Complex.I, hz₀, ⟨0, 1, 0, 0⟩, hI₀, hq₀_eq⟩
  have hF_U₀ : IsStemFunction U₀ exSubdoloF := isStemFunction_exSubdoloF.mono (subset_univ _)
  have hpow_q₀ : sliceStarPow (induceSlice exSubdoloRawG1) 2 q₀ =
      (2 : ℝ) • induceSlice exSubdoloF q₀ := by
    rw [← induceSlice_pow_eq_sliceStarPow hsym isStemFunction_exSubdoloRawG1 2 hq₀_mem,
      ← hq₀_eq, induceSlice_sliceEvalC (isStemFunction_stemPow isStemFunction_exSubdoloRawG1 2)
        hz₀ hI₀, hsq_raw _ hz₀, biquatEval_smul_real,
      ← induceSlice_sliceEvalC hF_U₀ hz₀ hI₀]
  have hFq₀_ne : induceSlice exSubdoloF q₀ ≠ 0 := by
    rw [← hq₀_eq, induceSlice_sliceEvalC hF_U₀ hz₀ hI₀]
    intro h0
    have himJ := congrArg QuaternionAlgebra.imJ h0
    simp [exSubdoloF_apply, biquatEval_def, sq] at himJ
  have hne_q₀ : sliceStarPow (induceSlice exSubdoloRawG1) 2 q₀ ≠ induceSlice exSubdoloF q₀ := by
    rw [hpow_q₀]
    intro heq
    apply hFq₀_ne
    have hsub : (2 : ℝ) • induceSlice exSubdoloF q₀ - induceSlice exSubdoloF q₀ = 0 :=
      sub_eq_zero.mpr heq
    rwa [two_smul, add_sub_cancel_right] at hsub
  have hpow_norm : ∀ q ∈ axialDomain U₀,
      sliceStarPow (induceSlice exSubdoloNormG1) 2 q = induceSlice exSubdoloF q := by
    intro q hq
    obtain ⟨z, hz, I, hI, rfl⟩ := hq
    have hq_mem : sliceEvalC z I ∈ axialDomain U₀ := ⟨z, hz, I, hI, rfl⟩
    rw [← induceSlice_pow_eq_sliceStarPow hsym isStemFunction_exSubdoloNormG1 2 hq_mem,
      induceSlice_sliceEvalC (isStemFunction_stemPow isStemFunction_exSubdoloNormG1 2) hz hI,
      hsq_norm z hz, induceSlice_sliceEvalC hF_U₀ hz hI]
  exact ⟨hsq_raw, hsq_norm, hpeirce_slice, hq₀_mem, hpow_q₀, hne_q₀, hpow_norm⟩

/-- Witness for the notation discrepancy in Example 6.2 (`main_revised__2_.tex` line 1455):
in $g_3(q) = \mathcal{J}(q) g_1(q) \star \mathcal{J}(g_1(q))$, evaluating the normalized square
root $g_1 = \mathcal{I}(G_1)$ at $q = i = \pi(\sqrt{-1}, i) \in \mathbb{H} \setminus \mathbb{R}$
yields $g_1(i) = 0 \in \mathbb{R}$ (so the pointwise unit-imaginary map $\mathcal{J}$ of Definition
5.6 is undefined on $g_1(i)$ and its totalized value vanishes), whereas the slice-regular vector
symmetrization $(g_1)_v^{\mathsf{s}}(i) = 1/2 \ne 0$ and the normalized vector part
$(g_1)_v(i) \ne 0$ remain non-degenerate. -/
theorem erratum_ex62_sliceJ_composition_witness :
    let U₀ : Set ℂ := {z : ℂ | z.im ≠ 0}
    let q : ℍ := ⟨0, 1, 0, 0⟩
    q ∈ axialDomain U₀ ∧
      q.im ≠ 0 ∧
      induceSlice exSubdoloNormG1 q = 0 ∧
      (induceSlice exSubdoloNormG1 q).im = 0 ∧
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart exSubdoloNormG1)) q = (2⁻¹ : ℝ) • 1 ∧
      induceSlice (stemVecPart exSubdoloNormG1) q ≠ 0 := by
  intro U₀ q
  have hsym : IsConjSymmetric U₀ := fun z hz ↦ by
    change (star z).im ≠ 0; simp only [Complex.star_def, Complex.conj_im, neg_ne_zero]; exact hz
  have hI : q ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  have hz : Complex.I ∈ U₀ := by simp [U₀]
  have hq_eval : sliceEvalC Complex.I q = q := by
    ext <;> simp [q]
  have hq_mem : q ∈ axialDomain U₀ := ⟨Complex.I, hz, q, hI, hq_eval⟩
  have hraw_I : exSubdoloRawG1 Complex.I = ⟨Complex.I, -1, -1, -Complex.I⟩ := by
    rw [exSubdoloRawG1_of_im_pos (by simp : 0 < Complex.I.im), Complex.I_mul_I]
  have hg1_zero : induceSlice exSubdoloNormG1 q = 0 := by
    conv_lhs => rw [← hq_eval]
    rw [induceSlice_sliceEvalC isStemFunction_exSubdoloNormG1 hz hI, exSubdoloNormG1_apply,
      hraw_I, biquatEval_smul_real]
    have hb : biquatEval (⟨Complex.I, -1, -1, -Complex.I⟩ : ℍ[ℂ]) q = 0 := by
      ext <;> simp [biquatEval_def, q]
    rw [hb, smul_zero]
  have hvecSq : vecSq (phiLinearEquiv (exSubdoloNormG1 Complex.I)) = (2⁻¹ : ℝ) := by
    have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hraw_vec : vecSq (phiLinearEquiv (exSubdoloRawG1 Complex.I)) = 1 := by
      rw [hraw_I, vecSq_def]
      simp [phiLinearEquiv_apply_one, phiLinearEquiv_apply_two, phiLinearEquiv_apply_three]
    have hsmul : phiLinearEquiv (exSubdoloNormG1 Complex.I) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • phiLinearEquiv (exSubdoloRawG1 Complex.I) := by
      rw [exSubdoloNormG1_apply]
      have hs : (Real.sqrt 2 / 2 : ℝ) • exSubdoloRawG1 Complex.I =
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) • exSubdoloRawG1 Complex.I :=
        (algebraMap_smul (R := ℝ) (A := ℂ) (Real.sqrt 2 / 2) _).symm
      rw [hs, map_smul]
    rw [hsmul, vecSq_def]
    have hc : ∀ m : Fin 4, (((Real.sqrt 2 / 2 : ℝ) : ℂ) •
        phiLinearEquiv (exSubdoloRawG1 Complex.I)) m =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * phiLinearEquiv (exSubdoloRawG1 Complex.I) m :=
      fun _ ↦ rfl
    rw [hc 1, hc 2, hc 3]
    have hsum : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * phiLinearEquiv (exSubdoloRawG1 Complex.I) 1) ^ 2 +
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * phiLinearEquiv (exSubdoloRawG1 Complex.I) 2) ^ 2 +
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * phiLinearEquiv (exSubdoloRawG1 Complex.I) 3) ^ 2 =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 * vecSq (phiLinearEquiv (exSubdoloRawG1 Complex.I)) := by
      rw [vecSq_def]; ring
    rw [hsum, hraw_vec]
    push_cast
    linear_combination hsq2 / 4
  have hvsym :
      Quaternion.sliceSymmetrize (induceSlice (stemVecPart exSubdoloNormG1)) q = (2⁻¹ : ℝ) • 1 := by
    conv_lhs => rw [← hq_eval]
    rw [sliceSymmetrize_vecPart_sliceEvalC hsym isStemFunction_exSubdoloNormG1 hz hI, hvecSq,
      Quaternion.sliceEmbed_def, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
      ← Quaternion.coe_mul_eq_smul, mul_one]
  have hv_ne : induceSlice (stemVecPart exSubdoloNormG1) q ≠ 0 := by
    intro hv0
    have hsym0 : Quaternion.sliceSymmetrize (induceSlice (stemVecPart exSubdoloNormG1)) q = 0 := by
      rw [Quaternion.sliceSymmetrize_def, Quaternion.sliceMul_of_eq_zero hv0]
    have hhalf : ((2⁻¹ : ℝ) • (1 : ℍ)) = 0 := hvsym.symm.trans hsym0
    have hre := congrArg QuaternionAlgebra.re hhalf
    norm_num at hre
  have hqim_ne : q.im ≠ 0 := by
    intro him0
    have h1 := congrArg QuaternionAlgebra.imI him0
    simp [q] at h1
  exact ⟨hq_mem, hqim_ne, hg1_zero, by simp [hg1_zero], hvsym, hv_ne⟩

end ErratumExamples

end Papers.arxiv_2109_06920
