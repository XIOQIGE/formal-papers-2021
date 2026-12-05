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

public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2109_06920.PowerPolynomials
public import Papers.arxiv_2109_06920.StemFunctions

import PaperLib.Topology.Covering.Permanence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2109_06920.CoveringHelpers
import Papers.arxiv_2109_06920.QPolynomialRoots
import Papers.arxiv_2109_06920.SigmaJacobian
import TauCeti.Topology.Covering.Factorization

/-!
# Complex Imaginary Unit Sphere, Projection $\rho$, and Power Covering Maps

Section 4 (`\label{secpower}`, lines 785--891) of A. Altavilla and S. Mongodi, *Slice regular
functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`):

* Complex imaginary unit sphere $\mathcal{S}$ (`complexUnitSphere`), Remark 4.2 (repaired sign),
  and path-connectedness via deformation retraction onto the real 2-sphere.
* Projection $\rho$ (`rhoMap`), lifted power map $\mathfrak{s}_k$ (`sMapC2`, `sMap`), commutative
  square `rhoMap_sMap`, open domains `omegaPrime`, `omegaPrimeK`, `omegaTilde`, `omegaTildeK`,
  `omegaPaper`, `omegaPaperK`, `omegaPaperPreimageK`, `wPrime`, `wPrimeK`, `wTilde`, `wTildeK`,
  and path-connectedness.
* Double covers `rhoWPrime`, `rhoWTilde`, `rhoWTildeK` (`IsDoubleCover`).
* Proposition 4.3 (`natCard_fiber_sMapWTildeK`, `natCard_fiber_sigmaMapOmegaTildeK`) and
  Theorem 4.4 (`isCoveringMap_sigmaMapOmegaTildeK`, `degree_sigmaMapOmegaTildeK`,
  `isCoveringMap_sMapWTildeK`, `degree_sMapWTildeK`, `isCoveringMap_sigmaMapOmegaPaperPreimageK`).

## Source correspondence

`main.tex` (Section 4, `\label{secpower}`, lines 785--891).

## Formalization notes

1. Remark 4.2 (`main.tex` line 794) writes $-\|p\|^2 + \|q\|^2 = 1$ with inverted signs; the true
   condition is $\|p\|^2 - \|q\|^2 = 1$ and $\langle p, q \rangle = 0$.
2. `main.tex` lines 843--844 define $\Omega$ excluding $z_0 = 0$, but $\sigma_k(\Omega_k)
   \not\subseteq \Omega$. The repaired covering domains are $\widetilde{\Omega} = \Omega'
   \setminus V_{-1}$ and $\widetilde{\Omega}_k = \sigma_k^{-1}(\widetilde{\Omega})$, with
   pullback $\sigma_k^{-1}(\Omega) \to \Omega$.
-/

public section

open Filter Function Set Topology
open scoped Quaternion RealInnerProductSpace

namespace Papers.arxiv_2109_06920

/-! ### 1. The complex imaginary unit sphere $\mathcal{S}$ -/

section ComplexUnitSphere

/-- The complex imaginary unit sphere $\mathcal{S} = \{s \in \mathbb{C}^4 : s_0 = 0,\
\underline{s}^2 = 1\}$. -/
def complexUnitSphere : Set (Fin 4 → ℂ) := {s | s 0 = 0 ∧ vecSq s = 1}

/-- Definitional unfolding of `complexUnitSphere`. -/
theorem complexUnitSphere_def :
    complexUnitSphere = {s : Fin 4 → ℂ | s 0 = 0 ∧ vecSq s = 1} := by rfl

@[simp, grind =]
theorem mem_complexUnitSphere_iff {s : Fin 4 → ℂ} :
    s ∈ complexUnitSphere ↔ s 0 = 0 ∧ vecSq s = 1 := by rfl

/-- Negation preserves `complexUnitSphere`. -/
theorem neg_mem_complexUnitSphere_iff {s : Fin 4 → ℂ} :
    -s ∈ complexUnitSphere ↔ s ∈ complexUnitSphere := by
  simp only [mem_complexUnitSphere_iff, Pi.neg_apply, neg_eq_zero, vecSq_def, neg_sq]

/-- Componentwise complex conjugation preserves `complexUnitSphere`. -/
theorem star_mem_complexUnitSphere_iff {s : Fin 4 → ℂ} :
    star s ∈ complexUnitSphere ↔ s ∈ complexUnitSphere := by
  simp only [mem_complexUnitSphere_iff, Pi.star_apply, star_eq_zero, vecSq_star]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by simpa using congrArg star h, fun h ↦ by simp [h]⟩

/-- The basis vector $e_1 = (0, 1, 0, 0)$ lies in `complexUnitSphere`. -/
theorem e1_mem_complexUnitSphere : (![(0 : ℂ), 1, 0, 0]) ∈ complexUnitSphere := by
  simp [mem_complexUnitSphere_iff, vecSq_def]

/-- `complexUnitSphere` is nonempty. -/
theorem nonempty_complexUnitSphere : complexUnitSphere.Nonempty :=
  ⟨![(0 : ℂ), 1, 0, 0], e1_mem_complexUnitSphere⟩

private lemma continuous_vecSq : Continuous vecSq := by
  rw [show vecSq = fun z : Fin 4 → ℂ ↦ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 from funext vecSq_def]
  exact (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
    ((continuous_apply 3).pow 2)

private lemma continuous_quadNormSq : Continuous quadNormSq := by
  rw [show quadNormSq = fun z : Fin 4 → ℂ ↦ z 0 ^ 2 + vecSq z from funext quadNormSq_def]
  exact ((continuous_apply 0).pow 2).add continuous_vecSq

/-- `complexUnitSphere` is closed in `Fin 4 → ℂ`. -/
theorem isClosed_complexUnitSphere : IsClosed complexUnitSphere :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq continuous_vecSq continuous_const)

/-- Characterization in `ℍ[ℂ]`: `phiLinearEquiv w ∈ complexUnitSphere` iff
`w.re = 0 ∧ w ^ 2 = -1`. -/
theorem mem_complexUnitSphere_iff_sq_eq_neg_one (w : ℍ[ℂ]) :
    phiLinearEquiv w ∈ complexUnitSphere ↔ w.re = 0 ∧ w ^ 2 = -1 := by
  rw [mem_complexUnitSphere_iff, phiLinearEquiv_apply_zero]
  refine and_congr_right fun hre ↦ ?_
  have him : w.im = w := by ext <;> simp [hre]
  have hsq : w ^ 2 = -(w.normSq : ℍ[ℂ]) := by simpa only [him] using Quaternion.im_sq w
  have hns : w.normSq = vecSq (phiLinearEquiv w) := by
    rw [Quaternion.normSq_def', vecSq_def, phiLinearEquiv_apply_one, phiLinearEquiv_apply_two,
      phiLinearEquiv_apply_three, hre, zero_pow two_ne_zero, zero_add]
  rw [hsq, ← Quaternion.coe_one, neg_inj, Quaternion.coe_inj, hns]

/-- Real/imaginary norm-and-orthogonality characterization of $\mathcal{S}$: for pure
$p, q \in \mathbb{H}$, $p + \sqrt{-1}\,q \in \mathcal{S}$ iff $\|p\|^2 - \|q\|^2 = 1$ and
$\langle p, q \rangle = 0$. -/
theorem mem_complexUnitSphere_iff_norm_sq_sub_and_inner {p q : ℍ} (hp : p.re = 0) (hq : q.re = 0) :
    phiLinearEquiv (Quaternion.toComplex p + Complex.I • Quaternion.toComplex q) ∈
        complexUnitSphere ↔
      ‖p‖ ^ 2 - ‖q‖ ^ 2 = 1 ∧ ⟪p, q⟫ = 0 := by
  set w : ℍ[ℂ] := Quaternion.toComplex p + Complex.I • Quaternion.toComplex q
  have hre : w.re = 0 := by simp [w, hp, hq]
  have hrp : w.realPart = p := by simp [w]
  have hip : w.imagPart = q := by simp [w]
  rw [mem_complexUnitSphere_iff_sq_eq_neg_one, Quaternion.pure_sq_eq_neg_one_complex_iff,
    hrp, hip, Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hre, h⟩⟩

private lemma rank_real_euclidean3 :
    (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

private lemma rank_real_complex : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

/-- The complex imaginary unit sphere $\mathcal{S}$ is path-connected. -/
theorem isPathConnected_complexUnitSphere : IsPathConnected complexUnitSphere := by
  let emb : EuclideanSpace ℝ (Fin 3) → (Fin 4 → ℂ) :=
    fun u ↦ ![(0 : ℂ), (u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ)]
  have hemb_cont : Continuous emb := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 3)).continuous
    · exact Complex.continuous_ofReal.comp (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hemb_mem : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      emb u ∈ complexUnitSphere := by
    intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_three] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    refine ⟨rfl, ?_⟩
    change ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2) = 1
    exact_mod_cast hsq
  have himg : IsPathConnected (emb '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (isPathConnected_sphere rank_real_euclidean3 0 zero_le_one).image hemb_cont
  have hs0_mem : (![(0 : ℂ), 1, 0, 0]) ∈ emb '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    let u₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
    refine ⟨u₀, ?_, by ext i; fin_cases i <;> simp [emb, u₀]⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖u₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u₀]
    nlinarith [norm_nonneg u₀]
  refine ⟨![(0 : ℂ), 1, 0, 0], e1_mem_complexUnitSphere, fun s hs ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(s 1).re, (s 2).re, (s 3).re]
  let ry2 : ℝ := (s 1).im ^ 2 + (s 2).im ^ 2 + (s 3).im ^ 2
  have hx_sq : ‖x‖ ^ 2 = (s 1).re ^ 2 + (s 2).re ^ 2 + (s 3).re ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x]
  have hre_vec : (s 1).re ^ 2 + (s 2).re ^ 2 + (s 3).re ^ 2 - ry2 = 1 := by
    have h := congrArg Complex.re hs.2
    simp only [vecSq_def, sq, Complex.add_re, Complex.mul_re, Complex.one_re] at h
    dsimp only [ry2]; linarith
  have him_vec : (s 1).re * (s 1).im + (s 2).re * (s 2).im + (s 3).re * (s 3).im = 0 := by
    have h := congrArg Complex.im hs.2
    simp only [vecSq_def, sq, Complex.add_im, Complex.mul_im, Complex.one_im] at h
    linarith
  have hnorm_sub : ‖x‖ ^ 2 - ry2 = 1 := by linarith [hx_sq, hre_vec]
  have hry2_nn : 0 ≤ ry2 := by positivity
  have hx_pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x, hnorm_sub, hry2_nn]
  let u : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hjoin1 : JoinedIn complexUnitSphere (![(0 : ℂ), 1, 0, 0]) (emb u) :=
    (himg.joinedIn _ hs0_mem _ ⟨u, hu_sphere, rfl⟩).mono
      (by rintro _ ⟨v, hv, rfl⟩; exact hemb_mem v hv)
  let α : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2 * ry2) / ‖x‖
  let γ : ℝ → (Fin 4 → ℂ) := fun t ↦
    ![(0 : ℂ),
      ((α t * (s 1).re : ℝ) : ℂ) + Complex.I * ((t * (s 1).im : ℝ) : ℂ),
      ((α t * (s 2).re : ℝ) : ℂ) + Complex.I * ((t * (s 2).im : ℝ) : ℂ),
      ((α t * (s 3).re : ℝ) : ℂ) + Complex.I * ((t * (s 3).im : ℝ) : ℂ)]
  have hα_cont : Continuous α :=
    (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_pow 2).mul continuous_const))).div_const _
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp (hα_cont.mul continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    · exact (Complex.continuous_ofReal.comp (hα_cont.mul continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    · exact (Complex.continuous_ofReal.comp (hα_cont.mul continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hγ_zero : γ 0 = emb u := by
    have hα0 : α 0 = ‖x‖⁻¹ := by simp [α, div_eq_mul_inv]
    ext i; fin_cases i <;> simp [γ, emb, u, x, hα0]
  have hγ_one : γ 1 = s := by
    have hα1 : α 1 = 1 := by
      simp only [α, show 1 + (1 : ℝ) ^ 2 * ry2 = ‖x‖ ^ 2 by linarith,
        Real.sqrt_sq hx_pos.le, div_self hx_pos.ne']
    ext i; fin_cases i
    · simp [γ, hs.1]
    · simp [γ, hα1, Complex.re_add_im, mul_comm Complex.I]
    · simp [γ, hα1, Complex.re_add_im, mul_comm Complex.I]
    · simp [γ, hα1, Complex.re_add_im, mul_comm Complex.I]
  have hγ_mem : ∀ t : ℝ, γ t ∈ complexUnitSphere := fun t ↦ by
    have hαsq : α t ^ 2 * ‖x‖ ^ 2 = 1 + t ^ 2 * ry2 := by
      dsimp only [α]
      rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')]
    have h1 : γ t 1 = ((α t * (s 1).re : ℝ) : ℂ) + Complex.I * ((t * (s 1).im : ℝ) : ℂ) := rfl
    have h2 : γ t 2 = ((α t * (s 2).re : ℝ) : ℂ) + Complex.I * ((t * (s 2).im : ℝ) : ℂ) := rfl
    have h3 : γ t 3 = ((α t * (s 3).re : ℝ) : ℂ) + Complex.I * ((t * (s 3).im : ℝ) : ℂ) := rfl
    refine ⟨rfl, Complex.ext ?_ ?_⟩
    · rw [vecSq_def, h1, h2, h3, sq, sq, sq]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.one_re]
      linear_combination hαsq - α t ^ 2 * hx_sq
    · rw [vecSq_def, h1, h2, h3, sq, sq, sq]
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.one_im]
      linear_combination 2 * α t * t * him_vec
  exact hjoin1.trans ⟨⟨⟨fun t ↦ γ t.1, hγ_cont.comp continuous_subtype_val⟩, hγ_zero, hγ_one⟩,
    fun t ↦ hγ_mem t.1⟩

/-- `↥complexUnitSphere` is path-connected. -/
theorem pathConnectedSpace_complexUnitSphere : PathConnectedSpace ↥complexUnitSphere :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_complexUnitSphere

/-- `↥complexUnitSphere` is preconnected. -/
theorem preconnectedSpace_complexUnitSphere : PreconnectedSpace ↥complexUnitSphere :=
  let _ : PathConnectedSpace ↥complexUnitSphere := pathConnectedSpace_complexUnitSphere
  inferInstance

end ComplexUnitSphere

/-! ### 2. Projection $\rho$, lifted power map $\mathfrak{s}_k$, domains, and connectivity -/

section DomainsAndMaps

/-- The projection $\rho((u_0, u_1), s) = u_0 e_0 + u_1 s$. -/
def rhoMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : Fin 4 → ℂ :=
  fun i ↦ if i = 0 then p.1 0 else p.1 1 * p.2.1 i

/-- Definitional unfolding of `rhoMap`. -/
theorem rhoMap_def (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap p = fun i ↦ if i = 0 then p.1 0 else p.1 1 * p.2.1 i := by rfl

@[simp, grind =]
theorem rhoMap_zero_coord (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : rhoMap p 0 = p.1 0 := by rfl

@[simp, grind =]
theorem rhoMap_one_coord (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap p 1 = p.1 1 * p.2.1 1 := by rfl

@[simp, grind =]
theorem rhoMap_two_coord (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap p 2 = p.1 1 * p.2.1 2 := by rfl

@[simp, grind =]
theorem rhoMap_three_coord (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap p 3 = p.1 1 * p.2.1 3 := by rfl

/-- Vector-coordinate formula for `rhoMap`: for `j : Fin 3`,
`rhoMap p j.succ = p.1 1 * p.2.1 j.succ`. -/
@[simp, grind =]
theorem rhoMap_succ_coord (p : (Fin 2 → ℂ) × ↥complexUnitSphere) (j : Fin 3) :
    rhoMap p j.succ = p.1 1 * p.2.1 j.succ := by
  simp [rhoMap_def]

/-- Linear-combination form $\rho((u_0, u_1), s) = u_0 e_0 + u_1 s$. -/
theorem rhoMap_eq_smul_add_smul (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap p = p.1 0 • ![(1 : ℂ), 0, 0, 0] + p.1 1 • p.2.1 := by
  ext i; fin_cases i <;> simp [p.2.2.1]

/-- `rhoMap` is continuous. -/
@[fun_prop]
theorem continuous_rhoMap : Continuous rhoMap := continuous_pi fun i ↦ by
  by_cases hi : i = 0
  · subst hi; exact (continuous_apply 0).comp continuous_fst
  · rw [show (fun p : (Fin 2 → ℂ) × ↥complexUnitSphere ↦ rhoMap p i) =
      fun p ↦ p.1 1 * p.2.1 i from funext fun p ↦ by simp [rhoMap_def, hi]]
    exact ((continuous_apply 1).comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- Vector quadratic norm under `rhoMap`: `vecSq (rhoMap p) = p.1 1 ^ 2`. -/
@[simp, grind =]
theorem vecSq_rhoMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : vecSq (rhoMap p) = p.1 1 ^ 2 := by
  have hs : p.2.1 1 ^ 2 + p.2.1 2 ^ 2 + p.2.1 3 ^ 2 = 1 := p.2.2.2
  simp only [vecSq_def, rhoMap_one_coord, rhoMap_two_coord, rhoMap_three_coord]
  linear_combination p.1 1 ^ 2 * hs

/-- Quadratic norm square under `rhoMap`: `quadNormSq (rhoMap p) = p.1 0 ^ 2 + p.1 1 ^ 2`. -/
@[simp, grind =]
theorem quadNormSq_rhoMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    quadNormSq (rhoMap p) = p.1 0 ^ 2 + p.1 1 ^ 2 := by
  rw [quadNormSq_def, rhoMap_zero_coord, vecSq_rhoMap]

/-- Negating both `u₁` and `s` fixes `rhoMap`. -/
theorem rhoMap_neg_swap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap (![p.1 0, -p.1 1], ⟨-p.2.1, neg_mem_complexUnitSphere_iff.mpr p.2.2⟩) = rhoMap p := by
  ext i; fin_cases i <;> simp

/-- The $\mathbb{C}^2$ factor $(u_0, u_1) \mapsto (p_0^k(u_0, u_1^2), u_1 p_1^{k-1}(u_0, u_1^2))$.
-/
def sMapC2 (k : ℕ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![p0Poly k (u 0) (u 1 ^ 2), u 1 * p1Poly k (u 0) (u 1 ^ 2)]

/-- Definitional unfolding of `sMapC2`. -/
theorem sMapC2_def (k : ℕ) (u : Fin 2 → ℂ) :
    sMapC2 k u = ![p0Poly k (u 0) (u 1 ^ 2), u 1 * p1Poly k (u 0) (u 1 ^ 2)] := by rfl

@[simp, grind =]
theorem sMapC2_zero_coord (k : ℕ) (u : Fin 2 → ℂ) :
    sMapC2 k u 0 = p0Poly k (u 0) (u 1 ^ 2) := by rfl

@[simp, grind =]
theorem sMapC2_one_coord (k : ℕ) (u : Fin 2 → ℂ) :
    sMapC2 k u 1 = u 1 * p1Poly k (u 0) (u 1 ^ 2) := by rfl

/-- Norm identity for `sMapC2`. -/
theorem sMapC2_sq_add_sq (k : ℕ) (u : Fin 2 → ℂ) :
    sMapC2 k u 0 ^ 2 + sMapC2 k u 1 ^ 2 = (u 0 ^ 2 + u 1 ^ 2) ^ k := by
  rw [sMapC2_zero_coord, sMapC2_one_coord, mul_pow]
  exact p0Poly_sq_add_mul_p1Poly_sq k (u 0) (u 1 ^ 2)

/-- Equivariance of `sMapC2` under negating the second coordinate. -/
theorem sMapC2_neg_one (k : ℕ) (u : Fin 2 → ℂ) :
    sMapC2 k ![u 0, -u 1] = ![sMapC2 k u 0, -sMapC2 k u 1] := by
  ext i; fin_cases i <;> simp

private lemma continuous_p01Poly (k : ℕ) :
    Continuous (fun p : ℂ × ℂ ↦ p0Poly k p.1 p.2) ∧
      Continuous (fun p : ℂ × ℂ ↦ p1Poly k p.1 p.2) := by
  induction k with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [p0Poly_succ]
      exact (continuous_fst.mul ih.1).sub (continuous_snd.mul ih.2)
    · simp only [p1Poly_succ]
      exact ih.1.add (continuous_fst.mul ih.2)

/-- `sMapC2 k` is continuous. -/
@[fun_prop]
theorem continuous_sMapC2 (k : ℕ) : Continuous (sMapC2 k) := by
  have hp : Continuous (fun u : Fin 2 → ℂ ↦ (u 0, u 1 ^ 2)) :=
    (continuous_apply 0).prodMk ((continuous_apply 1).pow 2)
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_p01Poly k).1.comp hp
  · exact (continuous_apply 1).mul ((continuous_p01Poly k).2.comp hp)

/-- Lifted $k$-th power map $\mathfrak{s}_k((u_0, u_1), s) = (\mathrm{sMapC2}_k(u_0, u_1), s)$. -/
def sMap (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (Fin 2 → ℂ) × ↥complexUnitSphere :=
  (sMapC2 k p.1, p.2)

/-- Definitional unfolding of `sMap`. -/
theorem sMap_def (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    sMap k p = (sMapC2 k p.1, p.2) := by rfl

@[simp, grind =]
theorem sMap_fst (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (sMap k p).1 = sMapC2 k p.1 := by
  rfl

@[simp, grind =]
theorem sMap_snd (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (sMap k p).2 = p.2 := by rfl

/-- `sMap k` is continuous. -/
@[fun_prop]
theorem continuous_sMap (k : ℕ) : Continuous (sMap k) :=
  ((continuous_sMapC2 k).comp continuous_fst).prodMk continuous_snd

/-- Commutative diagram $\rho \circ \mathfrak{s}_k = \sigma_k \circ \rho$. -/
theorem rhoMap_sMap (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap (sMap k p) = sigmaMap k (rhoMap p) := by
  ext i
  fin_cases i
  · change rhoMap (sMap k p) 0 = sigmaMap k (rhoMap p) 0; simp
  · change rhoMap (sMap k p) 1 = sigmaMap k (rhoMap p) 1; simp; ring
  · change rhoMap (sMap k p) 2 = sigmaMap k (rhoMap p) 2; simp; ring
  · change rhoMap (sMap k p) 3 = sigmaMap k (rhoMap p) 3; simp; ring

/-- The open domain $\Omega' = \{z \in \mathbb{C}^4 : \underline{z}^2 \neq 0\}$. -/
def omegaPrime : Set (Fin 4 → ℂ) := {z | vecSq z ≠ 0}

/-- Definitional unfolding of `omegaPrime`. -/
theorem omegaPrime_def : omegaPrime = {z : Fin 4 → ℂ | vecSq z ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaPrime_iff {z : Fin 4 → ℂ} : z ∈ omegaPrime ↔ vecSq z ≠ 0 := by rfl

/-- The open domain $\Omega'_k = \{z : \underline{z}^2 \neq 0,\
p_1^{k-1}(z_0, \underline{z}^2) \neq 0\}$. -/
def omegaPrimeK (k : ℕ) : Set (Fin 4 → ℂ) := {z | vecSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0}

/-- Definitional unfolding of `omegaPrimeK`. -/
theorem omegaPrimeK_def (k : ℕ) :
    omegaPrimeK k = {z : Fin 4 → ℂ | vecSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaPrimeK_iff {k : ℕ} {z : Fin 4 → ℂ} :
    z ∈ omegaPrimeK k ↔ vecSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0 := by rfl

/-- The repaired canonical target domain $\widetilde{\Omega} = \Omega' \setminus V_{-1}$. -/
def omegaTilde : Set (Fin 4 → ℂ) := {z | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0}

/-- Definitional unfolding of `omegaTilde`. -/
theorem omegaTilde_def : omegaTilde = {z : Fin 4 → ℂ | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaTilde_iff {z : Fin 4 → ℂ} :
    z ∈ omegaTilde ↔ vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 := by rfl

/-- The repaired canonical source domain $\widetilde{\Omega}_k = \sigma_k^{-1}(\widetilde{\Omega})$.
-/
def omegaTildeK (k : ℕ) : Set (Fin 4 → ℂ) :=
  {z | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0}

/-- Definitional unfolding of `omegaTildeK`. -/
theorem omegaTildeK_def (k : ℕ) :
    omegaTildeK k = {z : Fin 4 → ℂ | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧
      p1Poly k (z 0) (vecSq z) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaTildeK_iff {k : ℕ} {z : Fin 4 → ℂ} :
    z ∈ omegaTildeK k ↔ vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0 := by rfl

/-- The paper's literal domain $\Omega = \{z \in \Omega' : N(z)^2 \neq 0,\ z_0 \neq 0\}$. -/
def omegaPaper : Set (Fin 4 → ℂ) := {z | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧ z 0 ≠ 0}

/-- Definitional unfolding of `omegaPaper`. -/
theorem omegaPaper_def :
    omegaPaper = {z : Fin 4 → ℂ | vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧ z 0 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaPaper_iff {z : Fin 4 → ℂ} :
    z ∈ omegaPaper ↔ vecSq z ≠ 0 ∧ quadNormSq z ≠ 0 ∧ z 0 ≠ 0 := by rfl

/-- The paper's literal domain $\Omega_k = \Omega'_k \cap \Omega$. -/
def omegaPaperK (k : ℕ) : Set (Fin 4 → ℂ) := omegaPrimeK k ∩ omegaPaper

/-- Definitional unfolding of `omegaPaperK`. -/
theorem omegaPaperK_def (k : ℕ) : omegaPaperK k = omegaPrimeK k ∩ omegaPaper := by rfl

@[simp, grind =]
theorem mem_omegaPaperK_iff {k : ℕ} {z : Fin 4 → ℂ} :
    z ∈ omegaPaperK k ↔ z ∈ omegaPrimeK k ∧ z ∈ omegaPaper := by rfl

/-- The exact pullback domain $\sigma_k^{-1}(\Omega) \subseteq \widetilde{\Omega}_k$. -/
def omegaPaperPreimageK (k : ℕ) : Set (Fin 4 → ℂ) := sigmaMap k ⁻¹' omegaPaper

/-- Definitional unfolding of `omegaPaperPreimageK`. -/
theorem omegaPaperPreimageK_def (k : ℕ) :
    omegaPaperPreimageK k = sigmaMap k ⁻¹' omegaPaper := by rfl

@[simp, grind =]
theorem mem_omegaPaperPreimageK_iff {k : ℕ} {z : Fin 4 → ℂ} :
    z ∈ omegaPaperPreimageK k ↔ sigmaMap k z ∈ omegaPaper := by rfl

/-- The lifted open domain $W' = (\mathbb{C}^2 \setminus \{u_1 = 0\}) \times \mathcal{S}$. -/
def wPrime : Set ((Fin 2 → ℂ) × ↥complexUnitSphere) := {p | p.1 1 ≠ 0}

/-- Definitional unfolding of `wPrime`. -/
theorem wPrime_def : wPrime = {p : (Fin 2 → ℂ) × ↥complexUnitSphere | p.1 1 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_wPrime_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} : p ∈ wPrime ↔ p.1 1 ≠ 0 := by rfl

/-- The lifted open domain $W'_k = \rho^{-1}(\Omega'_k)$. -/
def wPrimeK (k : ℕ) : Set ((Fin 2 → ℂ) × ↥complexUnitSphere) :=
  {p | p.1 1 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0}

/-- Definitional unfolding of `wPrimeK`. -/
theorem wPrimeK_def (k : ℕ) :
    wPrimeK k = {p : (Fin 2 → ℂ) × ↥complexUnitSphere |
      p.1 1 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_wPrimeK_iff {k : ℕ} {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    p ∈ wPrimeK k ↔ p.1 1 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0 := by rfl

/-- The lifted repaired target domain $\widetilde{W} = \rho^{-1}(\widetilde{\Omega})$. -/
def wTilde : Set ((Fin 2 → ℂ) × ↥complexUnitSphere) :=
  {p | p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0}

/-- Definitional unfolding of `wTilde`. -/
theorem wTilde_def :
    wTilde = {p : (Fin 2 → ℂ) × ↥complexUnitSphere |
      p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_wTilde_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    p ∈ wTilde ↔ p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := by rfl

/-- The lifted repaired source domain $\widetilde{W}_k = \rho^{-1}(\widetilde{\Omega}_k)$. -/
def wTildeK (k : ℕ) : Set ((Fin 2 → ℂ) × ↥complexUnitSphere) :=
  {p | p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0}

/-- Definitional unfolding of `wTildeK`. -/
theorem wTildeK_def (k : ℕ) :
    wTildeK k = {p : (Fin 2 → ℂ) × ↥complexUnitSphere |
      p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_wTildeK_iff {k : ℕ} {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    p ∈ wTildeK k ↔
      p.1 1 ≠ 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 ∧ p1Poly k (p.1 0) (p.1 1 ^ 2) ≠ 0 := by rfl

/-- `omegaPaper ⊆ omegaTilde`. -/
theorem omegaPaper_subset_omegaTilde : omegaPaper ⊆ omegaTilde := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- `omegaTilde ⊆ omegaPrime`. -/
theorem omegaTilde_subset_omegaPrime : omegaTilde ⊆ omegaPrime := fun _ h ↦ h.1

/-- `omegaTildeK k ⊆ omegaTilde`. -/
theorem omegaTildeK_subset_omegaTilde (k : ℕ) : omegaTildeK k ⊆ omegaTilde := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- `omegaTildeK 1 = omegaTilde`. -/
theorem omegaTildeK_one : omegaTildeK 1 = omegaTilde := by ext z; simp

/-- `wTildeK 1 = wTilde`. -/
theorem wTildeK_one : wTildeK 1 = wTilde := by ext p; simp

/-- Preimage of `omegaPrime` under `rhoMap` is `wPrime`. -/
theorem rhoMap_preimage_omegaPrime : rhoMap ⁻¹' omegaPrime = wPrime := by
  ext p; simp [pow_ne_zero_iff two_ne_zero]

/-- Preimage of `omegaPrimeK k` under `rhoMap` is `wPrimeK k`. -/
theorem rhoMap_preimage_omegaPrimeK (k : ℕ) : rhoMap ⁻¹' omegaPrimeK k = wPrimeK k := by
  ext p; simp [pow_ne_zero_iff two_ne_zero]

/-- Preimage of `omegaTilde` under `rhoMap` is `wTilde`. -/
theorem rhoMap_preimage_omegaTilde : rhoMap ⁻¹' omegaTilde = wTilde := by
  ext p; simp [pow_ne_zero_iff two_ne_zero]

/-- Preimage of `omegaTildeK k` under `rhoMap` is `wTildeK k`. -/
theorem rhoMap_preimage_omegaTildeK (k : ℕ) : rhoMap ⁻¹' omegaTildeK k = wTildeK k := by
  ext p; simp [pow_ne_zero_iff two_ne_zero]

/-- Exact preimage characterization: for `1 ≤ k`, `sigmaMap k ⁻¹' omegaTilde = omegaTildeK k`. -/
theorem sigmaMap_preimage_omegaTilde {k : ℕ} (hk : 1 ≤ k) :
    sigmaMap k ⁻¹' omegaTilde = omegaTildeK k := by
  ext z
  simp only [mem_preimage, mem_omegaTilde_iff, mem_omegaTildeK_iff, vecSq_sigmaMap,
    quadNormSq_sigmaMap, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero,
    pow_ne_zero_iff (Nat.ne_of_gt hk)]
  tauto

/-- Exact preimage characterization: for `1 ≤ k`, `sMap k ⁻¹' wTilde = wTildeK k`. -/
theorem sMap_preimage_wTilde {k : ℕ} (hk : 1 ≤ k) : sMap k ⁻¹' wTilde = wTildeK k := by
  ext p
  rw [← rhoMap_preimage_omegaTilde, ← rhoMap_preimage_omegaTildeK k, mem_preimage, mem_preimage,
    mem_preimage, rhoMap_sMap, ← mem_preimage (f := sigmaMap k), sigmaMap_preimage_omegaTilde hk]

/-- `omegaPaperPreimageK k ⊆ omegaTildeK k` for `1 ≤ k`. -/
theorem omegaPaperPreimageK_subset_omegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    omegaPaperPreimageK k ⊆ omegaTildeK k := by
  rw [← sigmaMap_preimage_omegaTilde hk]
  exact preimage_mono omegaPaper_subset_omegaTilde

/-- `sigmaMap k` maps `omegaPrimeK k` into `omegaPrime`. -/
theorem mapsTo_sigmaMap_omegaPrimeK (k : ℕ) :
    Set.MapsTo (sigmaMap k) (omegaPrimeK k) omegaPrime := fun _ hz ↦ by
  rw [mem_omegaPrime_iff, vecSq_sigmaMap]; exact mul_ne_zero (pow_ne_zero 2 hz.2) hz.1

/-- For `1 ≤ k`, `sigmaMap k` maps `omegaTildeK k` into `omegaTilde`. -/
theorem mapsTo_sigmaMap_omegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    Set.MapsTo (sigmaMap k) (omegaTildeK k) omegaTilde := fun _ hz ↦ by
  rw [← mem_preimage, sigmaMap_preimage_omegaTilde hk]; exact hz

/-- `sMap k` maps `wPrimeK k` into `wPrime`. -/
theorem mapsTo_sMap_wPrimeK (k : ℕ) : Set.MapsTo (sMap k) (wPrimeK k) wPrime := fun _ hp ↦ by
  rw [mem_wPrime_iff, sMap_fst, sMapC2_one_coord]; exact mul_ne_zero hp.1 hp.2

/-- For `1 ≤ k`, `sMap k` maps `wTildeK k` into `wTilde`. -/
theorem mapsTo_sMap_wTildeK {k : ℕ} (hk : 1 ≤ k) : Set.MapsTo (sMap k) (wTildeK k) wTilde :=
  fun _ hp ↦ by rw [← mem_preimage, sMap_preimage_wTilde hk]; exact hp

private lemma continuous_p1Poly_fin4 (k : ℕ) :
    Continuous (fun z : Fin 4 → ℂ ↦ p1Poly k (z 0) (vecSq z)) :=
  (continuous_p01Poly k).2.comp ((continuous_apply 0).prodMk continuous_vecSq)

/-- `omegaPrime` is open. -/
theorem isOpen_omegaPrime : IsOpen omegaPrime := isOpen_ne.preimage continuous_vecSq

/-- `omegaPrimeK k` is open. -/
theorem isOpen_omegaPrimeK (k : ℕ) : IsOpen (omegaPrimeK k) := by
  rw [show omegaPrimeK k = omegaPrime ∩ {z | p1Poly k (z 0) (vecSq z) ≠ 0} by ext; simp]
  exact isOpen_omegaPrime.inter (isOpen_ne.preimage (continuous_p1Poly_fin4 k))

/-- `omegaTilde` is open. -/
theorem isOpen_omegaTilde : IsOpen omegaTilde := by
  rw [show omegaTilde = omegaPrime ∩ {z | quadNormSq z ≠ 0} by ext; simp]
  exact isOpen_omegaPrime.inter (isOpen_ne.preimage continuous_quadNormSq)

/-- `omegaTildeK k` is open. -/
theorem isOpen_omegaTildeK (k : ℕ) : IsOpen (omegaTildeK k) := by
  rw [show omegaTildeK k = omegaTilde ∩ {z | p1Poly k (z 0) (vecSq z) ≠ 0} by ext; simp; tauto]
  exact isOpen_omegaTilde.inter (isOpen_ne.preimage (continuous_p1Poly_fin4 k))

/-- `omegaPaper` is open. -/
theorem isOpen_omegaPaper : IsOpen omegaPaper := by
  rw [show omegaPaper = omegaTilde ∩ {z | z 0 ≠ 0} by ext; simp; tauto]
  exact isOpen_omegaTilde.inter (isOpen_ne.preimage (continuous_apply 0))

/-- `omegaPaperK k` is open. -/
theorem isOpen_omegaPaperK (k : ℕ) : IsOpen (omegaPaperK k) :=
  (isOpen_omegaPrimeK k).inter isOpen_omegaPaper

/-- `omegaPaperPreimageK k` is open. -/
theorem isOpen_omegaPaperPreimageK (k : ℕ) : IsOpen (omegaPaperPreimageK k) :=
  isOpen_omegaPaper.preimage (contDiff_sigmaMap k).continuous

/-- `wPrime` is open. -/
theorem isOpen_wPrime : IsOpen wPrime :=
  rhoMap_preimage_omegaPrime ▸ isOpen_omegaPrime.preimage continuous_rhoMap

/-- `wPrimeK k` is open. -/
theorem isOpen_wPrimeK (k : ℕ) : IsOpen (wPrimeK k) :=
  rhoMap_preimage_omegaPrimeK k ▸ (isOpen_omegaPrimeK k).preimage continuous_rhoMap

/-- `wTilde` is open. -/
theorem isOpen_wTilde : IsOpen wTilde :=
  rhoMap_preimage_omegaTilde ▸ isOpen_omegaTilde.preimage continuous_rhoMap

/-- `wTildeK k` is open. -/
theorem isOpen_wTildeK (k : ℕ) : IsOpen (wTildeK k) :=
  rhoMap_preimage_omegaTildeK k ▸ (isOpen_omegaTildeK k).preimage continuous_rhoMap

/-- Path-connectedness of `wTildeK k` for `1 ≤ k`. -/
theorem isPathConnected_wTildeK {k : ℕ} (hk : 1 ≤ k) : IsPathConnected (wTildeK k) := by
  let Fk : Set ℂ := {Complex.I, -Complex.I} ∪ {t : ℂ | (QPolyC k).eval t = 0}
  have hFk_fin : Fk.Finite := (Set.toFinite _).union <| by
    rw [show {t : ℂ | (QPolyC k).eval t = 0} = ((QPolyC k).roots.toFinset : Set ℂ) by
      ext t; simp [Polynomial.mem_roots (QPolyC_ne_zero hk), Polynomial.IsRoot.def]]
    exact (QPolyC k).roots.toFinset.finite_toSet
  let Φ : ℂ × ℂ → (Fin 2 → ℂ) := fun tv ↦ ![tv.1 * tv.2, tv.2]
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_fst.mul continuous_snd, continuous_snd]
  let Uk : Set (Fin 2 → ℂ) :=
    {u | u 1 ≠ 0 ∧ u 0 ^ 2 + u 1 ^ 2 ≠ 0 ∧ p1Poly k (u 0) (u 1 ^ 2) ≠ 0}
  have hUk_eq : Φ '' (Fkᶜ ×ˢ ({(0 : ℂ)}ᶜ : Set ℂ)) = Uk := by
    ext u
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      simp only [mem_compl_iff, mem_singleton_iff] at hv
      simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
        not_or, Fk] at ht
      refine ⟨hv, ?_, ?_⟩
      · change (t * v) ^ 2 + v ^ 2 ≠ 0
        rw [show (t * v) ^ 2 + v ^ 2 = (t - Complex.I) * (t + Complex.I) * v ^ 2 by
          ring_nf; rw [Complex.I_sq]; ring]
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.1.1)
          (fun h ↦ ht.1.2 (eq_neg_of_add_eq_zero_left h))) (pow_ne_zero 2 hv)
      · change p1Poly k (t * v) (v ^ 2) ≠ 0
        rw [mul_comm t v, show v ^ 2 = v ^ 2 * 1 by ring, p1Poly_mul_sq hk, ← eval_QPolyC]
        exact mul_ne_zero (pow_ne_zero _ hv) ht.2
    · rintro ⟨hu1, hnorm, hp1⟩
      refine ⟨(u 0 / u 1, u 1), ⟨?_, hu1⟩, ?_⟩
      · simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          not_or, Fk]
        refine ⟨⟨fun hI ↦ hnorm ?_, fun hnI ↦ hnorm ?_⟩, fun hQ ↦ hp1 ?_⟩
        · rw [(div_eq_iff hu1).mp hI, mul_pow, Complex.I_sq]; ring
        · rw [(div_eq_iff hu1).mp hnI, mul_pow, neg_sq, Complex.I_sq]; ring
        · rw [← mul_div_cancel₀ (u 0) hu1, show u 1 ^ 2 = u 1 ^ 2 * 1 by ring, p1Poly_mul_sq hk,
            ← eval_QPolyC, hQ, mul_zero]
      · ext i; fin_cases i; exacts [div_mul_cancel₀ _ hu1, rfl]
  have hUk_pc : IsPathConnected Uk :=
    hUk_eq ▸ ((hFk_fin.countable.isPathConnected_compl_of_one_lt_rank rank_real_complex).prod
      (isPathConnected_compl_singleton_of_one_lt_rank rank_real_complex 0)).image hΦ_cont
  rw [show wTildeK k = Uk ×ˢ (Set.univ : Set ↥complexUnitSphere) by ext ⟨u, s⟩; simp [Uk]]
  have _ : PathConnectedSpace ↥complexUnitSphere := pathConnectedSpace_complexUnitSphere
  exact hUk_pc.prod isPathConnected_univ

/-- Path-connectedness of `wTilde`. -/
theorem isPathConnected_wTilde : IsPathConnected wTilde :=
  wTildeK_one ▸ isPathConnected_wTildeK le_rfl

/-- `↥wTilde` is path-connected. -/
theorem pathConnectedSpace_wTilde : PathConnectedSpace ↥wTilde :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_wTilde

/-- `↥wTilde` is preconnected. -/
theorem preconnectedSpace_wTilde : PreconnectedSpace ↥wTilde :=
  let _ : PathConnectedSpace ↥wTilde := pathConnectedSpace_wTilde
  inferInstance

/-- For `1 ≤ k`, `↥(wTildeK k)` is path-connected. -/
theorem pathConnectedSpace_wTildeK {k : ℕ} (hk : 1 ≤ k) : PathConnectedSpace ↥(wTildeK k) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_wTildeK hk)

/-- For `1 ≤ k`, `↥(wTildeK k)` is preconnected. -/
theorem preconnectedSpace_wTildeK {k : ℕ} (hk : 1 ≤ k) : PreconnectedSpace ↥(wTildeK k) :=
  let _ : PathConnectedSpace ↥(wTildeK k) := pathConnectedSpace_wTildeK hk
  inferInstance

end DomainsAndMaps

/-! ### 3. Double covers $\rho$ on $W'$, $\widetilde{W}$, and $\widetilde{W}_k$ -/

section RhoDoubleCover

/-- Rescaling the vector coordinates of `z` by a square root `r` of `vecSq z` yields an element
of `complexUnitSphere`. -/
theorem mem_complexUnitSphere_div_of_sq_eq {z : Fin 4 → ℂ} {r : ℂ} (hr0 : r ≠ 0)
    (hr : r ^ 2 = vecSq z) :
    (fun i : Fin 4 ↦ if i = 0 then (0 : ℂ) else z i / r) ∈ complexUnitSphere := by
  refine ⟨rfl, ?_⟩
  rw [vecSq_def]
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, div_pow, ← add_div]
  rw [← vecSq_def, ← hr, div_self (pow_ne_zero 2 hr0)]

private noncomputable def rhoSec (z : Fin 4 → ℂ) (r : ℂ) (hr0 : r ≠ 0) (hr : r ^ 2 = vecSq z) :
    (Fin 2 → ℂ) × ↥complexUnitSphere :=
  (![z 0, r], ⟨fun i ↦ if i = 0 then 0 else z i / r, mem_complexUnitSphere_div_of_sq_eq hr0 hr⟩)

private lemma rhoMap_rhoSec (z : Fin 4 → ℂ) (r : ℂ) (hr0 : r ≠ 0) (hr : r ^ 2 = vecSq z) :
    rhoMap (rhoSec z r hr0 hr) = z := by
  ext i; fin_cases i <;> simp [rhoSec, mul_div_cancel₀ _ hr0]

/-- Explicit two-element fiber formula for $\rho$ over any $z \in \Omega'$ given a square root `r`
of `vecSq z`. -/
theorem fiber_rhoMap_eq_pair {z : Fin 4 → ℂ} {r : ℂ} (hr0 : r ≠ 0) (hr : r ^ 2 = vecSq z) :
    rhoMap ⁻¹' {z} =
      {(![z 0, r], ⟨fun i ↦ if i = 0 then 0 else z i / r,
          mem_complexUnitSphere_div_of_sq_eq hr0 hr⟩),
        (![z 0, -r], ⟨fun i ↦ if i = 0 then 0 else z i / (-r),
          mem_complexUnitSphere_div_of_sq_eq (neg_ne_zero.mpr hr0) (by rwa [neg_sq])⟩)} := by
  ext ⟨u, s⟩
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq, Subtype.ext_iff]
  constructor
  · intro hrho
    have hu0 : u 0 = z 0 := by simpa using congrFun hrho 0
    have hsq : u 1 ^ 2 = r ^ 2 := by rw [← vecSq_rhoMap (u, s), hrho, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu1 | hu1
    · left
      refine ⟨by ext i; fin_cases i; exacts [hu0, hu1], funext fun i ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi; simp [s.2.1]
      · simp only [hi, ↓reduceIte]
        have hc := congrFun hrho i
        simp only [rhoMap_def, hi, ↓reduceIte, hu1] at hc
        exact eq_div_of_mul_eq hr0 (mul_comm (s.1 i) r ▸ hc)
    · right
      refine ⟨by ext i; fin_cases i; exacts [hu0, hu1], funext fun i ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi; simp [s.2.1]
      · simp only [hi, ↓reduceIte]
        have hc := congrFun hrho i
        simp only [rhoMap_def, hi, ↓reduceIte, hu1] at hc
        exact eq_div_of_mul_eq (neg_ne_zero.mpr hr0) (mul_comm (s.1 i) (-r) ▸ hc)
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩) <;>
    · ext i; fin_cases i <;>
        simp [hs, mul_div_cancel₀ _ hr0, mul_div_cancel₀ _ (neg_ne_zero.mpr hr0)]

private lemma exists_sq_eq_of_ne_zero {w : ℂ} (hw : w ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ r ^ 2 = w :=
  ⟨Complex.exp (Complex.log w / 2), Complex.exp_ne_zero _, by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]⟩

/-- `rhoMap '' wPrime = omegaPrime`. -/
theorem rhoMap_image_wPrime : rhoMap '' wPrime = omegaPrime := by
  ext z
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ by rw [mem_omegaPrime_iff, vecSq_rhoMap]; exact pow_ne_zero 2 hp,
    fun hz ↦ ?_⟩
  obtain ⟨r, hr0, hr⟩ := exists_sq_eq_of_ne_zero hz
  exact ⟨rhoSec z r hr0 hr, hr0, rhoMap_rhoSec z r hr0 hr⟩

/-- `rhoMap '' wTilde = omegaTilde`. -/
theorem rhoMap_image_wTilde : rhoMap '' wTilde = omegaTilde := by
  ext z
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ by rw [← mem_preimage, rhoMap_preimage_omegaTilde]; exact hp,
    fun hz ↦ ?_⟩
  obtain ⟨p, -, hpeq⟩ := rhoMap_image_wPrime.symm ▸ omegaTilde_subset_omegaPrime hz
  exact ⟨p, by rw [← rhoMap_preimage_omegaTilde, mem_preimage, hpeq]; exact hz, hpeq⟩

/-- `rhoMap '' wTildeK k = omegaTildeK k`. -/
theorem rhoMap_image_wTildeK (k : ℕ) : rhoMap '' wTildeK k = omegaTildeK k := by
  ext z
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ by rw [← mem_preimage, rhoMap_preimage_omegaTildeK k]; exact hp,
    fun hz ↦ ?_⟩
  obtain ⟨p, -, hpeq⟩ :=
    rhoMap_image_wPrime.symm ▸ omegaTilde_subset_omegaPrime (omegaTildeK_subset_omegaTilde k hz)
  exact ⟨p, by rw [← rhoMap_preimage_omegaTildeK k, mem_preimage, hpeq]; exact hz, hpeq⟩

/-- Path-connectedness of `omegaPrime`. -/
theorem isPathConnected_omegaPrime : IsPathConnected omegaPrime := by
  have hU : IsPathConnected {u : Fin 2 → ℂ | u 1 ≠ 0} := by
    have heq : (fun uv : ℂ × ℂ ↦ ![uv.1, uv.2]) '' ((Set.univ : Set ℂ) ×ˢ ({(0 : ℂ)}ᶜ : Set ℂ)) =
        {u : Fin 2 → ℂ | u 1 ≠ 0} := by
      ext u
      constructor
      · rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
        exact hb
      · intro hu
        exact ⟨(u 0, u 1), ⟨trivial, hu⟩, by ext i; fin_cases i <;> rfl⟩
    rw [← heq]
    refine (isPathConnected_univ.prod
      (isPathConnected_compl_singleton_of_one_lt_rank rank_real_complex 0)).image ?_
    exact continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]
  have hw : IsPathConnected wPrime := by
    rw [show wPrime = {u : Fin 2 → ℂ | u 1 ≠ 0} ×ˢ (Set.univ : Set ↥complexUnitSphere) by
      ext ⟨u, s⟩; simp]
    have _ : PathConnectedSpace ↥complexUnitSphere := pathConnectedSpace_complexUnitSphere
    exact hU.prod isPathConnected_univ
  exact rhoMap_image_wPrime ▸ hw.image continuous_rhoMap

/-- Path-connectedness of `omegaTilde`. -/
theorem isPathConnected_omegaTilde : IsPathConnected omegaTilde :=
  rhoMap_image_wTilde ▸ isPathConnected_wTilde.image continuous_rhoMap

/-- Path-connectedness of `omegaTildeK k` for `1 ≤ k`. -/
theorem isPathConnected_omegaTildeK {k : ℕ} (hk : 1 ≤ k) : IsPathConnected (omegaTildeK k) :=
  rhoMap_image_wTildeK k ▸ (isPathConnected_wTildeK hk).image continuous_rhoMap

/-- `↥omegaTilde` is path-connected. -/
theorem pathConnectedSpace_omegaTilde : PathConnectedSpace ↥omegaTilde :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_omegaTilde

/-- `↥omegaTilde` is preconnected. -/
theorem preconnectedSpace_omegaTilde : PreconnectedSpace ↥omegaTilde :=
  let _ : PathConnectedSpace ↥omegaTilde := pathConnectedSpace_omegaTilde
  inferInstance

/-- For `1 ≤ k`, `↥(omegaTildeK k)` is path-connected. -/
theorem pathConnectedSpace_omegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    PathConnectedSpace ↥(omegaTildeK k) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_omegaTildeK hk)

/-- For `1 ≤ k`, `↥(omegaTildeK k)` is preconnected. -/
theorem preconnectedSpace_omegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    PreconnectedSpace ↥(omegaTildeK k) :=
  let _ : PathConnectedSpace ↥(omegaTildeK k) := pathConnectedSpace_omegaTildeK hk
  inferInstance

/-- `rhoMap` maps `wPrime` into `omegaPrime`. -/
theorem mapsTo_rhoMap_wPrime : Set.MapsTo rhoMap wPrime omegaPrime :=
  fun _ hp ↦ by rw [← mem_preimage, rhoMap_preimage_omegaPrime]; exact hp

/-- `rhoMap` maps `wTilde` into `omegaTilde`. -/
theorem mapsTo_rhoMap_wTilde : Set.MapsTo rhoMap wTilde omegaTilde :=
  fun _ hp ↦ by rw [← mem_preimage, rhoMap_preimage_omegaTilde]; exact hp

/-- `rhoMap` maps `wTildeK k` into `omegaTildeK k`. -/
theorem mapsTo_rhoMap_wTildeK (k : ℕ) : Set.MapsTo rhoMap (wTildeK k) (omegaTildeK k) :=
  fun _ hp ↦ by rw [← mem_preimage, rhoMap_preimage_omegaTildeK k]; exact hp

/-- Restriction of $\rho$ to `rhoWPrime : ↥wPrime → ↥omegaPrime`. -/
def rhoWPrime (p : ↥wPrime) : ↥omegaPrime := ⟨rhoMap p.1, mapsTo_rhoMap_wPrime p.2⟩

/-- Definitional unfolding of `rhoWPrime`. -/
theorem rhoWPrime_def (p : ↥wPrime) : rhoWPrime p = ⟨rhoMap p.1, mapsTo_rhoMap_wPrime p.2⟩ := by
  rfl

@[simp, grind =]
theorem val_rhoWPrime (p : ↥wPrime) : (rhoWPrime p).1 = rhoMap p.1 := by rfl

/-- `rhoWPrime` is continuous. -/
@[fun_prop]
theorem continuous_rhoWPrime : Continuous rhoWPrime :=
  (continuous_rhoMap.comp continuous_subtype_val).subtype_mk _

/-- Restriction of $\rho$ to `rhoWTilde : ↥wTilde → ↥omegaTilde`. -/
def rhoWTilde (p : ↥wTilde) : ↥omegaTilde := ⟨rhoMap p.1, mapsTo_rhoMap_wTilde p.2⟩

/-- Definitional unfolding of `rhoWTilde`. -/
theorem rhoWTilde_def (p : ↥wTilde) : rhoWTilde p = ⟨rhoMap p.1, mapsTo_rhoMap_wTilde p.2⟩ := by
  rfl

@[simp, grind =]
theorem val_rhoWTilde (p : ↥wTilde) : (rhoWTilde p).1 = rhoMap p.1 := by rfl

/-- `rhoWTilde` is continuous. -/
@[fun_prop]
theorem continuous_rhoWTilde : Continuous rhoWTilde :=
  (continuous_rhoMap.comp continuous_subtype_val).subtype_mk _

/-- Restriction of $\rho$ to `rhoWTildeK k : ↥(wTildeK k) → ↥(omegaTildeK k)`. -/
def rhoWTildeK (k : ℕ) (p : ↥(wTildeK k)) : ↥(omegaTildeK k) :=
  ⟨rhoMap p.1, mapsTo_rhoMap_wTildeK k p.2⟩

/-- Definitional unfolding of `rhoWTildeK`. -/
theorem rhoWTildeK_def (k : ℕ) (p : ↥(wTildeK k)) :
    rhoWTildeK k p = ⟨rhoMap p.1, mapsTo_rhoMap_wTildeK k p.2⟩ := by rfl

@[simp, grind =]
theorem val_rhoWTildeK (k : ℕ) (p : ↥(wTildeK k)) : (rhoWTildeK k p).1 = rhoMap p.1 := by rfl

/-- `rhoWTildeK k` is continuous. -/
@[fun_prop]
theorem continuous_rhoWTildeK (k : ℕ) : Continuous (rhoWTildeK k) :=
  (continuous_rhoMap.comp continuous_subtype_val).subtype_mk _

private lemma natCard_fiber_rho_of_preimage {U : Set (Fin 4 → ℂ)}
    {W : Set ((Fin 2 → ℂ) × ↥complexUnitSphere)} (hU : U ⊆ omegaPrime) (hW : rhoMap ⁻¹' U = W)
    (f : ↥W → ↥U) (hf : ∀ p : ↥W, (f p).1 = rhoMap p.1) (z : ↥U) :
    Nat.card (f ⁻¹' {z}) = 2 := by
  obtain ⟨r, hr0, hr⟩ := exists_sq_eq_of_ne_zero (hU z.2)
  have hpair := fiber_rhoMap_eq_pair hr0 hr
  let pPos := rhoSec z.1 r hr0 hr
  let pNeg := rhoSec z.1 (-r) (neg_ne_zero.mpr hr0) (by rwa [neg_sq])
  have hPos_W : pPos ∈ W := by rw [← hW, mem_preimage, rhoMap_rhoSec]; exact z.2
  have hNeg_W : pNeg ∈ W := by rw [← hW, mem_preimage, rhoMap_rhoSec]; exact z.2
  have hne : (⟨pPos, hPos_W⟩ : ↥W) ≠ ⟨pNeg, hNeg_W⟩ := by
    intro h
    have h1 : r = -r := congrFun (congrArg (fun q : ↥W ↦ q.1.1) h) 1
    exact hr0 ((mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * r = 0)).resolve_left
      two_ne_zero)
  have hfib : f ⁻¹' {z} = {⟨pPos, hPos_W⟩, ⟨pNeg, hNeg_W⟩} := by
    ext ⟨p, hp⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, hf, mem_insert_iff]
    change p ∈ rhoMap ⁻¹' {z.1} ↔ _
    rw [hpair, mem_insert_iff, mem_singleton_iff]
    rfl
  rw [hfib, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- Every fiber of `rhoWPrime` has cardinality `2`. -/
theorem natCard_fiber_rhoWPrime (z : ↥omegaPrime) : Nat.card (rhoWPrime ⁻¹' {z}) = 2 :=
  natCard_fiber_rho_of_preimage Subset.rfl rhoMap_preimage_omegaPrime rhoWPrime val_rhoWPrime z

/-- Every fiber of `rhoWTilde` has cardinality `2`. -/
theorem natCard_fiber_rhoWTilde (z : ↥omegaTilde) : Nat.card (rhoWTilde ⁻¹' {z}) = 2 :=
  natCard_fiber_rho_of_preimage omegaTilde_subset_omegaPrime rhoMap_preimage_omegaTilde rhoWTilde
    val_rhoWTilde z

/-- Every fiber of `rhoWTildeK k` has cardinality `2`. -/
theorem natCard_fiber_rhoWTildeK (k : ℕ) (z : ↥(omegaTildeK k)) :
    Nat.card (rhoWTildeK k ⁻¹' {z}) = 2 :=
  natCard_fiber_rho_of_preimage
    ((omegaTildeK_subset_omegaTilde k).trans omegaTilde_subset_omegaPrime)
    (rhoMap_preimage_omegaTildeK k) (rhoWTildeK k) (val_rhoWTildeK k) z

/-- `rhoWPrime : ↥wPrime → ↥omegaPrime` is a local homeomorphism (constructed via local complex
square-root sections on `Complex.slitPlane`). -/
theorem isLocalHomeomorph_rhoWPrime : IsLocalHomeomorph rhoWPrime := by
  classical
  refine IsLocalHomeomorph.mk rhoWPrime fun p₀ ↦ ?_
  let u₁₀ : ℂ := p₀.1.1 1
  have hu₁₀ : u₁₀ ≠ 0 := p₀.2
  let w₀ : ℂ := u₁₀ ^ 2
  have hw₀ : w₀ ≠ 0 := pow_ne_zero 2 hu₁₀
  let V : Set ↥omegaPrime := {z : ↥omegaPrime | w₀⁻¹ * vecSq z.1 ∈ Complex.slitPlane}
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage
    (continuous_const.mul (continuous_vecSq.comp continuous_subtype_val))
  let r : ↥omegaPrime → ℂ := fun z ↦ u₁₀ * Complex.exp (Complex.log (w₀⁻¹ * vecSq z.1) / 2)
  have hr_ne : ∀ z : ↥omegaPrime, r z ≠ 0 := fun z ↦ mul_ne_zero hu₁₀ (Complex.exp_ne_zero _)
  have hr_p₀ : r (rhoWPrime p₀) = u₁₀ := by
    change u₁₀ * Complex.exp (Complex.log (w₀⁻¹ * vecSq (rhoMap p₀.1)) / 2) = u₁₀
    rw [vecSq_rhoMap, inv_mul_cancel₀ hw₀, Complex.log_one, zero_div, Complex.exp_zero, mul_one]
  have hr_sq : ∀ z ∈ V, r z ^ 2 = vecSq z.1 := fun z hz ↦ by
    have hcw : w₀⁻¹ * vecSq z.1 ≠ 0 := Complex.slitPlane_ne_zero hz
    calc r z ^ 2 = w₀ * (Complex.exp (Complex.log (w₀⁻¹ * vecSq z.1) / 2)) ^ 2 := by
          dsimp only [r, w₀]; ring
      _ = w₀ * (w₀⁻¹ * vecSq z.1) := by
          rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hcw]
      _ = vecSq z.1 := by rw [← mul_assoc, mul_inv_cancel₀ hw₀, one_mul]
  have hr_cont : ContinuousOn r V := fun z hz ↦ by
    have hmul : ContinuousAt (fun z' : ↥omegaPrime ↦ w₀⁻¹ * vecSq z'.1) z :=
      (continuous_const.mul (continuous_vecSq.comp continuous_subtype_val)).continuousAt
    have hlog := ContinuousAt.comp (g := Complex.log)
      (f := fun z' : ↥omegaPrime ↦ w₀⁻¹ * vecSq z'.1) (continuousAt_clog hz) hmul
    exact (continuousAt_const.mul
      (Complex.continuous_exp.continuousAt.comp (hlog.div_const 2))).continuousWithinAt
  let U : Set ↥wPrime := rhoWPrime ⁻¹' V ∩ {p : ↥wPrime | p.1.1 1 + r (rhoWPrime p) ≠ 0}
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun p : ↥wPrime ↦ p.1.1 1 + r (rhoWPrime p)) (rhoWPrime ⁻¹' V) :=
      ((continuous_apply 1).comp (continuous_fst.comp continuous_subtype_val)).continuousOn.add
        (hr_cont.comp continuous_rhoWPrime.continuousOn fun _ h ↦ h)
    exact hcont.isOpen_inter_preimage (hV_open.preimage continuous_rhoWPrime) isOpen_ne
  have hp₀_U : p₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · change w₀⁻¹ * vecSq (rhoMap p₀.1) ∈ Complex.slitPlane
      rw [vecSq_rhoMap, inv_mul_cancel₀ hw₀]; exact Complex.one_mem_slitPlane
    · change u₁₀ + r (rhoWPrime p₀) ≠ 0
      rw [hr_p₀, ← two_mul]; exact mul_ne_zero two_ne_zero hu₁₀
  have hu1_eq : ∀ p ∈ U, p.1.1 1 = r (rhoWPrime p) := fun p hp ↦ by
    have hsq : p.1.1 1 ^ 2 = r (rhoWPrime p) ^ 2 := by
      rw [← vecSq_rhoMap p.1, hr_sq (rhoWPrime p) hp.1]; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso; apply hp.2; rw [h, neg_add_cancel]
  let invF : ↥omegaPrime → ↥wPrime := fun z ↦
    if h : z ∈ V then ⟨rhoSec z.1 (r z) (hr_ne z) (hr_sq z h), hr_ne z⟩ else p₀
  have hinv_cont : ContinuousOn invF V := by
    have hcont_u : ContinuousOn (fun z : ↥omegaPrime ↦ ![z.1 0, r z]) V :=
      continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact ((continuous_apply 0).comp continuous_subtype_val).continuousOn
        · exact hr_cont
    have hcont_s : ContinuousOn
        (fun z : ↥omegaPrime ↦ fun i : Fin 4 ↦ if i = 0 then (0 : ℂ) else z.1 i / r z) V :=
      continuousOn_pi.mpr fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte]; exact continuousOn_const
        · simp only [hi, ↓reduceIte]
          exact ((continuous_apply i).comp continuous_subtype_val).continuousOn.div hr_cont
            (fun z _ ↦ hr_ne z)
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.prodMk ?_ ?_
    · exact hcont_u.congr fun z hz ↦ by simp [invF, hz, rhoSec]
    · rw [IsInducing.subtypeVal.continuousOn_iff]
      exact hcont_s.congr fun z hz ↦ by simp [invF, hz, rhoSec]
  let φ : OpenPartialHomeomorph ↥wPrime ↥omegaPrime :=
    { toFun := rhoWPrime
      invFun := invF
      source := U
      target := V
      open_source := hU_open
      open_target := hV_open
      map_source' := fun _ hp ↦ hp.1
      map_target' := fun z hz ↦ by
        have hsec : rhoWPrime (invF z) = z := Subtype.ext <| by
          simp only [val_rhoWPrime, invF, hz, ↓reduceDIte]; exact rhoMap_rhoSec _ _ _ _
        refine ⟨by rw [mem_preimage, hsec]; exact hz, ?_⟩
        change (invF z).1.1 1 + r (rhoWPrime (invF z)) ≠ 0
        rw [hsec]; simp only [invF, hz, ↓reduceDIte, rhoSec, Matrix.cons_val_one,
          Matrix.cons_val_zero, ← two_mul]
        exact mul_ne_zero two_ne_zero (hr_ne z)
      left_inv' := fun p hp ↦ by
        have h1 := hu1_eq p hp
        have hpV : rhoWPrime p ∈ V := hp.1
        have hinv_eq : (invF (rhoWPrime p)).1 =
            rhoSec (rhoWPrime p).1 (r (rhoWPrime p)) (hr_ne _) (hr_sq _ hpV) := by
          simp [invF, hpV]
        apply Subtype.ext
        rw [hinv_eq]
        apply Prod.ext
        · ext i
          fin_cases i
          · change (rhoWPrime p).1 0 = p.1.1 0; simp
          · change r (rhoWPrime p) = p.1.1 1; exact h1.symm
        · apply Subtype.ext; ext i
          by_cases hi : i = 0
          · subst hi; simp [rhoSec, p.1.2.2.1]
          · change (if i = 0 then (0 : ℂ) else (rhoWPrime p).1 i / r (rhoWPrime p)) = p.1.2.1 i
            simp only [hi, ↓reduceIte]
            have hc : (rhoWPrime p).1 i = p.1.1 1 * p.1.2.1 i := by simp [rhoMap_def, hi]
            rw [hc, h1, mul_div_cancel_left₀ _ (hr_ne _)]
      right_inv' := fun z hz ↦ Subtype.ext <| by
        simp only [val_rhoWPrime, invF, hz, ↓reduceDIte]; exact rhoMap_rhoSec _ _ _ _
      continuousOn_toFun := continuous_rhoWPrime.continuousOn
      continuousOn_invFun := hinv_cont }
  exact ⟨φ, hp₀_U, fun _ _ ↦ rfl⟩

/-- `rhoWPrime : ↥wPrime → ↥omegaPrime` is a double cover. -/
theorem isDoubleCover_rhoWPrime : IsDoubleCover rhoWPrime :=
  isDoubleCover_of_isLocalHomeomorph_of_natCard_fiber_eq_two isLocalHomeomorph_rhoWPrime
    natCard_fiber_rhoWPrime

private lemma isCoveringMap_rho_restrict {U : Set (Fin 4 → ℂ)}
    {W : Set ((Fin 2 → ℂ) × ↥complexUnitSphere)} (hU : U ⊆ omegaPrime) (hW : rhoMap ⁻¹' U = W)
    (f : ↥W → ↥U) (hf : ∀ p : ↥W, (f p).1 = rhoMap p.1) : IsCoveringMap f := by
  let S : Set ↥omegaPrime := Subtype.val ⁻¹' U
  have hpU : ∀ p : ↥W, rhoMap p.1 ∈ U := fun p ↦ by rw [← mem_preimage, hW]; exact p.2
  have hpW : ∀ p : ↥W, p.1 ∈ wPrime := fun p ↦ by
    rw [← rhoMap_preimage_omegaPrime]; exact hU (hpU p)
  let eDom : ↥W ≃ₜ ↥(rhoWPrime ⁻¹' S) :=
    { toFun := fun p ↦ ⟨⟨p.1, hpW p⟩, hpU p⟩
      invFun := fun q ↦ ⟨q.1.1, by rw [← hW]; exact q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk hpW).subtype_mk (fun p ↦ hpU p)
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun q ↦ by
          rw [← hW]; exact q.2) }
  let eCod : ↥S ≃ₜ ↥U :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, hU z.2⟩, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hcomp : f = eCod ∘ (S.restrictPreimage rhoWPrime) ∘ eDom :=
    funext fun p ↦ Subtype.ext (hf p)
  rw [hcomp]
  have hcov : IsCoveringMap (S.restrictPreimage rhoWPrime) :=
    isDoubleCover_rhoWPrime.isCoveringMap.restrictPreimage S
  exact (hcov.comp_homeomorph eDom).homeomorph_comp eCod

/-- `rhoWTilde : ↥wTilde → ↥omegaTilde` is a double cover. -/
theorem isDoubleCover_rhoWTilde : IsDoubleCover rhoWTilde :=
  isDoubleCover_iff.mpr
    ⟨isCoveringMap_rho_restrict omegaTilde_subset_omegaPrime rhoMap_preimage_omegaTilde rhoWTilde
      val_rhoWTilde, natCard_fiber_rhoWTilde⟩

/-- `rhoWTildeK k : ↥(wTildeK k) → ↥(omegaTildeK k)` is a double cover. -/
theorem isDoubleCover_rhoWTildeK (k : ℕ) : IsDoubleCover (rhoWTildeK k) :=
  isDoubleCover_iff.mpr
    ⟨isCoveringMap_rho_restrict
      ((omegaTildeK_subset_omegaTilde k).trans omegaTilde_subset_omegaPrime)
      (rhoMap_preimage_omegaTildeK k) (rhoWTildeK k) (val_rhoWTildeK k),
      natCard_fiber_rhoWTildeK k⟩

end RhoDoubleCover

/-! ### 4. Restricted power maps, Proposition 4.3, and Theorem 4.4 -/

section PowerCoveringMaps

/-- Restricted lifted power map $\mathfrak{s}_k : \widetilde{W}_k \to \widetilde{W}$. -/
def sMapWTildeK (k : ℕ) (hk : 1 ≤ k) (p : ↥(wTildeK k)) : ↥wTilde :=
  ⟨sMap k p.1, mapsTo_sMap_wTildeK hk p.2⟩

/-- Definitional unfolding of `sMapWTildeK`. -/
theorem sMapWTildeK_def (k : ℕ) (hk : 1 ≤ k) (p : ↥(wTildeK k)) :
    sMapWTildeK k hk p = ⟨sMap k p.1, mapsTo_sMap_wTildeK hk p.2⟩ := by rfl

@[simp, grind =]
theorem val_sMapWTildeK (k : ℕ) (hk : 1 ≤ k) (p : ↥(wTildeK k)) :
    (sMapWTildeK k hk p).1 = sMap k p.1 := by rfl

/-- `sMapWTildeK k hk` is continuous. -/
@[fun_prop]
theorem continuous_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) : Continuous (sMapWTildeK k hk) :=
  ((continuous_sMap k).comp continuous_subtype_val).subtype_mk _

/-- Restricted coordinate power map $\sigma_k : \widetilde{\Omega}_k \to \widetilde{\Omega}$. -/
def sigmaMapOmegaTildeK (k : ℕ) (hk : 1 ≤ k) (z : ↥(omegaTildeK k)) : ↥omegaTilde :=
  ⟨sigmaMap k z.1, mapsTo_sigmaMap_omegaTildeK hk z.2⟩

/-- Definitional unfolding of `sigmaMapOmegaTildeK`. -/
theorem sigmaMapOmegaTildeK_def (k : ℕ) (hk : 1 ≤ k) (z : ↥(omegaTildeK k)) :
    sigmaMapOmegaTildeK k hk z = ⟨sigmaMap k z.1, mapsTo_sigmaMap_omegaTildeK hk z.2⟩ := by rfl

@[simp, grind =]
theorem val_sigmaMapOmegaTildeK (k : ℕ) (hk : 1 ≤ k) (z : ↥(omegaTildeK k)) :
    (sigmaMapOmegaTildeK k hk z).1 = sigmaMap k z.1 := by rfl

/-- `sigmaMapOmegaTildeK k hk` is continuous. -/
@[fun_prop]
theorem continuous_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    Continuous (sigmaMapOmegaTildeK k hk) :=
  ((contDiff_sigmaMap k).continuous.comp continuous_subtype_val).subtype_mk _

/-- Pullback restriction $\sigma_k : \sigma_k^{-1}(\Omega) \to \Omega$ onto the paper's literal
domain $\Omega$. -/
def sigmaMapOmegaPaperPreimageK (k : ℕ) (z : ↥(omegaPaperPreimageK k)) : ↥omegaPaper :=
  ⟨sigmaMap k z.1, (mem_omegaPaperPreimageK_iff).mp z.2⟩

/-- Definitional unfolding of `sigmaMapOmegaPaperPreimageK`. -/
theorem sigmaMapOmegaPaperPreimageK_def (k : ℕ) (z : ↥(omegaPaperPreimageK k)) :
    sigmaMapOmegaPaperPreimageK k z = ⟨sigmaMap k z.1, (mem_omegaPaperPreimageK_iff).mp z.2⟩ := by
  rfl

@[simp, grind =]
theorem val_sigmaMapOmegaPaperPreimageK (k : ℕ) (z : ↥(omegaPaperPreimageK k)) :
    (sigmaMapOmegaPaperPreimageK k z).1 = sigmaMap k z.1 := by rfl

/-- Commutative square: `rhoWTilde ∘ sMapWTildeK k hk = sigmaMapOmegaTildeK k hk ∘ rhoWTildeK k`.
-/
theorem rhoWTilde_comp_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) :
    rhoWTilde ∘ sMapWTildeK k hk = sigmaMapOmegaTildeK k hk ∘ rhoWTildeK k :=
  funext fun p ↦ Subtype.ext (rhoMap_sMap k p.1)

private lemma two_mul_p0Poly_one (k : ℕ) (t : ℂ) :
    2 * p0Poly k t 1 = (t + Complex.I) ^ k + (t - Complex.I) ^ k := by
  have hv1 : Complex.I ^ 2 = -algebraMap ℂ ℂ (1 : ℂ) := by simp [Complex.I_sq]
  have hv2 : (-Complex.I) ^ 2 = -algebraMap ℂ ℂ (1 : ℂ) := by simp [Complex.I_sq]
  have hpos := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := t) hv1 k
  have hneg := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := t) hv2 k
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← sub_eq_add_neg, mul_neg] at hpos hneg
  rw [hpos, hneg]; ring

private lemma p0Poly_div_p1Poly_eq_invCayleyC {k : ℕ} (hk : 1 ≤ k) {t : ℂ}
    (ht : t ≠ -Complex.I) (hp1 : p1Poly k t 1 ≠ 0) :
    p0Poly k t 1 / p1Poly k t 1 = invCayleyC (cayleyC t ^ k) := by
  have hden : t + Complex.I ≠ 0 := fun h ↦ ht (eq_neg_of_add_eq_zero_left h)
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hcay_ne1 : cayleyC t ^ k ≠ 1 := fun h1 ↦
    hp1 (by rw [← eval_QPolyC, eval_QPolyC_eq_zero_iff hk]; exact ⟨hden, h1⟩)
  have h1sub : 1 - cayleyC t ^ k ≠ 0 := sub_ne_zero.mpr hcay_ne1.symm
  have hp0 := two_mul_p0Poly_one k t
  have hp1_eq : 2 * Complex.I * p1Poly k t 1 = (t + Complex.I) ^ k - (t - Complex.I) ^ k := by
    simpa only [eval_QPolyC] using two_mul_I_mul_eval_QPolyC k t
  rw [invCayleyC_def, div_eq_div_iff hp1 h1sub, cayleyC_def, div_pow]
  have hpow_ne : (t + Complex.I) ^ k ≠ 0 := pow_ne_zero k hden
  rw [show 1 - (t - Complex.I) ^ k / (t + Complex.I) ^ k =
      ((t + Complex.I) ^ k - (t - Complex.I) ^ k) / (t + Complex.I) ^ k by field_simp,
    show 1 + (t - Complex.I) ^ k / (t + Complex.I) ^ k =
      ((t + Complex.I) ^ k + (t - Complex.I) ^ k) / (t + Complex.I) ^ k by field_simp,
    ← hp0, ← hp1_eq]
  field_simp

/-- Lifted fiber count: for `1 ≤ k`, every fiber of `sMapWTildeK k hk` has cardinality `k ^ 2`. -/
theorem natCard_fiber_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) (y : ↥wTilde) :
    Nat.card (sMapWTildeK k hk ⁻¹' {y}) = k ^ 2 := by
  let v : Fin 2 → ℂ := y.1.1
  let s' : ↥complexUnitSphere := y.1.2
  have hv1 : v 1 ≠ 0 := y.2.1
  have hvnorm : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := y.2.2
  let lam : ℂ := v 0 / v 1
  have hlamI : lam ≠ Complex.I := fun h ↦ hvnorm <| by
    rw [(div_eq_iff hv1).mp h, mul_pow, Complex.I_sq]; ring
  have hlamnI : lam ≠ -Complex.I := fun h ↦ hvnorm <| by
    rw [(div_eq_iff hv1).mp h, mul_pow, neg_sq, Complex.I_sq]; ring
  let T : Set ℂ := {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam}
  have hp1_ne_of_T : ∀ t : T, p1Poly k t.1 1 ≠ 0 := fun t hp1 ↦
    cayleyC_pow_ne_one_of_mem hlamnI t.2
      ((eval_QPolyC_eq_zero_iff hk t.1).mp (by rwa [eval_QPolyC])).2
  let R (t : T) : Set ℂ := {u₁ : ℂ | u₁ ^ k = v 1 / p1Poly k t.1 1}
  have hpow_mul (u₁ : ℂ) : u₁ * u₁ ^ (k - 1) = u₁ ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  let e : (sMapWTildeK k hk ⁻¹' {y}) ≃ (t : T) × R t :=
    { toFun := fun p ↦
        let u := p.1.1.1
        have hu1 : u 1 ≠ 0 := p.1.2.1
        have hunorm : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := p.1.2.2.1
        have hsmap : sMapC2 k u = v := congrArg (fun q : ↥wTilde ↦ q.1.1) p.2
        have hv0_eq : p0Poly k (u 0) (u 1 ^ 2) = v 0 := congrFun hsmap 0
        have hv1_eq : u 1 * p1Poly k (u 0) (u 1 ^ 2) = v 1 := congrFun hsmap 1
        let t : ℂ := u 0 / u 1
        have hu0_eq : u 0 = u 1 * t := (mul_div_cancel₀ (u 0) hu1).symm
        have hp0_hom : p0Poly k (u 0) (u 1 ^ 2) = u 1 ^ k * p0Poly k t 1 := by
          rw [hu0_eq, show u 1 ^ 2 = u 1 ^ 2 * 1 by ring, p0Poly_mul_sq]
        have hp1_hom : u 1 * p1Poly k (u 0) (u 1 ^ 2) = u 1 ^ k * p1Poly k t 1 := by
          rw [hu0_eq, show u 1 ^ 2 = u 1 ^ 2 * 1 by ring, p1Poly_mul_sq hk, ← mul_assoc, hpow_mul]
        have hp1_t : p1Poly k t 1 ≠ 0 := fun h0 ↦
          hv1 (hv1_eq.symm.trans (by rw [hp1_hom, h0, mul_zero]))
        have htI : t ≠ Complex.I := fun h ↦ hunorm <| by
          rw [hu0_eq, h, mul_pow, Complex.I_sq]; ring
        have htnI : t ≠ -Complex.I := fun h ↦ hunorm <| by
          rw [hu0_eq, h, mul_pow, neg_sq, Complex.I_sq]; ring
        have hcay_eq : cayleyC t ^ k = cayleyC lam := by
          have hlam_eq : lam = invCayleyC (cayleyC t ^ k) := by
            dsimp only [lam]
            rw [← hv0_eq, ← hv1_eq, hp0_hom, hp1_hom, mul_div_mul_left _ _ (pow_ne_zero k hu1),
              p0Poly_div_p1Poly_eq_invCayleyC hk htnI hp1_t]
          have hcay_ne1 : cayleyC t ^ k ≠ 1 := fun h1 ↦ hp1_t <| by
            rw [← eval_QPolyC, eval_QPolyC_eq_zero_iff hk]
            exact ⟨fun h ↦ htnI (eq_neg_of_add_eq_zero_left h), h1⟩
          rw [hlam_eq, cayleyC_invCayleyC hcay_ne1]
        ⟨⟨t, htI, htnI, hcay_eq⟩,
          ⟨u 1, (eq_div_iff hp1_t).mpr (hp1_hom.symm.trans hv1_eq)⟩⟩
      invFun := fun ⟨t, u₁⟩ ↦
        let u : Fin 2 → ℂ := ![t.1 * u₁.1, u₁.1]
        have hp1_t : p1Poly k t.1 1 ≠ 0 := hp1_ne_of_T t
        have hu1_pow : u₁.1 ^ k = v 1 / p1Poly k t.1 1 := u₁.2
        have hratio : p0Poly k t.1 1 / p1Poly k t.1 1 = v 0 / v 1 := by
          rw [p0Poly_div_p1Poly_eq_invCayleyC hk t.2.2.1 hp1_t, t.2.2.2,
            invCayleyC_cayleyC hlamnI]
        have hsmap_u : sMapC2 k u = v := by
          ext i; fin_cases i
          · change p0Poly k (t.1 * u₁.1) (u₁.1 ^ 2) = v 0
            rw [mul_comm t.1 u₁.1, show u₁.1 ^ 2 = u₁.1 ^ 2 * 1 by ring, p0Poly_mul_sq, hu1_pow,
              (div_eq_iff hp1_t).mp hratio]
            field_simp [hv1, hp1_t]
          · change u₁.1 * p1Poly k (t.1 * u₁.1) (u₁.1 ^ 2) = v 1
            rw [mul_comm t.1 u₁.1, show u₁.1 ^ 2 = u₁.1 ^ 2 * 1 by ring, p1Poly_mul_sq hk,
              ← mul_assoc, hpow_mul, hu1_pow, div_mul_cancel₀ _ hp1_t]
        have hsmap_p : sMap k (u, s') = y.1 := Prod.ext hsmap_u rfl
        have hp_mem : (u, s') ∈ wTildeK k := by
          rw [← sMap_preimage_wTilde hk, mem_preimage, hsmap_p]; exact y.2
        ⟨⟨(u, s'), hp_mem⟩, Subtype.ext hsmap_p⟩
      left_inv := fun p ↦ Subtype.ext <| Subtype.ext <| Prod.ext
        (by ext i; fin_cases i; exacts [div_mul_cancel₀ (p.1.1.1 0) p.1.2.1, rfl])
        (congrArg (fun q : ↥wTilde ↦ q.1.2) p.2).symm
      right_inv := fun ⟨t, u₁⟩ ↦ by
        have hp1_t : p1Poly k t.1 1 ≠ 0 := hp1_ne_of_T t
        have hu1_ne : u₁.1 ≠ 0 := fun h0 ↦ div_ne_zero hv1 hp1_t <| by
          have hp : u₁.1 ^ k = v 1 / p1Poly k t.1 1 := u₁.2
          rw [h0, zero_pow (Nat.ne_of_gt hk)] at hp; exact hp.symm
        dsimp only
        refine Sigma.ext (Subtype.ext ?_) ?_
        · change (t.1 * u₁.1) / u₁.1 = t.1
          exact mul_div_cancel_right₀ t.1 hu1_ne
        · refine (Subtype.heq_iff_coe_eq (fun x ↦ ?_)).mpr rfl
          simp only [R, mem_ofPred_eq]
          rw [show (![t.1 * u₁.1, u₁.1] 0) / (![t.1 * u₁.1, u₁.1] 1) = t.1 from
            mul_div_cancel_right₀ t.1 hu1_ne] }
  have _ : Finite T := finite_cayleyC_pow_fiber hk lam
  have _ : ∀ t : T, Finite (R t) := fun t ↦ finite_pow_eq hk (v 1 / p1Poly k t.1 1)
  have _ : Fintype T := Fintype.ofFinite T
  have _ : ∀ t : T, Fintype (R t) := fun t ↦ Fintype.ofFinite (R t)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hR_card : ∀ t : T, Fintype.card (R t) = k := fun t ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_pow_eq_of_ne_zero hk (div_ne_zero hv1 (hp1_ne_of_T t))
  have hT_card : Fintype.card T = k := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_cayleyC_pow_fiber hk hlamI hlamnI
  simp [hR_card, hT_card, sq]

/-- Fiber count on repaired domains: for `1 ≤ k`, every fiber of `sigmaMapOmegaTildeK k hk` has
cardinality `k ^ 2`. -/
theorem natCard_fiber_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) (w : ↥omegaTilde) :
    Nat.card (sigmaMapOmegaTildeK k hk ⁻¹' {w}) = k ^ 2 := by
  obtain ⟨y, hy⟩ := isDoubleCover_rhoWTilde.surjective w
  let ψ : (sMapWTildeK k hk ⁻¹' {y}) → (sigmaMapOmegaTildeK k hk ⁻¹' {w}) := fun p ↦
    ⟨rhoWTildeK k p.1, by
      change sigmaMapOmegaTildeK k hk (rhoWTildeK k p.1) = w
      have hc : rhoWTilde (sMapWTildeK k hk p.1) = sigmaMapOmegaTildeK k hk (rhoWTildeK k p.1) :=
        congrFun (rhoWTilde_comp_sMapWTildeK hk) p.1
      rw [← hc, p.2, hy]⟩
  have hψ_inj : Injective ψ := fun p₁ p₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext
    have hs_eq : p₁.1.1.2 = p₂.1.1.2 :=
      (congrArg (fun q : ↥wTilde ↦ q.1.2) p₁.2).trans
        (congrArg (fun q : ↥wTilde ↦ q.1.2) p₂.2).symm
    have hrho : rhoMap p₁.1.1 = rhoMap p₂.1.1 :=
      congrArg (fun z : sigmaMapOmegaTildeK k hk ⁻¹' {w} ↦ z.1.1) h
    refine Prod.ext (funext fun i ↦ ?_) hs_eq
    fin_cases i
    · simpa using congrFun hrho 0
    · change p₁.1.1.1 1 = p₂.1.1.1 1
      have h1 : p₁.1.1.1 1 * p₁.1.1.2.1 1 = p₂.1.1.1 1 * p₁.1.1.2.1 1 := by
        simpa [hs_eq] using congrFun hrho 1
      have h2 : p₁.1.1.1 1 * p₁.1.1.2.1 2 = p₂.1.1.1 1 * p₁.1.1.2.1 2 := by
        simpa [hs_eq] using congrFun hrho 2
      have h3 : p₁.1.1.1 1 * p₁.1.1.2.1 3 = p₂.1.1.1 1 * p₁.1.1.2.1 3 := by
        simpa [hs_eq] using congrFun hrho 3
      have hsq : p₁.1.1.2.1 1 ^ 2 + p₁.1.1.2.1 2 ^ 2 + p₁.1.1.2.1 3 ^ 2 = 1 := p₁.1.1.2.2.2
      linear_combination p₁.1.1.2.1 1 * h1 + p₁.1.1.2.1 2 * h2 + p₁.1.1.2.1 3 * h3 -
        (p₁.1.1.1 1 - p₂.1.1.1 1) * hsq
  have hψ_surj : Surjective ψ := fun z ↦ by
    obtain ⟨p, hp⟩ := (isDoubleCover_rhoWTildeK k).surjective z.1
    have hrho_s : rhoMap (sMap k p.1) = rhoMap y.1 := by
      rw [rhoMap_sMap, ← val_rhoWTildeK k p, hp, ← val_sigmaMapOmegaTildeK k hk z.1, z.2, ← hy,
        val_rhoWTilde]
    have hpair := fiber_rhoMap_eq_pair y.2.1 (vecSq_rhoMap y.1).symm
    have hmem_s : sMap k p.1 ∈ rhoMap ⁻¹' {rhoMap y.1} := hrho_s
    have hmem_y : y.1 ∈ rhoMap ⁻¹' {rhoMap y.1} := rfl
    rw [hpair, mem_insert_iff, mem_singleton_iff] at hmem_s hmem_y
    have hy_pos : y.1 = rhoSec (rhoMap y.1) (y.1.1 1) y.2.1 (vecSq_rhoMap y.1).symm := by
      rcases hmem_y with hpos | hneg
      · exact hpos
      · exfalso
        have h1 : y.1.1 1 = -y.1.1 1 := congrFun (congrArg Prod.fst hneg) 1
        exact y.2.1
          ((mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * y.1.1 1 = 0)).resolve_left
            two_ne_zero)
    rcases hmem_s with hpos | hneg
    · exact ⟨⟨p, Subtype.ext (hpos.trans hy_pos.symm)⟩, Subtype.ext hp⟩
    · let p'raw : (Fin 2 → ℂ) × ↥complexUnitSphere :=
        (![p.1.1 0, -p.1.1 1], ⟨-p.1.2.1, neg_mem_complexUnitSphere_iff.mpr p.1.2.2⟩)
      have hp'_mem : p'raw ∈ wTildeK k := by
        rw [← rhoMap_preimage_omegaTildeK k, mem_preimage, rhoMap_neg_swap,
          ← val_rhoWTildeK k p, hp]
        exact z.1.2
      have hsp' : sMap k p'raw = y.1 := by
        rw [hy_pos]
        refine Prod.ext ?_ (Subtype.ext (funext fun i ↦ ?_))
        · have hu : sMapC2 k p.1.1 = ![rhoMap y.1 0, -y.1.1 1] := congrArg Prod.fst hneg
          change sMapC2 k ![p.1.1 0, -p.1.1 1] = ![rhoMap y.1 0, y.1.1 1]
          rw [sMapC2_neg_one, hu]; ext i; fin_cases i <;> simp
        · have hs : p.1.2.1 = fun i ↦ if i = 0 then 0 else rhoMap y.1 i / (-y.1.1 1) :=
            congrArg (fun q : (Fin 2 → ℂ) × ↥complexUnitSphere ↦ q.2.1) hneg
          change -(p.1.2.1 i) = if i = 0 then 0 else rhoMap y.1 i / y.1.1 1
          rw [hs]; by_cases hi : i = 0 <;> simp [hi, div_neg]
      exact ⟨⟨⟨p'raw, hp'_mem⟩, Subtype.ext hsp'⟩,
        Subtype.ext (Subtype.ext (by change rhoMap p'raw = z.1.1; rw [rhoMap_neg_swap,
          ← val_rhoWTildeK k p, hp]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)]
  exact natCard_fiber_sMapWTildeK hk y

/-- Pullback fiber count onto the paper's literal domain $\Omega$: for `1 ≤ k`, every fiber of
`sigmaMapOmegaPaperPreimageK k` has cardinality `k ^ 2`. -/
theorem natCard_fiber_sigmaMapOmegaPaperPreimageK {k : ℕ} (hk : 1 ≤ k) (w : ↥omegaPaper) :
    Nat.card (sigmaMapOmegaPaperPreimageK k ⁻¹' {w}) = k ^ 2 := by
  let w' : ↥omegaTilde := ⟨w.1, omegaPaper_subset_omegaTilde w.2⟩
  let e : (sigmaMapOmegaPaperPreimageK k ⁻¹' {w}) ≃ (sigmaMapOmegaTildeK k hk ⁻¹' {w'}) :=
    { toFun := fun z ↦
        ⟨⟨z.1.1, omegaPaperPreimageK_subset_omegaTildeK hk z.1.2⟩,
          Subtype.ext (by
            have h : sigmaMap k z.1.1 = w.1 := congrArg Subtype.val z.2
            exact h)⟩
      invFun := fun z ↦
        ⟨⟨z.1.1, by
            have h : sigmaMap k z.1.1 = w.1 := congrArg Subtype.val z.2
            rw [mem_omegaPaperPreimageK_iff, h]; exact w.2⟩,
          Subtype.ext (by
            have h : sigmaMap k z.1.1 = w.1 := congrArg Subtype.val z.2
            exact h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]
  exact natCard_fiber_sigmaMapOmegaTildeK hk w'

/-- `sigmaMapOmegaTildeK k hk` is a local homeomorphism. -/
theorem isLocalHomeomorph_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    IsLocalHomeomorph (sigmaMapOmegaTildeK k hk) :=
  isLocalHomeomorph_mapsTo_of_isLocalHomeomorphOn (isOpen_omegaTildeK k) isOpen_omegaTilde
    (mapsTo_sigmaMap_omegaTildeK hk)
    (isLocalHomeomorphOn_sigmaMap hk (isOpen_omegaTildeK k) fun _ hz ↦
      ⟨pow_ne_zero (k - 1) hz.2.1, hz.2.2⟩)

/-- Power covering map on repaired domains: for `1 ≤ k`,
`sigmaMapOmegaTildeK k hk : ↥(omegaTildeK k) → ↥omegaTilde` is a covering map. -/
theorem isCoveringMap_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    IsCoveringMap (sigmaMapOmegaTildeK k hk) :=
  isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq (pow_pos hk 2)
    (isLocalHomeomorph_sigmaMapOmegaTildeK hk) (natCard_fiber_sigmaMapOmegaTildeK hk)

/-- For `1 ≤ k`, `sigmaMapOmegaTildeK k hk` has covering degree `k ^ 2`. -/
theorem degree_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) (w : ↥omegaTilde) :
    (isCoveringMap_sigmaMapOmegaTildeK hk).degree w = k ^ 2 :=
  degree_eq_of_natCard_fiber_eq (pow_pos hk 2)
    (isLocalHomeomorph_sigmaMapOmegaTildeK hk) (natCard_fiber_sigmaMapOmegaTildeK hk) w

/-- `sigmaMapOmegaTildeK k hk` is a finite cover (`TauCeti.IsFiniteCover`). -/
theorem isFiniteCover_sigmaMapOmegaTildeK {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.IsFiniteCover (sigmaMapOmegaTildeK k hk) := by
  refine ⟨isCoveringMap_sigmaMapOmegaTildeK hk, fun w ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨⟨z, hz⟩, -⟩ :=
      Nat.card_pos_iff.mp (by rw [natCard_fiber_sigmaMapOmegaTildeK hk w]; exact pow_pos hk 2)
    exact ⟨z, hz⟩
  · exact (Nat.card_pos_iff.mp
      (by rw [natCard_fiber_sigmaMapOmegaTildeK hk w]; exact pow_pos hk 2)).2

/-- Lifted power covering map: for `1 ≤ k`, `sMapWTildeK k hk : ↥(wTildeK k) → ↥wTilde` is a
covering map. -/
theorem isCoveringMap_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) : IsCoveringMap (sMapWTildeK k hk) := by
  have _ : LocallyConnectedSpace ↥omegaTilde := isOpen_omegaTilde.locallyConnectedSpace
  have _ : LocallyConnectedSpace ↥wTilde :=
    isDoubleCover_rhoWTilde.isCoveringMap.locallyConnectedSpace
  have hp : IsCoveringMap (sigmaMapOmegaTildeK k hk ∘ rhoWTildeK k) :=
    ((isFiniteCover_sigmaMapOmegaTildeK hk).comp
      (isDoubleCover_rhoWTildeK k).isFiniteCover).isCoveringMap
  exact IsCoveringMap.of_comp_eq hp isDoubleCover_rhoWTilde.isCoveringMap
    (continuous_sMapWTildeK hk) (rhoWTilde_comp_sMapWTildeK hk)

/-- For `1 ≤ k`, `sMapWTildeK k hk` has covering degree `k ^ 2`. -/
theorem degree_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) (y : ↥wTilde) :
    (isCoveringMap_sMapWTildeK hk).degree y = k ^ 2 := by
  rw [IsCoveringMap.degree_apply, natCard_fiber_sMapWTildeK hk y]

/-- `sMapWTildeK k hk` is a finite cover (`TauCeti.IsFiniteCover`). -/
theorem isFiniteCover_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.IsFiniteCover (sMapWTildeK k hk) := by
  refine ⟨isCoveringMap_sMapWTildeK hk, fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨p, hp⟩, -⟩ :=
      Nat.card_pos_iff.mp (by rw [natCard_fiber_sMapWTildeK hk y]; exact pow_pos hk 2)
    exact ⟨p, hp⟩
  · exact (Nat.card_pos_iff.mp
      (by rw [natCard_fiber_sMapWTildeK hk y]; exact pow_pos hk 2)).2

/-- Pullback covering map onto the paper's literal domain $\Omega$: for `1 ≤ k`,
`sigmaMapOmegaPaperPreimageK k : ↥(omegaPaperPreimageK k) → ↥omegaPaper` is a covering map. -/
theorem isCoveringMap_sigmaMapOmegaPaperPreimageK {k : ℕ} (hk : 1 ≤ k) :
    IsCoveringMap (sigmaMapOmegaPaperPreimageK k) :=
  isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq (pow_pos hk 2)
    (isLocalHomeomorph_mapsTo_of_isLocalHomeomorphOn (isOpen_omegaPaperPreimageK k)
      isOpen_omegaPaper (fun _ h ↦ h)
      (isLocalHomeomorphOn_sigmaMap hk (isOpen_omegaPaperPreimageK k) fun _ hz ↦
        let hz' := omegaPaperPreimageK_subset_omegaTildeK hk hz
        ⟨pow_ne_zero (k - 1) hz'.2.1, hz'.2.2⟩))
    (natCard_fiber_sigmaMapOmegaPaperPreimageK hk)

/-- Pullback covering degree onto the paper's literal domain $\Omega$: `k ^ 2`. -/
theorem degree_sigmaMapOmegaPaperPreimageK {k : ℕ} (hk : 1 ≤ k) (w : ↥omegaPaper) :
    (isCoveringMap_sigmaMapOmegaPaperPreimageK hk).degree w = k ^ 2 := by
  rw [IsCoveringMap.degree_apply, natCard_fiber_sigmaMapOmegaPaperPreimageK hk w]

end PowerCoveringMaps

end Papers.arxiv_2109_06920
