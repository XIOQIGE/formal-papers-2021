module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.Magnus
public import Papers.arxiv_2102_12655.Adiabatic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Eigenstate Trotter Bounds (Corollary 1) and Subspace Leakage Rate (Theorem 1)

This module proves the spectral perturbation gap-persistence lemma for isolated eigenvalues, the
Appendix C overlap spectral decomposition, Corollary 1 (long-time $L$-independent eigenstate
fidelity and phase error bounds), and Theorem 1 (multi-state subspace leakage rate bound) from
Changhao Yi and Elizabeth Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation*
(`arXiv:2102.12655`), unconditionally under standard Lean axioms.

## Main results

* `intervalSpectralProj_rankOne_perturbed`: rank-1 spectral projector persistence and half-gap
  preservation under any Hermitian perturbation $\|A - H\| < g / 4$.
* `eigenstate_overlap_spectral_decomp`: Appendix C (`main.tex:518-534`) overlap expansion
  $\langle\psi_k|U(L\delta t)^\dagger T(\delta t)^L|\psi_k\rangle =
  \sum_j e^{i(E_k - \widetilde{E}_j) L\delta t} |\langle\psi_k|\widetilde{\psi}_j\rangle|^2$.
* `eigenstate_trotter_bounds`: Corollary 1 (`main.tex:159-171`, Appendix C), proving
  $f \le \min\{\frac{256}{9}(h\delta t / g)^2, (\frac{4}{3} L h \delta t^2)^2\}$ and
  $|\theta| \le \frac{4\pi\sqrt{2}}{3} L h \delta t^2$.
* `leakage_rate_bound`: Theorem 1 (`main.tex:173-187`, Appendix D), proving
  $1 - \mathrm{Re}\,\mathrm{Tr}(T(\delta t)^L \rho T(\delta t)^{L\dagger} P) \le
  4\|P_{\mathrm{eff}}(\delta t) - P\|^2 \le \frac{64}{9} m (h\delta t / g)^2$.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

section Corollary1AndTheorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealCoro :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private lemma toEuclideanLin_eigenvectorBasis' {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (k : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k : EuclideanSpace ℂ ι) := by
  ext i
  simpa [RCLike.real_smul_eq_coe_smul] using congrFun (hH.mulVec_eigenvectorBasis k) i

/-- Trace of a pure-state projection times any matrix: `Tr(|u⟩⟨u| M) = ⟨u, M u⟩`. -/
theorem trace_pureState_mul (u : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) :
    (Cslib.Quantum.pureState u * M).trace = inner ℂ u (M.toEuclideanLin u) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ x, M i x * (u.ofLp x * star (u.ofLp i)) =
    (∑ x, M i x * u.ofLp x) * star (u.ofLp i)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- If `P` commutes with `H_eff`, then `P` commutes with `exactEvolution H_eff s ^ L`. -/
theorem commute_exactEvolution_pow_of_commute {H_eff P : Matrix ι ι ℂ}
    (hcomm : H_eff * P = P * H_eff) (s : ℝ) (L : ℕ) :
    exactEvolution H_eff s ^ L * P = P * exactEvolution H_eff s ^ L := by
  have h1 : Commute ((-Complex.I * (s : ℂ)) • H_eff) P := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hcomm]
  have h2 : Commute (exactEvolution H_eff s) P := by
    rw [exactEvolution_eq]
    exact h1.exp_left
  exact (h2.pow_left L).eq

/-- Spectral gap persistence under perturbation `‖A - H‖ < g / 4` onto the spectral interval
`(E - g / 2, E + g / 2)` around an isolated eigenvalue `E` of `H`. -/
theorem intervalSpectralProj_rankOne_perturbed {H A : Matrix ι ι ℂ} {E g : ℝ}
    {ψ : EuclideanSpace ℂ ι} (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hψ_norm : ‖ψ‖ = 1) (hψ_eig : H.toEuclideanLin ψ = (E : ℂ) • ψ)
    (hgap : HasSpectralGap H (Cslib.Quantum.pureState ψ) g)
    (hpert : ‖A - H‖ < g / 4) :
    let P_A := intervalSpectralProj A (E - g / 2) (E + g / 2)
    (∀ k, hA.eigenvalues k ≠ E - g / 2) ∧
    (∀ k, hA.eigenvalues k ≠ E + g / 2) ∧
    IsSpectralProj A P_A ∧
    Module.finrank ℂ (LinearMap.range P_A.toEuclideanLin) = 1 ∧
    HasSpectralGap A P_A (g / 2) := by
  intro P_A
  set P₀ := Cslib.Quantum.pureState ψ
  have hP₀_spec : IsSpectralProj H P₀ := isSpectralProj_pureState hH hψ_norm hψ_eig
  have hψ_ne : ψ ≠ 0 := by intro h0; simp [h0] at hψ_norm
  have hP₀_ψ : P₀.toEuclideanLin ψ = ψ := by
    rw [pureState_toEuclideanLin_apply, inner_self_eq_norm_sq_to_K, hψ_norm]
    simp
  set e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  have hH_eig_case : ∀ k : Fin (Fintype.card ι),
      hH.eigenvalues₀ k = E ∨ g ≤ |E - hH.eigenvalues₀ k| := by
    intro k
    set j := e.symm k
    have hj : hH.eigenvalues j = hH.eigenvalues₀ k := by
      change hH.eigenvalues₀ (e (e.symm k)) = hH.eigenvalues₀ k
      rw [e.apply_symm_apply]
    rw [← hj]
    set w := (hH.eigenvectorBasis j : EuclideanSpace ℂ ι)
    have hw_ne : w ≠ 0 := by
      have h1 : ‖w‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
      intro h0; simp [h0] at h1
    have hw_H : H.toEuclideanLin w = (hH.eigenvalues j : ℂ) • w :=
      toEuclideanLin_eigenvectorBasis' hH j
    by_cases hje : hH.eigenvalues j = E
    · exact Or.inl hje
    · right
      have hP₀w : P₀.toEuclideanLin w = 0 := by
        have h1 : H.toEuclideanLin (P₀.toEuclideanLin w) = (E : ℂ) • P₀.toEuclideanLin w := by
          rw [pureState_toEuclideanLin_apply, map_smul, hψ_eig, smul_comm]
        have h2 : H.toEuclideanLin (P₀.toEuclideanLin w) =
            (hH.eigenvalues j : ℂ) • P₀.toEuclideanLin w := by
          rw [← toEuclideanLin_mul, hP₀_spec.comm, toEuclideanLin_mul, hw_H, map_smul]
        have h3 : ((E - hH.eigenvalues j : ℝ) : ℂ) • P₀.toEuclideanLin w = 0 := by
          rw [Complex.ofReal_sub, sub_smul, ← h1, ← h2, sub_self]
        rcases smul_eq_zero.mp h3 with hsc | hvec
        · exfalso; exact hje (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)).symm
        · exact hvec
      exact hgap.gap_le ψ w E (hH.eigenvalues j) hψ_ne hw_ne hP₀_ψ hP₀w hψ_eig hw_H
  have hcard_H :
      (Finset.univ.filter fun k : Fin (Fintype.card ι) => hH.eigenvalues₀ k = E).card = 1 := by
    have hcount_eq : ∀ (k₁ k₂ : Fin (Fintype.card ι)),
        hH.eigenvalues₀ k₁ = E → hH.eigenvalues₀ k₂ = E → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂
      by_contra hne
      set i₁ := e.symm k₁
      set i₂ := e.symm k₂
      have hi_ne : i₁ ≠ i₂ := fun h => hne (e.symm.injective h)
      have hev1 : hH.eigenvalues i₁ = E := by
        change hH.eigenvalues₀ (e (e.symm k₁)) = E
        rwa [e.apply_symm_apply]
      have hev2 : hH.eigenvalues i₂ = E := by
        change hH.eigenvalues₀ (e (e.symm k₂)) = E
        rwa [e.apply_symm_apply]
      set v₁ := (hH.eigenvectorBasis i₁ : EuclideanSpace ℂ ι)
      set v₂ := (hH.eigenvectorBasis i₂ : EuclideanSpace ℂ ι)
      have hv_mem : ∀ v : EuclideanSpace ℂ ι, H.toEuclideanLin v = (E : ℂ) • v →
          P₀.toEuclideanLin v = v := by
        intro v hv
        set w := (1 - P₀).toEuclideanLin v
        have hw_P : P₀.toEuclideanLin w = 0 := by
          have hPQ : P₀ * (1 - P₀) = 0 := by simp [mul_sub, hP₀_spec.mul_self]
          rw [← toEuclideanLin_mul, hPQ, map_zero, LinearMap.zero_apply]
        have hw_H : H.toEuclideanLin w = (E : ℂ) • w := by
          have hcommQ : H * (1 - P₀) = (1 - P₀) * H := by simp [mul_sub, sub_mul, hP₀_spec.comm]
          rw [← toEuclideanLin_mul, hcommQ, toEuclideanLin_mul, hv, map_smul]
        have hw0 : w = 0 := by
          by_contra hw_ne
          have hle := hgap.gap_le ψ w E E hψ_ne hw_ne hP₀_ψ hw_P hψ_eig hw_H
          simp only [sub_self, abs_zero] at hle
          linarith [hgap.pos]
        have hsub : v - P₀.toEuclideanLin v = 0 := by
          simpa [w, map_sub, LinearMap.sub_apply, toEuclideanLin_one] using hw0
        exact (sub_eq_zero.mp hsub).symm
      have h1 : v₁ = inner ℂ ψ v₁ • ψ := by
        have h := hv_mem v₁ (by simpa [hev1] using toEuclideanLin_eigenvectorBasis' hH i₁)
        rw [pureState_toEuclideanLin_apply] at h
        exact h.symm
      have h2 : v₂ = inner ℂ ψ v₂ • ψ := by
        have h := hv_mem v₂ (by simpa [hev2] using toEuclideanLin_eigenvectorBasis' hH i₂)
        rw [pureState_toEuclideanLin_apply] at h
        exact h.symm
      have horth : inner ℂ v₁ v₂ = 0 := hH.eigenvectorBasis.orthonormal.2 hi_ne
      have hn1 : ‖v₁‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₁
      have hn2 : ‖v₂‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₂
      have hc1 : ‖inner ℂ ψ v₁‖ = 1 := by
        have := congrArg norm h1; rw [hn1, norm_smul, hψ_norm, mul_one] at this; exact this.symm
      have hc2 : ‖inner ℂ ψ v₂‖ = 1 := by
        have := congrArg norm h2; rw [hn2, norm_smul, hψ_norm, mul_one] at this; exact this.symm
      rw [h1, h2, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm] at horth
      norm_num at horth
      rcases horth with h0 | h0
      · rw [norm_inner_symm, h0, norm_zero] at hc1; exact zero_ne_one hc1
      · rw [h0, norm_zero] at hc2; exact zero_ne_one hc2
    have hex : ∃ k : Fin (Fintype.card ι), hH.eigenvalues₀ k = E := by
      have hrepr := (hH.eigenvectorBasis.sum_repr' ψ).symm
      have hexj : ∃ j : ι, inner ℂ (hH.eigenvectorBasis j) ψ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hψ_ne; rw [hrepr]; exact Finset.sum_eq_zero fun j _ => by simp [hall j]
      rcases hexj with ⟨j, hj⟩
      have h1 : inner ℂ (hH.eigenvectorBasis j) (H.toEuclideanLin ψ) =
          (E : ℂ) * inner ℂ (hH.eigenvectorBasis j) ψ := by
        rw [hψ_eig, inner_smul_right]
      have h2 : inner ℂ (hH.eigenvectorBasis j) (H.toEuclideanLin ψ) =
          (hH.eigenvalues j : ℂ) * inner ℂ (hH.eigenvectorBasis j) ψ := by
        rw [inner_toEuclideanLin_hermitian hH, toEuclideanLin_eigenvectorBasis' hH j,
          inner_smul_left, Complex.conj_ofReal]
      have h3 : ((hH.eigenvalues j - E : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis j) ψ = 0 := by
        rw [Complex.ofReal_sub, sub_mul, ← h2, ← h1, sub_self]
      rcases mul_eq_zero.mp h3 with hsc | h0
      · exact ⟨e j, sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)⟩
      · exact absurd h0 hj
    rcases hex with ⟨k₀, hk₀⟩
    have hfilt :
        (Finset.univ.filter fun k : Fin (Fintype.card ι) => hH.eigenvalues₀ k = E) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => hcount_eq k k₀ hk hk₀, fun h => h ▸ hk₀⟩
    rw [hfilt, Finset.card_singleton]
  have hA_eig0_case : ∀ k : Fin (Fintype.card ι),
      (hH.eigenvalues₀ k = E → |hA.eigenvalues₀ k - E| < g / 4) ∧
      (hH.eigenvalues₀ k ≠ E → 3 * g / 4 < |hA.eigenvalues₀ k - E|) := by
    intro k
    have hw := weyl_eigenvalue_bound hH hA k
    constructor
    · intro hk
      rw [hk] at hw; linarith
    · intro hk
      rcases hH_eig_case k with heq | hge
      · exact absurd heq hk
      · have htri : |E - hH.eigenvalues₀ k| ≤
            |hA.eigenvalues₀ k - hH.eigenvalues₀ k| + |hA.eigenvalues₀ k - E| := by
          have h1 : E - hH.eigenvalues₀ k =
              (hA.eigenvalues₀ k - hH.eigenvalues₀ k) - (hA.eigenvalues₀ k - E) := by ring
          rw [h1]; exact abs_sub _ _
        linarith
  have hA_unsorted : ∀ j : ι,
      |hA.eigenvalues j - E| < g / 4 ∨ 3 * g / 4 < |hA.eigenvalues j - E| := by
    intro j
    by_cases hk : hH.eigenvalues₀ (e j) = E
    · exact Or.inl ((hA_eig0_case (e j)).1 hk)
    · exact Or.inr ((hA_eig0_case (e j)).2 hk)
  have ha_ne : ∀ j, hA.eigenvalues j ≠ E - g / 2 := by
    intro j hj
    rcases hA_unsorted j with h1 | h2
    · rw [hj, show E - g / 2 - E = -(g / 2) by ring, abs_neg,
        abs_of_pos (by linarith [hgap.pos])] at h1
      linarith [hgap.pos]
    · rw [hj, show E - g / 2 - E = -(g / 2) by ring, abs_neg,
        abs_of_pos (by linarith [hgap.pos])] at h2
      linarith [hgap.pos]
  have hb_ne : ∀ j, hA.eigenvalues j ≠ E + g / 2 := by
    intro j hj
    rcases hA_unsorted j with h1 | h2
    · rw [hj, show E + g / 2 - E = g / 2 by ring, abs_of_pos (by linarith [hgap.pos])] at h1
      linarith [hgap.pos]
    · rw [hj, show E + g / 2 - E = g / 2 by ring, abs_of_pos (by linarith [hgap.pos])] at h2
      linarith [hgap.pos]
  have hP_A_spec : IsSpectralProj A P_A :=
    isSpectralProj_intervalSpectralProj hA (by linarith [hgap.pos]) ha_ne hb_ne
  have hPA_on_basis : ∀ j : ι,
      P_A.toEuclideanLin (hA.eigenvectorBasis j) =
        if E - g / 2 < hA.eigenvalues j ∧ hA.eigenvalues j < E + g / 2
        then (hA.eigenvectorBasis j : EuclideanSpace ℂ ι) else 0 := by
    intro j
    have hspec := intervalSpectralProj_spectral hA (by linarith [hgap.pos]) ha_ne hb_ne
    rw [show P_A = _ from hspec]
    set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU_left : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    have hbA_eq : (hA.eigenvectorBasis j : EuclideanSpace ℂ ι) =
        U.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) := by
      ext i
      simp [U, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
    rw [hbA_eq, ← toEuclideanLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one,
      toEuclideanLin_mul]
    have hdiag : (Matrix.diagonal (fun k => ((if E - g / 2 < hA.eigenvalues k ∧
        hA.eigenvalues k < E + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ))).toEuclideanLin
        (EuclideanSpace.single j (1 : ℂ)) =
        ((if E - g / 2 < hA.eigenvalues j ∧ hA.eigenvalues j < E + g / 2
          then (1 : ℝ) else 0 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
      ext i
      by_cases hij : i = j
      · subst hij
        by_cases hc : E - g / 2 < hA.eigenvalues i ∧ hA.eigenvalues i < E + g / 2 <;>
          simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hc]
      · split_ifs <;> simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hij]
    rw [hdiag, map_smul]
    split_ifs <;> simp
  have hin_iff : ∀ j : ι,
      (E - g / 2 < hA.eigenvalues j ∧ hA.eigenvalues j < E + g / 2) ↔
        hH.eigenvalues₀ (e j) = E := by
    intro j
    constructor
    · intro ⟨h1, h2⟩
      by_contra hne
      have hgt : 3 * g / 4 < |hA.eigenvalues j - E| := (hA_eig0_case (e j)).2 hne
      rcases lt_abs.mp hgt with ha | hb <;> linarith
    · intro hk
      have hlt : |hA.eigenvalues j - E| < g / 4 := (hA_eig0_case (e j)).1 hk
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ⟨by linarith [hgap.pos], by linarith [hgap.pos]⟩
  have hex_j₀ : ∃! j₀ : ι, E - g / 2 < hA.eigenvalues j₀ ∧ hA.eigenvalues j₀ < E + g / 2 := by
    have hcard_j : (Finset.univ.filter fun j : ι => hH.eigenvalues₀ (e j) = E).card = 1 := by
      have hbij : (Finset.univ.filter fun j : ι => hH.eigenvalues₀ (e j) = E).card =
          (Finset.univ.filter fun k : Fin (Fintype.card ι) => hH.eigenvalues₀ k = E).card :=
        Finset.card_bij (fun j _ => e j) (fun j hj => by simpa using hj)
          (fun j₁ _ j₂ _ h => e.injective h)
          (fun k hk => ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩)
      rw [hbij, hcard_H]
    rcases Finset.card_eq_one.mp hcard_j with ⟨j₀, hj₀⟩
    refine ⟨j₀, (hin_iff j₀).mpr (by
      have : j₀ ∈ Finset.univ.filter fun j : ι => hH.eigenvalues₀ (e j) = E := by rw [hj₀]; simp
      simpa using this), fun j hj => ?_⟩
    have : j ∈ Finset.univ.filter fun j : ι => hH.eigenvalues₀ (e j) = E := by
      simp [(hin_iff j).mp hj]
    rw [hj₀, Finset.mem_singleton] at this
    exact this
  rcases hex_j₀ with ⟨j₀, hj₀_in, hj₀_uniq⟩
  have hrank : Module.finrank ℂ (LinearMap.range P_A.toEuclideanLin) = 1 := by
    have hrange_eq : LinearMap.range P_A.toEuclideanLin =
        Submodule.span ℂ {(hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : v = ∑ j : ι, inner ℂ (hA.eigenvectorBasis j) v •
            (hA.eigenvectorBasis j : EuclideanSpace ℂ ι) := (hA.eigenvectorBasis.sum_repr' v).symm
        rw [hv, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul, hPA_on_basis j]
        by_cases hj : E - g / 2 < hA.eigenvalues j ∧ hA.eigenvalues j < E + g / 2
        · simp only [hj, and_self, ↓reduceIte]
          rw [hj₀_uniq j hj]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · simp only [hj, ↓reduceIte, smul_zero]; exact Submodule.zero_mem _
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨hA.eigenvectorBasis j₀, by rw [hPA_on_basis j₀]; simp [hj₀_in]⟩
    rw [hrange_eq]
    have hne : (hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι) ≠ 0 := by
      have h1 : ‖(hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)‖ = 1 :=
        hA.eigenvectorBasis.orthonormal.1 j₀
      intro h0; simp [h0] at h1
    exact finrank_span_singleton hne
  have hgap_A : HasSpectralGap A P_A (g / 2) := by
    refine ⟨by linarith [hgap.pos], fun u v μ ν hu_ne hv_ne huP hvP huA hvA => ?_⟩
    have hμ : μ = hA.eigenvalues j₀ := by
      have hspan : u ∈ Submodule.span ℂ {(hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)} := by
        have hv : u = ∑ j : ι, inner ℂ (hA.eigenvectorBasis j) u •
            (hA.eigenvectorBasis j : EuclideanSpace ℂ ι) := (hA.eigenvectorBasis.sum_repr' u).symm
        rw [← huP, hv, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_smul, hPA_on_basis j]
        by_cases hj : E - g / 2 < hA.eigenvalues j ∧ hA.eigenvalues j < E + g / 2
        · simp only [hj, and_self, ↓reduceIte]
          rw [hj₀_uniq j hj]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · simp only [hj, ↓reduceIte, smul_zero]; exact Submodule.zero_mem _
      rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
      have h1 : A.toEuclideanLin (c • (hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)) =
          (hA.eigenvalues j₀ : ℂ) • (c • (hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)) := by
        rw [map_smul, toEuclideanLin_eigenvectorBasis' hA j₀, smul_comm]
      have h2 : ((μ - hA.eigenvalues j₀ : ℝ) : ℂ) •
          (c • (hA.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)) = 0 := by
        rw [Complex.ofReal_sub, sub_smul, ← huA, ← h1, sub_self]
      rcases smul_eq_zero.mp h2 with hsc | hvec
      · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)
      · exact absurd hvec hu_ne
    have hν : ∃ j : ι, j ≠ j₀ ∧ ν = hA.eigenvalues j := by
      have hv_repr := (hA.eigenvectorBasis.sum_repr' v).symm
      have hex : ∃ j : ι, inner ℂ (hA.eigenvectorBasis j) v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hv_ne; rw [hv_repr]; exact Finset.sum_eq_zero fun j _ => by simp [hall j]
      rcases hex with ⟨j, hj⟩
      have hj_ne : j ≠ j₀ := by
        intro hEq; subst hEq
        have h0 : inner ℂ (hA.eigenvectorBasis j) (P_A.toEuclideanLin v) = 0 := by
          rw [hvP, inner_zero_right]
        rw [inner_toEuclideanLin_hermitian hP_A_spec.isHermitian, hPA_on_basis j] at h0
        simp only [hj₀_in, and_self, ↓reduceIte] at h0
        exact hj h0
      have hinner : ((ν - hA.eigenvalues j : ℝ) : ℂ) * inner ℂ (hA.eigenvectorBasis j) v = 0 := by
        have h1 : inner ℂ (hA.eigenvectorBasis j) (A.toEuclideanLin v) =
            (ν : ℂ) * inner ℂ (hA.eigenvectorBasis j) v := by
          rw [hvA, inner_smul_right]
        have h2 : inner ℂ (hA.eigenvectorBasis j) (A.toEuclideanLin v) =
            (hA.eigenvalues j : ℂ) * inner ℂ (hA.eigenvectorBasis j) v := by
          rw [inner_toEuclideanLin_hermitian hA, toEuclideanLin_eigenvectorBasis' hA j,
            inner_smul_left, Complex.conj_ofReal]
        rw [Complex.ofReal_sub, sub_mul, ← h1, ← h2, sub_self]
      rcases mul_eq_zero.mp hinner with hsc | h0
      · exact ⟨j, hj_ne, sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)⟩
      · exact absurd h0 hj
    rcases hν with ⟨j, hj_ne, rfl⟩
    rw [hμ]
    have hμ_in : |hA.eigenvalues j₀ - E| < g / 4 :=
      (hA_eig0_case (e j₀)).1 ((hin_iff j₀).mp hj₀_in)
    have hν_out : 3 * g / 4 < |hA.eigenvalues j - E| :=
      (hA_eig0_case (e j)).2 fun heq => hj_ne (hj₀_uniq j ((hin_iff j).mpr heq))
    have htri : |hA.eigenvalues j - E| ≤
        |hA.eigenvalues j₀ - hA.eigenvalues j| + |hA.eigenvalues j₀ - E| := by
      have h1 : hA.eigenvalues j - E =
          (hA.eigenvalues j₀ - E) - (hA.eigenvalues j₀ - hA.eigenvalues j) := by ring
      rw [h1]
      linarith [abs_sub (hA.eigenvalues j₀ - E) (hA.eigenvalues j₀ - hA.eigenvalues j)]
    linarith
  exact ⟨ha_ne, hb_ne, hP_A_spec, hrank, hgap_A⟩

/-- Appendix C overlap spectral decomposition (`main.tex:518-534`):
for any eigenstate `|ψ_k⟩` of `H` with eigenvalue `E_k` and any Hermitian effective Hamiltonian
`H̃` with `exp(-i H̃ δt) = T(δt)`, the overlap `⟨ψ_k | U(L δt)† T(δt)^L | ψ_k⟩` decomposes as
`∑_j exp(i (E_k - Ẽ_j) L δt) |⟨ψ_k | ψ̃_j⟩|²`. -/
theorem eigenstate_overlap_spectral_decomp {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    {H_eff : Matrix ι ι ℂ} (hHeff : H_eff.IsHermitian) {δt : ℝ}
    (hgen : exactEvolution H_eff δt = trotterStep H δt) (L : ℕ)
    {ψ_k : EuclideanSpace ℂ ι} {E_k : ℝ}
    (hψ_eig : (hamiltonianSum H).toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k) :
    stateOverlap (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)) (trotterStep H δt ^ L) ψ_k =
      ∑ j : ι, Complex.exp (Complex.I * ((E_k - hHeff.eigenvalues j : ℝ) : ℂ) *
          (((L : ℝ) * δt : ℝ) : ℂ)) *
        ((‖inner ℂ ψ_k (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
  rw [stateOverlap_eq, ← hgen, exactEvolution_pow,
    exactEvolution_toEuclideanLin_eigen hψ_eig ((L : ℝ) * δt)]
  set t : ℝ := (L : ℝ) * δt
  have hrepr : ψ_k = ∑ j : ι, inner ℂ (hHeff.eigenvectorBasis j) ψ_k •
      (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) :=
    (hHeff.eigenvectorBasis.sum_repr' ψ_k).symm
  have hTψ : (exactEvolution H_eff t).toEuclideanLin ψ_k =
      ∑ j : ι, (Complex.exp (-Complex.I * (hHeff.eigenvalues j : ℂ) * (t : ℂ)) *
          inner ℂ (hHeff.eigenvectorBasis j) ψ_k) •
        (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, exactEvolution_toEuclideanLin_eigen (toEuclideanLin_eigenvectorBasis' hHeff j) t,
      smul_smul, mul_comm]
  rw [hTψ, inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (-Complex.I * (E_k : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (E_k : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [mul_assoc]
  rw [hconj_exp]
  have hinner_sq : inner ℂ (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) ψ_k *
      inner ℂ ψ_k (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) =
      ((‖inner ℂ ψ_k (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) ψ_k,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp_mul : Complex.exp (Complex.I * (E_k : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (hHeff.eigenvalues j : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((E_k - hHeff.eigenvalues j : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc
    Complex.exp (Complex.I * (E_k : ℂ) * (t : ℂ)) *
        (Complex.exp (-Complex.I * (hHeff.eigenvalues j : ℂ) * (t : ℂ)) *
          inner ℂ (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) ψ_k *
          inner ℂ ψ_k (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι))
        = (Complex.exp (Complex.I * (E_k : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (hHeff.eigenvalues j : ℂ) * (t : ℂ))) *
          (inner ℂ (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι) ψ_k *
            inner ℂ ψ_k (hHeff.eigenvectorBasis j : EuclideanSpace ℂ ι)) := by ring
    _ = _ := by rw [hexp_mul, hinner_sq]

/-- **Corollary 1 (Eigenstate as initial state, `main.tex:159-171`, Appendix C)**:
For any Hamiltonian `H = ∑ H_n` and any unit eigenstate `|ψ_k⟩` separated from the rest of the
spectrum by a spectral gap `g > 0`, under the small-step condition
`0 ≤ δt`, `δt * (‖H‖ + α δt + β δt²) ≤ 1 / 32`, the Trotterized evolution `T(δt)^L |ψ_k⟩` satisfies:
1. Exact orthogonal state decomposition `T(δt)^L |ψ_k⟩ = √(1-f) e^{iθ} U(L δt) |ψ_k⟩ + √f |ψ_k^⊥⟩`.
2. Phase error bound `|θ| ≤ (4 π √2 / 3) * L * h * δt²`.
3. Fidelity error bound `f ≤ min ((256 / 9) * (h * δt / g)²) (((4 / 3) * L * h * δt²)²)`,
   independent of `L` in the long-time regime. -/
theorem eigenstate_trotter_bounds {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (L : ℕ) {ψ_k : EuclideanSpace ℂ ι} {E_k g : ℝ}
    (hψ_norm : ‖ψ_k‖ = 1)
    (hψ_eig : (hamiltonianSum H).toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k)
    (hgap : HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ_k) g) :
    let U := exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)
    let V := trotterStep H δt ^ L
    let h := magnusHParam H δt
    (∃ ψ_perp : EuclideanSpace ℂ ι, inner ℂ (U.toEuclideanLin ψ_k) ψ_perp = 0 ∧
      ‖ψ_perp‖ ≤ 1 ∧ (fidelityError U V ψ_k ≠ 0 → ‖ψ_perp‖ = 1) ∧
      V.toEuclideanLin ψ_k =
        ((Real.sqrt (1 - fidelityError U V ψ_k) : ℝ) : ℂ) •
          (Complex.exp (Complex.I * (phaseError U V ψ_k : ℂ)) • U.toEuclideanLin ψ_k) +
        ((Real.sqrt (fidelityError U V ψ_k) : ℝ) : ℂ) • ψ_perp) ∧
    |phaseError U V ψ_k| ≤ Real.pi * Real.sqrt 2 * ((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) ∧
    fidelityError U V ψ_k ≤
      min ((256 / 9 : ℝ) * (h * δt / g) ^ 2) (((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) ^ 2) := by
  intro U V h
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ :=
    exactEvolution_mem_unitaryGroup (isHermitian_hamiltonianSum hH) _
  have hV_mem : V ∈ Matrix.unitaryGroup ι ℂ :=
    Submonoid.pow_mem _ (trotterStep_mem_unitaryGroup hH δt) L
  have hdecomp : ∃ ψ_perp : EuclideanSpace ℂ ι, inner ℂ (U.toEuclideanLin ψ_k) ψ_perp = 0 ∧
      ‖ψ_perp‖ ≤ 1 ∧ (fidelityError U V ψ_k ≠ 0 → ‖ψ_perp‖ = 1) ∧
      V.toEuclideanLin ψ_k =
        ((Real.sqrt (1 - fidelityError U V ψ_k) : ℝ) : ℂ) •
          (Complex.exp (Complex.I * (phaseError U V ψ_k : ℂ)) • U.toEuclideanLin ψ_k) +
        ((Real.sqrt (fidelityError U V ψ_k) : ℝ) : ℂ) • ψ_perp := by
    rcases unitary_state_decomposition hU_mem hV_mem hψ_norm with
      ⟨ψ_p, horth, hle, hne, heq⟩
    refine ⟨U.toEuclideanLin ψ_p, ?_, ?_, ?_, ?_⟩
    · have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
      have hb := LinearMap.adjoint_inner_right (A := U.toEuclideanLin) ψ_k (U.toEuclideanLin ψ_p)
      rw [← ha] at hb
      have hUl : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
      rw [← hb, ← toEuclideanLin_mul, hUl, toEuclideanLin_one, horth]
    · rw [norm_toEuclideanLin_unitary hU_mem]; exact hle
    · intro hf; rw [norm_toEuclideanLin_unitary hU_mem]; exact hne hf
    · rw [heq, mul_smul]
  have hΔ_le : ‖V - U‖ ≤ (4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2 := by
    simpa [U, V, h, trotterOpError_eq] using trotterOpError_le_magnus hH hδt0 hsmall L
  have hphase : |phaseError U V ψ_k| ≤
      Real.pi * Real.sqrt 2 * ((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) := by
    calc
      |phaseError U V ψ_k| ≤ Real.pi * Real.sqrt 2 * ‖V - U‖ :=
          abs_phaseError_le_pi_sqrt_two_mul_opNorm hU_mem hψ_norm
      _ ≤ Real.pi * Real.sqrt 2 * ((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ_le (by positivity)
  have hfid_L : fidelityError U V ψ_k ≤ ((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) ^ 2 := by
    have hf0 : 0 ≤ fidelityError U V ψ_k := fidelityError_nonneg hU_mem hV_mem hψ_norm
    have hf1 : fidelityError U V ψ_k ≤ 1 := fidelityError_le_one U V ψ_k
    have hsqrt_le : Real.sqrt (1 - fidelityError U V ψ_k) ≤ 1 - fidelityError U V ψ_k / 2 :=
      (sqrt_one_sub_bounds hf0 hf1).2
    have hcos_le : Real.sqrt (1 - fidelityError U V ψ_k) * Real.cos (phaseError U V ψ_k) ≤
        Real.sqrt (1 - fidelityError U V ψ_k) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (phaseError U V ψ_k))
        (Real.sqrt_nonneg (1 - fidelityError U V ψ_k))
      rwa [mul_one] at h1
    have hE_ge : fidelityError U V ψ_k ≤ euclideanStateError U V ψ_k ^ 2 := by
      rw [euclideanStateError_sq_eq hU_mem hV_mem hψ_norm]
      linarith
    have hE_le : euclideanStateError U V ψ_k ^ 2 ≤ ‖V - U‖ ^ 2 :=
      pow_le_pow_left₀ (by rw [euclideanStateError_eq]; exact norm_nonneg _)
        (euclideanStateError_le_opNorm U V hψ_norm) 2
    have h2 : ‖V - U‖ ^ 2 ≤ ((4 / 3 : ℝ) * (L : ℝ) * h * δt ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2
    exact hE_ge.trans (hE_le.trans h2)
  have hfid_gap : fidelityError U V ψ_k ≤ (256 / 9 : ℝ) * (h * δt / g) ^ 2 := by
    by_cases hcase : (4 / 3 : ℝ) * h * δt < g / 4
    · have ⟨hdiff, _, hdev, hderiv_le⟩ := magnus_effectiveHamiltonian_bounds hH hδt0 hsmall
      have hHeff_herm : ∀ s ∈ Set.Icc (0 : ℝ) δt, (effectiveHamiltonian H s).IsHermitian := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hs_small :
            s * (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) < 2 / 5 := by
          have hs2 : s ^ 2 ≤ δt ^ 2 := pow_le_pow_left₀ hs0 hs.2 2
          have hα0 := alphaParam_nonneg H
          have hβ0 := betaParam_nonneg H
          have hsum_le : ‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2 ≤
              ‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2 :=
            add_le_add
              (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs.2 hα0))
              (mul_le_mul_of_nonneg_left hs2 hβ0)
          have h1 : s * (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) ≤ 1 / 32 :=
            (mul_le_mul hs.2 hsum_le (by positivity) hδt0).trans hsmall
          linarith
        exact (effectiveHamiltonian_props hH hs0 hs_small).1
      set P_eff : ℝ → Matrix ι ι ℂ := fun s =>
        intervalSpectralProj (effectiveHamiltonian H s) (E_k - g / 2) (E_k + g / 2)
      have hpert : ∀ s ∈ Set.Icc (0 : ℝ) δt,
          ‖effectiveHamiltonian H s - hamiltonianSum H‖ < g / 4 := by
        intro s hs
        have h1 := hdev s hs
        have hh0 : 0 ≤ h := by
          have hα0 := alphaParam_nonneg H; have hβ0 := betaParam_nonneg H
          rw [show h = magnusHParam H δt from rfl, magnusHParam_eq]; positivity
        have h2 : (4 / 3 : ℝ) * h * s ≤ (4 / 3 : ℝ) * h * δt :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
        linarith
      have hbranch : ∀ s ∈ Set.Icc (0 : ℝ) δt,
          IsSpectralProj (effectiveHamiltonian H s) (P_eff s) ∧
          Module.finrank ℂ (LinearMap.range (P_eff s).toEuclideanLin) = 1 ∧
          HasSpectralGap (effectiveHamiltonian H s) (P_eff s) (g / 2) := by
        intro s hs
        have ⟨_, _, hsp, hrk, hgp⟩ := intervalSpectralProj_rankOne_perturbed
          (isHermitian_hamiltonianSum hH) (hHeff_herm s hs) hψ_norm hψ_eig hgap (hpert s hs)
        exact ⟨hsp, hrk, hgp⟩
      have hP_diff : ∀ s ∈ Set.Icc (0 : ℝ) δt,
          DifferentiableWithinAt ℝ P_eff (Set.Icc (0 : ℝ) δt) s := by
        intro s hs
        have ⟨ha_ne, hb_ne, _, _, _⟩ := intervalSpectralProj_rankOne_perturbed
          (isHermitian_hamiltonianSum hH) (hHeff_herm s hs) hψ_norm hψ_eig hgap (hpert s hs)
        exact differentiableWithinAt_intervalSpectralProj hs (hdiff s hs).differentiableWithinAt
          hHeff_herm ha_ne hb_ne
      have hP0_eq : P_eff 0 = Cslib.Quantum.pureState ψ_k := by
        set H0 := hamiltonianSum H
        have hH0 : H0.IsHermitian := isHermitian_hamiltonianSum hH
        have hP0_spec := isSpectralProj_pureState hH0 hψ_norm hψ_eig
        have ⟨ha0, hb0, _, _, _⟩ := intervalSpectralProj_rankOne_perturbed hH0 hH0
          hψ_norm hψ_eig hgap (by simpa using show (0 : ℝ) < g / 4 by linarith [hgap.pos])
        have hspec := intervalSpectralProj_spectral hH0 (by linarith [hgap.pos]) ha0 hb0
        have hP_eff0 : P_eff 0 = intervalSpectralProj H0 (E_k - g / 2) (E_k + g / 2) := by
          simp [P_eff, H0, effectiveHamiltonian_zero]
        rw [hP_eff0]
        apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
        apply ContinuousLinearMap.coe_injective
        apply hH0.eigenvectorBasis.toBasis.ext
        intro j
        change (intervalSpectralProj H0 (E_k - g / 2) (E_k + g / 2)).toEuclideanLin
            (hH0.eigenvectorBasis j) =
          (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j)
        rw [hspec]
        set Uh := (hH0.eigenvectorUnitary : Matrix ι ι ℂ)
        have hUh_left : Uhᴴ * Uh = 1 := by
          simpa [Uh, Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp hH0.eigenvectorUnitary.2
        have hbH_eq : (hH0.eigenvectorBasis j : EuclideanSpace ℂ ι) =
            Uh.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) := by
          ext i
          simp [Uh, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
        have hdiag_j : (Uh * Matrix.diagonal (fun k => ((if E_k - g / 2 < hH0.eigenvalues k ∧
            hH0.eigenvalues k < E_k + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uhᴴ).toEuclideanLin
            (hH0.eigenvectorBasis j) =
            ((if E_k - g / 2 < hH0.eigenvalues j ∧ hH0.eigenvalues j < E_k + g / 2
              then (1 : ℝ) else 0 : ℝ) : ℂ) • (hH0.eigenvectorBasis j : EuclideanSpace ℂ ι) := by
          rw [hbH_eq, ← toEuclideanLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, hUh_left,
            Matrix.mul_one, toEuclideanLin_mul]
          have hdk : (Matrix.diagonal (fun k => ((if E_k - g / 2 < hH0.eigenvalues k ∧
              hH0.eigenvalues k < E_k + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ))).toEuclideanLin
              (EuclideanSpace.single j (1 : ℂ)) =
              ((if E_k - g / 2 < hH0.eigenvalues j ∧ hH0.eigenvalues j < E_k + g / 2
                then (1 : ℝ) else 0 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
            ext i
            by_cases hij : i = j
            · subst hij
              by_cases hc : E_k - g / 2 < hH0.eigenvalues i ∧ hH0.eigenvalues i < E_k + g / 2 <;>
                simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hc]
            · split_ifs <;> simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hij]
          rw [hdk, map_smul]
        rw [hdiag_j]
        have hψ_ne : ψ_k ≠ 0 := by intro h0; simp [h0] at hψ_norm
        have hP0_ψ : (Cslib.Quantum.pureState ψ_k).toEuclideanLin ψ_k = ψ_k := by
          rw [pureState_toEuclideanLin_apply, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
        have hv_ne : (hH0.eigenvectorBasis j : EuclideanSpace ℂ ι) ≠ 0 := by
          have h1 : ‖(hH0.eigenvectorBasis j : EuclideanSpace ℂ ι)‖ = 1 :=
            hH0.eigenvectorBasis.orthonormal.1 j
          intro h0; simp [h0] at h1
        have hv_H : H0.toEuclideanLin (hH0.eigenvectorBasis j) =
            (hH0.eigenvalues j : ℂ) • (hH0.eigenvectorBasis j) :=
          toEuclideanLin_eigenvectorBasis' hH0 j
        by_cases hje : hH0.eigenvalues j = E_k
        · have hin : E_k - g / 2 < hH0.eigenvalues j ∧ hH0.eigenvalues j < E_k + g / 2 :=
            ⟨by linarith [hgap.pos], by linarith [hgap.pos]⟩
          simp only [hin, and_self, ↓reduceIte, Complex.ofReal_one, one_smul]
          set w := (1 - Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j)
          have hw_P : (Cslib.Quantum.pureState ψ_k).toEuclideanLin w = 0 := by
            have hPQ : Cslib.Quantum.pureState ψ_k * (1 - Cslib.Quantum.pureState ψ_k) = 0 := by
              simp [mul_sub, hP0_spec.mul_self]
            rw [← toEuclideanLin_mul, hPQ, map_zero, LinearMap.zero_apply]
          have hw_H : H0.toEuclideanLin w = (E_k : ℂ) • w := by
            have hc : H0 * (1 - Cslib.Quantum.pureState ψ_k) =
                (1 - Cslib.Quantum.pureState ψ_k) * H0 := by simp [mul_sub, sub_mul, hP0_spec.comm]
            rw [← toEuclideanLin_mul, hc, toEuclideanLin_mul, hv_H, hje, map_smul]
          have hw0 : w = 0 := by
            by_contra hw_ne
            have hle := hgap.gap_le ψ_k w E_k E_k hψ_ne hw_ne hP0_ψ hw_P hψ_eig hw_H
            simp only [sub_self, abs_zero] at hle; linarith [hgap.pos]
          have hsub : (hH0.eigenvectorBasis j : EuclideanSpace ℂ ι) -
              (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j) = 0 := by
            simpa [w, map_sub, LinearMap.sub_apply, toEuclideanLin_one] using hw0
          exact sub_eq_zero.mp hsub
        · have hPv0 :
              (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j) = 0 := by
            have h1 : H0.toEuclideanLin
                ((Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j)) =
                (E_k : ℂ) • (Cslib.Quantum.pureState ψ_k).toEuclideanLin
                  (hH0.eigenvectorBasis j) := by
              rw [pureState_toEuclideanLin_apply, map_smul, hψ_eig, smul_comm]
            have h2 : H0.toEuclideanLin
                ((Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j)) =
                (hH0.eigenvalues j : ℂ) •
                  (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j) := by
              rw [← toEuclideanLin_mul, hP0_spec.comm, toEuclideanLin_mul, hv_H, map_smul]
            have h3 : ((E_k - hH0.eigenvalues j : ℝ) : ℂ) •
                (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH0.eigenvectorBasis j) = 0 := by
              rw [Complex.ofReal_sub, sub_smul, ← h1, ← h2, sub_self]
            rcases smul_eq_zero.mp h3 with hsc | hvec
            · exfalso; exact hje (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)).symm
            · exact hvec
          have hge := hgap.gap_le ψ_k (hH0.eigenvectorBasis j) E_k (hH0.eigenvalues j)
            hψ_ne hv_ne hP0_ψ hPv0 hψ_eig hv_H
          have hout : ¬(E_k - g / 2 < hH0.eigenvalues j ∧ hH0.eigenvalues j < E_k + g / 2) := by
            rintro ⟨ha, hb⟩; rcases le_abs.mp hge with h1 | h2 <;> linarith [hgap.pos]
          simp only [hout, ↓reduceIte, Complex.ofReal_zero, zero_smul, hPv0]
      have hP_dist : ‖P_eff δt - Cslib.Quantum.pureState ψ_k‖ ≤ (8 / 3 : ℝ) * (h * δt / g) := by
        by_cases hδ0 : δt = 0
        · subst hδ0; simp [hP0_eq]
        · have hδpos : 0 < δt := lt_of_le_of_ne hδt0 (Ne.symm hδ0)
          have hbound : ∀ s ∈ Set.Icc (0 : ℝ) δt,
              ‖derivWithin P_eff (Set.Icc (0 : ℝ) δt) s‖ ≤ (8 / 3 : ℝ) * (h / g) := by
            intro s hs
            have huniq := uniqueDiffOn_Icc hδpos s hs
            have ⟨hsp, hrk, hgp⟩ := hbranch s hs
            have h1 := spectralProj_deriv_norm_le_within huniq hs (hHeff_herm s hs)
              (fun u hu => (hbranch u hu).1) hgp hrk
              (hdiff s hs).hasDerivAt.hasDerivWithinAt (hP_diff s hs).hasDerivWithinAt
            rw [Nat.cast_one, Real.sqrt_one, one_mul] at h1
            have h2 := hderiv_le s hs
            have hg := hgap.pos
            calc
              ‖derivWithin P_eff (Set.Icc (0 : ℝ) δt) s‖
                  ≤ ‖deriv (effectiveHamiltonian H) s‖ / (g / 2) := h1
              _ ≤ ((4 / 3 : ℝ) * h) / (g / 2) := div_le_div_of_nonneg_right h2 (by linarith)
              _ = (8 / 3 : ℝ) * (h / g) := by ring
          have hmvt := (convex_Icc (0 : ℝ) δt).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := P_eff) (f' := derivWithin P_eff (Set.Icc (0 : ℝ) δt))
            (C := (8 / 3 : ℝ) * (h / g))
            (fun s hs => (hP_diff s hs).hasDerivWithinAt) hbound
            ⟨le_refl 0, hδt0⟩ ⟨hδt0, le_refl δt⟩
          rw [hP0_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hδt0] at hmvt
          exact hmvt.trans_eq (by ring)
      have ⟨_, hHeff_gen⟩ := effectiveHamiltonian_props hH hδt0 (by linarith)
      have hV_comm : V * P_eff δt = P_eff δt * V := by
        simpa [V, ← hHeff_gen] using
          commute_exactEvolution_pow_of_commute (hbranch δt ⟨hδt0, le_refl δt⟩).1.comm δt L
      have hρ_dm : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ_k) :=
        Cslib.Quantum.isDensityMatrix_pureState hψ_norm
      have hP0_ortho : IsOrthoProj (Cslib.Quantum.pureState ψ_k) :=
        (isSpectralProj_pureState (isHermitian_hamiltonianSum hH) hψ_norm hψ_eig).toIsOrthoProj
      have htr1 : (Cslib.Quantum.pureState ψ_k * Cslib.Quantum.pureState ψ_k).trace = 1 := by
        rw [hP0_ortho.mul_self, Cslib.Quantum.trace_pureState, hψ_norm]
        simp
      have hleak := leakage_rate_le_four_mul_norm_sub_sq hV_mem hP0_ortho hV_comm hρ_dm htr1
      rw [norm_sub_rev] at hleak
      have hfid_eq_leak : fidelityError U V ψ_k =
          1 - (V * Cslib.Quantum.pureState ψ_k * Vᴴ * Cslib.Quantum.pureState ψ_k).trace.re := by
        rw [fidelityError_eq, stateOverlap_eq,
          exactEvolution_toEuclideanLin_eigen hψ_eig ((L : ℝ) * δt), inner_smul_left, norm_mul,
          RCLike.norm_conj]
        have hexp1 : ‖Complex.exp (-Complex.I * (E_k : ℂ) * (((L : ℝ) * δt : ℝ) : ℂ))‖ = 1 := by
          rw [show -Complex.I * (E_k : ℂ) * (((L : ℝ) * δt : ℝ) : ℂ) =
              ((-(E_k * ((L : ℝ) * δt)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, one_mul]
        congr 1
        rw [pureState_conj_eq V ψ_k, trace_pureState_mul, pureState_toEuclideanLin_apply,
          inner_smul_right, ← inner_conj_symm ψ_k (V.toEuclideanLin ψ_k), mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, RCLike.norm_conj]
      rw [hfid_eq_leak]
      have hsq :
          ‖P_eff δt - Cslib.Quantum.pureState ψ_k‖ ^ 2 ≤ (64 / 9 : ℝ) * (h * δt / g) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hP_dist 2
        linarith [show ((8 / 3 : ℝ) * (h * δt / g)) ^ 2 = (64 / 9 : ℝ) * (h * δt / g) ^ 2 by ring]
      linarith
    · push Not at hcase
      have hge1 : 1 ≤ (256 / 9 : ℝ) * (h * δt / g) ^ 2 := by
        have hg := hgap.pos
        have h1 : 1 ≤ (16 / 3 : ℝ) * (h * δt / g) := by
          rw [show (16 / 3 : ℝ) * (h * δt / g) = (4 / 3 : ℝ) * h * δt / (g / 4) by ring,
            one_le_div (by linarith)]
          exact hcase
        have hsq := pow_le_pow_left₀ zero_le_one h1 2
        linarith [show ((16 / 3 : ℝ) * (h * δt / g)) ^ 2 = (256 / 9 : ℝ) * (h * δt / g) ^ 2 by ring]
      exact (fidelityError_le_one U V ψ_k).trans hge1
  exact ⟨hdecomp, hphase, le_min hfid_gap hfid_L⟩

/-- **Theorem 1 (Leakage rate, `main.tex:173-187`, Appendix D `main.tex:548-598`)**:
For any density matrix `ρ` supported inside the range of a rank-`m` spectral projector `P` of
`H = ∑ H_n` (`Re(Tr(ρ P)) = 1`), and any differentiable rank-`m` spectral projector branch
`P_eff(s)` of `effectiveHamiltonian H s` on `[0, δt]` with `P_eff(0) = P` and spectral gap `g > 0`:
1. `1 - Re(Tr(T(δt)^L ρ (T(δt)^L)ᴴ P)) ≤ 4 * ‖P_eff δt - P‖²`.
2. Under the Magnus small-step bound `0 ≤ δt`, `δt * (‖H‖ + α δt + β δt²) ≤ 1 / 32`,
   `1 - Re(Tr(T(δt)^L ρ (T(δt)^L)ᴴ P)) ≤ (64 / 9) * m * (h * δt / g)²`. -/
theorem leakage_rate_bound {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt : ℝ} (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (L : ℕ) {ρ P : Matrix ι ι ℂ} {P_eff : ℝ → Matrix ι ι ℂ} {g : ℝ} {m : ℕ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hP_tr : (ρ * P).trace.re = 1)
    (hP0 : P_eff 0 = P)
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) δt, IsSpectralProj (effectiveHamiltonian H s) (P_eff s))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) δt, HasSpectralGap (effectiveHamiltonian H s) (P_eff s) g)
    (hrank : ∀ s ∈ Set.Icc (0 : ℝ) δt,
      Module.finrank ℂ (LinearMap.range (P_eff s).toEuclideanLin) = m)
    (hP_diff : ∀ s ∈ Set.Icc (0 : ℝ) δt, DifferentiableAt ℝ P_eff s) :
    let V := trotterStep H δt ^ L
    1 - (V * ρ * Vᴴ * P).trace.re ≤ 4 * ‖P_eff δt - P‖ ^ 2 ∧
    1 - (V * ρ * Vᴴ * P).trace.re ≤
      (64 / 9 : ℝ) * (m : ℝ) * (magnusHParam H δt * δt / g) ^ 2 := by
  intro V
  have ⟨_, hHeff_gen⟩ := effectiveHamiltonian_props hH hδt0 (by linarith)
  have hV_mem : V ∈ Matrix.unitaryGroup ι ℂ :=
    Submonoid.pow_mem _ (trotterStep_mem_unitaryGroup hH δt) L
  have hP_ortho : IsOrthoProj P := by
    rw [← hP0]
    exact (hP_spec 0 ⟨le_refl 0, hδt0⟩).toIsOrthoProj
  have hP_eff_δt : IsSpectralProj (effectiveHamiltonian H δt) (P_eff δt) :=
    hP_spec δt ⟨hδt0, le_refl δt⟩
  have hV_comm : V * P_eff δt = P_eff δt * V := by
    simpa [V, ← hHeff_gen] using
      commute_exactEvolution_pow_of_commute hP_eff_δt.comm δt L
  have htr_conj : star (ρ * P).trace = (ρ * P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP_ortho.isHermitian.eq,
      hρ.1.isHermitian.eq, Matrix.trace_mul_comm]
  have htr_eq : (ρ * P).trace = 1 :=
    Complex.ext (by simpa using hP_tr)
      (by
        have h := congrArg Complex.im htr_conj
        simp only [Complex.star_def, Complex.conj_im] at h
        rw [Complex.one_im]; linarith)
  have hleak_norm := leakage_rate_le_four_mul_norm_sub_sq hV_mem hP_ortho hV_comm hρ htr_eq
  rw [norm_sub_rev] at hleak_norm
  refine ⟨hleak_norm, ?_⟩
  have ⟨hH_diff, _, _, hH'_bound⟩ := magnus_effectiveHamiltonian_bounds hH hδt0 hsmall
  have hHeff_herm : ∀ s ∈ Set.Icc (0 : ℝ) δt, (effectiveHamiltonian H s).IsHermitian := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs2 : s ^ 2 ≤ δt ^ 2 := pow_le_pow_left₀ hs0 hs.2 2
    have hα0 := alphaParam_nonneg H; have hβ0 := betaParam_nonneg H
    have hsum_le : ‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2 ≤
        ‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2 :=
      add_le_add
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs.2 hα0))
        (mul_le_mul_of_nonneg_left hs2 hβ0)
    have h1 : s * (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) < 2 / 5 := by
      have hle : s * (‖hamiltonianSum H‖ + alphaParam H * s + betaParam H * s ^ 2) ≤ 1 / 32 :=
        (mul_le_mul hs.2 hsum_le (by positivity) hδt0).trans hsmall
      linarith
    exact (effectiveHamiltonian_props hH hs0 h1).1
  have hdist := spectralProj_norm_sub_le hδt0 hHeff_herm hP_spec hgap hrank
    hH_diff hP_diff hH'_bound
  rw [hP0, sub_zero] at hdist
  have hsq : ‖P_eff δt - P‖ ^ 2 ≤ (16 / 9 : ℝ) * (m : ℝ) * (magnusHParam H δt * δt / g) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hm : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hrhs : (δt * (Real.sqrt m * ((4 / 3 : ℝ) * magnusHParam H δt) / g)) ^ 2 =
        (16 / 9 : ℝ) * (m : ℝ) * (magnusHParam H δt * δt / g) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, hm]; ring
    linarith
  linarith

end Corollary1AndTheorem1

end Papers.arxiv_2102_12655

end
