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

public import Papers.arxiv_2102_12655.EigenstateLeakage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Special Perturbation (Lemma 3), Sufficient Conditions, and Counterexample

This module proves Lemma 3 (second-order energy shift when the first-order Magnus perturbation has
vanishing diagonal matrix element) together with the four sufficient conditions and three-layer
Pauli counterexample from Section 2.2 and Appendix E of Changhao Yi and Elizabeth Crosson,
*Spectral Analysis of Product Formulas for Quantum Simulation* (`arXiv:2102.12655`), unconditionally
under standard Lean axioms.

## Main results

* `rankOne_isOrthoProj_eq_pureState`, `norm_trace_sub_rankOne_mul_le`: rank-1 orthogonal projector
  representation and rank-2 trace bound `‖((P₁ - P₂) * V).trace‖ ≤ 2 * ‖P₁ - P₂‖ * ‖V‖`.
* `linear_perturbation_eigenvalue_second_order`, `special_perturbation_energy_bound`,
  `special_perturbation_local_scaling`: Lemma 3 (`main.tex:206-216`, Appendix E
  `main.tex:600-649`), proving `|Ẽ_k - E_k| = O(δt² (α² / g + β + (α + β δt) ‖H‖))` and the local
  Hamiltonian scaling `O(N² δt² max{1, 1/g²})` whenever `⟨ψ_k | V | ψ_k⟩ = 0`.
* `inner_firstOrderPerturb_eq_zero_two_layers`, `inner_firstOrderPerturb_eq_zero_of_real`,
  `exists_real_eigenvector_of_real_symmetric`,
  `inner_firstOrderPerturb_eq_zero_of_nearest_neighbor`, `frustration_free_exact_trotter`,
  `three_layer_pauli_counterexample`: the four sufficient conditions and three-layer counterexample
  (`main.tex:191-236`).
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator

section RankOneTraceAndLemma3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealSpec :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Every rank-1 orthogonal projector on `EuclideanSpace ℂ ι` is `Cslib.Quantum.pureState u`
for some unit vector `u`. -/
theorem rankOne_isOrthoProj_eq_pureState {P : Matrix ι ι ℂ} (hP : IsOrthoProj P)
    (hrank : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) = 1) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ P = Cslib.Quantum.pureState u := by
  have hne_bot : LinearMap.range P.toEuclideanLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrank
    exact zero_ne_one hrank
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨w, hw_mem, hw_ne⟩
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set u : EuclideanSpace ℂ ι := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm_pos),
      inv_mul_cancel₀ hwnorm_pos.ne']
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_norm
  have hu_mem : u ∈ LinearMap.range P.toEuclideanLin :=
    Submodule.smul_mem _ _ hw_mem
  have hspan_le : Submodule.span ℂ {u} ≤ LinearMap.range P.toEuclideanLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
  have hspan_rank : Module.finrank ℂ (Submodule.span ℂ {u}) = 1 :=
    finrank_span_singleton hu_ne
  have hrange_eq : LinearMap.range P.toEuclideanLin = Submodule.span ℂ {u} :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_rank.trans hrank.symm)).symm
  refine ⟨u, hu_norm, ?_⟩
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℂ) P =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState u)
  rw [isOrthoProj_toEuclideanCLM_eq_starProjection hP,
    pureState_toEuclideanCLM_eq_starProjection hu_norm]
  simp only [hrange_eq]

/-- Every rank-1 orthogonal projector has trace `1`. -/
theorem trace_rankOne_isOrthoProj_eq_one {P : Matrix ι ι ℂ} (hP : IsOrthoProj P)
    (hrank : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) = 1) :
    P.trace = 1 := by
  rcases rankOne_isOrthoProj_eq_pureState hP hrank with ⟨u, hu_norm, rfl⟩
  rw [Cslib.Quantum.trace_pureState, hu_norm]
  simp

/-- Rank-2 trace bound for the difference of two rank-1 orthogonal projectors:
`‖((P₁ - P₂) * V).trace‖ ≤ 2 * ‖P₁ - P₂‖ * ‖V‖`. -/
theorem norm_trace_sub_rankOne_mul_le {P₁ P₂ : Matrix ι ι ℂ}
    (hP₁ : IsOrthoProj P₁) (hP₂ : IsOrthoProj P₂)
    (hr₁ : Module.finrank ℂ (LinearMap.range P₁.toEuclideanLin) = 1)
    (hr₂ : Module.finrank ℂ (LinearMap.range P₂.toEuclideanLin) = 1)
    (V : Matrix ι ι ℂ) :
    ‖((P₁ - P₂) * V).trace‖ ≤ 2 * ‖P₁ - P₂‖ * ‖V‖ := by
  rcases rankOne_isOrthoProj_eq_pureState hP₁ hr₁ with ⟨u₁, hu₁, rfl⟩
  rcases rankOne_isOrthoProj_eq_pureState hP₂ hr₂ with ⟨u₂, hu₂, rfl⟩
  set P₁ := Cslib.Quantum.pureState u₁
  set P₂ := Cslib.Quantum.pureState u₂
  have hdecomp : P₁ - P₂ = P₁ * (P₁ - P₂) + (P₁ - P₂) * P₂ := by
    simp only [mul_sub, sub_mul, hP₁.mul_self, hP₂.mul_self]
    abel
  have htr_split : ((P₁ - P₂) * V).trace =
      (P₁ * ((P₁ - P₂) * V)).trace + (P₂ * (V * (P₁ - P₂))).trace := by
    conv_lhs => rw [hdecomp]
    rw [add_mul, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (P₁ - P₂) (P₂ * V), Matrix.mul_assoc]
  have hpure_bound : ∀ (u : EuclideanSpace ℂ ι), ‖u‖ = 1 → ∀ M : Matrix ι ι ℂ,
      ‖(Cslib.Quantum.pureState u * M).trace‖ ≤ ‖M‖ := by
    intro u hu M
    rw [trace_pureState_mul]
    calc
      ‖inner ℂ u (M.toEuclideanLin u)‖ ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := norm_inner_le_norm _ _
      _ = ‖M.toEuclideanLin u‖ := by rw [hu, one_mul]
      _ ≤ ‖M‖ * ‖u‖ := Matrix.l2_opNorm_mulVec M u
      _ = ‖M‖ := by rw [hu, mul_one]
  rw [htr_split]
  calc
    ‖(P₁ * ((P₁ - P₂) * V)).trace + (P₂ * (V * (P₁ - P₂))).trace‖
        ≤ ‖(P₁ * ((P₁ - P₂) * V)).trace‖ + ‖(P₂ * (V * (P₁ - P₂))).trace‖ := norm_add_le _ _
    _ ≤ ‖(P₁ - P₂) * V‖ + ‖V * (P₁ - P₂)‖ :=
        add_le_add (hpure_bound u₁ hu₁ _) (hpure_bound u₂ hu₂ _)
    _ ≤ ‖P₁ - P₂‖ * ‖V‖ + ‖V‖ * ‖P₁ - P₂‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖P₁ - P₂‖ * ‖V‖ := by ring

private lemma toEuclideanLin_eigenvectorBasis_spec {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (k : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k : EuclideanSpace ℂ ι) := by
  ext i
  simpa [RCLike.real_smul_eq_coe_smul] using congrFun (hH.mulVec_eigenvectorBasis k) i

/-- Second-order eigenvalue perturbation bound under vanishing first-order expectation value
`⟨ψ_k | V | ψ_k⟩ = 0` (core of Appendix E, `main.tex:600-649`). Using Hellmann–Feynman
differentiation along `H(s) = H + s V` and Lemma 1, this yields the sharper coefficient
`4 ‖V‖² δt² / g + ‖H_eff - (H + δt V)‖` unconditionally for all `δt ≥ 0`. -/
theorem linear_perturbation_eigenvalue_second_order
    {H V H_eff : Matrix ι ι ℂ} {E_k g δt : ℝ} {ψ_k : EuclideanSpace ℂ ι}
    {k₀ : Fin (Fintype.card ι)}
    (hH : H.IsHermitian) (hV : V.IsHermitian) (hHeff : H_eff.IsHermitian)
    (hψ_norm : ‖ψ_k‖ = 1) (hψ_eig : H.toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k)
    (hgap : HasSpectralGap H (Cslib.Quantum.pureState ψ_k) g)
    (hk₀ : hH.eigenvalues₀ k₀ = E_k)
    (hoff : inner ℂ ψ_k (V.toEuclideanLin ψ_k) = 0)
    (hδt0 : 0 ≤ δt) :
    |hHeff.eigenvalues₀ k₀ - E_k| ≤
      4 * ‖V‖ ^ 2 * δt ^ 2 / g + ‖H_eff - (H + (δt : ℂ) • V)‖ := by
  set H_lin : Matrix ι ι ℂ := H + (δt : ℂ) • V
  have hHlin : H_lin.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hV.eq]
    simp [H_lin]
  have hweyl_rem : |hHeff.eigenvalues₀ k₀ - hHlin.eigenvalues₀ k₀| ≤ ‖H_eff - H_lin‖ :=
    weyl_eigenvalue_bound hHlin hHeff k₀
  suffices hlin : |hHlin.eigenvalues₀ k₀ - E_k| ≤ 4 * ‖V‖ ^ 2 * δt ^ 2 / g by
    have htri : |hHeff.eigenvalues₀ k₀ - E_k| ≤
        |hHeff.eigenvalues₀ k₀ - hHlin.eigenvalues₀ k₀| + |hHlin.eigenvalues₀ k₀ - E_k| := by
      have h1 : hHeff.eigenvalues₀ k₀ - E_k =
          (hHeff.eigenvalues₀ k₀ - hHlin.eigenvalues₀ k₀) + (hHlin.eigenvalues₀ k₀ - E_k) := by ring
      rw [h1]
      exact abs_add_le _ _
    linarith
  by_cases hcase : δt * ‖V‖ < g / 4
  · by_cases hδ0 : δt = 0
    · subst hδ0
      have hHlin_eq : H_lin = H := by simp [H_lin]
      have hev_eq : hHlin.eigenvalues₀ k₀ = E_k := by
        have h := weyl_eigenvalue_bound hH hHlin k₀
        have hnorm0 : ‖H_lin - H‖ = 0 := by rw [hHlin_eq, sub_self, norm_zero]
        rw [hnorm0, hk₀] at h
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
      rw [hev_eq, sub_self, abs_zero]
      have hg := hgap.pos; positivity
    · have hδpos : 0 < δt := lt_of_le_of_ne hδt0 (Ne.symm hδ0)
      set I : Set ℝ := Set.Icc (0 : ℝ) δt
      set F : ℝ → Matrix ι ι ℂ := fun s => H + (s : ℂ) • V
      set P : ℝ → Matrix ι ι ℂ := fun s => intervalSpectralProj (F s) (E_k - g / 2) (E_k + g / 2)
      have hF_herm : ∀ s : ℝ, (F s).IsHermitian := fun s => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hV.eq]
        simp [F]
      have hF_deriv := fun s : ℝ => by
        have hlin_s := ((hasDerivAt_id s).smul_const V).congr_deriv (one_smul ℝ V)
        have h1 := ((hasDerivAt_const s H).add hlin_s).congr_deriv (zero_add V)
        exact h1.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun u => by
          dsimp only [F, Pi.add_apply, id_eq]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          rfl)
      have hF_pert : ∀ s ∈ I, ‖F s - H‖ < g / 4 := by
        intro s hs
        have hsub : F s - H = (s : ℂ) • V := by simp [F]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg V)).trans_lt hcase
      have hbranch : ∀ s ∈ I,
          (∀ j, (hF_herm s).eigenvalues j ≠ E_k - g / 2) ∧
          (∀ j, (hF_herm s).eigenvalues j ≠ E_k + g / 2) ∧
          IsSpectralProj (F s) (P s) ∧
          Module.finrank ℂ (LinearMap.range (P s).toEuclideanLin) = 1 ∧
          HasSpectralGap (F s) (P s) (g / 2) := fun s hs =>
        intervalSpectralProj_rankOne_perturbed hH (hF_herm s) hψ_norm hψ_eig hgap (hF_pert s hs)
      have hP_diff : ∀ s ∈ I, DifferentiableWithinAt ℝ P I s := by
        intro s hs
        have ⟨ha, hb, _, _, _⟩ := hbranch s hs
        exact differentiableWithinAt_intervalSpectralProj hs
          (hF_deriv s).differentiableAt.differentiableWithinAt (fun u _ => hF_herm u) ha hb
      have hP_cont : ContinuousOn P I := fun s hs => (hP_diff s hs).continuousWithinAt
      have hP0_eq : P 0 = Cslib.Quantum.pureState ψ_k := by
        have hF0 : F 0 = H := by simp [F]
        have hP0_def : P 0 = intervalSpectralProj H (E_k - g / 2) (E_k + g / 2) := by
          simp [P, hF0]
        have ⟨haH, hbH, _, _, _⟩ := intervalSpectralProj_rankOne_perturbed hH hH hψ_norm hψ_eig
          hgap (by simpa using show (0 : ℝ) < g / 4 by linarith [hgap.pos])
        have hspec0 := intervalSpectralProj_spectral hH (by linarith [hgap.pos]) haH hbH
        rw [hP0_def]
        have hP0_ortho : IsOrthoProj (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)) := by
          rw [← hP0_def]; exact (hbranch 0 ⟨le_refl 0, hδt0⟩).2.2.1.toIsOrthoProj
        have hP0_rank :
            Module.finrank ℂ
              (LinearMap.range (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)).toEuclideanLin)
              = 1 := by
          rw [← hP0_def]; exact (hbranch 0 ⟨le_refl 0, hδt0⟩).2.2.2.1
        have hψ_in : ψ_k ∈
            LinearMap.range
              (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)).toEuclideanLin := by
          have hP0_ψ : (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)).toEuclideanLin ψ_k =
              ψ_k := by
            have hrepr : ψ_k = ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) ψ_k •
                (hH.eigenvectorBasis j : EuclideanSpace ℂ ι) :=
              (hH.eigenvectorBasis.sum_repr' ψ_k).symm
            conv_lhs => rw [hrepr]
            conv_rhs => rw [hrepr]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul]
            by_cases hje : hH.eigenvalues j = E_k
            · have hin : E_k - g / 2 < hH.eigenvalues j ∧ hH.eigenvalues j < E_k + g / 2 :=
                ⟨by linarith [hgap.pos], by linarith [hgap.pos]⟩
              congr 1
              rw [hspec0]
              set Uh := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
              have hUh_l : Uhᴴ * Uh = 1 := by
                simpa [Uh, Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
              have hb_eq : (hH.eigenvectorBasis j : EuclideanSpace ℂ ι) =
                  Uh.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) := by
                ext i
                simp [Uh, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
              rw [hb_eq, ← toEuclideanLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, hUh_l,
                Matrix.mul_one, toEuclideanLin_mul]
              have hdk : (Matrix.diagonal (fun k => ((if E_k - g / 2 < hH.eigenvalues k ∧
                  hH.eigenvalues k < E_k + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ))).toEuclideanLin
                  (EuclideanSpace.single j (1 : ℂ)) = EuclideanSpace.single j (1 : ℂ) := by
                ext i
                by_cases hij : i = j
                · subst hij; simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hin]
                · simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hij]
              rw [hdk]
            · have hinner0 : inner ℂ (hH.eigenvectorBasis j) ψ_k = 0 := by
                have h1 : inner ℂ (H.toEuclideanLin (hH.eigenvectorBasis j)) ψ_k =
                    (hH.eigenvalues j : ℂ) * inner ℂ (hH.eigenvectorBasis j) ψ_k := by
                  rw [toEuclideanLin_eigenvectorBasis_spec hH j, inner_smul_left,
                    Complex.conj_ofReal]
                have h2 : inner ℂ (H.toEuclideanLin (hH.eigenvectorBasis j)) ψ_k =
                    (E_k : ℂ) * inner ℂ (hH.eigenvectorBasis j) ψ_k := by
                  rw [← inner_toEuclideanLin_hermitian hH, hψ_eig, inner_smul_right]
                have h3 : ((hH.eigenvalues j - E_k : ℝ) : ℂ) *
                    inner ℂ (hH.eigenvectorBasis j) ψ_k = 0 := by
                  rw [Complex.ofReal_sub, sub_mul, ← h1, ← h2, sub_self]
                rcases mul_eq_zero.mp h3 with hsc | hi
                · exfalso; exact hje (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc))
                · exact hi
              rw [hinner0, zero_smul, zero_smul]
          exact ⟨ψ_k, hP0_ψ⟩
        have hψ_ne : ψ_k ≠ 0 := by intro h0; simp [h0] at hψ_norm
        have hrange_eq :
            LinearMap.range (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)).toEuclideanLin =
              Submodule.span ℂ {ψ_k} :=
          (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hψ_in))
            ((finrank_span_singleton hψ_ne).trans hP0_rank.symm)).symm
        apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (intervalSpectralProj H (E_k - g / 2) (E_k + g / 2)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ_k)
        rw [isOrthoProj_toEuclideanCLM_eq_starProjection hP0_ortho,
          pureState_toEuclideanCLM_eq_starProjection hψ_norm]
        simp only [hrange_eq]
      set E : ℝ → ℝ := fun s => (F s * P s).trace.re
      set e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
      have hE_eq_eig : ∀ s ∈ I, E s = (hF_herm s).eigenvalues₀ k₀ ∧
          F s * P s = (E s : ℂ) • P s := by
        intro s hs
        have ⟨ha, hb, hsp, hrk, _⟩ := hbranch s hs
        rcases rankOne_isOrthoProj_eq_pureState hsp.toIsOrthoProj hrk with ⟨u, hu_norm, hu_eq⟩
        have hspec := intervalSpectralProj_spectral (hF_herm s) (by linarith [hgap.pos]) ha hb
        have hu_eig : ∃ j₀ : ι,
            E_k - g / 2 < (hF_herm s).eigenvalues j₀ ∧ (hF_herm s).eigenvalues j₀ < E_k + g / 2 ∧
            F s * P s = ((hF_herm s).eigenvalues j₀ : ℂ) • P s := by
          have hex : ∃ j₀ : ι,
              E_k - g / 2 < (hF_herm s).eigenvalues j₀ ∧
              (hF_herm s).eigenvalues j₀ < E_k + g / 2 := by
            have hk_lt : |(hF_herm s).eigenvalues₀ k₀ - E_k| < g / 4 := by
              have hw := weyl_eigenvalue_bound hH (hF_herm s) k₀
              rw [hk₀] at hw
              exact hw.trans_lt (hF_pert s hs)
            set j₀ := e.symm k₀
            have hj₀ : (hF_herm s).eigenvalues j₀ = (hF_herm s).eigenvalues₀ k₀ := by
              change (hF_herm s).eigenvalues₀ (e (e.symm k₀)) = (hF_herm s).eigenvalues₀ k₀
              rw [e.apply_symm_apply]
            rw [← hj₀] at hk_lt
            rcases abs_lt.mp hk_lt with ⟨h1, h2⟩
            exact ⟨j₀, by linarith [hgap.pos], by linarith [hgap.pos]⟩
          rcases hex with ⟨j₀, hj₀_lo, hj₀_hi⟩
          refine ⟨j₀, hj₀_lo, hj₀_hi, ?_⟩
          have hP_range : LinearMap.range (P s).toEuclideanLin =
              Submodule.span ℂ {((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι)} := by
            have hj₀_mem : ((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι) ∈
                LinearMap.range (P s).toEuclideanLin := by
              refine ⟨(hF_herm s).eigenvectorBasis j₀, ?_⟩
              change (intervalSpectralProj (F s) (E_k - g / 2) (E_k + g / 2)).toEuclideanLin
                ((hF_herm s).eigenvectorBasis j₀) = _
              rw [hspec]
              set Us := ((hF_herm s).eigenvectorUnitary : Matrix ι ι ℂ)
              have hUs_l : Usᴴ * Us = 1 := by
                simpa [Us, Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (hF_herm s).eigenvectorUnitary.2
              have hb_eq : ((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι) =
                  Us.toEuclideanLin (EuclideanSpace.single j₀ (1 : ℂ)) := by
                ext i
                simp [Us, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
              rw [hb_eq, ← toEuclideanLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, hUs_l,
                Matrix.mul_one, toEuclideanLin_mul]
              have hdk : (Matrix.diagonal (fun k => ((if E_k - g / 2 < (hF_herm s).eigenvalues k ∧
                  (hF_herm s).eigenvalues k < E_k + g / 2 then (1 : ℝ) else 0 : ℝ) :
                  ℂ))).toEuclideanLin (EuclideanSpace.single j₀ (1 : ℂ)) =
                  EuclideanSpace.single j₀ (1 : ℂ) := by
                ext i
                by_cases hij : i = j₀
                · subst hij; simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hj₀_lo, hj₀_hi]
                · simp [Matrix.mulVec_diagonal, EuclideanSpace.single, hij]
              rw [hdk]
            have hv_ne : ((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι) ≠ 0 := by
              have h1 : ‖((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι)‖ = 1 :=
                (hF_herm s).eigenvectorBasis.orthonormal.1 j₀
              intro h0; simp [h0] at h1
            exact (Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hj₀_mem))
              ((finrank_span_singleton hv_ne).trans hrk.symm)).symm
          apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
          apply ContinuousLinearMap.coe_injective
          apply LinearMap.ext
          intro v
          change (F s * P s).toEuclideanLin v =
            (((hF_herm s).eigenvalues j₀ : ℂ) • P s).toEuclideanLin v
          rw [toEuclideanLin_mul, map_smul, LinearMap.smul_apply]
          have hPv : (P s).toEuclideanLin v ∈
              Submodule.span ℂ {((hF_herm s).eigenvectorBasis j₀ : EuclideanSpace ℂ ι)} := by
            rw [← hP_range]; exact ⟨v, rfl⟩
          rcases Submodule.mem_span_singleton.mp hPv with ⟨c, hc⟩
          rw [← hc, map_smul, toEuclideanLin_eigenvectorBasis_spec (hF_herm s) j₀, smul_comm]
        rcases hu_eig with ⟨j₀, hj₀_lo, hj₀_hi, hFP⟩
        have htr1 : (P s).trace = 1 := trace_rankOne_isOrthoProj_eq_one hsp.toIsOrthoProj hrk
        have hEs : E s = (hF_herm s).eigenvalues j₀ := by
          simp only [E, hFP, Matrix.trace_smul, htr1, smul_eq_mul, mul_one, Complex.ofReal_re]
        have hev_unique : (hF_herm s).eigenvalues j₀ = (hF_herm s).eigenvalues₀ k₀ := by
          have h1 : (hF_herm s).eigenvalues j₀ = (hF_herm s).eigenvalues₀ (e j₀) := rfl
          rw [h1]
          by_contra hne
          have hke_ne : e j₀ ≠ k₀ := fun h => hne (congrArg _ h)
          have hH_ne : hH.eigenvalues₀ (e j₀) ≠ E_k := by
            intro heq
            have hψ_ne : ψ_k ≠ 0 := by intro h0; simp [h0] at hψ_norm
            have hP₀_ψ : (Cslib.Quantum.pureState ψ_k).toEuclideanLin ψ_k = ψ_k := by
              rw [pureState_toEuclideanLin_apply, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
            have hP₀_spec := isSpectralProj_pureState hH hψ_norm hψ_eig
            set i₁ := j₀
            set i₂ := e.symm k₀
            have hi_ne : i₁ ≠ i₂ := fun h => hke_ne (by simpa [i₁, i₂] using congrArg e h)
            have hev1 : hH.eigenvalues i₁ = E_k := heq
            have hev2 : hH.eigenvalues i₂ = E_k := by
              change hH.eigenvalues₀ (e (e.symm k₀)) = E_k
              rwa [e.apply_symm_apply]
            have hv_mem : ∀ v : EuclideanSpace ℂ ι, H.toEuclideanLin v = (E_k : ℂ) • v →
                (Cslib.Quantum.pureState ψ_k).toEuclideanLin v = v := by
              intro v hv
              set w := (1 - Cslib.Quantum.pureState ψ_k).toEuclideanLin v
              have hw_P : (Cslib.Quantum.pureState ψ_k).toEuclideanLin w = 0 := by
                have hPQ : Cslib.Quantum.pureState ψ_k * (1 - Cslib.Quantum.pureState ψ_k) = 0 := by
                  simp [mul_sub, hP₀_spec.mul_self]
                rw [← toEuclideanLin_mul, hPQ, map_zero, LinearMap.zero_apply]
              have hw_H : H.toEuclideanLin w = (E_k : ℂ) • w := by
                have hc : H * (1 - Cslib.Quantum.pureState ψ_k) =
                    (1 - Cslib.Quantum.pureState ψ_k) * H := by
                  simp [mul_sub, sub_mul, hP₀_spec.comm]
                rw [← toEuclideanLin_mul, hc, toEuclideanLin_mul, hv, map_smul]
              have hw0 : w = 0 := by
                by_contra hw_ne
                have hle := hgap.gap_le ψ_k w E_k E_k hψ_ne hw_ne hP₀_ψ hw_P hψ_eig hw_H
                simp only [sub_self, abs_zero] at hle; linarith [hgap.pos]
              have hsub : v - (Cslib.Quantum.pureState ψ_k).toEuclideanLin v = 0 := by
                simpa [w, map_sub, LinearMap.sub_apply, toEuclideanLin_one] using hw0
              exact (sub_eq_zero.mp hsub).symm
            have h1v : (hH.eigenvectorBasis i₁ : EuclideanSpace ℂ ι) =
                inner ℂ ψ_k (hH.eigenvectorBasis i₁) • ψ_k := by
              have h := hv_mem _ (by simpa [hev1] using toEuclideanLin_eigenvectorBasis_spec hH i₁)
              rw [pureState_toEuclideanLin_apply] at h
              exact h.symm
            have h2v : (hH.eigenvectorBasis i₂ : EuclideanSpace ℂ ι) =
                inner ℂ ψ_k (hH.eigenvectorBasis i₂) • ψ_k := by
              have h := hv_mem _ (by simpa [hev2] using toEuclideanLin_eigenvectorBasis_spec hH i₂)
              rw [pureState_toEuclideanLin_apply] at h
              exact h.symm
            have horth : inner ℂ (hH.eigenvectorBasis i₁ : EuclideanSpace ℂ ι)
                (hH.eigenvectorBasis i₂ : EuclideanSpace ℂ ι) = 0 :=
              hH.eigenvectorBasis.orthonormal.2 hi_ne
            have hc1 : ‖inner ℂ ψ_k (hH.eigenvectorBasis i₁)‖ = 1 := by
              have := congrArg norm h1v
              rw [hH.eigenvectorBasis.orthonormal.1 i₁, norm_smul, hψ_norm, mul_one] at this
              exact this.symm
            have hc2 : ‖inner ℂ ψ_k (hH.eigenvectorBasis i₂)‖ = 1 := by
              have := congrArg norm h2v
              rw [hH.eigenvectorBasis.orthonormal.1 i₂, norm_smul, hψ_norm, mul_one] at this
              exact this.symm
            rw [h1v, h2v, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm]
              at horth
            norm_num at horth
            rcases horth with h0 | h0
            · rw [norm_inner_symm, h0, norm_zero] at hc1; exact zero_ne_one hc1
            · rw [h0, norm_zero] at hc2; exact zero_ne_one hc2
          have hgap_ej : g ≤ |E_k - hH.eigenvalues₀ (e j₀)| := by
            have hj' : hH.eigenvalues j₀ = hH.eigenvalues₀ (e j₀) := rfl
            rw [← hj']
            have hψ_ne : ψ_k ≠ 0 := by intro h0; simp [h0] at hψ_norm
            have hP₀_ψ : (Cslib.Quantum.pureState ψ_k).toEuclideanLin ψ_k = ψ_k := by
              rw [pureState_toEuclideanLin_apply, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
            have hP₀_spec := isSpectralProj_pureState hH hψ_norm hψ_eig
            have hv_ne : (hH.eigenvectorBasis j₀ : EuclideanSpace ℂ ι) ≠ 0 := by
              have h1 : ‖(hH.eigenvectorBasis j₀ : EuclideanSpace ℂ ι)‖ = 1 :=
                hH.eigenvectorBasis.orthonormal.1 j₀
              intro h0; simp [h0] at h1
            have hv_H := toEuclideanLin_eigenvectorBasis_spec hH j₀
            have hPv0 :
                (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH.eigenvectorBasis j₀) = 0 := by
              have h1' : H.toEuclideanLin
                  ((Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH.eigenvectorBasis j₀)) =
                  (E_k : ℂ) • (Cslib.Quantum.pureState ψ_k).toEuclideanLin
                    (hH.eigenvectorBasis j₀) := by
                rw [pureState_toEuclideanLin_apply, map_smul, hψ_eig, smul_comm]
              have h2' : H.toEuclideanLin
                  ((Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH.eigenvectorBasis j₀)) =
                  (hH.eigenvalues j₀ : ℂ) •
                    (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH.eigenvectorBasis j₀) := by
                rw [← toEuclideanLin_mul, hP₀_spec.comm, toEuclideanLin_mul, hv_H, map_smul]
              have h3' : ((E_k - hH.eigenvalues j₀ : ℝ) : ℂ) •
                  (Cslib.Quantum.pureState ψ_k).toEuclideanLin (hH.eigenvectorBasis j₀) = 0 := by
                rw [Complex.ofReal_sub, sub_smul, ← h1', ← h2', sub_self]
              rcases smul_eq_zero.mp h3' with hsc | hvec
              · exfalso; exact hH_ne (hj'.symm.trans (sub_eq_zero.mp
                  (Complex.ofReal_eq_zero.mp hsc)).symm)
              · exact hvec
            exact hgap.gap_le ψ_k (hH.eigenvectorBasis j₀) E_k (hH.eigenvalues j₀)
              hψ_ne hv_ne hP₀_ψ hPv0 hψ_eig hv_H
          have hw := weyl_eigenvalue_bound hH (hF_herm s) (e j₀)
          have hpert := hF_pert s hs
          have htri : |E_k - hH.eigenvalues₀ (e j₀)| ≤
              |(hF_herm s).eigenvalues₀ (e j₀) - hH.eigenvalues₀ (e j₀)| +
              |(hF_herm s).eigenvalues₀ (e j₀) - E_k| := by
            have hsub : E_k - hH.eigenvalues₀ (e j₀) =
                ((hF_herm s).eigenvalues₀ (e j₀) - hH.eigenvalues₀ (e j₀)) -
                ((hF_herm s).eigenvalues₀ (e j₀) - E_k) := by ring
            rw [hsub]
            exact abs_sub _ _
          have hlt2 : |(hF_herm s).eigenvalues₀ (e j₀) - E_k| < g / 2 := by
            rw [← h1]
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        exact ⟨hEs.trans hev_unique, by rwa [hEs]⟩
      have hE_deriv : ∀ s ∈ I, HasDerivWithinAt E ((P s * V).trace.re) I s := by
        intro s hs
        exact hasDerivWithinAt_eigenvalue_eq_trace (uniqueDiffOn_Icc hδpos s hs) hs
          (fun u hu => (hbranch u hu).2.2.1)
          (fun u hu => (hE_eq_eig u hu).2)
          (fun u hu => trace_rankOne_isOrthoProj_eq_one
            (hbranch u hu).2.2.1.toIsOrthoProj (hbranch u hu).2.2.2.1)
          (hF_deriv s).hasDerivWithinAt (hP_diff s hs).hasDerivWithinAt
      have hP_dist : ∀ s ∈ I, ‖P s - P 0‖ ≤ 2 * s * ‖V‖ / g := by
        intro s hs
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hbound : ∀ u ∈ Set.Icc (0 : ℝ) s,
              ‖derivWithin P (Set.Icc (0 : ℝ) s) u‖ ≤ 2 * ‖V‖ / g := by
            intro u hu
            have huI : u ∈ I := ⟨hu.1, hu.2.trans hs.2⟩
            have huniq := uniqueDiffOn_Icc hspos u hu
            have ⟨_, _, hsp, hrk, hgp⟩ := hbranch u huI
            have hP_du : DifferentiableWithinAt ℝ P (Set.Icc (0 : ℝ) s) u :=
              (hP_diff u huI).mono (Set.Icc_subset_Icc_right hs.2)
            have h1 := spectralProj_deriv_norm_le_within huniq hu (hF_herm u)
              (fun x hx => (hbranch x ⟨hx.1, hx.2.trans hs.2⟩).2.2.1)
              hgp hrk (hF_deriv u).hasDerivWithinAt hP_du.hasDerivWithinAt
            rw [Nat.cast_one, Real.sqrt_one, one_mul] at h1
            have hg := hgap.pos
            calc
              ‖derivWithin P (Set.Icc (0 : ℝ) s) u‖ ≤ ‖V‖ / (g / 2) := h1
              _ = 2 * ‖V‖ / g := by ring
          have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := P) (f' := derivWithin P (Set.Icc (0 : ℝ) s))
            (C := 2 * ‖V‖ / g)
            (fun u (hu : u ∈ Set.Icc (0 : ℝ) s) => ((hP_diff u ⟨hu.1, hu.2.trans hs.2⟩).mono
              (Set.Icc_subset_Icc_right hs.2)).hasDerivWithinAt)
            hbound ⟨le_refl 0, hs.1⟩ ⟨hs.1, le_refl s⟩
          rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
          exact hmvt.trans_eq (by ring)
      have hderiv_bound : ∀ s ∈ I, |(P s * V).trace.re| ≤ 4 * s * ‖V‖ ^ 2 / g := by
        intro s hs
        have htr0 : (P 0 * V).trace = 0 := by
          rw [hP0_eq, trace_pureState_mul, hoff]
        have hsub : (P s * V).trace = ((P s - P 0) * V).trace := by
          rw [sub_mul, Matrix.trace_sub, htr0, sub_zero]
        have h1 : |(P s * V).trace.re| ≤ ‖((P s - P 0) * V).trace‖ := by
          rw [hsub]
          exact Complex.abs_re_le_norm _
        have h2 := norm_trace_sub_rankOne_mul_le
          (hbranch s hs).2.2.1.toIsOrthoProj (hbranch 0 ⟨le_refl 0, hδt0⟩).2.2.1.toIsOrthoProj
          (hbranch s hs).2.2.2.1 (hbranch 0 ⟨le_refl 0, hδt0⟩).2.2.2.1 V
        have h3 := hP_dist s hs
        calc
          |(P s * V).trace.re| ≤ 2 * ‖P s - P 0‖ * ‖V‖ := h1.trans h2
          _ ≤ 2 * (2 * s * ‖V‖ / g) * ‖V‖ := by gcongr
          _ = 4 * s * ‖V‖ ^ 2 / g := by ring
      have htr_cont : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) :=
        Complex.continuous_re.comp (Matrix.traceLinearMap ι ℂ ℂ).continuous_of_finiteDimensional
      have hE_cont : ContinuousOn E I := by
        have hF_cont : Continuous F := continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
        exact htr_cont.comp_continuousOn (hF_cont.continuousOn.mul hP_cont)
      have hg_cont : ContinuousOn (fun s => (P s * V).trace.re) I :=
        htr_cont.comp_continuousOn (hP_cont.mul continuousOn_const)
      have hftc : ∫ s in (0 : ℝ)..δt, (P s * V).trace.re = E δt - E 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδt0 hE_cont
          (fun s hs => (hE_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
          (hg_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hδt0)
      have hint_bound :
          IntervalIntegrable (fun s : ℝ => 4 * s * ‖V‖ ^ 2 / g) MeasureTheory.volume 0 δt :=
        (((continuous_const.mul continuous_id).mul continuous_const).div_const g).intervalIntegrable
          0 δt
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => (P s * V).trace.re) hδt0
        (Filter.Eventually.of_forall fun s hs => by
          simpa only [Real.norm_eq_abs] using hderiv_bound s ⟨hs.1.le, hs.2⟩)
        hint_bound
      have heval : ∫ s in (0 : ℝ)..δt, 4 * s * ‖V‖ ^ 2 / g = 2 * ‖V‖ ^ 2 * δt ^ 2 / g := by
        have hfn : (fun s : ℝ => 4 * s * ‖V‖ ^ 2 / g) =
            fun s : ℝ => s * (4 * ‖V‖ ^ 2 / g) := by
          ext s; ring
        rw [hfn, intervalIntegral.integral_mul_const, integral_id]
        ring
      have hE0 : E 0 = E_k := by
        have h1 := (hE_eq_eig 0 ⟨le_refl 0, hδt0⟩).1
        have hF0 : F 0 = H := by simp [F]
        have hw := weyl_eigenvalue_bound hH (hF_herm 0) k₀
        have hnorm0 : ‖F 0 - H‖ = 0 := by rw [hF0, sub_self, norm_zero]
        rw [hnorm0, hk₀] at hw
        exact h1.trans (sub_eq_zero.mp (abs_nonpos_iff.mp hw))
      have hEδt : E δt = hHlin.eigenvalues₀ k₀ := by
        have h1 := (hE_eq_eig δt ⟨hδt0, le_refl δt⟩).1
        have hFδt : F δt = H_lin := rfl
        have hw := weyl_eigenvalue_bound hHlin (hF_herm δt) k₀
        have hnorm0 : ‖F δt - H_lin‖ = 0 := by rw [hFδt, sub_self, norm_zero]
        rw [hnorm0] at hw
        exact h1.trans (sub_eq_zero.mp (abs_nonpos_iff.mp hw))
      rw [hftc, hE0, hEδt, Real.norm_eq_abs, heval] at hle_int
      have h2le4 : 2 * ‖V‖ ^ 2 * δt ^ 2 / g ≤ 4 * ‖V‖ ^ 2 * δt ^ 2 / g :=
        div_le_div_of_nonneg_right
          (by linarith [mul_nonneg (sq_nonneg ‖V‖) (sq_nonneg δt)]) hgap.pos.le
      exact hle_int.trans h2le4
  · push Not at hcase
    have hw := weyl_eigenvalue_bound hH hHlin k₀
    have hsub : H_lin - H = (δt : ℂ) • V := by simp [H_lin]
    rw [hk₀, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδt0] at hw
    have hg := hgap.pos
    have hquad : δt * ‖V‖ ≤ 4 * ‖V‖ ^ 2 * δt ^ 2 / g := by
      rw [le_div_iff₀ hg]
      nlinarith
    exact hw.trans hquad

/-- **Lemma 3 (Special perturbation energy bound, `main.tex:206-216`, Appendix E
`main.tex:600-649`)**: Under the Magnus small-step hypothesis
`δt * (‖H‖ + α δt + β δt²) ≤ 1 / 32`, if the first-order Magnus perturbation `V` satisfies
`⟨ψ_k | V | ψ_k⟩ = 0` for an isolated eigenstate `ψ_k` of `H = ∑ H_n` with spectral gap `g`, then
the effective Hamiltonian eigenvalue `Ẽ_k` shifts by at most
`O(δt² (α² / g + β + (α + β δt) ‖H‖))`. -/
theorem special_perturbation_energy_bound {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt E_k g : ℝ} {ψ_k : EuclideanSpace ℂ ι}
    {k₀ : Fin (Fintype.card ι)}
    (hδt0 : 0 ≤ δt)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (hψ_norm : ‖ψ_k‖ = 1)
    (hψ_eig : (hamiltonianSum H).toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k)
    (hgap : HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ_k) g)
    (hk₀ : (isHermitian_hamiltonianSum hH).eigenvalues₀ k₀ = E_k)
    (hoff : inner ℂ ψ_k ((firstOrderPerturb H).toEuclideanLin ψ_k) = 0) :
    have hHeff : (effectiveHamiltonian H δt).IsHermitian :=
      (effectiveHamiltonian_props hH hδt0 (by linarith)).1
    |hHeff.eigenvalues₀ k₀ - E_k| ≤
      δt ^ 2 * (alphaParam H ^ 2 / g + (1 / 3 : ℝ) * betaParam H +
        (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
          (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2)) := by
  intro hHeff
  have hV_herm := isHermitian_firstOrderPerturb hH
  have hsec := linear_perturbation_eigenvalue_second_order
    (isHermitian_hamiltonianSum hH) hV_herm hHeff hψ_norm hψ_eig hgap hk₀ hoff hδt0
  have ⟨_, hrem, _, _⟩ := magnus_effectiveHamiltonian_bounds hH hδt0 hsmall
  have hrem_δt := hrem δt ⟨hδt0, le_refl δt⟩
  have hV_norm : ‖firstOrderPerturb H‖ ≤ alphaParam H / 2 := norm_firstOrderPerturb_le H
  have hV_sq : 4 * ‖firstOrderPerturb H‖ ^ 2 * δt ^ 2 / g ≤ δt ^ 2 * (alphaParam H ^ 2 / g) := by
    have hg := hgap.pos
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hV_norm 2
    have h4 : 4 * ‖firstOrderPerturb H‖ ^ 2 ≤ alphaParam H ^ 2 := by
      linarith [show (alphaParam H / 2) ^ 2 = alphaParam H ^ 2 / 4 by ring]
    calc
      4 * ‖firstOrderPerturb H‖ ^ 2 * δt ^ 2 / g
          ≤ alphaParam H ^ 2 * δt ^ 2 / g := by gcongr
      _ = δt ^ 2 * (alphaParam H ^ 2 / g) := by ring
  calc
    |hHeff.eigenvalues₀ k₀ - E_k|
        ≤ 4 * ‖firstOrderPerturb H‖ ^ 2 * δt ^ 2 / g +
            ‖effectiveHamiltonian H δt - (hamiltonianSum H + (δt : ℂ) • firstOrderPerturb H)‖ :=
          hsec
    _ ≤ δt ^ 2 * (alphaParam H ^ 2 / g) +
          δt ^ 2 * ((1 / 3 : ℝ) * betaParam H +
            (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
              (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2)) :=
          add_le_add hV_sq hrem_δt
    _ = _ := by ring

/-- **Lemma 3 (Local-Hamiltonian `N`-scaling form, Eq. (12), `main.tex:213`)**:
For a normalized local Hamiltonian on `N ≥ 1` sites with `‖H‖ ≤ cH * N`, `α ≤ cA * N`,
`β ≤ cB * N`, and step size `0 ≤ δt ≤ 1` satisfying the Magnus small-step bound,
`|Ẽ_k - E_k| ≤ C * N² * δt² * max 1 (1 / g²)` with an explicit constant `C` independent of
`N`, `δt`, and `g`. -/
theorem special_perturbation_local_scaling {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {δt E_k g N cH cA cB : ℝ} {ψ_k : EuclideanSpace ℂ ι}
    {k₀ : Fin (Fintype.card ι)}
    (hN1 : 1 ≤ N) (hcH : 0 ≤ cH) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hH_le : ‖hamiltonianSum H‖ ≤ cH * N)
    (hA_le : alphaParam H ≤ cA * N)
    (hB_le : betaParam H ≤ cB * N)
    (hδt0 : 0 ≤ δt) (hδt1 : δt ≤ 1)
    (hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32)
    (hψ_norm : ‖ψ_k‖ = 1)
    (hψ_eig : (hamiltonianSum H).toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k)
    (hgap : HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ_k) g)
    (hk₀ : (isHermitian_hamiltonianSum hH).eigenvalues₀ k₀ = E_k)
    (hoff : inner ℂ ψ_k ((firstOrderPerturb H).toEuclideanLin ψ_k) = 0) :
    have hHeff : (effectiveHamiltonian H δt).IsHermitian :=
      (effectiveHamiltonian_props hH hδt0 (by linarith)).1
    |hHeff.eigenvalues₀ k₀ - E_k| ≤
      (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
        N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) := by
  intro hHeff
  have hbase := special_perturbation_energy_bound hH hδt0 hsmall hψ_norm hψ_eig hgap hk₀ hoff
  have hg := hgap.pos
  have hinv_le : 1 / g ≤ max 1 (1 / g ^ 2) := by
    by_cases hg1 : 1 ≤ g
    · exact (div_le_one hg |>.mpr hg1).trans (le_max_left _ _)
    · push Not at hg1
      have h1 : 1 / g ≤ 1 / g ^ 2 := by
        rw [div_le_div_iff₀ hg (pow_pos hg 2)]
        nlinarith
      exact h1.trans (le_max_right _ _)
  have h1_le : (1 : ℝ) ≤ max 1 (1 / g ^ 2) := le_max_left _ _
  have hA_sq : alphaParam H ^ 2 / g ≤ cA ^ 2 * N ^ 2 * max 1 (1 / g ^ 2) := by
    have h1 : alphaParam H ^ 2 ≤ (cA * N) ^ 2 :=
      pow_le_pow_left₀ (alphaParam_nonneg H) hA_le 2
    calc
      alphaParam H ^ 2 / g = alphaParam H ^ 2 * (1 / g) := by ring
      _ ≤ (cA * N) ^ 2 * max 1 (1 / g ^ 2) :=
          mul_le_mul h1 hinv_le (by positivity) (by positivity)
      _ = cA ^ 2 * N ^ 2 * max 1 (1 / g ^ 2) := by ring
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  have hB_term : (1 / 3 : ℝ) * betaParam H ≤ (1 / 3 : ℝ) * cB * N ^ 2 * max 1 (1 / g ^ 2) := by
    have h1 : betaParam H ≤ cB * N ^ 2 := hB_le.trans (mul_le_mul_of_nonneg_left hN_le_sq hcB)
    calc
      (1 / 3 : ℝ) * betaParam H ≤ (1 / 3 : ℝ) * (cB * N ^ 2) := by linarith
      _ ≤ (1 / 3 : ℝ) * (cB * N ^ 2) * max 1 (1 / g ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (1 / 3 : ℝ) * cB * N ^ 2 * max 1 (1 / g ^ 2) := by ring
  have hcross : (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
      (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤
      (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) * N ^ 2 * max 1 (1 / g ^ 2) := by
    have hα0 := alphaParam_nonneg H
    have hβ0 := betaParam_nonneg H
    have hδ2 : δt ^ 2 ≤ 1 := by nlinarith
    have hfac1 : alphaParam H + betaParam H * δt ≤ (cA + cB) * N := by
      have : betaParam H * δt ≤ betaParam H := mul_le_of_le_one_right hβ0 hδt1
      linarith
    have hfac2 : ‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2 ≤
        (cH + cA + cB) * N := by
      have h1 : alphaParam H * δt ≤ alphaParam H := mul_le_of_le_one_right hα0 hδt1
      have h2 : betaParam H * δt ^ 2 ≤ betaParam H := mul_le_of_le_one_right hβ0 hδ2
      linarith
    have hprod : (alphaParam H + betaParam H * δt) *
        (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤
        ((cA + cB) * N) * ((cH + cA + cB) * N) :=
      mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    calc
      (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
          (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2)
          ≤ (4 / 3 : ℝ) * (((cA + cB) * N) * ((cH + cA + cB) * N)) := by linarith
      _ ≤ (4 / 3 : ℝ) * (((cA + cB) * N) * ((cH + cA + cB) * N)) * max 1 (1 / g ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) * N ^ 2 * max 1 (1 / g ^ 2) := by ring
  have hsum : alphaParam H ^ 2 / g + (1 / 3 : ℝ) * betaParam H +
      (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
        (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤
      (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
        N ^ 2 * max 1 (1 / g ^ 2) := by
    linarith
  calc
    |hHeff.eigenvalues₀ k₀ - E_k|
        ≤ δt ^ 2 * (alphaParam H ^ 2 / g + (1 / 3 : ℝ) * betaParam H +
            (4 / 3 : ℝ) * (alphaParam H + betaParam H * δt) *
              (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2)) := hbase
    _ ≤ δt ^ 2 * ((cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
          N ^ 2 * max 1 (1 / g ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg δt)
    _ = _ := by ring

end RankOneTraceAndLemma3

section SufficientConditionsAndCounterexample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any commutator `[H, B]` with a Hermitian matrix `H` has vanishing expectation value in every
eigenstate `ψ` of `H`. -/
theorem inner_comm_eq_zero_of_eigen {H B : Matrix ι ι ℂ} {E : ℝ} {ψ : EuclideanSpace ℂ ι}
    (hH : H.IsHermitian) (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    inner ℂ ψ ((comm H B).toEuclideanLin ψ) = 0 := by
  rw [comm_eq, map_sub, LinearMap.sub_apply, toEuclideanLin_mul, toEuclideanLin_mul,
    inner_sub_right, inner_toEuclideanLin_hermitian hH ψ (B.toEuclideanLin ψ),
    hψ, inner_smul_left, Complex.conj_ofReal, map_smul, inner_smul_right, sub_self]

/-- Symmetric form `⟨ψ | [B, H] | ψ⟩ = 0` for any eigenstate `ψ` of Hermitian `H`. -/
theorem inner_comm_right_eq_zero_of_eigen {H B : Matrix ι ι ℂ} {E : ℝ} {ψ : EuclideanSpace ℂ ι}
    (hH : H.IsHermitian) (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    inner ℂ ψ ((comm B H).toEuclideanLin ψ) = 0 := by
  have hskew : comm B H = -comm H B := by simp [comm_eq]
  rw [hskew, map_neg, LinearMap.neg_apply, inner_neg_right,
    inner_comm_eq_zero_of_eigen hH hψ, neg_zero]

/-- **Sufficient condition 1 (Two-layer Hamiltonians, `main.tex:191-200`)**:
For any two-term decomposition `H = H₀ + H₁` of Hermitian matrices and any eigenstate `ψ` of `H`,
the first-order Magnus perturbation has vanishing diagonal expectation value `⟨ψ | V | ψ⟩ = 0`. -/
theorem inner_firstOrderPerturb_eq_zero_two_layers {H : Fin 2 → Matrix ι ι ℂ} {E : ℝ}
    {ψ : EuclideanSpace ℂ ι} (hH : ∀ j, (H j).IsHermitian)
    (hψ : (hamiltonianSum H).toEuclideanLin ψ = (E : ℂ) • ψ) :
    inner ℂ ψ ((firstOrderPerturb H).toEuclideanLin ψ) = 0 := by
  have hV : firstOrderPerturb H = (Complex.I / 2) • comm (H 1) (H 0) := by
    rw [firstOrderPerturb_eq, Fin.sum_univ_two]
    simp
  have hHsum : hamiltonianSum H = H 0 + H 1 := by
    rw [hamiltonianSum_eq, Fin.sum_univ_two]
  have hcomm : comm (H 1) (H 0) = comm (hamiltonianSum H) (H 0) := by
    rw [hHsum, comm_add_left, comm_self, zero_add]
  rw [hV, hcomm, map_smul, LinearMap.smul_apply, inner_smul_right,
    inner_comm_eq_zero_of_eigen (isHermitian_hamiltonianSum hH) hψ, mul_zero]

/-- Any real symmetric matrix admits a real-entry unit eigenvector in every nontrivial eigenspace
(`main.tex:219`). -/
theorem exists_real_eigenvector_of_real_symmetric {H : Matrix ι ι ℂ} {E : ℝ}
    {ψ : EuclideanSpace ℂ ι}
    (hreal : ∀ i j, (H i j).im = 0)
    (hψ_ne : ψ ≠ 0) (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    ∃ φ : EuclideanSpace ℂ ι,
      ‖φ‖ = 1 ∧ (∀ i, (φ i).im = 0) ∧ H.toEuclideanLin φ = (E : ℂ) • φ := by
  set u : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (fun i => ((ψ i).re : ℂ))
  set v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (fun i => ((ψ i).im : ℂ))
  have hH_re : ∀ i j, H i j = ((H i j).re : ℂ) := fun i j =>
    Complex.ext rfl (by simpa using hreal i j)
  have hu_eig : H.toEuclideanLin u = (E : ℂ) • u := by
    ext i
    have hi : (∑ j : ι, H i j * ψ j).re = E * (ψ i).re := by
      have h := congrArg (fun x : EuclideanSpace ℂ ι => (x i).re) hψ
      change (∑ j : ι, H i j * ψ j).re = ((E : ℂ) * ψ i).re at h
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
    have hsum_re : (∑ j : ι, H i j * ψ j).re = ∑ j : ι, (H i j).re * (ψ j).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_re, hreal i j, zero_mul, sub_zero]
    rw [hsum_re] at hi
    change ∑ j : ι, H i j * ((ψ j).re : ℂ) = (E : ℂ) * ((ψ i).re : ℂ)
    have hlhs : ∑ j : ι, H i j * ((ψ j).re : ℂ) =
        ((∑ j : ι, (H i j).re * (ψ j).re : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hH_re i j]
    rw [hlhs, hi]
    push_cast; rfl
  have hv_eig : H.toEuclideanLin v = (E : ℂ) • v := by
    ext i
    have hi : (∑ j : ι, H i j * ψ j).im = E * (ψ i).im := by
      have h := congrArg (fun x : EuclideanSpace ℂ ι => (x i).im) hψ
      change (∑ j : ι, H i j * ψ j).im = ((E : ℂ) * ψ i).im at h
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h
    have hsum_im : (∑ j : ι, H i j * ψ j).im = ∑ j : ι, (H i j).re * (ψ j).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_im, hreal i j, zero_mul, add_zero]
    rw [hsum_im] at hi
    change ∑ j : ι, H i j * ((ψ j).im : ℂ) = (E : ℂ) * ((ψ i).im : ℂ)
    have hlhs : ∑ j : ι, H i j * ((ψ j).im : ℂ) =
        ((∑ j : ι, (H i j).re * (ψ j).im : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hH_re i j]
    rw [hlhs, hi]
    push_cast; rfl
  by_cases hu0 : u ≠ 0
  · refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_, ?_⟩
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · intro i; simp [u]
    · rw [map_smul, hu_eig, smul_comm]
  · push Not at hu0
    have hv0 : v ≠ 0 := by
      intro hvz
      apply hψ_ne
      ext i
      have hre : (ψ i).re = 0 := by
        have := congrArg (fun x : EuclideanSpace ℂ ι => (x i).re) hu0
        simpa [u] using this
      have him : (ψ i).im = 0 := by
        have := congrArg (fun x : EuclideanSpace ℂ ι => (x i).re) hvz
        simpa [v] using this
      exact Complex.ext hre him
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · intro i; simp [v]
    · rw [map_smul, hv_eig, smul_comm]

/-- **Sufficient condition 2 (Real Hamiltonians, `main.tex:219`)**:
If every Hermitian layer `H_n` has real matrix entries and `ψ` has real entries, then
`⟨ψ | [H_n, H_m] | ψ⟩ = 0` for all `n, m`, and hence `⟨ψ | V | ψ⟩ = 0`. -/
theorem inner_firstOrderPerturb_eq_zero_of_real {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    {ψ : EuclideanSpace ℂ ι}
    (hH : ∀ j, (H j).IsHermitian)
    (hH_real : ∀ j a b, (H j a b).im = 0)
    (hψ_real : ∀ a, (ψ a).im = 0) :
    inner ℂ ψ ((firstOrderPerturb H).toEuclideanLin ψ) = 0 := by
  have hcomm0 : ∀ n m : Fin Γ, inner ℂ ψ ((comm (H n) (H m)).toEuclideanLin ψ) = 0 := by
    intro n m
    have hprod_real : (inner ℂ ψ ((H n * H m).toEuclideanLin ψ)).im = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ i : ι, (∑ j : ι, (∑ k : ι, H n i k * H m k j) * ψ j) * star (ψ i)).im = 0
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hhk : (H n i k).im = 0 := hH_real n i k
      have hkj : (H m k j).im = 0 := hH_real m k j
      have hψj : (ψ j).im = 0 := hψ_real j
      simp [Complex.mul_im, hhk, hkj, hψj, hψ_real i]
    have hconj : inner ℂ ψ ((H m * H n).toEuclideanLin ψ) =
        starRingEnd ℂ (inner ℂ ψ ((H n * H m).toEuclideanLin ψ)) := by
      have h1 := inner_conj_symm (𝕜 := ℂ) ((H n * H m).toEuclideanLin ψ) ψ
      rw [h1, toEuclideanLin_mul, toEuclideanLin_mul,
        inner_toEuclideanLin_hermitian (hH m), inner_toEuclideanLin_hermitian (hH n)]
    have hEq : inner ℂ ψ ((H m * H n).toEuclideanLin ψ) =
        inner ℂ ψ ((H n * H m).toEuclideanLin ψ) := by
      rw [hconj]
      exact Complex.ext (by simp only [Complex.conj_re])
        (by simp only [Complex.conj_im, hprod_real, neg_zero])
    rw [comm_eq, map_sub, LinearMap.sub_apply, inner_sub_right, hEq, sub_self]
  rw [firstOrderPerturb_eq, map_smul, LinearMap.smul_apply, inner_smul_right]
  have hsum0 : inner ℂ ψ
      ((∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0).toEuclideanLin ψ) = 0 := by
    simp only [map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs
    · exact hcomm0 n m
    · simp
  rw [hsum0, mul_zero]

/-- **Sufficient condition 3 (1D / nearest-neighbor totally ordered layers, `main.tex:221`)**:
If `[H_l, H_m] = 0` whenever `|l - m| > 1`, then for every eigenstate `ψ` of `H = ∑ H_n`,
`⟨ψ | [H_l, H_m] | ψ⟩ = 0` for all `l, m`, and consequently `⟨ψ | V | ψ⟩ = 0`. -/
theorem inner_firstOrderPerturb_eq_zero_of_nearest_neighbor {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    {E : ℝ} {ψ : EuclideanSpace ℂ ι}
    (hH : ∀ j, (H j).IsHermitian)
    (hψ : (hamiltonianSum H).toEuclideanLin ψ = (E : ℂ) • ψ)
    (hnn : ∀ l m : Fin Γ, 1 < Int.natAbs ((l : ℤ) - (m : ℤ)) → comm (H l) (H m) = 0) :
    inner ℂ ψ ((firstOrderPerturb H).toEuclideanLin ψ) = 0 := by
  have hH_herm := isHermitian_hamiltonianSum hH
  have hcomm_sum_right : ∀ (A : Matrix ι ι ℂ) (f : Fin Γ → Matrix ι ι ℂ),
      comm A (∑ m : Fin Γ, f m) = ∑ m : Fin Γ, comm A (f m) := fun A f => by
    simp only [comm_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hcomm_skew : ∀ A B : Matrix ι ι ℂ, comm A B = -comm B A := fun A B => by
    simp [comm_eq]
  have hadj : ∀ k : ℕ, (hk1 : k + 1 < Γ) →
      inner ℂ ψ ((comm (H ⟨k, Nat.lt_of_succ_lt hk1⟩) (H ⟨k + 1, hk1⟩)).toEuclideanLin ψ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk1
      have hcomm_sum : comm (H ⟨0, Nat.lt_of_succ_lt hk1⟩) (hamiltonianSum H) =
          comm (H ⟨0, Nat.lt_of_succ_lt hk1⟩) (H ⟨1, hk1⟩) := by
        rw [hamiltonianSum_eq, hcomm_sum_right]
        rw [Finset.sum_eq_single (⟨1, hk1⟩ : Fin Γ)]
        · intro m _ hm
          by_cases hm0 : (m : ℕ) = 0
          · have : m = ⟨0, Nat.lt_of_succ_lt hk1⟩ := Fin.ext hm0
            rw [this, comm_self]
          · have hgt : 1 < Int.natAbs ((0 : ℤ) - (m : ℤ)) := by
              have hne1 : (m : ℕ) ≠ 1 := fun h => hm (Fin.ext h)
              omega
            exact hnn ⟨0, Nat.lt_of_succ_lt hk1⟩ m hgt
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hcomm_sum]
      exact inner_comm_right_eq_zero_of_eigen hH_herm hψ
    | succ k ih =>
      intro hk2
      have hk1 : k + 1 < Γ := Nat.lt_of_succ_lt hk2
      have hk0 : k < Γ := Nat.lt_of_succ_lt hk1
      have hcomm_sum : comm (H ⟨k + 1, hk1⟩) (hamiltonianSum H) =
          comm (H ⟨k + 1, hk1⟩) (H ⟨k, hk0⟩) + comm (H ⟨k + 1, hk1⟩) (H ⟨k + 2, hk2⟩) := by
        rw [hamiltonianSum_eq, hcomm_sum_right]
        have hpair : ∀ m : Fin Γ, comm (H ⟨k + 1, hk1⟩) (H m) =
            (if m = ⟨k, hk0⟩ then comm (H ⟨k + 1, hk1⟩) (H ⟨k, hk0⟩) else 0) +
            (if m = ⟨k + 2, hk2⟩ then comm (H ⟨k + 1, hk1⟩) (H ⟨k + 2, hk2⟩) else 0) := by
          intro m
          by_cases hmk : m = ⟨k, hk0⟩
          · subst hmk
            have hne : (⟨k, hk0⟩ : Fin Γ) ≠ ⟨k + 2, hk2⟩ := by intro h; simp at h
            simp [hne]
          · by_cases hmk2 : m = ⟨k + 2, hk2⟩
            · subst hmk2; simp [hmk]
            · by_cases hmk1 : m = ⟨k + 1, hk1⟩
              · subst hmk1; simp [hmk, hmk2, comm_self]
              · have hgt : 1 < Int.natAbs (((k + 1 : ℕ) : ℤ) - (m : ℤ)) := by
                  have h1 : (m : ℕ) ≠ k := fun h => hmk (Fin.ext h)
                  have h2 : (m : ℕ) ≠ k + 1 := fun h => hmk1 (Fin.ext h)
                  have h3 : (m : ℕ) ≠ k + 2 := fun h => hmk2 (Fin.ext h)
                  omega
                simp [hmk, hmk2, hnn ⟨k + 1, hk1⟩ m hgt]
        rw [Finset.sum_congr rfl fun m _ => hpair m, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h0 := inner_comm_right_eq_zero_of_eigen hH_herm hψ (B := H ⟨k + 1, hk1⟩)
      rw [hcomm_sum, map_add, LinearMap.add_apply, inner_add_right] at h0
      have hprev : inner ℂ ψ ((comm (H ⟨k + 1, hk1⟩) (H ⟨k, hk0⟩)).toEuclideanLin ψ) = 0 := by
        rw [hcomm_skew, map_neg, LinearMap.neg_apply, inner_neg_right, ih hk1, neg_zero]
      rw [hprev, zero_add] at h0
      exact h0
  rw [firstOrderPerturb_eq, map_smul, LinearMap.smul_apply, inner_smul_right]
  have hsum0 : inner ℂ ψ
      ((∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0).toEuclideanLin ψ) = 0 := by
    simp only [map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hlt
    · by_cases hdiff : (n : ℕ) = (m : ℕ) + 1
      · have hn_lt : (m : ℕ) + 1 < Γ := hdiff ▸ n.isLt
        have hm_eq : m = ⟨(m : ℕ), Nat.lt_of_succ_lt hn_lt⟩ := Fin.ext rfl
        have hn_eq : n = ⟨(m : ℕ) + 1, hn_lt⟩ := Fin.ext hdiff
        rw [hm_eq, hn_eq, hcomm_skew, map_neg, LinearMap.neg_apply, inner_neg_right,
          hadj (m : ℕ) hn_lt, neg_zero]
      · have hgt : 1 < Int.natAbs ((n : ℤ) - (m : ℤ)) := by
          have : (m : ℕ) < (n : ℕ) := hlt
          omega
        rw [hnn n m hgt, map_zero, LinearMap.zero_apply, inner_zero_right]
    · simp
  rw [hsum0, mul_zero]

/-- **Sufficient condition 4 (Frustration-free Hamiltonians, `main.tex:223`)**:
If `ψ` is a simultaneous eigenstate of every local term `H_j` (`H_j ψ = e_j ψ`), then the
first-order product formula acts identically to exact time evolution on `ψ` for ALL step sizes
`δt : ℝ` and ALL step counts `L : ℕ`, with zero fidelity, phase, and Euclidean error. -/
theorem frustration_free_exact_trotter {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    {e : Fin Γ → ℝ} {ψ : EuclideanSpace ℂ ι}
    (hψ_norm : ‖ψ‖ = 1)
    (hff : ∀ j : Fin Γ, (H j).toEuclideanLin ψ = (e j : ℂ) • ψ) (δt : ℝ) (L : ℕ) :
    (trotterStep H δt ^ L).toEuclideanLin ψ =
      (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)).toEuclideanLin ψ ∧
    fidelityError (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt))
      (trotterStep H δt ^ L) ψ = 0 ∧
    phaseError (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt))
      (trotterStep H δt ^ L) ψ = 0 ∧
    euclideanStateError (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt))
      (trotterStep H δt ^ L) ψ = 0 := by
  have hE : (hamiltonianSum H).toEuclideanLin ψ = ((∑ j : Fin Γ, e j : ℝ) : ℂ) • ψ := by
    rw [hamiltonianSum_eq, map_sum, LinearMap.sum_apply]
    simp_rw [hff]
    rw [← Finset.sum_smul]
    push_cast; rfl
  have hstep : (trotterStep H δt).toEuclideanLin ψ =
      Complex.exp (-Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) * (δt : ℂ)) • ψ := by
    rw [trotterStep_eq]
    suffices hlist : ∀ (l : List (Fin Γ)),
        ((l.map fun j => exactEvolution (H j) δt).prod).toEuclideanLin ψ =
          Complex.exp (-Complex.I * ((l.map e).sum : ℂ) * (δt : ℂ)) • ψ by
      have h1 := hlist (List.finRange Γ)
      have hofFn : List.ofFn (fun j : Fin Γ => exactEvolution (H j) δt) =
          (List.finRange Γ).map (fun j => exactEvolution (H j) δt) := by
        rw [List.ofFn_eq_map]
      have hsum : ((List.finRange Γ).map e).sum = ∑ j : Fin Γ, e j := by
        rw [← Fin.sum_univ_def]
      simpa [hofFn, hsum] using h1
    intro l
    induction l with
    | nil => simp
    | cons j tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, toEuclideanLin_mul, ih, map_smul,
        exactEvolution_toEuclideanLin_eigen (hff j) δt, smul_smul, Complex.ofReal_add]
      congr 1
      rw [← Complex.exp_add]
      congr 1; ring
  have hpow : ∀ n : ℕ, (trotterStep H δt ^ n).toEuclideanLin ψ =
      Complex.exp (-Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) * (((n : ℝ) * δt : ℝ) : ℂ)) • ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', toEuclideanLin_mul, ih, map_smul, hstep, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast; ring
  have hact : (trotterStep H δt ^ L).toEuclideanLin ψ =
      (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt)).toEuclideanLin ψ := by
    rw [hpow L, exactEvolution_toEuclideanLin_eigen hE ((L : ℝ) * δt)]
  have hoverlap : stateOverlap (exactEvolution (hamiltonianSum H) ((L : ℝ) * δt))
      (trotterStep H δt ^ L) ψ = 1 := by
    rw [stateOverlap_eq, hact, exactEvolution_toEuclideanLin_eigen hE ((L : ℝ) * δt),
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm]
    have hnorm1 : ‖Complex.exp (-Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) *
        (((L : ℝ) * δt : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) * (((L : ℝ) * δt : ℝ) : ℂ) =
          ((-(∑ j : Fin Γ, e j) * ((L : ℝ) * δt) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hmul : starRingEnd ℂ (Complex.exp (-Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) *
        (((L : ℝ) * δt : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((∑ j : Fin Γ, e j : ℝ) : ℂ) *
          (((L : ℝ) * δt : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      simp
    rw [← mul_assoc, hmul, one_mul]
    simp
  refine ⟨hact, ?_, ?_, ?_⟩
  · rw [fidelityError_eq, hoverlap]; simp
  · rw [phaseError_eq, hoverlap]; simp
  · rw [euclideanStateError_eq, map_sub, LinearMap.sub_apply, hact, sub_self, norm_zero]

/-- **Three-layer counterexample (`main.tex:228-236`)**:
For `H₀ = X`, `H₁ = Y`, `H₂ = Z - X - Y` on `ℂ²`, the sum is `H = Z = diag(1, -1)`, `|0⟩` is a
unit eigenstate of `H` with eigenvalue `1`, yet `⟨0 | V | 0⟩ = 1 ≠ 0`, demonstrating that the
off-diagonal condition of Lemma 3 does not hold for arbitrary 3-layer decompositions. -/
theorem three_layer_pauli_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let H : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![X, Y, Z - X - Y]
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    (∀ j, (H j).IsHermitian) ∧
    hamiltonianSum H = Z ∧
    ‖ψ₀‖ = 1 ∧
    (hamiltonianSum H).toEuclideanLin ψ₀ = (1 : ℂ) • ψ₀ ∧
    inner ℂ ψ₀ ((firstOrderPerturb H).toEuclideanLin ψ₀) = 1 ∧
    inner ℂ ψ₀ ((firstOrderPerturb H).toEuclideanLin ψ₀) ≠ 0 := by
  intro X Y Z H ψ₀
  have hX : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hY : Y.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hZ : Z.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hH_herm : ∀ j : Fin 3, (H j).IsHermitian := by
    intro j
    fin_cases j
    · exact hX
    · exact hY
    · change (Z - X - Y).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, hZ.eq, hX.eq,
        hY.eq]
  have hsum : hamiltonianSum H = Z := by
    rw [hamiltonianSum_eq, Fin.sum_univ_three]
    change X + Y + (Z - X - Y) = Z
    abel
  have hψ_norm : ‖ψ₀‖ = 1 := by
    simp [ψ₀]
  have hψ_eig : (hamiltonianSum H).toEuclideanLin ψ₀ = (1 : ℂ) • ψ₀ := by
    rw [hsum]
    ext i
    fin_cases i
    · change ∑ j : Fin 2, Z 0 j * ψ₀.ofLp j = 1 * ψ₀.ofLp 0
      simp [Z, ψ₀, EuclideanSpace.single]
    · change ∑ j : Fin 2, Z 1 j * ψ₀.ofLp j = 1 * ψ₀.ofLp 1
      simp [Z, ψ₀, EuclideanSpace.single]
  have hV_val : inner ℂ ψ₀ ((firstOrderPerturb H).toEuclideanLin ψ₀) = 1 := by
    have hV_eq : firstOrderPerturb H =
        (Complex.I / 2) • (comm Y X + comm (Z - X - Y) X + comm (Z - X - Y) Y) := by
      rw [firstOrderPerturb_eq, Fin.sum_univ_three]
      simp [H, Fin.sum_univ_three, add_assoc]
    have hcomm_sum : comm Y X + comm (Z - X - Y) X + comm (Z - X - Y) Y =
        comm Z (X + Y) + comm Y X := by
      simp only [comm_eq, sub_mul, mul_sub, mul_add, add_mul]
      abel
    have hYX : comm Y X = (-2 * Complex.I) • Z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [comm_eq, X, Y, Z] <;> ring
    have hZ_comm0 : inner ℂ ψ₀ ((comm Z (X + Y)).toEuclideanLin ψ₀) = 0 :=
      inner_comm_eq_zero_of_eigen hZ (hsum ▸ hψ_eig)
    have hZ_val : inner ℂ ψ₀ (Z.toEuclideanLin ψ₀) = 1 := by
      rw [← hsum, hψ_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm]
      simp
    rw [hV_eq, hcomm_sum, hYX, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, inner_smul_right, inner_add_right, inner_smul_right,
      hZ_comm0, hZ_val]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    norm_num
  exact ⟨hH_herm, hsum, hψ_norm, hψ_eig, hV_val, by rw [hV_val]; exact one_ne_zero⟩

end SufficientConditionsAndCounterexample

end Papers.arxiv_2102_12655

end
