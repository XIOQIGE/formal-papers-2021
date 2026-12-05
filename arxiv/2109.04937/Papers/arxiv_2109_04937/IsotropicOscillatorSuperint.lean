module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.IsotropicOscillator
public import TauCeti.Geometry.Manifold.RegularValue.Rank

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Maximal Superintegrability of the Conformally Euclidean Isotropic Oscillator

Formalization under standard Lean axioms of the five-integral functional independence,
Proposition 1, and the free-particle rank bound from Section 2.1 of J. F. Carinena, M. F. Ranada,
and M. Santander, *Superintegrability of 3-dimensional Hamiltonian systems with conformally
Euclidean metrics. Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`).

## Main declarations

- `prop1_isMaximallySuperintegrable_of_ne`: maximal superintegrability on
  `isotropicPhaseDomain lam` for every `(k₁, k₂, k₃, k₄, lam)` with `k₁ ≠ 0 ∨ lam ≠ 0`, using
  the involutive triple `(K_{xxλ}, K_{yyλ}, K_{zzλ})` together with any pair of distinct
  off-diagonal quadratic integrals `(K_{xyλ}, K_{yzλ})`, `(K_{yzλ}, K_{zxλ})`, or
  `(K_{zxλ}, K_{xyλ})`.
- `prop1_isMaximallySuperintegrable`: maximal superintegrability whenever at least one of the five
  coupling parameters `(k₁, k₂, k₃, k₄, lam)` is nonzero.
- `mfderivRank_free_le`: exact rank upper bound `≤ 3` at every phase-space point in the
  free-motion limit `k₁ = k₂ = k₃ = k₄ = lam = 0`.
- `not_isMaximallySuperintegrable_free`: impossibility of maximal superintegrability via five
  quadratic Fradkin integrals in the free-motion limit `k₁ = k₂ = k₃ = k₄ = lam = 0`.

## Source correspondence

- Section 2.1 of `main.tex` (Proposition 1): five-integral
  functional independence and maximal superintegrability of `H_μ`, plus the sharp free-particle
  degeneracy boundary `k₁ = k₂ = k₃ = k₄ = λ = 0`.

-/

public section

namespace Papers.arxiv_2109_04937

open Filter Function Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

/-! ### Five-integral functional independence and Proposition 1 -/

private lemma isMaximallySuperintegrable_of_exists_det_ne_zero (k₁ k₂ k₃ k₄ lam : ℝ)
    {G₀ : Phase3 → Fin 2 → ℝ}
    (hG₀_an : ContDiffOn ℝ ω G₀ (isotropicPhaseDomain lam))
    (hG₀_int : ∀ j : Fin 2,
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
        (ham111MuOn k₁ k₂ k₃ k₄ lam) (fun z : isotropicPhaseDomain lam ↦ G₀ z.1 j))
    (hjac : ∃ z₀ ∈ isotropicPhaseDomain lam, ∃ w : Fin 5 → Phase3,
      ∀ v : Fin 5 → ℝ,
        (∀ i : Fin 3, (∑ j : Fin 5,
          fderiv ℝ (diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam)) z₀ (w j) *
            v j) = 0) →
        (∀ a : Fin 2, (∑ j : Fin 5,
          fderiv ℝ (fun y ↦ G₀ y a) z₀ (w j) * v j) = 0) →
        v = 0) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
        kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
      (fun z (j : Fin 2) ↦ G₀ z.1 j) := by
  let F : isotropicPhaseDomain lam → Fin 3 → ℝ :=
    fun z i ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
      kzzLam k₁ k₂ k₃ k₄ lam z.1] i
  let G : isotropicPhaseDomain lam → Fin 2 → ℝ := fun z j ↦ G₀ z.1 j
  have hF_eq : F = fun z i ↦
      diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1 := by
    ext z i
    fin_cases i <;> simp [F, kxxLam_def, kyyLam_def, kzzLam_def]
  have hint :
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsIntegrableSystem F := by
    rw [hF_eq]
    exact isIntegrableSystem_diagQuad k₁ k₂ k₃ k₄ lam
  have hH_smooth : ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ) ∞ (ham111MuOn k₁ k₂ k₃ k₄ lam) := by
    have hH_eq : ham111MuOn k₁ k₂ k₃ k₄ lam =
        fun z : isotropicPhaseDomain lam ↦ ham111Mu k₁ k₂ k₃ k₄ lam z.1 :=
      funext (ham111MuOn_def k₁ k₂ k₃ k₄ lam)
    rw [hH_eq]
    exact contMDiff_on_open (contDiffOn_ham111Mu k₁ k₂ k₃ k₄ lam)
  have hF_int : ∀ i : Fin 3,
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
        (ham111MuOn k₁ k₂ k₃ k₄ lam) (F · i) := by
    intro i
    rw [hF_eq]
    exact isFirstIntegral_diagQuad i k₁ k₂ k₃ k₄ lam
  have hG_smooth : ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 2 → ℝ) ∞ G :=
    contMDiff_on_open hG₀_an
  have hdense : Dense {z : isotropicPhaseDomain lam |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
        (Dynamics.joinIntegrals F G) z} := by
    let F₀ : Phase3 → Fin 3 → ℝ :=
      fun z i ↦ diagQuad i k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z
    let K₅₀ : Phase3 → Fin 5 → ℝ :=
      fun z i ↦ Dynamics.joinIntegrals F₀ G₀ z ((finSumFinEquiv (m := 3) (n := 2)).symm i)
    let K₅ : isotropicPhaseDomain lam → Fin 5 → ℝ := fun z i ↦ K₅₀ z.1 i
    have hK₅₀_an : ContDiffOn ℝ ω K₅₀ (isotropicPhaseDomain lam) := by
      refine contDiffOn_pi.2 fun i ↦ ?_
      rcases h : (finSumFinEquiv (m := 3) (n := 2)).symm i with a | b
      · simpa [K₅₀, h] using contDiffOn_diagQuad a k₁ k₂ k₃ k₄ lam
      · have hproj : (fun x : Phase3 ↦ K₅₀ x i) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) b) ∘ G₀ := by
          ext x
          simp [K₅₀, h]
        rw [hproj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) b).contDiff
          |>.comp_contDiffOn hG₀_an
    obtain ⟨z₀, hz₀, w, hv_inj⟩ := hjac
    have hK₅_dense : Dense {z : isotropicPhaseDomain lam |
        TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ z} := by
      let C : Unit → Set Phase3 := fun _ ↦ (isotropicPhaseDomain lam : Set Phase3)
      refine Dynamics.dense_setOf_isRegularPoint_of_analytic (isotropicPhaseDomain lam) K₅₀
        hK₅₀_an K₅ (fun _ ↦ rfl) w C (fun _ ↦ (isotropicPhaseDomain lam).isOpen)
        (fun _ ↦ isPreconnected_isotropicPhaseDomain lam) (fun _ ↦ Subset.rfl)
        (fun _ hz ↦ Set.mem_iUnion.2 ⟨(), hz⟩) fun _ ↦ ⟨z₀, hz₀, ?_⟩
      by_contra hdet
      obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      have hK₅₀_diff : DifferentiableAt ℝ K₅₀ z₀ :=
        ((hK₅₀_an.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
          ((isotropicPhaseDomain lam).isOpen.mem_nhds hz₀)).differentiableAt (by simp)
      have hdiffK : ∀ i : Fin 5, DifferentiableAt ℝ (fun y : Phase3 ↦ K₅₀ y i) z₀ := fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt.comp z₀
          hK₅₀_diff
      have hrow : ∀ s : Fin 3 ⊕ Fin 2,
          (∑ j : Fin 5, fderiv ℝ (fun y ↦ Dynamics.joinIntegrals F₀ G₀ y s) z₀ (w j) * v j) =
            0 := by
        intro s
        have hcomp := congrFun hv_zero (finSumFinEquiv (m := 3) (n := 2) s)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hcomp
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hcomp
        rw [fderiv_pi hdiffK, ContinuousLinearMap.pi_apply]
        have hfun : (fun y : Phase3 ↦ K₅₀ y (finSumFinEquiv (m := 3) (n := 2) s)) =
            fun y ↦ Dynamics.joinIntegrals F₀ G₀ y s := by
          ext y
          simp [K₅₀]
        rw [hfun]
      apply hv_ne
      exact hv_inj v (fun a ↦ hrow (Sum.inl a)) (fun b ↦ hrow (Sum.inr b))
    refine hK₅_dense.mono fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hz ⊢
    let e : (Fin 5 → ℝ) →L[ℝ] (Fin 3 ⊕ Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v s ↦ v (finSumFinEquiv (m := 3) (n := 2) s)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have he_surj : Function.Surjective e := fun y ↦
      ⟨fun i ↦ y ((finSumFinEquiv (m := 3) (n := 2)).symm i), by ext s; simp [e]⟩
    have hjoin_eq : Dynamics.joinIntegrals F G = e ∘ K₅ := by
      ext z (a | b)
      · have hF0 : F₀ z.1 a = F z a := by
          rw [hF_eq]
        simp [e, K₅, K₅₀, hF0]
      · simp [e, K₅, K₅₀, G]
    have hK₅_diff : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ z :=
      (contMDiff_on_open hK₅₀_an z).mdifferentiableAt (by simp)
    rw [hjoin_eq, mfderiv_comp z (e.hasMFDerivAt.mdifferentiableAt) hK₅_diff,
      e.hasMFDerivAt.mfderiv]
    exact he_surj.comp hz
  exact {
    integrable := hint
    contMDiff_hamiltonian := hH_smooth
    isFirstIntegral_involutive := hF_int
    contMDiff_additional := hG_smooth
    isFirstIntegral_additional := hG₀_int
    dense_setOf_isRegularPoint := hdense
    card_additional_pos := by simp
    card_sum_eq := by simp
  }

private lemma isMaximallySuperintegrable_pair_of_ne (k₁ k₂ k₃ k₄ lam : ℝ)
    (hne : k₁ ≠ 0 ∨ lam ≠ 0) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
        kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
      (fun z (j : Fin 2) ↦ ![offDiagQuad a b k₁ ![k₂, k₃, k₄] lam
          (ham111Mu k₁ k₂ k₃ k₄ lam) z.1,
        offDiagQuad b c k₁ ![k₂, k₃, k₄] lam
          (ham111Mu k₁ k₂ k₃ k₄ lam) z.1] j) := by
  let lin : Fin 3 → ℝ := ![k₂, k₃, k₄]
  let G₀ : Phase3 → Fin 2 → ℝ := fun z j ↦
    ![offDiagQuad a b k₁ lin lam (ham111Mu k₁ k₂ k₃ k₄ lam) z,
      offDiagQuad b c k₁ lin lam (ham111Mu k₁ k₂ k₃ k₄ lam) z] j
  have hG₀_an : ContDiffOn ℝ ω G₀ (isotropicPhaseDomain lam) := by
    refine contDiffOn_pi.2 fun j ↦ ?_
    fin_cases j
    · exact contDiffOn_offDiagQuad a b k₁ k₂ k₃ k₄ lam
    · exact contDiffOn_offDiagQuad b c k₁ k₂ k₃ k₄ lam
  have hG₀_int : ∀ j : Fin 2,
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam)).IsFirstIntegral
        (ham111MuOn k₁ k₂ k₃ k₄ lam) (fun z : isotropicPhaseDomain lam ↦ G₀ z.1 j) := by
    intro j
    fin_cases j
    · exact isFirstIntegral_offDiagQuad a b k₁ k₂ k₃ k₄ lam
    · exact isFirstIntegral_offDiagQuad b c k₁ k₂ k₃ k₄ lam
  refine isMaximallySuperintegrable_of_exists_det_ne_zero k₁ k₂ k₃ k₄ lam hG₀_an hG₀_int ?_
  have hm_exists : ∃ m : ℝ, m ≠ 0 ∧ 2 * k₁ + m ^ 2 * lam ≠ 0 := by
    by_cases h1 : 2 * k₁ + 1 ^ 2 * lam ≠ 0
    · exact ⟨1, one_ne_zero, h1⟩
    · refine ⟨2, two_ne_zero, fun h2 ↦ ?_⟩
      push Not at h1
      have hlam : lam = 0 := by linarith
      have hk1 : k₁ = 0 := by linarith
      rcases hne with hk | hl
      · exact hk hk1
      · exact hl hlam
  obtain ⟨m, hm_ne, hc_ne⟩ := hm_exists
  let coef : ℝ := 2 * k₁ + m ^ 2 * lam
  let P₁ : Polynomial ℝ := Polynomial.C (lin a) + Polynomial.C coef * Polynomial.X +
    Polynomial.C (lam * (4 * lin c - 3 * lin a)) * Polynomial.X ^ 2
  let P₂ : Polynomial ℝ := Polynomial.C (lin c) + Polynomial.C (2 * coef) * Polynomial.X +
    Polynomial.C (lam * (3 * lin c + 4 * lin a)) * Polynomial.X ^ 2
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    simp only [P₁, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, OfNat.one_ne_ofNat, ↓reduceIte,
      add_zero] at hc1
    norm_num at hc1
    exact hc_ne hc1
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    simp only [P₂, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, OfNat.one_ne_ofNat, ↓reduceIte,
      add_zero] at hc1
    norm_num at hc1
    exact hc_ne hc1
  let Q : Polynomial ℝ := P₁ * P₂
  have hQ_ne : Q ≠ 0 := mul_ne_zero hP₁_ne hP₂_ne
  let r : ℝ := if lam ≤ 0 then 1 else (5 * lam + 1)⁻¹
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with hlam
    · exact zero_lt_one
    · have hpos : 0 < 5 * lam + 1 := by linarith
      exact inv_pos.mpr hpos
  obtain ⟨t, ht_mem, ht_not⟩ :=
    (Set.Ioo_infinite hr_pos).exists_notMem_finset Q.roots.toFinset
  have ht_pos : 0 < t := ht_mem.1
  have ht_lt : t < r := ht_mem.2
  have hQ_eval : Polynomial.eval t Q ≠ 0 :=
    (Polynomial.mem_roots hQ_ne).not.1 (by simpa using ht_not)
  have hP₁_eval : Polynomial.eval t P₁ ≠ 0 := fun h ↦ hQ_eval (by simp [Q, h])
  have hP₂_eval : Polynomial.eval t P₂ ≠ 0 := fun h ↦ hQ_eval (by simp [Q, h])
  let q₀ : E3 := t • e3 a + (2 * t) • e3 c
  let p₀ : E3 := m • e3 b
  let z₀ : Phase3 := (q₀, p₀)
  have hq₀_norm : ‖q₀‖ ^ 2 = 5 * t ^ 2 := by
    simp only [q₀, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_e3_right, e3_apply, conj_trivial, hac, hac.symm,
      ↓reduceIte]
    ring
  have hD_pos : 0 < 1 - lam * (5 * t ^ 2) := by
    rcases le_or_gt lam 0 with hlam | hlam
    · have h1 : lam * (5 * t ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam (by positivity)
      linarith
    · have hr_eq : r = (5 * lam + 1)⁻¹ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hlam)
      rw [hr_eq] at ht_lt
      have ht_sq : t ^ 2 < (5 * lam + 1)⁻¹ ^ 2 := by nlinarith
      have h1 : 5 * lam * t ^ 2 < 5 * lam * (5 * lam + 1)⁻¹ ^ 2 :=
        mul_lt_mul_of_pos_left ht_sq (by positivity)
      have h2 : 5 * lam * (5 * lam + 1)⁻¹ ^ 2 < 1 := by
        have hpos : 0 < 5 * lam + 1 := by positivity
        rw [inv_pow, mul_inv_lt_iff₀ (sq_pos_of_pos hpos)]
        nlinarith
      linarith
  have hz₀ : z₀ ∈ isotropicPhaseDomain lam := by
    rw [mem_isotropicPhaseDomain_iff, hq₀_norm]
    exact hD_pos
  set denom : ℝ := 1 - lam * (5 * t ^ 2) with hdenom_def
  have hD_ne : denom ≠ 0 := hD_pos.ne'
  let ea : E3 := e3 a
  let eb : E3 := e3 b
  let ec : E3 := e3 c
  let w : Fin 5 → Phase3 := ![(0, eb), (ea, 0), (0, ea), (0, ec), (ec, 0)]
  refine ⟨z₀, hz₀, w, fun v hvF hvG ↦ ?_⟩
  have hq_a : q₀ a = t := by simp [q₀, hac]
  have hq_b : q₀ b = 0 := by simp [q₀, hab.symm, hbc]
  have hq_c : q₀ c = 2 * t := by simp [q₀, hac.symm]
  have hp_a : p₀ a = 0 := by simp [p₀, hab]
  have hp_b : p₀ b = m := by simp [p₀]
  have hp_c : p₀ c = 0 := by simp [p₀, hbc.symm]
  have hμ_eq : isotropicMu lam z₀ = denom⁻¹ := by
    rw [isotropicMu_def, hq₀_norm, ← hdenom_def]
  have hH_eq : ham111 k₁ k₂ k₃ k₄ z₀ =
      (1 / 2 : ℝ) * m ^ 2 + k₁ * (5 * t ^ 2) + lin a * t + lin c * (2 * t) := by
    have hp₀_norm : ‖p₀‖ ^ 2 = m ^ 2 := by
      rw [norm_sq_eq_coords]
      fin_cases b <;> simp [p₀, e3_apply]
    have hlin_sum : k₂ * q₀ 0 + k₃ * q₀ 1 + k₄ * q₀ 2 = lin a * t + lin c * (2 * t) := by
      simp only [q₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply, lin]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc hac ⊢ <;> ring
    rw [ham111_def]
    change (1 / 2 : ℝ) * ‖p₀‖ ^ 2 +
        (k₁ * ‖q₀‖ ^ 2 + k₂ * q₀ 0 + k₃ * q₀ 1 + k₄ * q₀ 2) = _
    rw [hp₀_norm, hq₀_norm]
    linarith
  have hv0 : v 0 = 0 := by
    have hb_eq := hvF b
    simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hb_eq
    rw [fderiv_diagQuad_apply b k₁ k₂ k₃ k₄ lam hz₀ 0 eb,
      fderiv_diagQuad_apply b k₁ k₂ k₃ k₄ lam hz₀ ea 0,
      fderiv_diagQuad_apply b k₁ k₂ k₃ k₄ lam hz₀ 0 ea,
      fderiv_diagQuad_apply b k₁ k₂ k₃ k₄ lam hz₀ 0 ec,
      fderiv_diagQuad_apply b k₁ k₂ k₃ k₄ lam hz₀ ec 0] at hb_eq
    simp [z₀, hq_b, hp_b, ea, eb, ec, hab.symm, hbc] at hb_eq
    exact hb_eq.resolve_left hm_ne
  have hv2_rel : lin b * v 1 + m * v 2 = 0 := by
    have hab_eq := hvG 0
    have hG0_eq : (fun y ↦ G₀ y 0) =
        offDiagQuad a b k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) := rfl
    rw [hG0_eq] at hab_eq
    simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hab_eq
    rw [fderiv_offDiagQuad_apply a b k₁ k₂ k₃ k₄ lam hz₀ 0 eb,
      fderiv_offDiagQuad_apply a b k₁ k₂ k₃ k₄ lam hz₀ ea 0,
      fderiv_offDiagQuad_apply a b k₁ k₂ k₃ k₄ lam hz₀ 0 ea,
      fderiv_offDiagQuad_apply a b k₁ k₂ k₃ k₄ lam hz₀ 0 ec,
      fderiv_offDiagQuad_apply a b k₁ k₂ k₃ k₄ lam hz₀ ec 0] at hab_eq
    simp only [z₀, hq_b, hp_a, hp_b, ea, eb, ec, PiLp.zero_apply, e3_apply, hab, hab.symm, hbc,
      hac, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      inner_zero_right, inner_e3_right] at hab_eq
    linear_combination hab_eq
  have hv3_rel : m * v 3 + lin b * v 4 = 0 := by
    have hbc_eq := hvG 1
    have hG1_eq : (fun y ↦ G₀ y 1) =
        offDiagQuad b c k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) := rfl
    rw [hG1_eq] at hbc_eq
    simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hbc_eq
    rw [fderiv_offDiagQuad_apply b c k₁ k₂ k₃ k₄ lam hz₀ 0 eb,
      fderiv_offDiagQuad_apply b c k₁ k₂ k₃ k₄ lam hz₀ ea 0,
      fderiv_offDiagQuad_apply b c k₁ k₂ k₃ k₄ lam hz₀ 0 ea,
      fderiv_offDiagQuad_apply b c k₁ k₂ k₃ k₄ lam hz₀ 0 ec,
      fderiv_offDiagQuad_apply b c k₁ k₂ k₃ k₄ lam hz₀ ec 0] at hbc_eq
    simp only [z₀, hq_b, hp_b, hp_c, ea, eb, ec, PiLp.zero_apply, e3_apply, hab.symm, hbc,
      hbc.symm, hac.symm, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      inner_zero_right, inner_e3_right] at hbc_eq
    linear_combination hbc_eq
  have ha_eq := hvF a
  have hc_eq := hvF c
  simp only [Fin.sum_univ_five, hv0, mul_zero, zero_add, w, Matrix.cons_val_one,
    Matrix.cons_val] at ha_eq hc_eq
  rw [fderiv_diagQuad_apply a k₁ k₂ k₃ k₄ lam hz₀ ea 0,
    fderiv_diagQuad_apply a k₁ k₂ k₃ k₄ lam hz₀ 0 ea,
    fderiv_diagQuad_apply a k₁ k₂ k₃ k₄ lam hz₀ 0 ec,
    fderiv_diagQuad_apply a k₁ k₂ k₃ k₄ lam hz₀ ec 0] at ha_eq
  rw [fderiv_diagQuad_apply c k₁ k₂ k₃ k₄ lam hz₀ ea 0,
    fderiv_diagQuad_apply c k₁ k₂ k₃ k₄ lam hz₀ 0 ea,
    fderiv_diagQuad_apply c k₁ k₂ k₃ k₄ lam hz₀ 0 ec,
    fderiv_diagQuad_apply c k₁ k₂ k₃ k₄ lam hz₀ ec 0] at hc_eq
  simp only [z₀, hq_a, hq_c, hp_a, hp_c, ea, ec, PiLp.zero_apply, e3_apply,
    hac, hac.symm, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, inner_zero_right,
    inner_add_left, inner_smul_left, inner_e3_right, conj_trivial, mul_one] at ha_eq hc_eq
  simp only [ham111Mu_def] at ha_eq hc_eq
  have hgrad_a : (ham111GradQ k₁ k₂ k₃ k₄ z₀) a = 2 * k₁ * t + lin a := by
    rw [← inner_e3_right (ham111GradQ k₁ k₂ k₃ k₄ z₀) a, inner_ham111GradQ_e3, hq_a]
  have hgrad_c : (ham111GradQ k₁ k₂ k₃ k₄ z₀) c = 2 * k₁ * (2 * t) + lin c := by
    rw [← inner_e3_right (ham111GradQ k₁ k₂ k₃ k₄ z₀) c, inner_ham111GradQ_e3, hq_c]
  change (2 * (2 * k₁ * t + lin a + 2 * lam * t * (isotropicMu lam z₀ * ham111 k₁ k₂ k₃ k₄ z₀)) +
    2 * lam * t ^ 2 * (isotropicMu lam z₀ * (ham111GradQ k₁ k₂ k₃ k₄ z₀) a +
      ham111 k₁ k₂ k₃ k₄ z₀ * (2 * lam * isotropicMu lam z₀ ^ 2 * t))) * v 1 +
    2 * lam * t ^ 2 * (isotropicMu lam z₀ * (ham111GradQ k₁ k₂ k₃ k₄ z₀) c +
      ham111 k₁ k₂ k₃ k₄ z₀ * (2 * lam * isotropicMu lam z₀ ^ 2 * (2 * t))) * v 4 = 0 at ha_eq
  change 2 * lam * (2 * t) ^ 2 * (isotropicMu lam z₀ * (ham111GradQ k₁ k₂ k₃ k₄ z₀) a +
      ham111 k₁ k₂ k₃ k₄ z₀ * (2 * lam * isotropicMu lam z₀ ^ 2 * t)) * v 1 +
    (2 * (2 * k₁ * (2 * t) + lin c +
        2 * lam * (2 * t) * (isotropicMu lam z₀ * ham111 k₁ k₂ k₃ k₄ z₀)) +
      2 * lam * (2 * t) ^ 2 * (isotropicMu lam z₀ * (ham111GradQ k₁ k₂ k₃ k₄ z₀) c +
        ham111 k₁ k₂ k₃ k₄ z₀ * (2 * lam * isotropicMu lam z₀ ^ 2 * (2 * t)))) * v 4 = 0 at hc_eq
  rw [hμ_eq, hH_eq, hgrad_a, hgrad_c] at ha_eq hc_eq
  have hP₁_val : Polynomial.eval t P₁ =
      lin a + (2 * k₁ + m ^ 2 * lam) * t + lam * (4 * lin c - 3 * lin a) * t ^ 2 := by
    simp [P₁, coef]
  have hP₂_val : Polynomial.eval t P₂ =
      lin c + 2 * (2 * k₁ + m ^ 2 * lam) * t + lam * (3 * lin c + 4 * lin a) * t ^ 2 := by
    simp [P₂, coef]
  have hsys1 : (2 * (1 - 4 * lam * t ^ 2) * Polynomial.eval t P₁ / denom ^ 2) * v 1 +
      (2 * lam * t ^ 2 * Polynomial.eval t P₂ / denom ^ 2) * v 4 = 0 := by
    rw [← ha_eq, hP₁_val, hP₂_val]
    field_simp
    rw [hdenom_def]
    ring
  have hsys2 : (8 * lam * t ^ 2 * Polynomial.eval t P₁ / denom ^ 2) * v 1 +
      (2 * (1 - lam * t ^ 2) * Polynomial.eval t P₂ / denom ^ 2) * v 4 = 0 := by
    rw [← hc_eq, hP₁_val, hP₂_val]
    field_simp
    rw [hdenom_def]
    ring
  have hv1 : v 1 = 0 := by
    have hcomb : (1 - lam * t ^ 2) *
        ((2 * (1 - 4 * lam * t ^ 2) * Polynomial.eval t P₁ / denom ^ 2) * v 1 +
          (2 * lam * t ^ 2 * Polynomial.eval t P₂ / denom ^ 2) * v 4) -
        (lam * t ^ 2) *
        ((8 * lam * t ^ 2 * Polynomial.eval t P₁ / denom ^ 2) * v 1 +
          (2 * (1 - lam * t ^ 2) * Polynomial.eval t P₂ / denom ^ 2) * v 4) = 0 := by
      rw [hsys1, hsys2]
      ring
    have hsimp : (2 * Polynomial.eval t P₁ / denom) * v 1 = 0 := by
      rw [← hcomb]
      field_simp
      rw [hdenom_def]
      ring
    have hcoeff : 2 * Polynomial.eval t P₁ / denom ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hP₁_eval) hD_ne
    exact (mul_eq_zero.1 hsimp).resolve_left hcoeff
  have hv4 : v 4 = 0 := by
    rw [hv1, mul_zero, zero_add] at hsys1 hsys2
    have hcomb : (1 - 4 * lam * t ^ 2) *
        ((2 * (1 - lam * t ^ 2) * Polynomial.eval t P₂ / denom ^ 2) * v 4) -
        (4 * lam * t ^ 2) *
        ((2 * lam * t ^ 2 * Polynomial.eval t P₂ / denom ^ 2) * v 4) = 0 := by
      rw [hsys1, hsys2]
      ring
    have hsimp : (2 * Polynomial.eval t P₂ / denom) * v 4 = 0 := by
      rw [← hcomb]
      field_simp
      rw [hdenom_def]
      ring
    have hcoeff : 2 * Polynomial.eval t P₂ / denom ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hP₂_eval) hD_ne
    exact (mul_eq_zero.1 hsimp).resolve_left hcoeff
  have hv2 : v 2 = 0 := by
    rw [hv1, mul_zero, zero_add] at hv2_rel
    exact (mul_eq_zero.1 hv2_rel).resolve_left hm_ne
  have hv3 : v 3 = 0 := by
    rw [hv4, mul_zero, add_zero] at hv3_rel
    exact (mul_eq_zero.1 hv3_rel).resolve_left hm_ne
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4]

/-- **Oscillator or conformal coupling (`k₁ ≠ 0 ∨ λ ≠ 0`) maximal superintegrability.**
On `isotropicPhaseDomain lam`, `ham111MuOn` is maximally superintegrable with involutive triple
`(K_{xxλ}, K_{yyλ}, K_{zzλ})` and any pair of distinct off-diagonal quadratic integrals:
`(K_{xyλ}, K_{yzλ})`, `(K_{yzλ}, K_{zxλ})`, or `(K_{zxλ}, K_{xyλ})`. -/
theorem prop1_isMaximallySuperintegrable_of_ne (k₁ k₂ k₃ k₄ lam : ℝ)
    (hne : k₁ ≠ 0 ∨ lam ≠ 0) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
        kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
      (fun z (j : Fin 2) ↦ ![kxyLam k₁ k₂ k₃ k₄ lam z.1, kyzLam k₁ k₂ k₃ k₄ lam z.1] j) ∧
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
        kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
      (fun z (j : Fin 2) ↦ ![kyzLam k₁ k₂ k₃ k₄ lam z.1, kzxLam k₁ k₂ k₃ k₄ lam z.1] j) ∧
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
      (ham111MuOn k₁ k₂ k₃ k₄ lam)
      (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
        kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
      (fun z (j : Fin 2) ↦ ![kzxLam k₁ k₂ k₃ k₄ lam z.1, kxyLam k₁ k₂ k₃ k₄ lam z.1] j) := by
  have h1 : (fun (z : isotropicPhaseDomain lam) (j : Fin 2) ↦
      ![kxyLam k₁ k₂ k₃ k₄ lam z.1, kyzLam k₁ k₂ k₃ k₄ lam z.1] j) =
      fun z j ↦ ![offDiagQuad 0 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1,
        offDiagQuad 1 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1] j := by
    ext z j
    fin_cases j <;> simp [kxyLam_def, kyzLam_def]
  have h2 : (fun (z : isotropicPhaseDomain lam) (j : Fin 2) ↦
      ![kyzLam k₁ k₂ k₃ k₄ lam z.1, kzxLam k₁ k₂ k₃ k₄ lam z.1] j) =
      fun z j ↦ ![offDiagQuad 1 2 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1,
        offDiagQuad 2 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1] j := by
    ext z j
    fin_cases j <;> simp [kyzLam_def, kzxLam_def]
  have h3 : (fun (z : isotropicPhaseDomain lam) (j : Fin 2) ↦
      ![kzxLam k₁ k₂ k₃ k₄ lam z.1, kxyLam k₁ k₂ k₃ k₄ lam z.1] j) =
      fun z j ↦ ![offDiagQuad 2 0 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1,
        offDiagQuad 0 1 k₁ ![k₂, k₃, k₄] lam (ham111Mu k₁ k₂ k₃ k₄ lam) z.1] j := by
    ext z j
    fin_cases j <;> simp [kzxLam_def, kxyLam_def]
  rw [h1, h2, h3]
  exact ⟨isMaximallySuperintegrable_pair_of_ne k₁ k₂ k₃ k₄ lam hne (by decide) (by decide)
      (by decide),
    isMaximallySuperintegrable_pair_of_ne k₁ k₂ k₃ k₄ lam hne (by decide) (by decide) (by decide),
    isMaximallySuperintegrable_pair_of_ne k₁ k₂ k₃ k₄ lam hne (by decide) (by decide) (by decide)⟩

private lemma isMaximallySuperintegrable_pair_of_lin_ne (k₂ k₃ k₄ : ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha_ne : ![k₂, k₃, k₄] a ≠ 0) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain 0))
      (ham111MuOn 0 k₂ k₃ k₄ 0)
      (fun z (i : Fin 3) ↦ ![kxxLam 0 k₂ k₃ k₄ 0 z.1, kyyLam 0 k₂ k₃ k₄ 0 z.1,
        kzzLam 0 k₂ k₃ k₄ 0 z.1] i)
      (fun z (j : Fin 2) ↦ ![offDiagQuad a b 0 ![k₂, k₃, k₄] 0
          (ham111Mu 0 k₂ k₃ k₄ 0) z.1,
        offDiagQuad a c 0 ![k₂, k₃, k₄] 0
          (ham111Mu 0 k₂ k₃ k₄ 0) z.1] j) := by
  let lin : Fin 3 → ℝ := ![k₂, k₃, k₄]
  let G₀ : Phase3 → Fin 2 → ℝ := fun z j ↦
    ![offDiagQuad a b 0 lin 0 (ham111Mu 0 k₂ k₃ k₄ 0) z,
      offDiagQuad a c 0 lin 0 (ham111Mu 0 k₂ k₃ k₄ 0) z] j
  have hG₀_an : ContDiffOn ℝ ω G₀ (isotropicPhaseDomain 0) := by
    refine contDiffOn_pi.2 fun j ↦ ?_
    fin_cases j
    · exact contDiffOn_offDiagQuad a b 0 k₂ k₃ k₄ 0
    · exact contDiffOn_offDiagQuad a c 0 k₂ k₃ k₄ 0
  have hG₀_int : ∀ j : Fin 2,
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain 0)).IsFirstIntegral
        (ham111MuOn 0 k₂ k₃ k₄ 0) (fun z : isotropicPhaseDomain 0 ↦ G₀ z.1 j) := by
    intro j
    fin_cases j
    · exact isFirstIntegral_offDiagQuad a b 0 k₂ k₃ k₄ 0
    · exact isFirstIntegral_offDiagQuad a c 0 k₂ k₃ k₄ 0
  refine isMaximallySuperintegrable_of_exists_det_ne_zero 0 k₂ k₃ k₄ 0 hG₀_an hG₀_int ?_
  let ea : E3 := e3 a
  let eb : E3 := e3 b
  let ec : E3 := e3 c
  let z₀ : Phase3 := (0, eb + ec)
  have hz₀ : z₀ ∈ isotropicPhaseDomain 0 := by simp [z₀]
  let w : Fin 5 → Phase3 := ![(ea, 0), (eb, 0), (ec, 0), (0, eb), (0, ec)]
  refine ⟨z₀, hz₀, w, fun v hvF hvG ↦ ?_⟩
  have hp_a : (eb + ec) a = 0 := by simp [eb, ec, hab, hac]
  have hp_b : (eb + ec) b = 1 := by simp [eb, ec, hbc]
  have hp_c : (eb + ec) c = 1 := by simp [eb, ec, hbc.symm]
  have hv0 : v 0 = 0 := by
    have ha_eq := hvF a
    simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at ha_eq
    rw [fderiv_diagQuad_apply a 0 k₂ k₃ k₄ 0 hz₀ ea 0,
      fderiv_diagQuad_apply a 0 k₂ k₃ k₄ 0 hz₀ eb 0,
      fderiv_diagQuad_apply a 0 k₂ k₃ k₄ 0 hz₀ ec 0,
      fderiv_diagQuad_apply a 0 k₂ k₃ k₄ 0 hz₀ 0 eb,
      fderiv_diagQuad_apply a 0 k₂ k₃ k₄ 0 hz₀ 0 ec] at ha_eq
    simp [z₀, hp_a, ea, eb, ec, hab, hac] at ha_eq
    exact ha_eq.resolve_left ha_ne
  have hv1 : v 1 = 0 := by
    have hab_eq := hvG 0
    have hG0_eq : (fun y ↦ G₀ y 0) =
        offDiagQuad a b 0 ![k₂, k₃, k₄] 0 (ham111Mu 0 k₂ k₃ k₄ 0) := rfl
    rw [hG0_eq] at hab_eq
    simp only [Fin.sum_univ_five, hv0, mul_zero, zero_add, w, Matrix.cons_val_one,
      Matrix.cons_val] at hab_eq
    rw [fderiv_offDiagQuad_apply a b 0 k₂ k₃ k₄ 0 hz₀ eb 0,
      fderiv_offDiagQuad_apply a b 0 k₂ k₃ k₄ 0 hz₀ ec 0,
      fderiv_offDiagQuad_apply a b 0 k₂ k₃ k₄ 0 hz₀ 0 eb,
      fderiv_offDiagQuad_apply a b 0 k₂ k₃ k₄ 0 hz₀ 0 ec] at hab_eq
    simp [z₀, hp_a, eb, ec, hab, hbc, hac] at hab_eq
    exact hab_eq.resolve_left ha_ne
  have hv2 : v 2 = 0 := by
    have hac_eq := hvG 1
    have hG1_eq : (fun y ↦ G₀ y 1) =
        offDiagQuad a c 0 ![k₂, k₃, k₄] 0 (ham111Mu 0 k₂ k₃ k₄ 0) := rfl
    rw [hG1_eq] at hac_eq
    simp only [Fin.sum_univ_five, hv0, hv1, mul_zero, zero_add, w, Matrix.cons_val] at hac_eq
    rw [fderiv_offDiagQuad_apply a c 0 k₂ k₃ k₄ 0 hz₀ ec 0,
      fderiv_offDiagQuad_apply a c 0 k₂ k₃ k₄ 0 hz₀ 0 eb,
      fderiv_offDiagQuad_apply a c 0 k₂ k₃ k₄ 0 hz₀ 0 ec] at hac_eq
    simp [z₀, hp_a, eb, ec, hab, hbc, hac] at hac_eq
    exact hac_eq.resolve_left ha_ne
  have hv3 : v 3 = 0 := by
    have hb_eq := hvF b
    simp only [Fin.sum_univ_five, hv0, hv1, hv2, mul_zero, zero_add, w,
      Matrix.cons_val] at hb_eq
    rw [fderiv_diagQuad_apply b 0 k₂ k₃ k₄ 0 hz₀ 0 eb,
      fderiv_diagQuad_apply b 0 k₂ k₃ k₄ 0 hz₀ 0 ec] at hb_eq
    simp [z₀, hp_b, eb, ec, hbc, hbc.symm] at hb_eq
    linarith
  have hv4 : v 4 = 0 := by
    have hc_eq := hvF c
    simp only [Fin.sum_univ_five, hv0, hv1, hv2, hv3, mul_zero, zero_add, w,
      Matrix.cons_val] at hc_eq
    rw [fderiv_diagQuad_apply c 0 k₂ k₃ k₄ 0 hz₀ 0 ec] at hc_eq
    simp [z₀, hp_c, ec] at hc_eq
    linarith
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4]

/-- **General nondegenerate coupling maximal superintegrability.**
Whenever at least one of `(k₁, k₂, k₃, k₄, lam)` is nonzero, there exist two distinct off-diagonal
quadratic integrals `(K_{a₁b₁λ}, K_{a₂b₂λ})` such that `ham111MuOn` is maximally superintegrable
with involutive triple `(K_{xxλ}, K_{yyλ}, K_{zzλ})` and additional integrals
`(K_{a₁b₁λ}, K_{a₂b₂λ})`. -/
theorem prop1_isMaximallySuperintegrable (k₁ k₂ k₃ k₄ lam : ℝ)
    (hne : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 ∨ k₄ ≠ 0 ∨ lam ≠ 0) :
    ∃ a₁ b₁ a₂ b₂ : Fin 3, a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (b₂, a₂) ∧
      Dynamics.IsMaximallySuperintegrable
        (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain lam))
        (ham111MuOn k₁ k₂ k₃ k₄ lam)
        (fun z (i : Fin 3) ↦ ![kxxLam k₁ k₂ k₃ k₄ lam z.1, kyyLam k₁ k₂ k₃ k₄ lam z.1,
          kzzLam k₁ k₂ k₃ k₄ lam z.1] i)
        (fun z (j : Fin 2) ↦ ![offDiagQuad a₁ b₁ k₁ ![k₂, k₃, k₄] lam
            (ham111Mu k₁ k₂ k₃ k₄ lam) z.1,
          offDiagQuad a₂ b₂ k₁ ![k₂, k₃, k₄] lam
            (ham111Mu k₁ k₂ k₃ k₄ lam) z.1] j) := by
  by_cases h1 : k₁ ≠ 0 ∨ lam ≠ 0
  · exact ⟨0, 1, 1, 2, by decide, by decide, by decide, by decide,
      isMaximallySuperintegrable_pair_of_ne k₁ k₂ k₃ k₄ lam h1 (by decide) (by decide)
        (by decide)⟩
  · push Not at h1
    rcases h1 with ⟨rfl, rfl⟩
    rcases hne with h | h2 | h3 | h4 | h
    · exact absurd rfl h
    · exact ⟨0, 1, 0, 2, by decide, by decide, by decide, by decide,
        isMaximallySuperintegrable_pair_of_lin_ne k₂ k₃ k₄ (by decide) (by decide) (by decide) h2⟩
    · exact ⟨1, 2, 1, 0, by decide, by decide, by decide, by decide,
        isMaximallySuperintegrable_pair_of_lin_ne k₂ k₃ k₄ (by decide) (by decide) (by decide) h3⟩
    · exact ⟨2, 0, 2, 1, by decide, by decide, by decide, by decide,
        isMaximallySuperintegrable_pair_of_lin_ne k₂ k₃ k₄ (by decide) (by decide) (by decide) h4⟩
    · exact absurd rfl h

/-! ### Free-particle rank bound and non-superintegrability boundary -/

/-- **Free-particle rank bound (`k₁ = k₂ = k₃ = k₄ = λ = 0`).**
When all potential and conformal parameters vanish, every family of five quadratic integrals from
`[K_{ab}]` depends only on the three momenta `p ∈ ℝ³` and therefore has differential rank at most
`3 < 5` at every phase-space point. -/
theorem mfderivRank_free_le (a₁ b₁ a₂ b₂ : Fin 3) (z : isotropicPhaseDomain 0) :
    TauCeti.mfderivRank 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
      (Dynamics.joinIntegrals
        (fun y (i : Fin 3) ↦ ![kxxLam 0 0 0 0 0 y.1, kyyLam 0 0 0 0 0 y.1,
          kzzLam 0 0 0 0 0 y.1] i)
        (fun y (j : Fin 2) ↦ ![offDiagQuad a₁ b₁ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1,
          offDiagQuad a₂ b₂ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1] j)) z ≤ 3 := by
  let K : isotropicPhaseDomain 0 → Fin 3 ⊕ Fin 2 → ℝ := Dynamics.joinIntegrals
    (fun y (i : Fin 3) ↦ ![kxxLam 0 0 0 0 0 y.1, kyyLam 0 0 0 0 0 y.1,
      kzzLam 0 0 0 0 0 y.1] i)
    (fun y (j : Fin 2) ↦ ![offDiagQuad a₁ b₁ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1,
      offDiagQuad a₂ b₂ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1] j)
  let h : E3 → (Fin 3 ⊕ Fin 2 → ℝ) := fun p ↦ Sum.elim
    (fun i : Fin 3 ↦ p i ^ 2)
    (fun j : Fin 2 ↦ if j = 0 then p a₁ * p b₁ else p a₂ * p b₂)
  let π : isotropicPhaseDomain 0 → E3 := fun y ↦ y.1.2
  have hK_eq : K = h ∘ π := by
    have h0 : ∀ k : Fin 3, (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) k = 0 := fun k ↦ by fin_cases k <;> rfl
    ext y (i | j)
    · fin_cases i <;>
        simp [K, h, π, kxxLam_def, kyyLam_def, kzzLam_def, diagQuad_def]
    · fin_cases j <;>
        simp [K, h, π, offDiagQuad_def, h0]
  have hh_cd : ContDiff ℝ ω h := by
    refine contDiff_pi.2 fun s ↦ ?_
    rcases s with i | j
    · simpa [h] using (contDiff_coord i).pow 2
    · fin_cases j
      · simpa [h] using (contDiff_coord a₁).mul (contDiff_coord b₁)
      · simpa [h] using (contDiff_coord a₂).mul (contDiff_coord b₂)
  have hh_diff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) h (π z) :=
    ((hh_cd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contMDiff (π z)).mdifferentiableAt (by simp)
  have hπ_diff : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, E3) π z :=
    ((ContinuousLinearMap.snd ℝ E3 E3).hasMFDerivAt.mdifferentiableAt).comp z
      ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))
  change TauCeti.mfderivRank 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) K z ≤ 3
  rw [TauCeti.mfderivRank_def, hK_eq, mfderiv_comp z hh_diff hπ_diff]
  have hle : LinearMap.range ((mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) h (π z)).comp
      (mfderiv 𝓘(ℝ, Phase3) 𝓘(ℝ, E3) π z)).toLinearMap ≤
      LinearMap.range (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) h (π z)).toLinearMap :=
    LinearMap.range_comp_le_range _ _
  calc Module.finrank ℝ (LinearMap.range _)
      ≤ Module.finrank ℝ
          (LinearMap.range (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ) h (π z)).toLinearMap) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) (π z)) :=
        LinearMap.finrank_range_le _
    _ = 3 := by simp

/-- **Free-particle non-superintegrability (`k₁ = k₂ = k₃ = k₄ = λ = 0`).**
When `k₁ = k₂ = k₃ = k₄ = lam = 0`, no choice of two off-diagonal quadratic integrals yields a
maximally superintegrable system on `isotropicPhaseDomain 0` (the regular locus of the five
integrals is empty). -/
theorem not_isMaximallySuperintegrable_free (a₁ b₁ a₂ b₂ : Fin 3) :
    ¬ Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (isotropicPhaseDomain 0))
      (ham111MuOn 0 0 0 0 0)
      (fun z (i : Fin 3) ↦ ![kxxLam 0 0 0 0 0 z.1, kyyLam 0 0 0 0 0 z.1,
        kzzLam 0 0 0 0 0 z.1] i)
      (fun z (j : Fin 2) ↦ ![offDiagQuad a₁ b₁ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) z.1,
        offDiagQuad a₂ b₂ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) z.1] j) := by
  intro hmax
  have hne_dom : Nonempty (isotropicPhaseDomain 0) := ⟨⟨0, zero_mem_isotropicPhaseDomain 0⟩⟩
  obtain ⟨z, hz⟩ := hmax.dense_setOf_isRegularPoint.nonempty
  rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hz
  have h5 : 5 ≤ TauCeti.mfderivRank 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
      (Dynamics.joinIntegrals
        (fun y (i : Fin 3) ↦ ![kxxLam 0 0 0 0 0 y.1, kyyLam 0 0 0 0 0 y.1,
          kzzLam 0 0 0 0 0 y.1] i)
        (fun y (j : Fin 2) ↦ ![offDiagQuad a₁ b₁ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1,
          offDiagQuad a₂ b₂ 0 ![0, 0, 0] 0 (ham111Mu 0 0 0 0 0) y.1] j)) z := by
    rw [TauCeti.mfderivRank_def, LinearMap.range_eq_top.2 hz, finrank_top]
    simp
  have h3 := mfderivRank_free_le a₁ b₁ a₂ b₂ z
  exact absurd (h5.trans h3) (by norm_num)

end

end Papers.arxiv_2109_04937
