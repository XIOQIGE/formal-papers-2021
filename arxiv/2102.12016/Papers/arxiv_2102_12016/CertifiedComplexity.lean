module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.CertifiedCountingLemmas

/-!
# Certified RSDFO Well-Aligned Iteration Bound and RSDFO-GN Complexity

Combines the certified counting lemmas in `CertifiedCountingLemmas` into the well-aligned
iteration bound (``) for arbitrary certified trajectories
`IsCertifiedRSDFOTrajectory P f cert x₀ traj` under one-way soundness `cert k → IsQFullyLinear`,
and specializes directly to Section 3.2 `RSDFO-GN` (`IsRSDFOGNTrajectory`) of Cartis and Roberts
(`arXiv:2102.12016`).

## Main declarations

- `cert_card_alignedSet_le`: `#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)` for certified trajectories.
- `rsdfogn_card_alignedSet_le`: Section 3.2 `RSDFO-GN` specialization (global `fderiv` Lipschitz).
- `rsdfogn_card_alignedSet_le_local`: local convex-domain `RSDFO-GN` specialization.
- `rsdfogn_card_alignedSet_le_of_norm_le_one`: `RSDFO-GN` specialization when `‖Q_k‖ ≤ Qmax ≤ 1`.
- `exists_rsdfogn_card_alignedSet_witness`: non-vacuity witness on `ℝ²` (`p = 1 < n = 2`).
-/

open scoped Matrix.Norms.L2Operator
namespace Papers.arxiv_2102_12016

/-! ### Certified Well-Aligned Iteration Bound (``) -/
section CertifiedBound
private lemma card_le_add2 {α : Type*} {s t₁ t₂ : Finset α} (h : ∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂) :
    (s.card : ℝ) ≤ (t₁.card : ℝ) + (t₂.card : ℝ) := by
  classical
  exact_mod_cast (Finset.card_le_card fun x hx ↦ Finset.mem_union.mpr (h x hx)).trans
    (Finset.card_union_le t₁ t₂)

private lemma cert_small_sdiff_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj)
    {Δ : ℝ} {K : ℕ} {t : Finset ℕ} (ht : certVerySuccSet P f cert traj K ⊆ t)
    (h0 : ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certLinearSet cert K) \
      certVerySuccSet P f cert traj K).card = 0) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ t).card ≤
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certVerySuccSet P f cert traj K).card +
        1 := by
  classical
  have hem := Finset.card_eq_zero.mp h0
  have hsub1 : (alignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ t ⊆
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certNonLinearSet cert K) \
        certVerySuccSet P f cert traj K := fun k hk ↦ by
    have hk' := Finset.mem_sdiff.mp hk
    have hnv : k ∉ certVerySuccSet P f cert traj K := fun h ↦ hk'.2 (ht h)
    have hkK := ((mem_alignedSet_iff P f traj K k).mp (Finset.mem_inter.mp hk'.1).1).1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hk'.1,
      (mem_certNonLinearSet_iff cert K k).mpr ⟨hkK, fun hc ↦ ?_⟩⟩, hnv⟩
    exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨hk'.1, (mem_certLinearSet_iff cert K k).mpr ⟨hkK, hc⟩⟩, hnv⟩) (by rw [hem]; simp)
  have hsub2 : alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certLinearSet cert K ⊆
      alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certVerySuccSet P f cert traj K :=
    fun k hk ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1, by
      by_contra hnv; exact absurd (Finset.mem_sdiff.mpr ⟨hk, hnv⟩) (by rw [hem]; simp)⟩
  exact (Finset.card_le_card hsub1).trans
    ((cert_card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le hP htraj Δ K).trans
      (Nat.add_le_add_right (Finset.card_le_card hsub2) 1))

public section
/-- **Certified well-aligned iteration bound (``)**: assuming only
soundness `∀ k ≤ K, cert k → IsQFullyLinear ...`, under `β_F ≤ c₂` and `(γ_min ^ 2)⁻¹ < γ_inc`,
if `ε ≤ ‖∇ f(x_k)‖` for `k ≤ K`, then `#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)`. -/
theorem cert_card_alignedSet_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad) {cert : ℕ → Prop} {traj : ℕ → RSDFOState n p}
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (hβ : P.βF ≤ c2Const P)
    (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hsound : ∀ k ≤ K, cert k →
      IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K).card : ℝ) ≤
      psiConst P (f x₀) flow ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
  classical
  have hC3 := C3Const_lt_half hP hγ; have h1C4 : 0 < 1 + C4Const P := by linarith [C4Const_pos hP]
  let Δm := deltaMin P ε; let Δ'' := P.γinc⁻¹ * P.γmin * Δm; let Δ' := P.γmax⁻¹ * (P.γincBar * Δm)
  have hΔm := deltaMin_pos hP hε
  let A := alignedSet P f traj K; let U := unalignedSet P f traj K
  let Lm := largeDeltaSet traj Δm K; let Sm := smallDeltaSet traj Δm K
  let S := certSuccSet P f cert traj K; let VS := certVerySuccSet P f cert traj K
  have hL6m := cert_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero hP htraj hβ
    (deltaMin_le_deltaStar hP hε.le) hsound hgrad
  have hL6' := cert_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero hP htraj hβ
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (deltaMin_le_γmax_mul_inv_γincBar_mul_deltaStar hP hε.le) hP.γincBar_pos.le)
      (inv_pos.mpr hP.γmax_pos).le).trans_eq
      (by field_simp [hP.γmax_pos.ne', hP.γincBar_pos.ne'])) hsound hgrad
  have hADC : ((A ∩ Sm).card : ℝ) ≤ (1 / (1 - 2 * C3Const P)) * (2 * C3Const P *
      (((U ∩ Sm) \ VS).card : ℝ) + 2 * phiConst P (f x₀) flow Δ'' ε + 1) := by
    have hsp : ((A ∩ Sm).card : ℝ) ≤ 2 * ((A ∩ Sm ∩ VS).card : ℝ) + 1 := by
      have h1 := (Finset.card_inter_add_card_sdiff (A ∩ Sm) VS).symm
      have h2 : ((A ∩ Sm) \ VS).card ≤ (A ∩ Sm ∩ VS).card + 1 :=
        cert_small_sdiff_le hP htraj Finset.Subset.rfl hL6m
      exact_mod_cast (by omega : (A ∩ Sm).card ≤ 2 * (A ∩ Sm ∩ VS).card + 1)
    have hVS : ((A ∩ Sm ∩ VS).card : ℝ) ≤ ((smallDeltaSet traj Δ'' K ∩ VS).card : ℝ) +
        ((A ∩ largeDeltaSet traj Δ'' K ∩ S).card : ℝ) := card_le_add2 fun k hk ↦ by
      simp only [A, Sm, VS, S, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
        mem_certVerySuccSet_iff, mem_largeDeltaSet_iff, mem_certSuccSet_iff] at hk ⊢
      rcases hk with ⟨⟨⟨hkK, ha⟩, _⟩, ⟨_, hnc, hβs, hρ₂⟩⟩
      exact (lt_or_ge (traj k).Δ Δ'').elim (fun h ↦ Or.inl ⟨⟨hkK, h⟩, ⟨hkK, hnc, hβs, hρ₂⟩⟩)
        (fun h ↦ Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, h⟩⟩, ⟨hkK, hnc, hβs, Or.inl hρ₂⟩⟩)
    have hdm := (mul_le_of_le_one_left hΔm.le hP.γmin_lt_one.le).trans
      (deltaMin_le_inv_γincBar_mul_Δ₀ P ε)
    have hL8 := cert_card_smallDelta_inter_verySucc_le hP htraj (mul_pos hP.γmin_pos hΔm)
      (le_min (hdm.trans (mul_le_of_le_one_left hP.Δ₀_pos.le
          ((inv_le_one₀ hP.γincBar_pos).mpr hP.one_lt_γincBar.le)))
        (hdm.trans ((mul_le_mul_of_nonneg_right ((inv_le_inv₀ hP.γincBar_pos hP.γinc_pos).mpr
          hP.γinc_le_γincBar) hP.Δ₀_pos.le).trans
          (mul_le_mul_of_nonneg_left hP.Δ₀_le_Δmax (inv_pos.mpr hP.γinc_pos).le)))) K
    rw [show P.γinc⁻¹ * (P.γmin * Δm) = Δ'' by ring, inv_mul_cancel_left₀ hP.γmin_pos.ne'] at hL8
    have hDC : ((Sm \ VS).card : ℝ) ≤ ((A ∩ Sm).card : ℝ) + (((U ∩ Sm) \ VS).card : ℝ) :=
      card_le_add2 fun k hk ↦ by
        simp only [Sm, VS, A, U, Finset.mem_sdiff, Finset.mem_inter, mem_smallDeltaSet_iff,
          mem_alignedSet_iff, mem_unalignedSet_iff] at hk ⊢
        exact (em (IsWellAligned P.αQ f (traj k).Q (traj k).x)).elim
          (fun ha ↦ Or.inl ⟨⟨hk.1.1, ha⟩, hk.1⟩) (fun ha ↦ Or.inr ⟨⟨⟨hk.1.1, ha⟩, hk.1⟩, hk.2⟩)
    have hL5 := cert_card_aligned_inter_largeDelta_inter_succ_le hP hf htraj
      (mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hΔm) hε hsound hgrad
    have := C3Const_pos hP; rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hAD : ((A ∩ Lm).card : ℝ) ≤ (C1Const P + 2) * phiConst P (f x₀) flow Δm ε +
      C1Const P * ((U ∩ Lm ∩ S).card : ℝ) + C2Const P (P.γincBar * Δm) +
      ((A ∩ Sm).card : ℝ) + 1 := by
    have hL5 := cert_card_aligned_inter_largeDelta_inter_succ_le hP hf htraj hΔm hε hsound hgrad
    have hsp1 : ((A ∩ Lm).card : ℝ) = ((A ∩ Lm ∩ S).card : ℝ) + (((A ∩ Lm) \ S).card : ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff (A ∩ Lm) S).symm
    have hsp2 : (((A ∩ Lm) \ S).card : ℝ) ≤ ((largeDeltaSet traj Δ' K \ S).card : ℝ) +
        (((A ∩ smallDeltaSet traj Δ' K) \ S).card : ℝ) := card_le_add2 fun k hk ↦ by
      simp only [A, Lm, S, Finset.mem_inter, Finset.mem_sdiff, mem_alignedSet_iff,
        mem_largeDeltaSet_iff, mem_smallDeltaSet_iff] at hk ⊢
      exact (le_or_gt Δ' (traj k).Δ).elim
        (fun h ↦ Or.inl ⟨⟨hk.1.1.1, h⟩, hk.2⟩) (fun h ↦ Or.inr ⟨⟨hk.1.1, hk.1.1.1, h⟩, hk.2⟩)
    have hL7 := cert_card_largeDelta_sdiff_succ_le hP htraj (mul_pos hP.γincBar_pos hΔm)
      ((mul_le_mul_of_nonneg_left (deltaMin_le_inv_γincBar_mul_Δ₀ P ε) hP.γincBar_pos.le).trans_eq
        (mul_inv_cancel_left₀ hP.γincBar_pos.ne' P.Δ₀)) K
    rw [inv_mul_cancel_left₀ hP.γincBar_pos.ne'] at hL7
    have hDS : ((Lm ∩ S).card : ℝ) ≤ ((A ∩ Lm ∩ S).card : ℝ) + ((U ∩ Lm ∩ S).card : ℝ) :=
      card_le_add2 fun k hk ↦ by
        simp only [Lm, S, A, U, Finset.mem_inter, mem_largeDeltaSet_iff, mem_alignedSet_iff,
          mem_unalignedSet_iff] at hk ⊢
        exact (em (IsWellAligned P.αQ f (traj k).Q (traj k).x)).elim
          (fun ha ↦ Or.inl ⟨⟨⟨hk.1.1, ha⟩, hk.1⟩, hk.2⟩)
          (fun ha ↦ Or.inr ⟨⟨⟨hk.1.1, ha⟩, hk.1⟩, hk.2⟩)
    have hsm1 : (((A ∩ smallDeltaSet traj Δ' K) \ S).card : ℝ) ≤
        ((A ∩ smallDeltaSet traj Δ' K ∩ VS).card : ℝ) + 1 := by
      exact_mod_cast cert_small_sdiff_le hP htraj
        (certVerySuccSet_subset_certSuccSet P f cert traj K) hL6'
    have hsm2 : ((A ∩ smallDeltaSet traj Δ' K ∩ VS).card : ℝ) ≤
        ((A ∩ Sm).card : ℝ) + ((A ∩ Lm ∩ S).card : ℝ) := card_le_add2 fun k hk ↦ by
      simp only [A, Sm, Lm, VS, S, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
        mem_largeDeltaSet_iff] at hk ⊢
      exact (lt_or_ge (traj k).Δ Δm).elim (fun h ↦ Or.inl ⟨hk.1.1, hk.1.1.1, h⟩)
        (fun h ↦ Or.inr ⟨⟨hk.1.1, hk.1.1.1, h⟩, certVerySuccSet_subset_certSuccSet _ _ _ _ _ hk.2⟩)
    have := C1Const_nonneg hP; nlinarith
  have hA : (A.card : ℝ) ≤ ((A ∩ Lm).card : ℝ) + ((A ∩ Sm).card : ℝ) := card_le_add2 fun k hk ↦ by
    simp only [A, Lm, Sm, Finset.mem_inter, mem_alignedSet_iff, mem_largeDeltaSet_iff,
      mem_smallDeltaSet_iff] at hk ⊢
    exact (le_or_gt Δm (traj k).Δ).elim
      (fun h ↦ Or.inl ⟨hk, hk.1, h⟩) (fun h ↦ Or.inr ⟨hk, hk.1, h⟩)
  have hAC : ((U ∩ Lm ∩ S).card : ℝ) + (((U ∩ Sm) \ VS).card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) - (A.card : ℝ) := by
    have hle : (U ∩ Lm ∩ S).card + ((U ∩ Sm) \ VS).card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        Finset.disjoint_left.mp (disjoint_largeDeltaSet_smallDeltaSet traj Δm K)
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2)]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_left)
        (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_left))
    have hpart : A.card + U.card = K + 1 := card_alignedSet_add_unalignedSet P f traj K
    have hleK : A.card ≤ K + 1 := by omega
    rw [← Nat.cast_sub hleK]; exact_mod_cast (by omega :
      (U ∩ Lm ∩ S).card + ((U ∩ Sm) \ VS).card ≤ (K + 1) - A.card)
  have h2ADC : 2 * ((A ∩ Sm).card : ℝ) ≤ (4 * C3Const P / (1 - 2 * C3Const P)) *
      (((U ∩ Sm) \ VS).card : ℝ) + 4 * phiConst P (f x₀) flow Δ'' ε / (1 - 2 * C3Const P) +
      2 / (1 - 2 * C3Const P) := (mul_le_mul_of_nonneg_left hADC zero_le_two).trans_eq (by ring)
  have hpsi : (1 + C4Const P) * psiConst P (f x₀) flow ε =
      (C1Const P + 2) * phiConst P (f x₀) flow Δm ε +
        4 * phiConst P (f x₀) flow Δ'' ε / (1 - 2 * C3Const P) +
        C2Const P (P.γincBar * Δm) + 2 / (1 - 2 * C3Const P) + 1 := by
    rw [psiConst_def, ← mul_assoc, mul_one_div_cancel h1C4.ne', one_mul]
  have hcomb : (A.card : ℝ) * (1 + C4Const P) ≤
      (1 + C4Const P) * psiConst P (f x₀) flow ε + C4Const P * ((K + 1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right (C1Const_le_C4Const P) (Nat.cast_nonneg (U ∩ Lm ∩ S).card)
    have := mul_le_mul_of_nonneg_right (four_mul_C3Const_div_le_C4Const P)
      (Nat.cast_nonneg ((U ∩ Sm) \ VS).card)
    have := C4Const_nonneg hP; nlinarith
  exact ((le_div_iff₀ h1C4).mpr hcomb).trans_eq (by field_simp [h1C4.ne'])
end
end CertifiedBound

/-! ### Section 3.2 `RSDFO-GN` Specialization and Non-Vacuity Witness -/
section RSDFOGNSpecialization
private lemma gn_to_fl {n m p : ℕ} {P : RSDFOParams}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {st : RSDFOGNState n p}
    {κef κeg : ℝ} (hΔ : 0 ≤ st.Δ) (hef : κef ≤ P.κef) (heg : κeg ≤ P.κeg)
    (hfl : IsQFullyLinear (lsObjective r) st.Q st.x st.Δ κef κeg
      (gnInterpModel r st.Q st.x st.sHatNodes)) :
    IsQFullyLinear (lsObjective r) (st.toRSDFOState r).Q (st.toRSDFOState r).x
      (st.toRSDFOState r).Δ P.κef P.κeg (st.toRSDFOState r).mHat := by
  rw [RSDFOGNState.toRSDFOState_Q, RSDFOGNState.toRSDFOState_x, RSDFOGNState.toRSDFOState_Δ,
    RSDFOGNState.toRSDFOState_mHat, RSDFOGNState.model_def, RSDFOGNState.jacobian_def,
    ← gnInterpModel_def]
  exact fun s hs ↦ ⟨(hfl s hs).1.trans (mul_le_mul_of_nonneg_right hef (sq_nonneg _)),
    (hfl s hs).2.trans (mul_le_mul_of_nonneg_right heg hΔ)⟩

public section
/-- **RSDFO-GN well-aligned iteration bound (global `fderiv` Lipschitz form)**: under
`IsSmoothResidual`, global `LJ`-Lipschitz `fderiv ℝ r`, uniform bounds on `extendedLevelSet`, and
`gnKappaEf ≤ P.κef`, `gnKappaEg ≤ P.κeg`, `#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)`. -/
theorem rsdfogn_card_alignedSet_le {n m p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {Λ LJ Qmax rMax JMax : ℝ} (hs : IsSmoothResidual r x₀ P.Δmax LJ)
    (hJ_lip : LipschitzWith (Real.toNNReal LJ) (fderiv ℝ r)) (hQmax : 0 < Qmax)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEf p Λ LJ Qmax rMax P.Δmax ≤ P.κef)
    (hκeg : gnKappaEg p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    {traj : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hQ : ∀ k ≤ K, ‖(traj k).Q‖ ≤ Qmax)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient (lsObjective r) (traj k).x‖) :
    ((alignedSet P (lsObjective r) (fun k ↦ (traj k).toRSDFOState r) K).card : ℝ) ≤
      psiConst P (lsObjective r x₀) 0 ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  refine cert_card_alignedSet_le hP hf htraj.to_isCertifiedRSDFOTrajectory hβ hγ hε
    (fun k hk hpoised ↦ ?_) hgrad
  have hsub := closedBall_subset_extendedLevelSet (htraj.f_le_init hP k) (le_refl P.Δmax)
  exact gn_to_fl (htraj.delta_pos hP k).le hκef hκeg
    (lem_ls_interp_fully_linear (htraj.delta_pos hP k) (htraj.delta_le_deltaMax hP k) (hQ k hk)
      hQmax ((norm_nonneg _).trans (hJ_bdd x₀ (self_mem_extendedLevelSet _ _ hP.Δmax_pos.le)))
      hs.2.2.2.1 hs.2.2.1 hJ_lip (fun z hz ↦ hr_bdd z (hsub hz))
      (fun z hz ↦ hJ_bdd z (hsub hz)) hpoised).1

/-- **RSDFO-GN well-aligned iteration bound (local convex-domain form)**: under `IsSmoothResidual`
and `LJ`-Lipschitzness/bounds on convex `Ω ⊇ B(x_k, max 1 Qmax * Δ_k)` (`k ≤ K`), with
`gnKappaEfLocal ≤ P.κef`, `gnKappaEgLocal ≤ P.κeg`, `#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)`. -/
theorem rsdfogn_card_alignedSet_le_local {n m p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {Λ LJ₀ LJ Qmax rMax JMax : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (hs : IsSmoothResidual r x₀ P.Δmax LJ₀) (hQmax : 0 ≤ Qmax) (hLJ : 0 ≤ LJ)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ω)
    (hr_bdd : ∀ z ∈ Ω, ‖r z‖ ≤ rMax) (hJ_bdd : ∀ z ∈ Ω, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEfLocal p Λ LJ Qmax rMax ≤ P.κef)
    (hκeg : gnKappaEgLocal p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    {traj : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hball : ∀ k ≤ K, Metric.closedBall (traj k).x (max 1 Qmax * (traj k).Δ) ⊆ Ω)
    (hQ : ∀ k ≤ K, ‖(traj k).Q‖ ≤ Qmax)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient (lsObjective r) (traj k).x‖) :
    ((alignedSet P (lsObjective r) (fun k ↦ (traj k).toRSDFOState r) K).card : ℝ) ≤
      psiConst P (lsObjective r x₀) 0 ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  have hx0 : (traj 0).x ∈ Ω := hball 0 (Nat.zero_le K) (Metric.mem_closedBall_self
    (mul_nonneg (zero_le_one.trans (le_max_left 1 Qmax)) (htraj.delta_pos hP 0).le))
  refine cert_card_alignedSet_le hP hf htraj.to_isCertifiedRSDFOTrajectory hβ hγ hε
    (fun k hk hpoised ↦ gn_to_fl (htraj.delta_pos hP k).le hκef hκeg
      (lem_ls_interp_fully_linear_local hΩ (hball k hk) (htraj.delta_pos hP k)
        (htraj.delta_le_deltaMax hP k) (hQ k hk) hQmax ((norm_nonneg _).trans (hr_bdd _ hx0))
        ((norm_nonneg _).trans (hJ_bdd _ hx0)) hLJ (fun z _ ↦ hs.2.2.1.differentiable one_ne_zero z)
        hJ_lip hr_bdd hJ_bdd hpoised).1) hgrad

/-- **RSDFO-GN well-aligned iteration bound when `‖Q_k‖ ≤ Qmax ≤ 1`**: under `IsSmoothResidual`
alone (no global `fderiv` Lipschitz assumption), `B(x_k, Δ_k) ⊆ extendedLevelSet` is convex. -/
theorem rsdfogn_card_alignedSet_le_of_norm_le_one {n m p : ℕ} {P : RSDFOParams}
    (hP : P.IsAdmissible) {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Λ LJ Qmax rMax JMax : ℝ}
    (hs : IsSmoothResidual r x₀ P.Δmax LJ) (hQmax₀ : 0 ≤ Qmax) (hQmax₁ : Qmax ≤ 1)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEfLocal p Λ LJ Qmax rMax ≤ P.κef)
    (hκeg : gnKappaEgLocal p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    {traj : ℕ → RSDFOGNState n p} (htraj : IsRSDFOGNTrajectory P r Λ x₀ traj)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hQ : ∀ k ≤ K, ‖(traj k).Q‖ ≤ Qmax)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient (lsObjective r) (traj k).x‖) :
    ((alignedSet P (lsObjective r) (fun k ↦ (traj k).toRSDFOState r) K).card : ℝ) ≤
      psiConst P (lsObjective r x₀) 0 ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  have hx0 := self_mem_extendedLevelSet (lsObjective r) x₀ hP.Δmax_pos.le
  refine cert_card_alignedSet_le hP hf htraj.to_isCertifiedRSDFOTrajectory hβ hγ hε
    (fun k hk hpoised ↦ ?_) hgrad
  have hsub := closedBall_subset_extendedLevelSet (htraj.f_le_init hP k)
    (htraj.delta_le_deltaMax hP k)
  exact gn_to_fl (htraj.delta_pos hP k).le hκef hκeg
    (lem_ls_interp_fully_linear_local (convex_closedBall _ _)
      (by rw [max_eq_left hQmax₁, one_mul]) (htraj.delta_pos hP k)
      (htraj.delta_le_deltaMax hP k) (hQ k hk) hQmax₀ ((norm_nonneg _).trans (hr_bdd _ hx0))
      ((norm_nonneg _).trans (hJ_bdd _ hx0)) hs.2.2.2.1
      (fun z _ ↦ hs.2.2.1.differentiable one_ne_zero z) (hs.2.2.2.2.mono hsub)
      (fun z hz ↦ hr_bdd z (hsub hz)) (fun z hz ↦ hJ_bdd z (hsub hz)) hpoised).1

/-- Non-vacuity witness on `ℝ²` (`p = 1 < n = 2`, `r = id`, `x₀ = (0, 2)`, `ε = 1`): all
hypotheses of `rsdfogn_card_alignedSet_le` and `cert_card_alignedSet_le` hold for every `K`. -/
theorem exists_rsdfogn_card_alignedSet_witness :
    ∃ (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (traj : ℕ → RSDFOGNState 2 1) (ε : ℝ),
      P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧ 0 < ε ∧
        IsSmoothResidual r x₀ P.Δmax 0 ∧ LipschitzWith (Real.toNNReal 0) (fderiv ℝ r) ∧
        (∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ 4 ∧ ‖fderiv ℝ r z‖ ≤ 1) ∧
        gnKappaEf 1 2 0 1 4 P.Δmax ≤ P.κef ∧ gnKappaEg 1 2 0 1 4 1 P.Δmax ≤ P.κeg ∧
        IsRSDFOGNTrajectory P r 2 x₀ traj ∧
        (∀ k : ℕ, ‖(traj k).Q‖ ≤ 1 ∧ ε ≤ ‖gradient (lsObjective r) (traj k).x‖) := by
  let P : RSDFOParams := ⟨1, 2, 1 / 2, 32, 64, 1, 1, 1 / 2, 1 / 4, 1 / 2, 1 / 4, 1 / 2, 1, 1, 1,
    1 / 2, 1 / 2⟩
  have hP : P.IsAdmissible := by rw [RSDFOParams.isAdmissible_iff]; norm_num [P]
  have hβ : P.βF ≤ c2Const P := le_trans (by
    have : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
    norm_num [P]; linarith) (sqrt_two_sub_one_le_c2Const hP)
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 2)
  have hx₀ : ‖x₀‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀])
  let Q0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hQ0 : ‖Q0‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Q0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  let Δs : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hΔp : ∀ k, 0 < Δs k := fun k ↦ by dsimp [Δs]; positivity
  let traj : ℕ → RSDFOGNState 2 1 := fun k ↦
    ⟨x₀, Δs k, false, Q0, fun _ ↦ WithLp.toLp 2 (fun _ ↦ Δs k), 0⟩
  have hpoised : ∀ k, IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ 2 := fun k ↦ by
    let nd := (traj k).sHatNodes; have hΔk := hΔp k
    have hd : IsUnit (subspaceStepMatrix nd).det := by
      rw [Matrix.det_fin_one, subspaceStepMatrix_apply]
      exact isUnit_iff_ne_zero.mpr (by simpa [nd, traj] using hΔk.ne')
    refine ⟨fun t ↦ ?_, (Matrix.isUnit_iff_isUnit_det _).mpr hd, fun s hs ↦ ?_⟩
    · rw [Subsingleton.elim t 0]
      have hn : ‖nd 0‖ = Δs k := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [nd, traj, Real.sqrt_sq hΔk.le]
      exact (norm_toEuclideanLin_le Q0 (nd 0)).trans (by rw [hn]; nlinarith [hQ0])
    · have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (subspaceStepMatrix nd) hd) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, subspaceStepMatrix_apply] at h1
      have hinv : (subspaceStepMatrix nd)⁻¹ 0 0 = (Δs k)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [nd, traj] using h1)
      have hl1 : lagrangePolySucc nd 0 s = s 0 * (Δs k)⁻¹ := by
        rw [lagrangePolySucc_def, PiLp.inner_apply, Fin.sum_univ_one]
        change (subspaceStepMatrix nd)⁻¹ 0 0 * s 0 = _; rw [hinv, mul_comm]
      have hs0 : |s 0| ≤ Δs k := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le s 0).trans hs
      have habs : |s 0 * (Δs k)⁻¹| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hΔk)]
        exact (mul_le_mul_of_nonneg_right hs0 (inv_pos.mpr hΔk).le).trans_eq
          (mul_inv_cancel₀ hΔk.ne')
      exact ⟨by rw [lagrangePolyZero_def, Fin.sum_univ_one, hl1, abs_le]; exact
          ⟨by linarith [(abs_le.mp habs).2], by linarith [(abs_le.mp habs).1]⟩,
        fun t ↦ by rw [Subsingleton.elim t 0, hl1]; exact habs.trans (by norm_num)⟩
  have hJ : ∀ k, (traj k).jacobian r = Q0 := fun k ↦
    (gnSubspaceJacobian_eq_of_interp r Q0 x₀ (traj k).sHatNodes (hpoised k).2.isUnit
      fun _ ↦ by simp [r, traj]).symm
  have htraj : IsRSDFOGNTrajectory P r 2 x₀ traj := ⟨rfl, rfl, rfl, fun k ↦ by
    have hg0 : ((traj k).model r).gradHat = 0 := by
      rw [RSDFOGNState.model_def, hJ k, gnReducedModel_gradHat]; ext i; fin_cases i
      simp [r, traj, Q0, x₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hcr : IsCriticalityCondition P ((traj k).model r) (traj k).Δ
        (IsPoisedInBall (traj k).Q (traj k).sHatNodes (traj k).Δ 2) := by
      rw [isCriticalityCondition_iff, hg0, norm_zero]
      exact ⟨by norm_num [P], Or.inl (by simpa [P] using hΔp k)⟩
    refine ⟨(hpoised k).2.isUnit, ?_, gnReducedModel_hessHat_isSymm r _ _, ?_,
      ⟨by simpa [traj] using (hΔp k).le, by simp [traj, hg0]⟩, fun h ↦ absurd h Bool.false_ne_true,
      fun _ ↦ rfl, fun _ ↦ ⟨rfl, by dsimp [traj, Δs, P]; rw [pow_succ'],
        ⟨fun h ↦ absurd h Bool.false_ne_true, fun hnp ↦ absurd (hpoised k) hnp⟩⟩,
      fun h ↦ absurd hcr h, fun h ↦ absurd hcr h⟩
    · rw [RSDFOGNState.toRSDFOState_mHat, RSDFOGNState.model_def, gnReducedModel_eval_eq,
        lsObjective_def]; simp [traj]
    · rw [RSDFOGNState.toRSDFOState_mHat, RSDFOGNState.model_def, hJ k]
      exact (norm_gnReducedModel_hessHat_le r x₀ Q0).trans
        ((pow_le_pow_left₀ (norm_nonneg Q0) hQ0 2).trans (by norm_num [P]))⟩
  have hfd : fderiv ℝ r = fun _ ↦ ContinuousLinearMap.id ℝ _ := by ext x v; simp [r]
  have hJl : LipschitzWith (Real.toNNReal 0) (fderiv ℝ r) := by
    rw [hfd]; exact LipschitzWith.const' _
  have hsub : extendedLevelSet (lsObjective r) x₀ P.Δmax ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := fun z hz ↦ by
    rcases (mem_extendedLevelSet_iff _ _ _ _).mp hz with ⟨y, hy, hzy⟩
    rw [lsObjective_def, lsObjective_def] at hy; dsimp [r] at hy; rw [hx₀] at hy
    have hy2 : ‖y‖ ≤ 2 := by nlinarith [norm_nonneg y]
    simpa [Metric.mem_closedBall, dist_zero_right, P] using
      (norm_le_norm_sub_add z y).trans (by linarith)
  have hgid : gradient (lsObjective r) x₀ = x₀ := by
    simpa [r, Matrix.toEuclideanLin] using
      gradient_lsObjective (hasFDerivAt_id x₀) 1 (by ext v i; simp [Matrix.toEuclideanLin])
  have hbdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ 4 ∧ ‖fderiv ℝ r z‖ ≤ 1 :=
    fun z hz ↦ ⟨by simpa [r, Metric.mem_closedBall, dist_zero_right] using hsub hz,
      by rw [hfd]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp⟩
  exact ⟨P, r, x₀, traj, 1, hP, hβ, by rw [RSDFOParams.γmin_def]; norm_num [P], zero_lt_one,
    ⟨by norm_num [P], Metric.isBounded_closedBall.subset hsub,
      contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_const, fun x ↦ hasFDerivAt_id x⟩,
      le_rfl, hJl.lipschitzOnWith⟩, hJl, hbdd, by rw [gnKappaEf_def]; norm_num [P],
    by rw [gnKappaEg_def]; norm_num [P], htraj, fun k ↦
      ⟨hQ0, by rw [show (traj k).x = x₀ from rfl, hgid, hx₀]; norm_num⟩⟩
end
end RSDFOGNSpecialization

end Papers.arxiv_2102_12016
