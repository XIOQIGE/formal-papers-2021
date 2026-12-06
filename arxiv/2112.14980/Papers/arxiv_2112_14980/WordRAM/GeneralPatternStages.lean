module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Multi-Stage Pair-Copy Enumeration Specification

This module proves the pure algebraic reconstruction, uniqueness, and completeness of the
`d`-stage heavy-flat pair enumeration for a fixed full-dimensional rational pattern `Q` in
dimension `d ≥ 2` (`main.tex:294–296`).

## Main definitions

* `scaledCopyOfFrame`: scaled copy determined by an integer anchor `p₀` and transformed scale `δ`.
* `isHeavyPt`: whether point index `p` belongs to a heavy `k`-flat.
* `decodedPairCopy`, `allStagesDecoded`: pure specification of emitted scaled copies across
  stages `k = 1, …, d`.

## Main results

* `mem_scaledCopiesIn_iff_frame`: algebraic characterization of scaled copies in `P` via
  `PatternFrame.transform`.
* `scaledCopyOfFrame_injective`: anchor and positive scale are uniquely recovered.
* `mem_decodedPairCopy_iff`: exact membership characterization for a single Stage-`k` pair.
* `allStagesDecoded_nodup_and_eq`: `allStagesDecoded` has no duplicates and its `toFinset` equals
  `scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset)`.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Pure Pair-Copy Reconstruction, Uniqueness, and Completeness Across Stages `1..d` -/

/-- Exact scaled copy determined by integer anchor `p₀ ∈ ℤ ^ d` and transformed scale `δ > 0`. -/
@[expose] noncomputable def scaledCopyOfFrame {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (p₀ : Fin d → ℤ) (δ : ℤ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let lam : ℝ := ((δ : ℝ) * (S.frame.denomQ : ℝ)) / (S.frame.scaleDenom : ℝ)
  let t : EuclideanSpace ℝ (Fin d) :=
    embedInt p₀ - ((δ : ℝ) / (S.frame.scaleDenom : ℝ)) • embedInt S.frame.q₀
  (embedRatSet Q).image (fun q ↦ lam • q + t)

theorem scaledCopyOfFrame_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (p₀ : Fin d → ℤ) (δ : ℤ) :
    scaledCopyOfFrame S p₀ δ =
      let lam : ℝ := ((δ : ℝ) * (S.frame.denomQ : ℝ)) / (S.frame.scaleDenom : ℝ)
      let t : EuclideanSpace ℝ (Fin d) :=
        embedInt p₀ - ((δ : ℝ) / (S.frame.scaleDenom : ℝ)) • embedInt S.frame.q₀
      (embedRatSet Q).image (fun q ↦ lam • q + t) := rfl

/-- Algebraic characterization of a scaled copy of `embedRatSet Q` inside `embedIntSet P.toFinset`
in terms of `S.frame.transform`. -/
theorem mem_scaledCopiesIn_iff_frame {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (hd : 1 ≤ d) (S : PatternSetup d Q) (P : List (Fin d → ℤ))
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    C ∈ scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) ↔
      ∃ (p₀ : ℕ) (hp₀ : p₀ < P.length) (δ : ℤ), 0 < δ ∧
        C = scaledCopyOfFrame S (P[p₀]'hp₀) δ ∧
        (∀ v : Fin d, ∃ pv : ℕ, ∃ hpv : pv < P.length,
          ∀ j : Fin d, S.frame.transform (P[pv]'hpv) j =
            if j = v then S.frame.transform (P[p₀]'hp₀) j + δ
            else S.frame.transform (P[p₀]'hp₀) j) ∧
        (∀ x ∈ S.extras, ∃ px : ℕ, ∃ hpx : px < P.length,
          ∀ j : Fin d,
            (S.frame.scaleDenom : ℤ) *
              (S.frame.transform (P[px]'hpx) j - S.frame.transform (P[p₀]'hp₀) j) =
              δ * S.frame.offsetZ x.1 j) := by
  let F := S.frame
  have hD_pos : (0 : ℝ) < (F.denomQ : ℝ) := Nat.cast_pos.mpr F.denomQ_pos
  have hΔ_pos : (0 : ℝ) < (F.scaleDenom : ℝ) := Nat.cast_pos.mpr F.scaleDenom_pos
  have hA_detR : (F.mat.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have hmap : (F.mat.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) F.mat.det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) F.mat).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr F.mat_det_ne_zero
  have hA_unitR : IsUnit (F.mat.map (Int.castRingHom ℝ)) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hA_detR)
  have hpt_equiv : ∀ (p₀ p q : Fin d → ℤ) (δ : ℤ),
      (∀ j : Fin d, (F.scaleDenom : ℤ) * (F.transform p j - F.transform p₀ j) =
        δ * F.offsetZ q j) ↔
      embedInt p = ((δ : ℝ) / (F.scaleDenom : ℝ)) • (embedInt q - embedInt F.q₀) +
        embedInt p₀ := by
    intro p₀ p q δ
    have hlin : ∀ v : Fin d → ℤ,
        (F.mat.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (v i : ℝ)) =
          fun j ↦ ((F.mat.mulVec v j : ℤ) : ℝ) := fun v ↦ by
      funext j; simp [Matrix.mulVec, dotProduct]
    constructor
    · intro hZ
      have hR : (F.mat.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (p i : ℝ) - (p₀ i : ℝ)) =
          (F.mat.map (Int.castRingHom ℝ)).mulVec
            (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ))) := by
        have h1 : (fun i ↦ (p i : ℝ) - (p₀ i : ℝ)) = fun i ↦ ((p i - p₀ i : ℤ) : ℝ) := by
          funext i; simp
        have h2 : (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ))) =
            ((δ : ℝ) / (F.scaleDenom : ℝ)) • (fun i ↦ ((q i - F.q₀ i : ℤ) : ℝ)) := by
          funext i; simp
        rw [h1, h2, Matrix.mulVec_smul, hlin, hlin]
        funext j
        have hj : ((F.scaleDenom : ℤ) : ℝ) * (((F.transform p j - F.transform p₀ j : ℤ) : ℝ)) =
            (δ : ℝ) * (F.offsetZ q j : ℝ) := by exact_mod_cast hZ j
        have hdiff : F.mat.mulVec (fun i ↦ p i - p₀ i) j = F.transform p j - F.transform p₀ j := by
          simp only [PatternFrame.transform_apply, Matrix.mulVec, dotProduct, mul_sub,
            Finset.sum_sub_distrib]
        rw [hdiff]
        simp only [Pi.smul_apply, smul_eq_mul]
        change ((F.transform p j - F.transform p₀ j : ℤ) : ℝ) =
          ((δ : ℝ) / (F.scaleDenom : ℝ)) * (F.offsetZ q j : ℝ)
        rw [div_mul_eq_mul_div, eq_div_iff hΔ_pos.ne']
        simpa [mul_comm] using hj
      have hinj := Matrix.mulVec_injective_of_isUnit hA_unitR hR
      ext i
      have hi := congrFun hinj i
      simp only [embedInt_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      linarith
    · intro hE j
      have hcoord : ∀ i : Fin d, (p i : ℝ) - (p₀ i : ℝ) =
          ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ)) := by
        intro i
        have hi := congrFun (congrArg WithLp.ofLp hE) i
        simp only [embedInt_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
        linarith
      have hR : ((F.mat.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (p i : ℝ) - (p₀ i : ℝ))) j =
          ((F.mat.map (Int.castRingHom ℝ)).mulVec
            (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ)))) j := by
        rw [funext hcoord]
      have h1 : (fun i ↦ (p i : ℝ) - (p₀ i : ℝ)) = fun i ↦ ((p i - p₀ i : ℤ) : ℝ) := by
        funext i; simp
      have h2 : (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ))) =
          ((δ : ℝ) / (F.scaleDenom : ℝ)) • (fun i ↦ ((q i - F.q₀ i : ℤ) : ℝ)) := by
        funext i; simp
      rw [h1, h2, Matrix.mulVec_smul, hlin, hlin] at hR
      dsimp only [Pi.smul_apply, smul_eq_mul] at hR
      have hdiff : F.mat.mulVec (fun i ↦ p i - p₀ i) j = F.transform p j - F.transform p₀ j := by
        simp only [PatternFrame.transform_apply, Matrix.mulVec, dotProduct, mul_sub,
          Finset.sum_sub_distrib]
      rw [hdiff] at hR
      have hmul : (F.scaleDenom : ℝ) * ((F.transform p j - F.transform p₀ j : ℤ) : ℝ) =
          (δ : ℝ) * (F.offsetZ q j : ℝ) := by
        change ((F.transform p j - F.transform p₀ j : ℤ) : ℝ) =
          ((δ : ℝ) / (F.scaleDenom : ℝ)) * (F.offsetZ q j : ℝ) at hR
        rw [hR]; field_simp [hΔ_pos.ne']
      exact_mod_cast hmul
  have hcopy_image : ∀ (p₀ : Fin d → ℤ) (δ : ℤ),
      scaledCopyOfFrame S p₀ δ =
        (embedIntSet F.pointsZ).image (fun q ↦
          ((δ : ℝ) / (F.scaleDenom : ℝ)) • (q - embedInt F.q₀) + embedInt p₀) := by
    intro p₀ δ
    unfold scaledCopyOfFrame
    dsimp only
    rw [F.pointsZ_spec, Finset.image_image]
    refine Finset.image_congr (fun q _ ↦ ?_)
    simp only [Function.comp_def]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    dsimp only [F]
    field_simp [hD_pos.ne', hΔ_pos.ne']
    ring
  constructor
  · intro hC
    rw [mem_scaledCopiesIn_iff] at hC
    rcases hC with ⟨hCsub, lam, t, hlam, hCeq⟩
    let lam' : ℝ := lam / (F.denomQ : ℝ)
    have hlam'_pos : 0 < lam' := div_pos hlam hD_pos
    have hCeqZ : C = (embedIntSet F.pointsZ).image (fun q ↦ lam' • q + t) := by
      rw [hCeq, F.pointsZ_spec, Finset.image_image]
      refine Finset.image_congr (fun q _ ↦ ?_)
      simp only [Function.comp_def, lam']
      rw [smul_smul, div_mul_cancel₀ _ hD_pos.ne']
    have hmem_of_q : ∀ q ∈ F.pointsZ, ∃ idx, ∃ hidx : idx < P.length,
        embedInt (P[idx]'hidx) = lam' • embedInt q + t := by
      intro q hq
      have hx : lam' • embedInt q + t ∈ C := by
        rw [hCeqZ]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
      have hxP := hCsub hx
      rcases Finset.mem_image.mp hxP with ⟨p, hp, hpeq⟩
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hp) with ⟨idx, hidx, rfl⟩
      exact ⟨idx, hidx, hpeq⟩
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hmem_of_q F.q₀ F.q₀_mem
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := hmem_of_q (F.qVert ⟨0, by omega⟩) (F.qVert_mem ⟨0, by omega⟩)
    let δ : ℤ := F.transform (P[p₁]'hp₁) ⟨0, by omega⟩ - F.transform (P[p₀]'hp₀) ⟨0, by omega⟩
    have hδ_real : (δ : ℝ) = lam' * (F.scaleDenom : ℝ) := by
      have hdiff_i : ∀ i : Fin d, ((P[p₁]'hp₁) i : ℝ) - ((P[p₀]'hp₀) i : ℝ) =
          lam' * ((F.qVert ⟨0, by omega⟩ i : ℝ) - (F.q₀ i : ℝ)) := by
        intro i
        have h1 := congrFun (congrArg WithLp.ofLp hp₁_eq) i
        have h0 := congrFun (congrArg WithLp.ofLp hp₀_eq) i
        simp only [embedInt_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at h1 h0
        linarith
      have hbasis := congrFun (F.mat_mulVec_basis ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [↓reduceIte] at hbasis
      have hsum : (δ : ℝ) = ∑ i : Fin d, (F.mat ⟨0, by omega⟩ i : ℝ) *
          (((P[p₁]'hp₁) i : ℝ) - ((P[p₀]'hp₀) i : ℝ)) := by
        simp only [δ, PatternFrame.transform_apply, Matrix.mulVec, dotProduct]
        push_cast
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hsum]
      simp_rw [hdiff_i]
      have hfact : (∑ i : Fin d, (F.mat ⟨0, by omega⟩ i : ℝ) *
            (lam' * ((F.qVert ⟨0, by omega⟩ i : ℝ) - (F.q₀ i : ℝ)))) =
          lam' * ∑ i : Fin d, (F.mat ⟨0, by omega⟩ i : ℝ) *
            ((F.qVert ⟨0, by omega⟩ i : ℝ) - (F.q₀ i : ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hfact]
      have hbasR : (∑ i : Fin d, (F.mat ⟨0, by omega⟩ i : ℝ) *
          ((F.qVert ⟨0, by omega⟩ i : ℝ) - (F.q₀ i : ℝ))) = (F.scaleDenom : ℝ) := by
        have : ((F.mat.mulVec (fun i ↦ F.qVert ⟨0, by omega⟩ i - F.q₀ i) ⟨0, by omega⟩ : ℤ) : ℝ) =
            (F.scaleDenom : ℝ) := by exact_mod_cast hbasis
        simpa [Matrix.mulVec, dotProduct] using this
      rw [hbasR]
    have hδ_pos : 0 < δ := by
      have : (0 : ℝ) < (δ : ℝ) := by rw [hδ_real]; positivity
      exact_mod_cast this
    have hlam'_eq : lam' = (δ : ℝ) / (F.scaleDenom : ℝ) := by
      rw [hδ_real, mul_div_cancel_right₀ _ hΔ_pos.ne']
    have ht_eq : t = embedInt (P[p₀]'hp₀) - lam' • embedInt F.q₀ := by
      rw [hp₀_eq]; abel
    have hC_eq_frame : C = scaledCopyOfFrame S (P[p₀]'hp₀) δ := by
      rw [hcopy_image, hCeqZ]
      refine Finset.image_congr (fun q _ ↦ ?_)
      rw [ht_eq, hlam'_eq, smul_sub]
      abel
    refine ⟨p₀, hp₀, δ, hδ_pos, hC_eq_frame, ?_, ?_⟩
    · intro v
      obtain ⟨pv, hpv, hpv_eq⟩ := hmem_of_q (F.qVert v) (F.qVert_mem v)
      refine ⟨pv, hpv, fun j ↦ ?_⟩
      have hpt := (hpt_equiv (P[p₀]'hp₀) (P[pv]'hpv) (F.qVert v) δ).mpr (by
        rw [hpv_eq, ht_eq, hlam'_eq, smul_sub]; abel) j
      have hoff : F.offsetZ (F.qVert v) j = if j = v then (F.scaleDenom : ℤ) else 0 :=
        congrFun (F.mat_mulVec_basis v) j
      rw [hoff] at hpt
      have hΔz : (F.scaleDenom : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr F.scaleDenom_pos.ne'
      split_ifs at hpt with hjv
      · subst hjv; simp only [↓reduceIte]
        have : (F.scaleDenom : ℤ) * (F.transform (P[pv]'hpv) j -
            (F.transform (P[p₀]'hp₀) j + δ)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hΔz
        · dsimp only [F] at h0 ⊢; linarith
      · simp only [hjv, ↓reduceIte]
        simp only [mul_zero] at hpt
        rcases mul_eq_zero.mp hpt with h0 | h0
        · exact absurd h0 hΔz
        · dsimp only [F] at h0 ⊢; linarith
    · intro x hx
      obtain ⟨px, hpx, hpx_eq⟩ := hmem_of_q x.1 (S.extras_mem x hx)
      exact ⟨px, hpx, (hpt_equiv (P[p₀]'hp₀) (P[px]'hpx) x.1 δ).mpr (by
        rw [hpx_eq, ht_eq, hlam'_eq, smul_sub]; abel)⟩
  · rintro ⟨p₀, hp₀, δ, hδ_pos, rfl, hverts, hextras⟩
    rw [mem_scaledCopiesIn_iff]
    refine ⟨?_, ((δ : ℝ) * (F.denomQ : ℝ)) / (F.scaleDenom : ℝ),
      embedInt (P[p₀]'hp₀) - ((δ : ℝ) / (F.scaleDenom : ℝ)) • embedInt F.q₀,
      by have : (0 : ℝ) < (δ : ℝ) := Int.cast_pos.mpr hδ_pos; positivity, rfl⟩
    rw [hcopy_image]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    rcases S.pointsZ_cover q hq with rfl | ⟨v, rfl⟩ | hmem_e
    · simp only [F, sub_self, smul_zero, zero_add]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hp₀))
    · obtain ⟨pv, hpv, hpv_eq⟩ := hverts v
      have hE := (hpt_equiv (P[p₀]'hp₀) (P[pv]'hpv) (F.qVert v) δ).mp (fun j ↦ by
        have hoff : F.offsetZ (F.qVert v) j = if j = v then (F.scaleDenom : ℤ) else 0 :=
          congrFun (F.mat_mulVec_basis v) j
        dsimp only [F] at hoff ⊢
        rw [hpv_eq j, hoff]
        split_ifs <;> ring)
      rw [← hE]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hpv))
    · rcases List.mem_map.mp hmem_e with ⟨x, hx, rfl⟩
      obtain ⟨px, hpx, hpx_eq⟩ := hextras x hx
      have hE := (hpt_equiv (P[p₀]'hp₀) (P[px]'hpx) x.1 δ).mp hpx_eq
      rw [← hE]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hpx))

/-- Positive scale and origin point are uniquely determined by `scaledCopyOfFrame`. -/
theorem scaledCopyOfFrame_injective {d : ℕ} (hd : 1 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {p₁ p₂ : Fin d → ℤ} {δ₁ δ₂ : ℤ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (heq : scaledCopyOfFrame S p₁ δ₁ = scaledCopyOfFrame S p₂ δ₂) :
    p₁ = p₂ ∧ δ₁ = δ₂ := by
  have hcard : 2 ≤ (embedRatSet Q).card := by
    rw [card_embedRatSet, ← S.patCard_eq_card, PatternSetup.patCard_eq]
    omega
  have hD_pos : (0 : ℝ) < (S.frame.denomQ : ℝ) := Nat.cast_pos.mpr S.frame.denomQ_pos
  have hΔ_pos : (0 : ℝ) < (S.frame.scaleDenom : ℝ) := Nat.cast_pos.mpr S.frame.scaleDenom_pos
  have h1 : (0 : ℝ) < ((δ₁ : ℝ) * (S.frame.denomQ : ℝ)) / (S.frame.scaleDenom : ℝ) := by
    have : (0 : ℝ) < (δ₁ : ℝ) := Int.cast_pos.mpr hδ₁; positivity
  have h2 : (0 : ℝ) < ((δ₂ : ℝ) * (S.frame.denomQ : ℝ)) / (S.frame.scaleDenom : ℝ) := by
    have : (0 : ℝ) < (δ₂ : ℝ) := Int.cast_pos.mpr hδ₂; positivity
  obtain ⟨hlam, ht⟩ := IsScaledCopy.unique_scale_translate hcard h1 h2 heq
  have hδR : (δ₁ : ℝ) = (δ₂ : ℝ) := by
    have hD_ne : (S.frame.denomQ : ℝ) ≠ 0 := hD_pos.ne'
    have hΔ_ne : (S.frame.scaleDenom : ℝ) ≠ 0 := hΔ_pos.ne'
    have hmul : (δ₁ : ℝ) * (S.frame.denomQ : ℝ) = (δ₂ : ℝ) * (S.frame.denomQ : ℝ) := by
      rwa [div_eq_div_iff hΔ_ne hΔ_ne, mul_eq_mul_right_iff, or_iff_left hΔ_ne] at hlam
    exact mul_right_cancel₀ hD_ne hmul
  have hδ : δ₁ = δ₂ := Int.cast_injective hδR
  subst hδ
  have hp_emb : embedInt p₁ = embedInt p₂ := by
    exact sub_left_inj.mp ht
  exact ⟨embedInt_injective d hp_emb, rfl⟩

/-- Whether point index `p < P.length` belongs to a heavy `k`-flat. -/
@[expose] noncomputable def isHeavyPt {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k p : ℕ) : Bool := by
  classical
  exact decide (∃ i < P.length, ord i = p ∧ isHeavyFlat S P ord k i = true)

theorem isHeavyPt_eq_at_ord {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {k i : ℕ} (hi : i < P.length) :
    isHeavyPt S P ord k (ord i) = isHeavyFlat S P ord k i := by
  classical
  unfold isHeavyPt
  cases h : isHeavyFlat S P ord k i
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j hj hjeq hh
    have := hsort.2.1 j hj i hi hjeq
    subst this; rw [h] at hh; cases hh
  · simp only [decide_eq_true_eq]
    exact ⟨i, hi, rfl, h⟩

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Pure specification of the copy (if any) decoded from a single Stage-`k` pair `(u, wH)`. -/
@[expose] noncomputable def decodedPairCopy {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k u wH : ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact
    if hbd : u < P.length ∧ wH < P.length ∧ 1 ≤ k ∧ k ≤ d then
      let yU := S.frame.transform (P[u]'hbd.1)
      let yW := S.frame.transform (P[wH]'hbd.2.1)
      let δ := prefixSum k yW - prefixSum k yU
      let x0 : Fin d → ℤ := fun j ↦ if j.val < k then yU j else yW j
      if 0 < δ ∧ (∀ m, k + 1 ≤ m → m ≤ d → prefixSum m yU = prefixSum m yW) then
        if ∃ p₁, ∃ hp₁ : p₁ < P.length,
            (∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j =
              if j.val = 0 then x0 j + δ else x0 j) ∧
            (∀ m, k < m → m ≤ d → isHeavyPt S P ord m p₁ = false) then
          if h0 : ∃ p₀, ∃ hp₀ : p₀ < P.length, S.frame.transform (P[p₀]'hp₀) = x0 then
            if (∀ v : Fin d, ∃ pv, ∃ hpv : pv < P.length,
                ∀ j : Fin d, S.frame.transform (P[pv]'hpv) j =
                  if j = v then x0 j + δ else x0 j) ∧
              (∀ x ∈ S.extras, ∃ px, ∃ hpx : px < P.length,
                ∀ j : Fin d,
                  (S.frame.scaleDenom : ℤ) *
                    (S.frame.transform (P[px]'hpx) j - x0 j) =
                    δ * S.frame.offsetZ x.1 j) then
              [scaledCopyOfFrame S (P[h0.choose]'h0.choose_spec.1) δ]
            else []
          else []
        else []
      else []
    else []

theorem decodedPairCopy_eq_empty_or_singleton {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k u wH : ℕ) :
    decodedPairCopy S P ord k u wH = [] ∨
      ∃ C, decodedPairCopy S P ord k u wH = [C] := by
  classical
  dsimp only [decodedPairCopy]
  split_ifs with hbd _ _ h0
  · exact Or.inr ⟨scaledCopyOfFrame S (P[h0.choose]'h0.choose_spec.1) _, rfl⟩
  all_goals exact Or.inl rfl

/-- Full pure decoded enumeration across all stages `k = 1, …, d`. -/
@[expose] noncomputable def allStagesDecoded {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin d))) :=
  (List.range d).flatMap (fun k0 ↦
    let k := k0 + 1
    ((List.range P.length).flatMap (fun i ↦
      heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
        (flatEndOf S P ord k i))).flatMap (fun uw ↦
      decodedPairCopy S P ord k uw.1 uw.2))

theorem allStagesDecoded_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) :
    allStagesDecoded S P ord =
      (List.range d).flatMap (fun k0 ↦
        let k := k0 + 1
        ((List.range P.length).flatMap (fun i ↦
          heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
            (flatEndOf S P ord k i))).flatMap (fun uw ↦
          decodedPairCopy S P ord k uw.1 uw.2)) := rfl

theorem mem_decodedPairCopy_iff {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    {k u wH : ℕ} {C : Finset (EuclideanSpace ℝ (Fin d))} :
    C ∈ decodedPairCopy S P ord k u wH ↔
      ∃ (hu : u < P.length) (hw : wH < P.length),
        1 ≤ k ∧ k ≤ d ∧
        let yU := S.frame.transform (P[u]'hu)
        let yW := S.frame.transform (P[wH]'hw)
        let δ := prefixSum k yW - prefixSum k yU
        let x0 : Fin d → ℤ := fun j ↦ if j.val < k then yU j else yW j
        0 < δ ∧
        (∀ m, k + 1 ≤ m → m ≤ d → prefixSum m yU = prefixSum m yW) ∧
        (∃ p₁, ∃ hp₁ : p₁ < P.length,
          (∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j = if j.val = 0 then x0 j + δ else x0 j) ∧
          (∀ m, k < m → m ≤ d → isHeavyPt S P ord m p₁ = false)) ∧
        (∃ p₀, ∃ hp₀ : p₀ < P.length,
          S.frame.transform (P[p₀]'hp₀) = x0 ∧
          C = scaledCopyOfFrame S (P[p₀]'hp₀) δ) ∧
        (∀ v : Fin d, ∃ pv, ∃ hpv : pv < P.length,
          ∀ j : Fin d, S.frame.transform (P[pv]'hpv) j = if j = v then x0 j + δ else x0 j) ∧
        (∀ x ∈ S.extras, ∃ px, ∃ hpx : px < P.length,
          ∀ j : Fin d,
            (S.frame.scaleDenom : ℤ) * (S.frame.transform (P[px]'hpx) j - x0 j) =
              δ * S.frame.offsetZ x.1 j) := by
  classical
  unfold decodedPairCopy
  constructor
  · intro hmem
    dsimp only at hmem
    split_ifs at hmem with hbd hfl h1 h0 hv
    · rw [List.mem_singleton] at hmem
      refine ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2, hfl.1, hfl.2, ?_, ?_, hv.1, hv.2⟩
      · rcases h1 with ⟨p₁, hp₁, h1a, h1b⟩
        exact ⟨p₁, hp₁, h1a, h1b⟩
      · exact ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2, hmem⟩
    · simp at hmem
    · simp at hmem
    · simp at hmem
    · simp at hmem
    · simp at hmem
  · rintro ⟨hu, hw, hk1, hkd, hδ, hflat, ⟨p₁, hp₁, hp1_eq, hp1_max⟩,
      ⟨p₀, hp₀, hp0_eq, rfl⟩, hverts, hextras⟩
    dsimp only
    split_ifs with hbd' hfl' h1' h0' hv'
    · rw [List.mem_singleton]
      have hpt_eq : P[h0'.choose]'h0'.choose_spec.1 = P[p₀]'hp₀ :=
        S.frame.transform_injective (h0'.choose_spec.2.trans hp0_eq.symm)
      rw [hpt_eq]
    · exact absurd ⟨hverts, hextras⟩ hv'
    · exact absurd ⟨p₀, hp₀, hp0_eq⟩ h0'
    · exact absurd ⟨p₁, hp₁, hp1_eq, hp1_max⟩ h1'
    · exact absurd ⟨hδ, hflat⟩ hfl'
    · exact absurd ⟨hu, hw, hk1, hkd⟩ hbd'

/-- Helper for `Nodup` of `flatMap` over disjoint-output fibers. -/
private theorem nodup_flatMap_of_disjoint {α β : Type*} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hfn : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hfn a (by simp),
      ih hl.2 (fun b hb ↦ hfn b (by simp [hb]))
        (fun b hb c hc hne ↦ hdisj b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
    intro x hxa y hyt hxy; subst hxy
    rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hxb⟩
    exact hdisj a (by simp) b (by simp [hbt]) (fun h ↦ hl.1 (h ▸ hbt)) x hxa hxb

/-- Main pure-geometry theorem for `d ≥ 2`: `allStagesDecoded` has no duplicates and enumerates
exactly `scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset)`. -/
theorem allStagesDecoded_nodup_and_eq {d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} (hnd : P.Nodup)
    {ord : ℕ → ℕ} (hsort : IsPrefixSortedOrd S P ord) :
    (allStagesDecoded S P ord).Nodup ∧
    (allStagesDecoded S P ord).toFinset =
      scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
  -- Helper: recover unique `(k, i, j)` from a Stage-`k` pair emission `C`.
  have huniq_kij : ∀ k₁ k₂ i₁ i₂ j₁ j₂ C,
      1 ≤ k₁ → k₁ ≤ d → 1 ≤ k₂ → k₂ ≤ d →
      i₁ < P.length → i₂ < P.length →
      flatEndOf S P ord k₁ i₁ ≤ j₁ → j₁ < gEndOf S P ord k₁ i₁ →
      isHeavyRepOf S P ord k₁ j₁ = 1 →
      flatEndOf S P ord k₂ i₂ ≤ j₂ → j₂ < gEndOf S P ord k₂ i₂ →
      isHeavyRepOf S P ord k₂ j₂ = 1 →
      C ∈ decodedPairCopy S P ord k₁ (ord i₁) (ord j₁) →
      C ∈ decodedPairCopy S P ord k₂ (ord i₂) (ord j₂) →
      k₁ = k₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
    intro k₁ k₂ i₁ i₂ j₁ j₂ C hk1a hk1b hk2a hk2b hi1 hi2 hfe1 hge1 hr1 hfe2 hge2 hr2 hC1 hC2
    rw [mem_decodedPairCopy_iff] at hC1 hC2
    obtain ⟨hu1, hw1, _, _, hδ1, hfl1, ⟨p1a, hp1a, hp1a_eq, hp1a_max⟩,
      ⟨p0a, hp0a, hp0a_eq, hCa⟩, _, _⟩ := hC1
    obtain ⟨hu2, hw2, _, _, hδ2, hfl2, ⟨p1b, hp1b, hp1b_eq, hp1b_max⟩,
      ⟨p0b, hp0b, hp0b_eq, hCb⟩, _, _⟩ := hC2
    obtain ⟨hp0_eq, hδ_eq⟩ := scaledCopyOfFrame_injective (by omega) S hδ1 hδ2 (hCa.symm.trans hCb)
    have hhj1 : j₁ < P.length := (flatEnd_lt_gEnd_props hsort hk1a hk1b hi1 hfe1 hge1).1
    have hhj2 : j₂ < P.length := (flatEnd_lt_gEnd_props hsort hk2a hk2b hi2 hfe2 hge2).1
    -- `p1a = p1b` since both have the same transformed coords `x0 + δ • e_0`.
    have hp1_pt : P[p1a]'hp1a = P[p1b]'hp1b := by
      apply S.frame.transform_injective
      funext r
      rw [hp1a_eq r, hp1b_eq r]; dsimp only
      rw [← congrFun hp0a_eq r, ← congrFun hp0b_eq r, hp0_eq, hδ_eq]
    have hp1_eq : p1a = p1b := (List.Nodup.getElem_inj_iff hnd).mp hp1_pt
    subst hp1_eq
    -- `p1a` lies in the same `k₁`-flat as `ord j₁`, and same `k₂`-flat as `ord j₂`.
    have hp1_same_k : ∀ (k i j : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
        (hi : i < P.length) (hj : j < P.length)
        (hu : ord i < P.length) (hw : ord j < P.length)
        (hfl : ∀ m, k + 1 ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[ord i]'hu)) =
            prefixSum m (S.frame.transform (P[ord j]'hw)))
        (hp1_y : ∀ r : Fin d, S.frame.transform (P[p1a]'hp1a) r =
          if r.val = 0 then (if r.val < k then S.frame.transform (P[ord i]'hu) r else
            S.frame.transform (P[ord j]'hw) r) +
            (prefixSum k (S.frame.transform (P[ord j]'hw)) -
              prefixSum k (S.frame.transform (P[ord i]'hu)))
          else if r.val < k then S.frame.transform (P[ord i]'hu) r else
            S.frame.transform (P[ord j]'hw) r),
        ∃ pos1 < P.length, ord pos1 = p1a ∧
          (∀ c < d - k + 1,
            prefixSum (d - c) (S.frame.transform (P.getD (ord pos1) 0)) =
              prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))) := by
      intro k i j hk1 hkd hi hj hu hw hfl hp1_y
      obtain ⟨pos1, hpos1, hord_pos1⟩ := hsort.2.2.1 p1a hp1a
      refine ⟨pos1, hpos1, hord_pos1, fun c hc ↦ ?_⟩
      have hget1 : P.getD (ord pos1) 0 = P[p1a]'hp1a := by
        rw [hord_pos1, list_getD_eq_getElem _ _ hp1a]
      have hgetj : P.getD (ord j) 0 = P[ord j]'hw := list_getD_eq_getElem _ _ hw
      rw [hget1, hgetj]
      have hp1_iff := (nestedFlat_p1_query_iff (by omega) hk1
        (S.frame.transform (P[ord i]'hu)) (S.frame.transform (P[ord j]'hw))
        (S.frame.transform (P[p1a]'hp1a))).mp hp1_y
      -- Induct upward from `m = k` to `m = d`: `prefixSum m (y p1a) = prefixSum m (y wH)`.
      have hpm : ∀ m, k ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[p1a]'hp1a)) =
            prefixSum m (S.frame.transform (P[ord j]'hw)) := by
        intro m hmk hmd
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hmk' : k ≤ m
          · rw [prefixSum_succ (by omega), prefixSum_succ (by omega), ih hmk' (by omega)]
            have hm0 : (⟨m, by omega⟩ : Fin d).val ≠ 0 := by dsimp only; omega
            have hrest := hp1_iff.2 ⟨m, by omega⟩ hm0
            have hnot : ¬ m < k := by omega
            simp only [hnot, ↓reduceIte] at hrest
            rw [hrest]
          · have hmeq : m + 1 = k := by omega
            rw [hmeq]; exact hp1_iff.1
      exact hpm (d - c) (by omega) (by omega)
    obtain ⟨pos1, hpos1, hord_pos1, hsame1⟩ := hp1_same_k k₁ i₁ j₁ hk1a hk1b hi1 hhj1 hu1 hw1 hfl1
      hp1a_eq
    obtain ⟨pos1', hpos1', hord_pos1', hsame2⟩ :=
      hp1_same_k k₂ i₂ j₂ hk2a hk2b hi2 hhj2 hu2 hw2 hfl2
      hp1b_eq
    have hpos_eq : pos1 = pos1' :=
      hsort.2.1 pos1 hpos1 pos1' hpos1' (hord_pos1.trans hord_pos1'.symm)
    subst hpos_eq
    -- `isHeavyPt k₁ p1a = true` (since `j₁` is a heavy `k₁`-flat rep in same `k₁`-flat)
    have hhv1 : isHeavyPt S P ord k₁ p1a = true := by
      rw [← hord_pos1, isHeavyPt_eq_at_ord hsort hpos1]
      have hsb := flatRun_same_bounds hsort (by omega) hpos1 hhj1 hsame1
      rw [isHeavyFlat_eq, flatEndOf_eq, flatStartOf_eq, hsb.1, hsb.2]
      rw [isHeavyRepOf_eq] at hr1
      split_ifs at hr1 with h
      exact h.2
    have hhv2 : isHeavyPt S P ord k₂ p1a = true := by
      rw [← hord_pos1, isHeavyPt_eq_at_ord hsort hpos1]
      have hsb := flatRun_same_bounds hsort (by omega) hpos1 hhj2 hsame2
      rw [isHeavyFlat_eq, flatEndOf_eq, flatStartOf_eq, hsb.1, hsb.2]
      rw [isHeavyRepOf_eq] at hr2
      split_ifs at hr2 with h
      exact h.2
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hp1a_max k₂ hlt hk2b; rw [hhv2] at this; cases this
      · have := hp1b_max k₁ hgt hk1b; rw [hhv1] at this; cases this
    subst hk_eq
    -- `j₁ = j₂` since both are the unique `flatStart` of `pos1`'s `k₁`-flat!
    have hj_eq : j₁ = j₂ := by
      have hst1 : flatStartOf S P ord k₁ j₁ = j₁ := by
        rw [isHeavyRepOf_eq] at hr1; split_ifs at hr1 with h; exact h.1
      have hst2 : flatStartOf S P ord k₁ j₂ = j₂ := by
        rw [isHeavyRepOf_eq] at hr2; split_ifs at hr2 with h; exact h.1
      have hb1 := (flatRun_same_bounds hsort (by omega) hpos1 hhj1 hsame1).1
      have hb2 := (flatRun_same_bounds hsort (by omega) hpos1 hhj2 hsame2).1
      change flatStartOf S P ord k₁ pos1 = flatStartOf S P ord k₁ j₁ at hb1
      change flatStartOf S P ord k₁ pos1 = flatStartOf S P ord k₁ j₂ at hb2
      omega
    -- `i₁ = i₂`: when `k₁ = d`, `u = p₀`; when `k₁ < d`, `u = p₀ + δ • e_{k₁}`!
    have hi_eq : i₁ = i₂ := by
      have hu_pt : P[ord i₁]'hu1 = P[ord i₂]'hu2 := by
        apply S.frame.transform_injective
        funext r
        by_cases hkd_lt : k₁ < d
        · have hu1_s := nestedFlat_u_eq_shift hkd_lt (S.frame.transform (P[ord i₁]'hu1))
            (S.frame.transform (P[ord j₁]'hw1)) hfl1 r
          have hu2_s := nestedFlat_u_eq_shift hkd_lt (S.frame.transform (P[ord i₂]'hu2))
            (S.frame.transform (P[ord j₂]'hw2)) hfl2 r
          rw [hu1_s, hu2_s]; dsimp only
          rw [← congrFun hp0a_eq r, ← congrFun hp0b_eq r, hp0_eq, hδ_eq]
        · have hkd_eq : k₁ = d := by omega
          have hr_lt : r.val < k₁ := by rw [hkd_eq]; exact r.isLt
          have h1 := congrFun hp0a_eq r
          have h2 := congrFun hp0b_eq r
          simp only [hr_lt, ↓reduceIte] at h1 h2
          rw [← h1, ← h2, hp0_eq]
      have hord_eq := (List.Nodup.getElem_inj_iff hnd).mp hu_pt
      exact hsort.2.1 i₁ hi1 i₂ hi2 hord_eq
    exact ⟨rfl, hi_eq, hj_eq⟩
  -- Helper: membership of `(u, w)` in `heavyPairsFromRow` recovers exact `j`.
  have hmem_row : ∀ k i (uw : ℕ × ℕ), i < P.length →
      (uw ∈ heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
        (flatEndOf S P ord k i) ↔
      ∃ j, flatEndOf S P ord k i ≤ j ∧ j < gEndOf S P ord k i ∧
        isHeavyRepOf S P ord k j = 1 ∧ uw = (ord i, ord j)) := by
    intro k i uw _
    simp only [heavyPairsFromRow_eq_map, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨⟨t, ht, rfl⟩, hr⟩, rfl⟩
      exact ⟨flatEndOf S P ord k i + t, by omega, by omega, hr, rfl⟩
    · rintro ⟨j, h1, h2, hr, rfl⟩
      exact ⟨j, ⟨⟨j - flatEndOf S P ord k i, by omega, by omega⟩, hr⟩, rfl⟩
  constructor
  · -- Part 1: `Nodup`
    unfold allStagesDecoded
    apply nodup_flatMap_of_disjoint
    · exact List.nodup_range
    · intro k0 hk0
      rw [List.mem_range] at hk0
      let k := k0 + 1
      -- First show the pair list for stage `k` is `Nodup`.
      have hpairs_nd : ((List.range P.length).flatMap (fun i ↦
          heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
            (flatEndOf S P ord k i))).Nodup := by
        apply nodup_flatMap_of_disjoint
        · exact List.nodup_range
        · intro i hi
          rw [List.mem_range] at hi
          have hge_le_n : gEndOf S P ord k i ≤ P.length := by
            rw [gEndOf_eq]; dsimp only; split_ifs
            · omega
            · exact (flatEndFn_spec _ P.length (P.length - i) i hi (Nat.le_succ _)).2.1
          rw [heavyPairsFromRow_eq_map]
          have hsub_nd : (((List.range (gEndOf S P ord k i - flatEndOf S P ord k i)).map
              (fun t ↦ flatEndOf S P ord k i + t)).filter
              (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))).Nodup :=
            (List.nodup_range.map (fun _ _ h ↦ by omega)).filter _
          refine List.Nodup.map_on ?_ hsub_nd
          intro j1 hj1 j2 hj2 heq
          simp only [List.mem_filter, List.mem_map, List.mem_range] at hj1 hj2
          rcases hj1.1 with ⟨t1, ht1, rfl⟩
          rcases hj2.1 with ⟨t2, ht2, rfl⟩
          have heq' := Prod.mk.inj heq
          exact hsort.2.1 _ (by omega) _ (by omega) heq'.2
        · intro i1 hi1 i2 hi2 hne uw h1 h2
          rw [List.mem_range] at hi1 hi2
          rcases (hmem_row k i1 uw hi1).mp h1 with ⟨_, _, _, _, rfl⟩
          rcases (hmem_row k i2 _ hi2).mp h2 with ⟨_, _, _, _, hpair⟩
          exact hne (hsort.2.1 i1 hi1 i2 hi2 (Prod.mk.inj hpair).1)
      apply nodup_flatMap_of_disjoint _ _ hpairs_nd
      · intro uw _
        classical
        unfold decodedPairCopy; dsimp only; split_ifs <;> simp
      · intro uw1 h1 uw2 h2 hne C hC1 hC2
        rcases List.mem_flatMap.mp h1 with ⟨i1, hi1, h1'⟩
        rcases List.mem_flatMap.mp h2 with ⟨i2, hi2, h2'⟩
        rw [List.mem_range] at hi1 hi2
        rcases (hmem_row k i1 uw1 hi1).mp h1' with ⟨j1, hfe1, hge1, hr1, rfl⟩
        rcases (hmem_row k i2 uw2 hi2).mp h2' with ⟨j2, hfe2, hge2, hr2, rfl⟩
        obtain ⟨_, hi_eq, hj_eq⟩ := huniq_kij k k i1 i2 j1 j2 C
          (by omega) (by omega) (by omega) (by omega) hi1 hi2 hfe1 hge1 hr1 hfe2 hge2 hr2 hC1 hC2
        exact hne (by rw [hi_eq, hj_eq])
    · intro k0a ha k0b hb hne C hCa hCb
      rw [List.mem_range] at ha hb
      rcases List.mem_flatMap.mp hCa with ⟨uw1, h1, hC1⟩
      rcases List.mem_flatMap.mp hCb with ⟨uw2, h2, hC2⟩
      rcases List.mem_flatMap.mp h1 with ⟨i1, hi1, h1'⟩
      rcases List.mem_flatMap.mp h2 with ⟨i2, hi2, h2'⟩
      rw [List.mem_range] at hi1 hi2
      rcases (hmem_row (k0a + 1) i1 uw1 hi1).mp h1' with ⟨j1, hfe1, hge1, hr1, rfl⟩
      rcases (hmem_row (k0b + 1) i2 uw2 hi2).mp h2' with ⟨j2, hfe2, hge2, hr2, rfl⟩
      obtain ⟨hk_eq, _, _⟩ := huniq_kij (k0a + 1) (k0b + 1) i1 i2 j1 j2 C
        (by omega) (by omega) (by omega) (by omega) hi1 hi2 hfe1 hge1 hr1 hfe2 hge2 hr2 hC1 hC2
      omega
  · -- Part 2: Exact set equality
    ext C
    rw [List.mem_toFinset, mem_scaledCopiesIn_iff_frame (by omega) S P]
    unfold allStagesDecoded
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨k0, hk0, uw, ⟨i, hi, huw⟩, hC⟩
      rw [mem_decodedPairCopy_iff] at hC
      obtain ⟨hu, hw, _, _, hδ, _, _, ⟨p₀, hp₀, hp0_eq, rfl⟩, hverts, hextras⟩ := hC
      refine ⟨p₀, hp₀, _, hδ, rfl, ?_, ?_⟩
      · intro v
        obtain ⟨pv, hpv, hpv_eq⟩ := hverts v
        exact ⟨pv, hpv, fun j ↦ by rw [hpv_eq j]; dsimp only; rw [← congrFun hp0_eq j]⟩
      · intro x hx
        obtain ⟨px, hpx, hpx_eq⟩ := hextras x hx
        refine ⟨px, hpx, fun j ↦ ?_⟩
        have hpxj := hpx_eq j; dsimp only at hpxj; rwa [← congrFun hp0_eq j] at hpxj
    · rintro ⟨p₀, hp₀, δ, hδ, rfl, hverts, hextras⟩
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := hverts ⟨0, by omega⟩
      obtain ⟨pos1, hpos1, hord_pos1⟩ := hsort.2.2.1 p₁ hp₁
      -- `isHeavyPt 1 p₁ = true` since `flatThresh d n 1 = 1` and every flat has size ≥ 1.
      have hhv_one : isHeavyPt S P ord 1 p₁ = true := by
        rw [← hord_pos1, isHeavyPt_eq_at_ord hsort hpos1, isHeavyFlat_eq]
        rw [decide_eq_true_eq, flatThresh_one]
        have hst := (flatStartFn_spec (patFlatEqAdj S P ord (d - 1 + 1)) pos1).1
        have hen := (flatEndFn_spec (patFlatEqAdj S P ord (d - 1 + 1)) P.length
          (P.length - pos1) pos1 hpos1 (Nat.le_succ _)).1
        rw [flatEndOf_eq, flatStartOf_eq]
        omega
      -- Choose maximal `k* ∈ {1, …, d}` with `isHeavyPt k* p₁ = true`.
      have hex_max : ∃ k, 1 ≤ k ∧ k ≤ d ∧ isHeavyPt S P ord k p₁ = true ∧
          ∀ m, k < m → m ≤ d → isHeavyPt S P ord m p₁ = false := by
        let ks := (Finset.Icc 1 d).filter (fun k ↦ isHeavyPt S P ord k p₁ = true)
        have hne : ks.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          hhv_one⟩⟩
        let kstar := ks.max' hne
        have hmem := Finset.mem_filter.mp (Finset.max'_mem ks hne)
        have hbounds := Finset.mem_Icc.mp hmem.1
        refine ⟨kstar, hbounds.1, hbounds.2, hmem.2, fun m hm1 hm2 ↦ ?_⟩
        by_contra htrue
        have htrue' : isHeavyPt S P ord m p₁ = true := Bool.eq_true_of_not_eq_false htrue
        have hm_in : m ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm2⟩, htrue'⟩
        have hle := Finset.le_max' ks m hm_in
        omega
      obtain ⟨k, hk1, hkd, hhv_k, hmax_k⟩ := hex_max
      -- Choose anchor `uIdx` (`p₀` if `k = d`, else `pVert ⟨k, hk⟩`).
      have hex_u : ∃ uIdx, ∃ huIdx : uIdx < P.length,
          (∀ j : Fin d, S.frame.transform (P[uIdx]'huIdx) j =
            if j.val = k then S.frame.transform (P[p₀]'hp₀) j + δ
            else S.frame.transform (P[p₀]'hp₀) j) := by
        by_cases hkd_lt : k < d
        · obtain ⟨pk, hpk, hpk_eq⟩ := hverts ⟨k, hkd_lt⟩
          refine ⟨pk, hpk, fun j ↦ ?_⟩
          have := hpk_eq j
          have hiff : (j = ⟨k, hkd_lt⟩) ↔ j.val = k := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
          simpa [hiff] using this
        · refine ⟨p₀, hp₀, fun j ↦ ?_⟩
          have hne : j.val ≠ k := by have := j.isLt; omega
          simp [hne]
      obtain ⟨uIdx, huIdx, hu_eq⟩ := hex_u
      obtain ⟨i, hi, hord_i⟩ := hsort.2.2.1 uIdx huIdx
      -- Let `j := flatStartOf k pos1` (the heavy `k`-flat rep of `p₁`).
      let j := flatStartOf S P ord k pos1
      have hst_p1 := flatStartFn_spec (patFlatEqAdj S P ord (d - k + 1)) pos1
      have hj_lt : j < P.length := lt_of_le_of_lt hst_p1.1 hpos1
      have hj_ord_lt : ord j < P.length := hsort.1 j hj_lt
      have hsame_jp1 : ∀ c < d - k + 1,
          prefixSum (d - c) (S.frame.transform (P.getD (ord pos1) 0)) =
            prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0)) :=
        (flatRun_mem_iff hsort (by omega) hpos1 hj_lt).mp
          ⟨le_rfl, lt_of_le_of_lt hst_p1.1
            (flatEndFn_spec _ P.length (P.length - pos1) pos1 hpos1 (Nat.le_succ _)).1⟩
      have hbounds_jp1 := flatRun_same_bounds hsort (by omega) hpos1 hj_lt hsame_jp1
      have hrep_j : isHeavyRepOf S P ord k j = 1 := by
        rw [isHeavyRepOf_eq]
        have hst_j : flatStartOf S P ord k j = j := hbounds_jp1.1.symm
        have hhv_j : isHeavyFlat S P ord k j = true := by
          have := hhv_k
          rw [← hord_pos1, isHeavyPt_eq_at_ord hsort hpos1] at this
          rw [isHeavyFlat_eq, flatStartOf_eq, flatEndOf_eq] at this ⊢
          rwa [← hbounds_jp1.1, ← hbounds_jp1.2]
        simp [hst_j, hhv_j]
      -- Compute prefix sums of `u` and `p₁` (hence `ord j`).
      have hps_p1 : ∀ m, 1 ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[p₁]'hp₁)) =
            prefixSum m (S.frame.transform (P[p₀]'hp₀)) + δ := by
        intro m hm1 hmd
        rw [prefixSum_eq_sum, prefixSum_eq_sum]
        have hsplit : ∀ r : Fin d,
            (if r.val < m then S.frame.transform (P[p₁]'hp₁) r else 0) =
              (if r.val < m then S.frame.transform (P[p₀]'hp₀) r else 0) +
              (if r = ⟨0, by omega⟩ then δ else 0) := by
          intro r
          rw [hp₁_eq r]
          by_cases hr0 : r = ⟨0, by omega⟩
          · subst hr0; simp [show (0 : ℕ) < m by omega]
          · simp [hr0]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp
      have hps_u_lt : prefixSum k (S.frame.transform (P[uIdx]'huIdx)) =
          prefixSum k (S.frame.transform (P[p₀]'hp₀)) := by
        rw [prefixSum_eq_sum, prefixSum_eq_sum]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r.val < k
        · have hne : r.val ≠ k := by omega
          simp [hr, hu_eq r, hne]
        · simp [hr]
      have hps_u_ge : ∀ m, k + 1 ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[uIdx]'huIdx)) =
            prefixSum m (S.frame.transform (P[p₀]'hp₀)) + δ := by
        intro m hm1 hmd
        have hkd_lt : k < d := by omega
        rw [prefixSum_eq_sum, prefixSum_eq_sum]
        have hsplit : ∀ r : Fin d,
            (if r.val < m then S.frame.transform (P[uIdx]'huIdx) r else 0) =
              (if r.val < m then S.frame.transform (P[p₀]'hp₀) r else 0) +
              (if r = ⟨k, hkd_lt⟩ then δ else 0) := by
          intro r
          rw [hu_eq r]
          by_cases hrk : r = ⟨k, hkd_lt⟩
          · subst hrk; simp [show k < m by omega]
          · have hne : r.val ≠ k := fun h ↦ hrk (Fin.ext h)
            simp [hrk, hne]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp
      have hps_j : ∀ m, k ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[ord j]'hj_ord_lt)) =
            prefixSum m (S.frame.transform (P[p₁]'hp₁)) := by
        intro m hmk hmd
        have h1 := hsame_jp1 (d - m) (by omega)
        rw [show d - (d - m) = m by omega, hord_pos1, list_getD_eq_getElem _ _ hp₁,
          list_getD_eq_getElem _ _ hj_ord_lt] at h1
        exact h1.symm
      -- Show `i` and `j` share `(k + 1)`-flat (`d - k` keys) and `σ_k(u) < σ_k(ord j)`.
      have hsame_ij_g : ∀ c < d - k,
          prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
            prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0)) := by
        intro c hc
        rw [hord_i, list_getD_eq_getElem _ _ huIdx, list_getD_eq_getElem _ _ hj_ord_lt,
          hps_j (d - c) (by omega) (by omega), hps_p1 (d - c) (by omega) (by omega),
          hps_u_ge (d - c) (by omega) (by omega)]
      have hlt_ij_k : prefixSum k (S.frame.transform (P.getD (ord i) 0)) <
          prefixSum k (S.frame.transform (P.getD (ord j) 0)) := by
        rw [hord_i, list_getD_eq_getElem _ _ huIdx, list_getD_eq_getElem _ _ hj_ord_lt,
          hps_j k le_rfl hkd, hps_p1 k hk1 hkd, hps_u_lt]
        omega
      -- Deduce `flatEndOf k i ≤ j < gEndOf k i`.
      have hi_lt_j : i < j := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
        · omega
        · rcases hsort.2.2.2 j i hji hi with ⟨c, hcd, hpre, hclt⟩ | hall
          · by_cases hlt : c < d - k
            · have := hsame_ij_g c hlt; omega
            · by_cases hce : c = d - k
              · subst hce; rw [show d - (d - k) = k by omega] at hclt; omega
              · have := hpre (d - k) (by omega); rw [show d - (d - k) = k by omega] at this; omega
          · have := hall (d - k) (by omega); rw [show d - (d - k) = k by omega] at this; omega
      have hfe_le_j : flatEndOf S P ord k i ≤ j := by
        by_contra hlt
        have hmem := (flatRun_mem_iff hsort (by omega) hi hj_lt).mp
          ⟨(flatStartFn_spec _ i).1.trans hi_lt_j.le, not_le.mp hlt⟩
        have := hmem (d - k) (by omega)
        rw [show d - (d - k) = k by omega] at this
        omega
      have hj_lt_ge : j < gEndOf S P ord k i := by
        have hmem_g := (flatRun_mem_iff hsort (by omega) hi hj_lt).mpr hsame_ij_g
        have hlight : ¬ flatThresh d P.length (k + 1) ≤
            flatEndFn (patFlatEqAdj S P ord (d - k)) P.length (P.length - i) i -
              flatStartFn (patFlatEqAdj S P ord (d - k)) i := by
          by_cases hkd_lt : k < d
          · have hfalse := hmax_k (k + 1) (by omega) (by omega)
            rw [← hord_pos1, isHeavyPt_eq_at_ord hsort hpos1, isHeavyFlat_eq, flatEndOf_eq,
              flatStartOf_eq] at hfalse
            have hsub_eq : d - (k + 1) + 1 = d - k := by omega
            rw [hsub_eq, decide_eq_false_iff_not] at hfalse
            have hsame_ip1 : ∀ c < d - k,
                prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
                  prefixSum (d - c) (S.frame.transform (P.getD (ord pos1) 0)) :=
              fun c hc ↦ (hsame_ij_g c hc).trans (hsame_jp1 c (by omega)).symm
            have hsb := flatRun_same_bounds hsort (by omega) hi hpos1 hsame_ip1
            rwa [hsb.1, hsb.2]
          · have hkd_eq : k = d := by omega
            rw [hkd_eq]
            have hlt_top := lt_flatThresh_top (n := P.length) (by omega : 1 ≤ d)
            have hen := (flatEndFn_spec (patFlatEqAdj S P ord (d - d)) P.length
              (P.length - i) i hi (Nat.le_succ _)).2.1
            omega
        rw [gEndOf_eq]
        simp only [hlight, ↓reduceIte]
        exact hmem_g.2
      -- Finally verify `x0 = S.frame.transform P[p₀]` and `δ` match, so `C ∈ decodedPairCopy`.
      have hx0_eq : (fun r : Fin d ↦
          if r.val < k then S.frame.transform (P[ord i]'(hsort.1 i hi)) r
          else S.frame.transform (P[ord j]'hj_ord_lt) r) = S.frame.transform (P[p₀]'hp₀) := by
        funext r
        by_cases hr : r.val < k
        · simp only [hr, ↓reduceIte]
          have hne : r.val ≠ k := by omega
          have h1 : P[ord i]'(hsort.1 i hi) = P[uIdx]'huIdx := by simp [hord_i]
          rw [h1, hu_eq r]; simp [hne]
        · simp only [hr, ↓reduceIte]
          have h1 := hps_j r.val (by omega) (by omega)
          have h2 := hps_j (r.val + 1) (by omega) r.isLt
          rw [prefixSum_succ r.isLt, prefixSum_succ r.isLt] at h2
          have hfin : (⟨r.val, r.isLt⟩ : Fin d) = r := rfl
          rw [hfin] at h2
          have hjp1 : S.frame.transform (P[ord j]'hj_ord_lt) r =
              S.frame.transform (P[p₁]'hp₁) r := by linarith
          have hr0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [hjp1, hp₁_eq r]; simp [hr0]
      have hδ_match : prefixSum k (S.frame.transform (P[ord j]'hj_ord_lt)) -
          prefixSum k (S.frame.transform (P[ord i]'(hsort.1 i hi))) = δ := by
        have h1 : P[ord i]'(hsort.1 i hi) = P[uIdx]'huIdx := by simp [hord_i]
        rw [h1, hps_j k le_rfl hkd, hps_p1 k hk1 hkd, hps_u_lt]
        ring
      refine ⟨k - 1, by omega, (ord i, ord j), ⟨i, hi, ?_⟩, ?_⟩
      · rw [show k - 1 + 1 = k by omega, hmem_row k i _ hi]
        exact ⟨j, hfe_le_j, hj_lt_ge, hrep_j, rfl⟩
      · rw [show k - 1 + 1 = k by omega, mem_decodedPairCopy_iff]
        refine ⟨hsort.1 i hi, hj_ord_lt, hk1, hkd, by dsimp only; rw [hδ_match]; exact hδ,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro m hm1 hmd
          have := hsame_ij_g (d - m) (by omega)
          rw [show d - (d - m) = m by omega, list_getD_eq_getElem _ _ (hsort.1 i hi),
            list_getD_eq_getElem _ _ hj_ord_lt] at this
          exact this
        · refine ⟨p₁, hp₁, fun r ↦ ?_, hmax_k⟩
          dsimp only; rw [hδ_match, congrFun hx0_eq r, hp₁_eq r]
          have hiff : (r = ⟨0, by omega⟩) ↔ r.val = 0 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
          simp [hiff]
        · exact ⟨p₀, hp₀, hx0_eq.symm, by dsimp only; rw [hδ_match]⟩
        · intro v
          obtain ⟨pv, hpv, hpv_eq⟩ := hverts v
          exact ⟨pv, hpv, fun r ↦ by dsimp only; rw [hpv_eq r, hδ_match, congrFun hx0_eq r]⟩
        · intro x hx
          obtain ⟨px, hpx, hpx_eq⟩ := hextras x hx
          exact ⟨px, hpx, fun r ↦ by dsimp only; rw [hδ_match, congrFun hx0_eq r]; exact hpx_eq r⟩

end Papers.arxiv_2112_14980
