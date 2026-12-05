module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.Convection
public import Papers.arxiv_2111_04170.Duality

/-!
# Energy-Space Convection Operator and Compactness (Corollary 2)

This module formalizes the compact `H¹_{#\sigma} → H⁻¹_#` quadratic convection operator
(Corollary 2) of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary
Anisotropic Stokes and Navier-Stokes Systems* (`arXiv:2111.04170`,
`stat-torus-paper5.tex`), under standard Lean axioms:

* `meanZeroInclusion`, `meanZeroVecInclusion`, `divFreeInclusion`: continuous (and compact for
  `t < s`) embeddings between mean-zero and divergence-free toroidal Sobolev spaces.
* `convH1Op`, `convH1Op_coeff`, `convH1Op_coeff_eq_convSubcritOp`,
  `convH1Op_coeff_eq_convSuperOp`, `norm_convH1Op_le`, `continuous_convH1Op`,
  `isCompact_convH1Op_image`: the `n ∈ {2, 3}` energy-space convection operator (``,
  `\eqref{eq:mik42}`), cross-scale compatibility, quadratic bound, continuity, and bounded-to-
  precompact image property.

## Source correspondence

* `stat-torus-paper5.tex` (``, `\eqref{eq:mik42}`,
  lines 612–637): all declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section H1Convection

/-- Continuous Sobolev inclusion `MeanZeroTorusSobolev n s →L[ℝ] MeanZeroTorusSobolev n t` for
`t ≤ s`. -/
def meanZeroInclusion {n : ℕ} {t s : ℝ} (h : t ≤ s) :
    MeanZeroTorusSobolev n s →L[ℝ] MeanZeroTorusSobolev n t where
  toFun u := ⟨sobolevInclusion h u.1, mem_meanZeroSubmodule.2 <| by
    simpa [sobolevInclusion_coeff] using mem_meanZeroSubmodule.1 u.2⟩
  map_add' u₁ u₂ := by apply Subtype.ext; exact map_add (sobolevInclusion h) u₁.1 u₂.1
  map_smul' r u := by apply Subtype.ext; exact map_smul (sobolevInclusion h) r u.1
  cont := Continuous.subtype_mk ((sobolevInclusion h).continuous.comp continuous_subtype_val) _

@[simp] theorem meanZeroInclusion_coeff {n : ℕ} {t s : ℝ} (h : t ≤ s)
    (u : MeanZeroTorusSobolev n s) (ξ : Fin n → ℤ) :
    ((meanZeroInclusion h u : TorusSobolev n t)).coeff ξ = (u : TorusSobolev n s).coeff ξ :=
  sobolevInclusion_coeff h u.1 ξ

/-- Compactness of `meanZeroInclusion` for `t < s`. -/
theorem isCompactOperator_meanZeroInclusion {n : ℕ} {t s : ℝ} (h : t < s) :
    IsCompactOperator (meanZeroInclusion (n := n) h.le) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (meanZeroInclusion (n := n) h.le).toLinearMap zero_lt_one).2 ?_
  have hcl_cpt :
      IsCompact (closure ((sobolevInclusion (n := n) h.le) ''
        Metric.closedBall (0 : TorusSobolev n s) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (sobolevInclusion (n := n) h.le).toLinearMap zero_lt_one).1
      (isCompactOperator_sobolevInclusion h)
  have hsub_tb : TotallyBounded
      ((Subtype.val : MeanZeroTorusSobolev n t → TorusSobolev n t) ''
        ((meanZeroInclusion (n := n) h.le) ''
          Metric.closedBall (0 : MeanZeroTorusSobolev n s) 1)) := by
    refine hcl_cpt.totallyBounded.subset ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine subset_closure ⟨u.1, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  have hiso : Isometry (Subtype.val : MeanZeroTorusSobolev n t → TorusSobolev n t) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have htb : TotallyBounded ((meanZeroInclusion (n := n) h.le) ''
      Metric.closedBall (0 : MeanZeroTorusSobolev n s) 1) :=
    (totallyBounded_preimage hiso.isUniformInducing hsub_tb).subset
      (Set.subset_preimage_image _ _)
  exact htb.closure.isCompact_of_isClosed isClosed_closure

/-- Continuous Sobolev inclusion `MeanZeroVecTorusSobolev n s →L[ℝ] MeanZeroVecTorusSobolev n t`
for `t ≤ s`. -/
def meanZeroVecInclusion {n : ℕ} {t s : ℝ} (h : t ≤ s) :
    MeanZeroVecTorusSobolev n s →L[ℝ] MeanZeroVecTorusSobolev n t :=
  ContinuousLinearMap.pi fun k ↦
    (meanZeroInclusion h).comp (ContinuousLinearMap.proj k)

@[simp] theorem meanZeroVecInclusion_coeff {n : ℕ} {t s : ℝ} (h : t ≤ s)
    (v : MeanZeroVecTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (meanZeroVecInclusion h v k : TorusSobolev n t).coeff ξ = (v k : TorusSobolev n s).coeff ξ :=
  meanZeroInclusion_coeff h (v k) ξ

/-- Compactness of `meanZeroVecInclusion` for `t < s`. -/
theorem isCompactOperator_meanZeroVecInclusion {n : ℕ} {t s : ℝ} (h : t < s) :
    IsCompactOperator (meanZeroVecInclusion (n := n) h.le) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (meanZeroVecInclusion (n := n) h.le).toLinearMap zero_lt_one).2 ?_
  have hcomp_cpt :
      IsCompact (closure ((meanZeroInclusion (n := n) h.le) ''
        Metric.closedBall (0 : MeanZeroTorusSobolev n s) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (meanZeroInclusion (n := n) h.le).toLinearMap zero_lt_one).1
      (isCompactOperator_meanZeroInclusion h)
  have hpi_cpt : IsCompact (Set.pi Set.univ fun _ : Fin n ↦
      closure ((meanZeroInclusion (n := n) h.le) ''
        Metric.closedBall (0 : MeanZeroTorusSobolev n s) 1)) :=
    isCompact_univ_pi fun _ ↦ hcomp_cpt
  have hsub : (meanZeroVecInclusion (n := n) h.le) ''
        Metric.closedBall (0 : MeanZeroVecTorusSobolev n s) 1 ⊆
      Set.pi Set.univ fun _ : Fin n ↦
        closure ((meanZeroInclusion (n := n) h.le) ''
          Metric.closedBall (0 : MeanZeroTorusSobolev n s) 1) := by
    rintro _ ⟨v, hv, rfl⟩ k _
    refine subset_closure ⟨v k, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    exact (norm_le_pi_norm v k).trans hv
  exact hpi_cpt.closure_of_subset hsub

/-- Continuous Sobolev inclusion `DivFreeTorusSobolev n s →L[ℝ] DivFreeTorusSobolev n t` for
`t ≤ s`. -/
def divFreeInclusion {n : ℕ} {t s : ℝ} (h : t ≤ s) :
    DivFreeTorusSobolev n s →L[ℝ] DivFreeTorusSobolev n t where
  toFun w := ⟨meanZeroVecInclusion h w.1, mem_divFreeSubmodule.2 fun ξ ↦ by
    simpa [meanZeroVecInclusion_coeff] using mem_divFreeSubmodule.1 w.2 ξ⟩
  map_add' w₁ w₂ := by apply Subtype.ext; exact map_add (meanZeroVecInclusion h) w₁.1 w₂.1
  map_smul' r w := by apply Subtype.ext; exact map_smul (meanZeroVecInclusion h) r w.1
  cont := Continuous.subtype_mk ((meanZeroVecInclusion h).continuous.comp continuous_subtype_val) _

@[simp] theorem divFreeInclusion_coeff {n : ℕ} {t s : ℝ} (h : t ≤ s)
    (w : DivFreeTorusSobolev n s) (j : Fin n) (ξ : Fin n → ℤ) :
    ((divFreeInclusion h w).1 j : TorusSobolev n t).coeff ξ =
      (w.1 j : TorusSobolev n s).coeff ξ :=
  meanZeroVecInclusion_coeff h w.1 j ξ

/-- Convection operator `B : \dot{\mathbf{H}}^1_{#\sigma} → \dot{\mathbf{H}}^{-1}_#` for
`n ∈ {2, 3}` (``, `\eqref{eq:mik42}`), routed through `s = 3/4` for `n = 2` and
`s = 1` for `n = 3`. -/
def convH1Op (n : ℕ) (hn : n = 2 ∨ n = 3) (w : DivFreeTorusSobolev n 1) :
    MeanZeroVecTorusSobolev n (-1) :=
  match n, hn, w with
  | 2, _, w =>
      meanZeroVecInclusion (by norm_num : (-1 : ℝ) ≤ 2 * (3 / 4 : ℝ) - 1 - (2 : ℝ) / 2)
        (convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
          (divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w))
  | 3, _, w =>
      meanZeroVecInclusion (by norm_num : (-1 : ℝ) ≤ 2 * (1 : ℝ) - 1 - (3 : ℝ) / 2)
        (convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num) w)

@[simp] theorem convH1Op_coeff (n : ℕ) (hn : n = 2 ∨ n = 3) (w : DivFreeTorusSobolev n 1)
    (k : Fin n) (ξ : Fin n → ℤ) :
    (convH1Op n hn w k : TorusSobolev n (-1)).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (w.1 j : TorusSobolev n 1).coeff (ξ - m) *
          (w.1 k : TorusSobolev n 1).coeff m := by
  rcases hn with rfl | rfl
  · rw [convH1Op, meanZeroVecInclusion_coeff, convSubcritOp_coeff]
    simp only [divFreeInclusion_coeff]
  · rw [convH1Op, meanZeroVecInclusion_coeff, convSubcritOp_coeff]

/-- Compatibility: if `w1 : DivFreeTorusSobolev n 1` and `ws : DivFreeTorusSobolev n s` share
Fourier coefficients, `convH1Op` agrees with `convSubcritOp` (`0 < s < n / 2`) at every mode. -/
theorem convH1Op_coeff_eq_convSubcritOp {n : ℕ} (hn : n = 2 ∨ n = 3) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (w1 : DivFreeTorusSobolev n 1) (ws : DivFreeTorusSobolev n s)
    (hcoeff : ∀ j ξ, (w1.1 j : TorusSobolev n 1).coeff ξ = (ws.1 j : TorusSobolev n s).coeff ξ)
    (k : Fin n) (ξ : Fin n → ℤ) :
    (convH1Op n hn w1 k : TorusSobolev n (-1)).coeff ξ =
      (convSubcritOp hs0 hsd ws k : TorusSobolev n (2 * s - 1 - (n : ℝ) / 2)).coeff ξ := by
  simp only [convH1Op_coeff, convSubcritOp_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (tsum_congr fun m ↦ ?_)
  rw [hcoeff j (ξ - m), hcoeff k m]

/-- Compatibility: if `w1 : DivFreeTorusSobolev n 1` and `ws : DivFreeTorusSobolev n s` share
Fourier coefficients, `convH1Op` agrees with `convSuperOp` (`s > n / 2`) at every mode. -/
theorem convH1Op_coeff_eq_convSuperOp {n : ℕ} (hn : n = 2 ∨ n = 3) {s : ℝ}
    (hs : (n : ℝ) / 2 < s) (w1 : DivFreeTorusSobolev n 1) (ws : DivFreeTorusSobolev n s)
    (hcoeff : ∀ j ξ, (w1.1 j : TorusSobolev n 1).coeff ξ = (ws.1 j : TorusSobolev n s).coeff ξ)
    (k : Fin n) (ξ : Fin n → ℤ) :
    (convH1Op n hn w1 k : TorusSobolev n (-1)).coeff ξ =
      (convSuperOp (by rcases hn with rfl | rfl <;> norm_num) hs ws k :
        TorusSobolev n (s - 1)).coeff ξ := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  rw [convSuperOp_coeff_eq_divProd hn2 hs ws k ξ, convH1Op_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (tsum_congr fun m ↦ ?_)
  rw [hcoeff j (ξ - m), hcoeff k m]

/-- **Corollary 2 (``, `\eqref{eq:mik42}`)**: quadratic norm bound for `convH1Op`. -/
theorem norm_convH1Op_le (n : ℕ) (hn : n = 2 ∨ n = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : DivFreeTorusSobolev n 1, ‖convH1Op n hn w‖ ≤ C * ‖w‖ ^ 2 := by
  rcases hn with rfl | rfl
  · obtain ⟨C, hC, hbound⟩ :=
      norm_convSubcritOp_le (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
    refine ⟨C, hC, fun w ↦ ?_⟩
    have h1 : ‖convH1Op 2 (Or.inl rfl) w‖ ≤
        ‖convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
          (divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w)‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      change ‖(meanZeroInclusion (by norm_num : (-1 : ℝ) ≤ 2 * (3 / 4 : ℝ) - 1 - (2 : ℝ) / 2)
          (convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
            (divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w) k) : TorusSobolev 2 (-1))‖ ≤ _
      dsimp only [meanZeroInclusion, ContinuousLinearMap.coe_mk']
      exact (norm_sobolevInclusion_le _ _).trans (by
        simpa [Submodule.norm_coe] using norm_le_pi_norm
          (convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
            (divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w)) k)
    have h2 := hbound (divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w)
    have hw : ‖divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1) w‖ ≤ ‖w‖ := by
      change ‖(divFreeInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) w).1‖ ≤ ‖w.1‖
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
      change ‖sobolevInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) (w.1 j).1‖ ≤ ‖w.1‖
      exact (norm_sobolevInclusion_le _ _).trans (by
        simpa [Submodule.norm_coe] using norm_le_pi_norm w.1 j)
    refine h1.trans (h2.trans ?_); gcongr
  · obtain ⟨C, hC, hbound⟩ := norm_convSubcritOp_le (n := 3) (s := 1) (by norm_num) (by norm_num)
    refine ⟨C, hC, fun w ↦ ?_⟩
    have h1 : ‖convH1Op 3 (Or.inr rfl) w‖ ≤
        ‖convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num) w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      change ‖(meanZeroInclusion (by norm_num : (-1 : ℝ) ≤ 2 * (1 : ℝ) - 1 - (3 : ℝ) / 2)
          (convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num) w k) :
          TorusSobolev 3 (-1))‖ ≤ _
      dsimp only [meanZeroInclusion, ContinuousLinearMap.coe_mk']
      exact (norm_sobolevInclusion_le _ _).trans (by
        simpa [Submodule.norm_coe] using norm_le_pi_norm
          (convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num) w) k)
    exact h1.trans (hbound w)

/-- **Corollary 2 (``, `\eqref{eq:mik42}`)**: continuity of `convH1Op`. -/
theorem continuous_convH1Op (n : ℕ) (hn : n = 2 ∨ n = 3) : Continuous (convH1Op n hn) := by
  rcases hn with rfl | rfl
  · exact (meanZeroVecInclusion (n := 2) (by norm_num)).continuous.comp
      ((continuous_convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)).comp
        (divFreeInclusion (n := 2) (by norm_num)).continuous)
  · exact (meanZeroVecInclusion (n := 3) (by norm_num)).continuous.comp
      (continuous_convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num))

/-- **Corollary 2 (``, `\eqref{eq:mik42}`)**: `convH1Op` maps bounded sets to
precompact sets in `\dot{\mathbf{H}}^{-1}_#`. -/
theorem isCompact_convH1Op_image (n : ℕ) (hn : n = 2 ∨ n = 3)
    (B : Set (DivFreeTorusSobolev n 1)) (hB : Bornology.IsBounded B) :
    IsCompact (closure (convH1Op n hn '' B)) := by
  rcases hn with rfl | rfl
  · obtain ⟨C, hC, hbound⟩ :=
      norm_convSubcritOp_le (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : DivFreeTorusSobolev 2 1)
    let M : ℝ := C * (‖divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)‖ * max R 0) ^ 2
    have hB_sub : Bornology.IsBounded
        ((convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)) ''
          ((divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)) '' B)) := by
      refine (Metric.isBounded_closedBall (x := (0 : MeanZeroVecTorusSobolev 2
          (2 * (3 / 4 : ℝ) - 1 - (2 : ℝ) / 2))) (r := M)).subset ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖w‖ ≤ max R 0 := by
        have hmem := hR hw
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left R 0)
      have hinc : ‖divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1) w‖ ≤
          ‖divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)‖ * max R 0 :=
        ((divFreeInclusion (n := 2) (by norm_num)).le_opNorm w).trans
          (mul_le_mul_of_nonneg_left hwn (norm_nonneg _))
      refine (hbound _).trans ?_
      dsimp only [M]; gcongr
    have hcpt :=
      (isCompactOperator_meanZeroVecInclusion (n := 2) (t := -1)
        (s := 2 * (3 / 4 : ℝ) - 1 - (2 : ℝ) / 2)
        (by norm_num)).isCompact_closure_image_of_bounded hB_sub
    have himg : (convH1Op 2 (Or.inl rfl) '' B) =
        (meanZeroVecInclusion (n := 2)
            (by norm_num : (-1 : ℝ) ≤ 2 * (3 / 4 : ℝ) - 1 - (2 : ℝ) / 2)) ''
          ((convSubcritOp (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)) ''
            ((divFreeInclusion (n := 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)) '' B)) := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩,
        fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
    rw [himg]; exact hcpt
  · obtain ⟨C, hC, hbound⟩ := norm_convSubcritOp_le (n := 3) (s := 1) (by norm_num) (by norm_num)
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : DivFreeTorusSobolev 3 1)
    let M : ℝ := C * (max R 0) ^ 2
    have hB_sub : Bornology.IsBounded
        ((convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num)) '' B) := by
      refine (Metric.isBounded_closedBall (x := (0 : MeanZeroVecTorusSobolev 3
          (2 * (1 : ℝ) - 1 - (3 : ℝ) / 2))) (r := M)).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖w‖ ≤ max R 0 := by
        have hmem := hR hw
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left R 0)
      refine (hbound w).trans ?_
      dsimp only [M]; gcongr
    have hcpt :=
      (isCompactOperator_meanZeroVecInclusion (n := 3) (t := -1)
        (s := 2 * (1 : ℝ) - 1 - (3 : ℝ) / 2)
        (by norm_num)).isCompact_closure_image_of_bounded hB_sub
    have himg : (convH1Op 3 (Or.inr rfl) '' B) =
        (meanZeroVecInclusion (n := 3)
            (by norm_num : (-1 : ℝ) ≤ 2 * (1 : ℝ) - 1 - (3 : ℝ) / 2)) ''
          ((convSubcritOp (n := 3) (s := 1) (by norm_num) (by norm_num)) '' B) := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
    rw [himg]; exact hcpt

end H1Convection

end Papers.arxiv_2111_04170
