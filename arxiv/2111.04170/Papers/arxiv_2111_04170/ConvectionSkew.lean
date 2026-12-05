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

public import Papers.arxiv_2111_04170.ConvectionH1

/-!
# Convection Trilinear Pairing and Skew-Symmetry Identities (Section 6)

This module formalizes the Section 6 trilinear integration-by-parts and energy-vanishing
identities of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic
Stokes and Navier-Stokes Systems* (`arXiv:2111.04170`,
`stat-torus-paper5.tex`), under standard Lean axioms:

* `h1ProdToL2`: continuous `H¹ × H¹ → H⁰` product in dimensions `n ≤ 4`.
* `convH1Trilin`: continuous trilinear convection pairing `⟨(v₁ · ∇) v₂, v₃⟩_{𝕋}` on
  `(\mathbf{H}^1_#)³` for `n ≤ 4`.
* `convH1Trilin_skew`: integration-by-parts identity `\eqref{eq:mik54}` for `n ≤ 4`.
* `convH1Trilin_skew_divFree`, `convH1Trilin_self_eq_zero`: skew-symmetry and energy-vanishing
  `\eqref{eq:mik55}` for arbitrary divergence-free `v₁ ∈ \mathbf{H}^1_{#\sigma}` and
  `v₂, v₃ ∈ \mathbf{H}^1_#` (`n ≤ 4`, without mean-zero restriction).
* `vecTorusPairing_convH1Op_eq`: compatibility `⟨B(w), v₃⟩_{𝕋} = ⟨(w · ∇) w, v₃⟩_{𝕋}` for
  `n ∈ {2, 3}`.
* `convH1Op_pairing_self_eq_zero`: mean-zero divergence-free energy vanishing `⟨B(w), w⟩_{𝕋} = 0`
  for `n ∈ {2, 3}`.

## Source correspondence

* `stat-torus-paper5.tex` (``,
  `\eqref{eq:mik54}`–`\eqref{eq:mik55}`, lines 819–846): all declarations in this module.

## Formalization Notes

* Section 6 states `\eqref{eq:mik54}`–`\eqref{eq:mik55}` on `\mathbf{H}^1_#` without specifying
  `n ≤ 4`; see `Papers/arxiv_2111_04170/Errata5DCounterexample.lean`
  (`erratum_sec6_5d_trilinear_counterexample`) and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section TrilinearSkew

/-- Continuous `H¹ × H¹ → H⁰` product in dimensions `n ≤ 4` via supercritical (`n ≤ 1`) and
subcritical (`2 ≤ n ≤ 4`) Sobolev multiplication. -/
def h1ProdToL2 (n : ℕ) (hn : n ≤ 4)
    (u v : TorusSobolev n 1) : TorusSobolev n 0 :=
  match n, hn, u, v with
  | 0, _, u, v =>
      torusMulWithLower (n := 0) (s := 1) (r := 0) (by norm_num) le_rfl zero_le_one
        u (sobolevInclusion zero_le_one v)
  | 1, _, u, v =>
      torusMulWithLower (n := 1) (s := 1) (r := 0) (by norm_num) le_rfl zero_le_one
        u (sobolevInclusion zero_le_one v)
  | 2, _, u, v =>
      sobolevInclusion (by norm_num : (0 : ℝ) ≤ 2 * (3 / 4 : ℝ) - (2 : ℝ) / 2)
        (torusMulSubcritical (n := 2) (s := 3 / 4) (by norm_num) (by norm_num)
          (sobolevInclusion (by norm_num) u) (sobolevInclusion (by norm_num) v))
  | 3, _, u, v =>
      sobolevInclusion (by norm_num : (0 : ℝ) ≤ 2 * (1 : ℝ) - (3 : ℝ) / 2)
        (torusMulSubcritical (n := 3) (s := 1) (by norm_num) (by norm_num) u v)
  | 4, _, u, v =>
      sobolevInclusion (by norm_num : (0 : ℝ) ≤ 2 * (1 : ℝ) - (4 : ℝ) / 2)
        (torusMulSubcritical (n := 4) (s := 1) (by norm_num) (by norm_num) u v)
  | _ + 5, hk, _, _ => absurd hk (by omega)

@[simp] theorem h1ProdToL2_coeff (n : ℕ) (hn : n ≤ 4)
    (u v : TorusSobolev n 1) (ξ : Fin n → ℤ) :
    (h1ProdToL2 n hn u v).coeff ξ = ∑' m : Fin n → ℤ, u.coeff (ξ - m) * v.coeff m := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
  · rw [h1ProdToL2, torusMulWithLower_coeff]
    simp only [sobolevInclusion_coeff]
  · rw [h1ProdToL2, torusMulWithLower_coeff]
    simp only [sobolevInclusion_coeff]
  · rw [h1ProdToL2, sobolevInclusion_coeff, torusMulSubcritical_coeff]
    simp only [sobolevInclusion_coeff]
  · rw [h1ProdToL2, sobolevInclusion_coeff, torusMulSubcritical_coeff]
  · rw [h1ProdToL2, sobolevInclusion_coeff, torusMulSubcritical_coeff]

private lemma norm_h1ProdToL2_le (n : ℕ) (hn : n ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : TorusSobolev n 1, ‖h1ProdToL2 n hn u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
  · let c0 := (torusLowerConst 0)⁻¹ * (2 : ℝ) ^ ((0 : ℝ) + 3) *
      PeriodicBox.embeddingConst (unitBox 0) 1 * torusUpperConst 1 * torusUpperConst 0
    have hc0 : 0 < c0 := by
      have := torusLowerConst_pos 0
      have := PeriodicBox.embeddingConst_pos (unitBox 0) (by norm_num : ((0 : ℕ) : ℝ) / 2 < 1)
      have := torusUpperConst_pos 1
      have := torusUpperConst_pos 0
      positivity
    refine ⟨c0, hc0, fun u v ↦ ?_⟩
    refine (norm_torusMulWithLower_le (n := 0) (s := 1) (r := 0) (by norm_num) le_rfl zero_le_one
      u (sobolevInclusion zero_le_one v)).trans ?_
    have hv := norm_sobolevInclusion_le (n := 0) (t := 0) (s := 1) zero_le_one v
    gcongr
  · let c0 := (torusLowerConst 0)⁻¹ * (2 : ℝ) ^ ((0 : ℝ) + 3) *
      PeriodicBox.embeddingConst (unitBox 1) 1 * torusUpperConst 1 * torusUpperConst 0
    have hc0 : 0 < c0 := by
      have := torusLowerConst_pos 0
      have := PeriodicBox.embeddingConst_pos (unitBox 1) (by norm_num : ((1 : ℕ) : ℝ) / 2 < 1)
      have := torusUpperConst_pos 1
      have := torusUpperConst_pos 0
      positivity
    refine ⟨c0, hc0, fun u v ↦ ?_⟩
    refine (norm_torusMulWithLower_le (n := 1) (s := 1) (r := 0) (by norm_num) le_rfl zero_le_one
      u (sobolevInclusion zero_le_one v)).trans ?_
    have hv := norm_sobolevInclusion_le (n := 1) (t := 0) (s := 1) zero_le_one v
    gcongr
  · let c0 := (torusLowerConst (2 * (3 / 4 : ℝ) - (2 : ℝ) / 2))⁻¹ *
      PeriodicBox.subcriticalMulConst (unitBox 2) (3 / 4) * torusUpperConst (3 / 4) ^ 2
    have hc0 : 0 < c0 := by
      have := torusLowerConst_pos (2 * (3 / 4 : ℝ) - (2 : ℝ) / 2)
      have := PeriodicBox.subcriticalMulConst_pos (unitBox 2) (s := 3 / 4)
        (by norm_num) (by norm_num)
      have := torusUpperConst_pos (3 / 4)
      positivity
    refine ⟨c0, hc0, fun u v ↦ ?_⟩
    refine (norm_sobolevInclusion_le _ _).trans ?_
    refine (norm_torusMulSubcritical_le (n := 2) (s := 3 / 4) (by norm_num)
      (by norm_num) _ _).trans ?_
    have hu := norm_sobolevInclusion_le (n := 2) (t := 3 / 4) (s := 1) (by norm_num) u
    have hv := norm_sobolevInclusion_le (n := 2) (t := 3 / 4) (s := 1) (by norm_num) v
    have hmul :
        c0 * ‖sobolevInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) u‖ *
            ‖sobolevInclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) v‖ ≤
          c0 * ‖u‖ * ‖v‖ := by gcongr
    exact hmul
  · let c0 := (torusLowerConst (2 * (1 : ℝ) - (3 : ℝ) / 2))⁻¹ *
      PeriodicBox.subcriticalMulConst (unitBox 3) 1 * torusUpperConst 1 ^ 2
    have hc0 : 0 < c0 := by
      have := torusLowerConst_pos (2 * (1 : ℝ) - (3 : ℝ) / 2)
      have := PeriodicBox.subcriticalMulConst_pos (unitBox 3) (s := 1) (by norm_num) (by norm_num)
      have := torusUpperConst_pos 1
      positivity
    refine ⟨c0, hc0, fun u v ↦ ?_⟩
    exact (norm_sobolevInclusion_le _ _).trans (norm_torusMulSubcritical_le (n := 3) (s := 1)
      (by norm_num) (by norm_num) u v)
  · let c0 := (torusLowerConst (2 * (1 : ℝ) - (4 : ℝ) / 2))⁻¹ *
      PeriodicBox.subcriticalMulConst (unitBox 4) 1 * torusUpperConst 1 ^ 2
    have hc0 : 0 < c0 := by
      have := torusLowerConst_pos (2 * (1 : ℝ) - (4 : ℝ) / 2)
      have := PeriodicBox.subcriticalMulConst_pos (unitBox 4) (s := 1) (by norm_num) (by norm_num)
      have := torusUpperConst_pos 1
      positivity
    refine ⟨c0, hc0, fun u v ↦ ?_⟩
    exact (norm_sobolevInclusion_le _ _).trans (norm_torusMulSubcritical_le (n := 4) (s := 1)
      (by norm_num) (by norm_num) u v)

/-- Continuous trilinear convection pairing `⟨(v₁ · ∇) v₂, v₃⟩_{𝕋}` on `(\mathbf{H}^1_#)³` for
`n ≤ 4`, defined via `∑_{j, k} ⟪h1ProdToL2 (v₁ j) (v₃ k), ∂_j (v₂ k)⟫_{L²}`. -/
def convH1Trilin (n : ℕ) (hn : n ≤ 4)
    (v₁ v₂ v₃ : VecTorusSobolev n 1) : ℝ :=
  ∑ k : Fin n, ∑ j : Fin n,
    ⟪h1ProdToL2 n hn (v₁ j) (v₃ k),
      partDeriv n 0 j (sobolevCast (zero_add 1).symm (v₂ k))⟫_ℝ

private lemma convH1Trilin_hasSum (n : ℕ) (hn : n ≤ 4)
    (v₁ v₂ v₃ : VecTorusSobolev n 1) :
    HasSum (fun ξ : Fin n → ℤ ↦ ∑ k : Fin n, ∑ j : Fin n,
        (star (∑' m : Fin n → ℤ, (v₁ j).coeff (ξ - m) * (v₃ k).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ k).coeff ξ)).re)
      (convH1Trilin n hn v₁ v₂ v₃) := by
  refine hasSum_sum fun k _ ↦ hasSum_sum fun j _ ↦ ?_
  have h := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : Fin n → ℤ ↦ ℂ)
    (toBesselℓ2 (h1ProdToL2 n hn (v₁ j) (v₃ k)))
    (toBesselℓ2 (partDeriv n 0 j (sobolevCast (zero_add 1).symm (v₂ k))))
  refine h.congr_fun fun ξ ↦ ?_
  simp only [toBesselℓ2_apply, besselWeight_zero_left, Complex.ofReal_one, one_mul,
    Complex.inner, h1ProdToL2_coeff, partDeriv_coeff, sobolevCast_coeff, Complex.star_def]
  rw [_root_.mul_comm]

private lemma convH1Trilin_cont_triple (n : ℕ) (hn : n ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ v₁ v₂ v₃ : VecTorusSobolev n 1,
      |convH1Trilin n hn v₁ v₂ v₃| ≤ C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by
  obtain ⟨c0, hc0, hprod⟩ := norm_h1ProdToL2_le n hn
  let C : ℝ := (n : ℝ) ^ 2 * (2 * Real.pi) * c0 + 1
  refine ⟨C, by positivity, fun v₁ v₂ v₃ ↦ ?_⟩
  rw [convH1Trilin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : (∑ k : Fin n, |∑ j : Fin n, ⟪h1ProdToL2 n hn (v₁ j) (v₃ k),
      partDeriv n 0 j (sobolevCast (zero_add 1).symm (v₂ k))⟫_ℝ|) ≤
      ∑ k : Fin n, ∑ j : Fin n, c0 * ‖v₁‖ * ((2 * Real.pi) * ‖v₂‖) * ‖v₃‖ := by
    refine Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcs := abs_real_inner_le_norm (h1ProdToL2 n hn (v₁ j) (v₃ k))
      (partDeriv n 0 j (sobolevCast (zero_add 1).symm (v₂ k)))
    have hp := hprod (v₁ j) (v₃ k)
    have hpd :
        ‖partDeriv n 0 j (sobolevCast (zero_add 1).symm (v₂ k))‖ ≤ (2 * Real.pi) * ‖v₂‖ := by
      have h1 := (partDeriv n 0 j).le_opNorm (sobolevCast (zero_add 1).symm (v₂ k))
      have h2 : ‖partDeriv n 0 j‖ ≤ 2 * Real.pi := norm_partDeriv_le n 0 j
      rw [LinearIsometryEquiv.norm_map] at h1
      exact h1.trans (mul_le_mul h2 (norm_le_pi_norm v₂ k) (norm_nonneg _) (by positivity))
    have hv1 : ‖v₁ j‖ ≤ ‖v₁‖ := norm_le_pi_norm v₁ j
    have hv3 : ‖v₃ k‖ ≤ ‖v₃‖ := norm_le_pi_norm v₃ k
    have hprod_le : ‖h1ProdToL2 n hn (v₁ j) (v₃ k)‖ ≤ c0 * ‖v₁‖ * ‖v₃‖ :=
      hp.trans (by gcongr)
    refine hcs.trans ((mul_le_mul hprod_le hpd (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  refine h1.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
  have hnn : 0 ≤ ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by positivity
  nlinarith [norm_nonneg v₁, norm_nonneg v₂, norm_nonneg v₃]

private def finiteModeTruncVec {n : ℕ} (N : ℕ) (v : VecTorusSobolev n 1) : VecTorusSobolev n 1 :=
  fun j ↦ truncModes (t := 1) N (v j)

private lemma tendsto_finiteModeTruncVec {n : ℕ} (v : VecTorusSobolev n 1) :
    Tendsto (fun N : ℕ ↦ finiteModeTruncVec N v) atTop (𝓝 v) :=
  tendsto_pi_nhds.2 fun j ↦ tendsto_truncModes (v j)

private def divFreeTrunc {n : ℕ} (N : ℕ) (w : DivFreeTorusSobolev n 1) :
    DivFreeTorusSobolev n 1 :=
  ⟨fun j ↦ ⟨truncModes (t := 1) N (w.1 j : TorusSobolev n 1),
      mem_meanZeroSubmodule.2 <| by
        simp only [truncModes_coeff, mem_meanZeroSubmodule.1 (w.1 j).2, ite_self]⟩,
    mem_divFreeSubmodule.2 fun ξ ↦ by
      simp only [truncModes_coeff]
      split_ifs
      · exact mem_divFreeSubmodule.1 w.2 ξ
      · simp⟩

private lemma tendsto_divFreeTrunc {n : ℕ} (w : DivFreeTorusSobolev n 1) :
    Tendsto (fun N : ℕ ↦ divFreeTrunc N w) atTop (𝓝 w) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro j
  rw [tendsto_subtype_rng]
  exact tendsto_truncModes (w.1 j : TorusSobolev n 1)

private lemma tsum_mul_conj_coeff' {n : ℕ} {r₁ r₂ : ℝ} (f : TorusSobolev n r₁)
    (g : TorusSobolev n r₂) (ξ : Fin n → ℤ) :
    (∑' m : Fin n → ℤ, f.coeff (-ξ - m) * g.coeff m) =
      star (∑' m : Fin n → ℤ, f.coeff (ξ - m) * g.coeff m) := by
  have h1 : (∑' m : Fin n → ℤ, f.coeff (-ξ - m) * g.coeff m) =
      ∑' m : Fin n → ℤ, f.coeff (-ξ - (-m)) * g.coeff (-m) :=
    ((Equiv.neg (Fin n → ℤ)).tsum_eq
      (fun m ↦ f.coeff (-ξ - m) * g.coeff m)).symm
  rw [h1, tsum_star]
  refine tsum_congr fun m ↦ ?_
  rw [show -ξ - (-m) = -(ξ - m) by abel, TorusSobolev.coeff_def, TorusSobolev.coeff_def,
    f.conj_coeff (ξ - m), g.conj_coeff m, star_mul']
  rfl

private lemma convH1Trilin_sub {n : ℕ} (hn : n ≤ 4) (C : ℝ)
    (hC : ∀ u₁ u₂ u₃ : VecTorusSobolev n 1, |convH1Trilin n hn u₁ u₂ u₃| ≤ C * ‖u₁‖ * ‖u₂‖ * ‖u₃‖)
    (a₁ b₁ c₁ a₂ b₂ c₂ : VecTorusSobolev n 1) :
    |convH1Trilin n hn a₁ b₁ c₁ - convH1Trilin n hn a₂ b₂ c₂| ≤
      C * (‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ + ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖) := by
  have hlin1 : ∀ u₁ u₂ v w,
      convH1Trilin n hn (u₁ - u₂) v w = convH1Trilin n hn u₁ v w - convH1Trilin n hn u₂ v w := by
    intro u₁ u₂ v w
    have hs1 := convH1Trilin_hasSum n hn (u₁ - u₂) v w
    have hs2 := (convH1Trilin_hasSum n hn u₁ v w).sub (convH1Trilin_hasSum n hn u₂ v w)
    refine hs1.unique (hs2.congr_fun fun ξ ↦ ?_)
    simp only [Pi.sub_apply, TorusSobolev.sub_coeff]
    have hsum1 (k j : Fin n) : Summable fun m ↦ (u₁ j).coeff (ξ - m) * (w k).coeff m :=
      summable_conv_coeff_of_nonneg zero_le_one zero_le_one (u₁ j) (w k) ξ
    have hsum2 (k j : Fin n) : Summable fun m ↦ (u₂ j).coeff (ξ - m) * (w k).coeff m :=
      summable_conv_coeff_of_nonneg zero_le_one zero_le_one (u₂ j) (w k) ξ
    have hts (k j : Fin n) :
        (∑' m, ((u₁ j).coeff (ξ - m) - (u₂ j).coeff (ξ - m)) * (w k).coeff m) =
          (∑' m, (u₁ j).coeff (ξ - m) * (w k).coeff m) -
            (∑' m, (u₂ j).coeff (ξ - m) * (w k).coeff m) := by
      rw [← (hsum1 k j).tsum_sub (hsum2 k j)]
      exact tsum_congr fun m ↦ _root_.sub_mul _ _ _
    simp_rw [hts, star_sub, _root_.sub_mul, Complex.sub_re]
    simp only [Finset.sum_sub_distrib]
  have hlin2 : ∀ u v₁ v₂ w,
      convH1Trilin n hn u (v₁ - v₂) w = convH1Trilin n hn u v₁ w - convH1Trilin n hn u v₂ w := by
    intro u v₁ v₂ w
    simp only [convH1Trilin, Pi.sub_apply, map_sub, inner_sub_right, Finset.sum_sub_distrib]
  have hlin3 : ∀ u v w₁ w₂,
      convH1Trilin n hn u v (w₁ - w₂) = convH1Trilin n hn u v w₁ - convH1Trilin n hn u v w₂ := by
    intro u v w₁ w₂
    have hs1 := convH1Trilin_hasSum n hn u v (w₁ - w₂)
    have hs2 := (convH1Trilin_hasSum n hn u v w₁).sub (convH1Trilin_hasSum n hn u v w₂)
    refine hs1.unique (hs2.congr_fun fun ξ ↦ ?_)
    simp only [Pi.sub_apply, TorusSobolev.sub_coeff]
    have hsum1 (k j : Fin n) : Summable fun m ↦ (u j).coeff (ξ - m) * (w₁ k).coeff m :=
      summable_conv_coeff_of_nonneg zero_le_one zero_le_one (u j) (w₁ k) ξ
    have hsum2 (k j : Fin n) : Summable fun m ↦ (u j).coeff (ξ - m) * (w₂ k).coeff m :=
      summable_conv_coeff_of_nonneg zero_le_one zero_le_one (u j) (w₂ k) ξ
    have hts (k j : Fin n) :
        (∑' m, (u j).coeff (ξ - m) * ((w₁ k).coeff m - (w₂ k).coeff m)) =
          (∑' m, (u j).coeff (ξ - m) * (w₁ k).coeff m) -
            (∑' m, (u j).coeff (ξ - m) * (w₂ k).coeff m) := by
      rw [← (hsum1 k j).tsum_sub (hsum2 k j)]
      exact tsum_congr fun m ↦ _root_.mul_sub _ _ _
    simp_rw [hts, star_sub, _root_.sub_mul, Complex.sub_re]
    simp only [Finset.sum_sub_distrib]
  have hsplit :
      convH1Trilin n hn a₁ b₁ c₁ - convH1Trilin n hn a₂ b₂ c₂ =
        convH1Trilin n hn (a₁ - a₂) b₁ c₁ + convH1Trilin n hn a₂ (b₁ - b₂) c₁ +
          convH1Trilin n hn a₂ b₂ (c₁ - c₂) := by
    rw [hlin1, hlin2, hlin3]; ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have h1 := hC (a₁ - a₂) b₁ c₁
  have h2 := hC a₂ (b₁ - b₂) c₁
  have h3 := hC a₂ b₂ (c₁ - c₂)
  linarith

private lemma convH1Trilin_finiteMode_skew {n : ℕ} (hn : n ≤ 4) (N : ℕ)
    (v₁ v₂ v₃ : VecTorusSobolev n 1) :
    convH1Trilin n hn (finiteModeTruncVec N v₁) (finiteModeTruncVec N v₂)
        (finiteModeTruncVec N v₃) =
      -(convH1Trilin n hn (finiteModeTruncVec N v₁) (finiteModeTruncVec N v₃)
        (finiteModeTruncVec N v₂)) -
        ∑ k : Fin n, ⟪h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k),
          divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (finiteModeTruncVec N v₁ j))⟫_ℝ := by
  let S : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hmem_S : ∀ ξ : Fin n → ℤ, (∀ j : Fin n, |ξ j| ≤ (N : ℤ)) ↔ ξ ∈ S := fun ξ ↦ by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hneg_S : ∀ ξ : Fin n → ℤ, (-ξ ∈ S) ↔ (ξ ∈ S) := fun ξ ↦ by
    simp only [← hmem_S, Pi.neg_apply, abs_neg]
  have hcoeff_out : ∀ (v : VecTorusSobolev n 1) (j : Fin n) {ξ : Fin n → ℤ},
      ξ ∉ S → (finiteModeTruncVec N v j).coeff ξ = 0 := fun v j ξ hξ ↦ by
    simp only [finiteModeTruncVec, truncModes_coeff, hmem_S, hξ, ↓reduceIte]
  have htrilin_fin : ∀ (a b c : VecTorusSobolev n 1),
      convH1Trilin n hn (finiteModeTruncVec N a) (finiteModeTruncVec N b)
        (finiteModeTruncVec N c) =
        ∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
          (star ((finiteModeTruncVec N a j).coeff (ξ - m)) *
            star ((finiteModeTruncVec N c k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              (finiteModeTruncVec N b k).coeff ξ)).re := by
    intro a b c
    have hs := convH1Trilin_hasSum n hn (finiteModeTruncVec N a) (finiteModeTruncVec N b)
      (finiteModeTruncVec N c)
    have hsupp1 : ∀ ξ : Fin n → ℤ, ξ ∉ S →
        (∑ k : Fin n, ∑ j : Fin n,
          (star (∑' m, (finiteModeTruncVec N a j).coeff (ξ - m) *
              (finiteModeTruncVec N c k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              (finiteModeTruncVec N b k).coeff ξ)).re) = 0 := fun ξ hξ ↦ by
      simp [hcoeff_out b _ hξ]
    rw [← hs.tsum_eq, tsum_eq_sum hsupp1]
    have hinner_m (ξ : Fin n → ℤ) (k j : Fin n) :
        (∑' m, (finiteModeTruncVec N a j).coeff (ξ - m) * (finiteModeTruncVec N c k).coeff m) =
          ∑ m ∈ S, (finiteModeTruncVec N a j).coeff (ξ - m) *
            (finiteModeTruncVec N c k).coeff m :=
      tsum_eq_sum fun m hm ↦ by simp [hcoeff_out c k hm]
    simp_rw [hinner_m]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp_rw [star_sum, Finset.sum_mul, Complex.re_sum]
    have hsw (k : Fin n) :
        (∑ j : Fin n, ∑ m ∈ S,
          (star ((finiteModeTruncVec N a j).coeff (ξ - m) * (finiteModeTruncVec N c k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (finiteModeTruncVec N b k).coeff ξ)).re) =
        ∑ m ∈ S, ∑ j : Fin n,
          (star ((finiteModeTruncVec N a j).coeff (ξ - m) * (finiteModeTruncVec N c k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (finiteModeTruncVec N b k).coeff ξ)).re :=
      Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']
  have hA :
      convH1Trilin n hn (finiteModeTruncVec N v₁) (finiteModeTruncVec N v₂)
        (finiteModeTruncVec N v₃) =
      ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * (η j : ℂ))).re := by
    rw [htrilin_fin v₁ v₂ v₃]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    refine Finset.sum_bij (fun m _ ↦ -m)
      (fun m hm ↦ (hneg_S m).2 hm)
      (fun _ _ _ _ h ↦ neg_inj.1 h)
      (fun m hm ↦ ⟨-m, (hneg_S m).2 hm, neg_neg m⟩)
      (fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    have hca : star ((finiteModeTruncVec N v₁ j).coeff (η - m)) =
        (finiteModeTruncVec N v₁ j).coeff (-(η + (-m))) := by
      rw [TorusSobolev.coeff_def, ← (finiteModeTruncVec N v₁ j).conj_coeff (η - m)]
      change (finiteModeTruncVec N v₁ j).coeff (-(η - m)) = _
      congr 1
    have hcc : star ((finiteModeTruncVec N v₃ k).coeff m) =
        (finiteModeTruncVec N v₃ k).coeff (-m) := by
      rw [TorusSobolev.coeff_def, ← (finiteModeTruncVec N v₃ k).conj_coeff m]
      rfl
    rw [hca, hcc]
    congr 1; ring
  have hB :
      convH1Trilin n hn (finiteModeTruncVec N v₁) (finiteModeTruncVec N v₃)
        (finiteModeTruncVec N v₂) =
      ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ))).re := by
    rw [htrilin_fin v₁ v₃ v₂, Finset.sum_comm]
    refine Finset.sum_bij (fun η _ ↦ -η)
      (fun η hη ↦ (hneg_S η).2 hη)
      (fun _ _ _ _ h ↦ neg_inj.1 h)
      (fun η hη ↦ ⟨-η, (hneg_S η).2 hη, neg_neg η⟩)
      (fun η _ ↦ Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_)
    have hca : star ((finiteModeTruncVec N v₁ j).coeff (m - η)) =
        (finiteModeTruncVec N v₁ j).coeff (-((-η) + m)) := by
      rw [TorusSobolev.coeff_def, ← (finiteModeTruncVec N v₁ j).conj_coeff (m - η)]
      change (finiteModeTruncVec N v₁ j).coeff (-(m - η)) = _
      congr 1; abel
    have hcb : star ((finiteModeTruncVec N v₂ k).coeff η) =
        (finiteModeTruncVec N v₂ k).coeff (-η) := by
      rw [TorusSobolev.coeff_def, ← (finiteModeTruncVec N v₂ k).conj_coeff η]
      rfl
    rw [hca, hcb]
    congr 1; ring
  have hdiv_fin :
      (∑ k : Fin n, ⟪h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k),
          divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (finiteModeTruncVec N v₁ j))⟫_ℝ) =
      ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * ((-(η + m)) j : ℂ))).re := by
    have hs : HasSum (fun ζ : Fin n → ℤ ↦ ∑ k : Fin n,
        (star ((h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k)).coeff ζ) *
          (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
            (finiteModeTruncVec N v₁ j))).coeff ζ).re)
        (∑ k : Fin n, ⟪h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k),
          divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
            (finiteModeTruncVec N v₁ j))⟫_ℝ) := by
      refine hasSum_sum fun k _ ↦ ?_
      have h := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : Fin n → ℤ ↦ ℂ)
        (toBesselℓ2 (h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k)))
        (toBesselℓ2 (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
          (finiteModeTruncVec N v₁ j))))
      refine h.congr_fun fun ζ ↦ ?_
      simp only [toBesselℓ2_apply, besselWeight_zero_left, Complex.ofReal_one, one_mul,
        Complex.inner, Complex.star_def]
      rw [_root_.mul_comm]
    have hsupp_z : ∀ ζ : Fin n → ℤ, ζ ∉ S →
        (∑ k : Fin n, (star ((h1ProdToL2 n hn (finiteModeTruncVec N v₂ k)
            (finiteModeTruncVec N v₃ k)).coeff ζ) *
          (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
            (finiteModeTruncVec N v₁ j))).coeff ζ).re) = 0 := fun ζ hζ ↦ by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [divOp_coeff, sobolevCast_coeff]
      have hz : (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ) *
          (finiteModeTruncVec N v₁ j).coeff ζ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hcoeff_out v₁ j hζ]
      rw [hz, MulZeroClass.mul_zero, Complex.zero_re]
    rw [← hs.tsum_eq, tsum_eq_sum hsupp_z]
    have hterm_z (ζ : Fin n → ℤ) :
        (∑ k : Fin n, (star ((h1ProdToL2 n hn (finiteModeTruncVec N v₂ k)
            (finiteModeTruncVec N v₃ k)).coeff ζ) *
          (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
            (finiteModeTruncVec N v₁ j))).coeff ζ).re) =
        ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
          if η + m = -ζ then
            ((finiteModeTruncVec N v₁ j).coeff ζ *
              (finiteModeTruncVec N v₂ k).coeff η *
              (finiteModeTruncVec N v₃ k).coeff m *
              ((2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ))).re
          else 0 := by
      have hprod_conj (k : Fin n) :
          star ((h1ProdToL2 n hn (finiteModeTruncVec N v₂ k)
              (finiteModeTruncVec N v₃ k)).coeff ζ) =
            ∑ η ∈ S, ∑ m ∈ S,
              if η + m = -ζ then
                (finiteModeTruncVec N v₂ k).coeff η * (finiteModeTruncVec N v₃ k).coeff m
              else 0 := by
        rw [h1ProdToL2_coeff,
          (tsum_mul_conj_coeff' (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k) ζ).symm]
        have hsupp_m : ∀ m : Fin n → ℤ, m ∉ S →
            (finiteModeTruncVec N v₂ k).coeff (-ζ - m) *
              (finiteModeTruncVec N v₃ k).coeff m = 0 := fun m hm ↦ by
          simp [hcoeff_out v₃ k hm]
        rw [tsum_eq_sum hsupp_m]
        have hinner (m : Fin n → ℤ) :
            (finiteModeTruncVec N v₂ k).coeff (-ζ - m) *
              (finiteModeTruncVec N v₃ k).coeff m =
              ∑ η ∈ S, if η + m = -ζ then
                (finiteModeTruncVec N v₂ k).coeff η * (finiteModeTruncVec N v₃ k).coeff m
              else 0 := by
          have hsum_ite : (∑ η ∈ S, if η + m = -ζ then
              (finiteModeTruncVec N v₂ k).coeff η * (finiteModeTruncVec N v₃ k).coeff m
              else 0) =
              if -ζ - m ∈ S then
                (finiteModeTruncVec N v₂ k).coeff (-ζ - m) * (finiteModeTruncVec N v₃ k).coeff m
              else 0 := by
            have heq : ∀ η : Fin n → ℤ, (η + m = -ζ) ↔ (η = -ζ - m) := fun η ↦
              ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h]; abel⟩
            simp_rw [heq, Finset.sum_ite_eq']
          rw [hsum_ite]
          by_cases hmem : -ζ - m ∈ S
          · simp [hmem]
          · simp [hmem, hcoeff_out v₂ k hmem]
        simp_rw [hinner]
        exact Finset.sum_comm
      have hdiv_val :
          (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
              (finiteModeTruncVec N v₁ j))).coeff ζ =
            ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ) *
              (finiteModeTruncVec N v₁ j).coeff ζ := by
        simp [divOp_coeff, sobolevCast_coeff]
      simp_rw [hprod_conj, hdiv_val, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      calc
        ∑ k : Fin n, ∑ η ∈ S, ∑ m ∈ S, ∑ j : Fin n,
            ((if η + m = -ζ then (finiteModeTruncVec N v₂ k).coeff η *
                (finiteModeTruncVec N v₃ k).coeff m else 0) *
              ((2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ) *
                (finiteModeTruncVec N v₁ j).coeff ζ)).re
          = ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
              ((if η + m = -ζ then (finiteModeTruncVec N v₂ k).coeff η *
                  (finiteModeTruncVec N v₃ k).coeff m else 0) *
                ((2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ) *
                  (finiteModeTruncVec N v₁ j).coeff ζ)).re := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun η _ ↦ ?_
              rw [Finset.sum_comm]
        _ = ∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
              if η + m = -ζ then
                ((finiteModeTruncVec N v₁ j).coeff ζ *
                  (finiteModeTruncVec N v₂ k).coeff η *
                  (finiteModeTruncVec N v₃ k).coeff m *
                  ((2 * Real.pi : ℂ) * Complex.I * (ζ j : ℂ))).re
              else 0 := by
              refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun m _ ↦
                Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases h : η + m = -ζ
              · simp only [h, ↓reduceIte]; congr 1; ring
              · simp only [h, ↓reduceIte, MulZeroClass.zero_mul, Complex.zero_re]
    simp_rw [hterm_z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ∀ ζ : Fin n → ℤ, (η + m = -ζ) ↔ (ζ = -(η + m)) := fun ζ ↦
      ⟨fun h ↦ by rw [← neg_neg ζ, ← h], fun h ↦ by rw [h, neg_neg]⟩
    simp only [heq, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [hcoeff_out v₁ j hmem]
      simp
  rw [hA, hB, hdiv_fin]
  have hsum_zero :
      (∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * (η j : ℂ))).re) +
      ((∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ))).re) +
      (∑ η ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
          (finiteModeTruncVec N v₂ k).coeff η *
          (finiteModeTruncVec N v₃ k).coeff m *
          ((2 * Real.pi : ℂ) * Complex.I * ((-(η + m)) j : ℂ))).re)) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun η _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Complex.add_re, ← Complex.add_re, ← _root_.add_assoc]
    have hc_eq :
        ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
            (finiteModeTruncVec N v₂ k).coeff η *
            (finiteModeTruncVec N v₃ k).coeff m *
            ((2 * Real.pi : ℂ) * Complex.I * (η j : ℂ))) +
          ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
            (finiteModeTruncVec N v₂ k).coeff η *
            (finiteModeTruncVec N v₃ k).coeff m *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ))) +
          ((finiteModeTruncVec N v₁ j).coeff (-(η + m)) *
            (finiteModeTruncVec N v₂ k).coeff η *
            (finiteModeTruncVec N v₃ k).coeff m *
            ((2 * Real.pi : ℂ) * Complex.I * ((-(η + m)) j : ℂ))) = 0 := by
      simp only [Pi.neg_apply, Pi.add_apply, Int.cast_neg, Int.cast_add]
      ring
    rw [hc_eq, Complex.zero_re]
  linarith

private lemma norm_trunc_le_of_lt_one {n : ℕ} (v : VecTorusSobolev n 1) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ‖finiteModeTruncVec N v‖ ≤ ‖v‖ + 1 := by
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 (tendsto_finiteModeTruncVec v)) 1 zero_lt_one
  refine ⟨N0, fun N hN ↦ ?_⟩
  have hd := hN0 N hN
  rw [dist_eq_norm] at hd
  calc
    ‖finiteModeTruncVec N v‖ = ‖(finiteModeTruncVec N v - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖finiteModeTruncVec N v - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ ‖v‖ + 1 := by linarith

private lemma tendsto_convH1Trilin_trunc {n : ℕ} (hn : n ≤ 4)
    (a b c : VecTorusSobolev n 1) :
    Tendsto (fun N ↦ convH1Trilin n hn (finiteModeTruncVec N a) (finiteModeTruncVec N b)
      (finiteModeTruncVec N c)) atTop (𝓝 (convH1Trilin n hn a b c)) := by
  obtain ⟨C, hC_pos, hC⟩ := convH1Trilin_cont_triple n hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Nb, hNb⟩ := norm_trunc_le_of_lt_one b
  obtain ⟨Nc, hNc⟩ := norm_trunc_le_of_lt_one c
  let M : ℝ := C * ((‖b‖ + 1) * (‖c‖ + 1) + ‖a‖ * (‖c‖ + 1) + ‖a‖ * ‖b‖) + 1
  have hM : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (tendsto_finiteModeTruncVec a)) (ε / (3 * M))
    (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 (tendsto_finiteModeTruncVec b)) (ε / (3 * M))
    (by positivity)
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.1 (tendsto_finiteModeTruncVec c)) (ε / (3 * M))
    (by positivity)
  refine ⟨max (max Nb Nc) (max N1 (max N2 N3)), fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hb := hNb N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hc := hNc N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hd1 := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hd2 := hN2 N (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN)
  have hd3 := hN3 N (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN)
  rw [dist_eq_norm] at hd1 hd2 hd3
  have hsub := convH1Trilin_sub hn C hC
    (finiteModeTruncVec N a) (finiteModeTruncVec N b) (finiteModeTruncVec N c) a b c
  let δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := by positivity
  have hterm1 : C * ‖finiteModeTruncVec N a - a‖ * ‖finiteModeTruncVec N b‖ *
      ‖finiteModeTruncVec N c‖ ≤ C * δ * (‖b‖ + 1) * (‖c‖ + 1) := by
    gcongr
  have hterm2 : C * ‖a‖ * ‖finiteModeTruncVec N b - b‖ * ‖finiteModeTruncVec N c‖ ≤
      C * ‖a‖ * δ * (‖c‖ + 1) := by
    gcongr
  have hterm3 : C * ‖a‖ * ‖b‖ * ‖finiteModeTruncVec N c - c‖ ≤ C * ‖a‖ * ‖b‖ * δ := by
    gcongr
  have hsum_le :
      C * (‖finiteModeTruncVec N a - a‖ * ‖finiteModeTruncVec N b‖ * ‖finiteModeTruncVec N c‖ +
        ‖a‖ * ‖finiteModeTruncVec N b - b‖ * ‖finiteModeTruncVec N c‖ +
        ‖a‖ * ‖b‖ * ‖finiteModeTruncVec N c - c‖) ≤ M * δ := by
    have hrew :
        C * (‖finiteModeTruncVec N a - a‖ * ‖finiteModeTruncVec N b‖ * ‖finiteModeTruncVec N c‖ +
          ‖a‖ * ‖finiteModeTruncVec N b - b‖ * ‖finiteModeTruncVec N c‖ +
          ‖a‖ * ‖b‖ * ‖finiteModeTruncVec N c - c‖) =
          C * ‖finiteModeTruncVec N a - a‖ * ‖finiteModeTruncVec N b‖ * ‖finiteModeTruncVec N c‖ +
          C * ‖a‖ * ‖finiteModeTruncVec N b - b‖ * ‖finiteModeTruncVec N c‖ +
          C * ‖a‖ * ‖b‖ * ‖finiteModeTruncVec N c - c‖ := by ring
    rw [hrew]
    refine (add_le_add (add_le_add hterm1 hterm2) hterm3).trans ?_
    have hcoeff :
        C * δ * (‖b‖ + 1) * (‖c‖ + 1) + C * ‖a‖ * δ * (‖c‖ + 1) + C * ‖a‖ * ‖b‖ * δ =
          C * ((‖b‖ + 1) * (‖c‖ + 1) + ‖a‖ * (‖c‖ + 1) + ‖a‖ * ‖b‖) * δ := by ring
    rw [hcoeff]
    have hCM : C * ((‖b‖ + 1) * (‖c‖ + 1) + ‖a‖ * (‖c‖ + 1) + ‖a‖ * ‖b‖) ≤ M := by
      dsimp only [M]; linarith
    exact mul_le_mul_of_nonneg_right hCM hδ.le
  have hMδ : M * δ < ε := by
    dsimp only [δ]
    have heq : M * (ε / (3 * M)) = ε / 3 := by field_simp [hM.ne']
    rw [heq]; linarith
  exact (hsub.trans hsum_le).trans_lt hMδ

private lemma tendsto_div_prod_trunc {n : ℕ} (hn : n ≤ 4)
    (v₁ v₂ v₃ : VecTorusSobolev n 1) :
    Tendsto (fun N : ℕ ↦
      ∑ k : Fin n, ⟪h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k),
        divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (finiteModeTruncVec N v₁ j))⟫_ℝ)
      atTop
      (𝓝 (∑ k : Fin n, ⟪h1ProdToL2 n hn (v₂ k) (v₃ k),
        divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j))⟫_ℝ)) := by
  have hprod_cont : Continuous fun p : TorusSobolev n 1 × TorusSobolev n 1 ↦
      h1ProdToL2 n hn p.1 p.2 := by
    rw [Metric.continuous_iff]
    obtain ⟨C, hC_pos, hC⟩ := norm_h1ProdToL2_le n hn
    intro p ε hε
    let R : ℝ := C * (‖p.1‖ + ‖p.2‖ + 1) + 1
    have hR : 0 < R := by positivity
    refine ⟨min 1 (ε / R), lt_min zero_lt_one (div_pos hε hR), fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hq1_dist : ‖q.1 - p.1‖ < min 1 (ε / R) := by simpa [dist_eq_norm] using hq.1
    have hq2_dist : ‖q.2 - p.2‖ < min 1 (ε / R) := by simpa [dist_eq_norm] using hq.2
    have hq2_norm : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
      calc ‖q.2‖ = ‖(q.2 - p.2) + p.2‖ := by rw [sub_add_cancel]
        _ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := norm_add_le _ _
        _ ≤ ‖p.2‖ + 1 := by linarith [lt_of_lt_of_le hq2_dist (min_le_left _ _)]
    have hsplit : h1ProdToL2 n hn q.1 q.2 - h1ProdToL2 n hn p.1 p.2 =
        h1ProdToL2 n hn (q.1 - p.1) q.2 + h1ProdToL2 n hn p.1 (q.2 - p.2) := by
      apply TorusSobolev.ext_coeff; intro ξ
      simp only [TorusSobolev.sub_coeff, TorusSobolev.add_coeff, h1ProdToL2_coeff]
      have hs1 := summable_conv_coeff_of_nonneg zero_le_one zero_le_one q.1 q.2 ξ
      have hs2 := summable_conv_coeff_of_nonneg zero_le_one zero_le_one p.1 p.2 ξ
      have hs3 := summable_conv_coeff_of_nonneg zero_le_one zero_le_one p.1 q.2 ξ
      have hha : (∑' m, (q.1.coeff (ξ - m) - p.1.coeff (ξ - m)) * q.2.coeff m) =
          (∑' m, q.1.coeff (ξ - m) * q.2.coeff m) -
            ∑' m, p.1.coeff (ξ - m) * q.2.coeff m := by
        rw [← hs1.tsum_sub hs3]; exact tsum_congr fun m ↦ _root_.sub_mul _ _ _
      have hhb : (∑' m, p.1.coeff (ξ - m) * (q.2.coeff m - p.2.coeff m)) =
          (∑' m, p.1.coeff (ξ - m) * q.2.coeff m) -
            ∑' m, p.1.coeff (ξ - m) * p.2.coeff m := by
        rw [← hs3.tsum_sub hs2]; exact tsum_congr fun m ↦ _root_.mul_sub _ _ _
      rw [hha, hhb]; ring
    rw [dist_eq_norm, hsplit]
    have hbound : ‖h1ProdToL2 n hn (q.1 - p.1) q.2 + h1ProdToL2 n hn p.1 (q.2 - p.2)‖ ≤
        C * ‖q.1 - p.1‖ * ‖q.2‖ + C * ‖p.1‖ * ‖q.2 - p.2‖ :=
      (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))
    have hlt1 : ‖q.1 - p.1‖ < ε / R := lt_of_lt_of_le hq1_dist (min_le_right _ _)
    have hlt2 : ‖q.2 - p.2‖ < ε / R := lt_of_lt_of_le hq2_dist (min_le_right _ _)
    have hle1 : C * ‖q.1 - p.1‖ * ‖q.2‖ ≤ C * (ε / R) * (‖p.2‖ + 1) := by gcongr
    have hle2 : C * ‖p.1‖ * ‖q.2 - p.2‖ ≤ C * ‖p.1‖ * (ε / R) := by gcongr
    have htot : C * (ε / R) * (‖p.2‖ + 1) + C * ‖p.1‖ * (ε / R) < ε := by
      have hrew : C * (ε / R) * (‖p.2‖ + 1) + C * ‖p.1‖ * (ε / R) =
          (C * (‖p.1‖ + ‖p.2‖ + 1)) * (ε / R) := by ring
      rw [hrew]
      have hCR : C * (‖p.1‖ + ‖p.2‖ + 1) < R := by dsimp only [R]; linarith
      calc
        C * (‖p.1‖ + ‖p.2‖ + 1) * (ε / R) < R * (ε / R) :=
          mul_lt_mul_of_pos_right hCR (div_pos hε hR)
        _ = ε := mul_div_cancel₀ _ hR.ne'
    exact (hbound.trans (add_le_add hle1 hle2)).trans_lt htot
  have ht_div : Tendsto (fun N ↦ divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm
      (finiteModeTruncVec N v₁ j))) atTop
      (𝓝 (divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j)))) :=
    (divOp n 0).continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun j ↦
        (sobolevCast (zero_add 1).symm).continuous.continuousAt.tendsto.comp
          (tendsto_truncModes (v₁ j)))
  have ht_term (k : Fin n) :
      Tendsto (fun N ↦ ⟪h1ProdToL2 n hn (finiteModeTruncVec N v₂ k) (finiteModeTruncVec N v₃ k),
        divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (finiteModeTruncVec N v₁ j))⟫_ℝ)
        atTop
        (𝓝 ⟪h1ProdToL2 n hn (v₂ k) (v₃ k),
          divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j))⟫_ℝ) :=
    (hprod_cont.continuousAt.tendsto.comp
      ((tendsto_truncModes (v₂ k)).prodMk_nhds (tendsto_truncModes (v₃ k)))).inner ht_div
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (ht_term k).add ih

/-- **Section 6 integration-by-parts identity (`\eqref{eq:mik54}`)** for `n ≤ 4` on
`\mathbf{H}^1_#`:
`⟨(v₁ · ∇) v₂, v₃⟩_{𝕋} = -⟨(v₁ · ∇) v₃, v₂⟩_{𝕋} - ⟨(div v₁) v₃, v₂⟩_{𝕋}`. -/
theorem convH1Trilin_skew (n : ℕ) (hn : n ≤ 4)
    (v₁ v₂ v₃ : VecTorusSobolev n 1) :
    convH1Trilin n hn v₁ v₂ v₃ =
      -(convH1Trilin n hn v₁ v₃ v₂) -
        ∑ k : Fin n, ⟪h1ProdToL2 n hn (v₂ k) (v₃ k),
          divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j))⟫_ℝ := by
  have ht_lhs := tendsto_convH1Trilin_trunc hn v₁ v₂ v₃
  have ht_rhs1 := (tendsto_convH1Trilin_trunc hn v₁ v₃ v₂).neg
  have ht_rhs2 := tendsto_div_prod_trunc hn v₁ v₂ v₃
  have ht_rhs := (ht_rhs1.sub ht_rhs2).congr fun N ↦
    (convH1Trilin_finiteMode_skew hn N v₁ v₂ v₃).symm
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- **Section 6 skew-symmetry identity** for `n ≤ 4` on `\mathbf{H}^1_{#\sigma} × (\mathbf{H}^1_#)²`
(without mean-zero restrictions): `⟨(v₁ · ∇) v₂, v₃⟩_{𝕋} = -⟨(v₁ · ∇) v₃, v₂⟩_{𝕋}`. -/
theorem convH1Trilin_skew_divFree (n : ℕ) (hn : n ≤ 4)
    (v₁ v₂ v₃ : VecTorusSobolev n 1)
    (hdiv : divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j)) = 0) :
    convH1Trilin n hn v₁ v₂ v₃ = -(convH1Trilin n hn v₁ v₃ v₂) := by
  rw [convH1Trilin_skew n hn v₁ v₂ v₃, hdiv]
  simp

/-- **Section 6 energy-vanishing identity (`\eqref{eq:mik55}`)** for `n ≤ 4` on
`\mathbf{H}^1_{#\sigma} × \mathbf{H}^1_#` (without mean-zero restrictions):
`⟨(v₁ · ∇) v₂, v₂⟩_{𝕋} = 0`. -/
theorem convH1Trilin_self_eq_zero (n : ℕ) (hn : n ≤ 4)
    (v₁ v₂ : VecTorusSobolev n 1)
    (hdiv : divOp n 0 (fun j ↦ sobolevCast (zero_add 1).symm (v₁ j)) = 0) :
    convH1Trilin n hn v₁ v₂ v₂ = 0 := by
  have h := convH1Trilin_skew_divFree n hn v₁ v₂ v₂ hdiv
  linarith

/-- Compatibility between `convH1Op` (in `\dot{\mathbf{H}}^{-1}_#`) and `convH1Trilin` on
divergence-free fields `w ∈ \dot{\mathbf{H}}^1_{#\sigma}`:
`⟨convH1Op n hn w, v₃⟩_{𝕋} = convH1Trilin n (by omega) w.1 w.1 v₃`. -/
theorem vecTorusPairing_convH1Op_eq (n : ℕ) (hn : n = 2 ∨ n = 3)
    (w : DivFreeTorusSobolev n 1) (v₃ : VecTorusSobolev n 1) :
    vecTorusPairing (-1) (fun k ↦ (convH1Op n hn w k : TorusSobolev n (-1)))
        (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (v₃ k)) =
      convH1Trilin n (by omega) (fun j ↦ (w.1 j : TorusSobolev n 1))
        (fun j ↦ (w.1 j : TorusSobolev n 1)) v₃ := by
  let hn4 : n ≤ 4 := by omega
  have hfin (N : ℕ) :
      vecTorusPairing (-1)
          (fun k ↦ (convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)))
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ))
            (finiteModeTruncVec N v₃ k)) =
        convH1Trilin n hn4 (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1))
          (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1)) (finiteModeTruncVec N v₃) := by
    let S : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hmem_S : ∀ ξ : Fin n → ℤ, (∀ j : Fin n, |ξ j| ≤ (N : ℤ)) ↔ ξ ∈ S := fun ξ ↦ by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
    have hcoeff_out_w : ∀ (j : Fin n) {ξ : Fin n → ℤ},
        ξ ∉ S → ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff ξ = 0 := fun j ξ hξ ↦ by
      simp only [divFreeTrunc, truncModes_coeff, hmem_S, hξ, ↓reduceIte]
    have hcoeff_out_v3 : ∀ (k : Fin n) {ξ : Fin n → ℤ},
        ξ ∉ S → (finiteModeTruncVec N v₃ k).coeff ξ = 0 := fun k ξ hξ ↦ by
      simp only [finiteModeTruncVec, truncModes_coeff, hmem_S, hξ, ↓reduceIte]
    have h1 : HasSum (fun ξ : Fin n → ℤ ↦ ∑ k : Fin n,
        (star ((convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)).coeff ξ) *
          (finiteModeTruncVec N v₃ k).coeff ξ).re)
        (vecTorusPairing (-1)
          (fun k ↦ (convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)))
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ))
            (finiteModeTruncVec N v₃ k))) := by
      rw [vecTorusPairing_apply]
      refine hasSum_sum fun k _ ↦ ?_
      exact (hasSum_torusPairing (-1) _ _).congr_fun fun ξ ↦ by simp [sobolevCast_coeff]
    have h2 := convH1Trilin_hasSum n hn4
      (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1))
      (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1))
      (finiteModeTruncVec N v₃)
    have hsum1 :
        vecTorusPairing (-1)
            (fun k ↦ (convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)))
            (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ))
              (finiteModeTruncVec N v₃ k)) =
          ∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re := by
      have hsupp : ∀ ξ ∉ S, (∑ k : Fin n,
          (star ((convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)).coeff ξ) *
            (finiteModeTruncVec N v₃ k).coeff ξ).re) = 0 := fun ξ hξ ↦ by
        simp [hcoeff_out_v3 _ hξ]
      rw [← h1.tsum_eq, tsum_eq_sum hsupp]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp_rw [convH1Op_coeff]
      have hm_eq (k j : Fin n) :
          (∑' m, ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) =
            ∑ m ∈ S, ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m :=
        tsum_eq_sum fun m hm ↦ by simp [hcoeff_out_w k hm]
      simp_rw [hm_eq, Finset.mul_sum, star_sum, Finset.sum_mul, Complex.re_sum]
      have hsw (k : Fin n) :
          (∑ j : Fin n, ∑ m ∈ S,
            (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m)) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re) =
          ∑ m ∈ S, ∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m)) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re :=
        Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          congr 1; congr 1; congr 1; ring
    have hsum2 :
        convH1Trilin n hn4 (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1))
            (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1)) (finiteModeTruncVec N v₃) =
          ∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
            (star (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                (finiteModeTruncVec N v₃ k).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff ξ)).re := by
      have hsupp : ∀ ξ ∉ S, (∑ k : Fin n, ∑ j : Fin n,
          (star (∑' m, ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              (finiteModeTruncVec N v₃ k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff ξ)).re) = 0 := fun ξ hξ ↦ by
        simp [hcoeff_out_w _ hξ]
      rw [← h2.tsum_eq, tsum_eq_sum hsupp]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hm_eq (k j : Fin n) :
          (∑' m, ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              (finiteModeTruncVec N v₃ k).coeff m) =
            ∑ m ∈ S, ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              (finiteModeTruncVec N v₃ k).coeff m :=
        tsum_eq_sum fun m hm ↦ by simp [hcoeff_out_v3 k hm]
      simp_rw [hm_eq, star_sum, Finset.sum_mul, Complex.re_sum]
      have hsw (k : Fin n) :
          (∑ j : Fin n, ∑ m ∈ S,
            (star (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                (finiteModeTruncVec N v₃ k).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff ξ)).re) =
          ∑ m ∈ S, ∑ j : Fin n,
            (star (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                (finiteModeTruncVec N v₃ k).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff ξ)).re :=
        Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
    have hdiv_zero (ξ m : Fin n → ℤ) (k : Fin n) :
        (∑ j : Fin n,
          (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
            (finiteModeTruncVec N v₃ k).coeff ξ).re) =
        ∑ j : Fin n,
          (star ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
              ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
            (finiteModeTruncVec N v₃ k).coeff ξ).re := by
      have hdiff :
          (∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re) -
          (∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
                ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hsub_c :
            (∑ j : Fin n,
              ((star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                  ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                  ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
                (finiteModeTruncVec N v₃ k).coeff ξ) -
               (star ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
                  ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                  ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
                (finiteModeTruncVec N v₃ k).coeff ξ)).re) = 0 := by
          rw [← Complex.re_sum]
          have hfac :
              (∑ j : Fin n,
                ((star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                    ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                    ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
                  (finiteModeTruncVec N v₃ k).coeff ξ) -
                 (star ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
                    ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                    ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
                  (finiteModeTruncVec N v₃ k).coeff ξ))) =
                star (∑ j : Fin n, ((ξ - m) j : ℂ) *
                  ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m)) *
                  star ((2 * Real.pi : ℂ) * Complex.I *
                    ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
                  (finiteModeTruncVec N v₃ k).coeff ξ := by
            rw [star_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Pi.sub_apply, Int.cast_sub, map_sub, map_mul, Complex.star_def,
              Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_intCast]
            ring
          rw [hfac, (mem_divFreeSubmodule.1 (divFreeTrunc N w).2) (ξ - m), star_zero,
            MulZeroClass.zero_mul, MulZeroClass.zero_mul, Complex.zero_re]
        simpa only [Complex.sub_re] using hsub_c
      exact sub_eq_zero.1 hdiff
    have hpt_eq :
        (∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
          (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
            (finiteModeTruncVec N v₃ k).coeff ξ).re) =
        ∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
          (star (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
              (finiteModeTruncVec N v₃ k).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
              ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff ξ)).re := by
      have hstep :
          (∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
                ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re) =
          ∑ ξ ∈ S, ∑ m ∈ S, ∑ k : Fin n, ∑ j : Fin n,
            (star ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
                ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ - m) *
                ((divFreeTrunc N w).1 k : TorusSobolev n 1).coeff m) *
              (finiteModeTruncVec N v₃ k).coeff ξ).re :=
        Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun k _ ↦ hdiv_zero ξ m k
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ' _ ↦ Finset.sum_congr rfl fun m' _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hreal : ∀ z : ℂ, z.re = (star z).re := fun z ↦ by
        simp only [Complex.star_def, Complex.conj_re]
      conv_rhs => rw [hreal _]
      congr 1
      have hcw : star (((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (m' - ξ')) =
          ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (ξ' - m') := by
        rw [TorusSobolev.coeff_def, ← ((divFreeTrunc N w).1 j : TorusSobolev n 1).conj_coeff]
        change ((divFreeTrunc N w).1 j : TorusSobolev n 1).coeff (-(m' - ξ')) = _
        congr 1; abel
      simp only [star_mul', star_star]
      rw [hcw]
      ring
    exact (hsum1.trans hpt_eq).trans hsum2.symm
  have ht_lhs :
      Tendsto (fun N ↦ vecTorusPairing (-1)
          (fun k ↦ (convH1Op n hn (divFreeTrunc N w) k : TorusSobolev n (-1)))
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (finiteModeTruncVec N v₃ k)))
        atTop
        (𝓝 (vecTorusPairing (-1) (fun k ↦ (convH1Op n hn w k : TorusSobolev n (-1)))
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (v₃ k)))) := by
    have hcont_pair : Continuous fun p : MeanZeroVecTorusSobolev n (-1) × VecTorusSobolev n 1 ↦
        vecTorusPairing (-1) (fun k ↦ (p.1 k : TorusSobolev n (-1)))
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (p.2 k)) := by
      have hf1 : Continuous fun u : MeanZeroVecTorusSobolev n (-1) ↦
          (fun k ↦ (u k : TorusSobolev n (-1))) :=
        continuous_pi fun k ↦ continuous_subtype_val.comp (continuous_apply k)
      have hf2 : Continuous fun v : VecTorusSobolev n 1 ↦
          (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (v k)) :=
        continuous_pi fun k ↦ (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ))).continuous.comp
          (continuous_apply k)
      exact (vecTorusPairing (-1)).continuous₂.comp
        ((hf1.comp continuous_fst).prodMk (hf2.comp continuous_snd))
    have ht1 : Tendsto (fun N ↦ convH1Op n hn (divFreeTrunc N w)) atTop
        (𝓝 (convH1Op n hn w)) :=
      (continuous_convH1Op n hn).continuousAt.tendsto.comp (tendsto_divFreeTrunc w)
    exact hcont_pair.continuousAt.tendsto.comp (ht1.prodMk_nhds (tendsto_finiteModeTruncVec v₃))
  have ht_rhs :
      Tendsto (fun N ↦ convH1Trilin n hn4 (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1))
          (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1)) (finiteModeTruncVec N v₃))
        atTop
        (𝓝 (convH1Trilin n hn4 (fun j ↦ (w.1 j : TorusSobolev n 1))
          (fun j ↦ (w.1 j : TorusSobolev n 1)) v₃)) := by
    have hdiv_trunc_eq (N : ℕ) :
        (fun j ↦ ((divFreeTrunc N w).1 j : TorusSobolev n 1)) =
          finiteModeTruncVec N (fun j ↦ (w.1 j : TorusSobolev n 1)) := by
      funext j; apply TorusSobolev.ext_coeff; intro ξ; rfl
    simp_rw [hdiv_trunc_eq]
    exact tendsto_convH1Trilin_trunc hn4 (fun j ↦ (w.1 j : TorusSobolev n 1))
      (fun j ↦ (w.1 j : TorusSobolev n 1)) v₃
  exact tendsto_nhds_unique (ht_lhs.congr fun N ↦ hfin N) ht_rhs

/-- **Section 6 energy-vanishing identity (`\eqref{eq:mik55}`)** for `n ∈ {2, 3}` on
`\dot{\mathbf{H}}^1_{#\sigma}`: `⟨B(w), w⟩_{𝕋} = 0`. -/
theorem convH1Op_pairing_self_eq_zero (n : ℕ) (hn : n = 2 ∨ n = 3)
    (w : DivFreeTorusSobolev n 1) :
    vecTorusPairing (-1) (fun k ↦ (convH1Op n hn w k : TorusSobolev n (-1)))
      (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ))
        (w.1 k : TorusSobolev n 1)) = 0 := by
  rw [vecTorusPairing_convH1Op_eq n hn w (fun k ↦ (w.1 k : TorusSobolev n 1))]
  refine convH1Trilin_self_eq_zero n (by omega) _ _ ?_
  apply TorusSobolev.ext_coeff; intro ξ
  simp only [divOp_coeff, sobolevCast_coeff, TorusSobolev.zero_coeff]
  have hsum : (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        (w.1 j : TorusSobolev n 1).coeff ξ) =
      ((2 * Real.pi : ℂ) * Complex.I) *
        ∑ j : Fin n, (ξ j : ℂ) * (w.1 j : TorusSobolev n 1).coeff ξ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, (mem_divFreeSubmodule.1 w.2) ξ, MulZeroClass.mul_zero]

end TrilinearSkew

end Papers.arxiv_2111_04170
