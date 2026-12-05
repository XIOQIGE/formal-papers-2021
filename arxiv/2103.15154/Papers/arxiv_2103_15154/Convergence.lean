module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v1), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_15154.Alg1Convergence
public import Papers.arxiv_2103_15154.Alg2FixedZeta
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sequential Consensus Convergence of Algorithm 2

Formalizes the sequential penalty-continuation convergence of Algorithm 2 (Section VI-A),
building on `Alg1Convergence` and `Alg2FixedZeta`:
1. doubling penalty schedule `alg2DoublingZeta` (`ζ_t = 10^{-3} * 2^t → ∞`);
2. uniform Lipschitz / residual bounds along bounded trajectories;
3. sequential consensus theorem (`alg2_bounded_consensus_of_tendsto`) proving vanishing splitting
   residual, vanishing penalty term, and vanishing objective gap `q - f` as `ζ_t → ∞`;
4. non-degenerate `M = N = K = 2` witness with non-zero self-interference and linearly
   independent RIS-user channels (`exists_alg2_bounded_consensus_witness`).

## Main declarations

* `alg2DoublingZeta`, `alg2DoublingZeta_pos`, `alg2DoublingZeta_succ`,
  `tendsto_alg2DoublingZeta_atTop`
* `alg2_bounded_consensus_of_tendsto`, `exists_alg2_bounded_consensus_witness`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v1`):
* Section VI-A: Algorithm 2 large-`ζ` consensus with increasing penalty
  schedule (`alg2DoublingZeta`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped Topology ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-- Algorithm 2 doubling penalty schedule `ζ_t = 10^{-3} * 2^t`. -/
def alg2DoublingZeta (t : ℕ) : ℝ :=
  (1e-3 : ℝ) * (2 : ℝ) ^ t

lemma alg2DoublingZeta_def :
    alg2DoublingZeta = fun t : ℕ ↦ (1e-3 : ℝ) * (2 : ℝ) ^ t := by rfl

@[simp] lemma alg2DoublingZeta_apply (t : ℕ) :
    alg2DoublingZeta t = (1e-3 : ℝ) * (2 : ℝ) ^ t := by rfl

lemma alg2DoublingZeta_pos (t : ℕ) : 0 < alg2DoublingZeta t := by
  rw [alg2DoublingZeta_apply]
  positivity

lemma alg2DoublingZeta_succ (t : ℕ) :
    alg2DoublingZeta (t + 1) = 2 * alg2DoublingZeta t := by
  rw [alg2DoublingZeta_apply, alg2DoublingZeta_apply]
  ring

/-- Doubling penalty schedule `ζ_t = 10^{-3} * 2^t` diverges to `∞`. -/
theorem tendsto_alg2DoublingZeta_atTop : Tendsto alg2DoublingZeta atTop atTop := by
  rw [alg2DoublingZeta_def]
  exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private lemma tendsto_pen_and_vecNormSq_of_sq_bound {α : Type*} {l : Filter α} {N : ℕ}
    (C : ℝ) {ζ : α → ℝ} (hζ_pos : ∀ᶠ a in l, 0 < ζ a) (hζ_top : Tendsto ζ l atTop)
    {u v : α → Fin N → ℂ}
    (hbd : ∀ᶠ a in l, (ζ a) ^ 2 * vecNormSq (u a - v a) ≤ C) :
    Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) ∧
      Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
  have hpen : Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ_top : Tendsto (fun a ↦ C / ζ a) l (𝓝 0))
      (hζ_pos.mono fun _ ha ↦ mul_nonneg ha.le (vecNormSq_nonneg _)) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ ha]
    nlinarith
  have hsq : Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
    have hζ2 : Tendsto (fun a ↦ (ζ a) ^ 2) l atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hζ_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ2 : Tendsto (fun a ↦ C / (ζ a) ^ 2) l (𝓝 0))
      (Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ (pow_pos ha 2), mul_comm]
    exact hba
  exact ⟨hpen, hsq⟩

private lemma siMatrixHk_mulVec_norm_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) {R : ℝ} (hR : 0 ≤ R) {φ : Fin sys.N → ℂ}
    (hφ : ∀ i, ‖φ i‖ ≤ R) (k : Fin sys.K) (i : Fin sys.N) :
    ‖((siMatrixHk sys H k)ᴴ *ᵥ φ) i‖ ≤
      (∑ k' : Fin sys.K, ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k' j i'‖) * R := by
  let M : ℝ := ∑ k' : Fin sys.K, ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k' j i'‖
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ j : Fin sys.N, ‖star (siMatrixHk sys H k j i) * φ j‖ ≤
      (∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hφ j) (norm_nonneg _)
  have hsumk : ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖ ≤ M := by
    have hi : ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖ ≤
        ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖ :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hk : ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖ ≤ M :=
      Finset.single_le_sum (f := fun k' ↦ ∑ i' : Fin sys.N, ∑ j : Fin sys.N,
          ‖siMatrixHk sys H k' j i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ k)
    exact hi.trans hk
  exact hterm.trans (mul_le_mul_of_nonneg_right hsumk hR)

private lemma siBilinCostF_sub_siCostF_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) {R : ℝ} (hR : 0 ≤ R)
    {u v : Fin sys.N → ℂ} (hu : ∀ i, ‖u i‖ ≤ R) :
    let L : ℝ :=
      (∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖) * R
    let B₀ : ℝ := R + L * R + ∑ i : Fin sys.N, ‖ψOpt i‖
    |siBilinCostF sys H ψOpt u v - siCostF sys H ψOpt u| ≤
      L ^ 2 * vecNormSq (v - u) +
        2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
  intro L B₀
  have hL : 0 ≤ L := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR
  have hB₀ : 0 ≤ B₀ := add_nonneg (add_nonneg hR (mul_nonneg hL hR))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hHk (k : Fin sys.K) (i : Fin sys.N) : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L :=
    siMatrixHk_mulVec_norm_le sys H hR hu k i
  by_cases hK : sys.K = 0
  · have hzero : siBilinCostF sys H ψOpt u v = 0 := by rw [siBilinCostF_apply]; simp [hK]
    have hzero' : siCostF sys H ψOpt u = 0 := by rw [siCostF_apply]; simp [hK]
    rw [hzero, hzero', sub_self, abs_zero]
    have := vecNormSq_nonneg (v - u)
    positivity
  · have hK_pos : (0 : ℝ) < sys.K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [← siBilinCostF_diag sys H ψOpt u, siBilinCostF_apply, siBilinCostF_apply,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (div_pos one_pos hK_pos)]
    have huser (k : Fin sys.K) :
        |vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
          vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt)| ≤
          L ^ 2 * vecNormSq (v - u) +
            2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
      let a := u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt
      let b := u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt
      change |vecNormSq a - vecNormSq b| ≤ _
      rw [vecNormSq_apply, vecNormSq_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcoord (i : Fin sys.N) : |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤
          L ^ 2 * ‖(v - u) i‖ ^ 2 + 2 * L * B₀ * ‖(v - u) i‖ := by
        have hdiff : ‖a i - b i‖ ≤ L * ‖(v - u) i‖ := by
          have hd : a i - b i = ((siMatrixHk sys H k)ᴴ *ᵥ u) i * (v - u) i := by
            simp only [a, b, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
            ring
          rw [hd, norm_mul]
          exact mul_le_mul_of_nonneg_right (hHk k i) (norm_nonneg _)
        have hb : ‖b i‖ ≤ B₀ := by
          simp only [b, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
          have hψ : ‖ψOpt i‖ ≤ ∑ i' : Fin sys.N, ‖ψOpt i'‖ :=
            Finset.single_le_sum (f := fun i' ↦ ‖ψOpt i'‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)
          have hprod : ‖u i * ((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L * R := by
            rw [norm_mul, mul_comm]
            exact mul_le_mul (hHk k i) (hu i) (norm_nonneg _) hL
          exact (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (hu i) hprod)) hψ)
        have hsq : |‖a i‖ ^ 2 - ‖b i‖ ^ 2| = |‖a i‖ - ‖b i‖| * (‖a i‖ + ‖b i‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm]
        have hrev : |‖a i‖ - ‖b i‖| ≤ L * ‖(v - u) i‖ :=
          (abs_norm_sub_norm_le _ _).trans hdiff
        have hsum_ab : ‖a i‖ + ‖b i‖ ≤ L * ‖(v - u) i‖ + 2 * B₀ := by
          have ha : ‖a i‖ ≤ ‖a i - b i‖ + ‖b i‖ := by
            simpa [sub_add_cancel] using norm_add_le (a i - b i) (b i)
          linarith
        have hmul : |‖a i‖ - ‖b i‖| * (‖a i‖ + ‖b i‖) ≤
            (L * ‖(v - u) i‖) * (L * ‖(v - u) i‖ + 2 * B₀) :=
          mul_le_mul hrev hsum_ab (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hL (norm_nonneg _))
        rw [hsq]
        linarith [show (L * ‖(v - u) i‖) * (L * ‖(v - u) i‖ + 2 * B₀) =
          L ^ 2 * ‖(v - u) i‖ ^ 2 + 2 * L * B₀ * ‖(v - u) i‖ by ring]
      have hsum_i : ∑ i : Fin sys.N, |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤
          L ^ 2 * vecNormSq (v - u) + 2 * L * B₀ * ∑ i : Fin sys.N, ‖(v - u) i‖ := by
        refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vecNormSq_apply]
      have hcs : ∑ i : Fin sys.N, ‖(v - u) i‖ ≤
          Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
        have hcs2 : (∑ i : Fin sys.N, (1 : ℝ) * ‖(v - u) i‖) ^ 2 ≤
            (∑ _i : Fin sys.N, (1 : ℝ) ^ 2) * ∑ i : Fin sys.N, ‖(v - u) i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one, ← vecNormSq_apply] at hcs2
        exact Real.le_sqrt_of_sq_le hcs2
      have h2LB : 0 ≤ 2 * L * B₀ := by positivity
      exact hsum_i.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs h2LB))
    have hsum_le : |∑ k : Fin sys.K,
        (vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
          vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt))| ≤
        (sys.K : ℝ) * (L ^ 2 * vecNormSq (v - u) +
          2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k : Fin sys.K, |vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
            vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt)|
            ≤ ∑ _k : Fin sys.K, (L ^ 2 * vecNormSq (v - u) +
                2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u))) :=
              Finset.sum_le_sum fun k _ ↦ huser k
        _ = (sys.K : ℝ) * _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc
      1 / (sys.K : ℝ) * |∑ k : Fin sys.K,
          (vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
            vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt))|
          ≤ 1 / (sys.K : ℝ) * ((sys.K : ℝ) * (L ^ 2 * vecNormSq (v - u) +
              2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = L ^ 2 * vecNormSq (v - u) +
            2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
          field_simp [hK_pos.ne']

private lemma vecNormSq_siPhiPrimeConsensusResidual_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {R : ℝ} (hR : 0 ≤ R) {u : Fin sys.N → ℂ} (hu : ∀ i, ‖u i‖ ≤ R) :
    let M : ℝ := ∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖
    let L : ℝ := M * R
    let D : ℝ := ∑ i : Fin sys.N, ‖ψOpt i‖ + R + L * R
    vecNormSq (siPhiPrimeConsensusResidual sys H ψOpt u) ≤ (sys.N : ℝ) * (L * D) ^ 2 := by
  intro M L D
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL : 0 ≤ L := mul_nonneg hM hR
  have hD : 0 ≤ D := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR)
    (mul_nonneg hL hR)
  have hHk (k : Fin sys.K) (i : Fin sys.N) : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L :=
    siMatrixHk_mulVec_norm_le sys H hR hu k i
  have hv_le (k : Fin sys.K) (i : Fin sys.N) :
      ‖(ψOpt - u - siMatD sys H u k *ᵥ u) i‖ ≤ D := by
    simp only [Pi.sub_apply, siMatD_apply, Matrix.mulVec_diagonal]
    have h1a : ‖ψOpt i - u i‖ ≤ ‖ψOpt i‖ + ‖u i‖ := norm_sub_le _ _
    have h1b : ‖ψOpt i - u i - ((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ ≤
        ‖ψOpt i - u i‖ + ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ := norm_sub_le _ _
    have h2 : ‖ψOpt i‖ ≤ ∑ i' : Fin sys.N, ‖ψOpt i'‖ :=
      Finset.single_le_sum (f := fun i' ↦ ‖ψOpt i'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h4 : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ ≤ L * R := by
      rw [norm_mul]
      exact mul_le_mul (hHk k i) (hu i) (norm_nonneg _) hL
    linarith [hu i]
  have hcoord (i : Fin sys.N) : ‖siPhiPrimeConsensusResidual sys H ψOpt u i‖ ≤ L * D := by
    rw [siPhiPrimeConsensusResidual_apply]
    by_cases hK : sys.K = 0
    · have hzero : siPhiPrimeConsensusResidual sys H ψOpt u i = 0 := by
        rw [siPhiPrimeConsensusResidual_apply]
        simp [hK]
      rw [← siPhiPrimeConsensusResidual_apply, hzero, norm_zero]
      exact mul_nonneg hL hD
    · have hK_pos : (0 : ℝ) < sys.K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have hterm (k : Fin sys.K) :
          ‖((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖ ≤ L * D := by
        have hvk : ‖(ψOpt - u - siMatD sys H u k *ᵥ u) i‖ ≤ D := hv_le k i
        rw [siMatD_apply, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal,
          Pi.star_apply, norm_mul, norm_star]
        rw [siMatD_apply] at hvk
        exact mul_le_mul (hHk k i) hvk (norm_nonneg _) hL
      have hsum :
          ‖∑ k : Fin sys.K,
              ((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖ ≤
            (sys.K : ℝ) * (L * D) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ k : Fin sys.K,
              ‖((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖
              ≤ ∑ _k : Fin sys.K, L * D := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (sys.K : ℝ) * (L * D) := by simp
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
      calc
        1 / (sys.K : ℝ) *
            ‖∑ k : Fin sys.K, ((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖
            ≤ 1 / (sys.K : ℝ) * ((sys.K : ℝ) * (L * D)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = L * D := by field_simp [hK_pos.ne']
  rw [vecNormSq_apply]
  have hLD : 0 ≤ L * D := mul_nonneg hL hD
  calc
    ∑ i : Fin sys.N, ‖siPhiPrimeConsensusResidual sys H ψOpt u i‖ ^ 2
        ≤ ∑ _i : Fin sys.N, (L * D) ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (siPhiPrimeConsensusResidual sys H ψOpt u i)])
            (hcoord i)
    _ = (sys.N : ℝ) * (L * D) ^ 2 := by simp

/-- **Algorithm 2 sequential consensus theorem**: for any penalty schedule
`ζ t → ∞` with `0 < ζ t` (e.g. `alg2DoublingZeta`) and alternating updates that remain
bounded, the splitting residual `‖(φ')^{t+1} - φ^{t+1}‖^2`, penalty term
`ζ_t ‖(φ')^{t+1} - φ^{t+1}‖^2`, and objective gap `q(ζ_t, φ^{t+1}, (φ')^{t+1}) - f(φ^{t+1})`
all vanish as `t → ∞`. -/
theorem alg2_bounded_consensus_of_tendsto (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ t, 0 < ζ t) (hζ_top : Tendsto ζ atTop atTop)
    {φ φ' : ℕ → Fin sys.N → ℂ}
    (hstep_phi' : ∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (ζ t) (φ (t + 1)))
    (hbdd : ∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R) :
    Tendsto (fun t ↦ vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ζ t * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
  by_cases hN : sys.N = 0
  · have hzero : ∀ t, vecNormSq (φ' (t + 1) - φ (t + 1)) = 0 := fun t ↦ by
      rw [vecNormSq_apply]
      simp [hN]
    have hcost : ∀ t, siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1)) = 0 := fun t ↦ by
      have hph : φ' (t + 1) = φ (t + 1) := funext fun i ↦ Fin.elim0 (hN ▸ i)
      rw [hph, siPenalizedCostQ_diag, sub_self]
    simp_rw [hzero, mul_zero, hcost]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  · rcases hbdd with ⟨R, hR⟩
    have hR_nonneg : 0 ≤ R :=
      (norm_nonneg (φ 0 ⟨0, Nat.pos_of_ne_zero hN⟩)).trans (hR 0 _)
    let M : ℝ := ∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖
    let L : ℝ := M * R
    let D : ℝ := ∑ i : Fin sys.N, ‖ψOpt i‖ + R + L * R
    let C : ℝ := (sys.N : ℝ) * (L * D) ^ 2
    have hC_bound (t : ℕ) :
        (ζ t) ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1)) ≤ C := by
      rw [hstep_phi' t]
      exact (sq_penalty_mul_vecNormSq_siPhiPrimeUpdate_le sys H ψOpt (hζ_pos t)
        (φ (t + 1))).trans (vecNormSq_siPhiPrimeConsensusResidual_le sys H ψOpt hR_nonneg
        (hR (t + 1)))
    have ⟨hpen, hsq⟩ := tendsto_pen_and_vecNormSq_of_sq_bound C (Eventually.of_forall hζ_pos) hζ_top
      (Eventually.of_forall hC_bound)
    have hbilin : Tendsto (fun t ↦ siBilinCostF sys H ψOpt (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
      let B₀ : ℝ := R + L * R + ∑ i : Fin sys.N, ‖ψOpt i‖
      have hlim_env : Tendsto (fun t ↦ L ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1)) +
          2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ L ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) := by
          simpa only [mul_zero] using hsq.const_mul (L ^ 2)
        have h2 : Tendsto (fun t ↦ 2 * L * B₀ *
            Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1)))) atTop (𝓝 0) := by
          have hs : Tendsto (fun t ↦ Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1))))
              atTop (𝓝 (Real.sqrt ((sys.N : ℝ) * 0))) :=
            (hsq.const_mul (sys.N : ℝ)).sqrt
          rw [mul_zero, Real.sqrt_zero] at hs
          simpa only [mul_zero] using hs.const_mul (2 * L * B₀)
        simpa only [add_zero] using h1.add h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_env
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      exact siBilinCostF_sub_siCostF_le sys H ψOpt hR_nonneg (hR (t + 1))
    have hgap : Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
      have heq : ∀ t, siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
          siCostF sys H ψOpt (φ (t + 1)) =
          (siBilinCostF sys H ψOpt (φ (t + 1)) (φ' (t + 1)) - siCostF sys H ψOpt (φ (t + 1))) +
            ζ t * vecNormSq (φ' (t + 1) - φ (t + 1)) := fun t ↦ by
        rw [siPenalizedCostQ_apply]
        ring
      simp_rw [heq]
      simpa only [add_zero] using hbilin.add hpen
    exact ⟨hsq, hpen, hgap⟩

/-- Joint non-vacuity witness for Algorithm 2 fixed-`ζ` and sequential consensus on a
non-degenerate `M = N = K = 2` system with non-zero self-interference `H = (1/2) I_2` and linearly
independent RIS-user channels: `φ₀ = (1, 1)` attains `siCostF = 0` and stays invariant under
`siPhiUpdate` and `siPhiPrimeUpdate` for every `ζ > 0`, realizing
`alg2_bounded_consensus_of_tendsto` along `alg2DoublingZeta`. -/
theorem exists_alg2_bounded_consensus_witness :
    ∃ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (ψOpt : Fin sys.N → ℂ) (φ φ' : ℕ → Fin sys.N → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      H ≠ 0 ∧ (∀ k n, sys.f k n ≠ 0) ∧
      (∀ ζ : ℝ, 0 < ζ →
        siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1)) ∧
      siCostF sys H ψOpt (fun _ ↦ 1) = 0 ∧
      (∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t)) ∧
      (∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1))) ∧
      (∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R) ∧
      Tendsto (fun t ↦ vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ alg2DoublingZeta t * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (alg2DoublingZeta t)
          (φ (t + 1)) (φ' (t + 1)) - siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
  let sys : ActiveRISSystem :=
    { M := 2, N := 2, K := 2, G := 1,
      h := fun k m ↦ if k = m then 1 else 0,
      f := fun k n ↦ if k = 0 then 1 else if n = 0 then 1 else -1,
      σsq := 1, σvsq := 1, P_bs_max := 1, P_a_max := 1,
      hσsq := one_pos, hσvsq := one_pos, hP_bs := one_pos, hP_a := one_pos }
  let H : Matrix (Fin sys.N) (Fin sys.N) ℂ := (1 / 2 : ℂ) • 1
  let ψOpt : Fin sys.N → ℂ := fun _ ↦ 3 / 2
  have hH_ne : H ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦ M 0 0) h0
    simp [H] at h00
  have hf_ne : ∀ k n, sys.f k n ≠ 0 := by
    intro k n
    fin_cases k <;> fin_cases n <;> simp [sys]
  have hupd : ∀ ζ : ℝ, 0 < ζ →
      siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    intro ζ hζ
    have hden1 : (9 / 4 + ζ : ℝ) ≠ 0 := by linarith
    have hden2 : (1 / 4 + ζ : ℝ) ≠ 0 := by linarith
    have hmatB : siPhiMatrix sys H ζ (fun _ ↦ 1) = ((9 / 4 + ζ : ℝ) : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiMatrix_apply, siMatB_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring
    have hinvB : (siPhiMatrix sys H ζ (fun _ ↦ 1))⁻¹ = ((9 / 4 + ζ : ℝ)⁻¹ : ℂ) • 1 := by
      rw [hmatB]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hden1,
        Complex.ofReal_one, one_smul]
    have hphi : siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
      funext i
      rw [siPhiUpdate_apply, hinvB, siPhiRHS_apply]
      fin_cases i <;>
        simp [sys, H, ψOpt, siMatB_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        · norm_cast
          field_simp [hden1]
          ring
    have hmatD : siPhiPrimeMatrix sys H ζ (fun _ ↦ 1) = ((1 / 4 + ζ : ℝ) : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiPrimeMatrix_apply, siMatD_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;>
        ring
    have hinvD : (siPhiPrimeMatrix sys H ζ (fun _ ↦ 1))⁻¹ = ((1 / 4 + ζ : ℝ)⁻¹ : ℂ) • 1 := by
      rw [hmatD]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hden2,
        Complex.ofReal_one, one_smul]
    have hphiprime : siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
      funext i
      rw [siPhiPrimeUpdate_apply, hinvD, siPhiPrimeRHS_apply]
      fin_cases i <;>
        simp [sys, H, ψOpt, siMatD_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        · norm_cast
          field_simp [hden2]
          ring
    exact ⟨hphi, hphiprime⟩
  have hcost : siCostF sys H ψOpt (fun _ ↦ 1) = 0 := by
    simp [sys, H, ψOpt, siCostF_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  let φ : ℕ → Fin sys.N → ℂ := fun _ _ ↦ 1
  let φ' : ℕ → Fin sys.N → ℂ := fun _ _ ↦ 1
  have hstep1 : ∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t) :=
    fun t ↦ (hupd (alg2DoublingZeta t) (alg2DoublingZeta_pos t)).1.symm
  have hstep2 : ∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1)) :=
    fun t ↦ (hupd (alg2DoublingZeta t) (alg2DoublingZeta_pos t)).2.symm
  have hbdd : ∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R := ⟨1, fun _ _ ↦ by norm_num [φ]⟩
  have hcons := alg2_bounded_consensus_of_tendsto sys H ψOpt alg2DoublingZeta_pos
    tendsto_alg2DoublingZeta_atTop hstep2 hbdd
  exact ⟨sys, H, ψOpt, φ, φ', rfl, rfl, rfl, hH_ne, hf_ne, hupd, hcost,
    hstep1, hstep2, hbdd, hcons.1, hcons.2.1, hcons.2.2⟩

end Papers.arxiv_2103_15154
