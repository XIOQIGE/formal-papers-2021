module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TakagiFunction
public import Papers.arxiv_2105_08129.Defs

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős–Kahane Divided-Difference Covering Lemma

This module develops the Diophantine parameter box, bad and exceptional sets, divided-difference
recurrence, and interval covering estimate (Lemma 2.4) from §2 of `arXiv:2105.08129`:

1. **Parameter box and bad/exceptional sets**: `paramBox`, `badSetAtScale`, `exceptionalSetH`,
   dominant-coordinate decompositions `badSetAtScaleCoord` and `exceptionalSetHCoord`
   (`badSetAtScale_eq_iUnion_coord`, `exceptionalSetH_subset_iUnion_coord`), and one-dimensional
   coordinate slices `badSliceCoord`.
2. **Divided differences and rational predictor**: nearest-integer rounding `nearestInt`,
   iterated divided differences `divDiff`, `divDiffZ` ($A_n^{(j)}$), and `divDiffR`
   ($\widetilde{A}_n^{(j)}$), the exact Vandermonde product formula at order `d - 1`, perturbation
   bounds under rounding errors, the telescoping recurrence for $K_{n+d+1}$, and the rational
   predictor `ratPredictor`.
3. **Erdős–Kahane covering lemma**: `exists_cover_badSliceCoord` and its large-scale corollary
   `exists_cover_badSliceCoord_eventually`, covering each one-dimensional slice
   $E_{H,N,j}(\delta, \rho, \boldsymbol{\theta}')$ by at most
   $C_0 \exp(C \delta \log(1/\delta) N)$ closed intervals of radius $b_1^{-N}$.

## Main declarations

* `Papers.arxiv_2105_08129.paramBox`, `Papers.arxiv_2105_08129.badSetAtScale`,
  `Papers.arxiv_2105_08129.exceptionalSetH`, `Papers.arxiv_2105_08129.badSetAtScaleCoord`,
  `Papers.arxiv_2105_08129.exceptionalSetHCoord`,
  `Papers.arxiv_2105_08129.badSetAtScale_eq_iUnion_coord`,
  `Papers.arxiv_2105_08129.exceptionalSetH_subset_iUnion_coord`,
  `Papers.arxiv_2105_08129.badSliceCoord`
* `Papers.arxiv_2105_08129.nearestInt`, `Papers.arxiv_2105_08129.divDiff`,
  `Papers.arxiv_2105_08129.divDiffZ`, `Papers.arxiv_2105_08129.divDiffR`,
  `Papers.arxiv_2105_08129.divDiffR_pow_sum_last`,
  `Papers.arxiv_2105_08129.abs_divDiffR_sub_divDiffZ_le`,
  `Papers.arxiv_2105_08129.ratPredictor`,
  `Papers.arxiv_2105_08129.intCast_sub_ratPredictor_eq`
* `Papers.arxiv_2105_08129.exists_cover_badSliceCoord`,
  `Papers.arxiv_2105_08129.exists_cover_badSliceCoord_eventually`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129`):
* §2 lines 471–485 (parameter box $H$, bad set $E_{H,N}(\delta, \rho)$, exceptional set
  $\mathcal{E}_H(\delta, \rho)$): `paramBox`, `badSetAtScale`, `exceptionalSetH`.
* §2 lines 524–551 (dominant-coordinate decomposition $E_{H,N,j}(\delta, \rho)$,
  $\mathcal{E}_{H,j}(\delta, \rho)$, and coordinate slices): `badSetAtScaleCoord`,
  `exceptionalSetHCoord`, `badSetAtScale_eq_iUnion_coord`,
  `exceptionalSetH_subset_iUnion_coord`, `badSliceCoord`.
* §2 lines 553–678 (Lemma 2.4, divided-difference recurrence and covering
  bound): `nearestInt`, `divDiff`, `divDiffZ`, `divDiffR`, `divDiffR_pow_sum_last`,
  `abs_divDiffR_sub_divDiffZ_le`, `ratPredictor`, `intCast_sub_ratPredictor_eq`,
  `exists_cover_badSliceCoord`, `exists_cover_badSliceCoord_eventually`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Filter Finset MeasureTheory Set

/-! ### Parameter box, bad sets, and dominant-coordinate slices -/

section ParameterBox

/-- The compact parameter box $H \subset ([-b_2, -b_1] \cup [b_1, b_2])^d$ of `d`-tuples whose
entries lie in `[b₁, b₂]` in absolute value and have pairwise separation at least `c₁`. -/
@[expose] def paramBox (d : ℕ) (b₁ b₂ c₁ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | (∀ j : Fin d, b₁ ≤ |θ j| ∧ |θ j| ≤ b₂) ∧ ∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i - θ j|}

lemma paramBox_def (d : ℕ) (b₁ b₂ c₁ : ℝ) :
    paramBox d b₁ b₂ c₁ =
      {θ | (∀ j : Fin d, b₁ ≤ |θ j| ∧ |θ j| ≤ b₂) ∧
        ∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i - θ j|} := rfl

@[simp] lemma mem_paramBox_iff {d : ℕ} {b₁ b₂ c₁ : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ paramBox d b₁ b₂ c₁ ↔
      (∀ j : Fin d, b₁ ≤ |θ j| ∧ |θ j| ≤ b₂) ∧
        ∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i - θ j| := Iff.rfl

/-- The bad set $E_{H,N}(\delta, \rho) \subseteq H$ at scale `N` of parameters `θ` admitting a
frequency vector `η` with `1 ≤ ‖η‖_∞ ≤ b₂` for which `distToInt (∑ k, η k * θ k ^ n) < ρ` holds
for strictly more than `(1 - δ) * N` indices `n ∈ {1, ..., N}`. -/
@[expose] def badSetAtScale (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ ∈ paramBox d b₁ b₂ c₁ | ∃ η : EuclideanSpace ℝ (Fin d),
    1 ≤ ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
    ((Finset.Icc 1 N).filter fun n ↦ Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card >
      (1 - δ) * (N : ℝ)}

lemma badSetAtScale_def (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) :
    badSetAtScale d b₁ b₂ c₁ δ ρ N =
      {θ ∈ paramBox d b₁ b₂ c₁ | ∃ η : EuclideanSpace ℝ (Fin d),
        1 ≤ ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card > (1 - δ) * (N : ℝ)} := rfl

@[simp] lemma mem_badSetAtScale_iff {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ} {N : ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ badSetAtScale d b₁ b₂ c₁ δ ρ N ↔
      θ ∈ paramBox d b₁ b₂ c₁ ∧ ∃ η : EuclideanSpace ℝ (Fin d),
        1 ≤ ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card > (1 - δ) * (N : ℝ) := Iff.rfl

/-- The exceptional set $\mathcal{E}_H(\delta, \rho) = \bigcap_{N_0=1}^\infty \bigcup_{N=N_0}^\infty
E_{H,N}(\delta, \rho)$ of parameters lying in `badSetAtScale` at infinitely many scales. -/
@[expose] def exceptionalSetH (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ N₀ : ℕ, ⋃ N ≥ N₀ + 1, badSetAtScale d b₁ b₂ c₁ δ ρ N

lemma exceptionalSetH_def (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) :
    exceptionalSetH d b₁ b₂ c₁ δ ρ =
      ⋂ N₀ : ℕ, ⋃ N ≥ N₀ + 1, badSetAtScale d b₁ b₂ c₁ δ ρ N := rfl

@[simp] lemma mem_exceptionalSetH_iff {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ exceptionalSetH d b₁ b₂ c₁ δ ρ ↔
      ∀ N₀ : ℕ, ∃ N ≥ N₀ + 1, θ ∈ badSetAtScale d b₁ b₂ c₁ δ ρ N := by
  simp only [exceptionalSetH_def, mem_iInter, mem_iUnion, exists_prop]

/-- The dominant-coordinate bad set $E_{H,N,j}(\delta, \rho) \subseteq E_{H,N}(\delta, \rho)$
where the sup-norm of the witnessing vector `η` is attained at coordinate `j`. -/
@[expose] def badSetAtScaleCoord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) (j : Fin d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ ∈ paramBox d b₁ b₂ c₁ | ∃ η : EuclideanSpace ℝ (Fin d),
    1 ≤ |η j| ∧ |η j| = ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
    ((Finset.Icc 1 N).filter fun n ↦ Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card >
      (1 - δ) * (N : ℝ)}

lemma badSetAtScaleCoord_def (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) (j : Fin d) :
    badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j =
      {θ ∈ paramBox d b₁ b₂ c₁ | ∃ η : EuclideanSpace ℝ (Fin d),
        1 ≤ |η j| ∧ |η j| = ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card > (1 - δ) * (N : ℝ)} := rfl

@[simp] lemma mem_badSetAtScaleCoord_iff {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ} {N : ℕ} {j : Fin d}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j ↔
      θ ∈ paramBox d b₁ b₂ c₁ ∧ ∃ η : EuclideanSpace ℝ (Fin d),
        1 ≤ |η j| ∧ |η j| = ‖η.ofLp‖ ∧ ‖η.ofLp‖ ≤ b₂ ∧
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ).card > (1 - δ) * (N : ℝ) := Iff.rfl

/-- The dominant-coordinate exceptional set
$\mathcal{E}_{H,j}(\delta, \rho) = \bigcap_{N_0=1}^\infty \bigcup_{N=N_0}^\infty
E_{H,N,j}(\delta, \rho)$. -/
@[expose] def exceptionalSetHCoord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (j : Fin d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ N₀ : ℕ, ⋃ N ≥ N₀ + 1, badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j

lemma exceptionalSetHCoord_def (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (j : Fin d) :
    exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j =
      ⋂ N₀ : ℕ, ⋃ N ≥ N₀ + 1, badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j := rfl

@[simp] lemma mem_exceptionalSetHCoord_iff {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ} {j : Fin d}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j ↔
      ∀ N₀ : ℕ, ∃ N ≥ N₀ + 1, θ ∈ badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j := by
  simp only [exceptionalSetHCoord_def, mem_iInter, mem_iUnion, exists_prop]

/-- At every scale `N`, the bad set `badSetAtScale` decomposes as the union over `j : Fin d` of
the dominant-coordinate bad sets `badSetAtScaleCoord`. -/
theorem badSetAtScale_eq_iUnion_coord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) :
    badSetAtScale d b₁ b₂ c₁ δ ρ N = ⋃ j : Fin d, badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j := by
  ext θ
  simp only [mem_badSetAtScale_iff, mem_iUnion, mem_badSetAtScaleCoord_iff]
  constructor
  · rintro ⟨hH, η, h1, hb2, hcard⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : ‖η.ofLp‖ = 0 :=
        le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ Fin.elim0 i) (norm_nonneg _)
      linarith
    · let i₀ : Fin d := ⟨0, hd⟩
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      have hsup : ‖η.ofLp‖ = Finset.univ.sup' hne (fun k : Fin d ↦ |η.ofLp k|) := by
        refine le_antisymm ?_ ?_
        · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun k ↦ ?_
          · exact (abs_nonneg _).trans
              (Finset.le_sup' (fun i : Fin d ↦ |η.ofLp i|) (Finset.mem_univ i₀))
          · rw [Real.norm_eq_abs]
            exact Finset.le_sup' (fun i : Fin d ↦ |η.ofLp i|) (Finset.mem_univ k)
        · refine Finset.sup'_le _ _ fun k _ ↦ ?_
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm η.ofLp k
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin d ↦ |η.ofLp k|)
      have hj_eq : |η j| = ‖η.ofLp‖ := by rw [hsup, hj]
      exact ⟨j, hH, η, hj_eq.symm ▸ h1, hj_eq, hb2, hcard⟩
  · rintro ⟨j, hH, η, h1, hj_eq, hb2, hcard⟩
    exact ⟨hH, η, hj_eq ▸ h1, hb2, hcard⟩

/-- The exceptional set `exceptionalSetH` is contained in the finite union of the
dominant-coordinate exceptional sets `exceptionalSetHCoord`. -/
theorem exceptionalSetH_subset_iUnion_coord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) :
    exceptionalSetH d b₁ b₂ c₁ δ ρ ⊆ ⋃ j : Fin d, exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j := by
  intro θ hθ
  by_contra hnot
  simp only [mem_iUnion, mem_exceptionalSetHCoord_iff, not_exists, not_forall, not_and] at hnot
  choose N₀ hN₀ using hnot
  let M : ℕ := Finset.univ.sup N₀
  obtain ⟨N, hNM, hN⟩ := (mem_exceptionalSetH_iff.mp hθ) M
  rw [badSetAtScale_eq_iUnion_coord, mem_iUnion] at hN
  obtain ⟨j, hj⟩ := hN
  have hle : N ≥ N₀ j + 1 := (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 1).trans hNM
  exact hN₀ j N hle hj

/-- The one-dimensional slice $E_{H,N,j}(\delta, \rho, \boldsymbol{\theta}') \subset \mathbb{R}$
obtained by varying the `j`-th coordinate of `θ'`. -/
@[expose] def badSliceCoord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) (j : Fin d)
    (θ' : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {t : ℝ | WithLp.toLp 2 (Function.update θ'.ofLp j t) ∈
    badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j}

lemma badSliceCoord_def (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) (j : Fin d)
    (θ' : EuclideanSpace ℝ (Fin d)) :
    badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' =
      {t : ℝ | WithLp.toLp 2 (Function.update θ'.ofLp j t) ∈
        badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j} := rfl

@[simp] lemma mem_badSliceCoord_iff {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ} {N : ℕ} {j : Fin d}
    {θ' : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    t ∈ badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' ↔
      WithLp.toLp 2 (Function.update θ'.ofLp j t) ∈
        badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j := Iff.rfl

private lemma pi_norm_comp_perm {d : ℕ} (v : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ‖(v ∘ σ : Fin d → ℝ)‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ norm_le_pi_norm v (σ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (v ∘ σ))).mpr fun i ↦ by
      simpa using norm_le_pi_norm (v ∘ σ) (σ.symm i)

private lemma mem_paramBox_comp_perm {d : ℕ} {b₁ b₂ c₁ : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (σ : Equiv.Perm (Fin d)) :
    WithLp.toLp 2 (θ.ofLp ∘ σ) ∈ paramBox d b₁ b₂ c₁ ↔ θ ∈ paramBox d b₁ b₂ c₁ := by
  simp only [mem_paramBox_iff, Function.comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ by simpa using h1 (σ.symm j), fun i j hij ↦ ?_⟩
    simpa using h2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · rintro ⟨h1, h2⟩
    exact ⟨fun j ↦ h1 (σ j), fun i j hij ↦ h2 (σ i) (σ j) (σ.injective.ne hij)⟩

private lemma badSliceCoord_eq_last {d : ℕ} [NeZero d] (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ)
    (j : Fin d) (θ' : EuclideanSpace ℝ (Fin d)) :
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
    badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' =
      badSliceCoord d b₁ b₂ c₁ δ ρ N lastIdx
        (WithLp.toLp 2 (θ'.ofLp ∘ Equiv.swap j lastIdx)) := by
  intro lastIdx
  let σ : Equiv.Perm (Fin d) := Equiv.swap j lastIdx
  ext t
  simp only [mem_badSliceCoord_iff, mem_badSetAtScaleCoord_iff]
  have hupd : Function.update (θ'.ofLp ∘ σ) lastIdx t = (Function.update θ'.ofLp j t) ∘ σ := by
    ext i
    by_cases hi : i = lastIdx
    · subst hi; simp [σ]
    · have hσi : σ i ≠ j := fun h ↦ hi (by
        calc i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
          _ = σ.symm j := by rw [h]
          _ = lastIdx := Equiv.swap_apply_left j lastIdx)
      simp [hi, hσi]
  have hlp : WithLp.toLp 2 (Function.update (θ'.ofLp ∘ σ) lastIdx t) =
      WithLp.toLp 2 ((WithLp.toLp 2 (Function.update θ'.ofLp j t)).ofLp ∘ σ) := by
    rw [hupd]
  rw [hlp, mem_paramBox_comp_perm σ]
  constructor
  · rintro ⟨hH, η, h1, hdom, hb2, hcard⟩
    refine ⟨hH, WithLp.toLp 2 (η.ofLp ∘ σ), ?_, ?_, ?_, ?_⟩
    · simpa [σ] using h1
    · simpa [σ, pi_norm_comp_perm] using hdom
    · simpa [pi_norm_comp_perm] using hb2
    · have hsum : ∀ n : ℕ,
          ∑ k : Fin d, η.ofLp (σ k) *
            Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t k ^ n =
          ∑ k : Fin d, η.ofLp k * Function.update θ'.ofLp j t k ^ n := by
        intro n
        calc ∑ k : Fin d, η.ofLp (σ k) *
              Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t k ^ n
            = ∑ k : Fin d, η.ofLp (σ k) * Function.update θ'.ofLp j t (σ k) ^ n := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk := congrFun hupd k
              simp only [σ, Function.comp_apply] at hk ⊢
              rw [hk]
          _ = ∑ k : Fin d, η.ofLp k * Function.update θ'.ofLp j t k ^ n :=
              Equiv.sum_comp σ fun k ↦ η.ofLp k * Function.update θ'.ofLp j t k ^ n
      simpa only [WithLp.ofLp_toLp, Function.comp_apply, hsum] using hcard
  · rintro ⟨hH, η, h1, hdom, hb2, hcard⟩
    have hσj : σ.symm j = lastIdx := Equiv.swap_apply_left j lastIdx
    refine ⟨hH, WithLp.toLp 2 (η.ofLp ∘ σ.symm), ?_, ?_, ?_, ?_⟩
    · simpa [hσj] using h1
    · simpa [hσj, pi_norm_comp_perm] using hdom
    · simpa [pi_norm_comp_perm] using hb2
    · have hsum : ∀ n : ℕ,
          ∑ k : Fin d, η.ofLp (σ.symm k) * Function.update θ'.ofLp j t k ^ n =
          ∑ k : Fin d, η.ofLp k *
            Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t k ^ n := by
        intro n
        calc ∑ k : Fin d, η.ofLp (σ.symm k) * Function.update θ'.ofLp j t k ^ n
            = ∑ k : Fin d, η.ofLp (σ.symm k) *
                Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t (σ.symm k) ^ n := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk := congrFun hupd (σ.symm k)
              simp only [σ, Function.comp_apply, Equiv.apply_symm_apply] at hk ⊢
              rw [hk]
          _ = ∑ k : Fin d, η.ofLp k *
                Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t k ^ n :=
              Equiv.sum_comp σ.symm fun k ↦
                η.ofLp k * Function.update (θ'.ofLp ∘ Equiv.swap j lastIdx) lastIdx t k ^ n
      simpa only [WithLp.ofLp_toLp, Function.comp_apply, hsum] using hcard

end ParameterBox

/-! ### Divided differences, Vandermonde formula, and rational predictor -/

section DividedDifferences

/-- Nearest integer $K = \mathrm{round}(x)$ to a real number `x`. -/
def nearestInt (x : ℝ) : ℤ := round x

lemma nearestInt_def (x : ℝ) : nearestInt x = round x := by rw [nearestInt]

lemma abs_sub_nearestInt_le_half (x : ℝ) : |x - nearestInt x| ≤ 1 / 2 := by
  rw [nearestInt_def]
  exact abs_sub_round x

lemma abs_sub_nearestInt_eq_distToInt (x : ℝ) : |x - nearestInt x| = Real.distToInt x := by
  rw [nearestInt_def, Real.distToInt_def]

/-- Iterated divided-difference operator $D^{(j)} a_n$:
`divDiff θ a 0 n = a n` and
`divDiff θ a (j + 1) n = divDiff θ a j (n + 1) - θ ⟨j, hj⟩ * divDiff θ a j n` for `j < d`. -/
def divDiff {d : ℕ} (θ : Fin d → ℝ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => a n
  | j + 1, n =>
    if hj : j < d then
      divDiff θ a j (n + 1) - θ ⟨j, hj⟩ * divDiff θ a j n
    else 0

@[simp] lemma divDiff_zero {d : ℕ} (θ : Fin d → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    divDiff θ a 0 n = a n := by rw [divDiff]

@[simp] lemma divDiff_succ_of_lt {d : ℕ} (θ : Fin d → ℝ) (a : ℕ → ℝ) {j : ℕ} (hj : j < d)
    (n : ℕ) :
    divDiff θ a (j + 1) n = divDiff θ a j (n + 1) - θ ⟨j, hj⟩ * divDiff θ a j n := by
  rw [divDiff]
  simp only [hj, ↓reduceDIte]

/-- Integer-rounded divided differences $A_n^{(j)}$ (`SAF13.tex` eq. (2.7)). -/
def divDiffZ {d : ℕ} (θ : Fin d → ℝ) (K : ℕ → ℤ) (j n : ℕ) : ℝ :=
  divDiff θ (fun m ↦ (K m : ℝ)) j n

/-- Real exponential-sum divided differences $\widetilde{A}_n^{(j)}$ (`SAF13.tex` eq. (2.7)). -/
def divDiffR {d : ℕ} (θ : Fin d → ℝ) (y : ℕ → ℝ) (j n : ℕ) : ℝ :=
  divDiff θ y j n

@[simp] lemma divDiffZ_zero {d : ℕ} (θ : Fin d → ℝ) (K : ℕ → ℤ) (n : ℕ) :
    divDiffZ θ K 0 n = (K n : ℝ) := by rw [divDiffZ, divDiff_zero]

@[simp] lemma divDiffZ_succ_of_lt {d : ℕ} (θ : Fin d → ℝ) (K : ℕ → ℤ) {j : ℕ} (hj : j < d)
    (n : ℕ) :
    divDiffZ θ K (j + 1) n = divDiffZ θ K j (n + 1) - θ ⟨j, hj⟩ * divDiffZ θ K j n :=
  divDiff_succ_of_lt θ _ hj n

@[simp] lemma divDiffR_zero {d : ℕ} (θ : Fin d → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    divDiffR θ y 0 n = y n := by rw [divDiffR, divDiff_zero]

@[simp] lemma divDiffR_succ_of_lt {d : ℕ} (θ : Fin d → ℝ) (y : ℕ → ℝ) {j : ℕ} (hj : j < d)
    (n : ℕ) :
    divDiffR θ y (j + 1) n = divDiffR θ y j (n + 1) - θ ⟨j, hj⟩ * divDiffR θ y j n :=
  divDiff_succ_of_lt θ y hj n

private lemma divDiff_sub {d : ℕ} (θ : Fin d → ℝ) (y z : ℕ → ℝ) (j n : ℕ) :
    divDiff θ y j n - divDiff θ z j n = divDiff θ (fun m ↦ y m - z m) j n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < d
    · simp only [divDiff_succ_of_lt θ _ hj]
      rw [← ih (n + 1), ← ih n]
      ring
    · simp [divDiff, hj]

private lemma divDiff_congr {d : ℕ} {θ₁ θ₂ : Fin d → ℝ} {a₁ a₂ : ℕ → ℝ} {j n : ℕ}
    (hθ : ∀ r < j, ∀ hr : r < d, θ₁ ⟨r, hr⟩ = θ₂ ⟨r, hr⟩)
    (ha : ∀ m ≤ j, a₁ (n + m) = a₂ (n + m)) :
    divDiff θ₁ a₁ j n = divDiff θ₂ a₂ j n := by
  induction j generalizing n with
  | zero => simpa using ha 0 le_rfl
  | succ j ih =>
    by_cases hj : j < d
    · simp only [divDiff_succ_of_lt _ _ hj]
      have h1 : divDiff θ₁ a₁ j (n + 1) = divDiff θ₂ a₂ j (n + 1) := by
        refine ih (fun r hr hrd ↦ hθ r (Nat.lt_succ_of_lt hr) hrd) fun m hm ↦ ?_
        have h := ha (m + 1) (Nat.add_le_add_right hm 1)
        rwa [show n + 1 + m = n + (m + 1) by omega]
      have h2 : divDiff θ₁ a₁ j n = divDiff θ₂ a₂ j n :=
        ih (fun r hr hrd ↦ hθ r (Nat.lt_succ_of_lt hr) hrd) fun m hm ↦ ha m (Nat.le_succ_of_le hm)
      rw [h1, h2, hθ j (Nat.lt_succ_self j) hj]
    · simp [divDiff, hj]

/-- Exact Vandermonde expansion of the `j`-th divided difference of a power sum
$y_n = \sum_{i} \eta_i \theta_i^n$ (`SAF13.tex` eq. (2.8)). -/
theorem divDiffR_pow_sum {d : ℕ} (θ : Fin d → ℝ) (η : Fin d → ℝ) {j : ℕ} (hj : j ≤ d) (n : ℕ) :
    divDiffR θ (fun m ↦ ∑ i : Fin d, η i * θ i ^ m) j n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)),
        η i * (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j), (θ i - θ k)) * θ i ^ n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have hjd : j < d := Nat.lt_of_succ_le hj
    rw [divDiffR_succ_of_lt θ _ hjd n, ih hjd.le (n + 1), ih hjd.le n]
    let k₀ : Fin d := ⟨j, hjd⟩
    have hstep :
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)),
          η i * (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j), (θ i - θ k)) *
            θ i ^ (n + 1)) -
        θ k₀ * (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)),
          η i * (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j), (θ i - θ k)) *
            θ i ^ n) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)),
          η i * ((θ i - θ k₀) *
            ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j), (θ i - θ k)) * θ i ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]; ring
    rw [hstep]
    have hsub : Finset.univ.filter (fun i : Fin d ↦ j + 1 ≤ (i : ℕ)) ⊆
        Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < j)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
        omega
      rw [hprod, Finset.prod_insert (by simp [k₀])]
    · intro i hi hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
      have hik : i = k₀ := Fin.ext (by change (i : ℕ) = j; omega)
      subst hik; simp

/-- At top order `j = d - 1`, all coordinates `0, ..., d - 2` are annihilated and
$\widetilde{A}_n^{(d-1)}$ collapses to the single product (`SAF13.tex` eq. (2.8)). -/
theorem divDiffR_pow_sum_last {d : ℕ} [NeZero d] (θ : Fin d → ℝ) (η : Fin d → ℝ) (n : ℕ) :
    divDiffR θ (fun m ↦ ∑ i : Fin d, η i * θ i ^ m) (d - 1) n =
      η ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ *
        (∏ k ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩,
          (θ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ - θ k)) *
        θ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ ^ n := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  rw [divDiffR_pow_sum θ η (Nat.sub_le d 1) n]
  have hf1 : Finset.univ.filter (fun i : Fin d ↦ d - 1 ≤ (i : ℕ)) = {lastIdx} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      lastIdx]
    omega
  have hf2 : Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < d - 1) = Finset.univ.erase lastIdx := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
    constructor
    · intro hk_lt h_eq
      have : (k : ℕ) = d - 1 := congrArg Fin.val h_eq
      omega
    · intro h_ne
      have hne : (k : ℕ) ≠ d - 1 := fun heq ↦ h_ne (Fin.ext heq)
      have hk : (k : ℕ) < d := k.2
      omega
  rw [hf1, hf2, Finset.sum_singleton]

private lemma abs_divDiff_le {d : ℕ} {b₂ : ℝ} (hb₂ : 0 ≤ b₂)
    {θ : Fin d → ℝ} (hθ : ∀ k : Fin d, |θ k| ≤ b₂) (ε : ℕ → ℝ) (j n : ℕ) :
    |divDiff θ ε j n| ≤
      (1 + b₂) ^ j * (Finset.Iic j).sup' Finset.nonempty_Iic (fun m ↦ |ε (n + m)|) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    set M := (Finset.Iic (j + 1)).sup' Finset.nonempty_Iic (fun m ↦ |ε (n + m)|)
    have hM_nonneg : 0 ≤ M :=
      (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |ε (n + m)|) (Finset.mem_Iic.mpr le_rfl))
    by_cases hj : j < d
    · rw [divDiff_succ_of_lt θ ε hj n]
      have hM1 : (Finset.Iic j).sup' Finset.nonempty_Iic (fun m ↦ |ε (n + 1 + m)|) ≤ M := by
        refine Finset.sup'_le _ _ fun m hm ↦ ?_
        rw [show ε (n + 1 + m) = ε (n + (m + 1)) by ring_nf]
        exact Finset.le_sup' (fun r ↦ |ε (n + r)|)
          (Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp hm) 1))
      have hM0 : (Finset.Iic j).sup' Finset.nonempty_Iic (fun m ↦ |ε (n + m)|) ≤ M :=
        Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup' (fun r ↦ |ε (n + r)|)
          (Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp hm)))
      have h1 := (ih (n + 1)).trans (mul_le_mul_of_nonneg_left hM1 (by positivity))
      have h2 := (ih n).trans (mul_le_mul_of_nonneg_left hM0 (by positivity))
      calc |divDiff θ ε j (n + 1) - θ ⟨j, hj⟩ * divDiff θ ε j n|
          ≤ |divDiff θ ε j (n + 1)| + |θ ⟨j, hj⟩| * |divDiff θ ε j n| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (1 + b₂) ^ j * M + b₂ * ((1 + b₂) ^ j * M) :=
            add_le_add h1 (mul_le_mul (hθ ⟨j, hj⟩) h2 (abs_nonneg _) hb₂)
        _ = (1 + b₂) ^ (j + 1) * M := by rw [pow_succ']; ring
    · simp only [divDiff, hj, ↓reduceDIte, abs_zero]
      exact mul_nonneg (by positivity) hM_nonneg

/-- Perturbation bound between real and integer-rounded divided differences (`SAF13.tex` eq.
(2.9)). -/
theorem abs_divDiffR_sub_divDiffZ_le {d : ℕ} {b₂ : ℝ} (hb₂ : 0 ≤ b₂)
    {θ : Fin d → ℝ} (hθ : ∀ k : Fin d, |θ k| ≤ b₂)
    (y : ℕ → ℝ) (K : ℕ → ℤ) (j n : ℕ) :
    |divDiffR θ y j n - divDiffZ θ K j n| ≤
      (1 + b₂) ^ j * (Finset.Iic j).sup' Finset.nonempty_Iic (fun m ↦ |y (n + m) - K (n + m)|) := by
  rw [divDiffR, divDiffZ, divDiff_sub]
  exact abs_divDiff_le hb₂ hθ _ j n

private lemma divDiff_telescope {d : ℕ} [NeZero d] (θ : Fin d → ℝ) (a : ℕ → ℝ)
    {s : ℕ} (hs : s ≤ d - 1) (n : ℕ) :
    a (n + d + 1) =
      (∑ r ∈ Finset.range s,
        if hr : r < d then θ ⟨r, hr⟩ * divDiff θ a r (n + d - r) else 0) +
      divDiff θ a s (n + d + 1 - s) := by
  have hd : 1 ≤ d := NeZero.pos d
  induction s with
  | zero => simp
  | succ s ih =>
    have hsd : s < d := by omega
    rw [ih (Nat.le_of_succ_le hs), Finset.sum_range_succ]
    simp only [hsd, ↓reduceDIte]
    rw [show n + d + 1 - s = (n + d - s) + 1 by omega,
      show n + d + 1 - (s + 1) = n + d - s by omega,
      divDiff_succ_of_lt θ a hsd (n + d - s)]
    ring

/-- The rational predictor $R_{\theta_1, \dots, \theta_{d-1}}(K_n, \dots, K_{n+d})$ used to
uniquely determine $K_{n+d+1}$ when rounding errors are small (`SAF13.tex` eq. (2.11)). -/
def ratPredictor {d : ℕ} (θ : Fin d → ℝ) (K : ℕ → ℤ) (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (d - 1),
    if hr : r < d then θ ⟨r, hr⟩ * divDiffZ θ K r (n + d - r) else 0) +
  (divDiffZ θ K (d - 1) (n + 1)) ^ 2 / divDiffZ θ K (d - 1) n

private lemma ratPredictor_congr {d : ℕ} [NeZero d] {θ₁ θ₂ : Fin d → ℝ} {K₁ K₂ : ℕ → ℤ} {n : ℕ}
    (hθ : ∀ r < d - 1, ∀ hr : r < d, θ₁ ⟨r, hr⟩ = θ₂ ⟨r, hr⟩)
    (hK : ∀ m ≤ d, K₁ (n + m) = K₂ (n + m)) :
    ratPredictor θ₁ K₁ n = ratPredictor θ₂ K₂ n := by
  have hd : 1 ≤ d := NeZero.pos d
  unfold ratPredictor
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd1 : r < d - 1 := Finset.mem_range.mp hr
    have hrd : r < d := by omega
    simp only [hrd, ↓reduceDIte, hθ r hrd1 hrd]
    congr 1
    refine divDiff_congr (fun s hs hsd ↦ hθ s (hs.trans hrd1) hsd) fun m hm ↦ ?_
    rw [show (n + d - r) + m = n + (d - r + m) by omega]
    exact congrArg Int.cast (hK (d - r + m) (by omega))
  · congr 1
    · congr 1
      refine divDiff_congr hθ fun m hm ↦ ?_
      rw [show n + 1 + m = n + (m + 1) by omega]
      exact congrArg Int.cast (hK (m + 1) (by omega))
    · exact divDiff_congr hθ fun m hm ↦ congrArg Int.cast (hK m (by omega))

/-- Exact identity relating $K_{n+d+1} - R_{\theta_1, \dots, \theta_{d-1}}(K_n, \dots, K_{n+d})$
to the top-order divided differences (`SAF13.tex` eqs. (2.10)–(2.11)). -/
theorem intCast_sub_ratPredictor_eq {d : ℕ} [NeZero d] (θ : Fin d → ℝ) (K : ℕ → ℤ) (n : ℕ) :
    (K (n + d + 1) : ℝ) - ratPredictor θ K n =
      divDiffZ θ K (d - 1) (n + 2) -
        (divDiffZ θ K (d - 1) (n + 1)) ^ 2 / divDiffZ θ K (d - 1) n := by
  have hd : 1 ≤ d := NeZero.pos d
  have htel := divDiff_telescope θ (fun m ↦ (K m : ℝ)) le_rfl n
  rw [show n + d + 1 - (d - 1) = n + 2 by omega] at htel
  unfold ratPredictor divDiffZ
  rw [htel]
  ring

end DividedDifferences

/-! ### Quantitative bounds and branching estimates (`SAF13.tex` eqs. (2.12)–(2.14)) -/

section QuantitativeBounds

private def ekThreshold (d : ℕ) (b₁ b₂ c₁ : ℝ) : ℕ :=
  Nat.ceil (((1 + b₂) ^ (d - 1) / c₁ ^ (d - 1)) / (b₁ - 1))

private def ekApproxConst (d : ℕ) (b₂ c₁ : ℝ) : ℝ :=
  (1 + b₂) ^ d / c₁ ^ (d - 1)

private def ekQuadConst (d : ℕ) (b₂ c₁ : ℝ) : ℝ :=
  (1 + b₂) ^ d * (1 + b₂ + ekApproxConst d b₂ c₁)

private def ekRho (d : ℕ) (b₂ c₁ : ℝ) : ℝ :=
  min (1 / 2) (1 / (3 * ekQuadConst d b₂ c₁))

private lemma ekApproxConst_pos (d : ℕ) {b₂ c₁ : ℝ} (hb₂ : 0 ≤ b₂) (hc₁ : 0 < c₁) :
    0 < ekApproxConst d b₂ c₁ :=
  div_pos (pow_pos (by linarith) d) (pow_pos hc₁ (d - 1))

private lemma ekQuadConst_pos (d : ℕ) {b₂ c₁ : ℝ} (hb₂ : 0 ≤ b₂) (hc₁ : 0 < c₁) :
    0 < ekQuadConst d b₂ c₁ :=
  mul_pos (pow_pos (by linarith) d) (by linarith [ekApproxConst_pos d hb₂ hc₁])

private lemma ekRho_pos (d : ℕ) {b₂ c₁ : ℝ} (hb₂ : 0 ≤ b₂) (hc₁ : 0 < c₁) :
    0 < ekRho d b₂ c₁ :=
  lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) (ekQuadConst_pos d hb₂ hc₁)))

private lemma ekThreshold_bound {d : ℕ} {b₁ b₂ c₁ : ℝ} (hb₁ : 1 < b₁) (hc₁ : 0 < c₁)
    {n : ℕ} (hn : ekThreshold d b₁ b₂ c₁ ≤ n) :
    (1 + b₂) ^ (d - 1) ≤ c₁ ^ (d - 1) * b₁ ^ n := by
  have hb₁_sub : 0 < b₁ - 1 := sub_pos.mpr hb₁
  have hc_pow : 0 < c₁ ^ (d - 1) := pow_pos hc₁ (d - 1)
  have hceil : ((1 + b₂) ^ (d - 1) / c₁ ^ (d - 1)) / (b₁ - 1) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have h1 : (1 + b₂) ^ (d - 1) / c₁ ^ (d - 1) ≤ (n : ℝ) * (b₁ - 1) :=
    (div_le_iff₀ hb₁_sub).mp hceil
  have h2 : 1 + (n : ℝ) * (b₁ - 1) ≤ b₁ ^ n := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b₁ - 1) n
  have h3 : (1 + b₂) ^ (d - 1) / c₁ ^ (d - 1) ≤ b₁ ^ n := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ hc_pow).mp h3

private lemma abs_divDiffR_last_ge {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ} (hb₁ : 1 < b₁) (hc₁ : 0 < c₁)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ paramBox d b₁ b₂ c₁)
    {η : EuclideanSpace ℝ (Fin d)}
    (hη : 1 ≤ |η ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩|) (n : ℕ) :
    c₁ ^ (d - 1) * b₁ ^ n ≤
      |divDiffR θ.ofLp (fun m ↦ ∑ k : Fin d, η k * θ k ^ m) (d - 1) n| := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  rw [divDiffR_pow_sum_last θ.ofLp η.ofLp n, abs_mul, abs_mul, abs_pow]
  have hprod : c₁ ^ (d - 1) ≤ ∏ k ∈ Finset.univ.erase lastIdx, |θ lastIdx - θ k| := by
    calc c₁ ^ (d - 1)
        = ∏ _k ∈ Finset.univ.erase lastIdx, c₁ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k ∈ Finset.univ.erase lastIdx, |θ lastIdx - θ k| := by
            gcongr with k hk
            exact hθ.2 lastIdx k (Finset.ne_of_mem_erase hk).symm
  have hpow : b₁ ^ n ≤ |θ lastIdx| ^ n :=
    pow_le_pow_left₀ (zero_le_one.trans hb₁.le) (hθ.1 lastIdx).1 n
  calc c₁ ^ (d - 1) * b₁ ^ n
      = 1 * c₁ ^ (d - 1) * b₁ ^ n := by ring
    _ ≤ |η lastIdx| * (∏ k ∈ Finset.univ.erase lastIdx, |θ lastIdx - θ k|) * |θ lastIdx| ^ n := by
        gcongr
    _ = |η lastIdx| * |∏ k ∈ Finset.univ.erase lastIdx, (θ lastIdx - θ k)| * |θ lastIdx| ^ n := by
        rw [Finset.abs_prod]

private lemma abs_divDiffZ_last_ge {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ paramBox d b₁ b₂ c₁)
    {η : EuclideanSpace ℝ (Fin d)}
    (hη : 1 ≤ |η ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩|)
    {n : ℕ} (hn : ekThreshold d b₁ b₂ c₁ ≤ n) :
    c₁ ^ (d - 1) * b₁ ^ n / 2 ≤
      |divDiffZ θ.ofLp (fun m ↦ nearestInt (∑ k : Fin d, η k * θ k ^ m)) (d - 1) n| := by
  have hb₂ : 0 ≤ b₂ := by linarith
  let y : ℕ → ℝ := fun m ↦ ∑ k : Fin d, η k * θ k ^ m
  let K : ℕ → ℤ := fun m ↦ nearestInt (y m)
  have hdiff : |divDiffR θ.ofLp y (d - 1) n - divDiffZ θ.ofLp K (d - 1) n| ≤
      (1 + b₂) ^ (d - 1) / 2 := by
    have h1 := abs_divDiffR_sub_divDiffZ_le hb₂ (fun k ↦ (hθ.1 k).2) y K (d - 1) n
    have hsup : (Finset.Iic (d - 1)).sup' Finset.nonempty_Iic (fun m ↦ |y (n + m) - K (n + m)|) ≤
        1 / 2 := Finset.sup'_le _ _ fun m _ ↦ abs_sub_nearestInt_le_half (y (n + m))
    linarith [h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))]
  have hthr : (1 + b₂) ^ (d - 1) / 2 ≤ c₁ ^ (d - 1) * b₁ ^ n / 2 := by
    linarith [ekThreshold_bound hb₁ hc₁ hn]
  have hAt := abs_divDiffR_last_ge hb₁ hc₁ hθ hη n
  have htri := abs_sub_abs_le_abs_sub (divDiffR θ.ofLp y (d - 1) n) (divDiffZ θ.ofLp K (d - 1) n)
  linarith

private lemma abs_divDiffZ_ratio_sub_le {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ paramBox d b₁ b₂ c₁)
    {η : EuclideanSpace ℝ (Fin d)}
    (hη : 1 ≤ |η ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩|)
    {n : ℕ} (hn : ekThreshold d b₁ b₂ c₁ ≤ n) :
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
    let K : ℕ → ℤ := fun m ↦ nearestInt (∑ k : Fin d, η k * θ k ^ m)
    |divDiffZ θ.ofLp K (d - 1) (n + 1) / divDiffZ θ.ofLp K (d - 1) n - θ lastIdx| ≤
      ekApproxConst d b₂ c₁ * b₁ ^ (- (n : ℤ)) := by
  intro lastIdx K
  have hpow_d : (1 + b₂) ^ d = (1 + b₂) ^ (d - 1) * (1 + b₂) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    simp [pow_succ']; ring
  have hb₂ : 0 ≤ b₂ := by linarith
  let y : ℕ → ℝ := fun m ↦ ∑ k : Fin d, η k * θ k ^ m
  let A := fun m ↦ divDiffZ θ.ofLp K (d - 1) m
  let At := fun m ↦ divDiffR θ.ofLp y (d - 1) m
  have hAt_succ : At (n + 1) = θ lastIdx * At n := by
    simp only [At, y, divDiffR_pow_sum_last, pow_succ]; ring
  have hA_low : c₁ ^ (d - 1) * b₁ ^ n / 2 ≤ |A n| :=
    abs_divDiffZ_last_ge hb₁ hb₁₂ hc₁ hθ hη hn
  have hA_ne : A n ≠ 0 := abs_pos.mp (lt_of_lt_of_le
    (div_pos (mul_pos (pow_pos hc₁ (d - 1)) (pow_pos (by linarith) n)) two_pos) hA_low)
  have hd_half : ∀ m, |At m - A m| ≤ (1 + b₂) ^ (d - 1) / 2 := fun m ↦ by
    have h1 := abs_divDiffR_sub_divDiffZ_le hb₂ (fun k ↦ (hθ.1 k).2) y K (d - 1) m
    have hsup : (Finset.Iic (d - 1)).sup' Finset.nonempty_Iic
        (fun r ↦ |y (m + r) - K (m + r)|) ≤ 1 / 2 :=
      Finset.sup'_le _ _ fun r _ ↦ abs_sub_nearestInt_le_half _
    linarith [h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))]
  have hnum : |A (n + 1) - θ lastIdx * A n| ≤ (1 + b₂) ^ d / 2 := by
    have hsplit : A (n + 1) - θ lastIdx * A n =
        (A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n) := by rw [hAt_succ]; ring
    calc |A (n + 1) - θ lastIdx * A n|
        ≤ |At (n + 1) - A (n + 1)| + |θ lastIdx| * |At n - A n| := by
          rw [hsplit, ← abs_sub_comm (A (n + 1)), ← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + b₂) ^ (d - 1) / 2 + b₂ * ((1 + b₂) ^ (d - 1) / 2) :=
          add_le_add (hd_half (n + 1)) (mul_le_mul (hθ.1 lastIdx).2 (hd_half n) (abs_nonneg _) hb₂)
      _ = (1 + b₂) ^ d / 2 := by rw [hpow_d]; ring
  have hdiv_eq : A (n + 1) / A n - θ lastIdx = (A (n + 1) - θ lastIdx * A n) / A n := by field_simp
  rw [hdiv_eq, abs_div]
  calc |A (n + 1) - θ lastIdx * A n| / |A n|
      ≤ ((1 + b₂) ^ d / 2) / (c₁ ^ (d - 1) * b₁ ^ n / 2) :=
        div_le_div₀ (by positivity) hnum
          (div_pos (mul_pos (pow_pos hc₁ (d - 1)) (pow_pos (by linarith) n)) two_pos) hA_low
    _ = ((1 + b₂) ^ d / c₁ ^ (d - 1)) * (b₁ ^ n)⁻¹ := by field_simp
    _ = ekApproxConst d b₂ c₁ * b₁ ^ (- (n : ℤ)) := by rw [ekApproxConst, zpow_neg, zpow_natCast]

private lemma abs_intCast_sub_ratPredictor_le {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ paramBox d b₁ b₂ c₁)
    {η : EuclideanSpace ℝ (Fin d)}
    (hη : 1 ≤ |η ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩|)
    {n : ℕ} (hn : ekThreshold d b₁ b₂ c₁ ≤ n) :
    let y : ℕ → ℝ := fun m ↦ ∑ k : Fin d, η k * θ k ^ m
    let K : ℕ → ℤ := fun m ↦ nearestInt (y m)
    |(K (n + d + 1) : ℝ) - ratPredictor θ.ofLp K n| ≤
      ekQuadConst d b₂ c₁ *
        (Finset.Iic (d + 1)).sup' Finset.nonempty_Iic (fun m ↦ |y (n + m) - K (n + m)|) := by
  intro y K
  have hpow_d : (1 + b₂) ^ d = (1 + b₂) ^ (d - 1) * (1 + b₂) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    simp [pow_succ']; ring
  have hb₂ : 0 ≤ b₂ := by linarith
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  let A := fun m ↦ divDiffZ θ.ofLp K (d - 1) m
  let At := fun m ↦ divDiffR θ.ofLp y (d - 1) m
  set E := (Finset.Iic (d + 1)).sup' Finset.nonempty_Iic (fun m ↦ |y (n + m) - K (n + m)|)
  have hE_nonneg : 0 ≤ E :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun m ↦ |y (n + m) - K (n + m)|) (Finset.mem_Iic.mpr le_rfl))
  have hAt_succ : ∀ m, At (m + 1) = θ lastIdx * At m := fun m ↦ by
    simp only [At, y, divDiffR_pow_sum_last, pow_succ]; ring
  have hA_low : c₁ ^ (d - 1) * b₁ ^ n / 2 ≤ |A n| :=
    abs_divDiffZ_last_ge hb₁ hb₁₂ hc₁ hθ hη hn
  have hA_ne : A n ≠ 0 := abs_pos.mp (lt_of_lt_of_le
    (div_pos (mul_pos (pow_pos hc₁ (d - 1)) (pow_pos (by linarith) n)) two_pos) hA_low)
  have hratio_le : |A (n + 1) / A n| ≤ b₂ + ekApproxConst d b₂ c₁ := by
    have h1 := abs_divDiffZ_ratio_sub_le hb₁ hb₁₂ hc₁ hθ hη hn
    have hzpow : b₁ ^ (- (n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hb₁.le)
    have h2 := h1.trans (mul_le_of_le_one_right (ekApproxConst_pos d hb₂ hc₁).le hzpow)
    have := abs_sub_abs_le_abs_sub (A (n + 1) / A n) (θ lastIdx)
    linarith [(hθ.1 lastIdx).2]
  have hd_le : ∀ s ∈ ({0, 1, 2} : Finset ℕ), |At (n + s) - A (n + s)| ≤ (1 + b₂) ^ (d - 1) * E := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have h1 := abs_divDiffR_sub_divDiffZ_le hb₂ (fun k ↦ (hθ.1 k).2) y K (d - 1) (n + s)
    have hsup : (Finset.Iic (d - 1)).sup' Finset.nonempty_Iic
        (fun m ↦ |y (n + s + m) - K (n + s + m)|) ≤ E := by
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hd : 1 ≤ d := NeZero.pos d
      have hm_le : m ≤ d - 1 := Finset.mem_Iic.mp hm
      have hm' : s + m ∈ Finset.Iic (d + 1) := by
        rcases hs with rfl | rfl | rfl <;> exact Finset.mem_Iic.mpr (by omega)
      rw [show y (n + s + m) - K (n + s + m) = y (n + (s + m)) - K (n + (s + m)) by ring_nf]
      exact Finset.le_sup' (fun r ↦ |y (n + r) - K (n + r)|) hm'
    exact h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
  have hd0 := hd_le 0 (by simp)
  have hd1 := hd_le 1 (by simp)
  have hd2 := hd_le 2 (by simp)
  simp only [Nat.add_zero] at hd0
  have hdecomp : (K (n + d + 1) : ℝ) - ratPredictor θ.ofLp K n =
      ((A (n + 2) - At (n + 2)) + θ lastIdx * (At (n + 1) - A (n + 1))) -
      ((A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)) * (A (n + 1) / A n) := by
    rw [intCast_sub_ratPredictor_eq]
    change A (n + 2) - A (n + 1) ^ 2 / A n = _
    have hAt2 : At (n + 2) = θ lastIdx * At (n + 1) := hAt_succ (n + 1)
    have hAt1 : At (n + 1) = θ lastIdx * At n := hAt_succ n
    rw [hAt2, hAt1]
    field_simp
    ring
  rw [hdecomp]
  have hterm1 : |((A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)) * (A (n + 1) / A n)| ≤
      (1 + b₂) ^ d * E * (b₂ + ekApproxConst d b₂ c₁) := by
    rw [abs_mul]
    have hleft : |(A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)| ≤ (1 + b₂) ^ d * E := by
      calc |(A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)|
          ≤ |At (n + 1) - A (n + 1)| + |θ lastIdx| * |At n - A n| := by
            rw [← abs_sub_comm (A (n + 1)), ← abs_mul]; exact abs_add_le _ _
        _ ≤ (1 + b₂) ^ (d - 1) * E + b₂ * ((1 + b₂) ^ (d - 1) * E) :=
            add_le_add hd1 (mul_le_mul (hθ.1 lastIdx).2 hd0 (abs_nonneg _) hb₂)
        _ = (1 + b₂) ^ d * E := by rw [hpow_d]; ring
    exact mul_le_mul hleft hratio_le (abs_nonneg _) (mul_nonneg (by positivity) hE_nonneg)
  have hterm2 : |(A (n + 2) - At (n + 2)) + θ lastIdx * (At (n + 1) - A (n + 1))| ≤
      (1 + b₂) ^ d * E := by
    calc |(A (n + 2) - At (n + 2)) + θ lastIdx * (At (n + 1) - A (n + 1))|
        ≤ |At (n + 2) - A (n + 2)| + |θ lastIdx| * |At (n + 1) - A (n + 1)| := by
          rw [← abs_sub_comm (A (n + 2)), ← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + b₂) ^ (d - 1) * E + b₂ * ((1 + b₂) ^ (d - 1) * E) :=
          add_le_add hd2 (mul_le_mul (hθ.1 lastIdx).2 hd1 (abs_nonneg _) hb₂)
      _ = (1 + b₂) ^ d * E := by rw [hpow_d]; ring
  calc |((A (n + 2) - At (n + 2)) + θ lastIdx * (At (n + 1) - A (n + 1))) -
        ((A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)) * (A (n + 1) / A n)|
      ≤ |(A (n + 2) - At (n + 2)) + θ lastIdx * (At (n + 1) - A (n + 1))| +
        |((A (n + 1) - At (n + 1)) + θ lastIdx * (At n - A n)) * (A (n + 1) / A n)| :=
        abs_sub _ _
    _ ≤ (1 + b₂) ^ d * E + (1 + b₂) ^ d * E * (b₂ + ekApproxConst d b₂ c₁) :=
        add_le_add hterm2 hterm1
    _ = ekQuadConst d b₂ c₁ * E := by rw [ekQuadConst]; ring

private lemma intCast_eq_round_of_abs_sub_lt_half {z : ℤ} {r : ℝ} (h : |(z : ℝ) - r| < 1 / 2) :
    z = round r := by
  have h1 : |(z : ℝ) - (round r : ℝ)| < 1 := by
    calc |(z : ℝ) - (round r : ℝ)|
        ≤ |(z : ℝ) - r| + |r - (round r : ℝ)| := abs_sub_le (z : ℝ) r (round r : ℝ)
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h (abs_sub_round r)
      _ = 1 := by norm_num
  have h2 : |z - round r| < (1 : ℤ) := by exact_mod_cast h1
  rw [abs_lt] at h2
  omega

private lemma mem_Icc_ceil_floor_of_abs_sub_le {z : ℤ} {r B : ℝ} (h : |(z : ℝ) - r| ≤ B) :
    z ∈ Finset.Icc ⌈r - B⌉ ⌊r + B⌋ := by
  rw [Finset.mem_Icc, abs_le] at *
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

private lemma card_Icc_ceil_floor_le (r B : ℝ) :
    (Finset.Icc ⌈r - B⌉ ⌊r + B⌋).card ≤ Nat.ceil (2 * B) + 2 := by
  rw [Int.card_Icc]
  have h1 : (⌊r + B⌋ + 1 - ⌈r - B⌉ : ℝ) ≤ 2 * B + 2 := by
    linarith [Int.floor_le (r + B), Int.le_ceil (r - B)]
  have h2 : (⌊r + B⌋ + 1 - ⌈r - B⌉ : ℝ) ≤ (Nat.ceil (2 * B) + 2 : ℕ) := by
    push_cast; linarith [Nat.le_ceil (2 * B)]
  have h3 : ⌊r + B⌋ + 1 - ⌈r - B⌉ ≤ ((Nat.ceil (2 * B) + 2 : ℕ) : ℤ) := by exact_mod_cast h2
  omega

end QuantitativeBounds

/-! ### Erdős–Kahane interval covering lemma (`SAF13.tex` Lemma 2.4) -/

section CoveringLemma

private lemma exists_finset_cover_closedBall (c R r : ℝ) (hr : 0 < r) :
    ∃ S : Finset ℝ,
      S.card ≤ Nat.ceil (R / r) + 1 ∧
      Metric.closedBall c R ⊆ ⋃ x ∈ S, Metric.closedBall x r := by
  let M : ℕ := Nat.ceil (R / r) + 1
  let pt : ℕ → ℝ := fun k ↦ c - R + (2 * (k : ℝ) + 1) * r
  refine ⟨(Finset.range M).image pt, Finset.card_image_le.trans (by simp [M]), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
  have h0 : 0 ≤ y - (c - R) := by linarith
  let k : ℕ := Nat.floor ((y - (c - R)) / (2 * r))
  have hk_mul_le : 2 * (k : ℝ) * r ≤ y - (c - R) := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp
      (Nat.floor_le (div_nonneg h0 (by positivity)))
    linarith
  have hk_lt_mul : y - (c - R) < 2 * ((k : ℝ) + 1) * r := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp
      (Nat.lt_floor_add_one ((y - (c - R)) / (2 * r)))
    linarith
  have hk_lt_M : k < M := by
    have hk_Rr : (k : ℝ) ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have : (k : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (R / r)]
    exact Nat.cast_lt.mp this
  refine Set.mem_iUnion.mpr ⟨pt k, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_range.mpr hk_lt_M), ?_⟩⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [pt]
  constructor <;> linarith

private def seqToFun {N : ℕ} (κ : Fin N → ℤ) (m : ℕ) : ℤ :=
  if hm : 1 ≤ m ∧ m ≤ N then κ ⟨m - 1, by omega⟩ else 0

private lemma seqToFun_of_mem {N : ℕ} (κ : Fin N → ℤ) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ N) :
    seqToFun κ m = κ ⟨m - 1, by omega⟩ := by
  simp [seqToFun, hm1, hm2]

private def ekStepCandidates {d : ℕ} (θ' : Fin d → ℝ) (M_seq B₀ : ℕ) (B_quad : ℝ)
    (J : Finset ℕ) (m : ℕ) (κ : Fin m → ℤ) : Finset ℤ :=
  if M_seq ≤ m then
    let n := (m + 1) - (d + 1)
    let pred := ratPredictor θ' (seqToFun κ) n
    if ∀ r ∈ Finset.Iic (d + 1), n + r ∈ J then
      {round pred}
    else
      Finset.Icc ⌈pred - B_quad⌉ ⌊pred + B_quad⌋
  else
    Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)

private def ekValidPrefixes {d : ℕ} (θ' : Fin d → ℝ) (M_seq B₀ : ℕ) (B_quad : ℝ)
    (J : Finset ℕ) : (m : ℕ) → Finset (Fin m → ℤ)
  | 0 => {Fin.elim0}
  | m + 1 =>
    (ekValidPrefixes θ' M_seq B₀ B_quad J m).biUnion fun κ ↦
      (ekStepCandidates θ' M_seq B₀ B_quad J m κ).image
        (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℤ) κ)

private lemma card_ekValidPrefixes_le {d : ℕ} (θ' : Fin d → ℝ) (M_seq B₀ : ℕ)
    (B_quad : ℝ) (J : Finset ℕ) (N : ℕ) :
    let W : ℕ := max (2 * B₀ + 1) (Nat.ceil (2 * B_quad) + 2)
    (ekValidPrefixes θ' M_seq B₀ B_quad J N).card ≤
      W ^ ((Finset.range N).filter fun m ↦
        ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J)).card := by
  intro W
  induction N with
  | zero => simp [ekValidPrefixes]
  | succ m ih =>
    rw [ekValidPrefixes, Finset.range_add_one, Finset.filter_insert]
    have hstep_card : ∀ κ : Fin m → ℤ,
        ((ekStepCandidates θ' M_seq B₀ B_quad J m κ).image
          (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℤ) κ)).card ≤
          if ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) then W else 1 := by
      intro κ
      refine Finset.card_image_le.trans ?_
      unfold ekStepCandidates
      by_cases hm : M_seq ≤ m
      · by_cases hJ : ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J
        · have hnot : ¬ ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) :=
            not_not.mpr ⟨hm, hJ⟩
          simp only [hnot]
          simp only [hm, iff_true_intro hJ, ↓reduceIte, Finset.card_singleton, le_rfl]
        · have hnot : ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) :=
            fun h ↦ hJ h.2
          simp only [hnot]
          simp only [hm, ↓reduceIte]
          simp only [hJ, ↓reduceIte]
          exact (card_Icc_ceil_floor_le _ _).trans (Nat.le_max_right _ _)
      · have hnot : ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) :=
          fun h ↦ hm h.1
        simp only [hnot]
        simp only [hm, ↓reduceIte, Int.card_Icc]
        have : ((B₀ : ℤ) + 1 - -(B₀ : ℤ)) = ((2 * B₀ + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
        exact Nat.le_max_left _ _
    have hbi : ((ekValidPrefixes θ' M_seq B₀ B_quad J m).biUnion fun κ ↦
        (ekStepCandidates θ' M_seq B₀ B_quad J m κ).image
          (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℤ) κ)).card ≤
        (ekValidPrefixes θ' M_seq B₀ B_quad J m).card *
          (if ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) then
            W else 1) := by
      calc _ ≤ ∑ κ ∈ ekValidPrefixes θ' M_seq B₀ B_quad J m,
              ((ekStepCandidates θ' M_seq B₀ B_quad J m κ).image
                (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℤ) κ)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _κ ∈ ekValidPrefixes θ' M_seq B₀ B_quad J m,
              (if ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J) then
                W else 1) :=
            Finset.sum_le_sum fun κ _ ↦ hstep_card κ
        _ = _ := by simp
    refine hbi.trans ((Nat.mul_le_mul_right _ ih).trans ?_)
    split_ifs with hcond
    · simp
    · rw [Finset.card_insert_of_notMem (by simp), pow_succ]

private lemma card_badStep_filter_le {d M_seq : ℕ} (hM : d + 1 ≤ M_seq) (N : ℕ) (J : Finset ℕ) :
    ((Finset.range N).filter fun m ↦
      ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J)).card ≤
      M_seq + (d + 2) * ((Finset.Icc 1 N) \ J).card := by
  let S_init := (Finset.range N).filter fun m ↦ m < M_seq
  let S_bad := (Finset.Iic (d + 1) ×ˢ ((Finset.Icc 1 N) \ J)).image fun p ↦ p.2 + d - p.1
  have hsub : ((Finset.range N).filter fun m ↦
      ¬ (M_seq ≤ m ∧ ∀ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∈ J)) ⊆
      S_init ∪ S_bad := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_union]
    by_cases hlt : m < M_seq
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hlt⟩)
    · right
      push Not at hlt
      have hex : ∃ r ∈ Finset.Iic (d + 1), (m + 1) - (d + 1) + r ∉ J := by
        by_contra hall; push Not at hall; exact hm.2 ⟨hlt, hall⟩
      obtain ⟨r, hr, hrJ⟩ := hex
      have hr_le : r ≤ d + 1 := Finset.mem_Iic.mp hr
      have hmem_Icc : (m + 1) - (d + 1) + r ∈ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]; omega
      refine Finset.mem_image.mpr ⟨(r, (m + 1) - (d + 1) + r),
        Finset.mem_product.mpr ⟨hr, Finset.mem_sdiff.mpr ⟨hmem_Icc, hrJ⟩⟩, ?_⟩
      dsimp only
      omega
  have hinit_card : S_init.card ≤ M_seq := by
    calc S_init.card ≤ (Finset.range M_seq).card :=
          Finset.card_le_card fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      _ = M_seq := Finset.card_range M_seq
  have hbad_card : S_bad.card ≤ (d + 2) * ((Finset.Icc 1 N) \ J).card := by
    calc S_bad.card ≤ (Finset.Iic (d + 1) ×ˢ ((Finset.Icc 1 N) \ J)).card := Finset.card_image_le
      _ = (d + 2) * ((Finset.Icc 1 N) \ J).card := by rw [Finset.card_product, Nat.card_Iic]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (add_le_add hinit_card hbad_card))

private lemma card_goodSubsets_le {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (((Finset.Icc 1 N).powerset.filter fun J ↦ (1 - δ) * (N : ℝ) < (J.card : ℝ)).card : ℝ) ≤
      Real.exp ((Real.log (2 * Real.exp 1) / Real.log 2 + 1) * δ * Real.log (1 / δ) * (N : ℝ)) := by
  let k : ℕ := Nat.floor (δ * (N : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_gt2 : 2 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog_inv_gt : Real.log 2 < Real.log (1 / δ) := Real.log_lt_log zero_lt_two hinv_gt2
  have hlog_inv_pos : 0 < Real.log (1 / δ) := hlog2.trans hlog_inv_gt
  have hC1_pos : 0 < Real.log (2 * Real.exp 1) / Real.log 2 + 1 := by
    have : 0 < Real.log (2 * Real.exp 1) :=
      Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    positivity
  have hcomp_inj :
      ((Finset.Icc 1 N).powerset.filter fun J ↦ (1 - δ) * (N : ℝ) < (J.card : ℝ)).card ≤
        ((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ k).card := by
    refine Finset.card_le_card_of_injOn (fun J ↦ (Finset.Icc 1 N) \ J) (fun J hJ ↦ ?_)
      (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hJ.1, Nat.card_Icc, Nat.add_sub_cancel]
      have hJ_le : J.card ≤ N := (Finset.card_le_card hJ.1).trans (by rw [Nat.card_Icc]; omega)
      refine Nat.le_floor ?_
      rw [Nat.cast_sub hJ_le]
      linarith [hJ.2]
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hJ₁ hJ₂
      dsimp only at heq
      calc J₁ = (Finset.Icc 1 N) \ ((Finset.Icc 1 N) \ J₁) :=
            (Finset.sdiff_sdiff_eq_self hJ₁.1).symm
        _ = (Finset.Icc 1 N) \ ((Finset.Icc 1 N) \ J₂) := by rw [heq]
        _ = J₂ := Finset.sdiff_sdiff_eq_self hJ₂.1
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hcard_le1 :
        (((Finset.Icc 1 N).powerset.filter fun J ↦ (1 - δ) * (N : ℝ) < (J.card : ℝ)).card : ℝ) ≤
          1 := by
      have h1 : ((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ 0).card ≤ 1 := by
        refine (Finset.card_le_card (t := {∅}) fun B hB ↦ ?_).trans (by simp)
        rw [Finset.mem_filter] at hB
        rw [Finset.mem_singleton]
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB.2)
      exact_mod_cast hcomp_inj.trans (hk0 ▸ h1)
    exact hcard_le1.trans (Real.one_le_exp (by positivity))
  · have hkN : k ≤ N := Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans (by nlinarith))
    have hpow_sum :
        (((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ k).card : ℝ) ≤
          ∑ i ∈ Finset.Iic k, (N.choose i : ℝ) := by
      have hbi : ((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ k) ⊆
          (Finset.Iic k).biUnion fun i ↦ (Finset.Icc 1 N).powersetCard i := by
        intro B hB
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_Iic.mpr hB.2,
          Finset.mem_powersetCard.mpr ⟨hB.1, rfl⟩⟩
      have hcard_nat : ((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ k).card ≤
          ∑ i ∈ Finset.Iic k, N.choose i := by
        calc _ ≤ ((Finset.Iic k).biUnion fun i ↦ (Finset.Icc 1 N).powersetCard i).card :=
              Finset.card_le_card hbi
          _ ≤ ∑ i ∈ Finset.Iic k, ((Finset.Icc 1 N).powersetCard i).card := Finset.card_biUnion_le
          _ = ∑ i ∈ Finset.Iic k, N.choose i := Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast hcard_nat
    have hk_half : δ * (N : ℝ) / 2 ≤ (k : ℝ) := by
      have hlt : δ * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    have hbase_le : Real.exp 1 * (N : ℝ) / (k : ℝ) ≤ 2 * Real.exp 1 / δ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        by_contra hN0
        push Not at hN0
        have : N = 0 := Nat.eq_zero_of_le_zero
          (Nat.cast_le.mp (show (N : ℝ) ≤ (0 : ℕ) by simpa using hN0))
        subst this
        simp [k] at hk_pos
      calc Real.exp 1 * (N : ℝ) / (k : ℝ)
          ≤ Real.exp 1 * (N : ℝ) / (δ * (N : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hk_half
        _ = 2 * Real.exp 1 / δ := by field_simp
    have hbase_gt1 : 1 < 2 * Real.exp 1 / δ := by
      rw [one_lt_div hδ0]; linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    have hk_le_dN : (k : ℝ) ≤ δ * (N : ℝ) := Nat.floor_le (by positivity)
    calc (((Finset.Icc 1 N).powerset.filter fun J ↦ (1 - δ) * (N : ℝ) < (J.card : ℝ)).card : ℝ)
        ≤ (((Finset.Icc 1 N).powerset.filter fun B ↦ B.card ≤ k).card : ℝ) := by
          exact_mod_cast hcomp_inj
      _ ≤ ∑ i ∈ Finset.Iic k, (N.choose i : ℝ) := hpow_sum
      _ ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := Finset.sum_Iic_choose_le hk_pos hkN
      _ ≤ (2 * Real.exp 1 / δ) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
      _ = (2 * Real.exp 1 / δ) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ ≤ (2 * Real.exp 1 / δ) ^ (δ * (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hk_le_dN
      _ = Real.exp (Real.log (2 * Real.exp 1 / δ) * (δ * (N : ℝ))) :=
          Real.rpow_def_of_pos (zero_lt_one.trans hbase_gt1) _
      _ ≤ Real.exp (((Real.log (2 * Real.exp 1) / Real.log 2 + 1) * Real.log (1 / δ)) *
            (δ * (N : ℝ))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rw [div_eq_mul_inv, ← one_div, Real.log_mul (by positivity) (by positivity)]
          have hmul : Real.log (2 * Real.exp 1) ≤
              (Real.log (2 * Real.exp 1) / Real.log 2) * Real.log (1 / δ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hlog_inv_gt.le
              (Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]))
          linarith
      _ = Real.exp ((Real.log (2 * Real.exp 1) / Real.log 2 + 1) *
            δ * Real.log (1 / δ) * (N : ℝ)) := by ring_nf

/-- **Erdős–Kahane covering lemma** (`SAF13.tex` Lemma 2.4): there exist
constants `ρ > 0`, `C₀ > 0`, and `C > 0` depending only on `d, b₁, b₂, c₁` such that for every
coordinate `j : Fin d`, every slice parameter `θ'`, every scale `N ≥ 1`, and every
`δ ∈ (0, 1 / 2)`, the slice `badSliceCoord d b₁ b₂ c₁ δ ρ N j θ'` can be covered by at most
`C₀ * Real.exp (C * δ * Real.log (1 / δ) * N)` closed intervals of radius `b₁ ^ (- (N : ℤ))`. -/
theorem exists_cover_badSliceCoord {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) :
    ∃ ρ > 0, ∃ C₀ > 0, ∃ C > 0,
      ∀ (j : Fin d) (θ' : EuclideanSpace ℝ (Fin d)) {N : ℕ}, 1 ≤ N →
        ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ∃ S : Finset ℝ,
          (S.card : ℝ) ≤ C₀ * Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) ∧
          badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' ⊆
            ⋃ c ∈ S, Metric.closedBall c (b₁ ^ (- (N : ℤ))) := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hb₂ : 0 ≤ b₂ := by linarith
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  let ρ : ℝ := ekRho d b₂ c₁
  have hρ_pos : 0 < ρ := ekRho_pos d hb₂ hc₁
  let n₀ : ℕ := ekThreshold d b₁ b₂ c₁
  let M_seq : ℕ := max (n₀ + d) (d + 1)
  have hM_seq_ge : d + 1 ≤ M_seq := le_max_right _ _
  let B₀ : ℕ := Nat.ceil ((d : ℝ) * b₂ ^ (M_seq + 1) + 1)
  let B_quad : ℝ := ekQuadConst d b₂ c₁ / 2
  have hB_quad : 0 ≤ B_quad := mul_nonneg (ekQuadConst_pos d hb₂ hc₁).le (by norm_num)
  let W : ℕ := max (2 * B₀ + 1) (Nat.ceil (2 * B_quad) + 2)
  have hW_ge1 : 1 ≤ W := (Nat.le_max_left _ _).trans' (by omega)
  let R_mult : ℝ := ekApproxConst d b₂ c₁ * b₁ ^ (d + 1)
  have hR_mult_pos : 0 < R_mult := mul_pos (ekApproxConst_pos d hb₂ hc₁) (pow_pos hb₁_pos _)
  let M_rad : ℕ := Nat.ceil R_mult + 1
  let M_init : ℕ := Nat.ceil (b₂ * b₁ ^ M_seq) + 1
  let C₀ : ℝ := max (M_init : ℝ) ((M_rad : ℝ) * (W : ℝ) ^ M_seq) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let C₁ : ℝ := Real.log (2 * Real.exp 1) / Real.log 2 + 1
  let C : ℝ := C₁ + (d + 2 : ℝ) * Real.log (W : ℝ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC1_pos : 0 < C₁ := by
    have : 0 < Real.log (2 * Real.exp 1) :=
      Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    positivity
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW_ge1)
    positivity
  refine ⟨ρ, hρ_pos, C₀, hC₀_pos, C, hC_pos, fun j θ' {N} _hN {δ} hδ ↦ ?_⟩
  rw [badSliceCoord_eq_last b₁ b₂ c₁ δ ρ N j θ']
  set θ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (θ'.ofLp ∘ Equiv.swap j lastIdx)
  have hlog_inv_gt : Real.log 2 < Real.log (1 / δ) := by
    refine Real.log_lt_log zero_lt_two ?_
    rw [lt_div_iff₀ hδ.1]; linarith [hδ.2]
  have hlog_inv_pos : 0 < Real.log (1 / δ) := hlog2.trans hlog_inv_gt
  have hr_pos : 0 < b₁ ^ (- (N : ℤ)) := zpow_pos hb₁_pos _
  by_cases hNM : N ≤ M_seq
  · obtain ⟨S, hScard, hScover⟩ := exists_finset_cover_closedBall 0 b₂ (b₁ ^ (- (N : ℤ))) hr_pos
    refine ⟨S, ?_, fun t ht ↦ hScover ?_⟩
    · have hdiv_le : b₂ / b₁ ^ (- (N : ℤ)) ≤ b₂ * b₁ ^ M_seq := by
        rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb₁.le hNM) hb₂
      have hceil_le : Nat.ceil (b₂ / b₁ ^ (- (N : ℤ))) ≤ Nat.ceil (b₂ * b₁ ^ M_seq) :=
        Nat.ceil_le.mpr (hdiv_le.trans (Nat.le_ceil _))
      have hS_le_C₀ : (S.card : ℝ) ≤ C₀ := by
        have h1 : (S.card : ℝ) ≤ (M_init : ℝ) := by
          exact_mod_cast hScard.trans (Nat.add_le_add_right hceil_le 1)
        linarith [le_max_left (M_init : ℝ) ((M_rad : ℝ) * (W : ℝ) ^ M_seq)]
      exact hS_le_C₀.trans (le_mul_of_one_le_right hC₀_pos.le
        (Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hδ.1.le)
          hlog_inv_pos.le) (Nat.cast_nonneg _))))
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hbox := ((mem_badSetAtScaleCoord_iff.mp (mem_badSliceCoord_iff.mp ht)).1.1 lastIdx).2
      simpa [lastIdx] using hbox
  · push Not at hNM
    let goodSubsets := (Finset.Icc 1 N).powerset.filter fun J ↦ (1 - δ) * (N : ℝ) < (J.card : ℝ)
    let allSeqs := goodSubsets.biUnion fun J ↦ ekValidPrefixes θ₀.ofLp M_seq B₀ B_quad J N
    let n_last : ℕ := N - (d + 1)
    let centerOf : (Fin N → ℤ) → ℝ := fun κ ↦
      divDiffZ θ₀.ofLp (seqToFun κ) (d - 1) (n_last + 1) /
        divDiffZ θ₀.ofLp (seqToFun κ) (d - 1) n_last
    let R_ball : ℝ := R_mult * b₁ ^ (- (N : ℤ))
    choose coverOf hcover_card hcover_sub using fun κ : Fin N → ℤ ↦
      exists_finset_cover_closedBall (centerOf κ) R_ball (b₁ ^ (- (N : ℤ))) hr_pos
    refine ⟨allSeqs.biUnion coverOf, ?_, ?_⟩
    · have hall_card : (allSeqs.card : ℝ) ≤
          (W : ℝ) ^ M_seq * Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) := by
        have h1 : allSeqs.card ≤
            ∑ J ∈ goodSubsets, (ekValidPrefixes θ₀.ofLp M_seq B₀ B_quad J N).card :=
          Finset.card_biUnion_le
        have h2 : ∑ J ∈ goodSubsets, (ekValidPrefixes θ₀.ofLp M_seq B₀ B_quad J N).card ≤
            goodSubsets.card * W ^ (M_seq + (d + 2) * Nat.floor (δ * (N : ℝ))) := by
          calc _ ≤ ∑ _J ∈ goodSubsets, W ^ (M_seq + (d + 2) * Nat.floor (δ * (N : ℝ))) := by
                refine Finset.sum_le_sum fun J hJ ↦ ?_
                refine (card_ekValidPrefixes_le θ₀.ofLp M_seq B₀ B_quad J N).trans ?_
                refine Nat.pow_le_pow_right hW_ge1 ((card_badStep_filter_le hM_seq_ge N J).trans ?_)
                refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
                rw [Finset.mem_filter, Finset.mem_powerset] at hJ
                rw [Finset.card_sdiff_of_subset hJ.1, Nat.card_Icc, Nat.add_sub_cancel]
                have hJ_le : J.card ≤ N :=
                  (Finset.card_le_card hJ.1).trans (by rw [Nat.card_Icc]; omega)
                refine Nat.le_floor ?_
                rw [Nat.cast_sub hJ_le]; linarith [hJ.2]
            _ = _ := by simp
        have h2_real : (allSeqs.card : ℝ) ≤
            (goodSubsets.card : ℝ) * (W : ℝ) ^ (M_seq + (d + 2) * Nat.floor (δ * (N : ℝ))) := by
          exact_mod_cast h1.trans h2
        have hW_pos_real : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
        have hW_log_nonneg : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW_ge1)
        have hW_pow : (W : ℝ) ^ (M_seq + (d + 2) * Nat.floor (δ * (N : ℝ))) ≤
            (W : ℝ) ^ M_seq * Real.exp (((d + 2 : ℝ) * Real.log (W : ℝ) / Real.log 2) *
              δ * Real.log (1 / δ) * (N : ℝ)) := by
          rw [pow_add]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hW_pos_real.le _)
          have hfl : ((d + 2) * Nat.floor (δ * (N : ℝ)) : ℝ) ≤ (d + 2 : ℝ) * (δ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Nat.floor_le (mul_nonneg hδ.1.le (Nat.cast_nonneg _))) (by positivity)
          calc ((W : ℝ) ^ ((d + 2) * Nat.floor (δ * (N : ℝ))))
              = (W : ℝ) ^ (((d + 2) * Nat.floor (δ * (N : ℝ)) : ℕ) : ℝ) :=
                (Real.rpow_natCast _ _).symm
            _ ≤ (W : ℝ) ^ ((d + 2 : ℝ) * (δ * (N : ℝ))) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hW_ge1) (by exact_mod_cast hfl)
            _ = Real.exp (Real.log (W : ℝ) * ((d + 2 : ℝ) * (δ * (N : ℝ)))) :=
                Real.rpow_def_of_pos hW_pos_real _
            _ ≤ Real.exp (((d + 2 : ℝ) * Real.log (W : ℝ) / Real.log 2) *
                  δ * Real.log (1 / δ) * (N : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have h1_le : 1 ≤ Real.log (1 / δ) / Real.log 2 :=
                  (one_le_div hlog2).mpr hlog_inv_gt.le
                have hpre_nonneg : 0 ≤ Real.log (W : ℝ) * (d + 2 : ℝ) * δ * (N : ℝ) :=
                  mul_nonneg (mul_nonneg (mul_nonneg hW_log_nonneg (by positivity)) hδ.1.le)
                    (Nat.cast_nonneg _)
                calc Real.log (W : ℝ) * ((d + 2 : ℝ) * (δ * (N : ℝ)))
                    = (Real.log (W : ℝ) * (d + 2 : ℝ) * δ * (N : ℝ)) * 1 := by ring
                  _ ≤ (Real.log (W : ℝ) * (d + 2 : ℝ) * δ * (N : ℝ)) *
                        (Real.log (1 / δ) / Real.log 2) :=
                      mul_le_mul_of_nonneg_left h1_le hpre_nonneg
                  _ = ((d + 2 : ℝ) * Real.log (W : ℝ) / Real.log 2) *
                        δ * Real.log (1 / δ) * (N : ℝ) := by ring
        have hgood : (goodSubsets.card : ℝ) ≤
            Real.exp (C₁ * δ * Real.log (1 / δ) * (N : ℝ)) := card_goodSubsets_le hδ.1 hδ.2
        have hprod := mul_le_mul hgood hW_pow
          (pow_nonneg hW_pos_real.le _) (Real.exp_nonneg _)
        refine h2_real.trans (hprod.trans_eq ?_)
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        dsimp [C]
        ring
      have hdiv_r : R_ball / b₁ ^ (- (N : ℤ)) = R_mult := by
        dsimp [R_ball]; exact mul_div_cancel_right₀ R_mult hr_pos.ne'
      have hbi_le : ((allSeqs.biUnion coverOf).card : ℝ) ≤ (allSeqs.card : ℝ) * (M_rad : ℝ) := by
        have h1 : (allSeqs.biUnion coverOf).card ≤ ∑ κ ∈ allSeqs, (coverOf κ).card :=
          Finset.card_biUnion_le
        have h2 : ∑ κ ∈ allSeqs, (coverOf κ).card ≤ allSeqs.card * M_rad := by
          calc ∑ κ ∈ allSeqs, (coverOf κ).card
              ≤ ∑ _κ ∈ allSeqs, (⌈R_ball / b₁ ^ (- (N : ℤ))⌉₊ + 1) :=
                Finset.sum_le_sum fun κ _ ↦ hcover_card κ
            _ = allSeqs.card * M_rad := by rw [hdiv_r]; simp [M_rad]
        exact_mod_cast h1.trans h2
      have hC₀_ge : (M_rad : ℝ) * (W : ℝ) ^ M_seq ≤ C₀ := by
        linarith [le_max_right (M_init : ℝ) ((M_rad : ℝ) * (W : ℝ) ^ M_seq)]
      calc ((allSeqs.biUnion coverOf).card : ℝ)
          ≤ (allSeqs.card : ℝ) * (M_rad : ℝ) := hbi_le
        _ ≤ ((W : ℝ) ^ M_seq * Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ))) * (M_rad : ℝ) :=
            mul_le_mul_of_nonneg_right hall_card (Nat.cast_nonneg _)
        _ = ((M_rad : ℝ) * (W : ℝ) ^ M_seq) *
              Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) := by ring
        _ ≤ C₀ * Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hC₀_ge (Real.exp_nonneg _)
    · intro t ht
      obtain ⟨hH, η, h1, hdom, hb2, hcard⟩ :=
        mem_badSetAtScaleCoord_iff.mp (mem_badSliceCoord_iff.mp ht)
      let θ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update θ₀.ofLp lastIdx t)
      let y : ℕ → ℝ := fun m ↦ ∑ k : Fin d, η k * θ k ^ m
      let K : ℕ → ℤ := fun m ↦ nearestInt (y m)
      let J : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ Real.distToInt (y n) < ρ
      have hJ_good : J ∈ goodSubsets := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.filter_subset _ _, hcard⟩
      let κ : Fin N → ℤ := fun i ↦ K (i.1 + 1)
      have hθ_agree : ∀ r < d - 1, ∀ hr : r < d, θ₀.ofLp ⟨r, hr⟩ = θ.ofLp ⟨r, hr⟩ := by
        intro r hr hrd
        have hne : (⟨r, hrd⟩ : Fin d) ≠ lastIdx := fun h ↦ by
          have : r = d - 1 := congrArg Fin.val h; omega
        simp [θ, Function.update_of_ne hne]
      have hκ_mem : κ ∈ ekValidPrefixes θ₀.ofLp M_seq B₀ B_quad J N := by
        suffices hpref : ∀ m ≤ N, (fun i : Fin m ↦ K (i.1 + 1)) ∈
            ekValidPrefixes θ₀.ofLp M_seq B₀ B_quad J m from hpref N le_rfl
        intro m hm
        induction m with
        | zero =>
          simp only [ekValidPrefixes, Finset.mem_singleton]
          ext i
          exact Fin.elim0 i
        | succ m ih =>
          have hmN : m < N := Nat.lt_of_succ_le hm
          have hsnoc : (fun i : Fin (m + 1) ↦ K (i.1 + 1)) =
              Fin.snoc (fun i : Fin m ↦ K (i.1 + 1)) (K (m + 1)) := by
            ext i; refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
          rw [hsnoc, ekValidPrefixes, Finset.mem_biUnion]
          refine ⟨fun i : Fin m ↦ K (i.1 + 1), ih hmN.le, Finset.mem_image_of_mem _ ?_⟩
          set κm : Fin m → ℤ := fun i ↦ K (i.1 + 1)
          unfold ekStepCandidates
          by_cases hm_seq : M_seq ≤ m
          · simp only [hm_seq, ↓reduceIte]
            set n : ℕ := (m + 1) - (d + 1)
            have hn_ge_n0 : n₀ ≤ n := by have : n₀ + d ≤ M_seq := le_max_left _ _; omega
            have hn_ge1 : 1 ≤ n := by omega
            have hnd_eq : n + d + 1 = m + 1 := by omega
            have hpred_eq : ratPredictor θ₀.ofLp (seqToFun κm) n = ratPredictor θ.ofLp K n := by
              refine ratPredictor_congr hθ_agree fun s hs ↦ ?_
              rw [seqToFun_of_mem κm (by omega) (by omega)]
              dsimp [κm]
              have hidx : n + s - 1 + 1 = n + s := by omega
              exact congrArg K hidx
            have hquad := abs_intCast_sub_ratPredictor_le hb₁ hb₁₂ hc₁ hH h1 hn_ge_n0
            change |(K (n + d + 1) : ℝ) - ratPredictor θ.ofLp K n| ≤ _ at hquad
            rw [hnd_eq, ← hpred_eq] at hquad
            split_ifs with hJ_win
            · rw [Finset.mem_singleton]
              have hsup_lt : (Finset.Iic (d + 1)).sup' Finset.nonempty_Iic
                  (fun r ↦ |y (n + r) - K (n + r)|) < ρ := by
                rw [Finset.sup'_lt_iff]
                intro r hr
                have hrJ := (Finset.mem_filter.mp (hJ_win r hr)).2
                simpa [K, abs_sub_nearestInt_eq_distToInt] using hrJ
              have hlt_half : |(K (m + 1) : ℝ) - ratPredictor θ₀.ofLp (seqToFun κm) n| < 1 / 2 := by
                have hle_rho : ekQuadConst d b₂ c₁ * ρ ≤ 1 / 3 := by
                  have h1' : ρ ≤ 1 / (3 * ekQuadConst d b₂ c₁) := min_le_right _ _
                  have hq := ekQuadConst_pos d hb₂ hc₁
                  calc ekQuadConst d b₂ c₁ * ρ
                      ≤ ekQuadConst d b₂ c₁ * (1 / (3 * ekQuadConst d b₂ c₁)) :=
                        mul_le_mul_of_nonneg_left h1' hq.le
                    _ = 1 / 3 := by field_simp
                have hlt_rho := mul_lt_mul_of_pos_left hsup_lt (ekQuadConst_pos d hb₂ hc₁)
                linarith
              exact intCast_eq_round_of_abs_sub_lt_half hlt_half
            · have hsup_le : (Finset.Iic (d + 1)).sup' Finset.nonempty_Iic
                  (fun r ↦ |y (n + r) - K (n + r)|) ≤ 1 / 2 :=
                Finset.sup'_le _ _ fun r _ ↦ abs_sub_nearestInt_le_half _
              have hle_B : |(K (m + 1) : ℝ) - ratPredictor θ₀.ofLp (seqToFun κm) n| ≤ B_quad := by
                have := hquad.trans
                  (mul_le_mul_of_nonneg_left hsup_le (ekQuadConst_pos d hb₂ hc₁).le)
                dsimp [B_quad]; linarith
              exact mem_Icc_ceil_floor_of_abs_sub_le hle_B
          · simp only [hm_seq, ↓reduceIte]; push Not at hm_seq
            have hy_bound : |y (m + 1)| ≤ (d : ℝ) * b₂ ^ (M_seq + 1) := by
              calc |y (m + 1)|
                  ≤ ∑ k : Fin d, |η k * θ k ^ (m + 1)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _k : Fin d, b₂ ^ (M_seq + 1) := by
                    refine Finset.sum_le_sum fun k _ ↦ ?_
                    rw [abs_mul, abs_pow]
                    have hηk : |η k| ≤ b₂ :=
                      (Real.norm_eq_abs _ ▸ norm_le_pi_norm η.ofLp k).trans hb2
                    have hθk : |θ k| ^ (m + 1) ≤ b₂ ^ (m + 1) :=
                      pow_le_pow_left₀ (abs_nonneg _) (hH.1 k).2 (m + 1)
                    calc |η k| * |θ k| ^ (m + 1)
                        ≤ b₂ * b₂ ^ (m + 1) := mul_le_mul hηk hθk (pow_nonneg (abs_nonneg _) _) hb₂
                      _ = b₂ ^ (m + 2) := by rw [pow_succ']; ring
                      _ ≤ b₂ ^ (M_seq + 1) := pow_le_pow_right₀ (hb₁.le.trans hb₁₂) (by omega)
                _ = (d : ℝ) * b₂ ^ (M_seq + 1) := by simp
            have hK_abs : |(K (m + 1) : ℝ)| ≤ (B₀ : ℝ) := by
              have h1' : |(K (m + 1) : ℝ) - y (m + 1)| ≤ 1 / 2 := by
                rw [abs_sub_comm]; exact abs_sub_nearestInt_le_half _
              have h2' := abs_sub_abs_le_abs_sub (K (m + 1) : ℝ) (y (m + 1))
              have h3' : (d : ℝ) * b₂ ^ (M_seq + 1) + 1 ≤ (B₀ : ℝ) := Nat.le_ceil _
              linarith
            rw [Finset.mem_Icc, abs_le] at *
            exact ⟨by exact_mod_cast hK_abs.1, by exact_mod_cast hK_abs.2⟩
      have hκ_all : κ ∈ allSeqs := Finset.mem_biUnion.mpr ⟨J, hJ_good, hκ_mem⟩
      refine Set.mem_iUnion₂.mpr ?_
      have ht_ball : t ∈ Metric.closedBall (centerOf κ) R_ball := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
        have hn_last_ge : n₀ ≤ n_last := by
          have : n₀ + d ≤ M_seq := le_max_left _ _; dsimp [n_last]; omega
        have hcenter_eq : centerOf κ =
            divDiffZ θ.ofLp K (d - 1) (n_last + 1) / divDiffZ θ.ofLp K (d - 1) n_last := by
          dsimp [centerOf]
          congr 1
          · refine divDiff_congr hθ_agree fun m hm ↦ ?_
            rw [seqToFun_of_mem κ (by omega) (by dsimp [n_last]; omega)]
            dsimp [κ]
            have hidx : n_last + 1 + m - 1 + 1 = n_last + 1 + m := by omega
            exact congrArg (fun idx ↦ (K idx : ℝ)) hidx
          · refine divDiff_congr hθ_agree fun m hm ↦ ?_
            rw [seqToFun_of_mem κ (by dsimp [n_last]; omega) (by dsimp [n_last]; omega)]
            dsimp [κ]
            have hidx : n_last + m - 1 + 1 = n_last + m := by omega
            exact congrArg (fun idx ↦ (K idx : ℝ)) hidx
        have happrox := abs_divDiffZ_ratio_sub_le hb₁ hb₁₂ hc₁ hH h1 hn_last_ge
        have hθ_last : θ lastIdx = t := by simp [θ]
        rw [hcenter_eq]
        have happrox' : |divDiffZ θ.ofLp K (d - 1) (n_last + 1) /
            divDiffZ θ.ofLp K (d - 1) n_last - t| ≤
              ekApproxConst d b₂ c₁ * b₁ ^ (- (n_last : ℤ)) := by
          simpa [hθ_last] using happrox
        have hzpow_le : b₁ ^ (- (n_last : ℤ)) ≤ b₁ ^ (d + 1) * b₁ ^ (- (N : ℤ)) := by
          have hexp : (- (n_last : ℤ)) ≤ ((d + 1 : ℕ) : ℤ) + (- (N : ℤ)) := by
            dsimp [n_last]; omega
          calc b₁ ^ (- (n_last : ℤ))
              ≤ b₁ ^ (((d + 1 : ℕ) : ℤ) + (- (N : ℤ))) := zpow_le_zpow_right₀ hb₁.le hexp
            _ = b₁ ^ (d + 1) * b₁ ^ (- (N : ℤ)) := by rw [zpow_add₀ hb₁_pos.ne', zpow_natCast]
        calc |divDiffZ θ.ofLp K (d - 1) (n_last + 1) / divDiffZ θ.ofLp K (d - 1) n_last - t|
            ≤ ekApproxConst d b₂ c₁ * b₁ ^ (- (n_last : ℤ)) := happrox'
          _ ≤ ekApproxConst d b₂ c₁ * (b₁ ^ (d + 1) * b₁ ^ (- (N : ℤ))) :=
              mul_le_mul_of_nonneg_left hzpow_le (ekApproxConst_pos d hb₂ hc₁).le
          _ = R_ball := by dsimp [R_ball, R_mult]; ring
      obtain ⟨c, hcS, htc⟩ := Set.mem_iUnion₂.mp (hcover_sub κ ht_ball)
      exact ⟨c, Finset.mem_biUnion.mpr ⟨κ, hκ_all, hcS⟩, htc⟩

/-- Asymptotic form of the Erdős–Kahane covering lemma (`SAF13.tex` line 658): for fixed
`δ ∈ (0, 1 / 2)` and all sufficiently large `N`, the prefactor `C₀` is absorbed into the
exponent, yielding a cover by at most `Real.exp (C * δ * Real.log (1 / δ) * N)` closed
intervals of radius `b₁ ^ (- (N : ℤ))`. -/
theorem exists_cover_badSliceCoord_eventually {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) :
    ∃ ρ > 0, ∃ C > 0, ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ N₀ : ℕ, ∀ (j : Fin d) (θ' : EuclideanSpace ℝ (Fin d)) {N : ℕ}, N₀ ≤ N →
        ∃ S : Finset ℝ,
          (S.card : ℝ) ≤ Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) ∧
          badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' ⊆
            ⋃ c ∈ S, Metric.closedBall c (b₁ ^ (- (N : ℤ))) := by
  obtain ⟨ρ, hρ, C₀, hC₀, C, hC, hcov⟩ := exists_cover_badSliceCoord (d := d) hb₁ hb₁₂ hc₁
  refine ⟨ρ, hρ, C + 1, by linarith, fun {δ} hδ ↦ ?_⟩
  have hlog_inv : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ.1]; linarith [hδ.2]
  have hrate : 0 < δ * Real.log (1 / δ) := mul_pos hδ.1 hlog_inv
  let N₀ : ℕ := Nat.max 1 (Nat.ceil (Real.log C₀ / (δ * Real.log (1 / δ))))
  refine ⟨N₀, fun j θ' {N} hN ↦ ?_⟩
  obtain ⟨S, hScard, hSsub⟩ := hcov j θ' ((le_max_left _ _).trans hN) hδ
  refine ⟨S, ?_, hSsub⟩
  have hN_ge : Real.log C₀ / (δ * Real.log (1 / δ)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hlogC₀ : Real.log C₀ ≤ δ * Real.log (1 / δ) * (N : ℝ) := by
    have := (div_le_iff₀ hrate).mp hN_ge; linarith
  have hC₀_le : C₀ ≤ Real.exp (δ * Real.log (1 / δ) * (N : ℝ)) := by
    calc C₀ = Real.exp (Real.log C₀) := (Real.exp_log hC₀).symm
      _ ≤ Real.exp (δ * Real.log (1 / δ) * (N : ℝ)) := Real.exp_le_exp.mpr hlogC₀
  calc (S.card : ℝ)
      ≤ C₀ * Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) := hScard
    _ ≤ Real.exp (δ * Real.log (1 / δ) * (N : ℝ)) *
          Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hC₀_le (Real.exp_nonneg _)
    _ = Real.exp ((C + 1) * δ * Real.log (1 / δ) * (N : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

end CoveringLemma

end Papers.arxiv_2105_08129
