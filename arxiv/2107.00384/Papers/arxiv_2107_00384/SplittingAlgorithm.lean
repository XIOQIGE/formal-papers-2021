module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00384.Regularization

/-!
# Quadratic Splitting Objective and Alternating Minimization Iterates

Formalizes the quadratic penalty splitting reformulation, two-block alternating minimization
subproblems and iterates, strong convexity of the `\Xi`-subproblem for `1 ≤ q`, boundedness and
subsequential convergence for `0 < q`, and cluster-point coordinatewise global minimality for all
`0 < q` in Section 4 of A. Buccini and P. Díaz de Alba, *A variational non-linear constrained
model for the inversion of FDEM data* (`paper.tex`, lines 289–308).

## Main declarations

* **Quadratic splitting (`\label{eq:modelnoise_alt}`)**: `fdemSplittingEnergy`,
  `fdemSplittingObj`, `continuous_fdemSplittingEnergy`, `lowerSemicontinuous_fdemSplittingObj`,
  `exists_isMin_fdemSplittingObj`.
* **Subproblems & strong convexity (`\label{eq:alt_min}`)**: `sigmaSubproblemEnergy`,
  `sigmaSubproblemObj`, `xiSubproblemEnergy`, `exists_isMin_sigmaSubproblemObj`,
  `exists_isMin_xiSubproblemEnergy`, `convexOn_rpowSum_of_one_le`,
  `xiSubproblemEnergy_strong_convex_min_bound`, `existsUnique_isMin_xiSubproblemEnergy_of_one_le`.
* **Alternating minimization & cluster optimality**: `IsAltMinSeq`, `exists_isAltMinSeq`,
  `isAltMinSeq_mem_nonnegMatCone`, `altMinSeq_energy_antitone`, `altMinSeq_energy_le_of_le`,
  `exists_subseq_tendsto_isAltMinSeq`, `tendsto_frobeniusNormSq_diff_isAltMinSeq_of_one_le`,
  `isCoordMin_cluster_isAltMinSeq`.

## Source correspondence

* `paper.tex`, Section 4 (`\label{sect:min}`,
  `\label{eq:modelnoise_alt}`, `\label{eq:alt_min}`, lines 289–308).

## Formalization notes

See `Papers.arxiv_2107_00384.SplittingStationarity` and `README.md#formalization-notes`
for Note 1 (`paper.tex:294, 301–308`).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Compactness, norm, and lower semicontinuity helpers -/

section Helpers

private lemma entry_sq_le_frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) (i : ι) (j : κ) : S i j ^ 2 ≤ frobeniusNormSq S := by
  rw [frobeniusNormSq_def]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (S i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

private lemma frobeniusNormSq_le_of_mul_sub_le {n N : ℕ} {β M : ℝ} (hβ : 0 < β)
    {A B : Matrix (Fin n) (Fin N) ℝ} (h : (β / 2) * frobeniusNormSq (A - B) ≤ M) :
    frobeniusNormSq A ≤ 2 * ((2 / β) * max M 0) + 2 * frobeniusNormSq B := by
  have hmul := mul_le_mul_of_nonneg_left (h.trans (le_max_left M 0)) (div_pos two_pos hβ).le
  rw [show (2 / β) * ((β / 2) * frobeniusNormSq (A - B)) = frobeniusNormSq (A - B) by
    field_simp [hβ.ne']] at hmul
  have hsum : frobeniusNormSq A ≤ 2 * frobeniusNormSq (A - B) + 2 * frobeniusNormSq B := by
    rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [Matrix.sub_apply]; nlinarith [sq_nonneg (A i j - 2 * B i j)]
  linarith

private lemma firstCountableTopology_matrix (n N : ℕ) :
    FirstCountableTopology (Matrix (Fin n) (Fin N) ℝ) := by
  change FirstCountableTopology (Fin n → Fin N → ℝ); infer_instance

private lemma mapClusterPt_of_subseq {α : Type*} [TopologicalSpace α] {u : ℕ → α} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {x : α} (hx : Tendsto (u ∘ φ) atTop (𝓝 x)) : MapClusterPt x atTop u :=
  hx.mapClusterPt.clusterPt.mono (Filter.map_mono hφ.tendsto_atTop)

private lemma tendsto_uncurry {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α → β → γ} (hF : Continuous (fun p : α × β ↦ F p.1 p.2))
    {u : ℕ → α} {v : ℕ → β} {a : α} {b : β}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k ↦ F (u k) (v k)) atTop (𝓝 (F a b)) :=
  hF.continuousAt.tendsto.comp (hu.prodMk_nhds hv)

/-- Compactness of closed matrix sets with uniformly bounded `frobeniusNormSq`. -/
theorem isCompact_of_isClosed_frobeniusNormSq_le {n N : ℕ}
    {K : Set (Matrix (Fin n) (Fin N) ℝ)} (hK : IsClosed K) {C : ℝ}
    (hC : ∀ S ∈ K, frobeniusNormSq S ≤ C) : IsCompact K :=
  (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_Icc (a := -Real.sqrt C) (b := Real.sqrt C)).of_isClosed_subset hK fun S hS i _ j _ ↦
      abs_le.mp (Real.abs_le_sqrt ((entry_sq_le_frobeniusNormSq S i j).trans (hC S hS)))

private lemma isCompact_sublevel_of_mul_sub_le {n N : ℕ} {E : Matrix (Fin n) (Fin N) ℝ → ℝ}
    (hE : Continuous E) {C : Set (Matrix (Fin n) (Fin N) ℝ)} (hC : IsClosed C) {β M : ℝ}
    (hβ : 0 < β) (Y : Matrix (Fin n) (Fin N) ℝ)
    (hsub : ∀ X ∈ C, E X ≤ M → (β / 2) * frobeniusNormSq (X - Y) ≤ M) :
    IsCompact (C ∩ {X | E X ≤ M}) :=
  isCompact_of_isClosed_frobeniusNormSq_le (hC.inter (isClosed_le hE continuous_const))
    (C := 2 * ((2 / β) * max M 0) + 2 * frobeniusNormSq Y) fun X ⟨hXC, hXM⟩ ↦
      frobeniusNormSq_le_of_mul_sub_le hβ (hsub X hXC hXM)

private lemma isCompact_of_isClosed_frobeniusNormSq_prod_le {n N : ℕ}
    {K : Set (Matrix (Fin n) (Fin N) ℝ × Matrix (Fin n) (Fin N) ℝ)} (hK : IsClosed K)
    {C₁ C₂ : ℝ} (hC₁ : ∀ p ∈ K, frobeniusNormSq p.1 ≤ C₁)
    (hC₂ : ∀ p ∈ K, frobeniusNormSq p.2 ≤ C₂) : IsCompact K := by
  let rad := max (Real.sqrt C₁) (Real.sqrt C₂)
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin N ↦
      Icc (-rad) rad) := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine (hB.prod hB).of_isClosed_subset hK fun p hp ↦ ⟨fun i _ j _ ↦ ?_, fun i _ j _ ↦ ?_⟩
  · exact abs_le.mp ((Real.abs_le_sqrt
      ((entry_sq_le_frobeniusNormSq p.1 i j).trans (hC₁ p hp))).trans (le_max_left _ _))
  · exact abs_le.mp ((Real.abs_le_sqrt
      ((entry_sq_le_frobeniusNormSq p.2 i j).trans (hC₂ p hp))).trans (le_max_right _ _))

/-- Uniform `frobeniusNormSq` bound from bounded `rpowSum q (fdemLaplacianVec n N Ξ)`. -/
theorem frobeniusNormSq_le_of_rpowSum_laplacian_le (n N : ℕ) {q : ℝ} (hq : 0 < q) (M : ℝ) :
    ∃ C ≥ 0, ∀ Ξ : Matrix (Fin n) (Fin N) ℝ,
      rpowSum q (fdemLaplacianVec n N Ξ) ≤ M → frobeniusNormSq Ξ ≤ C := by
  obtain ⟨c, hc_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec n N
  let K := (Fintype.card (Fin N × Fin n) : ℝ) * ((max M 0) ^ (1 / q)) ^ 2
  refine ⟨K / c, div_nonneg (by positivity) hc_pos.le, fun Ξ hΞ ↦
    (le_div_iff₀' hc_pos).mpr ((hcoer Ξ).trans ?_)⟩
  rw [euclidNormSq_def]
  calc ∑ r : Fin N × Fin n, fdemLaplacianVec n N Ξ r ^ 2
      ≤ ∑ _ : Fin N × Fin n, ((max M 0) ^ (1 / q)) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
        rw [rpowSum_def] at hΞ
        have h1 := (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          (Finset.mem_univ r)).trans (hΞ.trans (le_max_left M 0))
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) h1 (by positivity :
          0 ≤ 1 / q)
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpow 2
    _ = K := by simp [K]

/-- Matrix convergence to `0` from `frobeniusNormSq → 0`. -/
theorem tendsto_zero_of_tendsto_frobeniusNormSq {n N : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin N) ℝ} {l : Filter ℕ}
    (hA : Tendsto (fun k ↦ frobeniusNormSq (A k)) l (𝓝 0)) : Tendsto A l (𝓝 0) := by
  change Tendsto (fun k i j ↦ A k i j) l (𝓝 (fun _ _ ↦ (0 : ℝ)))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hsq : Tendsto (fun k ↦ A k i j ^ 2) l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hA (fun _ ↦ sq_nonneg _) (fun k ↦ entry_sq_le_frobeniusNormSq (A k) i j)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma frobeniusNormSq_convComb {n N : ℕ} (t : ℝ) (U V : Matrix (Fin n) (Fin N) ℝ) :
    frobeniusNormSq ((1 - t) • U + t • V) = (1 - t) * frobeniusNormSq U +
      t * frobeniusNormSq V - t * (1 - t) * frobeniusNormSq (U - V) := by
  simp only [frobeniusNormSq_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma lsc_add_indicator {α : Type*} [TopologicalSpace α] {E : α → ℝ}
    (hE : Continuous E) {C : Set α} (hC : IsClosed C) :
    LowerSemicontinuous (fun x ↦ (E x : EReal) + indicatorEReal C x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  cases y using EReal.rec with
  | bot =>
    have hpre : (fun x ↦ (E x : EReal) + indicatorEReal C x) ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      by_cases hx : x ∈ C <;> simp [hx, EReal.coe_ne_bot]
    rw [hpre]; exact isClosed_empty
  | top =>
    rw [show (fun x ↦ (E x : EReal) + indicatorEReal C x) ⁻¹' Iic ⊤ = Set.univ from by ext; simp]
    exact isClosed_univ
  | coe r =>
    have hpre : (fun x ↦ (E x : EReal) + indicatorEReal C x) ⁻¹' Iic (r : EReal) =
        C ∩ {x | E x ≤ r} := by
      ext x; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hx : x ∈ C <;> simp [hx, EReal.coe_le_coe_iff]
    rw [hpre]; exact hC.inter (isClosed_le hE continuous_const)

private lemma exists_isMin_add_indicator {α : Type*} [TopologicalSpace α] {E : α → ℝ}
    (hE : Continuous E) {C : Set α} (x₀ : α) (hx₀ : x₀ ∈ C)
    (hK : IsCompact (C ∩ {x | E x ≤ E x₀})) :
    ∃ xstar ∈ C, ∀ x : α,
      (E xstar : EReal) + indicatorEReal C xstar ≤ (E x : EReal) + indicatorEReal C x := by
  have hx₀K : x₀ ∈ C ∩ {x | E x ≤ E x₀} := ⟨hx₀, show E x₀ ≤ E x₀ from le_rfl⟩
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := hK.exists_isMinOn ⟨x₀, hx₀K⟩ hE.continuousOn
  refine ⟨xstar, hxstar_mem.1, fun x ↦ ?_⟩
  by_cases hx : x ∈ C
  · rw [indicatorEReal_of_mem hxstar_mem.1, indicatorEReal_of_mem hx, add_zero, add_zero,
      EReal.coe_le_coe_iff]
    by_cases hEx : E x ≤ E x₀
    · exact hxstar_min ⟨hx, hEx⟩
    · exact (hxstar_min hx₀K).trans (not_le.mp hEx).le
  · rw [indicatorEReal_of_notMem hx, EReal.coe_add_top]; exact le_top

end Helpers

/-! ### Section 2: Quadratic splitting objective (`\label{eq:modelnoise_alt}`) -/

section SplittingObjective

/-- Real-valued quadratic splitting energy
`J_β(Σ, Ξ) = (1 / 2) ‖\mathbf{M}(Σ) - \mathbf{B}^δ‖_F² + (γ / q) ‖\mathbf{D}(Ξ)‖_q^q +`
`(β / 2) ‖Σ - Ξ‖_F²`. -/
def fdemSplittingEnergy (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) + (β / 2) * frobeniusNormSq (S - Ξ)

theorem fdemSplittingEnergy_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingEnergy cfg N Bδ γ q β S Ξ = (1 / 2 : ℝ) * complexFrobeniusNormSq
      (fdemDataMat cfg S - Bδ) + (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
      (β / 2) * frobeniusNormSq (S - Ξ) := rfl

/-- Nonnegativity of `fdemSplittingEnergy` when `0 ≤ γ`, `0 < q`, and `0 ≤ β`. -/
theorem fdemSplittingEnergy_nonneg (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q) (hβ : 0 ≤ β)
    (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) : 0 ≤ fdemSplittingEnergy cfg N Bδ γ q β S Ξ := by
  rw [fdemSplittingEnergy_def]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _))
    (mul_nonneg (div_nonneg hγ hq.le) (rpowSum_nonneg _ _)))
    (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))

@[simp] theorem fdemSplittingEnergy_self (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingEnergy cfg N Bδ γ q β S S = fdemNoisyEnergy cfg N Bδ γ q S := by
  rw [fdemSplittingEnergy_def, fdemNoisyEnergy_def, sub_self, frobeniusNormSq_zero, mul_zero,
    add_zero]

/-- Joint continuity of `fdemSplittingEnergy` on `Matrix × Matrix` whenever `0 ≤ q`. -/
@[fun_prop] theorem continuous_fdemSplittingEnergy (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    Continuous (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2) := by
  rw [show (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
        fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2) = fun p ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg p.1 - Bδ) +
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2) +
        (β / 2) * frobeniusNormSq (p.1 - p.2) from by ext p; rw [fdemSplittingEnergy_def]]
  exact ((continuous_const.mul (continuous_complexFrobeniusNormSq.comp
      (((continuous_fdemDataMat cfg N).comp continuous_fst).sub continuous_const))).add
    (continuous_const.mul ((continuous_rpowSum hq).comp
      ((continuous_fdemLaplacianVec cfg.n N).comp continuous_snd)))).add
    (continuous_const.mul (continuous_frobeniusNormSq.comp (continuous_fst.sub continuous_snd)))

/-- Extended-real constrained quadratic splitting objective (`\label{eq:modelnoise_alt}`). -/
def fdemSplittingObj (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) : EReal :=
  (fdemSplittingEnergy cfg N Bδ γ q β S Ξ : EReal) + indicatorEReal (nonnegMatCone cfg.n N) S

theorem fdemSplittingObj_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingObj cfg N Bδ γ q β S Ξ = (fdemSplittingEnergy cfg N Bδ γ q β S Ξ : EReal) +
      indicatorEReal (nonnegMatCone cfg.n N) S := rfl

@[simp] theorem fdemSplittingObj_of_mem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ} {S : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : S ∈ nonnegMatCone cfg.n N) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingObj cfg N Bδ γ q β S Ξ = (fdemSplittingEnergy cfg N Bδ γ q β S Ξ : EReal) := by
  rw [fdemSplittingObj_def, indicatorEReal_of_mem hS, add_zero]

@[simp] theorem fdemSplittingObj_of_notMem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ} {S : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : S ∉ nonnegMatCone cfg.n N) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingObj cfg N Bδ γ q β S Ξ = ⊤ := by
  rw [fdemSplittingObj_def, indicatorEReal_of_notMem hS, EReal.coe_add_top]

/-- Nonnegativity of `fdemSplittingObj` when `0 ≤ γ`, `0 < q`, and `0 ≤ β`. -/
theorem fdemSplittingObj_nonneg (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q) (hβ : 0 ≤ β) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    0 ≤ fdemSplittingObj cfg N Bδ γ q β S Ξ := by
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [fdemSplittingObj_of_mem hS]
    exact EReal.coe_nonneg.mpr (fdemSplittingEnergy_nonneg cfg N Bδ hγ hq hβ S Ξ)
  · rw [fdemSplittingObj_of_notMem hS]; exact le_top

@[simp] theorem fdemSplittingObj_self (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingObj cfg N Bδ γ q β S S = fdemNoisyObj cfg N Bδ γ q S := by
  rw [fdemSplittingObj_def, fdemNoisyObj_def, fdemSplittingEnergy_self]

theorem fdemSplittingObj_lt_top_iff (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingObj cfg N Bδ γ q β S Ξ < ⊤ ↔ S ∈ nonnegMatCone cfg.n N := by
  by_cases hS : S ∈ nonnegMatCone cfg.n N <;> simp [hS, EReal.coe_lt_top]

/-- Joint lower semicontinuity of `fdemSplittingObj` whenever `0 ≤ q`. -/
theorem lowerSemicontinuous_fdemSplittingObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    LowerSemicontinuous (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      fdemSplittingObj cfg N Bδ γ q β p.1 p.2) := by
  rw [show (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      fdemSplittingObj cfg N Bδ γ q β p.1 p.2) = fun p ↦
        (fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2 : EReal) +
          indicatorEReal ((nonnegMatCone cfg.n N).preimage Prod.fst) p from by
    ext p; rw [fdemSplittingObj_def]; rfl]
  exact lsc_add_indicator (continuous_fdemSplittingEnergy cfg N Bδ γ hq β)
    ((isClosed_nonnegMatCone cfg.n N).preimage continuous_fst)

private lemma frobeniusNormSq_le_of_fdemSplittingEnergy_le (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβ : 0 < β)
    (M : ℝ) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      fdemSplittingEnergy cfg N Bδ γ q β S Ξ ≤ M →
      frobeniusNormSq S ≤ C₁ ∧ frobeniusNormSq Ξ ≤ C₂ := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    frobeniusNormSq_le_of_rpowSum_laplacian_le cfg.n N hq ((q / γ) * M)
  refine ⟨2 * ((2 / β) * max M 0) + 2 * C₂, C₂, by positivity, hC₂_nn, fun S Ξ hE ↦ ?_⟩
  rw [fdemSplittingEnergy_def] at hE
  have hΞ_rpow : rpowSum q (fdemLaplacianVec cfg.n N Ξ) ≤ (q / γ) * M := by
    have h1 : (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) ≤ M := by
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (complexFrobeniusNormSq_nonneg (fdemDataMat cfg S - Bδ)),
        mul_nonneg (by positivity : 0 ≤ β / 2) (frobeniusNormSq_nonneg (S - Ξ))]
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hq hγ).le
    rwa [show (q / γ) * ((γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ)) =
      rpowSum q (fdemLaplacianVec cfg.n N Ξ) by field_simp [hγ.ne', hq.ne']] at hmul
  have hΞ_le := hC₂ Ξ hΞ_rpow
  have hS_le := frobeniusNormSq_le_of_mul_sub_le hβ (by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (complexFrobeniusNormSq_nonneg (fdemDataMat cfg S - Bδ)),
      mul_nonneg (div_pos hγ hq).le (rpowSum_nonneg q (fdemLaplacianVec cfg.n N Ξ))] :
      (β / 2) * frobeniusNormSq (S - Ξ) ≤ M)
  exact ⟨by linarith, hΞ_le⟩

/-- Global existence of a minimizer `(Sstar, Ξstar)` with `Sstar ∈ nonnegMatCone cfg.n N` for
`fdemSplittingObj` whenever `0 < γ`, `0 < q`, and `0 < β`. -/
theorem exists_isMin_fdemSplittingObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβ : 0 < β) :
    ∃ Sstar ∈ nonnegMatCone cfg.n N, ∃ Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
      ∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
        fdemSplittingObj cfg N Bδ γ q β Sstar Ξstar ≤ fdemSplittingObj cfg N Bδ γ q β S Ξ := by
  let E := fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
    fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2
  let Cset : Set (Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ) :=
    (nonnegMatCone cfg.n N).preimage Prod.fst
  obtain ⟨C₁, C₂, _, _, hbound⟩ :=
    frobeniusNormSq_le_of_fdemSplittingEnergy_le cfg N Bδ hγ hq hβ (E (0, 0))
  have hK := isCompact_of_isClosed_frobeniusNormSq_prod_le
    (((isClosed_nonnegMatCone cfg.n N).preimage continuous_fst).inter
      (isClosed_le (continuous_fdemSplittingEnergy cfg N Bδ γ hq.le β) continuous_const))
    (fun p (hp : p ∈ Cset ∩ {p | E p ≤ E (0, 0)}) ↦ (hbound p.1 p.2 hp.2).1)
    (fun p hp ↦ (hbound p.1 p.2 hp.2).2)
  obtain ⟨⟨Sstar, Ξstar⟩, hp_mem, hp_min⟩ := exists_isMin_add_indicator
    (continuous_fdemSplittingEnergy cfg N Bδ γ hq.le β) (0, 0) (zero_mem_nonnegMatCone cfg.n N) hK
  refine ⟨Sstar, hp_mem, Ξstar, fun S Ξ ↦ ?_⟩
  have hC : ∀ p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ,
      indicatorEReal Cset p = indicatorEReal (nonnegMatCone cfg.n N) p.1 := fun _ ↦ rfl
  have h := hp_min (S, Ξ); rwa [hC (Sstar, Ξstar), hC (S, Ξ)] at h

end SplittingObjective

/-! ### Section 3: Subproblem objectives, well-posedness, and strong convexity -/

section Subproblems

/-- Real-valued `Σ`-subproblem energy `(1 / 2) ‖\mathbf{M}(Σ) - \mathbf{B}^δ‖_F² +`
`(β / 2) ‖Σ - Ξ‖_F²`. -/
def sigmaSubproblemEnergy (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (β : ℝ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) + (β / 2) * frobeniusNormSq (S - Ξ)

theorem sigmaSubproblemEnergy_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (β : ℝ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    sigmaSubproblemEnergy cfg N Bδ β Ξ S = (1 / 2 : ℝ) *
      complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) + (β / 2) * frobeniusNormSq (S - Ξ) := rfl

/-- Nonnegativity of `sigmaSubproblemEnergy` for `0 ≤ β`. -/
theorem sigmaSubproblemEnergy_nonneg (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) : 0 ≤ sigmaSubproblemEnergy cfg N Bδ β Ξ S := by
  rw [sigmaSubproblemEnergy_def]
  exact add_nonneg (mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _))
    (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))

/-- Joint continuity of `(Ξ, S) ↦ sigmaSubproblemEnergy cfg N Bδ β Ξ S`. -/
theorem continuous_prod_sigmaSubproblemEnergy (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) :
    Continuous (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      sigmaSubproblemEnergy cfg N Bδ β p.1 p.2) := by
  rw [show (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
        sigmaSubproblemEnergy cfg N Bδ β p.1 p.2) = fun p ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg p.2 - Bδ) +
        (β / 2) * frobeniusNormSq (p.2 - p.1) from by ext p; rw [sigmaSubproblemEnergy_def]]
  exact (continuous_const.mul (continuous_complexFrobeniusNormSq.comp
    (((continuous_fdemDataMat cfg N).comp continuous_snd).sub continuous_const))).add
    (continuous_const.mul (continuous_frobeniusNormSq.comp (continuous_snd.sub continuous_fst)))

/-- Continuity of `S ↦ sigmaSubproblemEnergy cfg N Bδ β Ξ S` for fixed `Ξ`. -/
@[fun_prop] theorem continuous_sigmaSubproblemEnergy (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    Continuous (sigmaSubproblemEnergy cfg N Bδ β Ξ) := by
  rw [show sigmaSubproblemEnergy cfg N Bδ β Ξ = fun S ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
        (β / 2) * frobeniusNormSq (S - Ξ) from by ext S; rw [sigmaSubproblemEnergy_def]]
  exact (continuous_const.mul (continuous_complexFrobeniusNormSq.comp
    ((continuous_fdemDataMat cfg N).sub continuous_const))).add
    (continuous_const.mul (continuous_frobeniusNormSq.comp (continuous_id.sub continuous_const)))

/-- Extended-real constrained `Σ`-subproblem objective (`\label{eq:alt_min}`). -/
def sigmaSubproblemObj (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (β : ℝ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) : EReal :=
  (sigmaSubproblemEnergy cfg N Bδ β Ξ S : EReal) + indicatorEReal (nonnegMatCone cfg.n N) S

theorem sigmaSubproblemObj_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (β : ℝ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) : sigmaSubproblemObj cfg N Bδ β Ξ S =
    (sigmaSubproblemEnergy cfg N Bδ β Ξ S : EReal) + indicatorEReal (nonnegMatCone cfg.n N) S := rfl

@[simp] theorem sigmaSubproblemObj_of_mem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {β : ℝ} (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ)
    {S : Matrix (Fin cfg.n) (Fin N) ℝ} (hS : S ∈ nonnegMatCone cfg.n N) :
    sigmaSubproblemObj cfg N Bδ β Ξ S = (sigmaSubproblemEnergy cfg N Bδ β Ξ S : EReal) := by
  rw [sigmaSubproblemObj_def, indicatorEReal_of_mem hS, add_zero]

@[simp] theorem sigmaSubproblemObj_of_notMem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {β : ℝ} (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ)
    {S : Matrix (Fin cfg.n) (Fin N) ℝ} (hS : S ∉ nonnegMatCone cfg.n N) :
    sigmaSubproblemObj cfg N Bδ β Ξ S = ⊤ := by
  rw [sigmaSubproblemObj_def, indicatorEReal_of_notMem hS, EReal.coe_add_top]

theorem sigmaSubproblemObj_lt_top_iff (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) (Ξ S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    sigmaSubproblemObj cfg N Bδ β Ξ S < ⊤ ↔ S ∈ nonnegMatCone cfg.n N := by
  by_cases hS : S ∈ nonnegMatCone cfg.n N <;> simp [hS, EReal.coe_lt_top]

/-- Lower semicontinuity of `sigmaSubproblemObj cfg N Bδ β Ξ`. -/
theorem lowerSemicontinuous_sigmaSubproblemObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (β : ℝ) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    LowerSemicontinuous (sigmaSubproblemObj cfg N Bδ β Ξ) := by
  rw [show sigmaSubproblemObj cfg N Bδ β Ξ = fun S ↦ (sigmaSubproblemEnergy cfg N Bδ β Ξ S :
    EReal) + indicatorEReal (nonnegMatCone cfg.n N) S from funext fun S ↦ rfl]
  exact lsc_add_indicator (continuous_sigmaSubproblemEnergy cfg N Bδ β Ξ)
    (isClosed_nonnegMatCone cfg.n N)

/-- Decomposition of `fdemSplittingEnergy` into `sigmaSubproblemEnergy` plus the `Ξ` penalty. -/
theorem fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingEnergy cfg N Bδ γ q β S Ξ = sigmaSubproblemEnergy cfg N Bδ β Ξ S +
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) := by
  rw [fdemSplittingEnergy_def, sigmaSubproblemEnergy_def]; ring

/-- Existence of a global minimizer `Sstar ∈ nonnegMatCone cfg.n N` for the `Σ`-subproblem
whenever `0 < β`. -/
theorem exists_isMin_sigmaSubproblemObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {β : ℝ} (hβ : 0 < β) (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    ∃ Sstar ∈ nonnegMatCone cfg.n N, ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      sigmaSubproblemObj cfg N Bδ β Ξ Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξ S := by
  have hK := isCompact_sublevel_of_mul_sub_le (continuous_sigmaSubproblemEnergy cfg N Bδ β Ξ)
    (isClosed_nonnegMatCone cfg.n N) hβ Ξ (M := sigmaSubproblemEnergy cfg N Bδ β Ξ 0)
    fun S _ hEM ↦ by
      rw [sigmaSubproblemEnergy_def] at hEM
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (complexFrobeniusNormSq_nonneg (fdemDataMat cfg S - Bδ))]
  obtain ⟨Sstar, hSstar_mem, hSstar_min⟩ := exists_isMin_add_indicator
    (continuous_sigmaSubproblemEnergy cfg N Bδ β Ξ) 0 (zero_mem_nonnegMatCone cfg.n N) hK
  exact ⟨Sstar, hSstar_mem, fun S ↦ by simpa only [sigmaSubproblemObj_def] using hSstar_min S⟩

/-- Real-valued `Ξ`-subproblem energy `(γ / q) ‖\mathbf{D}(Ξ)‖_q^q + (β / 2) ‖Σ - Ξ‖_F²`. -/
def xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ) (γ q β : ℝ)
    (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) : ℝ :=
  (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) + (β / 2) * frobeniusNormSq (S - Ξ)

theorem xiSubproblemEnergy_def (cfg : FDEMDevice) (N : ℕ) (γ q β : ℝ)
    (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) : xiSubproblemEnergy cfg N γ q β S Ξ =
    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) + (β / 2) * frobeniusNormSq (S - Ξ) := rfl

/-- Nonnegativity of `xiSubproblemEnergy` when `0 ≤ γ`, `0 < q`, and `0 ≤ β`. -/
theorem xiSubproblemEnergy_nonneg (cfg : FDEMDevice) (N : ℕ) {γ q β : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 < q) (hβ : 0 ≤ β) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    0 ≤ xiSubproblemEnergy cfg N γ q β S Ξ := by
  rw [xiSubproblemEnergy_def]
  exact add_nonneg (mul_nonneg (div_nonneg hγ hq.le) (rpowSum_nonneg _ _))
    (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))

/-- Joint continuity of `(S, Ξ) ↦ xiSubproblemEnergy cfg N γ q β S Ξ` whenever `0 ≤ q`. -/
theorem continuous_prod_xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ) (γ : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (β : ℝ) :
    Continuous (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
      xiSubproblemEnergy cfg N γ q β p.1 p.2) := by
  rw [show (fun p : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ ↦
        xiSubproblemEnergy cfg N γ q β p.1 p.2) = fun p ↦
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2) +
        (β / 2) * frobeniusNormSq (p.1 - p.2) from by ext p; rw [xiSubproblemEnergy_def]]
  exact (continuous_const.mul ((continuous_rpowSum hq).comp
    ((continuous_fdemLaplacianVec cfg.n N).comp continuous_snd))).add
    (continuous_const.mul (continuous_frobeniusNormSq.comp (continuous_fst.sub continuous_snd)))

/-- Continuity of `Ξ ↦ xiSubproblemEnergy cfg N γ q β S Ξ` whenever `0 ≤ q`. -/
@[fun_prop] theorem continuous_xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ) (γ : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (β : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    Continuous (xiSubproblemEnergy cfg N γ q β S) := by
  rw [show xiSubproblemEnergy cfg N γ q β S = fun Ξ ↦
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
        (β / 2) * frobeniusNormSq (S - Ξ) from by ext Ξ; rw [xiSubproblemEnergy_def]]
  exact (continuous_const.mul
      ((continuous_rpowSum hq).comp (continuous_fdemLaplacianVec cfg.n N))).add
    (continuous_const.mul (continuous_frobeniusNormSq.comp (continuous_const.sub continuous_id)))

/-- Decomposition of `fdemSplittingEnergy` into the data-misfit term plus `xiSubproblemEnergy`. -/
theorem fdemSplittingEnergy_eq_add_xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ) (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemSplittingEnergy cfg N Bδ γ q β S Ξ =
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
        xiSubproblemEnergy cfg N γ q β S Ξ := by
  rw [fdemSplittingEnergy_def, xiSubproblemEnergy_def]; ring

/-- Existence of a global minimizer `Ξstar` for the `Ξ`-subproblem whenever `0 ≤ γ`, `0 < q`,
and `0 < β`. -/
theorem exists_isMin_xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ)
    {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q) (hβ : 0 < β) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    ∃ Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ, ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β S Ξstar ≤ xiSubproblemEnergy cfg N γ q β S Ξ := by
  have hK := isCompact_sublevel_of_mul_sub_le (continuous_xiSubproblemEnergy cfg N γ hq.le β S)
    isClosed_univ hβ S (M := xiSubproblemEnergy cfg N γ q β S S) fun Ξ _ hEM ↦ by
      rw [xiSubproblemEnergy_def, frobeniusNormSq_sub_comm] at hEM
      have hrpow_nn : 0 ≤ (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) :=
        mul_nonneg (div_nonneg hγ hq.le) (rpowSum_nonneg _ _)
      linarith
  obtain ⟨Ξstar, _, hΞstar_min⟩ :=
    exists_isMin_add_indicator (continuous_xiSubproblemEnergy cfg N γ hq.le β S) S (mem_univ S) hK
  exact ⟨Ξstar, fun Ξ ↦ by simpa [indicatorEReal_of_mem (mem_univ _)] using hΞstar_min Ξ⟩

/-- Global convexity of `rpowSum q` on `ι → ℝ` whenever `1 ≤ q`. -/
theorem convexOn_rpowSum_of_one_le {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (rpowSum q : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [rpowSum_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans
    ((convexOn_rpow hq).2 (abs_nonneg (x i)) (abs_nonneg (y i)) ha hb hab)

/-- Strong-convexity quadratic growth bound for global minimizers of `xiSubproblemEnergy` when
`0 ≤ γ` and `1 ≤ q`. -/
theorem xiSubproblemEnergy_strong_convex_min_bound (cfg : FDEMDevice) (N : ℕ)
    {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 1 ≤ q) (β : ℝ) {S Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hmin : ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β S Ξstar ≤ xiSubproblemEnergy cfg N γ q β S Ξ)
    (Ξ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    (β / 2) * frobeniusNormSq (Ξ - Ξstar) ≤
      xiSubproblemEnergy cfg N γ q β S Ξ - xiSubproblemEnergy cfg N γ q β S Ξstar := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hconv := convexOn_rpowSum_of_one_le (ι := Fin N × Fin cfg.n) hq
  have hsec : ∀ k : ℕ, (β / 2) * (1 - 1 / ((k : ℝ) + 2)) * frobeniusNormSq (Ξ - Ξstar) ≤
      xiSubproblemEnergy cfg N γ q β S Ξ - xiSubproblemEnergy cfg N γ q β S Ξstar := fun k ↦ by
    let t := 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let Ξt := (1 - t) • Ξstar + t • Ξ
    have hrpow_le : rpowSum q (fdemLaplacianVec cfg.n N Ξt) ≤ (1 - t) * rpowSum q
        (fdemLaplacianVec cfg.n N Ξstar) + t * rpowSum q (fdemLaplacianVec cfg.n N Ξ) := by
      rw [show fdemLaplacianVec cfg.n N Ξt = (1 - t) • fdemLaplacianVec cfg.n N Ξstar +
        t • fdemLaplacianVec cfg.n N Ξ by
          dsimp [Ξt]; rw [fdemLaplacianVec_add, fdemLaplacianVec_smul, fdemLaplacianVec_smul]]
      exact hconv.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht_lt.le) ht_pos.le (by ring)
    have hfrob_eq : frobeniusNormSq (S - Ξt) = (1 - t) * frobeniusNormSq (S - Ξstar) +
        t * frobeniusNormSq (S - Ξ) - t * (1 - t) * frobeniusNormSq (Ξ - Ξstar) := by
      have hsub : S - Ξt = (1 - t) • (S - Ξstar) + t • (S - Ξ) := by
        ext i j; simp only [Ξt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hsub, frobeniusNormSq_convComb, show (S - Ξstar) - (S - Ξ) = Ξ - Ξstar by ext i j; simp]
    have hmul_γq := mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hγ hq_pos.le)
    have hE_le : xiSubproblemEnergy cfg N γ q β S Ξt ≤ (1 - t) * xiSubproblemEnergy cfg N γ q β S
        Ξstar + t * xiSubproblemEnergy cfg N γ q β S Ξ -
          (β / 2) * (t * (1 - t) * frobeniusNormSq (Ξ - Ξstar)) := by
      rw [xiSubproblemEnergy_def, xiSubproblemEnergy_def, xiSubproblemEnergy_def, hfrob_eq]
      linarith
    exact le_of_mul_le_mul_left (by linarith [hmin Ξt]) ht_pos
  have ht_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs : Tendsto
      (fun k : ℕ ↦ (β / 2) * (1 - 1 / ((k : ℝ) + 2)) * frobeniusNormSq (Ξ - Ξstar)) atTop
      (𝓝 ((β / 2) * frobeniusNormSq (Ξ - Ξstar))) := by
    simpa using ((tendsto_const_nhds (x := β / 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)).mul_const (frobeniusNormSq (Ξ - Ξstar))
  exact le_of_tendsto hlhs (Eventually.of_forall hsec)

/-- Existence and uniqueness of the global minimizer of `xiSubproblemEnergy` whenever `0 ≤ γ`,
`1 ≤ q`, and `0 < β`. -/
theorem existsUnique_isMin_xiSubproblemEnergy_of_one_le (cfg : FDEMDevice) (N : ℕ)
    {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    ∃! Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ, ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β S Ξstar ≤ xiSubproblemEnergy cfg N γ q β S Ξ := by
  obtain ⟨Ξstar, hΞstar⟩ :=
    exists_isMin_xiSubproblemEnergy cfg N hγ (lt_of_lt_of_le zero_lt_one hq) hβ S
  refine ⟨Ξstar, hΞstar, fun Ξ' hΞ' ↦ ?_⟩
  have hbound := xiSubproblemEnergy_strong_convex_min_bound cfg N hγ hq β hΞstar Ξ'
  have hmul0 : (β / 2) * frobeniusNormSq (Ξ' - Ξstar) = 0 :=
    le_antisymm (by linarith [hΞ' Ξstar]) (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))
  exact sub_eq_zero.mp (frobeniusNormSq_eq_zero_iff.mp
    ((mul_eq_zero.mp hmul0).resolve_left (by positivity)))

end Subproblems

/-! ### Section 4: Alternating minimization iterates and repaired convergence -/

section AlternatingMinimization

/-- Alternating minimization sequence (`\label{eq:alt_min}`). -/
def IsAltMinSeq (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ) : Prop :=
  ∀ k : ℕ,
    (∀ S, sigmaSubproblemObj cfg N Bδ β (Ξseq k) (Sseq (k + 1)) ≤
      sigmaSubproblemObj cfg N Bδ β (Ξseq k) S) ∧
    (∀ Ξ, xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) (Ξseq (k + 1)) ≤
      xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) Ξ)

theorem isAltMinSeq_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q β : ℝ) (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ) :
    IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq ↔ ∀ k : ℕ,
      (∀ S, sigmaSubproblemObj cfg N Bδ β (Ξseq k) (Sseq (k + 1)) ≤
        sigmaSubproblemObj cfg N Bδ β (Ξseq k) S) ∧
      (∀ Ξ, xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) (Ξseq (k + 1)) ≤
        xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) Ξ) := Iff.rfl

@[simp, grind =] theorem isAltMinSeq_iff (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ)
    (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ) :
    IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq ↔ ∀ k : ℕ,
      (∀ S, sigmaSubproblemObj cfg N Bδ β (Ξseq k) (Sseq (k + 1)) ≤
        sigmaSubproblemObj cfg N Bδ β (Ξseq k) S) ∧
      (∀ Ξ, xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) (Ξseq (k + 1)) ≤
        xiSubproblemEnergy cfg N γ q β (Sseq (k + 1)) Ξ) := Iff.rfl

/-- Existence of an alternating minimization sequence from any initial guess `Ξ₀`. -/
theorem exists_isAltMinSeq (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q) (hβ : 0 < β) (Ξ₀ : Matrix (Fin cfg.n) (Fin N) ℝ) :
    ∃ Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ,
      IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq ∧ Ξseq 0 = Ξ₀ := by
  classical
  let chooseS := fun Ξ ↦ Classical.choose (exists_isMin_sigmaSubproblemObj cfg N Bδ hβ Ξ)
  let chooseΞ := fun S ↦ Classical.choose (exists_isMin_xiSubproblemEnergy cfg N hγ hq hβ S)
  let pairSeq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ :=
    Nat.rec (0, Ξ₀) fun _ p ↦ let Snext := chooseS p.2; (Snext, chooseΞ Snext)
  exact ⟨fun k ↦ (pairSeq k).1, fun k ↦ (pairSeq k).2, fun k ↦
    ⟨(Classical.choose_spec (exists_isMin_sigmaSubproblemObj cfg N Bδ hβ (pairSeq k).2)).2,
      Classical.choose_spec
        (exists_isMin_xiSubproblemEnergy cfg N hγ hq hβ (chooseS (pairSeq k).2))⟩, rfl⟩

/-- Every iterate `Sseq (k + 1)` lies in `nonnegMatCone cfg.n N`. -/
theorem isAltMinSeq_mem_nonnegMatCone {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ}
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) (k : ℕ) : Sseq (k + 1) ∈ nonnegMatCone cfg.n N :=
  (sigmaSubproblemObj_lt_top_iff cfg N Bδ β (Ξseq k) (Sseq (k + 1))).mp <|
    lt_of_le_of_lt ((hseq k).1 0)
      ((sigmaSubproblemObj_lt_top_iff cfg N Bδ β (Ξseq k) 0).mpr (zero_mem_nonnegMatCone cfg.n N))

/-- Half-step `Ξ`-update decrease for `fdemSplittingEnergy` along `IsAltMinSeq`. -/
theorem altMinSeq_xi_halfstep_le {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ}
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) (k : ℕ) :
    fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq (k + 1)) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq k) := by
  rw [fdemSplittingEnergy_eq_add_xiSubproblemEnergy, fdemSplittingEnergy_eq_add_xiSubproblemEnergy]
  linarith [(hseq k).2 (Ξseq k)]

/-- Half-step monotonicity of `fdemSplittingEnergy` along any alternating minimization sequence
for `1 ≤ k`, together with feasibility `Sseq (k + 1) ∈ nonnegMatCone cfg.n N`. -/
theorem altMinSeq_energy_antitone {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ}
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) {k : ℕ} (hk : 1 ≤ k) :
    fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq (k + 1)) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq k) ∧
    fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq k) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq k) (Ξseq k) ∧
    Sseq (k + 1) ∈ nonnegMatCone cfg.n N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hk_mem := isAltMinSeq_mem_nonnegMatCone hseq m
  have hk1_mem := isAltMinSeq_mem_nonnegMatCone hseq (m + 1)
  have hS_le : fdemSplittingEnergy cfg N Bδ γ q β (Sseq (m + 1 + 1)) (Ξseq (m + 1)) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq (m + 1)) (Ξseq (m + 1)) := by
    have hobj := (hseq (m + 1)).1 (Sseq (m + 1))
    rw [sigmaSubproblemObj_of_mem (Ξseq (m + 1)) hk1_mem,
      sigmaSubproblemObj_of_mem (Ξseq (m + 1)) hk_mem, EReal.coe_le_coe_iff] at hobj
    rw [fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add,
      fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add]; linarith
  exact ⟨altMinSeq_xi_halfstep_le hseq (m + 1), hS_le, hk1_mem⟩

/-- Monotonicity `fdemSplittingEnergy (Sseq b) (Ξseq b) ≤ fdemSplittingEnergy (Sseq a) (Ξseq a)`
for `1 ≤ a ≤ b` along any `IsAltMinSeq`. -/
theorem altMinSeq_energy_le_of_le {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ}
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    fdemSplittingEnergy cfg N Bδ γ q β (Sseq b) (Ξseq b) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq a) (Ξseq a) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    obtain ⟨h1, h2, _⟩ := altMinSeq_energy_antitone hseq (ha.trans hm)
    exact (h1.trans h2).trans ih

/-- Uniform bound `fdemSplittingEnergy (Sseq k) (Ξseq k) ≤ fdemSplittingEnergy (Sseq 1) (Ξseq 1)`
for `1 ≤ k` along `IsAltMinSeq`. -/
theorem altMinSeq_energy_le_one {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ}
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) {k : ℕ} (hk : 1 ≤ k) :
    fdemSplittingEnergy cfg N Bδ γ q β (Sseq k) (Ξseq k) ≤
      fdemSplittingEnergy cfg N Bδ γ q β (Sseq 1) (Ξseq 1) :=
  altMinSeq_energy_le_of_le hseq le_rfl hk

/-- Coordinate `Ξ`-minimality at any subsequential limit of `IsAltMinSeq`. -/
theorem isMin_xiSubproblemEnergy_of_tendsto_isAltMinSeq {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ} (hq : 0 < q)
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ} (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq)
    {φ : ℕ → ℕ} (hφ_top : Tendsto φ atTop atTop) {Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar)) (hφ_Ξ : Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar)) :
    ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
      xiSubproblemEnergy cfg N γ q β Sstar Ξstar ≤ xiSubproblemEnergy cfg N γ q β Sstar Ξ := by
  intro Ξ
  have hev : ∀ᶠ r in atTop, xiSubproblemEnergy cfg N γ q β (Sseq (φ r)) (Ξseq (φ r)) ≤
      xiSubproblemEnergy cfg N γ q β (Sseq (φ r)) Ξ := by
    filter_upwards [hφ_top.eventually (Ici_mem_atTop 1)] with r hr
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
    rw [hm]; exact (hseq m).2 Ξ
  exact le_of_tendsto_of_tendsto
    (tendsto_uncurry (F := xiSubproblemEnergy cfg N γ q β)
      (continuous_prod_xiSubproblemEnergy cfg N γ hq.le β) hφ_S hφ_Ξ)
    (tendsto_uncurry (F := xiSubproblemEnergy cfg N γ q β)
      (continuous_prod_xiSubproblemEnergy cfg N γ hq.le β) hφ_S tendsto_const_nhds) hev

/-- Coordinate `Σ`-minimality at any strictly monotone subsequential limit of `IsAltMinSeq` for all
`0 < q` (including non-convex `0 < q < 1`), proved via the two-block alternating-minimization
monotonicity chain `E(S_{φ(r+1)}, Ξ_{φ(r+1)}) ≤ E(S_{φ(r)+1}, Ξ_{φ(r)+1}) ≤ E(S_{φ(r)+1}, Ξ_{φ(r)})
≤ E(S, Ξ_{φ(r)})`. -/
theorem isMin_sigmaSubproblemObj_of_tendsto_isAltMinSeq {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q β : ℝ} (hq : 0 < q)
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ} (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS_cone : Sstar ∈ nonnegMatCone cfg.n N)
    (hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar)) (hφ_Ξ : Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar)) :
    ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      sigmaSubproblemObj cfg N Bδ β Ξstar Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξstar S := by
  intro S
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [sigmaSubproblemObj_of_mem Ξstar hS_cone, sigmaSubproblemObj_of_mem Ξstar hS,
      EReal.coe_le_coe_iff]
    have hnext : Tendsto (fun r ↦ (Sseq (φ (r + 1)), Ξseq (φ (r + 1)))) atTop
        (𝓝 (Sstar, Ξstar)) := (hφ_S.prodMk_nhds hφ_Ξ).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun r ↦ (S, Ξseq (φ r))) atTop (𝓝 (S, Ξstar)) :=
      tendsto_const_nhds.prodMk_nhds hφ_Ξ
    have hcont := continuous_fdemSplittingEnergy cfg N Bδ γ hq.le β
    have hchain : ∀ r : ℕ,
        fdemSplittingEnergy cfg N Bδ γ q β (Sseq (φ (r + 1))) (Ξseq (φ (r + 1))) ≤
          fdemSplittingEnergy cfg N Bδ γ q β S (Ξseq (φ r)) := fun r ↦ by
      have h1 := altMinSeq_energy_le_of_le hseq (Nat.succ_pos (φ r))
        (hφ_mono (Nat.lt_succ_self r))
      have h2 := altMinSeq_xi_halfstep_le hseq (φ r)
      have hS_step := (hseq (φ r)).1 S
      rw [sigmaSubproblemObj_of_mem _ (isAltMinSeq_mem_nonnegMatCone hseq (φ r)),
        sigmaSubproblemObj_of_mem _ hS, EReal.coe_le_coe_iff] at hS_step
      have h3 : fdemSplittingEnergy cfg N Bδ γ q β (Sseq (φ r + 1)) (Ξseq (φ r)) ≤
          fdemSplittingEnergy cfg N Bδ γ q β S (Ξseq (φ r)) := by
        rw [fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add,
          fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add]; linarith
      exact (h1.trans h2).trans h3
    have hlim := le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hnext)
      (hcont.continuousAt.tendsto.comp hrhs) (Eventually.of_forall hchain)
    change fdemSplittingEnergy cfg N Bδ γ q β Sstar Ξstar ≤
      fdemSplittingEnergy cfg N Bδ γ q β S Ξstar at hlim
    rw [fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add,
      fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add] at hlim
    linarith
  · rw [sigmaSubproblemObj_of_notMem Ξstar hS]; exact le_top

/-- Boundedness, subsequential convergence, and full two-block coordinatewise global minimality of
the subsequential limit for every alternating minimization sequence whenever `0 < γ`, `0 < q`, and
`0 < β` (covering both non-convex `0 < q < 1` and convex `1 ≤ q ≤ 2`). -/
theorem exists_subseq_tendsto_isAltMinSeq (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hβ : 0 < β)
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ} (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) :
    (∃ C ≥ 0, ∀ k : ℕ, 1 ≤ k →
      frobeniusNormSq (Sseq k) ≤ C ∧ frobeniusNormSq (Ξseq k) ≤ C) ∧
    ∃ (φ : ℕ → ℕ) (Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ),
      StrictMono φ ∧ Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) ∧
      Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar) ∧ Sstar ∈ nonnegMatCone cfg.n N ∧
      (∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
        sigmaSubproblemObj cfg N Bδ β Ξstar Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξstar S) ∧
      ∀ Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
        xiSubproblemEnergy cfg N γ q β Sstar Ξstar ≤ xiSubproblemEnergy cfg N γ q β Sstar Ξ := by
  let M : ℝ := fdemSplittingEnergy cfg N Bδ γ q β (Sseq 1) (Ξseq 1)
  obtain ⟨C₁, C₂, hC₁_nn, _, hbound⟩ :=
    frobeniusNormSq_le_of_fdemSplittingEnergy_le cfg N Bδ hγ hq hβ M
  let K : Set (Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ) :=
    {p | p.1 ∈ nonnegMatCone cfg.n N ∧ fdemSplittingEnergy cfg N Bδ γ q β p.1 p.2 ≤ M}
  have hK := isCompact_of_isClosed_frobeniusNormSq_prod_le
    (((isClosed_nonnegMatCone cfg.n N).preimage continuous_fst).inter
      (isClosed_le (continuous_fdemSplittingEnergy cfg N Bδ γ hq.le β) continuous_const))
    (fun p (hp : p ∈ K) ↦ (hbound p.1 p.2 hp.2).1) (fun p hp ↦ (hbound p.1 p.2 hp.2).2)
  have hseq_mem : ∀ k : ℕ, (Sseq (k + 1), Ξseq (k + 1)) ∈ K := fun k ↦
    ⟨isAltMinSeq_mem_nonnegMatCone hseq k, show fdemSplittingEnergy cfg N Bδ γ q β
      (Sseq (k + 1)) (Ξseq (k + 1)) ≤ M from altMinSeq_energy_le_one hseq (Nat.succ_pos k)⟩
  have hfc := firstCountableTopology_matrix cfg.n N
  obtain ⟨⟨Sstar, Ξstar⟩, hp_mem, ψ, hψ_mono, hψ_tendsto⟩ := hK.tendsto_subseq hseq_mem
  let φ := fun r ↦ ψ r + 1
  have hφ_mono : StrictMono φ := fun _ _ hr ↦ Nat.succ_lt_succ (hψ_mono hr)
  have hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_tendsto
  have hφ_Ξ : Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar) :=
    continuous_snd.continuousAt.tendsto.comp hψ_tendsto
  exact ⟨⟨max C₁ C₂, le_max_of_le_left hC₁_nn, fun k hk ↦
    let h := hbound (Sseq k) (Ξseq k) (altMinSeq_energy_le_one hseq hk)
    ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_right _ _)⟩⟩,
    φ, Sstar, Ξstar, hφ_mono, hφ_S, hφ_Ξ, hp_mem.1,
    isMin_sigmaSubproblemObj_of_tendsto_isAltMinSeq hq hseq hφ_mono hp_mem.1 hφ_S hφ_Ξ,
    isMin_xiSubproblemEnergy_of_tendsto_isAltMinSeq hq hseq hφ_mono.tendsto_atTop hφ_S hφ_Ξ⟩

/-- Stepwise decrease of `frobeniusNormSq (Ξseq (k + 1) - Ξseq k)` and convergence to `0` when
`0 ≤ γ`, `1 ≤ q`, and `0 < β`. -/
theorem tendsto_frobeniusNormSq_diff_isAltMinSeq_of_one_le (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q β : ℝ} (hγ : 0 ≤ γ) (hq : 1 ≤ q) (hβ : 0 < β)
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ} (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq) :
    (∀ k : ℕ, 1 ≤ k →
      (β / 2) * frobeniusNormSq (Ξseq (k + 1) - Ξseq k) ≤
        fdemSplittingEnergy cfg N Bδ γ q β (Sseq k) (Ξseq k) -
          fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq (k + 1))) ∧
    Tendsto (fun k ↦ frobeniusNormSq (Ξseq (k + 1) - Ξseq k)) atTop (𝓝 0) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (β / 2) * frobeniusNormSq (Ξseq (k + 1) - Ξseq k) ≤
        fdemSplittingEnergy cfg N Bδ γ q β (Sseq k) (Ξseq k) -
          fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq (k + 1)) := fun k hk ↦ by
    have hsc := xiSubproblemEnergy_strong_convex_min_bound cfg N hγ hq β (hseq k).2 (Ξseq k)
    rw [frobeniusNormSq_sub_comm] at hsc
    have hS_le := (altMinSeq_energy_antitone hseq hk).2.1
    rw [fdemSplittingEnergy_eq_add_xiSubproblemEnergy,
      fdemSplittingEnergy_eq_add_xiSubproblemEnergy] at hS_le ⊢; linarith
  refine ⟨hstep, ?_⟩
  let E : ℕ → ℝ := fun k ↦ fdemSplittingEnergy cfg N Bδ γ q β (Sseq (k + 1)) (Ξseq (k + 1))
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun k ↦
    let ⟨h1, h2, _⟩ := altMinSeq_energy_antitone hseq (Nat.succ_pos k); h1.trans h2
  have hE_bdd : BddBelow (Set.range E) := ⟨0, fun _ ⟨k, hk⟩ ↦
    hk ▸ fdemSplittingEnergy_nonneg cfg N Bδ hγ hq_pos hβ.le _ _⟩
  have hE_lim := tendsto_atTop_ciInf hE_anti hE_bdd
  have hdiff_lim : Tendsto (fun k ↦ E k - E (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hE_lim.sub (hE_lim.comp (tendsto_add_atTop_nat 1))
  have hmul := (tendsto_const_nhds (x := 2 / β)).mul
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun k ↦ mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))
      (fun k ↦ hstep (k + 1) (Nat.succ_pos k)))
  rw [show (fun k ↦ (2 / β) * ((β / 2) * frobeniusNormSq (Ξseq (k + 2) - Ξseq (k + 1)))) =
      fun k ↦ frobeniusNormSq (Ξseq (k + 2) - Ξseq (k + 1)) by
    ext k; field_simp [hβ.ne'], mul_zero] at hmul
  exact (tendsto_add_atTop_iff_nat 1).mp hmul

/-- **Repaired alternating-minimization cluster-point optimality theorem for all `0 < q`**: for
every `0 < q` (including non-convex `0 < q < 1` as well as convex `1 ≤ q ≤ 2`), every cluster point
`(Sstar, Ξstar)` of an alternating minimization sequence `IsAltMinSeq` is a block-coordinatewise
global minimizer of `fdemSplittingObj` in both `Σ` and `Ξ`. -/
theorem isCoordMin_cluster_isAltMinSeq (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 0 < q) (β : ℝ)
    {Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ} (hseq : IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq)
    {Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hcl : MapClusterPt (Sstar, Ξstar) atTop (fun k ↦ (Sseq k, Ξseq k))) :
    Sstar ∈ nonnegMatCone cfg.n N ∧
    (∀ S, sigmaSubproblemObj cfg N Bδ β Ξstar Sstar ≤ sigmaSubproblemObj cfg N Bδ β Ξstar S) ∧
    (∀ Ξ, xiSubproblemEnergy cfg N γ q β Sstar Ξstar ≤ xiSubproblemEnergy cfg N γ q β Sstar Ξ) ∧
    (∀ S, fdemSplittingObj cfg N Bδ γ q β Sstar Ξstar ≤ fdemSplittingObj cfg N Bδ γ q β S Ξstar) ∧
    (∀ Ξ, fdemSplittingObj cfg N Bδ γ q β Sstar Ξstar ≤
      fdemSplittingObj cfg N Bδ γ q β Sstar Ξ) := by
  have hfc := firstCountableTopology_matrix cfg.n N
  obtain ⟨φ, hφ_mono, hφ_tendsto⟩ := hcl.tendsto_subseq
  have hφ_S : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tendsto
  have hφ_Ξ : Tendsto (Ξseq ∘ φ) atTop (𝓝 Ξstar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tendsto
  have hφ_ge : ∀ᶠ r in atTop, 1 ≤ φ r := hφ_mono.tendsto_atTop.eventually (Ici_mem_atTop 1)
  have hS_cone : Sstar ∈ nonnegMatCone cfg.n N :=
    (isClosed_nonnegMatCone cfg.n N).mem_of_tendsto hφ_S (by
      filter_upwards [hφ_ge] with r hr
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
      dsimp only [Function.comp_def]; rw [hm]; exact isAltMinSeq_mem_nonnegMatCone hseq m)
  have hS_min := isMin_sigmaSubproblemObj_of_tendsto_isAltMinSeq hq hseq hφ_mono hS_cone hφ_S hφ_Ξ
  have hΞ_min :=
    isMin_xiSubproblemEnergy_of_tendsto_isAltMinSeq hq hseq hφ_mono.tendsto_atTop hφ_S hφ_Ξ
  refine ⟨hS_cone, hS_min, hΞ_min, fun S ↦ ?_, fun Ξ ↦ ?_⟩
  · by_cases hS : S ∈ nonnegMatCone cfg.n N
    · rw [fdemSplittingObj_of_mem hS_cone, fdemSplittingObj_of_mem hS, EReal.coe_le_coe_iff,
        fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add,
        fdemSplittingEnergy_eq_sigmaSubproblemEnergy_add]
      have h1 := hS_min S
      rw [sigmaSubproblemObj_of_mem Ξstar hS_cone, sigmaSubproblemObj_of_mem Ξstar hS,
        EReal.coe_le_coe_iff] at h1; linarith
    · rw [fdemSplittingObj_of_notMem hS]; exact le_top
  · rw [fdemSplittingObj_of_mem hS_cone, fdemSplittingObj_of_mem hS_cone, EReal.coe_le_coe_iff,
      fdemSplittingEnergy_eq_add_xiSubproblemEnergy,
      fdemSplittingEnergy_eq_add_xiSubproblemEnergy]
    linarith [hΞ_min Ξ]

end AlternatingMinimization

end Papers.arxiv_2107_00384

end

end
