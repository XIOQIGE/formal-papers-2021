module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2112_08323.Operators

/-!
# Bounded Weighted Composition Operators Between $\mathbb{T}_{\sigma,p}$ Spaces

This module formalizes Section 4 of P. Muthukumar, Ajay K. Sharma, and Vivek
Kumar, *Weighted composition operators between weighted Hardy spaces on rooted trees*
(`arXiv:2112.08323v1`), characterizing boundedness and computing or bounding operator norms and
quasi-norms of weighted composition operators $W_{\psi,\varphi}$, composition operators
$C_\varphi$, multiplication operators $M_\psi$, and identity inclusion operators between discrete
weighted Hardy spaces $\mathbb{T}_{\sigma_1,p}$ and $\mathbb{T}_{\sigma_2,q}$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_08323.isBoundedHardyOp_weightedComp_from_top_iff`,
  `Papers.arxiv_2112_08323.quasiOpNorm_weightedComp_from_top`: boundedness characterization and
  exact norm $\|W_{\psi,\varphi}\| = \|\psi / (\sigma_1 \circ \varphi)\|_{\sigma_2,p}$ for
  $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$
  ($0 < p \le \infty$), together with specializations to $C_\varphi$ and $M_\psi$.
* `Papers.arxiv_2112_08323.isBoundedHardyOp_weightedComp_to_top_iff`,
  `Papers.arxiv_2112_08323.quasiOpNorm_weightedComp_to_top`: boundedness characterization and
  exact norm for $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$
  ($0 < p < \infty$), together with specializations to $C_\varphi$ and $M_\psi$.
* `Papers.arxiv_2112_08323.levelImage`, `Papers.arxiv_2112_08323.levelFiber`,
  `Papers.arxiv_2112_08323.levelFiberCard`, `Papers.arxiv_2112_08323.maxLevelFiberCard`,
  `Papers.arxiv_2112_08323.fiberWeightSup`: level-sphere image $[\varphi(D_n)]$, level fiber
  $\varphi^{-1}(w) \cap D_n$, fiber counting function $N_\varphi(n, w)$, maximum fiber multiplicity
  $N_{m,n}$, and levelwise fiber weight supremum.
* `Papers.arxiv_2112_08323.weightedComp_level_lower_bound`,
  `Papers.arxiv_2112_08323.ciSup_weightedComp_level_le_quasiOpNorm_rpow`,
  `Papers.arxiv_2112_08323.isBoundedHardyOp_weightedComp_of_bddAbove_sum`,
  `Papers.arxiv_2112_08323.isBoundedHardyOp_weightedComp_of_bddAbove_maxLevelFiberCard`,
  `Papers.arxiv_2112_08323.isBoundedHardyOp_comp_treeHardy_iff`,
  `Papers.arxiv_2112_08323.quasiOpNorm_comp_treeHardy_rpow`: lower and upper operator-norm
  bounds for $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$
  ($0 < p < \infty$) and the exact unweighted composition-operator norm formula on $\mathbb{T}_p$.
* `Papers.arxiv_2112_08323.isBoundedHardyOp_mul_iff`,
  `Papers.arxiv_2112_08323.quasiOpNorm_mul`,
  `Papers.arxiv_2112_08323.isBoundedHardyOp_id_iff`,
  `Papers.arxiv_2112_08323.weightedTreeHardy_subset_iff_bddAbove_div`: boundedness and norm of
  $M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ and characterization of bounded
  inclusion $\mathbb{T}_{\sigma_1,p} \subseteq \mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$).

## Source correspondence

* `main.tex`,  (lines 513–862), including
   (lines 522–578),  (lines 586–602),
  (lines 605–654), lines 657–676,  (lines 678–758), lines 765–808,
   (lines 810–853), and  (lines 856–862).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

/-! ### Internal pointwise and operator-congruence helpers -/

section Helpers

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}

private theorem quasiOpNorm_congr_op {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞}
    {L₁ L₂ : (V → ℂ) →ₗ[ℂ] (V → ℂ)} (hL : L₁ = L₂)
    (h₁ : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L₁)
    (h₂ : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L₂) :
    quasiOpNorm h₁.clm = quasiOpNorm h₂.clm := by
  subst hL
  rfl

private theorem norm_invWeightFun_top (hT : T.IsTree) (σ : V → ℝ) (hσ : IsWeight σ) :
    ‖invWeightFun T hT o σ hσ ENNReal.zero_lt_top‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [norm_top_le_iff zero_le_one]
    intro x
    have hpos := hσ.pos x
    simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
  · have h0 := mul_norm_apply_le_norm_top (invWeightFun T hT o σ hσ ENNReal.zero_lt_top) o
    have hpos := hσ.pos o
    simpa [Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne'] using h0

private theorem levelMean_le_of_pointwise {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂)
    {q : ℝ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {f₁ f₂ : V → ℂ}
    (hpt : ∀ x ∈ levelSphere T o n, σ₂ x * ‖f₂ x‖ ≤ C * (σ₁ x * ‖f₁ x‖)) :
    levelMean T o σ₂ q n f₂ ≤ C * levelMean T o σ₁ q n f₁ := by
  have hsum_nn₁ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
      ∑ x ∈ levelSphere T o n, σ₁ x ^ q * ‖f₁ x‖ ^ q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (hσ₁.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hsum_nn₂ : 0 ≤ (1 / (levelCard T o n : ℝ)) *
      ∑ x ∈ levelSphere T o n, σ₂ x ^ q * ‖f₂ x‖ ^ q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (hσ₂.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hsum_le : (1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ₂ x ^ q * ‖f₂ x‖ ^ q ≤
      C ^ q * ((1 / (levelCard T o n : ℝ)) *
        ∑ x ∈ levelSphere T o n, σ₁ x ^ q * ‖f₁ x‖ ^ q) := by
    have hc_nn : 0 ≤ (1 / (levelCard T o n : ℝ)) := by positivity
    rw [mul_left_comm (C ^ q), Finset.mul_sum (levelSphere T o n) _ (C ^ q)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ ?_) hc_nn
    calc
      σ₂ x ^ q * ‖f₂ x‖ ^ q = (σ₂ x * ‖f₂ x‖) ^ q :=
        (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
      _ ≤ (C * (σ₁ x * ‖f₁ x‖)) ^ q :=
        Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hpt x hx) hq.le
      _ = C ^ q * (σ₁ x ^ q * ‖f₁ x‖ ^ q) := by
        rw [Real.mul_rpow hC (mul_nonneg (hσ₁.nonneg x) (norm_nonneg _)),
          Real.mul_rpow (hσ₁.nonneg x) (norm_nonneg _)]
  calc
    levelMean T o σ₂ q n f₂
      ≤ (C ^ q * ((1 / (levelCard T o n : ℝ)) *
          ∑ x ∈ levelSphere T o n, σ₁ x ^ q * ‖f₁ x‖ ^ q)) ^ (1 / q) := by
        rw [levelMean_def]
        exact Real.rpow_le_rpow hsum_nn₂ hsum_le (by positivity)
    _ = C * levelMean T o σ₁ q n f₁ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum_nn₁, ← Real.rpow_mul hC,
          mul_one_div_cancel hq.ne', Real.rpow_one, levelMean_def]

end Helpers

/-! ### Boundedness from $\mathbb{T}_{\sigma_1,\infty}$ to $\mathbb{T}_{\sigma_2,p}$ -/

section FromTop

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}

private theorem weightedComp_from_top_bound (hT : T.IsTree) (hσ₂ : IsWeight σ₂) (hp : 0 < p)
    {ψ : V → ℂ} {φ : V → V}
    (hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)))
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ ∞) :
    MemWeightedTreeHardy T o σ₂ p (weightedCompMap ψ φ ⇑f) ∧
      hardyNorm T o σ₂ p (weightedCompMap ψ φ ⇑f) ≤
        hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) * ‖f‖ := by
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ p := ⟨fun x ↦ ψ x / (σ₁ (φ x) : ℂ), hΨ⟩
  have hg_norm : ‖g‖ = hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) := by
    rw [norm_def, coe_mk]
  have hpt : ∀ x : V, σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤ ‖f‖ * (σ₂ x * ‖g x‖) := by
    intro x
    have hpos := hσ₁.pos (φ x)
    have hfx : σ₁ (φ x) * ‖f (φ x)‖ ≤ ‖f‖ := mul_norm_apply_le_norm_top f (φ x)
    have hgx : ‖g x‖ = ‖ψ x‖ / σ₁ (φ x) := by
      simp [g, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc
      σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
        = (σ₂ x * (‖ψ x‖ / σ₁ (φ x))) * (σ₁ (φ x) * ‖f (φ x)‖) := by
          rw [weightedCompMap_apply, norm_mul]
          field_simp [hpos.ne']
      _ ≤ (σ₂ x * (‖ψ x‖ / σ₁ (φ x))) * ‖f‖ :=
          mul_le_mul_of_nonneg_left hfx (mul_nonneg (hσ₂.nonneg x) (by positivity))
      _ = ‖f‖ * (σ₂ x * ‖g x‖) := by rw [hgx, mul_comm]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hub : ∀ x : V, σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤ ‖g‖ * ‖f‖ := fun x ↦
      (hpt x).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_norm_apply_le_norm_top g x) (norm_nonneg' f))
    refine ⟨(memWeightedTreeHardy_top_iff T o σ₂).mpr
      ⟨‖g‖ * ‖f‖, by rintro _ ⟨x, rfl⟩; exact hub x⟩, ?_⟩
    have : Nonempty V := ⟨o⟩
    rw [hardyNorm_top, ← hg_norm]
    exact ciSup_le hub
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hub : ∀ n : ℕ, levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f) ≤ ‖g‖ * ‖f‖ := by
      intro n
      calc
        levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ ⇑f)
          ≤ ‖f‖ * levelMean T o σ₂ p.toReal n g :=
            levelMean_le_of_pointwise hσ₂ hσ₂ hpr (norm_nonneg' f) n fun x _ ↦ hpt x
        _ ≤ ‖f‖ * ‖g‖ :=
            mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top g n) (norm_nonneg' f)
        _ = ‖g‖ * ‖f‖ := mul_comm _ _
    refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr
      ⟨‖g‖ * ‖f‖, by rintro _ ⟨n, rfl⟩; exact hub n⟩, ?_⟩
    rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top, ← hg_norm]
    exact ciSup_le hub

/-- For $0 < p \le \infty$, the weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ is bounded if and
only if $\psi / (\sigma_1 \circ \varphi) \in \mathbb{T}_{\sigma_2,p}$. -/
theorem isBoundedHardyOp_weightedComp_from_top_iff (hp : 0 < p) {ψ : V → ℂ} {φ : V → V} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ) ↔
      MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) := by
  constructor
  · intro h
    let u := invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top
    have hu_eq : ⇑(h.clm u) = fun x ↦ ψ x / (σ₁ (φ x) : ℂ) := by
      ext x
      rw [h.clm_apply, weightedCompMap_apply, invWeightFun_apply, mul_one_div]
    simpa [hu_eq] using mem_hardy (h.clm u)
  · intro hΨ
    rw [isBoundedHardyOp_iff_exists_bound ENNReal.zero_lt_top hp]
    let g : WeightedTreeHardy T hT o σ₂ hσ₂ p := ⟨fun x ↦ ψ x / (σ₁ (φ x) : ℂ), hΨ⟩
    exact ⟨fun f ↦ (weightedComp_from_top_bound hT hσ₂ hp hΨ f).1,
      hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)),
      by simpa [g, norm_def] using norm_nonneg' g,
      fun f ↦ (weightedComp_from_top_bound hT hσ₂ hp hΨ f).2⟩

/-- Operator norm/quasi-norm formula
$\|W_{\psi,\varphi}\| = \|\psi / (\sigma_1 \circ \varphi)\|_{\sigma_2,p}$ for a bounded weighted
composition operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$
($0 < p \le \infty$). -/
theorem quasiOpNorm_weightedComp_from_top (hp : 0 < p) {ψ : V → ℂ} {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    quasiOpNorm h.clm = hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) := by
  have hΨ : MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) :=
    (isBoundedHardyOp_weightedComp_from_top_iff hp).mp h
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ p := ⟨fun x ↦ ψ x / (σ₁ (φ x) : ℂ), hΨ⟩
  have hg_nn : 0 ≤ hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ (φ x) : ℂ)) := by
    simpa [g, norm_def] using norm_nonneg' g
  refine quasiOpNorm_eq_of_bounds ENNReal.zero_lt_top hp h.clm hg_nn ?_ ?_
  · intro f
    rw [norm_def, h.coe_clm_apply]
    exact (weightedComp_from_top_bound hT hσ₂ hp hΨ f).2
  · let u := invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top
    have hu_eq : ⇑(h.clm u) = fun x ↦ ψ x / (σ₁ (φ x) : ℂ) := by
      ext x
      rw [h.clm_apply, weightedCompMap_apply, invWeightFun_apply, mul_one_div]
    have hle := le_quasiOpNorm ENNReal.zero_lt_top hp h.clm u
    rw [norm_invWeightFun_top (T := T) (o := o) hT σ₁ hσ₁, mul_one, norm_def, hu_eq] at hle
    exact hle

/-- For $0 < p \le \infty$, $C_\varphi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$
is bounded if and only if $1 / (\sigma_1 \circ \varphi) \in \mathbb{T}_{\sigma_2,p}$. -/
theorem isBoundedHardyOp_comp_from_top_iff (hp : 0 < p) {φ : V → V} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (compMap φ) ↔
      MemWeightedTreeHardy T o σ₂ p (fun x ↦ (1 : ℂ) / (σ₁ (φ x) : ℂ)) := by
  rw [compMap_eq_weightedCompMap]
  exact isBoundedHardyOp_weightedComp_from_top_iff hp

/-- Operator norm/quasi-norm of $C_\varphi : \mathbb{T}_{\sigma_1,\infty} \to
\mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$). -/
theorem quasiOpNorm_comp_from_top (hp : 0 < p) {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (compMap φ)) :
    quasiOpNorm h.clm = hardyNorm T o σ₂ p (fun x ↦ (1 : ℂ) / (σ₁ (φ x) : ℂ)) := by
  have h' : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap 1 φ) :=
    compMap_eq_weightedCompMap φ ▸ h
  rw [quasiOpNorm_congr_op (compMap_eq_weightedCompMap φ) h h']
  exact quasiOpNorm_weightedComp_from_top hp h'

/-- For $0 < p \le \infty$, $M_\psi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ is
bounded if and only if $\psi / \sigma_1 \in \mathbb{T}_{\sigma_2,p}$. -/
theorem isBoundedHardyOp_mul_from_top_iff (hp : 0 < p) {ψ : V → ℂ} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (mulMap ψ) ↔
      MemWeightedTreeHardy T o σ₂ p (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
  rw [mulMap_eq_weightedCompMap]
  exact isBoundedHardyOp_weightedComp_from_top_iff hp

/-- Operator norm/quasi-norm of $M_\psi : \mathbb{T}_{\sigma_1,\infty} \to
\mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$). -/
theorem quasiOpNorm_mul_from_top (hp : 0 < p) {ψ : V → ℂ}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (mulMap ψ)) :
    quasiOpNorm h.clm = hardyNorm T o σ₂ p (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
  have h' : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ p (weightedCompMap ψ id) :=
    mulMap_eq_weightedCompMap ψ ▸ h
  rw [quasiOpNorm_congr_op (mulMap_eq_weightedCompMap ψ) h h']
  exact quasiOpNorm_weightedComp_from_top hp h'

end FromTop

/-! ### Boundedness from $\mathbb{T}_{\sigma_1,p}$ to $\mathbb{T}_{\sigma_2,\infty}$ -/

section ToTop

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}

private theorem weightedComp_to_top_lower_le (hp0 : 0 < p) {ψ : V → ℂ} {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (x : V) :
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≤
      quasiOpNorm h.clm := by
  let fx := normalizedPoint T hT o σ₁ hσ₁ p (φ x)
  have hpos := hσ₁.pos (φ x)
  have hc_nn : 0 ≤ (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by positivity
  have hval : σ₂ x * ‖h.clm fx x‖ =
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
    rw [h.clm_apply, weightedCompMap_apply, normalizedPoint_apply_self, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc_nn hpos.le)]
    ring
  calc
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)
      = σ₂ x * ‖h.clm fx x‖ := hval.symm
    _ ≤ ‖h.clm fx‖ := mul_norm_apply_le_norm_top (h.clm fx) x
    _ ≤ quasiOpNorm h.clm * ‖fx‖ := le_quasiOpNorm hp0 ENNReal.zero_lt_top h.clm fx
    _ = quasiOpNorm h.clm := by rw [norm_normalizedPoint T hT o σ₁ hσ₁ hp0 (φ x), mul_one]

private theorem weightedComp_to_top_upper_bound (hσ₂ : IsWeight σ₂) (hp0 : 0 < p)
    {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun x : V ↦
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)))
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    MemWeightedTreeHardy T o σ₂ ∞ (weightedCompMap ψ φ ⇑f) ∧
      hardyNorm T o σ₂ ∞ (weightedCompMap ψ φ ⇑f) ≤
        (⨆ x : V,
          σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) *
          ‖f‖ := by
  let M : ℝ := ⨆ x : V,
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)
  have hpt : ∀ x : V, σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤ M * ‖f‖ := by
    intro x
    have hgrow := norm_apply_le hp0 f (φ x)
    calc
      σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
        = (σ₂ x * ‖ψ x‖) * ‖f (φ x)‖ := by rw [weightedCompMap_apply, norm_mul, mul_assoc]
      _ ≤ (σ₂ x * ‖ψ x‖) *
            ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
      _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
            (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) * ‖f‖ := by ring
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (le_ciSup hM x) (norm_nonneg' f)
  refine ⟨(memWeightedTreeHardy_top_iff T o σ₂).mpr ⟨M * ‖f‖, by rintro _ ⟨x, rfl⟩; exact hpt x⟩,
    ?_⟩
  have : Nonempty V := ⟨o⟩
  rw [hardyNorm_top]
  exact ciSup_le hpt

/-- For $0 < p < \infty$, the weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ is bounded if and
only if $\sup_{x \in V} (\sigma_2(x) \|\psi(x)\| / \sigma_1(\varphi(x)))\, c_{|\varphi(x)|}^{1/p}
< \infty$. -/
theorem isBoundedHardyOp_weightedComp_to_top_iff (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ) ↔
      BddAbove (Set.range fun x : V ↦
        σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) := by
  let _ := hp_top
  constructor
  · intro h
    exact ⟨quasiOpNorm h.clm, by rintro _ ⟨x, rfl⟩; exact weightedComp_to_top_lower_le hp0 h x⟩
  · intro hM
    rw [isBoundedHardyOp_iff_exists_bound hp0 ENNReal.zero_lt_top]
    have hM_nn : 0 ≤ ⨆ x : V,
        σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
      have h0 : 0 ≤ σ₂ o * ‖ψ o‖ / σ₁ (φ o) *
          (levelCard T o (T.dist o (φ o)) : ℝ) ^ (1 / p.toReal) :=
        mul_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg o) (norm_nonneg _)) (hσ₁.nonneg (φ o)))
          (by positivity)
      exact h0.trans (le_ciSup hM o)
    exact ⟨fun f ↦ (weightedComp_to_top_upper_bound hσ₂ hp0 hM f).1, _, hM_nn,
      fun f ↦ (weightedComp_to_top_upper_bound hσ₂ hp0 hM f).2⟩

/-- Operator norm/quasi-norm formula for a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$
($0 < p < \infty$). -/
theorem quasiOpNorm_weightedComp_to_top (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    quasiOpNorm h.clm =
      ⨆ x : V,
        σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
  have hM : BddAbove (Set.range fun x : V ↦
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) :=
    (isBoundedHardyOp_weightedComp_to_top_iff hp0 hp_top).mp h
  have hM_nn : 0 ≤ ⨆ x : V,
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
    have h0 : 0 ≤ σ₂ o * ‖ψ o‖ / σ₁ (φ o) *
        (levelCard T o (T.dist o (φ o)) : ℝ) ^ (1 / p.toReal) :=
      mul_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg o) (norm_nonneg _)) (hσ₁.nonneg (φ o)))
        (by positivity)
    exact h0.trans (le_ciSup hM o)
  have : Nonempty V := ⟨o⟩
  refine quasiOpNorm_eq_of_bounds hp0 ENNReal.zero_lt_top h.clm hM_nn ?_
    (ciSup_le (weightedComp_to_top_lower_le hp0 h))
  intro f
  rw [norm_def, h.coe_clm_apply]
  exact (weightedComp_to_top_upper_bound hσ₂ hp0 hM f).2

/-- For $0 < p < \infty$, $C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$
is bounded if and only if $\sup_{x \in V} \frac{\sigma_2(x)}{\sigma_1(\varphi(x))}
c_{|\varphi(x)|}^{1/p} < \infty$. -/
theorem isBoundedHardyOp_comp_to_top_iff (hp0 : 0 < p) (hp_top : p ≠ ∞) {φ : V → V} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (compMap φ) ↔
      BddAbove (Set.range fun x : V ↦
        σ₂ x / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) := by
  rw [compMap_eq_weightedCompMap]
  simpa using (isBoundedHardyOp_weightedComp_to_top_iff (T := T) (hT := hT) (o := o)
    (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp0 hp_top (ψ := 1) (φ := φ))

/-- Operator norm/quasi-norm of $C_\varphi : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,\infty}$ ($0 < p < \infty$). -/
theorem quasiOpNorm_comp_to_top (hp0 : 0 < p) (hp_top : p ≠ ∞) {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (compMap φ)) :
    quasiOpNorm h.clm =
      ⨆ x : V, σ₂ x / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
  have h' : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap 1 φ) :=
    compMap_eq_weightedCompMap φ ▸ h
  rw [quasiOpNorm_congr_op (compMap_eq_weightedCompMap φ) h h']
  simpa using quasiOpNorm_weightedComp_to_top hp0 hp_top h'

/-- For $0 < p < \infty$, $M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ is
bounded if and only if $\sup_{x \in V} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(x)} c_{|x|}^{1/p}
< \infty$. -/
theorem isBoundedHardyOp_mul_to_top_iff (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (mulMap ψ) ↔
      BddAbove (Set.range fun x : V ↦
        σ₂ x * ‖ψ x‖ / σ₁ x * (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal)) := by
  rw [mulMap_eq_weightedCompMap]
  exact isBoundedHardyOp_weightedComp_to_top_iff hp0 hp_top

/-- Operator norm/quasi-norm of $M_\psi : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,\infty}$ ($0 < p < \infty$). -/
theorem quasiOpNorm_mul_to_top (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (mulMap ψ)) :
    quasiOpNorm h.clm =
      ⨆ x : V, σ₂ x * ‖ψ x‖ / σ₁ x * (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) := by
  have h' : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ id) :=
    mulMap_eq_weightedCompMap ψ ▸ h
  rw [quasiOpNorm_congr_op (mulMap_eq_weightedCompMap ψ) h h']
  exact quasiOpNorm_weightedComp_to_top hp0 hp_top h'

end ToTop

/-! ### Level-preimage counting functions $[\varphi(D_n)]$, $N_\varphi(n, w)$, and $N_{m,n}$ -/

/-- The finite set $[\varphi(D_n)] = \{\mathrm{dist}_T(o, \varphi(x)) \mid x \in D_n\}$ of target
levels reached by $\varphi$ on the $n$-th sphere $D_n$. -/
noncomputable def levelImage {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (n : ℕ) : Finset ℕ :=
  (levelSphere T o n).image (fun x ↦ T.dist o (φ x))

theorem levelImage_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (φ : V → V)
    (n : ℕ) :
    levelImage T o φ n = (levelSphere T o n).image (fun x ↦ T.dist o (φ x)) := by rfl

@[simp]
theorem mem_levelImage {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (φ : V → V)
    (n m : ℕ) :
    m ∈ levelImage T o φ n ↔ ∃ x ∈ levelSphere T o n, T.dist o (φ x) = m := by
  simp [levelImage]

/-- The level fiber $\varphi^{-1}(w) \cap D_n = \{x \in D_n \mid \varphi(x) = w\}$ of $\varphi$
over $w \in V$ inside the $n$-th sphere $D_n$. -/
noncomputable def levelFiber {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (n : ℕ) (w : V) : Finset V := by
  classical
  exact {x ∈ levelSphere T o n | φ x = w}

@[simp]
theorem mem_levelFiber {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (n : ℕ) (w x : V) :
    x ∈ levelFiber T o φ n w ↔ x ∈ levelSphere T o n ∧ φ x = w := by
  classical
  simp [levelFiber]

private theorem levelFiber_eq_filter {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (φ : V → V) (n : ℕ) (w : V) [DecidablePred (fun x ↦ φ x = w)] :
    levelFiber T o φ n w = {x ∈ levelSphere T o n | φ x = w} := by
  dsimp [levelFiber]
  exact Finset.filter_congr_decidable (levelSphere T o n) (fun x ↦ φ x = w) _

/-- The level-fiber cardinality $N_\varphi(n, w) = |\{x \in D_n \mid \varphi(x) = w\}|$ counting
elements of $D_n$ mapped to $w$ by $\varphi$. -/
noncomputable def levelFiberCard {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (n : ℕ) (w : V) : ℕ :=
  (levelFiber T o φ n w).card

theorem levelFiberCard_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (φ : V → V) (n : ℕ) (w : V) :
    levelFiberCard T o φ n w = (levelFiber T o φ n w).card := by rfl

/-- The maximum fiber multiplicity $N_{m,n} = \max_{|w|=m} N_\varphi(n, w)$ of $\varphi$ from
$D_n$ into a single vertex of $D_m$. -/
noncomputable def maxLevelFiberCard {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (m n : ℕ) : ℕ :=
  ((levelSphere T o m).image (levelFiberCard T o φ n)).sup id

theorem maxLevelFiberCard_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (m n : ℕ) :
    maxLevelFiberCard T o φ m n =
      ((levelSphere T o m).image (levelFiberCard T o φ n)).sup id := by
  rfl

theorem levelFiberCard_le_maxLevelFiberCard {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {o : V} {φ : V → V} {m n : ℕ} {w : V} (hw : w ∈ levelSphere T o m) :
    levelFiberCard T o φ n w ≤ maxLevelFiberCard T o φ m n := by
  rw [maxLevelFiberCard_def]
  exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hw)

theorem exists_mem_levelSphere_levelFiberCard_eq {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] (hT : T.IsTree) (o : V) (φ : V → V) (m n : ℕ) :
    ∃ v ∈ levelSphere T o m, levelFiberCard T o φ n v = maxLevelFiberCard T o φ m n := by
  have hne : ((levelSphere T o m).image (levelFiberCard T o φ n)).Nonempty :=
    (levelSphere_nonempty hT o m).image _
  obtain ⟨k, hk_mem, hk_sup⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hk_mem
  exact ⟨v, hv_mem, hk_sup.symm⟩

theorem maxLevelFiberCard_eq_zero_of_not_mem_levelImage {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o : V} {φ : V → V} {m n : ℕ}
    (hm : m ∉ levelImage T o φ n) :
    maxLevelFiberCard T o φ m n = 0 := by
  classical
  rw [maxLevelFiberCard_def, Finset.sup_image]
  change (levelSphere T o m).sup (levelFiberCard T o φ n) = ⊥
  rw [Finset.sup_eq_bot_iff]
  intro w hw
  change levelFiberCard T o φ n w = 0
  rw [levelFiberCard_def, levelFiber_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hφx
  apply hm
  rw [mem_levelImage]
  exact ⟨x, hx, by rw [hφx, (mem_levelSphere hT o m).mp hw]⟩

/-! ### Lower and upper operator-norm bounds on $\mathbb{T}_{\sigma,p}$ ($0 < p < \infty$) -/

section SameExponentBounds

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}

/-- Levelwise lower bound on $\|W_{\psi,\varphi}\|^p$ for a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$) tested
against any sphere selector $v_{m,n} \in D_m$. -/
theorem weightedComp_level_lower_bound [Infinite V] (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V} {v : ℕ → ℕ → V} (hv : ∀ m n, v m n ∈ levelSphere T o m)
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) (n : ℕ) :
    (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelFiber T o φ n (v m n),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ) ≤
      quasiOpNorm h.clm ^ p.toReal := by
  classical
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let fn : V → ℂ := fun x ↦
    if x = v (T.dist o x) n then
      (((levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ₁ x : ℝ) : ℂ)
    else 0
  have hmean_fn : ∀ k : ℕ, levelMean T o σ₁ p.toReal k fn = 1 := by
    intro k
    have hc_pos : 0 < (levelCard T o k : ℝ) := by exact_mod_cast levelCard_pos hT o k
    have hvk_dist : T.dist o (v k n) = k := (mem_levelSphere hT o k).mp (hv k n)
    have hsum : (∑ x ∈ levelSphere T o k, σ₁ x ^ p.toReal * ‖fn x‖ ^ p.toReal) =
        levelCard T o k := by
      rw [Finset.sum_eq_single (v k n)]
      · have hpos := hσ₁.pos (v k n)
        have hcr_nn : 0 ≤ (levelCard T o k : ℝ) ^ (1 / p.toReal) := by positivity
        have hfn_v : fn (v k n) =
            (((levelCard T o k : ℝ) ^ (1 / p.toReal) / σ₁ (v k n) : ℝ) : ℂ) := by
          simp [fn, hvk_dist]
        rw [hfn_v, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hcr_nn hpos.le),
          ← Real.mul_rpow hpos.le (div_nonneg hcr_nn hpos.le),
          mul_div_cancel₀ _ hpos.ne', ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne',
          Real.rpow_one]
      · intro x hx hne
        have hxd : T.dist o x = k := (mem_levelSphere hT o k).mp hx
        have hfn_0 : fn x = 0 := by simp [fn, hxd, hne]
        simp [hfn_0, Real.zero_rpow hpr.ne']
      · intro hnot
        exact absurd (hv k n) hnot
    rw [levelMean_def, hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]
  have hfn_mem : MemWeightedTreeHardy T o σ₁ p fn :=
    (memWeightedTreeHardy_iff_bddAbove T o σ₁ hp0.ne' hp_top).mpr
      ⟨1, by rintro _ ⟨k, rfl⟩; simp [hmean_fn k]⟩
  let Fn : WeightedTreeHardy T hT o σ₁ hσ₁ p := ⟨fn, hfn_mem⟩
  have hFn_coe : ⇑Fn = fn := coe_mk fn hfn_mem
  have hFn_norm : ‖Fn‖ = 1 := by
    refine le_antisymm ?_
      (by simpa [hFn_coe, hmean_fn 0] using levelMean_le_norm hp0.ne' hp_top Fn 0)
    rw [norm_le_iff_levelMean_le hp0.ne' hp_top]
    intro k
    simpa [hFn_coe] using (hmean_fn k).le
  have hsum_eq :
      (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelFiber T o φ n (v m n),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ) =
        levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ fn) ^ p.toReal := by
    rw [levelMean_rpow T o hσ₂ hpr n]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ T.dist o (φ x))
      (fun x hx ↦ (mem_levelImage T o φ n _).mpr ⟨x, hx, rfl⟩)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [levelFiber_eq_filter]
    have hv_dist : T.dist o (v m n) = m := (mem_levelSphere hT o m).mp (hv m n)
    have hsub : ({x ∈ levelSphere T o n | φ x = v m n} : Finset V) ⊆
        {x ∈ levelSphere T o n | T.dist o (φ x) = m} := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, by rw [hx.2, hv_dist]⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      have hpos := hσ₁.pos (φ x)
      have hcr_nn : 0 ≤ (levelCard T o m : ℝ) ^ (1 / p.toReal) := by positivity
      have hfn_φ : fn (φ x) =
          (((levelCard T o m : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) : ℝ) : ℂ) := by
        have hv_apply : fn (v m n) =
            (((levelCard T o m : ℝ) ^ (1 / p.toReal) / σ₁ (v m n) : ℝ) : ℂ) := by
          simp [fn, hv_dist]
        simpa only [hx.2] using hv_apply
      rw [weightedCompMap_apply, hfn_φ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hcr_nn hpos.le),
        ← Real.mul_rpow (hσ₂.nonneg x) (mul_nonneg (norm_nonneg _) (div_nonneg hcr_nn hpos.le))]
      have hmul_eq : σ₂ x * (‖ψ x‖ * ((levelCard T o m : ℝ) ^ (1 / p.toReal) / σ₁ (φ x))) =
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (levelCard T o m : ℝ) ^ (1 / p.toReal) := by ring
      rw [hmul_eq,
        Real.mul_rpow (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpos.le) hcr_nn,
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hpr.ne', Real.rpow_one]
    · intro x hx hnot
      rw [Finset.mem_filter] at hx
      have hne : φ x ≠ v m n := fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hx.1, heq⟩)
      have hfn_0 : fn (φ x) = 0 := by simp [fn, hx.2, hne]
      simp [weightedCompMap_apply, hfn_0, Real.zero_rpow hpr.ne']
  have hmean_le : levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ fn) ≤ quasiOpNorm h.clm := by
    calc
      levelMean T o σ₂ p.toReal n (weightedCompMap ψ φ fn)
        = levelMean T o σ₂ p.toReal n (h.clm Fn) := by rw [h.coe_clm_apply Fn, hFn_coe]
      _ ≤ ‖h.clm Fn‖ := levelMean_le_norm hp0.ne' hp_top (h.clm Fn) n
      _ ≤ quasiOpNorm h.clm * ‖Fn‖ := le_quasiOpNorm hp0 hp0 h.clm Fn
      _ = quasiOpNorm h.clm := by rw [hFn_norm, mul_one]
  rw [hsum_eq]
  exact Real.rpow_le_rpow (levelMean_nonneg T o hσ₂ _ n _) hmean_le hpr.le

/-- Boundedness above of the levelwise lower-bound sequence for a bounded operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$). -/
theorem bddAbove_weightedComp_level [Infinite V] (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V} {v : ℕ → ℕ → V} (hv : ∀ m n, v m n ∈ levelSphere T o m)
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelFiber T o φ n (v m n),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) :=
  ⟨quasiOpNorm h.clm ^ p.toReal, by
    rintro _ ⟨n, rfl⟩
    exact weightedComp_level_lower_bound hp0 hp_top hv h n⟩

/-- Supremum lower bound on $\|W_{\psi,\varphi}\|^p$ for a bounded operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$),
holding for every sphere selector $v_{m,n} \in D_m$ (in particular any fiber-multiplicity
maximizer). -/
theorem ciSup_weightedComp_level_le_quasiOpNorm_rpow [Infinite V] (hp0 : 0 < p)
    (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V} {v : ℕ → ℕ → V}
    (hv : ∀ m n, v m n ∈ levelSphere T o m)
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    (⨆ n : ℕ,
      (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelFiber T o φ n (v m n),
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) ≤
      quasiOpNorm h.clm ^ p.toReal :=
  ciSup_le (weightedComp_level_lower_bound hp0 hp_top hv h)

/-- Existence of a sphere selector $v_{m,n} \in D_m$ achieving the maximum fiber multiplicity
$N_\varphi(n, v_{m,n}) = N_{m,n}$ and satisfying the lower bound on $\|W_{\psi,\varphi}\|^p$. -/
theorem exists_maximizer_ciSup_weightedComp_level_le_quasiOpNorm_rpow [Infinite V]
    (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    ∃ v : ℕ → ℕ → V,
      (∀ m n, v m n ∈ levelSphere T o m) ∧
      (∀ m n, levelFiberCard T o φ n (v m n) = maxLevelFiberCard T o φ m n) ∧
      BddAbove (Set.range fun n : ℕ ↦
        (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelFiber T o φ n (v m n),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) ∧
      (⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelFiber T o φ n (v m n),
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) ≤
        quasiOpNorm h.clm ^ p.toReal := by
  choose v hv_mem hv_eq using fun m n ↦ exists_mem_levelSphere_levelFiberCard_eq hT o φ m n
  exact ⟨v, hv_mem, hv_eq, bddAbove_weightedComp_level hp0 hp_top hv_mem h,
    ciSup_weightedComp_level_le_quasiOpNorm_rpow hp0 hp_top hv_mem h⟩

private theorem isBoundedHardyOp_of_levelMean_rpow_le (hT : T.IsTree) (hσ₂ : IsWeight σ₂)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)} {A : ℕ → ℝ}
    (hA_nn : ∀ n, 0 ≤ A n) (hA_bdd : BddAbove (Set.range A))
    (hstep : ∀ (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) (n : ℕ),
      levelMean T o σ₂ p.toReal n (L ⇑f) ^ p.toReal ≤ A n * ‖f‖ ^ p.toReal) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p L ∧
      ∀ h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p L,
        quasiOpNorm h.clm ^ p.toReal ≤ ⨆ n : ℕ, A n := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let M : ℝ := ⨆ n : ℕ, A n
  have hM_nn : 0 ≤ M := (hA_nn 0).trans (le_ciSup hA_bdd 0)
  have hbound : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ p (L ⇑f) ∧
        hardyNorm T o σ₂ p (L ⇑f) ≤ M ^ (1 / p.toReal) * ‖f‖ := by
    intro f
    have hmean_le : ∀ n : ℕ, levelMean T o σ₂ p.toReal n (L ⇑f) ≤ M ^ (1 / p.toReal) * ‖f‖ := by
      intro n
      have hrpow : levelMean T o σ₂ p.toReal n (L ⇑f) ^ p.toReal ≤ M * ‖f‖ ^ p.toReal :=
        (hstep f n).trans
          (mul_le_mul_of_nonneg_right (le_ciSup hA_bdd n) (Real.rpow_nonneg (norm_nonneg' f) _))
      have hlhs_nn : 0 ≤ levelMean T o σ₂ p.toReal n (L ⇑f) ^ p.toReal :=
        Real.rpow_nonneg (levelMean_nonneg T o hσ₂ _ n _) _
      calc
        levelMean T o σ₂ p.toReal n (L ⇑f)
          = (levelMean T o σ₂ p.toReal n (L ⇑f) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (levelMean_nonneg T o hσ₂ _ n _), mul_one_div_cancel hpr.ne',
              Real.rpow_one]
        _ ≤ (M * ‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow hlhs_nn hrpow (by positivity)
        _ = M ^ (1 / p.toReal) * ‖f‖ := by
            rw [Real.mul_rpow hM_nn (Real.rpow_nonneg (norm_nonneg' f) _),
              ← Real.rpow_mul (norm_nonneg' f), mul_one_div_cancel hpr.ne', Real.rpow_one]
    refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₂ hp0.ne' hp_top).mpr
      ⟨M ^ (1 / p.toReal) * ‖f‖, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩, ?_⟩
    rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp0.ne' hp_top]
    exact ciSup_le hmean_le
  refine ⟨(isBoundedHardyOp_iff_exists_bound hp0 hp0).mpr
    ⟨fun f ↦ (hbound f).1, _, Real.rpow_nonneg hM_nn _, fun f ↦ (hbound f).2⟩, fun h ↦ ?_⟩
  have hle : quasiOpNorm h.clm ≤ M ^ (1 / p.toReal) := by
    refine quasiOpNorm_le_bound hp0 hp0 h.clm (Real.rpow_nonneg hM_nn _) fun f ↦ ?_
    rw [norm_def, h.coe_clm_apply]
    exact (hbound f).2
  calc
    quasiOpNorm h.clm ^ p.toReal ≤ (M ^ (1 / p.toReal)) ^ p.toReal :=
      Real.rpow_le_rpow (quasiOpNorm_nonneg h.clm) hle hpr.le
    _ = M := by rw [← Real.rpow_mul hM_nn, one_div_mul_cancel hpr.ne', Real.rpow_one]

private theorem weightedComp_sum_bound_pair (hT : T.IsTree) (hσ₁ : IsWeight σ₁)
    (hσ₂ : IsWeight σ₂) (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) ∧
      ∀ h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ),
        quasiOpNorm h.clm ^ p.toReal ≤
          ⨆ n : ℕ,
            (1 / (levelCard T o n : ℝ)) *
              ∑ m ∈ levelImage T o φ n,
                ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
                  (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  refine isBoundedHardyOp_of_levelMean_rpow_le hT hσ₂ hp0 hp_top ?_ hM fun f n ↦ ?_
  · intro n
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg
        (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))) _)
        (by positivity))
  · rw [levelMean_rpow T o hσ₂ hpr n,
      ← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ T.dist o (φ x))
        (fun x hx ↦ (mem_levelImage T o φ n _).mpr ⟨x, hx, rfl⟩)]
    calc
      (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
              σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
        ≤ (1 / (levelCard T o n : ℝ)) *
            ∑ m ∈ levelImage T o φ n,
              ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
                ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) *
                  ‖f‖ ^ p.toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum fun x hx ↦ ?_) (by positivity)
          rw [Finset.mem_filter] at hx
          have hgrow := norm_apply_le hp0 f (φ x)
          rw [hx.2] at hgrow
          have hpt : σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ ≤
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (levelCard T o m : ℝ) ^ (1 / p.toReal) * ‖f‖ := by
            calc
              σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
                = (σ₂ x * ‖ψ x‖) * ‖f (φ x)‖ := by
                  rw [weightedCompMap_apply, norm_mul, mul_assoc]
              _ ≤ (σ₂ x * ‖ψ x‖) *
                    ((levelCard T o m : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) * ‖f‖) :=
                  mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
              _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
                    (levelCard T o m : ℝ) ^ (1 / p.toReal) * ‖f‖ := by ring
          have ha_nn : 0 ≤ σ₂ x * ‖ψ x‖ / σ₁ (φ x) :=
            div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) (hσ₁.nonneg (φ x))
          have hc_nn : 0 ≤ (levelCard T o m : ℝ) ^ (1 / p.toReal) := by positivity
          calc
            σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
              = (σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖) ^ p.toReal :=
                (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
            _ ≤ ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) *
                  (levelCard T o m : ℝ) ^ (1 / p.toReal) * ‖f‖) ^ p.toReal :=
                Real.rpow_le_rpow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpt hpr.le
            _ = ((σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) *
                  ‖f‖ ^ p.toReal := by
                rw [Real.mul_rpow (mul_nonneg ha_nn hc_nn) (norm_nonneg' f),
                  Real.mul_rpow ha_nn hc_nn, ← Real.rpow_mul (Nat.cast_nonneg _),
                  one_div_mul_cancel hpr.ne', Real.rpow_one]
      _ = ((1 / (levelCard T o n : ℝ)) *
            ∑ m ∈ levelImage T o φ n,
              ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
                (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)) *
            ‖f‖ ^ p.toReal := by
          simp_rw [← Finset.sum_mul, mul_assoc]

/-- Sufficient condition for boundedness of
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$) via
level-preimage weighted sums. -/
theorem isBoundedHardyOp_weightedComp_of_bddAbove_sum (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) :=
  (weightedComp_sum_bound_pair hT hσ₁ hσ₂ hp0 hp_top hM).1

/-- Upper bound $\|W_{\psi,\varphi}\|^p \le M$ associated with
`isBoundedHardyOp_weightedComp_of_bddAbove_sum` ($0 < p < \infty$). -/
theorem quasiOpNorm_rpow_weightedComp_le (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ)))
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    quasiOpNorm h.clm ^ p.toReal ≤
      ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
              (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal * (levelCard T o m : ℝ) :=
  (weightedComp_sum_bound_pair hT hσ₁ hσ₂ hp0 hp_top hM).2 h

end SameExponentBounds

/-! ### Maximum-multiplicity bound and exact unweighted composition norm on $\mathbb{T}_p$ -/

/-- Finite-fiber weight supremum
$\sup_{|x|=n,\, |\varphi(x)|=m} \left(\sigma_2(x) \|\psi(x)\| / \sigma_1(\varphi(x))\right)^p$
on the finite subtype $\{x \in D_n \mid \mathrm{dist}_T(o, \varphi(x)) = m\}$ ($0$ when empty). -/
noncomputable def fiberWeightSup {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ₁ σ₂ : V → ℝ) (ψ : V → ℂ) (φ : V → V) (p : ℝ) (m n : ℕ) : ℝ :=
  ⨆ x : {x : V // x ∈ levelSphere T o n ∧ T.dist o (φ x) = m},
    (σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) ^ p

theorem fiberWeightSup_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ₁ σ₂ : V → ℝ) (ψ : V → ℂ) (φ : V → V) (p : ℝ) (m n : ℕ) :
    fiberWeightSup T o σ₁ σ₂ ψ φ p m n =
      ⨆ x : {x : V // x ∈ levelSphere T o n ∧ T.dist o (φ x) = m},
        (σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) ^ p := by rfl

section MaxMultiplicity

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}

private theorem finite_fiberSubtype (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (φ : V → V) (m n : ℕ) :
    Finite {x : V // x ∈ levelSphere T o n ∧ T.dist o (φ x) = m} := by
  have hfin : {x : V | x ∈ levelSphere T o n ∧ T.dist o (φ x) = m}.Finite :=
    (levelSphere T o n).finite_toSet.subset fun _ hx ↦ hx.1
  exact hfin.to_subtype

private theorem fiberWeightSup_nonneg (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂) (ψ : V → ℂ) (φ : V → V) (q : ℝ) (m n : ℕ) :
    0 ≤ fiberWeightSup T o σ₁ σ₂ ψ φ q m n := by
  let S := {x : V // x ∈ levelSphere T o n ∧ T.dist o (φ x) = m}
  have : Finite S := finite_fiberSubtype T o φ m n
  rw [fiberWeightSup_def]
  rcases isEmpty_or_nonempty S with hemp | hne
  · simp [S]
  · obtain ⟨x₀⟩ := hne
    have h0 : 0 ≤ (σ₂ x₀.1 * ‖ψ x₀.1‖ / σ₁ (φ x₀.1)) ^ q :=
      Real.rpow_nonneg
        (div_nonneg (mul_nonneg (hσ₂.nonneg x₀.1) (norm_nonneg _)) (hσ₁.nonneg (φ x₀.1))) _
    have hb : BddAbove (Set.range fun y : S ↦ (σ₂ y.1 * ‖ψ y.1‖ / σ₁ (φ y.1)) ^ q) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact h0.trans (le_ciSup hb x₀)

private theorem le_fiberWeightSup (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ₁ σ₂ : V → ℝ) (ψ : V → ℂ) (φ : V → V) (q : ℝ) {m n : ℕ} {x : V}
    (hx : x ∈ levelSphere T o n) (hm : T.dist o (φ x) = m) :
    (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ q ≤ fiberWeightSup T o σ₁ σ₂ ψ φ q m n := by
  let S := {y : V // y ∈ levelSphere T o n ∧ T.dist o (φ y) = m}
  have : Finite S := finite_fiberSubtype T o φ m n
  have hb : BddAbove (Set.range fun y : S ↦ (σ₂ y.1 * ‖ψ y.1‖ / σ₁ (φ y.1)) ^ q) :=
    Set.Finite.bddAbove (Set.finite_range _)
  rw [fiberWeightSup_def]
  exact le_ciSup hb (⟨x, hx, hm⟩ : S)

/-- For fixed $n \in \mathbb{N}$, the series term
$m \mapsto N_{m,n}\, c_m\, \mathrm{fiberWeightSup}(m, n)$ vanishes outside $[\varphi(D_n)]$ and is
therefore summable. -/
theorem summable_maxLevelFiberCard_term (hT : T.IsTree) (o : V) (σ₁ σ₂ : V → ℝ) (ψ : V → ℂ)
    (φ : V → V) (q : ℝ) (n : ℕ) :
    Summable fun m : ℕ ↦
      (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
        fiberWeightSup T o σ₁ σ₂ ψ φ q m n := by
  refine summable_of_ne_finset_zero (s := levelImage T o φ n) fun m hm ↦ ?_
  simp [maxLevelFiberCard_eq_zero_of_not_mem_levelImage hT hm]

theorem tsum_maxLevelFiberCard_term (hT : T.IsTree) (o : V) (σ₁ σ₂ : V → ℝ) (ψ : V → ℂ)
    (φ : V → V) (q : ℝ) (n : ℕ) :
    (∑' m : ℕ,
      (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
        fiberWeightSup T o σ₁ σ₂ ψ φ q m n) =
      ∑ m ∈ levelImage T o φ n,
        (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
          fiberWeightSup T o σ₁ σ₂ ψ φ q m n := by
  refine tsum_eq_sum fun m hm ↦ ?_
  simp [maxLevelFiberCard_eq_zero_of_not_mem_levelImage hT hm]

private theorem weightedComp_maxFiber_bound_pair (hT : T.IsTree) (hσ₁ : IsWeight σ₁)
    (hσ₂ : IsWeight σ₂) (hp0 : 0 < p) (hp_top : p ≠ ∞) {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ,
          (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
            fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) ∧
      ∀ h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ),
        quasiOpNorm h.clm ^ p.toReal ≤
          ⨆ n : ℕ,
            (1 / (levelCard T o n : ℝ)) *
              ∑' m : ℕ,
                (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
                  fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  refine isBoundedHardyOp_of_levelMean_rpow_le hT hσ₂ hp0 hp_top ?_ hM
    fun f n ↦ ?_
  · intro n
    rw [tsum_maxLevelFiberCard_term hT]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (fiberWeightSup_nonneg T o hσ₁ hσ₂ ψ φ p.toReal m n))
  · rw [levelMean_rpow T o hσ₂ hpr n,
      ← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ T.dist o (φ x))
        (fun x hx ↦ (mem_levelImage T o φ n _).mpr ⟨x, hx, rfl⟩)]
    have hinner : ∀ m ∈ levelImage T o φ n,
        (∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
          σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal) ≤
        ((maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
          fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n) * ‖f‖ ^ p.toReal := by
      intro m hm
      obtain ⟨x₀, _, hx₀_m⟩ := (mem_levelImage T o φ n m).mp hm
      have hc_m_pos : 0 < (levelCard T o m : ℝ) := by
        rw [levelCard_def]
        exact_mod_cast Finset.card_pos.mpr ⟨φ x₀, (mem_levelSphere hT o m).mpr hx₀_m⟩
      have hstep1 : (∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
          σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal) ≤
          fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n *
            ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
              σ₁ (φ x) ^ p.toReal * ‖f (φ x)‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        have hpos := hσ₁.pos (φ x)
        have hsplit : σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖ =
            (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (σ₁ (φ x) * ‖f (φ x)‖) := by
          rw [weightedCompMap_apply, norm_mul]
          field_simp [hpos.ne']
        calc
          σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
            = (σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖) ^ p.toReal :=
              (Real.mul_rpow (hσ₂.nonneg x) (norm_nonneg _)).symm
          _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) ^ p.toReal *
                (σ₁ (φ x) ^ p.toReal * ‖f (φ x)‖ ^ p.toReal) := by
              rw [hsplit, Real.mul_rpow
                (div_nonneg (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _)) hpos.le)
                (mul_nonneg hpos.le (norm_nonneg _)),
                Real.mul_rpow hpos.le (norm_nonneg _)]
          _ ≤ fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n *
                (σ₁ (φ x) ^ p.toReal * ‖f (φ x)‖ ^ p.toReal) :=
              mul_le_mul_of_nonneg_right
                (le_fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal hx.1 hx.2)
                (mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
      have hstep2 : (∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
          σ₁ (φ x) ^ p.toReal * ‖f (φ x)‖ ^ p.toReal) ≤
          (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) * ‖f‖ ^ p.toReal := by
        classical
        rw [← Finset.sum_fiberwise_of_maps_to (t := levelSphere T o m) (g := φ)
          (fun x hx ↦ (mem_levelSphere hT o m).mpr (Finset.mem_filter.mp hx).2)]
        have hfib_eq : ∀ w ∈ levelSphere T o m,
            (∑ x ∈ {x ∈ levelSphere T o n | T.dist o (φ x) = m} with φ x = w,
              σ₁ (φ x) ^ p.toReal * ‖f (φ x)‖ ^ p.toReal) =
            (levelFiberCard T o φ n w : ℝ) * (σ₁ w ^ p.toReal * ‖f w‖ ^ p.toReal) := by
          intro w hw
          have hfilter : ({x ∈ {x ∈ levelSphere T o n | T.dist o (φ x) = m} | φ x = w} :
              Finset V) = {x ∈ levelSphere T o n | φ x = w} := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
              fun h ↦ ⟨⟨h.1, by rw [h.2, (mem_levelSphere hT o m).mp hw]⟩, h.2⟩⟩
          rw [hfilter, Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
          rw [Finset.sum_const, nsmul_eq_mul, ← levelFiber_eq_filter, ← levelFiberCard_def]
        rw [Finset.sum_congr rfl hfib_eq]
        calc
          (∑ w ∈ levelSphere T o m,
              (levelFiberCard T o φ n w : ℝ) * (σ₁ w ^ p.toReal * ‖f w‖ ^ p.toReal))
            ≤ ∑ w ∈ levelSphere T o m,
                (maxLevelFiberCard T o φ m n : ℝ) * (σ₁ w ^ p.toReal * ‖f w‖ ^ p.toReal) := by
              refine Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_right ?_ ?_
              · exact_mod_cast levelFiberCard_le_maxLevelFiberCard hw
              · exact mul_nonneg (Real.rpow_nonneg (hσ₁.nonneg w) _)
                  (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (maxLevelFiberCard T o φ m n : ℝ) *
                ((levelCard T o m : ℝ) * levelMean T o σ₁ p.toReal m f ^ p.toReal) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [levelMean_rpow T o hσ₁ hpr m f, ← mul_assoc,
                mul_one_div_cancel hc_m_pos.ne', one_mul]
          _ ≤ (maxLevelFiberCard T o φ m n : ℝ) * ((levelCard T o m : ℝ) * ‖f‖ ^ p.toReal) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (levelMean_nonneg T o hσ₁ _ m f)
                    (levelMean_le_norm hp0.ne' hp_top f m) hpr.le) hc_m_pos.le) (by positivity)
          _ = (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) * ‖f‖ ^ p.toReal :=
              (mul_assoc _ _ _).symm
      calc
        (∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
            σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal)
          ≤ fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n *
              ((maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) * ‖f‖ ^ p.toReal) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2
              (fiberWeightSup_nonneg T o hσ₁ hσ₂ ψ φ p.toReal m n))
        _ = ((maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
              fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n) * ‖f‖ ^ p.toReal := by ring
    calc
      (1 / (levelCard T o n : ℝ)) *
          ∑ m ∈ levelImage T o φ n,
            ∑ x ∈ levelSphere T o n with T.dist o (φ x) = m,
              σ₂ x ^ p.toReal * ‖weightedCompMap ψ φ ⇑f x‖ ^ p.toReal
        ≤ (1 / (levelCard T o n : ℝ)) *
            ∑ m ∈ levelImage T o φ n,
              ((maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
                fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n) * ‖f‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = ((1 / (levelCard T o n : ℝ)) *
            ∑' m : ℕ,
              (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
                fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n) * ‖f‖ ^ p.toReal := by
          rw [tsum_maxLevelFiberCard_term hT, ← Finset.sum_mul, mul_assoc]

/-- Sufficient condition for boundedness of
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$) in
terms of maximum fiber multiplicities $N_{m,n}$ and levelwise fiber weight suprema. -/
theorem isBoundedHardyOp_weightedComp_of_bddAbove_maxLevelFiberCard (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ,
          (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
            fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ) :=
  (weightedComp_maxFiber_bound_pair hT hσ₁ hσ₂ hp0 hp_top hM).1

/-- Operator-norm upper bound associated with
`isBoundedHardyOp_weightedComp_of_bddAbove_maxLevelFiberCard` ($0 < p < \infty$). -/
theorem quasiOpNorm_rpow_le_of_bddAbove_maxLevelFiberCard (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {ψ : V → ℂ} {φ : V → V}
    (hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ,
          (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
            fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n))
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (weightedCompMap ψ φ)) :
    quasiOpNorm h.clm ^ p.toReal ≤
      ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑' m : ℕ,
            (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
              fiberWeightSup T o σ₁ σ₂ ψ φ p.toReal m n :=
  (weightedComp_maxFiber_bound_pair hT hσ₁ hσ₂ hp0 hp_top hM).2 h

private theorem tsum_maxLevelFiberCard_unweighted (hT : T.IsTree) (o : V) (φ : V → V) (n : ℕ) :
    (∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ)) =
      ∑ m ∈ levelImage T o φ n, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) := by
  refine tsum_eq_sum fun m hm ↦ ?_
  simp [maxLevelFiberCard_eq_zero_of_not_mem_levelImage hT hm]

private theorem tsum_maxLevelFiberCard_one_eq (hT : T.IsTree) (o : V) (φ : V → V) (q : ℝ)
    (n : ℕ) :
    (∑' m : ℕ,
      (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
        fiberWeightSup T o 1 1 1 φ q m n) =
      ∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) := by
  rw [tsum_maxLevelFiberCard_term hT, tsum_maxLevelFiberCard_unweighted hT]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨x₀, hx₀, hx₀_m⟩ := (mem_levelImage T o φ n m).mp hm
  have : Nonempty {x : V // x ∈ levelSphere T o n ∧ T.dist o (φ x) = m} := ⟨⟨x₀, hx₀, hx₀_m⟩⟩
  have hsup : fiberWeightSup T o 1 1 1 φ q m n = 1 := by
    rw [fiberWeightSup_def]
    simp
  rw [hsup, mul_one]

private theorem unweighted_level_sum_eq (hT : T.IsTree) {φ : V → V}
    {v : ℕ → ℕ → V} (hv_eq : ∀ m n, levelFiberCard T o φ n (v m n) = maxLevelFiberCard T o φ m n)
    (q : ℝ) (n : ℕ) :
    (1 / (levelCard T o n : ℝ)) *
        ∑ m ∈ levelImage T o φ n,
          ∑ x ∈ levelFiber T o φ n (v m n),
            ((1 : V → ℝ) x * ‖(1 : V → ℂ) x‖ / (1 : V → ℝ) (φ x)) ^ q *
              (levelCard T o m : ℝ) =
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) := by
  rw [tsum_maxLevelFiberCard_unweighted hT]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [← levelFiberCard_def, hv_eq m n]

/-- On the unweighted discrete Hardy space $\mathbb{T}_p = \mathbb{T}_{1,p}$ ($0 < p < \infty$),
$C_\varphi : \mathbb{T}_p \to \mathbb{T}_p$ is bounded if and only if
$\sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{m=0}^\infty N_{m,n} c_m < \infty$. -/
theorem isBoundedHardyOp_comp_treeHardy_iff [Infinite V] (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {φ : V → V} :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (compMap φ) ↔
      BddAbove (Set.range fun n : ℕ ↦
        (1 / (levelCard T o n : ℝ)) *
          ∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ)) := by
  classical
  rw [compMap_eq_weightedCompMap]
  constructor
  · intro h
    choose v hv_mem hv_eq using fun m n ↦ exists_mem_levelSphere_levelFiberCard_eq hT o φ m n
    have hb := bddAbove_weightedComp_level hp0 hp_top hv_mem h
    simpa only [unweighted_level_sum_eq (o := o) hT hv_eq p.toReal] using hb
  · intro hM
    have hM' : BddAbove (Set.range fun n : ℕ ↦
        (1 / (levelCard T o n : ℝ)) *
          ∑' m : ℕ,
            (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
              fiberWeightSup T o 1 1 1 φ p.toReal m n) := by
      simpa only [tsum_maxLevelFiberCard_one_eq hT o φ p.toReal] using hM
    exact isBoundedHardyOp_weightedComp_of_bddAbove_maxLevelFiberCard hp0 hp_top hM'

/-- Exact operator-norm identity
$\|C_\varphi\|^p = \sup_{n \in \mathbb{N}} \frac{1}{c_n} \sum_{m=0}^\infty N_{m,n} c_m$ on the
unweighted discrete Hardy space $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem quasiOpNorm_comp_treeHardy_rpow [Infinite V] (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {φ : V → V} (h : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (compMap φ)) :
    quasiOpNorm h.clm ^ p.toReal =
      ⨆ n : ℕ,
        (1 / (levelCard T o n : ℝ)) *
          ∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) := by
  classical
  have hM : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ, (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ)) :=
    (isBoundedHardyOp_comp_treeHardy_iff hp0 hp_top).mp h
  have h' : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (weightedCompMap 1 φ) :=
    compMap_eq_weightedCompMap φ ▸ h
  rw [quasiOpNorm_congr_op (compMap_eq_weightedCompMap φ) h h']
  have hM' : BddAbove (Set.range fun n : ℕ ↦
      (1 / (levelCard T o n : ℝ)) *
        ∑' m : ℕ,
          (maxLevelFiberCard T o φ m n : ℝ) * (levelCard T o m : ℝ) *
            fiberWeightSup T o 1 1 1 φ p.toReal m n) := by
    simpa only [tsum_maxLevelFiberCard_one_eq hT o φ p.toReal] using hM
  refine le_antisymm ?_ ?_
  · simpa only [tsum_maxLevelFiberCard_one_eq hT o φ p.toReal] using
      quasiOpNorm_rpow_le_of_bddAbove_maxLevelFiberCard hp0 hp_top hM' h'
  · choose v hv_mem hv_eq using fun m n ↦ exists_mem_levelSphere_levelFiberCard_eq hT o φ m n
    simpa only [unweighted_level_sum_eq (o := o) hT hv_eq p.toReal] using
      ciSup_weightedComp_level_le_quasiOpNorm_rpow hp0 hp_top hv_mem h'

end MaxMultiplicity

/-! ### Multiplication operators and inclusion between $\mathbb{T}_{\sigma_1,p}$ and
$\mathbb{T}_{\sigma_2,p}$ -/

section MultiplicationAndInclusion

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞}

private theorem mulOp_lower_le (hp : 0 < p) {ψ : V → ℂ}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ)) (y : V) :
    σ₂ y * ‖ψ y / (σ₁ y : ℂ)‖ ≤ quasiOpNorm h.clm := by
  let fy := normalizedPoint T hT o σ₁ hσ₁ p y
  let cy : ℂ := ψ y * (((levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ₁ y : ℝ) : ℂ)
  have hclm_eq : h.clm fy = cy • pointIndicator T hT o σ₂ hσ₂ p y := by
    refine DFunLike.coe_injective ?_
    ext x
    rw [h.coe_clm_apply, coe_smul, mulMap_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp [fy, cy]
    · simp [fy, normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hxy,
        pointIndicator_apply_of_ne T hT o σ₂ hσ₂ p hxy]
  have hy_mem : y ∈ levelSphere T o (T.dist o y) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o y) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hcr_pos : 0 < (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hc_pos _
  have hpos₁ := hσ₁.pos y
  have hnorm_eq : ‖h.clm fy‖ = σ₂ y * ‖ψ y / (σ₁ y : ℂ)‖ := by
    rw [hclm_eq, norm_smul' hp, norm_pointIndicator T hT o σ₂ hσ₂ hp y]
    simp only [cy, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos₁.le,
      Real.norm_of_nonneg (div_nonneg hcr_pos.le hpos₁.le)]
    field_simp [hcr_pos.ne', hpos₁.ne']
  calc
    σ₂ y * ‖ψ y / (σ₁ y : ℂ)‖ = ‖h.clm fy‖ := hnorm_eq.symm
    _ ≤ quasiOpNorm h.clm * ‖fy‖ := le_quasiOpNorm hp hp h.clm fy
    _ = quasiOpNorm h.clm := by rw [norm_normalizedPoint T hT o σ₁ hσ₁ hp y, mul_one]

private theorem mulOp_upper_bound (hσ₂ : IsWeight σ₂) (hp : 0 < p) {ψ : V → ℂ}
    (hΦ : MemWeightedTreeHardy T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)))
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    MemWeightedTreeHardy T o σ₂ p (mulMap ψ ⇑f) ∧
      hardyNorm T o σ₂ p (mulMap ψ ⇑f) ≤
        hardyNorm T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) * ‖f‖ := by
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ ∞ := ⟨fun x ↦ ψ x / (σ₁ x : ℂ), hΦ⟩
  have hg_norm : ‖g‖ = hardyNorm T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
    rw [norm_def, coe_mk]
  have hpt : ∀ x : V, σ₂ x * ‖mulMap ψ ⇑f x‖ ≤ ‖g‖ * (σ₁ x * ‖f x‖) := by
    intro x
    have hpos₁ := hσ₁.pos x
    calc
      σ₂ x * ‖mulMap ψ ⇑f x‖
        = (σ₂ x * ‖g x‖) * (σ₁ x * ‖f x‖) := by
          simp only [g, mulMap_apply, coe_mk, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hpos₁.le]
          field_simp [hpos₁.ne']
      _ ≤ ‖g‖ * (σ₁ x * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (mul_norm_apply_le_norm_top g x)
            (mul_nonneg hpos₁.le (norm_nonneg _))
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hub : ∀ x : V, σ₂ x * ‖mulMap ψ ⇑f x‖ ≤ ‖g‖ * ‖f‖ := fun x ↦
      (hpt x).trans (mul_le_mul_of_nonneg_left (mul_norm_apply_le_norm_top f x) (norm_nonneg' g))
    refine ⟨(memWeightedTreeHardy_top_iff T o σ₂).mpr
      ⟨‖g‖ * ‖f‖, by rintro _ ⟨x, rfl⟩; exact hub x⟩, ?_⟩
    have : Nonempty V := ⟨o⟩
    rw [hardyNorm_top, ← hg_norm]
    exact ciSup_le hub
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hub : ∀ n : ℕ, levelMean T o σ₂ p.toReal n (mulMap ψ ⇑f) ≤ ‖g‖ * ‖f‖ := fun n ↦
      (levelMean_le_of_pointwise hσ₁ hσ₂ hpr (norm_nonneg' g) n fun x _ ↦ hpt x).trans
        (mul_le_mul_of_nonneg_left (levelMean_le_norm hp.ne' hp_top f n) (norm_nonneg' g))
    refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mpr
      ⟨‖g‖ * ‖f‖, by rintro _ ⟨n, rfl⟩; exact hub n⟩, ?_⟩
    rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp.ne' hp_top, ← hg_norm]
    exact ciSup_le hub

/-- For $0 < p \le \infty$, the multiplication operator
$M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is bounded if and only if
$\psi / \sigma_1 \in \mathbb{T}_{\sigma_2,\infty}$. -/
theorem isBoundedHardyOp_mul_iff (hp : 0 < p) {ψ : V → ℂ} :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ) ↔
      MemWeightedTreeHardy T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
  constructor
  · intro h
    rw [memWeightedTreeHardy_top_iff]
    exact ⟨quasiOpNorm h.clm, by rintro _ ⟨y, rfl⟩; exact mulOp_lower_le hp h y⟩
  · intro hΦ
    rw [isBoundedHardyOp_iff_exists_bound hp hp]
    let g : WeightedTreeHardy T hT o σ₂ hσ₂ ∞ := ⟨fun x ↦ ψ x / (σ₁ x : ℂ), hΦ⟩
    exact ⟨fun f ↦ (mulOp_upper_bound hσ₂ hp hΦ f).1, _,
      by simpa [g, norm_def] using norm_nonneg' g,
      fun f ↦ (mulOp_upper_bound hσ₂ hp hΦ f).2⟩

/-- Operator norm/quasi-norm formula $\|M_\psi\| = \|\psi / \sigma_1\|_{\sigma_2,\infty}$ for a
bounded multiplication operator $M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$
($0 < p \le \infty$). -/
theorem quasiOpNorm_mul (hp : 0 < p) {ψ : V → ℂ}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap ψ)) :
    quasiOpNorm h.clm = hardyNorm T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
  have hΦ : MemWeightedTreeHardy T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) :=
    (isBoundedHardyOp_mul_iff hp).mp h
  let g : WeightedTreeHardy T hT o σ₂ hσ₂ ∞ := ⟨fun x ↦ ψ x / (σ₁ x : ℂ), hΦ⟩
  have hg_nn : 0 ≤ hardyNorm T o σ₂ ∞ (fun x ↦ ψ x / (σ₁ x : ℂ)) := by
    simpa [g, norm_def] using norm_nonneg' g
  have : Nonempty V := ⟨o⟩
  refine quasiOpNorm_eq_of_bounds hp hp h.clm hg_nn ?_ ?_
  · intro f
    rw [norm_def, h.coe_clm_apply]
    exact (mulOp_upper_bound hσ₂ hp hΦ f).2
  · rw [hardyNorm_top]
    exact ciSup_le (mulOp_lower_le hp h)

/-- For $0 < p \le \infty$, the identity operator
$I : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is bounded if and only if
$\sup_{x \in V} \frac{\sigma_2(x)}{\sigma_1(x)} < \infty$. -/
theorem isBoundedHardyOp_id_iff (hp : 0 < p) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p LinearMap.id ↔
      BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x) := by
  rw [← mulMap_one, isBoundedHardyOp_mul_iff hp, memWeightedTreeHardy_top_iff]
  have hfun : (fun x : V ↦ σ₂ x * ‖(1 : V → ℂ) x / (σ₁ x : ℂ)‖) = fun x : V ↦ σ₂ x / σ₁ x := by
    ext x
    have hpos := hσ₁.pos x
    simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
  rw [hfun]

/-- For $0 < p \le \infty$, the inclusion $\mathbb{T}_{\sigma_1,p} \subseteq
\mathbb{T}_{\sigma_2,p}$ holds if and only if
$\sup_{x \in V} \frac{\sigma_2(x)}{\sigma_1(x)} < \infty$. -/
theorem weightedTreeHardy_subset_iff_bddAbove_div (hT : T.IsTree) (o : V) (hσ₁ : IsWeight σ₁)
    (hσ₂ : IsWeight σ₂) (hp : 0 < p) :
    (∀ f : V → ℂ, MemWeightedTreeHardy T o σ₁ p f → MemWeightedTreeHardy T o σ₂ p f) ↔
      BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x) := by
  classical
  constructor
  · intro hsub
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have h1 := hsub _ (mem_hardy (invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top))
      rw [memWeightedTreeHardy_top_iff] at h1
      have hfun : (fun x : V ↦ σ₂ x * ‖invWeightFun T hT o σ₁ hσ₁ ENNReal.zero_lt_top x‖) =
          fun x : V ↦ σ₂ x / σ₁ x := by
        ext x
        have hpos := hσ₁.pos x
        simp [Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
      rwa [hfun] at h1
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      let w : ∀ n : ℕ, (levelSphere T o n).Nonempty → V := fun n hne ↦
        (Finset.exists_max_image (levelSphere T o n) (fun y ↦ σ₂ y / σ₁ y) hne).choose
      have hw_mem : ∀ n hne, w n hne ∈ levelSphere T o n := fun n hne ↦
        (Finset.exists_max_image (levelSphere T o n) (fun y ↦ σ₂ y / σ₁ y) hne).choose_spec.1
      have hw_max : ∀ n hne, ∀ y ∈ levelSphere T o n,
          σ₂ y / σ₁ y ≤ σ₂ (w n hne) / σ₁ (w n hne) := fun n hne ↦
        (Finset.exists_max_image (levelSphere T o n) (fun y ↦ σ₂ y / σ₁ y) hne).choose_spec.2
      let f : V → ℂ := fun x ↦
        if hne : (levelSphere T o (T.dist o x)).Nonempty then
          if x = w (T.dist o x) hne then
            (((levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ₁ x : ℝ) : ℂ)
          else 0
        else 0
      have hf_on_sphere : ∀ (n : ℕ) (hne : (levelSphere T o n).Nonempty) (x : V),
          x ∈ levelSphere T o n →
            f x = if x = w n hne then
              (((levelCard T o n : ℝ) ^ (1 / p.toReal) / σ₁ x : ℝ) : ℂ) else 0 := by
        intro n hne x hx
        have hd : T.dist o x = n := (mem_levelSphere hT o n).mp hx
        subst hd
        simp [f, hne]
      have hf_mem₁ : MemWeightedTreeHardy T o σ₁ p f := by
        rw [memWeightedTreeHardy_iff_bddAbove T o σ₁ hp.ne' hp_top]
        refine ⟨1, ?_⟩
        rintro _ ⟨n, rfl⟩
        dsimp only
        by_cases hne : (levelSphere T o n).Nonempty
        · have hc_pos : 0 < (levelCard T o n : ℝ) := by
            rw [levelCard_def]
            exact_mod_cast Finset.card_pos.mpr hne
          have hpos := hσ₁.pos (w n hne)
          have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
          have hfw : f (w n hne) =
              (((levelCard T o n : ℝ) ^ (1 / p.toReal) / σ₁ (w n hne) : ℝ) : ℂ) := by
            simpa using hf_on_sphere n hne (w n hne) (hw_mem n hne)
          have hsum : (∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖f x‖ ^ p.toReal) =
              levelCard T o n := by
            rw [Finset.sum_eq_single (w n hne)]
            · rw [hfw, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hcr_nn hpos.le),
                ← Real.mul_rpow hpos.le (div_nonneg hcr_nn hpos.le), mul_div_cancel₀ _ hpos.ne',
                ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
            · intro x hx hxw
              simp [hf_on_sphere n hne x hx, hxw, Real.zero_rpow hpr.ne']
            · intro hnot
              exact absurd (hw_mem n hne) hnot
          rw [levelMean_def, hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [levelMean_def, hne, Finset.sum_empty, mul_zero,
            Real.zero_rpow (one_div_ne_zero hpr.ne')]
          exact zero_le_one
      obtain ⟨M, hM⟩ :=
        (memWeightedTreeHardy_iff_bddAbove T o σ₂ hp.ne' hp_top).mp (hsub f hf_mem₁)
      refine ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      let n := T.dist o y
      have hy_mem : y ∈ levelSphere T o n := (mem_levelSphere hT o n).mpr rfl
      have hne : (levelSphere T o n).Nonempty := ⟨y, hy_mem⟩
      have hc_pos : 0 < (levelCard T o n : ℝ) := by
        rw [levelCard_def]
        exact_mod_cast Finset.card_pos.mpr hne
      have hpos₁ := hσ₁.pos (w n hne)
      have hpos₂ := hσ₂.pos (w n hne)
      have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
      have hfw : f (w n hne) =
          (((levelCard T o n : ℝ) ^ (1 / p.toReal) / σ₁ (w n hne) : ℝ) : ℂ) := by
        simpa using hf_on_sphere n hne (w n hne) (hw_mem n hne)
      have hmean₂ : levelMean T o σ₂ p.toReal n f = σ₂ (w n hne) / σ₁ (w n hne) := by
        have hsum : (∑ x ∈ levelSphere T o n, σ₂ x ^ p.toReal * ‖f x‖ ^ p.toReal) =
            (σ₂ (w n hne) / σ₁ (w n hne)) ^ p.toReal * (levelCard T o n : ℝ) := by
          rw [Finset.sum_eq_single (w n hne)]
          · rw [hfw, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hcr_nn hpos₁.le),
              ← Real.mul_rpow hpos₂.le (div_nonneg hcr_nn hpos₁.le)]
            have hmul : σ₂ (w n hne) * ((levelCard T o n : ℝ) ^ (1 / p.toReal) / σ₁ (w n hne)) =
                (σ₂ (w n hne) / σ₁ (w n hne)) * (levelCard T o n : ℝ) ^ (1 / p.toReal) := by ring
            rw [hmul, Real.mul_rpow (div_nonneg hpos₂.le hpos₁.le) hcr_nn,
              ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
          · intro x hx hxw
            simp [hf_on_sphere n hne x hx, hxw, Real.zero_rpow hpr.ne']
          · intro hnot
            exact absurd (hw_mem n hne) hnot
        rw [levelMean_def, hsum, mul_left_comm, one_div_mul_cancel hc_pos.ne', mul_one,
          ← Real.rpow_mul (div_nonneg hpos₂.le hpos₁.le), mul_one_div_cancel hpr.ne',
          Real.rpow_one]
      calc
        σ₂ y / σ₁ y ≤ σ₂ (w n hne) / σ₁ (w n hne) := hw_max n hne y hy_mem
        _ = levelMean T o σ₂ p.toReal n f := hmean₂.symm
        _ ≤ M := hM ⟨n, rfl⟩
  · intro hB f hf
    have hId : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p LinearMap.id :=
      (isBoundedHardyOp_id_iff hp).mpr hB
    let F : WeightedTreeHardy T hT o σ₁ hσ₁ p := ⟨f, hf⟩
    have hmem := mem_hardy (hId.clm F)
    rwa [hId.coe_clm_apply F, LinearMap.id_apply, coe_mk] at hmem

end MultiplicationAndInclusion

end Papers.arxiv_2112_08323
