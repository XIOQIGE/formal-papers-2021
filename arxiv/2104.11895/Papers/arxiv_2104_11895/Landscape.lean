module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Papers.arxiv_2104_11895.Memorization
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Mathlib.Tactic

/-!
# Loss Landscape Geometry and Memorization at All Local Minima (`lemma::single-1`, `thm::single`)

Formalization of Lemma `lemma::single-1` (parts 1–4) and Theorem `thm::single` (parts 1–2) from
Section 3 and Appendix C (`text.tex:524-530, 1086-1284`) of `arXiv:2104.11895v1`.

## Main declarations

- `Papers.arxiv_2104_11895.localMin_balanced`: `lemma::single-1` part (1), proving
  $(a_j^*)^2 = \|w_j^*\|_2^2$ for every neuron $j$ at any local minimum $\theta^*$.
- `Papers.arxiv_2104_11895.localMin_deriv_a_eq_zero`: first-order stationarity
  $\partial_{a_j} L_n(\theta^*; \lambda) = 0$ at any local minimum $\theta^*$.
- `Papers.arxiv_2104_11895.localMin_subgradient_inclusion`: `lemma::single-1` part (2),
  characterizing the first-order directional optimality condition for $w_j^*$ via hyperplane
  separation.
- `Papers.arxiv_2104_11895.localMin_all_active_mem_lipschitz_union`: `lemma::single-1` part (3),
  showing that any $\lambda$ admitting a local minimum with all neurons active lies in a finite
  union of ranges of globally Lipschitz maps from $\mathbb{R}^n$ to $\mathbb{R}^m$.
- `Papers.arxiv_2104_11895.exists_null_set_localMin_inactive`: `lemma::single-1` part (4),
  constructing a Lebesgue-null Borel set $\mathcal{C} \subset \mathbb{R}^m$ outside which every
  local minimum has at least one inactive neuron $(a_j^*, w_j^*) = (0, 0)$ when $m \ge n + 1$.
- `Papers.arxiv_2104_11895.exists_null_set_localMin_block_inactive`: periodic-block refinement
  guaranteeing an inactive neuron in every periodic template block when $m \ge (n + 1)(d - r + 1)$.
- `Papers.arxiv_2104_11895.empiricalLoss_isCoercive`: `thm::single` part (1), proving coercivity
  of $L_n(\cdot; \lambda)$ when $\lambda_j > 0$ for all $j$.
- `Papers.arxiv_2104_11895.localMin_dual_bound` &
  `Papers.arxiv_2104_11895.localMin_memorization`: `thm::single` part (2), proving the dual
  correlation bound $\le \lambda_0$ and training error bound
  $R_n(\theta^*; f) \le (\lambda_0 + 2E)/(\ell'(0)\gamma n)$ for all local minima outside a
  Lebesgue-null set $\mathcal{C} \subset \mathbb{R}^m$ (generalizing $\lambda_0 \in (0, n)$ to
  $\lambda_0 > 0$).
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators NNReal
open MeasureTheory Metric Set Filter Topology Finset

namespace Papers.arxiv_2104_11895

/-! ### Single-Neuron Updates and Directional Calculus -/

private lemma continuous_update_a {d m : ℕ} (θ : NetParams d m) (j : Fin m)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ (⟨Function.update θ.a j (f t), θ.w⟩ : NetParams d m)) := by
  rw [NetParams.isInducing_toProd.continuous_iff]
  have ha : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update θ.a j (f t))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hf
        · simpa [hkj] using continuous_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
    (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).symm.continuous.comp
    (ha.prodMk (continuous_const (y := WithLp.toLp 2 θ.w)))

private lemma continuous_update_w {d m : ℕ} (θ : NetParams d m) (j : Fin m)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ (⟨θ.a, Function.update θ.w j (f t)⟩ : NetParams d m)) := by
  rw [NetParams.isInducing_toProd.continuous_iff]
  have hw : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update θ.w j (f t))) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hf
        · simpa [hkj] using continuous_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
    (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).symm.continuous.comp
    ((continuous_const (y := WithLp.toLp 2 θ.a)).prodMk hw)

private lemma continuous_update_aw {d m : ℕ} (θ : NetParams d m) (j : Fin m)
    {fa : ℝ → ℝ} (hfa : Continuous fa)
    {fw : ℝ → EuclideanSpace ℝ (Fin d)} (hfw : Continuous fw) :
    Continuous (fun t : ℝ ↦
      (⟨Function.update θ.a j (fa t), Function.update θ.w j (fw t)⟩ : NetParams d m)) := by
  rw [NetParams.isInducing_toProd.continuous_iff]
  have ha : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update θ.a j (fa t))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hfa
        · simpa [hkj] using continuous_const)
  have hw : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update θ.w j (fw t))) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hfw
        · simpa [hkj] using continuous_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
    (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).symm.continuous.comp
    (ha.prodMk hw)

private lemma sum_fin_sub_update {m : ℕ} (j : Fin m) (f g : Fin m → ℝ)
    (hrest : ∀ k ≠ j, f k = g k) :
    (∑ k : Fin m, f k) = (∑ k : Fin m, g k) + (f j - g j) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)]
  have herase : (∑ k ∈ Finset.univ.erase j, f k) = ∑ k ∈ Finset.univ.erase j, g k :=
    Finset.sum_congr rfl fun k hk ↦ hrest k (Finset.mem_erase.mp hk).1
  rw [herase]
  ring

private lemma reluNet_update_eq {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ θ' : NetParams d m)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin d))
    (ha : ∀ k ≠ j, θ'.a k = θ.a k) (hw : ∀ k ≠ j, θ'.w k = θ.w k) :
    reluNet φ θ' x = reluNet φ θ x +
      (θ'.a j * relu ⟪θ'.w j, maskProd x (φ j.1)⟫_ℝ -
        θ.a j * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ) := by
  rw [reluNet_def, reluNet_def]
  exact sum_fin_sub_update j _ _ fun k hk ↦ by rw [ha k hk, hw k hk]

private lemma reluNet_update_a {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m)
    (j : Fin m) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reluNet φ ⟨Function.update θ.a j c, θ.w⟩ x =
      reluNet φ θ x + (c - θ.a j) * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ := by
  rw [reluNet_update_eq φ θ ⟨Function.update θ.a j c, θ.w⟩ j x
    (fun k hk ↦ Function.update_of_ne hk _ _) (fun _ _ ↦ rfl)]
  dsimp only
  rw [Function.update_self]
  ring

private lemma reluNet_update_w {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m)
    (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    reluNet φ ⟨θ.a, Function.update θ.w j v⟩ x =
      reluNet φ θ x +
        θ.a j * (relu ⟪v, maskProd x (φ j.1)⟫_ℝ - relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ) := by
  rw [reluNet_update_eq φ θ ⟨θ.a, Function.update θ.w j v⟩ j x
    (fun _ _ ↦ rfl) (fun k hk ↦ Function.update_of_ne hk _ _)]
  dsimp only
  rw [Function.update_self]
  ring

private lemma reluNet_update_inactive {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m)
    (j : Fin m) (ha0 : θ.a j = 0) (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    reluNet φ ⟨Function.update θ.a j c, Function.update θ.w j v⟩ x =
      reluNet φ θ x + c * relu ⟪v, maskProd x (φ j.1)⟫_ℝ := by
  rw [reluNet_update_eq φ θ ⟨Function.update θ.a j c, Function.update θ.w j v⟩ j x
    (fun k hk ↦ Function.update_of_ne hk _ _) (fun k hk ↦ Function.update_of_ne hk _ _)]
  dsimp only
  rw [Function.update_self, Function.update_self, ha0, zero_mul, sub_zero]

private lemma regularizer_update_eq {d m : ℕ} (lam : Fin m → ℝ) (θ θ' : NetParams d m)
    (j : Fin m) (ha : ∀ k ≠ j, θ'.a k = θ.a k) (hw : ∀ k ≠ j, θ'.w k = θ.w k) :
    regularizer lam θ' = regularizer lam θ +
      (1 / 2 : ℝ) * lam j * ((θ'.a j ^ 2 + ‖θ'.w j‖ ^ 2) - (θ.a j ^ 2 + ‖θ.w j‖ ^ 2)) := by
  rw [regularizer_def, regularizer_def,
    sum_fin_sub_update j _ _ fun k hk ↦ by rw [ha k hk, hw k hk]]
  ring

private lemma regularizer_update_a {d m : ℕ} (lam : Fin m → ℝ) (θ : NetParams d m)
    (j : Fin m) (c : ℝ) :
    regularizer lam ⟨Function.update θ.a j c, θ.w⟩ =
      regularizer lam θ + (1 / 2 : ℝ) * lam j * (c ^ 2 - θ.a j ^ 2) := by
  rw [regularizer_update_eq lam θ ⟨Function.update θ.a j c, θ.w⟩ j
    (fun k hk ↦ Function.update_of_ne hk _ _) (fun _ _ ↦ rfl)]
  dsimp only
  rw [Function.update_self]
  ring

private lemma regularizer_update_w {d m : ℕ} (lam : Fin m → ℝ) (θ : NetParams d m)
    (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) :
    regularizer lam ⟨θ.a, Function.update θ.w j v⟩ =
      regularizer lam θ + (1 / 2 : ℝ) * lam j * (‖v‖ ^ 2 - ‖θ.w j‖ ^ 2) := by
  rw [regularizer_update_eq lam θ ⟨θ.a, Function.update θ.w j v⟩ j
    (fun _ _ ↦ rfl) (fun k hk ↦ Function.update_of_ne hk _ _)]
  dsimp only
  rw [Function.update_self]
  ring

private lemma regularizer_update_inactive {d m : ℕ} (lam : Fin m → ℝ) (θ : NetParams d m)
    (j : Fin m) (ha0 : θ.a j = 0) (hw0 : θ.w j = 0)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    regularizer lam ⟨Function.update θ.a j c, Function.update θ.w j v⟩ =
      regularizer lam θ + (1 / 2 : ℝ) * lam j * (c ^ 2 + ‖v‖ ^ 2) := by
  rw [regularizer_update_eq lam θ ⟨Function.update θ.a j c, Function.update θ.w j v⟩ j
    (fun k hk ↦ Function.update_of_ne hk _ _) (fun k hk ↦ Function.update_of_ne hk _ _)]
  dsimp only
  rw [Function.update_self, Function.update_self, ha0, hw0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, add_zero, sub_zero]

private lemma hasDerivAt_loss_quad_zero {n : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (hℓ : LossAssumptions ℓ a) (z0 dz : Fin n → ℝ) (R0 c1 c2 : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (∑ i : Fin n, ℓ (z0 i + t * dz i)) + (R0 + c1 * t + c2 * t ^ 2))
      ((∑ i : Fin n, deriv ℓ (z0 i) * dz i) + c1) 0 := by
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, ℓ (z0 i + t * dz i))
        (∑ i : Fin n, deriv ℓ (z0 i) * dz i) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ z0 i + t * dz i) (dz i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dz i)).const_add (z0 i)
    have hℓ_at : HasDerivAt ℓ (deriv ℓ (z0 i + 0 * dz i)) (z0 i + 0 * dz i) :=
      hℓ.differentiable.differentiableAt.hasDerivAt
    exact (hℓ_at.comp (0 : ℝ) hlin).congr_deriv (by simp)
  have hquad : HasDerivAt (fun t : ℝ ↦ R0 + c1 * t + c2 * t ^ 2) c1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ R0 + c1 * t) c1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c1).const_add R0
    have h2 : HasDerivAt (fun t : ℝ ↦ c2 * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2)
    convert h1.add h2 using 1
    rw [add_zero]
  convert hsum.add hquad using 1

/-! ### Lemma `lemma::single-1` Part (1): Balanced Parameters and Stationarity -/

/-- First-order stationarity with respect to output weight `a_j` at any local minimum `θstar`. -/
theorem localMin_deriv_a_eq_zero {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ} {φ : ℕ → Fin d → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : Fin m → ℝ}
    {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar) (j : Fin m) :
    (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) *
      (-(y i * relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ))) + lam j * θstar.a j = 0 := by
  let g : ℝ → NetParams d m := fun t ↦ ⟨Function.update θstar.a j (θstar.a j + t), θstar.w⟩
  have hg_cont : Continuous g :=
    continuous_update_a θstar j (continuous_const.add continuous_id)
  have hg0 : g 0 = θstar := by ext k <;> simp [g]
  have htend : Tendsto g (𝓝 (0 : ℝ)) (𝓝 θstar) := by
    simpa [hg0] using hg_cont.tendsto (0 : ℝ)
  have hloc : IsLocalMin (fun t : ℝ ↦ empiricalLoss ℓ φ x y lam (g t)) 0 := by
    have h := hmin.filter_mono htend
    rw [IsMinFilter, Filter.eventually_map] at h
    simpa [IsLocalMin, IsMinFilter, hg0] using h
  let z0 : Fin n → ℝ := fun i ↦ -(y i * reluNet φ θstar (x i))
  let dz : Fin n → ℝ := fun i ↦ -(y i * relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ)
  have heq :
      (fun t : ℝ ↦ empiricalLoss ℓ φ x y lam (g t)) =
        fun t : ℝ ↦ (∑ i : Fin n, ℓ (z0 i + t * dz i)) +
          (regularizer lam θstar + (lam j * θstar.a j) * t + ((1 / 2 : ℝ) * lam j) * t ^ 2) := by
    ext t
    rw [empiricalLoss_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [g, z0, dz]
      rw [reluNet_update_a]
      ring_nf
    · dsimp [g]
      rw [regularizer_update_a]
      ring
  have hd := hasDerivAt_loss_quad_zero hℓ z0 dz (regularizer lam θstar)
    (lam j * θstar.a j) ((1 / 2 : ℝ) * lam j)
  rw [← heq] at hd
  exact hloc.hasDerivAt_eq_zero hd

/-- **Lemma `lemma::single-1` part (1)** (`text.tex:1102`): at every local minimum `θstar` of
`empiricalLoss ℓ φ x y lam` with `lam j > 0`, every neuron is balanced:
`θstar.a j ^ 2 = ‖θstar.w j‖ ^ 2`. (Generalizes the paper statement by not requiring
`m ≥ n + 1`.) -/
theorem localMin_balanced {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ} {φ : ℕ → Fin d → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : Fin m → ℝ}
    {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a) (hlam : ∀ j : Fin m, 0 < lam j)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar) (j : Fin m) :
    θstar.a j ^ 2 = ‖θstar.w j‖ ^ 2 := by
  have ha_stat := localMin_deriv_a_eq_zero hℓ hmin j
  have ha_sq :
      (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) *
        (-(y i * (θstar.a j * relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ)))) +
        lam j * θstar.a j ^ 2 = 0 := by
    have hmul := congrArg (· * θstar.a j) ha_stat
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    convert hmul using 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · ring
  let g : ℝ → NetParams d m := fun t ↦ ⟨θstar.a, Function.update θstar.w j ((1 + t) • θstar.w j)⟩
  have hg_cont : Continuous g :=
    continuous_update_w θstar j ((continuous_const.add continuous_id).smul continuous_const)
  have hg0 : g 0 = θstar := by ext k <;> simp [g]
  have htend : Tendsto g (𝓝 (0 : ℝ)) (𝓝 θstar) := by
    simpa [hg0] using hg_cont.tendsto (0 : ℝ)
  have hloc : IsLocalMin (fun t : ℝ ↦ empiricalLoss ℓ φ x y lam (g t)) 0 := by
    have h := hmin.filter_mono htend
    rw [IsMinFilter, Filter.eventually_map] at h
    simpa [IsLocalMin, IsMinFilter, hg0] using h
  let z0 : Fin n → ℝ := fun i ↦ -(y i * reluNet φ θstar (x i))
  let dz : Fin n → ℝ :=
    fun i ↦ -(y i * (θstar.a j * relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ))
  have hd_quad := hasDerivAt_loss_quad_zero hℓ z0 dz (regularizer lam θstar)
    (lam j * ‖θstar.w j‖ ^ 2) ((1 / 2 : ℝ) * lam j * ‖θstar.w j‖ ^ 2)
  have hev :
      (fun t : ℝ ↦ (∑ i : Fin n, ℓ (z0 i + t * dz i)) +
          (regularizer lam θstar + (lam j * ‖θstar.w j‖ ^ 2) * t +
            ((1 / 2 : ℝ) * lam j * ‖θstar.w j‖ ^ 2) * t ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ empiricalLoss ℓ φ x y lam (g t)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    rw [empiricalLoss_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [g, z0, dz]
      rw [reluNet_update_w, real_inner_smul_left, relu_mul_nonneg hpos.le]
      ring_nf
    · dsimp [g]
      rw [regularizer_update_w, norm_smul, Real.norm_of_nonneg hpos.le]
      ring
  have hd_g := hd_quad.congr_of_eventuallyEq hev.symm
  have hw_sq := hloc.hasDerivAt_eq_zero hd_g
  have hlam_eq : lam j * θstar.a j ^ 2 = lam j * ‖θstar.w j‖ ^ 2 := by
    dsimp [dz] at hw_sq
    linarith
  exact mul_left_cancel₀ (hlam j).ne' hlam_eq

/-! ### Lemma `lemma::single-1` Part (2): Directional Subgradient Inclusion -/

private lemma localMin_directional_ineq {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ} {φ : ℕ → Fin d → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : Fin m → ℝ}
    {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar) (j : Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪lam j • θstar.w j -
        ∑ i : Fin n,
          (if 0 < ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ then
            deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i * θstar.a j
          else 0) • maskProd (x i) (φ j.1), u⟫_ℝ -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ = 0),
        (deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i * θstar.a j) *
          relu ⟪u, maskProd (x i) (φ j.1)⟫_ℝ := by
  let g : ℝ → NetParams d m := fun t ↦ ⟨θstar.a, Function.update θstar.w j (θstar.w j + t • u)⟩
  have hg_cont : Continuous g :=
    continuous_update_w θstar j (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = θstar := by ext k <;> simp [g]
  have htend : Tendsto g (𝓝 (0 : ℝ)) (𝓝 θstar) := by
    simpa [hg0] using hg_cont.tendsto (0 : ℝ)
  have hloc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      empiricalLoss ℓ φ x y lam θstar ≤ empiricalLoss ℓ φ x y lam (g t) := by
    have h := hmin.filter_mono htend
    rw [IsMinFilter, Filter.eventually_map] at h
    exact h
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let α : Fin n → ℝ := fun i ↦ ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ
  let β : Fin n → ℝ := fun i ↦ ⟪u, maskProd (x i) (φ j.1)⟫_ℝ
  let γ : Fin n → ℝ := fun i ↦ if 0 < α i then β i else if α i = 0 then relu (β i) else 0
  let B : ℝ := 1 + ∑ i : Fin n, |β i|
  have hB_pos : 0 < B := by positivity
  let S_nz : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i ≠ 0
  have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ t : ℝ, 0 < t → t < δ₂ →
      ∀ i : Fin n, relu (α i + t * β i) - relu (α i) = t * γ i := by
    by_cases hne : S_nz.Nonempty
    · let m₀ : ℝ := S_nz.inf' hne (fun i ↦ |α i|)
      have hm₀_pos : 0 < m₀ := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact abs_pos.mpr (Finset.mem_filter.mp hi).2
      refine ⟨m₀ / B, div_pos hm₀_pos hB_pos, fun t ht_pos ht_lt i ↦ ?_⟩
      have htβ : t * |β i| < m₀ := by
        have hβ_le : |β i| ≤ B := by
          have hle : |β i| ≤ ∑ k : Fin n, |β k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (β k)) (Finset.mem_univ i)
          linarith
        calc t * |β i| ≤ t * B := mul_le_mul_of_nonneg_left hβ_le ht_pos.le
          _ < (m₀ / B) * B := mul_lt_mul_of_pos_right ht_lt hB_pos
          _ = m₀ := div_mul_cancel₀ m₀ hB_pos.ne'
      rcases lt_trichotomy (α i) 0 with hneg | hzero | hpos
      · have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg.ne⟩
        have hm₀_le : m₀ ≤ -α i := by
          simpa [abs_of_neg hneg] using Finset.inf'_le (f := fun k ↦ |α k|) hi_mem
        have hsum_neg : α i + t * β i < 0 := by
          have h1 : t * β i ≤ t * |β i| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
          linarith
        simp [γ, hneg.not_gt, hneg.ne, relu_eq_zero_of_nonpos hneg.le,
          relu_eq_zero_of_nonpos hsum_neg.le]
      · simp [γ, hzero, relu_mul_nonneg ht_pos.le]
      · have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos.ne'⟩
        have hm₀_le : m₀ ≤ α i := by
          simpa [abs_of_pos hpos] using Finset.inf'_le (f := fun k ↦ |α k|) hi_mem
        have hsum_pos : 0 < α i + t * β i := by
          have h1 : -(t * |β i|) ≤ t * β i := by
            have := neg_abs_le (β i)
            nlinarith
          linarith
        simp [γ, hpos, relu_eq_self_of_nonneg hpos.le, relu_eq_self_of_nonneg hsum_pos.le]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun t ht_pos _ i ↦ ?_⟩
      have hα0 : α i = 0 := by
        by_contra hne_i
        have : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
        rw [hne] at this
        exact Finset.notMem_empty i this
      simp [γ, hα0, relu_mul_nonneg ht_pos.le]
  obtain ⟨δ₂, hδ₂, hrelu_lin⟩ := hδ₂_ex
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let z0 : Fin n → ℝ := fun i ↦ -(y i * reluNet φ θstar (x i))
  let dz : Fin n → ℝ := fun i ↦ -(y i * (θstar.a j * γ i))
  let F : ℝ → ℝ := fun t ↦ (∑ i : Fin n, ℓ (z0 i + t * dz i)) +
    (regularizer lam θstar + (lam j * ⟪θstar.w j, u⟫_ℝ) * t +
      ((1 / 2 : ℝ) * lam j * ‖u‖ ^ 2) * t ^ 2)
  have hF0 : F 0 = empiricalLoss ℓ φ x y lam θstar := by
    simp [F, z0, empiricalLoss_def]
  have hF_ge : ∀ t ∈ Set.Ioo (0 : ℝ) δ, F 0 ≤ F t := by
    intro t ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht2 : t < δ₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hdist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht1
    have hle := hball hdist
    have hFeq : F t = empiricalLoss ℓ φ x y lam (g t) := by
      dsimp [F]
      rw [empiricalLoss_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [g, z0, dz]
        rw [reluNet_update_w, inner_add_left, real_inner_smul_left]
        have hr := hrelu_lin t ht.1 ht2 i
        dsimp [α, β] at hr
        congr 1
        rw [hr]
        ring
      · dsimp [g]
        rw [regularizer_update_w, norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_of_nonneg ht.1.le]
        ring
    rw [hF0, hFeq]
    exact hle
  have hd := hasDerivAt_loss_quad_zero hℓ z0 dz (regularizer lam θstar)
    (lam j * ⟪θstar.w j, u⟫_ℝ) ((1 / 2 : ℝ) * lam j * ‖u‖ ^ 2)
  have hslope : Tendsto (slope F 0) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ i : Fin n, deriv ℓ (z0 i) * dz i) + lam j * ⟪θstar.w j, u⟫_ℝ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hd_nonneg : 0 ≤ (∑ i : Fin n, deriv ℓ (z0 i) * dz i) + lam j * ⟪θstar.w j, u⟫_ℝ := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hF_ge t ht)) ht.1.le
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (z0 i)
  have hinner_lhs :
      ⟪lam j • θstar.w j -
        ∑ i : Fin n,
          (if 0 < α i then ell' i * y i * θstar.a j else 0) • maskProd (x i) (φ j.1), u⟫_ℝ =
        lam j * ⟪θstar.w j, u⟫_ℝ -
          ∑ i : Fin n, (if 0 < α i then ell' i * y i * θstar.a j * β i else 0) := by
    rw [inner_sub_left, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm u (maskProd (x i) (φ j.1))]
    dsimp [β]
    split_ifs <;> ring
  have hfilter_rhs :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i = 0),
          (ell' i * y i * θstar.a j) * relu (β i)) =
        ∑ i : Fin n, (if α i = 0 then ell' i * y i * θstar.a j * relu (β i) else 0) := by
    rw [Finset.sum_filter]
  have hcombine :
      (∑ i : Fin n, (if 0 < α i then ell' i * y i * θstar.a j * β i else 0)) +
        (∑ i : Fin n, (if α i = 0 then ell' i * y i * θstar.a j * relu (β i) else 0)) =
        -(∑ i : Fin n, deriv ℓ (z0 i) * dz i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ell', dz, γ]
    by_cases hpos : 0 < α i
    · have hne : α i ≠ 0 := hpos.ne'
      simp [hpos, hne]; ring
    · by_cases hzero : α i = 0
      · simp [hzero]; ring
      · simp [hpos, hzero]
  change 0 ≤ ⟪lam j • θstar.w j -
      ∑ i : Fin n, (if 0 < α i then ell' i * y i * θstar.a j else 0) •
        maskProd (x i) (φ j.1), u⟫_ℝ -
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i = 0),
      (ell' i * y i * θstar.a j) * relu (β i)
  rw [hinner_lhs, hfilter_rhs]
  linarith

/-- **Lemma `lemma::single-1` part (2)** (`text.tex:1103-1105`): first-order directional
subgradient inclusion for `w_j*` at any local minimum `θstar`. (Generalizes the paper statement
by not requiring `m ≥ n + 1` or `lam j > 0`.) -/
theorem localMin_subgradient_inclusion {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ} {φ : ℕ → Fin d → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : Fin m → ℝ}
    {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar) (j : Fin m) :
    ∃ μ : Fin n → ℝ, (∀ i : Fin n, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      lam j • θstar.w j -
        ∑ i : Fin n,
          (if 0 < ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ then
            deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i * θstar.a j
          else 0) • maskProd (x i) (φ j.1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ = 0),
        (μ i * deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i * θstar.a j) •
          maskProd (x i) (φ j.1) := by
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ θstar (x i)))
  let I_j : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ = 0)
  let z_j : Fin n → ℝ := fun i ↦ ell' i * y i * θstar.a j
  let p_j : EuclideanSpace ℝ (Fin d) :=
    lam j • θstar.w j -
      ∑ i : Fin n,
        (if 0 < ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ then z_j i else 0) •
          maskProd (x i) (φ j.1)
  let D_j : Set (EuclideanSpace ℝ (Fin d)) :=
    {r | ∃ μ : Fin n → ℝ, (∀ i : Fin n, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      r = ∑ i ∈ I_j, (μ i * z_j i) • maskProd (x i) (φ j.1)}
  suffices hp_mem : p_j ∈ D_j by
    rcases hp_mem with ⟨μ, hμ, heq⟩
    refine ⟨μ, hμ, ?_⟩
    simpa [p_j, z_j, ell', I_j, mul_assoc] using heq
  have hD_conv : Convex ℝ D_j := by
    rintro r₁ ⟨μ₁, hμ₁, rfl⟩ r₂ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * μ₁ i + b * μ₂ i, fun i ↦ convex_Icc (0 : ℝ) 1 (hμ₁ i) (hμ₂ i) ha hb hab, ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have hD_compact : IsCompact D_j := by
    let K : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
    let Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun μ ↦ ∑ i ∈ I_j, (μ i * z_j i) • maskProd (x i) (φ j.1)
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hΦ : Continuous Φ := by
      have hcont : ∀ s : Finset (Fin n),
          Continuous fun μ : Fin n → ℝ ↦
            ∑ i ∈ s, (μ i * z_j i) • maskProd (x i) (φ j.1) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s has ih =>
          simp_rw [Finset.sum_insert has]
          exact (((continuous_apply a).mul continuous_const).smul continuous_const).add ih
      exact hcont I_j
    have himg : Φ '' K = D_j := by
      ext r
      simp only [Set.mem_image, K, Set.mem_pi, Set.mem_univ, forall_true_left, D_j,
        Set.mem_ofPred_eq, Φ]
      exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, h.symm⟩, fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, h.symm⟩⟩
    rw [← himg]
    exact hK.image hΦ
  by_contra hp_not
  obtain ⟨f, u_val, hfp, hfr⟩ :=
    geometric_hahn_banach_point_closed hD_conv hD_compact.isClosed hp_not
  let u₀ : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  let μ₀ : Fin n → ℝ := fun i ↦ if 0 ≤ ⟪u₀, maskProd (x i) (φ j.1)⟫_ℝ then 1 else 0
  let r₀ : EuclideanSpace ℝ (Fin d) := ∑ i ∈ I_j, (μ₀ i * z_j i) • maskProd (x i) (φ j.1)
  have hr₀_mem : r₀ ∈ D_j := ⟨μ₀, fun i ↦ by dsimp [μ₀]; split_ifs <;> norm_num, rfl⟩
  have hlt_f : f p_j < f r₀ := hfp.trans (hfr r₀ hr₀_mem)
  rw [← InnerProductSpace.toDual_symm_apply, ← InnerProductSpace.toDual_symm_apply] at hlt_f
  have hlt_inner : ⟪p_j, u₀⟫_ℝ < ⟪r₀, u₀⟫_ℝ := by
    change ⟪u₀, p_j⟫_ℝ < ⟪u₀, r₀⟫_ℝ at hlt_f
    linarith [hlt_f, real_inner_comm u₀ p_j, real_inner_comm u₀ r₀]
  have hr₀_inner :
      ⟪r₀, u₀⟫_ℝ = ∑ i ∈ I_j, z_j i * relu ⟪u₀, maskProd (x i) (φ j.1)⟫_ℝ := by
    dsimp [r₀]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : ⟪maskProd (x i) (φ j.1), u₀⟫_ℝ = ⟪u₀, maskProd (x i) (φ j.1)⟫_ℝ :=
      real_inner_comm _ _
    rw [real_inner_smul_left, hc]
    dsimp [μ₀]
    rw [relu_def]
    split_ifs with h0
    · rw [max_eq_left h0]; ring
    · rw [max_eq_right (not_le.mp h0).le]; ring
  have hineq := localMin_directional_ineq hℓ hmin j u₀
  have hcontra : 0 ≤ ⟪p_j, u₀⟫_ℝ - ⟪r₀, u₀⟫_ℝ := by
    rw [hr₀_inner]
    simpa [p_j, I_j, z_j, ell'] using hineq
  linarith

/-! ### Lemma `lemma::single-1` Part (3): Finite Lipschitz Family Representation -/

private abbrev ActiveCfg (n k : ℕ) : Type :=
  (Fin k → Fin n → Bool) × (Fin k → Finset (Fin n))

private def activeSpan {d n m k : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (idx : Fin k → Fin m)
    (cfg : ActiveCfg n k) (r : Fin k) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ ((fun i : Fin n ↦ maskProd (x i) (φ (idx r).1)) '' (cfg.2 r : Set (Fin n)))

private def lambdaMapCoord {d n m k : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (idx : Fin k → Fin m)
    (cfg : ActiveCfg n k) (r : Fin k) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖∑ i : Fin n,
      (z i * y i * (if cfg.1 r i then (1 : ℝ) else 0)) •
        (activeSpan φ x idx cfg r)ᗮ.starProjection (maskProd (x i) (φ (idx r).1))‖

private def lambdaMap {d n m k : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (idx : Fin k → Fin m)
    (cfg : ActiveCfg n k) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun r : Fin k ↦ lambdaMapCoord φ x y idx cfg r z)

private lemma lambdaMap_lipschitz {d n m k : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (idx : Fin k → Fin m)
    (cfg : ActiveCfg n k) :
    ∃ K : ℝ≥0, LipschitzWith K (lambdaMap φ x y idx cfg) := by
  let C : Fin k → ℝ := fun r ↦ ∑ i : Fin n, |y i| * ‖maskProd (x i) (φ (idx r).1)‖
  have hcoord : ∀ r : Fin k, ∀ z z' : EuclideanSpace ℝ (Fin n),
      |lambdaMapCoord φ x y idx cfg r z - lambdaMapCoord φ x y idx cfg r z'| ≤
        C r * ‖z - z'‖ := by
    intro r z z'
    let P := (activeSpan φ x idx cfg r)ᗮ.starProjection
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
      fun w ↦ ∑ i : Fin n,
        (w i * y i * (if cfg.1 r i then (1 : ℝ) else 0)) • P (maskProd (x i) (φ (idx r).1))
    have hdiff : T z - T z' = T (z - z') := by
      dsimp [T]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      change (z i * y i * _) - (z' i * y i * _) = ((z i - z' i) * y i * _)
      ring
    calc |lambdaMapCoord φ x y idx cfg r z - lambdaMapCoord φ x y idx cfg r z'|
        = |‖T z‖ - ‖T z'‖| := rfl
      _ ≤ ‖T z - T z'‖ := abs_norm_sub_norm_le _ _
      _ = ‖T (z - z')‖ := by rw [hdiff]
      _ ≤ ∑ i : Fin n,
            ‖((z - z') i * y i * (if cfg.1 r i then (1 : ℝ) else 0)) •
              P (maskProd (x i) (φ (idx r).1))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖z - z'‖ * (|y i| * ‖maskProd (x i) (φ (idx r).1)‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
          have hwi : |(z - z') i| ≤ ‖z - z'‖ := PiLp.norm_apply_le (z - z') i
          have hci : |if cfg.1 r i then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
          have hPi : ‖P (maskProd (x i) (φ (idx r).1))‖ ≤ ‖maskProd (x i) (φ (idx r).1)‖ := by
            calc ‖P (maskProd (x i) (φ (idx r).1))‖
                ≤ ‖P‖ * ‖maskProd (x i) (φ (idx r).1)‖ := P.le_opNorm _
              _ ≤ 1 * ‖maskProd (x i) (φ (idx r).1)‖ :=
                  mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le _) (norm_nonneg _)
              _ = ‖maskProd (x i) (φ (idx r).1)‖ := one_mul _
          calc |(z - z') i| * |y i| * |if cfg.1 r i then (1 : ℝ) else 0| *
                ‖P (maskProd (x i) (φ (idx r).1))‖
              ≤ ‖z - z'‖ * |y i| * 1 * ‖maskProd (x i) (φ (idx r).1)‖ := by
                gcongr
            _ = ‖z - z'‖ * (|y i| * ‖maskProd (x i) (φ (idx r).1)‖) := by ring
      _ = C r * ‖z - z'‖ := by
          rw [← Finset.mul_sum, mul_comm]
  let K_real : ℝ := Real.sqrt (∑ r : Fin k, C r ^ 2)
  refine ⟨⟨K_real, Real.sqrt_nonneg _⟩, LipschitzWith.of_dist_le_mul fun z z' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖lambdaMap φ x y idx cfg z - lambdaMap φ x y idx cfg z'‖ ^ 2 ≤
      (K_real * ‖z - z'‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin k, ‖(lambdaMap φ x y idx cfg z - lambdaMap φ x y idx cfg z') r‖ ^ 2
        = ∑ r : Fin k,
            |lambdaMapCoord φ x y idx cfg r z - lambdaMapCoord φ x y idx cfg r z'| ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Real.norm_eq_abs]
          rfl
      _ ≤ ∑ r : Fin k, (C r * ‖z - z'‖) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord r z z') 2
      _ = (∑ r : Fin k, C r ^ 2) * ‖z - z'‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ = (K_real * ‖z - z'‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    at h1

private lemma localMin_active_subset_mem_range {d n m k : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : Fin m → ℝ} {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a) (hlam : ∀ j : Fin m, 0 < lam j)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar)
    (idx : Fin k → Fin m) (hactive : ∀ r : Fin k, θstar.a (idx r) ≠ 0) :
    ∃ cfg : ActiveCfg n k,
      WithLp.toLp 2 (fun r : Fin k ↦ lam (idx r)) ∈ Set.range (lambdaMap φ x y idx cfg) := by
  let cfg : ActiveCfg n k :=
    (fun r i ↦ decide (0 < ⟪θstar.w (idx r), maskProd (x i) (φ (idx r).1)⟫_ℝ),
     fun r ↦ Finset.univ.filter (fun i ↦ ⟪θstar.w (idx r), maskProd (x i) (φ (idx r).1)⟫_ℝ = 0))
  let z_star : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ deriv ℓ (-(y i * reluNet φ θstar (x i))))
  refine ⟨cfg, z_star, ?_⟩
  ext r
  let j := idx r
  have haj_ne : θstar.a j ≠ 0 := hactive r
  have hbal := localMin_balanced hℓ hlam hmin j
  have hw_norm_eq : ‖θstar.w j‖ = |θstar.a j| := by
    have hsq : ‖θstar.w j‖ ^ 2 = |θstar.a j| ^ 2 := by rw [← hbal, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have habs_pos : 0 < |θstar.a j| := abs_pos.mpr haj_ne
  have hw_pos : 0 < ‖θstar.w j‖ := hw_norm_eq.symm ▸ habs_pos
  obtain ⟨μ, _, hsub⟩ := localMin_subgradient_inclusion hℓ hmin j
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ θstar (x i)))
  let S_r := activeSpan φ x idx cfg r
  let v_j : EuclideanSpace ℝ (Fin d) := (lam j / ‖θstar.w j‖) • θstar.w j
  let w_vec : EuclideanSpace ℝ (Fin d) :=
    sgn (θstar.a j) • ∑ i : Fin n,
      (ell' i * y i * (if cfg.1 r i then (1 : ℝ) else 0)) • maskProd (x i) (φ j.1)
  let r_vec : EuclideanSpace ℝ (Fin d) :=
    ∑ i ∈ cfg.2 r, (μ i * ell' i * y i * sgn (θstar.a j)) • maskProd (x i) (φ j.1)
  have hsgn_div : θstar.a j * |θstar.a j|⁻¹ = sgn (θstar.a j) := by
    have h := sgn_mul_abs (θstar.a j)
    calc θstar.a j * |θstar.a j|⁻¹
        = (sgn (θstar.a j) * |θstar.a j|) * |θstar.a j|⁻¹ := by rw [h]
      _ = sgn (θstar.a j) := mul_inv_cancel_right₀ habs_pos.ne' _
  have hscaled : v_j - w_vec = r_vec := by
    have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ |θstar.a j|⁻¹ • v) hsub
    rw [smul_sub, smul_smul, Finset.smul_sum, Finset.smul_sum] at hmul
    have hv_eq : (|θstar.a j|⁻¹ * lam j) • θstar.w j = v_j := by
      dsimp [v_j]
      rw [hw_norm_eq, div_eq_inv_mul]
    have hw_eq :
        (∑ i : Fin n, |θstar.a j|⁻¹ •
          ((if 0 < ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ then
              ell' i * y i * θstar.a j else 0) • maskProd (x i) (φ j.1))) = w_vec := by
      dsimp [w_vec]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      dsimp [cfg]
      by_cases hpos : 0 < ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ
      · have hpos' : 0 < ⟪θstar.w (idx r), maskProd (x i) (φ (idx r).1)⟫_ℝ := hpos
        simp only [hpos, hpos', ↓reduceIte, decide_eq_true_eq]
        calc |θstar.a j|⁻¹ * (ell' i * y i * θstar.a j)
            = ell' i * y i * (θstar.a j * |θstar.a j|⁻¹) := by ring
          _ = sgn (θstar.a j) * (ell' i * y i * 1) := by rw [hsgn_div]; ring
      · have hpos' : ¬(0 < ⟪θstar.w (idx r), maskProd (x i) (φ (idx r).1)⟫_ℝ) := hpos
        simp [hpos, hpos']
    have hr_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ = 0),
          |θstar.a j|⁻¹ • ((μ i * ell' i * y i * θstar.a j) • maskProd (x i) (φ j.1))) =
        r_vec := by
      dsimp [r_vec, cfg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      calc |θstar.a j|⁻¹ * (μ i * ell' i * y i * θstar.a j)
          = μ i * ell' i * y i * (θstar.a j * |θstar.a j|⁻¹) := by ring
        _ = μ i * ell' i * y i * sgn (θstar.a j) := by rw [hsgn_div]
    rw [hv_eq, hw_eq, hr_eq] at hmul
    exact hmul
  have hr_mem : -r_vec ∈ S_r := by
    refine S_r.neg_mem (Submodule.sum_mem S_r fun i hi ↦ ?_)
    refine S_r.smul_mem _ (Submodule.subset_span ?_)
    exact ⟨i, hi, rfl⟩
  have hv_orth : v_j ∈ S_rᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hw_orth : θstar.w j ∈ S_rᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      dsimp [S_r, activeSpan] at hv
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
      rintro _ ⟨i, hi, rfl⟩
      rw [real_inner_comm]
      exact (Finset.mem_filter.mp hi).2
    dsimp [v_j]
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hu hw_orth, mul_zero]
  have hw_decomp : w_vec = v_j + -r_vec := by
    rw [← hscaled]
    abel
  have hproj_S : S_r.starProjection w_vec = -r_vec := by
    have hv0 : S_r.starProjection v_j = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff S_r).mpr hv_orth
    rw [hw_decomp, map_add, Submodule.starProjection_eq_self_iff.mpr hr_mem, hv0, zero_add]
  have hproj_orth : S_rᗮ.starProjection w_vec = v_j := by
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      hproj_S, hw_decomp]
    abel
  have hnorm_v : ‖v_j‖ = lam j := by
    dsimp [v_j]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hlam j).le hw_pos.le),
      div_mul_cancel₀ _ hw_pos.ne']
  have hsgn_abs : |sgn (θstar.a j)| = 1 := by
    have hsq : |sgn (θstar.a j)| ^ 2 = 1 ^ 2 := by
      rw [sq_abs, sgn_sq_eq_one haj_ne, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  have hnorm_proj : ‖S_rᗮ.starProjection w_vec‖ = lambdaMapCoord φ x y idx cfg r z_star := by
    dsimp [w_vec, lambdaMapCoord, S_r, j, ell', z_star]
    rw [map_smul, map_sum, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
    refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul]
  change lambdaMapCoord φ x y idx cfg r z_star = lam j
  rw [← hnorm_proj, hproj_orth, hnorm_v]

/-- **Lemma `lemma::single-1` part (3)** (`text.tex:1106-1108`): there exists a finite family
`𝒢` of globally Lipschitz maps `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` (depending
only on `φ, x, y`) such that for every `lam > 0` and every local minimum `θstar` with all
neurons active (`∀ j, θstar.a j ≠ 0`), `WithLp.toLp 2 lam ∈ ⋃ Λ ∈ 𝒢, Set.range Λ`. -/
theorem localMin_all_active_mem_lipschitz_union {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hℓ : LossAssumptions ℓ a) :
    ∃ 𝒢 : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      𝒢.Finite ∧
      (∀ Λ ∈ 𝒢, ∃ K : ℝ≥0, LipschitzWith K Λ) ∧
      ∀ (lam : Fin m → ℝ), (∀ j : Fin m, 0 < lam j) →
        ∀ (θstar : NetParams d m), IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          (∀ j : Fin m, θstar.a j ≠ 0) →
          WithLp.toLp 2 lam ∈ ⋃ Λ ∈ 𝒢, Set.range Λ := by
  let idx : Fin m → Fin m := id
  refine ⟨Set.range (lambdaMap φ x y idx), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨cfg, rfl⟩
    exact lambdaMap_lipschitz φ x y idx cfg
  · intro lam hlam θstar hmin hactive
    obtain ⟨cfg, hmem⟩ := localMin_active_subset_mem_range hℓ hlam hmin idx hactive
    exact Set.mem_biUnion ⟨cfg, rfl⟩ hmem

/-! ### Lemma `lemma::single-1` Part (4): Lebesgue-Null Exception Set -/

private lemma measurableSet_range_continuous {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hf : Continuous f) :
    MeasurableSet (Set.range f) := by
  have hunion : Set.range f = ⋃ R : ℕ, f '' Metric.closedBall 0 (R : ℝ) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    exact ⟨R, x, hR, hx⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun R ↦ ?_
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (R : ℝ)).image hf).isClosed.measurableSet

private lemma volume_hyperplane_last_eq_zero (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      {v : EuclideanSpace ℝ (Fin (n + 1)) | v (Fin.last n) = 0} = 0 := by
  let S_pi : Set (Fin (n + 1) → ℝ) :=
    Set.univ.pi (fun i : Fin (n + 1) ↦ if i = Fin.last n then ({0} : Set ℝ) else Set.univ)
  have hpre :
      {v : EuclideanSpace ℝ (Fin (n + 1)) | v (Fin.last n) = 0} =
        (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹' S_pi := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_pi, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with hi
      · subst hi; exact Set.mem_singleton_iff.mpr h
      · exact Set.mem_univ _
    · have hlast := h (Fin.last n)
      simpa using hlast
  have hpi_zero : (volume : Measure (Fin (n + 1) → ℝ)) S_pi = 0 := by
    dsimp [S_pi]
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) ?_
    simp
  rw [hpre]
  exact (PiLp.volume_preserving_ofLp (Fin (n + 1))).preimage_null hpi_zero

private lemma volume_range_lambdaMap_eq_zero {d n m k : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (idx : Fin k → Fin m)
    (hk : n + 1 ≤ k) (cfg : ActiveCfg n k) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))) (Set.range (lambdaMap φ x y idx cfg)) = 0 := by
  obtain ⟨K, hLip⟩ := lambdaMap_lipschitz φ x y idx cfg
  let projN : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 (fun i : Fin n ↦ v i.castSucc)
  have hproj_lip : LipschitzWith 1 projN := by
    refine LipschitzWith.of_dist_le_mul fun v v' ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖projN v - projN v'‖ ^ 2 ≤ ‖v - v'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hcast :
          (∑ i : Fin n, ‖(projN v - projN v') i‖ ^ 2) =
            ∑ i : Fin n, ‖(v - v') i.castSucc‖ ^ 2 := rfl
      rw [hcast]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  let f_ext : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun v ↦ lambdaMap φ x y idx cfg (projN v)
  have hf_lip : LipschitzWith K f_ext := mul_one K ▸ hLip.comp hproj_lip
  let S₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {v : EuclideanSpace ℝ (Fin (n + 1)) | v (Fin.last n) = 0}
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact hk
  have himg_zero : (volume : Measure (EuclideanSpace ℝ (Fin k))) (f_ext '' S₀) = 0 :=
    hf_lip.lipschitzOnWith.addHaar_image_eq_zero volume volume hdim
      (volume_hyperplane_last_eq_zero n)
  have hrange_eq : Set.range (lambdaMap φ x y idx cfg) = f_ext '' S₀ := by
    ext w
    simp only [Set.mem_range, Set.mem_image, S₀, Set.mem_ofPred_eq, f_ext]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨v, _, hv⟩ ↦ ⟨projN v, hv⟩⟩
    let v : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) z.ofLp (0 : ℝ))
    have hv_last : v (Fin.last n) = 0 := by
      change Fin.snoc (α := fun _ ↦ ℝ) z.ofLp (0 : ℝ) (Fin.last n) = 0
      simp
    have hproj_v : projN v = z := by
      ext i
      change Fin.snoc (α := fun _ ↦ ℝ) z.ofLp (0 : ℝ) i.castSucc = z.ofLp i
      simp
    exact ⟨v, hv_last, by rw [hproj_v, hz]⟩
  rw [hrange_eq]
  exact himg_zero

private lemma volume_preimage_idx_eq_zero {m k : ℕ} (idx : Fin k ↪ Fin m)
    {N : Set (EuclideanSpace ℝ (Fin k))}
    (hN : (volume : Measure (EuclideanSpace ℝ (Fin k))) N = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin m)))
      {lam : EuclideanSpace ℝ (Fin m) | WithLp.toLp 2 (fun r : Fin k ↦ lam (idx r)) ∈ N} = 0 := by
  classical
  let J : Finset (Fin m) := Finset.univ.map idx
  let e : Fin k ⊕ ↥(J : Set (Fin m))ᶜ ≃ Fin m :=
    { toFun := Sum.elim (fun r : Fin k ↦ idx r) (fun y : ↥(J : Set (Fin m))ᶜ ↦ y.1)
      invFun := fun j : Fin m ↦
        if h : j ∈ J then Sum.inl (Finset.mem_map.mp h).choose
        else Sum.inr ⟨j, by simpa [J] using h⟩
      left_inv := fun s ↦ by
        rcases s with r | y
        · have hmem : idx r ∈ J := Finset.mem_map_of_mem idx (Finset.mem_univ r)
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (idx.injective (Finset.mem_map.mp hmem).choose_spec.2)
        · have hnmem : ¬ y.1 ∈ J := by simpa [J] using y.2
          simp [hnmem]
      right_inv := fun j ↦ by
        by_cases h : j ∈ J
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact (Finset.mem_map.mp h).choose_spec.2
        · simp [h] }
  let e1 : (Fin m → ℝ) ≃ᵐ (Fin k ⊕ ↥(J : Set (Fin m))ᶜ → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm
  let e2 : (Fin k ⊕ ↥(J : Set (Fin m))ᶜ → ℝ) ≃ᵐ
      (Fin k → ℝ) × (↥(J : Set (Fin m))ᶜ → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ ↥(J : Set (Fin m))ᶜ ↦ ℝ)
  have hm1 : MeasurePreserving e1 volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin m ↦ (volume : Measure ℝ)) e).symm
  have hm2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ ↥(J : Set (Fin m))ᶜ ↦ ℝ)
  let Φ : EuclideanSpace ℝ (Fin m) → (Fin k → ℝ) × (↥(J : Set (Fin m))ᶜ → ℝ) :=
    fun lam ↦ e2 (e1 lam.ofLp)
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) :=
    hm2.comp (hm1.comp (PiLp.volume_preserving_ofLp (Fin m)))
  have hpre_bk :
      (volume : Measure (Fin k → ℝ)) ((WithLp.toLp 2 : (Fin k → ℝ) → _) ⁻¹' N) = 0 :=
    (PiLp.volume_preserving_toLp (Fin k)).preimage_null hN
  have hprod_zero :
      (volume.prod (volume : Measure (↥(J : Set (Fin m))ᶜ → ℝ)))
        (((WithLp.toLp 2 : (Fin k → ℝ) → _) ⁻¹' N) ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, hpre_bk, zero_mul]
  have hset_eq :
      {lam : EuclideanSpace ℝ (Fin m) | WithLp.toLp 2 (fun r : Fin k ↦ lam (idx r)) ∈ N} =
        Φ ⁻¹' (((WithLp.toLp 2 : (Fin k → ℝ) → _) ⁻¹' N) ×ˢ Set.univ) := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Φ]
    have hfst : (e2 (e1 lam.ofLp)).1 = fun r : Fin k ↦ lam (idx r) := by
      ext r
      change (Equiv.piCongrLeft (fun _ ↦ ℝ) e).symm lam.ofLp (Sum.inl r) = lam.ofLp (idx r)
      rw [Equiv.piCongrLeft_symm_apply]
      rfl
    rw [hfst]
  rw [hset_eq]
  exact hΦ_mp.preimage_null hprod_zero

private lemma exists_null_set_localMin_idx_inactive {d n m k : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (idx : Fin k ↪ Fin m) (hk : n + 1 ≤ k) (hℓ : LossAssumptions ℓ a) :
    ∃ 𝒞 : Set (Fin m → ℝ),
      MeasurableSet 𝒞 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
      ∀ lam ∉ 𝒞, (∀ j : Fin m, 0 < lam j) →
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          ∃ r : Fin k, θstar.a (idx r) = 0 ∧ θstar.w (idx r) = 0 := by
  let N : Set (EuclideanSpace ℝ (Fin k)) :=
    ⋃ cfg : ActiveCfg n k, Set.range (lambdaMap φ x y idx cfg)
  have hN_meas : MeasurableSet N := by
    refine MeasurableSet.iUnion fun cfg ↦ ?_
    obtain ⟨K, hLip⟩ := lambdaMap_lipschitz φ x y idx cfg
    exact measurableSet_range_continuous hLip.continuous
  have hN_null : (volume : Measure (EuclideanSpace ℝ (Fin k))) N = 0 :=
    measure_iUnion_null fun cfg ↦ volume_range_lambdaMap_eq_zero φ x y idx hk cfg
  let proj : (Fin m → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun lam ↦ WithLp.toLp 2 (fun r : Fin k ↦ lam (idx r))
  have hproj_cont : Continuous proj :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun r ↦ continuous_apply (idx r))
  let 𝒞 : Set (Fin m → ℝ) := proj ⁻¹' N
  have h𝒞_meas : MeasurableSet 𝒞 := hproj_cont.measurable hN_meas
  have himg_eq :
      ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) =
        {lam : EuclideanSpace ℝ (Fin m) | WithLp.toLp 2 (fun r : Fin k ↦ lam (idx r)) ∈ N} := by
    ext v
    simp only [Set.mem_image, 𝒞, Set.mem_preimage, proj, Set.mem_ofPred_eq]
    refine ⟨fun ⟨lam, hlam, hv⟩ ↦ ?_, fun hv ↦ ⟨v.ofLp, hv, rfl⟩⟩
    rw [← hv]
    exact hlam
  refine ⟨𝒞, h𝒞_meas, ?_, ?_⟩
  · rw [himg_eq]
    exact volume_preimage_idx_eq_zero idx hN_null
  · intro lam hnot hlam θstar hmin
    by_contra hnone
    push Not at hnone
    have hactive : ∀ r : Fin k, θstar.a (idx r) ≠ 0 := by
      intro r ha0
      have hw0 : θstar.w (idx r) = 0 := by
        have hbal := localMin_balanced hℓ hlam hmin (idx r)
        rw [ha0] at hbal
        have hnorm : ‖θstar.w (idx r)‖ = 0 := by nlinarith [norm_nonneg (θstar.w (idx r))]
        exact norm_eq_zero.mp hnorm
      exact hnone r ha0 hw0
    obtain ⟨cfg, hmem⟩ := localMin_active_subset_mem_range hℓ hlam hmin idx hactive
    exact hnot (Set.mem_iUnion.mpr ⟨cfg, hmem⟩)

/-- **Lemma `lemma::single-1` part (4)** (`text.tex:1108`): when `m ≥ n + 1`, there exists a
Lebesgue-null Borel set `𝒞 ⊂ ℝ^m` (depending only on `φ, x, y`) such that for every `lam ∉ 𝒞`
with `lam j > 0`, every local minimum `θstar` of `empiricalLoss ℓ φ x y lam` has at least one
inactive neuron `(θstar.a j, θstar.w j) = (0, 0)`. -/
theorem exists_null_set_localMin_inactive {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hm : n + 1 ≤ m) (hℓ : LossAssumptions ℓ a) :
    ∃ 𝒞 : Set (Fin m → ℝ),
      MeasurableSet 𝒞 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
      ∀ lam ∉ 𝒞, (∀ j : Fin m, 0 < lam j) →
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          ∃ j : Fin m, θstar.a j = 0 ∧ θstar.w j = 0 := by
  obtain ⟨𝒞, hmeas, hnull, hinact⟩ :=
    exists_null_set_localMin_idx_inactive φ x y (Function.Embedding.refl (Fin m)) hm hℓ
  exact ⟨𝒞, hmeas, hnull, fun lam hnot hlam θstar hmin ↦ hinact lam hnot hlam θstar hmin⟩

/-- Periodic-block refinement of `lemma::single-1` part (4): when `m ≥ (n + 1)(d - r + 1)`,
outside a single Lebesgue-null Borel set `𝒞 ⊂ ℝ^m`, every local minimum `θstar` has an inactive
neuron `(θstar.a j, θstar.w j) = (0, 0)` with `j % (d - r + 1) = s` in every periodic template
block `s : Fin (d - r + 1)`. -/
theorem exists_null_set_localMin_block_inactive {d r n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (hℓ : LossAssumptions ℓ a) :
    ∃ 𝒞 : Set (Fin m → ℝ),
      MeasurableSet 𝒞 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
      ∀ lam ∉ 𝒞, (∀ j : Fin m, 0 < lam j) →
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          ∀ s : Fin (d - r + 1),
            ∃ j : Fin m, j.1 % (d - r + 1) = s.1 ∧ θstar.a j = 0 ∧ θstar.w j = 0 := by
  let p := d - r + 1
  have hp_pos : 0 < p := Nat.succ_pos (d - r)
  let blockIdx : Fin p → (Fin (n + 1) ↪ Fin m) := fun s ↦
    { toFun := fun k ↦ ⟨k.1 * p + s.1, by
        have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
        calc k.1 * p + s.1 < k.1 * p + p := Nat.add_lt_add_left s.2 (k.1 * p)
          _ = (k.1 + 1) * p := (Nat.succ_mul k.1 p).symm
          _ ≤ (n + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ hk)
          _ ≤ m := hm⟩
      inj' := fun k₁ k₂ h ↦ by
        have hval : k₁.1 * p + s.1 = k₂.1 * p + s.1 := congrArg Fin.val h
        have hmul : k₁.1 * p = k₂.1 * p := Nat.add_right_cancel hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp_pos hmul) }
  have hex : ∀ s : Fin p, ∃ 𝒞_s : Set (Fin m → ℝ),
      MeasurableSet 𝒞_s ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞_s) = 0 ∧
      ∀ lam ∉ 𝒞_s, (∀ j : Fin m, 0 < lam j) →
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          ∃ k : Fin (n + 1), θstar.a (blockIdx s k) = 0 ∧ θstar.w (blockIdx s k) = 0 :=
    fun s ↦ exists_null_set_localMin_idx_inactive φ x y (blockIdx s) le_rfl hℓ
  choose 𝒞_s hmeas_s hnull_s hinact_s using hex
  let 𝒞 : Set (Fin m → ℝ) := ⋃ s : Fin p, 𝒞_s s
  refine ⟨𝒞, MeasurableSet.iUnion hmeas_s, ?_, ?_⟩
  · rw [Set.image_iUnion]
    exact measure_iUnion_null hnull_s
  · intro lam hnot hlam θstar hmin s
    have hnot_s : lam ∉ 𝒞_s s := fun hs ↦ hnot (Set.mem_iUnion.mpr ⟨s, hs⟩)
    obtain ⟨k, ha0, hw0⟩ := hinact_s s lam hnot_s hlam θstar hmin
    refine ⟨blockIdx s k, ?_, ha0, hw0⟩
    change (k.1 * p + s.1) % p = s.1
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]

/-! ### Theorem `thm::single`: Coercivity and Memorization at All Local Minima -/

/-- Explicit quadratic norm lower bound `c * θ.normSq ≤ empiricalLoss ℓ φ x y lam θ` when
`lam j > 0` for all `j`. -/
theorem empiricalLoss_normSq_lower_bound {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : Fin m → ℝ) (hℓ : LossAssumptions ℓ a) (hlam : ∀ j : Fin m, 0 < lam j) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : NetParams d m, c * θ.normSq ≤ empiricalLoss ℓ φ x y lam θ := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    rw [NetParams.normSq_def, empiricalLoss_def, regularizer_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact Finset.sum_nonneg fun i _ ↦ hℓ.nonneg _
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm))
    let lam_min : ℝ := Finset.univ.inf' hne lam
    have hlam_min : 0 < lam_min := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hlam j
    refine ⟨(1 / 2 : ℝ) * lam_min, by positivity, fun θ ↦ ?_⟩
    rw [empiricalLoss_def, regularizer_def, NetParams.normSq_def]
    have hloss_nn : 0 ≤ ∑ i : Fin n, ℓ (-(y i * reluNet φ θ (x i))) :=
      Finset.sum_nonneg fun i _ ↦ hℓ.nonneg _
    have hreg :
        (1 / 2 : ℝ) * lam_min * ∑ j : Fin m, (θ.a j ^ 2 + ‖θ.w j‖ ^ 2) ≤
          (1 / 2 : ℝ) * ∑ j : Fin m, lam j * (θ.a j ^ 2 + ‖θ.w j‖ ^ 2) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ j))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith

/-- **Theorem `thm::single` part (1)** (`text.tex:527`): the regularized empirical loss
`empiricalLoss ℓ φ x y lam` is coercive on the parameter Euclidean space whenever `lam j > 0`
for all `j`. -/
theorem empiricalLoss_isCoercive {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : Fin m → ℝ) (hℓ : LossAssumptions ℓ a) (hlam : ∀ j : Fin m, 0 < lam j) :
    VariationalAnalysis.IsCoercive
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
        PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
          (empiricalLoss ℓ φ x y lam (NetParams.ofProd p) : EReal)) := by
  obtain ⟨c, hc_pos, hbound⟩ := empiricalLoss_normSq_lower_bound φ x y lam hℓ hlam
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨max 1 (max M 0 / c), fun p hp ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  have hp1 : 1 ≤ ‖p‖ := (le_max_left 1 (max M 0 / c)).trans hp
  have hpM : max M 0 / c ≤ ‖p‖ := (le_max_right 1 (max M 0 / c)).trans hp
  have hnorm_sq : ‖p‖ ≤ ‖p‖ ^ 2 := by nlinarith
  have hprod_sq : ‖p‖ ^ 2 = (NetParams.ofProd p).normSq := by
    have h := NetParams.norm_toProd_sq (NetParams.ofProd p)
    simpa using h
  have hM_le : M ≤ c * (NetParams.ofProd p).normSq := by
    have h1 : max M 0 ≤ c * ‖p‖ := by linarith [(div_le_iff₀ hc_pos).mp hpM]
    have h2 : c * ‖p‖ ≤ c * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq hc_pos.le
    rw [← hprod_sq]
    linarith [le_max_left M 0]
  exact hM_le.trans (hbound (NetParams.ofProd p))

private lemma dual_bound_at_inactive_neuron {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : Fin m → ℝ} {θstar : NetParams d m}
    (hℓ : LossAssumptions ℓ a) (j : Fin m) (hlam_nn : 0 ≤ lam j)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar)
    (ha0 : θstar.a j = 0) (hw0 : θstar.w j = 0)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) :
    |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i *
      relu ⟪u, maskProd (x i) (φ j.1)⟫_ℝ| ≤ lam j := by
  have hsign : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      σ * ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ j.1)⟫_ℝ ≤ lam j := by
    intro σ hσ
    have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let g : ℝ → NetParams d m :=
      fun δ ↦ ⟨Function.update θstar.a j (σ * δ), Function.update θstar.w j (δ • u)⟩
    have hg_cont : Continuous g :=
      continuous_update_aw θstar j (continuous_const.mul continuous_id)
        (continuous_id.smul continuous_const)
    have hg0 : g 0 = θstar := by
      ext k
      · by_cases h : k = j <;> simp [g, h, ha0]
      · by_cases h : k = j <;> simp [g, h, hw0]
    have htend : Tendsto g (𝓝 (0 : ℝ)) (𝓝 θstar) := by
      simpa [hg0] using hg_cont.tendsto (0 : ℝ)
    have hloc : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
        empiricalLoss ℓ φ x y lam θstar ≤ empiricalLoss ℓ φ x y lam (g δ) := by
      have h := hmin.filter_mono htend
      rw [IsMinFilter, Filter.eventually_map] at h
      exact h
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let z : Fin n → ℝ := fun i ↦ -(y i * reluNet φ θstar (x i))
    let c : Fin n → ℝ := fun i ↦ σ * y i * relu ⟪u, maskProd (x i) (φ j.1)⟫_ℝ
    let A : ℝ := ∑ i : Fin n, deriv ℓ (z i) * c i
    let Q : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, c i ^ 2
    have hQ_nn : 0 ≤ Q := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hA_eps : ∀ ε : ℝ, 0 < ε → A ≤ lam j + ε := by
      intro ε hε
      let δ : ℝ := min (δ₁ / 2) (Real.sqrt (ε / (Q + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (Real.sqrt_pos.mpr (by positivity))
      have hδ_lt : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      have hdist : dist δ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact hδ_lt
      have hmin_le := hball hdist
      have hdiff_le :
          empiricalLoss ℓ φ x y lam (g δ) - empiricalLoss ℓ φ x y lam θstar ≤
            δ ^ 2 * (lam j + δ ^ 2 * Q - A) := by
        rw [empiricalLoss_def, empiricalLoss_def]
        have hloss_diff :
            (∑ i : Fin n, ℓ (-(y i * reluNet φ (g δ) (x i)))) -
              (∑ i : Fin n, ℓ (z i)) ≤ -δ ^ 2 * A + δ ^ 4 * Q := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i : Fin n, (ℓ (-(y i * reluNet φ (g δ) (x i))) - ℓ (z i))
              ≤ ∑ i : Fin n,
                  (deriv ℓ (z i) * (-(y i * reluNet φ (g δ) (x i)) - z i) +
                    (1 / 2 : ℝ) * (-(y i * reluNet φ (g δ) (x i)) - z i) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ hℓ.sub_le_taylor (z i) _
            _ = -δ ^ 2 * A + δ ^ 4 * Q := by
                have hdz : ∀ i : Fin n,
                    -(y i * reluNet φ (g δ) (x i)) - z i = -(δ ^ 2 * c i) := by
                  intro i
                  dsimp [g, z, c]
                  rw [reluNet_update_inactive φ θstar j ha0 (σ * δ) (δ • u) (x i),
                    real_inner_smul_left, relu_mul_nonneg hδ_pos.le]
                  ring
                simp_rw [hdz]
                dsimp [A, Q]
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine congrArg₂ (· + ·)
                  (Finset.sum_congr rfl fun i _ ↦ by ring)
                  (Finset.sum_congr rfl fun i _ ↦ by ring)
        have hreg_diff : regularizer lam (g δ) - regularizer lam θstar ≤ lam j * δ ^ 2 := by
          dsimp [g]
          rw [regularizer_update_inactive lam θstar j ha0 hw0 (σ * δ) (δ • u), add_sub_cancel_left]
          have hnorm_u : ‖δ • u‖ ^ 2 ≤ δ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_pow]
            calc δ ^ 2 * ‖u‖ ^ 2 ≤ δ ^ 2 * 1 ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)
              _ = δ ^ 2 := by ring
          have hσδ : (σ * δ) ^ 2 = δ ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
          have hsum_le : (σ * δ) ^ 2 + ‖δ • u‖ ^ 2 ≤ 2 * δ ^ 2 := by linarith
          calc (1 / 2 : ℝ) * lam j * ((σ * δ) ^ 2 + ‖δ • u‖ ^ 2)
              ≤ (1 / 2 : ℝ) * lam j * (2 * δ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by norm_num) hlam_nn)
            _ = lam j * δ ^ 2 := by ring
        linarith
      have hquad_nn : 0 ≤ δ ^ 2 * (lam j + δ ^ 2 * Q - A) :=
        (sub_nonneg.mpr hmin_le).trans hdiff_le
      have hfac_nn : 0 ≤ lam j + δ ^ 2 * Q - A :=
        nonneg_of_mul_nonneg_right hquad_nn (sq_pos_of_pos hδ_pos)
      have hδQ_le : δ ^ 2 * Q ≤ ε := by
        have hδ_le_sqrt : δ ≤ Real.sqrt (ε / (Q + 1)) := min_le_right _ _
        have hδ_sq : δ ^ 2 ≤ ε / (Q + 1) := by
          have := pow_le_pow_left₀ hδ_pos.le hδ_le_sqrt 2
          rwa [Real.sq_sqrt (by positivity)] at this
        calc δ ^ 2 * Q ≤ (ε / (Q + 1)) * Q := mul_le_mul_of_nonneg_right hδ_sq hQ_nn
          _ ≤ (ε / (Q + 1)) * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
      linarith
    have hA_le : A ≤ lam j := le_of_forall_pos_le_add hA_eps
    have hA_eq :
        A = σ * ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i *
          relu ⟪u, maskProd (x i) (φ j.1)⟫_ℝ := by
      dsimp [A, z, c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rwa [← hA_eq]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg := hsign (-1) (Or.inr rfl)
    linarith
  · have hpos := hsign 1 (Or.inl rfl)
    linarith

/-- Dual correlation bound at all local minima outside a Lebesgue-null Borel set `𝒞 ⊂ ℝ^m`
when `m ≥ (n + 1)(d - r + 1)` and `0 < lam j ≤ lambda0`. -/
theorem localMin_dual_bound {d r n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {lambda0 : ℝ} (hm : (n + 1) * (d - r + 1) ≤ m) (hlam0 : 0 < lambda0)
    (hφ : IsPeriodicMaskSeries d r φ) (hℓ : LossAssumptions ℓ a) :
    ∃ 𝒞 : Set (Fin m → ℝ),
      MeasurableSet 𝒞 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
      ∀ lam ∉ 𝒞, (∀ j : Fin m, lambda0 / 2 < lam j ∧ lam j < lambda0) →
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
            |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i *
              relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ lambda0 := by
  obtain ⟨𝒞, hmeas, hnull, hinact⟩ := exists_null_set_localMin_block_inactive φ x y hm hℓ
  refine ⟨𝒞, hmeas, hnull, fun lam hnot hlam θstar hmin s u hu ↦ ?_⟩
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j ↦ by linarith [(hlam j).1, hlam0]
  obtain ⟨j, hj_mod, ha0, hw0⟩ := hinact lam hnot hlam_pos θstar hmin s
  have hmod : φ j.1 = φ s.1 := by
    rw [isPeriodicMaskSeries_mod hφ j.1, hj_mod]
  have hbound := dual_bound_at_inactive_neuron hℓ j (hlam_pos j).le hmin ha0 hw0 u hu
  simp_rw [hmod] at hbound
  exact hbound.trans (hlam j).2.le

/-- **Theorem `thm::single`** (`text.tex:524-530`): let `m ≥ (n + 1)(d - r + 1)` and `λ₀ > 0`.
Under `LossAssumptions` and `DatasetAssumptions`, there exists a Lebesgue-null Borel set
`𝒞 ⊂ ℝ^m` such that for any `λ ∈ (λ₀ / 2, λ₀)^m \ 𝒞`:
1. the empirical loss `L_n(·; λ)` is coercive; and
2. every local minimum `θ*` of `L_n(·; λ)` achieves training error at most
   `(λ₀ + 2E) / (ℓ'(0) γ n)`.
(Generalizes the paper statement from `λ₀ ∈ (0, n)` to all `λ₀ > 0`.) -/
theorem localMin_memorization {d r n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {E gamma lambda0 : ℝ} (hm : (n + 1) * (d - r + 1) ≤ m) (hlam0 : 0 < lambda0)
    (hφ : IsPeriodicMaskSeries d r φ) (hℓ : LossAssumptions ℓ a)
    (hdata : DatasetAssumptions φ x y E gamma) :
    ∃ 𝒞 : Set (Fin m → ℝ),
      MeasurableSet 𝒞 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
      ∀ lam ∉ 𝒞, (∀ j : Fin m, lambda0 / 2 < lam j ∧ lam j < lambda0) →
        VariationalAnalysis.IsCoercive
          (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
            PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
              (empiricalLoss ℓ φ x y lam (NetParams.ofProd p) : EReal)) ∧
        ∀ θstar : NetParams d m, IsLocalMin (empiricalLoss ℓ φ x y lam) θstar →
          trainingError φ x y θstar ≤ (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) := by
  obtain ⟨𝒞, hmeas, hnull, hdual⟩ := localMin_dual_bound φ x y hm hlam0 hφ hℓ
  refine ⟨𝒞, hmeas, hnull, fun lam hnot hlam ↦ ?_⟩
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j ↦ by linarith [(hlam j).1, hlam0]
  refine ⟨empiricalLoss_isCoercive φ x y lam hℓ hlam_pos, fun θstar hmin ↦ ?_⟩
  exact memorization_of_dual_bound hφ hℓ hdata (hdual lam hnot hlam θstar hmin)

end Papers.arxiv_2104_11895
