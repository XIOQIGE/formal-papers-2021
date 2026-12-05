module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Arindam
   Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis, "GIST: Distributed
   Training for Large-Scale Graph Convolutional Networks", arXiv:2102.10424 (v1),
   https://arxiv.org/abs/2102.10424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10424.GistKernelPD

/-!
# Local Subnetwork Trajectory Convergence and NTK Linearization

Deterministic local gradient-descent contraction and Duhamel NTK linearization bounds in
`arXiv:2102.10424v1` (Appendix A.4, Lemma 2 `\label{local_converge}`, `\label{hypothesis1}`,
`example_paper.tex:1231-1251, 1440-1554`).

- **Main declarations**: `sum_sq_sum_aggMatrix_eq`, `aggSquaredL11_ge_card`,
  `sum_mul_rowSum_aggMatrix_le`, `norm_gistGrad_le`, `norm_gistLocalTrajectory_step_sub_le`,
  `flipFinset`, `nonFlipFinset`, `hPerp`, `gistKPerp`, `localFlipResidual`, `subGcnPred_step_eq`,
  `l2_opNorm_hPerp_le_of_kernelGoodEvent`, `l2_opNorm_gistKPerp_le_of_kernelGoodEvent`,
  `norm_localFlipResidual_le_of_kernelGoodEvent`,
  `abs_inner_localFlipResidual_le_of_kernelGoodEvent`, `norm_sq_subGcnPred_step_sub_le`,
  `gistLoss_step_le`, `one_sub_step_eig_nonneg`, `one_sub_step_eig_le_one`,
  `gistLocalTrajectory_converge`, `duhamelMatrix`, `norm_duhamelMatrix_mulVec_le`,
  `norm_duhamel_step_residual_le`.
- **Source discrepancies**: `example_paper.tex:1443,1538,1248` omits `\|\bar{A}\|_2 \le 2`;
  `1504-1511`
  omits `n` in `\|I_2\|_2`; `1522` omits `n` in `\|\Delta y\|_2^2`; `1248` writes
  `\theta_{0,r}^{(j)}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_10424
open Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Aggregation Sum-of-Squares and Gradient Norm Bound -/
private lemma aggMatrix_symm_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : aggMatrix G u v = aggMatrix G v u := by
  have hH := (isHermitian_aggMatrix G).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH; exact congrFun (congrFun hH v) u

/-- Sum of squared row sums of `aggMatrix G` equals `aggSquaredL11 G`. -/
theorem sum_sq_sum_aggMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ i : V, (∑ i' : V, aggMatrix G i i') ^ 2 = aggSquaredL11 G := by
  rw [aggSquaredL11_def]; simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [aggMatrix_symm_apply G k i]

/-- Lower bound `(Fintype.card V : ℝ) ≤ aggSquaredL11 G`. -/
theorem aggSquaredL11_ge_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (Fintype.card V : ℝ) ≤ aggSquaredL11 G := by
  rw [← sum_sq_sum_aggMatrix_eq G]
  exact (by simp : (Fintype.card V : ℝ) = ∑ _i : V, (1 : ℝ)).trans_le (Finset.sum_le_sum fun i _ ↦
    one_le_pow₀ ((by rw [aggMatrix_apply]; simp : (1 : ℝ) ≤ aggMatrix G i i).trans
      (Finset.single_le_sum (fun i' _ ↦ aggMatrix_nonneg G i i') (Finset.mem_univ i))))

/-- Cauchy–Schwarz aggregation bound `∑ i, |u i| * ∑ i', \bar{A}_{i i'} ≤ 2 √n ‖u‖`. -/
theorem sum_mul_rowSum_aggMatrix_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : EuclideanSpace ℝ V) : ∑ i : V, |u i| * ∑ i' : V, aggMatrix G i i' ≤
      2 * Real.sqrt (Fintype.card V : ℝ) * ‖u‖ := by
  let absU : EuclideanSpace ℝ V := WithLp.toLp 2 fun i ↦ |u i|
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hnorm_absU : ‖absU‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.real_norm_sq_eq, absU])
  have hnorm_ones : ‖ones‖ = Real.sqrt (Fintype.card V : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg ones)]; simp [EuclideanSpace.real_norm_sq_eq, ones]
  have hinner_eq : ∑ i : V, |u i| * ∑ i' : V, aggMatrix G i i' =
      ⟪ones, (aggMatrix G).toEuclideanLin absU⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change _ = ∑ i' : V, (aggMatrix G *ᵥ absU.ofLp) i' * (1 : ℝ)
    simp only [mul_one, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).trans
      (Finset.sum_congr rfl fun i' _ ↦ by rw [aggMatrix_symm_apply G i i', mul_comm])
  rw [hinner_eq]; refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ?_
  rw [hnorm_ones]; exact (mul_le_mul_of_nonneg_left (((Matrix.l2_opNorm_mulVec (aggMatrix G)
    absU).trans (mul_le_mul_of_nonneg_right (l2_opNorm_aggMatrix_le_two G)
    (norm_nonneg _))).trans_eq (by rw [hnorm_absU])) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Local gradient norm bound `‖gistGrad ... r‖ ≤ 2 √(n / d₁) ‖y - subGcnPred ...‖`. -/
theorem norm_gistGrad_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (hd₁ : 0 < d₁) (X : V → EuclideanSpace ℝ (Fin d))
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) : ‖gistGrad G X y a m_t j θ r‖ ≤
      2 * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖y - subGcnPred G X a m_t j θ‖ := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁; let e := y - subGcnPred G X a m_t j θ
  let term : V → V → EuclideanSpace ℝ (Fin d) := fun i i' ↦ ((subGcnPred G X a m_t j θ i - y i) *
    aggMatrix G i i' * maskEntry m_t j r * a r * (if 0 ≤ ⟪θ r, transformedFeature G X i'⟫_ℝ then
    (1 : ℝ) else 0)) • transformedFeature G X i'
  have hterm (i i' : V) : ‖term i i'‖ ≤ |e i| * aggMatrix G i i' := by
    have hA := aggMatrix_nonneg G i i'; have hm := maskEntry_nonneg m_t j r
    dsimp only [term]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hA, abs_of_nonneg hm, abs_sub_comm (subGcnPred G X a m_t j θ i) (y i),
      show y i - subGcnPred G X a m_t j θ i = e i from rfl]
    exact (by gcongr; exacts [maskEntry_le_one m_t j r, ha r, by split_ifs <;> norm_num,
      hxhat_le i'] : _ ≤ |e i| * aggMatrix G i i' * 1 * 1 * 1 * 1).trans_eq (by ring)
  have hsum_le : ‖∑ i : V, ∑ i' : V, term i i'‖ ≤ ∑ i : V, |e i| * ∑ i' : V, aggMatrix G i i' :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hterm i i').trans_eq
      (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm))
  rw [gistGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (hsum_le.trans (sum_mul_rowSum_aggMatrix_le G e))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  dsimp only [e]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; field_simp [(Real.sqrt_pos.mpr
    hd1_pos).ne']

/-- One-step local weight displacement bound from `norm_gistGrad_le`. -/
theorem norm_gistLocalTrajectory_step_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) {η : ℝ} (hη : 0 ≤ η) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (r : Fin d₁) :
    ‖gistLocalTrajectory G X y a η m_t j θ_init (k + 1) r - gistLocalTrajectory G X y a η m_t j
      θ_init k r‖ ≤ 2 * η * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
      ‖y - subGcnPred G X a m_t j (gistLocalTrajectory G X y a η m_t j θ_init k)‖ := by
  rw [gistLocalTrajectory_succ]; dsimp only
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη]
  exact (mul_le_mul_of_nonneg_left (norm_gistGrad_le G r.pos X hxhat_le y ha m_t j
    (gistLocalTrajectory G X y a η m_t j θ_init k) r) hη).trans_eq (by ring)

/-! ### 2. Non-Flipping Partition, Flip Kernel, and Exact Step Decomposition -/
/-- Potentially-flipping neuron index finset `S_i^\perp = {r | |⟪x, θ₀ r⟫| ≤ rTraj * ‖x‖}`. -/
def flipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : Finset (Fin d₁) :=
  Finset.univ.filter fun r ↦ |⟪x, θ₀ r⟫_ℝ| ≤ rTraj * ‖x‖
/-- Definitional expansion of `flipFinset`. -/
theorem flipFinset_def {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : flipFinset x rTraj θ₀ =
    Finset.univ.filter fun r ↦ |⟪x, θ₀ r⟫_ℝ| ≤ rTraj * ‖x‖ := by rfl
/-- Membership characterization for `flipFinset`. -/
@[simp] theorem mem_flipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    r ∈ flipFinset x rTraj θ₀ ↔ |⟪x, θ₀ r⟫_ℝ| ≤ rTraj * ‖x‖ := by simp [flipFinset_def]
/-- Non-flipping neuron index finset `S_i = {r | rTraj * ‖x‖ < |⟪x, θ₀ r⟫|}`. -/
def nonFlipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : Finset (Fin d₁) :=
  Finset.univ.filter fun r ↦ rTraj * ‖x‖ < |⟪x, θ₀ r⟫_ℝ|
/-- Definitional expansion of `nonFlipFinset`. -/
theorem nonFlipFinset_def {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : nonFlipFinset x rTraj θ₀ =
    Finset.univ.filter fun r ↦ rTraj * ‖x‖ < |⟪x, θ₀ r⟫_ℝ| := by rfl
/-- Membership characterization for `nonFlipFinset`. -/
@[simp] theorem mem_nonFlipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    r ∈ nonFlipFinset x rTraj θ₀ ↔ rTraj * ‖x‖ < |⟪x, θ₀ r⟫_ℝ| := by simp [nonFlipFinset_def]
/-- `flipFinset` and `nonFlipFinset` are disjoint. -/
theorem disjoint_flipFinset_nonFlipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    Disjoint (flipFinset x rTraj θ₀) (nonFlipFinset x rTraj θ₀) := Finset.disjoint_left.mpr
  fun _ h1 h2 ↦ not_lt_of_ge ((mem_flipFinset ..).mp h1) ((mem_nonFlipFinset ..).mp h2)
/-- `flipFinset` and `nonFlipFinset` partition `Finset.univ`. -/
theorem flipFinset_union_nonFlipFinset {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    flipFinset x rTraj θ₀ ∪ nonFlipFinset x rTraj θ₀ = Finset.univ := by
  ext r; simp only [Finset.mem_union, mem_flipFinset, mem_nonFlipFinset, Finset.mem_univ,
    iff_true]; exact le_or_gt _ _
private lemma sum_eq_nonFlip_add_flip {d d₁ : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (f : Fin d₁ → ℝ) : ∑ r : Fin d₁, f r =
      ∑ r ∈ nonFlipFinset x rTraj θ₀, f r + ∑ r ∈ flipFinset x rTraj θ₀, f r := by
  rw [← Finset.sum_union (disjoint_flipFinset_nonFlipFinset x rTraj θ₀).symm,
    Finset.union_comm, flipFinset_union_nonFlipFinset]
private lemma sign_eq_init_of_mem_nonFlipFinset {d d₁ : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {rTraj : ℝ} {θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {r : Fin d₁}
    (hr : r ∈ nonFlipFinset x rTraj θ₀) (hball : ‖θ r - θ₀ r‖ ≤ rTraj) :
    0 ≤ ⟪x, θ r⟫_ℝ ↔ 0 ≤ ⟪x, θ₀ r⟫_ℝ := by
  rw [mem_nonFlipFinset] at hr
  have hdiff : |⟪x, θ r⟫_ℝ - ⟪x, θ₀ r⟫_ℝ| < |⟪x, θ₀ r⟫_ℝ| := by
    rw [← inner_sub_right]; exact (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hball (norm_nonneg _)).trans_lt (by rwa [mul_comm]))
  by_cases h0 : 0 ≤ ⟪x, θ₀ r⟫_ℝ
  · rw [abs_of_nonneg h0] at hdiff; exact iff_of_true (by linarith [(abs_lt.mp hdiff).1]) h0
  · rw [abs_of_neg (lt_of_not_ge h0)] at hdiff
    exact iff_of_false (by linarith [(abs_lt.mp hdiff).2]) h0

/-- On `nonFlipFinset`, the ReLU sign `0 ≤ ⟪x, θ r⟫` is constant on the `rTraj`-ball. -/
theorem sign_eq_of_mem_nonFlipFinset {d d₁ : ℕ} {x : EuclideanSpace ℝ (Fin d)} {rTraj : ℝ}
    {θ₀ θ₁ θ₂ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {r : Fin d₁}
    (hr : r ∈ nonFlipFinset x rTraj θ₀) (h1 : ‖θ₁ r - θ₀ r‖ ≤ rTraj)
    (h2 : ‖θ₂ r - θ₀ r‖ ≤ rTraj) : 0 ≤ ⟪x, θ₁ r⟫_ℝ ↔ 0 ≤ ⟪x, θ₂ r⟫_ℝ :=
  (sign_eq_init_of_mem_nonFlipFinset hr h1).trans (sign_eq_init_of_mem_nonFlipFinset hr h2).symm

/-- Exact linearization of `Real.relu ⟪x, θ₂ r⟫ - Real.relu ⟪x, θ₁ r⟫` on `nonFlipFinset`. -/
theorem relu_sub_relu_eq_of_mem_nonFlipFinset {d d₁ : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {rTraj : ℝ} {θ₀ θ₁ θ₂ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {r : Fin d₁}
    (hr : r ∈ nonFlipFinset x rTraj θ₀) (h1 : ‖θ₁ r - θ₀ r‖ ≤ rTraj)
    (h2 : ‖θ₂ r - θ₀ r‖ ≤ rTraj) : Real.relu ⟪x, θ₂ r⟫_ℝ - Real.relu ⟪x, θ₁ r⟫_ℝ =
      ⟪θ₂ r - θ₁ r, x⟫_ℝ * (if 0 ≤ ⟪θ₁ r, x⟫_ℝ then 1 else 0) := by
  have hsign := sign_eq_of_mem_nonFlipFinset hr h1 h2
  rw [show ⟪θ₁ r, x⟫_ℝ = ⟪x, θ₁ r⟫_ℝ from real_inner_comm _ _,
    show ⟪θ₂ r - θ₁ r, x⟫_ℝ = ⟪x, θ₂ r - θ₁ r⟫_ℝ from real_inner_comm _ _]
  by_cases hpos1 : 0 ≤ ⟪x, θ₁ r⟫_ℝ
  · rw [Real.relu_of_nonneg (hsign.mp hpos1), Real.relu_of_nonneg hpos1,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos1 h, mul_one, inner_sub_right]
  · rw [Real.relu_of_nonpos (lt_of_not_ge fun h ↦ hpos1 (hsign.mpr h)).le,
      Real.relu_of_nonpos (lt_of_not_ge hpos1).le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos1, sub_self, mul_zero]

/-- Flip-neuron Gram matrix `H^\perp` restricting the `r`-sum in `hSub` to `flipFinset`. -/
def hPerp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) : Matrix V V ℝ := Matrix.of fun i i' ↦
  (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ * ∑ r ∈ flipFinset
    (transformedFeature G X i) rTraj θ₀, maskEntry m_t j r * (if 0 ≤ ⟪transformedFeature G X i,
      θ r⟫_ℝ ∧ 0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then 1 else 0)
/-- Definitional expansion of `hPerp`. -/
theorem hPerp_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) : hPerp G X m_t j θ₀ θ rTraj =
    Matrix.of fun i i' ↦ (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ *
      ∑ r ∈ flipFinset (transformedFeature G X i) rTraj θ₀, maskEntry m_t j r * (if 0 ≤
      ⟪transformedFeature G X i, θ r⟫_ℝ ∧ 0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then 1 else 0) :=
  by rfl
/-- Pointwise entry evaluation of `hPerp`. -/
@[simp] theorem hPerp_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) (i i' : V) :
    hPerp G X m_t j θ₀ θ rTraj i i' = (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i,
      transformedFeature G X i'⟫_ℝ * ∑ r ∈ flipFinset (transformedFeature G X i) rTraj θ₀,
      maskEntry m_t j r * (if 0 ≤ ⟪transformedFeature G X i, θ r⟫_ℝ ∧
      0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then 1 else 0) := by rfl

/-- Flip-neuron `GIST-K` matrix `G^\perp = \bar{A} H^\perp \bar{A}`. -/
def gistKPerp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) : Matrix V V ℝ :=
  aggMatrix G * hPerp G X m_t j θ₀ θ rTraj * aggMatrix G
/-- Definitional expansion of `gistKPerp`. -/
theorem gistKPerp_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) : gistKPerp G X m_t j
      θ₀ θ rTraj = aggMatrix G * hPerp G X m_t j θ₀ θ rTraj * aggMatrix G := by rfl

/-- Flip-neuron prediction residual `I_2`. -/
def localFlipResidual {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r ∈ flipFinset
    (transformedFeature G X i') rTraj θ₀, aggMatrix G i i' * maskEntry m_t j r * a r * (Real.relu
    ⟪transformedFeature G X i', θ r - η • gistGrad G X y a m_t j θ r⟫_ℝ -
    Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ)
/-- Definitional expansion of `localFlipResidual`. -/
theorem localFlipResidual_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) :
    localFlipResidual G X y a η m_t j θ₀ θ rTraj = WithLp.toLp 2 fun i ↦ (Real.sqrt d₁)⁻¹ *
      ∑ i' : V, ∑ r ∈ flipFinset (transformedFeature G X i') rTraj θ₀, aggMatrix G i i' *
      maskEntry m_t j r * a r * (Real.relu ⟪transformedFeature G X i', θ r - η • gistGrad G X y a
      m_t j θ r⟫_ℝ - Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ) := by rfl
/-- Coordinate evaluation of `localFlipResidual`. -/
@[simp] theorem localFlipResidual_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ) (i : V) :
    localFlipResidual G X y a η m_t j θ₀ θ rTraj i = (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r ∈
      flipFinset (transformedFeature G X i') rTraj θ₀, aggMatrix G i i' * maskEntry m_t j r *
      a r * (Real.relu ⟪transformedFeature G X i', θ r - η • gistGrad G X y a m_t j θ r⟫_ℝ -
      Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ) := by rfl

private lemma ite_zero_one_mul_comm (a b : ℝ) : (if 0 ≤ a then (1 : ℝ) else 0) *
    (if 0 ≤ b then 1 else 0) = if 0 ≤ b ∧ 0 ≤ a then 1 else 0 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [ha, hb]
private lemma nonflip_scalar_alg {s_inv d_inv η A₁ A₂ p y e m_r a_r g ind₁ ind₂ ind12 : ℝ}
    (hs : s_inv * s_inv = d_inv) (he : -(p - y) = e) (ha : a_r * a_r = 1)
    (hm : m_r * m_r = m_r) (hind : ind₁ * ind₂ = ind12) : s_inv * (A₁ * m_r * a_r *
      (((-η * s_inv) * (((p - y) * A₂ * m_r * a_r * ind₁) * g)) * ind₂)) =
      η * (A₁ * A₂ * e * d_inv * g * m_r * ind12) :=
  (by ring : s_inv * (A₁ * m_r * a_r * (((-η * s_inv) * (((p - y) * A₂ * m_r * a_r * ind₁) * g)) *
    ind₂)) = η * (A₁ * A₂ * (-(p - y)) * (s_inv * s_inv) * g * (m_r * m_r) * (a_r * a_r) *
    (ind₁ * ind₂))).trans (by rw [he, hs, hm, ha, hind, mul_one])

/-- Exact step decomposition `\hat{y}_{k+1} - \hat{y}_k = \eta (G^{(j)} - G^\perp) e_k + I_2`. -/
theorem subGcnPred_step_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (hd₁ : 0 < d₁) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| = 1) (η : ℝ) (m_t : Fin d₁ → Fin m)
    (j : Fin m) {θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {rTraj : ℝ}
    (hball : ∀ r, ‖θ r - θ₀ r‖ ≤ rTraj)
    (hball' : ∀ r, ‖(θ r - η • gistGrad G X y a m_t j θ r) - θ₀ r‖ ≤ rTraj) :
    subGcnPred G X a m_t j (fun r ↦ θ r - η • gistGrad G X y a m_t j θ r) -
      subGcnPred G X a m_t j θ = η • (gistKSub G X m_t j θ -
      gistKPerp G X m_t j θ₀ θ rTraj).toEuclideanLin (y - subGcnPred G X a m_t j θ) +
      localFlipResidual G X y a η m_t j θ₀ θ rTraj := by
  apply WithLp.ofLp_injective 2; ext i; let e := y - subGcnPred G X a m_t j θ
  change subGcnPred G X a m_t j _ i - subGcnPred G X a m_t j θ i = η * ((gistKSub G X m_t j θ -
    gistKPerp G X m_t j θ₀ θ rTraj).toEuclideanLin e) i +
    localFlipResidual G X y a η m_t j θ₀ θ rTraj i
  let Δ : V → Fin d₁ → ℝ := fun i' r ↦ aggMatrix G i i' * maskEntry m_t j r * a r *
    (Real.relu ⟪transformedFeature G X i', θ r - η • gistGrad G X y a m_t j θ r⟫_ℝ -
    Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ)
  have hdiff : subGcnPred G X a m_t j (fun r ↦ θ r - η • gistGrad G X y a m_t j θ r) i -
      subGcnPred G X a m_t j θ i = (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r ∈ nonFlipFinset
      (transformedFeature G X i') rTraj θ₀, Δ i' r +
      localFlipResidual G X y a η m_t j θ₀ θ rTraj i := by
    rw [subGcnPred_apply, subGcnPred_apply, localFlipResidual_apply, ← mul_sub, ← mul_add]
    congr 1; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun r _ ↦ by dsimp [Δ]; ring).trans
      (sum_eq_nonFlip_add_flip (transformedFeature G X i') rTraj θ₀ _)
  have hsub_e (i' i₁' : V) : (hSub G X m_t j θ - hPerp G X m_t j θ₀ θ rTraj) i' i₁' = (d₁ : ℝ)⁻¹ *
      ⟪transformedFeature G X i', transformedFeature G X i₁'⟫_ℝ * ∑ r ∈ nonFlipFinset
      (transformedFeature G X i') rTraj θ₀, maskEntry m_t j r * (if 0 ≤
      ⟪transformedFeature G X i', θ r⟫_ℝ ∧ 0 ≤ ⟪transformedFeature G X i₁', θ r⟫_ℝ then 1
      else 0) := by
    rw [Matrix.sub_apply, hSub_apply, hPerp_apply, ← mul_sub]; congr 1
    rw [sum_eq_nonFlip_add_flip (transformedFeature G X i') rTraj θ₀, add_sub_cancel_right]
  have hrow (i₁ : V) : (aggMatrix G * (hSub G X m_t j θ - hPerp G X m_t j θ₀ θ rTraj) *
      aggMatrix G) i i₁ * e i₁ = ∑ i' : V, ∑ i₁' : V, ∑ r ∈ nonFlipFinset
      (transformedFeature G X i') rTraj θ₀, aggMatrix G i i' * aggMatrix G i₁ i₁' * e i₁ *
      (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i', transformedFeature G X i₁'⟫_ℝ * maskEntry m_t j r *
      (if 0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ ∧ 0 ≤ ⟪transformedFeature G X i₁', θ r⟫_ℝ then 1
      else 0) := by
    simp_rw [Matrix.mul_apply, hsub_e, aggMatrix_symm_apply G _ i₁, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun i₁' _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hdiff]; congr 1
  change _ = η * ((gistKSub G X m_t j θ - gistKPerp G X m_t j θ₀ θ rTraj) *ᵥ e.ofLp) i
  rw [gistKSub_def, gistKPerp_def, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mulVec, dotProduct]
  simp_rw [hrow]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp_rw [Finset.sum_comm (t := nonFlipFinset (transformedFeature G X i') rTraj θ₀)]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  dsimp only [Δ]; rw [relu_sub_relu_eq_of_mem_nonFlipFinset
    (θ₂ := fun s ↦ θ s - η • gistGrad G X y a m_t j θ s) hr (hball r) (hball' r)]
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, gistGrad_def,
    real_inner_smul_left, sum_inner, ← neg_mul, ← mul_assoc (-η), Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [sum_inner, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₁' _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (transformedFeature G X i₁')
    (transformedFeature G X i')]
  exact nonflip_scalar_alg (by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_pos.mpr hd₁).le])
    (by dsimp [e]; simp [sub_eq_add_neg, add_comm]) (by rw [← sq, ← sq_abs, ha r, one_pow])
    (maskEntry_mul_self m_t j r)
    (by rw [ite_zero_one_mul_comm, real_inner_comm (θ r), real_inner_comm (θ r)])

private lemma rTraj_nonneg_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    {X : V → EuclideanSpace ℝ (Fin d)} {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m} (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T)
    (j : Fin m) : 0 ≤ rTraj := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have h3 := ((kernelGoodEvent_iff G X s₀ rTraj θ₀ m_seq).mp hgood).2.2 t j u₀
  have hsum_nn : 0 ≤ ∑ r : Fin d₁, maskEntry (m_seq t) j r * (if |⟪transformedFeature G X u₀,
      θ₀ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u₀‖ then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (maskEntry_nonneg _ _ _) (by split_ifs <;> norm_num)
  by_contra hlt; push Not at hlt; linarith [hsum_nn.trans h3, mul_neg_of_pos_of_neg (by norm_num :
    (0 : ℝ) < 3 / 2) (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hd₁) hlt)
    (Nat.cast_pos.mpr j.pos))]
private lemma flip_maskEntry_sum_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) {s₀ rTraj : ℝ}
    {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m) (i : V) :
    ∑ r ∈ flipFinset (transformedFeature G X i) rTraj θ₀, maskEntry (m_seq t) j r ≤
      3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by
  rw [flipFinset_def, Finset.sum_filter]; exact (Finset.sum_congr rfl fun r _ ↦ by split_ifs <;>
    simp).trans_le (((kernelGoodEvent_iff G X s₀ rTraj θ₀ m_seq).mp hgood).2.2 t j i)

/-- Operator-norm bound `‖H^\perp‖ ≤ (3 / 2) n rTraj / m` under `KernelGoodEvent`. -/
theorem l2_opNorm_hPerp_le_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ‖hPerp G X (m_seq t) j θ₀ θ rTraj‖ ≤ 3 / 2 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) := by
  by_cases hV : Nonempty V
  · have hrTraj := rTraj_nonneg_of_kernelGoodEvent hd₁ hgood t j
    have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
    refine (Matrix.l2_opNorm_le_card_mul_of_entry_le
      (by positivity : 0 ≤ 3 / 2 * rTraj / (m : ℝ)) fun i i' ↦ ?_).trans_eq (by ring)
    rw [Real.norm_eq_abs, hPerp_apply, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hd1_pos.le)]
    have hinner : |⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hxhat_le i) (hxhat_le i') (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
    have hsum : |∑ r ∈ flipFinset (transformedFeature G X i) rTraj θ₀, maskEntry (m_seq t) j r *
          (if 0 ≤ ⟪transformedFeature G X i, θ r⟫_ℝ ∧ 0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ
          then (1 : ℝ) else 0)| ≤ 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (maskEntry_nonneg _ _ _)
        (by split_ifs <;> norm_num))]
      exact (Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right (maskEntry_nonneg _ _ _)
        (by split_ifs <;> norm_num)).trans (flip_maskEntry_sum_le G X hgood t j i)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hd1_pos.le)) hsum
      (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hd1_pos.le) zero_le_one)).trans_eq
      (by field_simp [hd1_pos.ne'])
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [Subsingleton.elim (hPerp G X (m_seq t) j θ₀ θ
      rTraj) 0, norm_zero, Fintype.card_eq_zero, Nat.cast_zero]; ring_nf; exact le_rfl

/-- Operator-norm bound `‖G^\perp‖ ≤ 6 n rTraj / m` under `KernelGoodEvent`. -/
theorem l2_opNorm_gistKPerp_le_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ‖gistKPerp G X (m_seq t) j θ₀ θ rTraj‖ ≤ 6 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) := by
  have hA := l2_opNorm_aggMatrix_le_two G; rw [gistKPerp_def]
  have hH := l2_opNorm_hPerp_le_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j θ
  exact (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans (mul_le_mul (mul_le_mul hA hH (norm_nonneg _) (by norm_num)) hA
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hH)))).trans_eq (by ring)

private lemma norm_weighted_relu_diff_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (S : V → Finset (Fin d₁)) (M : ℝ) (hS : ∀ i' : V, ∑ r ∈ S i', maskEntry m_t j r ≤ M) :
    ‖WithLp.toLp 2 (fun i : V ↦ (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r ∈ S i', aggMatrix G i i' *
      maskEntry m_t j r * a r * (Real.relu ⟪transformedFeature G X i', θ r - η • gistGrad G X y
      a m_t j θ r⟫_ℝ - Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ))‖ ^ 2 ≤ 4 * (M / d₁) ^ 2 *
      η ^ 2 * (Fintype.card V : ℝ) * aggSquaredL11 G * ‖y - subGcnPred G X a m_t j θ‖ ^ 2 := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁; let e := y - subGcnPred G X a m_t j θ
  let R := 2 * η * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖e‖
  let C := 2 * (M / d₁) * η * Real.sqrt (Fintype.card V : ℝ) * ‖e‖
  let Δrelu : V → Fin d₁ → ℝ := fun i' r ↦ Real.relu ⟪transformedFeature G X i',
    θ r - η • gistGrad G X y a m_t j θ r⟫_ℝ - Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ
  let v : V → ℝ := fun i ↦ (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r ∈ S i',
    aggMatrix G i i' * maskEntry m_t j r * a r * Δrelu i' r
  have hrelu_le (i' r) : |Δrelu i' r| ≤ R := ((Real.abs_relu_sub_relu_le _ _).trans_eq
    (by rw [← inner_sub_right])).trans (((abs_real_inner_le_norm _ _).trans_eq (by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη])).trans ((mul_le_mul
    (hxhat_le i') (mul_le_mul_of_nonneg_left (norm_gistGrad_le G hd₁ X hxhat_le y ha m_t j θ r)
    hη) (mul_nonneg hη (norm_nonneg _)) zero_le_one).trans_eq (by dsimp [R]; ring)))
  have hcoord (i : V) : |v i| ≤ (∑ i' : V, aggMatrix G i i') * C := by
    have hsum : |∑ i' : V, ∑ r ∈ S i', aggMatrix G i i' * maskEntry m_t j r * a r * Δrelu i' r| ≤
        (∑ i' : V, aggMatrix G i i') * M * R := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ (by
          have hA := aggMatrix_nonneg G i i'; have hm := maskEntry_nonneg m_t j r
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hm]
          exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg hA hm) (ha r)) (hrelu_le i' r)
            (abs_nonneg _) (mul_nonneg hA hm) :
          |aggMatrix G i i' * maskEntry m_t j r * a r * Δrelu i' r| ≤
            aggMatrix G i i' * maskEntry m_t j r * R)))).trans ((Finset.sum_le_sum fun i' _ ↦
        ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul]))
      rw [← Finset.sum_mul, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS i') (aggMatrix_nonneg G i i')) (by dsimp [R]; positivity)
    dsimp only [v]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
    dsimp only [R, C]; rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, div_eq_mul_inv]
    ring_nf; rw [inv_pow, Real.sq_sqrt hd1_pos.le]; ring
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ aggSquaredL11 G * C ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact (Finset.sum_le_sum fun i _ ↦ (sq_abs (v i)) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2).trans_eq
      (by simp_rw [mul_pow, ← Finset.sum_mul, sum_sq_sum_aggMatrix_eq])
  exact hsq.trans_eq (by dsimp only [C]; rw [mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]; ring)

/-- Euclidean norm bound on `localFlipResidual`: `‖I_2‖ ≤ (6 n rTraj / m) η ‖e‖`. -/
theorem norm_localFlipResidual_le_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ‖localFlipResidual G X y a η (m_seq t) j θ₀ θ rTraj‖ ≤ (6 * (Fintype.card V : ℝ) * rTraj /
      (m : ℝ)) * η * ‖y - subGcnPred G X a (m_seq t) j θ‖ := by
  by_cases hV : Nonempty V
  · have hrTraj := rTraj_nonneg_of_kernelGoodEvent hd₁ hgood t j
    have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
    have hbase := norm_weighted_relu_diff_sq_le G hd₁ X hxhat_le y ha hη (m_seq t) j θ
      (fun i' ↦ flipFinset (transformedFeature G X i') rTraj θ₀) _
      (flip_maskEntry_sum_le G X hgood t j)
    rw [← localFlipResidual_def] at hbase
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hbase.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aggSquaredL11_le G) (by positivity))
        (sq_nonneg _))).trans_eq (by field_simp [hd1_pos.ne']; ring))
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [Subsingleton.elim (localFlipResidual G X y a η (m_seq t) j θ₀ θ rTraj) 0]

/-- Cauchy–Schwarz bound on `|⟪y - \hat{y}^{(j)}_k, I_2⟫|` under `KernelGoodEvent`. -/
theorem abs_inner_localFlipResidual_le_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    |⟪y - subGcnPred G X a (m_seq t) j θ, localFlipResidual G X y a η (m_seq t) j θ₀ θ rTraj⟫_ℝ| ≤
      (6 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) * η *
      ‖y - subGcnPred G X a (m_seq t) j θ‖ ^ 2 := ((abs_real_inner_le_norm _ _).trans
  (mul_le_mul_of_nonneg_left (norm_localFlipResidual_le_of_kernelGoodEvent G hd₁ X hxhat_le y
    ha hη hgood t j θ) (norm_nonneg _))).trans_eq (by ring)

/-- Repaired squared step bound `‖\Delta y‖_2^2 ≤ 4 \eta^2 n \|\bar{A}^2\|_{1,1} \|e_k\|_2^2`. -/
theorem norm_sq_subGcnPred_step_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ‖subGcnPred G X a m_t j (fun r ↦ θ r - η • gistGrad G X y a m_t j θ r) -
      subGcnPred G X a m_t j θ‖ ^ 2 ≤ 4 * η ^ 2 * (Fintype.card V : ℝ) * aggSquaredL11 G *
      ‖y - subGcnPred G X a m_t j θ‖ ^ 2 := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hbase := norm_weighted_relu_diff_sq_le G hd₁ X hxhat_le y ha hη m_t j θ
    (fun _ ↦ Finset.univ) (d₁ : ℝ)
    fun _ ↦ (Finset.sum_le_sum fun r _ ↦ maskEntry_le_one m_t j r).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) (hbase.trans_eq (by rw [div_self hd1_pos.ne']; ring))
  congr 2; apply WithLp.ofLp_injective 2; ext i; change subGcnPred G X a m_t j _ i -
    subGcnPred G X a m_t j θ i = _
  rw [subGcnPred_apply, subGcnPred_apply, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-! ### 3. Local Contraction and Multi-Step Trajectory Convergence -/
/-- One-step local subnetwork loss contraction (`example_paper.tex:1525-1529`). -/
theorem gistLoss_step_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (hball : ∀ r, ‖θ r - θ₀ r‖ ≤ rTraj)
    (hball' : ∀ r, ‖(θ r - η • gistGrad G X y a (m_seq t) j θ r) - θ₀ r‖ ≤ rTraj)
    (hpert : 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤
      (isHermitian_gistKInf G m X).minEigenvalue / 2) (hrTraj_le : rTraj ≤
      (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V : ℝ)))
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ) *
      aggSquaredL11 G)) : gistLoss G X y a (m_seq t) j (fun r ↦ θ r - η • gistGrad G X y a
      (m_seq t) j θ r) ≤ (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) *
      gistLoss G X y a (m_seq t) j θ := by
  let θ' := fun r ↦ θ r - η • gistGrad G X y a (m_seq t) j θ r
  let e := y - subGcnPred G X a (m_seq t) j θ
  let lam0 := (isHermitian_gistKInf G m X).minEigenvalue
  let Δy := subGcnPred G X a (m_seq t) j θ' - subGcnPred G X a (m_seq t) j θ
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hagg_pos : 0 < aggSquaredL11 G := hn_pos.trans_le (aggSquaredL11_ge_card G)
  have hrTraj_div_m : 6 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤ lam0 / 16 :=
    ((mul_le_mul_of_nonneg_left ((div_le_self (rTraj_nonneg_of_kernelGoodEvent hd₁ hgood t j)
      (Nat.one_le_cast.mpr hm)).trans hrTraj_le) (by positivity : 0 ≤ 6 * (Fintype.card V : ℝ))
      ).trans_eq (by field_simp [hn_pos.ne']; ring)).trans_eq' (by ring)
  have hterm1 : (lam0 / 2) * ‖e‖ ^ 2 ≤ ⟪e, (gistKSub G X (m_seq t) j θ).toEuclideanLin e⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (minEigenvalue_gistKSub_ge_half_of_kernelGoodEvent G hd₁ X
      hxhat_le hgood t j hball hpert) (sq_nonneg _)).trans (by simpa only [RCLike.re_to_real]
      using (isHermitian_gistKSub G X (m_seq t) j θ).minEigenvalue_mul_norm_sq_le_re_inner e)
  have hterm2 : |⟪e, (gistKPerp G X (m_seq t) j θ₀ θ rTraj).toEuclideanLin e⟫_ℝ| ≤ (lam0 / 16) *
      ‖e‖ ^ 2 := ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((Matrix.l2_opNorm_mulVec _ e).trans (mul_le_mul_of_nonneg_right
      (l2_opNorm_gistKPerp_le_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j θ) (norm_nonneg e)))
    (norm_nonneg e))).trans ((mul_le_mul_of_nonneg_right hrTraj_div_m (sq_nonneg _)).trans_eq'
    (by ring))
  have hterm3 : |⟪e, localFlipResidual G X y a η (m_seq t) j θ₀ θ rTraj⟫_ℝ| ≤ (lam0 / 16) * η *
      ‖e‖ ^ 2 := (abs_inner_localFlipResidual_le_of_kernelGoodEvent G hd₁ X hxhat_le y
    (fun r ↦ (ha r).le) hη0 hgood t j θ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrTraj_div_m hη0) (sq_nonneg _))
  have hterm4 : ‖Δy‖ ^ 2 ≤ η * (lam0 / 4) * ‖e‖ ^ 2 := by
    have h4 : 4 * η * (Fintype.card V : ℝ) * aggSquaredL11 G ≤ lam0 / 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη
        (by norm_num : (0 : ℝ) ≤ 4)) hn_pos.le) (aggSquaredL11_nonneg G)).trans_eq (by
        dsimp only [lam0]; field_simp [hn_pos.ne', hagg_pos.ne']; ring)
    exact (norm_sq_subGcnPred_step_sub_le G hd₁ X hxhat_le y (fun r ↦ (ha r).le) hη0 (m_seq t)
      j θ).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hη0)
      (sq_nonneg _)).trans_eq' (by dsimp only [e]; ring))
  have hinner_decomp : ⟪e, Δy⟫_ℝ = η * ⟪e, (gistKSub G X (m_seq t) j θ).toEuclideanLin e⟫_ℝ -
      η * ⟪e, (gistKPerp G X (m_seq t) j θ₀ θ rTraj).toEuclideanLin e⟫_ℝ +
      ⟪e, localFlipResidual G X y a η (m_seq t) j θ₀ θ rTraj⟫_ℝ := by
    dsimp only [Δy]; rw [subGcnPred_step_eq G hd₁ X y ha η (m_seq t) j hball hball',
      inner_add_right, real_inner_smul_right, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
      inner_sub_right]; ring
  have hinner_lower : η * ((3 / 8 * lam0) * ‖e‖ ^ 2) ≤ ⟪e, Δy⟫_ℝ := by
    rw [hinner_decomp]; nlinarith [mul_le_mul_of_nonneg_left hterm1 hη0,
      mul_le_mul_of_nonneg_left (abs_le.mp hterm2).2 hη0, (abs_le.mp hterm3).1]
  rw [gistLoss_def, gistLoss_def, show y - subGcnPred G X a (m_seq t) j θ' = e - Δy by
    dsimp [e, Δy]; abel, norm_sub_sq_real]; change _ ≤ (1 - η * lam0 / 2) * ‖e‖ ^ 2; nlinarith

/-- Nonnegativity of `1 - η λ₀ / 2` under the step-size bound. -/
theorem one_sub_step_eig_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤
      (isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ) *
      aggSquaredL11 G)) : 0 ≤ 1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2 := by
  have hlam0_le : (isHermitian_gistKInf G m X).minEigenvalue ≤ 2 :=
    (minEigenvalue_gistKInf_le_two_div_m G hm X hxhat_ne hxhat_le).trans
      (div_le_self (by norm_num) (Nat.one_le_cast.mpr hm))
  have hn_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hagg_ge : (1 : ℝ) ≤ aggSquaredL11 G := hn_ge.trans (aggSquaredL11_ge_card G)
  nlinarith [(hη.trans ((div_le_div₀ (by norm_num) hlam0_le (by norm_num) (by
    nlinarith : (16 : ℝ) ≤ 16 * (Fintype.card V : ℝ) * aggSquaredL11 G)).trans_eq
    (by norm_num)) : η ≤ 1 / 8)]

/-- Upper bound `1 - η λ₀ / 2 ≤ 1` for `0 ≤ η`. -/
theorem one_sub_step_eig_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη0 : 0 ≤ η) : 1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤ 1 := by
  nlinarith [(isHermitian_gistKInf G m X).posSemidef_iff_minEigenvalue_nonneg.mp
    (posSemidef_gistKInf G m X)]

/-- Repaired Lemma 2 (`\label{local_converge}`): trajectory displacement, ball, and loss decay. -/
theorem gistLocalTrajectory_converge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η) {s₀ rTraj : ℝ}
    {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) (ζ : ℕ) (hpert : 4 * (Fintype.card V : ℝ) * s₀ +
      12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      2) (hrTraj_le : rTraj ≤ (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V :
      ℝ))) (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ) *
      aggSquaredL11 G)) (hbudget : ∀ r : Fin d₁, ‖θ_init r - θ₀ r‖ + 2 * η * (ζ : ℝ) * Real.sqrt
      ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖y - subGcnPred G X a (m_seq t) j θ_init‖ ≤ rTraj) :
    ∀ k : ℕ, k ≤ ζ → (∀ r : Fin d₁, ‖gistLocalTrajectory G X y a η (m_seq t) j θ_init k r -
      θ_init r‖ ≤ 2 * η * (k : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖y - subGcnPred
      G X a (m_seq t) j θ_init‖) ∧ (∀ r : Fin d₁, ‖gistLocalTrajectory G X y a η (m_seq t) j
      θ_init k r - θ₀ r‖ ≤ rTraj) ∧ gistLoss G X y a (m_seq t) j (gistLocalTrajectory G X y a η
      (m_seq t) j θ_init k) ≤ (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ k *
      gistLoss G X y a (m_seq t) j θ_init ∧ (k < ζ → gistLoss G X y a (m_seq t) j
      (gistLocalTrajectory G X y a η (m_seq t) j θ_init (k + 1)) ≤ (1 - η * (isHermitian_gistKInf
      G m X).minEigenvalue / 2) * gistLoss G X y a (m_seq t) j (gistLocalTrajectory G X y a η
      (m_seq t) j θ_init k)) := by
  let q := 1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2
  let θ := gistLocalTrajectory G X y a η (m_seq t) j θ_init
  let e0 := y - subGcnPred G X a (m_seq t) j θ_init
  have hq0 := one_sub_step_eig_nonneg G hm X hxhat_ne hxhat_le hη0 hη
  have hq1 : q ≤ 1 := by
    dsimp [q]; nlinarith [minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne]
  have hmain : ∀ k ≤ ζ, (∀ r, ‖θ k r - θ_init r‖ ≤ 2 * η * (k : ℝ) * Real.sqrt
      ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖e0‖) ∧ (∀ r, ‖θ k r - θ₀ r‖ ≤ rTraj) ∧
      gistLoss G X y a (m_seq t) j (θ k) ≤ q ^ k * gistLoss G X y a (m_seq t) j θ_init := by
    intro k hk; induction k with
    | zero => refine ⟨fun _ ↦ by simp [θ, gistLocalTrajectory_zero], fun r ↦ by
        dsimp only [θ]; rw [gistLocalTrajectory_zero]; linarith [hbudget r,
          (by positivity : 0 ≤ 2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / d₁) * ‖e0‖)],
        by simp [θ, gistLocalTrajectory_zero]⟩
    | succ k ih =>
      obtain ⟨ih_disp, ih_ball, ih_loss⟩ := ih (Nat.le_of_succ_le hk)
      have hres_le : ‖y - subGcnPred G X a (m_seq t) j (θ k)‖ ≤ ‖e0‖ := by
        rw [gistLoss_def, gistLoss_def] at ih_loss
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
          (ih_loss.trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq0 hq1)))
      have hdisp (r) : ‖θ (k + 1) r - θ_init r‖ ≤ 2 * η * ((k + 1 : ℕ) : ℝ) * Real.sqrt
          ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖e0‖ := by
        have hstep := (norm_gistLocalTrajectory_step_sub_le G X hxhat_le y (fun s ↦ (ha s).le)
          hη0 (m_seq t) j θ_init k r).trans (mul_le_mul_of_nonneg_left hres_le (by positivity))
        rw [Nat.cast_succ]; linarith [ih_disp r, norm_sub_le_norm_sub_add_norm_sub (θ (k + 1) r)
          (θ k r) (θ_init r)]
      have hball' (r) : ‖θ (k + 1) r - θ₀ r‖ ≤ rTraj := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (θ (k + 1) r) (θ_init r) (θ₀ r)
        have hkz : 2 * η * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / d₁) * ‖e0‖ ≤
          2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / d₁) * ‖e0‖ := by gcongr
        linarith [hdisp r, hbudget r, htri, hkz]
      have hstep_loss := gistLoss_step_le G hd₁ hm X hxhat_le y ha hη0 hgood t j (θ k) ih_ball
        (by simpa only [θ, gistLocalTrajectory_succ] using hball') hpert hrTraj_le hη
      rw [show (fun r ↦ θ k r - η • gistGrad G X y a (m_seq t) j (θ k) r) = θ (k + 1) from
        (gistLocalTrajectory_succ ..).symm] at hstep_loss
      exact ⟨hdisp, hball', (hstep_loss.trans (mul_le_mul_of_nonneg_left ih_loss hq0)).trans_eq
        (by rw [pow_succ']; ring)⟩
  intro k hk; obtain ⟨h1, h2, h3⟩ := hmain k hk; refine ⟨h1, h2, h3, fun hklt ↦ ?_⟩
  simpa only [θ, gistLocalTrajectory_succ] using gistLoss_step_le G hd₁ hm X hxhat_le y ha hη0
    hgood t j (θ k) h2 (by simpa only [θ, gistLocalTrajectory_succ] using (hmain (k + 1)
    hklt).2.1) hpert hrTraj_le hη

/-! ### 4. One-Step NTK Duhamel Operator and Residual Bound -/
/-- One-step infinite-width NTK Duhamel contraction matrix `I - \eta G^\infty`. -/
def duhamelMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    Matrix V V ℝ := (1 : Matrix V V ℝ) - η • gistKInf G m X
/-- Definitional expansion of `duhamelMatrix`. -/
theorem duhamelMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    duhamelMatrix G m X η = (1 : Matrix V V ℝ) - η • gistKInf G m X := by rfl

/-- PSD and operator-norm contraction bound `‖I - \eta G^\infty‖ ≤ 1 - \eta \lambda_0`. -/
theorem norm_duhamelMatrix_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤
      (isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ) *
      aggSquaredL11 G)) : (duhamelMatrix G m X η).PosSemidef ∧ ‖duhamelMatrix G m X η‖ ≤ 1 -
      η * (isHermitian_gistKInf G m X).minEigenvalue ∧ ∀ v : EuclideanSpace ℝ V,
      ‖(duhamelMatrix G m X η).toEuclideanLin v‖ ≤ (1 - η * (isHermitian_gistKInf G m
        X).minEigenvalue) * ‖v‖ := by
  let D := duhamelMatrix G m X η
  have hK := isHermitian_gistKInf G m X; let lam0 := hK.minEigenvalue
  have hD_herm : D.IsHermitian := by
    dsimp [D]; rw [Matrix.IsHermitian, duhamelMatrix_def, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial, hK.eq]
  have hlam0_nn : 0 ≤ lam0 :=
    hK.posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_gistKInf G m X)
  have hlamMax_nn : 0 ≤ hK.maxEigenvalue := hlam0_nn.trans hK.minEigenvalue_le_maxEigenvalue
  have hη_max_le : η * hK.maxEigenvalue ≤ 1 := by
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hagg_ge := aggSquaredL11_ge_card G
    have hlam0_le := minEigenvalue_gistKInf_le_two_div_m G hm X hxhat_ne hxhat_le
    have hlamMax_le : hK.maxEigenvalue ≤ 2 * (Fintype.card V : ℝ) / m := by
      obtain ⟨i, hi⟩ := hK.isGreatest_range_eigenvalues_maxEigenvalue.1
      have hle : hK.maxEigenvalue ≤ (gistKInf G m X).trace := by
        rw [hK.trace_eq_sum_eigenvalues, ← hi]
        exact Finset.single_le_sum (fun j _ ↦ (posSemidef_gistKInf G m X).eigenvalues_nonneg j)
          (Finset.mem_univ i)
      exact ((hle.trans (trace_gistKInf_le_four_mul_trace_hInf G m X)).trans
        (mul_le_mul_of_nonneg_left (hInf_trace_le G m X hxhat_ne hxhat_le)
          (by norm_num))).trans_eq (by field_simp [hm_pos.ne']; ring)
    have : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hm)
    exact ((mul_le_mul hη hlamMax_le hlamMax_nn (div_nonneg hlam0_nn (mul_nonneg (mul_nonneg
      (by norm_num) hn_pos.le) (aggSquaredL11_nonneg G)))).trans (by gcongr : _ ≤ ((2 / (m : ℝ))
      / (16 * (Fintype.card V : ℝ) * (Fintype.card V : ℝ))) * (2 * (Fintype.card V : ℝ) /
      (m : ℝ)))).trans ((div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ 4 * (Fintype.card V : ℝ) *
      (m : ℝ) ^ 2) (by positivity)).trans_eq' (by field_simp [hn_pos.ne', hm_pos.ne']; ring))
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun v ↦ by
    dsimp [D]; rw [star_trivial, duhamelMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hK.dotProduct_le_maxEigenvalue_mul v) hη0,
      (dotProduct_self_star_nonneg v).trans_eq (by rw [star_trivial])]
  have hD_norm : ‖D‖ ≤ 1 - η * lam0 := by
    rw [Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue hD_psd]
    obtain ⟨i, hi⟩ := hD_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : EuclideanSpace ℝ V := hD_herm.eigenvectorBasis i
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      rw [← show ⟪u, u⟫_ℝ = u.ofLp ⬝ᵥ u.ofLp by rw [EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm], real_inner_self_eq_norm_sq,
        hD_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hDu : D *ᵥ u.ofLp = hD_herm.maxEigenvalue • u.ofLp := by
      simpa [u, hi] using hD_herm.mulVec_eigenvectorBasis i
    rw [← show u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) = hD_herm.maxEigenvalue from by rw [hDu, dotProduct_smul,
        smul_eq_mul, hu_dot, mul_one], show D = (1 : Matrix V V ℝ) - η • gistKInf G m X from
      duhamelMatrix_def G m X η, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot]
    have hmin := hK.minEigenvalue_mul_dotProduct_le u.ofLp
    rw [hu_dot, mul_one] at hmin; nlinarith
  exact ⟨hD_psd, hD_norm, fun v ↦
    (Matrix.l2_opNorm_mulVec D v).trans (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg v))⟩

/-- One-step NTK Duhamel residual bound along a local trajectory. -/
theorem norm_duhamel_step_residual_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η) {s₀ rTraj : ℝ}
    {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) (ζ : ℕ) (hpert : 4 * (Fintype.card V : ℝ) * s₀
      + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤ (isHermitian_gistKInf G m X).minEigenvalue
      / 2) (hrTraj_le : rTraj ≤ (isHermitian_gistKInf G m X).minEigenvalue / (96 *
      (Fintype.card V : ℝ))) (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue / (16 *
      (Fintype.card V : ℝ) * aggSquaredL11 G)) (hbudget : ∀ r : Fin d₁, ‖θ_init r - θ₀ r‖ + 2 *
      η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖y - subGcnPred G X a (m_seq t)
      j θ_init‖ ≤ rTraj) {k : ℕ} (hk : k < ζ) :
    ‖(y - subGcnPred G X a (m_seq t) j (gistLocalTrajectory G X y a η (m_seq t) j θ_init
      (k + 1))) - (duhamelMatrix G m X η).toEuclideanLin (y - subGcnPred G X a (m_seq t) j
      (gistLocalTrajectory G X y a η (m_seq t) j θ_init k))‖ ≤ η * (4 * (Fintype.card V : ℝ) *
      s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) * ‖y - subGcnPred G X a (m_seq t) j
      (gistLocalTrajectory G X y a η (m_seq t) j θ_init k)‖ := by
  have hconv := gistLocalTrajectory_converge G hd₁ hm X hagg hnp hxhat_ne hxhat_le y ha hη0 hgood
    t j θ_init ζ hpert hrTraj_le hη hbudget
  let θ := gistLocalTrajectory G X y a η (m_seq t) j θ_init
  let ek := y - subGcnPred G X a (m_seq t) j (θ k); let Gsub := gistKSub G X (m_seq t) j (θ k)
  let Gperp := gistKPerp G X (m_seq t) j θ₀ (θ k) rTraj; have hball_k := (hconv k hk.le).2.1
  let I2 := localFlipResidual G X y a η (m_seq t) j θ₀ (θ k) rTraj
  have hy1 : subGcnPred G X a (m_seq t) j (θ (k + 1)) - subGcnPred G X a (m_seq t) j (θ k) =
      η • (Gsub - Gperp).toEuclideanLin ek + I2 := by
    simpa only [θ, gistLocalTrajectory_succ] using subGcnPred_step_eq G hd₁ X y ha η (m_seq t) j
      hball_k (by simpa only [θ, gistLocalTrajectory_succ] using (hconv (k + 1) hk).2.1)
  have hres_eq : (y - subGcnPred G X a (m_seq t) j (θ (k + 1))) - (duhamelMatrix G m X
      η).toEuclideanLin ek = -(η • (Gsub - gistKInf G m X).toEuclideanLin ek) +
      η • Gperp.toEuclideanLin ek - I2 := by
    rw [show y - subGcnPred G X a (m_seq t) j (θ (k + 1)) = ek - (subGcnPred G X a (m_seq t) j
        (θ (k + 1)) - subGcnPred G X a (m_seq t) j (θ k)) by dsimp [ek]; abel,
      hy1, duhamelMatrix_def]
    simp_rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, (WithLp.ofLp_injective 2
      (by simp [Matrix.toEuclideanLin]) : (1 : Matrix V V ℝ).toEuclideanLin ek = ek),
      map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_sub]; abel
  have hmul (M : Matrix V V ℝ) {B : ℝ} (hM : ‖M‖ ≤ B) : ‖η • M.toEuclideanLin ek‖ ≤ η * B *
      ‖ek‖ := by
    rw [norm_smul, Real.norm_of_nonneg hη0]; exact (mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mulVec M ek).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
      hη0).trans_eq (by ring)
  change ‖(y - subGcnPred G X a (m_seq t) j (θ (k + 1))) -
    (duhamelMatrix G m X η).toEuclideanLin ek‖ ≤ η * (4 * (Fintype.card V : ℝ) * s₀ +
    24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) * ‖ek‖
  rw [hres_eq]; exact (((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ((norm_neg _).trans_le (hmul _
      (l2_opNorm_gistKSub_sub_gistKInf_le_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j
      hball_k))) (hmul Gperp (l2_opNorm_gistKPerp_le_of_kernelGoodEvent G hd₁ X hxhat_le
      hgood t j (θ k)))) (norm_localFlipResidual_le_of_kernelGoodEvent G hd₁ X hxhat_le y
      (fun r ↦ (ha r).le) hη0 hgood t j (θ k)))).trans_eq (by ring)

end Papers.arxiv_2102_10424
end

