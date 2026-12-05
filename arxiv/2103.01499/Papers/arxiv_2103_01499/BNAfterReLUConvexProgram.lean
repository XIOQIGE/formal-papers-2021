module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01499.BNAfterReLUClosedForm
public import Papers.arxiv_2103_01499.HyperplaneArrangements

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Batch Normalization After ReLU: Convex Program and Cone Counterexample

Formalization of the exact finite-dimensional conic convex program for two-layer scalar-output
ReLU networks with full-batch Batch Normalization applied after ReLU (`BN((X w_j)_+)`):
- closedness of linear images of finite polyhedral cones (`isClosed_linearImage_halfspaceInter`),
- the exact repaired finite-dimensional conic convex program over `BNAfterCone`, specialized
  both to `weakArrangements X` (unconditional) and `strictArrangements X` (`HasNonzeroRows X`),
- a `3 × 3` invertible counterexample refuting the literal `(2 D_i - I_n) X V_i Σ_i⁻¹ q_i ≥ 0`
  cone formulation, and a joint intended-domain witness.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022),
Appendix G (lines 1678–1697, 1732–1741): Theorem G.1.
See `README.md#formalization-notes` for the cone-constraint repair.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 0. Internal Linear-Algebra and Augmented-Vector Helpers -/

private lemma toEuclideanLin_mul_apply {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_transpose_mul_self {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : Aᵀ * A = 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖A.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin m) (Fin m) ℝ) x
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hA] using h1
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

private def mkAugVec {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (Fin.lastCases a fun k ↦ q.ofLp k)

@[simp] private lemma mkAugVec_castSucc {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ)
    (k : Fin r) : (mkAugVec q a).ofLp k.castSucc = q.ofLp k := by simp [mkAugVec]

@[simp] private lemma mkAugVec_last {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (mkAugVec q a).ofLp (Fin.last r) = a := by simp [mkAugVec]

private lemma norm_mkAugVec_sq {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    ‖mkAugVec q a‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma toEuclideanLin_augmentedU_mkAugVec {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (augmentedU U).toEuclideanLin (mkAugVec q a) = U.toEuclideanLin q + a • unitOnesVec n := by
  ext i; change ((augmentedU U).mulVec (mkAugVec q a).ofLp) i =
    (U.mulVec q.ofLp) i + a * (unitOnesVec n).ofLp i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedU_castSucc,
    augmentedU_last, mkAugVec_castSucc, mkAugVec_last, unitOnesVec_ofLp_apply]
  ring

private lemma mkAugVec_init_last {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) :
    mkAugVec (WithLp.toLp 2 (Fin.init s.ofLp)) (s.ofLp (Fin.last r)) = s := by
  ext p; refine Fin.lastCases (by simp) (fun k ↦ by simp [Fin.init]) p

/-! ### 1. Closedness of Polyhedral Cone Linear Images and `BNAfterCone` -/

/-- The image of a finite intersection of closed linear halfspaces `{w | ∀ j, 0 ≤ f j w}` under
a linear map `L : E →ₗ[ℝ] H` from a finite-dimensional normed space `E` into a normed space `H` is
closed. -/
theorem isClosed_linearImage_halfspaceInter {E H : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Fin m → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] H) :
    IsClosed (L '' {w : E | ∀ j : Fin m, 0 ≤ f j w}) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set E := {w : E | ∀ j : Fin m, 0 ≤ f j w}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ j : Fin m, {w | 0 ≤ f j w} from by ext; simp [K]]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (f j).continuous_of_finiteDimensional
  have hK_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {w : E}, w ∈ K → c • w ∈ K := fun hc w hw j ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_nonneg hc (hw j)
  refine IsSeqClosed.isClosed fun z_seq z hz_mem hz_lim ↦ ?_
  have hex_min : ∀ k : ℕ, ∃ w_k : E,
      w_k ∈ K ∧ L w_k = z_seq k ∧ ∀ w : E, w ∈ K → L w = z_seq k → ‖w_k‖ ≤ ‖w‖ := fun k ↦ by
    obtain ⟨a_k, ha_kK, ha_kL⟩ := hz_mem k
    let F_k : Set E := {w : E | w ∈ K ∧ L w = z_seq k}
    have hFk_cpt : IsCompact (F_k ∩ Metric.closedBall 0 ‖a_k‖) :=
      (isCompact_closedBall (0 : E) ‖a_k‖).inter_left
        (hK_closed.inter (isClosed_eq L.continuous_of_finiteDimensional continuous_const))
    obtain ⟨w_k, hw_k_mem, hw_k_min⟩ := hFk_cpt.exists_isMinOn
      ⟨a_k, ⟨ha_kK, ha_kL⟩, by simp only [Metric.mem_closedBall, dist_zero_right, le_rfl]⟩
      continuous_norm.continuousOn
    refine ⟨w_k, hw_k_mem.1.1, hw_k_mem.1.2, fun w hwK hwL ↦ ?_⟩
    by_cases hwb : ‖w‖ ≤ ‖a_k‖
    · exact isMinOn_iff.mp hw_k_min w ⟨⟨hwK, hwL⟩, by simpa [Metric.mem_closedBall] using hwb⟩
    · have hwk : ‖w_k‖ ≤ ‖a_k‖ := by simpa [Metric.mem_closedBall] using hw_k_mem.2
      exact hwk.trans (not_le.mp hwb).le
  choose w hwK hwL hwmin using hex_min
  by_cases hbdd : ∃ R : ℝ, ∀ k : ℕ, ‖w k‖ ≤ R
  · obtain ⟨R, hR⟩ := hbdd
    obtain ⟨wStar, _, φ, hφ, hw_lim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq
      fun k ↦ by simpa [Metric.mem_closedBall] using hR k
    exact ⟨wStar, hK_closed.mem_of_tendsto hw_lim (Filter.Eventually.of_forall fun m ↦ hwK (φ m)),
      tendsto_nhds_unique (L.continuous_of_finiteDimensional.continuousAt.tendsto.comp hw_lim)
        ((hz_lim.comp hφ.tendsto_atTop).congr fun m ↦ (hwL (φ m)).symm)⟩
  · exfalso; push Not at hbdd
    let idx : ℕ → ℕ := fun m ↦ (hbdd ((m : ℝ) + 1)).choose
    have hidx : ∀ m : ℕ, (m : ℝ) + 1 < ‖w (idx m)‖ := fun m ↦ (hbdd ((m : ℝ) + 1)).choose_spec
    have hw_pos : ∀ m : ℕ, 0 < ‖w (idx m)‖ := fun m ↦ lt_trans (by positivity) (hidx m)
    let u_seq : ℕ → E := fun m ↦ ‖w (idx m)‖⁻¹ • w (idx m)
    obtain ⟨u, hu_mem, ψ, hψ, hu_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
      (x := u_seq) fun m ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (hw_pos m).le), inv_mul_cancel₀ (hw_pos m).ne']
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
    have hu_in_K : u ∈ K := hK_closed.mem_of_tendsto hu_lim (Filter.Eventually.of_forall
      fun j ↦ hK_smul (inv_nonneg.mpr (hw_pos (ψ j)).le) (hwK (idx (ψ j))))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim 1 zero_lt_one
    let C := max (‖z‖ + 1)
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦ ‖z_seq k‖)
    have hC : 0 ≤ C ∧ ∀ k : ℕ, ‖z_seq k‖ ≤ C := ⟨le_max_of_le_left (by positivity), fun k ↦ by
      by_cases hk : k < N
      · exact le_max_of_le_right
          (Finset.le_sup' (fun j ↦ ‖z_seq j‖) (Finset.mem_range.mpr (by omega)))
      · have hd := hN k (not_lt.mp hk); rw [dist_eq_norm] at hd
        have htri := norm_add_le (z_seq k - z) z
        rw [sub_add_cancel] at htri
        exact le_max_of_le_left (by linarith)⟩
    have hLu_zero : L u = 0 := norm_eq_zero.mp <| tendsto_nhds_unique
      (L.continuous_of_finiteDimensional.continuousAt.tendsto.comp hu_lim).norm <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by
        have hle : (j : ℝ) + 1 ≤ (ψ j : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (hψ.id_le j)
        have hgt : (j : ℝ) + 1 < ‖w (idx (ψ j))‖ := hle.trans_lt (hidx (ψ j))
        change ‖L (‖w (idx (ψ j))‖⁻¹ • w (idx (ψ j)))‖ ≤ C / ((j : ℝ) + 1)
        rw [map_smul, hwL, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (hw_pos (ψ j)).le), inv_mul_eq_div]
        exact div_le_div₀ hC.1 (hC.2 _) (by positivity) hgt.le)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hdist_ev : ∀ᶠ j in Filter.atTop, ‖u_seq (ψ j) - u‖ < 1 / 2 := by
      simpa only [dist_eq_norm, Function.comp_apply] using
        Metric.tendsto_nhds.mp hu_lim (1 / 2) (by norm_num)
    have hf_ev : ∀ᶠ j in Filter.atTop,
        ∀ i : Fin m, 0 < f i u → (1 / 2 : ℝ) * f i u ≤ f i (u_seq (ψ j)) := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases hfi : 0 < f i u
      · exact (((f i).continuous_of_finiteDimensional.continuousAt.tendsto.comp
          hu_lim).eventually_const_lt (by linarith : (1 / 2 : ℝ) * f i u < f i u)).mono
          fun _ hj _ ↦ hj.le
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hfi
    obtain ⟨j, hj_dist, hj_f⟩ := (hdist_ev.and hf_ev).exists
    set N₀ := idx (ψ j); let w' : E := w N₀ - (‖w N₀‖ / 2) • u
    have hw'K : w' ∈ K := fun i ↦ by
      dsimp only [w']; rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
      rcases (hu_in_K i).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]; exact hwK N₀ i
      · have h1 := hj_f i hpos; dsimp only [u_seq] at h1; rw [map_smul, smul_eq_mul] at h1
        have hm := mul_le_mul_of_nonneg_left h1 (hw_pos (ψ j)).le
        have hm2 : ‖w N₀‖ * ((1 / 2 : ℝ) * f i u) ≤ ‖w N₀‖ * (‖w N₀‖⁻¹ * f i (w N₀)) := hm
        rw [← mul_assoc ‖w N₀‖ ‖w N₀‖⁻¹, mul_inv_cancel₀ (hw_pos (ψ j)).ne', one_mul] at hm2
        calc ‖w N₀‖ / 2 * f i u = ‖w N₀‖ * ((1 / 2 : ℝ) * f i u) := by ring
          _ ≤ f i (w N₀) := hm2
    have hw'_lt : ‖w'‖ < ‖w N₀‖ := by
      have hw'_eq : w' = ‖w N₀‖ • ((u_seq (ψ j) - u) + (1 / 2 : ℝ) • u) := by
        have hrec : ‖w N₀‖ • u_seq (ψ j) = w N₀ := by
          dsimp only [u_seq]; rw [smul_smul, mul_inv_cancel₀ (hw_pos (ψ j)).ne', one_smul]
        calc w' = ‖w N₀‖ • u_seq (ψ j) - (‖w N₀‖ / 2) • u := by rw [hrec]
          _ = ‖w N₀‖ • ((u_seq (ψ j) - u) + (1 / 2 : ℝ) • u) := by
              rw [smul_add, smul_sub, smul_smul]; module
      rw [hw'_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_pos (ψ j)).le]
      have htri := norm_add_le (u_seq (ψ j) - u) ((1 / 2 : ℝ) • u)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hu_norm, mul_one] at htri
      exact mul_lt_of_lt_one_right (hw_pos (ψ j)) (by linarith)
    exact absurd (hwmin N₀ w' hw'K (by
      dsimp [w']; rw [map_sub, map_smul, hLu_zero, smul_zero, sub_zero, hwL])) (not_le_of_gt hw'_lt)

/-- Projection dropping the final coordinate of `s ∈ ℝ^{r+1}` (`s ↦ s_{1:r}`). -/
def initVec {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (Fin.init s.ofLp)

lemma initVec_def {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) :
    initVec s = WithLp.toLp 2 (Fin.init s.ofLp) := by rfl

@[simp] lemma initVec_ofLp_apply {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) (k : Fin r) :
    (initVec s).ofLp k = s.ofLp k.castSucc := by rfl

@[simp] private lemma initVec_mkAugVec {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    initVec (mkAugVec q a) = q := by ext k; simp

private def initVecLin (r : ℕ) :
    EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun := initVec
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Conic feasibility for BN-after-ReLU blocks: `s ∈ ℝ^{r_S + 1}` satisfies `BNAfterCone X S D_S s`
when its first `r_S` coordinates lie in the whitened linear image `(Σ_S V_Sᵀ) w` of a vector
`w ∈ ℝ^d` in the sign cone `(2 D(S) - I_n) X w ≥ 0`. -/
def BNAfterCone {n d r_S : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (D_S : Matrix.CompactSVD n d r_S) (s : EuclideanSpace ℝ (Fin (r_S + 1))) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin d), InSignCone S (X.toEuclideanLin w) ∧
    initVec s = (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w

lemma bnAfterCone_def {n d r_S : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (D_S : Matrix.CompactSVD n d r_S) (s : EuclideanSpace ℝ (Fin (r_S + 1))) :
    BNAfterCone X S D_S s ↔
      ∃ w : EuclideanSpace ℝ (Fin d), InSignCone S (X.toEuclideanLin w) ∧
        initVec s = (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w := by rfl

@[simp] theorem bnAfterCone_zero {n d r_S : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (S : Finset (Fin n)) (D_S : Matrix.CompactSVD n d r_S) : BNAfterCone X S D_S 0 :=
  ⟨0, by simp, by ext k; simp⟩

/-- `BNAfterCone` is closed under vector addition. -/
theorem BNAfterCone.add {n d r_S : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} {S : Finset (Fin n)}
    {D_S : Matrix.CompactSVD n d r_S} {s₁ s₂ : EuclideanSpace ℝ (Fin (r_S + 1))}
    (h₁ : BNAfterCone X S D_S s₁) (h₂ : BNAfterCone X S D_S s₂) :
    BNAfterCone X S D_S (s₁ + s₂) := by
  obtain ⟨w₁, hw₁, hs₁⟩ := h₁; obtain ⟨w₂, hw₂, hs₂⟩ := h₂
  exact ⟨w₁ + w₂, by rw [map_add]; exact hw₁.add hw₂,
    by rw [map_add, ← hs₁, ← hs₂]; ext k; simp⟩

/-- `BNAfterCone` is closed under nonnegative scalar multiplication. -/
theorem BNAfterCone.smul {n d r_S : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} {S : Finset (Fin n)}
    {D_S : Matrix.CompactSVD n d r_S} {c : ℝ} (hc : 0 ≤ c)
    {s : EuclideanSpace ℝ (Fin (r_S + 1))} (hs : BNAfterCone X S D_S s) :
    BNAfterCone X S D_S (c • s) := by
  obtain ⟨w, hw, hEq⟩ := hs
  exact ⟨c • w, by rw [map_smul]; exact hw.smul hc, by rw [map_smul, ← hEq]; ext k; simp⟩

/-- `BNAfterCone X S D_S` defines a convex cone in `ℝ^{r_S + 1}`. -/
theorem convex_bnAfterCone {n d r_S : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (D_S : Matrix.CompactSVD n d r_S) :
    Convex ℝ {s : EuclideanSpace ℝ (Fin (r_S + 1)) | BNAfterCone X S D_S s} :=
  fun _ hx _ hy _ _ ha hb _ ↦ (hx.smul ha).add (hy.smul hb)

/-- `BNAfterCone X S D_S` is a closed subset of `EuclideanSpace ℝ (Fin (r_S + 1))`. -/
theorem isClosed_bnAfterCone {n d r_S : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (D_S : Matrix.CompactSVD n d r_S) :
    IsClosed {s : EuclideanSpace ℝ (Fin (r_S + 1)) | BNAfterCone X S D_S s} := by
  let f : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun w ↦ (if i ∈ S then (1 : ℝ) else -1) * (X.toEuclideanLin w).ofLp i
      map_add' := fun u v ↦ by simp [map_add, mul_add]
      map_smul' := fun c u ↦ by simp [map_smul] }
  let L := (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin
  have heq : {s : EuclideanSpace ℝ (Fin (r_S + 1)) | BNAfterCone X S D_S s} =
      initVecLin r_S ⁻¹' (L '' {w | ∀ i : Fin n, 0 ≤ f i w}) := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, bnAfterCone_def]
    have hc : ∀ w, InSignCone S (X.toEuclideanLin w) ↔ ∀ i : Fin n, 0 ≤ f i w := fun w ↦ by
      rw [inSignCone_iff]; refine forall_congr' fun i ↦ ?_; dsimp only [f]
      by_cases hi : i ∈ S <;> simp [hi]
    exact ⟨fun ⟨w, hw, hs⟩ ↦ ⟨w, (hc w).mp hw, hs.symm⟩,
      fun ⟨w, hw, hs⟩ ↦ ⟨w, (hc w).mpr hw, hs.symm⟩⟩
  rw [heq]; exact (isClosed_linearImage_halfspaceInter f L).preimage
    (initVecLin r_S).continuous_of_finiteDimensional

/-! ### 2. Repaired Finite-Dimensional Convex Program (`theo:twolayer_bnafter_convexprogram`) -/

/-- Canonical enumeration of a finite arrangement family `𝒜 : Finset (Finset (Fin n))`. -/
def bnAfterArrEnum {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (i : Fin 𝒜.card) : Finset (Fin n) :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜)).symm i).1

lemma bnAfterArrEnum_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (i : Fin 𝒜.card) :
    bnAfterArrEnum 𝒜 i = ((Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜)).symm i).1 := by rfl

/-- Every enumerated arrangement lies in `𝒜`. -/
theorem bnAfterArrEnum_mem {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (i : Fin 𝒜.card) :
    bnAfterArrEnum 𝒜 i ∈ 𝒜 :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜)).symm i).2

/-- Every element of `𝒜` is realized by `bnAfterArrEnum 𝒜` at some index. -/
theorem exists_bnAfterArrEnum_eq {n : ℕ} (𝒜 : Finset (Finset (Fin n))) {S : Finset (Fin n)}
    (hS : S ∈ 𝒜) : ∃ i : Fin 𝒜.card, bnAfterArrEnum 𝒜 i = S := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜)
  exact ⟨e ⟨S, hS⟩, by rw [bnAfterArrEnum_def]; exact congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- Conic group-lasso convex program objective for two-layer scalar BN-after-ReLU networks. -/
def bnAfterConvexProgramObj {n d : ℕ} (𝒜 : Finset (Finset (Fin n))) {r : Finset (Fin n) → ℕ}
    (D : ∀ S, Matrix.CompactSVD n d (r S)) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1))) : ℝ :=
  groupLassoObj y β (fun i ↦ (augmentedU (D (bnAfterArrEnum 𝒜 i)).U).toEuclideanLin) s s'

lemma bnAfterConvexProgramObj_def {n d : ℕ} (𝒜 : Finset (Finset (Fin n)))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1))) :
    bnAfterConvexProgramObj 𝒜 D y β s s' =
      groupLassoObj y β (fun i ↦ (augmentedU (D (bnAfterArrEnum 𝒜 i)).U).toEuclideanLin) s s' :=
  by rfl

/-- Nonnegativity of `bnAfterConvexProgramObj` when `0 ≤ β`. -/
theorem bnAfterConvexProgramObj_nonneg {n d : ℕ} (𝒜 : Finset (Finset (Fin n)))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1))) :
    0 ≤ bnAfterConvexProgramObj 𝒜 D y β s s' := by
  rw [bnAfterConvexProgramObj_def, groupLassoObj_def]
  have hsum : 0 ≤ ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  positivity

/-- Optimal value of the finite-dimensional BN-after-ReLU conic convex program. -/
def bnAfterConvexProgramVal {n d : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (X : Matrix (Fin n) (Fin d) ℝ) {r : Finset (Fin n) → ℕ}
    (D : ∀ S, Matrix.CompactSVD n d (r S)) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ s s' :
      (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
    (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
      BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) ∧
    val = bnAfterConvexProgramObj 𝒜 D y β s s'}

lemma bnAfterConvexProgramVal_def {n d : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (X : Matrix (Fin n) (Fin d) ℝ) {r : Finset (Fin n) → ℕ}
    (D : ∀ S, Matrix.CompactSVD n d (r S)) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    bnAfterConvexProgramVal 𝒜 X D y β = sInf {val : ℝ | ∃ s s' :
        (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
      (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
        BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) ∧
      val = bnAfterConvexProgramObj 𝒜 D y β s s'} := by rfl

/-- Any BN-after-ReLU neuron `BN_{γ,α}((X w)_+)` with `γ² + α² = 1` and `InSignCone S (X w)`
is represented up to sign `sgn ∈ {1, -1}` by a vector `s' ∈ BNAfterCone X S D_S` of norm at most
`1` under `(augmentedU D_S.U).toEuclideanLin`. -/
theorem exists_bnAfterCone_eq_batchNormVec {n d r_S : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {S : Finset (Fin n)} {D_S : Matrix.CompactSVD n d r_S}
    (hD : Matrix.IsPosCompactSVD D_S.U D_S.s D_S.V (centerMat (signDiag S * X)))
    (w : EuclideanSpace ℝ (Fin d))
    (hw : InSignCone S (X.toEuclideanLin w)) {γ α : ℝ} (hunit : γ ^ 2 + α ^ 2 = 1) :
    ∃ (sgn : ℝ) (s' : EuclideanSpace ℝ (Fin (r_S + 1))),
      (sgn = 1 ∨ sgn = -1) ∧ ‖s'‖ ≤ 1 ∧ BNAfterCone X S D_S s' ∧
      (augmentedU D_S.U).toEuclideanLin s' =
        sgn • batchNormVec (reluVec (X.toEuclideanLin w)) γ α := by
  let sgn : ℝ := if 0 ≤ γ then 1 else -1; let γ' := sgn * γ; let α' := sgn * α
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  have hγ'_nn : 0 ≤ γ' := by dsimp only [γ', sgn]; split_ifs with h <;> linarith
  have hunit' : γ' ^ 2 + α' ^ 2 = 1 := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> simp [h]
    dsimp only [γ', α']; rw [mul_pow, mul_pow, ← mul_add, hunit, hsgn2, mul_one]
  have hbn_sgn : batchNormVec (reluVec (X.toEuclideanLin w)) γ' α' =
      sgn • batchNormVec (reluVec (X.toEuclideanLin w)) γ α := batchNormVec_smul_params sgn _ γ α
  let z := centerVec (reluVec (X.toEuclideanLin w))
  let q := (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w
  rcases hD with ⟨hU, _, _, hSVD⟩
  have hDq : D_S.U.toEuclideanLin q = z := by
    dsimp only [q, z]
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← hSVD, toEuclideanLin_centerMat,
      toEuclideanLin_signDiag_mul, reluVec_eq_signDiag_of_inSignCone hw]
  have hq_norm : ‖q‖ = ‖z‖ := by
    rw [← hDq]; exact (norm_toEuclideanLin_of_transpose_mul_self hU q).symm
  by_cases hq : q = 0
  · have hz0 : z = 0 := by rw [← hDq, hq, map_zero]
    let s' := mkAugVec (0 : EuclideanSpace ℝ (Fin r_S)) α'
    refine ⟨sgn, s', hsgn, ?_, ⟨0, by simp, by simp [s']⟩, ?_⟩
    · have hsq : ‖s'‖ ^ 2 ≤ 1 := by
        dsimp only [s']; rw [norm_mkAugVec_sq, norm_zero, zero_pow two_ne_zero, zero_add]
        nlinarith [sq_nonneg γ']
      nlinarith [norm_nonneg s']
    · rw [← hbn_sgn]; dsimp only [s']
      rw [toEuclideanLin_augmentedU_mkAugVec, map_zero, zero_add, batchNormVec_def]
      change _ = (γ' / ‖z‖) • z + α' • unitOnesVec n; simp [hz0]
  · have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    let c := γ' / ‖q‖; let s' := mkAugVec (c • q) α'
    refine ⟨sgn, s', hsgn, ?_,
      ⟨c • w, by rw [map_smul]; exact hw.smul (div_nonneg hγ'_nn (norm_nonneg q)),
        by simp only [s', initVec_mkAugVec, map_smul, q]⟩, ?_⟩
    · have hcq_sq : ‖c • q‖ ^ 2 = γ' ^ 2 := by
        dsimp only [c]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hq_ne]
      have hsq : ‖s'‖ ^ 2 = 1 := by dsimp only [s']; rw [norm_mkAugVec_sq, hcq_sq, hunit']
      nlinarith [norm_nonneg s']
    · rw [← hbn_sgn]; dsimp only [s', c]
      rw [toEuclideanLin_augmentedU_mkAugVec, map_smul, hDq, batchNormVec_def]
      change (γ' / ‖q‖) • z + α' • unitOnesVec n = (γ' / ‖z‖) • z + α' • unitOnesVec n
      rw [hq_norm]

/-- Embed any unit-BN two-layer scalar network into a feasible point `(s, s')` of the BN-after-ReLU
convex program without increasing the `ℓ₁` weight norm or scaled objective. -/
theorem exists_bnAfterConvex_of_twoLayerScalar {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    (hCover : ∀ w : EuclideanSpace ℝ (Fin d), ∃ S ∈ 𝒜, InSignCone S (X.toEuclideanLin w))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) {θ : TwoLayerScalarParams d m₁}
    (hUnit : θ.lastHidden.IsUnitBN) :
    ∃ s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
      (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
        BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) ∧
      (∑ i : Fin 𝒜.card,
        (augmentedU (D (bnAfterArrEnum 𝒜 i)).U).toEuclideanLin (s i - s' i) =
        bnAfterForward θ X) ∧
      (∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j|) ∧
      (0 ≤ β → bnAfterConvexProgramObj 𝒜 D y β s s' ≤ bnAfterScaledObj X y β θ) := by
  classical
  let arr := bnAfterArrEnum 𝒜
  have hrep : ∀ j : Fin m₁, ∃ (i : Fin 𝒜.card) (sgn : ℝ)
      (s₀ : EuclideanSpace ℝ (Fin (r (arr i) + 1))),
      (sgn = 1 ∨ sgn = -1) ∧ ‖s₀‖ ≤ 1 ∧ BNAfterCone X (arr i) (D (arr i)) s₀ ∧
      (augmentedU (D (arr i)).U).toEuclideanLin s₀ =
        sgn • batchNormVec (reluVec (X.toEuclideanLin (colVec θ.lastHidden.W j)))
          (θ.lastHidden.γ j) (θ.lastHidden.α j) := fun j ↦ by
    obtain ⟨S, hS, hw⟩ := hCover (colVec θ.lastHidden.W j)
    obtain ⟨i, rfl⟩ := exists_bnAfterArrEnum_eq 𝒜 hS
    obtain ⟨sgn, s₀, h⟩ := exists_bnAfterCone_eq_batchNormVec (hD (arr i) hS)
      (colVec θ.lastHidden.W j) hw ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j)
    exact ⟨i, sgn, s₀, h⟩
  choose idx sgn s₀ hsgn hs₀_norm hs₀_cone hs₀_eq using hrep
  let c : Fin m₁ → ℝ := fun j ↦ θ.wOut j * sgn j
  have hc_abs : ∀ j : Fin m₁, |c j| = |θ.wOut j| := fun j ↦ by
    dsimp only [c]; rw [abs_mul]; rcases hsgn j with h | h <;> simp [h]
  let s : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (arr i) + 1)) := fun i ↦
    ∑ j : Fin m₁, if hij : idx j = i then
      (if 0 ≤ c j then c j • cast (by rw [hij]) (s₀ j) else 0) else 0
  let s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (arr i) + 1)) := fun i ↦
    ∑ j : Fin m₁, if hij : idx j = i then
      (if c j < 0 then (-c j) • cast (by rw [hij]) (s₀ j) else 0) else 0
  have hfeas : ∀ i : Fin 𝒜.card, BNAfterCone X (arr i) (D (arr i)) (s i) ∧
      BNAfterCone X (arr i) (D (arr i)) (s' i) := fun i ↦ by
    refine ⟨?_, ?_⟩ <;>
    · refine Finset.sum_induction _ (fun z ↦ BNAfterCone X (arr i) (D (arr i)) z)
        (fun _ _ ha hb ↦ ha.add hb) (bnAfterCone_zero _ _ _) fun j _ ↦ ?_
      split_ifs with hij hsign
      · subst hij; exact (hs₀_cone j).smul (by first | exact hsign | linarith)
      · exact bnAfterCone_zero _ _ _
      · exact bnAfterCone_zero _ _ _
  have hfwd : (∑ i : Fin 𝒜.card, (augmentedU (D (arr i)).U).toEuclideanLin (s i - s' i)) =
      bnAfterForward θ X := by
    rw [bnAfterForward_def]
    have hexp : ∀ i : Fin 𝒜.card, (augmentedU (D (arr i)).U).toEuclideanLin (s i - s' i) =
        ∑ j : Fin m₁, (augmentedU (D (arr i)).U).toEuclideanLin
          ((if hij : idx j = i then (if 0 ≤ c j then c j • cast (by rw [hij]) (s₀ j) else 0)
              else 0) -
            (if hij : idx j = i then (if c j < 0 then (-c j) • cast (by rw [hij]) (s₀ j) else 0)
              else 0)) := fun i ↦ by dsimp only [s, s']; rw [← Finset.sum_sub_distrib, map_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun i _ hi ↦ by simp [hi.symm]]
    have hterm : ((if hij : idx j = idx j then (if 0 ≤ c j then c j • cast (by rw [hij]) (s₀ j)
          else 0) else 0) - (if hij : idx j = idx j then (if c j < 0 then
          (-c j) • cast (by rw [hij]) (s₀ j) else 0) else 0)) = c j • s₀ j := by
      rcases le_or_gt 0 (c j) with h | h <;> simp [h, not_lt_of_ge, not_le_of_gt]
    rw [hterm, map_smul, hs₀_eq j, smul_smul]
    have hsgn2 : (θ.wOut j * sgn j) * sgn j = θ.wOut j := by
      rcases hsgn j with h | h <;> simp [h]
    dsimp only [c]; rw [hsgn2]
  have hnorm : ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j| := by
    have hterm_s : ∀ i j, ‖if hij : idx j = i then (if 0 ≤ c j then
          c j • cast (by rw [hij]) (s₀ j)
          else (0 : EuclideanSpace ℝ (Fin (r (arr i) + 1))))
        else (0 : EuclideanSpace ℝ (Fin (r (arr i) + 1)))‖ ≤
        if idx j = i ∧ 0 ≤ c j then |c j| * ‖s₀ j‖ else 0 := fun i j ↦ by
      by_cases hij : idx j = i
      · subst hij
        by_cases hsign : 0 ≤ c j <;>
          simp [hsign, norm_smul, Real.norm_eq_abs]
      · simp [hij]
    have hterm_s' : ∀ i j, ‖if hij : idx j = i then (if c j < 0 then
          (-c j) • cast (by rw [hij]) (s₀ j)
          else (0 : EuclideanSpace ℝ (Fin (r (arr i) + 1))))
        else (0 : EuclideanSpace ℝ (Fin (r (arr i) + 1)))‖ ≤
        if idx j = i ∧ c j < 0 then |c j| * ‖s₀ j‖ else 0 := fun i j ↦ by
      by_cases hij : idx j = i
      · subst hij
        by_cases hsign : c j < 0 <;>
          simp [hsign, norm_smul, Real.norm_eq_abs]
      · simp [hij]
    calc ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖)
        ≤ ∑ i : Fin 𝒜.card,
            ((∑ j : Fin m₁, if idx j = i ∧ 0 ≤ c j then |c j| * ‖s₀ j‖ else 0) +
              (∑ j : Fin m₁, if idx j = i ∧ c j < 0 then |c j| * ‖s₀ j‖ else 0)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_s i j))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_s' i j))
      _ = ∑ j : Fin m₁, ((∑ i : Fin 𝒜.card, if idx j = i ∧ 0 ≤ c j then |c j| * ‖s₀ j‖ else 0) +
            (∑ i : Fin 𝒜.card, if idx j = i ∧ c j < 0 then |c j| * ‖s₀ j‖ else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm,
            Finset.sum_comm (s := (Finset.univ : Finset (Fin 𝒜.card))), ← Finset.sum_add_distrib]
      _ ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_le_sum fun j _ ↦ by
          have hmul : |c j| * ‖s₀ j‖ ≤ |θ.wOut j| := by
            rw [← hc_abs j]; exact mul_le_of_le_one_right (abs_nonneg _) (hs₀_norm j)
          rcases le_or_gt 0 (c j) with hw | hw
          · have h1 : (∑ i : Fin 𝒜.card, if idx j = i ∧ 0 ≤ c j then |c j| * ‖s₀ j‖ else 0) =
                |c j| * ‖s₀ j‖ := by
              rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _)
                fun _ _ hi ↦ by simp [hi.symm]]; simp [hw]
            have h2 : (∑ i : Fin 𝒜.card, if idx j = i ∧ c j < 0 then |c j| * ‖s₀ j‖ else 0) = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by simp [not_lt_of_ge hw]
            linarith
          · have h1 : (∑ i : Fin 𝒜.card, if idx j = i ∧ 0 ≤ c j then |c j| * ‖s₀ j‖ else 0) = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by simp [not_le_of_gt hw]
            have h2 : (∑ i : Fin 𝒜.card, if idx j = i ∧ c j < 0 then |c j| * ‖s₀ j‖ else 0) =
                |c j| * ‖s₀ j‖ := by
              rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _)
                fun _ _ hi ↦ by simp [hi.symm]]; simp [hw]
            linarith
  refine ⟨s, s', hfeas, hfwd, hnorm, fun hβ ↦ ?_⟩
  rw [bnAfterConvexProgramObj_def, groupLassoObj_def, bnAfterScaledObj_def, hfwd]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]

/-- Lower bound `bnAfterConvexProgramVal ≤ bnAfterScaledVal` for any covering arrangement family
`𝒜` whenever `0 ≤ β`. -/
theorem bnAfterConvexProgramVal_le_bnAfterScaledVal {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    (hCover : ∀ w : EuclideanSpace ℝ (Fin d), ∃ S ∈ 𝒜, InSignCone S (X.toEuclideanLin w))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    bnAfterConvexProgramVal 𝒜 X D y β ≤ bnAfterScaledVal m₁ X y β := by
  let θ₀ : TwoLayerScalarParams d m₁ := mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0
  rw [bnAfterScaledVal_def]; refine le_csInf ⟨bnAfterScaledObj X y β θ₀, θ₀,
    by rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num, rfl⟩ ?_
  rintro _ ⟨θ, hUnit, rfl⟩
  obtain ⟨s, s', hfeas, _, _, hle⟩ :=
    exists_bnAfterConvex_of_twoLayerScalar 𝒜 X hCover D hD y β hUnit
  rw [bnAfterConvexProgramVal_def]
  have hbb : BddBelow {val : ℝ | ∃ s s' :
      (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
      (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
        BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) ∧
      val = bnAfterConvexProgramObj 𝒜 D y β s s'} := ⟨0, by
    rintro _ ⟨s₁, s₁', _, rfl⟩; exact bnAfterConvexProgramObj_nonneg 𝒜 D y hβ s₁ s₁'⟩
  exact (csInf_le hbb ⟨s, s', hfeas, rfl⟩).trans (hle hβ)

/-- Single-term reconstruction: any nonzero `s ∈ BNAfterCone X S D_S` corresponds to a single
unit-BN neuron `(w, γ, α)` matching `sign • U'_S s`. -/
theorem twoLayerNeuron_of_bnAfterCone {n d r_S : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {S : Finset (Fin n)} {D_S : Matrix.CompactSVD n d r_S}
    (hD : Matrix.IsPosCompactSVD D_S.U D_S.s D_S.V (centerMat (signDiag S * X)))
    {s : EuclideanSpace ℝ (Fin (r_S + 1))} (hs_ne : s ≠ 0) (hs_cone : BNAfterCone X S D_S s)
    (sign : ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 ∧
      (sign * ‖s‖) • batchNormVec (reluVec (X.toEuclideanLin w)) γ α =
        sign • (augmentedU D_S.U).toEuclideanLin s := by
  obtain ⟨w, hw_cone, hw_q⟩ := hs_cone
  let q := initVec s; let aLast := s.ofLp (Fin.last r_S)
  have hs_norm_sq : ‖s‖ ^ 2 = ‖q‖ ^ 2 + aLast ^ 2 := by
    rw [← mkAugVec_init_last s, norm_mkAugVec_sq]; rfl
  have hs_norm_ne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
  have hUs : (augmentedU D_S.U).toEuclideanLin s =
      D_S.U.toEuclideanLin q + aLast • unitOnesVec n := by
    rw [← mkAugVec_init_last s, toEuclideanLin_augmentedU_mkAugVec]; rfl
  let γ := ‖q‖ / ‖s‖; let α := aLast / ‖s‖
  have hunit : γ ^ 2 + α ^ 2 = 1 := by
    dsimp only [γ, α]
    rw [div_pow, div_pow, ← add_div, ← hs_norm_sq, div_self (pow_ne_zero 2 hs_norm_ne)]
  rcases hD with ⟨hU, _, _, hSVD⟩
  have hcz : centerVec (reluVec (X.toEuclideanLin w)) = D_S.U.toEuclideanLin q := by
    rw [reluVec_eq_signDiag_of_inSignCone hw_cone, ← toEuclideanLin_signDiag_mul,
      ← toEuclideanLin_centerMat, hSVD, Matrix.mul_assoc, toEuclideanLin_mul_apply, ← hw_q]
  have hDq_norm : ‖D_S.U.toEuclideanLin q‖ = ‖q‖ := norm_toEuclideanLin_of_transpose_mul_self hU q
  have hbn : batchNormVec (reluVec (X.toEuclideanLin w)) γ α =
      ‖s‖⁻¹ • (augmentedU D_S.U).toEuclideanLin s := by
    rw [batchNormVec_def, hUs, hcz, hDq_norm]
    by_cases hq : q = 0
    · simp only [γ, α, hq, norm_zero, zero_div, map_zero, zero_smul, zero_add]
      rw [div_eq_inv_mul, mul_smul]
    · have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      dsimp only [γ, α]; rw [smul_add]; congr 1
      · congr 1; field_simp [hs_norm_ne, hq_ne]
      · rw [div_eq_inv_mul, mul_smul]
  refine ⟨w, γ, α, hunit, ?_⟩
  rw [hbn, smul_smul, show sign * ‖s‖ * ‖s‖⁻¹ = sign by field_simp [hs_norm_ne]]

/-- Carathéodory compression of any feasible solution `(s, s')` of the BN-after-ReLU convex
program to a two-layer unit-BN scalar network of width `m₁ ≥ n + 1` with at most `n + 1` active
neurons, identical prediction, and identical `ℓ₁` weight norm. -/
theorem caratheodory_compress_bnAfterConvex {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (hm₁ : n + 1 ≤ m₁)
    (s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)))
    (hs : ∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i))
    (hs' : ∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) :
    ∃ θ : TwoLayerScalarParams d m₁, θ.lastHidden.IsUnitBN ∧
      bnAfterForward θ X = ∑ i : Fin 𝒜.card,
        (augmentedU (D (bnAfterArrEnum 𝒜 i)).U).toEuclideanLin (s i - s' i) ∧
      (∑ j : Fin m₁, |θ.wOut j| = ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖)) ∧
      ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θ.wOut j = 0 := by
  classical
  let arr := bnAfterArrEnum 𝒜
  let yhat := ∑ i : Fin 𝒜.card, (augmentedU (D (arr i)).U).toEuclideanLin (s i - s' i)
  let R := ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖)
  let Blk := Fin 𝒜.card ⊕ Fin 𝒜.card
  let sgn : Blk → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hsgn_abs : ∀ p : Blk, |sgn p| = 1 := fun p ↦ by cases p <;> simp [sgn]
  let vecNorm : Blk → ℝ := fun p ↦ match p with | .inl i => ‖s i‖ | .inr i => ‖s' i‖
  let vecImg : Blk → EuclideanSpace ℝ (Fin n) := fun p ↦ match p with
    | .inl i => (augmentedU (D (arr i)).U).toEuclideanLin (s i)
    | .inr i => (augmentedU (D (arr i)).U).toEuclideanLin (s' i)
  have hsum_yhat : ∑ p : Blk, sgn p • vecImg p = yhat := by
    rw [Fintype.sum_sum_type]; simp only [sgn, vecImg, Sum.elim_inl, Sum.elim_inr, one_smul,
      neg_smul, yhat, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_eq_add_neg]
  have hsum_R : ∑ p : Blk, vecNorm p = R := by
    rw [Fintype.sum_sum_type]; simp only [vecNorm, R, Finset.sum_add_distrib]
  let J : Finset Blk := Finset.univ.filter fun p ↦ match p with
    | .inl i => s i ≠ 0 | .inr i => s' i ≠ 0
  have hzero_out : ∀ p ∉ J, vecNorm p = 0 ∧ vecImg p = 0 := fun p hpJ ↦ by
    cases p with
    | inl i =>
      have hi : s i = 0 := by
        by_contra hne; exact hpJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [vecNorm, vecImg, hi]
    | inr i =>
      have hi : s' i = 0 := by
        by_contra hne; exact hpJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [vecNorm, vecImg, hi]
  rcases J.eq_empty_or_nonempty with hJ_empty | ⟨p₀, hp₀⟩
  · have hz : ∀ p : Blk, vecNorm p = 0 ∧ vecImg p = 0 := fun p ↦
      hzero_out p (by rw [hJ_empty]; exact Finset.notMem_empty p)
    have hy0 : yhat = 0 := by
      rw [← hsum_yhat]; exact Finset.sum_eq_zero fun p _ ↦ by simp [(hz p).2]
    have hR0 : R = 0 := by rw [← hsum_R]; exact Finset.sum_eq_zero fun p _ ↦ (hz p).1
    refine ⟨mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0,
      by rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num,
      by change _ = yhat; rw [bnAfterForward_def, hy0]; simp,
      by change _ = R; rw [hR0]; simp, ∅, by simp, fun _ _ ↦ by rw [mkTwoLayerScalar_wOut]; rfl⟩
  · have hblk : ∀ p ∈ J, ∃ (i : Fin 𝒜.card) (t : EuclideanSpace ℝ (Fin (r (arr i) + 1))),
        t ≠ 0 ∧ ‖t‖ = vecNorm p ∧ BNAfterCone X (arr i) (D (arr i)) t ∧
        (augmentedU (D (arr i)).U).toEuclideanLin t = vecImg p := fun p hp ↦ by
      cases p with
      | inl i => exact ⟨i, s i, (Finset.mem_filter.mp hp).2, rfl, hs i, rfl⟩
      | inr i => exact ⟨i, s' i, (Finset.mem_filter.mp hp).2, rfl, hs' i, rfl⟩
    have hR_sumJ : ∑ p ∈ J, vecNorm p = R := by
      rw [← hsum_R]
      exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ (hzero_out p hpJ).1
    have hR_pos : 0 < R := by
      obtain ⟨_, t₀, ht₀_ne, ht₀_norm, _⟩ := hblk p₀ hp₀
      rw [← hR_sumJ]
      exact lt_of_lt_of_le (ht₀_norm ▸ norm_pos_iff.mpr ht₀_ne)
        (Finset.single_le_sum (fun p _ ↦ by cases p <;> exact norm_nonneg _) hp₀)
    let atom (p : Blk) : EuclideanSpace ℝ (Fin n) := sgn p • ((vecNorm p)⁻¹ • vecImg p)
    have hmem_hull : R⁻¹ • yhat ∈ convexHull ℝ (Set.range (fun p : ↥J ↦ atom p.1)) := by
      refine mem_convexHull_of_exists_fintype (fun p : ↥J ↦ vecNorm p.1 / R)
        (fun p : ↥J ↦ atom p.1)
        (fun p ↦ div_nonneg (by cases p.1 <;> exact norm_nonneg _) hR_pos.le)
        (by rw [Finset.sum_coe_sort J (fun p ↦ vecNorm p / R), ← Finset.sum_div, hR_sumJ,
          div_self hR_pos.ne']) (fun p ↦ Set.mem_range_self p) ?_
      rw [Finset.sum_coe_sort J (fun p ↦ (vecNorm p / R) • atom p)]
      have hterm : ∀ p ∈ J, (vecNorm p / R) • atom p = R⁻¹ • (sgn p • vecImg p) := fun p hp ↦ by
        obtain ⟨_, t, ht_ne, ht_norm, _⟩ := hblk p hp
        have hp_ne : vecNorm p ≠ 0 := ht_norm ▸ norm_ne_zero_iff.mpr ht_ne
        dsimp only [atom]; rw [smul_smul, smul_smul, smul_smul]
        congr 1; field_simp [hp_ne, hR_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]; congr 1; rw [← hsum_yhat]
      exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ by simp [(hzero_out p hpJ).2]
    obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hz_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hmem_hull
    have hcard_le : Fintype.card ι ≤ n + 1 := by
      have h1 := hz_aff.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ n :=
        (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
      omega
    let pk : ι → ↥J := fun k ↦ (hz_sub (Set.mem_range_self k)).choose
    have hpk : ∀ k, atom (pk k).1 = z k := fun k ↦ (hz_sub (Set.mem_range_self k)).choose_spec
    have hneuron : ∀ k : ι, ∃ (wk : EuclideanSpace ℝ (Fin d)) (γk αk : ℝ), γk ^ 2 + αk ^ 2 = 1 ∧
        (sgn (pk k).1 * (w k * R)) • batchNormVec (reluVec (X.toEuclideanLin wk)) γk αk =
          (w k * R) • z k := fun k ↦ by
      obtain ⟨i, t, ht_ne, ht_norm, ht_cone, ht_img⟩ := hblk (pk k).1 (pk k).2
      have hsk_coeff : 0 < w k * R / ‖t‖ :=
        div_pos (mul_pos (hw_pos k) hR_pos) (norm_pos_iff.mpr ht_ne)
      let sk := (w k * R / ‖t‖) • t
      have hsk_norm : ‖sk‖ = w k * R := by
        dsimp only [sk]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsk_coeff,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht_ne)]
      obtain ⟨wk, γk, αk, hunitk, heqk⟩ := twoLayerNeuron_of_bnAfterCone
        (hD (arr i) (bnAfterArrEnum_mem 𝒜 i)) (smul_ne_zero hsk_coeff.ne' ht_ne)
        (ht_cone.smul hsk_coeff.le) (sgn (pk k).1)
      refine ⟨wk, γk, αk, hunitk, ?_⟩
      rw [← hsk_norm, heqk, ← hpk k, hsk_norm]
      dsimp only [sk, atom]
      rw [map_smul, ht_img, ← ht_norm, smul_smul, smul_smul, smul_smul]
      congr 1
      have ht_norm_ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht_ne
      field_simp [ht_norm_ne]
    let m := Fintype.card ι; have hm_le : m ≤ m₁ := hcard_le.trans hm₁; let e := Fintype.equivFin ι
    let wCol : Fin m₁ → EuclideanSpace ℝ (Fin d) := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose else 0
    let γ : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose else 1
    let α : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose else 0
    let wOut : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then sgn (pk (e.symm ⟨j.1, hj⟩)).1 * (w (e.symm ⟨j.1, hj⟩) * R) else 0
    let θ := mkTwoLayerScalar (matOfCols wCol) γ α wOut
    let ιEmb : ι ↪ Fin m₁ := ⟨fun k ↦ ⟨(e k).1, lt_of_lt_of_le (e k).2 hm_le⟩,
      fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
    let T := Finset.univ.map ιEmb
    have hmemT : ∀ j : Fin m₁, j ∈ T ↔ j.1 < m := fun j ↦ by
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, ιEmb]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2,
        fun hj ↦ ⟨e.symm ⟨j.1, hj⟩, Fin.ext (by change (e (e.symm ⟨j.1, hj⟩)).1 = j.1; simp)⟩⟩
    have hθ_supp : ∀ j ∉ T, θ.wOut j = 0 := fun j hj ↦ by
      rw [mkTwoLayerScalar_wOut]; dsimp only [wOut]
      split_ifs with hlt
      · exact absurd ((hmemT j).mpr hlt) hj
      · rfl
    refine ⟨θ, by
      rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro j; dsimp only [γ, α]
      split_ifs with hj; exacts [(hneuron _).choose_spec.choose_spec.choose_spec.1, by norm_num],
      ?_, ?_, T, by rw [Finset.card_map, Finset.card_univ]; exact hcard_le, hθ_supp⟩
    · rw [bnAfterForward_def, ← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by
          rw [hθ_supp j hj, zero_smul], Finset.sum_map]
      have hsum_z : (∑ k : ι, (w k * R) • z k) = yhat := by
        simp_rw [mul_comm (w _) R, ← smul_smul, ← Finset.smul_sum, hz_eq, smul_smul,
          mul_inv_cancel₀ hR_pos.ne', one_smul]
      dsimp only [yhat, arr] at hsum_z
      rw [← hsum_z]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
        change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
      dsimp only [θ]; rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut, colVec_matOfCols]
      simp only [wCol, γ, α, wOut, hk_lt, ↓reduceDIte, hk_eq]
      exact (hneuron k).choose_spec.choose_spec.choose_spec.2
    · have hsum_wR : (∑ k : ι, w k * R) = ∑ i : Fin 𝒜.card, (‖s i‖ + ‖s' i‖) := by
        change (∑ k : ι, w k * R) = R; rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hθ_supp j hj],
        Finset.sum_map, ← hsum_wR]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
        change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
      dsimp only [θ]; rw [mkTwoLayerScalar_wOut]
      simp only [wOut, hk_lt, ↓reduceDIte, hk_eq, abs_mul, hsgn_abs, one_mul,
        abs_of_pos (mul_pos (hw_pos k) hR_pos)]

/-- Reverse inequality `bnAfterScaledVal ≤ bnAfterConvexProgramVal` when `0 ≤ β` and
`n + 1 ≤ m₁`. -/
theorem bnAfterScaledVal_le_bnAfterConvexProgramVal {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (hm₁ : n + 1 ≤ m₁) :
    bnAfterScaledVal m₁ X y β ≤ bnAfterConvexProgramVal 𝒜 X D y β := by
  have hne : {val : ℝ | ∃ s s' :
      (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
      (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
        BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) ∧
      val = bnAfterConvexProgramObj 𝒜 D y β s s'}.Nonempty :=
    ⟨bnAfterConvexProgramObj 𝒜 D y β 0 0, 0, 0, fun _ ↦ by simp, rfl⟩
  have hbb : BddBelow {val : ℝ | ∃ θ : TwoLayerScalarParams d m₁,
      θ.lastHidden.IsUnitBN ∧ val = bnAfterScaledObj X y β θ} := by
    refine ⟨0, ?_⟩; rintro _ ⟨θ, _, rfl⟩; rw [bnAfterScaledObj_def]
    have hsum : 0 ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  rw [bnAfterConvexProgramVal_def, bnAfterScaledVal_def]; refine le_csInf hne ?_
  rintro _ ⟨s, s', hfeas, rfl⟩
  obtain ⟨θ, hUnit, hfwd, hnorm, _⟩ := caratheodory_compress_bnAfterConvex 𝒜 X D hD hm₁ s s'
    (fun i ↦ (hfeas i).1) (fun i ↦ (hfeas i).2)
  have hobj : bnAfterScaledObj X y β θ = bnAfterConvexProgramObj 𝒜 D y β s s' := by
    rw [bnAfterScaledObj_def, bnAfterConvexProgramObj_def, groupLassoObj_def, hfwd, hnorm]
  rw [← hobj]; exact csInf_le hbb ⟨θ, hUnit, rfl⟩

/-- Repaired exact convex program equivalence and strong duality for two-layer scalar BN-after-ReLU
networks over any covering arrangement family `𝒜`:
`bnAfterPrimalVal = bnAfterScaledVal = bnAfterDualVal = bnAfterConvexProgramVal`, realized by a
convex minimizer, dual maximizer, and `≤ n + 1` active primal witness. -/
theorem bnAfter_convexProgram_strongDuality {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    (hCover : ∀ w : EuclideanSpace ℝ (Fin d), ∃ S ∈ 𝒜, InSignCone S (X.toEuclideanLin w))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    ∃ sStar sStar' :
        (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
      (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (sStar i) ∧
        BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (sStar' i)) ∧
      (∀ s s' : (i : Fin 𝒜.card) → EuclideanSpace ℝ (Fin (r (bnAfterArrEnum 𝒜 i) + 1)),
        (∀ i, BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s i) ∧
          BNAfterCone X (bnAfterArrEnum 𝒜 i) (D (bnAfterArrEnum 𝒜 i)) (s' i)) →
        bnAfterConvexProgramObj 𝒜 D y β sStar sStar' ≤
          bnAfterConvexProgramObj 𝒜 D y β s s') ∧
      (let vStar := y - ∑ i : Fin 𝒜.card,
          (augmentedU (D (bnAfterArrEnum 𝒜 i)).U).toEuclideanLin (sStar i - sStar' i);
        IsBNAfterDualFeasible X β vStar ∧ scalarDualObj y vStar = bnAfterDualVal X y β) ∧
      (∃ θStar : TwoLayerScalarParams d m₁,
        θStar.lastHidden.IsUnitBN ∧
        bnAfterScaledObj X y β θStar = bnAfterScaledVal m₁ X y β ∧
        ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θStar.wOut j = 0) ∧
      bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterDualVal X y β ∧
      bnAfterDualVal X y β = bnAfterConvexProgramVal 𝒜 X D y β := by
  let arr := bnAfterArrEnum 𝒜
  let A : (i : Fin 𝒜.card) →
      EuclideanSpace ℝ (Fin (r (arr i) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (augmentedU (D (arr i)).U).toEuclideanLin
  obtain ⟨sStar, sStar', hStar, hmin, hdual_eq, hpolar⟩ :=
    exists_groupLassoObj_strong_duality y hβ A
      (fun i ↦ bnAfterCone_zero X (arr i) (D (arr i)))
      (fun i ↦ isClosed_bnAfterCone X (arr i) (D (arr i)))
      (fun i c hc _ hx ↦ hx.smul hc) (fun i _ hx _ hz ↦ hx.add hz)
  let vStar := y - ∑ i : Fin 𝒜.card, A i (sStar i - sStar' i)
  have hvStar_feas : IsBNAfterDualFeasible X β vStar := by
    rw [isBNAfterDualFeasible_def]; intro w γ α hunit
    obtain ⟨S, hS, hw⟩ := hCover w; obtain ⟨i, rfl⟩ := exists_bnAfterArrEnum_eq 𝒜 hS
    obtain ⟨sgn, s', hsgn, hs'_norm, hs'_cone, hs'_eq⟩ :=
      exists_bnAfterCone_eq_batchNormVec (hD (arr i) hS) w hw hunit
    have hpol := hpolar i s' hs'_cone hs'_norm
    change |⟪vStar, A i s'⟫_ℝ| ≤ β at hpol
    rw [hs'_eq, inner_smul_right, abs_mul] at hpol
    rcases hsgn with h | h <;> simpa [h] using hpol
  have hconv_val :
      bnAfterConvexProgramVal 𝒜 X D y β = bnAfterConvexProgramObj 𝒜 D y β sStar sStar' := by
    rw [bnAfterConvexProgramVal_def]; refine le_antisymm
      (csInf_le ⟨0, by
        rintro _ ⟨s, s', _, rfl⟩; exact bnAfterConvexProgramObj_nonneg 𝒜 D y hβ.le s s'⟩
        ⟨sStar, sStar', hStar, rfl⟩)
      (le_csInf ⟨_, sStar, sStar', hStar, rfl⟩ fun _ ⟨s, s', hs, hval⟩ ↦ by
        rw [hval]; simp only [bnAfterConvexProgramObj_def]; exact hmin s s' hs)
  have hdual_le_ub : scalarDualObj y vStar ≤ bnAfterDualVal X y β := by
    rw [bnAfterDualVal_def]
    refine le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, ?_⟩ ⟨vStar, hvStar_feas, rfl⟩
    rintro _ ⟨v, _, rfl⟩; exact scalarDualObj_le_half_norm_sq y v
  have hdual_le_scaled := bnAfterDualVal_le_scaledVal m₁ X y hβ.le
  obtain ⟨θStar, hθ_unit, hθ_fwd, hθ_norm, active, hactive_card, hactive_zero⟩ :=
    caratheodory_compress_bnAfterConvex 𝒜 X D hD hm₁ sStar sStar'
      (fun i ↦ (hStar i).1) (fun i ↦ (hStar i).2)
  have hθ_obj : bnAfterScaledObj X y β θStar = bnAfterConvexProgramObj 𝒜 D y β sStar sStar' := by
    rw [bnAfterScaledObj_def, bnAfterConvexProgramObj_def, groupLassoObj_def, hθ_fwd, hθ_norm]
  have hscaled_le_θ : bnAfterScaledVal m₁ X y β ≤ bnAfterScaledObj X y β θStar := by
    rw [bnAfterScaledVal_def]; refine csInf_le ⟨0, ?_⟩ ⟨θStar, hθ_unit, rfl⟩
    rintro _ ⟨θ, _, rfl⟩; rw [bnAfterScaledObj_def]
    have hsum : 0 ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have h1 : scalarDualObj y vStar = bnAfterConvexProgramObj 𝒜 D y β sStar sStar' := hdual_eq
  refine ⟨sStar, sStar', hStar, hmin, ⟨hvStar_feas, by linarith⟩,
    ⟨θStar, hθ_unit, by linarith, active, hactive_card, hactive_zero⟩,
    bnAfter_scaling_equivalence m₁ X y hβ.le, by linarith, by linarith⟩

/-- Concise value-equality form of the repaired BN-after-ReLU convex program equivalence for any
covering arrangement family `𝒜`. -/
theorem bnAfter_convexProgram_eq {n d m₁ : ℕ}
    (𝒜 : Finset (Finset (Fin n))) (X : Matrix (Fin n) (Fin d) ℝ)
    (hCover : ∀ w : EuclideanSpace ℝ (Fin d), ∃ S ∈ 𝒜, InSignCone S (X.toEuclideanLin w))
    {r : Finset (Fin n) → ℕ} (D : ∀ S, Matrix.CompactSVD n d (r S))
    (hD : ∀ S ∈ 𝒜, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterDualVal X y β ∧
      bnAfterDualVal X y β = bnAfterConvexProgramVal 𝒜 X D y β := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3⟩ :=
    bnAfter_convexProgram_strongDuality 𝒜 X hCover D hD y hβ hm₁
  exact ⟨h1, h2, h3⟩

/-- Unconditional specialization of the repaired BN-after-ReLU convex program equivalence to
`weakArrangements X` and positive compact SVDs via `Matrix.exists_isPosCompactSVD` (valid for all
`X`, including zero rows). -/
theorem bnAfter_convexProgram_weakArrangements_eq {n d m₁ : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (hm₁ : n + 1 ≤ m₁) :
    ∃ D : ∀ S : Finset (Fin n), Matrix.CompactSVD n d (centerMat (signDiag S * X)).rank,
      (∀ S, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X))) ∧
      bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterDualVal X y β ∧
      bnAfterDualVal X y β = bnAfterConvexProgramVal (weakArrangements X) X D y β := by
  classical
  let hSVD := fun S : Finset (Fin n) ↦ Matrix.exists_isPosCompactSVD (centerMat (signDiag S * X))
  let D : ∀ S : Finset (Fin n), Matrix.CompactSVD n d (centerMat (signDiag S * X)).rank :=
    fun S ↦ ⟨(hSVD S).choose, (hSVD S).choose_spec.choose,
      (hSVD S).choose_spec.choose_spec.choose⟩
  have hD : ∀ S, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V
      (centerMat (signDiag S * X)) := fun S ↦ (hSVD S).choose_spec.choose_spec.choose_spec
  refine ⟨D, hD, bnAfter_convexProgram_eq (weakArrangements X) X ?_ D (fun S _ ↦ hD S) y hβ hm₁⟩
  intro w
  exact ⟨posSignSet (X.toEuclideanLin w), posSignSet_mem_weakArrangements X w,
    (inSignCone_posSet (X.toEuclideanLin w)).1⟩

/-- Specialization of the repaired BN-after-ReLU convex program equivalence to
`strictArrangements X` and positive compact SVDs via `Matrix.exists_isPosCompactSVD` when
`HasNonzeroRows X`. -/
theorem bnAfter_convexProgram_strictArrangements_eq {n d m₁ : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : HasNonzeroRows X) (y : EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    ∃ D : ∀ S : Finset (Fin n), Matrix.CompactSVD n d (centerMat (signDiag S * X)).rank,
      (∀ S, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X))) ∧
      bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterDualVal X y β ∧
      bnAfterDualVal X y β = bnAfterConvexProgramVal (strictArrangements X) X D y β := by
  classical
  let hSVD := fun S : Finset (Fin n) ↦ Matrix.exists_isPosCompactSVD (centerMat (signDiag S * X))
  let D : ∀ S : Finset (Fin n), Matrix.CompactSVD n d (centerMat (signDiag S * X)).rank :=
    fun S ↦ ⟨(hSVD S).choose, (hSVD S).choose_spec.choose,
      (hSVD S).choose_spec.choose_spec.choose⟩
  have hD : ∀ S, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V
      (centerMat (signDiag S * X)) := fun S ↦ (hSVD S).choose_spec.choose_spec.choose_spec
  refine ⟨D, hD, bnAfter_convexProgram_eq (strictArrangements X) X ?_ D (fun S _ ↦ hD S) y hβ hm₁⟩
  intro w; obtain ⟨S, hS, hc, _⟩ := exists_mem_strictArrangements_inSignCone hX w; exact ⟨S, hS, hc⟩

/-! ### 3. Invertible `3 × 3` Counterexample to the Literal Cone and Joint Witness -/

/-- Counterexample showing that replacing the projection image cone `BNAfterCone` by the literal
inequality `(2 D_i - I_n) X V_i Σ_i⁻¹ q_i ≥ 0` fails even for an invertible `3 × 3` matrix
`X` with nonzero rows: for `S = {0}` and `w = [1, -1, -2]`, `X w` lies in `InSignCone {0}`,
every compact SVD `D_S` of `centerMat (signDiag {0} * X)` maps `w` to `q ≠ 0` violating the
literal inequality, and in fact `q' = 0` is the only solution to the literal inequality. -/
theorem bnafter_cone_counterexample :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]
    let S : Finset (Fin 3) := {0}
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, -2]
    IsUnit X ∧ HasNonzeroRows X ∧ S ∈ strictArrangements X ∧ InSignCone S (X.toEuclideanLin w) ∧
    ∀ {r_S : ℕ} (D_S : Matrix.CompactSVD 3 3 r_S),
      Matrix.IsPosCompactSVD D_S.U D_S.s D_S.V (centerMat (signDiag S * X)) →
      let q := (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w
      q ≠ 0 ∧ ¬ InSignCone S (X.toEuclideanLin
          ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q)) ∧
      (∀ q' : EuclideanSpace ℝ (Fin r_S),
        InSignCone S (X.toEuclideanLin
            ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q')) →
        q' = 0 ∧ X.toEuclideanLin
          ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q') = 0) := by
  intro X S w
  let Xinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]]
  have hXXinv : X * Xinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hXinvX : Xinv * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hunit : IsUnit X := ⟨⟨X, Xinv, hXXinv, hXinvX⟩, rfl⟩
  have hnz : HasNonzeroRows X := (hasNonzeroRows_def X).mpr fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp [X]⟩
    · exact ⟨1, by simp [X]⟩
    · exact ⟨0, by simp [X]⟩
  have hXw : ∀ i : Fin 3, (X.toEuclideanLin w).ofLp i = ![1, -1, -2] i := fun i ↦ by
    change (X.mulVec w.ofLp) i = _
    fin_cases i <;> simp [X, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmemS : S ∈ strictArrangements X := (mem_strictArrangements_iff X S).mpr
    ⟨w, fun i ↦ by fin_cases i <;> simp [S, hXw]⟩
  have hcone_w : InSignCone S (X.toEuclideanLin w) := (inSignCone_iff S _).mpr
    fun i ↦ by fin_cases i <;> simp [S, hXw]
  refine ⟨hunit, hnz, hmemS, hcone_w, fun {r_S} D_S hD ↦ ?_⟩; dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := centerMat (signDiag S * X)
  have hA_col : ∀ c ∈ ({1, 2} : Finset (Fin 3)), ∀ i : Fin 3, A i c = 0 := fun c hc i ↦ by
    dsimp only [A]; rw [centerMat_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, signDiag_apply, S, Finset.mem_singleton]
    rcases Finset.mem_insert.mp hc with rfl | hc2
    · fin_cases i <;> simp [X]
    · obtain rfl := Finset.mem_singleton.mp hc2; fin_cases i <;> simp [X]
  rcases hD with ⟨hU, hV, hs_pos, hSVD⟩
  have hdiag_l : Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * Matrix.diagonal D_S.s = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [(hs_pos a).ne']
    · simp [hab]
  have hdiag_r : Matrix.diagonal D_S.s * Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [(hs_pos a).ne']
    · simp [hab]
  have hVT_eq : Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * D_S.Uᵀ * A = D_S.Vᵀ := calc
    _ = Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * D_S.Uᵀ *
          (D_S.U * Matrix.diagonal D_S.s * D_S.Vᵀ) := by rw [hSVD]
    _ = (Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * (D_S.Uᵀ * D_S.U)) *
          Matrix.diagonal D_S.s * D_S.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * Matrix.diagonal D_S.s) * D_S.Vᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc]
    _ = D_S.Vᵀ := by rw [hdiag_l, Matrix.one_mul]
  have hV_zero : ∀ k : Fin r_S, D_S.V 1 k = 0 ∧ D_S.V 2 k = 0 := fun k ↦ by
    have hz : ∀ c ∈ ({1, 2} : Finset (Fin 3)),
        (Matrix.diagonal (fun k ↦ (D_S.s k)⁻¹) * D_S.Uᵀ * A) k c = 0 := fun c hc ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hA_col c hc j, mul_zero]
    have h1 := hz 1 (by simp); have h2 := hz 2 (by simp); rw [hVT_eq] at h1 h2
    exact ⟨by simpa [Matrix.transpose_apply] using h1, by simpa [Matrix.transpose_apply] using h2⟩
  have hq_ne : (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w ≠ 0 := fun hq0 ↦ by
    have hAw0 : (A.toEuclideanLin w).ofLp 0 = 0 := by
      have h1 : A.toEuclideanLin w =
          D_S.U.toEuclideanLin ((Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin w) := by
        rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← hSVD]
      rw [h1, hq0, map_zero]; rfl
    have hAw23 : (A.toEuclideanLin w).ofLp 0 = 2 / 3 := by
      change (A.mulVec w.ofLp) 0 = 2 / 3
      rw [show A = centeringMatrix 3 * (signDiag S * X) from centerMat_def _,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hSXw : ((signDiag S).mulVec (X.mulVec w.ofLp)) = ![1, 0, 0] := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, signDiag_apply, S, X, w, Fin.sum_univ_three]
      rw [hSXw]; simp [Matrix.mulVec, dotProduct, centeringMatrix_apply, Fin.sum_univ_three]
      norm_num
    linarith
  have hcollapse : ∀ q' : EuclideanSpace ℝ (Fin r_S),
      InSignCone S (X.toEuclideanLin
        ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q')) →
      q' = 0 ∧ X.toEuclideanLin
        ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q') = 0 := by
    intro q' hq'; let u := (D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).toEuclideanLin q'
    have hu1 : u.ofLp 1 = 0 := by
      change ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).mulVec q'.ofLp) 1 = 0
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, (hV_zero _).1, zero_mul,
        Finset.sum_const_zero]
    have hu2 : u.ofLp 2 = 0 := by
      change ((D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹).mulVec q'.ofLp) 2 = 0
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, (hV_zero _).2, zero_mul,
        Finset.sum_const_zero]
    have hXu0 : (X.toEuclideanLin u).ofLp 0 = u.ofLp 0 := by
      change (X.mulVec u.ofLp) 0 = u.ofLp 0
      simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hXu2 : (X.toEuclideanLin u).ofLp 2 = u.ofLp 0 := by
      change (X.mulVec u.ofLp) 2 = u.ofLp 0
      simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu1, hu2]
    have hu0 : u.ofLp 0 = 0 := le_antisymm
      (hXu2 ▸ ((inSignCone_iff S _).mp hq' 2).2 (by simp [S]))
      (hXu0 ▸ ((inSignCone_iff S _).mp hq' 0).1 (by simp [S]))
    have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1, hu2]
    have hmul : (Matrix.diagonal D_S.s * D_S.Vᵀ) *
        (D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹) = 1 := calc
      _ = Matrix.diagonal D_S.s * (D_S.Vᵀ * D_S.V) * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal D_S.s * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹ := by rw [hV, Matrix.mul_one]
      _ = 1 := hdiag_r
    have hq'_eq : q' = 0 := calc
      q' = (1 : Matrix (Fin r_S) (Fin r_S) ℝ).toEuclideanLin q' := by simp
      _ = ((Matrix.diagonal D_S.s * D_S.Vᵀ) *
            (D_S.V * Matrix.diagonal fun k ↦ (D_S.s k)⁻¹)).toEuclideanLin q' := by rw [hmul]
      _ = (Matrix.diagonal D_S.s * D_S.Vᵀ).toEuclideanLin u := by rw [toEuclideanLin_mul_apply]
      _ = 0 := by rw [hu_zero, map_zero]
    exact ⟨hq'_eq, by change X.toEuclideanLin u = 0; rw [hu_zero, map_zero]⟩
  exact ⟨hq_ne, fun hq_cone ↦ hq_ne (hcollapse _ hq_cone).1, hcollapse⟩

/-- Joint intended-domain non-vacuity witness showing that all standing hypotheses of both the
closed-form optimality theorem and the repaired convex program equivalence (including both
`weakArrangements` and `strictArrangements`) hold simultaneously on a non-degenerate active
instance (`n = d = 2, X = I₂, y = [1, -1], β = 1/2, m₁ = 3`). -/
theorem bnafter_joint_domain_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let β : ℝ := 1 / 2
    let m₁ : ℕ := 3
    0 < (2 : ℕ) ∧ 0 < β ∧ X.rank = 2 ∧ HasNonzeroRows X ∧ 2 + 1 ≤ m₁ ∧
    y ≠ 0 ∧ β < ‖y‖ ∧ y.ofLp 0 ≠ y.ofLp 1 ∧ centerVec y ≠ 0 ∧
    (∃ D : ∀ S : Finset (Fin 2), Matrix.CompactSVD 2 2 (centerMat (signDiag S * X)).rank,
      (∀ S, Matrix.IsPosCompactSVD (D S).U (D S).s (D S).V (centerMat (signDiag S * X))) ∧
      bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterDualVal X y β ∧
      bnAfterDualVal X y β = bnAfterConvexProgramVal (strictArrangements X) X D y β) := by
  intro X y β m₁
  have hrank : X.rank = 2 := by simp [X]
  have hnz : HasNonzeroRows X := (hasNonzeroRows_def X).mpr fun i ↦ ⟨i, by simp [X]⟩
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [y] at h0
  have hy_norm_sq : ‖y‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]; norm_num
  have hβ_lt : β < ‖y‖ := by dsimp only [β]; nlinarith [norm_nonneg y]
  have hdiff : y.ofLp 0 ≠ y.ofLp 1 := by simp [y]; norm_num
  have hcent_ne : centerVec y ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [centerVec_ofLp_apply, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.zero_apply] at h0
    norm_num at h0
  obtain ⟨D, hD, h1, h2, h3⟩ := bnAfter_convexProgram_strictArrangements_eq (m₁ := m₁) hnz y
    (by norm_num : (0 : ℝ) < β) (by omega)
  exact ⟨by decide, by norm_num, hrank, hnz, by omega, hy_ne, hβ_lt, hdiff, hcent_ne,
    ⟨D, hD, h1, h2, h3⟩⟩

end Papers.arxiv_2103_01499
