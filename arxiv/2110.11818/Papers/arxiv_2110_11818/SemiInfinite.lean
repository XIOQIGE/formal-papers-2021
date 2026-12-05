module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Thera, Jen-Chih Yao,
   "Characterizations of Stability of Error Bounds for Convex Inequality Constraint Systems",
   arXiv:2110.11818, https://arxiv.org/abs/2110.11818. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2110_11818.Defs
public import Papers.arxiv_2110_11818.Perturbation
public import Papers.arxiv_2110_11818.SinglePrelims
public import Papers.arxiv_2110_11818.SingleStability

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Stability of Local and Global Error Bounds for Semi-Infinite Convex Constraint Systems

Formalization of Section 4 of Wei–Théra–Yao (`arXiv:2110.11818`) for semi-infinite convex
inequality systems $f_i(x) \le 0$ ($i \in I$) indexed by a nonempty compact topological space $I$
on a finite-dimensional real inner product space $E$.

## Main declarations

- `Papers.arxiv_2110_11818.continuous_uncurry_of_convexOn_continuous`: joint continuity of a
  family of convex functions that is continuous in the index parameter (Rockafellar Theorem 7.10).
- `Papers.arxiv_2110_11818.solSet_supEnvelope_eq`,
  `Papers.arxiv_2110_11818.isGammaZero_supEnvelope`,
  `Papers.arxiv_2110_11818.frontier_solSet_supEnvelope_subset_zero`: solution set,
  $\Gamma_0(E)$ membership, and boundary zero-level property for the supremum envelope.
- `Papers.arxiv_2110_11818.proposition4_1_isGreatest` and
  `Papers.arxiv_2110_11818.proposition4_1`: Danskin directional derivative formula
  $f'(x, h) = \max_{i \in I_f(x)} f_i'(x, h)$.
- `Papers.arxiv_2110_11818.theorem4_1_tfae`: equivalence for stability of local error bounds
  of semi-infinite convex systems under active-index-respecting perturbations and uniform linear
  tilts.
- `Papers.arxiv_2110_11818.remark4_1_triangle` and
  `Papers.arxiv_2110_11818.remark4_1_double_triangle`: explicit examples showing necessity of
  the active-index inclusion conditions in Theorem 4.1.
- `Papers.arxiv_2110_11818.theorem4_2_tfae`: equivalence for stability of global error bounds
  of semi-infinite convex systems via uniform boundary slope and `(QC)`.
- `Papers.arxiv_2110_11818.joint_nonvacuity_single_and_semiInfinite`: explicit two-constraint
  system on $\mathbb{R}^2$ jointly satisfying the standing and stability hypotheses.

## Source correspondence

Formalizes Rockafellar Theorem 7.10 (`ojmo-sample.tex:781`), Proposition 4.1 (`808–815`),
Theorem 4.1 (`852–871`), Remark 4.1(b) (`930–956`), and Theorem 4.2 (`969–991`) of
`ojmo-sample.tex` (`arXiv:2110.11818v2`).

## Formalization Notes

None (note harmless source typo at `ojmo-sample.tex:944` writing `$f_1$` twice in the
definition of the second example in Remark 4.1(b); the formalization uses the intended second
function $f_2(x) = -x_1 + |x_2| - 1$).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2110_11818

/-! ### Private helpers -/

section Helpers

private lemma ereal_le_of_forall_pos_add {x : EReal} {r : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ ((r + δ : ℝ) : EReal)) : x ≤ (r : EReal) := by
  by_contra hlt
  push Not at hlt
  induction x with
  | bot => exact not_lt_of_ge bot_le hlt
  | top => exact not_le_of_gt (EReal.coe_lt_top (r + 1)) (h 1 zero_lt_one)
  | coe s =>
    rw [EReal.coe_lt_coe_iff] at hlt
    have h1 := h ((s - r) / 2) (by linarith)
    rw [EReal.coe_le_coe_iff] at h1
    linarith

private lemma convexOn_inner_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (u x₀ : E) :
    ConvexOn ℝ Set.univ (fun x ↦ ε * ⟪u, x - x₀⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma supEnvelope_univ_add {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] {F : I → E → ℝ} (hcont : ∀ x : E, Continuous (fun i ↦ F i x))
    (ψ : E → ℝ) (x : E) :
    Optimization.supEnvelope Set.univ (fun i z ↦ F i z + ψ z) x =
      Optimization.supEnvelope Set.univ F x + ψ x := by
  refine le_antisymm ?_ ?_
  · refine (Optimization.supEnvelope_le_iff (Φ := fun i z ↦ F i z + ψ z) Set.univ_nonempty
      isCompact_univ ((hcont x).add continuous_const).continuousOn).2 fun i _ ↦ ?_
    exact add_le_add
      (Optimization.le_supEnvelope isCompact_univ (hcont x).continuousOn (Set.mem_univ i)) le_rfl
  · rw [← le_sub_iff_add_le]
    refine (Optimization.supEnvelope_le_iff Set.univ_nonempty isCompact_univ
      (hcont x).continuousOn).2 fun i _ ↦ ?_
    rw [le_sub_iff_add_le]
    exact Optimization.le_supEnvelope (Φ := fun i z ↦ F i z + ψ z) isCompact_univ
      ((hcont x).add continuous_const).continuousOn (Set.mem_univ i)

private lemma activeSupSet_univ_add {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] {F : I → E → ℝ} (hcont : ∀ x : E, Continuous (fun i ↦ F i x))
    (ψ : E → ℝ) (x : E) :
    Optimization.activeSupSet Set.univ (fun i z ↦ F i z + ψ z) x =
      Optimization.activeSupSet Set.univ F x := by
  ext i
  simp [Optimization.mem_activeSupSet_iff, supEnvelope_univ_add hcont]

private lemma supEnvelope_fin2_eq_max {E : Type*} (F : Fin 2 → E → ℝ) (x : E) :
    Optimization.supEnvelope Set.univ F x = max (F 0 x) (F 1 x) := by
  refine le_antisymm ?_ ?_
  · refine (Optimization.supEnvelope_le_iff Set.univ_nonempty isCompact_univ
      continuous_of_discreteTopology.continuousOn).2 fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Optimization.le_supEnvelope isCompact_univ continuous_of_discreteTopology.continuousOn
        (Set.mem_univ 0))
      (Optimization.le_supEnvelope isCompact_univ continuous_of_discreteTopology.continuousOn
        (Set.mem_univ 1))

private lemma convexOn_fin2_coord (i : Fin 2) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩

private lemma convexOn_fin2_abs_coord (i : Fin 2) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x i|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩

private lemma convexOn_fin2_aff_abs (c₀ c₁ c₂ d : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₀ * x 0 + c₁ * |x 0| + c₂ * |x 1| + d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hc1 := mul_le_mul_of_nonneg_left h0 hc₁
  have hc2 := mul_le_mul_of_nonneg_left h1 hc₂
  calc c₀ * (a * x 0 + b * y 0) + c₁ * |a * x 0 + b * y 0| + c₂ * |a * x 1 + b * y 1| + d
      ≤ c₀ * (a * x 0 + b * y 0) + c₁ * (a * |x 0| + b * |y 0|) +
          c₂ * (a * |x 1| + b * |y 1|) + (a + b) * d := by
        rw [hab, one_mul]; linarith
    _ = a * (c₀ * x 0 + c₁ * |x 0| + c₂ * |x 1| + d) +
          b * (c₀ * y 0 + c₁ * |y 0| + c₂ * |y 1| + d) := by ring

private lemma eLipDiff_add_mul_abs_fin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    eLipDiff (fun z ↦ (f z : EReal)) (fun z ↦ ((f z + ε * |z 1| : ℝ) : EReal)) ≤
      ENNReal.ofReal ε := by
  rw [eLipDiff_def]
  refine iSup₂_le fun x y ↦ ?_
  rw [eDiffAt_coe]
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hd_pos : 0 < dist x y := dist_pos.2 hne
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hd_pos]
    have hdiff : (f x - (f x + ε * |x 1|)) - (f y - (f y + ε * |y 1|)) =
        -(ε * (|x 1| - |y 1|)) := by ring
    have hcomp : |x 1 - y 1| ≤ dist x y := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    calc |(f x - (f x + ε * |x 1|)) - (f y - (f y + ε * |y 1|))|
        = ε * |(|x 1| - |y 1|)| := by rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hε]
      _ ≤ ε * |x 1 - y 1| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) hε
      _ ≤ ε * dist x y := mul_le_mul_of_nonneg_left hcomp hε

private lemma inv_le_localErrorBoundModulus_fin2_origin {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_sol : solSet (fun z ↦ (g z : EReal)) = {0}) {ε : ℝ} (hε : 0 < ε)
    (hg_ray : ∀ r : ℝ, 0 < r → r < ε → g (WithLp.toLp 2 ![0, r]) = ε * r) :
    ENNReal.ofReal ε⁻¹ ≤ localErrorBoundModulus (fun z ↦ (g z : EReal)) 0 := by
  rw [localErrorBoundModulus_def]
  refine le_iInf₂ fun τ hτ ↦ le_iInf fun ⟨δ, hδ, hloc⟩ ↦ ?_
  set r : ℝ := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, r]
  have hz_dist : dist z 0 = r := by
    rw [dist_zero_right]
    refine (sq_eq_sq₀ (norm_nonneg z) hr_pos.le).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z]
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, hz_dist]; exact hr_lt_δ
  have hz_inf : Metric.infEDist z (solSet (fun w ↦ (g w : EReal))) = ENNReal.ofReal r := by
    rw [hg_sol, Metric.infEDist_singleton, edist_dist, hz_dist]
  have hbound := (hasLocalErrorBoundWithAt_def (fun w ↦ (g w : EReal)) 0 τ δ ▸ hloc) z hz_ball
  rw [hz_inf] at hbound
  have hg_max : (max ((g z : ℝ) : EReal) 0).toENNReal = ENNReal.ofReal (ε * r) := by
    rw [hg_ray r hr_pos hr_lt_ε, max_eq_left (EReal.coe_nonneg.2 (mul_pos hε hr_pos).le),
      EReal.real_coe_toENNReal]
  rw [hg_max, ← ENNReal.ofReal_mul hτ.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hτ.le (mul_pos hε hr_pos).le)] at hbound
  have h1 : 1 ≤ τ * ε := le_of_mul_le_mul_right (by linarith) hr_pos
  exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hε).2 (by linarith))

private lemma local_upper_bound_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {x₀ : E} {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ k : Fin (Module.finrank ℝ E),
      |g (x₀ + stdOrthonormalBasis ℝ E k) - g x₀| ≤ M ∧
      |g (x₀ - stdOrthonormalBasis ℝ E k) - g x₀| ≤ M)
    {y : E} (hy : dist y x₀ < (Module.finrank ℝ E : ℝ)⁻¹) :
    g y - g x₀ ≤ (Module.finrank ℝ E : ℝ) * M * dist y x₀ := by
  set m : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let c : Fin m → ℝ := fun k ↦ ⟪b k, y - x₀⟫_ℝ
  set S : ℝ := ∑ k : Fin m, |c k|
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hc_le : ∀ k : Fin m, |c k| ≤ dist y x₀ := fun k ↦ by
    have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
    simpa [c, hnorm, dist_eq_norm] using abs_real_inner_le_norm (b k) (y - x₀)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg (c k)
  have hS_le : S ≤ (m : ℝ) * dist y x₀ := by
    calc S ≤ ∑ _k : Fin m, dist y x₀ := Finset.sum_le_sum fun k _ ↦ hc_le k
      _ = (m : ℝ) * dist y x₀ := by simp
  have hS_lt_one : S < 1 := by
    calc S ≤ (m : ℝ) * dist y x₀ := hS_le
      _ < (m : ℝ) * (m : ℝ)⁻¹ := mul_lt_mul_of_pos_left hy hm_pos
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'
  by_cases hS0 : S = 0
  · have hc0 : ∀ k : Fin m, c k = 0 := fun k ↦
      abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (c j))).1 hS0 k
        (Finset.mem_univ k))
    have hyx : y - x₀ = 0 := by
      rw [← b.sum_repr' (y - x₀)]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [c] at hc0; simp [hc0 k]
    rw [sub_eq_zero.1 hyx, sub_self]
    exact mul_nonneg (mul_nonneg hm_pos.le hM) dist_nonneg
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let s : Fin m → ℝ := fun k ↦ if 0 ≤ c k then 1 else -1
    let v : Fin m → E := fun k ↦ x₀ + s k • b k
    let w : Fin m → ℝ := fun k ↦ |c k| / S
    set z : E := ∑ k : Fin m, w k • v k
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w k := fun k _ ↦
      div_nonneg (abs_nonneg (c k)) hS_pos.le
    have hw_sum : ∑ k : Fin m, w k = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'
    have hcs : ∀ k : Fin m, |c k| * s k = c k := fun k ↦ by
      dsimp only [s]; split_ifs with hk
      · rw [abs_of_nonneg hk, mul_one]
      · rw [abs_of_neg (not_le.1 hk)]; ring
    have hy_comb : (1 - S) • x₀ + S • z = y := by
      have hSz : S • z = S • x₀ + ∑ k : Fin m, c k • b k := by
        dsimp only [z]
        rw [Finset.smul_sum]
        have hterm : ∀ k : Fin m, S • (w k • v k) = |c k| • x₀ + c k • b k := fun k ↦ by
          rw [smul_smul, show S * w k = |c k| by dsimp only [w]; field_simp [hS_pos.ne'],
            show v k = x₀ + s k • b k from rfl, smul_add, smul_smul, hcs k]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
        rfl
      rw [hSz, b.sum_repr' (y - x₀), ← add_assoc, ← add_smul]
      simp
    have hconv1 : g y ≤ (1 - S) * g x₀ + S * g z := by
      simpa only [hy_comb, smul_eq_mul] using
        hg.2 (Set.mem_univ x₀) (Set.mem_univ z) (sub_nonneg.2 hS_lt_one.le) hS_pos.le
          (sub_add_cancel 1 S)
    have hconv2 : g z ≤ ∑ k : Fin m, w k * g (v k) := by
      simpa only [smul_eq_mul] using hg.map_sum_le hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
    have hgv_le : ∀ k : Fin m, g (v k) - g x₀ ≤ M := fun k ↦ by
      dsimp only [v, s]; split_ifs
      · rw [one_smul]; exact (le_abs_self _).trans (hbnd k).1
      · rw [neg_one_smul, ← sub_eq_add_neg]; exact (le_abs_self _).trans (hbnd k).2
    have hSgz : S * g z ≤ ∑ k : Fin m, |c k| * g (v k) := by
      calc S * g z ≤ S * ∑ k : Fin m, w k * g (v k) := mul_le_mul_of_nonneg_left hconv2 hS_pos.le
        _ = ∑ k : Fin m, S * (w k * g (v k)) := Finset.mul_sum _ _ _
        _ = ∑ k : Fin m, |c k| * g (v k) := Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [w]; rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
    have hSgx : S * g x₀ = ∑ k : Fin m, |c k| * g x₀ := by rw [← Finset.sum_mul]
    calc g y - g x₀ ≤ (1 - S) * g x₀ + S * g z - g x₀ := sub_le_sub_right hconv1 _
      _ = S * g z - S * g x₀ := by ring
      _ ≤ (∑ k : Fin m, |c k| * g (v k)) - ∑ k : Fin m, |c k| * g x₀ :=
          sub_le_sub hSgz hSgx.ge
      _ = ∑ k : Fin m, |c k| * (g (v k) - g x₀) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin m, |c k| * M := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hgv_le k) (abs_nonneg (c k))
      _ = S * M := (Finset.sum_mul _ _ _).symm
      _ ≤ ((m : ℝ) * dist y x₀) * M := mul_le_mul_of_nonneg_right hS_le hM
      _ = (m : ℝ) * M * dist y x₀ := by ring

private lemma local_abs_bound_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {x₀ : E} {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ k : Fin (Module.finrank ℝ E),
      |g (x₀ + stdOrthonormalBasis ℝ E k) - g x₀| ≤ M ∧
      |g (x₀ - stdOrthonormalBasis ℝ E k) - g x₀| ≤ M)
    {y : E} (hy : dist y x₀ < (Module.finrank ℝ E : ℝ)⁻¹) :
    |g y - g x₀| ≤ (Module.finrank ℝ E : ℝ) * M * dist y x₀ := by
  have hup := local_upper_bound_of_convexOn hg hM hbnd hy
  set y' : E := (2 : ℝ) • x₀ - y
  have hy'_dist : dist y' x₀ = dist y x₀ := by
    rw [dist_eq_norm, dist_eq_norm, show y' - x₀ = -(y - x₀) by dsimp [y']; module, norm_neg]
  have hup' := local_upper_bound_of_convexOn hg hM hbnd (hy'_dist ▸ hy)
  rw [hy'_dist] at hup'
  have hmid_x : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' = x₀ := by dsimp [y']; module
  have hmid := hg.2 (Set.mem_univ y) (Set.mem_univ y') (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [hmid_x, smul_eq_mul, smul_eq_mul] at hmid
  exact abs_le.2 ⟨by linarith, hup⟩

end Helpers

/-! ### Joint continuity of parameter-continuous convex families (Rockafellar Theorem 7.10) -/

/-- If `F : I → E → ℝ` is convex in `x : E` for every `i : I` and continuous in `i : I` for every
`x : E`, where `E` is finite-dimensional, then `Function.uncurry F` is jointly continuous on
`I × E`. -/
theorem continuous_uncurry_of_convexOn_continuous {I E : Type*} [TopologicalSpace I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) :
    Continuous (Function.uncurry F) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have heq : Function.uncurry F = fun p : I × E ↦ F p.1 0 :=
      funext fun p ↦ by simp [Function.uncurry, Subsingleton.elim p.2 0]
    rw [heq]
    exact (hcont 0).comp continuous_fst
  · rw [continuous_iff_continuousAt]
    rintro ⟨i₀, x₀⟩
    rw [ContinuousAt, nhds_prod_eq, Metric.tendsto_nhds]
    intro ε hε
    set m : ℕ := Module.finrank ℝ E
    let b := stdOrthonormalBasis ℝ E
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    set M : ℝ := 2 + ∑ k : Fin m, (|F i₀ (x₀ + b k) - F i₀ x₀| + |F i₀ (x₀ - b k) - F i₀ x₀|)
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ k : Fin m, (|F i₀ (x₀ + b k) - F i₀ x₀| + |F i₀ (x₀ - b k) - F i₀ x₀|) :=
        Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    let U₁ : Set I := {i : I | |F i x₀ - F i₀ x₀| < min 1 (ε / 2)}
    let U₂ : Set I := ⋂ k : Fin m, {i : I | |F i (x₀ + b k) - F i₀ (x₀ + b k)| < 1}
    let U₃ : Set I := ⋂ k : Fin m, {i : I | |F i (x₀ - b k) - F i₀ (x₀ - b k)| < 1}
    have hU₁ : U₁ ∈ 𝓝 i₀ :=
      Filter.mem_of_superset ((hcont x₀).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (F i₀ x₀) (lt_min zero_lt_one (half_pos hε))))
        fun i hi ↦ by simpa [U₁, Metric.mem_ball, Real.dist_eq] using hi
    have hU₂ : U₂ ∈ 𝓝 i₀ := Filter.iInter_mem.2 fun k ↦
      Filter.mem_of_superset ((hcont (x₀ + b k)).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (F i₀ (x₀ + b k)) zero_lt_one))
        fun i hi ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hi
    have hU₃ : U₃ ∈ 𝓝 i₀ := Filter.iInter_mem.2 fun k ↦
      Filter.mem_of_superset ((hcont (x₀ - b k)).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (F i₀ (x₀ - b k)) zero_lt_one))
        fun i hi ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hi
    set r : ℝ := min (m : ℝ)⁻¹ (ε / (2 * (m : ℝ) * M))
    have hr_pos : 0 < r := lt_min (inv_pos.2 hm_pos) (div_pos hε (by positivity))
    rw [Filter.eventually_iff, Filter.mem_prod_iff]
    refine ⟨U₁ ∩ U₂ ∩ U₃, Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃,
      Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr_pos, fun ⟨i, y⟩ ⟨hi, hy⟩ ↦ ?_⟩
    have hi₁ : |F i x₀ - F i₀ x₀| < min 1 (ε / 2) := hi.1.1
    have hi₂ : ∀ k : Fin m, |F i (x₀ + b k) - F i₀ (x₀ + b k)| < 1 := fun k ↦
      Set.mem_iInter.1 hi.1.2 k
    have hi₃ : ∀ k : Fin m, |F i (x₀ - b k) - F i₀ (x₀ - b k)| < 1 := fun k ↦
      Set.mem_iInter.1 hi.2 k
    have hbnd : ∀ k : Fin m, |F i (x₀ + b k) - F i x₀| ≤ M ∧
        |F i (x₀ - b k) - F i x₀| ≤ M := fun k ↦ by
      have hsum_ge : |F i₀ (x₀ + b k) - F i₀ x₀| + |F i₀ (x₀ - b k) - F i₀ x₀| ≤ M - 2 := by
        simpa [M] using Finset.single_le_sum
          (fun j _ ↦ add_nonneg (abs_nonneg (F i₀ (x₀ + b j) - F i₀ x₀))
            (abs_nonneg (F i₀ (x₀ - b j) - F i₀ x₀))) (Finset.mem_univ k)
      have h0 : |F i x₀ - F i₀ x₀| < 1 := lt_of_lt_of_le hi₁ (min_le_left _ _)
      have h3tri (u : E) : |F i u - F i x₀| ≤
          |F i u - F i₀ u| + |F i₀ u - F i₀ x₀| + |F i₀ x₀ - F i x₀| := by
        calc |F i u - F i x₀|
            = |(F i u - F i₀ u) + (F i₀ u - F i₀ x₀) + (F i₀ x₀ - F i x₀)| := by ring_nf
          _ ≤ |(F i u - F i₀ u) + (F i₀ u - F i₀ x₀)| + |F i₀ x₀ - F i x₀| := abs_add_le _ _
          _ ≤ |F i u - F i₀ u| + |F i₀ u - F i₀ x₀| + |F i₀ x₀ - F i x₀| :=
              add_le_add (abs_add_le _ _) le_rfl
      have hplus : |F i (x₀ + b k) - F i x₀| ≤ M := by
        calc |F i (x₀ + b k) - F i x₀| ≤ |F i (x₀ + b k) - F i₀ (x₀ + b k)| +
              |F i₀ (x₀ + b k) - F i₀ x₀| + |F i₀ x₀ - F i x₀| := h3tri (x₀ + b k)
          _ ≤ 1 + (M - 2) + 1 := by
              rw [abs_sub_comm (F i₀ x₀) (F i x₀)]
              linarith [hi₂ k, abs_nonneg (F i₀ (x₀ - b k) - F i₀ x₀)]
          _ = M := by ring
      have hminus : |F i (x₀ - b k) - F i x₀| ≤ M := by
        calc |F i (x₀ - b k) - F i x₀| ≤ |F i (x₀ - b k) - F i₀ (x₀ - b k)| +
              |F i₀ (x₀ - b k) - F i₀ x₀| + |F i₀ x₀ - F i x₀| := h3tri (x₀ - b k)
          _ ≤ 1 + (M - 2) + 1 := by
              rw [abs_sub_comm (F i₀ x₀) (F i x₀)]
              linarith [hi₃ k, abs_nonneg (F i₀ (x₀ + b k) - F i₀ x₀)]
          _ = M := by ring
      exact ⟨hplus, hminus⟩
    have hy_m : dist y x₀ < (m : ℝ)⁻¹ := lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left _ _)
    have hy_eps : dist y x₀ < ε / (2 * (m : ℝ) * M) :=
      lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _)
    have hloc := local_abs_bound_of_convexOn (hconv i) hM_pos.le hbnd hy_m
    have hterm1 : |F i y - F i x₀| < ε / 2 := by
      calc |F i y - F i x₀| ≤ (m : ℝ) * M * dist y x₀ := hloc
        _ < (m : ℝ) * M * (ε / (2 * (m : ℝ) * M)) :=
            mul_lt_mul_of_pos_left hy_eps (mul_pos hm_pos hM_pos)
        _ = ε / 2 := by field_simp [hm_pos.ne', hM_pos.ne']
    have hterm2 : |F i x₀ - F i₀ x₀| < ε / 2 := lt_of_lt_of_le hi₁ (min_le_right _ _)
    change dist (F i y) (F i₀ x₀) < ε
    rw [Real.dist_eq]
    calc |F i y - F i₀ x₀| = |(F i y - F i x₀) + (F i x₀ - F i₀ x₀)| := by ring_nf
      _ ≤ |F i y - F i x₀| + |F i x₀ - F i₀ x₀| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε

/-! ### Solution set, GammaZero membership, and boundary zero-level for supEnvelope -/

/-- The solution set of the supremum envelope `supEnvelope Set.univ F` equals the semi-infinite
feasible set `{x | ∀ i, F i x ≤ 0}`. -/
theorem solSet_supEnvelope_eq {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] {F : I → E → ℝ} (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) :
    solSet (fun x ↦ (Optimization.supEnvelope Set.univ F x : EReal)) =
      {x : E | ∀ i : I, F i x ≤ 0} := by
  ext x
  rw [mem_solSet_iff, Set.mem_ofPred_eq, EReal.coe_nonpos,
    Optimization.supEnvelope_le_iff Set.univ_nonempty isCompact_univ (hcont x).continuousOn]
  simp

/-- The supremum envelope of a parameter-continuous family of global convex functions on a
finite-dimensional real inner product space belongs to $\Gamma_0(E)$. -/
theorem isGammaZero_supEnvelope {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) :
    TauCeti.InGamma0
      (fun x ↦ (Optimization.supEnvelope Set.univ F x : EReal)) := by
  have hcont_env : Continuous (Optimization.supEnvelope Set.univ F) :=
    Optimization.continuous_supEnvelope Set.univ_nonempty isCompact_univ (fun i _ ↦ hconv i)
      fun x ↦ (hcont x).continuousOn
  have hconv_env : ConvexOn ℝ Set.univ (Optimization.supEnvelope Set.univ F) :=
    Optimization.convexOn_supEnvelope convex_univ Set.univ_nonempty isCompact_univ
      (fun i _ ↦ hconv i) fun x _ ↦ (hcont x).continuousOn
  exact TauCeti.inGamma0_coe_of_convexOn hconv_env hcont_env

/-- Every boundary point of the solution set of `supEnvelope Set.univ F` satisfies
`supEnvelope Set.univ F x = 0`. -/
theorem frontier_solSet_supEnvelope_subset_zero {I E : Type*} [TopologicalSpace I]
    [CompactSpace I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) :
    frontier (solSet (fun x ↦ (Optimization.supEnvelope Set.univ F x : EReal))) ⊆
      {x : E | (Optimization.supEnvelope Set.univ F x : EReal) = 0} := by
  have hcont_env : Continuous (Optimization.supEnvelope Set.univ F) :=
    Optimization.continuous_supEnvelope Set.univ_nonempty isCompact_univ (fun i _ ↦ hconv i)
      fun x ↦ (hcont x).continuousOn
  intro x hx
  simpa using frontier_solSet_coe_subset_zero hcont_env hx

/-! ### Proposition 4.1 (Danskin directional derivative formula) -/

/-- The directional derivative of `supEnvelope Set.univ F` at `x` along `h` is the greatest element
among the directional derivatives `{f_i'(x, h) | i ∈ activeSupSet Set.univ F x}`. -/
theorem proposition4_1_isGreatest {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) (x h : E) :
    IsGreatest
      ((fun i : I ↦ dirDeriv (fun z ↦ (F i z : EReal)) x h) ''
        Optimization.activeSupSet Set.univ F x)
      (dirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)) x h) := by
  let f : E → ℝ := Optimization.supEnvelope Set.univ F
  have hf_conv : ConvexOn ℝ Set.univ f :=
    Optimization.convexOn_supEnvelope convex_univ Set.univ_nonempty isCompact_univ
      (fun i _ ↦ hconv i) fun z _ ↦ (hcont z).continuousOn
  have hf_cont : Continuous f :=
    Optimization.continuous_supEnvelope Set.univ_nonempty isCompact_univ (fun i _ ↦ hconv i)
      fun z ↦ (hcont z).continuousOn
  have hupper : ∀ i ∈ Optimization.activeSupSet Set.univ F x,
      dirDeriv (fun z ↦ (F i z : EReal)) x h ≤ dirDeriv (fun z ↦ (f z : EReal)) x h := by
    intro i hi
    rw [dirDeriv_def, dirDeriv_def]
    refine le_iInf₂ fun t ht ↦ iInf₂_le_of_le t ht ?_
    have hfx : F i x = f x := (Optimization.mem_activeSupSet_iff.1 hi).2
    have hft : F i (x + t • h) ≤ f (x + t • h) :=
      Optimization.le_supEnvelope isCompact_univ (hcont (x + t • h)).continuousOn (Set.mem_univ i)
    rw [hfx, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hft (f x)) (inv_pos.2 ht).le
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ, hℓ_sub, hℓ_eq⟩ :=
      (TauCeti.isGreatest_eval_subdifferential_coe hf_conv hf_cont.continuousAt h).1
    dsimp only at hℓ_eq
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv_sub : v ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
      rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
      simpa [v] using hℓ_sub
    have hvh : ⟪v, h⟫_ℝ = TauCeti.rightDirDeriv f x h := by
      have h1 : (InnerProductSpace.toDual ℝ E v) h = ℓ h := by simp [v]
      simpa [InnerProductSpace.toDual_apply_apply] using h1.trans hℓ_eq
    rw [Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull Set.univ_nonempty
      isCompact_univ (fun i _ ↦ hconv i) (fun z ↦ (hcont z).continuousOn) x] at hv_sub
    have hex_ge : ∃ i ∈ Optimization.activeSupSet Set.univ F x,
        TauCeti.rightDirDeriv f x h ≤ TauCeti.rightDirDeriv (F i) x h := by
      by_contra hnot
      push Not at hnot
      set Hset : Set E := {u : E | ⟪u, h⟫_ℝ < TauCeti.rightDirDeriv f x h}
      have hH_conv : Convex ℝ Hset := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        simp only [Hset, Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hu₁ hu₂ ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hu₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            simpa [ha1] using hu₁
          · have h1 : a * ⟪u₁, h⟫_ℝ < a * TauCeti.rightDirDeriv f x h :=
              mul_lt_mul_of_pos_left hu₁ ha_pos
            have h2 : b * ⟪u₂, h⟫_ℝ < b * TauCeti.rightDirDeriv f x h :=
              mul_lt_mul_of_pos_left hu₂ hb_pos
            calc a * ⟪u₁, h⟫_ℝ + b * ⟪u₂, h⟫_ℝ
                < a * TauCeti.rightDirDeriv f x h + b * TauCeti.rightDirDeriv f x h :=
                  add_lt_add h1 h2
              _ = (a + b) * TauCeti.rightDirDeriv f x h := by ring
              _ = TauCeti.rightDirDeriv f x h := by rw [hab, one_mul]
      have hU_sub : (⋃ i ∈ Optimization.activeSupSet Set.univ F x,
          TauCeti.subdifferential (innerₗ E) (fun z ↦ (F i z : EReal)) x) ⊆ Hset := by
        intro u hu
        obtain ⟨i, hi, hu_sub⟩ := Set.mem_iUnion₂.1 hu
        have hu_dual : InnerProductSpace.toDual ℝ E u ∈
            TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (F i z : EReal)) x :=
          TauCeti.mem_subdifferential_topDualPairing_toDual_iff.2 hu_sub
        have hle := (TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv
          (hconv i)).1 hu_dual h
        rw [InnerProductSpace.toDual_apply_apply] at hle
        exact hle.trans_lt (hnot i hi)
      have hv_in : ⟪v, h⟫_ℝ < TauCeti.rightDirDeriv f x h :=
        convexHull_min hU_sub hH_conv hv_sub
      exact lt_irrefl (TauCeti.rightDirDeriv f x h) (by linarith)
    obtain ⟨i, hi, hle⟩ := hex_ge
    refine ⟨i, hi, le_antisymm (hupper i hi) ?_⟩
    dsimp only
    rw [dirDeriv_coe_eq_rightDirDeriv (hconv i), dirDeriv_coe_eq_rightDirDeriv hf_conv,
      EReal.coe_le_coe_iff]
    exact hle
  · rintro _ ⟨i, hi, rfl⟩
    exact hupper i hi

/-- Danskin directional derivative supremum formula for semi-infinite convex systems:
`f'(x, h) = ⨆ i ∈ activeSupSet Set.univ F x, f_i'(x, h)`. -/
theorem proposition4_1 {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) (x h : E) :
    dirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)) x h =
      ⨆ i ∈ Optimization.activeSupSet Set.univ F x,
        dirDeriv (fun z ↦ (F i z : EReal)) x h := by
  have hg := proposition4_1_isGreatest hconv hcont x h
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ hg.2 ⟨i, hi, rfl⟩)
  obtain ⟨i, hi, heq⟩ := hg.1
  exact le_iSup_of_le i (le_iSup_of_le hi heq.ge)

section TransferHelpers

private lemma sphereMinDirDeriv_le_add_of_activeSupSet_subset {I E : Type*} [TopologicalSpace I]
    [CompactSpace I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F G : I → E → ℝ} (hF_conv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hF_cont : ∀ x : E, Continuous (fun i ↦ F i x))
    (hG_conv : ∀ i : I, ConvexOn ℝ Set.univ (G i))
    (hG_cont : ∀ x : E, Continuous (fun i ↦ G i x))
    (hF_jcont : Continuous (Function.uncurry F)) (hG_jcont : Continuous (Function.uncurry G))
    {x : E} {α ε : ℝ} (hε : 0 ≤ ε)
    (hs_le : sphereMinDirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)) x ≤
      (α : EReal))
    (hI_sub : Optimization.activeSupSet Set.univ G x ⊆ Optimization.activeSupSet Set.univ F x)
    (hlip : ∀ i ∈ Optimization.activeSupSet Set.univ G x,
      eLocalLipAt (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal)) x ≤ ENNReal.ofReal ε) :
    sphereMinDirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)) x ≤
      ((α + ε : ℝ) : EReal) := by
  let fE : E → EReal := fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
  let gE : E → EReal := fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)
  have hFi_gamma : ∀ i : I, TauCeti.InGamma0 (fun z ↦ (F i z : EReal)) :=
    fun i ↦ TauCeti.inGamma0_coe_of_convexOn (hF_conv i)
      (hF_jcont.comp (continuous_const.prodMk continuous_id))
  have hGi_gamma : ∀ i : I, TauCeti.InGamma0 (fun z ↦ (G i z : EReal)) :=
    fun i ↦ TauCeti.inGamma0_coe_of_convexOn (hG_conv i)
      (hG_jcont.comp (continuous_const.prodMk continuous_id))
  refine ereal_le_of_forall_pos_add fun δ hδ ↦ ?_
  have hlt : sphereMinDirDeriv fE x < ((α + δ : ℝ) : EReal) :=
    hs_le.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  rw [sphereMinDirDeriv_def] at hlt
  obtain ⟨h, hh_lt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hh_mem, hdir_lt⟩ := iInf_lt_iff.1 hh_lt
  have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh_mem
  obtain ⟨i, hiG, hi_eq⟩ := (proposition4_1_isGreatest hG_conv hG_cont x h).1
  have hiF : i ∈ Optimization.activeSupSet Set.univ F x := hI_sub hiG
  have htr := (dirDeriv_sub_le_of_eLocalLipAt (f := fun z ↦ (F i z : EReal))
    (g := fun z ↦ (G i z : EReal)) (x₀ := x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (hGi_gamma i) (hFi_gamma i)
    hε (hlip i hiG) h).2
  rw [hnorm, mul_one] at htr
  have hFi_le : dirDeriv (fun z ↦ (F i z : EReal)) x h ≤ dirDeriv fE x h :=
    (proposition4_1_isGreatest hF_conv hF_cont x h).2 ⟨i, hiF, rfl⟩
  refine (sphereMinDirDeriv_le gE x hh_mem).trans ?_
  rw [← hi_eq]
  refine htr.trans ?_
  rw [show ((α + ε + δ : ℝ) : EReal) = ((α + δ : ℝ) : EReal) + (ε : EReal) by
    rw [← EReal.coe_add]; congr 1; ring]
  exact add_le_add (hFi_le.trans hdir_lt.le) le_rfl

private lemma sub_le_sphereMinDirDeriv_of_activeSupSet_subset {I E : Type*} [TopologicalSpace I]
    [CompactSpace I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F G : I → E → ℝ} (hF_conv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hF_cont : ∀ x : E, Continuous (fun i ↦ F i x))
    (hG_conv : ∀ i : I, ConvexOn ℝ Set.univ (G i))
    (hG_cont : ∀ x : E, Continuous (fun i ↦ G i x))
    (hF_jcont : Continuous (Function.uncurry F)) (hG_jcont : Continuous (Function.uncurry G))
    {x : E} {α ε : ℝ} (hε : 0 ≤ ε)
    (hle_s : (α : EReal) ≤
      sphereMinDirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)) x)
    (hI_sub : Optimization.activeSupSet Set.univ F x ⊆ Optimization.activeSupSet Set.univ G x)
    (hlip : ∀ i ∈ Optimization.activeSupSet Set.univ F x,
      eLocalLipAt (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal)) x ≤ ENNReal.ofReal ε) :
    ((α - ε : ℝ) : EReal) ≤
      sphereMinDirDeriv (fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)) x := by
  let fE : E → EReal := fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
  let gE : E → EReal := fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)
  have hFi_gamma : ∀ i : I, TauCeti.InGamma0 (fun z ↦ (F i z : EReal)) :=
    fun i ↦ TauCeti.inGamma0_coe_of_convexOn (hF_conv i)
      (hF_jcont.comp (continuous_const.prodMk continuous_id))
  have hGi_gamma : ∀ i : I, TauCeti.InGamma0 (fun z ↦ (G i z : EReal)) :=
    fun i ↦ TauCeti.inGamma0_coe_of_convexOn (hG_conv i)
      (hG_jcont.comp (continuous_const.prodMk continuous_id))
  rw [le_sphereMinDirDeriv_iff]
  intro h hh_mem
  have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh_mem
  obtain ⟨i, hiF, hi_eq⟩ := (proposition4_1_isGreatest hF_conv hF_cont x h).1
  have hiG : i ∈ Optimization.activeSupSet Set.univ G x := hI_sub hiF
  have htr := (dirDeriv_sub_le_of_eLocalLipAt (f := fun z ↦ (F i z : EReal))
    (g := fun z ↦ (G i z : EReal)) (x₀ := x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (hGi_gamma i) (hFi_gamma i)
    hε (hlip i hiF) h).1
  rw [hnorm, mul_one] at htr
  have hGi_le : dirDeriv (fun z ↦ (G i z : EReal)) x h ≤ dirDeriv gE x h :=
    (proposition4_1_isGreatest hG_conv hG_cont x h).2 ⟨i, hiG, rfl⟩
  have hbf : (α : EReal) ≤ dirDeriv (fun z ↦ (F i z : EReal)) x h := by
    dsimp only at hi_eq; rw [hi_eq]; exact hle_s.trans (sphereMinDirDeriv_le fE x hh_mem)
  calc ((α - ε : ℝ) : EReal) = (α : EReal) - (ε : EReal) := (EReal.coe_sub α ε).symm
    _ ≤ dirDeriv (fun z ↦ (F i z : EReal)) x h - (ε : EReal) := EReal.sub_le_sub hbf le_rfl
    _ ≤ dirDeriv (fun z ↦ (G i z : EReal)) x h := htr
    _ ≤ dirDeriv gE x h := hGi_le

end TransferHelpers

/-! ### Theorem 4.1 (Stability of local error bounds) -/

/-- Characterization of stability of local error bounds for a semi-infinite convex constraint
system at a boundary/zero-level point `x₀`: nonzero minimum sphere directional slope is equivalent
to stability under active-index-respecting small local Lipschitz perturbations and under uniform
small linear tilts. -/
theorem theorem4_1_tfae {I E : Type*} [TopologicalSpace I] [CompactSpace I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x))
    {x₀ : E} (hx₀ : Optimization.supEnvelope Set.univ F x₀ = 0) :
    let fE : E → EReal := fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
    List.TFAE [
      sphereMinDirDeriv fE x₀ ≠ 0,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ G : I → E → ℝ, (∀ i : I, ConvexOn ℝ Set.univ (G i)) →
          Continuous (Function.uncurry G) →
          let g := Optimization.supEnvelope Set.univ G
          g x₀ = 0 →
          (sphereMinDirDeriv fE x₀ < 0 →
            Optimization.activeSupSet Set.univ G x₀ ⊆
              Optimization.activeSupSet Set.univ F x₀) →
          (0 < sphereMinDirDeriv fE x₀ →
            Optimization.activeSupSet Set.univ F x₀ ⊆
              Optimization.activeSupSet Set.univ G x₀) →
          (∀ i ∈ Optimization.activeSupSet Set.univ F x₀ ∩
              Optimization.activeSupSet Set.univ G x₀,
            eLocalLipAt (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal)) x₀ ≤
              ENNReal.ofReal ε) →
          localErrorBoundModulus (fun z ↦ (g z : EReal)) x₀ ≤ ENNReal.ofReal c,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ u : E, ‖u‖ ≤ 1 →
          let G : I → E → ℝ := fun i x ↦ F i x + ε * ⟪u, x - x₀⟫_ℝ
          localErrorBoundModulus
            (fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)) x₀ ≤ ENNReal.ofReal c
    ] := by
  intro fE
  have hF_jcont : Continuous (Function.uncurry F) :=
    continuous_uncurry_of_convexOn_continuous hconv hcont
  have hf_gamma : TauCeti.InGamma0 fE := isGammaZero_supEnvelope hconv hcont
  have hf_conv : ConvexOn ℝ Set.univ (Optimization.supEnvelope Set.univ F) :=
    Optimization.convexOn_supEnvelope convex_univ Set.univ_nonempty isCompact_univ
      (fun i _ ↦ hconv i) fun z _ ↦ (hcont z).continuousOn
  have hf_cont : Continuous (Optimization.supEnvelope Set.univ F) :=
    Optimization.continuous_supEnvelope Set.univ_nonempty isCompact_univ (fun i _ ↦ hconv i)
      fun z ↦ (hcont z).continuousOn
  have hf_ne_bot : sphereMinDirDeriv fE x₀ ≠ ⊥ := by
    obtain ⟨ℓ, hℓ_sub, _⟩ :=
      (TauCeti.isGreatest_eval_subdifferential_coe hf_conv
        (hf_cont.continuousAt (x := x₀)) (0 : E)).1
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv_dual : InnerProductSpace.toDual ℝ E v ∈
        TauCeti.subdifferential (topDualPairing ℝ E).flip fE x₀ := by
      dsimp only [v, fE]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hℓ_sub
    have hv : v ∈ TauCeti.subdifferential (innerₗ E) fE x₀ :=
      TauCeti.mem_subdifferential_topDualPairing_toDual_iff.1 hv_dual
    exact ((EReal.bot_lt_coe (-‖v‖)).trans_le
      (neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hv)).ne'
  tfae_have 1 → 2 := by
    intro hne
    rcases eq_or_ne (sphereMinDirDeriv fE x₀) ⊤ with htop | htop
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun G hG_conv hG_jcont hg₀ _ _ _ ↦ ?_⟩
      let g := Optimization.supEnvelope Set.univ G
      have hG_cont : ∀ z : E, Continuous (fun i ↦ G i z) := fun z ↦
        hG_jcont.comp (continuous_id.prodMk continuous_const)
      have hg_gamma : TauCeti.InGamma0 (fun z ↦ (g z : EReal)) :=
        isGammaZero_supEnvelope hG_conv hG_cont
      have hxg : x₀ ∈ solSet (fun z ↦ (g z : EReal)) := mem_solSet_iff.2 (by simp [g, hg₀])
      rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with hemp | ⟨h₁, hh₁⟩
      · have hs_top : sphereMinDirDeriv (fun z ↦ (g z : EReal)) x₀ = ⊤ := by
          simp [sphereMinDirDeriv_def, hemp]
        have hmod := (proposition3_1 hg_gamma hxg (by rw [hs_top]; exact EReal.top_ne_zero)).2
        rw [hs_top, EReal.abs_top, ENNReal.inv_top] at hmod
        exact hmod.trans zero_le
      · have hle : sphereMinDirDeriv fE x₀ ≤ dirDeriv fE x₀ h₁ :=
          sphereMinDirDeriv_le fE x₀ hh₁
        rw [htop, top_le_iff, dirDeriv_coe_eq_rightDirDeriv hf_conv] at hle
        exact False.elim (EReal.coe_ne_top _ hle)
    · set β : ℝ := (sphereMinDirDeriv fE x₀).toReal
      have hs_eq : sphereMinDirDeriv fE x₀ = (β : EReal) :=
        (EReal.coe_toReal htop hf_ne_bot).symm
      have hβ_ne : β ≠ 0 := fun h ↦ hne (by rw [hs_eq, h, EReal.coe_zero])
      have hε_pos : 0 < |β| / 2 := half_pos (abs_pos.2 hβ_ne)
      refine ⟨(|β| / 2)⁻¹, inv_pos.2 hε_pos, |β| / 2, hε_pos,
        fun G hG_conv hG_jcont hg₀ hsub_neg hsub_pos hlip ↦ ?_⟩
      let g := Optimization.supEnvelope Set.univ G
      have hG_cont : ∀ z : E, Continuous (fun i ↦ G i z) := fun z ↦
        hG_jcont.comp (continuous_id.prodMk continuous_const)
      have hg_gamma : TauCeti.InGamma0 (fun z ↦ (g z : EReal)) :=
        isGammaZero_supEnvelope hG_conv hG_cont
      let gE : E → EReal := fun z ↦ (g z : EReal)
      have hxg : x₀ ∈ solSet gE := mem_solSet_iff.2 (by simp [gE, g, hg₀])
      have h_abs : ENNReal.ofReal (|β| / 2) ≤ (sphereMinDirDeriv gE x₀).abs := by
        rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
        · have hI_sub := hsub_neg
            (by rw [hs_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hβ_neg)
          have hs_g_le := sphereMinDirDeriv_le_add_of_activeSupSet_subset hconv hcont hG_conv
            hG_cont hF_jcont hG_jcont hε_pos.le hs_eq.le hI_sub
            (fun i hiG ↦ hlip i ⟨hI_sub hiG, hiG⟩)
          rw [show β + |β| / 2 = -(|β| / 2) by rw [abs_of_neg hβ_neg]; ring] at hs_g_le
          exact ofReal_le_ereal_abs_of_le_neg_coe hε_pos.le hs_g_le
        · have hI_sub := hsub_pos (by rw [hs_eq, EReal.coe_pos]; exact hβ_pos)
          have hs_g_ge := sub_le_sphereMinDirDeriv_of_activeSupSet_subset hconv hcont hG_conv
            hG_cont hF_jcont hG_jcont hε_pos.le hs_eq.ge hI_sub
            (fun i hiF ↦ hlip i ⟨hiF, hI_sub hiF⟩)
          rw [show β - |β| / 2 = |β| / 2 by rw [abs_of_pos hβ_pos]; ring] at hs_g_ge
          exact ofReal_le_ereal_abs_of_coe_le hε_pos.le hs_g_ge
      have hne_g : sphereMinDirDeriv gE x₀ ≠ 0 := fun h0 ↦ by
        rw [h0, EReal.abs_zero] at h_abs
        exact (ENNReal.ofReal_pos.2 hε_pos).not_ge h_abs
      exact (proposition3_1 hg_gamma hxg hne_g).2.trans
        ((ENNReal.inv_le_inv.2 h_abs).trans_eq (ENNReal.ofReal_inv_of_pos hε_pos).symm)
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hbound⟩
    refine ⟨c, hc, ε, hε, fun u hu ↦ ?_⟩
    let G : I → E → ℝ := fun i x ↦ F i x + ε * ⟪u, x - x₀⟫_ℝ
    have hG_conv : ∀ i : I, ConvexOn ℝ Set.univ (G i) := fun i ↦
      (hconv i).add (convexOn_inner_affine ε u x₀)
    have hG_jcont : Continuous (Function.uncurry G) :=
      hF_jcont.add (continuous_const.mul (continuous_const.inner
        (continuous_snd.sub continuous_const)))
    have hg₀ : Optimization.supEnvelope Set.univ G x₀ = 0 := by
      rw [show Optimization.supEnvelope Set.univ G x₀ =
        Optimization.supEnvelope Set.univ F x₀ + ε * ⟪u, x₀ - x₀⟫_ℝ from
          supEnvelope_univ_add hcont (fun z ↦ ε * ⟪u, z - x₀⟫_ℝ) x₀,
        hx₀, sub_self, inner_zero_right, mul_zero, add_zero]
    have hact : Optimization.activeSupSet Set.univ G x₀ = Optimization.activeSupSet Set.univ F x₀ :=
      activeSupSet_univ_add hcont (fun z ↦ ε * ⟪u, z - x₀⟫_ℝ) x₀
    have hlip : ∀ i ∈ Optimization.activeSupSet Set.univ F x₀ ∩
        Optimization.activeSupSet Set.univ G x₀,
        eLocalLipAt (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal)) x₀ ≤
          ENNReal.ofReal ε := fun i _ ↦ by
      have hGi_eq : (fun z ↦ (G i z : EReal)) =
          fun z ↦ (F i z : EReal) + ((ε * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal) :=
        funext fun z ↦ by dsimp only [G]; rw [EReal.coe_add]
      rw [hGi_eq]
      exact eLocalLipAt_le_of_eLipDiff_le
        (eLipDiff_add_inner_le (fun _ ↦ EReal.coe_ne_bot _) u x₀ hu hε.le)
    exact hbound G hG_conv hG_jcont hg₀ (fun _ ↦ hact.subset) (fun _ ↦ hact.symm.subset) hlip
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, hlin⟩
    have hf₀ : fE x₀ = 0 := by simp [fE, hx₀]
    have h31 := (theorem3_2_tfae hf_gamma hf₀).out 3 1
    refine h31.1 ⟨c, hc, ε, hε, fun u hu ↦ ?_⟩
    have hgeq : (fun z ↦ fE z + ((ε * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal)) =
        fun z ↦ (Optimization.supEnvelope Set.univ
          (fun i x ↦ F i x + ε * ⟪u, x - x₀⟫_ℝ) z : EReal) := by
      ext z
      rw [supEnvelope_univ_add hcont (fun w ↦ ε * ⟪u, w - x₀⟫_ℝ) z, EReal.coe_add]
    rw [hgeq]
    exact hlin u hu
  tfae_finish

/-! ### Remark 4.1(b) necessity witnesses -/

/-- Example `△` from Remark 4.1(b): $f_1(x) = |x_1|$, $f_2(x) = |x_2|$ at $\bar x = 0$ has
$\inf_{\|h\|=1} f'(0, h) = \sqrt{2}/2 > 0$, yet perturbations omitting an active index can have
local error bound modulus at least $\varepsilon^{-1}$. -/
theorem remark4_1_triangle :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i|
    let fE : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (F i)) ∧
      Optimization.activeSupSet Set.univ F 0 = Set.univ ∧
      sphereMinDirDeriv fE 0 = ((Real.sqrt 2 / 2 : ℝ) : EReal) ∧
      ∀ ε : ℝ, 0 < ε →
        let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
          if i = 0 then |x 0| + ε * |x 1| else |x 1| - ε
        let gE : EuclideanSpace ℝ (Fin 2) → EReal :=
          fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)
        (∀ i : Fin 2, ConvexOn ℝ Set.univ (G i)) ∧
          Optimization.supEnvelope Set.univ G 0 = 0 ∧
          Optimization.activeSupSet Set.univ G 0 = {0} ∧
          ¬ (Optimization.activeSupSet Set.univ F 0 ⊆
              Optimization.activeSupSet Set.univ G 0) ∧
          solSet gE = {0} ∧
          eLipDiff (fun z ↦ (F 0 z : EReal)) (fun z ↦ (G 0 z : EReal)) ≤ ENNReal.ofReal ε ∧
          ENNReal.ofReal ε⁻¹ ≤ localErrorBoundModulus gE 0 := by
  intro F fE
  have hF_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (F i) := convexOn_fin2_abs_coord
  have hf_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Optimization.supEnvelope Set.univ F z = max |z 0| |z 1| :=
    supEnvelope_fin2_eq_max F z
  have hact_F : Optimization.activeSupSet Set.univ F 0 = Set.univ := by
    ext i; fin_cases i <;> simp [Optimization.mem_activeSupSet_iff, hf_eq, F]
  have hsphere_F : sphereMinDirDeriv fE 0 = ((Real.sqrt 2 / 2 : ℝ) : EReal) := by
    have hdir (h : EuclideanSpace ℝ (Fin 2)) :
        dirDeriv fE 0 h = ((max |h 0| |h 1| : ℝ) : EReal) := by
      rw [dirDeriv_def]
      have hterm : ∀ t : ℝ, 0 < t → ((t⁻¹ : ℝ) : EReal) * (fE (0 + t • h) - fE 0) =
          ((max |h 0| |h 1| : ℝ) : EReal) := fun t ht ↦ by
        have h0 : Optimization.supEnvelope Set.univ F 0 = 0 := by simp [hf_eq]
        have hf_sc : Optimization.supEnvelope Set.univ F (0 + t • h) = t * max |h 0| |h 1| := by
          simp [hf_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
            mul_max_of_nonneg _ _ ht.le]
        change ((t⁻¹ : ℝ) : EReal) * ((Optimization.supEnvelope Set.univ F (0 + t • h) : EReal) -
          (Optimization.supEnvelope Set.univ F 0 : EReal)) = _
        rw [← EReal.coe_sub, h0, sub_zero, hf_sc, ← EReal.coe_mul, ← mul_assoc,
          inv_mul_cancel₀ ht.ne', one_mul]
      exact le_antisymm (iInf₂_le_of_le 1 zero_lt_one (hterm 1 zero_lt_one).le)
        (le_iInf₂ fun t ht ↦ (hterm t ht).ge)
    refine le_antisymm ?_ ?_
    · set h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
      have hh₀ : h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        simp only [h₀, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      refine (sphereMinDirDeriv_le fE 0 hh₀).trans_eq ?_
      rw [hdir h₀]; simp [h₀, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2)]
    · rw [le_sphereMinDirDeriv_iff]
      intro h hh
      rw [hdir h, EReal.coe_le_coe_iff]
      have hsq : (h 0) ^ 2 + (h 1) ^ 2 = 1 := by
        have h1 : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
        have h2 := EuclideanSpace.real_norm_sq_eq h
        rw [h1, one_pow, Fin.sum_univ_two] at h2; exact h2.symm
      have hcomp (i : Fin 2) (hi : |h i| ≤ max |h 0| |h 1|) :
          (h i) ^ 2 ≤ (max |h 0| |h 1|) ^ 2 := by
        rw [← sq_abs (h i)]; exact sq_le_sq' (by linarith [abs_nonneg (h i), hi]) hi
      have hmax_sq : 1 / 2 ≤ (max |h 0| |h 1|) ^ 2 := by
        linarith [hcomp 0 (le_max_left _ _), hcomp 1 (le_max_right _ _)]
      have hsqrt := Real.sqrt_le_sqrt hmax_sq
      rw [Real.sqrt_sq (le_trans (abs_nonneg _) (le_max_left _ _)),
        Real.sqrt_div' 1 (by norm_num), Real.sqrt_one, one_div] at hsqrt
      have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
        field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
        rw [Real.sq_sqrt (by norm_num)]
      exact hinv ▸ hsqrt
  refine ⟨hF_conv, hact_F, hsphere_F, fun ε hε ↦ ?_⟩
  intro G gE
  have hG_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (G i) := fun i ↦ by
    fin_cases i
    · simpa [G] using convexOn_fin2_aff_abs 0 1 ε 0 zero_le_one hε.le
    · simpa [G, sub_eq_add_neg] using convexOn_fin2_aff_abs 0 0 1 (-ε) le_rfl zero_le_one
  have hg_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Optimization.supEnvelope Set.univ G z = max (|z 0| + ε * |z 1|) (|z 1| - ε) :=
    supEnvelope_fin2_eq_max G z
  have hg₀ : Optimization.supEnvelope Set.univ G 0 = 0 := by
    rw [hg_eq]; simp [max_eq_left (by linarith : -ε ≤ 0)]
  have hact_G : Optimization.activeSupSet Set.univ G 0 = {0} := by
    ext i; fin_cases i <;> simp [Optimization.mem_activeSupSet_iff, hg₀, G, hε.ne']
  have hnot_sub : ¬ (Optimization.activeSupSet Set.univ F 0 ⊆
      Optimization.activeSupSet Set.univ G 0) := fun hsub ↦
    one_ne_zero (Set.mem_singleton_iff.1 (hact_G ▸ hsub (by rw [hact_F]; exact Set.mem_univ 1)))
  have hsol_G : solSet gE = {0} := by
    ext z; rw [mem_solSet_iff, Set.mem_singleton_iff]
    simp only [gE, EReal.coe_nonpos, hg_eq, max_le_iff]
    constructor
    · rintro ⟨hz0, _⟩
      have h0 : z 0 = 0 := abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (z 1)])
        (abs_nonneg (z 0)))
      have h1 : z 1 = 0 := abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (z 0)])
        (abs_nonneg (z 1)))
      ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; simp [hε.le]
  have hlip : eLipDiff (fun z ↦ (F 0 z : EReal)) (fun z ↦ (G 0 z : EReal)) ≤ ENNReal.ofReal ε := by
    simpa [F, G] using eLipDiff_add_mul_abs_fin2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0|) hε.le
  have hmod : ENNReal.ofReal ε⁻¹ ≤ localErrorBoundModulus gE 0 := by
    refine inv_le_localErrorBoundModulus_fin2_origin hsol_G hε fun r hr hrε ↦ ?_
    rw [hg_eq]
    have h0 : |((WithLp.toLp 2 ![0, r]) : EuclideanSpace ℝ (Fin 2)) 0| +
        ε * |((WithLp.toLp 2 ![0, r]) : EuclideanSpace ℝ (Fin 2)) 1| = ε * r := by
      simp [abs_of_pos hr]
    have h1 : |((WithLp.toLp 2 ![0, r]) : EuclideanSpace ℝ (Fin 2)) 1| - ε ≤ ε * r := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_of_pos hr]; nlinarith
    rw [h0, max_eq_left h1]
  exact ⟨hG_conv, hg₀, hact_G, hnot_sub, hsol_G, hlip, hmod⟩

/-- Example `△△` from Remark 4.1(b): $f_1(x) = x_1$, $f_2(x) = -x_1 + |x_2| - 1$ at $\bar x = 0$
has $\inf_{\|h\|=1} f'(0, h) = -1 < 0$, yet perturbations introducing new active indices can have
local error bound modulus at least $\varepsilon^{-1}$. -/
theorem remark4_1_double_triangle :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      if i = 0 then x 0 else -x 0 + |x 1| - 1
    let fE : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (F i)) ∧
      Optimization.supEnvelope Set.univ F 0 = 0 ∧
      Optimization.activeSupSet Set.univ F 0 = {0} ∧
      sphereMinDirDeriv fE 0 = (-1 : EReal) ∧
      ∀ ε : ℝ, 0 < ε →
        let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
          if i = 0 then x 0 + ε * |x 1| else -x 0 + ε * |x 1|
        let gE : EuclideanSpace ℝ (Fin 2) → EReal :=
          fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)
        (∀ i : Fin 2, ConvexOn ℝ Set.univ (G i)) ∧
          Optimization.supEnvelope Set.univ G 0 = 0 ∧
          Optimization.activeSupSet Set.univ G 0 = Set.univ ∧
          ¬ (Optimization.activeSupSet Set.univ G 0 ⊆
              Optimization.activeSupSet Set.univ F 0) ∧
          solSet gE = {0} ∧
          eLipDiff (fun z ↦ (F 0 z : EReal)) (fun z ↦ (G 0 z : EReal)) ≤ ENNReal.ofReal ε ∧
          ENNReal.ofReal ε⁻¹ ≤ localErrorBoundModulus gE 0 := by
  intro F fE
  have hF_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (F i) := fun i ↦ by
    fin_cases i
    · simpa [F] using convexOn_fin2_coord 0
    · simpa [F, sub_eq_add_neg, neg_mul] using
        convexOn_fin2_aff_abs (-1) 0 1 (-1) le_rfl zero_le_one
  have hf_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Optimization.supEnvelope Set.univ F z = max (z 0) (-z 0 + |z 1| - 1) :=
    supEnvelope_fin2_eq_max F z
  have hf₀ : Optimization.supEnvelope Set.univ F 0 = 0 := by rw [hf_eq]; norm_num
  have hact_F : Optimization.activeSupSet Set.univ F 0 = {0} := by
    ext i; fin_cases i <;> simp [Optimization.mem_activeSupSet_iff, hf₀, F]
  have hsphere_F : sphereMinDirDeriv fE 0 = (-1 : EReal) := by
    have hdir (h : EuclideanSpace ℝ (Fin 2)) : dirDeriv fE 0 h = (h 0 : EReal) := by
      have hcont_F : ∀ z : EuclideanSpace ℝ (Fin 2), Continuous (fun i : Fin 2 ↦ F i z) := fun _ ↦
        continuous_of_discreteTopology
      rw [show fE = fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal) from rfl,
        proposition4_1 hF_conv hcont_F 0 h, hact_F]
      have hF0 : dirDeriv (fun z ↦ (F 0 z : EReal)) 0 h = (h 0 : EReal) := by
        rw [dirDeriv_def]
        have hterm : ∀ t : ℝ, 0 < t →
            ((t⁻¹ : ℝ) : EReal) * ((F 0 (0 + t • h) : EReal) - (F 0 0 : EReal)) =
              (h 0 : EReal) := fun t ht ↦ by
          have h0 : F 0 0 = 0 := by simp [F]
          have hval : F 0 (0 + t • h) = t * h 0 := by simp [F]
          rw [← EReal.coe_sub, h0, sub_zero, hval, ← EReal.coe_mul]
          congr 1; field_simp [ht.ne']
        exact le_antisymm (iInf₂_le_of_le 1 zero_lt_one (hterm 1 zero_lt_one).le)
          (le_iInf₂ fun t ht ↦ (hterm t ht).ge)
      simpa using hF0
    refine le_antisymm ?_ ?_
    · set h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
      have hh₀ : h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [h₀]
      refine (sphereMinDirDeriv_le fE 0 hh₀).trans_eq ?_
      rw [hdir h₀]; simp [h₀]
    · rw [le_sphereMinDirDeriv_iff]
      intro h hh
      rw [hdir h]
      have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
      have h0 : |h 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le h (0 : Fin 2)
      exact EReal.coe_le_coe_iff.2 (abs_le.1 h0).1
  refine ⟨hF_conv, hf₀, hact_F, hsphere_F, fun ε hε ↦ ?_⟩
  intro G gE
  have hG_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (G i) := fun i ↦ by
    fin_cases i
    · simpa [G] using convexOn_fin2_aff_abs 1 0 ε 0 le_rfl hε.le
    · simpa [G, neg_mul] using convexOn_fin2_aff_abs (-1) 0 ε 0 le_rfl hε.le
  have hg_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Optimization.supEnvelope Set.univ G z = max (z 0 + ε * |z 1|) (-z 0 + ε * |z 1|) :=
    supEnvelope_fin2_eq_max G z
  have hg₀ : Optimization.supEnvelope Set.univ G 0 = 0 := by rw [hg_eq]; simp
  have hact_G : Optimization.activeSupSet Set.univ G 0 = Set.univ := by
    ext i; fin_cases i <;> simp [Optimization.mem_activeSupSet_iff, hg₀, G]
  have hnot_sub : ¬ (Optimization.activeSupSet Set.univ G 0 ⊆
      Optimization.activeSupSet Set.univ F 0) := fun hsub ↦
    one_ne_zero (Set.mem_singleton_iff.1 (hact_F ▸ hsub (by rw [hact_G]; exact Set.mem_univ 1)))
  have hsol_G : solSet gE = {0} := by
    ext z
    rw [mem_solSet_iff, Set.mem_singleton_iff]
    simp only [gE, EReal.coe_nonpos, hg_eq, max_le_iff]
    constructor
    · rintro ⟨hz0, hz1⟩
      have h1 : z 1 = 0 := abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (z 1)])
        (abs_nonneg (z 1)))
      have h0 : z 0 = 0 := by simp [h1] at hz0 hz1; linarith
      ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; simp
  have hlip : eLipDiff (fun z ↦ (F 0 z : EReal)) (fun z ↦ (G 0 z : EReal)) ≤ ENNReal.ofReal ε := by
    simpa [F, G] using eLipDiff_add_mul_abs_fin2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hε.le
  have hmod : ENNReal.ofReal ε⁻¹ ≤ localErrorBoundModulus gE 0 := by
    refine inv_le_localErrorBoundModulus_fin2_origin hsol_G hε fun r hr _ ↦ ?_
    rw [hg_eq]; simp [abs_of_pos hr]
  exact ⟨hG_conv, hg₀, hact_G, hnot_sub, hsol_G, hlip, hmod⟩

/-! ### Theorem 4.2 (Stability of global error bounds) -/

/-- Characterization of stability of global error bounds for a semi-infinite convex constraint
system via uniform boundary directional slope + `(QC)`, active-index-respecting uniform
Lipschitz perturbations, and boundary-centered linear tilts. -/
theorem theorem4_2_tfae {I E : Type*} [TopologicalSpace I] [CompactSpace I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : I → E → ℝ} (hconv : ∀ i : I, ConvexOn ℝ Set.univ (F i))
    (hcont : ∀ x : E, Continuous (fun i ↦ F i x)) :
    let f := Optimization.supEnvelope Set.univ F
    let fE : E → EReal := fun z ↦ (f z : EReal)
    List.TFAE [
      ∃ τ : ℝ, 0 < τ ∧
        (ENNReal.ofReal τ <
          ⨅ x₀ ∈ frontier (solSet fE), (sphereMinDirDeriv fE x₀).abs) ∧
        QualificationQC fE τ,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ G : I → E → ℝ, (∀ i : I, ConvexOn ℝ Set.univ (G i)) →
          Continuous (Function.uncurry G) →
          let g := Optimization.supEnvelope Set.univ G
          (frontier (solSet fE) ∩ {z : E | ∀ i : I, F i z = G i z}).Nonempty →
          (⨆ i : I, eLipDiff (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal))) <
            ENNReal.ofReal ε →
          (∀ x : E, sphereMinDirDeriv fE x < 0 →
            Optimization.activeSupSet Set.univ G x ⊆
              Optimization.activeSupSet Set.univ F x) →
          (∀ x : E, 0 < sphereMinDirDeriv fE x →
            Optimization.activeSupSet Set.univ F x ⊆
              Optimization.activeSupSet Set.univ G x) →
          globalErrorBoundModulus (fun z ↦ (g z : EReal)) ≤ ENNReal.ofReal c,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x₀ ∈ frontier (solSet fE), ∀ u : E, ‖u‖ ≤ 1 →
          let G : I → E → ℝ := fun i x ↦ F i x + ε * ⟪u, x - x₀⟫_ℝ
          globalErrorBoundModulus
            (fun z ↦ (Optimization.supEnvelope Set.univ G z : EReal)) ≤ ENNReal.ofReal c
    ] := by
  intro f fE
  have hF_jcont : Continuous (Function.uncurry F) :=
    continuous_uncurry_of_convexOn_continuous hconv hcont
  have hf_gamma : TauCeti.InGamma0 fE := isGammaZero_supEnvelope hconv hcont
  have hbry : frontier (solSet fE) ⊆ {x : E | fE x = 0} :=
    frontier_solSet_supEnvelope_subset_zero hconv hcont
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, hinf, hqc⟩
    by_cases hcase : ∃ x₀ ∈ frontier (solSet fE), 0 < sphereMinDirDeriv fE x₀
    · obtain ⟨x₀, hx₀_fr, hpos⟩ := hcase
      have hfx₀ : fE x₀ = 0 := hbry hx₀_fr
      have hS_eq : solSet fE = {x₀} := remark3_1_unique_sol hfx₀ hpos
      have hfr_eq : frontier (solSet fE) = {x₀} := Set.Subset.antisymm
        (by rw [hS_eq, isClosed_singleton.frontier_eq]; exact Set.sdiff_subset)
        (Set.singleton_subset_iff.2 hx₀_fr)
      have hdir :=
        coe_le_of_ofReal_le_ereal_abs_of_pos hpos (hinf.le.trans (iInf₂_le x₀ hx₀_fr))
      refine ⟨(τ / 2)⁻¹, by positivity, τ / 2, half_pos hτ,
        fun G hG_conv hG_jcont ⟨y, hy_fr, hy_eq⟩ hsup_lip _ hsub_pos ↦ ?_⟩
      let g := Optimization.supEnvelope Set.univ G
      rw [hfr_eq, Set.mem_singleton_iff] at hy_fr
      rw [hy_fr] at hy_eq
      clear hy_fr y
      have hG_cont : ∀ z : E, Continuous (fun i ↦ G i z) := fun z ↦
        hG_jcont.comp (continuous_id.prodMk continuous_const)
      let gE : E → EReal := fun z ↦ (g z : EReal)
      have hgx₀ : g x₀ = 0 := by
        have hg_eq_f : g x₀ = f x₀ := by
          dsimp only [g, f]
          rw [Optimization.supEnvelope_def, Optimization.supEnvelope_def]
          congr 1
          exact Set.image_congr fun i _ ↦ (hy_eq i).symm
        exact hg_eq_f.trans (by simpa [fE] using hfx₀)
      have hxg : x₀ ∈ solSet gE := mem_solSet_iff.2 (by simp [gE, g, hgx₀])
      have hs_g_ge := sub_le_sphereMinDirDeriv_of_activeSupSet_subset hconv hcont hG_conv hG_cont
        hF_jcont hG_jcont (half_pos hτ).le hdir (hsub_pos x₀ hpos)
        (fun i _ ↦ eLocalLipAt_le_of_eLipDiff_le ((le_iSup _ i).trans hsup_lip.le))
      rw [show τ - τ / 2 = τ / 2 by ring] at hs_g_ge
      have hbound : HasGlobalErrorBoundWith gE (τ / 2)⁻¹ := by
        rw [hasGlobalErrorBoundWith_iff]
        intro x
        rcases le_or_gt (gE x) 0 with hx0 | hx_pos
        · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 hx0)]; exact zero_le
        · have hx_ne : x ≠ x₀ := fun h ↦ by
            rw [h] at hx_pos; simp [gE, g, hgx₀] at hx_pos
          have hdist := (mul_le_mul_of_nonneg_left hs_g_ge (EReal.coe_nonneg.2 dist_nonneg)).trans
            (dist_mul_sphereMinDirDeriv_le_sub gE hx_ne)
          have hgx_pos : 0 < g x := by simpa [gE, g] using hx_pos
          change ((dist x x₀ : EReal) * ((τ / 2 : ℝ) : EReal)) ≤ (g x : EReal) - (g x₀ : EReal)
            at hdist
          rw [← EReal.coe_sub, hgx₀, sub_zero, ← EReal.coe_mul,
            EReal.coe_le_coe_iff] at hdist
          have hle_real : dist x x₀ ≤ (τ / 2)⁻¹ * g x := by
            calc dist x x₀ = (τ / 2)⁻¹ * (dist x x₀ * (τ / 2)) := by
                  field_simp [(half_pos hτ).ne']
              _ ≤ (τ / 2)⁻¹ * g x := mul_le_mul_of_nonneg_left hdist (by positivity)
          refine (Metric.infEDist_le_edist_of_mem hxg).trans ?_
          rw [edist_dist]
          refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
          rw [ENNReal.ofReal_mul (inv_pos.2 (half_pos hτ)).le]
          congr 1
          change _ = (max (g x : EReal) 0).toENNReal
          rw [max_eq_left (EReal.coe_nonneg.2 hgx_pos.le), EReal.real_coe_toENNReal]
      exact globalErrorBoundModulus_le (by positivity) hbound
    · obtain ⟨ε₀, hε₀, hclaim⟩ := theorem3_4_claim hf_gamma hbry hτ hinf hqc
      set ε : ℝ := min (ε₀ / 2) (τ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hτ)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
      have hε_lt_τ : ε < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
      have hτε_pos : 0 < τ - ε := sub_pos.2 hε_lt_τ
      refine ⟨(τ - ε)⁻¹, inv_pos.2 hτε_pos, ε, hε_pos,
        fun G hG_conv hG_jcont ⟨z₀, hz₀_fr, hz₀_eq⟩ hsup_lip hsub_neg _ ↦ ?_⟩
      let g := Optimization.supEnvelope Set.univ G
      have hG_cont : ∀ z : E, Continuous (fun i ↦ G i z) := fun z ↦
        hG_jcont.comp (continuous_id.prodMk continuous_const)
      have hg_gamma : TauCeti.InGamma0 (fun z ↦ (g z : EReal)) :=
        isGammaZero_supEnvelope hG_conv hG_cont
      let gE : E → EReal := fun z ↦ (g z : EReal)
      rw [theorem3_1_part_i_modulus hg_gamma]
      have hfz₀ : f z₀ = 0 := by simpa [fE, f] using hbry hz₀_fr
      have hgz₀ : g z₀ = 0 := by
        have heq : g z₀ = f z₀ := by
          dsimp only [g, f]
          rw [Optimization.supEnvelope_def, Optimization.supEnvelope_def]
          congr 1
          exact Set.image_congr fun i _ ↦ (hz₀_eq i).symm
        exact heq.trans hfz₀
      have heta_ge : ENNReal.ofReal (τ - ε) ≤ etaGlobal gE := by
        rw [etaGlobal_def]
        refine le_iInf₂ fun x hx_pos ↦ Metric.le_infEDist.2 fun v hv ↦ ?_
        have hgx_pos : 0 < g x := by simpa [gE, g] using hx_pos
        have hxz₀_ne : x ≠ z₀ := fun h ↦ by rw [h, hgz₀] at hgx_pos; exact lt_irrefl _ hgx_pos
        have hdx_pos : 0 < dist x z₀ := dist_pos.2 hxz₀_ne
        obtain ⟨i₀, hi₀G⟩ := Optimization.nonempty_activeSupSet Set.univ_nonempty isCompact_univ
          (hG_cont x).continuousOn
        have hGi₀_x : G i₀ x = g x := (Optimization.mem_activeSupSet_iff.1 hi₀G).2
        have hlip_i₀ : eLipDiff (fun z ↦ (F i₀ z : EReal)) (fun z ↦ (G i₀ z : EReal)) <
            ENNReal.ofReal ε := (le_iSup _ i₀).trans_lt hsup_lip
        obtain ⟨_, hlip_dist⟩ := eLipDiff.eq_effDom_and_dist_le hlip_i₀
        have hdiff :=
          abs_le.1 (hlip_dist (x := x) (y := z₀) (EReal.coe_ne_top _) (EReal.coe_ne_top _))
        have hFz₀ : F i₀ z₀ = G i₀ z₀ := hz₀_eq i₀
        simp only [EReal.toReal_coe, hFz₀, sub_self, sub_zero] at hdiff
        have hfx_gt : -(ε * dist x z₀) < f x :=
          (by linarith [hdiff.1, hGi₀_x, hgx_pos] : -(ε * dist x z₀) < F i₀ x).trans_le
            (Optimization.le_supEnvelope isCompact_univ (hcont x).continuousOn (Set.mem_univ i₀))
        have hfx_claim : ((-(ε₀ * dist x z₀) : ℝ) : EReal) ≤ fE x := by
          change _ ≤ (f x : EReal); rw [EReal.coe_le_coe_iff]; nlinarith [hdx_pos, hε_lt_ε₀]
        have h_abs_x := hclaim z₀ hz₀_fr x hfx_claim
        have hs_neg : sphereMinDirDeriv fE x < 0 := by
          by_contra hge0
          push Not at hge0
          have h1 : (dist z₀ x : EReal) * sphereMinDirDeriv fE x <
              ((ε * dist x z₀ : ℝ) : EReal) := by
            refine (dist_mul_sphereMinDirDeriv_le_sub fE hxz₀_ne.symm).trans_lt ?_
            change (f z₀ : EReal) - (f x : EReal) < _
            rw [← EReal.coe_sub, hfz₀, zero_sub, EReal.coe_lt_coe_iff]; linarith
          have hlt_top : sphereMinDirDeriv fE x < (ε : EReal) := by
            rcases eq_or_ne (sphereMinDirDeriv fE x) ⊤ with htop | htop
            · rw [htop, EReal.coe_mul_top_of_pos (dist_pos.2 hxz₀_ne.symm)] at h1
              exact False.elim (not_top_lt h1)
            · have hbot : sphereMinDirDeriv fE x ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hge0).ne'
              have hs_eq : sphereMinDirDeriv fE x =
                  (((sphereMinDirDeriv fE x).toReal : ℝ) : EReal) :=
                (EReal.coe_toReal htop hbot).symm
              rw [hs_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff, dist_comm z₀ x] at h1
              rw [hs_eq, EReal.coe_lt_coe_iff]; nlinarith [hdx_pos]
          have h_abs_lt : (sphereMinDirDeriv fE x).abs < ENNReal.ofReal τ := by
            rw [ereal_abs_of_nonneg hge0]
            have htop : sphereMinDirDeriv fE x ≠ ⊤ := (hlt_top.trans (EReal.coe_lt_top ε)).ne
            have hbot : sphereMinDirDeriv fE x ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hge0).ne'
            have hs_eq : sphereMinDirDeriv fE x =
                (((sphereMinDirDeriv fE x).toReal : ℝ) : EReal) :=
              (EReal.coe_toReal htop hbot).symm
            rw [hs_eq, EReal.coe_lt_coe_iff] at hlt_top
            rw [hs_eq, EReal.real_coe_toENNReal, ENNReal.ofReal_lt_ofReal_iff hτ]
            exact hlt_top.trans hε_lt_τ
          exact (h_abs_lt.trans_le h_abs_x).false
        have hs_le_neg_τ : sphereMinDirDeriv fE x ≤ ((-τ : ℝ) : EReal) :=
          le_neg_coe_of_ofReal_le_ereal_abs_of_neg hs_neg h_abs_x
        have hs_g_le := sphereMinDirDeriv_le_add_of_activeSupSet_subset hconv hcont hG_conv hG_cont
          hF_jcont hG_jcont hε_pos.le hs_le_neg_τ (hsub_neg x hs_neg)
          (fun i _ ↦ eLocalLipAt_le_of_eLipDiff_le ((le_iSup _ i).trans hsup_lip.le))
        rw [show -τ + ε = -(τ - ε) by ring] at hs_g_le
        have hchain : ((-‖v‖ : ℝ) : EReal) ≤ ((-(τ - ε) : ℝ) : EReal) :=
          (neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hv).trans hs_g_le
        rw [EReal.coe_le_coe_iff] at hchain; rw [edist_dist, dist_zero_left]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.inv_le_inv.2 heta_ge).trans_eq (ENNReal.ofReal_inv_of_pos hτε_pos).symm
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hbound⟩
    refine ⟨c, hc, ε / 2, half_pos hε, fun x₀ hx₀ u hu ↦ ?_⟩
    let G : I → E → ℝ := fun i x ↦ F i x + (ε / 2) * ⟪u, x - x₀⟫_ℝ
    have hG_conv : ∀ i : I, ConvexOn ℝ Set.univ (G i) := fun i ↦
      (hconv i).add (convexOn_inner_affine (ε / 2) u x₀)
    have hG_jcont : Continuous (Function.uncurry G) :=
      hF_jcont.add (continuous_const.mul (continuous_const.inner
        (continuous_snd.sub continuous_const)))
    have hne : (frontier (solSet fE) ∩ {z : E | ∀ i : I, F i z = G i z}).Nonempty :=
      ⟨x₀, hx₀, fun i ↦ by simp [G]⟩
    have hlip : (⨆ i : I, eLipDiff (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal))) <
        ENNReal.ofReal ε := by
      have hle : (⨆ i : I, eLipDiff (fun z ↦ (F i z : EReal)) (fun z ↦ (G i z : EReal))) ≤
          ENNReal.ofReal (ε / 2) := by
        refine iSup_le fun i ↦ ?_
        have hGi_eq : (fun z ↦ (G i z : EReal)) =
            fun z ↦ (F i z : EReal) + (((ε / 2) * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal) :=
          funext fun z ↦ by dsimp only [G]; rw [EReal.coe_add]
        rw [hGi_eq]
        exact eLipDiff_add_inner_le (fun _ ↦ EReal.coe_ne_bot _) u x₀ hu (half_pos hε).le
      exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
    have hact (x : E) :
        Optimization.activeSupSet Set.univ G x = Optimization.activeSupSet Set.univ F x :=
      activeSupSet_univ_add hcont (fun z ↦ (ε / 2) * ⟪u, z - x₀⟫_ℝ) x
    exact hbound G hG_conv hG_jcont hne hlip (fun x _ ↦ (hact x).subset)
      (fun x _ ↦ (hact x).symm.subset)
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, hlin⟩
    have h31 := (theorem3_4_tfae hf_gamma hbry).out 3 1
    refine h31.1 ⟨c, hc, ε, hε, fun x₀ hx₀ u hu ↦ ?_⟩
    have hgeq : (fun z ↦ fE z + ((ε * ⟪u, z - x₀⟫_ℝ : ℝ) : EReal)) =
        fun z ↦ (Optimization.supEnvelope Set.univ
          (fun i x ↦ F i x + ε * ⟪u, x - x₀⟫_ℝ) z : EReal) := by
      ext z
      rw [supEnvelope_univ_add hcont (fun w ↦ ε * ⟪u, w - x₀⟫_ℝ) z, EReal.coe_add]
    rw [hgeq]
    exact hlin x₀ hx₀ u hu
  tfae_finish

/-! ### Joint non-vacuity witness -/

/-- Explicit two-constraint semi-infinite system $f_i(x) = x_i$ ($i = 0, 1$) on $\mathbb{R}^2$
satisfying all standing hypotheses of Sections 3 and 4, the uniform boundary directional slope
condition, `(QC)`, and positive finite global error bound modulus. -/
theorem joint_nonvacuity_single_and_semiInfinite :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ x i
    let fE : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ (Optimization.supEnvelope Set.univ F z : EReal)
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (F i)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Continuous (fun i : Fin 2 ↦ F i x)) ∧
      TauCeti.InGamma0 fE ∧ (solSet fE).Nonempty ∧
      (frontier (solSet fE)).Nonempty ∧
      (frontier (solSet fE) ⊆ {x : EuclideanSpace ℝ (Fin 2) | fE x = 0}) ∧
      fE 0 = 0 ∧ sphereMinDirDeriv fE 0 = ((-(Real.sqrt 2 / 2) : ℝ) : EReal) ∧
      (ENNReal.ofReal (1 / 2) <
        ⨅ x₀ ∈ frontier (solSet fE), (sphereMinDirDeriv fE x₀).abs) ∧
      QualificationQC fE (1 / 2) ∧
      0 < globalErrorBoundModulus fE ∧ globalErrorBoundModulus fE < ⊤ := by
  intro F fE
  have hF_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (F i) := convexOn_fin2_coord
  have hF_cont : ∀ x : EuclideanSpace ℝ (Fin 2), Continuous (fun i : Fin 2 ↦ F i x) := fun _ ↦
    continuous_of_discreteTopology
  have hf_gamma : TauCeti.InGamma0 fE := isGammaZero_supEnvelope hF_conv hF_cont
  have hbry : frontier (solSet fE) ⊆ {x : EuclideanSpace ℝ (Fin 2) | fE x = 0} :=
    frontier_solSet_supEnvelope_subset_zero hF_conv hF_cont
  have hf_eq (z : EuclideanSpace ℝ (Fin 2)) :
      Optimization.supEnvelope Set.univ F z = max (z 0) (z 1) :=
    supEnvelope_fin2_eq_max F z
  have hf₀ : fE 0 = 0 := by simp [fE, hf_eq]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ solSet fE := mem_solSet_iff.2 (by simp [hf₀])
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (solSet fE) := by
    rw [(isClosed_solSet_of_isGammaZero hf_gamma).frontier_eq]
    refine ⟨h0_mem, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 hint
    set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 0]
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖y‖ = δ / 2 := by
        refine (sq_eq_sq₀ (norm_nonneg y) (half_pos hδ).le).1 ?_
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [y]
      rw [hnorm]; exact half_lt_self hδ
    have hy_sol : y ∈ solSet fE := hball.trans interior_subset hy_ball
    rw [mem_solSet_iff] at hy_sol
    have hpos : (0 : EReal) < fE y := by
      simp only [fE, hf_eq, EReal.coe_pos]
      exact lt_max_of_lt_left (by simp [y, half_pos hδ])
    exact (hpos.trans_le hy_sol).false
  set c : ℝ := Real.sqrt 2 / 2
  have hc_gt : 1 / 2 < c := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [c]; linarith
  have hs_all_le : ∀ z : EuclideanSpace ℝ (Fin 2),
      sphereMinDirDeriv fE z ≤ ((-c : ℝ) : EReal) := by
    intro z
    set hstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-c, -c]
    have hhstar : hstar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hcsq : c ^ 2 = 1 / 2 := by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp only [hstar, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
    refine (sphereMinDirDeriv_le fE z hhstar).trans ?_
    rw [dirDeriv_def]
    refine iInf₂_le_of_le 1 zero_lt_one ?_
    have hval : Optimization.supEnvelope Set.univ F (z + (1 : ℝ) • hstar) -
        Optimization.supEnvelope Set.univ F z = -c := by
      simp only [hf_eq, one_smul, PiLp.add_apply, hstar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, max_sub_sub_right]
      ring
    change ((1⁻¹ : ℝ) : EReal) * ((Optimization.supEnvelope Set.univ F (z + (1 : ℝ) • hstar) :
      EReal) - (Optimization.supEnvelope Set.univ F z : EReal)) ≤ _
    rw [← EReal.coe_sub, hval, inv_one, EReal.coe_one, one_mul]
  have hsphere_0 : sphereMinDirDeriv fE 0 = ((-c : ℝ) : EReal) := by
    refine le_antisymm (hs_all_le 0) ?_
    rw [le_sphereMinDirDeriv_iff]
    intro h hh
    have hdir : dirDeriv fE 0 h = ((max (h 0) (h 1) : ℝ) : EReal) := by
      rw [dirDeriv_def]
      have hterm : ∀ t : ℝ, 0 < t → ((t⁻¹ : ℝ) : EReal) * (fE (0 + t • h) - fE 0) =
          ((max (h 0) (h 1) : ℝ) : EReal) := fun t ht ↦ by
        have hf0 : Optimization.supEnvelope Set.univ F 0 = 0 := by simp [hf_eq]
        have hf_sc : Optimization.supEnvelope Set.univ F (0 + t • h) = t * max (h 0) (h 1) := by
          simp [hf_eq, PiLp.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht.le]
        change ((t⁻¹ : ℝ) : EReal) * ((Optimization.supEnvelope Set.univ F (0 + t • h) : EReal) -
          (Optimization.supEnvelope Set.univ F 0 : EReal)) = _
        rw [← EReal.coe_sub, hf0, sub_zero, hf_sc, ← EReal.coe_mul, ← mul_assoc,
          inv_mul_cancel₀ ht.ne', one_mul]
      exact le_antisymm (iInf₂_le_of_le 1 zero_lt_one (hterm 1 zero_lt_one).le)
        (le_iInf₂ fun t ht ↦ (hterm t ht).ge)
    rw [hdir, EReal.coe_le_coe_iff]
    have hsq : (h 0) ^ 2 + (h 1) ^ 2 = 1 := by
      have h1 : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
      have h2 := EuclideanSpace.real_norm_sq_eq h
      rw [h1, one_pow, Fin.sum_univ_two] at h2; exact h2.symm
    have hsum_sq : (h 0 + h 1) ^ 2 ≤ 2 := by have h0 : 0 ≤ (h 0 - h 1) ^ 2 := sq_nonneg _; linarith
    have hsum_ge : -Real.sqrt 2 ≤ h 0 + h 1 := by
      have habs : |h 0 + h 1| ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt hsum_sq
      exact (abs_le.1 habs).1
    have hmax2 : h 0 + h 1 ≤ 2 * max (h 0) (h 1) := by
      linarith [le_max_left (h 0) (h 1), le_max_right (h 0) (h 1)]
    dsimp only [c]; linarith
  have habs_all : ∀ z : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal c ≤ (sphereMinDirDeriv fE z).abs := fun z ↦
    ofReal_le_ereal_abs_of_le_neg_coe (by positivity) (hs_all_le z)
  have hinf_gt : ENNReal.ofReal (1 / 2) <
      ⨅ x₀ ∈ frontier (solSet fE), (sphereMinDirDeriv fE x₀).abs :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hc_gt)
      (le_iInf₂ fun x₀ _ ↦ habs_all x₀)
  have hqc : QualificationQC fE (1 / 2) := by
    rw [qualificationQC_iff]
    intro z _ _ _ _
    have hle := Filter.le_liminf_of_le (f := Filter.atTop)
      (u := fun k : ℕ ↦ (sphereMinDirDeriv fE (z k)).abs)
      (by isBoundedDefault) (Filter.Eventually.of_forall fun k ↦ habs_all (z k))
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hc_gt) hle
  have hmod_pos : 0 < globalErrorBoundModulus fE := by
    have h1_le : ENNReal.ofReal 1 ≤ globalErrorBoundModulus fE := by
      rw [globalErrorBoundModulus_def]
      refine le_iInf₂ fun τ hτ ↦ le_iInf fun hglob ↦ ?_
      set p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      have hp₁_inf : ENNReal.ofReal 1 ≤ Metric.infEDist p₁ (solSet fE) := by
        refine Metric.le_infEDist.2 fun y hy ↦ ?_
        rw [mem_solSet_iff] at hy
        have hy0 : y 0 ≤ 0 := (le_max_left _ _).trans (by simpa [fE, hf_eq] using hy)
        have hcomp : 1 ≤ dist p₁ y := by
          rw [dist_eq_norm]
          have h0 : 1 ≤ |p₁ 0 - y 0| := by
            have hp : p₁ 0 = 1 := rfl
            rw [hp]; exact le_trans (by linarith) (le_abs_self (1 - y 0))
          exact h0.trans (by
            simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - y) (0 : Fin 2))
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hcomp
      have hgp := (hasGlobalErrorBoundWith_iff.1 hglob) p₁
      have hfp : (max (fE p₁) 0).toENNReal = ENNReal.ofReal 1 := by
        have hval : fE p₁ = 1 := by simp [fE, hf_eq, p₁]
        rw [hval, max_eq_left zero_le_one, ← EReal.coe_one, EReal.real_coe_toENNReal]
      rw [hfp, ENNReal.ofReal_one, mul_one] at hgp
      exact hp₁_inf.trans hgp
    exact lt_of_lt_of_le (by simp) h1_le
  have hmod_lt : globalErrorBoundModulus fE < ⊤ := by
    have hglob : HasGlobalErrorBoundWith fE 2 := by
      rw [hasGlobalErrorBoundWith_iff]
      intro x
      rcases le_or_gt (max (x 0) (x 1)) 0 with hx0 | hx_pos
      · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 (by simpa [fE, hf_eq] using hx0))]
        exact zero_le
      · set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![min (x 0) 0, min (x 1) 0]
        have hq : q ∈ solSet fE := mem_solSet_iff.2 (by
          simp only [fE, hf_eq, EReal.coe_nonpos, max_le_iff, q, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          exact ⟨min_le_right _ _, min_le_right _ _⟩)
        have hdist_sq : dist x q ^ 2 ≤ (2 * max (x 0) (x 1)) ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcomp (i : Fin 2) (hi : x i ≤ max (x 0) (x 1)) :
              (x i - min (x i) 0) ^ 2 ≤ (max (x 0) (x 1)) ^ 2 := by
            rcases le_total (x i) 0 with hx | hx
            · rw [min_eq_left hx, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
            · rw [min_eq_right hx, sub_zero]; exact sq_le_sq' (by linarith) hi
          have h0 := hcomp 0 (le_max_left _ _)
          have h1 := hcomp 1 (le_max_right _ _)
          nlinarith [sq_nonneg (max (x 0) (x 1))]
        have hdist : dist x q ≤ 2 * max (x 0) (x 1) :=
          (sq_le_sq₀ dist_nonneg (by positivity)).1 hdist_sq
        refine (Metric.infEDist_le_edist_of_mem hq).trans ?_
        rw [edist_dist]
        refine (ENNReal.ofReal_le_ofReal hdist).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num)]; congr 1
        have hfx : fE x = ((max (x 0) (x 1) : ℝ) : EReal) := by simp [fE, hf_eq]
        rw [hfx, max_eq_left (EReal.coe_nonneg.2 hx_pos.le), EReal.real_coe_toENNReal]
    exact (globalErrorBoundModulus_le (by norm_num) hglob).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hF_conv, hF_cont, hf_gamma, ⟨0, h0_mem⟩, ⟨0, h0_fr⟩, hbry, hf₀, hsphere_0, hinf_gt,
    hqc, hmod_pos, hmod_lt⟩

end Papers.arxiv_2110_11818
end
end
