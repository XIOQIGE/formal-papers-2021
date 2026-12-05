module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.LqpRegularizerCore
public import Papers.arxiv_2103_16752.LqpRegularizer
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Constructions
import Mathlib.Tactic.FieldSimp

/-!
# Variational Inequality Characterization and Step Inequalities (`arXiv:2103.16752` §2)

Saddle-point and monotone variational inequality equivalence for the structured multi-block
convex optimization problem, and the prediction and correction step inequalities for `ADMM-LQP`.

## Main declarations

- `viOp_skew`, `isSaddlePoint_iff_isVISol`, `isVISol_iff_minty`, `convex_isVISol`: equivalence
  between saddle points of `\mathcal{L}` and `\mathrm{VI}(\Theta, \mathcal{J}, \mathcal{W})`.
- `prediction_step_vi`: prediction step variational inequality.
- `correction_step_eq`: correction step linear relation.

## Source correspondence

- `main.tex` Section 2.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

private lemma inner_toEuclideanLin_transpose {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma toEuclideanLin_diag_apply {d : ℕ} (p : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Matrix.toEuclideanLin (Matrix.diagonal p) u j = p j * u j := by
  change (Matrix.diagonal p *ᵥ u.ofLp) j = p j * u j
  simp [Matrix.mulVec_diagonal]

private lemma toEuclideanLin_mul_apply {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Skew-symmetry of `\mathcal{J}`:
`\langle \mathbf{w} - \bar{\mathbf{w}}, \mathcal{J}(\mathbf{w}) -
  \mathcal{J}(\bar{\mathbf{w}})\rangle = 0`. -/
theorem viOp_skew {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w wBar : VarW p n d m) :
    innerW (w - wBar) (viOp A B b w - viOp A B b wBar) = 0 := by
  simp only [innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viOp_fst, viOp_snd_fst,
    viOp_snd_snd]
  have hx_term :
      (∑ i : Fin p, inner ℝ (w.1 i - wBar.1 i)
        (-(Matrix.toEuclideanLin (A i)ᵀ w.2.2) - -(Matrix.toEuclideanLin (A i)ᵀ wBar.2.2))) =
      -inner ℝ (w.2.2 - wBar.2.2) (blockMul A w.1 - blockMul A wBar.1) := by
    have hstep : ∀ i : Fin p,
        inner ℝ (w.1 i - wBar.1 i)
          (-(Matrix.toEuclideanLin (A i)ᵀ w.2.2) - -(Matrix.toEuclideanLin (A i)ᵀ wBar.2.2)) =
        -inner ℝ (w.2.2 - wBar.2.2) (Matrix.toEuclideanLin (A i) (w.1 i - wBar.1 i)) := by
      intro i
      have h1 : -(Matrix.toEuclideanLin (A i)ᵀ w.2.2) - -(Matrix.toEuclideanLin (A i)ᵀ wBar.2.2) =
          -(Matrix.toEuclideanLin (A i)ᵀ (w.2.2 - wBar.2.2)) := by
        rw [map_sub]
        abel
      rw [h1, inner_neg_right, inner_toEuclideanLin_transpose, real_inner_comm]
    simp_rw [hstep]
    rw [Finset.sum_neg_distrib, ← inner_sum]
    congr 2
    simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
  have hy_term :
      inner ℝ (w.2.1 - wBar.2.1)
        (-(Matrix.toEuclideanLin Bᵀ w.2.2) - -(Matrix.toEuclideanLin Bᵀ wBar.2.2)) =
      -inner ℝ (w.2.2 - wBar.2.2)
        (Matrix.toEuclideanLin B w.2.1 - Matrix.toEuclideanLin B wBar.2.1) := by
    have h1 : -(Matrix.toEuclideanLin Bᵀ w.2.2) - -(Matrix.toEuclideanLin Bᵀ wBar.2.2) =
        -(Matrix.toEuclideanLin Bᵀ (w.2.2 - wBar.2.2)) := by
      rw [map_sub]
      abel
    rw [h1, inner_neg_right, inner_toEuclideanLin_transpose, real_inner_comm, map_sub]
  have hlam_term :
      inner ℝ (w.2.2 - wBar.2.2)
        ((blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b) -
          (blockMul A wBar.1 + Matrix.toEuclideanLin B wBar.2.1 - b)) =
      inner ℝ (w.2.2 - wBar.2.2) (blockMul A w.1 - blockMul A wBar.1) +
        inner ℝ (w.2.2 - wBar.2.2)
          (Matrix.toEuclideanLin B w.2.1 - Matrix.toEuclideanLin B wBar.2.1) := by
    have h1 : (blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b) -
        (blockMul A wBar.1 + Matrix.toEuclideanLin B wBar.2.1 - b) =
        (blockMul A w.1 - blockMul A wBar.1) +
          (Matrix.toEuclideanLin B w.2.1 - Matrix.toEuclideanLin B wBar.2.1) := by abel
    rw [h1, inner_add_right]
  linarith

/-- Equivalence between saddle points of the Lagrangian and solutions of
`\mathrm{VI}(\Theta, \mathcal{J}, \mathcal{W})` (Section 2, lines 285–305). -/
theorem isSaddlePoint_iff_isVISol {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : VarW p n d m} :
    IsSaddlePoint A B b f g Y wStar ↔ IsVISol A B b f g Y wStar := by
  rw [isSaddlePoint_iff, isVISol_iff]
  refine and_congr_right fun hwStar ↦ ?_
  let r : EuclideanSpace ℝ (Fin n) :=
    blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b
  have h_dual_eq : (∀ lam : EuclideanSpace ℝ (Fin n),
      lagrangian A B b f g wStar.1 wStar.2.1 lam ≤
        lagrangian A B b f g wStar.1 wStar.2.1 wStar.2.2) ↔ r = 0 := by
    constructor
    · intro hdual
      have h1 := hdual (wStar.2.2 - r)
      simp only [lagrangian_def, sub_le_sub_iff_left, inner_sub_left] at h1
      have hnorm : inner ℝ r r ≤ 0 := by linarith
      rw [real_inner_self_nonpos] at hnorm
      exact hnorm
    · rintro hr lam
      simp only [lagrangian_def]
      have hr' : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b = 0 := hr
      rw [hr']
      simp
  constructor
  · rintro ⟨hdual, hprimal⟩ w hw
    have hr0 : r = 0 := h_dual_eq.mp hdual
    have hp := hprimal w.1 w.2.1 hw.1 hw.2
    have hr0' : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b = 0 := hr0
    simp only [lagrangian_def, primalObj_def, thetaObj_apply, innerW_def, Prod.fst_sub,
      Prod.snd_sub, Pi.sub_apply, viOp_fst, viOp_snd_fst, viOp_snd_snd, hr0', inner_zero_right,
      sub_zero, add_zero] at hp ⊢
    have hx_adj :
        (∑ i : Fin p, inner ℝ (w.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) =
        -inner ℝ wStar.2.2 (blockMul A w.1 - blockMul A wStar.1) := by
      simp_rw [inner_neg_right, inner_toEuclideanLin_transpose]
      rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
      congr 2
      simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
    have hy_adj :
        inner ℝ (w.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2)) =
        -inner ℝ wStar.2.2 (Matrix.toEuclideanLin B w.2.1 -
          Matrix.toEuclideanLin B wStar.2.1) := by
      rw [inner_neg_right, inner_toEuclideanLin_transpose, real_inner_comm, map_sub]
    have hres_diff :
        blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b =
        (blockMul A w.1 - blockMul A wStar.1) +
          (Matrix.toEuclideanLin B w.2.1 - Matrix.toEuclideanLin B wStar.2.1) := by
      calc
        blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b
          = (blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b) -
              (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) := by
              rw [hr0', sub_zero]
        _ = (blockMul A w.1 - blockMul A wStar.1) +
              (Matrix.toEuclideanLin B w.2.1 - Matrix.toEuclideanLin B wStar.2.1) := by abel
    have hinner_diff :
        inner ℝ wStar.2.2 (blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b) =
        inner ℝ wStar.2.2 (blockMul A w.1 - blockMul A wStar.1) +
          inner ℝ wStar.2.2 (Matrix.toEuclideanLin B w.2.1 -
            Matrix.toEuclideanLin B wStar.2.1) := by
      rw [hres_diff, inner_add_right]
    linarith
  · intro hvi
    have hr0 : r = 0 := by
      have h1 := hvi (wStar.1, wStar.2.1, wStar.2.2 - r) ⟨hwStar.1, hwStar.2⟩
      simp only [thetaObj_apply, sub_self, innerW_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, inner_zero_left, Finset.sum_const_zero, zero_add, viOp_snd_snd] at h1
      have hnorm : inner ℝ r r ≤ 0 := by
        have : wStar.2.2 - r - wStar.2.2 = -r := by abel
        rw [this, inner_neg_left] at h1
        linarith
      rw [real_inner_self_nonpos] at hnorm
      exact hnorm
    have hr0' : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b = 0 := hr0
    refine ⟨h_dual_eq.mpr hr0, fun x y hx hy ↦ ?_⟩
    have h1 := hvi (x, y, wStar.2.2) ⟨hx, hy⟩
    simp only [lagrangian_def, primalObj_def, thetaObj_apply, innerW_def, Prod.fst_sub,
      Prod.snd_sub, Pi.sub_apply, sub_self, inner_zero_left, add_zero, viOp_fst, viOp_snd_fst,
      hr0', inner_zero_right, sub_zero] at h1 ⊢
    have hx_adj :
        (∑ i : Fin p, inner ℝ (x i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) =
        -inner ℝ wStar.2.2 (blockMul A x - blockMul A wStar.1) := by
      simp_rw [inner_neg_right, inner_toEuclideanLin_transpose]
      rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
      congr 2
      simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
    have hy_adj :
        inner ℝ (y - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2)) =
        -inner ℝ wStar.2.2 (Matrix.toEuclideanLin B y - Matrix.toEuclideanLin B wStar.2.1) := by
      rw [inner_neg_right, inner_toEuclideanLin_transpose, real_inner_comm, map_sub]
    have hres_diff :
        blockMul A x + Matrix.toEuclideanLin B y - b =
        (blockMul A x - blockMul A wStar.1) +
          (Matrix.toEuclideanLin B y - Matrix.toEuclideanLin B wStar.2.1) := by
      calc
        blockMul A x + Matrix.toEuclideanLin B y - b
          = (blockMul A x + Matrix.toEuclideanLin B y - b) -
              (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) := by
              rw [hr0', sub_zero]
        _ = (blockMul A x - blockMul A wStar.1) +
              (Matrix.toEuclideanLin B y - Matrix.toEuclideanLin B wStar.2.1) := by abel
    have hinner_diff :
        inner ℝ wStar.2.2 (blockMul A x + Matrix.toEuclideanLin B y - b) =
        inner ℝ wStar.2.2 (blockMul A x - blockMul A wStar.1) +
          inner ℝ wStar.2.2 (Matrix.toEuclideanLin B y - Matrix.toEuclideanLin B wStar.2.1) := by
      rw [hres_diff, inner_add_right]
    linarith

/-- Minty reformulation of `\mathrm{VI}(\Theta, \mathcal{J},
  \mathcal{W})`. -/
theorem isVISol_iff_minty {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : VarW p n d m} :
    IsVISol A B b f g Y wStar ↔
      wStar ∈ feasibleSet m Y ∧
      ∀ w ∈ feasibleSet m Y,
        0 ≤ thetaObj f g w - thetaObj f g wStar + innerW (w - wStar) (viOp A B b w) := by
  rw [isVISol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  have hskew := viOp_skew A B b w wStar
  have heq : innerW (w - wStar) (viOp A B b w) = innerW (w - wStar) (viOp A B b wStar) := by
    have : innerW (w - wStar) (viOp A B b w - viOp A B b wStar) =
        innerW (w - wStar) (viOp A B b w) - innerW (w - wStar) (viOp A B b wStar) :=
      innerW_sub_right _ _ _
    linarith
  rw [heq]

/-- Convexity of the solution set `\mathcal{W}^*` of `\mathrm{VI}(\Theta, \mathcal{J},
  \mathcal{W})`
(Remark 1, line 352). -/
theorem convex_isVISol {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Convex ℝ Y)
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Y g) :
    Convex ℝ {wStar | IsVISol A B b f g Y wStar} := by
  intro w₁ hw₁ w₂ hw₂ a b₀ ha hb₀ hab
  rw [Set.mem_ofPred_eq, isVISol_iff_minty] at hw₁ hw₂ ⊢
  refine ⟨⟨fun i ↦ convex_nonnegOrthant (m i) (hw₁.1.1 i) (hw₂.1.1 i) ha hb₀ hab,
    hY hw₁.1.2 hw₂.1.2 ha hb₀ hab⟩, fun w hw ↦ ?_⟩
  have h1 := hw₁.2 w hw
  have h2 := hw₂.2 w hw
  have htheta : thetaObj f g (a • w₁ + b₀ • w₂) ≤ a * thetaObj f g w₁ + b₀ * thetaObj f g w₂ := by
    simp only [thetaObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply]
    have hsum : (∑ i : Fin p, f i (a • w₁.1 i + b₀ • w₂.1 i)) ≤
        ∑ i : Fin p, (a * f i (w₁.1 i) + b₀ * f i (w₂.1 i)) :=
      Finset.sum_le_sum fun i _ ↦ (hf i).2 (hw₁.1.1 i) (hw₂.1.1 i) ha hb₀ hab
    have hg_le : g (a • w₁.2.1 + b₀ • w₂.2.1) ≤ a * g w₁.2.1 + b₀ * g w₂.2.1 :=
      hg.2 hw₁.1.2 hw₂.1.2 ha hb₀ hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    linarith
  have hcomb_w : w - (a • w₁ + b₀ • w₂) = a • (w - w₁) + b₀ • (w - w₂) := by
    calc
      w - (a • w₁ + b₀ • w₂) = (a + b₀) • w - (a • w₁ + b₀ • w₂) := by rw [hab, one_smul]
      _ = a • (w - w₁) + b₀ • (w - w₂) := by module
  have hcomb_obj : thetaObj f g w - (a * thetaObj f g w₁ + b₀ * thetaObj f g w₂) =
      a * (thetaObj f g w - thetaObj f g w₁) + b₀ * (thetaObj f g w - thetaObj f g w₂) := by
    calc
      thetaObj f g w - (a * thetaObj f g w₁ + b₀ * thetaObj f g w₂) =
          (a + b₀) * thetaObj f g w - (a * thetaObj f g w₁ + b₀ * thetaObj f g w₂) := by
        rw [hab, one_mul]
      _ = a * (thetaObj f g w - thetaObj f g w₁) + b₀ * (thetaObj f g w - thetaObj f g w₂) := by
        ring
  rw [hcomb_w, innerW_add_left, innerW_smul_left, innerW_smul_left]
  have hlin1 : 0 ≤ a * (thetaObj f g w - thetaObj f g w₁ + innerW (w - w₁) (viOp A B b w)) :=
    mul_nonneg ha h1
  have hlin2 : 0 ≤ b₀ * (thetaObj f g w - thetaObj f g w₂ + innerW (w - w₂) (viOp A B b w)) :=
    mul_nonneg hb₀ h2
  linarith

/-- Componentwise variational inequality characterization of `\mathrm{VI}(\Theta, \mathcal{J},
  \mathcal{W})` (Section 2, lines 294–305). -/
theorem isVISol_iff_components {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : VarW p n d m} :
    IsVISol A B b f g Y wStar ↔
      (∀ i : Fin p, wStar.1 i ∈ nonnegOrthant (m i) ∧
        ∀ xi ∈ nonnegOrthant (m i),
          0 ≤ f i xi - f i (wStar.1 i) +
            inner ℝ (xi - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) ∧
      (wStar.2.1 ∈ Y ∧
        ∀ y ∈ Y,
          0 ≤ g y - g wStar.2.1 +
            inner ℝ (y - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2))) ∧
      (∀ lam : EuclideanSpace ℝ (Fin n),
        0 ≤ inner ℝ (lam - wStar.2.2)
          (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b)) := by
  rw [isVISol_iff]
  constructor
  · rintro ⟨⟨hxStar, hyStar⟩, hvi⟩
    refine ⟨fun i ↦ ⟨hxStar i, fun xi hxi ↦ ?_⟩, ⟨hyStar, fun y hy ↦ ?_⟩, fun lam ↦ ?_⟩
    · let xTest : PrimalX p m := Function.update wStar.1 i xi
      have hxTest : ∀ j : Fin p, xTest j ∈ nonnegOrthant (m j) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simpa [xTest] using hxi
        · simpa [xTest, hji] using hxStar j
      have h1 := hvi (xTest, wStar.2.1, wStar.2.2) ⟨hxTest, hyStar⟩
      have hf_diff : (∑ j : Fin p, f j (xTest j)) - (∑ j : Fin p, f j (wStar.1 j)) =
          f i xi - f i (wStar.1 i) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [xTest]
        · intro j _ hji
          simp [xTest, hji]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hinner_diff :
          (∑ j : Fin p, inner ℝ (xTest j - wStar.1 j)
            (-(Matrix.toEuclideanLin (A j)ᵀ wStar.2.2))) =
          inner ℝ (xi - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) := by
        rw [Finset.sum_eq_single i]
        · simp [xTest]
        · intro j _ hji
          simp [xTest, hji]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        sub_self, Prod.fst_zero, Prod.snd_zero, inner_zero_left, add_zero, viOp_fst] at h1
      rw [hinner_diff] at h1
      linarith
    · have h1 := hvi (wStar.1, y, wStar.2.2) ⟨hxStar, hy⟩
      simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        sub_self, inner_zero_left, Finset.sum_const_zero, zero_add, add_zero, viOp_snd_fst] at h1
      linarith
    · have h1 := hvi (wStar.1, wStar.2.1, lam) ⟨hxStar, hyStar⟩
      simp only [thetaObj_apply, sub_self, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        inner_zero_left, Finset.sum_const_zero, zero_add, viOp_snd_snd] at h1
      exact h1
  · rintro ⟨hx, ⟨hyStar, hy⟩, hlam⟩
    refine ⟨⟨fun i ↦ (hx i).1, hyStar⟩, fun w hw ↦ ?_⟩
    have hx_sum : 0 ≤ ∑ i : Fin p,
        (f i (w.1 i) - f i (wStar.1 i) +
          inner ℝ (w.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) :=
      Finset.sum_nonneg fun i _ ↦ (hx i).2 (w.1 i) (hw.1 i)
    have hy_w := hy w.2.1 hw.2
    have hlam_w := hlam w.2.2
    simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      viOp_fst, viOp_snd_fst, viOp_snd_snd, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at hx_sum ⊢
    linarith

private lemma hasGradientAt_neg_inner_right {k : ℕ}
    (g0 x : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun z ↦ -inner ℝ z g0) (-g0) x := by
  rw [hasGradientAt_iff_tendsto]
  have hzero : (fun z : EuclideanSpace ℝ (Fin k) ↦
      ‖z - x‖⁻¹ * ‖(-inner ℝ z g0) - (-inner ℝ x g0) - inner ℝ (-g0) (z - x)‖) =
      fun _ ↦ 0 := by
    ext z
    have h1 : (-inner ℝ z g0) - (-inner ℝ x g0) - inner ℝ (-g0) (z - x) = 0 := by
      rw [inner_neg_left, real_inner_comm (z - x) g0, inner_sub_left]
      ring
    rw [h1, norm_zero, mul_zero]
  rw [hzero]
  exact tendsto_const_nhds

private lemma hasGradientAt_add_local {k : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin k) → ℝ}
    {g₁ g₂ x : EuclideanSpace ℝ (Fin k)}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun z ↦ f₁ z + f₂ z) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_tendsto] at h₁ h₂ ⊢
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun z ↦ ?_) (by simpa using h₁.add h₂)
  have hsplit : (f₁ z + f₂ z) - (f₁ x + f₂ x) - inner ℝ (g₁ + g₂) (z - x) =
      (f₁ z - f₁ x - inner ℝ g₁ (z - x)) + (f₂ z - f₂ x - inner ℝ g₂ (z - x)) := by
    rw [inner_add_left]
    ring
  rw [hsplit, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))

private lemma hasGradientAt_const_mul_local {k : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin k) → ℝ}
    {g₁ x : EuclideanSpace ℝ (Fin k)} (c : ℝ)
    (h₁ : HasGradientAt f₁ g₁ x) :
    HasGradientAt (fun z ↦ c * f₁ z) (c • g₁) x := by
  rw [hasGradientAt_iff_tendsto] at h₁ ⊢
  have heq : (fun z : EuclideanSpace ℝ (Fin k) ↦
      ‖z - x‖⁻¹ * ‖c * f₁ z - c * f₁ x - inner ℝ (c • g₁) (z - x)‖) =
      fun z ↦ |c| * (‖z - x‖⁻¹ * ‖f₁ z - f₁ x - inner ℝ g₁ (z - x)‖) := by
    ext z
    have hsub : c * f₁ z - c * f₁ x - inner ℝ (c • g₁) (z - x) =
        c * (f₁ z - f₁ x - inner ℝ g₁ (z - x)) := by
      rw [inner_smul_left, conj_trivial]
      ring
    rw [hsub, norm_mul, Real.norm_eq_abs]
    ring
  rw [heq]
  simpa using h₁.const_mul |c|

private lemma hasGradientAt_quad_penalty {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ)
    (lam rem : EuclideanSpace ℝ (Fin n))
    (c β : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt
      (fun u ↦ c - inner ℝ lam (Matrix.toEuclideanLin M u + rem) +
        (β / 2) * ‖Matrix.toEuclideanLin M u + rem‖ ^ 2)
      (-(Matrix.toEuclideanLin Mᵀ lam) +
        β • Matrix.toEuclideanLin Mᵀ (Matrix.toEuclideanLin M z + rem)) z := by
  rw [hasGradientAt_iff_tendsto]
  let ML : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hML : ∀ v, ML v = Matrix.toEuclideanLin M v := fun _ ↦ rfl
  let C : ℝ := (|β| / 2) * ‖ML‖ ^ 2
  have hlim : Filter.Tendsto (fun u : EuclideanSpace ℝ (Fin k) ↦ C * ‖u - z‖)
      (nhds z) (nhds 0) := by
    have hsub_cont : Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u - z‖) :=
      (continuous_id.sub continuous_const).norm
    simpa using tendsto_const_nhds.mul (hsub_cont.tendsto z)
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun u ↦ ?_) hlim
  let rz : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin M z + rem
  let dh : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin M (u - z)
  have hu_split : Matrix.toEuclideanLin M u + rem = rz + dh := by
    dsimp [rz, dh]
    rw [map_sub]
    abel
  have hsq_exp : ‖rz + dh‖ ^ 2 - ‖rz‖ ^ 2 = 2 * inner ℝ rz dh + ‖dh‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_comm dh rz]
    ring
  have hgrad_ip :
      inner ℝ (-(Matrix.toEuclideanLin Mᵀ lam) + β • Matrix.toEuclideanLin Mᵀ rz) (u - z) =
      -inner ℝ lam dh + β * inner ℝ rz dh := by
    rw [inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
      real_inner_comm (u - z) (Matrix.toEuclideanLin Mᵀ lam),
      inner_toEuclideanLin_transpose M,
      real_inner_comm (u - z) (Matrix.toEuclideanLin Mᵀ rz),
      inner_toEuclideanLin_transpose M]
    dsimp [dh]
    rw [real_inner_comm dh lam, real_inner_comm dh rz]
  have hrem_eq :
      (c - inner ℝ lam (Matrix.toEuclideanLin M u + rem) +
          (β / 2) * ‖Matrix.toEuclideanLin M u + rem‖ ^ 2) -
        (c - inner ℝ lam (Matrix.toEuclideanLin M z + rem) +
          (β / 2) * ‖Matrix.toEuclideanLin M z + rem‖ ^ 2) -
        inner ℝ (-(Matrix.toEuclideanLin Mᵀ lam) +
          β • Matrix.toEuclideanLin Mᵀ (Matrix.toEuclideanLin M z + rem)) (u - z) =
      (β / 2) * ‖dh‖ ^ 2 := by
    change (c - inner ℝ lam (Matrix.toEuclideanLin M u + rem) +
        (β / 2) * ‖Matrix.toEuclideanLin M u + rem‖ ^ 2) -
      (c - inner ℝ lam rz + (β / 2) * ‖rz‖ ^ 2) -
      inner ℝ (-(Matrix.toEuclideanLin Mᵀ lam) + β • Matrix.toEuclideanLin Mᵀ rz) (u - z) = _
    rw [hu_split, inner_add_right, hgrad_ip]
    linarith [congrArg (fun t ↦ (β / 2) * t) hsq_exp]
  rw [hrem_eq]
  have hdh_le : ‖dh‖ ^ 2 ≤ ‖ML‖ ^ 2 * ‖u - z‖ ^ 2 := by
    have h1 : ‖dh‖ ≤ ‖ML‖ * ‖u - z‖ := by
      simpa [dh, hML] using ML.le_opNorm (u - z)
    have h2 := pow_le_pow_left₀ (norm_nonneg dh) h1 2
    simpa [mul_pow] using h2
  have hnorm_rem : ‖(β / 2) * ‖dh‖ ^ 2‖ ≤ C * ‖u - z‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ‖dh‖)]
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdh_le (div_nonneg (abs_nonneg β) (by norm_num : (0 : ℝ) ≤ 2))
  by_cases huz : ‖u - z‖ = 0
  · rw [huz, inv_zero, zero_mul, mul_zero]
  · have huz_pos : 0 < ‖u - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huz)
    calc
      ‖u - z‖⁻¹ * ‖(β / 2) * ‖dh‖ ^ 2‖
        ≤ ‖u - z‖⁻¹ * (C * ‖u - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_rem (inv_nonneg.mpr (le_of_lt huz_pos))
      _ = C * ‖u - z‖ := by
          field_simp [ne_of_gt huz_pos]

/-- Equivalence between `\mathrm{VI}(\Theta, \mathcal{J}, \mathcal{W})` and the structured gradient
variational inequality `\langle \mathbf{w} - \mathbf{w}^*, \hat{\mathcal{J}}(\mathbf{w}^*) \rangle`
`\ge 0` when `f_i` and `g` are convex and differentiable (`Remark 1`, lines 328–342). -/
theorem isVISol_iff_structured_grad_vi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Convex ℝ Y)
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Y g)
    {wStar : VarW p n d m}
    {gradF : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))}
    {gradG : EuclideanSpace ℝ (Fin d)}
    (hgradF : ∀ i : Fin p, HasGradientAt (f i) (gradF i) (wStar.1 i))
    (hgradG : HasGradientAt g gradG wStar.2.1) :
    IsVISol A B b f g Y wStar ↔
      wStar ∈ feasibleSet m Y ∧
      ∀ w ∈ feasibleSet m Y,
        0 ≤ innerW (w - wStar)
          (fun i ↦ gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2,
           gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2,
           blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) := by
  have hx_iff : ∀ i : Fin p,
      (wStar.1 i ∈ nonnegOrthant (m i) ∧
        ∀ xi ∈ nonnegOrthant (m i),
          0 ≤ f i xi - f i (wStar.1 i) +
            inner ℝ (xi - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) ↔
      (wStar.1 i ∈ nonnegOrthant (m i) ∧
        ∀ xi ∈ nonnegOrthant (m i),
          0 ≤ inner ℝ (xi - wStar.1 i) (gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) := by
    intro i
    let lin_i : EuclideanSpace ℝ (Fin (m i)) → ℝ :=
      fun xi ↦ -inner ℝ xi (Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)
    have hlin_conv : ConvexOn ℝ (nonnegOrthant (m i)) lin_i := by
      refine ⟨convex_nonnegOrthant (m i), fun u _ v _ a b₀ ha hb₀ _ ↦ ?_⟩
      simp only [lin_i, inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
      linarith
    have hlin_grad :
        HasGradientAt lin_i (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) (wStar.1 i) :=
      hasGradientAt_neg_inner_right _ _
    have h1 := isMinOn_add_iff_vi (convex_nonnegOrthant (m i)) (hf i) hlin_conv hlin_grad
    have h2 := isMinOn_add_iff_vi (convex_nonnegOrthant (m i))
      (convexOn_const 0 (convex_nonnegOrthant (m i)))
      ((hf i).add hlin_conv) (hasGradientAt_add_local (hgradF i) hlin_grad)
    have hsame_min : (fun x ↦ (0 : ℝ) + (f i + lin_i) x) = (fun x ↦ f i x + lin_i x) := by
      ext x
      simp
    rw [hsame_min] at h2
    have hcomb := h1.symm.trans h2
    simpa [sub_eq_add_neg] using hcomb
  have hy_iff :
      (wStar.2.1 ∈ Y ∧
        ∀ y ∈ Y,
          0 ≤ g y - g wStar.2.1 +
            inner ℝ (y - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2))) ↔
      (wStar.2.1 ∈ Y ∧
        ∀ y ∈ Y,
          0 ≤ inner ℝ (y - wStar.2.1) (gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2)) := by
    let lin_y : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ -inner ℝ y (Matrix.toEuclideanLin Bᵀ wStar.2.2)
    have hlin_conv : ConvexOn ℝ Y lin_y := by
      refine ⟨hY, fun u _ v _ a b₀ ha hb₀ _ ↦ ?_⟩
      simp only [lin_y, inner_add_left, inner_smul_left, conj_trivial, smul_eq_mul]
      linarith
    have hlin_grad : HasGradientAt lin_y (-(Matrix.toEuclideanLin Bᵀ wStar.2.2)) wStar.2.1 :=
      hasGradientAt_neg_inner_right _ _
    have h1 := isMinOn_add_iff_vi hY hg hlin_conv hlin_grad
    have h2 := isMinOn_add_iff_vi hY (convexOn_const 0 hY)
      (hg.add hlin_conv) (hasGradientAt_add_local hgradG hlin_grad)
    have hsame_min : (fun y ↦ (0 : ℝ) + (g + lin_y) y) = (fun y ↦ g y + lin_y y) := by
      ext y
      simp
    rw [hsame_min] at h2
    have hcomb := h1.symm.trans h2
    simpa [sub_eq_add_neg] using hcomb
  rw [isVISol_iff_components]
  have hcomp_grad :
      ((∀ i : Fin p, wStar.1 i ∈ nonnegOrthant (m i) ∧
        ∀ xi ∈ nonnegOrthant (m i),
          0 ≤ inner ℝ (xi - wStar.1 i) (gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) ∧
      (wStar.2.1 ∈ Y ∧
        ∀ y ∈ Y,
          0 ≤ inner ℝ (y - wStar.2.1) (gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2)) ∧
      (∀ lam : EuclideanSpace ℝ (Fin n),
        0 ≤ inner ℝ (lam - wStar.2.2)
          (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b))) ↔
      (wStar ∈ feasibleSet m Y ∧
        ∀ w ∈ feasibleSet m Y,
          0 ≤ innerW (w - wStar)
            (fun i ↦ gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2,
             gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2,
             blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b)) := by
    have hzero_vi := @isVISol_iff_components p n d m A B b
      (fun i xi ↦ inner ℝ xi (gradF i)) (fun y ↦ inner ℝ y gradG) Y wStar
    rw [isVISol_iff] at hzero_vi
    have hleft_iff :
        ((∀ i : Fin p, wStar.1 i ∈ nonnegOrthant (m i) ∧
          ∀ xi ∈ nonnegOrthant (m i),
            0 ≤ inner ℝ (xi - wStar.1 i) (gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) ∧
        (wStar.2.1 ∈ Y ∧
          ∀ y ∈ Y,
            0 ≤ inner ℝ (y - wStar.2.1) (gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2)) ∧
        (∀ lam : EuclideanSpace ℝ (Fin n),
          0 ≤ inner ℝ (lam - wStar.2.2)
            (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b))) ↔
        ((∀ i : Fin p, wStar.1 i ∈ nonnegOrthant (m i) ∧
          ∀ xi ∈ nonnegOrthant (m i),
            0 ≤ inner ℝ xi (gradF i) - inner ℝ (wStar.1 i) (gradF i) +
              inner ℝ (xi - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2))) ∧
        (wStar.2.1 ∈ Y ∧
          ∀ y ∈ Y,
            0 ≤ inner ℝ y gradG - inner ℝ wStar.2.1 gradG +
              inner ℝ (y - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2))) ∧
        (∀ lam : EuclideanSpace ℝ (Fin n),
          0 ≤ inner ℝ (lam - wStar.2.2)
            (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b))) := by
      refine and_congr (forall_congr' fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun xi _ ↦ ?_)
        (and_congr (and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_) Iff.rfl)
      · have h1 : inner ℝ (xi - wStar.1 i) (gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2) =
            inner ℝ xi (gradF i) - inner ℝ (wStar.1 i) (gradF i) +
              inner ℝ (xi - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) := by
          rw [inner_sub_right, inner_neg_right, inner_sub_left]
          ring
        rw [h1]
      · have h1 : inner ℝ (y - wStar.2.1) (gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2) =
            inner ℝ y gradG - inner ℝ wStar.2.1 gradG +
              inner ℝ (y - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2)) := by
          rw [inner_sub_right, inner_neg_right, inner_sub_left]
          ring
        rw [h1]
    have hright_iff :
        (wStar ∈ feasibleSet m Y ∧
          ∀ w ∈ feasibleSet m Y,
            0 ≤ thetaObj (fun i xi ↦ inner ℝ xi (gradF i)) (fun y ↦ inner ℝ y gradG) w -
              thetaObj (fun i xi ↦ inner ℝ xi (gradF i)) (fun y ↦ inner ℝ y gradG) wStar +
              innerW (w - wStar) (viOp A B b wStar)) ↔
        (wStar ∈ feasibleSet m Y ∧
          ∀ w ∈ feasibleSet m Y,
            0 ≤ innerW (w - wStar)
              (fun i ↦ gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2,
               gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2,
               blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b)) := by
      refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
      have hterm :
          thetaObj (fun i xi ↦ inner ℝ xi (gradF i)) (fun y ↦ inner ℝ y gradG) w -
            thetaObj (fun i xi ↦ inner ℝ xi (gradF i)) (fun y ↦ inner ℝ y gradG) wStar +
            innerW (w - wStar) (viOp A B b wStar) =
          innerW (w - wStar)
            (fun i ↦ gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2,
             gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2,
             blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) := by
        simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
          viOp_fst, viOp_snd_fst, viOp_snd_snd]
        have hsum_eq :
            (∑ i : Fin p, inner ℝ (w.1 i - wStar.1 i)
              (gradF i - Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) =
            (∑ i : Fin p, inner ℝ (w.1 i) (gradF i)) -
              (∑ i : Fin p, inner ℝ (wStar.1 i) (gradF i)) +
              ∑ i : Fin p, inner ℝ (w.1 i - wStar.1 i)
                (-(Matrix.toEuclideanLin (A i)ᵀ wStar.2.2)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sub_right, inner_neg_right, inner_sub_left]
          ring
        have hy_eq :
            inner ℝ (w.2.1 - wStar.2.1) (gradG - Matrix.toEuclideanLin Bᵀ wStar.2.2) =
            inner ℝ w.2.1 gradG - inner ℝ wStar.2.1 gradG +
              inner ℝ (w.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wStar.2.2)) := by
          rw [inner_sub_right, inner_neg_right, inner_sub_left]
          ring
        rw [hsum_eq, hy_eq]
        ring
      rw [hterm]
    exact hleft_iff.trans (hzero_vi.symm.trans hright_iff)
  exact (and_congr (forall_congr' hx_iff) (and_congr hy_iff Iff.rfl)).trans hcomp_grad

/-- Lower semicontinuity of `\Theta` on `\mathcal{W}` when each `f_i` is lower semicontinuous on
`\mathbb{R}_+^{m_i}` and `g` is lower semicontinuous on `\mathcal{Y}`. -/
theorem lowerSemicontinuousOn_thetaObj {p n d : ℕ} {m : Fin p → ℕ}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ i : Fin p, LowerSemicontinuousOn (f i) (nonnegOrthant (m i)))
    (hg : LowerSemicontinuousOn g Y) :
    LowerSemicontinuousOn (thetaObj (n := n) f g) (feasibleSet m Y) := by
  intro u hu c hc
  let δ : ℝ := (thetaObj f g u - c) / ((p : ℝ) + 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact div_pos (sub_pos.mpr hc) (by positivity)
  have hx_ev : ∀ i : Fin p, ∀ᶠ z in nhdsWithin u (feasibleSet m Y),
      f i (u.1 i) - δ < f i (z.1 i) := by
    intro i
    have hproj_cont : ContinuousWithinAt (fun z : VarW p n d m ↦ z.1 i) (feasibleSet m Y) u :=
      ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp
        continuous_fst).continuousWithinAt
    have htend : Filter.Tendsto (fun z : VarW p n d m ↦ z.1 i)
        (nhdsWithin u (feasibleSet m Y)) (nhdsWithin (u.1 i) (nonnegOrthant (m i))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hproj_cont
        (eventually_nhdsWithin_of_forall fun z hz ↦ hz.1 i)
    exact htend.eventually (hf i (u.1 i) (hu.1 i) (f i (u.1 i) - δ) (by linarith))
  have hy_ev : ∀ᶠ z in nhdsWithin u (feasibleSet m Y), g u.2.1 - δ < g z.2.1 := by
    have hproj_cont : ContinuousWithinAt (fun z : VarW p n d m ↦ z.2.1) (feasibleSet m Y) u :=
      (continuous_fst.comp continuous_snd).continuousWithinAt
    have htend : Filter.Tendsto (fun z : VarW p n d m ↦ z.2.1)
        (nhdsWithin u (feasibleSet m Y)) (nhdsWithin u.2.1 Y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hproj_cont
        (eventually_nhdsWithin_of_forall fun z hz ↦ hz.2)
    exact htend.eventually (hg u.2.1 hu.2 (g u.2.1 - δ) (by linarith))
  filter_upwards [Filter.eventually_all.mpr hx_ev, hy_ev] with z hz_x hz_y
  have hsum_le : (∑ i : Fin p, (f i (u.1 i) - δ)) ≤ ∑ i : Fin p, f i (z.1 i) :=
    Finset.sum_le_sum fun i _ ↦ le_of_lt (hz_x i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  have hgap : c < thetaObj f g u - ((p : ℝ) + 1) * δ := by
    have h1 : ((p : ℝ) + 1) * δ < ((p : ℝ) + 2) * δ := by linarith
    have h2 : ((p : ℝ) + 2) * δ = thetaObj f g u - c := by
      dsimp [δ]
      field_simp [show ((p : ℝ) + 2) ≠ 0 by positivity]
    linarith
  simp only [thetaObj_apply] at hgap ⊢
  linarith

/-- Dual Minty intersection representation of the solution set `\mathcal{W}^*`
(`Remark 1`, line 354). -/
theorem setOf_isVISol_eq_biInter {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d))) :
    {wStar | IsVISol A B b f g Y wStar} =
      feasibleSet m Y ∩
        ⋂ w ∈ feasibleSet m Y,
          {wHat | 0 ≤ thetaObj f g w - thetaObj f g wHat + innerW (w - wHat) (viOp A B b w)} := by
  ext wStar
  simp [isVISol_iff_minty]

/-- Closedness of the solution set `\mathcal{W}^*` under closedness of `\mathcal{Y}` and lower
semicontinuity of `f_i` on `\mathbb{R}_+^{m_i}` and `g` on `\mathcal{Y}` (`Remark 1`, line 354). -/
theorem isClosed_isVISol {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : IsClosed Y)
    (hf : ∀ i : Fin p, LowerSemicontinuousOn (f i) (nonnegOrthant (m i)))
    (hg : LowerSemicontinuousOn g Y) :
    IsClosed {wStar | IsVISol A B b f g Y wStar} := by
  have hfeas : IsClosed (feasibleSet (n := n) m Y) := by
    have h1 : IsClosed {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} := by
      have heq : {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} =
          ⋂ i : Fin p, {w : VarW p n d m | w.1 i ∈ nonnegOrthant (m i)} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ (isClosed_nonnegOrthant (m i)).preimage
        ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp continuous_fst)
    have h2 : IsClosed {w : VarW p n d m | w.2.1 ∈ Y} :=
      hY.preimage (continuous_fst.comp continuous_snd)
    exact h1.inter h2
  rw [isClosed_iff_clusterPt]
  intro wStar hcl
  have hwStar_feas : wStar ∈ feasibleSet m Y := by
    rw [isClosed_iff_clusterPt] at hfeas
    exact hfeas wStar (hcl.mono (Filter.principal_mono.mpr fun _ hw ↦ hw.1))
  change IsVISol A B b f g Y wStar
  rw [isVISol_iff_minty]
  refine ⟨hwStar_feas, fun w hw ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let L : ℝ := thetaObj f g w + innerW (w - wStar) (viOp A B b w)
  have hL_def : L = thetaObj f g w + innerW (w - wStar) (viOp A B b w) := rfl
  have hL_lt : L < thetaObj f g wStar := by linarith [hL_def, hlt]
  let mid : ℝ := (L + thetaObj f g wStar) / 2
  have hmid_def : mid = (L + thetaObj f g wStar) / 2 := rfl
  have hmid_gt : L < mid := by linarith [hmid_def, hL_lt]
  have hmid_lt : mid < thetaObj f g wStar := by linarith [hmid_def, hL_lt]
  have hlsc := lowerSemicontinuousOn_thetaObj (n := n) hf hg wStar hwStar_feas mid hmid_lt
  rw [Filter.Eventually, mem_nhdsWithin] at hlsc
  obtain ⟨U1, hU1_open, hwU1, hU1_sub⟩ := hlsc
  have haff_cont : Continuous (fun z : VarW p n d m ↦
      thetaObj f g w + innerW (w - z) (viOp A B b w)) := by
    have hsum_cont : ∀ (s : Finset (Fin p)),
        Continuous (fun z : VarW p n d m ↦
          ∑ i ∈ s, inner ℝ (w.1 i - z.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ w.2.2))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        have h1 : (fun z : VarW p n d m ↦
            ∑ j ∈ insert i s, inner ℝ (w.1 j - z.1 j) (-(Matrix.toEuclideanLin (A j)ᵀ w.2.2))) =
            fun z ↦ inner ℝ (w.1 i - z.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ w.2.2)) +
              ∑ j ∈ s, inner ℝ (w.1 j - z.1 j) (-(Matrix.toEuclideanLin (A j)ᵀ w.2.2)) := by
          ext z; exact Finset.sum_insert hi
        rw [h1]
        exact ((continuous_const.sub
          ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp
            continuous_fst)).inner continuous_const).add ih
    simp only [innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viOp_fst]
    refine continuous_const.add (((hsum_cont Finset.univ).add
      ((continuous_const.sub (continuous_fst.comp continuous_snd)).inner continuous_const)).add
      ((continuous_const.sub (continuous_snd.comp continuous_snd)).inner continuous_const))
  let U2 : Set (VarW p n d m) :=
    {z | thetaObj f g w + innerW (w - z) (viOp A B b w) < mid}
  have hU2_open : IsOpen U2 := isOpen_lt haff_cont continuous_const
  have hwU2 : wStar ∈ U2 := hmid_gt
  obtain ⟨z, ⟨hzU1, hzU2⟩, hz_sol⟩ :=
    clusterPt_principal_iff.mp hcl (U1 ∩ U2) ((hU1_open.inter hU2_open).mem_nhds ⟨hwU1, hwU2⟩)
  have hz_minty := (isVISol_iff_minty.mp hz_sol).2 w hw
  have hz_gt : mid < thetaObj f g z := hU1_sub ⟨hzU1, hz_sol.1⟩
  have hz_lt : thetaObj f g w + innerW (w - z) (viOp A B b w) < mid := hzU2
  linarith

/-- Equivalence between minimizing the `ADMM-LQP` `y`-subproblem augmented Lagrangian over
`\mathcal{Y}` (Section 1, line 216) and its first-order variational inequality. -/
theorem admm_y_subproblem_min_iff_vi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Convex ℝ Y)
    (hg : ConvexOn ℝ Y g)
    {β : ℝ} (hβ : 0 ≤ β)
    (xNext : PrimalX p m)
    (lamHalf : EuclideanSpace ℝ (Fin n))
    (yNext : EuclideanSpace ℝ (Fin d)) :
    (yNext ∈ Y ∧ IsMinOn (fun y ↦ augLag A B b f g β xNext y lamHalf) Y yNext) ↔
      (yNext ∈ Y ∧ ∀ y ∈ Y,
        0 ≤ g y - g yNext +
          inner ℝ (y - yNext)
            (-(Matrix.toEuclideanLin Bᵀ lamHalf) +
              β • Matrix.toEuclideanLin Bᵀ
                (blockMul A xNext + Matrix.toEuclideanLin B yNext - b))) := by
  let c0 : EuclideanSpace ℝ (Fin n) := blockMul A xNext - b
  let hy : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (∑ i : Fin p, f i (xNext i)) - inner ℝ lamHalf (c0 + Matrix.toEuclideanLin B y) +
      (β / 2) * ‖c0 + Matrix.toEuclideanLin B y‖ ^ 2
  have haug_eq : (fun y ↦ augLag A B b f g β xNext y lamHalf) = fun y ↦ g y + hy y := by
    ext y
    simp only [augLag_def, lagrangian_def, primalObj_def, hy, c0]
    have hadd : blockMul A xNext - b + Matrix.toEuclideanLin B y =
        blockMul A xNext + Matrix.toEuclideanLin B y - b := by abel
    rw [hadd]
    ring
  have hhy_conv : ConvexOn ℝ Y hy := by
    refine ⟨hY, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
    simp only [hy, smul_eq_mul]
    have hlin : c0 + Matrix.toEuclideanLin B (a • u + b₀ • v) =
        a • (c0 + Matrix.toEuclideanLin B u) + b₀ • (c0 + Matrix.toEuclideanLin B v) := by
      calc
        c0 + Matrix.toEuclideanLin B (a • u + b₀ • v)
          = (a + b₀) • c0 + Matrix.toEuclideanLin B (a • u + b₀ • v) := by rw [hab, one_smul]
        _ = a • (c0 + Matrix.toEuclideanLin B u) + b₀ • (c0 + Matrix.toEuclideanLin B v) := by
            simp only [map_add, map_smul]
            module
    have hquad : ‖a • (c0 + Matrix.toEuclideanLin B u) +
        b₀ • (c0 + Matrix.toEuclideanLin B v)‖ ^ 2 ≤
        a * ‖c0 + Matrix.toEuclideanLin B u‖ ^ 2 +
          b₀ * ‖c0 + Matrix.toEuclideanLin B v‖ ^ 2 := by
      let z1 := c0 + Matrix.toEuclideanLin B u
      let z2 := c0 + Matrix.toEuclideanLin B v
      have hdiff : a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2 - ‖a • z1 + b₀ • z2‖ ^ 2 =
          a * b₀ * ‖z1 - z2‖ ^ 2 := by
        calc
          a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2 - ‖a • z1 + b₀ • z2‖ ^ 2
            = (a + b₀) * (a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2) - ‖a • z1 + b₀ • z2‖ ^ 2 := by
                rw [hab, one_mul]
          _ = a * b₀ * ‖z1 - z2‖ ^ 2 := by
                simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
                  inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                  conj_trivial, real_inner_comm z2 z1]
                ring
      have hnn : 0 ≤ a * b₀ * ‖z1 - z2‖ ^ 2 := by positivity
      linarith
    have hmul_quad := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ β / 2)
    have hconst_lin : (a + b₀) * (∑ i : Fin p, f i (xNext i)) = ∑ i : Fin p, f i (xNext i) := by
      rw [hab, one_mul]
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
    linarith
  have hhy_grad : HasGradientAt hy
      (-(Matrix.toEuclideanLin Bᵀ lamHalf) +
        β • Matrix.toEuclideanLin Bᵀ (blockMul A xNext + Matrix.toEuclideanLin B yNext - b))
      yNext := by
    have hq := hasGradientAt_quad_penalty B lamHalf c0 (∑ i : Fin p, f i (xNext i)) β yNext
    have hc0_fn :
        (fun y ↦ (∑ i : Fin p, f i (xNext i)) -
            inner ℝ lamHalf (Matrix.toEuclideanLin B y + c0) +
          (β / 2) * ‖Matrix.toEuclideanLin B y + c0‖ ^ 2) = hy := by
      ext y
      dsimp [hy]
      rw [add_comm (Matrix.toEuclideanLin B y) c0]
    have hc0_pt : Matrix.toEuclideanLin B yNext + c0 =
        blockMul A xNext + Matrix.toEuclideanLin B yNext - b := by
      dsimp [c0]
      abel
    rwa [hc0_fn, hc0_pt] at hq
  rw [haug_eq]
  exact isMinOn_add_iff_vi hY hg hhy_conv hhy_grad

/-- Equivalence between minimizing the `ADMM-LQP` `x_i`-subproblem objective
`\mathcal{L}_\beta(x_1^k, \dots, x_i, \dots, x_p^k, y^k, \lambda^k) + r_i d(x_i, x_i^k)` over
`x_i \in \mathbb{R}_+^{m_i}` (Section 1, line 212) and strict positivity `x_i^{k+1} \in
\mathbb{R}_{++}^{m_i}` together with the subproblem variational inequality. -/
theorem admm_x_subproblem_min_iff_vi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin p)
    (hfi : ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    {r : Fin p → ℝ} (hri : 0 < r i)
    {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (xk : PrimalX p m) (hxk : xk i ∈ posOrthant (m i))
    (yk : EuclideanSpace ℝ (Fin d))
    (lamk : EuclideanSpace ℝ (Fin n))
    (xiNext : EuclideanSpace ℝ (Fin (m i))) :
    (xiNext ∈ nonnegOrthant (m i) ∧
      IsMinOn (fun xi ↦
        (augLag A B b f g β (Function.update xk i xi) yk lamk : EReal) +
          (r i : EReal) * lqpReg μ (xk i) xi) (nonnegOrthant (m i)) xiNext) ↔
    (xiNext ∈ posOrthant (m i) ∧
      ∀ x ∈ nonnegOrthant (m i),
        0 ≤ f i x - f i xiNext +
          inner ℝ (x - xiNext)
            (-(Matrix.toEuclideanLin (A i)ᵀ lamk) +
              β • Matrix.toEuclideanLin (A i)ᵀ
                (Matrix.toEuclideanLin (A i) xiNext +
                  (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (xk j)) +
                  Matrix.toEuclideanLin B yk - b) +
              r i • lqpGrad μ (xk i) xiNext)) := by
  let rem : EuclideanSpace ℝ (Fin n) :=
    (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (xk j)) +
      Matrix.toEuclideanLin B yk - b
  let fRest : ℝ := (∑ j : Fin p, if j = i then 0 else f j (xk j)) + g yk
  have hblock_upd : ∀ xi : EuclideanSpace ℝ (Fin (m i)),
      blockMul A (Function.update xk i xi) + Matrix.toEuclideanLin B yk - b =
      Matrix.toEuclideanLin (A i) xi + rem := by
    intro xi
    have hsum : blockMul A (Function.update xk i xi) =
        Matrix.toEuclideanLin (A i) xi +
          ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (xk j) := by
      rw [blockMul_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
        have hji : j = i := by
          by_contra hne
          exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        simp [hji])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji]
    rw [hsum]
    dsimp [rem]
    abel
  have hobj_upd : ∀ xi : EuclideanSpace ℝ (Fin (m i)),
      primalObj f g (Function.update xk i xi) yk = f i xi + fRest := by
    intro xi
    rw [primalObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have herase : (∑ j ∈ Finset.univ.erase i, f j (Function.update xk i xi j)) =
        ∑ j : Fin p, if j = i then 0 else f j (xk j) := by
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
        have hji : j = i := by
          by_contra hne
          exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        simp [hji])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji]
    rw [herase]
    dsimp [fRest]
    ring
  let hSmooth : EuclideanSpace ℝ (Fin (m i)) → ℝ := fun xi ↦
    fRest - inner ℝ lamk (Matrix.toEuclideanLin (A i) xi + rem) +
      (β / 2) * ‖Matrix.toEuclideanLin (A i) xi + rem‖ ^ 2 +
      r i * lqpRegVal μ (xk i) xi
  have haug_real : ∀ xi : EuclideanSpace ℝ (Fin (m i)),
      augLag A B b f g β (Function.update xk i xi) yk lamk + r i * lqpRegVal μ (xk i) xi =
      f i xi + hSmooth xi := by
    intro xi
    simp only [augLag_def, lagrangian_def, hobj_upd, hblock_upd, hSmooth]
    ring
  have hhSmooth_conv : ConvexOn ℝ (posOrthant (m i)) hSmooth := by
    have hquad_part : ConvexOn ℝ (posOrthant (m i)) (fun xi ↦
        fRest - inner ℝ lamk (Matrix.toEuclideanLin (A i) xi + rem) +
          (β / 2) * ‖Matrix.toEuclideanLin (A i) xi + rem‖ ^ 2) := by
      refine ⟨convex_posOrthant (m i), fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hlin : Matrix.toEuclideanLin (A i) (a • u + b₀ • v) + rem =
          a • (Matrix.toEuclideanLin (A i) u + rem) +
            b₀ • (Matrix.toEuclideanLin (A i) v + rem) := by
        calc
          Matrix.toEuclideanLin (A i) (a • u + b₀ • v) + rem
            = Matrix.toEuclideanLin (A i) (a • u + b₀ • v) + (a + b₀) • rem := by
                rw [hab, one_smul]
          _ = a • (Matrix.toEuclideanLin (A i) u + rem) +
                b₀ • (Matrix.toEuclideanLin (A i) v + rem) := by
                simp only [map_add, map_smul]
                module
      let z1 := Matrix.toEuclideanLin (A i) u + rem
      let z2 := Matrix.toEuclideanLin (A i) v + rem
      have hq : ‖a • z1 + b₀ • z2‖ ^ 2 ≤ a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2 := by
        have hdiff : a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2 - ‖a • z1 + b₀ • z2‖ ^ 2 =
            a * b₀ * ‖z1 - z2‖ ^ 2 := by
          calc
            a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2 - ‖a • z1 + b₀ • z2‖ ^ 2
              = (a + b₀) * (a * ‖z1‖ ^ 2 + b₀ * ‖z2‖ ^ 2) - ‖a • z1 + b₀ • z2‖ ^ 2 := by
                  rw [hab, one_mul]
            _ = a * b₀ * ‖z1 - z2‖ ^ 2 := by
                  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
                    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                    conj_trivial, real_inner_comm z2 z1]
                  ring
        have hnn : 0 ≤ a * b₀ * ‖z1 - z2‖ ^ 2 := by positivity
        linarith
      have hmul_q := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β / 2)
      have hc : (a + b₀) * fRest = fRest := by rw [hab, one_mul]
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp [z1, z2] at hmul_q
      linarith
    exact hquad_part.add ((convexOn_lqpRegVal hμ hxk).smul (le_of_lt hri))
  have hhSmooth_grad : ∀ {z : EuclideanSpace ℝ (Fin (m i))}, z ∈ posOrthant (m i) →
      HasGradientAt hSmooth
        (-(Matrix.toEuclideanLin (A i)ᵀ lamk) +
          β • Matrix.toEuclideanLin (A i)ᵀ (Matrix.toEuclideanLin (A i) z + rem) +
          r i • lqpGrad μ (xk i) z) z := by
    intro z hz
    exact hasGradientAt_add_local
      (hasGradientAt_quad_penalty (A i) lamk rem fRest β z)
      (hasGradientAt_const_mul_local (r i) (hasGradientAt_lqpRegVal μ hxk hz))
  constructor
  · rintro ⟨hxi_nn, hmin⟩
    have hxi_pos : xiNext ∈ posOrthant (m i) := by
      by_contra hnot
      have hval_top : (augLag A B b f g β (Function.update xk i xiNext) yk lamk : EReal) +
          (r i : EReal) * lqpReg μ (xk i) xiNext = ⊤ := by
        rw [lqpReg_of_not_mem μ (xk i) hnot, EReal.coe_mul_top_of_pos hri, EReal.coe_add_top]
      have hle_xk :
          (augLag A B b f g β (Function.update xk i xiNext) yk lamk : EReal) +
            (r i : EReal) * lqpReg μ (xk i) xiNext ≤
          (augLag A B b f g β (Function.update xk i (xk i)) yk lamk : EReal) +
            (r i : EReal) * lqpReg μ (xk i) (xk i) :=
        hmin (posOrthant_subset_nonnegOrthant (m i) hxk)
      rw [hval_top, lqpReg_of_mem μ (xk i) hxk, ← EReal.coe_mul, ← EReal.coe_add, top_le_iff]
        at hle_xk
      exact EReal.coe_ne_top _ hle_xk
    have hmin_pos : IsMinOn (fun xi ↦ f i xi + hSmooth xi) (posOrthant (m i)) xiNext := by
      intro x hx
      have hle :
          (augLag A B b f g β (Function.update xk i xiNext) yk lamk : EReal) +
            (r i : EReal) * lqpReg μ (xk i) xiNext ≤
          (augLag A B b f g β (Function.update xk i x) yk lamk : EReal) +
            (r i : EReal) * lqpReg μ (xk i) x :=
        hmin (posOrthant_subset_nonnegOrthant (m i) hx)
      rw [lqpReg_of_mem μ (xk i) hxi_pos, lqpReg_of_mem μ (xk i) hx,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, haug_real, haug_real] at hle
      exact hle
    have hvi_pos := (isMinOn_add_iff_vi (convex_posOrthant (m i))
      (hfi.subset (posOrthant_subset_nonnegOrthant (m i)) (convex_posOrthant (m i)))
      hhSmooth_conv (hhSmooth_grad hxi_pos)).mp ⟨hxi_pos, hmin_pos⟩
    refine ⟨hxi_pos, fun x hx ↦ ?_⟩
    let wMid : EuclideanSpace ℝ (Fin (m i)) := (1 / 2 : ℝ) • xiNext + (1 / 2 : ℝ) • x
    have hwMid_pos : wMid ∈ posOrthant (m i) := by
      intro j
      simp only [wMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : 0 < xiNext j := hxi_pos j
      have h2 : 0 ≤ x j := hx j
      linarith
    have hmid_vi := hvi_pos.2 wMid hwMid_pos
    have hf_mid : f i wMid ≤ (1 / 2 : ℝ) * f i xiNext + (1 / 2 : ℝ) * f i x := by
      simpa [wMid, smul_eq_mul] using
        hfi.2 (posOrthant_subset_nonnegOrthant (m i) hxi_pos) hx
          (by norm_num) (by norm_num) (by norm_num)
    have hsub_mid : wMid - xiNext = (1 / 2 : ℝ) • (x - xiNext) := by
      dsimp [wMid]
      module
    rw [hsub_mid, inner_smul_left, conj_trivial] at hmid_vi
    have hrem_eq : Matrix.toEuclideanLin (A i) xiNext + rem =
        Matrix.toEuclideanLin (A i) xiNext +
          (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (xk j)) +
          Matrix.toEuclideanLin B yk - b := by
      dsimp [rem]
      abel
    rw [hrem_eq] at hmid_vi
    linarith
  · rintro ⟨hxi_pos, hvi⟩
    refine ⟨posOrthant_subset_nonnegOrthant (m i) hxi_pos, fun x hx ↦ ?_⟩
    change (augLag A B b f g β (Function.update xk i xiNext) yk lamk : EReal) +
        (r i : EReal) * lqpReg μ (xk i) xiNext ≤
      (augLag A B b f g β (Function.update xk i x) yk lamk : EReal) +
        (r i : EReal) * lqpReg μ (xk i) x
    by_cases hx_pos : x ∈ posOrthant (m i)
    · have hmin_pos := (isMinOn_add_iff_vi (convex_posOrthant (m i))
        (hfi.subset (posOrthant_subset_nonnegOrthant (m i)) (convex_posOrthant (m i)))
        hhSmooth_conv (hhSmooth_grad hxi_pos)).mpr
        ⟨hxi_pos, fun z hz ↦ by
          have hz_vi := hvi z (posOrthant_subset_nonnegOrthant (m i) hz)
          have hrem_eq : Matrix.toEuclideanLin (A i) xiNext + rem =
              Matrix.toEuclideanLin (A i) xiNext +
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (xk j)) +
                Matrix.toEuclideanLin B yk - b := by
            dsimp [rem]
            abel
          rwa [hrem_eq]⟩
      have hle_real : f i xiNext + hSmooth xiNext ≤ f i x + hSmooth x := hmin_pos.2 hx_pos
      rw [lqpReg_of_mem μ (xk i) hxi_pos, lqpReg_of_mem μ (xk i) hx_pos,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, haug_real, haug_real]
      exact hle_real
    · rw [lqpReg_of_not_mem μ (xk i) hx_pos, EReal.coe_mul_top_of_pos hri, EReal.coe_add_top]
      exact le_top

/-- Prediction step variational inequality for `ADMM-LQP` (`Lemma 3`). -/
theorem prediction_step_vi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ : ℝ} (hμ : 0 < μ)
    {β α τ : ℝ} (hβ : β ≠ 0)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    (k : ℕ) {w : VarW p n d m} (hw : w ∈ feasibleSet m Y) :
    0 ≤ thetaObj f g w - thetaObj f g (wTilde A B b β iter.w k) +
      innerW (w - wTilde A B b β iter.w k)
        (viOp A B b (wTilde A B b β iter.w k) +
          opQ A B r μ β α (wTilde A B b β iter.w k - iter.w k)) +
      innerW (iter.w k - wTilde A B b β iter.w k)
        (opN r μ (iter.w k - wTilde A B b β iter.w k)) := by
  let wt := wTilde A B b β iter.w k
  let wk := iter.w k
  have hx_sum :
      0 ≤ ∑ i : Fin p,
        (f i (w.1 i) - f i (wt.1 i) +
          inner ℝ (w.1 i - wt.1 i)
            ((viOp A B b wt + opQ A B r μ β α (wt - wk)).1 i) +
          inner ℝ (wk.1 i - wt.1 i) ((opN r μ (wk - wt)).1 i)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    let diagR := Matrix.toEuclideanLin (Matrix.diagonal fun _ : Fin (m i) ↦ r i)
    have hdiag_eq : ∀ u : EuclideanSpace ℝ (Fin (m i)), diagR u = r i • u := by
      intro u
      ext j
      simp [diagR, toEuclideanLin_diag_apply]
    let qi : EuclideanSpace ℝ (Fin (m i)) :=
      -(Matrix.toEuclideanLin (A i)ᵀ wk.2.2) +
        β • Matrix.toEuclideanLin (A i)ᵀ
          (Matrix.toEuclideanLin (A i) (wt.1 i) +
            (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) +
            Matrix.toEuclideanLin B wk.2.1 - b)
    have hsol_i : ∀ v ∈ nonnegOrthant (m i), 0 ≤ f i v - f i (wt.1 i) +
        inner ℝ (v - wt.1 i) (qi + diagR (lqpGrad μ (wk.1 i) (wt.1 i))) := by
      intro v hv
      rw [hdiag_eq]
      exact iter.x_succ_vi k i v hv
    have hfund := lqp_vi_fundamental_ineq (q := fun _ ↦ qi) (fun _ : Fin (m i) ↦ hr i) hμ
      (iter.x_succ_pos k i) hsol_i (w.1 i) (hw.1 i)
    rw [hdiag_eq, hdiag_eq] at hfund
    have hgrad_id :
        qi - (1 + μ) • (r i • (wk.1 i - wt.1 i)) =
        (viOp A B b wt + opQ A B r μ β α (wt - wk)).1 i := by
      dsimp [qi]
      have hsplit :
          blockMul A wt.1 =
            Matrix.toEuclideanLin (A i) (wt.1 i) +
              ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j) := by
        simp only [blockMul_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
          have hji : j = i := by
            by_contra hne
            exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          simp [hji])]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      have hlam_tilde : wk.2.2 =
          wt.2.2 + β • (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) := by
        simp only [wt, wTilde_snd_snd, wTilde_fst]
        abel
      have hsum_sub :
          (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) -
          (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j)) =
          -(∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j - wk.1 j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [map_sub]
      have hdiff_sum :
          (Matrix.toEuclideanLin (A i) (wt.1 i) +
            (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) +
            Matrix.toEuclideanLin B wk.2.1 - b) -
          (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) =
          -(∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j - wk.1 j)) := by
        calc
          (Matrix.toEuclideanLin (A i) (wt.1 i) +
              (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) +
              Matrix.toEuclideanLin B wk.2.1 - b) -
            (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b)
            = (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) -
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j)) := by
                rw [hsplit]
                abel
          _ = -(∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j - wk.1 j)) :=
                hsum_sub
      rw [hlam_tilde]
      have hlin_A :
          β • Matrix.toEuclideanLin (A i)ᵀ
            (-(∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wt.1 j - wk.1 j))) =
          -(β • ∑ j : Fin p, if j = i then 0 else
            Matrix.toEuclideanLin ((A i)ᵀ * A j) (wt.1 j - wk.1 j)) := by
        rw [map_neg, smul_neg]
        congr 2
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp
        · rw [toEuclideanLin_mul_apply]
      have h_inner_eq :
          -(Matrix.toEuclideanLin (A i)ᵀ
              (wt.2.2 + β • (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b))) +
            β • Matrix.toEuclideanLin (A i)ᵀ
              (Matrix.toEuclideanLin (A i) (wt.1 i) +
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) +
                Matrix.toEuclideanLin B wk.2.1 - b) =
          -(Matrix.toEuclideanLin (A i)ᵀ wt.2.2) +
            β • Matrix.toEuclideanLin (A i)ᵀ
              ((Matrix.toEuclideanLin (A i) (wt.1 i) +
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) (wk.1 j)) +
                Matrix.toEuclideanLin B wk.2.1 - b) -
               (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b)) := by
        simp only [map_add, map_smul, map_sub]
        module
      rw [h_inner_eq, hdiff_sum, hlin_A]
      have hsmul_r : -((1 + μ) • (r i • (wk.1 i - wt.1 i))) =
          ((1 + μ) * r i) • (wt.1 i - wk.1 i) := by
        module
      calc
        -(Matrix.toEuclideanLin (A i)ᵀ wt.2.2) +
            -(β • ∑ j : Fin p, if j = i then 0 else
              Matrix.toEuclideanLin ((A i)ᵀ * A j) (wt.1 j - wk.1 j)) -
            (1 + μ) • (r i • (wk.1 i - wt.1 i))
          = -(Matrix.toEuclideanLin (A i)ᵀ wt.2.2) +
              (-((1 + μ) • (r i • (wk.1 i - wt.1 i))) -
                β • ∑ j : Fin p, if j = i then 0 else
                  Matrix.toEuclideanLin ((A i)ᵀ * A j) (wt.1 j - wk.1 j)) := by abel
        _ = -(Matrix.toEuclideanLin (A i)ᵀ wt.2.2) +
              (((1 + μ) * r i) • (wt.1 i - wk.1 i) -
                β • ∑ j : Fin p, if j = i then 0 else
                  Matrix.toEuclideanLin ((A i)ᵀ * A j) (wt.1 j - wk.1 j)) := by rw [hsmul_r]
        _ = (viOp A B b wt + opQ A B r μ β α (wt - wk)).1 i := by
              simp only [Prod.fst_add, Pi.add_apply, viOp_fst, opQ_apply_fst, Prod.fst_sub,
                Pi.sub_apply]
    have hinner1 :
        inner ℝ (w.1 i - wt.1 i)
          ((viOp A B b wt + opQ A B r μ β α (wt - wk)).1 i) =
        inner ℝ (w.1 i - wt.1 i) qi -
          (1 + μ) * inner ℝ (wk.1 i - wt.1 i) (r i • (w.1 i - wt.1 i)) := by
      rw [← hgrad_id, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm (w.1 i - wt.1 i) (wk.1 i - wt.1 i)]
    have hN_i :
        inner ℝ (wk.1 i - wt.1 i) ((opN r μ (wk - wt)).1 i) =
        μ * inner ℝ (wk.1 i - wt.1 i) (r i • (wk.1 i - wt.1 i)) := by
      simp only [opN_apply_fst, Prod.fst_sub, Pi.sub_apply, inner_smul_right]
      ring
    have hwt1_i : (iter.w (k + 1)).1 i = wt.1 i := rfl
    rw [hwt1_i] at hfund
    linarith
  have hy_term :
      0 ≤ g w.2.1 - g wt.2.1 +
        inner ℝ (w.2.1 - wt.2.1)
          ((viOp A B b wt + opQ A B r μ β α (wt - wk)).2.1) := by
    have hy_vi := iter.y_succ_vi k w.2.1 hw.2
    have hlam_half :
        iter.lamHalf k = wt.2.2 + (1 - α) • (wk.2.2 - wt.2.2) := by
      have h1 : β • (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) = wk.2.2 - wt.2.2 := by
        simp only [wt, wTilde_snd_snd, wTilde_fst]
        abel
      rw [iter.lamHalf_eq k]
      have h2 : (α * β) • (blockMul A (iter.w (k + 1)).1 +
        Matrix.toEuclideanLin B (iter.w k).2.1 - b) =
          α • (wk.2.2 - wt.2.2) := by
        rw [mul_smul]
        exact congrArg (α • ·) h1
      rw [h2]
      module
    have hres_eq :
        β • (blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) =
          (wk.2.2 - wt.2.2) + β • Matrix.toEuclideanLin B (wt.2.1 - wk.2.1) := by
      have h1 : β • (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) = wk.2.2 - wt.2.2 := by
        simp only [wt, wTilde_snd_snd, wTilde_fst]
        abel
      have h2 : (blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) =
          (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) +
            Matrix.toEuclideanLin B (wt.2.1 - wk.2.1) := by
        rw [map_sub]
        abel
      rw [h2, smul_add, h1]
    have hgrad_y :
        -(Matrix.toEuclideanLin Bᵀ (iter.lamHalf k)) +
          β • Matrix.toEuclideanLin Bᵀ
            (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b) =
        (viOp A B b wt + opQ A B r μ β α (wt - wk)).2.1 := by
      have hwt1 : (iter.w (k + 1)).1 = wt.1 := rfl
      have hwt2 : (iter.w (k + 1)).2.1 = wt.2.1 := rfl
      rw [hwt1, hwt2, hlam_half, ← map_smul, hres_eq, map_add, map_add, map_smul, map_smul,
        ← toEuclideanLin_mul_apply]
      simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, viOp_snd_fst,
        opQ_apply_snd_fst, map_sub]
      module
    rw [← hgrad_y]
    exact hy_vi
  have hlam_term :
      (viOp A B b wt + opQ A B r μ β α (wt - wk)).2.2 = 0 := by
    have h1 : β • (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) = wk.2.2 - wt.2.2 := by
      simp only [wt, wTilde_snd_snd, wTilde_fst]
      abel
    have h2 : (blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) =
        (blockMul A wt.1 + Matrix.toEuclideanLin B wk.2.1 - b) +
          Matrix.toEuclideanLin B (wt.2.1 - wk.2.1) := by
      rw [map_sub]
      abel
    simp only [Prod.snd_add, Prod.snd_sub, viOp_snd_snd, opQ_apply_snd_snd]
    have hscale :
        β • ((blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) +
          (-Matrix.toEuclideanLin B (wt.2.1 - wk.2.1) + β⁻¹ • (wt.2.2 - wk.2.2))) = 0 := by
      rw [h2, smul_add, smul_add, smul_add, smul_neg, h1, smul_smul, mul_inv_cancel₀ hβ, one_smul]
      abel
    exact (smul_eq_zero.mp hscale).resolve_left hβ
  simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, opN_apply_snd_fst, opN_apply_snd_snd, inner_zero_right,
    add_zero] at hx_sum ⊢
  rw [hlam_term, inner_zero_right, add_zero]
  dsimp [wt, wk] at hx_sum hy_term ⊢
  linarith

/-- Correction step relation `\mathbf{w}^{k+1} = \mathbf{w}^k - M(\mathbf{w}^k -
  \tilde{\mathbf{w}}^k)`
(`Lemma 4`). -/
theorem correction_step_eq {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} {μ β α τ : ℝ}
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    (k : ℕ) :
    iter.w (k + 1) = iter.w k - opM B β α τ (iter.w k - wTilde A B b β iter.w k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [opM_apply_fst, wTilde_fst]
  · simp [opM_apply_snd_fst, wTilde_snd_fst]
  · simp only [Prod.fst_sub, Prod.snd_sub, opM_apply_snd_snd, wTilde_snd_snd, wTilde_snd_fst]
    have h1 : blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b =
        (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) +
          Matrix.toEuclideanLin B ((iter.w (k + 1)).2.1 - (iter.w k).2.1) := by
      rw [map_sub]
      abel
    rw [iter.lam_succ_eq k, iter.lamHalf_eq k, h1, smul_add]
    have hsub : (iter.w k).2.2 -
        ((iter.w k).2.2 -
          β • (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b)) =
        β • (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) := by
      abel
    rw [hsub, map_sub, map_sub]
    module

end

end Papers.arxiv_2103_16752
