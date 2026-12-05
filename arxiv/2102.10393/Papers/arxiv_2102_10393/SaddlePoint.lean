module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import PaperLib.Optimization.ADMM.Basic
public import «Papers».arxiv_2102_10393.«NuclearNorm»
public import «Papers».arxiv_2102_10393.«TotalVariation»

/-!
# Augmented Lagrangians and Saddle-Point Optimality Characterization (Theorem 4)

Formalization of Section 3 (`\eqref{eq 3.6}`, `\eqref{3.16}`) and Section 4
(`Tensor-completion.tex:743–754`, Theorem 4, `\eqref{eq 4.1}`) of Bentbib, El Hachimi, Jbilou, and
Ratnani (`arXiv:2102.10393`):

- **Lagrangians, augmented Lagrangians & saddle points (`\eqref{eq 3.6}`, `\eqref{3.16}`,
  `\eqref{eq 4.1}`)**: `lagrangian1`, `augLagrangian1`, `augLagrangian2`, `IsTnnTv1SaddlePoint`,
  `isTnnTv1SaddlePoint_iff_augLagrangian1`, and `IsTnnTv1SaddlePoint.toAdmmSaddlePoint` bridging
  directly to `ADMM.IsAdmmSaddlePoint`.
- **Theorem 4 & solvability (`Tensor-completion.tex:743–754`, `\eqref{eq 4.1}`)**:
  `tnnTv1_optimal_iff_exists_saddlePoint`, proved via geometric Hahn–Banach separation on the
  open epigraph of the continuous convex objective `‖Z‖_* + λ ‖W‖_{2,1}`, together with
  coercive compactness existence `exists_tnnTv1_optimal`, `exists_tnnTv1_saddlePoint`, and the
  `1 × 1 × 1` counterexample `unconstrained_saddlePoint_counterexample` to unconstrained primal
  quantification at `Tensor-completion.tex:746–754`.

## Main declarations

- `lagrangian1`, `augLagrangian1`, `augLagrangian2`.
- `IsTnnTv1SaddlePoint`, `IsTnnTv1SaddlePoint.primal_feasible`,
  `IsTnnTv1SaddlePoint.toAdmmSaddlePoint`, `isTnnTv1SaddlePoint_iff_augLagrangian1`.
- `tnnTv1_optimal_iff_exists_saddlePoint` (Theorem 4), `exists_tnnTv1_optimal`,
  `exists_tnnTv1_saddlePoint`, `unconstrained_saddlePoint_counterexample`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Sections 3 and 4):

- `\eqref{eq 3.6}`, `\eqref{3.16}`: `lagrangian1`, `augLagrangian1`, `augLagrangian2`,
  `isTnnTv1SaddlePoint_iff_augLagrangian1`.
- Section 4 (`Tensor-completion.tex:745`): `exists_tnnTv1_optimal`, `exists_tnnTv1_saddlePoint`.
- Theorem 4 (Section 4, `Tensor-completion.tex:746–754`, `\eqref{eq 4.1}`):
  `IsTnnTv1SaddlePoint`, `tnnTv1_optimal_iff_exists_saddlePoint`,
  `unconstrained_saddlePoint_counterexample`.

## Formalization Notes

- **Observation-subspace restriction in Theorem 4 (`Tensor-completion.tex:746–754`,
  `\eqref{eq 4.1}`, `arXiv:2102.10393v1`)**: `Tensor-completion.tex:746` defines the ambient space
  `𝔼 = ℝ^{n₁×n₂×n₃} × ...` without explicitly restricting `A` to the observation affine subspace
  `{A | sampleProj Ω A = sampleProj Ω M}` (`{A | P_Ω(A) = P_Ω(M)}`) from `\eqref{eq 3.5}`, and
  Theorem 4 (`\eqref{eq 4.1}`, lines 747–754) quantifies over all `(A, Z, W, Q, B) ∈ 𝔼`. Without
  restricting `A` to `{A | sampleProj Ω A = sampleProj Ω M}`, Theorem 4 fails on `1 × 1 × 1`
  tensors with `Ω = Set.univ`, `M = 1`, and `lam = 1`: `AStar = 1` uniquely solves
  `\eqref{eq 3.3}`, yet no `(ZStar, W₁Star, W₂Star, QStar, B₁Star, B₂Star)` satisfies the
  unconstrained saddle-point inequality for `lagrangian1` (evaluating the primal inequality at
  `(A, Z, W₁, W₂) = (0, 0, 0, 0)` yields `1 ≤ 0`); see
  `unconstrained_saddlePoint_counterexample` (proved under standard Lean axioms). Restricting `A`
  to `{A | sampleProj Ω A = sampleProj Ω M}` in `IsTnnTv1SaddlePoint` preserves the equivalence
  in `tnnTv1_optimal_iff_exists_saddlePoint`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

/-! ### 1. Lagrangians, Augmented Lagrangians, and Saddle Points
(`\eqref{eq 3.6}`, `\eqref{eq 4.1}`) -/

section Lagrangians

variable {n₁ n₂ n₃ : ℕ}

/-- Unaugmented Lagrangian `L(A, Z, W, Q, B)` for the split TNN-TV$_1$ problem (`\eqref{eq 3.5}`,
`\eqref{eq 4.1}`). -/
noncomputable def lagrangian1 [NeZero n₁] [NeZero n₂] (lam : ℝ)
    (A Z W₁ W₂ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  tensorNuclearNorm Z + tvSplitObj lam W₁ W₂ +
    tensorInner (A - Z) Q +
    tensorInner (tensorD1_1 A - W₁) B₁ +
    tensorInner (tensorD1_2 A - W₂) B₂'

/-- Augmented Lagrangian `L_{β₁,β₂}(A, Z, W, Q, B)` for TNN-TV$_1$ (`\eqref{eq 3.6}`). -/
noncomputable def augLagrangian1 [NeZero n₁] [NeZero n₂] (lam β₁ β₂ : ℝ)
    (A Z W₁ W₂ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  lagrangian1 lam A Z W₁ W₂ Q B₁ B₂' +
    (β₁ / 2) * tensorFrobNorm (A - Z) ^ 2 +
    (β₂ / 2) * (tensorFrobNorm (tensorD1_1 A - W₁) ^ 2 +
      tensorFrobNorm (tensorD1_2 A - W₂) ^ 2)

/-- Augmented Lagrangian `L^{(2)}_{β₁,β₂}(A, Z, W, Q, B)` for TNN-TV$_2$ (`\eqref{3.16}`). -/
noncomputable def augLagrangian2 [NeZero n₁] [NeZero n₂] (lam β₁ β₂ : ℝ)
    (A Z W₁ W₂ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  tensorNuclearNorm Z + tvSplitObj lam W₁ W₂ +
    tensorInner (A - Z) Q +
    tensorInner (tensorD2_1 A - W₁) B₁ +
    tensorInner (tensorD2_2 A - W₂) B₂' +
    (β₁ / 2) * tensorFrobNorm (A - Z) ^ 2 +
    (β₂ / 2) * (tensorFrobNorm (tensorD2_1 A - W₁) ^ 2 +
      tensorFrobNorm (tensorD2_2 A - W₂) ^ 2)

/-- Saddle-point predicate `\eqref{eq 4.1}` for `lagrangian1` over the observation affine
subspace `{A | sampleProj Ω A = sampleProj Ω M}`. -/
def IsTnnTv1SaddlePoint [NeZero n₁] [NeZero n₂]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ) (lam : ℝ)
    (AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ) : Prop :=
  sampleProj Ω AStar = sampleProj Ω M ∧
    (∀ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ,
      lagrangian1 lam AStar ZStar W₁Star W₂Star Q B₁ B₂' ≤
        lagrangian1 lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star) ∧
    (∀ A Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ,
      sampleProj Ω A = sampleProj Ω M →
        lagrangian1 lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ≤
          lagrangian1 lam A Z W₁ W₂ QStar B₁Star B₂Star)

/-- Every `IsTnnTv1SaddlePoint` satisfies primal feasibility `A* = Z*`, `D_1^1 A* = W_1*`,
`D_1^2 A* = W_2*` (Section 4, `Tensor-completion.tex:770–775`). -/
theorem IsTnnTv1SaddlePoint.primal_feasible [NeZero n₁] [NeZero n₂]
    {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)} {M : Tensor3 n₁ n₂ n₃ ℝ} {lam : ℝ}
    {AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ}
    (hsad : IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star) :
    sampleProj Ω AStar = sampleProj Ω M ∧
      AStar = ZStar ∧ tensorD1_1 AStar = W₁Star ∧ tensorD1_2 AStar = W₂Star := by
  refine ⟨hsad.1, ?_, ?_, ?_⟩
  · have hq := hsad.2.1 (QStar + (AStar - ZStar)) B₁Star B₂Star
    simp only [lagrangian1, tensorInner_add_right] at hq
    have hnorm : tensorFrobNorm (AStar - ZStar) ^ 2 ≤ 0 := by
      rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
    have h0 : tensorFrobNorm (AStar - ZStar) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
    exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)
  · have hb1 := hsad.2.1 QStar (B₁Star + (tensorD1_1 AStar - W₁Star)) B₂Star
    simp only [lagrangian1, tensorInner_add_right] at hb1
    have hnorm : tensorFrobNorm (tensorD1_1 AStar - W₁Star) ^ 2 ≤ 0 := by
      rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
    have h0 : tensorFrobNorm (tensorD1_1 AStar - W₁Star) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
    exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)
  · have hb2 := hsad.2.1 QStar B₁Star (B₂Star + (tensorD1_2 AStar - W₂Star))
    simp only [lagrangian1, tensorInner_add_right] at hb2
    have hnorm : tensorFrobNorm (tensorD1_2 AStar - W₂Star) ^ 2 ≤ 0 := by
      rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
    have h0 : tensorFrobNorm (tensorD1_2 AStar - W₂Star) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
    exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)

/-- Every `IsTnnTv1SaddlePoint` induces a canonical `ADMM.IsAdmmSaddlePoint` on the Euclidean
product space `H₁ × H₂` (`PaperLib.Optimization.ADMM.Basic`). -/
theorem IsTnnTv1SaddlePoint.toAdmmSaddlePoint [NeZero n₁] [NeZero n₂]
    {Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)} {M : Tensor3 n₁ n₂ n₃ ℝ} {lam : ℝ}
    {AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ}
    (hsad : IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star) :
    let H₁ := EuclideanSpace ℝ (Fin n₃ × Fin n₁ × Fin n₂)
    let H₂ := EuclideanSpace ℝ (Fin 3 × Fin n₃ × Fin n₁ × Fin n₂)
    let toH₁ (X : Tensor3 n₁ n₂ n₃ ℝ) : H₁ := WithLp.toLp 2 fun p ↦ X p.1 p.2.1 p.2.2
    let ofH₁ (x : H₁) : Tensor3 n₁ n₂ n₃ ℝ := fun k ↦ Matrix.of fun i j ↦ x.ofLp (k, i, j)
    let toH₂ (Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) : H₂ :=
      WithLp.toLp 2 fun q ↦
        match q.1 with
        | ⟨0, _⟩ => Z q.2.1 q.2.2.1 q.2.2.2
        | ⟨1, _⟩ => W₁ q.2.1 q.2.2.1 q.2.2.2
        | ⟨_ + 2, _⟩ => W₂ q.2.1 q.2.2.1 q.2.2.2
    let ofH₂_0 (z : H₂) : Tensor3 n₁ n₂ n₃ ℝ := fun k ↦ Matrix.of fun i j ↦ z.ofLp (0, k, i, j)
    let ofH₂_1 (z : H₂) : Tensor3 n₁ n₂ n₃ ℝ := fun k ↦ Matrix.of fun i j ↦ z.ofLp (1, k, i, j)
    let ofH₂_2 (z : H₂) : Tensor3 n₁ n₂ n₃ ℝ := fun k ↦ Matrix.of fun i j ↦ z.ofLp (2, k, i, j)
    let f : H₁ → EReal := fun x ↦
      if sampleProj Ω (ofH₁ x) = sampleProj Ω M then 0 else ⊤
    let g : H₂ → EReal := fun z ↦
      ((tensorNuclearNorm (ofH₂_0 z) + tvSplitObj lam (ofH₂_1 z) (ofH₂_2 z) : ℝ) : EReal)
    let Aop : H₁ →L[ℝ] H₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ toH₂ (ofH₁ x) (tensorD1_1 (ofH₁ x)) (tensorD1_2 (ofH₁ x))
          map_add' := fun x y ↦ by
            dsimp only [H₁, H₂] at x y ⊢
            ext ⟨r, k, i, j⟩
            fin_cases r
            · simp [toH₂, ofH₁, PiLp.add_apply]
            · simp [toH₂, ofH₁, tensorD1_1, PiLp.add_apply, Matrix.mul_apply, add_mul,
                Finset.sum_add_distrib]
            · simp [toH₂, ofH₁, tensorD1_2, PiLp.add_apply, Matrix.mul_apply, mul_add,
                Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            dsimp only [H₁, H₂] at x ⊢
            ext ⟨r, k, i, j⟩
            fin_cases r
            · simp [toH₂, ofH₁, PiLp.smul_apply]
            · simp [toH₂, ofH₁, tensorD1_1, PiLp.smul_apply, Matrix.mul_apply, Finset.mul_sum,
                mul_left_comm, mul_comm]
            · simp [toH₂, ofH₁, tensorD1_2, PiLp.smul_apply, Matrix.mul_apply, Finset.mul_sum,
                mul_left_comm] }
    let Bop : H₂ →L[ℝ] H₂ := -ContinuousLinearMap.id ℝ H₂
    ADMM.IsAdmmSaddlePoint f g Aop Bop 0
      (toH₁ AStar) (toH₂ ZStar W₁Star W₂Star) (toH₂ QStar B₁Star B₂Star) := by
  intro H₁ H₂ toH₁ ofH₁ toH₂ ofH₂_0 ofH₂_1 ofH₂_2 f g Aop Bop
  have hof_to₁ (X : Tensor3 n₁ n₂ n₃ ℝ) : ofH₁ (toH₁ X) = X := by
    ext k i j; rfl
  have hof_to₂_0 (Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) : ofH₂_0 (toH₂ Z W₁ W₂) = Z := by
    ext k i j; rfl
  have hof_to₂_1 (Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) : ofH₂_1 (toH₂ Z W₁ W₂) = W₁ := by
    ext k i j; rfl
  have hof_to₂_2 (Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) : ofH₂_2 (toH₂ Z W₁ W₂) = W₂ := by
    ext k i j; rfl
  have hinner_H₂ (A₁ A₂ A₃ B₁ B₂' B₃ : Tensor3 n₁ n₂ n₃ ℝ) :
      inner ℝ (toH₂ A₁ A₂ A₃) (toH₂ B₁ B₂' B₃) =
        tensorInner A₁ B₁ + tensorInner A₂ B₂' + tensorInner A₃ B₃ := by
    dsimp only [H₂]
    simp only [toH₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
      Fin.sum_univ_three, tensorInner]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlag_eq (A Z W₁ W₂ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ)
      (hA : sampleProj Ω A = sampleProj Ω M) :
      ADMM.admmLagrangian f g Aop Bop 0
        (toH₁ A) (toH₂ Z W₁ W₂) (toH₂ Q B₁ B₂') =
        ((lagrangian1 lam A Z W₁ W₂ Q B₁ B₂' : ℝ) : EReal) := by
    rw [ADMM.admmLagrangian_def]
    have hf0 : f (toH₁ A) = 0 := by simp [f, hof_to₁, hA]
    rw [hf0, zero_add]
    have hAop : Aop (toH₁ A) + Bop (toH₂ Z W₁ W₂) - 0 =
        toH₂ (A - Z) (tensorD1_1 A - W₁) (tensorD1_2 A - W₂) := by
      change (toH₂ (ofH₁ (toH₁ A)) (tensorD1_1 (ofH₁ (toH₁ A))) (tensorD1_2 (ofH₁ (toH₁ A))) +
          -toH₂ Z W₁ W₂) - 0 = _
      dsimp only [H₁, H₂]
      ext ⟨r, k, i, j⟩
      fin_cases r <;>
        simp [toH₂, ofH₁, hof_to₁, PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg]
    rw [hAop]
    simp only [g, hof_to₂_0, hof_to₂_1, hof_to₂_2, hinner_H₂, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, lagrangian1]
    rw [tensorInner_comm Q, tensorInner_comm B₁, tensorInner_comm B₂']
    ring
  rw [ADMM.isAdmmSaddlePoint_iff]
  refine ⟨fun lam' ↦ ?_, fun x z ↦ ?_⟩
  · have hlam_eq : toH₂ (ofH₂_0 lam') (ofH₂_1 lam') (ofH₂_2 lam') = lam' := by
      ext ⟨r, k, i, j⟩; fin_cases r <;> rfl
    rw [← hlam_eq, hlag_eq AStar ZStar W₁Star W₂Star _ _ _ hsad.1,
      hlag_eq AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star hsad.1, EReal.coe_le_coe_iff]
    exact hsad.2.1 _ _ _
  · by_cases hA : sampleProj Ω (ofH₁ x) = sampleProj Ω M
    · have hx : toH₁ (ofH₁ x) = x := by ext p; rfl
      have hz : toH₂ (ofH₂_0 z) (ofH₂_1 z) (ofH₂_2 z) = z := by
        ext ⟨r, k, i, j⟩; fin_cases r <;> rfl
      rw [hlag_eq AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star hsad.1,
        ← hx, ← hz, hlag_eq _ _ _ _ QStar B₁Star B₂Star hA, EReal.coe_le_coe_iff]
      exact hsad.2.2 _ _ _ _ hA
    · simp only [ADMM.admmLagrangian_def]
      have hftop : f x = ⊤ := by simp [f, hA]
      rw [hftop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

end Lagrangians

/-! ### 2. Theorem 4: Saddle-Point Characterization of `\eqref{eq 3.3}` (Section 4) -/

section Theorem4

variable {n₁ n₂ n₃ : ℕ}

/-- Convexity of `tvSplitObj lam` for `0 ≤ lam`. -/
private lemma convexOn_tvSplitObj {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (Tensor3 n₁ n₂ n₃ ℝ × Tensor3 n₁ n₂ n₃ ℝ))
      (fun p ↦ tvSplitObj lam p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [tvSplitObj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hlin_rhs :
      a * (lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2)) +
      b * (lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2)) =
      lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        (a * Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2) +
          b * Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₃)) = Finset.univ) fun k _ ↦
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₁)) = Finset.univ) fun i _ ↦
        Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₂)) = Finset.univ) fun j _ ↦ by ring
  rw [hlin_rhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) hlam
  have hterm : Real.sqrt ((a * p.1 k i j + b * q.1 k i j) ^ 2 +
      (a * p.2 k i j + b * q.2 k i j) ^ 2) ≤
      a * Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2) +
        b * Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2) := by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1 k i j, p.2 k i j]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q.1 k i j, q.2 k i j]
    have hu : ‖u‖ = Real.sqrt (p.1 k i j ^ 2 + p.2 k i j ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [u, Fin.sum_univ_two]
    have hv : ‖v‖ = Real.sqrt (q.1 k i j ^ 2 + q.2 k i j ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two]
    have huv : ‖a • u + b • v‖ = Real.sqrt ((a * p.1 k i j + b * q.1 k i j) ^ 2 +
        (a * p.2 k i j + b * q.2 k i j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [u, v, Fin.sum_univ_two]
    rw [← huv, ← hu, ← hv]
    calc ‖a • u + b • v‖
        ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact hterm

/-- Continuity of `tensorNuclearNorm` on `Tensor3 n₁ n₂ n₃ ℝ`. -/
private lemma continuous_tensorNuclearNorm :
    Continuous (tensorNuclearNorm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) := by
  let bcircLin : Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ]
      Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) ℝ :=
    { toFun := bcirc
      map_add' := fun A B ↦ by ext ⟨k, i⟩ ⟨s, j⟩; simp
      map_smul' := fun c A ↦ by ext ⟨k, i⟩ ⟨s, j⟩; simp }
  have hb_cont : Continuous bcircLin := LinearMap.continuous_of_finiteDimensional bcircLin
  exact continuous_const.mul (Matrix.continuous_nuclearNorm.comp hb_cont)

/-- **Theorem 4 (Section 4, `Tensor-completion.tex:747–754`, `\eqref{eq 4.1}` — Wu & Tai 2011)**:
For `lam ≥ 0`, `A*` is an optimal solution of the TNN-TV$_1$ tensor completion problem
`\eqref{eq 3.3}` (`sampleProj Ω A* = sampleProj Ω M` and
`∀ A, sampleProj Ω A = sampleProj Ω M → ‖A*‖_* + λ TV_1(A*) ≤ ‖A‖_* + λ TV_1(A)`)
if and only if there exist `(Z*, W₁*, W₂*)` and `(Q*, B₁*, B₂*)` such that
`(A*, Z*, W₁*, W₂*, Q*, B₁*, B₂*)` is a saddle point of `lagrangian1` (`IsTnnTv1SaddlePoint`). -/
theorem tnnTv1_optimal_iff_exists_saddlePoint [NeZero n₁] [NeZero n₂]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (AStar : Tensor3 n₁ n₂ n₃ ℝ) :
    (sampleProj Ω AStar = sampleProj Ω M ∧
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ, sampleProj Ω A = sampleProj Ω M →
        tensorNuclearNorm AStar + lam * tv1 AStar ≤
          tensorNuclearNorm A + lam * tv1 A) ↔
    ∃ ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ,
      IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    let W := Tensor3 n₁ n₂ n₃ ℝ × Tensor3 n₁ n₂ n₃ ℝ × Tensor3 n₁ n₂ n₃ ℝ
    let Ψ : W → ℝ := fun p ↦ tensorNuclearNorm p.1 + tvSplitObj lam p.2.1 p.2.2
    have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
      have h1 := (convexOn_tensorNuclearNorm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)).2
        (x := p.1) (y := q.1) trivial trivial ha hb hab
      have h2 := (convexOn_tvSplitObj (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hlam).2
        (x := (p.2.1, p.2.2)) (y := (q.2.1, q.2.2)) trivial trivial ha hb hab
      dsimp only [W, Ψ] at ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
      linarith
    have hΨ_cont : Continuous Ψ := by
      have htv_cont : Continuous (fun p : W ↦ tvSplitObj lam p.2.1 p.2.2) := by
        simp only [tvSplitObj]
        fun_prop
      exact (continuous_tensorNuclearNorm.comp continuous_fst).add htv_cont
    let S₁ : Set (W × ℝ) := {q : W × ℝ | Ψ q.1 < q.2}
    let valStar : ℝ := tensorNuclearNorm AStar + lam * tv1 AStar
    let S₂ : Set (W × ℝ) := {q : W × ℝ | ∃ A : Tensor3 n₁ n₂ n₃ ℝ,
      sampleProj Ω A = sampleProj Ω M ∧ q = ((A, tensorD1_1 A, tensorD1_2 A), valStar)}
    have hS₁_open : IsOpen S₁ := isOpen_lt (hΨ_cont.comp continuous_fst) continuous_snd
    have hS₁_conv : Convex ℝ S₁ := by
      rintro ⟨p₁, r₁⟩ hr₁ ⟨p₂, r₂⟩ hr₂ a b ha hb hab
      change Ψ p₁ < r₁ at hr₁
      change Ψ p₂ < r₂ at hr₂
      change Ψ (a • p₁ + b • p₂) < a * r₁ + b * r₂
      have hconv := hΨ_conv.2 (x := p₁) (y := p₂) trivial trivial ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hconv
      by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_add] at hab
        subst hab
        simpa using hr₂
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hlt1 : a * Ψ p₁ < a * r₁ := mul_lt_mul_of_pos_left hr₁ hapos
        have hle2 : b * Ψ p₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hr₂.le hb
        linarith
    have hS₂_conv : Convex ℝ S₂ := by
      rintro q₁ ⟨A₁, hA₁, rfl⟩ q₂ ⟨A₂, hA₂, rfl⟩ a b ha hb hab
      refine ⟨a • A₁ + b • A₂, ?_, ?_⟩
      · ext k i j
        simp only [sampleProj, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        split_ifs with hmem
        · have h1 := congrFun (congrFun (congrFun hA₁ k) i) j
          have h2 := congrFun (congrFun (congrFun hA₂ k) i) j
          simp only [sampleProj, hmem, ↓reduceIte] at h1 h2
          rw [h1, h2, ← add_mul, hab, one_mul]
        · rfl
      · refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
        · ext k i j; simp [tensorD1_1, Matrix.add_mul, Matrix.smul_mul]
        · ext k i j; simp [tensorD1_2, Matrix.mul_add, Matrix.mul_smul]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [← add_mul, hab, one_mul]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro ⟨p, r⟩ hp1 ⟨A, hA, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hvalA : Ψ (A, tensorD1_1 A, tensorD1_2 A) = tensorNuclearNorm A + lam * tv1 A := by
        simp [Ψ, tvSplitObj, tv1, Finset.mul_sum]
      change Ψ (A, tensorD1_1 A, tensorD1_2 A) < valStar at hp1
      rw [hvalA] at hp1
      linarith [hopt A hA]
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open hS₁_conv hS₁_open hS₂_conv hdisj
    let pStar : W := (AStar, tensorD1_1 AStar, tensorD1_2 AStar)
    have hpStar_S₂ : (pStar, valStar) ∈ S₂ := ⟨AStar, hfeas, rfl⟩
    have hΨ_pStar : Ψ pStar = valStar := by
      simp [Ψ, pStar, valStar, tvSplitObj, tv1, Finset.mul_sum]
    have hf01_neg : f (0, 1) < 0 := by
      have h1 : (pStar, valStar + 1) ∈ S₁ := by simp [S₁, hΨ_pStar]
      have hlt := hf1 _ h1
      have hle := hf2 _ hpStar_S₂
      have hlin : f (pStar, valStar + 1) = f (pStar, valStar) + f (0, 1) := by
        rw [← map_add]; congr 1; ext <;> simp
      linarith
    have hu_eq : u = f (pStar, valStar) := by
      refine le_antisymm (hf2 _ hpStar_S₂) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have hpos : 0 < -f (0, 1) := neg_pos.mpr hf01_neg
      let δ : ℝ := ε / (-f (0, 1))
      have hδ : 0 < δ := div_pos hε hpos
      have h1 : (pStar, valStar + δ) ∈ S₁ := by simp [S₁, hΨ_pStar, hδ]
      have hlt := hf1 _ h1
      have hlin : f (pStar, valStar + δ) = f (pStar, valStar) + δ * f (0, 1) := by
        have hdecomp : (pStar, valStar + δ) = (pStar, valStar) + δ • ((0 : W), (1 : ℝ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, smul_eq_mul]
      have hδ_mul : δ * (-f (0, 1)) = ε := div_mul_cancel₀ ε hpos.ne'
      linarith
    let α : ℝ := -f (0, 1)
    have hα_pos : 0 < α := neg_pos.mpr hf01_neg
    let basisT (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) : Tensor3 n₁ n₂ n₃ ℝ :=
      fun k' ↦ Matrix.of fun i' j' ↦ if k' = k ∧ i' = i ∧ j' = j then 1 else 0
    have hbasis_inner (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) (X : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorInner X (basisT k i j) = X k i j := by
      simp only [tensorInner_apply, basisT, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro i' _ hi'; simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    let QStar : Tensor3 n₁ n₂ n₃ ℝ :=
      fun k ↦ Matrix.of fun i j ↦ α⁻¹ * f ((basisT k i j, 0, 0), 0)
    let B₁Star : Tensor3 n₁ n₂ n₃ ℝ :=
      fun k ↦ Matrix.of fun i j ↦ α⁻¹ * f ((0, basisT k i j, 0), 0)
    let B₂Star : Tensor3 n₁ n₂ n₃ ℝ :=
      fun k ↦ Matrix.of fun i j ↦ α⁻¹ * f ((0, 0, basisT k i j), 0)
    have hriesz (Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorInner Z QStar + tensorInner W₁ B₁Star + tensorInner W₂ B₂Star =
          α⁻¹ * f ((Z, W₁, W₂), 0) := by
      have hbasis_sum (X : Tensor3 n₁ n₂ n₃ ℝ) :
          (∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, X k i j • basisT k i j) = X := by
        ext k i j
        simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
          smul_eq_mul, basisT, Matrix.of_apply]
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [hj'.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro i' _ hi'; simp [hi'.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k' _ hk'; simp [hk'.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hdecomp : ((Z, W₁, W₂), (0 : ℝ)) =
          ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
            (Z k i j • ((basisT k i j, 0, 0), (0 : ℝ)) +
             W₁ k i j • ((0, basisT k i j, 0), (0 : ℝ)) +
             W₂ k i j • ((0, 0, basisT k i j), (0 : ℝ))) := by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
        · simpa only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] using
            (hbasis_sum Z).symm
        · simpa only [Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_zero, zero_add, add_zero] using (hbasis_sum W₁).symm
        · simpa only [Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_zero, zero_add] using (hbasis_sum W₂).symm
        · simp [Prod.snd_sum]
      rw [hdecomp]
      simp only [map_sum, map_add, map_smul, smul_eq_mul, Finset.mul_sum, mul_add]
      simp only [tensorInner_apply, QStar, B₁Star, B₂Star, Matrix.of_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨AStar, tensorD1_1 AStar, tensorD1_2 AStar, QStar, B₁Star, B₂Star, hfeas, ?_, ?_⟩
    · intro Q B₁ B₂
      simp [lagrangian1, sub_self]
    · intro A Z W₁ W₂ hA
      have hA_S₂ : ((A, tensorD1_1 A, tensorD1_2 A), valStar) ∈ S₂ := ⟨A, hA, rfl⟩
      have hle_A : f (pStar, valStar) ≤ f ((A, tensorD1_1 A, tensorD1_2 A), valStar) := by
        rw [← hu_eq]; exact hf2 _ hA_S₂
      have hle_ZW : f ((Z, W₁, W₂), Ψ (Z, W₁, W₂)) ≤ f (pStar, valStar) := by
        rw [← hu_eq]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := ε / α
        have hδ : 0 < δ := div_pos hε hα_pos
        have hmem : ((Z, W₁, W₂), Ψ (Z, W₁, W₂) + δ) ∈ S₁ := lt_add_of_pos_right _ hδ
        have hlt := hf1 _ hmem
        have hlin : f ((Z, W₁, W₂), Ψ (Z, W₁, W₂) + δ) =
            f ((Z, W₁, W₂), Ψ (Z, W₁, W₂)) + δ * f (0, 1) := by
          have hd : ((Z, W₁, W₂), Ψ (Z, W₁, W₂) + δ) =
              ((Z, W₁, W₂), Ψ (Z, W₁, W₂)) + δ • ((0 : W), (1 : ℝ)) := by ext <;> simp
          rw [hd, map_add, map_smul, smul_eq_mul]
        have hδ_mul : δ * α = ε := div_mul_cancel₀ ε hα_pos.ne'
        linarith
      have hsplit (q : W) (r : ℝ) : f (q, r) = f (q, 0) - α * r := by
        have hd : (q, r) = (q, 0) + r • ((0 : W), (1 : ℝ)) := by ext <;> simp
        rw [hd, map_add, map_smul, smul_eq_mul]
        simp [α]; ring
      rw [hsplit pStar valStar, hsplit (A, tensorD1_1 A, tensorD1_2 A) valStar] at hle_A
      rw [hsplit (Z, W₁, W₂) (Ψ (Z, W₁, W₂)), hsplit pStar valStar] at hle_ZW
      have hdiff_A : 0 ≤ α * (tensorInner (A - AStar) QStar +
          tensorInner (tensorD1_1 A - tensorD1_1 AStar) B₁Star +
          tensorInner (tensorD1_2 A - tensorD1_2 AStar) B₂Star) := by
        have hsubA : (A - AStar, tensorD1_1 A - tensorD1_1 AStar, tensorD1_2 A - tensorD1_2 AStar) =
            (A, tensorD1_1 A, tensorD1_2 A) - pStar := rfl
        have hr :=
          hriesz (A - AStar) (tensorD1_1 A - tensorD1_1 AStar) (tensorD1_2 A - tensorD1_2 AStar)
        rw [hsubA] at hr
        have hlin : f ((A, tensorD1_1 A, tensorD1_2 A) - pStar, 0) =
            f ((A, tensorD1_1 A, tensorD1_2 A), 0) - f (pStar, 0) := by
          rw [← map_sub]; congr 1; ext <;> simp
        rw [hlin] at hr
        have hmul : α * (α⁻¹ * (f ((A, tensorD1_1 A, tensorD1_2 A), 0) - f (pStar, 0))) =
            f ((A, tensorD1_1 A, tensorD1_2 A), 0) - f (pStar, 0) :=
          mul_inv_cancel_left₀ hα_pos.ne' _
        rw [hr, hmul]
        exact sub_nonneg.mpr ((sub_le_sub_iff_right (α * valStar)).mp hle_A)
      have hdiff_ZW : 0 ≤ α * (Ψ (Z, W₁, W₂) - valStar +
          tensorInner (AStar - Z) QStar +
          tensorInner (tensorD1_1 AStar - W₁) B₁Star +
          tensorInner (tensorD1_2 AStar - W₂) B₂Star) := by
        have hsubZ : (AStar - Z, tensorD1_1 AStar - W₁, tensorD1_2 AStar - W₂) =
            pStar - (Z, W₁, W₂) := rfl
        have hr := hriesz (AStar - Z) (tensorD1_1 AStar - W₁) (tensorD1_2 AStar - W₂)
        rw [hsubZ] at hr
        have hlin : f (pStar - (Z, W₁, W₂), 0) = f (pStar, 0) - f ((Z, W₁, W₂), 0) := by
          rw [← map_sub]; congr 1; ext <;> simp
        rw [hlin] at hr
        have hmul : α * (α⁻¹ * (f (pStar, 0) - f ((Z, W₁, W₂), 0))) =
            f (pStar, 0) - f ((Z, W₁, W₂), 0) :=
          mul_inv_cancel_left₀ hα_pos.ne' _
        have hassoc :
            Ψ (Z, W₁, W₂) - valStar + tensorInner (AStar - Z) QStar +
                tensorInner (tensorD1_1 AStar - W₁) B₁Star +
              tensorInner (tensorD1_2 AStar - W₂) B₂Star =
            (Ψ (Z, W₁, W₂) - valStar) +
              (tensorInner (AStar - Z) QStar + tensorInner (tensorD1_1 AStar - W₁) B₁Star +
                tensorInner (tensorD1_2 AStar - W₂) B₂Star) := by ring
        rw [hassoc, mul_add, hr, hmul, mul_sub, ← add_sub_assoc, sub_nonneg]
        have h1 : f ((Z, W₁, W₂), 0) ≤ f (pStar, 0) - α * valStar + α * Ψ (Z, W₁, W₂) :=
          sub_le_iff_le_add.mp hle_ZW
        calc f ((Z, W₁, W₂), 0)
            ≤ f (pStar, 0) - α * valStar + α * Ψ (Z, W₁, W₂) := h1
          _ = α * Ψ (Z, W₁, W₂) - α * valStar + f (pStar, 0) := by ring
      have hsum_nonneg : 0 ≤ Ψ (Z, W₁, W₂) - valStar +
          tensorInner (A - Z) QStar +
          tensorInner (tensorD1_1 A - W₁) B₁Star +
          tensorInner (tensorD1_2 A - W₂) B₂Star := by
        have htot : 0 ≤ α * (Ψ (Z, W₁, W₂) - valStar +
            tensorInner (A - Z) QStar +
            tensorInner (tensorD1_1 A - W₁) B₁Star +
            tensorInner (tensorD1_2 A - W₂) B₂Star) := by
          have hi0 : tensorInner (A - Z) QStar =
              tensorInner (A - AStar) QStar + tensorInner (AStar - Z) QStar := by
            rw [← tensorInner_add_left]; congr 1; abel
          have hi1 : tensorInner (tensorD1_1 A - W₁) B₁Star =
              tensorInner (tensorD1_1 A - tensorD1_1 AStar) B₁Star +
                tensorInner (tensorD1_1 AStar - W₁) B₁Star := by
            rw [← tensorInner_add_left]; congr 1; abel
          have hi2 : tensorInner (tensorD1_2 A - W₂) B₂Star =
              tensorInner (tensorD1_2 A - tensorD1_2 AStar) B₂Star +
                tensorInner (tensorD1_2 AStar - W₂) B₂Star := by
            rw [← tensorInner_add_left]; congr 1; abel
          rw [hi0, hi1, hi2]
          have hadd := add_nonneg hdiff_A hdiff_ZW
          linarith
        exact nonneg_of_mul_nonneg_right htot hα_pos
      have hinner0 (Y : Tensor3 n₁ n₂ n₃ ℝ) : tensorInner 0 Y = 0 := by simp
      have htv_star : tvSplitObj lam (tensorD1_1 AStar) (tensorD1_2 AStar) = lam * tv1 AStar := by
        simp [tvSplitObj, tv1, Finset.mul_sum]
      dsimp only [lagrangian1]
      rw [sub_self, sub_self, sub_self, hinner0 QStar, hinner0 B₁Star, hinner0 B₂Star]
      dsimp only [Ψ, valStar] at hsum_nonneg
      rw [htv_star]
      linarith
  · rintro ⟨ZStar, W₁Star, W₂Star, QStar, B₁Star, B₂Star, hsad⟩
    obtain ⟨hfeas, rfl, rfl, rfl⟩ := hsad.primal_feasible
    refine ⟨hfeas, fun A hA ↦ ?_⟩
    have hle := hsad.2.2 A A (tensorD1_1 A) (tensorD1_2 A) hA
    have hinner0 (Y : Tensor3 n₁ n₂ n₃ ℝ) : tensorInner 0 Y = 0 := by simp
    have htv (X : Tensor3 n₁ n₂ n₃ ℝ) :
        tvSplitObj lam (tensorD1_1 X) (tensorD1_2 X) = lam * tv1 X := by
      simp [tvSplitObj, tv1, Finset.mul_sum]
    dsimp only [lagrangian1] at hle
    simp only [sub_self, hinner0, add_zero, htv] at hle
    exact hle

/-- Equivalence between saddle points of the unaugmented Lagrangian `lagrangian1` and the
augmented Lagrangian `augLagrangian1` for `lam ≥ 0` and penalty parameters `β₁, β₂ ≥ 0`
(`\eqref{eq 3.6}`, `\eqref{eq 4.1}`). -/
theorem isTnnTv1SaddlePoint_iff_augLagrangian1 [NeZero n₁] [NeZero n₂]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ)
    {lam β₁ β₂ : ℝ} (hlam : 0 ≤ lam) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ) :
    IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ↔
      (sampleProj Ω AStar = sampleProj Ω M ∧
        (∀ Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ,
          augLagrangian1 lam β₁ β₂ AStar ZStar W₁Star W₂Star Q B₁ B₂' ≤
            augLagrangian1 lam β₁ β₂ AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star) ∧
        (∀ A Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ,
          sampleProj Ω A = sampleProj Ω M →
            augLagrangian1 lam β₁ β₂ AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ≤
              augLagrangian1 lam β₁ β₂ A Z W₁ W₂ QStar B₁Star B₂Star)) := by
  have hpen_nonneg (A Z W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) :
      0 ≤ (β₁ / 2) * tensorFrobNorm (A - Z) ^ 2 +
        (β₂ / 2) * (tensorFrobNorm (tensorD1_1 A - W₁) ^ 2 +
          tensorFrobNorm (tensorD1_2 A - W₂) ^ 2) := by
    positivity
  have haug_star (hAZ : AStar = ZStar) (hW1 : tensorD1_1 AStar = W₁Star)
      (hW2 : tensorD1_2 AStar = W₂Star) (Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ) :
      augLagrangian1 lam β₁ β₂ AStar ZStar W₁Star W₂Star Q B₁ B₂' =
        lagrangian1 lam AStar ZStar W₁Star W₂Star Q B₁ B₂' := by
    have hfrob0 : tensorFrobNorm (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 :=
      (tensorFrobNorm_eq_zero_iff _).mpr rfl
    simp only [augLagrangian1, ← hAZ, ← hW1, ← hW2, sub_self, hfrob0]
    ring
  constructor
  · intro hsad
    obtain ⟨hfeas, hAZ, hW1, hW2⟩ := hsad.primal_feasible
    refine ⟨hfeas, fun Q B₁ B₂' ↦ ?_, fun A Z W₁ W₂ hA ↦ ?_⟩
    · rw [haug_star hAZ hW1 hW2 Q B₁ B₂', haug_star hAZ hW1 hW2 QStar B₁Star B₂Star]
      exact hsad.2.1 Q B₁ B₂'
    · rw [haug_star hAZ hW1 hW2 QStar B₁Star B₂Star]
      have hlag := hsad.2.2 A Z W₁ W₂ hA
      have hp := hpen_nonneg A Z W₁ W₂
      dsimp only [augLagrangian1]
      linarith
  · rintro ⟨hfeas, hdual, hprim⟩
    have hlag_dual (Q B₁ B₂' : Tensor3 n₁ n₂ n₃ ℝ) :
        lagrangian1 lam AStar ZStar W₁Star W₂Star Q B₁ B₂' ≤
          lagrangian1 lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star := by
      have h := hdual Q B₁ B₂'
      dsimp only [augLagrangian1] at h
      linarith
    have hAZ : AStar = ZStar := by
      have hq := hlag_dual (QStar + (AStar - ZStar)) B₁Star B₂Star
      simp only [lagrangian1, tensorInner_add_right] at hq
      have hnorm : tensorFrobNorm (AStar - ZStar) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      have h0 : tensorFrobNorm (AStar - ZStar) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)
    have hW1 : tensorD1_1 AStar = W₁Star := by
      have hb1 := hlag_dual QStar (B₁Star + (tensorD1_1 AStar - W₁Star)) B₂Star
      simp only [lagrangian1, tensorInner_add_right] at hb1
      have hnorm : tensorFrobNorm (tensorD1_1 AStar - W₁Star) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      have h0 : tensorFrobNorm (tensorD1_1 AStar - W₁Star) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)
    have hW2 : tensorD1_2 AStar = W₂Star := by
      have hb2 := hlag_dual QStar B₁Star (B₂Star + (tensorD1_2 AStar - W₂Star))
      simp only [lagrangian1, tensorInner_add_right] at hb2
      have hnorm : tensorFrobNorm (tensorD1_2 AStar - W₂Star) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      have h0 : tensorFrobNorm (tensorD1_2 AStar - W₂Star) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp h0)
    refine ⟨hfeas, hlag_dual, fun A Z W₁ W₂ hA ↦ ?_⟩
    let C : ℝ :=
      (β₁ / 2) * tensorFrobNorm (A - Z) ^ 2 +
        (β₂ / 2) * (tensorFrobNorm (tensorD1_1 A - W₁) ^ 2 +
          tensorFrobNorm (tensorD1_2 A - W₂) ^ 2)
    have hC : 0 ≤ C := hpen_nonneg A Z W₁ W₂
    have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        lagrangian1 lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ≤
          lagrangian1 lam A Z W₁ W₂ QStar B₁Star B₂Star + t * C := by
      let s : ℝ := 1 - t
      have hs0 : 0 ≤ s := sub_nonneg.mpr ht1
      have hst : s + t = 1 := sub_add_cancel 1 t
      let At := s • AStar + t • A
      let Zt := s • ZStar + t • Z
      let W₁t := s • W₁Star + t • W₁
      let W₂t := s • W₂Star + t • W₂
      have hAt_feas : sampleProj Ω At = sampleProj Ω M := by
        ext k i j
        simp only [At, sampleProj, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        split_ifs with hmem
        · have h1 := congrFun (congrFun (congrFun hfeas k) i) j
          have h2 := congrFun (congrFun (congrFun hA k) i) j
          simp only [sampleProj, hmem, ↓reduceIte] at h1 h2
          rw [h1, h2, ← add_mul, hst, one_mul]
        · rfl
      have hnuc : tensorNuclearNorm Zt ≤ s * tensorNuclearNorm ZStar + t * tensorNuclearNorm Z :=
        (convexOn_tensorNuclearNorm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)).2
          (x := ZStar) (y := Z) trivial trivial hs0 ht0.le hst
      have htv : tvSplitObj lam W₁t W₂t ≤
          s * tvSplitObj lam W₁Star W₂Star + t * tvSplitObj lam W₁ W₂ := by
        have h := (convexOn_tvSplitObj (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hlam).2
          (x := (W₁Star, W₂Star)) (y := (W₁, W₂)) trivial trivial hs0 ht0.le hst
        simpa [W₁t, W₂t] using h
      have hdiff0 : At - Zt = t • (A - Z) := by
        dsimp only [At, Zt]
        rw [← hAZ]
        ext k i j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hdiff1 : tensorD1_1 At - W₁t = t • (tensorD1_1 A - W₁) := by
        dsimp only [At, W₁t]
        rw [← hW1]
        ext k i j
        simp only [tensorD1_1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul, Matrix.smul_mul, smul_eq_mul]
        ring
      have hdiff2 : tensorD1_2 At - W₂t = t • (tensorD1_2 A - W₂) := by
        dsimp only [At, W₂t]
        rw [← hW2]
        ext k i j
        simp only [tensorD1_2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add, Matrix.mul_smul, smul_eq_mul]
        ring
      have hfrob_smul (X : Tensor3 n₁ n₂ n₃ ℝ) :
          tensorFrobNorm (t • X) ^ 2 = t ^ 2 * tensorFrobNorm X ^ 2 := by
        rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_smul_left, tensorInner_smul_right,
          ← tensorFrobNorm_sq_eq_tensorInner]
        ring
      have hp := hprim At Zt W₁t W₂t hAt_feas
      rw [haug_star hAZ hW1 hW2 QStar B₁Star B₂Star] at hp
      dsimp only [augLagrangian1, lagrangian1] at hp
      rw [hdiff0, hdiff1, hdiff2, tensorInner_smul_left, tensorInner_smul_left,
        tensorInner_smul_left, hfrob_smul, hfrob_smul, hfrob_smul] at hp
      have hmul_le : t * lagrangian1 lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ≤
          t * (lagrangian1 lam A Z W₁ W₂ QStar B₁Star B₂Star + t * C) := by
        dsimp only [lagrangian1, C]
        have h0_1 : tensorInner (0 : Tensor3 n₁ n₂ n₃ ℝ) QStar = 0 := by simp
        have h0_2 : tensorInner (0 : Tensor3 n₁ n₂ n₃ ℝ) B₁Star = 0 := by simp
        have h0_3 : tensorInner (0 : Tensor3 n₁ n₂ n₃ ℝ) B₂Star = 0 := by simp
        simp only [← hAZ, ← hW1, ← hW2, sub_self, h0_1, h0_2, h0_3, add_zero] at hp hnuc htv ⊢
        dsimp only [s] at hnuc htv
        nlinarith
      exact le_of_mul_le_mul_left hmul_le ht0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := min 1 (ε / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε hC1)
    have ht1 : t ≤ 1 := min_le_left 1 _
    have htC : t * C ≤ ε := by
      calc t * C
          ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right (min_le_right 1 _) hC
        _ ≤ (ε / (C + 1)) * (C + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              (div_pos hε hC1).le
        _ = ε := div_mul_cancel₀ ε hC1.ne'
    linarith [hstep t ht0 ht1]

/-- **Existence of an optimal TNN-TV$_1$ tensor completion solution** (Section 4,
`Tensor-completion.tex:745`): for `lam ≥ 0`, the constrained convex optimization problem
`\eqref{eq 3.3}` attains its minimum on `{A | sampleProj Ω A = sampleProj Ω M}`. -/
theorem exists_tnnTv1_optimal [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ AStar : Tensor3 n₁ n₂ n₃ ℝ,
      sampleProj Ω AStar = sampleProj Ω M ∧
        ∀ A : Tensor3 n₁ n₂ n₃ ℝ, sampleProj Ω A = sampleProj Ω M →
          tensorNuclearNorm AStar + lam * tv1 AStar ≤
            tensorNuclearNorm A + lam * tv1 A := by
  let obj : Tensor3 n₁ n₂ n₃ ℝ → ℝ := fun A ↦ tensorNuclearNorm A + lam * tv1 A
  have htv_cont : Continuous (fun A : Tensor3 n₁ n₂ n₃ ℝ ↦ tv1 A) := by
    simp only [tv1, tensorD1_1, tensorD1_2, Matrix.mul_apply]
    fun_prop
  have hobj_cont : Continuous obj :=
    continuous_tensorNuclearNorm.add (continuous_const.mul htv_cont)
  let H := EuclideanSpace ℝ (Fin n₃ × Fin n₁ × Fin n₂)
  let toH (A : Tensor3 n₁ n₂ n₃ ℝ) : H := WithLp.toLp 2 fun q ↦ A q.1 q.2.1 q.2.2
  let ofH (x : H) : Tensor3 n₁ n₂ n₃ ℝ := fun k ↦ Matrix.of fun i j ↦ x.ofLp (k, i, j)
  have hof_to (A : Tensor3 n₁ n₂ n₃ ℝ) : ofH (toH A) = A := by ext k i j; rfl
  have hto_of (x : H) : toH (ofH x) = x := by ext q; rfl
  have hof_zero : ofH 0 = 0 := by ext k i j; rfl
  have hof_smul (r : ℝ) (x : H) : ofH (r • x) = r • ofH x := by ext k i j; rfl
  let ofHLin : H →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ :=
    { toFun := ofH
      map_add' := fun x y ↦ by ext k i j; rfl
      map_smul' := hof_smul }
  have hof_cont : Continuous ofH := LinearMap.continuous_of_finiteDimensional ofHLin
  let u₀ : H := toH (fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 : ofH u₀ 0 0 0 = ofH 0 0 0 0 := by rw [h0]
    exact one_ne_zero h1
  let xunit : H := ‖u₀‖⁻¹ • u₀
  have hS_ne : (Metric.sphere (0 : H) 1).Nonempty :=
    ⟨xunit, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hu₀_ne)⟩
  have hS_comp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_tensorNuclearNorm.comp hof_cont).continuousOn
  let c : ℝ := tensorNuclearNorm (ofH x₀)
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne (tensorNuclearNorm_nonneg _) (fun hc0 ↦ ?_)
    have hof0 : ofH x₀ = 0 := (tensorNuclearNorm_eq_zero_iff).mp hc0.symm
    have hx0 : x₀ = 0 := by
      rw [← hto_of x₀, hof0]
      ext q; rfl
    rw [mem_sphere_zero_iff_norm, hx0, norm_zero] at hx₀_mem
    exact zero_ne_one hx₀_mem
  have hcoercive (x : H) : c * ‖x‖ ≤ obj (ofH x) := by
    have hnuc : c * ‖x‖ ≤ tensorNuclearNorm (ofH x) := by
      by_cases hx : x = 0
      · rw [hx, norm_zero, mul_zero, hof_zero, tensorNuclearNorm_zero]
      · have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : H) 1 :=
          mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)
        have hmin : c ≤ tensorNuclearNorm (ofH (‖x‖⁻¹ • x)) := hx₀_min hu_mem
        rw [hof_smul, tensorNuclearNorm_smul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hmin
        calc c * ‖x‖
            ≤ (‖x‖⁻¹ * tensorNuclearNorm (ofH x)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hmin (norm_nonneg x)
          _ = tensorNuclearNorm (ofH x) := by
              rw [mul_comm (‖x‖⁻¹), inv_mul_cancel_right₀ (norm_ne_zero_iff.mpr hx)]
    have htv_nn : 0 ≤ lam * tv1 (ofH x) := mul_nonneg hlam (tv1_nonneg _)
    dsimp only [obj]
    linarith
  let sampleProjLin : Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ :=
    { toFun := sampleProj Ω
      map_add' := fun A B ↦ by
        ext k i j
        simp only [sampleProj, Pi.add_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun r A ↦ by
        ext k i j
        simp only [sampleProj, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hsp_cont : Continuous (sampleProj Ω (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) :=
    LinearMap.continuous_of_finiteDimensional sampleProjLin
  let F : Set H :=
    {x : H | sampleProj Ω (ofH x) = sampleProj Ω M} ∩
      Metric.closedBall (0 : H) (obj M / c)
  have hF_closed : IsClosed {x : H | sampleProj Ω (ofH x) = sampleProj Ω M} :=
    isClosed_eq (hsp_cont.comp hof_cont) continuous_const
  have hF_comp : IsCompact F :=
    (isCompact_closedBall (0 : H) (obj M / c)).inter_left hF_closed
  have hM_mem : toH M ∈ F := by
    refine ⟨?_, mem_closedBall_zero_iff.mpr ?_⟩
    · change sampleProj Ω (ofH (toH M)) = sampleProj Ω M
      rw [hof_to]
    · rw [le_div_iff₀ hc_pos, mul_comm]
      simpa [hof_to] using hcoercive (toH M)
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hF_comp.exists_isMinOn ⟨toH M, hM_mem⟩ (hobj_cont.comp hof_cont).continuousOn
  refine ⟨ofH xStar, hxStar_mem.1, fun A hA ↦ ?_⟩
  by_cases hball : ‖toH A‖ ≤ obj M / c
  · have hA_mem : toH A ∈ F := by
      refine ⟨?_, mem_closedBall_zero_iff.mpr hball⟩
      change sampleProj Ω (ofH (toH A)) = sampleProj Ω M
      rw [hof_to, hA]
    have hmin := hxStar_min hA_mem
    simpa [hof_to] using hmin
  · push Not at hball
    rw [div_lt_iff₀ hc_pos] at hball
    have hM_lt_A : obj M < obj A := by
      have hcA := hcoercive (toH A)
      rw [hof_to] at hcA
      linarith
    have hStar_le_M : obj (ofH xStar) ≤ obj M := by
      have hmin := hxStar_min hM_mem
      simpa [hof_to] using hmin
    exact (hStar_le_M.trans_lt hM_lt_A).le

/-- **Existence of a saddle point for the split TNN-TV$_1$ Lagrangian** (Section 4,
`Tensor-completion.tex:745–754`, `\eqref{eq 4.1}`): for `lam ≥ 0`, `lagrangian1` admits at least
one saddle point `(A*, Z*, W₁*, W₂*, Q*, B₁*, B₂*)`. -/
theorem exists_tnnTv1_saddlePoint [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (M : Tensor3 n₁ n₂ n₃ ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 n₁ n₂ n₃ ℝ,
      IsTnnTv1SaddlePoint Ω M lam AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star := by
  obtain ⟨AStar, hfeas, hopt⟩ := exists_tnnTv1_optimal Ω M hlam
  exact ⟨AStar, (tnnTv1_optimal_iff_exists_saddlePoint Ω M hlam AStar).mp ⟨hfeas, hopt⟩⟩

/-- **Counterexample to unconstrained saddle-point quantification in Theorem 4
(`Tensor-completion.tex:746–754`, `\eqref{eq 4.1}`, `arXiv:2102.10393v1`)**:
without restricting `A` to the observation affine subspace `{A | sampleProj Ω A = sampleProj Ω M}`
from `\eqref{eq 3.5}`, Theorem 4 fails on `1 × 1 × 1` tensors with `Ω = Set.univ`, `M = 1`, and
`lam = 1`: `AStar = 1` uniquely solves `\eqref{eq 3.3}`, yet no
`(ZStar, W₁Star, W₂Star, QStar, B₁Star, B₂Star)` satisfies the unconstrained saddle-point
inequality for `lagrangian1` (the dual inequality forces `ZStar = AStar`,
`W₁Star = tensorD1_1 AStar = 0`, and `W₂Star = tensorD1_2 AStar = 0`, giving value `1` at
`(AStar, ZStar, W₁Star, W₂Star)` versus `0` at `(0, 0, 0, 0)`). -/
theorem unconstrained_saddlePoint_counterexample :
    let Ω : Set (Fin 1 × Fin 1 × Fin 1) := Set.univ
    let M : Tensor3 1 1 1 ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let AStar : Tensor3 1 1 1 ℝ := M
    (sampleProj Ω AStar = sampleProj Ω M ∧
      ∀ A : Tensor3 1 1 1 ℝ, sampleProj Ω A = sampleProj Ω M →
        tensorNuclearNorm AStar + (1 : ℝ) * tv1 AStar ≤
          tensorNuclearNorm A + (1 : ℝ) * tv1 A) ∧
    ¬ ∃ ZStar W₁Star W₂Star QStar B₁Star B₂Star : Tensor3 1 1 1 ℝ,
      (∀ Q B₁ B₂' : Tensor3 1 1 1 ℝ,
        lagrangian1 1 AStar ZStar W₁Star W₂Star Q B₁ B₂' ≤
          lagrangian1 1 AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star) ∧
      (∀ A Z W₁ W₂ : Tensor3 1 1 1 ℝ,
        lagrangian1 1 AStar ZStar W₁Star W₂Star QStar B₁Star B₂Star ≤
          lagrangian1 1 A Z W₁ W₂ QStar B₁Star B₂Star) := by
  intro Ω M AStar
  refine ⟨⟨rfl, fun A hA ↦ ?_⟩, ?_⟩
  · have hA_eq : A = AStar := by
      ext k i j
      have h0 := congrFun (congrFun (congrFun hA k) i) j
      simpa [Ω, sampleProj] using h0
    rw [hA_eq]
  · rintro ⟨ZStar, W₁Star, W₂Star, QStar, B₁Star, B₂Star, hdual, hprim⟩
    have hZ : AStar = ZStar := by
      have hq := hdual (QStar + (AStar - ZStar)) B₁Star B₂Star
      simp only [lagrangian1, tensorInner_add_right] at hq
      have hnorm : tensorFrobNorm (AStar - ZStar) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp
        (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
    have hW₁ : tensorD1_1 AStar = W₁Star := by
      have hb1 := hdual QStar (B₁Star + (tensorD1_1 AStar - W₁Star)) B₂Star
      simp only [lagrangian1, tensorInner_add_right] at hb1
      have hnorm : tensorFrobNorm (tensorD1_1 AStar - W₁Star) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp
        (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
    have hW₂ : tensorD1_2 AStar = W₂Star := by
      have hb2 := hdual QStar B₁Star (B₂Star + (tensorD1_2 AStar - W₂Star))
      simp only [lagrangian1, tensorInner_add_right] at hb2
      have hnorm : tensorFrobNorm (tensorD1_2 AStar - W₂Star) ^ 2 ≤ 0 := by
        rw [tensorFrobNorm_sq_eq_tensorInner]; linarith
      exact sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff _).mp
        (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
    have hd1 (X : Tensor3 1 1 1 ℝ) : tensorD1_1 X = 0 := by
      ext k i j; fin_cases k; fin_cases i; fin_cases j
      simp [tensorD1_1, mul_diffMat1Right_apply]
    have hd2 (X : Tensor3 1 1 1 ℝ) : tensorD1_2 X = 0 := by
      ext k i j; fin_cases k; fin_cases i; fin_cases j
      simp [tensorD1_2, diffMat1Left_mul_apply]
    have hnnA : tensorNuclearNorm AStar = 1 := by
      have hb : bcirc AStar = Matrix.diagonal (fun _ : Fin 1 × Fin 1 ↦ (1 : ℝ)) := by
        ext ⟨k, i⟩ ⟨s, j⟩
        fin_cases k; fin_cases i; fin_cases s; fin_cases j
        rw [bcirc_apply]
        simp [AStar, M]
      rw [tensorNuclearNorm, hb, Matrix.nuclearNorm_diagonal]
      simp
    have htv0 : tvSplitObj (1 : ℝ) (0 : Tensor3 1 1 1 ℝ) 0 = 0 := by simp [tvSplitObj]
    have h0_inner (Y : Tensor3 1 1 1 ℝ) : tensorInner 0 Y = 0 := by
      rw [tensorInner_apply]; simp
    have hle := hprim 0 0 0 0
    dsimp only [lagrangian1] at hle
    rw [← hZ, ← hW₁, ← hW₂, hd1 AStar, hd2 AStar, hd1 0, hd2 0] at hle
    simp only [sub_self, h0_inner, add_zero, hnnA, tensorNuclearNorm_zero,
      htv0] at hle
    linarith

end Theorem4

end Papers.arxiv_2102_10393
