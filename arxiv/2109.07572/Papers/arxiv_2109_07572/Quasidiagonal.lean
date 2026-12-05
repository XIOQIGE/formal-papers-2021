module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shukun Wang, "Rota-Baxter
   $C^{\ast}$-algebras", arXiv:2109.07572, https://arxiv.org/abs/2109.07572. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07572.HilbertProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block Diagonal and Quasidiagonal Operators via Rota–Baxter Operators

This module formalizes Section 4 of Zhonghua Li and Shukun Wang,
*Rota-Baxter $C^{\ast}$-algebras* (`arXiv:2109.07572`):

1. **Block diagonal operators (Definition 4.1 & Proposition 4.2 `\label{Prop:BlockDiagonal}`)**:
   A bounded linear operator $d \in B(\mathcal{H})$ is *block diagonal* if there exists an
   increasing sequence of finite-rank star projections $p_1 \le p_2 \le \cdots$ converging to
   $\mathrm{id}_{\mathcal{H}}$ in the strong operator topology such that $\|[d, p_n]\| = 0$ for
   all $n$. Proposition 4.2 proves that $d$ is block diagonal if and only if there exist such
   projections $\{p_n\}$ and weight-$-1$ Rota–Baxter operators $\{P_n\}$ on $B(\mathcal{H})$
   that match $p_n$ on $B(\mathcal{H})$ and are symmetric on the $C^{\ast}$-subalgebra
   $C^{\ast}(d)$ (`StarAlgebra.elemental ℂ d`) for all $n$.
2. **Quasidiagonal operators and quasi-symmetric Rota–Baxter sequences (Definition 4.3 &
   Proposition 4.4)**: A bounded linear operator $d \in B(\mathcal{H})$ is *quasidiagonal* if
   there exists an increasing sequence of finite-rank star projections $p_1 \le p_2 \le \cdots$
   converging to $\mathrm{id}_{\mathcal{H}}$ in the strong operator topology such that
   $\|[d, p_n]\| \to 0$ as $n \to \infty$. Proposition 4.4 proves that $d$ is quasidiagonal if
   and only if there exist such projections $\{p_n\}$ and a *quasi-symmetric Rota–Baxter
   operator sequence* $\{P_n\}$ of weight $-1$ on $B(\mathcal{H})$ matching $p_n$ on
   $B(\mathcal{H})$ with $\|P_n(b) - P_n(b^{\ast})^{\ast}\| \to 0$ as $n \to \infty$ for all
   $b \in C^{\ast}(d)$.

## Main declarations

- `Papers.arxiv_2109_07572.IsFiniteRankProj`, `Papers.arxiv_2109_07572.TendstoSOTId`,
  `Papers.arxiv_2109_07572.lieBracket`: finite-rank star projections, strong operator
  convergence to $\mathrm{id}_{\mathcal{H}}$, and commutator $[a, b] = ab - ba$.
- `Papers.arxiv_2109_07572.IsBlockDiagonal`: Definition 4.1.
- `Papers.arxiv_2109_07572.isBlockDiagonal_iff_exists_symmetric_rotaBaxter`: Proposition 4.2
  (`\label{Prop:BlockDiagonal}`).
- `Papers.arxiv_2109_07572.IsQuasidiagonal`,
  `Papers.arxiv_2109_07572.IsQuasiSymmetricRotaBaxterSeq`: Definition 4.3 and quasi-symmetric
  Rota–Baxter operator sequences.
- `Papers.arxiv_2109_07572.isQuasidiagonal_iff_exists_quasiSymmetric_rotaBaxter`:
  Proposition 4.4.

## Source correspondence

- `main.tex` (`arXiv:2109.07572`, Section 4):
  - Definition 4.1 (first `\begin{Def}` in Section 4): `IsBlockDiagonal`
  - Proposition 4.2 (`\label{Prop:BlockDiagonal}`):
    `isBlockDiagonal_iff_exists_symmetric_rotaBaxter`
  - Definition 4.3 (second `\begin{Def}` in Section 4) & post-Proposition 4.4 definition:
    `IsQuasidiagonal`, `IsQuasiSymmetricRotaBaxterSeq`
  - Proposition 4.4 (unlabelled `\begin{prop}` at the end of Section 4):
    `isQuasidiagonal_iff_exists_quasiSymmetric_rotaBaxter`
-/

@[expose] public section

namespace Papers.arxiv_2109_07572

open scoped InnerProductSpace Topology

/-! ### Section 1: Finite-Rank Projections, Strong Operator Convergence, and Commutator Bounds -/

section CommutatorEstimates

/-- Commutator (Lie bracket) $[a, b] = ab - ba$ on a ring. -/
def lieBracket {R : Type*} [Ring R] (a b : R) : R := a * b - b * a

lemma lieBracket_def {R : Type*} [Ring R] (a b : R) : lieBracket a b = a * b - b * a := rfl

@[simp] lemma lieBracket_one_left {R : Type*} [Ring R] (b : R) : lieBracket 1 b = 0 := by
  simp [lieBracket]

@[simp] lemma lieBracket_one_right {R : Type*} [Ring R] (a : R) : lieBracket a 1 = 0 := by
  simp [lieBracket]

lemma lieBracket_add_left {R : Type*} [Ring R] (a₁ a₂ b : R) :
    lieBracket (a₁ + a₂) b = lieBracket a₁ b + lieBracket a₂ b := by
  simp only [lieBracket, add_mul, mul_add]
  abel

lemma lieBracket_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (a b : A) :
    lieBracket (c • a) b = c • lieBracket a b := by
  simp [lieBracket, smul_sub]

lemma lieBracket_mul_left {R : Type*} [Ring R] (a₁ a₂ b : R) :
    lieBracket (a₁ * a₂) b = a₁ * lieBracket a₂ b + lieBracket a₁ b * a₂ := by
  simp only [lieBracket, mul_sub, sub_mul, mul_assoc]
  abel

lemma lieBracket_star_of_isSelfAdjoint {R : Type*} [Ring R] [StarRing R] {a p : R}
    (hp : IsSelfAdjoint p) :
    lieBracket (star a) p = - star (lieBracket a p) := by
  simp [lieBracket, hp.star_eq]

/-- A star projection $p \in B(\mathcal{H})$ is of finite rank if $\dim_{\mathbb{C}}(p\mathcal{H})
< \infty$. -/
def IsFiniteRankProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : H →L[ℂ] H) : Prop :=
  IsStarProjection p ∧ FiniteDimensional ℂ (projRange p)

/-- Strong operator convergence $p_n \to \mathrm{id}_{\mathcal{H}}$ as $n \to \infty$:
$\|p_n(h) - h\| \to 0$ for all $h \in \mathcal{H}$. -/
def TendstoSOTId {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ℕ → H →L[ℂ] H) : Prop :=
  ∀ h : H, Filter.Tendsto (fun n ↦ p n h) Filter.atTop (nhds h)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isStarProjection_opNorm_le_one {p : H →L[ℂ] H} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hpos : 0 < ‖p x‖ := norm_pos_iff.mpr hpx
    have hinner : ⟪p x, p x⟫_ℂ = ⟪x, p x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right p,
        ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
      have hidem : p (p x) = p x := congr_arg (fun T : H →L[ℂ] H ↦ T x) hp.isIdempotentElem
      rw [hidem]
    have hre : ‖p x‖ ^ 2 ≤ ‖x‖ * ‖p x‖ := by
      have hre' := congr_arg RCLike.re hinner
      rw [inner_self_eq_norm_sq] at hre'
      rw [hre']
      exact re_inner_le_norm x (p x)
    nlinarith

omit [CompleteSpace H] in
lemma lieBracket_eq_offDiag_sub {p : H →L[ℂ] H} (b : H →L[ℂ] H) :
    lieBracket b p = (1 - p) * b * p - p * b * (1 - p) := by
  simp only [lieBracket, sub_mul, mul_sub, one_mul, mul_one]
  abel

private lemma inner_orth_proj_eq_zero {p : H →L[ℂ] H} (hp : IsStarProjection p) (u v : H) :
    ⟪(1 - p) u, - p v⟫_ℂ = 0 := by
  rw [inner_neg_right, ← ContinuousLinearMap.adjoint_inner_right (1 - p),
    ← ContinuousLinearMap.star_eq_adjoint,
    (isStarProjection_one_sub_iff.mpr hp).isSelfAdjoint.star_eq]
  have h0 : (1 - p) (p v) = 0 := by
    change p v - p (p v) = 0
    have hidem : p (p v) = p v := congr_arg (fun T : H →L[ℂ] H ↦ T v) hp.isIdempotentElem
    rw [hidem, sub_self]
  rw [h0, inner_zero_right, neg_zero]

/-- Commutator lower bound (1): $\|[b, p]\| \ge \|p^{\perp} b p\|$ for any star projection $p$. -/
theorem norm_one_sub_mul_mul_le_norm_lieBracket {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : H →L[ℂ] H) :
    ‖(1 - p) * b * p‖ ≤ ‖lieBracket b p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hdecomp : lieBracket b p x = (1 - p) (b (p x)) + (- p (b ((1 - p) x))) := by
    rw [lieBracket_eq_offDiag_sub b]
    change (1 - p) (b (p x)) - p (b ((1 - p) x)) = _
    rw [sub_eq_add_neg]
  have horth : ⟪(1 - p) (b (p x)), - p (b ((1 - p) x))⟫_ℂ = 0 :=
    inner_orth_proj_eq_zero hp _ _
  have hpyth : ‖lieBracket b p x‖ ^ 2 =
      ‖(1 - p) (b (p x))‖ ^ 2 + ‖- p (b ((1 - p) x))‖ ^ 2 := by
    simp only [sq]
    rw [hdecomp]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hle : ‖(1 - p) (b (p x))‖ ^ 2 ≤ (‖lieBracket b p‖ * ‖x‖) ^ 2 := by
    have h1 : ‖(1 - p) (b (p x))‖ ^ 2 ≤ ‖lieBracket b p x‖ ^ 2 := by
      linarith [sq_nonneg ‖- p (b ((1 - p) x))‖]
    have h2 : ‖lieBracket b p x‖ ≤ ‖lieBracket b p‖ * ‖x‖ :=
      (lieBracket b p).le_opNorm x
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  change ‖(1 - p) (b (p x))‖ ≤ ‖lieBracket b p‖ * ‖x‖
  nlinarith [norm_nonneg ((1 - p) (b (p x))),
    mul_nonneg (norm_nonneg (lieBracket b p)) (norm_nonneg x)]

/-- Commutator lower bound (2): $\|[b, p]\| \ge \|p b p^{\perp}\|$ for any star projection $p$. -/
theorem norm_mul_mul_one_sub_le_norm_lieBracket {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : H →L[ℂ] H) :
    ‖p * b * (1 - p)‖ ≤ ‖lieBracket b p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hdecomp : lieBracket b p x = (1 - p) (b (p x)) + (- p (b ((1 - p) x))) := by
    rw [lieBracket_eq_offDiag_sub b]
    change (1 - p) (b (p x)) - p (b ((1 - p) x)) = _
    rw [sub_eq_add_neg]
  have horth : ⟪(1 - p) (b (p x)), - p (b ((1 - p) x))⟫_ℂ = 0 :=
    inner_orth_proj_eq_zero hp _ _
  have hpyth : ‖lieBracket b p x‖ ^ 2 =
      ‖(1 - p) (b (p x))‖ ^ 2 + ‖- p (b ((1 - p) x))‖ ^ 2 := by
    simp only [sq]
    rw [hdecomp]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [norm_neg] at hpyth
  have hle : ‖p (b ((1 - p) x))‖ ^ 2 ≤ (‖lieBracket b p‖ * ‖x‖) ^ 2 := by
    have h1 : ‖p (b ((1 - p) x))‖ ^ 2 ≤ ‖lieBracket b p x‖ ^ 2 := by
      linarith [sq_nonneg ‖(1 - p) (b (p x))‖]
    have h2 : ‖lieBracket b p x‖ ≤ ‖lieBracket b p‖ * ‖x‖ :=
      (lieBracket b p).le_opNorm x
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  change ‖p (b ((1 - p) x))‖ ≤ ‖lieBracket b p‖ * ‖x‖
  nlinarith [norm_nonneg (p (b ((1 - p) x))),
    mul_nonneg (norm_nonneg (lieBracket b p)) (norm_nonneg x)]

omit [CompleteSpace H] in
/-- Commutator upper bound: $\|[b, p]\| \le \|p^{\perp} b p\| + \|p b p^{\perp}\|$. -/
theorem norm_lieBracket_le_add (p b : H →L[ℂ] H) :
    ‖lieBracket b p‖ ≤ ‖(1 - p) * b * p‖ + ‖p * b * (1 - p)‖ := by
  rw [lieBracket_eq_offDiag_sub b]
  exact norm_sub_le _ _

/-- Equivalence $\|[b, p]\| = 0 \iff \|p^{\perp} b p\| = 0 \wedge \|p b p^{\perp}\| = 0$. -/
theorem norm_lieBracket_eq_zero_iff {p : H →L[ℂ] H} (hp : IsStarProjection p) (b : H →L[ℂ] H) :
    ‖lieBracket b p‖ = 0 ↔ ‖(1 - p) * b * p‖ = 0 ∧ ‖p * b * (1 - p)‖ = 0 := by
  constructor
  · intro h0
    have h1 := norm_one_sub_mul_mul_le_norm_lieBracket hp b
    have h2 := norm_mul_mul_one_sub_le_norm_lieBracket hp b
    rw [h0] at h1 h2
    exact ⟨le_antisymm h1 (norm_nonneg _), le_antisymm h2 (norm_nonneg _)⟩
  · rintro ⟨h1, h2⟩
    have hle := norm_lieBracket_le_add p b
    rw [h1, h2, add_zero] at hle
    exact le_antisymm hle (norm_nonneg _)

/-- For the upper-triangular weight-$-1$ Rota–Baxter operator
$P(a) = p a p + p^{\perp} a p^{\perp} + p a p^{\perp}$,
we have $P(b) - P(b^{\ast})^{\ast} = p b p^{\perp} - p^{\perp} b p$. -/
theorem upperTriangularNegId_symmDiff {p : H →L[ℂ] H} (hp : IsStarProjection p) (b : H →L[ℂ] H) :
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    upperTriangularBlockOp p
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap b -
      star (upperTriangularBlockOp p
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap (star b)) =
      p * b * (1 - p) - (1 - p) * b * p := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  have hexpr : ∀ a : H →L[ℂ] H,
      upperTriangularBlockOp p
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap a =
      p * a * p + (1 - p) * a * (1 - p) + p * a * (1 - p) := by
    intro a
    simp only [upperTriangularBlockOp_apply, RotaBaxterOperator.toLinearMap_apply,
      RotaBaxterOperator.negSmulId_apply, neg_smul, one_smul, neg_neg]
    rw [embed11_block11 p a, embed22_block22 p a, embed12_block12 p a]
    abel
  rw [hexpr b, hexpr (star b), star_add, star_add, star_mul, star_mul, star_mul, star_mul,
    star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq,
    (isStarProjection_one_sub_iff.mpr hp).isSelfAdjoint.star_eq]
  simp only [mul_assoc]
  abel

/-- For ANY $\mathbb{C}$-linear operator $P$ on $B(\mathcal{H})$ matching $p$ on $B(\mathcal{H})$
at weight $-1$, the off-diagonal blocks of $b$ are bounded by $\|P(b) - P(b^{\ast})^{\ast}\|$. -/
theorem norm_offDiag_le_norm_symmDiff_of_matchesProj {p : H →L[ℂ] H} (hp : IsStarProjection p)
    {P : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)}
    (hmatch : MatchesOp (-1) p.toLinearMap P) (b : H →L[ℂ] H) :
    ‖(1 - p) * b * p‖ ≤ ‖P b - star (P (star b))‖ ∧
      ‖p * b * (1 - p)‖ ≤ ‖P b - star (P (star b))‖ := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  have hb := (matchesProjOn_iff_block hp Set.univ P).mp hmatch
  have h21_Pb : (1 - p) * P b * p = 0 := by
    ext x
    have h0 : (block21 p (P b) (projOnto p x) : H) = 0 := by rw [(hb b trivial).1]; rfl
    exact h0
  have h12_Pb : p * P b * (1 - p) = p * b * (1 - p) := by
    ext x
    have h0 : (block12 p (P b) (orthOnto p x) : H) = (block12 p b (orthOnto p x) : H) := by
      rw [(hb b trivial).2]
    exact h0
  have h21_Pstar : (1 - p) * P (star b) * p = 0 := by
    ext x
    have h0 : (block21 p (P (star b)) (projOnto p x) : H) = 0 := by
      rw [(hb (star b) trivial).1]; rfl
    exact h0
  have h12_Pstar : p * P (star b) * (1 - p) = p * star b * (1 - p) := by
    ext x
    have h0 : (block12 p (P (star b)) (orthOnto p x) : H) =
        (block12 p (star b) (orthOnto p x) : H) := by
      rw [(hb (star b) trivial).2]
    exact h0
  have hp_norm : ‖p‖ ≤ 1 := isStarProjection_opNorm_le_one hp
  have h1p_norm : ‖1 - p‖ ≤ 1 :=
    isStarProjection_opNorm_le_one (isStarProjection_one_sub_iff.mpr hp)
  have hstar_12 : (1 - p) * star (P (star b)) * p = (1 - p) * b * p := by
    have h1 := congr_arg star h12_Pstar
    simp only [star_mul, star_star, hp.isSelfAdjoint.star_eq,
      (isStarProjection_one_sub_iff.mpr hp).isSelfAdjoint.star_eq, mul_assoc] at h1 ⊢
    exact h1
  have hstar_21 : p * star (P (star b)) * (1 - p) = 0 := by
    have h1 := congr_arg star h21_Pstar
    simp only [star_mul, star_zero, hp.isSelfAdjoint.star_eq,
      (isStarProjection_one_sub_iff.mpr hp).isSelfAdjoint.star_eq, mul_assoc] at h1 ⊢
    exact h1
  refine ⟨?_, ?_⟩
  · have heq : (1 - p) * (P b - star (P (star b))) * p = - ((1 - p) * b * p) := by
      rw [mul_sub, sub_mul, h21_Pb, hstar_12, zero_sub]
    calc ‖(1 - p) * b * p‖ = ‖- ((1 - p) * b * p)‖ := (norm_neg _).symm
      _ = ‖(1 - p) * (P b - star (P (star b))) * p‖ := by rw [← heq]
      _ ≤ ‖(1 - p) * (P b - star (P (star b)))‖ * ‖p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖1 - p‖ * ‖P b - star (P (star b))‖ * ‖p‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖P b - star (P (star b))‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1p_norm (norm_nonneg _)) hp_norm
          (norm_nonneg _) (by positivity)
      _ = ‖P b - star (P (star b))‖ := by ring
  · have heq : p * (P b - star (P (star b))) * (1 - p) = p * b * (1 - p) := by
      calc p * (P b - star (P (star b))) * (1 - p)
          = p * P b * (1 - p) - p * star (P (star b)) * (1 - p) := by
            rw [mul_sub p (P b) _, sub_mul _ _ (1 - p)]
        _ = p * b * (1 - p) := by rw [h12_Pb, hstar_21, sub_zero]
    calc ‖p * b * (1 - p)‖ = ‖p * (P b - star (P (star b))) * (1 - p)‖ := by rw [← heq]
      _ ≤ ‖p * (P b - star (P (star b)))‖ * ‖1 - p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖p‖ * ‖P b - star (P (star b))‖ * ‖1 - p‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖P b - star (P (star b))‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)) h1p_norm
          (norm_nonneg _) (by positivity)
      _ = ‖P b - star (P (star b))‖ := by ring

end CommutatorEstimates

/-! ### Section 2: Block Diagonal Operators (Definition 4.1 & Proposition 4.2) -/

section BlockDiagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed $\ast$-subalgebra of operators $b \in B(\mathcal{H})$ commuting with a star
projection $p$: $\|[b, p]\| = 0$. -/
def commutantStarSubalgebra {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {b | ‖lieBracket b p‖ = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_eq_zero] at ha hb ⊢
    rw [lieBracket_mul_left, ha, hb, mul_zero, zero_mul, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_eq_zero] at ha hb ⊢
    rw [lieBracket_add_left, ha, hb, add_zero]
  zero_mem' := by simp [lieBracket]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, lieBracket_smul_left,
      lieBracket_one_left, smul_zero, norm_zero]
  star_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [lieBracket_star_of_isSelfAdjoint hp.isSelfAdjoint, norm_neg, norm_star, ha]

lemma isClosed_commutantStarSubalgebra {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (commutantStarSubalgebra hp : Set (H →L[ℂ] H)) := by
  have hcont : Continuous (fun b : H →L[ℂ] H ↦ ‖lieBracket b p‖) := by
    have hlin : Continuous (fun b : H →L[ℂ] H ↦ b * p - p * b) :=
      (continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)
    exact continuous_norm.comp hlin
  exact isClosed_eq hcont continuous_const

/-- If $\|[d, p]\| = 0$, then $\|[b, p]\| = 0$ for every $b \in C^{\ast}(d)$
(`StarAlgebra.elemental ℂ d`). -/
theorem norm_lieBracket_eq_zero_of_mem_elemental {p d : H →L[ℂ] H} (hp : IsStarProjection p)
    (hd : ‖lieBracket d p‖ = 0) {b : H →L[ℂ] H} (hb : b ∈ StarAlgebra.elemental ℂ d) :
    ‖lieBracket b p‖ = 0 := by
  have hle : StarAlgebra.elemental ℂ d ≤ commutantStarSubalgebra hp :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hd))
      (isClosed_commutantStarSubalgebra hp)
  exact hle hb

/-- Definition 4.1: A bounded linear operator $d \in B(\mathcal{H})$ is *block diagonal* if
there exists an increasing sequence of finite-rank star projections $p_0 \le p_1 \le \cdots$ on
$\mathcal{H}$ such that $\|[d, p_n]\| = 0$ for all $n$ and $p_n \to \mathrm{id}_{\mathcal{H}}$ in
the strong operator topology. -/
def IsBlockDiagonal (d : H →L[ℂ] H) : Prop :=
  ∃ p : ℕ → H →L[ℂ] H,
    (∀ n, IsFiniteRankProj (p n)) ∧
    Monotone (fun n ↦ projRange (p n)) ∧
    TendstoSOTId p ∧
    ∀ n, ‖lieBracket d (p n)‖ = 0

/-- Proposition 4.2 (`\label{Prop:BlockDiagonal}`): Let $\mathcal{H}$ be a Hilbert space and
$d \in B(\mathcal{H})$. Then $d$ is block diagonal if and only if there exist an increasing
sequence of finite-rank star projections $\{p_n\}$ converging to $\mathrm{id}_{\mathcal{H}}$ in
the strong operator topology and a sequence of weight-$-1$ Rota–Baxter operators $\{P_n\}$ on
$B(\mathcal{H})$ such that each $P_n$ matches $p_n$ on $B(\mathcal{H})$ and is symmetric on
$C^{\ast}(d)$. -/
theorem isBlockDiagonal_iff_exists_symmetric_rotaBaxter (d : H →L[ℂ] H) :
    IsBlockDiagonal d ↔
      ∃ (p : ℕ → H →L[ℂ] H) (P : ℕ → RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H)),
        (∀ n, IsFiniteRankProj (p n)) ∧
        Monotone (fun n ↦ projRange (p n)) ∧
        TendstoSOTId p ∧
        ∀ n, MatchesOp (-1) (p n).toLinearMap (P n) ∧
          IsSymmetricOn (StarAlgebra.elemental ℂ d : Set (H →L[ℂ] H)) (P n) := by
  constructor
  · rintro ⟨p, hfin, hmono, hsot, hcomm⟩
    have hp : ∀ n, IsStarProjection (p n) := fun n ↦ (hfin n).1
    let P : ℕ → RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) := fun n ↦
      have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      upperTriangularBlockOperator (hp n)
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
    refine ⟨p, P, hfin, hmono, hsot, fun n ↦ ⟨?_, ?_⟩⟩
    · have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      exact matchesProj_upperTriangularBlockOp (hp n)
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))
    · intro b hb
      have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      have hb0 := norm_lieBracket_eq_zero_of_mem_elemental (hp n) (hcomm n) hb
      obtain ⟨h21_0, h12_0⟩ := (norm_lieBracket_eq_zero_iff (hp n) b).mp hb0
      have hdiff :
          ‖(P n) b - star ((P n) (star b))‖ ≤ ‖p n * b * (1 - p n)‖ + ‖(1 - p n) * b * p n‖ := by
        have hd := upperTriangularNegId_symmDiff (hp n) b
        have hPeq : (P n) b - star ((P n) (star b)) =
            p n * b * (1 - p n) - (1 - p n) * b * p n := hd
        rw [hPeq]
        exact norm_sub_le _ _
      rw [h12_0, h21_0, add_zero] at hdiff
      have hzero : ‖(P n) b - star ((P n) (star b))‖ = 0 :=
        le_antisymm hdiff (norm_nonneg _)
      have h0 : (P n) b - star ((P n) (star b)) = 0 := norm_eq_zero.mp hzero
      have h1 := congr_arg star (sub_eq_zero.mp h0)
      simpa using h1.symm
  · rintro ⟨p, P, hfin, hmono, hsot, hP⟩
    refine ⟨p, hfin, hmono, hsot, fun n ↦ ?_⟩
    have hp := (hfin n).1
    obtain ⟨hmatch, hsym⟩ := hP n
    have hdiag := subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn hp
      (StarAlgebra.elemental ℂ d : Set (H →L[ℂ] H))
      (fun a ha ↦ star_mem ha) (P n).toLinearMap (hmatch.matchesOpOn _) hsym
    have hd_mem : d ∈ StarAlgebra.elemental ℂ d := StarAlgebra.elemental.self_mem ℂ d
    obtain ⟨hd12, hd21, _⟩ := hdiag d hd_mem
    have h1 : (1 - p n) * d * p n = 0 := by
      ext x
      have h0 : (block21 (p n) d (projOnto (p n) x) : H) = 0 := by rw [hd21]; rfl
      exact h0
    have h2 : p n * d * (1 - p n) = 0 := by
      ext x
      have h0 : (block12 (p n) d (orthOnto (p n) x) : H) = 0 := by rw [hd12]; rfl
      exact h0
    rw [norm_lieBracket_eq_zero_iff hp, h1, h2, norm_zero]
    exact ⟨rfl, rfl⟩

end BlockDiagonal

/-! ### Section 3: Quasidiagonal Operators and Quasi-Symmetric Sequences (Definition 4.3) -/

section Quasidiagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed $\ast$-subalgebra of operators $b \in B(\mathcal{H})$ asymptotically commuting with a
sequence of star projections $\{p_n\}$: $\|[b, p_n]\| \to 0$ as $n \to \infty$. -/
def asympCommutantStarSubalgebra {p : ℕ → H →L[ℂ] H} (hp : ∀ n, IsStarProjection (p n)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {b | Filter.Tendsto (fun n ↦ ‖lieBracket b (p n)‖) Filter.atTop (nhds 0)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using (ha.const_mul ‖b‖).add (hb.const_mul ‖a‖))
    rw [lieBracket_mul_left]
    calc ‖a * lieBracket b (p n) + lieBracket a (p n) * b‖
        ≤ ‖a * lieBracket b (p n)‖ + ‖lieBracket a (p n) * b‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖lieBracket b (p n)‖ + ‖lieBracket a (p n)‖ * ‖b‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = ‖b‖ * ‖lieBracket a (p n)‖ + ‖a‖ * ‖lieBracket b (p n)‖ := by ring
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using ha.add hb)
    rw [lieBracket_add_left]
    exact norm_add_le _ _
  zero_mem' := by simp [lieBracket]
  algebraMap_mem' r := by
    simp [Algebra.algebraMap_eq_smul_one, lieBracket_smul_left]
  star_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine ha.congr fun n ↦ ?_
    rw [lieBracket_star_of_isSelfAdjoint (hp n).isSelfAdjoint, norm_neg, norm_star]

lemma isClosed_asympCommutantStarSubalgebra {p : ℕ → H →L[ℂ] H}
    (hp : ∀ n, IsStarProjection (p n)) :
    IsClosed (asympCommutantStarSubalgebra hp : Set (H →L[ℂ] H)) := by
  rw [← closure_eq_iff_isClosed]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_closure hx⟩
  rw [Metric.mem_closure_iff] at hx
  change Filter.Tendsto (fun n ↦ ‖lieBracket x (p n)‖) Filter.atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_mem, hxy⟩ := hx (ε / 4) (by linarith)
  rw [dist_eq_norm] at hxy
  have hy_lim : Filter.Tendsto (fun n ↦ ‖lieBracket y (p n)‖) Filter.atTop (nhds 0) := hy_mem
  rw [Metric.tendsto_atTop] at hy_lim
  obtain ⟨N, hN⟩ := hy_lim (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hdiff_le : ‖lieBracket (x - y) (p n)‖ ≤ 2 * ‖x - y‖ := by
    rw [lieBracket_def]
    calc ‖(x - y) * p n - p n * (x - y)‖
        ≤ ‖(x - y) * p n‖ + ‖p n * (x - y)‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ * ‖p n‖ + ‖p n‖ * ‖x - y‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (isStarProjection_opNorm_le_one (hp n)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (isStarProjection_opNorm_le_one (hp n)) (norm_nonneg _))
      _ = 2 * ‖x - y‖ := by ring
  have hy_n : ‖lieBracket y (p n)‖ < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hxy_decomp : lieBracket x (p n) = lieBracket (x - y) (p n) + lieBracket y (p n) := by
    rw [← lieBracket_add_left, sub_add_cancel]
  calc ‖lieBracket x (p n)‖
      ≤ ‖lieBracket (x - y) (p n)‖ + ‖lieBracket y (p n)‖ := by
        rw [hxy_decomp]; exact norm_add_le _ _
    _ < 2 * (ε / 4) + ε / 2 := add_lt_add (hdiff_le.trans_lt (by linarith)) hy_n
    _ = ε := by ring

/-- If $\|[d, p_n]\| \to 0$ as $n \to \infty$, then $\|[b, p_n]\| \to 0$ for every
$b \in C^{\ast}(d)$ (`StarAlgebra.elemental ℂ d`). -/
theorem tendsto_norm_lieBracket_of_mem_elemental {p : ℕ → H →L[ℂ] H}
    (hp : ∀ n, IsStarProjection (p n)) {d : H →L[ℂ] H}
    (hd : Filter.Tendsto (fun n ↦ ‖lieBracket d (p n)‖) Filter.atTop (nhds 0))
    {b : H →L[ℂ] H} (hb : b ∈ StarAlgebra.elemental ℂ d) :
    Filter.Tendsto (fun n ↦ ‖lieBracket b (p n)‖) Filter.atTop (nhds 0) := by
  have hle : StarAlgebra.elemental ℂ d ≤ asympCommutantStarSubalgebra hp :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr hd))
      (isClosed_asympCommutantStarSubalgebra hp)
  exact hle hb

/-- Definition 4.3: A bounded linear operator $d \in B(\mathcal{H})$ is *quasidiagonal* if
there exists an increasing sequence of finite-rank star projections $p_0 \le p_1 \le \cdots$ on
$\mathcal{H}$ such that $\|[d, p_n]\| \to 0$ as $n \to \infty$ and
$p_n \to \mathrm{id}_{\mathcal{H}}$ in the strong operator topology. -/
def IsQuasidiagonal (d : H →L[ℂ] H) : Prop :=
  ∃ p : ℕ → H →L[ℂ] H,
    (∀ n, IsFiniteRankProj (p n)) ∧
    Monotone (fun n ↦ projRange (p n)) ∧
    TendstoSOTId p ∧
    Filter.Tendsto (fun n ↦ ‖lieBracket d (p n)‖) Filter.atTop (nhds 0)

/-- Post-Proposition 4.4 definition: A sequence $\{P_n\}$ of weight-$-1$ Rota–Baxter operators on
$B(\mathcal{H})$ is a *quasi-symmetric Rota–Baxter operator sequence* with respect to projections
$\{p_n\}$ and a subset $S \subseteq B(\mathcal{H})$ if each $P_n$ matches $p_n$ on
$B(\mathcal{H})$ and $\|P_n(b) - P_n(b^{\ast})^{\ast}\| \to 0$ as $n \to \infty$ for all
$b \in S$. -/
def IsQuasiSymmetricRotaBaxterSeq (p : ℕ → H →L[ℂ] H)
    (P : ℕ → RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H)) (S : Set (H →L[ℂ] H)) : Prop :=
  (∀ n, MatchesOp (-1) (p n).toLinearMap (P n)) ∧
    ∀ b ∈ S, Filter.Tendsto (fun n ↦ ‖(P n) b - star ((P n) (star b))‖) Filter.atTop (nhds 0)

/-- Proposition 4.4: Let $\mathcal{H}$ be a Hilbert space and $d \in B(\mathcal{H})$. Then $d$
is quasidiagonal if and only if there exist an increasing sequence of finite-rank star
projections $\{p_n\}$ converging to $\mathrm{id}_{\mathcal{H}}$ in the strong operator topology
and a quasi-symmetric Rota–Baxter operator sequence $\{P_n\}$ of weight $-1$ on $B(\mathcal{H})$
with respect to $\{p_n\}$ and $C^{\ast}(d)$. -/
theorem isQuasidiagonal_iff_exists_quasiSymmetric_rotaBaxter (d : H →L[ℂ] H) :
    IsQuasidiagonal d ↔
      ∃ (p : ℕ → H →L[ℂ] H) (P : ℕ → RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H)),
        (∀ n, IsFiniteRankProj (p n)) ∧
        Monotone (fun n ↦ projRange (p n)) ∧
        TendstoSOTId p ∧
        IsQuasiSymmetricRotaBaxterSeq p P (StarAlgebra.elemental ℂ d : Set (H →L[ℂ] H)) := by
  constructor
  · rintro ⟨p, hfin, hmono, hsot, hcomm⟩
    have hp : ∀ n, IsStarProjection (p n) := fun n ↦ (hfin n).1
    let P : ℕ → RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) := fun n ↦
      have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      upperTriangularBlockOperator (hp n)
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
    refine ⟨p, P, hfin, hmono, hsot, fun n ↦ ?_, fun b hb ↦ ?_⟩
    · have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      exact matchesProj_upperTriangularBlockOp (hp n)
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))
    · have hb_lim := tendsto_norm_lieBracket_of_mem_elemental hp hcomm hb
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hb_lim.add hb_lim)
      have := completeSpace_projRange (hp n)
      have := completeSpace_orthRange (hp n)
      have hPeq : (P n) b - star ((P n) (star b)) =
          p n * b * (1 - p n) - (1 - p n) * b * p n :=
        upperTriangularNegId_symmDiff (hp n) b
      rw [hPeq]
      calc ‖p n * b * (1 - p n) - (1 - p n) * b * p n‖
          ≤ ‖p n * b * (1 - p n)‖ + ‖(1 - p n) * b * p n‖ := norm_sub_le _ _
        _ ≤ ‖lieBracket b (p n)‖ + ‖lieBracket b (p n)‖ :=
          add_le_add (norm_mul_mul_one_sub_le_norm_lieBracket (hp n) b)
            (norm_one_sub_mul_mul_le_norm_lieBracket (hp n) b)
  · rintro ⟨p, P, hfin, hmono, hsot, hmatch, hsym⟩
    refine ⟨p, hfin, hmono, hsot, ?_⟩
    have hp := fun n ↦ (hfin n).1
    have hd_lim := hsym d (StarAlgebra.elemental.self_mem ℂ d)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hd_lim.add hd_lim)
    obtain ⟨h1, h2⟩ := norm_offDiag_le_norm_symmDiff_of_matchesProj (hp n) (hmatch n) d
    exact (norm_lieBracket_le_add (p n) d).trans (add_le_add h1 h2)

/-- Every operator on a finite-dimensional Hilbert space is block diagonal (hence quasidiagonal). -/
theorem isBlockDiagonal_of_finiteDimensional [FiniteDimensional ℂ H] (d : H →L[ℂ] H) :
    IsBlockDiagonal d := by
  refine ⟨fun _ ↦ 1, fun _ ↦ ⟨⟨mul_one 1, star_one (H →L[ℂ] H)⟩, inferInstance⟩,
    fun _ _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds, fun _ ↦ by simp⟩

theorem isQuasidiagonal_of_finiteDimensional [FiniteDimensional ℂ H] (d : H →L[ℂ] H) :
    IsQuasidiagonal d := by
  refine ⟨fun _ ↦ 1, fun _ ↦ ⟨⟨mul_one 1, star_one (H →L[ℂ] H)⟩, inferInstance⟩,
    fun _ _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds, ?_⟩
  simp [lieBracket]

end Quasidiagonal

end Papers.arxiv_2109_07572
