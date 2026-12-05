module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2110_13108.MatrixTwoStrict

/-!
# Poincaré Sphere, Mixed State Ball, and Prolate Spheroid Locus in $\mathbb{R}^3$

This module formalizes the Bloch-sphere geometry and mixed-state identification in Section 4
(`main.tex` lines 268–277) of `arXiv:2110.13108v1` under standard Lean axioms:

- The real affine identification $\Phi : \mathbb{M}_2 \to \mathbb{R}^3$ sending
  $\begin{bmatrix} a & \alpha \\ \bar{\alpha} & 1 - a \end{bmatrix} \mapsto
  (a, \mathrm{Re}\,\alpha, \mathrm{Im}\,\alpha)$, yielding bundled equivalences between the set
  $\mathcal{P}_2$ of rank-one projections in $\mathbb{M}_2$ and the Poincaré sphere
  $\mathcal{B}_d = \{(x, y, z) : (x - \tfrac{1}{2})^2 + y^2 + z^2 = (\tfrac{1}{2})^2\}$, and
  between $\mathcal{S} = \{X \in \mathbb{M}_2^+ : 0 < \det(X) < \tfrac{1}{4},\ \mathrm{tr}(X) = 1\}$
  and the punctured open ball $\mathcal{B}^o \setminus \{(\tfrac{1}{2}, 0, 0)\}$.
- The center remark (`main.tex` line 275): $\tfrac{1}{2} I_2$ is absolutely compatible with
  $X \in [0, I_2]$ iff $X$ is a projection.
- The prolate spheroid locus (`main.tex` line 277, citing `[JKP, Theorem 3.7]`): for $A, X \in
  \mathcal{S}$, $A$ and $X$ are absolutely compatible iff
  $\|X - A\|_2 + \|X - (I_2 - A)\|_2 = 1$.

## Main declarations

- `poincareCenter`, `poincareSphere`, `poincareOpenBall`, `poincareClosedBall`,
  `poincareAntipode`, `thales_poincareSphere`.
- `blochCoords`, `blochMatrix`, `blochCoords_affine_comb`, `blochMatrix_affine_comb`,
  `isRankOneProjectionTwo_iff_blochCoords`, `isRankOneProjectionTwo_blochMatrix_iff`,
  `rankOneProjectionEquivPoincareSphere`.
- `IsMixedBlochState`, `IsMixedBlochState.le_one`, `isMixedBlochState_iff_blochCoords`,
  `isMixedBlochState_blochMatrix_iff`, `mixedBlochStateEquivPuncturedBall`,
  `IsMixedBlochState.of_isStrict_and_isAbsolutelyCompatible`,
  `isAbsolutelyCompatible_half_one_iff_isStarProjection`.
- `isAbsolutelyCompatible_iff_prolate_spheroid`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 4, lines 268–277):
  * Lines 269–270: `blochCoords`, `blochMatrix`, `poincareSphere`,
    `isRankOneProjectionTwo_iff_blochCoords`, `isRankOneProjectionTwo_blochMatrix_iff`,
    `rankOneProjectionEquivPoincareSphere`.
  * Lines 271–276: `IsMixedBlochState`, `poincareOpenBall`, `isMixedBlochState_iff_blochCoords`,
    `isMixedBlochState_blochMatrix_iff`, `mixedBlochStateEquivPuncturedBall`,
    `IsMixedBlochState.of_isStrict_and_isAbsolutelyCompatible`,
    `isAbsolutelyCompatible_half_one_iff_isStarProjection`.
  * Line 277 (`[JKP, Theorem 3.7]`): `isAbsolutelyCompatible_iff_prolate_spheroid`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Matrix Papers.arxiv_2110_13108
open VonNeumannAlgebra ContinuousLinearMap

namespace Papers.arxiv_2110_13108

section PoincareSphereGeometry

private lemma norm_sq_euclid3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_euclid3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Center $(\tfrac{1}{2}, 0, 0)$ of the Poincaré sphere in $\mathbb{R}^3$. -/
noncomputable def poincareCenter : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 0, 0]

theorem poincareCenter_def : poincareCenter = WithLp.toLp 2 ![1 / 2, 0, 0] := by rfl

@[simp, grind =] theorem poincareCenter_zero : poincareCenter 0 = 1 / 2 := by rfl
@[simp, grind =] theorem poincareCenter_one : poincareCenter 1 = 0 := by rfl
@[simp, grind =] theorem poincareCenter_two : poincareCenter 2 = 0 := by rfl

/-- The **Poincaré sphere** (Bloch sphere)
$\mathcal{B}_d = \{(x, y, z) \in \mathbb{R}^3 : (x - \tfrac{1}{2})^2 + y^2 + z^2 =
  (\tfrac{1}{2})^2\}$. -/
noncomputable def poincareSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere poincareCenter (1 / 2)

theorem poincareSphere_def : poincareSphere = Metric.sphere poincareCenter (1 / 2) := by rfl

/-- The open Poincaré ball
$\mathcal{B}^o =
  \{(x, y, z) \in \mathbb{R}^3 : (x - \tfrac{1}{2})^2 + y^2 + z^2 < (\tfrac{1}{2})^2\}$. -/
noncomputable def poincareOpenBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball poincareCenter (1 / 2)

theorem poincareOpenBall_def : poincareOpenBall = Metric.ball poincareCenter (1 / 2) := by rfl

/-- The closed Poincaré ball $\mathcal{B} = \mathcal{B}^o \cup \mathcal{B}_d$. -/
noncomputable def poincareClosedBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  poincareOpenBall ∪ poincareSphere

theorem poincareClosedBall_def : poincareClosedBall = poincareOpenBall ∪ poincareSphere := by rfl

/-- Coordinate equation for membership in $\mathcal{B}_d$. -/
theorem mem_poincareSphere_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ poincareSphere ↔ (v 0 - 1 / 2) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = (1 / 2) ^ 2 := by
  simp only [poincareSphere, Metric.mem_sphere, dist_eq_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclid3]
  simp [sub_zero]

/-- Coordinate inequality for membership in $\mathcal{B}^o$. -/
theorem mem_poincareOpenBall_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ poincareOpenBall ↔ (v 0 - 1 / 2) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 < (1 / 2) ^ 2 := by
  simp only [poincareOpenBall, Metric.mem_ball, dist_eq_norm]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclid3]
  simp [sub_zero]

/-- $\mathcal{B} = \mathcal{B}^o \cup \mathcal{B}_d$ coincides with the closed metric ball of
radius $\tfrac{1}{2}$ centered at $(\tfrac{1}{2}, 0, 0)$. -/
theorem poincareClosedBall_eq_closedBall :
    poincareClosedBall = Metric.closedBall poincareCenter (1 / 2) := by
  ext v
  simp only [poincareClosedBall, Set.mem_union, poincareOpenBall, poincareSphere,
    Metric.mem_ball, Metric.mem_sphere, Metric.mem_closedBall, le_iff_lt_or_eq]

/-- Antipodal map $v \mapsto (1, 0, 0) - v$ on the Poincaré sphere $\mathcal{B}_d$. -/
noncomputable def poincareAntipode (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • poincareCenter - v

theorem poincareAntipode_def (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode v = (2 : ℝ) • poincareCenter - v := by rfl

@[simp, grind =] theorem poincareAntipode_zero (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode v 0 = 1 - v 0 := by
  simp [poincareAntipode]

@[simp, grind =] theorem poincareAntipode_one (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode v 1 = -v 1 := by
  simp [poincareAntipode]

@[simp, grind =] theorem poincareAntipode_two (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode v 2 = -v 2 := by
  simp [poincareAntipode]

@[simp] theorem poincareAntipode_involutive (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode (poincareAntipode v) = v := by
  ext i; fin_cases i <;> simp

theorem poincareAntipode_injective : Function.Injective poincareAntipode :=
  Function.Involutive.injective poincareAntipode_involutive

@[simp] theorem poincareAntipode_mem_poincareSphere_iff (v : EuclideanSpace ℝ (Fin 3)) :
    poincareAntipode v ∈ poincareSphere ↔ v ∈ poincareSphere := by
  rw [mem_poincareSphere_iff, mem_poincareSphere_iff]
  simp only [poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
  constructor <;> intro h <;> linarith [show (1 - v 0 - 1 / 2) ^ 2 + (-v 1) ^ 2 + (-v 2) ^ 2 =
    (v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 by ring]

/-- Midpoint of $v$ and its antipode $v'$ is the Poincaré sphere center $(\tfrac{1}{2}, 0, 0)$. -/
theorem midpoint_poincareAntipode (v : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) • (v + poincareAntipode v) = poincareCenter := by
  ext i; fin_cases i
  · simp; ring
  · simp
  · simp

/-- **Thales' theorem on $\mathcal{B}_d$ (`main.tex` line 280).** Every diameter $Q Q'$ of
$\mathcal{B}_d$ subtends a right angle at any point $P \in \mathcal{B}_d$. -/
theorem thales_poincareSphere {P Q : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) (hQ : Q ∈ poincareSphere) :
    inner ℝ (P - Q) (P - poincareAntipode Q) = 0 := by
  rw [mem_poincareSphere_iff] at hP hQ
  rw [inner_euclid3]
  simp only [PiLp.sub_apply, poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
  linarith [show (P 0 - Q 0) * (P 0 - (1 - Q 0)) + (P 1 - Q 1) * (P 1 - -Q 1) +
      (P 2 - Q 2) * (P 2 - -Q 2) =
    ((P 0 - 1 / 2) ^ 2 + P 1 ^ 2 + P 2 ^ 2) - ((Q 0 - 1 / 2) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) by ring]

end PoincareSphereGeometry

section BlochIsomorphism

/-- Bloch-coordinate projection $\Phi(X) = (\mathrm{Re}\,X_{00}, \mathrm{Re}\,X_{01},
\mathrm{Im}\,X_{01}) \in \mathbb{R}^3$ (`main.tex` line 269). -/
noncomputable def blochCoords (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(matEntry X 0 0).re, (matEntry X 0 1).re, (matEntry X 0 1).im]

theorem blochCoords_def (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    blochCoords X =
      WithLp.toLp 2 ![(matEntry X 0 0).re, (matEntry X 0 1).re, (matEntry X 0 1).im] := by rfl

@[simp, grind =] theorem blochCoords_zero (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    blochCoords X 0 = (matEntry X 0 0).re := by rfl

@[simp, grind =] theorem blochCoords_one (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    blochCoords X 1 = (matEntry X 0 1).re := by rfl

@[simp, grind =] theorem blochCoords_two (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    blochCoords X 2 = (matEntry X 0 1).im := by rfl

/-- Inverse Bloch map $\Psi(x, y, z) = \begin{bmatrix} x & y + i z \\ y - i z & 1 - x
\end{bmatrix} \in \mathbb{M}_2$ (`main.tex` line 269). -/
noncomputable def blochMatrix (v : EuclideanSpace ℝ (Fin 3)) : Hn ℂ 2 →L[ℂ] Hn ℂ 2 :=
  ofMatEntries (v 0 : ℂ) ⟨v 1, v 2⟩ ⟨v 1, -v 2⟩ ((1 - v 0 : ℝ) : ℂ)

theorem blochMatrix_def (v : EuclideanSpace ℝ (Fin 3)) :
    blochMatrix v = ofMatEntries (v 0 : ℂ) ⟨v 1, v 2⟩ ⟨v 1, -v 2⟩ ((1 - v 0 : ℝ) : ℂ) := by rfl

private lemma blochMatrix_isSelfAdjoint (v : EuclideanSpace ℝ (Fin 3)) :
    IsSelfAdjoint (blochMatrix v) := by
  rw [isSelfAdjoint_iff, blochMatrix_def, ofMatEntries_star, ofMatEntries_inj]
  refine ⟨by simp, by apply Complex.ext <;> simp, by apply Complex.ext <;> simp, by simp⟩

private lemma blochMatrix_trace (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (opTwoEquivMatrixTwo (blochMatrix v)) = 1 := by
  rw [trace_opTwoEquivMatrixTwo, blochMatrix_def]
  simp

@[simp] theorem blochCoords_blochMatrix (v : EuclideanSpace ℝ (Fin 3)) :
    blochCoords (blochMatrix v) = v := by
  ext i; fin_cases i <;> simp [blochMatrix_def]

theorem blochMatrix_blochCoords {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hsa : IsSelfAdjoint X) (htr : Matrix.trace (opTwoEquivMatrixTwo X) = 1) :
    blochMatrix (blochCoords X) = X := by
  have hstar : star X = X := hsa.star_eq
  conv_lhs at hstar => rw [eq_ofMatEntries X]
  conv_rhs at hstar => rw [eq_ofMatEntries X]
  rw [ofMatEntries_star, ofMatEntries_inj] at hstar
  obtain ⟨hs00, hs01, _, _⟩ := hstar
  have h00_im : (matEntry X 0 0).im = 0 := by
    have := congrArg Complex.im hs00; simp at this; linarith
  rw [trace_opTwoEquivMatrixTwo] at htr
  have h11_eq : matEntry X 1 1 = 1 - matEntry X 0 0 := eq_sub_of_add_eq' htr
  conv_rhs => rw [eq_ofMatEntries X]
  rw [blochMatrix_def, ofMatEntries_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [h00_im]
  · apply Complex.ext <;> simp
  · have hs10 : matEntry X 1 0 = star (matEntry X 0 1) := by rw [← hs01, star_star]
    rw [hs10]; apply Complex.ext <;> simp
  · rw [h11_eq, Complex.ofReal_sub, Complex.ofReal_one]
    apply Complex.ext <;> simp [h00_im]

@[simp] theorem matEntry_real_smul (r : ℝ) (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (i j : Fin 2) :
    matEntry (r • X) i j = (r : ℂ) * matEntry X i j := by
  simp [matEntry_def, Complex.real_smul]

theorem ofReal_smul_op (r : ℝ) (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    r • X = (r : ℂ) • X := by
  ext w i; simp [Complex.real_smul]

/-- `blochCoords` is real-affine on operators. -/
theorem blochCoords_affine_comb (t : ℝ) (X Y : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    blochCoords ((1 - t) • X + t • Y) = (1 - t) • blochCoords X + t • blochCoords Y := by
  ext i
  fin_cases i <;>
    simp

/-- `blochMatrix` is real-affine on $\mathbb{R}^3$. -/
theorem blochMatrix_affine_comb (t : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    blochMatrix ((1 - t) • u + t • v) = (1 - t) • blochMatrix u + t • blochMatrix v := by
  rw [blochMatrix_def, blochMatrix_def, blochMatrix_def,
    ofReal_smul_op (1 - t), ofReal_smul_op t,
    ofMatEntries_smul, ofMatEntries_smul, ← ofMatEntries_add, ofMatEntries_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp; ring
  · apply Complex.ext <;> simp; ring

theorem blochCoords_one_sub {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2} :
    blochCoords (1 - X) = poincareAntipode (blochCoords X) := by
  ext i; fin_cases i <;> simp [matEntry_def]

theorem blochMatrix_poincareAntipode (v : EuclideanSpace ℝ (Fin 3)) :
    blochMatrix (poincareAntipode v) = 1 - blochMatrix v := by
  rw [blochMatrix_def, blochMatrix_def, ← ofMatEntries_one, ← ofMatEntries_sub, ofMatEntries_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

theorem blochCoords_half_one :
    blochCoords ((1 / 2 : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2)) = poincareCenter := by
  ext i
  fin_cases i <;> simp

theorem blochMatrix_poincareCenter :
    blochMatrix poincareCenter = (1 / 2 : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
  rw [blochMatrix_def, ofReal_smul_op (1 / 2 : ℝ),
    ← ofMatEntries_one, ofMatEntries_smul, ofMatEntries_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext
    · simp; norm_num
    · simp

/-- **Poincaré sphere bijection $\mathcal{P}_2 \simeq \mathcal{B}_d$ (`main.tex` lines 269–270).**
A matrix $P \in \mathbb{M}_2$ is a rank-one projection iff $P$ is self-adjoint with trace $1$ and
$\Phi(P) \in \mathcal{B}_d$. -/
theorem isRankOneProjectionTwo_iff_blochCoords (P : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsRankOneProjectionTwo P ↔
      IsSelfAdjoint P ∧ Matrix.trace (opTwoEquivMatrixTwo P) = 1 ∧
        blochCoords P ∈ poincareSphere := by
  rw [isRankOneProjectionTwo_iff_entries]
  refine ⟨fun ⟨a, α, _, _, hnorm, hP⟩ ↦ ?_, fun ⟨hsa, htr, hsphere⟩ ↦ ?_⟩
  · subst hP
    refine ⟨?_, ?_, ?_⟩
    · rw [isSelfAdjoint_iff, ofMatEntries_star, ofMatEntries_inj]; simp
    · rw [trace_opTwoEquivMatrixTwo]; simp
    · rw [mem_poincareSphere_iff]
      simp only [blochCoords_zero, blochCoords_one, blochCoords_two, matEntry_ofMatEntries_00,
        matEntry_ofMatEntries_01, Complex.ofReal_re]
      rw [Complex.normSq_apply] at hnorm
      linarith [show (a - 1 / 2) ^ 2 + α.re ^ 2 + α.im ^ 2 - (1 / 2) ^ 2 =
        (α.re * α.re + α.im * α.im) - a * (1 - a) by ring]
  · have hP := (blochMatrix_blochCoords hsa htr).symm
    set v := blochCoords P
    rw [mem_poincareSphere_iff] at hsphere
    let α : ℂ := ⟨v 1, v 2⟩
    have hnorm : Complex.normSq α = v 0 * (1 - v 0) := by
      rw [Complex.normSq_apply]
      dsimp only [α]
      linarith [show (v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (1 / 2) ^ 2 =
        (v 1 * v 1 + v 2 * v 2) - v 0 * (1 - v 0) by ring]
    have ha0 : 0 ≤ v 0 := by nlinarith [Complex.normSq_nonneg α]
    have ha1 : v 0 ≤ 1 := by nlinarith [Complex.normSq_nonneg α]
    refine ⟨v 0, α, ha0, ha1, hnorm, ?_⟩
    rw [hP, blochMatrix_def, ofMatEntries_inj]
    exact ⟨rfl, rfl, Complex.ext (by simp [α]) (by simp [α]), rfl⟩

/-- Inverse characterization: `blochMatrix v` is a rank-one projection iff $v \in \mathcal{B}_d$. -/
theorem isRankOneProjectionTwo_blochMatrix_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsRankOneProjectionTwo (blochMatrix v) ↔ v ∈ poincareSphere := by
  rw [isRankOneProjectionTwo_iff_blochCoords, blochCoords_blochMatrix]
  exact ⟨fun h ↦ h.2.2, fun hv ↦ ⟨blochMatrix_isSelfAdjoint v, blochMatrix_trace v, hv⟩⟩

/-- Bundled equivalence between rank-one projections $\mathcal{P}_2$ in $\mathbb{M}_2$ and the
Poincaré sphere $\mathcal{B}_d \subset \mathbb{R}^3$. -/
noncomputable def rankOneProjectionEquivPoincareSphere :
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsRankOneProjectionTwo P} ≃
      {v : EuclideanSpace ℝ (Fin 3) // v ∈ poincareSphere} where
  toFun P := ⟨blochCoords P.1, ((isRankOneProjectionTwo_iff_blochCoords P.1).mp P.2).2.2⟩
  invFun v := ⟨blochMatrix v.1, (isRankOneProjectionTwo_blochMatrix_iff v.1).mpr v.2⟩
  left_inv P := by
    obtain ⟨hsa, htr, _⟩ := (isRankOneProjectionTwo_iff_blochCoords P.1).mp P.2
    exact Subtype.ext (blochMatrix_blochCoords hsa htr)
  right_inv v := Subtype.ext (blochCoords_blochMatrix v.1)

@[simp, grind =] theorem rankOneProjectionEquivPoincareSphere_apply
    (P : {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsRankOneProjectionTwo P}) :
    (rankOneProjectionEquivPoincareSphere P : EuclideanSpace ℝ (Fin 3)) = blochCoords P.1 := by rfl

@[simp, grind =] theorem rankOneProjectionEquivPoincareSphere_symm_apply
    (v : {v : EuclideanSpace ℝ (Fin 3) // v ∈ poincareSphere}) :
    (rankOneProjectionEquivPoincareSphere.symm v : Hn ℂ 2 →L[ℂ] Hn ℂ 2) = blochMatrix v.1 := by rfl

end BlochIsomorphism

section MixedBlochStates

/-- The set $\mathcal{S} = \{X \in \mathbb{M}_2^+ : 0 < \det(X) < \tfrac{1}{4} \text{ and }
\mathrm{trace}(X) = 1\}$ of non-scalar strict mixed states (`main.tex` line 272). -/
def IsMixedBlochState (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) : Prop :=
  0 ≤ X ∧
    0 < (Matrix.det (opTwoEquivMatrixTwo X)).re ∧
    (Matrix.det (opTwoEquivMatrixTwo X)).re < 1 / 4 ∧
    Matrix.trace (opTwoEquivMatrixTwo X) = 1

theorem isMixedBlochState_def (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsMixedBlochState X = (0 ≤ X ∧
      0 < (Matrix.det (opTwoEquivMatrixTwo X)).re ∧
      (Matrix.det (opTwoEquivMatrixTwo X)).re < 1 / 4 ∧
      Matrix.trace (opTwoEquivMatrixTwo X) = 1) := by rfl

@[simp, grind =] theorem isMixedBlochState_iff {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2} :
    IsMixedBlochState X ↔ 0 ≤ X ∧
      0 < (Matrix.det (opTwoEquivMatrixTwo X)).re ∧
      (Matrix.det (opTwoEquivMatrixTwo X)).re < 1 / 4 ∧
      Matrix.trace (opTwoEquivMatrixTwo X) = 1 := Iff.rfl

/-- **Punctured open ball bijection $\mathcal{S} \simeq \mathcal{B}^o \setminus \{(\tfrac{1}{2},
0, 0)\}$ (`main.tex` lines 273–275).** -/
theorem isMixedBlochState_iff_blochCoords (X : Hn ℂ 2 →L[ℂ] Hn ℂ 2) :
    IsMixedBlochState X ↔
      IsSelfAdjoint X ∧ Matrix.trace (opTwoEquivMatrixTwo X) = 1 ∧
        blochCoords X ∈ poincareOpenBall \ {poincareCenter} := by
  refine ⟨fun ⟨hX0, hdet0, hdet4, htr⟩ ↦ ?_, fun ⟨hsa, htr, hv⟩ ↦ ?_⟩
  · have hsa : IsSelfAdjoint X := hX0.isSelfAdjoint
    refine ⟨hsa, htr, ?_, ?_⟩
    · rw [mem_poincareOpenBall_iff]
      have hX_eq := (blochMatrix_blochCoords hsa htr).symm
      set v := blochCoords X
      have hdet_eq : (Matrix.det (opTwoEquivMatrixTwo X)).re =
          v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2) := by
        rw [hX_eq, det_opTwoEquivMatrixTwo, blochMatrix_def]
        simp [sq]
      rw [hdet_eq] at hdet0
      linarith [show (v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (1 / 2) ^ 2 =
        -(v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2)) by ring]
    · simp only [Set.mem_singleton_iff]
      intro hcent
      have hX_cent : X = (1 / 2 : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
        rw [← blochMatrix_blochCoords hsa htr, hcent, blochMatrix_poincareCenter]
      rw [hX_cent, det_opTwoEquivMatrixTwo] at hdet4
      simp at hdet4
      norm_num at hdet4
  · obtain ⟨hball, hne⟩ := hv
    rw [mem_poincareOpenBall_iff] at hball
    simp only [Set.mem_singleton_iff] at hne
    have hX_eq := (blochMatrix_blochCoords hsa htr).symm
    set v := blochCoords X
    have hdet_eq : (Matrix.det (opTwoEquivMatrixTwo X)).re =
        v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2) := by
      rw [hX_eq, det_opTwoEquivMatrixTwo, blochMatrix_def]
      simp [sq]
    have hdet0 : 0 < (Matrix.det (opTwoEquivMatrixTwo X)).re := by
      rw [hdet_eq]
      linarith [show (v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (1 / 2) ^ 2 =
        -(v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2)) by ring]
    have hdet4 : (Matrix.det (opTwoEquivMatrixTwo X)).re < 1 / 4 := by
      rw [hdet_eq]
      have hsq_pos : 0 < (v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : v 0 - 1 / 2 = 0 := by nlinarith
        have h2 : v 1 = 0 := by nlinarith
        have h3 : v 2 = 0 := by nlinarith
        apply hne; ext i; fin_cases i <;> simp <;> linarith
      linarith [show v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2) =
        1 / 4 - ((v 0 - 1 / 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2) by ring]
    have hv0_pos : 0 < v 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hX0 : 0 ≤ X := by
      rw [hX_eq, blochMatrix_def, ContinuousLinearMap.nonneg_iff_isPositive,
        ContinuousLinearMap.isPositive_def']
      refine ⟨by rw [isSelfAdjoint_iff, ofMatEntries_star, ofMatEntries_inj]; refine ⟨by simp,
        by apply Complex.ext <;> simp, by apply Complex.ext <;> simp, by simp⟩, fun w ↦ ?_⟩
      simp only [ContinuousLinearMap.reApplyInnerSelf, PiLp.inner_apply, Fin.sum_univ_two,
        ofMatEntries_def, mkMatrixTwo_apply_zero, mkMatrixTwo_apply_one, scalarOp_apply,
        RCLike.inner_apply]
      have hre : RCLike.re
          (w 0 * (starRingEnd ℂ) ((v 0 : ℂ) * w 0 + (⟨v 1, v 2⟩ : ℂ) * w 1) +
           w 1 * (starRingEnd ℂ) ((⟨v 1, -v 2⟩ : ℂ) * w 0 + ((1 - v 0 : ℝ) : ℂ) * w 1)) =
          v 0 * ((w 0).re ^ 2 + (w 0).im ^ 2) + (1 - v 0) * ((w 1).re ^ 2 + (w 1).im ^ 2) +
            2 * (v 1 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
                 v 2 * ((w 0).im * (w 1).re - (w 0).re * (w 1).im)) := by
        simp [Complex.add_re, Complex.mul_re]; ring
      rw [hre]
      have hdet_nn : 0 ≤ v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2) := by linarith [hdet_eq]
      have hident :
          v 0 * (v 0 * ((w 0).re ^ 2 + (w 0).im ^ 2) + (1 - v 0) * ((w 1).re ^ 2 + (w 1).im ^ 2) +
            2 * (v 1 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
                 v 2 * ((w 0).im * (w 1).re - (w 0).re * (w 1).im))) =
          (v 0 * (w 0).re + v 1 * (w 1).re - v 2 * (w 1).im) ^ 2 +
            (v 0 * (w 0).im + v 1 * (w 1).im + v 2 * (w 1).re) ^ 2 +
            (v 0 * (1 - v 0) - (v 1 ^ 2 + v 2 ^ 2)) * ((w 1).re ^ 2 + (w 1).im ^ 2) := by
        ring
      have hprod_nn : 0 ≤ v 0 *
          (v 0 * ((w 0).re ^ 2 + (w 0).im ^ 2) + (1 - v 0) * ((w 1).re ^ 2 + (w 1).im ^ 2) +
            2 * (v 1 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
                 v 2 * ((w 0).im * (w 1).re - (w 0).re * (w 1).im))) := by
        rw [hident]; positivity
      exact nonneg_of_mul_nonneg_right hprod_nn hv0_pos
    exact ⟨hX0, hdet0, hdet4, htr⟩

/-- Inverse characterization: `blochMatrix v ∈ S` iff $v \in \mathcal{B}^o \setminus
\{(\tfrac{1}{2}, 0, 0)\}$. -/
theorem isMixedBlochState_blochMatrix_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsMixedBlochState (blochMatrix v) ↔ v ∈ poincareOpenBall \ {poincareCenter} := by
  rw [isMixedBlochState_iff_blochCoords, blochCoords_blochMatrix]
  exact ⟨fun h ↦ h.2.2, fun hv ↦ ⟨blochMatrix_isSelfAdjoint v, blochMatrix_trace v, hv⟩⟩

/-- Every mixed state $X \in \mathcal{S}$ satisfies $X \le I_2$ (and $I_2 - X \in \mathcal{S}$). -/
theorem IsMixedBlochState.le_one {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hX : IsMixedBlochState X) :
    X ≤ 1 := by
  obtain ⟨hsa, htr, hball, hne⟩ := (isMixedBlochState_iff_blochCoords X).mp hX
  have h1X : IsMixedBlochState (1 - X) := by
    rw [isMixedBlochState_iff_blochCoords]
    refine ⟨(IsSelfAdjoint.one _).sub hsa, ?_, ?_, ?_⟩
    · rw [map_sub, map_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr]; norm_num
    · rw [blochCoords_one_sub, mem_poincareOpenBall_iff]
      rw [mem_poincareOpenBall_iff] at hball
      simp only [poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
      linarith [show (1 - blochCoords X 0 - 1 / 2) ^ 2 + (-blochCoords X 1) ^ 2 +
          (-blochCoords X 2) ^ 2 =
        (blochCoords X 0 - 1 / 2) ^ 2 + blochCoords X 1 ^ 2 + blochCoords X 2 ^ 2 by ring]
    · simp only [Set.mem_singleton_iff, blochCoords_one_sub] at hne ⊢
      intro hcent
      apply hne
      have hpc : poincareAntipode poincareCenter = poincareCenter := by
        ext i; fin_cases i <;> simp; norm_num
      exact poincareAntipode_injective (hcent.trans hpc.symm)
  exact sub_nonneg.mp h1X.1

/-- Bundled equivalence between mixed states $\mathcal{S} \subset \mathbb{M}_2^+$ and the
punctured open Poincaré ball $\mathcal{B}^o \setminus \{(\tfrac{1}{2}, 0, 0)\}$. -/
noncomputable def mixedBlochStateEquivPuncturedBall :
    {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsMixedBlochState X} ≃
      {v : EuclideanSpace ℝ (Fin 3) // v ∈ poincareOpenBall \ {poincareCenter}} where
  toFun X := ⟨blochCoords X.1, ((isMixedBlochState_iff_blochCoords X.1).mp X.2).2.2⟩
  invFun v := ⟨blochMatrix v.1, (isMixedBlochState_blochMatrix_iff v.1).mpr v.2⟩
  left_inv X := by
    obtain ⟨hsa, htr, _⟩ := (isMixedBlochState_iff_blochCoords X.1).mp X.2
    exact Subtype.ext (blochMatrix_blochCoords hsa htr)
  right_inv v := Subtype.ext (blochCoords_blochMatrix v.1)

@[simp, grind =] theorem mixedBlochStateEquivPuncturedBall_apply
    (X : {X : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsMixedBlochState X}) :
    (mixedBlochStateEquivPuncturedBall X : EuclideanSpace ℝ (Fin 3)) = blochCoords X.1 := by rfl

@[simp, grind =] theorem mixedBlochStateEquivPuncturedBall_symm_apply
    (v : {v : EuclideanSpace ℝ (Fin 3) // v ∈ poincareOpenBall \ {poincareCenter}}) :
    (mixedBlochStateEquivPuncturedBall.symm v : Hn ℂ 2 →L[ℂ] Hn ℂ 2) = blochMatrix v.1 := by rfl

/-- **Remark (`main.tex` line 271, citing [JKP, Remark 3.4]).** Every strict and absolutely
compatible pair $A, B \in [0, I_2]_{\mathbb{M}_2}$ lies in $\mathcal{S}$. -/
theorem IsMixedBlochState.of_isStrict_and_isAbsolutelyCompatible
    {A B : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hA_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) A)
    (hB_st : IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) B)
    (hAB : IsAbsolutelyCompatible A B) :
    IsMixedBlochState A ∧ IsMixedBlochState B := by
  obtain ⟨P, Q, lam, hP, hQ, hPQ, hPQ', hlam0, hlam1, hA_eq, hB_eq⟩ :=
    isStrict_and_isAbsolutelyCompatible_matrixTwo_iff.mp ⟨hA_st, hB_st, hAB⟩
  obtain ⟨hP_sa, hP_tr, hP_sph⟩ := (isRankOneProjectionTwo_iff_blochCoords P).mp hP
  obtain ⟨hQ_sa, hQ_tr, hQ_sph⟩ := (isRankOneProjectionTwo_iff_blochCoords Q).mp hQ
  have hQ'_sa : IsSelfAdjoint (1 - Q) := (IsSelfAdjoint.one _).sub hQ_sa
  have hQ'_tr : Matrix.trace (opTwoEquivMatrixTwo (1 - Q)) = 1 := by
    rw [map_sub, map_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hQ_tr]; norm_num
  have hA_tr : Matrix.trace (opTwoEquivMatrixTwo A) = 1 := by
    rw [hA_eq, ofReal_smul_op (1 - lam), ofReal_smul_op lam,
      map_add, map_smul, map_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hP_tr, hQ_tr]
    simp
  have hB_tr : Matrix.trace (opTwoEquivMatrixTwo B) = 1 := by
    rw [hB_eq, ofReal_smul_op (1 - lam), ofReal_smul_op lam,
      map_add, map_smul, map_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hP_tr, hQ'_tr]
    simp
  obtain ⟨p, hp_def⟩ : ∃ p, p = blochCoords P := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = blochCoords Q := ⟨_, rfl⟩
  rw [← hp_def] at hP_sph
  rw [← hq_def] at hQ_sph
  have hpq_ne : p ≠ q := fun heq ↦ hPQ <| by
    rw [← blochMatrix_blochCoords hP_sa hP_tr, ← blochMatrix_blochCoords hQ_sa hQ_tr,
      ← hp_def, ← hq_def, heq]
  have hpq'_ne : p ≠ poincareAntipode q := fun heq ↦ hPQ' <| by
    rw [← blochMatrix_blochCoords hP_sa hP_tr, ← blochMatrix_blochCoords hQ'_sa hQ'_tr,
      blochCoords_one_sub, ← hp_def, ← hq_def, heq]
  have hp_sph : (p.ofLp 0 - 1 / 2) ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 = (1 / 2) ^ 2 :=
    (mem_poincareSphere_iff p).mp hP_sph
  have hq_sph : (q.ofLp 0 - 1 / 2) ^ 2 + q.ofLp 1 ^ 2 + q.ofLp 2 ^ 2 = (1 / 2) ^ 2 :=
    (mem_poincareSphere_iff q).mp hQ_sph
  have hpq_dist : 0 < (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 +
      (p.ofLp 2 - q.ofLp 2) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : p.ofLp 0 = q.ofLp 0 := by nlinarith
    have h1 : p.ofLp 1 = q.ofLp 1 := by nlinarith
    have h2 : p.ofLp 2 = q.ofLp 2 := by nlinarith
    apply hpq_ne; ext i; fin_cases i <;> assumption
  have hpq'_dist : 0 < (p.ofLp 0 - (1 - q.ofLp 0)) ^ 2 + (p.ofLp 1 + q.ofLp 1) ^ 2 +
      (p.ofLp 2 + q.ofLp 2) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : p.ofLp 0 = 1 - q.ofLp 0 := by nlinarith
    have h1 : p.ofLp 1 = -q.ofLp 1 := by nlinarith
    have h2 : p.ofLp 2 = -q.ofLp 2 := by nlinarith
    apply hpq'_ne; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, poincareAntipode_zero]; exact h0
    · simp only [Fin.mk_one, Fin.isValue, poincareAntipode_one]; exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue, poincareAntipode_two]; exact h2
  rw [isMixedBlochState_iff_blochCoords, isMixedBlochState_iff_blochCoords]
  refine ⟨⟨hAB.nonneg_left.isSelfAdjoint, hA_tr, ?_, ?_⟩,
    ⟨hAB.nonneg_right.isSelfAdjoint, hB_tr, ?_, ?_⟩⟩
  · rw [mem_poincareOpenBall_iff, hA_eq, blochCoords_affine_comb, ← hp_def, ← hq_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hident :
        ((1 - lam) * p.ofLp 0 + lam * q.ofLp 0 - 1 / 2) ^ 2 +
          ((1 - lam) * p.ofLp 1 + lam * q.ofLp 1) ^ 2 +
          ((1 - lam) * p.ofLp 2 + lam * q.ofLp 2) ^ 2 =
        (1 / 2) ^ 2 - lam * (1 - lam) *
          ((p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 + (p.ofLp 2 - q.ofLp 2) ^ 2) := by
      linear_combination (1 - lam) * hp_sph + lam * hq_sph
    have hpos : 0 < lam * (1 - lam) *
        ((p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 + (p.ofLp 2 - q.ofLp 2) ^ 2) :=
      mul_pos (mul_pos hlam0 (sub_pos.mpr hlam1)) hpq_dist
    rw [hident]
    exact sub_lt_self _ hpos
  · simp only [Set.mem_singleton_iff, hA_eq, blochCoords_affine_comb, ← hp_def, ← hq_def]
    intro hcent
    have h0 : (1 - lam) * p.ofLp 0 + lam * q.ofLp 0 = 1 / 2 :=
      congrFun (congrArg WithLp.ofLp hcent) 0
    have h1 : (1 - lam) * p.ofLp 1 + lam * q.ofLp 1 = 0 :=
      congrFun (congrArg WithLp.ofLp hcent) 1
    have h2 : (1 - lam) * p.ofLp 2 + lam * q.ofLp 2 = 0 :=
      congrFun (congrArg WithLp.ofLp hcent) 2
    have hsq_eq : ((1 - lam) * (p.ofLp 0 - 1 / 2)) ^ 2 + ((1 - lam) * p.ofLp 1) ^ 2 +
        ((1 - lam) * p.ofLp 2) ^ 2 =
        (lam * (q.ofLp 0 - 1 / 2)) ^ 2 + (lam * q.ofLp 1) ^ 2 + (lam * q.ofLp 2) ^ 2 := by
      have e0 : (1 - lam) * (p.ofLp 0 - 1 / 2) = -(lam * (q.ofLp 0 - 1 / 2)) := by
        linear_combination h0
      have e1 : (1 - lam) * p.ofLp 1 = -(lam * q.ofLp 1) := by linear_combination h1
      have e2 : (1 - lam) * p.ofLp 2 = -(lam * q.ofLp 2) := by linear_combination h2
      rw [e0, e1, e2]; ring
    have hlam_half : lam = 1 / 2 := by
      have hcomb : ((1 - lam) ^ 2 - lam ^ 2) * (1 / 4) = 0 := by
        linear_combination hsq_eq - (1 - lam) ^ 2 * hp_sph + lam ^ 2 * hq_sph
      linear_combination -2 * hcomb
    rw [hlam_half] at h0 h1 h2
    apply hpq'_ne; ext i; fin_cases i
    · change p.ofLp 0 = (poincareAntipode q).ofLp 0
      rw [show (poincareAntipode q).ofLp 0 = 1 - q.ofLp 0 from poincareAntipode_zero q]
      linear_combination 2 * h0
    · change p.ofLp 1 = (poincareAntipode q).ofLp 1
      rw [show (poincareAntipode q).ofLp 1 = -q.ofLp 1 from poincareAntipode_one q]
      linear_combination 2 * h1
    · change p.ofLp 2 = (poincareAntipode q).ofLp 2
      rw [show (poincareAntipode q).ofLp 2 = -q.ofLp 2 from poincareAntipode_two q]
      linear_combination 2 * h2
  · rw [mem_poincareOpenBall_iff, hB_eq, blochCoords_affine_comb, blochCoords_one_sub,
      ← hp_def, ← hq_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poincareAntipode_zero,
      poincareAntipode_one, poincareAntipode_two]
    have hident :
        ((1 - lam) * p.ofLp 0 + lam * (1 - q.ofLp 0) - 1 / 2) ^ 2 +
          ((1 - lam) * p.ofLp 1 + lam * -q.ofLp 1) ^ 2 +
          ((1 - lam) * p.ofLp 2 + lam * -q.ofLp 2) ^ 2 =
        (1 / 2) ^ 2 - lam * (1 - lam) *
          ((p.ofLp 0 - (1 - q.ofLp 0)) ^ 2 + (p.ofLp 1 + q.ofLp 1) ^ 2 +
            (p.ofLp 2 + q.ofLp 2) ^ 2) := by
      linear_combination (1 - lam) * hp_sph + lam * hq_sph
    have hpos : 0 < lam * (1 - lam) *
        ((p.ofLp 0 - (1 - q.ofLp 0)) ^ 2 + (p.ofLp 1 + q.ofLp 1) ^ 2 +
          (p.ofLp 2 + q.ofLp 2) ^ 2) :=
      mul_pos (mul_pos hlam0 (sub_pos.mpr hlam1)) hpq'_dist
    rw [hident]
    exact sub_lt_self _ hpos
  · simp only [Set.mem_singleton_iff, hB_eq, blochCoords_affine_comb, blochCoords_one_sub,
      ← hp_def, ← hq_def]
    intro hcent
    have h0 : (1 - lam) * p.ofLp 0 + lam * (1 - q.ofLp 0) = 1 / 2 := by
      simpa using congrFun (congrArg WithLp.ofLp hcent) 0
    have h1 : (1 - lam) * p.ofLp 1 + lam * -q.ofLp 1 = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp hcent) 1
    have h2 : (1 - lam) * p.ofLp 2 + lam * -q.ofLp 2 = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp hcent) 2
    have hsq_eq : ((1 - lam) * (p.ofLp 0 - 1 / 2)) ^ 2 + ((1 - lam) * p.ofLp 1) ^ 2 +
        ((1 - lam) * p.ofLp 2) ^ 2 =
        (lam * (q.ofLp 0 - 1 / 2)) ^ 2 + (lam * q.ofLp 1) ^ 2 + (lam * q.ofLp 2) ^ 2 := by
      have e0 : (1 - lam) * (p.ofLp 0 - 1 / 2) = lam * (q.ofLp 0 - 1 / 2) := by
        linear_combination h0
      have e1 : (1 - lam) * p.ofLp 1 = lam * q.ofLp 1 := by linear_combination h1
      have e2 : (1 - lam) * p.ofLp 2 = lam * q.ofLp 2 := by linear_combination h2
      rw [e0, e1, e2]
    have hlam_half : lam = 1 / 2 := by
      have hcomb : ((1 - lam) ^ 2 - lam ^ 2) * (1 / 4) = 0 := by
        linear_combination hsq_eq - (1 - lam) ^ 2 * hp_sph + lam ^ 2 * hq_sph
      linear_combination -2 * hcomb
    rw [hlam_half] at h0 h1 h2
    apply hpq_ne; ext i; fin_cases i
    · change p.ofLp 0 = q.ofLp 0; linear_combination 2 * h0
    · change p.ofLp 1 = q.ofLp 1; linear_combination 2 * h1
    · change p.ofLp 2 = q.ofLp 2; linear_combination 2 * h2

/-- **Center remark (`main.tex` line 275).** For $X \in [0, I_2]$, $\tfrac{1}{2} I_2$ is
absolutely compatible with $X$ iff $X$ is a projection (hence never for $X \in \mathcal{S}$). -/
theorem isAbsolutelyCompatible_half_one_iff_isStarProjection
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x : A} :
    IsAbsolutelyCompatible ((1 / 2 : ℝ) • (1 : A)) x ↔ IsStarProjection x := by
  have h1_half : (1 : A) - (1 / 2 : ℝ) • (1 : A) = (1 / 2 : ℝ) • (1 : A) := by
    conv_lhs => lhs; rw [← one_smul ℝ (1 : A)]
    rw [← sub_smul]; norm_num
  have hle : (1 / 2 : ℝ) • (1 : A) ≤ 1 := by
    rw [← sub_nonneg, h1_half]
    exact smul_nonneg (by norm_num) zero_le_one
  refine ⟨fun h ↦ ?_, fun hx ↦
    (isAbsolutelyCompatible_of_isStarProjection_right_iff
      (smul_nonneg (by positivity) zero_le_one) hle hx).mpr
      (by rw [Commute, SemiconjBy, smul_mul_assoc, one_mul, mul_smul_comm, mul_one])⟩
  have hx0 : 0 ≤ x := h.nonneg_right
  have h1 : (1 : A) - (1 / 2 : ℝ) • (1 : A) - x = (1 / 2 : ℝ) • (1 : A) - x := by
    rw [h1_half]
  have habs : (2 : ℝ) • CFC.abs ((1 / 2 : ℝ) • (1 : A) - x) = 1 := by
    have hsum := h.abs_add_abs_eq_one
    rw [h1, ← two_smul ℝ] at hsum; exact hsum
  have habs_eq : CFC.abs ((1 / 2 : ℝ) • (1 : A) - x) = (1 / 2 : ℝ) • (1 : A) := by
    have := congrArg ((1 / 2 : ℝ) • ·) habs
    simpa [smul_smul] using this
  have hsq : ((1 / 2 : ℝ) • (1 : A) - x) ^ 2 = (1 / 4 : ℝ) • (1 : A) := by
    have hsa : IsSelfAdjoint ((1 / 2 : ℝ) • (1 : A) - x) := by
      simp [IsSelfAdjoint, hx0.isSelfAdjoint.star_eq]
    calc ((1 / 2 : ℝ) • (1 : A) - x) ^ 2
        = star ((1 / 2 : ℝ) • (1 : A) - x) * ((1 / 2 : ℝ) • (1 : A) - x) := by
            rw [sq, hsa.star_eq]
      _ = CFC.abs ((1 / 2 : ℝ) • (1 : A) - x) * CFC.abs ((1 / 2 : ℝ) • (1 : A) - x) :=
            (CFC.abs_mul_abs _).symm
      _ = ((1 / 2 : ℝ) • (1 : A)) * ((1 / 2 : ℝ) • (1 : A)) := by rw [habs_eq]
      _ = (1 / 4 : ℝ) • (1 : A) := by simp [smul_smul]; norm_num
  refine ⟨?_, hx0.isSelfAdjoint⟩
  rw [isIdempotentElem_iff]
  have h4 : (4 : ℝ) • (((1 / 2 : ℝ) • (1 : A) - x) ^ 2) = 1 := by
    rw [hsq, smul_smul]; norm_num
  have hexp : (4 : ℝ) • (((1 / 2 : ℝ) • (1 : A) - x) ^ 2) =
      1 - (4 : ℝ) • x + (4 : ℝ) • (x * x) := by
    have hmul : ((1 / 2 : ℝ) • (1 : A) - x) ^ 2 =
        (1 / 4 : ℝ) • (1 : A) - x + x * x := by
      rw [sq, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
        rw [← add_smul]; norm_num
      have hqtr : ((1 / 2 : ℝ) * (1 / 2)) • (1 : A) = (1 / 4 : ℝ) • (1 : A) := by norm_num
      rw [hqtr, sub_eq_add_neg, neg_sub, ← add_sub_assoc, add_sub_right_comm, sub_sub, hhalf]
    rw [hmul, smul_add, smul_sub, smul_smul]
    norm_num
  rw [hexp] at h4
  have h4x : (4 : ℝ) • (x * x) = (4 : ℝ) • x := by
    calc (4 : ℝ) • (x * x)
        = (1 - (4 : ℝ) • x + (4 : ℝ) • (x * x)) + (4 : ℝ) • x - 1 := by abel
      _ = 1 + (4 : ℝ) • x - 1 := by rw [h4]
      _ = (4 : ℝ) • x := by abel
  simpa [smul_smul] using congrArg ((1 / 4 : ℝ) • ·) h4x

end MixedBlochStates

section ProlateSpheroidLocus

private lemma blochMatrix_sub_mul_self (u v : EuclideanSpace ℝ (Fin 3)) :
    (blochMatrix u - blochMatrix v) * (blochMatrix u - blochMatrix v) =
      (dist u v ^ 2 : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
  have hdist : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
    rw [dist_eq_norm, norm_sq_euclid3]; simp
  rw [blochMatrix_def, blochMatrix_def, ← ofMatEntries_sub, ofMatEntries_mul, hdist,
    ofReal_smul_op ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2),
    ← ofMatEntries_one, ofMatEntries_smul, ofMatEntries_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · (apply Complex.ext <;> simp [sq, Complex.ofReal_re, Complex.ofReal_im]); all_goals ring
  · (apply Complex.ext <;> simp [sq, Complex.ofReal_re, Complex.ofReal_im]); all_goals ring
  · (apply Complex.ext <;> simp [sq, Complex.ofReal_re, Complex.ofReal_im]); all_goals ring
  · (apply Complex.ext <;> simp [sq, Complex.ofReal_re, Complex.ofReal_im]); all_goals ring

private lemma cfcAbs_blochMatrix_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    CFC.abs (blochMatrix u - blochMatrix v) =
      (dist u v : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
  have hsa : IsSelfAdjoint (blochMatrix u - blochMatrix v) :=
    (blochMatrix_isSelfAdjoint u).sub (blochMatrix_isSelfAdjoint v)
  have hsq : star (blochMatrix u - blochMatrix v) * (blochMatrix u - blochMatrix v) =
      ((dist u v : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2)) *
      ((dist u v : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2)) := by
    rw [hsa.star_eq, blochMatrix_sub_mul_self, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
      sq]
  rw [CFC.abs]
  exact CFC.sqrt_unique hsq.symm (smul_nonneg dist_nonneg zero_le_one)

/-- **Prolate spheroid locus (`main.tex` line 277, citing `[JKP, Theorem 3.7]`).** For mixed states
$A, X \in \mathcal{S}$, $A$ and $X$ are absolutely compatible if and only if $X$ lies on the
prolate spheroid in $\mathbb{R}^3$ with foci $\Phi(A)$ and $\Phi(I_2 - A)$ and major axis $1$:
$$\|\Phi(X) - \Phi(A)\|_2 + \|\Phi(X) - \Phi(I_2 - A)\|_2 = 1.$$ -/
theorem isAbsolutelyCompatible_iff_prolate_spheroid {A X : Hn ℂ 2 →L[ℂ] Hn ℂ 2}
    (hA : IsMixedBlochState A) (hX : IsMixedBlochState X) :
    IsAbsolutelyCompatible A X ↔
      dist (blochCoords X) (blochCoords A) +
        dist (blochCoords X) (blochCoords (1 - A)) = 1 := by
  obtain ⟨hA_sa, hA_tr, _⟩ := (isMixedBlochState_iff_blochCoords A).mp hA
  obtain ⟨hX_sa, hX_tr, _⟩ := (isMixedBlochState_iff_blochCoords X).mp hX
  have h1A_sa : IsSelfAdjoint (1 - A) := (IsSelfAdjoint.one _).sub hA_sa
  have h1A_tr : Matrix.trace (opTwoEquivMatrixTwo (1 - A)) = 1 := by
    rw [map_sub, map_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA_tr]; norm_num
  have hA_eq : A = blochMatrix (blochCoords A) := (blochMatrix_blochCoords hA_sa hA_tr).symm
  have hX_eq : X = blochMatrix (blochCoords X) := (blochMatrix_blochCoords hX_sa hX_tr).symm
  have h1A_eq : 1 - A = blochMatrix (blochCoords (1 - A)) :=
    (blochMatrix_blochCoords h1A_sa h1A_tr).symm
  have habs_sum : CFC.abs (A - X) + CFC.abs (1 - A - X) =
      (dist (blochCoords X) (blochCoords A) + dist (blochCoords X) (blochCoords (1 - A))) •
        (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
    calc CFC.abs (A - X) + CFC.abs (1 - A - X)
        = CFC.abs (blochMatrix (blochCoords A) - blochMatrix (blochCoords X)) +
            CFC.abs (blochMatrix (blochCoords (1 - A)) - blochMatrix (blochCoords X)) := by
          rw [← hA_eq, ← hX_eq, ← h1A_eq]
      _ = (dist (blochCoords A) (blochCoords X) : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) +
            (dist (blochCoords (1 - A)) (blochCoords X) : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
          rw [cfcAbs_blochMatrix_sub, cfcAbs_blochMatrix_sub]
      _ = (dist (blochCoords X) (blochCoords A) + dist (blochCoords X) (blochCoords (1 - A))) •
            (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
          rw [← add_smul, dist_comm (blochCoords A), dist_comm (blochCoords (1 - A))]
  have hone_ne : (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) ≠ 0 := by
    intro h0
    have h1 : ((1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (WithLp.toLp 2 ![1, 0])) 0 =
        ((0 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) (WithLp.toLp 2 ![1, 0])) 0 := by rw [h0]
    simp at h1
  rw [isAbsolutelyCompatible_iff, habs_sum]
  refine ⟨fun ⟨_, _, _, _, hsum⟩ ↦ ?_, fun hdist ↦
    ⟨hA.1, hA.le_one, hX.1, hX.le_one, by rw [hdist, one_smul]⟩⟩
  have h1 : (dist (blochCoords X) (blochCoords A) +
      dist (blochCoords X) (blochCoords (1 - A))) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) =
      (1 : ℝ) • (1 : Hn ℂ 2 →L[ℂ] Hn ℂ 2) := by
    simpa [one_smul] using hsum
  exact smul_left_injective ℝ hone_ne h1

end ProlateSpheroidLocus

end Papers.arxiv_2110_13108
