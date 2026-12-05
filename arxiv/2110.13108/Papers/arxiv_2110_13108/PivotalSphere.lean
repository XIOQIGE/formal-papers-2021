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

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2110_13108.BlochSphere

/-!
# Pivotal Poincaré Spheres in $\mathbb{R}^3$

This module formalizes the geometric theory of pivotal Poincaré spheres $P_\lambda$ in Section 4
(`main.tex` lines 279–317, Figure 1) of `arXiv:2110.13108v1`:

- Definition of the pivotal Poincaré sphere $P_\lambda$ ($P \in \mathcal{B}_d$, $0 < \lambda < 1$)
  with diameter $P M$ where $M = (1 - \lambda) P + \lambda P'$, and identification
  $P_1 = \mathcal{B}_d$ (Item 3).
- Thales characterization $X \in P_\lambda \iff \langle X - P, X - M \rangle = 0$ (Item 4), chord
  intersections $P Q \cap P_\lambda$ and $P Q' \cap P_\lambda$ of Figure 1 (Items 1, 2, 4),
  internal tangency of $P_\lambda$ to $\mathcal{B}_d$ at $P$ (Items 1–2), and coplanarity and
  parallelism of diameters $A B$ and $Q Q'$ (Item 1).
- Bijection between $\mathcal{B}_d$ and $P_\lambda$ via $R \mapsto (1 - \lambda) P + \lambda R$
  (Item 5) and bijection between rank-one projections
  $R \in \mathcal{P}_2 \setminus \{P, I_2 - P\}$ and diametrically opposite strict absolutely
  compatible pairs $(C, D)$ on $P_\lambda$ (Item 6).

## Main declarations

- `pivotalSphere`, `pivotalSphere_def`, `pivotalSphere_one`,
  `mem_pivotalSphere_iff_inner_eq_zero`.
- `pivotalSphere_chord_geometry`, `pivotalSphere_tangency`,
  `pivotalSphere_coplanar_and_parallel`.
- `pivotalSphere_antipodal_bijection`, `poincareSphereEquivPivotalSphere`,
  `poincareSphereEquivPivotalSphere_apply`, `poincareSphereEquivPivotalSphere_symm_apply`.
- `matrixTwo_pivotalSphere_bijection`, `rankOneProjectionEquivPivotalCompatiblePair`,
  `rankOneProjectionEquivPivotalCompatiblePair_apply`,
  `rankOneProjectionEquivPivotalCompatiblePair_symm_apply`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 4, lines 279–317):
  * Line 279 (Item 1): `pivotalSphere_chord_geometry`, `pivotalSphere_tangency`,
    `pivotalSphere_coplanar_and_parallel`.
  * Line 280 (Item 2): `pivotalSphere_chord_geometry`, `pivotalSphere_tangency`.
  * Lines 281–284 (Items 3–4 & Figure 1): `pivotalSphere`, `pivotalSphere_one`,
    `mem_pivotalSphere_iff_inner_eq_zero`, `pivotalSphere_chord_geometry`.
  * Line 312 (Item 5): `pivotalSphere_antipodal_bijection`, `poincareSphereEquivPivotalSphere`.
  * Line 313 (Item 6): `matrixTwo_pivotalSphere_bijection`,
    `rankOneProjectionEquivPivotalCompatiblePair`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Matrix Papers.arxiv_2110_13108
open VonNeumannAlgebra ContinuousLinearMap

namespace Papers.arxiv_2110_13108

section PivotalPoincareSpheres

private lemma norm_sq_euclid3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_euclid3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Pivotal Poincaré sphere $P_\lambda$ (`main.tex` lines 281–284).** For $P \in \mathcal{B}_d$
and $0 < \lambda < 1$, $P_\lambda$ is the sphere of radius $\lambda / 2$ centered at
$(1 - \lambda / 2) P + (\lambda / 2) P'$, having diameter $P M$ where
$M = (1 - \lambda) P + \lambda P'$. -/
noncomputable def pivotalSphere (P : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere ((1 - lam / 2) • P + (lam / 2) • poincareAntipode P) (lam / 2)

/-- Definitional unfolding of `pivotalSphere`. -/
theorem pivotalSphere_def (P : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    pivotalSphere P lam =
      Metric.sphere ((1 - lam / 2) • P + (lam / 2) • poincareAntipode P) (lam / 2) := by rfl

/-- **Item (3) (`main.tex` line 281).** At $\lambda = 1$, $P_1$ is the standard Poincaré sphere
$\mathcal{B}_d$. -/
theorem pivotalSphere_one (P : EuclideanSpace ℝ (Fin 3)) :
    pivotalSphere P 1 = poincareSphere := by
  have hc : (1 - (1 : ℝ) / 2) • P + ((1 : ℝ) / 2) • poincareAntipode P = poincareCenter := by
    rw [← midpoint_poincareAntipode P, smul_add]; congr 1; norm_num
  ext v
  rw [pivotalSphere_def, hc, mem_poincareSphere_iff, Metric.mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclid3]
  simp [sub_zero]

/-- **Item (4) (`main.tex` lines 282–284).** For $P \in \mathcal{B}_d$ and $\lambda > 0$, a point
$X \in \mathbb{R}^3$ lies on $P_\lambda$ iff $P M$ subtends a right angle at $X$, i.e.,
$\langle X - P, X - ((1 - \lambda) P + \lambda P') \rangle = 0$. -/
theorem mem_pivotalSphere_iff_inner_eq_zero {P X : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam : 0 < lam) :
    X ∈ pivotalSphere P lam ↔
      inner ℝ (X - P) (X - ((1 - lam) • P + lam • poincareAntipode P)) = 0 := by
  rw [mem_poincareSphere_iff] at hP
  simp only [pivotalSphere, Metric.mem_sphere, dist_eq_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclid3, inner_euclid3]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
  have hident :
      (X.ofLp 0 - ((1 - lam / 2) * P.ofLp 0 + lam / 2 * (1 - P.ofLp 0))) ^ 2 +
        (X.ofLp 1 - ((1 - lam / 2) * P.ofLp 1 + lam / 2 * -P.ofLp 1)) ^ 2 +
        (X.ofLp 2 - ((1 - lam / 2) * P.ofLp 2 + lam / 2 * -P.ofLp 2)) ^ 2 - (lam / 2) ^ 2 =
      (X.ofLp 0 - P.ofLp 0) * (X.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * (1 - P.ofLp 0))) +
        (X.ofLp 1 - P.ofLp 1) * (X.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -P.ofLp 1)) +
        (X.ofLp 2 - P.ofLp 2) * (X.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -P.ofLp 2)) := by
    linear_combination lam ^ 2 * hP
  rw [← sub_eq_zero, hident]

/-- **Items (1), (2), and (4) (`main.tex` lines 279–284, Figure 1).** For $P, Q \in \mathcal{B}_d$
with $P \notin \{Q, Q'\}$ and $0 < \lambda < 1$, setting $A = (1 - \lambda) P + \lambda Q$ and
$B = (1 - \lambda) P + \lambda Q'$:
1. $A B$ subtends a right angle at $P$ ($\langle P - A, P - B \rangle = 0$);
2. $A$ and $B$ are antipodal endpoints of a diameter of $P_\lambda$ ($A, B \in P_\lambda$ with
   midpoint equal to the center of $P_\lambda$, and $X \in P_\lambda \iff
   \langle X - A, X - B \rangle = 0$);
3. The chords $t \mapsto (1 - t) P + t Q$ and $t \mapsto (1 - t) P + t Q'$ meet $P_\lambda$ at
   $t = 0$ ($P$) and uniquely for $t \ne 0$ at $t = \lambda$ ($A$ and $B$). -/
theorem pivotalSphere_chord_geometry {P Q : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) (hQ : Q ∈ poincareSphere)
    (hPQ : P ≠ Q) (hPQ' : P ≠ poincareAntipode Q) {lam : ℝ} (hlam0 : 0 < lam) :
    let A := (1 - lam) • P + lam • Q
    let B := (1 - lam) • P + lam • poincareAntipode Q
    inner ℝ (P - A) (P - B) = 0 ∧
    A ∈ pivotalSphere P lam ∧ B ∈ pivotalSphere P lam ∧
    (1 / 2 : ℝ) • (A + B) = (1 - lam / 2) • P + (lam / 2) • poincareAntipode P ∧
    (∀ X : EuclideanSpace ℝ (Fin 3), X ∈ pivotalSphere P lam ↔ inner ℝ (X - A) (X - B) = 0) ∧
    (∀ t : ℝ, (1 - t) • P + t • Q ∈ pivotalSphere P lam ↔ t = 0 ∨ t = lam) ∧
    (∀ t : ℝ, (1 - t) • P + t • poincareAntipode Q ∈ pivotalSphere P lam ↔ t = 0 ∨ t = lam) := by
  dsimp only
  set A := (1 - lam) • P + lam • Q
  set B := (1 - lam) • P + lam • poincareAntipode Q
  have hPA : P - A = lam • (P - Q) := by
    ext i; simp [A]; ring
  have hPB : P - B = lam • (P - poincareAntipode Q) := by
    ext i; simp [B]; ring
  have hright : inner ℝ (P - A) (P - B) = 0 := by
    rw [hPA, hPB, inner_smul_left, inner_smul_right, thales_poincareSphere hP hQ]
    simp
  have hmid : (1 / 2 : ℝ) • (A + B) = (1 - lam / 2) • P + (lam / 2) • poincareAntipode P := by
    ext i; fin_cases i
    · simp [A, B]; ring
    · simp [A, B]; ring
    · simp [A, B]; ring
  have hdiam : ∀ X : EuclideanSpace ℝ (Fin 3),
      X ∈ pivotalSphere P lam ↔ inner ℝ (X - A) (X - B) = 0 := fun X ↦ by
    rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0, inner_euclid3, inner_euclid3]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, B,
      poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
    have hP_eq := (mem_poincareSphere_iff P).mp hP
    have hQ_eq := (mem_poincareSphere_iff Q).mp hQ
    have hident :
        ((X.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * Q.ofLp 0)) *
          (X.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * (1 - Q.ofLp 0))) +
        (X.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * Q.ofLp 1)) *
          (X.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -Q.ofLp 1)) +
        (X.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * Q.ofLp 2)) *
          (X.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -Q.ofLp 2))) =
        ((X.ofLp 0 - P.ofLp 0) * (X.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * (1 - P.ofLp 0))) +
        (X.ofLp 1 - P.ofLp 1) * (X.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -P.ofLp 1)) +
        (X.ofLp 2 - P.ofLp 2) * (X.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -P.ofLp 2))) := by
      linear_combination lam ^ 2 * (hP_eq - hQ_eq)
    rw [hident]
  have hA_mem : A ∈ pivotalSphere P lam := by rw [hdiam]; simp
  have hB_mem : B ∈ pivotalSphere P lam := by rw [hdiam]; simp
  have hP_eq := (mem_poincareSphere_iff P).mp hP
  have hQ_eq := (mem_poincareSphere_iff Q).mp hQ
  have hpq_dist : 0 < (P.ofLp 0 - Q.ofLp 0) ^ 2 + (P.ofLp 1 - Q.ofLp 1) ^ 2 +
      (P.ofLp 2 - Q.ofLp 2) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : P.ofLp 0 = Q.ofLp 0 := by nlinarith
    have h1 : P.ofLp 1 = Q.ofLp 1 := by nlinarith
    have h2 : P.ofLp 2 = Q.ofLp 2 := by nlinarith
    apply hPQ; ext i; fin_cases i <;> assumption
  have hpq'_dist : 0 < (P.ofLp 0 - (1 - Q.ofLp 0)) ^ 2 + (P.ofLp 1 + Q.ofLp 1) ^ 2 +
      (P.ofLp 2 + Q.ofLp 2) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : P.ofLp 0 = 1 - Q.ofLp 0 := by nlinarith
    have h1 : P.ofLp 1 = -Q.ofLp 1 := by nlinarith
    have h2 : P.ofLp 2 = -Q.ofLp 2 := by nlinarith
    apply hPQ'; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, poincareAntipode_zero]; exact h0
    · simp only [Fin.mk_one, Fin.isValue, poincareAntipode_one]; exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue, poincareAntipode_two]; exact h2
  have hchord1 : ∀ t : ℝ, (1 - t) • P + t • Q ∈ pivotalSphere P lam ↔ t = 0 ∨ t = lam := fun t ↦ by
    rw [hdiam, inner_euclid3]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, B,
      poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
    have hident :
        (((1 - t) * P.ofLp 0 + t * Q.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * Q.ofLp 0)) *
          ((1 - t) * P.ofLp 0 + t * Q.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * (1 - Q.ofLp 0))) +
        ((1 - t) * P.ofLp 1 + t * Q.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * Q.ofLp 1)) *
          ((1 - t) * P.ofLp 1 + t * Q.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -Q.ofLp 1)) +
        ((1 - t) * P.ofLp 2 + t * Q.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * Q.ofLp 2)) *
          ((1 - t) * P.ofLp 2 + t * Q.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -Q.ofLp 2))) =
        t * (t - lam) *
          ((P.ofLp 0 - Q.ofLp 0) ^ 2 + (P.ofLp 1 - Q.ofLp 1) ^ 2 + (P.ofLp 2 - Q.ofLp 2) ^ 2) := by
      linear_combination lam * (lam - t) * (hP_eq - hQ_eq)
    rw [hident, mul_eq_zero, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hpq_dist.ne', fun h ↦ Or.inl h⟩
  have hchord2 : ∀ t : ℝ,
      (1 - t) • P + t • poincareAntipode Q ∈ pivotalSphere P lam ↔ t = 0 ∨ t = lam := fun t ↦ by
    rw [hdiam, inner_euclid3]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, B,
      poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
    have hident :
        (((1 - t) * P.ofLp 0 + t * (1 - Q.ofLp 0) - ((1 - lam) * P.ofLp 0 + lam * Q.ofLp 0)) *
          ((1 - t) * P.ofLp 0 + t * (1 - Q.ofLp 0) -
            ((1 - lam) * P.ofLp 0 + lam * (1 - Q.ofLp 0))) +
        ((1 - t) * P.ofLp 1 + t * -Q.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * Q.ofLp 1)) *
          ((1 - t) * P.ofLp 1 + t * -Q.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -Q.ofLp 1)) +
        ((1 - t) * P.ofLp 2 + t * -Q.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * Q.ofLp 2)) *
          ((1 - t) * P.ofLp 2 + t * -Q.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -Q.ofLp 2))) =
        t * (t - lam) *
          ((P.ofLp 0 - (1 - Q.ofLp 0)) ^ 2 + (P.ofLp 1 + Q.ofLp 1) ^ 2 +
            (P.ofLp 2 + Q.ofLp 2) ^ 2) := by
      linear_combination lam * (lam - t) * (hP_eq - hQ_eq)
    rw [hident, mul_eq_zero, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hpq'_dist.ne', fun h ↦ Or.inl h⟩
  exact ⟨hright, hA_mem, hB_mem, hmid, hdiam, hchord1, hchord2⟩

/-- **Tangency of $P_\lambda$ to $\mathcal{B}_d$ (`main.tex` lines 279–280).** For $P \in
\mathcal{B}_d$ and $0 < \lambda < 1$, $P_\lambda$ touches $\mathcal{B}_d$ internally at $P$, i.e.,
$P_\lambda \cap \mathcal{B}_d = \{P\}$ and $P_\lambda \setminus \{P\} \subseteq \mathcal{B}^o$. -/
theorem pivotalSphere_tangency {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    pivotalSphere P lam ∩ poincareSphere = {P} ∧
      pivotalSphere P lam \ {P} ⊆ poincareOpenBall := by
  have hP_in : P ∈ pivotalSphere P lam := by
    rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0]; simp
  have hP_eq := (mem_poincareSphere_iff P).mp hP
  have hball_le : ∀ X ∈ pivotalSphere P lam,
      (X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 ≤ (1 / 2) ^ 2 ∧
        ((X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 = (1 / 2) ^ 2 ↔ X = P) :=
    fun X hX ↦ by
    rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0, inner_euclid3] at hX
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two] at hX
    have hsum0 : lam * ((X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 - (1 / 2) ^ 2) +
        (1 - lam) * ((X.ofLp 0 - P.ofLp 0) ^ 2 + (X.ofLp 1 - P.ofLp 1) ^ 2 +
          (X.ofLp 2 - P.ofLp 2) ^ 2) = 0 := by
      linear_combination hX + lam * hP_eq
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    have hdist_nn : 0 ≤ (X.ofLp 0 - P.ofLp 0) ^ 2 + (X.ofLp 1 - P.ofLp 1) ^ 2 +
        (X.ofLp 2 - P.ofLp 2) ^ 2 := by positivity
    have hterm2_nn : 0 ≤ (1 - lam) * ((X.ofLp 0 - P.ofLp 0) ^ 2 + (X.ofLp 1 - P.ofLp 1) ^ 2 +
        (X.ofLp 2 - P.ofLp 2) ^ 2) := mul_nonneg h1lam.le hdist_nn
    have hterm1_le : lam * ((X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 - (1 / 2) ^ 2) ≤
        0 := by linarith
    have hle : (X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 ≤ (1 / 2) ^ 2 := by
      have : (X.ofLp 0 - 1 / 2) ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 - (1 / 2) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hterm1_le hlam0
      linarith
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hXP ↦ by subst hXP; exact hP_eq⟩⟩
    have hd_prod : (1 - lam) * ((X.ofLp 0 - P.ofLp 0) ^ 2 + (X.ofLp 1 - P.ofLp 1) ^ 2 +
        (X.ofLp 2 - P.ofLp 2) ^ 2) = 0 := by
      linear_combination hsum0 - lam * heq
    have hd0 : (X.ofLp 0 - P.ofLp 0) ^ 2 + (X.ofLp 1 - P.ofLp 1) ^ 2 +
        (X.ofLp 2 - P.ofLp 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hd_prod).resolve_left h1lam.ne'
    have h0 : X.ofLp 0 = P.ofLp 0 := by nlinarith
    have h1 : X.ofLp 1 = P.ofLp 1 := by nlinarith
    have h2 : X.ofLp 2 = P.ofLp 2 := by nlinarith
    ext i; fin_cases i <;> assumption
  refine ⟨?_, fun X ⟨hX_piv, hX_ne⟩ ↦ ?_⟩
  · ext X; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hX_piv, hX_sph⟩ ↦
        ((hball_le X hX_piv).2).mp ((mem_poincareSphere_iff X).mp hX_sph),
      fun hXP ↦ by subst hXP; exact ⟨hP_in, hP⟩⟩
  · rw [mem_poincareOpenBall_iff]
    obtain ⟨hle, heq_iff⟩ := hball_le X hX_piv
    exact lt_of_le_of_ne hle (fun heq ↦ hX_ne (heq_iff.mp heq))

/-- **Coplanarity and parallelism (`main.tex` line 279, Item 1).** For $P, Q \in \mathbb{R}^3$
and $\lambda \in \mathbb{R}$, with $A = (1 - \lambda) P + \lambda Q$ and
$B = (1 - \lambda) P + \lambda Q'$, the six points $P, P', Q, Q', A, B$ all lie in the affine
subspace spanned by $\{P, P', Q\}$, and $B - A = \lambda (Q' - Q)$. -/
theorem pivotalSphere_coplanar_and_parallel (P Q : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    let A := (1 - lam) • P + lam • Q
    let B := (1 - lam) • P + lam • poincareAntipode Q
    let plane := affineSpan ℝ ({P, poincareAntipode P, Q} : Set (EuclideanSpace ℝ (Fin 3)))
    P ∈ plane ∧ poincareAntipode P ∈ plane ∧ Q ∈ plane ∧ poincareAntipode Q ∈ plane ∧
      A ∈ plane ∧ B ∈ plane ∧ B - A = lam • (poincareAntipode Q - Q) := by
  dsimp only
  set plane := affineSpan ℝ ({P, poincareAntipode P, Q} : Set (EuclideanSpace ℝ (Fin 3)))
  have hP : P ∈ plane := subset_affineSpan ℝ _ (by simp)
  have hP' : poincareAntipode P ∈ plane := subset_affineSpan ℝ _ (by simp)
  have hQ : Q ∈ plane := subset_affineSpan ℝ _ (by simp)
  have hQ' : poincareAntipode Q ∈ plane := by
    have hQ'_eq :
        (1 : ℝ) • (poincareAntipode P -ᵥ Q) +ᵥ P = poincareAntipode Q := by
      ext i; fin_cases i
      · simp; ring
      · simp; ring
      · simp; ring
    exact hQ'_eq ▸ AffineSubspace.smul_vsub_vadd_mem plane (1 : ℝ) hP' hQ hP
  have hA : (1 - lam) • P + lam • Q ∈ plane :=
    AffineSubspace.smul_vsub_vadd_mem plane lam hQ hP hP |> fun h ↦ by
      convert h using 1; ext i; simp; ring
  have hB : (1 - lam) • P + lam • poincareAntipode Q ∈ plane :=
    AffineSubspace.smul_vsub_vadd_mem plane lam hQ' hP hP |> fun h ↦ by
      convert h using 1; ext i; simp; ring
  have hpar : ((1 - lam) • P + lam • poincareAntipode Q) - ((1 - lam) • P + lam • Q) =
      lam • (poincareAntipode Q - Q) := by
    ext i; simp; ring
  exact ⟨hP, hP', hQ, hQ', hA, hB, hpar⟩

/-- **Item (5) (`main.tex` line 312).** For $P \in \mathcal{B}_d$ and $0 < \lambda < 1$, there is
a unique bijection between points $R \in \mathcal{B}_d$ and diametrically opposite pairs $(C, D)$
on $P_\lambda$ given by $C = (1 - \lambda) P + \lambda R$ and
$D = (1 - \lambda) P + \lambda R'$. -/
theorem pivotalSphere_antipodal_bijection {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam0 : 0 < lam) :
    (∀ R ∈ poincareSphere,
      let C := (1 - lam) • P + lam • R
      let D := (1 - lam) • P + lam • poincareAntipode R
      C ∈ pivotalSphere P lam ∧ D ∈ pivotalSphere P lam ∧
        (1 / 2 : ℝ) • (C + D) = (1 - lam / 2) • P + (lam / 2) • poincareAntipode P) ∧
    (∀ C ∈ pivotalSphere P lam,
      ∃! R : EuclideanSpace ℝ (Fin 3), R ∈ poincareSphere ∧ C = (1 - lam) • P + lam • R) := by
  have hP_eq := (mem_poincareSphere_iff P).mp hP
  refine ⟨fun R hR ↦ ?_, fun C hC ↦ ?_⟩
  · dsimp only
    have hR_eq := (mem_poincareSphere_iff R).mp hR
    have hmid : (1 / 2 : ℝ) • (((1 - lam) • P + lam • R) +
        ((1 - lam) • P + lam • poincareAntipode R)) =
        (1 - lam / 2) • P + (lam / 2) • poincareAntipode P := by
      ext i; fin_cases i
      · simp; ring
      · simp; ring
      · simp; ring
    have hC_in : (1 - lam) • P + lam • R ∈ pivotalSphere P lam := by
      rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0, inner_euclid3]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
      linear_combination lam ^ 2 * (hR_eq - hP_eq)
    have hD_in : (1 - lam) • P + lam • poincareAntipode R ∈ pivotalSphere P lam := by
      rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0, inner_euclid3]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two]
      linear_combination lam ^ 2 * (hR_eq - hP_eq)
    exact ⟨hC_in, hD_in, hmid⟩
  · let R : EuclideanSpace ℝ (Fin 3) := P + lam⁻¹ • (C - P)
    have hC_eq : C = (1 - lam) • P + lam • R := by
      ext i; simp [R]; field_simp [hlam0.ne']; ring
    have hR_sph : R ∈ poincareSphere := by
      rw [mem_pivotalSphere_iff_inner_eq_zero hP hlam0, inner_euclid3] at hC
      rw [mem_poincareSphere_iff]
      simp only [R, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        poincareAntipode_zero, poincareAntipode_one, poincareAntipode_two] at hC ⊢
      have hident :
          lam ^ 2 * (((P.ofLp 0 + lam⁻¹ * (C.ofLp 0 - P.ofLp 0) - 1 / 2) ^ 2 +
            (P.ofLp 1 + lam⁻¹ * (C.ofLp 1 - P.ofLp 1)) ^ 2 +
            (P.ofLp 2 + lam⁻¹ * (C.ofLp 2 - P.ofLp 2)) ^ 2 - (1 / 2) ^ 2) -
            ((P.ofLp 0 - 1 / 2) ^ 2 + P.ofLp 1 ^ 2 + P.ofLp 2 ^ 2 - (1 / 2) ^ 2)) =
          (C.ofLp 0 - P.ofLp 0) * (C.ofLp 0 - ((1 - lam) * P.ofLp 0 + lam * (1 - P.ofLp 0))) +
            (C.ofLp 1 - P.ofLp 1) * (C.ofLp 1 - ((1 - lam) * P.ofLp 1 + lam * -P.ofLp 1)) +
            (C.ofLp 2 - P.ofLp 2) * (C.ofLp 2 - ((1 - lam) * P.ofLp 2 + lam * -P.ofLp 2)) := by
        field_simp [hlam0.ne']; ring
      have hmul0 : lam ^ 2 * (((P.ofLp 0 + lam⁻¹ * (C.ofLp 0 - P.ofLp 0) - 1 / 2) ^ 2 +
          (P.ofLp 1 + lam⁻¹ * (C.ofLp 1 - P.ofLp 1)) ^ 2 +
          (P.ofLp 2 + lam⁻¹ * (C.ofLp 2 - P.ofLp 2)) ^ 2 - (1 / 2) ^ 2) -
          ((P.ofLp 0 - 1 / 2) ^ 2 + P.ofLp 1 ^ 2 + P.ofLp 2 ^ 2 - (1 / 2) ^ 2)) = 0 :=
        hident.trans hC
      have hdiff0 := (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hlam0.ne')
      linear_combination hdiff0 + hP_eq
    refine ⟨R, ⟨hR_sph, hC_eq⟩, fun R' ⟨_, hC_eq'⟩ ↦ ?_⟩
    have hsub : lam • (R' - R) = 0 := by
      have h1 : (1 - lam) • P + lam • R' = (1 - lam) • P + lam • R := hC_eq'.symm.trans hC_eq
      have h2 := add_left_cancel h1
      rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hlam0.ne')

/-- Bundled bijection between $\mathcal{B}_d$ and $P_\lambda$ via
$R \mapsto (1 - \lambda) P + \lambda R$ (`main.tex` line 312, Item 5). -/
noncomputable def poincareSphereEquivPivotalSphere {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam0 : 0 < lam) :
    {R : EuclideanSpace ℝ (Fin 3) // R ∈ poincareSphere} ≃
      {C : EuclideanSpace ℝ (Fin 3) // C ∈ pivotalSphere P lam} where
  toFun R := ⟨(1 - lam) • P + lam • R.1, ((pivotalSphere_antipodal_bijection hP hlam0).1 R.1 R.2).1⟩
  invFun C := ⟨P + lam⁻¹ • (C.1 - P), by
    obtain ⟨R, ⟨hR_sph, hC_eq⟩, _⟩ := (pivotalSphere_antipodal_bijection hP hlam0).2 C.1 C.2
    have hR_eq : R = P + lam⁻¹ • (C.1 - P) := by
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hC_eq) i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hlam0.ne']
      linear_combination -hi
    rwa [← hR_eq]⟩
  left_inv R := by
    ext i; simp; field_simp [hlam0.ne']; ring
  right_inv C := by
    ext i; simp; field_simp [hlam0.ne']; ring

@[simp] theorem poincareSphereEquivPivotalSphere_apply {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam0 : 0 < lam)
    (R : {R : EuclideanSpace ℝ (Fin 3) // R ∈ poincareSphere}) :
    (poincareSphereEquivPivotalSphere hP hlam0 R : EuclideanSpace ℝ (Fin 3)) =
      (1 - lam) • P + lam • R.1 := by rfl

@[simp] theorem poincareSphereEquivPivotalSphere_symm_apply {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ poincareSphere) {lam : ℝ} (hlam0 : 0 < lam)
    (C : {C : EuclideanSpace ℝ (Fin 3) // C ∈ pivotalSphere P lam}) :
    ((poincareSphereEquivPivotalSphere hP hlam0).symm C : EuclideanSpace ℝ (Fin 3)) =
      P + lam⁻¹ • (C.1 - P) := by rfl

/-- **Item (6) (`main.tex` line 313).** Given a rank-one projection $P \in \mathcal{P}_2$ and
$0 < \lambda < 1$, $R \mapsto ((1 - \lambda) P + \lambda R, (1 - \lambda) P + \lambda (I_2 - R))$
gives a bijection between rank-one projections $R \in \mathcal{P}_2 \setminus \{P, I_2 - P\}$ and
pairs $(C, D)$ of strict, absolutely compatible matrices in $\mathcal{S}$ lying diametrically
opposite on $P_\lambda$ with $C = (1 - \lambda) P + \lambda R$ and
$D = (1 - \lambda) P + \lambda (I_2 - R)$. -/
theorem matrixTwo_pivotalSphere_bijection
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hP : IsRankOneProjectionTwo P) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    (∀ R : Hn ℂ 2 →L[ℂ] Hn ℂ 2,
      IsRankOneProjectionTwo R → R ≠ P → R ≠ 1 - P →
        let C := (1 - lam) • P + lam • R
        let D := (1 - lam) • P + lam • (1 - R)
        IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) C ∧
        IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) D ∧
        IsAbsolutelyCompatible C D ∧
        IsMixedBlochState C ∧ IsMixedBlochState D ∧
        blochCoords C ∈ pivotalSphere (blochCoords P) lam ∧
        blochCoords D ∈ pivotalSphere (blochCoords P) lam ∧
        (1 / 2 : ℝ) • (blochCoords C + blochCoords D) =
          (1 - lam / 2) • blochCoords P + (lam / 2) • poincareAntipode (blochCoords P)) ∧
    (∀ C D : Hn ℂ 2 →L[ℂ] Hn ℂ 2,
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) C →
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) D →
      IsAbsolutelyCompatible C D →
      blochCoords C ∈ pivotalSphere (blochCoords P) lam →
      (1 / 2 : ℝ) • (blochCoords C + blochCoords D) =
        (1 - lam / 2) • blochCoords P + (lam / 2) • poincareAntipode (blochCoords P) →
      ∃! R : Hn ℂ 2 →L[ℂ] Hn ℂ 2,
        IsRankOneProjectionTwo R ∧ R ≠ P ∧ R ≠ 1 - P ∧
          C = (1 - lam) • P + lam • R ∧ D = (1 - lam) • P + lam • (1 - R)) := by
  obtain ⟨hP_sa, hP_tr, hP_sph⟩ := (isRankOneProjectionTwo_iff_blochCoords P).mp hP
  have h1lam0 : 0 ≤ 1 - lam := (sub_pos.mpr hlam1).le
  refine ⟨fun R hR hRP hRP' ↦ ?_, fun C D hC_st hD_st hCD hC_piv hCD_mid ↦ ?_⟩
  · dsimp only
    set C := (1 - lam) • P + lam • R
    set D := (1 - lam) • P + lam • (1 - R)
    obtain ⟨hC_st, hD_st, hCD⟩ :=
      isStrict_and_isAbsolutelyCompatible_matrixTwo_iff.mpr
        ⟨P, R, lam, hP, hR, hRP.symm, fun h ↦ hRP' (by rw [h, sub_sub_cancel]), hlam0, hlam1,
          rfl, rfl⟩
    obtain ⟨hC_mix, hD_mix⟩ :=
      IsMixedBlochState.of_isStrict_and_isAbsolutelyCompatible hC_st hD_st hCD
    obtain ⟨_, _, hR_sph⟩ := (isRankOneProjectionTwo_iff_blochCoords R).mp hR
    obtain ⟨hC_piv, hD_piv, hCD_mid⟩ :=
      (pivotalSphere_antipodal_bijection hP_sph hlam0).1 (blochCoords R) hR_sph
    rw [blochCoords_affine_comb, blochCoords_affine_comb, blochCoords_one_sub]
    exact ⟨hC_st, hD_st, hCD, hC_mix, hD_mix, hC_piv, hD_piv, hCD_mid⟩
  · obtain ⟨hC_mix, hD_mix⟩ :=
      IsMixedBlochState.of_isStrict_and_isAbsolutelyCompatible hC_st hD_st hCD
    obtain ⟨hC_sa, hC_tr, hC_ball, _⟩ := (isMixedBlochState_iff_blochCoords C).mp hC_mix
    obtain ⟨hD_sa, hD_tr, hD_ball, _⟩ := (isMixedBlochState_iff_blochCoords D).mp hD_mix
    obtain ⟨r, ⟨hr_sph, hC_coords⟩, hr_uniq⟩ :=
      (pivotalSphere_antipodal_bijection hP_sph hlam0).2 (blochCoords C) hC_piv
    let R := blochMatrix r
    have hR_rk : IsRankOneProjectionTwo R := (isRankOneProjectionTwo_blochMatrix_iff r).mpr hr_sph
    obtain ⟨hR_sa, hR_tr, _⟩ := (isRankOneProjectionTwo_iff_blochCoords R).mp hR_rk
    have hC_eq : C = (1 - lam) • P + lam • R := by
      have hcoords : blochCoords C = blochCoords ((1 - lam) • P + lam • R) := by
        rw [blochCoords_affine_comb, blochCoords_blochMatrix, hC_coords]
      have hcomb_sa : IsSelfAdjoint ((1 - lam) • P + lam • R) := by
        simp [IsSelfAdjoint, hP_sa.star_eq, hR_sa.star_eq]
      have hcomb_tr : Matrix.trace (opTwoEquivMatrixTwo ((1 - lam) • P + lam • R)) = 1 := by
        rw [ofReal_smul_op (1 - lam), ofReal_smul_op lam, map_add, map_smul, map_smul,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP_tr, hR_tr]
        simp
      rw [← blochMatrix_blochCoords hC_sa hC_tr,
        ← blochMatrix_blochCoords hcomb_sa hcomb_tr, hcoords]
    have hD_coords : blochCoords D = (1 - lam) • blochCoords P + lam • poincareAntipode r := by
      ext i
      have hmi := congrFun (congrArg WithLp.ofLp hCD_mid) i
      have hci := congrFun (congrArg WithLp.ofLp hC_coords) i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          poincareAntipode_zero] at hmi hci ⊢
        linear_combination 2 * hmi - hci
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          poincareAntipode_one] at hmi hci ⊢
        linear_combination 2 * hmi - hci
      · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          poincareAntipode_two] at hmi hci ⊢
        linear_combination 2 * hmi - hci
    have hD_eq : D = (1 - lam) • P + lam • (1 - R) := by
      have hcoords : blochCoords D = blochCoords ((1 - lam) • P + lam • (1 - R)) := by
        rw [blochCoords_affine_comb, blochCoords_one_sub, blochCoords_blochMatrix, hD_coords]
      have hR'_sa : IsSelfAdjoint (1 - R) := (IsSelfAdjoint.one _).sub hR_sa
      have hR'_tr : Matrix.trace (opTwoEquivMatrixTwo (1 - R)) = 1 := by
        rw [map_sub, map_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hR_tr]
        norm_num
      have hcomb_sa : IsSelfAdjoint ((1 - lam) • P + lam • (1 - R)) := by
        simp [IsSelfAdjoint, hP_sa.star_eq, hR'_sa.star_eq]
      have hcomb_tr :
          Matrix.trace (opTwoEquivMatrixTwo ((1 - lam) • P + lam • (1 - R))) = 1 := by
        rw [ofReal_smul_op (1 - lam), ofReal_smul_op lam, map_add, map_smul, map_smul,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP_tr, hR'_tr]
        simp
      rw [← blochMatrix_blochCoords hD_sa hD_tr,
        ← blochMatrix_blochCoords hcomb_sa hcomb_tr, hcoords]
    have hRP : R ≠ P := fun heq ↦ by
      have hCP : C = P := by rw [hC_eq, heq, ← add_smul, sub_add_cancel, one_smul]
      rw [hCP] at hC_ball
      exact ne_of_lt ((mem_poincareOpenBall_iff _).mp hC_ball)
        ((mem_poincareSphere_iff _).mp hP_sph)
    have hRP' : R ≠ 1 - P := fun heq ↦ by
      have hDP : D = P := by
        rw [hD_eq, heq, sub_sub_cancel, ← add_smul, sub_add_cancel, one_smul]
      rw [hDP] at hD_ball
      exact ne_of_lt ((mem_poincareOpenBall_iff _).mp hD_ball)
        ((mem_poincareSphere_iff _).mp hP_sph)
    refine ⟨R, ⟨hR_rk, hRP, hRP', hC_eq, hD_eq⟩, fun R' ⟨hR'_rk, _, _, hC_eq', _⟩ ↦ ?_⟩
    obtain ⟨hR'_sa, hR'_tr, hR'_sph⟩ := (isRankOneProjectionTwo_iff_blochCoords R').mp hR'_rk
    have hr'_eq : blochCoords R' = r := hr_uniq (blochCoords R') ⟨hR'_sph, by
      rw [hC_eq', blochCoords_affine_comb]⟩
    rw [← blochMatrix_blochCoords hR'_sa hR'_tr, hr'_eq]

/-- Bundled bijection between rank-one projections $R \in \mathcal{P}_2 \setminus \{P, I_2 - P\}$
and diametrically opposite strict absolutely compatible pairs $(C, D)$ on $P_\lambda$
(`main.tex` line 313, Item 6). -/
noncomputable def rankOneProjectionEquivPivotalCompatiblePair
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hP : IsRankOneProjectionTwo P) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    {R : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsRankOneProjectionTwo R ∧ R ≠ P ∧ R ≠ 1 - P} ≃
      {CD : (Hn ℂ 2 →L[ℂ] Hn ℂ 2) × (Hn ℂ 2 →L[ℂ] Hn ℂ 2) //
        IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) CD.1 ∧
        IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) CD.2 ∧
        IsAbsolutelyCompatible CD.1 CD.2 ∧
        blochCoords CD.1 ∈ pivotalSphere (blochCoords P) lam ∧
        blochCoords CD.2 ∈ pivotalSphere (blochCoords P) lam ∧
        (1 / 2 : ℝ) • (blochCoords CD.1 + blochCoords CD.2) =
          (1 - lam / 2) • blochCoords P + (lam / 2) • poincareAntipode (blochCoords P)} where
  toFun R :=
    ⟨((1 - lam) • P + lam • R.1, (1 - lam) • P + lam • (1 - R.1)),
      ⟨(matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).1 R.1 R.2.1 R.2.2.1 R.2.2.2 |>.1,
       (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).1 R.1 R.2.1 R.2.2.1 R.2.2.2 |>.2.1,
       (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).1 R.1 R.2.1 R.2.2.1 R.2.2.2 |>.2.2.1,
       ((pivotalSphere_antipodal_bijection
         ((isRankOneProjectionTwo_iff_blochCoords P).mp hP).2.2 hlam0).1
         (blochCoords R.1)
         ((isRankOneProjectionTwo_iff_blochCoords R.1).mp R.2.1).2.2).1 |> fun h ↦ by
           rw [blochCoords_affine_comb]; exact h,
       ((pivotalSphere_antipodal_bijection
         ((isRankOneProjectionTwo_iff_blochCoords P).mp hP).2.2 hlam0).1
         (blochCoords R.1)
         ((isRankOneProjectionTwo_iff_blochCoords R.1).mp R.2.1).2.2).2.1 |> fun h ↦ by
           rw [blochCoords_affine_comb, blochCoords_one_sub]; exact h,
       ((pivotalSphere_antipodal_bijection
         ((isRankOneProjectionTwo_iff_blochCoords P).mp hP).2.2 hlam0).1
         (blochCoords R.1)
         ((isRankOneProjectionTwo_iff_blochCoords R.1).mp R.2.1).2.2).2.2 |> fun h ↦ by
           rw [blochCoords_affine_comb, blochCoords_affine_comb, blochCoords_one_sub]
           exact h⟩⟩
  invFun CD :=
    let hex := (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).2 CD.1.1 CD.1.2
      CD.2.1 CD.2.2.1 CD.2.2.2.1 CD.2.2.2.2.1 CD.2.2.2.2.2.2
    let hspec := Classical.choose_spec hex
    ⟨Classical.choose hex, ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1⟩⟩
  left_inv R := by
    dsimp only
    let CD : (Hn ℂ 2 →L[ℂ] Hn ℂ 2) × (Hn ℂ 2 →L[ℂ] Hn ℂ 2) :=
      ((1 - lam) • P + lam • R.1, (1 - lam) • P + lam • (1 - R.1))
    have h := (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).1 R.1 R.2.1 R.2.2.1 R.2.2.2
    have hC_piv : blochCoords CD.1 ∈ pivotalSphere (blochCoords P) lam := by
      rw [blochCoords_affine_comb]
      exact ((pivotalSphere_antipodal_bijection
        ((isRankOneProjectionTwo_iff_blochCoords P).mp hP).2.2 hlam0).1
        (blochCoords R.1)
        ((isRankOneProjectionTwo_iff_blochCoords R.1).mp R.2.1).2.2).1
    have hCD_mid : (1 / 2 : ℝ) • (blochCoords CD.1 + blochCoords CD.2) =
        (1 - lam / 2) • blochCoords P + (lam / 2) • poincareAntipode (blochCoords P) := by
      rw [blochCoords_affine_comb, blochCoords_affine_comb, blochCoords_one_sub]
      exact ((pivotalSphere_antipodal_bijection
        ((isRankOneProjectionTwo_iff_blochCoords P).mp hP).2.2 hlam0).1
        (blochCoords R.1)
        ((isRankOneProjectionTwo_iff_blochCoords R.1).mp R.2.1).2.2).2.2
    let hex := (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).2 CD.1 CD.2
      h.1 h.2.1 h.2.2.1 hC_piv hCD_mid
    exact Subtype.ext ((Classical.choose_spec hex).2 R.1
      ⟨R.2.1, R.2.2.1, R.2.2.2, rfl, rfl⟩).symm
  right_inv CD := by
    dsimp only
    let hex := (matrixTwo_pivotalSphere_bijection hP hlam0 hlam1).2 CD.1.1 CD.1.2
      CD.2.1 CD.2.2.1 CD.2.2.2.1 CD.2.2.2.2.1 CD.2.2.2.2.2.2
    have hspec := (Classical.choose_spec hex).1
    exact Subtype.ext (Prod.ext hspec.2.2.2.1.symm hspec.2.2.2.2.symm)

@[simp] theorem rankOneProjectionEquivPivotalCompatiblePair_apply
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hP : IsRankOneProjectionTwo P) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (R : {R : Hn ℂ 2 →L[ℂ] Hn ℂ 2 // IsRankOneProjectionTwo R ∧ R ≠ P ∧ R ≠ 1 - P}) :
    (rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1 R :
      (Hn ℂ 2 →L[ℂ] Hn ℂ 2) × (Hn ℂ 2 →L[ℂ] Hn ℂ 2)) =
      ((1 - lam) • P + lam • R.1, (1 - lam) • P + lam • (1 - R.1)) := by rfl

@[simp] theorem rankOneProjectionEquivPivotalCompatiblePair_symm_apply
    {P : Hn ℂ 2 →L[ℂ] Hn ℂ 2} (hP : IsRankOneProjectionTwo P) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (CD : {CD : (Hn ℂ 2 →L[ℂ] Hn ℂ 2) × (Hn ℂ 2 →L[ℂ] Hn ℂ 2) //
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) CD.1 ∧
      IsStrict (⊤ : VonNeumannAlgebra (Hn ℂ 2)) CD.2 ∧
      IsAbsolutelyCompatible CD.1 CD.2 ∧
      blochCoords CD.1 ∈ pivotalSphere (blochCoords P) lam ∧
      blochCoords CD.2 ∈ pivotalSphere (blochCoords P) lam ∧
      (1 / 2 : ℝ) • (blochCoords CD.1 + blochCoords CD.2) =
        (1 - lam / 2) • blochCoords P + (lam / 2) • poincareAntipode (blochCoords P)}) :
    ((rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1).symm CD :
      Hn ℂ 2 →L[ℂ] Hn ℂ 2) =
      blochMatrix (blochCoords P + lam⁻¹ • (blochCoords CD.1.1 - blochCoords P)) := by
  set R := ((rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1).symm CD).1
  have hR_rk : IsRankOneProjectionTwo R :=
    ((rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1).symm CD).2.1
  have hCD_eq : rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1
      ((rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1).symm CD) = CD :=
    (rankOneProjectionEquivPivotalCompatiblePair hP hlam0 hlam1).apply_symm_apply CD
  have hC_eq : CD.1.1 = (1 - lam) • P + lam • R :=
    (congrArg (fun x ↦ x.1.1) hCD_eq).symm
  obtain ⟨hR_sa, hR_tr, _⟩ := (isRankOneProjectionTwo_iff_blochCoords R).mp hR_rk
  have hcoords : blochCoords R = blochCoords P + lam⁻¹ • (blochCoords CD.1.1 - blochCoords P) := by
    rw [hC_eq, blochCoords_affine_comb]
    ext i; simp; field_simp [hlam0.ne']; ring
  rw [← hcoords, blochMatrix_blochCoords hR_sa hR_tr]

end PivotalPoincareSpheres

end Papers.arxiv_2110_13108
