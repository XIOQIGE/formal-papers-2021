module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2110_12366.Defs

/-!
# Lohe Sphere Models, Discrete Lohe Matrix Models, and Threshold Functions

Defines the continuous and discrete Lohe sphere models, Discrete Lohe Matrix Models A, B, and C,
and the threshold functions `\Lambda(\beta)` and `M(\beta)` from Sections 2.2, 3, 4.2, and 6 of
`arXiv:2110.12366v3`, proved under standard Lean axioms.

## Main declarations

- Continuous and discrete Lohe sphere models: `sphereMean`, `sphereOrderParam`,
  `sphereTangentProj`, `spherePotential`, `IsContinuousLoheSphereSol`, `sphereDiam`,
  `sphereMinInner`, `sphereMinMeanInner`, `discreteSpherePred`, `discreteSphereStep`,
  `discreteSphereFlow`, `homogDiscreteSpherePred`, `homogDiscreteSphereStep`,
  `homogDiscreteSphereFlow`.
- Discrete Lohe matrix models A, B, C, and homogeneous DLM: `dlmAStep`, `dlmAFlow`, `dlmBStep`,
  `dlmBFlow`, `dlmCStep`, `dlmCFlow`, `homogDlmStep`, `homogDlmFlow`, together with coincidence
  under zero Hamiltonians, unitarity preservation, and right-translation equivariance.
- Analytic threshold functions: `lambdaFn`, `mFn`.

## Source correspondence

Corresponds to Sections 2.2, 3, 4.2, and 6 of `main.tex`
(`arXiv:2110.12366v3`):
- Continuous Lohe sphere model `(B-5)`, `(B-6)`, order parameter `\rho`, potential `\mathcal{V}_s`.
- Discrete Lohe sphere models `(C-3)`, `(C-6)` and functionals `(C-6-1-1)`.
- Discrete Lohe matrix models A `(D-2-2)`, B `(D-2-5)`, C `(D-2-6)`, homogeneous `(D-3)`.
- Threshold functions `\Lambda(\beta)` (Section 6.1.1) and `M(\beta)` (Section 6.1.2).

## Formalization notes

None in the definitions (see `Papers/arxiv_2110_12366/README.md` under `## Formalization Notes`
for theorem-level notes).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix ComplexOrder

/-! ### Continuous and Discrete Lohe Sphere Models (Sections 2.2 and 3) -/

section SphereModelDefs

variable {N d : ℕ}

/-- Ensemble mean `\mathbf{x}_c := \frac{1}{N} \sum_{j=1}^N \mathbf{x}_j` in `\mathbb{R}^d`. -/
noncomputable def sphereMean (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ j : Fin N, x j

theorem sphereMean_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereMean x = ((N : ℝ)⁻¹) • ∑ j : Fin N, x j := by rfl

/-- Order parameter `\rho := ‖\mathbf{x}_c‖` for a Lohe sphere configuration. -/
noncomputable def sphereOrderParam (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖sphereMean x‖

theorem sphereOrderParam_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereOrderParam x = ‖sphereMean x‖ := by rfl

@[simp]
theorem sphereOrderParam_nonneg (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ sphereOrderParam x := norm_nonneg _

/-- Orthogonal projection
`\mathbb{P}_{\mathbf{x}}^\perp \mathbf{y} =`
`\mathbf{y} - \langle \mathbf{x}, \mathbf{y} \rangle \mathbf{x}`
onto the hyperplane perpendicular to a unit vector `\mathbf{x}`. -/
noncomputable def sphereTangentProj (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  y - inner ℝ x y • x

theorem sphereTangentProj_def (x y : EuclideanSpace ℝ (Fin d)) :
    sphereTangentProj x y = y - inner ℝ x y • x := by rfl

/-- Potential `\mathcal{V}_s(\mathcal{X}) := -\frac{\kappa}{2} N \rho^2` for `(B-6)`. -/
noncomputable def spherePotential (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(κ / 2) * (N : ℝ) * sphereOrderParam x ^ 2

theorem spherePotential_def (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    spherePotential κ x = -(κ / 2) * (N : ℝ) * sphereOrderParam x ^ 2 := by rfl

/-- Continuous Lohe sphere model `(B-5)` on `[0, \infty)`:
`\dot{\mathbf{x}}_i = \Omega_i \mathbf{x}_i + \kappa \mathbb{P}_{\mathbf{x}_i}^\perp \mathbf{x}_c`
for `t > 0` with continuity on `[0, \infty)`. -/
def IsContinuousLoheSphereSol (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      HasDerivAt (x i)
        (Matrix.toEuclideanLin (Ω i) (x i t) +
          κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) t

theorem isContinuousLoheSphereSol_def (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsContinuousLoheSphereSol Ω κ x =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          HasDerivAt (x i)
            (Matrix.toEuclideanLin (Ω i) (x i t) +
              κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) t) := by rfl

@[simp]
theorem isContinuousLoheSphereSol_iff {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsContinuousLoheSphereSol Ω κ x ↔
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          HasDerivAt (x i)
            (Matrix.toEuclideanLin (Ω i) (x i t) +
              κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t))) t := by rfl

/-- Sphere ensemble diameter `\max_{i,j} ‖\mathbf{x}_i - \mathbf{x}_j‖`. -/
noncomputable def sphereDiam (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    (Finset.univ : Finset (Fin N × Fin N)).sup' h (fun p ↦ ‖x p.1 - x p.2‖)
  else 0

theorem sphereDiam_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereDiam x =
      if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
        (Finset.univ : Finset (Fin N × Fin N)).sup' h (fun p ↦ ‖x p.1 - x p.2‖)
      else 0 := by rfl

@[simp]
theorem sphereDiam_nonneg (x : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ sphereDiam x := by
  rw [sphereDiam_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (norm_nonneg _).trans (Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖x q.1 - x q.2‖) hp)
  · exact le_rfl

theorem norm_sub_le_sphereDiam (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    ‖x i - x j‖ ≤ sphereDiam x := by
  rw [sphereDiam_def]
  split_ifs with h
  · exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j), Finset.mem_univ _⟩)

theorem sphereDiam_le_iff [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    sphereDiam x ≤ c ↔ ∀ i j, ‖x i - x j‖ ≤ c := by
  rw [sphereDiam_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

/-- Minimum pairwise inner product
`\mathcal{B}(\mathcal{X}) := \min_{i,j} \langle \mathbf{x}_i, \mathbf{x}_j \rangle`. -/
noncomputable def sphereMinInner (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    (Finset.univ : Finset (Fin N × Fin N)).inf' h (fun p ↦ inner ℝ (x p.1) (x p.2))
  else 0

theorem sphereMinInner_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereMinInner x =
      if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
        (Finset.univ : Finset (Fin N × Fin N)).inf' h (fun p ↦ inner ℝ (x p.1) (x p.2))
      else 0 := by rfl

theorem sphereMinInner_le (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    sphereMinInner x ≤ inner ℝ (x i) (x j) := by
  rw [sphereMinInner_def]
  split_ifs with h
  · exact Finset.inf'_le (fun p : Fin N × Fin N ↦ inner ℝ (x p.1) (x p.2))
      (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j), Finset.mem_univ _⟩)

theorem lt_sphereMinInner_iff [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c < sphereMinInner x ↔ ∀ i j, c < inner ℝ (x i) (x j) := by
  rw [sphereMinInner_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

theorem le_sphereMinInner_iff [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c ≤ sphereMinInner x ↔ ∀ i j, c ≤ inner ℝ (x i) (x j) := by
  rw [sphereMinInner_def]
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

/-- Minimum inner product with the mean vector
`\min_i \langle \mathbf{x}_i, \mathbf{x}_c \rangle`. -/
noncomputable def sphereMinMeanInner (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    (Finset.univ : Finset (Fin N)).inf' h (fun i ↦ inner ℝ (x i) (sphereMean x))
  else 0

theorem sphereMinMeanInner_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sphereMinMeanInner x =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        (Finset.univ : Finset (Fin N)).inf' h (fun i ↦ inner ℝ (x i) (sphereMean x))
      else 0 := by rfl

theorem sphereMinMeanInner_le (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sphereMinMeanInner x ≤ inner ℝ (x i) (sphereMean x) := by
  rw [sphereMinMeanInner_def]
  split_ifs with h
  · exact Finset.inf'_le (fun k : Fin N ↦ inner ℝ (x k) (sphereMean x)) (Finset.mem_univ i)
  · exact False.elim (h ⟨i, Finset.mem_univ _⟩)

theorem lt_sphereMinMeanInner_iff [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c < sphereMinMeanInner x ↔ ∀ i, c < inner ℝ (x i) (sphereMean x) := by
  rw [sphereMinMeanInner_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    exact ⟨fun H i ↦ H i (Finset.mem_univ _), fun H i _ ↦ H i⟩
  · exact False.elim (h ⟨0, Finset.mem_univ _⟩)

theorem le_sphereMinMeanInner_iff [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c ≤ sphereMinMeanInner x ↔ ∀ i, c ≤ inner ℝ (x i) (sphereMean x) := by
  rw [sphereMinMeanInner_def]
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    exact ⟨fun H i ↦ H i (Finset.mem_univ _), fun H i _ ↦ H i⟩
  · exact False.elim (h ⟨0, Finset.mem_univ _⟩)

/-- Intermediate Euler step `\tilde{\mathbf{x}}_i(n+1)` of the discrete Lohe sphere model
`(C-3)`. -/
noncomputable def discreteSpherePred (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  x i + h • Matrix.toEuclideanLin (Ω i) (x i) +
    (κ * h) • sphereTangentProj (x i) (sphereMean x)

theorem discreteSpherePred_def (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteSpherePred Ω κ h x i =
      x i + h • Matrix.toEuclideanLin (Ω i) (x i) +
        (κ * h) • sphereTangentProj (x i) (sphereMean x) := by rfl

/-- One-step Euler-projection update of the discrete Lohe sphere model `(C-3)`. -/
noncomputable def discreteSphereStep (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (‖discreteSpherePred Ω κ h x i‖⁻¹) • discreteSpherePred Ω κ h x i

theorem discreteSphereStep_def (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteSphereStep Ω κ h x i =
      (‖discreteSpherePred Ω κ h x i‖⁻¹) • discreteSpherePred Ω κ h x i := by rfl

/-- Discrete trajectory of the Lohe sphere model `(C-3)`. -/
noncomputable def discreteSphereFlow (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => discreteSphereStep Ω κ h (discreteSphereFlow Ω κ h x₀ n)

@[simp]
theorem discreteSphereFlow_zero (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discreteSphereFlow Ω κ h x₀ 0 = x₀ := by rfl

@[simp]
theorem discreteSphereFlow_succ (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (κ h : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    discreteSphereFlow Ω κ h x₀ (n + 1) =
      discreteSphereStep Ω κ h (discreteSphereFlow Ω κ h x₀ n) := by rfl

/-- Intermediate Euler step `\tilde{\mathbf{x}}_i(n+1)` of the homogeneous discrete Lohe sphere
model `(C-6)` with `\beta = \kappa h`. -/
noncomputable def homogDiscreteSpherePred (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  x i + β • sphereTangentProj (x i) (sphereMean x)

theorem homogDiscreteSpherePred_def (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    homogDiscreteSpherePred β x i = x i + β • sphereTangentProj (x i) (sphereMean x) := by rfl

/-- One-step Euler-projection update of the homogeneous discrete Lohe sphere model `(C-6)`. -/
noncomputable def homogDiscreteSphereStep (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (‖homogDiscreteSpherePred β x i‖⁻¹) • homogDiscreteSpherePred β x i

theorem homogDiscreteSphereStep_def (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    homogDiscreteSphereStep β x i =
      (‖homogDiscreteSpherePred β x i‖⁻¹) • homogDiscreteSpherePred β x i := by rfl

/-- Discrete trajectory of the homogeneous Lohe sphere model `(C-6)`. -/
noncomputable def homogDiscreteSphereFlow (β : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => homogDiscreteSphereStep β (homogDiscreteSphereFlow β x₀ n)

@[simp]
theorem homogDiscreteSphereFlow_zero (β : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    homogDiscreteSphereFlow β x₀ 0 = x₀ := by rfl

@[simp]
theorem homogDiscreteSphereFlow_succ (β : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    homogDiscreteSphereFlow β x₀ (n + 1) =
      homogDiscreteSphereStep β (homogDiscreteSphereFlow β x₀ n) := by rfl

/-- When all skew-symmetric matrices vanish, `(C-3)` reduces to `(C-6)` with `\beta = \kappa h`. -/
theorem discreteSphereFlow_zero_eq_homog (κ h : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    discreteSphereFlow (fun _ ↦ 0) κ h x₀ n = homogDiscreteSphereFlow (κ * h) x₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [discreteSphereFlow_succ, homogDiscreteSphereFlow_succ, ih]
    funext i
    simp [discreteSphereStep_def, homogDiscreteSphereStep_def, discreteSpherePred_def,
      homogDiscreteSpherePred_def]

end SphereModelDefs

/-! ### Discrete Lohe Matrix Models A, B, C (Section 4.2) -/

section DiscreteLoheMatrixDefs

variable {N d : ℕ}

/-- One-step update of Discrete Lohe Matrix Model A `(D-2-2)` (Lie group integrator):
`U_i(n+1) = \exp(-i h H_i + \kappa h \Delta_i(U(n))) U_i(n)`. -/
noncomputable def dlmAStep (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i + ((κ * h : ℝ) : ℂ) • skewCoupling U i) * U i

theorem dlmAStep_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    dlmAStep H κ h U i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i + ((κ * h : ℝ) : ℂ) • skewCoupling U i) *
        U i := by rfl

/-- Trajectory of Discrete Lohe Matrix Model A `(D-2-2)`. -/
noncomputable def dlmAFlow (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ
  | 0 => U₀
  | n + 1 => dlmAStep H κ h (dlmAFlow H κ h U₀ n)

@[simp]
theorem dlmAFlow_zero (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : dlmAFlow H κ h U₀ 0 = U₀ := by rfl

@[simp]
theorem dlmAFlow_succ (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmAFlow H κ h U₀ (n + 1) = dlmAStep H κ h (dlmAFlow H κ h U₀ n) := by rfl

/-- One-step update of Discrete Lohe Matrix Model B `(D-2-5)` (Lie–Trotter splitting):
`U_i(n+1) = \exp(-i h H_i) \exp(\kappa h \Delta_i(U(n))) U_i(n)`. -/
noncomputable def dlmBStep (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
    NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) * U i

theorem dlmBStep_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    dlmBStep H κ h U i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) * U i := by rfl

/-- Trajectory of Discrete Lohe Matrix Model B `(D-2-5)`. -/
noncomputable def dlmBFlow (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ
  | 0 => U₀
  | n + 1 => dlmBStep H κ h (dlmBFlow H κ h U₀ n)

@[simp]
theorem dlmBFlow_zero (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : dlmBFlow H κ h U₀ 0 = U₀ := by rfl

@[simp]
theorem dlmBFlow_succ (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmBFlow H κ h U₀ (n + 1) = dlmBStep H κ h (dlmBFlow H κ h U₀ n) := by rfl

/-- One-step update of Discrete Lohe Matrix Model C `(D-2-6)` (Strang splitting):
`U_i(n+1) = \exp(-i h H_i / 2) \exp(\kappa h \Delta_i(U(n))) \exp(-i h H_i / 2) U_i(n)`. -/
noncomputable def dlmCStep (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) *
    NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) *
    NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i

theorem dlmCStep_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    dlmCStep H κ h U i =
      NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) *
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling U i) *
        NormedSpace.exp (-(Complex.I * ((h / 2 : ℝ) : ℂ)) • H i) * U i := by rfl

/-- Trajectory of Discrete Lohe Matrix Model C `(D-2-6)`. -/
noncomputable def dlmCFlow (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ
  | 0 => U₀
  | n + 1 => dlmCStep H κ h (dlmCFlow H κ h U₀ n)

@[simp]
theorem dlmCFlow_zero (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : dlmCFlow H κ h U₀ 0 = U₀ := by rfl

@[simp]
theorem dlmCFlow_succ (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmCFlow H κ h U₀ (n + 1) = dlmCStep H κ h (dlmCFlow H κ h U₀ n) := by rfl

/-- One-step update of the homogeneous Discrete Lohe Matrix model `(D-3)` with
`\beta = \kappa h`. -/
noncomputable def homogDlmStep (β : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp ((β : ℂ) • skewCoupling U i) * U i

theorem homogDlmStep_def (β : ℝ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    homogDlmStep β U i = NormedSpace.exp ((β : ℂ) • skewCoupling U i) * U i := by rfl

/-- Trajectory of the homogeneous Discrete Lohe Matrix model `(D-3)`. -/
noncomputable def homogDlmFlow (β : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ
  | 0 => U₀
  | n + 1 => homogDlmStep β (homogDlmFlow β U₀ n)

@[simp]
theorem homogDlmFlow_zero (β : ℝ) (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    homogDlmFlow β U₀ 0 = U₀ := by rfl

@[simp]
theorem homogDlmFlow_succ (β : ℝ) (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    homogDlmFlow β U₀ (n + 1) = homogDlmStep β (homogDlmFlow β U₀ n) := by rfl

/-- Coincidence of Model A with `homogDlmFlow (κ * h)` when `H_i = 0`. -/
theorem dlmAFlow_zero_eq_homog (κ h : ℝ) (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmAFlow (fun _ ↦ 0) κ h U₀ n = homogDlmFlow (κ * h) U₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dlmAFlow_succ, homogDlmFlow_succ, ih]
    funext i; simp [dlmAStep_def, homogDlmStep_def]

/-- Coincidence of Model B with `homogDlmFlow (κ * h)` when `H_i = 0`. -/
theorem dlmBFlow_zero_eq_homog (κ h : ℝ) (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmBFlow (fun _ ↦ 0) κ h U₀ n = homogDlmFlow (κ * h) U₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dlmBFlow_succ, homogDlmFlow_succ, ih]
    funext i; simp [dlmBStep_def, homogDlmStep_def]

/-- Coincidence of Model C with `homogDlmFlow (κ * h)` when `H_i = 0`. -/
theorem dlmCFlow_zero_eq_homog (κ h : ℝ) (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    dlmCFlow (fun _ ↦ 0) κ h U₀ n = homogDlmFlow (κ * h) U₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dlmCFlow_succ, homogDlmFlow_succ, ih]
    funext i; simp [dlmCStep_def, homogDlmStep_def]

/-- `homogDlmStep` preserves membership in `\mathbf{U}(d)`. -/
theorem homogDlmStep_mem_unitaryGroup {β : ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    homogDlmStep β U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [homogDlmStep_def]
  refine Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian ?_) (hU i)
  rw [Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
    Complex.conj_ofReal, smul_neg]

/-- `homogDlmFlow` preserves membership in `\mathbf{U}(d)` for all time steps. -/
theorem homogDlmFlow_mem_unitaryGroup {β : ℝ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    homogDlmFlow β U₀ n i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction n generalizing i with
  | zero => exact hU₀ i
  | succ _ ih => exact homogDlmStep_mem_unitaryGroup ih i

/-- `dlmAStep` preserves membership in `\mathbf{U}(d)` for Hermitian `H_i`. -/
theorem dlmAStep_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    dlmAStep H κ h U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [dlmAStep_def]
  refine Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian ?_) (hU i)
  rw [Matrix.conjTranspose_add, conjTranspose_neg_I_smul_of_isHermitian (hH i) h,
    Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
    Complex.conj_ofReal, smul_neg, neg_add]

/-- `dlmAFlow` preserves membership in `\mathbf{U}(d)` for all time steps. -/
theorem dlmAFlow_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    dlmAFlow H κ h U₀ n i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction n generalizing i with
  | zero => exact hU₀ i
  | succ _ ih => exact dlmAStep_mem_unitaryGroup hH ih i

/-- `dlmBStep` preserves membership in `\mathbf{U}(d)` for Hermitian `H_i`. -/
theorem dlmBStep_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    dlmBStep H κ h U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [dlmBStep_def]
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _
    (exp_neg_I_smul_mem_unitaryGroup (hH i) h) (exp_mem_unitaryGroup_of_skewHermitian ?_)) (hU i)
  rw [Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
    Complex.conj_ofReal, smul_neg]

/-- `dlmBFlow` preserves membership in `\mathbf{U}(d)` for all time steps. -/
theorem dlmBFlow_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    dlmBFlow H κ h U₀ n i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction n generalizing i with
  | zero => exact hU₀ i
  | succ _ ih => exact dlmBStep_mem_unitaryGroup hH ih i

/-- `dlmCStep` preserves membership in `\mathbf{U}(d)` for Hermitian `H_i`. -/
theorem dlmCStep_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    dlmCStep H κ h U i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [dlmCStep_def]
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (exp_neg_I_smul_mem_unitaryGroup (hH i) (h / 2))
    (exp_mem_unitaryGroup_of_skewHermitian ?_))
    (exp_neg_I_smul_mem_unitaryGroup (hH i) (h / 2))) (hU i)
  rw [Matrix.conjTranspose_smul, conjTranspose_skewCoupling, Complex.star_def,
    Complex.conj_ofReal, smul_neg]

/-- `dlmCFlow` preserves membership in `\mathbf{U}(d)` for all time steps. -/
theorem dlmCFlow_mem_unitaryGroup {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {κ h : ℝ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    dlmCFlow H κ h U₀ n i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  induction n generalizing i with
  | zero => exact hU₀ i
  | succ _ ih => exact dlmCStep_mem_unitaryGroup hH ih i

/-- Right-translation equivariance of `dlmBFlow` by a unitary matrix `L`. -/
theorem dlmBFlow_mul_unitary (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    dlmBFlow H κ h (fun k ↦ U₀ k * L) n i = dlmBFlow H κ h U₀ n i * L := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [dlmBFlow_succ, dlmBStep_def]
    have hfun : dlmBFlow H κ h (fun m ↦ U₀ m * L) k = fun m ↦ dlmBFlow H κ h U₀ k m * L :=
      funext ih
    rw [hfun, skewCoupling_mul_unitary _ hL]
    simp only [Matrix.mul_assoc]

/-- Right-translation equivariance of `dlmCFlow` by a unitary matrix `L`. -/
theorem dlmCFlow_mul_unitary (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) (i : Fin N) :
    dlmCFlow H κ h (fun k ↦ U₀ k * L) n i = dlmCFlow H κ h U₀ n i * L := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [dlmCFlow_succ, dlmCStep_def]
    have hfun : dlmCFlow H κ h (fun m ↦ U₀ m * L) k = fun m ↦ dlmCFlow H κ h U₀ k m * L :=
      funext ih
    rw [hfun, skewCoupling_mul_unitary _ hL]
    simp only [Matrix.mul_assoc]

/-- Time-shift invariance of `dlmBFlow`. -/
theorem dlmBFlow_add (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    dlmBFlow H κ h U₀ (m + n) = dlmBFlow H κ h (dlmBFlow H κ h U₀ m) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, dlmBFlow_succ, dlmBFlow_succ, ih]

/-- Time-shift invariance of `dlmCFlow`. -/
theorem dlmCFlow_add (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ h : ℝ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    dlmCFlow H κ h U₀ (m + n) = dlmCFlow H κ h (dlmCFlow H κ h U₀ m) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, dlmCFlow_succ, dlmCFlow_succ, ih]

end DiscreteLoheMatrixDefs

/-! ### Analytic Threshold Functions `\Lambda(\beta)` and `M(\beta)` -/

section ThresholdFunctions

/-- The function `\Lambda(\beta) = 4 - e^{2\beta} - \frac{e^{2\beta}-1}{2\beta}` for `\beta \ne 0`
and `\Lambda(0) = 2` (Section 6.1.1). -/
noncomputable def lambdaFn (β : ℝ) : ℝ :=
  if β = 0 then 2 else 4 - Real.exp (2 * β) - (Real.exp (2 * β) - 1) / (2 * β)

theorem lambdaFn_def (β : ℝ) :
    lambdaFn β =
      if β = 0 then 2 else 4 - Real.exp (2 * β) - (Real.exp (2 * β) - 1) / (2 * β) := by rfl

@[simp]
theorem lambdaFn_zero : lambdaFn 0 = 2 := by
  rw [lambdaFn_def]; simp

theorem lambdaFn_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    lambdaFn β = 4 - Real.exp (2 * β) - (Real.exp (2 * β) - 1) / (2 * β) := by
  rw [lambdaFn_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)]

/-- The function `M(\beta) = \frac{1}{6}(6 - 2e^{2\beta} - \frac{e^{4\beta}-1}{2\beta})` for
`\beta \ne 0` and its continuous limit `M(0) = 1/3` (Section 6.1.2). -/
noncomputable def mFn (β : ℝ) : ℝ :=
  if β = 0 then 1 / 3
  else (1 / 6) * (6 - 2 * Real.exp (2 * β) - (Real.exp (4 * β) - 1) / (2 * β))

theorem mFn_def (β : ℝ) :
    mFn β =
      if β = 0 then 1 / 3
      else (1 / 6) * (6 - 2 * Real.exp (2 * β) - (Real.exp (4 * β) - 1) / (2 * β)) := by rfl

@[simp]
theorem mFn_zero : mFn 0 = 1 / 3 := by
  rw [mFn_def]; simp

theorem mFn_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    mFn β = (1 / 6) * (6 - 2 * Real.exp (2 * β) - (Real.exp (4 * β) - 1) / (2 * β)) := by
  rw [mFn_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)]

end ThresholdFunctions

end Papers.arxiv_2110_12366
