module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusef Maleki, "Stereographic Geometry of
   Coherence and Which-path Information", arXiv:2106.06884 (v1),
   https://arxiv.org/abs/2106.06884, DOI: https://doi.org/10.1364/OL.44.005513. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06884.Observables
public import PaperLib.AlgebraicTopology.Sphere.DivisionHopf
public import PaperLib.Analysis.Fourier.QuaternionFourier
public import PaperLib.Topology.QuaternionicProjectiveSpace.TwistorFibration.Basic

/-!
# Quaternionic Stereographic Projection and the $S^4$ Geometry of Complementarity

Formalizes quaternification $\mathcal{F} : \mathbb{C}^2 \otimes \mathbb{C}^2 \simeq_{\mathbb{R}}
\mathbb{H}^2$ via `TauCeti.complexEvenToQuaternionPiLp` and `Quaternion.quatJ`, stereographic maps
$S^7 \to \tilde{\mathbb{H}} \simeq_t S^4$, the Hopf bridge, Pauli/spin-flip coordinates on $S^4$,
and $V^2 + D^2 + C^2 = 1$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_06884

open QuantumInformation
open TauCeti.QuaternionicProjectiveSpace (homeomorphOnePoint homeomorphOnePoint_mk_of_eq_zero
  homeomorphOnePoint_mk_of_ne_zero homeomorphOnePoint_symm_infty homeomorphOnePoint_symm_coe
  hopfHomeomorphSphere4 hopfHomeomorphSphere4_mk hopfHomeomorphSphere4_affineParam_one_zero_coe
  hopfHomeomorphSphere4_affineParam_zero_coe)
open scoped Quaternion InnerProductSpace Kronecker Matrix OnePoint

/-! ### Section 1: Quaternification of Two-Qubit States -/

/-- Conjugation commutation `Quaternion.quatJ * z = star z * Quaternion.quatJ` for `z : ℂ`. -/
theorem quatJ_mul_ofComplex (z : ℂ) :
    Quaternion.quatJ * Quaternion.ofComplex z =
      Quaternion.ofComplex (star z) * Quaternion.quatJ := by
  ext <;> simp [Quaternion.coe_ofComplex]
/-- Component formula for `Quaternion.ofComplex z * Quaternion.quatJ`. -/
theorem ofComplex_mul_quatJ (z : ℂ) :
    Quaternion.ofComplex z * Quaternion.quatJ = ⟨0, 0, z.re, z.im⟩ := by
  ext <;> simp [Quaternion.coe_ofComplex]
private lemma norm_sq_ofComplex_add_mul_quatJ (z w : ℂ) :
    ‖Quaternion.ofComplex z + Quaternion.ofComplex w * Quaternion.quatJ‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.coe_ofComplex, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_quatJ, Quaternion.imI_quatJ,
    Quaternion.imJ_quatJ, Quaternion.imK_quatJ]; ring
private noncomputable def twoQubitConjFin4 :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 4) where
  toFun ψ := !₂[ψ.ofLp (0, 0), star (ψ.ofLp (0, 1)), ψ.ofLp (1, 0), star (ψ.ofLp (1, 1))]
  invFun z := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    ![![z.ofLp 0, star (z.ofLp 1)], ![z.ofLp 2, star (z.ofLp 3)]] p.1 p.2
  map_add' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp
  left_inv ψ := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  right_inv z := PiLp.ext fun i ↦ by fin_cases i <;> simp
  norm_map' ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_assoc]
/-- The $\mathbb{R}$-linear isometric quaternification equivalence
$\mathcal{F} : \mathbb{C}^2 \otimes \mathbb{C}^2 \simeq_{\mathbb{R}} \mathbb{H}^2$. -/
noncomputable def quaternify :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℍ) :=
  twoQubitConjFin4.trans (TauCeti.complexEvenToQuaternionPiLp 1)
/-- Bridge from `quaternify` to `TauCeti.complexEvenToQuaternionPiLp 1`. -/
theorem quaternify_eq_complexEvenToQuaternionPiLp (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ = TauCeti.complexEvenToQuaternionPiLp 1
      !₂[ψ.ofLp (0, 0), star (ψ.ofLp (0, 1)), ψ.ofLp (1, 0), star (ψ.ofLp (1, 1))] := by rfl
private lemma quaternify_coord (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (k : Fin 2) :
    quaternify ψ k = Quaternion.ofComplex (ψ.ofLp (k, 0)) +
      Quaternion.ofComplex (ψ.ofLp (k, 1)) * Quaternion.quatJ := by
  rw [quaternify_eq_complexEvenToQuaternionPiLp, TauCeti.complexEvenToQuaternionPiLp_apply]
  fin_cases k <;> ext <;> simp [Quaternion.coe_ofComplex]
/-- Zeroth quaternion coordinate $q_1 = \alpha_0 + \alpha_1 \mathbf{j}$ of `quaternify ψ`. -/
@[simp] theorem quaternify_apply_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ 0 = Quaternion.ofComplex (ψ.ofLp (0, 0)) +
      Quaternion.ofComplex (ψ.ofLp (0, 1)) * Quaternion.quatJ := quaternify_coord ψ 0
/-- First quaternion coordinate $q_2 = \alpha_2 + \alpha_3 \mathbf{j}$ of `quaternify ψ`. -/
@[simp] theorem quaternify_apply_one (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ 1 = Quaternion.ofComplex (ψ.ofLp (1, 0)) +
      Quaternion.ofComplex (ψ.ofLp (1, 1)) * Quaternion.quatJ := quaternify_coord ψ 1
/-- Definitional coordinate formula for `quaternify`. -/
theorem quaternify_def (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ = !₂[Quaternion.ofComplex (ψ.ofLp (0, 0)) +
      Quaternion.ofComplex (ψ.ofLp (0, 1)) * Quaternion.quatJ,
      Quaternion.ofComplex (ψ.ofLp (1, 0)) +
      Quaternion.ofComplex (ψ.ofLp (1, 1)) * Quaternion.quatJ] := by
  apply PiLp.ext; intro i; fin_cases i <;> exact quaternify_coord ψ _
/-- First quaternionic spinor basis vector $|0\rangle_q = (1, 0) \in \mathbb{H}^2$. -/
def quatBasis0 : PiLp 2 (fun _ : Fin 2 ↦ ℍ) := !₂[1, 0]
/-- Second quaternionic spinor basis vector $|1\rangle_q = (0, 1) \in \mathbb{H}^2$. -/
def quatBasis1 : PiLp 2 (fun _ : Fin 2 ↦ ℍ) := !₂[0, 1]
/-- Definitional expansion of `quatBasis0`. -/
theorem quatBasis0_def : quatBasis0 = (!₂[1, 0] : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) := by rfl
/-- Definitional expansion of `quatBasis1`. -/
theorem quatBasis1_def : quatBasis1 = (!₂[0, 1] : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) := by rfl
/-- `quatBasis0` has unit norm in $\mathbb{H}^2$. -/
@[simp] theorem norm_quatBasis0 : ‖quatBasis0‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, quatBasis0_def]; simp
/-- `quatBasis1` has unit norm in $\mathbb{H}^2$. -/
@[simp] theorem norm_quatBasis1 : ‖quatBasis1‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, quatBasis1_def]; simp
/-- Spinor-basis expansion `quaternify ψ = q₁ • |0⟩_q + q₂ • |1⟩_q` (`main.tex:229`, Eq. (7)). -/
theorem quaternify_eq_basis_expansion (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ = quaternify ψ 0 • quatBasis0 + quaternify ψ 1 • quatBasis1 := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [quatBasis0_def, quatBasis1_def, smul_eq_mul]
/-- Coordinate evaluation of `quaternify.symm`. -/
@[simp] theorem quaternify_symm_apply (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) (p : Fin 2 × Fin 2) :
    (quaternify.symm v).ofLp p =
      ![![(v 0).re + (v 0).imI * Complex.I, (v 0).imJ + (v 0).imK * Complex.I],
        ![(v 1).re + (v 1).imI * Complex.I, (v 1).imJ + (v 1).imK * Complex.I]] p.1 p.2 := by
  have h : quaternify.symm v = WithLp.toLp 2 fun q : Fin 2 × Fin 2 ↦
      ![![(v 0).re + (v 0).imI * Complex.I, (v 0).imJ + (v 0).imK * Complex.I],
        ![(v 1).re + (v 1).imI * Complex.I, (v 1).imJ + (v 1).imK * Complex.I]] q.1 q.2 := by
    apply quaternify.injective; rw [quaternify.apply_symm_apply]
    apply PiLp.ext; intro i; fin_cases i <;>
      ext <;> simp [quaternify_apply_zero, quaternify_apply_one, Quaternion.coe_ofComplex]
  rw [h]
/-- Real part of `quaternify ψ 0`. -/
theorem quaternify_zero_re (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 0).re = (ψ.ofLp (0, 0)).re := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{i}$-component of `quaternify ψ 0`. -/
theorem quaternify_zero_imI (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 0).imI = (ψ.ofLp (0, 0)).im := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{j}$-component of `quaternify ψ 0`. -/
theorem quaternify_zero_imJ (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 0).imJ = (ψ.ofLp (0, 1)).re := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{k}$-component of `quaternify ψ 0`. -/
theorem quaternify_zero_imK (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 0).imK = (ψ.ofLp (0, 1)).im := by simp [Quaternion.coe_ofComplex]
/-- Real part of `quaternify ψ 1`. -/
theorem quaternify_one_re (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 1).re = (ψ.ofLp (1, 0)).re := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{i}$-component of `quaternify ψ 1`. -/
theorem quaternify_one_imI (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 1).imI = (ψ.ofLp (1, 0)).im := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{j}$-component of `quaternify ψ 1`. -/
theorem quaternify_one_imJ (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 1).imJ = (ψ.ofLp (1, 1)).re := by simp [Quaternion.coe_ofComplex]
/-- $\mathbf{k}$-component of `quaternify ψ 1`. -/
theorem quaternify_one_imK (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (quaternify ψ 1).imK = (ψ.ofLp (1, 1)).im := by simp [Quaternion.coe_ofComplex]
/-- Squared quaternion norm $\lvert q_1 \rvert^2$ equals `q1NormSq ψ`. -/
theorem norm_sq_quaternify_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ‖quaternify ψ 0‖ ^ 2 = q1NormSq ψ := by
  rw [quaternify_apply_zero, norm_sq_ofComplex_add_mul_quatJ, q1NormSq_apply]
/-- Squared quaternion norm $\lvert q_2 \rvert^2$ equals `q2NormSq ψ`. -/
theorem norm_sq_quaternify_one (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ‖quaternify ψ 1‖ ^ 2 = q2NormSq ψ := by
  rw [quaternify_apply_one, norm_sq_ofComplex_add_mul_quatJ, q2NormSq_apply]
/-- Quaternionic product identity $q_1 \overline{q_2} = \pi_1(\psi) + \pi_2(\psi)\mathbf{j}$. -/
theorem quaternify_zero_mul_star_one (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    quaternify ψ 0 * star (quaternify ψ 1) =
      Quaternion.ofComplex (pi1 ψ) + Quaternion.ofComplex (pi2 ψ) * Quaternion.quatJ := by
  ext <;> simp [pi1_apply, pi2_apply, Quaternion.coe_ofComplex] <;> ring
/-- Homeomorphism $S^7 \subseteq \mathbb{C}^4 \simeq_t S(\mathbb{H}^2)$ induced by `quaternify`. -/
noncomputable def quaternifySphere :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) 1 :=
  quaternify.unitSphereIsometryEquiv.toHomeomorph
/-- Definitional expansion of `quaternifySphere`. -/
theorem quaternifySphere_def :
    quaternifySphere = quaternify.unitSphereIsometryEquiv.toHomeomorph := by rfl
/-- Underlying vector evaluation of `quaternifySphere`. -/
@[simp] theorem quaternifySphere_apply
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (quaternifySphere ψ : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) = quaternify ψ.1 :=
  quaternify.coe_unitSphereIsometryEquiv_apply ψ
/-- Underlying vector evaluation of `quaternifySphere.symm`. -/
@[simp] theorem quaternifySphere_symm_apply
    (v : Metric.sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) 1) :
    (quaternifySphere.symm v : EuclideanSpace ℂ (Fin 2 × Fin 2)) = quaternify.symm v.1 :=
  quaternify.injective <| by
    rw [← quaternifySphere_apply, Homeomorph.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
/-- Isometry $\mathbb{R}^8 \simeq_{\mathbb{R}} \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def euclideanFin8EquivTwoQubit :
    EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.trans quaternify.symm
/-- Definitional expansion of `euclideanFin8EquivTwoQubit`. -/
theorem euclideanFin8EquivTwoQubit_def :
    euclideanFin8EquivTwoQubit =
      PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.trans quaternify.symm := by rfl
/-- Coordinate evaluation of `euclideanFin8EquivTwoQubit`. -/
@[simp] theorem euclideanFin8EquivTwoQubit_apply (x : EuclideanSpace ℝ (Fin 8))
    (p : Fin 2 × Fin 2) :
    (euclideanFin8EquivTwoQubit x).ofLp p =
      ![![(x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I],
        ![(x 4 : ℂ) + (x 5 : ℂ) * Complex.I, (x 6 : ℂ) + (x 7 : ℂ) * Complex.I]] p.1 p.2 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [euclideanFin8EquivTwoQubit_def,
      PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2_apply_zero,
      PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2_apply_one]
/-- Homeomorphism between $S^7 \subseteq \mathbb{R}^8$ and the two-qubit unit sphere. -/
noncomputable def sphere7EquivTwoQubit :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 :=
  euclideanFin8EquivTwoQubit.unitSphereIsometryEquiv.toHomeomorph
/-- Definitional expansion of `sphere7EquivTwoQubit`. -/
theorem sphere7EquivTwoQubit_def :
    sphere7EquivTwoQubit = euclideanFin8EquivTwoQubit.unitSphereIsometryEquiv.toHomeomorph := by rfl
/-- Underlying vector evaluation of `sphere7EquivTwoQubit`. -/
@[simp] theorem sphere7EquivTwoQubit_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :
    (sphere7EquivTwoQubit x : EuclideanSpace ℂ (Fin 2 × Fin 2)) =
      euclideanFin8EquivTwoQubit x.1 :=
  euclideanFin8EquivTwoQubit.coe_unitSphereIsometryEquiv_apply x
/-- Compatibility of `quaternifySphere` and `sphere7EquivTwoQubit` with
`TauCeti.euclideanFin8EquivQuatFin2`. -/
theorem quaternifySphere_sphere7EquivTwoQubit
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :
    quaternifySphere (sphere7EquivTwoQubit x) =
      PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x := by
  apply Subtype.ext
  simp [euclideanFin8EquivTwoQubit_def,
    PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.coe_unitSphereIsometryEquiv_apply]

/-! ### Section 2: Quaternionic Stereographic Projection -/

/-- Quaternionic stereographic projection $\mathcal{P} : \mathbb{C}^2 \otimes \mathbb{C}^2 \to
\tilde{\mathbb{H}}$ sending $(q_1, q_2)$ to $q_1 q_2^{-1}$ ($q_2 \neq 0$) and $\infty$. -/
noncomputable def stereoProj (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : OnePoint ℍ :=
  @ite (OnePoint ℍ) (quaternify ψ 1 = 0) (Classical.propDecidable _) ∞
    ((quaternify ψ 0 * (quaternify ψ 1)⁻¹ : ℍ) : OnePoint ℍ)
/-- Definitional formula for `stereoProj`. -/
theorem stereoProj_def : stereoProj = fun ψ ↦
    @ite (OnePoint ℍ) (quaternify ψ 1 = 0) (Classical.propDecidable _) ∞
      ((quaternify ψ 0 * (quaternify ψ 1)⁻¹ : ℍ) : OnePoint ℍ) := by rfl
/-- Evaluation of `stereoProj`. -/
@[simp] theorem stereoProj_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoProj ψ = @ite (OnePoint ℍ) (quaternify ψ 1 = 0) (Classical.propDecidable _) ∞
      ((quaternify ψ 0 * (quaternify ψ 1)⁻¹ : ℍ) : OnePoint ℍ) := by rfl
/-- When $q_2 = 0$, `stereoProj ψ` evaluates to $\infty$. -/
theorem stereoProj_of_eq_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hq2 : quaternify ψ 1 = 0) :
    stereoProj ψ = ∞ := by
  classical rw [stereoProj_apply, ite_eq_left_iff]; exact fun h ↦ absurd hq2 h
/-- When $q_2 \neq 0$, `stereoProj ψ` evaluates to $q_1 q_2^{-1}$. -/
theorem stereoProj_of_ne_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hq2 : quaternify ψ 1 ≠ 0) :
    stereoProj ψ = ((quaternify ψ 0 * (quaternify ψ 1)⁻¹ : ℍ) : OnePoint ℍ) := by
  classical rw [stereoProj_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hq2
/-- Explicit formula $\mathcal{P}(\psi) = |q_2|^{-2}(\pi_1(\psi) + \pi_2(\psi)\mathbf{j})$ for
$q_2 \neq 0$. -/
theorem stereoProj_eq_pi1_pi2 {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hq2 : quaternify ψ 1 ≠ 0) :
    stereoProj ψ = (((q2NormSq ψ)⁻¹ • (Quaternion.ofComplex (pi1 ψ) +
      Quaternion.ofComplex (pi2 ψ) * Quaternion.quatJ) : ℍ) : OnePoint ℍ) := by
  rw [stereoProj_of_ne_zero hq2]; congr 1
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq, norm_sq_quaternify_one,
    mul_smul_comm, quaternify_zero_mul_star_one]

/-- Involutive $\mathbb{R}$-linear isometric swap $(q_0, q_1) \mapsto (q_1, q_0)$ on
$\mathbb{H}^2$. -/
noncomputable def swapQuatPair :
    PiLp 2 (fun _ : Fin 2 ↦ ℍ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℍ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℍ (Equiv.swap (0 : Fin 2) 1)
/-- Zeroth coordinate of `swapQuatPair v`. -/
@[simp] theorem swapQuatPair_apply_zero (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) :
    swapQuatPair v 0 = v.ofLp 1 := by change v.ofLp ((Equiv.swap (0 : Fin 2) 1).symm 0) = _; simp
/-- First coordinate of `swapQuatPair v`. -/
@[simp] theorem swapQuatPair_apply_one (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) :
    swapQuatPair v 1 = v.ofLp 0 := by change v.ofLp ((Equiv.swap (0 : Fin 2) 1).symm 1) = _; simp
/-- Definitional expansion of `swapQuatPair`. -/
theorem swapQuatPair_def (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) :
    swapQuatPair v = !₂[v.ofLp 1, v.ofLp 0] := by
  apply PiLp.ext; intro i; fin_cases i
  · exact swapQuatPair_apply_zero v
  · exact swapQuatPair_apply_one v
/-- `swapQuatPair` is self-inverse. -/
@[simp] theorem swapQuatPair_symm : swapQuatPair.symm = swapQuatPair := by
  rw [swapQuatPair, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]
/-- Restriction of `stereoProj` to $S^7 \subseteq \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def stereoProjSphere (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    OnePoint ℍ := stereoProj ψ.1
/-- Definitional expansion of `stereoProjSphere`. -/
theorem stereoProjSphere_def :
    stereoProjSphere = fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ↦
      stereoProj ψ.1 := by rfl
/-- Evaluation of `stereoProjSphere`. -/
@[simp] theorem stereoProjSphere_apply
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    stereoProjSphere ψ = stereoProj ψ.1 := by rfl
private lemma swapQuat_quaternify_zero
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ)).1 0 =
      quaternify ψ.1 1 := by simp [swapQuatPair_apply_zero]
private lemma swapQuat_quaternify_one
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ)).1 1 =
      quaternify ψ.1 0 := by simp [swapQuatPair_apply_one]
/-- Identification of `stereoProj` on $S^7$ with $\mathbb{HP}^1 \simeq_t \tilde{\mathbb{H}}$. -/
theorem stereoProj_eq_homeomorphOnePoint
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    stereoProj ψ.1 = homeomorphOnePoint (TauCeti.QuaternionicProjectiveSpace.mk 1
      (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ))) := by
  by_cases hq2 : quaternify ψ.1 1 = 0
  · rw [stereoProj_of_eq_zero hq2,
      homeomorphOnePoint_mk_of_eq_zero ((swapQuat_quaternify_zero ψ).trans hq2)]
  · rw [stereoProj_of_ne_zero hq2,
      homeomorphOnePoint_mk_of_ne_zero (by rw [swapQuat_quaternify_zero]; exact hq2),
      swapQuat_quaternify_zero, swapQuat_quaternify_one]
/-- Continuity of $\mathcal{P} : S^7 \to \tilde{\mathbb{H}}$. -/
theorem continuous_stereoProjSphere : Continuous stereoProjSphere := by
  rw [show stereoProjSphere = fun ψ ↦ homeomorphOnePoint (TauCeti.QuaternionicProjectiveSpace.mk 1
      (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ))) from
    funext stereoProj_eq_homeomorphOnePoint]
  exact homeomorphOnePoint.continuous.comp ((TauCeti.QuaternionicProjectiveSpace.continuous_mk
    (n := 1)).comp (swapQuatPair.unitSphereIsometryEquiv.continuous.comp
      quaternify.unitSphereIsometryEquiv.continuous))

/-! ### Section 3: Inverse Stereographic Projection and the Quaternionic Hopf Map -/

/-- $\mathbb{R}$-linear isometric reflection of $\mathbb{R}^5$ negating coordinate `0`. -/
noncomputable def sphere5Reflect0 :
    EuclideanSpace ℝ (Fin 5) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun x := !₂[-x.ofLp 0, x.ofLp 1, x.ofLp 2, x.ofLp 3, x.ofLp 4]
  invFun x := !₂[-x.ofLp 0, x.ofLp 1, x.ofLp 2, x.ofLp 3, x.ofLp 4]
  map_add' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp
  left_inv _ := PiLp.ext fun i ↦ by fin_cases i <;> simp
  right_inv _ := PiLp.ext fun i ↦ by fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five, Fin.sum_univ_five]
    simp [Real.norm_eq_abs, sq_abs]
/-- Definitional coordinate formula for `sphere5Reflect0`. -/
theorem sphere5Reflect0_def (x : EuclideanSpace ℝ (Fin 5)) :
    sphere5Reflect0 x = !₂[-x.ofLp 0, x.ofLp 1, x.ofLp 2, x.ofLp 3, x.ofLp 4] := by rfl
/-- Coordinatewise evaluation of `sphere5Reflect0`. -/
@[simp] theorem sphere5Reflect0_apply (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    sphere5Reflect0 x i = if i = 0 then -x.ofLp 0 else x.ofLp i := by
  fin_cases i <;> simp [sphere5Reflect0_def]
/-- `sphere5Reflect0` is self-inverse. -/
@[simp] theorem sphere5Reflect0_symm : sphere5Reflect0.symm = sphere5Reflect0 := by rfl
/-- Involutive homeomorphism of $S^4 \subseteq \mathbb{R}^5$ negating coordinate `0`. -/
noncomputable def sphere4Reflect0 :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  sphere5Reflect0.unitSphereIsometryEquiv.toHomeomorph
/-- Definitional expansion of `sphere4Reflect0`. -/
theorem sphere4Reflect0_def :
    sphere4Reflect0 = sphere5Reflect0.unitSphereIsometryEquiv.toHomeomorph := by rfl
/-- Underlying vector evaluation of `sphere4Reflect0`. -/
@[simp] theorem sphere4Reflect0_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    (sphere4Reflect0 x : EuclideanSpace ℝ (Fin 5)) = sphere5Reflect0 x.1 :=
  sphere5Reflect0.coe_unitSphereIsometryEquiv_apply x
/-- Underlying vector evaluation of `sphere4Reflect0.symm`. -/
@[simp] theorem sphere4Reflect0_symm_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    (sphere4Reflect0.symm x : EuclideanSpace ℝ (Fin 5)) = sphere5Reflect0 x.1 := by
  apply sphere5Reflect0.injective; rw [← sphere4Reflect0_apply, Homeomorph.apply_symm_apply]
  conv_rhs => rhs; rw [← sphere5Reflect0_symm]
  exact (LinearIsometryEquiv.apply_symm_apply sphere5Reflect0 x.1).symm
/-- Explicit inverse stereographic homeomorphism $\mathcal{Q} : \tilde{\mathbb{H}} \simeq_t S^4$. -/
noncomputable def invStereoHomeomorph :
    OnePoint ℍ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  (homeomorphOnePoint.symm.trans hopfHomeomorphSphere4).trans sphere4Reflect0
/-- Definitional expansion of `invStereoHomeomorph`. -/
theorem invStereoHomeomorph_def : invStereoHomeomorph =
    (homeomorphOnePoint.symm.trans hopfHomeomorphSphere4).trans sphere4Reflect0 := by rfl
/-- Evaluation of `invStereoHomeomorph`. -/
@[simp] theorem invStereoHomeomorph_apply (Q : OnePoint ℍ) : invStereoHomeomorph Q =
    sphere4Reflect0 (hopfHomeomorphSphere4 (homeomorphOnePoint.symm Q)) := by rfl
/-- Inverse stereographic projection $\mathcal{Q} : \tilde{\mathbb{H}} \to S^4$. -/
noncomputable def invStereoProj (Q : OnePoint ℍ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := invStereoHomeomorph Q
/-- Definitional expansion of `invStereoProj`. -/
theorem invStereoProj_def : invStereoProj = fun Q ↦ invStereoHomeomorph Q := by rfl
/-- Evaluation of `invStereoProj`. -/
@[simp] theorem invStereoProj_apply (Q : OnePoint ℍ) : invStereoProj Q = invStereoHomeomorph Q :=
  by rfl
/-- At infinity, `invStereoProj ∞` is the north pole `(1, 0, 0, 0, 0) ∈ S^4`. -/
theorem coe_invStereoProj_infty :
    (invStereoProj ∞ : EuclideanSpace ℝ (Fin 5)) = !₂[1, 0, 0, 0, 0] := by
  rw [invStereoProj_apply, invStereoHomeomorph_apply, homeomorphOnePoint_symm_infty]
  ext i; fin_cases i <;> simp [hopfHomeomorphSphere4_affineParam_one_zero_coe]
/-- On finite `q : ℍ`, `invStereoProj (q : OnePoint ℍ)` matches the stereographic formula. -/
theorem coe_invStereoProj_coe (q : ℍ) :
    (invStereoProj (q : OnePoint ℍ) : EuclideanSpace ℝ (Fin 5)) =
      (1 + ‖q‖ ^ 2)⁻¹ • !₂[‖q‖ ^ 2 - 1, 2 * q.re, 2 * q.imI, 2 * q.imJ, 2 * q.imK] := by
  rw [invStereoProj_apply, invStereoHomeomorph_apply, homeomorphOnePoint_symm_coe]
  ext i; fin_cases i <;> simp [hopfHomeomorphSphere4_affineParam_zero_coe, div_eq_mul_inv] <;> ring
/-- Identification of $\mathcal{Q} \circ \mathcal{P}$ with `TauCeti.quaternionicHopfMap`. -/
theorem invStereoProj_comp_stereoProj_eq_hopf
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    invStereoProj (stereoProj ψ.1) =
      sphere4Reflect0 (TauCeti.quaternionicHopfMap
        (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ))) := by
  rw [invStereoProj_apply, invStereoHomeomorph_apply, stereoProj_eq_homeomorphOnePoint ψ,
    Homeomorph.symm_apply_apply, hopfHomeomorphSphere4_mk]
/-- $\mathbb{R}$-linear isometric swap of the two 4-coordinate blocks in $\mathbb{R}^8$. -/
noncomputable def swapFin8 : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
  PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.trans
    (swapQuatPair.trans PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.symm)
/-- Definitional expansion of `swapFin8`. -/
theorem swapFin8_def : swapFin8 =
    PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.trans
      (swapQuatPair.trans PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.symm) := by
  rfl
/-- Evaluation of `swapFin8` via `TauCeti.euclideanFin8EquivQuatFin2`. -/
@[simp] theorem swapFin8_apply (x : EuclideanSpace ℝ (Fin 8)) :
    swapFin8 x = PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.symm
      (swapQuatPair (PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2 x)) := by rfl
/-- Identification of $\mathcal{Q} \circ \mathcal{P}$ with
`TauCeti.euclideanQuaternionicHopfMap`. -/
theorem invStereoProj_comp_stereoProj_eq_euclideanHopf
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :
    invStereoProj (stereoProj (euclideanFin8EquivTwoQubit x.1)) =
      sphere4Reflect0
        (PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap
          (swapFin8.unitSphereIsometryEquiv x)) := by
  let ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := sphere7EquivTwoQubit x
  have h2 :
      PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv
        (swapFin8.unitSphereIsometryEquiv x) =
      swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ) :=
    Subtype.ext <| by simp [euclideanFin8EquivTwoQubit_def, ψ]
  rw [← sphere7EquivTwoQubit_apply x, invStereoProj_comp_stereoProj_eq_hopf ψ,
    PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap_apply, h2]
/-- At the north pole $x_0 = 1$, `invStereoHomeomorph.symm x = ∞`. -/
theorem invStereoHomeomorph_symm_of_eq_one
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1} (hx : x.1 0 = 1) :
    invStereoHomeomorph.symm x = ∞ := by
  have hx0 : (sphere4Reflect0.symm x).1 0 = -1 := by simp [hx]
  rw [invStereoHomeomorph_def, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm,
    TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4_symm_of_eq_neg_one hx0,
    TauCeti.QuaternionicProjectiveSpace.homeomorphOnePoint_affineParam_one_zero]
/-- Away from $x_0 = 1$, `invStereoHomeomorph.symm` equals
`(1 - x₀)⁻¹ • (x₁ + x₂ i + x₃ j + x₄ k)`. -/
theorem invStereoHomeomorph_symm_of_ne_one
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1} (hx : x.1 0 ≠ 1) :
    invStereoHomeomorph.symm x =
      (((1 - x.1 0)⁻¹ • (⟨x.1 1, x.1 2, x.1 3, x.1 4⟩ : ℍ) : ℍ) : OnePoint ℍ) := by
  have hx0 : (sphere4Reflect0.symm x).1 0 ≠ -1 := by
    simp only [sphere4Reflect0_symm_apply, sphere5Reflect0_apply, ↓reduceIte, ne_eq, neg_inj]
    exact hx
  have h1 : (sphere4Reflect0.symm x).1 1 = x.1 1 := by simp
  have h2 : (sphere4Reflect0.symm x).1 2 = x.1 2 := by simp
  have h3 : (sphere4Reflect0.symm x).1 3 = x.1 3 := by simp
  have h4 : (sphere4Reflect0.symm x).1 4 = x.1 4 := by simp
  have h0 : (sphere4Reflect0.symm x).1 0 = -x.1 0 := by simp
  rw [invStereoHomeomorph_def, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm,
    TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4_symm_of_ne_neg_one hx0,
    TauCeti.QuaternionicProjectiveSpace.homeomorphOnePoint_affineParam_zero, h0, h1, h2, h3, h4,
    sub_eq_add_neg]
/-- Image of `OnePoint.map Quaternion.ofComplex` under `invStereoProj` is the 2-sphere
`{y ∈ S⁴ | y₃ = 0 ∧ y₄ = 0}`. -/
theorem invStereoProj_range_map_ofComplex :
    invStereoProj '' Set.range (OnePoint.map Quaternion.ofComplex) =
      {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 | y.1 3 = 0 ∧ y.1 4 = 0} := by
  ext y; simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hy3, hy4⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    induction w using OnePoint.rec with
    | infty =>
      change (invStereoProj ∞ : EuclideanSpace ℝ (Fin 5)) 3 = 0 ∧
        (invStereoProj ∞ : EuclideanSpace ℝ (Fin 5)) 4 = 0
      rw [coe_invStereoProj_infty]; simp
    | coe z =>
      simp only [OnePoint.map_some, coe_invStereoProj_coe, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val, Quaternion.coe_ofComplex, Quaternion.imJ_coeComplex,
        Quaternion.imK_coeComplex, mul_zero, and_self]
  · by_cases hy0 : y.1 0 = 1
    · refine ⟨∞, ⟨∞, OnePoint.map_infty _⟩, invStereoHomeomorph.symm.injective ?_⟩
      rw [invStereoProj_apply, Homeomorph.symm_apply_apply, invStereoHomeomorph_symm_of_eq_one hy0]
    · let z : ℂ := ⟨(1 - y.1 0)⁻¹ * y.1 1, (1 - y.1 0)⁻¹ * y.1 2⟩
      refine ⟨((Quaternion.ofComplex z : ℍ) : OnePoint ℍ), ⟨(z : OnePoint ℂ), rfl⟩,
        invStereoHomeomorph.symm.injective ?_⟩
      rw [invStereoProj_apply, Homeomorph.symm_apply_apply, invStereoHomeomorph_symm_of_ne_one hy0]
      congr 1; ext <;> simp [z, hy3, hy4, Quaternion.coe_ofComplex]

/-! ### Section 4: $S^4$ Duality Coordinates and Geometric Emergence -/

/-- The composite stereographic Hopf map $\mathcal{Q} \circ \mathcal{P} : S^7 \to S^4$. -/
noncomputable def stereoSphere4
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := invStereoProj (stereoProj ψ.1)
/-- Definitional expansion of `stereoSphere4`. -/
theorem stereoSphere4_def :
    stereoSphere4 = fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ↦
      invStereoProj (stereoProj ψ.1) := by rfl
/-- Evaluation of `stereoSphere4`. -/
@[simp] theorem stereoSphere4_apply
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    stereoSphere4 ψ = invStereoProj (stereoProj ψ.1) := by rfl
private noncomputable def stereoSphere4ProdQuatEquiv :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) 1 :=
  quaternifySphere.trans swapQuatPair.unitSphereIsometryEquiv.toHomeomorph
/-- Each fiber `stereoSphere4 ⁻¹' {y}` over `y ∈ S⁴` is homeomorphic to the unit quaternion
3-sphere `S³ = Metric.sphere (0 : ℍ) 1`. -/
noncomputable def stereoSphere4FiberHomeomorph
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Metric.sphere (0 : ℍ) 1 ≃ₜ stereoSphere4 ⁻¹' {y} := by
  let v : Metric.sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ ℍ)) 1 :=
    TauCeti.quaternionicHopfSection (sphere4Reflect0.symm y)
  have hmk : TauCeti.QuaternionicProjectiveSpace.mk 1 v =
      TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm (sphere4Reflect0.symm y) :=
    TauCeti.QuaternionicProjectiveSpace.mk_quaternionicHopfSection (sphere4Reflect0.symm y)
  have hpre : stereoSphere4 ⁻¹' {y} =
      stereoSphere4ProdQuatEquiv ⁻¹'
        (TauCeti.QuaternionicProjectiveSpace.mk 1 ⁻¹'
          {TauCeti.QuaternionicProjectiveSpace.mk 1 v}) := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [stereoSphere4_apply, invStereoProj_comp_stereoProj_eq_hopf,
      ← TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4_mk]
    change sphere4Reflect0 (TauCeti.QuaternionicProjectiveSpace.hopfHomeomorphSphere4
        (TauCeti.QuaternionicProjectiveSpace.mk 1 (stereoSphere4ProdQuatEquiv ψ))) = y ↔
      TauCeti.QuaternionicProjectiveSpace.mk 1 (stereoSphere4ProdQuatEquiv ψ) =
        TauCeti.QuaternionicProjectiveSpace.mk 1 v
    rw [hmk, ← Homeomorph.eq_symm_apply, ← Homeomorph.eq_symm_apply]
  exact (TauCeti.QuaternionicProjectiveSpace.hopfFiberHomeomorph v).trans
    ((Homeomorph.sets stereoSphere4ProdQuatEquiv rfl).symm.trans (Homeomorph.setCongr hpre.symm))
/-- Continuity of `stereoSphere4 : S⁷ → S⁴`. -/
theorem continuous_stereoSphere4 : Continuous stereoSphere4 :=
  invStereoHomeomorph.continuous.comp continuous_stereoProjSphere
/-- Explicit $S^4$ coordinates $(|q_1|^2 - |q_2|^2, 2\,\mathrm{Re}(\pi_1), 2\,\mathrm{Im}(\pi_1),
2\,\mathrm{Re}(\pi_2), 2\,\mathrm{Im}(\pi_2))$. -/
noncomputable def stereoCoord (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (i : Fin 5) : ℝ :=
  ![q1NormSq ψ - q2NormSq ψ, 2 * (pi1 ψ).re, 2 * (pi1 ψ).im,
    2 * (pi2 ψ).re, 2 * (pi2 ψ).im] i
/-- Definitional expansion of `stereoCoord`. -/
theorem stereoCoord_def : stereoCoord = fun ψ i ↦
    ![q1NormSq ψ - q2NormSq ψ, 2 * (pi1 ψ).re, 2 * (pi1 ψ).im,
      2 * (pi2 ψ).re, 2 * (pi2 ψ).im] i := by rfl
/-- Coordinatewise evaluation of `stereoCoord`. -/
@[simp] theorem stereoCoord_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (i : Fin 5) :
    stereoCoord ψ i = ![q1NormSq ψ - q2NormSq ψ, 2 * (pi1 ψ).re, 2 * (pi1 ψ).im,
      2 * (pi2 ψ).re, 2 * (pi2 ψ).im] i := by rfl
section
variable (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2))
/-- Coordinate `0` of `stereoCoord`. -/
theorem stereoCoord_zero : stereoCoord ψ 0 = q1NormSq ψ - q2NormSq ψ := by rfl
/-- Coordinate `1` of `stereoCoord`. -/
theorem stereoCoord_one : stereoCoord ψ 1 = 2 * (pi1 ψ).re := by rfl
/-- Coordinate `2` of `stereoCoord`. -/
theorem stereoCoord_two : stereoCoord ψ 2 = 2 * (pi1 ψ).im := by rfl
/-- Coordinate `3` of `stereoCoord`. -/
theorem stereoCoord_three : stereoCoord ψ 3 = 2 * (pi2 ψ).re := by rfl
/-- Coordinate `4` of `stereoCoord`. -/
theorem stereoCoord_four : stereoCoord ψ 4 = 2 * (pi2 ψ).im := by rfl
end
/-- Normalization identity $1 + \lVert q_1 q_2^{-1} \rVert^2 = |q_2|^{-2}$ for $q_2 \neq 0$. -/
theorem one_add_norm_sq_quaternify_div
    {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1} (hq2 : quaternify ψ.1 1 ≠ 0) :
    1 + ‖quaternify ψ.1 0 * (quaternify ψ.1 1)⁻¹‖ ^ 2 = (q2NormSq ψ.1)⁻¹ := by
  have hnorm1 : q1NormSq ψ.1 + q2NormSq ψ.1 = 1 := by
    rw [q1NormSq_add_q2NormSq, mem_sphere_zero_iff_norm.mp ψ.2, one_pow]
  have hq2_pos : 0 < q2NormSq ψ.1 := by
    rw [← norm_sq_quaternify_one]; exact sq_pos_of_pos (norm_pos_iff.mpr hq2)
  rw [norm_mul, norm_inv, mul_pow, inv_pow, norm_sq_quaternify_zero, norm_sq_quaternify_one,
    ← div_eq_mul_inv]; field_simp [hq2_pos.ne']; linarith
/-- Coordinate `i` of `stereoSphere4 ψ` equals `stereoCoord ψ.1 i` everywhere on $S^7$. -/
theorem coe_stereoSphere4_apply (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1)
    (i : Fin 5) :
    (stereoSphere4 ψ : EuclideanSpace ℝ (Fin 5)) i = stereoCoord ψ.1 i := by
  rw [stereoSphere4_apply, invStereoProj_comp_stereoProj_eq_hopf ψ, sphere4Reflect0_apply,
    sphere5Reflect0_apply]
  have hprod : (swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ)).1 1 *
      star ((swapQuatPair.unitSphereIsometryEquiv (quaternify.unitSphereIsometryEquiv ψ)).1 0) =
      Quaternion.ofComplex (pi1 ψ.1) + Quaternion.ofComplex (pi2 ψ.1) * Quaternion.quatJ := by
    rw [swapQuat_quaternify_zero, swapQuat_quaternify_one, quaternify_zero_mul_star_one]
  fin_cases i
  · dsimp; rw [TauCeti.quaternionicHopfMap_apply_zero, swapQuat_quaternify_zero,
      swapQuat_quaternify_one, norm_sq_quaternify_zero, norm_sq_quaternify_one, stereoCoord_zero]
    ring
  · dsimp; rw [TauCeti.quaternionicHopfMap_apply_one, hprod, stereoCoord_one]
    simp [Quaternion.coe_ofComplex]
  · dsimp; rw [TauCeti.quaternionicHopfMap_apply_two, hprod, stereoCoord_two]
    simp [Quaternion.coe_ofComplex]
  · dsimp; rw [TauCeti.quaternionicHopfMap_apply_three, hprod, stereoCoord_three]
    simp [Quaternion.coe_ofComplex]
  · dsimp; rw [TauCeti.quaternionicHopfMap_apply_four, hprod, stereoCoord_four]
    simp [Quaternion.coe_ofComplex]
/-- Coordinate $x_0 = \langle \psi \mid (\sigma_z \otimes I) \mid \psi \rangle$. -/
theorem stereoCoord_zero_eq_pauliZ (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 0 = (⟪ψ, (pauliZMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ).re := by
  rw [stereoCoord_zero]; simp only [q1NormSq_apply, q2NormSq_apply, PiLp.inner_apply,
    RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.one_apply, pauliZMatrix_apply,
    pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one, pauliZMat_apply_one_zero,
    pauliZMat_apply_one_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one,
    mul_zero, zero_mul, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, neg_mul,
    Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.one_im, Complex.sq_norm,
    Complex.normSq_apply, Complex.conj_re, Complex.conj_im]; ring
/-- Coordinate $x_1 = \mathrm{Re}\langle \psi \mid (\sigma_x \otimes I) \mid \psi \rangle$. -/
theorem stereoCoord_one_eq_pauliX (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 1 = (⟪ψ, (pauliXMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ).re := by
  rw [stereoCoord_one]; simp only [pi1_apply, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.one_apply, pauliXMatrix_apply, pauliXMat_apply_zero_zero,
    pauliXMat_apply_zero_one, pauliXMat_apply_one_zero, pauliXMat_apply_one_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, zero_mul, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
/-- Coordinate $x_2 = -\mathrm{Re}\langle \psi \mid (\sigma_y \otimes I) \mid \psi \rangle$. -/
theorem stereoCoord_two_eq_neg_pauliY (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 2 = -(⟪ψ, (pauliYMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ).re := by
  rw [stereoCoord_two]; simp only [pi1_apply, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.one_apply, pauliYMatrix_apply, pauliYMat_apply_zero_zero,
    pauliYMat_apply_zero_one, pauliYMat_apply_one_zero, pauliYMat_apply_one_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, zero_mul, neg_mul,
    Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
private lemma complex_eq_re_of_isHermitian (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪ψ, (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ =
      ((⟪ψ, (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re : ℂ) := by
  have hsym : ((M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hM.kronecker Matrix.isHermitian_one)
  have him := hsym.im_inner_self_apply ψ
  rw [RCLike.im_to_complex] at him
  conv_lhs => rw [← Complex.re_add_im
    ⟪ψ, (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ, him, Complex.ofReal_zero,
    zero_mul, add_zero]
/-- Complex Pauli-$Z$ expectation value `⟪ψ, (σ_z ⊗ 1) ψ⟫_ℂ = (stereoCoord ψ 0 : ℂ)`. -/
theorem inner_pauliZ_eq_stereoCoord_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪ψ, (pauliZMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ = (stereoCoord ψ 0 : ℂ) := by
  rw [stereoCoord_zero_eq_pauliZ, ← complex_eq_re_of_isHermitian pauliZMatrix
    (QuantumInformation.pauliBitMat_isHermitian false true) ψ]
/-- Complex Pauli-$X$ expectation value `⟪ψ, (σ_x ⊗ 1) ψ⟫_ℂ = (stereoCoord ψ 1 : ℂ)`. -/
theorem inner_pauliX_eq_stereoCoord_one (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪ψ, (pauliXMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ = (stereoCoord ψ 1 : ℂ) := by
  rw [stereoCoord_one_eq_pauliX, ← complex_eq_re_of_isHermitian pauliXMatrix
    (QuantumInformation.pauliBitMat_isHermitian true false) ψ]
/-- Complex Pauli-$Y$ expectation value `⟪ψ, (σ_y ⊗ 1) ψ⟫_ℂ = -(stereoCoord ψ 2 : ℂ)`. -/
theorem inner_pauliY_eq_neg_stereoCoord_two (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪ψ, (pauliYMatrix ⊗ₖ 1).toEuclideanLin ψ⟫_ℂ = -(stereoCoord ψ 2 : ℂ) := by
  rw [stereoCoord_two_eq_neg_pauliY, Complex.ofReal_neg, neg_neg,
    ← complex_eq_re_of_isHermitian pauliYMatrix
      (QuantumInformation.pauliBitMat_isHermitian true true) ψ]
private lemma inner_kronecker_one_left_unitary_right (A : Matrix (Fin 2) (Fin 2) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪(1 ⊗ₖ U₂.1).toEuclideanLin ψ,
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ((1 ⊗ₖ U₂.1).toEuclideanLin ψ)⟫_ℂ =
      ⟪ψ, (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ := by
  have hu : U₂.1ᴴ * U₂.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₂.2
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    mul_one, hu]
/-- Invariance of the Bloch-ball coordinates `(x₀, x₁, x₂)` under any local unitary `1 ⊗ U₂`
acting on the second subsystem (`main.tex:305-306`). -/
theorem stereoCoord_kronecker_unitary_right (U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ((1 ⊗ₖ U₂.1).toEuclideanLin ψ) 0 = stereoCoord ψ 0 ∧
      stereoCoord ((1 ⊗ₖ U₂.1).toEuclideanLin ψ) 1 = stereoCoord ψ 1 ∧
      stereoCoord ((1 ⊗ₖ U₂.1).toEuclideanLin ψ) 2 = stereoCoord ψ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stereoCoord_zero_eq_pauliZ, stereoCoord_zero_eq_pauliZ,
      inner_kronecker_one_left_unitary_right]
  · rw [stereoCoord_one_eq_pauliX, stereoCoord_one_eq_pauliX,
      inner_kronecker_one_left_unitary_right]
  · rw [stereoCoord_two_eq_neg_pauliY, stereoCoord_two_eq_neg_pauliY,
      inner_kronecker_one_left_unitary_right]
/-- Determinant phase law for `(x₃, x₄)` via `spinFlipAmplitude ((1 ⊗ U₂) ψ) = det U₂ *
spinFlipAmplitude ψ` (`main.tex:305-306`). -/
theorem spinFlipAmplitude_kronecker_unitary_right (U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    spinFlipAmplitude ((1 ⊗ₖ U₂.1).toEuclideanLin ψ) = U₂.1.det * spinFlipAmplitude ψ := by
  rw [spinFlipAmplitude_eq, spinFlipAmplitude_eq]
  have hcoord (i j : Fin 2) :
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U₂.1).toEuclideanLin ψ).ofLp (i, j) =
        U₂.1 j 0 * ψ.ofLp (i, 0) + U₂.1 j 1 * ψ.ofLp (i, 1) := by
    fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.one_apply]
  simp only [pi2_apply, hcoord 0 0, hcoord 0 1, hcoord 1 0, hcoord 1 1, Matrix.det_fin_two]; ring
/-- Coordinate $x_3 = \mathrm{Re}\langle\psi^*|\sigma_y\otimes\sigma_y|\psi\rangle$. -/
theorem stereoCoord_three_eq_re_spinFlip (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 3 = (spinFlipAmplitude ψ).re := by
  rw [stereoCoord_three, spinFlipAmplitude_eq]; simp
/-- Coordinate $x_4 = \mathrm{Im}\langle\psi^*|\sigma_y\otimes\sigma_y|\psi\rangle$. -/
theorem stereoCoord_four_eq_im_spinFlip (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 4 = (spinFlipAmplitude ψ).im := by
  rw [stereoCoord_four, spinFlipAmplitude_eq]; simp
/-- Which-path predictability squared equals $x_0^2$. -/
theorem predictability_sq_eq_stereoCoord_sq (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    predictability ψ ^ 2 = stereoCoord ψ 0 ^ 2 := by
  rw [stereoCoord_zero, predictability_apply, sq_abs]
/-- Interference visibility squared equals $x_1^2 + x_2^2$. -/
theorem visibility_sq_eq_stereoCoord_sq (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    visibility ψ ^ 2 = stereoCoord ψ 1 ^ 2 + stereoCoord ψ 2 ^ 2 := by
  rw [visibility_apply, stereoCoord_one, stereoCoord_two, mul_pow, Complex.sq_norm,
    Complex.normSq_apply]; ring
/-- Wootters concurrence squared equals $x_3^2 + x_4^2$. -/
theorem concurrence_sq_eq_stereoCoord_sq (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    concurrence ψ ^ 2 = stereoCoord ψ 3 ^ 2 + stereoCoord ψ 4 ^ 2 := by
  rw [concurrence_eq, stereoCoord_three, stereoCoord_four, mul_pow, Complex.sq_norm,
    Complex.normSq_apply]; ring
/-- Geometric emergence of $V^2 + D^2 + C^2 = 1$ from `stereoSphere4 ψ ∈ S^4`. -/
theorem duality_entanglement_from_sphere4
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    visibility ψ.1 ^ 2 + predictability ψ.1 ^ 2 + concurrence ψ.1 ^ 2 = 1 := by
  have hsq := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 ↦ ℝ)
    (stereoSphere4 ψ : EuclideanSpace ℝ (Fin 5))).symm
  rw [Fin.sum_univ_five, mem_sphere_zero_iff_norm.mp (stereoSphere4 ψ).2, one_pow] at hsq
  simp only [Real.norm_eq_abs, sq_abs, coe_stereoSphere4_apply] at hsq
  rw [visibility_sq_eq_stereoCoord_sq, predictability_sq_eq_stereoCoord_sq,
    concurrence_sq_eq_stereoCoord_sq]; linarith
/-- Surjectivity of `stereoSphere4 : S⁷ → S⁴`. -/
theorem surjective_stereoSphere4 : Function.Surjective stereoSphere4 := fun y ↦ by
  obtain ⟨w, hw⟩ :=
    PaperLib.AlgebraicTopology.Sphere.surjective_quaternionicHopfMap (sphere4Reflect0.symm y)
  exact ⟨quaternify.unitSphereIsometryEquiv.symm (swapQuatPair.unitSphereIsometryEquiv.symm w), by
    rw [stereoSphere4_apply, invStereoProj_comp_stereoProj_eq_hopf, IsometryEquiv.apply_symm_apply,
      IsometryEquiv.apply_symm_apply, hw, Homeomorph.apply_symm_apply]⟩
/-- Realization of any nonnegative triple $(D, V, C)$ with $V^2 + D^2 + C^2 = 1$ on $S^7$. -/
theorem exists_state_of_duality_triple {D V C : ℝ} (hD : 0 ≤ D) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hsum : V ^ 2 + D ^ 2 + C ^ 2 = 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      visibility ψ = V ∧ predictability ψ = D ∧ concurrence ψ = C := by
  let yVec : EuclideanSpace ℝ (Fin 5) := !₂[D, V, 0, C, 0]
  have hy_mem : yVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖yVec‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]; simp [yVec, Real.norm_eq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg yVec]
  obtain ⟨ψ, hψ⟩ := surjective_stereoSphere4 ⟨yVec, hy_mem⟩
  have hcoord : ∀ i : Fin 5, stereoCoord ψ.1 i = yVec i := fun i ↦ by
    rw [← coe_stereoSphere4_apply ψ i, hψ]
  refine ⟨ψ.1, ψ.2, ?_, ?_, ?_⟩
  · have hsq : visibility ψ.1 ^ 2 = V ^ 2 := by
      rw [visibility_sq_eq_stereoCoord_sq, hcoord 1, hcoord 2]; simp [yVec]
    nlinarith [show 0 ≤ visibility ψ.1 by rw [visibility_apply]; positivity]
  · have hsq : predictability ψ.1 ^ 2 = D ^ 2 := by
      rw [predictability_sq_eq_stereoCoord_sq, hcoord 0]; simp [yVec]
    nlinarith [show 0 ≤ predictability ψ.1 by rw [predictability_apply]; exact abs_nonneg _]
  · have hsq : concurrence ψ.1 ^ 2 = C ^ 2 := by
      rw [concurrence_sq_eq_stereoCoord_sq, hcoord 3, hcoord 4]; simp [yVec]
    nlinarith [show 0 ≤ concurrence ψ.1 by rw [concurrence_apply]; exact norm_nonneg _]

end Papers.arxiv_2106_06884
