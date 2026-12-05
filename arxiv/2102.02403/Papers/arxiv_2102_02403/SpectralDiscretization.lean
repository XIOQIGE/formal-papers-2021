module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2102_02403.Topology

import Mathlib.Tactic

/-!
# Chebyshev Spectral Discretization Matrices and Delay Decomposition (Lemmas 1–2)

This module formalizes Sections II-C (``–``) and III-A
(``, Lemmas 1–2, Appendices A–B) of Nandini Negi and Aranya
Chakrabortty, *Optimal Co-Designs of Communication and Control in Bandwidth-Constrained
Cyber-Physical Systems* (`arXiv:2102.02403v1`). Stability sets, Lyapunov equations, and smooth
Sylvester operators live in `Papers.arxiv_2102_02403.StabilityLyapunov`.

## Main declarations

- `Papers.arxiv_2102_02403.chebCos`, `Papers.arxiv_2102_02403.unitChebNode`,
  `Papers.arxiv_2102_02403.chebNode`: Chebyshev extremal grid `\theta_k` on `[-\tau_o, 0]` and
  canonical unit-grid reduction (`unitChebNode_strictMono`, `chebNode_inj`).
- `Papers.arxiv_2102_02403.unitLagrangePoly`, `Papers.arxiv_2102_02403.chebLagrangePoly`:
  Lagrange basis polynomials `l_j` together with scaling and explicit derivative identities.
- `Papers.arxiv_2102_02403.tildeA`, `Papers.arxiv_2102_02403.lambdaMat`,
  `Papers.arxiv_2102_02403.barA`, `Papers.arxiv_2102_02403.tildeA_eq_inv_mul_lambda_add_barA`:
  Lemma 1 (``), separating `\tilde{A}(\tau_o) = \frac{1}{\tau_o} \Lambda + \bar{A}`.
- `Papers.arxiv_2102_02403.ndVec`, `Papers.arxiv_2102_02403.ndMat`,
  `Papers.arxiv_2102_02403.dNdMat`, `Papers.arxiv_2102_02403.ndMat_eq_chebLagrange`:
  Lemma 2 (``), factoring `N_d(c) = (\Gamma \nu(c)) \otimes I_n`.
- `Papers.arxiv_2102_02403.noMat`, `Papers.arxiv_2102_02403.liftM`,
  `Papers.arxiv_2102_02403.scriptB`, `Papers.arxiv_2102_02403.scriptBw`,
  `Papers.arxiv_2102_02403.tildeQ`, `Papers.arxiv_2102_02403.tildeC`,
  `Papers.arxiv_2102_02403.closedLoopMat`: lifted system matrices and closed-loop state matrix
  `A_{cl}(K, \tau_o, c)`.

## Source correspondence

- `` (eq. `(13)`), `` (eq. `(14)`), `` (eq. `(15b)`),
  `` (eq. `(16)`–`(17)`)
- Lemma 1 (``, Appendix A eqs. `(56)`–`(58)`)
- Lemma 2 (``, eq. `(23)`, Appendix B eqs. `(59)`–`(60)`)

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix Kronecker

/-! ### 1. Chebyshev Extremal Grid and Lagrange Polynomials -/

section ChebyshevGrid

/-- Normalized Chebyshev cosine point `\cos((N - k - 1) \pi / (N - 1))` for
`k ∈ {0, ..., N - 1}`. -/
noncomputable def chebCos (N : ℕ) (k : Fin N) : ℝ :=
  Real.cos ((((N - 1 - k.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ))

theorem chebCos_def (N : ℕ) (k : Fin N) :
    chebCos N k =
      Real.cos ((((N - 1 - k.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ)) := rfl

/-- Normalized grid nodes on `[-1, 0]`: `(1/2) * (cos((N - k - 1) \pi / (N - 1)) - 1)`. -/
noncomputable def unitChebNode (N : ℕ) (k : Fin N) : ℝ :=
  (1 / 2 : ℝ) * (chebCos N k - 1)

theorem unitChebNode_def (N : ℕ) (k : Fin N) :
    unitChebNode N k = (1 / 2 : ℝ) * (chebCos N k - 1) := rfl

/-- Shifted and scaled Chebyshev extremal grid `\theta_{k+1} = \tau_o * u_k` on `[-\tau_o, 0]`.
-/
noncomputable def chebNode (N : ℕ) (tauO : ℝ) (k : Fin N) : ℝ :=
  tauO * unitChebNode N k

theorem chebNode_def (N : ℕ) (tauO : ℝ) (k : Fin N) :
    chebNode N tauO k = tauO * unitChebNode N k := rfl

theorem chebNode_eq_smul (N : ℕ) (tauO : ℝ) (k : Fin N) :
    chebNode N tauO k =
      (tauO / 2) *
        (Real.cos ((((N - 1 - k.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ)) - 1) := by
  simp only [chebNode, unitChebNode, chebCos]
  ring

theorem unitChebNode_zero {N : ℕ} (hN : 2 ≤ N) :
    unitChebNode N ⟨0, by omega⟩ = -1 := by
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [unitChebNode, chebCos, Nat.sub_zero]
  rw [mul_div_cancel_left₀ Real.pi hN1, Real.cos_pi]
  norm_num

theorem unitChebNode_last {N : ℕ} (hN : 2 ≤ N) :
    unitChebNode N ⟨N - 1, by omega⟩ = 0 := by
  simp [unitChebNode, chebCos]

theorem chebNode_zero {N : ℕ} (hN : 2 ≤ N) (tauO : ℝ) :
    chebNode N tauO ⟨0, by omega⟩ = -tauO := by
  simp [chebNode, unitChebNode_zero hN]

theorem chebNode_last {N : ℕ} (hN : 2 ≤ N) (tauO : ℝ) :
    chebNode N tauO ⟨N - 1, by omega⟩ = 0 := by
  simp [chebNode, unitChebNode_last hN]

/-- Strictly increasing order of `unitChebNode N` for `2 ≤ N`. -/
theorem unitChebNode_strictMono {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (unitChebNode N) := by
  intro i j hij
  have hN1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : N - 1 - j.val < N - 1 - i.val := by omega
  have hi_le : (((N - 1 - i.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hN1pos]
    have hsub : ((N - 1 - i.val : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le (N - 1) i.val)
    nlinarith [Real.pi_pos]
  have hj_nonneg : 0 ≤ (((N - 1 - j.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ) := by
    positivity
  have hangle :
      (((N - 1 - j.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ) <
      (((N - 1 - i.val : ℕ) : ℝ) * Real.pi) / ((N - 1 : ℕ) : ℝ) := by
    apply div_lt_div_of_pos_right _ hN1pos
    have hltR : ((N - 1 - j.val : ℕ) : ℝ) < ((N - 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hlt
    exact mul_lt_mul_of_pos_right hltR Real.pi_pos
  have hcos : chebCos N i < chebCos N j :=
    Real.strictAntiOn_cos ⟨hj_nonneg, hangle.le.trans hi_le⟩
      ⟨hj_nonneg.trans hangle.le, hi_le⟩ hangle
  simp only [unitChebNode]
  linarith

theorem unitChebNode_inj {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (unitChebNode N) :=
  (unitChebNode_strictMono hN).injective

theorem chebNode_inj {N : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0) :
    Function.Injective (chebNode N tauO) := by
  intro i j hij
  apply unitChebNode_inj hN
  exact mul_left_cancel₀ htau hij

/-- Lagrange basis polynomial `l_j` on the normalized Chebyshev grid `unitChebNode N`. -/
noncomputable def unitLagrangePoly (N : ℕ) (j : Fin N) : Polynomial ℝ :=
  Lagrange.basis (Finset.univ : Finset (Fin N)) (unitChebNode N) j

/-- Lagrange basis polynomial `l_j` on the scaled Chebyshev grid `chebNode N tauO`. -/
noncomputable def chebLagrangePoly (N : ℕ) (tauO : ℝ) (j : Fin N) : Polynomial ℝ :=
  Lagrange.basis (Finset.univ : Finset (Fin N)) (chebNode N tauO) j

theorem unitLagrangePoly_eval_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    (unitLagrangePoly N j).eval (unitChebNode N j) = 1 :=
  Lagrange.eval_basis_self (unitChebNode_inj hN).injOn (Finset.mem_univ j)

theorem unitLagrangePoly_eval_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (unitLagrangePoly N j).eval (unitChebNode N i) = 0 :=
  Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)

theorem chebLagrangePoly_eval_self {N : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0) (j : Fin N) :
    (chebLagrangePoly N tauO j).eval (chebNode N tauO j) = 1 :=
  Lagrange.eval_basis_self (chebNode_inj hN htau).injOn (Finset.mem_univ j)

theorem chebLagrangePoly_eval_ne {N : ℕ} (tauO : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (chebLagrangePoly N tauO j).eval (chebNode N tauO i) = 0 :=
  Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)

/-- Scaling identity for Chebyshev Lagrange basis polynomials:
`l_j^{(\tau_o)}(-\tau_d) = l_j^{(1)}(-(\tau_d / \tau_o))`. -/
theorem chebLagrangePoly_eval_neg {N : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0)
    (j : Fin N) (tauD : ℝ) :
    (chebLagrangePoly N tauO j).eval (-tauD) =
      (unitLagrangePoly N j).eval (-(tauD / tauO)) := by
  simp only [chebLagrangePoly, unitLagrangePoly, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_prod, chebNode]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
  have hdiff : unitChebNode N j - unitChebNode N m ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hmj ((unitChebNode_inj hN h).symm))
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have hscaled : tauO * unitChebNode N j - tauO * unitChebNode N m =
      tauO * (unitChebNode N j - unitChebNode N m) := by ring
  have hnum : -tauD - tauO * unitChebNode N m =
      tauO * (-(tauD / tauO) - unitChebNode N m) := by
    field_simp [htau]
  rw [hscaled, hnum]
  field_simp [htau, hdiff]

/-- Derivative scaling for Chebyshev Lagrange basis polynomials at grid nodes:
`\partial_\theta l_j^{(\tau_o)}(\theta_i) = \frac{1}{\tau_o} \partial_u l_j^{(1)}(u_i)`. -/
theorem chebLagrangePoly_deriv_eval_node {N : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0)
    (i j : Fin N) :
    (Polynomial.derivative (chebLagrangePoly N tauO j)).eval (chebNode N tauO i) =
      (1 / tauO) *
        (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N i) := by
  have hcomp : Polynomial.comp (unitLagrangePoly N j) (Polynomial.C tauO⁻¹ * Polynomial.X) =
      chebLagrangePoly N tauO j := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hpt : ∀ x : ℝ, (Polynomial.comp (unitLagrangePoly N j)
        (Polynomial.C tauO⁻¹ * Polynomial.X)).eval x =
        (chebLagrangePoly N tauO j).eval x := fun x ↦ by
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hx : tauO⁻¹ * x = -((-x) / tauO) := by ring
      rw [hx, ← chebLagrangePoly_eval_neg hN htau j (-x), neg_neg]
    simp_rw [hpt]
    exact Set.infinite_univ
  rw [← hcomp, Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, chebNode]
  have hcancel : tauO⁻¹ * (tauO * unitChebNode N i) = unitChebNode N i := by
    field_simp [htau]
  rw [hcancel]
  ring

/-- Explicit closed-form off-diagonal derivative formula on the normalized Chebyshev grid:
for `i ≠ j`, `l_j'(u_i) = \frac{1}{u_j - u_i} \prod_{m \ne j, i} \frac{u_i - u_m}{u_j - u_m}`.
-/
theorem unitLagrangePoly_deriv_eval_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N i) =
      (1 / (unitChebNode N j - unitChebNode N i)) *
        ∏ m ∈ (Finset.univ.erase j).erase i,
          (unitChebNode N i - unitChebNode N m) / (unitChebNode N j - unitChebNode N m) := by
  classical
  let c : ℝ := ∏ m ∈ Finset.univ.erase j, (unitChebNode N j - unitChebNode N m)⁻¹
  have hpoly : unitLagrangePoly N j =
      Polynomial.C c *
        ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (unitChebNode N m)) := by
    simp only [unitLagrangePoly, Lagrange.basis, Lagrange.basisDivisor]
    rw [Finset.prod_mul_distrib, map_prod]
  have hij_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  let q : Polynomial ℝ :=
    ∏ m ∈ (Finset.univ.erase j).erase i, (Polynomial.X - Polynomial.C (unitChebNode N m))
  have hsplit : unitLagrangePoly N j =
      (Polynomial.C c * q) * (Polynomial.X - Polynomial.C (unitChebNode N i)) := by
    rw [hpoly, ← Finset.prod_erase_mul (Finset.univ.erase j)
      (fun m ↦ Polynomial.X - Polynomial.C (unitChebNode N m)) hij_mem]
    simp only [q]
    ring
  rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    mul_zero, zero_add, Polynomial.eval_C, Polynomial.eval_prod]
  have hc_split : c = (unitChebNode N j - unitChebNode N i)⁻¹ *
      ∏ m ∈ (Finset.univ.erase j).erase i, (unitChebNode N j - unitChebNode N m)⁻¹ := by
    simp only [c]
    rw [← Finset.mul_prod_erase (Finset.univ.erase j)
      (fun m ↦ (unitChebNode N j - unitChebNode N m)⁻¹) hij_mem]
  rw [hc_split, mul_assoc]
  congr 1
  · ring
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp [div_eq_mul_inv, mul_comm]

/-- Diagonal derivative formula on the normalized Chebyshev grid:
`l_j'(u_j) = \sum_{k \ne j} \frac{1}{u_j - u_k}`. -/
theorem unitLagrangePoly_deriv_eval_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N j) =
      ∑ k ∈ Finset.univ.erase j, (unitChebNode N j - unitChebNode N k)⁻¹ := by
  classical
  have hinj := unitChebNode_inj hN
  let c : ℝ := ∏ m ∈ Finset.univ.erase j, (unitChebNode N j - unitChebNode N m)⁻¹
  let f : Fin N → Polynomial ℝ := fun m ↦ Polynomial.X - Polynomial.C (unitChebNode N m)
  have hpoly : unitLagrangePoly N j = Polynomial.C c * ∏ m ∈ Finset.univ.erase j, f m := by
    simp only [unitLagrangePoly, Lagrange.basis, Lagrange.basisDivisor, f]
    rw [Finset.prod_mul_distrib, map_prod]
  have heval_sum :
      Polynomial.eval (unitChebNode N j)
        (∑ a ∈ Finset.univ.erase j,
          (∏ b ∈ (Finset.univ.erase j).erase a, f b) * Polynomial.derivative (f a)) =
      ∑ a ∈ Finset.univ.erase j,
        ((∏ b ∈ (Finset.univ.erase j).erase a, f b) * Polynomial.derivative (f a)).eval
          (unitChebNode N j) := by
    simp only [← Polynomial.coe_evalRingHom, map_sum]
  rw [hpoly, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
    Polynomial.eval_mul, Polynomial.eval_C, heval_sum]
  have hterm : ∀ k ∈ Finset.univ.erase j,
      ((∏ m ∈ (Finset.univ.erase j).erase k, f m) * Polynomial.derivative (f k)).eval
        (unitChebNode N j) =
      (unitChebNode N j - unitChebNode N k)⁻¹ *
        ∏ m ∈ Finset.univ.erase j, (unitChebNode N j - unitChebNode N m) := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hdiff : unitChebNode N j - unitChebNode N k ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hkj ((hinj h).symm))
    have hfderiv : Polynomial.derivative (f k) = 1 := by simp [f]
    rw [hfderiv, mul_one, Polynomial.eval_prod]
    have hprod_eval :
        (∏ m ∈ (Finset.univ.erase j).erase k, (f m).eval (unitChebNode N j)) =
        ∏ m ∈ (Finset.univ.erase j).erase k, (unitChebNode N j - unitChebNode N m) := by
      refine Finset.prod_congr rfl fun m _ ↦ by simp [f]
    rw [hprod_eval]
    have hback := Finset.mul_prod_erase (Finset.univ.erase j)
      (fun m ↦ unitChebNode N j - unitChebNode N m) hk
    rw [← hback]
    field_simp [hdiff]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_left_comm]
  have hc_cancel :
      c * ∏ m ∈ Finset.univ.erase j, (unitChebNode N j - unitChebNode N m) = 1 := by
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hdiff : unitChebNode N j - unitChebNode N m ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hmj ((hinj h).symm))
    exact inv_mul_cancel₀ hdiff
  rw [hc_cancel, mul_one]

end ChebyshevGrid

/-! ### 2. Spectral Discretization Matrices and Delay Separation Identities -/

section DiscretizationMatrices

/-- Block index in `Fin N × Fin n` representing the `N`-block `n × n` extended state vector
`\eta`. -/
abbrev DiscIdx (N n : ℕ) := Fin N × Fin n

/-- Kronecker-basis evaluation `(\vec{v} \otimes I_n)` as an `(N n) × n` block-column matrix. -/
def vecKronId (N n : ℕ) (v : Fin N → ℝ) : Matrix (DiscIdx N n) (Fin n) ℝ :=
  Matrix.of fun ij k ↦ if ij.2 = k then v ij.1 else 0

theorem vecKronId_def (N n : ℕ) (v : Fin N → ℝ) :
    vecKronId N n v = Matrix.of fun ij k ↦ if ij.2 = k then v ij.1 else 0 := rfl

@[simp]
theorem vecKronId_apply (N n : ℕ) (v : Fin N → ℝ) (i : Fin N) (a b : Fin n) :
    vecKronId N n v (i, a) b = if a = b then v i else 0 := rfl

theorem vecKronId_transpose_mul_self (N n : ℕ) (v w : Fin N → ℝ) :
    (vecKronId N n v)ᵀ * vecKronId N n w = (v ⬝ᵥ w) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecKronId_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    simp [dotProduct]
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = a
    · subst hia
      simp [hab]
    · simp [hia]

/-- Normalized scalar differentiation matrix `\Lambda_0 \in \mathbb{R}^{N \times N}` whose first
`N - 1` rows evaluate `\partial_u l_j^{(1)}(u_i)` and whose last row is `0`. -/
noncomputable def lambdaScalarMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 < N then
      (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N i)
    else 0

theorem lambdaScalarMat_def (N : ℕ) :
    lambdaScalarMat N =
      Matrix.of fun i j ↦
        if i.val + 1 < N then
          (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N i)
        else 0 := rfl

theorem lambdaScalarMat_apply (N : ℕ) (i j : Fin N) :
    lambdaScalarMat N i j =
      if i.val + 1 < N then
        (Polynomial.derivative (unitLagrangePoly N j)).eval (unitChebNode N i)
      else 0 := rfl

/-- Block matrix `\Lambda = \Lambda_0 \otimes I_n \in \mathbb{R}^{Nn \times Nn}`. -/
noncomputable def lambdaMat (N n : ℕ) : Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  lambdaScalarMat N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

theorem lambdaMat_def (N n : ℕ) :
    lambdaMat N n = lambdaScalarMat N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem lambdaMat_apply (N n : ℕ) (i j : Fin N) (a b : Fin n) :
    lambdaMat N n (i, a) (j, b) = lambdaScalarMat N i j * (if a = b then 1 else 0) := by
  simp [lambdaMat, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Constant block matrix `\bar{A} = \mathrm{Diag}(0, \dots, 0, A) \in \mathbb{R}^{Nn \times Nn}`.
-/
def barA (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val = N - 1 ∧ q.1.val = N - 1 then A p.2 q.2 else 0

theorem barA_def (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    barA N A = Matrix.of fun p q ↦
      if p.1.val = N - 1 ∧ q.1.val = N - 1 then A p.2 q.2 else 0 := rfl

@[simp]
theorem barA_apply (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin N) (a b : Fin n) :
    barA N A (i, a) (j, b) = if i.val = N - 1 ∧ j.val = N - 1 then A a b else 0 := rfl

/-- Raw Chebyshev discretization state matrix `\tilde{A}(A, \tau_o)` defined directly from the
scaled Chebyshev nodes `\theta_k` and Lagrange derivatives
`\partial_\theta l_j^{(\tau_o)}(\theta_i)`. -/
noncomputable def tildeA (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (tauO : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val + 1 < N then
      (Polynomial.derivative (chebLagrangePoly N tauO q.1)).eval (chebNode N tauO p.1) *
        (if p.2 = q.2 then 1 else 0)
    else if q.1.val = N - 1 then A p.2 q.2 else 0

theorem tildeA_def (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (tauO : ℝ) :
    tildeA N A tauO =
      Matrix.of fun p q ↦
        if p.1.val + 1 < N then
          (Polynomial.derivative (chebLagrangePoly N tauO q.1)).eval (chebNode N tauO p.1) *
            (if p.2 = q.2 then 1 else 0)
        else if q.1.val = N - 1 then A p.2 q.2 else 0 := rfl

theorem tildeA_apply (N : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (tauO : ℝ)
    (i j : Fin N) (a b : Fin n) :
    tildeA N A tauO (i, a) (j, b) =
      if i.val + 1 < N then
        (Polynomial.derivative (chebLagrangePoly N tauO j)).eval (chebNode N tauO i) *
          (if a = b then 1 else 0)
      else if j.val = N - 1 then A a b else 0 := rfl

/-- Decomposition of `\tilde{A}(\tau_o)` for `N ≥ 2` and `\tau_o ≠ 0`:
`\tilde{A}(\tau_o) = \frac{1}{\tau_o} \Lambda + \bar{A}`, where `\Lambda` depends only on
`N, n` and `\bar{A} = \mathrm{Diag}(0, \dots, 0, A)`. -/
theorem tildeA_eq_inv_mul_lambda_add_barA {N n : ℕ} (hN : 2 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) {tauO : ℝ} (htau : tauO ≠ 0) :
    tildeA N A tauO = (1 / tauO) • lambdaMat N n + barA N A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tildeA, Matrix.of_apply,
    lambdaMat_apply, lambdaScalarMat, barA_apply]
  by_cases hi : i.val + 1 < N
  · have hi_ne : i.val ≠ N - 1 := by omega
    simp only [hi, ↓reduceIte, hi_ne, false_and, add_zero]
    rw [chebLagrangePoly_deriv_eval_node hN htau i j]
    ring
  · have hi_eq : i.val = N - 1 := by have := i.isLt; omega
    have hnlt : ¬ (N - 1 + 1 < N) := by omega
    simp [hi_eq, hnlt]

/-- Power basis vector `\nu(c) = [c^{N-1}, c^{N-2}, \dots, c, 1]^T \in \mathbb{R}^N`. -/
def nuVec (N : ℕ) (c : ℝ) : Fin N → ℝ :=
  fun k ↦ c ^ (N - 1 - k.val)

theorem nuVec_def (N : ℕ) (c : ℝ) :
    nuVec N c = fun k ↦ c ^ (N - 1 - k.val) := rfl

/-- Derivative `\partial_c \nu(c)` with respect to the delay ratio `c`. -/
def dNuVec (N : ℕ) (c : ℝ) : Fin N → ℝ :=
  fun k ↦ if k.val + 1 = N then 0 else ((N - 1 - k.val : ℕ) : ℝ) * c ^ (N - 2 - k.val)

theorem dNuVec_def (N : ℕ) (c : ℝ) :
    dNuVec N c = fun k ↦
      if k.val + 1 = N then 0 else ((N - 1 - k.val : ℕ) : ℝ) * c ^ (N - 2 - k.val) := rfl

theorem hasDerivAt_nuVec (N : ℕ) (c : ℝ) (k : Fin N) :
    HasDerivAt (fun x ↦ nuVec N x k) (dNuVec N c k) c := by
  simp only [nuVec, dNuVec]
  by_cases hk : k.val + 1 = N
  · have hk0 : N - 1 - k.val = 0 := by omega
    simp only [hk, ↓reduceIte, hk0, pow_zero]
    exact hasDerivAt_const c 1
  · have hk1 : 1 ≤ N - 1 - k.val := by omega
    have hsub : N - 1 - k.val - 1 = N - 2 - k.val := by omega
    simp only [hk, ↓reduceIte]
    simpa [hsub] using hasDerivAt_pow (N - 1 - k.val) c

/-- Constant coefficient matrix `\Gamma \in \mathbb{R}^{N \times N}` such that row `j` contains
the polynomial coefficients of `l_j^{(1)}(-c)` ordered from degree `N - 1` down to degree `0`. -/
noncomputable def gammaMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    ((unitLagrangePoly N j).comp (-Polynomial.X)).coeff (N - 1 - k.val)

theorem gammaMat_def (N : ℕ) :
    gammaMat N = Matrix.of fun j k ↦
      ((unitLagrangePoly N j).comp (-Polynomial.X)).coeff (N - 1 - k.val) := rfl

theorem gammaMat_apply (N : ℕ) (j k : Fin N) :
    gammaMat N j k = ((unitLagrangePoly N j).comp (-Polynomial.X)).coeff (N - 1 - k.val) := rfl

theorem unitLagrangePoly_natDegree_le (N : ℕ) (j : Fin N) :
    (unitLagrangePoly N j).natDegree ≤ N - 1 := by
  classical
  simp only [unitLagrangePoly, Lagrange.basis]
  have h1 : (∏ m ∈ Finset.univ.erase j,
      Lagrange.basisDivisor (unitChebNode N j) (unitChebNode N m)).natDegree ≤
      ∑ m ∈ Finset.univ.erase j,
        (Lagrange.basisDivisor (unitChebNode N j) (unitChebNode N m)).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have h2 : ∀ m ∈ Finset.univ.erase j,
      (Lagrange.basisDivisor (unitChebNode N j) (unitChebNode N m)).natDegree ≤ 1 := by
    intro m _
    simp only [Lagrange.basisDivisor]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by compute_degree!)
  have h3 : ∑ m ∈ Finset.univ.erase j,
      (Lagrange.basisDivisor (unitChebNode N j) (unitChebNode N m)).natDegree ≤
      ∑ _m ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum h2
  have hcard : (Finset.univ.erase j : Finset (Fin N)).card = N - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  simpa [hcard] using h1.trans h3

theorem gammaMat_mulVec_nuVec {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (j : Fin N) :
    (gammaMat N *ᵥ nuVec N c) j = (unitLagrangePoly N j).eval (-c) := by
  have hdeg : ((unitLagrangePoly N j).comp (-Polynomial.X)).natDegree < N := by
    have hcomp := Polynomial.natDegree_comp_le (p := unitLagrangePoly N j) (q := -Polynomial.X)
    have hX : (-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
    have hle := hcomp.trans (Nat.mul_le_mul_left _ hX)
    have hbase := unitLagrangePoly_natDegree_le N j
    omega
  have heval : (unitLagrangePoly N j).eval (-c) =
      ((unitLagrangePoly N j).comp (-Polynomial.X)).eval c := by
    simp [Polynomial.eval_comp]
  rw [heval, Polynomial.eval_eq_sum_range' hdeg]
  simp only [Matrix.mulVec, dotProduct, gammaMat, Matrix.of_apply, nuVec]
  rw [← Fin.sum_univ_eq_sum_range]
  let σ : Equiv.Perm (Fin N) := Fin.revPerm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev : (σ k).val = N - 1 - k.val := by
    simp [σ, Fin.revPerm, Fin.val_rev]
    omega
  have hpow : N - 1 - (σ k).val = k.val := by omega
  rw [hpow, mul_comm]

/-- Evaluated Lagrange vector `\mathbf{n}_d(c) = [l_1^{(1)}(-c), \dots, l_N^{(1)}(-c)]^T` in
terms of the delay ratio `c = \tau_d / \tau_o`. -/
noncomputable def ndVec (N : ℕ) (c : ℝ) : Fin N → ℝ :=
  fun j ↦ (unitLagrangePoly N j).eval (-c)

theorem ndVec_def (N : ℕ) (c : ℝ) :
    ndVec N c = fun j ↦ (unitLagrangePoly N j).eval (-c) := rfl

theorem ndVec_eq_gammaMat_mulVec {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    ndVec N c = gammaMat N *ᵥ nuVec N c := by
  ext j
  exact (gammaMat_mulVec_nuVec hN c j).symm

theorem ndVec_div_eq_chebLagrange {N : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0)
    (tauD : ℝ) (j : Fin N) :
    ndVec N (tauD / tauO) j = (chebLagrangePoly N tauO j).eval (-tauD) := by
  rw [ndVec_def, chebLagrangePoly_eval_neg hN htau j tauD]

/-- Block matrix `N_d(c) = (\Gamma \nu(c)) \otimes I_n \in \mathbb{R}^{Nn \times n}`. -/
noncomputable def ndMat (N n : ℕ) (c : ℝ) : Matrix (DiscIdx N n) (Fin n) ℝ :=
  vecKronId N n (gammaMat N *ᵥ nuVec N c)

theorem ndMat_def (N n : ℕ) (c : ℝ) :
    ndMat N n c = vecKronId N n (gammaMat N *ᵥ nuVec N c) := rfl

theorem ndMat_apply (N n : ℕ) (c : ℝ) (i : Fin N) (a b : Fin n) :
    ndMat N n c (i, a) b = if a = b then (gammaMat N *ᵥ nuVec N c) i else 0 := rfl

theorem ndMat_eq_vecKronId_ndVec {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (c : ℝ) :
    ndMat N n c = vecKronId N n (ndVec N c) := by
  rw [ndMat_def, ndVec_eq_gammaMat_mulVec hN c]

/-- Derivative `N_d'(c) = (\Gamma \partial_c \nu(c)) \otimes I_n` with respect to `c`. -/
noncomputable def dNdMat (N n : ℕ) (c : ℝ) : Matrix (DiscIdx N n) (Fin n) ℝ :=
  vecKronId N n (gammaMat N *ᵥ dNuVec N c)

theorem dNdMat_def (N n : ℕ) (c : ℝ) :
    dNdMat N n c = vecKronId N n (gammaMat N *ᵥ dNuVec N c) := rfl

theorem dNdMat_apply (N n : ℕ) (c : ℝ) (i : Fin N) (a b : Fin n) :
    dNdMat N n c (i, a) b = if a = b then (gammaMat N *ᵥ dNuVec N c) i else 0 := rfl

/-- Factorization of `N_d(\tau_d / \tau_o)` for `N ≥ 2` and `\tau_o ≠ 0`:
`(\Gamma \nu(\tau_d / \tau_o)) \otimes I_n` coincides with the direct Chebyshev Lagrange
basis evaluation `[l_1(-\tau_d), \dots, l_N(-\tau_d)]^T \otimes I_n`. -/
theorem ndMat_eq_chebLagrange {N n : ℕ} (hN : 2 ≤ N) {tauO : ℝ} (htau : tauO ≠ 0) (tauD : ℝ) :
    ndMat N n (tauD / tauO) =
      vecKronId N n (fun j ↦ (chebLagrangePoly N tauO j).eval (-tauD)) := by
  ext ⟨i, a⟩ b
  simp only [ndMat, vecKronId_apply, chebLagrangePoly_eval_neg hN htau i tauD,
    gammaMat_mulVec_nuVec (by omega : 1 ≤ N)]

/-- First-node selector `N_o = [I_n, 0, \dots, 0]^T \in \mathbb{R}^{Nn \times n}`. -/
def noMat (N n : ℕ) [NeZero N] : Matrix (DiscIdx N n) (Fin n) ℝ :=
  vecKronId N n (fun i ↦ if i = 0 then 1 else 0)

theorem noMat_def (N n : ℕ) [NeZero N] :
    noMat N n = vecKronId N n (fun i ↦ if i = 0 then 1 else 0) := rfl

theorem noMat_apply (N n : ℕ) [NeZero N] (i : Fin N) (a b : Fin n) :
    noMat N n (i, a) b = if a = b then (if i = 0 then 1 else 0) else 0 := rfl

/-- Last-node lifting matrix `M = [0, \dots, 0, I_n]^T \in \mathbb{R}^{Nn \times n}`. -/
def liftM (N n : ℕ) : Matrix (DiscIdx N n) (Fin n) ℝ :=
  vecKronId N n (fun i ↦ if i.val = N - 1 then 1 else 0)

theorem liftM_def (N n : ℕ) :
    liftM N n = vecKronId N n (fun i ↦ if i.val = N - 1 then 1 else 0) := rfl

theorem liftM_apply (N n : ℕ) (i : Fin N) (a b : Fin n) :
    liftM N n (i, a) b = if a = b then (if i.val = N - 1 then 1 else 0) else 0 := rfl

/-- Lifted control input matrix `\mathcal{B} = M B \in \mathbb{R}^{Nn \times m}`. -/
def scriptB (N : ℕ) {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (DiscIdx N n) (Fin m) ℝ :=
  liftM N n * B

theorem scriptB_def (N : ℕ) {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    scriptB N B = liftM N n * B := rfl

/-- Lifted disturbance input matrix `\mathcal{B}_w = M B_w \in \mathbb{R}^{Nn \times r}`. -/
def scriptBw (N : ℕ) {n r : ℕ} (Bw : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (DiscIdx N n) (Fin r) ℝ :=
  liftM N n * Bw

theorem scriptBw_def (N : ℕ) {n r : ℕ} (Bw : Matrix (Fin n) (Fin r) ℝ) :
    scriptBw N Bw = liftM N n * Bw := rfl

/-- Lifted state penalty matrix `\tilde{Q} = M Q M^T \in \mathbb{R}^{Nn \times Nn}`. -/
def tildeQ (N : ℕ) {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  liftM N n * Q * (liftM N n)ᵀ

theorem tildeQ_def (N : ℕ) {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    tildeQ N Q = liftM N n * Q * (liftM N n)ᵀ := rfl

/-- Closed-loop feedback output matrix `\tilde{C}(K, c) = K_d N_d(c)^T + K_o N_o^T`. -/
noncomputable def tildeC {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) : Matrix (Fin m) (DiscIdx N n) ℝ :=
  gainInter T K * (ndMat N n c)ᵀ + gainIntra T K * (noMat N n)ᵀ

theorem tildeC_def {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    tildeC (N := N) T K c =
      gainInter T K * (ndMat N n c)ᵀ + gainIntra T K * (noMat N n)ᵀ := rfl

theorem tildeC_add_left {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (K₁ K₂ : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    tildeC (N := N) T (K₁ + K₂) c = tildeC (N := N) T K₁ c + tildeC (N := N) T K₂ c := by
  rw [tildeC_def, tildeC_def, tildeC_def]
  simp only [gainInter_def, gainIntra_def, Matrix.add_hadamard, Matrix.add_mul]
  abel

theorem tildeC_add_smul {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (K dK : Matrix (Fin m) (Fin n) ℝ) (t c : ℝ) :
    tildeC (N := N) T (K + t • dK) c =
      tildeC (N := N) T K c + t • tildeC (N := N) T dK c := by
  have hKd : gainInter T (K + t • dK) = gainInter T K + t • gainInter T dK := by
    ext i j
    simp [gainInter_def, Matrix.hadamard_apply]
    ring
  have hKo : gainIntra T (K + t • dK) = gainIntra T K + t • gainIntra T dK := by
    ext i j
    simp [gainIntra_def, Matrix.hadamard_apply]
    ring
  rw [tildeC_def, tildeC_def, tildeC_def, hKd, hKo]
  simp only [Matrix.add_mul, Matrix.smul_mul, smul_add]
  abel

/-- Closed-loop extended state matrix
`A_{cl}(K, \tau_o, c) = \tilde{A}(\tau_o) - \mathcal{B} \tilde{C}(K, c)`. -/
noncomputable def closedLoopMat {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  tildeA N plant.A tauO - scriptB N plant.B * tildeC T K c

theorem closedLoopMat_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    closedLoopMat (N := N) plant T K tauO c =
      tildeA N plant.A tauO - scriptB N plant.B * tildeC T K c := rfl

theorem closedLoopMat_add_smul {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K dK : Matrix (Fin m) (Fin n) ℝ) (tauO t c : ℝ) :
    closedLoopMat (N := N) plant T (K + t • dK) tauO c =
      closedLoopMat (N := N) plant T K tauO c +
        t • (-(scriptB N plant.B * tildeC (N := N) T dK c)) := by
  rw [closedLoopMat_def, closedLoopMat_def, tildeC_add_smul]
  simp only [Matrix.mul_add, Matrix.mul_smul, smul_neg]
  abel

theorem closedLoopMat_eq_split {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    closedLoopMat (N := N) plant T K tauO c =
      tildeA N plant.A tauO - scriptB N plant.B * gainIntra T K * (noMat N n)ᵀ -
        scriptB N plant.B * gainInter T K * (ndMat N n c)ᵀ := by
  simp only [closedLoopMat, tildeC, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Agreement of `closedLoopMat` at `\tau_o ≠ 0` with the inverse-delay expression using
`1 / \tau_o` and `\tilde{A}(\tau_o) = \frac{1}{\tau_o} \Lambda + \bar{A}`. -/
theorem closedLoopMat_eq_lemma1 {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) {tauO : ℝ} (htau : tauO ≠ 0) (c : ℝ) :
    closedLoopMat (N := N) plant T K tauO c =
      (1 / tauO) • lambdaMat N n + barA N plant.A - scriptB N plant.B * tildeC T K c := by
  rw [closedLoopMat, tildeA_eq_inv_mul_lambda_add_barA hN plant.A htau]

/-- Entrywise characterization of `A_{cl}(K, \tau_o, \tau_d / \tau_o)`: at the last block row
`i = N - 1`, the `(N - 1, j)` block equals `-l_N(-\tau_d) B K_d + A` for `j = N - 1`,
`-l_1(-\tau_d) B K_d - B K_o` for `j = 0`, and `-l_j(-\tau_d) B K_d` for interior nodes. -/
theorem closedLoopMat_eq_piecewise {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) {tauO : ℝ} (htau : tauO ≠ 0) (tauD : ℝ)
    (i j : Fin N) (a b : Fin n) :
    closedLoopMat (N := N) plant T K tauO (tauD / tauO) (i, a) (j, b) =
      if i.val + 1 < N then
        (Polynomial.derivative (chebLagrangePoly N tauO j)).eval (chebNode N tauO i) *
          (if a = b then 1 else 0)
      else
        -((chebLagrangePoly N tauO j).eval (-tauD)) * (plant.B * gainInter T K) a b +
          (if j.val = N - 1 then plant.A a b else 0) -
          (if j = 0 then (plant.B * gainIntra T K) a b else 0) := by
  have hi_ne_or : i.val + 1 < N ∨ i.val = N - 1 := by
    have := i.isLt
    omega
  have hnd : ndMat N n (tauD / tauO) =
      vecKronId N n (fun q ↦ (chebLagrangePoly N tauO q).eval (-tauD)) :=
    ndMat_eq_chebLagrange hN htau tauD
  simp only [closedLoopMat, Matrix.sub_apply, scriptB, tildeC, Matrix.mul_add, Matrix.mul_assoc]
  rw [hnd]
  have hmul : ∀ (X : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) (v : Fin N → ℝ),
      (liftM N n * (X * (Y * (vecKronId N n v)ᵀ))) (i, a) (j, b) =
        (if i.val = N - 1 then (1 : ℝ) else 0) * v j * ((X * Y) a b) := by
    intro X Y v
    rw [← Matrix.mul_assoc X Y]
    rw [Matrix.mul_apply]
    have hR : ∀ p : Fin n, ((X * Y) * (vecKronId N n v)ᵀ) p (j, b) = (X * Y) p b * v j := by
      intro p
      rw [Matrix.mul_apply]
      simp [vecKronId_apply]
    simp_rw [hR, liftM, vecKronId_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mul_comm ((X * Y) a b) (v j), ← mul_assoc]
  have h1 := hmul plant.B (gainInter T K)
    (fun q ↦ (chebLagrangePoly N tauO q).eval (-tauD))
  have h2 := hmul plant.B (gainIntra T K) (fun q ↦ if q = 0 then 1 else 0)
  simp only [noMat]
  change tildeA N plant.A tauO (i, a) (j, b) -
      ((liftM N n * (plant.B * (gainInter T K *
          (vecKronId N n fun q ↦ (chebLagrangePoly N tauO q).eval (-tauD))ᵀ))) (i, a) (j, b) +
       (liftM N n * (plant.B * (gainIntra T K *
          (vecKronId N n fun q ↦ if q = 0 then (1 : ℝ) else 0)ᵀ))) (i, a) (j, b)) = _
  rw [h1, h2]
  simp only [tildeA, Matrix.of_apply]
  rcases hi_ne_or with hi_lt | hi_eq
  · have hlt : i.val ≠ N - 1 := by omega
    simp only [hi_lt, ↓reduceIte, hlt, zero_mul]
    ring
  · have hi_nlt : ¬ (i.val + 1 < N) := by omega
    have hNlt : ¬ (N - 1 + 1 < N) := by omega
    simp only [hi_eq, hNlt, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
    by_cases hj : j = 0
    · simp [hj]; ring
    · simp [hj]; ring

end DiscretizationMatrices

end Papers.arxiv_2102_02403
