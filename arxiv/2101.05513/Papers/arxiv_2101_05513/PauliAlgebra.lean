module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pauli Algebra and QAOA Matrix Exponentials (`arXiv:2101.05513`)

This module develops the multi-qubit Pauli operator identities and matrix exponential calculus
used in Appendix B (`\label{sec:proofqaoa2formula}`) of `arXiv:2101.05513`:

* Single-qubit Pauli product, commutation, and Hermiticity identities (`sigmaX`, `sigmaY`,
  `sigmaZ`).
* Closed-form matrix exponentials of involutions (`exp_smul_involution`, `exp_I_mul_involution`,
  `exp_neg_I_mul_involution`) and Heisenberg conjugation by commuting or anticommuting
  involutions.
* Subset mixing and $ZZ$-exponentials `xExpProd` and `zzExpProd`, problem-Hamiltonian conjugation
  reduction `exp_problem_conj_eq_zzExpProd`, and the mixing conjugation expansion
  `exp_mixing_conj_zzOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section BasicPauli

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pauli-$X$ and Pauli-$Z$ on distinct vertices commute. -/
theorem sigmaX_mul_sigmaZ_of_ne {u v : V} (h : u ≠ v) :
    sigmaX u * sigmaZ v = sigmaZ v * sigmaX u :=
  (sigmaZ_mul_sigmaX_of_ne h.symm).symm

/-- Pauli-$Y$ squares to the identity. -/
@[simp] theorem sigmaY_mul_self (v : V) : sigmaY v * sigmaY v = 1 := by
  rw [sigmaY_eq, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sigmaZ v), sigmaZ_mul_sigmaX_self, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, ← Matrix.mul_assoc (sigmaX v), ← Matrix.mul_assoc (sigmaX v), sigmaX_mul_self,
    one_mul, sigmaZ_mul_self]

/-- Pauli-$Y$ is Hermitian. -/
theorem sigmaY_isHermitian (v : V) : (sigmaY v).IsHermitian := by
  rw [sigmaY_eq, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_mul,
    (sigmaZ_isHermitian v).eq, (sigmaX_isHermitian v).eq, Complex.star_def, Complex.conj_I,
    sigmaZ_mul_sigmaX_self, smul_neg, neg_smul, neg_neg]

/-- $\sigma_v^x \sigma_v^y = i \sigma_v^z$. -/
theorem sigmaX_mul_sigmaY_self (v : V) : sigmaX v * sigmaY v = Complex.I • sigmaZ v := by
  rw [sigmaY_eq, mul_smul_comm, ← Matrix.mul_assoc, sigmaX_mul_self, one_mul]

/-- $\sigma_v^y \sigma_v^x = -i \sigma_v^z$. -/
theorem sigmaY_mul_sigmaX_self (v : V) : sigmaY v * sigmaX v = (-Complex.I) • sigmaZ v := by
  rw [sigmaY_eq, smul_mul_assoc, Matrix.mul_assoc, sigmaZ_mul_sigmaX_self, Matrix.mul_neg,
    ← Matrix.mul_assoc, sigmaX_mul_self, one_mul, smul_neg, neg_smul]

/-- $\sigma_v^y \sigma_v^z = i \sigma_v^x$. -/
theorem sigmaY_mul_sigmaZ_self (v : V) : sigmaY v * sigmaZ v = Complex.I • sigmaX v := by
  rw [sigmaY_eq, smul_mul_assoc, Matrix.mul_assoc, sigmaZ_mul_self, mul_one]

/-- $\sigma_v^z \sigma_v^y = -i \sigma_v^x$. -/
theorem sigmaZ_mul_sigmaY_self (v : V) : sigmaZ v * sigmaY v = (-Complex.I) • sigmaX v := by
  rw [sigmaY_eq, mul_smul_comm, ← Matrix.mul_assoc, sigmaZ_mul_sigmaX_self, Matrix.neg_mul,
    Matrix.mul_assoc, sigmaZ_mul_self, mul_one, smul_neg, neg_smul]

/-- $\sigma_v^z \sigma_v^x = i \sigma_v^y$. -/
theorem sigmaZ_mul_sigmaX_eq_I_smul_sigmaY (v : V) :
    sigmaZ v * sigmaX v = Complex.I • sigmaY v := by
  rw [sigmaY_eq, smul_smul, Complex.I_mul_I, neg_one_smul, sigmaZ_mul_sigmaX_self]

/-- $\sigma_v^x \sigma_v^z = -i \sigma_v^y$. -/
theorem sigmaX_mul_sigmaZ_eq_neg_I_smul_sigmaY (v : V) :
    sigmaX v * sigmaZ v = (-Complex.I) • sigmaY v := by
  rw [sigmaY_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- $\sigma_u^x$ and $\sigma_v^y$ commute when $u \neq v$. -/
theorem sigmaX_mul_sigmaY_of_ne {u v : V} (h : u ≠ v) :
    sigmaX u * sigmaY v = sigmaY v * sigmaX u := by
  rw [sigmaY_eq, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, sigmaX_comm u v,
    Matrix.mul_assoc, sigmaX_mul_sigmaZ_of_ne h, ← Matrix.mul_assoc]

/-- $\sigma_u^z$ and $\sigma_v^y$ commute when $u \neq v$. -/
theorem sigmaZ_mul_sigmaY_of_ne {u v : V} (h : u ≠ v) :
    sigmaZ u * sigmaY v = sigmaY v * sigmaZ u := by
  rw [sigmaY_eq, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, sigmaZ_mul_sigmaX_of_ne h,
    Matrix.mul_assoc, sigmaZ_comm u v, ← Matrix.mul_assoc]

/-- $\sigma_u^y$ and $\sigma_v^y$ commute when $u \neq v$. -/
theorem sigmaY_comm_of_ne {u v : V} (h : u ≠ v) :
    sigmaY u * sigmaY v = sigmaY v * sigmaY u := by
  rw [sigmaY_eq, sigmaY_eq, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  calc
    sigmaX u * sigmaZ u * (sigmaX v * sigmaZ v)
        = sigmaX u * (sigmaZ u * sigmaX v) * sigmaZ v := by simp only [Matrix.mul_assoc]
    _ = sigmaX u * (sigmaX v * sigmaZ u) * sigmaZ v := by rw [sigmaZ_mul_sigmaX_of_ne h]
    _ = (sigmaX u * sigmaX v) * (sigmaZ u * sigmaZ v) := by simp only [Matrix.mul_assoc]
    _ = (sigmaX v * sigmaX u) * (sigmaZ v * sigmaZ u) := by rw [sigmaX_comm u v, sigmaZ_comm u v]
    _ = sigmaX v * (sigmaX u * sigmaZ v) * sigmaZ u := by simp only [Matrix.mul_assoc]
    _ = sigmaX v * (sigmaZ v * sigmaX u) * sigmaZ u := by rw [sigmaX_mul_sigmaZ_of_ne h]
    _ = sigmaX v * sigmaZ v * (sigmaX u * sigmaZ u) := by simp only [Matrix.mul_assoc]

/-- The mixing Hamiltonian $J = \sum_v \sigma_v^x$ is Hermitian. -/
theorem mixingHamiltonian_isHermitian : (mixingHamiltonian V).IsHermitian := by
  rw [mixingHamiltonian_eq, Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (sigmaX_isHermitian v).eq

/-- The edge cut operator $C_{uv}$ is Hermitian. -/
theorem edgeCutOp_isHermitian (u v : V) : (edgeCutOp u v).IsHermitian := by
  rw [edgeCutOp_eq, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_mul, (sigmaZ_isHermitian v).eq, (sigmaZ_isHermitian u).eq, sigmaZ_comm v u]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf]

/-- The problem Hamiltonian $C = \sum_{e \in E(G)} C_e$ is Hermitian. -/
theorem problemHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (problemHamiltonian G).IsHermitian := by
  rw [problemHamiltonian_eq, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeCutOpSym2_mk]
    exact (edgeCutOp_isHermitian u v).eq

/-- The two-qubit operator $\sigma_u^z \sigma_v^z$. -/
def zzOp (u v : V) : Matrix (V → Bool) (V → Bool) ℂ := sigmaZ u * sigmaZ v

/-- Symmetry of `zzOp`. -/
theorem zzOp_comm (u v : V) : zzOp u v = zzOp v u := sigmaZ_comm u v

/-- Two-qubit $Z_u Z_v$ operator on an unordered edge `e : Sym2 V`. -/
def zzOpSym2 (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨zzOp, zzOp_comm⟩ e

@[simp] theorem zzOpSym2_mk (u v : V) : zzOpSym2 s(u, v) = sigmaZ u * sigmaZ v := by rfl

/-- `sigmaZ u * sigmaZ v` squares to `1`. -/
@[simp] theorem sigmaZ_mul_sigmaZ_mul_self (u v : V) :
    (sigmaZ u * sigmaZ v) * (sigmaZ u * sigmaZ v) = 1 := by
  calc
    sigmaZ u * sigmaZ v * (sigmaZ u * sigmaZ v)
        = sigmaZ u * (sigmaZ v * sigmaZ u) * sigmaZ v := by simp only [Matrix.mul_assoc]
    _ = sigmaZ u * (sigmaZ u * sigmaZ v) * sigmaZ v := by rw [sigmaZ_comm v u]
    _ = (sigmaZ u * sigmaZ u) * (sigmaZ v * sigmaZ v) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [sigmaZ_mul_self, sigmaZ_mul_self, one_mul]

/-- Any two `zzOpSym2` operators commute. -/
theorem zzOpSym2_comm (e₁ e₂ : Sym2 V) : Commute (zzOpSym2 e₁) (zzOpSym2 e₂) := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      change (sigmaZ u₁ * sigmaZ v₁) * (sigmaZ u₂ * sigmaZ v₂) =
        (sigmaZ u₂ * sigmaZ v₂) * (sigmaZ u₁ * sigmaZ v₁)
      calc
        sigmaZ u₁ * sigmaZ v₁ * (sigmaZ u₂ * sigmaZ v₂)
            = sigmaZ u₁ * (sigmaZ v₁ * sigmaZ u₂) * sigmaZ v₂ := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u₁ * (sigmaZ u₂ * sigmaZ v₁) * sigmaZ v₂ := by rw [sigmaZ_comm v₁ u₂]
        _ = (sigmaZ u₁ * sigmaZ u₂) * (sigmaZ v₁ * sigmaZ v₂) := by simp only [Matrix.mul_assoc]
        _ = (sigmaZ u₂ * sigmaZ u₁) * (sigmaZ v₂ * sigmaZ v₁) := by
              rw [sigmaZ_comm u₁ u₂, sigmaZ_comm v₁ v₂]
        _ = sigmaZ u₂ * (sigmaZ u₁ * sigmaZ v₂) * sigmaZ v₁ := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u₂ * (sigmaZ v₂ * sigmaZ u₁) * sigmaZ v₁ := by rw [sigmaZ_comm u₁ v₂]
        _ = sigmaZ u₂ * sigmaZ v₂ * (sigmaZ u₁ * sigmaZ v₁) := by simp only [Matrix.mul_assoc]

/-- `zzOpSym2 e` squares to `1`. -/
@[simp] theorem zzOpSym2_mul_self (e : Sym2 V) : zzOpSym2 e * zzOpSym2 e = 1 := by
  induction e using Sym2.ind with
  | _ u v => exact sigmaZ_mul_sigmaZ_mul_self u v

end BasicPauli

section MatrixExponentials

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Closed-form matrix exponential of an involution: for $P^2 = 1$ and $a \in \mathbb{C}$,
$\exp(a P) = \frac{e^a + e^{-a}}{2} I + \frac{e^a - e^{-a}}{2} P$. -/
theorem exp_smul_involution {P : Matrix m m ℂ} (hP : P * P = 1) (a : ℂ) :
    NormedSpace.exp (a • P) =
      ((Complex.exp a + Complex.exp (-a)) / 2) • (1 : Matrix m m ℂ) +
        ((Complex.exp a - Complex.exp (-a)) / 2) • P := by
  let ePlus : Matrix m m ℂ := ((1 / 2 : ℂ)) • ((1 : Matrix m m ℂ) + P)
  let eMinus : Matrix m m ℂ := ((1 / 2 : ℂ)) • ((1 : Matrix m m ℂ) - P)
  have hep : ePlus * ePlus = ePlus := by
    simp only [ePlus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hP]
    have h1 : (1 : Matrix m m ℂ) + P + (P + 1) = (2 : ℂ) • ((1 : Matrix m m ℂ) + P) := by
      rw [smul_add, two_smul, two_smul]; abel
    rw [h1, smul_smul]; congr 1; ring
  have hem : eMinus * eMinus = eMinus := by
    simp only [eMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hP]
    have h1 : (1 : Matrix m m ℂ) - P - (P - 1) = (2 : ℂ) • ((1 : Matrix m m ℂ) - P) := by
      rw [smul_sub, two_smul, two_smul]; abel
    rw [h1, smul_smul]; congr 1; ring
  have hepm : ePlus * eMinus = 0 := by
    simp only [ePlus, eMinus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hP]
    have h0 : (1 : Matrix m m ℂ) + P - (P + 1) = 0 := by abel
    rw [h0, smul_zero]
  have hemp : eMinus * ePlus = 0 := by
    simp only [ePlus, eMinus, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hP]
    have h0 : (1 : Matrix m m ℂ) - P + (P - 1) = 0 := by abel
    rw [h0, smul_zero]
  have hsum : ePlus + eMinus = 1 := by
    simp only [ePlus, eMinus, ← smul_add]
    have h1 : (1 : Matrix m m ℂ) + P + (1 - P) = (2 : ℂ) • (1 : Matrix m m ℂ) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]; norm_num
  let φ : ℂ × ℂ →+* Matrix m m ℂ :=
    { toFun := fun z ↦ z.1 • ePlus + z.2 • eMinus
      map_one' := by simp [hsum]
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
          hep, hem, hepm, hemp, smul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hcont : Continuous φ := by
    change Continuous fun z : ℂ × ℂ ↦ z.1 • ePlus + z.2 • eMinus
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hphi : ∀ u v : ℂ, φ (u, v) = ((u + v) / 2) • (1 : Matrix m m ℂ) + ((u - v) / 2) • P := by
    intro u v
    change u • ePlus + v • eMinus = _
    simp only [ePlus, eMinus, smul_smul, smul_add, smul_sub]
    have h1 : (u * (1 / 2)) • (1 : Matrix m m ℂ) + (u * (1 / 2)) • P +
        ((v * (1 / 2)) • (1 : Matrix m m ℂ) - (v * (1 / 2)) • P) =
        (u * (1 / 2) + v * (1 / 2)) • (1 : Matrix m m ℂ) +
        (u * (1 / 2) - v * (1 / 2)) • P := by
      rw [add_smul, sub_smul]; abel
    rw [h1]
    congr 1 <;> congr 1 <;> ring
  have harg : φ (a, -a) = a • P := by
    rw [hphi]
    have hc1 : (a + -a) / 2 = (0 : ℂ) := by ring
    have hc2 : (a - -a) / 2 = a := by ring
    rw [hc1, hc2, zero_smul, zero_add]
  have hmap : φ (NormedSpace.exp (a, -a)) = NormedSpace.exp (φ (a, -a)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp φ hcont (a, -a)
  rw [← harg, ← hmap]
  have hexp_pair : NormedSpace.exp (a, -a) = (Complex.exp a, Complex.exp (-a)) := by
    ext
    · rw [Prod.fst_exp, Complex.exp_eq_exp_ℂ]
    · rw [Prod.snd_exp, Complex.exp_eq_exp_ℂ]
  rw [hexp_pair, hphi]

/-- Euler's formula for an involution matrix $P^2 = 1$:
$\exp(i \theta P) = \cos(\theta) I + i \sin(\theta) P$. -/
theorem exp_I_mul_involution {P : Matrix m m ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      (Real.cos θ : ℂ) • (1 : Matrix m m ℂ) + (Complex.I * (Real.sin θ : ℂ)) • P := by
  rw [exp_smul_involution hP]
  have hcos : (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) / 2 =
      (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (θ : ℂ), neg_mul]
  have hsin : (Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ))) / 2 =
      Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (θ : ℂ), neg_mul]
    calc
      (Complex.exp (↑θ * Complex.I) - Complex.exp (-(↑θ * Complex.I))) / 2
          = (Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) * (-1) / 2 := by ring
      _ = (Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) *
            (Complex.I * Complex.I) / 2 := by rw [Complex.I_mul_I]
      _ = Complex.I * ((Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) *
            Complex.I / 2) := by ring
  rw [hcos, hsin]

/-- Negative-angle Euler's formula for an involution $P^2 = 1$:
$\exp(-i \theta P) = \cos(\theta) I - i \sin(\theta) P$. -/
theorem exp_neg_I_mul_involution {P : Matrix m m ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P) =
      (Real.cos θ : ℂ) • (1 : Matrix m m ℂ) - (Complex.I * (Real.sin θ : ℂ)) • P := by
  have h := exp_I_mul_involution hP (-θ)
  have heq : (-Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [heq, h, Real.cos_neg, Real.sin_neg]
  push_cast
  rw [mul_neg, neg_smul, ← sub_eq_add_neg]

/-- $\exp(A) \exp(-A) = 1$ for any complex matrix `A`. -/
theorem exp_mul_exp_neg (A : Matrix m m ℂ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- $\exp(-A) \exp(A) = 1$ for any complex matrix `A`. -/
theorem exp_neg_mul_exp (A : Matrix m m ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel,
    NormedSpace.exp_zero]

/-- Adjoint of $\exp(-i \theta H)$ for Hermitian $H$ is $\exp(i \theta H)$. -/
theorem conjTranspose_exp_neg_I_smul {H : Matrix m m ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq, Complex.star_def,
    map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-- Conjugation by $\exp(A)$ fixes every matrix commuting with $A$. -/
theorem exp_conj_of_commute {A M : Matrix m m ℂ} (h : Commute A M) :
    NormedSpace.exp A * M * NormedSpace.exp (-A) = M := by
  have hc : Commute (NormedSpace.exp A) M := by
    open scoped Matrix.Norms.Operator in exact h.exp_left
  rw [hc.eq, Matrix.mul_assoc, exp_mul_exp_neg, mul_one]

/-- Commutation of an anticommuting matrix past $\exp(i \theta P)$ flips the sign of $\theta$. -/
theorem mul_exp_I_of_anticommute {P M : Matrix m m ℂ} (hP : P * P = 1)
    (hPM : P * M = -(M * P)) (θ : ℝ) :
    M * NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P) * M := by
  rw [exp_I_mul_involution hP, exp_neg_I_mul_involution hP, mul_add, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hMP : M * P = -(P * M) := by rw [hPM, neg_neg]
  rw [hMP, smul_neg, sub_eq_add_neg]

/-- Conjugation by $\exp(i \theta P)$ of an anticommuting matrix $M$ yields
$\exp(2 i \theta P) M$. -/
theorem exp_conj_of_anticommute {P M : Matrix m m ℂ} (hP : P * P = 1)
    (hPM : P * M = -(M * P)) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) * M *
        NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P) =
      NormedSpace.exp ((Complex.I * ((2 * θ : ℝ) : ℂ)) • P) * M := by
  have h1 : M * NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P) =
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) * M := by
    have h := mul_exp_I_of_anticommute hP hPM (-θ)
    have he1 : Complex.I * ((-θ : ℝ) : ℂ) = -Complex.I * (θ : ℂ) := by push_cast; ring
    have he2 : -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by push_cast; ring
    simpa only [he1, he2] using h
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  have hscalar : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hscalar]

end MatrixExponentials

section QAOAExponentials

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subset mixing exponential $\exp(i \beta \sum_{v \in S} \sigma_v^x)$. -/
def xExpProd (S : Finset V) (β : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((Complex.I * (β : ℂ)) • ∑ v ∈ S, sigmaX v)

/-- Expansion of `xExpProd`. -/
theorem xExpProd_eq (S : Finset V) (β : ℝ) :
    xExpProd S β = NormedSpace.exp ((Complex.I * (β : ℂ)) • ∑ v ∈ S, sigmaX v) := by rfl

/-- Subset $ZZ$-exponential $\exp(-i \theta \sum_{e \in E} Z_e)$. -/
def zzExpProd (E : Finset (Sym2 V)) (θ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • ∑ e ∈ E, zzOpSym2 e)

@[simp] theorem xExpProd_empty (β : ℝ) : xExpProd (∅ : Finset V) β = 1 := by
  simp [xExpProd, NormedSpace.exp_zero]

@[simp] theorem zzExpProd_empty (θ : ℝ) : zzExpProd (∅ : Finset (Sym2 V)) θ = 1 := by
  simp [zzExpProd, NormedSpace.exp_zero]

theorem xExpProd_singleton (v : V) (β : ℝ) :
    xExpProd ({v} : Finset V) β = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) := by
  simp [xExpProd]

theorem zzExpProd_singleton (e : Sym2 V) (θ : ℝ) :
    zzExpProd ({e} : Finset (Sym2 V)) θ =
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • zzOpSym2 e) := by
  simp [zzExpProd]

theorem xExpProd_univ (β : ℝ) :
    xExpProd (Finset.univ : Finset V) β =
      NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
  rw [xExpProd, mixingHamiltonian_eq]

theorem xExpProd_univ_neg (β : ℝ) :
    xExpProd (Finset.univ : Finset V) (-β) =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
  rw [xExpProd, mixingHamiltonian_eq]
  congr 2; push_cast; ring

private lemma commute_sum_sigmaX (S T : Finset V) (a b : ℂ) :
    Commute (a • ∑ v ∈ S, sigmaX v) (b • ∑ w ∈ T, sigmaX w) := by
  refine (Commute.sum_left S _ _ fun v _ ↦ Commute.sum_right T _ _ fun w _ ↦
    sigmaX_comm v w).smul_left a |>.smul_right b

private lemma commute_sum_zzOpSym2 (E₁ E₂ : Finset (Sym2 V)) (a b : ℂ) :
    Commute (a • ∑ e ∈ E₁, zzOpSym2 e) (b • ∑ e' ∈ E₂, zzOpSym2 e') := by
  refine (Commute.sum_left E₁ _ _ fun e _ ↦ Commute.sum_right E₂ _ _ fun e' _ ↦
    zzOpSym2_comm e e').smul_left a |>.smul_right b

theorem xExpProd_union {S T : Finset V} (h : Disjoint S T) (β : ℝ) :
    xExpProd (S ∪ T) β = xExpProd S β * xExpProd T β := by
  unfold xExpProd
  rw [Finset.sum_union h, smul_add, Matrix.exp_add_of_commute _ _ (commute_sum_sigmaX S T _ _)]

theorem xExpProd_insert {v : V} {S : Finset V} (hv : v ∉ S) (β : ℝ) :
    xExpProd (insert v S) β =
      NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * xExpProd S β := by
  rw [← Finset.singleton_union, xExpProd_union (Finset.disjoint_singleton_left.mpr hv),
    xExpProd_singleton]

theorem xExpProd_comm (S T : Finset V) (β₁ β₂ : ℝ) :
    Commute (xExpProd S β₁) (xExpProd T β₂) := by
  open scoped Matrix.Norms.Operator in
  exact (commute_sum_sigmaX S T _ _).exp

theorem xExpProd_mul_neg (S : Finset V) (β : ℝ) :
    xExpProd S β * xExpProd S (-β) = 1 := by
  unfold xExpProd
  have h : (Complex.I * ((-β : ℝ) : ℂ)) • ∑ v ∈ S, sigmaX v =
      -((Complex.I * (β : ℂ)) • ∑ v ∈ S, sigmaX v) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  rw [h, exp_mul_exp_neg]

theorem zzExpProd_union {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) (θ : ℝ) :
    zzExpProd (E₁ ∪ E₂) θ = zzExpProd E₁ θ * zzExpProd E₂ θ := by
  unfold zzExpProd
  rw [Finset.sum_union h, smul_add,
    Matrix.exp_add_of_commute _ _ (commute_sum_zzOpSym2 E₁ E₂ _ _)]

theorem zzExpProd_insert {e : Sym2 V} {E : Finset (Sym2 V)} (he : e ∉ E) (θ : ℝ) :
    zzExpProd (insert e E) θ =
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • zzOpSym2 e) * zzExpProd E θ := by
  rw [← Finset.singleton_union, zzExpProd_union (Finset.disjoint_singleton_left.mpr he),
    zzExpProd_singleton]

theorem zzExpProd_comm (E₁ E₂ : Finset (Sym2 V)) (θ₁ θ₂ : ℝ) :
    Commute (zzExpProd E₁ θ₁) (zzExpProd E₂ θ₂) := by
  open scoped Matrix.Norms.Operator in
  exact (commute_sum_zzOpSym2 E₁ E₂ _ _).exp

theorem zzExpProd_mul_neg (E : Finset (Sym2 V)) (θ : ℝ) :
    zzExpProd E θ * zzExpProd E (-θ) = 1 := by
  unfold zzExpProd
  have h : (-Complex.I * ((-θ : ℝ) : ℂ)) • ∑ e ∈ E, zzOpSym2 e =
      -((-Complex.I * (θ : ℂ)) • ∑ e ∈ E, zzOpSym2 e) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  rw [h, exp_mul_exp_neg]

/-- Every single-qubit Pauli-$Z$ operator commutes with `zzExpProd E θ`. -/
theorem commute_sigmaZ_zzExpProd (j : V) (E : Finset (Sym2 V)) (θ : ℝ) :
    Commute (sigmaZ j) (zzExpProd E θ) := by
  unfold zzExpProd
  open scoped Matrix.Norms.Operator in
  refine ((Commute.sum_right _ _ _ fun e _ ↦ ?_).smul_right _).exp_right
  induction e using Sym2.ind with
  | _ a b =>
    change sigmaZ j * (sigmaZ a * sigmaZ b) = (sigmaZ a * sigmaZ b) * sigmaZ j
    calc
      sigmaZ j * (sigmaZ a * sigmaZ b) = (sigmaZ j * sigmaZ a) * sigmaZ b := by
        simp only [Matrix.mul_assoc]
      _ = (sigmaZ a * sigmaZ j) * sigmaZ b := by rw [sigmaZ_comm j a]
      _ = sigmaZ a * (sigmaZ j * sigmaZ b) := by simp only [Matrix.mul_assoc]
      _ = sigmaZ a * (sigmaZ b * sigmaZ j) := by rw [sigmaZ_comm j b]
      _ = (sigmaZ a * sigmaZ b) * sigmaZ j := by simp only [Matrix.mul_assoc]

/-- Conjugation by `zzExpProd E θ` fixes any matrix commuting with all `zzOpSym2 e` (`e ∈ E`). -/
theorem zzExpProd_conj_of_commute {E : Finset (Sym2 V)} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (h : ∀ e ∈ E, Commute (zzOpSym2 e) M) (θ : ℝ) :
    zzExpProd E θ * M * zzExpProd E (-θ) = M := by
  have hc : Commute (zzExpProd E θ) M := by
    unfold zzExpProd
    open scoped Matrix.Norms.Operator in
    exact ((Commute.sum_left E _ _ h).smul_left _).exp_left
  rw [hc.eq, Matrix.mul_assoc, zzExpProd_mul_neg, mul_one]

/-- Conjugation by `xExpProd S β` fixes any matrix commuting with all `sigmaX v` (`v ∈ S`). -/
theorem xExpProd_conj_of_commute {S : Finset V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (h : ∀ v ∈ S, Commute (sigmaX v) M) (β : ℝ) :
    xExpProd S β * M * xExpProd S (-β) = M := by
  have hc : Commute (xExpProd S β) M := by
    unfold xExpProd
    open scoped Matrix.Norms.Operator in
    exact ((Commute.sum_left S _ _ h).smul_left _).exp_left
  rw [hc.eq, Matrix.mul_assoc, xExpProd_mul_neg, mul_one]

/-- Conjugation by $\exp(i \gamma C)$ equals conjugation by $\exp(-i (\gamma/2) \sum_{e \in E} Z_e)$
because the scalar identity parts of $C_e = \frac{1}{2}(I - Z_e)$ cancel. -/
theorem exp_problem_conj_eq_zzExpProd (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    NormedSpace.exp ((Complex.I * (γ : ℂ)) • problemHamiltonian G) * M *
        NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G) =
      zzExpProd G.edgeFinset (γ / 2) * M * zzExpProd G.edgeFinset (-(γ / 2)) := by
  have hC : problemHamiltonian G =
      (((G.edgeFinset.card : ℂ) / 2) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) +
        ((-(1 / 2 : ℂ)) • ∑ e ∈ G.edgeFinset, zzOpSym2 e) := by
    rw [problemHamiltonian_eq]
    have hterm : ∀ e : Sym2 V, edgeCutOpSym2 e =
        ((1 / 2 : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) +
          ((-(1 / 2 : ℂ)) • zzOpSym2 e) := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgeCutOpSym2_mk, zzOpSym2_mk, edgeCutOp_eq, smul_sub, neg_smul,
          ← sub_eq_add_neg]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2; ring
  let α : ℂ := Complex.I * (γ : ℂ) * ((G.edgeFinset.card : ℂ) / 2)
  have h1 : (Complex.I * (γ : ℂ)) • problemHamiltonian G =
      α • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • ∑ e ∈ G.edgeFinset, zzOpSym2 e) := by
    rw [hC, smul_add, smul_smul, smul_smul]
    congr 2; push_cast; ring
  have h2 : (-Complex.I * (γ : ℂ)) • problemHamiltonian G =
      (-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • ∑ e ∈ G.edgeFinset, zzOpSym2 e) := by
    rw [hC, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; simp only [α]; ring
    · congr 1; push_cast; ring
  have hcomm1 : Commute (α • (1 : Matrix (V → Bool) (V → Bool) ℂ))
      ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • ∑ e ∈ G.edgeFinset, zzOpSym2 e) :=
    (Commute.one_left _).smul_left _
  have hcomm2 : Commute ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ))
      ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • ∑ e ∈ G.edgeFinset, zzOpSym2 e) :=
    (Commute.one_left _).smul_left _
  have hcommM : Commute (NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ))) M := by
    open scoped Matrix.Norms.Operator in
    exact ((Commute.one_left M).smul_left α).exp_left
  have hcommZ : Commute (NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)))
      (zzExpProd G.edgeFinset (γ / 2)) := by
    open scoped Matrix.Norms.Operator in
    exact ((Commute.one_left _).smul_left α).exp_left
  have hcancel : NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
      NormedSpace.exp ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) = 1 := by
    rw [neg_smul, exp_mul_exp_neg]
  rw [h1, h2, Matrix.exp_add_of_commute _ _ hcomm1, Matrix.exp_add_of_commute _ _ hcomm2]
  change (NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
      zzExpProd G.edgeFinset (γ / 2)) * M *
      (NormedSpace.exp ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
        zzExpProd G.edgeFinset (-(γ / 2))) = _
  calc
    (NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
        zzExpProd G.edgeFinset (γ / 2)) * M *
        (NormedSpace.exp ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
          zzExpProd G.edgeFinset (-(γ / 2)))
        = zzExpProd G.edgeFinset (γ / 2) *
            (NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)) * M) *
            (NormedSpace.exp ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
              zzExpProd G.edgeFinset (-(γ / 2))) := by
            rw [hcommZ.eq]; simp only [Matrix.mul_assoc]
    _ = zzExpProd G.edgeFinset (γ / 2) * M *
          ((NormedSpace.exp (α • (1 : Matrix (V → Bool) (V → Bool) ℂ)) *
            NormedSpace.exp ((-α) • (1 : Matrix (V → Bool) (V → Bool) ℂ))) *
            zzExpProd G.edgeFinset (-(γ / 2))) := by
          rw [hcommM.eq]; simp only [Matrix.mul_assoc]
    _ = zzExpProd G.edgeFinset (γ / 2) * M * zzExpProd G.edgeFinset (-(γ / 2)) := by
          rw [hcancel, one_mul]

/-- Adjoint of `qaoaStage G γ β`. -/
theorem conjTranspose_qaoaStage (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : ℝ) :
    (qaoaStage G γ β)ᴴ =
      NormedSpace.exp ((Complex.I * (γ : ℂ)) • problemHamiltonian G) *
        NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
  rw [qaoaStage_eq, conjTranspose_mul,
    conjTranspose_exp_neg_I_smul (problemHamiltonian_isHermitian G),
    conjTranspose_exp_neg_I_smul mixingHamiltonian_isHermitian]

/-- Single-qubit mixing conjugation of $\sigma_v^z$:
$e^{i\beta \sigma_v^x} \sigma_v^z e^{-i\beta \sigma_v^x} =
\cos(2\beta)\sigma_v^z + \sin(2\beta)\sigma_v^y$. -/
theorem exp_sigmaX_conj_sigmaZ (v : V) (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * sigmaZ v *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX v) =
      (Real.cos (2 * β) : ℂ) • sigmaZ v + (Real.sin (2 * β) : ℂ) • sigmaY v := by
  have hanti : sigmaX v * sigmaZ v = -(sigmaZ v * sigmaX v) := by
    rw [sigmaZ_mul_sigmaX_self, neg_neg]
  rw [exp_conj_of_anticommute (sigmaX_mul_self v) hanti β,
    exp_I_mul_involution (sigmaX_mul_self v) (2 * β), add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, sigmaX_mul_sigmaZ_eq_neg_I_smul_sigmaY, smul_smul]
  congr 2
  calc
    Complex.I * (Real.sin (2 * β) : ℂ) * -Complex.I
        = -(Complex.I * Complex.I) * Real.sin (2 * β) := by ring
    _ = (Real.sin (2 * β) : ℂ) := by rw [Complex.I_mul_I]; ring

/-- Mixing-Hamiltonian conjugation of $\sigma_v^z$:
$e^{i\beta J} \sigma_v^z e^{-i\beta J} = \cos(2\beta)\sigma_v^z + \sin(2\beta)\sigma_v^y$. -/
theorem exp_mixing_conj_sigmaZ (v : V) (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * sigmaZ v *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) =
      (Real.cos (2 * β) : ℂ) • sigmaZ v + (Real.sin (2 * β) : ℂ) • sigmaY v := by
  rw [← xExpProd_univ, ← xExpProd_univ_neg]
  have huniv : (Finset.univ : Finset V) = insert v (Finset.univ.erase v) :=
    (Finset.insert_erase (Finset.mem_univ v)).symm
  have hnotmem : v ∉ (Finset.univ.erase v : Finset V) := Finset.notMem_erase v _
  rw [huniv, xExpProd_insert hnotmem β, xExpProd_insert hnotmem (-β)]
  have hcomm : Commute (xExpProd (Finset.univ.erase v) β) (sigmaZ v) := by
    open scoped Matrix.Norms.Operator in
    refine ((Commute.sum_left _ _ _ fun w hw ↦ ?_).smul_left _).exp_left
    exact sigmaX_mul_sigmaZ_of_ne (Finset.ne_of_mem_erase hw)
  have hcommE : Commute (xExpProd (Finset.univ.erase v) β)
      (NormedSpace.exp ((Complex.I * ((-β : ℝ) : ℂ)) • sigmaX v)) := by
    rw [← xExpProd_singleton]
    exact xExpProd_comm _ _ _ _
  have hneg : (Complex.I * ((-β : ℝ) : ℂ)) = -Complex.I * (β : ℂ) := by push_cast; ring
  calc
    NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * xExpProd (Finset.univ.erase v) β *
        sigmaZ v *
        (NormedSpace.exp ((Complex.I * ((-β : ℝ) : ℂ)) • sigmaX v) *
          xExpProd (Finset.univ.erase v) (-β))
        = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) *
            (xExpProd (Finset.univ.erase v) β * sigmaZ v) *
            NormedSpace.exp ((Complex.I * ((-β : ℝ) : ℂ)) • sigmaX v) *
            xExpProd (Finset.univ.erase v) (-β) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * sigmaZ v *
          (xExpProd (Finset.univ.erase v) β *
            NormedSpace.exp ((Complex.I * ((-β : ℝ) : ℂ)) • sigmaX v)) *
          xExpProd (Finset.univ.erase v) (-β) := by
          rw [hcomm.eq]; simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * sigmaZ v *
          NormedSpace.exp ((Complex.I * ((-β : ℝ) : ℂ)) • sigmaX v) *
          (xExpProd (Finset.univ.erase v) β * xExpProd (Finset.univ.erase v) (-β)) := by
          rw [hcommE.eq]; simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX v) * sigmaZ v *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX v) := by
          rw [xExpProd_mul_neg, mul_one, hneg]
    _ = (Real.cos (2 * β) : ℂ) • sigmaZ v + (Real.sin (2 * β) : ℂ) • sigmaY v :=
          exp_sigmaX_conj_sigmaZ v β

/-- Mixing-Hamiltonian conjugation of $\sigma_u^z \sigma_v^z$ (Appendix B, `main.tex:195-197`):
$e^{i\beta J} \sigma_u^z \sigma_v^z e^{-i\beta J} =
c^2 \sigma_u^z \sigma_v^z + c s (\sigma_u^y \sigma_v^z + \sigma_u^z \sigma_v^y) +
s^2 \sigma_u^y \sigma_v^y$. -/
theorem exp_mixing_conj_zzOp (u v : V) (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * (sigmaZ u * sigmaZ v) *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) =
      ((Real.cos (2 * β) : ℂ) ^ 2) • (sigmaZ u * sigmaZ v) +
        ((Real.cos (2 * β) : ℂ) * (Real.sin (2 * β) : ℂ)) •
          (sigmaY u * sigmaZ v + sigmaZ u * sigmaY v) +
        ((Real.sin (2 * β) : ℂ) ^ 2) • (sigmaY u * sigmaY v) := by
  have hneg : (-Complex.I * (β : ℂ)) • mixingHamiltonian V =
      -((Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
    rw [← neg_smul]; congr 1; ring
  have hprod :
      NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * (sigmaZ u * sigmaZ v) *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) =
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * sigmaZ u *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V)) *
          (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * sigmaZ v *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V)) := by
    calc
      NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * (sigmaZ u * sigmaZ v) *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V)
          = NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * sigmaZ u * 1 *
              sigmaZ v * NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
              simp only [Matrix.mul_assoc, mul_one]
      _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * sigmaZ u *
            (NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) *
              NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V)) *
            sigmaZ v * NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) := by
            rw [hneg, exp_neg_mul_exp]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hprod, exp_mixing_conj_sigmaZ u β, exp_mixing_conj_sigmaZ v β]
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add, sq]
  rw [mul_comm (Real.sin (2 * β) : ℂ) (Real.cos (2 * β) : ℂ)]
  abel

end QAOAExponentials

end Papers.arxiv_2101_05513
