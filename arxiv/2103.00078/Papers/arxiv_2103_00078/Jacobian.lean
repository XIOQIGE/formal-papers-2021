module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.MooreMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2103_00078.DegreeAndPolarization

/-!
# Boolean Jacobian Matrices, Quadratic Linear Parts, and QAM Representation

Formalizes Section 3.1–3.3 of `arXiv:2103.00078`
(`ArXiv_final_2.tex`):
the Boolean Jacobian matrix $J_F(x)$, the polynomial Jacobian matrix $J_P$, their coincidence for
the algebraic normal form $P_F^{\mathrm{ANF}}$ together with the polynomial chain rule and non-ANF
failure examples, the linear part $J_{\mathrm{lin}} F(x)$ for quadratic functions, the derivative
identity $J_{\mathrm{lin}} F(x) \cdot a = \Delta_x \Delta_a F(0) = J_{\mathrm{lin}} F(a) \cdot x$,
the kernel property $J_{\mathrm{lin}} F(a) \cdot a = 0$, the quadratic EA chain rule together with
a counterexample when the inner affine permutation has a nonzero translation term, and the
quadratic APN matrix (QAM) correspondence $H = M^T C_P M$ via `Matrix.mooreMatrix`.

## Main declarations

* `Papers.arxiv_2103_00078.jacobianMat`, `Papers.arxiv_2103_00078.polyJacobian`:
  Boolean Jacobian $J_F(x)$ and polynomial Jacobian $J_P$.
* `Papers.arxiv_2103_00078.pderiv_isMultilinearPoly`,
  `Papers.arxiv_2103_00078.jacobianMat_eq_map_polyJacobian_anf`,
  `Papers.arxiv_2103_00078.anfPoly_jacobianMat_eq_polyJacobian`,
  `Papers.arxiv_2103_00078.polyJacobian_ea_comp`,
  `Papers.arxiv_2103_00078.exists_not_eval_pderiv_eq_deriv`,
  `Papers.arxiv_2103_00078.polyChainRule_example`,
  `Papers.arxiv_2103_00078.booleanChainRule_counterexample`:
  ANF Jacobian correspondence, multivariate polynomial chain rule, and the non-ANF/Boolean
  chain-rule counterexamples.
* `Papers.arxiv_2103_00078.linJacobian`,
  `Papers.arxiv_2103_00078.linJacobian_apply_eq_polarizedDeriv`,
  `Papers.arxiv_2103_00078.linJacobian_apply_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.linJacobian_mulVec_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.linJacobian_mulVec_comm_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.linJacobian_mulVec_self_of_vecBoolDeg_le_two`: the linear part
  $J_{\mathrm{lin}} F(x)$, its quadratic ANF coefficient formula, derivative evaluation, symmetry,
  and self-annihilation.
* `Papers.arxiv_2103_00078.linJacobian_ea_eq`,
  `Papers.arxiv_2103_00078.not_linJacobian_ea_apply_eq`: repaired EA-equivalence chain rule
  $J_{\mathrm{lin}} G(x) = A_0 J_{\mathrm{lin}} F(B_0 x) B_0$ and compiling counterexample for the
  uncorrected $B(x)$ formula when $B(0) \neq 0$.
* `Papers.arxiv_2103_00078.sqRingHom`, `Papers.arxiv_2103_00078.frobPowHom`,
  `Papers.arxiv_2103_00078.qamMooreMatrix`, `Papers.arxiv_2103_00078.quadHomogUnivariatePoly`,
  `Papers.arxiv_2103_00078.quadHomogVecFun`, `Papers.arxiv_2103_00078.qamCoeffMat`,
  `Papers.arxiv_2103_00078.qamMatrix`,
  `Papers.arxiv_2103_00078.vecBoolDeg_quadHomogVecFun_le_two`,
  `Papers.arxiv_2103_00078.vecMul_basis_linJacobian_eq_qamMatrix`: QAM construction and its
  identity relating $(\alpha_1, \dots, \alpha_n) J_{\mathrm{lin}} F(x)$ and $x H$.

## Source correspondence

* Section 3.1 (``, ``,
  ``, lines 682–762) of
  `ArXiv_final_2.tex`.
* Section 3.2–3.3 (``, polynomial vs Boolean chain-rule example at
  lines 813–863, quadratic Jacobian definition at lines 885–955, ``,
  ``, ``, ``,
  ``, lines 765–1158).

## Formalization notes

* `prop:chain_rule_for_jacqueline` (Section 3.2, lines 1029–1042) states
  $J_{\mathrm{lin}} G(x) = A_0 J_{\mathrm{lin}} F(B(x)) B_0$. When $B(0) \neq 0$, the constant
  shift $B(0)$ does not vanish from $J_{\mathrm{lin}} F(B(x))$, whereas the true identity uses
  the linear part $B_0 x$: $J_{\mathrm{lin}} G(x) = A_0 J_{\mathrm{lin}} F(B_0 x) B_0$
  (`Papers.arxiv_2103_00078.linJacobian_ea_eq`, disproof in
  `Papers.arxiv_2103_00078.not_linJacobian_ea_apply_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset Matrix MvPolynomial BooleanFunction
open scoped BigOperators

section BooleanAndPolyJacobian

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The Boolean Jacobian matrix $J_F(x)$ of $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$, whose
$(i, j)$-entry is $\Delta_{e_j} F_i(x) = F_i(x + e_j) + F_i(x)$. -/
def jacobianMat {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ derivVec F (Pi.single j 1) x i

lemma jacobianMat_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) :
    jacobianMat F x = Matrix.of fun i j ↦ derivVec F (Pi.single j 1) x i :=
  rfl

@[simp, grind =]
lemma jacobianMat_apply {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    jacobianMat F x i j = derivVec F (Pi.single j 1) x i :=
  rfl

/-- The formal polynomial Jacobian matrix $J_P$ of an $m$-tuple of polynomials
$P \in \mathbb{F}_2[X_1, \dots, X_n]^m$, whose $(i, j)$-entry is $\partial P_i / \partial X_j$. -/
noncomputable def polyJacobian {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) (ZMod 2)) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (P i)

lemma polyJacobian_def {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2)) :
    polyJacobian P = Matrix.of fun i j ↦ MvPolynomial.pderiv j (P i) :=
  rfl

@[simp, grind =]
lemma polyJacobian_apply {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2))
    (i : Fin m) (j : Fin n) :
    polyJacobian P i j = MvPolynomial.pderiv j (P i) :=
  rfl

/-- Formal partial derivatives preserve multilinearity over $\mathbb{F}_2$. -/
theorem pderiv_isMultilinearPoly {n : ℕ} {p : MvPolynomial (Fin n) (ZMod 2)}
    (hp : IsMultilinearPoly p) (j : Fin n) :
    IsMultilinearPoly (MvPolynomial.pderiv j p) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm_coeff : p.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hle := hp (m + Finsupp.single j 1) (MvPolynomial.mem_support_iff.mpr hm_coeff) i
  rw [Finsupp.add_apply] at hle
  omega

private lemma pderiv_prod_X_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    MvPolynomial.pderiv j (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars ?_
  intro hvars
  have hsub := MvPolynomial.vars_prod (s := S)
    (f := fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) hvars
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨i, hiS, hi⟩
  rw [MvPolynomial.vars_X, Finset.mem_singleton] at hi
  exact hj (hi ▸ hiS)

private lemma eval_pderiv_prod_X {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → ZMod 2) :
    MvPolynomial.eval x
        (MvPolynomial.pderiv j (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)))) =
      (∏ i ∈ S, (x + (Pi.single j 1 : Fin n → ZMod 2)) i) + (∏ i ∈ S, x i) := by
  classical
  let ej : Fin n → ZMod 2 := Pi.single j 1
  change _ = (∏ i ∈ S, (x + ej) i) + (∏ i ∈ S, x i)
  by_cases hj : j ∈ S
  · have hS : ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) =
        MvPolynomial.X j * ∏ i ∈ S.erase j, MvPolynomial.X i :=
      (Finset.mul_prod_erase S (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) hj).symm
    have hp_zero : MvPolynomial.pderiv j (∏ i ∈ S.erase j,
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) = 0 :=
      pderiv_prod_X_of_notMem (Finset.notMem_erase j S)
    rw [hS, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, hp_zero, mul_zero,
      add_zero, map_prod]
    have h1 : ∏ i ∈ S, (x + ej) i = (x j + 1) * ∏ i ∈ S.erase j, (x + ej) i := by
      rw [← Finset.mul_prod_erase S (fun i ↦ (x + ej) i) hj, Pi.add_apply]
      simp [ej]
    have h2 : ∏ i ∈ S, x i = x j * ∏ i ∈ S.erase j, x i := by
      rw [← Finset.mul_prod_erase S x hj]
    have hsame : ∏ i ∈ S.erase j, (x + ej) i = ∏ i ∈ S.erase j, x i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Pi.add_apply]
      simp [ej, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h1, h2, hsame]
    have hprod_eval : (∏ i ∈ S.erase j, MvPolynomial.eval x (MvPolynomial.X i)) =
        ∏ i ∈ S.erase j, x i := Finset.prod_congr rfl fun i _ ↦ MvPolynomial.eval_X i
    rw [hprod_eval]
    have hcancel : (x j + 1) * (∏ i ∈ S.erase j, x i) + x j * (∏ i ∈ S.erase j, x i) =
        ∏ i ∈ S.erase j, x i := by
      calc
        (x j + 1) * (∏ i ∈ S.erase j, x i) + x j * (∏ i ∈ S.erase j, x i)
          = (x j + x j) * (∏ i ∈ S.erase j, x i) + ∏ i ∈ S.erase j, x i := by ring
        _ = ∏ i ∈ S.erase j, x i := by rw [add_self_zmod2, zero_mul, zero_add]
    exact hcancel.symm
  · have hp_zero : MvPolynomial.pderiv j (∏ i ∈ S,
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) = 0 :=
      pderiv_prod_X_of_notMem hj
    rw [hp_zero, map_zero]
    have hsame : ∏ i ∈ S, (x + ej) i = ∏ i ∈ S, x i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Pi.add_apply]
      simp [ej, Pi.single_eq_of_ne hne]
    rw [hsame, add_self_zmod2]

/-- Evaluating the formal partial derivative $\partial P / \partial X_j$ of a multilinear
polynomial $P$ over $\mathbb{F}_2$ agrees with the discrete derivative
$P(x + e_j) + P(x)$. -/
theorem eval_pderiv_eq_deriv_of_isMultilinearPoly {n : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : IsMultilinearPoly p)
    (j : Fin n) (x : Fin n → ZMod 2) :
    MvPolynomial.eval x (MvPolynomial.pderiv j p) =
      MvPolynomial.eval (x + Pi.single j 1) p + MvPolynomial.eval x p := by
  let f : (Fin n → ZMod 2) → ZMod 2 := fun y ↦ MvPolynomial.eval y p
  let ej : Fin n → ZMod 2 := Pi.single j 1
  have hanf : anfPoly f = p := anfPoly_eval_eq_self hp
  calc
    MvPolynomial.eval x (MvPolynomial.pderiv j p)
      = MvPolynomial.eval x (MvPolynomial.pderiv j (anfPoly f)) := by rw [hanf]
    _ = ∑ S : Finset (Fin n), anfCoeff f S * MvPolynomial.eval x
          (MvPolynomial.pderiv j (∏ i ∈ S, MvPolynomial.X i)) := by
        rw [anfPoly_def, map_sum, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
    _ = ∑ S : Finset (Fin n), anfCoeff f S * ((∏ i ∈ S, (x + ej) i) + (∏ i ∈ S, x i)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [eval_pderiv_prod_X]
    _ = (∑ S : Finset (Fin n), anfCoeff f S * ∏ i ∈ S, (x + ej) i) +
          (∑ S : Finset (Fin n), anfCoeff f S * ∏ i ∈ S, x i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ mul_add _ _ _
    _ = MvPolynomial.eval (x + ej) (anfPoly f) + MvPolynomial.eval x (anfPoly f) := by
        rw [anfPoly_def, map_sum, map_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun S _ ↦ ?_
        · rw [map_mul, MvPolynomial.eval_C, map_prod]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.eval_X i).symm
        · rw [map_mul, MvPolynomial.eval_C, map_prod]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.eval_X i).symm
    _ = MvPolynomial.eval (x + ej) p + MvPolynomial.eval x p := by rw [hanf]

/-- The Boolean Jacobian matrix $J_F(x)$ equals the formal polynomial Jacobian of
$P_F^{\mathrm{ANF}}$ evaluated at $x$. -/
theorem jacobianMat_eq_map_polyJacobian_anf {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (x : Fin n → ZMod 2) :
    jacobianMat F x =
      (polyJacobian fun i ↦ anfPoly fun y ↦ F y i).map (MvPolynomial.eval x) := by
  ext i j
  rw [jacobianMat_apply, Matrix.map_apply, polyJacobian_apply, derivVec_apply,
    eval_pderiv_eq_deriv_of_isMultilinearPoly (isMultilinearPoly_anfPoly _) j x,
    eval_anfPoly, eval_anfPoly, Pi.add_apply]

/-- Coordinatewise polynomial equality: the ANF polynomial of each entry $(J_F(\cdot))_{i,j}$ equals
the formal partial derivative $\partial (P_F^{\mathrm{ANF}})_i / \partial X_j$. -/
theorem anfPoly_jacobianMat_eq_polyJacobian {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (i : Fin m) (j : Fin n) :
    anfPoly (fun x ↦ jacobianMat F x i j) =
      polyJacobian (fun k ↦ anfPoly fun y ↦ F y k) i j := by
  refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) ?_ fun x ↦ ?_
  · rw [polyJacobian_apply]
    exact pderiv_isMultilinearPoly (isMultilinearPoly_anfPoly _) j
  · rw [eval_anfPoly]
    have h := congrFun (congrFun (jacobianMat_eq_map_polyJacobian_anf F x) i) j
    simpa using h

/-- Non-ANF warning: for $P(X_0) = X_0^2 \in \mathbb{F}_2[X_0]$, the formal derivative
$\partial P / \partial X_0 = 0$ vanishes identically while the discrete derivative at $0$ is $1$. -/
theorem exists_not_eval_pderiv_eq_deriv :
    ∃ (p : MvPolynomial (Fin 1) (ZMod 2)) (x : Fin 1 → ZMod 2),
      MvPolynomial.eval x (MvPolynomial.pderiv 0 p) ≠
        MvPolynomial.eval (x + Pi.single 0 1) p + MvPolynomial.eval x p := by
  refine ⟨MvPolynomial.X 0 ^ 2, 0, ?_⟩
  have h2 : ((2 : ℕ) : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    rw [← map_natCast (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2)) 2,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
  have hp : MvPolynomial.pderiv (0 : Fin 1)
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    rw [MvPolynomial.pderiv_pow, h2, zero_mul, zero_mul]
  rw [hp, map_zero]
  simp only [zero_add, map_pow, MvPolynomial.eval_X, Pi.single_eq_same, Pi.zero_apply]
  decide

private lemma pderiv_aeval {k n : ℕ} {R : Type*} [CommRing R]
    (L : Fin k → MvPolynomial (Fin n) R) (j : Fin n) (Q : MvPolynomial (Fin k) R) :
    MvPolynomial.pderiv j (MvPolynomial.aeval L Q) =
      ∑ r : Fin k,
        MvPolynomial.aeval L (MvPolynomial.pderiv r Q) * MvPolynomial.pderiv j (L r) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, add_mul]
    have hlin : (∑ r : Fin k, MvPolynomial.aeval L (MvPolynomial.pderiv r p) *
          MvPolynomial.pderiv j (L r)) * L s +
        MvPolynomial.aeval L p * MvPolynomial.pderiv j (L s) =
      ∑ r : Fin k,
        (MvPolynomial.aeval L (MvPolynomial.pderiv r p) * L s * MvPolynomial.pderiv j (L r) +
          MvPolynomial.aeval L p *
            MvPolynomial.aeval L
              (MvPolynomial.pderiv r (MvPolynomial.X s : MvPolynomial (Fin k) R)) *
            MvPolynomial.pderiv j (L r)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · symm
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs
          rw [MvPolynomial.pderiv_X_of_ne hrs.symm, map_zero, mul_zero, zero_mul]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
    exact hlin

/-- Polynomial vector representing an affine map $B : \mathbb{F}_2^n \to \mathbb{F}_2^k$ in
$\mathbb{F}_2[X_0, \dots, X_{n-1}]^k$. -/
noncomputable def affineMapPolyVec {n k : ℕ}
    (B : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin k → ZMod 2)) :
    Fin k → MvPolynomial (Fin n) (ZMod 2) :=
  fun r ↦ (∑ s : Fin n, MvPolynomial.C (affineMapLinearMat B r s) * MvPolynomial.X s) +
    MvPolynomial.C (B 0 r)

lemma eval_affineMapPolyVec {n k : ℕ}
    (B : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin k → ZMod 2)) (x : Fin n → ZMod 2) (r : Fin k) :
    MvPolynomial.eval x (affineMapPolyVec B r) = B x r := by
  simp only [affineMapPolyVec, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  have hBx := congrFun (affineMap_apply_eq_mulVec B x) r
  rw [hBx, Pi.add_apply, Matrix.mulVec, dotProduct]

lemma pderiv_affineMapPolyVec {n k : ℕ}
    (B : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin k → ZMod 2)) (j : Fin n) (r : Fin k) :
    MvPolynomial.pderiv j (affineMapPolyVec B r) = MvPolynomial.C (affineMapLinearMat B r j) := by
  classical
  simp only [affineMapPolyVec, map_add, MvPolynomial.pderiv_C, add_zero, map_sum,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro s _ hsj
    simp [hsj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
private lemma affineMapLinearMat_zero {n k : ℕ} :
    affineMapLinearMat (0 : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin k → ZMod 2)) = 0 := by
  ext i j
  rw [affineMapLinearMat_def]
  change ((0 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (Pi.single j 1)) i = 0
  simp

@[simp]
private lemma affineMapLinearMat_toAffineMap {n : ℕ}
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)) :
    affineMapLinearMat B.toAffineMap = affineLinearMat B :=
  rfl

/-- Polynomial chain rule for extended-affine composition of polynomial tuples:
for $P_G = A \circ P_F \circ B + C$,
$$J_{P_G} = A_0 \cdot (J_{P_F} \circ B) \cdot B_0 + C_0.$$ -/
theorem polyJacobian_ea_comp {n m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2))
    (P : Fin m → MvPolynomial (Fin n) (ZMod 2)) :
    let Q : Fin m → MvPolynomial (Fin n) (ZMod 2) := fun i ↦
      (∑ k : Fin m, MvPolynomial.C (affineLinearMat A i k) *
        MvPolynomial.aeval (affineMapPolyVec B.toAffineMap) (P k)) +
      MvPolynomial.C (A 0 i) + affineMapPolyVec C i
    polyJacobian Q =
      (affineLinearMat A).map (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) *
        (polyJacobian P).map (MvPolynomial.aeval (affineMapPolyVec B.toAffineMap)) *
        (affineLinearMat B).map (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) +
      (affineMapLinearMat C).map
        (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) := by
  intro Q
  refine Matrix.ext fun i j ↦ ?_
  rw [polyJacobian_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  dsimp only [Q]
  rw [map_add, map_add, map_sum, MvPolynomial.pderiv_C, add_zero,
    pderiv_affineMapPolyVec C j i]
  congr 1
  simp only [MvPolynomial.pderiv_C_mul, pderiv_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, polyJacobian_apply,
    pderiv_affineMapPolyVec B.toAffineMap j r, affineMapLinearMat_toAffineMap]
  ring

/-- Polynomial chain rule example: for $P_F(x_0, x_1) = x_0 x_1$ and
$B(x_0, x_1) = (x_0 + x_1, x_1)$, the polynomial composition $P_G = P_F \circ B$ satisfies
$(J_{P_G})(x) = (J_{P_F})(B(x)) \cdot B_0$ for every $x \in \mathbb{F}_2^2$. -/
theorem polyChainRule_example :
    let B : (Fin 2 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 2 → ZMod 2) :=
      (affineEquivOfMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0)
        (by decide : IsUnit (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0).det) 0)
    let P_F : Fin 1 → MvPolynomial (Fin 2) (ZMod 2) := fun _ ↦ MvPolynomial.X 0 * MvPolynomial.X 1
    let P_G : Fin 1 → MvPolynomial (Fin 2) (ZMod 2) :=
      fun _ ↦ MvPolynomial.aeval (affineMapPolyVec B.toAffineMap) (P_F 0)
    ∀ x : Fin 2 → ZMod 2,
      (polyJacobian P_G).map (MvPolynomial.eval x) =
        (polyJacobian P_F).map (MvPolynomial.eval (B x)) * affineLinearMat B := by
  intro B P_F P_G x
  let A₁ : (Fin 1 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 1 → ZMod 2) := 1
  let C₀ : (Fin 2 → ZMod 2) →ᵃ[ZMod 2] (Fin 1 → ZMod 2) := 0
  have hQ : P_G = fun i ↦
      (∑ k : Fin 1, MvPolynomial.C (affineLinearMat A₁ i k) *
        MvPolynomial.aeval (affineMapPolyVec B.toAffineMap) (P_F k)) +
      MvPolynomial.C (A₁ 0 i) + affineMapPolyVec C₀ i := by
    funext i
    simp [P_G, A₁, C₀, affineLinearMat_one, affineMapPolyVec, affineMapLinearMat_zero,
      Fin.eq_zero i]
  have hpoly := polyJacobian_ea_comp A₁ B C₀ P_F
  dsimp only at hpoly
  rw [← hQ] at hpoly
  have hmap_mul : ∀ {l m k : ℕ} (U : Matrix (Fin l) (Fin m) (MvPolynomial (Fin 2) (ZMod 2)))
      (V : Matrix (Fin m) (Fin k) (MvPolynomial (Fin 2) (ZMod 2))),
      (U * V).map (MvPolynomial.eval x) =
        U.map (MvPolynomial.eval x) * V.map (MvPolynomial.eval x) := fun U V ↦ by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap := congrArg (fun M ↦ M.map (MvPolynomial.eval x)) hpoly
  rw [Matrix.map_add (hf := (MvPolynomial.eval x).map_add), hmap_mul, hmap_mul] at hmap
  have hA : ((affineLinearMat A₁).map
      (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2))).map (MvPolynomial.eval x) =
      1 := by
    ext a b
    simp [A₁, affineLinearMat_one, Matrix.one_apply]
  have hB : ((affineLinearMat B).map
      (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2))).map (MvPolynomial.eval x) =
      affineLinearMat B := by
    ext a b
    simp
  have hC : ((affineMapLinearMat C₀).map
      (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2))).map (MvPolynomial.eval x) =
      0 := by
    ext a b
    simp [C₀, affineMapLinearMat_zero]
  have hP : ((polyJacobian P_F).map (MvPolynomial.aeval (affineMapPolyVec B.toAffineMap))).map
      (MvPolynomial.eval x) = (polyJacobian P_F).map (MvPolynomial.eval (B x)) := by
    ext a b
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    have hev : ∀ Q : MvPolynomial (Fin 2) (ZMod 2),
        MvPolynomial.eval x (MvPolynomial.aeval (affineMapPolyVec B.toAffineMap) Q) =
          MvPolynomial.eval (B x) Q := fun Q ↦ by
      apply MvPolynomial.induction_on Q
      · intro r; simp
      · intro p q hp hq
        rw [map_add, map_add, map_add, hp, hq]
      · intro p r hp
        rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp,
          eval_affineMapPolyVec B.toAffineMap x r]
        rfl
    exact hev _
  rw [hA, Matrix.one_mul, hB, hC, add_zero, hP] at hmap
  exact hmap

/-- Boolean chain-rule counterexample: the Boolean chain rule
$J_{F \circ B}(x) = J_F(B x) B_0$ fails for $F(x_0, x_1) = (x_0 x_1)$ and
$B(x_0, x_1) = (x_0 + x_1, x_1)$ at $x = 0$. -/
theorem booleanChainRule_counterexample :
    let F : (Fin 2 → ZMod 2) → (Fin 1 → ZMod 2) := fun x _ ↦ x 0 * x 1
    let B : (Fin 2 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 2 → ZMod 2) :=
      affineEquivOfMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0)
        (by decide : IsUnit (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0).det) 0
    jacobianMat (fun x ↦ F (B x)) 0 ≠ jacobianMat F (B 0) * affineLinearMat B := by
  intro F B heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [F, B, jacobianMat_apply, derivVec_apply, zero_add, affineEquivOfMatrix_apply,
    affineLinearMat_affineEquivOfMatrix, Matrix.mul_apply] at h01
  have h10 : ∀ x : Fin 2 → ZMod 2, (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0).mulVec x 0 = x 0 + x 1 := fun x ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h11 : ∀ x : Fin 2 → ZMod 2, (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (1 : ZMod 2) else if j = 1 then 1 else 0).mulVec x 1 = x 1 := fun x ↦ by
    simp [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_two] at h01
  simp only [Pi.add_apply, Pi.zero_apply, h10, h11] at h01
  simp [Matrix.of_apply] at h01

end BooleanAndPolyJacobian

section LinearPartOfJacobian

/-- The linear part $J_{\mathrm{lin}} F(x) := J_F(x) + J_F(0)$ of the Jacobian of $F$. -/
def linJacobian {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  jacobianMat F x + jacobianMat F 0

lemma linJacobian_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) :
    linJacobian F x = jacobianMat F x + jacobianMat F 0 :=
  rfl

@[simp, grind =]
lemma linJacobian_apply {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    linJacobian F x i j = derivVec F (Pi.single j 1) x i + derivVec F (Pi.single j 1) 0 i :=
  rfl

/-- Expresses $(J_{\mathrm{lin}} F(x))_{i,j}$ directly as the polarized second derivative
$(\Delta_x \Delta_{e_j} F(0))_i$. -/
lemma linJacobian_apply_eq_polarizedDeriv {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (x : Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    linJacobian F x i j = polarizedDeriv F x (Pi.single j 1) i := by
  rw [linJacobian_apply, polarizedDeriv_eq_derivVec_add, Pi.add_apply]

@[simp]
lemma linJacobian_zero {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    linJacobian F 0 = 0 := by
  ext i j
  rw [linJacobian_apply, add_self_zmod2, Matrix.zero_apply]

/-- For a quadratic function $F$, $x \mapsto J_{\mathrm{lin}} F(x)$ is additive. -/
lemma linJacobian_add_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x y : Fin n → ZMod 2) :
    linJacobian F (x + y) = linJacobian F x + linJacobian F y := by
  ext i j
  rw [Matrix.add_apply, linJacobian_apply_eq_polarizedDeriv, linJacobian_apply_eq_polarizedDeriv,
    linJacobian_apply_eq_polarizedDeriv, polarizedDeriv_add_left_of_vecBoolDeg_le_two hF,
    Pi.add_apply]

lemma linJacobian_smul {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (c : ZMod 2) (x : Fin n → ZMod 2) :
    linJacobian F (c • x) = c • linJacobian F x := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp

lemma linJacobian_eq_zero_of_vecBoolDeg_le_one {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 1)
    (x : Fin n → ZMod 2) :
    linJacobian F x = 0 := by
  ext i j
  rw [linJacobian_apply_eq_polarizedDeriv,
    polarizedDeriv_eq_zero_of_vecBoolDeg_le_one hF x (Pi.single j 1), Pi.zero_apply,
    Matrix.zero_apply]

/-- Quadratic ANF formula for entries of $J_{\mathrm{lin}} F(x)$:
$$J_{i,j}(x) = \sum_{k=1}^n (Q_{k,j}^i + Q_{j,k}^i) x_k.$$ -/
theorem linJacobian_apply_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x : Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    linJacobian F x i j = ∑ k : Fin n,
      ((if k < j then anfCoeff (fun y ↦ F y i) {k, j} else 0) +
        (if j < k then anfCoeff (fun y ↦ F y i) {j, k} else 0)) * x k := by
  let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let ej : Fin n → ZMod 2 := Pi.single j 1
  rw [linJacobian_apply_eq_polarizedDeriv, polarizedDeriv_bilinear_expansion hF]
  have hsingle : ∀ p : Fin n × Fin n,
      anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * ej p.2 + ej p.1 * x p.2) =
      (if p.2 = j then anfCoeff (fun y ↦ F y i) {p.1, p.2} * x p.1 else 0) +
        (if p.1 = j then anfCoeff (fun y ↦ F y i) {p.1, p.2} * x p.2 else 0) := fun p ↦ by
    by_cases hp2 : p.2 = j <;> by_cases hp1 : p.1 = j <;>
      simp [ej, hp1, hp2, mul_add]
  change (∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} *
      (x p.1 * ej p.2 + ej p.1 * x p.2)) = _
  rw [Finset.sum_congr rfl fun p _ ↦ hsingle p, Finset.sum_add_distrib]
  have hsum1 : (∑ p ∈ s, if p.2 = j then anfCoeff (fun y ↦ F y i) {p.1, p.2} * x p.1 else 0) =
      ∑ k : Fin n, (if k < j then anfCoeff (fun y ↦ F y i) {k, j} else 0) * x k := by
    rw [← Finset.sum_filter]
    symm
    have hite : ∀ k : Fin n,
        (if k ∈ Finset.univ.filter fun k : Fin n ↦ k < j then
          anfCoeff (fun y ↦ F y i) {k, j} * x k else 0) =
        (if k < j then anfCoeff (fun y ↦ F y i) {k, j} else 0) * x k := fun k ↦ by
      by_cases hkj : k < j <;> simp [hkj]
    rw [Finset.sum_congr rfl fun k _ ↦ (hite k).symm, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_bij (fun k _ ↦ (k, j)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun p hp ↦ ?_) (fun k _ ↦ rfl)
    · rw [Finset.mem_filter] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩, Prod.ext rfl hp.2.symm⟩
  have hsum2 : (∑ p ∈ s, if p.1 = j then anfCoeff (fun y ↦ F y i) {p.1, p.2} * x p.2 else 0) =
      ∑ k : Fin n, (if j < k then anfCoeff (fun y ↦ F y i) {j, k} else 0) * x k := by
    rw [← Finset.sum_filter]
    symm
    have hite : ∀ k : Fin n,
        (if k ∈ Finset.univ.filter fun k : Fin n ↦ j < k then
          anfCoeff (fun y ↦ F y i) {j, k} * x k else 0) =
        (if j < k then anfCoeff (fun y ↦ F y i) {j, k} else 0) * x k := fun k ↦ by
      by_cases hjk : j < k <;> simp [hjk]
    rw [Finset.sum_congr rfl fun k _ ↦ (hite k).symm, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_bij (fun k _ ↦ (j, k)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.snd h)
      (fun p hp ↦ ?_) (fun k _ ↦ rfl)
    · rw [Finset.mem_filter] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩, Prod.ext hp.2.symm rfl⟩
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ (add_mul _ _ _).symm

/-- Scalar derivative identity for quadratic functions:
$\Delta_a F_i(x) + \Delta_a F_i(0) = \sum_{j=1}^n a_j J_{i,j}(x)$. -/
theorem polarizedDeriv_eq_sum_linJacobian {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x a : Fin n → ZMod 2) (i : Fin m) :
    polarizedDeriv F x a i = ∑ j : Fin n, a j * linJacobian F x i j := by
  have ha : a = ∑ j : Fin n, a j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : polarizedDeriv F x a =
      ∑ j : Fin n, a j • polarizedDeriv F x (Pi.single j 1) := by
    let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun v ↦ polarizedDeriv F x v
        map_add' := polarizedDeriv_add_right_of_vecBoolDeg_le_two hF x
        map_smul' := fun c v ↦ by
          rcases zmod2_cases c with rfl | rfl
          · simp only [RingHom.id_apply, zero_smul]
            exact polarizedDeriv_zero_right F x
          · simp }
    change L a = ∑ j : Fin n, a j • L (Pi.single j 1)
    conv_lhs => rw [ha, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul L (a j) (Pi.single j 1)
  have hi := congrArg (· i) hlin
  rw [Finset.sum_apply] at hi
  rw [hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, linJacobian_apply_eq_polarizedDeriv]

/-- Matrix-vector evaluation of $J_{\mathrm{lin}} F(x)$ on $a$ computes the polarized derivative
$\Delta_x \Delta_a F(0) = \Delta_a F(x) + \Delta_a F(0)$. -/
theorem linJacobian_mulVec_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x a : Fin n → ZMod 2) :
    (linJacobian F x).mulVec a = polarizedDeriv F x a := by
  ext i
  rw [Matrix.mulVec, dotProduct, polarizedDeriv_eq_sum_linJacobian hF]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Symmetry of the bilinear evaluation $(x, a) \mapsto J_{\mathrm{lin}} F(x) \cdot a$:
$J_{\mathrm{lin}} F(x) \cdot a = J_{\mathrm{lin}} F(a) \cdot x$. -/
theorem linJacobian_mulVec_comm_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x a : Fin n → ZMod 2) :
    (linJacobian F x).mulVec a = (linJacobian F a).mulVec x := by
  rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF, linJacobian_mulVec_of_vecBoolDeg_le_two hF,
    polarizedDeriv_comm]

/-- Self-annihilation corollary: for every quadratic function $F$ and every $a \in \mathbb{F}_2^n$,
$J_{\mathrm{lin}} F(a) \cdot a = 0$. -/
theorem linJacobian_mulVec_self_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a : Fin n → ZMod 2) :
    (linJacobian F a).mulVec a = 0 := by
  rw [linJacobian_mulVec_of_vecBoolDeg_le_two hF, polarizedDeriv_self]

/-- Repaired quadratic EA-equivalence chain rule: if $G = A \circ F \circ B + C$ where
$F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ has degree $\le 2$, $A, B$ are affine permutations with
linear parts $A_0, B_0$, and $C$ is an affine map, then for all $x \in \mathbb{F}_2^n$,
$$J_{\mathrm{lin}} G(x) = A_0 \cdot J_{\mathrm{lin}} F(B_0 x) \cdot B_0.$$ -/
theorem linJacobian_ea_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2))
    (hG : G = fun x ↦ A (F (B x)) + C x)
    (x : Fin n → ZMod 2) :
    linJacobian G x =
      affineLinearMat A * linJacobian F ((affineLinearMat B).mulVec x) * affineLinearMat B := by
  have hG_deg : vecBoolDeg G ≤ 2 := by
    rw [vecBoolDeg_ea_le_two_iff ((isExtendedAffineEquiv_def _ _).mpr ⟨A, B, C, hG⟩)] at hF
    exact hF
  have hcol : ∀ a : Fin n → ZMod 2,
      (linJacobian G x).mulVec a =
        (affineLinearMat A * linJacobian F ((affineLinearMat B).mulVec x) *
          affineLinearMat B).mulVec a := fun a ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [linJacobian_mulVec_of_vecBoolDeg_le_two hG_deg,
      linJacobian_mulVec_of_vecBoolDeg_le_two hF]
    have hBx : B x = (affineLinearMat B).mulVec x + B 0 := affineEquiv_apply_eq_mulVec B x
    have hBa : B a = (affineLinearMat B).mulVec a + B 0 := affineEquiv_apply_eq_mulVec B a
    have hBxa : B (x + a) =
        (affineLinearMat B).mulVec x + (affineLinearMat B).mulVec a + B 0 := by
      rw [affineEquiv_apply_eq_mulVec B (x + a), Matrix.mulVec_add]
    have hFA : ∀ u v : Fin m → ZMod 2, A u + A v = A.linear u + A.linear v := fun u v ↦ by
      rw [AffineEquiv.apply_eq_linear_add A u, AffineEquiv.apply_eq_linear_add A v]
      abel_nf
      simp [two_smul, add_self_zmod2]
    have hquad_A : ∀ u₁ u₂ u₃ u₄ : Fin m → ZMod 2,
        (A u₁ + A u₂) + (A u₃ + A u₄) = A.linear (u₁ + u₂ + u₃ + u₄) := fun u₁ u₂ u₃ u₄ ↦ by
      rw [hFA u₁ u₂, hFA u₃ u₄, ← map_add, ← map_add, ← map_add]
      congr 1
      abel
    have hC_decomp : ∀ y : Fin n → ZMod 2, C y = C.linear y + C 0 := fun y ↦ congrFun C.decomp y
    have hC0 : (C (x + a) + C x) + (C a + C 0) = (0 : Fin m → ZMod 2) := by
      have hCx : C (x + a) + C x = C.linear a := by
        rw [hC_decomp (x + a), hC_decomp x, map_add]
        abel_nf
        simp [two_smul, add_self_zmod2]
      have hCa : C a + C 0 = C.linear a := by
        rw [hC_decomp a]
        abel_nf
        simp [two_smul, add_self_zmod2]
      rw [hCx, hCa, add_self_zmod2]
    have hpdG : polarizedDeriv G x a =
        A.linear (F (B (x + a)) + F (B x) + F (B a) + F (B 0)) := by
      calc
        polarizedDeriv G x a
          = (A (F (B (x + a))) + C (x + a)) + (A (F (B x)) + C x) +
              (A (F (B a)) + C a) + (A (F (B 0)) + C 0) := by
            simp [polarizedDeriv_apply, hG]
        _ = ((A (F (B (x + a))) + A (F (B x))) + (A (F (B a)) + A (F (B 0)))) +
              ((C (x + a) + C x) + (C a + C 0)) := by abel
        _ = A.linear (F (B (x + a)) + F (B x) + F (B a) + F (B 0)) := by
            rw [hquad_A, hC0, add_zero]
    have hpdF_shift : F (B (x + a)) + F (B x) + F (B a) + F (B 0) =
        polarizedDeriv F ((affineLinearMat B).mulVec x) ((affineLinearMat B).mulVec a) := by
      let u := (affineLinearMat B).mulVec x
      let v := (affineLinearMat B).mulVec a
      let b₀ := B 0
      have hu : u + v + b₀ = (u + b₀) + v := by abel
      have hv : b₀ + v = v + b₀ := add_comm b₀ v
      have hsplit : F (B (x + a)) + F (B x) + F (B a) + F (B 0) =
          polarizedDeriv F (u + b₀) v + polarizedDeriv F b₀ v := by
        rw [hBxa, hBx, hBa, hu, polarizedDeriv_apply, polarizedDeriv_apply]
        change (F ((u + b₀) + v) + F (u + b₀) + F (v + b₀) + F b₀) =
          (F ((u + b₀) + v) + F (u + b₀) + F v + F 0) + (F (b₀ + v) + F b₀ + F v + F 0)
        rw [hv]
        abel_nf
        simp [two_smul, add_self_zmod2]
      rw [hsplit, polarizedDeriv_add_left_of_vecBoolDeg_le_two hF u b₀ v, add_assoc,
        add_self_zmod2, add_zero]
    rw [hpdG, hpdF_shift, affineLinearMat_mulVec A]
  ext i j
  have hc := congrFun (hcol (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.col_apply] using hc

/-- Special case of the quadratic EA chain rule when $B$ is linear ($B(0) = 0$):
$J_{\mathrm{lin}} G(x) = A_0 \cdot J_{\mathrm{lin}} F(B x) \cdot B_0$. -/
theorem linJacobian_ea_eq_of_map_zero {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)) (hB0 : B 0 = 0)
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2))
    (hG : G = fun x ↦ A (F (B x)) + C x)
    (x : Fin n → ZMod 2) :
    linJacobian G x = affineLinearMat A * linJacobian F (B x) * affineLinearMat B := by
  have h := linJacobian_ea_eq hF A B C hG x
  rwa [affineEquiv_apply_eq_mulVec B x, hB0, add_zero]

private def quadApnFin2 (x : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun i ↦ if i = 0 then x 0 * x 1 else 0

private lemma vecBoolDeg_quadApnFin2 : vecBoolDeg quadApnFin2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [vecBoolDeg_le_iff]
    intro i
    fin_cases i
    · change boolDeg (fun x ↦ quadApnFin2 x 0) ≤ 2
      let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
      have hev : (fun x ↦ MvPolynomial.eval x P) = fun x ↦ quadApnFin2 x 0 := by
        ext x
        simp [P, quadApnFin2]
      rw [← hev]
      refine (boolDeg_eval_le P).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      simp [MvPolynomial.totalDegree_X]
    · change boolDeg (fun x ↦ quadApnFin2 x 1) ≤ 2
      have h0 : (fun x ↦ quadApnFin2 x 1) = (0 : (Fin 2 → ZMod 2) → ZMod 2) := by
        ext x
        simp [quadApnFin2]
      rw [h0, boolDeg_zero]
      exact Nat.zero_le 2
  · by_contra hlt
    have hle1 : vecBoolDeg quadApnFin2 ≤ 1 := by omega
    have hzero := polarizedDeriv_eq_zero_of_vecBoolDeg_le_one hle1
      (Pi.single 0 1) (Pi.single 1 1)
    have h0 := congrArg (· (0 : Fin 2)) hzero
    revert h0
    decide

private lemma isAlmostPerfectNonlinear_quadApnFin2 :
    IsAlmostPerfectNonlinear quadApnFin2 := by
  rw [isAlmostPerfectNonlinear_iff_ddtEntry_le_two (by decide : 1 ≤ 2)]
  decide

/-- Compiling counterexample showing that $J_{\mathrm{lin}} G(x) = A_0 J_{\mathrm{lin}} F(B(x)) B_0$
fails in general when $B(0) \neq 0$, even for a genuine $2$-bit quadratic APN function. -/
theorem not_linJacobian_ea_apply_eq :
    ∃ (F G : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2))
      (A B : (Fin 2 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 2 → ZMod 2))
      (C : (Fin 2 → ZMod 2) →ᵃ[ZMod 2] (Fin 2 → ZMod 2)),
      vecBoolDeg F = 2 ∧ IsAlmostPerfectNonlinear F ∧
        G = (fun x ↦ A (F (B x)) + C x) ∧
        ∃ x : Fin 2 → ZMod 2,
          linJacobian G x ≠ affineLinearMat A * linJacobian F (B x) * affineLinearMat B := by
  let B : (Fin 2 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 2 → ZMod 2) :=
    affineEquivOfMatrix 1 (by simp) (Pi.single 0 (1 : ZMod 2))
  let G : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun x ↦ quadApnFin2 (B x)
  refine ⟨quadApnFin2, G, 1, B, 0, vecBoolDeg_quadApnFin2,
    isAlmostPerfectNonlinear_quadApnFin2, ?_, 0, ?_⟩
  · ext x i
    simp [G]
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hB0 : B 0 = Pi.single (0 : Fin 2) (1 : ZMod 2) := by
      simp [B]
    have hBmat : affineLinearMat B = 1 := by
      simp [B]
    rw [linJacobian_zero, Matrix.zero_apply, affineLinearMat_one, Matrix.one_mul, hBmat,
      Matrix.mul_one, hB0] at h01
    revert h01
    decide

end LinearPartOfJacobian

section QuadraticAPNMatrix

private lemma two_eq_zero_of_algebra_zmod2 (K : Type*) [Ring K] [Algebra (ZMod 2) K] :
    (2 : K) = 0 := by
  rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) K), ← map_add,
    show (1 + 1 : ZMod 2) = 0 by decide, map_zero]

/-- Frobenius squaring endomorphism $x \mapsto x^2$ on any commutative ring over $\mathbb{F}_2$. -/
def sqRingHom (K : Type*) [CommRing K] [Algebra (ZMod 2) K] : K →+* K where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := by simp
  map_add' x y := by
    calc
      (x + y) ^ 2 = x ^ 2 + (2 : K) * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [two_eq_zero_of_algebra_zmod2, zero_mul, add_zero]

@[simp, grind =]
lemma sqRingHom_apply {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (x : K) :
    sqRingHom K x = x ^ 2 :=
  rfl

/-- $k$-th iterated Frobenius endomorphism $x \mapsto x^{2^k}$ over $\mathbb{F}_2$. -/
def frobPowRingHom (K : Type*) [CommRing K] [Algebra (ZMod 2) K] : ℕ → (K →+* K)
  | 0 => RingHom.id K
  | k + 1 => (sqRingHom K).comp (frobPowRingHom K k)

@[simp, grind =]
lemma frobPowRingHom_apply {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (k : ℕ) (x : K) :
    frobPowRingHom K k x = x ^ (2 ^ k) := by
  induction k with
  | zero => simp [frobPowRingHom]
  | succ k ih =>
    simp [frobPowRingHom, ih, pow_succ, pow_mul]

private lemma frobPowRingHom_add {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (k l : ℕ) :
    frobPowRingHom K (k + l) = (frobPowRingHom K k).comp (frobPowRingHom K l) := by
  ext x
  simp [pow_add, pow_mul, mul_comm (2 ^ k) (2 ^ l)]

/-- Monoid homomorphism `Multiplicative ℕ →* (K →+* K)` sending `ofAdd k` to Frobenius $x \mapsto
x^{2^k}$. -/
def frobPowHom (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    Multiplicative ℕ →* (K →+* K) where
  toFun g := frobPowRingHom K (Multiplicative.toAdd g)
  map_one' := rfl
  map_mul' g h := by
    change frobPowRingHom K (Multiplicative.toAdd g + Multiplicative.toAdd h) =
      (frobPowRingHom K (Multiplicative.toAdd g)).comp
        (frobPowRingHom K (Multiplicative.toAdd h))
    exact frobPowRingHom_add (Multiplicative.toAdd g) (Multiplicative.toAdd h)

@[simp, grind =]
lemma frobPowHom_apply {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (g : Multiplicative ℕ) (x : K) :
    frobPowHom K g x = x ^ (2 ^ Multiplicative.toAdd g) :=
  frobPowRingHom_apply (Multiplicative.toAdd g) x

/-- Moore matrix $M_{i, j} = \alpha_j^{2^i}$ associated to an $\mathbb{F}_2$-basis $\mathcal{B} =
(\alpha_0, \dots, \alpha_{n-1})$ of $K$, built directly from `Matrix.mooreMatrix`. -/
noncomputable def qamMooreMatrix {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) : Matrix (Fin n) (Fin n) K :=
  (Matrix.mooreMatrix (frobPowHom K) 𝒷).submatrix (fun i : Fin n ↦ Multiplicative.ofAdd i.1) id

@[simp, grind =]
lemma qamMooreMatrix_apply {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (i j : Fin n) :
    qamMooreMatrix 𝒷 i j = 𝒷 j ^ (2 ^ (i : ℕ)) := by
  simp [qamMooreMatrix, Matrix.mooreMatrix_apply]

/-- Quadratic homogeneous univariate polynomial $P(X) = \sum_{k < \ell} q_{k,\ell}
X^{2^k + 2^\ell} \in K[X]$. -/
noncomputable def quadHomogUnivariatePoly {n : ℕ} {K : Type*} [CommRing K]
    (q : Fin n → Fin n → K) : Polynomial K :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    Polynomial.C (q p.1 p.2) * Polynomial.X ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ))

lemma eval_quadHomogUnivariatePoly {n : ℕ} {K : Type*} [CommRing K]
    (q : Fin n → Fin n → K) (X : K) :
    Polynomial.eval X (quadHomogUnivariatePoly q) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        q p.1 p.2 * X ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ)) := by
  rw [quadHomogUnivariatePoly]
  change (Polynomial.evalRingHom X) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change Polynomial.eval X
      (Polynomial.C (q p.1 p.2) * Polynomial.X ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ))) = _
  simp

/-- Vectorial Boolean function $\varphi^{-1} \circ P \circ \varphi : \mathbb{F}_2^n \to
\mathbb{F}_2^n$ induced by a quadratic homogeneous univariate polynomial $P$ and basis
$\mathcal{B}$ (where $\varphi(x) = \sum_i x_i \alpha_i$). -/
noncomputable def quadHomogVecFun {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  fun x ↦ 𝒷.equivFun (Polynomial.eval (𝒷.equivFun.symm x) (quadHomogUnivariatePoly q))

lemma equivFun_symm_quadHomogVecFun {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) (x : Fin n → ZMod 2) :
    𝒷.equivFun.symm (quadHomogVecFun 𝒷 q x) =
      Polynomial.eval (𝒷.equivFun.symm x) (quadHomogUnivariatePoly q) :=
  𝒷.equivFun.symm_apply_apply _

@[simp]
lemma quadHomogVecFun_zero {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    quadHomogVecFun 𝒷 q 0 = 0 := by
  rw [quadHomogVecFun, map_zero, eval_quadHomogUnivariatePoly]
  have hsum0 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      q p.1 p.2 * (0 : K) ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ))) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hpos : 0 < 2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ) :=
      Nat.add_pos_left (pow_pos (by decide : 0 < 2) _) _
    rw [zero_pow hpos.ne', mul_zero]
  rw [hsum0, map_zero]

/-- Symmetric zero-diagonal matrix $C_P$ over $K$ with entries $(C_P)_{k,\ell} = (C_P)_{\ell,k} =
q_{k,\ell}$ for $k < \ell$ and $(C_P)_{k,k} = 0$. -/
def qamCoeffMat {n : ℕ} {K : Type*} [Zero K] (q : Fin n → Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k l ↦ if k < l then q k l else if l < k then q l k else 0

lemma qamCoeffMat_def {n : ℕ} {K : Type*} [Zero K] (q : Fin n → Fin n → K) :
    qamCoeffMat q = Matrix.of fun k l ↦ if k < l then q k l else if l < k then q l k else 0 :=
  rfl

@[simp, grind =]
lemma qamCoeffMat_apply {n : ℕ} {K : Type*} [Zero K] (q : Fin n → Fin n → K) (k l : Fin n) :
    qamCoeffMat q k l = if k < l then q k l else if l < k then q l k else 0 :=
  rfl

lemma qamCoeffMat_diag {n : ℕ} {K : Type*} [Zero K] (q : Fin n → Fin n → K) (k : Fin n) :
    qamCoeffMat q k k = 0 := by
  simp [qamCoeffMat_apply]

lemma qamCoeffMat_transpose {n : ℕ} {K : Type*} [Zero K] (q : Fin n → Fin n → K) :
    (qamCoeffMat q)ᵀ = qamCoeffMat q := by
  ext k l
  rw [Matrix.transpose_apply, qamCoeffMat_apply, qamCoeffMat_apply]
  rcases lt_trichotomy k l with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

/-- The quadratic APN matrix (QAM) $H = M^T C_P M$ associated with
$F(x) = \varphi^{-1}(P(\varphi(x)))$ with respect to basis $\mathcal{B}$. -/
noncomputable def qamMatrix {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  (qamMooreMatrix 𝒷)ᵀ * qamCoeffMat q * qamMooreMatrix 𝒷

lemma qamMatrix_def {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    qamMatrix 𝒷 q = (qamMooreMatrix 𝒷)ᵀ * qamCoeffMat q * qamMooreMatrix 𝒷 :=
  rfl

lemma qamMatrix_transpose {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    (qamMatrix 𝒷 q)ᵀ = qamMatrix 𝒷 q := by
  rw [qamMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    qamCoeffMat_transpose, Matrix.mul_assoc]

private lemma algebraMap_pow_two_pow {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (c : ZMod 2) (k : ℕ) :
    (algebraMap (ZMod 2) K c) ^ (2 ^ k) = algebraMap (ZMod 2) K c := by
  rcases zmod2_cases c with rfl | rfl
  · rw [map_zero, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
  · rw [map_one, one_pow]

private lemma basis_repr_sum_pow_two_pow {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (x : Fin n → ZMod 2) (k : ℕ) :
    (𝒷.equivFun.symm x) ^ (2 ^ k) =
      ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ k) := by
  have hsum : 𝒷.equivFun.symm x = ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r := by
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Algebra.smul_def (x r) (𝒷 r)
  have hhom : (frobPowRingHom K k) (∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r) =
      ∑ r : Fin n, algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, frobPowRingHom_apply, frobPowRingHom_apply, algebraMap_pow_two_pow]
  rw [hsum, ← frobPowRingHom_apply k _, hhom]

/-- Every quadratic homogeneous univariate function $x \mapsto \varphi^{-1}(P(\varphi(x)))$ has
vectorial algebraic degree at most $2$. -/
theorem vecBoolDeg_quadHomogVecFun_le_two {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) :
    vecBoolDeg (quadHomogVecFun 𝒷 q) ≤ 2 := by
  rw [vecBoolDeg_le_iff]
  intro i
  let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let c : Fin n × Fin n → Fin n × Fin n → ZMod 2 := fun p rs ↦
    𝒷.equivFun (q p.1 p.2 * (𝒷 rs.1 ^ (2 ^ (p.1 : ℕ)) * 𝒷 rs.2 ^ (2 ^ (p.2 : ℕ)))) i
  let Qpoly : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ p ∈ s, ∑ r : Fin n, ∑ t : Fin n,
      MvPolynomial.C (c p (r, t)) * (MvPolynomial.X r * MvPolynomial.X t)
  have hQ_eval : ∀ x : Fin n → ZMod 2,
      MvPolynomial.eval x Qpoly = quadHomogVecFun 𝒷 q x i := fun x ↦ by
    have hpow : Polynomial.eval (𝒷.equivFun.symm x) (quadHomogUnivariatePoly q) =
        ∑ p ∈ s, ∑ r : Fin n, ∑ t : Fin n,
          (x r * x t) • (q p.1 p.2 * (𝒷 r ^ (2 ^ (p.1 : ℕ)) * 𝒷 t ^ (2 ^ (p.2 : ℕ)))) := by
      rw [eval_quadHomogUnivariatePoly]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pow_add, basis_repr_sum_pow_two_pow, basis_repr_sum_pow_two_pow,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      ring
    have hcoord : quadHomogVecFun 𝒷 q x i =
        ∑ p ∈ s, ∑ r : Fin n, ∑ t : Fin n, c p (r, t) * (x r * x t) := by
      change (𝒷.equivFun (Polynomial.eval (𝒷.equivFun.symm x) (quadHomogUnivariatePoly q))) i = _
      rw [hpow, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hcoord]
    simp only [Qpoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← (funext hQ_eval)]
  refine (boolDeg_eval_le Qpoly).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun p _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun t _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

/-- Compatibility between the QAM $H = M^T C_P M$ and the linear part of the Jacobian of $F$:
$$(\alpha_0, \dots, \alpha_{n-1}) \cdot J_{\mathrm{lin}} F(x) = (x_0, \dots, x_{n-1}) \cdot H.$$ -/
theorem vecMul_basis_linJacobian_eq_qamMatrix {n : ℕ} {K : Type*}
    [CommRing K] [Algebra (ZMod 2) K]
    (𝒷 : Module.Basis (Fin n) (ZMod 2) K) (q : Fin n → Fin n → K) (x : Fin n → ZMod 2) :
    Matrix.vecMul (fun i ↦ 𝒷 i)
        ((linJacobian (quadHomogVecFun 𝒷 q) x).map (algebraMap (ZMod 2) K)) =
      Matrix.vecMul (fun r ↦ algebraMap (ZMod 2) K (x r)) (qamMatrix 𝒷 q) := by
  let F := quadHomogVecFun 𝒷 q
  let P := quadHomogUnivariatePoly q
  let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  ext j
  have hcol_lhs : Matrix.vecMul (fun i ↦ 𝒷 i)
      ((linJacobian F x).map (algebraMap (ZMod 2) K)) j =
      𝒷.equivFun.symm (polarizedDeriv F x (Pi.single j 1)) := by
    rw [Matrix.vecMul, dotProduct, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.map_apply, linJacobian_apply_eq_polarizedDeriv, Algebra.smul_def, mul_comm]
  have hpd_basis : 𝒷.equivFun.symm (polarizedDeriv F x (Pi.single j 1)) =
      Polynomial.eval (𝒷.equivFun.symm x + 𝒷 j) P +
        Polynomial.eval (𝒷.equivFun.symm x) P + Polynomial.eval (𝒷 j) P := by
    let ej : Fin n → ZMod 2 := Pi.single j 1
    have hej : 𝒷.equivFun.symm ej = 𝒷 j := by
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij
        simp [ej, Pi.single_eq_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hx_add : 𝒷.equivFun.symm (x + ej) = 𝒷.equivFun.symm x + 𝒷 j := by
      rw [map_add, hej]
    change 𝒷.equivFun.symm (polarizedDeriv F x ej) = _
    dsimp only [F]
    rw [polarizedDeriv_def, quadHomogVecFun_zero, add_zero, map_add, map_add,
      equivFun_symm_quadHomogVecFun, equivFun_symm_quadHomogVecFun, equivFun_symm_quadHomogVecFun,
      hx_add, hej]
  have hchar2_add : ∀ a : K, a + a = 0 := fun a ↦ by
    calc
      a + a = (2 : K) * a := by ring
      _ = 0 := by rw [two_eq_zero_of_algebra_zmod2, zero_mul]
  have hterm : ∀ k l : ℕ,
      (𝒷.equivFun.symm x + 𝒷 j) ^ (2 ^ k + 2 ^ l) +
        (𝒷.equivFun.symm x) ^ (2 ^ k + 2 ^ l) + (𝒷 j) ^ (2 ^ k + 2 ^ l) =
      (𝒷.equivFun.symm x) ^ (2 ^ k) * (𝒷 j) ^ (2 ^ l) +
        (𝒷.equivFun.symm x) ^ (2 ^ l) * (𝒷 j) ^ (2 ^ k) := fun k l ↦ by
    let u := 𝒷.equivFun.symm x
    let v := 𝒷 j
    have hu : (u + v) ^ (2 ^ k) = u ^ (2 ^ k) + v ^ (2 ^ k) := by
      rw [← frobPowRingHom_apply k (u + v), map_add, frobPowRingHom_apply, frobPowRingHom_apply]
    have hv : (u + v) ^ (2 ^ l) = u ^ (2 ^ l) + v ^ (2 ^ l) := by
      rw [← frobPowRingHom_apply l (u + v), map_add, frobPowRingHom_apply, frobPowRingHom_apply]
    have hz1 := hchar2_add (u ^ (2 ^ k + 2 ^ l))
    have hz2 := hchar2_add (v ^ (2 ^ k + 2 ^ l))
    calc
      (u + v) ^ (2 ^ k + 2 ^ l) + u ^ (2 ^ k + 2 ^ l) + v ^ (2 ^ k + 2 ^ l)
        = (u ^ (2 ^ k) + v ^ (2 ^ k)) * (u ^ (2 ^ l) + v ^ (2 ^ l)) +
            u ^ (2 ^ k + 2 ^ l) + v ^ (2 ^ k + 2 ^ l) := by
          rw [pow_add, hu, hv]
      _ = (u ^ (2 ^ k + 2 ^ l) + u ^ (2 ^ k + 2 ^ l)) +
            (v ^ (2 ^ k + 2 ^ l) + v ^ (2 ^ k + 2 ^ l)) +
            (u ^ (2 ^ k) * v ^ (2 ^ l) + u ^ (2 ^ l) * v ^ (2 ^ k)) := by
          rw [pow_add u, pow_add v]
          ring
      _ = u ^ (2 ^ k) * v ^ (2 ^ l) + u ^ (2 ^ l) * v ^ (2 ^ k) := by
          rw [hz1, hz2, zero_add, zero_add]
  have hP_diff :
      Polynomial.eval (𝒷.equivFun.symm x + 𝒷 j) P +
        Polynomial.eval (𝒷.equivFun.symm x) P + Polynomial.eval (𝒷 j) P =
      ∑ p ∈ s, q p.1 p.2 * ((𝒷.equivFun.symm x) ^ (2 ^ (p.1 : ℕ)) * (𝒷 j) ^ (2 ^ (p.2 : ℕ)) +
        (𝒷.equivFun.symm x) ^ (2 ^ (p.2 : ℕ)) * (𝒷 j) ^ (2 ^ (p.1 : ℕ))) := by
    simp only [P, eval_quadHomogUnivariatePoly]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_add, ← mul_add, hterm (p.1 : ℕ) (p.2 : ℕ)]
  have hsym_sum :
      (∑ p ∈ s, q p.1 p.2 *
        ((𝒷.equivFun.symm x) ^ (2 ^ (p.1 : ℕ)) * (𝒷 j) ^ (2 ^ (p.2 : ℕ)) +
          (𝒷.equivFun.symm x) ^ (2 ^ (p.2 : ℕ)) * (𝒷 j) ^ (2 ^ (p.1 : ℕ)))) =
      ∑ k : Fin n, ∑ l : Fin n,
        qamCoeffMat q k l * (𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ)) := by
    have hsplit : ∀ k l : Fin n,
        qamCoeffMat q k l * (𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ)) =
        (if k < l then
          q k l * ((𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ))) else 0) +
        (if l < k then
          q l k * ((𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ))) else 0) :=
      fun k l ↦ by
        rw [qamCoeffMat_apply]
        rcases lt_trichotomy k l with h | rfl | h
        · simp [h, not_lt_of_gt h, mul_assoc]
        · simp
        · simp [h, not_lt_of_gt h, mul_assoc]
    simp_rw [hsplit]
    have hpair1 : (∑ k : Fin n, ∑ l : Fin n,
        if k < l then
          q k l * ((𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ))) else 0) =
        ∑ p ∈ s, q p.1 p.2 * ((𝒷.equivFun.symm x) ^ (2 ^ (p.1 : ℕ)) * (𝒷 j) ^ (2 ^ (p.2 : ℕ))) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    have hpair2 : (∑ k : Fin n, ∑ l : Fin n,
        if l < k then
          q l k * ((𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ))) else 0) =
        ∑ p ∈ s, q p.1 p.2 * ((𝒷.equivFun.symm x) ^ (2 ^ (p.2 : ℕ)) * (𝒷 j) ^ (2 ^ (p.1 : ℕ))) := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
      hpair1, hpair2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ mul_add _ _ _
  have hrhs : (Matrix.vecMul (fun r ↦ algebraMap (ZMod 2) K (x r)) (qamMatrix 𝒷 q)) j =
      ∑ k : Fin n, ∑ l : Fin n,
        qamCoeffMat q k l * (𝒷.equivFun.symm x) ^ (2 ^ (k : ℕ)) * (𝒷 j) ^ (2 ^ (l : ℕ)) := by
    rw [Matrix.vecMul, dotProduct, qamMatrix_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, qamMooreMatrix_apply]
    have hinner : ∀ r : Fin n,
        algebraMap (ZMod 2) K (x r) *
          (∑ l : Fin n, (∑ k : Fin n, 𝒷 r ^ (2 ^ (k : ℕ)) * qamCoeffMat q k l) *
            𝒷 j ^ (2 ^ (l : ℕ))) =
        ∑ k : Fin n, ∑ l : Fin n,
          qamCoeffMat q k l * (algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ (k : ℕ))) *
            𝒷 j ^ (2 ^ (l : ℕ)) := fun r ↦ by
      rw [Finset.mul_sum]
      calc
        ∑ l : Fin n, algebraMap (ZMod 2) K (x r) *
            ((∑ k : Fin n, 𝒷 r ^ (2 ^ (k : ℕ)) * qamCoeffMat q k l) * 𝒷 j ^ (2 ^ (l : ℕ)))
          = ∑ l : Fin n, ∑ k : Fin n,
              qamCoeffMat q k l * (algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ (k : ℕ))) *
                𝒷 j ^ (2 ^ (l : ℕ)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin n, ∑ l : Fin n,
              qamCoeffMat q k l * (algebraMap (ZMod 2) K (x r) * 𝒷 r ^ (2 ^ (k : ℕ))) *
                𝒷 j ^ (2 ^ (l : ℕ)) := Finset.sum_comm
    rw [Finset.sum_congr rfl fun r _ ↦ hinner r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [basis_repr_sum_pow_two_pow 𝒷 x (k : ℕ), Finset.mul_sum, Finset.sum_mul]
  exact hcol_lhs.trans (hpd_basis.trans (hP_diff.trans (hsym_sum.trans hrhs.symm)))

end QuadraticAPNMatrix

end Papers.arxiv_2103_00078
