module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2106_01453.MonDEQ
public import Papers.arxiv_2106_01453.POP

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lipschitz Model (`LipMON`) and Generalized Jacobian Bounds for MonDEQs

Formalization of Section 3.2 (`Lipschitz Model`), Table 1 (`LipMON` variable and Shor SDP matrix
dimensions), Appendix A.1 (`Proof of Lemma \ref{clip}`), and Appendix A.2 (`Redundant
Constraints of the Lipschitz Model`) of Tong Chen, Jean-Bernard Lasserre, Victor Magron, and
Edouard Pauwels, *Semialgebraic Representation of Monotone Deep Equilibrium Models and
Applications to Certification* (`arXiv:2106.01453v1`), under standard Lean axioms.

## Main declarations

- Exact $L_q$-Lipschitz constants (`\eqref{lip_bound1}`, `\eqref{lip_bound2}`):
  `lipschitzConstOn`, `lipschitzConstOn_nonneg`, `lipschitzConstOn_le`,
  `lpNorm_sub_le_lipschitzConstOn`, `lpNorm_eval_sub_le_lipschitzConstOn`,
  `lpNorm_eval_sub_le_eps_mul_lipschitzConstOn`, `lipschitzConstOn_eval_le_opNorm_mul`.
- Subgradient $\partial\mathrm{ReLU}$ & polynomial characterization (`\eqref{relu'}`):
  `reluSubgrad`, `mem_reluSubgrad_iff_poly`, `reluVecSubgrad`, `mem_reluVecSubgrad_iff_poly`,
  `isCompact_reluVecSubgrad`.
- Matrix Bouligand & Clarke generalized Jacobians:
  `toEuclideanMap`, `bouligandJacobianMat`, `clarkeJacobianMat`,
  `clarkeJacobianMat_eq_convexHull_bouligandJacobianMat`, `nonempty_clarkeJacobianMat_hidden`,
  `isCompact_clarkeJacobianMat_hidden`.
- Generalized Jacobian Lipschitz bound (Lemma `\ref{lipschitz}`, `\eqref{eq}`):
  `barLipschitzBound`, `lipschitzConstOn_eval_le_barLipschitzBound`,
  `not_bddAbove_existential_w_barLipschitzSet`.
- Implicit Bouligand Jacobian equation & vector-matrix product inversion (`\eqref{eq4}`,
  `\eqref{eq5}`): `clarkeJacobianMat_reluVec_subset_diagonal`,
  `mem_bouligandJacobianMat_hidden_imp`, `isUnit_one_sub_diagonal_mul_W`,
  `isUnit_one_sub_W_transpose_mul_diagonal`, `exists_adjoint_eq_of_diagonal_implicit`.
- Appendix A.2 norm bounds, coordinatewise identities (`\eqref{lipmonc}`), and Table 1
  dimensions: `lpNorm_two_y_le_of_adjoint_eq`, `lpNorm_two_r_le_of_adjoint_eq`,
  `adjoint_eq_mul_s_eq`, `adjoint_eq_mul_z_eq`, `adjoint_eq_mul_y_eq`, `adjoint_eq_mul_r_eq`,
  `lipMonVarCount`, `lipMonShorMatrixDim`, `card_boundedDegreeIndex_lipMon`.
- Lipschitz Model POP bound (`\eqref{lipmonf}`, Lemma `\ref{clip}`), robustness certification
  criterion, and `witnessMonDEQ` instantiation: `lipMonFVal`, `barLipschitzBound_le_lipMonFVal`,
  `lipschitzConstOn_eval_le_lipMonFVal`, `isEpsRobust_of_lipMon_upperBound`,
  `witnessMonDEQ_lipMonFVal_le_two`, `witnessMonDEQ_isEpsRobust_of_lipMon`.

## Source correspondence

- Section 3.2 (`\label{lip}`, `\eqref{lip_bound1}`–`\eqref{lipmonf}`, lines 159–191):
  `lipschitzConstOn`, `reluSubgrad`, `reluVecSubgrad`, `mem_reluSubgrad_iff_poly`,
  `mem_reluVecSubgrad_iff_poly`, `lipMonFVal`, `lipschitzConstOn_eval_le_lipMonFVal`,
  `isEpsRobust_of_lipMon_upperBound`.
- Section 3.4, Table 1 (`\label{table_sum}`, lines 225–237): `lipMonVarCount`,
  `lipMonShorMatrixDim`, `card_boundedDegreeIndex_lipMon`.
- Appendix A.1 (`\label{proof_lem}`, `\eqref{eq}`–`\eqref{lipmonb}`, lines 350–419):
  `bouligandJacobianMat`, `clarkeJacobianMat`, `barLipschitzBound`,
  `lipschitzConstOn_eval_le_barLipschitzBound`, `clarkeJacobianMat_reluVec_subset_diagonal`,
  `mem_bouligandJacobianMat_hidden_imp`, `isUnit_one_sub_diagonal_mul_W`,
  `exists_adjoint_eq_of_diagonal_implicit`, `barLipschitzBound_le_lipMonFVal`.
- Appendix A.2 (`\label{detail_lip}`, `\eqref{lipmonc}`, lines 420–429):
  `lpNorm_two_y_le_of_adjoint_eq`, `lpNorm_two_r_le_of_adjoint_eq`, `adjoint_eq_mul_s_eq`,
  `adjoint_eq_mul_z_eq`, `adjoint_eq_mul_y_eq`, `adjoint_eq_mul_r_eq`.

## Formalization Notes

1. In `\eqref{eq}` (line 360), `\eqref{eq3}` (line 378), and `\eqref{lipmonf}` (line 180), the
   dual-norm condition `‖v‖_q^* ≤ 1` (`∀ w, ‖w‖_q ≤ 1 → wᵀ v ≤ 1`) is written with `w` inside the
   outer supremum (`wᵀ v ≤ 1, ‖w‖_q ≤ 1`), which is satisfied for all `v` by `w = 0` and makes the
   supremum `+∞` (or `0` in Lean's `Real.sSup`); we formalize the intended universal dual-ball
   condition `∀ w, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1` and record the existential-`w` counterexample in
   `not_bddAbove_existential_w_barLipschitzSet`.
2. In `\eqref{eq4}` (line 400), the implicit Jacobian relation holds for every Bouligand limiting
   Jacobian `J ∈ bouligandJacobianMat N.hidden x` (while `clarkeJacobianMat` is its convex hull),
   which suffices for Lemma `\ref{clip}` by linearity in `J`.
3. In Appendix A.2 (line 421), the $L_2$ bounds `‖y‖₂ ≤ ‖C‖₂ ‖v‖₂` and `‖r‖₂ ≤ ‖C‖₂ ‖v‖₂`
   omit the strong-monotonicity factor `1 / m` (implicit when `m ≥ 1`, as in `m = 20`); we prove
   the exact bounds `(‖C‖₂ / m) ‖v‖₂` and `(1 + ‖W‖₂ / m) ‖C‖₂ ‖v‖₂`.
-/

namespace Papers.arxiv_2106_01453.MonDEQ

public section

noncomputable section

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder NNReal Pointwise Topology

open MonDEQ

private lemma dotProduct_mulVec_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (v : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_coord_le_one_of_dual {q : WithTop ℕ} (hq : 1 ≤ q) {K : ℕ} {v : Fin K → ℝ}
    (hv : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1) (k : Fin K) : |v k| ≤ 1 := by
  have h1 : lpNorm 1 (Pi.single k (1 : ℝ)) ≤ 1 := by
    rw [lpNorm_one, Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hsing : lpNorm q (if 0 ≤ v k then Pi.single k (1 : ℝ) else -Pi.single k (1 : ℝ)) ≤ 1 := by
    split_ifs
    · exact (lpNorm_le_lpNorm_one hq _).trans h1
    · rw [lpNorm_neg]; exact (lpNorm_le_lpNorm_one hq _).trans h1
  calc |v k| = (if 0 ≤ v k then Pi.single k (1 : ℝ) else -Pi.single k (1 : ℝ)) ⬝ᵥ v := by
        split_ifs with hk
        · simp [dotProduct, Pi.single_apply, abs_of_nonneg hk]
        · simp [dotProduct, Pi.single_apply, abs_of_neg (lt_of_not_ge hk)]
    _ ≤ 1 := hv _ hsing

private def diagMatCLM (p : ℕ) : (Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.diagonal
      map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
      map_smul' := fun c s ↦ by
        ext i j; simp only [Matrix.diagonal_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp }

/-! ### Exact $L_q$-Lipschitz Constants (`\eqref{lip_bound1}`, `\eqref{lip_bound2}`) -/

section ExactLipschitz

/-- The exact $L_q$-Lipschitz constant $L_{f, \mathcal{S}}^q$ of `f : (Fin n → ℝ) → (Fin m → ℝ)`
on `S : Set (Fin n → ℝ)`. -/
@[expose] def lipschitzConstOn {m n : ℕ} (q : WithTop ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Set (Fin n → ℝ)) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, lpNorm q (f x - f y) ≤ L * lpNorm q (x - y)}

/-- Definitional expansion of `lipschitzConstOn`. -/
lemma lipschitzConstOn_def {m n : ℕ} (q : WithTop ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Set (Fin n → ℝ)) :
    lipschitzConstOn q f S =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, lpNorm q (f x - f y) ≤ L * lpNorm q (x - y)} := rfl

/-- Nonnegativity of `lipschitzConstOn q f S`. -/
theorem lipschitzConstOn_nonneg {m n : ℕ} (q : WithTop ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Set (Fin n → ℝ)) : 0 ≤ lipschitzConstOn q f S :=
  Real.sInf_nonneg fun _ hL ↦ hL.1

/-- Any nonnegative Lipschitz constant `L` on `S` upper-bounds `lipschitzConstOn q f S`. -/
theorem lipschitzConstOn_le {m n : ℕ} {q : WithTop ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ S, ∀ y ∈ S, lpNorm q (f x - f y) ≤ L * lpNorm q (x - y)) :
    lipschitzConstOn q f S ≤ L :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL0, hL⟩

/-- Exact Lipschitz inequality `‖f x - f y‖_q ≤ L_{f, S}^q · ‖x - y‖_q` whenever `f` admits at
least one finite Lipschitz constant on `S`. -/
theorem lpNorm_sub_le_lipschitzConstOn {m n : ℕ} {q : WithTop ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)} {S : Set (Fin n → ℝ)}
    (hLip : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ u ∈ S, ∀ v ∈ S, lpNorm q (f u - f v) ≤ L₀ * lpNorm q (u - v))
    {x y : Fin n → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    lpNorm q (f x - f y) ≤ lipschitzConstOn q f S * lpNorm q (x - y) := by
  rcases hLip with ⟨L₀, hL₀0, hL₀⟩
  by_cases hdx : lpNorm q (x - y) = 0
  · have hdy : lpNorm q (f x - f y) ≤ 0 := by simpa [hdx] using hL₀ x hx y hy
    simpa [hdx] using hdy
  · have hpos : 0 < lpNorm q (x - y) := lt_of_le_of_ne (lpNorm_nonneg q _) (Ne.symm hdx)
    exact (div_le_iff₀ hpos).1
      (le_csInf ⟨L₀, hL₀0, hL₀⟩ fun _ hL ↦ (div_le_iff₀ hpos).2 (hL.2 x hx y hy))

/-- Exact Lipschitz inequality (`\eqref{lip_bound1}`, first part) for `N.eval` on `S`. -/
theorem lpNorm_eval_sub_le_lipschitzConstOn {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} {x y : Fin p₀ → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) :
    lpNorm q (N.eval x - N.eval y) ≤ lipschitzConstOn q N.eval S * lpNorm q (x - y) :=
  lpNorm_sub_le_lipschitzConstOn
    ⟨N.ubF q, N.ubF_nonneg hq, fun u _ v _ ↦ N.eval_lpNorm_sub_le hq u v⟩ hx hy

/-- Full perturbation inequality (`\eqref{lip_bound1}`) for `N.eval` on `S` when
`‖x - x₀‖_q ≤ ε`. -/
theorem lpNorm_eval_sub_le_eps_mul_lipschitzConstOn {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} {x x₀ : Fin p₀ → ℝ} {ε : ℝ}
    (hx : x ∈ S) (hx₀ : x₀ ∈ S) (hball : lpNorm q (x - x₀) ≤ ε) :
    lpNorm q (N.eval x - N.eval x₀) ≤ ε * lipschitzConstOn q N.eval S := by
  calc lpNorm q (N.eval x - N.eval x₀)
      ≤ lipschitzConstOn q N.eval S * lpNorm q (x - x₀) :=
        lpNorm_eval_sub_le_lipschitzConstOn N hq hx hx₀
    _ ≤ lipschitzConstOn q N.eval S * ε :=
        mul_le_mul_of_nonneg_left hball (lipschitzConstOn_nonneg q N.eval S)
    _ = ε * lipschitzConstOn q N.eval S := mul_comm _ _

/-- Exact Lipschitz inequality for the implicit hidden state `N.hidden` on `S`. -/
theorem lpNorm_hidden_sub_le_lipschitzConstOn {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} {x y : Fin p₀ → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) :
    lpNorm q (N.hidden x - N.hidden y) ≤ lipschitzConstOn q N.hidden S * lpNorm q (x - y) :=
  lpNorm_sub_le_lipschitzConstOn
    ⟨N.ubZ q, N.ubZ_nonneg q, fun u _ v _ ↦ N.hidden_lipschitz_lp hq u v⟩ hx hy

/-- Operator-norm composition bound (`\eqref{lip_bound2}`):
$L_{F, \mathcal{S}}^q \le \vertiii{\mathbf{C}}_q \cdot L_{\mathbf{z}, \mathcal{S}}^q$. -/
theorem lipschitzConstOn_eval_le_opNorm_mul {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) (S : Set (Fin p₀ → ℝ)) :
    lipschitzConstOn q N.eval S ≤ matrixLpOpNorm q N.C * lipschitzConstOn q N.hidden S := by
  refine lipschitzConstOn_le
    (mul_nonneg (matrixLpOpNorm_nonneg hq N.C) (lipschitzConstOn_nonneg q N.hidden S)) ?_
  intro x hx y hy
  rw [N.eval_sub_eq]
  calc lpNorm q (N.C *ᵥ (N.hidden x - N.hidden y))
      ≤ matrixLpOpNorm q N.C * lpNorm q (N.hidden x - N.hidden y) := lpNorm_mulVec_le hq N.C _
    _ ≤ matrixLpOpNorm q N.C * (lipschitzConstOn q N.hidden S * lpNorm q (x - y)) :=
        mul_le_mul_of_nonneg_left (lpNorm_hidden_sub_le_lipschitzConstOn N hq hx hy)
          (matrixLpOpNorm_nonneg hq N.C)
    _ = matrixLpOpNorm q N.C * lipschitzConstOn q N.hidden S * lpNorm q (x - y) := by ring

end ExactLipschitz

/-! ### Subgradient $\partial\mathrm{ReLU}$ & Polynomial Equivalence (`\eqref{relu'}`) -/

section ReluSubgrad

/-- Clarke subdifferential $\partial\mathrm{ReLU}(x)$ of the scalar rectified linear unit. -/
@[expose] def reluSubgrad (x : ℝ) : Set ℝ :=
  if x < 0 then {0} else if 0 < x then {1} else Set.Icc 0 1

/-- Definitional expansion of `reluSubgrad`. -/
lemma reluSubgrad_def (x : ℝ) :
    reluSubgrad x = if x < 0 then {0} else if 0 < x then {1} else Set.Icc 0 1 := rfl

/-- On negative inputs `x < 0`, `reluSubgrad x = {0}`. -/
@[simp, grind =] theorem reluSubgrad_of_neg {x : ℝ} (hx : x < 0) : reluSubgrad x = {0} := by
  simp [reluSubgrad_def, hx]

/-- On positive inputs `0 < x`, `reluSubgrad x = {1}`. -/
@[simp, grind =] theorem reluSubgrad_of_pos {x : ℝ} (hx : 0 < x) : reluSubgrad x = {1} := by
  simp [reluSubgrad_def, not_lt_of_gt hx, hx]

/-- At `x = 0`, `reluSubgrad 0 = Set.Icc 0 1`. -/
@[simp, grind =] theorem reluSubgrad_zero : reluSubgrad 0 = Set.Icc 0 1 := by
  simp [reluSubgrad_def]

/-- Every element of `reluSubgrad x` lies in `[0, 1]`. -/
theorem reluSubgrad_subset_Icc (x : ℝ) : reluSubgrad x ⊆ Set.Icc 0 1 := by
  rw [reluSubgrad_def]; split_ifs <;> simp

/-- Semialgebraic polynomial characterization of `y ∈ ∂ReLU(x)` (`\eqref{relu'}`). -/
theorem mem_reluSubgrad_iff_poly (x y : ℝ) :
    y ∈ reluSubgrad x ↔ y * (y - 1) ≤ 0 ∧ 0 ≤ x * y ∧ 0 ≤ x * (y - 1) := by
  constructor
  · intro hy
    rw [reluSubgrad_def] at hy; split_ifs at hy with hneg hpos
    · rw [mem_singleton_iff] at hy; subst hy; refine ⟨by norm_num, by simp, ?_⟩; nlinarith
    · rw [mem_singleton_iff] at hy; subst hy; refine ⟨by norm_num, by linarith, by simp⟩
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
      rw [mem_Icc] at hy; subst hx0
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hy.1 (sub_nonpos.2 hy.2), by simp, by simp⟩
  · rintro ⟨hy1, hxy, hxy1⟩
    have hy0 : 0 ≤ y := by
      by_contra hlt; push Not at hlt
      linarith [mul_pos_of_neg_of_neg hlt (by linarith : y - 1 < 0)]
    have hy2 : y ≤ 1 := by
      by_contra hgt; push Not at hgt
      linarith [mul_pos (by linarith : 0 < y) (by linarith : 0 < y - 1)]
    rw [reluSubgrad_def]; split_ifs with hneg hpos
    · rw [mem_singleton_iff]; nlinarith
    · rw [mem_singleton_iff]; nlinarith
    · exact ⟨hy0, hy2⟩

/-- Coordinatewise subgradient set $\partial\mathrm{ReLU}(\mathbf{x}) \subseteq \mathbb{R}^n$. -/
@[expose] def reluVecSubgrad {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {s | ∀ i, s i ∈ reluSubgrad (x i)}

/-- Definitional expansion of `reluVecSubgrad`. -/
lemma reluVecSubgrad_def {n : ℕ} (x : Fin n → ℝ) :
    reluVecSubgrad x = {s | ∀ i, s i ∈ reluSubgrad (x i)} := rfl

/-- Membership characterization of `reluVecSubgrad`. -/
@[simp, grind =]
theorem mem_reluVecSubgrad_iff {n : ℕ} {x s : Fin n → ℝ} :
    s ∈ reluVecSubgrad x ↔ ∀ i, s i ∈ reluSubgrad (x i) := Iff.rfl

/-- Coordinatewise polynomial characterization (`\eqref{relu'}`) of `s ∈ ∂ReLU(x)`. -/
theorem mem_reluVecSubgrad_iff_poly {n : ℕ} (x s : Fin n → ℝ) :
    s ∈ reluVecSubgrad x ↔
      (∀ i, s i * (s i - 1) ≤ 0) ∧ (∀ i, 0 ≤ x i * s i) ∧ (∀ i, 0 ≤ x i * (s i - 1)) := by
  simp only [mem_reluVecSubgrad_iff, mem_reluSubgrad_iff_poly]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
    fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩

/-- Closedness of `reluVecSubgrad x` in `Fin n → ℝ`. -/
theorem isClosed_reluVecSubgrad {n : ℕ} (x : Fin n → ℝ) : IsClosed (reluVecSubgrad x) := by
  have heq : reluVecSubgrad x =
      (⋂ i : Fin n, {s : Fin n → ℝ | s i * (s i - 1) ≤ 0}) ∩
      (⋂ i : Fin n, {s : Fin n → ℝ | 0 ≤ x i * s i}) ∩
      (⋂ i : Fin n, {s : Fin n → ℝ | 0 ≤ x i * (s i - 1)}) := by
    ext s; rw [mem_reluVecSubgrad_iff_poly]
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_le
      ((continuous_apply i).mul ((continuous_apply i).sub continuous_const))
      continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_const.mul (continuous_apply i)))).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_const.mul ((continuous_apply i).sub continuous_const)))

/-- Compactness of `reluVecSubgrad x` in `Fin n → ℝ`. -/
theorem isCompact_reluVecSubgrad {n : ℕ} (x : Fin n → ℝ) : IsCompact (reluVecSubgrad x) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_reluVecSubgrad x) fun _ hs i _ ↦ reluSubgrad_subset_Icc (x i) (hs i)

end ReluSubgrad

/-! ### Matrix Bouligand and Clarke Generalized Jacobians (Definition 1) -/

section MatrixClarke

/-- Euclidean-space wrapper lifting `f : (Fin n → ℝ) → (Fin m → ℝ)` to
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
@[expose] def toEuclideanMap {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (f x.ofLp)

/-- Definitional expansion of `toEuclideanMap`. -/
lemma toEuclideanMap_def {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanMap f x = WithLp.toLp 2 (f x.ofLp) := rfl

/-- Evaluation of `toEuclideanMap f` at `x`. -/
@[simp, grind =]
lemma toEuclideanMap_apply {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanMap f x = WithLp.toLp 2 (f x.ofLp) := rfl

/-- Matrix-valued Bouligand limiting Jacobian of `f : (Fin n → ℝ) → (Fin m → ℝ)` at `x`. -/
@[expose] def bouligandJacobianMat {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  VariationalAnalysis.euclideanCLMToMatrix n m ''
    VariationalAnalysis.bouligandJacobian (toEuclideanMap f) (WithLp.toLp 2 x)

/-- Definitional expansion of `bouligandJacobianMat`. -/
lemma bouligandJacobianMat_def {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    bouligandJacobianMat f x = VariationalAnalysis.euclideanCLMToMatrix n m ''
      VariationalAnalysis.bouligandJacobian (toEuclideanMap f) (WithLp.toLp 2 x) := rfl

/-- Membership characterization of `bouligandJacobianMat`. -/
@[simp, grind =]
theorem mem_bouligandJacobianMat_iff {m n : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} {J : Matrix (Fin m) (Fin n) ℝ} :
    J ∈ bouligandJacobianMat f x ↔
      (VariationalAnalysis.euclideanCLMToMatrix n m).symm J ∈
        VariationalAnalysis.bouligandJacobian (toEuclideanMap f) (WithLp.toLp 2 x) := by
  rw [bouligandJacobianMat_def, mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩
    rwa [LinearEquiv.symm_apply_apply]
  · intro hJ
    exact ⟨_, hJ, (VariationalAnalysis.euclideanCLMToMatrix n m).apply_symm_apply J⟩

/-- Matrix-valued Clarke generalized Jacobian $\mathcal{J}_f^C(\mathbf{x})$ of
`f : (Fin n → ℝ) → (Fin m → ℝ)` at `x` (Definition 1). -/
@[expose] def clarkeJacobianMat {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  VariationalAnalysis.euclideanCLMToMatrix n m ''
    VariationalAnalysis.clarkeJacobian (toEuclideanMap f) (WithLp.toLp 2 x)

/-- Definitional expansion of `clarkeJacobianMat`. -/
lemma clarkeJacobianMat_def {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    clarkeJacobianMat f x = VariationalAnalysis.euclideanCLMToMatrix n m ''
      VariationalAnalysis.clarkeJacobian (toEuclideanMap f) (WithLp.toLp 2 x) := rfl

/-- Membership characterization of `clarkeJacobianMat`. -/
@[simp, grind =]
theorem mem_clarkeJacobianMat_iff {m n : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} {J : Matrix (Fin m) (Fin n) ℝ} :
    J ∈ clarkeJacobianMat f x ↔
      (VariationalAnalysis.euclideanCLMToMatrix n m).symm J ∈
        VariationalAnalysis.clarkeJacobian (toEuclideanMap f) (WithLp.toLp 2 x) := by
  rw [clarkeJacobianMat_def, mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩
    rwa [LinearEquiv.symm_apply_apply]
  · intro hJ
    exact ⟨_, hJ, (VariationalAnalysis.euclideanCLMToMatrix n m).apply_symm_apply J⟩

/-- Matrix Clarke generalized Jacobian equals the convex hull of the matrix Bouligand limiting
Jacobian. -/
theorem clarkeJacobianMat_eq_convexHull_bouligandJacobianMat {m n : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    clarkeJacobianMat f x = convexHull ℝ (bouligandJacobianMat f x) := by
  rw [clarkeJacobianMat_def, bouligandJacobianMat_def, VariationalAnalysis.clarkeJacobian_def]
  exact (VariationalAnalysis.euclideanCLMToMatrix n m).toLinearMap.image_convexHull _

/-- `bouligandJacobianMat f x ⊆ clarkeJacobianMat f x`. -/
theorem bouligandJacobianMat_subset_clarkeJacobianMat {m n : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    bouligandJacobianMat f x ⊆ clarkeJacobianMat f x := by
  rw [clarkeJacobianMat_eq_convexHull_bouligandJacobianMat]; exact subset_convexHull ℝ _

/-- Convexity of `clarkeJacobianMat f x`. -/
theorem convex_clarkeJacobianMat {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Convex ℝ (clarkeJacobianMat f x) := by
  rw [clarkeJacobianMat_eq_convexHull_bouligandJacobianMat]; exact convex_convexHull ℝ _

/-- Global Lipschitz continuity of `toEuclideanMap N.hidden` with constant `N.ubZTwo`. -/
theorem lipschitzWith_toEuclideanMap_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    LipschitzWith ⟨N.ubZTwo, N.ubZTwo_nonneg⟩ (toEuclideanMap N.hidden) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← lpNorm_two_eq_euclidean, ← lpNorm_two_eq_euclidean]
  exact N.hidden_lipschitz_l2 x₁.ofLp x₂.ofLp

/-- Nonemptiness of `bouligandJacobianMat N.hidden x` for every `x`. -/
theorem nonempty_bouligandJacobianMat_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) : (bouligandJacobianMat N.hidden x).Nonempty :=
  (VariationalAnalysis.nonempty_bouligandJacobian univ_mem
    (lipschitzWith_toEuclideanMap_hidden N).lipschitzOnWith).image _

/-- Nonemptiness of `clarkeJacobianMat N.hidden x` for every `x`. -/
theorem nonempty_clarkeJacobianMat_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) : (clarkeJacobianMat N.hidden x).Nonempty :=
  (nonempty_bouligandJacobianMat_hidden N x).mono
    (bouligandJacobianMat_subset_clarkeJacobianMat N.hidden x)

/-- Compactness of `clarkeJacobianMat N.hidden x` for every `x`. -/
theorem isCompact_clarkeJacobianMat_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) : IsCompact (clarkeJacobianMat N.hidden x) :=
  (VariationalAnalysis.isCompact_clarkeJacobian univ_mem
    (lipschitzWith_toEuclideanMap_hidden N).lipschitzOnWith).image
    (VariationalAnalysis.euclideanCLMToMatrix p₀ p).toContinuousLinearEquiv.continuous

/-- Uniform entry bound `|J i j| ≤ N.ubZTwo` for every `J ∈ clarkeJacobianMat N.hidden x`. -/
theorem abs_entry_le_of_mem_clarkeJacobianMat_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {x : Fin p₀ → ℝ} {J : Matrix (Fin p) (Fin p₀) ℝ}
    (hJ : J ∈ clarkeJacobianMat N.hidden x) (i : Fin p) (j : Fin p₀) :
    |J i j| ≤ N.ubZTwo := by
  rw [mem_clarkeJacobianMat_iff] at hJ
  set M := (VariationalAnalysis.euclideanCLMToMatrix p₀ p).symm J
  have hM : ‖M‖ ≤ N.ubZTwo := VariationalAnalysis.norm_le_of_mem_clarkeJacobian univ_mem
    (lipschitzWith_toEuclideanMap_hidden N).lipschitzOnWith hJ
  have hcoord : |M (EuclideanSpace.single j 1) i| ≤ ‖M (EuclideanSpace.single j 1)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (EuclideanSpace.single j (1 : ℝ))) i
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hij : J i j = M (EuclideanSpace.single j 1) i := by
    rw [← VariationalAnalysis.euclideanCLMToMatrix_apply M i j]
    dsimp [M]; rw [LinearEquiv.apply_symm_apply]
  rw [hij]
  calc |M (EuclideanSpace.single j 1) i|
      ≤ ‖M (EuclideanSpace.single j 1)‖ := hcoord
    _ ≤ ‖M‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := M.le_opNorm _
    _ ≤ N.ubZTwo * 1 := mul_le_mul hM hsingle (norm_nonneg _) N.ubZTwo_nonneg
    _ = N.ubZTwo := mul_one _

end MatrixClarke

/-! ### Lemma `\ref{lipschitz}` (`\eqref{eq}`) -/

section LemmaLipschitz

/-- Clarke-Jacobian Lipschitz upper bound $\bar{L}_{F, \mathcal{S}}^q$ (`\eqref{eq}`,
Lemma `\ref{lipschitz}`). -/
@[expose] def barLipschitzBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) : ℝ :=
  sSup {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
    (x : Fin p₀ → ℝ) (_ : x ∈ S) (J : Matrix (Fin p) (Fin p₀) ℝ)
    (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
    (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)}

/-- Definitional expansion of `barLipschitzBound`. -/
lemma barLipschitzBound_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) :
    barLipschitzBound N q S =
      sSup {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
        (x : Fin p₀ → ℝ) (_ : x ∈ S) (J : Matrix (Fin p) (Fin p₀) ℝ)
        (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
        (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)} := rfl

private lemma bddAbove_barLipschitzSet {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ}
    (hq : 1 ≤ q) (S : Set (Fin p₀ → ℝ)) :
    BddAbove {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
      (x : Fin p₀ → ℝ) (_ : x ∈ S) (J : Matrix (Fin p) (Fin p₀) ℝ)
      (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
      (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)} := by
  refine ⟨(p₀ : ℝ) * N.ubZTwo * (∑ k : Fin K, ∑ i : Fin p, |N.C k i|), ?_⟩
  rintro _ ⟨x, _, J, hJ, t, ht, v, hv, rfl⟩
  have ht_top : ∀ j : Fin p₀, |t j| ≤ 1 := fun j ↦ by
    have h1 : |t j| ≤ lpNorm ⊤ t := by
      rw [lpNorm_top]; simpa [Real.norm_eq_abs] using norm_le_pi_norm t j
    exact h1.trans ((lpNorm_top_le_lpNorm hq t).trans ht)
  have hsum : t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) =
      ∑ j : Fin p₀, ∑ k : Fin K, ∑ i : Fin p, t j * J i j * N.C k i * v k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  calc ∑ j : Fin p₀, ∑ k : Fin K, ∑ i : Fin p, t j * J i j * N.C k i * v k
      ≤ ∑ j : Fin p₀, ∑ k : Fin K, ∑ i : Fin p, |t j * J i j * N.C k i * v k| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ _j : Fin p₀, ∑ k : Fin K, ∑ i : Fin p, N.ubZTwo * |N.C k i| := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul]
        have h1 : |t j| * |J i j| * |N.C k i| ≤ 1 * N.ubZTwo * |N.C k i| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (ht_top j)
            (abs_entry_le_of_mem_clarkeJacobianMat_hidden N hJ i j) (abs_nonneg _) zero_le_one)
            (abs_nonneg _)
        calc |t j| * |J i j| * |N.C k i| * |v k|
            ≤ (1 * N.ubZTwo * |N.C k i|) * 1 :=
              mul_le_mul h1 (abs_coord_le_one_of_dual hq hv k) (abs_nonneg _)
                (mul_nonneg (mul_nonneg zero_le_one N.ubZTwo_nonneg) (abs_nonneg _))
          _ = N.ubZTwo * |N.C k i| := by ring
    _ = (p₀ : ℝ) * N.ubZTwo * (∑ k : Fin K, ∑ i : Fin p, |N.C k i|) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; ring

private lemma lpNorm_eq_dotProduct_dual {q : WithTop ℕ} (hq : 1 ≤ q) {K : ℕ}
    (y : Fin K → ℝ) :
    ∃ v : Fin K → ℝ, (∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1) ∧ lpNorm q y = y ⬝ᵥ v := by
  have : Fact (1 ≤ lpExponent q) := ⟨by
    cases q using WithTop.recTopCoe with
    | top => simp
    | coe k => simpa using WithTop.coe_le_coe.mp hq⟩
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : WithTop ℕ) < 1) hq)
  obtain ⟨g, hgNorm, hgVal⟩ := exists_dual_vector'' ℝ (WithLp.toLp (lpExponent q) y)
  have hgVal' : g (WithLp.toLp (lpExponent q) y) = ‖WithLp.toLp (lpExponent q) y‖ := by
    simpa using hgVal
  let v : Fin K → ℝ := fun i ↦ g (PiLp.single (lpExponent q) i (1 : ℝ))
  have hv_eval (z : Fin K → ℝ) : z ⬝ᵥ v = g (WithLp.toLp (lpExponent q) z) := by
    have hz : WithLp.toLp (lpExponent q) z =
        ∑ i : Fin K, z i • PiLp.single (lpExponent q) (β := fun _ ↦ ℝ) i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hz, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  refine ⟨v, fun w hw ↦ ?_, ?_⟩
  · rw [hv_eval w]
    calc g (WithLp.toLp (lpExponent q) w) ≤ ‖g (WithLp.toLp (lpExponent q) w)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖WithLp.toLp (lpExponent q) w‖ := g.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hgNorm (by simpa [lpNorm_def, ite_eq_right hq0] using hw)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [lpNorm_def, ite_eq_right hq0, ← hgVal', ← hv_eval]

/-- **Lemma `\ref{lipschitz}` (`\eqref{eq}`)**: on any convex set `S`, the exact $L_q$-Lipschitz
constant of `N.eval` is bounded above by `barLipschitzBound N q S`. -/
theorem lipschitzConstOn_eval_le_barLipschitzBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} (hS : Convex ℝ S) :
    lipschitzConstOn q N.eval S ≤ barLipschitzBound N q S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have h0 : lipschitzConstOn q N.eval ∅ ≤ 0 := lipschitzConstOn_le le_rfl fun _ hx ↦ hx.elim
    rw [barLipschitzBound_def]
    have hempty : {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
        (x : Fin p₀ → ℝ) (_ : x ∈ (∅ : Set (Fin p₀ → ℝ))) (J : Matrix (Fin p) (Fin p₀) ℝ)
        (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
        (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)} = ∅ := by
      ext; simp
    rw [hempty, Real.sSup_empty]; exact h0
  · obtain ⟨J₀, hJ₀⟩ := nonempty_clarkeJacobianMat_hidden N x₀
    have hbar_nn : 0 ≤ barLipschitzBound N q S :=
      le_csSup (bddAbove_barLipschitzSet N hq S)
        ⟨x₀, hx₀, J₀, hJ₀, 0, by simp, 0, fun _ _ ↦ by simp, by simp⟩
    refine lipschitzConstOn_le hbar_nn fun x₂ hx₂ x₁ hx₁ ↦ ?_
    by_cases hx12 : x₁ = x₂
    · subst hx12; simp
    · have hdx_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hx12)
      set d : ℝ := lpNorm q (x₂ - x₁)
      have hd_pos : 0 < d :=
        lt_of_le_of_ne (lpNorm_nonneg q _) (Ne.symm fun h0 ↦ hdx_ne ((lpNorm_eq_zero_iff hq).mp h0))
      let t : Fin p₀ → ℝ := d⁻¹ • (x₂ - x₁)
      have ht_norm : lpNorm q t ≤ 1 := by
        rw [lpNorm_smul, abs_of_pos (inv_pos.2 hd_pos), inv_mul_cancel₀ hd_pos.ne']
      obtain ⟨v, hv_dual, hv_eq⟩ := lpNorm_eq_dotProduct_dual hq (N.eval x₂ - N.eval x₁)
      let L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (N.Cᵀ *ᵥ v))
      let φ : EuclideanSpace ℝ (Fin p₀) → ℝ := L ∘ toEuclideanMap N.hidden
      have hφ_lip : ∀ z ∈ segment ℝ (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂),
          VariationalAnalysis.IsLocallyLipschitzAt φ z := fun z _ ↦
        VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
          ((L.lipschitzWith.comp (lipschitzWith_toEuclideanMap_hidden N)).locallyLipschitzAt z)
      have hne_lp : WithLp.toLp 2 x₁ ≠ WithLp.toLp 2 x₂ := fun h ↦ hx12 (congrArg WithLp.ofLp h)
      obtain ⟨z₀, hz₀_seg, ζ, hζ_sub, hlebourg⟩ :=
        VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hne_lp hφ_lip
      have hξ_mem : z₀.ofLp ∈ S := hS.openSegment_subset hx₁ hx₂ <| by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz₀_seg; exact ⟨a, b, ha, hb, hab, rfl⟩
      have hchain := VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt
        (G := toEuclideanMap N.hidden) (f := L) (L := L) univ_mem
        (lipschitzWith_toEuclideanMap_hidden N).lipschitzOnWith
        (L.hasStrictFDerivAt (x := toEuclideanMap N.hidden z₀))
      rw [hchain] at hζ_sub; obtain ⟨M, hM, rfl⟩ := hζ_sub
      set J : Matrix (Fin p) (Fin p₀) ℝ := VariationalAnalysis.euclideanCLMToMatrix p₀ p M
      have hJ_mem : J ∈ clarkeJacobianMat N.hidden z₀.ofLp := by
        rw [mem_clarkeJacobianMat_iff, LinearEquiv.symm_apply_apply]; exact hM
      have heval_eq : lpNorm q (N.eval x₂ - N.eval x₁) = d * (t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v))) := by
        have h1 : lpNorm q (N.eval x₂ - N.eval x₁) =
            (N.hidden x₂ - N.hidden x₁) ⬝ᵥ (N.Cᵀ *ᵥ v) := by
          rw [hv_eq, N.eval_sub_eq, dotProduct_mulVec_transpose]
        have h2 : (N.hidden x₂ - N.hidden x₁) ⬝ᵥ (N.Cᵀ *ᵥ v) =
            φ (WithLp.toLp 2 x₂) - φ (WithLp.toLp 2 x₁) := by
          simp only [φ, L, Function.comp_apply, toEuclideanMap_apply,
            innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
        have h3 : (L.comp M) (WithLp.toLp 2 x₂ - WithLp.toLp 2 x₁) =
            (x₂ - x₁) ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) := by
          have hMJ : (M (WithLp.toLp 2 (x₂ - x₁))).ofLp = J *ᵥ (x₂ - x₁) := by
            have := VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply J
              (WithLp.toLp 2 (x₂ - x₁))
            simpa [J] using this
          rw [← WithLp.toLp_sub, ContinuousLinearMap.comp_apply]
          simp only [L, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          have hdot : (∑ i : Fin p, (M (WithLp.toLp 2 (x₂ - x₁))).ofLp i * (N.Cᵀ *ᵥ v) i) =
              (J *ᵥ (x₂ - x₁)) ⬝ᵥ (N.Cᵀ *ᵥ v) := by rw [hMJ]; rfl
          rw [hdot, dotProduct_mulVec_transpose]
        rw [h1, h2, hlebourg, h3, show x₂ - x₁ = d • t from (smul_inv_smul₀ hd_pos.ne' _).symm,
          smul_dotProduct, smul_eq_mul]
      rw [heval_eq, mul_comm (barLipschitzBound N q S) d]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_barLipschitzSet N hq S)
        ⟨z₀.ofLp, hξ_mem, J, hJ_mem, t, ht_norm, v, hv_dual, rfl⟩) hd_pos.le

/-- Counterexample demonstrating why the dual-norm constraint `‖v‖_q^* ≤ 1` in `\eqref{eq}` and
`\eqref{lipmonf}` requires universal quantification over `w` (`‖w‖_q ≤ 1 → w ⬝ᵥ v ≤ 1`): if `w`
were quantified existentially (`∃ w, w ⬝ᵥ v ≤ 1 ∧ ‖w‖_q ≤ 1`), choosing `w = 0` leaves `v`
unbounded so the candidate set is not `BddAbove`. -/
theorem not_bddAbove_existential_w_barLipschitzSet :
    ¬ BddAbove {t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v)) |
      (x : Fin 2 → ℝ) (_ : x ∈ (univ : Set (Fin 2 → ℝ))) (J : Matrix (Fin 2) (Fin 2) ℝ)
      (_ : J ∈ clarkeJacobianMat witnessMonDEQ.hidden x) (t : Fin 2 → ℝ)
      (_ : lpNorm ⊤ t ≤ 1) (v : Fin 2 → ℝ) (w : Fin 2 → ℝ)
      (_ : w ⬝ᵥ v ≤ 1) (_ : lpNorm ⊤ w ≤ 1)} := by
  rintro ⟨B, hB⟩
  have h2 : witnessMonDEQ.hidden ![0, 0] = ![5 / 2, 3 / 2] := by
    symm; refine witnessMonDEQ.eq_hidden_of_fixedPoint ?_
    ext i; fin_cases i <;>
      (simp only [witnessMonDEQ_W, witnessMonDEQ_U, witnessMonDEQ_u, reluVec_apply, relu_def,
        Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)
  have hdiff_ne : witnessMonDEQ.eval ![1, 0] - witnessMonDEQ.eval ![0, 0] ≠ 0 := by
    intro h0
    have hc : (witnessMonDEQ.eval ![1, 0] - witnessMonDEQ.eval ![0, 0]) 0 = 0 := congrFun h0 0
    rw [Pi.sub_apply, sub_eq_zero, witnessMonDEQ_eval_at_x0, eval_def, h2] at hc
    simp [witnessMonDEQ_C, witnessMonDEQ_c] at hc; norm_num at hc
  have hpos_lip : 0 < lipschitzConstOn ⊤ witnessMonDEQ.eval univ := by
    by_contra hle; push Not at hle
    have heq0 := le_antisymm hle (lipschitzConstOn_nonneg ⊤ witnessMonDEQ.eval univ)
    have hbd := lpNorm_eval_sub_le_lipschitzConstOn witnessMonDEQ le_top
      (mem_univ ![1, 0]) (mem_univ ![0, 0])
    rw [heq0, zero_mul] at hbd
    exact hdiff_ne ((lpNorm_eq_zero_iff le_top).mp (le_antisymm hbd (lpNorm_nonneg _ _)))
  have hpos_bar : 0 < barLipschitzBound witnessMonDEQ ⊤ univ :=
    lt_of_lt_of_le hpos_lip
      (lipschitzConstOn_eval_le_barLipschitzBound witnessMonDEQ le_top convex_univ)
  obtain ⟨c, ⟨x, hx, J, hJ, t, ht, v₀, _, rfl⟩, hc_pos⟩ :
      ∃ c ∈ {t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v)) |
        (x : Fin 2 → ℝ) (_ : x ∈ (univ : Set (Fin 2 → ℝ))) (J : Matrix (Fin 2) (Fin 2) ℝ)
        (_ : J ∈ clarkeJacobianMat witnessMonDEQ.hidden x) (t : Fin 2 → ℝ)
        (_ : lpNorm ⊤ t ≤ 1) (v : Fin 2 → ℝ)
        (_ : ∀ w : Fin 2 → ℝ, lpNorm ⊤ w ≤ 1 → w ⬝ᵥ v ≤ 1)}, 0 < c := by
    by_contra hno; push Not at hno; rw [barLipschitzBound_def] at hpos_bar
    obtain ⟨J₀, hJ₀⟩ := nonempty_clarkeJacobianMat_hidden witnessMonDEQ ![1, 0]
    have h0mem : (0 : ℝ) ∈ {t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v)) |
        (x : Fin 2 → ℝ) (_ : x ∈ (univ : Set (Fin 2 → ℝ))) (J : Matrix (Fin 2) (Fin 2) ℝ)
        (_ : J ∈ clarkeJacobianMat witnessMonDEQ.hidden x) (t : Fin 2 → ℝ)
        (_ : lpNorm ⊤ t ≤ 1) (v : Fin 2 → ℝ)
        (_ : ∀ w : Fin 2 → ℝ, lpNorm ⊤ w ≤ 1 → w ⬝ᵥ v ≤ 1)} :=
      ⟨![1, 0], mem_univ _, J₀, hJ₀, 0, by simp, 0, fun _ _ ↦ by simp, by simp⟩
    linarith [csSup_le ⟨0, h0mem⟩ hno]
  let v : Fin 2 → ℝ := ((max B 0 + 1) / (t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v₀)))) • v₀
  have hmem := hB ⟨x, hx, J, hJ, t, ht, v, 0, by simp, by simp, rfl⟩
  have hval : t ⬝ᵥ (Jᵀ *ᵥ (witnessMonDEQ.Cᵀ *ᵥ v)) = max B 0 + 1 := by
    simp only [v, mulVec_smul, dotProduct_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hc_pos.ne'
  linarith [le_max_left B 0]

end LemmaLipschitz

/-! ### Bouligand Implicit Jacobian Equation (`\eqref{eq4}`) & Matrix Inversion (`\eqref{eq5}`) -/

section ImplicitJacobian

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z d : E) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ z + t • d) d s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h0 : (fun h : ℝ ↦ z + (s + h) • d - (z + s • d) - h • d) = fun _ ↦ 0 := by
    ext h; rw [add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left, sub_self]
  rw [h0]; exact Asymptotics.isLittleO_zero _ _

private lemma exists_reluSubgrad_fderiv_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hrf : DifferentiableAt ℝ (relu ∘ f) z) :
    ∃ s ∈ reluSubgrad (f z), fderiv ℝ (relu ∘ f) z = s • fderiv ℝ f z := by
  by_cases hz_neg : f z < 0
  · refine ⟨0, by simp [hz_neg], ?_⟩
    have hev : relu ∘ f =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      (hf.continuousAt.eventually (Iio_mem_nhds hz_neg)).mono fun y hy ↦ by
        simp [relu_def, max_eq_left (le_of_lt hy)]
    rw [hev.fderiv_eq, fderiv_const_apply, zero_smul]
  · by_cases hz_pos : 0 < f z
    · refine ⟨1, by simp [hz_pos], ?_⟩
      have hev : relu ∘ f =ᶠ[𝓝 z] f :=
        (hf.continuousAt.eventually (Ioi_mem_nhds hz_pos)).mono fun y hy ↦ by
          simp [relu_def, max_eq_right (le_of_lt hy)]
      rw [hev.fderiv_eq, one_smul]
    · have hz0 : f z = 0 := le_antisymm (not_lt.1 hz_pos) (not_lt.1 hz_neg)
      by_cases hL0 : fderiv ℝ f z = 0
      · refine ⟨0, by simp [hz0], ?_⟩
        have h0 : HasFDerivAt (relu ∘ f) (0 : E →L[ℝ] ℝ) z := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hf0 := hasFDerivAt_iff_isLittleO_nhds_zero.1 (hL0 ▸ hf.hasFDerivAt)
          refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
          filter_upwards [Asymptotics.isLittleO_iff.1 hf0 hc] with h hh
          simp only [zero_apply, sub_zero, Function.comp_apply, Real.norm_eq_abs] at hh ⊢
          calc |relu (f (z + h)) - relu (f z)|
              ≤ |f (z + h) - f z| := by
                rw [relu_def, relu_def, max_comm 0 (f (z + h)), max_comm 0 (f z)]
                exact abs_max_sub_max_le_abs _ _ 0
            _ ≤ c * ‖h‖ := hh
        rw [h0.fderiv, hL0, zero_smul]
      · exfalso
        obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ f z v ≠ 0 := by
          by_contra hall; push Not at hall; exact hL0 (ContinuousLinearMap.ext hall)
        let d : E := if 0 < fderiv ℝ f z v then v else -v
        have hd_pos : 0 < fderiv ℝ f z d := by
          dsimp [d]; split_ifs with hpos
          · exact hpos
          · rw [map_neg, neg_pos]; exact lt_of_le_of_ne (not_lt.1 hpos) hv
        have hz0d : z + (0 : ℝ) • d = z := by simp
        have hf0 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • d) := by
          rw [hz0d]; exact hf.hasFDerivAt
        have hrf0 : HasFDerivAt (relu ∘ f) (fderiv ℝ (relu ∘ f) z) (z + (0 : ℝ) • d) := by
          rw [hz0d]; exact hrf.hasFDerivAt
        have hg1 : HasDerivAt (fun t : ℝ ↦ f (z + t • d)) (fderiv ℝ f z d) 0 := by
          simpa [Function.comp_def] using
            (hf0.comp (0 : ℝ) (hasDerivAt_line z d 0).hasFDerivAt).hasDerivAt
        have hg2 : HasDerivAt (fun t : ℝ ↦ relu (f (z + t • d)))
            (fderiv ℝ (relu ∘ f) z d) 0 := by
          simpa [Function.comp_def] using
            (hrf0.comp (0 : ℝ) (hasDerivAt_line z d 0).hasFDerivAt).hasDerivAt
        have ho1 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hg1)
          (half_pos hd_pos)
        have hpos_lower : fderiv ℝ f z d / 4 ≤ fderiv ℝ (relu ∘ f) z d := by
          have ho2 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hg2)
            (by linarith : 0 < fderiv ℝ f z d / 4)
          obtain ⟨t, ht_pos, ht1, ht2⟩ :=
            Filter.Eventually.exists
              (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
                (Filter.Eventually.and (ho1.filter_mono nhdsWithin_le_nhds)
                  (ho2.filter_mono nhdsWithin_le_nhds)))
          have ht0 : 0 < t := ht_pos
          simp only [zero_add, zero_smul, add_zero, hz0, relu_def, max_self, sub_zero,
            smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht0] at ht1 ht2
          have hft : 0 < f (z + t • d) := by nlinarith [(abs_le.1 ht1).1]
          rw [max_eq_right hft.le] at ht2
          have hmul : t * (fderiv ℝ f z d / 4) ≤ t * fderiv ℝ (relu ∘ f) z d := by
            nlinarith [(abs_le.1 ht1).1, (abs_le.1 ht2).2]
          exact le_of_mul_le_mul_left hmul ht0
        have h_eq_for_neg (δ : ℝ) (hδ : 0 < δ) : |fderiv ℝ (relu ∘ f) z d| ≤ δ := by
          have ho2 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hg2) hδ
          obtain ⟨t, ht_neg, ht1, ht2⟩ :=
            Filter.Eventually.exists
              (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))
                (Filter.Eventually.and (ho1.filter_mono nhdsWithin_le_nhds)
                  (ho2.filter_mono nhdsWithin_le_nhds)))
          have ht0 : t < 0 := ht_neg
          have htabs : |t| = -t := abs_of_neg ht0
          simp only [zero_add, zero_smul, add_zero, hz0, relu_def, max_self, sub_zero,
            smul_eq_mul, Real.norm_eq_abs, htabs] at ht1 ht2
          have hft : f (z + t • d) < 0 := by nlinarith [(abs_le.1 ht1).2]
          rw [max_eq_left hft.le, zero_sub, abs_neg, abs_mul, htabs] at ht2
          exact le_of_mul_le_mul_left (by linarith) (neg_pos.2 ht0)
        have h2 : fderiv ℝ (relu ∘ f) z d = 0 :=
          abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ by
            simpa using h_eq_for_neg ε hε)
        linarith

/-- Every matrix in the Clarke generalized Jacobian of `reluVec` at `a` is diagonal with
diagonal vector in `reluVecSubgrad a`. -/
theorem clarkeJacobianMat_reluVec_subset_diagonal {p : ℕ} (a : Fin p → ℝ)
    {Y : Matrix (Fin p) (Fin p) ℝ} (hY : Y ∈ clarkeJacobianMat (reluVec (n := p)) a) :
    ∃ s ∈ reluVecSubgrad a, Y = Matrix.diagonal s := by
  let diagSet : Set (Matrix (Fin p) (Fin p) ℝ) :=
    {D | ∃ s ∈ reluVecSubgrad a, D = Matrix.diagonal s}
  have hconv_sub : Convex ℝ (reluVecSubgrad a) := by
    intro s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁ hc₂ hsum i
    have h1 := hs₁ i; have h2 := hs₂ i
    rw [reluSubgrad_def] at h1 h2 ⊢; split_ifs at h1 h2 ⊢
    · rw [mem_singleton_iff] at h1 h2 ⊢; simp [h1, h2]
    · rw [mem_singleton_iff] at h1 h2 ⊢; simp [h1, h2, hsum]
    · exact ⟨add_nonneg (mul_nonneg hc₁ h1.1) (mul_nonneg hc₂ h2.1),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h1.2, h2.2]⟩
  have hdiag_lin : diagSet = (diagMatCLM p).toLinearMap '' reluVecSubgrad a := by
    ext D; simp [diagSet, diagMatCLM, eq_comm]
  have hconv : Convex ℝ diagSet := by
    rw [hdiag_lin]; exact hconv_sub.linear_image (diagMatCLM p).toLinearMap
  rw [clarkeJacobianMat_eq_convexHull_bouligandJacobianMat] at hY
  refine convexHull_min (s := bouligandJacobianMat (reluVec (n := p)) a) (t := diagSet) ?_ hconv hY
  rintro Y₀ ⟨M₀, ⟨u, hux, hud, huf⟩, rfl⟩
  let Yk (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
    VariationalAnalysis.euclideanCLMToMatrix p p (fderiv ℝ (toEuclideanMap reluVec) (u k))
  have hYk_lim : Tendsto Yk atTop (𝓝 (VariationalAnalysis.euclideanCLMToMatrix p p M₀)) :=
    ((VariationalAnalysis.euclideanCLMToMatrix p p).toContinuousLinearEquiv.continuous.tendsto
      M₀).comp huf
  have hsk_ex : ∀ k : ℕ, ∃ sk ∈ reluVecSubgrad (u k).ofLp, Yk k = Matrix.diagonal sk := by
    intro k
    have hcoord (i : Fin p) : ∃ si ∈ reluSubgrad ((u k).ofLp i),
        fderiv ℝ (relu ∘ fun z : EuclideanSpace ℝ (Fin p) ↦ z i) (u k) =
          si • EuclideanSpace.proj i := by
      obtain ⟨si, hsi, hfd⟩ := exists_reluSubgrad_fderiv_comp
        (EuclideanSpace.proj i).differentiableAt
        ((EuclideanSpace.proj i).differentiableAt.comp (u k) (hud k))
      refine ⟨si, hsi, ?_⟩
      change fderiv ℝ (relu ∘ ⇑(EuclideanSpace.proj i)) (u k) = si • EuclideanSpace.proj i
      rw [hfd, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).fderiv]
    choose sk hsk hsk_fd using hcoord
    refine ⟨sk, hsk, ?_⟩
    ext i j; dsimp only [Yk]
    rw [VariationalAnalysis.euclideanCLMToMatrix_apply, Matrix.diagonal_apply]
    have hij := DFunLike.congr_fun (hsk_fd i) (EuclideanSpace.single j (1 : ℝ))
    have hleft : fderiv ℝ (relu ∘ fun z : EuclideanSpace ℝ (Fin p) ↦ z i) (u k)
        (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (toEuclideanMap reluVec) (u k) (EuclideanSpace.single j (1 : ℝ)) i :=
      DFunLike.congr_fun
        ((EuclideanSpace.proj i).hasFDerivAt.comp (u k) (hud k).hasFDerivAt).fderiv
        (EuclideanSpace.single j (1 : ℝ))
    rw [← hleft, hij]
    simp [EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply]
  choose sk hsk_mem hsk_eq using hsk_ex
  obtain ⟨s, _, φ, hφ, hs_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      fun k i _ ↦ reluSubgrad_subset_Icc _ (hsk_mem k i)
  have hu_lim : Tendsto (fun k ↦ (u (φ k)).ofLp) atTop (𝓝 a) :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).tendsto (WithLp.toLp 2 a)).comp
      (hux.comp hφ.tendsto_atTop)
  have hs_in : s ∈ reluVecSubgrad a := by
    rw [mem_reluVecSubgrad_iff_poly]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact isClosed_Iic.mem_of_tendsto
        (((continuous_apply i).tendsto s |>.comp hs_lim).mul
          (((continuous_apply i).tendsto s |>.comp hs_lim).sub tendsto_const_nhds))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).1 i)
    · exact isClosed_Ici.mem_of_tendsto
        (((continuous_apply i).tendsto a |>.comp hu_lim).mul
          ((continuous_apply i).tendsto s |>.comp hs_lim))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).2.1 i)
    · exact isClosed_Ici.mem_of_tendsto
        (((continuous_apply i).tendsto a |>.comp hu_lim).mul
          (((continuous_apply i).tendsto s |>.comp hs_lim).sub tendsto_const_nhds))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).2.2 i)
  have hdiag_lim : Tendsto (fun k ↦ Matrix.diagonal (sk (φ k))) atTop (𝓝 (Matrix.diagonal s)) := by
    simpa [Function.comp_def, diagMatCLM] using ((diagMatCLM p).continuous.tendsto s).comp hs_lim
  refine ⟨s, hs_in, tendsto_nhds_unique (hYk_lim.comp hφ.tendsto_atTop)
    (hdiag_lim.congr fun k ↦ (hsk_eq (φ k)).symm)⟩

/-- **Repaired Implicit Jacobian Inclusion (`\eqref{eq4}`)**: every Bouligand limiting Jacobian
`J ∈ bouligandJacobianMat N.hidden x` satisfies `J = Matrix.diagonal s * (N.W * J + N.U)` for
some subgradient `s ∈ reluVecSubgrad (N.W *ᵥ N.hidden x + N.U *ᵥ x + N.u)`. -/
theorem mem_bouligandJacobianMat_hidden_imp {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (x : Fin p₀ → ℝ) {J : Matrix (Fin p) (Fin p₀) ℝ}
    (hJ : J ∈ bouligandJacobianMat N.hidden x) :
    ∃ s ∈ reluVecSubgrad (N.W *ᵥ N.hidden x + N.U *ᵥ x + N.u),
      J = Matrix.diagonal s * (N.W * J + N.U) := by
  rw [mem_bouligandJacobianMat_iff] at hJ
  obtain ⟨u, hux, hud, huf⟩ := hJ
  let Jk (k : ℕ) : Matrix (Fin p) (Fin p₀) ℝ :=
    VariationalAnalysis.euclideanCLMToMatrix p₀ p (fderiv ℝ (toEuclideanMap N.hidden) (u k))
  have hJk_lim : Tendsto Jk atTop (𝓝 J) := by
    have h1 :=
      ((VariationalAnalysis.euclideanCLMToMatrix p₀ p).toContinuousLinearEquiv.continuous.tendsto
        ((VariationalAnalysis.euclideanCLMToMatrix p₀ p).symm J)).comp huf
    simpa [Jk, Function.comp_def] using h1
  let aff (z : EuclideanSpace ℝ (Fin p₀)) : Fin p → ℝ :=
    N.W *ᵥ N.hidden z.ofLp + N.U *ᵥ z.ofLp + N.u
  let W_clm : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    N.W.toEuclideanLin.toContinuousLinearMap
  let U_clm : EuclideanSpace ℝ (Fin p₀) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    N.U.toEuclideanLin.toContinuousLinearMap
  have haff_eq (i : Fin p) : (fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) =
      (EuclideanSpace.proj i) ∘
        (fun z ↦ W_clm (toEuclideanMap N.hidden z) + U_clm z + WithLp.toLp 2 N.u) := by
    ext z; rfl
  have haff_diff (k : ℕ) (i : Fin p) : DifferentiableAt ℝ (fun z ↦ aff z i) (u k) := by
    rw [haff_eq i]
    exact (EuclideanSpace.proj i).differentiableAt.comp (u k)
      (((W_clm.differentiableAt.comp (u k) (hud k)).add U_clm.differentiableAt).add_const _)
  have hsk_ex : ∀ k : ℕ, ∃ sk ∈ reluVecSubgrad (aff (u k)),
      Jk k = Matrix.diagonal sk * (N.W * Jk k + N.U) := by
    intro k
    have hcoord (i : Fin p) : ∃ si ∈ reluSubgrad (aff (u k) i),
        fderiv ℝ (relu ∘ fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) (u k) =
          si • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) (u k) := by
      have hcomp : DifferentiableAt ℝ
          (relu ∘ fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) (u k) := by
        have heq : (relu ∘ fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) =
            fun z ↦ (toEuclideanMap N.hidden z) i := by
          ext z; exact (congrFun (N.hidden_eq z.ofLp) i).symm
        rw [heq]; exact (EuclideanSpace.proj i).differentiableAt.comp (u k) (hud k)
      exact exists_reluSubgrad_fderiv_comp (haff_diff k i) hcomp
    choose sk hsk hsk_fd using hcoord
    refine ⟨sk, hsk, ?_⟩
    ext i j; dsimp only [Jk]
    rw [VariationalAnalysis.euclideanCLMToMatrix_apply, Matrix.diagonal_mul, Matrix.add_apply,
      Matrix.mul_apply]
    have hleft : fderiv ℝ (relu ∘ fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) (u k)
        (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (toEuclideanMap N.hidden) (u k) (EuclideanSpace.single j (1 : ℝ)) i := by
      have heq : (relu ∘ fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) =
          fun z ↦ (toEuclideanMap N.hidden z) i := by
        ext z; exact (congrFun (N.hidden_eq z.ofLp) i).symm
      rw [heq]
      exact DFunLike.congr_fun
        ((EuclideanSpace.proj i).hasFDerivAt.comp (u k) (hud k).hasFDerivAt).fderiv
        (EuclideanSpace.single j (1 : ℝ))
    have hright : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) (u k)
        (EuclideanSpace.single j (1 : ℝ)) =
        (∑ l : Fin p, N.W i l * Jk k l j) + N.U i j := by
      let L_aff : EuclideanSpace ℝ (Fin p₀) →L[ℝ] ℝ :=
        (EuclideanSpace.proj i).comp
          (W_clm.comp (fderiv ℝ (toEuclideanMap N.hidden) (u k)) + U_clm)
      have hhas : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p₀) ↦ aff z i) L_aff (u k) := by
        rw [haff_eq i]
        exact (EuclideanSpace.proj i).hasFDerivAt.comp (u k)
          (((W_clm.hasFDerivAt.comp (u k) (hud k).hasFDerivAt).add U_clm.hasFDerivAt).add_const _)
      rw [hhas.fderiv]
      have hMj : (fderiv ℝ (toEuclideanMap N.hidden) (u k) (EuclideanSpace.single j (1 : ℝ))).ofLp =
          Jk k *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp := by
        have := VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply (Jk k)
          (EuclideanSpace.single j (1 : ℝ))
        simpa [Jk] using this
      simp only [L_aff, ContinuousLinearMap.comp_apply, add_apply, EuclideanSpace.proj]
      change (N.W *ᵥ (fderiv ℝ (toEuclideanMap N.hidden) (u k)
        (EuclideanSpace.single j (1 : ℝ))).ofLp) i +
        (N.U *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
      rw [hMj]; simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]
    have hij := DFunLike.congr_fun (hsk_fd i) (EuclideanSpace.single j (1 : ℝ))
    rw [← hleft, hij, smul_apply, smul_eq_mul, hright]
  choose sk hsk_mem hsk_eq using hsk_ex
  obtain ⟨s, _, φ, hφ, hs_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      fun k i _ ↦ reluSubgrad_subset_Icc _ (hsk_mem k i)
  let x₀_bar : Fin p → ℝ := N.W *ᵥ N.hidden x + N.U *ᵥ x + N.u
  have haff_lim : Tendsto (fun k ↦ aff (u (φ k))) atTop (𝓝 x₀_bar) := by
    have hcont : Continuous aff := by
      have hh : Continuous (fun z : EuclideanSpace ℝ (Fin p₀) ↦ N.hidden z.ofLp) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp
          (lipschitzWith_toEuclideanMap_hidden N).continuous
      have hof : Continuous (fun z : EuclideanSpace ℝ (Fin p₀) ↦ z.ofLp) :=
        PiLp.continuous_ofLp 2 (fun _ : Fin p₀ ↦ ℝ)
      exact ((N.W.mulVecLin.toContinuousLinearMap.continuous.comp hh).add
        (N.U.mulVecLin.toContinuousLinearMap.continuous.comp hof)).add continuous_const
    exact (hcont.tendsto (WithLp.toLp 2 x)).comp (hux.comp hφ.tendsto_atTop)
  have hs_in : s ∈ reluVecSubgrad x₀_bar := by
    rw [mem_reluVecSubgrad_iff_poly]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact isClosed_Iic.mem_of_tendsto
        (((continuous_apply i).tendsto s |>.comp hs_lim).mul
          (((continuous_apply i).tendsto s |>.comp hs_lim).sub tendsto_const_nhds))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).1 i)
    · exact isClosed_Ici.mem_of_tendsto
        (((continuous_apply i).tendsto x₀_bar |>.comp haff_lim).mul
          ((continuous_apply i).tendsto s |>.comp hs_lim))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).2.1 i)
    · exact isClosed_Ici.mem_of_tendsto
        (((continuous_apply i).tendsto x₀_bar |>.comp haff_lim).mul
          (((continuous_apply i).tendsto s |>.comp hs_lim).sub tendsto_const_nhds))
        (.of_forall fun k ↦ ((mem_reluVecSubgrad_iff_poly _ _).1 (hsk_mem (φ k))).2.2 i)
  have hrhs_lim : Tendsto (fun k ↦ Matrix.diagonal (sk (φ k)) * (N.W * Jk (φ k) + N.U)) atTop
      (𝓝 (Matrix.diagonal s * (N.W * J + N.U))) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsi : Tendsto (fun k ↦ sk (φ k) i) atTop (𝓝 (s i)) :=
      ((continuous_apply i).tendsto s).comp hs_lim
    have hJk_sub := hJk_lim.comp hφ.tendsto_atTop
    have hsum : Tendsto (fun k ↦ ∑ l : Fin p, N.W i l * Jk (φ k) l j) atTop
        (𝓝 (∑ l : Fin p, N.W i l * J l j)) := by
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simp
      | @insert a s_fin ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul
          (((continuous_apply j).comp (continuous_apply a)).tendsto J |>.comp hJk_sub)).add ih
    exact hsi.mul (hsum.add tendsto_const_nhds)
  refine ⟨s, hs_in, tendsto_nhds_unique (hJk_lim.comp hφ.tendsto_atTop)
    (hrhs_lim.congr fun k ↦ (hsk_eq (φ k)).symm)⟩

/-- Nonsingularity (`IsUnit`) of `1 - Matrix.diagonal s * N.W` whenever `0 ≤ s i ≤ 1` for all `i`,
via strong monotonicity of `1 - N.W` (`\eqref{eq5}`). -/
theorem isUnit_one_sub_diagonal_mul_W {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s : Fin p → ℝ} (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1) :
    IsUnit (1 - Matrix.diagonal s * N.W) := by
  let A : Matrix (Fin p) (Fin p) ℝ := 1 - Matrix.diagonal s * N.W
  have hker : ∀ h : Fin p → ℝ, A *ᵥ h = 0 → h = 0 := by
    intro h hh
    have hcoord (i : Fin p) : h i = s i * (N.W *ᵥ h) i := by
      have hi := congrFun hh i
      simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
        Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec, sub_eq_zero] at hi
      exact hi
    have hdot_le : h ⬝ᵥ ((1 - N.W) *ᵥ h) ≤ 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [Pi.sub_apply, hcoord i]
      have hfactor : s i * (N.W *ᵥ h) i * (s i * (N.W *ᵥ h) i - (N.W *ᵥ h) i) =
          s i * (s i - 1) * ((N.W *ᵥ h) i) ^ 2 := by ring
      rw [hfactor]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hs i).1 (sub_nonpos.2 (hs i).2)) (sq_nonneg _)
    have hhh_zero : h ⬝ᵥ h = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right ((N.stronglyMonotone h).trans hdot_le) N.m_pos)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    ext i
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1
      hhh_zero i (Finset.mem_univ i))
  have hdet : A.det ≠ 0 := fun hd ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv_ne (hker v hv0)
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Nonsingularity (`IsUnit`) of `1 - N.Wᵀ * Matrix.diagonal s` whenever `0 ≤ s i ≤ 1` for all `i`.
-/
theorem isUnit_one_sub_W_transpose_mul_diagonal {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s : Fin p → ℝ} (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1) :
    IsUnit (1 - N.Wᵀ * Matrix.diagonal s) := by
  have htrans : (1 - Matrix.diagonal s * N.W)ᵀ = 1 - N.Wᵀ * Matrix.diagonal s := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [← htrans, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_one_sub_diagonal_mul_W N hs

/-- Vector-matrix product reduction (`\eqref{eq5}`): from `J = diag(s) * (W * J + U)` with
`0 ≤ s i ≤ 1`, setting `r := (1 - Wᵀ * diag(s))⁻¹ *ᵥ (Cᵀ *ᵥ v)` and `y := diag(s) *ᵥ r` yields
`r - Wᵀ *ᵥ y = Cᵀ *ᵥ v` and `Jᵀ *ᵥ (Cᵀ *ᵥ v) = Uᵀ *ᵥ y`. -/
theorem exists_adjoint_eq_of_diagonal_implicit {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s : Fin p → ℝ} (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1)
    {J : Matrix (Fin p) (Fin p₀) ℝ} (hJ : J = Matrix.diagonal s * (N.W * J + N.U))
    (v : Fin K → ℝ) :
    ∃ r y : Fin p → ℝ,
      r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v ∧ y = Matrix.diagonal s *ᵥ r ∧
      Jᵀ *ᵥ (N.Cᵀ *ᵥ v) = N.Uᵀ *ᵥ y := by
  let M : Matrix (Fin p) (Fin p) ℝ := 1 - N.Wᵀ * Matrix.diagonal s
  have hMdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_one_sub_W_transpose_mul_diagonal N hs)
  let r : Fin p → ℝ := M⁻¹ *ᵥ (N.Cᵀ *ᵥ v)
  let y : Fin p → ℝ := Matrix.diagonal s *ᵥ r
  refine ⟨r, y, ?_, rfl, ?_⟩
  · have hry : r - N.Wᵀ *ᵥ y = M *ᵥ r := by
      simp only [y, M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hry]; dsimp [r]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  · have hJT_mul : Jᵀ * M = N.Uᵀ * Matrix.diagonal s := by
      have hJT : Jᵀ = Jᵀ * N.Wᵀ * Matrix.diagonal s + N.Uᵀ * Matrix.diagonal s := by
        calc Jᵀ = (Matrix.diagonal s * (N.W * J + N.U))ᵀ := congrArg Matrix.transpose hJ
          _ = (N.W * J + N.U)ᵀ * Matrix.diagonal s := by
              rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          _ = (Jᵀ * N.Wᵀ + N.Uᵀ) * Matrix.diagonal s := by
              rw [Matrix.transpose_add, Matrix.transpose_mul]
          _ = Jᵀ * N.Wᵀ * Matrix.diagonal s + N.Uᵀ * Matrix.diagonal s := by
              rw [Matrix.add_mul]
      calc Jᵀ * M = Jᵀ * (1 - N.Wᵀ * Matrix.diagonal s) := rfl
        _ = Jᵀ - Jᵀ * N.Wᵀ * Matrix.diagonal s := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = N.Uᵀ * Matrix.diagonal s := sub_eq_iff_eq_add'.mpr hJT
    have hCv : N.Cᵀ *ᵥ v = M *ᵥ r := by
      dsimp [r]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
    rw [hCv, Matrix.mulVec_mulVec, hJT_mul, ← Matrix.mulVec_mulVec]

end ImplicitJacobian

/-! ### Appendix A.2 Norm Bounds, Redundant Polynomial Identities (`\eqref{lipmonc}`), Table 1 -/

section AppendixA2AndTable1

/-- Appendix A.2 sharp $L_2$ norm bound on `y`: when `0 ≤ s i ≤ 1`, `y = diag(s) *ᵥ r`, and
`r - Wᵀ *ᵥ y = Cᵀ *ᵥ v`, we have `‖y‖₂ ≤ (‖C‖₂ / m) · ‖v‖₂`. -/
theorem lpNorm_two_y_le_of_adjoint_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s y r : Fin p → ℝ} {v : Fin K → ℝ}
    (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1) (hy : y = Matrix.diagonal s *ᵥ r)
    (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    lpNorm 2 y ≤ (matrixLpOpNorm 2 N.C / N.m) * lpNorm 2 v := by
  have hy_le_r : y ⬝ᵥ y ≤ y ⬝ᵥ r := by
    rw [dotProduct, dotProduct]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi : y i = s i * r i := by simp [hy, Matrix.mulVec_diagonal]
    have hpos : 0 ≤ s i * (1 - s i) * r i ^ 2 :=
      mul_nonneg (mul_nonneg (hs i).1 (sub_nonneg.2 (hs i).2)) (sq_nonneg _)
    rw [hyi]
    linarith [show s i * r i * r i - s i * r i * (s i * r i) = s i * (1 - s i) * r i ^ 2 by ring]
  have hr_eq : r = N.Wᵀ *ᵥ y + N.Cᵀ *ᵥ v := sub_eq_iff_eq_add'.mp hry
  have hquad : y ⬝ᵥ ((1 - N.W) *ᵥ y) ≤ (N.C *ᵥ y) ⬝ᵥ v := by
    have hWy : y ⬝ᵥ (N.Wᵀ *ᵥ y) = y ⬝ᵥ (N.W *ᵥ y) :=
      (dotProduct_mulVec_transpose N.W y y).symm.trans (dotProduct_comm _ _)
    have hCy : y ⬝ᵥ (N.Cᵀ *ᵥ v) = (N.C *ᵥ y) ⬝ᵥ v := (dotProduct_mulVec_transpose N.C y v).symm
    have hyr' : y ⬝ᵥ r = y ⬝ᵥ (N.W *ᵥ y) + (N.C *ᵥ y) ⬝ᵥ v := by
      rw [hr_eq, dotProduct_add, hWy, hCy]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; linarith
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  have hy_sq : y ⬝ᵥ y = lpNorm 2 y ^ 2 := by
    rw [lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp [dotProduct, sq]
  have hmon : N.m * lpNorm 2 y ^ 2 ≤ matrixLpOpNorm 2 N.C * lpNorm 2 y * lpNorm 2 v := by
    calc N.m * lpNorm 2 y ^ 2 = N.m * (y ⬝ᵥ y) := by rw [hy_sq]
      _ ≤ y ⬝ᵥ ((1 - N.W) *ᵥ y) := N.stronglyMonotone y
      _ ≤ (N.C *ᵥ y) ⬝ᵥ v := hquad
      _ ≤ lpNorm 2 (N.C *ᵥ y) * lpDualNorm 2 v := dotProduct_le_lpNorm_mul_lpDualNorm h2 _ _
      _ = lpNorm 2 (N.C *ᵥ y) * lpNorm 2 v := by rw [lpDualNorm_two]
      _ ≤ (matrixLpOpNorm 2 N.C * lpNorm 2 y) * lpNorm 2 v :=
          mul_le_mul_of_nonneg_right (lpNorm_mulVec_le h2 N.C y) (lpNorm_nonneg 2 v)
  by_cases hy0 : lpNorm 2 y = 0
  · rw [hy0]
    exact mul_nonneg (div_nonneg (matrixLpOpNorm_nonneg h2 N.C) N.m_pos.le) (lpNorm_nonneg 2 v)
  · have hy_pos : 0 < lpNorm 2 y := lt_of_le_of_ne (lpNorm_nonneg 2 y) (Ne.symm hy0)
    have hcancel : N.m * lpNorm 2 y ≤ matrixLpOpNorm 2 N.C * lpNorm 2 v :=
      le_of_mul_le_mul_left (by nlinarith [hmon]) hy_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ N.m_pos]; linarith

/-- Appendix A.2 corollary when `1 ≤ N.m`: `‖y‖₂ ≤ ‖C‖₂ · ‖v‖₂`. -/
theorem lpNorm_two_y_le_of_adjoint_eq_of_one_le_m {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    (hm : 1 ≤ N.m) {s y r : Fin p → ℝ} {v : Fin K → ℝ}
    (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1) (hy : y = Matrix.diagonal s *ᵥ r)
    (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    lpNorm 2 y ≤ matrixLpOpNorm 2 N.C * lpNorm 2 v := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  calc lpNorm 2 y ≤ (matrixLpOpNorm 2 N.C / N.m) * lpNorm 2 v :=
        lpNorm_two_y_le_of_adjoint_eq N hs hy hry
    _ ≤ matrixLpOpNorm 2 N.C * lpNorm 2 v :=
        mul_le_mul_of_nonneg_right (div_le_self (matrixLpOpNorm_nonneg h2 N.C) hm)
          (lpNorm_nonneg 2 v)

/-- Appendix A.2 sharp $L_2$ norm bound on `r`: when `0 ≤ s i ≤ 1`, `y = diag(s) *ᵥ r`, and
`r - Wᵀ *ᵥ y = Cᵀ *ᵥ v`, we have `‖r‖₂ ≤ (1 + ‖W‖₂ / m) · ‖C‖₂ · ‖v‖₂`. -/
theorem lpNorm_two_r_le_of_adjoint_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s y r : Fin p → ℝ} {v : Fin K → ℝ}
    (hs : ∀ i : Fin p, s i ∈ Set.Icc 0 1) (hy : y = Matrix.diagonal s *ᵥ r)
    (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    lpNorm 2 r ≤ (1 + matrixLpOpNorm 2 N.W / N.m) * matrixLpOpNorm 2 N.C * lpNorm 2 v := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  have hW_trans : matrixLpOpNorm 2 N.Wᵀ = matrixLpOpNorm 2 N.W := by
    rw [matrixLpOpNorm_transpose_dual h2 N.W, matrixLpDualOpNorm_def, matrixLpOpNorm_def]
    simp only [lpDualNorm_two]
  have hC_trans : matrixLpOpNorm 2 N.Cᵀ = matrixLpOpNorm 2 N.C := by
    rw [matrixLpOpNorm_transpose_dual h2 N.C, matrixLpDualOpNorm_def, matrixLpOpNorm_def]
    simp only [lpDualNorm_two]
  have hr_eq : r = N.Wᵀ *ᵥ y + N.Cᵀ *ᵥ v := sub_eq_iff_eq_add'.mp hry
  have hy_bd := lpNorm_two_y_le_of_adjoint_eq N hs hy hry
  rw [hr_eq]
  calc lpNorm 2 (N.Wᵀ *ᵥ y + N.Cᵀ *ᵥ v)
      ≤ lpNorm 2 (N.Wᵀ *ᵥ y) + lpNorm 2 (N.Cᵀ *ᵥ v) := lpNorm_add_le h2 _ _
    _ ≤ matrixLpOpNorm 2 N.Wᵀ * lpNorm 2 y + matrixLpOpNorm 2 N.Cᵀ * lpNorm 2 v :=
        add_le_add (lpNorm_mulVec_le h2 N.Wᵀ y) (lpNorm_mulVec_le h2 N.Cᵀ v)
    _ ≤ matrixLpOpNorm 2 N.W * ((matrixLpOpNorm 2 N.C / N.m) * lpNorm 2 v) +
          matrixLpOpNorm 2 N.C * lpNorm 2 v := by
        rw [hW_trans, hC_trans]; gcongr; exact matrixLpOpNorm_nonneg h2 N.W
    _ = (1 + matrixLpOpNorm 2 N.W / N.m) * matrixLpOpNorm 2 N.C * lpNorm 2 v := by ring

/-- Appendix A.2 redundant coordinatewise product identity with `s` (`\eqref{lipmonc}`). -/
theorem adjoint_eq_mul_s_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {s y r : Fin p → ℝ} {v : Fin K → ℝ} (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    s * (r - N.Wᵀ *ᵥ y) = s * (N.Cᵀ *ᵥ v) := congrArg (s * ·) hry

/-- Appendix A.2 redundant coordinatewise product identity with `z` (`\eqref{lipmonc}`). -/
theorem adjoint_eq_mul_z_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {z y r : Fin p → ℝ} {v : Fin K → ℝ} (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    z * (r - N.Wᵀ *ᵥ y) = z * (N.Cᵀ *ᵥ v) := congrArg (z * ·) hry

/-- Appendix A.2 redundant coordinatewise product identity with `y` (`\eqref{lipmonc}`). -/
theorem adjoint_eq_mul_y_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {y r : Fin p → ℝ} {v : Fin K → ℝ} (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    y * (r - N.Wᵀ *ᵥ y) = y * (N.Cᵀ *ᵥ v) := congrArg (y * ·) hry

/-- Appendix A.2 redundant coordinatewise product identity with `r` (`\eqref{lipmonc}`). -/
theorem adjoint_eq_mul_r_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {y r : Fin p → ℝ} {v : Fin K → ℝ} (hry : r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v) :
    r * (r - N.Wᵀ *ᵥ y) = r * (N.Cᵀ *ᵥ v) := congrArg (r * ·) hry

/-- Number of polynomial variables `(t, x, s, z, y, r, v, w)` in the Lipschitz Model (`Table 1`,
line 233): `2 * p₀ + 4 * p + 2 * K`. -/
@[expose] def lipMonVarCount (p₀ p K : ℕ) : ℕ := 2 * p₀ + 4 * p + 2 * K

/-- Definitional expansion of `lipMonVarCount`. -/
lemma lipMonVarCount_def (p₀ p K : ℕ) : lipMonVarCount p₀ p K = 2 * p₀ + 4 * p + 2 * K := rfl

/-- Maximum PSD matrix dimension in Shor's order-1 relaxation of the Lipschitz Model (`Table 1`,
line 234): `1 + 2 * p₀ + 4 * p + 2 * K`. -/
@[expose] def lipMonShorMatrixDim (p₀ p K : ℕ) : ℕ := 1 + 2 * p₀ + 4 * p + 2 * K

/-- Definitional expansion of `lipMonShorMatrixDim`. -/
lemma lipMonShorMatrixDim_def (p₀ p K : ℕ) :
    lipMonShorMatrixDim p₀ p K = 1 + 2 * p₀ + 4 * p + 2 * K := rfl

/-- Table 1 variable count and Shor PSD Gram matrix size for the Lipschitz Model variable index
type `((Fin p₀ ⊕ Fin p₀) ⊕ (Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin p)) ⊕ (Fin K ⊕ Fin K)`. -/
theorem card_boundedDegreeIndex_lipMon (p₀ p K : ℕ) :
    Fintype.card (((Fin p₀ ⊕ Fin p₀) ⊕ (Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin p)) ⊕ (Fin K ⊕ Fin K)) =
      lipMonVarCount p₀ p K ∧
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex
      (((Fin p₀ ⊕ Fin p₀) ⊕ (Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin p)) ⊕ (Fin K ⊕ Fin K)) 1) =
      lipMonShorMatrixDim p₀ p K := by
  have hvars :
      Fintype.card (((Fin p₀ ⊕ Fin p₀) ⊕ (Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin p)) ⊕ (Fin K ⊕ Fin K)) =
        lipMonVarCount p₀ p K := by
    simp only [Fintype.card_sum, Fintype.card_fin, lipMonVarCount_def]; ring
  refine ⟨hvars, ?_⟩
  rw [card_boundedDegreeIndex_one_eq, hvars, lipMonVarCount_def, lipMonShorMatrixDim_def]; ring

end AppendixA2AndTable1

/-! ### Lemma `\ref{clip}` (`\eqref{lipmonf}`), Certification Criterion, and Witness -/

section LemmaClip

/-- Feasibility predicate for the Lipschitz Model polynomial optimization problem
(`\eqref{lipmonf}`). -/
@[expose] def IsLipMonFeasible {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) (t x : Fin p₀ → ℝ) (s z y r : Fin p → ℝ) (v : Fin K → ℝ) : Prop :=
  x ∈ S ∧ lpNorm q t ≤ 1 ∧ (∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1) ∧
  r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v ∧ y = Matrix.diagonal s *ᵥ r ∧
  s ∈ reluVecSubgrad (N.W *ᵥ z + N.U *ᵥ x + N.u) ∧
  z = reluVec (N.W *ᵥ z + N.U *ᵥ x + N.u)

/-- Definitional expansion of `IsLipMonFeasible`. -/
lemma isLipMonFeasible_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) (t x : Fin p₀ → ℝ) (s z y r : Fin p → ℝ) (v : Fin K → ℝ) :
    IsLipMonFeasible N q S t x s z y r v ↔
      x ∈ S ∧ lpNorm q t ≤ 1 ∧ (∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1) ∧
      r - N.Wᵀ *ᵥ y = N.Cᵀ *ᵥ v ∧ y = Matrix.diagonal s *ᵥ r ∧
      s ∈ reluVecSubgrad (N.W *ᵥ z + N.U *ᵥ x + N.u) ∧
      z = reluVec (N.W *ᵥ z + N.U *ᵥ x + N.u) := Iff.rfl

/-- Exact optimal value $\tilde{L}_{F, \mathcal{S}}^q$ of the Lipschitz Model POP
(`\eqref{lipmonf}`, Lemma `\ref{clip}`). -/
@[expose] def lipMonFVal {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) : ℝ :=
  sSup {t ⬝ᵥ (N.Uᵀ *ᵥ y) |
    (t : Fin p₀ → ℝ) (x : Fin p₀ → ℝ) (s : Fin p → ℝ) (z : Fin p → ℝ)
    (y : Fin p → ℝ) (r : Fin p → ℝ) (v : Fin K → ℝ)
    (_ : IsLipMonFeasible N q S t x s z y r v)}

/-- Definitional expansion of `lipMonFVal`. -/
lemma lipMonFVal_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (S : Set (Fin p₀ → ℝ)) :
    lipMonFVal N q S =
      sSup {t ⬝ᵥ (N.Uᵀ *ᵥ y) |
        (t : Fin p₀ → ℝ) (x : Fin p₀ → ℝ) (s : Fin p → ℝ) (z : Fin p → ℝ)
        (y : Fin p → ℝ) (r : Fin p → ℝ) (v : Fin K → ℝ)
        (_ : IsLipMonFeasible N q S t x s z y r v)} := rfl

private lemma mem_upperBounds_lipMonFSet {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ}
    (hq : 1 ≤ q) (S : Set (Fin p₀ → ℝ)) :
    Real.sqrt p₀ * matrixLpOpNorm 2 N.U * ((matrixLpOpNorm 2 N.C / N.m) * Real.sqrt K) ∈
      upperBounds {t ⬝ᵥ (N.Uᵀ *ᵥ y) |
        (t : Fin p₀ → ℝ) (x : Fin p₀ → ℝ) (s : Fin p → ℝ) (z : Fin p → ℝ)
        (y : Fin p → ℝ) (r : Fin p → ℝ) (v : Fin K → ℝ)
        (_ : IsLipMonFeasible N q S t x s z y r v)} := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  rintro _ ⟨t, x, s, z, y, r, v, ⟨_, ht, hv, hry, hy, hs, _⟩, rfl⟩
  have hs_icc : ∀ i : Fin p, s i ∈ Set.Icc 0 1 := fun i ↦ reluSubgrad_subset_Icc _ (hs i)
  have ht2 : lpNorm 2 t ≤ Real.sqrt p₀ :=
    (lpNorm_two_le_sqrt_mul_lpNorm_top t).trans
      ((mul_le_mul_of_nonneg_left ((lpNorm_top_le_lpNorm hq t).trans ht)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hv2 : lpNorm 2 v ≤ Real.sqrt K := by
    have hvtop' : lpNorm ⊤ v ≤ 1 := by
      rw [lpNorm_top, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; simpa [Real.norm_eq_abs] using abs_coord_le_one_of_dual hq hv k
    exact (lpNorm_two_le_sqrt_mul_lpNorm_top v).trans
      ((mul_le_mul_of_nonneg_left hvtop' (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hy2 : lpNorm 2 y ≤ (matrixLpOpNorm 2 N.C / N.m) * Real.sqrt K :=
    (lpNorm_two_y_le_of_adjoint_eq N hs_icc hy hry).trans
      (mul_le_mul_of_nonneg_left hv2 (div_nonneg (matrixLpOpNorm_nonneg h2 N.C) N.m_pos.le))
  calc t ⬝ᵥ (N.Uᵀ *ᵥ y) = (N.U *ᵥ t) ⬝ᵥ y := (dotProduct_mulVec_transpose N.U t y).symm
    _ ≤ lpNorm 2 (N.U *ᵥ t) * lpDualNorm 2 y := dotProduct_le_lpNorm_mul_lpDualNorm h2 _ _
    _ = lpNorm 2 (N.U *ᵥ t) * lpNorm 2 y := by rw [lpDualNorm_two]
    _ ≤ (matrixLpOpNorm 2 N.U * lpNorm 2 t) * lpNorm 2 y :=
        mul_le_mul_of_nonneg_right (lpNorm_mulVec_le h2 N.U t) (lpNorm_nonneg 2 y)
    _ ≤ (matrixLpOpNorm 2 N.U * Real.sqrt p₀) * ((matrixLpOpNorm 2 N.C / N.m) * Real.sqrt K) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht2 (matrixLpOpNorm_nonneg h2 N.U)) hy2
          (lpNorm_nonneg 2 y) (mul_nonneg (matrixLpOpNorm_nonneg h2 N.U) (Real.sqrt_nonneg _))
    _ = Real.sqrt p₀ * matrixLpOpNorm 2 N.U * ((matrixLpOpNorm 2 N.C / N.m) * Real.sqrt K) := by
        ring

private lemma bddAbove_lipMonFSet {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ}
    (hq : 1 ≤ q) (S : Set (Fin p₀ → ℝ)) :
    BddAbove {t ⬝ᵥ (N.Uᵀ *ᵥ y) |
      (t : Fin p₀ → ℝ) (x : Fin p₀ → ℝ) (s : Fin p → ℝ) (z : Fin p → ℝ)
      (y : Fin p → ℝ) (r : Fin p → ℝ) (v : Fin K → ℝ)
      (_ : IsLipMonFeasible N q S t x s z y r v)} :=
  ⟨_, mem_upperBounds_lipMonFSet N hq S⟩

/-- Appendix A.1 inequality `\eqref{lipmonb}`:
$\bar{L}_{F, \mathcal{S}}^q \le \tilde{L}_{F, \mathcal{S}}^q$. -/
theorem barLipschitzBound_le_lipMonFVal {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) (S : Set (Fin p₀ → ℝ)) :
    barLipschitzBound N q S ≤ lipMonFVal N q S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [barLipschitzBound_def, lipMonFVal_def]
    have h1 : {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
        (x : Fin p₀ → ℝ) (_ : x ∈ (∅ : Set (Fin p₀ → ℝ))) (J : Matrix (Fin p) (Fin p₀) ℝ)
        (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
        (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)} = ∅ := by ext; simp
    have h2 : {t ⬝ᵥ (N.Uᵀ *ᵥ y) |
        (t : Fin p₀ → ℝ) (x : Fin p₀ → ℝ) (s : Fin p → ℝ) (z : Fin p → ℝ)
        (y : Fin p → ℝ) (r : Fin p → ℝ) (v : Fin K → ℝ)
        (_ : IsLipMonFeasible N q ∅ t x s z y r v)} = ∅ := by
      ext; simp [IsLipMonFeasible]
    rw [h1, h2]
  · obtain ⟨J₀, hJ₀⟩ := nonempty_clarkeJacobianMat_hidden N x₀
    have hne : {t ⬝ᵥ (Jᵀ *ᵥ (N.Cᵀ *ᵥ v)) |
        (x : Fin p₀ → ℝ) (_ : x ∈ S) (J : Matrix (Fin p) (Fin p₀) ℝ)
        (_ : J ∈ clarkeJacobianMat N.hidden x) (t : Fin p₀ → ℝ) (_ : lpNorm q t ≤ 1)
        (v : Fin K → ℝ) (_ : ∀ w : Fin K → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1)}.Nonempty :=
      ⟨0, x₀, hx₀, J₀, hJ₀, 0, by simp, 0, fun _ _ ↦ by simp, by simp⟩
    rw [barLipschitzBound_def]
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, J, hJ, t, ht, v, hv, rfl⟩
    let φ : Matrix (Fin p) (Fin p₀) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ t ⬝ᵥ (Mᵀ *ᵥ (N.Cᵀ *ᵥ v))
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            RingHom.id_apply, smul_eq_mul] }
    have hconv : Convex ℝ {M : Matrix (Fin p) (Fin p₀) ℝ | φ M ≤ lipMonFVal N q S} :=
      (convex_Iic (lipMonFVal N q S)).linear_preimage φ
    rw [clarkeJacobianMat_eq_convexHull_bouligandJacobianMat] at hJ
    refine convexHull_min (s := bouligandJacobianMat N.hidden x)
      (t := {M | φ M ≤ lipMonFVal N q S}) ?_ hconv hJ
    intro J₁ hJ₁
    obtain ⟨s, hs, hJ₁_eq⟩ := mem_bouligandJacobianMat_hidden_imp N x hJ₁
    have hs_icc : ∀ i : Fin p, s i ∈ Set.Icc 0 1 := fun i ↦ reluSubgrad_subset_Icc _ (hs i)
    obtain ⟨r, y, hry, hy, hJT_eq⟩ := exists_adjoint_eq_of_diagonal_implicit N hs_icc hJ₁_eq v
    change t ⬝ᵥ (J₁ᵀ *ᵥ (N.Cᵀ *ᵥ v)) ≤ lipMonFVal N q S
    rw [hJT_eq]
    exact le_csSup (bddAbove_lipMonFSet N hq S)
      ⟨t, x, s, N.hidden x, y, r, v, ⟨hx, ht, hv, hry, hy, hs, N.hidden_eq x⟩, rfl⟩

/-- **Lemma `\ref{clip}` (`\eqref{lipmonf}`)**: on any convex set `S`, the exact $L_q$-Lipschitz
constant of `N.eval` is bounded above by the Lipschitz Model value `lipMonFVal N q S`. -/
theorem lipschitzConstOn_eval_le_lipMonFVal {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} (hS : Convex ℝ S) :
    lipschitzConstOn q N.eval S ≤ lipMonFVal N q S :=
  (lipschitzConstOn_eval_le_barLipschitzBound N hq hS).trans
    (barLipschitzBound_le_lipMonFVal N hq S)

/-- **Lipschitz Model Robustness Certification Criterion** (Section 3.2, lines 186–189): if
`lpBall q x₀ ε ⊆ S` (`S` convex), `lipMonFVal N q S ≤ Lhat`, and
`2 * (ε * Lhat) < N.eval x₀ y₀ - N.eval x₀ k` for all `k ≠ y₀`, then `N` is $\varepsilon$-robust
at `x₀` with predicted label `y₀`. -/
theorem isEpsRobust_of_lipMon_upperBound {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) {S : Set (Fin p₀ → ℝ)} (hS : Convex ℝ S)
    {x₀ : Fin p₀ → ℝ} {ε Lhat : ℝ} (hε : 0 ≤ ε) (hball : lpBall q x₀ ε ⊆ S)
    (hLhat : lipMonFVal N q S ≤ Lhat) {y₀ : Fin K}
    (hgap : ∀ k : Fin K, k ≠ y₀ → 2 * (ε * Lhat) < N.eval x₀ y₀ - N.eval x₀ k) :
    IsEpsRobust N q x₀ ε y₀ := by
  intro x hx k hk
  have hx₀S : x₀ ∈ S := hball (mem_lpBall_self q x₀ hε)
  have hxS : x ∈ S := hball hx
  have hLhat_nn : 0 ≤ Lhat :=
    (lipschitzConstOn_nonneg q N.eval S).trans
      ((lipschitzConstOn_eval_le_lipMonFVal N hq hS).trans hLhat)
  have htop : lpNorm ⊤ (N.eval x - N.eval x₀) ≤ ε * Lhat := by
    calc lpNorm ⊤ (N.eval x - N.eval x₀)
        ≤ lpNorm q (N.eval x - N.eval x₀) := lpNorm_top_le_lpNorm hq _
      _ ≤ lipschitzConstOn q N.eval S * lpNorm q (x - x₀) :=
          lpNorm_eval_sub_le_lipschitzConstOn N hq hxS hx₀S
      _ ≤ lipMonFVal N q S * lpNorm q (x - x₀) :=
          mul_le_mul_of_nonneg_right
            (lipschitzConstOn_eval_le_lipMonFVal N hq hS) (lpNorm_nonneg q _)
      _ ≤ Lhat * ε := mul_le_mul hLhat ((mem_lpBall_iff q).mp hx) (lpNorm_nonneg q _) hLhat_nn
      _ = ε * Lhat := mul_comm Lhat ε
  have hcoord (j : Fin K) : |N.eval x j - N.eval x₀ j| ≤ ε * Lhat := by
    have hj : ‖(N.eval x - N.eval x₀) j‖ ≤ ‖N.eval x - N.eval x₀‖ :=
      norm_le_pi_norm (N.eval x - N.eval x₀) j
    rw [← lpNorm_top] at hj; simpa [Real.norm_eq_abs] using hj.trans htop
  linarith [(le_abs_self _).trans (hcoord k), (neg_le_abs _).trans (hcoord y₀), hgap k hk]

/-- Non-degenerate upper bound `lipMonFVal witnessMonDEQ ⊤ univ ≤ 2` on the `MonDEQ 2 2 2`
witness. -/
theorem witnessMonDEQ_lipMonFVal_le_two : lipMonFVal witnessMonDEQ ⊤ univ ≤ 2 := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  have hU_op : matrixLpOpNorm 2 witnessMonDEQ.U ≤ 1 :=
    csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦ by
      rw [← heq]; dsimp only
      rw [show witnessMonDEQ.U *ᵥ x = x from Matrix.one_mulVec x]; exact hx
  have hC_op : matrixLpOpNorm 2 witnessMonDEQ.C ≤ 1 :=
    csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨x, hx, heq⟩ ↦ by
      rw [← heq]; dsimp only
      rw [show witnessMonDEQ.C *ᵥ x = x from Matrix.one_mulVec x]; exact hx
  have hfeas : IsLipMonFeasible witnessMonDEQ ⊤ univ 0 ![1, 0] (fun _ ↦ 1)
      (witnessMonDEQ.hidden ![1, 0]) 0 0 0 := by
    refine ⟨mem_univ _, by simp, fun _ _ ↦ by simp, by simp, by simp, fun i ↦ ?_,
      witnessMonDEQ.hidden_eq ![1, 0]⟩
    have hpos : 0 < (witnessMonDEQ.W *ᵥ witnessMonDEQ.hidden ![1, 0] +
        witnessMonDEQ.U *ᵥ ![1, 0] + witnessMonDEQ.u) i := by
      rw [witnessMonDEQ_hidden_at_x0]
      fin_cases i <;>
        (simp only [witnessMonDEQ_W, witnessMonDEQ_U, witnessMonDEQ_u, Pi.add_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)
    exact reluSubgrad_of_pos hpos ▸ Set.mem_singleton (1 : ℝ)
  have hbd_val : Real.sqrt (2 : ℕ) * matrixLpOpNorm 2 witnessMonDEQ.U *
      ((matrixLpOpNorm 2 witnessMonDEQ.C / witnessMonDEQ.m) * Real.sqrt (2 : ℕ)) ≤ 2 := by
    have hm1 : witnessMonDEQ.m = 1 := rfl
    rw [hm1, div_one, Nat.cast_ofNat]
    calc Real.sqrt 2 * matrixLpOpNorm 2 witnessMonDEQ.U *
          (matrixLpOpNorm 2 witnessMonDEQ.C * Real.sqrt 2)
        ≤ Real.sqrt 2 * 1 * (1 * Real.sqrt 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hU_op (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hC_op (Real.sqrt_nonneg _))
            (mul_nonneg (matrixLpOpNorm_nonneg h2 _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) zero_le_one)
      _ = Real.sqrt 2 ^ 2 := by ring
      _ = 2 := Real.sq_sqrt (by norm_num)
  rw [lipMonFVal_def]
  refine csSup_le ⟨0, 0, ![1, 0], fun _ ↦ 1, witnessMonDEQ.hidden ![1, 0], 0, 0, 0,
    hfeas, by simp⟩ ?_
  intro b hb
  exact (mem_upperBounds_lipMonFSet witnessMonDEQ le_top univ hb).trans hbd_val

/-- Certified $L_\infty$-robustness of `witnessMonDEQ` at `![1, 0]` with radius `1 / 4` via the
Lipschitz Model criterion `isEpsRobust_of_lipMon_upperBound`. -/
theorem witnessMonDEQ_isEpsRobust_of_lipMon :
    IsEpsRobust witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 := by
  refine isEpsRobust_of_lipMon_upperBound witnessMonDEQ le_top convex_univ
    (by norm_num) (subset_univ _) witnessMonDEQ_lipMonFVal_le_two fun k hk ↦ ?_
  fin_cases k
  · exact (hk rfl).elim
  · have h0 : witnessMonDEQ.eval ![1, 0] 0 = 6 := by rw [witnessMonDEQ_eval_at_x0]; rfl
    have h1 : witnessMonDEQ.eval ![1, 0] 1 = 0 := by rw [witnessMonDEQ_eval_at_x0]; rfl
    change 2 * ((1 / 4 : ℝ) * 2) < witnessMonDEQ.eval ![1, 0] 0 - witnessMonDEQ.eval ![1, 0] 1
    rw [h0, h1]; norm_num

end LemmaClip

end

end

end Papers.arxiv_2106_01453.MonDEQ
