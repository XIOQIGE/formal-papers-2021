module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2109_09168.MatrixBall

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Rational Inner Maps and Linear Fractional Automorphisms

Rational inner maps on complex matrix balls and the transitive biholomorphic action of the
pseudo-unitary group $\mathrm{U}(n, n)$ from Yu. A. Neretin, *Inner functions of matrix argument
and conjugacy classes in unitary groups* (`arXiv:2109.09168v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2109_09168.mvEvalMat`, `Papers.arxiv_2109_09168.IsRationalInnerMap`,
  `Papers.arxiv_2109_09168.innSet`, `Papers.arxiv_2109_09168.innCircSet`,
  `Papers.arxiv_2109_09168.mem_innCircSet_iff_exists_mem_matrixBall`: rational inner maps and
  maximum-modulus dichotomy.
* `Papers.arxiv_2109_09168.pseudoUnitaryJ`, `Papers.arxiv_2109_09168.pseudoUnitarySet`,
  `Papers.arxiv_2109_09168.linFrac`, `Papers.arxiv_2109_09168.isBiholomorphicOn_linFrac`,
  `Papers.arxiv_2109_09168.exists_mem_pseudoUnitarySet_linFrac_zero_eq`,
  `Papers.arxiv_2109_09168.linFrac_zero_eq_zero_iff`: pseudo-unitary group $\mathrm{U}(n, n)$
  and its action on the matrix ball.

## Source correspondence

* Subsection 1.2: `IsRationalInnerMap`, `dense_unitaryGroup_exists_tendsto_mem_unitaryGroup`,
  `mem_unitaryGroup_of_tendsto_innSet`.
* Subsection 1.4: `innSet`, `innCircSet`, `mem_innCircSet_iff_exists_mem_matrixBall`.
* Subsection 2.1: `pseudoUnitaryJ`,
  `pseudoUnitarySet`, `linFrac`, `linFrac_mem_matrixBall`, `linFrac_mul`,
  `isBiholomorphicOn_linFrac`, `exists_mem_pseudoUnitarySet_linFrac_zero_eq`,
  `linFrac_zero_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Filter Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
open scoped Topology

/-! ### 1. Rational inner maps `innSet` and `innCircSet` -/
section RationalInnerMaps

/-- Evaluation of $P \in \mathbb{C}[z_{ij}]$ at the entries of a square matrix $z$. -/
noncomputable def mvEvalMat {m : ℕ} (z : Matrix (Fin m) (Fin m) ℂ)
    (P : MvPolynomial (Fin m × Fin m) ℂ) : ℂ := MvPolynomial.eval (fun ij ↦ z ij.1 ij.2) P

section MvEvalMatSimp
variable {m : ℕ} (z : Matrix (Fin m) (Fin m) ℂ) (P Q : MvPolynomial (Fin m × Fin m) ℂ)
/-- Definitional unfolding of `mvEvalMat`. -/
lemma mvEvalMat_def : mvEvalMat z P = MvPolynomial.eval (fun ij ↦ z ij.1 ij.2) P := by rfl
/-- Evaluation of a constant polynomial in `mvEvalMat`. -/
@[simp, grind =] lemma mvEvalMat_C (c : ℂ) : mvEvalMat z (MvPolynomial.C c) = c := by
  simp [mvEvalMat]
/-- Evaluation of a coordinate indeterminate in `mvEvalMat`. -/
@[simp, grind =] lemma mvEvalMat_X (ij : Fin m × Fin m) :
    mvEvalMat z (MvPolynomial.X ij) = z ij.1 ij.2 := by simp [mvEvalMat]
/-- `mvEvalMat` maps `0` to `0`. -/
@[simp] lemma mvEvalMat_zero : mvEvalMat z 0 = 0 := by simp [mvEvalMat]
/-- `mvEvalMat` maps `1` to `1`. -/
@[simp] lemma mvEvalMat_one : mvEvalMat z 1 = 1 := by simp [mvEvalMat]
/-- Additivity of `mvEvalMat`. -/
@[simp] lemma mvEvalMat_add : mvEvalMat z (P + Q) = mvEvalMat z P + mvEvalMat z Q := by
  simp [mvEvalMat]
/-- Subtraction compatibility of `mvEvalMat`. -/
@[simp] lemma mvEvalMat_sub : mvEvalMat z (P - Q) = mvEvalMat z P - mvEvalMat z Q := by
  simp [mvEvalMat]
/-- Negation compatibility of `mvEvalMat`. -/
@[simp] lemma mvEvalMat_neg : mvEvalMat z (-P) = -mvEvalMat z P := by simp [mvEvalMat]
/-- Multiplicativity of `mvEvalMat`. -/
@[simp] lemma mvEvalMat_mul : mvEvalMat z (P * Q) = mvEvalMat z P * mvEvalMat z Q := by
  simp [mvEvalMat]
/-- Power compatibility of `mvEvalMat`. -/
@[simp] lemma mvEvalMat_pow (k : ℕ) : mvEvalMat z (P ^ k) = mvEvalMat z P ^ k := by
  simp [mvEvalMat]
end MvEvalMatSimp

/-- Polynomial evaluation `z ↦ mvEvalMat z P` is complex differentiable. -/
theorem differentiable_mvEvalMat {m : ℕ} (P : MvPolynomial (Fin m × Fin m) ℂ) :
    Differentiable ℂ (fun z : Matrix (Fin m) (Fin m) ℂ ↦ mvEvalMat z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => intro z; simpa only [mvEvalMat_C] using differentiableAt_const a
  | add p q hp hq => intro z; simpa only [mvEvalMat_add] using (hp z).fun_add (hq z)
  | mul_X p ij hp =>
    intro z
    simpa only [mvEvalMat_mul, mvEvalMat_X] using (hp z).fun_mul (differentiable_entry _ _ z)

/-- Polynomial evaluation `z ↦ mvEvalMat z P` is continuous. -/
theorem continuous_mvEvalMat {m : ℕ} (P : MvPolynomial (Fin m × Fin m) ℂ) :
    Continuous (fun z : Matrix (Fin m) (Fin m) ℂ ↦ mvEvalMat z P) :=
  (differentiable_mvEvalMat P).continuous

/-- Predicate characterizing rational inner maps
$F : \mathrm{B}_m \to \overline{\mathrm{B}}_\alpha$: `F` maps `matrixBall m` into
`closedMatrixBall α` and admits a rational presentation `P k l / Q` with `Q` nonvanishing on
`matrixBall m` sending regular points of $\mathrm{U}(m)$ into $\mathrm{U}(\alpha)$. -/
def IsRationalInnerMap {m α : ℕ} (F : matrixBall m → Matrix (Fin α) (Fin α) ℂ) : Prop :=
  (∀ z : matrixBall m, F z ∈ closedMatrixBall α) ∧
    ∃ (P : Fin α → Fin α → MvPolynomial (Fin m × Fin m) ℂ)
      (Q : MvPolynomial (Fin m × Fin m) ℂ),
      (∀ z : matrixBall m, mvEvalMat z.1 Q ≠ 0) ∧
      (∀ (z : matrixBall m) (k l : Fin α),
        F z k l = mvEvalMat z.1 (P k l) / mvEvalMat z.1 Q) ∧
      (∀ u ∈ Matrix.unitaryGroup (Fin m) ℂ, mvEvalMat u Q ≠ 0 →
        (Matrix.of fun k l ↦ mvEvalMat u (P k l) / mvEvalMat u Q) ∈
          Matrix.unitaryGroup (Fin α) ℂ)

/-- Definitional unfolding of `IsRationalInnerMap`. -/
lemma isRationalInnerMap_def {m α : ℕ} (F : matrixBall m → Matrix (Fin α) (Fin α) ℂ) :
    IsRationalInnerMap F = ((∀ z : matrixBall m, F z ∈ closedMatrixBall α) ∧
      ∃ (P : Fin α → Fin α → MvPolynomial (Fin m × Fin m) ℂ)
        (Q : MvPolynomial (Fin m × Fin m) ℂ),
        (∀ z : matrixBall m, mvEvalMat z.1 Q ≠ 0) ∧
        (∀ (z : matrixBall m) (k l : Fin α),
          F z k l = mvEvalMat z.1 (P k l) / mvEvalMat z.1 Q) ∧
        (∀ u ∈ Matrix.unitaryGroup (Fin m) ℂ, mvEvalMat u Q ≠ 0 →
          (Matrix.of fun k l ↦ mvEvalMat u (P k l) / mvEvalMat u Q) ∈
            Matrix.unitaryGroup (Fin α) ℂ)) := by rfl

/-- Space $\mathrm{Inn}(m, \alpha)$ of rational inner maps
$F : \mathrm{B}_m \to \overline{\mathrm{B}}_\alpha$. -/
def innSet (m α : ℕ) : Set (matrixBall m → Matrix (Fin α) (Fin α) ℂ) := {F | IsRationalInnerMap F}

/-- Subset $\mathrm{Inn}_\circ(m, \alpha) \subseteq \mathrm{Inn}(m, \alpha)$ of rational inner maps
sending $\mathrm{B}_m$ strictly into $\mathrm{B}_\alpha$. -/
def innCircSet (m α : ℕ) : Set (matrixBall m → Matrix (Fin α) (Fin α) ℂ) :=
  {F ∈ innSet m α | ∀ z : matrixBall m, F z ∈ matrixBall α}

/-- Definitional unfolding of `innSet`. -/
lemma innSet_def (m α : ℕ) :
    innSet m α = {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ | IsRationalInnerMap F} := by rfl
/-- Definitional unfolding of `innCircSet`. -/
lemma innCircSet_def (m α : ℕ) :
    innCircSet m α = {F ∈ innSet m α | ∀ z : matrixBall m, F z ∈ matrixBall α} := by rfl
/-- Membership in `innSet m α` unfolds to `IsRationalInnerMap`. -/
@[simp, grind =] lemma mem_innSet_iff {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} :
    F ∈ innSet m α ↔ IsRationalInnerMap F := by rfl
/-- Membership in `innCircSet m α` unfolds to `F ∈ innSet m α` and values in `matrixBall α`. -/
@[simp, grind =] lemma mem_innCircSet_iff {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} :
    F ∈ innCircSet m α ↔ F ∈ innSet m α ∧ ∀ z : matrixBall m, F z ∈ matrixBall α := by rfl

/-- `innCircSet m α` is contained in `innSet m α`. -/
theorem innCircSet_subset_innSet (m α : ℕ) : innCircSet m α ⊆ innSet m α := fun _ h ↦ h.1

/-- For any polynomial `Q`, `{u : U(m) | mvEvalMat u.1 Q ≠ 0}` is open in
`unitaryGroup (Fin m) ℂ`. -/
theorem isOpen_unitaryGroup_mvEvalMat_ne_zero {m : ℕ} (Q : MvPolynomial (Fin m × Fin m) ℂ) :
    IsOpen {u : Matrix.unitaryGroup (Fin m) ℂ | mvEvalMat u.1 Q ≠ 0} :=
  isOpen_ne_fun ((continuous_mvEvalMat Q).comp continuous_subtype_val) continuous_const

/-- If `Q` has no zeros in `matrixBall m`, then `{u : U(m) | mvEvalMat u.1 Q ≠ 0}` is dense in
`unitaryGroup (Fin m) ℂ`. -/
theorem dense_unitaryGroup_mvEvalMat_ne_zero {m : ℕ} {Q : MvPolynomial (Fin m × Fin m) ℂ}
    (hQ : ∀ z : matrixBall m, mvEvalMat z.1 Q ≠ 0) :
    Dense {u : Matrix.unitaryGroup (Fin m) ℂ | mvEvalMat u.1 Q ≠ 0} := by
  intro u₀
  let a : Fin m × Fin m → ℂ := fun ij ↦ (u₀ : Matrix (Fin m) (Fin m) ℂ) ij.1 ij.2
  have hp_eval : ∀ (R : MvPolynomial (Fin m × Fin m) ℂ) (ζ : ℂ),
      (MvPolynomial.eval₂ Polynomial.C (fun ij ↦ Polynomial.C (a ij) * Polynomial.X) R).eval ζ =
        mvEvalMat (ζ • u₀.1) R := fun R ζ ↦ by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ hq₁ hq₂ =>
      rw [MvPolynomial.eval₂_add, Polynomial.eval_add, mvEvalMat_add, hq₁, hq₂]
    | mul_X q ij hq =>
      have hX : (Polynomial.C (a ij) * Polynomial.X).eval ζ = a ij * ζ := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hX, mvEvalMat_mul,
        mvEvalMat_X, hq]
      change mvEvalMat (ζ • u₀.1) q * (a ij * ζ) = mvEvalMat (ζ • u₀.1) q * (ζ * a ij); ring
  let p : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun ij ↦ Polynomial.C (a ij) * Polynomial.X) Q
  have hp0 : p ≠ 0 := fun hpz ↦ by
    have h0 := hp_eval Q 0
    change p.eval 0 = mvEvalMat ((0 : ℂ) • u₀.1) Q at h0
    rw [hpz, Polynomial.eval_zero, zero_smul] at h0
    exact hQ ⟨0, zero_mem_matrixBall m⟩ h0.symm
  let e : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have he_unit : ∀ θ : ℝ, e θ ∈ unitary ℂ := fun θ ↦ by
    simpa only [e, Circle.coe_exp] using Circle.coe_mem_unitary (Circle.exp θ)
  let γ : ℝ → Matrix.unitaryGroup (Fin m) ℂ := fun θ ↦
    ⟨e θ • u₀.1, Unitary.smul_mem_of_mem (he_unit θ) u₀.2⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_matrix fun i j ↦ he_cont.mul continuous_const) _
  have hγ0 : γ 0 = u₀ := by ext; simp [γ, e]
  rw [mem_closure_iff_nhds]; intro V hV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hV))
  set r : ℝ := min δ 1
  have hinj : InjOn e (Ioo 0 r) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hk; simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have hdiff : |θ₁ - θ₂| < 1 := abs_lt.mpr
      ⟨by linarith [hθ₁.1, hθ₂.2, min_le_right δ 1], by linarith [hθ₁.2, hθ₂.1, min_le_right δ 1]⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have heq' : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by linarith
      have hpi_abs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by linarith [Real.pi_pos])
      have h4 : 4 ≤ |θ₁ - θ₂| := by
        rw [heq', abs_mul, hpi_abs]
        exact (by norm_num : (4 : ℝ) = 1 * 4).trans_le
          (mul_le_mul hk1 (by linarith [Real.two_le_pi]) (by norm_num) (abs_nonneg _))
      linarith
    simpa [hk0] using him
  have hfin : {ζ : ℂ | p.eval ζ = 0}.Finite :=
    p.roots.toFinset.finite_toSet.subset fun ζ hζ ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hζ)
  obtain ⟨ζ, ⟨θ, hθ, rfl⟩, hζ_ne⟩ :=
    Infinite.exists_notMem_finite ((Ioo_infinite (lt_min hδ_pos zero_lt_one)).image hinj) hfin
  refine ⟨γ θ, hδ_sub ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
    exact hθ.2.trans_le (min_le_left δ 1)
  · change mvEvalMat (e θ • u₀.1) Q ≠ 0; rw [← hp_eval Q (e θ)]; exact hζ_ne

section InnSetTheorems
variable {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}

/-- **Boundary-limit existence on a dense subset of $\mathrm{U}(m)$**: for `F ∈ innSet m α`, the
locus of `u ∈ U(m)` at which `F` admits a unitary boundary limit along `matrixBall m` is dense. -/
theorem dense_unitaryGroup_exists_tendsto_mem_unitaryGroup (hF : F ∈ innSet m α) :
    Dense {u : Matrix.unitaryGroup (Fin m) ℂ |
      ∃ L ∈ Matrix.unitaryGroup (Fin α) ℂ,
        Tendsto F (comap Subtype.val (𝓝 u.1)) (𝓝 L)} := by
  obtain ⟨-, P, Q, hQ_ball, hF_eq, hQ_unit⟩ := hF
  refine (dense_unitaryGroup_mvEvalMat_ne_zero hQ_ball).mono fun u huQ ↦ ?_
  let R : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin α) (Fin α) ℂ :=
    fun w ↦ Matrix.of fun k l ↦ mvEvalMat w (P k l) / mvEvalMat w Q
  have hR_diff : DifferentiableAt ℂ R u.1 := by
    refine differentiableAt_matrix_of_entries fun k l ↦ ?_
    change DifferentiableAt ℂ (fun w ↦ mvEvalMat w (P k l) / mvEvalMat w Q) u.1
    simp_rw [div_eq_mul_inv]
    exact (differentiable_mvEvalMat (P k l) u.1).fun_mul
      ((differentiable_mvEvalMat Q u.1).inv huQ)
  have hFR : F = R ∘ Subtype.val := funext fun z ↦ Matrix.ext fun k l ↦ hF_eq z k l
  exact ⟨R u.1, hQ_unit u.1 u.2 huQ, hFR ▸ hR_diff.continuousAt.tendsto.comp tendsto_comap⟩

/-- **Unitarity of boundary limits**: for `F ∈ innSet m α`, `u ∈ U(m)`, and any limit `L` of `F`
along `matrixBall m` at `u`, `L` lies in `unitaryGroup (Fin α) ℂ`. -/
theorem mem_unitaryGroup_of_tendsto_innSet (hF : F ∈ innSet m α)
    {u : Matrix.unitaryGroup (Fin m) ℂ} {L : Matrix (Fin α) (Fin α) ℂ}
    (hlim : Tendsto F (comap Subtype.val (𝓝 u.1)) (𝓝 L)) :
    L ∈ Matrix.unitaryGroup (Fin α) ℂ := by
  change L ∈ (Matrix.unitaryGroup (Fin α) ℂ : Set (Matrix (Fin α) (Fin α) ℂ))
  rw [← (isClosed_unitaryGroup α).closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨U₁, hU₁_nhds, hU₁_sub⟩ := mem_comap.mp (hlim (Metric.ball_mem_nhds L (half_pos hε)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
  obtain ⟨v, hv_ball, M, hM_unit, hv_lim⟩ :=
    (dense_unitaryGroup_exists_tendsto_mem_unitaryGroup hF).inter_open_nonempty _
      (Metric.isOpen_ball.preimage continuous_subtype_val) ⟨u, Metric.mem_ball_self hδ₁_pos⟩
  obtain ⟨U₂, hU₂_nhds, hU₂_sub⟩ := mem_comap.mp (hv_lim (Metric.ball_mem_nhds M (half_pos hε)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂_nhds
  have hv_cl : v.1 ∈ closure (matrixBall m) := by
    rw [closure_matrixBall_eq_closedMatrixBall]; exact unitaryGroup_subset_closedMatrixBall m v.2
  obtain ⟨z_mat, ⟨hz₁, hz₂⟩, hz_ball⟩ := mem_closure_iff.mp hv_cl
    (Metric.ball u.1 δ₁ ∩ Metric.ball v.1 δ₂) (Metric.isOpen_ball.inter Metric.isOpen_ball)
    ⟨hv_ball, Metric.mem_ball_self hδ₂_pos⟩
  let z : matrixBall m := ⟨z_mat, hz_ball⟩
  refine ⟨M, hM_unit, ?_⟩
  calc dist L M ≤ dist L (F z) + dist (F z) M := dist_triangle L (F z) M
    _ = dist (F z) L + dist (F z) M := by rw [dist_comm L (F z)]
    _ < ε / 2 + ε / 2 := add_lt_add (hU₁_sub (hδ₁_sub hz₁)) (hU₂_sub (hδ₂_sub hz₂))
    _ = ε := add_halves ε

/-- **Maximum-modulus dichotomy for rational inner maps**: for `F ∈ innSet m α`, `F` lies in
`innCircSet m α` iff `F z₀ ∈ matrixBall α` for at least one `z₀ : matrixBall m`. -/
theorem mem_innCircSet_iff_exists_mem_matrixBall (hF : F ∈ innSet m α) :
    F ∈ innCircSet m α ↔ ∃ z₀ : matrixBall m, F z₀ ∈ matrixBall α := by
  refine ⟨fun h ↦ ⟨⟨0, zero_mem_matrixBall m⟩, h.2 _⟩, fun ⟨z₀, hz₀⟩ ↦ ⟨hF, fun z₁ ↦ ?_⟩⟩
  obtain ⟨hF_closed, P, Q, hQ_ne, hF_eq, -⟩ := hF
  rw [mem_matrixBall_iff] at hz₀ ⊢; by_contra hnot
  have hnorm1 : ‖F z₁‖ = 1 :=
    le_antisymm (mem_closedMatrixBall_iff.mp (hF_closed z₁)) (not_lt.mp hnot)
  have hα : α ≠ 0 := fun h0 ↦ by
    subst h0; rw [Subsingleton.elim (F z₁) 0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
  have : Nonempty (Fin α) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hα)
  obtain ⟨v, hv1, -, hv_norm⟩ := exists_unit_eigenvector_conjTranspose_mul_self (F z₁)
  rw [hnorm1] at hv_norm; let w : EuclideanSpace ℂ (Fin α) := (F z₁).toEuclideanLin v
  let φ : Matrix (Fin m) (Fin m) ℂ → ℂ := fun z ↦
    ∑ k : Fin α, ∑ l : Fin α, conj (w k) * (mvEvalMat z (P k l) / mvEvalMat z Q) * v l
  have hφ_eq : ∀ z : matrixBall m, φ z.1 = ⟪w, toEuclideanCLM (n := Fin α) (𝕜 := ℂ) (F z) v⟫_ℂ :=
    fun z ↦ by
      simp only [φ, PiLp.inner_apply, RCLike.inner_apply, toEuclideanCLM_apply_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hF_eq z k l]; ring
  have hφ_diff : DifferentiableOn ℂ φ (matrixBall m) := fun z hz ↦ by
    refine (DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ ?_).differentiableWithinAt
    have hdiv : DifferentiableAt ℂ (fun y ↦ mvEvalMat y (P k l) / mvEvalMat y Q) z := by
      simp_rw [div_eq_mul_inv]
      exact (differentiable_mvEvalMat (P k l) z).fun_mul
        ((differentiable_mvEvalMat Q z).inv (hQ_ne ⟨z, hz⟩))
    exact (hdiv.const_mul _).mul_const _
  have hφ_le : ∀ z : matrixBall m, ‖φ z.1‖ ≤ ‖F z‖ := fun z ↦ by
    rw [hφ_eq z]
    calc ‖⟪w, toEuclideanCLM (n := Fin α) (𝕜 := ℂ) (F z) v⟫_ℂ‖
        ≤ ‖w‖ * ‖toEuclideanCLM (n := Fin α) (𝕜 := ℂ) (F z) v‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖F z‖ * ‖v‖) := by
          rw [hv_norm]
          exact mul_le_mul_of_nonneg_left
            ((toEuclideanCLM (n := Fin α) (𝕜 := ℂ) (F z)).le_opNorm v) zero_le_one
      _ = ‖F z‖ := by rw [hv1, mul_one, one_mul]
  have hφ_z₁ : φ z₁.1 = 1 := by
    rw [hφ_eq z₁, toEuclideanCLM_apply]; change ⟪w, w⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
  have hmax : IsMaxOn (norm ∘ φ) (matrixBall m) z₁.1 := fun z hz ↦ by
    simp only [Function.comp_apply, hφ_z₁, norm_one]
    exact (hφ_le ⟨z, hz⟩).trans (mem_closedMatrixBall_iff.mp (hF_closed ⟨z, hz⟩))
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (isConnected_matrixBall m).isPreconnected (isOpen_matrixBall m) hφ_diff z₁.2 hmax z₀.2
  have h1 := hφ_le z₀; rw [hconst.trans hφ_z₁, norm_one] at h1
  exact (h1.trans_lt hz₀).false

end InnSetTheorems
end RationalInnerMaps

/-! ### 2. Pseudo-unitary group $\mathrm{U}(n, n)$ and linear fractional maps -/
section PseudoUnitary

/-- Signature-$(n, n)$ Hermitian form matrix
$J_n = \begin{pmatrix} -1_n & 0 \\ 0 & 1_n \end{pmatrix}$. -/
def pseudoUnitaryJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (-1) 0 0 1

/-- Definitional unfolding of `pseudoUnitaryJ`. -/
lemma pseudoUnitaryJ_def (n : ℕ) :
    pseudoUnitaryJ n = Matrix.fromBlocks (-1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 := by rfl
/-- `pseudoUnitaryJ n` is Hermitian. -/
@[simp] lemma pseudoUnitaryJ_conjTranspose (n : ℕ) : (pseudoUnitaryJ n)ᴴ = pseudoUnitaryJ n := by
  simp [pseudoUnitaryJ, fromBlocks_conjTranspose]
/-- `pseudoUnitaryJ n` is involutive: $J_n^2 = 1$. -/
@[simp] lemma pseudoUnitaryJ_mul_self (n : ℕ) : pseudoUnitaryJ n * pseudoUnitaryJ n = 1 := by
  simp [pseudoUnitaryJ, fromBlocks_multiply]

/-- Pseudo-unitary group $\mathrm{U}(n, n) = \{g \in \mathrm{Mat}(2n, \mathbb{C}) \mid
g J_n g^* = J_n\}$. -/
def pseudoUnitarySet (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  {g | g * pseudoUnitaryJ n * gᴴ = pseudoUnitaryJ n}
/-- Definitional unfolding of `pseudoUnitarySet`. -/
lemma pseudoUnitarySet_def (n : ℕ) :
    pseudoUnitarySet n = {g | g * pseudoUnitaryJ n * gᴴ = pseudoUnitaryJ n} := by rfl
/-- Membership in `pseudoUnitarySet n` unfolds to $g J_n g^* = J_n$. -/
@[simp, grind =] lemma mem_pseudoUnitarySet_iff {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} :
    g ∈ pseudoUnitarySet n ↔ g * pseudoUnitaryJ n * gᴴ = pseudoUnitaryJ n := by rfl
/-- The identity matrix lies in `pseudoUnitarySet n`. -/
theorem one_mem_pseudoUnitarySet (n : ℕ) :
    (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ pseudoUnitarySet n := by
  simp [mem_pseudoUnitarySet_iff]

/-- Linear fractional transformation $\gamma[g; z] = (A + z C)^{-1} (B + z D)$ of
$\mathrm{Mat}(n, \mathbb{C})$ associated to $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
noncomputable def linFrac {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹ * (g.toBlocks₁₂ + z * g.toBlocks₂₂)
/-- Definitional unfolding of `linFrac`. -/
lemma linFrac_def {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (z : Matrix (Fin n) (Fin n) ℂ) :
    linFrac g z = (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹ * (g.toBlocks₁₂ + z * g.toBlocks₂₂) := by rfl
/-- The identity matrix acts trivially under `linFrac`. -/
@[simp] theorem linFrac_one {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    linFrac (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) z = z := by
  rw [linFrac, ← fromBlocks_one]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, mul_zero, add_zero, zero_add, mul_one, inv_one, one_mul]

private lemma differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
    (hM : ∀ i j : Fin n, DifferentiableAt ℂ (fun y ↦ M y i j) x) :
    DifferentiableAt ℂ (fun y ↦ (M y).det) x := by
  rw [show (fun y ↦ (M y).det) = fun y ↦
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M y (σ i) i by
      funext y; simp [det_apply']]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

section PseudoUnitaryAPI

variable {n : ℕ} {g g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}

/-- `pseudoUnitarySet n` is closed under matrix multiplication. -/
theorem mul_mem_pseudoUnitarySet (hg₁ : g₁ ∈ pseudoUnitarySet n) (hg₂ : g₂ ∈ pseudoUnitarySet n) :
    g₁ * g₂ ∈ pseudoUnitarySet n := by
  rw [mem_pseudoUnitarySet_iff] at hg₁ hg₂ ⊢
  calc (g₁ * g₂) * pseudoUnitaryJ n * (g₁ * g₂)ᴴ
      = g₁ * (g₂ * pseudoUnitaryJ n * g₂ᴴ) * g₁ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = pseudoUnitaryJ n := by rw [hg₂, hg₁]

private lemma mul_pseudoUnitaryJ_conjTranspose_mul_pseudoUnitaryJ (hg : g ∈ pseudoUnitarySet n) :
    g * (pseudoUnitaryJ n * gᴴ * pseudoUnitaryJ n) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc g, mem_pseudoUnitarySet_iff.mp hg,
    pseudoUnitaryJ_mul_self]

/-- Every matrix in `pseudoUnitarySet n` is invertible (`IsUnit`). -/
theorem isUnit_of_mem_pseudoUnitarySet (hg : g ∈ pseudoUnitarySet n) : IsUnit g := by
  have h1 := mul_pseudoUnitaryJ_conjTranspose_mul_pseudoUnitaryJ hg
  exact ⟨⟨g, pseudoUnitaryJ n * gᴴ * pseudoUnitaryJ n, h1, mul_eq_one_comm.mp h1⟩, rfl⟩

/-- Dual form `g ∈ pseudoUnitarySet n ↔ gᴴ * pseudoUnitaryJ n * g = pseudoUnitaryJ n`. -/
theorem conjTranspose_mul_pseudoUnitaryJ_mul_self :
    g ∈ pseudoUnitarySet n ↔ gᴴ * pseudoUnitaryJ n * g = pseudoUnitaryJ n := by
  have himp : ∀ {h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ},
      h ∈ pseudoUnitarySet n → hᴴ * pseudoUnitaryJ n * h = pseudoUnitaryJ n := fun {h} hh ↦ by
    have hleft := mul_eq_one_comm.mp (mul_pseudoUnitaryJ_conjTranspose_mul_pseudoUnitaryJ hh)
    calc hᴴ * pseudoUnitaryJ n * h
        = (pseudoUnitaryJ n * pseudoUnitaryJ n) * hᴴ * pseudoUnitaryJ n * h := by
          rw [pseudoUnitaryJ_mul_self, Matrix.one_mul]
      _ = pseudoUnitaryJ n * ((pseudoUnitaryJ n * hᴴ * pseudoUnitaryJ n) * h) := by
          simp only [Matrix.mul_assoc]
      _ = pseudoUnitaryJ n := by rw [hleft, Matrix.mul_one]
  refine ⟨himp, fun h ↦ ?_⟩
  simpa only [mem_pseudoUnitarySet_iff, conjTranspose_conjTranspose] using
    himp (h := gᴴ) (by rwa [mem_pseudoUnitarySet_iff, conjTranspose_conjTranspose])

/-- Explicit inverse formula `g⁻¹ = J_n * gᴴ * J_n` for `g ∈ pseudoUnitarySet n`. -/
theorem inv_eq_of_mem_pseudoUnitarySet (hg : g ∈ pseudoUnitarySet n) :
    g⁻¹ = pseudoUnitaryJ n * gᴴ * pseudoUnitaryJ n :=
  inv_eq_right_inv (mul_pseudoUnitaryJ_conjTranspose_mul_pseudoUnitaryJ hg)

/-- `pseudoUnitarySet n` is closed under matrix inversion. -/
theorem inv_mem_pseudoUnitarySet (hg : g ∈ pseudoUnitarySet n) : g⁻¹ ∈ pseudoUnitarySet n := by
  rw [mem_pseudoUnitarySet_iff, inv_eq_of_mem_pseudoUnitarySet hg]
  have hdual := conjTranspose_mul_pseudoUnitaryJ_mul_self.mp hg
  calc pseudoUnitaryJ n * gᴴ * pseudoUnitaryJ n * pseudoUnitaryJ n *
        (pseudoUnitaryJ n * gᴴ * pseudoUnitaryJ n)ᴴ
      = pseudoUnitaryJ n * (gᴴ * (pseudoUnitaryJ n * pseudoUnitaryJ n) *
          pseudoUnitaryJ n * g) * pseudoUnitaryJ n := by
        simp only [conjTranspose_mul, pseudoUnitaryJ_conjTranspose, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
    _ = pseudoUnitaryJ n := by
        rw [pseudoUnitaryJ_mul_self, Matrix.mul_one, hdual, Matrix.mul_assoc,
          pseudoUnitaryJ_mul_self, Matrix.mul_one]

private lemma pseudoUnitary_blocks (hg : g ∈ pseudoUnitarySet n) :
    (g.toBlocks₁₁ * g.toBlocks₁₁ᴴ - g.toBlocks₁₂ * g.toBlocks₁₂ᴴ = 1) ∧
      (g.toBlocks₂₂ * g.toBlocks₂₂ᴴ - g.toBlocks₂₁ * g.toBlocks₂₁ᴴ = 1) ∧
      (g.toBlocks₁₁ * g.toBlocks₂₁ᴴ = g.toBlocks₁₂ * g.toBlocks₂₂ᴴ) := by
  have h := mem_pseudoUnitarySet_iff.mp hg
  rw [← fromBlocks_toBlocks g, pseudoUnitaryJ] at h
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, mul_neg, mul_one, mul_zero, add_zero,
    zero_add, neg_mul] at h
  obtain ⟨h11, h12, -, h22⟩ := fromBlocks_inj.mp h
  have h12' := congrArg Neg.neg h12
  simp only [neg_add_rev, neg_neg, neg_zero] at h12'
  refine ⟨?_, by rwa [neg_add_eq_sub] at h22, ?_⟩
  · simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using congrArg Neg.neg h11
  · exact sub_eq_zero.mp (by rwa [add_comm, ← sub_eq_add_neg] at h12')

/-- Block identity `A * Aᴴ - B * Bᴴ = 1` for `g ∈ pseudoUnitarySet n`. -/
theorem toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose
    (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₁₁ * g.toBlocks₁₁ᴴ - g.toBlocks₁₂ * g.toBlocks₁₂ᴴ = 1 := (pseudoUnitary_blocks hg).1

/-- Block identity `D * Dᴴ - C * Cᴴ = 1` for `g ∈ pseudoUnitarySet n`. -/
theorem toBlocks₂₂_mul_conjTranspose_sub_toBlocks₂₁_mul_conjTranspose
    (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₂₂ * g.toBlocks₂₂ᴴ - g.toBlocks₂₁ * g.toBlocks₂₁ᴴ = 1 :=
  (pseudoUnitary_blocks hg).2.1

/-- Block identity `A * Cᴴ = B * Dᴴ` for `g ∈ pseudoUnitarySet n`. -/
theorem toBlocks₁₁_mul_toBlocks₂₁_conjTranspose (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₁₁ * g.toBlocks₂₁ᴴ = g.toBlocks₁₂ * g.toBlocks₂₂ᴴ := (pseudoUnitary_blocks hg).2.2

private lemma pseudoUnitary_blocks_dual (hg : g ∈ pseudoUnitarySet n) :
    (g.toBlocks₁₁ᴴ * g.toBlocks₁₁ - g.toBlocks₂₁ᴴ * g.toBlocks₂₁ = 1) ∧
      (g.toBlocks₂₂ᴴ * g.toBlocks₂₂ - g.toBlocks₁₂ᴴ * g.toBlocks₁₂ = 1) ∧
      (g.toBlocks₁₁ᴴ * g.toBlocks₁₂ = g.toBlocks₂₁ᴴ * g.toBlocks₂₂) := by
  have hg' : gᴴ ∈ pseudoUnitarySet n := by
    rw [mem_pseudoUnitarySet_iff, conjTranspose_conjTranspose]
    exact conjTranspose_mul_pseudoUnitaryJ_mul_self.mp hg
  have hb := pseudoUnitary_blocks hg'
  have h11 : gᴴ.toBlocks₁₁ = g.toBlocks₁₁ᴴ := by ext; rfl
  have h12 : gᴴ.toBlocks₁₂ = g.toBlocks₂₁ᴴ := by ext; rfl
  have h21 : gᴴ.toBlocks₂₁ = g.toBlocks₁₂ᴴ := by ext; rfl
  have h22 : gᴴ.toBlocks₂₂ = g.toBlocks₂₂ᴴ := by ext; rfl
  simpa only [h11, h12, h21, h22, conjTranspose_conjTranspose] using hb

/-- Dual block identity `Aᴴ * A - Cᴴ * C = 1` for `g ∈ pseudoUnitarySet n`. -/
theorem conjTranspose_toBlocks₁₁_mul_sub_conjTranspose_toBlocks₂₁_mul
    (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₁₁ᴴ * g.toBlocks₁₁ - g.toBlocks₂₁ᴴ * g.toBlocks₂₁ = 1 :=
  (pseudoUnitary_blocks_dual hg).1

/-- Dual block identity `Dᴴ * D - Bᴴ * B = 1` for `g ∈ pseudoUnitarySet n`. -/
theorem conjTranspose_toBlocks₂₂_mul_sub_conjTranspose_toBlocks₁₂_mul
    (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₂₂ᴴ * g.toBlocks₂₂ - g.toBlocks₁₂ᴴ * g.toBlocks₁₂ = 1 :=
  (pseudoUnitary_blocks_dual hg).2.1

/-- Dual block identity `Aᴴ * B = Cᴴ * D` for `g ∈ pseudoUnitarySet n`. -/
theorem conjTranspose_toBlocks₁₁_mul_toBlocks₁₂ (hg : g ∈ pseudoUnitarySet n) :
    g.toBlocks₁₁ᴴ * g.toBlocks₁₂ = g.toBlocks₂₁ᴴ * g.toBlocks₂₂ :=
  (pseudoUnitary_blocks_dual hg).2.2

/-- For `g ∈ pseudoUnitarySet n`, the upper-left block `g.toBlocks₁₁` is invertible. -/
theorem isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet (hg : g ∈ pseudoUnitarySet n) :
    IsUnit g.toBlocks₁₁ := by
  have hAA := eq_add_of_sub_eq (toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose hg)
  have hpd : (g.toBlocks₁₁ * g.toBlocks₁₁ᴴ).PosDef :=
    hAA ▸ PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose g.toBlocks₁₂)
  have hdet : IsUnit (g.toBlocks₁₁ * g.toBlocks₁₁ᴴ).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [det_mul] at hdet; exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- For `g ∈ pseudoUnitarySet n`, `‖g.toBlocks₁₁⁻¹ * g.toBlocks₁₂‖ < 1`. -/
theorem l2_opNorm_inv_toBlocks₁₁_mul_toBlocks₁₂_lt_one (hg : g ∈ pseudoUnitarySet n) :
    ‖g.toBlocks₁₁⁻¹ * g.toBlocks₁₂‖ < 1 := by
  rw [← mem_matrixBall_iff, mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self]
  set A := g.toBlocks₁₁; set B := g.toBlocks₁₂
  have hAu := isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hg
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hAu
  have hinv : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hAu
  have h1 : A⁻¹ * A * (Aᴴ * (A⁻¹)ᴴ) = 1 := by
    rw [nonsing_inv_mul A hA, ← conjTranspose_mul, nonsing_inv_mul A hA, conjTranspose_one,
      Matrix.mul_one]
  have hid : 1 - (A⁻¹ * B) * (A⁻¹ * B)ᴴ = A⁻¹ * (A⁻¹)ᴴ := by
    calc 1 - (A⁻¹ * B) * (A⁻¹ * B)ᴴ
        = A⁻¹ * A * (Aᴴ * (A⁻¹)ᴴ) - A⁻¹ * (B * Bᴴ) * (A⁻¹)ᴴ := by
          rw [h1]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = A⁻¹ * (A * Aᴴ - B * Bᴴ) * (A⁻¹)ᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = A⁻¹ * (A⁻¹)ᴴ := by
          rw [toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose hg, Matrix.mul_one]
  rw [hid]
  exact (posSemidef_self_mul_conjTranspose A⁻¹).posDef_iff_isUnit.mpr
    (hinv.mul (star_eq_conjTranspose A⁻¹ ▸ hinv.star))

/-- For `g ∈ pseudoUnitarySet n`, `‖g.toBlocks₂₁ * g.toBlocks₁₁⁻¹‖ < 1`. -/
theorem l2_opNorm_toBlocks₂₁_mul_inv_toBlocks₁₁_lt_one (hg : g ∈ pseudoUnitarySet n) :
    ‖g.toBlocks₂₁ * g.toBlocks₁₁⁻¹‖ < 1 := by
  have hlt := l2_opNorm_inv_toBlocks₁₁_mul_toBlocks₁₂_lt_one (inv_mem_pseudoUnitarySet hg)
  have hinv_blocks : g⁻¹ = fromBlocks g.toBlocks₁₁ᴴ (-g.toBlocks₂₁ᴴ)
      (-g.toBlocks₁₂ᴴ) g.toBlocks₂₂ᴴ := by
    rw [inv_eq_of_mem_pseudoUnitarySet hg]
    conv_lhs => rw [← fromBlocks_toBlocks g, pseudoUnitaryJ]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [hinv_blocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, ← conjTranspose_nonsing_inv,
    Matrix.mul_neg, norm_neg, ← conjTranspose_mul, l2_opNorm_conjTranspose] at hlt
  exact hlt

section WithPoint
variable {z : Matrix (Fin n) (Fin n) ℂ}

/-- For `g ∈ pseudoUnitarySet n` and `z ∈ closedMatrixBall n`, `g.toBlocks₁₁ + z * g.toBlocks₂₁`
is invertible (`IsUnit`). -/
theorem isUnit_linFrac_denom (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    IsUnit (g.toBlocks₁₁ + z * g.toBlocks₂₁) := by
  have hA := isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hg
  have hfac : g.toBlocks₁₁ + z * g.toBlocks₂₁ =
      (1 - (-(z * (g.toBlocks₂₁ * g.toBlocks₁₁⁻¹)))) * g.toBlocks₁₁ := by
    rw [sub_neg_eq_add, add_mul, one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA), Matrix.mul_one]
  have hlt : ‖-(z * (g.toBlocks₂₁ * g.toBlocks₁₁⁻¹))‖ < 1 := by
    rw [norm_neg]
    exact (l2_opNorm_mul _ _).trans_lt <|
      (mul_le_of_le_one_left (norm_nonneg _) (mem_closedMatrixBall_iff.mp hz)).trans_lt
        (l2_opNorm_toBlocks₂₁_mul_inv_toBlocks₁₁_lt_one hg)
  exact hfac ▸ (isUnit_one_sub_of_norm_lt_one hlt).mul hA

/-- For `g ∈ pseudoUnitarySet n` and `z ∈ closedMatrixBall n`,
`(g.toBlocks₁₁ + z * g.toBlocks₂₁).det ≠ 0`. -/
theorem det_linFrac_denom_ne_zero (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    (g.toBlocks₁₁ + z * g.toBlocks₂₁).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (isUnit_linFrac_denom hg hz)).ne_zero

/-- Fundamental Hermitian defect identity for `linFrac` on `closedMatrixBall n`. -/
theorem one_sub_linFrac_mul_conjTranspose (hg : g ∈ pseudoUnitarySet n)
    (hz : z ∈ closedMatrixBall n) : 1 - linFrac g z * (linFrac g z)ᴴ =
      (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹ * (1 - z * zᴴ) *
        ((g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹)ᴴ := by
  let Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 z 0 0
  have hZ : ((Z * g) * pseudoUnitaryJ n * (Z * g)ᴴ).toBlocks₁₁ =
      (Z * pseudoUnitaryJ n * Zᴴ).toBlocks₁₁ := by
    have hassoc : (Z * g) * pseudoUnitaryJ n * (Z * g)ᴴ =
        Z * (g * pseudoUnitaryJ n * gᴴ) * Zᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hassoc, mem_pseudoUnitarySet_iff.mp hg]
  have hZ_exp : (g.toBlocks₁₁ + z * g.toBlocks₂₁) * (g.toBlocks₁₁ + z * g.toBlocks₂₁)ᴴ -
      (g.toBlocks₁₂ + z * g.toBlocks₂₂) * (g.toBlocks₁₂ + z * g.toBlocks₂₂)ᴴ = 1 - z * zᴴ := by
    have hZg : Z * g = fromBlocks (g.toBlocks₁₁ + z * g.toBlocks₂₁)
        (g.toBlocks₁₂ + z * g.toBlocks₂₂) 0 0 := by
      conv_lhs => rw [← fromBlocks_toBlocks g]
      simp [Z, fromBlocks_multiply]
    rw [hZg, pseudoUnitaryJ] at hZ
    simp only [Z, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
      mul_neg, mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_mul, conjTranspose_one] at hZ
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using congrArg Neg.neg hZ
  set P := g.toBlocks₁₁ + z * g.toBlocks₂₁; set Q := g.toBlocks₁₂ + z * g.toBlocks₂₂
  have hP : IsUnit P.det := (isUnit_iff_isUnit_det P).mp (isUnit_linFrac_denom hg hz)
  have h1 : P⁻¹ * P * (Pᴴ * (P⁻¹)ᴴ) = 1 := by
    rw [nonsing_inv_mul P hP, ← conjTranspose_mul, nonsing_inv_mul P hP, conjTranspose_one,
      Matrix.mul_one]
  calc 1 - linFrac g z * (linFrac g z)ᴴ
      = P⁻¹ * P * (Pᴴ * (P⁻¹)ᴴ) - P⁻¹ * (Q * Qᴴ) * (P⁻¹)ᴴ := by
        rw [h1, linFrac_def]; simp only [P, Q, conjTranspose_mul, Matrix.mul_assoc]
    _ = P⁻¹ * (P * Pᴴ - Q * Qᴴ) * (P⁻¹)ᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = P⁻¹ * (1 - z * zᴴ) * (P⁻¹)ᴴ := by rw [hZ_exp]

/-- For `g ∈ pseudoUnitarySet n`, `linFrac g` maps `closedMatrixBall n` into itself. -/
theorem linFrac_mem_closedMatrixBall (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    linFrac g z ∈ closedMatrixBall n := by
  rw [mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self,
    one_sub_linFrac_mul_conjTranspose hg hz]
  exact (mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self.mp
    hz).mul_mul_conjTranspose_same _

/-- For `g ∈ pseudoUnitarySet n`, `linFrac g` maps `matrixBall n` into itself. -/
theorem linFrac_mem_matrixBall (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ matrixBall n) :
    linFrac g z ∈ matrixBall n := by
  have hz_cl := matrixBall_subset_closedMatrixBall n hz
  rw [mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self,
    one_sub_linFrac_mul_conjTranspose hg hz_cl]
  have hpsd := (mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self.mp
    hz_cl).mul_mul_conjTranspose_same (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹
  have hPinv : IsUnit (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr (isUnit_linFrac_denom hg hz_cl)
  have hpd := mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self.mp hz
  exact hpsd.posDef_iff_isUnit.mpr ((hPinv.mul hpd.isUnit).mul
    (star_eq_conjTranspose (g.toBlocks₁₁ + z * g.toBlocks₂₁)⁻¹ ▸ hPinv.star))

/-- For `g ∈ pseudoUnitarySet n`, `linFrac g` maps `unitaryGroup (Fin n) ℂ` into itself. -/
theorem linFrac_mem_unitaryGroup (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ unitaryGroup (Fin n) ℂ) :
    linFrac g z ∈ unitaryGroup (Fin n) ℂ := by
  have hdef := one_sub_linFrac_mul_conjTranspose hg (unitaryGroup_subset_closedMatrixBall n hz)
  have hu1 : z * zᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hz
  rw [hu1, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_eq_zero, eq_comm] at hdef
  rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨mul_eq_one_comm.mp hdef, hdef⟩

/-- Right-action composition law on `closedMatrixBall n`:
`linFrac (g₁ * g₂) z = linFrac g₂ (linFrac g₁ z)`. -/
theorem linFrac_mul (hg₁ : g₁ ∈ pseudoUnitarySet n) (hg₂ : g₂ ∈ pseudoUnitarySet n)
    (hz : z ∈ closedMatrixBall n) : linFrac (g₁ * g₂) z = linFrac g₂ (linFrac g₁ z) := by
  set P₁ := g₁.toBlocks₁₁ + z * g₁.toBlocks₂₁; set Q₁ := g₁.toBlocks₁₂ + z * g₁.toBlocks₂₂
  set w := linFrac g₁ z
  have hP₁ : IsUnit P₁.det := (isUnit_iff_isUnit_det _).mp (isUnit_linFrac_denom hg₁ hz)
  have hP₂ : IsUnit (g₂.toBlocks₁₁ + w * g₂.toBlocks₂₁).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_linFrac_denom hg₂ (linFrac_mem_closedMatrixBall hg₁ hz))
  have hPw : P₁ * w = Q₁ := by
    dsimp only [w, linFrac]; rw [← Matrix.mul_assoc, mul_nonsing_inv P₁ hP₁, Matrix.one_mul]
  set P₂ := g₂.toBlocks₁₁ + w * g₂.toBlocks₂₁; set Q₂ := g₂.toBlocks₁₂ + w * g₂.toBlocks₂₂
  have hd : (g₁ * g₂).toBlocks₁₁ + z * (g₁ * g₂).toBlocks₂₁ = P₁ * P₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks g₁, ← fromBlocks_toBlocks g₂]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]
    rw [show (g₁.toBlocks₁₁ * g₂.toBlocks₁₁ + g₁.toBlocks₁₂ * g₂.toBlocks₂₁) +
      z * (g₁.toBlocks₂₁ * g₂.toBlocks₁₁ + g₁.toBlocks₂₂ * g₂.toBlocks₂₁) =
      P₁ * g₂.toBlocks₁₁ + Q₁ * g₂.toBlocks₂₁ by dsimp only [P₁, Q₁]; noncomm_ring, ← hPw]
    dsimp only [P₂]; noncomm_ring
  have hn : (g₁ * g₂).toBlocks₁₂ + z * (g₁ * g₂).toBlocks₂₂ = P₁ * Q₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks g₁, ← fromBlocks_toBlocks g₂]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
    rw [show (g₁.toBlocks₁₁ * g₂.toBlocks₁₂ + g₁.toBlocks₁₂ * g₂.toBlocks₂₂) +
      z * (g₁.toBlocks₂₁ * g₂.toBlocks₁₂ + g₁.toBlocks₂₂ * g₂.toBlocks₂₂) =
      P₁ * g₂.toBlocks₁₂ + Q₁ * g₂.toBlocks₂₂ by dsimp only [P₁, Q₁]; noncomm_ring, ← hPw]
    dsimp only [Q₂]; noncomm_ring
  have hinv : (P₁ * P₂)⁻¹ = P₂⁻¹ * P₁⁻¹ := inv_eq_left_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₁⁻¹ P₁ P₂, nonsing_inv_mul P₁ hP₁, Matrix.one_mul,
      nonsing_inv_mul P₂ hP₂]
  rw [linFrac_def, hd, hn, hinv, Matrix.mul_assoc, ← Matrix.mul_assoc P₁⁻¹ P₁ Q₂,
    nonsing_inv_mul P₁ hP₁, Matrix.one_mul]; rfl

/-- Right-action inverse law `linFrac g⁻¹ (linFrac g z) = z` on `closedMatrixBall n`. -/
theorem linFrac_inv_apply (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    linFrac g⁻¹ (linFrac g z) = z := by
  have hg_det : IsUnit g.det := (isUnit_iff_isUnit_det g).mp (isUnit_of_mem_pseudoUnitarySet hg)
  rw [← linFrac_mul hg (inv_mem_pseudoUnitarySet hg) hz, mul_nonsing_inv g hg_det, linFrac_one]

/-- Dual inverse law `linFrac g (linFrac g⁻¹ z) = z` on `closedMatrixBall n`. -/
theorem linFrac_apply_inv (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    linFrac g (linFrac g⁻¹ z) = z := by
  have hg_det : IsUnit g.det := (isUnit_iff_isUnit_det g).mp (isUnit_of_mem_pseudoUnitarySet hg)
  rw [← linFrac_mul (inv_mem_pseudoUnitarySet hg) hg hz, nonsing_inv_mul g hg_det, linFrac_one]

/-- For `g ∈ pseudoUnitarySet n`, `linFrac g` is complex differentiable on `closedMatrixBall n`. -/
theorem differentiableAt_linFrac (hg : g ∈ pseudoUnitarySet n) (hz : z ∈ closedMatrixBall n) :
    DifferentiableAt ℂ (linFrac g) z := by
  let P : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ g.toBlocks₁₁ + w * g.toBlocks₂₁
  let Q : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ g.toBlocks₁₂ + w * g.toBlocks₂₂
  have hP_ent : ∀ i j : Fin n, DifferentiableAt ℂ (fun w ↦ P w i j) z := fun i j ↦ by
    change DifferentiableAt ℂ (fun w ↦ g.toBlocks₁₁ i j + ∑ k, w i k * g.toBlocks₂₁ k j) z
    exact (differentiableAt_const _).fun_add
      (DifferentiableAt.fun_sum fun k _ ↦ (differentiable_entry i k z).mul_const _)
  have hQ_ent : ∀ i j : Fin n, DifferentiableAt ℂ (fun w ↦ Q w i j) z := fun i j ↦ by
    change DifferentiableAt ℂ (fun w ↦ g.toBlocks₁₂ i j + ∑ k, w i k * g.toBlocks₂₂ k j) z
    exact (differentiableAt_const _).fun_add
      (DifferentiableAt.fun_sum fun k _ ↦ (differentiable_entry i k z).mul_const _)
  have hadj_ent : ∀ i j : Fin n, DifferentiableAt ℂ (fun w ↦ (P w).adjugate i j) z := fun i j ↦ by
    rw [show (fun w ↦ (P w).adjugate i j) = fun w ↦ ((P w).updateRow j (Pi.single i 1)).det from
      funext fun w ↦ adjugate_apply (P w) i j]
    refine differentiableAt_det fun r s ↦ ?_
    rcases eq_or_ne r j with rfl | hr
    · simp only [updateRow_self]; exact differentiableAt_const _
    · simp only [updateRow_ne hr]; exact hP_ent r s
  have hPinv_ent : ∀ i j : Fin n, DifferentiableAt ℂ (fun w ↦ (P w)⁻¹ i j) z := fun i j ↦ by
    have heq : (fun w ↦ (P w)⁻¹ i j) = fun w ↦ ((P w).det)⁻¹ * (P w).adjugate i j :=
      funext fun w ↦ by
        have h := inv_def (P w); rw [Ring.inverse_eq_inv'] at h; exact congrFun (congrFun h i) j
    rw [heq]
    exact ((differentiableAt_det hP_ent).inv (det_linFrac_denom_ne_zero hg hz)).fun_mul
      (hadj_ent i j)
  refine differentiableAt_matrix_of_entries fun i j ↦ ?_
  change DifferentiableAt ℂ (fun w ↦ ∑ k, (P w)⁻¹ i k * Q w k j) z
  exact DifferentiableAt.fun_sum fun k _ ↦ (hPinv_ent i k).fun_mul (hQ_ent k j)

end WithPoint

/-- For `g ∈ pseudoUnitarySet n`, `linFrac g` is a biholomorphic automorphism of `matrixBall n`. -/
theorem isBiholomorphicOn_linFrac (hg : g ∈ pseudoUnitarySet n) :
    Complex.IsBiholomorphicOn (linFrac g) (matrixBall n) (matrixBall n) := by
  have hsub := matrixBall_subset_closedMatrixBall n
  exact Complex.IsBiholomorphicOn.of_inv
    (fun _ hz ↦ (differentiableAt_linFrac hg (hsub hz)).differentiableWithinAt)
    (fun _ hz ↦
      (differentiableAt_linFrac (inv_mem_pseudoUnitarySet hg) (hsub hz)).differentiableWithinAt)
    (fun _ hz ↦ linFrac_mem_matrixBall hg hz)
    (fun _ hz ↦ linFrac_mem_matrixBall (inv_mem_pseudoUnitarySet hg) hz)
    (fun _ hz ↦ linFrac_inv_apply hg (hsub hz))
    (fun _ hz ↦ linFrac_apply_inv hg (hsub hz))

/-- **Stabilizer of $0$ in $\mathrm{U}(n, n)$**: for `g ∈ pseudoUnitarySet n`, `linFrac g 0 = 0`
iff `g` is block-diagonal with unitary diagonal blocks in $\mathrm{U}(n) \times \mathrm{U}(n)$. -/
theorem linFrac_zero_eq_zero_iff (hg : g ∈ pseudoUnitarySet n) :
    linFrac g 0 = 0 ↔
      ∃ a d : Matrix.unitaryGroup (Fin n) ℂ, g = Matrix.fromBlocks a.1 0 0 d.1 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨a, d, h⟩ ↦ by subst h; simp [linFrac]⟩
  simp only [linFrac, zero_mul, add_zero] at h0
  have hA_det : IsUnit g.toBlocks₁₁.det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hg)
  have hB : g.toBlocks₁₂ = 0 := by
    rw [← Matrix.one_mul g.toBlocks₁₂, ← mul_nonsing_inv _ hA_det, Matrix.mul_assoc, h0,
      Matrix.mul_zero]
  have hAA : g.toBlocks₁₁ * g.toBlocks₁₁ᴴ = 1 := by
    simpa [hB] using toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose hg
  have hA_unit : g.toBlocks₁₁ ∈ unitaryGroup (Fin n) ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨mul_eq_one_comm.mp hAA, hAA⟩
  have hCC : g.toBlocks₂₁ᴴ * g.toBlocks₂₁ = 0 := by
    have hAC := conjTranspose_toBlocks₁₁_mul_sub_conjTranspose_toBlocks₂₁_mul hg
    rwa [mul_eq_one_comm.mp hAA, sub_eq_self] at hAC
  have hC : g.toBlocks₂₁ = 0 := by
    have hnorm : ‖g.toBlocks₂₁ᴴ * g.toBlocks₂₁‖ = 0 := by rw [hCC, norm_zero]
    rw [l2_opNorm_conjTranspose_mul_self, mul_self_eq_zero] at hnorm
    exact norm_eq_zero.mp hnorm
  have hDD : g.toBlocks₂₂ * g.toBlocks₂₂ᴴ = 1 := by
    simpa [hC] using toBlocks₂₂_mul_conjTranspose_sub_toBlocks₂₁_mul_conjTranspose hg
  have hD_unit : g.toBlocks₂₂ ∈ unitaryGroup (Fin n) ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨mul_eq_one_comm.mp hDD, hDD⟩
  refine ⟨⟨g.toBlocks₁₁, hA_unit⟩, ⟨g.toBlocks₂₂, hD_unit⟩, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks g]
  rw [hB, hC]

end PseudoUnitaryAPI

/-- Block-diagonal embedding $\mathrm{U}(n) \times \mathrm{U}(n) \hookrightarrow
\mathrm{U}(n, n)$. -/
theorem fromBlocks_mem_pseudoUnitarySet {n : ℕ} {a d : Matrix (Fin n) (Fin n) ℂ}
    (ha : a ∈ unitaryGroup (Fin n) ℂ) (hd : d ∈ unitaryGroup (Fin n) ℂ) :
    Matrix.fromBlocks a 0 0 d ∈ pseudoUnitarySet n := by
  have ha1 : a * aᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem ha
  have hd1 : d * dᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hd
  simp [mem_pseudoUnitarySet_iff, pseudoUnitaryJ, fromBlocks_conjTranspose, fromBlocks_multiply,
    ha1, hd1]

/-- **Transitivity of $\mathrm{U}(n, n)$ on $\mathrm{B}_n$**: for every `z₀ ∈ matrixBall n`, there
exists `g ∈ pseudoUnitarySet n` such that `linFrac g 0 = z₀`. -/
theorem exists_mem_pseudoUnitarySet_linFrac_zero_eq {n : ℕ}
    {z₀ : Matrix (Fin n) (Fin n) ℂ} (hz₀ : z₀ ∈ matrixBall n) :
    ∃ g ∈ pseudoUnitarySet n, linFrac g 0 = z₀ := by
  obtain ⟨U, V, hz_svd⟩ := exists_unitary_mul_diagonal_mul_unitary z₀
  let s : Fin n → ℝ := fun i ↦ (toEuclideanLin z₀).singularValues i
  have hs_lt : ∀ i : Fin n, |s i| < 1 := fun i ↦ by
    have hsvd_eq : (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun j : Fin n ↦ (s j : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ) = z₀ := hz_svd.symm
    have hdiag_norm : ‖fun j : Fin n ↦ (s j : ℂ)‖ < 1 := by
      rw [← l2_opNorm_diagonal, ← l2_opNorm_unitary_mul U.2, ← l2_opNorm_mul_unitary _ V.2, hsvd_eq]
      exact mem_matrixBall_iff.mp hz₀
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun j : Fin n ↦ (s j : ℂ)) i).trans_lt hdiag_norm
  have hpos : ∀ i : Fin n, 0 < 1 - s i ^ 2 := fun i ↦
    sub_pos.mpr (by simpa only [sq_abs] using pow_lt_one₀ (abs_nonneg _) (hs_lt i) two_ne_zero)
  let c : Fin n → ℝ := fun i ↦ (Real.sqrt (1 - s i ^ 2))⁻¹
  let t : Fin n → ℝ := fun i ↦ s i * c i
  have hct : ∀ i : Fin n, c i * c i - t i * t i = 1 := fun i ↦ by
    have hsq : Real.sqrt (1 - s i ^ 2) ^ 2 = 1 - s i ^ 2 := Real.sq_sqrt (hpos i).le
    calc c i * c i - t i * t i = (1 - s i ^ 2) * ((Real.sqrt (1 - s i ^ 2)) ^ 2)⁻¹ := by
          dsimp only [c, t]; ring_nf
      _ = 1 := by rw [hsq, mul_inv_cancel₀ (hpos i).ne']
  let Cd : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (c i : ℂ)
  let Td : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (t i : ℂ)
  let h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks Cd Td Td Cd
  have hh_mem : h ∈ pseudoUnitarySet n := by
    have hCd : Cdᴴ = Cd := by simp [Cd]
    have hTd : Tdᴴ = Td := by simp [Td]
    have hcomm : Cd * Td = Td * Cd := by simp [Cd, Td, diagonal_mul_diagonal, mul_comm]
    have hdiff : Cd * Cd - Td * Td = 1 := by
      rw [show Cd * Cd - Td * Td = diagonal fun i ↦ ((c i * c i - t i * t i : ℝ) : ℂ) by
        simp [Cd, Td, diagonal_mul_diagonal, ← diagonal_sub], ← diagonal_one]
      congr 1; funext i; exact_mod_cast hct i
    have h11 : -(Cd * Cd) + Td * Td = -1 :=
      (by abel : -(Cd * Cd) + Td * Td = -(Cd * Cd - Td * Td)).trans (by rw [hdiff])
    have h22 : -(Td * Td) + Cd * Cd = 1 := by rw [neg_add_eq_sub, hdiff]
    simp [h, mem_pseudoUnitarySet_iff, pseudoUnitaryJ, fromBlocks_conjTranspose,
      fromBlocks_multiply, hCd, hTd, hcomm, h11, h22]
  have hh0 : linFrac h 0 = diagonal fun i ↦ (s i : ℂ) := by
    have hc_ne : ∀ i : Fin n, (c i : ℂ) ≠ 0 := fun i ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hpos i)))
    have hCd_inv : Cd⁻¹ = diagonal fun i ↦ (c i : ℂ)⁻¹ := inv_eq_right_inv <| by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hc_ne i)
    simp only [linFrac, h, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₂, zero_mul, add_zero, hCd_inv, Td, diagonal_mul_diagonal]
    congr 1; funext i; dsimp only [t]; push_cast
    rw [mul_comm (s i : ℂ), inv_mul_cancel_left₀ (hc_ne i)]
  let k : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℂ)ᴴ 0 0 (V : Matrix (Fin n) (Fin n) ℂ)
  have hk_mem : k ∈ pseudoUnitarySet n :=
    fromBlocks_mem_pseudoUnitarySet (Unitary.star_mem U.2) V.2
  refine ⟨h * k, mul_mem_pseudoUnitarySet hh_mem hk_mem, ?_⟩
  rw [linFrac_mul hh_mem hk_mem (zero_mem_closedMatrixBall n), hh0]
  have hUinv : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ)⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) :=
    inv_eq_right_inv (by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.2)
  simp only [linFrac, k, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂, mul_zero, add_zero, zero_add, hUinv]
  rw [← Matrix.mul_assoc]; exact hz_svd.symm

end PseudoUnitary

end Papers.arxiv_2109_09168
