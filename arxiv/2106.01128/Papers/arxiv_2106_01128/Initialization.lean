module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01128.GromovWasserstein
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Rank First Lower Bound Initialization (Proposition 1)

This module formalizes Proposition 1 (`prop:init`, Section 4, proof in Appendix A.1) of
Scetbon–Peyré–Cuturi (`arXiv:2106.01128`), adapting Mémoli's first lower bound to the
low-rank coupling setting.

## Main results

* `initCostMatrix_le_gwEnergy_inner`: pointwise lower bound
  `(√x̃_i - √ỹ_j)² ≤ ∑_{i',j'} (A_{i,i'} - B_{j,j'})² P_{i',j'}` for every coupling `P ∈ Π_{a,b}`.
* `matInner_initCostMatrix_le_gwEnergy`: coupling-level bound `⟨C̃, P⟩ ≤ 𝒬_{A,B}(P)`.
* `prop_init`: **Proposition 1 (`prop:init`)**,
  `LOT⁽ʳ⁾_α(C̃, a, b) ≤ GW-LR⁽ʳ⁾_α((a, A), (b, B))`.
* `prop_init_entropic`: the entropic variant proved in Appendix A.1 (L989–992),
  `LOT⁽ʳ⁾_{ε,α}(C̃, a, b) ≤ GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))`.
* `initCostMatrix_lowRankFactorization`: exact rank-3 (1D squared-Euclidean) factorization
  `C̃ = C̃₁ C̃₂ᵀ` (Section 4, L638).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2106_01128

universe u

section InitializationBounds

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Nonnegativity of `x̃_i = (A^{⊙2} a)_i` whenever `a` has nonnegative entries. -/
theorem initCostVector_nonneg (A : Matrix n n ℝ) {a : n → ℝ} (ha : ∀ i, 0 ≤ a i) (i : n) :
    0 ≤ initCostVector A a i := by
  rw [initCostVector_apply]
  exact Finset.sum_nonneg fun i' _ ↦ mul_nonneg (sq_nonneg _) (ha i')

/-- Pointwise weighted reverse-Minkowski inequality (Appendix A.1, L978–981):
for any `P ∈ Π_{a,b}`, `(√x̃_i - √ỹ_j)² ≤ ∑_{i',j'} (A_{i,i'} - B_{j,j'})² P_{i',j'}`. -/
theorem initCostMatrix_le_gwEnergy_inner {a : n → ℝ} {b : m → ℝ}
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) {P : Matrix n m ℝ} (hP : P ∈ Couplings a b)
    (i : n) (j : m) :
    initCostMatrix A B a b i j ≤
      ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i' j' := by
  rw [mem_couplings_iff, Matrix.hasMarginals_def] at hP
  have ha : ∀ i', 0 ≤ a i' := fun i' ↦ by
    rw [← hP.2.1 i']
    exact Finset.sum_nonneg fun j' _ ↦ hP.1 i' j'
  have hb : ∀ j', 0 ≤ b j' := fun j' ↦ by
    rw [← hP.2.2 j']
    exact Finset.sum_nonneg fun i' _ ↦ hP.1 i' j'
  have hx : 0 ≤ initCostVector A a i := initCostVector_nonneg A ha i
  have hy : 0 ≤ initCostVector B b j := initCostVector_nonneg B hb j
  have hsumA : ∑ i', ∑ j', A i i' ^ 2 * P i' j' = initCostVector A a i := by
    rw [initCostVector_apply]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← Finset.mul_sum, hP.2.1 i']
  have hsumB : ∑ i', ∑ j', B j j' ^ 2 * P i' j' = initCostVector B b j := by
    rw [initCostVector_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← Finset.mul_sum, hP.2.2 j']
  have hcs_sq :
      (∑ i', ∑ j', A i i' * B j j' * P i' j') ^ 2 ≤
        initCostVector A a i * initCostVector B b j := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × m))
      (fun p ↦ A i p.1 * Real.sqrt (P p.1 p.2))
      (fun p ↦ B j p.2 * Real.sqrt (P p.1 p.2))
    have hlhs :
        (∑ p : n × m, (A i p.1 * Real.sqrt (P p.1 p.2)) * (B j p.2 * Real.sqrt (P p.1 p.2))) =
          ∑ i', ∑ j', A i i' * B j j' * P i' j' := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      have hsq : Real.sqrt (P i' j') * Real.sqrt (P i' j') = P i' j' :=
        Real.mul_self_sqrt (hP.1 i' j')
      calc
        A i i' * Real.sqrt (P i' j') * (B j j' * Real.sqrt (P i' j'))
            = A i i' * B j j' * (Real.sqrt (P i' j') * Real.sqrt (P i' j')) := by ring
        _ = A i i' * B j j' * P i' j' := by rw [hsq]
    have hrhsA :
        ∑ p : n × m, (A i p.1 * Real.sqrt (P p.1 p.2)) ^ 2 = initCostVector A a i := by
      rw [Fintype.sum_prod_type, ← hsumA]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hP.1 i' j')]
    have hrhsB :
        ∑ p : n × m, (B j p.2 * Real.sqrt (P p.1 p.2)) ^ 2 = initCostVector B b j := by
      rw [Fintype.sum_prod_type, ← hsumB]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hP.1 i' j')]
    rw [hlhs, hrhsA, hrhsB] at hprod
    exact hprod
  have hcs :
      ∑ i', ∑ j', A i i' * B j j' * P i' j' ≤
        Real.sqrt (initCostVector A a i) * Real.sqrt (initCostVector B b j) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hexp :
      ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i' j' =
        initCostVector A a i + initCostVector B b j -
          2 * ∑ i', ∑ j', A i i' * B j j' * P i' j' := by
    have hpt : ∀ i' j',
        (A i i' - B j j') ^ 2 * P i' j' =
          (A i i' ^ 2 * P i' j' + B j j' ^ 2 * P i' j') - 2 * (A i i' * B j j' * P i' j') :=
      fun i' j' ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2 : ∑ i', ∑ j', 2 * (A i i' * B j j' * P i' j') =
        2 * ∑ i', ∑ j', A i i' * B j j' * P i' j' := by
      simp only [Finset.mul_sum]
    rw [h2, hsumA, hsumB]
  rw [initCostMatrix_apply, hexp]
  have hsqx : Real.sqrt (initCostVector A a i) ^ 2 = initCostVector A a i := Real.sq_sqrt hx
  have hsqy : Real.sqrt (initCostVector B b j) ^ 2 = initCostVector B b j := Real.sq_sqrt hy
  nlinarith [hsqx, hsqy, hcs]

/-- Coupling-level first lower bound (Appendix A.1, L983–986):
for any `P ∈ Π_{a,b}`, `⟨C̃, P⟩ ≤ 𝒬_{A,B}(P)`. -/
theorem matInner_initCostMatrix_le_gwEnergy {a : n → ℝ} {b : m → ℝ}
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) {P : Matrix n m ℝ} (hP : P ∈ Couplings a b) :
    matInner (initCostMatrix A B a b) P ≤ gwEnergy A B P := by
  have hP0 : ∀ i j, 0 ≤ P i j := (mem_couplings_iff.mp hP).1
  rw [matInner_eq_sum, gwEnergy_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc
    initCostMatrix A B a b i j * P i j
        ≤ (∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i' j') * P i j :=
      mul_le_mul_of_nonneg_right (initCostMatrix_le_gwEnergy_inner A B hP i j) (hP0 i j)
    _ = ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j' := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      ring

/-- Exact 1D squared-Euclidean rank-3 factorization `C̃ = C̃₁ C̃₂ᵀ` of the initialization cost
matrix `C̃_{i,j} = (√x̃_i - √ỹ_j)²` (Section 4, L638). -/
noncomputable def initCostFactor₁ (A : Matrix n n ℝ) (a : n → ℝ) : Matrix n (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    match k with
    | ⟨0, _⟩ => initCostVector A a i
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => -Real.sqrt 2 * Real.sqrt (initCostVector A a i)

/-- Right factor `C̃₂ = [1_m, ỹ, √2 √ỹ]` for the initialization cost matrix `C̃`. -/
noncomputable def initCostFactor₂ (B : Matrix m m ℝ) (b : m → ℝ) : Matrix m (Fin 3) ℝ :=
  Matrix.of fun j k ↦
    match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => initCostVector B b j
    | ⟨2, _⟩ => Real.sqrt 2 * Real.sqrt (initCostVector B b j)

/-- `C̃ = C̃₁ C̃₂ᵀ` whenever `a` and `b` have nonnegative entries (Section 4, L638). -/
theorem initCostMatrix_eq_mul_transpose {a : n → ℝ} {b : m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    initCostMatrix A B a b = initCostFactor₁ A a * (initCostFactor₂ B b)ᵀ := by
  ext i j
  rw [initCostMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [initCostFactor₁, initCostFactor₂, Matrix.transpose_apply, Matrix.of_apply]
  have hx : Real.sqrt (initCostVector A a i) ^ 2 = initCostVector A a i :=
    Real.sq_sqrt (initCostVector_nonneg A ha i)
  have hy : Real.sqrt (initCostVector B b j) ^ 2 = initCostVector B b j :=
    Real.sq_sqrt (initCostVector_nonneg B hb j)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [hx, hy, h2]

end InitializationBounds

section Proposition1

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r] [Nonempty r] [DecidableEq r]

/-- **Proposition 1 (`prop:init`, Section 4, proof in Appendix A.1, entropic form)**:
for all `ε : ℝ`, `r` nonempty, `0 < α ≤ 1 / |r|`, `a ∈ Δ_n`, `b ∈ Δ_m`,
`LOT⁽ʳ⁾_{ε,α}(C̃, a, b) ≤ GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))`. -/
theorem prop_init_entropic {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) :
    lotEntropicAlpha (initCostMatrix A B a b) a b r ε α ≤
      gwLowRankEnt a A b B r ε α := by
  have hne : (feasibleCAlpha (r := r) a b α).Nonempty := feasibleCAlpha_nonempty ha hb hα_le
  have hcont : ContinuousOn
      (fun ξ : LowRankFactor n m r ↦
        matInner (initCostMatrix A B a b) ξ.coupling - ε * jointEntropy ξ)
      (feasibleCAlpha a b α) := by
    have h1 : ContinuousOn
        (fun ξ : LowRankFactor n m r ↦ matInner (initCostMatrix A B a b) ξ.coupling)
        (feasibleCAlpha a b α) := by
      have hi : Continuous (fun P : Matrix n m ℝ ↦ matInner (initCostMatrix A B a b) P) := by
        have hfun : (fun P : Matrix n m ℝ ↦ matInner (initCostMatrix A B a b) P) =
            fun P ↦ ∑ i, ∑ j, initCostMatrix A B a b i j * P i j := by
          funext P; exact matInner_eq_sum _ P
        rw [hfun]
        fun_prop
      exact hi.comp_continuousOn (continuousOn_coupling_feasibleCAlpha a b α)
    have h2 : ContinuousOn (fun ξ : LowRankFactor n m r ↦ ε * jointEntropy ξ)
        (feasibleCAlpha a b α) := by
      have hj : Continuous (jointEntropy (n := n) (m := m) (r := r)) := by
        have hfun : jointEntropy (n := n) (m := m) (r := r) = fun ξ ↦ -negEntropy ξ := by
          funext ξ; exact jointEntropy_eq_neg ξ
        rw [hfun]
        exact continuous_negEntropy.neg
      exact (continuous_const.mul hj).continuousOn
    exact h1.sub h2
  obtain ⟨ξ₀, hξ₀, hmin₀⟩ :=
    (feasibleCAlpha_isCompact ha hb hα_pos).exists_isMinOn hne hcont
  have hbdd : BddBelow
      ((fun ξ : LowRankFactor n m r ↦
        matInner (initCostMatrix A B a b) ξ.coupling - ε * jointEntropy ξ) ''
        feasibleCAlpha a b α) :=
    ⟨matInner (initCostMatrix A B a b) ξ₀.coupling - ε * jointEntropy ξ₀,
      fun _ ⟨ζ, hζ, hζeq⟩ ↦ hζeq ▸ hmin₀ hζ⟩
  rw [lotEntropicAlpha_eq_sInf, gwLowRankEnt_eq_sInf]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hC := feasibleC_coupling_mem_couplings (feasibleCAlpha_subset_feasibleC a b α hξ)
  have hle :
      matInner (initCostMatrix A B a b) ξ.coupling - ε * jointEntropy ξ ≤
        gwEnergy A B ξ.coupling - ε * jointEntropy ξ :=
    sub_le_sub_right (matInner_initCostMatrix_le_gwEnergy A B hC) _
  exact (csInf_le hbdd ⟨ξ, hξ, rfl⟩).trans hle

/-- **Proposition 1 (`prop:init`, Section 4, L626–637)**:
with `x̃ = A^{⊙2} a`, `ỹ = B^{⊙2} b`, and `C̃_{i,j} = (√x̃_i - √ỹ_j)²`, for all nonempty `r`
and `0 < α ≤ 1 / |r|`,
`LOT⁽ʳ⁾_α(C̃, a, b) ≤ GW-LR⁽ʳ⁾_α((a, A), (b, B))`. -/
theorem prop_init {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    lotAlpha (initCostMatrix A B a b) a b r α ≤ gwLowRankAlpha a A b B r α := by
  have h := prop_init_entropic (r := r) ha hb hα_pos hα_le A B 0
  simpa only [lotEntropicAlpha_eq_sInf, lotAlpha_eq_sInf, gwLowRankEnt_zero, zero_mul, sub_zero]
    using h

end Proposition1

end Papers.arxiv_2106_01128

end
