module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Tomohiro Sogabe, "Adaptive
   projected SOR algorithms for nonnegative quadratic programming", arXiv:2112.05311,
   https://arxiv.org/abs/2112.05311. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Projected SOR, Adaptive PSOR Trajectories, and Energy Dissipation

Core nonnegative quadratic program `(P1)` formulations, coordinatewise SOR / PSOR / APSOR
iterations (Algorithms 1–2), structural bridges to `PaperLib` matrix splittings, LCPs, and
convex QPs, componentwise and full-sweep dissipation identities and inequalities (Lemmas 1–2),
and concrete `Fin 2` non-vacuity and sharpness witnesses from Yuto Miyatake and Tomohiro Sogabe,
*"Adaptive projected SOR algorithms for nonnegative quadratic programming"* (`arXiv:2112.05311`,
submitted 2021-12-09; `draft_nqp.tex`):

1. **Problem `(P1)`**: `nonnegOrthant`, `nqpObj`, `nonnegOrthant_eq_qpFeasibleSet`,
   `nqpObj_eq`, `continuous_nqpObj`.
2. **Coordinatewise SOR, Algorithm 1, and Algorithm 2**:
   `sorSingleStep`, `psorSingleStep`, `sorStep`, `psorStep`, `apsorIter`, `psorIter`, with
   recurrence identities (`sorStep_apply`, `psorStep_apply`), `Matrix.splittingStep` bridge
   (`sorStep_eq_splittingStep`), nonnegativity invariance, joint continuity, and fixed-point
   equivalences (`psorStep_eq_self_iff_isLCPSolution`, `psorStep_eq_self_iff_isQPPrimalOpt`).
3. **Componentwise dissipation and Lemmas 1–2**:
   `nqpObj_sorSingleStep_sub_eq`, `nqpObj_sorStep_sub_eq`, `nqpObj_psorSingleStep_sub_le`,
   `nqpObj_psorStep_sub_le`, `lemma1_psor_dissipation`, `nqpObj_psorStep_le`,
   `lemma2_apsor_dissipation`, and `nqpObj_apsorIter_antitone`.
4. **Concrete `Fin 2` witnesses**: coupled SPD strict dissipation
   (`exists_psor_strict_dissipation_fin2`) and `ω = 2` oscillation sharpness
   (`exists_psor_boundary_oscillation_fin2`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05311

open Matrix Set
open scoped BigOperators

/-! ### Nonnegative Quadratic Programming `(P1)` -/

section ProblemBasic

/-- Nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- `nonnegOrthant ι` coincides with the QP feasible set `Optimization.qpFeasibleSet (-1) 0`. -/
theorem nonnegOrthant_eq_qpFeasibleSet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    nonnegOrthant ι = Optimization.qpFeasibleSet (-1 : Matrix ι ι ℝ) 0 := by
  ext x
  simp only [mem_nonnegOrthant_iff, Optimization.mem_qpFeasibleSet_iff,
    Optimization.isQPFeasible_iff, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
    Pi.zero_apply, neg_nonpos]

/-- Nonnegative quadratic programming objective `V(x) = (1 / 2) * xᵀ A x - xᵀ b` of `(P1)`. -/
noncomputable def nqpObj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ℝ :=
  Optimization.qpObj A (-b) x

/-- Definitional unfolding of `nqpObj`. -/
theorem nqpObj_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    nqpObj A b x = Optimization.qpObj A (-b) x :=
  rfl

/-- Explicit paper formula `V(x) = (1 / 2) * xᵀ A x - xᵀ b` for `nqpObj`. -/
theorem nqpObj_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    nqpObj A b x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b := by
  rw [nqpObj_def, Optimization.qpObj_def, neg_dotProduct, dotProduct_comm b x]
  ring

/-- `nqpObj` is continuous on `ι → ℝ`. -/
theorem continuous_nqpObj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Continuous (nqpObj A b) :=
  Optimization.continuous_qpObj A (-b)

end ProblemBasic

/-! ### Coordinatewise SOR, PSOR (Algorithm 1), and APSOR (Algorithm 2) -/

section SingleStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single coordinate `i` update of the unprojected SOR method `\eqref{sor}` with parameter `ω`. -/
noncomputable def sorSingleStep (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    ι → ℝ :=
  Function.update x i
    ((1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j))

/-- Definitional formula for `sorSingleStep`. -/
theorem sorSingleStep_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    sorSingleStep A b ω x i = Function.update x i
      ((1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)) := rfl

@[simp, grind =]
theorem sorSingleStep_apply_self (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    sorSingleStep A b ω x i i =
      (1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) := by
  simp [sorSingleStep_def]

@[simp, grind =]
theorem sorSingleStep_apply_ne (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) {i j : ι}
    (hji : j ≠ i) : sorSingleStep A b ω x i j = x j := by
  simp [sorSingleStep_def, hji]

@[simp, grind =]
theorem sorSingleStep_zero_omega (A : Matrix ι ι ℝ) (b : ι → ℝ) (x : ι → ℝ) (i : ι) :
    sorSingleStep A b 0 x i = x := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- Single coordinate `i` update of Projected SOR (PSOR, Algorithm 1) with parameter `ω`. -/
noncomputable def psorSingleStep (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    ι → ℝ :=
  Function.update x i
    (max ((1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)) 0)

/-- Definitional formula for `psorSingleStep`. -/
theorem psorSingleStep_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    psorSingleStep A b ω x i = Function.update x i
      (max ((1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)) 0) :=
  rfl

@[simp, grind =]
theorem psorSingleStep_apply_self (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    psorSingleStep A b ω x i i =
      max ((1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)) 0 := by
  simp [psorSingleStep_def]

@[simp, grind =]
theorem psorSingleStep_apply_ne (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) {i j : ι}
    (hji : j ≠ i) : psorSingleStep A b ω x i j = x j := by
  simp [psorSingleStep_def, hji]

end SingleStep

section Sweeps

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- Full forward sweep of the unprojected SOR method `\eqref{sor}` in increasing order. -/
noncomputable def sorStep (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (Finset.univ.sort (· ≤ ·)).foldl (sorSingleStep A b ω) x

/-- Definitional formula for `sorStep`. -/
theorem sorStep_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) :
    sorStep A b ω x = (Finset.univ.sort (· ≤ ·)).foldl (sorSingleStep A b ω) x := rfl

omit [LinearOrder ι] in
private lemma foldl_sorSingleStep_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (l : List ι) (x : ι → ℝ) :
    l.foldl (sorSingleStep A b 0) x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih => simp [List.foldl_cons, ih]

@[simp, grind =]
theorem sorStep_zero_omega (A : Matrix ι ι ℝ) (b : ι → ℝ) (x : ι → ℝ) :
    sorStep A b 0 x = x := by
  rw [sorStep_def]; exact foldl_sorSingleStep_zero A b _ x

/-- Full forward sweep of Projected SOR (PSOR) in increasing order. -/
noncomputable def psorStep (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (Finset.univ.sort (· ≤ ·)).foldl (psorSingleStep A b ω) x

/-- Definitional formula for `psorStep`. -/
theorem psorStep_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) :
    psorStep A b ω x = (Finset.univ.sort (· ≤ ·)).foldl (psorSingleStep A b ω) x := rfl

/-- Adaptive Projected SOR (APSOR, Algorithm 2 `\label{algo:asor1}`) trajectory with schedule
`ω`. -/
noncomputable def apsorIter (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => x₀
  | k + 1 => psorStep A b (ω k) (apsorIter A b ω x₀ k)

/-- Structural recursion characterization of `apsorIter`. -/
theorem apsorIter_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) :
    apsorIter A b ω x₀ = Nat.rec x₀ (fun k prev ↦ psorStep A b (ω k) prev) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [apsorIter, ih]

@[simp, grind =]
theorem apsorIter_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) :
    apsorIter A b ω x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem apsorIter_succ (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    apsorIter A b ω x₀ (k + 1) = psorStep A b (ω k) (apsorIter A b ω x₀ k) := rfl

/-- Constant-parameter Projected SOR trajectory generated by iterating `psorStep A b ω`
(Algorithm 1 `\label{algo:sor}`). -/
noncomputable def psorIter (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    ι → ℝ :=
  (psorStep A b ω)^[k] x₀

/-- Definitional formula for `psorIter`. -/
theorem psorIter_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    psorIter A b ω x₀ k = (psorStep A b ω)^[k] x₀ := rfl

@[simp, grind =]
theorem psorIter_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) :
    psorIter A b ω x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem psorIter_succ (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    psorIter A b ω x₀ (k + 1) = psorStep A b ω (psorIter A b ω x₀ k) :=
  Function.iterate_succ_apply' (psorStep A b ω) k x₀

/-- Constant-parameter PSOR coincides with `apsorIter` at the constant schedule `fun _ ↦ ω`. -/
theorem psorIter_eq_apsorIter (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    psorIter A b ω x₀ k = apsorIter A b (fun _ ↦ ω) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psorIter_succ, apsorIter_succ, ih]

end Sweeps

/-! ### Coordinatewise Recurrences, Matrix Splitting Bridge, Continuity, and Fixed Points -/

section StructuralProperties

private lemma foldl_apply_of_not_mem {ι : Type*} (step : (ι → ℝ) → ι → (ι → ℝ))
    (hupd : ∀ y i j, j ≠ i → step y i j = y j) {l : List ι} {j : ι} (hj : j ∉ l)
    (x : ι → ℝ) : (l.foldl step x) j = x j := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [List.foldl_cons, ih hj.2, hupd x a j hj.1]

private lemma foldl_split_apply {ι : Type*} [LinearOrder ι] (step : (ι → ℝ) → ι → (ι → ℝ))
    (hupd : ∀ y i j, j ≠ i → step y i j = y j) {l : List ι} (hl : l.Pairwise (· < ·))
    (hmem : ∀ j, j ∈ l) (x : ι → ℝ) (i : ι) :
    (l.foldl step x) i = step (fun j ↦ if j < i then (l.foldl step x) j else x j) i i := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hmem i)
  have h_pair := hl
  rw [List.pairwise_append] at h_pair
  obtain ⟨_, hl₂, hlt⟩ := h_pair
  have h_l₁_lt : ∀ j ∈ l₁, j < i := fun j hj ↦ hlt j hj i List.mem_cons_self
  have h_l₂_gt : ∀ j ∈ l₂, i < j := (List.pairwise_cons.mp hl₂).1
  have hi_l₁ : i ∉ l₁ := fun h ↦ lt_irrefl i (h_l₁_lt i h)
  have hi_l₂ : i ∉ l₂ := fun h ↦ lt_irrefl i (h_l₂_gt i h)
  set z := l₁.foldl step x
  have h_fold : (l₁ ++ i :: l₂).foldl step x = l₂.foldl step (step z i) := by
    rw [List.foldl_append, List.foldl_cons]
  have hz_eq : z = fun j ↦ if j < i then ((l₁ ++ i :: l₂).foldl step x) j else x j := by
    ext j
    rw [h_fold]
    rcases lt_trichotomy j i with hji | hji | hij
    · simp only [hji, ↓reduceIte]
      rw [foldl_apply_of_not_mem step hupd (fun h ↦ lt_asymm hji (h_l₂_gt j h)),
        hupd z i j hji.ne]
    · subst hji
      simp only [lt_irrefl, ↓reduceIte]
      exact foldl_apply_of_not_mem step hupd hi_l₁ x
    · simp only [not_lt_of_gt hij, ↓reduceIte]
      exact foldl_apply_of_not_mem step hupd (fun h ↦ lt_asymm hij (h_l₁_lt j h)) x
  conv_lhs => rw [h_fold, foldl_apply_of_not_mem step hupd hi_l₂ (step z i)]
  exact congrArg (fun u ↦ step u i i) hz_eq

private lemma sum_erase_ite_lt {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (y x : ι → ℝ) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, A i j * (if j < i then y j else x j)) =
      (∑ j ∈ Finset.univ.filter (· < i), A i j * y j) +
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
  have hunion : Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ne_iff_lt_or_gt]
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_filter]
    intro j _ hlt hgt
    exact lt_asymm hlt hgt
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [not_lt_of_gt (Finset.mem_filter.mp hj).2]

private lemma strictLowerNegPart_mulVec_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (A.strictLowerNegPart *ᵥ v) i = -∑ j ∈ Finset.univ.filter (· < i), A i j * v j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.strictLowerNegPart_apply]
  by_cases h : j < i <;> simp [h]

private lemma strictUpperNegPart_mulVec_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (A.strictUpperNegPart *ᵥ v) i = -∑ j ∈ Finset.univ.filter (i < ·), A i j * v j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.strictUpperNegPart_apply]
  by_cases h : i < j <;> simp [h]

private lemma diagPart_mulVec_apply_linearOrder {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (A.diagPart *ᵥ v) i = A i i * v i := by
  rw [Matrix.diagPart_def, Matrix.mulVec_diagonal, Matrix.diag_apply]

private lemma isUnit_det_sorM {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    IsUnit (A.sorM ω).det :=
  (A.sorM ω).isUnit_iff_isUnit_det.mp (Matrix.isMatrixSplitting_sor hdiag hω).isUnit

private lemma continuous_foldl_update {ι : Type*}
    {step : ℝ → (ι → ℝ) → ι → (ι → ℝ)}
    (hstep : ∀ i : ι, Continuous fun p : ℝ × (ι → ℝ) ↦ step p.1 p.2 i) (l : List ι) :
    Continuous fun p : ℝ × (ι → ℝ) ↦ l.foldl (step p.1) p.2 := by
  induction l with
  | nil => simpa using continuous_snd
  | cons a t ih =>
    have hpair : Continuous fun p : ℝ × (ι → ℝ) ↦ (p.1, step p.1 p.2 a) :=
      continuous_fst.prodMk (hstep a)
    simpa [List.foldl_cons, Function.comp_def] using ih.comp hpair

private lemma continuous_function_update {ι : Type*} [DecidableEq ι] (i : ι)
    {g : ℝ × (ι → ℝ) → ℝ} (hg : Continuous g) :
    Continuous fun p : ℝ × (ι → ℝ) ↦ Function.update p.2 i (g p) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simp only [Function.update, hj, ↓reduceDIte]
    exact (continuous_apply j).comp continuous_snd

private lemma continuous_sorSingleStep_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) :
    Continuous fun p : ℝ × (ι → ℝ) ↦
      (1 - p.1) * p.2 i + (p.1 / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * p.2 j) := by
  have hc1 : Continuous fun p : ℝ × (ι → ℝ) ↦ (1 - p.1) * p.2 i :=
    (continuous_const.sub continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hc2 : Continuous fun p : ℝ × (ι → ℝ) ↦ p.1 / A i i :=
    continuous_fst.div_const (A i i)
  have hc3 : Continuous fun p : ℝ × (ι → ℝ) ↦
      b i - ∑ j ∈ Finset.univ.erase i, A i j * p.2 j :=
    continuous_const.sub (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd))
  exact hc1.add (hc2.mul hc3)

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- Exact coordinatewise forward-sweep recurrence for unprojected SOR (`sorStep`). -/
theorem sorStep_apply (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    sorStep A b ω x i = (1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * sorStep A b ω x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
  rw [sorStep_def]
  have hsplit := foldl_split_apply (sorSingleStep A b ω)
    (fun y a j hji ↦ sorSingleStep_apply_ne A b ω y hji)
    (Finset.univ.sortedLT_sort.pairwise)
    (fun j ↦ (Finset.mem_sort _).mpr (Finset.mem_univ j)) x i
  rw [hsplit, sorSingleStep_apply_self]
  simp only [lt_irrefl, ↓reduceIte, sum_erase_ite_lt, sub_add_eq_sub_sub]

/-- Exact coordinatewise forward-sweep recurrence for Projected SOR (`psorStep`). -/
theorem psorStep_apply (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    psorStep A b ω x i = max ((1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * psorStep A b ω x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) 0 := by
  rw [psorStep_def]
  have hsplit := foldl_split_apply (psorSingleStep A b ω)
    (fun y a j hji ↦ psorSingleStep_apply_ne A b ω y hji)
    (Finset.univ.sortedLT_sort.pairwise)
    (fun j ↦ (Finset.mem_sort _).mpr (Finset.mem_univ j)) x i
  rw [hsplit, psorSingleStep_apply_self]
  simp only [lt_irrefl, ↓reduceIte, sum_erase_ite_lt, sub_add_eq_sub_sub]

/-- When all diagonal entries of `A` are nonzero and `ω ≠ 0`, a coordinatewise forward SOR sweep
equals one step of the matrix splitting `(A.sorM ω, A.sorN ω)`. -/
theorem sorStep_eq_splittingStep {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i ≠ 0) (b : ι → ℝ)
    {ω : ℝ} (hω : ω ≠ 0) (x : ι → ℝ) :
    sorStep A b ω x = Matrix.splittingStep (A.sorM ω) (A.sorN ω) b x := by
  have hdet : IsUnit (A.sorM ω).det := by convert isUnit_det_sorM hdiag hω
  have hmul : A.sorM ω *ᵥ sorStep A b ω x = A.sorN ω *ᵥ x + b := by
    ext i
    rw [Matrix.sorM_def, Matrix.sorN_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, diagPart_mulVec_apply_linearOrder,
      diagPart_mulVec_apply_linearOrder, strictLowerNegPart_mulVec_apply,
      strictUpperNegPart_mulVec_apply, sorStep_apply]
    have hii : A i i ≠ 0 := hdiag i
    field_simp [hω, hii]
    ring
  rw [Matrix.splittingStep_def, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (A.sorM ω) hdet, Matrix.one_mulVec]

/-- Every coordinate of a PSOR sweep output is nonnegative. -/
theorem psorStep_nonneg (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ psorStep A b ω x i := by
  rw [psorStep_apply]
  exact le_max_right _ _

/-- Every iterate of `apsorIter` is componentwise nonnegative whenever `0 < k` or `0 ≤ x₀`. -/
theorem apsorIter_nonneg (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ)
    {k : ℕ} (hk : 0 < k ∨ ∀ i, 0 ≤ x₀ i) (i : ι) :
    0 ≤ apsorIter A b ω x₀ k i := by
  cases k with
  | zero =>
    rcases hk with h0 | hx₀
    · exact absurd h0 (Nat.not_lt_zero 0)
    · exact hx₀ i
  | succ k =>
    rw [apsorIter_succ]
    exact psorStep_nonneg A b (ω k) (apsorIter A b ω x₀ k) i

/-- Every iterate of `psorIter` is componentwise nonnegative whenever `0 < k` or `0 ≤ x₀`. -/
theorem psorIter_nonneg (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ)
    {k : ℕ} (hk : 0 < k ∨ ∀ i, 0 ≤ x₀ i) (i : ι) :
    0 ≤ psorIter A b ω x₀ k i := by
  rw [psorIter_eq_apsorIter]
  exact apsorIter_nonneg A b (fun _ ↦ ω) x₀ hk i

/-- Joint continuity of `sorStep` in `(ω, x)`. -/
theorem continuous_sorStep (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Continuous fun p : ℝ × (ι → ℝ) ↦ sorStep A b p.1 p.2 := by
  simp_rw [sorStep_def]
  refine continuous_foldl_update (fun i ↦ ?_) _
  simp_rw [sorSingleStep_def]
  exact continuous_function_update i (continuous_sorSingleStep_val A b i)

/-- Joint continuity of `psorStep` in `(ω, x)`. -/
theorem continuous_psorStep (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Continuous fun p : ℝ × (ι → ℝ) ↦ psorStep A b p.1 p.2 := by
  simp_rw [psorStep_def]
  refine continuous_foldl_update (fun i ↦ ?_) _
  simp_rw [psorSingleStep_def]
  exact continuous_function_update i ((continuous_sorSingleStep_val A b i).max continuous_const)

omit [LinearOrder ι] in
private lemma sor_fixed_expr_eq {A : Matrix ι ι ℝ} {i : ι} (hii : A i i ≠ 0) (b : ι → ℝ)
    (ω : ℝ) (x : ι → ℝ) :
    (1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) =
      x i - (ω / A i i) * (A *ᵥ x + (-b)) i := by
  have hmulVec : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ A i j * x j) (Finset.mem_univ i)]
  rw [Pi.add_apply, Pi.neg_apply, hmulVec]
  field_simp [hii]
  ring

/-- Fixed points of `psorStep A b ω` coincide with solutions of `LCP(A, -b)` whenever
`∀ i, 0 < A i i` and `0 < ω`. -/
theorem psorStep_eq_self_iff_isLCPSolution {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ω : ℝ} (hω : 0 < ω) (x : ι → ℝ) :
    psorStep A b ω x = x ↔ Complementarity.IsLCPSolution A (-b) x := by
  have hη : ∀ i : ι, 0 < ω / A i i := fun i ↦ div_pos hω (hdiag i)
  rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff_max_eq hη]
  constructor
  · intro hfix i
    have hi := congrFun hfix i
    rw [psorStep_apply] at hi
    have hsum :
        (∑ j ∈ Finset.univ.filter (· < i), A i j * psorStep A b ω x j) +
          (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) =
          ∑ j ∈ Finset.univ.erase i, A i j * x j := by
      have hfst : (∑ j ∈ Finset.univ.filter (· < i), A i j * psorStep A b ω x j) =
          ∑ j ∈ Finset.univ.filter (· < i), A i j * x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hfix]
      rw [hfst]
      simpa using (sum_erase_ite_lt A x x i).symm
    rw [sub_sub, hsum, sor_fixed_expr_eq (hdiag i).ne'] at hi
    exact hi
  · intro hmax
    have hsingle : ∀ i : ι, psorSingleStep A b ω x i = x := fun i ↦ by
      rw [psorSingleStep_def, sor_fixed_expr_eq (hdiag i).ne', hmax i, Function.update_eq_self]
    rw [psorStep_def]
    have hfold : ∀ l : List ι, l.foldl (psorSingleStep A b ω) x = x := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a t ih => rw [List.foldl_cons, hsingle a, ih]
    exact hfold _

/-- For positive semidefinite `A` with strictly positive diagonal entries and `0 < ω`, fixed
points of `psorStep A b ω` coincide with global minimizers of `(P1)`. -/
theorem psorStep_eq_self_iff_isQPPrimalOpt {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ) {ω : ℝ} (hω : 0 < ω) (x : ι → ℝ) :
    psorStep A b ω x = x ↔ Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x := by
  rw [psorStep_eq_self_iff_isLCPSolution hdiag b hω x,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT hA (-b) (-1 : Matrix ι ι ℝ) 0 x]
  constructor
  · intro hlcp
    rw [Complementarity.isLCPSolution_iff] at hlcp
    rcases hlcp with ⟨hx, hAx, hcomp⟩
    refine ⟨A *ᵥ x + (-b), ?_⟩
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    refine ⟨fun i ↦ ?_, hAx, fun i ↦ ?_, ?_⟩
    · simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
      exact hx i
    · simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, sub_zero,
        mul_neg, neg_eq_zero]
      rw [mul_comm]
      exact hcomp i
    · rw [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec]
      abel
  · rintro ⟨lam, hkkt⟩
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff] at hkkt
    rcases hkkt with ⟨hfeas, hlam_nn, hcomp, hstat⟩
    have hlam_eq : lam = A *ᵥ x + (-b) := by
      ext j
      have hj := congrFun hstat j
      simp only [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Pi.neg_apply]
      linarith
    rw [Complementarity.isLCPSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hfeas i
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
        neg_nonpos] at hi
      exact hi
    · rw [← hlam_eq]
      exact hlam_nn i
    · rw [← hlam_eq, mul_comm]
      have hi := hcomp i
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, sub_zero,
        mul_neg, neg_eq_zero] at hi
      exact hi

end StructuralProperties

/-! ### Componentwise Dissipation and Lemmas 1–2 -/

section DissipationTheory

section SingleStepDissipation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nqpObj_update_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : ι → ℝ) (i : ι)
    (v : ℝ) :
    nqpObj A b (Function.update x i v) - nqpObj A b x =
      (A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i) * (v - x i) +
        (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 := by
  let u : ι → ℝ := Function.update x i v
  have hu_sub : ∀ j : ι, (u - x) j = if j = i then v - x i else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [u]
    · simp [u, hj]
  have h1 : (-b + A *ᵥ x) ⬝ᵥ (u - x) =
      (A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i) * (v - x i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [hu_sub i, ↓reduceIte, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)]
      ring
    · intro j _ hji; simp [hu_sub j, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (u - x) ⬝ᵥ (A *ᵥ (u - x)) = A i i * (v - x i) ^ 2 := by
    have hAu : (A *ᵥ (u - x)) i = A i i * (v - x i) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [hu_sub i]
      · intro j _ hji; simp [hu_sub j, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [hu_sub i, hAu]; ring
    · intro j _ hji; simp [hu_sub j, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [nqpObj_def, nqpObj_def, Optimization.qpObj_sub_eq hA (-b) x u, h1, h2]
  ring

private lemma nqpObj_update_sub_eq_sor {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : ι → ℝ) {i : ι}
    (hii : A i i ≠ 0) {ω : ℝ} (hω0 : ω ≠ 0) (v : ℝ) :
    let v_sor : ℝ := sorSingleStep A b ω x i i
    nqpObj A b (Function.update x i v) - nqpObj A b x =
      -(A i i / ω) * (v_sor - x i) * (v - x i) + (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 := by
  dsimp only
  rw [nqpObj_update_sub_eq hA b x i v, sorSingleStep_apply_self]
  have hlin : A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i =
      -(A i i / ω) * ((1 - ω) * x i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) - x i) := by
    field_simp [hii, hω0]; ring
  rw [hlin]

/-- Componentwise exact SOR energy change `\eqref{psor:cw_dissipation}` for a single coordinate
update. -/
theorem nqpObj_sorSingleStep_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) {ω : ℝ}
    (hω0 : ω ≠ 0) (hω2 : ω ≠ 2) (x : ι → ℝ) {i : ι} (hii : A i i ≠ 0) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (sorSingleStep A b ω x i) - nqpObj A b x =
      -(A i i / h) * (sorSingleStep A b ω x i i - x i) ^ 2 := by
  dsimp only
  have h2ω : 2 - ω ≠ 0 := sub_ne_zero.mpr hω2.symm
  rw [sorSingleStep_def, nqpObj_update_sub_eq_sor hA b x hii hω0,
    ← sorSingleStep_def, sorSingleStep_apply_self]
  field_simp [hω0, h2ω, hii]
  ring

/-- Componentwise PSOR dissipation `\eqref{psor:cw_dissipation1}` for a single coordinate update
when `0 < A i i`, `0 < ω < 2`, and `0 ≤ x i`. -/
theorem nqpObj_psorSingleStep_sub_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) {ω : ℝ}
    (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ} {i : ι} (hii : 0 < A i i) (hxi : 0 ≤ x i) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (psorSingleStep A b ω x i) - nqpObj A b x ≤
      -(A i i / h) * (psorSingleStep A b ω x i i - x i) ^ 2 := by
  dsimp only
  have h2ω : 2 - ω ≠ 0 := (sub_pos.mpr hω2).ne'
  rw [psorSingleStep_def, nqpObj_update_sub_eq_sor hA b x hii.ne' hω0.ne',
    Function.update_self, ← psorSingleStep_apply_self]
  set v_sor : ℝ := sorSingleStep A b ω x i i
  set v : ℝ := psorSingleStep A b ω x i i
  have hv_def : v = max v_sor 0 := by
    simp only [v, v_sor, psorSingleStep_apply_self, sorSingleStep_apply_self]
  have hrhs_eq : -(A i i / (2 * ω / (2 - ω))) * (v - x i) ^ 2 =
      A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 := by
    field_simp [hω0.ne', h2ω]; ring
  rw [hrhs_eq, ← sub_nonpos]
  have hdiff : -(A i i / ω) * (v_sor - x i) * (v - x i) + (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 -
      A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 = (A i i / ω) * (v - x i) * (v - v_sor) := by
    field_simp [hω0.ne']; ring
  rw [hdiff]
  by_cases hv : 0 ≤ v_sor
  · rw [hv_def.trans (max_eq_left hv), sub_self, mul_zero]
  · push Not at hv
    rw [hv_def.trans (max_eq_right hv.le), zero_sub, zero_sub]
    have hcoeff : 0 ≤ A i i / ω := div_nonneg hii.le hω0.le
    have hprod : (A i i / ω) * (-x i) * (-v_sor) = -(A i i / ω * x i * (-v_sor)) := by ring
    rw [hprod, neg_nonpos]
    exact mul_nonneg (mul_nonneg hcoeff hxi) (neg_nonneg.mpr hv.le)

end SingleStepDissipation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

omit [LinearOrder ι] in
private lemma sorStep_foldl_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, A i i ≠ 0)
    (b : ι → ℝ) {ω : ℝ} (hω0 : ω ≠ 0) (hω2 : ω ≠ 2) (l : List ι) (hl : l.Nodup)
    (x : ι → ℝ) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (l.foldl (sorSingleStep A b ω) x) - nqpObj A b x =
      -(1 / h) * ∑ i ∈ l.toFinset, A i i * (l.foldl (sorSingleStep A b ω) x i - x i) ^ 2 := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, ht⟩ := hl
    dsimp only
    let y := sorSingleStep A b ω x a
    let z := t.foldl (sorSingleStep A b ω) y
    have hfold : (a :: t).foldl (sorSingleStep A b ω) x = z := rfl
    have hza : z a = y a :=
      foldl_apply_of_not_mem (sorSingleStep A b ω)
        (fun u k j hjk ↦ sorSingleStep_apply_ne A b ω u hjk) ha y
    have hyi : ∀ i ∈ t.toFinset, y i = x i := fun i hi ↦
      sorSingleStep_apply_ne A b ω x (fun hia ↦ ha (hia ▸ List.mem_toFinset.mp hi))
    have hstep1 := nqpObj_sorSingleStep_sub_eq hA b hω0 hω2 x (hdiag a)
    dsimp only at hstep1
    have hstep2 := ih ht y
    dsimp only at hstep2
    have hsum_congr : ∑ i ∈ t.toFinset, A i i * (z i - y i) ^ 2 =
        ∑ i ∈ t.toFinset, A i i * (z i - x i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyi i hi]
    have ha_fin : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
    rw [hfold, List.toFinset_cons, Finset.sum_insert ha_fin]
    have hsplit : nqpObj A b z - nqpObj A b x =
        (nqpObj A b z - nqpObj A b y) + (nqpObj A b y - nqpObj A b x) := by ring
    rw [hsplit, hstep2, hstep1, hsum_congr, hza]
    ring

/-- Full-sweep exact quadratic energy identity `\eqref{psor:cw_dissipation}` for `sorStep`. -/
theorem nqpObj_sorStep_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, A i i ≠ 0)
    (b : ι → ℝ) {ω : ℝ} (hω0 : ω ≠ 0) (hω2 : ω ≠ 2) (x : ι → ℝ) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (sorStep A b ω x) - nqpObj A b x =
      -(1 / h) * ∑ i : ι, A i i * (sorStep A b ω x i - x i) ^ 2 := by
  have hfold := sorStep_foldl_sub_eq hA hdiag b hω0 hω2 (Finset.univ.sort (· ≤ ·))
    (Finset.univ.sort_nodup (· ≤ ·)) x
  simpa [sorStep_def, Finset.sort_toFinset] using hfold

omit [LinearOrder ι] in
private lemma psorStep_foldl_sub_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (l : List ι) (hl : l.Nodup)
    {x : ι → ℝ} (hx : ∀ i ∈ l, 0 ≤ x i) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (l.foldl (psorSingleStep A b ω) x) - nqpObj A b x ≤
      -(1 / h) * ∑ i ∈ l.toFinset, A i i * (l.foldl (psorSingleStep A b ω) x i - x i) ^ 2 := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, ht⟩ := hl
    dsimp only
    let y := psorSingleStep A b ω x a
    let z := t.foldl (psorSingleStep A b ω) y
    have hfold : (a :: t).foldl (psorSingleStep A b ω) x = z := rfl
    have hza : z a = y a :=
      foldl_apply_of_not_mem (psorSingleStep A b ω)
        (fun u k j hjk ↦ psorSingleStep_apply_ne A b ω u hjk) ha y
    have hyi : ∀ i ∈ t, y i = x i := fun i hi ↦
      psorSingleStep_apply_ne A b ω x (fun hia ↦ ha (hia ▸ hi))
    have hy_nonneg : ∀ i ∈ t, 0 ≤ y i := fun i hi ↦ by
      rw [hyi i hi]; exact hx i (List.mem_cons_of_mem a hi)
    have hstep1 := nqpObj_psorSingleStep_sub_le hA b hω0 hω2 (hdiag a) (hx a List.mem_cons_self)
    dsimp only at hstep1
    have hstep2 := ih ht hy_nonneg
    dsimp only at hstep2
    have hsum_congr : ∑ i ∈ t.toFinset, A i i * (z i - y i) ^ 2 =
        ∑ i ∈ t.toFinset, A i i * (z i - x i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyi i (List.mem_toFinset.mp hi)]
    have ha_fin : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
    rw [hfold, List.toFinset_cons, Finset.sum_insert ha_fin]
    have hsplit : nqpObj A b z - nqpObj A b x =
        (nqpObj A b z - nqpObj A b y) + (nqpObj A b y - nqpObj A b x) := by ring
    rw [hsplit]
    calc (nqpObj A b z - nqpObj A b y) + (nqpObj A b y - nqpObj A b x)
        ≤ -(1 / (2 * ω / (2 - ω))) * ∑ i ∈ t.toFinset, A i i * (z i - y i) ^ 2 +
            -(A a a / (2 * ω / (2 - ω))) * (y a - x a) ^ 2 := add_le_add hstep2 hstep1
      _ = -(1 / (2 * ω / (2 - ω))) *
            (A a a * (z a - x a) ^ 2 + ∑ i ∈ t.toFinset, A i i * (z i - x i) ^ 2) := by
          rw [hsum_congr, hza]; ring

/-- Full-sweep PSOR dissipation `\eqref{psor:cw_dissipation1}` summing coordinatewise bounds. -/
theorem nqpObj_psorStep_sub_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (psorStep A b ω x) - nqpObj A b x ≤
      -(1 / h) * ∑ i : ι, A i i * (psorStep A b ω x i - x i) ^ 2 := by
  have hfold := psorStep_foldl_sub_le hA hdiag b hω0 hω2 (Finset.univ.sort (· ≤ ·))
    (Finset.univ.sort_nodup (· ≤ ·)) (fun i _ ↦ hx i)
  simpa [psorStep_def, Finset.sort_toFinset] using hfold

/-- **Lemma 1**: when `A` is symmetric with positive diagonal entries,
`0 < ω < 2`, and `0 ≤ x`, each PSOR sweep decreases `nqpObj A b` by at least
`γ * ∑ i, (psorStep A b ω x i - x i)^2` with `γ = (1 / h) * min_i A i i`. -/
theorem lemma1_psor_dissipation [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    let h : ℝ := 2 * ω / (2 - ω)
    let γ : ℝ := (1 / h) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
    nqpObj A b (psorStep A b ω x) - nqpObj A b x ≤
      -γ * ∑ i : ι, (psorStep A b ω x i - x i) ^ 2 := by
  dsimp only
  have hh_pos : 0 < 2 * ω / (2 - ω) := div_pos (by linarith) (by linarith)
  have hinv_nn : 0 ≤ 1 / (2 * ω / (2 - ω)) := (one_div_pos.mpr hh_pos).le
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
  have hsum_le : m * ∑ i : ι, (psorStep A b ω x i - x i) ^ 2 ≤
      ∑ i : ι, A i i * (psorStep A b ω x i - x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j ↦ A j j) (Finset.mem_univ i)) (sq_nonneg _)
  have hbase := nqpObj_psorStep_sub_le hA hdiag b hω0 hω2 hx
  dsimp only at hbase
  calc nqpObj A b (psorStep A b ω x) - nqpObj A b x
      ≤ -(1 / (2 * ω / (2 - ω))) * ∑ i : ι, A i i * (psorStep A b ω x i - x i) ^ 2 := hbase
    _ ≤ -(1 / (2 * ω / (2 - ω))) * (m * ∑ i : ι, (psorStep A b ω x i - x i) ^ 2) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hsum_le hinv_nn
    _ = -((1 / (2 * ω / (2 - ω))) * m) * ∑ i : ι, (psorStep A b ω x i - x i) ^ 2 := by ring

/-- Monotonicity of `nqpObj A b` under a single PSOR sweep when `0 < ω < 2`,
`∀ i, 0 < A i i`, and `0 ≤ x`. -/
theorem nqpObj_psorStep_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    nqpObj A b (psorStep A b ω x) ≤ nqpObj A b x := by
  have hsub := nqpObj_psorStep_sub_le hA hdiag b hω0 hω2 hx
  dsimp only at hsub
  have hh_pos : 0 < 2 * ω / (2 - ω) := div_pos (by linarith) (by linarith)
  have hrhs_le : -(1 / (2 * ω / (2 - ω))) *
      ∑ i : ι, A i i * (psorStep A b ω x i - x i) ^ 2 ≤ 0 := by
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg (one_div_pos.mpr hh_pos).le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdiag i).le (sq_nonneg _))
  linarith

/-- **Lemma 2**: uniform dissipation bound for APSOR (`apsorIter`) whenever
`∀ k, 0 < ω k ∧ ω k < 2` and `h k = 2 * ω k / (2 - ω k) ≤ M_h`, proved directly from
`lemma1_psor_dissipation`. -/
theorem lemma2_apsor_dissipation [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k ∧ ω k < 2)
    {M_h : ℝ} (hM : ∀ k, 2 * ω k / (2 - ω k) ≤ M_h) (x₀ : ι → ℝ) (k : ℕ)
    (hk : 0 < k ∨ ∀ i, 0 ≤ x₀ i) :
    let γ_tilde : ℝ := (1 / M_h) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
    nqpObj A b (apsorIter A b ω x₀ (k + 1)) - nqpObj A b (apsorIter A b ω x₀ k) ≤
      -γ_tilde * ∑ i : ι, (apsorIter A b ω x₀ (k + 1) i - apsorIter A b ω x₀ k i) ^ 2 := by
  dsimp only
  have hk_nn : ∀ i, 0 ≤ apsorIter A b ω x₀ k i := apsorIter_nonneg A b ω x₀ hk
  have hωk := hω k
  have hh_pos : 0 < 2 * ω k / (2 - ω k) := div_pos (by linarith [hωk.1]) (by linarith [hωk.2])
  have hinv_le : 1 / M_h ≤ 1 / (2 * ω k / (2 - ω k)) := one_div_le_one_div_of_le hh_pos (hM k)
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
  have hsum_nn : 0 ≤ ∑ i : ι, (apsorIter A b ω x₀ (k + 1) i - apsorIter A b ω x₀ k i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbase := lemma1_psor_dissipation hA hdiag b hωk.1 hωk.2 hk_nn
  dsimp only at hbase
  rw [apsorIter_succ]
  calc nqpObj A b (psorStep A b (ω k) (apsorIter A b ω x₀ k)) -
          nqpObj A b (apsorIter A b ω x₀ k)
      ≤ -((1 / (2 * ω k / (2 - ω k))) * m) *
          ∑ i : ι, (psorStep A b (ω k) (apsorIter A b ω x₀ k) i - apsorIter A b ω x₀ k i) ^ 2 :=
        hbase
    _ ≤ -((1 / M_h) * m) *
          ∑ i : ι, (psorStep A b (ω k) (apsorIter A b ω x₀ k) i - apsorIter A b ω x₀ k i) ^ 2 := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hm_pos.le) hsum_nn

/-- Monotonicity of `k ↦ nqpObj A b (apsorIter A b ω x₀ k)` when `∀ k, 0 < ω k ∧ ω k < 2`
and `0 ≤ x₀`. -/
theorem nqpObj_apsorIter_antitone {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k ∧ ω k < 2) {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Antitone (fun k ↦ nqpObj A b (apsorIter A b ω x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [apsorIter_succ]
  exact nqpObj_psorStep_le hA hdiag b (hω k).1 (hω k).2 (apsorIter_nonneg A b ω x₀ (Or.inr hx₀))

end DissipationTheory

/-! ### Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def coupledSPDFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1

private lemma coupledSPDFin2_posDef : coupledSPDFin2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledSPDFin2, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (coupledSPDFin2 *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [coupledSPDFin2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

private lemma filter_lt_zero_fin2 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
private lemma filter_gt_zero_fin2 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
private lemma filter_lt_one_fin2 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
private lemma filter_gt_one_fin2 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide

/-- Non-vacuity witness on `Fin 2`: for `A = !![2, -1; -1, 2]` and `b = ![-2, 2]`,
`xStar = ![0, 1]` is the unique KKT optimal solution and a fixed point of `psorStep A b ω` for
every `ω > 0`, while starting from `x₀ = ![1, 0]` at `ω = 3 / 2` gives strict dissipation. -/
theorem exists_psor_strict_dissipation_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ xStar lam : Fin 2 → ℝ),
      A = Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1) ∧
      A.PosDef ∧
      Optimization.IsQPKKT A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar lam ∧
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar ∧
      (∀ ω : ℝ, 0 < ω → psorStep A b ω xStar = xStar) ∧
      psorStep A b (3 / 2) x₀ ≠ x₀ ∧
      nqpObj A b (psorStep A b (3 / 2) x₀) < nqpObj A b x₀ := by
  let A := coupledSPDFin2
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hA : A.PosDef := coupledSPDFin2_posDef
  have hdiag : ∀ i : Fin 2, 0 < A i i := fun i ↦ by fin_cases i <;> norm_num [A, coupledSPDFin2]
  have hkkt : Optimization.IsQPKKT A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar lam := by
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [xStar, mulVec, dotProduct]
    · fin_cases i <;> simp [lam]
    · fin_cases i <;> simp [xStar, lam, mulVec, dotProduct]
    · ext i
      fin_cases i
      · simp [A, coupledSPDFin2, b, xStar, lam, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · simp [A, coupledSPDFin2, b, xStar, lam, mulVec, dotProduct, Fin.sum_univ_two]
  have hopt : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar :=
    Optimization.isQPPrimalOpt_of_isQPKKT hA.posSemidef hkkt
  have hfix : ∀ ω : ℝ, 0 < ω → psorStep A b ω xStar = xStar := fun ω hω ↦
    (psorStep_eq_self_iff_isQPPrimalOpt hA.posSemidef hdiag b hω xStar).mpr hopt
  have hstep0 : psorStep A b (3 / 2) x₀ 0 = 0 := by
    rw [psorStep_apply, filter_lt_zero_fin2, filter_gt_zero_fin2]
    simp [A, coupledSPDFin2, b, x₀]
  have hstep1 : psorStep A b (3 / 2) x₀ 1 = 3 / 2 := by
    rw [psorStep_apply, filter_lt_one_fin2, filter_gt_one_fin2]
    simp only [Finset.sum_singleton, Finset.sum_empty]
    rw [hstep0]
    simp [A, coupledSPDFin2, b, x₀]
    norm_num
  have hne : psorStep A b (3 / 2) x₀ ≠ x₀ := fun h ↦ by
    have h0 := congrFun h 0
    rw [hstep0] at h0
    simp [x₀] at h0
  have hobj_init : nqpObj A b x₀ = 3 := by
    rw [nqpObj_def, Optimization.qpObj_def]
    simp [A, coupledSPDFin2, b, x₀, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  have hobj_step : nqpObj A b (psorStep A b (3 / 2) x₀) = -3 / 4 := by
    rw [nqpObj_def, Optimization.qpObj_def]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue]
    rw [hstep0, hstep1]
    simp [A, coupledSPDFin2, b]
    norm_num
  refine ⟨A, b, x₀, xStar, lam, rfl, hA, hkkt, hopt, hfix, hne, ?_⟩
  linarith

/-- Boundary sharpness witness on `Fin 2` at `ω = 2`: for `A = 1`, `b = fun _ ↦ 1`, `x₀ = 0`,
`psorStep 1 b 2` oscillates `0, 2, 0, 2` and keeps `nqpObj 1 b` constant (`0`), showing that both
strict energy decrease and positive-`γ` dissipation fail at the upper boundary `ω = 2`. -/
theorem exists_psor_boundary_oscillation_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let x₀ : Fin 2 → ℝ := 0
    psorIter A b 2 x₀ 0 = 0 ∧
      psorIter A b 2 x₀ 1 = (fun _ ↦ 2) ∧
      psorIter A b 2 x₀ 2 = 0 ∧
      psorIter A b 2 x₀ 3 = (fun _ ↦ 2) ∧
      (∀ k : ℕ, psorIter A b 2 x₀ (2 * k) = 0 ∧
        psorIter A b 2 x₀ (2 * k + 1) = (fun _ ↦ 2)) ∧
      psorStep A b 2 x₀ ≠ x₀ ∧
      nqpObj A b (psorStep A b 2 x₀) = nqpObj A b x₀ ∧
      ¬ nqpObj A b (psorStep A b 2 x₀) < nqpObj A b x₀ ∧
      ∀ γ : ℝ, 0 < γ → ¬ (nqpObj A b (psorStep A b 2 x₀) - nqpObj A b x₀ ≤
        -γ * ∑ i : Fin 2, (psorStep A b 2 x₀ i - x₀ i) ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let x₀ : Fin 2 → ℝ := 0
  have hstep_eval : ∀ x : Fin 2 → ℝ, psorStep A b 2 x = fun i ↦ max (2 - x i) 0 := fun x ↦ by
    ext i
    rw [psorStep_apply]
    have h1 : (∑ j ∈ Finset.univ.filter (· < i), A i j * psorStep A b 2 x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [A, (Finset.mem_filter.mp hj).2.ne']
    have h2 : (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [A, (Finset.mem_filter.mp hj).2.ne]
    rw [h1, h2]
    have hdiag : A i i = 1 := by simp [A]
    rw [hdiag]
    simp only [b]
    ring_nf
  have hosc : ∀ k : ℕ, psorIter A b 2 x₀ (2 * k) = 0 ∧
      psorIter A b 2 x₀ (2 * k + 1) = (fun _ ↦ 2) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [mul_zero, zero_add, psorIter_succ, psorIter_zero, hstep_eval]
      ext i; norm_num [x₀]
    | succ k ih =>
      have heven : psorIter A b 2 x₀ (2 * (k + 1)) = 0 := by
        rw [Nat.mul_succ, psorIter_succ, ih.2, hstep_eval]
        ext i; norm_num
      refine ⟨heven, ?_⟩
      rw [psorIter_succ, heven, hstep_eval]
      ext i; norm_num
  have h0 : psorIter A b 2 x₀ 0 = 0 := (hosc 0).1
  have h1 : psorIter A b 2 x₀ 1 = fun _ ↦ 2 := (hosc 0).2
  have h2 : psorIter A b 2 x₀ 2 = 0 := (hosc 1).1
  have h3 : psorIter A b 2 x₀ 3 = fun _ ↦ 2 := (hosc 1).2
  have hstep_x₀ : psorStep A b 2 x₀ = fun _ ↦ 2 := by simpa [psorIter_succ, h0] using h1
  have hne : psorStep A b 2 x₀ ≠ x₀ := fun h ↦ by
    have h0' := congrFun h 0
    rw [hstep_x₀] at h0'
    norm_num [x₀] at h0'
  have hobj0 : nqpObj A b x₀ = 0 := by rw [nqpObj_def, Optimization.qpObj_zero]
  have hobj1 : nqpObj A b (psorStep A b 2 x₀) = 0 := by
    rw [hstep_x₀, nqpObj_def, Optimization.qpObj_def]
    simp [A, b, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  have hsum_sq : ∑ i : Fin 2, (psorStep A b 2 x₀ i - x₀ i) ^ 2 = 8 := by
    rw [hstep_x₀]; simp [x₀]; norm_num
  refine ⟨h0, h1, h2, h3, hosc, hne, hobj1.trans hobj0.symm, ?_, ?_⟩
  · rw [hobj1, hobj0]; exact lt_irrefl 0
  · intro γ hγ hle
    rw [hobj1, hobj0, sub_self, hsum_sq] at hle
    linarith

end Witnesses

end Papers.arxiv_2112_05311
