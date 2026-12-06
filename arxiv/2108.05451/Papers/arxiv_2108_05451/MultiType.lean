module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05451.Defs
public import PaperLib.Analysis.ODE.LocalStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.Star.Real

/-!
# Multi-Type Partition Hypergraph Contagion Model: Local and Global Stability

Formalization of the multi-type partition hypergraph SIS mean field model (Section 8 /
`\label{sec:multi}`, Theorems 8.1, 8.2, and 8.3 of `arXiv:2108.05451`), where the hyperedges are
partitioned into finite families `F s` (`s ∈ S`), each governed by its own infection function `f s`:

- **Weighted co-membership matrix (`multiWeightedMatrix`)**: `∑ s ∈ S, w s • W^{(s)}`, symmetry,
  Hermitian property, entrywise nonnegativity, positive semidefiniteness for nonnegative weights,
  and reduction to `c • coMembershipMatrix H` for equal weights on a partition of `activeEdges H`.
- **Linearization at `0` (`multiMfJacobianAtZero`, `hasFDerivAt_multiMfField_zero`)**: exact
  Fréchet derivative `β • (∑ s ∈ S, f s 1 • W^{(s)}) - δ • 1` of `multiMfField S F f β δ` at `0`
  whenever `∀ s ∈ S, f s 0 = 0`, together with its exact maximum eigenvalue
  `β * λ_max(∑ s ∈ S, f s 1 • W^{(s)}) - δ` and Hurwitz stability criterion.
- **Multi-type local asymptotic stability (`thm_multi_local_stability`)**: Poincaré--Lyapunov
  local exponential stability of `0` under `β * λ_max(∑ s ∈ S, f s 1 • W^{(s)}) < δ`.
- **Multi-type global asymptotic stability for concave infection functions
  (`thm_multi_global_stability_concave_boxCube`)**: global forward well-posedness on `[0, ∞)` in
  `ODE.boxCube V 0 1`, quadratic Lyapunov exponential decay, and `Tendsto p atTop (𝓝 0)`.
- **Multi-type global asymptotic stability for collective contagion
  (`thm_multi_global_stability_collective_boxCube`)**: global forward well-posedness and
  exponential decay on `ODE.boxCube V 0 1` for `f s := collectiveRate (c₁ s) (c₂ s)` under
  `β * λ_max(∑ s ∈ S, (c₂ s / c₁ s) • W^{(s)}) < δ`.

All proofs use standard Lean axioms only, and all declarations live strictly in
`namespace Papers.arxiv_2108_05451`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators Hypergraph Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2108_05451

section WeightedPartitionMatrix

variable {V : Type*}

/-- Weighted multi-type co-membership matrix `∑ s ∈ S, w s • W^{(s)}` associated with hyperedge
families `F s` (`s ∈ S`) and scalar weights `w s`. -/
def multiWeightedMatrix [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (w : ι → ℝ) : Matrix V V ℝ :=
  ∑ s ∈ S, w s • familyCoMembershipMatrix (F s)

theorem multiWeightedMatrix_def [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (w : ι → ℝ) :
    multiWeightedMatrix S F w = ∑ s ∈ S, w s • familyCoMembershipMatrix (F s) := by rfl

@[simp]
theorem multiWeightedMatrix_apply [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (w : ι → ℝ) (i j : V) :
    multiWeightedMatrix S F w i j =
      ∑ s ∈ S, w s * ∑ h ∈ F s, incidenceEntry i h * incidenceEntry j h := by
  rw [multiWeightedMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, familyCoMembershipMatrix_apply]

theorem multiWeightedMatrix_isSymm [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (w : ι → ℝ) :
    (multiWeightedMatrix S F w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, multiWeightedMatrix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ mul_comm _ _

theorem multiWeightedMatrix_isHermitian [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (w : ι → ℝ) :
    (multiWeightedMatrix S F w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (multiWeightedMatrix_isSymm S F w)

theorem multiWeightedMatrix_nonneg [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) {w : ι → ℝ} (hw : ∀ s ∈ S, 0 ≤ w s) (i j : V) :
    0 ≤ multiWeightedMatrix S F w i j := by
  rw [multiWeightedMatrix_apply]
  refine Finset.sum_nonneg fun s hs ↦ mul_nonneg (hw s hs) ?_
  exact familyCoMembershipMatrix_nonneg (F s) i j

theorem multiWeightedMatrix_posSemidef [Finite V] [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) {w : ι → ℝ} (hw : ∀ s ∈ S, 0 ≤ w s) :
    (multiWeightedMatrix S F w).PosSemidef := by
  classical
  have := Fintype.ofFinite V
  rw [multiWeightedMatrix_def]
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | insert s S' hs ih =>
    rw [Finset.sum_insert hs]
    have hws : 0 ≤ w s := hw s (Finset.mem_insert_self s S')
    have h1 : (w s • familyCoMembershipMatrix (F s)).PosSemidef :=
      (familyCoMembershipMatrix_posSemidef (F s)).smul hws
    have h2 : (∑ t ∈ S', w t • familyCoMembershipMatrix (F t)).PosSemidef :=
      ih fun t ht ↦ hw t (Finset.mem_insert_of_mem ht)
    exact h1.add h2

/-- When `S` partitions `activeEdges H` and all types carry the same weight `c`,
`multiWeightedMatrix S F (fun _ ↦ c)` reduces to `c • coMembershipMatrix H`. -/
theorem multiWeightedMatrix_eq_smul_coMembershipMatrix [Fintype V] [DecidableEq V] {ι : Type*}
    {S : Finset ι} {F : ι → Finset (Finset V)} {H : Hypergraph V}
    (hDisj : Pairwise fun s t ↦ s ∈ S → t ∈ S → Disjoint (F s) (F t))
    (hCover : S.biUnion F = activeEdges H) (c : ℝ) :
    multiWeightedMatrix S F (fun _ ↦ c) = c • coMembershipMatrix H := by
  rw [multiWeightedMatrix_def, ← Finset.smul_sum, sum_familyCoMembershipMatrix_eq hDisj hCover]

/-- When `S` partitions `activeEdges H` and all types share the same infection function `f₀`,
`multiMfField S F (fun _ ↦ f₀) β δ` reduces to the single-type `mfField H β δ f₀`. -/
theorem multiMfField_eq_mfField [Fintype V] [DecidableEq V] {ι : Type*}
    {S : Finset ι} {F : ι → Finset (Finset V)} {H : Hypergraph V}
    (hDisj : Pairwise fun s t ↦ s ∈ S → t ∈ S → Disjoint (F s) (F t))
    (hCover : S.biUnion F = activeEdges H) (f₀ : ℕ → ℝ) (β δ : ℝ) :
    multiMfField S F (fun _ ↦ f₀) β δ = mfField H β δ f₀ := by
  ext p i
  rw [multiMfField_apply, mfField_apply, ← hCover,
    Finset.sum_biUnion fun s hs t ht hst ↦ hDisj hst hs ht]

end WeightedPartitionMatrix

section JacobianAtZero

variable {V : Type*}

/-- Jacobian matrix of `multiMfField S F f β δ` at the disease-free equilibrium `0`:
`∇g(0) = β • (∑ s ∈ S, f s 1 • W^{(s)}) - δ • 1`. -/
def multiMfJacobianAtZero [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) : Matrix V V ℝ :=
  β • multiWeightedMatrix S F (fun s ↦ f s 1) - δ • (1 : Matrix V V ℝ)

theorem multiMfJacobianAtZero_def [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) :
    multiMfJacobianAtZero S F f β δ =
      β • multiWeightedMatrix S F (fun s ↦ f s 1) - δ • (1 : Matrix V V ℝ) := by rfl

@[simp]
theorem multiMfJacobianAtZero_apply [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) (i j : V) :
    multiMfJacobianAtZero S F f β δ i j =
      β * (∑ s ∈ S, f s 1 * ∑ h ∈ F s, incidenceEntry i h * incidenceEntry j h) -
        if i = j then δ else 0 := by
  rw [multiMfJacobianAtZero_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, multiWeightedMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

theorem multiMfJacobianAtZero_isSymm [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) :
    (multiMfJacobianAtZero S F f β δ).IsSymm := by
  rw [multiMfJacobianAtZero_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one,
    (multiWeightedMatrix_isSymm S F (fun s ↦ f s 1)).eq]

theorem multiMfJacobianAtZero_isHermitian [DecidableEq V] {ι : Type*} (S : Finset ι)
    (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) (β δ : ℝ) :
    (multiMfJacobianAtZero S F f β δ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (multiMfJacobianAtZero_isSymm S F f β δ)

private lemma differentiableAt_finset_prod_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : Type*} (s : Finset α) {g : α → E → ℝ} {p : E}
    (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) p) :
    DifferentiableAt ℝ (fun q ↦ ∏ j ∈ s, g j q) p := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const (1 : ℝ)
  | insert j s hjs ih =>
    have h1 : DifferentiableAt ℝ (g j) p := hg j (Finset.mem_insert_self j s)
    have h2 : DifferentiableAt ℝ (fun q ↦ ∏ k ∈ s, g k q) p :=
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    simp only [Finset.prod_insert hjs]
    exact h1.fun_mul h2

private lemma hasFDerivAt_finset_prod_coord_zero_of_two_le [Finite V]
    {J : Finset V} (hJ : 2 ≤ J.card) :
    HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ ∏ j ∈ J, p.ofLp j)
      (0 : EuclideanSpace ℝ V →L[ℝ] ℝ) 0 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  have hcard : 0 < (J.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  have heq : (fun p : EuclideanSpace ℝ V ↦ ∏ j ∈ J, p.ofLp j) =
      fun p ↦ p.ofLp a * ∏ j ∈ J.erase a, p.ofLp j :=
    funext fun p ↦ (Finset.mul_prod_erase J (fun j ↦ p.ofLp j) ha).symm
  rw [heq]
  have hproj : ∀ j : V, HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ p.ofLp j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j) 0 := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j).hasFDerivAt
  have h2_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ V ↦ ∏ j ∈ J.erase a, p.ofLp j) 0 :=
    differentiableAt_finset_prod_zero (J.erase a) fun j _ ↦ (hproj j).differentiableAt
  have hmul := (hproj a).fun_mul h2_diff.hasFDerivAt
  have hval1 : (0 : EuclideanSpace ℝ V).ofLp a = 0 := rfl
  have hval2 : ∏ j ∈ J.erase a, (0 : EuclideanSpace ℝ V).ofLp j = 0 :=
    Finset.prod_eq_zero hb rfl
  simpa only [hval1, hval2, zero_smul, add_zero] using hmul

private lemma hasFDerivAt_psi_zero_of_two_le [Finite V] [DecidableEq V]
    (h : Finset V) {l : ℕ} (hl : 2 ≤ l) :
    HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ psi h l p.ofLp)
      (0 : EuclideanSpace ℝ V →L[ℝ] ℝ) 0 := by
  have := Fintype.ofFinite V
  have heq : (fun p : EuclideanSpace ℝ V ↦ psi h l p.ofLp) =
      fun p ↦ ∑ J ∈ h.powersetCard l, (∏ j ∈ J, p.ofLp j) * ∏ j ∈ h \ J, (1 - p.ofLp j) :=
    funext fun p ↦ psi_def h l p.ofLp
  rw [heq]
  have hterm : ∀ J ∈ h.powersetCard l,
      HasFDerivAt (fun p : EuclideanSpace ℝ V ↦
        (∏ j ∈ J, p.ofLp j) * ∏ j ∈ h \ J, (1 - p.ofLp j))
        (0 : EuclideanSpace ℝ V →L[ℝ] ℝ) 0 := fun J hJ ↦ by
    have hcard : 2 ≤ J.card := by rw [(Finset.mem_powersetCard.mp hJ).2]; exact hl
    have h1 := hasFDerivAt_finset_prod_coord_zero_of_two_le hcard
    have h2_diff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ V ↦ ∏ j ∈ h \ J, (1 - p.ofLp j)) 0 :=
      differentiableAt_finset_prod_zero (h \ J) fun j _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j).differentiableAt.const_sub (1 : ℝ)
    have hmul := h1.fun_mul h2_diff.hasFDerivAt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have hval1 : ∏ j ∈ J, (0 : EuclideanSpace ℝ V).ofLp j = 0 :=
      Finset.prod_eq_zero ha rfl
    simpa only [hval1, zero_smul, smul_zero, add_zero] using hmul
  simpa only [Finset.sum_const_zero] using HasFDerivAt.fun_sum hterm

private lemma hasFDerivAt_psi_one_zero [Finite V] [DecidableEq V] (h : Finset V) :
    HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ psi h 1 p.ofLp)
      (∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j) 0 := by
  have := Fintype.ofFinite V
  have heq : (fun p : EuclideanSpace ℝ V ↦ psi h 1 p.ofLp) =
      fun p ↦ ∑ j ∈ h, p.ofLp j * ∏ k ∈ h.erase j, (1 - p.ofLp k) := by
    funext p
    rw [psi_def, Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
  rw [heq]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ p.ofLp j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j).hasFDerivAt
  have h2_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ V ↦ ∏ k ∈ h.erase j, (1 - p.ofLp k)) 0 :=
    differentiableAt_finset_prod_zero (h.erase j) fun k _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) k).differentiableAt.const_sub (1 : ℝ)
  have hmul := h1.fun_mul h2_diff.hasFDerivAt
  have hval1 : (0 : EuclideanSpace ℝ V).ofLp j = 0 := rfl
  have hval2 : ∏ k ∈ h.erase j, (1 - (0 : EuclideanSpace ℝ V).ofLp k) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      have hk : (0 : EuclideanSpace ℝ V).ofLp k = 0 := rfl
      rw [hk, sub_zero]
  simpa only [hval1, hval2, zero_smul, one_smul, zero_add] using hmul

private lemma hasFDerivAt_sum_f_psi_zero [Finite V] [DecidableEq V] (h : Finset V)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    HasFDerivAt (fun p : EuclideanSpace ℝ V ↦
        ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp)
      (f 1 • ∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j) 0 := by
  have := Fintype.ofFinite V
  rcases h.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, zero_add, Finset.range_one, Finset.sum_singleton, hf0, zero_mul,
      Finset.sum_empty, smul_zero]
    exact hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ V)
  · have h1mem : (1 : ℕ) ∈ Finset.range (h.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_pos.mpr hne))
    have hterm : ∀ l ∈ Finset.range (h.card + 1),
        HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ f l * psi h l p.ofLp)
          (if l = 1 then f 1 • ∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j else 0) 0 := by
      intro l _
      match l with
      | 0 =>
        simp only [hf0, zero_mul, zero_ne_one, ↓reduceIte]
        exact hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ V)
      | 1 =>
        simp only [↓reduceIte]
        exact (hasFDerivAt_psi_one_zero h).const_mul (f 1)
      | n + 2 =>
        have hne1 : n + 2 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr fun h1 ↦ (hne1 h1).elim]
        simpa only [smul_zero] using
          (hasFDerivAt_psi_zero_of_two_le h (by omega : 2 ≤ n + 2)).const_mul (f (n + 2))
    have hsum := HasFDerivAt.fun_sum hterm
    simpa only [Finset.sum_ite_eq', h1mem, ↓reduceIte] using hsum

private lemma sum_incidenceEntry_mul_eq_sum_mem [Fintype V] [DecidableEq V]
    (h : Finset V) (x : V → ℝ) :
    ∑ j : V, incidenceEntry j h * x j = ∑ j ∈ h, x j := by
  have hsub : h = Finset.univ.filter (fun j ↦ j ∈ h) := by ext j; simp
  conv_rhs => rw [hsub]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ h <;> simp [hj]

/-- **Fréchet derivative of `multiMfField` at `0`**: whenever `∀ s ∈ S, f s 0 = 0`,
`multiMfField S F f β δ` has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (multiMfJacobianAtZero S F f β δ)` at `0`. -/
theorem hasFDerivAt_multiMfField_zero [Fintype V] [DecidableEq V] {ι : Type*}
    (S : Finset ι) (F : ι → Finset (Finset V)) {f : ι → ℕ → ℝ}
    (hf0 : ∀ s ∈ S, f s 0 = 0) (β δ : ℝ) :
    HasFDerivAt (multiMfField S F f β δ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (multiMfJacobianAtZero S F f β δ)) 0 := by
  let L : V → (EuclideanSpace ℝ V →L[ℝ] ℝ) := fun i ↦
    β • (∑ s ∈ S, ∑ h ∈ F s,
      incidenceEntry i h • (f s 1 • ∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j)) -
    δ • EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i
  have hcoord : ∀ i : V,
      HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ multiMfField S F f β δ p i) (L i) 0 := by
    intro i
    let Φ : EuclideanSpace ℝ V → ℝ := fun p ↦
      ∑ s ∈ S, ∑ h ∈ F s,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp
    have hΦ_deriv : HasFDerivAt Φ
        (∑ s ∈ S, ∑ h ∈ F s,
          incidenceEntry i h • (f s 1 • ∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j)) 0 :=
      HasFDerivAt.fun_sum fun s hs ↦ HasFDerivAt.fun_sum fun h _ ↦
        (hasFDerivAt_sum_f_psi_zero h (hf0 s hs)).const_mul (incidenceEntry i h)
    have hΦ0 : Φ 0 = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun h _ ↦ ?_
      have hi : ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l (0 : EuclideanSpace ℝ V).ofLp =
          0 := Finset.sum_eq_zero fun l _ ↦ by
        have hzero : (0 : EuclideanSpace ℝ V).ofLp = fun _ ↦ 0 := rfl
        rw [hzero]
        by_cases hl : l = 0
        · subst hl; simp [hf0 s hs]
        · simp [psi_zero_vec, hl]
      rw [hi, mul_zero]
    have hpi : HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ p.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i).hasFDerivAt
    have h1sub : HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ 1 - p.ofLp i)
        (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i)) 0 := by
      simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ V)).fun_sub hpi
    have hprod := (hΦ_deriv.const_mul β).fun_mul h1sub
    have h0i : (0 : EuclideanSpace ℝ V).ofLp i = 0 := rfl
    have hprod' : HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ β * Φ p * (1 - p.ofLp i))
        (β • ∑ s ∈ S, ∑ h ∈ F s,
          incidenceEntry i h • (f s 1 • ∑ j ∈ h, EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j)) 0 := by
      simpa only [hΦ0, h0i, mul_zero, zero_smul, sub_zero, one_smul, zero_add] using hprod
    have hlin : HasFDerivAt (fun p : EuclideanSpace ℝ V ↦ δ * p.ofLp i)
        (δ • EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i).hasFDerivAt.const_mul δ
    have hsub := hprod'.fun_sub hlin
    have hfeq : (fun p : EuclideanSpace ℝ V ↦ multiMfField S F f β δ p i) =
        fun p ↦ β * Φ p * (1 - p.ofLp i) - δ * p.ofLp i :=
      funext fun p ↦ multiMfField_apply S F f β δ p i
    rw [hfeq]
    exact hsub
  have hsum_vec : multiMfField S F f β δ =
      fun p ↦ ∑ i : V, (multiMfField S F f β δ p i) • EuclideanSpace.single i (1 : ℝ) := by
    funext p; ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hfull : HasFDerivAt (multiMfField S F f β δ)
      (∑ i : V, (L i).smulRight (EuclideanSpace.single i (1 : ℝ))) 0 := by
    rw [hsum_vec]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hclm_eq : (∑ i : V, (L i).smulRight (EuclideanSpace.single i (1 : ℝ))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (multiMfJacobianAtZero S F f β δ) := by
    ext v i
    have hlhs : ((∑ c : V, (L c).smulRight (EuclideanSpace.single c (1 : ℝ))) v).ofLp i =
        L i v := by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hlhs]
    change L i v = (multiMfJacobianAtZero S F f β δ *ᵥ v.ofLp) i
    simp only [L, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct]
    have hsum_j : ∑ j : V, multiMfJacobianAtZero S F f β δ i j * v.ofLp j =
        β * (∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h * (f s 1 * ∑ j ∈ h, v.ofLp j)) -
          δ * v.ofLp i := by
      have hterm : ∀ j : V, multiMfJacobianAtZero S F f β δ i j * v.ofLp j =
          β * (∑ s ∈ S, f s 1 * ∑ h ∈ F s,
            incidenceEntry i h * (incidenceEntry j h * v.ofLp j)) -
            (if i = j then δ * v.ofLp j else 0) := fun j ↦ by
        rw [multiMfJacobianAtZero_apply, sub_mul, mul_assoc]
        congr 1
        · congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun h _ ↦ by ring
        · split_ifs <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 2
      calc ∑ j : V, ∑ s ∈ S, f s 1 *
            ∑ h ∈ F s, incidenceEntry i h * (incidenceEntry j h * v.ofLp j)
          = ∑ s ∈ S, ∑ j : V, f s 1 *
              ∑ h ∈ F s, incidenceEntry i h * (incidenceEntry j h * v.ofLp j) :=
            Finset.sum_comm
        _ = ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h * (f s 1 * ∑ j ∈ h, v.ofLp j) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [← Finset.mul_sum, sum_incidenceEntry_mul_eq_sum_mem h v.ofLp]
            ring
    rw [hsum_j]
    rfl
  rwa [hclm_eq] at hfull

end JacobianAtZero

section LocalStability

variable {V : Type*}

/-- Exact maximum eigenvalue of `multiMfJacobianAtZero S F f β δ` when `0 ≤ β`:
`λ_max(β • (∑ s ∈ S, f s 1 • W^{(s)}) - δ • 1) = β * λ_max(∑ s ∈ S, f s 1 • W^{(s)}) - δ`. -/
theorem maxEigenvalue_multiMfJacobianAtZero [Fintype V] [Nonempty V] [DecidableEq V] {ι : Type*}
    (S : Finset ι) (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) {β δ : ℝ} (hβ : 0 ≤ β) :
    (multiMfJacobianAtZero_isHermitian S F f β δ).maxEigenvalue =
      β * (multiWeightedMatrix_isHermitian S F (fun s ↦ f s 1)).maxEigenvalue - δ := by
  let M := multiWeightedMatrix S F (fun s ↦ f s 1)
  let hM := multiWeightedMatrix_isHermitian S F (fun s ↦ f s 1)
  let J := multiMfJacobianAtZero S F f β δ
  let hJ := multiMfJacobianAtZero_isHermitian S F f β δ
  have hquad_eq : ∀ x : V → ℝ, x ⬝ᵥ (J *ᵥ x) = β * (x ⬝ᵥ (M *ᵥ x)) - δ * (x ⬝ᵥ x) := fun x ↦ by
    simp only [J, M, multiMfJacobianAtZero_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  apply le_antisymm
  · obtain ⟨u, hu⟩ := hJ.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : V → ℝ := (hJ.eigenvectorBasis u).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hsq : ‖hJ.eigenvectorBasis u‖ ^ 2 = 1 := by
        rw [hJ.eigenvectorBasis.norm_eq_one u, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, ← sq] using hsq
    have hv_eig : J *ᵥ v = hJ.eigenvalues u • v := by
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hJ.mulVec_eigenvectorBasis u
    have hmaxJ : hJ.maxEigenvalue = v ⬝ᵥ (J *ᵥ v) := by
      rw [← hu, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hrayM := hM.dotProduct_le_maxEigenvalue_mul v
    rw [hv_norm, mul_one] at hrayM
    rw [hmaxJ, hquad_eq v, hv_norm, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hrayM hβ
    linarith
  · obtain ⟨u, hu⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : V → ℝ := (hM.eigenvectorBasis u).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hsq : ‖hM.eigenvectorBasis u‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.norm_eq_one u, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, ← sq] using hsq
    have hv_eig : M *ᵥ v = hM.eigenvalues u • v := by
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hM.mulVec_eigenvectorBasis u
    have hmaxM : hM.maxEigenvalue = v ⬝ᵥ (M *ᵥ v) := by
      rw [← hu, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hrayJ : v ⬝ᵥ (J *ᵥ v) ≤ hJ.maxEigenvalue := by
      simpa only [hv_norm, mul_one] using hJ.dotProduct_le_maxEigenvalue_mul v
    have hqv : v ⬝ᵥ (J *ᵥ v) = β * (v ⬝ᵥ (M *ᵥ v)) - δ := by
      simpa only [hv_norm, mul_one] using hquad_eq v
    rw [hmaxM]
    linarith

private lemma isHurwitzStable_of_isHermitian_maxEigenvalue_neg [Fintype V] [Nonempty V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (hneg : hA.maxEigenvalue < 0) :
    A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let u : V → ℝ := fun i ↦ (v i).re
  let w : V → ℝ := fun i ↦ (v i).im
  have hAu : A *ᵥ u = z.re • u - z.im • w := by
    ext i
    simpa [u, w, Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hAw : A *ᵥ w = z.im • u + z.re • w := by
    ext i
    simpa [u, w, Matrix.mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  have huw_pos : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    by_contra hle
    push Not at hle
    have h0 : u ⬝ᵥ u + w ⬝ᵥ w = 0 := le_antisymm hle (add_nonneg hu_nn hw_nn)
    have hu0 : u ⬝ᵥ u = 0 := le_antisymm (by linarith) hu_nn
    have hw0 : w ⬝ᵥ w = 0 := le_antisymm (by linarith) hw_nn
    have hu_i : ∀ i, u i = 0 := fun i ↦ mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp hu0 i
        (Finset.mem_univ i)
    have hw_i : ∀ i, w i = 0 := fun i ↦ mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp hw0 i
        (Finset.mem_univ i)
    exact hv (funext fun i ↦ Complex.ext (hu_i i) (hw_i i))
  have hsum_eq : u ⬝ᵥ (A *ᵥ u) + w ⬝ᵥ (A *ᵥ w) = z.re * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [hAu, hAw, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm w u]
    ring
  have hsum_le : z.re * (u ⬝ᵥ u + w ⬝ᵥ w) ≤ hA.maxEigenvalue * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [← hsum_eq]
    have h1 := hA.dotProduct_le_maxEigenvalue_mul u
    have h2 := hA.dotProduct_le_maxEigenvalue_mul w
    linarith
  exact (le_of_mul_le_mul_right hsum_le huw_pos).trans_lt hneg

/-- The multi-type Jacobian `multiMfJacobianAtZero S F f β δ` is Hurwitz stable whenever `0 ≤ β`
and `β * λ_max(∑ s ∈ S, f s 1 • W^{(s)}) < δ`. -/
theorem multiMfJacobianAtZero_isHurwitzStable [Fintype V] [Nonempty V] [DecidableEq V]
    {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V)) (f : ι → ℕ → ℝ) {β δ : ℝ}
    (hβ : 0 ≤ β)
    (hspec : β * (multiWeightedMatrix_isHermitian S F (fun s ↦ f s 1)).maxEigenvalue < δ) :
    (multiMfJacobianAtZero S F f β δ).IsHurwitzStable := by
  refine isHurwitzStable_of_isHermitian_maxEigenvalue_neg
    (multiMfJacobianAtZero_isHermitian S F f β δ) ?_
  rw [maxEigenvalue_multiMfJacobianAtZero S F f hβ]
  linarith

/-- **Multi-type local asymptotic stability (`arXiv:2108.05451`, Section 8 /
`thm:genralized local asymptotic stability`)**: if `0 ≤ β`, `∀ s ∈ S, f s 0 = 0`, and
`β * λ_max(∑ s ∈ S, f s 1 • W^{(s)}) < δ`, then `0` is locally exponentially (hence Lyapunov and
asymptotically) stable for `dp/dt = multiMfField S F f β δ p`. -/
theorem thm_multi_local_stability [Fintype V] [Nonempty V] [DecidableEq V] {ι : Type*}
    (S : Finset ι) (F : ι → Finset (Finset V)) {f : ι → ℕ → ℝ}
    (hf0 : ∀ s ∈ S, f s 0 = 0) {β δ : ℝ} (hβ : 0 ≤ β)
    (hspec : β * (multiWeightedMatrix_isHermitian S F (fun s ↦ f s 1)).maxEigenvalue < δ)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ_rad ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ p : ℝ → EuclideanSpace ℝ V, ContinuousOn p (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt p (multiMfField S F f β δ (p t)) (Set.Ici 0) t) →
        ‖p 0‖ < δ_rad →
        (∀ t ≥ (0 : ℝ), ‖p t‖ < r ∧ ‖p t‖ ≤ K * Real.exp (-α * t) * ‖p 0‖) ∧
          Tendsto p atTop (𝓝 0) := by
  have hHurwitz :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (multiMfJacobianAtZero S F f β δ)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (multiMfJacobianAtZero S F f β δ)).mpr
      (multiMfJacobianAtZero_isHurwitzStable S F f hβ hspec)
  obtain ⟨δ_rad, hδ_rad, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
      (multiMfField_zero S F f β δ hf0)
      (hasFDerivAt_multiMfField_zero S F hf0 β δ) hHurwitz
  refine ⟨δ_rad, hδ_rad, K, hK, α, hα, fun p hp_cont hp_deriv hp0 ↦ ?_⟩
  have hdec' : ∀ t ≥ (0 : ℝ), ‖p t‖ < r ∧ ‖p t‖ ≤ K * Real.exp (-α * t) * ‖p 0‖ := fun t ht ↦ by
    simpa only [sub_zero] using hdec p hp_cont hp_deriv (by simpa only [sub_zero] using hp0) t ht
  refine ⟨hdec', ?_⟩
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
  have htend_rhs : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖p 0‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hexp0).mul_const ‖p 0‖
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hdec' t ht).2))

end LocalStability

section GlobalStability

variable {V : Type*}

private lemma euclideanSpace_norm_sq_eq_dotProduct [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq]

/-- Coordinatewise linear upper bound for `multiMfField S F f β δ` on `ODE.boxCube V 0 1` under
per-type Bernoulli expectation bounds
`∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp ≤ w s * ∑ j ∈ h, p.ofLp j`. -/
theorem multiMfField_coord_le_of_linear_psi_bound [Fintype V] [DecidableEq V] {ι : Type*}
    (S : Finset ι) (F : ι → Finset (Finset V)) {β δ : ℝ} (hβ : 0 ≤ β)
    {f : ι → ℕ → ℝ} {w : ι → ℝ} (hf_nn : ∀ s ∈ S, ∀ m, 0 ≤ f s m)
    (hf_bd : ∀ s ∈ S, ∀ h ∈ F s, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp ≤ w s * ∑ j ∈ h, p.ofLp j)
    {p : EuclideanSpace ℝ V} (hp : p ∈ ODE.boxCube V 0 1) (i : V) :
    multiMfField S F f β δ p i ≤
      β * (multiWeightedMatrix S F w *ᵥ p.ofLp) i - δ * p.ofLp i := by
  rw [multiMfField_apply]
  have hsum_nn : 0 ≤ ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
      ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp :=
    Finset.sum_nonneg fun s hs ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (incidenceEntry_nonneg i h)
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf_nn s hs l) (psi_nonneg l fun j _ ↦ hp j))
  have hmul_one :
      β * (∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp) * (1 - p.ofLp i) ≤
      β * ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp :=
    mul_le_of_le_one_right (mul_nonneg hβ hsum_nn) (sub_le_self _ (hp i).1)
  have hsum_bd :
      β * (∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp) ≤
      β * (multiWeightedMatrix S F w *ᵥ p.ofLp) i := by
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h *
            ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp
        ≤ ∑ s ∈ S, ∑ h ∈ F s, incidenceEntry i h * (w s * ∑ j ∈ h, p.ofLp j) :=
          Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun h hh ↦
            mul_le_mul_of_nonneg_left (hf_bd s hs h hh p hp) (incidenceEntry_nonneg i h)
      _ = ∑ s ∈ S, ∑ j : V,
            (w s * ∑ h ∈ F s, incidenceEntry i h * incidenceEntry j h) * p.ofLp j := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hinner (h : Finset V) :
              incidenceEntry i h * (w s * ∑ j ∈ h, p.ofLp j) =
                ∑ j : V, w s * (incidenceEntry i h * incidenceEntry j h) * p.ofLp j := by
            rw [← sum_incidenceEntry_mul_eq_sum_mem h p.ofLp, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          calc ∑ h ∈ F s, incidenceEntry i h * (w s * ∑ j ∈ h, p.ofLp j)
              = ∑ h ∈ F s, ∑ j : V, w s * (incidenceEntry i h * incidenceEntry j h) * p.ofLp j :=
                Finset.sum_congr rfl fun h _ ↦ hinner h
            _ = ∑ j : V, ∑ h ∈ F s, w s * (incidenceEntry i h * incidenceEntry j h) * p.ofLp j :=
                Finset.sum_comm
            _ = ∑ j : V, (w s * ∑ h ∈ F s, incidenceEntry i h * incidenceEntry j h) * p.ofLp j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
      _ = (multiWeightedMatrix S F w *ᵥ p.ofLp) i := by
          rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [multiWeightedMatrix_apply, Finset.sum_mul]
  linarith

/-- Shared global well-posedness and quadratic Lyapunov exponential decay on `ODE.boxCube V 0 1`
for `multiMfField S F f β δ` under per-type linear Bernoulli expectation bounds. -/
theorem multiMfField_global_exp_decay_of_linear_psi_bound [Fintype V] [Nonempty V] [DecidableEq V]
    {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V)) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    {f : ι → ℕ → ℝ} {w : ι → ℝ} (hf_nn : ∀ s ∈ S, ∀ m, 0 ≤ f s m)
    (hf_bd : ∀ s ∈ S, ∀ h ∈ F s, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), f s l * psi h l p.ofLp ≤ w s * ∑ j ∈ h, p.ofLp j)
    (hspec : β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (multiMfField S F f β δ (p t)) (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q (multiMfField S F f β δ (q t)) (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p (multiMfField S F f β δ (p t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_multiMfField S F f β δ
  refine ⟨fun p₀ hp₀ ↦ ODE.existsUnique_boxCube_globalForward zero_le_one hL
    (fun y hy i hi ↦ (multiMfField_inward_boxCube S F hf_nn hβ hδ.le y hy).1 i hi)
    (fun y hy i hi ↦ (multiMfField_inward_boxCube S F hf_nn hβ hδ.le y hy).2 i hi) hp₀, ?_⟩
  intro p hp_cont hp_box hp_deriv
  let lam : ℝ := 2 * (δ - β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue)
  have hinner_le : ∀ s ≥ (0 : ℝ),
      2 * ⟪p s, multiMfField S F f β δ (p s)⟫_ℝ ≤ -lam * (‖p s‖ ^ 2) := fun s hs ↦ by
    have hps := hp_box s hs
    have hcoord_le : ∀ i : V,
        multiMfField S F f β δ (p s) i ≤
          β * (multiWeightedMatrix S F w *ᵥ (p s).ofLp) i - δ * (p s).ofLp i :=
      fun i ↦ multiMfField_coord_le_of_linear_psi_bound S F hβ hf_nn hf_bd hps i
    have hquad : ⟪p s, multiMfField S F f β δ (p s)⟫_ℝ ≤
        (β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * ‖p s‖ ^ 2 := by
      have h1 : ⟪p s, multiMfField S F f β δ (p s)⟫_ℝ =
          ∑ i : V, (p s).ofLp i * multiMfField S F f β δ (p s) i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have h2 : ∑ i : V, (p s).ofLp i * multiMfField S F f β δ (p s) i ≤
          ∑ i : V, (p s).ofLp i *
            (β * (multiWeightedMatrix S F w *ᵥ (p s).ofLp) i - δ * (p s).ofLp i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) (hps i).1
      have h3 :
          ∑ i : V, (p s).ofLp i *
            (β * (multiWeightedMatrix S F w *ᵥ (p s).ofLp) i - δ * (p s).ofLp i) =
          β * ((p s).ofLp ⬝ᵥ (multiWeightedMatrix S F w *ᵥ (p s).ofLp)) -
            δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hray :=
        (multiWeightedMatrix_isHermitian S F w).dotProduct_le_maxEigenvalue_mul (p s).ofLp
      rw [h1, euclideanSpace_norm_sq_eq_dotProduct]
      calc ∑ i : V, (p s).ofLp i * multiMfField S F f β δ (p s) i
          ≤ β * ((p s).ofLp ⬝ᵥ (multiWeightedMatrix S F w *ᵥ (p s).ofLp)) -
              δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := h2.trans_eq h3
        _ ≤ β * ((multiWeightedMatrix_isHermitian S F w).maxEigenvalue *
              ((p s).ofLp ⬝ᵥ (p s).ofLp)) - δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := by
            gcongr
        _ = (β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) *
              ((p s).ofLp ⬝ᵥ (p s).ofLp) := by ring
    dsimp only [lam]
    linarith
  have hsq_exp : ∀ t ≥ (0 : ℝ), ‖p t‖ ^ 2 ≤ ‖p 0‖ ^ 2 * Real.exp (-lam * t) := fun t ht ↦ by
    have hder := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ ‖p s‖ ^ 2) (V' := fun s ↦ 2 * ⟪p s, multiMfField S F f β δ (p s)⟫_ℝ)
      (a := 0) (lam := lam) (hp_cont.norm.pow 2)
      (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq ((hp_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)))
      hinner_le ht
    simpa only [sub_zero] using hder
  have hbd : ∀ t ≥ (0 : ℝ), ‖p t‖ ≤ ‖p 0‖ *
      Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t) := by
    intro t ht
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq := hsq_exp t ht
    have hexp_eq : Real.exp (-lam * t) =
        (Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [lam]
      push_cast
      ring
    rw [hexp_eq] at hsq
    calc ‖p t‖ ^ 2 ≤ ‖p 0‖ ^ 2 *
          Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t) ^ 2 := hsq
      _ = (‖p 0‖ *
          Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t)) ^ 2 := by
          ring
  refine ⟨hbd, ?_⟩
  have hrate : β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ < 0 := by linarith
  have hexp0 : Tendsto (fun t : ℝ ↦
      Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hrate tendsto_id)
  have htend_rhs : Tendsto (fun t : ℝ ↦ ‖p 0‖ *
      Real.exp ((β * (multiWeightedMatrix_isHermitian S F w).maxEigenvalue - δ) * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono hbd))

/-- **Multi-type global asymptotic stability for concave infection functions
(`arXiv:2108.05451`, Section 8 / `thm: generalized global stability concave`)**: if `0 ≤ β`,
`0 < δ`, each `f_r s` (`s ∈ S`) is concave on `[0, ∞)` with `f_r s 0 = 0` and
`∀ m : ℕ, 0 ≤ f_r s m`, and `β * λ_max(∑ s ∈ S, f_r s 1 • W^{(s)}) < δ`, then
`dp/dt = multiMfField S F (fun s l ↦ f_r s l) β δ p` admits unique global forward solutions in
`ODE.boxCube V 0 1`, and every solution in `ODE.boxCube V 0 1` decays exponentially to `0`. -/
theorem thm_multi_global_stability_concave_boxCube [Fintype V] [Nonempty V] [DecidableEq V]
    {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V)) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    {f_r : ι → ℝ → ℝ}
    (hf_conc : ∀ s ∈ S, ConcaveOn ℝ (Set.Ici 0) (f_r s))
    (hf0 : ∀ s ∈ S, f_r s 0 = 0) (hf_nn : ∀ s ∈ S, ∀ m : ℕ, 0 ≤ f_r s m)
    (hspec : β * (multiWeightedMatrix_isHermitian S F (fun s ↦ f_r s 1)).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (multiMfField S F (fun s l ↦ f_r s l) β δ (p t))
          (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q (multiMfField S F (fun s l ↦ f_r s l) β δ (q t))
            (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p (multiMfField S F (fun s l ↦ f_r s l) β δ (p t))
        (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β * (multiWeightedMatrix_isHermitian S F (fun s ↦ f_r s 1)).maxEigenvalue - δ) *
          t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  have hf_bd : ∀ s ∈ S, ∀ h ∈ F s, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), f_r s l * psi h l p.ofLp ≤
        f_r s 1 * ∑ j ∈ h, p.ofLp j := fun s hs h _ p hp ↦ by
    calc ∑ l ∈ Finset.range (h.card + 1), f_r s l * psi h l p.ofLp
        ≤ ∑ l ∈ Finset.range (h.card + 1), (f_r s 1 * (l : ℝ)) * psi h l p.ofLp :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
            (concaveOn_apply_nat_le_one_mul (hf_conc s hs) (hf0 s hs) l)
            (psi_nonneg l fun j _ ↦ hp j)
      _ = f_r s 1 * ∑ l ∈ Finset.range (h.card + 1), (l : ℝ) * psi h l p.ofLp := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = f_r s 1 * ∑ j ∈ h, p.ofLp j := by rw [sum_mul_psi_eq_sum]
  exact multiMfField_global_exp_decay_of_linear_psi_bound S F hβ hδ hf_nn hf_bd hspec

/-- **Multi-type global asymptotic stability for collective contagion
(`arXiv:2108.05451`, Section 8 / `thm:generalized global stability collective`)**: if `0 ≤ β`,
`0 < δ`, `∀ s ∈ S, 1 ≤ c₁ s`, `∀ s ∈ S, 0 ≤ c₂ s`, and
`β * λ_max(∑ s ∈ S, (c₂ s / c₁ s) • W^{(s)}) < δ`, then
`dp/dt = multiMfField S F (fun s ↦ collectiveRate (c₁ s) (c₂ s)) β δ p` admits unique global
forward solutions in `ODE.boxCube V 0 1`, and every solution in `ODE.boxCube V 0 1` decays
exponentially to `0`. -/
theorem thm_multi_global_stability_collective_boxCube [Fintype V] [Nonempty V] [DecidableEq V]
    {ι : Type*} (S : Finset ι) (F : ι → Finset (Finset V)) {c₁ : ι → ℕ} {c₂ : ι → ℝ}
    (hc₁ : ∀ s ∈ S, 1 ≤ c₁ s) (hc₂ : ∀ s ∈ S, 0 ≤ c₂ s) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hspec : β *
      (multiWeightedMatrix_isHermitian S F (fun s ↦ c₂ s / (c₁ s : ℝ))).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p
          (multiMfField S F (fun s ↦ collectiveRate (c₁ s) (c₂ s)) β δ (p t)) (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q
            (multiMfField S F (fun s ↦ collectiveRate (c₁ s) (c₂ s)) β δ (q t)) (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p
        (multiMfField S F (fun s ↦ collectiveRate (c₁ s) (c₂ s)) β δ (p t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β *
          (multiWeightedMatrix_isHermitian S F (fun s ↦ c₂ s / (c₁ s : ℝ))).maxEigenvalue - δ) *
          t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  have hf_nn : ∀ s ∈ S, ∀ m : ℕ, 0 ≤ collectiveRate (c₁ s) (c₂ s) m := fun s hs m ↦ by
    rw [collectiveRate_def]
    split_ifs
    · exact hc₂ s hs
    · exact le_rfl
  have hf_bd : ∀ s ∈ S, ∀ h ∈ F s, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), collectiveRate (c₁ s) (c₂ s) l * psi h l p.ofLp ≤
        (c₂ s / (c₁ s : ℝ)) * ∑ j ∈ h, p.ofLp j := fun s hs h _ p hp ↦ by
    have hfilt :
        ∑ l ∈ Finset.range (h.card + 1), collectiveRate (c₁ s) (c₂ s) l * psi h l p.ofLp =
          c₂ s * ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ s ≤ ·), psi h l p.ofLp := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [collectiveRate_def]
      split_ifs <;> simp
    rw [hfilt]
    have hmarkov := sum_psi_filter_ge_le (hc₁ s hs) (h := h) fun j _ ↦ hp j
    calc c₂ s * ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ s ≤ ·), psi h l p.ofLp
        ≤ c₂ s * ((1 / (c₁ s : ℝ)) * ∑ j ∈ h, p.ofLp j) :=
          mul_le_mul_of_nonneg_left hmarkov (hc₂ s hs)
      _ = (c₂ s / (c₁ s : ℝ)) * ∑ j ∈ h, p.ofLp j := by ring
  exact multiMfField_global_exp_decay_of_linear_psi_bound S F hβ hδ hf_nn hf_bd hspec

end GlobalStability

end Papers.arxiv_2108_05451

end
