module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction matrices and the spectrum of Kneser graphs (Section 6)

Formalization of Section 6 of arXiv:2109.03025:
* Definition 6.1 (`reductionMatrix`): the `0`/`1` inclusion matrix `⌈a, b, c⌉`.
* Theorem 6.5 (Godsil–Royle, Theorem 9.4.3): all eigenvalues of the adjacency matrix of the
  Kneser graph `K(n, k)` (for `1 ≤ k`, `2 * k ≤ n`) are nonzero (specifically
  `(-1)^j * choose (n - k - j) (k - j)` for `0 ≤ j ≤ k`).
* Corollary 6.6 (`cor_Kneser`): the adjacency matrix of `K(n, k)` has maximal rank.
* Lemma 6.3 (`lem_main_matrix`): the reduction matrix `⌈2k+1, k+1, k⌉` has maximal rank and
  injective action on integer vector families.
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators Matrix

/-! ### Reduction matrices (Definition 6.1) -/

instance instFintypeSubsetCard {D : Type*} (A : Finset D) (c : ℕ) :
    Fintype {s : Finset D // s ⊆ A ∧ s.card = c} :=
  Fintype.ofEquiv ↥(A.powersetCard c)
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mp s.2⟩
      invFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr s.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- The reduction matrix `⌈|A|, b, c⌉` over a semiring `R`: rows indexed by `c`-subsets of `A`,
columns indexed by `b`-subsets of `A`, with entry `1` if `C ⊆ B` and `0` otherwise
(Definition 6.1). -/
@[expose] def reductionMatrix {D : Type*} [DecidableEq D] (R : Type*) [Semiring R]
    (A : Finset D) (b c : ℕ) :
    Matrix {s : Finset D // s ⊆ A ∧ s.card = c} {t : Finset D // t ⊆ A ∧ t.card = b} R :=
  Matrix.of fun C B => if C.1 ⊆ B.1 then 1 else 0

/-- The Kneser graph `K(V, k)` whose vertices are `k`-element subsets of `V`, with an edge
between two `k`-subsets iff they are disjoint (and distinct). -/
@[expose] def kneserGraph (V : Type*) (k : ℕ) :
    SimpleGraph {s : Finset V // s.card = k} where
  Adj s t := Disjoint s.1 t.1 ∧ s ≠ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelKneserGraphAdj (V : Type*) [DecidableEq V] (k : ℕ) :
    DecidableRel (kneserGraph V k).Adj :=
  fun _ _ => instDecidableAnd

theorem kneserGraph_adj_iff_disjoint {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {s t : {s : Finset V // s.card = k}} :
    (kneserGraph V k).Adj s t ↔ Disjoint s.1 t.1 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun hEq => ?_⟩⟩
  subst hEq
  have hempty : s.1 = ∅ := Disjoint.eq_bot_of_self h
  have := s.2
  rw [hempty, Finset.card_empty] at this
  omega

/-! ### Kneser graph eigenvalues (Godsil–Royle, Theorem 9.4.3) -/

/-- Downward inclusion matrix from `j₂`-subsets to `j₁`-subsets of `V`. -/
private def inclMatrix (V : Type*) [DecidableEq V] (j₁ j₂ : ℕ) :
    Matrix {s : Finset V // s.card = j₁} {t : Finset V // t.card = j₂} ℝ :=
  Matrix.of fun S T => if S.1 ⊆ T.1 then 1 else 0

section KneserSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Orthogonal decomposition `β → ℝ = ker(B) ⊕ im(Bᵀ)` over `ℝ`. -/
private lemma exists_ker_add_range_transpose {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) (v : β → ℝ) :
    ∃ u : β → ℝ, ∃ y : α → ℝ, v = u + Bᵀ *ᵥ y ∧ B *ᵥ u = 0 := by
  classical
  let K : Submodule ℝ (β → ℝ) := LinearMap.ker B.mulVecLin
  let I : Submodule ℝ (β → ℝ) := LinearMap.range Bᵀ.mulVecLin
  have hdisj : K ⊓ I = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxK, y, rfl⟩
    have hBx : B *ᵥ (Bᵀ *ᵥ y) = 0 := hxK
    have hdot : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by
      calc (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)
          = y ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ y)) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun k _ => by ring
        _ = y ⬝ᵥ 0 := by rw [hBx]
        _ = 0 := by simp
    have hzero : Bᵀ *ᵥ y = 0 := by
      funext i
      have hsq : ∑ j : β, (Bᵀ *ᵥ y) j * (Bᵀ *ᵥ y) j = 0 := hdot
      have hnonneg : ∀ j ∈ (Finset.univ : Finset β), 0 ≤ (Bᵀ *ᵥ y) j * (Bᵀ *ᵥ y) j :=
        fun j _ => mul_self_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    exact hzero
  have hrank : Module.finrank ℝ K + Module.finrank ℝ I = Fintype.card β := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hK : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker B.mulVecLin) := rfl
    have hI : Module.finrank ℝ I = Module.finrank ℝ (LinearMap.range B.mulVecLin) := by
      change Bᵀ.rank = B.rank
      exact Matrix.rank_transpose B
    omega
  have htop : K ⊔ I = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K I
    rw [hdisj, finrank_bot, add_zero] at hsup
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  have hv : v ∈ K ⊔ I := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, ⟨y, rfl⟩, rfl⟩
  exact ⟨u, y, rfl, hu⟩

omit [Fintype V] in
/-- Alternating sum over subsets: `∑_{R ⊆ A} (-1)^|R| = if A = ∅ then 1 else 0`. -/
private lemma sum_neg_one_pow_card_powerset (A : Finset V) :
    ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [ite_eq_right hne, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ R ∈ s.powerset, (-1 : ℝ) ^ (insert a R).card = -((-1 : ℝ) ^ R.card) := by
          intro R hR
          have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem haR, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
      · intro R₁ hR₁ R₂ hR₂ heq
        have ha1 : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
        have ha2 : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro R hR hImg
      rcases Finset.mem_image.mp hImg with ⟨R', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))

/-- Double-counting intermediate subsets of size `j` between `R` (`|R| = r`) and `S` (`|S| = s`). -/
private lemma card_filter_subset_subset {r j s : ℕ} (hrj : r ≤ j) (_hjs : j ≤ s)
    {R S : Finset V} (hR : R.card = r) (hS : S.card = s) (hRS : R ⊆ S) :
    ((Finset.univ : Finset {T : Finset V // T.card = j}).filter
      (fun T => R ⊆ T.1 ∧ T.1 ⊆ S)).card = Nat.choose (s - r) (j - r) := by
  have hbij : ((Finset.univ : Finset {T : Finset V // T.card = j}).filter
      (fun T => R ⊆ T.1 ∧ T.1 ⊆ S)).card =
      ((S \ R).powersetCard (j - r)).card := by
    refine Finset.card_bij (fun T _ => T.1 \ R) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hT.2 (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hT.1, T.2, hR]
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset hT₁.1, ← Finset.union_sdiff_of_subset hT₂.1, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint R U :=
        Finset.disjoint_left.mpr fun x hxR hxU => (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxR
      have hcard : (R ∪ U).card = j := by
        rw [Finset.card_union_of_disjoint hdisj, hR, hU.2]; omega
      refine ⟨⟨R ∪ U, hcard⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_left, Finset.union_subset hRS (hU.1.trans Finset.sdiff_subset)⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnot⟩
          · exact absurd hx hnot
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h => Finset.disjoint_left.mp hdisj h hx⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hRS, hS, hR]

/-- Composition of downward inclusion matrices: `W_{r, r+1} * W_{r+1, j} = (j - r) • W_{r, j}`. -/
private lemma inclMatrix_mul_step {r j : ℕ} (hrj : r < j) :
    inclMatrix V r (r + 1) * inclMatrix V (r + 1) j =
      ((j - r : ℕ) : ℝ) • inclMatrix V r j := by
  ext R T
  simp only [Matrix.mul_apply, inclMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hRT : R.1 ⊆ T.1
  · simp only [ite_eq_left hRT, mul_one]
    have hsum : ∑ U : {s : Finset V // s.card = r + 1},
        (if R.1 ⊆ U.1 then (1 : ℝ) else 0) * (if U.1 ⊆ T.1 then 1 else 0) =
        (((Finset.univ : Finset {s : Finset V // s.card = r + 1}).filter
          (fun U => R.1 ⊆ U.1 ∧ U.1 ⊆ T.1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases h1 : R.1 ⊆ U.1 <;> by_cases h2 : U.1 ⊆ T.1 <;> simp [h1, h2]
    rw [hsum, card_filter_subset_subset (Nat.le_succ r) hrj R.2 T.2 hRT]
    have hsub : r + 1 - r = 1 := by omega
    rw [hsub, Nat.choose_one_right]
  · simp only [ite_eq_right hRT, mul_zero]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases h1 : R.1 ⊆ U.1
    · have h2 : ¬ U.1 ⊆ T.1 := fun h => hRT (h1.trans h)
      simp [h1, h2]
    · simp [h1]

/-- Composition of upward inclusion matrices: `W_{j+1, k}ᵀ * W_{j, j+1}ᵀ = (k - j) • W_{j, k}ᵀ`. -/
private lemma inclMatrix_transpose_mul_step {j k : ℕ} (hjk : j < k) :
    (inclMatrix V (j + 1) k)ᵀ * (inclMatrix V j (j + 1))ᵀ =
      ((k - j : ℕ) : ℝ) • (inclMatrix V j k)ᵀ := by
  have h1 := inclMatrix_mul_step (V := V) hjk
  have h2 := congrArg Matrix.transpose h1
  simpa [Matrix.transpose_mul, Matrix.transpose_smul] using h2

/-- If `u ∈ ker(W_{j-1, j})`, then `W_{r, j} *ᵥ u = 0` for all `r < j`. -/
private lemma inclMatrix_mulVec_eq_zero_of_lt {j : ℕ} {u : {s : Finset V // s.card = j} → ℝ}
    (hu : 1 ≤ j → inclMatrix V (j - 1) j *ᵥ u = 0) :
    ∀ {r : ℕ}, r < j → inclMatrix V r j *ᵥ u = 0 := by
  intro r hr
  obtain ⟨d, hd⟩ : ∃ d, r + d = j - 1 := ⟨j - 1 - r, by omega⟩
  induction d generalizing r with
  | zero =>
    have hr' : r = j - 1 := by omega
    subst hr'
    exact hu (by omega)
  | succ d ih =>
    have hr1 : r + 1 < j := by omega
    have hnext : inclMatrix V (r + 1) j *ᵥ u = 0 := ih hr1 (by omega)
    have hmul := inclMatrix_mul_step (V := V) hr
    have hstep : ((j - r : ℕ) : ℝ) • (inclMatrix V r j *ᵥ u) = 0 := by
      rw [← Matrix.smul_mulVec, ← hmul, ← Matrix.mulVec_mulVec, hnext, Matrix.mulVec_zero]
    have hne : ((j - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (smul_eq_zero.mp hstep).resolve_left hne

/-- Counting `k`-subsets `S'` disjoint from `S` (`|S| = k`) that contain `T` (`|T| = j`,
`Disjoint S T`). -/
private lemma card_disjoint_supersets {k j : ℕ} (hjk : j ≤ k)
    {S T : Finset V} (hS : S.card = k) (hT : T.card = j) (hST : Disjoint S T) :
    ((Finset.univ : Finset {s : Finset V // s.card = k}).filter
      (fun S' => Disjoint S S'.1 ∧ T ⊆ S'.1)).card =
      Nat.choose (Fintype.card V - k - j) (k - j) := by
  have hbij : ((Finset.univ : Finset {s : Finset V // s.card = k}).filter
      (fun S' => Disjoint S S'.1 ∧ T ⊆ S'.1)).card =
      (((Finset.univ \ (S ∪ T)).powersetCard (k - j))).card := by
    refine Finset.card_bij (fun S' _ => S'.1 \ T) ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨Finset.mem_univ x, fun h => h.elim
          (fun hS => Finset.disjoint_left.mp hS'.1 hS hx.1) hx.2⟩
      · rw [Finset.card_sdiff_of_subset hS'.2, S'.2, hT]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisjTU : Disjoint T U :=
        Finset.disjoint_left.mpr fun x hxT hxU =>
          (Finset.mem_sdiff.mp (hU.1 hxU)).2 (Finset.mem_union_right _ hxT)
      have hdisjSU : Disjoint S U :=
        Finset.disjoint_left.mpr fun x hxS hxU =>
          (Finset.mem_sdiff.mp (hU.1 hxU)).2 (Finset.mem_union_left _ hxS)
      have hcard : (T ∪ U).card = k := by
        rw [Finset.card_union_of_disjoint hdisjTU, hT, hU.2]; omega
      refine ⟨⟨T ∪ U, hcard⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.disjoint_union_right.mpr ⟨hST, hdisjSU⟩, Finset.subset_union_left⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnot⟩
          · exact absurd hx hnot
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h => Finset.disjoint_left.mp hdisjTU h hx⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_union_of_disjoint hST, hS, hT, Nat.sub_add_eq]

/-- Eigenvalue of the Kneser graph `K(n, k)` on the `j`-th harmonic subspace. -/
@[expose] def kneserEigval (n k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (Nat.choose (n - k - j) (k - j) : ℝ)

/-- Every vector in `W_{j, k}ᵀ (ker W_{j-1, j})` is an eigenvector of the Kneser adjacency
matrix with eigenvalue `(-1)^j * choose (|V| - k - j) (k - j)`. -/
private lemma kneser_adjMatrix_mulVec_of_ker {k j : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k)
    {u : {s : Finset V // s.card = j} → ℝ}
    (hu : 1 ≤ j → inclMatrix V (j - 1) j *ᵥ u = 0) :
    (kneserGraph V k).adjMatrix ℝ *ᵥ ((inclMatrix V j k)ᵀ *ᵥ u) =
      kneserEigval (Fintype.card V) k j • ((inclMatrix V j k)ᵀ *ᵥ u) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
    kneserGraph_adj_iff_disjoint hk, Matrix.transpose_apply, inclMatrix,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, kneserEigval]
  have h1 : ∑ S' : {s : Finset V // s.card = k},
      (if Disjoint S.1 S'.1 then (1 : ℝ) else 0) *
        (∑ T : {s : Finset V // s.card = j}, (if T.1 ⊆ S'.1 then 1 else 0) * u T) =
      (Nat.choose (Fintype.card V - k - j) (k - j) : ℝ) *
        ∑ T : {s : Finset V // s.card = j}, (if Disjoint S.1 T.1 then 1 else 0) * u T := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hST : Disjoint S.1 T.1
    · simp only [ite_eq_left hST, one_mul]
      have hinner : ∑ S' : {s : Finset V // s.card = k},
          (if Disjoint S.1 S'.1 then (1 : ℝ) else 0) * ((if T.1 ⊆ S'.1 then 1 else 0) * u T) =
          (((Finset.univ : Finset {s : Finset V // s.card = k}).filter
            (fun S' => Disjoint S.1 S'.1 ∧ T.1 ⊆ S'.1)).card : ℝ) * u T := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S' _ => ?_
        by_cases h1 : Disjoint S.1 S'.1 <;> by_cases h2 : T.1 ⊆ S'.1 <;> simp [h1, h2]
      rw [hinner, card_disjoint_supersets hjk S.2 T.2 hST]
    · simp only [ite_eq_right hST, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun S' _ => ?_
      by_cases h1 : Disjoint S.1 S'.1
      · have h2 : ¬ T.1 ⊆ S'.1 := fun h => hST (h1.mono_right h)
        simp [h1, h2]
      · simp [h1]
  rw [h1]
  have h2 : ∑ T : {s : Finset V // s.card = j}, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) * u T =
      (-1 : ℝ) ^ j * ∑ T : {s : Finset V // s.card = j}, (if T.1 ⊆ S.1 then 1 else 0) * u T := by
    have hie : ∀ T : {s : Finset V // s.card = j},
        (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
          ∑ R ∈ S.1.powerset, if R ⊆ T.1 then (-1 : ℝ) ^ R.card else 0 := by
      intro T
      have hdisj : Disjoint S.1 T.1 ↔ S.1 ∩ T.1 = ∅ := Finset.disjoint_iff_inter_eq_empty
      simp only [hdisj]
      rw [← sum_neg_one_pow_card_powerset (S.1 ∩ T.1), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext R
      simp [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    simp_rw [hie, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hzero : ∀ R ∈ S.1.powerset, R.card ≠ j →
        ∑ T : {s : Finset V // s.card = j},
          (if R ⊆ T.1 then (-1 : ℝ) ^ R.card else 0) * u T = 0 := by
      intro R _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hker := congrFun (inclMatrix_mulVec_eq_zero_of_lt hu hlt) ⟨R, rfl⟩
        simp only [Matrix.mulVec, dotProduct, inclMatrix, Matrix.of_apply, Pi.zero_apply] at hker
        calc ∑ T : {s : Finset V // s.card = j},
              (if R ⊆ T.1 then (-1 : ℝ) ^ R.card else 0) * u T
            = (-1 : ℝ) ^ R.card * ∑ T : {s : Finset V // s.card = j},
                (if R ⊆ T.1 then (1 : ℝ) else 0) * u T := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => ?_
              split_ifs <;> ring
          _ = (-1 : ℝ) ^ R.card * 0 := by rw [hker]
          _ = 0 := mul_zero _
      · refine Finset.sum_eq_zero fun T _ => ?_
        have hnot : ¬ R ⊆ T.1 := fun h => by
          have := Finset.card_le_card h
          rw [T.2] at this; omega
        simp [hnot]
    rw [← Finset.sum_subset (Finset.filter_subset (fun R : Finset V => R.card = j) S.1.powerset)]
    · -- Evaluate each inner sum for `|R| = j`: only `T = R` contributes.
      have heval : ∀ R (hR : R ∈ S.1.powerset.filter (fun R : Finset V => R.card = j)),
          ∑ T : {s : Finset V // s.card = j},
            (if R ⊆ T.1 then (-1 : ℝ) ^ R.card else 0) * u T =
            (-1 : ℝ) ^ j * u ⟨R, (Finset.mem_filter.mp hR).2⟩ := by
        intro R hR
        have hRc : R.card = j := (Finset.mem_filter.mp hR).2
        rw [Finset.sum_eq_single ⟨R, hRc⟩]
        · simp [hRc]
        · intro T _ hTR
          have hnot : ¬ R ⊆ T.1 := fun hsub =>
            hTR (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [T.2, hRc])).symm)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfilt_rhs :
          ∑ T : {s : Finset V // s.card = j}, (if T.1 ⊆ S.1 then (1 : ℝ) else 0) * u T =
          ∑ T ∈ (Finset.univ : Finset {s : Finset V // s.card = j}).filter (fun T => T.1 ⊆ S.1),
            u T := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs <;> simp
      rw [hfilt_rhs, Finset.mul_sum]
      refine Finset.sum_bij (fun R hR => ⟨R, (Finset.mem_filter.mp hR).2⟩) ?_ ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_powerset] at hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hR.1
      · intro R₁ _ R₂ _ h
        exact congrArg Subtype.val h
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨T.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, T.2⟩, Subtype.ext rfl⟩
      · intro R hR
        exact heval R hR
    · intro R hR hnot
      exact hzero R hR (fun hc => hnot (Finset.mem_filter.mpr ⟨hR, hc⟩))
  rw [h2]
  ring

/-- Every vector in `im(W_{j, k}ᵀ)` is a sum of eigenvectors of the Kneser adjacency matrix
with eigenvalues `kneserEigval (card V) k i` for `i ≤ j`. -/
private lemma range_inclMatrix_transpose_subset_eigenspaces {k : ℕ} (hk : 1 ≤ k) :
    ∀ j ≤ k, ∀ y : {s : Finset V // s.card = j} → ℝ,
      ∃ f : Fin (j + 1) → ({s : Finset V // s.card = k} → ℝ),
        (inclMatrix V j k)ᵀ *ᵥ y = ∑ i : Fin (j + 1), f i ∧
        ∀ i : Fin (j + 1),
          (kneserGraph V k).adjMatrix ℝ *ᵥ f i =
            kneserEigval (Fintype.card V) k i.1 • f i := by
  intro j
  induction j with
  | zero =>
    intro _ y
    refine ⟨fun _ => (inclMatrix V 0 k)ᵀ *ᵥ y, by simp, fun i => ?_⟩
    have hi : i.1 = 0 := by omega
    rw [hi]
    exact kneser_adjMatrix_mulVec_of_ker hk (Nat.zero_le k) (fun h => by omega)
  | succ j ih =>
    intro hjk y
    obtain ⟨u, z, rfl, hu⟩ := exists_ker_add_range_transpose (inclMatrix V j (j + 1)) y
    have hmul : (inclMatrix V (j + 1) k)ᵀ *ᵥ ((inclMatrix V j (j + 1))ᵀ *ᵥ z) =
        (inclMatrix V j k)ᵀ *ᵥ (((k - j : ℕ) : ℝ) • z) := by
      rw [Matrix.mulVec_mulVec, inclMatrix_transpose_mul_step (V := V) (by omega),
        Matrix.smul_mulVec, Matrix.mulVec_smul]
    obtain ⟨f, hfsum, hfeig⟩ := ih (by omega) (((k - j : ℕ) : ℝ) • z)
    refine ⟨Fin.snoc f ((inclMatrix V (j + 1) k)ᵀ *ᵥ u), ?_, ?_⟩
    · rw [Matrix.mulVec_add, hmul, hfsum]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, add_comm]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, Fin.val_last]
        exact kneser_adjMatrix_mulVec_of_ker hk hjk (fun _ => by simpa using hu)
      · intro i'
        simpa [Fin.snoc_castSucc] using hfeig i'

/-- **Theorem 6.5 (Godsil–Royle, Theorem 9.4.3)**: Every real eigenvalue of the adjacency matrix
of the Kneser graph `K(n, k)` (with `1 ≤ k` and `2 * k ≤ n`) is of the form
`(-1)^j * choose (n - k - j) (k - j)` for some `j ≤ k`, and in particular is nonzero. -/
theorem kneserGraph_eigenvalue_ne_zero {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V)
    {μ : ℝ} {v : {s : Finset V // s.card = k} → ℝ} (hv : v ≠ 0)
    (hμ : (kneserGraph V k).adjMatrix ℝ *ᵥ v = μ • v) :
    μ ≠ 0 := by
  let A := (kneserGraph V k).adjMatrix ℝ
  have hWkk : (inclMatrix V k k)ᵀ *ᵥ v = v := by
    ext S
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inclMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      have hnot : ¬ T.1 ⊆ S.1 := fun hsub =>
        hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [T.2, S.2])))
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨f, hfsum, hfeig⟩ :=
    range_inclMatrix_transpose_subset_eigenspaces (V := V) hk k le_rfl v
  rw [hWkk] at hfsum
  -- Apply the annihilating operator `∏_{j=0}^k (A - λ_j I)` to `v`.
  let L (j : ℕ) : ({s : Finset V // s.card = k} → ℝ) →ₗ[ℝ] ({s : Finset V // s.card = k} → ℝ) :=
    A.mulVecLin - kneserEigval (Fintype.card V) k j • LinearMap.id
  have hcomm : ∀ i j, L i ∘ₗ L j = L j ∘ₗ L i := by
    intro i j
    ext x S
    simp only [L, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Define `P m = L 0 ∘ ... ∘ L (m-1)`.
  let P : ℕ → (({s : Finset V // s.card = k} → ℝ) →ₗ[ℝ] ({s : Finset V // s.card = k} → ℝ)) :=
    Nat.rec LinearMap.id (fun m acc => L m ∘ₗ acc)
  have hP_eig : ∀ m (c : ℝ) (w : {s : Finset V // s.card = k} → ℝ),
      A *ᵥ w = c • w →
      P m w = (∏ j ∈ Finset.range m, (c - kneserEigval (Fintype.card V) k j)) • w := by
    intro m c w hw
    induction m with
    | zero => simp [P]
    | succ m ih =>
      simp only [P, LinearMap.comp_apply, ih, map_smul, Finset.prod_range_succ]
      have hLw : L m w = (c - kneserEigval (Fintype.card V) k m) • w := by
        ext S
        simp only [L, LinearMap.sub_apply, Matrix.mulVecLin_apply, hw, LinearMap.smul_apply,
          LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hLw, smul_smul, mul_comm]
  have hPv_zero : P (k + 1) v = 0 := by
    rw [hfsum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hP_eig (k + 1) (kneserEigval (Fintype.card V) k i.1) (f i) (hfeig i)]
    have hprod0 : ∏ j ∈ Finset.range (k + 1),
        (kneserEigval (Fintype.card V) k i.1 - kneserEigval (Fintype.card V) k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr i.2) (sub_self _)
    rw [hprod0, zero_smul]
  have hPv_mu : P (k + 1) v =
      (∏ j ∈ Finset.range (k + 1), (μ - kneserEigval (Fintype.card V) k j)) • v :=
    hP_eig (k + 1) μ v hμ
  rw [hPv_zero] at hPv_mu
  have hprod_eq : ∏ j ∈ Finset.range (k + 1), (μ - kneserEigval (Fintype.card V) k j) = 0 :=
    (smul_eq_zero.mp hPv_mu.symm).resolve_right hv
  rcases Finset.prod_eq_zero_iff.mp hprod_eq with ⟨j, hj, hjEq⟩
  have hμeq : μ = kneserEigval (Fintype.card V) k j := sub_eq_zero.mp hjEq
  rw [hμeq, kneserEigval]
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : k - j ≤ Fintype.card V - k - j := by omega
  have hpos : 0 < Nat.choose (Fintype.card V - k - j) (k - j) := Nat.choose_pos hle
  exact mul_ne_zero (pow_ne_zero j (by norm_num)) (Nat.cast_ne_zero.mpr hpos.ne')

/-- **Corollary 6.6 (`cor:Kneser`)**: The adjacency matrix of the Kneser graph `K(n, k)` (with
`1 ≤ k` and `2 * k ≤ n`) has maximal rank (equivalently, injective action). -/
theorem kneserGraph_adjMatrix_mulVec_injective {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V) :
    Function.Injective ((kneserGraph V k).adjMatrix ℝ).mulVec := by
  intro v₁ v₂ h
  by_contra hne
  have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (kneserGraph V k).adjMatrix ℝ *ᵥ (v₁ - v₂) = (0 : ℝ) • (v₁ - v₂) := by
    rw [Matrix.mulVec_sub, h, sub_self, zero_smul]
  exact kneserGraph_eigenvalue_ne_zero hk hn hsub hzero rfl

theorem cor_Kneser_rank {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V) :
    ((kneserGraph V k).adjMatrix ℝ).rank =
      Fintype.card {s : Finset V // s.card = k} := by
  have hinj : Function.Injective ((kneserGraph V k).adjMatrix ℝ).mulVecLin :=
    kneserGraph_adjMatrix_mulVec_injective hk hn
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((kneserGraph V k).adjMatrix ℝ).mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

end KneserSpectrum

/-! ### Full rank of reduction matrices `⌈2k+1, k+1, k⌉` (Lemma 6.3) -/

/-- **Lemma 6.3 (`lem:main_matrix`)**: For any `(2k + 1)`-element set `A`, the reduction matrix
`⌈2k + 1, k + 1, k⌉` has injective action over `ℝ`. -/
theorem lem_main_matrix_injective {D : Type*} [DecidableEq D] {k : ℕ}
    {A : Finset D} (hA : A.card = 2 * k + 1) :
    Function.Injective (reductionMatrix ℝ A (k + 1) k).mulVec := by
  cases k with
  | zero =>
    intro v₁ v₂ h
    ext B
    have hB1 : B.1 = A := Finset.eq_of_subset_of_card_le B.2.1 (by omega)
    let C0 : {s : Finset D // s ⊆ A ∧ s.card = 0} := ⟨∅, Finset.empty_subset A, Finset.card_empty⟩
    have hC0 := congrFun h C0
    simp only [Matrix.mulVec, dotProduct, reductionMatrix, Matrix.of_apply] at hC0
    have huniq : ∀ B' : {t : Finset D // t ⊆ A ∧ t.card = 1}, B' = B := fun B' =>
      Subtype.ext ((Finset.eq_of_subset_of_card_le B'.2.1 (by omega)).trans hB1.symm)
    rw [Finset.sum_eq_single B (fun B' _ hne => absurd (huniq B') hne)
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single B (fun B' _ hne => absurd (huniq B') hne)
          (fun h => absurd (Finset.mem_univ _) h)] at hC0
    simpa [C0] using hC0
  | succ k =>
    let m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hcard : Fintype.card A = 2 * m + 1 := by simpa [Fintype.card_coe, m] using hA
    -- Relabel rows and columns to `m`-subsets of `A` (as a `Fintype`) via `B ↦ A \ B`.
    let eRow : {s : Finset A // s.card = m} ≃ {s : Finset D // s ⊆ A ∧ s.card = m} :=
      { toFun := fun s => ⟨s.1.map ⟨Subtype.val, Subtype.val_injective⟩,
          fun x hx => by
            rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
            exact a.2,
          by simp [s.2]⟩
        invFun := fun s => ⟨s.1.attach.map
          ⟨fun x => ⟨x.1, s.2.1 x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩,
          by simp [s.2.2]⟩
        left_inv := fun s => by
          ext ⟨x, hx⟩
          simp only [Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨y, hy⟩, hEq⟩
            have : y = x := Subtype.mk.inj hEq
            subst this
            rcases Finset.mem_map.mp hy with ⟨a, ha, hay⟩
            have : a = ⟨y, hx⟩ := Subtype.ext hay
            exact this ▸ ha
          · intro hxs
            exact ⟨⟨x, Finset.mem_map.mpr ⟨⟨x, hx⟩, hxs, rfl⟩⟩, Subtype.ext rfl⟩
        right_inv := fun s => by
          ext x
          simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
          · intro hx; exact ⟨⟨x, s.2.1 hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩ }
    let eCol : {s : Finset A // s.card = m} ≃ {t : Finset D // t ⊆ A ∧ t.card = m + 1} :=
      { toFun := fun s =>
          ⟨A \ s.1.map ⟨Subtype.val, Subtype.val_injective⟩,
           Finset.sdiff_subset,
           by
             have hsub : s.1.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ A := fun x hx => by
               rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
             rw [Finset.card_sdiff_of_subset hsub, Finset.card_map, s.2, hA]; omega⟩
        invFun := fun t =>
          ⟨(A \ t.1).attach.map
            ⟨fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
             fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩,
           by rw [Finset.card_map, Finset.card_attach, Finset.card_sdiff_of_subset t.2.1, hA,
             t.2.2]; omega⟩
        left_inv := fun s => by
          ext ⟨x, hx⟩
          simp only [Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨y, hy⟩, hEq⟩
            have hyx : y = x := Subtype.mk.inj hEq
            subst hyx
            rcases Finset.mem_sdiff.mp hy with ⟨hyA, hynot⟩
            by_contra hxs
            apply hynot
            exact Finset.mem_sdiff.mpr ⟨hyA, fun hmem => by
              rcases Finset.mem_map.mp hmem with ⟨a, ha, hay⟩
              have : a = ⟨y, hx⟩ := Subtype.ext hay
              exact hxs (this ▸ ha)⟩
          · intro hxs
            refine ⟨⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩⟩, Subtype.ext rfl⟩
            exact (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨⟨x, hx⟩, hxs, rfl⟩)
        right_inv := fun t => by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hxA, hnot⟩
            by_contra hxt
            exact hnot ⟨⟨x, hxA⟩, ⟨⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxt⟩⟩, rfl⟩, rfl⟩
          · intro hxt
            refine ⟨t.2.1 hxt, ?_⟩
            rintro ⟨⟨y, _⟩, ⟨⟨z, hz⟩, hzy⟩, hzx⟩
            have : z = x := (Subtype.mk.inj hzy).trans hzx
            subst this
            exact (Finset.mem_sdiff.mp hz).2 hxt }
    have hdisj_iff : ∀ S T : {s : Finset A // s.card = m},
        (eRow S).1 ⊆ (eCol T).1 ↔ Disjoint S.1 T.1 := by
      intro S T
      simp only [eRow, eCol, Equiv.coe_fn_mk, Finset.subset_sdiff, Finset.disjoint_left]
      constructor
      · intro h a haS haT
        exact h.2 (Finset.mem_map.mpr ⟨a, haS, rfl⟩) (Finset.mem_map.mpr ⟨a, haT, rfl⟩)
      · intro h
        refine ⟨fun x hx => ?_, fun x hxS hxT => ?_⟩
        · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
          exact a.2
        · rcases Finset.mem_map.mp hxS with ⟨a, haS, rfl⟩
          rcases Finset.mem_map.mp hxT with ⟨b, hbT, hba⟩
          have : b = a := Subtype.ext hba
          exact h haS (this ▸ hbT)
    have hmul : ∀ (v : {t : Finset D // t ⊆ A ∧ t.card = m + 1} → ℝ)
        (S : {s : Finset A // s.card = m}),
        ((kneserGraph A m).adjMatrix ℝ *ᵥ (v ∘ eCol)) S =
          (reductionMatrix ℝ A (m + 1) m *ᵥ v) (eRow S) := by
      intro v S
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
        kneserGraph_adj_iff_disjoint hm, reductionMatrix, Matrix.of_apply,
        Function.comp_apply]
      rw [← Equiv.sum_comp eCol]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [hdisj_iff S T]
    intro v₁ v₂ h
    have hk_eq : (kneserGraph A m).adjMatrix ℝ *ᵥ (v₁ ∘ eCol) =
        (kneserGraph A m).adjMatrix ℝ *ᵥ (v₂ ∘ eCol) := by
      ext S
      rw [hmul v₁ S, hmul v₂ S, h]
    have hcomp : v₁ ∘ eCol = v₂ ∘ eCol :=
      kneserGraph_adjMatrix_mulVec_injective (V := A) hm (by omega) hk_eq
    ext t
    have := congrFun hcomp (eCol.symm t)
    simpa using this

/-- **Lemma 6.3 (`lem:main_matrix`), rank form**: For any `(2k + 1)`-element set `A`,
the reduction matrix `⌈2k + 1, k + 1, k⌉` has full column rank `choose (2k + 1) (k + 1)`. -/
theorem lem_main_matrix_rank {D : Type*} [DecidableEq D] {k : ℕ}
    {A : Finset D} (hA : A.card = 2 * k + 1) :
    (reductionMatrix ℝ A (k + 1) k).rank =
      Fintype.card {t : Finset D // t ⊆ A ∧ t.card = k + 1} := by
  have hinj : Function.Injective (reductionMatrix ℝ A (k + 1) k).mulVecLin :=
    lem_main_matrix_injective hA
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (reductionMatrix ℝ A (k + 1) k).mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

/-- Integer-vector consequence of Lemma 6.3 (`lem:main_matrix`): if `|A| = 2k + 1` and
`w : Finset D → (Fin d → ℤ)` satisfies `∑_{B ⊆ A, |B| = k+1, X ⊆ B} w B = 0` for every
`k`-subset `X ⊆ A`, then `w B = 0` for every `(k+1)`-subset `B ⊆ A`. -/
theorem reductionMatrix_int_eq_zero {D : Type*} [DecidableEq D] {k d : ℕ}
    {A : Finset D} (hA : A.card = 2 * k + 1) {w : Finset D → (Fin d → ℤ)}
    (hw : ∀ X ⊆ A, X.card = k →
      ∑ B ∈ (A.powersetCard (k + 1)).filter (fun B => X ⊆ B), w B = 0) :
    ∀ B ⊆ A, B.card = k + 1 → w B = 0 := by
  intro B hBA hBcard
  ext i
  let v : {t : Finset D // t ⊆ A ∧ t.card = k + 1} → ℝ := fun t => (w t.1 i : ℝ)
  have hzero : reductionMatrix ℝ A (k + 1) k *ᵥ v = 0 := by
    ext X
    simp only [Matrix.mulVec, dotProduct, reductionMatrix, Matrix.of_apply, Pi.zero_apply, v]
    have hsum_int := congrFun (hw X.1 X.2.1 X.2.2) i
    simp only [Finset.sum_apply, Pi.zero_apply] at hsum_int
    have hcast : (∑ t : {t : Finset D // t ⊆ A ∧ t.card = k + 1},
        (if X.1 ⊆ t.1 then (1 : ℝ) else 0) * (w t.1 i : ℝ)) =
        ((∑ t ∈ (A.powersetCard (k + 1)).filter (fun t => X.1 ⊆ t), w t i : ℤ) : ℝ) := by
      push_cast
      have hite : (∑ t : {t : Finset D // t ⊆ A ∧ t.card = k + 1},
          (if X.1 ⊆ t.1 then (1 : ℝ) else 0) * (w t.1 i : ℝ)) =
          ∑ t : {t : Finset D // t ⊆ A ∧ t.card = k + 1},
            if X.1 ⊆ t.1 then (w t.1 i : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr t.2, ht⟩
      · intro t₁ _ t₂ _ h; exact Subtype.ext h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht
        exact ⟨⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩
      · intro _ _
        rfl
    rw [hcast, hsum_int, Int.cast_zero]
  have hv0 : v = 0 := lem_main_matrix_injective hA (by rw [hzero, Matrix.mulVec_zero])
  have := congrFun hv0 ⟨B, hBA, hBcard⟩
  simp only [v, Pi.zero_apply, Int.cast_eq_zero] at this
  exact this

end Papers.arxiv_2109_03025
