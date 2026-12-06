module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chung-Wei Liang, Chun-Yen Shen, "A
   weak type estimate for regular fractional sparse operators", arXiv:2109.01977,
   https://arxiv.org/abs/2109.01977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_01977.MainTheorem

import Mathlib.Algebra.Ring.GeomSum
import Papers.arxiv_2109_01977.Counterexamples

/-!
# Ternary Cantor Tree Counterexample to Finite Small-Sparsity Splitting

This module constructs the `3`-regular, `(3 / 4)`-sparse ternary Cantor dyadic tree
`ternaryCantorTree` in `standardDyadicGrid 2` on `EuclideanSpace ℝ (Fin 2)` in Lean with standard
axioms, proving that at fractional order `α = 1` (`0 < α < d = 2`, where the Hölder contraction
factor is `3 ^ (1 / 2) * (3 / 4) ^ (1 - 1 / 2) = 3 / 2 > 1`), `ternaryCantorTree` admits no finite
decomposition `ternaryCantorTree = ⋃ j : Fin m, 𝒮_fin j` into contractive subfamilies or into
`N_j`-regular `Λ_j`-sparse subfamilies with `N_j ^ (1 / 2) * Λ_j ^ (1 - 1 / 2) ≤ 1`, while
nevertheless satisfying Theorem 1.1 unconditionally (`weakType_ternaryCantorTree_dim2_benchmark`).

## Main declarations

* `Papers.arxiv_2109_01977.ternaryDigit`, `Papers.arxiv_2109_01977.ternaryCantorIndex`,
  `Papers.arxiv_2109_01977.ternaryCantorCube`, `Papers.arxiv_2109_01977.ternaryCantorTree`.
* `Papers.arxiv_2109_01977.isSparseCollectionWith_ternaryCantorTree`,
  `Papers.arxiv_2109_01977.isRegularSparse_ternaryCantorTree`,
  `Papers.arxiv_2109_01977.ternaryCantorTree_holder_factor`.
* `Papers.arxiv_2109_01977.errata_cantor_ternary_no_finite_contractive_split`,
  `Papers.arxiv_2109_01977.errata_cantor_ternary_no_finite_regular_sparse_split`,
  `Papers.arxiv_2109_01977.weakType_ternaryCantorTree_dim2_benchmark`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.01977v1`), Section 3, line
318 (reduction from arbitrary regular sparse collections to small sparsity `Λ₀`).

## Formalization notes

* In `arXiv:2109.01977v1`, Section 3 (`main.tex` line 318), the proof remarks that one may freely
  assume `Λ₀` is arbitrarily small. While valid at `α = 0` by dyadic generation skipping
  (`MainTheorem.lean`), for `0 < α < d` (`d = 2, α = 1`),
  `errata_cantor_ternary_no_finite_contractive_split` and
  `errata_cantor_ternary_no_finite_regular_sparse_split` prove that `ternaryCantorTree` admits no
  finite decomposition into subfamilies with `N_j ^ (α / d) * Λ_j ^ (1 - α / d) ≤ 1`. Nevertheless,
  Theorem 1.1 (`weakType_fractionalSparseOp` in `MainTheorem.lean`) holds unconditionally without
  this proof reduction, as demonstrated directly on `ternaryCantorTree` in
  `weakType_ternaryCantorTree_dim2_benchmark`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

section TernaryCantorCounterexample

/-- Three corner digit vectors `(0, 0)`, `(1, 0)`, and `(0, 1)` in `{0, 1}²` indexing the three
selected dyadic children at each generation of the ternary Cantor tree. -/
def ternaryDigit (a : Fin 3) (i : Fin 2) : ℤ :=
  match a.val, i.val with
  | 1, 0 => 1
  | 2, 1 => 1
  | _, _ => 0

/-- Definitional unfolding of `ternaryDigit`. -/
theorem ternaryDigit_def (a : Fin 3) (i : Fin 2) :
    ternaryDigit a i =
      match a.val, i.val with
      | 1, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := by rfl

private lemma ternaryDigit_bounds (a : Fin 3) (i : Fin 2) :
    0 ≤ ternaryDigit a i ∧ ternaryDigit a i < 2 := by
  fin_cases a <;> fin_cases i <;> decide

private lemma ternaryDigit_injective : Function.Injective ternaryDigit := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals
    try exact rfl
  · exfalso; exact absurd (congrFun hab 0) (by decide)
  · exfalso; exact absurd (congrFun hab 1) (by decide)
  · exfalso; exact absurd (congrFun hab 0) (by decide)
  · exfalso; exact absurd (congrFun hab 0) (by decide)
  · exfalso; exact absurd (congrFun hab 1) (by decide)
  · exfalso; exact absurd (congrFun hab 0) (by decide)

/-- Dyadic position vector in `ℤ²` at depth `n` associated to a ternary address
`p : Fin n → Fin 3`. -/
def ternaryCantorIndex : (n : ℕ) → (Fin n → Fin 3) → Fin 2 → ℤ
  | 0, _, _ => 0
  | n + 1, p, i => 2 * ternaryCantorIndex n (Fin.init p) i + ternaryDigit (p (Fin.last n)) i

/-- Base-case unfolding of `ternaryCantorIndex` at depth `0`. -/
@[simp, grind =]
theorem ternaryCantorIndex_zero (p : Fin 0 → Fin 3) :
    ternaryCantorIndex 0 p = 0 := by rfl

/-- Inductive-step unfolding of `ternaryCantorIndex` at depth `n + 1`. -/
@[simp, grind =]
theorem ternaryCantorIndex_succ (n : ℕ) (p : Fin (n + 1) → Fin 3) (i : Fin 2) :
    ternaryCantorIndex (n + 1) p i =
      2 * ternaryCantorIndex n (Fin.init p) i + ternaryDigit (p (Fin.last n)) i := by rfl

/-- Standard dyadic cube at scale `-n` indexed by `ternaryCantorIndex n p`. -/
def ternaryCantorCube (n : ℕ) (p : Fin n → Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  standardDyadicCube 2 (-(n : ℤ)) (ternaryCantorIndex n p)

/-- Definitional unfolding of `ternaryCantorCube`. -/
theorem ternaryCantorCube_def (n : ℕ) (p : Fin n → Fin 3) :
    ternaryCantorCube n p = standardDyadicCube 2 (-(n : ℤ)) (ternaryCantorIndex n p) := by rfl

/-- The ternary Cantor dyadic tree `{ternaryCantorCube n p | n : ℕ, p : Fin n → Fin 3}` in
`standardDyadicGrid 2`. -/
def ternaryCantorTree : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {Q | ∃ (n : ℕ) (p : Fin n → Fin 3), Q = ternaryCantorCube n p}

/-- Definitional unfolding of `ternaryCantorTree`. -/
theorem ternaryCantorTree_def :
    ternaryCantorTree = {Q | ∃ (n : ℕ) (p : Fin n → Fin 3), Q = ternaryCantorCube n p} := by rfl

/-- Membership characterization for `ternaryCantorTree`. -/
@[simp, grind =]
theorem mem_ternaryCantorTree {Q : Set (EuclideanSpace ℝ (Fin 2))} :
    Q ∈ ternaryCantorTree ↔ ∃ (n : ℕ) (p : Fin n → Fin 3), Q = ternaryCantorCube n p := Iff.rfl

/-- Every cube of `ternaryCantorTree` belongs to `standardDyadicGrid 2`. -/
theorem ternaryCantorTree_subset_standardDyadicGrid :
    ternaryCantorTree ⊆ standardDyadicGrid 2 := by
  rintro _ ⟨n, p, rfl⟩
  exact standardDyadicCube_mem_standardDyadicGrid 2 (-(n : ℤ)) _

private lemma ternaryCantorIndex_injective (n : ℕ) :
    Function.Injective (ternaryCantorIndex n) := by
  induction n with
  | zero => intro p q _; exact Subsingleton.elim p q
  | succ n ih =>
    intro p q hpq
    have hinit : Fin.init p = Fin.init q := ih (funext fun i ↦ by
      have hi := congrFun hpq i
      simp only [ternaryCantorIndex_succ] at hi
      have hb₁ := ternaryDigit_bounds (p (Fin.last n)) i
      have hb₂ := ternaryDigit_bounds (q (Fin.last n)) i
      omega)
    have hlast : p (Fin.last n) = q (Fin.last n) := ternaryDigit_injective (funext fun i ↦ by
      have hi := congrFun hpq i
      simp only [ternaryCantorIndex_succ, hinit] at hi
      omega)
    rw [← Fin.snoc_init_self p, ← Fin.snoc_init_self q, hinit, hlast]

private lemma disjoint_ternaryCantorCube_of_ne {n : ℕ} {p q : Fin n → Fin 3} (hne : p ≠ q) :
    Disjoint (ternaryCantorCube n p) (ternaryCantorCube n q) := by
  rw [ternaryCantorCube_def, ternaryCantorCube_def]
  exact disjoint_standardDyadicCube fun h ↦ hne (ternaryCantorIndex_injective n h)

private lemma ternaryCantorCube_injective {n : ℕ} :
    Function.Injective (ternaryCantorCube n) := by
  intro p q hpq
  by_contra hne
  exact ((isDyadicGrid_standardDyadicGrid 2).nonempty
    (standardDyadicCube_mem_standardDyadicGrid 2 _ _)).ne_empty
    ((disjoint_ternaryCantorCube_of_ne hne).eq_bot_of_le hpq.subset)

private lemma ternaryCantorCube_succ_ssubset_init (n : ℕ) (p : Fin (n + 1) → Fin 3) :
    ternaryCantorCube (n + 1) p ⊂ ternaryCantorCube n (Fin.init p) := by
  have hsub : ternaryCantorCube (n + 1) p ⊆ ternaryCantorCube n (Fin.init p) := by
    intro x hx
    rw [ternaryCantorCube_def, mem_standardDyadicCube, TauCeti.mem_dyadicCube] at hx ⊢
    have hstep : (-(n : ℤ)) = -((n + 1 : ℕ) : ℤ) + 1 := by omega
    rw [hstep, TauCeti.dyadicIndex_add_one, hx]
    ext i
    simp only [ternaryCantorIndex_succ]
    have hb := ternaryDigit_bounds (p (Fin.last n)) i
    omega
  refine ssubset_of_subset_of_ne hsub fun heq ↦ ?_
  have hsc := congrArg (dyadicScale 2) heq
  simp only [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hsc
  omega

private lemma ternaryCantorCube_snoc_ssubset (n : ℕ) (p : Fin n → Fin 3) (a : Fin 3) :
    ternaryCantorCube (n + 1) (Fin.snoc p a) ⊂ ternaryCantorCube n p := by
  simpa [Fin.init_snoc] using ternaryCantorCube_succ_ssubset_init n (Fin.snoc p a)

private lemma le_of_ternaryCantorCube_subset {m n : ℕ} {p : Fin m → Fin 3} {q : Fin n → Fin 3}
    (hsub : ternaryCantorCube n q ⊆ ternaryCantorCube m p) : m ≤ n := by
  have hle : volume (ternaryCantorCube n q) ≤ volume (ternaryCantorCube m p) := measure_mono hsub
  rw [ternaryCantorCube_def, ternaryCantorCube_def, volume_standardDyadicCube,
    volume_standardDyadicCube] at hle
  have hp := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hz := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hp
  have hk := (zpow_le_zpow_iff_right₀ one_lt_two).mp hz
  omega

private lemma ternaryCantorCube_same_level_subset_iff {n : ℕ} {p q : Fin n → Fin 3} :
    ternaryCantorCube n p ⊆ ternaryCantorCube n q ↔ p = q := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Subset.rfl⟩
  by_contra hne
  exact ((isDyadicGrid_standardDyadicGrid 2).nonempty
    (standardDyadicCube_mem_standardDyadicGrid 2 _ _)).ne_empty
    ((disjoint_ternaryCantorCube_of_ne hne).eq_bot_of_le hsub)

private lemma ternaryCantorCube_snoc_subset_iff {m k : ℕ} (hmk : m ≤ k)
    (p : Fin m → Fin 3) (q : Fin k → Fin 3) (a : Fin 3) :
    ternaryCantorCube (k + 1) (Fin.snoc q a) ⊆ ternaryCantorCube m p ↔
      ternaryCantorCube k q ⊆ ternaryCantorCube m p := by
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ (ternaryCantorCube_snoc_ssubset k q a).subset.trans hsub⟩
  rcases TauCeti.dyadicCube_subset_or_disjoint (by omega : -(k : ℤ) ≤ -(m : ℤ))
      (ternaryCantorIndex k q) (ternaryCantorIndex m p) with hkq | hdisj
  · intro x hx
    rw [ternaryCantorCube_def, mem_standardDyadicCube] at hx ⊢
    exact hkq hx
  · exfalso
    obtain ⟨x, hx⟩ := (isDyadicGrid_standardDyadicGrid 2).nonempty
      (standardDyadicCube_mem_standardDyadicGrid 2 (-((k + 1 : ℕ) : ℤ))
        (ternaryCantorIndex (k + 1) (Fin.snoc q a)))
    have hx₁ : WithLp.ofLp x ∈ TauCeti.dyadicCube (-(k : ℤ)) (ternaryCantorIndex k q) := by
      rw [← mem_standardDyadicCube, ← ternaryCantorCube_def]
      exact (ternaryCantorCube_snoc_ssubset k q a).subset hx
    have hx₂ : WithLp.ofLp x ∈ TauCeti.dyadicCube (-(m : ℤ)) (ternaryCantorIndex m p) := by
      rw [← mem_standardDyadicCube, ← ternaryCantorCube_def]
      exact hsub hx
    exact Set.disjoint_left.mp hdisj hx₁ hx₂

private lemma exists_snoc_of_ssubset_ternaryCantorCube {m n : ℕ} {p : Fin m → Fin 3}
    {q : Fin n → Fin 3} (hssub : ternaryCantorCube n q ⊂ ternaryCantorCube m p) :
    ∃ a : Fin 3, ternaryCantorCube n q ⊆ ternaryCantorCube (m + 1) (Fin.snoc p a) := by
  have hmn : m < n := by
    have hle := le_of_ternaryCantorCube_subset hssub.subset
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    subst heq
    exact hssub.ne (congrArg (ternaryCantorCube m)
      (ternaryCantorCube_same_level_subset_iff.mp hssub.subset))
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt
    · have hinit_sub : ternaryCantorCube m (Fin.init q) ⊆ ternaryCantorCube m p := by
        have hsnoc : q = Fin.snoc (Fin.init q) (q (Fin.last m)) := (Fin.snoc_init_self q).symm
        have hsub' := hssub.subset
        rw [hsnoc] at hsub'
        exact (ternaryCantorCube_snoc_subset_iff le_rfl p (Fin.init q) (q (Fin.last m))).mp hsub'
      have hp_eq : Fin.init q = p := ternaryCantorCube_same_level_subset_iff.mp hinit_sub
      refine ⟨q (Fin.last m), ?_⟩
      rw [← hp_eq, Fin.snoc_init_self]
    · have hinit_ssub : ternaryCantorCube n (Fin.init q) ⊂ ternaryCantorCube m p := by
        have hsnoc : q = Fin.snoc (Fin.init q) (q (Fin.last n)) := (Fin.snoc_init_self q).symm
        have hsub' := hssub.subset
        rw [hsnoc] at hsub'
        have hsub_n :=
          (ternaryCantorCube_snoc_subset_iff hlt.le p (Fin.init q) (q (Fin.last n))).mp hsub'
        refine ssubset_of_subset_of_ne hsub_n fun heq ↦ ?_
        have hsc := congrArg (dyadicScale 2) heq
        simp only [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hsc
        omega
      obtain ⟨a, ha⟩ := ih hinit_ssub hlt
      exact ⟨a, (ternaryCantorCube_succ_ssubset_init n q).subset.trans ha⟩

private lemma dyadicChildren_ternaryCantorTree_eq (m : ℕ) (p : Fin m → Fin 3) :
    dyadicChildren ternaryCantorTree (ternaryCantorCube m p) =
      Set.range (fun a : Fin 3 ↦ ternaryCantorCube (m + 1) (Fin.snoc p a)) := by
  ext P
  simp only [mem_dyadicChildren, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, q, rfl⟩, hPQ, hmax⟩
    obtain ⟨a, ha⟩ := exists_snoc_of_ssubset_ternaryCantorCube hPQ
    exact ⟨a, (hmax (ternaryCantorCube (m + 1) (Fin.snoc p a))
      ⟨m + 1, Fin.snoc p a, rfl⟩ ha (ternaryCantorCube_snoc_ssubset m p a)).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨m + 1, Fin.snoc p a, rfl⟩, ternaryCantorCube_snoc_ssubset m p a, ?_⟩
    rintro _ ⟨k, r, rfl⟩ hPR hRQ
    have hmk : m < k := by
      have hle := le_of_ternaryCantorCube_subset hRQ.subset
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      subst heq
      exact hRQ.ne (congrArg (ternaryCantorCube m)
        (ternaryCantorCube_same_level_subset_iff.mp hRQ.subset))
    have hkm1 : k ≤ m + 1 := le_of_ternaryCantorCube_subset hPR
    have hk_eq : k = m + 1 := by omega
    subst hk_eq
    exact congrArg (ternaryCantorCube (m + 1)) (ternaryCantorCube_same_level_subset_iff.mp hPR)

/-- `ternaryCantorTree` is `(3 / 4)`-sparse in `standardDyadicGrid 2`. -/
theorem isSparseCollectionWith_ternaryCantorTree :
    IsSparseCollectionWith 2 (standardDyadicGrid 2) ternaryCantorTree (3 / 4) := by
  have hGrid := isDyadicGrid_standardDyadicGrid 2
  rw [isSparseCollectionWith_iff]
  refine ⟨ternaryCantorTree_subset_standardDyadicGrid, by norm_num, ?_⟩
  rintro Q ⟨m, p, rfl⟩
  rw [properDyadicSubcubes_inter_eq ternaryCantorTree_subset_standardDyadicGrid,
    ← biUnion_dyadicChildren_eq hGrid ternaryCantorTree_subset_standardDyadicGrid
      (ternaryCantorTree_subset_standardDyadicGrid ⟨m, p, rfl⟩),
    dyadicChildren_ternaryCantorTree_eq m p]
  let child : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun a ↦ ternaryCantorCube (m + 1) (Fin.snoc p a)
  have hbiU : (⋃ P ∈ Set.range child, P) = ⋃ a ∈ (Finset.univ : Finset (Fin 3)), child a := by
    ext x; simp
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint child :=
    fun a _ b _ hab ↦ disjoint_ternaryCantorCube_of_ne fun hsnoc ↦ hab (by
      have hl := congrFun hsnoc (Fin.last m)
      simpa [Fin.snoc_last] using hl)
  rw [hbiU, measure_biUnion_finset hdisj fun a _ ↦
    hGrid.measurableSet (standardDyadicCube_mem_standardDyadicGrid 2 _ _)]
  have hvol_child : ∀ a : Fin 3,
      volume (child a) = ENNReal.ofReal ((1 / 4 : ℝ) * (((2 : ℝ) ^ (-(m : ℤ))) ^ 2)) := fun a ↦ by
    dsimp only [child]
    rw [ternaryCantorCube_def, volume_standardDyadicCube]
    congr 1
    have hexp : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by omega
    rw [hexp, zpow_sub_one₀ two_ne_zero]
    ring
  simp_rw [hvol_child]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
    ternaryCantorCube_def, volume_standardDyadicCube, ← ENNReal.ofReal_mul (by norm_num)]
  have hreal : (3 : ℝ) * ((1 / 4 : ℝ) * (((2 : ℝ) ^ (-(m : ℤ))) ^ 2)) =
      (3 / 4 : ℝ) * (((2 : ℝ) ^ (-(m : ℤ))) ^ 2) := by ring
  rw [Nat.cast_ofNat, hreal]

/-- `ternaryCantorTree` is `3`-regular sparse. -/
theorem isRegularSparse_ternaryCantorTree : IsRegularSparse 3 ternaryCantorTree := by
  rw [isRegularSparse_iff]
  rintro _ ⟨m, p, rfl⟩
  rw [dyadicChildren_ternaryCantorTree_eq m p]
  let child : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun a ↦ ternaryCantorCube (m + 1) (Fin.snoc p a)
  have heq : Set.range child =
      (↑(Finset.univ.image child) : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by ext P; simp
  rw [heq, Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))

/-- At `d = 2, α = 1`, the `3`-regular `(3 / 4)`-sparse Hölder factor of `ternaryCantorTree` equals
`3 / 2 > 1`. -/
theorem ternaryCantorTree_holder_factor :
    (3 : ℝ) ^ ((1 : ℝ) / 2) * (3 / 4 : ℝ) ^ (1 - (1 : ℝ) / 2) = 3 / 2 := by
  have hexp : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by ring
  rw [hexp, Real.div_rpow (by norm_num) (by norm_num)]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4, mul_div_assoc', ← Real.rpow_add (by norm_num)]; norm_num

private lemma antichain_tsum_le_one_of_contractive
    {𝒮' : Set (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒮' : 𝒮' ⊆ standardDyadicGrid 2)
    (hcontract : ∀ R ∈ 𝒮',
      (∑' P : dyadicChildren 𝒮' R, (volume P.1 / volume R) ^ (1 - (1 : ℝ) / 2)) ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Q ∈ 𝒮')
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒜_sub : 𝒜 ⊆ properDyadicSubcubes 𝒮' Q)
    (h𝒜_disj : 𝒜.PairwiseDisjoint id)
    {k_min : ℤ} (hk_min : ∀ P ∈ 𝒜, k_min ≤ dyadicScale 2 P) :
    (∑' P : 𝒜, (volume P.1 / volume Q) ^ (1 - (1 : ℝ) / 2)) ≤ 1 := by
  have hGrid := isDyadicGrid_standardDyadicGrid 2
  let θ : ℝ := 1 - (1 : ℝ) / 2
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; norm_num
  suffices hmain : ∀ M : ℕ, ∀ Q' ∈ 𝒮', ∀ 𝒜' : Set (Set (EuclideanSpace ℝ (Fin 2))),
      𝒜' ⊆ properDyadicSubcubes 𝒮' Q' → 𝒜'.PairwiseDisjoint id →
      (∀ P ∈ 𝒜', k_min ≤ dyadicScale 2 P) → (dyadicScale 2 Q' - k_min).toNat ≤ M →
      (∑' P : 𝒜', (volume P.1 / volume Q') ^ θ) ≤ 1 from
    hmain (dyadicScale 2 Q - k_min).toNat Q hQ 𝒜 h𝒜_sub h𝒜_disj hk_min le_rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro Q' hQ' 𝒜' h𝒜'_sub h𝒜'_disj hk_min' hM
    by_cases h𝒜'_ne : 𝒜'.Nonempty
    · obtain ⟨P₀, hP₀⟩ := h𝒜'_ne
      have hP₀_prop := mem_properDyadicSubcubes.mp (h𝒜'_sub hP₀)
      have hk_lt_Q' : k_min < dyadicScale 2 Q' :=
        (hk_min' P₀ hP₀).trans_lt (hGrid.dyadicScale_strictMono (h𝒮' hP₀_prop.1) (h𝒮' hQ')
          hP₀_prop.2)
      let slice : dyadicChildren 𝒮' Q' → Set (Set (EuclideanSpace ℝ (Fin 2))) :=
        fun C ↦ {P ∈ 𝒜' | P ⊆ C.1}
      let Φ : (Σ C : dyadicChildren 𝒮' Q', slice C) → 𝒜' := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      have hbij : Function.Bijective Φ := by
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨C₁, hC₁⟩, ⟨P₁, hP₁𝒜, hP₁C₁⟩⟩ ⟨⟨C₂, hC₂⟩, ⟨P₂, hP₂𝒜, hP₂C₂⟩⟩ heq
          have hP_eq : P₁ = P₂ := Subtype.ext_iff.mp heq
          subst hP_eq
          have hC_eq : C₁ = C₂ := by
            by_contra hne
            have hdisj := pairwiseDisjoint_dyadicChildren hGrid h𝒮' Q' hC₁ hC₂ hne
            obtain ⟨x, hxP⟩ := hGrid.nonempty (h𝒮' (mem_properDyadicSubcubes.mp (h𝒜'_sub hP₁𝒜)).1)
            exact Set.disjoint_left.mp hdisj (hP₁C₁ hxP) (hP₂C₂ hxP)
          subst hC_eq; rfl
        · rintro ⟨P, hP𝒜⟩
          have hP_prop := mem_properDyadicSubcubes.mp (h𝒜'_sub hP𝒜)
          obtain ⟨C, hC, hPC⟩ := exists_mem_dyadicChildren_of_ssubset hGrid h𝒮' (h𝒮' hQ')
            hP_prop.1 hP_prop.2
          exact ⟨⟨⟨C, hC⟩, ⟨P, hP𝒜, hPC⟩⟩, rfl⟩
      have hsigma_eq : (∑' P : 𝒜', (volume P.1 / volume Q') ^ θ) =
          ∑' C : dyadicChildren 𝒮' Q', ∑' P : slice C, (volume P.1 / volume Q') ^ θ := by
        rw [← (Equiv.ofBijective Φ hbij).tsum_eq, tsum_sigma']; rfl
      rw [hsigma_eq]
      refine (tsum_le_tsum fun C ↦ ?_).trans (hcontract Q' hQ')
      have hC_ch := mem_dyadicChildren.mp C.2
      have hC0 : volume C.1 ≠ 0 := (hGrid.volume_pos (h𝒮' hC_ch.1)).ne'
      have hCt : volume C.1 ≠ ∞ := hGrid.volume_ne_top (h𝒮' hC_ch.1)
      have hfactor : (∑' P : slice C, (volume P.1 / volume Q') ^ θ) =
          (∑' P : slice C, (volume P.1 / volume C.1) ^ θ) * (volume C.1 / volume Q') ^ θ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun P ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hθ_nn]
        congr 1
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [← mul_assoc (volume C.1)⁻¹, ENNReal.inv_mul_cancel hC0 hCt, one_mul]
      rw [hfactor]
      suffices hle1 : (∑' P : slice C, (volume P.1 / volume C.1) ^ θ) ≤ 1 from
        (mul_le_mul_of_nonneg_right hle1 zero_le).trans_eq (one_mul _)
      by_cases hC𝒜 : C.1 ∈ 𝒜'
      · have hslice_eq : slice C = {C.1} := by
          ext P
          simp only [slice, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          refine ⟨fun ⟨hP𝒜, hPC⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_contra hne
            exact (hGrid.nonempty (h𝒮' (mem_properDyadicSubcubes.mp (h𝒜'_sub hP𝒜)).1)).ne_empty
              ((h𝒜'_disj hP𝒜 hC𝒜 hne).eq_bot_of_le hPC)
          · subst h; exact ⟨hC𝒜, Subset.rfl⟩
        rw [hslice_eq]
        have hsingleton : (∑' P : ({C.1} : Set (Set (EuclideanSpace ℝ (Fin 2)))),
            (volume P.1 / volume C.1) ^ θ) = (volume C.1 / volume C.1) ^ θ := by
          let e : ({C.1} : Set (Set (EuclideanSpace ℝ (Fin 2)))) ≃ Unit :=
            ⟨fun _ ↦ (), fun _ ↦ ⟨C.1, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext (by simpa using h.symm),
              fun _ ↦ rfl⟩
          rw [← e.symm.tsum_eq]
          simp [e]
        rw [hsingleton, ENNReal.div_self hC0 hCt, ENNReal.one_rpow]
      · have hsub_C : slice C ⊆ properDyadicSubcubes 𝒮' C.1 := fun P ⟨hP𝒜, hPC⟩ ↦
          mem_properDyadicSubcubes.mpr
            ⟨(mem_properDyadicSubcubes.mp (h𝒜'_sub hP𝒜)).1,
              ssubset_of_subset_of_ne hPC fun h ↦ hC𝒜 (h ▸ hP𝒜)⟩
        have hCQ'_sc := hGrid.dyadicScale_strictMono (h𝒮' hC_ch.1) (h𝒮' hQ') hC_ch.2.1
        have hM_lt : (dyadicScale 2 C.1 - k_min).toNat < M := by omega
        exact ih (dyadicScale 2 C.1 - k_min).toNat hM_lt C.1 hC_ch.1 (slice C) hsub_C
          (h𝒜'_disj.subset fun _ h ↦ h.1) (fun P h ↦ hk_min' P h.1) le_rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp h𝒜'_ne]; simp

private lemma ncard_ternary_descendants_eq (k L : ℕ) (r : Fin k → Fin 3) :
    ({q : Fin (k + L) → Fin 3 | ternaryCantorCube (k + L) q ⊆ ternaryCantorCube k r}).ncard =
      3 ^ L := by
  induction L with
  | zero =>
    have heq : {q : Fin (k + 0) → Fin 3 |
        ternaryCantorCube (k + 0) q ⊆ ternaryCantorCube k r} = {r} := by
      ext q; simp [ternaryCantorCube_same_level_subset_iff]
    rw [heq, Set.ncard_singleton, pow_zero]
  | succ L ih =>
    let S_L : Set (Fin (k + L) → Fin 3) :=
      {q | ternaryCantorCube (k + L) q ⊆ ternaryCantorCube k r}
    let S_succ : Set (Fin (k + (L + 1)) → Fin 3) :=
      {q | ternaryCantorCube (k + (L + 1)) q ⊆ ternaryCantorCube k r}
    let φ : (Fin (k + L) → Fin 3) × Fin 3 → (Fin (k + (L + 1)) → Fin 3) :=
      fun pa ↦ Fin.snoc pa.1 pa.2
    have hφ_inj : Function.Injective φ := fun ⟨p₁, a₁⟩ ⟨p₂, a₂⟩ heq ↦ Prod.ext
      (by simpa [φ] using congrArg Fin.init heq)
      (by have hl := congrFun heq (Fin.last (k + L)); simpa [φ, Fin.snoc_last] using hl)
    have himg : φ '' (S_L ×ˢ Set.univ) = S_succ := by
      ext q
      simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists, φ, S_L, S_succ,
        Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, a, hp, hq⟩
        rw [← hq]
        exact (ternaryCantorCube_snoc_subset_iff (Nat.le_add_right k L) r p a).mpr hp
      · intro hq
        refine ⟨Fin.init q, q (Fin.last (k + L)), ?_, Fin.snoc_init_self q⟩
        have hq' := hq; rw [← Fin.snoc_init_self q] at hq'
        exact (ternaryCantorCube_snoc_subset_iff (Nat.le_add_right k L) r _ _).mp hq'
    rw [show ({q : Fin (k + (L + 1)) → Fin 3 |
        ternaryCantorCube (k + (L + 1)) q ⊆ ternaryCantorCube k r}) = S_succ from rfl,
      ← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, ih, pow_succ]

private lemma ncard_ternary_subcubes_level_le
    {𝒮' : Set (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒮' : 𝒮' ⊆ standardDyadicGrid 2)
    (hcontract : ∀ R ∈ 𝒮',
      (∑' P : dyadicChildren 𝒮' R, (volume P.1 / volume R) ^ (1 - (1 : ℝ) / 2)) ≤ 1)
    {k : ℕ} {r : Fin k → Fin 3} (hR : ternaryCantorCube k r ∈ 𝒮') {n : ℕ} (hkn : k ≤ n) :
    (({p : Fin n → Fin 3 |
      ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ ternaryCantorCube k r}.ncard : ℝ) *
        (1 / 3 : ℝ) ^ n) ≤ (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (n - k) := by
  classical
  let S : Finset (Fin n → Fin 3) := Finset.univ.filter fun p ↦
    ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ ternaryCantorCube k r
  have hncard : ({p : Fin n → Fin 3 |
      ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ ternaryCantorCube k r}).ncard =
      S.card := by
    rw [show ({p : Fin n → Fin 3 |
      ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ ternaryCantorCube k r}) =
        (S : Set (Fin n → Fin 3)) by ext p; simp [S], Set.ncard_coe_finset]
  rw [hncard]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    have hsub : S ⊆ {r} := fun p hp ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_singleton.mpr (ternaryCantorCube_same_level_subset_iff.mp hp.2)
    have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (one_mul _)
  · let 𝒜 : Set (Set (EuclideanSpace ℝ (Fin 2))) := ↑(S.image (ternaryCantorCube n))
    have h𝒜_sub : 𝒜 ⊆ properDyadicSubcubes 𝒮' (ternaryCantorCube k r) := by
      intro Q hQ; rw [Finset.mem_coe, Finset.mem_image] at hQ
      obtain ⟨p, hpS, rfl⟩ := hQ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
      rw [mem_properDyadicSubcubes]
      refine ⟨hpS.1, ssubset_of_subset_of_ne hpS.2 fun heq ↦ ?_⟩
      have hsc := congrArg (dyadicScale 2) heq
      simp only [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hsc
      omega
    have h𝒜_disj : 𝒜.PairwiseDisjoint id := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hQ₁ hQ₂
      obtain ⟨p₁, _, rfl⟩ := hQ₁; obtain ⟨p₂, _, rfl⟩ := hQ₂
      exact disjoint_ternaryCantorCube_of_ne fun hp ↦ hne (congrArg (ternaryCantorCube n) hp)
    have h𝒜_bdd : ∀ P ∈ 𝒜, (-(n : ℤ)) ≤ dyadicScale 2 P := fun P hP ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hP; obtain ⟨p, _, rfl⟩ := hP
      simp [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)]
    have htsum_le := antichain_tsum_le_one_of_contractive h𝒮' hcontract hR h𝒜_sub h𝒜_disj h𝒜_bdd
    have hfin_sum : (∑ _p ∈ S, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n - k))) =
        ∑' P : 𝒜, (volume P.1 / volume (ternaryCantorCube k r)) ^ (1 - (1 : ℝ) / 2) := by
      rw [tsum_fintype]
      have hcoe : (∑ P : 𝒜,
          (volume P.1 / volume (ternaryCantorCube k r)) ^ (1 - (1 : ℝ) / 2)) =
          ∑ P ∈ S.image (ternaryCantorCube n),
            (volume P / volume (ternaryCantorCube k r)) ^ (1 - (1 : ℝ) / 2) :=
        Finset.sum_coe_sort (S.image (ternaryCantorCube n))
          (fun P ↦ (volume P / volume (ternaryCantorCube k r)) ^ (1 - (1 : ℝ) / 2))
      rw [hcoe, Finset.sum_image fun p₁ _ p₂ _ h ↦ ternaryCantorCube_injective h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ternaryCantorCube_def, ternaryCantorCube_def, volume_div_standardDyadicCube_two_rpow]
      congr 1
      have hdiff : (-(n : ℤ)) - (-(k : ℤ)) = -((n - k : ℕ) : ℤ) := by omega
      rw [hdiff, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    have hcard_half : (S.card : ℝ) * (1 / 2 : ℝ) ^ (n - k) ≤ 1 := by
      rw [← hfin_sum, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)] at htsum_le
      exact ENNReal.ofReal_le_one.mp htsum_le
    have hsplit_13 : (1 / 3 : ℝ) ^ n =
        (1 / 2 : ℝ) ^ (n - k) * ((1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (n - k)) := by
      have hn : n = k + (n - k) := (Nat.add_sub_of_le hlt.le).symm
      conv_lhs => rw [hn, pow_add]
      rw [show (1 / 3 : ℝ) ^ (n - k) = (1 / 2 : ℝ) ^ (n - k) * (2 / 3 : ℝ) ^ (n - k) by
        rw [← mul_pow]; norm_num]
      ring
    rw [hsplit_13, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcard_half (by positivity)).trans_eq (one_mul _)

private lemma sum_ternary_weight_le_three_of_contractive
    {𝒮' : Set (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒮' : 𝒮' ⊆ ternaryCantorTree)
    (hcontract : ∀ R ∈ 𝒮',
      (∑' P : dyadicChildren 𝒮' R, (volume P.1 / volume R) ^ (1 - (1 : ℝ) / 2)) ≤ 1)
    (D : ℕ) :
    (∑ n ∈ Finset.range (D + 1),
      ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮'}.ncard : ℝ) * (1 / 3 : ℝ) ^ n) ≤ 3 := by
  classical
  have hGrid := isDyadicGrid_standardDyadicGrid 2
  have h𝒮'_grid : 𝒮' ⊆ standardDyadicGrid 2 := h𝒮'.trans ternaryCantorTree_subset_standardDyadicGrid
  let ℬ : Set (Set (EuclideanSpace ℝ (Fin 2))) := {Q ∈ 𝒮' | (-(D : ℤ)) ≤ dyadicScale 2 Q}
  have hℬ_sub_grid : ℬ ⊆ standardDyadicGrid 2 := fun _ h ↦ h𝒮'_grid h.1
  have hℬ_fin : ℬ.Finite := by
    let U : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
      (Finset.range (D + 1)).biUnion fun n ↦ Finset.univ.image (ternaryCantorCube n)
    refine U.finite_toSet.subset fun Q ⟨hQ𝒮', hQsc⟩ ↦ ?_
    obtain ⟨n, p, rfl⟩ := h𝒮' hQ𝒮'
    simp only [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)] at hQsc
    have hnD : n < D + 1 := by omega
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_range.mpr hnD, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
  have hM_fin : (maximalCubes ℬ).Finite := hℬ_fin.subset (maximalCubes_subset ℬ)
  let M : Finset (Set (EuclideanSpace ℝ (Fin 2))) := hM_fin.toFinset
  have hB : ∀ R ∈ ℬ, dyadicScale 2 R ≤ 0 := fun R hR ↦ by
    obtain ⟨n, p, rfl⟩ := h𝒮' hR.1
    simp [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)]
  have hcover : ∀ n ∈ Finset.range (D + 1), ∀ p : Fin n → Fin 3,
      ternaryCantorCube n p ∈ 𝒮' → ∃ R ∈ M, ternaryCantorCube n p ⊆ R := by
    intro n hn p hp𝒮'
    have hnD : n ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hmemℬ : ternaryCantorCube n p ∈ ℬ := ⟨hp𝒮', by
      simp only [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)]; omega⟩
    obtain ⟨R, hRmax, hsub⟩ := exists_mem_maximalCubes_of_scale_le hGrid hℬ_sub_grid hB hmemℬ
    exact ⟨R, hM_fin.mem_toFinset.mpr hRmax, hsub⟩
  have hstep1 : (∑ n ∈ Finset.range (D + 1),
      ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮'}.ncard : ℝ) * (1 / 3 : ℝ) ^ n) ≤
      ∑ R ∈ M, ∑ n ∈ Finset.range (D + 1),
        ({p : Fin n → Fin 3 |
          ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
            (1 / 3 : ℝ) ^ n := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hset_le : ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮'}).ncard ≤
        ∑ R ∈ M, ({p : Fin n → Fin 3 |
          ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}).ncard := by
      let f : Set (EuclideanSpace ℝ (Fin 2)) → Finset (Fin n → Fin 3) := fun R ↦
        Finset.univ.filter fun p ↦ ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R
      have hsub_fin : Finset.univ.filter (fun p : Fin n → Fin 3 ↦ ternaryCantorCube n p ∈ 𝒮') ⊆
          M.biUnion f := fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨R, hRM, hsub⟩ := hcover n hn p hp
        exact Finset.mem_biUnion.mpr ⟨R, hRM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hsub⟩⟩
      have hcard_le := (Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le
      have hL : (Finset.univ.filter (fun p : Fin n → Fin 3 ↦ ternaryCantorCube n p ∈ 𝒮')).card =
          ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮'}).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
      have hR : ∑ R ∈ M, (f R).card = ∑ R ∈ M, ({p : Fin n → Fin 3 |
          ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}).ncard :=
        Finset.sum_congr rfl fun R _ ↦ by
          rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [f]
      exact hL ▸ hR ▸ hcard_le
    exact_mod_cast hset_le
  let depthOf : Set (EuclideanSpace ℝ (Fin 2)) → ℕ := fun R ↦ (-dyadicScale 2 R).toNat
  have hR_form : ∀ R ∈ M, ∃ k : ℕ, ∃ r : Fin k → Fin 3,
      k = depthOf R ∧ k ≤ D ∧ R = ternaryCantorCube k r := fun R hRM ↦ by
    have hRℬ : R ∈ ℬ := maximalCubes_subset ℬ (hM_fin.mem_toFinset.mp hRM)
    obtain ⟨k, r, rfl⟩ := h𝒮' hRℬ.1
    have hsc : dyadicScale 2 (ternaryCantorCube k r) = -(k : ℤ) := by
      simp [ternaryCantorCube_def, dyadicScale_standardDyadicCube (by decide : 1 ≤ 2)]
    have hk_eq : depthOf (ternaryCantorCube k r) = k := by simp [depthOf, hsc]
    have hkD : k ≤ D := by have h := hRℬ.2; rw [hsc] at h; omega
    exact ⟨k, r, hk_eq.symm, hkD, rfl⟩
  have hstep2 : ∀ R ∈ M,
      (∑ n ∈ Finset.range (D + 1),
        ({p : Fin n → Fin 3 |
          ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
            (1 / 3 : ℝ) ^ n) ≤ 3 * (1 / 3 : ℝ) ^ depthOf R := by
    intro R hRM
    have hR𝒮' : R ∈ 𝒮' := (maximalCubes_subset ℬ (hM_fin.mem_toFinset.mp hRM)).1
    obtain ⟨k, r, hk_eq, hkD, hReq⟩ := hR_form R hRM
    have hsplit_range : (∑ n ∈ Finset.range (D + 1),
        ({p : Fin n → Fin 3 |
          ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
            (1 / 3 : ℝ) ^ n) ≤
        ∑ j ∈ Finset.range (D + 1 - k), (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ j := by
      have hk_le : k ≤ D + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hk_le]
      have hzero : (∑ n ∈ Finset.range k,
          ({p : Fin n → Fin 3 |
            ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
              (1 / 3 : ℝ) ^ n) = 0 := Finset.sum_eq_zero fun n hn ↦ by
        have hn_lt : n < k := Finset.mem_range.mp hn
        have hemp : {p : Fin n → Fin 3 |
            ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun p ⟨_, hsub⟩ ↦ by
            rw [hReq] at hsub
            exact absurd (le_of_ternaryCantorCube_subset hsub) (not_le.mpr hn_lt)
        simp [hemp]
      rw [hzero, zero_add]
      have hsum_bij : (∑ n ∈ Finset.Ico k (D + 1),
          ({p : Fin n → Fin 3 |
            ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
              (1 / 3 : ℝ) ^ n) =
          ∑ j ∈ Finset.range (D + 1 - k),
            ({p : Fin (k + j) → Fin 3 |
              ternaryCantorCube (k + j) p ∈ 𝒮' ∧ ternaryCantorCube (k + j) p ⊆ R}.ncard : ℝ) *
                (1 / 3 : ℝ) ^ (k + j) := by
        refine Finset.sum_bij (fun n hn ↦ n - k) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_Ico] at ha₁ ha₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨k + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right k j, ?_⟩, Nat.add_sub_cancel_left k j⟩
          have : k + j < k + (D + 1 - k) := Nat.add_lt_add_left hj k
          omega
        · intro n hn
          rw [Finset.mem_Ico] at hn
          have hadd : k + (n - k) = n := Nat.add_sub_of_le hn.1
          generalize k + (n - k) = m at *
          subst hadd
          rfl
      rw [hsum_bij]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlev := ncard_ternary_subcubes_level_le h𝒮'_grid hcontract
        (hReq ▸ hR𝒮') (Nat.le_add_right k j)
      simpa [hReq, Nat.add_sub_cancel_left] using hlev
    rw [← hk_eq]
    refine hsplit_range.trans ?_
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (D + 1 - k) := by positivity
    have hgeom_le : ((2 / 3 : ℝ) ^ (D + 1 - k) - 1) / ((2 / 3 : ℝ) - 1) ≤ 3 := by
      rw [show ((2 / 3 : ℝ) ^ (D + 1 - k) - 1) / ((2 / 3 : ℝ) - 1) =
          3 * (1 - (2 / 3 : ℝ) ^ (D + 1 - k)) by ring]; linarith
    have hk_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
    nlinarith
  have hstep3 : (∑ R ∈ M, (1 / 3 : ℝ) ^ depthOf R) ≤ 1 := by
    have hleaf : ∀ R ∈ M, (1 / 3 : ℝ) ^ depthOf R =
        ({q : Fin D → Fin 3 | ternaryCantorCube D q ⊆ R}.ncard : ℝ) * (1 / 3 : ℝ) ^ D :=
      fun R hRM ↦ by
        obtain ⟨k, r, hk_eq, hkD, hReq⟩ := hR_form R hRM
        have hD : D = k + (D - k) := (Nat.add_sub_of_le hkD).symm
        rw [← hk_eq, hReq]
        have hcard : ({q : Fin D → Fin 3 |
            ternaryCantorCube D q ⊆ ternaryCantorCube k r}).ncard = 3 ^ (D - k) := by
          conv_lhs => rw [hD]
          exact ncard_ternary_descendants_eq k (D - k) r
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
        calc (1 / 3 : ℝ) ^ k
          _ = (1 / 3 : ℝ) ^ k * ((3 : ℝ) ^ (D - k) * (1 / 3 : ℝ) ^ (D - k)) := by
              rw [← mul_pow]; norm_num
          _ = (3 : ℝ) ^ (D - k) * ((1 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (D - k)) := by ring
          _ = (3 : ℝ) ^ (D - k) * (1 / 3 : ℝ) ^ D := by rw [← pow_add, ← hD]
    rw [Finset.sum_congr rfl hleaf, ← Finset.sum_mul]
    have hdisj_M : (M : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id := by
      have hsub_max : (M : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ maximalCubes ℬ :=
        fun _ h ↦ hM_fin.mem_toFinset.mp h
      exact (pairwiseDisjoint_maximalCubes hGrid hℬ_sub_grid).subset hsub_max
    let g : Set (EuclideanSpace ℝ (Fin 2)) → Finset (Fin D → Fin 3) :=
      fun R ↦ Finset.univ.filter fun q ↦ ternaryCantorCube D q ⊆ R
    have hdisj_sets : (M : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint g :=
      fun R₁ hR₁ R₂ hR₂ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        obtain ⟨x, hx⟩ := hGrid.nonempty (standardDyadicCube_mem_standardDyadicGrid 2 _ _)
        exact Set.disjoint_left.mp (hdisj_M hR₁ hR₂ hne) (hq₁ hx) (hq₂ hx)
    have hsum_card : (∑ R ∈ M, {q : Fin D → Fin 3 | ternaryCantorCube D q ⊆ R}.ncard) ≤
        3 ^ D := by
      have hcard_eq : (∑ R ∈ M, {q : Fin D → Fin 3 | ternaryCantorCube D q ⊆ R}.ncard) =
          (M.biUnion g).card := by
        rw [Finset.card_biUnion hdisj_sets]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [g]
      rw [hcard_eq]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    have hsum_real : (∑ R ∈ M, ({q : Fin D → Fin 3 | ternaryCantorCube D q ⊆ R}.ncard : ℝ)) ≤
        (3 : ℝ) ^ D := by exact_mod_cast hsum_card
    calc (∑ R ∈ M, ({q : Fin D → Fin 3 | ternaryCantorCube D q ⊆ R}.ncard : ℝ)) * (1 / 3 : ℝ) ^ D
      _ ≤ (3 : ℝ) ^ D * (1 / 3 : ℝ) ^ D := mul_le_mul_of_nonneg_right hsum_real (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc (∑ n ∈ Finset.range (D + 1),
        ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮'}.ncard : ℝ) * (1 / 3 : ℝ) ^ n)
    _ ≤ ∑ R ∈ M, ∑ n ∈ Finset.range (D + 1),
          ({p : Fin n → Fin 3 |
            ternaryCantorCube n p ∈ 𝒮' ∧ ternaryCantorCube n p ⊆ R}.ncard : ℝ) *
              (1 / 3 : ℝ) ^ n := hstep1
    _ ≤ ∑ R ∈ M, 3 * (1 / 3 : ℝ) ^ depthOf R := Finset.sum_le_sum hstep2
    _ = 3 * ∑ R ∈ M, (1 / 3 : ℝ) ^ depthOf R := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * 1 := by linarith
    _ = 3 := mul_one 3

/-- The ternary Cantor tree `ternaryCantorTree` admits *no* finite decomposition
`ternaryCantorTree = ⋃ j : Fin m, 𝒮_fin j` for which every `R ∈ 𝒮_fin j` satisfies the contractive
immediate-child bound `∑' P : dyadicChildren (𝒮_fin j) R, (|P| / |R|) ^ (1 - 1 / 2) ≤ 1`. -/
theorem errata_cantor_ternary_no_finite_contractive_split :
    ¬ ∃ (m : ℕ) (𝒮_fin : Fin m → Set (Set (EuclideanSpace ℝ (Fin 2)))),
      ternaryCantorTree = (⋃ j : Fin m, 𝒮_fin j) ∧
        ∀ (j : Fin m), ∀ R ∈ 𝒮_fin j,
          (∑' P : dyadicChildren (𝒮_fin j) R,
            (volume P.1 / volume R) ^ (1 - (1 : ℝ) / 2)) ≤ 1 := by
  classical
  rintro ⟨m, 𝒮_fin, hunion, hcontract⟩
  let D : ℕ := 3 * m
  have h𝒮_sub : ∀ j : Fin m, 𝒮_fin j ⊆ ternaryCantorTree :=
    fun j ↦ (Set.subset_iUnion 𝒮_fin j).trans hunion.symm.subset
  have hcover_sum : ((D + 1 : ℕ) : ℝ) ≤
      ∑ j : Fin m, ∑ n ∈ Finset.range (D + 1),
        ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}.ncard : ℝ) * (1 / 3 : ℝ) ^ n := by
    have htotal : ((D + 1 : ℕ) : ℝ) = ∑ n ∈ Finset.range (D + 1), (1 : ℝ) := by simp
    rw [htotal, Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← Finset.sum_mul]
    let g : Fin m → Finset (Fin n → Fin 3) :=
      fun j ↦ Finset.univ.filter fun p ↦ ternaryCantorCube n p ∈ 𝒮_fin j
    have hsub_fin : (Finset.univ : Finset (Fin n → Fin 3)) ⊆ Finset.univ.biUnion g := fun p _ ↦ by
      have hmem : ternaryCantorCube n p ∈ ⋃ j : Fin m, 𝒮_fin j := hunion ▸ ⟨n, p, rfl⟩
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hmem
      exact Finset.mem_biUnion.mpr
        ⟨j₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hcard_le : 3 ^ n ≤
        ∑ j : Fin m, ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}).ncard := by
      have h0 := (Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le
      have hL : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by simp
      have hR : ∑ j : Fin m, (g j).card =
          ∑ j : Fin m, ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}).ncard :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [g]
      exact hL ▸ hR ▸ h0
    have hreal : (3 : ℝ) ^ n ≤
        ∑ j : Fin m, ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}.ncard : ℝ) := by
      exact_mod_cast hcard_le
    calc (1 : ℝ) = (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ (∑ j : Fin m, ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}.ncard : ℝ)) *
            (1 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_right hreal (by positivity)
  have hub : (∑ j : Fin m, ∑ n ∈ Finset.range (D + 1),
      ({p : Fin n → Fin 3 | ternaryCantorCube n p ∈ 𝒮_fin j}.ncard : ℝ) * (1 / 3 : ℝ) ^ n) ≤
      3 * (m : ℝ) := by
    refine (Finset.sum_le_sum fun j _ ↦
      sum_ternary_weight_le_three_of_contractive (h𝒮_sub j) (hcontract j) D).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hcontra : ((3 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := hcover_sum.trans hub
  push_cast at hcontra
  linarith

/-- Corollary: `ternaryCantorTree` admits *no* finite decomposition
`ternaryCantorTree = ⋃ j : Fin m, 𝒮_fin j` into `N_fin j`-regular, `Λ_fin j`-sparse subfamilies in
`standardDyadicGrid 2` satisfying `(N_fin j) ^ (1 / 2) * (Λ_fin j) ^ (1 - 1 / 2) ≤ 1`. -/
theorem errata_cantor_ternary_no_finite_regular_sparse_split :
    ¬ ∃ (m : ℕ) (N_fin : Fin m → ℕ) (Λ_fin : Fin m → ℝ)
        (𝒮_fin : Fin m → Set (Set (EuclideanSpace ℝ (Fin 2)))),
      ternaryCantorTree = (⋃ j : Fin m, 𝒮_fin j) ∧
        (∀ j : Fin m, IsSparseCollectionWith 2 (standardDyadicGrid 2) (𝒮_fin j) (Λ_fin j)) ∧
        (∀ j : Fin m, IsRegularSparse (N_fin j) (𝒮_fin j)) ∧
        (∀ j : Fin m, (N_fin j : ℝ) ^ ((1 : ℝ) / 2) * (Λ_fin j) ^ (1 - (1 : ℝ) / 2) ≤ 1) := by
  rintro ⟨m, N_fin, Λ_fin, 𝒮_fin, hunion, hsp, hreg, hγ⟩
  refine errata_cantor_ternary_no_finite_contractive_split ⟨m, 𝒮_fin, hunion, fun j R hR ↦ ?_⟩
  have hfin : (dyadicChildren (𝒮_fin j) R).Finite :=
    (isRegularSparse_iff_finite_ncard.mp (hreg j) R hR).1
  have hbdd : ∃ k_min : ℤ, ∀ P ∈ dyadicChildren (𝒮_fin j) R, k_min ≤ dyadicScale 2 P := by
    let S := hfin.toFinset.image (dyadicScale 2)
    by_cases hSne : S.Nonempty
    · exact ⟨S.min' hSne, fun P hP ↦
        S.min'_le _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hP))⟩
    · refine ⟨0, fun P hP ↦ False.elim (hSne ?_)⟩
      exact ⟨dyadicScale 2 P, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hP)⟩
  have hle := tsum_rpow_volume_div_le_of_isRegularSparse (d := 2) (N := N_fin j)
    (α := 1) (Λ₀ := Λ_fin j) (by norm_num) (by norm_num)
    (isDyadicGrid_standardDyadicGrid 2) (hsp j) (hreg j)
    (by simpa using hγ j) hR
    (dyadicChildren_subset_properDyadicSubcubes (𝒮_fin j) R)
    (pairwiseDisjoint_dyadicChildren (isDyadicGrid_standardDyadicGrid 2) (hsp j).subset R)
    hbdd
  exact (by simpa using hle : (∑' P : dyadicChildren (𝒮_fin j) R,
    (volume P.1 / volume R) ^ (1 - (1 : ℝ) / 2)) ≤
    ENNReal.ofReal ((N_fin j : ℝ) ^ ((1 : ℝ) / 2) * (Λ_fin j) ^ (1 - (1 : ℝ) / 2))).trans
    (ENNReal.ofReal_le_one.mpr (hγ j))

/-- Non-contractive fractional benchmark: `ternaryCantorTree` in `ℝ²` at `α = 1` has
`3 ^ (1 / 2) * (3 / 4) ^ (1 - 1 / 2) = 3 / 2 > 1` (and admits no finite contractive split), yet
unconditionally satisfies `weakType_fractionalSparseOp`. -/
theorem weakType_ternaryCantorTree_dim2_benchmark {ν : ℝ} (hν : 1 ≤ ν)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ≥0∞) :
    (3 : ℝ) ^ ((1 : ℝ) / 2) * (3 / 4 : ℝ) ^ (1 - (1 : ℝ) / 2) = 3 / 2 ∧
      t * (volume.withDensity (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ‖(1 : ℝ)‖ₑ))
          {x | t < fractionalSparseOp 2 ternaryCantorTree 1 ν f x} ≤
        weakTypeConst 2 1 (3 / 4) *
          youngDoubleExpConst (fun s : ℝ ↦ s ^ 2) *
          ∫⁻ y, ‖f y‖ₑ *
            MeasureTheory.fractionalMaximalFunction volume 1
              (orliczMaximalFunction volume (fun s : ℝ ↦ s ^ 2) (fun _ ↦ 1)) y ∂volume := by
  refine ⟨ternaryCantorTree_holder_factor, ?_⟩
  exact weakType_fractionalSparseOp (by norm_num) (by norm_num)
    (isDyadicGrid_standardDyadicGrid 2) isSparseCollectionWith_ternaryCantorTree
    isRegularSparse_ternaryCantorTree hν isPaperYoungFunction_sq
    (locallyIntegrable_const 1) f t

end TernaryCantorCounterexample

end Papers.arxiv_2109_01977
