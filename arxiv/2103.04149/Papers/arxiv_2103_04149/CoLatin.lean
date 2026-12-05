module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Higham, Matthew C. Lettington,
   Karl Michael Schmidt, "Integer matrix factorisations, superalgebras and the quadratic form
   obstruction", arXiv:2103.04149, https://arxiv.org/abs/2103.04149, DOI:
   https://doi.org/10.1016/j.laa.2021.03.028. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Papers.arxiv_2103_04149.SVDecomposition
import PaperLib.Combinatorics.LatinSquare.Completion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Co-Latin Matrices and Identification with the Type V Subspace

This module formalizes co-Latin matrices, Latin symbol fibers, existence and order-`3` obstruction
of `2 × 2` Latin intercalates, the equality of the co-Latin subspace with the type `V` matrix
subspace `V_n`, the complementary decomposition of weightless matrices into weightless type `S` and
co-Latin parts, and the Wilson factor `Z_V` co-Latin benchmark example under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_04149.latinToMatrix`, `Papers.arxiv_2103_04149.latinFiber`: real
  `{1, …, n}` Latin matrices (in `S_n` with weight `(n + 1) / 2`) and symbol fibers `L^{(-1)}(k)`.
* `Papers.arxiv_2103_04149.IsCoLatin`, `Papers.arxiv_2103_04149.coLatinSubspace`: the co-Latin
  property `∑_{(p, q) ∈ L^{(-1)}(k)} M_{p, q} = 0` and its real submodule.
* `Papers.arxiv_2103_04149.not_exists_latinSquare_fin_three_topLeft_intercalate`,
  `Papers.arxiv_2103_04149.exists_latinSquare_topLeft_intercalate`,
  `Papers.arxiv_2103_04149.exists_latinSquare_intercalate_at`,
  `Papers.arxiv_2103_04149.flipIntercalate`: non-existence at `n = 3`, existence for all `n ≥ 2`
  with `n ≠ 3`, arbitrary-corner placement, and `2 × 2` intercalate flipping.
* `Papers.arxiv_2103_04149.mem_typeVSubspace_of_isCoLatin`,
  `Papers.arxiv_2103_04149.isCoLatin_of_mem_typeVSubspace`,
  `Papers.arxiv_2103_04149.coLatinSubspace_eq_typeVSubspace`,
  `Papers.arxiv_2103_04149.isCoLatin_iff_mem_typeVSubspace`: identification of co-Latin matrices
  with `V_n` for all `n : ℕ`.
* `Papers.arxiv_2103_04149.weightlessTypeSSubspace`,
  `Papers.arxiv_2103_04149.existsUnique_weightless_decomposition`: unique decomposition of any
  weightless `n × n` real matrix into a weightless type `S` matrix and a co-Latin matrix.
* `Papers.arxiv_2103_04149.eight_smul_svPartV_wilsonFactorZ`,
  `Papers.arxiv_2103_04149.svPartV_wilsonFactorZ_eq`,
  `Papers.arxiv_2103_04149.isCoLatin_svPartV_wilsonFactorZ`: explicit `Z_V` calculation and
  co-Latin verification for the `4 × 4` Wilson factor `Z`.

## Source correspondence

* Section 5 (``, Latin matrices in `S_n` and `L^{(-1)}(k)`): `latinToMatrix`,
  `hasConstantSumWith_latinToMatrix`, `latinToMatrix_mem_typeSSubspace`, `latinFiber`,
  `card_latinFiber`, `sum_latinFiber_eq_sum_rows`, `sum_latinFiber_eq_sum_cols`.
* Section 5 (``, complementary weightless decomposition): `IsCoLatin`,
  `coLatinSubspace`, `weightlessTypeSSubspace`, `disjoint_weightlessTypeSSubspace_coLatinSubspace`,
  `existsUnique_weightless_decomposition`.
* Section 5 (`n = 3` obstruction, ``, ``, ``):
  `not_exists_latinSquare_fin_three_topLeft_intercalate`, `exists_latinSquare_topLeft_intercalate`,
  `exists_latinSquare_intercalate_at`, `flipIntercalate`.
* Section 5 (``, ``): `mem_typeVSubspace_of_isCoLatin`,
  `isCoLatin_of_mem_typeVSubspace`, `isCoLatin_iff_mem_typeVSubspace`,
  `coLatinSubspace_eq_typeVSubspace`.
* Section 5 Example (`Z_V` co-Latin matrix): `eight_smul_svPartV_wilsonFactorZ`,
  `svPartV_wilsonFactorZ_eq`, `isCoLatin_svPartV_wilsonFactorZ`,
  `svPartV_wilsonFactorZ_mem_coLatinSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_04149

open scoped Matrix

/-! ### Latin matrices in `S_n` and symbol fibers -/

/-- The `n × n` real Latin matrix associated to `L : LatinSquare (Fin n)`, with `(i, j)`-entry
`(L i j : ℕ) + 1 ∈ {1, …, n}`. -/
def latinToMatrix {n : ℕ} (L : LatinSquare (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (((L i j : ℕ) + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `latinToMatrix`. -/
theorem latinToMatrix_def {n : ℕ} (L : LatinSquare (Fin n)) :
    latinToMatrix L = Matrix.of fun i j ↦ (((L i j : ℕ) + 1 : ℕ) : ℝ) := by rfl

/-- Evaluating `latinToMatrix L` at `(i, j)` returns `(L i j : ℝ) + 1`. -/
@[simp, grind =]
theorem latinToMatrix_apply {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    latinToMatrix L i j = ((L i j : ℕ) : ℝ) + 1 := by
  simp [latinToMatrix_def]

private theorem sum_fin_val_add_one (n : ℕ) :
    (∑ k : Fin n, (((k : ℕ) : ℝ) + 1)) = (n : ℝ) * (((n : ℝ) + 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Every `n × n` Latin matrix with entries in `{1, …, n}` has constant row and column sum
`n * ((n + 1) / 2)`, i.e., weight `(n + 1) / 2`. -/
theorem hasConstantSumWith_latinToMatrix {n : ℕ} (L : LatinSquare (Fin n)) :
    HasConstantSumWith (latinToMatrix L) (((n : ℝ) + 1) / 2) := by
  rw [hasConstantSumWith_iff]
  intro i
  refine ⟨?_, ?_⟩
  · calc
      ∑ j : Fin n, latinToMatrix L i j
        = ∑ j : Fin n, (((L.rowEquiv i j : ℕ) : ℝ) + 1) := by simp
      _ = ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) :=
          Equiv.sum_comp (L.rowEquiv i) (fun k : Fin n ↦ ((k : ℕ) : ℝ) + 1)
      _ = (n : ℝ) * (((n : ℝ) + 1) / 2) := sum_fin_val_add_one n
  · calc
      ∑ j : Fin n, latinToMatrix L j i
        = ∑ j : Fin n, (((L.colEquiv i j : ℕ) : ℝ) + 1) := by simp
      _ = ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) :=
          Equiv.sum_comp (L.colEquiv i) (fun k : Fin n ↦ ((k : ℕ) : ℝ) + 1)
      _ = (n : ℝ) * (((n : ℝ) + 1) / 2) := sum_fin_val_add_one n

/-- Every real Latin matrix is of type `S`. -/
theorem isTypeS_latinToMatrix {n : ℕ} (L : LatinSquare (Fin n)) : IsTypeS (latinToMatrix L) :=
  isTypeS_iff.mpr ⟨((n : ℝ) + 1) / 2, hasConstantSumWith_latinToMatrix L⟩

/-- Every real Latin matrix belongs to the constant-sum subspace `S_n`. -/
theorem latinToMatrix_mem_typeSSubspace {n : ℕ} (L : LatinSquare (Fin n)) :
    latinToMatrix L ∈ typeSSubspace ℝ n :=
  mem_typeSSubspace_iff.mpr (isTypeS_latinToMatrix L)

/-- For `0 < n`, the matrix weight of any `n × n` Latin matrix is `(n + 1) / 2`. -/
theorem matrixWeight_latinToMatrix {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    matrixWeight (latinToMatrix L) = ((n : ℝ) + 1) / 2 :=
  (hasConstantSumWith_latinToMatrix L).matrixWeight_eq hn

/-- The symbol fiber `L^{(-1)}(k) = {(p, q) ∈ (Fin n)^2 | L p q = k}` of a Latin square `L` at
symbol `k`. -/
def latinFiber {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ L p.1 p.2 = k)

/-- Definitional unfolding of `latinFiber`. -/
theorem latinFiber_def {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    latinFiber L k = Finset.univ.filter (fun p ↦ L p.1 p.2 = k) := by rfl

/-- A cell `p` belongs to `latinFiber L k` if and only if `L p.1 p.2 = k`. -/
@[simp, grind =]
theorem mem_latinFiber_iff {n : ℕ} {L : LatinSquare (Fin n)} {k : Fin n} {p : Fin n × Fin n} :
    p ∈ latinFiber L k ↔ L p.1 p.2 = k := by
  simp [latinFiber_def]

/-- Parametrization of `latinFiber L k` by row index `i ↦ (i, L.ldiv i k)`. -/
theorem latinFiber_eq_map_ldiv {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    latinFiber L k =
      Finset.univ.map ⟨fun i : Fin n ↦ (i, L.ldiv i k), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
  ext ⟨i, j⟩
  simp only [mem_latinFiber_iff, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨i, Prod.ext rfl (L.ldiv_eq_iff.mpr h)⟩,
    fun ⟨_, ha⟩ ↦ by cases ha; exact L.apply_ldiv i k⟩

/-- Parametrization of `latinFiber L k` by column index `j ↦ (L.rdiv k j, j)`. -/
theorem latinFiber_eq_map_rdiv {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    latinFiber L k =
      Finset.univ.map ⟨fun j : Fin n ↦ (L.rdiv k j, j), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
  ext ⟨i, j⟩
  simp only [mem_latinFiber_iff, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨j, Prod.ext (L.rdiv_eq_iff.mpr h) rfl⟩,
    fun ⟨_, ha⟩ ↦ by cases ha; exact L.apply_rdiv k j⟩

/-- Every symbol fiber `latinFiber L k` of an `n × n` Latin square has cardinality `n`. -/
@[simp]
theorem card_latinFiber {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    (latinFiber L k).card = n := by
  rw [latinFiber_eq_map_ldiv, Finset.card_map, Finset.card_fin]

/-- Summing a function over `latinFiber L k` equals summing along rows `i ↦ (i, L.ldiv i k)`. -/
theorem sum_latinFiber_eq_sum_rows {n : ℕ} {β : Type*} [AddCommMonoid β]
    (L : LatinSquare (Fin n)) (k : Fin n) (f : Fin n × Fin n → β) :
    ∑ p ∈ latinFiber L k, f p = ∑ i : Fin n, f (i, L.ldiv i k) := by
  rw [latinFiber_eq_map_ldiv, Finset.sum_map]
  rfl

/-- Summing a function over `latinFiber L k` equals summing along columns `j ↦ (L.rdiv k j, j)`. -/
theorem sum_latinFiber_eq_sum_cols {n : ℕ} {β : Type*} [AddCommMonoid β]
    (L : LatinSquare (Fin n)) (k : Fin n) (f : Fin n × Fin n → β) :
    ∑ p ∈ latinFiber L k, f p = ∑ j : Fin n, f (L.rdiv k j, j) := by
  rw [latinFiber_eq_map_rdiv, Finset.sum_map]
  rfl

/-- Summing fiber sums of `f` over all symbols `k : Fin n` recovers the sum over all cells of
`Fin n × Fin n`. -/
theorem sum_latinFiber_all {n : ℕ} {β : Type*} [AddCommMonoid β]
    (L : LatinSquare (Fin n)) (f : Fin n → Fin n → β) :
    (∑ k : Fin n, ∑ p ∈ latinFiber L k, f p.1 p.2) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  simp_rw [sum_latinFiber_eq_sum_rows]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [L.ldiv_def]
  exact Equiv.sum_comp (L.rowEquiv i).symm (f i)

/-! ### Co-Latin matrices and submodule -/

/-- A real `n × n` matrix `M` has the co-Latin property if its entries along every symbol fiber
`L^{(-1)}(k)` of every `n × n` Latin square `L` sum to `0`. -/
def IsCoLatin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (L : LatinSquare (Fin n)) (k : Fin n), ∑ p ∈ latinFiber L k, M p.1 p.2 = 0

/-- Definitional unfolding of `IsCoLatin`. -/
theorem isCoLatin_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsCoLatin M = ∀ (L : LatinSquare (Fin n)) (k : Fin n), ∑ p ∈ latinFiber L k, M p.1 p.2 = 0 := by
  rfl

/-- Characterization of `IsCoLatin M` by vanishing of all Latin symbol-fiber sums. -/
@[simp, grind =]
theorem isCoLatin_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsCoLatin M ↔ ∀ (L : LatinSquare (Fin n)) (k : Fin n), ∑ p ∈ latinFiber L k, M p.1 p.2 = 0 := by
  rfl

/-- If `M` is co-Latin, then its transpose `Mᵀ` is also co-Latin. -/
theorem IsCoLatin.transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsCoLatin M) :
    IsCoLatin Mᵀ := by
  rw [isCoLatin_iff]
  intro L k
  have h := hM L.transpose k
  rw [sum_latinFiber_eq_sum_rows]
  rw [sum_latinFiber_eq_sum_cols] at h
  have hdiv : ∀ i : Fin n, L.transpose.rdiv k i = L.ldiv i k := fun i ↦
    L.transpose.rdiv_eq_iff.mpr (by simp)
  simpa [hdiv] using h

/-- The real vector subspace of `n × n` co-Latin matrices. -/
def coLatinSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | IsCoLatin M}
  add_mem' ha hb L k := by simp [Finset.sum_add_distrib, ha L k, hb L k]
  zero_mem' _ _ := by simp
  smul_mem' c M hM L k := by simp [← Finset.mul_sum, hM L k]

/-- Definitional unfolding of `coLatinSubspace`. -/
theorem coLatinSubspace_def (n : ℕ) :
    (coLatinSubspace n : Set (Matrix (Fin n) (Fin n) ℝ)) = {M | IsCoLatin M} := by rfl

/-- Membership in `coLatinSubspace n` is equivalent to `IsCoLatin`. -/
@[simp, grind =]
theorem mem_coLatinSubspace_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ coLatinSubspace n ↔ IsCoLatin M := by rfl

/-! ### Order-`3` obstruction, existence of `2 × 2` intercalates, and intercalate flipping -/

/-- No `3 × 3` Latin square has the `2 × 2` intercalate `![![0, 1], ![1, 0]]` in its top-left
corner. -/
theorem not_exists_latinSquare_fin_three_topLeft_intercalate :
    ¬ ∃ L : LatinSquare (Fin 3), L 0 0 = 0 ∧ L 1 1 = 0 ∧ L 0 1 = 1 ∧ L 1 0 = 1 := by
  rintro ⟨L, h00, h11, h01, h10⟩
  refine not_exists_latinSquare_extending_ryserBadSubrectFinThree ⟨L, fun r hr c hc ↦ ?_⟩
  rw [ryserBadSubrectFinThree_apply]
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · rcases Finset.mem_insert.mp hc with rfl | hc'
    · simpa using h00
    · rw [Finset.mem_singleton.mp hc']
      simpa using h01
  · rw [Finset.mem_singleton.mp hr']
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simpa using h10
    · rw [Finset.mem_singleton.mp hc']
      simpa using h11

/-- For every `n ≥ 2` with `n ≠ 3`, there exists an `n × n` Latin square whose top-left `2 × 2`
subsquare has `0` on its main diagonal and `1` on its off-diagonal. -/
theorem exists_latinSquare_topLeft_intercalate {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3) :
    ∃ L : LatinSquare (Fin n),
      L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        L ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
        L ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
        L ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rcases eq_or_ne n 2 with rfl | hne2
  · exact ⟨LatinSquare.add (Fin 2), rfl, rfl, rfl, rfl⟩
  · have hn4 : 4 ≤ n := by omega
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    let R₀ : Finset (Fin n) := {i₀, i₁}
    let C₀ : Finset (Fin n) := {i₀, i₁}
    let M : Fin n → Fin n → Fin n := fun r c ↦ if r = c then i₀ else i₁
    have hSub : IsSubrectLatin R₀ C₀ M := by
      rw [isSubrectLatin_iff]
      refine ⟨fun r hr c₁ hc₁ c₂ hc₂ heq ↦ ?_, fun r₁ hr₁ r₂ hr₂ c hc heq ↦ ?_⟩
      · simp only [R₀, C₀, Finset.mem_insert, Finset.mem_singleton] at hr hc₁ hc₂
        rcases hr with rfl | rfl <;> rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
        all_goals first | rfl | (exfalso; simp [M, h01, h01.symm] at heq)
      · simp only [R₀, C₀, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂ hc
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> rcases hc with rfl | rfl
        all_goals first | rfl | (exfalso; simp [M, h01, h01.symm] at heq)
    have hCardR : R₀.card ≤ 2 := (Finset.card_insert_le i₀ {i₁}).trans (by simp)
    have hCardC : C₀.card ≤ 2 := (Finset.card_insert_le i₀ {i₁}).trans (by simp)
    have hRyser :
        ∀ x : Fin n, R₀.card + C₀.card ≤ subrectSymbolCount R₀ C₀ M x + Fintype.card (Fin n) := by
      intro x
      rw [Fintype.card_fin]
      omega
    obtain ⟨L, hL⟩ := (exists_latinSquare_extending_subrect_iff hSub).mpr hRyser
    have hi₀R : i₀ ∈ R₀ := by simp [R₀]
    have hi₁R : i₁ ∈ R₀ := by simp [R₀]
    have hi₀C : i₀ ∈ C₀ := by simp [C₀]
    have hi₁C : i₁ ∈ C₀ := by simp [C₀]
    exact ⟨L, by simpa [M] using hL i₀ hi₀R i₀ hi₀C, by simpa [M] using hL i₁ hi₁R i₁ hi₁C,
      by simpa [M, h01] using hL i₀ hi₀R i₁ hi₁C, by simpa [M, h01.symm] using hL i₁ hi₁R i₀ hi₀C⟩

private def permPair {α : Type*} [DecidableEq α] (a b x y : α) : Equiv.Perm α :=
  (Equiv.swap a x).trans (Equiv.swap (Equiv.swap a x b) y)

private theorem permPair_apply_first {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hxy : x ≠ y) : permPair a b x y a = x := by
  dsimp [permPair]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
  · intro h
    have ha : Equiv.swap a x a = x := Equiv.swap_apply_left a x
    exact hab ((Equiv.swap a x).injective (ha.trans h))
  · exact hxy

private theorem permPair_apply_second {α : Type*} [DecidableEq α] (a b x y : α) :
    permPair a b x y b = y := by
  dsimp [permPair]
  exact Equiv.swap_apply_left _ y

/-- For every `n ≥ 2` with `n ≠ 3` and any distinct rows `i ≠ k` and distinct columns `j ≠ l`,
there exists an `n × n` Latin square `L` with `L i j = L k l = 0` and `L i l = L k j = 1`. -/
theorem exists_latinSquare_intercalate_at {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3)
    {i k j l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) :
    ∃ L : LatinSquare (Fin n),
      L i j = ⟨0, by omega⟩ ∧
        L k l = ⟨0, by omega⟩ ∧
        L i l = ⟨1, by omega⟩ ∧
        L k j = ⟨1, by omega⟩ := by
  obtain ⟨L₀, h00, h11, h01, h10⟩ := exists_latinSquare_topLeft_intercalate hn hne3
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let σR : Equiv.Perm (Fin n) := permPair i₀ i₁ i k
  let σC : Equiv.Perm (Fin n) := permPair i₀ i₁ j l
  have hσR₀ : σR.symm i = i₀ := σR.symm_apply_eq.mpr (permPair_apply_first h01_ne hik).symm
  have hσR₁ : σR.symm k = i₁ := σR.symm_apply_eq.mpr (permPair_apply_second i₀ i₁ i k).symm
  have hσC₀ : σC.symm j = i₀ := σC.symm_apply_eq.mpr (permPair_apply_first h01_ne hjl).symm
  have hσC₁ : σC.symm l = i₁ := σC.symm_apply_eq.mpr (permPair_apply_second i₀ i₁ j l).symm
  refine ⟨L₀.isotopicMap σR σC (Equiv.refl (Fin n)), ?_, ?_, ?_, ?_⟩
  · simpa [hσR₀, hσC₀] using h00
  · simpa [hσR₁, hσC₁] using h11
  · simpa [hσR₀, hσC₁] using h01
  · simpa [hσR₁, hσC₀] using h10

/-- Flipping a `2 × 2` intercalate `(i, j), (k, l) ↔ (i, l), (k, j)` in a Latin square `L`
satisfying `L i j = L k l` and `L i l = L k j` produces another valid Latin square. -/
def flipIntercalate {n : ℕ} (L : LatinSquare (Fin n)) (i k j l : Fin n)
    (h₁ : L i j = L k l) (h₂ : L i l = L k j) : LatinSquare (Fin n) where
  toFun r c := if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c
  row_bijective r := by
    by_cases hr : r = i ∨ r = k
    · have hfun :
          (fun c ↦ if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c) =
            L r ∘ Equiv.swap j l := by
        ext c
        simp [hr]
      rw [hfun]
      exact (L.row_bijective r).comp (Equiv.swap j l).bijective
    · have hfun :
          (fun c ↦ if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c) = L r := by
        ext c
        simp [hr]
      rw [hfun]
      exact L.row_bijective r
  col_bijective c := by
    by_cases hc : c = j ∨ c = l
    · have hfun :
          (fun r ↦ if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c) =
            (fun r ↦ L r c) ∘ Equiv.swap i k := by
        ext r
        dsimp only [Function.comp_apply]
        rcases hc with rfl | rfl
        · by_cases hri : r = i
          · subst hri
            simp [h₂]
          · by_cases hrk : r = k
            · subst hrk
              simp [h₁]
            · simp [hri, hrk, Equiv.swap_apply_of_ne_of_ne hri hrk]
        · by_cases hri : r = i
          · subst hri
            simp [h₁]
          · by_cases hrk : r = k
            · subst hrk
              simp [h₂]
            · simp [hri, hrk, Equiv.swap_apply_of_ne_of_ne hri hrk]
      rw [hfun]
      exact (L.col_bijective c).comp (Equiv.swap i k).bijective
    · push Not at hc
      have hfun :
          (fun r ↦ if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c) = fun r ↦ L r c := by
        ext r
        rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, ite_id]
      rw [hfun]
      exact L.col_bijective c

/-- Definitional unfolding of `flipIntercalate`. -/
theorem flipIntercalate_def {n : ℕ} (L : LatinSquare (Fin n)) (i k j l : Fin n)
    (h₁ : L i j = L k l) (h₂ : L i l = L k j) :
    (flipIntercalate L i k j l h₁ h₂ : Fin n → Fin n → Fin n) =
      fun r c ↦ if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c := by rfl

/-- Evaluating `flipIntercalate L i k j l h₁ h₂` at `(r, c)`. -/
@[simp, grind =]
theorem flipIntercalate_apply {n : ℕ} (L : LatinSquare (Fin n)) (i k j l : Fin n)
    (h₁ : L i j = L k l) (h₂ : L i l = L k j) (r c : Fin n) :
    flipIntercalate L i k j l h₁ h₂ r c =
      if r = i ∨ r = k then L r (Equiv.swap j l c) else L r c := by rfl

/-! ### Identification of co-Latin matrices with `V_n` and weightless decomposition -/

private def cyclicLatinSquare : (n : ℕ) → LatinSquare (Fin n)
  | 0 => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | m + 1 => LatinSquare.add (Fin (m + 1))

/-- Every co-Latin matrix has total entry sum `0`. -/
theorem sum_entries_eq_zero_of_isCoLatin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsCoLatin M) : ∑ i : Fin n, ∑ j : Fin n, M i j = 0 := by
  rw [← sum_latinFiber_all (cyclicLatinSquare n) M]
  simp [isCoLatin_iff.mp hM (cyclicLatinSquare n)]

private theorem sum_latinFiber_erase_pair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (L : LatinSquare (Fin n)) {s : Fin n} {p q : Fin n × Fin n}
    (hpq : p ≠ q) (hp : L p.1 p.2 = s) (hq : L q.1 q.2 = s) :
    ∑ x ∈ latinFiber L s, M x.1 x.2 =
      M p.1 p.2 + M q.1 q.2 + ∑ x ∈ latinFiber L s \ {p, q}, M x.1 x.2 := by
  have hp_mem : p ∈ latinFiber L s := mem_latinFiber_iff.mpr hp
  have hq_mem : q ∈ latinFiber L s := mem_latinFiber_iff.mpr hq
  have hp_notMem : p ∉ insert q (latinFiber L s \ {p, q}) := by simp [hpq]
  have hq_notMem : q ∉ latinFiber L s \ {p, q} := by simp
  have hset : latinFiber L s = insert p (insert q (latinFiber L s \ {p, q})) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxp : x = p
      · exact Or.inl hxp
      · by_cases hxq : x = q
        · exact Or.inr (Or.inl hxq)
        · exact Or.inr (Or.inr ⟨hx, not_or.mpr ⟨hxp, hxq⟩⟩)
    · rintro (rfl | rfl | ⟨hx, _⟩)
      · exact hp_mem
      · exact hq_mem
      · exact hx
  conv_lhs => rw [hset]
  rw [Finset.sum_insert hp_notMem, Finset.sum_insert hq_notMem, add_assoc]

private theorem vertexCrossSum_of_isCoLatin_ne_three {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsCoLatin M)
    {i k j l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) :
    M i j + M k l = M i l + M k j := by
  obtain ⟨L, hij, hkl, hil, hkj⟩ := exists_latinSquare_intercalate_at hn hne3 hik hjl
  let s₀ : Fin n := ⟨0, by omega⟩
  let s₁ : Fin n := ⟨1, by omega⟩
  change L i j = s₀ at hij
  change L k l = s₀ at hkl
  change L i l = s₁ at hil
  change L k j = s₁ at hkj
  have hs01 : s₀ ≠ s₁ := by simp [s₀, s₁]
  let L' : LatinSquare (Fin n) :=
    flipIntercalate L i k j l (hij.trans hkl.symm) (hil.trans hkj.symm)
  have hL'_il : L' i l = s₀ := by simpa [L'] using hij
  have hL'_kj : L' k j = s₀ := by simpa [L'] using hkl
  have hL'_ij : L' i j = s₁ := by simpa [L'] using hil
  have hL'_kl : L' k l = s₁ := by simpa [L'] using hkj
  have hsdiff :
      latinFiber L s₀ \ {(i, j), (k, l)} = latinFiber L' s₀ \ {(i, l), (k, j)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_sdiff, mem_latinFiber_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    by_cases hrc : (r = i ∨ r = k) ∧ (c = j ∨ c = l)
    · rcases hrc with ⟨ rfl | rfl, rfl | rfl ⟩
      · simp [hL'_ij, hs01.symm]
      · simp [hil, hs01.symm]
      · simp [hkj, hs01.symm]
      · simp [hL'_kl, hs01.symm]
    · have heq : L' r c = L r c := by
        dsimp [L']
        by_cases hr : r = i ∨ r = k
        · have hc : ¬ (c = j ∨ c = l) := fun hc ↦ hrc ⟨hr, hc⟩
          push Not at hc
          simp [hr, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
        · simp [hr]
      have hne1 : ¬ ((r = i ∧ c = j) ∨ (r = k ∧ c = l)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hrc (by simp)
      have hne2 : ¬ ((r = i ∧ c = l) ∨ (r = k ∧ c = j)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hrc (by simp)
      simp [heq, hne1, hne2]
  have hpq1 : ((i, j) : Fin n × Fin n) ≠ (k, l) := fun h ↦ hik (congrArg Prod.fst h)
  have hpq2 : ((i, l) : Fin n × Fin n) ≠ (k, j) := fun h ↦ hik (congrArg Prod.fst h)
  have hsum1 := sum_latinFiber_erase_pair (M := M) L hpq1 hij hkl
  have hsum2 := sum_latinFiber_erase_pair (M := M) L' hpq2 hL'_il hL'_kj
  rw [isCoLatin_iff.mp hM L s₀] at hsum1
  rw [isCoLatin_iff.mp hM L' s₀, ← hsdiff] at hsum2
  linarith

private theorem vertexCrossSum_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsCoLatin M)
    (i j k l : Fin 3) : M i j + M k l = M i l + M k j := by
  let L₁ : LatinSquare (Fin 3) := LatinSquare.add (Fin 3)
  let L₂ : LatinSquare (Fin 3) := LatinSquare.sub (Fin 3)
  have hrow : ∀ (L : LatinSquare (Fin 3)) (s : Fin 3),
      M 0 (L.ldiv 0 s) + M 1 (L.ldiv 1 s) + M 2 (L.ldiv 2 s) = 0 := by
    intro L s
    have hs := isCoLatin_iff.mp hM L s
    rw [sum_latinFiber_eq_sum_rows, Fin.sum_univ_three] at hs
    exact hs
  have hdiv : ∀ (L : LatinSquare (Fin 3)) (r s c : Fin 3), L r c = s → L.ldiv r s = c :=
    fun L _ _ _ h ↦ L.ldiv_eq_iff.mpr h
  have hadd0 : M 0 0 + M 1 2 + M 2 1 = 0 := by
    simpa [hdiv L₁ 0 0 0 (by decide), hdiv L₁ 1 0 2 (by decide), hdiv L₁ 2 0 1 (by decide)] using
      hrow L₁ 0
  have hadd1 : M 0 1 + M 1 0 + M 2 2 = 0 := by
    simpa [hdiv L₁ 0 1 1 (by decide), hdiv L₁ 1 1 0 (by decide), hdiv L₁ 2 1 2 (by decide)] using
      hrow L₁ 1
  have hadd2 : M 0 2 + M 1 1 + M 2 0 = 0 := by
    simpa [hdiv L₁ 0 2 2 (by decide), hdiv L₁ 1 2 1 (by decide), hdiv L₁ 2 2 0 (by decide)] using
      hrow L₁ 2
  have hsub0 : M 0 0 + M 1 1 + M 2 2 = 0 := by
    simpa [hdiv L₂ 0 0 0 (by decide), hdiv L₂ 1 0 1 (by decide), hdiv L₂ 2 0 2 (by decide)] using
      hrow L₂ 0
  have hsub1 : M 0 2 + M 1 0 + M 2 1 = 0 := by
    simpa [hdiv L₂ 0 1 2 (by decide), hdiv L₂ 1 1 0 (by decide), hdiv L₂ 2 1 1 (by decide)] using
      hrow L₂ 1
  have hsub2 : M 0 1 + M 1 2 + M 2 0 = 0 := by
    simpa [hdiv L₂ 0 2 1 (by decide), hdiv L₂ 1 2 2 (by decide), hdiv L₂ 2 2 0 (by decide)] using
      hrow L₂ 2
  have hentry : ∀ r c : Fin 3, M r c = M r 0 + M 0 c - M 0 0 := by
    intro r c
    fin_cases r <;> fin_cases c <;> dsimp <;> linarith
  rw [hentry i j, hentry k l, hentry i l, hentry k j]
  ring

/-- Every `n × n` co-Latin matrix belongs to the type `V` subspace `V_n`. -/
theorem mem_typeVSubspace_of_isCoLatin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsCoLatin M) : M ∈ typeVSubspace ℝ n := by
  rw [mem_typeVSubspace_iff, isTypeV_iff, hasVertexCrossSum_iff]
  refine ⟨fun i j k l ↦ ?_, sum_entries_eq_zero_of_isCoLatin hM⟩
  by_cases hik : i = k
  · subst hik
    exact add_comm _ _
  · by_cases hjl : j = l
    · subst hjl
      rfl
    · have hn2 : 2 ≤ n := by
        have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
        omega
      rcases eq_or_ne n 3 with rfl | hne3
      · exact vertexCrossSum_fin_three hM i j k l
      · exact vertexCrossSum_of_isCoLatin_ne_three hn2 hne3 hM hik hjl

/-- Every matrix in the type `V` subspace `V_n` is co-Latin. -/
theorem isCoLatin_of_mem_typeVSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ typeVSubspace ℝ n) : IsCoLatin M := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_real_iff_exists_vecMulVec.mp hM
  rw [isCoLatin_iff]
  intro L k
  have hsum :
      (∑ p ∈ latinFiber L k,
          (Matrix.vecMulVec a (onesVec n ℝ) + Matrix.vecMulVec (onesVec n ℝ) b) p.1 p.2) =
        (∑ p ∈ latinFiber L k, a p.1) + ∑ p ∈ latinFiber L k, b p.2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.vecMulVec_apply]
  rw [hsum, sum_latinFiber_eq_sum_rows, sum_latinFiber_eq_sum_cols,
    mem_onesOrtho_iff_sum_eq_zero.mp ha, mem_onesOrtho_iff_sum_eq_zero.mp hb, add_zero]

/-- A real `n × n` matrix is co-Latin if and only if it belongs to `V_n`. -/
theorem isCoLatin_iff_mem_typeVSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsCoLatin M ↔ M ∈ typeVSubspace ℝ n :=
  ⟨mem_typeVSubspace_of_isCoLatin, isCoLatin_of_mem_typeVSubspace⟩

/-- A real `n × n` matrix is co-Latin if and only if it is of type `V`. -/
theorem isCoLatin_iff_isTypeV {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsCoLatin M ↔ IsTypeV M := by
  rw [isCoLatin_iff_mem_typeVSubspace, mem_typeVSubspace_iff]

/-- The space of all `n × n` co-Latin matrices is equal to `V_n`. -/
theorem coLatinSubspace_eq_typeVSubspace (n : ℕ) :
    coLatinSubspace n = typeVSubspace ℝ n := by
  ext M
  rw [mem_coLatinSubspace_iff, isCoLatin_iff_mem_typeVSubspace]

/-- For `0 < n`, the real dimension of `coLatinSubspace n` is `2 * n - 2`. -/
theorem finrank_coLatinSubspace {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (coLatinSubspace n) = 2 * n - 2 := by
  rw [coLatinSubspace_eq_typeVSubspace]
  exact finrank_typeVSubspace hn

/-- The subspace of weightless type `S` matrices `{M ∈ S_n | wt M = 0}`. -/
def weightlessTypeSSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | M ∈ typeSSubspace ℝ n ∧ matrixWeight M = 0}
  add_mem' ha hb := ⟨(typeSSubspace ℝ n).add_mem ha.1 hb.1,
    by rw [matrixWeight_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(typeSSubspace ℝ n).zero_mem, matrixWeight_zero⟩
  smul_mem' c _ hM := ⟨(typeSSubspace ℝ n).smul_mem c hM.1,
    by rw [matrixWeight_smul, hM.2, mul_zero]⟩

/-- Definitional unfolding of `weightlessTypeSSubspace`. -/
theorem weightlessTypeSSubspace_def (n : ℕ) :
    (weightlessTypeSSubspace n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {M | M ∈ typeSSubspace ℝ n ∧ matrixWeight M = 0} := by rfl

/-- Membership in `weightlessTypeSSubspace n` holds iff `M ∈ typeSSubspace ℝ n` and
`matrixWeight M = 0`. -/
@[simp, grind =]
theorem mem_weightlessTypeSSubspace_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ weightlessTypeSSubspace n ↔ M ∈ typeSSubspace ℝ n ∧ matrixWeight M = 0 := by rfl

/-- For `0 < n`, a matrix belongs to `weightlessTypeSSubspace n` if and only if every row sum and
every column sum equals `0`. -/
theorem mem_weightlessTypeSSubspace_iff_hasConstantSumWith_zero {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ weightlessTypeSSubspace n ↔ HasConstantSumWith M 0 := by
  rw [mem_weightlessTypeSSubspace_iff]
  refine ⟨fun ⟨hS, hw0⟩ ↦ ?_, fun h0 ↦
    ⟨mem_typeSSubspace_iff.mpr (isTypeS_iff.mpr ⟨0, h0⟩), h0.matrixWeight_eq hn⟩⟩
  have h := hasConstantSumWith_matrixWeight_of_mem_typeSSubspace hn hS
  rwa [hw0] at h

/-- The weight-zero `S_n`-component `svPartSZero M` belongs to `weightlessTypeSSubspace n`. -/
theorem svPartSZero_mem_weightlessTypeSSubspace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    svPartSZero M ∈ weightlessTypeSSubspace n :=
  ⟨svPartSZero_mem_typeSSubspace M, matrixWeight_svPartSZero M⟩

/-- The `V_n`-component `svPartV M` of any real `n × n` matrix is co-Latin. -/
theorem isCoLatin_svPartV {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : IsCoLatin (svPartV M) :=
  isCoLatin_of_mem_typeVSubspace (svPartV_mem_typeVSubspace M)

/-- The `V_n`-component `svPartV M` belongs to `coLatinSubspace n`. -/
theorem svPartV_mem_coLatinSubspace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    svPartV M ∈ coLatinSubspace n :=
  mem_coLatinSubspace_iff.mpr (isCoLatin_svPartV M)

/-- `weightlessTypeSSubspace n` and `coLatinSubspace n` have trivial intersection. -/
theorem disjoint_weightlessTypeSSubspace_coLatinSubspace (n : ℕ) :
    Disjoint (weightlessTypeSSubspace n) (coLatinSubspace n) := by
  rw [coLatinSubspace_eq_typeVSubspace]
  exact isCompl_typeSSubspace_typeVSubspace_real.disjoint.mono_left fun _ h ↦ h.1

/-- Every weightless real `n × n` matrix equals `svPartSZero M + svPartV M`. -/
theorem eq_svPartSZero_add_svPartV_of_matrixWeight_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hw : matrixWeight M = 0) : M = svPartSZero M + svPartV M := by
  have h := eq_svPartV_add_svPartSZero_add_matrixWeight_real M
  rw [hw, zero_smul, add_zero, add_comm] at h
  exact h

/-- If `M = M₀ + MC` with `M₀ ∈ weightlessTypeSSubspace n` and `MC ∈ coLatinSubspace n`, then `M`
is weightless and its summands are uniquely determined as `M₀ = svPartSZero M` and
`MC = svPartV M`. -/
theorem weightless_decomposition_eq {n : ℕ} {M M₀ MC : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀ ∈ weightlessTypeSSubspace n) (hMC : MC ∈ coLatinSubspace n) (hM : M = M₀ + MC) :
    M₀ = svPartSZero M ∧ MC = svPartV M := by
  have hMC_V : MC ∈ typeVSubspace ℝ n := by rwa [coLatinSubspace_eq_typeVSubspace] at hMC
  have hw : matrixWeight M = 0 := by
    rw [hM, matrixWeight_add, hM₀.2, matrixWeight_eq_zero_of_mem_typeVSubspace hMC_V, add_zero]
  have heq : M₀ + MC = svPartSZero M + svPartV M :=
    hM.symm.trans (eq_svPartSZero_add_svPartV_of_matrixWeight_eq_zero hw)
  have hdiff : M₀ - svPartSZero M = svPartV M - MC := by
    ext i j
    have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linarith
  have hmemS : M₀ - svPartSZero M ∈ weightlessTypeSSubspace n :=
    (weightlessTypeSSubspace n).sub_mem hM₀ (svPartSZero_mem_weightlessTypeSSubspace M)
  have hmemC : M₀ - svPartSZero M ∈ coLatinSubspace n :=
    hdiff ▸ (coLatinSubspace n).sub_mem (svPartV_mem_coLatinSubspace M) hMC
  have hbot : M₀ - svPartSZero M ∈ ⊥ :=
    (disjoint_weightlessTypeSSubspace_coLatinSubspace n).le_bot ⟨hmemS, hmemC⟩
  rw [Submodule.mem_bot] at hbot
  have hM₀_eq : M₀ = svPartSZero M := sub_eq_zero.mp hbot
  refine ⟨hM₀_eq, ?_⟩
  rw [hM₀_eq] at heq
  exact add_left_cancel heq

/-- Unique decomposability of any weightless real `n × n` matrix `M` into a weightless type `S`
matrix `M₀` and a co-Latin matrix `MC` (`M₀ = svPartSZero M` and `MC = svPartV M`). -/
theorem existsUnique_weightless_decomposition {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hw : matrixWeight M = 0) :
    ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      p.1 ∈ weightlessTypeSSubspace n ∧ p.2 ∈ coLatinSubspace n ∧ M = p.1 + p.2 := by
  refine ⟨(svPartSZero M, svPartV M),
    ⟨svPartSZero_mem_weightlessTypeSSubspace M, svPartV_mem_coLatinSubspace M,
      eq_svPartSZero_add_svPartV_of_matrixWeight_eq_zero hw⟩, ?_⟩
  rintro ⟨M₀, MC⟩ ⟨hM₀, hMC, hM⟩
  obtain ⟨rfl, rfl⟩ := weightless_decomposition_eq hM₀ hMC hM
  rfl

/-- A real `n × n` matrix is weightless if and only if it lies in the direct sum
`weightlessTypeSSubspace n ⊔ coLatinSubspace n`. -/
theorem matrixWeight_eq_zero_iff_mem_sup_weightlessTypeSSubspace_coLatinSubspace {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    matrixWeight M = 0 ↔ M ∈ weightlessTypeSSubspace n ⊔ coLatinSubspace n := by
  rw [Submodule.mem_sup]
  refine ⟨fun hw ↦ ⟨svPartSZero M, svPartSZero_mem_weightlessTypeSSubspace M,
      svPartV M, svPartV_mem_coLatinSubspace M,
      (eq_svPartSZero_add_svPartV_of_matrixWeight_eq_zero hw).symm⟩, ?_⟩
  rintro ⟨M₀, hM₀, MC, hMC, rfl⟩
  rw [coLatinSubspace_eq_typeVSubspace] at hMC
  rw [matrixWeight_add, hM₀.2, matrixWeight_eq_zero_of_mem_typeVSubspace hMC, add_zero]

/-! ### Co-Latin benchmark example from the Wilson factor `Z` -/

/-- Explicit formula for `8 Z_V`, eight times the `V_4`-component of the real Wilson factor `Z`. -/
theorem eight_smul_svPartV_wilsonFactorZ :
    (8 : ℝ) • svPartV (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) =
      Matrix.of ![![5, 7, 11, 11], ![-3, -1, 3, 3], ![-7, -5, -1, -1], ![-9, -7, -3, -3]] := by
  ext i j
  simp only [Matrix.smul_apply, svPartV_apply, svRowVec_apply, svColVec_apply,
    matrixWeight_wilsonFactorZ_real]
  fin_cases i <;> fin_cases j <;> norm_num [wilsonFactorZ_def, Fin.sum_univ_four]

/-- Explicit formula `Z_V = (1 / 8) * ...` for the `V_4`-component of the Wilson factor `Z`. -/
theorem svPartV_wilsonFactorZ_eq :
    svPartV (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) =
      (1 / 8 : ℝ) •
        Matrix.of ![![5, 7, 11, 11], ![-3, -1, 3, 3], ![-7, -5, -1, -1], ![-9, -7, -3, -3]] := by
  rw [← eight_smul_svPartV_wilsonFactorZ, smul_smul]
  norm_num

/-- The `V_4`-component `Z_V` of the Wilson factor `Z` is a co-Latin matrix. -/
theorem isCoLatin_svPartV_wilsonFactorZ :
    IsCoLatin (svPartV (wilsonFactorZ.map (Int.cast : ℤ → ℝ))) :=
  isCoLatin_svPartV _

/-- The `V_4`-component `Z_V` of the Wilson factor `Z` belongs to `coLatinSubspace 4`. -/
theorem svPartV_wilsonFactorZ_mem_coLatinSubspace :
    svPartV (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) ∈ coLatinSubspace 4 :=
  svPartV_mem_coLatinSubspace _

end Papers.arxiv_2103_04149
