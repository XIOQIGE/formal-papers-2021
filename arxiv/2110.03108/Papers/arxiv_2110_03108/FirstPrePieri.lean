module

public import Papers.arxiv_2110_03108.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The First Pre-Pieri Rule

This module formalizes Section 2 of Darij Grinberg, *The pre-Pieri rules* (`arXiv:2110.03108`),
establishing the noncommutative first pre-Pieri rule over an arbitrary associative ring `R`
(without assuming commutativity), together with its three foundational combinatorial and
determinantal lemmas and the concrete `n = 2, p = 2` expansion example.

Given `n > 0`, `p : ℕ`, a family `h : ℤ → Fin n → R`, and `α : Fin n → ℤ`, the first pre-Pieri
rule states that the sum of row-ordered noncommutative determinants `prePieriT h (α + β)` over
all `n`-tuples of nonnegative integers `β` of weight `p` equals the single row-ordered
noncommutative determinant `(prePieriMatrix h α (firstShiftTuple n p)).ncDet`, where
`firstShiftTuple n p = (1, 2, ..., n - 1, n + p)`.

## Main declarations

* `Papers.arxiv_2110_03108.exists_permAct_of_subset_init`: pigeonhole lemma showing that if `ν`
  and `η` have equal weight and `η`'s first `n - 1` entries are pairwise distinct and all appear
  in `ν`, then `ν` is a permutation of `η`.
* `Papers.arxiv_2110_03108.det_iverson_ge_eq_sum_perm`: evaluates
  `det (([ν i ≥ j + 1])_{i, j})` as the signed sum over permutations `σ` satisfying
  `ν = permAct (firstShiftTuple n p) σ` whenever `ν` has the same weight as `firstShiftTuple n p`.
* `Papers.arxiv_2110_03108.det_iverson_ge_eq_sum_nonneg`: evaluates
  `det (([ν i ≥ j + 1])_{i, j})` as the signed sum over permutations `σ` satisfying
  `∀ i, 0 ≤ ν i - permTuple σ i`.
* `Papers.arxiv_2110_03108.first_pre_pieri_rule`: the first pre-Pieri rule over `[Ring R]`
  summed over `intTupleNatSum n (p : ℤ)`.
* `Papers.arxiv_2110_03108.first_pre_pieri_rule_nat`: the `ℕ`-tuple formulation of the first
  pre-Pieri rule summed over `natTupleSum n p`.
* `Papers.arxiv_2110_03108.first_pre_pieri_example_two_two`: explicit `2 × 2` determinantal
  identity for `n = 2, p = 2` over `[Ring R]`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`), Section 2:
* Theorem 2.1: `Papers.arxiv_2110_03108.first_pre_pieri_rule`,
  `Papers.arxiv_2110_03108.first_pre_pieri_rule_nat`.
* Example 2.2 (following Theorem 2.1):
  `Papers.arxiv_2110_03108.first_pre_pieri_example_two_two`.
* Lemma 2.8: `Papers.arxiv_2110_03108.exists_permAct_of_subset_init`.
* Lemma 2.9: `Papers.arxiv_2110_03108.det_iverson_ge_eq_sum_perm`.
* Lemma 2.11: `Papers.arxiv_2110_03108.det_iverson_ge_eq_sum_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section IversonDeterminants

/-- If two integer `n`-tuples `ν` and `η` (with `0 < n`) have the same weight `tupleSum ν =
tupleSum η`, and the first `n - 1` entries of `η` are pairwise distinct and all occur among the
entries of `ν`, then `ν = permAct η π` for some permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_permAct_of_subset_init {n : ℕ} (hn : 0 < n) (ν η : Fin n → ℤ)
    (hsum : tupleSum ν = tupleSum η)
    (hsub : Finset.univ.image (fun i : Fin (n - 1) ↦ η (Fin.castLE (Nat.sub_le n 1) i)) ⊆
      Finset.univ.image ν)
    (hcard : (Finset.univ.image
      (fun i : Fin (n - 1) ↦ η (Fin.castLE (Nat.sub_le n 1) i))).card = n - 1) :
    ∃ π : Equiv.Perm (Fin n), ν = permAct η π := by
  let η₀ : Fin (n - 1) → ℤ := fun i ↦ η (Fin.castLE (Nat.sub_le n 1) i)
  have hη₀_inj : Function.Injective η₀ := by
    have hinjOn : Set.InjOn η₀ (Finset.univ : Finset (Fin (n - 1))) :=
      Finset.card_image_iff.mp (by simpa [η₀] using hcard)
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hex : ∀ i : Fin (n - 1), ∃ j : Fin n, ν j = η₀ i := fun i ↦ by
    have hmem : η₀ i ∈ Finset.univ.image ν :=
      hsub (Finset.mem_image_of_mem η₀ (Finset.mem_univ i))
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun i₁ i₂ hfi ↦
    hη₀_inj (by rw [← hf i₁, ← hf i₂, hfi])
  have hcompl_card : ((Finset.univ : Finset (Fin n)) \ Finset.univ.image f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hf_inj]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcompl_card
  have hj₀_notMem : j₀ ∉ Finset.univ.image f := by
    have hmem : j₀ ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.image f := by
      rw [hj₀]
      exact Finset.mem_singleton_self j₀
    exact (Finset.mem_sdiff.mp hmem).2
  let g : Fin n → Fin n := fun i ↦
    if hi : (i : ℕ) < n - 1 then f ⟨(i : ℕ), hi⟩ else j₀
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ hgi
    by_cases h₁ : (i₁ : ℕ) < n - 1 <;> by_cases h₂ : (i₂ : ℕ) < n - 1
    · simp only [g, h₁, h₂, ↓reduceDIte] at hgi
      have heq := congrArg Fin.val (hf_inj hgi)
      exact Fin.ext heq
    · simp only [g, h₁, h₂, ↓reduceDIte] at hgi
      exact (hj₀_notMem (hgi ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))).elim
    · simp only [g, h₁, h₂, ↓reduceDIte] at hgi
      exact (hj₀_notMem (hgi.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))).elim
    · ext
      omega
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g hg_inj.bijective_of_finite
  have hνσ_lt : ∀ i : Fin n, (i : ℕ) < n - 1 → permAct ν σ i = η i := by
    intro i hi
    rw [permAct_apply]
    change ν (g i) = η i
    simp only [g, hi, ↓reduceDIte]
    exact hf ⟨(i : ℕ), hi⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsum_σ : tupleSum (permAct ν σ) = tupleSum η := by
    rw [tupleSum_permAct, hsum]
  rw [tupleSum_def, tupleSum_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_σ
  have hinit_eq :
      ∑ i : Fin m, permAct ν σ i.castSucc = ∑ i : Fin m, η i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ hνσ_lt i.castSucc (by simp)
  have hlast_eq : permAct ν σ (Fin.last m) = η (Fin.last m) := by
    linarith
  have hperm_eq : permAct ν σ = η := by
    ext i
    refine Fin.lastCases hlast_eq (fun k ↦ hνσ_lt k.castSucc (by simp)) i
  refine ⟨σ⁻¹, ?_⟩
  rw [← hperm_eq, permAct_mul, mul_inv_cancel, permAct_one]

/-- For `0 < n`, `p : ℕ`, and any integer `n`-tuple `ν` having the same weight as
`firstShiftTuple n p`, the determinant of `([ν i ≥ j + 1])_{i, j : Fin n}` equals the signed sum
over all permutations `σ` satisfying `ν = permAct (firstShiftTuple n p) σ`. -/
theorem det_iverson_ge_eq_sum_perm {n : ℕ} (hn : 0 < n) (p : ℕ) (ν : Fin n → ℤ)
    (hsum : tupleSum ν = tupleSum (firstShiftTuple n p)) :
    (Matrix.of fun i j : Fin n ↦ iverson (ν i ≥ ((j : ℕ) : ℤ) + 1)).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ν = permAct (firstShiftTuple n p) σ), (Equiv.Perm.sign σ : ℤ) := by
  let η := firstShiftTuple n p
  by_cases hcase : ∀ k : Fin (n - 1), (((k : ℕ) : ℤ) + 1) ∈ Finset.univ.image ν
  · have hsub :
        Finset.univ.image (fun i : Fin (n - 1) ↦ η (Fin.castLE (Nat.sub_le n 1) i)) ⊆
          Finset.univ.image ν := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hk_lt : ((Fin.castLE (Nat.sub_le n 1) k : Fin n) : ℕ) + 1 < n := by
        simp only [Fin.val_castLE]
        omega
      rw [show η (Fin.castLE (Nat.sub_le n 1) k) = (((k : ℕ) : ℤ) + 1) by
        simpa [η] using firstShiftTuple_of_lt (p := p) hk_lt]
      exact hcase k
    have hcard :
        (Finset.univ.image (fun i : Fin (n - 1) ↦ η (Fin.castLE (Nat.sub_le n 1) i))).card =
          n - 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ hi
        exact Fin.castLE_injective (Nat.sub_le n 1) (firstShiftTuple_injective n p hi)
    obtain ⟨π, hπ⟩ := exists_permAct_of_subset_init hn ν η hsum hsub hcard
    have hfilter :
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct η σ) = {π} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hπ, eq_comm, permAct_eq_iff_of_injective (firstShiftTuple_injective n p)]
    rw [hfilter, Finset.sum_singleton]
    let Mη : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ iverson (η i ≥ ((j : ℕ) : ℤ) + 1)
    have hmat :
        (Matrix.of fun i j : Fin n ↦ iverson (ν i ≥ ((j : ℕ) : ℤ) + 1)) =
          Mη.submatrix π id := by
      ext i j
      simp [Mη, hπ]
    have hlow : Mη.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change j > i at hij
      have hi_lt : (i : ℕ) + 1 < n := by omega
      have hηi : η i = ((i : ℕ) : ℤ) + 1 := firstShiftTuple_of_lt hi_lt
      simp only [Mη, Matrix.of_apply, hηi, iverson_eq_zero_iff]
      omega
    have hdiag : ∀ i : Fin n, Mη i i = 1 := by
      intro i
      simp only [Mη, Matrix.of_apply, iverson_eq_one_iff]
      rw [show η i = firstShiftTuple n p i from rfl, firstShiftTuple_def]
      dsimp only
      split_ifs <;> omega
    rw [hmat, Matrix.det_permute, Matrix.det_of_isLowerTriangular Mη hlow]
    simp [hdiag]
  · push Not at hcase
    rcases hcase with ⟨k, hk⟩
    let j₁ : Fin n := ⟨(k : ℕ), by omega⟩
    let j₂ : Fin n := ⟨(k : ℕ) + 1, by omega⟩
    have hj_ne : j₁ ≠ j₂ := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [j₁, j₂] at hval
    have hcol : ∀ i : Fin n,
        (Matrix.of fun i j : Fin n ↦ iverson (ν i ≥ ((j : ℕ) : ℤ) + 1)) i j₁ =
          (Matrix.of fun i j : Fin n ↦ iverson (ν i ≥ ((j : ℕ) : ℤ) + 1)) i j₂ := by
      intro i
      have hne : ν i ≠ ((k : ℕ) : ℤ) + 1 := fun hν ↦
        hk (hν ▸ Finset.mem_image_of_mem ν (Finset.mem_univ i))
      simp only [Matrix.of_apply, j₁, j₂, Nat.cast_add, Nat.cast_one]
      simpa [add_assoc] using iverson_ge_eq_ge_add_one hne
    rw [Matrix.det_zero_of_column_eq hj_ne hcol]
    symm
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    exfalso
    have hνeq : ν = permAct η σ := (Finset.mem_filter.mp hσ).2
    have hk_lt : (j₁ : ℕ) + 1 < n := by
      simp only [j₁]
      omega
    have hmem : (((k : ℕ) : ℤ) + 1) ∈ Finset.univ.image ν := by
      refine Finset.mem_image.mpr ⟨σ.symm j₁, Finset.mem_univ _, ?_⟩
      rw [hνeq, permAct_apply, Equiv.apply_symm_apply]
      simpa [η, j₁] using firstShiftTuple_of_lt (p := p) hk_lt
    exact hk hmem

/-- For any integer `n`-tuple `ν`, the determinant of `([ν i ≥ j + 1])_{i, j : Fin n}` equals the
signed sum over all permutations `σ : Equiv.Perm (Fin n)` such that `ν - permTuple σ` has
nonnegative entries. -/
theorem det_iverson_ge_eq_sum_nonneg {n : ℕ} (ν : Fin n → ℤ) :
    (Matrix.of fun i j : Fin n ↦ iverson (ν i ≥ ((j : ℕ) : ℤ) + 1)).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), (Equiv.Perm.sign σ : ℤ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod :
      (∏ i : Fin n, iverson (ν i ≥ ((σ i : ℕ) : ℤ) + 1)) =
        iverson (∀ i : Fin n, 0 ≤ ν i - permTuple σ i) := by
    rw [prod_iverson_eq_iverson_forall]
    apply iverson_congr
    simp only [Finset.mem_univ, forall_true_left, permTuple_apply]
    exact forall_congr' fun i ↦ by omega
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hprod, iverson_def]
  split_ifs <;> simp [Units.smul_def]

end IversonDeterminants

section FirstPrePieriRule

private lemma mem_posTupleSum_iff {n : ℕ} {w : ℤ} {ν : Fin n → ℤ} :
    ν ∈ (intTupleNatSum n (w - (n : ℤ))).image (fun γ i ↦ γ i + 1) ↔
      (∀ i : Fin n, 1 ≤ ν i) ∧ tupleSum ν = w := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_intTupleNatSum_iff] at hγ
    refine ⟨fun i ↦ by linarith [hγ.1 i], ?_⟩
    have hadd : (fun i : Fin n ↦ γ i + 1) = γ + fun _ ↦ (1 : ℤ) := rfl
    rw [hadd, tupleSum_add, hγ.2, tupleSum_def]
    simp
  · rintro ⟨hge, hsum⟩
    refine ⟨fun i ↦ ν i - 1, ?_, ?_⟩
    · rw [mem_intTupleNatSum_iff]
      refine ⟨fun i ↦ by linarith [hge i], ?_⟩
      have hsub : (fun i : Fin n ↦ ν i - 1) = ν - fun _ ↦ (1 : ℤ) := rfl
      rw [hsub, tupleSum_sub, hsum, tupleSum_def]
      simp
    · ext i
      ring

private lemma sum_perm_nonneg_eq_sum_permAct {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (p : ℕ)
    (F : (Fin n → ℤ) → R) :
    let η := firstShiftTuple n p
    let S := (intTupleNatSum n (tupleSum η - (n : ℤ))).image (fun γ i ↦ γ i + 1)
    ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ∑ ν ∈ S.filter (fun ν ↦ ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), F ν =
      ∑ ν ∈ S,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ν = permAct η σ), (Equiv.Perm.sign σ : ℤ)) • F ν := by
  classical
  intro η S
  have hswap :
      ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            ∑ ν ∈ S.filter (fun ν ↦ ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), F ν =
        ∑ ν ∈ S,
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), (Equiv.Perm.sign σ : ℤ)) • F ν := by
    calc
      ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            ∑ ν ∈ S.filter (fun ν ↦ ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), F ν
          = ∑ σ : Equiv.Perm (Fin n),
              ∑ ν ∈ S,
                if ∀ i : Fin n, 0 ≤ ν i - permTuple σ i then
                  (Equiv.Perm.sign σ : ℤ) • F ν
                else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.smul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            split_ifs <;> simp [Units.smul_def]
      _ = ∑ ν ∈ S,
            ∑ σ : Equiv.Perm (Fin n),
              if ∀ i : Fin n, 0 ≤ ν i - permTuple σ i then
                (Equiv.Perm.sign σ : ℤ) • F ν
              else 0 := Finset.sum_comm
      _ = ∑ ν ∈ S,
            (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), (Equiv.Perm.sign σ : ℤ)) • F ν := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [Finset.sum_smul, Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hνsum : tupleSum ν = tupleSum η := (mem_posTupleSum_iff.mp hν).2
  rw [← det_iverson_ge_eq_sum_nonneg ν, det_iverson_ge_eq_sum_perm hn p ν hνsum]

/-- **First pre-Pieri rule** over an arbitrary associative ring `R`: for `0 < n`, `p : ℕ`,
`h : ℤ → Fin n → R`, and `α : Fin n → ℤ`, the sum of `prePieriT h (α + β)` over all nonnegative
integer `n`-tuples `β` of weight `p` equals the row-ordered noncommutative determinant of
`prePieriMatrix h α (firstShiftTuple n p)`. -/
theorem first_pre_pieri_rule {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (p : ℕ)
    (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    ∑ β ∈ intTupleNatSum n (p : ℤ), prePieriT h (α + β) =
      (prePieriMatrix h α (firstShiftTuple n p)).ncDet := by
  classical
  let η : Fin n → ℤ := firstShiftTuple n p
  let S : Finset (Fin n → ℤ) :=
    (intTupleNatSum n (tupleSum η - (n : ℤ))).image (fun γ i ↦ γ i + 1)
  let F : (Fin n → ℤ) → R := fun ν ↦ (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod
  have hη_sum (σ : Equiv.Perm (Fin n)) :
      tupleSum (permTuple σ) + (p : ℤ) = tupleSum η := by
    rw [tupleSum_permTuple, tupleSum_firstShiftTuple hn p]
  have hexpand :
      ∑ β ∈ intTupleNatSum n (p : ℤ), prePieriT h (α + β) =
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∑ β ∈ intTupleNatSum n (p : ℤ), F (β + permTuple σ) := by
    have hterm (β : Fin n → ℤ) :
        prePieriT h (α + β) =
          ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • F (β + permTuple σ) := by
      rw [prePieriT_def, Matrix.ncDet_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have hfn :
          (fun i : Fin n ↦ prePieriMatrix h (α + β) (fun j ↦ ((j : ℕ) : ℤ) + 1) i (σ i)) =
            fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i := by
        ext i
        simp only [prePieriMatrix_apply, Pi.add_apply, permTuple_apply]
        congr 1
        ring
      rw [hfn]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ (Finset.smul_sum).symm
  have hinner (σ : Equiv.Perm (Fin n)) :
      ∑ β ∈ intTupleNatSum n (p : ℤ), F (β + permTuple σ) =
        ∑ ν ∈ S.filter (fun ν ↦ ∀ i : Fin n, 0 ≤ ν i - permTuple σ i), F ν := by
    refine Finset.sum_nbij' (fun β ↦ β + permTuple σ) (fun ν ↦ ν - permTuple σ)
      (fun β hβ ↦ ?_) (fun ν hν ↦ ?_)
      (fun β _ ↦ add_sub_cancel_right β (permTuple σ))
      (fun ν _ ↦ sub_add_cancel ν (permTuple σ))
      (fun _ _ ↦ rfl)
    · rw [mem_intTupleNatSum_iff] at hβ
      rw [Finset.mem_filter, mem_posTupleSum_iff]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
      · have h0 := hβ.1 i
        simp only [Pi.add_apply, permTuple_apply]
        omega
      · rw [tupleSum_add, hβ.2, add_comm, hη_sum σ]
      · simp [hβ.1 i]
    · rw [Finset.mem_filter, mem_posTupleSum_iff] at hν
      rw [mem_intTupleNatSum_iff]
      refine ⟨fun i ↦ hν.2 i, ?_⟩
      have h1 := hν.1.2
      have h2 := hη_sum σ
      rw [tupleSum_sub]
      linarith
  rw [hexpand]
  simp_rw [hinner]
  rw [sum_perm_nonneg_eq_sum_permAct hn p F]
  have hη_mem_S : ∀ σ : Equiv.Perm (Fin n), permAct η σ ∈ S := by
    intro σ
    rw [mem_posTupleSum_iff]
    refine ⟨fun i ↦ ?_, tupleSum_permAct η σ⟩
    rw [permAct_apply]
    change 1 ≤ firstShiftTuple n p (σ i)
    rw [firstShiftTuple_def]
    dsimp only
    split_ifs <;> omega
  calc
    ∑ ν ∈ S,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ν = permAct η σ), (Equiv.Perm.sign σ : ℤ)) • F ν
        = ∑ ν ∈ S,
            ∑ σ : Equiv.Perm (Fin n),
              if ν = permAct η σ then (Equiv.Perm.sign σ : ℤ) • F ν else 0 := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.sum_smul, Finset.sum_filter]
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ ν ∈ S, if ν = permAct η σ then (Equiv.Perm.sign σ : ℤ) • F ν else 0 :=
        Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • F (permAct η σ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [Finset.sum_ite_eq', hη_mem_S σ]
    _ = (prePieriMatrix h α η).ncDet := by
          rw [Matrix.ncDet_def]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [Units.smul_def, F]

/-- `ℕ`-tuple formulation of the **first pre-Pieri rule** over an arbitrary associative ring `R`:
for `0 < n`, `p : ℕ`, `h : ℤ → Fin n → R`, and `α : Fin n → ℤ`, the sum of
`prePieriT h (fun i ↦ α i + β i)` over `β ∈ natTupleSum n p` equals
`(prePieriMatrix h α (firstShiftTuple n p)).ncDet`. -/
theorem first_pre_pieri_rule_nat {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (p : ℕ)
    (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    ∑ β ∈ natTupleSum n p, prePieriT h (fun i ↦ α i + (β i : ℤ)) =
      (prePieriMatrix h α (firstShiftTuple n p)).ncDet := by
  rw [← first_pre_pieri_rule hn p h α, sum_intTupleNatSum_ofNat]
  rfl

/-- Concrete `n = 2, p = 2` instance of the first pre-Pieri rule over an arbitrary associative
ring `R`: the sum of the three shifted `2 × 2` row-determinants corresponding to
`β ∈ {(2, 0), (1, 1), (0, 2)}` collapses to the single `2 × 2` row-determinant with column shifts
`(1, 4)`. -/
theorem first_pre_pieri_example_two_two {R : Type*} [Ring R]
    (h : ℤ → Fin 2 → R) (α : Fin 2 → ℤ) :
    (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
        | _, 0 => h (α 1 + 1) 1 | _, _ => h (α 1 + 2) 1).ncDet +
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 2) 0 | 0, _ => h (α 0 + 3) 0
        | _, 0 => h (α 1 + 2) 1 | _, _ => h (α 1 + 3) 1).ncDet +
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 1) 0 | 0, _ => h (α 0 + 2) 0
        | _, 0 => h (α 1 + 3) 1 | _, _ => h (α 1 + 4) 1).ncDet =
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 1) 0 | 0, _ => h (α 0 + 4) 0
        | _, 0 => h (α 1 + 1) 1 | _, _ => h (α 1 + 4) 1).ncDet := by
  simp only [Matrix.ncDet_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  abel

end FirstPrePieriRule

end Papers.arxiv_2110_03108
