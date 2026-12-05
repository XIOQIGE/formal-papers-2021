module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Papers.arxiv_2110_03108.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Symmetric-Invariant Pre-LR Expansion

This module formalizes Section 5 (Proposition 5.2) of Darij Grinberg,
*The pre-Pieri rules* (`arXiv:2110.03108v2`), over an arbitrary associative ring `R` (`[Ring R]`,
without assuming commutativity).

Given a finite set `B : Finset (Fin n → ℤ)` invariant under the right action
`Papers.arxiv_2110_03108.permAct` of `Equiv.Perm (Fin n)` (`Sₙ`), any sum
`∑ β ∈ B, Papers.arxiv_2110_03108.prePieriT h (α + β)` expands as a `ℤ`-linear combination of
row-ordered noncommutative determinants `(prePieriMatrix h α γ).ncDet` with explicit integer
coefficients `Papers.arxiv_2110_03108.preLRCoeffs B : (Fin n → ℤ) →₀ ℤ` supported on strictly
increasing tuples `γ` and depending only on `B` (independent of `R`, `h`, and `α`).

## Main declarations

1. **Antisymmetrized multiplicity and support**: `Papers.arxiv_2110_03108.preLRMultiplicity`,
   `Papers.arxiv_2110_03108.preLRMultiplicity_def`,
   `Papers.arxiv_2110_03108.preLRMultiplicity_empty`,
   `Papers.arxiv_2110_03108.preLRMultiplicity_permAct`,
   `Papers.arxiv_2110_03108.preLRMultiplicity_eq_zero_of_not_injective`,
   `Papers.arxiv_2110_03108.preLRSupport`, `Papers.arxiv_2110_03108.preLRSupport_def`,
   `Papers.arxiv_2110_03108.mem_preLRSupport_iff`, `Papers.arxiv_2110_03108.preLRSupport_empty`.
2. **Universal expansion coefficients**: `Papers.arxiv_2110_03108.preLRCoeffs`,
   `Papers.arxiv_2110_03108.preLRCoeffs_def`, `Papers.arxiv_2110_03108.preLRCoeffs_apply`,
   `Papers.arxiv_2110_03108.preLRCoeffs_empty`,
   `Papers.arxiv_2110_03108.support_preLRCoeffs_subset`,
   `Papers.arxiv_2110_03108.strictMono_of_mem_support_preLRCoeffs`,
   `Papers.arxiv_2110_03108.preLRCoeffs_eq_of_strictMono`.
3. **Explicit and existential pre-LR expansions**:
   `Papers.arxiv_2110_03108.sum_prePieriT_eq_sum_preLRCoeffs`,
   `Papers.arxiv_2110_03108.exists_preLR_expansion`,
   `Papers.arxiv_2110_03108.exists_universal_preLR_expansion`.
4. **Concrete noncommutative witnesses**: `Papers.arxiv_2110_03108.zeroOneTupleSum_permAct_mem`,
   `Papers.arxiv_2110_03108.preLR_zeroOneTupleSum_two_one`,
   `Papers.arxiv_2110_03108.preLR_noncomm_two_witness`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`), Section 5:
* Proposition 5.2: `Papers.arxiv_2110_03108.sum_prePieriT_eq_sum_preLRCoeffs`,
  `Papers.arxiv_2110_03108.exists_preLR_expansion`,
  `Papers.arxiv_2110_03108.exists_universal_preLR_expansion`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section Multiplicity

/-- Antisymmetrized multiplicity `μ_B(γ) = ∑_{σ ∈ S_n, γ - permTuple σ ∈ B} sgn(σ)` associated
to a finite set `B` of integer `n`-tuples. -/
def preLRMultiplicity {n : ℕ} (B : Finset (Fin n → ℤ)) (γ : Fin n → ℤ) : ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ γ - permTuple σ ∈ B),
    (Equiv.Perm.sign σ : ℤ)

/-- Definitional expansion of `preLRMultiplicity`. -/
theorem preLRMultiplicity_def {n : ℕ} (B : Finset (Fin n → ℤ)) (γ : Fin n → ℤ) :
    preLRMultiplicity B γ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ γ - permTuple σ ∈ B),
        (Equiv.Perm.sign σ : ℤ) :=
  rfl

/-- The antisymmetrized multiplicity associated to the empty set `∅` vanishes everywhere. -/
@[simp]
theorem preLRMultiplicity_empty {n : ℕ} (γ : Fin n → ℤ) :
    preLRMultiplicity (∅ : Finset (Fin n → ℤ)) γ = 0 := by
  simp [preLRMultiplicity_def]

private lemma permAct_add {n : ℕ} (α β : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    permAct (α + β) σ = permAct α σ + permAct β σ := by
  ext i
  simp [permAct_apply]

private lemma permAct_sub {n : ℕ} (α β : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    permAct (α - β) σ = permAct α σ - permAct β σ := by
  ext i
  simp [permAct_apply]

private lemma permAct_permTuple {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permAct (permTuple σ) τ = permTuple (σ * τ) := by
  ext i
  simp [permAct_apply, permTuple_apply]

private lemma permAct_mem_iff_of_invariant {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    {β : Fin n → ℤ} (τ : Equiv.Perm (Fin n)) :
    permAct β τ ∈ B ↔ β ∈ B := by
  constructor
  · intro h
    simpa [permAct_mul, permAct_one] using hB (permAct β τ) h τ⁻¹
  · intro h
    exact hB β h τ

/-- For an `Sₙ`-invariant finite set `B`, permuting `γ` by `τ` multiplies `preLRMultiplicity B γ`
by `Equiv.Perm.sign τ`. -/
theorem preLRMultiplicity_permAct {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    (γ : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) :
    preLRMultiplicity B (permAct γ τ) =
      (Equiv.Perm.sign τ : ℤ) * preLRMultiplicity B γ := by
  rw [preLRMultiplicity_def, preLRMultiplicity_def, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmem : permAct γ τ - permTuple (σ * τ) ∈ B ↔ γ - permTuple σ ∈ B := by
    rw [← permAct_permTuple, ← permAct_sub]
    exact permAct_mem_iff_of_invariant hB τ
  simp only [Equiv.coe_mulRight, hmem]
  split_ifs with h
  · rw [map_mul, Units.val_mul, mul_comm]
  · rw [mul_zero]

/-- For an `Sₙ`-invariant finite set `B`, `preLRMultiplicity B γ` vanishes whenever `γ` has a
repeated entry (`¬ Function.Injective γ`). -/
theorem preLRMultiplicity_eq_zero_of_not_injective {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    {γ : Fin n → ℤ} (hγ : ¬ Function.Injective γ) :
    preLRMultiplicity B γ = 0 := by
  have hex : ∃ i j : Fin n, i ≠ j ∧ γ i = γ j := by
    by_contra h
    push Not at h
    exact hγ fun i j hij ↦ by
      by_contra hne
      exact h i j hne hij
  obtain ⟨i, j, hij, hEq⟩ := hex
  have hperm : permAct γ (Equiv.swap i j) = γ := by
    ext k
    rw [permAct_apply]
    rcases eq_or_ne k i with rfl | hki
    · simpa [Equiv.swap_apply_left] using hEq.symm
    · rcases eq_or_ne k j with rfl | hkj
      · simpa [Equiv.swap_apply_right] using hEq
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hmul := preLRMultiplicity_permAct hB γ (Equiv.swap i j)
  rw [hperm, Equiv.Perm.sign_swap hij, Units.val_neg, Units.val_one] at hmul
  omega

end Multiplicity

section SupportAndCoeffs

/-- The finite set of strictly monotone integer `n`-tuples of the form `β + permTuple σ` with
`β ∈ B` and `σ : Equiv.Perm (Fin n)`, supporting `preLRCoeffs B`. -/
def preLRSupport {n : ℕ} (B : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  (B.biUnion fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ).filter
    (fun γ ↦ StrictMono γ)

/-- Definitional expansion of `preLRSupport`. -/
theorem preLRSupport_def {n : ℕ} (B : Finset (Fin n → ℤ)) :
    preLRSupport B =
      (B.biUnion fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ).filter
        (fun γ ↦ StrictMono γ) :=
  rfl

/-- Membership characterization for `preLRSupport`. -/
@[simp]
theorem mem_preLRSupport_iff {n : ℕ} {B : Finset (Fin n → ℤ)} {γ : Fin n → ℤ} :
    γ ∈ preLRSupport B ↔
      (∃ β ∈ B, ∃ σ : Equiv.Perm (Fin n), β + permTuple σ = γ) ∧ StrictMono γ := by
  simp [preLRSupport_def]

/-- The support `preLRSupport ∅` of the empty set is empty. -/
@[simp]
theorem preLRSupport_empty (n : ℕ) :
    preLRSupport (∅ : Finset (Fin n → ℤ)) = ∅ := by
  simp [preLRSupport_def]

/-- Universal integer expansion coefficients
`∑ γ ∈ preLRSupport B, Finsupp.single γ (preLRMultiplicity B γ)` attached to `B`. -/
noncomputable def preLRCoeffs {n : ℕ} (B : Finset (Fin n → ℤ)) : (Fin n → ℤ) →₀ ℤ :=
  ∑ γ ∈ preLRSupport B, Finsupp.single γ (preLRMultiplicity B γ)

/-- Definitional expansion of `preLRCoeffs`. -/
theorem preLRCoeffs_def {n : ℕ} (B : Finset (Fin n → ℤ)) :
    preLRCoeffs B = ∑ γ ∈ preLRSupport B, Finsupp.single γ (preLRMultiplicity B γ) :=
  rfl

/-- Pointwise evaluation of `preLRCoeffs B`. -/
@[simp]
theorem preLRCoeffs_apply {n : ℕ} (B : Finset (Fin n → ℤ)) (γ : Fin n → ℤ) :
    preLRCoeffs B γ = if γ ∈ preLRSupport B then preLRMultiplicity B γ else 0 := by
  classical
  rw [preLRCoeffs_def, Finsupp.finsetSum_apply]
  trans ∑ δ ∈ preLRSupport B, if δ = γ then preLRMultiplicity B δ else 0
  · refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [Finsupp.single_apply]
  · exact Finset.sum_ite_eq' (preLRSupport B) γ (preLRMultiplicity B)

/-- The expansion coefficients attached to the empty set vanish identically. -/
@[simp]
theorem preLRCoeffs_empty (n : ℕ) :
    preLRCoeffs (∅ : Finset (Fin n → ℤ)) = 0 := by
  simp [preLRCoeffs_def]

/-- The support of `preLRCoeffs B` is contained in `preLRSupport B`. -/
theorem support_preLRCoeffs_subset {n : ℕ} (B : Finset (Fin n → ℤ)) :
    (preLRCoeffs B).support ⊆ preLRSupport B := by
  intro γ hγ
  rw [Finsupp.mem_support_iff, preLRCoeffs_apply] at hγ
  by_contra hnot
  simp [hnot] at hγ

/-- Every tuple in the support of `preLRCoeffs B` is strictly monotone. -/
theorem strictMono_of_mem_support_preLRCoeffs {n : ℕ} {B : Finset (Fin n → ℤ)}
    {γ : Fin n → ℤ} (hγ : γ ∈ (preLRCoeffs B).support) :
    StrictMono γ :=
  (mem_preLRSupport_iff.mp (support_preLRCoeffs_subset B hγ)).2

/-- For any strictly monotone tuple `γ`, `preLRCoeffs B γ` equals `preLRMultiplicity B γ`. -/
theorem preLRCoeffs_eq_of_strictMono {n : ℕ} (B : Finset (Fin n → ℤ))
    {γ : Fin n → ℤ} (hγ : StrictMono γ) :
    preLRCoeffs B γ = preLRMultiplicity B γ := by
  rw [preLRCoeffs_apply]
  split_ifs with hmem
  · rfl
  · rw [mem_preLRSupport_iff] at hmem
    have hnone : ∀ σ : Equiv.Perm (Fin n), γ - permTuple σ ∉ B := by
      intro σ hσ
      apply hmem
      refine ⟨⟨γ - permTuple σ, hσ, σ, sub_add_cancel γ (permTuple σ)⟩, hγ⟩
    symm
    rw [preLRMultiplicity_def, Finset.filter_false_of_mem (fun σ _ ↦ hnone σ), Finset.sum_empty]

end SupportAndCoeffs

section Expansion

private def rowProd {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (α γ : Fin n → ℤ) : R :=
  (List.ofFn fun i : Fin n ↦ h (α i + γ i) i).prod

private lemma prePieriT_eq_sum_rowProd {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (α β : Fin n → ℤ) :
    prePieriT h (α + β) =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • rowProd h α (β + permTuple σ) := by
  rw [prePieriT_def, Matrix.ncDet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def]
  congr 1
  rw [rowProd]
  congr 1
  ext i
  simp only [prePieriMatrix_apply, Pi.add_apply, permTuple_apply, add_assoc]

private lemma prePieriMatrix_ncDet_eq_sum_rowProd {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (α δ : Fin n → ℤ) :
    (prePieriMatrix h α δ).ncDet =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • rowProd h α (permAct δ σ) := by
  rw [Matrix.ncDet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def]
  congr 1

private lemma sum_rowProd_eq_sum_grid {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (B : Finset (Fin n → ℤ)) (α : Fin n → ℤ) :
    ∑ β ∈ B, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • rowProd h α (β + permTuple σ) =
      ∑ γ ∈ B.biUnion (fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ),
        preLRMultiplicity B γ • rowProd h α γ := by
  classical
  let G : Finset (Fin n → ℤ) :=
    B.biUnion (fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ)
  have hmemG : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), β + permTuple σ ∈ G := by
    intro β hβ σ
    exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  calc
    ∑ β ∈ B, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • rowProd h α (β + permTuple σ)
        = ∑ β ∈ B, ∑ σ : Equiv.Perm (Fin n), ∑ γ ∈ G,
            if β + permTuple σ = γ then
              (Equiv.Perm.sign σ : ℤ) • rowProd h α γ
            else 0 := by
          refine Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp [hmemG β hβ σ]
    _ = ∑ γ ∈ G, ∑ σ : Equiv.Perm (Fin n), ∑ β ∈ B,
          if β + permTuple σ = γ then
            (Equiv.Perm.sign σ : ℤ) • rowProd h α γ
          else 0 := by
          rw [Finset.sum_comm]
          have hswap : (∑ σ : Equiv.Perm (Fin n), ∑ β ∈ B, ∑ γ ∈ G,
              if β + permTuple σ = γ then
                (Equiv.Perm.sign σ : ℤ) • rowProd h α γ
              else 0) =
              ∑ σ : Equiv.Perm (Fin n), ∑ γ ∈ G, ∑ β ∈ B,
                if β + permTuple σ = γ then
                  (Equiv.Perm.sign σ : ℤ) • rowProd h α γ
                else 0 :=
            Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
          rw [hswap, Finset.sum_comm]
    _ = ∑ γ ∈ G, ∑ σ : Equiv.Perm (Fin n),
          if γ - permTuple σ ∈ B then
            (Equiv.Perm.sign σ : ℤ) • rowProd h α γ
          else 0 := by
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          have hsub : (∑ β ∈ B, if β + permTuple σ = γ then
              (Equiv.Perm.sign σ : ℤ) • rowProd h α γ else 0) =
              ∑ β ∈ B, if β = γ - permTuple σ then
                (Equiv.Perm.sign σ : ℤ) • rowProd h α γ else 0 := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp [eq_sub_iff_add_eq]
          rw [hsub, Finset.sum_ite_eq']
    _ = ∑ γ ∈ G, preLRMultiplicity B γ • rowProd h α γ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [preLRMultiplicity_def, Finset.sum_smul, Finset.sum_filter]

private lemma grid_permAct_mem {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    {γ : Fin n → ℤ}
    (hγ : γ ∈ B.biUnion (fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ))
    (τ : Equiv.Perm (Fin n)) :
    permAct γ τ ∈
      B.biUnion (fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ) := by
  rcases Finset.mem_biUnion.mp hγ with ⟨β, hβ, himg⟩
  rcases Finset.mem_image.mp himg with ⟨ρ, _, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨permAct β τ, hB β hβ τ, ?_⟩
  refine Finset.mem_image.mpr ⟨ρ * τ, Finset.mem_univ _, ?_⟩
  rw [permAct_add, permAct_permTuple]

private lemma image_permAct_eq {n : ℕ} (δ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (permAct δ σ) = Finset.univ.image δ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, permAct_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ⁻¹ j, by simp⟩

/-- Universal explicit pre-LR expansion over an arbitrary associative ring `R`:
for any `Sₙ`-invariant finite set `B : Finset (Fin n → ℤ)`, the sum
`∑ β ∈ B, prePieriT h (α + β)` expands as a `ℤ`-linear combination of
`(prePieriMatrix h α γ).ncDet` with universal coefficients `preLRCoeffs B`
independent of `R`, `h`, and `α`. -/
theorem sum_prePieriT_eq_sum_preLRCoeffs {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (B : Finset (Fin n → ℤ))
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    (α : Fin n → ℤ) :
    ∑ β ∈ B, prePieriT h (α + β) =
      (preLRCoeffs B).sum fun γ coeff ↦ coeff • (prePieriMatrix h α γ).ncDet := by
  classical
  let G : Finset (Fin n → ℤ) :=
    B.biUnion (fun β ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ β + permTuple σ)
  have hLHS : ∑ β ∈ B, prePieriT h (α + β) = ∑ γ ∈ G, preLRMultiplicity B γ • rowProd h α γ := by
    calc
      ∑ β ∈ B, prePieriT h (α + β)
          = ∑ β ∈ B, ∑ σ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign σ : ℤ) • rowProd h α (β + permTuple σ) :=
            Finset.sum_congr rfl fun β _ ↦ prePieriT_eq_sum_rowProd h α β
      _ = ∑ γ ∈ G, preLRMultiplicity B γ • rowProd h α γ := sum_rowProd_eq_sum_grid h B α
  have hInj : ∑ γ ∈ G, preLRMultiplicity B γ • rowProd h α γ =
      ∑ γ ∈ G.filter Function.Injective, preLRMultiplicity B γ • rowProd h α γ := by
    rw [← Finset.sum_filter_add_sum_filter_not G Function.Injective]
    have hzero : ∑ γ ∈ G.filter (fun γ ↦ ¬ Function.Injective γ),
        preLRMultiplicity B γ • rowProd h α γ = 0 := by
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      rw [preLRMultiplicity_eq_zero_of_not_injective hB (Finset.mem_filter.mp hγ).2, zero_smul]
    rw [hzero, add_zero]
  have hBij : ∑ x ∈ (preLRSupport B) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      preLRMultiplicity B (permAct x.1 x.2) • rowProd h α (permAct x.1 x.2) =
      ∑ γ ∈ G.filter Function.Injective, preLRMultiplicity B γ • rowProd h α γ := by
    refine Finset.sum_bij (fun x _ ↦ permAct x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨δ, σ⟩ hx
      have hδ : δ ∈ preLRSupport B := (Finset.mem_product.mp hx).1
      rw [mem_preLRSupport_iff] at hδ
      have hδG : δ ∈ G := by
        rcases hδ.1 with ⟨β, hβ, ρ, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_image_of_mem _ (Finset.mem_univ ρ)⟩
      refine Finset.mem_filter.mpr ⟨grid_permAct_mem hB hδG σ, ?_⟩
      intro i j hij
      exact σ.injective (hδ.2.injective hij)
    · rintro ⟨δ₁, σ₁⟩ hx₁ ⟨δ₂, σ₂⟩ hx₂ hEq
      have hδ₁ : StrictMono δ₁ := (mem_preLRSupport_iff.mp (Finset.mem_product.mp hx₁).1).2
      have hδ₂ : StrictMono δ₂ := (mem_preLRSupport_iff.mp (Finset.mem_product.mp hx₂).1).2
      let s : Finset ℤ := Finset.univ.image δ₁
      have hs : s.card = n := by
        rw [Finset.card_image_of_injective _ hδ₁.injective, Finset.card_fin]
      have himg : Finset.univ.image δ₂ = s := by
        rw [← image_permAct_eq δ₂ σ₂, ← hEq, image_permAct_eq]
      have h1 : δ₁ = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique hs
        (fun i ↦ Finset.mem_image_of_mem δ₁ (Finset.mem_univ i)) hδ₁
      have h2 : δ₂ = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique hs
        (fun i ↦ by rw [← himg]; exact Finset.mem_image_of_mem δ₂ (Finset.mem_univ i)) hδ₂
      have hδ : δ₁ = δ₂ := h1.trans h2.symm
      subst hδ
      have hσ : σ₁ = σ₂ := (permAct_eq_iff_of_injective hδ₁.injective).mp hEq
      subst hσ
      rfl
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγG, hγInj⟩
      let s : Finset ℤ := Finset.univ.image γ
      have hs : s.card = n := by
        rw [Finset.card_image_of_injective _ hγInj, Finset.card_fin]
      let δ : Fin n → ℤ := s.orderEmbOfFin hs
      have hδMono : StrictMono δ := (s.orderEmbOfFin hs).strictMono
      let eγ : Fin n ≃ s := Equiv.ofBijective
        (fun i : Fin n ↦ (⟨γ i, Finset.mem_image_of_mem γ (Finset.mem_univ i)⟩ : s))
        ⟨fun i j hij ↦ hγInj (congrArg Subtype.val hij),
         fun ⟨y, hy⟩ ↦ by
           rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
           exact ⟨i, Subtype.ext rfl⟩⟩
      let σ : Equiv.Perm (Fin n) := eγ.trans (s.orderIsoOfFin hs).toEquiv.symm
      have hperm : permAct δ σ = γ := by
        ext i
        rw [permAct_apply]
        change (s.orderEmbOfFin hs) ((s.orderIsoOfFin hs).symm (eγ i)) = γ i
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
        rfl
      have hδeq : δ = permAct γ σ⁻¹ := by
        calc
          δ = permAct δ (σ * σ⁻¹) := by simp [permAct_one]
          _ = permAct (permAct δ σ) σ⁻¹ := (permAct_mul δ σ σ⁻¹).symm
          _ = permAct γ σ⁻¹ := by rw [hperm]
      have hδG : δ ∈ G := by
        rw [hδeq]
        exact grid_permAct_mem hB hγG σ⁻¹
      have hδSup : δ ∈ preLRSupport B := by
        rw [preLRSupport_def]
        exact Finset.mem_filter.mpr ⟨hδG, hδMono⟩
      exact ⟨(δ, σ), Finset.mem_product.mpr ⟨hδSup, Finset.mem_univ σ⟩, hperm⟩
    · intro x _
      rfl
  have hDet : ∑ x ∈ (preLRSupport B) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      preLRMultiplicity B (permAct x.1 x.2) • rowProd h α (permAct x.1 x.2) =
      ∑ δ ∈ preLRSupport B, preLRMultiplicity B δ • (prePieriMatrix h α δ).ncDet := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [prePieriMatrix_ncDet_eq_sum_rowProd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [preLRMultiplicity_permAct hB δ σ, mul_comm, mul_smul]
  have hRHS : (preLRCoeffs B).sum (fun γ coeff ↦ coeff • (prePieriMatrix h α γ).ncDet) =
      ∑ δ ∈ preLRSupport B, preLRMultiplicity B δ • (prePieriMatrix h α δ).ncDet := by
    rw [preLRCoeffs_def, Finsupp.sum_finsetSum (fun γ : Fin n → ℤ ↦ Finsupp.single γ
        (preLRMultiplicity B γ)) (preLRSupport B)
        (fun γ coeff ↦ coeff • (prePieriMatrix h α γ).ncDet)
        (fun _ ↦ zero_zsmul _) (fun γ m₁ m₂ ↦ add_zsmul _ m₁ m₂)]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    exact Finsupp.sum_single_index (zero_zsmul _)
  rw [hLHS, hInj, ← hBij, hDet, hRHS]

/-- Existence of a finitely supported integer expansion of `∑ β ∈ B, prePieriT h (α + β)` into
noncommutative determinants `(prePieriMatrix h α γ).ncDet` for any `Sₙ`-invariant finite set
`B : Finset (Fin n → ℤ)`. -/
theorem exists_preLR_expansion {R : Type*} [Ring R] {n : ℕ}
    (h : ℤ → Fin n → R) (B : Finset (Fin n → ℤ))
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B)
    (α : Fin n → ℤ) :
    ∃ c : (Fin n → ℤ) →₀ ℤ,
      ∑ β ∈ B, prePieriT h (α + β) =
        c.sum fun γ coeff ↦ coeff • (prePieriMatrix h α γ).ncDet :=
  ⟨preLRCoeffs B, sum_prePieriT_eq_sum_preLRCoeffs h B hB α⟩

/-- Universal form of the pre-LR expansion: for a fixed `Sₙ`-invariant finite set `B`, a single
finitely supported integer family `c : (Fin n → ℤ) →₀ ℤ` works uniformly for all associative rings
`R`, all arrays `h : ℤ → Fin n → R`, and all `α : Fin n → ℤ`. -/
theorem exists_universal_preLR_expansion {n : ℕ} (B : Finset (Fin n → ℤ))
    (hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin n), permAct β σ ∈ B) :
    ∃ c : (Fin n → ℤ) →₀ ℤ,
      ∀ {R : Type*} [Ring R] (h : ℤ → Fin n → R) (α : Fin n → ℤ),
        ∑ β ∈ B, prePieriT h (α + β) =
          c.sum fun γ coeff ↦ coeff • (prePieriMatrix h α γ).ncDet :=
  ⟨preLRCoeffs B, fun h α ↦ sum_prePieriT_eq_sum_preLRCoeffs h B hB α⟩

end Expansion

section Witnesses

/-- The summation domain `zeroOneTupleSum n p` is invariant under the right `Sₙ`-action
`permAct`. -/
theorem zeroOneTupleSum_permAct_mem {n p : ℕ} {β : Fin n → ℤ}
    (hβ : β ∈ zeroOneTupleSum n p) (σ : Equiv.Perm (Fin n)) :
    permAct β σ ∈ zeroOneTupleSum n p := by
  rw [mem_zeroOneTupleSum_iff] at hβ ⊢
  exact ⟨fun i ↦ hβ.1 (σ i), (tupleSum_permAct β σ).trans hβ.2⟩

private lemma perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (σ 0).isLt) with h0 | h0
  · have h0' : σ 0 = 0 := Fin.ext (Nat.lt_one_iff.mp h0)
    left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0'
    · have hne : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0'.symm)) (by decide)
      have h1 : (σ 1 : ℕ) = 1 := by omega
      exact h1
  · have h0' : σ 0 = 1 := Fin.ext h0
    right
    ext i
    fin_cases i
    · simpa using congrArg Fin.val h0'
    · have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0'.symm)) (by decide)
      have h1 : (σ 1 : ℕ) = 0 := by omega
      simpa using h1

private lemma univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact perm_fin_two_eq σ

private lemma one_ne_swap_fin_two : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp at h0

private lemma preLRMultiplicity_fin_two (B : Finset (Fin 2 → ℤ)) (γ : Fin 2 → ℤ) :
    preLRMultiplicity B γ =
      (if γ - permTuple 1 ∈ B then (1 : ℤ) else 0) +
        (if γ - permTuple (Equiv.swap (0 : Fin 2) 1) ∈ B then (-1 : ℤ) else 0) := by
  rw [preLRMultiplicity_def, Finset.sum_filter, univ_perm_fin_two,
    Finset.sum_pair one_ne_swap_fin_two]
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

/-- Concrete noncommutative verification for `n = 2` and `B = zeroOneTupleSum 2 1`:
`preLRCoeffs B` is the single-term family `Finsupp.single (secondShiftTuple 2 1) 1`, and over
any associative ring `R` the sum `∑ β ∈ zeroOneTupleSum 2 1, prePieriT h (α + β)` collapses to
`(prePieriMatrix h α (secondShiftTuple 2 1)).ncDet`. -/
theorem preLR_zeroOneTupleSum_two_one {R : Type*} [Ring R]
    (h : ℤ → Fin 2 → R) (α : Fin 2 → ℤ) :
    preLRCoeffs (zeroOneTupleSum 2 1) = Finsupp.single (secondShiftTuple 2 1) 1 ∧
      ∑ β ∈ zeroOneTupleSum 2 1, prePieriT h (α + β) =
        (prePieriMatrix h α (secondShiftTuple 2 1)).ncDet := by
  let B := zeroOneTupleSum 2 1
  have hmono : StrictMono (secondShiftTuple 2 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hmem01 : (secondShiftTuple 2 1 - permTuple 1) ∈ B := by
    rw [mem_zeroOneTupleSum_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [secondShiftTuple_def, permTuple_apply]
    · rw [tupleSum_def, Fin.sum_univ_two]
      simp [secondShiftTuple_def, permTuple_apply]
  have hnmem : (secondShiftTuple 2 1 - permTuple (Equiv.swap (0 : Fin 2) 1)) ∉ B := by
    rw [mem_zeroOneTupleSum_iff]
    rintro ⟨h01, _⟩
    have h0 := h01 0
    simp [secondShiftTuple_def, permTuple_apply] at h0
  have hsup : preLRSupport B = {secondShiftTuple 2 1} := by
    ext γ
    rw [mem_preLRSupport_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨β, hβ, σ, rfl⟩, hγ⟩
      rw [mem_zeroOneTupleSum_iff] at hβ
      have h01 := hβ.1
      have hsum : β 0 + β 1 = 1 := by
        simpa [tupleSum_def, Fin.sum_univ_two] using hβ.2
      have hlt : β 0 + permTuple σ 0 < β 1 + permTuple σ 1 := hγ (by decide : (0 : Fin 2) < 1)
      rcases perm_fin_two_eq σ with rfl | rfl
      · have hβ0 : β 0 = 0 := by
          rcases h01 0 with h0 | h1 <;> rcases h01 1 with h0' | h1' <;>
            simp_all [permTuple_apply]
        have hβ1 : β 1 = 1 := by omega
        ext i
        fin_cases i <;> simp [permTuple_apply, hβ0, hβ1]
      · exfalso
        rcases h01 0 with h0 | h1 <;> rcases h01 1 with h0' | h1' <;>
          simp_all [permTuple_apply]
    · rintro rfl
      refine ⟨⟨secondShiftTuple 2 1 - permTuple 1, hmem01, 1, sub_add_cancel _ _⟩, hmono⟩
  have hmult : preLRMultiplicity B (secondShiftTuple 2 1) = 1 := by
    rw [preLRMultiplicity_fin_two, ite_eq_left hmem01, ite_eq_right hnmem]
    norm_num
  have hcoeffs : preLRCoeffs B = Finsupp.single (secondShiftTuple 2 1) 1 := by
    rw [preLRCoeffs_def, hsup, Finset.sum_singleton, hmult]
  refine ⟨hcoeffs, ?_⟩
  rw [sum_prePieriT_eq_sum_preLRCoeffs h B (fun β hβ σ ↦ zeroOneTupleSum_permAct_mem hβ σ) α,
    hcoeffs, Finsupp.sum_single_index (zero_zsmul _), one_smul]

/-- Concrete multi-term noncommutative witness over `Matrix (Fin 2) (Fin 2) ℤ`:
for the `S₂`-invariant set `B = {![0, 2], ![2, 0]}`, `preLRCoeffs B` equals
`Finsupp.single ![1, 4] 1 + Finsupp.single ![2, 3] (-1)`, and for non-commuting matrices
`E01` and `E10` the identity evaluates non-trivially on both sides. -/
theorem preLR_noncomm_two_witness :
    let B : Finset (Fin 2 → ℤ) := {![0, 2], ![2, 0]}
    let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let h : ℤ → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun k i ↦
      if i = 0 then (k ^ 2) • E01 else k • E10
    E01 * E10 ≠ E10 * E01 ∧
      preLRCoeffs B = Finsupp.single ![1, 4] 1 + Finsupp.single ![2, 3] (-1) ∧
      ∑ β ∈ B, prePieriT h (0 + β) =
        (prePieriMatrix h 0 ![1, 4]).ncDet - (prePieriMatrix h 0 ![2, 3]).ncDet ∧
      ∑ β ∈ B, prePieriT h (0 + β) ≠ 0 := by
  let B : Finset (Fin 2 → ℤ) := {![0, 2], ![2, 0]}
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let h : ℤ → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun k i ↦
    if i = 0 then (k ^ 2) • E01 else k • E10
  have hnc : E01 * E10 ≠ E10 * E01 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [E01, E10, Matrix.mul_apply] at h00
  have hB : ∀ β ∈ B, ∀ σ : Equiv.Perm (Fin 2), permAct β σ ∈ B := by
    intro β hβ σ
    have hact1 : permAct (![0, 2] : Fin 2 → ℤ) (Equiv.swap (0 : Fin 2) 1) = ![2, 0] := by
      ext i; fin_cases i <;> simp [permAct_apply]
    have hact2 : permAct (![2, 0] : Fin 2 → ℤ) (Equiv.swap (0 : Fin 2) 1) = ![0, 2] := by
      ext i; fin_cases i <;> simp [permAct_apply]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hβ ⊢
    rcases hβ with rfl | rfl <;> rcases perm_fin_two_eq σ with rfl | rfl <;>
      simp [hact1, hact2]
  have h14_mem1 : (![1, 4] : Fin 2 → ℤ) - permTuple 1 ∈ B := by
    have heq : (![1, 4] : Fin 2 → ℤ) - permTuple 1 = ![0, 2] := by
      ext i; fin_cases i <;> simp [permTuple_apply]
    rw [heq]
    simp [B]
  have h14_nmem : (![1, 4] : Fin 2 → ℤ) - permTuple (Equiv.swap (0 : Fin 2) 1) ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq) <;> have h0 := congrFun heq 0 <;> simp [permTuple_apply] at h0
  have h23_nmem : (![2, 3] : Fin 2 → ℤ) - permTuple 1 ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq) <;> have h0 := congrFun heq 0 <;> simp [permTuple_apply] at h0
  have h23_mem : (![2, 3] : Fin 2 → ℤ) - permTuple (Equiv.swap (0 : Fin 2) 1) ∈ B := by
    have heq : (![2, 3] : Fin 2 → ℤ) - permTuple (Equiv.swap (0 : Fin 2) 1) = ![0, 2] := by
      ext i; fin_cases i <;> simp [permTuple_apply]
    rw [heq]
    simp [B]
  have hne1423 : (![1, 4] : Fin 2 → ℤ) ≠ ![2, 3] := by
    intro heq
    have h0 := congrFun heq 0
    simp at h0
  have hsup : preLRSupport B = {![1, 4], ![2, 3]} := by
    ext γ
    rw [mem_preLRSupport_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨β, hβ, σ, rfl⟩, hγ⟩
      have hlt : β 0 + permTuple σ 0 < β 1 + permTuple σ 1 := hγ (by decide : (0 : Fin 2) < 1)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl <;> rcases perm_fin_two_eq σ with rfl | rfl
      · left; ext i; fin_cases i <;> simp [permTuple_apply]
      · right; ext i; fin_cases i <;> simp [permTuple_apply]
      · exfalso; simp [permTuple_apply] at hlt
      · exfalso; simp [permTuple_apply] at hlt
    · rintro (rfl | rfl)
      · refine ⟨⟨![0, 2], by simp [B], 1, ?_⟩,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        ext i; fin_cases i <;> simp [permTuple_apply]
      · refine ⟨⟨![0, 2], by simp [B], Equiv.swap (0 : Fin 2) 1, ?_⟩,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        ext i; fin_cases i <;> simp [permTuple_apply]
  have hmult14 : preLRMultiplicity B ![1, 4] = 1 := by
    rw [preLRMultiplicity_fin_two, ite_eq_left h14_mem1, ite_eq_right h14_nmem]
    norm_num
  have hmult23 : preLRMultiplicity B ![2, 3] = -1 := by
    rw [preLRMultiplicity_fin_two, ite_eq_right h23_nmem, ite_eq_left h23_mem]
    norm_num
  have hcoeffs : preLRCoeffs B = Finsupp.single ![1, 4] 1 + Finsupp.single ![2, 3] (-1) := by
    rw [preLRCoeffs_def, hsup, Finset.sum_pair hne1423, hmult14, hmult23]
  have hexp : ∑ β ∈ B, prePieriT h (0 + β) =
      (prePieriMatrix h 0 ![1, 4]).ncDet - (prePieriMatrix h 0 ![2, 3]).ncDet := by
    rw [sum_prePieriT_eq_sum_preLRCoeffs h B hB 0, hcoeffs,
      Finsupp.sum_add_index' (h := fun γ coeff ↦ coeff • (prePieriMatrix h 0 γ).ncDet)
        (fun _ ↦ zero_zsmul _) (fun _ m₁ m₂ ↦ add_zsmul _ m₁ m₂),
      Finsupp.sum_single_index (zero_zsmul _), Finsupp.sum_single_index (zero_zsmul _),
      one_smul, neg_one_smul, sub_eq_add_neg]
  have hnz : ∑ β ∈ B, prePieriT h (0 + β) ≠ 0 := by
    rw [hexp]
    intro heq
    rw [Matrix.ncDet_fin_two, Matrix.ncDet_fin_two] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [h, E01, E10, Matrix.mul_apply] at h00
  exact ⟨hnc, hcoeffs, hexp, hnz⟩

end Witnesses

end Papers.arxiv_2110_03108
