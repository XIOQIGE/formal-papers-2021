module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411 (v1),
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2102_07411.FiberNegation
public import Papers.arxiv_2102_07411.QuotientAlgebra

/-!
# Subalgebra Structure and Cyclotomic Evaluation for Fiber Characteristic Polynomials

This module formalizes the $\mathbb Q$-subalgebra structure on $\mathbf V_{n+1}$ with integer
structure constants, the closed-form formulas for the constant terms $c_{ij0}$, and the cyclotomic
evaluation equations of Michele Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$ and related
Polynomial Algebras* (`arXiv:2102.07411v1`), all proved under standard Lean axioms.

## Main declarations

- **Structure constants and partition identity**:
  `Papers.arxiv_2102_07411.fiberConstZero`,
  `Papers.arxiv_2102_07411.fiberConstZero_def`,
  `Papers.arxiv_2102_07411.fiberConstZero_nonneg`,
  `Papers.arxiv_2102_07411.fiberConstZero_comm`,
  `Papers.arxiv_2102_07411.fiberStructConst`,
  `Papers.arxiv_2102_07411.fiberStructConst_def`,
  `Papers.arxiv_2102_07411.fiberStructConst_nonneg`,
  `Papers.arxiv_2102_07411.fiberStructConst_comm`,
  `Papers.arxiv_2102_07411.fiberConstZero_add_mul_sum_fiberStructConst`.
- **The $(n + 1)$-dimensional subalgebra $\mathbf V_{n+1}$ (Lemma 2 part 2 & Theorem 1)**:
  `Papers.arxiv_2102_07411.fiberBasisQuot_succ_mul`,
  `Papers.arxiv_2102_07411.fiberBasisQuot_succ_mul_mem_fiberSubspace`,
  `Papers.arxiv_2102_07411.fiberSubalgebra`,
  `Papers.arxiv_2102_07411.mem_fiberSubalgebra_iff`,
  `Papers.arxiv_2102_07411.toSubmodule_fiberSubalgebra`,
  `Papers.arxiv_2102_07411.finrank_fiberSubalgebra`,
  `Papers.arxiv_2102_07411.eq_fiberConstZero_and_fiberStructConst_of_smul_eq`,
  `Papers.arxiv_2102_07411.eq_fiberConstZero_and_fiberStructConst_of_eq`,
  `Papers.arxiv_2102_07411.eq_int_fiberConstZero_and_fiberStructConst_of_eq`.
- **Closed-form formulas for $c_{ij0}$**:
  `Papers.arxiv_2102_07411.dvd_fiberConstZero`,
  `Papers.arxiv_2102_07411.fiberConstZero_le`,
  `Papers.arxiv_2102_07411.fiberConstZero_eq_zero_or_eq`,
  `Papers.arxiv_2102_07411.fiberConstZero_self_of_odd_prime_even_quot`,
  `Papers.arxiv_2102_07411.fiberConstZero_of_ne_of_odd_prime_even_quot`,
  `Papers.arxiv_2102_07411.fiberConstZero_self_of_odd_prime_odd_quot`,
  `Papers.arxiv_2102_07411.existsUnique_ne_fiberConstZero_eq_of_odd_prime_odd_quot`,
  `Papers.arxiv_2102_07411.odd_quot_of_prime_eq_two`,
  `Papers.arxiv_2102_07411.fiberConstZero_self_of_prime_eq_two`,
  `Papers.arxiv_2102_07411.fiberConstZero_of_ne_of_prime_eq_two`,
  `Papers.arxiv_2102_07411.two_le_of_prime_eq_two_of_dvd`,
  `Papers.arxiv_2102_07411.galoisField_exists_fiberSubalgebra_and_structConst`.
- **Cyclotomic evaluation identities (Section 3.2)**:
  `Papers.arxiv_2102_07411.eval_cyclotomic_eq_zero`,
  `Papers.arxiv_2102_07411.eval_powers_eq_zero`,
  `Papers.arxiv_2102_07411.eval_cyclotomicField_powers_eq_zero`,
  `Papers.arxiv_2102_07411.exists_isPrimitiveRoot_eval_cyclotomicField_eq_zero`.

## Source correspondence

- Section 2, Lemma 2 part 2 (``, `main.tex`, lines 235–269):
  `fiberBasisQuot_succ_mul_mem_fiberSubspace`.
- Section 2, Theorem 1 (`` and Equation ``, `main.tex`,
  lines 271–328): `fiberConstZero`, `fiberStructConst`,
  `fiberConstZero_add_mul_sum_fiberStructConst`, `fiberBasisQuot_succ_mul`, `fiberSubalgebra`,
  `finrank_fiberSubalgebra`, `eq_fiberConstZero_and_fiberStructConst_of_eq`,
  `eq_int_fiberConstZero_and_fiberStructConst_of_eq`, `fiberConstZero_eq_zero_or_eq`,
  `fiberConstZero_self_of_odd_prime_even_quot`, `fiberConstZero_of_ne_of_odd_prime_even_quot`,
  `fiberConstZero_self_of_odd_prime_odd_quot`,
  `existsUnique_ne_fiberConstZero_eq_of_odd_prime_odd_quot`, `odd_quot_of_prime_eq_two`,
  `fiberConstZero_self_of_prime_eq_two`, `fiberConstZero_of_ne_of_prime_eq_two`,
  `galoisField_exists_fiberSubalgebra_and_structConst`.
- Section 3.2, Equation `` (`main.tex`, lines 523–545):
  `eval_cyclotomic_eq_zero`, `eval_powers_eq_zero`, `eval_cyclotomicField_powers_eq_zero`,
  `exists_isPrimitiveRoot_eval_cyclotomicField_eq_zero`.
-/

public section

namespace Papers.arxiv_2102_07411

open scoped Papers.arxiv_2102_07411

/-! ### Structure constants and partition identity -/

section StructureConstants

variable {F : Type*} [Field F] [Finite F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
  {n : ℕ} (hn : n ∣ Nat.card F - 1)


/-- Integer constant-term structure coefficient $c_{ij0}$ counting pairs in
`charFiber γ hγ hn i × charFiber γ hγ hn j` summing to `0`. -/
noncomputable def fiberConstZero (i j : Fin n) : ℤ :=
  (cyclotomicPairCount γ hγ hn i j 0 : ℤ)

theorem fiberConstZero_def (i j : Fin n) :
    fiberConstZero γ hγ hn i j = (cyclotomicPairCount γ hγ hn i j 0 : ℤ) := by
  rw [fiberConstZero]

/-- Every constant-term coefficient `fiberConstZero γ hγ hn i j` is nonnegative. -/
theorem fiberConstZero_nonneg (i j : Fin n) : 0 ≤ fiberConstZero γ hγ hn i j :=
  Int.natCast_nonneg _

/-- Symmetry `fiberConstZero γ hγ hn i j = fiberConstZero γ hγ hn j i`. -/
theorem fiberConstZero_comm (i j : Fin n) :
    fiberConstZero γ hγ hn i j = fiberConstZero γ hγ hn j i := by
  rw [fiberConstZero_def, fiberConstZero_def, cyclotomicPairCount_comm]

/-- Integer structure constant $c_{ijk}$ counting pairs in
`charFiber γ hγ hn i × charFiber γ hγ hn j` summing to any fixed element (concretely
`(γ : F) ^ (k : ℕ)`) of `charFiber γ hγ hn k`. -/
noncomputable def fiberStructConst (i j k : Fin n) : ℤ :=
  (cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ)) : ℤ)

theorem fiberStructConst_def (i j k : Fin n) :
    fiberStructConst γ hγ hn i j k =
      (cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ)) : ℤ) := by
  rw [fiberStructConst]

/-- Every structure constant `fiberStructConst γ hγ hn i j k` is nonnegative. -/
theorem fiberStructConst_nonneg (i j k : Fin n) : 0 ≤ fiberStructConst γ hγ hn i j k :=
  Int.natCast_nonneg _

/-- Symmetry `fiberStructConst γ hγ hn i j k = fiberStructConst γ hγ hn j i k`. -/
theorem fiberStructConst_comm (i j k : Fin n) :
    fiberStructConst γ hγ hn i j k = fiberStructConst γ hγ hn j i k := by
  rw [fiberStructConst_def, fiberStructConst_def, cyclotomicPairCount_comm]

/-- Partition identity `c_{ij0} + s * ∑ k, c_{ijk} = s ^ 2` where `s = (Nat.card F - 1) / n`. -/
theorem fiberConstZero_add_mul_sum_fiberStructConst (i j : Fin n) :
    fiberConstZero γ hγ hn i j +
        ((Nat.card F - 1) / n : ℤ) * ∑ k : Fin n, fiberStructConst γ hγ hn i j k =
      ((Nat.card F - 1) / n : ℤ) ^ 2 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  let S : Fin n → Finset F := fun k ↦ (charFiber γ hγ hn k).toFinite.toFinset
  have hcard_S (k : Fin n) : (S k).card = (Nat.card F - 1) / n := by
    rw [← Set.ncard_eq_toFinset_card, ncard_charFiber]
  have hprod : (S i).card * (S j).card = ∑ u : F, cyclotomicPairCount γ hγ hn i j u := by
    rw [← Finset.card_product, Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := fun xy : F × F ↦ xy.1 + xy.2) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun u _ ↦
      (cyclotomicPairCount_eq_card_toFinset_filter γ hγ hn i j u).symm
  rw [hcard_S i, hcard_S j, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    ← biUnion_charFiber_toFinset γ hγ hn,
    Finset.sum_biUnion (pairwiseDisjoint_charFiber_toFinset γ hγ hn)] at hprod
  have hsum_fibers :
      (∑ k : Fin n, ∑ u ∈ S k, cyclotomicPairCount γ hγ hn i j u) =
        ((Nat.card F - 1) / n) *
          ∑ k : Fin n, cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        (∑ u ∈ S k, cyclotomicPairCount γ hγ hn i j u) =
          ∑ _u ∈ S k, cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ)) :=
      Finset.sum_congr rfl fun u hu ↦
        cyclotomicPairCount_eq_of_mem_charFiber γ hγ hn i j (by simpa [S] using hu)
    rw [hconst, Finset.sum_const, smul_eq_mul, hcard_S k]
  rw [hsum_fibers] at hprod
  have hint := congrArg (Nat.cast : ℕ → ℤ) hprod
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] at hint
  rw [← sq, natCast_div_natCard_sub_one F n] at hint
  rw [fiberConstZero_def]
  simp_rw [fiberStructConst_def]
  exact hint.symm

end StructureConstants

/-! ### Product expansion and the $(n + 1)$-dimensional subalgebra $\mathbf V_{n+1}$ -/

section SubalgebraStructure

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)
  {n : ℕ} (hn : n ∣ Nat.card F - 1)

/-- Exact expansion of the product of any two fiber basis elements `q_{i+1}` and `q_{j+1}` in
`CharPolyQuotient p m` in terms of `1` and `q_1, …, q_n` with integer structure constants
`fiberConstZero` and `fiberStructConst`. -/
theorem fiberBasisQuot_succ_mul (i j : Fin n) :
    fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (fiberConstZero γ hγ hn i j : CharPolyQuotient p m) +
        ∑ k : Fin n,
          (fiberStructConst γ hγ hn i j k : CharPolyQuotient p m) *
            fiberBasisQuot p γ hγ hm hn k.succ := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  let S : Fin n → Finset F := fun k ↦ (charFiber γ hγ hn k).toFinite.toFinset
  let e : F → CharPolyQuotient p m := fun β ↦ charPolyQuotientMk p m (elemMonomial p γ hγ hm β)
  have hquot (k : Fin n) : fiberBasisQuot p γ hγ hm hn k.succ = ∑ β ∈ S k, e β := by
    rw [fiberBasisQuot_succ, fiberCharPoly_eq_sum_toFinset, map_sum]
  rw [hquot i, hquot j, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [show ∀ xy : F × F, e xy.1 * e xy.2 = e (xy.1 + xy.2) from
    fun xy ↦ charPolyQuotientMk_elemMonomial_mul p γ hγ hm xy.1 xy.2]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun xy : F × F ↦ xy.1 + xy.2)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber (u : F) :
      (∑ xy ∈ (S i ×ˢ S j).filter (fun xy : F × F ↦ xy.1 + xy.2 = u), e (xy.1 + xy.2)) =
        (cyclotomicPairCount γ hγ hn i j u : CharPolyQuotient p m) * e u := by
    have hconst :
        (∑ xy ∈ (S i ×ˢ S j).filter (fun xy : F × F ↦ xy.1 + xy.2 = u), e (xy.1 + xy.2)) =
          ∑ _xy ∈ (S i ×ˢ S j).filter (fun xy : F × F ↦ xy.1 + xy.2 = u), e u :=
      Finset.sum_congr rfl fun xy hxy ↦ by rw [(Finset.mem_filter.mp hxy).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      cyclotomicPairCount_eq_card_toFinset_filter γ hγ hn i j u]
  simp_rw [hfiber]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  have he0 : e 0 = 1 := by dsimp only [e]; rw [elemMonomial_zero, map_one]
  rw [he0, mul_one, ← biUnion_charFiber_toFinset γ hγ hn,
    Finset.sum_biUnion (pairwiseDisjoint_charFiber_toFinset γ hγ hn)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [fiberConstZero_def, Int.cast_natCast]
  · have hsum_k :
        (∑ u ∈ S k, (cyclotomicPairCount γ hγ hn i j u : CharPolyQuotient p m) * e u) =
          ∑ u ∈ S k, (fiberStructConst γ hγ hn i j k : CharPolyQuotient p m) * e u :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [cyclotomicPairCount_eq_of_mem_charFiber γ hγ hn i j (by simpa [S] using hu),
          fiberStructConst_def, Int.cast_natCast]
    rw [hsum_k, ← Finset.mul_sum, hquot k]

/-- The product of any two fiber basis elements `q_{i+1}` and `q_{j+1}` in `CharPolyQuotient p m`
lies in the $(n + 1)$-dimensional subspace `fiberSubspace p γ hγ hm hn`. -/
theorem fiberBasisQuot_succ_mul_mem_fiberSubspace (i j : Fin n) :
    fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ ∈
      fiberSubspace p γ hγ hm hn := by
  rw [fiberBasisQuot_succ_mul]
  have h0 : (fiberConstZero γ hγ hn i j : CharPolyQuotient p m) ∈ fiberSubspace p γ hγ hm hn := by
    have hmem := zsmul_mem (fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn 0)
      (fiberConstZero γ hγ hn i j)
    rwa [fiberBasisQuot_zero, zsmul_eq_mul, mul_one] at hmem
  refine Submodule.add_mem _ h0 (Submodule.sum_mem _ fun k _ ↦ ?_)
  have hk := zsmul_mem (fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn k.succ)
    (fiberStructConst γ hγ hn i j k)
  rwa [zsmul_eq_mul] at hk

private lemma mul_mem_fiberSubspace {x y : CharPolyQuotient p m}
    (hx : x ∈ fiberSubspace p γ hγ hm hn) (hy : y ∈ fiberSubspace p γ hγ hm hn) :
    x * y ∈ fiberSubspace p γ hγ hm hn := by
  have hgen (a b : Fin (n + 1)) :
      fiberBasisQuot p γ hγ hm hn a * fiberBasisQuot p γ hγ hm hn b ∈
        fiberSubspace p γ hγ hm hn := by
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · rw [fiberBasisQuot_zero, one_mul]; exact fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn b
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · rw [fiberBasisQuot_zero, mul_one]
        exact fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn i.succ
      · exact fiberBasisQuot_succ_mul_mem_fiberSubspace p γ hγ hm hn i j
  rw [fiberSubspace_def] at hx hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv => obtain ⟨b, rfl⟩ := hv; exact hgen a b
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- The $(n + 1)$-dimensional $\mathbb Q$-subalgebra $\mathbf V_{n+1}$ of `CharPolyQuotient p m`
spanned by `1` and the fiber characteristic polynomials `q_1, …, q_n`. -/
noncomputable def fiberSubalgebra : Subalgebra ℚ (CharPolyQuotient p m) where
  carrier := fiberSubspace p γ hγ hm hn
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := by
    rw [← fiberBasisQuot_zero p γ hγ hm hn]
    exact fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn 0
  mul_mem' := mul_mem_fiberSubspace p γ hγ hm hn
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← fiberBasisQuot_zero p γ hγ hm hn]
    exact Submodule.smul_mem _ r (fiberBasisQuot_mem_fiberSubspace p γ hγ hm hn 0)

@[simp, grind =]
theorem mem_fiberSubalgebra_iff {x : CharPolyQuotient p m} :
    x ∈ fiberSubalgebra p γ hγ hm hn ↔ x ∈ fiberSubspace p γ hγ hm hn :=
  Iff.rfl

@[simp]
theorem toSubmodule_fiberSubalgebra :
    (fiberSubalgebra p γ hγ hm hn).toSubmodule = fiberSubspace p γ hγ hm hn := by
  ext x
  exact mem_fiberSubalgebra_iff p γ hγ hm hn

/-- The $\mathbb Q$-subalgebra `fiberSubalgebra p γ hγ hm hn` has $\mathbb Q$-dimension `n + 1`. -/
theorem finrank_fiberSubalgebra :
    Module.finrank ℚ (fiberSubalgebra p γ hγ hm hn) = n + 1 := by
  let e : fiberSubalgebra p γ hγ hm hn ≃ₗ[ℚ] fiberSubspace p γ hγ hm hn :=
    { toFun := fun x ↦ ⟨x.1, (mem_fiberSubalgebra_iff p γ hγ hm hn).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_fiberSubalgebra_iff p γ hγ hm hn).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, finrank_fiberSubspace]

/-- Uniqueness of rational scalar coefficients in the expansion of
`fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ`. -/
theorem eq_fiberConstZero_and_fiberStructConst_of_smul_eq {i j : Fin n} {c₀ : ℚ} {c : Fin n → ℚ}
    (heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      c₀ • 1 + ∑ k : Fin n, c k • fiberBasisQuot p γ hγ hm hn k.succ) :
    c₀ = fiberConstZero γ hγ hn i j ∧ ∀ k : Fin n, c k = fiberStructConst γ hγ hn i j k := by
  have hexp := fiberBasisQuot_succ_mul p γ hγ hm hn i j
  have hcast0 : (fiberConstZero γ hγ hn i j : CharPolyQuotient p m) =
      (fiberConstZero γ hγ hn i j : ℚ) • 1 := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]
  have hcastk (k : Fin n) :
      (fiberStructConst γ hγ hn i j k : CharPolyQuotient p m) *
          fiberBasisQuot p γ hγ hm hn k.succ =
        (fiberStructConst γ hγ hn i j k : ℚ) • fiberBasisQuot p γ hγ hm hn k.succ := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rw [hcast0] at hexp
  simp_rw [hcastk] at hexp
  let d : Fin (n + 1) → ℚ :=
    Fin.cases (c₀ - fiberConstZero γ hγ hn i j) (fun k ↦ c k - fiberStructConst γ hγ hn i j k)
  have hsum : ∑ r : Fin (n + 1), d r • fiberBasisQuot p γ hγ hm hn r = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cases_zero, Fin.cases_succ, fiberBasisQuot_zero, sub_smul,
      Finset.sum_sub_distrib]
    have hrearr :
        c₀ • (1 : CharPolyQuotient p m) - (fiberConstZero γ hγ hn i j : ℚ) • 1 +
            ((∑ k : Fin n, c k • fiberBasisQuot p γ hγ hm hn k.succ) -
              ∑ k : Fin n,
                (fiberStructConst γ hγ hn i j k : ℚ) • fiberBasisQuot p γ hγ hm hn k.succ) =
          (c₀ • 1 + ∑ k : Fin n, c k • fiberBasisQuot p γ hγ hm hn k.succ) -
            ((fiberConstZero γ hγ hn i j : ℚ) • 1 +
              ∑ k : Fin n,
                (fiberStructConst γ hγ hn i j k : ℚ) • fiberBasisQuot p γ hγ hm hn k.succ) := by
      abel
    rw [hrearr, ← heq, ← hexp, sub_self]
  have hd := Fintype.linearIndependent_iff.mp (linearIndependent_fiberBasisQuot p γ hγ hm hn) d hsum
  exact ⟨sub_eq_zero.mp (hd 0), fun k ↦ sub_eq_zero.mp (hd k.succ)⟩

/-- Uniqueness of rational `algebraMap` coefficients in the expansion of
`fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ`. -/
theorem eq_fiberConstZero_and_fiberStructConst_of_eq {i j : Fin n} {c₀ : ℚ} {c : Fin n → ℚ}
    (heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      algebraMap ℚ (CharPolyQuotient p m) c₀ +
        ∑ k : Fin n,
          algebraMap ℚ (CharPolyQuotient p m) (c k) * fiberBasisQuot p γ hγ hm hn k.succ) :
    c₀ = fiberConstZero γ hγ hn i j ∧ ∀ k : Fin n, c k = fiberStructConst γ hγ hn i j k := by
  apply eq_fiberConstZero_and_fiberStructConst_of_smul_eq p γ hγ hm hn
  rw [heq, Algebra.algebraMap_eq_smul_one]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ (Algebra.smul_def (c k) _).symm)

/-- Uniqueness of integer structure constants in the expansion of
`fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ`. -/
theorem eq_int_fiberConstZero_and_fiberStructConst_of_eq {i j : Fin n} {c₀ : ℤ} {c : Fin n → ℤ}
    (heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (c₀ : CharPolyQuotient p m) +
        ∑ k : Fin n, (c k : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn k.succ) :
    c₀ = fiberConstZero γ hγ hn i j ∧ ∀ k : Fin n, c k = fiberStructConst γ hγ hn i j k := by
  have hrat : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      algebraMap ℚ (CharPolyQuotient p m) (c₀ : ℚ) +
        ∑ k : Fin n,
          algebraMap ℚ (CharPolyQuotient p m) (c k : ℚ) * fiberBasisQuot p γ hγ hm hn k.succ := by
    simpa only [map_intCast] using heq
  obtain ⟨h0, hk⟩ := eq_fiberConstZero_and_fiberStructConst_of_eq p γ hγ hm hn hrat
  exact ⟨Int.cast_injective h0, fun k ↦ Int.cast_injective (hk k)⟩

end SubalgebraStructure

/-! ### Explicit formulas for the constant-term structure constants $c_{ij0}$ -/

section ConstantTermFormulas

section GeneralConstantTermBounds

variable {F : Type*} [Field F] [Finite F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
  {n : ℕ} (hn : n ∣ Nat.card F - 1)

private lemma cyclotomicPairCount_zero_eq_ncard_neg_mem (i j : Fin n) :
    cyclotomicPairCount γ hγ hn i j 0 =
      {x : F | x ∈ charFiber γ hγ hn i ∧ -x ∈ charFiber γ hγ hn j}.ncard := by
  rw [cyclotomicPairCount_def]
  let g : F → F × F := fun x ↦ (x, -x)
  have hinj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).1
  have himg : g '' {x : F | x ∈ charFiber γ hγ hn i ∧ -x ∈ charFiber γ hγ hn j} =
      {xy : F × F | xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧
        xy.1 + xy.2 = 0} := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, g, Prod.mk.injEq]
    refine ⟨fun ⟨a, ⟨ha, hna⟩, hx, hy⟩ ↦ ⟨hx ▸ ha, hy ▸ hna, hx ▸ hy ▸ add_neg_cancel a⟩, ?_⟩
    rintro ⟨hx, hy, hxy⟩
    have hy_eq : y = -x := eq_neg_of_add_eq_zero_right hxy
    exact ⟨x, ⟨hx, hy_eq ▸ hy⟩, rfl, hy_eq.symm⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

private lemma fiberConstZero_eq_of_forall_neg_mem {i j : Fin n}
    (hneg : ∀ x ∈ charFiber γ hγ hn i, -x ∈ charFiber γ hγ hn j) :
    fiberConstZero γ hγ hn i j = ((Nat.card F - 1) / n : ℤ) := by
  rw [fiberConstZero_def, cyclotomicPairCount_zero_eq_ncard_neg_mem]
  have hset : {x : F | x ∈ charFiber γ hγ hn i ∧ -x ∈ charFiber γ hγ hn j} =
      charFiber γ hγ hn i :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hneg x hx⟩⟩
  rw [hset, ncard_charFiber, natCast_div_natCard_sub_one F n]

private lemma fiberConstZero_eq_zero_of_forall_neg_notMem {i j : Fin n}
    (hnot : ∀ x ∈ charFiber γ hγ hn i, -x ∉ charFiber γ hγ hn j) :
    fiberConstZero γ hγ hn i j = 0 := by
  rw [fiberConstZero_def, cyclotomicPairCount_zero_eq_ncard_neg_mem]
  have hset : {x : F | x ∈ charFiber γ hγ hn i ∧ -x ∈ charFiber γ hγ hn j} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hnot x hx.1 hx.2
  rw [hset, Set.ncard_empty, Nat.cast_zero]

/-- The fiber size `(Nat.card F - 1) / n` divides every constant-term coefficient
`fiberConstZero γ hγ hn i j`. -/
theorem dvd_fiberConstZero (i j : Fin n) :
    ((Nat.card F - 1) / n : ℤ) ∣ fiberConstZero γ hγ hn i j := by
  have hrel := fiberConstZero_add_mul_sum_fiberStructConst γ hγ hn i j
  refine ⟨((Nat.card F - 1) / n : ℤ) - ∑ k : Fin n, fiberStructConst γ hγ hn i j k, ?_⟩
  rw [mul_sub, ← sq, ← hrel, add_sub_cancel_right]

/-- Upper bound `fiberConstZero γ hγ hn i j ≤ (Nat.card F - 1) / n`. -/
theorem fiberConstZero_le (i j : Fin n) :
    fiberConstZero γ hγ hn i j ≤ ((Nat.card F - 1) / n : ℤ) := by
  rw [fiberConstZero_def, cyclotomicPairCount_zero_eq_ncard_neg_mem,
    ← natCast_div_natCard_sub_one F n, Int.ofNat_le, ← ncard_charFiber γ hγ hn i]
  exact Set.ncard_le_ncard (fun _ hx ↦ hx.1) (Set.toFinite _)

/-- Dichotomy for constant-term structure constants: for all `i, j : Fin n`,
`fiberConstZero γ hγ hn i j` equals either `0` or `(Nat.card F - 1) / n`. -/
theorem fiberConstZero_eq_zero_or_eq (i j : Fin n) :
    fiberConstZero γ hγ hn i j = 0 ∨
      fiberConstZero γ hγ hn i j = ((Nat.card F - 1) / n : ℤ) := by
  obtain ⟨t, ht⟩ := dvd_fiberConstZero γ hγ hn i j
  have hs_pos : (0 : ℤ) < ((Nat.card F - 1) / n : ℤ) := by
    rw [← natCast_div_natCard_sub_one F n]
    exact Int.natCast_pos.mpr (div_pos_of_dvd_natCard_sub_one hn)
  have hnonneg : 0 ≤ fiberConstZero γ hγ hn i j := fiberConstZero_nonneg γ hγ hn i j
  have hle : fiberConstZero γ hγ hn i j ≤ ((Nat.card F - 1) / n : ℤ) :=
    fiberConstZero_le γ hγ hn i j
  rw [ht] at hnonneg hle ⊢
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right hnonneg hs_pos
  have ht1 : t ≤ 1 := by
    by_contra hgt
    have ht2 : 2 ≤ t := by omega
    have hmul : 2 * ((Nat.card F - 1) / n : ℤ) ≤ ((Nat.card F - 1) / n : ℤ) * t := by nlinarith
    linarith
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact Or.inl (mul_zero _)
  · exact Or.inr (mul_one _)

end GeneralConstantTermBounds

section OddPrimeFormulas

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [CharP F p]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1)

/-- When `p` is odd and `(Nat.card F - 1) / n` is even, `c_{ii0} = (Nat.card F - 1) / n` for every
`i : Fin n`. -/
theorem fiberConstZero_self_of_odd_prime_even_quot (hp : Odd p)
    (hs : Even ((Nat.card F - 1) / n)) (i : Fin n) :
    fiberConstZero γ hγ hn i i = ((Nat.card F - 1) / n : ℤ) :=
  fiberConstZero_eq_of_forall_neg_mem γ hγ hn fun _ hx ↦
    neg_mem_charFiber_of_even p γ hγ hn hp hs hx

/-- When `p` is odd and `(Nat.card F - 1) / n` is even, `c_{ij0} = 0` whenever `j ≠ i`. -/
theorem fiberConstZero_of_ne_of_odd_prime_even_quot (hp : Odd p)
    (hs : Even ((Nat.card F - 1) / n)) {i j : Fin n} (hij : j ≠ i) :
    fiberConstZero γ hγ hn i j = 0 :=
  fiberConstZero_eq_zero_of_forall_neg_notMem γ hγ hn fun _ hx hnx ↦
    Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hij) hnx
      (neg_mem_charFiber_of_even p γ hγ hn hp hs hx)

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, `c_{ii0} = 0` for every `i : Fin n`. -/
theorem fiberConstZero_self_of_odd_prime_odd_quot (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / n)) (i : Fin n) :
    fiberConstZero γ hγ hn i i = 0 := by
  obtain ⟨j, ⟨hji, hj_neg⟩, _⟩ := existsUnique_ne_charFiber_neg_of_odd p γ hγ hn hp hs i
  exact fiberConstZero_eq_zero_of_forall_neg_notMem γ hγ hn fun x hx hnx ↦
    Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hji) (hj_neg x hx) hnx

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, for each `i : Fin n` there exists a unique
`j : Fin n` with `j ≠ i` and `c_{ij0} = (Nat.card F - 1) / n` (while `c_{ik0} = 0` for all other
`k`). -/
theorem existsUnique_ne_fiberConstZero_eq_of_odd_prime_odd_quot (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / n)) (i : Fin n) :
    ∃! j : Fin n, j ≠ i ∧ fiberConstZero γ hγ hn i j = ((Nat.card F - 1) / n : ℤ) := by
  obtain ⟨j, ⟨hji, hj_neg⟩, _⟩ := existsUnique_ne_charFiber_neg_of_odd p γ hγ hn hp hs i
  refine ⟨j, ⟨hji, fiberConstZero_eq_of_forall_neg_mem γ hγ hn hj_neg⟩, fun j' ⟨_, hj'eq⟩ ↦ ?_⟩
  by_contra hjj'
  have hzero : fiberConstZero γ hγ hn i j' = 0 :=
    fiberConstZero_eq_zero_of_forall_neg_notMem γ hγ hn fun x hx hnx ↦
      Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hjj') hnx (hj_neg x hx)
  have hs_pos : (0 : ℤ) < ((Nat.card F - 1) / n : ℤ) := by
    rw [← natCast_div_natCard_sub_one F n]
    exact Int.natCast_pos.mpr (div_pos_of_dvd_natCard_sub_one hn)
  linarith

end OddPrimeFormulas

section PrimeTwoFormulas

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [CharP F p]

/-- When `p = 2` and `n ∣ Nat.card F - 1`, the fiber size `(Nat.card F - 1) / n` is always odd. -/
theorem odd_quot_of_prime_eq_two {n : ℕ} (hp : p = 2) (hn : n ∣ Nat.card F - 1) :
    Odd ((Nat.card F - 1) / n) := by
  subst hp
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hm_pos : 0 < Module.finrank (ZMod 2) F := finrank_zmod_pos 2 F
  have hcard : Nat.card F = 2 ^ Module.finrank (ZMod 2) F :=
    natCard_eq_pow_of_finrank 2 (F := F) rfl
  have heven_card : Even (Nat.card F) := hcard ▸ Even.pow_of_ne_zero even_two hm_pos.ne'
  have hpos : 1 ≤ Nat.card F - 1 := one_le_natCard_sub_one F
  have hodd_sub : Odd (Nat.card F - 1) := by
    obtain ⟨t, ht⟩ := heven_card
    exact ⟨t - 1, by omega⟩
  rw [← Nat.mul_div_cancel' hn] at hodd_sub
  exact (Nat.odd_mul.mp hodd_sub).2

/-- When `p = 2`, `c_{ii0} = (Nat.card F - 1) / n` for every `i : Fin n`. -/
theorem fiberConstZero_self_of_prime_eq_two (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (hp : p = 2) (i : Fin n) :
    fiberConstZero γ hγ hn i i = ((Nat.card F - 1) / n : ℤ) := by
  subst hp
  exact fiberConstZero_eq_of_forall_neg_mem γ hγ hn fun x hx ↦ by
    rwa [neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_of_char_two x)]

/-- When `p = 2`, `c_{ij0} = 0` whenever `j ≠ i`. -/
theorem fiberConstZero_of_ne_of_prime_eq_two (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (hp : p = 2) {i j : Fin n} (hij : j ≠ i) :
    fiberConstZero γ hγ hn i j = 0 := by
  subst hp
  exact fiberConstZero_eq_zero_of_forall_neg_notMem γ hγ hn fun x hx hnx ↦
    add_ne_zero_of_mem_charFiber_ne γ hγ hn hij.symm hx
      (by rwa [neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_of_char_two x)] at hnx)
      (add_self_eq_zero_of_char_two x)

end PrimeTwoFormulas

/-- If `p = 2`, `0 < m`, and `2 ≤ n` divides `p ^ m - 1`, then `2 ≤ m`. -/
theorem two_le_of_prime_eq_two_of_dvd {p m n : ℕ} (hp : p = 2) (hm : 0 < m) (hn2 : 2 ≤ n)
    (hn : n ∣ p ^ m - 1) : 2 ≤ m := by
  subst hp
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  have hle : n ≤ 1 := Nat.le_of_dvd (by decide) hn
  omega

/-- Combined statement on `GaloisField p m`: for a prime `p`, extension degree `m > 0`, and
divisor `2 ≤ n` of `p ^ m - 1`, there exists a primitive generator `γ : (GaloisField p m)ˣ` such
that `fiberSubalgebra` has $\mathbb Q$-dimension `n + 1`, the basis products expand with integer
coefficients `fiberConstZero` and `fiberStructConst`, and the constant terms `fiberConstZero`
satisfy the odd-prime and `p = 2` formulas (with `2 ≤ m` forced automatically when `p = 2`). -/
theorem galoisField_exists_fiberSubalgebra_and_structConst (p m n : ℕ) [Fact p.Prime]
    (hm : 0 < m) (hn2 : 2 ≤ n) (hn : n ∣ p ^ m - 1) :
    ∃ (γ : (GaloisField p m)ˣ) (hγ : Subgroup.zpowers γ = ⊤)
      (hn' : n ∣ Nat.card (GaloisField p m) - 1),
      Module.finrank ℚ (fiberSubalgebra p γ hγ (GaloisField.finrank p hm.ne') hn') = n + 1 ∧
        (∀ i j : Fin n,
          fiberBasisQuot p γ hγ (GaloisField.finrank p hm.ne') hn' i.succ *
            fiberBasisQuot p γ hγ (GaloisField.finrank p hm.ne') hn' j.succ =
            (fiberConstZero γ hγ hn' i j : CharPolyQuotient p m) +
              ∑ k : Fin n,
                (fiberStructConst γ hγ hn' i j k : CharPolyQuotient p m) *
                  fiberBasisQuot p γ hγ (GaloisField.finrank p hm.ne') hn' k.succ) ∧
        (Odd p → Even ((p ^ m - 1) / n) →
          ∀ i : Fin n, fiberConstZero γ hγ hn' i i = ((p ^ m - 1) / n : ℤ) ∧
            ∀ j : Fin n, j ≠ i → fiberConstZero γ hγ hn' i j = 0) ∧
        (Odd p → Odd ((p ^ m - 1) / n) →
          ∀ i : Fin n, fiberConstZero γ hγ hn' i i = 0 ∧
            ∃! j : Fin n, j ≠ i ∧ fiberConstZero γ hγ hn' i j = ((p ^ m - 1) / n : ℤ)) ∧
        (p = 2 → 2 ≤ m ∧ Odd ((p ^ m - 1) / n) ∧
          ∀ i : Fin n, fiberConstZero γ hγ hn' i i = ((p ^ m - 1) / n : ℤ) ∧
            ∀ j : Fin n, j ≠ i → fiberConstZero γ hγ hn' i j = 0) := by
  obtain ⟨γ, hγ⟩ := exists_zpowers_eq_top (GaloisField p m)
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm.ne'
  have hfin : Module.finrank (ZMod p) (GaloisField p m) = m := GaloisField.finrank p hm.ne'
  have hn' : n ∣ Nat.card (GaloisField p m) - 1 := hcard.symm ▸ hn
  have hquot_int : ((Nat.card (GaloisField p m) - 1) / n : ℤ) = ((p ^ m - 1) / n : ℤ) := by
    rw [hcard, Nat.cast_pow]
  refine ⟨γ, hγ, hn', finrank_fiberSubalgebra p γ hγ hfin hn',
    fiberBasisQuot_succ_mul p γ hγ hfin hn', ?_, ?_, ?_⟩
  · intro hp hs i
    have hs' : Even ((Nat.card (GaloisField p m) - 1) / n) := hcard.symm ▸ hs
    exact ⟨hquot_int ▸ fiberConstZero_self_of_odd_prime_even_quot γ hγ hn' hp hs' i,
      fun j hji ↦ fiberConstZero_of_ne_of_odd_prime_even_quot γ hγ hn' hp hs' hji⟩
  · intro hp hs i
    have hs' : Odd ((Nat.card (GaloisField p m) - 1) / n) := hcard.symm ▸ hs
    refine ⟨fiberConstZero_self_of_odd_prime_odd_quot γ hγ hn' hp hs' i, ?_⟩
    simpa only [hquot_int] using
      existsUnique_ne_fiberConstZero_eq_of_odd_prime_odd_quot γ hγ hn' hp hs' i
  · intro hp2
    have hodd : Odd ((p ^ m - 1) / n) := hcard ▸ odd_quot_of_prime_eq_two hp2 hn'
    exact ⟨two_le_of_prime_eq_two_of_dvd hp2 hm hn2 hn, hodd, fun i ↦
      ⟨hquot_int ▸ fiberConstZero_self_of_prime_eq_two γ hγ hn' hp2 i,
        fun j hji ↦ fiberConstZero_of_ne_of_prime_eq_two γ hγ hn' hp2 hji⟩⟩

end ConstantTermFormulas

/-! ### Cyclotomic evaluation identities -/

section CyclotomicEvaluation

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)
  {n : ℕ} (hn : n ∣ Nat.card F - 1)

/-- Evaluating the product expansion at any tuple `u : Fin m → K` of $p$-th roots of unity in a
commutative $\mathbb Q$-algebra `K` yields the linear relation
`c_{ij0} + ∑ k, c_{ijk} * q_{k+1}(u) - q_{i+1}(u) * q_{j+1}(u) = 0`. -/
theorem eval_cyclotomic_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K] (u : Fin m → K)
    (hu : ∀ r : Fin m, u r ^ p = 1) (i j : Fin n) :
    (fiberConstZero γ hγ hn i j : K) +
        ∑ k : Fin n,
          (fiberStructConst γ hγ hn i j k : K) *
            MvPolynomial.aeval u (fiberCharPoly p γ hγ hm hn k) -
      MvPolynomial.aeval u (fiberCharPoly p γ hγ hm hn i) *
        MvPolynomial.aeval u (fiberCharPoly p γ hγ hm hn j) = 0 := by
  have hmap := congrArg (charPolyQuotientEval u hu) (fiberBasisQuot_succ_mul p γ hγ hm hn i j)
  simp only [map_mul, map_add, map_sum, map_intCast, fiberBasisQuot_succ,
    charPolyQuotientEval_mk] at hmap
  exact sub_eq_zero.mpr hmap.symm

/-- Specialization of `eval_cyclotomic_eq_zero` to componentwise powers `r ↦ ζ ^ idx r` of any
$p$-th root of unity `ζ` (`ζ ^ p = 1`) in a commutative $\mathbb Q$-algebra `K`. -/
theorem eval_powers_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K] {ζ : K} (hζ : ζ ^ p = 1)
    (idx : Fin m → ℕ) (i j : Fin n) :
    (fiberConstZero γ hγ hn i j : K) +
        ∑ k : Fin n,
          (fiberStructConst γ hγ hn i j k : K) *
            MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn k) -
      MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn i) *
        MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn j) = 0 := by
  refine eval_cyclotomic_eq_zero p γ hγ hm hn (fun r ↦ ζ ^ idx r) (fun r ↦ ?_) i j
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

/-- Cyclotomic field evaluation identity in `CyclotomicField p ℚ`: for any primitive $p$-th root of
unity `ζ : CyclotomicField p ℚ` and exponent tuple `idx : Fin m → ℕ`, evaluating at
`u = (ζ ^ idx 0, …, ζ ^ idx (m - 1))` annihilates
`c_{ij0} + ∑ k, c_{ijk} * q_{k+1}(u) - q_{i+1}(u) * q_{j+1}(u)`. -/
theorem eval_cyclotomicField_powers_eq_zero {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (idx : Fin m → ℕ) (i j : Fin n) :
    (fiberConstZero γ hγ hn i j : CyclotomicField p ℚ) +
        ∑ k : Fin n,
          (fiberStructConst γ hγ hn i j k : CyclotomicField p ℚ) *
            MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn k) -
      MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn i) *
        MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn j) = 0 :=
  eval_powers_eq_zero p γ hγ hm hn hζ.pow_eq_one idx i j

/-- Existence of a primitive $p$-th root of unity `ζ : CyclotomicField p ℚ` witnessing the
cyclotomic evaluation identity for all exponent tuples `idx : Fin m → ℕ` and fiber pairs
`i, j : Fin n`. -/
theorem exists_isPrimitiveRoot_eval_cyclotomicField_eq_zero :
    ∃ ζ : CyclotomicField p ℚ, IsPrimitiveRoot ζ p ∧
      ∀ (idx : Fin m → ℕ) (i j : Fin n),
        (fiberConstZero γ hγ hn i j : CyclotomicField p ℚ) +
            ∑ k : Fin n,
              (fiberStructConst γ hγ hn i j k : CyclotomicField p ℚ) *
                MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn k) -
          MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn i) *
            MvPolynomial.aeval (fun r : Fin m ↦ ζ ^ idx r) (fiberCharPoly p γ hγ hm hn j) =
          0 := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have _ : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension p ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton p) (Fact.out : p.Prime).ne_zero
  exact ⟨ζ, hζ, fun idx i j ↦ eval_cyclotomicField_powers_eq_zero p γ hγ hm hn hζ idx i j⟩

end CyclotomicEvaluation

end Papers.arxiv_2102_07411
