module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edita Pelantová, Tomáš Vávra, "On
   positional representation of integer vectors", arXiv:2103.02599,
   https://arxiv.org/abs/2103.02599, DOI: https://doi.org/10.1016/j.laa.2021.10.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02599.Defs

/-!
# Positional Representation of Integer Vectors: Denominator Characterization

Structural properties of finite positional representation sets `intPosFinSet` when they
cover the integer lattice `ℤ^m`, and exact characterization of when `intPosFinSet` (or
`intZPowLattice`) equals the full denominator lattice `ratDenomLattice m M.det`.

1. **Shift invariance and lattice collapse**: when `Set.range (intCastVec (ι := ι))` is
   contained in `intPosFinSet hM D`, the representation set coincides with `intZPowLattice M hM`
   and therefore forms an additive subgroup of `ι → ℝ`.
2. **Basis-vector denominator criterion**: the forward implication from
   `intPosFinSet hM D = ratDenomLattice m M.det` to each scaled standard basis vector
   `(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lying in `(M ^ (-ℓ)) *ᵥ ℤ^m` holds
   unconditionally, as does the equivalence for `intZPowLattice M hM`; when
   `Set.range intCastVec ⊆ intPosFinSet hM D`, the full equivalence holds for `intPosFinSet hM D`
   (and fails without `ℤ^m ⊆ intPosFinSet hM D` on the canonical binary system `M = (2)`,
   `D = {0, 1}`).
3. **Power-divisibility and modular nilpotence characterization**: since divisibility of a column
   by `M.det` persists for all higher powers, when `Set.range intCastVec ⊆ intPosFinSet hM D` (and
   unconditionally for `intZPowLattice M hM`), equality with `ratDenomLattice m M.det` holds if and
   only if `M ^ ℓ` has all entries divisible by `M.det` for some `ℓ : ℕ`, equivalently
   `(M ^ ℓ).map (Int.castRingHom (ZMod M.det.natAbs)) = 0`. In the unimodular case `|M.det| = 1`,
   `intPosFinSet hM D` collapses to `Set.range intCastVec`.
4. **Two-dimensional sanity witnesses**: explicit `2 × 2` integer matrices illustrating both sides
   of the dichotomy (`[[2, 1], [2, 2]]` with determinant `2` and square zero modulo `2`, versus
   `[[1, 2], [2, 2]]` with determinant `-2` and `(1/2, 0)` non-representable for every digit set).

## Main declarations

* `realZPow_mulVec_mem_intPosFinSet_iff`
* `intZPowLattice_eq_intPosFinSet_of_subset`
* `zero_mem_intPosFinSet`, `intPosFinSet_neg_mem`, `intPosFinSet_add_mem`,
  `intPosFinSet_sub_mem`, `intPosFinSetAddSubgroup`,
  `coe_intPosFinSetAddSubgroup`, `mem_intPosFinSetAddSubgroup_iff`,
  `sum_mem_intPosFinSet`
* `basisVec_inv_det_mem_neg_pow_iff`, `dvd_pow_col_of_le`
* `basisVec_mem_of_intPosFinSet_eq_ratDenomLattice`,
  `intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem`,
  `intZPowLattice_eq_ratDenomLattice_iff_basisVec_mem`,
  `not_claimC1_without_intRange_subset`
* `map_zmod_eq_zero_iff_dvd`
* `intPosFinSet_eq_ratDenomLattice_iff_pow_dvd`,
  `intPosFinSet_eq_ratDenomLattice_iff_pow_zmod`,
  `intPosFinSet_eq_ratDenomLattice_iff_pow_dvd_finset`,
  `intZPowLattice_eq_ratDenomLattice_iff_pow_dvd`
* `intPosFinSet_eq_intRange_of_abs_det_eq_one`,
  `intPosFinSet_eq_intRange_of_det_eq_one_or_neg_one`
* `exampleNilpotentModDetMatrix`, `exampleIdempotentModDetMatrix`,
  `exampleNilpotentModDetMatrix_det`, `exampleIdempotentModDetMatrix_det`,
  `exampleNilpotentModDetMatrix_det_ne_zero`,
  `exampleIdempotentModDetMatrix_det_ne_zero`,
  `exampleNilpotentModDetMatrix_sq_dvd`, `exampleNilpotentModDetMatrix_sq_zmod`,
  `exampleNilpotentModDetMatrix_univ_eq_ratDenomLattice`,
  `exampleIdempotentModDetMatrix_not_dvd_pow`,
  `half_basis_not_mem_exampleIdempotentModDetMatrix_intPosFinSet`,
  `exampleIdempotentModDetMatrix_intPosFinSet_ne_ratDenomLattice`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.02599`):
* Section 2, Corollary 2 (lines 215–219, first part):
  `intZPowLattice_eq_intPosFinSet_of_subset`.
* Section 4, Lemma 14 (lines 732–740):
  - Item (1) image equality is `image_realZPow_mulVec_intPosFinSet` in
    `Papers/arxiv-2103.02599/Defs.lean`; the membership equivalence is
    `realZPow_mulVec_mem_intPosFinSet_iff`.
  - Item (2) inclusion is `intPosFinSet_subset_ratDenomLattice` in
    `Papers/arxiv-2103.02599/Defs.lean`.
  - Item (3) subgroup closure: `zero_mem_intPosFinSet`, `intPosFinSet_neg_mem`,
    `intPosFinSet_add_mem`, `intPosFinSet_sub_mem`,
    `intPosFinSetAddSubgroup`, `sum_mem_intPosFinSet`.
* Section 4, Claim 15 (lines 755–768):
  `basisVec_mem_of_intPosFinSet_eq_ratDenomLattice` (unconditional `⇒` direction),
  `intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem` (sharp equivalence under
  `ℤ^m ⊆ Fin_D(M)`), `intZPowLattice_eq_ratDenomLattice_iff_basisVec_mem` (unconditional
  lattice equivalence), and `not_claimC1_without_intRange_subset`.
* Section 4, Theorem 16 (lines 772–782):
  `intPosFinSet_eq_ratDenomLattice_iff_pow_dvd`,
  `intPosFinSet_eq_ratDenomLattice_iff_pow_zmod`,
  `intZPowLattice_eq_ratDenomLattice_iff_pow_dvd`,
  `intPosFinSet_eq_intRange_of_abs_det_eq_one`, and
  `intPosFinSet_eq_intRange_of_det_eq_one_or_neg_one`. Notice that `D : Set (Fin m → ℤ)`
  generalizes finite digit sets without an unused `D.Finite` assumption;
  `intPosFinSet_eq_ratDenomLattice_iff_pow_dvd_finset` records the `Finset` specialization.
* Section 4, Example 17 (lines 791–798): `exampleNilpotentModDetMatrix` and
  `exampleIdempotentModDetMatrix` with their algebraic and representation properties.

## Formalization notes

In Section 4, Claim 15 (`main.tex`, line 755 of
`arXiv:2103.02599`) leaves implicit the hypothesis `ℤ^m ⊆ Fin_D(M)` that is invoked in its `(⇐)`
proof via Lemma 14(3) on line 764 and stated explicitly in Theorem 16 on
line 772. As illustrated on the canonical binary base `M = (2)` (`Δ = 2`) with digit set
`D = {0, 1}` discussed by the authors on line 742, the right-hand condition `(1 / Δ) e₁ ∈ M⁻¹(ℤ)`
holds while `-1 ∉ Fin_D(M)` (`not_claimC1_without_intRange_subset`). The `(⇒)` direction
holds unconditionally (`basisVec_mem_of_intPosFinSet_eq_ratDenomLattice`), the equivalence
for `⋃_{n ∈ ℤ} M^n ℤ^m` holds unconditionally
(`intZPowLattice_eq_ratDenomLattice_iff_basisVec_mem`), and the equivalence for `Fin_D(M)`
holds with `ℤ^m ⊆ Fin_D(M)` made explicit
(`intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem`).
-/

@[expose] public section

namespace Papers.arxiv_2103_02599

open Matrix

/-! ### 1. Shift invariance, lattice collapse, and subgroup closure -/

section StructuralProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in `intPosFinSet hM D` is invariant under multiplication by any integer power
of `M`. -/
theorem realZPow_mulVec_mem_intPosFinSet_iff {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    (D : Set (ι → ℤ)) (k : ℤ) (x : ι → ℝ) :
    realZPow (intMap_det_ne_zero hM) k *ᵥ x ∈ intPosFinSet hM D ↔ x ∈ intPosFinSet hM D := by
  rw [intPosFinSet_def]
  exact realZPow_mulVec_mem_posFinSet_iff (intMap_det_ne_zero hM) (intCastVec '' D) k x

/-- If `intPosFinSet hM D` contains every integer vector, then it coincides with
`intZPowLattice M hM`. -/
theorem intZPowLattice_eq_intPosFinSet_of_subset {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    intZPowLattice M hM = intPosFinSet hM D := by
  apply Set.Subset.antisymm
  · rintro x hx
    obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hx
    exact (realZPow_mulVec_mem_intPosFinSet_iff hM D n (intCastVec z)).mpr (hcov ⟨z, rfl⟩)
  · exact intPosFinSet_subset_intZPowLattice hM D

private lemma range_intCastVec_subset_intPosFinSet_univ {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM (Set.univ : Set (ι → ℤ)) := by
  rintro _ ⟨z, rfl⟩
  rw [intPosFinSet_def]
  exact mem_posFinSet_of_mem (intMap_det_ne_zero hM) ⟨z, Set.mem_univ z, rfl⟩

/-- When `intPosFinSet hM D` contains `ℤ^ι`, it contains `0`. -/
theorem zero_mem_intPosFinSet {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {D : Set (ι → ℤ)}
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    (0 : ι → ℝ) ∈ intPosFinSet hM D := by
  rw [← intZPowLattice_eq_intPosFinSet_of_subset hcov]
  exact zero_mem_intZPowLattice M hM

/-- When `intPosFinSet hM D` contains `ℤ^ι`, it is closed under negation. -/
theorem intPosFinSet_neg_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {D : Set (ι → ℤ)}
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D)
    {x : ι → ℝ} (hx : x ∈ intPosFinSet hM D) :
    -x ∈ intPosFinSet hM D := by
  rw [← intZPowLattice_eq_intPosFinSet_of_subset hcov] at hx ⊢
  exact intZPowLattice_neg_mem hx

/-- When `intPosFinSet hM D` contains `ℤ^ι`, it is closed under addition. -/
theorem intPosFinSet_add_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {D : Set (ι → ℤ)}
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D)
    {x y : ι → ℝ} (hx : x ∈ intPosFinSet hM D) (hy : y ∈ intPosFinSet hM D) :
    x + y ∈ intPosFinSet hM D := by
  rw [← intZPowLattice_eq_intPosFinSet_of_subset hcov] at hx hy ⊢
  exact intZPowLattice_add_mem hx hy

/-- When `intPosFinSet hM D` contains `ℤ^ι`, it is closed under subtraction. -/
theorem intPosFinSet_sub_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {D : Set (ι → ℤ)}
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D)
    {x y : ι → ℝ} (hx : x ∈ intPosFinSet hM D) (hy : y ∈ intPosFinSet hM D) :
    x - y ∈ intPosFinSet hM D := by
  rw [← intZPowLattice_eq_intPosFinSet_of_subset hcov] at hx hy ⊢
  exact intZPowLattice_sub_mem hx hy

/-- Package `intPosFinSet hM D` as an `AddSubgroup (ι → ℝ)` when it contains `ℤ^ι`. -/
noncomputable def intPosFinSetAddSubgroup {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    AddSubgroup (ι → ℝ) where
  carrier := intPosFinSet hM D
  zero_mem' := zero_mem_intPosFinSet hcov
  add_mem' := intPosFinSet_add_mem hcov
  neg_mem' := intPosFinSet_neg_mem hcov

theorem intPosFinSetAddSubgroup_def {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    (intPosFinSetAddSubgroup hcov).carrier = intPosFinSet hM D := rfl

@[simp, grind =]
theorem coe_intPosFinSetAddSubgroup {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    (intPosFinSetAddSubgroup hcov : Set (ι → ℝ)) = intPosFinSet hM D := rfl

theorem mem_intPosFinSetAddSubgroup_iff {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D)
    {x : ι → ℝ} :
    x ∈ intPosFinSetAddSubgroup hcov ↔ x ∈ intPosFinSet hM D := Iff.rfl

/-- When `intPosFinSet hM D` contains `ℤ^ι`, it is closed under finite sums. -/
theorem sum_mem_intPosFinSet {κ : Type*} {s : Finset κ} {f : κ → ι → ℝ}
    {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {D : Set (ι → ℤ)}
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D)
    (hf : ∀ k ∈ s, f k ∈ intPosFinSet hM D) :
    (∑ k ∈ s, f k) ∈ intPosFinSet hM D :=
  (intPosFinSetAddSubgroup hcov).sum_mem hf

end StructuralProperties

/-! ### 2. Basis-vector criterion and column divisibility -/

section BasisCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_neg_zpow_of_mem_intZPowLattice {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {x : ι → ℝ} (hx : x ∈ intZPowLattice M hM) :
    ∃ (ℓ : ℕ) (z : ι → ℤ),
      realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z = x := by
  obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hx
  cases n with
  | ofNat k =>
      refine ⟨0, (M ^ k) *ᵥ z, ?_⟩
      rw [Nat.cast_zero, neg_zero, realZPow_zero, Matrix.one_mulVec, Int.ofNat_eq_natCast,
        intMatrix_realZPow_natCast hM k, intMap_mulVec_intCastVec]
  | negSucc k =>
      exact ⟨k + 1, z, rfl⟩

/-- For any nonsingular integer matrix `M`, the scaled standard basis vector
`(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lies in `M ^ (-ℓ) *ᵥ ℤ^ι` if and only if
`M.det` divides every entry in column `i` of `M ^ ℓ`. -/
theorem basisVec_inv_det_mem_neg_pow_iff {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    (i : ι) (ℓ : ℕ) :
    ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈
        Set.range (fun z : ι → ℤ ↦ realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z) ↔
      ∀ r : ι, M.det ∣ (M ^ ℓ) r i := by
  have hdetR : (M.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  constructor
  · rintro ⟨z, hz⟩ r
    have hmul : intCastVec z = (M.det : ℝ)⁻¹ • intCastVec ((M ^ ℓ) *ᵥ Pi.single i 1) := by
      have hstep := congrArg (realZPow (intMap_det_ne_zero hM) (ℓ : ℤ) *ᵥ ·) hz
      dsimp only at hstep
      rw [realZPow_mulVec_realZPow, add_neg_cancel, realZPow_zero, Matrix.one_mulVec,
        Matrix.mulVec_smul, intMatrix_realZPow_natCast hM ℓ, intMap_mulVec_intCastVec] at hstep
      exact hstep
    have hscaled : intCastVec (M.det • z) = intCastVec ((M ^ ℓ) *ᵥ Pi.single i 1) := by
      rw [intCastVec_smul_eq_cast_smul, hmul, smul_smul, mul_inv_cancel₀ hdetR, one_smul]
    have hzEq : M.det • z = (M ^ ℓ) *ᵥ Pi.single i 1 := intCastVec_injective hscaled
    have hcoord := congrFun hzEq r
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hcoord
    exact ⟨z r, hcoord.symm⟩
  · intro hdvd
    let z : ι → ℤ := fun r ↦ (M ^ ℓ) r i / M.det
    have hzEq : M.det • z = (M ^ ℓ) *ᵥ Pi.single i 1 := by
      ext r
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
      exact Int.mul_ediv_cancel' (hdvd r)
    have hscaled : (M.det : ℝ) • intCastVec z = intCastVec ((M ^ ℓ) *ᵥ Pi.single i 1) := by
      rw [← intCastVec_smul_eq_cast_smul, hzEq]
    have hmul : intCastVec z = (M.det : ℝ)⁻¹ • intCastVec ((M ^ ℓ) *ᵥ Pi.single i 1) := by
      calc intCastVec z
          = ((M.det : ℝ)⁻¹ * (M.det : ℝ)) • intCastVec z := by
              rw [inv_mul_cancel₀ hdetR, one_smul]
        _ = (M.det : ℝ)⁻¹ • ((M.det : ℝ) • intCastVec z) := (smul_smul _ _ _).symm
        _ = (M.det : ℝ)⁻¹ • intCastVec ((M ^ ℓ) *ᵥ Pi.single i 1) := by rw [hscaled]
    refine ⟨z, ?_⟩
    calc realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z
        = realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ
            ((M.det : ℝ)⁻¹ •
              (realZPow (intMap_det_ne_zero hM) (ℓ : ℤ) *ᵥ intCastVec (Pi.single i 1))) := by
            rw [hmul, intMatrix_realZPow_natCast hM ℓ, intMap_mulVec_intCastVec]
      _ = (M.det : ℝ)⁻¹ •
            (realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ
              (realZPow (intMap_det_ne_zero hM) (ℓ : ℤ) *ᵥ intCastVec (Pi.single i 1))) :=
            Matrix.mulVec_smul _ _ _
      _ = (M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1) := by
            rw [realZPow_mulVec_realZPow, neg_add_cancel, realZPow_zero, Matrix.one_mulVec]

/-- If `M.det` divides column `i` of `M ^ ℓ₁`, then `M.det` divides column `i` of `M ^ ℓ` for all
`ℓ ≥ ℓ₁`. -/
theorem dvd_pow_col_of_le {M : Matrix ι ι ℤ} {i : ι} {ℓ₁ ℓ : ℕ}
    (hdvd : ∀ r : ι, M.det ∣ (M ^ ℓ₁) r i) (hℓ : ℓ₁ ≤ ℓ) :
    ∀ r : ι, M.det ∣ (M ^ ℓ) r i := by
  intro r
  rw [← Nat.sub_add_cancel hℓ, pow_add, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hdvd k) _

end BasisCriterion

section ClaimC1

/-- Unconditional forward direction of the basis-vector denominator criterion: if
`intPosFinSet hM D` equals `ratDenomLattice m M.det`, then each scaled standard basis
vector `(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lies in `M ^ (-ℓ) *ᵥ ℤ^m` for some `ℓ : ℕ`. -/
theorem basisVec_mem_of_intPosFinSet_eq_ratDenomLattice {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {hM : M.det ≠ 0} {D : Set (Fin m → ℤ)}
    (heq : intPosFinSet hM D = ratDenomLattice m M.det) :
    ∀ i : Fin m, ∃ ℓ : ℕ, ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈
      Set.range (fun z : Fin m → ℤ ↦
        realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z) := by
  intro i
  have hdetR : (M.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hmemRat : ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈ ratDenomLattice m M.det := by
    refine mem_ratDenomLattice_iff.mpr ⟨1, Pi.single i 1, ?_⟩
    rw [pow_one, smul_smul, mul_inv_cancel₀ hdetR, one_smul]
  have hmemLat : ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈ intZPowLattice M hM :=
    intPosFinSet_subset_intZPowLattice hM D (heq.symm ▸ hmemRat)
  obtain ⟨ℓ, z, hz⟩ := exists_neg_zpow_of_mem_intZPowLattice hmemLat
  exact ⟨ℓ, z, hz⟩

/-- When `intPosFinSet hM D` contains `ℤ^m`, it equals `ratDenomLattice m M.det` if
and only if each scaled standard basis vector `(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lies
in `M ^ (-ℓ) *ᵥ ℤ^m` for some `ℓ : ℕ`. -/
theorem intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {hM : M.det ≠ 0} {D : Set (Fin m → ℤ)}
    (hcov : Set.range (intCastVec (ι := Fin m)) ⊆ intPosFinSet hM D) :
    intPosFinSet hM D = ratDenomLattice m M.det ↔
      ∀ i : Fin m, ∃ ℓ : ℕ, ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈
        Set.range (fun z : Fin m → ℤ ↦
          realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z) := by
  constructor
  · exact basisVec_mem_of_intPosFinSet_eq_ratDenomLattice
  · intro hbasis
    apply Set.Subset.antisymm (intPosFinSet_subset_ratDenomLattice hM D)
    intro x hx
    obtain ⟨k, z, hz⟩ := mem_ratDenomLattice_iff.mp hx
    suffices hind : ∀ (k : ℕ) (x : Fin m → ℝ) (z : Fin m → ℤ),
        (M.det : ℝ) ^ k • x = intCastVec z → x ∈ intPosFinSet hM D from
      hind k x z hz
    intro k
    induction k with
    | zero =>
        intro x z hz0
        rw [pow_zero, one_smul] at hz0
        rw [hz0]
        exact hcov ⟨z, rfl⟩
    | succ k ih =>
        intro x z hzs
        have hdetR : (M.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
        have hpowk : (M.det : ℝ) ^ k ≠ 0 := pow_ne_zero k hdetR
        have hpows : (M.det : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hdetR
        choose ℓ u hu using hbasis
        let y : Fin m → Fin m → ℝ := fun i ↦ ((M.det : ℝ) ^ k)⁻¹ • intCastVec (u i)
        have hy_mem : ∀ i : Fin m, y i ∈ intPosFinSet hM D := by
          intro i
          refine ih (y i) (u i) ?_
          dsimp only [y]
          rw [smul_smul, mul_inv_cancel₀ hpowk, one_smul]
        have hshift_mem : ∀ i : Fin m,
            z i • (realZPow (intMap_det_ne_zero hM) (-(ℓ i : ℤ)) *ᵥ y i) ∈
              intPosFinSet hM D := by
          intro i
          have hmem := (realZPow_mulVec_mem_intPosFinSet_iff hM D (-(ℓ i : ℤ)) (y i)).mpr
            (hy_mem i)
          exact (intPosFinSetAddSubgroup hcov).zsmul_mem hmem (z i)
        have hsum_mem :
            (∑ i : Fin m, z i • (realZPow (intMap_det_ne_zero hM) (-(ℓ i : ℤ)) *ᵥ y i)) ∈
              intPosFinSet hM D :=
          sum_mem_intPosFinSet hcov fun i _ ↦ hshift_mem i
        have hsum_eq :
            (∑ i : Fin m, z i • (realZPow (intMap_det_ne_zero hM) (-(ℓ i : ℤ)) *ᵥ y i)) = x := by
          calc (∑ i : Fin m, z i • (realZPow (intMap_det_ne_zero hM) (-(ℓ i : ℤ)) *ᵥ y i))
              = ∑ i : Fin m, (z i : ℝ) •
                  (((M.det : ℝ) ^ k)⁻¹ • ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1))) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have hui :
                      realZPow (intMap_det_ne_zero hM) (-(ℓ i : ℤ)) *ᵥ intCastVec (u i) =
                        (M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1) := hu i
                  dsimp only [y]
                  rw [Matrix.mulVec_smul, hui, ← Int.cast_smul_eq_zsmul ℝ]
            _ = ∑ i : Fin m, ((M.det : ℝ) ^ (k + 1))⁻¹ •
                  intCastVec (z i • Pi.single i 1) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [intCastVec_smul_eq_cast_smul, smul_smul, smul_smul, smul_smul]
                  congr 1
                  rw [pow_succ]
                  ring
            _ = ((M.det : ℝ) ^ (k + 1))⁻¹ •
                  ∑ i : Fin m, intCastVec (z i • Pi.single i 1) := by
                  rw [← Finset.smul_sum]
            _ = ((M.det : ℝ) ^ (k + 1))⁻¹ •
                  intCastVec (∑ i : Fin m, z i • Pi.single i 1) := by
                  congr 1
                  simp only [← intCastVecHom_apply, ← map_sum]
            _ = ((M.det : ℝ) ^ (k + 1))⁻¹ • intCastVec z := by
                  rw [← pi_eq_sum_univ' z]
            _ = x := by
                  rw [← hzs, smul_smul, inv_mul_cancel₀ hpows, one_smul]
        rwa [hsum_eq] at hsum_mem

/-- `intZPowLattice M hM` equals `ratDenomLattice m M.det` if and only if each scaled
standard basis vector `(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lies in `M ^ (-ℓ) *ᵥ ℤ^m` for
some `ℓ : ℕ`. -/
theorem intZPowLattice_eq_ratDenomLattice_iff_basisVec_mem {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} (hM : M.det ≠ 0) :
    intZPowLattice M hM = ratDenomLattice m M.det ↔
      ∀ i : Fin m, ∃ ℓ : ℕ, ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈
        Set.range (fun z : Fin m → ℤ ↦
          realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z) := by
  rw [intZPowLattice_eq_intPosFinSet_of_subset (range_intCastVec_subset_intPosFinSet_univ hM)]
  exact intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem
    (range_intCastVec_subset_intPosFinSet_univ hM)

/-- Without `Set.range intCastVec ⊆ intPosFinSet hM D`, the backward implication of
the basis-vector denominator criterion fails: for the `1 × 1` binary base matrix `M = (2)` and
canonical binary digit set `D = {0, 1}` in `Fin 1 → ℤ`, `M.det = 2`, `0 ∈ D`, and every scaled
standard basis vector `(M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)` lies in `M ^ (-1) *ᵥ ℤ^1`, yet
`intPosFinSet hM D ≠ ratDenomLattice 1 M.det`. -/
theorem not_claimC1_without_intRange_subset :
    let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℤ))
    let D : Finset (Fin 1 → ℤ) := {0, fun _ ↦ 1}
    ∃ hM : M.det ≠ 0,
      M.det = 2 ∧ (0 : Fin 1 → ℤ) ∈ D ∧
        (∀ i : Fin 1, ∃ ℓ : ℕ, ((M.det : ℝ)⁻¹ • intCastVec (Pi.single i 1)) ∈
          Set.range (fun z : Fin 1 → ℤ ↦
            realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec z)) ∧
        intPosFinSet hM (D : Set (Fin 1 → ℤ)) ≠ ratDenomLattice 1 M.det := by
  intro M D
  have hdet : M.det = 2 := by simp [M]
  have hM : M.det ≠ 0 := by rw [hdet]; decide
  refine ⟨hM, hdet, by simp [D], ?_, ?_⟩
  · intro i
    refine ⟨1, (basisVec_inv_det_mem_neg_pow_iff hM i 1).mpr fun r ↦ ?_⟩
    rw [hdet, pow_one]
    simp [M]
  · intro heq
    have hmem : intCastVec (fun _ : Fin 1 ↦ (-1 : ℤ)) ∈
        intPosFinSet hM (D : Set (Fin 1 → ℤ)) := by
      rw [heq]
      exact intCastVec_mem_ratDenomLattice 1 M.det (fun _ ↦ -1)
    obtain ⟨I, d, _, hd, hx⟩ :=
      (mem_intPosFinSet_iff hM (D : Set (Fin 1 → ℤ)) _).mp hmem
    have hmul_one : ∀ w : Fin 1 → ℝ, (M.map (Int.castRingHom ℝ) *ᵥ w) 0 = 2 * w 0 := fun w ↦ by
      simp [Matrix.mulVec, dotProduct, M]
    have hpow_nat : ∀ (n : ℕ) (u : Fin 1 → ℝ),
        (realZPow (intMap_det_ne_zero hM) (n : ℤ) *ᵥ u) 0 = (2 : ℝ) ^ n * u 0 := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
          intro u
          have hcast : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
          rw [hcast, ← realZPow_mulVec_realZPow, realZPow_one, hmul_one, ih]
          ring
    have hterm_nonneg : ∀ k ∈ I,
        0 ≤ (realZPow (intMap_det_ne_zero hM) k *ᵥ intCastVec (d k)) 0 := by
      intro k hk
      have hd_nonneg : 0 ≤ (intCastVec (d k)) 0 := by
        have hkD : d k ∈ D := hd k hk
        rcases Finset.mem_insert.mp hkD with h0 | h1
        · simp [h0]
        · rw [Finset.mem_singleton] at h1
          simp [h1]
      cases k with
      | ofNat n =>
          rw [Int.ofNat_eq_natCast, hpow_nat]
          exact mul_nonneg (pow_nonneg (by norm_num) n) hd_nonneg
      | negSucc n =>
          set u :=
            realZPow (intMap_det_ne_zero hM) (Int.negSucc n) *ᵥ intCastVec (d (Int.negSucc n))
          have hinv : realZPow (intMap_det_ne_zero hM) ((n + 1 : ℕ) : ℤ) *ᵥ u =
              intCastVec (d (Int.negSucc n)) := by
            have hsum0 : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
            rw [realZPow_mulVec_realZPow, hsum0, realZPow_zero, Matrix.one_mulVec]
          have hprod : 0 ≤ (2 : ℝ) ^ (n + 1) * u 0 := by
            rw [← hpow_nat, hinv]
            exact hd_nonneg
          exact (mul_nonneg_iff_of_pos_left
            (pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1))).mp hprod
    have hsum_nonneg : 0 ≤ (∑ k ∈ I,
        realZPow (intMap_det_ne_zero hM) k *ᵥ intCastVec (d k)) 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg hterm_nonneg
    rw [← hx] at hsum_nonneg
    simp only [intCastVec_apply, Int.cast_neg, Int.cast_one] at hsum_nonneg
    linarith

end ClaimC1

/-! ### 3. Main equality characterization and unimodular collapse -/

section MapZMod

variable {ι : Type*}

/-- An integer matrix maps to zero in `ZMod Δ.natAbs` if and only if `Δ` divides every entry. -/
theorem map_zmod_eq_zero_iff_dvd (A : Matrix ι ι ℤ) (Δ : ℤ) :
    A.map (Int.castRingHom (ZMod Δ.natAbs)) = 0 ↔ ∀ i j : ι, Δ ∣ A i j := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd] at hij
    exact hij
  · intro hdvd
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    exact hdvd i j

end MapZMod

section MainCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When `intPosFinSet hM D` contains `ℤ^m`, it equals `ratDenomLattice m M.det` if
and only if `M.det` divides every entry of `M ^ ℓ` for some `ℓ : ℕ`. -/
theorem intPosFinSet_eq_ratDenomLattice_iff_pow_dvd {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {hM : M.det ≠ 0} {D : Set (Fin m → ℤ)}
    (hcov : Set.range (intCastVec (ι := Fin m)) ⊆ intPosFinSet hM D) :
    intPosFinSet hM D = ratDenomLattice m M.det ↔
      ∃ ℓ : ℕ, ∀ i j : Fin m, M.det ∣ (M ^ ℓ) i j := by
  rw [intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem hcov]
  simp_rw [basisVec_inv_det_mem_neg_pow_iff hM]
  constructor
  · intro hcol
    choose ℓ hℓ using hcol
    refine ⟨Finset.univ.sup ℓ, fun r i ↦ ?_⟩
    exact dvd_pow_col_of_le (hℓ i) (Finset.le_sup (Finset.mem_univ i)) r
  · rintro ⟨ℓ, hℓ⟩ i
    exact ⟨ℓ, fun r ↦ hℓ r i⟩

/-- Modular form of the denominator lattice characterization: when `intPosFinSet hM D`
contains `ℤ^m`, it equals `ratDenomLattice m M.det` if and only if `M ^ ℓ` vanishes modulo
`M.det.natAbs` for some `ℓ : ℕ`. -/
theorem intPosFinSet_eq_ratDenomLattice_iff_pow_zmod {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {hM : M.det ≠ 0} {D : Set (Fin m → ℤ)}
    (hcov : Set.range (intCastVec (ι := Fin m)) ⊆ intPosFinSet hM D) :
    intPosFinSet hM D = ratDenomLattice m M.det ↔
      ∃ ℓ : ℕ, (M ^ ℓ).map (Int.castRingHom (ZMod M.det.natAbs)) = 0 := by
  rw [intPosFinSet_eq_ratDenomLattice_iff_pow_dvd hcov]
  exact exists_congr fun ℓ ↦ (map_zmod_eq_zero_iff_dvd (M ^ ℓ) M.det).symm

/-- Finite-digit-set (`Finset`) specialization of the power-divisibility characterization. -/
theorem intPosFinSet_eq_ratDenomLattice_iff_pow_dvd_finset {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {hM : M.det ≠ 0} {D : Finset (Fin m → ℤ)}
    (hcov : Set.range (intCastVec (ι := Fin m)) ⊆ intPosFinSet hM (D : Set (Fin m → ℤ))) :
    intPosFinSet hM (D : Set (Fin m → ℤ)) = ratDenomLattice m M.det ↔
      ∃ ℓ : ℕ, ∀ i j : Fin m, M.det ∣ (M ^ ℓ) i j :=
  intPosFinSet_eq_ratDenomLattice_iff_pow_dvd hcov

/-- `intZPowLattice M hM` equals `ratDenomLattice m M.det` if and only if `M.det`
divides every entry of `M ^ ℓ` for some `ℓ : ℕ`. -/
theorem intZPowLattice_eq_ratDenomLattice_iff_pow_dvd {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} (hM : M.det ≠ 0) :
    intZPowLattice M hM = ratDenomLattice m M.det ↔
      ∃ ℓ : ℕ, ∀ i j : Fin m, M.det ∣ (M ^ ℓ) i j := by
  rw [intZPowLattice_eq_intPosFinSet_of_subset (range_intCastVec_subset_intPosFinSet_univ hM)]
  exact intPosFinSet_eq_ratDenomLattice_iff_pow_dvd
    (range_intCastVec_subset_intPosFinSet_univ hM)

/-- If `|M.det| = 1` and `intPosFinSet hM D` contains `ℤ^ι`, then `intPosFinSet hM D`
equals `Set.range intCastVec`. -/
theorem intPosFinSet_eq_intRange_of_abs_det_eq_one {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hdet : |M.det| = 1)
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    intPosFinSet hM D = Set.range (intCastVec (ι := ι)) := by
  rw [← intZPowLattice_eq_intPosFinSet_of_subset hcov]
  exact intZPowLattice_abs_det_one hM hdet

/-- If `M.det = 1 ∨ M.det = -1` and `intPosFinSet hM D` contains `ℤ^ι`, then
`intPosFinSet hM D` equals `Set.range intCastVec`. -/
theorem intPosFinSet_eq_intRange_of_det_eq_one_or_neg_one {M : Matrix ι ι ℤ} {hM : M.det ≠ 0}
    {D : Set (ι → ℤ)} (hdet : M.det = 1 ∨ M.det = -1)
    (hcov : Set.range (intCastVec (ι := ι)) ⊆ intPosFinSet hM D) :
    intPosFinSet hM D = Set.range (intCastVec (ι := ι)) := by
  refine intPosFinSet_eq_intRange_of_abs_det_eq_one ?_ hcov
  rcases hdet with h1 | h1 <;> simp [h1]

end MainCharacterization

/-! ### 4. Algebraic `Fin 2` sanity witnesses -/

section Examples

/-- The `2 × 2` integer matrix `[[2, 1], [2, 2]]` with determinant `2`, whose square is divisible
by `2`. -/
def exampleNilpotentModDetMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 2

theorem exampleNilpotentModDetMatrix_def :
    exampleNilpotentModDetMatrix = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 2 := rfl

@[simp, grind =]
theorem exampleNilpotentModDetMatrix_apply (i j : Fin 2) :
    exampleNilpotentModDetMatrix i j = match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 2 := rfl

/-- The `2 × 2` integer matrix `[[1, 2], [2, 2]]` with determinant `-2`, which fails to vanish
modulo `2` at every power. -/
def exampleIdempotentModDetMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 2

theorem exampleIdempotentModDetMatrix_def :
    exampleIdempotentModDetMatrix = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 2 := rfl

@[simp, grind =]
theorem exampleIdempotentModDetMatrix_apply (i j : Fin 2) :
    exampleIdempotentModDetMatrix i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 2 := rfl

/-- `exampleNilpotentModDetMatrix` has determinant `2`. -/
theorem exampleNilpotentModDetMatrix_det : exampleNilpotentModDetMatrix.det = 2 := by
  rw [Matrix.det_fin_two]
  simp

/-- `exampleIdempotentModDetMatrix` has determinant `-2`. -/
theorem exampleIdempotentModDetMatrix_det : exampleIdempotentModDetMatrix.det = -2 := by
  rw [Matrix.det_fin_two]
  simp

/-- Every entry of `exampleNilpotentModDetMatrix ^ 2` is divisible by its determinant `2`. -/
theorem exampleNilpotentModDetMatrix_sq_dvd :
    ∀ i j : Fin 2, exampleNilpotentModDetMatrix.det ∣ (exampleNilpotentModDetMatrix ^ 2) i j := by
  intro i j
  rw [exampleNilpotentModDetMatrix_det, sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- `exampleNilpotentModDetMatrix ^ 2` maps to zero modulo its determinant `2`. -/
theorem exampleNilpotentModDetMatrix_sq_zmod :
    (exampleNilpotentModDetMatrix ^ 2).map
      (Int.castRingHom (ZMod exampleNilpotentModDetMatrix.det.natAbs)) = 0 :=
  (map_zmod_eq_zero_iff_dvd (exampleNilpotentModDetMatrix ^ 2)
    exampleNilpotentModDetMatrix.det).mpr exampleNilpotentModDetMatrix_sq_dvd

/-- `exampleNilpotentModDetMatrix` has nonzero determinant. -/
theorem exampleNilpotentModDetMatrix_det_ne_zero : exampleNilpotentModDetMatrix.det ≠ 0 := by
  rw [exampleNilpotentModDetMatrix_det]
  decide

/-- `exampleIdempotentModDetMatrix` has nonzero determinant. -/
theorem exampleIdempotentModDetMatrix_det_ne_zero : exampleIdempotentModDetMatrix.det ≠ 0 := by
  rw [exampleIdempotentModDetMatrix_det]
  decide

/-- Positive witness: `intPosFinSet` for `exampleNilpotentModDetMatrix` with digit
set `Set.univ` equals `ratDenomLattice 2 exampleNilpotentModDetMatrix.det`. -/
theorem exampleNilpotentModDetMatrix_univ_eq_ratDenomLattice
    (hM : exampleNilpotentModDetMatrix.det ≠ 0) :
    intPosFinSet hM (Set.univ : Set (Fin 2 → ℤ)) =
      ratDenomLattice 2 exampleNilpotentModDetMatrix.det := by
  have hcov : Set.range (intCastVec (ι := Fin 2)) ⊆
      intPosFinSet hM (Set.univ : Set (Fin 2 → ℤ)) := by
    rintro x ⟨z, rfl⟩
    rw [intPosFinSet_def]
    exact mem_posFinSet_of_mem (intMap_det_ne_zero hM) ⟨z, Set.mem_univ z, rfl⟩
  exact (intPosFinSet_eq_ratDenomLattice_iff_pow_dvd hcov).mpr
    ⟨2, exampleNilpotentModDetMatrix_sq_dvd⟩

private lemma exampleIdempotentModDetMatrix_pow_zero_zero_mod_two (ℓ : ℕ) :
    (exampleIdempotentModDetMatrix ^ ℓ) 0 0 % 2 = 1 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [exampleIdempotentModDetMatrix_apply]
      omega

/-- For every `ℓ : ℕ`, the determinant `-2` of `exampleIdempotentModDetMatrix` does not
divide `(exampleIdempotentModDetMatrix ^ ℓ) 0 0`. -/
theorem exampleIdempotentModDetMatrix_not_dvd_pow (ℓ : ℕ) :
    ¬ exampleIdempotentModDetMatrix.det ∣ (exampleIdempotentModDetMatrix ^ ℓ) 0 0 := by
  rw [exampleIdempotentModDetMatrix_det]
  intro hdvd
  have h2 : (2 : ℤ) ∣ (exampleIdempotentModDetMatrix ^ ℓ) 0 0 := dvd_trans ⟨-1, by norm_num⟩ hdvd
  have hmod : (exampleIdempotentModDetMatrix ^ ℓ) 0 0 % 2 = 0 := Int.emod_eq_zero_of_dvd h2
  linarith [exampleIdempotentModDetMatrix_pow_zero_zero_mod_two ℓ]

/-- For every digit set `D : Set (Fin 2 → ℤ)`, the vector `(1 / 2, 0)` does not lie in
`intPosFinSet` for `exampleIdempotentModDetMatrix`. -/
theorem half_basis_not_mem_exampleIdempotentModDetMatrix_intPosFinSet
    (hM : exampleIdempotentModDetMatrix.det ≠ 0) (D : Set (Fin 2 → ℤ)) :
    (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0) ∉ intPosFinSet hM D := by
  intro hmem
  have hlat : (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0) ∈
      intZPowLattice exampleIdempotentModDetMatrix hM :=
    intPosFinSet_subset_intZPowLattice hM D hmem
  have hneg : ((exampleIdempotentModDetMatrix.det : ℝ)⁻¹ • intCastVec (Pi.single (0 : Fin 2) 1)) ∈
      intZPowLattice exampleIdempotentModDetMatrix hM := by
    have hEq : ((exampleIdempotentModDetMatrix.det : ℝ)⁻¹ •
        intCastVec (Pi.single (0 : Fin 2) 1)) =
        -(fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0) := by
      ext i
      fin_cases i <;> simp [exampleIdempotentModDetMatrix_det]
    rw [hEq]
    exact intZPowLattice_neg_mem hlat
  obtain ⟨ℓ, z, hz⟩ := exists_neg_zpow_of_mem_intZPowLattice hneg
  have hmemRange : ((exampleIdempotentModDetMatrix.det : ℝ)⁻¹ •
      intCastVec (Pi.single (0 : Fin 2) 1)) ∈
      Set.range (fun w : Fin 2 → ℤ ↦
        realZPow (intMap_det_ne_zero hM) (-(ℓ : ℤ)) *ᵥ intCastVec w) :=
    ⟨z, hz⟩
  have hdvd := (basisVec_inv_det_mem_neg_pow_iff hM 0 ℓ).mp hmemRange 0
  exact exampleIdempotentModDetMatrix_not_dvd_pow ℓ hdvd

/-- Negative witness: for every digit set `D : Set (Fin 2 → ℤ)`, `intPosFinSet` for
`exampleIdempotentModDetMatrix` is strictly distinct from
`ratDenomLattice 2 exampleIdempotentModDetMatrix.det`. -/
theorem exampleIdempotentModDetMatrix_intPosFinSet_ne_ratDenomLattice
    (hM : exampleIdempotentModDetMatrix.det ≠ 0) (D : Set (Fin 2 → ℤ)) :
    intPosFinSet hM D ≠ ratDenomLattice 2 exampleIdempotentModDetMatrix.det := by
  intro heq
  have hmemRat : (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0) ∈
      ratDenomLattice 2 exampleIdempotentModDetMatrix.det := by
    refine mem_ratDenomLattice_iff.mpr ⟨1, fun i ↦ if i = 0 then -1 else 0, ?_⟩
    ext i
    fin_cases i <;> simp [exampleIdempotentModDetMatrix_det]
  rw [← heq] at hmemRat
  exact half_basis_not_mem_exampleIdempotentModDetMatrix_intPosFinSet hM D hmemRat

end Examples

end Papers.arxiv_2103_02599
