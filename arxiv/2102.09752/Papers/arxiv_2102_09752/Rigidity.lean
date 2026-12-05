module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09752.FormalDeformation

/-!
# Rigidity of Twisted Relative Rota–Baxter Operators via Nijenhuis Elements

This module formalizes Definition 4.12 and Theorem 4.13 of Apurba Das and Shuangjian Guo,
*Twisted relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras*
(`arXiv:2102.09752v1`), proving that if every `1`-cocycle in `Z¹_K(V, L)` is the coboundary of a
Nijenhuis element (`Z¹_K(V, L) = ∂_K(Nij(K))`), then every formal deformation `K_t` of `K` is
equivalent to the undeformed deformation `K'_t = K` via the stabilized infinite composition of
degree-`m` Nijenhuis shear automorphisms. It also constructs a non-degenerate finite-dimensional
complex witness (`rigidWitness_isRigid_complex`).

## Main declarations

- `undeformedSeq`, `isFormalDeformation_undeformedSeq`, `IsRigidTwistedRotaBaxterOp`: undeformed
  formal deformation `K'_t = K₀` and rigidity of `K₀` (Definition 4.12).
- `degShiftSeq`, `stepPhiSeq`, `stepPsiSeq`, `stepPhi_map_lie`, `stepPsi_lact`, `stepPsi_ract`,
  `stepPsi_cocycle`: elementary degree-`m` shear automorphisms attached to Nijenhuis elements.
- `prefixPhiSeq`, `prefixPsiSeq`, `infPhiSeq`, `infPsiSeq`: stabilized infinite products of
  elementary degree-`m` automorphisms on `L[[t]]` and `V[[t]]`.
- `isRigidTwistedRotaBaxterOp_of_cocycle_subset_nijenhuis`: rigidity criterion
  `Z¹_K(V, L) = ∂_K(Nij(K)) → IsRigid` (Theorem 4.13).
- `rigidWitness_isRigid_complex`: finite-dimensional `ℂ`-benchmark (`dim_ℂ L = 2`, `dim_ℂ V = 1`,
  `L` non-Lie, `K₀ ≠ 0`) satisfying the rigidity hypothesis and conclusion.

## Source correspondence

- `main.tex`, Subsection 4.2, Definition 4.12 and Theorem 4.13:
  `undeformedSeq`, `IsRigidTwistedRotaBaxterOp`,
  `isRigidTwistedRotaBaxterOp_of_cocycle_subset_nijenhuis`, `rigidWitness_isRigid_complex`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w

/-! ### Antidiagonal shift helpers -/

section AntidiagonalShiftHelpers

private theorem sum_antidiagonal_zero_left' {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) (hF : ∀ a b : ℕ, a ≠ 0 → F a b = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = F 0 n := by
  rw [Finset.sum_eq_single (0, n)]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    exact hF p.1 p.2 (fun h0 ↦ hne (Prod.ext h0 (by omega)))
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, zero_add, not_true_eq_false] at hnot

private theorem sum_antidiagonal_zero_right' {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) (hF : ∀ a b : ℕ, b ≠ 0 → F a b = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = F n 0 := by
  rw [Finset.sum_eq_single (n, 0)]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    exact hF p.1 p.2 (fun h0 ↦ hne (Prod.ext (by omega) h0))
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, add_zero, not_true_eq_false] at hnot

private theorem sum_antidiagonal_shift_left {N : Type*} [AddCommMonoid N] (n m : ℕ) (hmn : m ≤ n)
    (F : ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal (n - m), F p.1 p.2 =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.1), F (p.1 - m) p.2 := by
  refine Finset.sum_bij (fun p _ ↦ (p.1 + m, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_antidiagonal] at hp; simp [Finset.mem_filter]; omega
  · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    refine ⟨(q.1 - m, q.2), ?_, ?_⟩
    · simp only [Finset.mem_antidiagonal]; omega
    · exact Prod.ext (by omega) rfl
  · intro p _; simp

private theorem sum_antidiagonal_shift_right {N : Type*} [AddCommMonoid N] (n m : ℕ) (hmn : m ≤ n)
    (F : ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal (n - m), F p.1 p.2 =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.2), F p.1 (p.2 - m) := by
  refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + m)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_antidiagonal] at hp; simp [Finset.mem_filter]; omega
  · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    refine ⟨(q.1, q.2 - m), ?_, ?_⟩
    · simp only [Finset.mem_antidiagonal]; omega
    · exact Prod.ext rfl (by omega)
  · intro p _; simp

private theorem sum_antidiagonal_shift_both {N : Type*} [AddCommMonoid N] (n m : ℕ) (h2 : 2 * m ≤ n)
    (F : ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal (n - 2 * m), F p.1 p.2 =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.1 ∧ m ≤ p.2), F (p.1 - m) (p.2 - m) := by
  refine Finset.sum_bij (fun p _ ↦ (p.1 + m, p.2 + m)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_antidiagonal] at hp; simp [Finset.mem_filter]; omega
  · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    refine ⟨(q.1 - m, q.2 - m), ?_, ?_⟩
    · simp only [Finset.mem_antidiagonal]; omega
    · exact Prod.ext (by omega) (by omega)
  · intro p _; simp

end AntidiagonalShiftHelpers

/-! ### Definition 4.12 and Theorem 4.13: Rigidity via Nijenhuis elements -/

section Rigidity

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- The undeformed constant sequence `K'_t = K₀` (`K'_0 = K₀` and `K'_n = 0` for `n ≥ 1`). -/
def undeformedSeq (K₀ : V →ₗ[R] L) : ℕ → (V →ₗ[R] L) :=
  fun n ↦ if n = 0 then K₀ else 0

/-- Degree-`0` coefficient of `undeformedSeq K₀` is `K₀`. -/
@[simp] theorem undeformedSeq_zero (K₀ : V →ₗ[R] L) : undeformedSeq K₀ 0 = K₀ := rfl

/-- Positive-degree coefficients of `undeformedSeq K₀` vanish. -/
@[simp] theorem undeformedSeq_succ (K₀ : V →ₗ[R] L) (n : ℕ) :
    undeformedSeq K₀ (n + 1) = 0 := rfl

/-- An `H`-twisted relative Rota–Baxter operator `K₀` defines the undeformed formal deformation
`undeformedSeq K₀`. -/
theorem isFormalDeformation_undeformedSeq {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K₀ : V →ₗ[R] L} (hK₀ : IsTwistedRotaBaxterOp B H K₀) :
    IsFormalDeformation B H K₀ (undeformedSeq K₀) := by
  refine ⟨rfl, fun n u v ↦ ?_⟩
  rw [sum_antidiagonal_zero_left' n
      (fun a b ↦ ⁅undeformedSeq K₀ a u, undeformedSeq K₀ b v⁆)
      (fun a b ha ↦ by simp [undeformedSeq, ha]),
    sum_antidiagonal_zero_left' n
      (fun a b ↦ undeformedSeq K₀ a
        (B.lact (undeformedSeq K₀ b u) v + B.ract u (undeformedSeq K₀ b v)))
      (fun a b ha ↦ by simp [undeformedSeq, ha]),
    sum_antidiagonal_zero_left' n
      (fun a b ↦ ∑ q ∈ Finset.antidiagonal b,
        undeformedSeq K₀ a (H (undeformedSeq K₀ q.1 u) (undeformedSeq K₀ q.2 v)))
      (fun a b ha ↦ by simp [undeformedSeq, ha])]
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  cases n with
  | zero =>
    simp only [undeformedSeq_zero, had0, Finset.sum_singleton]
    rw [← map_add]
    exact hK₀ u v
  | succ m =>
    simp only [undeformedSeq_zero, undeformedSeq_succ, LinearMap.zero_apply,
      LeftLeibnizRing.lie_zero, map_zero, add_zero, zero_add]
    refine (Finset.sum_eq_zero fun q hq ↦ ?_).symm
    simp only [Finset.mem_antidiagonal] at hq
    by_cases hq1 : q.1 = 0
    · have hq2 : q.2 = m + 1 := by omega
      simp [hq1, hq2, undeformedSeq_succ]
    · simp [undeformedSeq, hq1]

/-- An `H`-twisted relative Rota–Baxter operator `K₀` is rigid if every formal deformation of `K₀`
is equivalent to the undeformed deformation `undeformedSeq K₀`. -/
def IsRigidTwistedRotaBaxterOp (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) : Prop :=
  ∀ K : ℕ → (V →ₗ[R] L), IsFormalDeformation B H K₀ K →
    FormalDeformationsEquivalent B H K₀ K (undeformedSeq K₀)

/-- Degree-`m` perturbation sequence `Id + t^m T` (`n = 0 ↦ Id`, `n = m ↦ T`, else `0`). -/
def degShiftSeq {M : Type*} [AddCommGroup M] [Module R M] (m : ℕ) (T : M →ₗ[R] M) :
    ℕ → (M →ₗ[R] M) :=
  fun n ↦ if n = 0 then LinearMap.id else if n = m then T else 0

@[simp] private theorem degShiftSeq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (m : ℕ) (T : M →ₗ[R] M) : degShiftSeq m T 0 = LinearMap.id := rfl

private theorem degShiftSeq_of_pos {M : Type*} [AddCommGroup M] [Module R M]
    {m : ℕ} (hm : 0 < m) (T : M →ₗ[R] M) : degShiftSeq m T m = T := by
  simp [degShiftSeq, hm.ne']

private theorem powerSeriesLinearMap_degShiftSeq_coeff {M : Type*} [AddCommGroup M] [Module R M]
    {m : ℕ} (hm : 0 < m) (T : M →ₗ[R] M) (x : FormalPowerSeries M) (n : ℕ) :
    FormalPowerSeries.coeff n (powerSeriesLinearMap (degShiftSeq m T) x) =
      FormalPowerSeries.coeff n x + if m ≤ n then T (FormalPowerSeries.coeff (n - m) x) else 0 := by
  rw [powerSeriesLinearMap_coeff,
    ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n) (fun p ↦ p.1 = 0)]
  have h0 : ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.1 = 0),
      degShiftSeq m T p.1 (FormalPowerSeries.coeff p.2 x) = FormalPowerSeries.coeff n x := by
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      exact absurd (Prod.ext hp.2 (by omega)) hne
    · intro hnot; exfalso; simp at hnot
  rw [h0]; congr 1
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    rw [Finset.sum_eq_single (m, n - m)]
    · simp [degShiftSeq_of_pos hm]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      by_cases hpm : p.1 = m
      · exact absurd (Prod.ext hpm (by omega)) hne
      · simp [degShiftSeq, hp.2, hpm]
    · intro hnot; exfalso
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, hm.ne', not_false_eq_true,
        and_true] at hnot
      omega
  · simp only [hmn, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hpm : p.1 ≠ m := by omega
    simp [degShiftSeq, hp.2, hpm]

private theorem powerSeriesLeibnizEndo_degShiftSeq_coeff
    {m : ℕ} (hm : 0 < m) (T : L →ₗ[R] L) (y : PowerSeriesLeibniz L) (n : ℕ) :
    PowerSeriesLeibniz.coeff n (powerSeriesLeibnizEndo (R := R) (degShiftSeq m T) y) =
      PowerSeriesLeibniz.coeff n y +
        if m ≤ n then T (PowerSeriesLeibniz.coeff (n - m) y) else 0 :=
  powerSeriesLinearMap_degShiftSeq_coeff hm T (PowerSeriesLeibniz.ofSeries.symm y) n

/-- Elementary degree-`m` automorphism sequence on `L` attached to `x : L`. -/
def stepPhiSeq (m : ℕ) (x : L) : ℕ → (L →ₗ[R] L) :=
  degShiftSeq m (leftMulMap x)

/-- Elementary degree-`m` automorphism sequence on `V` attached to `x : L`. -/
def stepPsiSeq (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K₀ : V →ₗ[R] L)
    (m : ℕ) (x : L) : ℕ → (V →ₗ[R] V) :=
  degShiftSeq m (B.lact x + (H x).comp K₀)

private theorem degShift_bilinear_expand {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (Bop : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    {m : ℕ} (hm : 0 < m) (T₁ : M₁ →ₗ[R] M₁) (T₂ : M₂ →ₗ[R] M₂)
    (x : FormalPowerSeries M₁) (y : FormalPowerSeries M₂) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        Bop (FormalPowerSeries.coeff p.1 (powerSeriesLinearMap (degShiftSeq m T₁) x))
            (FormalPowerSeries.coeff p.2 (powerSeriesLinearMap (degShiftSeq m T₂) y)) =
      (∑ p ∈ Finset.antidiagonal n,
        Bop (FormalPowerSeries.coeff p.1 x) (FormalPowerSeries.coeff p.2 y)) +
      (if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          (Bop (T₁ (FormalPowerSeries.coeff p.1 x)) (FormalPowerSeries.coeff p.2 y) +
            Bop (FormalPowerSeries.coeff p.1 x) (T₂ (FormalPowerSeries.coeff p.2 y)))
      else 0) +
      (if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          Bop (T₁ (FormalPowerSeries.coeff p.1 x)) (T₂ (FormalPowerSeries.coeff p.2 y))
      else 0) := by
  simp only [powerSeriesLinearMap_degShiftSeq_coeff hm]
  have hexpand : ∀ p : ℕ × ℕ,
      Bop (FormalPowerSeries.coeff p.1 x +
            if m ≤ p.1 then T₁ (FormalPowerSeries.coeff (p.1 - m) x) else 0)
          (FormalPowerSeries.coeff p.2 y +
            if m ≤ p.2 then T₂ (FormalPowerSeries.coeff (p.2 - m) y) else 0) =
        Bop (FormalPowerSeries.coeff p.1 x) (FormalPowerSeries.coeff p.2 y) +
        (if m ≤ p.1 then
          Bop (T₁ (FormalPowerSeries.coeff (p.1 - m) x)) (FormalPowerSeries.coeff p.2 y)
        else 0) +
        (if m ≤ p.2 then
          Bop (FormalPowerSeries.coeff p.1 x) (T₂ (FormalPowerSeries.coeff (p.2 - m) y))
        else 0) +
        (if m ≤ p.1 ∧ m ≤ p.2 then
          Bop (T₁ (FormalPowerSeries.coeff (p.1 - m) x)) (T₂ (FormalPowerSeries.coeff (p.2 - m) y))
        else 0) := by
    intro p
    by_cases h1 : m ≤ p.1 <;> by_cases h2 : m ≤ p.2 <;> simp [h1, h2, map_add, add_assoc]
  simp only [hexpand, Finset.sum_add_distrib]
  have hsum_left :
      (∑ p ∈ Finset.antidiagonal n,
        if m ≤ p.1 then
          Bop (T₁ (FormalPowerSeries.coeff (p.1 - m) x)) (FormalPowerSeries.coeff p.2 y)
        else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          Bop (T₁ (FormalPowerSeries.coeff p.1 x)) (FormalPowerSeries.coeff p.2 y)
      else 0 := by
    rw [← Finset.sum_filter]
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      exact (sum_antidiagonal_shift_left n m h1
        (fun a b ↦ Bop (T₁ (FormalPowerSeries.coeff a x)) (FormalPowerSeries.coeff b y))).symm
    · simp only [h1, ↓reduceIte]
      have hf1 : (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.1) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
          iff_false, not_and]; omega
      simp [hf1]
  have hsum_right :
      (∑ p ∈ Finset.antidiagonal n,
        if m ≤ p.2 then
          Bop (FormalPowerSeries.coeff p.1 x) (T₂ (FormalPowerSeries.coeff (p.2 - m) y))
        else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          Bop (FormalPowerSeries.coeff p.1 x) (T₂ (FormalPowerSeries.coeff p.2 y))
      else 0 := by
    rw [← Finset.sum_filter]
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      exact (sum_antidiagonal_shift_right n m h1
        (fun a b ↦ Bop (FormalPowerSeries.coeff a x) (T₂ (FormalPowerSeries.coeff b y)))).symm
    · simp only [h1, ↓reduceIte]
      have hf2 : (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.2) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
          iff_false, not_and]; omega
      simp [hf2]
  have hsum_both :
      (∑ p ∈ Finset.antidiagonal n,
        if m ≤ p.1 ∧ m ≤ p.2 then
          Bop (T₁ (FormalPowerSeries.coeff (p.1 - m) x)) (T₂ (FormalPowerSeries.coeff (p.2 - m) y))
        else 0) =
      if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          Bop (T₁ (FormalPowerSeries.coeff p.1 x)) (T₂ (FormalPowerSeries.coeff p.2 y))
      else 0 := by
    rw [← Finset.sum_filter]
    by_cases h2 : 2 * m ≤ n
    · simp only [h2, ↓reduceIte]
      exact (sum_antidiagonal_shift_both n m h2
        (fun a b ↦ Bop (T₁ (FormalPowerSeries.coeff a x)) (T₂ (FormalPowerSeries.coeff b y)))).symm
    · simp only [h2, ↓reduceIte]
      have hf12 : (Finset.antidiagonal n).filter (fun p ↦ m ≤ p.1 ∧ m ≤ p.2) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
          iff_false, not_and]; omega
      simp [hf12]
  rw [hsum_left, hsum_right, hsum_both]
  by_cases h1 : m ≤ n <;> simp [h1, add_assoc]

/-- For `m > 0` and `x ∈ Nij(K₀)`, `powerSeriesLeibnizEndo (stepPhiSeq m x)` preserves the
Leibniz bracket on `PowerSeriesLeibniz L`. -/
theorem stepPhi_map_lie {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {x : L} (hx : IsNijenhuisElem B H K₀ x) {m : ℕ} (hm : 0 < m)
    (y z : PowerSeriesLeibniz L) :
    powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) ⁅y, z⁆ =
      ⁅powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) y,
        powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) z⁆ := by
  ext n
  have hL := powerSeriesLeibnizEndo_degShiftSeq_coeff hm (leftMulMap (R := R) x) ⁅y, z⁆ n
  have hR := degShift_bilinear_expand (LeftLeibnizAlgebra.bracketBil R L) hm
    (leftMulMap (R := R) x) (leftMulMap (R := R) x)
    (PowerSeriesLeibniz.ofSeries.symm y) (PowerSeriesLeibniz.ofSeries.symm z) n
  change PowerSeriesLeibniz.coeff n
      (powerSeriesLeibnizEndo (R := R) (degShiftSeq m (leftMulMap (R := R) x)) ⁅y, z⁆) =
    ∑ p ∈ Finset.antidiagonal n,
      (LeftLeibnizAlgebra.bracketBil R L)
        (FormalPowerSeries.coeff p.1 (powerSeriesLinearMap (degShiftSeq m (leftMulMap (R := R) x))
          (PowerSeriesLeibniz.ofSeries.symm y)))
        (FormalPowerSeries.coeff p.2 (powerSeriesLinearMap (degShiftSeq m (leftMulMap (R := R) x))
          (PowerSeriesLeibniz.ofSeries.symm z)))
  rw [hL, hR]
  simp only [PowerSeriesLeibniz.coeff_lie, leftMulMap_apply,
    LeftLeibnizAlgebra.bracketBil_apply, Finset.sum_add_distrib]
  have hmid :
      (if m ≤ n then
        ⁅x, ∑ p ∈ Finset.antidiagonal (n - m),
          ⁅FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y),
            FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)⁆⁆
      else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          (⁅⁅x, FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)⁆,
              FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)⁆ +
            ⁅FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y),
              ⁅x, FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)⁆⁆)
      else 0 := by
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      change LeftLeibnizAlgebra.bracketBil R L x _ = _
      rw [map_sum (LeftLeibnizAlgebra.bracketBil R L x)]
      refine Finset.sum_congr rfl fun p _ ↦ leibniz_lie x _ _
    · simp [h1]
  have hquad :
      (if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          ⁅⁅x, FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)⁆,
            ⁅x, FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)⁆⁆
      else 0) = 0 := by
    by_cases h2 : 2 * m ≤ n
    · simp only [h2, ↓reduceIte]
      exact Finset.sum_eq_zero fun p _ ↦ hx.2.1 _ _
    · simp [h2]
  erw [hmid, hquad, add_zero]
  by_cases h1 : m ≤ n
  · simp only [h1, ↓reduceIte, Finset.sum_add_distrib]
    rfl
  · simp only [h1, ↓reduceIte, add_zero]
    rfl

/-- For `m > 0` and `x ∈ Nij(K₀)`, `powerSeriesLinearMap (stepPsiSeq B H K₀ m x)` intertwines
`(powerSeriesBimodule B).lact`. -/
theorem stepPsi_lact {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {x : L} (hx : IsNijenhuisElem B H K₀ x) {m : ℕ} (hm : 0 < m)
    (y : PowerSeriesLeibniz L) (u : FormalPowerSeries V) :
    powerSeriesLinearMap (stepPsiSeq B H K₀ m x) ((powerSeriesBimodule B).lact y u) =
      (powerSeriesBimodule B).lact (powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) y)
        (powerSeriesLinearMap (stepPsiSeq B H K₀ m x) u) := by
  ext n
  let Tx := leftMulMap (R := R) x
  let Sx := B.lact x + (H x).comp K₀
  have hL := powerSeriesLinearMap_degShiftSeq_coeff hm Sx ((powerSeriesBimodule B).lact y u) n
  have hR := degShift_bilinear_expand B.lact hm Tx Sx (PowerSeriesLeibniz.ofSeries.symm y) u n
  change FormalPowerSeries.coeff n
      (powerSeriesLinearMap (degShiftSeq m Sx) ((powerSeriesBimodule B).lact y u)) =
    ∑ p ∈ Finset.antidiagonal n,
      B.lact (FormalPowerSeries.coeff p.1 (powerSeriesLinearMap (degShiftSeq m Tx)
          (PowerSeriesLeibniz.ofSeries.symm y)))
        (FormalPowerSeries.coeff p.2 (powerSeriesLinearMap (degShiftSeq m Sx) u))
  rw [hL, hR]
  simp only [powerSeriesBimodule_lact_coeff, map_sum Sx, Finset.sum_add_distrib]
  obtain ⟨_, _, ⟨hx3a, hx3b⟩, _, _⟩ := hx
  have hmid :
      (if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          Sx (B.lact (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
            (FormalPowerSeries.coeff p.2 u))
      else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          (B.lact (Tx (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)))
              (FormalPowerSeries.coeff p.2 u) +
            B.lact (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
              (Sx (FormalPowerSeries.coeff p.2 u)))
      else 0 := by
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Sx, Tx, LinearMap.add_apply, LinearMap.comp_apply, leftMulMap_apply]
      rw [B.lact_lact x (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
          (FormalPowerSeries.coeff p.2 u),
        hx3a (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
          (FormalPowerSeries.coeff p.2 u)]
      simp only [map_add]
      abel_nf
    · simp [h1]
  have hquad :
      (if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          B.lact (Tx (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)))
            (Sx (FormalPowerSeries.coeff p.2 u))
      else 0) = 0 := by
    by_cases h2 : 2 * m ≤ n
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact hx3b (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
        (FormalPowerSeries.coeff p.2 u)
    · simp [h2]
  erw [hmid, hquad, add_zero]
  by_cases h1 : m ≤ n
  · simp only [h1, ↓reduceIte, Finset.sum_add_distrib]
    rfl
  · simp only [h1, ↓reduceIte, add_zero]
    rfl

/-- For `m > 0` and `x ∈ Nij(K₀)`, `powerSeriesLinearMap (stepPsiSeq B H K₀ m x)` intertwines
`(powerSeriesBimodule B).ract`. -/
theorem stepPsi_ract {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {x : L} (hx : IsNijenhuisElem B H K₀ x) {m : ℕ} (hm : 0 < m)
    (y : PowerSeriesLeibniz L) (u : FormalPowerSeries V) :
    powerSeriesLinearMap (stepPsiSeq B H K₀ m x) ((powerSeriesBimodule B).ract u y) =
      (powerSeriesBimodule B).ract (powerSeriesLinearMap (stepPsiSeq B H K₀ m x) u)
        (powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) y) := by
  ext n
  let Tx := leftMulMap (R := R) x
  let Sx := B.lact x + (H x).comp K₀
  have hL := powerSeriesLinearMap_degShiftSeq_coeff hm Sx ((powerSeriesBimodule B).ract u y) n
  have hR := degShift_bilinear_expand B.ract hm Sx Tx u (PowerSeriesLeibniz.ofSeries.symm y) n
  change FormalPowerSeries.coeff n
      (powerSeriesLinearMap (degShiftSeq m Sx) ((powerSeriesBimodule B).ract u y)) =
    ∑ p ∈ Finset.antidiagonal n,
      B.ract (FormalPowerSeries.coeff p.1 (powerSeriesLinearMap (degShiftSeq m Sx) u))
        (FormalPowerSeries.coeff p.2 (powerSeriesLinearMap (degShiftSeq m Tx)
          (PowerSeriesLeibniz.ofSeries.symm y)))
  rw [hL, hR]
  simp only [powerSeriesBimodule_ract_coeff, map_sum Sx, Finset.sum_add_distrib]
  obtain ⟨_, _, _, ⟨hx4a, hx4b⟩, _⟩ := hx
  have hmid :
      (if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          Sx (B.ract (FormalPowerSeries.coeff p.1 u)
            (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y)))
      else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          (B.ract (Sx (FormalPowerSeries.coeff p.1 u))
              (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y)) +
            B.ract (FormalPowerSeries.coeff p.1 u)
              (Tx (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y))))
      else 0 := by
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Sx, Tx, LinearMap.add_apply, LinearMap.comp_apply, leftMulMap_apply]
      rw [B.lact_ract x (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y))
          (FormalPowerSeries.coeff p.1 u),
        hx4a (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y))
          (FormalPowerSeries.coeff p.1 u)]
      simp only [map_add, LinearMap.add_apply]
      abel_nf
    · simp [h1]
  have hquad :
      (if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          B.ract (Sx (FormalPowerSeries.coeff p.1 u))
            (Tx (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y)))
      else 0) = 0 := by
    by_cases h2 : 2 * m ≤ n
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact hx4b (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm y))
        (FormalPowerSeries.coeff p.1 u)
    · simp [h2]
  erw [hmid, hquad, add_zero]
  by_cases h1 : m ≤ n <;> simp [h1, Finset.sum_add_distrib] <;> rfl

/-- For `m > 0` and `x ∈ Nij(K₀)`, `powerSeriesLinearMap (stepPsiSeq B H K₀ m x)` intertwines
`powerSeriesCocycle H`. -/
theorem stepPsi_cocycle {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {x : L} (hx : IsNijenhuisElem B H K₀ x) {m : ℕ} (hm : 0 < m)
    (y z : PowerSeriesLeibniz L) :
    powerSeriesLinearMap (stepPsiSeq B H K₀ m x) (powerSeriesCocycle H y z) =
      powerSeriesCocycle H (powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) y)
        (powerSeriesLeibnizEndo (R := R) (stepPhiSeq m x) z) := by
  ext n
  let Tx := leftMulMap (R := R) x
  let Sx := B.lact x + (H x).comp K₀
  have hL := powerSeriesLinearMap_degShiftSeq_coeff hm Sx (powerSeriesCocycle H y z) n
  have hR := degShift_bilinear_expand H hm Tx Tx
    (PowerSeriesLeibniz.ofSeries.symm y) (PowerSeriesLeibniz.ofSeries.symm z) n
  change FormalPowerSeries.coeff n
      (powerSeriesLinearMap (degShiftSeq m Sx) (powerSeriesCocycle H y z)) =
    ∑ p ∈ Finset.antidiagonal n,
      H (FormalPowerSeries.coeff p.1 (powerSeriesLinearMap (degShiftSeq m Tx)
          (PowerSeriesLeibniz.ofSeries.symm y)))
        (FormalPowerSeries.coeff p.2 (powerSeriesLinearMap (degShiftSeq m Tx)
          (PowerSeriesLeibniz.ofSeries.symm z)))
  rw [hL, hR]
  simp only [powerSeriesCocycle_coeff, map_sum Sx, Finset.sum_add_distrib]
  obtain ⟨_, _, _, _, hx5a, hx5b⟩ := hx
  have hmid :
      (if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          Sx (H (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
            (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)))
      else 0) =
      if m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - m),
          (H (Tx (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)))
              (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)) +
            H (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
              (Tx (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z))))
      else 0 := by
    by_cases h1 : m ≤ n
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact hx5a (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
        (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z))
    · simp [h1]
  have hquad :
      (if 2 * m ≤ n then
        ∑ p ∈ Finset.antidiagonal (n - 2 * m),
          H (Tx (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y)))
            (Tx (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z)))
      else 0) = 0 := by
    by_cases h2 : 2 * m ≤ n
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact hx5b (FormalPowerSeries.coeff p.1 (PowerSeriesLeibniz.ofSeries.symm y))
        (FormalPowerSeries.coeff p.2 (PowerSeriesLeibniz.ofSeries.symm z))
    · simp [h2]
  erw [hmid, hquad, add_zero]
  by_cases h1 : m ≤ n <;> simp [h1, Finset.sum_add_distrib] <;> rfl

/-- Prefix product `Φ^{(k)}_t ∘ ⋯ ∘ Φ^{(1)}_t` of elementary degree-`j` sequences on `L`. -/
noncomputable def prefixPhiSeq (xSeq : ℕ → L) : ℕ → ℕ → (L →ₗ[R] L)
  | 0 => fun n ↦ if n = 0 then LinearMap.id else 0
  | k + 1 => fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        (stepPhiSeq (k + 1) (xSeq (k + 1)) p.1).comp (prefixPhiSeq xSeq k p.2)

/-- Prefix product `Ψ^{(k)}_t ∘ ⋯ ∘ Ψ^{(1)}_t` of elementary degree-`j` sequences on `V`. -/
noncomputable def prefixPsiSeq (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) : ℕ → ℕ → (V →ₗ[R] V)
  | 0 => fun n ↦ if n = 0 then LinearMap.id else 0
  | k + 1 => fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        (stepPsiSeq B H K₀ (k + 1) (xSeq (k + 1)) p.1).comp (prefixPsiSeq B H K₀ xSeq k p.2)

private theorem prefixPhiSeq_succ_eq_of_lt (xSeq : ℕ → L) {k n : ℕ} (hnk : n < k + 1) :
    prefixPhiSeq (R := R) xSeq (k + 1) n = prefixPhiSeq (R := R) xSeq k n := by
  simp only [prefixPhiSeq]
  rw [Finset.sum_eq_single (0, n)]
  · simp [stepPhiSeq, degShiftSeq]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    have hp0 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
    have hp1 : p.1 < k + 1 := by omega
    simp [stepPhiSeq, degShiftSeq, hp0, hp1.ne]
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, zero_add, not_true_eq_false] at hnot

private theorem prefixPsiSeq_succ_eq_of_lt (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) {k n : ℕ} (hnk : n < k + 1) :
    prefixPsiSeq B H K₀ xSeq (k + 1) n = prefixPsiSeq B H K₀ xSeq k n := by
  simp only [prefixPsiSeq]
  rw [Finset.sum_eq_single (0, n)]
  · simp [stepPsiSeq, degShiftSeq]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    have hp0 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
    have hp1 : p.1 < k + 1 := by omega
    simp [stepPsiSeq, degShiftSeq, hp0, hp1.ne]
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, zero_add, not_true_eq_false] at hnot

private theorem prefixPhiSeq_eq_of_le (xSeq : ℕ → L) {k n : ℕ} (hnk : n ≤ k) :
    prefixPhiSeq (R := R) xSeq k n = prefixPhiSeq (R := R) xSeq n n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
    subst hn0; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hnk with hnm | rfl
    · rw [prefixPhiSeq_succ_eq_of_lt (R := R) xSeq (by omega), ih hnm]
    · rfl

private theorem prefixPsiSeq_eq_of_le (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) {k n : ℕ} (hnk : n ≤ k) :
    prefixPsiSeq B H K₀ xSeq k n = prefixPsiSeq B H K₀ xSeq n n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
    subst hn0; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hnk with hnm | rfl
    · rw [prefixPsiSeq_succ_eq_of_lt B H K₀ xSeq (by omega), ih hnm]
    · rfl

/-- Stabilized infinite product sequence `⋯ ∘ Φ^{(2)}_t ∘ Φ^{(1)}_t` on `L`. -/
noncomputable def infPhiSeq (xSeq : ℕ → L) (n : ℕ) : L →ₗ[R] L :=
  prefixPhiSeq (R := R) xSeq n n

/-- Stabilized infinite product sequence `⋯ ∘ Ψ^{(2)}_t ∘ Ψ^{(1)}_t` on `V`. -/
noncomputable def infPsiSeq (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) (n : ℕ) : V →ₗ[R] V :=
  prefixPsiSeq B H K₀ xSeq n n

private theorem infPhiSeq_zero (xSeq : ℕ → L) : infPhiSeq (R := R) xSeq 0 = LinearMap.id := rfl

private theorem infPhiSeq_one (xSeq : ℕ → L) :
    infPhiSeq (R := R) xSeq 1 = leftMulMap (R := R) (xSeq 1) := by
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  simp [infPhiSeq, prefixPhiSeq, stepPhiSeq, degShiftSeq, had1,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]

private theorem infPsiSeq_zero (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) : infPsiSeq B H K₀ xSeq 0 = LinearMap.id := rfl

private theorem infPsiSeq_one (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) :
    infPsiSeq B H K₀ xSeq 1 = B.lact (xSeq 1) + (H (xSeq 1)).comp K₀ := by
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  simp [infPsiSeq, prefixPsiSeq, stepPsiSeq, degShiftSeq, had1,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]

private theorem prefixPhiSeq_congr (s₁ s₂ : ℕ → L) :
    ∀ (k : ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → s₁ j = s₂ j) →
      prefixPhiSeq (R := R) s₁ k = prefixPhiSeq (R := R) s₂ k
  | 0, _ => rfl
  | k + 1, hs => by
    ext n y
    simp only [prefixPhiSeq, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hs (k + 1) (by omega) (le_refl _),
      prefixPhiSeq_congr s₁ s₂ k fun j hj1 hjk ↦ hs j hj1 (by omega)]

private theorem prefixPsiSeq_congr (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (s₁ s₂ : ℕ → L) :
    ∀ (k : ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → s₁ j = s₂ j) →
      prefixPsiSeq B H K₀ s₁ k = prefixPsiSeq B H K₀ s₂ k
  | 0, _ => rfl
  | k + 1, hs => by
    ext n u
    simp only [prefixPsiSeq, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hs (k + 1) (by omega) (le_refl _),
      prefixPsiSeq_congr B H K₀ s₁ s₂ k fun j hj1 hjk ↦ hs j hj1 (by omega)]

private theorem infPhi_coeff_eq_prefix (xSeq : ℕ → L) (y : PowerSeriesLeibniz L)
    {N n : ℕ} (hnN : n ≤ N) :
    PowerSeriesLeibniz.coeff n
        (powerSeriesLeibnizEndo (R := R) (infPhiSeq (R := R) xSeq) y) =
      PowerSeriesLeibniz.coeff n
        (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq N) y) := by
  simp only [powerSeriesLeibnizEndo_coeff]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_antidiagonal] at hp
  rw [infPhiSeq, ← prefixPhiSeq_eq_of_le (R := R) xSeq (k := N) (n := p.1) (by omega)]

private theorem infPsi_coeff_eq_prefix (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (xSeq : ℕ → L) (u : FormalPowerSeries V) {N n : ℕ} (hnN : n ≤ N) :
    FormalPowerSeries.coeff n (powerSeriesLinearMap (infPsiSeq B H K₀ xSeq) u) =
      FormalPowerSeries.coeff n (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq N) u) := by
  simp only [powerSeriesLinearMap_coeff]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_antidiagonal] at hp
  rw [infPsiSeq, ← prefixPsiSeq_eq_of_le B H K₀ xSeq (k := N) (n := p.1) (by omega)]

private theorem prefix_intertwine_all
    {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {xSeq : ℕ → L} (hx : ∀ k : ℕ, 1 ≤ k → IsNijenhuisElem B H K₀ (xSeq k)) :
    ∀ k : ℕ,
      (∀ y z : PowerSeriesLeibniz L,
        powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) ⁅y, z⁆ =
          ⁅powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) y,
            powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) z⁆) ∧
      (∀ (y : PowerSeriesLeibniz L) (u : FormalPowerSeries V),
        powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k) ((powerSeriesBimodule B).lact y u) =
          (powerSeriesBimodule B).lact
            (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) y)
            (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k) u)) ∧
      (∀ (y : PowerSeriesLeibniz L) (u : FormalPowerSeries V),
        powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k) ((powerSeriesBimodule B).ract u y) =
          (powerSeriesBimodule B).ract (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k) u)
            (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) y)) ∧
      (∀ y z : PowerSeriesLeibniz L,
        powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k) (powerSeriesCocycle H y z) =
          powerSeriesCocycle H (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) y)
            (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k) z))
  | 0 => by
    have hφ0 : powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq 0) = LinearMap.id :=
      powerSeriesLeibnizEndo_id
    have hψ0 : powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq 0) = LinearMap.id :=
      powerSeriesLinearMap_id
    simp only [hφ0, hψ0, LinearMap.id_coe, id_eq]
    exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | k + 1 => by
    obtain ⟨ih_lie, ih_lact, ih_ract, ih_coc⟩ := prefix_intertwine_all hx k
    have hφ_comp : powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq (k + 1)) =
        (powerSeriesLeibnizEndo (R := R) (stepPhiSeq (k + 1) (xSeq (k + 1)))).comp
          (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq k)) :=
      (powerSeriesLeibnizEndo_comp _ _).symm
    have hψ_comp : powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq (k + 1)) =
        (powerSeriesLinearMap (stepPsiSeq B H K₀ (k + 1) (xSeq (k + 1)))).comp
          (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k)) :=
      (powerSeriesLinearMap_comp _ _).symm
    have hxk := hx (k + 1) (by omega)
    refine ⟨fun y z ↦ ?_, fun y u ↦ ?_, fun y u ↦ ?_, fun y z ↦ ?_⟩
    · simp only [hφ_comp, LinearMap.comp_apply, ih_lie]
      exact stepPhi_map_lie hxk (by omega) _ _
    · simp only [hφ_comp, hψ_comp, LinearMap.comp_apply, ih_lact]
      exact stepPsi_lact hxk (by omega) _ _
    · simp only [hφ_comp, hψ_comp, LinearMap.comp_apply, ih_ract]
      exact stepPsi_ract hxk (by omega) _ _
    · simp only [hφ_comp, hψ_comp, LinearMap.comp_apply, ih_coc]
      exact stepPsi_cocycle hxk (by omega) _ _

/-- Inductive stage data at step `k` in the degree-by-degree rigidity reduction. -/
private structure RigidityStage (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K : ℕ → (V →ₗ[R] L)) (k : ℕ) where
  Kcur : ℕ → (V →ₗ[R] L)
  xSeq : ℕ → L
  hdef : IsFormalDeformation B H K₀ Kcur
  hvanish : ∀ j : ℕ, 1 ≤ j → j ≤ k → Kcur j = 0
  hnij : ∀ j : ℕ, 1 ≤ j → j ≤ k → IsNijenhuisElem B H K₀ (xSeq j)
  hcomp : (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq xSeq k)).comp (powerSeriesLeibnizMap K) =
    (powerSeriesLeibnizMap Kcur).comp (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq k))

private theorem vanishing_one_cocycle_of_isFormalDeformation
    {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {Kcur : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation B H K₀ Kcur)
    {k : ℕ} (hvanish : ∀ j : ℕ, 1 ≤ j → j ≤ k → Kcur j = 0) :
    operatorD1 B H K₀ (Kcur (k + 1)) = 0 := by
  rw [operatorD1_eq_zero_iff]
  intro u v
  have hdeg := hdef.2 (k + 1) u v
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  have h1 : ∑ p ∈ Finset.antidiagonal (k + 1), ⁅Kcur p.1 u, Kcur p.2 v⁆ =
      ⁅K₀ u, Kcur (k + 1) v⁆ + ⁅Kcur (k + 1) u, K₀ v⁆ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
      (fun p ↦ p.1 = 0 ∨ p.1 = k + 1)]
    have hrest : ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ ¬ (p.1 = 0 ∨ p.1 = k + 1)),
        ⁅Kcur p.1 u, Kcur p.2 v⁆ = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_or] at hp
      rw [hvanish p.1 (by omega) (by omega), LinearMap.zero_apply, LeftLeibnizRing.zero_lie]
    rw [hrest, add_zero]
    have hpair : (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 = 0 ∨ p.1 = k + 1) =
        {(0, k + 1), (k + 1, 0)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]; omega
    rw [hpair, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega), hdef.1]
  have h2 : ∑ p ∈ Finset.antidiagonal (k + 1),
      Kcur p.1 (B.lact (Kcur p.2 u) v + B.ract u (Kcur p.2 v)) =
      K₀ (B.lact (Kcur (k + 1) u) v + B.ract u (Kcur (k + 1) v)) +
        Kcur (k + 1) (B.lact (K₀ u) v + B.ract u (K₀ v)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
      (fun p ↦ p.1 = 0 ∨ p.1 = k + 1)]
    have hrest : ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ ¬ (p.1 = 0 ∨ p.1 = k + 1)),
        Kcur p.1 (B.lact (Kcur p.2 u) v + B.ract u (Kcur p.2 v)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_or] at hp
      rw [hvanish p.1 (by omega) (by omega), LinearMap.zero_apply]
    rw [hrest, add_zero]
    have hpair : (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 = 0 ∨ p.1 = k + 1) =
        {(0, k + 1), (k + 1, 0)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]; omega
    rw [hpair, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega), hdef.1]
  have h3 : ∑ p ∈ Finset.antidiagonal (k + 1),
      ∑ q ∈ Finset.antidiagonal p.2, Kcur p.1 (H (Kcur q.1 u) (Kcur q.2 v)) =
      K₀ (H (Kcur (k + 1) u) (K₀ v) + H (K₀ u) (Kcur (k + 1) v)) +
        Kcur (k + 1) (H (K₀ u) (K₀ v)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
      (fun p ↦ p.1 = 0 ∨ p.1 = k + 1)]
    have hrest : ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p ↦ ¬ (p.1 = 0 ∨ p.1 = k + 1)),
        ∑ q ∈ Finset.antidiagonal p.2, Kcur p.1 (H (Kcur q.1 u) (Kcur q.2 v)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_or] at hp
      rw [hvanish p.1 (by omega) (by omega), LinearMap.zero_apply]
    rw [hrest, add_zero]
    have hpair : (Finset.antidiagonal (k + 1)).filter (fun p ↦ p.1 = 0 ∨ p.1 = k + 1) =
        {(0, k + 1), (k + 1, 0)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]; omega
    rw [hpair, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega)]
    dsimp only
    rw [hdef.1, had0, Finset.sum_singleton]
    dsimp only
    rw [hdef.1]
    have hq_inner : ∑ q ∈ Finset.antidiagonal (k + 1), K₀ (H (Kcur q.1 u) (Kcur q.2 v)) =
        K₀ (H (K₀ u) (Kcur (k + 1) v) + H (Kcur (k + 1) u) (K₀ v)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
        (fun q ↦ q.1 = 0 ∨ q.1 = k + 1)]
      have hqrest : ∑ q ∈ (Finset.antidiagonal (k + 1)).filter (fun q ↦ ¬ (q.1 = 0 ∨ q.1 = k + 1)),
          K₀ (H (Kcur q.1 u) (Kcur q.2 v)) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_or] at hq
        rw [hvanish q.1 (by omega) (by omega), LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
          map_zero]
      rw [hqrest, add_zero, hpair,
        Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega), hdef.1]
      simp [map_add]
    rw [hq_inner, add_comm (H (K₀ u) (Kcur (k + 1) v))]
  rw [h1, h2, h3] at hdeg
  rw [hdeg]; simp only [map_add]; abel

private theorem pushforward_isFormalDeformation
    {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    {K K' : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation B H K₀ K) (h'0 : K' 0 = K₀)
    {Φ : LeibnizHom (PowerSeries R) (PowerSeriesLeibniz L) (PowerSeriesLeibniz L)}
    {Ψ : FormalPowerSeries V ≃ₗ[PowerSeries R] FormalPowerSeries V}
    (hhom : IsTwistedRotaBaxterHom (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K) (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K') Φ Ψ.toLinearMap) :
    IsFormalDeformation B H K₀ K' := by
  rw [isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries] at hdef ⊢
  refine ⟨h'0, fun u v ↦ ?_⟩
  let u' := Ψ.symm u
  let v' := Ψ.symm v
  have hu : Ψ u' = u := Ψ.apply_symm_apply u
  have hv : Ψ v' = v := Ψ.apply_symm_apply v
  rw [← hu, ← hv]
  have hK'u : powerSeriesLeibnizMap K' (Ψ u') = Φ (powerSeriesLeibnizMap K u') :=
    (LinearMap.congr_fun hhom.1 u').symm
  have hK'v : powerSeriesLeibnizMap K' (Ψ v') = Φ (powerSeriesLeibnizMap K v') :=
    (LinearMap.congr_fun hhom.1 v').symm
  have hlact :
      (powerSeriesBimodule B).lact (Φ (powerSeriesLeibnizMap K u')) (Ψ v') =
        Ψ ((powerSeriesBimodule B).lact (powerSeriesLeibnizMap K u') v') :=
    (hhom.2.1 (powerSeriesLeibnizMap K u') v').symm
  have hract :
      (powerSeriesBimodule B).ract (Ψ u') (Φ (powerSeriesLeibnizMap K v')) =
        Ψ ((powerSeriesBimodule B).ract u' (powerSeriesLeibnizMap K v')) :=
    (hhom.2.2.1 (powerSeriesLeibnizMap K v') u').symm
  have hcoc :
      powerSeriesCocycle H (Φ (powerSeriesLeibnizMap K u')) (Φ (powerSeriesLeibnizMap K v')) =
        Ψ (powerSeriesCocycle H (powerSeriesLeibnizMap K u') (powerSeriesLeibnizMap K v')) :=
    (hhom.2.2.2 (powerSeriesLeibnizMap K u') (powerSeriesLeibnizMap K v')).symm
  rw [hK'u, hK'v, ← Φ.map_lie, hdef.2 u' v', hlact, hract, hcoc, ← map_add Ψ, ← map_add Ψ]
  change (Φ.toLinearMap.comp (powerSeriesLeibnizMap K))
      (((powerSeriesBimodule B).lact ((powerSeriesLeibnizMap K) u') v' +
          (powerSeriesBimodule B).ract u' ((powerSeriesLeibnizMap K) v')) +
        (powerSeriesCocycle H) ((powerSeriesLeibnizMap K) u') ((powerSeriesLeibnizMap K) v')) =
    ((powerSeriesLeibnizMap K').comp Ψ.toLinearMap)
      (((powerSeriesBimodule B).lact ((powerSeriesLeibnizMap K) u') v' +
          (powerSeriesBimodule B).ract u' ((powerSeriesLeibnizMap K) v')) +
        (powerSeriesCocycle H) ((powerSeriesLeibnizMap K) u') ((powerSeriesLeibnizMap K) v'))
  exact LinearMap.congr_fun hhom.1
    (((powerSeriesBimodule B).lact ((powerSeriesLeibnizMap K) u') v' +
        (powerSeriesBimodule B).ract u' ((powerSeriesLeibnizMap K) v')) +
      (powerSeriesCocycle H) ((powerSeriesLeibnizMap K) u') ((powerSeriesLeibnizMap K) v'))

private theorem sum_antidiagonal_assoc {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 =
      ∑ u ∈ Finset.antidiagonal n, ∑ v ∈ Finset.antidiagonal u.2, F u.1 v.1 v.2 := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (z : Σ p : ℕ × ℕ, ℕ × ℕ) _ ↦
      (⟨(z.2.1, z.2.2 + z.1.2), (z.2.2, z.1.2)⟩ : Σ u : ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz ⊢
    exact ⟨by omega, trivial⟩
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz₁ hz₂
    have h1 := congrArg (fun w : Σ u : ℕ × ℕ, ℕ × ℕ ↦ w.1.1) h
    have h2 := congrArg (fun w : Σ u : ℕ × ℕ, ℕ × ℕ ↦ w.2.1) h
    have h3 := congrArg (fun w : Σ u : ℕ × ℕ, ℕ × ℕ ↦ w.2.2) h
    rcases z₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases z₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    dsimp only at hz₁ hz₂ h1 h2 h3
    have ha : a₁ = a₂ := by omega
    subst ha; subst h1; subst h2; subst h3
    rfl
  · intro w hw
    rcases w with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hw
    refine ⟨⟨(a + c, d), (a, c)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · have hb : c + d = b := by omega
      subst hb
      rfl
  · intro z _
    rfl

/-- If every `1`-cocycle in `Z¹_K(V, L)` lies in `∂_K(Nij(K))`, then `K` is rigid. -/
theorem isRigidTwistedRotaBaxterOp_of_cocycle_subset_nijenhuis
    {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L}
    (hsub : ∀ f : V →ₗ[R] L, operatorD1 B H K₀ f = 0 →
      ∃ x ∈ nijenhuisSet B H K₀, f = operatorD0 B H K₀ x) :
    IsRigidTwistedRotaBaxterOp B H K₀ := by
  intro K hdef
  let stage0 : RigidityStage B H K₀ K 0 := by
    refine ⟨K, fun _ ↦ (0 : L), hdef, fun _ h1 h0 ↦ by omega, fun _ h1 h0 ↦ by omega, ?_⟩
    have hφ0 : powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) (fun _ ↦ (0 : L)) 0) =
        LinearMap.id :=
      powerSeriesLeibnizEndo_id
    have hψ0 : powerSeriesLinearMap (prefixPsiSeq B H K₀ (fun _ ↦ (0 : L)) 0) = LinearMap.id :=
      powerSeriesLinearMap_id
    rw [hφ0, hψ0, LinearMap.id_comp, LinearMap.comp_id]
  let stageStep : ∀ (k : ℕ) (st : RigidityStage B H K₀ K k),
      Σ' st' : RigidityStage B H K₀ K (k + 1),
        ∀ j : ℕ, j ≠ k + 1 → st'.xSeq j = st.xSeq j := by
    intro k st
    have hd1 := vanishing_one_cocycle_of_isFormalDeformation st.hdef st.hvanish
    have hex := hsub (st.Kcur (k + 1)) hd1
    let x_next : L := Classical.choose hex
    have hx_spec : x_next ∈ nijenhuisSet B H K₀ ∧ st.Kcur (k + 1) = operatorD0 B H K₀ x_next :=
      Classical.choose_spec hex
    have hx_mem : IsNijenhuisElem B H K₀ x_next := (mem_nijenhuisSet_iff _ _ _ _).mp hx_spec.1
    have hx_eq : st.Kcur (k + 1) = operatorD0 B H K₀ x_next := hx_spec.2
    let stepφ := stepPhiSeq (R := R) (k + 1) x_next
    let stepψ := stepPsiSeq B H K₀ (k + 1) x_next
    let stepψ_inv := powerSeriesInvSeq stepψ
    let Knext_seq : ℕ → (V →ₗ[R] L) := fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        (stepφ p.1).comp (∑ q ∈ Finset.antidiagonal p.2, (st.Kcur q.1).comp (stepψ_inv q.2))
    have hKnext_map : powerSeriesLeibnizMap Knext_seq =
        (powerSeriesLeibnizEndo (R := R) stepφ).comp
          ((powerSeriesLeibnizMap st.Kcur).comp (powerSeriesLinearMap stepψ_inv)) := by
      ext u n
      simp only [Knext_seq, LinearMap.comp_apply, powerSeriesLeibnizMap_coeff,
        powerSeriesLeibnizEndo_coeff, powerSeriesLinearMap_coeff, LinearMap.sum_apply,
        map_sum]
      rw [sum_antidiagonal_assoc n (fun a b c ↦
        ∑ r ∈ Finset.antidiagonal b,
          stepφ a (st.Kcur r.1 (stepψ_inv r.2 (FormalPowerSeries.coeff c u))))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact sum_antidiagonal_assoc p.2 (fun q1 q2 c ↦
        stepφ p.1 (st.Kcur q1 (stepψ_inv q2 (FormalPowerSeries.coeff c u))))
    have hstep_intertwine :
        (powerSeriesLeibnizEndo (R := R) stepφ).comp (powerSeriesLeibnizMap st.Kcur) =
          (powerSeriesLeibnizMap Knext_seq).comp (powerSeriesLinearMap stepψ) := by
      rw [hKnext_map, LinearMap.comp_assoc, LinearMap.comp_assoc,
        powerSeriesLinearMap_invSeq_comp (rfl : stepψ 0 = LinearMap.id), LinearMap.comp_id]
    have hKnext_0 : Knext_seq 0 = K₀ := by
      simp [Knext_seq, stepφ, stepPhiSeq, degShiftSeq, stepψ_inv, powerSeriesInvSeq_zero, st.hdef.1]
    let Φstep : LeibnizHom (PowerSeries R) (PowerSeriesLeibniz L) (PowerSeriesLeibniz L) :=
      ⟨powerSeriesLeibnizEndo (R := R) stepφ, stepPhi_map_lie hx_mem (by omega)⟩
    let Ψstep : FormalPowerSeries V ≃ₗ[PowerSeries R] FormalPowerSeries V :=
      powerSeriesLinearEquiv (rfl : stepψ 0 = LinearMap.id)
    have hstep_hom : IsTwistedRotaBaxterHom (powerSeriesBimodule B) (powerSeriesCocycle H)
        (powerSeriesLeibnizMap st.Kcur) (powerSeriesBimodule B) (powerSeriesCocycle H)
        (powerSeriesLeibnizMap Knext_seq) Φstep Ψstep.toLinearMap :=
      ⟨hstep_intertwine,
       stepPsi_lact hx_mem (by omega),
       stepPsi_ract hx_mem (by omega),
       stepPsi_cocycle hx_mem (by omega)⟩
    have hKnext_def : IsFormalDeformation B H K₀ Knext_seq :=
      pushforward_isFormalDeformation st.hdef hKnext_0 hstep_hom
    have hKnext_le : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → Knext_seq j = 0 := by
      intro j hj1 hjk
      ext u
      have hcmp := congrArg (PowerSeriesLeibniz.coeff j)
        (LinearMap.congr_fun hstep_intertwine (FormalPowerSeries.const u))
      have hconst : ∀ (w : V) (m : ℕ),
          FormalPowerSeries.coeff m (FormalPowerSeries.const w) = if m = 0 then w else 0 := by
        intro w m; cases m <;> rfl
      have hL_j : PowerSeriesLeibniz.coeff j
          (powerSeriesLeibnizEndo (R := R) stepφ
            (powerSeriesLeibnizMap st.Kcur (FormalPowerSeries.const u))) =
          st.Kcur j u + if j = k + 1 then ⁅x_next, K₀ u⁆ else 0 := by
        dsimp only [stepφ, stepPhiSeq]
        rw [powerSeriesLeibnizEndo_degShiftSeq_coeff (by omega : 0 < k + 1)]
        have hcur_j : PowerSeriesLeibniz.coeff j
            (powerSeriesLeibnizMap st.Kcur (FormalPowerSeries.const u)) =
            st.Kcur j u := by
          simp only [powerSeriesLeibnizMap_coeff, hconst]
          rw [sum_antidiagonal_zero_right' j (fun a b ↦ st.Kcur a (if b = 0 then u else 0))
            (fun a b hb ↦ by simp [hb])]
          simp
        rw [hcur_j]; congr 1
        by_cases hjk_eq : j = k + 1
        · subst hjk_eq
          simp [st.hdef.1, leftMulMap_apply]
        · have hnot : ¬ (k + 1 ≤ j) := by omega
          simp [hjk_eq, hnot]
      have hR_j : PowerSeriesLeibniz.coeff j
          (powerSeriesLeibnizMap Knext_seq
            (powerSeriesLinearMap stepψ (FormalPowerSeries.const u))) =
          Knext_seq j u + if j = k + 1 then K₀ (B.lact x_next u + H x_next (K₀ u)) else 0 := by
        simp only [powerSeriesLeibnizMap_coeff]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal j)
          (fun p ↦ p.1 = 0 ∨ p.1 = j)]
        have hmid_zero : ∑ p ∈ (Finset.antidiagonal j).filter (fun p ↦ ¬ (p.1 = 0 ∨ p.1 = j)),
            Knext_seq p.1 (FormalPowerSeries.coeff p.2
              (powerSeriesLinearMap stepψ (FormalPowerSeries.const u))) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_or] at hp
          have hp2 : p.2 < k + 1 := by omega
          have hψp2 : FormalPowerSeries.coeff p.2
              (powerSeriesLinearMap stepψ (FormalPowerSeries.const u)) = 0 := by
            dsimp only [stepψ, stepPsiSeq]
            rw [powerSeriesLinearMap_degShiftSeq_coeff (by omega : 0 < k + 1)]
            have hp2_ne0 : p.2 ≠ 0 := by omega
            have hp2_not : ¬ (k + 1 ≤ p.2) := by omega
            simp [hconst, hp2_ne0, hp2_not]
          rw [hψp2, map_zero]
        rw [hmid_zero, add_zero]
        have hpair : (Finset.antidiagonal j).filter (fun p ↦ p.1 = 0 ∨ p.1 = j) =
            {(0, j), (j, 0)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
            Finset.mem_singleton, Prod.ext_iff]; omega
        rw [hpair, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega), hKnext_0]
        have hψ0 : FormalPowerSeries.coeff 0
            (powerSeriesLinearMap stepψ (FormalPowerSeries.const u)) = u := by
          dsimp only [stepψ, stepPsiSeq]
          simp
        have hψj : FormalPowerSeries.coeff j
            (powerSeriesLinearMap stepψ (FormalPowerSeries.const u)) =
            if j = k + 1 then B.lact x_next u + H x_next (K₀ u) else 0 := by
          dsimp only [stepψ, stepPsiSeq]
          rw [powerSeriesLinearMap_degShiftSeq_coeff (by omega : 0 < k + 1)]
          by_cases hjk_eq : j = k + 1
          · subst hjk_eq; simp
          · have hnot : ¬ (k + 1 ≤ j) := by omega
            have hj_ne0 : j ≠ 0 := by omega
            simp [hconst, hj_ne0, hjk_eq, hnot]
        rw [hψ0, hψj, add_comm]
        congr 1
        by_cases hjk_eq : j = k + 1 <;> simp [hjk_eq]
      simp only [LinearMap.comp_apply] at hcmp
      rw [hL_j, hR_j] at hcmp
      by_cases hjk_eq : j = k + 1
      · subst hjk_eq
        simp only [↓reduceIte] at hcmp
        have hsub0 : st.Kcur (k + 1) u - operatorD0 B H K₀ x_next u = Knext_seq (k + 1) u := by
          simp only [operatorD0_apply, inducedRact_apply]
          apply sub_eq_zero.mp
          calc
            st.Kcur (k + 1) u -
                -(⁅x_next, K₀ u⁆ - K₀ (B.lact x_next u) - K₀ (H x_next (K₀ u))) -
                Knext_seq (k + 1) u =
                (st.Kcur (k + 1) u + ⁅x_next, K₀ u⁆) -
                  (Knext_seq (k + 1) u + K₀ (B.lact x_next u + H x_next (K₀ u))) := by
              simp only [map_add]; abel
            _ = 0 := sub_eq_zero.mpr hcmp
        rw [hx_eq, sub_self] at hsub0
        exact hsub0.symm
      · simp only [hjk_eq, ↓reduceIte, add_zero] at hcmp
        rw [← hcmp]
        exact LinearMap.congr_fun (st.hvanish j hj1 (by omega)) u
    let xSeq' : ℕ → L := fun j ↦ if j = k + 1 then x_next else st.xSeq j
    have hprefix_phi : prefixPhiSeq (R := R) xSeq' (k + 1) =
        fun n ↦ ∑ p ∈ Finset.antidiagonal n,
          (stepφ p.1).comp (prefixPhiSeq (R := R) st.xSeq k p.2) := by
      have hstep_eq : stepPhiSeq (k + 1) (xSeq' (k + 1)) = stepφ := by simp [xSeq', stepφ]
      have hprev_eq : prefixPhiSeq (R := R) xSeq' k = prefixPhiSeq (R := R) st.xSeq k :=
        prefixPhiSeq_congr xSeq' st.xSeq k fun j hj1 hjk ↦ by
          have hne : j ≠ k + 1 := by omega
          simp [xSeq', hne]
      ext n y
      simp only [prefixPhiSeq, hstep_eq, hprev_eq, LinearMap.sum_apply, LinearMap.comp_apply]
    have hprefix_psi : prefixPsiSeq B H K₀ xSeq' (k + 1) =
        fun n ↦ ∑ p ∈ Finset.antidiagonal n,
          (stepψ p.1).comp (prefixPsiSeq B H K₀ st.xSeq k p.2) := by
      have hstep_eq : stepPsiSeq B H K₀ (k + 1) (xSeq' (k + 1)) = stepψ := by simp [xSeq', stepψ]
      have hprev_eq : prefixPsiSeq B H K₀ xSeq' k = prefixPsiSeq B H K₀ st.xSeq k :=
        prefixPsiSeq_congr B H K₀ xSeq' st.xSeq k fun j hj1 hjk ↦ by
          have hne : j ≠ k + 1 := by omega
          simp [xSeq', hne]
      ext n u
      simp only [prefixPsiSeq, hstep_eq, hprev_eq, LinearMap.sum_apply, LinearMap.comp_apply]
    have hcomp' : (powerSeriesLeibnizEndo (R := R) (prefixPhiSeq (R := R) xSeq' (k + 1))).comp
        (powerSeriesLeibnizMap K) =
        (powerSeriesLeibnizMap Knext_seq).comp
          (powerSeriesLinearMap (prefixPsiSeq B H K₀ xSeq' (k + 1))) := by
      rw [hprefix_phi, hprefix_psi, ← powerSeriesLeibnizEndo_comp, ← powerSeriesLinearMap_comp,
        LinearMap.comp_assoc, st.hcomp, ← LinearMap.comp_assoc, hstep_intertwine,
        LinearMap.comp_assoc]
    refine ⟨⟨Knext_seq, xSeq', hKnext_def, hKnext_le, fun j hj1 hjk ↦ ?_, hcomp'⟩, fun j hjne ↦ ?_⟩
    · by_cases hjk_eq : j = k + 1
      · subst hjk_eq
        simp only [xSeq', ↓reduceIte]
        exact hx_mem
      · simp only [xSeq', hjk_eq, ↓reduceIte]
        exact st.hnij j hj1 (by omega)
    · simp [xSeq', hjne]
  let stage : ∀ k : ℕ, RigidityStage B H K₀ K k :=
    Nat.rec stage0 (fun k st ↦ (stageStep k st).1)
  let xDiag : ℕ → L := fun k ↦ (stage k).xSeq k
  have hxDiag_stable : ∀ (k j : ℕ), 1 ≤ j → j ≤ k → (stage k).xSeq j = xDiag j := by
    intro k
    induction k with
    | zero => intro j hj1 hj0; omega
    | succ m ih =>
      intro j hj1 hjm
      rcases Nat.of_le_succ hjm with hjm' | rfl
      · have hprev : (stage (m + 1)).xSeq j = (stage m).xSeq j :=
          (stageStep m (stage m)).2 j (by omega)
        rw [hprev, ih j hj1 hjm']
      · rfl
  have hxDiag_nij : ∀ k : ℕ, 1 ≤ k → IsNijenhuisElem B H K₀ (xDiag k) :=
    fun k hk1 ↦ (stage k).hnij k hk1 (le_refl k)
  have hprefix_diag_phi : ∀ k : ℕ,
      prefixPhiSeq (R := R) xDiag k = prefixPhiSeq (R := R) (stage k).xSeq k :=
    fun k ↦ prefixPhiSeq_congr xDiag (stage k).xSeq k
      fun j hj1 hjk ↦ (hxDiag_stable k j hj1 hjk).symm
  have hprefix_diag_psi : ∀ k : ℕ,
      prefixPsiSeq B H K₀ xDiag k = prefixPsiSeq B H K₀ (stage k).xSeq k :=
    fun k ↦ prefixPsiSeq_congr B H K₀ xDiag (stage k).xSeq k
      fun j hj1 hjk ↦ (hxDiag_stable k j hj1 hjk).symm
  let φ_hi : ℕ → (L →ₗ[R] L) := fun n ↦ infPhiSeq (R := R) xDiag n
  let ψ_hi : ℕ → (V →ₗ[R] V) := fun n ↦ infPsiSeq B H K₀ xDiag n
  have hφ_seq_eq : formalPhiSeq (xDiag 1) φ_hi = infPhiSeq (R := R) xDiag := by
    ext n y
    rcases n with _ | _ | n
    · simp [formalPhiSeq_zero, infPhiSeq_zero]
    · simp [formalPhiSeq_one, infPhiSeq_one]
    · rfl
  have hψ_seq_eq : formalPsiSeq B H K₀ (xDiag 1) ψ_hi = infPsiSeq B H K₀ xDiag := by
    ext n u
    rcases n with _ | _ | n
    · simp [formalPsiSeq_zero, infPsiSeq_zero]
    · simp [formalPsiSeq_one, infPsiSeq_one]
    · rfl
  have hφ_lie : ∀ y z : PowerSeriesLeibniz L,
      powerSeriesLeibnizEndo (R := R) (formalPhiSeq (xDiag 1) φ_hi) ⁅y, z⁆ =
        ⁅powerSeriesLeibnizEndo (R := R) (formalPhiSeq (xDiag 1) φ_hi) y,
          powerSeriesLeibnizEndo (R := R) (formalPhiSeq (xDiag 1) φ_hi) z⁆ := by
    rw [hφ_seq_eq]
    intro y z; ext n
    rw [infPhi_coeff_eq_prefix (N := n) xDiag ⁅y, z⁆ (le_refl n),
      (prefix_intertwine_all hxDiag_nij n).1 y z]
    simp only [PowerSeriesLeibniz.coeff_lie]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    rw [infPhi_coeff_eq_prefix (N := n) xDiag y (by omega),
      infPhi_coeff_eq_prefix (N := n) xDiag z (by omega)]
  refine ⟨xDiag 1, φ_hi, ψ_hi, hφ_lie, ?_⟩
  have hΦ_coe : ∀ y : PowerSeriesLeibniz L,
      (⟨powerSeriesLeibnizEndo (R := R) (formalPhiSeq (xDiag 1) φ_hi), hφ_lie⟩ :
        LeibnizHom (PowerSeries R) (PowerSeriesLeibniz L) (PowerSeriesLeibniz L)) y =
      powerSeriesLeibnizEndo (R := R) (infPhiSeq (R := R) xDiag) y := by
    intro y
    rw [← hφ_seq_eq]
    rfl
  rw [isTwistedRotaBaxterHom_iff]
  simp only [hΦ_coe, hψ_seq_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u n
    simp only [LinearMap.comp_apply, hφ_seq_eq]
    rw [infPhi_coeff_eq_prefix (N := n) xDiag (powerSeriesLeibnizMap K u) (le_refl n),
      hprefix_diag_phi n]
    have hst := congrArg (PowerSeriesLeibniz.coeff n)
      (LinearMap.congr_fun (stage n).hcomp u)
    simp only [LinearMap.comp_apply] at hst
    rw [hst, ← hprefix_diag_psi n]
    simp only [powerSeriesLeibnizMap_coeff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    rw [← infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag u (by omega)]
    cases hp1 : p.1 with
    | zero => simp [(stage n).hdef.1, undeformedSeq_zero]
    | succ m =>
      rw [(stage n).hvanish (m + 1) (by omega) (by omega), undeformedSeq_succ]
  · intro y u; ext n
    rw [infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag ((powerSeriesBimodule B).lact y u) (le_refl n),
      (prefix_intertwine_all hxDiag_nij n).2.1 y u]
    simp only [powerSeriesBimodule_lact_coeff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    rw [infPhi_coeff_eq_prefix (N := n) xDiag y (by omega),
      infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag u (by omega)]
  · intro y u; ext n
    rw [infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag ((powerSeriesBimodule B).ract u y) (le_refl n),
      (prefix_intertwine_all hxDiag_nij n).2.2.1 y u]
    simp only [powerSeriesBimodule_ract_coeff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    rw [infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag u (by omega),
      infPhi_coeff_eq_prefix (N := n) xDiag y (by omega)]
  · intro y z; ext n
    rw [infPsi_coeff_eq_prefix (N := n) B H K₀ xDiag (powerSeriesCocycle H y z) (le_refl n),
      (prefix_intertwine_all hxDiag_nij n).2.2.2 y z]
    simp only [powerSeriesCocycle_coeff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    rw [infPhi_coeff_eq_prefix (N := n) xDiag y (by omega),
      infPhi_coeff_eq_prefix (N := n) xDiag z (by omega)]

end Rigidity

/-! ### Finite-dimensional `ℂ`-witness for rigidity (Theorem 4.13) -/

section ComplexRigidityWitness

/-- Two-dimensional non-Lie complex left Leibniz algebra with basis `(e₁, e₂)` and bracket
`⁅⟨a₁, a₂⟩, ⟨b₁, b₂⟩⁆ = ⟨a₂ * b₂, 0⟩`. -/
@[ext] structure RigidWitnessLeibniz : Type where
  /-- First coordinate. -/
  a : ℂ
  /-- Second coordinate. -/
  b : ℂ

instance instZeroRigidWitnessLeibniz : Zero RigidWitnessLeibniz where zero := ⟨0, 0⟩
instance instAddRigidWitnessLeibniz : Add RigidWitnessLeibniz where
  add p q := ⟨p.a + q.a, p.b + q.b⟩
instance instNegRigidWitnessLeibniz : Neg RigidWitnessLeibniz where
  neg p := ⟨-p.a, -p.b⟩
instance instSMulRigidWitnessLeibniz : SMul ℂ RigidWitnessLeibniz where
  smul r p := ⟨r * p.a, r * p.b⟩

@[simp] theorem rigidWitnessLeibniz_zero_a : (0 : RigidWitnessLeibniz).a = 0 := rfl
@[simp] theorem rigidWitnessLeibniz_zero_b : (0 : RigidWitnessLeibniz).b = 0 := rfl
@[simp] theorem rigidWitnessLeibniz_add_a (p q : RigidWitnessLeibniz) :
    (p + q).a = p.a + q.a := rfl
@[simp] theorem rigidWitnessLeibniz_add_b (p q : RigidWitnessLeibniz) :
    (p + q).b = p.b + q.b := rfl
@[simp] theorem rigidWitnessLeibniz_neg_a (p : RigidWitnessLeibniz) : (-p).a = -p.a := rfl
@[simp] theorem rigidWitnessLeibniz_neg_b (p : RigidWitnessLeibniz) : (-p).b = -p.b := rfl
@[simp] theorem rigidWitnessLeibniz_smul_a (r : ℂ) (p : RigidWitnessLeibniz) :
    (r • p).a = r * p.a := rfl
@[simp] theorem rigidWitnessLeibniz_smul_b (r : ℂ) (p : RigidWitnessLeibniz) :
    (r • p).b = r * p.b := rfl

/-- Additive commutative group structure on `RigidWitnessLeibniz`. -/
instance instAddCommGroupRigidWitnessLeibniz : AddCommGroup RigidWitnessLeibniz where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]

@[simp] theorem rigidWitnessLeibniz_sub_a (p q : RigidWitnessLeibniz) :
    (p - q).a = p.a - q.a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

@[simp] theorem rigidWitnessLeibniz_sub_b (p q : RigidWitnessLeibniz) :
    (p - q).b = p.b - q.b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

/-- Complex vector space structure on `RigidWitnessLeibniz`. -/
instance instModuleComplexRigidWitnessLeibniz : Module ℂ RigidWitnessLeibniz where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Left Leibniz bracket `⁅p, q⁆ = ⟨p.b * q.b, 0⟩` on `RigidWitnessLeibniz`. -/
instance instBracketRigidWitnessLeibniz : Bracket RigidWitnessLeibniz RigidWitnessLeibniz where
  bracket p q := ⟨p.b * q.b, 0⟩

@[simp] theorem rigidWitnessLeibniz_bracket_a (p q : RigidWitnessLeibniz) :
    ⁅p, q⁆.a = p.b * q.b := rfl
@[simp] theorem rigidWitnessLeibniz_bracket_b (p q : RigidWitnessLeibniz) :
    ⁅p, q⁆.b = 0 := rfl

/-- Left Leibniz ring instance on `RigidWitnessLeibniz`. -/
instance instLeftLeibnizRingRigidWitnessLeibniz : LeftLeibnizRing RigidWitnessLeibniz where
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  leibniz_lie _ _ _ := by ext <;> simp

/-- Complex left Leibniz algebra instance on `RigidWitnessLeibniz`. -/
instance instLeftLeibnizAlgebraRigidWitnessLeibniz :
    LeftLeibnizAlgebra ℂ RigidWitnessLeibniz where
  smul_lie _ _ _ := by ext <;> simp; ring
  lie_smul _ _ _ := by ext <;> simp; ring

/-- `RigidWitnessLeibniz` is genuinely non-Lie:
`⁅⟨0, 1⟩, ⟨0, 1⟩⁆ ≠ -⁅⟨0, 1⟩, ⟨0, 1⟩⁆`. -/
theorem rigidWitnessLeibniz_not_skew :
    ⁅(⟨0, 1⟩ : RigidWitnessLeibniz), (⟨0, 1⟩ : RigidWitnessLeibniz)⁆ ≠
      -⁅(⟨0, 1⟩ : RigidWitnessLeibniz), (⟨0, 1⟩ : RigidWitnessLeibniz)⁆ := by
  intro h
  have h1 := congrArg RigidWitnessLeibniz.a h
  simp at h1
  norm_num at h1

/-- One-dimensional complex representation carrier for the rigidity witness. -/
@[ext] structure RigidWitnessRep : Type where
  /-- Coordinate. -/
  u : ℂ

instance instZeroRigidWitnessRep : Zero RigidWitnessRep where zero := ⟨0⟩
instance instAddRigidWitnessRep : Add RigidWitnessRep where add x y := ⟨x.u + y.u⟩
instance instNegRigidWitnessRep : Neg RigidWitnessRep where neg x := ⟨-x.u⟩
instance instSMulRigidWitnessRep : SMul ℂ RigidWitnessRep where smul r x := ⟨r * x.u⟩

@[simp] theorem rigidWitnessRep_zero_u : (0 : RigidWitnessRep).u = 0 := rfl
@[simp] theorem rigidWitnessRep_add_u (x y : RigidWitnessRep) : (x + y).u = x.u + y.u := rfl
@[simp] theorem rigidWitnessRep_neg_u (x : RigidWitnessRep) : (-x).u = -x.u := rfl
@[simp] theorem rigidWitnessRep_smul_u (r : ℂ) (x : RigidWitnessRep) : (r • x).u = r * x.u := rfl

/-- Additive commutative group structure on `RigidWitnessRep`. -/
instance instAddCommGroupRigidWitnessRep : AddCommGroup RigidWitnessRep where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]

@[simp] theorem rigidWitnessRep_sub_u (x y : RigidWitnessRep) : (x - y).u = x.u - y.u := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

@[simp] theorem rigidWitnessRep_mk_zero : (⟨0⟩ : RigidWitnessRep) = 0 := rfl

/-- Complex vector space structure on `RigidWitnessRep`. -/
instance instModuleComplexRigidWitnessRep : Module ℂ RigidWitnessRep where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

/-- One-dimensional complex Leibniz bimodule on `RigidWitnessRep` with
`lact ⟨a₁, a₂⟩ ⟨v⟩ = ⟨a₂ * v⟩` and `ract = 0`. -/
def rigidWitnessBimodule : LeibnizBimodule ℂ RigidWitnessLeibniz RigidWitnessRep where
  lact := LinearMap.mk₂ ℂ (fun p x ↦ ⟨p.b * x.u⟩)
    (fun _ _ _ ↦ by ext; simp [add_mul])
    (fun _ _ _ ↦ by ext; simp [mul_assoc])
    (fun _ _ _ ↦ by ext; simp [mul_add])
    (fun _ _ _ ↦ by ext; simp; ring)
  ract := 0
  lact_lact _ _ _ := by ext; simp [mul_left_comm]
  lact_ract _ _ _ := by ext; simp
  ract_lie _ _ _ := by ext; simp

@[simp] theorem rigidWitnessBimodule_lact (p : RigidWitnessLeibniz) (x : RigidWitnessRep) :
    rigidWitnessBimodule.lact p x = ⟨p.b * x.u⟩ := rfl

@[simp] theorem rigidWitnessBimodule_lact_u (p : RigidWitnessLeibniz) (x : RigidWitnessRep) :
    (rigidWitnessBimodule.lact p x).u = p.b * x.u := rfl

@[simp] theorem rigidWitnessBimodule_ract (x : RigidWitnessRep) :
    rigidWitnessBimodule.ract x = 0 := rfl

/-- Trivial Loday–Pirashvili `2`-cocycle `H = 0` on `RigidWitnessLeibniz`. -/
def rigidWitnessCocycle :
    RigidWitnessLeibniz →ₗ[ℂ] RigidWitnessLeibniz →ₗ[ℂ] RigidWitnessRep := 0

@[simp] theorem rigidWitnessCocycle_def : rigidWitnessCocycle = 0 := rfl

/-- `rigidWitnessCocycle` is a Loday–Pirashvili `2`-cocycle (`d2 H = 0`). -/
theorem d2_rigidWitnessCocycle :
    rigidWitnessBimodule.d2 rigidWitnessCocycle = 0 := by simp

/-- Nonzero `ℂ`-linear operator `K₀ ⟨v⟩ = ⟨v, 0⟩`. -/
def rigidWitnessOp : RigidWitnessRep →ₗ[ℂ] RigidWitnessLeibniz where
  toFun x := ⟨x.u, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem rigidWitnessOp_apply_a (x : RigidWitnessRep) : (rigidWitnessOp x).a = x.u := rfl
@[simp] theorem rigidWitnessOp_apply_b (x : RigidWitnessRep) : (rigidWitnessOp x).b = 0 := rfl

/-- `rigidWitnessOp` is nonzero: `rigidWitnessOp ⟨1⟩ = ⟨1, 0⟩`. -/
theorem rigidWitnessOp_ne_zero : rigidWitnessOp ≠ 0 := by
  intro h
  have h1 : (rigidWitnessOp ⟨1⟩).a = (0 : ℂ) := by rw [h]; rfl
  simp at h1

/-- `rigidWitnessOp` is a `rigidWitnessCocycle`-twisted relative Rota–Baxter operator. -/
theorem isTwistedRotaBaxterOp_rigidWitnessOp :
    IsTwistedRotaBaxterOp rigidWitnessBimodule rigidWitnessCocycle rigidWitnessOp := by
  intro _ _
  ext <;> simp

/-- Every `1`-cocycle for `rigidWitnessOp` is the coboundary of a Nijenhuis element. -/
theorem rigidWitness_cocycle_subset_nijenhuis
    (f : RigidWitnessRep →ₗ[ℂ] RigidWitnessLeibniz)
    (hf : operatorD1 rigidWitnessBimodule rigidWitnessCocycle rigidWitnessOp f = 0) :
    ∃ x ∈ nijenhuisSet rigidWitnessBimodule rigidWitnessCocycle rigidWitnessOp,
      f = operatorD0 rigidWitnessBimodule rigidWitnessCocycle rigidWitnessOp x := by
  rw [operatorD1_eq_zero_iff] at hf
  have h11a := congrArg RigidWitnessLeibniz.a (hf ⟨1⟩ ⟨1⟩)
  simp at h11a
  let x : RigidWitnessLeibniz := ⟨0, (f ⟨1⟩).a⟩
  refine ⟨x, ?_, ?_⟩
  · rw [mem_nijenhuisSet_iff, isNijenhuisElem_iff]
    simp only [inducedRact_apply]
    refine ⟨fun _ ↦ by ext <;> simp [x],
      fun _ _ ↦ by ext <;> simp [x],
      ⟨fun _ _ ↦ by ext; simp [x], fun _ _ ↦ by ext; simp [x]⟩,
      ⟨fun _ _ ↦ by ext; simp [x], fun _ _ ↦ by ext; simp [x]⟩,
      ⟨fun _ _ ↦ by ext; simp [x], fun _ _ ↦ by ext; simp [x]⟩⟩
  · refine LinearMap.ext fun y ↦ ?_
    have hy : y = y.u • (⟨1⟩ : RigidWitnessRep) := by ext; simp
    have hfy : f y = y.u • f ⟨1⟩ := by
      conv_lhs => rw [hy]
      rw [map_smul]
    rw [hfy]
    ext <;> simp [x, h11a.symm, mul_comm]

/-- Non-vacuity witness: `rigidWitnessOp` is a rigid nonzero `H`-twisted relative
Rota–Baxter operator on the non-Lie complex left Leibniz algebra `RigidWitnessLeibniz`. -/
theorem rigidWitness_isRigid_complex :
    IsRigidTwistedRotaBaxterOp rigidWitnessBimodule rigidWitnessCocycle rigidWitnessOp :=
  isRigidTwistedRotaBaxterOp_of_cocycle_subset_nijenhuis rigidWitness_cocycle_subset_nijenhuis

end ComplexRigidityWitness

end Papers.arxiv_2102_09752
