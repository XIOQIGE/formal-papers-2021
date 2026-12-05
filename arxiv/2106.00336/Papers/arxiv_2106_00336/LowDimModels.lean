module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.FamilyDegeneration
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Tortkara

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Nilpotent Left-Symmetric Algebras and Bilinear Form Notation

Formalization of Sections 1.2–1.3 of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`) together with the finite-dimensional nilpotency-variety bridge:

1. **Section 1.2**: Structure-constant builder `mkAlgStruct`, elementary bilinear forms
   `deltaForm` (`Δ_{ij}`), and `bilinFormEquivMatrix` showing `{Δ_{ij}}` is a basis.
2. **Nilpotency bridge**: Exact equivalence between `nilpotentIdentities K (2 ^ n)`,
   `NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥`, `NonAssocAlg.IsNilpotentAlg K c.Alg`, and
   `NonAssocAlgebra.IsNilpotent K c.Alg`, plus basis criteria for `nilpotentLeftSymmVariety` and
   `nilpotentNovikovVariety`.
3. **Section 1.3 models**: `L2s_01` and `L3s_01`–`L3s_06` in `nilpotentNovikovVariety`.
4. **Unconditional classification**: Complete algebraic classification up to isomorphism of all
   1-, 2-, and 3-dimensional complex nilpotent left-symmetric algebras.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

/-! ### 1. Structure-Constant Builder and Elementary Bilinear Forms (Section 1.2) -/

section BilinearNotation

/-- Constructs an `n`-dimensional structure constant tensor over `R` by summing coefficients at
`(i, j, k)` from a list of `(i, j, k, a)` entries. -/
def mkAlgStruct (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) : AlgStruct R n :=
  fun p ↦ (entries.map fun e ↦
    if e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2 then e.2.2.2 else 0).sum

/-- Definitional unfolding of `mkAlgStruct`. -/
theorem mkAlgStruct_def (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) :
    mkAlgStruct R n entries = fun p ↦ (entries.map fun e ↦
      if e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2 then e.2.2.2 else 0).sum := by rfl

/-- Coordinate evaluation of `mkAlgStruct`. -/
@[simp] theorem mkAlgStruct_apply (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) (i j k : Fin n) :
    mkAlgStruct R n entries (i, j, k) = (entries.map fun e ↦
      if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then e.2.2.2 else 0).sum := by rfl

/-- The elementary bilinear form `Δ_{ij}(x, y) = x i * y j` on `Fin n → ℂ` (Section 1.2). -/
def deltaForm {n : ℕ} (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y ↦ x i * y j)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm])

/-- Definitional unfolding of `deltaForm`. -/
theorem deltaForm_def {n : ℕ} (i j : Fin n) :
    deltaForm i j = LinearMap.mk₂ ℂ (fun x y ↦ x i * y j)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm]) := by
  rfl

/-- Evaluation of `deltaForm i j` on vectors `x, y : Fin n → ℂ`. -/
@[simp] theorem deltaForm_apply {n : ℕ} (i j : Fin n) (x y : Fin n → ℂ) :
    deltaForm i j x y = x i * y j := by rfl

/-- Basis pairing formula `Δ_{ij}(e_l, e_m) = δ_{il} δ_{jm}`. -/
theorem deltaForm_single_single {n : ℕ} (i j l m : Fin n) :
    deltaForm i j (Pi.single l 1) (Pi.single m 1) = (if i = l ∧ j = m then 1 else 0) := by
  rw [deltaForm_apply, Pi.single_apply, Pi.single_apply]
  by_cases hi : i = l <;> by_cases hj : j = m <;> simp [hi, hj]

/-- Canonical `ℂ`-linear equivalence between bilinear forms on `Fin n → ℂ` and `n × n` complex
matrices (`B ↔ (B(e_i, e_j))_{i, j}`). -/
def bilinFormEquivMatrix {n : ℕ} :
    ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun B := Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)
  invFun M := LinearMap.mk₂ ℂ (fun x y ↦ ∑ i, ∑ j, x i * y j * M i j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc,
      Finset.mul_sum])
  left_inv B := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    have hpi (z : Fin n → ℂ) : z = ∑ i, z i • Pi.single (M := fun _ ↦ ℂ) i 1 := by
      ext m; simp [Pi.single_apply]
    conv_rhs => rw [hpi x, hpi y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.mk₂_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  right_inv M := by ext i j; simp [LinearMap.mk₂_apply, Pi.single_apply, ite_mul]
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

/-- Coordinate formula for `bilinFormEquivMatrix`. -/
@[simp] theorem bilinFormEquivMatrix_apply {n : ℕ}
    (B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (i j : Fin n) :
    bilinFormEquivMatrix B i j = B (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Evaluation of `bilinFormEquivMatrix.symm M` on vectors `x, y`. -/
@[simp] theorem bilinFormEquivMatrix_symm_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    bilinFormEquivMatrix.symm M x y = ∑ i, ∑ j, x i * y j * M i j := by rfl

/-- Every bilinear form `B` on `Fin n → ℂ` expands as `∑ i, ∑ j, c_{ij} Δ_{ij}`. -/
theorem bilinForm_eq_sum_deltaForm {n : ℕ} (B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    B = ∑ i : Fin n, ∑ j : Fin n, bilinFormEquivMatrix B i j • deltaForm i j := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hinv := congrArg (fun F : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ ↦ F x y)
    (bilinFormEquivMatrix.symm_apply_apply B)
  rw [bilinFormEquivMatrix_symm_apply] at hinv
  have hsum : (∑ i : Fin n, ∑ j : Fin n, bilinFormEquivMatrix B i j • deltaForm i j) x y =
      ∑ i : Fin n, ∑ j : Fin n, x i * y j * bilinFormEquivMatrix B i j := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, deltaForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hinv.symm.trans hsum.symm

/-- Linear independence of the family `{(i, j) ↦ Δ_{ij}}` over `ℂ`. -/
theorem deltaForm_linearIndependent {n : ℕ} :
    LinearIndependent ℂ (fun p : Fin n × Fin n ↦ deltaForm p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]; intro c hc ⟨i, j⟩
  have h := congrArg (fun B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ ↦
    B (Pi.single i 1) (Pi.single j 1)) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, deltaForm_single_single,
    LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single (i, j)] at h
  · simpa using h
  · rintro ⟨a, b⟩ _ hne; simp [show ¬(a = i ∧ b = j) from fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb)]
  · intro hnot; exact absurd (Finset.mem_univ (i, j)) hnot

end BilinearNotation

/-! ### 2. Nilpotency Bridge on `AlgStruct K n` -/

section NilpotencyBridge

/-- Any `FreeMagma` evaluation of leaf-weight at least `2 ^ m` lies in
`lowerCentralSubmodule R A m`. -/
theorem freeMagma_lift_mem_lowerCentralSubmodule {R A α : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (v : α → A) : ∀ {m : ℕ} {w : FreeMagma α}, 2 ^ m ≤ magmaWeight w →
      FreeMagma.lift v w ∈ NonAssocAlg.lowerCentralSubmodule R A m
  | 0, _, _ => by rw [NonAssocAlg.lowerCentralSubmodule_zero]; exact Submodule.mem_top
  | m + 1, .of _, hw => by
      simp only [magmaWeight_of] at hw
      have := Nat.one_le_two_pow (n := m); rw [pow_succ'] at hw; omega
  | m + 1, .mul w₁ w₂, hw => by
      have hw' : 2 ^ (m + 1) ≤ magmaWeight w₁ + magmaWeight w₂ := hw
      change FreeMagma.lift v (w₁ * w₂) ∈ NonAssocAlg.lowerCentralSubmodule R A (m + 1)
      rw [map_mul, NonAssocAlg.lowerCentralSubmodule_succ]
      rcases (show 2 ^ m ≤ magmaWeight w₁ ∨ 2 ^ m ≤ magmaWeight w₂ by
          rw [pow_succ'] at hw'; omega) with h₁ | h₂
      · exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule
          (freeMagma_lift_mem_lowerCentralSubmodule v h₁) Submodule.mem_top)
      · exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule
          Submodule.mem_top (freeMagma_lift_mem_lowerCentralSubmodule v h₂))

/-- If `lowerCentralSubmodule K c.Alg n = ⊥`, then `c` satisfies `nilpotentIdentities K (2 ^ n)`. -/
theorem mem_varietyOfIdentities_nilpotentIdentities_of_lowerCentralSubmodule_eq_bot
    {K : Type*} [Field K] {n : ℕ} {c : AlgStruct K n}
    (h : NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥) :
    c ∈ varietyOfIdentities n (nilpotentIdentities K (2 ^ n)) := by
  rw [mem_varietyOfIdentities_iff, satisfiesIdentities_nilpotentIdentities_iff]
  intro w hw v
  have hmem : FreeMagma.lift v w ∈ NonAssocAlg.lowerCentralSubmodule K c.Alg n :=
    freeMagma_lift_mem_lowerCentralSubmodule (R := K) (A := c.Alg) v (by omega)
  rwa [h, Submodule.mem_bot] at hmem

private lemma magmaWeight_map_eq {α β : Type*} (f : α → β) (u : FreeMagma α) :
    magmaWeight (FreeMagma.map f u) = magmaWeight u := by
  induction u using FreeMagma.recOnMul with
  | ih1 _ => rfl | ih2 _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma freeMagma_lift_map {α β A : Type*} [NonUnitalNonAssocRing A]
    (f : α → β) (g : β → A) (u : FreeMagma α) :
    FreeMagma.lift g (FreeMagma.map f u) = FreeMagma.lift (g ∘ f) u := by
  induction u using FreeMagma.recOnMul with
  | ih1 _ => simp [FreeMagma.map] | ih2 _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma lowerPower_le_span_freeMagma {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    ∀ k : ℕ, 1 ≤ k →
      NonAssocAlgebra.lowerPower R A k ≤ Submodule.span R
        {x : A | ∃ (w : FreeMagma (Fin k)) (v : Fin k → A),
          magmaWeight w = k ∧ x = FreeMagma.lift v w} := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [NonAssocAlgebra.lowerPower_one, top_le_iff, eq_top_iff]
      intro a _; exact Submodule.subset_span ⟨FreeMagma.of 0, fun _ ↦ a, rfl, rfl⟩
    · rw [NonAssocAlgebra.lowerPower_eq_iSup R A (by omega)]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
      have hx' := ih i (by omega) hi.1 hx; have hy' := ih (k + 2 - i) (by omega) (by omega) hy
      clear hx hy
      induction hx' using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r _ _ ih₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih₁
      | mem _ hx₁ =>
        rcases hx₁ with ⟨w₁, v₁, hw₁, rfl⟩
        induction hy' using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul r _ _ ih₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih₁
        | mem _ hy₁ =>
          rcases hy₁ with ⟨w₂, v₂, hw₂, rfl⟩
          have hsum : i + (k + 2 - i) = k + 2 := by omega
          let w' := FreeMagma.map (Fin.cast hsum)
            (FreeMagma.map (Fin.castAdd (k + 2 - i)) w₁ * FreeMagma.map (Fin.natAdd i) w₂)
          refine Submodule.subset_span ⟨w', Fin.addCases v₁ v₂ ∘ Fin.cast hsum.symm, ?_, ?_⟩
          · dsimp only [w']; rw [magmaWeight_map_eq, magmaWeight_mul, magmaWeight_map_eq,
              magmaWeight_map_eq, hw₁, hw₂, hsum]
          · dsimp only [w']
            rw [freeMagma_lift_map, map_mul, freeMagma_lift_map, freeMagma_lift_map]
            have hc₁ : (Fin.addCases v₁ v₂ ∘ Fin.cast hsum.symm) ∘ Fin.cast hsum ∘
                Fin.castAdd (k + 2 - i) = v₁ := by ext a; simp [Function.comp_apply]
            have hc₂ : (Fin.addCases v₁ v₂ ∘ Fin.cast hsum.symm) ∘ Fin.cast hsum ∘
                Fin.natAdd i = v₂ := by ext a; simp [Function.comp_apply]
            change _ =
              FreeMagma.lift ((Fin.addCases v₁ v₂ ∘ Fin.cast hsum.symm) ∘ Fin.cast hsum ∘
                Fin.castAdd (k + 2 - i)) w₁ *
              FreeMagma.lift ((Fin.addCases v₁ v₂ ∘ Fin.cast hsum.symm) ∘ Fin.cast hsum ∘
                Fin.natAdd i) w₂
            rw [hc₁, hc₂]

/-- Satisfaction of `nilpotentIdentities R m` implies `lowerPower R A (m + 1) = ⊥`. -/
theorem lowerPower_eq_bot_of_satisfiesIdentities_nilpotentIdentities
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {m : ℕ}
    (h : SatisfiesIdentities (nilpotentIdentities R m) A) :
    NonAssocAlgebra.lowerPower R A (m + 1) = ⊥ := by
  rw [satisfiesIdentities_nilpotentIdentities_iff] at h; rw [eq_bot_iff]
  refine (lowerPower_le_span_freeMagma (m + 1) (by omega)).trans (Submodule.span_le.mpr ?_)
  rintro x ⟨w, v, hw, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_bot]; exact h w hw v

/-- For every `k : ℕ`, `lowerCentralSubmodule R A k ≤ lowerPower R A (k + 1)`. -/
theorem lowerCentralSubmodule_le_lowerPower (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    ∀ k : ℕ, NonAssocAlg.lowerCentralSubmodule R A k ≤ NonAssocAlgebra.lowerPower R A (k + 1)
  | 0 => by rw [NonAssocAlg.lowerCentralSubmodule_zero, NonAssocAlgebra.lowerPower_one]
  | k + 1 => by
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      refine sup_le ?_ ?_ <;> rw [NonAssocAlg.mulSubmodule_le_iff]
      · intro x hx y _; exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega)
          (lowerCentralSubmodule_le_lowerPower R A k hx) (by simp)
      · intro x _ y hy; rw [show k + 1 + 1 = 1 + (k + 1) by omega]
        exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega)
          (by simp) (lowerCentralSubmodule_le_lowerPower R A k hy)

/-- For all `k m : ℕ` with `2 ^ k ≤ m`, `lowerPower R A m ≤ lowerCentralSubmodule R A k`. -/
theorem lowerPower_le_lowerCentralSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    ∀ k m : ℕ, 2 ^ k ≤ m →
      NonAssocAlgebra.lowerPower R A m ≤ NonAssocAlg.lowerCentralSubmodule R A k
  | 0, _, _ => by rw [NonAssocAlg.lowerCentralSubmodule_zero]; exact le_top
  | k + 1, m, hm => by
      have hm2 : 2 ≤ m := (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k + 1)).trans hm
      rw [NonAssocAlgebra.lowerPower_eq_iSup R A hm2]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      rcases (show 2 ^ k ≤ i ∨ 2 ^ k ≤ m - i by rw [pow_succ'] at hm; omega) with h₁ | h₂
      · exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule
          (lowerPower_le_lowerCentralSubmodule R A k i h₁ hx) Submodule.mem_top)
      · exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule
          Submodule.mem_top (lowerPower_le_lowerCentralSubmodule R A k (m - i) h₂ hy))

/-- Equivalence of `NonAssocAlg.IsNilpotentAlg R A` and `NonAssocAlgebra.IsNilpotent R A`. -/
theorem isNilpotentAlg_iff_isNilpotent (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] :
    NonAssocAlg.IsNilpotentAlg R A ↔ NonAssocAlgebra.IsNilpotent R A := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨2 ^ m, Nat.one_le_two_pow,
      le_bot_iff.mp ((lowerPower_le_lowerCentralSubmodule R A m (2 ^ m) le_rfl).trans hm.le)⟩
  · rintro ⟨k, hk, hbot⟩
    exact ⟨k - 1, le_bot_iff.mp ((lowerCentralSubmodule_le_lowerPower R A (k - 1)).trans (by
      rw [Nat.sub_add_cancel hk]; exact hbot.le))⟩

/-- Rank of `c.Alg` over a field `K` is `n`. -/
theorem finrank_algStruct_alg {K : Type*} [Field K] {n : ℕ} (c : AlgStruct K n) :
    Module.finrank K c.Alg = n := by
  rw [Module.finrank_eq_card_basis c.basis, Fintype.card_fin]

/-- Exact equivalence between `c ∈ varietyOfIdentities n (nilpotentIdentities K (2 ^ n))` and
`NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥`. -/
theorem mem_varietyOfIdentities_nilpotentIdentities_iff {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} :
    c ∈ varietyOfIdentities n (nilpotentIdentities K (2 ^ n)) ↔
      NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥ := by
  refine ⟨fun hc ↦ ?_, mem_varietyOfIdentities_nilpotentIdentities_of_lowerCentralSubmodule_eq_bot⟩
  rw [mem_varietyOfIdentities_iff] at hc
  let _ : Module.Finite K c.Alg := Module.Finite.of_basis c.basis
  have hnil : NonAssocAlg.IsNilpotentAlg K c.Alg := (isNilpotentAlg_iff_isNilpotent K c.Alg).mpr
    ⟨2 ^ n + 1, Nat.succ_pos _, lowerPower_eq_bot_of_satisfiesIdentities_nilpotentIdentities hc⟩
  rwa [NonAssocAlg.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot,
    finrank_algStruct_alg] at hnil

/-- Membership in `nilpotentIdentities K (2 ^ n)` implies `NonAssocAlg.IsNilpotentAlg K c.Alg`. -/
theorem isNilpotentAlg_of_mem_nilpotentIdentities {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} (hc : c ∈ varietyOfIdentities n (nilpotentIdentities K (2 ^ n))) :
    NonAssocAlg.IsNilpotentAlg K c.Alg :=
  ⟨n, mem_varietyOfIdentities_nilpotentIdentities_iff.mp hc⟩

/-- Membership in `nilpotentIdentities K (2 ^ n)` implies `NonAssocAlgebra.IsNilpotent K c.Alg`. -/
theorem isNilpotent_of_mem_nilpotentIdentities {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} (hc : c ∈ varietyOfIdentities n (nilpotentIdentities K (2 ^ n))) :
    NonAssocAlgebra.IsNilpotent K c.Alg :=
  (isNilpotentAlg_iff_isNilpotent K c.Alg).mp (isNilpotentAlg_of_mem_nilpotentIdentities hc)

/-- Characterization of `c ∈ nilpotentLeftSymmVariety K n` via `LinearMap.IsLeftSymmetric` and
`NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥`. -/
theorem mem_nilpotentLeftSymmVariety_iff_lowerCentral {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} :
    c ∈ nilpotentLeftSymmVariety K n ↔
      LinearMap.IsLeftSymmetric c.toBilinMap ∧
        NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥ := by
  rw [mem_nilpotentLeftSymmVariety_iff, satisfiesIdentities_nilpotentLeftSymmIdentities_iff,
    satisfiesIdentity_leftSymmIdentity_alg_iff]
  exact and_congr_right fun _ ↦ mem_varietyOfIdentities_nilpotentIdentities_iff (c := c)

/-- Characterization of `c ∈ nilpotentNovikovVariety K n` via `LinearMap.IsLeftSymmetric`,
right-commutativity, and `NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥`. -/
theorem mem_nilpotentNovikovVariety_iff_lowerCentral {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} :
    c ∈ nilpotentNovikovVariety K n ↔
      LinearMap.IsLeftSymmetric c.toBilinMap ∧
        (∀ x y z : c.Alg, (x * y) * z = (x * z) * y) ∧
        NonAssocAlg.lowerCentralSubmodule K c.Alg n = ⊥ := by
  rw [mem_nilpotentNovikovVariety_iff, satisfiesIdentities_nilpotentNovikovIdentities_iff,
    satisfiesIdentity_rightCommIdentity_iff, satisfiesIdentity_leftSymmIdentity_alg_iff]
  exact ⟨fun ⟨hrc, hls, hnil⟩ ↦ ⟨hls, hrc, mem_varietyOfIdentities_nilpotentIdentities_iff.mp hnil⟩,
    fun ⟨hls, hrc, hnil⟩ ↦ ⟨hrc, hls, mem_varietyOfIdentities_nilpotentIdentities_iff.mpr hnil⟩⟩

private lemma alg_eq_sum_basisElem {R : Type*} [CommRing R] {n : ℕ} {c : AlgStruct R n}
    (x : c.Alg) : x = ∑ i, x.val i • c.basisElem i := by
  ext m
  have hsum : (∑ i : Fin n, x.val i • c.basisElem i).val =
      ∑ i : Fin n, x.val i • (c.basisElem i).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) (fun i ↦ x.val i • c.basisElem i) Finset.univ
  rw [hsum]; simp [Finset.sum_apply, Pi.single_apply]

private lemma mul_two_expand {R : Type*} [CommRing R] {n : ℕ} {c : AlgStruct R n} (x y : c.Alg) :
    x * y = ∑ i, ∑ j, (x.val i * y.val j) • (c.basisElem i * c.basisElem j) := by
  conv_lhs => rw [alg_eq_sum_basisElem x, alg_eq_sum_basisElem y]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, Finset.mul_sum]; simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_smul_comm, smul_smul]

private lemma mul_left_expand {R : Type*} [CommRing R] {n : ℕ} {c : AlgStruct R n}
    (x y z : c.Alg) : (x * y) * z = ∑ i, ∑ j, ∑ k,
      (x.val i * y.val j * z.val k) • ((c.basisElem i * c.basisElem j) * c.basisElem k) := by
  conv_lhs => rw [mul_two_expand x y, alg_eq_sum_basisElem z]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, Finset.mul_sum]; simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_smul_comm, smul_smul]

private lemma mul_right_expand {R : Type*} [CommRing R] {n : ℕ} {c : AlgStruct R n}
    (x y z : c.Alg) : x * (y * z) = ∑ i, ∑ j, ∑ k,
      (x.val i * y.val j * z.val k) • (c.basisElem i * (c.basisElem j * c.basisElem k)) := by
  conv_lhs => rw [alg_eq_sum_basisElem x, mul_two_expand y z]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, Finset.mul_sum]; simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_smul_comm, smul_smul, mul_assoc]

/-- Basis criterion for `LinearMap.IsLeftSymmetric c.toBilinMap`. -/
theorem isLeftSymmetric_toBilinMap_iff_basis {R : Type*} [CommRing R] {n : ℕ}
    {c : AlgStruct R n} :
    LinearMap.IsLeftSymmetric c.toBilinMap ↔
      ∀ i j k : Fin n,
        LinearMap.mulAssociator c.toBilinMap (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
          LinearMap.mulAssociator c.toBilinMap
            (Pi.single j 1) (Pi.single i 1) (Pi.single k 1) := by
  refine ⟨fun h i j k ↦ h _ _ _, fun h u v w ↦ ?_⟩
  let x : c.Alg := ⟨u⟩; let y : c.Alg := ⟨v⟩; let z : c.Alg := ⟨w⟩
  have hsub (a b d : c.Alg) : (a * b) * d - a * (b * d) =
      ∑ i, ∑ j, ∑ k, (a.val i * b.val j * d.val k) •
        (c.basisElem i * c.basisElem j * c.basisElem k -
          c.basisElem i * (c.basisElem j * c.basisElem k)) := by
    rw [mul_left_expand a b d, mul_right_expand a b d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  change ((x * y) * z - x * (y * z)).val = ((y * x) * z - y * (x * z)).val
  congr 1; rw [hsub x y z, hsub y x z]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (y.val j) (x.val i)]; congr 1; apply LinearMap.BilinAlg.ext; exact h i j k

/-- Basis criterion for right-commutativity `(x * y) * z = (x * z) * y` on `c.Alg`. -/
theorem rightComm_alg_iff_basis {R : Type*} [CommRing R] {n : ℕ} {c : AlgStruct R n} :
    (∀ x y z : c.Alg, (x * y) * z = (x * z) * y) ↔
      ∀ i j k : Fin n,
        c.toBilinMap (c.toBilinMap (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
          c.toBilinMap (c.toBilinMap (Pi.single i 1) (Pi.single k 1)) (Pi.single j 1) := by
  refine ⟨fun h i j k ↦ congrArg LinearMap.BilinAlg.val
      (h (c.basisElem i) (c.basisElem j) (c.basisElem k)), fun h x y z ↦ ?_⟩
  rw [mul_left_expand x y z, mul_left_expand x z y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show x.val i * z.val k * y.val j = x.val i * y.val j * z.val k by ring]
  congr 1; apply LinearMap.BilinAlg.ext; exact h i j k

end NilpotencyBridge

/-! ### 3. 2D and 3D Nilpotent Left-Symmetric / Novikov Models (Section 1.3) -/

section Models

/-- The unique non-trivial 2-dimensional complex nilpotent LSA `L^{2*}_{01}` (`e₁ e₁ = e₂`). -/
def L2s_01 : AlgStruct ℂ 2 := mkAlgStruct ℂ 2 [(0, 0, 1, 1)]
/-- Definitional unfolding of `L2s_01`. -/
theorem L2s_01_def : L2s_01 = mkAlgStruct ℂ 2 [(0, 0, 1, 1)] := by rfl
/-- Coordinate formula for `L2s_01`. -/
@[simp] theorem L2s_01_apply (i j k : Fin 2) :
    L2s_01 (i, j, k) = if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L2s_01_def]

/-- Split 3-dimensional complex nilpotent LSA `L^{3*}_{01} = L^{2*}_{01} ⊕ ℂ` (`e₁ e₁ = e₂`). -/
def L3s_01 : AlgStruct ℂ 3 := mkAlgStruct ℂ 3 [(0, 0, 1, 1)]
/-- Definitional unfolding of `L3s_01`. -/
theorem L3s_01_def : L3s_01 = mkAlgStruct ℂ 3 [(0, 0, 1, 1)] := by rfl
/-- Coordinate formula for `L3s_01`. -/
@[simp] theorem L3s_01_apply (i j k : Fin 3) :
    L3s_01 (i, j, k) = if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_01_def]

/-- 3-dimensional complex nilpotent LSA `L^{3*}_{02}` (`e₁ e₁ = e₃, e₂ e₂ = e₃`). -/
def L3s_02 : AlgStruct ℂ 3 := mkAlgStruct ℂ 3 [(0, 0, 2, 1), (1, 1, 2, 1)]
/-- Definitional unfolding of `L3s_02`. -/
theorem L3s_02_def : L3s_02 = mkAlgStruct ℂ 3 [(0, 0, 2, 1), (1, 1, 2, 1)] := by rfl
/-- Coordinate formula for `L3s_02`. -/
@[simp] theorem L3s_02_apply (i j k : Fin 3) :
    L3s_02 (i, j, k) = if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 1 ∧ k = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_02_def]

/-- 3-dimensional complex nilpotent LSA `L^{3*}_{03}` (`e₁ e₂ = e₃, e₂ e₁ = -e₃`). -/
def L3s_03 : AlgStruct ℂ 3 := mkAlgStruct ℂ 3 [(0, 1, 2, 1), (1, 0, 2, -1)]
/-- Definitional unfolding of `L3s_03`. -/
theorem L3s_03_def : L3s_03 = mkAlgStruct ℂ 3 [(0, 1, 2, 1), (1, 0, 2, -1)] := by rfl
/-- Coordinate formula for `L3s_03`. -/
@[simp] theorem L3s_03_apply (i j k : Fin 3) :
    L3s_03 (i, j, k) =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_03_def]

/-- 3-dimensional complex nilpotent LSA `L^{3*}_{04}(λ)` (`e₁ e₁ = λ e₃, e₂ e₁ = e₃, e₂ e₂ = e₃`).
-/
def L3s_04 (lam : ℂ) : AlgStruct ℂ 3 :=
  mkAlgStruct ℂ 3 [(0, 0, 2, lam), (1, 0, 2, 1), (1, 1, 2, 1)]
/-- Definitional unfolding of `L3s_04`. -/
theorem L3s_04_def (lam : ℂ) :
    L3s_04 lam = mkAlgStruct ℂ 3 [(0, 0, 2, lam), (1, 0, 2, 1), (1, 1, 2, 1)] := by rfl
/-- Coordinate formula for `L3s_04`. -/
@[simp] theorem L3s_04_apply (lam : ℂ) (i j k : Fin 3) :
    L3s_04 lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam
      else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 1 ∧ k = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_04_def]

/-- 3-dimensional complex nilpotent LSA `L^{3*}_{05}` (`e₁ e₁ = e₂, e₂ e₁ = e₃`). -/
def L3s_05 : AlgStruct ℂ 3 := mkAlgStruct ℂ 3 [(0, 0, 1, 1), (1, 0, 2, 1)]
/-- Definitional unfolding of `L3s_05`. -/
theorem L3s_05_def : L3s_05 = mkAlgStruct ℂ 3 [(0, 0, 1, 1), (1, 0, 2, 1)] := by rfl
/-- Coordinate formula for `L3s_05`. -/
@[simp] theorem L3s_05_apply (i j k : Fin 3) :
    L3s_05 (i, j, k) = if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_05_def]

/-- 3-dimensional complex nilpotent LSA `L^{3*}_{06}(λ)`
(`e₁ e₁ = e₂, e₁ e₂ = e₃, e₂ e₁ = λ e₃`). -/
def L3s_06 (lam : ℂ) : AlgStruct ℂ 3 :=
  mkAlgStruct ℂ 3 [(0, 0, 1, 1), (0, 1, 2, 1), (1, 0, 2, lam)]
/-- Definitional unfolding of `L3s_06`. -/
theorem L3s_06_def (lam : ℂ) :
    L3s_06 lam = mkAlgStruct ℂ 3 [(0, 0, 1, 1), (0, 1, 2, 1), (1, 0, 2, lam)] := by rfl
/-- Coordinate formula for `L3s_06`. -/
@[simp] theorem L3s_06_apply (lam : ℂ) (i j k : Fin 3) :
    L3s_06 lam (i, j, k) =
      if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 2) then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then lam else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L3s_06_def]

private def coordZeroSub {n : ℕ} (c : AlgStruct ℂ n) (k : Fin n) : Submodule ℂ c.Alg where
  carrier := {x | x.val k = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a + b).val k = 0; rw [LinearMap.BilinAlg.add_val, Pi.add_apply, ha, hb, add_zero]
  smul_mem' r {x} hx := by
    change (r • x).val k = 0; rw [LinearMap.BilinAlg.smul_val, Pi.smul_apply, hx, smul_zero]

private lemma lowerCentral_three_eq_bot_of_step {c : AlgStruct ℂ 3}
    (h1 : ∀ x y : c.Alg, (x * y).val 0 = 0)
    (h2 : ∀ u z : c.Alg, u.val 0 = 0 → (u * z).val 1 = 0 ∧ (z * u).val 1 = 0)
    (h3 : ∀ u z : c.Alg, u.val 0 = 0 → u.val 1 = 0 → u * z = 0 ∧ z * u = 0) :
    NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 3 = ⊥ := by
  have hL1 : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 1 ≤ coordZeroSub c 0 := by
    rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_zero]
    exact sup_le (NonAssocAlg.mulSubmodule_le_iff.mpr fun x _ y _ ↦ h1 x y)
      (NonAssocAlg.mulSubmodule_le_iff.mpr fun x _ y _ ↦ h1 x y)
  have hL2 : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 2 ≤
      coordZeroSub c 0 ⊓ coordZeroSub c 1 := by
    rw [NonAssocAlg.lowerCentralSubmodule_succ]
    refine sup_le ?_ ?_ <;> rw [NonAssocAlg.mulSubmodule_le_iff]
    · intro u hu z _; exact ⟨h1 u z, (h2 u z (hL1 hu)).1⟩
    · intro z _ u hu; exact ⟨h1 z u, (h2 u z (hL1 hu)).2⟩
  rw [eq_bot_iff, NonAssocAlg.lowerCentralSubmodule_succ]
  refine sup_le ?_ ?_ <;> rw [NonAssocAlg.mulSubmodule_le_iff]
  · intro u hu z _; exact (Submodule.mem_bot ℂ).mpr (h3 u z (hL2 hu).1 (hL2 hu).2).1
  · intro z _ u hu; exact (Submodule.mem_bot ℂ).mpr (h3 u z (hL2 hu).1 (hL2 hu).2).2

private lemma mem_nilpotentNovikovVariety_three_of_ann_last {c : AlgStruct ℂ 3}
    (h1 : ∀ i j : Fin 3, c (i, j, 0) = 0 ∧ c (i, j, 1) = 0)
    (h2 : ∀ i k : Fin 3, c (2, i, k) = 0 ∧ c (i, 2, k) = 0) :
    c ∈ nilpotentNovikovVariety ℂ 3 := by
  have hxy (x y : c.Alg) : (x * y).val 0 = 0 ∧ (x * y).val 1 = 0 :=
    ⟨by simp [LinearMap.BilinAlg.mul_val, (h1 _ _).1],
     by simp [LinearMap.BilinAlg.mul_val, (h1 _ _).2]⟩
  have huz (u z : c.Alg) (hu0 : u.val 0 = 0) (hu1 : u.val 1 = 0) : u * z = 0 ∧ z * u = 0 :=
    ⟨by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, hu0, hu1, (h2 _ k).1],
     by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, hu0, hu1, (h2 _ k).2]⟩
  have htriple (x y z : c.Alg) : (x * y) * z = 0 ∧ x * (y * z) = 0 :=
    ⟨(huz (x * y) z (hxy x y).1 (hxy x y).2).1, (huz (y * z) x (hxy y z).1 (hxy y z).2).2⟩
  rw [mem_nilpotentNovikovVariety_iff_lowerCentral]
  refine ⟨fun u v w ↦ ?_, fun x y z ↦ by rw [(htriple x y z).1, (htriple x z y).1],
    lowerCentral_three_eq_bot_of_step (fun x y ↦ (hxy x y).1)
      (fun u z _ ↦ ⟨(hxy u z).2, (hxy z u).2⟩) huz⟩
  have h0 (a b d : Fin 3 → ℂ) :
      c.toBilinMap (c.toBilinMap a b) d = 0 ∧ c.toBilinMap a (c.toBilinMap b d) = 0 :=
    ⟨congrArg LinearMap.BilinAlg.val (htriple ⟨a⟩ ⟨b⟩ ⟨d⟩).1,
     congrArg LinearMap.BilinAlg.val (htriple ⟨a⟩ ⟨b⟩ ⟨d⟩).2⟩
  simp [LinearMap.mulAssociator_apply, (h0 u v w).1, (h0 u v w).2, (h0 v u w).1, (h0 v u w).2]

private lemma mem_nilpotentNovikovVariety_three_of_upper {c : AlgStruct ℂ 3}
    (h0 : ∀ x y : c.Alg, (x * y).val 0 = 0)
    (h1 : ∀ x y : c.Alg, (x * y).val 1 = x.val 0 * y.val 0)
    (h2 : ∃ α β : ℂ, ∀ x y : c.Alg,
      (x * y).val 2 = α * x.val 0 * y.val 1 + β * x.val 1 * y.val 0) :
    c ∈ nilpotentNovikovVariety ℂ 3 := by
  rcases h2 with ⟨α, β, h2⟩
  rw [mem_nilpotentNovikovVariety_iff_lowerCentral]
  refine ⟨fun u v w ↦ ?_, fun x y z ↦ ?_,
    lowerCentral_three_eq_bot_of_step h0
      (fun u z hu ↦ ⟨by rw [h1, hu, zero_mul], by rw [h1, hu, mul_zero]⟩)
      (fun u z hu0 hu1 ↦ ⟨by ext k; fin_cases k <;> simp [h0, h1, h2, hu0, hu1],
        by ext k; fin_cases k <;> simp [h0, h1, h2, hu0, hu1]⟩)⟩
  · change ((⟨u⟩ * ⟨v⟩) * ⟨w⟩ - ⟨u⟩ * (⟨v⟩ * ⟨w⟩) : c.Alg).val =
      ((⟨v⟩ * ⟨u⟩) * ⟨w⟩ - ⟨v⟩ * (⟨u⟩ * ⟨w⟩) : c.Alg).val
    ext k; fin_cases k
    · change ((⟨u⟩ * ⟨v⟩) * ⟨w⟩ - ⟨u⟩ * (⟨v⟩ * ⟨w⟩) : c.Alg).val 0 =
        ((⟨v⟩ * ⟨u⟩) * ⟨w⟩ - ⟨v⟩ * (⟨u⟩ * ⟨w⟩) : c.Alg).val 0
      simp only [LinearMap.BilinAlg.sub_val, Pi.sub_apply, h0, sub_self]
    · change ((⟨u⟩ * ⟨v⟩) * ⟨w⟩ - ⟨u⟩ * (⟨v⟩ * ⟨w⟩) : c.Alg).val 1 =
        ((⟨v⟩ * ⟨u⟩) * ⟨w⟩ - ⟨v⟩ * (⟨u⟩ * ⟨w⟩) : c.Alg).val 1
      simp only [LinearMap.BilinAlg.sub_val, Pi.sub_apply, h1, h0, zero_mul, mul_zero, sub_self]
    · change ((⟨u⟩ * ⟨v⟩) * ⟨w⟩ - ⟨u⟩ * (⟨v⟩ * ⟨w⟩) : c.Alg).val 2 =
        ((⟨v⟩ * ⟨u⟩) * ⟨w⟩ - ⟨v⟩ * (⟨u⟩ * ⟨w⟩) : c.Alg).val 2
      simp only [LinearMap.BilinAlg.sub_val, Pi.sub_apply, h2, h0, h1]; ring
  · ext k; fin_cases k
    · change ((x * y) * z).val 0 = ((x * z) * y).val 0; rw [h0, h0]
    · change ((x * y) * z).val 1 = ((x * z) * y).val 1; simp only [h1, h0, zero_mul]
    · change ((x * y) * z).val 2 = ((x * z) * y).val 2; rw [h2, h0, h1, h2, h0, h1]; ring

/-- `L2s_01` lies in `nilpotentNovikovVariety ℂ 2`. -/
theorem L2s_01_mem_nilpotentNovikovVariety : L2s_01 ∈ nilpotentNovikovVariety ℂ 2 := by
  have hmul (x y : L2s_01.Alg) : (x * y).val 0 = 0 ∧ (x * y).val 1 = x.val 0 * y.val 0 :=
    ⟨by simp [LinearMap.BilinAlg.mul_val], by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_two]⟩
  have htriple (x y z : L2s_01.Alg) : (x * y) * z = 0 ∧ x * (y * z) = 0 :=
    ⟨by ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2],
     by ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2]⟩
  rw [mem_nilpotentNovikovVariety_iff_lowerCentral]
  refine ⟨fun u v w ↦ ?_, fun x y z ↦ by rw [(htriple x y z).1, (htriple x z y).1], ?_⟩
  · have h0 (a b d : Fin 2 → ℂ) : L2s_01.toBilinMap (L2s_01.toBilinMap a b) d = 0 ∧
        L2s_01.toBilinMap a (L2s_01.toBilinMap b d) = 0 :=
      ⟨congrArg LinearMap.BilinAlg.val (htriple ⟨a⟩ ⟨b⟩ ⟨d⟩).1,
       congrArg LinearMap.BilinAlg.val (htriple ⟨a⟩ ⟨b⟩ ⟨d⟩).2⟩
    simp [LinearMap.mulAssociator_apply, (h0 u v w).1, (h0 u v w).2, (h0 v u w).1, (h0 v u w).2]
  · have hL1 : NonAssocAlg.lowerCentralSubmodule ℂ L2s_01.Alg 1 ≤ coordZeroSub L2s_01 0 := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_zero]
      exact sup_le (NonAssocAlg.mulSubmodule_le_iff.mpr fun x _ y _ ↦ (hmul x y).1)
        (NonAssocAlg.mulSubmodule_le_iff.mpr fun x _ y _ ↦ (hmul x y).1)
    rw [eq_bot_iff, NonAssocAlg.lowerCentralSubmodule_succ]
    refine sup_le ?_ ?_ <;> rw [NonAssocAlg.mulSubmodule_le_iff]
    · intro u hu z _; exact (Submodule.mem_bot ℂ).mpr
        (by ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2, show u.val 0 = 0 from hL1 hu])
    · intro z _ u hu; exact (Submodule.mem_bot ℂ).mpr
        (by ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2, show u.val 0 = 0 from hL1 hu])

/-- `L3s_01` lies in `nilpotentNovikovVariety ℂ 3`. -/
theorem L3s_01_mem_nilpotentNovikovVariety : L3s_01 ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_upper (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val])
    (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three])
    ⟨0, 0, fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val]⟩

/-- `L3s_02` lies in `nilpotentNovikovVariety ℂ 3`. -/
theorem L3s_02_mem_nilpotentNovikovVariety : L3s_02 ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_ann_last
    (fun i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp, by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun i k ↦ ⟨by fin_cases i <;> fin_cases k <;> simp, by fin_cases i <;> fin_cases k <;> simp⟩)

/-- `L3s_03` lies in `nilpotentNovikovVariety ℂ 3`. -/
theorem L3s_03_mem_nilpotentNovikovVariety : L3s_03 ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_ann_last
    (fun i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp, by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun i k ↦ ⟨by fin_cases i <;> fin_cases k <;> simp, by fin_cases i <;> fin_cases k <;> simp⟩)

/-- `L3s_04 lam` lies in `nilpotentNovikovVariety ℂ 3` for every `lam : ℂ`. -/
theorem L3s_04_mem_nilpotentNovikovVariety (lam : ℂ) :
    L3s_04 lam ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_ann_last
    (fun i j ↦ ⟨by fin_cases i <;> fin_cases j <;> simp, by fin_cases i <;> fin_cases j <;> simp⟩)
    (fun i k ↦ ⟨by fin_cases i <;> fin_cases k <;> simp, by fin_cases i <;> fin_cases k <;> simp⟩)

/-- `L3s_05` lies in `nilpotentNovikovVariety ℂ 3`. -/
theorem L3s_05_mem_nilpotentNovikovVariety : L3s_05 ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_upper (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val])
    (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three])
    ⟨0, 1, fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]⟩

/-- `L3s_06 lam` lies in `nilpotentNovikovVariety ℂ 3` for every `lam : ℂ`. -/
theorem L3s_06_mem_nilpotentNovikovVariety (lam : ℂ) :
    L3s_06 lam ∈ nilpotentNovikovVariety ℂ 3 :=
  mem_nilpotentNovikovVariety_three_of_upper (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val])
    (fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three])
    ⟨1, lam, fun _ _ ↦ by simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]; ring⟩

end Models

/-! ### 4. Unconditional Classification of 1D, 2D, and 3D Nilpotent LSAs -/

section Classification

private lemma isomorphic_of_basis_mul {n : ℕ} {c d : AlgStruct ℂ n}
    (b : Module.Basis (Fin n) ℂ c.Alg)
    (hmul : ∀ i j : Fin n, b i * b j = ∑ k, d (i, j, k) • b k) : Isomorphic c d := by
  rw [isomorphic_iff_nonempty_algEquiv]
  let eLin : c.Alg ≃ₗ[ℂ] d.Alg := b.equivFun.trans (LinearMap.toBilinAlg d.toBilinMap)
  refine ⟨
    { toFun := eLin, invFun := eLin.symm, left_inv := eLin.symm_apply_apply,
      right_inv := eLin.apply_symm_apply, map_add' := eLin.map_add,
      map_smul' := eLin.map_smul, map_mul' := fun x y ↦ ?_ }⟩
  conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    hmul, Finset.smul_sum]
  ext k
  have hb (i m : Fin n) : (eLin (b i)).val m = if i = m then 1 else 0 := b.equivFun_self i m
  have hex (z : c.Alg) (i : Fin n) : b.equivFun z i = (eLin z).val i := rfl
  have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      b.equivFun y i • b.equivFun x j • d (j, i, l) • eLin (b l)).val =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        b.equivFun y i • b.equivFun x j • d (j, i, l) • (eLin (b l)).val := by
    simp only [← LinearMap.ofBilinAlg_apply, map_sum, map_smul]
  rw [hL, LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero, hex]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma exists_not_mem_of_finrank_lt {n : ℕ} {c : AlgStruct ℂ n}
    (S : Submodule ℂ c.Alg) (hfin : Module.finrank ℂ S < n) : ∃ e : c.Alg, e ∉ S := by
  by_contra h; push Not at h
  have := congrArg (fun T : Submodule ℂ c.Alg ↦ Module.finrank ℂ T) (Submodule.eq_top_iff'.mpr h)
  rw [finrank_top, finrank_algStruct_alg c] at this; omega

private lemma annihilator_finrank_pos_le {n : ℕ} {c : AlgStruct ℂ n} (hn : 0 < n)
    (hnil : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg n = ⊥) :
    0 < Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) ∧
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) ≤ n := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have hle : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) ≤ n := by
    simpa [finrank_algStruct_alg c] using Submodule.finrank_le (NonAssocAlgebra.annihilator ℂ c.Alg)
  have h0 : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 0 ≠ ⊥ := by
    rw [NonAssocAlg.lowerCentralSubmodule_zero]; intro htop
    have hfin := finrank_algStruct_alg c; rw [← finrank_top ℂ c.Alg, htop, finrank_bot] at hfin
    omega
  have hex : ∃ k < n, NonAssocAlg.lowerCentralSubmodule ℂ c.Alg k ≠ ⊥ ∧
      NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) = ⊥ := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k ≤ n, NonAssocAlg.lowerCentralSubmodule ℂ c.Alg k ≠ ⊥ := fun k hk ↦ by
      induction k with
      | zero => exact h0
      | succ k ih => exact hnone k hk (ih (Nat.le_of_succ_le hk))
    exact hall n le_rfl hnil
  rcases hex with ⟨k, _, hkne, hk1⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkne
  have hxA : x ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
    rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
    have hl : x * y ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
    have hr : y * x ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
    rw [hk1, Submodule.mem_bot] at hl hr; exact ⟨hl, hr⟩
  have hne : NonAssocAlgebra.annihilator ℂ c.Alg ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hxA; exact hx0 hxA
  exact ⟨Nat.pos_of_ne_zero fun hz ↦ hne (Submodule.finrank_eq_zero.mp hz), hle⟩

private lemma eq_zero_of_annihilator_finrank_eq {n : ℕ} {c : AlgStruct ℂ n}
    (h : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = n) : c = 0 := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have htop : NonAssocAlgebra.annihilator ℂ c.Alg = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_algStruct_alg c, h])
  rw [← AlgStruct.toBilinMap_ext_iff]; refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hx : LinearMap.toBilinAlg c.toBilinMap x ∈ NonAssocAlgebra.annihilator ℂ c.Alg :=
    htop.symm ▸ Submodule.mem_top
  have hm : c.toBilinMap x y = 0 := by
    simpa [LinearMap.BilinAlg.mul_val] using congrArg LinearMap.BilinAlg.val
      (NonAssocAlgebra.mem_annihilator_iff.mp hx (LinearMap.toBilinAlg c.toBilinMap y)).1
  exact hm.trans (by ext k; simp [AlgStruct.toBilinMap_apply])

private lemma sup_span_eq_top_of_finrank_sub_one {n : ℕ} {c : AlgStruct ℂ n}
    {S : Submodule ℂ c.Alg} (hfin : Module.finrank ℂ S + 1 = n) {e : c.Alg} (he : e ∉ S) :
    S ⊔ Submodule.span ℂ {e} = ⊤ := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  refine Submodule.eq_top_of_finrank_eq ?_
  have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left (a := S)
    (b := Submodule.span ℂ {e})) fun hEq ↦
      he (hEq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
  have h2 := Submodule.finrank_le (S ⊔ Submodule.span ℂ {e})
  rw [finrank_algStruct_alg c] at h2 ⊢; omega

private lemma mul_self_ne_zero_of_codim_one {n : ℕ} {c : AlgStruct ℂ n}
    {e : c.Alg} (he : e ∉ NonAssocAlgebra.annihilator ℂ c.Alg)
    (hsup : NonAssocAlgebra.annihilator ℂ c.Alg ⊔ Submodule.span ℂ {e} = ⊤) : e * e ≠ 0 := by
  intro h0; apply he; rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
  rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top :
    y ∈ NonAssocAlgebra.annihilator ℂ c.Alg ⊔ Submodule.span ℂ {e}) with ⟨u, hu, w, hw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
  have hu1 := NonAssocAlgebra.mem_annihilator_iff.mp hu e
  simp only [mul_add, add_mul, hu1.1, hu1.2, zero_add, mul_smul_comm, smul_mul_assoc, h0,
    smul_zero, and_self]

private lemma li2_of_not_mem {n : ℕ} {c : AlgStruct ℂ n} {S : Submodule ℂ c.Alg}
    {v₀ v₁ : c.Alg} (hv₀ : v₀ ∉ S) (hv₁ : v₁ ∈ S) (hv₁_ne : v₁ ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 ↦ if i = 0 then v₀ else v₁) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • v₀ + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hsc := congrArg (fun x : c.Alg ↦ (g 0)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at hsc
    exact hv₀ ((by rw [eq_neg_of_add_eq_zero_left hsc, neg_smul] :
      v₀ = -((g 0)⁻¹ * g 1) • v₁) ▸ Submodule.smul_mem _ _ hv₁)
  rw [hg0, zero_smul, zero_add] at hsum
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁_ne
  intro i; fin_cases i <;> assumption

private lemma li3_of_not_mem {c : AlgStruct ℂ 3} {S₀ S₁ : Submodule ℂ c.Alg}
    {v0 v1 v2 : c.Alg} (hv2_mem : v2 ∈ S₀) (hv2_ne : v2 ≠ 0) (hv0 : v0 ∉ S₀)
    (hS01 : S₀ ≤ S₁) (hv0_mem : v0 ∈ S₁) (hv1 : v1 ∉ S₁) :
    LinearIndependent ℂ (fun i : Fin 3 ↦ match i with | 0 => v0 | 1 => v1 | 2 => v2) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • v0 + g 1 • v1 + g 2 • v2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hsc := congrArg (fun x : c.Alg ↦ (g 1)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at hsc
    have hadd : v1 + (((g 1)⁻¹ * g 0) • v0 + ((g 1)⁻¹ * g 2) • v2) = 0 := by rw [← hsc]; abel
    exact hv1 ((eq_neg_of_add_eq_zero_left hadd) ▸ Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hv0_mem) (Submodule.smul_mem _ _ (hS01 hv2_mem))))
  rw [hg1, zero_smul, add_zero] at hsum
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hsc := congrArg (fun x : c.Alg ↦ (g 0)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at hsc
    exact hv0 ((by rw [eq_neg_of_add_eq_zero_left hsc, neg_smul] :
      v0 = -((g 0)⁻¹ * g 2) • v2) ▸ Submodule.smul_mem _ _ hv2_mem)
  rw [hg0, zero_smul, zero_add] at hsum
  have hg2 : g 2 = 0 := (smul_eq_zero.mp hsum).resolve_right hv2_ne
  intro i; fin_cases i <;> assumption

/-- **Unconditional 1D nilpotent LSA classification**: every 1-dimensional complex nilpotent
left-symmetric algebra is abelian (`0`). -/
theorem dim1_nilpotent_lsa_classification {c : AlgStruct ℂ 1}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 1) : c = 0 := by
  have hnil := (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc).2
  rw [← AlgStruct.toBilinMap_ext_iff]; refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hmem : (LinearMap.toBilinAlg c.toBilinMap x * LinearMap.toBilinAlg c.toBilinMap y : c.Alg) ∈
      NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 1 := by
    rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_zero]
    exact Submodule.mem_sup_left
      (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
  rw [hnil, Submodule.mem_bot] at hmem
  have hm : c.toBilinMap x y = 0 := by
    simpa [LinearMap.BilinAlg.mul_val] using congrArg LinearMap.BilinAlg.val hmem
  exact hm.trans (by ext k; simp [AlgStruct.toBilinMap_apply])

/-- **Unconditional 2D nilpotent LSA classification**: every 2-dimensional complex nilpotent
left-symmetric algebra is isomorphic to `0` or `L2s_01`. -/
theorem dim2_nilpotent_lsa_classification {c : AlgStruct ℂ 2}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 2) : Isomorphic c 0 ∨ Isomorphic c L2s_01 := by
  have hnil := (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc).2
  obtain ⟨_, _⟩ := annihilator_finrank_pos_le (c := c) (by omega) hnil
  rcases (show Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 2 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1 by omega) with hd2 | hd1
  · rw [eq_zero_of_annihilator_finrank_eq hd2]; exact Or.inl (Isomorphic.refl 0)
  · right
    obtain ⟨e₁, he₁⟩ :=
      exists_not_mem_of_finrank_lt (NonAssocAlgebra.annihilator ℂ c.Alg) (by omega)
    have hsup := sup_span_eq_top_of_finrank_sub_one (by omega) he₁
    set e₂ : c.Alg := e₁ * e₁
    have he₂_ann : e₂ ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
      rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
      have h1 : e₂ ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 1 := by
        rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_zero]
        exact Submodule.mem_sup_left
          (NonAssocAlg.mul_mem_mulSubmodule (R := ℂ) Submodule.mem_top Submodule.mem_top)
      have hl : e₂ * y ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 2 := by
        rw [NonAssocAlg.lowerCentralSubmodule_succ]
        exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule h1 Submodule.mem_top)
      have hr : y * e₂ ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 2 := by
        rw [NonAssocAlg.lowerCentralSubmodule_succ]
        exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top h1)
      rw [hnil, Submodule.mem_bot] at hl hr; exact ⟨hl, hr⟩
    let b := basisOfLinearIndependentOfCardEqFinrank
      (li2_of_not_mem he₁ he₂_ann (mul_self_ne_zero_of_codim_one he₁ hsup))
      (by rw [finrank_algStruct_alg c, Fintype.card_fin])
    refine isomorphic_of_basis_mul b fun i j ↦ ?_
    have hb0 : b 0 = e₁ := by simp [b]
    have hb1 : b 1 = e₂ := by simp [b]
    have ha := NonAssocAlgebra.mem_annihilator_iff.mp he₂_ann
    fin_cases i <;> fin_cases j <;> simp [hb0, hb1, e₂, (ha _).1, (ha _).2]

private lemma dim3_ann2_iso_L3s_01 {c : AlgStruct ℂ 3}
    (hnil : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 3 = ⊥)
    (hd2 : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 2) :
    Isomorphic c L3s_01 := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  obtain ⟨e₁, he₁⟩ := exists_not_mem_of_finrank_lt (NonAssocAlgebra.annihilator ℂ c.Alg) (by omega)
  have hsup := sup_span_eq_top_of_finrank_sub_one (by omega) he₁
  set e₂ : c.Alg := e₁ * e₁
  have he₂_ne : e₂ ≠ 0 := mul_self_ne_zero_of_codim_one he₁ hsup
  have he₂_ann : e₂ ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
    by_contra hnot
    rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top :
      e₂ ∈ NonAssocAlgebra.annihilator ℂ c.Alg ⊔ Submodule.span ℂ {e₁}) with ⟨u, hu, w, hw, heq⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at heq; exact hnot (heq ▸ hu)
    have hmul : e₂ * e₁ = a • e₂ := by
      rw [← heq, add_mul, (NonAssocAlgebra.mem_annihilator_iff.mp hu e₁).1, zero_add,
        smul_mul_assoc, show e₁ * e₁ = e₂ from rfl, heq]
    have hmem : ∀ k : ℕ, e₂ ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg k := fun k ↦ by
      induction k with
      | zero => rw [NonAssocAlg.lowerCentralSubmodule_zero]; exact Submodule.mem_top
      | succ k ih =>
        rw [NonAssocAlg.lowerCentralSubmodule_succ,
          show e₂ = a⁻¹ • (e₂ * e₁) by rw [hmul, smul_smul, inv_mul_cancel₀ ha, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_left
          (NonAssocAlg.mul_mem_mulSubmodule ih Submodule.mem_top))
    have h3 := hmem 3; rw [hnil, Submodule.mem_bot] at h3; exact he₂_ne h3
  obtain ⟨e₃, he₃_ann, he₃_nspan⟩ : ∃ e₃ ∈ NonAssocAlgebra.annihilator ℂ c.Alg,
      e₃ ∉ Submodule.span ℂ ({e₂} : Set c.Alg) := by
    by_contra hall; push Not at hall
    have hf := congrArg (fun S : Submodule ℂ c.Alg ↦ Module.finrank ℂ S)
      (le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂_ann)) hall)
    rw [finrank_span_singleton he₂_ne, hd2] at hf; omega
  have hli := li3_of_not_mem (S₀ := Submodule.span ℂ ({e₂} : Set c.Alg))
    (S₁ := NonAssocAlgebra.annihilator ℂ c.Alg) (Submodule.subset_span rfl) he₂_ne he₃_nspan
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂_ann)) he₃_ann he₁
  have hli' : LinearIndependent ℂ (fun i : Fin 3 ↦ match i with | 0 => e₁ | 1 => e₂ | 2 => e₃) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
    have h0 := hli (fun i ↦ match i with | 0 => g 2 | 1 => g 0 | 2 => g 1)
      (by simp only [Fin.sum_univ_three] at hg ⊢; rw [← hg]; abel)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 2
    · exact h0 0
  let b := basisOfLinearIndependentOfCardEqFinrank hli'
    (by rw [finrank_algStruct_alg c, Fintype.card_fin])
  refine isomorphic_of_basis_mul b fun i j ↦ ?_
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb2 : b 2 = e₃ := by simp [b]
  have ha2 := NonAssocAlgebra.mem_annihilator_iff.mp he₂_ann
  have ha3 := NonAssocAlgebra.mem_annihilator_iff.mp he₃_ann
  fin_cases i <;> fin_cases j <;>
    simp [hb0, hb1, hb2, e₂, (ha2 _).1, (ha2 _).2, (ha3 _).1, (ha3 _).2]

private def blockMat (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then A 0 0 else if i = 0 ∧ j = 1 then A 0 1
    else if i = 1 ∧ j = 0 then A 1 0 else if i = 1 ∧ j = 1 then A 1 1
    else if i = 2 ∧ j = 2 then 1 else 0

private def blockGL (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  ⟨blockMat g.val, blockMat (g⁻¹).val,
    by rw [show blockMat g.val * blockMat (g⁻¹).val = blockMat (g.val * (g⁻¹).val) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [blockMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three],
      Units.mul_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockMat],
    by rw [show blockMat (g⁻¹).val * blockMat g.val = blockMat ((g⁻¹).val * g.val) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [blockMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three],
      Units.inv_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockMat]⟩

private lemma dim3_vec3_li {c : AlgStruct ℂ 3} (u0 u1 v0 v1 α : ℂ)
    (hdet : u0 * v1 - u1 * v0 ≠ 0) (hα : α ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 3 ↦ match i with
      | 0 => u0 • c.basisElem 0 + u1 • c.basisElem 1
      | 1 => v0 • c.basisElem 0 + v1 • c.basisElem 1
      | 2 => α • c.basisElem 2) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congrArg (fun x : c.Alg ↦ x.val 0) hg
  have h1 := congrArg (fun x : c.Alg ↦ x.val 1) hg
  have h2 := congrArg (fun x : c.Alg ↦ x.val 2) hg
  simp only [Fin.sum_univ_three, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
    AlgStruct.basisElem_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, LinearMap.BilinAlg.zero_val,
    Pi.zero_apply] at h0 h1 h2
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by linear_combination v1 * h0 - v0 * h1)).resolve_left hdet
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by linear_combination u0 * h1 - u1 * h0)).resolve_left hdet
  have hg2 : g 2 = 0 := (mul_eq_zero.mp h2).resolve_right hα
  intro i; fin_cases i <;> assumption

private lemma ann_last_mem {c : AlgStruct ℂ 3}
    (hc2 : ∀ i k : Fin 3, c (2, i, k) = 0 ∧ c (i, 2, k) = 0) :
    c.basisElem 2 ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
  rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
  exact ⟨by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, (hc2 _ k).1],
    by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, (hc2 _ k).2]⟩

private lemma fin3_mul_eq {c d : AlgStruct ℂ 3} {b : Module.Basis (Fin 3) ℂ c.Alg}
    (h00 : b 0 * b 0 = ∑ k, d (0, 0, k) • b k)
    (h01 : b 0 * b 1 = ∑ k, d (0, 1, k) • b k)
    (h10 : b 1 * b 0 = ∑ k, d (1, 0, k) • b k)
    (h11 : b 1 * b 1 = ∑ k, d (1, 1, k) • b k)
    (h2 : ∀ y : c.Alg, b 2 * y = 0 ∧ y * b 2 = 0)
    (hd2 : ∀ i k : Fin 3, d (2, i, k) = 0 ∧ d (i, 2, k) = 0) :
    Isomorphic c d :=
  isomorphic_of_basis_mul b fun i j ↦ by
    rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩
    interval_cases i <;> interval_cases j
    · exact h00
    · exact h01
    · change b 0 * b 2 = _; rw [(h2 _).2]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(hd2 0 k).2]
    · exact h10
    · exact h11
    · change b 1 * b 2 = _; rw [(h2 _).2]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(hd2 1 k).2]
    · change b 2 * b 0 = _; rw [(h2 _).1]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(hd2 0 k).1]
    · change b 2 * b 1 = _; rw [(h2 _).1]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(hd2 1 k).1]
    · change b 2 * b 2 = _; rw [(h2 _).1]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(hd2 2 k).1]

private lemma dim3_ann1_quot_zero {c : AlgStruct ℂ 3}
    (hann1 : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1)
    (hc2 : ∀ i k : Fin 3, c (2, i, k) = 0 ∧ c (i, 2, k) = 0)
    (hcq : ∀ i j k : Fin 2, c (i.castSucc, j.castSucc, k.castSucc) = 0) :
    Isomorphic c L3s_02 ∨ Isomorphic c L3s_03 ∨ (∃ lam : ℂ, Isomorphic c (L3s_04 lam)) := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  let e2 : c.Alg := c.basisElem 2
  have he2_ne : e2 ≠ 0 := fun h0 ↦ by simpa [e2] using congrArg (fun x : c.Alg ↦ x.val 2) h0
  have he2_ann : e2 ∈ NonAssocAlgebra.annihilator ℂ c.Alg := ann_last_mem hc2
  have hann_span : NonAssocAlgebra.annihilator ℂ c.Alg = Submodule.span ℂ {e2} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he2_ann))
      (by rw [finrank_span_singleton he2_ne, hann1])).symm
  set m00 := c (0, 0, 2); set m01 := c (0, 1, 2); set m10 := c (1, 0, 2); set m11 := c (1, 1, 2)
  let B (u0 u1 v0 v1 : ℂ) : ℂ := u0 * v0 * m00 + u0 * v1 * m01 + u1 * v0 * m10 + u1 * v1 * m11
  have hc_top {i j k : Fin 3} (hk : k ≠ 2) : c (i, j, k) = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | contradiction | exact (hc2 _ _).1 | exact (hc2 _ _).2 |
      exact hcq 0 0 0 | exact hcq 0 0 1 | exact hcq 0 1 0 | exact hcq 0 1 1 |
      exact hcq 1 0 0 | exact hcq 1 0 1 | exact hcq 1 1 0 | exact hcq 1 1 1
  have hmul (u0 u1 v0 v1 : ℂ) : (u0 • c.basisElem 0 + u1 • c.basisElem 1) *
      (v0 • c.basisElem 0 + v1 • c.basisElem 1) = B u0 u1 v0 v1 • e2 := by
    ext k; fin_cases k
    · simp [LinearMap.BilinAlg.mul_val, e2, hc_top]
    · simp [LinearMap.BilinAlg.mul_val, e2, hc_top]
    · simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, e2, B, m00, m01, m10, m11,
        (hc2 _ 2).1, (hc2 _ 2).2]; ring
  have ha := NonAssocAlgebra.mem_annihilator_iff.mp he2_ann
  have hnondeg : ∀ u0 u1 : ℂ, (u0 ≠ 0 ∨ u1 ≠ 0) →
      (u0 * m00 + u1 * m10 ≠ 0 ∨ u0 * m01 + u1 * m11 ≠ 0 ∨
        m00 * u0 + m01 * u1 ≠ 0 ∨ m10 * u0 + m11 * u1 ≠ 0) := by
    intro u0 u1 hu; by_contra h; push Not at h; rcases h with ⟨hL0, hL1, hR0, hR1⟩
    let v : c.Alg := u0 • c.basisElem 0 + u1 • c.basisElem 1
    have hv_ann : v ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
      rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
      have hy : y = y.val 0 • c.basisElem 0 + y.val 1 • c.basisElem 1 + y.val 2 • e2 := by
        ext k; fin_cases k <;> simp [e2]
      have hvy : v * y = v * (y.val 0 • c.basisElem 0 + y.val 1 • c.basisElem 1) := by
        conv_lhs => rw [hy]
        rw [mul_add, mul_smul_comm, (ha v).2, smul_zero, add_zero]
      have hyv : y * v = (y.val 0 • c.basisElem 0 + y.val 1 • c.basisElem 1) * v := by
        conv_lhs => rw [hy]
        rw [add_mul, smul_mul_assoc, (ha v).1, smul_zero, add_zero]
      rw [hvy, hyv]; dsimp [v]; rw [hmul, hmul]
      rw [show B u0 u1 (y.val 0) (y.val 1) = 0 by
          dsimp [B]; linear_combination y.val 0 * hL0 + y.val 1 * hL1,
        show B (y.val 0) (y.val 1) u0 u1 = 0 by
          dsimp [B]; linear_combination y.val 0 * hR0 + y.val 1 * hR1, zero_smul]
      exact ⟨rfl, rfl⟩
    rw [hann_span, Submodule.mem_span_singleton] at hv_ann; rcases hv_ann with ⟨t, ht⟩
    rcases hu with h0 | h1
    · exact h0 (by simpa [v, e2] using (congrArg (fun x : c.Alg ↦ x.val 0) ht).symm)
    · exact h1 (by simpa [v, e2] using (congrArg (fun x : c.Alg ↦ x.val 1) ht).symm)
  have hex_diag : m00 ≠ 0 ∨ m11 ≠ 0 ∨ m01 + m10 ≠ 0 → ∃ u0 u1 : ℂ, B u0 u1 u0 u1 ≠ 0 := by
    intro hne
    by_cases h00 : m00 ≠ 0
    · exact ⟨1, 0, by simpa [B] using h00⟩
    · by_cases h11 : m11 ≠ 0
      · exact ⟨0, 1, by simpa [B] using h11⟩
      · exact ⟨1, 1, by simpa [B, not_not.mp h00, not_not.mp h11] using
          (hne.resolve_left h00).resolve_left h11⟩
  by_cases hskew : m01 - m10 = 0
  · have hsym : m10 = m01 := (sub_eq_zero.mp hskew).symm
    have h01_ne : m00 ≠ 0 ∨ m11 ≠ 0 ∨ m01 + m10 ≠ 0 := by
      by_contra h0; push Not at h0
      have h01 : m01 = 0 := by linear_combination (h0.2.2 + hskew) / 2
      have := hnondeg 1 0 (Or.inl one_ne_zero); simp [h0.1, h01, hsym] at this
    rcases hex_diag h01_ne with ⟨u0, u1, hβ₁⟩
    set β₁ := B u0 u1 u0 u1
    set w0 := -(m10 * u0 + m11 * u1); set w1 := m00 * u0 + m01 * u1
    have hdet : u0 * w1 - u1 * w0 = β₁ := by dsimp [w0, w1, β₁, B]; ring
    have hw1 : B w0 w1 u0 u1 = 0 := by dsimp [w0, w1, B]; ring
    have h1w : B u0 u1 w0 w1 = 0 := by dsimp [w0, w1, B]; rw [hsym]; ring
    have hβ₂ : B w0 w1 w0 w1 ≠ 0 := fun h0 ↦ by
      have e1 : u0 * (m00 * w0 + m01 * w1) + u1 * (m10 * w0 + m11 * w1) = 0 := by
        dsimp [B] at h1w; linear_combination h1w
      have e2' : w0 * (m00 * w0 + m01 * w1) + w1 * (m10 * w0 + m11 * w1) = 0 := by
        dsimp [B] at h0; linear_combination h0
      have hm1 : m00 * w0 + m01 * w1 = 0 := (mul_eq_zero.mp (by
        rw [← hdet]; linear_combination w1 * e1 - u1 * e2')).resolve_left hβ₁
      have hm2 : m10 * w0 + m11 * w1 = 0 := (mul_eq_zero.mp (by
        rw [← hdet]; linear_combination u0 * e2' - w0 * e1)).resolve_left hβ₁
      have hwne : w0 ≠ 0 ∨ w1 ≠ 0 := by
        by_contra h; push Not at h; rw [h.1, h.2, mul_zero, mul_zero, sub_self] at hdet
        exact hβ₁ hdet.symm
      have hn := hnondeg w0 w1 hwne
      have hmL1 : w0 * m00 + w1 * m10 = 0 := by rw [hsym]; linear_combination hm1
      have hmL2 : w0 * m01 + w1 * m11 = 0 := by rw [← hsym]; linear_combination hm2
      tauto
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq β₁ (by omega : 0 < 2)
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (B w0 w1 w0 w1) (by omega : 0 < 2)
    have hs₁0 : s₁ ≠ 0 := fun h ↦ hβ₁ (by rw [← hs₁, h]; norm_num)
    have hs₂0 : s₂ ≠ 0 := fun h ↦ hβ₂ (by rw [← hs₂, h]; norm_num)
    let b := basisOfLinearIndependentOfCardEqFinrank
      (dim3_vec3_li (c := c) (s₁⁻¹ * u0) (s₁⁻¹ * u1) (s₂⁻¹ * w0) (s₂⁻¹ * w1) 1 (by
        rw [show (s₁⁻¹ * u0) * (s₂⁻¹ * w1) - (s₁⁻¹ * u1) * (s₂⁻¹ * w0) = s₁⁻¹ * s₂⁻¹ * β₁ by
          rw [← hdet]; ring]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs₁0) (inv_ne_zero hs₂0)) hβ₁) one_ne_zero)
      (by rw [finrank_algStruct_alg c, Fintype.card_fin])
    have hb0 : b 0 = (s₁⁻¹ * u0) • c.basisElem 0 + (s₁⁻¹ * u1) • c.basisElem 1 := by simp [b]
    have hb1 : b 1 = (s₂⁻¹ * w0) • c.basisElem 0 + (s₂⁻¹ * w1) • c.basisElem 1 := by simp [b]
    have hb2 : b 2 = e2 := by simp [b, e2]
    left; refine fin3_mul_eq ?_ ?_ ?_ ?_ (fun y ↦ by rw [hb2]; exact ha y)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp)
    · rw [hb0, hmul, show B (s₁⁻¹ * u0) (s₁⁻¹ * u1) (s₁⁻¹ * u0) (s₁⁻¹ * u1) = 1 by
        rw [show B (s₁⁻¹ * u0) (s₁⁻¹ * u1) (s₁⁻¹ * u0) (s₁⁻¹ * u1) = s₁⁻¹ * s₁⁻¹ * β₁ by
          dsimp [β₁, B]; ring, ← hs₁]; field_simp [hs₁0]]; simp [hb2]
    · rw [hb0, hb1, hmul, show B (s₁⁻¹ * u0) (s₁⁻¹ * u1) (s₂⁻¹ * w0) (s₂⁻¹ * w1) = 0 by
        dsimp [B] at h1w ⊢; linear_combination (s₁⁻¹ * s₂⁻¹) * h1w]; simp
    · rw [hb0, hb1, hmul, show B (s₂⁻¹ * w0) (s₂⁻¹ * w1) (s₁⁻¹ * u0) (s₁⁻¹ * u1) = 0 by
        dsimp [B] at hw1 ⊢; linear_combination (s₁⁻¹ * s₂⁻¹) * hw1]; simp
    · rw [hb1, hmul, show B (s₂⁻¹ * w0) (s₂⁻¹ * w1) (s₂⁻¹ * w0) (s₂⁻¹ * w1) = 1 by
        rw [show B (s₂⁻¹ * w0) (s₂⁻¹ * w1) (s₂⁻¹ * w0) (s₂⁻¹ * w1) =
          s₂⁻¹ * s₂⁻¹ * B w0 w1 w0 w1 by dsimp [B]; ring, ← hs₂]; field_simp [hs₂0]]; simp [hb2]
  · right
    by_cases hsym0 : m00 = 0 ∧ m11 = 0 ∧ m01 + m10 = 0
    · left
      have h10 : m10 = -m01 := eq_neg_of_add_eq_zero_right hsym0.2.2
      have h01 : m01 ≠ 0 := fun h ↦ hskew (by simp [h, h10])
      let b := basisOfLinearIndependentOfCardEqFinrank
        (dim3_vec3_li (c := c) 1 0 0 1 m01 (by norm_num) h01)
        (by rw [finrank_algStruct_alg c, Fintype.card_fin])
      have hb0 : b 0 = (1 : ℂ) • c.basisElem 0 + (0 : ℂ) • c.basisElem 1 := by simp [b]
      have hb1 : b 1 = (0 : ℂ) • c.basisElem 0 + (1 : ℂ) • c.basisElem 1 := by simp [b]
      have hb2 : b 2 = m01 • e2 := by simp [b, e2]
      refine fin3_mul_eq ?_ ?_ ?_ ?_ (fun y ↦ ⟨by rw [hb2, smul_mul_assoc, (ha y).1, smul_zero],
        by rw [hb2, mul_smul_comm, (ha y).2, smul_zero]⟩)
        (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp)
      · rw [hb0, hmul, show B 1 0 1 0 = 0 by simp [B, hsym0.1]]; simp
      · rw [hb0, hb1, hmul, show B 1 0 0 1 = m01 by simp [B]]; simp [hb2]
      · rw [hb0, hb1, hmul, show B 0 1 1 0 = -m01 by simp [B, h10]]; simp [hb2, neg_smul]
      · rw [hb1, hmul, show B 0 1 0 1 = 0 by simp [B, hsym0.2.1]]; simp
    · right
      rcases hex_diag (by tauto) with ⟨u0, u1, hβ⟩
      set a := m01 - m10; set β := B u0 u1 u0 u1
      set w0 := -(m10 * u0 + m11 * u1); set w1 := m00 * u0 + m01 * u1
      have hw12 : B w0 w1 u0 u1 = 0 := by dsimp [w0, w1, B]; ring
      have h2w1 : B u0 u1 w0 w1 = a * β := by dsimp [w0, w1, a, β, B]; ring
      let b := basisOfLinearIndependentOfCardEqFinrank
        (dim3_vec3_li (c := c) (a⁻¹ * w0) (a⁻¹ * w1) u0 u1 β (by
          rw [show (a⁻¹ * w0) * u1 - (a⁻¹ * w1) * u0 = -(a⁻¹ * β) by dsimp [w0, w1, β, B]; ring]
          exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hskew) hβ)) hβ)
        (by rw [finrank_algStruct_alg c, Fintype.card_fin])
      let lam : ℂ := a⁻¹ ^ 2 * B w0 w1 w0 w1 * β⁻¹
      have hb0 : b 0 = (a⁻¹ * w0) • c.basisElem 0 + (a⁻¹ * w1) • c.basisElem 1 := by simp [b]
      have hb1 : b 1 = u0 • c.basisElem 0 + u1 • c.basisElem 1 := by simp [b]
      have hb2 : b 2 = β • e2 := by simp [b, e2]
      refine ⟨lam, fin3_mul_eq ?_ ?_ ?_ ?_
        (fun y ↦ ⟨by rw [hb2, smul_mul_assoc, (ha y).1, smul_zero],
          by rw [hb2, mul_smul_comm, (ha y).2, smul_zero]⟩)
        (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp)⟩
      · rw [hb0, hmul, show B (a⁻¹ * w0) (a⁻¹ * w1) (a⁻¹ * w0) (a⁻¹ * w1) = lam * β by
          dsimp [lam, B]; field_simp [hβ], mul_smul]; simp [hb2]
      · rw [hb0, hb1, hmul, show B (a⁻¹ * w0) (a⁻¹ * w1) u0 u1 = 0 by
          dsimp [B] at hw12 ⊢; linear_combination a⁻¹ * hw12]; simp
      · have h10 : B u0 u1 (a⁻¹ * w0) (a⁻¹ * w1) = β :=
          mul_left_cancel₀ hskew (by rw [← h2w1]; dsimp [B]; field_simp [hskew])
        rw [hb1, hb0, hmul, h10]; simp [hb2]
      · rw [hb1, hmul]; simp [hb2, β]

private lemma dim3_ann1_quot_L2s_01 {c : AlgStruct ℂ 3}
    (hls : LinearMap.IsLeftSymmetric c.toBilinMap)
    (hann1 : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1)
    (hc2 : ∀ i k : Fin 3, c (2, i, k) = 0 ∧ c (i, 2, k) = 0)
    (hcq : ∀ i j k : Fin 2, c (i.castSucc, j.castSucc, k.castSucc) = L2s_01 (i, j, k)) :
    Isomorphic c L3s_05 ∨ (∃ lam : ℂ, Isomorphic c (L3s_06 lam)) := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  let e0 := c.basisElem 0; let e1 := c.basisElem 1; let e2 := c.basisElem 2
  have he2_ann : e2 ∈ NonAssocAlgebra.annihilator ℂ c.Alg := ann_last_mem hc2
  have ha := NonAssocAlgebra.mem_annihilator_iff.mp he2_ann
  set α := c (0, 0, 2); set β := c (0, 1, 2); set γ := c (1, 0, 2); set δ := c (1, 1, 2)
  let v1 : c.Alg := e1 + α • e2
  have hq' (i j k : Fin 2) : c (i.castSucc, j.castSucc, k.castSucc) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0 := (hcq i j k).trans (L2s_01_apply i j k)
  have hmul_c (i j : Fin 2) : c.basisElem i.castSucc * c.basisElem j.castSucc =
      (if i = 0 ∧ j = 0 then e1 else 0) + c (i.castSucc, j.castSucc, 2) • e2 := by
    ext k
    have hval (m : Fin 3) : (c.basisElem i.castSucc * c.basisElem j.castSucc).val m =
        c (i.castSucc, j.castSucc, m) := by
      rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three]
      simp only [Fin.isValue, AlgStruct.basisElem_val]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [Fin.castSucc_zero, Fin.castSucc_one]
    rw [hval]; fin_cases k
    · change c (i.castSucc, j.castSucc, (0 : Fin 2).castSucc) = _
      rw [hq']; fin_cases i <;> fin_cases j <;> simp [e1, e2]
    · change c (i.castSucc, j.castSucc, (1 : Fin 2).castSucc) = _
      rw [hq']; fin_cases i <;> fin_cases j <;> simp [e1, e2]
    · fin_cases i <;> fin_cases j <;> simp [e1, e2]
  have h00 : e0 * e0 = v1 := by simpa [e0, v1, α] using hmul_c 0 0
  have h01 : e0 * v1 = β • e2 := by
    change e0 * (e1 + α • e2) = _; rw [mul_add, mul_smul_comm, (ha e0).2, smul_zero, add_zero]
    simpa [e0, e1, β] using hmul_c 0 1
  have h10 : v1 * e0 = γ • e2 := by
    change (e1 + α • e2) * e0 = _; rw [add_mul, smul_mul_assoc, (ha e0).1, smul_zero, add_zero]
    simpa [e0, e1, γ] using hmul_c 1 0
  have h11 : v1 * v1 = δ • e2 := by
    change (e1 + α • e2) * (e1 + α • e2) = _
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (ha _).1, (ha _).2, smul_zero, add_zero,
      add_zero]; simpa [e1, δ] using hmul_c 1 1
  have hδ : δ = 0 := by
    have hass : (e0 * v1) * e0 - e0 * (v1 * e0) = (v1 * e0) * e0 - v1 * (e0 * e0) :=
      LinearMap.BilinAlg.ext (hls e0.val v1.val e0.val)
    rw [h01, h10, h00, h11, smul_mul_assoc, (ha e0).1, smul_zero, mul_smul_comm, (ha e0).2,
      smul_zero, smul_mul_assoc, (ha e0).1, smul_zero, sub_self, zero_sub] at hass
    simpa [e2] using congrArg (fun x : c.Alg ↦ x.val 2) hass
  rw [hδ, zero_smul] at h11
  have hβγ : β ≠ 0 ∨ γ ≠ 0 := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hβ0, hγ0⟩
    rw [hβ0, zero_smul] at h01; rw [hγ0, zero_smul] at h10
    have hv1_ann : v1 ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
      rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
      have hy : y = y.val 0 • e0 + y.val 1 • e1 + y.val 2 • e2 := by
        ext k; fin_cases k <;> simp [e0, e1, e2]
      have hv1e1 : v1 * e1 = 0 ∧ e1 * v1 = 0 := by
        rw [show e1 = v1 - α • e2 by simp [v1]]
        exact ⟨by simp [mul_sub, h11, mul_smul_comm, (ha v1).2],
          by simp [sub_mul, h11, smul_mul_assoc, (ha v1).1]⟩
      have hvy : v1 * y = y.val 0 • (v1 * e0) + y.val 1 • (v1 * e1) + y.val 2 • (v1 * e2) := by
        conv_lhs => rw [hy]
        simp only [mul_add, mul_smul_comm, add_assoc]
      have hyv : y * v1 = y.val 0 • (e0 * v1) + y.val 1 • (e1 * v1) + y.val 2 • (e2 * v1) := by
        conv_lhs => rw [hy]
        simp only [add_mul, smul_mul_assoc, add_assoc]
      simp [hvy, hyv, h01, h10, hv1e1.1, hv1e1.2, (ha v1).1, (ha v1).2]
    let f : Fin 2 → c.Alg := fun i ↦ if i = 0 then v1 else e2
    have hle : Submodule.span ℂ (Set.range f) ≤ NonAssocAlgebra.annihilator ℂ c.Alg :=
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by rw [← hi]; fin_cases i <;> assumption
    have hli2 : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h1c : g 0 = 0 := by
        simpa [f, Fin.sum_univ_two, v1, e1, e2] using congrArg (fun x : c.Alg ↦ x.val 1) hg
      have h2c : g 0 * α + g 1 = 0 := by
        simpa [f, Fin.sum_univ_two, v1, e1, e2] using congrArg (fun x : c.Alg ↦ x.val 2) hg
      have hg1 : g 1 = 0 := by rw [h1c, zero_mul, zero_add] at h2c; exact h2c
      intro i; fin_cases i <;> assumption
    have hfr := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli2, Fintype.card_fin, hann1] at hfr; omega
  have hli_fun (u : ℂ) (hu : u ≠ 0) :
      LinearIndependent ℂ (fun i : Fin 3 ↦ match i with | 0 => e0 | 1 => v1 | 2 => u • e2) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0c : g 0 = 0 := by
      simpa [Fin.sum_univ_three, e0, e1, e2, v1] using congrArg (fun x : c.Alg ↦ x.val 0) hg
    have h1c : g 1 = 0 := by
      simpa [Fin.sum_univ_three, e0, e1, e2, v1] using congrArg (fun x : c.Alg ↦ x.val 1) hg
    have h2c : g 1 * α + g 2 * u = 0 := by
      simpa [Fin.sum_univ_three, e0, e1, e2, v1] using congrArg (fun x : c.Alg ↦ x.val 2) hg
    have hg2 : g 2 = 0 := (mul_eq_zero.mp (by linear_combination h2c - α * h1c)).resolve_right hu
    intro i; fin_cases i <;> assumption
  by_cases hβ0 : β = 0
  · have hγ0 : γ ≠ 0 := hβγ.resolve_left (not_not.mpr hβ0)
    rw [hβ0, zero_smul] at h01
    let b := basisOfLinearIndependentOfCardEqFinrank (hli_fun γ hγ0)
      (by rw [finrank_algStruct_alg c, Fintype.card_fin])
    have hb0 : b 0 = e0 := by simp [b]
    have hb1 : b 1 = v1 := by simp [b]
    have hb2 : b 2 = γ • e2 := by simp [b]
    left; refine fin3_mul_eq ?_ ?_ ?_ ?_
      (fun y ↦ ⟨by rw [hb2, smul_mul_assoc, (ha y).1, smul_zero],
        by rw [hb2, mul_smul_comm, (ha y).2, smul_zero]⟩)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp)
    · rw [hb0, h00]; simp [hb1]
    · rw [hb0, hb1, h01]; simp
    · rw [hb0, hb1, h10]; simp [hb2]
    · rw [hb1, h11]; simp
  · let b := basisOfLinearIndependentOfCardEqFinrank (hli_fun β hβ0)
      (by rw [finrank_algStruct_alg c, Fintype.card_fin])
    have hb0 : b 0 = e0 := by simp [b]
    have hb1 : b 1 = v1 := by simp [b]
    have hb2 : b 2 = β • e2 := by simp [b]
    right; refine ⟨γ / β, fin3_mul_eq ?_ ?_ ?_ ?_
      (fun y ↦ ⟨by rw [hb2, smul_mul_assoc, (ha y).1, smul_zero],
        by rw [hb2, mul_smul_comm, (ha y).2, smul_zero]⟩)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp)⟩
    · rw [hb0, h00]; simp [hb1]
    · rw [hb0, hb1, h01]; simp [hb2]
    · rw [hb0, hb1, h10]; simp [hb2, smul_smul, div_mul_cancel₀ _ hβ0]
    · rw [hb1, h11]; simp

private lemma dim3_ann1_classification {c : AlgStruct ℂ 3}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 3)
    (hann1 : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1) :
    Isomorphic c L3s_02 ∨ Isomorphic c L3s_03 ∨ (∃ lam : ℂ, Isomorphic c (L3s_04 lam)) ∨
      Isomorphic c L3s_05 ∨ (∃ lam : ℂ, Isomorphic c (L3s_06 lam)) := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have hne_bot : NonAssocAlgebra.annihilator ℂ c.Alg ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hann1; omega
  obtain ⟨e2, he2_ann, he2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨u0, hu0⟩ := exists_not_mem_of_finrank_lt (NonAssocAlgebra.annihilator ℂ c.Alg) (by omega)
  let S1 := NonAssocAlgebra.annihilator ℂ c.Alg ⊔ Submodule.span ℂ ({u0} : Set c.Alg)
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ hu0 (h0 ▸ (NonAssocAlgebra.annihilator ℂ c.Alg).zero_mem)
  have hinf : NonAssocAlgebra.annihilator ℂ c.Alg ⊓ Submodule.span ℂ ({u0} : Set c.Alg) = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxA, hxS⟩; rcases Submodule.mem_span_singleton.mp hxS with ⟨r, rfl⟩
    by_cases hr : r = 0
    · simp [hr]
    · exfalso; exact hu0 ((inv_smul_smul₀ hr u0) ▸ Submodule.smul_mem _ r⁻¹ hxA)
  have hfinS1 : Module.finrank ℂ S1 = 2 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (NonAssocAlgebra.annihilator ℂ c.Alg) (Submodule.span ℂ ({u0} : Set c.Alg))
    rw [hann1, finrank_span_singleton hu0_ne, hinf, finrank_bot, add_zero] at hadd; exact hadd
  obtain ⟨u1, hu1⟩ := exists_not_mem_of_finrank_lt S1 (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank
    (li3_of_not_mem (S₀ := NonAssocAlgebra.annihilator ℂ c.Alg) (S₁ := S1)
      he2_ann he2_ne hu0 le_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl)) hu1)
    (by rw [finrank_algStruct_alg c, Fintype.card_fin])
  let c' : AlgStruct ℂ 3 := fun p ↦ b.equivFun (b p.1 * b p.2.1) p.2.2
  have hiso_cc' : Isomorphic c c' := isomorphic_of_basis_mul b fun i j ↦
    (b.sum_equivFun (b i * b j)).symm
  have hc'2 : ∀ i k : Fin 3, c' (2, i, k) = 0 ∧ c' (i, 2, k) = 0 := fun i k ↦ by
    have hb2 : b 2 = e2 := by simp [b]
    have ha := NonAssocAlgebra.mem_annihilator_iff.mp he2_ann (b i)
    simp [c', hb2, ha.1, ha.2]
  let q : AlgStruct ℂ 2 := fun p ↦ c' (p.1.castSucc, p.2.1.castSucc, p.2.2.castSucc)
  let π : c'.Alg →ₙₐ[ℂ] q.Alg :=
    { toFun := fun x ↦ LinearMap.toBilinAlg q.toBilinMap fun i ↦ x.val i.castSucc
      map_zero' := by ext i; rfl, map_add' := fun _ _ ↦ by ext i; rfl,
      map_smul' := fun _ _ ↦ by ext i; rfl,
      map_mul' := fun x y ↦ by
        ext k; simp only [LinearMap.BilinAlg.mul_val, LinearMap.toBilinAlg_val,
          AlgStruct.toBilinMap_apply, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [(hc'2 0 k.castSucc).1, (hc'2 1 k.castSucc).1, (hc'2 2 k.castSucc).1,
          (hc'2 0 k.castSucc).2, (hc'2 1 k.castSucc).2, q] }
  let πL : c'.Alg →ₗ[ℂ] q.Alg := { toFun := π, map_add' := map_add π, map_smul' := map_smul π }
  have hπ_surj : Function.Surjective π := fun y ↦
    ⟨LinearMap.toBilinAlg c'.toBilinMap ![y.val 0, y.val 1, 0], by ext i; fin_cases i <;> rfl⟩
  have hcc'_var : c' ∈ nilpotentLeftSymmVariety ℂ 3 := by
    rcases hiso_cc' with ⟨g, hg⟩; rw [← hg]; exact (isInvariant_nilpotentLeftSymmVariety g c).mpr hc
  obtain ⟨hc'_ls, hc'_nil⟩ := mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hcc'_var
  have hq_ls : LinearMap.IsLeftSymmetric q.toBilinMap := fun u v w ↦ by
    obtain ⟨x, hx⟩ := hπ_surj (LinearMap.toBilinAlg q.toBilinMap u)
    obtain ⟨y, hy⟩ := hπ_surj (LinearMap.toBilinAlg q.toBilinMap v)
    obtain ⟨z, hz⟩ := hπ_surj (LinearMap.toBilinAlg q.toBilinMap w)
    have hlsa : (x * y) * z - x * (y * z) = (y * x) * z - y * (x * z) :=
      LinearMap.BilinAlg.ext (hc'_ls x.val y.val z.val)
    have hmap := congrArg (fun t ↦ (π t).val) hlsa
    simp only [map_sub, map_mul, hx, hy, hz] at hmap; exact hmap
  have hq_nil : NonAssocAlg.lowerCentralSubmodule ℂ q.Alg 2 = ⊥ := by
    have hmap_le : ∀ k : ℕ, (NonAssocAlg.lowerCentralSubmodule ℂ c'.Alg k).map πL =
        NonAssocAlg.lowerCentralSubmodule ℂ q.Alg k := fun k ↦ by
      induction k with
      | zero => rw [NonAssocAlg.lowerCentralSubmodule_zero, NonAssocAlg.lowerCentralSubmodule_zero,
          Submodule.map_top, LinearMap.range_eq_top]; exact hπ_surj
      | succ k ih =>
        have hmul_map (I J : Submodule ℂ c'.Alg) : (NonAssocAlg.mulSubmodule ℂ I J).map πL =
            NonAssocAlg.mulSubmodule ℂ (I.map πL) (J.map πL) := by
          rw [NonAssocAlg.mulSubmodule_def, NonAssocAlg.mulSubmodule_def, Submodule.map_span]
          congr 1; ext b; simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
          refine ⟨by
            rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
            exact ⟨πL x, ⟨x, hx, rfl⟩, πL y, ⟨y, hy, rfl⟩, map_mul π x y⟩, by
            rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, map_mul π x y⟩⟩
        rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_succ,
          Submodule.map_sup, hmul_map, hmul_map, ih, Submodule.map_top,
          LinearMap.range_eq_top.mpr hπ_surj]
    have hq3 : NonAssocAlg.lowerCentralSubmodule ℂ q.Alg 3 = ⊥ := by
      rw [← hmap_le 3, hc'_nil, Submodule.map_bot]
    let _ : Module.Finite ℂ q.Alg := Module.Finite.of_basis q.basis
    simpa [finrank_algStruct_alg q] using
      NonAssocAlg.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot.mp ⟨3, hq3⟩
  have hstep : ∀ {q₀ : AlgStruct ℂ 2}, Isomorphic q q₀ →
      ∃ c'' : AlgStruct ℂ 3, Isomorphic c c'' ∧
        LinearMap.IsLeftSymmetric c''.toBilinMap ∧
        Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c''.Alg) = 1 ∧
        (∀ i k : Fin 3, c'' (2, i, k) = 0 ∧ c'' (i, 2, k) = 0) ∧
        (∀ i j k : Fin 2, c'' (i.castSucc, j.castSucc, k.castSucc) = q₀ (i, j, k)) := by
    rintro q₀ ⟨g, rfl⟩
    let g3 := blockGL g; let c'' := conjAction g3 c'
    have hiso_cc'' : Isomorphic c c'' := hiso_cc'.trans ⟨g3, rfl⟩
    rcases isomorphic_iff_nonempty_algEquiv.mp hiso_cc'' with ⟨e⟩
    have hc''_var : c'' ∈ nilpotentLeftSymmVariety ℂ 3 :=
      (isInvariant_nilpotentLeftSymmVariety g3 c').mpr hcc'_var
    have hann'' : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c''.Alg) = 1 := by
      rw [← NonAssocAlgebra.annihilator_map e,
        LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e) _, hann1]
    have hc''2 : ∀ i k : Fin 3, c'' (2, i, k) = 0 ∧ c'' (i, 2, k) = 0 := fun i k ↦ by
      have hg3i (a : Fin 3) : (g3⁻¹).val a 2 = if a = 2 then 1 else 0 := by
        change blockMat (g⁻¹).val a 2 = _; fin_cases a <;> simp [blockMat]
      refine ⟨?_, ?_⟩ <;> simp only [c'', conjAction_apply, hg3i]
      · simp [Fin.sum_univ_three, (hc'2 _ _).1]
      · simp [Fin.sum_univ_three, (hc'2 _ _).2]
    have hc''q : ∀ i j k : Fin 2, c'' (i.castSucc, j.castSucc, k.castSucc) =
        conjAction g q (i, j, k) := fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [c'', g3, blockGL, blockMat, conjAction_apply, Fin.sum_univ_three, Fin.sum_univ_two, q]
    exact ⟨c'', hiso_cc'', (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc''_var).1,
      hann'', hc''2, hc''q⟩
  rcases dim2_nilpotent_lsa_classification
      (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mpr ⟨hq_ls, hq_nil⟩) with hq0 | hq1
  · rcases hstep hq0 with ⟨c'', hiso, _, hann'', hc''2, hc''q⟩
    rcases dim3_ann1_quot_zero hann'' hc''2 hc''q with h2 | h3 | ⟨lam, h4⟩
    · exact Or.inl (hiso.trans h2)
    · exact Or.inr (Or.inl (hiso.trans h3))
    · exact Or.inr (Or.inr (Or.inl ⟨lam, hiso.trans h4⟩))
  · rcases hstep hq1 with ⟨c'', hiso, hc''_ls, hann'', hc''2, hc''q⟩
    rcases dim3_ann1_quot_L2s_01 hc''_ls hann'' hc''2 hc''q with h5 | ⟨lam, h6⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hiso.trans h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lam, hiso.trans h6⟩)))

/-- **Unconditional 3D nilpotent LSA classification**: every 3-dimensional complex nilpotent
left-symmetric algebra is isomorphic to `0`, `L3s_01`, `L3s_02`, `L3s_03`, `L3s_04 lam`,
`L3s_05`, or `L3s_06 lam`. -/
theorem dim3_nilpotent_lsa_classification {c : AlgStruct ℂ 3}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 3) :
    Isomorphic c 0 ∨ Isomorphic c L3s_01 ∨ Isomorphic c L3s_02 ∨ Isomorphic c L3s_03 ∨
      (∃ lam : ℂ, Isomorphic c (L3s_04 lam)) ∨ Isomorphic c L3s_05 ∨
      (∃ lam : ℂ, Isomorphic c (L3s_06 lam)) := by
  have hnil := (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc).2
  obtain ⟨hpos, hle⟩ := annihilator_finrank_pos_le (c := c) (by omega) hnil
  rcases (show Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 3 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 2 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1 by omega) with hd3 | hd2 | hd1
  · rw [eq_zero_of_annihilator_finrank_eq hd3]; exact Or.inl (Isomorphic.refl 0)
  · exact Or.inr (Or.inl (dim3_ann2_iso_L3s_01 hnil hd2))
  · exact Or.inr (Or.inr (dim3_ann1_classification hc hd1))

/-- Every complex nilpotent left-symmetric algebra of dimension `1, 2, 3` is Novikov. -/
theorem nilpotentLeftSymmVariety_eq_nilpotentNovikovVariety_le_three :
    nilpotentLeftSymmVariety ℂ 1 = nilpotentNovikovVariety ℂ 1 ∧
      nilpotentLeftSymmVariety ℂ 2 = nilpotentNovikovVariety ℂ 2 ∧
      nilpotentLeftSymmVariety ℂ 3 = nilpotentNovikovVariety ℂ 3 := by
  have hcl : ∀ {n : ℕ} {c d : AlgStruct ℂ n}, Isomorphic c d →
      d ∈ nilpotentNovikovVariety ℂ n → c ∈ nilpotentNovikovVariety ℂ n := fun ⟨g, hg⟩ hd ↦ by
    rw [← hg, isInvariant_nilpotentNovikovVariety] at hd; exact hd
  refine ⟨Set.Subset.antisymm (fun c hc ↦ ?_)
      nilpotentNovikovVariety_subset_nilpotentLeftSymmVariety,
    Set.Subset.antisymm (fun c hc ↦ ?_)
      nilpotentNovikovVariety_subset_nilpotentLeftSymmVariety,
    Set.Subset.antisymm (fun c hc ↦ ?_)
      nilpotentNovikovVariety_subset_nilpotentLeftSymmVariety⟩
  · rw [dim1_nilpotent_lsa_classification hc]; exact zero_mem_nilpotentNovikovVariety
  · rcases dim2_nilpotent_lsa_classification hc with h0 | h1
    · exact hcl h0 zero_mem_nilpotentNovikovVariety
    · exact hcl h1 L2s_01_mem_nilpotentNovikovVariety
  · rcases dim3_nilpotent_lsa_classification hc with h0 | h1 | h2 | h3 | ⟨l, h4⟩ | h5 | ⟨l, h6⟩
    · exact hcl h0 zero_mem_nilpotentNovikovVariety
    · exact hcl h1 L3s_01_mem_nilpotentNovikovVariety
    · exact hcl h2 L3s_02_mem_nilpotentNovikovVariety
    · exact hcl h3 L3s_03_mem_nilpotentNovikovVariety
    · exact hcl h4 (L3s_04_mem_nilpotentNovikovVariety l)
    · exact hcl h5 L3s_05_mem_nilpotentNovikovVariety
    · exact hcl h6 (L3s_06_mem_nilpotentNovikovVariety l)

end Classification

end

end Papers.arxiv_2106_00336
