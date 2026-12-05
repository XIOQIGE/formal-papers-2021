module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2112_15063.ResonantExponentialDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Resonant Intervals, Minimal Complete Friendly Decompositions, and Formulas for `Φ_k`

Formalization of §2.4 Step 3 of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`),
proved under standard Lean axioms:
- Linear resonance forms `phiForm` (`φ_K`), integer lattice points `IsLatticePoint` (`2π i ℤ^k`),
  and non-resonant vanishing (`PhiFunc_eq_zero_of_rho_ne_zero`).
- Resonance sets `resonanceSet` (`\mathcal{K}_ξ`), generation `IsResonanceGeneratedBy`,
  intervals `intervalFinset` / `IsInterval`, and friendly collections `IsFriendly`.
- Resonant intervals `resIntervalFinset` (`\mathcal{I}`), minimal resonant interval set
  `minimalIntervalSet` (`\mathcal{J}`) with existence, uniqueness, and canonical partition into
  complete friendly chains `chainIntervalFinset`.
- Analytic quotient `expSlope` (`\mathbf{e}(x)`), friendly denominator `friendlyDenom` and
  reciprocal `friendlyN` (`N(x)`), Proposition 2.2 (`PhiFunc_eq_iteratedDeriv_of_friendly`), and
  Proposition 2.3 (`PhiFunc_eq_sum_iteratedDeriv`).
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Resonance Linear Forms `φ_K`, Lattice Points, and Non-Resonant Vanishing -/

/-- Linear form `φ_K(ξ) = ∑_{j ∈ K} ξ_j` on `ℂ^k`. -/
def phiForm {k : ℕ} (K : Finset (Fin k)) : (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun ξ := ∑ j ∈ K, ξ j
  map_add' ξ η := by simp [Finset.sum_add_distrib]
  map_smul' c ξ := by simp [Finset.mul_sum]

/-- Definitional equation for `phiForm`. -/
theorem phiForm_def {k : ℕ} (K : Finset (Fin k)) (ξ : Fin k → ℂ) :
    phiForm K ξ = ∑ j ∈ K, ξ j := by rfl

/-- Evaluation formula for `phiForm`. -/
@[simp, grind =]
theorem phiForm_apply {k : ℕ} (K : Finset (Fin k)) (ξ : Fin k → ℂ) :
    phiForm K ξ = ∑ j ∈ K, ξ j := by rfl

/-- The empty subset produces the zero linear form. -/
@[simp]
theorem phiForm_empty {k : ℕ} : phiForm (∅ : Finset (Fin k)) = 0 := by ext ξ; simp

/-- Evaluation of `phiForm K` on the `j`-th standard basis vector `Pi.single j 1`. -/
theorem phiForm_single {k : ℕ} (K : Finset (Fin k)) (j : Fin k) :
    phiForm K (Pi.single j (1 : ℂ)) = if j ∈ K then 1 else 0 := by
  classical
  rw [phiForm_apply]
  by_cases hj : j ∈ K
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), ← Finset.add_sum_erase _ _ hj,
      Pi.single_eq_same, Finset.sum_eq_zero fun i hi ↦
        Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi) _, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact hj hi) _

/-- Predicate `ξ ∈ (2π i ℤ)^k`: every coordinate `ξ j` is an integer multiple of `2π i`. -/
def IsLatticePoint {k : ℕ} (ξ : Fin k → ℂ) : Prop :=
  ∀ j : Fin k, ∃ n : ℤ, ξ j = (n : ℂ) * (2 * Real.pi * Complex.I)

/-- Definitional equation for `IsLatticePoint`. -/
theorem isLatticePoint_def {k : ℕ} (ξ : Fin k → ℂ) :
    IsLatticePoint ξ = (∀ j : Fin k, ∃ n : ℤ, ξ j = (n : ℂ) * (2 * Real.pi * Complex.I)) := by
  rfl

/-- Characterization of `IsLatticePoint`. -/
@[simp, grind =]
theorem isLatticePoint_iff {k : ℕ} {ξ : Fin k → ℂ} :
    IsLatticePoint ξ ↔ ∀ j : Fin k, ∃ n : ℤ, ξ j = (n : ℂ) * (2 * Real.pi * Complex.I) := by
  exact Iff.rfl

/-- Eigenvalue tuples `(λ_{β^{(1)}}, …, λ_{β^{(k)}})` belong to the lattice `(2π i ℤ)^k`. -/
theorem isLatticePoint_eigenvalue {k : ℕ} (b : Fin k → ℕ × ℕ) :
    IsLatticePoint fun j ↦ eigenvalue (b j) := fun j ↦ by
  refine ⟨((b j).1 : ℤ) - ((b j).2 : ℤ), ?_⟩
  dsimp only; rw [eigenvalue_apply]; push_cast; ring

private lemma exp_sum_eq_one_of_isLatticePoint {k : ℕ} {ξ : Fin k → ℂ} (hξ : IsLatticePoint ξ)
    (K : Finset (Fin k)) : Complex.exp (∑ j ∈ K, ξ j) = 1 := by
  choose n hn using hξ
  have hsum : (∑ j ∈ K, ξ j) = (((∑ j ∈ K, n j : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    simp_rw [hn, ← Finset.sum_mul]; push_cast; rfl
  rw [hsum, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- For `ξ ∈ (2π i ℤ)^k`, `exp (φ_K(ξ)) = 1` for every subset `K ⊆ Fin k`. -/
theorem exp_phiForm_eq_one_of_isLatticePoint {k : ℕ} {ξ : Fin k → ℂ} (hξ : IsLatticePoint ξ)
    (K : Finset (Fin k)) : Complex.exp (phiForm K ξ) = 1 := by
  rw [phiForm_apply]; exact exp_sum_eq_one_of_isLatticePoint hξ K

/-- For `ξ ∈ (2π i ℤ)^k`, every suffix sum satisfies `exp (S_r) = 1`. -/
theorem exp_suffixSum_eq_one_of_isLatticePoint {k : ℕ} {ξ : Fin k → ℂ} (hξ : IsLatticePoint ξ)
    (r : Fin (k + 1)) : Complex.exp (suffixSum ξ r) = 1 := by
  rw [suffixSum_def]; exact exp_sum_eq_one_of_isLatticePoint hξ _

/-- **Non-resonant vanishing**: if `ξ ∈ (2π i ℤ)^k` (`1 ≤ k`) and all denominators
`ρ^-_{1, l-1, 0} ρ^+_{l, k, 0}` (`1 ≤ l ≤ k`) are nonzero, then `Φ_k(ξ) = 0`. -/
theorem PhiFunc_eq_zero_of_rho_ne_zero {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℂ}
    (hξ : IsLatticePoint ξ)
    (hden : ∀ l ∈ Finset.Icc 1 k, rhoMinus ξ 1 (l - 1) 0 * rhoPlus ξ l k 0 ≠ 0) :
    PhiFunc ξ = 0 := by
  rw [PhiFunc_eq_sum_div hk ξ hden]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [exp_sum_eq_one_of_isLatticePoint hξ, sub_self, zero_div]

/-- Forward polynomial `ρ^+_{m, n, ε}(ξ)` factored as a product of `ε + φ_K(ξ)` over prefix
intervals `K = [m, r]`. -/
theorem rhoPlus_eq_prod_phiForm {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) :
    rhoPlus ξ m n ε =
      ∏ r ∈ Finset.Icc m n,
        (ε + phiForm (Finset.univ.filter fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ r) ξ) := by
  simp [rhoPlus_def]

/-- Backward signed polynomial `ρ^-_{m, n, ε}(ξ)` factored as a signed product of `ε + φ_K(ξ)` over
suffix intervals `K = [r, n]`. -/
theorem rhoMinus_eq_prod_phiForm {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) :
    rhoMinus ξ m n ε =
      if n < m then 1
      else (-1 : ℂ) ^ (n - m + 1) *
        ∏ r ∈ Finset.Icc m n,
          (ε + phiForm (Finset.univ.filter fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ n) ξ) := by
  simp [rhoMinus_def]

/-! ### 2. Resonance Sets, Generation, Intervals, and Friendly Collections -/

/-- Set of resonances `\mathcal{K}_ξ = {K ⊆ Fin k | φ_K(ξ) = 0}`. -/
noncomputable def resonanceSet {k : ℕ} (ξ : Fin k → ℂ) : Finset (Finset (Fin k)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun K : Finset (Fin k) ↦ phiForm K ξ = 0

/-- Definitional equation for `resonanceSet`. -/
theorem resonanceSet_def {k : ℕ} (ξ : Fin k → ℂ) :
    resonanceSet ξ =
      let _ := Classical.propDecidable
      Finset.univ.filter fun K : Finset (Fin k) ↦ phiForm K ξ = 0 := by rfl

/-- Membership characterization for `resonanceSet`. -/
@[simp, grind =]
theorem mem_resonanceSet_iff {k : ℕ} {ξ : Fin k → ℂ} {K : Finset (Fin k)} :
    K ∈ resonanceSet ξ ↔ phiForm K ξ = 0 := by
  classical
  simp [resonanceSet_def]

/-- The empty subset always belongs to `resonanceSet ξ`. -/
theorem empty_mem_resonanceSet {k : ℕ} (ξ : Fin k → ℂ) :
    (∅ : Finset (Fin k)) ∈ resonanceSet ξ := by simp

/-- Predicate that `\mathcal{K}_ξ` is generated by `G : Fin m → Finset (Fin k)`: every `G s`
lies in `\mathcal{K}_ξ`, the forms `φ_{G s}` are linearly independent, and every `K ∈ \mathcal{K}_ξ`
has `φ_K` in `span_ℂ {φ_{G s}}`. -/
def IsResonanceGeneratedBy {k m : ℕ} (ξ : Fin k → ℂ) (G : Fin m → Finset (Fin k)) : Prop :=
  (∀ s : Fin m, G s ∈ resonanceSet ξ) ∧
  LinearIndependent ℂ (fun s : Fin m ↦ phiForm (G s)) ∧
  ∀ K ∈ resonanceSet ξ, phiForm K ∈ Submodule.span ℂ (Set.range fun s : Fin m ↦ phiForm (G s))

/-- Definitional equation for `IsResonanceGeneratedBy`. -/
theorem isResonanceGeneratedBy_def {k m : ℕ} (ξ : Fin k → ℂ) (G : Fin m → Finset (Fin k)) :
    IsResonanceGeneratedBy ξ G =
      ((∀ s : Fin m, G s ∈ resonanceSet ξ) ∧
       LinearIndependent ℂ (fun s : Fin m ↦ phiForm (G s)) ∧
       ∀ K ∈ resonanceSet ξ,
         phiForm K ∈ Submodule.span ℂ (Set.range fun s : Fin m ↦ phiForm (G s))) := by rfl

/-- Characterization of `IsResonanceGeneratedBy`. -/
@[simp, grind =]
theorem isResonanceGeneratedBy_iff {k m : ℕ} {ξ : Fin k → ℂ} {G : Fin m → Finset (Fin k)} :
    IsResonanceGeneratedBy ξ G ↔
      (∀ s : Fin m, G s ∈ resonanceSet ξ) ∧
      LinearIndependent ℂ (fun s : Fin m ↦ phiForm (G s)) ∧
      ∀ K ∈ resonanceSet ξ,
        phiForm K ∈ Submodule.span ℂ (Set.range fun s : Fin m ↦ phiForm (G s)) := by exact Iff.rfl

/-- Equivalence between the span formulation of `IsResonanceGeneratedBy` and the linear-dependence
condition `¬ LinearIndependent ℂ (Fin.cons (phiForm K) (fun s ↦ phiForm (G s)))`. -/
theorem isResonanceGeneratedBy_iff_not_linearIndependent {k m : ℕ} (ξ : Fin k → ℂ)
    (G : Fin m → Finset (Fin k)) :
    IsResonanceGeneratedBy ξ G ↔
      (∀ s : Fin m, G s ∈ resonanceSet ξ) ∧
      LinearIndependent ℂ (fun s : Fin m ↦ phiForm (G s)) ∧
      ∀ K ∈ resonanceSet ξ,
        ¬ LinearIndependent ℂ (Fin.cons (phiForm K) (fun s : Fin m ↦ phiForm (G s))) := by
  rw [isResonanceGeneratedBy_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hli ↦ forall₂_congr fun K _ ↦ ?_
  let f : Fin m → (Fin k → ℂ) →ₗ[ℂ] ℂ := fun s ↦ phiForm (G s)
  let w : (Fin k → ℂ) →ₗ[ℂ] ℂ := phiForm K
  constructor
  · intro hw hcons
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    let g : Fin (m + 1) → ℂ := Fin.cons (-1 : ℂ) c
    let F : Fin (m + 1) → (Fin k → ℂ) →ₗ[ℂ] ℂ := Fin.cons w f
    have hzero : ∑ i : Fin (m + 1), g i • F i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [g, F, Fin.cons_zero, Fin.cons_succ, neg_one_smul]
      dsimp only [f, w]; rw [hc, neg_add_cancel]
    simpa [g] using Fintype.linearIndependent_iff.mp hcons g hzero 0
  · intro hnot
    rw [Fintype.linearIndependent_iff] at hnot hli; push Not at hnot
    obtain ⟨g, hsum, i, hi⟩ := hnot
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hsum; simp only [Fin.cons_succ] at hsum
    have hg0 : g 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hsum
      exact Fin.cases (motive := fun x ↦ g x ≠ 0 → False) (fun h ↦ h h0)
        (fun s hs ↦ hs (hli (fun t ↦ g t.succ) hsum s)) i hi
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun s ↦ -(g 0)⁻¹ * g s.succ, ?_⟩
    have hneg : ∑ s : Fin m, g s.succ • f s = -(g 0 • w) := eq_neg_of_add_eq_zero_right hsum
    calc ∑ s : Fin m, (-(g 0)⁻¹ * g s.succ) • f s
        = (-(g 0)⁻¹) • ∑ s : Fin m, g s.succ • f s := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]
      _ = ((g 0)⁻¹ * g 0) • w := by rw [hneg, smul_neg, neg_smul, neg_neg, smul_smul]
      _ = w := by rw [inv_mul_cancel₀ hg0, one_smul]

/-- 1-indexed interval subset `I(a, b) = {j ∈ Fin k | a ≤ j + 1 ≤ b}`. -/
def intervalFinset (k a b : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b

/-- Definitional equation for `intervalFinset`. -/
theorem intervalFinset_def (k a b : ℕ) :
    intervalFinset k a b = Finset.univ.filter fun j : Fin k ↦ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b := by
  rfl

/-- Membership characterization for `intervalFinset`. -/
@[simp, grind =]
theorem mem_intervalFinset_iff {k a b : ℕ} {j : Fin k} :
    j ∈ intervalFinset k a b ↔ a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b := by
  simp [intervalFinset_def]

/-- Nonemptiness of `intervalFinset k a b` when `1 ≤ a ≤ b ≤ k`. -/
theorem intervalFinset_nonempty {k a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k) :
    (intervalFinset k a b).Nonempty :=
  ⟨⟨a - 1, by lia⟩, mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩⟩

/-- Injectivity of `intervalFinset k` on valid intervals `1 ≤ a ≤ b ≤ k`. -/
theorem intervalFinset_inj {k a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ k)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ k)
    (heq : intervalFinset k a₁ b₁ = intervalFinset k a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 := mem_intervalFinset_iff.mp
    (heq ▸ (mem_intervalFinset_iff (j := (⟨a₁ - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩)
  have ha2 := mem_intervalFinset_iff.mp
    (heq.symm ▸ (mem_intervalFinset_iff (j := (⟨a₂ - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩)
  have hb1 := mem_intervalFinset_iff.mp
    (heq ▸ (mem_intervalFinset_iff (j := (⟨b₁ - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩)
  have hb2 := mem_intervalFinset_iff.mp
    (heq.symm ▸ (mem_intervalFinset_iff (j := (⟨b₂ - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩)
  constructor <;> lia

/-- Telescoping formula `φ_{I(a, b)}(ξ) = S_{a-1} - S_b` for `1 ≤ a ≤ b ≤ k`. -/
theorem phiForm_intervalFinset {k a b : ℕ} (ξ : Fin k → ℂ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ k) :
    phiForm (intervalFinset k a b) ξ =
      suffixSum ξ ⟨a - 1, by lia⟩ - suffixSum ξ ⟨b, by lia⟩ := by
  have hpart : Finset.univ.filter (fun j : Fin k ↦ a - 1 ≤ j.1) =
      intervalFinset k a b ∪ Finset.univ.filter (fun j : Fin k ↦ b ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_intervalFinset_iff]; lia
  have hdisj : Disjoint (intervalFinset k a b) (Finset.univ.filter fun j : Fin k ↦ b ≤ j.1) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [mem_intervalFinset_iff] at hj1; rw [Finset.mem_filter] at hj2; lia
  have hsum : suffixSum ξ ⟨a - 1, by lia⟩ =
      phiForm (intervalFinset k a b) ξ + suffixSum ξ ⟨b, by lia⟩ := by
    rw [suffixSum_def, hpart, Finset.sum_union hdisj, phiForm_apply, suffixSum_def]
  exact eq_sub_of_add_eq hsum.symm

/-- Predicate that `K ⊆ Fin k` is a nonempty interval `intervalFinset k a b` with `1 ≤ a ≤ b ≤ k`.
-/
def IsInterval (k : ℕ) (K : Finset (Fin k)) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧ K = intervalFinset k a b

/-- Definitional equation for `IsInterval`. -/
theorem isInterval_def (k : ℕ) (K : Finset (Fin k)) :
    IsInterval k K = ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧ K = intervalFinset k a b := by rfl

/-- Characterization of `IsInterval`. -/
@[simp, grind =]
theorem isInterval_iff {k : ℕ} {K : Finset (Fin k)} :
    IsInterval k K ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧ K = intervalFinset k a b := by
  exact Iff.rfl

/-- Predicate that `m` intervals `[kMinus s, kPlus s]` form a friendly collection: `1 ≤ m`,
`1 ≤ kMinus s ≤ kPlus s ≤ k`, and `kMinus (s + 1) = kPlus s + 1` for all `s + 1 < m`. -/
def IsFriendly {k m : ℕ} (kMinus kPlus : Fin m → ℕ) : Prop :=
  1 ≤ m ∧
  (∀ s : Fin m, 1 ≤ kMinus s ∧ kMinus s ≤ kPlus s ∧ kPlus s ≤ k) ∧
  (∀ (s : Fin m) (hs : s.1 + 1 < m), kMinus ⟨s.1 + 1, hs⟩ = kPlus s + 1)

/-- Definitional equation for `IsFriendly`. -/
theorem isFriendly_def {k m : ℕ} (kMinus kPlus : Fin m → ℕ) :
    IsFriendly (k := k) kMinus kPlus =
      (1 ≤ m ∧
       (∀ s : Fin m, 1 ≤ kMinus s ∧ kMinus s ≤ kPlus s ∧ kPlus s ≤ k) ∧
       (∀ (s : Fin m) (hs : s.1 + 1 < m), kMinus ⟨s.1 + 1, hs⟩ = kPlus s + 1)) := by rfl

/-- Characterization of `IsFriendly`. -/
@[simp, grind =]
theorem isFriendly_iff {k m : ℕ} {kMinus kPlus : Fin m → ℕ} :
    IsFriendly (k := k) kMinus kPlus ↔
      1 ≤ m ∧
      (∀ s : Fin m, 1 ≤ kMinus s ∧ kMinus s ≤ kPlus s ∧ kPlus s ≤ k) ∧
      (∀ (s : Fin m) (hs : s.1 + 1 < m), kMinus ⟨s.1 + 1, hs⟩ = kPlus s + 1) := by
  exact Iff.rfl

/-- Number of intervals in a friendly collection is at least `1`. -/
theorem IsFriendly.one_le_m {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) : 1 ≤ m := hfr.1

/-- Endpoint bounds `1 ≤ kMinus s ≤ kPlus s ≤ k` for a friendly collection. -/
theorem IsFriendly.bounds {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (s : Fin m) :
    1 ≤ kMinus s ∧ kMinus s ≤ kPlus s ∧ kPlus s ≤ k := hfr.2.1 s

/-- Adjacency relation `kMinus (s + 1) = kPlus s + 1` in a friendly collection. -/
theorem IsFriendly.step {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (s : Fin m) (hs : s.1 + 1 < m) :
    kMinus ⟨s.1 + 1, hs⟩ = kPlus s + 1 := hfr.2.2 s hs

/-- A friendly collection in `Fin k` forces `1 ≤ k`. -/
theorem IsFriendly.one_le_k {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) : 1 ≤ k := by
  have hb := hfr.bounds ⟨0, hfr.one_le_m⟩; lia

/-- Strict separation `kPlus s₁ < kMinus s₂` whenever `s₁ < s₂` in a friendly collection. -/
theorem IsFriendly.kPlus_lt_kMinus {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) {s₁ s₂ : Fin m} (hs : s₁ < s₂) :
    kPlus s₁ < kMinus s₂ := by
  have hchain : ∀ (j : ℕ) (hj : j < m), s₁.1 < j → kPlus s₁ < kMinus ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _ h; lia
    | succ j ih =>
      intro hj hlt
      by_cases heq : s₁.1 = j
      · have hstep := hfr.step s₁ (by lia)
        rw [show (⟨j + 1, hj⟩ : Fin m) = ⟨s₁.1 + 1, by lia⟩ from Fin.ext (by lia), hstep]; lia
      · have hprev := ih (by lia) (by lia)
        have hstep := hfr.step ⟨j, by lia⟩ hj; have hb := hfr.bounds ⟨j, by lia⟩
        rw [hstep]; lia
  exact hchain s₂.1 s₂.2 hs

/-- Friendly intervals are pairwise disjoint. -/
theorem IsFriendly.disjoint {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) {s₁ s₂ : Fin m} (hne : s₁ ≠ s₂) :
    Disjoint (intervalFinset k (kMinus s₁) (kPlus s₁))
      (intervalFinset k (kMinus s₂) (kPlus s₂)) := by
  rw [Finset.disjoint_left]; intro j hj1 hj2; rw [mem_intervalFinset_iff] at hj1 hj2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hfr.kPlus_lt_kMinus hlt; lia
  · have := hfr.kPlus_lt_kMinus hgt; lia

private lemma friendly_kMinus_zero_le {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (s : Fin m) :
    kMinus ⟨0, hfr.one_le_m⟩ ≤ kMinus s := by
  by_cases hs0 : s.1 = 0
  · rw [show (⟨0, hfr.one_le_m⟩ : Fin m) = s from Fin.ext hs0.symm]
  · have hlt := hfr.kPlus_lt_kMinus
      (show (⟨0, hfr.one_le_m⟩ : Fin m) < s from Fin.mk_lt_mk.mpr (by lia))
    have hb := hfr.bounds ⟨0, hfr.one_le_m⟩; lia

private lemma friendly_kPlus_le_last {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (s : Fin m) :
    kPlus s ≤ kPlus ⟨m - 1, by have := hfr.one_le_m; lia⟩ := by
  by_cases hsl : s.1 = m - 1
  · rw [show s = ⟨m - 1, by have := hfr.one_le_m; lia⟩ from Fin.ext hsl]
  · have hlt := hfr.kPlus_lt_kMinus
      (show s < ⟨m - 1, by have := hfr.one_le_m; lia⟩ from
        Fin.mk_lt_mk.mpr (by have := s.2; lia))
    have hb := hfr.bounds ⟨m - 1, by have := hfr.one_le_m; lia⟩; lia

private lemma friendly_cover_index {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (x : ℕ)
    (hlo : kMinus ⟨0, hfr.one_le_m⟩ ≤ x)
    (hhi : x ≤ kPlus ⟨m - 1, by have := hfr.one_le_m; lia⟩) :
    ∃ s : Fin m, kMinus s ≤ x ∧ x ≤ kPlus s := by
  have hex : ∀ (r : ℕ) (hr : r < m), x ≤ kPlus ⟨r, hr⟩ →
      ∃ s : Fin m, kMinus s ≤ x ∧ x ≤ kPlus s := by
    intro r
    induction r with
    | zero => intro hr hh; exact ⟨⟨0, hr⟩, hlo, hh⟩
    | succ r ih =>
      intro hr hh
      by_cases hprev : x ≤ kPlus ⟨r, by lia⟩
      · exact ih (by lia) hprev
      · refine ⟨⟨r + 1, hr⟩, ?_, hh⟩; rw [hfr.step ⟨r, by lia⟩ hr]; lia
  exact hex (m - 1) (by have := hfr.one_le_m; lia) hhi

/-- The union of a friendly collection of intervals equals the single interval
`[kMinus 0, kPlus (m - 1)]`. -/
theorem IsFriendly.biUnion_eq {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) :
    (Finset.univ : Finset (Fin m)).biUnion (fun s ↦ intervalFinset k (kMinus s) (kPlus s)) =
      intervalFinset k (kMinus ⟨0, hfr.one_le_m⟩)
        (kPlus ⟨m - 1, by have := hfr.one_le_m; lia⟩) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_intervalFinset_iff]
  refine ⟨fun ⟨s, hs1, hs2⟩ ↦ ⟨(friendly_kMinus_zero_le hfr s).trans hs1,
    hs2.trans (friendly_kPlus_le_last hfr s)⟩,
    fun ⟨hl, hh⟩ ↦ friendly_cover_index hfr (j.1 + 1) hl hh⟩

private lemma linear_comb_phiForm_single {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) (c : Fin m → ℂ) {L : (Fin k → ℂ) →ₗ[ℂ] ℂ}
    (hc : ∑ t : Fin m, c t • phiForm (intervalFinset k (kMinus t) (kPlus t)) = L)
    (s : Fin m) {j : Fin k} (hj : j ∈ intervalFinset k (kMinus s) (kPlus s)) :
    c s = L (Pi.single j (1 : ℂ)) := by
  have hval := congrArg (fun M : (Fin k → ℂ) →ₗ[ℂ] ℂ ↦ M (Pi.single j (1 : ℂ))) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, phiForm_single] at hval
  have hsum : ∑ t : Fin m,
      c t * (if j ∈ intervalFinset k (kMinus t) (kPlus t) then (1 : ℂ) else 0) = c s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h), mul_one]
    have hrest : ∑ t ∈ Finset.univ.erase s,
        c t * (if j ∈ intervalFinset k (kMinus t) (kPlus t) then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have hnot := Finset.disjoint_right.mp (hfr.disjoint (Finset.ne_of_mem_erase ht)) hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    rw [hrest, add_zero]
  exact hsum.symm.trans hval

/-- Linear forms `φ_{I_s}` attached to a friendly collection are linearly independent. -/
theorem IsFriendly.linearIndependent_phiForm {k m : ℕ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) :
    LinearIndependent ℂ (fun s : Fin m ↦ phiForm (intervalFinset k (kMinus s) (kPlus s))) := by
  rw [Fintype.linearIndependent_iff]; intro g hg s; have hb := hfr.bounds s
  simpa using linear_comb_phiForm_single hfr g hg s
    (mem_intervalFinset_iff (j := (⟨kMinus s - 1, by lia⟩ : Fin k)).mpr ⟨by lia, by lia⟩)

/-! ### 3. Minimal Resonant Intervals and Complete Friendly Partition -/

/-- Set `\mathcal{I}` of all resonant interval index pairs `(a, b)` with `1 ≤ a ≤ b ≤ k` and
`φ_{I(a, b)}(ξ) = 0`. -/
noncomputable def resIntervalFinset {k : ℕ} (ξ : Fin k → ℂ) : Finset (ℕ × ℕ) :=
  let _ := Classical.propDecidable
  (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter
    fun p ↦ p.1 ≤ p.2 ∧ phiForm (intervalFinset k p.1 p.2) ξ = 0

/-- Definitional equation for `resIntervalFinset`. -/
theorem resIntervalFinset_def {k : ℕ} (ξ : Fin k → ℂ) :
    resIntervalFinset ξ =
      let _ := Classical.propDecidable
      (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter
        fun p ↦ p.1 ≤ p.2 ∧ phiForm (intervalFinset k p.1 p.2) ξ = 0 := by rfl

/-- Membership characterization for `resIntervalFinset`. -/
@[simp, grind =]
theorem mem_resIntervalFinset_iff {k : ℕ} {ξ : Fin k → ℂ} {p : ℕ × ℕ} :
    p ∈ resIntervalFinset ξ ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ k ∧ phiForm (intervalFinset k p.1 p.2) ξ = 0 := by
  classical
  simp only [resIntervalFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨_, h4⟩⟩, h2, h5⟩ ↦ ⟨h1, h2, h4, h5⟩,
    fun ⟨h1, h2, h4, h5⟩ ↦ ⟨⟨⟨h1, by lia⟩, ⟨by lia, h4⟩⟩, h2, h5⟩⟩

/-- Suffix-sum characterization of `resIntervalFinset`: `(a, b) ∈ \mathcal{I}` iff `S_{a-1} = S_b`.
-/
theorem mem_resIntervalFinset_iff_suffixSum {k : ℕ} {ξ : Fin k → ℂ} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k) :
    (a, b) ∈ resIntervalFinset ξ ↔
      suffixSum ξ ⟨a - 1, by lia⟩ = suffixSum ξ ⟨b, by lia⟩ := by
  rw [mem_resIntervalFinset_iff, phiForm_intervalFinset ξ ha hab hb, sub_eq_zero]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨ha, hab, hb, h⟩⟩

/-- Minimal resonant interval set `\mathcal{J}`: pairs `(a, b) ∈ \mathcal{I}` having no strict
prefix `(a, c) ∈ \mathcal{I}` with `a ≤ c < b`. -/
noncomputable def minimalIntervalSet {k : ℕ} (ξ : Fin k → ℂ) : Finset (ℕ × ℕ) :=
  (resIntervalFinset ξ).filter
    fun p ↦ ¬ ∃ c ∈ Finset.Ico p.1 p.2, (p.1, c) ∈ resIntervalFinset ξ

/-- Definitional equation for `minimalIntervalSet`. -/
theorem minimalIntervalSet_def {k : ℕ} (ξ : Fin k → ℂ) :
    minimalIntervalSet ξ =
      (resIntervalFinset ξ).filter
        fun p ↦ ¬ ∃ c ∈ Finset.Ico p.1 p.2, (p.1, c) ∈ resIntervalFinset ξ := by rfl

/-- Membership characterization for `minimalIntervalSet`. -/
@[simp, grind =]
theorem mem_minimalIntervalSet_iff {k : ℕ} {ξ : Fin k → ℂ} {p : ℕ × ℕ} :
    p ∈ minimalIntervalSet ξ ↔
      p ∈ resIntervalFinset ξ ∧ ¬ ∃ c : ℕ, p.1 ≤ c ∧ c < p.2 ∧ (p.1, c) ∈ resIntervalFinset ξ := by
  rw [minimalIntervalSet_def, Finset.mem_filter]; simp only [Finset.mem_Ico, and_assoc]

/-- Inclusion `minimalIntervalSet ξ ⊆ resIntervalFinset ξ`. -/
theorem minimalIntervalSet_subset {k : ℕ} (ξ : Fin k → ℂ) :
    minimalIntervalSet ξ ⊆ resIntervalFinset ξ := Finset.filter_subset _ _

/-- Consecutive-occurrence characterization of `minimalIntervalSet`: `(a, b) ∈ \mathcal{J}` iff
`a - 1` and `b` are consecutive nodes in `Fin (k + 1)` with the same suffix-sum value. -/
theorem mem_minimalIntervalSet_iff_consecutive {k : ℕ} {ξ : Fin k → ℂ} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k) :
    (a, b) ∈ minimalIntervalSet ξ ↔
      suffixSum ξ ⟨a - 1, by lia⟩ = suffixSum ξ ⟨b, by lia⟩ ∧
      ∀ c : Fin (k + 1), a - 1 < c.1 → c.1 < b →
        suffixSum ξ c ≠ suffixSum ξ ⟨a - 1, by lia⟩ := by
  rw [mem_minimalIntervalSet_iff, mem_resIntervalFinset_iff_suffixSum ha hab hb]
  refine and_congr_right fun _ ↦ ⟨fun hnot c hc1 hc2 heq ↦ hnot ⟨c.1, by lia, hc2, by
    rw [mem_resIntervalFinset_iff_suffixSum ha (by lia) (by lia)]; exact heq.symm⟩, ?_⟩
  rintro hno ⟨c, hac, hcb, hmem⟩
  rw [mem_resIntervalFinset_iff_suffixSum ha hac (by lia)] at hmem
  exact hno ⟨c, by lia⟩ (by lia) hcb hmem.symm

/-- Cluster `{r ∈ Fin (k + 1) | suffixSum ξ r = v}` of suffix-sum nodes taking value `v`. -/
noncomputable def valueCluster {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) : Finset (Fin (k + 1)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun r : Fin (k + 1) ↦ suffixSum ξ r = v

/-- Definitional equation for `valueCluster`. -/
theorem valueCluster_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    valueCluster ξ v =
      let _ := Classical.propDecidable
      Finset.univ.filter fun r : Fin (k + 1) ↦ suffixSum ξ r = v := by rfl

/-- Membership characterization for `valueCluster`. -/
@[simp, grind =]
theorem mem_valueCluster_iff {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} {r : Fin (k + 1)} :
    r ∈ valueCluster ξ v ↔ suffixSum ξ r = v := by classical simp [valueCluster_def]

/-- Repeated suffix-sum values `v` appearing at least twice among `suffixSum ξ r`. -/
noncomputable def repeatedValues {k : ℕ} (ξ : Fin k → ℂ) : Finset ℂ :=
  let _ := Classical.propDecidable
  (Finset.univ.image (suffixSum ξ)).filter fun v ↦ 2 ≤ (valueCluster ξ v).card

/-- Definitional equation for `repeatedValues`. -/
theorem repeatedValues_def {k : ℕ} (ξ : Fin k → ℂ) :
    repeatedValues ξ =
      let _ := Classical.propDecidable
      (Finset.univ.image (suffixSum ξ)).filter fun v ↦ 2 ≤ (valueCluster ξ v).card := by rfl

/-- Membership characterization for `repeatedValues`. -/
@[simp, grind =]
theorem mem_repeatedValues_iff {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} :
    v ∈ repeatedValues ξ ↔ 2 ≤ (valueCluster ξ v).card := by
  classical
  simp only [repeatedValues_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hcard
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by lia : 0 < (valueCluster ξ v).card)
  exact ⟨r, mem_valueCluster_iff.mp hr⟩

/-- Number `m_v = #(valueCluster ξ v) - 1` of minimal resonant intervals in the chain at level
`v`. -/
noncomputable def chainLength {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) : ℕ :=
  (valueCluster ξ v).card - 1

/-- Definitional equation for `chainLength`. -/
theorem chainLength_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    chainLength ξ v = (valueCluster ξ v).card - 1 := by rfl

/-- Increasing enumeration of the suffix-sum nodes in `valueCluster ξ v`. -/
noncomputable def chainNode {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    Fin (valueCluster ξ v).card ↪o Fin (k + 1) :=
  (valueCluster ξ v).orderEmbOfFin rfl

/-- Definitional equation for `chainNode`. -/
theorem chainNode_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    chainNode ξ v = (valueCluster ξ v).orderEmbOfFin rfl := by rfl

private lemma chain_lt_card {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (s : Fin (chainLength ξ v)) :
    s.1 + 1 < (valueCluster ξ v).card := by
  have hs : s.1 < (valueCluster ξ v).card - 1 := by simpa [chainLength_def] using s.2
  lia

private lemma chain_cast_lt_card {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (s : Fin (chainLength ξ v)) :
    s.1 < (valueCluster ξ v).card :=
  Nat.lt_of_succ_lt (chain_lt_card s)

private lemma chainNode_suffixSum {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ)
    (i : Fin (valueCluster ξ v).card) : suffixSum ξ (chainNode ξ v i) = v := by
  rw [← mem_valueCluster_iff, chainNode_def]; exact Finset.orderEmbOfFin_mem _ _ _

/-- Left 1-indexed endpoints `k_s^-` of the complete friendly chain at level `v`. -/
noncomputable def chainKMinus {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) (s : Fin (chainLength ξ v)) : ℕ :=
  (chainNode ξ v ⟨s.1, chain_cast_lt_card s⟩).1 + 1

/-- Definitional equation for `chainKMinus`. -/
theorem chainKMinus_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) (s : Fin (chainLength ξ v))
    (hs : s.1 < (valueCluster ξ v).card) :
    chainKMinus ξ v s = (chainNode ξ v ⟨s.1, hs⟩).1 + 1 := by rfl

/-- Right 1-indexed endpoints `k_s^+` of the complete friendly chain at level `v`. -/
noncomputable def chainKPlus {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) (s : Fin (chainLength ξ v)) : ℕ :=
  (chainNode ξ v ⟨s.1 + 1, chain_lt_card s⟩).1

/-- Definitional equation for `chainKPlus`. -/
theorem chainKPlus_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) (s : Fin (chainLength ξ v))
    (hs : s.1 + 1 < (valueCluster ξ v).card) :
    chainKPlus ξ v s = (chainNode ξ v ⟨s.1 + 1, hs⟩).1 := by rfl

/-- Finite set of minimal resonant interval pairs belonging to the level-`v` friendly chain. -/
noncomputable def chainIntervalFinset {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun s : Fin (chainLength ξ v) ↦ (chainKMinus ξ v s, chainKPlus ξ v s)

/-- Definitional equation for `chainIntervalFinset`. -/
theorem chainIntervalFinset_def {k : ℕ} (ξ : Fin k → ℂ) (v : ℂ) :
    chainIntervalFinset ξ v =
      Finset.univ.image fun s : Fin (chainLength ξ v) ↦ (chainKMinus ξ v s, chainKPlus ξ v s) := by
  rfl

/-- For every `v ∈ repeatedValues ξ`, `(chainKMinus ξ v, chainKPlus ξ v)` is a friendly
collection. -/
theorem isFriendly_chain {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (hv : v ∈ repeatedValues ξ) :
    IsFriendly (k := k) (chainKMinus ξ v) (chainKPlus ξ v) := by
  rw [mem_repeatedValues_iff] at hv
  refine ⟨by rw [chainLength_def]; lia, fun s ↦ ?_, fun s hs ↦ rfl⟩
  have hlt := (chainNode ξ v).strictMono
    (show (⟨s.1, chain_cast_lt_card s⟩ : Fin (valueCluster ξ v).card) <
        ⟨s.1 + 1, chain_lt_card s⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hupper := (chainNode ξ v ⟨s.1 + 1, chain_lt_card s⟩).2
  rw [chainKMinus_def _ _ _ (chain_cast_lt_card s), chainKPlus_def _ _ _ (chain_lt_card s)]
  exact ⟨by lia, hlt, by lia⟩

private lemma chainKMinus_suffixSum {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (hv : v ∈ repeatedValues ξ)
    (s : Fin (chainLength ξ v)) :
    suffixSum ξ ⟨chainKMinus ξ v s - 1, by have := (isFriendly_chain hv).bounds s; lia⟩ = v := by
  have heq : (⟨chainKMinus ξ v s - 1, by have := (isFriendly_chain hv).bounds s; lia⟩ :
      Fin (k + 1)) = chainNode ξ v ⟨s.1, chain_cast_lt_card s⟩ :=
    Fin.ext (by dsimp; rw [chainKMinus_def _ _ _ (chain_cast_lt_card s)]; lia)
  rw [heq]; exact chainNode_suffixSum ξ v _

private lemma chainKPlus_suffixSum {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (hv : v ∈ repeatedValues ξ)
    (s : Fin (chainLength ξ v)) :
    suffixSum ξ ⟨chainKPlus ξ v s, by have := (isFriendly_chain hv).bounds s; lia⟩ = v := by
  have heq : (⟨chainKPlus ξ v s, by have := (isFriendly_chain hv).bounds s; lia⟩ :
      Fin (k + 1)) = chainNode ξ v ⟨s.1 + 1, chain_lt_card s⟩ :=
    Fin.ext (chainKPlus_def _ _ _ (chain_lt_card s))
  rw [heq]; exact chainNode_suffixSum ξ v _

/-- Every interval in the level-`v` chain lies in `minimalIntervalSet ξ`. -/
theorem chain_mem_minimalIntervalSet {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (hv : v ∈ repeatedValues ξ)
    (s : Fin (chainLength ξ v)) :
    (chainKMinus ξ v s, chainKPlus ξ v s) ∈ minimalIntervalSet ξ := by
  have hb := (isFriendly_chain hv).bounds s
  rw [mem_minimalIntervalSet_iff_consecutive hb.1 hb.2.1 hb.2.2]
  have hv1 := chainKMinus_suffixSum hv s; have hv2 := chainKPlus_suffixSum hv s
  refine ⟨hv1.trans hv2.symm, fun c hc1 hc2 heq ↦ ?_⟩
  obtain ⟨u, hu⟩ : c ∈ Set.range (chainNode ξ v) := by
    rw [chainNode_def, Finset.range_orderEmbOfFin]; exact mem_valueCluster_iff.mpr (heq.trans hv1)
  rw [chainKMinus_def _ _ _ (chain_cast_lt_card s)] at hc1
  rw [chainKPlus_def _ _ _ (chain_lt_card s)] at hc2
  have hu1 := (chainNode ξ v).lt_iff_lt.mp
    (show chainNode ξ v ⟨s.1, chain_cast_lt_card s⟩ < chainNode ξ v u by
      rw [hu]; exact Fin.lt_def.mpr (by lia))
  have hu2 := (chainNode ξ v).lt_iff_lt.mp
    (show chainNode ξ v u < chainNode ξ v ⟨s.1 + 1, chain_lt_card s⟩ by
      rw [hu]; exact Fin.lt_def.mpr hc2)
  lia

/-- Every resonant interval in `\mathcal{I} \setminus \mathcal{J}` is a disjoint union of at least
two intervals from `\mathcal{J}`. -/
theorem eq_biUnion_minimalIntervalSet_of_sdiff {k : ℕ} {ξ : Fin k → ℂ} {p : ℕ × ℕ}
    (hp : p ∈ resIntervalFinset ξ \ minimalIntervalSet ξ) :
    ∃ S ⊆ (minimalIntervalSet ξ).erase p,
      2 ≤ S.card ∧
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
        Disjoint (intervalFinset k q₁.1 q₁.2) (intervalFinset k q₂.1 q₂.2)) ∧
      intervalFinset k p.1 p.2 = S.biUnion fun q ↦ intervalFinset k q.1 q.2 := by
  classical
  rcases Finset.mem_sdiff.mp hp with ⟨hpI, hpJ⟩
  rcases mem_resIntervalFinset_iff.mp hpI with ⟨hp1, hple, hp2, _⟩
  obtain ⟨c₀, hc₀1, hc₀2, hc₀I⟩ :
      ∃ c : ℕ, p.1 ≤ c ∧ c < p.2 ∧ (p.1, c) ∈ resIntervalFinset ξ := by
    by_contra hno; exact hpJ (mem_minimalIntervalSet_iff.mpr ⟨hpI, hno⟩)
  let r₁ : Fin (k + 1) := ⟨p.1 - 1, by lia⟩
  let r₀ : Fin (k + 1) := ⟨c₀, by lia⟩
  let r₂ : Fin (k + 1) := ⟨p.2, by lia⟩
  let v : ℂ := suffixSum ξ r₁
  have hr1 : r₁ ∈ valueCluster ξ v := mem_valueCluster_iff.mpr rfl
  have hr0 : r₀ ∈ valueCluster ξ v :=
    mem_valueCluster_iff.mpr ((mem_resIntervalFinset_iff_suffixSum hp1 hc₀1 (by lia)).mp hc₀I).symm
  have hr2 : r₂ ∈ valueCluster ξ v :=
    mem_valueCluster_iff.mpr ((mem_resIntervalFinset_iff_suffixSum hp1 hple hp2).mp hpI).symm
  have hv : v ∈ repeatedValues ξ := mem_repeatedValues_iff.mpr <|
    Finset.one_lt_card.mpr ⟨r₁, hr1, r₂, hr2, fun h ↦ by
      have := congrArg Fin.val h; dsimp [r₁, r₂] at this; lia⟩
  have hrange : ∀ r ∈ valueCluster ξ v, r ∈ Set.range (chainNode ξ v) := fun r hr ↦ by
    rw [chainNode_def, Finset.range_orderEmbOfFin]; exact hr
  obtain ⟨u₁, hu₁⟩ := hrange r₁ hr1; obtain ⟨u₀, hu₀⟩ := hrange r₀ hr0
  obtain ⟨u₂, hu₂⟩ := hrange r₂ hr2
  have hlt10 : u₁ < u₀ := (chainNode ξ v).lt_iff_lt.mp
    (by rw [hu₁, hu₀]; exact Fin.lt_def.mpr (by dsimp [r₁, r₀]; lia))
  have hlt02 : u₀ < u₂ := (chainNode ξ v).lt_iff_lt.mp
    (by rw [hu₀, hu₂]; exact Fin.lt_def.mpr (by dsimp [r₀, r₂]; lia))
  set t : ℕ := u₂.1 - u₁.1
  have ht2 : 2 ≤ t := by have : u₁.1 < u₀.1 := hlt10; have : u₀.1 < u₂.1 := hlt02; lia
  let idx : Fin t → Fin (chainLength ξ v) := fun s ↦
    ⟨u₁.1 + s.1, by rw [chainLength_def]; have := u₂.2; lia⟩
  let kM : Fin t → ℕ := fun s ↦ chainKMinus ξ v (idx s)
  let kP : Fin t → ℕ := fun s ↦ chainKPlus ξ v (idx s)
  have hfr : IsFriendly (k := k) kM kP := by
    have hfc := isFriendly_chain hv
    refine ⟨by lia, fun s ↦ hfc.bounds (idx s), fun s hs ↦ ?_⟩
    have hstep := hfc.step (idx s) (idx ⟨s.1 + 1, hs⟩).2
    have heq : (⟨(idx s).1 + 1, (idx ⟨s.1 + 1, hs⟩).2⟩ : Fin (chainLength ξ v)) =
        idx ⟨s.1 + 1, hs⟩ := Fin.ext (by dsimp [idx]; lia)
    rwa [heq] at hstep
  have hinj : Function.Injective fun s : Fin t ↦ (kM s, kP s) := fun s₁ s₂ h ↦ by
    by_contra hne; have hkM : kM s₁ = kM s₂ := (Prod.ext_iff.mp h).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hfr.kPlus_lt_kMinus hlt; have := (hfr.bounds s₁).2.1; lia
    · have := hfr.kPlus_lt_kMinus hgt; have := (hfr.bounds s₂).2.1; lia
  let S : Finset (ℕ × ℕ) := Finset.univ.image fun s : Fin t ↦ (kM s, kP s)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro q hq; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_erase.mpr ⟨fun hqp ↦ ?_, chain_mem_minimalIntervalSet hv (idx s)⟩
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.mp hqp; dsimp only [kM, kP] at hk1 hk2
    rw [chainKMinus_def _ _ _ (chain_cast_lt_card (idx s))] at hk1
    rw [chainKPlus_def _ _ _ (chain_lt_card (idx s))] at hk2
    have hv1 : (idx s).1 = u₁.1 := congrArg Fin.val ((chainNode ξ v).injective
      (hu₁.symm ▸ Fin.ext (by dsimp [r₁]; lia) :
        chainNode ξ v ⟨(idx s).1, chain_cast_lt_card (idx s)⟩ = chainNode ξ v u₁))
    have hv2 : (idx s).1 + 1 = u₂.1 := congrArg Fin.val ((chainNode ξ v).injective
      (hu₂.symm ▸ Fin.ext hk2 :
        chainNode ξ v ⟨(idx s).1 + 1, chain_lt_card (idx s)⟩ = chainNode ξ v u₂))
    lia
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; exact ht2
  · intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hq₁; obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hq₂
    exact hfr.disjoint fun hs ↦ hne (by rw [hs])
  · dsimp only [S]; rw [Finset.image_biUnion, hfr.biUnion_eq]
    have h0 : kM ⟨0, hfr.one_le_m⟩ = p.1 := by
      dsimp only [kM]; rw [chainKMinus_def _ _ _ (chain_cast_lt_card _)]
      have heq : (⟨(idx ⟨0, hfr.one_le_m⟩).1, chain_cast_lt_card _⟩ :
          Fin (valueCluster ξ v).card) = u₁ := Fin.ext rfl
      rw [heq, hu₁]; dsimp [r₁]; lia
    have h1 : kP ⟨t - 1, by lia⟩ = p.2 := by
      dsimp only [kP]; rw [chainKPlus_def _ _ _ (chain_lt_card _)]
      have heq : (⟨(idx ⟨t - 1, by lia⟩).1 + 1, chain_lt_card _⟩ :
          Fin (valueCluster ξ v).card) = u₂ := Fin.ext (by dsimp [idx]; lia)
      rw [heq, hu₂]
    rw [h0, h1]

/-- No minimal interval `p ∈ minimalIntervalSet ξ` can be expressed as a union of intervals in
`(resIntervalFinset ξ).erase p`. -/
theorem not_eq_biUnion_of_mem_minimalIntervalSet {k : ℕ} {ξ : Fin k → ℂ} {p : ℕ × ℕ}
    (hp : p ∈ minimalIntervalSet ξ) :
    ¬ ∃ S ⊆ (resIntervalFinset ξ).erase p,
      intervalFinset k p.1 p.2 = S.biUnion fun q ↦ intervalFinset k q.1 q.2 := by
  rintro ⟨S, hSsub, heq⟩
  rcases mem_minimalIntervalSet_iff.mp hp with ⟨hpI, hp_no⟩
  rcases mem_resIntervalFinset_iff.mp hpI with ⟨hp1, hple, hp2, _⟩
  have hj_mem : (⟨p.1 - 1, by lia⟩ : Fin k) ∈ intervalFinset k p.1 p.2 :=
    mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩
  rw [heq, Finset.mem_biUnion] at hj_mem
  obtain ⟨q, hqS, hj_q⟩ := hj_mem
  rcases Finset.mem_erase.mp (hSsub hqS) with ⟨hqne, hqI⟩
  rcases mem_resIntervalFinset_iff.mp hqI with ⟨hq1, hqle, hq2, _⟩
  rw [mem_intervalFinset_iff] at hj_q
  have hq_sub : intervalFinset k q.1 q.2 ⊆ intervalFinset k p.1 p.2 := by
    rw [heq]; exact Finset.subset_biUnion_of_mem (fun q ↦ intervalFinset k q.1 q.2) hqS
  have hq_left := mem_intervalFinset_iff.mp
    (hq_sub ((mem_intervalFinset_iff (j := (⟨q.1 - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩))
  have hq_right := mem_intervalFinset_iff.mp
    (hq_sub ((mem_intervalFinset_iff (j := (⟨q.2 - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩))
  have hq1_eq : q.1 = p.1 := by lia
  exact hp_no ⟨q.2, by lia, lt_of_le_of_ne (by lia) fun h2 ↦ hqne (Prod.ext hq1_eq h2),
    by simpa [← hq1_eq] using hqI⟩

/-- **Existence and uniqueness** of the minimal subset `J ⊆ resIntervalFinset ξ` (satisfying that
every interval in `\mathcal{I} \setminus J` is a disjoint union of `≥ 2` intervals from `J`, and no
interval in `J` is a union of intervals from `J.erase p`). -/
theorem existsUnique_minimalIntervalSet {k : ℕ} (ξ : Fin k → ℂ) :
    ∃! J : Finset (ℕ × ℕ),
      J ⊆ resIntervalFinset ξ ∧
      (∀ p ∈ resIntervalFinset ξ \ J,
        ∃ S ⊆ J.erase p, 2 ≤ S.card ∧
          (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
            Disjoint (intervalFinset k q₁.1 q₁.2) (intervalFinset k q₂.1 q₂.2)) ∧
          intervalFinset k p.1 p.2 = S.biUnion fun q ↦ intervalFinset k q.1 q.2) ∧
      (∀ p ∈ J, ¬ ∃ S ⊆ J.erase p,
        intervalFinset k p.1 p.2 = S.biUnion fun q ↦ intervalFinset k q.1 q.2) := by
  refine ⟨minimalIntervalSet ξ,
    ⟨minimalIntervalSet_subset ξ, fun _ hp ↦ eq_biUnion_minimalIntervalSet_of_sdiff hp,
      fun _ hp ⟨S, hS, heq⟩ ↦ not_eq_biUnion_of_mem_minimalIntervalSet hp
        ⟨S, hS.trans (Finset.erase_subset_erase _ (minimalIntervalSet_subset ξ)), heq⟩⟩, ?_⟩
  rintro J ⟨hJI, hsplit, hno⟩
  have hmin_sub : minimalIntervalSet ξ ⊆ J := fun p hp ↦ by
    by_contra hpJ
    obtain ⟨S, hS, _, _, heq⟩ :=
      hsplit p (Finset.mem_sdiff.mpr ⟨minimalIntervalSet_subset ξ hp, hpJ⟩)
    exact not_eq_biUnion_of_mem_minimalIntervalSet hp
      ⟨S, hS.trans (Finset.erase_subset_erase p hJI), heq⟩
  ext p; refine ⟨fun hpJ ↦ ?_, fun hp ↦ hmin_sub hp⟩; by_contra hpmin
  obtain ⟨S, hS, _, _, heq⟩ :=
    eq_biUnion_minimalIntervalSet_of_sdiff (Finset.mem_sdiff.mpr ⟨hJI hpJ, hpmin⟩)
  exact hno p hpJ ⟨S, hS.trans (Finset.erase_subset_erase p hmin_sub), heq⟩

/-- Predicate that a friendly collection `(kMinus, kPlus)` inside `minimalIntervalSet ξ` is
complete (cannot be strictly extended to a larger friendly collection inside
`minimalIntervalSet ξ`). -/
def IsCompleteFriendly {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) : Prop :=
  IsFriendly (k := k) kMinus kPlus ∧
  (∀ s : Fin m, (kMinus s, kPlus s) ∈ minimalIntervalSet ξ) ∧
  ∀ {m' : ℕ} (kMinus' kPlus' : Fin m' → ℕ), IsFriendly (k := k) kMinus' kPlus' →
    (∀ s' : Fin m', (kMinus' s', kPlus' s') ∈ minimalIntervalSet ξ) →
    (Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) ⊆
      Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s'))) →
    Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s')) =
      Finset.univ.image (fun s ↦ (kMinus s, kPlus s))

/-- Definitional equation for `IsCompleteFriendly`. -/
theorem isCompleteFriendly_def {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) :
    IsCompleteFriendly ξ kMinus kPlus =
      (IsFriendly (k := k) kMinus kPlus ∧
       (∀ s : Fin m, (kMinus s, kPlus s) ∈ minimalIntervalSet ξ) ∧
       ∀ {m' : ℕ} (kMinus' kPlus' : Fin m' → ℕ), IsFriendly (k := k) kMinus' kPlus' →
         (∀ s' : Fin m', (kMinus' s', kPlus' s') ∈ minimalIntervalSet ξ) →
         (Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) ⊆
           Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s'))) →
         Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s')) =
           Finset.univ.image (fun s ↦ (kMinus s, kPlus s))) := by rfl

/-- Characterization of `IsCompleteFriendly`. -/
@[simp, grind =]
theorem isCompleteFriendly_iff {k m : ℕ} {ξ : Fin k → ℂ} {kMinus kPlus : Fin m → ℕ} :
    IsCompleteFriendly ξ kMinus kPlus ↔
      IsFriendly (k := k) kMinus kPlus ∧
      (∀ s : Fin m, (kMinus s, kPlus s) ∈ minimalIntervalSet ξ) ∧
      ∀ {m' : ℕ} (kMinus' kPlus' : Fin m' → ℕ), IsFriendly (k := k) kMinus' kPlus' →
        (∀ s' : Fin m', (kMinus' s', kPlus' s') ∈ minimalIntervalSet ξ) →
        (Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) ⊆
          Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s'))) →
        Finset.univ.image (fun s' ↦ (kMinus' s', kPlus' s')) =
          Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) := by exact Iff.rfl

private lemma friendly_same_level {k m : ℕ} {ξ : Fin k → ℂ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus)
    (hmem : ∀ s : Fin m, (kMinus s, kPlus s) ∈ resIntervalFinset ξ) :
    ∃ v : ℂ, ∀ s : Fin m,
      suffixSum ξ ⟨kMinus s - 1, by have := hfr.bounds s; lia⟩ = v ∧
      suffixSum ξ ⟨kPlus s, by have := hfr.bounds s; lia⟩ = v := by
  have hb0 := hfr.bounds ⟨0, hfr.one_le_m⟩
  let v : ℂ := suffixSum ξ ⟨kMinus ⟨0, hfr.one_le_m⟩ - 1, by lia⟩
  refine ⟨v, fun s ↦ ?_⟩
  have hind : ∀ (i : ℕ) (hi : i < m),
      suffixSum ξ ⟨kMinus ⟨i, hi⟩ - 1, by have := hfr.bounds ⟨i, hi⟩; lia⟩ = v ∧
      suffixSum ξ ⟨kPlus ⟨i, hi⟩, by have := hfr.bounds ⟨i, hi⟩; lia⟩ = v := by
    intro i
    induction i with
    | zero =>
      intro hi; have hb := hfr.bounds ⟨0, hi⟩
      exact ⟨rfl, ((mem_resIntervalFinset_iff_suffixSum hb.1 hb.2.1 hb.2.2).mp (hmem ⟨0, hi⟩)).symm⟩
    | succ i ih =>
      intro hi; obtain ⟨_, hprev⟩ := ih (by lia)
      have hstep := hfr.step ⟨i, by lia⟩ hi; have hb := hfr.bounds ⟨i + 1, hi⟩
      have heq := (mem_resIntervalFinset_iff_suffixSum hb.1 hb.2.1 hb.2.2).mp (hmem ⟨i + 1, hi⟩)
      have hl : (⟨kMinus ⟨i + 1, hi⟩ - 1, by lia⟩ : Fin (k + 1)) =
          ⟨kPlus ⟨i, by lia⟩, by have := hfr.bounds ⟨i, by lia⟩; lia⟩ := Fin.ext (by simp [hstep])
      have hl_eq : suffixSum ξ ⟨kMinus ⟨i + 1, hi⟩ - 1, by lia⟩ = v := by rw [hl]; exact hprev
      exact ⟨hl_eq, heq.symm.trans hl_eq⟩
  exact hind s.1 s.2

private lemma mem_chainIntervalFinset_of_mem_minimal {k : ℕ} {ξ : Fin k → ℂ} {a b : ℕ}
    (hmem : (a, b) ∈ minimalIntervalSet ξ) :
    ∃ v ∈ repeatedValues ξ, (a, b) ∈ chainIntervalFinset ξ v := by
  rcases mem_resIntervalFinset_iff.mp (minimalIntervalSet_subset ξ hmem) with ⟨ha, hab, hb, _⟩
  let v : ℂ := suffixSum ξ ⟨a - 1, by lia⟩
  rw [mem_minimalIntervalSet_iff_consecutive ha hab hb] at hmem
  let r1 : Fin (k + 1) := ⟨a - 1, by lia⟩; let r2 : Fin (k + 1) := ⟨b, by lia⟩
  have hv : v ∈ repeatedValues ξ := mem_repeatedValues_iff.mpr <|
    Finset.one_lt_card.mpr ⟨r1, mem_valueCluster_iff.mpr rfl, r2,
      mem_valueCluster_iff.mpr hmem.1.symm,
      fun h ↦ by have := congrArg Fin.val h; dsimp [r1, r2] at this; lia⟩
  have hrange : ∀ r ∈ valueCluster ξ v, r ∈ Set.range (chainNode ξ v) := fun r hr ↦ by
    rw [chainNode_def, Finset.range_orderEmbOfFin]; exact hr
  obtain ⟨u₁, hu₁⟩ := hrange r1 (mem_valueCluster_iff.mpr rfl)
  obtain ⟨u₂, hu₂⟩ := hrange r2 (mem_valueCluster_iff.mpr hmem.1.symm)
  have hlt : u₁ < u₂ := (chainNode ξ v).lt_iff_lt.mp
    (by rw [hu₁, hu₂]; exact Fin.lt_def.mpr (by dsimp [r1, r2]; lia))
  have hconsec : u₂.1 = u₁.1 + 1 := by
    by_contra hne_u
    let c := chainNode ξ v ⟨u₁.1 + 1, by lia⟩
    have hc1 : a - 1 < c.1 := by
      have := (chainNode ξ v).strictMono (show u₁ < ⟨u₁.1 + 1, by lia⟩ from Fin.lt_def.mpr (by lia))
      rwa [hu₁] at this
    have hc2 : c.1 < b := by
      have := (chainNode ξ v).strictMono (show ⟨u₁.1 + 1, by lia⟩ < u₂ from Fin.lt_def.mpr (by lia))
      rwa [hu₂] at this
    exact hmem.2 c hc1 hc2 (chainNode_suffixSum ξ v _)
  have hs_lt : u₁.1 < chainLength ξ v := by rw [chainLength_def]; have := u₂.2; lia
  refine ⟨v, hv, Finset.mem_image.mpr ⟨⟨u₁.1, hs_lt⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩⟩
  · rw [chainKMinus_def _ _ _ u₁.2, hu₁]; dsimp [r1]; lia
  · rw [chainKPlus_def _ _ _ (by dsimp; rw [← hconsec]; exact u₂.2),
      show (⟨(⟨u₁.1, hs_lt⟩ : Fin (chainLength ξ v)).1 + 1,
        by dsimp; rw [← hconsec]; exact u₂.2⟩ : Fin (valueCluster ξ v).card) = u₂ from
        Fin.ext hconsec.symm, hu₂]

private lemma suffixSum_snd_of_mem_chain {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ}
    (hv : v ∈ repeatedValues ξ) {p : ℕ × ℕ} (hp : p ∈ chainIntervalFinset ξ v) (hb : p.2 ≤ k) :
    suffixSum ξ ⟨p.2, by lia⟩ = v := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
  exact chainKPlus_suffixSum hv s

/-- Every level-`v` chain (`v ∈ repeatedValues ξ`) is a complete friendly collection inside
`minimalIntervalSet ξ`. -/
theorem isCompleteFriendly_chain {k : ℕ} {ξ : Fin k → ℂ} {v : ℂ} (hv : v ∈ repeatedValues ξ) :
    IsCompleteFriendly ξ (chainKMinus ξ v) (chainKPlus ξ v) := by
  refine ⟨isFriendly_chain hv, fun s ↦ chain_mem_minimalIntervalSet hv s, ?_⟩
  intro m' kMinus' kPlus' hfr' hmemJ' hsub
  obtain ⟨v', hv'⟩ := friendly_same_level hfr' fun s' ↦ minimalIntervalSet_subset ξ (hmemJ' s')
  have hlen : 0 < chainLength ξ v := by
    have := mem_repeatedValues_iff.mp hv; rw [chainLength_def]; lia
  have h0_mem : (chainKMinus ξ v ⟨0, hlen⟩, chainKPlus ξ v ⟨0, hlen⟩) ∈
      Finset.univ.image fun s' ↦ (kMinus' s', kPlus' s') :=
    hsub (Finset.mem_image.mpr ⟨⟨0, hlen⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp h0_mem
  have hv_eq : v' = v := by
    have heq : (⟨kPlus' s₀, by have := hfr'.bounds s₀; lia⟩ : Fin (k + 1)) =
        ⟨chainKPlus ξ v ⟨0, hlen⟩, by have := (isFriendly_chain hv).bounds ⟨0, hlen⟩; lia⟩ :=
      Fin.ext (Prod.ext_iff.mp hs₀).2
    rw [← (hv' s₀).2, heq]; exact chainKPlus_suffixSum hv ⟨0, hlen⟩
  subst hv_eq
  refine Finset.Subset.antisymm ?_ hsub
  intro q hq; obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨v'', hv'', hq''⟩ := mem_chainIntervalFinset_of_mem_minimal (hmemJ' s')
  have hvv'' : v' = v'' :=
    (hv' s').2.symm.trans (suffixSum_snd_of_mem_chain hv'' hq'' (hfr'.bounds s').2.2)
  rwa [hvv'']

/-- Complete friendly chains partition `minimalIntervalSet ξ`. -/
theorem minimalIntervalSet_eq_biUnion_chainIntervalFinset {k : ℕ} (ξ : Fin k → ℂ) :
    minimalIntervalSet ξ = (repeatedValues ξ).biUnion (chainIntervalFinset ξ) := by
  ext ⟨a, b⟩; constructor
  · intro h; obtain ⟨v, hv, hmem⟩ := mem_chainIntervalFinset_of_mem_minimal h
    exact Finset.mem_biUnion.mpr ⟨v, hv, hmem⟩
  · intro h; obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem; exact hs ▸ chain_mem_minimalIntervalSet hv s

/-- Distinct repeated suffix-sum values produce disjoint friendly chains. -/
theorem pairwiseDisjoint_chainIntervalFinset {k : ℕ} (ξ : Fin k → ℂ) :
    (repeatedValues ξ : Set ℂ).PairwiseDisjoint (chainIntervalFinset ξ) := by
  intro v₁ hv₁ v₂ hv₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hp₁
  have hb₁ := (isFriendly_chain hv₁).bounds s₁
  exact hne ((chainKPlus_suffixSum hv₁ s₁).symm.trans
    (suffixSum_snd_of_mem_chain hv₂ hp₂ hb₁.2.2))

/-- Every complete friendly collection inside `minimalIntervalSet ξ` coincides with
`(chainKMinus ξ v, chainKPlus ξ v)` for a unique `v ∈ repeatedValues ξ`. -/
theorem existsUnique_value_of_isCompleteFriendly {k m : ℕ} {ξ : Fin k → ℂ}
    {kMinus kPlus : Fin m → ℕ} (hcomp : IsCompleteFriendly ξ kMinus kPlus) :
    ∃! v : ℂ, v ∈ repeatedValues ξ ∧
      Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) = chainIntervalFinset ξ v := by
  have hfr := hcomp.1; have hmemJ := hcomp.2.1
  obtain ⟨v, hv_eq⟩ := friendly_same_level hfr fun s ↦ minimalIntervalSet_subset ξ (hmemJ s)
  obtain ⟨v₀, hv₀, h0_in⟩ := mem_chainIntervalFinset_of_mem_minimal (hmemJ ⟨0, hfr.one_le_m⟩)
  have hv_same : v = v₀ := (hv_eq ⟨0, hfr.one_le_m⟩).2.symm.trans
    (suffixSum_snd_of_mem_chain hv₀ h0_in (hfr.bounds ⟨0, hfr.one_le_m⟩).2.2)
  subst hv_same
  have hsub : Finset.univ.image (fun s ↦ (kMinus s, kPlus s)) ⊆ chainIntervalFinset ξ v := by
    intro q hq; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v', hv', hq'⟩ := mem_chainIntervalFinset_of_mem_minimal (hmemJ s)
    have hvv' : v = v' := (hv_eq s).2.symm.trans
      (suffixSum_snd_of_mem_chain hv' hq' (hfr.bounds s).2.2)
    rwa [hvv']
  have heq_img := hcomp.2.2 (chainKMinus ξ v) (chainKPlus ξ v) (isFriendly_chain hv₀)
    (fun s' ↦ chain_mem_minimalIntervalSet hv₀ s') hsub
  refine ⟨v, ⟨hv₀, heq_img.symm⟩, fun v' ⟨hv', heq'⟩ ↦ ?_⟩
  by_contra hne
  have h0 : 0 < chainLength ξ v := by
    have := mem_repeatedValues_iff.mp hv₀; rw [chainLength_def]; lia
  have hq : (chainKMinus ξ v ⟨0, h0⟩, chainKPlus ξ v ⟨0, h0⟩) ∈ chainIntervalFinset ξ v :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact Finset.disjoint_left.mp (pairwiseDisjoint_chainIntervalFinset ξ hv₀ hv' (Ne.symm hne))
    hq (heq' ▸ heq_img ▸ hq)

/-! ### 4. Analytic Quotient `e(x)`, `N(x)`, and Propositions 2.2–2.3 -/

/-- Entire analytic quotient `e(x) = dslope Complex.exp 0 x`, satisfying `e(0) = 1` and
`e(x) = (exp x - 1) / x` for `x ≠ 0`. -/
noncomputable def expSlope (x : ℂ) : ℂ := dslope Complex.exp 0 x

/-- Definitional equation for `expSlope`. -/
theorem expSlope_def (x : ℂ) : expSlope x = dslope Complex.exp 0 x := by rfl

/-- Value `expSlope 0 = 1`. -/
@[simp]
theorem expSlope_zero : expSlope 0 = 1 := by rw [expSlope_def, dslope_same]; simp

/-- Formula `expSlope x = (exp x - 1) / x` for `x ≠ 0`. -/
theorem expSlope_of_ne_zero {x : ℂ} (hx : x ≠ 0) : expSlope x = (Complex.exp x - 1) / x := by
  rw [expSlope_def, dslope_of_ne _ hx, slope_def_field, sub_zero, Complex.exp_zero]

/-- Universal identity `x * expSlope x = exp x - 1` for all `x : ℂ`. -/
@[simp]
theorem mul_expSlope (x : ℂ) : x * expSlope x = Complex.exp x - 1 := by
  have h := sub_smul_dslope Complex.exp 0 x; simpa [expSlope_def] using h

/-- Analyticity of `expSlope` everywhere on `ℂ` (in particular at `0`). -/
theorem analyticAt_expSlope (z : ℂ) : AnalyticAt ℂ expSlope z := analyticAt_cexp.dslope 0

/-- Denominator polynomial
`ρ^-_{1, k_1^- - 1, -x} * (∏_{s=1}^m ρ^-_{k_s^- + 1, k_s^+, -x}) * ρ^+_{k_m^+ + 1, k, x}`
of `N(x)` in `(N(x))` (`1` when `m = 0`). -/
def friendlyDenom {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) (x : ℂ) : ℂ :=
  if hm : 1 ≤ m then
    rhoMinus ξ 1 (kMinus ⟨0, hm⟩ - 1) (-x) *
      (∏ s : Fin m, rhoMinus ξ (kMinus s + 1) (kPlus s) (-x)) *
      rhoPlus ξ (kPlus ⟨m - 1, by lia⟩ + 1) k x
  else 1

/-- Definitional equation for `friendlyDenom`. -/
theorem friendlyDenom_def {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) (x : ℂ) :
    friendlyDenom ξ kMinus kPlus x =
      if hm : 1 ≤ m then
        rhoMinus ξ 1 (kMinus ⟨0, hm⟩ - 1) (-x) *
          (∏ s : Fin m, rhoMinus ξ (kMinus s + 1) (kPlus s) (-x)) *
          rhoPlus ξ (kPlus ⟨m - 1, by lia⟩ + 1) k x
      else 1 := by rfl

/-- Formula for `friendlyDenom` when `1 ≤ m`. -/
theorem friendlyDenom_of_pos {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ)
    (hm : 1 ≤ m) (x : ℂ) :
    friendlyDenom ξ kMinus kPlus x =
      rhoMinus ξ 1 (kMinus ⟨0, hm⟩ - 1) (-x) *
        (∏ s : Fin m, rhoMinus ξ (kMinus s + 1) (kPlus s) (-x)) *
        rhoPlus ξ (kPlus ⟨m - 1, by lia⟩ + 1) k x := by
  rw [friendlyDenom_def]; split_ifs; rfl

/-- Rational function `N(x) = (friendlyDenom ξ kMinus kPlus x)⁻¹` in `(N(x))`. -/
noncomputable def friendlyN {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) (x : ℂ) : ℂ :=
  (friendlyDenom ξ kMinus kPlus x)⁻¹

/-- Definitional equation for `friendlyN`. -/
theorem friendlyN_def {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) (x : ℂ) :
    friendlyN ξ kMinus kPlus x = (friendlyDenom ξ kMinus kPlus x)⁻¹ := by rfl

/-- Evaluation formula for `friendlyN`. -/
@[simp, grind =]
theorem friendlyN_apply {k m : ℕ} (ξ : Fin k → ℂ) (kMinus kPlus : Fin m → ℕ) (x : ℂ) :
    friendlyN ξ kMinus kPlus x = (friendlyDenom ξ kMinus kPlus x)⁻¹ := by rfl

private lemma rhoMinus_eq_prod_sub {k : ℕ} (ξ : Fin k → ℂ) {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b)
    (hb : b ≤ k) (x : ℂ) :
    rhoMinus ξ a b (-x) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ a - 1 ≤ q.1 ∧ q.1 < b),
        (suffixSum ξ ⟨b, by lia⟩ - suffixSum ξ q + x) := by
  by_cases hlt : b < a
  · have hemp : Finset.univ.filter (fun q : Fin (k + 1) ↦ a - 1 ≤ q.1 ∧ q.1 < b) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]; lia
    rw [rhoMinus_of_lt _ hlt, hemp, Finset.prod_empty]
  · rw [rhoMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have hcard : (Finset.Icc a b).card = b - a + 1 := by rw [Nat.card_Icc]; lia
    have hprod_mul :
        (-1 : ℂ) ^ (b - a + 1) * ∏ r ∈ Finset.Icc a b,
            (-x + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ b), ξ j) =
          ∏ r ∈ Finset.Icc a b, ((-1 : ℂ) *
            (-x + ∑ j ∈ Finset.univ.filter
              (fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ b), ξ j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hprod_mul]
    refine Finset.prod_bij (fun r hr ↦ ⟨r - 1, by have := (Finset.mem_Icc.mp hr).2; lia⟩)
      (fun r hr ↦ by
        have := Finset.mem_Icc.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by lia, by lia⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have h1 := (Finset.mem_Icc.mp hr₁).1; have h2 := (Finset.mem_Icc.mp hr₂).1
        have hv := congrArg Fin.val h; dsimp at hv; lia)
      (fun q hq ↦ by
        have := (Finset.mem_filter.mp hq).2
        exact ⟨q.1 + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Fin.ext (by simp)⟩)
      fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    have hphi := phiForm_intervalFinset ξ (by lia : 1 ≤ r) hr'.2 hb
    rw [phiForm_apply] at hphi
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ b) =
        intervalFinset k r b := by ext j; simp [mem_intervalFinset_iff]
    rw [hfilt, hphi]; ring

private lemma rhoPlus_eq_prod_sub {k : ℕ} (ξ : Fin k → ℂ) {b : ℕ} (hb : b ≤ k) (x : ℂ) :
    rhoPlus ξ (b + 1) k x =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ b < q.1),
        (suffixSum ξ ⟨b, by lia⟩ - suffixSum ξ q + x) := by
  rw [rhoPlus_def]
  refine Finset.prod_bij (fun r hr ↦ ⟨r, by have := Finset.mem_Icc.mp hr; lia⟩)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hr).1⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
    (fun q hq ↦ ⟨q.1, Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hq).2, Nat.le_of_lt_succ q.2⟩,
      Fin.ext rfl⟩)
    fun r hr ↦ ?_
  have hr' := Finset.mem_Icc.mp hr
  have hphi := phiForm_intervalFinset ξ (by lia : 1 ≤ b + 1) hr'.1 hr'.2
  rw [phiForm_apply] at hphi
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ b + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r) =
      intervalFinset k (b + 1) r := by ext j; simp [mem_intervalFinset_iff]
  have hfin : (⟨b + 1 - 1, by lia⟩ : Fin (k + 1)) = ⟨b, by lia⟩ := Fin.ext (by simp)
  rw [hfilt, hphi, hfin]; ring

/-- Algebraic denominator identity: for a friendly chain exhausting `valueCluster ξ v`,
`friendlyDenom ξ kMinus kPlus x = ∏_{S q ≠ v} (v - S q + x)`. -/
theorem friendlyDenom_eq_prod_of_cluster {k m : ℕ} {ξ : Fin k → ℂ} {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus) {v : ℂ}
    (hval0 : suffixSum ξ ⟨kMinus ⟨0, hfr.one_le_m⟩ - 1,
      by have := hfr.bounds ⟨0, hfr.one_le_m⟩; lia⟩ = v)
    (hvals : ∀ s : Fin m, suffixSum ξ ⟨kPlus s, by have := hfr.bounds s; lia⟩ = v)
    (hcov : ∀ q : Fin (k + 1), suffixSum ξ q = v →
      q.1 = kMinus ⟨0, hfr.one_le_m⟩ - 1 ∨ ∃ s : Fin m, q.1 = kPlus s)
    (x : ℂ) :
    friendlyDenom ξ kMinus kPlus x =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ suffixSum ξ q ≠ v),
        (v - suffixSum ξ q + x) := by
  have hm := hfr.one_le_m; have hk := hfr.one_le_k
  have hb0 := hfr.bounds ⟨0, hm⟩; have hblast := hfr.bounds ⟨m - 1, by lia⟩
  rw [friendlyDenom_of_pos ξ kMinus kPlus hm x]
  have hL : rhoMinus ξ 1 (kMinus ⟨0, hm⟩ - 1) (-x) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ q.1 < kMinus ⟨0, hm⟩ - 1),
        (v - suffixSum ξ q + x) := by
    rw [rhoMinus_eq_prod_sub ξ le_rfl (Nat.zero_le _) (by lia) x, hval0]
    exact Finset.prod_congr (by ext q; simp) fun _ _ ↦ rfl
  have hM : (∏ s : Fin m, rhoMinus ξ (kMinus s + 1) (kPlus s) (-x)) =
      ∏ s : Fin m, ∏ q ∈ Finset.univ.filter
        (fun q : Fin (k + 1) ↦ kMinus s ≤ q.1 ∧ q.1 < kPlus s), (v - suffixSum ξ q + x) :=
    Finset.prod_congr rfl fun s _ ↦ by
      have hbs := hfr.bounds s
      rw [rhoMinus_eq_prod_sub ξ (by lia) (by lia) hbs.2.2 x, hvals s]
      exact Finset.prod_congr (by ext q; simp) fun _ _ ↦ rfl
  have hR : rhoPlus ξ (kPlus ⟨m - 1, by lia⟩ + 1) k x =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ kPlus ⟨m - 1, by lia⟩ < q.1),
        (v - suffixSum ξ q + x) := by
    rw [rhoPlus_eq_prod_sub ξ hblast.2.2 x, hvals ⟨m - 1, by lia⟩]
  rw [hL, hM, hR]
  let L : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun q : Fin (k + 1) ↦ q.1 < kMinus ⟨0, hm⟩ - 1
  let M : Fin m → Finset (Fin (k + 1)) := fun s ↦
    Finset.univ.filter fun q : Fin (k + 1) ↦ kMinus s ≤ q.1 ∧ q.1 < kPlus s
  let R : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun q : Fin (k + 1) ↦ kPlus ⟨m - 1, by lia⟩ < q.1
  have hM_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint M := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q hq1 hq2; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hfr.kPlus_lt_kMinus hlt; lia
    · have := hfr.kPlus_lt_kMinus hgt; lia
  have hL_disj_M : Disjoint L (Finset.univ.biUnion M) := by
    rw [Finset.disjoint_left]; intro q hqL hqM
    simp only [L, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hqL hqM
    obtain ⟨s, _⟩ := hqM; have := friendly_kMinus_zero_le hfr s; lia
  have hLR_disj : Disjoint (L ∪ Finset.univ.biUnion M) R := by
    rw [Finset.disjoint_left]; intro q hqLM hqR
    simp only [L, M, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hqLM hqR
    have h0last := (hb0.2.1).trans (friendly_kPlus_le_last hfr ⟨0, hm⟩)
    rcases hqLM with hqL | ⟨s, _⟩
    · lia
    · have := friendly_kPlus_le_last hfr s; lia
  have hpart : Finset.univ.filter (fun q : Fin (k + 1) ↦ suffixSum ξ q ≠ v) =
      (L ∪ Finset.univ.biUnion M) ∪ R := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, L, M, R]
    constructor
    · intro hne
      by_cases hlt0 : q.1 < kMinus ⟨0, hm⟩ - 1
      · exact Or.inl (Or.inl hlt0)
      · by_cases hgt : kPlus ⟨m - 1, by lia⟩ < q.1
        · exact Or.inr hgt
        · refine Or.inl (Or.inr ?_)
          have hq_ge : kMinus ⟨0, hm⟩ ≤ q.1 := by
            by_contra hlt
            have hqeq : q.1 = kMinus ⟨0, hm⟩ - 1 := by lia
            exact hne (by rw [show q = ⟨kMinus ⟨0, hm⟩ - 1, by lia⟩ from Fin.ext hqeq]; exact hval0)
          obtain ⟨s, hs1, hs2⟩ := friendly_cover_index hfr q.1 hq_ge (by lia)
          have hne_kp : q.1 ≠ kPlus s := fun h ↦ hne
            (by rw [show q = ⟨kPlus s, by have := hfr.bounds s; lia⟩ from Fin.ext h]; exact hvals s)
          exact ⟨s, hs1, by lia⟩
    · rintro ((hqL | ⟨s, hqs⟩) | hqR) heq <;> rcases hcov q heq with h0 | ⟨t, ht⟩
      · lia
      · have := friendly_kMinus_zero_le hfr t; have := hfr.bounds t; lia
      · have := friendly_kMinus_zero_le hfr s; lia
      · rcases lt_trichotomy t s with hlt | rfl | hgt
        · have := hfr.kPlus_lt_kMinus hlt; lia
        · lia
        · have := hfr.kPlus_lt_kMinus hgt; have := hfr.bounds t; lia
      · have := (hb0.2.1).trans (friendly_kPlus_le_last hfr ⟨0, hm⟩); lia
      · have := friendly_kPlus_le_last hfr t; lia
  rw [hpart, Finset.prod_union hLR_disj, Finset.prod_union hL_disj_M, Finset.prod_biUnion hM_disj]

/-- Denominator identity for the canonical complete friendly chain at `v ∈ repeatedValues ξ`. -/
theorem friendlyDenom_chain_eq_prod {k : ℕ} (ξ : Fin k → ℂ) {v : ℂ} (hv : v ∈ repeatedValues ξ)
    (x : ℂ) :
    friendlyDenom ξ (chainKMinus ξ v) (chainKPlus ξ v) x =
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ suffixSum ξ q ≠ v),
        (v - suffixSum ξ q + x) := by
  have hfr := isFriendly_chain hv
  have hcov : ∀ q : Fin (k + 1), suffixSum ξ q = v →
      q.1 = chainKMinus ξ v ⟨0, hfr.one_le_m⟩ - 1 ∨
        ∃ s : Fin (chainLength ξ v), q.1 = chainKPlus ξ v s := by
    intro q hq
    obtain ⟨u, hu⟩ : q ∈ Set.range (chainNode ξ v) := by
      rw [chainNode_def, Finset.range_orderEmbOfFin]; exact mem_valueCluster_iff.mpr hq
    by_cases hu0 : u.1 = 0
    · left
      have heq : (⟨0, chain_cast_lt_card ⟨0, hfr.one_le_m⟩⟩ : Fin (valueCluster ξ v).card) = u :=
        Fin.ext hu0.symm
      rw [chainKMinus_def _ _ _ (chain_cast_lt_card _), heq, hu]; lia
    · right
      have hus : u.1 - 1 < chainLength ξ v := by rw [chainLength_def]; have := u.2; lia
      have hus1 : (⟨u.1 - 1, hus⟩ : Fin (chainLength ξ v)).1 + 1 < (valueCluster ξ v).card := by
        have := u.2; dsimp; lia
      refine ⟨⟨u.1 - 1, hus⟩, ?_⟩
      have heq : (⟨(⟨u.1 - 1, hus⟩ : Fin (chainLength ξ v)).1 + 1, hus1⟩ :
          Fin (valueCluster ξ v).card) = u := Fin.ext (by dsimp; lia)
      rw [chainKPlus_def _ _ _ hus1, heq, hu]
  exact friendlyDenom_eq_prod_of_cluster hfr (chainKMinus_suffixSum hv _)
    (fun s ↦ chainKPlus_suffixSum hv s) hcov x

/-- Nonvanishing of `friendlyDenom` at `x = 0` for any complete friendly chain
`v ∈ repeatedValues ξ`. -/
theorem friendlyDenom_chain_zero_ne_zero {k : ℕ} (ξ : Fin k → ℂ) {v : ℂ}
    (hv : v ∈ repeatedValues ξ) :
    friendlyDenom ξ (chainKMinus ξ v) (chainKPlus ξ v) 0 ≠ 0 := by
  rw [friendlyDenom_chain_eq_prod ξ hv 0, Finset.prod_ne_zero_iff]
  intro q hq; rw [add_zero, sub_ne_zero]; exact (Finset.mem_filter.mp hq).2.symm

/-- Analyticity of `friendlyN` at `0` for any complete friendly chain `v ∈ repeatedValues ξ`. -/
theorem analyticAt_friendlyN_chain {k : ℕ} (ξ : Fin k → ℂ) {v : ℂ} (hv : v ∈ repeatedValues ξ) :
    AnalyticAt ℂ (friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v)) 0 := by
  have hden_eq : friendlyDenom ξ (chainKMinus ξ v) (chainKPlus ξ v) =
      fun x : ℂ ↦ ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ suffixSum ξ q ≠ v),
        (v - suffixSum ξ q + x) := funext fun x ↦ friendlyDenom_chain_eq_prod ξ hv x
  have hden_an : AnalyticAt ℂ (friendlyDenom ξ (chainKMinus ξ v) (chainKPlus ξ v)) 0 := by
    rw [hden_eq]; fun_prop
  exact hden_an.inv (friendlyDenom_chain_zero_ne_zero ξ hv)

private lemma iteratedDeriv_id_mul_zero {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℂ}
    (hg : ContDiffAt ℂ m g 0) :
    iteratedDeriv m (fun x : ℂ ↦ x * g x) 0 = (m : ℂ) * iteratedDeriv (m - 1) g 0 := by
  have hid : ContDiffAt ℂ m (fun x : ℂ ↦ x) 0 := by fun_prop
  rw [show (fun x : ℂ ↦ x * g x) = (fun x : ℂ ↦ x) * g from rfl, iteratedDeriv_mul hid hg,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by lia : 1 < m + 1))]
  have hrest : ∑ i ∈ (Finset.range (m + 1)).erase 1,
      (m.choose i : ℂ) * iteratedDeriv i (fun x : ℂ ↦ x) 0 * iteratedDeriv (m - i) g 0 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [show (fun x : ℂ ↦ x) = id from rfl, iteratedDeriv_id]
      simp [(Finset.mem_erase.mp hi).1]
  rw [hrest, add_zero, show (fun x : ℂ ↦ x) = id from rfl, iteratedDeriv_id]
  simp [Nat.choose_one_right]

/-- **Proposition 2.3 (`\ref{prop:Phi_k}`)**: for any `1 ≤ k` and `ξ ∈ (2π i ℤ)^k`, `Φ_k(ξ)` equals
the sum over the complete friendly chains in `\mathcal{J}` of
`(1 / (m_j - 1)!) ∂_x^{m_j - 1}|_{x=0} (e(x) N_j(x))`. -/
theorem PhiFunc_eq_sum_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {ξ : Fin k → ℂ}
    (hξ : IsLatticePoint ξ) :
    PhiFunc ξ =
      ∑ v ∈ repeatedValues ξ,
        (((chainLength ξ v - 1).factorial : ℂ)⁻¹) *
          iteratedDeriv (chainLength ξ v - 1)
            (fun x : ℂ ↦
              expSlope x * friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v) x) 0 := by
  classical
  let V := (Finset.univ : Finset (Fin (k + 1))).image (suffixSum ξ)
  have hphi := phiIterAux_eq_sum_iteratedDeriv k ξ 1
  have hconst := sum_residue_const_zero (suffixSum ξ)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by lia))] at hconst
  rw [PhiFunc_def, hphi, ← sub_zero (∑ v ∈ V, _)]
  nth_rw 2 [← hconst]; rw [← Finset.sum_sub_distrib]
  have hterm : ∀ v ∈ V,
      (((((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1).factorial :
          ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1)
          (fun x : ℂ ↦ Complex.exp (((1 : ℝ) : ℂ) * (v + x)) /
            ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r ≠ v),
              (v - suffixSum ξ r + x)) 0 -
      (((((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1).factorial :
          ℂ))⁻¹) *
        iteratedDeriv ((Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r = v)).card - 1)
          (fun x : ℂ ↦ 1 /
            ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ suffixSum ξ r ≠ v),
              (v - suffixSum ξ r + x)) 0 =
      if v ∈ repeatedValues ξ then
        (((chainLength ξ v - 1).factorial : ℂ)⁻¹) * iteratedDeriv (chainLength ξ v - 1)
          (fun x : ℂ ↦ expSlope x * friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v) x) 0
      else 0 := by
    intro v hv; obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hv; set v := suffixSum ξ r₀
    let Q : ℂ → ℂ := fun x ↦
      ∏ q ∈ Finset.univ.filter (fun q : Fin (k + 1) ↦ suffixSum ξ q ≠ v), (v - suffixSum ξ q + x)
    have hQ0 : Q 0 ≠ 0 := by
      simp only [Q, add_zero, Finset.prod_ne_zero_iff]
      intro q hq; exact sub_ne_zero.mpr (Finset.mem_filter.mp hq).2.symm
    have hQan : AnalyticAt ℂ Q 0 := by dsimp only [Q]; fun_prop
    have hf_cd : ∀ n : ℕ, ContDiffAt ℂ n
        (fun x : ℂ ↦ Complex.exp (((1 : ℝ) : ℂ) * (v + x)) / Q x) 0 := fun n ↦
      ((AnalyticAt.cexp (by fun_prop)).div hQan hQ0).contDiffAt
    have hg_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun x : ℂ ↦ (1 : ℂ) / Q x) 0 := fun n ↦
      (analyticAt_const.div hQan hQ0).contDiffAt
    have hexp_v : Complex.exp v = 1 := exp_suffixSum_eq_one_of_isLatticePoint hξ r₀
    have hsub_fn : (fun x : ℂ ↦ Complex.exp (((1 : ℝ) : ℂ) * (v + x)) / Q x) -
        (fun x : ℂ ↦ (1 : ℂ) / Q x) = fun x : ℂ ↦ (Complex.exp x - 1) / Q x := funext fun x ↦ by
      simp only [Pi.sub_apply, Complex.ofReal_one, one_mul, Complex.exp_add, hexp_v, sub_div]
    change (((((valueCluster ξ v).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((valueCluster ξ v).card - 1) _ 0 -
      (((((valueCluster ξ v).card - 1).factorial : ℂ))⁻¹) *
        iteratedDeriv ((valueCluster ξ v).card - 1) _ 0 = _
    rw [← mul_sub, ← iteratedDeriv_sub (hf_cd _) (hg_cd _), hsub_fn]
    by_cases hrep : v ∈ repeatedValues ξ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrep h)]
      have hlen_pos : 1 ≤ chainLength ξ v := by
        rw [chainLength_def]; exact Nat.le_sub_one_of_lt (mem_repeatedValues_iff.mp hrep)
      have hcard_eq : (valueCluster ξ v).card - 1 = chainLength ξ v := rfl
      rw [hcard_eq]
      have hfn_eq : (fun x : ℂ ↦ (Complex.exp x - 1) / Q x) =
          fun x : ℂ ↦ x * (expSlope x * friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v) x) :=
        funext fun x ↦ by
          rw [div_eq_mul_inv, friendlyN_apply, friendlyDenom_chain_eq_prod ξ hrep x,
            ← mul_expSlope x, mul_assoc]
      have hg_an : AnalyticAt ℂ
          (fun x : ℂ ↦ expSlope x * friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v) x) 0 :=
        (analyticAt_expSlope 0).mul (analyticAt_friendlyN_chain ξ hrep)
      rw [hfn_eq, iteratedDeriv_id_mul_zero hlen_pos hg_an.contDiffAt, ← mul_assoc]
      congr 1
      have hne0 : (chainLength ξ v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have hsucc : chainLength ξ v = (chainLength ξ v - 1) + 1 := by lia
      nth_rw 1 [hsucc]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsucc, mul_inv,
        mul_comm ((chainLength ξ v : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrep)]
      have hcard1 : (valueCluster ξ v).card = 1 := by
        have hpos : 0 < (valueCluster ξ v).card :=
          Finset.card_pos.mpr ⟨r₀, mem_valueCluster_iff.mpr rfl⟩
        have hlt2 : ¬ 2 ≤ (valueCluster ξ v).card := fun h ↦ hrep (mem_repeatedValues_iff.mpr h)
        lia
      rw [hcard1, Nat.sub_self, iteratedDeriv_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun v hv ↦ ?_]
  have hpos : 0 < (valueCluster ξ v).card := by have := mem_repeatedValues_iff.mp hv; lia
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, mem_valueCluster_iff.mp hr⟩

/-- **Proposition 2.2 (`\ref{prop:Phi=}`)**: when `\mathcal{K}_ξ` is generated by a friendly
collection of intervals `I(k_s^-, k_s^+)` (`1 ≤ s ≤ m`),
`Φ_k(ξ) = (1 / (m - 1)!) ∂_x^{m-1}|_{x=0} (e(x) N(x))`. -/
theorem PhiFunc_eq_iteratedDeriv_of_friendly {k m : ℕ} {ξ : Fin k → ℂ}
    (hξ : IsLatticePoint ξ) {kMinus kPlus : Fin m → ℕ}
    (hfr : IsFriendly (k := k) kMinus kPlus)
    (hgen : IsResonanceGeneratedBy ξ (fun s ↦ intervalFinset k (kMinus s) (kPlus s))) :
    PhiFunc ξ =
      (((m - 1).factorial : ℂ)⁻¹) *
        iteratedDeriv (m - 1) (fun x : ℂ ↦ expSlope x * friendlyN ξ kMinus kPlus x) 0 := by
  have hk := hfr.one_le_k; have hm := hfr.one_le_m
  let G : Fin m → Finset (Fin k) := fun s ↦ intervalFinset k (kMinus s) (kPlus s)
  obtain ⟨v, hval⟩ := friendly_same_level hfr fun s ↦ by
    have hb := hfr.bounds s
    exact mem_resIntervalFinset_iff.mpr ⟨hb.1, hb.2.1, hb.2.2, mem_resonanceSet_iff.mp (hgen.1 s)⟩
  let r : Fin (m + 1) → Fin (k + 1) := Fin.cases
    ⟨kMinus ⟨0, hm⟩ - 1, by have := hfr.bounds ⟨0, hm⟩; lia⟩
    fun s ↦ ⟨kPlus s, by have := hfr.bounds s; lia⟩
  have hr_strict : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    cases hi : i.1 with
    | zero =>
      have hb := hfr.bounds ⟨0, hm⟩
      rw [show i.castSucc = 0 from Fin.ext hi,
        show i.succ = Fin.succ ⟨0, hm⟩ from Fin.ext (by simp [hi])]
      exact Fin.mk_lt_mk.mpr (by dsimp [r]; lia)
    | succ j =>
      have hstep := hfr.step ⟨j, by lia⟩ (by lia); have hb := hfr.bounds ⟨j + 1, by lia⟩
      rw [show i.castSucc = Fin.succ ⟨j, by lia⟩ from Fin.ext (by simp [hi]),
        show i.succ = Fin.succ ⟨j + 1, by lia⟩ from Fin.ext (by simp [hi])]
      dsimp only [r]; simp only [Fin.cases_succ]; exact Fin.mk_lt_mk.mpr (by lia)
  have hr_val : ∀ i : Fin (m + 1), suffixSum ξ (r i) = v :=
    Fin.cases (hval ⟨0, hm⟩).1 fun s ↦ (hval s).2
  have hpair_in_range : ∀ q₁ q₂ : Fin (k + 1), q₁ < q₂ → suffixSum ξ q₁ = suffixSum ξ q₂ →
      q₁ ∈ Set.range r ∧ q₂ ∈ Set.range r := by
    intro q₁ q₂ hqlt hqeq
    let K := intervalFinset k (q₁.1 + 1) q₂.1
    have hK_res : K ∈ resonanceSet ξ := by
      rw [mem_resonanceSet_iff, phiForm_intervalFinset ξ (by lia) (by lia)
        (Nat.le_of_lt_succ q₂.2), sub_eq_zero]; exact hqeq
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hgen.2.2 K hK_res)
    have hK_sub_union : K ⊆ intervalFinset k (kMinus ⟨0, hm⟩) (kPlus ⟨m - 1, by lia⟩) := by
      intro j hjK
      have hj_val := congrArg (fun L : (Fin k → ℂ) →ₗ[ℂ] ℂ ↦ L (Pi.single j (1 : ℂ))) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, phiForm_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd hjK h)] at hj_val
      have hne_zero : ∃ s : Fin m, j ∈ G s := by
        by_contra hnone; push Not at hnone
        have hzero : ∑ s : Fin m, c s * (if j ∈ G s then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hnone s)), mul_zero]
        rw [hzero] at hj_val; exact one_ne_zero hj_val.symm
      obtain ⟨s, hs⟩ := hne_zero
      rw [← hfr.biUnion_eq]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hs⟩
    have hbounds : kMinus ⟨0, hm⟩ - 1 ≤ q₁.1 ∧ q₂.1 ≤ kPlus ⟨m - 1, by lia⟩ := by
      have h1 := mem_intervalFinset_iff.mp (hK_sub_union
        ((mem_intervalFinset_iff (j := (⟨q₁.1, by lia⟩ : Fin k))).mpr ⟨le_rfl, by lia⟩))
      have h2 := mem_intervalFinset_iff.mp (hK_sub_union
        ((mem_intervalFinset_iff (j := (⟨q₂.1 - 1, by lia⟩ : Fin k))).mpr ⟨by lia, by lia⟩))
      lia
    have hdichot : ∀ s : Fin m, (∀ j ∈ G s, j ∈ K) ∨ (∀ j ∈ G s, j ∉ K) := fun s ↦ by
      have hval_on : ∀ j ∈ G s, c s = if j ∈ K then (1 : ℂ) else 0 := fun j hj ↦ by
        have h := linear_comb_phiForm_single hfr c hc s hj; rwa [phiForm_single] at h
      have hbs := hfr.bounds s
      let j₀ : Fin k := ⟨kMinus s - 1, by lia⟩
      have hj₀ : j₀ ∈ G s := mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩
      by_cases hj₀K : j₀ ∈ K
      · left; intro j hj; have h := (hval_on j₀ hj₀).symm.trans (hval_on j hj)
        by_contra hnot; split_ifs at h; exact one_ne_zero h
      · right; intro j hj hjK; have h := (hval_on j₀ hj₀).symm.trans (hval_on j hj)
        split_ifs at h; exact one_ne_zero h.symm
    have hnot_strict : ∀ q : Fin (k + 1),
        (∀ s : Fin m, ¬ (kMinus s - 1 < q.1 ∧ q.1 < kPlus s)) →
        kMinus ⟨0, hm⟩ - 1 ≤ q.1 → q.1 ≤ kPlus ⟨m - 1, by lia⟩ → q ∈ Set.range r := by
      intro q hns hlo hhi
      by_cases hq0 : q.1 = kMinus ⟨0, hm⟩ - 1
      · exact ⟨0, Fin.ext hq0.symm⟩
      · obtain ⟨s, hs1, hs2⟩ := friendly_cover_index hfr q.1 (by lia) hhi
        by_cases heq : q.1 = kPlus s
        · exact ⟨Fin.succ s, Fin.ext heq.symm⟩
        · exact absurd ⟨by lia, by lia⟩ (hns s)
    refine ⟨hnot_strict q₁ (fun s ⟨h1, h2⟩ ↦ ?_) hbounds.1 (by lia),
      hnot_strict q₂ (fun s ⟨h1, h2⟩ ↦ ?_) (by lia) hbounds.2⟩ <;> have hbs := hfr.bounds s
    · rcases hdichot s with hall | hnone
      · exact (by rw [mem_intervalFinset_iff]; lia : (⟨q₁.1 - 1, by lia⟩ : Fin k) ∉ K)
          (hall _ (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩))
      · exact hnone ⟨q₁.1, by lia⟩ (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩)
          (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩)
    · rcases hdichot s with hall | hnone
      · exact (by rw [mem_intervalFinset_iff]; lia : (⟨q₂.1, by lia⟩ : Fin k) ∉ K)
          (hall _ (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩))
      · exact hnone ⟨q₂.1 - 1, by lia⟩ (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩)
          (mem_intervalFinset_iff.mpr ⟨by lia, by lia⟩)
  have hclust : valueCluster ξ v = Finset.univ.image r := by
    ext q; rw [mem_valueCluster_iff, Finset.mem_image]; constructor
    · intro hq; by_cases hq0 : q = r 0
      · exact ⟨0, Finset.mem_univ _, hq0.symm⟩
      · rcases lt_or_gt_of_ne hq0 with hlt | hgt
        · obtain ⟨⟨i, hi⟩, -⟩ := hpair_in_range q (r 0) hlt (hq.trans (hr_val 0).symm)
          exact ⟨i, Finset.mem_univ _, hi⟩
        · obtain ⟨-, ⟨i, hi⟩⟩ := hpair_in_range (r 0) q hgt ((hr_val 0).trans hq.symm)
          exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, _, rfl⟩; exact hr_val i
  have hrep_v : v ∈ repeatedValues ξ := by
    rw [mem_repeatedValues_iff, hclust, Finset.card_image_of_injective _ hr_strict.injective,
      Finset.card_univ, Fintype.card_fin]; lia
  have hrep_eq : repeatedValues ξ = {v} := by
    ext v'; rw [Finset.mem_singleton]; constructor
    · intro hv'; rw [mem_repeatedValues_iff] at hv'
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ :=
        Finset.one_lt_card.mp (by lia : 1 < (valueCluster ξ v').card)
      rw [mem_valueCluster_iff] at hq₁ hq₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨⟨i, rfl⟩, -⟩ := hpair_in_range q₁ q₂ hlt (hq₁.trans hq₂.symm)
        exact hq₁.symm.trans (hr_val i)
      · obtain ⟨⟨i, rfl⟩, -⟩ := hpair_in_range q₂ q₁ hgt (hq₂.trans hq₁.symm)
        exact hq₂.symm.trans (hr_val i)
    · rintro rfl; exact hrep_v
  have hlen_eq : chainLength ξ v = m := by
    rw [chainLength_def, hclust, Finset.card_image_of_injective _ hr_strict.injective,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hdenom_eq : friendlyDenom ξ (chainKMinus ξ v) (chainKPlus ξ v) =
      friendlyDenom ξ kMinus kPlus := funext fun x ↦ by
    rw [friendlyDenom_chain_eq_prod ξ hrep_v x]; symm
    refine friendlyDenom_eq_prod_of_cluster hfr (hval ⟨0, hm⟩).1 (fun s ↦ (hval s).2)
      (fun q hq ↦ ?_) x
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (by rw [← hclust, mem_valueCluster_iff]; exact hq)
    exact Fin.cases (Or.inl rfl) (fun s ↦ Or.inr ⟨s, rfl⟩) i
  have hN_eq : friendlyN ξ (chainKMinus ξ v) (chainKPlus ξ v) = friendlyN ξ kMinus kPlus :=
    funext fun x ↦ by rw [friendlyN_apply, friendlyN_apply, hdenom_eq]
  rw [PhiFunc_eq_sum_iteratedDeriv hk hξ, hrep_eq, Finset.sum_singleton, hN_eq, hlen_eq]

end Papers.arxiv_2112_15063
