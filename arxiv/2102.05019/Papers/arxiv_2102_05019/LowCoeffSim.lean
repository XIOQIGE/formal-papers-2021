module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_05019.StabbingToCP
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial Simulation of Low-Coefficient Stabbing Planes by Cutting Planes

This module formalizes Section 3.2 (`CPSimLowCoefficientSP.tex`) of `arXiv:2102.05019`:

## Main definitions

* `IsDiamBounded`, `polytopeDiam`: Euclidean diameter of a polytope in `ℝ^n`.
* `HasBoundedSP`: existence of a Stabbing Planes refutation of a CNF formula with bounded leaf
  count and bounded query coefficients.

## Main results

* `low_coefficients_small_diam_counterexample`: explicit counterexample on `P = [1/5, 4/5] ⊆ ℝ¹`
  showing that the paper's unadjusted bound `s (c · d(P) √n)^{log₂ s}` fails when
  `c · d(P) √n < 1`, motivating the sharp repair base `c · d(P) √n + 1`.
* `sp_to_facelikeSP_low_coeff`: every SP refutation of size `s` and max coefficient `≤ c` for a
  polytope of diameter `≤ D` converts into a Facelike SP refutation of size at most
  `s · (c · D · √n + 1)^{log₂ s}` (`thm:low-coefficients`, `CPSimLowCoefficientSP.tex:5-41`).
* `sp_to_cp_quasipoly`: every SP refutation of a CNF formula on `n` variables of size `s` and
  max coefficient `≤ c` converts into a Cutting Planes refutation of size at most
  `(3n + 4) · s · (c n + 1)^{log₂ s}` (`thm:quasipoly-simulation`,
  `CPSimLowCoefficientSP.tex:43-47`).
* `spStar_not_automatable_of_cp_reduction`: conditional non-automatability transfer for `SP*`
  (`cor:non-automatability`, `CPSimLowCoefficientSP.tex:50-54`, correcting the literal typo
  "`P ≠ NP`" at line 53 to "`P = NP`").
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Cslib.Complexity Finset Matrix

/-! ### Polytope Diameter and Cauchy–Schwarz Slab Bound -/

/-- A subset `P ⊆ ℝ^n` has Euclidean diameter at most `D` (`0 ≤ D`). -/
@[expose] def IsDiamBounded {n : ℕ} (P : Set (Fin n → ℝ)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x ∈ P, ∀ y ∈ P, Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) ≤ D

/-- The Euclidean diameter `d(P) = sup_{x, y ∈ P} ‖x - y‖₂` of a subset `P ⊆ ℝ^n`. -/
noncomputable def polytopeDiam {n : ℕ} (P : Set (Fin n → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, r = Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2)}

theorem isDiamBounded_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} {D : ℝ}
    (hPQ : P ⊆ Q) (hQ : IsDiamBounded Q D) : IsDiamBounded P D :=
  ⟨hQ.1, fun x hx y hy => hQ.2 x (hPQ hx) y (hPQ hy)⟩

theorem isDiamBounded_unitCube (n : ℕ) :
    IsDiamBounded (polyOfSystem (unitCubeIneqs n)) (Real.sqrt n) := by
  refine ⟨Real.sqrt_nonneg _, fun x hx y hy => ?_⟩
  have hx' := mem_polyOfSystem_unitCubeIneqs_iff.1 hx
  have hy' := mem_polyOfSystem_unitCubeIneqs_iff.1 hy
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, (x i - y i) ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hx' i
        have h2 := hy' i
        have habs : |x i - y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (x i - y i)]
    _ = (n : ℝ) := by simp

theorem isDiamBounded_cnfSystem {n : ℕ} (φ : CNF (Fin n)) :
    IsDiamBounded (polyOfSystem (cnfSystem φ)) (Real.sqrt n) :=
  isDiamBounded_mono (polyOfSystem_mono fun _ hI => List.mem_append_left _ hI)
    (isDiamBounded_unitCube n)

theorem isDiamBounded_polytopeDiam {n : ℕ} {P : Set (Fin n → ℝ)} {D : ℝ}
    (hD : IsDiamBounded P D) : IsDiamBounded P (polytopeDiam P) := by
  by_cases hne : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hS_ne : {r : ℝ | ∃ x ∈ P, ∃ y ∈ P,
        r = Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2)}.Nonempty :=
      ⟨0, x₀, hx₀, x₀, hx₀, by simp⟩
    have hS_bdd : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P,
        r = Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2)} :=
      ⟨D, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hD.2 x hx y hy⟩
    refine ⟨le_csSup hS_bdd ⟨x₀, hx₀, x₀, hx₀, by simp⟩, fun x hx y hy =>
      le_csSup hS_bdd ⟨x, hx, y, hy, rfl⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : polytopeDiam (∅ : Set (Fin n → ℝ)) = 0 := by
      simp [polytopeDiam]
    exact ⟨h0.symm.le, fun _ hx => hx.elim⟩

/-- Cauchy–Schwarz slab width bound: on any set of Euclidean diameter at most `D`, an integer
linear functional `a·x` with `‖a‖_∞ ≤ c` varies by at most `c · D · √n`. -/
theorem evalReal_sub_le_of_diam {n c : ℕ} {P : Set (Fin n → ℝ)} {D : ℝ}
    (hD : IsDiamBounded P D) {q : Ineq (Fin n)} (hc : maxCoeffIneq q ≤ c)
    {x y : Fin n → ℝ} (hx : x ∈ P) (hy : y ∈ P) :
    evalReal q y - evalReal q x ≤ (c : ℝ) * D * Real.sqrt n := by
  have hdiff : evalReal q y - evalReal q x = ∑ i : Fin n, (q.coeff i : ℝ) * (y i - x i) := by
    simp only [evalReal_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hdiff]
  have hcs : (∑ i : Fin n, (q.coeff i : ℝ) * (y i - x i)) ≤
      Real.sqrt (∑ i : Fin n, (q.coeff i : ℝ) ^ 2) *
      Real.sqrt (∑ i : Fin n, (y i - x i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => (q.coeff i : ℝ)) (fun i => y i - x i)
    have h1 : 0 ≤ ∑ i : Fin n, (q.coeff i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin n, (y i - x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ i : Fin n, (q.coeff i : ℝ) * (y i - x i)
        ≤ Real.sqrt ((∑ i : Fin n, (q.coeff i : ℝ) * (y i - x i)) ^ 2) :=
          Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((∑ i : Fin n, (q.coeff i : ℝ) ^ 2) * ∑ i : Fin n, (y i - x i) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : Fin n, (q.coeff i : ℝ) ^ 2) *
            Real.sqrt (∑ i : Fin n, (y i - x i) ^ 2) := Real.sqrt_mul h1 _
  have hnorm_a : Real.sqrt (∑ i : Fin n, (q.coeff i : ℝ) ^ 2) ≤ (c : ℝ) * Real.sqrt n := by
    have hle : ∑ i : Fin n, (q.coeff i : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) := by
      calc ∑ i : Fin n, (q.coeff i : ℝ) ^ 2
          ≤ ∑ _i : Fin n, (c : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle_nat : (q.coeff i).natAbs ≤ c := (natAbs_coeff_le_maxCoeffIneq q i).trans hc
            have hle_abs : |(q.coeff i : ℝ)| ≤ (c : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]
              exact_mod_cast hle_nat
            nlinarith [sq_abs (q.coeff i : ℝ), abs_nonneg (q.coeff i : ℝ)]
        _ = (n : ℝ) * (c : ℝ) ^ 2 := by simp
        _ = (c : ℝ) ^ 2 * (n : ℝ) := mul_comm _ _
    calc Real.sqrt (∑ i : Fin n, (q.coeff i : ℝ) ^ 2)
        ≤ Real.sqrt ((c : ℝ) ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((c : ℝ) ^ 2) * Real.sqrt n := Real.sqrt_mul (sq_nonneg _) _
      _ = (c : ℝ) * Real.sqrt n := by rw [Real.sqrt_sq (Nat.cast_nonneg c)]
  have hdist : Real.sqrt (∑ i : Fin n, (y i - x i) ^ 2) ≤ D := hD.2 y hy x hx
  calc ∑ i : Fin n, (q.coeff i : ℝ) * (y i - x i)
      ≤ Real.sqrt (∑ i : Fin n, (q.coeff i : ℝ) ^ 2) *
          Real.sqrt (∑ i : Fin n, (y i - x i) ^ 2) := hcs
    _ ≤ ((c : ℝ) * Real.sqrt n) * D :=
        mul_le_mul hnorm_a hdist (Real.sqrt_nonneg _) (by positivity)
    _ = (c : ℝ) * D * Real.sqrt n := by ring

/-! ### Counterexample to the Unadjusted Bound of `thm:low-coefficients` -/

/-- **Counterexample to the unadjusted bound in `thm:low-coefficients`
(`CPSimLowCoefficientSP.tex:5-11`)**: On `P = [1/5, 4/5] ⊆ ℝ¹` (`n = 1`, `d(P) = 3/5`), there is
an SP refutation `T` with `s = 2` leaves and max coefficient `c = 1`, for which the paper's
unadjusted bound `s · (c · d(P) √n)^{log₂ s}` evaluates to `6/5 < 2`, whereas every SP
refutation of `P` requires at least `2` leaves since `P` is nonempty. -/
theorem low_coefficients_small_diam_counterexample :
    ∃ (Γ : List (Ineq (Fin 1))) (T : SPTree 1),
      T.IsRefutation Γ ∧
      T.leafCount = 2 ∧
      T.maxCoeff = 1 ∧
      polytopeDiam (polyOfSystem Γ) = 3 / 5 ∧
      ∀ T' : SPTree 1, T'.IsRefutation Γ →
        (T.leafCount : ℝ) *
          ((T.maxCoeff : ℝ) * polytopeDiam (polyOfSystem Γ) * Real.sqrt 1) ^
            (Real.logb 2 (T.leafCount : ℝ)) < (T'.leafCount : ℝ) := by
  let Γ : List (Ineq (Fin 1)) := [⟨Finsupp.single 0 5, 1⟩, ⟨Finsupp.single 0 (-5), -4⟩]
  let q : Ineq (Fin 1) := ⟨Finsupp.single 0 1, 1⟩
  let T : SPTree 1 := .branch q .leaf .leaf
  have hmemΓ : ∀ x : Fin 1 → ℝ, x ∈ polyOfSystem Γ ↔ (1 / 5 : ℝ) ≤ x 0 ∧ x 0 ≤ 4 / 5 := by
    intro x
    simp only [mem_polyOfSystem, Γ, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, holdsReal_iff, evalReal_eq_sum, Fin.sum_univ_one,
      Finsupp.single_eq_same,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    constructor <;> intro h <;> constructor <;> linarith
  have hTref : T.IsRefutation Γ := by
    refine ⟨?_, ?_⟩
    · rw [SPTree.isRefutation_leaf, isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
      ext x
      simp only [Set.mem_inter_iff, hmemΓ, mem_halfspaceOfIneq,
        holdsReal_intNeg_iff, evalReal_eq_sum, q, Fin.sum_univ_one, Finsupp.single_eq_same,
        Int.cast_one,
        one_mul, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩
      linarith
    · rw [SPTree.isRefutation_leaf, isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
      ext x
      simp only [Set.mem_inter_iff, hmemΓ, mem_halfspaceOfIneq, holdsReal_iff,
        evalReal_eq_sum, q, Fin.sum_univ_one, Finsupp.single_eq_same, Int.cast_one, one_mul,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, h2⟩
      linarith
  have hTmax : T.maxCoeff = 1 := by
    simp [T, q, maxCoeffIneq_eq_sup]
  have hdiam : polytopeDiam (polyOfSystem Γ) = 3 / 5 := by
    have hle : IsDiamBounded (polyOfSystem Γ) (3 / 5) := by
      refine ⟨by norm_num, fun x hx y hy => ?_⟩
      have hx' := (hmemΓ x).1 hx
      have hy' := (hmemΓ y).1 hy
      simp only [Fin.sum_univ_one]
      rw [Real.sqrt_sq_eq_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hS_ne : {r : ℝ | ∃ x ∈ polyOfSystem Γ, ∃ y ∈ polyOfSystem Γ,
        r = Real.sqrt (∑ i : Fin 1, (x i - y i) ^ 2)}.Nonempty :=
      ⟨3 / 5, fun _ => 4 / 5, (hmemΓ _).2 (by norm_num), fun _ => 1 / 5,
        (hmemΓ _).2 (by norm_num), by
          simp only [Fin.sum_univ_one]
          rw [show (4 / 5 : ℝ) - 1 / 5 = 3 / 5 by norm_num, Real.sqrt_sq (by norm_num)]⟩
    have hS_bdd : BddAbove {r : ℝ | ∃ x ∈ polyOfSystem Γ, ∃ y ∈ polyOfSystem Γ,
        r = Real.sqrt (∑ i : Fin 1, (x i - y i) ^ 2)} :=
      ⟨3 / 5, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hle.2 x hx y hy⟩
    refine le_antisymm (csSup_le hS_ne fun _ ⟨x, hx, y, hy, hr⟩ => hr ▸ hle.2 x hx y hy) ?_
    exact le_csSup hS_bdd ⟨fun _ => 4 / 5, (hmemΓ _).2 (by norm_num), fun _ => 1 / 5,
      (hmemΓ _).2 (by norm_num), by
        simp only [Fin.sum_univ_one]
        rw [show (4 / 5 : ℝ) - 1 / 5 = 3 / 5 by norm_num, Real.sqrt_sq (by norm_num)]⟩
  refine ⟨Γ, T, hTref, rfl, hTmax, hdiam, fun T' hT'ref => ?_⟩
  have hT'ge2 : 2 ≤ T'.leafCount := by
    cases T' with
    | leaf =>
      exfalso
      have hempty := polyOfSystem_eq_empty_of_isFarkasRefutation hT'ref
      have hmid : (fun _ : Fin 1 => (1 / 2 : ℝ)) ∈ polyOfSystem Γ := (hmemΓ _).2 (by norm_num)
      rw [hempty] at hmid
      exact hmid
    | branch _ l r =>
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [SPTree.leafCount_branch]
      omega
  have hT'R : (2 : ℝ) ≤ (T'.leafCount : ℝ) := by exact_mod_cast hT'ge2
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [show T.leafCount = 2 from rfl, hTmax, hdiam]
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one, one_mul, mul_one, hlog, Real.rpow_one]
  linarith

/-! ### Theorem `thm:low-coefficients`: Low-Coefficient SP → Facelike SP -/

/-- Monotonicity of SP refutations under polyhedron inclusion (`polyOfSystem Δ ⊆ polyOfSystem Γ`).
-/
theorem spTree_isRefutation_of_poly_subset {n : ℕ} {T : SPTree n} {Γ Δ : List (Ineq (Fin n))}
    (hsub : polyOfSystem Δ ⊆ polyOfSystem Γ) (h : T.IsRefutation Γ) : T.IsRefutation Δ := by
  induction T generalizing Γ Δ with
  | leaf =>
    rw [SPTree.isRefutation_leaf, isFarkasRefutation_iff_polyOfSystem_eq_empty] at h ⊢
    exact Set.eq_empty_of_subset hsub h
  | branch q l r ihl ihr =>
    refine ⟨ihl ?_ h.1, ihr ?_ h.2⟩
    · rw [polyOfSystem_cons, polyOfSystem_cons]; exact Set.inter_subset_inter_left _ hsub
    · rw [polyOfSystem_cons, polyOfSystem_cons]; exact Set.inter_subset_inter_left _ hsub

/-- Peeling `t` integer hyperplanes `a·x = b₀, b₀ + 1, ..., b₀ + t - 1` via facelike queries,
given that `a·x ≥ b₀` is valid on `polyOfSystem Γ`, every slice `a·x ≤ b₀ + j` (`j < t`) has a
facelike SP refutation of leaf count at most `L`, and `polyOfSystem (⟨a, b₀ + t⟩ :: Γ)` has a
facelike SP refutation of leaf count at most `R`. -/
private theorem facelike_peel_chain {n : ℕ} (a : Fin n →₀ ℤ) (L : ℕ) :
    ∀ (t : ℕ) (b₀ : ℤ) (Γ : List (Ineq (Fin n))) (T_R : SPTree n),
      IsValidIneq (polyOfSystem Γ) (fun i => (a i : ℝ)) (b₀ : ℝ) →
      (∀ (j : ℕ), j < t → ∀ (Δ : List (Ineq (Fin n))),
        polyOfSystem Δ ⊆ polyOfSystem (intNeg ⟨a, b₀ + (j : ℤ) + 1⟩ :: Γ) →
        ∃ T_j : SPTree n, T_j.IsRefutation Δ ∧ T_j.IsFacelike Δ ∧ T_j.leafCount ≤ L) →
      T_R.IsRefutation (⟨a, b₀ + (t : ℤ)⟩ :: Γ) →
      T_R.IsFacelike (⟨a, b₀ + (t : ℤ)⟩ :: Γ) →
      ∃ T : SPTree n, T.IsRefutation Γ ∧ T.IsFacelike Γ ∧
        T.leafCount ≤ t * L + T_R.leafCount := by
  intro t
  induction t with
  | zero =>
    intro b₀ Γ T_R hval _ hRref hRface
    have hsub : polyOfSystem Γ ⊆ polyOfSystem (⟨a, b₀ + (0 : ℕ)⟩ :: Γ) := by
      rw [polyOfSystem_cons]
      refine Set.subset_inter (Set.Subset.refl _) fun x hx => ?_
      simpa [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum] using hval x hx
    have hT_ref := spTree_isRefutation_of_poly_subset hsub hRref
    -- Wait: `IsFacelike` is NOT monotone under arbitrary subset, ONLY under equality!
    have heq : polyOfSystem Γ = polyOfSystem (⟨a, b₀ + (0 : ℕ)⟩ :: Γ) := by
      refine Set.Subset.antisymm hsub ?_
      rw [polyOfSystem_cons]
      exact Set.inter_subset_left
    -- Show `IsFacelike` transfers across equal polyhedra!
    have hface_eq : ∀ {T' : SPTree n} {Γ₁ Γ₂ : List (Ineq (Fin n))},
        polyOfSystem Γ₁ = polyOfSystem Γ₂ → T'.IsFacelike Γ₁ → T'.IsFacelike Γ₂ := by
      intro T'
      induction T' with
      | leaf => intro _ _ _ _; trivial
      | branch q' l' r' ihl' ihr' =>
        intro Γ₁ Γ₂ hEq hF
        refine ⟨hEq ▸ hF.1, ihl' ?_ hF.2.1, ihr' ?_ hF.2.2⟩
        · rw [polyOfSystem_cons, polyOfSystem_cons, hEq]
        · rw [polyOfSystem_cons, polyOfSystem_cons, hEq]
    exact ⟨T_R, hT_ref, hface_eq heq.symm hRface, by simp⟩
  | succ t ih =>
    intro b₀ Γ T_R hval hslice hRref hRface
    let q₁ : Ineq (Fin n) := ⟨a, b₀ + 1⟩
    -- Left slice `a·x ≤ b₀` is a face of `polyOfSystem Γ` since `a·x ≥ b₀` is valid on `Γ`.
    have hface_q₁ : SPTree.IsFacelikeQuery (polyOfSystem Γ) q₁ := by
      left
      right
      refine ⟨fun i => (a i : ℝ), (b₀ : ℝ), hval, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_intNeg_iff, Set.mem_ofPred_eq,
        q₁, evalReal_eq_sum, Int.cast_add, Int.cast_one]
      refine and_congr_right fun hx => ?_
      have hge := hval x hx
      constructor
      · intro hle; linarith
      · intro heq; linarith
    obtain ⟨T₀, hT₀ref, hT₀face, hT₀len⟩ := hslice 0 (Nat.zero_lt_succ t) (intNeg q₁ :: Γ)
      (by simp [q₁])
    -- Recurse on `q₁ :: Γ` with `b₀ + 1` and `t` remaining steps.
    have hval₁ : IsValidIneq (polyOfSystem (q₁ :: Γ)) (fun i => (a i : ℝ)) ((b₀ + 1 : ℤ) : ℝ) := by
      intro x hx
      rw [polyOfSystem_cons] at hx
      simpa [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q₁] using hx.2
    have hslice₁ : ∀ j < t, ∀ Δ : List (Ineq (Fin n)),
        polyOfSystem Δ ⊆ polyOfSystem (intNeg ⟨a, (b₀ + 1) + (j : ℤ) + 1⟩ :: (q₁ :: Γ)) →
        ∃ T_j : SPTree n, T_j.IsRefutation Δ ∧ T_j.IsFacelike Δ ∧ T_j.leafCount ≤ L := by
      intro j hj Δ hΔsub
      refine hslice (j + 1) (Nat.succ_lt_succ hj) Δ ?_
      refine hΔsub.trans ?_
      have hqeq : (⟨a, (b₀ + 1) + (j : ℤ) + 1⟩ : Ineq (Fin n)) =
          ⟨a, b₀ + ((j + 1 : ℕ) : ℤ) + 1⟩ := by
        ext <;> simp; ring
      rw [hqeq, polyOfSystem_cons, polyOfSystem_cons, polyOfSystem_cons]
      intro x hx
      exact ⟨hx.1.1, hx.2⟩
    have hpoly_R : polyOfSystem (⟨a, (b₀ + 1) + (t : ℤ)⟩ :: q₁ :: Γ) =
        polyOfSystem (⟨a, b₀ + ((t + 1 : ℕ) : ℤ)⟩ :: Γ) := by
      have hbe : (b₀ + 1 : ℤ) + (t : ℤ) = b₀ + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hbe, polyOfSystem_cons, polyOfSystem_cons, polyOfSystem_cons]
      ext x
      simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q₁]
      constructor
      · rintro ⟨⟨hxΓ, _⟩, hxt⟩; exact ⟨hxΓ, hxt⟩
      · rintro ⟨hxΓ, hxt⟩
        refine ⟨⟨hxΓ, ?_⟩, hxt⟩
        have hle : ((b₀ + 1 : ℤ) : ℝ) ≤ ((b₀ + ((t + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (show b₀ + 1 ≤ b₀ + ((t + 1 : ℕ) : ℤ) by omega)
        linarith
    have hface_eq : ∀ {T' : SPTree n} {Γ₁ Γ₂ : List (Ineq (Fin n))},
        polyOfSystem Γ₁ = polyOfSystem Γ₂ → T'.IsFacelike Γ₁ → T'.IsFacelike Γ₂ := by
      intro T'
      induction T' with
      | leaf => intro _ _ _ _; trivial
      | branch q' l' r' ihl' ihr' =>
        intro Γ₁ Γ₂ hEq hF
        refine ⟨hEq ▸ hF.1, ihl' ?_ hF.2.1, ihr' ?_ hF.2.2⟩
        · rw [polyOfSystem_cons, polyOfSystem_cons, hEq]
        · rw [polyOfSystem_cons, polyOfSystem_cons, hEq]
    obtain ⟨T_rest, hrest_ref, hrest_face, hrest_len⟩ := ih (b₀ + 1) (q₁ :: Γ) T_R hval₁ hslice₁
      (spTree_isRefutation_of_poly_subset hpoly_R.subset hRref)
      (hface_eq hpoly_R.symm hRface)
    refine ⟨.branch q₁ T₀ T_rest, ⟨hT₀ref, hrest_ref⟩, ⟨hface_q₁, hT₀face, hrest_face⟩, ?_⟩
    simp only [SPTree.leafCount_branch]
    calc T₀.leafCount + T_rest.leafCount ≤ L + (t * L + T_R.leafCount) :=
          Nat.add_le_add hT₀len hrest_len
      _ = (t + 1) * L + T_R.leafCount := by ring

/-- Helper: minimum of `evalReal q` on a nonempty bounded polyhedron `polyOfSystem Γ`. -/
private theorem exists_min_evalReal_on_poly {n c : ℕ} {Γ : List (Ineq (Fin n))} {D : ℝ}
    (hD : IsDiamBounded (polyOfSystem Γ) D) (hne : (polyOfSystem Γ).Nonempty)
    (q : Ineq (Fin n)) (hc : maxCoeffIneq q ≤ c) :
    ∃ x_min ∈ polyOfSystem Γ, ∀ x ∈ polyOfSystem Γ, evalReal q x_min ≤ evalReal q x := by
  obtain ⟨x₀, hx₀⟩ := hne
  let A : Matrix (Fin Γ.length) (Fin n) ℝ := Matrix.of fun j i => -(Γ[j].coeff i : ℝ)
  let b : Fin Γ.length → ℝ := fun j => -(Γ[j].bound : ℝ)
  have hmem : ∀ x, x ∈ polyOfSystem Γ ↔ A *ᵥ x ≤ b := by
    intro x
    constructor
    · intro hx j
      have hj := hx Γ[j] (List.getElem_mem j.isLt)
      simp only [A, b, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
        neg_le_neg_iff]
      exact hj
    · intro hx I hI
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hI
      have h := hx ⟨j, hj⟩
      simp only [A, b, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
        neg_le_neg_iff] at h
      exact h
  let obj : Fin n → ℝ := fun i => -(q.coeff i : ℝ)
  have hbdd : BddAbove ((obj ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) := by
    refine ⟨-evalReal q x₀ + (c : ℝ) * D * Real.sqrt n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxP := (hmem x).2 hx
    have hsub := evalReal_sub_le_of_diam hD hc hxP hx₀
    have hdot : obj ⬝ᵥ x = -evalReal q x := by
      simp [obj, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
    linarith
  obtain ⟨x_min, y, hx_min, hy, hyA, hxy⟩ :=
    Matrix.exists_dual_eq_of_bddAbove A b obj ⟨x₀, (hmem x₀).1 hx₀⟩ hbdd
  refine ⟨x_min, (hmem x_min).2 hx_min, fun x hx => ?_⟩
  have hweak := Matrix.dotProduct_le_dotProduct_of_mulVec_le ((hmem x).1 hx) hy hyA
  rw [hxy] at hweak
  have h1 : obj ⬝ᵥ x = -evalReal q x := by
    simp [obj, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
  have h2 : obj ⬝ᵥ x_min = -evalReal q x_min := by
    simp [obj, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Core strong induction for `thm:low-coefficients`: converting an SP refutation `T` with
`T.leafCount ≤ N` and `T.maxCoeff ≤ c` into a Facelike SP refutation of leaf count at most
`s · B^{log₂ s}` where `B = c · D · √n + 1`. -/
private theorem sp_to_facelikeSP_low_coeff_aux {n c : ℕ} {D : ℝ} :
    ∀ (N : ℕ) (Γ : List (Ineq (Fin n))) (T : SPTree n),
      T.leafCount ≤ N →
      IsDiamBounded (polyOfSystem Γ) D →
      T.IsRefutation Γ →
      T.maxCoeff ≤ c →
      ∃ T' : SPTree n, T'.IsRefutation Γ ∧ T'.IsFacelike Γ ∧
        (T'.leafCount : ℝ) ≤
          (T.leafCount : ℝ) *
            ((c : ℝ) * D * Real.sqrt n + 1) ^ (Real.logb 2 (T.leafCount : ℝ)) := by
  intro N
  induction N with
  | zero =>
    intro Γ T hle
    exact absurd T.leafCount_pos (by omega)
  | succ N ih =>
    intro Γ T hNle hD hTref hTmax
    set B : ℝ := (c : ℝ) * D * Real.sqrt n + 1
    have hB1 : 1 ≤ B := by
      dsimp only [B]
      have : 0 ≤ (c : ℝ) * D * Real.sqrt n := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD.1)
        (Real.sqrt_nonneg _)
      linarith
    have hBpos : 0 < B := by linarith
    cases T with
    | leaf =>
      refine ⟨.leaf, hTref, trivial, ?_⟩
      simp [SPTree.leafCount_leaf]
    | branch q l r =>
      set sL := l.leafCount
      set sR := r.leafCount
      set s := sL + sR
      have hsLpos : 1 ≤ sL := l.leafCount_pos
      have hsRpos : 1 ≤ sR := r.leafCount_pos
      have hsL_leN : sL ≤ N := by simp only [SPTree.leafCount_branch] at hNle; omega
      have hsR_leN : sR ≤ N := by simp only [SPTree.leafCount_branch] at hNle; omega
      have hqmax : maxCoeffIneq q ≤ c := le_trans (le_max_left _ _) hTmax
      have hlmax : l.maxCoeff ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTmax
      have hrmax : r.maxCoeff ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTmax
      have hlog_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
          B ^ (Real.logb 2 (a : ℝ)) ≤ B ^ (Real.logb 2 (b : ℝ)) := fun ha hab =>
        Real.rpow_le_rpow_of_exponent_le hB1 (Real.logb_le_logb_of_le (by norm_num)
          (by exact_mod_cast ha) (by exact_mod_cast hab))
      have hlog_nonneg : ∀ {a : ℕ}, 1 ≤ a → 0 ≤ Real.logb 2 (a : ℝ) := fun ha =>
        Real.logb_nonneg (by norm_num) (by exact_mod_cast ha)
      have hpow_ge1 : ∀ {a : ℕ}, 1 ≤ a → 1 ≤ B ^ (Real.logb 2 (a : ℝ)) := fun ha =>
        Real.one_le_rpow hB1 (hlog_nonneg ha)
      -- Symmetric peel helper: given `q₀, l₀, r₀` with `l₀.leafCount ≤ r₀.leafCount`,
      -- `l₀` refuting `intNeg q₀ :: Γ`, `r₀` refuting `q₀ :: Γ`.
      have peel : ∀ (q₀ : Ineq (Fin n)) (l₀ r₀ : SPTree n),
          maxCoeffIneq q₀ ≤ c → l₀.maxCoeff ≤ c → r₀.maxCoeff ≤ c →
          l₀.leafCount ≤ r₀.leafCount →
          l₀.leafCount + r₀.leafCount = s →
          l₀.leafCount ≤ N → r₀.leafCount ≤ N →
          l₀.IsRefutation (intNeg q₀ :: Γ) → r₀.IsRefutation (q₀ :: Γ) →
          ∃ T' : SPTree n, T'.IsRefutation Γ ∧ T'.IsFacelike Γ ∧
            (T'.leafCount : ℝ) ≤ (s : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
        intro q₀ l₀ r₀ hq₀ hl₀ hr₀ hle_lr hsum_lr hlN hrN hlref hrref
        have hl0pos : 1 ≤ l₀.leafCount := l₀.leafCount_pos
        have hr0pos : 1 ≤ r₀.leafCount := r₀.leafCount_pos
        have hD_L : IsDiamBounded (polyOfSystem (intNeg q₀ :: Γ)) D :=
          isDiamBounded_mono (by rw [polyOfSystem_cons]; exact Set.inter_subset_left) hD
        have hD_R : IsDiamBounded (polyOfSystem (q₀ :: Γ)) D :=
          isDiamBounded_mono (by rw [polyOfSystem_cons]; exact Set.inter_subset_left) hD
        by_cases hLempty : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q₀) = ∅
        · have hfarL : IsFarkasRefutation (intNeg q₀ :: Γ) := by
            rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
            exact hLempty
          obtain ⟨T_R, hTRref, hTRface, hTRlen⟩ := ih (q₀ :: Γ) r₀ hrN hD_R hrref hr₀
          refine ⟨.branch q₀ .leaf T_R, ⟨hfarL, hTRref⟩,
            ⟨Or.inl (Or.inl hLempty), trivial, hTRface⟩, ?_⟩
          simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch, Nat.cast_add, Nat.cast_one]
          have h1 : (1 : ℝ) ≤ (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
            have hlR : (1 : ℝ) ≤ (l₀.leafCount : ℝ) := by exact_mod_cast hl0pos
            nlinarith [hpow_ge1 (show 1 ≤ s by omega)]
          have h2 : (T_R.leafCount : ℝ) ≤ (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) :=
            hTRlen.trans (mul_le_mul_of_nonneg_left
              (hlog_mono hr0pos (by omega)) (Nat.cast_nonneg _))
          have hs_eq : (s : ℝ) = (l₀.leafCount : ℝ) + (r₀.leafCount : ℝ) := by
            exact_mod_cast hsum_lr.symm
          have hsplit : (s : ℝ) * B ^ (Real.logb 2 (s : ℝ)) =
              (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) +
              (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
            rw [← add_mul, ← hs_eq]
          linarith
        · by_cases hRempty : polyOfSystem Γ ∩ halfspaceOfIneq q₀ = ∅
          · have hfarR : IsFarkasRefutation (q₀ :: Γ) := by
              rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
              exact hRempty
            obtain ⟨T_L, hTLref, hTLface, hTLlen⟩ := ih (intNeg q₀ :: Γ) l₀ hlN hD_L hlref hl₀
            refine ⟨.branch q₀ T_L .leaf, ⟨hTLref, hfarR⟩,
              ⟨Or.inr (Or.inl hRempty), hTLface, trivial⟩, ?_⟩
            simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch, Nat.cast_add, Nat.cast_one]
            have h1 : (1 : ℝ) ≤ (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
              have hrR : (1 : ℝ) ≤ (r₀.leafCount : ℝ) := by exact_mod_cast hr0pos
              nlinarith [hpow_ge1 (show 1 ≤ s by omega)]
            have h2 : (T_L.leafCount : ℝ) ≤ (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) :=
              hTLlen.trans (mul_le_mul_of_nonneg_left
                (hlog_mono hl0pos (by omega)) (Nat.cast_nonneg _))
            have hs_eq : (s : ℝ) = (l₀.leafCount : ℝ) + (r₀.leafCount : ℝ) := by
              exact_mod_cast hsum_lr.symm
            have hsplit : (s : ℝ) * B ^ (Real.logb 2 (s : ℝ)) =
                (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) +
                (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
              rw [← add_mul, ← hs_eq]
            linarith
          · -- Both children nonempty: peel from `b₀ = ⌈m⌉` up to `q₀.bound`.
            obtain ⟨x_neg, hx_negP, hx_neg⟩ := Set.nonempty_iff_ne_empty.2 hLempty
            obtain ⟨x_pos, hx_posP, hx_pos⟩ := Set.nonempty_iff_ne_empty.2 hRempty
            obtain ⟨x_min, hx_minP, hx_min⟩ :=
              exists_min_evalReal_on_poly hD ⟨x_neg, hx_negP⟩ q₀ hq₀
            set m : ℝ := evalReal q₀ x_min
            have hm_le_neg : m ≤ (q₀.bound : ℝ) - 1 :=
              (hx_min x_neg hx_negP).trans ((holdsReal_intNeg_iff q₀ x_neg).1 hx_neg)
            have hspan : (q₀.bound : ℝ) - m ≤ (c : ℝ) * D * Real.sqrt n := by
              have hpos_ge : (q₀.bound : ℝ) ≤ evalReal q₀ x_pos := hx_pos
              have hcs := evalReal_sub_le_of_diam hD hq₀ hx_minP hx_posP
              linarith
            set b₀ : ℤ := ⌈m⌉
            have hb₀_le : b₀ ≤ q₀.bound - 1 := by
              rw [Int.ceil_le]
              exact_mod_cast hm_le_neg
            have hb₀_ge_m : m ≤ (b₀ : ℝ) := Int.le_ceil m
            set t : ℕ := (q₀.bound - b₀).toNat
            have ht_cast : (t : ℤ) = q₀.bound - b₀ := Int.toNat_of_nonneg (by omega)
            have ht_le : (t : ℝ) ≤ (c : ℝ) * D * Real.sqrt n := by
              have h1 : (t : ℝ) = (q₀.bound : ℝ) - (b₀ : ℝ) := by exact_mod_cast ht_cast
              linarith
            -- Step 1: initial pathlike query `q_init = ⟨q₀.coeff, b₀⟩` cuts empty left branch.
            let q_init : Ineq (Fin n) := ⟨q₀.coeff, b₀⟩
            have hinit_empty : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q_init) = ∅ := by
              ext x
              simp only [Set.mem_inter_iff, mem_halfspaceOfIneq,
                holdsReal_intNeg_iff, q_init, Set.mem_empty_iff_false, iff_false, not_and]
              intro hx hle
              have hm_le : m ≤ evalReal q₀ x := hx_min x hx
              have hlt : (b₀ : ℝ) - 1 < m := by
                have := (Int.ceil_eq_iff.1 (rfl : ⌈m⌉ = b₀)).1
                linarith
              have hev : evalReal ⟨q₀.coeff, b₀⟩ x = evalReal q₀ x := rfl
              rw [hev] at hle
              linarith
            have hfar_init : IsFarkasRefutation (intNeg q_init :: Γ) := by
              rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
              exact hinit_empty
            -- Step 2: peel `t` facelike steps from `q_init :: Γ` to `q₀ :: q_init :: Γ`.
            set L_real : ℝ := (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (l₀.leafCount : ℝ))
            set L : ℕ := Nat.floor L_real
            have hL_le : (L : ℝ) ≤ L_real := Nat.floor_le (by positivity)
            have hD_init : IsDiamBounded (polyOfSystem (q_init :: Γ)) D :=
              isDiamBounded_mono (by rw [polyOfSystem_cons]; exact Set.inter_subset_left) hD
            have hval_init : IsValidIneq (polyOfSystem (q_init :: Γ))
                (fun i => (q₀.coeff i : ℝ)) (b₀ : ℝ) := by
              intro x hx
              rw [polyOfSystem_cons] at hx
              exact hx.2
            have hslice : ∀ j < t, ∀ Δ : List (Ineq (Fin n)),
                polyOfSystem Δ ⊆
                  polyOfSystem (intNeg ⟨q₀.coeff, b₀ + (j : ℤ) + 1⟩ :: (q_init :: Γ)) →
                ∃ T_j : SPTree n, T_j.IsRefutation Δ ∧ T_j.IsFacelike Δ ∧ T_j.leafCount ≤ L := by
              intro j hj Δ hΔsub
              have hΔsubL : polyOfSystem Δ ⊆ polyOfSystem (intNeg q₀ :: Γ) := by
                intro x hx
                have hx' := hΔsub hx
                rw [polyOfSystem_cons, polyOfSystem_cons] at hx'
                rw [polyOfSystem_cons]
                refine ⟨hx'.1.1, ?_⟩
                have hx2 : HoldsReal (intNeg ⟨q₀.coeff, b₀ + (j : ℤ) + 1⟩) x := hx'.2
                rw [holdsReal_intNeg_iff] at hx2
                rw [mem_halfspaceOfIneq, holdsReal_intNeg_iff]
                have hle : (b₀ + (j : ℤ) + 1 : ℤ) ≤ q₀.bound := by omega
                have hleR : ((b₀ + (j : ℤ) + 1 : ℤ) : ℝ) ≤ (q₀.bound : ℝ) := Int.cast_le.2 hle
                have hev : evalReal ⟨q₀.coeff, b₀ + (j : ℤ) + 1⟩ x = evalReal q₀ x := rfl
                rw [hev] at hx2
                linarith
              have hD_Δ : IsDiamBounded (polyOfSystem Δ) D :=
                isDiamBounded_mono (hΔsubL.trans (by
                  rw [polyOfSystem_cons]; exact Set.inter_subset_left)) hD
              obtain ⟨T_j, hTjref, hTjface, hTjlen⟩ := ih Δ l₀ hlN hD_Δ
                (spTree_isRefutation_of_poly_subset hΔsubL hlref) hl₀
              refine ⟨T_j, hTjref, hTjface, Nat.le_floor hTjlen⟩
            have hq_end : (⟨q₀.coeff, b₀ + (t : ℤ)⟩ : Ineq (Fin n)) = q₀ := by
              ext
              · rfl
              · simp [ht_cast]
            have hD_end :
                IsDiamBounded (polyOfSystem (⟨q₀.coeff, b₀ + (t : ℤ)⟩ :: q_init :: Γ)) D :=
              isDiamBounded_mono (by
                rw [polyOfSystem_cons, polyOfSystem_cons]
                exact Set.inter_subset_left.trans Set.inter_subset_left) hD
            have hsub_end : polyOfSystem (⟨q₀.coeff, b₀ + (t : ℤ)⟩ :: q_init :: Γ) ⊆
                polyOfSystem (q₀ :: Γ) := by
              rw [hq_end, polyOfSystem_cons, polyOfSystem_cons, polyOfSystem_cons]
              intro x hx
              exact ⟨hx.1.1, hx.2⟩
            obtain ⟨T_R, hTRref, hTRface, hTRlen⟩ := ih (⟨q₀.coeff, b₀ + (t : ℤ)⟩ :: q_init :: Γ) r₀
              hrN hD_end (spTree_isRefutation_of_poly_subset hsub_end hrref) hr₀
            obtain ⟨T_chain, hchain_ref, hchain_face, hchain_len⟩ :=
              facelike_peel_chain q₀.coeff L t b₀ (q_init :: Γ) T_R hval_init hslice hTRref hTRface
            refine ⟨.branch q_init .leaf T_chain, ⟨hfar_init, hchain_ref⟩,
              ⟨Or.inl (Or.inl hinit_empty), trivial, hchain_face⟩, ?_⟩
            simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch]
            have hL_ge1 : (1 : ℝ) ≤ L_real := by
              dsimp only [L_real]
              have hlR : (1 : ℝ) ≤ (l₀.leafCount : ℝ) := by exact_mod_cast hl0pos
              nlinarith [hpow_ge1 hl0pos]
            have hlog_add : Real.logb 2 (l₀.leafCount : ℝ) + 1 ≤ Real.logb 2 (s : ℝ) := by
              have h2l : (2 : ℝ) * (l₀.leafCount : ℝ) ≤ (s : ℝ) := by
                exact_mod_cast (by omega : 2 * l₀.leafCount ≤ s)
              have h1 : Real.logb 2 ((2 : ℝ) * (l₀.leafCount : ℝ)) =
                  1 + Real.logb 2 (l₀.leafCount : ℝ) := by
                rw [Real.logb_mul (by norm_num) (by positivity),
                  Real.logb_self_eq_one (by norm_num)]
              have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2l
              linarith
            have hB_L : B * L_real ≤ (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
              dsimp only [L_real]
              calc B * ((l₀.leafCount : ℝ) * B ^ (Real.logb 2 (l₀.leafCount : ℝ)))
                  = (l₀.leafCount : ℝ) * (B ^ (Real.logb 2 (l₀.leafCount : ℝ)) * B ^ (1 : ℝ)) := by
                    rw [Real.rpow_one]; ring
                _ = (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (l₀.leafCount : ℝ) + 1) := by
                    rw [← Real.rpow_add hBpos]
                _ ≤ (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le hB1 hlog_add) (Nat.cast_nonneg _)
            have hR_bd : (T_R.leafCount : ℝ) ≤ (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) :=
              hTRlen.trans (mul_le_mul_of_nonneg_left
                (hlog_mono hr0pos (by omega)) (Nat.cast_nonneg _))
            have hchainR :
                (1 + T_chain.leafCount : ℝ) ≤ 1 + (t : ℝ) * L_real + (T_R.leafCount : ℝ) := by
              have h1 : (T_chain.leafCount : ℝ) ≤ (t : ℝ) * (L : ℝ) + (T_R.leafCount : ℝ) := by
                exact_mod_cast hchain_len
              have h2 : (t : ℝ) * (L : ℝ) ≤ (t : ℝ) * L_real :=
                mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg t)
              linarith
            have htp1 : ((t : ℝ) + 1) * L_real ≤ B * L_real :=
              mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (by positivity)
            have hs_eq : (s : ℝ) = (l₀.leafCount : ℝ) + (r₀.leafCount : ℝ) := by
              exact_mod_cast hsum_lr.symm
            have h1_plus : 1 + (t : ℝ) * L_real ≤ ((t : ℝ) + 1) * L_real := by linarith
            have hsplit : (s : ℝ) * B ^ (Real.logb 2 (s : ℝ)) =
                (l₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) +
                (r₀.leafCount : ℝ) * B ^ (Real.logb 2 (s : ℝ)) := by
              rw [← add_mul, ← hs_eq]
            push_cast
            linarith
      by_cases hlr : sL ≤ sR
      · simpa [SPTree.leafCount_leaf, SPTree.leafCount_branch, s, sL, sR] using
          peel q l r hqmax hlmax hrmax hlr rfl hsL_leN hsR_leN hTref.1 hTref.2
      · push Not at hlr
        have hqneg : maxCoeffIneq (intNeg q) ≤ c := by rwa [maxCoeffIneq_intNeg]
        simpa [SPTree.leafCount_leaf, SPTree.leafCount_branch, s, sL, sR] using
          peel (intNeg q) r l hqneg hrmax hlmax hlr.le (add_comm sR sL) hsR_leN hsL_leN
            (by rw [intNeg_intNeg]; exact hTref.2) hTref.1

/-- **Theorem `thm:low-coefficients` (`CPSimLowCoefficientSP.tex:5-41`)**: if `polyOfSystem Γ`
has Euclidean diameter at most `D` and admits a Stabbing Planes refutation `T` with `s` leaves
and max coefficient `≤ c`, then `Γ` admits a Facelike Stabbing Planes refutation `T'` with
`T'.leafCount ≤ s · (c · D · √n + 1)^{log₂ s}`. -/
theorem sp_to_facelikeSP_low_coeff {n c : ℕ} {Γ : List (Ineq (Fin n))} {D : ℝ} {T : SPTree n}
    (hD : IsDiamBounded (polyOfSystem Γ) D) (hTref : T.IsRefutation Γ) (hTmax : T.maxCoeff ≤ c) :
    ∃ T' : SPTree n, T'.IsRefutation Γ ∧ T'.IsFacelike Γ ∧
      (T'.leafCount : ℝ) ≤
        (T.leafCount : ℝ) * ((c : ℝ) * D * Real.sqrt n + 1) ^ (Real.logb 2 (T.leafCount : ℝ)) :=
  sp_to_facelikeSP_low_coeff_aux T.leafCount Γ T le_rfl hD hTref hTmax

/-- `thm:low-coefficients` stated directly with `polytopeDiam (polyOfSystem Γ)`. -/
theorem sp_to_facelikeSP_low_coeff_diam {n c : ℕ} {Γ : List (Ineq (Fin n))} {D : ℝ} {T : SPTree n}
    (hD : IsDiamBounded (polyOfSystem Γ) D) (hTref : T.IsRefutation Γ) (hTmax : T.maxCoeff ≤ c) :
    ∃ T' : SPTree n, T'.IsRefutation Γ ∧ T'.IsFacelike Γ ∧
      (T'.leafCount : ℝ) ≤
        (T.leafCount : ℝ) *
          ((c : ℝ) * polytopeDiam (polyOfSystem Γ) * Real.sqrt n + 1) ^
            (Real.logb 2 (T.leafCount : ℝ)) :=
  sp_to_facelikeSP_low_coeff (isDiamBounded_polytopeDiam hD) hTref hTmax

/-! ### Theorem `thm:quasipoly-simulation`: Low-Coefficient SP → Quasipolynomial CP -/

/-- **Theorem `thm:quasipoly-simulation` (`CPSimLowCoefficientSP.tex:43-47`)**: if a CNF formula
`φ` on `n` variables has a Stabbing Planes refutation `T` with `s = T.leafCount` leaves and max
query coefficient at most `c`, then `φ` has an unrestricted Cutting Planes refutation of size `M`
satisfying `(M : ℝ) ≤ (3 * n + 4) * (s * (c * n + 1)^{log₂ s})`. -/
theorem sp_to_cp_quasipoly {n c : ℕ} (φ : CNF (Fin n)) {T : SPTree n}
    (hTref : T.IsRefutation (cnfSystem φ)) (hTmax : T.maxCoeff ≤ c) :
    ∃ M : ℕ, CuttingPlanes.RefutableInSize φ.toIneqs M ∧
      (M : ℝ) ≤
        ((3 * n + 4 : ℕ) : ℝ) *
          ((T.leafCount : ℝ) * ((c : ℝ) * (n : ℝ) + 1) ^ (Real.logb 2 (T.leafCount : ℝ))) := by
  obtain ⟨T', hT'ref, hT'face, hT'len⟩ :=
    sp_to_facelikeSP_low_coeff (isDiamBounded_cnfSystem φ) hTref hTmax
  have hcp := (cp_equiv_facelikeSP_cnf φ).2 T' hT'ref hT'face
  refine ⟨(3 * n + 4) * T'.leafCount, hcp, ?_⟩
  have hsqrt : (c : ℝ) * Real.sqrt n * Real.sqrt n + 1 = (c : ℝ) * (n : ℝ) + 1 := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hsqrt] at hT'len
  push_cast
  exact mul_le_mul_of_nonneg_left hT'len (by positivity)

/-- Natural-number upper bound form of `thm:quasipoly-simulation`:
`M ≤ (3 * n + 4) * s * (c * n + 1) ^ (Nat.log 2 s + 1)`. -/
theorem sp_to_cp_quasipoly_nat {n c : ℕ} (φ : CNF (Fin n)) {T : SPTree n}
    (hTref : T.IsRefutation (cnfSystem φ)) (hTmax : T.maxCoeff ≤ c) :
    CuttingPlanes.RefutableInSize φ.toIneqs
      ((3 * n + 4) * T.leafCount * (c * n + 1) ^ (Nat.log 2 T.leafCount + 1)) := by
  obtain ⟨M, hM, hMle⟩ := sp_to_cp_quasipoly φ hTref hTmax
  refine hM.mono ?_
  have hspos : 0 < T.leafCount := T.leafCount_pos
  have hlog_le : Real.logb 2 (T.leafCount : ℝ) ≤ ((Nat.log 2 T.leafCount + 1 : ℕ) : ℝ) := by
    have hlt : T.leafCount < 2 ^ (Nat.log 2 T.leafCount + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) T.leafCount
    have hltR : (T.leafCount : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 T.leafCount + 1 : ℕ) := by
      exact_mod_cast hlt.le
    calc Real.logb 2 (T.leafCount : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 T.leafCount + 1 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hspos) hltR
      _ = ((Nat.log 2 T.leafCount + 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hbase1 : (1 : ℝ) ≤ ((c * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (c * n)
  have hpow : ((c : ℝ) * (n : ℝ) + 1) ^ (Real.logb 2 (T.leafCount : ℝ)) ≤
      (((c * n + 1) ^ (Nat.log 2 T.leafCount + 1) : ℕ) : ℝ) := by
    have hcast : ((c : ℝ) * (n : ℝ) + 1) = ((c * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    calc ((c * n + 1 : ℕ) : ℝ) ^ (Real.logb 2 (T.leafCount : ℝ))
        ≤ ((c * n + 1 : ℕ) : ℝ) ^ ((Nat.log 2 T.leafCount + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hlog_le
      _ = (((c * n + 1) ^ (Nat.log 2 T.leafCount + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow]
  have hbound : (M : ℝ) ≤
      (((3 * n + 4) * T.leafCount * (c * n + 1) ^ (Nat.log 2 T.leafCount + 1) : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg T.leafCount))
      (Nat.cast_nonneg (3 * n + 4))
    refine hMle.trans (h1.trans_eq ?_)
    push_cast
    ring
  exact_mod_cast hbound

/-! ### Corollary `cor:non-automatability`: Non-Automatability Transfer for `SP*` -/

/-- A CNF formula `φ` on `n` variables has a bounded-size, bounded-coefficient Stabbing Planes
refutation (`≤ s` leaves, max query coefficient `≤ c`). -/
@[expose] def HasBoundedSP {n : ℕ} (φ : CNF (Fin n)) (s c : ℕ) : Prop :=
  ∃ T : SPTree n, T.IsRefutation (cnfSystem φ) ∧ T.leafCount ≤ s ∧ T.maxCoeff ≤ c

/-- **Corollary `cor:non-automatability` (`CPSimLowCoefficientSP.tex:50-54`, conditional
transfer)**: Given any `NP`-hard problem `A` with a polynomial-time reduction `R` to CNF instances
separating bounded-`SP*` instances (`a ∈ A`) from instances lacking Cutting Planes refutations of
size `(3n + 4) · s · (c n + 1)^{⌊log₂ s⌋ + 1}` (`a ∉ A`), if a polynomial-time decider separates
`HasBoundedSP (s, c)` instances from instances lacking any `HasBoundedSP (s', c')` refutation
within the same CP simulation budget (as yielded by an automatability algorithm for `SP*`), then
`A ∈ P`, and hence `P = NP` for every encoding (note: `CPSimLowCoefficientSP.tex:53` has a typo
stating "`P ≠ NP`" instead of "`P = NP`"). -/
theorem spStar_not_automatable_of_cp_reduction {α : Type} {encA : α ↪ List Bool}
    {encF : (Σ n : ℕ, CNF (Fin n)) ↪ List Bool}
    {A : Set α} (hHard : NPHard encA A)
    {s c s' c' : ℕ → ℕ}
    {R : α → Σ n : ℕ, CNF (Fin n)}
    (hR_poly : Turing.MultiTapeTM.ComputableInPolyTime R encA encF)
    (hR_yes : ∀ a ∈ A, HasBoundedSP (R a).2 (s (R a).1) (c (R a).1))
    (hR_no : ∀ a ∉ A, ¬ CuttingPlanes.RefutableInSize (R a).2.toIneqs
      ((3 * (R a).1 + 4) * s' (R a).1 *
        (c' (R a).1 * (R a).1 + 1) ^ (Nat.log 2 (s' (R a).1) + 1)))
    {dec : (Σ n : ℕ, CNF (Fin n)) → Bool}
    (hdec_poly : Turing.MultiTapeTM.ComputableInPolyTime dec encF Turing.MultiTapeTM.encBool)
    (hdec_complete : ∀ x : Σ n : ℕ, CNF (Fin n),
      HasBoundedSP x.2 (s x.1) (c x.1) → dec x = true)
    (hdec_sound : ∀ x : Σ n : ℕ, CNF (Fin n),
      dec x = true → HasBoundedSP x.2 (s' x.1) (c' x.1)) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = P encC := by
  have hAP : A ∈ P encA := by
    refine ⟨dec ∘ R, hdec_poly.comp hR_poly, fun a => ?_⟩
    constructor
    · intro ha
      exact hdec_complete (R a) (hR_yes a ha)
    · intro htrue
      by_contra ha
      obtain ⟨T, hTref, hTlen, hTmax⟩ := hdec_sound (R a) htrue
      have hcp := sp_to_cp_quasipoly_nat (R a).2 hTref hTmax
      have hmono : (3 * (R a).1 + 4) * T.leafCount *
          (c' (R a).1 * (R a).1 + 1) ^ (Nat.log 2 T.leafCount + 1) ≤
          (3 * (R a).1 + 4) * s' (R a).1 *
            (c' (R a).1 * (R a).1 + 1) ^ (Nat.log 2 (s' (R a).1) + 1) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ hTlen) ?_
        exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.log_mono_right hTlen))
      exact hR_no a ha (hcp.mono hmono)
  intro γ encC
  refine Set.Subset.antisymm (fun L hL => ?_) (fun L hL => P_subset_NP hL)
  exact (hHard encC L hL).mem_P hAP

end Papers.arxiv_2102_05019
