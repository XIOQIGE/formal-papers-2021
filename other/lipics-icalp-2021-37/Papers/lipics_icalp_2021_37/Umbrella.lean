module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.PCSP
public import Papers.lipics_icalp_2021_37.Shapley
public import Papers.lipics_icalp_2021_37.RandomMinor
public import Papers.lipics_icalp_2021_37.BiasedAnalysis
public import Papers.lipics_icalp_2021_37.ThresholdMinors
public import Papers.lipics_icalp_2021_37.EllipsoidMath
public import Papers.lipics_icalp_2021_37.LPPolyTime
public import Papers.lipics_icalp_2021_37.IntLinearHermite
public import Papers.lipics_icalp_2021_37.IntLinearPolyTime
public import Papers.lipics_icalp_2021_37.BLPAffinePolyTime
public import Papers.lipics_icalp_2021_37.Algorithm
public import Papers.lipics_icalp_2021_37.Hardness
public import Papers.lipics_icalp_2021_37.AdversarialPairs
public import Papers.lipics_icalp_2021_37.AdversarialMinor
import Mathlib.Tactic.Linarith

/-!
# Conditional Dichotomy of Boolean Ordered Promise CSPs

Lean 4 formalization of *Conditional Dichotomy of Boolean Ordered Promise CSPs*
(LIPIcs ICALP 2021, DOI `10.4230/LIPIcs.ICALP.2021.37`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main Results Exported

* **Section 2 (Definitions 2–8, Proposition 9, Equation (1))**: `BooleanPCSPTemplate`,
  `BooleanPCSPTemplate.IsOrdered`, `BooleanPCSPTemplate.IsPolymorphism`, `minorOf`, `IsTwoToOne`,
  `shapleyValue`, `boundary_sandwich`, `shapleyValue_eq_avg_levelDensity`,
  `shapleyValue_eq_integral_pivotal`.
* **Section 3 (Lemma 10, Definition 11, Theorem 12, Lemma 13, Theorem 14)**:
  `lemma10` (sharp hypothesis `ν ≤ 1/2`, paired with `lemma10_counterexample`), `thresholdInterval`,
  `theorem12_kalai`, `lemma13_threshold_minor`, `lowShapley_iff_threshold_polymorphisms`,
  `theorem14_algorithm` (via our complete polynomial-time Khachiyan ellipsoid LP solver
  `LPFeasibility_mem_P`, modulo-`D` Hermite integer linear solver `IntLinearFeasibility_mem_P`,
  and executable BLP + Affine algorithm `blpAffineSolve`).
* **Section 4 (Lemmas 15–18, Definitions 19–20, Conjecture 21, Theorem 22, Theorem 1)**:
  `lemma15_merge_first_two`, `lemma16_even_levels`, `lemma17_fixed_zero_two_to_one`,
  `lemma18_random_two_to_one`, `IsRichTwoToOne`, `GapRichTwoToOne`, `RichTwoToOneConjecture`,
  `theorem22_hardness`, `theorem1_dichotomy`, `theorem1_dichotomy_or`.
* **Section 5 (Theorem 23)**: `theorem23_adversarial_minor` (explicit monotone pair `advF`, `advG`
  with `g = minorOf f (canonicalTwoToOne n)` whose Shapley mass shifts completely).

## Concrete Non-Vacuity Witnesses

This umbrella module also provides compiling end-to-end instantiations of both sides of Theorem 1
on standard Boolean Ordered PCSP templates:
* `orderedOneInThreeNAE`: `(1-in-3-SAT, NAE-3-SAT)` together with the binary order relation
  `x ≤ y`, proved unconditionally in `PromiseP (encCSP encBool encNat)` via `theorem14_algorithm`;
* `orderedOneInThreeSAT`: `(1-in-3-SAT, 1-in-3-SAT)` together with `x ≤ y`, every polymorphism of
  which is a dictator (`shapleyValue f i₀ = 1`), yielding conditional `PromiseProblem.NPHard` via
  `theorem22_hardness`.
-/

namespace Papers.lipics_icalp_2021_37

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM Finset

public section

/-! ### Concrete Tractable Instance: Ordered `(1-in-3-SAT, NAE-3-SAT)` -/

/-- Helper predicate for the 1-in-3-SAT relation on a 3-element Boolean list. -/
@[expose] def oneInThreeSem : List Bool → Bool
  | [a, b, c] => decide (((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)) = 1)
  | _ => false

/-- Helper predicate for the NAE-3-SAT relation on a 3-element Boolean list. -/
@[expose] def naeThreeSem : List Bool → Bool
  | [a, b, c] => decide (¬ (a = b ∧ b = c))
  | _ => false

/-- Helper predicate for the binary order relation `x ≤ y` on a 2-element Boolean list. -/
@[expose] def ordTwoSem : List Bool → Bool
  | [a, b] => decide (a ≤ b)
  | _ => false

/-- The Boolean Ordered PCSP template `(1-in-3-SAT, NAE-3-SAT)` augmented with `x ≤ y`
(`false` indexes `x ≤ y`, `true` indexes `(1-in-3, NAE-3)`). -/
@[expose] def orderedOneInThreeNAE : BooleanPCSPTemplate Bool where
  arity := fun r => if r then 3 else 2
  semA := fun r xs => if r then oneInThreeSem xs else ordTwoSem xs
  semB := fun r xs => if r then naeThreeSem xs else ordTwoSem xs
  exists_hom := ⟨id, by
    intro r x hx
    cases r
    · exact hx
    · have hlist : List.ofFn x = [x 0, x 1, x 2] := by
        simp [List.ofFn_succ]
      rw [hlist] at hx
      rw [Function.id_comp, hlist]
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
        simp [oneInThreeSem, naeThreeSem, h0, h1, h2] at hx ⊢⟩

theorem orderedOneInThreeNAE_isOrdered : orderedOneInThreeNAE.IsOrdered :=
  ⟨false, rfl, fun a b => by simp [orderedOneInThreeNAE, ordTwoSem],
    fun a b => by simp [orderedOneInThreeNAE, ordTwoSem]⟩

/-- For every `k : ℕ`, the `(3k + 1)`-ary threshold function with threshold `k + 1` is a
polymorphism of `orderedOneInThreeNAE`. -/
theorem orderedOneInThreeNAE_threshold_poly (k : ℕ) :
    orderedOneInThreeNAE.IsPolymorphism (thresholdFn (3 * k + 1) (k + 1)) := by
  intro r v hv
  cases r
  · -- Binary order relation `x ≤ y`: follows from monotonicity of `thresholdFn`.
    dsimp only [orderedOneInThreeNAE] at v hv ⊢
    have hlistA (j : Fin (3 * k + 1)) :
        (List.ofFn fun i : Fin 2 => v i j) = [v 0 j, v 1 j] := by
      simp [List.ofFn_succ]
    have hlistB : (List.ofFn fun i : Fin 2 => thresholdFn (3 * k + 1) (k + 1) (v i)) =
        [thresholdFn (3 * k + 1) (k + 1) (v 0), thresholdFn (3 * k + 1) (k + 1) (v 1)] := by
      simp [List.ofFn_succ]
    change ordTwoSem (List.ofFn fun i : Fin 2 => thresholdFn (3 * k + 1) (k + 1) (v i)) = true
    rw [hlistB, ordTwoSem, decide_eq_true_eq]
    apply monotone_thresholdFn (3 * k + 1) (k + 1)
    intro j
    have hj := hv j
    change ordTwoSem (List.ofFn fun i : Fin 2 => v i j) = true at hj
    rw [hlistA j, ordTwoSem, decide_eq_true_eq] at hj
    exact hj
  · -- `(1-in-3, NAE-3)` relation: the 3 row weights sum to `3k + 1`, so neither all `< k + 1`
    -- nor all `≥ k + 1` is possible.
    dsimp only [orderedOneInThreeNAE] at v hv ⊢
    have hlistA (j : Fin (3 * k + 1)) :
        (List.ofFn fun i : Fin 3 => v i j) = [v 0 j, v 1 j, v 2 j] := by
      simp [List.ofFn_succ]
    have hlistB : (List.ofFn fun i : Fin 3 => thresholdFn (3 * k + 1) (k + 1) (v i)) =
        [thresholdFn (3 * k + 1) (k + 1) (v 0), thresholdFn (3 * k + 1) (k + 1) (v 1),
         thresholdFn (3 * k + 1) (k + 1) (v 2)] := by
      simp [List.ofFn_succ]
    change naeThreeSem (List.ofFn fun i : Fin 3 => thresholdFn (3 * k + 1) (k + 1) (v i)) = true
    rw [hlistB, naeThreeSem, decide_eq_true_eq]
    have hcol : ∀ j : Fin (3 * k + 1),
        (if v 0 j = true then 1 else 0) + (if v 1 j = true then 1 else 0) +
          (if v 2 j = true then 1 else 0) = 1 := by
      intro j
      have hj := hv j
      change oneInThreeSem (List.ofFn fun i : Fin 3 => v i j) = true at hj
      rw [hlistA j, oneInThreeSem, decide_eq_true_eq] at hj
      exact hj
    have hsum : (Finset.univ.filter fun j : Fin (3 * k + 1) => v 0 j = true).card +
        (Finset.univ.filter fun j : Fin (3 * k + 1) => v 1 j = true).card +
        (Finset.univ.filter fun j : Fin (3 * k + 1) => v 2 j = true).card = 3 * k + 1 := by
      have hc (r : Fin 3) :
          (Finset.univ.filter fun j : Fin (3 * k + 1) => v r j = true).card =
          ∑ j : Fin (3 * k + 1), if v r j = true then 1 else 0 := by
        simp [Finset.sum_boole]
      rw [hc 0, hc 1, hc 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ j : Fin (3 * k + 1),
            ((if v 0 j = true then 1 else 0) + (if v 1 j = true then 1 else 0) +
              (if v 2 j = true then 1 else 0))
          = ∑ _j : Fin (3 * k + 1), (1 : ℕ) := Finset.sum_congr rfl fun j _ => hcol j
        _ = 3 * k + 1 := by simp
    simp only [thresholdFn_apply]
    intro ⟨h01, h12⟩
    by_cases h0 : k + 1 ≤ (Finset.univ.filter fun j : Fin (3 * k + 1) => v 0 j = true).card
    · have h0t : decide (k + 1 ≤ (Finset.univ.filter fun j => v 0 j = true).card) = true :=
        decide_eq_true h0
      rw [h0t] at h01
      have h1 : k + 1 ≤ (Finset.univ.filter fun j : Fin (3 * k + 1) => v 1 j = true).card :=
        of_decide_eq_true h01.symm
      rw [← h01] at h12
      have h2 : k + 1 ≤ (Finset.univ.filter fun j : Fin (3 * k + 1) => v 2 j = true).card :=
        of_decide_eq_true h12.symm
      omega
    · have h0f : decide (k + 1 ≤ (Finset.univ.filter fun j => v 0 j = true).card) = false :=
        decide_eq_false h0
      rw [h0f] at h01
      have h1 : ¬ (k + 1 ≤ (Finset.univ.filter fun j : Fin (3 * k + 1) => v 1 j = true).card) :=
        of_decide_eq_false h01.symm
      rw [← h01] at h12
      have h2 : ¬ (k + 1 ≤ (Finset.univ.filter fun j : Fin (3 * k + 1) => v 2 j = true).card) :=
        of_decide_eq_false h12.symm
      omega

/-- End-to-end instantiation of Theorem 14: Ordered `(1-in-3-SAT, NAE-3-SAT)` lies unconditionally
in `PromiseP`. -/
theorem orderedOneInThreeNAE_mem_PromiseP :
    orderedOneInThreeNAE.problem ∈ PromiseP (encCSP encBool encNat) := by
  apply theorem14_algorithm encBool orderedOneInThreeNAE_isOrdered
  rw [lowShapley_iff_threshold_polymorphisms orderedOneInThreeNAE_isOrdered]
  intro L₀
  exact ⟨3 * L₀ + 1, L₀ + 1, by omega, by omega, orderedOneInThreeNAE_threshold_poly L₀⟩

/-! ### Concrete Hard Instance: Ordered `1-in-3-SAT` -/

/-- The Boolean Ordered CSP template `1-in-3-SAT` augmented with `x ≤ y`. -/
@[expose] def orderedOneInThreeSAT : BooleanPCSPTemplate Bool where
  arity := fun r => if r then 3 else 2
  semA := fun r xs => if r then oneInThreeSem xs else ordTwoSem xs
  semB := fun r xs => if r then oneInThreeSem xs else ordTwoSem xs
  exists_hom := ⟨id, fun _ _ hx => hx⟩

theorem orderedOneInThreeSAT_isOrdered : orderedOneInThreeSAT.IsOrdered :=
  ⟨false, rfl, fun a b => by simp [orderedOneInThreeSAT, ordTwoSem],
    fun a b => by simp [orderedOneInThreeSAT, ordTwoSem]⟩

/-- Every polymorphism of `orderedOneInThreeSAT` is a dictator, hence has a coordinate of Shapley
value `1`. -/
theorem orderedOneInThreeSAT_exists_shapley_one {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : orderedOneInThreeSAT.IsPolymorphism f) :
    ∃ i : Fin n, (1 : ℝ) ≤ shapleyValue f i := by
  have hmono : Monotone f :=
    orderedOneInThreeSAT.monotone_of_isPolymorphism orderedOneInThreeSAT_isOrdered hf
  have h1in3 : ∀ x y z : Fin n → Bool,
      (∀ j, (if x j then 1 else 0) + (if y j then 1 else 0) + (if z j then 1 else 0) = 1) →
      (if f x then 1 else 0) + (if f y then 1 else 0) + (if f z then 1 else 0) = 1 := by
    intro x y z hxyz
    let v : Fin 3 → Fin n → Bool := ![x, y, z]
    have hv : ∀ j : Fin n, orderedOneInThreeSAT.semA true (List.ofFn fun i => v i j) = true := by
      intro j
      have hl : (List.ofFn fun i : Fin 3 => v i j) = [x j, y j, z j] := by
        simp [List.ofFn_succ, v]
      change oneInThreeSem (List.ofFn fun i : Fin 3 => v i j) = true
      rw [hl, oneInThreeSem, decide_eq_true_eq]
      exact hxyz j
    have hB := hf true v hv
    have hlB : (List.ofFn fun i : Fin 3 => f (v i)) = [f x, f y, f z] := by
      simp [List.ofFn_succ, v]
    change oneInThreeSem (List.ofFn fun i : Fin 3 => f (v i)) = true at hB
    rw [hlB, oneInThreeSem, decide_eq_true_eq] at hB
    exact hB
  have h01 : f (fun _ => false) = false ∧ f (fun _ => true) = true := by
    have h := h1in3 (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => rfl)
    cases h0 : f (fun _ => false) <;> cases h1 : f (fun _ => true) <;>
      simp [h0, h1] at h
    exact ⟨rfl, rfl⟩
  have hcompl : ∀ x : Fin n → Bool, f (fun j => !x j) = !f x := by
    intro x
    have h := h1in3 (fun _ => false) x (fun j => !x j) (fun j => by cases x j <;> rfl)
    rw [h01.1] at h
    cases hx : f x <;> cases hnx : f (fun j => !x j) <;> simp [hx, hnx] at h ⊢
  have hunion : ∀ S T : Finset (Fin n), Disjoint S T →
      f (indVec S) = false → f (indVec T) = false → f (indVec (S ∪ T)) = false := by
    intro S T hdisj hS hT
    have h := h1in3 (indVec S) (indVec T) (fun j => !indVec (S ∪ T) j) (fun j => by
      by_cases hjS : j ∈ S
      · have hjT : j ∉ T := Finset.disjoint_left.1 hdisj hjS
        simp [indVec_apply, hjS, hjT]
      · by_cases hjT : j ∈ T
        · simp [indVec_apply, hjS, hjT]
        · simp [indVec_apply, hjS, hjT])
    rw [hS, hT, hcompl] at h
    cases hu : f (indVec (S ∪ T)) <;> simp [hu] at h ⊢
  -- At least one singleton `{i₀}` satisfies `f (indVec {i₀}) = true`.
  have hex_sing : ∃ i₀ : Fin n, f (indVec {i₀}) = true := by
    by_contra hall
    push Not at hall
    have hallF : ∀ S : Finset (Fin n), f (indVec S) = false := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have hemp : indVec (∅ : Finset (Fin n)) = fun _ => false := funext fun _ => rfl
        rw [hemp]; exact h01.1
      | @insert a s has ih =>
        have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.2 has
        have ha : f (indVec {a}) = false := Bool.eq_false_iff.2 (hall a)
        have hU : ({a} : Finset (Fin n)) ∪ s = insert a s := Finset.singleton_union _ _
        rw [← hU]
        exact hunion {a} s hdisj ha ih
    have huniv : indVec (Finset.univ : Finset (Fin n)) = fun _ => true := by
      funext j; simp [indVec_apply]
    have h1 := hallF Finset.univ
    rw [huniv, h01.2] at h1
    exact Bool.false_ne_true h1.symm
  obtain ⟨i₀, hi₀⟩ := hex_sing
  have hdict : f = fun x => x i₀ := by
    funext x
    cases hx : x i₀
    · have h := h1in3 (indVec {i₀}) x (fun j => !(indVec {i₀} j || x j)) (fun j => by
        by_cases hj : j = i₀
        · subst hj; simp [indVec_apply, hx]
        · cases x j <;> simp [indVec_apply, hj])
      rw [hi₀] at h
      cases hfx : f x
      · rfl
      · simp only [hfx, ↓reduceIte] at h
        split_ifs at h <;> omega
    · apply Bool.eq_true_of_true_le
      rw [← hi₀]
      apply hmono
      intro j
      by_cases hj : j = i₀
      · subst hj; simp [indVec_apply, hx]
      · simp [indVec_apply, hj]
  refine ⟨i₀, ?_⟩
  rw [hdict]
  have hsh : shapleyValue (fun x : Fin n → Bool => x i₀) i₀ = 1 := by
    rw [shapleyValue_eq_integral_pivotal]
    have hpiv : ∀ p : ℝ, pivotalProb (fun x : Fin n → Bool => x i₀) i₀ p = 1 := by
      intro p
      rw [pivotalProb_eq_bernoulliAverage]
      unfold bernoulliAverage bernoulliWeight
      simp only [Function.update_self, and_self, ↓reduceIte, mul_one]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Bool) => if c then p else 1 - p)]
      exact Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
    simp [hpiv]
  linarith

/-- End-to-end instantiation of Theorem 22: under `RichTwoToOneConjecture`, Ordered `1-in-3-SAT`
is `PromiseProblem.NPHard`. -/
theorem orderedOneInThreeSAT_npHard_of_conjecture (hConj : RichTwoToOneConjecture) :
    PromiseProblem.NPHard (encCSP encBool encNat) orderedOneInThreeSAT.problem :=
  theorem22_hardness encBool orderedOneInThreeSAT_isOrdered hConj (by norm_num : (0 : ℝ) < 1)
    fun _ _ hf => orderedOneInThreeSAT_exists_shapley_one hf

end

end Papers.lipics_icalp_2021_37
