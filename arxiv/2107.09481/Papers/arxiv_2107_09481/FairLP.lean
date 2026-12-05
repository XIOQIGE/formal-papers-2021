module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09481.DistanceRounding

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fair-LP Mixed-Integer Linear Program

Formalizes the Mixed-Integer Linear Program (`Fair-LP`, equations `eq:ilp1`–`eq:ilp7`,
`main.tex:586–609`) for budgeted $(\alpha, \beta)$-fair assignment from Section 3 of
`arXiv:2107.09481`.

## Main definitions

* `activeDistClasses`, `activeCheapClasses`: active distance classes and active cheap
  classes $t < 0$ for a center $c \in C$.
* `FairLPSol`: a feasible solution $(x, y)$ to `Fair-LP` with continuous variables
  $x_{ij} \ge 0$ and $k \ell$ integral variables $y_{gi} \in \mathbb{N}$ matching a
  guessed costly profile $z$.
* `FairLPSol.groupClassWeight`: the fractional weight $\lambda_{it}^g =
  \sum_{p_j \in P_g \cap S_{it}} x_{ij}$ entering node $w_{it}$ in the flow network.

## Main results

* `card_activeDistClasses_le`: each center has at most $|P|$ active distance classes.
* `FairLPSol.sum_y_over_groups` and `FairLPSol.sum_y_over_centers`: conservation
  identities $\sum_g y_{gi} = \sum_j x_{ij}$ and $\sum_i y_{gi} = |P_g|$.
* `exists_fairLPSol_of_roundedAssignCost_le` and `exists_fairLPSol_of_assignCost_le`:
  completeness of `Fair-LP` over `CostlyProfile`.
-/

public section

namespace Papers.arxiv_2107_09481

section ActiveClasses

variable {X : Type*} [PseudoMetricSpace X]

/-- All distance classes realized between points of `P` and center `c`. -/
noncomputable def activeDistClasses (ε B : ℝ) (P : Finset X) (c : X) : Finset DistClass :=
  P.image fun p ↦ distClassOf ε B (dist p c)

/-- Membership characterization for `activeDistClasses`. -/
theorem mem_activeDistClasses_iff {ε B : ℝ} {P : Finset X} {c : X} {d : DistClass} :
    d ∈ activeDistClasses ε B P c ↔ ∃ p ∈ P, distClassOf ε B (dist p c) = d :=
  Finset.mem_image

/-- Each center has at most `|P|` active distance classes (`main.tex:613`). -/
theorem card_activeDistClasses_le (ε B : ℝ) (P : Finset X) (c : X) :
    (activeDistClasses ε B P c).card ≤ P.card :=
  Finset.card_image_le

/-- Active cheap positive-distance exponents `t < 0` realized between points of `P` and `c`. -/
noncomputable def activeCheapClasses (ε B : ℝ) (P : Finset X) (c : X) : Finset ℤ :=
  ((activeDistClasses ε B P c).biUnion Option.toFinset).filter fun t ↦ t < 0

/-- Membership characterization for `activeCheapClasses`. -/
theorem mem_activeCheapClasses_iff {ε B : ℝ} {P : Finset X} {c : X} {t : ℤ} :
    t ∈ activeCheapClasses ε B P c ↔
      t < 0 ∧ ∃ p ∈ P, distClassOf ε B (dist p c) = some t := by
  simp only [activeCheapClasses, activeDistClasses, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Option.mem_toFinset]
  constructor
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hopt⟩, hlt⟩
    exact ⟨hlt, p, hp, hopt⟩
  · rintro ⟨hlt, p, hp, hopt⟩
    exact ⟨⟨some t, ⟨p, hp, hopt⟩, rfl⟩, hlt⟩

/-- Every element of `activeCheapClasses` is strictly negative. -/
theorem lt_zero_of_mem_activeCheapClasses {ε B : ℝ} {P : Finset X} {c : X} {t : ℤ}
    (ht : t ∈ activeCheapClasses ε B P c) : t < 0 :=
  (mem_activeCheapClasses_iff.mp ht).1

end ActiveClasses

section FairLPDef

variable {X : Type*} [PseudoMetricSpace X]

/-- A feasible solution `(x, y)` to the Mixed-Integer Linear Program `Fair-LP`
(`main.tex:587–600`, Constraints `eq:ilp1`–`eq:ilp7` together with the discarded-distance
condition `main.tex:580`) for guessed costly-point counts `z : CostlyProfile C ℓ ε`. -/
@[ext]
structure FairLPSol {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ) (α β : Fin ℓ → ℝ)
    (ε B : ℝ) (z : CostlyProfile C ℓ ε) where
  /-- Continuous assignment variables $x_{ij} \ge 0$ (`c : C`, `p : P`). -/
  x : C → P → ℝ
  /-- Integral group-to-center counts $y_{gi} \in \mathbb{Z}_{\ge 0}$ ($k \ell$ variables). -/
  y : Fin ℓ → C → ℕ
  /-- Constraint `eq:ilp7`: nonnegativity $x_{ij} \ge 0$. -/
  x_nonneg : ∀ c : C, ∀ p : P, 0 ≤ x c p
  /-- Discarded-distance rule (`main.tex:580`): $x_{ij} = 0$ whenever $\hat{d}(p_j, c_i) >
  (1 + \epsilon) B$. -/
  x_zero_of_gt : ∀ c : C, ∀ p : P,
    (1 + ε) * B < roundedDist ε B (dist p.1 c.1) → x c p = 0
  /-- Constraint `eq:ilp1`: each point is fractionally assigned to total extent $1$. -/
  sum_x_eq_one : ∀ p : P, ∑ c : C, x c p = 1
  /-- Constraint `eq:ilp2`: group-$g$ fractional weight at center $c_i$ equals $y_{gi}$. -/
  sum_group_eq_y : ∀ c : C, ∀ g : Fin ℓ,
    ∑ p ∈ Finset.univ.filter (fun p : P ↦ group p.1 = g), x c p = (y g c : ℝ)
  /-- Constraint `eq:ilp3`: lower fairness bound $y_{gi} \ge \beta_g \sum_j x_{ij}$. -/
  fair_lower : ∀ c : C, ∀ g : Fin ℓ, β g * (∑ p : P, x c p) ≤ (y g c : ℝ)
  /-- Constraint `eq:ilp4`: upper fairness bound $y_{gi} \le \alpha_g \sum_j x_{ij}$. -/
  fair_upper : ∀ c : C, ∀ g : Fin ℓ, (y g c : ℝ) ≤ α g * (∑ p : P, x c p)
  /-- Constraint `eq:ilp5`: costly-class fractional weight equals guessed $z_{i,t,g}$. -/
  costly_match : ∀ c : C, ∀ t : Fin (maxCostlyClass ε + 1), ∀ g : Fin ℓ,
    ∑ p ∈ Finset.univ.filter (fun p : P ↦
      group p.1 = g ∧ distClassOf ε B (dist p.1 c.1) = some (t.1 : ℤ)), x c p =
      ((z c t g).1 : ℝ)
  /-- Constraint `eq:ilp6`: total fractional rounded load at each center is at most
  $(1 + \epsilon) B$. -/
  load_bound : ∀ c : C,
    (∑ g : Fin ℓ, ∑ t : Fin (maxCostlyClass ε + 1),
      classDist ε B (t.1 : ℤ) * ((z c t g).1 : ℝ)) +
    (∑ t ∈ activeCheapClasses ε B P c.1,
      classDist ε B t *
        ∑ p ∈ Finset.univ.filter (fun p : P ↦ distClassOf ε B (dist p.1 c.1) = some t),
          x c p) ≤ (1 + ε) * B

namespace FairLPSol

variable {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε B : ℝ}
  {z : CostlyProfile C ℓ ε}

/-- Fractional weight $\lambda_{it}^g = \sum_{p_j \in P_g \cap S_{it}} x_{ij}$ assigned from
group `g` and distance class `d` to center `c` (`main.tex:611`). -/
noncomputable def groupClassWeight (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ)
    (c : C) (d : DistClass) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : P ↦
    group p.1 = g ∧ distClassOf ε B (dist p.1 c.1) = d), sol.x c p

/-- Explicit sum formula for `groupClassWeight`. -/
theorem groupClassWeight_eq_sum (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ)
    (c : C) (d : DistClass) :
    sol.groupClassWeight g c d =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦
        group p.1 = g ∧ distClassOf ε B (dist p.1 c.1) = d), sol.x c p := by rfl

/-- `groupClassWeight` is nonnegative. -/
theorem groupClassWeight_nonneg (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ)
    (c : C) (d : DistClass) : 0 ≤ sol.groupClassWeight g c d :=
  Finset.sum_nonneg fun p _ ↦ sol.x_nonneg c p

/-- For any costly exponent `t : Fin (maxCostlyClass ε + 1)`, `groupClassWeight` equals the
integer `z c t g` (`main.tex:645`). -/
theorem groupClassWeight_costly (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ)
    (c : C) (t : Fin (maxCostlyClass ε + 1)) :
    sol.groupClassWeight g c (some (t.1 : ℤ)) = ((z c t g).1 : ℝ) :=
  sol.costly_match c t g

/-- For any positive distance class `t` exceeding `maxCostlyClass ε`, `groupClassWeight` is zero
(since every point in that class has rounded distance exceeding `(1 + ε) B`). -/
theorem groupClassWeight_of_gt_maxCostlyClass (sol : FairLPSol P C group α β ε B z)
    (hε : 0 < ε) (hB : 0 < B) (g : Fin ℓ) (c : C) {t : ℤ}
    (ht : (maxCostlyClass ε : ℤ) < t) :
    sol.groupClassWeight g c (some t) = 0 := by
  unfold groupClassWeight
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  apply sol.x_zero_of_gt c p
  rw [roundedDist_eq_distClassVal, hp.2, distClassVal_some]
  by_contra hle
  have hle' := le_maxCostlyClass_of_classDist_le hε hB (not_lt.mp hle)
  omega

/-- Summing `groupClassWeight` over all active distance classes at center `c` recovers `y g c`. -/
theorem sum_groupClassWeight_active (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : C) :
    ∑ d ∈ activeDistClasses ε B P c.1, sol.groupClassWeight g c d = (sol.y g c : ℝ) := by
  classical
  unfold groupClassWeight
  rw [← sol.sum_group_eq_y c g]
  have hpart :
      (Finset.univ.filter fun p : P ↦ group p.1 = g) =
      (activeDistClasses ε B P c.1).biUnion fun d ↦
        Finset.univ.filter fun p : P ↦
          group p.1 = g ∧ distClassOf ε B (dist p.1 c.1) = d := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_activeDistClasses_iff]
    constructor
    · intro hgp
      exact ⟨distClassOf ε B (dist p.1 c.1), ⟨p.1, p.2, rfl⟩, hgp, rfl⟩
    · rintro ⟨_, _, hgp, _⟩
      exact hgp
  rw [hpart, Finset.sum_biUnion]
  intro d₁ _ d₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  exact hne (hp₁.2.symm.trans hp₂.2)

/-- Summing `groupClassWeight` over all groups `g : Fin ℓ` equals the total fractional weight in
distance class `d` at center `c`. -/
theorem sum_groupClassWeight_groups (sol : FairLPSol P C group α β ε B z) (c : C) (d : DistClass) :
    ∑ g : Fin ℓ, sol.groupClassWeight g c d =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ distClassOf ε B (dist p.1 c.1) = d), sol.x c p := by
  classical
  unfold groupClassWeight
  have hpart :
      (Finset.univ.filter fun p : P ↦ distClassOf ε B (dist p.1 c.1) = d) =
      Finset.univ.biUnion fun g : Fin ℓ ↦
        Finset.univ.filter fun p : P ↦
          group p.1 = g ∧ distClassOf ε B (dist p.1 c.1) = d := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hd ↦ ⟨group p.1, rfl, hd⟩, fun ⟨_, _, hd⟩ ↦ hd⟩
  rw [hpart, Finset.sum_biUnion]
  intro g₁ _ g₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  exact hne (hp₁.1.symm.trans hp₂.1)

/-- Summing `y g c` over all groups `g` equals the total fractional weight `∑ p, x c p` at `c`. -/
theorem sum_y_over_groups (sol : FairLPSol P C group α β ε B z) (c : C) :
    ∑ g : Fin ℓ, (sol.y g c : ℝ) = ∑ p : P, sol.x c p := by
  classical
  have hrew : ∑ g : Fin ℓ, (sol.y g c : ℝ) =
      ∑ g : Fin ℓ, ∑ p ∈ Finset.univ.filter (fun p : P ↦ group p.1 = g), sol.x c p := by
    refine Finset.sum_congr rfl fun g _ ↦ (sol.sum_group_eq_y c g).symm
  rw [hrew, ← Finset.sum_biUnion]
  · congr 1
    ext p
    simp
  · intro g₁ _ g₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

/-- Summing `y g c` over all centers `c : C` equals `|P_g|` (`main.tex:635`). -/
theorem sum_y_over_centers (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    ∑ c : C, sol.y g c = (groupPoints P group g).card := by
  classical
  have hreal : (∑ c : C, (sol.y g c : ℝ)) = ((groupPoints P group g).card : ℝ) := by
    calc ∑ c : C, (sol.y g c : ℝ)
        = ∑ c : C, ∑ p ∈ Finset.univ.filter (fun p : P ↦ group p.1 = g), sol.x c p :=
          Finset.sum_congr rfl fun c _ ↦ (sol.sum_group_eq_y c g).symm
      _ = ∑ p ∈ Finset.univ.filter (fun p : P ↦ group p.1 = g), ∑ c : C, sol.x c p :=
          Finset.sum_comm
      _ = ∑ _p ∈ Finset.univ.filter (fun p : P ↦ group p.1 = g), (1 : ℝ) :=
          Finset.sum_congr rfl fun p _ ↦ sol.sum_x_eq_one p
      _ = ((Finset.univ.filter (fun p : P ↦ group p.1 = g)).card : ℝ) := by
          simp
      _ = ((groupPoints P group g).card : ℝ) := by
          congr 1
          refine Finset.card_bij (fun (p : P) _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact mem_groupPoints_iff.mpr ⟨p.2, hp⟩
          · intro p₁ _ p₂ _ h
            exact Subtype.ext h
          · intro x hx
            obtain ⟨hxP, hgx⟩ := mem_groupPoints_iff.mp hx
            exact ⟨⟨x, hxP⟩, by simp [hgx], rfl⟩
  exact_mod_cast hreal

/-- Each fractional variable satisfies `x c p ≤ 1`. -/
theorem x_le_one (sol : FairLPSol P C group α β ε B z) (c : C) (p : P) : sol.x c p ≤ 1 := by
  rw [← sol.sum_x_eq_one p]
  exact Finset.single_le_sum (fun c' _ ↦ sol.x_nonneg c' p) (Finset.mem_univ c)

end FairLPSol

/-- **Completeness of `Fair-LP` (`main.tex:602`)**: every fair assignment `φ` of rounded cost at
most `(1 + ε) B` induces a costly-point profile `z : CostlyProfile C ℓ ε` and a feasible solution
`(x, y)` to `Fair-LP`. -/
theorem exists_fairLPSol_of_roundedAssignCost_le [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {φ : X → X}
    (hfair : IsFairAssignment P C group α β φ)
    (hcost : roundedAssignCost ε B P C φ ≤ (1 + ε) * B) :
    ∃ z : CostlyProfile C ℓ ε, Nonempty (FairLPSol P C group α β ε B z) := by
  classical
  have hload : ∀ c : C, roundedAssignLoad ε B P φ c.1 ≤ (1 + ε) * B := by
    intro c
    exact (roundedAssignCost_le_iff ⟨c.1, c.2⟩ φ).mp hcost c.1 c.2
  have hcard_lt : ∀ (c : C) (t : Fin (maxCostlyClass ε + 1)) (g : Fin ℓ),
      ((assignedGroupPoints P group φ g c.1).filter fun p ↦
        distClassOf ε B (dist p c.1) = some (t.1 : ℤ)).card < costlyCap ε + 1 := by
    intro c t g
    apply Nat.lt_succ_of_le
    refine card_costly_subset_le hε hB (P := P) (φ := φ) (c := c.1) ?_ ?_ (hload c)
    · intro p hp
      simp only [Finset.mem_filter, mem_assignedGroupPoints_iff] at hp
      exact mem_assignedPoints_iff.mpr ⟨hp.1.1, hp.1.2.2⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [roundedDist_eq_distClassVal, hp.2, distClassVal_some, isCostly_classDist_iff hε hB]
      exact Int.natCast_nonneg t.1
  let z : CostlyProfile C ℓ ε := fun c t g ↦
    ⟨((assignedGroupPoints P group φ g c.1).filter fun p ↦
      distClassOf ε B (dist p c.1) = some (t.1 : ℤ)).card, hcard_lt c t g⟩
  let x : C → P → ℝ := fun c p ↦ if φ p.1 = c.1 then 1 else 0
  let y : Fin ℓ → C → ℕ := fun g c ↦ (assignedGroupPoints P group φ g c.1).card
  obtain ⟨hmap, hfair'⟩ := isFairAssignment_iff.mp hfair
  have hsum_sub : ∀ (Q : X → Prop) [DecidablePred Q] (c : C),
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ Q p.1), x c p =
        (((assignedPoints P φ c.1).filter Q).card : ℝ) := by
    intro Q _ c
    simp only [x, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    congr 1
    refine Finset.card_bij (fun (p : P) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨mem_assignedPoints_iff.mpr ⟨p.2, hp.2⟩, hp.1⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro q hq
      simp only [Finset.mem_filter, mem_assignedPoints_iff] at hq
      exact ⟨⟨q, hq.1.1⟩, by simp [hq.2, hq.1.2], rfl⟩
  have hsum_all : ∀ c : C, ∑ p : P, x c p = ((assignedPoints P φ c.1).card : ℝ) := by
    intro c
    have h := hsum_sub (fun _ ↦ True) c
    simpa using h
  refine ⟨z, ⟨{
    x := x
    y := y
    x_nonneg := fun c p ↦ by dsimp only [x]; split_ifs <;> norm_num
    x_zero_of_gt := fun c p hgt ↦ by
      dsimp only [x]
      split_ifs with hφc
      · exfalso
        have hmem : p.1 ∈ assignedPoints P φ c.1 := mem_assignedPoints_iff.mpr ⟨p.2, hφc⟩
        have hle1 : roundedDist ε B (dist p.1 c.1) ≤ roundedAssignLoad ε B P φ c.1 := by
          rw [roundedAssignLoad_eq_sum]
          exact Finset.single_le_sum (f := fun q ↦ roundedDist ε B (dist q c.1))
            (fun _ _ ↦ roundedDist_nonneg hε.le hB.le _) hmem
        linarith [hload c]
      · rfl
    sum_x_eq_one := fun p ↦ by
      dsimp only [x]
      rw [Finset.sum_eq_single ⟨φ p.1, hmap p.1 p.2⟩]
      · simp
      · intro c _ hne
        have hne' : φ p.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    sum_group_eq_y := fun c g ↦ by
      rw [hsum_sub (fun q ↦ group q = g) c]
      congr 2
      ext q
      simp only [Finset.mem_filter, mem_assignedPoints_iff, mem_assignedGroupPoints_iff]
      tauto
    fair_lower := fun c g ↦ by
      rw [hsum_all c]
      exact (hfair' c.1 c.2 g).1
    fair_upper := fun c g ↦ by
      rw [hsum_all c]
      exact (hfair' c.1 c.2 g).2
    costly_match := fun c t g ↦ by
      rw [hsum_sub (fun q ↦ group q = g ∧ distClassOf ε B (dist q c.1) = some (t.1 : ℤ)) c]
      dsimp only [z]
      congr 2
      ext q
      simp only [Finset.mem_filter, mem_assignedPoints_iff, mem_assignedGroupPoints_iff]
      tauto
    load_bound := fun c ↦ by
      set A := assignedPoints P φ c.1
      set Scostly := A.filter fun q ↦
        ∃ t : Fin (maxCostlyClass ε + 1), distClassOf ε B (dist q c.1) = some (t.1 : ℤ)
      set Scheap := A.filter fun q ↦
        ∃ t ∈ activeCheapClasses ε B P c.1, distClassOf ε B (dist q c.1) = some t
      have hcostly_eq :
          ∑ g : Fin ℓ, ∑ t : Fin (maxCostlyClass ε + 1),
            classDist ε B (t.1 : ℤ) * ((z c t g).1 : ℝ) =
          ∑ q ∈ Scostly, roundedDist ε B (dist q c.1) := by
        have h1 : ∀ (g : Fin ℓ) (t : Fin (maxCostlyClass ε + 1)),
            classDist ε B (t.1 : ℤ) * ((z c t g).1 : ℝ) =
              ∑ q ∈ (assignedGroupPoints P group φ g c.1).filter
                (fun q ↦ distClassOf ε B (dist q c.1) = some (t.1 : ℤ)),
                roundedDist ε B (dist q c.1) := by
          intro g t
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp only [Finset.mem_filter] at hq
          rw [roundedDist_eq_distClassVal, hq.2, distClassVal_some]
        simp_rw [h1]
        have hdisj_t : ∀ g : Fin ℓ,
            ((Finset.univ : Finset (Fin (maxCostlyClass ε + 1))) :
              Set (Fin (maxCostlyClass ε + 1))).PairwiseDisjoint
              fun t ↦ (assignedGroupPoints P group φ g c.1).filter
                (fun q ↦ distClassOf ε B (dist q c.1) = some (t.1 : ℤ)) := by
          intro g t₁ _ t₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro q hq₁ hq₂
          simp only [Finset.mem_filter] at hq₁ hq₂
          have heq : (t₁.1 : ℤ) = (t₂.1 : ℤ) := Option.some.inj (hq₁.2.symm.trans hq₂.2)
          exact hne (Fin.ext (Int.ofNat.inj heq))
        simp_rw [← Finset.sum_biUnion (hdisj_t _)]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext q
          simp only [Scostly, A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            mem_assignedGroupPoints_iff, mem_assignedPoints_iff]
          constructor
          · rintro ⟨g, t, ⟨⟨hqP, _, hφq⟩, hdt⟩⟩
            exact ⟨⟨hqP, hφq⟩, t, hdt⟩
          · rintro ⟨⟨hqP, hφq⟩, t, hdt⟩
            exact ⟨group q, t, ⟨hqP, rfl, hφq⟩, hdt⟩
        · intro g₁ _ g₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro q hq₁ hq₂
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            mem_assignedGroupPoints_iff] at hq₁ hq₂
          rcases hq₁ with ⟨_, ⟨_, hg₁, _⟩, _⟩
          rcases hq₂ with ⟨_, ⟨_, hg₂, _⟩, _⟩
          exact hne (hg₁.symm.trans hg₂)
      have hcheap_eq :
          ∑ t ∈ activeCheapClasses ε B P c.1,
            classDist ε B t *
              ∑ p ∈ Finset.univ.filter (fun p : P ↦ distClassOf ε B (dist p.1 c.1) = some t),
                x c p =
          ∑ q ∈ Scheap, roundedDist ε B (dist q c.1) := by
        have h1 : ∀ t ∈ activeCheapClasses ε B P c.1,
            classDist ε B t *
              ∑ p ∈ Finset.univ.filter (fun p : P ↦ distClassOf ε B (dist p.1 c.1) = some t),
                x c p =
            ∑ q ∈ A.filter (fun q ↦ distClassOf ε B (dist q c.1) = some t),
              roundedDist ε B (dist q c.1) := by
          intro t _
          rw [hsum_sub (fun q ↦ distClassOf ε B (dist q c.1) = some t) c]
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp only [Finset.mem_filter] at hq
          rw [roundedDist_eq_distClassVal, hq.2, distClassVal_some]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
        · congr 1
          ext q
          simp only [Scheap, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨t, ht, hqA, hd⟩ ↦ ⟨hqA, t, ht, hd⟩, fun ⟨hqA, t, ht, hd⟩ ↦ ⟨t, ht, hqA, hd⟩⟩
        · intro t₁ _ t₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro q hq₁ hq₂
          simp only [Finset.mem_filter] at hq₁ hq₂
          exact hne (Option.some.inj (hq₁.2.symm.trans hq₂.2))
      have hdisj : Disjoint Scostly Scheap := by
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [Scostly, Scheap, Finset.mem_filter] at hq₁ hq₂
        rcases hq₁.2 with ⟨t₁, ht₁⟩
        rcases hq₂.2 with ⟨t₂, ht₂mem, ht₂⟩
        have heq : (t₁.1 : ℤ) = t₂ := Option.some.inj (ht₁.symm.trans ht₂)
        have hlt : t₂ < 0 := lt_zero_of_mem_activeCheapClasses ht₂mem
        omega
      rw [hcostly_eq, hcheap_eq, ← Finset.sum_union hdisj]
      have hsub : Scostly ∪ Scheap ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hleA : ∑ q ∈ Scostly ∪ Scheap, roundedDist ε B (dist q c.1) ≤
          roundedAssignLoad ε B P φ c.1 := by
        rw [roundedAssignLoad_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ roundedDist_nonneg hε.le hB.le _
      exact le_trans hleA (hload c)
  }⟩⟩

/-- **Completeness of `Fair-LP` from original budget `B` (`main.tex:568, 602`)**: every fair
assignment `φ` with original cost at most `B` induces a costly profile `z` and a feasible
solution to `Fair-LP`. -/
theorem exists_fairLPSol_of_assignCost_le [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {φ : X → X}
    (hfair : IsFairAssignment P C group α β φ) (hcost : assignCost P C φ ≤ B) :
    ∃ z : CostlyProfile C ℓ ε, Nonempty (FairLPSol P C group α β ε B z) :=
  exists_fairLPSol_of_roundedAssignCost_le hε hB hfair
    (roundedAssignCost_le_of_assignCost_le hε hB hcost)

/-- Number of integral variables $\{y_{gi} : g \in [\ell], c_i \in C\}$ in `Fair-LP`
(`main.tex:609`): $K = k \ell$. -/
def fairLPIntegralVarCount (C : Finset X) (ℓ : ℕ) : ℕ :=
  C.card * ℓ

/-- Number of continuous variables $\{x_{ij} : c_i \in C, p_j \in P\}$ in `Fair-LP`: $k n$. -/
def fairLPContinuousVarCount (P C : Finset X) : ℕ :=
  C.card * P.card

end FairLPDef

end Papers.arxiv_2107_09481
