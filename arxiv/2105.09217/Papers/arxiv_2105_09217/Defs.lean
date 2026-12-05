module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Geometric Packing Lemmas for Euclidean Dispersion

This module defines the `γ`-dispersion objective (`pointCost`, `dispersionCost`,
`optDispersionCost`), optimality and solution-point predicates (`IsOptimalDispersion`,
`IsTwoSolutionPoint`, `IsOneSolutionPoint`), closed and open disk subsets (`closedDiskPoints`,
`openDiskPoints`), subset enumeration (`chooseFinsets`), and the shared Euclidean packing,
boundary-characterization, and bipartite double-counting lemmas used across Sections 3 and 4 of
arXiv:2105.09217.

## Main definitions

- `pointCost`: sum of distances from a point `p` to its `γ` nearest distinct neighbors in `S \ {p}`.
- `dispersionCost`: minimum of `pointCost γ p S` over `p ∈ S`.
- `optDispersionCost`: maximum of `dispersionCost γ S` over `k`-element subsets `S ⊆ P`.
- `IsOptimalDispersion`: predicate that `S ⊆ P` has size `k` and maximizes `dispersionCost γ`.
- `IsTwoSolutionPoint` / `IsOneSolutionPoint`: solution point and supporting point(s) attaining
  `dispersionCost 2 S` / `dispersionCost 1 S`.
- `closedDiskPoints` / `openDiskPoints`: points of a finite set in a closed / open metric ball.
- `chooseFinsets`: enumerates all `m`-element subsets of a list as `Finset`s.

## Main results

- `dispersionCost_two_triple_le_of_closedBall`: any three distinct points in a closed ball of
  radius `r` in a real inner product space have `2`-dispersion cost at most `2 * √3 * r`.
- `sphere_and_centroid_of_dispersionCost_two_triple_ge`: equality forces all three points onto the
  boundary sphere with centroid at the center.
- `closedDiskPoints_card_le_three_and_boundary`: at most three optimal points lie in a closed disk
  of radius `ρ = cost₂(S*) / (2√3)`, and if three do, all three lie on its boundary.
- `exists_mem_sdiff_card_filter_lt_two`: strengthened bipartite double-counting yielding an
  optimal point outside `S` whose disk meets `S` in at most one point.
-/

public section

namespace Papers.arxiv_2105_09217

section ChooseFinsets

variable {X : Type*}

/-- The finite set of elements appearing in a list `P`, avoiding `[DecidableEq]` typeclass
arguments on real Euclidean spaces. -/
noncomputable def listToFinset (P : List X) : Finset X := by
  classical
  exact P.toFinset

/-- Membership in `listToFinset P` coincides with list membership in `P`. -/
@[simp]
theorem mem_listToFinset {x : X} {P : List X} : x ∈ listToFinset P ↔ x ∈ P := by
  classical
  simp [listToFinset]

/-- The cardinality of `listToFinset P` equals `P.length` when `P` has no duplicates. -/
theorem card_listToFinset_of_nodup {P : List X} (hnd : P.Nodup) :
    (listToFinset P).card = P.length := by
  classical
  simpa [listToFinset] using List.toFinset_card_of_nodup hnd

/-- Enumerates all `m`-element subsets of a list `P` as `Finset`s (in lexicographic order of
indices). -/
noncomputable def chooseFinsets : ℕ → List X → List (Finset X)
  | 0, _ => [∅]
  | _ + 1, [] => []
  | m + 1, x :: xs => by
    classical
    exact (chooseFinsets m xs).map (insert x) ++ chooseFinsets (m + 1) xs

/-- The number of subsets returned by `chooseFinsets m P` equals `P.length.choose m`. -/
theorem length_chooseFinsets (m : ℕ) (P : List X) :
    (chooseFinsets m P).length = P.length.choose m := by
  induction m generalizing P with
  | zero =>
    simp [chooseFinsets]
  | succ m ihm =>
    induction P with
    | nil =>
      simp [chooseFinsets]
    | cons x xs ihP =>
      classical
      simp [chooseFinsets, ihm, ihP, Nat.choose_succ_succ]

/-- Every set returned by `chooseFinsets m P` has cardinality `m` and all elements in `P` when `P`
has no duplicates. -/
theorem mem_chooseFinsets_subset_card {m : ℕ} {P : List X} (hnd : P.Nodup)
    {T : Finset X} (hT : T ∈ chooseFinsets m P) :
    (∀ y ∈ T, y ∈ P) ∧ T.card = m := by
  induction m generalizing P T with
  | zero =>
    simp only [chooseFinsets, List.mem_singleton] at hT
    subst hT
    exact ⟨fun _ hy ↦ absurd hy (Finset.notMem_empty _), Finset.card_empty⟩
  | succ m ihm =>
    induction P generalizing T with
    | nil =>
      simp [chooseFinsets] at hT
    | cons x xs ihP =>
      classical
      have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
      simp only [chooseFinsets, List.mem_append, List.mem_map] at hT
      rcases hT with ⟨T', hT', rfl⟩ | hT'
      · have ⟨hsub, hcard⟩ := ihm hxs hT'
        have hxnotT' : x ∉ T' := fun hx ↦ hxnot (hsub x hx)
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [Finset.mem_insert] at hy
          rw [List.mem_cons]
          exact hy.imp id (hsub y)
        · rw [Finset.card_insert_of_notMem hxnotT', hcard]
      · have ⟨hsub, hcard⟩ := ihP hxs hT'
        exact ⟨fun y hy ↦ List.mem_cons_of_mem x (hsub y hy), hcard⟩

/-- Every `m`-element `Finset` whose elements belong to `P` appears in `chooseFinsets m P` when
`P` has no duplicates. -/
theorem mem_chooseFinsets_of_subset_card {m : ℕ} {P : List X} (hnd : P.Nodup)
    {T : Finset X} (hsub : ∀ y ∈ T, y ∈ P) (hcard : T.card = m) :
    T ∈ chooseFinsets m P := by
  induction P generalizing m T with
  | nil =>
    have hT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      List.not_mem_nil (hsub y hy)
    subst hT
    simp only [Finset.card_empty] at hcard
    subst hcard
    simp [chooseFinsets]
  | cons x xs ihP =>
    cases m with
    | zero =>
      have hT : T = ∅ := Finset.card_eq_zero.mp hcard
      subst hT
      simp [chooseFinsets]
    | succ m =>
      classical
      have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      simp only [chooseFinsets, List.mem_append, List.mem_map]
      by_cases hxT : x ∈ T
      · left
        refine ⟨T.erase x, ?_, Finset.insert_erase hxT⟩
        apply ihP hxs
        · intro y hy
          have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
          exact (List.mem_cons.mp (hsub y hyT)).resolve_left hyne
        · rw [Finset.card_erase_of_mem hxT, hcard]
          omega
      · right
        apply ihP hxs _ hcard
        intro y hy
        exact (List.mem_cons.mp (hsub y hy)).resolve_left (fun hEq ↦ hxT (hEq ▸ hy))

/-- Elementary polynomial bound `n.choose 3 ≤ n ^ 3`. -/
theorem choose_three_le_pow_three (n : ℕ) : n.choose 3 ≤ n ^ 3 := by
  have h2 : ∀ m : ℕ, m.choose 2 ≤ m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    have := h2 n
    nlinarith

end ChooseFinsets

section DispersionDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- The `γ`-dispersion cost of a point `p` with respect to a finite set `S`: the minimum sum of
distances from `p` to a `γ`-element subset of `S \ {p}`, or `0` if `|S \ {p}| < γ`. -/
noncomputable def pointCost (γ : ℕ) (p : X) (S : Finset X) : ℝ := by
  classical
  exact if h : ((S.erase p).powersetCard γ).Nonempty then
    ((S.erase p).powersetCard γ).inf' h (fun T ↦ ∑ q ∈ T, dist p q)
  else 0

/-- The `γ`-dispersion cost of a finite set `S`: the minimum of `pointCost γ p S` over `p ∈ S`,
or `0` if `S` is empty. -/
noncomputable def dispersionCost (γ : ℕ) (S : Finset X) : ℝ :=
  if h : S.Nonempty then
    S.inf' h (fun p ↦ pointCost γ p S)
  else 0

/-- The optimal `γ`-dispersion cost among all `k`-element subsets of `P`, or `0` if `|P| < k`. -/
noncomputable def optDispersionCost (γ : ℕ) (P : Finset X) (k : ℕ) : ℝ :=
  if h : (P.powersetCard k).Nonempty then
    (P.powersetCard k).sup' h (fun S ↦ dispersionCost γ S)
  else 0

/-- `S` is an optimal `k`-element solution for the `γ`-dispersion problem on `P`. -/
structure IsOptimalDispersion (γ : ℕ) (P : Finset X) (k : ℕ) (S : Finset X) : Prop where
  /-- The solution is a subset of `P`. -/
  subset : S ⊆ P
  /-- The solution has cardinality `k`. -/
  card_eq : S.card = k
  /-- Every `k`-element subset of `P` has `γ`-dispersion cost at most that of `S`. -/
  le_of_card_eq : ∀ T ⊆ P, T.card = k → dispersionCost γ T ≤ dispersionCost γ S

/-- `s₀` is a `2`-dispersion solution point of `S` with supporting points `sᵣ, sₜ` when all three
are pairwise distinct points of `S` and `dispersionCost 2 S = dist s₀ sᵣ + dist s₀ sₜ`. -/
structure IsTwoSolutionPoint (S : Finset X) (s₀ sᵣ sₜ : X) : Prop where
  /-- The solution point belongs to `S`. -/
  mem_s₀ : s₀ ∈ S
  /-- The first supporting point belongs to `S`. -/
  mem_sᵣ : sᵣ ∈ S
  /-- The second supporting point belongs to `S`. -/
  mem_sₜ : sₜ ∈ S
  /-- The first supporting point is distinct from `s₀`. -/
  sᵣ_ne_s₀ : sᵣ ≠ s₀
  /-- The second supporting point is distinct from `s₀`. -/
  sₜ_ne_s₀ : sₜ ≠ s₀
  /-- The two supporting points are distinct. -/
  sᵣ_ne_sₜ : sᵣ ≠ sₜ
  /-- The `2`-dispersion cost of `S` equals `dist s₀ sᵣ + dist s₀ sₜ`. -/
  cost_eq : dispersionCost 2 S = dist s₀ sᵣ + dist s₀ sₜ

/-- `s₀` is a `1`-dispersion solution point of `S` with supporting point `sᵣ` when both belong to
`S`, are distinct, and satisfy `dispersionCost 1 S = dist s₀ sᵣ`. -/
structure IsOneSolutionPoint (S : Finset X) (s₀ sᵣ : X) : Prop where
  /-- The solution point belongs to `S`. -/
  mem_s₀ : s₀ ∈ S
  /-- The supporting point belongs to `S`. -/
  mem_sᵣ : sᵣ ∈ S
  /-- The supporting point is distinct from `s₀`. -/
  sᵣ_ne_s₀ : sᵣ ≠ s₀
  /-- The `1`-dispersion cost of `S` equals `dist s₀ sᵣ`. -/
  cost_eq : dispersionCost 1 S = dist s₀ sᵣ

/-- Points of `S` contained in the closed disk of center `p` and radius `r` (`dist p q ≤ r`). -/
noncomputable def closedDiskPoints (p : X) (r : ℝ) (S : Finset X) : Finset X := by
  classical
  exact S.filter (fun q ↦ dist p q ≤ r)

/-- Points of `S` properly contained in the open disk of center `p` and radius `r`
(`dist p q < r`). -/
noncomputable def openDiskPoints (p : X) (r : ℝ) (S : Finset X) : Finset X := by
  classical
  exact S.filter (fun q ↦ dist p q < r)

/-- Membership characterization for `closedDiskPoints`. -/
theorem mem_closedDiskPoints {p q : X} {r : ℝ} {S : Finset X} :
    q ∈ closedDiskPoints p r S ↔ q ∈ S ∧ dist p q ≤ r := by
  classical
  simp [closedDiskPoints]

/-- Membership characterization for `openDiskPoints`. -/
theorem mem_openDiskPoints {p q : X} {r : ℝ} {S : Finset X} :
    q ∈ openDiskPoints p r S ↔ q ∈ S ∧ dist p q < r := by
  classical
  simp [openDiskPoints]

/-- `closedDiskPoints p r S` is a subset of `S`. -/
theorem closedDiskPoints_subset (p : X) (r : ℝ) (S : Finset X) :
    closedDiskPoints p r S ⊆ S := fun _ hq ↦ (mem_closedDiskPoints.mp hq).1

/-- `openDiskPoints p r S` is a subset of `S`. -/
theorem openDiskPoints_subset (p : X) (r : ℝ) (S : Finset X) :
    openDiskPoints p r S ⊆ S := fun _ hq ↦ (mem_openDiskPoints.mp hq).1

/-- Every point properly contained in a disk is also contained in the closed disk. -/
theorem openDiskPoints_subset_closedDiskPoints (p : X) (r : ℝ) (S : Finset X) :
    openDiskPoints p r S ⊆ closedDiskPoints p r S := fun _ hq ↦
  let ⟨hS, hlt⟩ := mem_openDiskPoints.mp hq
  mem_closedDiskPoints.mpr ⟨hS, hlt.le⟩

/-- `pointCost` is always nonnegative. -/
theorem pointCost_nonneg (γ : ℕ) (p : X) (S : Finset X) : 0 ≤ pointCost γ p S := by
  classical
  unfold pointCost
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro T _
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · exact le_rfl

/-- `dispersionCost` is always nonnegative. -/
theorem dispersionCost_nonneg (γ : ℕ) (S : Finset X) : 0 ≤ dispersionCost γ S := by
  unfold dispersionCost
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro p _
    exact pointCost_nonneg γ p S
  · exact le_rfl

/-- Lower bound characterization for `pointCost γ p S` whenever `γ + 1 ≤ |S|`. -/
theorem le_pointCost_iff {γ : ℕ} {p : X} {S : Finset X} {r : ℝ} (hcard : γ + 1 ≤ S.card) :
    r ≤ pointCost γ p S ↔
      ∀ T ⊆ S, p ∉ T → T.card = γ → r ≤ ∑ q ∈ T, dist p q := by
  classical
  have hle : γ ≤ (S.erase p).card := by
    by_cases hp : p ∈ S
    · rw [Finset.card_erase_of_mem hp]; omega
    · rw [Finset.erase_eq_of_notMem hp]; omega
  have hne : ((S.erase p).powersetCard γ).Nonempty := Finset.powersetCard_nonempty.mpr hle
  unfold pointCost
  simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
  constructor
  · intro h T hTS hpT hTcard
    apply h T
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hTcard⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxp ↦ hpT (hxp ▸ hx), hTS hx⟩
  · intro h T hT
    rw [Finset.mem_powersetCard] at hT
    exact h T (hT.1.trans (Finset.erase_subset p S))
      (fun hp ↦ (Finset.mem_erase.mp (hT.1 hp)).1 rfl) hT.2

/-- Upper bound on `pointCost γ p S` from any `γ`-element subset of `S \ {p}`. -/
theorem pointCost_le_sum {γ : ℕ} {p : X} {S T : Finset X}
    (hTS : T ⊆ S) (hpT : p ∉ T) (hTcard : T.card = γ) :
    pointCost γ p S ≤ ∑ q ∈ T, dist p q := by
  classical
  have hTmem : T ∈ (S.erase p).powersetCard γ := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hTcard⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxp ↦ hpT (hxp ▸ hx), hTS hx⟩
  have hne : ((S.erase p).powersetCard γ).Nonempty := ⟨T, hTmem⟩
  unfold pointCost
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun U ↦ ∑ q ∈ U, dist p q) hTmem

/-- `pointCost γ p S` is attained by some `γ`-element subset of `S \ {p}` whenever enough
neighbors exist. -/
theorem exists_pointCost_eq_sum {γ : ℕ} {p : X} {S : Finset X} (hcard : γ + 1 ≤ S.card) :
    ∃ T ⊆ S, p ∉ T ∧ T.card = γ ∧ pointCost γ p S = ∑ q ∈ T, dist p q := by
  classical
  have hle : γ ≤ (S.erase p).card := by
    by_cases hp : p ∈ S
    · rw [Finset.card_erase_of_mem hp]; omega
    · rw [Finset.erase_eq_of_notMem hp]; omega
  have hne : ((S.erase p).powersetCard γ).Nonempty := Finset.powersetCard_nonempty.mpr hle
  obtain ⟨T, hTmem, hTeq⟩ := Finset.exists_mem_eq_inf' hne (fun T ↦ ∑ q ∈ T, dist p q)
  rw [Finset.mem_powersetCard] at hTmem
  refine ⟨T, hTmem.1.trans (Finset.erase_subset p S),
    fun hp ↦ (Finset.mem_erase.mp (hTmem.1 hp)).1 rfl, hTmem.2, ?_⟩
  unfold pointCost
  simp only [hne, ↓reduceDIte, hTeq]

/-- Lower bound characterization for `dispersionCost γ S`. -/
theorem le_dispersionCost_iff {γ : ℕ} {S : Finset X} {r : ℝ} (hS : S.Nonempty) :
    r ≤ dispersionCost γ S ↔ ∀ p ∈ S, r ≤ pointCost γ p S := by
  unfold dispersionCost
  simp only [hS, ↓reduceDIte, Finset.le_inf'_iff]

/-- `dispersionCost γ S` is at most `pointCost γ p S` for every `p ∈ S`. -/
theorem dispersionCost_le_pointCost {γ : ℕ} {S : Finset X} {p : X} (hp : p ∈ S) :
    dispersionCost γ S ≤ pointCost γ p S := by
  have hS : S.Nonempty := ⟨p, hp⟩
  unfold dispersionCost
  simp only [hS, ↓reduceDIte]
  exact Finset.inf'_le (fun q ↦ pointCost γ q S) hp

/-- `pointCost` is antitone in the set `S` whenever the smaller set has enough neighbors. -/
theorem pointCost_anti {γ : ℕ} {p : X} {S₁ S₂ : Finset X}
    (hsub : S₁ ⊆ S₂) (hcard : γ + 1 ≤ S₁.card) :
    pointCost γ p S₂ ≤ pointCost γ p S₁ := by
  obtain ⟨T, hTS₁, hpT, hTcard, hTeq⟩ := exists_pointCost_eq_sum (p := p) hcard
  rw [hTeq]
  exact pointCost_le_sum (hTS₁.trans hsub) hpT hTcard

/-- `dispersionCost` is antitone in `S` whenever the smaller set has at least `γ + 1` points. -/
theorem dispersionCost_anti {γ : ℕ} {S₁ S₂ : Finset X}
    (hsub : S₁ ⊆ S₂) (hcard : γ + 1 ≤ S₁.card) :
    dispersionCost γ S₂ ≤ dispersionCost γ S₁ := by
  have hS₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpS₁, hpeq⟩ := Finset.exists_mem_eq_inf' hS₁ (fun p ↦ pointCost γ p S₁)
  calc
    dispersionCost γ S₂ ≤ pointCost γ p S₂ := dispersionCost_le_pointCost (hsub hpS₁)
    _ ≤ pointCost γ p S₁ := pointCost_anti hsub hcard
    _ = dispersionCost γ S₁ := by
      unfold dispersionCost
      simp only [hS₁, ↓reduceDIte, hpeq]

/-- Lower bound characterization for `pointCost 1 p S`. -/
theorem le_pointCost_one_iff {p : X} {S : Finset X} {r : ℝ} (hcard : 2 ≤ S.card) :
    r ≤ pointCost 1 p S ↔ ∀ q ∈ S, q ≠ p → r ≤ dist p q := by
  classical
  rw [le_pointCost_iff (γ := 1) hcard]
  constructor
  · intro h q hq hqp
    have := h {q} (Finset.singleton_subset_iff.mpr hq)
      (by simp [hqp.symm]) (Finset.card_singleton q)
    simpa using this
  · intro h T hTS hpT hTcard
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hTcard
    have hqS : q ∈ S := hTS (Finset.mem_singleton_self q)
    have hqp : q ≠ p := fun hEq ↦ hpT (by simp [hEq])
    simpa using h q hqS hqp

/-- Lower bound characterization for `dispersionCost 1 S`. -/
theorem le_dispersionCost_one_iff {S : Finset X} {r : ℝ} (hcard : 2 ≤ S.card) :
    r ≤ dispersionCost 1 S ↔ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ dist p q := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [le_dispersionCost_iff hS]
  constructor
  · intro h p hp q hq hpq
    exact (le_pointCost_one_iff hcard).mp (h p hp) q hq hpq.symm
  · intro h p hp
    exact (le_pointCost_one_iff hcard).mpr fun q hq hqp ↦ h p hp q hq hqp.symm

/-- For distinct `a, b`, `dispersionCost 1 {a, b} = dist a b`. -/
theorem dispersionCost_one_pair [DecidableEq X] {a b : X} (hab : a ≠ b) :
    dispersionCost 1 ({a, b} : Finset X) = dist a b := by
  have hcard : 2 ≤ ({a, b} : Finset X).card := by
    rw [Finset.card_pair hab]
  apply le_antisymm
  · calc
      dispersionCost 1 ({a, b} : Finset X) ≤ pointCost 1 a ({a, b} : Finset X) :=
        dispersionCost_le_pointCost (by simp)
      _ ≤ ∑ q ∈ ({b} : Finset X), dist a q :=
        pointCost_le_sum (by simp) (by simp [hab]) (Finset.card_singleton b)
      _ = dist a b := by simp
  · rw [le_dispersionCost_one_iff hcard]
    intro p hp q hq hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact le_rfl
    · rw [dist_comm]
    · exact absurd rfl hpq

/-- Lower bound characterization for `pointCost 2 p S`. -/
theorem le_pointCost_two_iff {p : X} {S : Finset X} {r : ℝ} (hcard : 3 ≤ S.card) :
    r ≤ pointCost 2 p S ↔
      ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ p → q₂ ≠ p → q₁ ≠ q₂ → r ≤ dist p q₁ + dist p q₂ := by
  classical
  rw [le_pointCost_iff (γ := 2) hcard]
  constructor
  · intro h q₁ hq₁ q₂ hq₂ hq₁p hq₂p h12
    have hsub : ({q₁, q₂} : Finset X) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpnot : p ∉ ({q₁, q₂} : Finset X) := by
      simp [hq₁p.symm, hq₂p.symm]
    have hpair := h {q₁, q₂} hsub hpnot (Finset.card_pair h12)
    simpa [Finset.sum_pair h12] using hpair
  · intro h T hTS hpT hTcard
    obtain ⟨q₁, q₂, h12, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hq₁ : q₁ ∈ S := hTS (by simp)
    have hq₂ : q₂ ∈ S := hTS (by simp)
    have hq₁p : q₁ ≠ p := fun hEq ↦ hpT (by simp [hEq])
    have hq₂p : q₂ ≠ p := fun hEq ↦ hpT (by simp [hEq])
    simpa [Finset.sum_pair h12] using h q₁ hq₁ q₂ hq₂ hq₁p hq₂p h12

/-- Lower bound characterization for `dispersionCost 2 S`. -/
theorem le_dispersionCost_two_iff {S : Finset X} {r : ℝ} (hcard : 3 ≤ S.card) :
    r ≤ dispersionCost 2 S ↔
      ∀ p ∈ S, ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ p → q₂ ≠ p → q₁ ≠ q₂ →
        r ≤ dist p q₁ + dist p q₂ := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [le_dispersionCost_iff hS]
  constructor
  · intro h p hp
    exact (le_pointCost_two_iff hcard).mp (h p hp)
  · intro h p hp
    exact (le_pointCost_two_iff hcard).mpr (h p hp)

/-- Upper bound on `pointCost 2 p S` from any two distinct points `q₁, q₂ ∈ S \ {p}`. -/
theorem pointCost_two_le_add {p q₁ q₂ : X} {S : Finset X}
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hq₁p : q₁ ≠ p) (hq₂p : q₂ ≠ p) (h12 : q₁ ≠ q₂) :
    pointCost 2 p S ≤ dist p q₁ + dist p q₂ := by
  classical
  have hsub : ({q₁, q₂} : Finset X) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpnot : p ∉ ({q₁, q₂} : Finset X) := by
    simp [hq₁p.symm, hq₂p.symm]
  simpa [Finset.sum_pair h12] using pointCost_le_sum hsub hpnot (Finset.card_pair h12)

/-- Upper bound on `dispersionCost 2 S` from any three distinct points of `S`. -/
theorem dispersionCost_two_le_add {p q₁ q₂ : X} {S : Finset X}
    (hp : p ∈ S) (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S)
    (hq₁p : q₁ ≠ p) (hq₂p : q₂ ≠ p) (h12 : q₁ ≠ q₂) :
    dispersionCost 2 S ≤ dist p q₁ + dist p q₂ :=
  (dispersionCost_le_pointCost hp).trans (pointCost_two_le_add hq₁ hq₂ hq₁p hq₂p h12)

/-- For pairwise distinct `a, b, c`, `pointCost 2 a {a, b, c} = dist a b + dist a c`. -/
theorem pointCost_two_triple [DecidableEq X] {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointCost 2 a ({a, b, c} : Finset X) = dist a b + dist a c := by
  have hcard : 3 ≤ ({a, b, c} : Finset X).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  apply le_antisymm
  · exact pointCost_two_le_add (by simp) (by simp) hab.symm hac.symm hbc
  · rw [le_pointCost_two_iff hcard]
    intro q₁ hq₁ q₂ hq₂ hq₁a hq₂a h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
    rcases hq₁ with rfl | rfl | rfl
    · exact absurd rfl hq₁a
    · rcases hq₂ with rfl | rfl | rfl
      · exact absurd rfl hq₂a
      · exact absurd rfl h12
      · exact le_rfl
    · rcases hq₂ with rfl | rfl | rfl
      · exact absurd rfl hq₂a
      · rw [add_comm]
      · exact absurd rfl h12

/-- For pairwise distinct `a, b, c`, `dispersionCost 2 {a, b, c}` equals the minimum of the three
two-edge sums. -/
theorem dispersionCost_two_triple [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dispersionCost 2 ({a, b, c} : Finset X) =
      min (dist a b + dist a c) (min (dist b a + dist b c) (dist c a + dist c b)) := by
  have hset_ba : ({a, b, c} : Finset X) = {b, a, c} := by ext x; simp; tauto
  have hset_ca : ({a, b, c} : Finset X) = {c, a, b} := by ext x; simp; tauto
  have ha : pointCost 2 a ({a, b, c} : Finset X) = dist a b + dist a c :=
    pointCost_two_triple hab hac hbc
  have hb : pointCost 2 b ({a, b, c} : Finset X) = dist b a + dist b c := by
    rw [hset_ba]; exact pointCost_two_triple hab.symm hbc hac
  have hc : pointCost 2 c ({a, b, c} : Finset X) = dist c a + dist c b := by
    rw [hset_ca]; exact pointCost_two_triple hac.symm hbc.symm hab
  have hcard : 3 ≤ ({a, b, c} : Finset X).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · rw [← ha]; exact dispersionCost_le_pointCost (by simp)
    · rw [← hb]; exact dispersionCost_le_pointCost (by simp)
    · rw [← hc]; exact dispersionCost_le_pointCost (by simp)
  · rw [le_dispersionCost_iff (Finset.card_pos.mp (by omega))]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [ha]; exact min_le_left _ _
    · rw [hb]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- Existence of an optimal `k`-element subset for the `γ`-dispersion problem whenever `k ≤ |P|`. -/
theorem exists_isOptimalDispersion {γ k : ℕ} {P : Finset X} (hk : k ≤ P.card) :
    ∃ S, IsOptimalDispersion γ P k S := by
  have hne : (P.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' hne (fun S ↦ dispersionCost γ S)
  rw [Finset.mem_powersetCard] at hSmem
  refine ⟨S, ⟨hSmem.1, hSmem.2, fun T hTP hTcard ↦ ?_⟩⟩
  rw [← hSeq]
  exact Finset.le_sup' (fun S ↦ dispersionCost γ S) (Finset.mem_powersetCard.mpr ⟨hTP, hTcard⟩)

/-- Every optimal `k`-element solution achieves `optDispersionCost γ P k`. -/
theorem IsOptimalDispersion.dispersionCost_eq_opt {γ k : ℕ} {P S : Finset X}
    (hopt : IsOptimalDispersion γ P k S) :
    dispersionCost γ S = optDispersionCost γ P k := by
  have hmem : S ∈ P.powersetCard k := Finset.mem_powersetCard.mpr ⟨hopt.subset, hopt.card_eq⟩
  have hne : (P.powersetCard k).Nonempty := ⟨S, hmem⟩
  unfold optDispersionCost
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.le_sup' (fun T ↦ dispersionCost γ T) hmem
  · rw [Finset.sup'_le_iff]
    intro T hT
    let ⟨hTP, hTcard⟩ := Finset.mem_powersetCard.mp hT
    exact hopt.le_of_card_eq T hTP hTcard

/-- Any finite set of size at least `3` has a `2`-dispersion solution point and two supporting
points. -/
theorem exists_isTwoSolutionPoint {S : Finset X} (hcard : 3 ≤ S.card) :
    ∃ s₀ sᵣ sₜ, IsTwoSolutionPoint S s₀ sᵣ sₜ := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀S, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun p ↦ pointCost 2 p S)
  obtain ⟨T, hTS, hs₀T, hTcard, hTeq⟩ := exists_pointCost_eq_sum (γ := 2) (p := s₀) hcard
  obtain ⟨sᵣ, sₜ, hrt, hTpair⟩ := Finset.card_eq_two.mp hTcard
  subst hTpair
  have hsᵣS : sᵣ ∈ S := hTS (by simp)
  have hsₜS : sₜ ∈ S := hTS (by simp)
  have hr0 : sᵣ ≠ s₀ := fun h ↦ hs₀T (by simp [h])
  have ht0 : sₜ ≠ s₀ := fun h ↦ hs₀T (by simp [h])
  refine ⟨s₀, sᵣ, sₜ, ⟨hs₀S, hsᵣS, hsₜS, hr0, ht0, hrt, ?_⟩⟩
  have hdisp : dispersionCost 2 S = pointCost 2 s₀ S := by
    unfold dispersionCost
    simp only [hS, ↓reduceDIte, hmin]
  rw [hdisp, hTeq, Finset.sum_pair hrt]

/-- Any finite set of size at least `2` has a `1`-dispersion solution point and supporting point. -/
theorem exists_isOneSolutionPoint {S : Finset X} (hcard : 2 ≤ S.card) :
    ∃ s₀ sᵣ, IsOneSolutionPoint S s₀ sᵣ := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀S, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun p ↦ pointCost 1 p S)
  obtain ⟨T, hTS, hs₀T, hTcard, hTeq⟩ := exists_pointCost_eq_sum (γ := 1) (p := s₀) hcard
  obtain ⟨sᵣ, hTsing⟩ := Finset.card_eq_one.mp hTcard
  subst hTsing
  have hsᵣS : sᵣ ∈ S := hTS (by simp)
  have hr0 : sᵣ ≠ s₀ := fun h ↦ hs₀T (by simp [h])
  refine ⟨s₀, sᵣ, ⟨hs₀S, hsᵣS, hr0, ?_⟩⟩
  have hdisp : dispersionCost 1 S = pointCost 1 s₀ S := by
    unfold dispersionCost
    simp only [hS, ↓reduceDIte, hmin]
  rw [hdisp, hTeq, Finset.sum_singleton]

/-- The triple `{s₀, sᵣ, sₜ}` formed by a `2`-solution point and its supporting points has the same
`2`-dispersion cost as `S`. -/
theorem IsTwoSolutionPoint.dispersionCost_triple [DecidableEq X] {S : Finset X} {s₀ sᵣ sₜ : X}
    (hsol : IsTwoSolutionPoint S s₀ sᵣ sₜ) :
    dispersionCost 2 ({s₀, sᵣ, sₜ} : Finset X) = dispersionCost 2 S := by
  rcases hsol with ⟨hs₀, hsᵣ, hsₜ, hr0, ht0, hrt, hcost⟩
  have hsub : ({s₀, sᵣ, sₜ} : Finset X) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : 3 ≤ ({s₀, sᵣ, sₜ} : Finset X).card := by
    rw [Finset.card_insert_of_notMem (by simp [hr0.symm, ht0.symm]), Finset.card_pair hrt]
  apply le_antisymm
  · rw [hcost]
    exact (dispersionCost_le_pointCost (by simp)).trans
      (pointCost_two_le_add (by simp) (by simp) hr0 ht0 hrt)
  · exact dispersionCost_anti hsub hcard

/-- The pair `{s₀, sᵣ}` formed by a `1`-solution point and its supporting point has the same
`1`-dispersion cost as `S`. -/
theorem IsOneSolutionPoint.dispersionCost_pair [DecidableEq X] {S : Finset X} {s₀ sᵣ : X}
    (hsol : IsOneSolutionPoint S s₀ sᵣ) :
    dispersionCost 1 ({s₀, sᵣ} : Finset X) = dispersionCost 1 S := by
  rcases hsol with ⟨_, _, hr0, hcost⟩
  rw [dispersionCost_one_pair hr0.symm, hcost]

end DispersionDefinitions

section MetricPositivity

variable {X : Type*} [MetricSpace X]

/-- In a genuine metric space, `pointCost γ p S > 0` whenever `1 ≤ γ` and `γ + 1 ≤ |S|`. -/
theorem pointCost_pos {γ : ℕ} {p : X} {S : Finset X} (hγ : 1 ≤ γ) (hcard : γ + 1 ≤ S.card) :
    0 < pointCost γ p S := by
  obtain ⟨T, _, hpT, hTcard, hTeq⟩ := exists_pointCost_eq_sum (γ := γ) (p := p) hcard
  rw [hTeq]
  obtain ⟨q, hqT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hqp : p ≠ q := fun hEq ↦ hpT (hEq ▸ hqT)
  exact Finset.sum_pos' (fun _ _ ↦ dist_nonneg) ⟨q, hqT, dist_pos.mpr hqp⟩

/-- In a genuine metric space, `dispersionCost γ S > 0` whenever `1 ≤ γ` and `γ + 1 ≤ |S|`. -/
theorem dispersionCost_pos {γ : ℕ} {S : Finset X} (hγ : 1 ≤ γ) (hcard : γ + 1 ≤ S.card) :
    0 < dispersionCost γ S := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, _, hpeq⟩ := Finset.exists_mem_eq_inf' hS (fun p ↦ pointCost γ p S)
  unfold dispersionCost
  simp only [hS, ↓reduceDIte, hpeq]
  exact pointCost_pos hγ hcard

end MetricPositivity

section InnerProductPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fundamental inner-product identity for three vectors:
`‖u - v‖² + ‖v - w‖² + ‖w - u‖² + ‖u + v + w‖² = 3 (‖u‖² + ‖v‖² + ‖w‖²)`. -/
theorem sum_norm_sub_sq_add_norm_sum_sq (u v w : E) :
    ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 + ‖w - u‖ ^ 2 + ‖u + v + w‖ ^ 2 =
      3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h2 : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v w + ‖w‖ ^ 2 := norm_sub_sq_real v w
  have h3 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w u + ‖u‖ ^ 2 := norm_sub_sq_real w u
  have h4 : ‖u + v + w‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 + 2 * inner ℝ u v + 2 * inner ℝ u w + 2 * inner ℝ v w := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  have hsym : inner ℝ w u = inner ℝ u w := real_inner_comm u w
  linarith

/-- Sum of pairwise distances of three points in a closed ball of radius `r` is at most `3√3 r`. -/
theorem sum_dist_triple_le_of_closedBall {p a b c : E} {r : ℝ} (hr : 0 ≤ r)
    (ha : dist p a ≤ r) (hb : dist p b ≤ r) (hc : dist p c ≤ r) :
    dist a b + dist b c + dist c a ≤ 3 * Real.sqrt 3 * r := by
  set u := a - p
  set v := b - p
  set w := c - p
  have hu : ‖u‖ ≤ r := by simpa [u, dist_eq_norm, norm_sub_rev] using ha
  have hv : ‖v‖ ≤ r := by simpa [v, dist_eq_norm, norm_sub_rev] using hb
  have hw : ‖w‖ ≤ r := by simpa [w, dist_eq_norm, norm_sub_rev] using hc
  have hsq : ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 + ‖w - u‖ ^ 2 ≤ 9 * r ^ 2 := by
    have hid := sum_norm_sub_sq_add_norm_sum_sq u v w
    have hsum_nn : 0 ≤ ‖u + v + w‖ ^ 2 := sq_nonneg _
    have hu2 : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg v]
    have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
    linarith
  have hcs : (‖u - v‖ + ‖v - w‖ + ‖w - u‖) ^ 2 ≤
      3 * (‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 + ‖w - u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖), sq_nonneg (‖v - w‖ - ‖w - u‖),
      sq_nonneg (‖w - u‖ - ‖u - v‖)]
  have h3sq : (3 * Real.sqrt 3 * r) ^ 2 = 27 * r ^ 2 := by
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (3 * Real.sqrt 3 * r) ^ 2 = 9 * (Real.sqrt 3) ^ 2 * r ^ 2 := by ring
      _ = 9 * 3 * r ^ 2 := by rw [hs3]
      _ = 27 * r ^ 2 := by ring
  have hsq_bound : (‖u - v‖ + ‖v - w‖ + ‖w - u‖) ^ 2 ≤ (3 * Real.sqrt 3 * r) ^ 2 := by
    linarith
  have hle : ‖u - v‖ + ‖v - w‖ + ‖w - u‖ ≤ 3 * Real.sqrt 3 * r := by
    have hnn : 0 ≤ 3 * Real.sqrt 3 * r := by positivity
    nlinarith
  have hab : dist a b = ‖u - v‖ := by simp [u, v, dist_eq_norm]
  have hbc : dist b c = ‖v - w‖ := by simp [v, w, dist_eq_norm]
  have hca : dist c a = ‖w - u‖ := by simp [w, u, dist_eq_norm]
  linarith

/-- Any three distinct points in a closed ball of radius `r` have `2`-dispersion cost at most
`2√3 r`. -/
theorem dispersionCost_two_triple_le_of_closedBall [DecidableEq E] {p a b c : E} {r : ℝ}
    (hr : 0 ≤ r) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : dist p a ≤ r) (hb : dist p b ≤ r) (hc : dist p c ≤ r) :
    dispersionCost 2 ({a, b, c} : Finset E) ≤ 2 * Real.sqrt 3 * r := by
  have hperim := sum_dist_triple_le_of_closedBall hr ha hb hc
  have h1 : dispersionCost 2 ({a, b, c} : Finset E) ≤ dist a b + dist a c := by
    rw [dispersionCost_two_triple hab hac hbc]; exact min_le_left _ _
  have h2 : dispersionCost 2 ({a, b, c} : Finset E) ≤ dist b a + dist b c := by
    rw [dispersionCost_two_triple hab hac hbc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : dispersionCost 2 ({a, b, c} : Finset E) ≤ dist c a + dist c b := by
    rw [dispersionCost_two_triple hab hac hbc]
    exact (min_le_right _ _).trans (min_le_right _ _)
  rw [dist_comm b a] at h2
  rw [dist_comm a c] at h1
  rw [dist_comm c b] at h3
  linarith

/-- Any three distinct points in an open ball of radius `r` have `2`-dispersion cost strictly less
than `2√3 r`. -/
theorem dispersionCost_two_triple_lt_of_ball [DecidableEq E] {p a b c : E} {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : dist p a < r) (hb : dist p b < r) (hc : dist p c < r) :
    dispersionCost 2 ({a, b, c} : Finset E) < 2 * Real.sqrt 3 * r := by
  set r' := max (dist p a) (max (dist p b) (dist p c))
  have hr'_nn : 0 ≤ r' := le_trans dist_nonneg (le_max_left _ _)
  have hr'_lt : r' < r := max_lt ha (max_lt hb hc)
  have hle := dispersionCost_two_triple_le_of_closedBall hr'_nn hab hac hbc
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsqrt : 0 < 2 * Real.sqrt 3 := by positivity
  linarith [mul_lt_mul_of_pos_left hr'_lt hsqrt]

/-- Equality characterization: if three distinct points `a, b, c` in `closedBall p r` achieve
`2√3 r ≤ dispersionCost 2 {a, b, c}`, then all three lie on the boundary sphere `dist p · = r` and
their centroid is `p` (`(a - p) + (b - p) + (c - p) = 0`). -/
theorem sphere_and_centroid_of_dispersionCost_two_triple_ge [DecidableEq E] {p a b c : E} {r : ℝ}
    (hr : 0 ≤ r) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : dist p a ≤ r) (hb : dist p b ≤ r) (hc : dist p c ≤ r)
    (hge : 2 * Real.sqrt 3 * r ≤ dispersionCost 2 ({a, b, c} : Finset E)) :
    dist p a = r ∧ dist p b = r ∧ dist p c = r ∧ (a - p) + (b - p) + (c - p) = 0 := by
  set u := a - p
  set v := b - p
  set w := c - p
  have hu : ‖u‖ ≤ r := by simpa [u, dist_eq_norm, norm_sub_rev] using ha
  have hv : ‖v‖ ≤ r := by simpa [v, dist_eq_norm, norm_sub_rev] using hb
  have hw : ‖w‖ ≤ r := by simpa [w, dist_eq_norm, norm_sub_rev] using hc
  have h1 : 2 * Real.sqrt 3 * r ≤ dist a b + dist a c :=
    hge.trans (by rw [dispersionCost_two_triple hab hac hbc]; exact min_le_left _ _)
  have h2 : 2 * Real.sqrt 3 * r ≤ dist b a + dist b c :=
    hge.trans (by rw [dispersionCost_two_triple hab hac hbc]
                  exact (min_le_right _ _).trans (min_le_left _ _))
  have h3 : 2 * Real.sqrt 3 * r ≤ dist c a + dist c b :=
    hge.trans (by rw [dispersionCost_two_triple hab hac hbc]
                  exact (min_le_right _ _).trans (min_le_right _ _))
  rw [dist_comm b a] at h2
  rw [dist_comm a c] at h1
  rw [dist_comm c b] at h3
  have hperim_ge : 3 * Real.sqrt 3 * r ≤ ‖u - v‖ + ‖v - w‖ + ‖w - u‖ := by
    have hab' : dist a b = ‖u - v‖ := by simp [u, v, dist_eq_norm]
    have hbc' : dist b c = ‖v - w‖ := by simp [v, w, dist_eq_norm]
    have hca' : dist c a = ‖w - u‖ := by simp [w, u, dist_eq_norm]
    linarith
  have h3sq : (3 * Real.sqrt 3 * r) ^ 2 = 27 * r ^ 2 := by
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (3 * Real.sqrt 3 * r) ^ 2 = 9 * (Real.sqrt 3) ^ 2 * r ^ 2 := by ring
      _ = 9 * 3 * r ^ 2 := by rw [hs3]
      _ = 27 * r ^ 2 := by ring
  have hperim_sq : 27 * r ^ 2 ≤ (‖u - v‖ + ‖v - w‖ + ‖w - u‖) ^ 2 := by
    have hnn : 0 ≤ 3 * Real.sqrt 3 * r := by positivity
    nlinarith
  have hcs : (‖u - v‖ + ‖v - w‖ + ‖w - u‖) ^ 2 ≤
      3 * (‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 + ‖w - u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖), sq_nonneg (‖v - w‖ - ‖w - u‖),
      sq_nonneg (‖w - u‖ - ‖u - v‖)]
  have hid := sum_norm_sub_sq_add_norm_sum_sq u v w
  have hu2 : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg v]
  have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
  have hsum_nn : 0 ≤ ‖u + v + w‖ ^ 2 := sq_nonneg _
  have hsum0 : ‖u + v + w‖ ^ 2 = 0 := by linarith
  have hu2_eq : ‖u‖ ^ 2 = r ^ 2 := by linarith
  have hv2_eq : ‖v‖ ^ 2 = r ^ 2 := by linarith
  have hw2_eq : ‖w‖ ^ 2 = r ^ 2 := by linarith
  have hu_eq : ‖u‖ = r := (sq_eq_sq₀ (norm_nonneg u) hr).mp hu2_eq
  have hv_eq : ‖v‖ = r := (sq_eq_sq₀ (norm_nonneg v) hr).mp hv2_eq
  have hw_eq : ‖w‖ = r := (sq_eq_sq₀ (norm_nonneg w) hr).mp hw2_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [u, dist_eq_norm, norm_sub_rev] using hu_eq
  · simpa [v, dist_eq_norm, norm_sub_rev] using hv_eq
  · simpa [w, dist_eq_norm, norm_sub_rev] using hw_eq
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)

private lemma dispersionCost_two_le_triple {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {S : Finset X} {a b c : X}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dispersionCost 2 S ≤ dispersionCost 2 ({a, b, c} : Finset X) := by
  have hsub : ({a, b, c} : Finset X) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : 3 ≤ ({a, b, c} : Finset X).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact dispersionCost_anti (γ := 2) hsub hcard3

/-- If `2√3 r < dispersionCost 2 S`, then every closed disk of radius `r` contains at most `2`
points of `S`. -/
theorem closedDiskPoints_card_le_two_of_twoDisp_lt {S : Finset E} {p : E} {r : ℝ}
    (hr : 0 ≤ r) (hlt : 2 * Real.sqrt 3 * r < dispersionCost 2 S) :
    (closedDiskPoints p r S).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt
  have ha' := mem_closedDiskPoints.mp ha
  have hb' := mem_closedDiskPoints.mp hb
  have hc' := mem_closedDiskPoints.mp hc
  have hanti := dispersionCost_two_le_triple ha'.1 hb'.1 hc'.1 hab hac hbc
  have hpack := dispersionCost_two_triple_le_of_closedBall hr hab hac hbc ha'.2 hb'.2 hc'.2
  linarith

/-- If `2√3 r ≤ dispersionCost 2 S`, then every open disk of radius `r` contains at most `2`
points of `S`. -/
theorem openDiskPoints_card_le_two_of_twoDisp {S : Finset E} {p : E} {r : ℝ}
    (hle : 2 * Real.sqrt 3 * r ≤ dispersionCost 2 S) :
    (openDiskPoints p r S).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt
  have ha' := mem_openDiskPoints.mp ha
  have hb' := mem_openDiskPoints.mp hb
  have hc' := mem_openDiskPoints.mp hc
  have hanti := dispersionCost_two_le_triple ha'.1 hb'.1 hc'.1 hab hac hbc
  have hpack := dispersionCost_two_triple_lt_of_ball hab hac hbc ha'.2 hb'.2 hc'.2
  linarith

/-- If `2√3 r ≤ dispersionCost 2 S` (`0 ≤ r`), then every closed disk of radius `r` contains at
most `3` points of `S`, and if it contains `3` points then all `3` lie on the boundary sphere
`dist p q = r`. -/
theorem closedDiskPoints_card_le_three_and_boundary {S : Finset E} {p : E} {r : ℝ}
    (hr : 0 ≤ r) (hle : 2 * Real.sqrt 3 * r ≤ dispersionCost 2 S) :
    (closedDiskPoints p r S).card ≤ 3 ∧
      ((closedDiskPoints p r S).card = 3 → ∀ q ∈ closedDiskPoints p r S, dist p q = r) := by
  classical
  have htriple : ∀ a ∈ closedDiskPoints p r S, ∀ b ∈ closedDiskPoints p r S,
      ∀ c ∈ closedDiskPoints p r S, a ≠ b → a ≠ c → b ≠ c →
        dist p a = r ∧ dist p b = r ∧ dist p c = r ∧ (a - p) + (b - p) + (c - p) = 0 := by
    intro a ha b hb c hc hab hac hbc
    have ha' := mem_closedDiskPoints.mp ha
    have hb' := mem_closedDiskPoints.mp hb
    have hc' := mem_closedDiskPoints.mp hc
    have hge : 2 * Real.sqrt 3 * r ≤ dispersionCost 2 ({a, b, c} : Finset E) :=
      hle.trans (dispersionCost_two_le_triple ha'.1 hb'.1 hc'.1 hab hac hbc)
    exact sphere_and_centroid_of_dispersionCost_two_triple_ge hr hab hac hbc ha'.2 hb'.2 hc'.2 hge
  constructor
  · by_contra hgt
    push Not at hgt
    have hgt2 : 2 < (closedDiskPoints p r S).card := by omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt2
    have hcard3 : ({a, b, c} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hne : (closedDiskPoints p r S \ {a, b, c}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      intro hrev
      have := Finset.card_le_card hrev
      omega
    obtain ⟨d, hd⟩ := hne
    rw [Finset.mem_sdiff] at hd
    have hda : a ≠ d := fun h ↦ hd.2 (by simp [h])
    have hdb : b ≠ d := fun h ↦ hd.2 (by simp [h])
    have hdc : c ≠ d := fun h ↦ hd.2 (by simp [h])
    have h1 := (htriple a ha b hb c hc hab hac hbc).2.2.2
    have h2 := (htriple a ha b hb d hd.1 hab hda hdb).2.2.2
    have hcd : c - p = d - p := by
      have hsubeq : ((a - p) + (b - p) + (c - p)) - ((a - p) + (b - p)) =
          ((a - p) + (b - p) + (d - p)) - ((a - p) + (b - p)) := by
        rw [h1, h2]
      simpa [add_sub_cancel_left] using hsubeq
    exact hdc (sub_left_inj.mp hcd)
  · intro hcard3 q hq
    have hgt2 : 2 < (closedDiskPoints p r S).card := by omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt2
    have heq : closedDiskPoints p r S = {a, b, c} := by
      have hsub3 : ({a, b, c} : Finset E) ⊆ closedDiskPoints p r S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : ({a, b, c} : Finset E).card = (closedDiskPoints p r S).card := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hcard3]
      exact (Finset.eq_of_subset_of_card_le hsub3 hc3.ge).symm
    have hbd := htriple a ha b hb c hc hab hac hbc
    rw [heq] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hbd.1
    · exact hbd.2.1
    · exact hbd.2.2.1

/-- Equality characterization for two points in a closed ball of radius `r` at distance at least
`2 r`: both lie on the boundary sphere and are antipodal about the center. -/
theorem sphere_and_midpoint_of_dist_ge {p a b : E} {r : ℝ} (hr : 0 ≤ r)
    (ha : dist p a ≤ r) (hb : dist p b ≤ r) (hge : 2 * r ≤ dist a b) :
    dist p a = r ∧ dist p b = r ∧ (a - p) + (b - p) = 0 := by
  set u := a - p
  set v := b - p
  have hu : ‖u‖ ≤ r := by simpa [u, dist_eq_norm, norm_sub_rev] using ha
  have hv : ‖v‖ ≤ r := by simpa [v, dist_eq_norm, norm_sub_rev] using hb
  have hab : 2 * r ≤ ‖u - v‖ := by simpa [u, v, dist_eq_norm] using hge
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    linarith
  have hu2 : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg v]
  have hdiff2 : 4 * r ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith [norm_nonneg (u - v)]
  have hsum_nn : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  have hsum0 : ‖u + v‖ ^ 2 = 0 := by linarith
  have hu2_eq : ‖u‖ ^ 2 = r ^ 2 := by linarith
  have hv2_eq : ‖v‖ ^ 2 = r ^ 2 := by linarith
  have hu_eq : ‖u‖ = r := (sq_eq_sq₀ (norm_nonneg u) hr).mp hu2_eq
  have hv_eq : ‖v‖ = r := (sq_eq_sq₀ (norm_nonneg v) hr).mp hv2_eq
  refine ⟨?_, ?_, ?_⟩
  · simpa [u, dist_eq_norm, norm_sub_rev] using hu_eq
  · simpa [v, dist_eq_norm, norm_sub_rev] using hv_eq
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)

/-- If `2 * r ≤ dispersionCost 1 S` (`0 ≤ r`, `2 ≤ |S|`), then every closed disk of radius `r`
contains at most `2` points of `S`, and if it contains `2` points then both lie on its boundary
sphere `dist p q = r`. -/
theorem closedDiskPoints_card_le_two_and_boundary_oneDisp {S : Finset E} {p : E} {r : ℝ}
    (hr : 0 ≤ r) (hcard : 2 ≤ S.card) (hle : 2 * r ≤ dispersionCost 1 S) :
    (closedDiskPoints p r S).card ≤ 2 ∧
      ((closedDiskPoints p r S).card = 2 → ∀ q ∈ closedDiskPoints p r S, dist p q = r) := by
  classical
  have hpair : ∀ a ∈ closedDiskPoints p r S, ∀ b ∈ closedDiskPoints p r S, a ≠ b →
      dist p a = r ∧ dist p b = r ∧ (a - p) + (b - p) = 0 := by
    intro a ha b hb hab
    have ha' := mem_closedDiskPoints.mp ha
    have hb' := mem_closedDiskPoints.mp hb
    have hdist : 2 * r ≤ dist a b :=
      (le_dispersionCost_one_iff hcard).mp hle a ha'.1 b hb'.1 hab
    exact sphere_and_midpoint_of_dist_ge hr ha'.2 hb'.2 hdist
  constructor
  · by_contra hgt
    push Not at hgt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt
    have h1 := (hpair a ha b hb hab).2.2
    have h2 := (hpair a ha c hc hac).2.2
    have hbc_eq : b - p = c - p := by
      have hsubeq : ((a - p) + (b - p)) - (a - p) = ((a - p) + (c - p)) - (a - p) := by
        rw [h1, h2]
      simpa [add_sub_cancel_left] using hsubeq
    exact hbc (sub_left_inj.mp hbc_eq)
  · intro hcard2 q hq
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard2
    have ha : a ∈ closedDiskPoints p r S := by rw [heq]; simp
    have hb : b ∈ closedDiskPoints p r S := by rw [heq]; simp
    have hbd := hpair a ha b hb hab
    rw [heq] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hbd.1
    · exact hbd.2.1

end InnerProductPacking

section BipartiteDoubleCounting

variable {X : Type*}

/-- Bipartite double-counting for a symmetric relation `R` with right-degree at most `d`: if
`|S| < |S*|`, then some `q ∈ S*` has fewer than `d` neighbors in `S`. -/
theorem exists_mem_card_filter_lt_of_bipartite {S Sstar : Finset X} {R : X → X → Prop}
    [DecidableRel R] {d : ℕ} (hd : 0 < d) (hcard : S.card < Sstar.card)
    (hsym : ∀ u v, R u v ↔ R v u)
    (hdeg : ∀ u ∈ S, (Sstar.filter (fun v ↦ R u v)).card ≤ d) :
    ∃ q ∈ Sstar, (S.filter (fun u ↦ R q u)).card < d := by
  by_contra hall
  push Not at hall
  have hlow : d * Sstar.card ≤ ∑ q ∈ Sstar, (S.filter (fun u ↦ R q u)).card := by
    calc
      d * Sstar.card = ∑ _q ∈ Sstar, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Sstar, (S.filter (fun u ↦ R q u)).card := Finset.sum_le_sum hall
  have hswap : ∑ q ∈ Sstar, (S.filter (fun u ↦ R q u)).card =
      ∑ u ∈ S, (Sstar.filter (fun q ↦ R u q)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [hsym q u]
  have hhigh : ∑ u ∈ S, (Sstar.filter (fun q ↦ R u q)).card ≤ d * S.card := by
    calc
      ∑ u ∈ S, (Sstar.filter (fun q ↦ R u q)).card ≤ ∑ _u ∈ S, d := Finset.sum_le_sum hdeg
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : d * S.card < d * Sstar.card := Nat.mul_lt_mul_of_pos_left hcard hd
  omega

/-- Strengthened bipartite double-counting for `2`-dispersion: under a reflexive symmetric disk
relation `R` whose neighborhoods contain at most `2` points of `S*` and forbid length-3 paths
`a - v - x - v'` among distinct `a, v, v' ∈ S*`, whenever `|S| < |S*|`, there exists an optimal
point `q ∈ S* \ S` with fewer than `2` neighbors in `S`. -/
theorem exists_mem_sdiff_card_filter_lt_two {S Sstar : Finset X} {R : X → X → Prop}
    [DecidableRel R] (hcard : S.card < Sstar.card)
    (hrefl : ∀ u, R u u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (hdeg : ∀ u, (Sstar.filter (fun v ↦ R u v)).card ≤ 2)
    (hno3 : ∀ v ∈ Sstar, ∀ a ∈ Sstar, ∀ v' ∈ Sstar,
      v ≠ a → v ≠ v' → a ≠ v' → R v a → ∀ x, R v x → R x v' → False) :
    ∃ q ∈ Sstar, q ∉ S ∧ (S.filter (fun u ↦ R q u)).card < 2 := by
  classical
  by_contra hall
  push Not at hall
  set A := S ∩ Sstar with hA_def
  set B := Sstar \ S with hB_def
  set Y := S \ Sstar with hY_def
  have hSY : A.card + Y.card = S.card := by
    rw [hA_def, hY_def]
    exact Finset.card_inter_add_card_sdiff S Sstar
  have hSB : A.card + B.card = Sstar.card := by
    rw [hA_def, Finset.inter_comm, hB_def]
    exact Finset.card_inter_add_card_sdiff Sstar S
  have hYB : Y.card < B.card := by omega
  set B₁ := B.filter (fun v ↦ ∃ a ∈ A, R v a)
  set B₀ := B.filter (fun v ↦ ¬ ∃ a ∈ A, R v a)
  have hBsplit : B₁.card + B₀.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (p := fun v ↦ ∃ a ∈ A, R v a)
  set Y₁ := Y.filter (fun x ↦ ∃ v ∈ B₁, R x v)
  set Y₀ := Y.filter (fun x ↦ ¬ ∃ v ∈ B₁, R x v)
  have hYsplit : Y₁.card + Y₀.card = Y.card :=
    Finset.card_filter_add_card_filter_not (s := Y) (p := fun x ↦ ∃ v ∈ B₁, R x v)
  -- Step 1: every `v ∈ B₁` has at least one neighbor in `Y₁`, and every `x ∈ Y₁` has at most one
  -- neighbor in `B₁`.
  have hB₁_le_Y₁ : B₁.card ≤ Y₁.card := by
    have hlow : B₁.card ≤ ∑ v ∈ B₁, (Y₁.filter (fun x ↦ R v x)).card := by
      calc
        B₁.card = ∑ _v ∈ B₁, 1 := by simp
        _ ≤ ∑ v ∈ B₁, (Y₁.filter (fun x ↦ R v x)).card := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvB : v ∈ B := (Finset.mem_filter.mp hv).1
          have hvSstar : v ∈ Sstar := (Finset.mem_sdiff.mp hvB).1
          have hvnotS : v ∉ S := (Finset.mem_sdiff.mp hvB).2
          have hge2 : 2 ≤ (S.filter (fun u ↦ R v u)).card := hall v hvSstar hvnotS
          have hA_le1 : (A.filter (fun u ↦ R v u)).card ≤ 1 := by
            have hsub : insert v (A.filter (fun u ↦ R v u)) ⊆ Sstar.filter (fun u ↦ R v u) := by
              intro u hu
              rw [Finset.mem_insert] at hu
              rcases hu with rfl | hu
              · exact Finset.mem_filter.mpr ⟨hvSstar, hrefl u⟩
              · rw [Finset.mem_filter] at hu ⊢
                exact ⟨(Finset.mem_inter.mp hu.1).2, hu.2⟩
            have hvnotA : v ∉ A.filter (fun u ↦ R v u) := fun hmem ↦
              hvnotS (Finset.mem_inter.mp (Finset.mem_filter.mp hmem).1).1
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hvnotA] at hc
            have hd := hdeg v
            omega
          have hSsplit : (S.filter (fun u ↦ R v u)).card =
              (A.filter (fun u ↦ R v u)).card + (Y.filter (fun u ↦ R v u)).card := by
            have hdisj : Disjoint (A.filter (fun u ↦ R v u)) (Y.filter (fun u ↦ R v u)) := by
              rw [Finset.disjoint_left]
              intro u huA huY
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp huY).1).2
                (Finset.mem_inter.mp (Finset.mem_filter.mp huA).1).2
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1
            ext u
            simp only [Finset.mem_union, Finset.mem_filter, A, Y, Finset.mem_inter,
              Finset.mem_sdiff]
            tauto
          have hYpos : 0 < (Y.filter (fun u ↦ R v u)).card := by omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hYpos
          have hxY : x ∈ Y := (Finset.mem_filter.mp hx).1
          have hRvx : R v x := (Finset.mem_filter.mp hx).2
          have hxY₁ : x ∈ Y₁ := Finset.mem_filter.mpr ⟨hxY, ⟨v, hv, (hsym v x).mp hRvx⟩⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxY₁, hRvx⟩⟩
    have hswap : ∑ v ∈ B₁, (Y₁.filter (fun x ↦ R v x)).card =
        ∑ x ∈ Y₁, (B₁.filter (fun v ↦ R x v)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [hsym v x]
    have hhigh : ∑ x ∈ Y₁, (B₁.filter (fun v ↦ R x v)).card ≤ Y₁.card := by
      calc
        ∑ x ∈ Y₁, (B₁.filter (fun v ↦ R x v)).card ≤ ∑ _x ∈ Y₁, 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_contra hgt1
          push Not at hgt1
          obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp hgt1
          have hv₁B₁ := (Finset.mem_filter.mp hv₁).1
          have hRxv₁ := (Finset.mem_filter.mp hv₁).2
          have hv₂B₁ := (Finset.mem_filter.mp hv₂).1
          have hRxv₂ := (Finset.mem_filter.mp hv₂).2
          obtain ⟨a, haA, hRv₁a⟩ := (Finset.mem_filter.mp hv₁B₁).2
          have hv₁B := (Finset.mem_filter.mp hv₁B₁).1
          have hv₂B := (Finset.mem_filter.mp hv₂B₁).1
          have hv₁Sstar := (Finset.mem_sdiff.mp hv₁B).1
          have hv₁notS := (Finset.mem_sdiff.mp hv₁B).2
          have hv₂Sstar := (Finset.mem_sdiff.mp hv₂B).1
          have hv₂notS := (Finset.mem_sdiff.mp hv₂B).2
          have haS := (Finset.mem_inter.mp haA).1
          have haSstar := (Finset.mem_inter.mp haA).2
          exact hno3 v₁ hv₁Sstar a haSstar v₂ hv₂Sstar
            (fun h ↦ hv₁notS (h ▸ haS)) h12 (fun h ↦ hv₂notS (h ▸ haS))
            hRv₁a x ((hsym x v₁).mp hRxv₁) hRxv₂
        _ = Y₁.card := by simp
    omega
  -- Step 2: every `v ∈ B₀` has all its `≥ 2` neighbors of `S` inside `Y₀`, while every `x ∈ Y₀`
  -- has at most `2` neighbors in `B₀`.
  have hB₀_le_Y₀ : B₀.card ≤ Y₀.card := by
    have hlow : 2 * B₀.card ≤ ∑ v ∈ B₀, (Y₀.filter (fun x ↦ R v x)).card := by
      calc
        2 * B₀.card = ∑ _v ∈ B₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B₀, (Y₀.filter (fun x ↦ R v x)).card := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvB := (Finset.mem_filter.mp hv).1
          have hvnoA := (Finset.mem_filter.mp hv).2
          have hvSstar := (Finset.mem_sdiff.mp hvB).1
          have hvnotS := (Finset.mem_sdiff.mp hvB).2
          have hge2 : 2 ≤ (S.filter (fun u ↦ R v u)).card := hall v hvSstar hvnotS
          have hsub : S.filter (fun u ↦ R v u) ⊆ Y₀.filter (fun x ↦ R v x) := by
            intro x hx
            have hxS := (Finset.mem_filter.mp hx).1
            have hRvx := (Finset.mem_filter.mp hx).2
            have hxnotSstar : x ∉ Sstar := fun hxSstar ↦
              hvnoA ⟨x, Finset.mem_inter.mpr ⟨hxS, hxSstar⟩, hRvx⟩
            have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hxS, hxnotSstar⟩
            have hxnotY₁ : ¬ ∃ v₁ ∈ B₁, R x v₁ := by
              rintro ⟨v₁, hv₁B₁, hRxv₁⟩
              obtain ⟨a, haA, hRv₁a⟩ := (Finset.mem_filter.mp hv₁B₁).2
              have hv₁B := (Finset.mem_filter.mp hv₁B₁).1
              have hv₁Sstar := (Finset.mem_sdiff.mp hv₁B).1
              have hv₁notS := (Finset.mem_sdiff.mp hv₁B).2
              have haS := (Finset.mem_inter.mp haA).1
              have haSstar := (Finset.mem_inter.mp haA).2
              have hv₁ne : v₁ ≠ v := fun h ↦ hvnoA ⟨a, haA, h ▸ hRv₁a⟩
              exact hno3 v₁ hv₁Sstar a haSstar v hvSstar
                (fun h ↦ hv₁notS (h ▸ haS)) hv₁ne (fun h ↦ hvnotS (h ▸ haS))
                hRv₁a x ((hsym x v₁).mp hRxv₁) ((hsym v x).mp hRvx)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxY, hxnotY₁⟩, hRvx⟩
          exact hge2.trans (Finset.card_le_card hsub)
    have hswap : ∑ v ∈ B₀, (Y₀.filter (fun x ↦ R v x)).card =
        ∑ x ∈ Y₀, (B₀.filter (fun v ↦ R x v)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [hsym v x]
    have hhigh : ∑ x ∈ Y₀, (B₀.filter (fun v ↦ R x v)).card ≤ 2 * Y₀.card := by
      calc
        ∑ x ∈ Y₀, (B₀.filter (fun v ↦ R x v)).card ≤ ∑ _x ∈ Y₀, 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hsub : B₀.filter (fun v ↦ R x v) ⊆ Sstar.filter (fun v ↦ R x v) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hv.1).1).1, hv.2⟩
          exact (Finset.card_le_card hsub).trans (hdeg x)
        _ = 2 * Y₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  omega

end BipartiteDoubleCounting

section BipartiteAndInsertion

variable {X : Type*} [PseudoMetricSpace X]

/-- If `2 * r ≤ dispersionCost 1 S` (`2 ≤ |S|`), then every open disk of radius `r` contains at
most `1` point of `S`. -/
theorem openDiskPoints_card_le_one_of_oneDisp {S : Finset X} {p : X} {r : ℝ}
    (hcard : 2 ≤ S.card) (hle : 2 * r ≤ dispersionCost 1 S) :
    (openDiskPoints p r S).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  have ha' := mem_openDiskPoints.mp ha
  have hb' := mem_openDiskPoints.mp hb
  have hdist : 2 * r ≤ dist a b :=
    (le_dispersionCost_one_iff hcard).mp hle a ha'.1 b hb'.1 hab
  have htri : dist a b ≤ dist a p + dist p b := dist_triangle a p b
  rw [dist_comm a p] at htri
  linarith [ha'.2, hb'.2]

/-- Closed-disk specialization of `exists_mem_sdiff_card_filter_lt_two`. -/
theorem exists_mem_sdiff_card_closedDiskPoints_lt_two {S Sstar : Finset X} {r : ℝ}
    (hr : 0 ≤ r) (hcard : S.card < Sstar.card)
    (h3r : 3 * r < dispersionCost 2 Sstar)
    (hdeg : ∀ u, (closedDiskPoints u r Sstar).card ≤ 2) :
    ∃ q ∈ Sstar, q ∉ S ∧ (closedDiskPoints q r S).card < 2 := by
  classical
  have h3Sstar : 3 ≤ Sstar.card := by
    by_contra hlt
    push Not at hlt
    by_cases hne : Sstar.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hcost0 : pointCost 2 p Sstar = 0 := by
        unfold pointCost
        have hempty : ¬ ((Sstar.erase p).powersetCard 2).Nonempty := by
          rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hp]
          omega
        simp only [hempty, ↓reduceDIte]
      have hle := dispersionCost_le_pointCost (γ := 2) hp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : dispersionCost 2 Sstar = 0 := by
        unfold dispersionCost
        simp [hne]
      linarith
  have hres := exists_mem_sdiff_card_filter_lt_two (S := S) (Sstar := Sstar)
    (R := fun u v ↦ dist u v ≤ r) hcard
    (fun u ↦ by simpa using hr)
    (fun u v ↦ by rw [dist_comm])
    (fun u ↦ by
      have heq : Sstar.filter (fun v ↦ dist u v ≤ r) = closedDiskPoints u r Sstar := by
        ext v; simp [mem_closedDiskPoints]
      rw [heq]; exact hdeg u)
    (fun v hv a ha v' hv' hva hvv' hav' hRva x hRvx hRxv' ↦ by
      have hbound := (le_dispersionCost_two_iff h3Sstar).mp le_rfl v hv a ha v' hv'
        hva.symm hvv'.symm hav'
      have htri : dist v v' ≤ dist v x + dist x v' := dist_triangle v x v'
      linarith)
  rcases hres with ⟨q, hqSstar, hqnotS, hlt⟩
  refine ⟨q, hqSstar, hqnotS, ?_⟩
  have heq : closedDiskPoints q r S = S.filter (fun u ↦ dist q u ≤ r) := by
    ext u; simp [mem_closedDiskPoints]
  rw [heq]; exact hlt

/-- Open-disk specialization of `exists_mem_sdiff_card_filter_lt_two`. -/
theorem exists_mem_sdiff_card_openDiskPoints_lt_two {S Sstar : Finset X} {ρ : ℝ}
    (hρ : 0 < ρ) (hcard : S.card < Sstar.card)
    (h3ρ : 3 * ρ < dispersionCost 2 Sstar)
    (hdeg : ∀ u, (openDiskPoints u ρ Sstar).card ≤ 2) :
    ∃ q ∈ Sstar, q ∉ S ∧ (openDiskPoints q ρ S).card < 2 := by
  classical
  have h3Sstar : 3 ≤ Sstar.card := by
    by_contra hlt
    push Not at hlt
    by_cases hne : Sstar.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hcost0 : pointCost 2 p Sstar = 0 := by
        unfold pointCost
        have hempty : ¬ ((Sstar.erase p).powersetCard 2).Nonempty := by
          rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hp]
          omega
        simp only [hempty, ↓reduceDIte]
      have hle := dispersionCost_le_pointCost (γ := 2) hp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : dispersionCost 2 Sstar = 0 := by
        unfold dispersionCost
        simp [hne]
      linarith
  have hres := exists_mem_sdiff_card_filter_lt_two (S := S) (Sstar := Sstar)
    (R := fun u v ↦ dist u v < ρ) hcard
    (fun u ↦ by simpa using hρ)
    (fun u v ↦ by rw [dist_comm])
    (fun u ↦ by
      have heq : Sstar.filter (fun v ↦ dist u v < ρ) = openDiskPoints u ρ Sstar := by
        ext v; simp [mem_openDiskPoints]
      rw [heq]; exact hdeg u)
    (fun v hv a ha v' hv' hva hvv' hav' hRva x hRvx hRxv' ↦ by
      have hbound := (le_dispersionCost_two_iff h3Sstar).mp le_rfl v hv a ha v' hv'
        hva.symm hvv'.symm hav'
      have htri : dist v v' ≤ dist v x + dist x v' := dist_triangle v x v'
      linarith)
  rcases hres with ⟨q, hqSstar, hqnotS, hlt⟩
  refine ⟨q, hqSstar, hqnotS, ?_⟩
  have heq : openDiskPoints q ρ S = S.filter (fun u ↦ dist q u < ρ) := by
    ext u; simp [mem_openDiskPoints]
  rw [heq]; exact hlt

/-- Insertion preservation for `2`-dispersion (open-disk version): if `|S| ≥ 3`,
`dispersionCost 2 S ≥ ρ`, `p ∉ S`, and at most one point of `S` lies strictly within distance `ρ`
of `p`, then `dispersionCost 2 (insert p S) ≥ ρ`. -/
theorem dispersionCost_two_insert_ge_of_openDiskPoints_le_one [DecidableEq X]
    {S : Finset X} {p : X} {ρ : ℝ}
    (hcard : 3 ≤ S.card) (hcost : ρ ≤ dispersionCost 2 S) (hpS : p ∉ S)
    (hdisk : (openDiskPoints p ρ S).card ≤ 1) :
    ρ ≤ dispersionCost 2 (insert p S) := by
  have hcard' : 3 ≤ (insert p S).card := by
    rw [Finset.card_insert_of_notMem hpS]; omega
  rw [le_dispersionCost_two_iff hcard']
  intro x hx q₁ hq₁ q₂ hq₂ hq₁x hq₂x h12
  rw [Finset.mem_insert] at hx hq₁ hq₂
  rcases hx with hxp | hxS
  · -- Case 1: `x = p`, so `q₁, q₂ ∈ S` are distinct; at least one has `ρ ≤ dist p ·`.
    subst hxp
    have hq₁S : q₁ ∈ S := hq₁.resolve_left hq₁x
    have hq₂S : q₂ ∈ S := hq₂.resolve_left hq₂x
    by_cases h1 : ρ ≤ dist x q₁
    · linarith [dist_nonneg (x := x) (y := q₂)]
    · push Not at h1
      have h2 : ρ ≤ dist x q₂ := by
        by_contra hlt2
        push Not at hlt2
        have hmem1 : q₁ ∈ openDiskPoints x ρ S := mem_openDiskPoints.mpr ⟨hq₁S, h1⟩
        have hmem2 : q₂ ∈ openDiskPoints x ρ S := mem_openDiskPoints.mpr ⟨hq₂S, hlt2⟩
        have hgt1 : 1 < (openDiskPoints x ρ S).card :=
          Finset.one_lt_card.mpr ⟨q₁, hmem1, q₂, hmem2, h12⟩
        omega
      linarith [dist_nonneg (x := x) (y := q₁)]
  · -- Case 2: `x ∈ S`.
    rcases hq₁ with hq₁p | hq₁S
    · subst hq₁p
      have hq₂S : q₂ ∈ S := hq₂.resolve_left h12.symm
      by_cases hxp : ρ ≤ dist q₁ x
      · rw [dist_comm x q₁]; linarith [dist_nonneg (x := x) (y := q₂)]
      · push Not at hxp
        have hq₂ge : ρ ≤ dist q₁ q₂ := by
          by_contra hlt
          push Not at hlt
          have hgt1 : 1 < (openDiskPoints q₁ ρ S).card :=
            Finset.one_lt_card.mpr ⟨x, mem_openDiskPoints.mpr ⟨hxS, hxp⟩,
              q₂, mem_openDiskPoints.mpr ⟨hq₂S, hlt⟩, hq₂x.symm⟩
          omega
        have htri : dist q₁ q₂ ≤ dist q₁ x + dist x q₂ := dist_triangle q₁ x q₂
        rw [dist_comm q₁ x] at htri
        linarith
    · rcases hq₂ with hq₂p | hq₂S
      · subst hq₂p
        by_cases hxp : ρ ≤ dist q₂ x
        · rw [dist_comm x q₂]; linarith [dist_nonneg (x := x) (y := q₁)]
        · push Not at hxp
          have hq₁ge : ρ ≤ dist q₂ q₁ := by
            by_contra hlt
            push Not at hlt
            have hgt1 : 1 < (openDiskPoints q₂ ρ S).card :=
              Finset.one_lt_card.mpr ⟨x, mem_openDiskPoints.mpr ⟨hxS, hxp⟩,
                q₁, mem_openDiskPoints.mpr ⟨hq₁S, hlt⟩, hq₁x.symm⟩
            omega
          have htri : dist q₂ q₁ ≤ dist q₂ x + dist x q₁ := dist_triangle q₂ x q₁
          rw [dist_comm q₂ x] at htri
          linarith
      · exact (le_dispersionCost_two_iff hcard).mp hcost x hxS q₁ hq₁S q₂ hq₂S hq₁x hq₂x h12

/-- Closed-disk corollary of `dispersionCost_two_insert_ge_of_openDiskPoints_le_one`. -/
theorem dispersionCost_two_insert_ge_of_closedDiskPoints_le_one [DecidableEq X]
    {S : Finset X} {p : X} {r : ℝ}
    (hcard : 3 ≤ S.card) (hcost : r ≤ dispersionCost 2 S) (hpS : p ∉ S)
    (hdisk : (closedDiskPoints p r S).card ≤ 1) :
    r ≤ dispersionCost 2 (insert p S) :=
  dispersionCost_two_insert_ge_of_openDiskPoints_le_one hcard hcost hpS
    ((Finset.card_le_card (openDiskPoints_subset_closedDiskPoints p r S)).trans hdisk)

/-- Insertion preservation for `1`-dispersion: if `|S| ≥ 2`, `dispersionCost 1 S ≥ ρ`, `p ∉ S`,
and no point of `S` lies strictly within distance `ρ` of `p`, then
`dispersionCost 1 (insert p S) ≥ ρ`. -/
theorem dispersionCost_one_insert_ge_of_openDiskPoints_empty [DecidableEq X]
    {S : Finset X} {p : X} {ρ : ℝ}
    (hcard : 2 ≤ S.card) (hcost : ρ ≤ dispersionCost 1 S) (hpS : p ∉ S)
    (hdisk : openDiskPoints p ρ S = ∅) :
    ρ ≤ dispersionCost 1 (insert p S) := by
  have hcard' : 2 ≤ (insert p S).card := by
    rw [Finset.card_insert_of_notMem hpS]; omega
  rw [le_dispersionCost_one_iff hcard']
  have hfar : ∀ u ∈ S, ρ ≤ dist p u := by
    intro u hu
    by_contra hlt
    push Not at hlt
    have hmem : u ∈ openDiskPoints p ρ S := mem_openDiskPoints.mpr ⟨hu, hlt⟩
    rw [hdisk] at hmem
    exact Finset.notMem_empty u hmem
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with hxp | hxS
  · subst hxp
    exact hfar y (hy.resolve_left hxy.symm)
  · rcases hy with hyp | hyS
    · subst hyp
      rw [dist_comm]; exact hfar x hxS
    · exact (le_dispersionCost_one_iff hcard).mp hcost x hxS y hyS hxy

end BipartiteAndInsertion

end Papers.arxiv_2105_09217
