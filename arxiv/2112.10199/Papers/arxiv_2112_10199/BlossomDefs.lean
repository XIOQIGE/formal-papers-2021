module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted General-Graph Matching: Duals, Weak Duality, and Blossom Trees

This module lays the LP-duality and blossom-tree foundation for Edmonds' strongly polynomial
weighted blossom algorithm used in Section 4 (`thm:2valuable`, `main.tex:475`) of Garg, Husić,
Murhekar, and Végh, *Tractable Fragments of the Maximum Nash Welfare Problem* (`arXiv:2112.10199`).

## Main definitions

* `Papers.arxiv_2112_10199.WeightedGraph`: finite symmetric nonnegative weighted graph on `Fin N`.
* `Papers.arxiv_2112_10199.IsMatching`, `matchingWeight`, `IsMaxWeightMatching`: general-graph
  matchings represented as symmetric partial involutions `Fin N → Option (Fin N)`.
* `Papers.arxiv_2112_10199.edgeDual`, `IsDualFeasible`, `dualObj`: Edmonds' odd-set LP dual.
* `Papers.arxiv_2112_10199.BlossomTree`: nested odd-cycle blossom tree with duals `z ≥ 0`.

## Main results

* `matchingWeight_le_dualObj`: Edmonds' Weak Duality theorem.
* `isMaxWeightMatching_of_complementarySlackness`: complementary slackness certifies exact
  maximum-weight optimality.
* `BlossomTree.oddDuals_valid`, `BlossomTree.oddDuals_full_of_matches`,
  `BlossomTree.height_lt_card_verts`, `BlossomTree.countNodes_le`: structural invariants of valid
  internally-matched blossom trees.
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Weighted graphs and matchings -/

/-- A symmetric, nonnegative, loop-free weighted graph on `Fin N`. -/
structure WeightedGraph (N : ℕ) where
  /-- Edge weights `w u v ≥ 0`. -/
  w : Fin N → Fin N → ℝ
  /-- No self-loops: diagonal weight is `0`. -/
  w_diag : ∀ u : Fin N, w u u = 0
  /-- Symmetry of edge weights. -/
  w_symm : ∀ u v : Fin N, w u v = w v u
  /-- Nonnegativity of edge weights. -/
  w_nonneg : ∀ u v : Fin N, 0 ≤ w u v

/-- A partial involution `mate : Fin N → Option (Fin N)` is a valid matching if every matched edge
connects two distinct vertices symmetrically. -/
@[expose] def IsMatching {N : ℕ} (mate : Fin N → Option (Fin N)) : Prop :=
  ∀ u v : Fin N, mate u = some v → u ≠ v ∧ mate v = some u

/-- The empty matching on `Fin N`. -/
@[expose] def emptyMatching (N : ℕ) : Fin N → Option (Fin N) := fun _ => none

/-- Every vertex is unmatched under `emptyMatching N`. -/
@[simp] theorem emptyMatching_apply {N : ℕ} (u : Fin N) : emptyMatching N u = none := rfl

/-- The empty matching is a valid matching. -/
theorem isMatching_emptyMatching (N : ℕ) : IsMatching (emptyMatching N) :=
  fun _ _ h => by cases h

/-- Total weight of a matching `mate` on `G`, computed as half the sum over all oriented matched
endpoints. -/
@[expose] noncomputable def matchingWeight {N : ℕ} (G : WeightedGraph N)
    (mate : Fin N → Option (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin N, match mate u with | none => 0 | some v => G.w u v

/-- Twice the matching weight equals the sum of oriented matched edge weights. -/
theorem two_mul_matchingWeight {N : ℕ} (G : WeightedGraph N) (mate : Fin N → Option (Fin N)) :
    2 * matchingWeight G mate =
      ∑ u : Fin N, match mate u with | none => 0 | some v => G.w u v := by
  unfold matchingWeight; ring

/-- Any matching on a `0`-vertex graph has weight `0`. -/
@[simp] theorem matchingWeight_zero_verts (G : WeightedGraph 0) (mate : Fin 0 → Option (Fin 0)) :
    matchingWeight G mate = 0 := by
  simp [matchingWeight]

/-- A matching `mate` is a maximum-weight matching on `G`. -/
@[expose] def IsMaxWeightMatching {N : ℕ} (G : WeightedGraph N)
    (mate : Fin N → Option (Fin N)) : Prop :=
  IsMatching mate ∧ ∀ m' : Fin N → Option (Fin N), IsMatching m' →
    matchingWeight G m' ≤ matchingWeight G mate

/-- Unlink a matched pair `(u, v)` from `mate`. -/
@[expose] def unlinkPair {N : ℕ} (mate : Fin N → Option (Fin N)) (u v : Fin N) :
    Fin N → Option (Fin N) :=
  fun x => if x = u ∨ x = v then none else mate x

/-- Unlinking `(u, v)` leaves `u` exposed. -/
@[simp] theorem unlinkPair_left {N : ℕ} (mate : Fin N → Option (Fin N)) (u v : Fin N) :
    unlinkPair mate u v u = none := by
  simp [unlinkPair]

/-- Unlinking `(u, v)` leaves `v` exposed. -/
@[simp] theorem unlinkPair_right {N : ℕ} (mate : Fin N → Option (Fin N)) (u v : Fin N) :
    unlinkPair mate u v v = none := by
  simp [unlinkPair]

/-- Unlinking `(u, v)` leaves every vertex `x ∉ {u, v}` unchanged. -/
theorem unlinkPair_of_ne {N : ℕ} (mate : Fin N → Option (Fin N)) {u v x : Fin N}
    (hu : x ≠ u) (hv : x ≠ v) : unlinkPair mate u v x = mate x := by
  unfold unlinkPair
  rw [ite_eq_right (by rintro (rfl | rfl) <;> contradiction)]

/-- Link an exposed pair `(u, v)` (`u ≠ v`) into `mate`. -/
@[expose] def linkPair {N : ℕ} (mate : Fin N → Option (Fin N)) (u v : Fin N) :
    Fin N → Option (Fin N) :=
  fun x => if x = u then some v else if x = v then some u else mate x

/-- Linking `(u, v)` maps `u` to `some v`. -/
@[simp] theorem linkPair_left {N : ℕ} (mate : Fin N → Option (Fin N)) (u v : Fin N) :
    linkPair mate u v u = some v := by
  simp [linkPair]

/-- Linking distinct `(u, v)` maps `v` to `some u`. -/
theorem linkPair_right {N : ℕ} (mate : Fin N → Option (Fin N)) {u v : Fin N} (huv : u ≠ v) :
    linkPair mate u v v = some u := by
  unfold linkPair
  rw [ite_eq_right huv.symm, ite_eq_left rfl]

/-- Linking `(u, v)` leaves every vertex `x ∉ {u, v}` unchanged. -/
theorem linkPair_of_ne {N : ℕ} (mate : Fin N → Option (Fin N)) {u v x : Fin N}
    (hu : x ≠ u) (hv : x ≠ v) : linkPair mate u v x = mate x := by
  unfold linkPair
  rw [ite_eq_right hu, ite_eq_right hv]

/-- Unlinking a matched pair preserves `IsMatching`. -/
theorem isMatching_unlinkPair {N : ℕ} {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    {u v : Fin N} (huv : mate u = some v) : IsMatching (unlinkPair mate u v) := by
  have hvu : mate v = some u := (hm u v huv).2
  intro a b hab
  unfold unlinkPair at hab ⊢
  by_cases ha : a = u ∨ a = v
  · rw [ite_eq_left ha] at hab; cases hab
  · rw [ite_eq_right ha] at hab
    obtain ⟨hne, hba⟩ := hm a b hab
    refine ⟨hne, ?_⟩
    have hb : ¬ (b = u ∨ b = v) := by
      rintro (rfl | rfl)
      · rw [huv] at hba; cases hba; exact ha (Or.inr rfl)
      · rw [hvu] at hba; cases hba; exact ha (Or.inl rfl)
    rw [ite_eq_right hb]
    exact hba

/-- Linking two distinct exposed vertices preserves `IsMatching`. -/
theorem isMatching_linkPair {N : ℕ} {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    {u v : Fin N} (huv : u ≠ v) (hu : mate u = none) (hv : mate v = none) :
    IsMatching (linkPair mate u v) := by
  intro a b hab
  unfold linkPair at hab ⊢
  by_cases hau : a = u
  · subst hau; rw [ite_eq_left rfl] at hab; cases hab
    exact ⟨huv, by rw [ite_eq_right huv.symm, ite_eq_left rfl]⟩
  · rw [ite_eq_right hau] at hab
    by_cases hav : a = v
    · subst hav; rw [ite_eq_left rfl] at hab; cases hab
      exact ⟨huv.symm, by rw [ite_eq_left rfl]⟩
    · rw [ite_eq_right hav] at hab
      obtain ⟨hne, hba⟩ := hm a b hab
      have hbu : b ≠ u := fun h => by subst h; rw [hu] at hba; cases hba
      have hbv : b ≠ v := fun h => by subst h; rw [hv] at hba; cases hba
      exact ⟨hne, by rw [ite_eq_right hbu, ite_eq_right hbv]; exact hba⟩

/-! ### Odd-set LP dual, Weak Duality, and Complementary Slackness -/

/-- Dual slack-defining upper bound on edge `(u, v)`: `y u + y v + ∑_{B ∋ u, v} z_B`. -/
@[expose] def edgeDual {N : ℕ} (y : Fin N → ℝ) (blossoms : List (Finset (Fin N) × ℝ))
    (u v : Fin N) : ℝ :=
  y u + y v + (blossoms.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum

/-- `edgeDual` is symmetric in `u` and `v`. -/
theorem edgeDual_symm {N : ℕ} (y : Fin N → ℝ) (blossoms : List (Finset (Fin N) × ℝ))
    (u v : Fin N) : edgeDual y blossoms u v = edgeDual y blossoms v u := by
  unfold edgeDual
  rw [add_comm (y u) (y v)]
  congr 2
  refine List.map_congr_left fun bz _ => ?_
  by_cases h : u ∈ bz.1 ∧ v ∈ bz.1
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

/-- Permuting the odd-set dual list leaves `edgeDual` unchanged. -/
theorem edgeDual_perm {N : ℕ} (y : Fin N → ℝ) {b₁ b₂ : List (Finset (Fin N) × ℝ)}
    (hp : b₁.Perm b₂) (u v : Fin N) : edgeDual y b₁ u v = edgeDual y b₂ u v := by
  unfold edgeDual
  congr 1
  exact (hp.map _).sum_eq

/-- `edgeDual` with no odd-set duals reduces to `y u + y v`. -/
@[simp] theorem edgeDual_nil {N : ℕ} (y : Fin N → ℝ) (u v : Fin N) :
    edgeDual y [] u v = y u + y v := by
  simp [edgeDual]

/-- Prepending an odd-set dual `(S, z)` adds `z` to `edgeDual` iff both endpoints lie in `S`. -/
theorem edgeDual_cons {N : ℕ} (y : Fin N → ℝ) (bz : Finset (Fin N) × ℝ)
    (bs : List (Finset (Fin N) × ℝ)) (u v : Fin N) :
    edgeDual y (bz :: bs) u v =
      edgeDual y bs u v + if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0 := by
  unfold edgeDual
  simp only [List.map_cons, List.sum_cons]
  ring

/-- Difference between two `edgeDual` evaluations splits into vertex-dual and blossom-dual terms. -/
theorem edgeDual_sub {N : ℕ} (y₁ y₂ : Fin N → ℝ) (b₁ b₂ : List (Finset (Fin N) × ℝ))
    (u v : Fin N) :
    edgeDual y₁ b₁ u v - edgeDual y₂ b₂ u v =
      (y₁ u - y₂ u) + (y₁ v - y₂ v) +
        ((b₁.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum -
         (b₂.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum) := by
  unfold edgeDual; ring

/-- Edmonds' LP dual feasibility for vertex duals `y` and odd-set duals `blossoms`. -/
@[expose] def IsDualFeasible {N : ℕ} (G : WeightedGraph N) (y : Fin N → ℝ)
    (blossoms : List (Finset (Fin N) × ℝ)) : Prop :=
  (∀ u : Fin N, 0 ≤ y u) ∧
  (∀ bz ∈ blossoms, Odd bz.1.card ∧ 3 ≤ bz.1.card ∧ 0 ≤ bz.2) ∧
  (∀ u v : Fin N, u ≠ v → G.w u v ≤ edgeDual y blossoms u v)

/-- Edmonds' LP dual objective: `∑ u, y u + ∑ (B, z), ⌊|B|/2⌋ * z`. -/
@[expose] def dualObj {N : ℕ} (y : Fin N → ℝ) (blossoms : List (Finset (Fin N) × ℝ)) : ℝ :=
  (∑ u : Fin N, y u) + (blossoms.map fun bz => ((bz.1.card / 2 : ℕ) : ℝ) * bz.2).sum

/-- Boolean check whether `u` is matched to some vertex inside `B`. -/
@[expose] def isInternalMatched {N : ℕ} (mate : Fin N → Option (Fin N))
    (B : Finset (Fin N)) (u : Fin N) : Bool :=
  match mate u with | none => false | some v => decide (v ∈ B)

/-- Vertices of `B` matched to another vertex inside `B`. -/
@[expose] def internalMatched {N : ℕ} (mate : Fin N → Option (Fin N))
    (B : Finset (Fin N)) : Finset (Fin N) :=
  B.filter fun u => isInternalMatched mate B u = true

/-- Membership characterization for `internalMatched`. -/
theorem mem_internalMatched_iff {N : ℕ} {mate : Fin N → Option (Fin N)}
    {B : Finset (Fin N)} {u : Fin N} :
    u ∈ internalMatched mate B ↔ u ∈ B ∧ ∃ v ∈ B, mate u = some v := by
  rw [internalMatched, Finset.mem_filter]
  simp only [isInternalMatched]
  cases mate u with
  | none => simp
  | some v => simp

/-- The set of internally matched vertices in any subset `B` has even cardinality. -/
theorem card_internalMatched_even {N : ℕ} {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    (B : Finset (Fin N)) : Even (internalMatched mate B).card := by
  suffices h : ∀ (k : ℕ) (S : Finset (Fin N)),
      S.card = k → (∀ u ∈ S, ∃ v ∈ S, u ≠ v ∧ mate u = some v) → Even S.card by
    refine h (internalMatched mate B).card (internalMatched mate B) rfl fun u hu => ?_
    obtain ⟨huB, v, hvB, hmu⟩ := mem_internalMatched_iff.mp hu
    obtain ⟨hne, hvu⟩ := hm u v hmu
    exact ⟨v, mem_internalMatched_iff.mpr ⟨hvB, u, huB, hvu⟩, hne, hmu⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · obtain ⟨v, hv, huv, hmu⟩ := hinv u hu
      have hvu : mate v = some u := (hm u v hmu).2
      let S' := (S.erase u).erase v
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hcard_S' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase u).card := Finset.card_erase_add_one hv_er
        have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
        omega
      have hinv' : ∀ a ∈ S', ∃ b ∈ S', a ≠ b ∧ mate a = some b := by
        intro a ha
        have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
        have hav : a ≠ v := (Finset.mem_erase.mp ha).1
        have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        obtain ⟨b, hbS, hab, hma⟩ := hinv a haS
        have hbu : b ≠ u := by
          intro h; rw [h] at hma; have := (hm a u hma).2; rw [hmu] at this; cases this
          exact hav rfl
        have hbv : b ≠ v := by
          intro h; rw [h] at hma; have := (hm a v hma).2; rw [hvu] at this; cases this
          exact hau rfl
        exact ⟨b, Finset.mem_erase.mpr ⟨hbv, Finset.mem_erase.mpr ⟨hbu, hbS⟩⟩, hab, hma⟩
      have hev := ih S'.card (by omega) S' rfl hinv'
      obtain ⟨r, hr⟩ := hev
      exact ⟨r + 1, by omega⟩

/-- In any odd-sized set `B`, at most `2 * (B.card / 2)` vertices are matched internally. -/
theorem card_internalMatched_le {N : ℕ} {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    {B : Finset (Fin N)} (hodd : Odd B.card) :
    (internalMatched mate B).card ≤ 2 * (B.card / 2) := by
  have hle : (internalMatched mate B).card ≤ B.card :=
    Finset.card_le_card fun _ hu => (mem_internalMatched_iff.mp hu).1
  obtain ⟨r, hr⟩ := card_internalMatched_even hm B
  obtain ⟨q, hq⟩ := hodd
  omega

/-- If every vertex in odd-sized `B` except a base `b ∈ B` is matched inside `B`, then exactly
`2 * (B.card / 2)` vertices are matched internally. -/
theorem card_internalMatched_eq_of_base {N : ℕ} {mate : Fin N → Option (Fin N)}
    (hm : IsMatching mate) {B : Finset (Fin N)} (hodd : Odd B.card)
    {b : Fin N} (hb : b ∈ B) (hfull : ∀ u ∈ B, u ≠ b → ∃ v ∈ B, mate u = some v) :
    (internalMatched mate B).card = 2 * (B.card / 2) := by
  have hle := card_internalMatched_le hm hodd
  have hsub : B.erase b ⊆ internalMatched mate B := by
    intro u hu
    obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
    exact mem_internalMatched_iff.mpr ⟨huB, hfull u huB hne⟩
  have hge : B.card - 1 ≤ (internalMatched mate B).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hb] at h1
    exact h1
  obtain ⟨q, hq⟩ := hodd
  omega

/-- Sum of `match mate u with | none => 0 | some v => y u + y v` equals twice the sum of `y` over
matched vertices. -/
private theorem sum_matched_y_eq {N : ℕ} {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    (y : Fin N → ℝ) :
    (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some v => y u + y v) =
      2 * ∑ u : Fin N, if (mate u).isSome then y u else 0 := by
  have hsplit : (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some v => y u + y v) =
      (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some _ => y u) +
      (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some v => y v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases mate u <;> simp
  rw [hsplit]
  have hfirst : (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some _ => y u) =
      ∑ u : Fin N, if (mate u).isSome then y u else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    cases mate u <;> simp
  have hsecond : (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some v => y v) =
      ∑ u : Fin N, if (mate u).isSome then y u else 0 := by
    let f : Fin N → Fin N := fun u => match mate u with | none => u | some v => v
    have hf_invol : Function.Involutive f := fun u => by
      dsimp only [f]
      cases hmu : mate u with
      | none => simp [hmu]
      | some v => simp [(hm u v hmu).2]
    have hperm : (∑ u : Fin N, match mate u with | none => (0 : ℝ) | some v => y v) =
        ∑ u : Fin N, match mate (f u) with | none => (0 : ℝ) | some v => y v :=
      (Equiv.sum_comp hf_invol.toPerm
        (fun u => match mate u with | none => (0 : ℝ) | some v => y v)).symm
    rw [hperm]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [f]
    cases hmu : mate u with
    | none => simp [hmu]
    | some v => simp [(hm u v hmu).2]
  rw [hfirst, hsecond, two_mul]

/-- Sum of odd-set indicator contributions over all oriented matched edges equals
`∑ bz ∈ blossoms, (internalMatched mate bz.1).card * bz.2`. -/
private theorem sum_matched_blossoms_eq {N : ℕ} (mate : Fin N → Option (Fin N))
    (blossoms : List (Finset (Fin N) × ℝ)) :
    (∑ u : Fin N, match mate u with
      | none => (0 : ℝ)
      | some v => (blossoms.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum) =
    (blossoms.map fun bz => ((internalMatched mate bz.1).card : ℝ) * bz.2).sum := by
  induction blossoms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero
    intro u _; cases mate u <;> rfl
  | cons bz rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : (∑ u : Fin N, match mate u with
        | none => (0 : ℝ)
        | some v => (if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0) +
            (rest.map fun bz' => if u ∈ bz'.1 ∧ v ∈ bz'.1 then bz'.2 else 0).sum) =
      (∑ u : Fin N, match mate u with
        | none => (0 : ℝ)
        | some v => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0) +
      (∑ u : Fin N, match mate u with
        | none => (0 : ℝ)
        | some v => (rest.map fun bz' => if u ∈ bz'.1 ∧ v ∈ bz'.1 then bz'.2 else 0).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases mate u <;> simp
    rw [hsplit, ih]
    congr 1
    have hterm : ∀ u : Fin N, (match mate u with
        | none => (0 : ℝ)
        | some v => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0) =
        if u ∈ internalMatched mate bz.1 then bz.2 else 0 := by
      intro u
      cases hmu : mate u with
      | none =>
        have hnot : u ∉ internalMatched mate bz.1 := by
          rw [mem_internalMatched_iff]; rintro ⟨_, _, _, h⟩; rw [hmu] at h; cases h
        rw [ite_eq_right hnot]
      | some v =>
        have hiff : u ∈ internalMatched mate bz.1 ↔ u ∈ bz.1 ∧ v ∈ bz.1 := by
          rw [mem_internalMatched_iff]
          constructor
          · rintro ⟨hu, v', hv', hv'eq⟩; rw [hmu] at hv'eq; cases hv'eq; exact ⟨hu, hv'⟩
          · rintro ⟨hu, hv⟩; exact ⟨hu, v, hv, hmu⟩
        dsimp only
        by_cases h : u ∈ bz.1 ∧ v ∈ bz.1
        · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Weak Duality** for Edmonds' odd-set matching LP: every valid matching has weight at most
every feasible dual objective. -/
theorem matchingWeight_le_dualObj {N : ℕ} {G : WeightedGraph N}
    {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    {y : Fin N → ℝ} {blossoms : List (Finset (Fin N) × ℝ)}
    (hd : IsDualFeasible G y blossoms) :
    matchingWeight G mate ≤ dualObj y blossoms := by
  obtain ⟨hy_nn, hb_ok, hedge⟩ := hd
  unfold matchingWeight dualObj
  have h1 : (∑ u : Fin N, match mate u with | none => 0 | some v => G.w u v) ≤
      ∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v := by
    refine Finset.sum_le_sum fun u _ => ?_
    cases hmu : mate u with
    | none => exact le_rfl
    | some v => exact hedge u v (hm u v hmu).1
  have h2 : (∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v) =
      2 * (∑ u : Fin N, if (mate u).isSome then y u else 0) +
      (blossoms.map fun bz => ((internalMatched mate bz.1).card : ℝ) * bz.2).sum := by
    have hsplit : (∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v) =
        (∑ u : Fin N, match mate u with | none => 0 | some v => y u + y v) +
        (∑ u : Fin N, match mate u with
          | none => 0
          | some v => (blossoms.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases mate u <;> simp [edgeDual]
    rw [hsplit, sum_matched_y_eq hm y, sum_matched_blossoms_eq mate blossoms]
  have h3 : (∑ u : Fin N, if (mate u).isSome then y u else 0) ≤ ∑ u : Fin N, y u := by
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs
    · exact le_rfl
    · exact hy_nn u
  have h4 : (blossoms.map fun bz => ((internalMatched mate bz.1).card : ℝ) * bz.2).sum ≤
      2 * (blossoms.map fun bz => ((bz.1.card / 2 : ℕ) : ℝ) * bz.2).sum := by
    clear h1 h2 h3 hedge hy_nn
    induction blossoms with
    | nil => simp
    | cons bz rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hbz := hb_ok bz List.mem_cons_self
      have hrest := ih (fun x hx => hb_ok x (List.mem_cons_of_mem bz hx))
      have hcard : ((internalMatched mate bz.1).card : ℝ) ≤ 2 * ((bz.1.card / 2 : ℕ) : ℝ) := by
        exact_mod_cast card_internalMatched_le hm hbz.1
      have hterm : ((internalMatched mate bz.1).card : ℝ) * bz.2 ≤
          2 * (((bz.1.card / 2 : ℕ) : ℝ) * bz.2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard hbz.2.2
      linarith
  linarith

/-- **Complementary Slackness** certifies exact maximum-weight optimality of `mate`. -/
theorem isMaxWeightMatching_of_complementarySlackness {N : ℕ} {G : WeightedGraph N}
    {mate : Fin N → Option (Fin N)} (hm : IsMatching mate)
    {y : Fin N → ℝ} {blossoms : List (Finset (Fin N) × ℝ)}
    (hd : IsDualFeasible G y blossoms)
    (htight : ∀ u v : Fin N, mate u = some v → G.w u v = edgeDual y blossoms u v)
    (hexposed : ∀ u : Fin N, mate u = none → y u = 0)
    (hfull : ∀ bz ∈ blossoms, 0 < bz.2 →
      ∃ b ∈ bz.1, ∀ u ∈ bz.1, u ≠ b → ∃ v ∈ bz.1, mate u = some v) :
    IsMaxWeightMatching G mate := by
  refine ⟨hm, fun m' hm' => ?_⟩
  have hweak := matchingWeight_le_dualObj hm' hd
  suffices heq : matchingWeight G mate = dualObj y blossoms by linarith
  unfold matchingWeight dualObj
  have h1 : (∑ u : Fin N, match mate u with | none => 0 | some v => G.w u v) =
      ∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hmu : mate u with
    | none => rfl
    | some v => exact htight u v hmu
  have hsplit : (∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v) =
      2 * (∑ u : Fin N, if (mate u).isSome then y u else 0) +
      (blossoms.map fun bz => ((internalMatched mate bz.1).card : ℝ) * bz.2).sum := by
    have hs : (∑ u : Fin N, match mate u with | none => 0 | some v => edgeDual y blossoms u v) =
        (∑ u : Fin N, match mate u with | none => 0 | some v => y u + y v) +
        (∑ u : Fin N, match mate u with
          | none => 0
          | some v => (blossoms.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases mate u <;> simp [edgeDual]
    rw [hs, sum_matched_y_eq hm y, sum_matched_blossoms_eq mate blossoms]
  have hy_eq : (∑ u : Fin N, if (mate u).isSome then y u else 0) = ∑ u : Fin N, y u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hmu : mate u with
    | none => simp [hexposed u hmu]
    | some _ => simp
  have hb_eq : (blossoms.map fun bz => ((internalMatched mate bz.1).card : ℝ) * bz.2).sum =
      2 * (blossoms.map fun bz => ((bz.1.card / 2 : ℕ) : ℝ) * bz.2).sum := by
    have hb_ok := hd.2.1
    clear h1 hsplit hy_eq htight hexposed hd hweak m' hm'
    induction blossoms with
    | nil => simp
    | cons bz rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hbz := hb_ok bz List.mem_cons_self
      have hrest := ih (fun x hx => hfull x (List.mem_cons_of_mem bz hx))
        (fun x hx => hb_ok x (List.mem_cons_of_mem bz hx))
      rw [hrest]
      congr 1
      rcases hbz.2.2.eq_or_lt with hz0 | hzpos
      · simp [← hz0]
      · obtain ⟨b, hb, hbfull⟩ := hfull bz List.mem_cons_self hzpos
        have hc : ((internalMatched mate bz.1).card : ℝ) = 2 * ((bz.1.card / 2 : ℕ) : ℝ) := by
          exact_mod_cast card_internalMatched_eq_of_base hm hbz.1 hb hbfull
        rw [hc, mul_assoc]
  rw [h1, hsplit, hy_eq, hb_eq]
  ring

/-! ### Nested Blossom Trees -/

/-- A nested odd-cycle blossom tree on vertex set `Fin N`. -/
inductive BlossomTree (N : ℕ) where
  /-- A trivial single-vertex blossom. -/
  | leaf (v : Fin N) : BlossomTree N
  /-- A nontrivial blossom formed from an odd cycle of sub-blossoms `children`, connecting
  tight edges `edges`, and dual variable `z ≥ 0`. -/
  | node (children : List (BlossomTree N)) (edges : List (Fin N × Fin N)) (z : ℝ) : BlossomTree N

namespace BlossomTree

/-- Structural induction principle for nested `BlossomTree`. -/
theorem ind {N : ℕ} {P : BlossomTree N → Prop}
    (hleaf : ∀ v : Fin N, P (.leaf v))
    (hnode : ∀ (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ),
      (∀ c ∈ cs, P c) → P (.node cs es z)) :
    ∀ B : BlossomTree N, P B
  | .leaf v => hleaf v
  | .node cs es z => hnode cs es z fun c _ => ind hleaf hnode c
termination_by B => sizeOf B
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹_›
  simp_wf; omega

/-- Vertex set of a blossom tree. -/
@[expose] def verts {N : ℕ} : BlossomTree N → Finset (Fin N)
  | .leaf v => {v}
  | .node cs _ _ => cs.attach.foldl (fun acc ⟨c, _⟩ => acc ∪ c.verts) ∅

/-- Vertex set of a leaf blossom is the singleton `{v}`. -/
@[simp] theorem verts_leaf {N : ℕ} (v : Fin N) : (BlossomTree.leaf v).verts = {v} := by
  unfold verts; rfl

/-- Unfolding lemma for `verts` of a `node`. -/
theorem verts_node {N : ℕ} (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node cs es z).verts = cs.foldl (fun acc c => acc ∪ c.verts) ∅ := by
  conv_lhs => unfold verts
  have h : ∀ (l : List (BlossomTree N)) (acc : Finset (Fin N)),
      l.attach.foldl (fun a ⟨c, _⟩ => a ∪ c.verts) acc =
        l.foldl (fun a c => a ∪ c.verts) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons c rest ih =>
      intro acc
      simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
      exact ih (acc ∪ c.verts)
  exact h cs ∅

/-- Membership in `verts` of a `node`. -/
theorem mem_verts_node_iff {N : ℕ} (cs : List (BlossomTree N)) (es : List (Fin N × Fin N))
    (z : ℝ) (u : Fin N) :
    u ∈ (BlossomTree.node cs es z).verts ↔ ∃ c ∈ cs, u ∈ c.verts := by
  rw [verts_node]
  suffices h : ∀ (l : List (BlossomTree N)) (acc : Finset (Fin N)),
      u ∈ l.foldl (fun a c => a ∪ c.verts) acc ↔ u ∈ acc ∨ ∃ c ∈ l, u ∈ c.verts by
    simpa using h cs ∅
  intro l
  induction l with
  | nil => intro acc; simp
  | cons c rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨c', hc', hu'⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨c, Or.inl rfl, h2⟩
      · exact Or.inr ⟨c', Or.inr hc', hu'⟩
    · rintro (h1 | ⟨c', (rfl | hc'), hu'⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hu')
      · exact Or.inr ⟨c', hc', hu'⟩

/-- Base vertex of a blossom tree (using `dflt` only on malformed empty nodes). -/
@[expose] def base {N : ℕ} (dflt : Fin N) : BlossomTree N → Fin N
  | .leaf v => v
  | .node [] _ _ => dflt
  | .node (c :: _) _ _ => c.base dflt

/-- Base of a leaf blossom is its vertex. -/
@[simp] theorem base_leaf {N : ℕ} (dflt v : Fin N) : (BlossomTree.leaf v).base dflt = v := rfl

/-- Base of a non-empty `node` blossom is the base of its first child. -/
@[simp] theorem base_node_cons {N : ℕ} (dflt : Fin N) (c : BlossomTree N)
    (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node (c :: cs) es z).base dflt = c.base dflt := rfl

/-- Base of a `node` blossom with nonempty `cs` equals the base of `cs[0]`. -/
theorem base_node_getElem_zero {N : ℕ} (dflt : Fin N) {cs : List (BlossomTree N)}
    (hcs : 0 < cs.length) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node cs es z).base dflt = (cs[0]'hcs).base dflt := by
  cases cs with
  | nil => simp at hcs
  | cons c rest => rfl

/-- Height of a blossom tree (`0` for leaves). -/
@[expose] def height {N : ℕ} : BlossomTree N → ℕ
  | .leaf _ => 0
  | .node cs _ _ => 1 + cs.attach.foldl (fun acc ⟨c, _⟩ => max acc c.height) 0

/-- Unfolding lemma for `height` of a `node`. -/
theorem height_node {N : ℕ} (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node cs es z).height = 1 + cs.foldl (fun acc c => max acc c.height) 0 := by
  conv_lhs => unfold height
  congr 1
  have h : ∀ (l : List (BlossomTree N)) (acc : ℕ),
      l.attach.foldl (fun a ⟨c, _⟩ => max a c.height) acc =
        l.foldl (fun a c => max a c.height) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons c rest ih =>
      intro acc
      simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
      exact ih (max acc c.height)
  exact h cs 0

/-- Every child of a `node` has strictly smaller height than the node. -/
theorem height_lt_of_mem {N : ℕ} {cs : List (BlossomTree N)} {es : List (Fin N × Fin N)}
    {z : ℝ} {c : BlossomTree N} (hc : c ∈ cs) :
    c.height < (BlossomTree.node cs es z).height := by
  rw [height_node]
  suffices h : ∀ (l : List (BlossomTree N)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.height) acc ∧
      (c ∈ l → c.height ≤ l.foldl (fun a x => max a x.height) acc) by
    have := (h cs 0).2 hc; omega
  intro l
  induction l with
  | nil => intro acc; exact ⟨le_rfl, fun h => absurd h List.not_mem_nil⟩
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have h1 := (ih (max acc x.height)).1
    have h2 := (ih (max acc x.height)).2
    refine ⟨(le_max_left _ _).trans h1, fun hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact (le_max_right _ _).trans h1
    · exact h2 hrest

/-- Total number of nontrivial `node` subtrees inside a blossom tree. -/
@[expose] def countNodes {N : ℕ} : BlossomTree N → ℕ
  | .leaf _ => 0
  | .node cs _ _ => 1 + cs.attach.foldl (fun acc ⟨c, _⟩ => acc + c.countNodes) 0

/-- Unfolding lemma for `countNodes` of a `node`. -/
theorem countNodes_node {N : ℕ} (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node cs es z).countNodes = 1 + (cs.map countNodes).sum := by
  conv_lhs => unfold countNodes
  congr 1
  have h : ∀ (l : List (BlossomTree N)) (acc : ℕ),
      l.attach.foldl (fun a ⟨c, _⟩ => a + c.countNodes) acc = acc + (l.map countNodes).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c rest ih =>
      intro acc
      simp only [List.attach_cons, List.foldl_cons, List.foldl_map, List.map_cons, List.sum_cons]
      rw [ih]; omega
  simpa using h cs 0

/-- All `(verts, z)` odd-set dual entries inside a blossom tree (top-down preorder). -/
@[expose] def oddDuals {N : ℕ} : BlossomTree N → List (Finset (Fin N) × ℝ)
  | .leaf _ => []
  | .node cs es z =>
    ((BlossomTree.node cs es z).verts, z) ::
      cs.attach.flatMap fun ⟨c, _⟩ => c.oddDuals

/-- A leaf blossom has no odd-set dual entries. -/
@[simp] theorem oddDuals_leaf {N : ℕ} (v : Fin N) : (BlossomTree.leaf v).oddDuals = [] := by
  unfold oddDuals; rfl

/-- Unfolding lemma for `oddDuals` of a `node`. -/
theorem oddDuals_node {N : ℕ} (cs : List (BlossomTree N)) (es : List (Fin N × Fin N)) (z : ℝ) :
    (BlossomTree.node cs es z).oddDuals =
      ((BlossomTree.node cs es z).verts, z) :: cs.flatMap oddDuals := by
  conv_lhs => unfold oddDuals
  congr 1
  have h : ∀ l : List (BlossomTree N),
      (l.attach.flatMap fun ⟨c, _⟩ => c.oddDuals) = l.flatMap oddDuals := by
    intro l
    induction l with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      rw [ih]
  exact h cs

/-- All odd-set dual entries across a forest of top-level blossom trees. -/
@[expose] def forestOddDuals {N : ℕ} (roots : List (BlossomTree N)) :
    List (Finset (Fin N) × ℝ) :=
  roots.flatMap oddDuals

/-- `forestOddDuals` of an empty forest is empty. -/
@[simp] theorem forestOddDuals_nil {N : ℕ} :
    forestOddDuals ([] : List (BlossomTree N)) = [] := rfl

/-- `forestOddDuals` on a cons forest prepends the head tree's `oddDuals`. -/
@[simp] theorem forestOddDuals_cons {N : ℕ} (B : BlossomTree N) (rest : List (BlossomTree N)) :
    forestOddDuals (B :: rest) = B.oddDuals ++ forestOddDuals rest := rfl

/-- `forestOddDuals` distributes over list append. -/
theorem forestOddDuals_append {N : ℕ} (r₁ r₂ : List (BlossomTree N)) :
    forestOddDuals (r₁ ++ r₂) = forestOddDuals r₁ ++ forestOddDuals r₂ := by
  unfold forestOddDuals; exact List.flatMap_append

/-- Membership characterization for `forestOddDuals`. -/
theorem mem_forestOddDuals_iff {N : ℕ} {roots : List (BlossomTree N)} {bz : Finset (Fin N) × ℝ} :
    bz ∈ forestOddDuals roots ↔ ∃ B ∈ roots, bz ∈ B.oddDuals := by
  unfold forestOddDuals; exact List.mem_flatMap

/-- Permuting top-level roots permutes `forestOddDuals`. -/
theorem forestOddDuals_perm {N : ℕ} {r₁ r₂ : List (BlossomTree N)} (hp : r₁.Perm r₂) :
    (forestOddDuals r₁).Perm (forestOddDuals r₂) := by
  unfold forestOddDuals; exact hp.flatMap fun _ _ => List.Perm.refl _

/-- A forest consisting purely of leaf blossoms has no odd-set duals. -/
theorem forestOddDuals_map_leaf {N : ℕ} (vs : List (Fin N)) :
    forestOddDuals (vs.map BlossomTree.leaf) = [] := by
  unfold forestOddDuals; rw [List.flatMap_map]; simp

/-- Structural validity of a blossom tree: every `node` has an odd cycle of `≥ 3` pairwise
vertex-disjoint valid sub-blossoms, matching cycle edge endpoints, and `z ≥ 0`. -/
@[expose] def Valid {N : ℕ} : BlossomTree N → Prop
  | .leaf _ => True
  | .node cs es z =>
    Odd cs.length ∧ 3 ≤ cs.length ∧ es.length = cs.length ∧ 0 ≤ z ∧
    (∀ (c : BlossomTree N) (_ : c ∈ cs), Valid c) ∧
    (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      Disjoint (cs[i]'hi).verts (cs[j]'hj).verts) ∧
    (∀ (i : ℕ) (hi : i < cs.length) (he : i < es.length),
      (es[i]'he).1 ∈ (cs[i]'hi).verts ∧
      (es[i]'he).2 ∈ (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).verts)
termination_by B => sizeOf B
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹_›
  simp_wf; omega

/-- Every leaf blossom is structurally valid. -/
@[simp] theorem valid_leaf {N : ℕ} (v : Fin N) : (BlossomTree.leaf v).Valid := by
  unfold Valid; trivial

/-- Characterization of `Valid` on a `node` blossom. -/
theorem valid_node_iff {N : ℕ} {cs : List (BlossomTree N)} {es : List (Fin N × Fin N)} {z : ℝ} :
    (BlossomTree.node cs es z).Valid ↔
      Odd cs.length ∧ 3 ≤ cs.length ∧ es.length = cs.length ∧ 0 ≤ z ∧
      (∀ c ∈ cs, c.Valid) ∧
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        Disjoint (cs[i]'hi).verts (cs[j]'hj).verts) ∧
      (∀ (i : ℕ) (hi : i < cs.length) (he : i < es.length),
        (es[i]'he).1 ∈ (cs[i]'hi).verts ∧
        (es[i]'he).2 ∈ (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).verts) := by
  conv_lhs => unfold Valid

/-- Base vertex of a valid blossom tree lies in its vertex set. -/
theorem base_mem_verts {N : ℕ} {dflt : Fin N} :
    ∀ {B : BlossomTree N}, B.Valid → B.base dflt ∈ B.verts := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf v => intro _; simp [base]
  | hnode cs es z ih =>
    intro hval
    unfold Valid at hval
    rcases hval with ⟨_, hlen3, _, _, hcs, _, _⟩
    cases cs with
    | nil => simp at hlen3
    | cons c rest =>
      simp only [base]
      rw [mem_verts_node_iff]
      exact ⟨c, List.mem_cons_self, ih c List.mem_cons_self (hcs c List.mem_cons_self)⟩

/-- Cardinality of a `foldl (· ∪ ·)` of pairwise disjoint finsets equals the sum of their cards. -/
theorem card_foldl_union_of_disjoint {N : ℕ} :
    ∀ (cs : List (BlossomTree N)),
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        Disjoint (cs[i]'hi).verts (cs[j]'hj).verts) →
      (cs.foldl (fun (acc : Finset (Fin N)) (c : BlossomTree N) => acc ∪ c.verts) ∅).card =
        (cs.map fun c => c.verts.card).sum := by
  suffices h : ∀ (cs : List (BlossomTree N)) (acc : Finset (Fin N)),
      (∀ c ∈ cs, Disjoint acc c.verts) →
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        Disjoint (cs[i]'hi).verts (cs[j]'hj).verts) →
      (cs.foldl (fun a c => a ∪ c.verts) acc).card =
        acc.card + (cs.map fun c => c.verts.card).sum by
    intro cs hdisj
    simpa using h cs ∅ (fun _ _ => Finset.disjoint_empty_left _) hdisj
  intro cs
  induction cs with
  | nil => intro acc _ _; simp
  | cons c rest ih =>
    intro acc hacc hdisj
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hacc' : ∀ c' ∈ rest, Disjoint (acc ∪ c.verts) c'.verts := by
      intro c' hc'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
      refine Finset.disjoint_union_left.mpr ⟨hacc _ (List.mem_cons_of_mem c hc'), ?_⟩
      have hd := hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega)
      simpa using hd
    have hdisj' : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
        Disjoint (rest[i]'hi).verts (rest[j]'hj).verts := by
      intro i j hi hj hne
      have hd := hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      simpa using hd
    rw [ih (acc ∪ c.verts) hacc' hdisj',
      Finset.card_union_of_disjoint (hacc c List.mem_cons_self), add_assoc]

/-- Every valid blossom tree has odd vertex cardinality (`≥ 1`, and `≥ 3` for a `node`). -/
theorem odd_card_verts {N : ℕ} :
    ∀ {B : BlossomTree N}, B.Valid → Odd B.verts.card := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf v => intro _; simp
  | hnode cs es z ih =>
    intro hval
    unfold Valid at hval
    rcases hval with ⟨hodd_len, _, _, _, hcs, hdisj, _⟩
    rw [verts_node, card_foldl_union_of_disjoint cs hdisj]
    have hall : ∀ c ∈ cs, Odd c.verts.card := fun c hc => ih c hc (hcs c hc)
    have hpar : ∀ l : List (BlossomTree N), (∀ c ∈ l, Odd c.verts.card) →
        (l.map fun c => c.verts.card).sum % 2 = l.length % 2 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c rest ih_l =>
        intro hall_l
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        obtain ⟨a, ha⟩ := hall_l c List.mem_cons_self
        have hr := ih_l (fun x hx => hall_l x (List.mem_cons_of_mem c hx))
        omega
    have hp := hpar cs hall
    obtain ⟨q, hq⟩ := hodd_len
    exact ⟨(cs.map fun c => c.verts.card).sum / 2, by omega⟩

/-- Every valid `node` has at least `3` vertices. -/
theorem three_le_card_verts_node {N : ℕ} {cs : List (BlossomTree N)}
    {es : List (Fin N × Fin N)} {z : ℝ} (hval : (BlossomTree.node cs es z).Valid) :
    3 ≤ (BlossomTree.node cs es z).verts.card := by
  unfold Valid at hval
  rcases hval with ⟨_, hlen3, _, _, hcs, hdisj, _⟩
  rw [verts_node, card_foldl_union_of_disjoint cs hdisj]
  have h1 : ∀ c ∈ cs, 1 ≤ c.verts.card := fun c hc => by
    obtain ⟨q, hq⟩ := odd_card_verts (hcs c hc); omega
  have hsum_fn : ∀ l : List (BlossomTree N), (∀ c ∈ l, 1 ≤ c.verts.card) →
      l.length ≤ (l.map fun c => c.verts.card).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons c rest ih =>
      intro hall
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hc := hall c List.mem_cons_self
      have hr := ih (fun x hx => hall x (List.mem_cons_of_mem c hx))
      omega
  have hsum := hsum_fn cs h1
  omega

/-- The height of any valid blossom tree is strictly less than its vertex cardinality. -/
theorem height_lt_card_verts {N : ℕ} :
    ∀ {B : BlossomTree N}, B.Valid → B.height < B.verts.card := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf v => intro _; simp [height]
  | hnode cs es z ih =>
    intro hval
    unfold Valid at hval
    rcases hval with ⟨_, hlen3, _, _, hcs, hdisj, _⟩
    rw [height_node, verts_node, card_foldl_union_of_disjoint cs hdisj]
    have h1 : ∀ c ∈ cs, 1 ≤ c.verts.card := fun c hc => by
      obtain ⟨q, hq⟩ := odd_card_verts (hcs c hc); omega
    have hlt : ∀ c ∈ cs, c.height < c.verts.card := fun c hc => ih c hc (hcs c hc)
    have hbound : ∀ (l : List (BlossomTree N)) (acc : ℕ) (B_sum : ℕ),
        (∀ c ∈ l, c.height < B_sum) → acc < B_sum →
        l.foldl (fun a c => max a c.height) acc < B_sum := by
      intro l
      induction l with
      | nil => intro acc _ _ ha; exact ha
      | cons c rest ih_l =>
        intro acc B_sum hc ha
        simp only [List.foldl_cons]
        exact ih_l (max acc c.height) B_sum
          (fun x hx => hc x (List.mem_cons_of_mem c hx))
          (max_lt ha (hc c List.mem_cons_self))
    have hsum_ge : ∀ c ∈ cs, c.verts.card + 2 ≤ (cs.map fun x => x.verts.card).sum := by
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
      have hsplit : ∀ (l : List (BlossomTree N)) (k : ℕ) (hk : k < l.length),
          (∀ x ∈ l, 1 ≤ x.verts.card) →
          (l[k]'hk).verts.card + (l.length - 1) ≤ (l.map fun x => x.verts.card).sum := by
        intro l
        induction l with
        | nil => intro _ hk; simp at hk
        | cons x rest ih_s =>
          intro k hk hall
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hrest_ge : rest.length ≤ (rest.map fun y => y.verts.card).sum := by
              clear ih_s hk
              induction rest with
              | nil => simp
              | cons y r ihr =>
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                have hy := hall y (List.mem_cons_of_mem x List.mem_cons_self)
                have hr := ihr (fun z hz => hall z (by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hz')))
                omega
            omega
          | succ k' =>
            simp only [List.getElem_cons_succ]
            have hx := hall x List.mem_cons_self
            have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
            have hr := ih_s k' hk' (fun y hy => hall y (List.mem_cons_of_mem x hy))
            omega
      have := hsplit cs idx hidx h1
      omega
    have hsum_pos : 2 ≤ (cs.map fun x => x.verts.card).sum := by
      have := hsum_ge (cs[0]'(by omega)) (List.getElem_mem _); omega
    have hlt_all : ∀ c ∈ cs, c.height < (cs.map fun x => x.verts.card).sum - 1 := by
      intro c hc
      have h1' := hlt c hc
      have h2' := hsum_ge c hc
      omega
    have hfin := hbound cs 0 ((cs.map fun x => x.verts.card).sum - 1) hlt_all (by omega)
    omega

/-- The number of nontrivial `node` subtrees in a valid blossom tree is at most
`B.verts.card / 2`. -/
theorem countNodes_le {N : ℕ} :
    ∀ {B : BlossomTree N}, B.Valid → B.countNodes ≤ B.verts.card / 2 := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf _ => intro _; simp [countNodes]
  | hnode cs es z ih =>
    intro hval
    unfold Valid at hval
    rcases hval with ⟨_, hlen3, _, _, hcs, hdisj, _⟩
    rw [countNodes_node, verts_node, card_foldl_union_of_disjoint cs hdisj]
    have hchild : ∀ c ∈ cs, 2 * c.countNodes + 1 ≤ c.verts.card := fun c hc => by
      have h1 := ih c hc (hcs c hc)
      obtain ⟨q, hq⟩ := odd_card_verts (hcs c hc)
      omega
    have hsum_fn : ∀ l : List (BlossomTree N),
        (∀ c ∈ l, 2 * c.countNodes + 1 ≤ c.verts.card) →
        2 * (l.map countNodes).sum + l.length ≤ (l.map fun c => c.verts.card).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c rest ihr =>
        intro hall
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hc := hall c List.mem_cons_self
        have hr := ihr (fun x hx => hall x (List.mem_cons_of_mem c hx))
        omega
    have hsum := hsum_fn cs hchild
    omega

/-- Every entry `(S, z)` in `B.oddDuals` for a valid blossom tree satisfies `Odd S.card`,
`3 ≤ S.card`, and `0 ≤ z`. -/
theorem oddDuals_valid {N : ℕ} :
    ∀ {B : BlossomTree N}, B.Valid →
      ∀ bz ∈ B.oddDuals, Odd bz.1.card ∧ 3 ≤ bz.1.card ∧ 0 ≤ bz.2 := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf v => intro _ _ h; simp at h
  | hnode cs es z ih =>
    intro hval bz hbz
    rw [oddDuals_node] at hbz
    rcases List.mem_cons.mp hbz with rfl | hrest
    · have hv := hval
      unfold Valid at hv
      exact ⟨odd_card_verts hval, three_le_card_verts_node hval, hv.2.2.2.1⟩
    · obtain ⟨c, hc, hbz_c⟩ := List.mem_flatMap.mp hrest
      unfold Valid at hval
      exact ih c hc (hval.2.2.2.2.1 c hc) bz hbz_c

/-- Internal matching invariant for a blossom tree: every sub-blossom recursively matches its
internal edges, and every odd-indexed cycle edge `es[2k+1]` matches the bases of consecutive
children `cs[2k+1]` and `cs[2k+2]`. -/
@[expose] def Matches {N : ℕ} (mate : Fin N → Option (Fin N)) (dflt : Fin N) :
    BlossomTree N → Prop
  | .leaf _ => True
  | .node cs es _ =>
    (∀ (c : BlossomTree N) (_ : c ∈ cs), Matches mate dflt c) ∧
    (∀ (i : ℕ) (hi : i < cs.length) (he : i < es.length), i % 2 = 1 →
      (es[i]'he).1 = (cs[i]'hi).base dflt ∧
      (es[i]'he).2 = (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).base dflt ∧
      mate (es[i]'he).1 = some (es[i]'he).2)
termination_by B => sizeOf B
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹_›
  simp_wf; omega

/-- Every leaf blossom satisfies `Matches`. -/
@[simp] theorem matches_leaf {N : ℕ} (mate : Fin N → Option (Fin N)) (dflt v : Fin N) :
    (BlossomTree.leaf v).Matches mate dflt := by
  unfold Matches; trivial

/-- Characterization of `Matches` on a `node` blossom. -/
theorem matches_node_iff {N : ℕ} {mate : Fin N → Option (Fin N)} {dflt : Fin N}
    {cs : List (BlossomTree N)} {es : List (Fin N × Fin N)} {z : ℝ} :
    (BlossomTree.node cs es z).Matches mate dflt ↔
      (∀ c ∈ cs, c.Matches mate dflt) ∧
      (∀ (i : ℕ) (hi : i < cs.length) (he : i < es.length), i % 2 = 1 →
        (es[i]'he).1 = (cs[i]'hi).base dflt ∧
        (es[i]'he).2 = (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).base dflt ∧
        mate (es[i]'he).1 = some (es[i]'he).2) := by
  conv_lhs => unfold Matches

/-- Every non-base vertex of a valid, internally-matched blossom tree is matched inside the
blossom. -/
theorem internal_matched_of_matches {N : ℕ} {mate : Fin N → Option (Fin N)} {dflt : Fin N}
    (hm : IsMatching mate) :
    ∀ {B : BlossomTree N}, B.Valid → B.Matches mate dflt →
      ∀ u ∈ B.verts, u ≠ B.base dflt → ∃ v ∈ B.verts, mate u = some v := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf w =>
    intro _ _ u hu hne
    simp only [verts, base, Finset.mem_singleton] at hu hne
    exact absurd hu hne
  | hnode cs es z ih =>
    intro hval hmat u hu hne
    unfold Valid at hval
    unfold Matches at hmat
    rcases hval with ⟨hodd, hlen3, helen, _, hcs, _, hed⟩
    rcases hmat with ⟨hmat_cs, hmat_odd⟩
    rw [mem_verts_node_iff] at hu
    obtain ⟨c, hc, huc⟩ := hu
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    by_cases hub : u = (cs[idx]'hidx).base dflt
    · have hidx0 : idx ≠ 0 := by
        intro h0
        apply hne
        cases hcs_eq : cs with
        | nil => simp [hcs_eq] at hlen3
        | cons c0 rest =>
          simp only [base]
          have : cs[idx]'hidx = c0 := by simp [h0, hcs_eq]
          rw [hub, this]
      rcases Nat.even_or_odd idx with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hprev_lt : idx - 1 < cs.length := by omega
        have hprev_e : idx - 1 < es.length := by omega
        have hprev_odd : (idx - 1) % 2 = 1 := by omega
        obtain ⟨ha, hb, hme⟩ := hmat_odd (idx - 1) hprev_lt hprev_e hprev_odd
        have hmod : (idx - 1 + 1) % cs.length = idx := by
          have : idx - 1 + 1 = idx := by omega
          rw [this, Nat.mod_eq_of_lt hidx]
        have hb' : (es[idx - 1]'hprev_e).2 = u := by
          rw [hb, hub]; congr 1; simp [hmod]
        have hma_mem : (es[idx - 1]'hprev_e).1 ∈ (BlossomTree.node cs es z).verts := by
          rw [mem_verts_node_iff]
          exact ⟨cs[idx - 1]'hprev_lt, List.getElem_mem _, (hed (idx - 1) hprev_lt hprev_e).1⟩
        exact ⟨(es[idx - 1]'hprev_e).1, hma_mem, hb' ▸ (hm _ _ hme).2⟩
      · have hidx_e : idx < es.length := by omega
        have hidx_odd : idx % 2 = 1 := by omega
        obtain ⟨ha, _, hme⟩ := hmat_odd idx hidx hidx_e hidx_odd
        have hmb_mem : (es[idx]'hidx_e).2 ∈ (BlossomTree.node cs es z).verts := by
          rw [mem_verts_node_iff]
          exact ⟨cs[(idx + 1) % cs.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _,
            (hed idx hidx hidx_e).2⟩
        exact ⟨(es[idx]'hidx_e).2, hmb_mem, (hub.trans ha.symm) ▸ hme⟩
    · obtain ⟨v, hv, hmv⟩ := ih (cs[idx]'hidx) (List.getElem_mem _)
        (hcs _ (List.getElem_mem _)) (hmat_cs _ (List.getElem_mem _)) u huc hub
      exact ⟨v, (mem_verts_node_iff cs es z v).mpr ⟨cs[idx]'hidx, List.getElem_mem _, hv⟩, hmv⟩

/-- Every odd-set dual entry `(S, z)` inside a valid, internally-matched blossom tree satisfies
the complementary-slackness fullness condition. -/
theorem oddDuals_full_of_matches {N : ℕ} {mate : Fin N → Option (Fin N)} {dflt : Fin N}
    (hm : IsMatching mate) :
    ∀ {B : BlossomTree N}, B.Valid → B.Matches mate dflt →
      ∀ bz ∈ B.oddDuals,
        ∃ b ∈ bz.1, ∀ u ∈ bz.1, u ≠ b → ∃ v ∈ bz.1, mate u = some v := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf v => intro _ _ _ h; simp at h
  | hnode cs es z ih =>
    intro hval hmat bz hbz
    rw [oddDuals_node] at hbz
    rcases List.mem_cons.mp hbz with rfl | hrest
    · exact ⟨(BlossomTree.node cs es z).base dflt, base_mem_verts hval,
        internal_matched_of_matches hm hval hmat⟩
    · obtain ⟨c, hc, hbz_c⟩ := List.mem_flatMap.mp hrest
      unfold Valid at hval
      unfold Matches at hmat
      exact ih c hc (hval.2.2.2.2.1 c hc) (hmat.1 c hc) bz hbz_c

/-- All cycle edges inside `B` are tight with respect to `(y, blossoms)`. -/
@[expose] def Tight {N : ℕ} (G : WeightedGraph N) (y : Fin N → ℝ)
    (blossoms : List (Finset (Fin N) × ℝ)) : BlossomTree N → Prop
  | .leaf _ => True
  | .node cs es _ =>
    (∀ (c : BlossomTree N) (_ : c ∈ cs), Tight G y blossoms c) ∧
    (∀ e ∈ es, G.w e.1 e.2 = edgeDual y blossoms e.1 e.2)
termination_by B => sizeOf B
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹_›
  simp_wf; omega

/-- Every leaf blossom satisfies `Tight`. -/
@[simp] theorem tight_leaf {N : ℕ} (G : WeightedGraph N) (y : Fin N → ℝ)
    (blossoms : List (Finset (Fin N) × ℝ)) (v : Fin N) :
    (BlossomTree.leaf v).Tight G y blossoms := by
  unfold Tight; trivial

/-- Characterization of `Tight` on a `node` blossom. -/
theorem tight_node_iff {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {blossoms : List (Finset (Fin N) × ℝ)} {cs : List (BlossomTree N)}
    {es : List (Fin N × Fin N)} {z : ℝ} :
    (BlossomTree.node cs es z).Tight G y blossoms ↔
      (∀ c ∈ cs, c.Tight G y blossoms) ∧
      (∀ e ∈ es, G.w e.1 e.2 = edgeDual y blossoms e.1 e.2) := by
  conv_lhs => unfold Tight

/-- `Matches` is unchanged when `mate` is unchanged on `B.verts`. -/
theorem matches_congr {N : ℕ} {m₁ m₂ : Fin N → Option (Fin N)} {dflt : Fin N} :
    ∀ {B : BlossomTree N}, B.Valid → (∀ u ∈ B.verts, m₁ u = m₂ u) →
      B.Matches m₁ dflt → B.Matches m₂ dflt := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf _ => intro _ _ _; unfold Matches; trivial
  | hnode cs es z ih =>
    intro hval heq hmat
    unfold Valid at hval
    unfold Matches at hmat ⊢
    refine ⟨fun c hc => ih c hc (hval.2.2.2.2.1 c hc) (fun u hu =>
        heq u ((mem_verts_node_iff cs es z u).mpr ⟨c, hc, hu⟩)) (hmat.1 c hc), ?_⟩
    intro i hi he hodd
    obtain ⟨ha, hb, hme⟩ := hmat.2 i hi he hodd
    refine ⟨ha, hb, ?_⟩
    have ha_mem : (es[i]'he).1 ∈ (BlossomTree.node cs es z).verts :=
      (mem_verts_node_iff cs es z _).mpr ⟨cs[i]'hi, List.getElem_mem _,
        (hval.2.2.2.2.2.2 i hi he).1⟩
    rw [← heq _ ha_mem]
    exact hme

/-- `Tight` is invariant under permuting the odd-set dual list. -/
theorem tight_perm {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {b₁ b₂ : List (Finset (Fin N) × ℝ)} (hp : b₁.Perm b₂) :
    ∀ {B : BlossomTree N}, B.Tight G y b₁ → B.Tight G y b₂ := by
  intro B
  induction B using BlossomTree.ind with
  | hleaf _ => intro _; unfold Tight; trivial
  | hnode cs es z ih =>
    intro ht
    unfold Tight at ht ⊢
    exact ⟨fun c hc => ih c hc (ht.1 c hc),
      fun e he => (ht.2 e he).trans (edgeDual_perm y hp e.1 e.2)⟩

end BlossomTree

end Papers.arxiv_2112_10199
