module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_12901.Defs

/-!
# Statement Discrepancies and Counterexamples for arXiv:2102.12901

Formalizes genuine-carrier counterexamples witnessing the statement discrepancies in Renan Maneli
Mezabarba, *Pointless proofs of the Menger and Rothberger games*
(`lattices.tex`, arXiv:2102.12901, dated 2021-02-25). Every
counterexample satisfies all standing and local hypotheses of the corresponding section in the
paper.

## Main declarations

- `Papers.arxiv_2102_12901.exists_sup_zero_ne_left`: counterexample on `Fin 3` (`a = 1`,
  `a_n = 2`) showing that replacing `{a_n}` by `{a ⊔ a_n}` does not force the `0`-th term to
  equal `a`.
- `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_fin_three`: counterexample on
  `Fin 3` (`p = 1`) showing that `Papers.arxiv_2102_12901.IsNiceLatticeTree` without strict
  monotonicity need not yield tail sets (`Papers.arxiv_2102_12901.IsTailSet`) at level `0`
  (finite level `B₁`).
- `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_int`: counterexample on the
  unbounded lattice `ℤ` (`p = 0`) showing that `Papers.arxiv_2102_12901.IsNiceLatticeTree` need
  not yield tail sets (`Papers.arxiv_2102_12901.IsTailSet`) when `∅` lacks a greatest lower
  bound.
- `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_cofinite_disjoint_child_nat`: counterexample
  on `Set ℕ` (`p = ⊤`) with infinite `Papers.arxiv_2102_12901.niceTreeLevel A 1` and a nonempty
  cofinite subset `B` disjoint from `Set.range (A [0])`, witnessing why the minimum-index step in
  the Tail-Set Lemma proof fails without strict monotonicity.
- `Papers.arxiv_2102_12901.exists_empty_finset_seq_counterexample_bool`: counterexample on `Bool`
  showing that the Section 2 finite-subset selection lemma requires each `F n` to be nonempty.
- `Papers.arxiv_2102_12901.exists_pawlikowski_s1_not_bounded_selection`: counterexample on
  `Fin 2 → Bool` showing that $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ does not imply the
  Section 3 bounded selection property for `f := fun _ ↦ 0` or
  `f := fun n ↦ if n = 0 then 1 else 0`.
- `Papers.arxiv_2102_12901.exists_punit_bounded_selection_not_s1`: counterexample on `PUnit`
  showing that the Section 3 bounded selection property holds on a subsingleton Pawlikowski lattice
  while $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ fails.
- `Papers.arxiv_2102_12901.exists_isPawlikowski_counterexamples_bounded_selection`: combined
  Pawlikowski-lattice counterexample witnessing both obstructions (`Fin 2 → Bool` for
  `f := fun _ ↦ 0`, and `PUnit` for `f := fun _ ↦ 1`) to the unguarded Section 3 bounded
  selection equivalence.

## Source correspondence

- `lattices.tex`:
  - Section 1, line 171 (starting-element join remark):
    `Papers.arxiv_2102_12901.exists_sup_zero_ne_left`.
  - Section 1, lines 178--180 & 192 (Tail-Set Lemma without strict monotonicity):
    `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_fin_three`,
    `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_int`,
    `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_cofinite_disjoint_child_nat`.
  - Section 2, lines 242--244 (finite-subset selection lemma):
    `Papers.arxiv_2102_12901.exists_empty_finset_seq_counterexample_bool`.
  - Section 3, lines 282--288 (bounded selection equivalence):
    `Papers.arxiv_2102_12901.exists_pawlikowski_s1_not_bounded_selection`,
    `Papers.arxiv_2102_12901.exists_punit_bounded_selection_not_s1`,
    `Papers.arxiv_2102_12901.exists_isPawlikowski_counterexamples_bounded_selection`.

## Formalization notes

- All four items in this module document statement discrepancies in `arXiv:2102.12901` and supply
  concrete Lean counterexamples verifying the sharp repaired hypotheses used in the main
  formalization.
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

/-! ### Section 1: starting-element replacement and Tail-Set Lemma -/

section SectionOneErrata

/-- Counterexample on `Fin 3` (`p = 2`, `a = 1`, `f _ = 2`) to the starting-element replacement
remark in Section 1 (`lattices.tex`, line 171): joining `a` with each `f n` preserves membership in
`Order.supCovers p`, yet `(fun n ↦ a ⊔ f n) 0 = 2 ≠ 1 = a`, so `a` must be prepended rather than
solely joined. -/
theorem exists_sup_zero_ne_left :
    ∃ (p a : Fin 3) (f : ℕ → Fin 3),
      a < p ∧ Monotone f ∧ Set.range f ∈ supCovers p ∧
        Set.range (fun n ↦ a ⊔ f n) ∈ supCovers p ∧ a ⊔ f 0 ≠ a := by
  refine ⟨2, 1, fun _ ↦ 2, by decide, monotone_const, ?_, ?_, by decide⟩
  · rw [Set.range_const]
    exact singleton_mem_supCovers (2 : Fin 3)
  · have hsup : (1 : Fin 3) ⊔ 2 = 2 := by decide
    simp only [hsup, Set.range_const]
    exact singleton_mem_supCovers (2 : Fin 3)

/-- Counterexample on `Fin 3` (`p = 1`) showing that relaxing strict monotonicity to monotonicity in
`Papers.arxiv_2102_12901.IsNiceLatticeTree` breaks the Tail-Set Lemma even at level `0`: the
constant nice tree `A _ _ = 1` has `Papers.arxiv_2102_12901.niceTreeLevel A 0 = {1}` finite, so
`∅` is cofinite in it with `IsGLB ∅ 2` and `¬ (2 ≤ 1)`, violating
`Papers.arxiv_2102_12901.IsTailSet`. -/
theorem exists_isNiceLatticeTree_not_isTailSet_fin_three :
    ∃ A : List ℕ → ℕ → Fin 3,
      IsNiceLatticeTree (1 : Fin 3) A ∧ ¬ IsTailSet (1 : Fin 3) (niceTreeLevel A 0) := by
  refine ⟨fun _ _ ↦ 1, isNiceLatticeTree_iff.mpr ⟨fun _ ↦ monotone_const, fun _ ↦ ?_,
      fun _ _ ↦ rfl⟩, fun htail ↦ ?_⟩
  · rw [Set.range_const]
    exact singleton_mem_supCovers (1 : Fin 3)
  · rw [niceTreeLevel_zero, Set.range_const] at htail
    have hglb : IsGLB (∅ : Set (Fin 3)) 2 := isGLB_empty_iff.mpr fun x ↦ by
      fin_cases x <;> decide
    have hmem : (2 : Fin 3) ∈ {b : Fin 3 | ∃ B ⊆ ({1} : Set (Fin 3)),
        (({1} : Set (Fin 3)) \ B).Finite ∧ IsGLB B b} :=
      ⟨∅, Set.empty_subset _, by simp, hglb⟩
    have hle : (2 : Fin 3) ≤ 1 := le_of_mem_supCovers htail.tailInfs_mem_supCovers hmem
    exact absurd hle (by decide)

/-- Counterexample on the unbounded linear lattice `ℤ` (`p = 0`) showing that
`Papers.arxiv_2102_12901.IsNiceLatticeTree` without strict monotonicity need not yield tail sets
(`Papers.arxiv_2102_12901.IsTailSet`) at level `0`: `ℤ` is a lattice with enough meet-primes, yet
the constant nice tree `A _ _ = 0` has `∅` cofinite in
`Papers.arxiv_2102_12901.niceTreeLevel A 0 = {0}`, and `∅` admits no greatest lower bound in
`ℤ`. -/
theorem exists_isNiceLatticeTree_not_isTailSet_int :
    ∃ A : List ℕ → ℕ → ℤ,
      IsNiceLatticeTree (0 : ℤ) A ∧ ¬ IsTailSet (0 : ℤ) (niceTreeLevel A 0) := by
  refine ⟨fun _ _ ↦ 0, isNiceLatticeTree_iff.mpr ⟨fun _ ↦ monotone_const, fun _ ↦ ?_,
      fun _ _ ↦ rfl⟩, fun htail ↦ ?_⟩
  · rw [Set.range_const]
    exact singleton_mem_supCovers (0 : ℤ)
  · rw [niceTreeLevel_zero, Set.range_const] at htail
    obtain ⟨b, hb⟩ := htail.exists_isGLB (Set.empty_subset _) (by simp)
    have hlt : b + 1 ≤ b := hb.2 fun _ hx ↦ hx.elim
    omega

private def natChildTreeRev : List ℕ → ℕ → Set ℕ
  | [], m => Set.Iic m
  | m :: r, 0 => natChildTreeRev r m
  | _ :: _, _ + 1 => Set.univ

private lemma natChildTreeRev_monotone (r : List ℕ) : Monotone (natChildTreeRev r) := by
  cases r with
  | nil => exact fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr hmn
  | cons m r =>
    intro a b hab
    cases b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact Set.Subset.rfl
    | succ b => exact Set.subset_univ _

private lemma natChildTreeRev_range_mem_supCovers (r : List ℕ) :
    Set.range (natChildTreeRev r) ∈ supCovers (⊤ : Set ℕ) := by
  cases r with
  | nil =>
    refine mem_supCovers_iff.mpr ⟨fun _ ⟨m, hm⟩ ↦ hm ▸ Set.subset_univ _, fun U hU x _ ↦ ?_⟩
    exact hU ⟨x, rfl⟩ (Set.mem_Iic.mpr le_rfl)
  | cons m r =>
    exact mem_supCovers_iff.mpr ⟨fun _ _ ↦ Set.subset_univ _, fun U hU ↦ hU ⟨1, rfl⟩⟩

/-- Counterexample on `Set ℕ` (`p = ⊤`) to the minimum-index proof step in the Tail-Set Lemma
(`lattices.tex`, line 192) when strict monotonicity is omitted: defining `A [] m = Set.Iic m`,
`A (s ++ [m]) 0 = A s m`, and `A (s ++ [m]) (k + 1) = Set.univ` gives
`Papers.arxiv_2102_12901.IsNiceLatticeTree ⊤ A` with `Papers.arxiv_2102_12901.niceTreeLevel A 1`
infinite and `B := Papers.arxiv_2102_12901.niceTreeLevel A 1 \ {{0}, Set.univ}` nonempty and
cofinite in `Papers.arxiv_2102_12901.niceTreeLevel A 1`, yet `B ∩ Set.range (A [0]) = ∅`, so
`min {n | A [0] n ∈ B}` does not exist. -/
theorem exists_isNiceLatticeTree_cofinite_disjoint_child_nat :
    ∃ (A : List ℕ → ℕ → Set ℕ) (B : Set (Set ℕ)),
      IsNiceLatticeTree (⊤ : Set ℕ) A ∧
        (niceTreeLevel A 1).Infinite ∧
        B ⊆ niceTreeLevel A 1 ∧
        B.Nonempty ∧
        (niceTreeLevel A 1 \ B).Finite ∧
        B ∩ Set.range (A [0]) = ∅ := by
  let A : List ℕ → ℕ → Set ℕ := fun s k ↦ natChildTreeRev s.reverse k
  let B : Set (Set ℕ) := niceTreeLevel A 1 \ {{0}, Set.univ}
  refine ⟨A, B, ?_, ?_, Set.sdiff_subset, ?_, ?_, ?_⟩
  · refine isNiceLatticeTree_iff.mpr ⟨fun s ↦ natChildTreeRev_monotone s.reverse,
      fun s ↦ natChildTreeRev_range_mem_supCovers s.reverse, fun s m ↦ ?_⟩
    dsimp only [A]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl
  · have hsub : Set.range Set.Iic ⊆ niceTreeLevel A 1 := by
      rintro _ ⟨m, rfl⟩
      exact mem_niceTreeLevel_iff.mpr ⟨[m], rfl, 0, rfl⟩
    have hinj : Function.Injective (Set.Iic : ℕ → Set ℕ) := fun m n h ↦
      le_antisymm (Set.Iic_subset_Iic.mp h.le) (Set.Iic_subset_Iic.mp h.ge)
    exact (Set.infinite_range_of_injective hinj).mono hsub
  · refine ⟨Set.Iic 1, mem_niceTreeLevel_iff.mpr ⟨[1], rfl, 0, rfl⟩, ?_⟩
    rintro (h0 | huniv)
    · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h0 ▸ Set.mem_Iic.mpr (by decide)
      simp at h1
    · have h2 : (2 : ℕ) ∈ Set.Iic 1 := huniv.symm ▸ Set.mem_univ 2
      simp at h2
  · have hsub : niceTreeLevel A 1 \ B ⊆ ({{0}, Set.univ} : Set (Set ℕ)) := fun S hS ↦
      by_contra fun hnot ↦ hS.2 ⟨hS.1, hnot⟩
    exact ((Set.finite_singleton (Set.univ : Set ℕ)).insert ({0} : Set ℕ)).subset hsub
  · ext S
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hSB k hk
    cases k with
    | zero =>
      have h0 : A [0] 0 = ({0} : Set ℕ) := by
        change Set.Iic (0 : ℕ) = {0}
        ext x
        simp
      exact hSB.2 (Or.inl (hk ▸ h0))
    | succ k =>
      have huniv : A [0] (k + 1) = Set.univ := rfl
      exact hSB.2 (Or.inr (hk ▸ huniv))

end SectionOneErrata

/-! ### Section 2: finite-subset selection lemma -/

section SectionTwoErrata

/-- Counterexample on `Bool` showing that the Section 2 finite-subset selection lemma
(`lattices.tex`, lines 242--244) requires every finite set `F n` to be nonempty: `Bool` is a
nontrivial bounded lattice satisfying `Order.HasEnoughInfPrimes`, `Order.IsSupMeetDistrib`, and
`S₁(Order.supCovers ⊤, Order.supCovers ⊤)`, and `F 0 = ∅`, `F (n + 1) = {true}` meets
`¬ (F n).sup id ≤ p` for infinitely many `n` whenever `p ≠ ⊤`, yet admits no selector
`f n ∈ F n`. -/
theorem exists_empty_finset_seq_counterexample_bool :
    Nontrivial Bool ∧ HasEnoughInfPrimes Bool ∧ IsSupMeetDistrib Bool ∧
      Topology.HasSingleSelection (supCovers (⊤ : Bool)) (supCovers (⊤ : Bool)) ∧
      ∃ F : ℕ → Finset Bool,
        (∀ p : Bool, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite) ∧
        ¬ ∃ f : ℕ → Bool, (∀ n, f n ∈ F n) ∧ Set.range f ∈ supCovers (⊤ : Bool) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Topology.hasSingleSelection_iff]
    intro U hU
    have htrue : ∀ n, true ∈ U n := fun n ↦ by
      by_contra hnot
      have hub : false ∈ upperBounds (U n) := fun x hx ↦ by
        cases x
        · exact le_rfl
        · exact False.elim (hnot hx)
      have hle : (⊤ : Bool) ≤ false := (mem_supCovers_iff.mp (hU n)).2 hub
      exact absurd hle (by decide)
    refine ⟨fun _ ↦ true, htrue, ?_⟩
    rw [Set.range_const]
    exact singleton_mem_supCovers (⊤ : Bool)
  · let F : ℕ → Finset Bool
      | 0 => ∅
      | _ + 1 => {true}
    refine ⟨F, fun p hp ↦ ?_, ?_⟩
    · have hp_false : p = false := by cases p <;> simp_all
      subst hp_false
      have hsub : Set.range Nat.succ ⊆ {n : ℕ | ¬ (F n).sup id ≤ false} := by
        rintro _ ⟨n, rfl⟩
        simp [F]
      exact (Set.infinite_range_of_injective Nat.succ_injective).mono hsub
    · rintro ⟨f, hf, _⟩
      exact Finset.notMem_empty (f 0) (hf 0)

end SectionTwoErrata

/-! ### Section 3: bounded selection equivalence -/

section SectionThreeErrata

private lemma exists_mem_apply_eq_true_of_supCovers_top {U : Set (Fin 2 → Bool)}
    (hU : U ∈ supCovers (⊤ : Fin 2 → Bool)) (i : Fin 2) : ∃ a ∈ U, a i = true := by
  by_contra hnot
  push Not at hnot
  have hub : (fun j : Fin 2 ↦ decide (j ≠ i)) ∈ upperBounds U := fun a ha j ↦ by
    by_cases hji : j = i
    · subst hji
      have hfa : a j = false := Bool.eq_false_iff.mpr (hnot a ha)
      simp [hfa]
    · simp [hji]
  have hle : (⊤ : Fin 2 → Bool) ≤ fun j : Fin 2 ↦ decide (j ≠ i) :=
    (mem_supCovers_iff.mp hU).2 hub
  have hi : true ≤ (false : Bool) := by simpa using hle i
  exact absurd hi (by decide)

/-- Counterexample on `Fin 2 → Bool` showing that in the Section 3 bounded selection equivalence
(`lattices.tex`, lines 282--288), implication `(1) → (2)` requires `f` to be nonzero infinitely
often (or everywhere positive): `Fin 2 → Bool` is a nontrivial bounded lattice with
`Order.HasEnoughInfPrimes`, `Order.IsSupMeetDistrib`, and
`S₁(Order.supCovers ⊤, Order.supCovers ⊤)`, yet bounded selection fails for `f := fun _ ↦ 0` and
for `f := fun n ↦ if n = 0 then 1 else 0`. -/
theorem exists_pawlikowski_s1_not_bounded_selection :
    Nontrivial (Fin 2 → Bool) ∧
      HasEnoughInfPrimes (Fin 2 → Bool) ∧
      IsSupMeetDistrib (Fin 2 → Bool) ∧
      Topology.HasSingleSelection
        (supCovers (⊤ : Fin 2 → Bool)) (supCovers (⊤ : Fin 2 → Bool)) ∧
      ∀ f : ℕ → ℕ, f 0 ≤ 1 ∧ (∀ n, f (n + 1) = 0) →
        ∃ A : ℕ → Set (Fin 2 → Bool), (∀ n, A n ∈ supCovers (⊤ : Fin 2 → Bool)) ∧
          ¬ ∃ B : ℕ → Finset (Fin 2 → Bool),
            (∀ n, (B n : Set (Fin 2 → Bool)) ⊆ A n ∧ (B n).card < f n + 1) ∧
            (⋃ n, (B n : Set (Fin 2 → Bool))) ∈ supCovers (⊤ : Fin 2 → Bool) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, fun f hf ↦ ?_⟩
  · rw [Topology.hasSingleSelection_iff]
    intro U hU
    choose a0 ha0_mem ha0_eq using exists_mem_apply_eq_true_of_supCovers_top (hU 0) 0
    choose a1 ha1_mem ha1_eq using exists_mem_apply_eq_true_of_supCovers_top (hU 1) 1
    choose arest harest_mem _ using fun n ↦
      exists_mem_apply_eq_true_of_supCovers_top (hU (n + 2)) 0
    let u : ℕ → Fin 2 → Bool
      | 0 => a0
      | 1 => a1
      | n + 2 => arest n
    refine ⟨u, fun n ↦ ?_, mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun v hv i ↦ ?_⟩⟩
    · cases n with
      | zero => exact ha0_mem
      | succ n =>
        cases n with
        | zero => exact ha1_mem
        | succ n => exact harest_mem n
    · fin_cases i
      · have hle : a0 0 ≤ v 0 := hv ⟨0, rfl⟩ 0
        simpa [ha0_eq] using hle
      · have hle : a1 1 ≤ v 1 := hv ⟨1, rfl⟩ 1
        simpa [ha1_eq] using hle
  · let e0 : Fin 2 → Bool := fun i ↦ decide (i = 0)
    let e1 : Fin 2 → Bool := fun i ↦ decide (i = 1)
    let A : ℕ → Set (Fin 2 → Bool) := fun _ ↦ {e0, e1}
    refine ⟨A, fun _ ↦ mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun v hv i ↦ ?_⟩, ?_⟩
    · fin_cases i
      · have hle : e0 0 ≤ v 0 := hv (Or.inl rfl) 0
        simpa [e0] using hle
      · have hle : e1 1 ≤ v 1 := hv (Or.inr rfl) 1
        simpa [e1] using hle
    · rintro ⟨B, hB, hcov⟩
      have hB_succ : ∀ n, B (n + 1) = ∅ := fun n ↦ by
        have hlt : (B (n + 1)).card < 1 := by simpa [hf.2 n] using (hB (n + 1)).2
        exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      have hun : (⋃ n, (B n : Set (Fin 2 → Bool))) = (B 0 : Set (Fin 2 → Bool)) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_coe]
        refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ⟨0, hx⟩⟩
        cases n with
        | zero => exact hn
        | succ n =>
          rw [hB_succ n] at hn
          exact False.elim (Finset.notMem_empty x hn)
      rw [hun] at hcov
      have hcard0 : (B 0).card ≤ 1 :=
        Nat.lt_succ_iff.mp ((hB 0).2.trans_le (Nat.add_le_add_right hf.1 1))
      have hnot_both : e0 ∉ B 0 ∨ e1 ∉ B 0 := by
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        have hsub : ({e0, e1} : Finset (Fin 2 → Bool)) ⊆ B 0 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        have hne : e0 ≠ e1 := fun heq ↦ by
          have h0 := congrFun heq 0
          simp [e0, e1] at h0
        have h2 : 2 ≤ (B 0).card := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        omega
      rcases hnot_both with h0not | h1not
      · have hub : e1 ∈ upperBounds (B 0 : Set (Fin 2 → Bool)) := fun x hx ↦ by
          have hxA : x ∈ ({e0, e1} : Set (Fin 2 → Bool)) := (hB 0).1 hx
          rcases hxA with rfl | rfl
          · exact False.elim (h0not hx)
          · exact le_rfl
        have hle : (⊤ : Fin 2 → Bool) ≤ e1 := (mem_supCovers_iff.mp hcov).2 hub
        have h0 : true ≤ (false : Bool) := by simpa [e1] using hle 0
        exact absurd h0 (by decide)
      · have hub : e0 ∈ upperBounds (B 0 : Set (Fin 2 → Bool)) := fun x hx ↦ by
          have hxA : x ∈ ({e0, e1} : Set (Fin 2 → Bool)) := (hB 0).1 hx
          rcases hxA with rfl | rfl
          · exact le_rfl
          · exact False.elim (h1not hx)
        have hle : (⊤ : Fin 2 → Bool) ≤ e0 := (mem_supCovers_iff.mp hcov).2 hub
        have h1 : true ≤ (false : Bool) := by simpa [e0] using hle 1
        exact absurd h1 (by decide)

/-- Counterexample on `PUnit` showing that nontriviality (`Nontrivial P`) is required for
implication `(2) → (1)` in the Section 3 bounded selection equivalence (`lattices.tex`,
lines 282--288): `PUnit` is a subsingleton Pawlikowski lattice satisfying the bounded selection
property for every `f : ℕ → ℕ` (in particular `f := fun _ ↦ 1`), while
`S₁(Order.supCovers ⊤, Order.supCovers ⊤)` fails because `∅ ∈ Order.supCovers ⊤`. -/
theorem exists_punit_bounded_selection_not_s1 :
    Subsingleton (PUnit : Type) ∧
      HasEnoughInfPrimes (PUnit : Type) ∧
      IsSupMeetDistrib (PUnit : Type) ∧
      (∀ (f : ℕ → ℕ) (A : ℕ → Set (PUnit : Type)),
        (∀ n, A n ∈ supCovers (⊤ : (PUnit : Type))) →
        ∃ B : ℕ → Finset (PUnit : Type),
          (∀ n, (B n : Set (PUnit : Type)) ⊆ A n ∧ (B n).card < f n + 1) ∧
          (⋃ n, (B n : Set (PUnit : Type))) ∈ supCovers (⊤ : (PUnit : Type))) ∧
      ¬ Topology.HasSingleSelection
          (supCovers (⊤ : (PUnit : Type))) (supCovers (⊤ : (PUnit : Type))) := by
  have hemp : (∅ : Set (PUnit : Type)) ∈ supCovers (⊤ : (PUnit : Type)) :=
    mem_supCovers_iff.mpr ⟨fun _ h ↦ h.elim, fun u _ ↦ le_of_eq (Subsingleton.elim _ u)⟩
  refine ⟨inferInstance, inferInstance, inferInstance, fun f _ _ ↦ ?_, fun hsel ↦ ?_⟩
  · refine ⟨fun _ ↦ ∅, fun n ↦ ⟨by simp, Nat.succ_pos (f n)⟩, ?_⟩
    simpa only [Finset.coe_empty, Set.iUnion_empty] using hemp
  · obtain ⟨u, hu, _⟩ := (Topology.hasSingleSelection_iff.mp hsel) (fun _ ↦ ∅) (fun _ ↦ hemp)
    exact hu 0

/-- Combined Pawlikowski-lattice counterexample witnessing both obstructions to the unguarded
Section 3 bounded selection equivalence (`lattices.tex`, lines 282--288): `Fin 2 → Bool` is a
Pawlikowski lattice satisfying $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ where bounded
selection fails for `f := fun _ ↦ 0`, while `PUnit` is a Pawlikowski lattice satisfying bounded
selection for `f := fun _ ↦ 1` where $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ fails. -/
theorem exists_isPawlikowski_counterexamples_bounded_selection :
    (∃ (P : Type) (_ : Lattice P) (_ : BoundedOrder P),
      IsPawlikowski P ∧
        Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) ∧
        ¬ ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
          ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < (0 : ℕ) + 1) ∧
            (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P)) ∧
    (∃ (P : Type) (_ : Lattice P) (_ : BoundedOrder P),
      IsPawlikowski P ∧
        (∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
          ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < (1 : ℕ) + 1) ∧
            (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P)) ∧
        ¬ Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P))) := by
  obtain ⟨_, _, _, hs1, hnot⟩ := exists_pawlikowski_s1_not_bounded_selection
  obtain ⟨A, hA, hnoB⟩ := hnot (fun _ ↦ 0) ⟨Nat.zero_le 1, fun _ ↦ rfl⟩
  obtain ⟨_, _, _, hbsel, hns1⟩ := exists_punit_bounded_selection_not_s1
  refine ⟨⟨Fin 2 → Bool, inferInstance, inferInstance, isPawlikowski_of_boundedOrder, hs1,
    fun h ↦ hnoB (h A hA)⟩, ?_⟩
  exact ⟨(PUnit : Type), inferInstance, inferInstance, isPawlikowski_of_boundedOrder,
    hbsel (fun _ ↦ 1), hns1⟩

end SectionThreeErrata

end Papers.arxiv_2102_12901
