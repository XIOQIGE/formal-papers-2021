module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.Defs

/-!
# Twin Events and Combinatorial Fiber Counting

Defines position-set families `DisjointKFamily` and the twin event `twinEvent` for fixed
$k$-element position subsets $A_1, \dots, A_r \subseteq [n]$, and proves the exact fiber-counting
identities used in Section 2 (``) of Dudek, Grytczuk, and Ruciński
(*Tight multiple twins in permutations*, `arXiv:2105.02591`):

1. **Position-set families and `twinEvent`**: `DisjointKFamily`, `finsetOrderEmb`, `twinEvent`,
   and equivalence with `HasRTwins`.
2. **Ordered $s$-partitions**: counting tuples $(B_1, \dots, B_s)$ of pairwise disjoint
   $k$-element subsets partitioning an $(s k)$-element set as $(s k)! / (k!)^s$.
3. **Fiber similarity count**: counting permutations agreeing with a fixed injective map outside
   $U = \bigsqcup_{j < s} A_j$ that make each $A_j$ similar to a fixed reference sequence
   outside $U$.

## Main declarations

- `DisjointKFamily`, `finsetOrderEmb`, `twinEvent`, `hasRTwins_of_mem_twinEvent`,
  `mem_twinEvent_of_emb`
- `card_ordered_partitions`, `card_fiber_similar_prefix`

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 2 (``),
  definition of $\mathcal{E}(A_1, \dots, A_r)$ and the fiber count $N(A_j^{(i)})$ in the proof
  of Lemma `2.1` (``).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2105_02591

/-! ### 1. Position-Set Families and Twin Events -/

section TwinEventDefs

/-- A family of `r` pairwise disjoint `k`-element subsets of `Fin n`. -/
structure DisjointKFamily (n r k : ℕ) where
  /-- The `j`-th position subset of `Fin n`. -/
  sets : Fin r → Finset (Fin n)
  /-- Each subset has cardinality `k`. -/
  card_eq : ∀ j : Fin r, #(sets j) = k
  /-- Distinct subsets in the family are pairwise disjoint. -/
  pairwise_disjoint : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (sets j₁) (sets j₂)

/-- The canonical increasing order-embedding `Fin k ↪o Fin n` enumerating a `k`-element finset
`S ⊆ Fin n`. -/
noncomputable def finsetOrderEmb {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) : Fin k ↪o Fin n :=
  (S.orderIsoOfFin hS).toOrderEmbedding.trans (OrderEmbedding.subtype _)

/-- Pointwise evaluation of `finsetOrderEmb`. -/
theorem finsetOrderEmb_apply {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) (i : Fin k) :
    finsetOrderEmb S hS i = (S.orderIsoOfFin hS i : Fin n) :=
  rfl

/-- Pointwise image of `finsetOrderEmb` lies in `S`. -/
theorem finsetOrderEmb_mem {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) (i : Fin k) :
    finsetOrderEmb S hS i ∈ S :=
  (S.orderIsoOfFin hS i).2

/-- Range of `finsetOrderEmb` equals `(S : Set (Fin n))`. -/
theorem range_finsetOrderEmb {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) :
    Set.range (finsetOrderEmb S hS) = (S : Set (Fin n)) := by
  ext x
  simp only [finsetOrderEmb_apply, Set.mem_range, Finset.mem_coe]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩; exact (S.orderIsoOfFin hS i).2
  · refine ⟨(S.orderIsoOfFin hS).symm ⟨x, hx⟩, ?_⟩
    simp

/-- The event $\mathcal{E}(A_1, \dots, A_r)$ in `Equiv.Perm (Fin n)` that `π` spans $r$-twins on
the pairwise disjoint $k$-element subsets `A.sets 0, ..., A.sets (r - 1)`. -/
def twinEvent {n r k : ℕ} (A : DisjointKFamily n r k) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) |
    ∀ j₁ j₂ : Fin r,
      Similar (fun i : Fin k ↦ π (finsetOrderEmb (A.sets j₁) (A.card_eq j₁) i))
        (fun i : Fin k ↦ π (finsetOrderEmb (A.sets j₂) (A.card_eq j₂) i))}

/-- Membership characterization for `twinEvent`. -/
theorem mem_twinEvent_iff {n r k : ℕ} {A : DisjointKFamily n r k}
    {π : Equiv.Perm (Fin n)} :
    π ∈ twinEvent A ↔
      ∀ j₁ j₂ : Fin r,
        Similar (fun i : Fin k ↦ π (finsetOrderEmb (A.sets j₁) (A.card_eq j₁) i))
          (fun i : Fin k ↦ π (finsetOrderEmb (A.sets j₂) (A.card_eq j₂) i)) :=
  Iff.rfl

/-- If `π ∈ twinEvent A`, then `π` contains $r$-twins of length `k`. -/
theorem hasRTwins_of_mem_twinEvent {n r k : ℕ} {A : DisjointKFamily n r k}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ twinEvent A) :
    HasRTwins π r k := by
  refine ⟨fun j ↦ finsetOrderEmb (A.sets j) (A.card_eq j), fun j₁ j₂ hne ↦ ?_, hπ⟩
  rw [range_finsetOrderEmb, range_finsetOrderEmb, Finset.disjoint_coe]
  exact A.pairwise_disjoint j₁ j₂ hne

/-- Conversely, if `π` has $r$-twins witnessed by embeddings `emb`, then `π` belongs to the
corresponding `twinEvent`. -/
theorem mem_twinEvent_of_emb {n r k : ℕ} {π : Equiv.Perm (Fin n)}
    (emb : Fin r → (Fin k ↪o Fin n))
    (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (Set.range (emb j₁)) (Set.range (emb j₂)))
    (hsim : ∀ j₁ j₂ : Fin r, Similar (π ∘ emb j₁) (π ∘ emb j₂)) :
    ∃ A : DisjointKFamily n r k, π ∈ twinEvent A := by
  let A : DisjointKFamily n r k :=
    { sets := fun j ↦ Finset.univ.map (emb j).toEmbedding
      card_eq := fun j ↦ by simp
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨i, _, rfl⟩
        rcases hx₂ with ⟨l, _, hl⟩
        exact Set.disjoint_left.mp (hdisj j₁ j₂ hne) ⟨i, rfl⟩ ⟨l, hl⟩ }
  refine ⟨A, fun j₁ j₂ ↦ ?_⟩
  have hemb : ∀ j : Fin r, finsetOrderEmb (A.sets j) (A.card_eq j) = emb j := by
    intro j
    let uIso : Fin k ≃o (Finset.univ : Finset (Fin k)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let hbij : (Finset.univ : Finset (Fin k)) ≃o (A.sets j) :=
      { toFun := fun i ↦ ⟨emb j i.1, Finset.mem_map_of_mem _ (Finset.mem_univ i.1)⟩
        invFun := fun y ↦
          ⟨(Finset.mem_map.mp y.2).choose, Finset.mem_univ _⟩
        left_inv := fun i ↦ Subtype.ext ((emb j).injective
          (Finset.mem_map.mp
            (Finset.mem_map_of_mem (emb j).toEmbedding (Finset.mem_univ i.1))).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
        map_rel_iff' := by
          intro i l
          simp [Subtype.mk_le_mk] }
    have hiso : (A.sets j).orderIsoOfFin (A.card_eq j) = uIso.trans hbij :=
      Subsingleton.elim _ _
    ext i
    rw [finsetOrderEmb_apply, hiso, OrderIso.trans_apply]
    rfl
  rw [hemb j₁, hemb j₂]
  exact hsim j₁ j₂

end TwinEventDefs

/-! ### 2. Combinatorial Fiber Counting -/

section FiberCounting

private lemma two_strictMono_fin_eq {k : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  have hnat : ∀ (m : ℕ) (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hmem : f ⟨m, hm⟩ ∈ Set.range g := by
        rw [← hrange]
        exact Set.mem_range_self (⟨m, hm⟩ : Fin k)
      obtain ⟨j, hj⟩ := hmem
      rcases lt_trichotomy j.1 m with hji | hjm | hij
      · have heq := ih j.1 hji j.isLt
        rw [← heq] at hj
        exact absurd (hf.injective hj)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
        subst hjeq
        exact hj.symm
      · have hmem' : g ⟨m, hm⟩ ∈ Set.range f := by
          rw [hrange]
          exact Set.mem_range_self (⟨m, hm⟩ : Fin k)
        obtain ⟨l, hl⟩ := hmem'
        have hfl : f l < f ⟨m, hm⟩ := by rw [hl, ← hj]; exact hg (Fin.mk_lt_mk.mpr hij)
        have hli : l.1 < m := Fin.mk_lt_mk.mp (hf.lt_iff_lt.mp hfl)
        have heq : f l = g l := ih l.1 hli l.isLt
        rw [heq] at hl
        exact absurd (hg.injective hl)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  ext i
  exact hnat i.1 i.isLt

/-- For `k`-element sets `S, T ⊆ Fin n` and an injective reference `ref : Fin k → Fin n`, there
is a unique bijection `ψ : S ≃ T` making `ψ ∘ enum S` similar to `ref`. -/
private lemma card_similar_bijections {n k : ℕ}
    (S T : Finset (Fin n)) (hS : #S = k) (hT : #T = k)
    {ref : Fin k → Fin n} (href : Function.Injective ref) :
    #((Finset.univ : Finset (S ≃ T)).filter fun ψ ↦
      @Decidable.decide
        (Similar (fun i : Fin k ↦ (ψ (S.orderIsoOfFin hS i) : Fin n)) ref)
        (Classical.propDecidable _)) = 1 := by
  let σ : Equiv.Perm (Fin k) := standardize ref href
  let ψ₀ : S ≃ T :=
    ((S.orderIsoOfFin hS).symm.toEquiv.trans σ).trans (T.orderIsoOfFin hT).toEquiv
  have hψ₀ : Similar (fun i : Fin k ↦ (ψ₀ (S.orderIsoOfFin hS i) : Fin n)) ref := by
    have h1 : (fun i : Fin k ↦ (ψ₀ (S.orderIsoOfFin hS i) : Fin n)) =
        fun i : Fin k ↦ ((T.orderIsoOfFin hT (σ i) : Fin n)) := by
      ext i
      simp [ψ₀]
    rw [h1]
    intro i j
    simp only [Subtype.coe_lt_coe, OrderIso.lt_iff_lt]
    exact standardize_lt_iff ref href i j
  have huniq : ∀ ψ : S ≃ T,
      Similar (fun i : Fin k ↦ (ψ (S.orderIsoOfFin hS i) : Fin n)) ref → ψ = ψ₀ := by
    intro ψ hψ
    let τ : Equiv.Perm (Fin k) :=
      ((S.orderIsoOfFin hS).toEquiv.trans ψ).trans (T.orderIsoOfFin hT).symm.toEquiv
    have hτ : StrictMono (fun i : Fin k ↦ (τ (σ.symm i) : ℕ)) := by
      intro i j hij
      have hlt1 : σ (σ.symm i) < σ (σ.symm j) := by simpa using hij
      have hlt2 : ref (σ.symm i) < ref (σ.symm j) :=
        (standardize_lt_iff ref href (σ.symm i) (σ.symm j)).mp hlt1
      have hlt3 := (hψ (σ.symm i) (σ.symm j)).mpr hlt2
      have hsub : ∀ m : Fin k, T.orderIsoOfFin hT (τ m) = ψ (S.orderIsoOfFin hS m) := by
        intro m; simp [τ]
      have hlt4 : (T.orderIsoOfFin hT (τ (σ.symm i)) : Fin n) <
          (T.orderIsoOfFin hT (τ (σ.symm j)) : Fin n) := by
        simpa [hsub] using hlt3
      simp only [Subtype.coe_lt_coe, OrderIso.lt_iff_lt] at hlt4
      exact hlt4
    have hrange : Set.range (fun i : Fin k ↦ (τ (σ.symm i) : ℕ)) =
        Set.range (fun i : Fin k ↦ (i : ℕ)) := by
      ext m
      simp only [Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; exact ⟨τ (σ.symm i), rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨σ (τ.symm i), by simp⟩
    have hid : (fun i : Fin k ↦ (τ (σ.symm i) : ℕ)) = fun i : Fin k ↦ (i : ℕ) :=
      two_strictMono_fin_eq hτ (fun _ _ h ↦ h) hrange
    ext x
    have hx := congrFun hid (σ ((S.orderIsoOfFin hS).symm x))
    rw [Equiv.symm_apply_apply] at hx
    have hτ_eq : τ ((S.orderIsoOfFin hS).symm x) = σ ((S.orderIsoOfFin hS).symm x) :=
      Fin.ext hx
    have hval := congrArg (fun z ↦ (T.orderIsoOfFin hT z : Fin n)) hτ_eq
    have hleft :
        (T.orderIsoOfFin hT (τ ((S.orderIsoOfFin hS).symm x)) : Fin n) = (ψ x : Fin n) := by
      simp [τ]
    have hright :
        (T.orderIsoOfFin hT (σ ((S.orderIsoOfFin hS).symm x)) : Fin n) = (ψ₀ x : Fin n) := by
      simp [ψ₀]
    rw [hleft, hright] at hval
    exact congrArg Fin.val hval
  have hfilt : ((Finset.univ : Finset (S ≃ T)).filter fun ψ ↦
      @Decidable.decide
        (Similar (fun i : Fin k ↦ (ψ (S.orderIsoOfFin hS i) : Fin n)) ref)
        (Classical.propDecidable _)) = {ψ₀} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton]
    exact ⟨huniq ψ, fun h ↦ h ▸ hψ₀⟩
  rw [hfilt, Finset.card_singleton]

/-- Ordered partitions of a finite set `R` of size `s * k` into `s` pairwise disjoint `k`-element
subsets: the number of tuples `B : Fin s → Finset γ` inside `Fintype.piFinset (fun _ ↦ R.powerset)`
with `#(B j) = k`, pairwise disjoint, and `Finset.univ.biUnion B = R` equals
`(s * k)! / (k!) ^ s`. -/
theorem card_ordered_partitions {γ : Type*} [DecidableEq γ] :
    ∀ (s k : ℕ) (R : Finset γ), #R = s * k →
      #((Fintype.piFinset fun _ : Fin s ↦ R.powerset).filter fun B ↦
        @Decidable.decide
          ((∀ j : Fin s, #(B j) = k) ∧
           (∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
           Finset.univ.biUnion B = R)
          (Classical.propDecidable _)) * (k.factorial ^ s) = (s * k).factorial
  | 0, k, R, hR => by
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by simpa using hR)
    subst hR0
    have huniq : ((Fintype.piFinset fun _ : Fin 0 ↦ (∅ : Finset γ).powerset).filter fun B ↦
        @Decidable.decide
          ((∀ j : Fin 0, #(B j) = k) ∧
           (∀ j₁ j₂ : Fin 0, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
           Finset.univ.biUnion B = (∅ : Finset γ))
          (Classical.propDecidable _)) = {Fin.elim0} := by
      ext B
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
        @decide_eq_true_eq _ (Classical.propDecidable _), Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun j ↦ Fin.elim0 j, fun h ↦ by subst h; simp⟩
    rw [huniq, Finset.card_singleton]
    simp
  | s + 1, k, R, hR => by
    let P_all := (Fintype.piFinset fun _ : Fin (s + 1) ↦ R.powerset).filter fun B ↦
      @Decidable.decide
        ((∀ j : Fin (s + 1), #(B j) = k) ∧
         (∀ j₁ j₂ : Fin (s + 1), j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
         Finset.univ.biUnion B = R)
        (Classical.propDecidable _)
    have hfib : ∀ B₀ ∈ R.powersetCard k,
        #(P_all.filter fun B ↦ B 0 = B₀) * (k.factorial ^ s) = (s * k).factorial := by
      intro B₀ hB₀
      rw [Finset.mem_powersetCard] at hB₀
      let R' := R \ B₀
      have hR' : #R' = s * k := by
        rw [Finset.card_sdiff_of_subset hB₀.1, hR, hB₀.2]
        have : (s + 1) * k = s * k + k := by ring
        omega
      let Q' := (Fintype.piFinset fun _ : Fin s ↦ R'.powerset).filter fun B' ↦
        @Decidable.decide
          ((∀ j : Fin s, #(B' j) = k) ∧
           (∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (B' j₁) (B' j₂)) ∧
           Finset.univ.biUnion B' = R')
          (Classical.propDecidable _)
      have hcard_eq : #(P_all.filter fun B ↦ B 0 = B₀) = #Q' := by
        refine Finset.card_bij
          (fun B _ ↦ fun j : Fin s ↦ B j.succ)
          (fun B hB ↦ ?_)
          (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
          (fun B' hB' ↦ ?_)
        · rw [Finset.mem_filter] at hB
          have hB_mem := Finset.mem_filter.mp hB.1
          rw [Fintype.mem_piFinset, @decide_eq_true_eq _ (Classical.propDecidable _)] at hB_mem
          rw [Finset.mem_filter, Fintype.mem_piFinset,
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          refine ⟨fun j ↦ Finset.mem_powerset.mpr ?_, fun j ↦ hB_mem.2.1 j.succ,
            fun j₁ j₂ hne ↦ hB_mem.2.2.1 j₁.succ j₂.succ (Fin.succ_injective _ |>.ne hne), ?_⟩
          · rw [Finset.subset_sdiff, ← hB.2]
            exact ⟨Finset.mem_powerset.mp (hB_mem.1 j.succ),
              hB_mem.2.2.1 j.succ 0 (Fin.succ_ne_zero j)⟩
          · ext x
            simp only [R', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, ← hB.2]
            rw [← hB_mem.2.2.2, Finset.mem_biUnion]
            refine ⟨?_, ?_⟩
            · rintro ⟨j, hj⟩
              exact ⟨⟨j.succ, Finset.mem_univ _, hj⟩,
                fun hx0 ↦ Finset.disjoint_left.mp
                  (hB_mem.2.2.1 j.succ 0 (Fin.succ_ne_zero j)) hj hx0⟩
            · rintro ⟨⟨j, _, hj⟩, hx0⟩
              cases j using Fin.cases with
              | zero => exact absurd hj hx0
              | succ j => exact ⟨j, hj⟩
        · rw [Finset.mem_filter] at hB₁ hB₂
          ext j x
          cases j using Fin.cases with
          | zero => rw [hB₁.2, hB₂.2]
          | succ j => rw [congrFun heq j]
        · rw [Finset.mem_filter, Fintype.mem_piFinset,
            @decide_eq_true_eq _ (Classical.propDecidable _)] at hB'
          let B : Fin (s + 1) → Finset γ := Fin.cases B₀ B'
          have hB_in : B ∈ P_all.filter fun B ↦ B 0 = B₀ := by
            rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset,
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            refine ⟨⟨fun j ↦ ?_, ?_, ?_, ?_⟩, rfl⟩
            · cases j using Fin.cases with
              | zero => exact Finset.mem_powerset.mpr hB₀.1
              | succ j =>
                exact Finset.mem_powerset.mpr
                  ((Finset.mem_powerset.mp (hB'.1 j)).trans Finset.sdiff_subset)
            · intro j; cases j using Fin.cases with
              | zero => exact hB₀.2
              | succ j => exact hB'.2.1 j
            · intro j₁ j₂ hne
              cases j₁ using Fin.cases with
              | zero =>
                cases j₂ using Fin.cases with
                | zero => exact absurd rfl hne
                | succ j₂ =>
                  rw [Finset.disjoint_left]
                  intro x hx0 hxj
                  have hxR' : x ∈ R' := hB'.2.2.2 ▸ Finset.mem_biUnion.mpr
                    ⟨j₂, Finset.mem_univ _, hxj⟩
                  exact (Finset.mem_sdiff.mp hxR').2 hx0
              | succ j₁ =>
                cases j₂ using Fin.cases with
                | zero =>
                  rw [Finset.disjoint_left]
                  intro x hxj hx0
                  have hxR' : x ∈ R' := hB'.2.2.2 ▸ Finset.mem_biUnion.mpr
                    ⟨j₁, Finset.mem_univ _, hxj⟩
                  exact (Finset.mem_sdiff.mp hxR').2 hx0
                | succ j₂ =>
                  exact hB'.2.2.1 j₁ j₂ (fun h ↦ hne (congrArg Fin.succ h))
            · ext x
              simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and]
              refine ⟨?_, ?_⟩
              · rintro ⟨j, hj⟩
                cases j using Fin.cases with
                | zero => exact hB₀.1 hj
                | succ j =>
                  have hxR' : x ∈ R' := hB'.2.2.2 ▸ Finset.mem_biUnion.mpr
                    ⟨j, Finset.mem_univ _, hj⟩
                  exact (Finset.mem_sdiff.mp hxR').1
              · intro hxR
                by_cases hx0 : x ∈ B₀
                · exact ⟨0, hx0⟩
                · have hxR' : x ∈ R' := Finset.mem_sdiff.mpr ⟨hxR, hx0⟩
                  rw [← hB'.2.2.2, Finset.mem_biUnion] at hxR'
                  obtain ⟨j, _, hxj⟩ := hxR'
                  exact ⟨j.succ, hxj⟩
          refine ⟨B, hB_in, ?_⟩
          ext j x
          simp [B]
      rw [hcard_eq]
      exact card_ordered_partitions s k R' hR'
    have hmaps : ∀ B ∈ P_all, B 0 ∈ R.powersetCard k := by
      intro B hB
      rw [Finset.mem_filter, Fintype.mem_piFinset,
        @decide_eq_true_eq _ (Classical.propDecidable _)] at hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (hB.1 0), hB.2.1 0⟩
    have hsum : #P_all * (k.factorial ^ s) =
        ∑ B₀ ∈ R.powersetCard k, (s * k).factorial := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
      exact Finset.sum_congr rfl fun B₀ hB₀ ↦ hfib B₀ hB₀
    rw [Finset.sum_const, Finset.card_powersetCard, hR, smul_eq_mul] at hsum
    have hmul : #P_all * (k.factorial ^ (s + 1)) =
        (#P_all * (k.factorial ^ s)) * k.factorial := by
      rw [pow_succ]; ring
    have hchoose : ((s + 1) * k).choose k * k.factorial * (s * k).factorial =
        ((s + 1) * k).factorial := by
      have hsub : (s + 1) * k - k = s * k := by
        have : (s + 1) * k = s * k + k := by ring
        omega
      have hc := Nat.choose_mul_factorial_mul_factorial (n := (s + 1) * k) (k := k) (by
        have : (s + 1) * k = s * k + k := by ring
        omega)
      rwa [hsub] at hc
    calc
      #P_all * (k.factorial ^ (s + 1)) = (#P_all * (k.factorial ^ s)) * k.factorial := hmul
      _ = (((s + 1) * k).choose k * (s * k).factorial) * k.factorial := by rw [hsum]
      _ = ((s + 1) * k).choose k * k.factorial * (s * k).factorial := by ring
      _ = ((s + 1) * k).factorial := hchoose

/-- Helper counting permutations matching `g` outside `U = ⋃ j, A j`, mapping each `A j` onto `B j`,
and making each `A j` similar to `ref`. -/
private lemma card_fiber_of_blocks {n s k : ℕ}
    (A B : Fin s → Finset (Fin n))
    (hA_card : ∀ j : Fin s, #(A j) = k)
    (hA_disj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂))
    (hB_card : ∀ j : Fin s, #(B j) = k)
    (hB_disj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    {ref : Fin k → Fin n} (href : Function.Injective ref)
    (g : Fin n → Fin n)
    (hg : Set.InjOn g (Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)))
    (hB_part : Finset.univ.biUnion B =
      Finset.univ \ (Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)).image g) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun (π : Equiv.Perm (Fin n)) ↦
      @Decidable.decide
        ((∀ x ∈ (Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)), π x = g x) ∧
         (∀ j : Fin s, (A j).image π = B j) ∧
         (∀ j : Fin s,
           Similar (fun i : Fin k ↦ π (finsetOrderEmb (A j) (hA_card j) i)) ref))
        (Classical.propDecidable _)) = 1 := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion A
  let Uc : Finset (Fin n) := Finset.univ \ U
  let R : Finset (Fin n) := Finset.univ \ Uc.image g
  let FibB := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun (π : Equiv.Perm (Fin n)) ↦
    @Decidable.decide
      ((∀ x ∈ Uc, π x = g x) ∧
       (∀ j : Fin s, (A j).image π = B j) ∧
       (∀ j : Fin s,
         Similar (fun i : Fin k ↦ π (finsetOrderEmb (A j) (hA_card j) i)) ref))
      (Classical.propDecidable _)
  let Choice := ∀ j : Fin s,
    {ψ : A j ≃ B j //
      Similar (fun i : Fin k ↦ (ψ ((A j).orderIsoOfFin (hA_card j) i) : Fin n)) ref}
  have hChoice_card : Fintype.card Choice = 1 := by
    rw [Fintype.card_pi]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.card_subtype]
    simpa using card_similar_bijections (A j) (B j) (hA_card j) (hB_card j) href
  let mkFun : Choice → Fin n → Fin n := fun c x ↦
    if hxU : x ∈ U then
      let j := (Finset.mem_biUnion.mp hxU).choose
      let hxA := (Finset.mem_biUnion.mp hxU).choose_spec.2
      ((c j).1 ⟨x, hxA⟩ : Fin n)
    else g x
  have hmkFun_on_A : ∀ (c : Choice) (j : Fin s) (x : A j),
      mkFun c x.1 = ((c j).1 x : Fin n) := by
    intro c j x
    have hxU : x.1 ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, x.2⟩
    simp only [mkFun, hxU, ↓reduceDIte]
    let j' := (Finset.mem_biUnion.mp hxU).choose
    have hxA' := (Finset.mem_biUnion.mp hxU).choose_spec.2
    have hjj' : j' = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hA_disj j' j hne) hxA' x.2
    have hcongr : ∀ (j₁ j₂ : Fin s) (hj : j₁ = j₂) (hx₁ : x.1 ∈ A j₁) (hx₂ : x.1 ∈ A j₂),
        ((c j₁).1 ⟨x.1, hx₁⟩ : Fin n) = ((c j₂).1 ⟨x.1, hx₂⟩ : Fin n) := by
      rintro j₁ _ rfl hx₁ hx₂
      rfl
    exact hcongr j' j hjj' hxA' x.2
  have hmkFun_inj : ∀ c : Choice, Function.Injective (mkFun c) := by
    intro c x₁ x₂ heq
    by_cases hx₁ : x₁ ∈ U <;> by_cases hx₂ : x₂ ∈ U
    · obtain ⟨j₁, _, hxA₁⟩ := Finset.mem_biUnion.mp hx₁
      obtain ⟨j₂, _, hxA₂⟩ := Finset.mem_biUnion.mp hx₂
      rw [hmkFun_on_A c j₁ ⟨x₁, hxA₁⟩, hmkFun_on_A c j₂ ⟨x₂, hxA₂⟩] at heq
      have hjj : j₁ = j₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj j₁ j₂ hne)
          ((c j₁).1 ⟨x₁, hxA₁⟩).2 (heq ▸ ((c j₂).1 ⟨x₂, hxA₂⟩).2)
      obtain rfl := hjj
      exact congrArg Subtype.val ((c j₁).1.injective (Subtype.ext heq))
    · obtain ⟨j₁, _, hxA₁⟩ := Finset.mem_biUnion.mp hx₁
      rw [hmkFun_on_A c j₁ ⟨x₁, hxA₁⟩] at heq
      simp only [mkFun, hx₂, ↓reduceDIte] at heq
      have hyB : g x₂ ∈ B j₁ := heq ▸ ((c j₁).1 ⟨x₁, hxA₁⟩).2
      have hyR : g x₂ ∈ R := by
        dsimp only [R, Uc]
        rw [← hB_part]
        exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hyB⟩
      exact absurd
        (Finset.mem_image_of_mem g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₂⟩))
        (Finset.mem_sdiff.mp hyR).2
    · obtain ⟨j₂, _, hxA₂⟩ := Finset.mem_biUnion.mp hx₂
      rw [hmkFun_on_A c j₂ ⟨x₂, hxA₂⟩] at heq
      simp only [mkFun, hx₁, ↓reduceDIte] at heq
      have hyB : g x₁ ∈ B j₂ := heq.symm ▸ ((c j₂).1 ⟨x₂, hxA₂⟩).2
      have hyR : g x₁ ∈ R := by
        dsimp only [R, Uc]
        rw [← hB_part]
        exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hyB⟩
      exact absurd
        (Finset.mem_image_of_mem g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁⟩))
        (Finset.mem_sdiff.mp hyR).2
    · simp only [mkFun, hx₁, hx₂, ↓reduceDIte] at heq
      exact hg (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₂⟩) heq
  let mkPerm : Choice → Equiv.Perm (Fin n) := fun c ↦
    Equiv.ofBijective (mkFun c)
      ((Fintype.bijective_iff_injective_and_card (mkFun c)).mpr ⟨hmkFun_inj c, rfl⟩)
  let toChoice : FibB → Choice :=
    fun π j ↦
      have hπ := (Finset.mem_filter.mp π.2).2
      have hπ' := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hπ
      ⟨{ toFun := fun x ↦ ⟨π.1 x.1, (hπ'.2.1 j) ▸ Finset.mem_image_of_mem _ x.2⟩
         invFun := fun y ↦ ⟨π.1.symm y.1, by
           have hy' : y.1 ∈ (A j).image π.1 := by rw [hπ'.2.1 j]; exact y.2
           obtain ⟨x, hxA, hxy⟩ := Finset.mem_image.mp hy'
           simpa [← hxy] using hxA⟩
         left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
         right_inv := fun y ↦ Subtype.ext (π.1.apply_symm_apply y.1) },
       hπ'.2.2 j⟩
  have hmkPerm_mem : ∀ c : Choice, mkPerm c ∈ FibB := by
    intro c
    rw [Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨Finset.mem_univ _, fun x hxUc ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hxnotU : x ∉ U := (Finset.mem_sdiff.mp hxUc).2
      simp [mkPerm, mkFun, hxnotU]
    · ext y
      simp only [Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxA, rfl⟩
        have hfx : mkPerm c x = ((c j).1 ⟨x, hxA⟩ : Fin n) :=
          hmkFun_on_A c j ⟨x, hxA⟩
        rw [hfx]
        exact ((c j).1 ⟨x, hxA⟩).2
      · intro hyB
        let z := (c j).1.symm ⟨y, hyB⟩
        refine ⟨z.1, z.2, ?_⟩
        have hfz : mkPerm c z.1 = ((c j).1 z : Fin n) := hmkFun_on_A c j z
        rw [hfz]
        simp [z]
    · have heq_fn : (fun i : Fin k ↦ mkPerm c (finsetOrderEmb (A j) (hA_card j) i)) =
          fun i : Fin k ↦ ((c j).1 ((A j).orderIsoOfFin (hA_card j) i) : Fin n) := by
        ext i
        dsimp only [mkPerm]
        rw [Equiv.ofBijective_apply, finsetOrderEmb_apply]
        exact congrArg Fin.val (hmkFun_on_A c j ((A j).orderIsoOfFin (hA_card j) i))
      rw [heq_fn]
      exact (c j).2
  have hbij : FibB ≃ Choice :=
    { toFun := toChoice
      invFun := fun c ↦ ⟨mkPerm c, hmkPerm_mem c⟩
      left_inv := fun π ↦ by
        ext x
        by_cases hxU : x ∈ U
        · obtain ⟨j, _, hxA⟩ := Finset.mem_biUnion.mp hxU
          dsimp only [mkPerm]
          rw [Equiv.ofBijective_apply]
          exact congrArg Fin.val (hmkFun_on_A (toChoice π) j ⟨x, hxA⟩)
        · have hπ := (Finset.mem_filter.mp π.2).2
          have hπ' := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hπ
          simp only [mkPerm, Equiv.ofBijective_apply, mkFun, hxU, ↓reduceDIte]
          rw [hπ'.1 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩)]
      right_inv := fun c ↦ by
        ext j x
        dsimp only [toChoice, mkPerm, Equiv.coe_fn_mk]
        rw [Equiv.ofBijective_apply]
        exact congrArg Fin.val (hmkFun_on_A c j x) }
  change #FibB = 1
  rw [← Fintype.card_coe, Fintype.card_congr hbij, hChoice_card]

/-- **Core fiber-counting identity**: let `U ⊆ Fin n` be the disjoint union of `s` subsets
`A_0, ..., A_{s-1}` of size `k`, and fix an injective reference sequence `ref : Fin k → Fin n`.
Then in any fiber `{π | ∀ x ∈ Uᶜ, π x = g x}`, the number of permutations making
`A_0, ..., A_{s-1}` each similar to `ref` equals `(s * k)! / (k!)^s`. -/
theorem card_fiber_similar_prefix {n s k : ℕ}
    (A : Fin s → Finset (Fin n)) (hA_card : ∀ j : Fin s, #(A j) = k)
    (hA_disj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂))
    {ref : Fin k → Fin n} (href : Function.Injective ref)
    (g : Fin n → Fin n) (hg : Set.InjOn g (Finset.univ \ Finset.univ.biUnion A : Finset (Fin n))) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
      @Decidable.decide
        ((∀ x ∈ (Finset.univ \ Finset.univ.biUnion A : Finset (Fin n)), π x = g x) ∧
         (∀ j : Fin s, Similar (fun i : Fin k ↦ π (finsetOrderEmb (A j) (hA_card j) i)) ref))
        (Classical.propDecidable _)) *
      (k.factorial ^ s) = (s * k).factorial := by
  let U : Finset (Fin n) := Finset.univ.biUnion A
  let Uc : Finset (Fin n) := Finset.univ \ U
  have hU_card : #U = s * k := by
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hA_disj j₁ j₂ hne)]
    simp [hA_card]
  have hU_le : s * k ≤ n := by
    calc
      s * k = #U := hU_card.symm
      _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  let R : Finset (Fin n) := Finset.univ \ Uc.image g
  have hR_card : #R = s * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injOn hg, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hU_card]
    omega
  let Fib := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
    @Decidable.decide
      ((∀ x ∈ Uc, π x = g x) ∧
       (∀ j : Fin s, Similar (fun i : Fin k ↦ π (finsetOrderEmb (A j) (hA_card j) i)) ref))
      (Classical.propDecidable _)
  let Part := (Fintype.piFinset fun _ : Fin s ↦ R.powerset).filter fun B ↦
    @Decidable.decide
      ((∀ j : Fin s, #(B j) = k) ∧
       (∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
       Finset.univ.biUnion B = R)
      (Classical.propDecidable _)
  let proj : Equiv.Perm (Fin n) → (Fin s → Finset (Fin n)) := fun π j ↦ (A j).image π
  have hproj_maps : ∀ π ∈ Fib, proj π ∈ Part := by
    intro π hπ
    have hπ_prop := Finset.mem_filter.mp hπ
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hπ_prop
    rw [Finset.mem_filter, Fintype.mem_piFinset,
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨fun j ↦ Finset.mem_powerset.mpr ?_, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [R]
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨z, hzUc, hgz⟩
      have hzx : z = x := π.injective ((hπ_prop.2.1 z hzUc).trans hgz)
      subst hzx
      exact (Finset.mem_sdiff.mp hzUc).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxA⟩)
    · rw [Finset.card_image_of_injective _ π.injective, hA_card]
    · rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨x₁, hx₁A, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂A, hx₂eq⟩ := Finset.mem_image.mp hy₂
      have hx_eq : x₂ = x₁ := π.injective hx₂eq
      subst hx_eq
      exact Finset.disjoint_left.mp (hA_disj j₁ j₂ hne) hx₁A hx₂A
    · ext y
      simp only [R, proj, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, x, hxA, rfl⟩ ⟨z, hzUc, hgz⟩
        have hzx : z = x := π.injective ((hπ_prop.2.1 z hzUc).trans hgz)
        subst hzx
        exact (Finset.mem_sdiff.mp hzUc).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxA⟩)
      · intro hy
        have hmemU : π.symm y ∈ U := by
          by_contra hnotU
          have hUc : π.symm y ∈ Uc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotU⟩
          exact hy ⟨π.symm y, hUc, (hπ_prop.2.1 (π.symm y) hUc).symm.trans (π.apply_symm_apply y)⟩
        obtain ⟨j, _, hjA⟩ := Finset.mem_biUnion.mp hmemU
        exact ⟨j, π.symm y, hjA, π.apply_symm_apply y⟩
  have hfib_card : ∀ B ∈ Part, #(Fib.filter fun π ↦ proj π = B) = 1 := by
    intro B hB
    have hB_prop := Finset.mem_filter.mp hB
    rw [Fintype.mem_piFinset, @decide_eq_true_eq _ (Classical.propDecidable _)] at hB_prop
    have heq_filt : (Fib.filter fun π ↦ proj π = B) =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun (π : Equiv.Perm (Fin n)) ↦
          @Decidable.decide
            ((∀ x ∈ Uc, π x = g x) ∧
             (∀ j : Fin s, (A j).image π = B j) ∧
             (∀ j : Fin s,
               Similar (fun i : Fin k ↦ π (finsetOrderEmb (A j) (hA_card j) i)) ref))
            (Classical.propDecidable _) := by
      ext π
      simp only [Fib, proj, Finset.mem_filter, Finset.mem_univ, true_and,
        @decide_eq_true_eq _ (Classical.propDecidable _), funext_iff]
      tauto
    rw [heq_filt]
    exact card_fiber_of_blocks A B hA_card hA_disj hB_prop.2.1 hB_prop.2.2.1
      href g hg hB_prop.2.2.2
  have hsum : #Fib = #Part := by
    rw [Finset.card_eq_sum_card_fiberwise hproj_maps]
    rw [Finset.sum_congr rfl fun B hB ↦ hfib_card B hB]
    simp
  change #Fib * (k.factorial ^ s) = (s * k).factorial
  rw [hsum]
  exact card_ordered_partitions s k R hR_card

end FiberCounting

end Papers.arxiv_2105_02591
