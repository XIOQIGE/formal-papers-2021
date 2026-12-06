module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Defs
import Papers.arxiv_2109_03025.ReductionMatrix
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple hypergraphs, isolation, and cut/enrich operations (Section 7 and Section 8 lemmas)

Formalization of Section 7 and the structural lemmas of Section 8 of arXiv:2109.03025:
* Definition 7.1 (`IsMIsolated`) and Remark 8.3 (`isMIsolated_k_weight_eq_zero`).
* Definition 7.2 (`IsSimpleWitness`, `IsSimple`) and re-embedding into any sufficiently large
  vertex set (`isSimple_reembed`).
* Lemma 7.5 (`subWeight_add_simple_lt`).
* Definitions 7.6–7.7 (`IsSimplification`, `IsSelfSimplified`, `IsSimpleFamilyFor`),
  Remark 7.8 (`iteratedSimplification_isSimpleFamilyFor`), and Lemma 7.10
  (`lem_adding_simple_graphs`).
* Definition 8.1 (`SupportsFor`), Definition 8.4 (`IsPreMIsolated`), Lemma 8.7
  (`lem_weights_of_sums_proportional`), Lemma 8.5 (`lem_small_isolated_vanish`),
  Definition 8.8 (`Hypergraph.cut`, `Hypergraph.enrich`), and Lemma 8.9 (`lem_isolation_down`).
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators

namespace Hypergraph

variable {D : Type*} {k d : ℕ}

/-! ### `m`-isolation (Definition 7.1 & Remark 8.3) -/

/-- A `k`-hypergraph `H` is `m`-isolated if `Λ_X(H) = 0` for every subset `X ⊆ V(H)` of size
at most `m` (Definition 7.1). -/
@[expose] def IsMIsolated [DecidableEq D] (m : ℕ) (H : Hypergraph D k d) : Prop :=
  ∀ X ⊆ H.verts, X.card ≤ m → H.subWeight X = 0

theorem isMIsolated_iff_all [DecidableEq D] {m : ℕ} {H : Hypergraph D k d} :
    H.IsMIsolated m ↔ ∀ X : Finset D, X.card ≤ m → H.subWeight X = 0 := by
  constructor
  · intro h X hX
    by_cases hsub : X ⊆ H.verts
    · exact h X hsub hX
    · exact subWeight_eq_zero_of_not_subset H hsub
  · intro h X _ hX
    exact h X hX

theorem isMIsolated_mono [DecidableEq D] {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {H : Hypergraph D k d}
    (h : H.IsMIsolated m₂) : H.IsMIsolated m₁ :=
  fun X hX hcard => h X hX (hcard.trans hle)

theorem isMIsolated_zero [DecidableEq D] (m : ℕ) : (0 : Hypergraph D k d).IsMIsolated m :=
  fun X _ _ => subWeight_zero X

theorem isMIsolated_add [DecidableEq D] {m : ℕ} {H₁ H₂ : Hypergraph D k d}
    (h₁ : H₁.IsMIsolated m) (h₂ : H₂.IsMIsolated m) : (H₁ + H₂).IsMIsolated m := by
  rw [isMIsolated_iff_all] at h₁ h₂ ⊢
  intro X hX
  rw [subWeight_add, h₁ X hX, h₂ X hX, add_zero]

theorem isMIsolated_smul [DecidableEq D] {m : ℕ} (c : ℤ) {H : Hypergraph D k d}
    (h : H.IsMIsolated m) : (c • H).IsMIsolated m := by
  rw [isMIsolated_iff_all] at h ⊢
  intro X hX
  rw [subWeight_smul, h X hX, smul_zero]

theorem isMIsolated_neg [DecidableEq D] {m : ℕ} {H : Hypergraph D k d}
    (h : H.IsMIsolated m) : (-H).IsMIsolated m := by
  rw [neg_eq_neg_one_smul]
  exact isMIsolated_smul (-1) h

theorem isMIsolated_sub [DecidableEq D] {m : ℕ} {H₁ H₂ : Hypergraph D k d}
    (h₁ : H₁.IsMIsolated m) (h₂ : H₂.IsMIsolated m) : (H₁ - H₂).IsMIsolated m :=
  isMIsolated_add h₁ (isMIsolated_neg h₂)

theorem isMIsolated_of_weight_eq [DecidableEq D] {m : ℕ} {H₁ H₂ : Hypergraph D k d}
    (h : H₁.IsMIsolated m) (hw : H₁.weight = H₂.weight) : H₂.IsMIsolated m := by
  rw [isMIsolated_iff_all] at h ⊢
  intro X hX
  rw [← subWeight_eq_of_weight_eq hw X]
  exact h X hX

theorem isMIsolated_permAct [DecidableEq D] {m : ℕ} (π : Equiv.Perm D) {H : Hypergraph D k d}
    (h : H.IsMIsolated m) : (H.permAct π).IsMIsolated m := by
  rw [isMIsolated_iff_all] at h ⊢
  intro X hX
  rw [subWeight_permAct]
  exact h (X.map π.toEmbedding) (by simpa using hX)

/-- **Remark 8.3 (`rmk:fully isolated graph vanishes`)**: Every `k`-isolated `k`-hypergraph has
identically zero edge weight function (i.e., is equivalent to the empty hypergraph). -/
theorem isMIsolated_k_weight_eq_zero [DecidableEq D] {H : Hypergraph D k d}
    (h : H.IsMIsolated k) : H.weight = 0 := by
  funext e
  by_cases hc : e.card = k
  · by_cases hsub : e ⊆ H.verts
    · have := h e hsub (le_of_eq hc)
      rwa [subWeight_of_card_eq H hc] at this
    · exact H.weight_eq_zero e (Or.inr hsub)
  · exact H.weight_eq_zero e (Or.inl hc)

/-! ### Extending a hypergraph with isolated vertices -/

/-- Enlarge the vertex set of `H` to `V` (when `H.verts ⊆ V`), leaving all edge weights
unchanged. -/
@[expose] def padVerts (H : Hypergraph D k d) (V : Finset D) (hsub : H.verts ⊆ V) :
    Hypergraph D k d where
  verts := V
  weight := H.weight
  weight_eq_zero e he := H.weight_eq_zero e (he.imp id (fun h hsub' => h (hsub'.trans hsub)))

@[simp] theorem padVerts_verts (H : Hypergraph D k d) (V : Finset D) (hsub : H.verts ⊆ V) :
    (H.padVerts V hsub).verts = V := rfl

@[simp] theorem padVerts_weight (H : Hypergraph D k d) (V : Finset D) (hsub : H.verts ⊆ V) :
    (H.padVerts V hsub).weight = H.weight := rfl

/-- Helper: given any finite set `S ⊆ D` in an infinite type `D` and target size `n`, there exists
a superset `V ⊇ S` with `V.card = max S.card n`. -/
theorem exists_superset_card [Infinite D] (S : Finset D) (n : ℕ) :
    ∃ V : Finset D, S ⊆ V ∧ V.card = max S.card n := by
  classical
  by_cases h : n ≤ S.card
  · exact ⟨S, Finset.Subset.rfl, by omega⟩
  · suffices ∀ t : ℕ, ∃ V : Finset D, S ⊆ V ∧ V.card = S.card + t by
      obtain ⟨V, hSV, hVc⟩ := this (n - S.card)
      exact ⟨V, hSV, by omega⟩
    intro t
    induction t with
    | zero => exact ⟨S, Finset.Subset.rfl, by simp⟩
    | succ t ih =>
      obtain ⟨V, hSV, hVc⟩ := ih
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset V
      exact ⟨insert x V, hSV.trans (Finset.subset_insert x V),
        by rw [Finset.card_insert_of_notMem hx, hVc]; omega⟩

/-! ### `(m, a)`-simple hypergraphs (Definition 7.2) -/

/-- The transversal of pairs `(α i, β i)` selected by a Boolean choice vector `c : Fin m → Bool`. -/
@[expose] def simpleTransversal [DecidableEq D] {m : ℕ} (α β : Fin m → D) (c : Fin m → Bool) :
    Finset D :=
  Finset.univ.image (fun i => if c i then β i else α i)

theorem simpleTransversal_eq [DecidableEq D] {m : ℕ} (α β : Fin m → D) (c : Fin m → Bool) :
    simpleTransversal α β c = Finset.univ.image (fun i => if c i then β i else α i) := rfl

theorem simpleTransversal_false [DecidableEq D] {m : ℕ} (α β : Fin m → D) :
    simpleTransversal α β (fun _ => false) = Finset.univ.image α := by
  ext x; simp [simpleTransversal]

theorem simpleTransversal_true [DecidableEq D] {m : ℕ} (α β : Fin m → D) :
    simpleTransversal α β (fun _ => true) = Finset.univ.image β := by
  ext x; simp [simpleTransversal]

theorem simpleTransversal_card [DecidableEq D] {m : ℕ} {α β : Fin m → D}
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (hdisj : Disjoint (Finset.univ.image α) (Finset.univ.image β)) (c : Fin m → Bool) :
    (simpleTransversal α β c).card = m := by
  rw [simpleTransversal, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    cases hci : c i <;> cases hcj : c j <;> simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte]
        at hij
    · exact hα hij
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem α (Finset.mem_univ i))
        (hij ▸ Finset.mem_image_of_mem β (Finset.mem_univ j))
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (hij.symm ▸ Finset.mem_image_of_mem α (Finset.mem_univ j))
        (Finset.mem_image_of_mem β (Finset.mem_univ i))
    · exact hβ hij

theorem simpleTransversal_subset [DecidableEq D] {m : ℕ} (α β : Fin m → D) (c : Fin m → Bool) :
    simpleTransversal α β c ⊆ Finset.univ.image α ∪ Finset.univ.image β := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  cases hci : c i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ i))
  · simp only [↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ i))

theorem card_inter_simpleTransversal [DecidableEq D] {m : ℕ} {α β : Fin m → D}
    (hβ : Function.Injective β)
    (hdisj : Disjoint (Finset.univ.image α) (Finset.univ.image β)) (c : Fin m → Bool) :
    (Finset.univ.image β ∩ simpleTransversal α β c).card =
      (Finset.univ.filter (fun i : Fin m => c i = true)).card := by
  symm
  refine Finset.card_bij (fun i _ => β i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem β (Finset.mem_univ i), ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
  · intro i₁ _ i₂ _ h
    exact hβ h
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxT⟩
    rcases Finset.mem_image.mp hxB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨j, _, hj⟩
    cases hcj : c j
    · simp only [hcj, Bool.false_eq_true, ↓reduceIte] at hj
      exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem α (Finset.mem_univ j))
        (hj ▸ Finset.mem_image_of_mem β (Finset.mem_univ i))
    · simp only [hcj, ↓reduceIte] at hj
      have hij : j = i := hβ hj
      subst hij
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩, rfl⟩

theorem simpleTransversal_map [DecidableEq D] {m : ℕ} (π : Equiv.Perm D)
    (α β : Fin m → D) (c : Fin m → Bool) :
    (simpleTransversal α β c).map π.toEmbedding =
      simpleTransversal (π ∘ α) (π ∘ β) c := by
  ext y
  simp only [simpleTransversal, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    cases c i <;> rfl
  · rintro ⟨i, rfl⟩
    refine ⟨if c i then β i else α i, ⟨i, rfl⟩, ?_⟩
    cases c i <;> rfl

/-- Witness predicate that `G` is `(m, a)`-simple with distinguished paired sets `A = im(α)`,
`B = im(β)` and remainder set `C` (Definition 7.2). -/
@[expose] def IsSimpleWitness [DecidableEq D] (m : ℕ) (a : Fin d → ℤ)
    (G : Hypergraph D k d) (α β : Fin m → D) (C : Finset D) : Prop :=
  let A := Finset.univ.image α
  let B := Finset.univ.image β
  Function.Injective α ∧
  Function.Injective β ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  G.verts = A ∪ B ∪ C ∧
  C.card = (if m = k then 0 else 2 * (k - m) - 1) ∧
  (∀ c : Fin m → Bool,
    G.subWeight (simpleTransversal α β c) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun i => c i = true)).card • a) ∧
  (∀ X ⊆ G.verts, X.card = m → (∀ c : Fin m → Bool, X ≠ simpleTransversal α β c) →
    G.subWeight X = 0) ∧
  (∀ X ⊆ G.verts, X.card < m → G.subWeight X = 0)

/-- A `k`-hypergraph `G` is `(m, a)`-simple (`0 ≤ m ≤ k`, `a ∈ ℤ^d`) if there exist pairwise
disjoint `A, B, C` witnessing `IsSimpleWitness m a G α β C` (Definition 7.2). -/
@[expose] def IsSimple [DecidableEq D] (m : ℕ) (a : Fin d → ℤ) (G : Hypergraph D k d) : Prop :=
  m ≤ k ∧ ∃ (α β : Fin m → D) (C : Finset D), IsSimpleWitness m a G α β C

theorem isSimpleWitness_verts_card [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} {α β : Fin m → D} {C : Finset D}
    (hm : m ≤ k) (hk : 1 ≤ k) (hw : IsSimpleWitness m a G α β C) :
    G.verts.card = if m = k then 2 * k else 2 * k - 1 := by
  rcases hw with ⟨hα, hβ, hAB, hAC, hBC, hverts, hC, _, _, _⟩
  rw [hverts, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB,
      Finset.card_image_of_injective _ hα, Finset.card_image_of_injective _ hβ,
      Finset.card_fin, hC]
  split_ifs with hmk <;> omega

theorem isSimple_verts_card_le [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} (hk : 1 ≤ k) (h : IsSimple m a G) :
    G.verts.card ≤ 2 * k := by
  rcases h with ⟨hm, α, β, C, hw⟩
  rw [isSimpleWitness_verts_card hm hk hw]
  split_ifs <;> omega

/-- Every `(m, a)`-simple hypergraph is `(m - 1)`-isolated (for `m ≥ 1`), and has `Λ_X = 0` for
all `|X| < m`. -/
theorem isSimple_subWeight_eq_zero_of_lt [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} (h : IsSimple m a G) {X : Finset D} (hX : X.card < m) :
    G.subWeight X = 0 := by
  rcases h with ⟨_, α, β, C, _, _, _, _, _, _, _, _, _, hlt⟩
  by_cases hsub : X ⊆ G.verts
  · exact hlt X hsub hX
  · exact subWeight_eq_zero_of_not_subset G hsub

theorem isSimple_isMIsolated_of_succ [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} (h : IsSimple (m + 1) a G) : G.IsMIsolated m :=
  isMIsolated_iff_all.mpr fun _ hX => isSimple_subWeight_eq_zero_of_lt h (Nat.lt_succ_of_le hX)

/-- **Lemma 7.5 (`lem:adding simple graphs doesn't change some weights`)**: Adding an
`(m, a)`-simple `k`-hypergraph `S` to `G` preserves `Λ_X` for all `|X| < m`. -/
theorem subWeight_add_simple_lt [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G S : Hypergraph D k d} (hS : IsSimple m a S) {X : Finset D} (hX : X.card < m) :
    (G + S).subWeight X = G.subWeight X := by
  rw [subWeight_add, isSimple_subWeight_eq_zero_of_lt hS hX, add_zero]

theorem isSimpleWitness_permAct [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} {α β : Fin m → D} {C : Finset D} (π : Equiv.Perm D)
    (hw : IsSimpleWitness m a G α β C) :
    IsSimpleWitness m a (G.permAct π) (π.symm ∘ α) (π.symm ∘ β) (C.map π.symm.toEmbedding) := by
  rcases hw with ⟨hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  have himgA : Finset.univ.image (π.symm ∘ α) = (Finset.univ.image α).map π.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨α i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  have himgB : Finset.univ.image (π.symm ∘ β) = (Finset.univ.image β).map π.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨β i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  refine ⟨π.symm.injective.comp hα, π.symm.injective.comp hβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [himgA, himgB, Finset.disjoint_map]; exact hAB
  · rw [himgA, Finset.disjoint_map]; exact hAC
  · rw [himgB, Finset.disjoint_map]; exact hBC
  · rw [permAct_verts, hverts, himgA, himgB, Finset.map_union, Finset.map_union]
  · simpa using hC
  · intro c
    rw [subWeight_permAct, simpleTransversal_map]
    have h1 : π ∘ (π.symm ∘ α) = α := by ext i; simp
    have h2 : π ∘ (π.symm ∘ β) = β := by ext i; simp
    rw [h1, h2]
    exact htrans c
  · intro X hX hXcard hnot
    rw [subWeight_permAct]
    apply hother (X.map π.toEmbedding)
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hx' := hX hx
      rw [permAct_verts] at hx'
      rcases Finset.mem_map.mp hx' with ⟨z, hz, hzx⟩
      have : π x = z := by
        have := congrArg π hzx
        simpa using this.symm
      exact this ▸ hz
    · simpa using hXcard
    · intro c heq
      apply hnot c
      have hmap := congrArg (fun s => s.map π.symm.toEmbedding) heq
      have hL : (X.map π.toEmbedding).map π.symm.toEmbedding = X := by ext z; simp
      rw [hL, simpleTransversal_map] at hmap
      exact hmap
  · intro X hX hXcard
    rw [subWeight_permAct]
    apply hlt (X.map π.toEmbedding)
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hx' := hX hx
      rw [permAct_verts] at hx'
      rcases Finset.mem_map.mp hx' with ⟨z, hz, hzx⟩
      have : π x = z := by
        have := congrArg π hzx
        simpa using this.symm
      exact this ▸ hz
    · simpa using hXcard

theorem isSimple_permAct [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {G : Hypergraph D k d} (π : Equiv.Perm D) (h : IsSimple m a G) :
    IsSimple m a (G.permAct π) := by
  rcases h with ⟨hm, α, β, C, hw⟩
  exact ⟨hm, π.symm ∘ α, π.symm ∘ β, C.map π.symm.toEmbedding, isSimpleWitness_permAct π hw⟩

/-- Re-embedding an `(m, a)`-simple `k`-hypergraph `S` into any vertex set `V` of size at least
`2k` (for `k ≥ 1`) with prescribed paired injections `α', β' : Fin m → D` inside `V`. -/
theorem isSimple_reembed [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {S : Hypergraph D k d} (_hk : 1 ≤ k) (hS : IsSimple m a S)
    {V : Finset D} (hV : 2 * k ≤ V.card)
    {α' β' : Fin m → D} (hα' : Function.Injective α') (hβ' : Function.Injective β')
    (hdisj' : Disjoint (Finset.univ.image α') (Finset.univ.image β'))
    (hA'V : Finset.univ.image α' ⊆ V) (hB'V : Finset.univ.image β' ⊆ V) :
    ∃ (π : Equiv.Perm D) (C' : Finset D),
      (S.permAct π).verts ⊆ V ∧ IsSimpleWitness m a (S.permAct π) α' β' C' := by
  rcases hS with ⟨hm, α, β, C, hw⟩
  rcases hw with ⟨hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  let A := Finset.univ.image α
  let B := Finset.univ.image β
  let A' := Finset.univ.image α'
  let B' := Finset.univ.image β'
  have hAB'sub : A' ∪ B' ⊆ V := Finset.union_subset hA'V hB'V
  have hrem_card : C.card ≤ (V \ (A' ∪ B')).card := by
    rw [Finset.card_sdiff_of_subset hAB'sub, Finset.card_union_of_disjoint hdisj',
        Finset.card_image_of_injective _ hα', Finset.card_image_of_injective _ hβ',
        Finset.card_fin, hC]
    split_ifs <;> omega
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hrem_card
  have hC'V : C' ⊆ V := hC'sub.trans Finset.sdiff_subset
  have hAC' : Disjoint A' C' :=
    Finset.disjoint_left.mpr fun x hxA hxC =>
      (Finset.mem_sdiff.mp (hC'sub hxC)).2 (Finset.mem_union_left _ hxA)
  have hBC' : Disjoint B' C' :=
    Finset.disjoint_left.mpr fun x hxB hxC =>
      (Finset.mem_sdiff.mp (hC'sub hxC)).2 (Finset.mem_union_right _ hxB)
  have hCC' : Nonempty (↥C ≃ ↥C') := by
    rw [← Fintype.card_eq]
    simpa [Fintype.card_coe] using hC'card.symm
  obtain ⟨gC⟩ := hCC'
  -- Build a bijection `f : (A' ∪ B' ∪ C') ≃ (A ∪ B ∪ C)` sending `α' i ↦ α i`, `β' i ↦ β i`,
  -- and `C' ↦ C` via `gC.symm`.
  let eA1 : Fin m ≃ A' :=
    Equiv.ofBijective (fun i : Fin m => (⟨α' i, Finset.mem_image_of_mem α' (Finset.mem_univ i)⟩ :
      ↥A'))
      ⟨fun _ _ h => hα' (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eA2 : Fin m ≃ A :=
    Equiv.ofBijective (fun i : Fin m => (⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩ :
      ↥A))
      ⟨fun _ _ h => hα (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eB1 : Fin m ≃ B' :=
    Equiv.ofBijective (fun i : Fin m => (⟨β' i, Finset.mem_image_of_mem β' (Finset.mem_univ i)⟩ :
      ↥B'))
      ⟨fun _ _ h => hβ' (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eB2 : Fin m ≃ B :=
    Equiv.ofBijective (fun i : Fin m => (⟨β i, Finset.mem_image_of_mem β (Finset.mem_univ i)⟩ :
      ↥B))
      ⟨fun _ _ h => hβ (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eA : A' ≃ A := eA1.symm.trans eA2
  let eB : B' ≃ B := eB1.symm.trans eB2
  have heA : ∀ i : Fin m, (eA ⟨α' i, Finset.mem_image_of_mem α' (Finset.mem_univ i)⟩).1 = α i := by
    intro i
    change (eA2 (eA1.symm (eA1 i))).1 = α i
    rw [eA1.symm_apply_apply]
    rfl
  have heB : ∀ i : Fin m, (eB ⟨β' i, Finset.mem_image_of_mem β' (Finset.mem_univ i)⟩).1 = β i := by
    intro i
    change (eB2 (eB1.symm (eB1 i))).1 = β i
    rw [eB1.symm_apply_apply]
    rfl
  let f : ↥(A' ∪ B' ∪ C') ≃ ↥(A ∪ B ∪ C) :=
    { toFun := fun x =>
        if h1 : x.1 ∈ A' then
          ⟨(eA ⟨x.1, h1⟩).1, Finset.mem_union_left _ (Finset.mem_union_left _ (eA ⟨x.1, h1⟩).2)⟩
        else if h2 : x.1 ∈ B' then
          ⟨(eB ⟨x.1, h2⟩).1, Finset.mem_union_left _ (Finset.mem_union_right _ (eB ⟨x.1, h2⟩).2)⟩
        else
          have h3 : x.1 ∈ C' := by
            rcases Finset.mem_union.mp x.2 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact absurd h1' h1
              · exact absurd h2' h2
            · exact h3
          ⟨(gC.symm ⟨x.1, h3⟩).1, Finset.mem_union_right _ (gC.symm ⟨x.1, h3⟩).2⟩
      invFun := fun y =>
        if h1 : y.1 ∈ A then
          ⟨(eA.symm ⟨y.1, h1⟩).1,
            Finset.mem_union_left _ (Finset.mem_union_left _ (eA.symm ⟨y.1, h1⟩).2)⟩
        else if h2 : y.1 ∈ B then
          ⟨(eB.symm ⟨y.1, h2⟩).1,
            Finset.mem_union_left _ (Finset.mem_union_right _ (eB.symm ⟨y.1, h2⟩).2)⟩
        else
          have h3 : y.1 ∈ C := by
            rcases Finset.mem_union.mp y.2 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact absurd h1' h1
              · exact absurd h2' h2
            · exact h3
          ⟨(gC ⟨y.1, h3⟩).1, Finset.mem_union_right _ (gC ⟨y.1, h3⟩).2⟩
      left_inv := fun x => by
        by_cases h1 : x.1 ∈ A'
        · simp only [dite_eq_left h1, (eA ⟨x.1, h1⟩).2]
          ext; simp
        · by_cases h2 : x.1 ∈ B'
          · have hnotA : (eB ⟨x.1, h2⟩).1 ∉ A :=
              Finset.disjoint_right.mp hAB (eB ⟨x.1, h2⟩).2
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnotA, (eB ⟨x.1, h2⟩).2]
            ext; simp
          · have h3 : x.1 ∈ C' := by
              rcases Finset.mem_union.mp x.2 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact absurd h1' h1
                · exact absurd h2' h2
              · exact h3
            have hnotA : (gC.symm ⟨x.1, h3⟩).1 ∉ A :=
              Finset.disjoint_right.mp hAC (gC.symm ⟨x.1, h3⟩).2
            have hnotB : (gC.symm ⟨x.1, h3⟩).1 ∉ B :=
              Finset.disjoint_right.mp hBC (gC.symm ⟨x.1, h3⟩).2
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hnotA,
              dite_eq_right hnotB]
            ext; simp
      right_inv := fun y => by
        by_cases h1 : y.1 ∈ A
        · simp only [dite_eq_left h1, (eA.symm ⟨y.1, h1⟩).2]
          ext; simp
        · by_cases h2 : y.1 ∈ B
          · have hnotA : (eB.symm ⟨y.1, h2⟩).1 ∉ A' :=
              Finset.disjoint_right.mp hdisj' (eB.symm ⟨y.1, h2⟩).2
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnotA,
              (eB.symm ⟨y.1, h2⟩).2]
            ext; simp
          · have h3 : y.1 ∈ C := by
              rcases Finset.mem_union.mp y.2 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact absurd h1' h1
                · exact absurd h2' h2
              · exact h3
            have hnotA : (gC ⟨y.1, h3⟩).1 ∉ A' :=
              Finset.disjoint_right.mp hAC' (gC ⟨y.1, h3⟩).2
            have hnotB : (gC ⟨y.1, h3⟩).1 ∉ B' :=
              Finset.disjoint_right.mp hBC' (gC ⟨y.1, h3⟩).2
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hnotA,
              dite_eq_right hnotB]
            ext; simp }
  obtain ⟨π, hπ⟩ := exists_perm_extending_finset_equiv f
  have hπα : π.symm ∘ α = α' := by
    ext i
    simp only [Function.comp_apply]
    apply π.injective
    rw [Equiv.apply_symm_apply]
    have hA'i : α' i ∈ A' := Finset.mem_image_of_mem α' (Finset.mem_univ i)
    have hmem : α' i ∈ A' ∪ B' ∪ C' :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hA'i)
    rw [hπ (α' i) hmem]
    simp only [f, Equiv.coe_fn_mk, dite_eq_left hA'i]
    exact (heA i).symm
  have hπβ : π.symm ∘ β = β' := by
    ext i
    simp only [Function.comp_apply]
    apply π.injective
    rw [Equiv.apply_symm_apply]
    have hB'i : β' i ∈ B' := Finset.mem_image_of_mem β' (Finset.mem_univ i)
    have hnotA' : β' i ∉ A' := Finset.disjoint_right.mp hdisj' hB'i
    have hmem : β' i ∈ A' ∪ B' ∪ C' :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hB'i)
    rw [hπ (β' i) hmem]
    simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_left hB'i]
    exact (heB i).symm
  have hπC : C.map π.symm.toEmbedding = C' := by
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hxC' : (gC ⟨c, hc⟩).1 ∈ C' := (gC ⟨c, hc⟩).2
      have hnotA' : (gC ⟨c, hc⟩).1 ∉ A' := Finset.disjoint_right.mp hAC' hxC'
      have hnotB' : (gC ⟨c, hc⟩).1 ∉ B' := Finset.disjoint_right.mp hBC' hxC'
      have hmem : (gC ⟨c, hc⟩).1 ∈ A' ∪ B' ∪ C' := Finset.mem_union_right _ hxC'
      have hπg : π (gC ⟨c, hc⟩).1 = c := by
        rw [hπ _ hmem]
        simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_right hnotB']
        simp
      have : π.symm c = (gC ⟨c, hc⟩).1 := by
        apply π.injective; simpa using hπg.symm
      rw [this]; exact hxC'
    · intro hxC'
      have hnotA' : x ∉ A' := Finset.disjoint_right.mp hAC' hxC'
      have hnotB' : x ∉ B' := Finset.disjoint_right.mp hBC' hxC'
      have hmem : x ∈ A' ∪ B' ∪ C' := Finset.mem_union_right _ hxC'
      refine ⟨(gC.symm ⟨x, hxC'⟩).1, (gC.symm ⟨x, hxC'⟩).2, ?_⟩
      apply π.injective
      rw [Equiv.apply_symm_apply, hπ x hmem]
      simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_right hnotB']
  have hw' := isSimpleWitness_permAct π ⟨hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  rw [hπα, hπβ, hπC] at hw'
  refine ⟨π, C', ?_, hw'⟩
  rw [hw'.2.2.2.2.2.1]
  exact Finset.union_subset (Finset.union_subset hA'V hB'V) hC'V

/-! ### Simplifications and simple families (Definitions 7.6–7.7, Remark 7.8, Lemma 7.10) -/

/-- The set of `m`-subset weights `{Λ_X(G) | G ∈ 𝒢, X ⊆ V(G), |X| = m}`. -/
@[expose] def levelWeights [DecidableEq D] (𝒢 : Set (Hypergraph D k d)) (m : ℕ) :
    Set (Fin d → ℤ) :=
  {w | ∃ G ∈ 𝒢, ∃ X ⊆ G.verts, X.card = m ∧ G.subWeight X = w}

theorem levelWeights_eq [DecidableEq D] (𝒢 : Set (Hypergraph D k d)) (m : ℕ) :
    levelWeights 𝒢 m = {w | ∃ G ∈ 𝒢, ∃ X ⊆ G.verts, X.card = m ∧ G.subWeight X = w} := rfl

theorem mem_levelWeights_iff [DecidableEq D] {𝒢 : Set (Hypergraph D k d)} {m : ℕ}
    {w : Fin d → ℤ} :
    w ∈ levelWeights 𝒢 m ↔ ∃ G ∈ 𝒢, ∃ X ⊆ G.verts, X.card = m ∧ G.subWeight X = w := Iff.rfl

/-- A family `𝒮` of `k`-hypergraphs is a *simplification* of `𝒢` if for every `0 ≤ m ≤ k` and
every `g ∈ ℤ-Sums(levelWeights 𝒢 m)`, `𝒮` contains an `(m, g)`-simple hypergraph
(Definition 7.6). -/
@[expose] def IsSimplification [DecidableEq D] (𝒮 𝒢 : Set (Hypergraph D k d)) : Prop :=
  ∀ m ≤ k, ∀ g ∈ zSums (levelWeights 𝒢 m), ∃ S ∈ 𝒮, IsSimple m g S

/-- A family `𝒮` is *self-simplified* if it is a simplification of itself (Definition 7.7). -/
@[expose] def IsSelfSimplified [DecidableEq D] (𝒮 : Set (Hypergraph D k d)) : Prop :=
  IsSimplification 𝒮 𝒮

/-- A family `𝒮` is *simple for* `ℋ` if `𝒮` is self-simplified and is a simplification of `ℋ`
(Definition 7.7). -/
@[expose] def IsSimpleFamilyFor [DecidableEq D] (𝒮 ℋ : Set (Hypergraph D k d)) : Prop :=
  IsSelfSimplified 𝒮 ∧ IsSimplification 𝒮 ℋ

/-- **Remark 7.8 (`rem:simple family`)**: Iterating any inflationary simplification operator `alg`
from `ℋ` produces a family `⋃ i : ℕ, alg^[i + 1] ℋ` that is simple for `ℋ`. -/
theorem iteratedSimplification_isSimpleFamilyFor [DecidableEq D]
    (alg : Set (Hypergraph D k d) → Set (Hypergraph D k d))
    (halg : ∀ 𝒢, IsSimplification (alg 𝒢) 𝒢)
    (hinc : ∀ 𝒢, 𝒢 ⊆ alg 𝒢)
    (ℋ : Set (Hypergraph D k d)) :
    IsSimpleFamilyFor (⋃ i : ℕ, alg^[i + 1] ℋ) ℋ := by
  let 𝒮 : Set (Hypergraph D k d) := ⋃ i : ℕ, alg^[i + 1] ℋ
  have hmono_iter : ∀ {i j : ℕ}, i ≤ j → alg^[i] ℋ ⊆ alg^[j] ℋ := by
    intro i j hij
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction t with
    | zero => exact Set.Subset.rfl
    | succ t ih =>
      have : i + (t + 1) = (i + t) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
      exact ih.trans (hinc _)
  have hbase : IsSimplification 𝒮 ℋ := by
    intro m hm g hg
    obtain ⟨S, hS, hSsimp⟩ := halg ℋ m hm g hg
    exact ⟨S, Set.mem_iUnion.mpr ⟨0, hS⟩, hSsimp⟩
  refine ⟨?_, hbase⟩
  intro m hm g hg
  rw [mem_zSums_iff_exists_list] at hg
  rcases hg with ⟨l, hl, rfl⟩
  -- Every generator in `l` comes from some `alg^[i + 1] ℋ`; take the max index `N`.
  have hex : ∀ p ∈ l, ∃ i : ℕ, p.2 ∈ levelWeights (alg^[i + 1] ℋ) m := by
    intro p hp
    rcases hl p hp with ⟨G, hG, X, hXV, hXc, hGw⟩
    rcases Set.mem_iUnion.mp hG with ⟨i, hi⟩
    exact ⟨i, G, hi, X, hXV, hXc, hGw⟩
  have hbound : ∃ N : ℕ, ∀ p ∈ l, p.2 ∈ levelWeights (alg^[N + 1] ℋ) m := by
    clear hm hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      obtain ⟨N₁, hN₁⟩ := hex a (by simp)
      obtain ⟨N₂, hN₂⟩ := ih (fun p hp => hex p (by simp [hp]))
      refine ⟨max N₁ N₂, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hN₁ with ⟨G, hG, X, hXV, hXc, hGw⟩
        exact ⟨G, hmono_iter (by omega) hG, X, hXV, hXc, hGw⟩
      · rcases hN₂ p hp with ⟨G, hG, X, hXV, hXc, hGw⟩
        exact ⟨G, hmono_iter (by omega) hG, X, hXV, hXc, hGw⟩
  obtain ⟨N, hN⟩ := hbound
  have hgN : (l.map (fun p => p.1 • p.2)).sum ∈ zSums (levelWeights (alg^[N + 1] ℋ) m) :=
    mem_zSums_iff_exists_list.mpr ⟨l, hN, rfl⟩
  obtain ⟨S, hS, hSsimp⟩ := halg (alg^[N + 1] ℋ) m hm _ hgN
  refine ⟨S, Set.mem_iUnion.mpr ⟨N + 1, ?_⟩, hSsimp⟩
  rw [Function.iterate_succ_apply']
  exact hS

/-- **Lemma 7.10 (`lem:adding_simple_graphs`)**: If `𝒮` is a simple family for `{H}` and
`G ∈ ℤ-Sums(Eq(𝒮))`, then `𝒮` is also a simple family for `{H + G}`. -/
theorem lem_adding_simple_graphs [DecidableEq D]
    {𝒮 : Set (Hypergraph D k d)} {H G : Hypergraph D k d}
    (h𝒮 : IsSimpleFamilyFor 𝒮 {H}) (hG : InZSums (eqClass 𝒮) G) :
    IsSimpleFamilyFor 𝒮 {H + G} := by
  refine ⟨h𝒮.1, ?_⟩
  intro m hm g hg
  -- Show `levelWeights {H + G} m ⊆ zSums (levelWeights 𝒮 m)`.
  have hsub : levelWeights {H + G} m ⊆ zSums (levelWeights 𝒮 m) := by
    rintro w ⟨K, hK, X, _, hXc, rfl⟩
    rw [Set.mem_singleton_iff] at hK
    subst hK
    rw [subWeight_add]
    refine add_mem_zSums ?_ ?_
    · -- `H.subWeight X ∈ zSums (levelWeights 𝒮 m)` because `𝒮` simplifies `{H}`.
      by_cases hXH : X ⊆ H.verts
      · have hHmem : H.subWeight X ∈ zSums (levelWeights ({H} : Set (Hypergraph D k d)) m) :=
          mem_zSums_of_mem ⟨H, Set.mem_singleton H, X, hXH, hXc, rfl⟩
        obtain ⟨S, hS, _, α, β, C, hα, hβ, hAB, hAC, hBC, hverts, _, htrans, _, _⟩ :=
          h𝒮.2 m hm (H.subWeight X) hHmem
        have hAsub : simpleTransversal α β (fun _ => false) ⊆ S.verts := by
          rw [hverts]
          exact (simpleTransversal_subset α β _).trans Finset.subset_union_left
        have hAcard : (simpleTransversal α β (fun _ => false)).card = m :=
          simpleTransversal_card hα hβ hAB _
        have hAw : S.subWeight (simpleTransversal α β (fun _ => false)) = H.subWeight X := by
          simpa using htrans (fun _ => false)
        exact mem_zSums_of_mem ⟨S, hS, simpleTransversal α β (fun _ => false), hAsub, hAcard, hAw⟩
      · rw [subWeight_eq_zero_of_not_subset H hXH]
        exact zero_mem_zSums _
    · -- `G.subWeight X ∈ zSums (levelWeights 𝒮 m)` because `G ∈ ℤ-Sums(Eq(𝒮))`.
      by_cases hXG : X ⊆ G.verts
      · have hloc := locallyZSum_of_inZSums hG X hXG (hXc ▸ hm)
        simpa [levelWeights, hXc] using hloc
      · rw [subWeight_eq_zero_of_not_subset G hXG]
        exact zero_mem_zSums _
  have hg𝒮 : g ∈ zSums (levelWeights 𝒮 m) := by
    have h1 : zSums (levelWeights {H + G} m) ≤ zSums (zSums (levelWeights 𝒮 m) : Set _) :=
      zSums_mono hsub
    rw [zSums_zSums] at h1
    exact h1 hg
  exact h𝒮.1 m hm g hg𝒮

/-! ### Support of a sum (Definition 8.1) -/

/-- A vertex set `V'` *supports* `H` for a family `ℋ` if `H` equals (up to isolated vertices)
a `ℤ`-linear combination of hypergraphs `H_i ∈ Eq(ℋ)` each having `H_i.verts ⊆ V'`
(Definition 8.1). -/
@[expose] def SupportsFor [DecidableEq D] (V' : Finset D) (H : Hypergraph D k d)
    (ℋ : Set (Hypergraph D k d)) : Prop :=
  ∃ l : List (ℤ × Hypergraph D k d),
    (∀ p ∈ l, p.2 ∈ eqClass ℋ ∧ p.2.verts ⊆ V') ∧
    (l.map (fun p : ℤ × Hypergraph D k d => p.1 • p.2)).sum.weight = H.weight

theorem supportsFor_inZSums [DecidableEq D] {V' : Finset D} {H : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h : SupportsFor V' H ℋ) :
    InZSums (eqClass ℋ) H := by
  rcases h with ⟨l, hl, hs⟩
  exact ⟨l, fun p hp => (hl p hp).1, hs⟩

theorem supportsFor_zero [DecidableEq D] (V' : Finset D) (ℋ : Set (Hypergraph D k d)) :
    SupportsFor V' (0 : Hypergraph D k d) ℋ :=
  ⟨[], by simp, by simp⟩

theorem supportsFor_of_mem [DecidableEq D] {V' : Finset D} {H : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (hmem : H ∈ eqClass ℋ) (hsub : H.verts ⊆ V') :
    SupportsFor V' H ℋ :=
  ⟨[(1, H)], by simp [hmem, hsub], by ext e i; simp⟩

theorem supportsFor_of_weight_eq [DecidableEq D] {V' : Finset D} {H₁ H₂ : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h : SupportsFor V' H₁ ℋ) (hw : H₁.weight = H₂.weight) :
    SupportsFor V' H₂ ℋ := by
  rcases h with ⟨l, hl, hs⟩
  exact ⟨l, hl, hs.trans hw⟩

theorem supportsFor_add [DecidableEq D] {V' : Finset D} {H₁ H₂ : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h₁ : SupportsFor V' H₁ ℋ) (h₂ : SupportsFor V' H₂ ℋ) :
    SupportsFor V' (H₁ + H₂) ℋ := by
  rcases h₁ with ⟨l₁, hl₁, hs₁⟩
  rcases h₂ with ⟨l₂, hl₂, hs₂⟩
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hl₁ p hp
    · exact hl₂ p hp
  · ext e i
    simp only [List.map_append, List.sum_append, add_weight, Pi.add_apply]
    rw [congrFun (congrFun hs₁ e) i, congrFun (congrFun hs₂ e) i]

theorem supportsFor_smul [DecidableEq D] {V' : Finset D} (c : ℤ) {H : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h : SupportsFor V' H ℋ) :
    SupportsFor V' (c • H) ℋ := by
  rcases h with ⟨l, hl, hs⟩
  refine ⟨l.map (fun p => (c * p.1, p.2)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hl q hq
  · have hmul : ∀ m : List (ℤ × Hypergraph D k d),
        ((m.map (fun p : ℤ × Hypergraph D k d => (c * p.1, p.2))).map
          (fun p : ℤ × Hypergraph D k d => p.1 • p.2)).sum.weight =
        (c • (m.map (fun p : ℤ × Hypergraph D k d => p.1 • p.2)).sum).weight := by
      intro m
      induction m with
      | nil => ext e i; simp
      | cons q qs ih =>
        ext e i
        simp only [List.map_cons, List.sum_cons, add_weight, smul_weight, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at ih ⊢
        have := congrFun (congrFun ih e) i
        simp only [smul_weight, Pi.smul_apply, smul_eq_mul] at this
        rw [this]; ring
    rw [hmul l]
    ext e i
    simp only [smul_weight, Pi.smul_apply, smul_eq_mul]
    rw [congrFun (congrFun hs e) i]

theorem supportsFor_neg [DecidableEq D] {V' : Finset D} {H : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h : SupportsFor V' H ℋ) :
    SupportsFor V' (-H) ℋ := by
  rw [neg_eq_neg_one_smul]
  exact supportsFor_smul (-1) h

theorem supportsFor_sub [DecidableEq D] {V' : Finset D} {H₁ H₂ : Hypergraph D k d}
    {ℋ : Set (Hypergraph D k d)} (h₁ : SupportsFor V' H₁ ℋ) (h₂ : SupportsFor V' H₂ ℋ) :
    SupportsFor V' (H₁ - H₂) ℋ :=
  supportsFor_add h₁ (supportsFor_neg h₂)

/-! ### Pre-`m`-isolation, proportionality, and vanishing (Def 8.4, Lemmas 8.7 & 8.5) -/

/-- A `k`-hypergraph `H` is *pre-`m`-isolated* (`m ≥ 1`) if it is `(m - 1)`-isolated and there
exists `X ⊆ H.verts` with `|X| ≤ 2 * m - 1` such that `Λ_Y(H) = 0` for every `m`-subset
`Y ⊆ H.verts` not contained in `X` (Definition 8.4). -/
@[expose] def IsPreMIsolated [DecidableEq D] (m : ℕ) (H : Hypergraph D k d) : Prop :=
  H.IsMIsolated (m - 1) ∧
  ∃ X ⊆ H.verts, X.card ≤ 2 * m - 1 ∧
    ∀ Y ⊆ H.verts, Y.card = m → ¬ Y ⊆ X → H.subWeight Y = 0

/-- **Lemma 8.7 (`lem:weights of sums are proportional`)**: For any `k`-hypergraph `H`,
`X ⊆ H.verts` with `|X| = m`, and `m ≤ l ≤ k`:
`∑_{Y ⊆ H.verts, |Y| = l, X ⊆ Y} Λ_Y(H) = choose (k - m) (l - m) • Λ_X(H)`. -/
theorem lem_weights_of_sums_proportional [DecidableEq D] (H : Hypergraph D k d)
    {X : Finset D} {m l : ℕ} (hXV : X ⊆ H.verts) (hXm : X.card = m) (hml : m ≤ l)
    (_hlk : l ≤ k) :
    ∑ Y ∈ (H.verts.powersetCard l).filter (fun Y => X ⊆ Y), H.subWeight Y =
      (Nat.choose (k - m) (l - m) : ℤ) • H.subWeight X := by
  ext i
  simp only [subWeight_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- Swap the two sums and count for each `k`-edge `e ⊇ X` how many `l`-sets `Y` satisfy
  -- `X ⊆ Y ⊆ e`.
  have hswap :
      ∑ Y ∈ (H.verts.powersetCard l).filter (fun Y => X ⊆ Y),
        ∑ e ∈ (H.verts.powersetCard k).filter (fun e => Y ⊆ e), H.weight e i =
      ∑ e ∈ (H.verts.powersetCard k).filter (fun e => X ⊆ e),
        (((H.verts.powersetCard l).filter (fun Y => X ⊆ Y ∧ Y ⊆ e)).card : ℤ) *
          H.weight e i := by
    have h1 :
        ∑ Y ∈ (H.verts.powersetCard l).filter (fun Y => X ⊆ Y),
          ∑ e ∈ (H.verts.powersetCard k).filter (fun e => Y ⊆ e), H.weight e i =
        ∑ Y ∈ (H.verts.powersetCard l).filter (fun Y => X ⊆ Y),
          ∑ e ∈ (H.verts.powersetCard k).filter (fun e => X ⊆ e),
            if Y ⊆ e then H.weight e i else 0 := by
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hXY : X ⊆ Y := (Finset.mem_filter.mp hY).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨he, hYe⟩ => ⟨⟨he, hXY.trans hYe⟩, hYe⟩, fun ⟨⟨he, _⟩, hYe⟩ => ⟨he, hYe⟩⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : ((H.verts.powersetCard l).filter (fun Y => X ⊆ Y)).filter (fun Y => Y ⊆ e) =
        (H.verts.powersetCard l).filter (fun Y => X ⊆ Y ∧ Y ⊆ e) := by
      ext Y
      simp [Finset.mem_filter, and_assoc]
    rw [hfilt]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heV : e ⊆ H.verts := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
  have hek : e.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hXe : X ⊆ e := (Finset.mem_filter.mp he).2
  have hcard :
      ((H.verts.powersetCard l).filter (fun Y => X ⊆ Y ∧ Y ⊆ e)).card =
        Nat.choose (k - m) (l - m) := by
    have hbij :
        ((H.verts.powersetCard l).filter (fun Y => X ⊆ Y ∧ Y ⊆ e)).card =
          ((e \ X).powersetCard (l - m)).card := by
      refine Finset.card_bij (fun Y _ => Y \ X) ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hY
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset_sdiff hY.2.2 Finset.Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hY.2.1, hY.1.2, hXm]⟩
      · intro Y₁ hY₁ Y₂ hY₂ heq
        simp only [Finset.mem_filter] at hY₁ hY₂
        rw [← Finset.union_sdiff_of_subset hY₁.2.1, ← Finset.union_sdiff_of_subset hY₂.2.1, heq]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint X U :=
          Finset.disjoint_left.mpr fun x hxX hxU => (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxX
        refine ⟨X ∪ U, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          have hUe : U ⊆ e := hU.1.trans Finset.sdiff_subset
          refine ⟨⟨Finset.union_subset hXV (hUe.trans heV), ?_⟩,
            Finset.subset_union_left, Finset.union_subset hXe hUe⟩
          rw [Finset.card_union_of_disjoint hdisj, hXm, hU.2]; omega
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hnot⟩
            · exact absurd hx hnot
            · exact hx
          · intro hx
            exact ⟨Or.inr hx, fun h => Finset.disjoint_left.mp hdisj h hx⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hXe, hek, hXm]
  rw [hcard]

/-- **Lemma 8.5 (`lem:small k-1-isolated graphs vanish`)**: For `1 ≤ m ≤ k`, every
pre-`m`-isolated `k`-hypergraph is `m`-isolated. -/
theorem lem_small_isolated_vanish [DecidableEq D] [Infinite D] {m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) {H : Hypergraph D k d} (hpre : H.IsPreMIsolated m) :
    H.IsMIsolated m := by
  rcases hpre with ⟨hisol, X, hXV, hXcard, hout⟩
  -- Pad `H` if necessary so that `H'` has at least `2m - 1` vertices containing `X`.
  obtain ⟨V, hHV, hVcard⟩ := exists_superset_card H.verts (2 * m - 1)
  let H' : Hypergraph D k d := H.padVerts V hHV
  have hsubw : ∀ Z : Finset D, H'.subWeight Z = H.subWeight Z :=
    fun Z => subWeight_eq_of_weight_eq (padVerts_weight H V hHV) Z
  have hXV' : X ⊆ V := hXV.trans hHV
  have hXle : 2 * m - 1 - X.card ≤ (V \ X).card := by
    rw [Finset.card_sdiff_of_subset hXV', hVcard]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hXle
  let A : Finset D := X ∪ T
  have hdisjXT : Disjoint X T :=
    Finset.disjoint_left.mpr fun x hxX hxT => (Finset.mem_sdiff.mp (hTsub hxT)).2 hxX
  have hAV : A ⊆ V := Finset.union_subset hXV' (hTsub.trans Finset.sdiff_subset)
  have hAcard : A.card = 2 * (m - 1) + 1 := by
    rw [Finset.card_union_of_disjoint hdisjXT, hTcard]; omega
  -- Apply `reductionMatrix_int_eq_zero` to `H'.subWeight` on `A`.
  have hAzero : ∀ B ⊆ A, B.card = (m - 1) + 1 → H'.subWeight B = 0 := by
    apply reductionMatrix_int_eq_zero hAcard
    intro Z hZA hZcard
    have hZV : Z ⊆ H'.verts := hZA.trans hAV
    have hprop := lem_weights_of_sums_proportional H' hZV hZcard (by omega) hmk
    have hisolZ : H'.subWeight Z = 0 := by
      rw [hsubw]
      exact isMIsolated_iff_all.mp hisol Z (le_of_eq hZcard)
    rw [hisolZ, smul_zero] at hprop
    have hm_eq : (m - 1) + 1 = m := by omega
    rw [hm_eq]
    rw [← hprop]
    -- Every `m`-subset `B ⊆ V` not in `A` is not in `X`, so `H'.subWeight B = 0`.
    refine Finset.sum_subset ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
      exact ⟨⟨hB.1.1.trans hAV, hB.1.2⟩, hB.2⟩
    · intro B hB hnotA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB hnotA
      rw [hsubw]
      by_cases hBH : B ⊆ H.verts
      · apply hout B hBH hB.1.2
        intro hBX
        exact hnotA ⟨⟨hBX.trans Finset.subset_union_left, hB.1.2⟩, hB.2⟩
      · exact subWeight_eq_zero_of_not_subset H hBH
  -- Conclude `H.IsMIsolated m`.
  intro Y hYV hYle
  rcases Nat.lt_or_eq_of_le hYle with hlt | heq
  · exact hisol Y hYV (by omega)
  · by_cases hYX : Y ⊆ X
    · rw [← hsubw Y]
      exact hAzero Y (hYX.trans Finset.subset_union_left) (by omega)
    · exact hout Y hYV heq hYX

/-! ### Cut and enrich operations (Definition 8.8 & Lemma 8.9) -/

/-- The `X`-cut of a `k`-hypergraph `H`: a `(k - |X|)`-hypergraph on `H.verts \ X` whose weight
on `e` is `H.weight (e ∪ X)` (Definition 8.8). -/
@[expose] def cut [DecidableEq D] (H : Hypergraph D k d) (X : Finset D) :
    Hypergraph D (k - X.card) d where
  verts := H.verts \ X
  weight e := if e.card = k - X.card ∧ e ⊆ H.verts \ X then H.weight (e ∪ X) else 0
  weight_eq_zero e he := by
    rcases he with hcard | hsub
    · simp [hcard]
    · simp [hsub]

/-- Enriching a `k`-hypergraph `F` with a vertex set `X` (disjoint from `F.verts`): the minimal
`(k + |X|)`-hypergraph whose `X`-cut is `F` (Definition 8.8). -/
@[expose] def enrich [DecidableEq D] (F : Hypergraph D k d) (X : Finset D) :
    Hypergraph D (k + X.card) d where
  verts := F.verts ∪ X
  weight e := if e.card = k + X.card ∧ X ⊆ e ∧ e \ X ⊆ F.verts then F.weight (e \ X) else 0
  weight_eq_zero e he := by
    rcases he with hcard | hsub
    · simp [hcard]
    · split_ifs with h
      · exfalso
        apply hsub
        intro x hx
        by_cases hxX : x ∈ X
        · exact Finset.mem_union_right _ hxX
        · exact Finset.mem_union_left _ (h.2.2 (Finset.mem_sdiff.mpr ⟨hx, hxX⟩))
      · rfl

@[simp] theorem cut_verts [DecidableEq D] (H : Hypergraph D k d) (X : Finset D) :
    (H.cut X).verts = H.verts \ X := rfl

@[simp] theorem enrich_verts [DecidableEq D] (F : Hypergraph D k d) (X : Finset D) :
    (F.enrich X).verts = F.verts ∪ X := rfl

theorem cut_enrich_weight [DecidableEq D] {F : Hypergraph D k d} {X : Finset D}
    (hdisj : Disjoint F.verts X) (e : Finset D) :
    ((F.enrich X).cut X).weight e = F.weight e := by
  simp only [cut, enrich, Nat.add_sub_cancel]
  have hverts : (F.verts ∪ X) \ X = F.verts := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact hx
      · exact absurd hx hnot
    · intro hx
      exact ⟨Or.inl hx, fun h => Finset.disjoint_left.mp hdisj hx h⟩
  rw [hverts]
  by_cases h : e.card = k ∧ e ⊆ F.verts
  · have hdisj_e : Disjoint e X := hdisj.mono_left h.2
    have hcard : (e ∪ X).card = k + X.card := by
      rw [Finset.card_union_of_disjoint hdisj_e, h.1]
    have hsdiff : (e ∪ X) \ X = e := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hnot⟩
        · exact hx
        · exact absurd hx hnot
      · intro hx
        exact ⟨Or.inl hx, fun hX => Finset.disjoint_left.mp hdisj_e hx hX⟩
    simp [h.1, h.2, hcard, hsdiff]
  · simp only [h, ↓reduceIte]
    have : e.card ≠ k ∨ ¬ e ⊆ F.verts := by tauto
    exact (F.weight_eq_zero e this).symm

/-- **Lemma 8.9 (`lem:isolation_down`)**: For any `X ⊆ H.verts` with `|X| < k` and any
`Y ⊆ H.verts` disjoint from `X`, `Λ_{Y ∪ X}(H) = Λ_Y(H.cut X)`. In particular, if `H` is
`l`-isolated and `|X| ≤ l`, then `H.cut X` is `(l - |X|)`-isolated. -/
theorem lem_isolation_down [DecidableEq D] (H : Hypergraph D k d) {X Y : Finset D}
    (hXV : X ⊆ H.verts) (hXk : X.card < k) (_hYV : Y ⊆ H.verts) (hdisj : Disjoint Y X) :
    (H.cut X).subWeight Y = H.subWeight (Y ∪ X) := by
  rw [subWeight_eq, subWeight_eq]
  refine Finset.sum_bij (fun e' _ => e' ∪ X) ?_ ?_ ?_ ?_
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, cut_verts] at he' ⊢
    have hdisj_e' : Disjoint e' X :=
      Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (he'.1.1 hx)).2
    refine ⟨⟨Finset.union_subset (he'.1.1.trans Finset.sdiff_subset) hXV, ?_⟩,
      Finset.union_subset_union he'.2 Finset.Subset.rfl⟩
    rw [Finset.card_union_of_disjoint hdisj_e', he'.1.2]; omega
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard, cut_verts] at he₁ he₂
    have h1 : Disjoint e₁ X :=
      Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (he₁.1.1 hx)).2
    have h2 : Disjoint e₂ X :=
      Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (he₂.1.1 hx)).2
    ext x
    have hmem := Finset.ext_iff.mp heq x
    simp only [Finset.mem_union] at hmem
    constructor
    · intro hx
      have hxnot : x ∉ X := Finset.disjoint_left.mp h1 hx
      exact (hmem.mp (Or.inl hx)).resolve_right hxnot
    · intro hx
      have hxnot : x ∉ X := Finset.disjoint_left.mp h2 hx
      exact (hmem.mpr (Or.inl hx)).resolve_right hxnot
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_powersetCard, cut_verts] at he ⊢
    have hXe : X ⊆ e := Finset.subset_union_right.trans he.2
    have hYe : Y ⊆ e := Finset.subset_union_left.trans he.2
    refine ⟨e \ X, ?_, Finset.sdiff_union_of_subset hXe⟩
    refine ⟨⟨Finset.sdiff_subset_sdiff he.1.1 Finset.Subset.rfl, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hXe, he.1.2]
    · intro y hy
      exact Finset.mem_sdiff.mpr ⟨hYe hy, Finset.disjoint_left.mp hdisj hy⟩
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, cut_verts] at he'
    simp [cut, he'.1.1, he'.1.2]

theorem isMIsolated_cut [DecidableEq D] {H : Hypergraph D k d} {X : Finset D} {l : ℕ}
    (hXV : X ⊆ H.verts) (hXk : X.card < k) (hXl : X.card ≤ l) (hisol : H.IsMIsolated l) :
    (H.cut X).IsMIsolated (l - X.card) := by
  intro Y hYV hYle
  have hYsub : Y ⊆ H.verts := hYV.trans Finset.sdiff_subset
  have hdisj : Disjoint Y X :=
    Finset.disjoint_left.mpr fun y hy => (Finset.mem_sdiff.mp (hYV hy)).2
  rw [lem_isolation_down H hXV hXk hYsub hdisj]
  apply hisol (Y ∪ X) (Finset.union_subset hYsub hXV)
  rw [Finset.card_union_of_disjoint hdisj]
  omega

end Hypergraph

end Papers.arxiv_2109_03025
