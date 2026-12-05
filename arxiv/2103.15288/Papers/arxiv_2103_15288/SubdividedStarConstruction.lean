module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.ExtremalFamilies

/-!
# Canonical Subdivided-Star Construction and Equivalence (`arXiv:2103.15288v1`)

Explicit construction (under standard Lean axioms) of the canonical subdivided-star graph
`subdividedStarGraph n γ` on `Fin n` for Section 3 Definition 3.1(iii) and Figure 3
(``) of Chang Liu and Jianping Li, *Sharp bounds on the zeroth-order general Randić
index of trees in terms of domination number* (`Zeroth-order.tex`,
`arXiv:2103.15288v1`), together with the exact isomorphism characterization of `InTreeFamilyF3`,
its zeroth-order general Randić index evaluation `boundF3 n γ α`, and concrete witnesses.

## Main declarations

- `Papers.arxiv_2103_15288.subdividedStarGraph`,
  `Papers.arxiv_2103_15288.instDecidableRelSubdividedStarGraphAdj`,
  `Papers.arxiv_2103_15288.subdividedStarGraph_adj`,
  `Papers.arxiv_2103_15288.degree_subdividedStarGraph`.
- `Papers.arxiv_2103_15288.inTreeFamilyF3_subdividedStarGraph`,
  `Papers.arxiv_2103_15288.inTreeFamilyF3_iff_iso_subdividedStarGraph`,
  `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3`.
- `Papers.arxiv_2103_15288.inTreeFamilyF3_pathGraph_two`,
  `Papers.arxiv_2103_15288.inTreeFamilyF3_pathGraph_three`,
  `Papers.arxiv_2103_15288.inTreeFamilyF3_pathGraph_four`,
  `Papers.arxiv_2103_15288.inTreeFamilyF3_subdividedStarGraph_six_two`,
  `Papers.arxiv_2103_15288.inTreeFamilyF3_subdividedStarGraph_seven_three`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Definition 3.1(iii) & Figure 3 (``, lines 247, 487–492):
    `subdividedStarGraph`, `inTreeFamilyF3_subdividedStarGraph`,
    `inTreeFamilyF3_iff_iso_subdividedStarGraph`,
    `genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3`.
  - Section 3, Theorem 3.3 proof lines 501–502 ($P_2, P_3, P_4$):
    `inTreeFamilyF3_pathGraph_two`, `inTreeFamilyF3_pathGraph_three`,
    `inTreeFamilyF3_pathGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Canonical Subdivided-Star Graph (``) -/

/-- The canonical subdivided-star graph on `Fin n` with parameter `γ`, obtained from the star on
center `0` and leaves `1, …, n - γ` by attaching a pendant edge from `i` to `n - γ + i` for each
`1 ≤ i ≤ γ - 1`. -/
def subdividedStarGraph (n γ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ n - γ) ∨
       (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n - γ) ∨
       (1 ≤ u.1 ∧ u.1 ≤ γ - 1 ∧ v.1 = n - γ + u.1) ∨
       (1 ≤ v.1 ∧ v.1 ≤ γ - 1 ∧ u.1 = n - γ + v.1))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by
      rcases h.2 with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem subdividedStarGraph_adj {n γ : ℕ} {u v : Fin n} :
    (subdividedStarGraph n γ).Adj u v ↔
      u ≠ v ∧
        ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ n - γ) ∨
         (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n - γ) ∨
         (1 ≤ u.1 ∧ u.1 ≤ γ - 1 ∧ v.1 = n - γ + u.1) ∨
         (1 ≤ v.1 ∧ v.1 ≤ γ - 1 ∧ u.1 = n - γ + v.1)) := Iff.rfl

/-- Decidability of adjacency in `subdividedStarGraph n γ`. -/
instance instDecidableRelSubdividedStarGraphAdj (n γ : ℕ) :
    DecidableRel (subdividedStarGraph n γ).Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧
      ((u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ n - γ) ∨
       (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n - γ) ∨
       (1 ≤ u.1 ∧ u.1 ≤ γ - 1 ∧ v.1 = n - γ + u.1) ∨
       (1 ≤ v.1 ∧ v.1 ≤ γ - 1 ∧ u.1 = n - γ + v.1)))
    subdividedStarGraph_adj.symm

private lemma card_fin_filter_Icc {n a b : ℕ} (hb : b < n) :
    (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 ≤ b).card = b + 1 - a := by
  have himg : ((Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 ≤ b).image Fin.val) =
      Finset.Icc a b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]

private lemma neighborFinset_subdividedStar_zero {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (h2γ : 2 * γ ≤ n) :
    (subdividedStarGraph n γ).neighborFinset ⟨0, by omega⟩ =
      Finset.univ.filter fun v : Fin n ↦ 1 ≤ v.1 ∧ v.1 ≤ n - γ := by
  ext v
  simp only [mem_neighborFinset, subdividedStarGraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and, ne_eq, Fin.ext_iff]
  dsimp
  omega

private lemma neighborFinset_subdividedStar_armMid {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (h2γ : 2 * γ ≤ n) {u : Fin n} (hu1 : 1 ≤ u.1) (hu2 : u.1 ≤ γ - 1) :
    (subdividedStarGraph n γ).neighborFinset u =
      {⟨0, by omega⟩, ⟨n - γ + u.1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, subdividedStarGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  omega

private lemma neighborFinset_subdividedStar_directLeaf {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    {u : Fin n} (hu1 : γ ≤ u.1) (hu2 : u.1 ≤ n - γ) :
    (subdividedStarGraph n γ).neighborFinset u = {⟨0, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, subdividedStarGraph_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

private lemma neighborFinset_subdividedStar_armLeaf {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (h2γ : 2 * γ ≤ n) {u : Fin n} (hu : n - γ + 1 ≤ u.1) :
    (subdividedStarGraph n γ).neighborFinset u = {⟨u.1 - (n - γ), by omega⟩} := by
  ext v
  have hult : u.1 < n := u.2
  simp only [mem_neighborFinset, subdividedStarGraph_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

/-- Vertex degrees in `subdividedStarGraph n γ` for `2 ≤ n`, `1 ≤ γ`, and `2 * γ ≤ n`: center `0`
has degree `n - γ`, arm midpoints `1 ≤ u.1 ≤ γ - 1` have degree `2`, and all remaining vertices
have degree `1`. -/
theorem degree_subdividedStarGraph {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ) (h2γ : 2 * γ ≤ n)
    (u : Fin n) :
    (subdividedStarGraph n γ).degree u =
      if u.1 = 0 then n - γ else if u.1 ≤ γ - 1 then 2 else 1 := by
  rw [← (subdividedStarGraph n γ).card_neighborFinset_eq_degree]
  by_cases h0 : u.1 = 0
  · simp only [h0, ↓reduceIte]
    have hu : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [hu, neighborFinset_subdividedStar_zero hn hγ h2γ, card_fin_filter_Icc (by omega)]
    omega
  · simp only [h0, ↓reduceIte]
    by_cases hmid : u.1 ≤ γ - 1
    · simp only [hmid, ↓reduceIte]
      rw [neighborFinset_subdividedStar_armMid hn hγ h2γ (by omega) hmid]
      refine Finset.card_pair ?_
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · simp only [hmid, ↓reduceIte]
      by_cases hdir : u.1 ≤ n - γ
      · rw [neighborFinset_subdividedStar_directLeaf hn hγ (by omega) hdir, Finset.card_singleton]
      · rw [neighborFinset_subdividedStar_armLeaf hn hγ h2γ (by omega), Finset.card_singleton]

private lemma sum_fin_split_three {M : Type*} [AddCommMonoid M] {n γ : ℕ} (hn : 2 ≤ n)
    (hγ : 1 ≤ γ) (h2γ : 2 * γ ≤ n) (f : Fin n → M) (c₀ c₂ c₁ : M)
    (hf0 : f ⟨0, by omega⟩ = c₀)
    (hf2 : ∀ u : Fin n, 1 ≤ u.1 → u.1 ≤ γ - 1 → f u = c₂)
    (hf1 : ∀ u : Fin n, γ ≤ u.1 → f u = c₁) :
    ∑ u : Fin n, f u = c₀ + (γ - 1) • c₂ + (n - γ) • c₁ := by
  let S₀ : Finset (Fin n) := {⟨0, by omega⟩}
  let S₂ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.1 ∧ u.1 ≤ γ - 1
  let S₁ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ γ ≤ u.1 ∧ u.1 ≤ n - 1
  have hd02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu0 hu2
    have h0 : u.1 = 0 := congrArg Fin.val (Finset.mem_singleton.mp hu0)
    have h2 := (Finset.mem_filter.mp hu2).2.1
    omega
  have hd021 : Disjoint (S₀ ∪ S₂) S₁ := by
    rw [Finset.disjoint_left]
    intro u hu02 hu1
    have h1 := (Finset.mem_filter.mp hu1).2.1
    rcases Finset.mem_union.mp hu02 with hu0 | hu2
    · have h0 : u.1 = 0 := congrArg Fin.val (Finset.mem_singleton.mp hu0)
      omega
    · have h2 := (Finset.mem_filter.mp hu2).2.2
      omega
  have hunion : S₀ ∪ S₂ ∪ S₁ = Finset.univ := by
    ext u
    have hult : u.1 < n := u.2
    simp only [S₀, S₂, S₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, Fin.ext_iff]
    omega
  rw [← hunion, Finset.sum_union hd021, Finset.sum_union hd02]
  have hs0 : ∑ u ∈ S₀, f u = c₀ := by rw [Finset.sum_singleton, hf0]
  have hs2 : ∑ u ∈ S₂, f u = (γ - 1) • c₂ := by
    rw [Finset.sum_congr rfl fun u hu ↦ hf2 u (Finset.mem_filter.mp hu).2.1
      (Finset.mem_filter.mp hu).2.2, Finset.sum_const,
      show S₂.card = γ - 1 from by
        change (Finset.univ.filter _).card = γ - 1
        rw [card_fin_filter_Icc (by omega)]; omega]
  have hs1 : ∑ u ∈ S₁, f u = (n - γ) • c₁ := by
    rw [Finset.sum_congr rfl fun u hu ↦ hf1 u (Finset.mem_filter.mp hu).2.1,
      Finset.sum_const,
      show S₁.card = n - γ from by
        change (Finset.univ.filter _).card = n - γ
        rw [card_fin_filter_Icc (by omega)]; omega]
  rw [hs0, hs2, hs1]

private lemma isTree_subdividedStarGraph {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ) (h2γ : 2 * γ ≤ n) :
    (subdividedStarGraph n γ).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [(subdividedStarGraph n γ).connected_iff_exists_forall_reachable]
    refine ⟨⟨0, by omega⟩, fun u ↦ ?_⟩
    by_cases h0 : u.1 = 0
    · exact (Fin.ext h0 : u = ⟨0, by omega⟩) ▸ Reachable.refl _
    · by_cases hle : u.1 ≤ n - γ
      · refine Adj.reachable (subdividedStarGraph_adj.mpr ⟨fun heq ↦ ?_,
          Or.inl ⟨rfl, by omega, hle⟩⟩)
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      · let m : Fin n := ⟨u.1 - (n - γ), by omega⟩
        have h1 : (subdividedStarGraph n γ).Adj ⟨0, by omega⟩ m :=
          subdividedStarGraph_adj.mpr ⟨fun heq ↦ by
              have hval := congrArg Fin.val heq; dsimp [m] at hval; omega,
            Or.inl ⟨rfl, by dsimp [m]; omega, by dsimp [m]; omega⟩⟩
        have h2 : (subdividedStarGraph n γ).Adj m u :=
          subdividedStarGraph_adj.mpr ⟨fun heq ↦ by
              have hval := congrArg Fin.val heq; dsimp [m] at hval; omega,
            Or.inr (Or.inr (Or.inl ⟨by dsimp [m]; omega, by dsimp [m]; omega,
              by dsimp [m]; omega⟩))⟩
        exact h1.reachable.trans h2.reachable
  · have hsum : ∑ u : Fin n, (subdividedStarGraph n γ).degree u = 2 * (n - 1) := by
      rw [sum_fin_split_three hn hγ h2γ _ (n - γ) 2 1
        (by rw [degree_subdividedStarGraph hn hγ h2γ]; simp)
        (fun u hu1 hu2 ↦ by
          have hne : u.1 ≠ 0 := by omega
          simp [degree_subdividedStarGraph hn hγ h2γ, hne, hu2])
        (fun u hu1 ↦ by
          have hne : u.1 ≠ 0 := by omega
          have hnle : ¬(u.1 ≤ γ - 1) := by omega
          simp [degree_subdividedStarGraph hn hγ h2γ, hne, hnle])]
      simp only [smul_eq_mul]
      omega
    have hedg := (subdividedStarGraph n γ).sum_degrees_eq_twice_card_edges
    have hcard_edg : (subdividedStarGraph n γ).edgeFinset.card = n - 1 := by omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← Set.toFinset_card]
    change (subdividedStarGraph n γ).edgeFinset.card + 1 = n
    omega

private lemma dominationNumber_subdividedStarGraph {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (h2γ : 2 * γ ≤ n) :
    (subdividedStarGraph n γ).dominationNumber = γ := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 0 ≤ v.1 ∧ v.1 ≤ γ - 1
    have hD_dom : (subdividedStarGraph n γ).IsDominatingSet (D : Set (Fin n)) := by
      intro u hu
      have hun : ¬(u.1 ≤ γ - 1) := fun hle ↦
        hu (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hle⟩))
      by_cases hdir : u.1 ≤ n - γ
      · refine ⟨⟨0, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩),
          subdividedStarGraph_adj.mpr ⟨fun heq ↦ ?_, Or.inr (Or.inl ⟨rfl, by omega, hdir⟩)⟩⟩
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      · let m : Fin n := ⟨u.1 - (n - γ), by omega⟩
        have hmD : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by
          dsimp [m]; omega⟩
        refine ⟨m, Finset.mem_coe.mpr hmD, subdividedStarGraph_adj.mpr ⟨fun heq ↦ ?_,
          Or.inr (Or.inr (Or.inr ⟨by dsimp [m]; omega, by dsimp [m]; omega,
            by dsimp [m]; omega⟩))⟩⟩
        have hval := congrArg Fin.val heq; dsimp [m] at hval; omega
    have hD_card : D.card = γ := by
      dsimp only [D]
      rw [card_fin_filter_Icc (by omega)]
      omega
    exact ((subdividedStarGraph n γ).dominationNumber_le_of_isDominatingSet hD_dom).trans_eq
      hD_card
  · obtain ⟨S, hS_dom, hS_card⟩ :=
      (subdividedStarGraph n γ).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hS_card]
    let rep : Fin γ → Fin n := fun k ↦
      if k.1 = 0 then
        if (⟨0, by omega⟩ : Fin n) ∈ S then ⟨0, by omega⟩ else ⟨γ, by omega⟩
      else
        if (⟨k.1, by omega⟩ : Fin n) ∈ S then ⟨k.1, by omega⟩ else ⟨n - γ + k.1, by omega⟩
    have hrep_mem : ∀ k : Fin γ, rep k ∈ S := fun k ↦ by
      dsimp only [rep]
      split_ifs with hk0 h0S hkS
      · exact h0S
      · by_contra hgS
        obtain ⟨z, hzS, hgz⟩ := hS_dom ⟨γ, by omega⟩ (Finset.mem_coe.not.mpr hgS)
        have hmem : z ∈ (subdividedStarGraph n γ).neighborFinset ⟨γ, by omega⟩ :=
          (mem_neighborFinset _ _ _).mpr hgz
        rw [neighborFinset_subdividedStar_directLeaf hn hγ le_rfl (by dsimp; omega),
          Finset.mem_singleton] at hmem
        exact h0S (hmem ▸ Finset.mem_coe.mp hzS)
      · exact hkS
      · by_contra hpS
        obtain ⟨z, hzS, hpz⟩ := hS_dom ⟨n - γ + k.1, by omega⟩ (Finset.mem_coe.not.mpr hpS)
        have hmem : z ∈ (subdividedStarGraph n γ).neighborFinset ⟨n - γ + k.1, by omega⟩ :=
          (mem_neighborFinset _ _ _).mpr hpz
        rw [neighborFinset_subdividedStar_armLeaf hn hγ h2γ (by dsimp; omega),
          Finset.mem_singleton] at hmem
        have hzk : z = ⟨k.1, by omega⟩ := by
          ext; rw [hmem]; dsimp; omega
        exact hkS (hzk ▸ Finset.mem_coe.mp hzS)
    have hrep_inj : Function.Injective rep := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [rep] at hval
      ext
      split_ifs at hval <;> dsimp at hval <;> omega
    calc γ = (Finset.univ : Finset (Fin γ)).card := (Finset.card_fin γ).symm
      _ = (Finset.univ.image rep).card := (Finset.card_image_of_injective _ hrep_inj).symm
      _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact hrep_mem k

/-- For `2 ≤ n`, `1 ≤ γ`, and `2 * γ ≤ n`, the canonical graph `subdividedStarGraph n γ` belongs to
`InTreeFamilyF3`. -/
theorem inTreeFamilyF3_subdividedStarGraph {n γ : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
    (h2γ : 2 * γ ≤ n) :
    InTreeFamilyF3 (subdividedStarGraph n γ) n γ := by
  rw [inTreeFamilyF3_iff]
  let c : Fin n := ⟨0, by omega⟩
  refine ⟨isTree_subdividedStarGraph hn hγ h2γ, hn, Fintype.card_fin n,
    dominationNumber_subdividedStarGraph hn hγ h2γ, c, ?_, ?_, ?_, ?_⟩
  · simp [degree_subdividedStarGraph hn hγ h2γ, c]
  · intro u hadj
    have hmem : u ∈ (subdividedStarGraph n γ).neighborFinset c :=
      (mem_neighborFinset _ _ _).mpr hadj
    rw [neighborFinset_subdividedStar_zero hn hγ h2γ, Finset.mem_filter] at hmem
    have hu0 : u.1 ≠ 0 := by omega
    by_cases hmid : u.1 ≤ γ - 1
    · right
      let w : Fin n := ⟨n - γ + u.1, by omega⟩
      have hw0 : w.1 ≠ 0 := by dsimp [w]; omega
      have hwm : ¬(w.1 ≤ γ - 1) := by dsimp [w]; omega
      refine ⟨by simp [degree_subdividedStarGraph hn hγ h2γ, hu0, hmid], w,
        fun heq ↦ by have hval := congrArg Fin.val heq; dsimp [w, c] at hval; omega,
        subdividedStarGraph_adj.mpr ⟨fun heq ↦ by
            have hval := congrArg Fin.val heq; dsimp [w] at hval; omega,
          Or.inr (Or.inr (Or.inl ⟨hmem.2.1, hmid, rfl⟩))⟩,
        by simp [degree_subdividedStarGraph hn hγ h2γ, hw0, hwm]⟩
    · left
      simp [degree_subdividedStarGraph hn hγ h2γ, hu0, hmid]
  · have hset : (Finset.univ.filter fun u : Fin n ↦
        (subdividedStarGraph n γ).Adj c u ∧ (subdividedStarGraph n γ).degree u = 2) =
        Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.1 ∧ u.1 ≤ γ - 1 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hdeg⟩
        have hmem : u ∈ (subdividedStarGraph n γ).neighborFinset c :=
          (mem_neighborFinset _ _ _).mpr hadj
        rw [neighborFinset_subdividedStar_zero hn hγ h2γ, Finset.mem_filter] at hmem
        have hu0 : u.1 ≠ 0 := by omega
        rw [degree_subdividedStarGraph hn hγ h2γ] at hdeg
        simp only [hu0, ↓reduceIte] at hdeg
        split_ifs at hdeg with hmid
        · exact ⟨hmem.2.1, hmid⟩
        · omega
      · rintro ⟨hu1, hu2⟩
        have hu0 : u.1 ≠ 0 := by omega
        exact ⟨subdividedStarGraph_adj.mpr ⟨fun heq ↦ by
              have hval := congrArg Fin.val heq; dsimp [c] at hval; omega,
            Or.inl ⟨rfl, hu1, by omega⟩⟩,
          by simp [degree_subdividedStarGraph hn hγ h2γ, hu0, hu2]⟩
    rw [hset, card_fin_filter_Icc (by omega)]
    omega
  · have hset : (Finset.univ.filter fun u : Fin n ↦
        (subdividedStarGraph n γ).Adj c u ∧ (subdividedStarGraph n γ).degree u = 1) =
        Finset.univ.filter fun u : Fin n ↦ γ ≤ u.1 ∧ u.1 ≤ n - γ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hdeg⟩
        have hmem : u ∈ (subdividedStarGraph n γ).neighborFinset c :=
          (mem_neighborFinset _ _ _).mpr hadj
        rw [neighborFinset_subdividedStar_zero hn hγ h2γ, Finset.mem_filter] at hmem
        have hu0 : u.1 ≠ 0 := by omega
        rw [degree_subdividedStarGraph hn hγ h2γ] at hdeg
        simp only [hu0, ↓reduceIte] at hdeg
        split_ifs at hdeg with hmid
        · omega
        · exact ⟨by omega, hmem.2.2⟩
      · rintro ⟨hu1, hu2⟩
        have hu0 : u.1 ≠ 0 := by omega
        have hnmid : ¬(u.1 ≤ γ - 1) := by omega
        exact ⟨subdividedStarGraph_adj.mpr ⟨fun heq ↦ by
              have hval := congrArg Fin.val heq; dsimp [c] at hval; omega,
            Or.inl ⟨rfl, by omega, hu2⟩⟩,
          by simp [degree_subdividedStarGraph hn hγ h2γ, hu0, hnmid]⟩
    rw [hset, card_fin_filter_Icc (by omega)]
    omega

private lemma params_of_inTreeFamilyF3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (h : InTreeFamilyF3 G n γ) :
    2 ≤ n ∧ 1 ≤ γ ∧ 2 * γ ≤ n := by
  rw [inTreeFamilyF3_iff] at h
  rcases h with ⟨hT, hn, hcard, hdom, _⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 : 1 ≤ γ := hdom ▸ G.one_le_dominationNumber_of_nonempty
  have h2 : 2 * γ ≤ n := by
    have := hT.two_mul_dominationNumber_le_card (hcard ▸ hn)
    omega
  exact ⟨hn, h1, h2⟩

private lemma nonempty_iso_subdividedStarGraph_of_inTreeFamilyF3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ} (h : InTreeFamilyF3 G n γ) :
    Nonempty (G ≃g subdividedStarGraph n γ) := by
  classical
  obtain ⟨hn, hγ, h2γ⟩ := params_of_inTreeFamilyF3 h
  rw [inTreeFamilyF3_iff] at h
  rcases h with ⟨_, _, hcard, _, c, _, hnbr, hc2, hc1⟩
  let A₂ : Finset V := Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 2
  let A₁ : Finset V := Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 1
  let e₂ : Fin (γ - 1) ≃ A₂ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact hc2.symm)
  let e₁ : Fin (n - γ - (γ - 1)) ≃ A₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact hc1.symm)
  have hex_leaf : ∀ u : A₂, ∃ w : V, w ≠ c ∧ G.Adj u.1 w ∧ G.degree w = 1 := fun u ↦ by
    have hu := Finset.mem_filter.mp u.2
    rcases hnbr u.1 hu.2.1 with hd1 | ⟨_, hw⟩
    · omega
    · exact hw
  let leafOf : A₂ → V := fun u ↦ Classical.choose (hex_leaf u)
  have hleaf_spec : ∀ u : A₂, leafOf u ≠ c ∧ G.Adj u.1 (leafOf u) ∧ G.degree (leafOf u) = 1 :=
    fun u ↦ Classical.choose_spec (hex_leaf u)
  have hnbr_u2 : ∀ u : A₂, G.neighborFinset u.1 = {c, leafOf u} := fun u ↦ by
    have hu := Finset.mem_filter.mp u.2
    have hsub : ({c, leafOf u} : Finset V) ⊆ G.neighborFinset u.1 := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hu.2.1.symm
      · rw [Finset.mem_singleton.mp hz]; exact (hleaf_spec u).2.1
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, hu.2.2, Finset.card_pair (hleaf_spec u).1.symm])).symm
  have hnbr_leaf : ∀ u : A₂, G.neighborFinset (leafOf u) = {u.1} := fun u ↦ by
    have hsub : ({u.1} : Finset V) ⊆ G.neighborFinset (leafOf u) := by
      intro z hz; rw [Finset.mem_singleton.mp hz, mem_neighborFinset]; exact (hleaf_spec u).2.1.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, (hleaf_spec u).2.2, Finset.card_singleton])).symm
  have hnbr_u1 : ∀ v : A₁, G.neighborFinset v.1 = {c} := fun v ↦ by
    have hv := Finset.mem_filter.mp v.2
    have hsub : ({c} : Finset V) ⊆ G.neighborFinset v.1 := by
      intro z hz; rw [Finset.mem_singleton.mp hz, mem_neighborFinset]; exact hv.2.1.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, hv.2.2, Finset.card_singleton])).symm
  have hleaf_inj : Function.Injective leafOf := fun u u' heq ↦ by
    have hm : u'.1 ∈ G.neighborFinset (leafOf u') := by rw [hnbr_leaf, Finset.mem_singleton]
    rw [← heq, hnbr_leaf, Finset.mem_singleton] at hm
    exact Subtype.ext hm.symm
  have hleaf_not_A2 : ∀ u : A₂, leafOf u ∉ A₂ := fun u hm ↦ by
    have := (Finset.mem_filter.mp hm).2.2
    have := (hleaf_spec u).2.2
    omega
  have hleaf_not_A1 : ∀ u : A₂, leafOf u ∉ A₁ := fun u hm ↦ by
    have hadj := (Finset.mem_filter.mp hm).2.1
    have hmem : c ∈ G.neighborFinset (leafOf u) := (mem_neighborFinset _ _ _).mpr hadj.symm
    rw [hnbr_leaf, Finset.mem_singleton] at hmem
    exact (Finset.mem_filter.mp u.2).2.1.ne hmem
  let toV : Fin n → V := fun i ↦
    if hi0 : i.1 = 0 then c
    else if hi2 : i.1 ≤ γ - 1 then (e₂ ⟨i.1 - 1, by omega⟩).1
    else if hi1 : i.1 ≤ n - γ then (e₁ ⟨i.1 - γ, by omega⟩).1
    else leafOf (e₂ ⟨i.1 - (n - γ) - 1, by have := i.2; omega⟩)
  have htag : ∀ i : Fin n,
      (i.1 = 0 ∧ toV i = c) ∨
      (1 ≤ i.1 ∧ i.1 ≤ γ - 1 ∧ ∃ k : Fin (γ - 1), k.1 = i.1 - 1 ∧ toV i = (e₂ k).1) ∨
      (γ ≤ i.1 ∧ i.1 ≤ n - γ ∧ ∃ k : Fin (n - γ - (γ - 1)), k.1 = i.1 - γ ∧ toV i = (e₁ k).1) ∨
      (n - γ + 1 ≤ i.1 ∧
        ∃ k : Fin (γ - 1), k.1 = i.1 - (n - γ) - 1 ∧ toV i = leafOf (e₂ k)) :=
    fun i ↦ by
      by_cases h0 : i.1 = 0
      · exact Or.inl ⟨h0, by dsimp only [toV]; simp only [h0, ↓reduceDIte]⟩
      · by_cases hi2 : i.1 ≤ γ - 1
        · exact Or.inr (Or.inl ⟨by omega, hi2, ⟨i.1 - 1, by omega⟩, rfl,
            by dsimp only [toV]; simp only [h0, hi2, ↓reduceDIte]⟩)
        · by_cases hi1 : i.1 ≤ n - γ
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hi1, ⟨i.1 - γ, by omega⟩, rfl,
              by dsimp only [toV]; simp only [h0, hi2, hi1, ↓reduceDIte]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, ⟨i.1 - (n - γ) - 1, by have := i.2; omega⟩,
              rfl, by dsimp only [toV]; simp only [h0, hi2, hi1, ↓reduceDIte]⟩))
  have hinj : Function.Injective toV := by
    intro i j hij
    ext
    rcases htag i with ⟨hi0, hvi⟩ | ⟨hi1, hi2, k, hk, hvi⟩ | ⟨hi1, hi2, k, hk, hvi⟩ |
        ⟨hi1, k, hk, hvi⟩ <;>
      rcases htag j with ⟨hj0, hvj⟩ | ⟨hj1, hj2, k', hk', hvj⟩ | ⟨hj1, hj2, k', hk', hvj⟩ |
        ⟨hj1, k', hk', hvj⟩
    · omega
    · exfalso; exact (Finset.mem_filter.mp (e₂ k').2).2.1.ne (hvi.symm.trans (hij.trans hvj))
    · exfalso; exact (Finset.mem_filter.mp (e₁ k').2).2.1.ne (hvi.symm.trans (hij.trans hvj))
    · exfalso; exact (hleaf_spec (e₂ k')).1 (hvj.symm.trans (hij.symm.trans hvi))
    · exfalso; exact (Finset.mem_filter.mp (e₂ k).2).2.1.ne (hvj.symm.trans (hij.symm.trans hvi))
    · have hkk : k = k' := e₂.injective (Subtype.ext (hvi.symm.trans (hij.trans hvj)))
      have hidx := congrArg Fin.val hkk; omega
    · exfalso
      have hd2 := (Finset.mem_filter.mp (e₂ k).2).2.2
      have hd1 := (Finset.mem_filter.mp (e₁ k').2).2.2
      rw [hvi.symm.trans (hij.trans hvj)] at hd2; omega
    · exfalso; exact hleaf_not_A2 (e₂ k') (hvj.symm.trans (hij.symm.trans hvi) ▸ (e₂ k).2)
    · exfalso; exact (Finset.mem_filter.mp (e₁ k).2).2.1.ne (hvj.symm.trans (hij.symm.trans hvi))
    · exfalso
      have hd1 := (Finset.mem_filter.mp (e₁ k).2).2.2
      have hd2 := (Finset.mem_filter.mp (e₂ k').2).2.2
      rw [hvi.symm.trans (hij.trans hvj)] at hd1; omega
    · have hkk : k = k' := e₁.injective (Subtype.ext (hvi.symm.trans (hij.trans hvj)))
      have hidx := congrArg Fin.val hkk; omega
    · exfalso; exact hleaf_not_A1 (e₂ k') (hvj.symm.trans (hij.symm.trans hvi) ▸ (e₁ k).2)
    · exfalso; exact (hleaf_spec (e₂ k)).1 (hvi.symm.trans (hij.trans hvj))
    · exfalso; exact hleaf_not_A2 (e₂ k) (hvi.symm.trans (hij.trans hvj) ▸ (e₂ k').2)
    · exfalso; exact hleaf_not_A1 (e₂ k) (hvi.symm.trans (hij.trans hvj) ▸ (e₁ k').2)
    · have hkk : k = k' := e₂.injective (hleaf_inj (hvi.symm.trans (hij.trans hvj)))
      have hidx := congrArg Fin.val hkk
      have hilt := i.2; have hjlt := j.2
      omega
  let eqv : Fin n ≃ V := Equiv.ofBijective toV
    ((Fintype.bijective_iff_injective_and_card toV).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
  have htoV0 : toV ⟨0, by omega⟩ = c := by simp [toV]
  have hadj_iff : ∀ i j : Fin n,
      G.Adj (toV i) (toV j) ↔ (subdividedStarGraph n γ).Adj i j := by
    intro i j
    rcases htag i with ⟨hi0, hvi⟩ | ⟨hi1, hi2, k, hk, hvi⟩ | ⟨hi1, hi2, k, _, hvi⟩ |
        ⟨hi1, k, hk, hvi⟩
    · rw [hvi]
      rcases htag j with ⟨hj0, hvj⟩ | ⟨hj1, hj2, k', _, hvj⟩ | ⟨hj1, hj2, k', _, hvj⟩ |
          ⟨hj1, k', _, hvj⟩
      · rw [hvj, subdividedStarGraph_adj]
        exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd (Fin.ext (hi0.trans hj0.symm)) h.1⟩
      · rw [hvj, subdividedStarGraph_adj]
        exact ⟨fun _ ↦ ⟨by simp [ne_eq, Fin.ext_iff]; omega, Or.inl ⟨hi0, hj1, by omega⟩⟩,
          fun _ ↦ (Finset.mem_filter.mp (e₂ k').2).2.1⟩
      · rw [hvj, subdividedStarGraph_adj]
        exact ⟨fun _ ↦ ⟨by simp [ne_eq, Fin.ext_iff]; omega, Or.inl ⟨hi0, by omega, hj2⟩⟩,
          fun _ ↦ (Finset.mem_filter.mp (e₁ k').2).2.1⟩
      · rw [hvj, subdividedStarGraph_adj]
        have hnadj : ¬G.Adj c (leafOf (e₂ k')) := fun h ↦ by
          have hm : c ∈ G.neighborFinset (leafOf (e₂ k')) :=
            (mem_neighborFinset _ _ _).mpr h.symm
          rw [hnbr_leaf, Finset.mem_singleton] at hm
          exact (Finset.mem_filter.mp (e₂ k').2).2.1.ne hm
        exact ⟨fun h ↦ absurd h hnadj, fun h ↦ by exfalso; omega⟩
    · rw [← G.mem_neighborFinset (toV i) (toV j), hvi, hnbr_u2 (e₂ k), Finset.mem_insert,
        Finset.mem_singleton]
      have hc_eq : toV j = c ↔ j.1 = 0 := by
        rw [← htoV0, hinj.eq_iff, Fin.ext_iff, eq_comm]
      have hl_eq : toV j = leafOf (e₂ k) ↔ j.1 = n - γ + i.1 := by
        let p : Fin n := ⟨n - γ + i.1, by omega⟩
        have hp : toV p = leafOf (e₂ k) := by
          have hp0 : p.1 ≠ 0 := by dsimp [p]; omega
          have hp2 : ¬(p.1 ≤ γ - 1) := by dsimp [p]; omega
          have hp1 : ¬(p.1 ≤ n - γ) := by dsimp [p]; omega
          have hidx : (⟨p.1 - (n - γ) - 1, by have := p.2; omega⟩ : Fin (γ - 1)) = k := by
            ext; dsimp [p]; omega
          dsimp only [toV]
          simp only [hp0, hp2, hp1, ↓reduceDIte, hidx]
        rw [← hp, hinj.eq_iff, Fin.ext_iff]
      rw [hc_eq, hl_eq, subdividedStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega
    · rw [← G.mem_neighborFinset (toV i) (toV j), hvi, hnbr_u1 (e₁ k), Finset.mem_singleton]
      have hc_eq : toV j = c ↔ j.1 = 0 := by
        rw [← htoV0, hinj.eq_iff, Fin.ext_iff, eq_comm]
      rw [hc_eq, subdividedStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega
    · rw [← G.mem_neighborFinset (toV i) (toV j), hvi, hnbr_leaf (e₂ k), Finset.mem_singleton]
      have hilt := i.2
      have hu_eq : toV j = (e₂ k).1 ↔ j.1 = i.1 - (n - γ) := by
        let m : Fin n := ⟨i.1 - (n - γ), by omega⟩
        have hm : toV m = (e₂ k).1 := by
          have hm0 : m.1 ≠ 0 := by dsimp [m]; omega
          have hm2 : m.1 ≤ γ - 1 := by dsimp [m]; omega
          have hidx : (⟨m.1 - 1, by omega⟩ : Fin (γ - 1)) = k := by
            ext; dsimp [m]; omega
          dsimp only [toV]
          simp only [hm0, hm2, ↓reduceDIte, hidx]
        rw [← hm, hinj.eq_iff, Fin.ext_iff]
      rw [hu_eq, subdividedStarGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega
  exact ⟨(⟨eqv, fun {x y} ↦ hadj_iff x y⟩ : subdividedStarGraph n γ ≃g G).symm⟩

/-- For `2 ≤ n`, `1 ≤ γ`, and `2 * γ ≤ n`, a finite graph `G` belongs to `InTreeFamilyF3 G n γ`
if and only if `|V| = n` and `G` is isomorphic to `subdividedStarGraph n γ`. -/
theorem inTreeFamilyF3_iff_iso_subdividedStarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hn : 2 ≤ n) (hγ : 1 ≤ γ) (h2γ : 2 * γ ≤ n) :
    InTreeFamilyF3 G n γ ↔ Fintype.card V = n ∧ Nonempty (G ≃g subdividedStarGraph n γ) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, ⟨iso⟩⟩ ↦
    (inTreeFamilyF3_congr iso n γ).mpr (inTreeFamilyF3_subdividedStarGraph hn hγ h2γ)⟩
  have hcard : Fintype.card V = n := by rw [inTreeFamilyF3_iff] at h; exact h.2.2.1
  exact ⟨hcard, nonempty_iso_subdividedStarGraph_of_inTreeFamilyF3 h⟩

private lemma genZerothOrderRandicIndex_subdividedStarGraph {n γ : ℕ}
    (hn : 2 ≤ n) (hγ : 1 ≤ γ) (h2γ : 2 * γ ≤ n) (α : ℝ) :
    (subdividedStarGraph n γ).genZerothOrderRandicIndex α = boundF3 n γ α := by
  rw [genZerothOrderRandicIndex_eq_sum, boundF3_def,
    sum_fin_split_three hn hγ h2γ _
      (((n - γ : ℕ) : ℝ) ^ α) ((2 : ℝ) ^ α) 1
      (by simp [degree_subdividedStarGraph hn hγ h2γ])
      (fun u hu1 hu2 ↦ by
        have hne : u.1 ≠ 0 := by omega
        simp [degree_subdividedStarGraph hn hγ h2γ, hne, hu2])
      (fun u hu1 ↦ by
        have hne : u.1 ≠ 0 := by omega
        have hnle : ¬(u.1 ≤ γ - 1) := by omega
        simp [degree_subdividedStarGraph hn hγ h2γ, hne, hnle])]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- Every graph `G` in `InTreeFamilyF3 G n γ` has zeroth-order general Randić index equal to
`boundF3 n γ α` for all `α : ℝ`. -/
theorem genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (h : InTreeFamilyF3 G n γ) (α : ℝ) :
    G.genZerothOrderRandicIndex α = boundF3 n γ α := by
  obtain ⟨hn, hγ, h2γ⟩ := params_of_inTreeFamilyF3 h
  obtain ⟨iso⟩ := nonempty_iso_subdividedStarGraph_of_inTreeFamilyF3 h
  rw [iso.genZerothOrderRandicIndex_eq, genZerothOrderRandicIndex_subdividedStarGraph hn hγ h2γ]

/-! ### 2. Concrete Small-Order and Subdivided-Star Witnesses -/

/-- The `2`-vertex path graph `pathGraph 2` belongs to `InTreeFamilyF3 (pathGraph 2) 2 1`. -/
theorem inTreeFamilyF3_pathGraph_two : InTreeFamilyF3 (pathGraph 2) 2 1 := by
  rw [inTreeFamilyF3_iff_iso_subdividedStarGraph (by decide) (by decide) (by decide)]
  refine ⟨Fintype.card_fin 2, ⟨⟨Equiv.refl (Fin 2), ?_⟩⟩⟩
  intro x y
  fin_cases x <;> fin_cases y <;> simp [subdividedStarGraph_adj, pathGraph_adj]

/-- The `3`-vertex path graph `pathGraph 3` belongs to `InTreeFamilyF3 (pathGraph 3) 3 1`. -/
theorem inTreeFamilyF3_pathGraph_three : InTreeFamilyF3 (pathGraph 3) 3 1 := by
  rw [inTreeFamilyF3_iff_iso_subdividedStarGraph (by decide) (by decide) (by decide)]
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  refine ⟨Fintype.card_fin 3, ⟨⟨e, ?_⟩⟩⟩
  intro x y
  fin_cases x <;> fin_cases y <;> simp [e, subdividedStarGraph_adj, pathGraph_adj]

/-- The `4`-vertex path graph `pathGraph 4` belongs to `InTreeFamilyF3 (pathGraph 4) 4 2`. -/
theorem inTreeFamilyF3_pathGraph_four : InTreeFamilyF3 (pathGraph 4) 4 2 := by
  rw [inTreeFamilyF3_iff_iso_subdividedStarGraph (by decide) (by decide) (by decide)]
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 0, 1, 3]
      invFun := ![1, 2, 0, 3]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  refine ⟨Fintype.card_fin 4, ⟨⟨e, ?_⟩⟩⟩
  intro x y
  fin_cases x <;> fin_cases y <;> simp [e, subdividedStarGraph_adj, pathGraph_adj]

/-- Concrete subdivided-star witness on `6` vertices with domination number `2`. -/
theorem inTreeFamilyF3_subdividedStarGraph_six_two (α : ℝ) :
    InTreeFamilyF3 (subdividedStarGraph 6 2) 6 2 ∧
      (subdividedStarGraph 6 2).genZerothOrderRandicIndex α = boundF3 6 2 α :=
  ⟨inTreeFamilyF3_subdividedStarGraph (by decide) (by decide) (by decide),
    genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3
      (inTreeFamilyF3_subdividedStarGraph (by decide) (by decide) (by decide)) α⟩

/-- Concrete subdivided-star witness on `7` vertices with domination number `3`. -/
theorem inTreeFamilyF3_subdividedStarGraph_seven_three (α : ℝ) :
    InTreeFamilyF3 (subdividedStarGraph 7 3) 7 3 ∧
      (subdividedStarGraph 7 3).genZerothOrderRandicIndex α = boundF3 7 3 α :=
  ⟨inTreeFamilyF3_subdividedStarGraph (by decide) (by decide) (by decide),
    genZerothOrderRandicIndex_eq_boundF3_of_inTreeFamilyF3
      (inTreeFamilyF3_subdividedStarGraph (by decide) (by decide) (by decide)) α⟩

end Papers.arxiv_2103_15288
