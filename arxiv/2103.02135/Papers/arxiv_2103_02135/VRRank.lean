module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2103_02135.VRRankDefs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The $V_R$-Rank Orbit Theorem and $V_{1,4}^{83}$ Example (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the orbit
machinery, Theorem `HLW-ZZ`, and Example `example-1` on $V_{1,4}^{83}$ from Sections 1 and 2 of
Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.orbitSetoid`,
  `Papers.arxiv_2103_02135.orbitFinpartition`,
  `Papers.arxiv_2103_02135.orbitFinpartition_parts_card`:
  orbit `Finpartition` of `Finset.univ` into `{x, T x, T (T x)}` for an order-`3` bijection `T`.
- `Papers.arxiv_2103_02135.vrOrbitEquiv`,
  `Papers.arxiv_2103_02135.vrOrbitPartition`:
  the orbit equivalence and orbit `Finpartition` induced by $\widehat{O}$ via `Λ`.
- `Papers.arxiv_2103_02135.hlw_zz_orbits`,
  `Papers.arxiv_2103_02135.hlw_zz_congruence`,
  `Papers.arxiv_2103_02135.hlw_zz_congruence_mod`,
  `Papers.arxiv_2103_02135.hlw_zz_equidistribution`:
  the $3$-element orbit decomposition (including orbit count `Fintype.card / 3`), mod-`3`
  congruence, and equidistribution of $r_V \pmod 3$.
- `Papers.arxiv_2103_02135.IsStaircase`, `Papers.arxiv_2103_02135.V14Tail`,
  `Papers.arxiv_2103_02135.staircase_sum_mod_three_ne_two`,
  `Papers.arxiv_2103_02135.example1Elem₀`,
  `Papers.arxiv_2103_02135.example1Elem₁`,
  `Papers.arxiv_2103_02135.example1Elem₂`,
  `Papers.arxiv_2103_02135.example1_v14`,
  `Papers.arxiv_2103_02135.v14_nonvacuous_witness`:
  the staircase tail family, explicit $V_{1,4}^{83}$ orbit verification, and non-vacuous $j = 2$
  witness.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (``): `hlw_zz_orbits`.
- Section 2 (``, `\eqref{V14-o}`, lines 273–367): `hlw_zz_congruence`,
  `hlw_zz_equidistribution`, `IsStaircase`, `V14Tail`, `example1_v14`, `v14_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Orbit Partition Machinery and Theorem `HLW-ZZ` -/

/-- The orbit equivalence relation `{x, T x, T (T x)}` for an order-`3` bijection `T`. -/
def orbitSetoid {α : Type*} (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) : Setoid α where
  r x y := y = x ∨ y = T x ∨ y = T (T x)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (h3 x).symm)
        · exact Or.inr (Or.inl (h3 x).symm)
      trans := by
        rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (h3 x)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (h3 x)
        · exact Or.inr (Or.inl (congrArg T (h3 x))) }

/-- Characterization of the relation of `orbitSetoid T h3`. -/
theorem orbitSetoid_rel {α : Type*} (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) (x y : α) :
    (orbitSetoid T h3).r x y ↔ y = x ∨ y = T x ∨ y = T (T x) := by
  rfl

/-- Decidability of `orbitSetoid T h3` when `α` has decidable equality. -/
instance instDecidableRelOrbitSetoid {α : Type*} [DecidableEq α] (T : α ≃ α)
    (h3 : ∀ x, T (T (T x)) = x) : DecidableRel (orbitSetoid T h3).r :=
  fun x y ↦ inferInstanceAs (Decidable (y = x ∨ y = T x ∨ y = T (T x)))

/-- The finite partition of `Finset.univ` into the orbits `{x, T x, T (T x)}` of a bijection
`T : α ≃ α` satisfying `T (T (T x)) = x`. -/
def orbitFinpartition {α : Type*} [Fintype α] [DecidableEq α]
    (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) : Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid (orbitSetoid T h3)

/-- Characterization of the parts of `orbitFinpartition T h3`. -/
theorem mem_parts_orbitFinpartition {α : Type*} [Fintype α] [DecidableEq α]
    {T : α ≃ α} {h3 : ∀ x, T (T (T x)) = x} {O : Finset α} :
    O ∈ (orbitFinpartition T h3).parts ↔ ∃ a : α, O = {a, T a, T (T a)} := by
  rw [orbitFinpartition, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts,
    Finset.mem_image]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_univ a, ?_⟩⟩
  · rw [← ha]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rfl
  · rw [ha]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rfl

/-- Any element `x` in a `3`-cycle `{a, T a, T (T a)}` generates the same orbit. -/
theorem orbit_eq_of_mem {α : Type*} [DecidableEq α] {T : α ≃ α}
    (h3 : ∀ x, T (T (T x)) = x) {a x : α} (hx : x ∈ ({a, T a, T (T a)} : Finset α)) :
    ({a, T a, T (T a)} : Finset α) = {x, T x, T (T x)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, h3 a]
    tauto
  · ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, h3 a]
    tauto

/-- When `T` has order `3` and no fixed points, every orbit `{x, T x, T (T x)}` has size `3`. -/
theorem orbit_card_eq_three {α : Type*} [DecidableEq α] {T : α ≃ α}
    (h3 : ∀ x, T (T (T x)) = x) (hne : ∀ x, T x ≠ x) (x : α) :
    ({x, T x, T (T x)} : Finset α).card = 3 := by
  have hx1 : x ≠ T x := (hne x).symm
  have hx2 : x ≠ T (T x) := fun h ↦ hne x (by simpa [h3 x] using congrArg T h)
  have hx3 : T x ≠ T (T x) := fun h ↦ hne x (T.injective h).symm
  rw [Finset.card_insert_of_notMem (by simp [hx1, hx2]),
    Finset.card_insert_of_notMem (by simp [hx3]), Finset.card_singleton]

/-- If `f : α → ZMod 3` takes three pairwise distinct values on `x`, `T x`, and `T (T x)`, then
the image of `{x, T x, T (T x)}` under `f` has cardinality `3`. -/
theorem orbit_image_card_eq_three {α : Type*} [DecidableEq α] {T : α ≃ α}
    {f : α → ZMod 3}
    (hdist : ∀ x, f x ≠ f (T x) ∧ f (T x) ≠ f (T (T x)) ∧ f (T (T x)) ≠ f x) (x : α) :
    (({x, T x, T (T x)} : Finset α).image f).card = 3 := by
  have h1 := (hdist x).1
  have h2 := (hdist x).2.1
  have h3' := (hdist x).2.2.symm
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    Finset.card_insert_of_notMem (by simp [h1, h3']),
    Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]

/-- The number of parts in `orbitFinpartition T h3` is `Fintype.card α / 3` when `T` is a
fixed-point-free order-`3` bijection. -/
theorem orbitFinpartition_parts_card {α : Type*} [Fintype α] [DecidableEq α]
    (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) (hne : ∀ x, T x ≠ x) :
    (orbitFinpartition T h3).parts.card = Fintype.card α / 3 := by
  let P := orbitFinpartition T h3
  have hsum : ∑ O ∈ P.parts, O.card = (Finset.univ : Finset α).card := P.sum_card_parts
  have hpart (O : Finset α) (hO : O ∈ P.parts) : O.card = 3 := by
    obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
    exact orbit_card_eq_three h3 hne a
  have hcard : Fintype.card α = P.parts.card * 3 := by
    calc Fintype.card α = (Finset.univ : Finset α).card := rfl
      _ = ∑ O ∈ P.parts, O.card := hsum.symm
      _ = ∑ _O ∈ P.parts, 3 := Finset.sum_congr rfl fun O hO ↦ hpart O hO
      _ = P.parts.card * 3 := by simp
  rw [hcard, Nat.mul_div_cancel _ (by decide)]

/-- A finite set admitting a fixed-point-free order-`3` bijection has cardinality divisible by
`3`. -/
theorem orbit_card_dvd_three {α : Type*} [Fintype α]
    (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) (hne : ∀ x, T x ≠ x) :
    3 ∣ Fintype.card α := by
  classical
  let P := orbitFinpartition T h3
  have hsum : ∑ O ∈ P.parts, O.card = (Finset.univ : Finset α).card := P.sum_card_parts
  have hpart (O : Finset α) (hO : O ∈ P.parts) : O.card = 3 := by
    obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
    exact orbit_card_eq_three h3 hne a
  have hcard : Fintype.card α = P.parts.card * 3 := by
    calc Fintype.card α = (Finset.univ : Finset α).card := rfl
      _ = ∑ O ∈ P.parts, O.card := hsum.symm
      _ = ∑ _O ∈ P.parts, 3 := Finset.sum_congr rfl fun O hO ↦ hpart O hO
      _ = P.parts.card * 3 := by simp
  exact ⟨P.parts.card, by omega⟩

/-- When `T` is a fixed-point-free order-`3` bijection and `f : α → ZMod 3` takes three distinct
values on every orbit, each fiber `{ x : α // f x = c }` has size `Fintype.card α / 3`. -/
theorem orbit_card_fiber_eq {α : Type*} [Fintype α]
    (T : α ≃ α) (h3 : ∀ x, T (T (T x)) = x) (hne : ∀ x, T x ≠ x)
    {f : α → ZMod 3}
    (hdist : ∀ x, f x ≠ f (T x) ∧ f (T x) ≠ f (T (T x)) ∧ f (T (T x)) ≠ f x) (c : ZMod 3) :
    Fintype.card { x : α // f x = c } = Fintype.card α / 3 := by
  classical
  let P := orbitFinpartition T h3
  have hpart (O : Finset α) (hO : O ∈ P.parts) :
      (O.filter (fun x ↦ f x = c)).card = 1 := by
    obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
    have hcardO : ({a, T a, T (T a)} : Finset α).card = 3 := orbit_card_eq_three h3 hne a
    have himg : (({a, T a, T (T a)} : Finset α).image f).card = 3 :=
      orbit_image_card_eq_three hdist a
    have huniv : ({a, T a, T (T a)} : Finset α).image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [ZMod.card] using himg.ge)
    have hc : c ∈ ({a, T a, T (T a)} : Finset α).image f := huniv ▸ Finset.mem_univ c
    obtain ⟨x, hxO, hfx⟩ := Finset.mem_image.mp hc
    have hinj : Set.InjOn f ({a, T a, T (T a)} : Finset α) :=
      Finset.card_image_iff.mp (himg.trans hcardO.symm)
    refine Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hxO, hfx⟩
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact hinj hy.1 hxO (hy.2.trans hfx.symm)
  have hdisj : (P.parts : Set (Finset α)).PairwiseDisjoint (fun O ↦ O.filter (fun x ↦ f x = c)) :=
    fun O₁ hO₁ O₂ hO₂ hne' ↦ (P.disjoint hO₁ hO₂ hne').mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfib : (Finset.univ.filter (fun x ↦ f x = c)).card = P.parts.card := by
    calc (Finset.univ.filter (fun x ↦ f x = c)).card
        = ((P.parts.biUnion id).filter (fun x ↦ f x = c)).card := by rw [P.biUnion_parts]
      _ = (P.parts.biUnion fun O ↦ O.filter (fun x ↦ f x = c)).card := by
          rw [Finset.filter_biUnion]
          rfl
      _ = ∑ O ∈ P.parts, (O.filter (fun x ↦ f x = c)).card := Finset.card_biUnion hdisj
      _ = ∑ _O ∈ P.parts, 1 := Finset.sum_congr rfl fun O hO ↦ hpart O hO
      _ = P.parts.card := by simp
  rw [Fintype.card_subtype, hfib]
  exact orbitFinpartition_parts_card T h3 hne

/-- The orbit bijection on `α` induced by `Λ : α ≃ VElement t m Tail n` and `oHatEquiv`. -/
def vrOrbitEquiv {α : Type*} {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : α ≃ VElement t m Tail n) : α ≃ α :=
  Λ.trans (oHatEquiv.trans Λ.symm)

/-- Evaluation of `vrOrbitEquiv Λ` on `x`. -/
@[simp, grind =]
theorem vrOrbitEquiv_apply {α : Type*} {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : α ≃ VElement t m Tail n) (x : α) :
    vrOrbitEquiv Λ x = Λ.symm (oHat (Λ x)) := by
  simp [vrOrbitEquiv]

/-- Iterating `vrOrbitEquiv Λ` three times is the identity. -/
theorem vrOrbitEquiv_cube {α : Type*} {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : α ≃ VElement t m Tail n) (x : α) :
    vrOrbitEquiv Λ (vrOrbitEquiv Λ (vrOrbitEquiv Λ x)) = x := by
  simp [vrOrbitEquiv_apply, oHat_cube]

/-- The explicit `Finpartition` of `Finset.univ` into `vrOrbitEquiv Λ`-orbits. -/
def vrOrbitPartition {α : Type*} [Fintype α] [DecidableEq α] {t m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (Λ : α ≃ VElement t m Tail n) :
    Finpartition (Finset.univ : Finset α) :=
  orbitFinpartition (vrOrbitEquiv Λ) (vrOrbitEquiv_cube Λ)

/-- Definitional unfolding of `vrOrbitPartition`. -/
theorem vrOrbitPartition_def {α : Type*} [Fintype α] [DecidableEq α] {t m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (Λ : α ≃ VElement t m Tail n) :
    vrOrbitPartition Λ = orbitFinpartition (vrOrbitEquiv Λ) (vrOrbitEquiv_cube Λ) := by
  rfl

private theorem vrOrbitEquiv_ne_self {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3)
    (x : R (3 * n + j)) : vrOrbitEquiv Λ x ≠ x := by
  intro h
  have hsum : (∑ i : Fin 3, (Λ x).headWeights i) % 3 ≠ 0 :=
    sum_headWeights_mod_three_ne_zero_of_tail (Λ x) (h_tail (3 * n + j) (Λ x))
  rw [vrOrbitEquiv_apply] at h
  exact oHat_ne_self hsum (Λ.symm.injective (by simpa using h))

private theorem vrRank_vrOrbitEquiv_distinct {R : ℕ → Type*} {t m n j : ℕ}
    {Tail : Fin m → ℕ → Type*} (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3)
    (x : R (3 * n + j)) :
    (vrRank Λ x : ZMod 3) ≠ (vrRank Λ (vrOrbitEquiv Λ x) : ZMod 3) ∧
    (vrRank Λ (vrOrbitEquiv Λ x) : ZMod 3) ≠
      (vrRank Λ (vrOrbitEquiv Λ (vrOrbitEquiv Λ x)) : ZMod 3) ∧
    (vrRank Λ (vrOrbitEquiv Λ (vrOrbitEquiv Λ x)) : ZMod 3) ≠ (vrRank Λ x : ZMod 3) := by
  have hsum : (∑ i : Fin 3, (Λ x).headWeights i) % 3 ≠ 0 :=
    sum_headWeights_mod_three_ne_zero_of_tail (Λ x) (h_tail (3 * n + j) (Λ x))
  simpa [vrRank_def, vrOrbitEquiv_apply] using vrRankOfVElement_oHat_distinct hsum

/-- The number of orbits in `vrOrbitPartition Λ` equals `Fintype.card (R (3 * n + j)) / 3`. -/
theorem vrOrbitPartition_parts_card {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))] [DecidableEq (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    (vrOrbitPartition Λ).parts.card = Fintype.card (R (3 * n + j)) / 3 := by
  rw [vrOrbitPartition_def]
  exact orbitFinpartition_parts_card (vrOrbitEquiv Λ) (vrOrbitEquiv_cube Λ)
    (vrOrbitEquiv_ne_self Λ h_tail)

/-- Under the tail weight obstruction, `R (3 * n + j)` decomposes into a finite partition of
`3`-element orbits under an order-`3` bijection `T`, with `Fintype.card (R (3 * n + j)) / 3`
total orbits, such that `vrRank Λ` takes all `3` distinct values modulo `3` on every orbit. -/
theorem hlw_zz_orbits {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))] [DecidableEq (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    ∃ P : Finpartition (Finset.univ : Finset (R (3 * n + j))),
      ∃ T : R (3 * n + j) ≃ R (3 * n + j),
        (∀ x, T (T (T x)) = x) ∧
        P.parts.card = Fintype.card (R (3 * n + j)) / 3 ∧
        ∀ O ∈ P.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRank Λ x : ZMod 3))).card = 3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)} := by
  refine ⟨vrOrbitPartition Λ, vrOrbitEquiv Λ, vrOrbitEquiv_cube Λ,
    vrOrbitPartition_parts_card Λ h_tail, fun O hO ↦ ?_⟩
  rw [vrOrbitPartition_def] at hO
  obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
  exact ⟨orbit_card_eq_three (vrOrbitEquiv_cube Λ) (vrOrbitEquiv_ne_self Λ h_tail) a,
    orbit_image_card_eq_three (vrRank_vrOrbitEquiv_distinct Λ h_tail) a,
    fun x hx ↦ orbit_eq_of_mem (vrOrbitEquiv_cube Λ) hx⟩

/-- Under the hypotheses of the $V_R$-rank orbit theorem, `3` divides the cardinality of
`R (3 * n + j)`. -/
theorem hlw_zz_congruence {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    3 ∣ Fintype.card (R (3 * n + j)) :=
  orbit_card_dvd_three (vrOrbitEquiv Λ) (vrOrbitEquiv_cube Λ) (vrOrbitEquiv_ne_self Λ h_tail)

/-- Residue form of `hlw_zz_congruence`: `Fintype.card (R (3 * n + j)) % 3 = 0`. -/
theorem hlw_zz_congruence_mod {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    Fintype.card (R (3 * n + j)) % 3 = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (hlw_zz_congruence Λ h_tail)

/-- Equidistribution of `vrRank Λ` modulo `3` on `R (3 * n + j)`: every residue class modulo `3`
contains exactly one third of the elements of `R (3 * n + j)`. -/
theorem hlw_zz_equidistribution {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) (c : ZMod 3) :
    Fintype.card { x : R (3 * n + j) // (vrRank Λ x : ZMod 3) = c } =
      Fintype.card (R (3 * n + j)) / 3 :=
  orbit_card_fiber_eq (vrOrbitEquiv Λ) (vrOrbitEquiv_cube Λ)
    (vrOrbitEquiv_ne_self Λ h_tail) (vrRank_vrOrbitEquiv_distinct Λ h_tail) c

/-! ### Example on $V_{1,4}^{83}$ -/

/-- A partition of `n` is a staircase partition if its parts are `1, 2, ..., k` for some `k`. -/
def IsStaircase {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ k : ℕ, p.parts = ((List.range k).map (· + 1) : Multiset ℕ)

/-- Characterization of `IsStaircase p`. -/
theorem isStaircase_iff {n : ℕ} (p : Nat.Partition n) :
    IsStaircase p ↔ ∃ k : ℕ, p.parts = ((List.range k).map (· + 1) : Multiset ℕ) := by
  rfl

/-- Tail family for $V_{1,4}$: a single staircase partition component. -/
abbrev V14Tail : Fin 1 → ℕ → Type :=
  fun _ w ↦ { p : Nat.Partition w // IsStaircase p }

/-- Every staircase partition has weight not congruent to `2` modulo `3`, giving a non-vacuous
witness to the tail-weight hypothesis for `j = 2`. -/
theorem staircase_sum_mod_three_ne_two (N : ℕ) (v : VElement 1 1 V14Tail N) :
    (∑ i : Fin 1, v.tailWeights i) % 3 ≠ 2 % 3 := by
  obtain ⟨k, hk⟩ := (isStaircase_iff _).mp (v.tail 0).2
  have hsum : v.tailWeights 0 = k * (k + 1) / 2 := by
    rw [← (v.tail 0).1.parts_sum, hk, Multiset.sum_coe]
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih]
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
  have hfin : ∑ i : Fin 1, v.tailWeights i = v.tailWeights 0 := Fin.sum_univ_one _
  rw [hfin, hsum]
  let q := k / 6
  let r := k % 6
  have hqr : k = 6 * q + r := (Nat.div_add_mod k 6).symm
  have hr : r < 6 := Nat.mod_lt k (by decide)
  have hdecomp : k * (k + 1) = 2 * (3 * (q * (6 * q + 2 * r + 1))) + r * (r + 1) := by
    rw [hqr]
    ring
  rw [hdecomp, Nat.mul_add_div (by decide)]
  have hmod : (3 * (q * (6 * q + 2 * r + 1)) + r * (r + 1) / 2) % 3 = (r * (r + 1) / 2) % 3 := by
    omega
  rw [hmod]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
    h | h | h | h | h | h <;> (rw [h]; decide)

/-- Initial element `(9+8+7+7+5+4, 5+2+1, 10+6+4+4+3+2, 3+2+1)` in $V_{1,4}^{83}$. -/
def example1Elem₀ : VElement 1 1 V14Tail 83 where
  headWeights := ![40, 8, 29]
  tailWeights := ![6]
  sum_weights := by decide
  head
    | 0 => MultipleParts.ofList [9, 8, 7, 7, 5, 4] (by decide) (fun _ _ ↦ one_dvd _)
    | 1 => MultipleParts.ofList [5, 2, 1] (by decide) (fun _ _ ↦ one_dvd _)
    | 2 => MultipleParts.ofList [10, 6, 4, 4, 3, 2] (by decide) (fun _ _ ↦ one_dvd _)
  tail
    | 0 =>
      ⟨{ parts := ([3, 2, 1] : Multiset ℕ)
         parts_pos := by decide
         parts_sum := by decide },
       ⟨3, by decide⟩⟩

/-- First $\widehat{O}$-iterate `(10+9+8+5+4+4, 7+7+5+4+2, 6+3+2+1, 3+2+1)` in $V_{1,4}^{83}$. -/
def example1Elem₁ : VElement 1 1 V14Tail 83 where
  headWeights := ![40, 25, 12]
  tailWeights := ![6]
  sum_weights := by decide
  head
    | 0 => MultipleParts.ofList [10, 9, 8, 5, 4, 4] (by decide) (fun _ _ ↦ one_dvd _)
    | 1 => MultipleParts.ofList [7, 7, 5, 4, 2] (by decide) (fun _ _ ↦ one_dvd _)
    | 2 => MultipleParts.ofList [6, 3, 2, 1] (by decide) (fun _ _ ↦ one_dvd _)
  tail
    | 0 => example1Elem₀.tail 0

/-- Second $\widehat{O}$-iterate `(9+8+5+1, 10+5+4+4+2, 7+7+6+4+3+2, 3+2+1)` in $V_{1,4}^{83}$. -/
def example1Elem₂ : VElement 1 1 V14Tail 83 where
  headWeights := ![23, 25, 29]
  tailWeights := ![6]
  sum_weights := by decide
  head
    | 0 => MultipleParts.ofList [9, 8, 5, 1] (by decide) (fun _ _ ↦ one_dvd _)
    | 1 => MultipleParts.ofList [10, 5, 4, 4, 2] (by decide) (fun _ _ ↦ one_dvd _)
    | 2 => MultipleParts.ofList [7, 7, 6, 4, 3, 2] (by decide) (fun _ _ ↦ one_dvd _)
  tail
    | 0 => example1Elem₀.tail 0

/-- Verification of the explicit orbit in $V_{1,4}^{83}$: `headModCount 1 = 7`, the two
successive $\widehat{O}$-images match `example1Elem₁` and `example1Elem₂`, and their
$V_R$-ranks are `3`, `1`, and `-1`. -/
theorem example1_v14 :
    headModCount 1 example1Elem₀ = 7 ∧
      oHat example1Elem₀ = example1Elem₁ ∧
      oHat (oHat example1Elem₀) = example1Elem₂ ∧
      vrRankOfVElement example1Elem₀ = 3 ∧
      vrRankOfVElement example1Elem₁ = 1 ∧
      vrRankOfVElement example1Elem₂ = -1 := by
  have hc₀ : headModCount 1 example1Elem₀ = 7 := by
    rw [headModCount_def, Fin.sum_univ_three]
    dsimp [example1Elem₀]
    simp only [MultipleParts.ofList_parts]
    decide
  have h1₀ : headModCount 1 example1Elem₀ % 3 ≠ 0 := by omega
  have ho1 : oHat example1Elem₀ = example1Elem₁ := by
    refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) (oHat_tailWeights example1Elem₀)
      (oHat_tail example1Elem₀)
    rw [oHat_head_parts_of_mod_one_ne_zero h1₀ i]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      dsimp [example1Elem₀, example1Elem₁]
      simp only [MultipleParts.ofList_parts]
      decide
    · obtain rfl : i = 1 := Fin.ext h
      dsimp [example1Elem₀, example1Elem₁]
      simp only [MultipleParts.ofList_parts]
      decide
    · obtain rfl : i = 2 := Fin.ext h
      dsimp [example1Elem₀, example1Elem₁]
      simp only [MultipleParts.ofList_parts]
      decide
  have hc₁ : headModCount 1 example1Elem₁ = 7 := by
    rw [headModCount_def, Fin.sum_univ_three]
    dsimp [example1Elem₁]
    simp only [MultipleParts.ofList_parts]
    decide
  have h1₁ : headModCount 1 example1Elem₁ % 3 ≠ 0 := by omega
  have ho2 : oHat (oHat example1Elem₀) = example1Elem₂ := by
    rw [ho1]
    refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) (oHat_tailWeights example1Elem₁)
      (oHat_tail example1Elem₁)
    rw [oHat_head_parts_of_mod_one_ne_zero h1₁ i]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      dsimp [example1Elem₁, example1Elem₂]
      simp only [MultipleParts.ofList_parts]
      decide
    · obtain rfl : i = 1 := Fin.ext h
      dsimp [example1Elem₁, example1Elem₂]
      simp only [MultipleParts.ofList_parts]
      decide
    · obtain rfl : i = 2 := Fin.ext h
      dsimp [example1Elem₁, example1Elem₂]
      simp only [MultipleParts.ofList_parts]
      decide
  refine ⟨hc₀, ho1, ho2, ?_, ?_, ?_⟩
  · rw [vrRankOfVElement_def]
    dsimp [example1Elem₀]
    simp only [MultipleParts.ofList_parts]
    decide
  · rw [vrRankOfVElement_def]
    dsimp [example1Elem₁]
    simp only [MultipleParts.ofList_parts]
    decide
  · rw [vrRankOfVElement_def]
    dsimp [example1Elem₂]
    simp only [MultipleParts.ofList_parts]
    decide

/-- Decidability of `IsStaircase p` by bounding the staircase length `k ≤ n`. -/
instance instDecidableIsStaircase {n : ℕ} (p : Nat.Partition n) : Decidable (IsStaircase p) :=
  decidable_of_iff (∃ k : Fin (n + 1), p.parts = ((List.range k.1).map (· + 1) : Multiset ℕ))
    ⟨fun ⟨k, hk⟩ ↦ (isStaircase_iff p).mpr ⟨k.1, hk⟩, fun h ↦ by
      obtain ⟨k, hk⟩ := (isStaircase_iff p).mp h
      have hcard : k ≤ n := by
        have hlen : k = p.parts.card := by
          rw [hk, Multiset.coe_card, List.length_map, List.length_range]
        have hle : p.parts.card ≤ p.parts.sum := by
          simpa using p.parts.card_nsmul_le_sum (a := 1) fun _ ha ↦ p.parts_pos ha
        rw [p.parts_sum] at hle
        omega
      exact ⟨⟨k, Nat.lt_succ_of_le hcard⟩, hk⟩⟩

/-- Non-vacuous intended-domain witness: $V_{1,4}^{3n+2}$ satisfies `hlw_zz_congruence` and
`hlw_zz_equidistribution`, and at $n = 27$ (size `83`) it is nonempty (`example1Elem₀`) with
cardinality divisible by `3`. -/
theorem v14_nonvacuous_witness (n : ℕ) (c : ZMod 3) :
    3 ∣ Fintype.card (VElement 1 1 V14Tail (3 * n + 2)) ∧
      Fintype.card { x : VElement 1 1 V14Tail (3 * n + 2) //
        (vrRank (Equiv.refl _) x : ZMod 3) = c } =
        Fintype.card (VElement 1 1 V14Tail (3 * n + 2)) / 3 ∧
      0 < Fintype.card (VElement 1 1 V14Tail 83) :=
  ⟨hlw_zz_congruence (Equiv.refl _) staircase_sum_mod_three_ne_two,
    hlw_zz_equidistribution (Equiv.refl _) staircase_sum_mod_three_ne_two c,
    Fintype.card_pos_iff.mpr ⟨example1Elem₀⟩⟩

end Papers.arxiv_2103_02135
