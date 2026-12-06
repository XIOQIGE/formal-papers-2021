module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.BoundarySets
public import Papers.arxiv_2107_05886.Defs
public import Papers.arxiv_2107_05886.Probabilistic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Consistency from Boundary Sets

Formalizes Lemmas `co:csatisfiable`, `le:double`, and `lem:consistent` (`main.tex:1594–1698`)
and their instantiated consistency theorems for sparse hypergraphs (`r ≥ 2`, Section 4.3) and
digraphs (`r = 2`, Section 4.5) of Albert Atserias and Víctor Dalmau, *Promise Constraint
Satisfaction and Width* (`arXiv:2107.05886`).
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Lemmas `co:csatisfiable`, `le:double`, and `lem:consistent` (Unified over Boundary Rate) -/

/-- A partial map `h : Fin n → Option D_S` is consistent with a substructure `J` of `I` if there
exists a homomorphism `g : J → S` agreeing with `h` on `dom(h) ∩ J` (`main.tex:1615–1618`). -/
@[expose] def ConsistentWith {r n : ℕ} {D_S : Type*}
    (S : RelStructure (singleRelSig r) D_S)
    {I : RelStructure (singleRelSig r) (Fin n)} (J : Substructure I)
    (h : Fin n → Option D_S) : Prop :=
  ∃ g : Hom J.toRelStructure S,
    ∀ (x : Fin n) (hx : x ∈ J.dom) (a : D_S), h x = some a → g ⟨x, hx⟩ = a

/-- **Lemma `co:csatisfiable` (`main.tex:1594–1612`, unified)**: If every substructure with
`m ≤ c` tuples admits at least `δStar * m` boundary sets (`δStar > 0`), and `D_S` is nonempty,
then every substructure `J` with at most `c` tuples is homomorphic to `S`. -/
theorem substructure_hasHom_of_boundary_rate {r n : ℕ} {D_S : Type*} [Nonempty D_S]
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    {δStar c : ℝ} (hδStar : 0 < δStar)
    (hbnd : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
      ∃ 𝒟 : Finset (Finset (Fin n)),
        (∀ D ∈ 𝒟, IsBoundarySet S J' (↑D : Set (Fin n))) ∧
        (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
        δStar * (Nat.card (J'.rel ()) : ℝ) ≤ (𝒟.card : ℝ))
    (J : Substructure I) (hmc : (Nat.card (J.rel ()) : ℝ) ≤ c) :
    HasHom J.toRelStructure S := by
  classical
  have hstrong : ∀ N : ℕ, ∀ J' : Substructure I,
      J'.dom.toFinset.card = N → (Nat.card (J'.rel ()) : ℝ) ≤ c → HasHom J'.toRelStructure S := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro J' hcard hmc'
      rcases Nat.eq_zero_or_pos (Nat.card (J'.rel ())) with hm0 | hmpos
      · obtain ⟨d₀⟩ := ‹Nonempty D_S›
        refine ⟨⟨fun _ ↦ d₀, fun ⟨⟩ t ht ↦ ?_⟩⟩
        exfalso
        have hpos : 0 < Nat.card (J'.rel ()) := Nat.card_pos_iff.mpr ⟨⟨_, ht⟩, Set.toFinite _⟩
        omega
      · obtain ⟨𝒟, h𝒟b, _, h𝒟c⟩ := hbnd J' hmc'
        have h𝒟pos : 0 < 𝒟.card := by
          have hmposR : (0 : ℝ) < (Nat.card (J'.rel ()) : ℝ) := by exact_mod_cast hmpos
          have : (0 : ℝ) < (𝒟.card : ℝ) := lt_of_lt_of_le (mul_pos hδStar hmposR) h𝒟c
          exact_mod_cast this
        obtain ⟨D, hD⟩ := Finset.card_pos.mp h𝒟pos
        obtain ⟨hDne, hDsub, hDext⟩ := h𝒟b D hD
        let J'' := J'.restrictDom (↑D : Set (Fin n))ᶜ
        have hss : J''.dom.toFinset ⊂ J'.dom.toFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hx).1
          · intro heq
            rcases hDne with ⟨x, hxD⟩
            have hxJ' : x ∈ J'.dom.toFinset := Set.mem_toFinset.mpr (hDsub hxD)
            rw [← heq, Set.mem_toFinset] at hxJ'
            exact hxJ'.2 hxD
        have hlt : J''.dom.toFinset.card < N := hcard ▸ Finset.card_lt_card hss
        have hm'' : (Nat.card (J''.rel ()) : ℝ) ≤ c := by
          have hsub : J''.rel () ⊆ J'.rel () := fun _ ht ↦ ht.1
          have hle : Nat.card (J''.rel ()) ≤ Nat.card (J'.rel ()) :=
            Nat.card_mono (Set.toFinite _) hsub
          exact le_trans (by exact_mod_cast hle) hmc'
        obtain ⟨f⟩ := ih _ hlt J'' rfl hm''
        obtain ⟨f', _⟩ := hDext f
        exact ⟨f'⟩
  exact hstrong J.dom.toFinset.card J rfl hmc

/-- **Lemma `le:double` (`main.tex:1622–1650`, unified)**: If `|dom(h)| ≤ k` and `h` is consistent
with every substructure of `I` with at most `c / p` tuples, then under `c ≥ k p / δStar`, `h` is
consistent with every substructure of `I` with at most `c` tuples. -/
theorem consistentWith_double_of_boundary_rate {r n k : ℕ} {D_S : Type*} [Fintype D_S]
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    {δStar c : ℝ} (hδStar : 0 < δStar)
    (hC4 : (k : ℝ) * (Fintype.card D_S : ℝ) / δStar ≤ c)
    (hbnd : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
      ∃ 𝒟 : Finset (Finset (Fin n)),
        (∀ D ∈ 𝒟, IsBoundarySet S J' (↑D : Set (Fin n))) ∧
        (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
        δStar * (Nat.card (J'.rel ()) : ℝ) ≤ (𝒟.card : ℝ))
    {h : Fin n → Option D_S} (hdom : (partialDom h).card ≤ k)
    (hsmall : ∀ J' : Substructure I,
      (Nat.card (J'.rel ()) : ℝ) ≤ c / (Fintype.card D_S : ℝ) → ConsistentWith S J' h)
    (J : Substructure I) (hmc : (Nat.card (J.rel ()) : ℝ) ≤ c) :
    ConsistentWith S J h := by
  classical
  have hstrong : ∀ N : ℕ, ∀ J' : Substructure I,
      J'.dom.toFinset.card = N → (Nat.card (J'.rel ()) : ℝ) ≤ c → ConsistentWith S J' h := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro J' hcard hmc'
      by_cases hle : (Nat.card (J'.rel ()) : ℝ) ≤ c / (Fintype.card D_S : ℝ)
      · exact hsmall J' hle
      · push Not at hle
        by_contra hnot
        obtain ⟨𝒟, h𝒟b, h𝒟d, h𝒟c⟩ := hbnd J' hmc'
        -- Show every `D ∈ 𝒟` intersects `partialDom h`.
        have hhit : ∀ D ∈ 𝒟, ∃ x ∈ D, x ∈ partialDom h := by
          intro D hD
          obtain ⟨hDne, hDsub, hDext⟩ := h𝒟b D hD
          let J'' := J'.restrictDom (↑D : Set (Fin n))ᶜ
          have hss : J''.dom.toFinset ⊂ J'.dom.toFinset := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hx).1
            · intro heq
              rcases hDne with ⟨x, hxD⟩
              have hxJ' : x ∈ J'.dom.toFinset := Set.mem_toFinset.mpr (hDsub hxD)
              rw [← heq, Set.mem_toFinset] at hxJ'
              exact hxJ'.2 hxD
          have hlt : J''.dom.toFinset.card < N := hcard ▸ Finset.card_lt_card hss
          have hm'' : (Nat.card (J''.rel ()) : ℝ) ≤ c := by
            have hle' : Nat.card (J''.rel ()) ≤ Nat.card (J'.rel ()) :=
              Nat.card_mono (Set.toFinite _) (fun _ ht ↦ ht.1)
            exact le_trans (by exact_mod_cast hle') hmc'
          obtain ⟨gD, hgD⟩ := ih _ hlt J'' rfl hm''
          obtain ⟨hD', hhD'⟩ := hDext gD
          -- If `hD'` agreed with `h` on `D`, it would agree everywhere on `J'`.
          by_contra hnone
          push Not at hnone
          apply hnot
          refine ⟨hD', fun x hx a hxa ↦ ?_⟩
          have hxNotD : x ∉ (↑D : Set (Fin n)) := fun hxD ↦
            hnone x (Finset.mem_coe.mp hxD) (mem_partialDom.mpr (by rw [hxa]; rfl))
          rw [hhD' x hx hxNotD]
          exact hgD x ⟨hx, hxNotD⟩ a hxa
        choose pick hpickD hpickDom using hhit
        have h𝒟le : 𝒟.card ≤ (partialDom h).card := by
          have h1 : 𝒟.attach.card ≤ (partialDom h).card :=
            Finset.card_le_card_of_injOn (fun D ↦ pick D.1 D.2)
              (fun D _ ↦ Finset.mem_coe.mpr (hpickDom D.1 D.2))
              (fun D₁ _ D₂ _ heq ↦ Subtype.ext (by
                dsimp only at heq
                by_contra hne
                exact Finset.disjoint_left.mp (h𝒟d D₁.1 D₁.2 D₂.1 D₂.2 hne)
                  (hpickD D₁.1 D₁.2) (heq ▸ hpickD D₂.1 D₂.2)))
          simpa using h1
        have hp_pos : (0 : ℝ) < (Fintype.card D_S : ℝ) := by
          by_contra h0
          have hp0 : Fintype.card D_S = 0 := by
            have : (Fintype.card D_S : ℝ) ≤ 0 := le_of_not_gt h0
            have hnat : Fintype.card D_S ≤ 0 := by exact_mod_cast this
            omega
          rw [hp0, Nat.cast_zero, div_zero] at hle
          -- If `D_S` were empty, `h` has empty domain so `k ≥ 0`; `c ≥ 0` while `hle : 0 < m`,
          --Wait: if `Fintype.card D_S = 0`, `c / 0 = 0`, and `hsmall` fails anyway, wait:
          -- actually `𝒟.card ≥ δStar * m > 0` while `(partialDom h).card = 0`!
          have hdom0 : (partialDom h).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases Option.isSome_iff_exists.mp (mem_partialDom.mp hx) with ⟨a, _⟩
            exact (Fintype.card_eq_zero_iff.mp hp0).elim a
          have h𝒟pos : 0 < 𝒟.card := by
            have : (0 : ℝ) < (𝒟.card : ℝ) := lt_of_lt_of_le (mul_pos hδStar hle) h𝒟c
            exact_mod_cast this
          omega
        have hk_lt_𝒟 : (k : ℝ) < (𝒟.card : ℝ) := by
          have hk_le : (k : ℝ) ≤ δStar * (c / (Fintype.card D_S : ℝ)) := by
            have h1 : (k : ℝ) * (Fintype.card D_S : ℝ) ≤ c * δStar := (div_le_iff₀ hδStar).mp hC4
            have h2 : (k : ℝ) ≤ c * δStar / (Fintype.card D_S : ℝ) := (le_div_iff₀ hp_pos).mpr h1
            linarith [show δStar * (c / (Fintype.card D_S : ℝ)) =
              c * δStar / (Fintype.card D_S : ℝ) by ring]
          have hstrict :
              δStar * (c / (Fintype.card D_S : ℝ)) < δStar * (Nat.card (J'.rel ()) : ℝ) :=
            mul_lt_mul_of_pos_left hle hδStar
          linarith
        have h𝒟le_k : (𝒟.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h𝒟le.trans hdom
        linarith
  exact hstrong J.dom.toFinset.card J rfl hmc

/-- **Lemma `lem:consistent` (`main.tex:1658–1698`, unified)**: Under the boundary-set lower bound
rate `δStar > 0`, `c ≥ k p / δStar`, `r ≥ 2`, `[Nonempty D_S]`, and `k ≥ 1 → 1 ≤ c`, there exists
a `k`-strategy on `I` and `S` (`I ≤_k S`). -/
theorem kConsistent_of_boundary_rate {r n k : ℕ} {D_S : Type*} [Fintype D_S] [Nonempty D_S]
    {S : RelStructure (singleRelSig r) D_S}
    {I : RelStructure (singleRelSig r) (Fin n)}
    (hr : 2 ≤ r)
    {δStar c : ℝ} (hδStar : 0 < δStar)
    (hC4 : (k : ℝ) * (Fintype.card D_S : ℝ) / δStar ≤ c)
    (hc1 : 1 ≤ k → 1 ≤ c)
    (hbnd : ∀ J' : Substructure I, (Nat.card (J'.rel ()) : ℝ) ≤ c →
      ∃ 𝒟 : Finset (Finset (Fin n)),
        (∀ D ∈ 𝒟, IsBoundarySet S J' (↑D : Set (Fin n))) ∧
        (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
        δStar * (Nat.card (J'.rel ()) : ℝ) ≤ (𝒟.card : ℝ)) :
    KConsistent I S k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine ⟨{fun _ ↦ none}, ⟨fun _ ↦ none, rfl⟩, ?_, ?_, ?_⟩
    · rintro h rfl ⟨⟩ t s _ hts
      have h0 := hts ⟨0, by change 0 < r; omega⟩
      cases h0
    · rintro h rfl X
      exact restrictPartial_none X
    · intro _ _ hlt
      omega
  have hc_ge1 : 1 ≤ c := hc1 hkpos
  let H : Set (Fin n → Option D_S) :=
    {h | (partialDom h).card ≤ k ∧
      ∀ J : Substructure I, (Nat.card (J.rel ()) : ℝ) ≤ c → ConsistentWith S J h}
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · -- Nonempty: empty partial map belongs to `H` by `co:csatisfiable`.
    refine ⟨fun _ ↦ none, by simp, fun J hJc ↦ ?_⟩
    obtain ⟨g⟩ := substructure_hasHom_of_boundary_rate hδStar hbnd J hJc
    exact ⟨g, fun _ _ _ h ↦ by cases h⟩
  · -- Every `h ∈ H` is a partial homomorphism (test on the 1-tuple substructure `{t}`).
    rintro h ⟨_, hcons⟩ ⟨⟩ t s ht hts
    let Jt : Substructure I :=
      { dom := Set.range t
        rel := fun _ ↦ {t}
        rel_subset := fun ⟨⟩ _ hmem ↦ by rwa [Set.mem_singleton_iff.mp hmem]
        rel_mem_dom := fun ⟨⟩ u hu i ↦ by rw [Set.mem_singleton_iff.mp hu]; exact ⟨i, rfl⟩ }
    have hJt_card : (Nat.card (Jt.rel ()) : ℝ) ≤ c := by
      have h1 : Nat.card (Jt.rel ()) = 1 := by simp [Jt]
      rw [h1, Nat.cast_one]
      exact hc_ge1
    obtain ⟨g, hg⟩ := hcons Jt hJt_card
    have htJt : (fun i ↦ (⟨t i, ⟨i, rfl⟩⟩ : Jt.dom)) ∈ Jt.toRelStructure.rel () := rfl
    have hmem := g.map_rel () _ htJt
    convert hmem using 1
    ext i
    exact (hg (t i) ⟨i, rfl⟩ (s i) (hts i)).symm
  · -- Closed under restrictions.
    rintro h ⟨hdom, hcons⟩ X
    refine ⟨?_, ?_⟩
    · refine le_trans (Finset.card_le_card ?_) hdom
      intro x hx
      exact (mem_partialDom_restrictPartial.mp hx).2
    · intro J hJc
      obtain ⟨g, hg⟩ := hcons J hJc
      refine ⟨g, fun x hx a hxa ↦ hg x hx a (restrictPartial_eq_some_iff.mp hxa).2⟩
  · -- Extension property up to `k`.
    rintro h ⟨_, hcons⟩ hlt x hx
    have hdom_upd : ∀ a : D_S, (partialDom (updatePartial h x a)).card ≤ k := fun a ↦ by
      have heq : partialDom (updatePartial h x a) = insert x (partialDom h) := by
        ext y
        simp only [mem_partialDom, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updatePartial_of_ne h hyx, hyx]
      rw [heq, Finset.card_insert_of_notMem (by rw [mem_partialDom, hx]; simp)]
      omega
    -- Claim: some `a : D_S` makes `updatePartial h x a` consistent with all `≤ c / p` subs.
    have hex_small : ∃ a : D_S, ∀ J : Substructure I,
        (Nat.card (J.rel ()) : ℝ) ≤ c / (Fintype.card D_S : ℝ) →
          ConsistentWith S J (updatePartial h x a) := by
      by_contra hno
      push Not at hno
      choose Ja hJa_card hJa_not using hno
      let Junion : Substructure I := Substructure.iUnion Ja
      have hcard_union : (Nat.card (Junion.rel ()) : ℝ) ≤ c := by
        have hnat : Nat.card (Junion.rel ()) ≤ ∑ a : D_S, Nat.card ((Ja a).rel ()) := by
          have htoFin : (Junion.rel ()).toFinset =
              Finset.univ.biUnion fun a : D_S ↦ ((Ja a).rel ()).toFinset := by
            ext t
            simp [Junion, Substructure.iUnion_rel]
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, htoFin]
          refine (Finset.card_biUnion_le).trans ?_
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [Set.toFinset_card, Nat.card_eq_fintype_card]
        have hp_pos : (0 : ℝ) < (Fintype.card D_S : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := D_S)
        calc
          (Nat.card (Junion.rel ()) : ℝ)
              ≤ ∑ a : D_S, (Nat.card ((Ja a).rel ()) : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ _a : D_S, (c / (Fintype.card D_S : ℝ)) :=
                Finset.sum_le_sum fun a _ ↦ hJa_card a
          _ = (Fintype.card D_S : ℝ) * (c / (Fintype.card D_S : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = c := mul_div_cancel₀ c hp_pos.ne'
      obtain ⟨g, hg⟩ := hcons Junion hcard_union
      by_cases hxU : x ∈ Junion.dom
      · let a₀ : D_S := g ⟨x, hxU⟩
        apply hJa_not a₀
        refine ⟨⟨fun y ↦ g ⟨y.1, Set.mem_iUnion.mpr ⟨a₀, y.2⟩⟩, fun ⟨⟩ t ht ↦
          g.map_rel () (fun i ↦ ⟨(t i).1, Set.mem_iUnion.mpr ⟨a₀, (t i).2⟩⟩)
            (Set.mem_iUnion.mpr ⟨a₀, ht⟩)⟩, ?_⟩
        intro y hy b hyb
        by_cases hyx : y = x
        · subst hyx
          simp only [updatePartial_self, Option.some.injEq] at hyb
          rw [← hyb]
          rfl
        · rw [updatePartial_of_ne h hyx] at hyb
          exact hg y (Set.mem_iUnion.mpr ⟨a₀, hy⟩) b hyb
      · obtain ⟨a₀⟩ := ‹Nonempty D_S›
        apply hJa_not a₀
        refine ⟨⟨fun y ↦ g ⟨y.1, Set.mem_iUnion.mpr ⟨a₀, y.2⟩⟩, fun ⟨⟩ t ht ↦
          g.map_rel () (fun i ↦ ⟨(t i).1, Set.mem_iUnion.mpr ⟨a₀, (t i).2⟩⟩)
            (Set.mem_iUnion.mpr ⟨a₀, ht⟩)⟩, ?_⟩
        intro y hy b hyb
        have hyx : y ≠ x := fun heq ↦ hxU (heq ▸ Set.mem_iUnion.mpr ⟨a₀, hy⟩)
        rw [updatePartial_of_ne h hyx] at hyb
        exact hg y (Set.mem_iUnion.mpr ⟨a₀, hy⟩) b hyb
    rcases hex_small with ⟨a, ha_small⟩
    refine ⟨a, hdom_upd a, fun J hJc ↦
      consistentWith_double_of_boundary_rate hδStar hC4 hbnd (hdom_upd a) ha_small J hJc⟩

/-! ### Instantiated Consistency Theorems (General `r ≥ 2` and Digraph `r = 2`) -/

/-- **General Consistency Theorem (Section 4.3, `lem:consistent`)**: If `H : HypergraphState n r`
produces an `(α, β)`-sparse structure `I = I(H)` and Conditions C1, C2, C4, C5 hold along with
Assumption A1 on `S`, then `I ≤_k S`. -/
theorem kConsistent_of_sparse {r n k : ℕ} {D_S : Type*} [Fintype D_S] [Nonempty D_S]
    {S : RelStructure (singleRelSig r) D_S}
    (hr : 2 ≤ r)
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    {δ β α c : ℝ}
    (hδ0 : 0 < δ) (hC1 : δ ≤ 1 / (((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ)))
    (hβ : 0 < β) (hC2 : β ≤ (1 + δ) / ((r - 1 : ℕ) : ℝ))
    (hα : 0 < α) (hC4 : (k : ℝ) * (Fintype.card D_S : ℝ) / δ ≤ c)
    (hC5 : c / (α * β) ≤ (n : ℝ))
    {H : HypergraphState n r} (hsparse : IsSparse α β (hypergraphStruct H)) :
    KConsistent (hypergraphStruct H) S k := by
  have hinj : ∀ t ∈ (hypergraphStruct H).rel (), Function.Injective t := by
    rintro t ⟨e, _, rfl⟩
    exact edgeOrderTuple_injective e
  have hexp : ∀ J' : Substructure (hypergraphStruct H), (Nat.card (J'.rel ()) : ℝ) ≤ c →
      ((r - 1 : ℕ) : ℝ) * (Nat.card (J'.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J'.dom : ℝ) :=
    fun J' hmc ↦ (sparse_card_dom_gt hsparse hδ0 hβ hC2 hC5 hα J' hmc).1
  have hc1 : 1 ≤ k → 1 ≤ c := fun hk1 ↦ by
    have hδle1 : δ ≤ 1 := hC1.trans (by
      have hge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
        have h2 : (1 : ℝ) ≤ ((3 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
        nlinarith
      exact div_le_one_of_le₀ hge1 (by positivity))
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpR : (1 : ℝ) ≤ (Fintype.card D_S : ℝ) := by exact_mod_cast Fintype.card_pos (α := D_S)
    have hge : (1 : ℝ) ≤ (k : ℝ) * (Fintype.card D_S : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    exact hge.trans hC4
  exact kConsistent_of_boundary_rate hr hδ0 hC4 hc1
    (fun J' hmc ↦ lot_of_boundaries hr hA1 hinj hδ0 hC1 hexp J' hmc)

/-- **Digraph Consistency Theorem (Section 4.5, `sec:digraphs`)**: For `r = 2`, under improved
Conditions C1' (`0 < δ < 1/2`) and C4' (`c ≥ k p / δ'` with `δ' = (1 - 2δ) / (6(1 + δ))`),
together with C2, C5, Assumption A1, and `(α, β)`-sparsity of `I = I(H)`, we have `I ≤_k S`. -/
theorem kConsistent_of_sparse_digraph {n k : ℕ} {D_S : Type*} [Fintype D_S] [Nonempty D_S]
    {S : RelStructure (singleRelSig 2) D_S}
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    {δ β α c : ℝ}
    (hδ0 : 0 < δ) (hC1' : δ < 1 / 2)
    (hβ : 0 < β) (hC2 : β ≤ 1 + δ)
    (hα : 0 < α)
    (hC4' : (k : ℝ) * (Fintype.card D_S : ℝ) / ((1 - 2 * δ) / (6 * (1 + δ))) ≤ c)
    (hC5 : c / (α * β) ≤ (n : ℝ))
    {H : HypergraphState n 2} (hsparse : IsSparse α β (hypergraphStruct H)) :
    KConsistent (hypergraphStruct H) S k := by
  have hinj : ∀ t ∈ (hypergraphStruct H).rel (), Function.Injective t := by
    rintro t ⟨e, _, rfl⟩
    exact edgeOrderTuple_injective e
  set δ' : ℝ := (1 - 2 * δ) / (6 * (1 + δ))
  have hδ'pos : 0 < δ' := div_pos (by linarith) (by linarith)
  have hδ'le1 : δ' ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hexp : ∀ J' : Substructure (hypergraphStruct H), (Nat.card (J'.rel ()) : ℝ) ≤ c →
      (Nat.card (J'.rel ()) : ℝ) / (1 + δ) ≤ (Nat.card J'.dom : ℝ) := fun J' hmc ↦ by
    have hC2' : β ≤ (1 + δ) / ((2 - 1 : ℕ) : ℝ) := by simpa using hC2
    simpa using (sparse_card_dom_gt hsparse hδ0 hβ hC2' hC5 hα J' hmc).1
  have hc1 : 1 ≤ k → 1 ≤ c := fun hk1 ↦ by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpR : (1 : ℝ) ≤ (Fintype.card D_S : ℝ) := by exact_mod_cast Fintype.card_pos (α := D_S)
    have hge : (1 : ℝ) ≤ (k : ℝ) * (Fintype.card D_S : ℝ) / δ' := by
      rw [le_div_iff₀ hδ'pos]
      nlinarith
    exact hge.trans hC4'
  exact kConsistent_of_boundary_rate le_rfl hδ'pos hC4' hc1
    (fun J' hmc ↦ lot_of_boundaries_digraph hA1 hinj hδ0 hC1' hexp J' hmc)

end Papers.arxiv_2107_05886
