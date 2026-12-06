module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.MinEPReductionDefs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasible Matching Structure and Lemma 6 (`lem:perfect`, Section 3)

Proves `epInstance_feasible_structure` (bijectivity on `C ∪ F ↔ V` and gadget perfection on every
`S^e ↔ T^e`) and **Lemma 6** (`lemma_perfect`, `main.tex:209-214`) for the 0-1 Min-EP HRLQ
reduction.

## Main results

- `Papers.arxiv_2110_15559.epInstance_feasible_structure`: global decomposition of feasible
  matchings in `epInstance`.
- `Papers.arxiv_2110_15559.lemma_perfect`: **Lemma 6** (`lem:perfect`).
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching

private lemma idxOf_three_0 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α} :
    [x, y, z].idxOf x = 0 := by simp

private lemma idxOf_three_1 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α} (hxy : x ≠ y) :
    [x, y, z].idxOf y = 1 := by simp [hxy]

private lemma idxOf_three_2 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    [x, y, z].idxOf z = 2 := by simp [hxz, hyz]

private lemma idxOf_two_0 {α : Type*} [BEq α] [LawfulBEq α] {x y : α} :
    [x, y].idxOf x = 0 := by simp

private lemma idxOf_two_1 {α : Type*} [BEq α] [LawfulBEq α] {x y : α} (hxy : x ≠ y) :
    [x, y].idxOf y = 1 := by simp [hxy]

private lemma epInstance_resRank_some {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (r h : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).resRank r (some h) =
      ((epRawInstance n edges K).resPrefs[r.1]'
        ((epRawInstance_isValid hedges hK).len_resPrefs ▸ r.2)).idxOf h.1 :=
  resRank_some_eq_raw (epRawInstance_isValid hedges hK) r h

private lemma epInstance_hospRank {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (h r : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).hospRank h r =
      ((epRawInstance n edges K).hospPrefs[h.1]'
        ((epRawInstance_isValid hedges hK).len_hospPrefs ▸ h.2)).idxOf r.1 :=
  hospRank_eq_raw (epRawInstance_isValid hedges hK) h r

/-! ### Gadget Matchings `M_0`, `M_1` and Gadget Perfection -/

/-- Canonical perfect matching `M^{e}_0` on gadget `g_e` (`main.tex:184-185`):
`s_{0, a} ↦ t_{0, a}` and `s_{1, a} ↦ t_{1, (a+1) mod l}`. -/
@[expose] def epGadgetM0 (n l e b a : ℕ) : ℕ :=
  if b = 0 then epHospT n l e 0 a else epHospT n l e 1 ((a + 1) % l)

/-- Canonical perfect matching `M^{e}_1` on gadget `g_e` (`main.tex:186-187`):
`s_{0, 0} ↦ t_{1, 0}`, `s_{0, a} ↦ t_{0, (a+1) mod l}` (`a > 0`), `s_{1, 0} ↦ t_{0, 1}`,
`s_{1, a} ↦ t_{1, a}` (`a > 0`). -/
@[expose] def epGadgetM1 (n l e b a : ℕ) : ℕ :=
  if b = 0 then
    if a = 0 then epHospT n l e 1 0 else epHospT n l e 0 ((a + 1) % l)
  else
    if a = 0 then epHospT n l e 0 1 else epHospT n l e 1 a

/-- Value of `epGadgetM0` on side `b = 0`. -/
theorem epGadgetM0_zero (n l e a : ℕ) : epGadgetM0 n l e 0 a = epHospT n l e 0 a := rfl

/-- Value of `epGadgetM0` on side `b = 1`. -/
theorem epGadgetM0_one (n l e a : ℕ) : epGadgetM0 n l e 1 a = epHospT n l e 1 ((a + 1) % l) := rfl

/-- Value of `epGadgetM1` on `(b, a) = (0, 0)`. -/
theorem epGadgetM1_zero_zero (n l e : ℕ) : epGadgetM1 n l e 0 0 = epHospT n l e 1 0 := rfl

/-- Value of `epGadgetM1` on `b = 0`, `a ≠ 0`. -/
theorem epGadgetM1_zero_ne_zero {n l e a : ℕ} (ha : a ≠ 0) :
    epGadgetM1 n l e 0 a = epHospT n l e 0 ((a + 1) % l) := by simp [epGadgetM1, ha]

/-- Value of `epGadgetM1` on `(b, a) = (1, 0)`. -/
theorem epGadgetM1_one_zero (n l e : ℕ) : epGadgetM1 n l e 1 0 = epHospT n l e 0 1 := rfl

/-- Value of `epGadgetM1` on `b = 1`, `a ≠ 0`. -/
theorem epGadgetM1_one_ne_zero {n l e a : ℕ} (ha : a ≠ 0) :
    epGadgetM1 n l e 1 a = epHospT n l e 1 a := by simp [epGadgetM1, ha]

/-- `epGadgetM0` always outputs a valid hospital index `< n + 2 * m * l`. -/
theorem epGadgetM0_lt {n l m e b a : ℕ} (he : e < m) (ha : a < l) :
    epGadgetM0 n l e b a < n + 2 * m * l := by
  unfold epGadgetM0; split_ifs
  · exact epResS_lt he (by omega) ha
  · exact epResS_lt he (by omega) (Nat.mod_lt _ (by omega))

/-- `epGadgetM1` always outputs a valid hospital index `< n + 2 * m * l` when `2 ≤ l`. -/
theorem epGadgetM1_lt {n l m e b a : ℕ} (he : e < m) (ha : a < l) (hl : 2 ≤ l) :
    epGadgetM1 n l e b a < n + 2 * m * l := by
  unfold epGadgetM1; split_ifs
  · exact epResS_lt he (by omega) (by omega)
  · exact epResS_lt he (by omega) (Nat.mod_lt _ (by omega))
  · exact epResS_lt he (by omega) (by omega)
  · exact epResS_lt he (by omega) ha

/-- Every image of `epGadgetM0` is a gadget hospital (`≥ n`). -/
theorem epGadgetM0_ge_n (n l e b a : ℕ) : n ≤ epGadgetM0 n l e b a := by
  unfold epGadgetM0; simp only [epHospT_eq_add]; split_ifs <;> omega

/-- Every image of `epGadgetM1` is a gadget hospital (`≥ n`). -/
theorem epGadgetM1_ge_n (n l e b a : ℕ) : n ≤ epGadgetM1 n l e b a := by
  unfold epGadgetM1; simp only [epHospT_eq_add]; split_ifs <;> omega

/-- A matching `M` matches gadget `e` perfectly between `S^e` and `T^e` if every resident in `S^e`
is matched to an acceptable hospital in `T^e` and every hospital in `T^e` receives exactly one
resident from `S^e`. -/
@[expose] def IsGadgetPerfect {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (M : ManyToOneMatching (n + 2 * edges.length * epGadgetLen n)
      (n + 2 * edges.length * epGadgetLen n))
    (e : ℕ) (he : e < edges.length) : Prop :=
  let I := epInstance hedges hK
  let l := epGadgetLen n
  (∀ b (hb : b < 2) a (ha : a < l),
    ∃ (b' : ℕ) (hb' : b' < 2) (a' : ℕ) (ha' : a' < l),
      M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩ =
        some ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ ∧
      I.Acceptable ⟨epResS n l e b a, epResS_lt he hb ha⟩
        ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩) ∧
  (∀ b' (hb' : b' < 2) a' (ha' : a' < l),
    (M.residents ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩).card = 1)

/-- `epGadgetM0` maps `(b, a)` into `T^e`. -/
theorem epGadgetM0_eq_hospT {n l e b a : ℕ} (ha : a < l) :
    ∃ b' < 2, ∃ a' < l, epGadgetM0 n l e b a = epHospT n l e b' a' := by
  unfold epGadgetM0; split_ifs
  · exact ⟨0, by omega, a, ha, rfl⟩
  · exact ⟨1, by omega, (a + 1) % l, Nat.mod_lt _ (by omega), rfl⟩

/-- `epGadgetM1` maps `(b, a)` into `T^e` whenever `2 ≤ l`. -/
theorem epGadgetM1_eq_hospT {n l e b a : ℕ} (ha : a < l) (hl : 2 ≤ l) :
    ∃ b' < 2, ∃ a' < l, epGadgetM1 n l e b a = epHospT n l e b' a' := by
  unfold epGadgetM1; split_ifs
  · exact ⟨1, by omega, 0, by omega, rfl⟩
  · exact ⟨0, by omega, (a + 1) % l, Nat.mod_lt _ (by omega), rfl⟩
  · exact ⟨0, by omega, 1, by omega, rfl⟩
  · exact ⟨1, by omega, a, ha, rfl⟩

/-- `epGadgetM0` is injective in `(b, a)` on `{0, 1} × {0, ..., l - 1}`. -/
theorem epGadgetM0_inj {n l e b₁ a₁ b₂ a₂ : ℕ}
    (hb₁ : b₁ < 2) (hb₂ : b₂ < 2) (ha₁ : a₁ < l) (ha₂ : a₂ < l)
    (h : epGadgetM0 n l e b₁ a₁ = epGadgetM0 n l e b₂ a₂) : b₁ = b₂ ∧ a₁ = a₂ := by
  have hl_pos : 0 < l := by omega
  unfold epGadgetM0 at h
  split_ifs at h with hb1 hb2
  · have := epResS_inj (by omega) (by omega) ha₁ ha₂ h; exact ⟨by omega, this.2.2⟩
  · have := epResS_inj (by omega) (by omega) ha₁ (Nat.mod_lt _ hl_pos) h; omega
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) ha₂ h; omega
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) (Nat.mod_lt _ hl_pos) h
    have hmod : (a₁ + 1) % l = (a₂ + 1) % l := this.2.2
    have ha_eq : a₁ = a₂ := by
      by_cases h1l : a₁ + 1 < l <;> by_cases h2l : a₂ + 1 < l
      · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1l, show a₂ + 1 = l by omega, Nat.mod_self] at hmod; omega
      · rw [show a₁ + 1 = l by omega, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hmod; omega
      · omega
    exact ⟨by omega, ha_eq⟩

/-- `epGadgetM1` is injective in `(b, a)` on `{0, 1} × {0, ..., l - 1}` when `5 ≤ l`. -/
theorem epGadgetM1_inj {n l e b₁ a₁ b₂ a₂ : ℕ} (hl5 : 5 ≤ l)
    (hb₁ : b₁ < 2) (hb₂ : b₂ < 2) (ha₁ : a₁ < l) (ha₂ : a₂ < l)
    (h : epGadgetM1 n l e b₁ a₁ = epGadgetM1 n l e b₂ a₂) : b₁ = b₂ ∧ a₁ = a₂ := by
  have hl_pos : 0 < l := by omega
  unfold epGadgetM1 at h
  split_ifs at h with hb1 hb2 ha1 ha2 ha1' ha2' ha1'' ha2''
  · exact ⟨by omega, by omega⟩
  · have := epResS_inj (by omega) (by omega) hl_pos (Nat.mod_lt _ hl_pos) h; omega
  · have := epResS_inj (by omega) (by omega) hl_pos (by omega) h; omega
  · have := epResS_inj (by omega) (by omega) hl_pos ha₂ h; omega
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) hl_pos h; omega
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) (Nat.mod_lt _ hl_pos) h
    have hmod1 : (a₁ + 1) % l = (a₂ + 1) % l := this.2.2
    have ha_eq : a₁ = a₂ := by
      by_cases h1l : a₁ + 1 < l <;> by_cases h2l : a₂ + 1 < l
      · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hmod1; omega
      · rw [Nat.mod_eq_of_lt h1l, show a₂ + 1 = l by omega, Nat.mod_self] at hmod1; omega
      · rw [show a₁ + 1 = l by omega, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hmod1; omega
      · omega
    exact ⟨by omega, ha_eq⟩
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) (by omega) h
    have hmod1 : (a₁ + 1) % l = 1 := this.2.2
    by_cases h1l : a₁ + 1 < l
    · rw [Nat.mod_eq_of_lt h1l] at hmod1; omega
    · rw [show a₁ + 1 = l by omega, Nat.mod_self] at hmod1; omega
  · have := epResS_inj (by omega) (by omega) (Nat.mod_lt _ hl_pos) ha₂ h; omega
  · have := epResS_inj (by omega) (by omega) (by omega) hl_pos h; omega
  · have := epResS_inj (by omega) (by omega) (by omega) (Nat.mod_lt _ hl_pos) h
    have hmod2 : 1 = (a₂ + 1) % l := this.2.2
    by_cases h2l : a₂ + 1 < l
    · rw [Nat.mod_eq_of_lt h2l] at hmod2; omega
    · rw [show a₂ + 1 = l by omega, Nat.mod_self] at hmod2; omega
  · exact ⟨by omega, by omega⟩
  · have := epResS_inj (by omega) (by omega) (by omega) ha₂ h; omega
  · have := epResS_inj (by omega) (by omega) ha₁ hl_pos h; omega
  · have := epResS_inj (by omega) (by omega) ha₁ (Nat.mod_lt _ hl_pos) h; omega
  · have := epResS_inj (by omega) (by omega) ha₁ (by omega) h; omega
  · have := epResS_inj (by omega) (by omega) ha₁ ha₂ h; exact ⟨by omega, this.2.2⟩

/-- Every pair assigned by `epGadgetM0` is acceptable to the resident in `S^e` when `2 ≤ l`. -/
theorem epGadgetM0_mem_pref (n l e u v b a : ℕ) (hb : b < 2) (hl : 2 ≤ l) :
    epGadgetM0 n l e b a ∈ (if b = 0 then epResPrefS0 n l e u a else epResPrefS1 n l e v a) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [↓reduceIte, epGadgetM0_zero]
    by_cases ha0 : a = 0
    · subst ha0; rw [epResPrefS0_zero]; simp
    · rw [epResPrefS0_ne_zero ha0]; simp
  · simp only [one_ne_zero, ↓reduceIte, epGadgetM0_one]
    by_cases ha0 : a = 0
    · subst ha0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), epResPrefS1_zero]; simp
    · rw [epResPrefS1_ne_zero ha0]; simp

/-- Every pair assigned by `epGadgetM1` is acceptable to the resident in `S^e`. -/
theorem epGadgetM1_mem_pref (n l e u v b a : ℕ) (hb : b < 2) :
    epGadgetM1 n l e b a ∈ (if b = 0 then epResPrefS0 n l e u a else epResPrefS1 n l e v a) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0; rw [epGadgetM1_zero_zero, epResPrefS0_zero]; simp
    · rw [epGadgetM1_zero_ne_zero ha0, epResPrefS0_ne_zero ha0]; simp
  · simp only [one_ne_zero, ↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0; rw [epGadgetM1_one_zero, epResPrefS1_zero]; simp
    · rw [epGadgetM1_one_ne_zero ha0, epResPrefS1_ne_zero ha0]; simp

/-- Every feasible matching of `epInstance` matches every resident to a hospital (bijection) and
maps `C ∪ F` bijectively onto `V` and each `S^e` perfectly onto `T^e` (`main.tex:179`). -/
theorem epInstance_feasible_structure {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {M : ManyToOneMatching (n + 2 * edges.length * epGadgetLen n)
      (n + 2 * edges.length * epGadgetLen n)}
    (hM : (epInstance hedges hK).IsFeasibleMatching M) :
    (∀ h, (M.residents h).card = 1) ∧
    (∀ r, (M.hospital r).isSome) ∧
    (∀ r h, M.hospital r = some h → (r.1 < n ↔ h.1 < n)) ∧
    (∀ e (he : e < edges.length), IsGadgetPerfect hedges hK M e he) := by
  let I := epInstance hedges hK
  let l := epGadgetLen n
  let N := n + 2 * edges.length * l
  have hl_pos : 0 < l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; omega
  have hcard : ∀ h : Fin N, (M.residents h).card = 1 := by
    intro h
    have hlo : (epInstance hedges hK).lower h ≤ (M.residents h).card := hM.lower_le_card h
    have hhi : (M.residents h).card ≤ (epInstance hedges hK).quota h := hM.card_le_upper h
    have hlo1 : (epInstance hedges hK).lower h = 1 := epInstance_lower hedges hK h
    have hhi1 : (epInstance hedges hK).quota h = 1 := epInstance_quota hedges hK h
    omega
  have hmatched : ∀ r : Fin N, (M.hospital r).isSome := by
    have hsum : M.matchedResidents.card = N := by
      have hbi : M.matchedResidents = (Finset.univ : Finset (Fin N)).biUnion M.residents := by
        ext r
        simp only [ManyToOneMatching.mem_matchedResidents, Finset.mem_biUnion, Finset.mem_univ,
          true_and, ManyToOneMatching.mem_residents, Option.isSome_iff_exists]
        exact Iff.rfl
      rw [hbi, Finset.card_biUnion]
      · simp [hcard]
      · intro h₁ _ h₂ _ hne
        refine Finset.disjoint_left.2 fun r hr₁ hr₂ ↦ ?_
        rw [ManyToOneMatching.mem_residents] at hr₁ hr₂
        exact hne (Option.some.inj (hr₁.symm.trans hr₂))
    have hall : M.matchedResidents = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hsum, N, l])
    intro r
    have : r ∈ M.matchedResidents := hall ▸ Finset.mem_univ r
    exact ManyToOneMatching.mem_matchedResidents.1 this
  have hinj : ∀ r₁ r₂ h, M.hospital r₁ = some h → M.hospital r₂ = some h → r₁ = r₂ := by
    intro r₁ r₂ h h1 h2
    have hsub : ({r₁, r₂} : Finset (Fin N)) ⊆ M.residents h := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ManyToOneMatching.mem_residents.2 ‹_›
    by_contra hne
    have h2' := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hcard h] at h2'
    omega
  have hCF_to_V : ∀ r h, M.hospital r = some h → r.1 < n → h.1 < n := by
    intro r h hMr hrn
    have hir := (I.isFeasibleMatching_iff.1 hM).1 r h hMr
    have hmem : h.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'
        ((epRawInstance_isValid hedges hK).len_resPrefs ▸ r.2) := by
      rw [← (epRawInstance n edges K).map_val_resPref (epRawInstance_isValid hedges hK) r]
      exact List.mem_map_of_mem hir.1
    simp only [epRawInstance_resPrefs, getElem_epResPrefs_lt hrn, List.mem_range] at hmem
    exact hmem
  have hV_from_CF : ∀ r h, M.hospital r = some h → h.1 < n → r.1 < n := by
    intro r h hMr hhn
    let f : Fin N → Fin N := fun x ↦ (M.hospital x).get (hmatched x)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      exact hinj x y (f x) (Option.some_get (hmatched x)).symm
        (hxy ▸ (Option.some_get (hmatched y)).symm)
    let S_lt : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ x.1 < n
    have himg_sub : S_lt.image f ⊆ S_lt := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hCF_to_V x (f x) (Option.some_get (hmatched x)).symm (Finset.mem_filter.1 hx).2⟩
    have himg_eq : S_lt.image f = S_lt :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective _ hf_inj])
    have hh_mem : h ∈ S_lt.image f := himg_eq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ h, hhn⟩
    rcases Finset.mem_image.1 hh_mem with ⟨r', hr', hr'eq⟩
    have hMr' : M.hospital r' = some h := hr'eq ▸ (Option.some_get (hmatched r')).symm
    have : r = r' := hinj r r' h hMr hMr'
    subst this
    exact (Finset.mem_filter.1 hr').2
  refine ⟨hcard, hmatched, fun r h hMr ↦ ⟨hCF_to_V r h hMr, hV_from_CF r h hMr⟩, ?_⟩
  intro e he
  refine ⟨?_, fun b' hb' a' ha' ↦ hcard _⟩
  intro b hb a ha
  let r : Fin N := ⟨epResS n l e b a, epResS_lt he hb ha⟩
  obtain ⟨h, hMr⟩ := Option.isSome_iff_exists.1 (hmatched r)
  have hir := (I.isFeasibleMatching_iff.1 hM).1 r h hMr
  have hh_ge : n ≤ h.1 := by
    by_contra hlt
    have hrn : r.1 < n := hV_from_CF r h hMr (by omega)
    have : n ≤ r.1 := by dsimp only [r]; simp only [epResS_eq_add]; omega
    omega
  obtain ⟨e', b', a', he', hb', ha', hh_eq⟩ := decode_ge_n hl_pos hh_ge h.2
  have hmem : h.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'
      ((epRawInstance_isValid hedges hK).len_resPrefs ▸ r.2) := by
    rw [← (epRawInstance n edges K).map_val_resPref (epRawInstance_isValid hedges hK) r]
    exact List.mem_map_of_mem hir.1
  have hr_eq : r.1 = epResS n l e b a := rfl
  simp_rw [hr_eq] at hmem
  simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb ha] at hmem
  have hl5 : 5 ≤ l := by
    have h2 : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
    dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
  have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
  have he_eq : e' = e := by
    rw [hh_eq] at hmem
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte] at hmem
      by_cases ha0 : a = 0
      · rw [ha0, epResPrefS0_zero] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact (epResS_inj hb' (by omega) ha' hl_pos h1).1
        · simp only [epResS_eq_add] at h2; omega
        · exact (epResS_inj hb' (by omega) ha' hl_pos h3).1
      · rw [epResPrefS0_ne_zero ha0] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact (epResS_inj hb' (by omega) ha' ha h1).1
        · simp only [epResS_eq_add] at h2; omega
        · exact (epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3).1
    · simp only [one_ne_zero, ↓reduceIte] at hmem
      by_cases ha0 : a = 0
      · rw [ha0, epResPrefS1_zero] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact (epResS_inj hb' (by omega) ha' (by omega) h1).1
        · simp only [epResS_eq_add] at h2; omega
        · exact (epResS_inj hb' (by omega) ha' (by omega) h3).1
      · rw [epResPrefS1_ne_zero ha0] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact (epResS_inj hb' (by omega) ha' ha h1).1
        · simp only [epResS_eq_add] at h2; omega
        · exact (epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3).1
  subst he_eq
  have hh_fin : h = ⟨epHospT n l e' b' a', epResS_lt he' hb' ha'⟩ := Fin.ext hh_eq
  rw [hh_fin] at hMr hir
  exact ⟨b', hb', a', ha', hMr, hir.1⟩

/-- **Lemma 6 (`lem:perfect`, `main.tex:209-214`)**: For any edge gadget `g_e = (S^e, T^e)`:
1. The only perfect matchings between `S^e` and `T^e` are `M^e_0` and `M^e_1`.
2. Under `M^e_0`, `(s^e_{1,1}, t^e_{0,2})` is the unique envy-pair in `S^e × T^e`.
3. Under `M^e_1`, `(s^e_{0,1}, t^e_{0,1})` is the unique envy-pair in `S^e × T^e`. -/
theorem lemma_perfect {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {M : ManyToOneMatching (n + 2 * edges.length * epGadgetLen n)
      (n + 2 * edges.length * epGadgetLen n)}
    (e : ℕ) (he : e < edges.length)
    (hperf : IsGadgetPerfect hedges hK M e he) :
    let I := epInstance hedges hK
    let l := epGadgetLen n
    ((∀ b (hb : b < 2) a (ha : a < l),
        M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩ =
          some ⟨epGadgetM0 n l e b a, by
            exact epGadgetM0_lt he ha⟩) ∧
      ∀ b (hb : b < 2) a (ha : a < l) b' (hb' : b' < 2) a' (ha' : a' < l),
        I.IsEnvyPair M ⟨epResS n l e b a, epResS_lt he hb ha⟩
          ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ ↔
        b = 1 ∧ a = 0 ∧ b' = 0 ∧ a' = 1) ∨
    ((∀ b (hb : b < 2) a (ha : a < l),
        M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩ =
          some ⟨epGadgetM1 n l e b a, by
            exact epGadgetM1_lt he ha (by
              have h2 := two_le_of_validUndirectedEdges_pos hedges (by omega)
              dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith)⟩) ∧
      ∀ b (hb : b < 2) a (ha : a < l) b' (hb' : b' < 2) a' (ha' : a' < l),
        I.IsEnvyPair M ⟨epResS n l e b a, epResS_lt he hb ha⟩
          ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ ↔
        b = 0 ∧ a = 0 ∧ b' = 0 ∧ a' = 0) := by
  let I := epInstance hedges hK
  let l := epGadgetLen n
  let N := n + 2 * edges.length * l
  have hl_pos : 0 < l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; omega
  have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
  have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
  have hv := epRawInstance_isValid hedges hK
  -- Helper: matching value of `epResS n l e b a` as `(b', a')`.
  have hS_match : ∀ b (hb : b < 2) a (ha : a < l),
      ∃ (b' : ℕ) (hb' : b' < 2) (a' : ℕ) (ha' : a' < l),
        M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩ =
          some ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ ∧
        epHospT n l e b' a' ∈ (if b = 0 then epResPrefS0 n l e (edges[e]'he).1 a
          else epResPrefS1 n l e (edges[e]'he).2 a) := by
    intro b hb a ha
    obtain ⟨b', hb', a', ha', hMr, hacc⟩ := hperf.1 b hb a ha
    have hmem : epHospT n l e b' a' ∈ (epRawInstance n edges K).resPrefs[epResS n l e b a]'
        (hv.len_resPrefs ▸ epResS_lt he hb ha) := by
      rw [← (epRawInstance n edges K).map_val_resPref hv ⟨epResS n l e b a, epResS_lt he hb ha⟩]
      exact List.mem_map_of_mem hacc
    simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb ha] at hmem
    exact ⟨b', hb', a', ha', hMr, hmem⟩
  -- Helper: distinct residents in `S^e` cannot share a hospital in `T^e`.
  have hinj_T : ∀ {b₁ a₁ b₂ a₂ b' a'}
      (hb₁ : b₁ < 2) (ha₁ : a₁ < l) (hb₂ : b₂ < 2) (ha₂ : a₂ < l) (hb' : b' < 2) (ha' : a' < l),
      M.hospital ⟨epResS n l e b₁ a₁, epResS_lt he hb₁ ha₁⟩ =
        some ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ →
      M.hospital ⟨epResS n l e b₂ a₂, epResS_lt he hb₂ ha₂⟩ =
        some ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩ →
      b₁ = b₂ ∧ a₁ = a₂ := by
    intro b₁ a₁ b₂ a₂ b' a' hb₁ ha₁ hb₂ ha₂ hb' ha' h1 h2
    let r₁ : Fin N := ⟨epResS n l e b₁ a₁, epResS_lt he hb₁ ha₁⟩
    let r₂ : Fin N := ⟨epResS n l e b₂ a₂, epResS_lt he hb₂ ha₂⟩
    let ht : Fin N := ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      have hsub : ({r₁, r₂} : Finset (Fin N)) ⊆ M.residents ht := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ManyToOneMatching.mem_residents.2 ‹_›
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hperf.2 b' hb' a' ha'] at this
      omega
    have hval := congrArg Fin.val hr_eq
    have := epResS_inj hb₁ hb₂ ha₁ ha₂ hval
    exact ⟨this.2.1, this.2.2⟩
  -- Helper: forced choice on the two neighbors of `S(b, a)` in `T^e`.
  have hS0_choices : ∀ a (ha : a < l),
      if a = 0 then
        M.hospital ⟨epResS n l e 0 0, epResS_lt he (by omega) hl_pos⟩ =
          some ⟨epHospT n l e 0 0, epResS_lt he (by omega) hl_pos⟩ ∨
        M.hospital ⟨epResS n l e 0 0, epResS_lt he (by omega) hl_pos⟩ =
          some ⟨epHospT n l e 1 0, epResS_lt he (by omega) hl_pos⟩
      else
        M.hospital ⟨epResS n l e 0 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 0 a, epResS_lt he (by omega) ha⟩ ∨
        M.hospital ⟨epResS n l e 0 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 0 ((a + 1) % l), epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)⟩ := by
    intro a ha
    obtain ⟨b', hb', a', ha', hMr, hmem⟩ := hS_match 0 (by omega) a ha
    have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
    simp only [↓reduceIte] at hmem
    split_ifs with ha0
    · subst ha0
      rw [epResPrefS0_zero] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' hl_pos h1
        exact Or.inl hMr
      · simp only [epHospT_eq_add] at h2; omega
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' hl_pos h3
        exact Or.inr hMr
    · rw [epResPrefS0_ne_zero ha0] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' ha h1
        exact Or.inl hMr
      · simp only [epHospT_eq_add] at h2; omega
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3
        exact Or.inr hMr
  have hS1_choices : ∀ a (ha : a < l),
      if a = 0 then
        M.hospital ⟨epResS n l e 1 0, epResS_lt he (by omega) hl_pos⟩ =
          some ⟨epHospT n l e 0 1, epResS_lt he (by omega) (by omega)⟩ ∨
        M.hospital ⟨epResS n l e 1 0, epResS_lt he (by omega) hl_pos⟩ =
          some ⟨epHospT n l e 1 1, epResS_lt he (by omega) (by omega)⟩
      else
        M.hospital ⟨epResS n l e 1 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 1 a, epResS_lt he (by omega) ha⟩ ∨
        M.hospital ⟨epResS n l e 1 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 1 ((a + 1) % l), epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)⟩ := by
    intro a ha
    obtain ⟨b', hb', a', ha', hMr, hmem⟩ := hS_match 1 (by omega) a ha
    have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
    simp only [one_ne_zero, ↓reduceIte] at hmem
    split_ifs with ha0
    · subst ha0
      rw [epResPrefS1_zero] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (by omega) h1
        exact Or.inl hMr
      · simp only [epHospT_eq_add] at h2; omega
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (by omega) h3
        exact Or.inr hMr
    · rw [epResPrefS1_ne_zero ha0] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' ha h1
        exact Or.inl hMr
      · simp only [epHospT_eq_add] at h2; omega
      · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3
        exact Or.inr hMr
  -- Now branch on the two choices for `s^e_{0, 1}` (`a = 0`).
  have hstart := hS0_choices 0 hl_pos
  simp only [↓reduceIte] at hstart
  rcases hstart with hM0_start | hM1_start
  · -- Case 1: `M(s_{0,0}) = t_{0,0}`, forcing `M = M_0`.
    have h0_all : ∀ a (ha : a < l),
        M.hospital ⟨epResS n l e 0 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 0 a, epResS_lt he (by omega) ha⟩ := by
      -- Prove downward from `l - 1` down to `1`! Wait: `t_{0,0}` is already taken by `s_{0,0}`,
      -- so `s_{0, l-1}` cannot take `t_{0,0}` and must take `t_{0, l-1}`, and so on downward!
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; exact hM0_start
      · -- Downward induction on `d = l - 1 - a`:
        suffices hdown : ∀ d (hd : d < l - 1),
            M.hospital ⟨epResS n l e 0 (l - 1 - d), epResS_lt he (by omega) (by omega)⟩ =
              some ⟨epHospT n l e 0 (l - 1 - d), epResS_lt he (by omega) (by omega)⟩ by
          have := hdown (l - 1 - a) (by omega)
          have hidx : l - 1 - (l - 1 - a) = a := by omega
          simpa [hidx] using this
        intro d
        induction d with
        | zero =>
          intro _
          have hch := hS0_choices (l - 1) (by omega)
          simp only [show l - 1 ≠ 0 by omega, ↓reduceIte,
            show (l - 1 + 1) % l = 0 by rw [show l - 1 + 1 = l by omega, Nat.mod_self]] at hch
          rcases hch with h1 | h2
          · simpa using h1
          · exfalso
            have := (hinj_T (by omega) (by omega)
              (by omega) hl_pos (by omega) hl_pos h2 hM0_start).2
            omega
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hch := hS0_choices (l - 1 - (d + 1)) (by omega)
          have hne0 : l - 1 - (d + 1) ≠ 0 := by omega
          have hmod : (l - 1 - (d + 1) + 1) % l = l - 1 - d := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hne0, ↓reduceIte, hmod] at hch
          rcases hch with h1 | h2
          · exact h1
          · exfalso
            have := (hinj_T (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) h2 hprev).2
            omega
    have h1_all : ∀ a (ha : a < l),
        M.hospital ⟨epResS n l e 1 a, epResS_lt he (by omega) ha⟩ =
          some ⟨epHospT n l e 1 ((a + 1) % l), epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)⟩ := by
      -- Upward induction on `a`: `s_{1,0}` cannot take `t_{0,1}` (taken by `s_{0,1}`), so it takes
      -- `t_{1,1}`; then `s_{1,a}` cannot take `t_{1,a}` (taken by `s_{1,a-1}`), so it takes
      -- `t_{1,(a+1)%l}`!
      intro a
      induction a with
      | zero =>
        intro _
        have hch := hS1_choices 0 hl_pos
        simp only [↓reduceIte] at hch
        rcases hch with h1 | h2
        · exfalso
          have h01 := h0_all 1 (by omega)
          have := (hinj_T (by omega) hl_pos (by omega) (by omega) (by omega) (by omega) h1 h01).1
          omega
        · simpa [Nat.mod_eq_of_lt (show 1 < l by omega)] using h2
      | succ a ih =>
        intro ha
        have hprev := ih (by omega)
        have hprev' : M.hospital ⟨epResS n l e 1 a, epResS_lt he (by omega) (by omega)⟩ =
            some ⟨epHospT n l e 1 (a + 1), epResS_lt he (by omega) ha⟩ := by
          simpa [Nat.mod_eq_of_lt ha] using hprev
        have hch := hS1_choices (a + 1) ha
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hch
        rcases hch with h1 | h2
        · exfalso
          have := (hinj_T (by omega) ha (by omega) (by omega) (by omega) ha h1 hprev').2
          omega
        · exact h2
    -- Now verify the unique envy-pair in `S^e × T^e` under `M_0`: `(s_{1,0}, t_{0,1})`.
    refine Or.inl ⟨?_, ?_⟩
    · intro b hb a ha
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simpa [epGadgetM0_zero] using h0_all a ha
      · simpa [epGadgetM0_one] using h1_all a ha
    · intro b hb a ha b' hb' a' ha'
      let r : Fin N := ⟨epResS n l e b a, epResS_lt he hb ha⟩
      let ht : Fin N := ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      constructor
      · intro henv
        have hacc := henv.acceptable
        -- Under `M_0`, every `s_{0, a}` gets its 1st choice (rank 0), so cannot envy!
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · exfalso
          have hMr := h0_all a ha
          have hrk : I.resRank r (M.hospital r) = 0 := by
            dsimp only [I]
            rw [hMr, epInstance_resRank_some hedges hK]
            change ((epRawInstance n edges K).resPrefs[epResS n l e 0 a]'_).idxOf
                (epHospT n l e 0 a) = 0
            simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (by omega) ha]
            simp only [↓reduceIte]
            by_cases ha0 : a = 0
            · subst ha0; rw [epResPrefS0_zero]; exact idxOf_three_0
            · rw [epResPrefS0_ne_zero ha0]; exact idxOf_three_0
          have := henv.1
          rw [hrk] at this
          omega
        · -- `b = 1`: `s_{1, a}` gets its 3rd choice `t_{1, (a+1)%l}`, so the only hospital in `T^e`
          -- it strictly prefers is its 1st choice (`t_{0, 1}` if `a = 0`, `t_{1, a}` if `a ≥ 1`).
          have hMr := h1_all a ha
          have hmem_h : ht.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'
              (hv.len_resPrefs ▸ r.2) := by
            rw [← (epRawInstance n edges K).map_val_resPref hv r]
            exact List.mem_map_of_mem hacc
          have hr_eq : r.1 = epResS n l e 1 a := rfl
          simp_rw [hr_eq] at hmem_h
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (by omega) ha] at hmem_h
          simp only [one_ne_zero, ↓reduceIte] at hmem_h
          by_cases ha0 : a = 0
          · subst ha0
            rw [epResPrefS1_zero] at hmem_h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_h
            rcases hmem_h with h1 | h2 | h3
            · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (by omega) h1
              exact ⟨rfl, rfl, rfl, rfl⟩
            · have : n ≤ ht.1 := by dsimp only [ht]; simp only [epHospT_eq_add]; omega
              omega
            · exfalso
              obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (by omega) h3
              have hMr0 : M.hospital r = some ht := by
                simpa [r, ht, Nat.mod_eq_of_lt (show 1 < l by omega)] using hMr
              exact I.not_isEnvyPair_of_hospital_eq hMr0 henv
          · exfalso
            rw [epResPrefS1_ne_zero ha0] at hmem_h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_h
            rcases hmem_h with h1 | h2 | h3
            · obtain ⟨_, hbb', haa'⟩ := epResS_inj hb' (by omega) ha' ha h1
              subst b' a'
              -- `ht = t_{1, a}` is matched to `s_{1, a - 1}` in `M_0`, and `t_{1, a}` prefers
              -- `s_{1, a-1}` over `s_{1, a}`!
              have hpartner : M.hospital ⟨epResS n l e 1 (a -
                1), epResS_lt he (by omega) (by omega)⟩ =
                  some ht := by
                have := h1_all (a - 1) (by omega)
                have hmod : (a - 1 + 1) % l = a := by
                  rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]
                simpa [ht, hmod] using this
              rcases henv.2 with ⟨r', hr', hlt_rk⟩
              have hr'_eq : r' = ⟨epResS n l e 1 (a - 1), epResS_lt he (by omega) (by omega)⟩ := by
                by_contra hne
                have hsub : ({r', ⟨epResS n l e 1 (a - 1), epResS_lt he (by omega) (by omega)⟩} :
                    Finset (Fin N)) ⊆ M.residents ht := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hr'
                  · exact ManyToOneMatching.mem_residents.2 hpartner
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hne, hperf.2 1 (by omega) a ha] at this
                omega
              rw [hr'_eq] at hlt_rk
              rw [epInstance_hospRank hedges hK, epInstance_hospRank hedges hK] at hlt_rk
              change ((epRawInstance n edges K).hospPrefs[epHospT n l e 1 a]'_).idxOf
                  (epResS n l e 1 a) <
                ((epRawInstance n edges K).hospPrefs[epHospT n l e 1 a]'_).idxOf
                  (epResS n l e 1 (a - 1)) at hlt_rk
              simp only [epRawInstance_hospPrefs, l,
                getElem_epHospPrefs_T he (show 1 < 2 by omega) ha] at hlt_rk
              simp only [one_ne_zero, ↓reduceIte] at hlt_rk
              rw [epHospPrefT1_ne_zero ha0, idxOf_two_0] at hlt_rk
              omega
            · have : n ≤ ht.1 := by dsimp only [ht]; simp only [epHospT_eq_add]; omega
              omega
            · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3
              exact I.not_isEnvyPair_of_hospital_eq hMr henv
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        -- Verify `(s_{1,0}, t_{0,1})` IS an envy-pair under `M_0`:
        have hMr : M.hospital r = some ⟨epHospT n l e 1 1, epResS_lt he (by omega) (by omega)⟩ := by
          simpa [r, Nat.mod_eq_of_lt (show 1 < l by omega)] using h1_all 0 hl_pos
        have hpartner : M.hospital ⟨epResS n l e 0 1, epResS_lt he (by omega) (by omega)⟩ =
            some ht := h0_all 1 (by omega)
        refine ⟨?_, ⟨epResS n l e 0 1, epResS_lt he (by omega) (by omega)⟩,
          ManyToOneMatching.mem_residents.2 hpartner, ?_⟩
        · rw [hMr, epInstance_resRank_some hedges hK, epInstance_resRank_some hedges hK]
          change ((epRawInstance n edges K).resPrefs[epResS n l e 1 0]'_).idxOf
              (epHospT n l e 0 1) <
            ((epRawInstance n edges K).resPrefs[epResS n l e 1 0]'_).idxOf (epHospT n l e 1 1)
          simp only [epRawInstance_resPrefs, l,
            getElem_epResPrefs_S he (show 1 < 2 by omega) hl_pos]
          simp only [one_ne_zero, ↓reduceIte]
          rw [epResPrefS1_zero, idxOf_three_0]
          rw [idxOf_three_2 (by simp only [epHospT_eq_add]; nlinarith)
            (by simp only [epHospT_eq_add]; omega)]
          omega
        · rw [epInstance_hospRank hedges hK, epInstance_hospRank hedges hK]
          change ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 1]'_).idxOf
              (epResS n l e 1 0) <
            ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 1]'_).idxOf (epResS n l e 0 1)
          simp only [epRawInstance_hospPrefs, l,
            getElem_epHospPrefs_T he (show 0 < 2 by omega) (show 1 < epGadgetLen n by omega)]
          simp only [↓reduceIte]
          rw [epHospPrefT0_one, idxOf_two_0]
          rw [idxOf_two_1 (by simp only [epResS_eq_add]; nlinarith)]
          omega
  · -- Case 2: `M(s_{0,0}) = t_{1,0}`, forcing `M = M_1`.
    have h1_all : ∀ a (ha : a < l),
        M.hospital ⟨epResS n l e 1 a, epResS_lt he (by omega) ha⟩ =
          some ⟨if a = 0 then epHospT n l e 0 1 else epHospT n l e 1 a, by
            split_ifs
            · exact epResS_lt he (by omega) (by omega)
            · exact epResS_lt he (by omega) ha⟩ := by
      -- Downward induction on `d = l - 1 - a`: `t_{1,0}` is taken by `s_{0,0}`, so `s_{1, l-1}`
      -- must take `t_{1, l-1}`, ..., `s_{1, 1}` takes `t_{1, 1}`, so `s_{1, 0}` takes `t_{0, 1}`!
      suffices hdown : ∀ d (hd : d < l),
          M.hospital ⟨epResS n l e 1 (l - 1 - d), epResS_lt he (by omega) (by omega)⟩ =
            some ⟨if l - 1 - d = 0 then epHospT n l e 0 1 else epHospT n l e 1 (l - 1 - d), by
              split_ifs
              · exact epResS_lt he (by omega) (by omega)
              · exact epResS_lt he (by omega) (by omega)⟩ by
        intro a ha
        have := hdown (l - 1 - a) (by omega)
        have hidx : l - 1 - (l - 1 - a) = a := by omega
        simpa [hidx] using this
      intro d
      induction d with
      | zero =>
        intro _
        have hch := hS1_choices (l - 1) (by omega)
        simp only [show l - 1 ≠ 0 by omega, ↓reduceIte,
          show (l - 1 + 1) % l = 0 by rw [show l - 1 + 1 = l by omega, Nat.mod_self]] at hch
        rcases hch with h1 | h2
        · simpa [show l - 1 ≠ 0 by omega] using h1
        · exfalso
          have := (hinj_T (by omega) (by omega) (by omega) hl_pos (by omega) hl_pos h2 hM1_start).1
          omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hprev_ne : l - 1 - d ≠ 0 := by omega
        simp only [hprev_ne, ↓reduceIte] at hprev
        by_cases hlast : l - 1 - (d + 1) = 0
        · have hprev1 : l - 1 - d = 1 := by omega
          have hch := hS1_choices 0 hl_pos
          simp only [↓reduceIte] at hch
          rcases hch with h1 | h2
          · simpa [hlast] using h1
          · exfalso
            have hprev' : M.hospital ⟨epResS n l e 1 1, epResS_lt he (by omega) (by omega)⟩ =
                some ⟨epHospT n l e 1 1, epResS_lt he (by omega) (by omega)⟩ := by
              simpa [hprev1] using hprev
            have := (hinj_T (by omega) hl_pos (by omega) (by omega) (by omega)
              (by omega) h2 hprev').2
            omega
        · have hch := hS1_choices (l - 1 - (d + 1)) (by omega)
          have hmod : (l - 1 - (d + 1) + 1) % l = l - 1 - d := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hlast, ↓reduceIte, hmod] at hch
          rcases hch with h1 | h2
          · simpa [hlast] using h1
          · exfalso
            have := (hinj_T (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) h2 hprev).2
            omega
    have h0_all : ∀ a (ha : a < l),
        M.hospital ⟨epResS n l e 0 a, epResS_lt he (by omega) ha⟩ =
          some ⟨if a = 0 then epHospT n l e 1 0 else epHospT n l e 0 ((a + 1) % l), by
            split_ifs
            · exact epResS_lt he (by omega) hl_pos
            · exact epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)⟩ := by
      -- Upward induction: `a = 0` is `hM1_start`; `a = 1` cannot take `t_{0,1}` (taken by
      -- `s_{1,0}`),
      -- so it takes `t_{0,2}`; inductively `s_{0,a}` cannot take `t_{0,a}` (taken by `s_{0,a-1}`).
      intro a
      induction a with
      | zero =>
        intro _
        simpa using hM1_start
      | succ a ih =>
        intro ha
        have hch := hS0_choices (a + 1) ha
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hch
        rcases hch with h1 | h2
        · exfalso
          cases a with
          | zero =>
            have h10 := h1_all 0 hl_pos
            simp only [↓reduceIte] at h10
            have := (hinj_T (by omega) ha (by omega) hl_pos (by omega) (by omega) h1 h10).1
            omega
          | succ a' =>
            have hprev := ih (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.mod_eq_of_lt ha] at hprev
            have := (hinj_T (by omega) ha (by omega) (by omega) (by omega) ha h1 hprev).2
            omega
        · simpa [Nat.succ_ne_zero] using h2
    -- Verify the unique envy-pair in `S^e × T^e` under `M_1`: `(s_{0,0}, t_{0,0})`.
    refine Or.inr ⟨?_, ?_⟩
    · intro b hb a ha
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · by_cases ha0 : a = 0
        · subst ha0; simpa [epGadgetM1_zero_zero] using h0_all 0 ha
        · simpa [epGadgetM1_zero_ne_zero ha0, ha0] using h0_all a ha
      · by_cases ha0 : a = 0
        · subst ha0; simpa [epGadgetM1_one_zero] using h1_all 0 ha
        · simpa [epGadgetM1_one_ne_zero ha0, ha0] using h1_all a ha
    · intro b hb a ha b' hb' a' ha'
      let r : Fin N := ⟨epResS n l e b a, epResS_lt he hb ha⟩
      let ht : Fin N := ⟨epHospT n l e b' a', epResS_lt he hb' ha'⟩
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      constructor
      · intro henv
        have hacc := henv.acceptable
        -- Under `M_1`, every `s_{1, a}` gets its 1st choice (rank 0), so cannot envy!
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · have hMr := h0_all a ha
          have hmem_h : ht.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'
              (hv.len_resPrefs ▸ r.2) := by
            rw [← (epRawInstance n edges K).map_val_resPref hv r]
            exact List.mem_map_of_mem hacc
          have hr_eq : r.1 = epResS n l e 0 a := rfl
          simp_rw [hr_eq] at hmem_h
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (by omega) ha] at hmem_h
          simp only [↓reduceIte] at hmem_h
          by_cases ha0 : a = 0
          · subst ha0
            rw [epResPrefS0_zero] at hmem_h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_h
            rcases hmem_h with h1 | h2 | h3
            · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' hl_pos h1
              exact ⟨rfl, rfl, rfl, rfl⟩
            · have : n ≤ ht.1 := by dsimp only [ht]; simp only [epHospT_eq_add]; omega
              omega
            · exfalso
              obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' hl_pos h3
              have hMr0 : M.hospital r = some ht := by simpa [r, ht] using hMr
              exact I.not_isEnvyPair_of_hospital_eq hMr0 henv
          · exfalso
            rw [epResPrefS0_ne_zero ha0] at hmem_h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_h
            rcases hmem_h with h1 | h2 | h3
            · obtain ⟨_, hbb', haa'⟩ := epResS_inj hb' (by omega) ha' ha h1
              subst b' a'
              -- `ht = t_{0, a}` (`a ≥ 1`): matched to `s_{1,0}` if `a = 1`, else `s_{0, a-1}`,
              -- which is `t_{0, a}`'s 1st choice!
              by_cases ha1 : a = 1
              · subst ha1
                have hpartner : M.hospital ⟨epResS n l e 1 0, epResS_lt he (by omega) hl_pos⟩ =
                    some ht := by simpa [ht] using h1_all 0 hl_pos
                rcases henv.2 with ⟨r', hr', hlt_rk⟩
                have hr'_eq : r' = ⟨epResS n l e 1 0, epResS_lt he (by omega) hl_pos⟩ := by
                  by_contra hne
                  have hsub : ({r', ⟨epResS n l e 1 0, epResS_lt he (by omega) hl_pos⟩} :
                      Finset (Fin N)) ⊆ M.residents ht := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact hr'
                    · exact ManyToOneMatching.mem_residents.2 hpartner
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hne, hperf.2 0 (by omega) 1 ha] at this
                  omega
                rw [hr'_eq] at hlt_rk
                rw [epInstance_hospRank hedges hK, epInstance_hospRank hedges hK] at hlt_rk
                change ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 1]'_).idxOf
                    (epResS n l e 0 1) <
                  ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 1]'_).idxOf
                    (epResS n l e 1 0) at hlt_rk
                simp only [epRawInstance_hospPrefs, l,
                  getElem_epHospPrefs_T he (show 0 < 2 by omega) ha] at hlt_rk
                simp only [↓reduceIte] at hlt_rk
                rw [epHospPrefT0_one, idxOf_two_0] at hlt_rk
                omega
              · have hpartner : M.hospital ⟨epResS n l e 0 (a -
                1), epResS_lt he (by omega) (by omega)⟩ =
                    some ht := by
                  have := h0_all (a - 1) (by omega)
                  have hne0 : a - 1 ≠ 0 := by omega
                  have hmod : (a - 1 + 1) % l = a := by
                    rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]
                  simpa [ht, hne0, hmod] using this
                rcases henv.2 with ⟨r', hr', hlt_rk⟩
                have hr'_eq : r' =
                  ⟨epResS n l e 0 (a - 1), epResS_lt he (by omega) (by omega)⟩ := by
                  by_contra hne
                  have hsub : ({r', ⟨epResS n l e 0 (a - 1), epResS_lt he (by omega) (by omega)⟩} :
                      Finset (Fin N)) ⊆ M.residents ht := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact hr'
                    · exact ManyToOneMatching.mem_residents.2 hpartner
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hne, hperf.2 0 (by omega) a ha] at this
                  omega
                rw [hr'_eq] at hlt_rk
                rw [epInstance_hospRank hedges hK, epInstance_hospRank hedges hK] at hlt_rk
                change ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 a]'_).idxOf
                    (epResS n l e 0 a) <
                  ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 a]'_).idxOf
                    (epResS n l e 0 (a - 1)) at hlt_rk
                simp only [epRawInstance_hospPrefs, l,
                  getElem_epHospPrefs_T he (show 0 < 2 by omega) ha] at hlt_rk
                simp only [↓reduceIte] at hlt_rk
                rw [epHospPrefT0_ge_two ha0 ha1, idxOf_two_0] at hlt_rk
                omega
            · have : n ≤ ht.1 := by dsimp only [ht]; simp only [epHospT_eq_add]; omega
              omega
            · obtain ⟨_, rfl, rfl⟩ := epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3
              have hMr' : M.hospital r = some ht := by simpa [r, ht, ha0] using hMr
              exact I.not_isEnvyPair_of_hospital_eq hMr' henv
        · exfalso
          have hMr := h1_all a ha
          have hrk : I.resRank r (M.hospital r) = 0 := by
            dsimp only [I]
            rw [hMr, epInstance_resRank_some hedges hK]
            change ((epRawInstance n edges K).resPrefs[epResS n l e 1 a]'_).idxOf
              (if a = 0 then epHospT n l e 0 1 else epHospT n l e 1 a) = 0
            simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (by omega) ha]
            simp only [one_ne_zero, ↓reduceIte]
            by_cases ha0 : a = 0
            · subst ha0; simp only [↓reduceIte]; rw [epResPrefS1_zero]; exact idxOf_three_0
            · simp only [ha0, ↓reduceIte]; rw [epResPrefS1_ne_zero ha0]; exact idxOf_three_0
          have := henv.1
          rw [hrk] at this
          omega
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        -- Verify `(s_{0,0}, t_{0,0})` IS an envy-pair under `M_1`:
        have hMr : M.hospital r = some ⟨epHospT n l e 1 0, epResS_lt he (by omega) hl_pos⟩ := by
          simpa [r] using h0_all 0 hl_pos
        have hpartner : M.hospital ⟨epResS n l e 0 (l - 1), epResS_lt he (by omega) (by omega)⟩ =
            some ht := by
          have := h0_all (l - 1) (by omega)
          have hne0 : l - 1 ≠ 0 := by omega
          have hmod : (l - 1 + 1) % l = 0 := by
            rw [show l - 1 + 1 = l by omega, Nat.mod_self]
          simpa [ht, hne0, hmod] using this
        refine ⟨?_, ⟨epResS n l e 0 (l - 1), epResS_lt he (by omega) (by omega)⟩,
          ManyToOneMatching.mem_residents.2 hpartner, ?_⟩
        · rw [hMr, epInstance_resRank_some hedges hK, epInstance_resRank_some hedges hK]
          change ((epRawInstance n edges K).resPrefs[epResS n l e 0 0]'_).idxOf
              (epHospT n l e 0 0) <
            ((epRawInstance n edges K).resPrefs[epResS n l e 0 0]'_).idxOf (epHospT n l e 1 0)
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (by omega) hl_pos]
          simp only [↓reduceIte]
          rw [epResPrefS0_zero, idxOf_three_0]
          rw [idxOf_three_2 (by simp only [epHospT_eq_add]; nlinarith)
            (by simp only [epHospT_eq_add]; omega)]
          omega
        · rw [epInstance_hospRank hedges hK, epInstance_hospRank hedges hK]
          change ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 0]'_).idxOf
              (epResS n l e 0 0) <
            ((epRawInstance n edges K).hospPrefs[epHospT n l e 0 0]'_).idxOf
              (epResS n l e 0 (l - 1))
          simp only [epRawInstance_hospPrefs, l, getElem_epHospPrefs_T he (by omega) hl_pos]
          simp only [↓reduceIte]
          rw [epHospPrefT0_zero, idxOf_two_0]
          rw [idxOf_two_1 (by simp only [epResS_eq_add]; omega)]
          omega


end Papers.arxiv_2110_15559
