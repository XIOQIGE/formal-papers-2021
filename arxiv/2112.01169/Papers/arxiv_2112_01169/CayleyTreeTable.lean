module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.CayleyTree

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Generation Enumerations, Asymptotics, and Table 2 Repairs for Cayley Trees

This module completes the formalization of Section 4.3 of Li Dai's *Minimum leader selection for
Structural Controllability of Undirected Graphs with Leader-follower Framework*
(`arXiv:2112.01169`), building on `Papers.arxiv_2112_01169.CayleyTree`. We establish exact
minimum-leader characterizations and counts for `g = 2, 3, 4`, exact `N₁` and `N₂` entries of
Table 2 for `g = 2, 3, 4`, the true `N₁ → 4 / 15` asymptotic limit and `g = 5` values, and formal
disproofs of the erroneous Table 2 `g = 5` and asymptotic `n_l`, `N₁`, and `N₂` entries. All
results use only standard Lean axioms.

## Main declarations

- `isMinimumLeaderSet_cayley2_3_4_iff`, `card_minimumLeaderSets_cayley2_3_4`: exact `g = 2, 3, 4`
  minimum leader set characterization and count `2 ^ (3 * 2 ^ g')`.
- `cayley_g2_3_4_N1`, `cayley_g2_N2`, `cayley_g3_N2_bounds`, `cayley_g4_N2_bounds`: verified
  Table 2 values for `g = 2, 3, 4`.
- `cayley_g5_N1_eq`, `not_cayley_g5_N1_eq_23_47`, `not_cayley_nl_eq_51_div_64`,
  `not_cayley_nl_eq_27_div_32`, `cayley_indexN1_tendsto`, `not_cayley_indexN1_tendsto_17_64`,
  `not_cayley_indexN1_tendsto_9_32`, `cayley_g5_minLeaderSets_card_ge`,
  `not_cayley_g5_N2_eq`: Table 2 disproofs and sharp repairs.

## Source correspondence

- `main.tex` §4.3 (L1399–1443, Table 2).

## Formalization notes

- In Table 2 (L1428), `N₁(C(5))` is reported as `23 / 47` (`23 / 47 ≠ 26 / 94 = 13 / 47`),
  formally disproved by `not_cayley_g5_N1_eq_23_47` and repaired by `cayley_g5_N1_eq`.
- In Table 2 (L1432–1440), the claimed `g ≥ 6` formulas `n_l(g) = (51/64)·2^g` (`g ≢ 5 mod 4`)
  and `(27/32)·2^g` (`g ≡ 5 mod 4`) and asymptotic limits `17/64`, `9/32` are formally disproved
  (`not_cayley_nl_eq_51_div_64`, `not_cayley_nl_eq_27_div_32`, `not_cayley_indexN1_tendsto_17_64`,
  `not_cayley_indexN1_tendsto_9_32`) and replaced by the true limit `4 / 15`
  (`cayley_indexN1_tendsto`).
- In Table 2 (L1428), `N₂(C(5))` is reported as `2.2685 × 10⁻¹⁴`, whereas
  `n_s(5) ≥ 3 · 121 · 2²⁴` (`cayley_g5_minLeaderSets_card_ge`) gives `N₂(C(5)) > 5 × 10⁻¹⁴`
  (`not_cayley_g5_N2_eq`).
-/

public section

namespace Papers.arxiv_2112_01169

section SmallGenAndErrata

private lemma ctEq {g : ℕ} {b₁ b₂ : Fin 3} {u v : BinTreeVert g} :
    CayleyVert.arm b₁ u = CayleyVert.arm b₂ v ↔ b₁ = b₂ ∧ u = v :=
  ⟨fun e ↦ by simpa using congrArg (cayleyVertSuccEquiv g) e, by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma armInj {g : ℕ} (b : Fin 3) : Function.Injective (CayleyVert.arm (g := g) b) :=
  fun _ _ e ↦ (ctEq.mp e).2
private lemma sBT0 {M : Type*} [AddCommMonoid M] (f : BinTreeVert 0 → M) :
    ∑ v : BinTreeVert 0, f v = f .root := by
  rw [Fintype.sum_equiv binTreeVertZeroEquiv f (fun _ ↦ f .root) fun v ↦ by cases v; rfl]; simp
private lemma sBTs {M : Type*} [AddCommMonoid M] {h : ℕ} (f : BinTreeVert (h + 1) → M) :
    ∑ v : BinTreeVert (h + 1), f v =
      f .root + ∑ w : BinTreeVert h, f (.child 0 w) + ∑ w : BinTreeVert h, f (.child 1 w) := by
  rw [Fintype.sum_equiv (binTreeVertSuccEquiv h) f (Sum.elim (fun _ ↦ f .root) fun x ↦
    f (.child x.1 x.2)) fun v ↦ by cases v <;> simp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

private def tPt {h : ℕ} (v : BinTreeVert (h + 1)) (t : Bool) : BinTreeVert (h + 1) :=
  if t then v.sibling else v
private lemma tPtEq {h : ℕ} {v₁ v₂ : BinTreeVert (h + 1)} (hv₁ : v₁ ∈ binTreeTwinLefts h)
    (hv₂ : v₂ ∈ binTreeTwinLefts h) {t₁ t₂ : Bool} :
    tPt v₁ t₁ = tPt v₂ t₂ ↔ v₁ = v₂ ∧ t₁ = t₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hvv : v₁ = v₂ := Classical.byContradiction fun hne ↦ by
    have hd := binTreeTwinLefts_disjoint_siblings hv₁ hv₂ hne
    cases t₁ <;> cases t₂ <;> simp_all [tPt, hd.1, hd.2.1, hd.2.2]
  subst hvv; have hne := BinTreeVert.sibling_ne (isLeaf_of_mem_binTreeTwinLefts hv₁)
  cases t₁ <;> cases t₂ <;> simp only [tPt, ↓reduceIte, Bool.false_eq_true] at heq <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd heq.symm hne | exact absurd heq hne

/-- For `g ∈ {2, 3, 4}` (`g' ≤ 2`), a vertex subset `L` is a minimum leader set of
`cayleyTree (g' + 2)` if and only if `L` has cardinality `3 * 2 ^ g'` and hits every
twin-pendant pair. -/
theorem isMinimumLeaderSet_cayley2_3_4_iff (g' : ℕ) (hg' : g' ≤ 2)
    (L : Finset (CayleyVert (g' + 2))) : IsMinimumLeaderSet (cayleyTree (g' + 2)) L ↔
      L.card = 3 * 2 ^ g' ∧ ∀ b : Fin 3, ∀ {v : BinTreeVert (g' + 1)},
        v ∈ binTreeTwinLefts g' → .arm b v ∈ L ∨ .arm b v.sibling ∈ L := by
  rw [isMinimumLeaderSet_iff]; constructor
  · rintro ⟨hL, hmin⟩
    have hL₀ : (cayleyCanonicalLeaders (g' + 2)).card = 3 * 2 ^ g' := by
      rw [card_cayleyCanonicalLeaders]; rcases (by omega : g' = 0 ∨ g' = 1 ∨ g' = 2) with
        rfl | rfl | rfl <;> norm_num [cayleyMinLeaders_small_values]
    refine ⟨le_antisymm ((hmin _ (isLeaderControllable_cayleyCanonicalLeaders _
      (by omega))).trans_eq hL₀) (card_ge_twin_count_of_isLeaderControllable g' hL),
      fun b v hv ↦ ?_⟩
    obtain ⟨_, hu⟩ := (isLeaderControllable_iff_forall_mpcs _ _).mp hL _
      (isMinimalPerfectCriticalSet_cayleyTwinPair g' b (isLeaf_of_mem_binTreeTwinLefts hv))
    rw [Finset.mem_inter, compl_compl, mem_cayleyTwinPair_iff] at hu
    rcases hu.1 with rfl | rfl <;> simp [hu.2]
  · rintro ⟨hc, hh⟩; exact ⟨isLeaderControllable_cayley2_3_4_of_twin_hits g' hg' hh,
      fun _ hL' ↦ hc ▸ card_ge_twin_count_of_isLeaderControllable g' hL'⟩

/-- For `g ∈ {2, 3, 4}` (`g' ≤ 2`), `cayleyTree (g' + 2)` has precisely `2 ^ (3 * 2 ^ g')`
minimum leader sets. -/
theorem card_minimumLeaderSets_cayley2_3_4 (g' : ℕ) (hg' : g' ≤ 2) :
    {L : Finset (CayleyVert (g' + 2)) | IsMinimumLeaderSet (cayleyTree (g' + 2)) L}.ncard =
      2 ^ (3 * 2 ^ g') := by
  classical
  rw [show {L : Finset (CayleyVert (g' + 2)) | IsMinimumLeaderSet (cayleyTree (g' + 2)) L} =
    ↑(Finset.univ.filter fun L : Finset (CayleyVert (g' + 2)) ↦
      IsMinimumLeaderSet (cayleyTree (g' + 2)) L) from by ext; simp, Set.ncard_coe_finset]
  let Idx := {x : Fin 3 × BinTreeVert (g' + 1) //
    x ∈ (Finset.univ : Finset (Fin 3)) ×ˢ binTreeTwinLefts g'}
  let pt (x : Idx) (t : Bool) : CayleyVert (g' + 2) := .arm x.1.1 (tPt x.1.2 t)
  have hpi {x y : Idx} {tx ty : Bool} (h : pt x tx = pt y ty) : x = y ∧ tx = ty :=
    let ⟨hb, hv⟩ := ctEq.mp h
    let ⟨hvv, htt⟩ := (tPtEq (Finset.mem_product.mp x.2).2 (Finset.mem_product.mp y.2).2).mp hv
    ⟨Subtype.ext (Prod.ext hb hvv), htt⟩
  have hIdx : Fintype.card Idx = 3 * 2 ^ g' := by
    rw [Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_binTreeTwinLefts]
  let pick (f : Idx → Bool) := Finset.univ.image fun x ↦ pt x (f x)
  have hpc (f : Idx → Bool) : (pick f).card = 3 * 2 ^ g' := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (hpi h).1, Finset.card_univ, hIdx]
  have hpj : Function.Injective pick := fun f₁ f₂ h ↦ funext fun x ↦ by
    have hx : pt x (f₁ x) ∈ pick f₂ := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨_, _, hy⟩ := Finset.mem_image.mp hx; obtain ⟨rfl, htf⟩ := hpi hy; exact htf.symm
  have himg : Finset.univ.filter (fun L : Finset (CayleyVert (g' + 2)) ↦
      IsMinimumLeaderSet (cayleyTree (g' + 2)) L) = Finset.univ.image pick := by
    ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isMinimumLeaderSet_cayley2_3_4_iff g' hg', Finset.mem_image]; constructor
    · rintro ⟨hc, hh⟩; let f : Idx → Bool := fun x ↦ decide (.arm x.1.1 x.1.2.sibling ∈ L)
      refine ⟨f, Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [hpc, hc])⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; by_cases hf : f x = true
      · simp only [pt, tPt, hf, ↓reduceIte]; simpa [f] using hf
      · simp only [pt, tPt, Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
        exact (hh x.1.1 (Finset.mem_product.mp x.2).2).resolve_right (by simpa [f] using hf)
    · rintro ⟨f, rfl⟩; refine ⟨hpc f, fun b v hv ↦ ?_⟩
      let x : Idx := ⟨(b, v), Finset.mem_product.mpr ⟨Finset.mem_univ b, hv⟩⟩
      have hm : pt x (f x) ∈ pick f := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      cases hf : f x <;> [left; right] <;> simpa [pt, tPt, hf, x] using hm
  rw [himg, Finset.card_image_of_injective _ hpj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, hIdx]

private lemma chV : Nat.choose 10 3 = 120 ∧ Nat.choose 22 6 = 74613 ∧
    Nat.choose 46 12 = 38910617655 ∧ Nat.choose 94 26 = 108717355564747756732017 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

/-- Table 2 (`g = 2, 3, 4`): `N₁(C(2)) = 3 / 10`, `N₁(C(3)) = 3 / 11`, and
`N₁(C(4)) = 6 / 23`. -/
theorem cayley_g2_3_4_N1 :
    ((cayleyMinLeaders 2 : ℕ) : ℝ) / (Fintype.card (CayleyVert 2) : ℝ) = 3 / 10 ∧
    ((cayleyMinLeaders 3 : ℕ) : ℝ) / (Fintype.card (CayleyVert 3) : ℝ) = 3 / 11 ∧
    ((cayleyMinLeaders 4 : ℕ) : ℝ) / (Fintype.card (CayleyVert 4) : ℝ) = 6 / 23 := by
  rw [cayleyTree_card_eq 2, cayleyTree_card_eq 3, cayleyTree_card_eq 4]
  norm_num [cayleyMinLeaders_small_values]

/-- Table 2 (`g = 2`): `N₂(C(2)) = 1 / 15`. -/
theorem cayley_g2_N2 :
    ({L : Finset (CayleyVert 2) | IsMinimumLeaderSet (cayleyTree 2) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert 2)) (cayleyMinLeaders 2) : ℕ) : ℝ) = 1 / 15 := by
  rw [card_minimumLeaderSets_cayley2_3_4 0 (by omega), cayleyTree_card_eq 2,
    show 3 * 2 ^ 2 - 2 = 10 by norm_num, cayleyMinLeaders_small_values.2.1, chV.1]; norm_num

/-- Table 2 (`g = 3`): `N₂(C(3)) = 64 / 74613 ∈ (8.5775e-4, 8.5777e-4)`. -/
theorem cayley_g3_N2_bounds :
    ({L : Finset (CayleyVert 3) | IsMinimumLeaderSet (cayleyTree 3) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert 3)) (cayleyMinLeaders 3) : ℕ) : ℝ) = 64 / 74613 ∧
    (8.5775e-4 : ℝ) < (64 / 74613 : ℝ) ∧ (64 / 74613 : ℝ) < 8.5777e-4 := by
  rw [card_minimumLeaderSets_cayley2_3_4 1 (by omega), cayleyTree_card_eq 3,
    show 3 * 2 ^ 3 - 2 = 22 by norm_num, cayleyMinLeaders_small_values.2.2.1, chV.2.1]; norm_num

/-- Table 2 (`g = 4`): `N₂(C(4)) = 4096 / 38910617655 ∈ (1.0526e-7, 1.0528e-7)`. -/
theorem cayley_g4_N2_bounds :
    ({L : Finset (CayleyVert 4) | IsMinimumLeaderSet (cayleyTree 4) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert 4)) (cayleyMinLeaders 4) : ℕ) : ℝ) =
        4096 / 38910617655 ∧
    (1.0526e-7 : ℝ) < (4096 / 38910617655 : ℝ) ∧ (4096 / 38910617655 : ℝ) < 1.0528e-7 := by
  rw [card_minimumLeaderSets_cayley2_3_4 2 (by omega), cayleyTree_card_eq 4, show 3 * 2 ^ 4 - 2 =
    46 by norm_num, cayleyMinLeaders_small_values.2.2.2.1, chV.2.2.1]; norm_num

/-- Table 2 repair (`g = 5`): every minimum leader set of `C(5)` has `N₁ = 26 / 94 = 13 / 47`. -/
theorem cayley_g5_N1_eq {L : Finset (CayleyVert 5)} (hL : IsMinimumLeaderSet (cayleyTree 5) L) :
    (L.card : ℝ) / (Fintype.card (CayleyVert 5) : ℝ) = 13 / 47 := by
  rw [(min_leader_count_cayleyTree 5 (by omega)).2 L hL, cayleyMinLeaders_small_values.2.2.2.2.1,
    cayleyTree_card_eq 5]; norm_num

/-- **Table 2 disproof (`g = 5` `N₁`)**: `main.tex` L1428 claims `N₁(C(5)) = 23 / 47`, whereas
the true value is `26 / 94 = 13 / 47`. -/
theorem not_cayley_g5_N1_eq_23_47 : ¬ ∃ L : Finset (CayleyVert 5),
    IsMinimumLeaderSet (cayleyTree 5) L ∧
      (L.card : ℝ) / (Fintype.card (CayleyVert 5) : ℝ) = 23 / 47 := by
  rintro ⟨L, hL, heq⟩; rw [cayley_g5_N1_eq hL] at heq; norm_num at heq

/-- **Table 2 disproof (`g ≥ 6, g ≢ 5 mod 4`)**: `main.tex` L1432–1434 claims
`n_l(g) = (51 / 64) * 2 ^ g`, refuted at `g = 10` (`819 ≠ 816`). -/
theorem not_cayley_nl_eq_51_div_64 : ¬ (∀ g : ℕ, 6 ≤ g → g % 4 ≠ 1 →
    ∃ L : Finset (CayleyVert g), IsMinimumLeaderSet (cayleyTree g) L ∧
      (L.card : ℚ) = (51 / 64 : ℚ) * (2 ^ g : ℚ)) := fun h ↦ by
  obtain ⟨L, hL, heq⟩ := h 10 (by omega) (by decide)
  rw [(min_leader_count_cayleyTree 10 (by omega)).2 L hL,
    cayleyMinLeaders_small_values.2.2.2.2.2.2.2.2.2] at heq; norm_num at heq

/-- **Table 2 disproof (`g ≥ 6, g ≡ 5 mod 4`)**: `main.tex` L1438–1440 claims
`n_l(g) = (27 / 32) * 2 ^ g`, refuted at `g = 9` (`410 ≠ 432`). -/
theorem not_cayley_nl_eq_27_div_32 : ¬ (∀ g : ℕ, 6 ≤ g → g % 4 = 1 →
    ∃ L : Finset (CayleyVert g), IsMinimumLeaderSet (cayleyTree g) L ∧
      (L.card : ℚ) = (27 / 32 : ℚ) * (2 ^ g : ℚ)) := fun h ↦ by
  obtain ⟨L, hL, heq⟩ := h 9 (by omega) (by decide)
  rw [(min_leader_count_cayleyTree 9 (by omega)).2 L hL,
    cayleyMinLeaders_small_values.2.2.2.2.2.2.2.2.1] at heq; norm_num at heq

/-- **Table 2 asymptotic repair**: `N₁(C(g)) = n_l(g) / (3 * 2^g - 2) → 4 / 15` as `g → ∞`. -/
theorem cayley_indexN1_tendsto : Filter.Tendsto
    (fun g : ℕ ↦ (cayleyMinLeaders g : ℝ) / (Fintype.card (CayleyVert g) : ℝ))
    Filter.atTop (nhds (4 / 15)) := by
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (32 / 30 : ℝ))
  rw [mul_zero, Metric.tendsto_atTop] at hlim; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε; refine ⟨max N 1, fun g hg ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have h2N := Nat.le_self_pow (by omega : k + 1 ≠ 0) 2
  have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h2N
  have hcard : (Fintype.card (CayleyVert (k + 1)) : ℝ) = 3 * (2 : ℝ) ^ (k + 1) - 2 := by
    rw [cayleyTree_card_eq, Nat.cast_sub (by omega)]; push_cast; rfl
  have hden : (0 : ℝ) < 3 * (2 : ℝ) ^ (k + 1) - 2 := by linarith
  have herr : |(5 : ℝ) * cayleyMinLeaders (k + 1) - 4 * (2 : ℝ) ^ (k + 1)| ≤ 8 := by
    have h2k : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
    by_cases hm : (k + 1) % 4 = 1
    · have : (5 : ℝ) * cayleyMinLeaders (k + 1) = (2 : ℝ) ^ (k + 3) + 2 := by
        exact_mod_cast cayleyMinLeaders_closed_form_mod1 hm
      rw [abs_le]; constructor <;> linarith
    · have : (5 : ℝ) * cayleyMinLeaders (k + 1) + (2 : ℝ) ^ ((k + 3) % 4) =
          (2 : ℝ) ^ (k + 3) := by exact_mod_cast cayleyMinLeaders_closed_form_ne_mod1 hm
      have : (2 : ℝ) ^ ((k + 3) % 4) ≤ 8 := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : (k + 3) % 4 ≤ 3)
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 3) % 4) by positivity]
  have hdiff : (cayleyMinLeaders (k + 1) : ℝ) / (3 * (2 : ℝ) ^ (k + 1) - 2) - 4 / 15 =
      (3 * ((5 : ℝ) * cayleyMinLeaders (k + 1) - 4 * (2 : ℝ) ^ (k + 1)) + 8) /
        (15 * (3 * (2 : ℝ) ^ (k + 1) - 2)) := by field_simp [hden.ne']; ring
  have h2 := hN (k + 1) (le_trans (le_max_left _ _) hg)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq, hcard, hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 15 * _)]
  calc _ ≤ 32 / (15 * (3 * (2 : ℝ) ^ (k + 1) - 2)) := by
        gcongr; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    _ ≤ 32 / (30 * (2 : ℝ) ^ (k + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = (32 / 30 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]; ring
    _ < ε := h2

private lemma nTnd {L : ℝ} (hL : L ≠ 4 / 15) {f : ℕ → ℕ} (hf : ∀ k, k ≤ f k) :
    ¬ Filter.Tendsto (fun g : ℕ ↦ (cayleyMinLeaders g : ℝ) / (Fintype.card (CayleyVert g) : ℝ))
        Filter.atTop (nhds L) ∧
    ¬ Filter.Tendsto (fun k : ℕ ↦
          (cayleyMinLeaders (f k) : ℝ) / (Fintype.card (CayleyVert (f k)) : ℝ))
        Filter.atTop (nhds L) :=
  ⟨fun h ↦ hL (tendsto_nhds_unique h cayley_indexN1_tendsto),
   fun h ↦ hL (tendsto_nhds_unique h (cayley_indexN1_tendsto.comp
     (Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun _ hk ↦ le_trans hk (hf _)⟩)))⟩

/-- **Table 2 asymptotic disproof (`g ≢ 5 mod 4`)**: `N₁(C(g))` does not converge to `17 / 64`
(even along `g = 4 * k + 6`), since its true limit is `4 / 15`. -/
theorem not_cayley_indexN1_tendsto_17_64 :
    ¬ Filter.Tendsto (fun g : ℕ ↦ (cayleyMinLeaders g : ℝ) / (Fintype.card (CayleyVert g) : ℝ))
        Filter.atTop (nhds (17 / 64)) ∧
    ¬ Filter.Tendsto (fun k : ℕ ↦
          (cayleyMinLeaders (4 * k + 6) : ℝ) / (Fintype.card (CayleyVert (4 * k + 6)) : ℝ))
        Filter.atTop (nhds (17 / 64)) := nTnd (by norm_num) fun _ ↦ by omega

/-- **Table 2 asymptotic disproof (`g ≡ 5 mod 4`)**: `N₁(C(g))` does not converge to `9 / 32`
(even along `g = 4 * k + 5`), since its true limit is `4 / 15`. -/
theorem not_cayley_indexN1_tendsto_9_32 :
    ¬ Filter.Tendsto (fun g : ℕ ↦ (cayleyMinLeaders g : ℝ) / (Fintype.card (CayleyVert g) : ℝ))
        Filter.atTop (nhds (9 / 32)) ∧
    ¬ Filter.Tendsto (fun k : ℕ ↦
          (cayleyMinLeaders (4 * k + 5) : ℝ) / (Fintype.card (CayleyVert (4 * k + 5)) : ℝ))
        Filter.atTop (nhds (9 / 32)) := nTnd (by norm_num) fun _ ↦ by omega

private abbrev B4T := {v : BinTreeVert 4 // v ∈ binTreeTwinLefts 3}
private abbrev B4Top := {d : BinTreeVert 4 // d.depth ≤ 2}
private abbrev ArmC := (B4Top × (B4T → Bool)) ⊕ (Σ t₀ : B4T, {v : B4T // v ≠ t₀} → Bool)
private def tArm (f : B4T → Bool) : Finset (BinTreeVert 4) :=
  Finset.univ.image fun t ↦ tPt t.1 (f t)
private def cSet : ArmC → Finset (BinTreeVert 4)
  | .inl (d, f) => insert d.1 (tArm f)
  | .inr ⟨t₀, g⟩ => insert t₀.1 (insert t₀.1.sibling
      (Finset.univ.image fun t : {v : B4T // v ≠ t₀} ↦ tPt t.1.1 (g t)))
private lemma tPi {s t : B4T} {a b : Bool} (h : tPt s.1 a = tPt t.1 b) : s = t ∧ a = b :=
  let ⟨h1, h2⟩ := (tPtEq s.2 t.2).mp h; ⟨Subtype.ext h1, h2⟩
private lemma tPd (t : B4T) (b : Bool) : (tPt t.1 b).depth = 4 := by
  rw [← BinTreeVert.isLeaf_iff_depth_eq]
  cases b <;> simp [tPt, isLeaf_of_mem_binTreeTwinLefts t.2, BinTreeVert.sibling_isLeaf]
private lemma tAi : Function.Injective tArm := fun f₁ f₂ h ↦ funext fun t ↦ by
  have ht : tPt t.1 (f₁ t) ∈ tArm f₂ := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ht; obtain ⟨rfl, ht'⟩ := tPi hs; exact ht'.symm
private lemma ctA (f : B4T → Bool) : (tArm f).card = 8 := by
  rw [tArm, Finset.card_image_of_injective _ fun _ _ h ↦ (tPi h).1, Finset.card_univ,
    Fintype.card_coe, card_binTreeTwinLefts]; norm_num
private lemma cb4 : Fintype.card B4T = 8 := by
  rw [Fintype.card_coe, card_binTreeTwinLefts]; norm_num
private lemma cnb4 (t₀ : B4T) : Fintype.card {v : B4T // v ≠ t₀} = 7 := by
  have h1 : Fintype.card {v : B4T // v = t₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨t₀, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl (fun v : B4T ↦ v = t₀), h1, cb4]
private lemma ccS : ∀ c : ArmC, (cSet c).card = 9
  | .inl (d, f) => by
    rw [cSet, Finset.card_insert_of_notMem fun h ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; have := ht ▸ tPd t _; have := d.2; omega, ctA]
  | .inr ⟨t₀, g⟩ => by
    have hn (b : Bool) : tPt t₀.1 b ∉ Finset.univ.image fun t : {v : B4T // v ≠ t₀} ↦
        tPt t.1.1 (g t) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨t, ht⟩; exact t.2 (tPi ht).1
    have hl : t₀.1 ∉ insert t₀.1.sibling _ := Finset.mem_insert.not.mpr (not_or.mpr
      ⟨(BinTreeVert.sibling_ne (isLeaf_of_mem_binTreeTwinLefts t₀.2)).symm, hn false⟩)
    rw [cSet, Finset.card_insert_of_notMem hl,
      Finset.card_insert_of_notMem (show t₀.1.sibling ∉ _ from hn true),
      Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (tPi h).1, Finset.card_univ, cnb4]
private lemma cSd {t₀ : B4T} {g : {v : B4T // v ≠ t₀} → Bool} {v : BinTreeVert 4}
    (hv : v ∈ cSet (.inr ⟨t₀, g⟩)) : v.depth = 4 := by
  simp only [cSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with rfl | rfl | ⟨t, rfl⟩
  exacts [tPd t₀ false, tPd t₀ true, tPd t.1 (g t)]
private lemma tPm {t₀ : B4T} {g : {v : B4T // v ≠ t₀} → Bool} {t : B4T} (ht : t ≠ t₀) {b : Bool}
    (hm : tPt t.1 b ∈ cSet (.inr ⟨t₀, g⟩)) : ∃ s : {v : B4T // v ≠ t₀}, s.1 = t ∧ g s = b := by
  simp only [cSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
  rcases hm with e | e | ⟨s, hs⟩
  · exact absurd (tPi (t := t₀) (b := false) e).1 ht
  · exact absurd (tPi (t := t₀) (b := true) e).1 ht
  · exact ⟨s, (tPi hs).1, (tPi hs).2⟩
private lemma cSi : Function.Injective cSet := by
  intro c₁ c₂ h; rcases c₁ with ⟨d₁, f₁⟩ | ⟨t₁, g₁⟩ <;> rcases c₂ with ⟨d₂, f₂⟩ | ⟨t₂, g₂⟩
  · have hm : d₁.1 ∈ cSet (.inl (d₂, f₂)) := h ▸ Finset.mem_insert_self d₁.1 (tArm f₁)
    have ht4 (f : B4T → Bool) : d₁.1 ∉ tArm f := fun h' ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h'; have := ht ▸ tPd t _; have := d₁.2; omega
    have hd : d₁ = d₂ := Subtype.ext ((Finset.mem_insert.mp hm).resolve_right (ht4 f₂))
    subst hd; have hf : f₁ = f₂ := tAi <| by
      simpa [cSet, ht4 f₁, ht4 f₂] using congrArg (fun S : Finset (BinTreeVert 4) ↦ S.erase d₁.1) h
    rw [hf]
  · have hm : d₁.1 ∈ cSet (.inr ⟨t₂, g₂⟩) := h ▸ Finset.mem_insert_self _ _
    have := cSd hm; have := d₁.2; omega
  · have hm : d₂.1 ∈ cSet (.inr ⟨t₁, g₁⟩) := h.symm ▸ Finset.mem_insert_self _ _
    have := cSd hm; have := d₂.2; omega
  · have ht12 : t₁ = t₂ := Classical.byContradiction fun hne ↦ by
      have h0 : tPt t₁.1 false ∈ cSet (.inr ⟨t₂, g₂⟩) := h ▸ Finset.mem_insert_self _ _
      have h1 : tPt t₁.1 true ∈ cSet (.inr ⟨t₂, g₂⟩) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨s₀, hs₀, hg₀⟩ := tPm hne h0; obtain ⟨s₁, hs₁, hg₁⟩ := tPm hne h1
      rw [Subtype.ext (hs₀.trans hs₁.symm)] at hg₀; exact Bool.false_ne_true (hg₀.symm.trans hg₁)
    subst ht12; congr 1; refine Sigma.ext rfl (heq_of_eq (funext fun t ↦ ?_))
    have hm : tPt t.1.1 (g₁ t) ∈ cSet (.inr ⟨t₁, g₂⟩) := h ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    obtain ⟨s, hs, hgs⟩ := tPm t.2 hm; rw [Subtype.ext hs] at hgs; exact hgs.symm
private lemma f3s (m : Fin 3) : m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 := by fin_cases m <;> decide
private lemma f3p (m b : Fin 3) : b = m ∨ b = m + 1 ∨ b = m + 2 := by
  fin_cases m <;> fin_cases b <;> simp
private def g5S : (Σ _ : Fin 3, ArmC × ArmC × (B4T → Bool)) → Finset (CayleyVert 5)
  | ⟨m, c₁, c₂, f⟩ => ((tArm f).image (.arm m)) ∪
      ((cSet c₁).image (.arm (m + 1))) ∪ ((cSet c₂).image (.arm (m + 2)))
private lemma dA {b₁ b₂ : Fin 3} (hb : b₁ ≠ b₂) (S₁ S₂ : Finset (BinTreeVert 4)) :
    Disjoint (S₁.image (CayleyVert.arm b₁)) (S₂.image (CayleyVert.arm b₂)) := by
  rw [Finset.disjoint_left]; simp only [Finset.mem_image, not_exists, not_and]
  rintro _ ⟨_, _, rfl⟩ _ _ e; exact hb (ctEq.mp e).1.symm
private lemma g5c : ∀ x : Σ _ : Fin 3, ArmC × ArmC × (B4T → Bool), (g5S x).card = 26
  | ⟨m, c₁, c₂, f⟩ => by
    have hm := f3s m
    rw [g5S, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dA hm.2.1 _ _,
      dA hm.2.2 _ _⟩), Finset.card_union_of_disjoint (dA hm.1 _ _),
      Finset.card_image_of_injective _ (armInj m), Finset.card_image_of_injective _
      (armInj (m + 1)), Finset.card_image_of_injective _ (armInj (m + 2)), ctA, ccS, ccS]
private lemma g5s (m b : Fin 3) (c₁ c₂ : ArmC) (f : B4T → Bool) :
    Finset.univ.filter (fun w : BinTreeVert 4 ↦ CayleyVert.arm b w ∈ g5S ⟨m, c₁, c₂, f⟩) =
      if b = m then tArm f else if b = m + 1 then cSet c₁ else cSet c₂ := by
  have hm := f3s m; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g5S, Finset.mem_union,
    Finset.mem_image, ctEq]
  rcases f3p m b with rfl | rfl | rfl <;> simp [hm.1.symm, hm.2.1.symm, hm.2.2.symm]
private lemma g5i : Function.Injective g5S := by
  rintro ⟨m, c₁, c₂, f⟩ ⟨m', c₁', c₂', f'⟩ heq
  have hsl (b : Fin 3) := congrArg
    (fun S ↦ Finset.univ.filter fun w ↦ CayleyVert.arm b w ∈ S) heq
  have hm_eq : m = m' := Classical.byContradiction fun _ ↦ by
    have hsm := congrArg Finset.card (hsl m)
    rw [g5s, g5s, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ctA] at hsm
    split_ifs at hsm <;> (rw [ccS] at hsm; omega)
  subst hm_eq; have hm := f3s m; have hf := tAi (by simpa [g5s] using hsl m)
  have hc₁ := cSi (by simpa [g5s, hm.1.symm] using hsl (m + 1))
  have hc₂ := cSi (by simpa [g5s, hm.2.1.symm, hm.2.2.symm] using hsl (m + 2))
  subst hf hc₁ hc₂; rfl
private lemma tHit (g : B4T → Bool) {v : BinTreeVert 4} (hv : v ∈ binTreeTwinLefts 3) :
    v ∈ tArm g ∨ v.sibling ∈ tArm g := by
  have hm : tPt v (g ⟨v, hv⟩) ∈ tArm g := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  cases hg : g ⟨v, hv⟩ <;> [left; right] <;> simpa [tPt, hg] using hm
private lemma g5m : ∀ x : Σ _ : Fin 3, ArmC × ArmC × (B4T → Bool),
    IsMinimumLeaderSet (cayleyTree 5) (g5S x)
  | ⟨m, c₁, c₂, f⟩ => by
    have hca (c : ArmC) {v : BinTreeVert 4} (hv : v ∈ binTreeTwinLefts 3) :
        v ∈ cSet c ∨ v.sibling ∈ cSet c := by
      rcases c with ⟨_, g⟩ | ⟨t₀, g⟩
      · exact (tHit g hv).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · by_cases ht : (⟨v, hv⟩ : B4T) = t₀
        · have hvt : v = t₀.1 := congrArg Subtype.val ht
          exact Or.inl (hvt ▸ Finset.mem_insert_self t₀.1 _)
        · have hm : tPt v (g ⟨⟨v, hv⟩, ht⟩) ∈ cSet (.inr ⟨t₀, g⟩) := Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          cases hg : g ⟨⟨v, hv⟩, ht⟩ <;> [left; right] <;> simpa [tPt, hg] using hm
    have hhit (b : Fin 3) {v : BinTreeVert 4} (hv : v ∈ binTreeTwinLefts 3) :
        .arm b v ∈ g5S ⟨m, c₁, c₂, f⟩ ∨ .arm b v.sibling ∈ g5S ⟨m, c₁, c₂, f⟩ := by
      rcases f3p m b with rfl | rfl | rfl <;> [have h := tHit f hv; have h := hca c₁ hv;
        have h := hca c₂ hv] <;> exact h.imp (fun hx ↦ by simp [g5S, hx])
          (fun hx ↦ by simp [g5S, hx])
    have harmC (b : Fin 3) (c : ArmC) (hs : ∀ w ∈ cSet c, CayleyVert.arm b w ∈
        g5S ⟨m, c₁, c₂, f⟩) : (∃ d : BinTreeVert 4, d.depth ≤ 2 ∧
        .arm b d ∈ g5S ⟨m, c₁, c₂, f⟩) ∨ (∃ v ∈ binTreeTwinLefts 3,
        .arm b v ∈ g5S ⟨m, c₁, c₂, f⟩ ∧ .arm b v.sibling ∈ g5S ⟨m, c₁, c₂, f⟩) := by
      rcases c with ⟨d, _⟩ | ⟨t₀, _⟩
      · exact Or.inl ⟨d.1, d.2, hs _ (Finset.mem_insert_self _ _)⟩
      · exact Or.inr ⟨t₀.1, t₀.2, hs _ (Finset.mem_insert_self _ _),
          hs _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
    refine (isMinimumLeaderSet_iff _ _).mpr ⟨isLeaderControllable_cayley5_of_arm_conditions m hhit
      (harmC (m + 1) c₁ fun _ hw ↦ by simp [g5S, hw])
      (harmC (m + 2) c₂ fun _ hw ↦ by simp [g5S, hw]), fun L' hL' ↦ ?_⟩
    rw [g5c]; have hge := card_ge_cayleyMinLeaders_of_isLeaderControllable 5 (by omega) hL'
    rwa [cayleyMinLeaders_small_values.2.2.2.2.1] at hge

/-- **Table 2 repair (`g = 5` `n_s`)**: `cayleyTree 5` has at least `3 * 121 * 2 ^ 24` minimum
leader sets (the extra factor `(11/7)^2` accounts for doubled-twin-pair configurations omitted in
`main.tex`). -/
theorem cayley_g5_minLeaderSets_card_ge :
    3 * 121 * 2 ^ 24 ≤
      {L : Finset (CayleyVert 5) | IsMinimumLeaderSet (cayleyTree 5) L}.ncard := by
  classical
  rw [show {L : Finset (CayleyVert 5) | IsMinimumLeaderSet (cayleyTree 5) L} =
    ↑(Finset.univ.filter fun L : Finset (CayleyVert 5) ↦
      IsMinimumLeaderSet (cayleyTree 5) L) from by ext; simp, Set.ncard_coe_finset]
  have htop : Fintype.card B4Top = 7 := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp only [sBTs, sBT0, BinTreeVert.depth_root, BinTreeVert.depth_child]; norm_num
  have hca : Fintype.card ArmC = 11 * 2 ^ 8 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun,
      Fintype.card_bool, htop, cb4, cnb4, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    norm_num
  have hdom : Fintype.card (Σ _ : Fin 3, ArmC × ArmC × (B4T → Bool)) = 3 * 121 * 2 ^ 24 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      cb4, hca, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc 3 * 121 * 2 ^ 24 = (Finset.univ.image g5S).card := by
        rw [Finset.card_image_of_injective _ g5i, Finset.card_univ, hdom]
    _ ≤ _ := Finset.card_le_card fun _ h ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g5m _⟩

/-- **Table 2 disproof (`g = 5` `N₂`)**: `main.tex` L1428 reports `N₂(C(5)) = 2.2685e-14`,
whereas `N₂(C(5)) > 5e-14` (and hence `≠ 2.2685e-14`). -/
theorem not_cayley_g5_N2_eq :
    (5e-14 : ℝ) < ({L : Finset (CayleyVert 5) | IsMinimumLeaderSet (cayleyTree 5) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert 5)) (cayleyMinLeaders 5) : ℕ) : ℝ) ∧
    ({L : Finset (CayleyVert 5) | IsMinimumLeaderSet (cayleyTree 5) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert 5)) (cayleyMinLeaders 5) : ℕ) : ℝ) ≠
        2.2685e-14 := by
  rw [cayleyTree_card_eq 5, show 3 * 2 ^ 5 - 2 = 94 by norm_num,
    cayleyMinLeaders_small_values.2.2.2.2.1, chV.2.2.2]
  have hlt : (5e-14 : ℝ) <
      ({L : Finset (CayleyVert 5) | IsMinimumLeaderSet (cayleyTree 5) L}.ncard : ℝ) /
      ((108717355564747756732017 : ℕ) : ℝ) :=
    (by norm_num : (5e-14 : ℝ) < ((3 * 121 * 2 ^ 24 : ℕ) : ℝ) /
      ((108717355564747756732017 : ℕ) : ℝ)).trans_le (div_le_div_of_nonneg_right
        (by exact_mod_cast cayley_g5_minLeaderSets_card_ge) (by positivity))
  exact ⟨hlt, ne_of_gt (lt_trans (by norm_num) hlt)⟩

private lemma dfMul {n l : ℕ} (hln : l ≤ n) :
    ∀ m ≤ l, l.descFactorial m * n ^ m ≤ n.descFactorial m * l ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := dfMul hln m (Nat.le_of_succ_le hm)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (l - m) * n ≤ (n - m) * l := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n l]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left m hln) (l * n)
    calc (l - m) * l.descFactorial m * (n ^ m * n)
        = (l.descFactorial m * n ^ m) * ((l - m) * n) := by ring
      _ ≤ (n.descFactorial m * l ^ m) * ((n - m) * l) := Nat.mul_le_mul ih hstep
      _ = (n - m) * n.descFactorial m * (l ^ m * l) := by ring

private lemma chMulPow {n l m : ℕ} (hml : m ≤ l) (hln : l ≤ n) :
    l.choose m * n ^ m ≤ n.choose m * l ^ m := by
  have hm := dfMul hln m hml
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hm
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc] using hm) (Nat.factorial_pos m)

/-- **Table 2 asymptotic bound (`N₂(C(g))`)**: for every `g' : ℕ` (`g = g' + 2 ≥ 2`),
`N₂(C(g' + 2)) ≤ (3 / 5) ^ (3 * 2 ^ g')`. -/
theorem cayley_indexN2_le (g' : ℕ) :
    ({L : Finset (CayleyVert (g' + 2)) |
        IsMinimumLeaderSet (cayleyTree (g' + 2)) L}.ncard : ℝ) /
      ((Nat.choose (Fintype.card (CayleyVert (g' + 2)))
        (cayleyMinLeaders (g' + 2)) : ℕ) : ℝ) ≤ (3 / 5 : ℝ) ^ (3 * 2 ^ g') := by
  classical
  let g := g' + 2
  rw [show {L : Finset (CayleyVert g) | IsMinimumLeaderSet (cayleyTree g) L} =
    ↑(Finset.univ.filter fun L : Finset (CayleyVert g) ↦
      IsMinimumLeaderSet (cayleyTree g) L) from by ext; simp, Set.ncard_coe_finset]
  let n := Fintype.card (CayleyVert g)
  let l := cayleyMinLeaders g
  let m := 3 * 2 ^ g'
  let Idx := {x : Fin 3 × BinTreeVert (g' + 1) //
    x ∈ (Finset.univ : Finset (Fin 3)) ×ˢ binTreeTwinLefts g'}
  let pt (x : Idx) (t : Bool) : CayleyVert g := .arm x.1.1 (tPt x.1.2 t)
  have hpi {x y : Idx} {tx ty : Bool} (h : pt x tx = pt y ty) : x = y ∧ tx = ty :=
    let ⟨hb, hv⟩ := ctEq.mp h
    let ⟨hvv, htt⟩ := (tPtEq (Finset.mem_product.mp x.2).2 (Finset.mem_product.mp y.2).2).mp hv
    ⟨Subtype.ext (Prod.ext hb hvv), htt⟩
  have hIdx : Fintype.card Idx = m := by
    rw [Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_binTreeTwinLefts]
  let pick (f : Idx → Bool) : Finset (CayleyVert g) := Finset.univ.image fun x ↦ pt x (f x)
  have hpc (f : Idx → Bool) : (pick f).card = m := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (hpi h).1, Finset.card_univ, hIdx]
  have hml : m ≤ l := by
    have h1 := card_ge_twin_count_of_isLeaderControllable g'
      (isLeaderControllable_cayleyCanonicalLeaders g (by omega))
    rwa [card_cayleyCanonicalLeaders] at h1
  have hln : l ≤ n := by
    change cayleyMinLeaders g ≤ Fintype.card (CayleyVert g)
    rw [← card_cayleyCanonicalLeaders g]
    exact Finset.card_le_univ (cayleyCanonicalLeaders g)
  let cover : Finset (Finset (CayleyVert g)) := (Finset.univ : Finset (Idx → Bool)).biUnion
    fun f ↦ ((Finset.univ \ pick f).powersetCard (l - m)).image (pick f ∪ ·)
  have hsub_cov : (Finset.univ.filter fun L : Finset (CayleyVert g) ↦
      IsMinimumLeaderSet (cayleyTree g) L) ⊆ cover := by
    intro L hLmem
    have hL := (Finset.mem_filter.mp hLmem).2
    have hLcard : L.card = l := (min_leader_count_cayleyTree g (by omega)).2 L hL
    let f : Idx → Bool := fun x ↦ decide (.arm x.1.1 x.1.2 ∉ L)
    have hpick : pick f ⊆ L := by
      intro u hu; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      by_cases hmL : CayleyVert.arm x.1.1 x.1.2 ∈ L
      · have hf : f x = false := by simp [f, hmL]
        simpa [pt, tPt, hf] using hmL
      · have hf : f x = true := by simp [f, hmL]
        have hxleft := (Finset.mem_product.mp x.2).2
        obtain ⟨w, hw⟩ := (isLeaderControllable_iff_forall_mpcs _ _).mp
          ((isMinimumLeaderSet_iff _ _).mp hL).1 _ (isMinimalPerfectCriticalSet_cayleyTwinPair
            g' x.1.1 (isLeaf_of_mem_binTreeTwinLefts hxleft))
        rw [Finset.mem_inter, compl_compl, mem_cayleyTwinPair_iff] at hw
        rcases hw.1 with rfl | rfl
        · exact absurd hw.2 hmL
        · simpa [pt, tPt, hf] using hw.2
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, Finset.mem_image.mpr
      ⟨L \ pick f, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩, ?_⟩,
        Finset.union_sdiff_of_subset hpick⟩⟩
    rw [Finset.card_sdiff_of_subset hpick, hLcard, hpc f]
  have hcov_card : cover.card ≤ 2 ^ m * Nat.choose (n - m) (l - m) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ f : Idx → Bool,
        (((Finset.univ \ pick f).powersetCard (l - m)).image (pick f ∪ ·)).card ≤
          Nat.choose (n - m) (l - m) := fun f ↦ Finset.card_image_le.trans <| by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hpc f]
    calc ∑ f : Idx → Bool,
          (((Finset.univ \ pick f).powersetCard (l - m)).image (pick f ∪ ·)).card
        ≤ ∑ _ : Idx → Bool, Nat.choose (n - m) (l - m) := Finset.sum_le_sum fun f _ ↦ hterm f
      _ = 2 ^ m * Nat.choose (n - m) (l - m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hIdx,
            smul_eq_mul]
  have hns : (Finset.univ.filter fun L : Finset (CayleyVert g) ↦
      IsMinimumLeaderSet (cayleyTree g) L).card ≤ 2 ^ m * Nat.choose (n - m) (l - m) :=
    (Finset.card_le_card hsub_cov).trans hcov_card
  have hratio_nat : (Finset.univ.filter fun L : Finset (CayleyVert g) ↦
      IsMinimumLeaderSet (cayleyTree g) L).card * n ^ m ≤ (2 * l) ^ m * Nat.choose n l := by
    have hpos : 0 < n.choose m := Nat.choose_pos (hml.trans hln)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc n.choose m * ((Finset.univ.filter fun L : Finset (CayleyVert g) ↦
            IsMinimumLeaderSet (cayleyTree g) L).card * n ^ m)
        ≤ n.choose m * ((2 ^ m * Nat.choose (n - m) (l - m)) * n ^ m) := by gcongr
      _ = 2 ^ m * (n.choose m * (n - m).choose (l - m)) * n ^ m := by ring
      _ = 2 ^ m * (n.choose l * l.choose m) * n ^ m := by rw [← Nat.choose_mul hml]
      _ = 2 ^ m * n.choose l * (l.choose m * n ^ m) := by ring
      _ ≤ 2 ^ m * n.choose l * (n.choose m * l ^ m) := Nat.mul_le_mul_left _ (chMulPow hml hln)
      _ = n.choose m * ((2 * l) ^ m * n.choose l) := by rw [mul_pow]; ring
  have h10l : 10 * l ≤ 3 * n := by
    have hn_eq : n = 3 * 2 ^ g - 2 := cayleyTree_card_eq g
    have h2g : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ g)
    have h5l : 5 * l ≤ 4 * 2 ^ g + 2 := by
      by_cases hm1 : (g' + 2) % 4 = 1
      · have hcf := cayleyMinLeaders_closed_form_mod1 (g := g' + 1) hm1
        rw [show 2 ^ (g' + 1 + 3) = 4 * 2 ^ g by dsimp [g]; ring] at hcf
        exact hcf.le
      · have hcf := cayleyMinLeaders_closed_form_ne_mod1 (g := g' + 1) hm1
        rw [show 2 ^ (g' + 1 + 3) = 4 * 2 ^ g by dsimp [g]; ring] at hcf
        exact (Nat.le.intro hcf).trans (Nat.le_add_right _ 2)
    rcases (by omega : g' = 0 ∨ g' = 1 ∨ 2 ≤ g') with rfl | rfl | hg2
    · rw [hn_eq]; norm_num [l, g, cayleyMinLeaders_small_values]
    · rw [hn_eq]; norm_num [l, g, cayleyMinLeaders_small_values]
    · have h16 : 2 ^ 4 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ g)
      omega
  have hn_pos : (0 : ℝ) < n := by
    have := cayleyTree_card_eq g
    have h4 : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ g)
    exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < Nat.choose n l := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have h2l_le : ((2 * l : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) := by
    have : ((10 * l : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast h10l
    push_cast at this ⊢; linarith
  have hpow_le : (((2 * l) ^ m : ℕ) : ℝ) ≤ (3 / 5 : ℝ) ^ m * (n : ℝ) ^ m := by
    push_cast; rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2l_le) m
  have hreal : ((Finset.univ.filter fun L : Finset (CayleyVert g) ↦
        IsMinimumLeaderSet (cayleyTree g) L).card : ℝ) * (n : ℝ) ^ m ≤
      (3 / 5 : ℝ) ^ m * (n : ℝ) ^ m * (Nat.choose n l : ℝ) := by
    have hr : ((Finset.univ.filter fun L : Finset (CayleyVert g) ↦
        IsMinimumLeaderSet (cayleyTree g) L).card : ℝ) * (n : ℝ) ^ m ≤
        (((2 * l) ^ m : ℕ) : ℝ) * (Nat.choose n l : ℝ) := by exact_mod_cast hratio_nat
    exact hr.trans (mul_le_mul_of_nonneg_right hpow_le hch_pos.le)
  have hden : (0 : ℝ) < (n : ℝ) ^ m * (Nat.choose n l : ℝ) := by positivity
  rw [div_le_iff₀ hch_pos]
  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (n : ℝ) ^ m)

/-- **Table 2 asymptotic vanishing (`N₂(C(g))`)**: `N₂(C(g)) → 0` as `g → ∞`. -/
theorem cayley_indexN2_tendsto :
    Filter.Tendsto (fun g : ℕ ↦
        ({L : Finset (CayleyVert g) | IsMinimumLeaderSet (cayleyTree g) L}.ncard : ℝ) /
          ((Nat.choose (Fintype.card (CayleyVert g)) (cayleyMinLeaders g) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun k : ℕ ↦ (3 / 5 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hexp : Filter.Tendsto (fun g : ℕ ↦ 3 * 2 ^ (g - 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + 2, fun g hg ↦ ?_⟩
    have hlt : g - 2 < 2 ^ (g - 2) := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbase.comp hexp)
    (Filter.Eventually.of_forall fun g ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with g hg
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  simpa using cayley_indexN2_le g'

end SmallGenAndErrata

end Papers.arxiv_2112_01169
