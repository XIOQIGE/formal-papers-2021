module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03409.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Revisited Assignment Models `(M2)` and `(M2P)` for Equitable Coloring

Formalization of Section 3.4 (`(34)`–`(44)`) of Olariu and Frăsinaru (*Improving Lower Bounds
for Equitable Chromatic Number*, `arXiv:2106.03409v1`) on `SimpleGraph` under standard Lean axioms:

1. **Revisited assignment model `(M2)` and LP relaxation (`(34)`–`(39)`)**: `M2Sol.toColoring`,
   `M2Sol.isNonemptyEquitable_toColoring`, `M2Sol.obj_le_maxEquitableClassCard`, Lemma 2 big-`M`
   validity `lemma2_m2_bigM_valid`, attainment `exists_m2Sol_obj_eq_maxEquitableClassCard`,
   and continuous LP relaxation `M2RelaxedSol` with `M2Sol.toRelaxed`,
   `M2Sol.obj_le_floor_of_relaxed_ub`, and `maxEquitableClassCard_le_floor_of_m2_relaxed_ub`.
2. **Feasibility assignment model `(M2P)` (`(40)`–`(44)`)**: `M2PSol.toColoring`,
   `M2PSol.isEquitable_toColoring`, and `nonempty_m2pSol_iff_equitablyColorable`.

## Main declarations

In `namespace Papers.arxiv_2106_03409`:

* `M2Sol.toColoring`, `M2Sol.toColoring_eq_iff`, `M2Sol.card_fiber_toColoring`,
  `M2Sol.isNonemptyEquitable_toColoring`, `M2Sol.obj_le_maxEquitableClassCard`,
  `lemma2_m2_bigM_valid`, `exists_m2Sol_obj_eq_maxEquitableClassCard`, `M2Sol.toRelaxed`,
  `M2Sol.obj_toRelaxed`, `M2Sol.obj_le_floor_of_relaxed_ub`,
  `maxEquitableClassCard_le_floor_of_m2_relaxed_ub`.
* `M2PSol.toColoring`, `M2PSol.toColoring_eq_iff`, `M2PSol.card_fiber_toColoring`,
  `M2PSol.isEquitable_toColoring`, `nonempty_m2pSol_iff_equitablyColorable`.

## Source correspondence

Corresponds to `tr-template_olariu.tex` (`arXiv:2106.03409v1`),
Section 3.4:

* Model `(M2)` (`(34)`–`(39)`, `\eqref{asgnRev1}`–`\eqref{asgnRev6}`), Lemma 2 (``),
  and continuous LP relaxation: `M2Sol.toColoring`, `M2Sol.isNonemptyEquitable_toColoring`,
  `M2Sol.obj_le_maxEquitableClassCard`, `lemma2_m2_bigM_valid`,
  `exists_m2Sol_obj_eq_maxEquitableClassCard`, `M2Sol.toRelaxed`, `M2Sol.obj_toRelaxed`,
  `M2Sol.obj_le_floor_of_relaxed_ub`, `maxEquitableClassCard_le_floor_of_m2_relaxed_ub`.
* Model `(M2P)` (`(40)`–`(44)`, `\eqref{asgnRevP1}`–`\eqref{asgnRevP5}`): `M2PSol.toColoring`,
  `M2PSol.isEquitable_toColoring`, `nonempty_m2pSol_iff_equitablyColorable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_03409

open scoped Finset

section Helpers

/-- Unique indicator selection from a binary vector summing to `1`. -/
private theorem exists_unique_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℤ}
    (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i : α, f i = 1) : ∃! i : α, f i = 1 := by
  classical
  have hex : ∃ i, f i = 1 := by
    by_contra! hall; simp [(fun i ↦ (hbin i).resolve_right (hall i))] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩; by_contra hne
  have hle : f i₀ + f j ≤ ∑ i : α, f i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase j, f i :=
      Finset.sum_nonneg fun i _ ↦ by rcases hbin i with h0 | h1 <;> omega
    linarith
  omega

/-- Proper `α`-coloring induced by binary assignment variables `x : V → α → ℤ`. -/
private noncomputable def coloringOfBinary {V α : Type*} [Fintype α] {G : SimpleGraph V}
    (x : V → α → ℤ) (w : α → ℤ) (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1)
    (hw_bin : ∀ i, w i = 0 ∨ w i = 1) (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun u ↦ (exists_unique_of_sum_eq_one (hx_bin u) (hrow u)).choose)
    (fun {u₁ u₂} huv heq ↦ by
      set i := (exists_unique_of_sum_eq_one (hx_bin u₁) (hrow u₁)).choose
      have hu₁ : x u₁ i = 1 := (exists_unique_of_sum_eq_one (hx_bin u₁) (hrow u₁)).choose_spec.1
      have hu₂ : x u₂ i = 1 :=
        heq ▸ (exists_unique_of_sum_eq_one (hx_bin u₂) (hrow u₂)).choose_spec.1
      have hle := hadj huv i; rcases hw_bin i with hw0 | hw1 <;> omega)

private theorem coloringOfBinary_eq_iff {V α : Type*} [Fintype α] {G : SimpleGraph V}
    (x : V → α → ℤ) (w : α → ℤ) (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1)
    (hw_bin : ∀ i, w i = 0 ∨ w i = 1) (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) (u : V) (i : α) :
    coloringOfBinary x w hx_bin hw_bin hrow hadj u = i ↔ x u i = 1 := by
  have huniq := exists_unique_of_sum_eq_one (hx_bin u) (hrow u)
  exact ⟨fun h ↦ h ▸ huniq.choose_spec.1, fun h ↦ huniq.unique huniq.choose_spec.1 h⟩

private theorem card_fiber_coloringOfBinary {V α : Type*} [Fintype V] [Fintype α]
    [DecidableEq α] {G : SimpleGraph V} (x : V → α → ℤ) (w : α → ℤ)
    (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1) (hw_bin : ∀ i, w i = 0 ∨ w i = 1)
    (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) (i : α) :
    (#((coloringOfBinary x w hx_bin hw_bin hrow hadj).fiber i) : ℤ) = ∑ u : V, x u i := by
  rw [SimpleGraph.Coloring.fiber_def, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [coloringOfBinary_eq_iff]; rcases hx_bin u i with h0 | h1 <;> [simp [h0]; simp [h1]]

private theorem bin_cast_bounds {z : ℤ} (hz : z = 0 ∨ z = 1) : 0 ≤ (z : ℚ) ∧ (z : ℚ) ≤ 1 := by
  rcases hz with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

private lemma sum_indicator_eq_card_filter {V : Type*} [Fintype V] (P : V → Prop)
    [DecidablePred P] :
    (∑ v : V, (if P v then (1 : ℤ) else 0)) = (#(Finset.univ.filter P) : ℤ) := by
  simp [Finset.sum_boole]

private lemma ceil_div_le_div_add_one {n p : ℕ} (hp : 1 ≤ p) : (n + p - 1) / p ≤ n / p + 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]
  have hmod := Nat.mod_lt n hp; have hdiv := Nat.div_add_mod n p
  have hmul : (n / p + 1).succ * p = p * (n / p) + 2 * p := by rw [Nat.succ_eq_add_one]; ring
  omega

private lemma sum_fin_indicator_embed {p k : ℕ} (hpk : p ≤ k) (j : Fin p) :
    (∑ i : Fin k, if hi : i.1 < p then (if j = ⟨i.1, hi⟩ then (1 : ℤ) else 0) else 0) = 1 := by
  let i₀ : Fin k := ⟨j.1, lt_of_lt_of_le j.2 hpk⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero fun i hi ↦ ?_]
  · simp [i₀]
  · have hne := Finset.ne_of_mem_erase hi; split_ifs with hlt hcol <;> try rfl
    exact absurd (Fin.ext (Fin.mk.inj hcol).symm) hne

end Helpers

/-! ### 1. Revisited Assignment Model `(M2)` and LP Relaxation (Section 3.4) -/

section ModelM2

variable {V : Type*} [Fintype V]

/-- Proper `Fin k`-coloring extracted from a solution to `(M2)`. -/
noncomputable def M2Sol.toColoring {G : SimpleGraph V} {k : ℕ} {M : ℤ} (sol : M2Sol G k M) :
    G.Coloring (Fin k) :=
  coloringOfBinary sol.x sol.w sol.x_bin sol.w_bin sol.asgnRev1 sol.asgnRev2

@[simp] theorem M2Sol.toColoring_eq_iff {G : SimpleGraph V} {k : ℕ} {M : ℤ} (sol : M2Sol G k M)
    (u : V) (i : Fin k) : sol.toColoring u = i ↔ sol.x u i = 1 :=
  coloringOfBinary_eq_iff sol.x sol.w sol.x_bin sol.w_bin sol.asgnRev1 sol.asgnRev2 u i

theorem M2Sol.card_fiber_toColoring {G : SimpleGraph V} {k : ℕ} {M : ℤ} (sol : M2Sol G k M)
    (i : Fin k) : (#(sol.toColoring.fiber i) : ℤ) = ∑ u : V, sol.x u i :=
  card_fiber_coloringOfBinary sol.x sol.w sol.x_bin sol.w_bin sol.asgnRev1 sol.asgnRev2 i

/-- Soundness of `(M2)`: on a finite vertex set, the induced coloring of any `M2Sol` is
nonempty-equitable and color `0` attains the maximum fiber cardinality. -/
theorem M2Sol.isNonemptyEquitable_toColoring {G : SimpleGraph V} {k : ℕ} {M : ℤ}
    (hk : 1 ≤ k) (sol : M2Sol G k M) :
    sol.toColoring.IsNonemptyEquitable ∧
      ∀ i : Fin k, #(sol.toColoring.fiber i) ≤ #(sol.toColoring.fiber ⟨0, hk⟩) := by
  let c₀ : Fin k := ⟨0, hk⟩
  have hle0 : ∀ i : Fin k, #(sol.toColoring.fiber i) ≤ #(sol.toColoring.fiber c₀) := fun i ↦ by
    have h4 := sol.asgnRev4 i hk
    rw [← sol.card_fiber_toColoring i, ← sol.card_fiber_toColoring c₀] at h4
    exact Int.ofNat_le.mp (by omega)
  refine ⟨SimpleGraph.Coloring.isNonemptyEquitable_iff_fiber.mpr fun i j _ hnej ↦
    (hle0 i).trans ?_, hle0⟩
  by_cases hj0 : j.1 = 0
  · rw [show j = c₀ from Fin.ext hj0]; omega
  · have hj_pos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
    rcases sol.v_bin j with hv0 | hv1
    · have h5 := sol.asgnRev5 j hk hj_pos
      rw [hv0, mul_zero, add_zero, ← sol.card_fiber_toColoring j,
        ← sol.card_fiber_toColoring c₀] at h5
      exact Int.ofNat_le.mp (by omega)
    · have h6 := sol.asgnRev6 j hj_pos; rw [hv1, mul_one, ← sol.card_fiber_toColoring j] at h6
      have hcard_pos : 1 ≤ #(sol.toColoring.fiber j) := Finset.card_pos.mpr hnej; omega

/-- Every feasible solution to `(M2)` satisfies `sol.obj hk ≤ G.maxEquitableClassCard`. -/
theorem M2Sol.obj_le_maxEquitableClassCard {G : SimpleGraph V} {k : ℕ} {M : ℤ}
    (hk : 1 ≤ k) (sol : M2Sol G k M) : sol.obj hk ≤ (G.maxEquitableClassCard : ℤ) := by
  obtain ⟨hne_eq, hle0⟩ := sol.isNonemptyEquitable_toColoring hk
  obtain ⟨_, _, c', _, hc', _, _, hsup⟩ :=
    sol.toColoring.exists_equitable_of_isNonemptyEquitable hne_eq
  let c₀ : Fin k := ⟨0, hk⟩
  have hsup_c : Finset.univ.sup (fun i : Fin k ↦ #(sol.toColoring.fiber i)) =
      #(sol.toColoring.fiber c₀) :=
    le_antisymm (Finset.sup_le fun i _ ↦ hle0 i)
      (Finset.le_sup (f := fun i : Fin k ↦ #(sol.toColoring.fiber i)) (Finset.mem_univ c₀))
  rw [M2Sol.obj_def, ← sol.card_fiber_toColoring c₀]
  exact Int.ofNat_le.mpr (hsup_c ▸ hsup ▸
    Finset.sup_le fun j _ ↦ SimpleGraph.card_fiber_le_maxEquitableClassCard hc' j)

/-- **Lemma 2 (``) for `(M2)`**: if `1 ≤ k₀`,
`(k₀ : ℕ∞) ≤ G.equitableChromaticNumber`, and `⌈|V| / k₀⌉ ≤ M`, then any equitable `p`-coloring
(`1 ≤ p ≤ k`) lifts to `M2Sol G k M` with objective `⌈|V| / p⌉`. -/
theorem lemma2_m2_bigM_valid {G : SimpleGraph V} {k p k₀ : ℕ} {M : ℤ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hpk : p ≤ k)
    (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M)
    (hEq : G.EquitablyColorable p) :
    ∃ sol : M2Sol G k M, sol.obj hk = ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := by
  obtain ⟨c, hc⟩ := hEq
  obtain ⟨i₀, hi₀⟩ := c.exists_card_fiber_eq_ceil_div hp hc
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨0, hp⟩ i₀
  let c' : G.Coloring (Fin p) := SimpleGraph.coloringCongr SimpleGraph.Iso.refl σ c
  have hc'_ec : c'.IsEquitableColoring :=
    SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr
      ((SimpleGraph.Coloring.isEquitable_coloringCongr_iff SimpleGraph.Iso.refl σ).mpr hc)
  have hfib0 : #(c'.fiber ⟨0, hp⟩) = (Fintype.card V + p - 1) / p := by
    have h1 := c.card_fiber_coloringCongr SimpleGraph.Iso.refl σ i₀
    rw [Equiv.swap_apply_right] at h1; exact h1.trans hi₀
  have hk₀_le_p : k₀ ≤ p := Nat.cast_le.mp
    (hk₀_le.trans (SimpleGraph.EquitablyColorable.equitableChromaticNumber_le ⟨c, hc⟩))
  have hceil_le_M : (((Fintype.card V + p - 1) / p : ℕ) : ℤ) ≤ M := by
    rw [← SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]
    exact (Int.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast hk₀_le_p))).trans hM
  let x : V → Fin k → ℤ := fun u i ↦
    if hi : i.1 < p then (if c' u = ⟨i.1, hi⟩ then 1 else 0) else 0
  let v : Fin k → ℤ := fun i ↦ if i.1 < p then 0 else 1
  let w : Fin k → ℤ := fun i ↦ if i.1 < p then 1 else 0
  have hsum_x_i : ∀ i : Fin k, (hi : i.1 < p) →
      ∑ u : V, x u i = (#(c'.fiber ⟨i.1, hi⟩) : ℤ) := fun i hi ↦ by
    rw [SimpleGraph.Coloring.fiber_def, ← sum_indicator_eq_card_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [x, hi]
  have hsum_x_ge : ∀ i : Fin k, ¬ i.1 < p → ∑ u : V, x u i = 0 := fun i hi ↦
    Finset.sum_eq_zero fun u _ ↦ by simp [x, hi]
  have hobj : ∑ u : V, x u ⟨0, hk⟩ = ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := by
    rw [hsum_x_i ⟨0, hk⟩ hp, hfib0, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]
  refine ⟨⟨x, v, w, fun u i ↦ by dsimp only [x]; split_ifs <;> simp,
    fun i ↦ by dsimp only [v]; split_ifs <;> simp,
    fun i ↦ by dsimp only [w]; split_ifs <;> simp,
    fun u ↦ sum_fin_indicator_embed hpk (c' u), ?_, ?_, ?_, ?_, ?_⟩, hobj⟩
  · intro u₁ u₂ hadj i; dsimp only [x, w]; split_ifs with hi h1 h2 h2 <;> try omega
    exact absurd (h1.trans h2.symm) (c'.valid hadj)
  · intro i h; dsimp only [w]; split_ifs <;> omega
  · intro i _; rw [hobj]
    by_cases hi : i.1 < p
    · rw [hsum_x_i i hi, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]
      have hle := Int.ofNat_le.mpr (hc'_ec.card_fiber_le_ceil_div hp ⟨i.1, hi⟩); omega
    · rw [hsum_x_ge i hi]
      have : 0 ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := Int.ceil_nonneg (by positivity)
      omega
  · intro i _ _; rw [hobj]
    by_cases hi : i.1 < p
    · rw [hsum_x_i i hi, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp, ← hfib0]
      have heq_fib := Int.ofNat_le.mpr (hc'_ec ⟨0, hp⟩ ⟨i.1, hi⟩); simp [v, hi]; omega
    · rw [hsum_x_ge i hi, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]; simp [v, hi]; omega
  · intro i _
    by_cases hi : i.1 < p
    · rw [hsum_x_i i hi]
      have hle := Int.ofNat_le.mpr (hc'_ec.card_fiber_le_ceil_div hp ⟨i.1, hi⟩); simp [v, hi]; omega
    · rw [hsum_x_ge i hi]; simp [v, hi]

/-- When `G.equitableChromaticNumber.toNat ≤ k`, model `(M2)` attains `G.maxEquitableClassCard`. -/
theorem exists_m2Sol_obj_eq_maxEquitableClassCard [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ}
    {M : ℤ} (hk : 1 ≤ k) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) :
    ∃ sol : M2Sol G k M, sol.obj hk = (G.maxEquitableClassCard : ℤ) := by
  obtain ⟨sol, hobj⟩ := lemma2_m2_bigM_valid hk G.toNat_equitableChromaticNumber_pos hχk
    hk₀ hk₀_le hM G.equitablyColorable_toNat_equitableChromaticNumber
  exact ⟨sol, hobj.trans G.cast_maxEquitableClassCard_eq_ceil_rat.symm⟩

/-- Natural embedding of an integer `M2Sol G k M` into the continuous LP relaxation. -/
def M2Sol.toRelaxed {G : SimpleGraph V} {k : ℕ} {M : ℤ} (sol : M2Sol G k M) :
    M2RelaxedSol G k (M : ℚ) where
  x u i := (sol.x u i : ℚ)
  v i := (sol.v i : ℚ)
  w i := (sol.w i : ℚ)
  x_bounds u i := bin_cast_bounds (sol.x_bin u i)
  v_bounds i := bin_cast_bounds (sol.v_bin i)
  w_bounds i := bin_cast_bounds (sol.w_bin i)
  asgnRev1 u := by exact_mod_cast sol.asgnRev1 u
  asgnRev2 hadj i := by exact_mod_cast sol.asgnRev2 hadj i
  asgnRev3 i h := by exact_mod_cast sol.asgnRev3 i h
  asgnRev4 i hk := by exact_mod_cast sol.asgnRev4 i hk
  asgnRev5 i hk hi := by exact_mod_cast sol.asgnRev5 i hk hi
  asgnRev6 i hi := by exact_mod_cast sol.asgnRev6 i hi

@[simp] theorem M2Sol.obj_toRelaxed {G : SimpleGraph V} {k : ℕ} {M : ℤ} (sol : M2Sol G k M)
    (hk : 1 ≤ k) : sol.toRelaxed.obj hk = (sol.obj hk : ℚ) := by
  simp [M2RelaxedSol.obj_def, M2Sol.obj_def, M2Sol.toRelaxed]

/-- Integer-part bound (`\lfloor \mathrm{UB} \rfloor`): any rational upper bound `ub` on the LP
relaxation of `(M2)` bounds every integer solution's objective by `⌊ub⌋`. -/
theorem M2Sol.obj_le_floor_of_relaxed_ub {G : SimpleGraph V} {k : ℕ} {M : ℤ} (hk : 1 ≤ k)
    {ub : ℚ} (hub : ∀ rsol : M2RelaxedSol G k (M : ℚ), rsol.obj hk ≤ ub)
    (sol : M2Sol G k M) : sol.obj hk ≤ ⌊ub⌋ :=
  Int.le_floor.mpr (sol.obj_toRelaxed hk ▸ hub sol.toRelaxed)

/-- Any upper bound `ub : ℚ` on the continuous LP relaxation `(M2)` (with valid `k`, `k₀`, `M`)
bounds `G.maxEquitableClassCard` by `⌊ub⌋` (`Section 4.1`, step 1). -/
theorem maxEquitableClassCard_le_floor_of_m2_relaxed_ub [Nonempty V] {G : SimpleGraph V}
    {k k₀ : ℕ} {M : ℤ} {ub : ℚ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀)
    (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M)
    (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ r : M2RelaxedSol G k (M : ℚ), r.obj hk ≤ ub) :
    (G.maxEquitableClassCard : ℤ) ≤ ⌊ub⌋ := by
  obtain ⟨sol, hobj⟩ := exists_m2Sol_obj_eq_maxEquitableClassCard hk hχk hk₀ hk₀_le hM
  exact hobj ▸ sol.obj_le_floor_of_relaxed_ub hk hub

end ModelM2

/-! ### 2. Feasibility Assignment Model `(M2P)` (Section 3.4) -/

section ModelM2P

variable {V : Type*} [Fintype V]

/-- Proper `Fin p`-coloring extracted from a solution to `(M2P)`. -/
noncomputable def M2PSol.toColoring {G : SimpleGraph V} {p : ℕ} (sol : M2PSol G p) :
    G.Coloring (Fin p) :=
  coloringOfBinary sol.x sol.w sol.x_bin sol.w_bin sol.asgnRevP1 sol.asgnRevP2

@[simp] theorem M2PSol.toColoring_eq_iff {G : SimpleGraph V} {p : ℕ} (sol : M2PSol G p)
    (u : V) (i : Fin p) : sol.toColoring u = i ↔ sol.x u i = 1 :=
  coloringOfBinary_eq_iff sol.x sol.w sol.x_bin sol.w_bin sol.asgnRevP1 sol.asgnRevP2 u i

theorem M2PSol.card_fiber_toColoring {G : SimpleGraph V} {p : ℕ} (sol : M2PSol G p)
    (i : Fin p) : (#(sol.toColoring.fiber i) : ℤ) = ∑ u : V, sol.x u i :=
  card_fiber_coloringOfBinary sol.x sol.w sol.x_bin sol.w_bin sol.asgnRevP1 sol.asgnRevP2 i

/-- For `1 ≤ p`, the induced `Fin p`-coloring of any `M2PSol G p` is equitable. -/
theorem M2PSol.isEquitable_toColoring {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p)
    (sol : M2PSol G p) : sol.toColoring.IsEquitable := by
  refine SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mp fun i j ↦ ?_
  have hi := sol.asgnRevP4 i; have hj := sol.asgnRevP5 j
  rw [← sol.card_fiber_toColoring i, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp] at hi
  rw [← sol.card_fiber_toColoring j, SimpleGraph.nat_div_eq_int_floor_rat hp] at hj
  have h1 := Int.ofNat_le.mp hi; have h2 := Int.ofNat_le.mp hj
  have hstep := ceil_div_le_div_add_one (n := Fintype.card V) hp; omega

/-- Exact feasibility characterization of model `(M2P)`: for all `1 ≤ p`,
`Nonempty (M2PSol G p) ↔ G.EquitablyColorable p`. -/
theorem nonempty_m2pSol_iff_equitablyColorable {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p) :
    Nonempty (M2PSol G p) ↔ G.EquitablyColorable p := by
  classical
  refine ⟨fun ⟨sol⟩ ↦ ⟨sol.toColoring, sol.isEquitable_toColoring hp⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hcomp := c.exists_equitable_of_isNonemptyEquitable hc.isNonemptyEquitable
  dsimp only at hcomp; obtain ⟨hle, _, c', e, hc', hfib_e, _, _⟩ := hcomp
  rw [Fintype.card_fin] at hle
  let used := Finset.univ.filter (fun i : Fin p ↦ (c.fiber i).Nonempty)
  let c'' : G.Coloring (Fin p) := SimpleGraph.Coloring.mk
    (fun u ↦ ⟨(c' u).1, lt_of_lt_of_le (c' u).2 hle⟩)
    (fun hadj heq ↦ c'.valid hadj (Fin.ext (Fin.mk.inj heq)))
  have hfib_lt : ∀ i : Fin p, (hi : i.1 < #used) → c''.fiber i = c'.fiber ⟨i.1, hi⟩ :=
    fun i hi ↦ by ext u; simp only [SimpleGraph.Coloring.mem_fiber, Fin.ext_iff]; rfl
  have hfib_ge : ∀ i : Fin p, #used ≤ i.1 → c''.fiber i = ∅ := fun i hi ↦ by
    ext u; simp only [SimpleGraph.Coloring.mem_fiber, Finset.notMem_empty, iff_false, Fin.ext_iff]
    change ¬ (c' u).1 = i.1; dsimp only [used] at hi; have hj := (c' u).2; omega
  have hc''_eq : c''.IsEquitableColoring := by
    have hc_ec := SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr hc
    have hc'_ec := SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr hc'
    intro i j
    by_cases hi : i.1 < #used
    · rw [hfib_lt i hi]
      by_cases hj : j.1 < #used
      · rw [hfib_lt j hj]; exact hc'_ec ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · rw [hfib_ge j (not_lt.mp hj), Finset.card_empty]
        obtain ⟨j₀, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show #used < Fintype.card (Fin p) by rw [Fintype.card_fin]; have := j.2; omega)
        have hj₀_empty : c.fiber j₀ = ∅ := by
          by_contra hne
          exact hj₀_not.2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, Finset.nonempty_iff_ne_empty.mpr hne⟩)
        rw [hfib_e ⟨i.1, hi⟩]
        have hle1 := hc_ec (e ⟨i.1, hi⟩).1 j₀; rw [hj₀_empty, Finset.card_empty] at hle1; exact hle1
    · rw [hfib_ge i (not_lt.mp hi), Finset.card_empty]; exact Nat.zero_le _
  let x : V → Fin p → ℤ := fun u i ↦ if c'' u = i then 1 else 0
  let w : Fin p → ℤ := fun i ↦ if i.1 < #used then 1 else 0
  have hsum_x_i : ∀ i : Fin p, ∑ u : V, x u i = (#(c''.fiber i) : ℤ) := fun i ↦ by
    rw [SimpleGraph.Coloring.fiber_def, ← sum_indicator_eq_card_filter]
  refine ⟨⟨x, w, fun u i ↦ by dsimp only [x]; split_ifs <;> simp,
    fun i ↦ by dsimp only [w]; split_ifs <;> simp, fun u ↦ by simp [x], ?_, ?_, ?_, ?_⟩⟩
  · intro u₁ u₂ hadj i
    by_cases h1 : c'' u₁ = i <;> by_cases h2 : c'' u₂ = i
    · exact absurd (h1.trans h2.symm) (c''.valid hadj)
    · have hlt_i : i.1 < #used := h1 ▸ (c' u₁).2; simp [x, w, h1, h2, hlt_i]
    · have hlt_i : i.1 < #used := h2 ▸ (c' u₂).2; simp [x, w, h1, h2, hlt_i]
    · dsimp only [x, w]; split_ifs <;> omega
  · intro i h; dsimp only [w]; split_ifs <;> omega
  · intro i; rw [hsum_x_i i, SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]
    exact Int.ofNat_le.mpr (hc''_eq.card_fiber_le_ceil_div hp i)
  · intro i; rw [hsum_x_i i, SimpleGraph.nat_div_eq_int_floor_rat hp]
    exact Int.ofNat_le.mpr (hc''_eq.div_le_card_fiber hp i)

end ModelM2P

end Papers.arxiv_2106_03409
