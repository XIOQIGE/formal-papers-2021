module

/- Source paper attribution (adapted work):
   Adapted from: Mosarof Sarkar and Shubh N. Singh, "On certain semigroups of transformations with
   an invariant set", Asian-European Journal of Mathematics 2022, arXiv:2107.00726
   (publication date 2021-07-01), https://arxiv.org/abs/2107.00726.
   Copyright (c) 2021-2022 Mosarof Sarkar and Shubh N. Singh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2107_00726.Green

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Green's $\mathcal{J}$-Relation and the $\mathcal{D} = \mathcal{J}$ Dichotomy
  (`arXiv:2107.00726`, Section 4)

Formalization of the remaining results of Section 4 of Mosarof Sarkar and Shubh N. Singh, *On
certain semigroups of transformations with an invariant set* (*Asian-European Journal of
Mathematics* 2022, `arXiv:2107.00726`): characterizations of $\le_{\mathcal{J}}$ and $\mathcal{J}$
on `Semigroup.surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$), the explicit $\mathbb{N}$
counterexample separating $\mathcal{J}$ and $\mathcal{D}$, and the finiteness dichotomy
$\mathcal{D} = \mathcal{J} \iff Y.\mathrm{Finite}$, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_00726.exists_mul_mul_eq_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.greenJ_surjectiveInvariantEndOp_iff`: characterizations of two-sided
  divisibility and $\mathcal{J}$ on $\overline{\Omega}(X, Y)$ (Lemma 4.9, Theorem 4.10).
- `Papers.arxiv_2107_00726.exampleNatF`, `Papers.arxiv_2107_00726.exampleNatG`,
  `Papers.arxiv_2107_00726.exampleNatAlpha`, `Papers.arxiv_2107_00726.exampleNatBeta`,
  `Papers.arxiv_2107_00726.exampleNat_greenJ_and_not_greenD`: explicit $\mathbb{N}$
  counterexample showing $\mathcal{D} \ne \mathcal{J}$ when $Y$ is infinite (Example 4.11).
- `Papers.arxiv_2107_00726.greenD_eq_greenJ_surjectiveInvariantEndOp_iff_finite`,
  `Papers.arxiv_2107_00726.greenD_eq_greenJ_surjectiveInvariantEndOp_iff_surjectiveEndOp`:
  characterizations of when $\mathcal{D} = \mathcal{J}$ on $\overline{\Omega}(X, Y)$ (Theorem 4.12,
  Corollary 4.13).

## Source correspondence

- `main.tex` (`arXiv:2107.00726`):
  - Lemma 4.9 (``, lines 581–640):
    `exists_mul_mul_eq_surjectiveInvariantEndOp_iff`
  - Theorem 4.10 (``, lines 643–651): `greenJ_surjectiveInvariantEndOp_iff`
  - Example 4.11 (unlabelled, lines 657–694): `exampleNatF`, `exampleNatG`, `exampleNatAlpha`,
    `exampleNatBeta`, `exampleNat_greenJ_and_not_greenD`
  - Theorem 4.12 (``, lines 700–728):
    `greenD_eq_greenJ_surjectiveInvariantEndOp_iff_finite`
  - Corollary 4.13 (unlabelled, lines 734–736):
    `greenD_eq_greenJ_surjectiveInvariantEndOp_iff_surjectiveEndOp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00726

open Semigroup

section GreenJ

private lemma image_eq_self_of_surjectiveEndOp {X : Type*} {Y : Set X} (γ : surjectiveEndOp Y)
    {h : X → X} (hh : ∀ x : X, ∀ hx : x ∈ Y, h x = (γ.1.unop ⟨x, hx⟩).1) : h '' Y = Y := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hh x hx]
    exact (γ.1.unop ⟨x, hx⟩).2
  · obtain ⟨⟨x, hx⟩, hxy⟩ := γ.2 ⟨y, hy⟩
    exact ⟨x, hx, (hh x hx).trans (congrArg Subtype.val hxy)⟩

private lemma surjective_of_nonempty_of_mk_le.{u} {A B : Type u} (_hA : Nonempty A)
    (hcard : Cardinal.mk A ≤ Cardinal.mk B) :
    ∃ φ : B → A, Function.Surjective φ := by
  classical
  obtain ⟨ι⟩ := (Cardinal.le_def A B).mp hcard
  let a₀ : A := Classical.arbitrary A
  let φ : B → A := fun b ↦ if hb : ∃ a : A, ι a = b then Classical.choose hb else a₀
  refine ⟨φ, fun a ↦ ⟨ι a, ?_⟩⟩
  have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
  have hch : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
  simp only [φ, dite_eq_left hex, hch]

/-- Lemma 4.9: in `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$),
`∃ γ δ, γ * β * δ = α` holds iff `#(range α \ Y) ≤ #(range β \ Y)` and there exists a
$Y$-indexed partition `P` satisfying the fiber-sum inequality for `restrictHom α` and
`restrictHom β`. -/
theorem exists_mul_mul_eq_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    (∃ γ δ : surjectiveInvariantEndOp X Y, γ * β * δ = α) ↔
      Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
        ∃ P : Y → Set Y, IsIndexedPartition P ∧
          ∀ y : Y,
            Cardinal.sum (fun w : P y ↦
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) := by
  classical
  let ι : surjectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (surjectiveInvariantEndOp_le_invariantEndOp X Y)
  let αf : X → X := α.1.unop
  let βf : X → X := β.1.unop
  refine ⟨?_, fun ⟨hcard, hP⟩ ↦ ?_⟩
  · rintro ⟨γ, δ, hcomp⟩
    have hJ_T : GreenJLE (ι α) (ι β) :=
      greenJLE_monoid_iff.mpr ⟨ι γ, ι δ, congrArg ι hcomp⟩
    have hJ_Y : GreenJLE (surjectiveInvariantEndOp.restrictHom α)
        (surjectiveInvariantEndOp.restrictHom β) :=
      greenJLE_monoid_iff.mpr
        ⟨surjectiveInvariantEndOp.restrictHom γ, surjectiveInvariantEndOp.restrictHom δ, by
          rw [← map_mul, ← map_mul, hcomp]⟩
    exact ⟨invariantEndOp_greenJLE_card_sdiff hJ_T, surjectiveEndOp_greenJLE_iff.mp hJ_Y⟩
  · obtain ⟨γY, δY, hY⟩ := greenJLE_monoid_iff.mp (surjectiveEndOp_greenJLE_iff.mpr hP)
    have hY_comp : ∀ y : Y, (δY.1.unop ((surjectiveInvariantEndOp.restrictHom β).1.unop
        (γY.1.unop y))).1 = αf y.1 := fun y ↦
      congrArg Subtype.val (congrArg (fun η : surjectiveEndOp Y ↦ η.1.unop y) hY)
    have hY_pre : ∀ x : X, αf x ∈ Y → ∃ x' : Y, αf x'.1 = αf x := fun x hx ↦ by
      obtain ⟨w, hw, hwEq⟩ := α.2.symm ▸ hx
      exact ⟨⟨w, hw⟩, hwEq⟩
    by_cases hne : (Set.range αf \ Y).Nonempty
    · obtain ⟨ψ, hψ_surj⟩ := surjective_of_nonempty_of_mk_le hne.to_subtype hcard
      let u : X → X := fun x ↦
        if hx : x ∈ Y then (γY.1.unop ⟨x, hx⟩).1
        else if hαx : αf x ∈ Y then (γY.1.unop (Classical.choose (hY_pre x hαx))).1
        else Classical.choose (Classical.choose (hψ_surj ⟨αf x, ⟨x, rfl⟩, hαx⟩)).2.1
      let v : X → X := fun z ↦
        if hz : z ∈ Y then (δY.1.unop ⟨z, hz⟩).1
        else if hzR : z ∈ Set.range βf \ Y then (ψ ⟨z, hzR⟩).1
        else z
      have hu_img : u '' Y = Y :=
        image_eq_self_of_surjectiveEndOp γY fun x hx ↦ by simp only [u, dite_eq_left hx]
      have hv_img : v '' Y = Y :=
        image_eq_self_of_surjectiveEndOp δY fun z hz ↦ by simp only [v, dite_eq_left hz]
      refine ⟨mkSurjectiveInvariantEndOp u hu_img, mkSurjectiveInvariantEndOp v hv_img,
        surjectiveInvariantEndOp_ext fun x ↦ ?_⟩
      change v (βf (u x)) = αf x
      by_cases hx : x ∈ Y
      · have hu_eq : u x = (γY.1.unop ⟨x, hx⟩).1 := by simp only [u, dite_eq_left hx]
        have hβu : βf (u x) ∈ Y :=
          hu_eq ▸ (surjectiveInvariantEndOp_le_invariantEndOp X Y β.2) (γY.1.unop ⟨x, hx⟩).2
        simp only [v, dite_eq_left hβu]
        have hsub : (⟨βf (u x), hβu⟩ : Y) =
            (surjectiveInvariantEndOp.restrictHom β).1.unop (γY.1.unop ⟨x, hx⟩) :=
          Subtype.ext (congrArg βf hu_eq)
        rw [hsub]
        exact hY_comp ⟨x, hx⟩
      · by_cases hαx : αf x ∈ Y
        · have hu_eq : u x = (γY.1.unop (Classical.choose (hY_pre x hαx))).1 := by
            simp only [u, hx, ↓reduceDIte, dite_eq_left hαx]
          have hβu : βf (u x) ∈ Y :=
            hu_eq ▸ (surjectiveInvariantEndOp_le_invariantEndOp X Y β.2)
              (γY.1.unop (Classical.choose (hY_pre x hαx))).2
          simp only [v, dite_eq_left hβu]
          have hsub : (⟨βf (u x), hβu⟩ : Y) =
              (surjectiveInvariantEndOp.restrictHom β).1.unop
                (γY.1.unop (Classical.choose (hY_pre x hαx))) :=
            Subtype.ext (congrArg βf hu_eq)
          rw [hsub]
          exact (hY_comp _).trans (Classical.choose_spec (hY_pre x hαx))
        · let hex := hψ_surj ⟨αf x, ⟨x, rfl⟩, hαx⟩
          let w := Classical.choose hex
          have hw : ψ w = ⟨αf x, ⟨x, rfl⟩, hαx⟩ := Classical.choose_spec hex
          have ha : βf (Classical.choose w.2.1) = w.1 := Classical.choose_spec w.2.1
          have hu_eq : u x = Classical.choose w.2.1 := by
            simp only [u, hx, hαx, ↓reduceDIte]
          have hβu : βf (u x) = w.1 := hu_eq ▸ ha
          have hw_notY : w.1 ∉ Y := w.2.2
          have hw_mem : w.1 ∈ Set.range βf \ Y := w.2
          simp only [hβu, v, hw_notY, ↓reduceDIte, dite_eq_left hw_mem, Subtype.coe_eta]
          exact congrArg Subtype.val hw
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsubY : ∀ x : X, αf x ∈ Y := fun x ↦ by_contra fun hnY ↦ by
        have hmem : αf x ∈ (∅ : Set X) := hne ▸ ⟨⟨x, rfl⟩, hnY⟩
        exact hmem
      let u : X → X := fun x ↦
        if hx : x ∈ Y then (γY.1.unop ⟨x, hx⟩).1
        else (γY.1.unop (Classical.choose (hY_pre x (hsubY x)))).1
      let v : X → X := fun z ↦ if hz : z ∈ Y then (δY.1.unop ⟨z, hz⟩).1 else z
      have hu_img : u '' Y = Y :=
        image_eq_self_of_surjectiveEndOp γY fun x hx ↦ by simp only [u, dite_eq_left hx]
      have hv_img : v '' Y = Y :=
        image_eq_self_of_surjectiveEndOp δY fun z hz ↦ by simp only [v, dite_eq_left hz]
      refine ⟨mkSurjectiveInvariantEndOp u hu_img, mkSurjectiveInvariantEndOp v hv_img,
        surjectiveInvariantEndOp_ext fun x ↦ ?_⟩
      change v (βf (u x)) = αf x
      by_cases hx : x ∈ Y
      · have hu_eq : u x = (γY.1.unop ⟨x, hx⟩).1 := by simp only [u, dite_eq_left hx]
        have hβu : βf (u x) ∈ Y :=
          hu_eq ▸ (surjectiveInvariantEndOp_le_invariantEndOp X Y β.2) (γY.1.unop ⟨x, hx⟩).2
        simp only [v, dite_eq_left hβu]
        have hsub : (⟨βf (u x), hβu⟩ : Y) =
            (surjectiveInvariantEndOp.restrictHom β).1.unop (γY.1.unop ⟨x, hx⟩) :=
          Subtype.ext (congrArg βf hu_eq)
        rw [hsub]
        exact hY_comp ⟨x, hx⟩
      · have hu_eq : u x = (γY.1.unop (Classical.choose (hY_pre x (hsubY x)))).1 := by
          simp only [u, hx, ↓reduceDIte]
        have hβu : βf (u x) ∈ Y :=
          hu_eq ▸ (surjectiveInvariantEndOp_le_invariantEndOp X Y β.2)
            (γY.1.unop (Classical.choose (hY_pre x (hsubY x)))).2
        simp only [v, dite_eq_left hβu]
        have hsub : (⟨βf (u x), hβu⟩ : Y) =
            (surjectiveInvariantEndOp.restrictHom β).1.unop
              (γY.1.unop (Classical.choose (hY_pre x (hsubY x)))) :=
          Subtype.ext (congrArg βf hu_eq)
        rw [hsub]
        exact (hY_comp _).trans (Classical.choose_spec (hY_pre x (hsubY x)))

/-- Theorem 4.10: Green's $\mathcal{J}$-relation on `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) holds iff `#(range α \ Y) = #(range β \ Y)` and both directions admit
$Y$-indexed partitions satisfying the fiber-sum inequalities. -/
theorem greenJ_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    GreenJ α β ↔
      Cardinal.mk ↥(Set.range α.1.unop \ Y) = Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
        (∃ P : Y → Set Y, IsIndexedPartition P ∧
          ∀ y : Y,
            Cardinal.sum (fun w : P y ↦
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y})) ∧
        (∃ Q : Y → Set Y, IsIndexedPartition Q ∧
          ∀ y : Y,
            Cardinal.sum (fun w : Q y ↦
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {w.1})) ≤
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {y})) := by
  rw [greenJ_iff, greenJLE_monoid_iff, greenJLE_monoid_iff,
    exists_mul_mul_eq_surjectiveInvariantEndOp_iff,
    exists_mul_mul_eq_surjectiveInvariantEndOp_iff, le_antisymm_iff]
  tauto

end GreenJ

section CounterexampleAndDichotomy

/-- Explicit self-map on `ℕ` separating $\mathcal{J}$ from $\mathcal{D}$ in
$\overline{\Omega}(\mathbb{N}, \{n \in \mathbb{N} \mid 0 < n\})$: sends `0` and odd naturals to
`1`, and nonzero even naturals `n` to `n / 2 + 1`. -/
def exampleNatF (n : ℕ) : ℕ := if n = 0 ∨ n % 2 = 1 then 1 else n / 2 + 1

/-- Companion explicit self-map on `ℕ` separating $\mathcal{J}$ from $\mathcal{D}$ in
$\overline{\Omega}(\mathbb{N}, \{n \in \mathbb{N} \mid 0 < n\})$: sends nonzero `n ≡ 1 (mod 4)` to
`1`, `0` and `n ≡ 3 (mod 4)` to `2`, and nonzero even naturals `n` to `n / 2 + 2`. -/
def exampleNatG (n : ℕ) : ℕ :=
  if n ≠ 0 ∧ n % 4 = 1 then 1 else if n = 0 ∨ n % 4 = 3 then 2 else n / 2 + 2

/-- The map `exampleNatF` viewed as an element of
`surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n}`. -/
def exampleNatAlpha : surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n} :=
  mkSurjectiveInvariantEndOp exampleNatF (by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, _, rfl⟩
      by_cases hx : x = 0 ∨ x % 2 = 1 <;> simp [exampleNatF, hx]
    · have hypos : 0 < y := hy
      by_cases hy1 : y = 1
      · subst hy1; exact ⟨1, by decide, by simp [exampleNatF]⟩
      · refine ⟨2 * (y - 1), show 0 < 2 * (y - 1) by omega, ?_⟩
        have hc : ¬ (2 * (y - 1) = 0 ∨ 2 * (y - 1) % 2 = 1) := by omega
        simp only [exampleNatF, hc, ↓reduceIte]
        omega)

/-- The map `exampleNatG` viewed as an element of
`surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n}`. -/
def exampleNatBeta : surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n} :=
  mkSurjectiveInvariantEndOp exampleNatG (by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, _, rfl⟩
      by_cases h1 : x ≠ 0 ∧ x % 4 = 1
      · simp [exampleNatG, h1]
      · by_cases h2 : x = 0 ∨ x % 4 = 3 <;> simp [exampleNatG, h1, h2]
    · have hypos : 0 < y := hy
      by_cases hy1 : y = 1
      · subst hy1; exact ⟨1, by decide, by simp [exampleNatG]⟩
      · by_cases hy2 : y = 2
        · subst hy2; exact ⟨3, by decide, by simp [exampleNatG]⟩
        · refine ⟨2 * (y - 2), show 0 < 2 * (y - 2) by omega, ?_⟩
          have h1 : ¬ (2 * (y - 2) ≠ 0 ∧ 2 * (y - 2) % 4 = 1) := by omega
          have h2 : ¬ (2 * (y - 2) = 0 ∨ 2 * (y - 2) % 4 = 3) := by omega
          simp only [exampleNatG, h1, h2, ↓reduceIte]
          omega)

private lemma cardinal_mk_fiber_pos_eq_aleph0 {φ : ℕ → ℕ}
    (r : {n : ℕ | 0 < n} → {n : ℕ | 0 < n}) (hr : ∀ x : {n : ℕ | 0 < n}, (r x).1 = φ x.1)
    (y : {n : ℕ | 0 < n}) (ι : ℕ → {n : ℕ | 0 < n})
    (hι_inj : Function.Injective ι) (hι_eq : ∀ k : ℕ, φ (ι k).1 = y.1) :
    Cardinal.mk ↑(r ⁻¹' {y}) = Cardinal.aleph0 := by
  refine le_antisymm (Cardinal.mk_le_of_injective Subtype.coe_injective |>.trans (by simp)) ?_
  let ψ : ℕ → ↑(r ⁻¹' {y}) := fun k ↦ ⟨ι k, Subtype.ext ((hr (ι k)).trans (hι_eq k))⟩
  have hψ : Function.Injective ψ := fun k₁ k₂ hk ↦
    hι_inj (congrArg Subtype.val hk)
  simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hψ

private lemma exampleNat_card_sum_pair_eq_aleph0.{u} {X : Type u} {f : X → Cardinal.{u}}
    (hf : ∀ w, f w ≤ Cardinal.aleph0) {p₁ p₂ : X} (hne : p₁ ≠ p₂) :
    Cardinal.sum (fun w : ({p₁, p₂} : Set X) ↦ f w.1) ≤ Cardinal.aleph0 := by
  have hsub : ∀ w : ({p₁, p₂} : Set X), f w.1 ≤ Cardinal.aleph0 := fun w ↦ hf w.1
  have hle : Cardinal.sum (fun w : ({p₁, p₂} : Set X) ↦ f w.1) ≤
      Cardinal.sum (fun _ : ({p₁, p₂} : Set X) ↦ Cardinal.aleph0) :=
    Cardinal.sum_le_sum _ _ hsub
  rw [Cardinal.sum_const'] at hle
  have hcard2 : Cardinal.mk ↑({p₁, p₂} : Set X) = 2 := by
    rw [Cardinal.mk_insert (fun h ↦ hne (Set.mem_singleton_iff.mp h)), Cardinal.mk_singleton]
    norm_num
  rw [hcard2] at hle
  exact hle.trans (Cardinal.mul_le_of_le le_rfl Cardinal.natCast_lt_aleph0.le le_rfl)

private lemma exampleNat_card_sum_singleton_eq.{u} {X : Type u} (f : X → Cardinal.{u}) (z : X) :
    Cardinal.sum (fun w : ({z} : Set X) ↦ f w.1) = f z := by
  have heq : Cardinal.sum (fun w : ({z} : Set X) ↦ f w.1) =
      Cardinal.mk (Σ w : ({z} : Set X), Quotient.out (f w.1)) := by
    rw [Cardinal.mk_sigma]
    exact congrArg Cardinal.sum (funext fun w ↦ (Cardinal.mk_out _).symm)
  let eqv : (Σ w : ({z} : Set X), Quotient.out (f w.1)) ≃ Quotient.out (f z) :=
    { toFun := fun ⟨⟨_, hw⟩, a⟩ ↦ (Set.mem_singleton_iff.mp hw) ▸ a
      invFun := fun a ↦ ⟨⟨z, rfl⟩, a⟩
      left_inv := fun ⟨⟨_, hw⟩, _⟩ ↦ by obtain rfl := Set.mem_singleton_iff.mp hw; rfl
      right_inv := fun _ ↦ rfl }
  rw [heq, Cardinal.mk_congr eqv, Cardinal.mk_out]

/-- Example 4.11: the explicit pair `(exampleNatAlpha, exampleNatBeta)` in
`surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n}` is $\mathcal{J}$-related yet not
$\mathcal{D}$-related. -/
theorem exampleNat_greenJ_and_not_greenD :
    GreenJ exampleNatAlpha exampleNatBeta ∧ ¬ GreenD exampleNatAlpha exampleNatBeta := by
  let Y : Set ℕ := {n : ℕ | 0 < n}
  let rα : Y → Y := (surjectiveInvariantEndOp.restrictHom exampleNatAlpha).1.unop
  let rβ : Y → Y := (surjectiveInvariantEndOp.restrictHom exampleNatBeta).1.unop
  have hrα : ∀ x : Y, (rα x).1 = exampleNatF x.1 := fun x ↦
    (surjectiveInvariantEndOp.restrictHom_apply_unop exampleNatAlpha x).trans
      (mkSurjectiveInvariantEndOp_unop exampleNatF _ x.1)
  have hrβ : ∀ x : Y, (rβ x).1 = exampleNatG x.1 := fun x ↦
    (surjectiveInvariantEndOp.restrictHom_apply_unop exampleNatBeta x).trans
      (mkSurjectiveInvariantEndOp_unop exampleNatG _ x.1)
  have hf_sub : Set.range exampleNatAlpha.1.unop \ Y = ∅ :=
    Set.sdiff_eq_empty.mpr fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      change exampleNatF x ∈ Y
      by_cases hx1 : x = 0 ∨ x % 2 = 1 <;> simp [exampleNatF, Y, hx1]
  have hg_sub : Set.range exampleNatBeta.1.unop \ Y = ∅ := Set.sdiff_eq_empty.mpr fun _ ⟨x, hx⟩ ↦ by
    rw [← hx]
    change exampleNatG x ∈ Y
    by_cases h1 : x ≠ 0 ∧ x % 4 = 1
    · simp [exampleNatG, Y, h1]
    · by_cases h2 : x = 0 ∨ x % 4 = 3 <;> simp [exampleNatG, Y, h1, h2]
  have hα_1 : Cardinal.mk ↑(rα ⁻¹' {⟨1, by decide⟩}) = Cardinal.aleph0 :=
    cardinal_mk_fiber_pos_eq_aleph0 rα hrα ⟨1, by decide⟩
      (fun k ↦ ⟨2 * k + 1, by simp only [Set.mem_ofPred_eq]; omega⟩)
      (fun _ _ h ↦ by have hv := congrArg Subtype.val h; dsimp only at hv; omega)
      (fun k ↦ by
        have hcond : 2 * k + 1 = 0 ∨ (2 * k + 1) % 2 = 1 := Or.inr (by omega)
        simp only [exampleNatF, hcond, ↓reduceIte])
  have hβ_1 : Cardinal.mk ↑(rβ ⁻¹' {⟨1, by decide⟩}) = Cardinal.aleph0 :=
    cardinal_mk_fiber_pos_eq_aleph0 rβ hrβ ⟨1, by decide⟩
      (fun k ↦ ⟨4 * k + 1, by simp only [Set.mem_ofPred_eq]; omega⟩)
      (fun _ _ h ↦ by have hv := congrArg Subtype.val h; dsimp only at hv; omega)
      (fun k ↦ by simp only [exampleNatG]; split_ifs <;> omega)
  have hβ_2 : Cardinal.mk ↑(rβ ⁻¹' {⟨2, by decide⟩}) = Cardinal.aleph0 :=
    cardinal_mk_fiber_pos_eq_aleph0 rβ hrβ ⟨2, by decide⟩
      (fun k ↦ ⟨4 * k + 3, by simp only [Set.mem_ofPred_eq]; omega⟩)
      (fun _ _ h ↦ by have hv := congrArg Subtype.val h; dsimp only at hv; omega)
      (fun k ↦ by simp only [exampleNatG]; split_ifs <;> omega)
  have hα_ge2 : ∀ y : Y, y.1 ≥ 2 → Cardinal.mk ↑(rα ⁻¹' {y}) = 1 := by
    rintro ⟨y, hy⟩ (hy2 : y ≥ 2)
    have hpre : rα ⁻¹' {⟨y, hy⟩} = {⟨2 * (y - 1), show 0 < 2 * (y - 1) by omega⟩} := by
      ext ⟨x, hx⟩
      have hxpos : 0 < x := hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      change (rα ⟨x, hx⟩).1 = y ↔ x = 2 * (y - 1)
      rw [hrα ⟨x, hx⟩]
      simp only [exampleNatF]
      split_ifs <;> omega
    rw [hpre, Cardinal.mk_singleton]
  have hβ_ge3 : ∀ y : Y, y.1 ≥ 3 → Cardinal.mk ↑(rβ ⁻¹' {y}) = 1 := by
    rintro ⟨y, hy⟩ (hy3 : y ≥ 3)
    have hpre : rβ ⁻¹' {⟨y, hy⟩} = {⟨2 * (y - 2), show 0 < 2 * (y - 2) by omega⟩} := by
      ext ⟨x, hx⟩
      have hxpos : 0 < x := hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      change (rβ ⟨x, hx⟩).1 = y ↔ x = 2 * (y - 2)
      rw [hrβ ⟨x, hx⟩]
      simp only [exampleNatG]
      split_ifs <;> omega
    rw [hpre, Cardinal.mk_singleton]
  refine ⟨greenJ_surjectiveInvariantEndOp_iff.mpr ⟨?_, ?_, ?_⟩, fun hD ↦ ?_⟩
  · rw [hf_sub, hg_sub]
  · let P : Y → Set Y := fun y ↦
      if y.1 = 1 then {⟨1, by decide⟩, ⟨2, by decide⟩}
      else {⟨y.1 + 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩}
    have hP : IsIndexedPartition P := by
      refine isIndexedPartition_iff.mpr
        ⟨fun y ↦ ?_, fun y₁ y₂ hne ↦ ?_, Set.eq_univ_of_forall fun w ↦ ?_⟩
      · by_cases hy1 : y.1 = 1
        · exact ⟨⟨1, by decide⟩, by simp only [P, hy1, ↓reduceIte, Set.mem_insert_iff,
            Set.mem_singleton_iff, true_or]⟩
        · exact ⟨⟨y.1 + 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩, by simp [P, hy1]⟩
      · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        by_cases h₁ : y₁.1 = 1 <;> by_cases h₂ : y₂.1 = 1
        · exact hne (Subtype.ext (h₁.trans h₂.symm))
        · simp only [P, h₁, ↓reduceIte, h₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
          have hwv := hw₁.imp (congrArg Subtype.val) (congrArg Subtype.val)
          have hwv2 := congrArg Subtype.val hw₂
          have hy2pos : 0 < y₂.1 := y₂.2
          dsimp only at hwv hwv2
          omega
        · simp only [P, h₁, ↓reduceIte, h₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
          have hwv := congrArg Subtype.val hw₁
          have hwv2 := hw₂.imp (congrArg Subtype.val) (congrArg Subtype.val)
          have hy1pos : 0 < y₁.1 := y₁.2
          dsimp only at hwv hwv2
          omega
        · simp only [P, h₁, ↓reduceIte, h₂, Set.mem_singleton_iff] at hw₁ hw₂
          have heq := congrArg Subtype.val (hw₁.symm.trans hw₂)
          dsimp only at heq
          exact hne (Subtype.ext (by omega))
      · by_cases hw1 : w.1 ≤ 2
        · refine Set.mem_iUnion.mpr ⟨⟨1, by decide⟩, ?_⟩
          have hwpos : 0 < w.1 := w.2
          have hw12 : w.1 = 1 ∨ w.1 = 2 := by omega
          simpa only [P, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
            using hw12
        · refine Set.mem_iUnion.mpr ⟨⟨w.1 - 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩, ?_⟩
          have hne1 : w.1 - 1 ≠ 1 := by omega
          simp only [P, hne1, ↓reduceIte, Set.mem_singleton_iff, Subtype.ext_iff]
          omega
    refine ⟨P, hP, fun y ↦ ?_⟩
    by_cases hy1 : y.1 = 1
    · have hy_eq : y = ⟨1, by decide⟩ := Subtype.ext hy1
      have hPy : P y = {⟨1, by decide⟩, ⟨2, by decide⟩} := by simp [P, hy1]
      have hne12 : (⟨1, by decide⟩ : Y) ≠ ⟨2, by decide⟩ := fun h ↦ by
        have hval := congrArg Subtype.val h
        dsimp only at hval
        omega
      change Cardinal.sum (fun w : P y ↦ Cardinal.mk ↑(rβ ⁻¹' {w.1})) ≤
        Cardinal.mk ↑(rα ⁻¹' {y})
      rw [hPy]
      refine (exampleNat_card_sum_pair_eq_aleph0 (f := fun x : Y ↦ Cardinal.mk ↑(rβ ⁻¹' {x}))
        (fun w ↦ (Cardinal.mk_le_of_injective (f := fun a : ↑(rβ ⁻¹' {w}) ↦ a.1.1)
          fun a b h ↦ Subtype.ext (Subtype.ext h)).trans (by simp)) hne12).trans ?_
      rw [hy_eq, hα_1]
    · have hPy : P y = {⟨y.1 + 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩} := by simp [P, hy1]
      have hypos : 0 < y.1 := y.2
      have hy2 : y.1 ≥ 2 := by omega
      change Cardinal.sum (fun w : P y ↦ Cardinal.mk ↑(rβ ⁻¹' {w.1})) ≤
        Cardinal.mk ↑(rα ⁻¹' {y})
      rw [hPy, exampleNat_card_sum_singleton_eq (fun x : Y ↦ Cardinal.mk ↑(rβ ⁻¹' {x})),
        hβ_ge3 ⟨y.1 + 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩ (by dsimp only; omega),
        hα_ge2 y hy2]
  · refine ⟨fun y ↦ {y}, isIndexedPartition_singleton Y, fun y ↦ ?_⟩
    change Cardinal.sum (fun w : ({y} : Set Y) ↦ Cardinal.mk ↑(rα ⁻¹' {w.1})) ≤
      Cardinal.mk ↑(rβ ⁻¹' {y})
    rw [exampleNat_card_sum_singleton_eq (fun x : Y ↦ Cardinal.mk ↑(rα ⁻¹' {x}))]
    by_cases hy1 : y.1 = 1
    · have hy_eq : y = ⟨1, by decide⟩ := Subtype.ext hy1
      rw [hy_eq, hα_1, hβ_1]
    · have hypos : 0 < y.1 := y.2
      have hy2 : y.1 ≥ 2 := by omega
      rw [hα_ge2 y hy2]
      by_cases hy2' : y.1 = 2
      · have hy_eq : y = ⟨2, by decide⟩ := Subtype.ext hy2'
        rw [hy_eq, hβ_2]
        exact Cardinal.one_lt_aleph0.le
      · rw [hβ_ge3 y (by omega)]
  · obtain ⟨π, hπ⟩ := (greenD_surjectiveInvariantEndOp_iff.mp hD).2
    let p1 : Y := ⟨1, by decide⟩
    let p2 : Y := ⟨2, by decide⟩
    have hq1_eq : π.symm p1 = p1 := by
      by_contra hne
      have h1 : (π.symm p1).1 ≠ 1 := fun h ↦ hne (Subtype.ext h)
      have hpos : 0 < (π.symm p1).1 := (π.symm p1).2
      have hcard := hπ (π.symm p1)
      change Cardinal.mk ↑(rα ⁻¹' {π.symm p1}) = Cardinal.mk ↑(rβ ⁻¹' {π (π.symm p1)}) at hcard
      rw [hα_ge2 _ (by omega), π.apply_symm_apply, hβ_1] at hcard
      exact Cardinal.one_lt_aleph0.ne hcard
    have hq2_eq : π.symm p2 = p1 := by
      by_contra hne
      have h1 : (π.symm p2).1 ≠ 1 := fun h ↦ hne (Subtype.ext h)
      have hpos : 0 < (π.symm p2).1 := (π.symm p2).2
      have hcard := hπ (π.symm p2)
      change Cardinal.mk ↑(rα ⁻¹' {π.symm p2}) = Cardinal.mk ↑(rβ ⁻¹' {π (π.symm p2)}) at hcard
      rw [hα_ge2 _ (by omega), π.apply_symm_apply, hβ_2] at hcard
      exact Cardinal.one_lt_aleph0.ne hcard
    have h12 : (1 : ℕ) = 2 := congrArg Subtype.val (π.symm.injective (hq1_eq.trans hq2_eq.symm))
    omega

/-- Theorem 4.12: Green's relations $\mathcal{D}$ and $\mathcal{J}$ coincide on
`surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) if and only if `Y` is finite. -/
theorem greenD_eq_greenJ_surjectiveInvariantEndOp_iff_finite (X : Type*) (Y : Set X) :
    (∀ α β : surjectiveInvariantEndOp X Y, GreenD α β ↔ GreenJ α β) ↔ Y.Finite := by
  classical
  refine ⟨fun hDJ ↦ ?_, fun hfin α β ↦ ?_⟩
  · by_contra hnotfin
    have hinfY : Infinite Y := Set.infinite_coe_iff.mpr hnotfin
    obtain ⟨γ₁, γ₂, hJ_Y, hnD_Y⟩ := exists_greenJ_and_not_greenD_surjectiveEndOp (X := Y)
    let y₀ : Y := Classical.arbitrary Y
    let f₁ : X → X := fun x ↦ if hx : x ∈ Y then (γ₁.1.unop ⟨x, hx⟩).1 else y₀.1
    let f₂ : X → X := fun x ↦ if hx : x ∈ Y then (γ₂.1.unop ⟨x, hx⟩).1 else y₀.1
    have hf₁_img : f₁ '' Y = Y :=
      image_eq_self_of_surjectiveEndOp γ₁ fun x hx ↦ by simp only [f₁, dite_eq_left hx]
    have hf₂_img : f₂ '' Y = Y :=
      image_eq_self_of_surjectiveEndOp γ₂ fun x hx ↦ by simp only [f₂, dite_eq_left hx]
    let α₁ : surjectiveInvariantEndOp X Y := mkSurjectiveInvariantEndOp f₁ hf₁_img
    let α₂ : surjectiveInvariantEndOp X Y := mkSurjectiveInvariantEndOp f₂ hf₂_img
    have hres₁ : surjectiveInvariantEndOp.restrictHom α₁ = γ₁ := surjectiveEndOp_ext fun ⟨x, hx⟩ ↦
      Subtype.ext (by simp only [surjectiveInvariantEndOp.restrictHom_apply_unop, α₁,
        mkSurjectiveInvariantEndOp_unop, f₁, dite_eq_left hx])
    have hres₂ : surjectiveInvariantEndOp.restrictHom α₂ = γ₂ := surjectiveEndOp_ext fun ⟨x, hx⟩ ↦
      Subtype.ext (by simp only [surjectiveInvariantEndOp.restrictHom_apply_unop, α₂,
        mkSurjectiveInvariantEndOp_unop, f₂, dite_eq_left hx])
    have hr₁_sub : Set.range α₁.1.unop \ Y = ∅ := Set.sdiff_eq_empty.mpr fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      by_cases hxY : x ∈ Y
      · simp only [α₁, mkSurjectiveInvariantEndOp_unop, f₁, dite_eq_left hxY]
        exact (γ₁.1.unop ⟨x, hxY⟩).2
      · simp only [α₁, mkSurjectiveInvariantEndOp_unop, f₁, hxY, ↓reduceDIte]
        exact y₀.2
    have hr₂_sub : Set.range α₂.1.unop \ Y = ∅ := Set.sdiff_eq_empty.mpr fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      by_cases hxY : x ∈ Y
      · simp only [α₂, mkSurjectiveInvariantEndOp_unop, f₂, dite_eq_left hxY]
        exact (γ₂.1.unop ⟨x, hxY⟩).2
      · simp only [α₂, mkSurjectiveInvariantEndOp_unop, f₂, hxY, ↓reduceDIte]
        exact y₀.2
    obtain ⟨hP₁, hP₂⟩ := surjectiveEndOp_greenJ_iff.mp hJ_Y
    have hJ_X : GreenJ α₁ α₂ := greenJ_surjectiveInvariantEndOp_iff.mpr
      ⟨by rw [hr₁_sub, hr₂_sub], by simpa only [hres₁, hres₂] using hP₁,
        by simpa only [hres₁, hres₂] using hP₂⟩
    have hD_X : GreenD α₁ α₂ := (hDJ α₁ α₂).mpr hJ_X
    have hD_Y : GreenD γ₁ γ₂ := by
      rw [← hres₁, ← hres₂]
      exact greenD_restrictHom hD_X
    exact hnD_Y hD_Y
  · have hEq : bijectiveInvariantEndOp X Y = surjectiveInvariantEndOp X Y :=
      bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff_finite.mpr hfin
    let e : surjectiveInvariantEndOp X Y ≃* bijectiveInvariantEndOp X Y :=
      { toFun := fun α ↦ ⟨α.1, by rw [hEq]; exact α.2⟩
        invFun := fun α ↦ ⟨α.1, by rw [← hEq]; exact α.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [← e.greenD_iff, ← e.greenJ_iff]
    exact bijectiveInvariantEndOp_greenD_iff_greenJ (e α) (e β)

/-- Corollary 4.13: Green's relations $\mathcal{D}$ and $\mathcal{J}$ coincide on
`surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) if and only if they coincide on
`surjectiveEndOp Y` ($\Omega(Y)$). -/
theorem greenD_eq_greenJ_surjectiveInvariantEndOp_iff_surjectiveEndOp (X : Type*) (Y : Set X) :
    (∀ α β : surjectiveInvariantEndOp X Y, GreenD α β ↔ GreenJ α β) ↔
      (∀ α β : surjectiveEndOp Y, GreenD α β ↔ GreenJ α β) := by
  rw [greenD_eq_greenJ_surjectiveInvariantEndOp_iff_finite,
    surjectiveEndOp_greenD_iff_greenJ_iff_finite, Set.finite_coe_iff]

end CounterexampleAndDichotomy

end Papers.arxiv_2107_00726
