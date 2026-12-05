module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BraceletPattern
public import Papers.arxiv_2108_12483.Realizability
public import Papers.arxiv_2108_12483.SecondOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-6 Bracelet-Pattern Enumeration and Second-Order Symmetry Classification (`G₆₀`)

Formalizes the complete combinatorial and second-order kinematic classification of symmetric
folding modes on the all-`60°` degree-6 crease pattern `g60Pattern` (`arXiv:2108.12483v2`,
Section 3, Table 1, and Section 4.3, under standard Lean axioms):

1. **Exact `k`-color bracelet-pattern counts on `n = 6` (`Table 1`, column 2)**:
   computes `Fintype.card (Combinatorics.BraceletPattern 6 k)` for `k = 1, ..., 6` (`1, 7, 14, 11,
   3, 1`), recording the `k = 4` discrepancy `card ≠ 10` relative to Table 1 (`11` vs `10`) and
   defining all named symmetric patterns (`trifoldBracelet`, `bowTieBracelet`, `oppositesBracelet`,
   `pattern111232`, `pattern123232`, `iglooBracelet`, `twoPairBracelet`, `almostGeneralBracelet`,
   `fullyGeneralBracelet`).
2. **Complete second-order classification on `g60Pattern` (`eq:2nd-order`, Table 1 columns 3–4)**:
   reduces `secondOrderVelMatrix (creaseAngle g60Pattern) v = 0` to three rational polynomial
   equations, proves `DihedralGroup 6` invariance, proves the `(123232)` collapse to `v₃ = v₁` and
   the trifold multiplier `-(2 ± √3)`, and classifies `AdmitsSecondOrderG60` across all `37`
   bracelet patterns for `k = 1, ..., 6` — recovering every pattern in Table 1 together with the
   additional `3`-color pattern `pattern111232` (`(111232)`).

(The global non-self-intersecting rigid folding realization for `pattern111232` is in
`Papers/arxiv_2108_12483/Pattern111232.lean`.)

## Main declarations

- `Papers.arxiv_2108_12483.card_braceletPattern_six_one`,
  `card_braceletPattern_six_two`, `card_braceletPattern_six_three`,
  `card_braceletPattern_six_four`, `card_braceletPattern_six_four_ne_ten`,
  `card_braceletPattern_six_five`, `card_braceletPattern_six_six`.
- `Papers.arxiv_2108_12483.trifoldBracelet`, `bowTieBracelet`, `oppositesBracelet`,
  `pattern111232`, `pattern123232`, `iglooBracelet`, `twoPairBracelet`,
  `almostGeneralBracelet`, `fullyGeneralBracelet`.
- `Papers.arxiv_2108_12483.AdmitsSecondOrderG60`, `admitsSecondOrderG60_iff`,
  `secondOrderVelMatrix_g60Pattern_eq_zero_iff`,
  `secondOrderVelMatrix_g60Pattern_pattern123232_iff`,
  `not_admitsSecondOrderG60_six_one`, `admitsSecondOrderG60_six_two_iff`,
  `admitsSecondOrderG60_six_three_iff`, `admitsSecondOrderG60_six_four_iff`,
  `admitsSecondOrderG60_six_five_iff`, `admitsSecondOrderG60_six_six_iff`.

## Source correspondence

- `FHR-degree-6-origami-2.tex`, Section 3 (``,
  ``, lines 154–188) and Section 4.3 (``, line 273).

## Formalization Notes

See `README.md#formalization-notes` for:
1. Table 1 (`k = 4`, column 2): `Fintype.card (Combinatorics.BraceletPattern 6 4) = 11` rather
   than `10` (`card_braceletPattern_six_four`, `card_braceletPattern_six_four_ne_ten`).
2. Table 1 (`k = 3`, columns 3–4) and Section 4.3 (line 273): the `3`-color pattern `(111232)`
   also admits a non-trivial second-order solution on `g60Pattern`
   (`admitsSecondOrderG60_six_three_iff`); its global rigid folding realization is proved in
   `Papers/arxiv_2108_12483/Pattern111232.lean`.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix
open scoped Combinatorics

/-! ### 1. Six-bead bracelet-pattern enumeration and named Table 1 patterns -/

private lemma zmod6_cases (x : ZMod 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

private lemma natCast_zmod6_val (i : Fin 6) : ((i.1 : ZMod 6).val) = i.1 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

private lemma fin_zmod6_cast (x : ZMod 6) : ((⟨x.val, x.val_lt⟩ : Fin 6).1 : ZMod 6) = x :=
  ZMod.natCast_zmod_val x

/-- Surjective `k`-coloring of `ZMod 6` induced by a `6`-tuple `f : Fin 6 → Fin k`. -/
def coloringOfTuple6 {k : ℕ} (f : Fin 6 → Fin k)
    (hsurj : ∀ c : Fin k, ∃ i : Fin 6, f i = c) : Combinatorics.SurjectiveColoring 6 k :=
  ⟨fun x ↦ f ⟨x.val, x.val_lt⟩, fun c ↦ by
    obtain ⟨i, hi⟩ := hsurj c
    refine ⟨(i.1 : ZMod 6), ?_⟩
    have hfin : (⟨((i.1 : ZMod 6).val), ZMod.val_lt _⟩ : Fin 6) = i :=
      Fin.ext (natCast_zmod6_val i)
    exact (congrArg f hfin).trans hi⟩

/-- Pointwise evaluation of `coloringOfTuple6`. -/
@[simp]
theorem coloringOfTuple6_apply {k : ℕ} (f : Fin 6 → Fin k)
    (hsurj : ∀ c : Fin k, ∃ i : Fin 6, f i = c) (x : ZMod 6) :
    (coloringOfTuple6 f hsurj).1 x = f ⟨x.val, x.val_lt⟩ := (rfl)

private def firstIdx {α : Type*} [DecidableEq α] (h : ZMod 6 → α) (x : ZMod 6) : Fin 6 :=
  if h x = h 0 then 0
  else if h x = h 1 then 1
  else if h x = h 2 then 2
  else if h x = h 3 then 3
  else if h x = h 4 then 4
  else 5

private lemma apply_firstIdx {α : Type*} [DecidableEq α] (h : ZMod 6 → α) (x : ZMod 6) :
    h ((firstIdx h x).1 : ZMod 6) = h x := by
  rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    { dsimp only [firstIdx]; split_ifs <;> simp_all }

private lemma firstIdx_eq_iff {α : Type*} [DecidableEq α] (h : ZMod 6 → α) (x y : ZMod 6) :
    firstIdx h x = firstIdx h y ↔ h x = h y := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by simp only [firstIdx, heq]⟩
  rw [← apply_firstIdx h x, heq, apply_firstIdx h y]

private lemma firstIdx_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {h₁ : ZMod 6 → α} {h₂ : ZMod 6 → β}
    (heq : ∀ x y : ZMod 6, h₁ x = h₁ y ↔ h₂ x = h₂ y) :
    firstIdx h₁ = firstIdx h₂ := by
  funext x
  simp only [firstIdx, heq]

private def code6 {α : Type*} [DecidableEq α] (h : ZMod 6 → α) : ℕ :=
  (firstIdx h 0).1 + 6 * ((firstIdx h 1).1 + 6 * ((firstIdx h 2).1 +
    6 * ((firstIdx h 3).1 + 6 * ((firstIdx h 4).1 + 6 * (firstIdx h 5).1))))

private lemma code6_eq_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (h₁ : ZMod 6 → α) (h₂ : ZMod 6 → β) :
    code6 h₁ = code6 h₂ ↔ ∀ x y : ZMod 6, h₁ x = h₁ y ↔ h₂ x = h₂ y := by
  refine ⟨fun hc ↦ ?_, fun heq ↦ by simp only [code6, firstIdx_congr heq]⟩
  have hb : ∀ x : ZMod 6, (firstIdx h₁ x).1 < 6 ∧ (firstIdx h₂ x).1 < 6 :=
    fun x ↦ ⟨(firstIdx h₁ x).2, (firstIdx h₂ x).2⟩
  have ⟨h0a, h0b⟩ := hb 0; have ⟨h1a, h1b⟩ := hb 1; have ⟨h2a, h2b⟩ := hb 2
  have ⟨h3a, h3b⟩ := hb 3; have ⟨h4a, h4b⟩ := hb 4; have ⟨h5a, h5b⟩ := hb 5
  dsimp only [code6] at hc
  have hf : firstIdx h₁ = firstIdx h₂ := by
    funext x
    rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> apply Fin.ext <;> omega
  intro x y
  rw [← firstIdx_eq_iff h₁, hf, firstIdx_eq_iff h₂]

private def minListNat : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (minListNat (b :: rest))

private lemma minListNat_mem : ∀ {l : List ℕ}, l ≠ [] → minListNat l ∈ l
  | [], h => absurd rfl h
  | [a], _ => List.mem_singleton_self a
  | a :: b :: rest, _ => by
    change min a (minListNat (b :: rest)) ∈ a :: b :: rest
    rcases min_choice a (minListNat (b :: rest)) with hm | hm <;> rw [hm]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (minListNat_mem (List.cons_ne_nil b rest))

private lemma minListNat_le : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → minListNat l ≤ x
  | [], _, hx => nomatch hx
  | [a], _, hx => by rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: rest, x, hx => by
    change min a (minListNat (b :: rest)) ≤ x
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (minListNat_le hx')

private def dihedral6List : List (DihedralGroup 6) :=
  [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .sr 0, .sr 1, .sr 2, .sr 3, .sr 4, .sr 5]

private lemma mem_dihedral6List (g : DihedralGroup 6) : g ∈ dihedral6List := by
  revert g; decide

private def orbitMinCode {α : Type*} [DecidableEq α] (h : ZMod 6 → α) : ℕ :=
  minListNat (dihedral6List.map fun g ↦ code6 (fun x ↦ h (Combinatorics.dihedralPermZMod 6 g x)))

private lemma orbitMinCode_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {h₁ : ZMod 6 → α} {h₂ : ZMod 6 → β}
    (heq : ∀ x y : ZMod 6, h₁ x = h₁ y ↔ h₂ x = h₂ y) :
    orbitMinCode h₁ = orbitMinCode h₂ := by
  dsimp only [orbitMinCode]
  congr 1
  refine List.map_congr_left fun g _ ↦ (code6_eq_iff _ _).mpr fun x y ↦ heq _ _

private lemma bracelet_mk_eq_iff_orbitMinCode {k : ℕ}
    (f₁ f₂ : Combinatorics.SurjectiveColoring 6 k) :
    (⟦Combinatorics.partitionOfColoring f₁⟧ : Combinatorics.BraceletPattern 6 k) =
        ⟦Combinatorics.partitionOfColoring f₂⟧ ↔
      orbitMinCode f₁.1 = orbitMinCode f₂.1 := by
  have hself : Combinatorics.HasPattern
      (⟦Combinatorics.partitionOfColoring f₁⟧ : Combinatorics.BraceletPattern 6 k) f₁.1 := by
    rw [Combinatorics.hasPattern_mk_iff_comp]
    refine ⟨1, ?_⟩
    rw [map_one, Equiv.Perm.coe_one, Function.comp_id,
      Combinatorics.hasExactPartition_partitionOfColoring_iff]
    exact fun _ _ ↦ Iff.rfl
  constructor
  · intro heq
    have hp : Combinatorics.HasPattern
        (⟦Combinatorics.partitionOfColoring f₂⟧ : Combinatorics.BraceletPattern 6 k) f₁.1 :=
      heq ▸ hself
    rw [Combinatorics.hasPattern_mk_iff_comp] at hp
    obtain ⟨g₀, hg₀⟩ := hp
    rw [Combinatorics.hasExactPartition_partitionOfColoring_iff] at hg₀
    let l₁ := dihedral6List.map fun g ↦
      code6 (fun x ↦ f₁.1 (Combinatorics.dihedralPermZMod 6 g x))
    let l₂ := dihedral6List.map fun g ↦
      code6 (fun x ↦ f₂.1 (Combinatorics.dihedralPermZMod 6 g x))
    have hne₁ : l₁ ≠ [] := by simp [l₁, dihedral6List]
    have hne₂ : l₂ ≠ [] := by simp [l₂, dihedral6List]
    change minListNat l₁ = minListNat l₂
    apply le_antisymm
    · refine le_trans ?_ (by rfl)
      obtain ⟨g, _, hg⟩ := List.mem_map.mp (minListNat_mem hne₂)
      rw [← hg]
      refine minListNat_le (List.mem_map.mpr ⟨g₀ * g, mem_dihedral6List _, ?_⟩)
      exact (code6_eq_iff _ _).mpr fun x y ↦ by
        simpa [map_mul, Equiv.Perm.mul_apply] using
          hg₀ (Combinatorics.dihedralPermZMod 6 g x) (Combinatorics.dihedralPermZMod 6 g y)
    · obtain ⟨g, _, hg⟩ := List.mem_map.mp (minListNat_mem hne₁)
      rw [← hg]
      refine minListNat_le (List.mem_map.mpr ⟨g₀⁻¹ * g, mem_dihedral6List _, ?_⟩)
      exact (code6_eq_iff _ _).mpr fun x y ↦ by
        have hxy := hg₀ (Combinatorics.dihedralPermZMod 6 (g₀⁻¹ * g) x)
          (Combinatorics.dihedralPermZMod 6 (g₀⁻¹ * g) y)
        simpa [map_mul, Equiv.Perm.mul_apply] using hxy.symm
  · intro hmin
    let l₁ := dihedral6List.map fun g ↦
      code6 (fun x ↦ f₁.1 (Combinatorics.dihedralPermZMod 6 g x))
    let l₂ := dihedral6List.map fun g ↦
      code6 (fun x ↦ f₂.1 (Combinatorics.dihedralPermZMod 6 g x))
    obtain ⟨g₁, _, hg₁⟩ :=
      List.mem_map.mp (minListNat_mem (show l₁ ≠ [] by simp [l₁, dihedral6List]))
    obtain ⟨g₂, _, hg₂⟩ :=
      List.mem_map.mp (minListNat_mem (show l₂ ≠ [] by simp [l₂, dihedral6List]))
    have hcode : code6 (fun x ↦ f₁.1 (Combinatorics.dihedralPermZMod 6 g₁ x)) =
        code6 (fun x ↦ f₂.1 (Combinatorics.dihedralPermZMod 6 g₂ x)) :=
      hg₁.trans (hmin.trans hg₂.symm)
    have hiff := (code6_eq_iff _ _).mp hcode
    refine hself.unique ?_
    rw [Combinatorics.hasPattern_mk_iff_comp]
    refine ⟨g₁ * g₂⁻¹, ?_⟩
    rw [Combinatorics.hasExactPartition_partitionOfColoring_iff]
    intro x y
    have hxy := hiff ((Combinatorics.dihedralPermZMod 6 g₂)⁻¹ x)
      ((Combinatorics.dihedralPermZMod 6 g₂)⁻¹ y)
    simpa [map_mul, map_inv, Equiv.Perm.mul_apply] using hxy

private def updFin6 (b : Fin 6 → Fin 6) (m v i : Fin 6) : Fin 6 :=
  if i = m then v else b i

private def stepFirstIdx (m : Fin 6) (l : List ((Fin 6 → Fin 6) × List (Fin 6))) :
    List ((Fin 6 → Fin 6) × List (Fin 6)) :=
  l.flatMap fun p ↦
    (p.2.map fun c ↦ (updFin6 p.1 m c, p.2)) ++ [(updFin6 p.1 m m, m :: p.2)]

private def allFirstIdx6 : List ((Fin 6 → Fin 6) × List (Fin 6)) :=
  stepFirstIdx 5 (stepFirstIdx 4 (stepFirstIdx 3
    (stepFirstIdx 2 (stepFirstIdx 1 [(fun _ ↦ 0, [0])]))))

private lemma firstIdx_step_cases {α : Type*} [DecidableEq α] (h : ZMod 6 → α) (m : Fin 6) :
    (∃ j : Fin 6, j.1 < m.1 ∧ firstIdx h (m.1 : ZMod 6) = firstIdx h (j.1 : ZMod 6)) ∨
      ((∀ j : Fin 6, j.1 < m.1 → firstIdx h (m.1 : ZMod 6) ≠ firstIdx h (j.1 : ZMod 6)) ∧
        firstIdx h (m.1 : ZMod 6) = m) := by
  by_cases hex : ∃ j : Fin 6, j.1 < m.1 ∧ h (m.1 : ZMod 6) = h (j.1 : ZMod 6)
  · obtain ⟨j, hj, hmj⟩ := hex
    exact Or.inl ⟨j, hj, (firstIdx_eq_iff h _ _).mpr hmj⟩
  · push Not at hex
    refine Or.inr ⟨fun j hj ↦ mt (firstIdx_eq_iff h _ _).mp (hex j hj), ?_⟩
    fin_cases m <;> dsimp only [firstIdx]
    · simp
    · simp [show h 1 ≠ h 0 from hex 0 (by decide)]
    · simp [show h 2 ≠ h 0 from hex 0 (by decide), show h 2 ≠ h 1 from hex 1 (by decide)]
    · simp [show h 3 ≠ h 0 from hex 0 (by decide), show h 3 ≠ h 1 from hex 1 (by decide),
        show h 3 ≠ h 2 from hex 2 (by decide)]
    · simp [show h 4 ≠ h 0 from hex 0 (by decide), show h 4 ≠ h 1 from hex 1 (by decide),
        show h 4 ≠ h 2 from hex 2 (by decide), show h 4 ≠ h 3 from hex 3 (by decide)]
    · simp [show h 5 ≠ h 0 from hex 0 (by decide), show h 5 ≠ h 1 from hex 1 (by decide),
        show h 5 ≠ h 2 from hex 2 (by decide), show h 5 ≠ h 3 from hex 3 (by decide),
        show h 5 ≠ h 4 from hex 4 (by decide)]

private def FirstIdxInv {α : Type*} [DecidableEq α] (r : ℕ) (h : ZMod 6 → α)
    (b : Fin 6 → Fin 6) (S : List (Fin 6)) : Prop :=
  (∀ i : Fin 6, i.1 < r → b i = firstIdx h (i.1 : ZMod 6)) ∧
  S.Nodup ∧
  (∀ c : Fin 6, c ∈ S ↔ ∃ i : Fin 6, i.1 < r ∧ firstIdx h (i.1 : ZMod 6) = c)

private lemma exists_mem_stepFirstIdx {α : Type*} [DecidableEq α] (h : ZMod 6 → α)
    (m : Fin 6) {l : List ((Fin 6 → Fin 6) × List (Fin 6))}
    (hex : ∃ p ∈ l, FirstIdxInv m.1 h p.1 p.2) :
    ∃ q ∈ stepFirstIdx m l, FirstIdxInv (m.1 + 1) h q.1 q.2 := by
  obtain ⟨⟨b, S⟩, hmem, hb, hnodup, hS⟩ := hex
  dsimp only at hb hnodup hS
  rcases firstIdx_step_cases h m with ⟨j, hj, hmj⟩ | ⟨hne, hmeq⟩
  · have hcS : firstIdx h (m.1 : ZMod 6) ∈ S :=
      (hS _).mpr ⟨j, hj, hmj.symm⟩
    refine ⟨(updFin6 b m (firstIdx h (m.1 : ZMod 6)), S), ?_, ?_, hnodup, ?_⟩
    · rw [stepFirstIdx, List.mem_flatMap]
      exact ⟨(b, S), hmem, List.mem_append_left _ (List.mem_map.mpr ⟨_, hcS, rfl⟩)⟩
    · intro i hi
      dsimp only
      by_cases him : i = m
      · subst him; simp [updFin6]
      · simp only [updFin6, him, ↓reduceIte]
        exact hb i (by omega)
    · intro c
      dsimp only
      rw [hS c]
      refine ⟨fun ⟨i, hi, hc⟩ ↦ ⟨i, by omega, hc⟩, fun ⟨i, hi, hc⟩ ↦ ?_⟩
      by_cases him : i.1 = m.1
      · have hi_eq : i = m := Fin.ext him
        rw [hi_eq, hmj] at hc
        exact ⟨j, hj, hc⟩
      · exact ⟨i, by omega, hc⟩
  · have hnotMem : m ∉ S := by
      rw [hS]
      rintro ⟨j, hj, hjm⟩
      exact hne j hj (hmeq.trans hjm.symm)
    refine ⟨(updFin6 b m m, m :: S), ?_, ?_, List.nodup_cons.mpr ⟨hnotMem, hnodup⟩, ?_⟩
    · rw [stepFirstIdx, List.mem_flatMap]
      exact ⟨(b, S), hmem, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · intro i hi
      dsimp only
      by_cases him : i = m
      · subst him; simp [updFin6, hmeq]
      · simp only [updFin6, him, ↓reduceIte]
        exact hb i (by omega)
    · intro c
      dsimp only
      rw [List.mem_cons, hS c]
      constructor
      · rintro (hcm | ⟨i, hi, hc⟩)
        · exact ⟨m, Nat.lt_succ_self _, hmeq.trans hcm.symm⟩
        · exact ⟨i, by omega, hc⟩
      · rintro ⟨i, hi, hc⟩
        by_cases him : i.1 = m.1
        · have hi_eq : i = m := Fin.ext him
          exact Or.inl (hc.symm.trans (hi_eq ▸ hmeq))
        · exact Or.inr ⟨i, by omega, hc⟩

private lemma exists_mem_allFirstIdx6 {k : ℕ} (f : Combinatorics.SurjectiveColoring 6 k) :
    ∃ p ∈ allFirstIdx6,
      (fun x : ZMod 6 ↦ p.1 ⟨x.val, x.val_lt⟩) = firstIdx f.1 ∧ p.2.length = k := by
  have h0 : ∃ p ∈ ([(fun _ : Fin 6 ↦ (0 : Fin 6), [(0 : Fin 6)])] :
      List ((Fin 6 → Fin 6) × List (Fin 6))), FirstIdxInv 1 f.1 p.1 p.2 := by
    refine ⟨(fun _ ↦ 0, [0]), List.mem_singleton_self _, ?_, List.nodup_singleton 0, ?_⟩
    · intro i hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; simp [firstIdx]
    · intro c
      dsimp only
      simp only [List.mem_singleton]
      refine ⟨fun hc ↦ ⟨0, zero_lt_one, by simp [firstIdx, hc]⟩, fun ⟨i, hi, hc⟩ ↦ ?_⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; simpa [firstIdx] using hc.symm
  have h1 := exists_mem_stepFirstIdx f.1 1 h0
  have h2 := exists_mem_stepFirstIdx f.1 2 h1
  have h3 := exists_mem_stepFirstIdx f.1 3 h2
  have h4 := exists_mem_stepFirstIdx f.1 4 h3
  obtain ⟨⟨b, S⟩, hmem, hb, hnodup, hS⟩ := exists_mem_stepFirstIdx f.1 5 h4
  dsimp only at hb hnodup hS
  refine ⟨(b, S), hmem, ?_, ?_⟩
  · funext x
    exact (hb ⟨x.val, x.val_lt⟩ x.val_lt).trans (congrArg (firstIdx f.1) (fin_zmod6_cast x))
  · dsimp only
    have htoFinset : S.toFinset = Finset.univ.image (firstIdx f.1) := by
      ext c
      simp only [List.mem_toFinset, hS c, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, _, hc⟩ ↦ ⟨(i.1 : ZMod 6), hc⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      exact ⟨⟨x.val, x.val_lt⟩, x.val_lt, by simpa [fin_zmod6_cast] using hx⟩
    have hexact : Combinatorics.HasExactPartition
        (Combinatorics.partitionOfColoring f).1 (firstIdx f.1) := by
      rw [Combinatorics.hasExactPartition_partitionOfColoring_iff]
      exact firstIdx_eq_iff f.1
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, ← hexact.card_parts_eq,
      (Combinatorics.partitionOfColoring f).2]

private def codesOfCard6 (k : ℕ) : List ℕ :=
  (allFirstIdx6.filter fun p ↦ p.2.length == k).map fun p ↦
    orbitMinCode (fun x : ZMod 6 ↦ p.1 ⟨x.val, x.val_lt⟩)

private lemma orbitMinCode_mem_codesOfCard6 {k : ℕ} (f : Combinatorics.SurjectiveColoring 6 k) :
    orbitMinCode f.1 ∈ codesOfCard6 k := by
  obtain ⟨p, hp_mem, hp_eq, hp_len⟩ := exists_mem_allFirstIdx6 f
  have hcode : orbitMinCode f.1 = orbitMinCode (firstIdx f.1) :=
    orbitMinCode_congr fun x y ↦ (firstIdx_eq_iff f.1 x y).symm
  rw [hcode, ← hp_eq, codesOfCard6, List.mem_map]
  exact ⟨p, List.mem_filter.mpr ⟨hp_mem, by simp [hp_len]⟩, rfl⟩

private lemma bijective_bracelet_of_rep {k c : ℕ}
    (rep : Fin c → Combinatorics.SurjectiveColoring 6 k)
    (hnodup : (List.ofFn fun i : Fin c ↦ orbitMinCode (rep i).1).Nodup)
    (hcover : (codesOfCard6 k).all
      (fun m ↦ decide (m ∈ List.ofFn fun i : Fin c ↦ orbitMinCode (rep i).1)) = true) :
    Function.Bijective (fun i : Fin c ↦
      (⟦Combinatorics.partitionOfColoring (rep i)⟧ : Combinatorics.BraceletPattern 6 k)) := by
  refine ⟨fun i j hij ↦ ?_, fun p ↦ ?_⟩
  · exact (List.nodup_ofFn.mp hnodup)
      ((bracelet_mk_eq_iff_orbitMinCode (rep i) (rep j)).mp hij)
  · induction p using Quotient.inductionOn with
    | h P =>
      let f := Combinatorics.coloringOfBlockPartition P
      have hPf : (⟦Combinatorics.partitionOfColoring f⟧ : Combinatorics.BraceletPattern 6 k) =
          ⟦P⟧ := by
        rw [← Combinatorics.braceletPatternEquivColoringOrbit_symm_mk f]
        change (Combinatorics.braceletPatternEquivColoringOrbit 6 k).symm
          (Combinatorics.braceletPatternEquivColoringOrbit 6 k ⟦P⟧) = ⟦P⟧
        exact (Combinatorics.braceletPatternEquivColoringOrbit 6 k).symm_apply_apply ⟦P⟧
      have hmem_codes := orbitMinCode_mem_codesOfCard6 f
      have hmem_rep : orbitMinCode f.1 ∈
          List.ofFn (fun i : Fin c ↦ orbitMinCode (rep i).1) :=
        of_decide_eq_true (List.all_eq_true.mp hcover _ hmem_codes)
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem_rep
      exact ⟨i, ((bracelet_mk_eq_iff_orbitMinCode (rep i) f).mpr hi).trans hPf⟩

/-! #### Explicit representative tables for `k = 2, 3, 4, 5` -/

private def rep6_2 : Fin 7 → Combinatorics.SurjectiveColoring 6 2
  | 0 => coloringOfTuple6 ![0, 0, 0, 0, 0, 1] (by decide)
  | 1 => coloringOfTuple6 ![0, 0, 0, 0, 1, 1] (by decide)
  | 2 => coloringOfTuple6 ![0, 0, 0, 1, 0, 1] (by decide)
  | 3 => coloringOfTuple6 ![0, 0, 0, 1, 1, 1] (by decide)
  | 4 => coloringOfTuple6 ![0, 0, 1, 0, 0, 1] (by decide)
  | 5 => coloringOfTuple6 ![0, 0, 1, 0, 1, 1] (by decide)
  | 6 => coloringOfTuple6 ![0, 1, 0, 1, 0, 1] (by decide)

private def rep6_3 : Fin 14 → Combinatorics.SurjectiveColoring 6 3
  | 0 => coloringOfTuple6 ![0, 0, 0, 0, 1, 2] (by decide)
  | 1 => coloringOfTuple6 ![0, 0, 0, 1, 0, 2] (by decide)
  | 2 => coloringOfTuple6 ![0, 0, 0, 1, 1, 2] (by decide)
  | 3 => coloringOfTuple6 ![0, 0, 0, 1, 2, 1] (by decide)
  | 4 => coloringOfTuple6 ![0, 0, 1, 0, 0, 2] (by decide)
  | 5 => coloringOfTuple6 ![0, 0, 1, 0, 1, 2] (by decide)
  | 6 => coloringOfTuple6 ![0, 0, 1, 0, 2, 1] (by decide)
  | 7 => coloringOfTuple6 ![0, 0, 1, 0, 2, 2] (by decide)
  | 8 => coloringOfTuple6 ![0, 0, 1, 1, 2, 2] (by decide)
  | 9 => coloringOfTuple6 ![0, 0, 1, 2, 1, 2] (by decide)
  | 10 => coloringOfTuple6 ![0, 0, 1, 2, 2, 1] (by decide)
  | 11 => coloringOfTuple6 ![0, 1, 2, 1, 2, 1] (by decide)
  | 12 => coloringOfTuple6 ![0, 1, 0, 2, 1, 2] (by decide)
  | 13 => coloringOfTuple6 ![0, 1, 2, 0, 1, 2] (by decide)

private def rep6_4 : Fin 11 → Combinatorics.SurjectiveColoring 6 4
  | 0 => coloringOfTuple6 ![0, 0, 0, 1, 2, 3] (by decide)
  | 1 => coloringOfTuple6 ![0, 0, 1, 0, 2, 3] (by decide)
  | 2 => coloringOfTuple6 ![0, 0, 1, 1, 2, 3] (by decide)
  | 3 => coloringOfTuple6 ![0, 0, 1, 2, 1, 3] (by decide)
  | 4 => coloringOfTuple6 ![0, 0, 1, 2, 2, 3] (by decide)
  | 5 => coloringOfTuple6 ![0, 0, 1, 2, 3, 1] (by decide)
  | 6 => coloringOfTuple6 ![0, 1, 0, 1, 2, 3] (by decide)
  | 7 => coloringOfTuple6 ![0, 1, 0, 2, 0, 3] (by decide)
  | 8 => coloringOfTuple6 ![0, 1, 0, 2, 1, 3] (by decide)
  | 9 => coloringOfTuple6 ![0, 1, 2, 3, 2, 1] (by decide)
  | 10 => coloringOfTuple6 ![0, 1, 2, 0, 1, 3] (by decide)

private def rep6_5 : Fin 3 → Combinatorics.SurjectiveColoring 6 5
  | 0 => coloringOfTuple6 ![0, 0, 1, 2, 3, 4] (by decide)
  | 1 => coloringOfTuple6 ![0, 1, 0, 2, 3, 4] (by decide)
  | 2 => coloringOfTuple6 ![0, 1, 2, 0, 3, 4] (by decide)

/-! #### Named symmetric bracelet patterns (`Table 1` and Section 3) -/

/-- The `2`-color trifold bracelet pattern `(121212)` on `6` creases. -/
def trifoldBracelet : Combinatorics.BraceletPattern 6 2 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 0, 1, 0, 1] (by decide))⟧

/-- Definitional unfolding of `trifoldBracelet`. -/
theorem trifoldBracelet_def :
    trifoldBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 0, 1, 0, 1] (by decide))⟧ :=
  (rfl)

/-- The `2`-color bow tie bracelet pattern `(112112)` (equivalently `(122122)`) on `6` creases. -/
def bowTieBracelet : Combinatorics.BraceletPattern 6 2 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 0, 0, 1] (by decide))⟧

/-- Definitional unfolding of `bowTieBracelet`. -/
theorem bowTieBracelet_def :
    bowTieBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 0, 0, 1] (by decide))⟧ :=
  (rfl)

/-- The `3`-color opposites bracelet pattern `(123123)` on `6` creases. -/
def oppositesBracelet : Combinatorics.BraceletPattern 6 3 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 0, 1, 2] (by decide))⟧

/-- Definitional unfolding of `oppositesBracelet`. -/
theorem oppositesBracelet_def :
    oppositesBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 0, 1, 2] (by decide))⟧ :=
  (rfl)

/-- The `3`-color bracelet pattern `(111232)` on `6` creases. -/
def pattern111232 : Combinatorics.BraceletPattern 6 3 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 0, 1, 2, 1] (by decide))⟧

/-- Definitional unfolding of `pattern111232`. -/
theorem pattern111232_def :
    pattern111232 =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 0, 1, 2, 1] (by decide))⟧ :=
  (rfl)

/-- The `3`-color bracelet pattern `(123232)` on `6` creases (Section 3, line 187). -/
def pattern123232 : Combinatorics.BraceletPattern 6 3 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 1, 2, 1] (by decide))⟧

/-- Definitional unfolding of `pattern123232`. -/
theorem pattern123232_def :
    pattern123232 =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 1, 2, 1] (by decide))⟧ :=
  (rfl)

/-- The `4`-color igloo bracelet pattern `(123432)` on `6` creases. -/
def iglooBracelet : Combinatorics.BraceletPattern 6 4 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 3, 2, 1] (by decide))⟧

/-- Definitional unfolding of `iglooBracelet`. -/
theorem iglooBracelet_def :
    iglooBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 3, 2, 1] (by decide))⟧ :=
  (rfl)

/-- The `4`-color two-pair bracelet pattern `(112234)` on `6` creases. -/
def twoPairBracelet : Combinatorics.BraceletPattern 6 4 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 1, 2, 3] (by decide))⟧

/-- Definitional unfolding of `twoPairBracelet`. -/
theorem twoPairBracelet_def :
    twoPairBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 1, 2, 3] (by decide))⟧ :=
  (rfl)

/-- The `5`-color almost-general bracelet pattern `(112345)` on `6` creases. -/
def almostGeneralBracelet : Combinatorics.BraceletPattern 6 5 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 2, 3, 4] (by decide))⟧

/-- Definitional unfolding of `almostGeneralBracelet`. -/
theorem almostGeneralBracelet_def :
    almostGeneralBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 0, 1, 2, 3, 4] (by decide))⟧ :=
  (rfl)

/-- The `6`-color fully-general bracelet pattern `(123456)` on `6` creases. -/
def fullyGeneralBracelet : Combinatorics.BraceletPattern 6 6 :=
  ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 3, 4, 5] (by decide))⟧

/-- Definitional unfolding of `fullyGeneralBracelet`. -/
theorem fullyGeneralBracelet_def :
    fullyGeneralBracelet =
      ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 ![0, 1, 2, 3, 4, 5] (by decide))⟧ :=
  (rfl)

/-! #### Bijectivity of representative tables and exact Table 1 cardinalities -/

private lemma bijective_rep6_2 :
    Function.Bijective (fun i : Fin 7 ↦
      (⟦Combinatorics.partitionOfColoring (rep6_2 i)⟧ : Combinatorics.BraceletPattern 6 2)) :=
  bijective_bracelet_of_rep rep6_2 (by decide) (by decide)

private lemma bijective_rep6_3 :
    Function.Bijective (fun i : Fin 14 ↦
      (⟦Combinatorics.partitionOfColoring (rep6_3 i)⟧ : Combinatorics.BraceletPattern 6 3)) :=
  bijective_bracelet_of_rep rep6_3 (by decide) (by decide)

private lemma bijective_rep6_4 :
    Function.Bijective (fun i : Fin 11 ↦
      (⟦Combinatorics.partitionOfColoring (rep6_4 i)⟧ : Combinatorics.BraceletPattern 6 4)) :=
  bijective_bracelet_of_rep rep6_4 (by decide) (by decide)

private lemma bijective_rep6_5 :
    Function.Bijective (fun i : Fin 3 ↦
      (⟦Combinatorics.partitionOfColoring (rep6_5 i)⟧ : Combinatorics.BraceletPattern 6 5)) :=
  bijective_bracelet_of_rep rep6_5 (by decide) (by decide)

/-- On `n = 6` beads, there is `1` bracelet pattern with `k = 1` color (Table 1, row 1). -/
theorem card_braceletPattern_six_one :
    Fintype.card (Combinatorics.BraceletPattern 6 1) = 1 :=
  Combinatorics.card_braceletPattern_one 6

/-- On `n = 6` beads, there are `7` bracelet patterns with `k = 2` colors (Table 1, row 2). -/
theorem card_braceletPattern_six_two :
    Fintype.card (Combinatorics.BraceletPattern 6 2) = 7 :=
  (Fintype.card_of_bijective bijective_rep6_2).symm.trans (Fintype.card_fin 7)

/-- On `n = 6` beads, there are `14` bracelet patterns with `k = 3` colors (Table 1, row 3). -/
theorem card_braceletPattern_six_three :
    Fintype.card (Combinatorics.BraceletPattern 6 3) = 14 :=
  (Fintype.card_of_bijective bijective_rep6_3).symm.trans (Fintype.card_fin 14)

/-- On `n = 6` beads, there are `11` bracelet patterns with `k = 4` colors (correcting `10` in
Table 1, row 4). -/
theorem card_braceletPattern_six_four :
    Fintype.card (Combinatorics.BraceletPattern 6 4) = 11 :=
  (Fintype.card_of_bijective bijective_rep6_4).symm.trans (Fintype.card_fin 11)

/-- Disproof of the `k = 4` count `10` printed in Table 1 (`arXiv:2108.12483v2`, line 180). -/
theorem card_braceletPattern_six_four_ne_ten :
    Fintype.card (Combinatorics.BraceletPattern 6 4) ≠ 10 := by
  rw [card_braceletPattern_six_four]; decide

/-- On `n = 6` beads, there are `3` bracelet patterns with `k = 5` colors (Table 1, row 5). -/
theorem card_braceletPattern_six_five :
    Fintype.card (Combinatorics.BraceletPattern 6 5) = 3 :=
  (Fintype.card_of_bijective bijective_rep6_5).symm.trans (Fintype.card_fin 3)

/-- On `n = 6` beads, there is `1` bracelet pattern with `k = 6` colors (Table 1, row 6). -/
theorem card_braceletPattern_six_six :
    Fintype.card (Combinatorics.BraceletPattern 6 6) = 1 :=
  Combinatorics.card_braceletPattern_self 6

/-- `trifoldBracelet` (`(121212)`) and `bowTieBracelet` (`(112112)`) are distinct bracelet
patterns. -/
theorem trifoldBracelet_ne_bowTieBracelet : trifoldBracelet ≠ bowTieBracelet := by
  intro h
  have hc := (bracelet_mk_eq_iff_orbitMinCode _ _).mp h
  revert hc; decide

/-- `oppositesBracelet` (`(123123)`) and `pattern111232` (`(111232)`) are distinct bracelet
patterns. -/
theorem oppositesBracelet_ne_pattern111232 : oppositesBracelet ≠ pattern111232 := by
  intro h
  have hc := (bracelet_mk_eq_iff_orbitMinCode _ _).mp h
  revert hc; decide

/-- `iglooBracelet` (`(123432)`) and `twoPairBracelet` (`(112234)`) are distinct bracelet
patterns. -/
theorem iglooBracelet_ne_twoPairBracelet : iglooBracelet ≠ twoPairBracelet := by
  intro h
  have hc := (bracelet_mk_eq_iff_orbitMinCode _ _).mp h
  revert hc; decide

/-! ### 2. Complete second-order symmetry classification on `g60Pattern` (`eq:2nd-order`) -/

/-- A `k`-color bracelet pattern `p` on `6` creases admits a non-trivial second-order solution on
`g60Pattern` (`eq:2nd-order`) if some nonzero velocity vector `v : Fin 6 → ℝ` realizes `p` and
satisfies `secondOrderVelMatrix (creaseAngle g60Pattern) v = 0`. -/
def AdmitsSecondOrderG60 {k : ℕ} (p : Combinatorics.BraceletPattern 6 k) : Prop :=
  ∃ v : Fin 6 → ℝ, v ≠ 0 ∧
    Combinatorics.HasPattern p (fun x : ZMod 6 ↦ v ⟨x.val, x.val_lt⟩) ∧
    secondOrderVelMatrix (creaseAngle g60Pattern) v = 0

/-- Definitional iff characterization of `AdmitsSecondOrderG60`. -/
theorem admitsSecondOrderG60_iff {k : ℕ} (p : Combinatorics.BraceletPattern 6 k) :
    AdmitsSecondOrderG60 p ↔
      ∃ v : Fin 6 → ℝ, v ≠ 0 ∧
        Combinatorics.HasPattern p (fun x : ZMod 6 ↦ v ⟨x.val, x.val_lt⟩) ∧
        secondOrderVelMatrix (creaseAngle g60Pattern) v = 0 := Iff.rfl

private lemma cos_creaseAngle_g60 (i : Fin 6) :
    Real.cos (creaseAngle g60Pattern i) =
      ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] i := by
  fin_cases i <;> rw [creaseAngle_g60Pattern]
  · simp
  · simp
  · change Real.cos ((2 : ℕ) * (Real.pi / 3)) = -1 / 2
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · change Real.cos ((3 : ℕ) * (Real.pi / 3)) = -1
    rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi]
  · change Real.cos ((4 : ℕ) * (Real.pi / 3)) = -1 / 2
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · change Real.cos ((5 : ℕ) * (Real.pi / 3)) = 1 / 2
    rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma sin_creaseAngle_g60 (i : Fin 6) :
    Real.sin (creaseAngle g60Pattern i) =
      ![0, Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0, -(Real.sqrt 3 / 2), -(Real.sqrt 3 / 2)] i := by
  fin_cases i <;> rw [creaseAngle_g60Pattern]
  · simp
  · simp
  · change Real.sin ((2 : ℕ) * (Real.pi / 3)) = Real.sqrt 3 / 2
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  · change Real.sin ((3 : ℕ) * (Real.pi / 3)) = 0
    rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.sin_pi]
  · change Real.sin ((4 : ℕ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  · change Real.sin ((5 : ℕ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
    rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]

private def g60Lin1 (v : Fin 6 → ℝ) : ℝ :=
  2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5

private def g60Lin2 (v : Fin 6 → ℝ) : ℝ :=
  v 1 + v 2 - v 4 - v 5

private def g60Quad (v : Fin 6 → ℝ) : ℝ :=
  v 1 * v 2 + v 1 * v 3 - v 1 * v 5 + v 2 * v 3 + v 2 * v 4 +
    v 3 * v 4 + v 3 * v 5 + v 4 * v 5

/-- Pure rational polynomial characterization of `secondOrderVelMatrix (creaseAngle g60Pattern) v
= 0`: vanishing of the two linear moment forms together with the quadratic form `g60Quad`. -/
theorem secondOrderVelMatrix_g60Pattern_eq_zero_iff (v : Fin 6 → ℝ) :
    secondOrderVelMatrix (creaseAngle g60Pattern) v = 0 ↔
      2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5 = 0 ∧
      v 1 + v 2 - v 4 - v 5 = 0 ∧
      v 1 * v 2 + v 1 * v 3 - v 1 * v 5 + v 2 * v 3 + v 2 * v 4 +
        v 3 * v 4 + v 3 * v 5 + v 4 * v 5 = 0 := by
  rw [secondOrderVelMatrix_eq_zero_iff]
  have hcos : (∑ i : Fin 6, Real.cos (creaseAngle g60Pattern i) * v i) = g60Lin1 v / 2 := by
    simp only [Fin.sum_univ_six, cos_creaseAngle_g60, g60Lin1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsin : (∑ i : Fin 6, Real.sin (creaseAngle g60Pattern i) * v i) =
      (Real.sqrt 3 / 2) * g60Lin2 v := by
    simp only [Fin.sum_univ_six, sin_creaseAngle_g60, g60Lin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h01 : secondOrderVelMatrix (creaseAngle g60Pattern) v 0 1 =
      (Real.sqrt 3 / 4) * ((g60Lin1 v - 2 * v 0) * g60Lin2 v - 2 * g60Quad v) := by
    rw [secondOrderVelMatrix_def]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, infinitesimalGen_mul_apply]
    simp only [Fin.sum_univ_six, cos_creaseAngle_g60, sin_creaseAngle_g60, g60Lin1, g60Lin2,
      g60Quad]
    norm_num
    ring
  rw [hcos, hsin, h01]
  change g60Lin1 v / 2 = 0 ∧ (Real.sqrt 3 / 2) * g60Lin2 v = 0 ∧
      (Real.sqrt 3 / 4) * ((g60Lin1 v - 2 * v 0) * g60Lin2 v - 2 * g60Quad v) = 0 ↔
    g60Lin1 v = 0 ∧ g60Lin2 v = 0 ∧ g60Quad v = 0
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hl1 : g60Lin1 v = 0 := by linarith
    have hl2 : g60Lin2 v = 0 := (mul_eq_zero.mp h2).resolve_left (by positivity)
    have hq0 : (g60Lin1 v - 2 * v 0) * g60Lin2 v - 2 * g60Quad v = 0 :=
      (mul_eq_zero.mp h3).resolve_left (by positivity)
    rw [hl2, mul_zero, zero_sub] at hq0
    exact ⟨hl1, hl2, by linarith⟩
  · rintro ⟨hl1, hl2, hq⟩
    simp [hl1, hl2, hq]

private def rot1Vec (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![v 1, v 2, v 3, v 4, v 5, v 0]

private def ref0Vec (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![v 0, v 5, v 4, v 3, v 2, v 1]

private lemma secondOrder_rot1Vec (v : Fin 6 → ℝ)
    (hv : secondOrderVelMatrix (creaseAngle g60Pattern) v = 0) :
    secondOrderVelMatrix (creaseAngle g60Pattern) (rot1Vec v) = 0 := by
  rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff] at hv ⊢
  obtain ⟨h1, h2, hq⟩ := hv
  have hr1 : 2 * rot1Vec v 0 + rot1Vec v 1 - rot1Vec v 2 - 2 * rot1Vec v 3 - rot1Vec v 4 +
      rot1Vec v 5 =
      (2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5) / 2 + 3 * (v 1 + v 2 - v 4 - v 5) / 2 := by
    simp [rot1Vec]; ring
  have hr2 : rot1Vec v 1 + rot1Vec v 2 - rot1Vec v 4 - rot1Vec v 5 =
      -(2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5) / 2 + (v 1 + v 2 - v 4 - v 5) / 2 := by
    simp [rot1Vec]; ring
  have hrq : rot1Vec v 1 * rot1Vec v 2 + rot1Vec v 1 * rot1Vec v 3 - rot1Vec v 1 * rot1Vec v 5 +
      rot1Vec v 2 * rot1Vec v 3 + rot1Vec v 2 * rot1Vec v 4 + rot1Vec v 3 * rot1Vec v 4 +
      rot1Vec v 3 * rot1Vec v 5 + rot1Vec v 4 * rot1Vec v 5 =
      (v 1 * v 2 + v 1 * v 3 - v 1 * v 5 + v 2 * v 3 + v 2 * v 4 +
        v 3 * v 4 + v 3 * v 5 + v 4 * v 5) -
      v 0 * (v 1 + v 2 - v 4 - v 5) +
      (v 1 / 2) * (2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5) -
      (v 1 / 2) * (v 1 + v 2 - v 4 - v 5) := by
    simp [rot1Vec]; ring
  rw [hr1, hr2, hrq, h1, h2, hq]; norm_num

private lemma secondOrder_ref0Vec (v : Fin 6 → ℝ)
    (hv : secondOrderVelMatrix (creaseAngle g60Pattern) v = 0) :
    secondOrderVelMatrix (creaseAngle g60Pattern) (ref0Vec v) = 0 := by
  rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff] at hv ⊢
  obtain ⟨h1, h2, hq⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · simp [ref0Vec]; linarith
  · have hr2 : ref0Vec v 1 + ref0Vec v 2 - ref0Vec v 4 - ref0Vec v 5 =
        -(v 1 + v 2 - v 4 - v 5) := by simp [ref0Vec]; ring
    rw [hr2, h2, neg_zero]
  · have hrq : ref0Vec v 1 * ref0Vec v 2 + ref0Vec v 1 * ref0Vec v 3 - ref0Vec v 1 * ref0Vec v 5 +
        ref0Vec v 2 * ref0Vec v 3 + ref0Vec v 2 * ref0Vec v 4 + ref0Vec v 3 * ref0Vec v 4 +
        ref0Vec v 3 * ref0Vec v 5 + ref0Vec v 4 * ref0Vec v 5 =
        v 1 * v 2 + v 1 * v 3 - v 1 * v 5 + v 2 * v 3 + v 2 * v 4 +
          v 3 * v 4 + v 3 * v 5 + v 4 * v 5 := by simp [ref0Vec]; ring
    rw [hrq, hq]

private lemma secondOrder_dihedralPerm (g : DihedralGroup 6) (v : Fin 6 → ℝ)
    (hv : secondOrderVelMatrix (creaseAngle g60Pattern) v = 0) :
    secondOrderVelMatrix (creaseAngle g60Pattern)
      (fun m : Fin 6 ↦ v ⟨(Combinatorics.dihedralPermZMod 6 g (m.1 : ZMod 6)).val,
        ZMod.val_lt _⟩) = 0 := by
  have h0 := hv
  have h1 := secondOrder_rot1Vec _ h0
  have h2 := secondOrder_rot1Vec _ h1
  have h3 := secondOrder_rot1Vec _ h2
  have h4 := secondOrder_rot1Vec _ h3
  have h5 := secondOrder_rot1Vec _ h4
  have hr0 := secondOrder_ref0Vec _ h0
  have hr1 := secondOrder_rot1Vec _ hr0
  have hr2 := secondOrder_rot1Vec _ hr1
  have hr3 := secondOrder_rot1Vec _ hr2
  have hr4 := secondOrder_rot1Vec _ hr3
  have hr5 := secondOrder_rot1Vec _ hr4
  rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · convert h0 using 2; funext m; fin_cases m <;> rfl
  · convert h5 using 2; funext m; fin_cases m <;> simp [rot1Vec] <;> rfl
  · convert h4 using 2; funext m; fin_cases m <;> simp [rot1Vec] <;> rfl
  · convert h3 using 2; funext m; fin_cases m <;> simp [rot1Vec] <;> rfl
  · convert h2 using 2; funext m; fin_cases m <;> simp [rot1Vec] <;> rfl
  · convert h1 using 2; funext m; fin_cases m <;> simp [rot1Vec] <;> rfl
  · convert hr0 using 2; funext m; fin_cases m <;> simp [ref0Vec] <;> rfl
  · convert hr5 using 2; funext m; fin_cases m <;> simp [rot1Vec, ref0Vec] <;> rfl
  · convert hr4 using 2; funext m; fin_cases m <;> simp [rot1Vec, ref0Vec] <;> rfl
  · convert hr3 using 2; funext m; fin_cases m <;> simp [rot1Vec, ref0Vec] <;> rfl
  · convert hr2 using 2; funext m; fin_cases m <;> simp [rot1Vec, ref0Vec] <;> rfl
  · convert hr1 using 2; funext m; fin_cases m <;> simp [rot1Vec, ref0Vec] <;> rfl

private lemma admitsSecondOrderG60_mk_iff {k : ℕ} (f : Combinatorics.SurjectiveColoring 6 k) :
    AdmitsSecondOrderG60 ⟦Combinatorics.partitionOfColoring f⟧ ↔
      ∃ u : Fin k → ℝ, Function.Injective u ∧ (∃ c : Fin k, u c ≠ 0) ∧
        secondOrderVelMatrix (creaseAngle g60Pattern)
          (fun m : Fin 6 ↦ u (f.1 (m.1 : ZMod 6))) = 0 := by
  rw [admitsSecondOrderG60_iff]
  constructor
  · rintro ⟨v, hv_ne, hp, hmat⟩
    rw [Combinatorics.hasPattern_mk_iff_comp] at hp
    obtain ⟨g, hex⟩ := hp
    rw [Combinatorics.hasExactPartition_partitionOfColoring_iff] at hex
    let w : ZMod 6 → ℝ := fun x ↦ v ⟨(Combinatorics.dihedralPermZMod 6 g x).val, ZMod.val_lt _⟩
    let u : Fin k → ℝ := fun c ↦ w (Classical.choose (f.2 c))
    have huw : ∀ x : ZMod 6, u (f.1 x) = w x := fun x ↦
      (hex _ _).mpr (Classical.choose_spec (f.2 (f.1 x)))
    refine ⟨u, fun c₁ c₂ h12 ↦ ?_, ?_, ?_⟩
    · have hw := (hex _ _).mp h12
      rwa [Classical.choose_spec (f.2 c₁), Classical.choose_spec (f.2 c₂)] at hw
    · have hv_ex : ∃ m : Fin 6, v m ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨m, hm⟩ := hv_ex
      let x₀ : ZMod 6 := (Combinatorics.dihedralPermZMod 6 g)⁻¹ (m.1 : ZMod 6)
      refine ⟨f.1 x₀, ?_⟩
      rw [huw x₀]
      have hx₀ : Combinatorics.dihedralPermZMod 6 g x₀ = (m.1 : ZMod 6) :=
        Equiv.apply_symm_apply _ _
      have hm_eq : (⟨(Combinatorics.dihedralPermZMod 6 g x₀).val, ZMod.val_lt _⟩ : Fin 6) = m :=
        Fin.ext (by simp [hx₀])
      simpa [w, hm_eq] using hm
    · have hfun : (fun m : Fin 6 ↦ u (f.1 (m.1 : ZMod 6))) = fun m : Fin 6 ↦ w (m.1 : ZMod 6) :=
        funext fun m ↦ huw (m.1 : ZMod 6)
      rw [hfun]
      exact secondOrder_dihedralPerm g v hmat
  · rintro ⟨u, hinj, ⟨c₀, hc₀⟩, hmat⟩
    let v : Fin 6 → ℝ := fun m ↦ u (f.1 (m.1 : ZMod 6))
    refine ⟨v, ?_, ?_, hmat⟩
    · intro hv0
      obtain ⟨x₀, hx₀⟩ := f.2 c₀
      have hval := congrFun hv0 ⟨x₀.val, x₀.val_lt⟩
      change u (f.1 ((⟨x₀.val, x₀.val_lt⟩ : Fin 6).1 : ZMod 6)) = 0 at hval
      rw [fin_zmod6_cast, hx₀] at hval
      exact hc₀ hval
    · rw [Combinatorics.hasPattern_mk_iff_comp]
      refine ⟨1, ?_⟩
      rw [map_one, Equiv.Perm.coe_one, Function.comp_id,
        Combinatorics.hasExactPartition_partitionOfColoring_iff]
      intro x y
      change u (f.1 ((⟨x.val, x.val_lt⟩ : Fin 6).1 : ZMod 6)) =
        u (f.1 ((⟨y.val, y.val_lt⟩ : Fin 6).1 : ZMod 6)) ↔ _
      rw [fin_zmod6_cast, fin_zmod6_cast]
      exact hinj.eq_iff

private lemma admitsSecondOrderG60_tuple_iff {k : ℕ} (tup : Fin 6 → Fin k)
    (hsurj : ∀ c : Fin k, ∃ i : Fin 6, tup i = c) :
    AdmitsSecondOrderG60 ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 tup hsurj)⟧ ↔
      ∃ u : Fin k → ℝ, Function.Injective u ∧ (∃ c : Fin k, u c ≠ 0) ∧
        secondOrderVelMatrix (creaseAngle g60Pattern) (fun m : Fin 6 ↦ u (tup m)) = 0 := by
  rw [admitsSecondOrderG60_mk_iff]
  have hfn : ∀ u : Fin k → ℝ,
      (fun m : Fin 6 ↦ u ((coloringOfTuple6 tup hsurj).1 (m.1 : ZMod 6))) =
        fun m : Fin 6 ↦ u (tup m) := fun u ↦ by
    funext m
    change u (tup ⟨((m.1 : ZMod 6).val), ZMod.val_lt _⟩) = u (tup m)
    exact congrArg (u ∘ tup) (Fin.ext (natCast_zmod6_val m))
  simp_rw [hfn]

private lemma not_admits_of_lin {k : ℕ} (tup : Fin 6 → Fin k)
    (hsurj : ∀ c : Fin k, ∃ i : Fin 6, tup i = c)
    (himp : ∀ u : Fin k → ℝ, Function.Injective u →
      2 * u (tup 0) + u (tup 1) - u (tup 2) - 2 * u (tup 3) - u (tup 4) + u (tup 5) = 0 →
      u (tup 1) + u (tup 2) - u (tup 4) - u (tup 5) = 0 → False) :
    ¬ AdmitsSecondOrderG60 ⟦Combinatorics.partitionOfColoring (coloringOfTuple6 tup hsurj)⟧ := by
  rw [admitsSecondOrderG60_tuple_iff]
  rintro ⟨u, hinj, _, hmat⟩
  rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff] at hmat
  exact himp u hinj hmat.1 hmat.2.1

private lemma bracelet_ne_of_code {k : ℕ} (f₁ f₂ : Combinatorics.SurjectiveColoring 6 k)
    (hne : orbitMinCode f₁.1 ≠ orbitMinCode f₂.1) :
    (⟦Combinatorics.partitionOfColoring f₁⟧ : Combinatorics.BraceletPattern 6 k) ≠
      ⟦Combinatorics.partitionOfColoring f₂⟧ :=
  mt (bracelet_mk_eq_iff_orbitMinCode f₁ f₂).mp hne

/-- **Section 3 `(123232)` reduction (line 187)**: on `g60Pattern`, a velocity tuple
`![v₁, v₂, v₃, v₂, v₃, v₂]` satisfies `secondOrderVelMatrix (creaseAngle g60Pattern) v = 0`
if and only if `v₃ = v₁` and `v₂ = -(2 ± √3) * v₁` (collapsing to the `2`-color trifold mode). -/
theorem secondOrderVelMatrix_g60Pattern_pattern123232_iff (v₁ v₂ v₃ : ℝ) :
    secondOrderVelMatrix (creaseAngle g60Pattern) ![v₁, v₂, v₃, v₂, v₃, v₂] = 0 ↔
      v₃ = v₁ ∧ (v₂ = -(2 + Real.sqrt 3) * v₁ ∨ v₂ = -(2 - Real.sqrt 3) * v₁) := by
  rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h1, _, hq⟩
    have hv3 : v₃ = v₁ := by linarith
    rw [hv3] at hq ⊢
    refine ⟨rfl, ?_⟩
    have hfac : (v₂ + (2 + Real.sqrt 3) * v₁) * (v₂ + (2 - Real.sqrt 3) * v₁) = 0 := by
      calc (v₂ + (2 + Real.sqrt 3) * v₁) * (v₂ + (2 - Real.sqrt 3) * v₁)
          = v₂ ^ 2 + 4 * v₁ * v₂ + (4 - Real.sqrt 3 ^ 2) * v₁ ^ 2 := by ring
        _ = v₂ ^ 2 + 4 * v₁ * v₂ + v₁ ^ 2 := by rw [hs3_sq]; ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨rfl, hmode | hmode⟩ <;> rw [hmode] <;>
      refine ⟨by ring, by ring, ?_⟩ <;> nlinarith [hs3_sq]

/-- No `1`-color bracelet pattern admits a non-trivial second-order solution on `g60Pattern`
(Table 1, row 1). -/
theorem not_admitsSecondOrderG60_six_one (p : Combinatorics.BraceletPattern 6 1) :
    ¬ AdmitsSecondOrderG60 p := by
  have hp : p = ⟦Combinatorics.partitionOfColoring
      (coloringOfTuple6 ![0, 0, 0, 0, 0, 0] (by decide))⟧ := by
    have : Unique (Combinatorics.BraceletPattern 6 1) :=
      Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp card_braceletPattern_six_one)
    exact Subsingleton.elim _ _
  rw [hp, admitsSecondOrderG60_tuple_iff]
  rintro ⟨u, _, ⟨c, hc⟩, hmat⟩
  rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff] at hmat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmat
  have hu0 : u 0 = 0 := by nlinarith [hmat.2.2]
  fin_cases c
  exact hc hu0

/-- Complete `k = 2` second-order classification on `g60Pattern` (Table 1, row 2): a `2`-color
bracelet pattern admits a non-trivial second-order solution iff it is `trifoldBracelet` or
`bowTieBracelet`. -/
theorem admitsSecondOrderG60_six_two_iff (p : Combinatorics.BraceletPattern 6 2) :
    AdmitsSecondOrderG60 p ↔ p = trifoldBracelet ∨ p = bowTieBracelet := by
  obtain ⟨i, rfl⟩ := bijective_rep6_2.2 p
  have hne : ∀ j : Fin 7, j ≠ 6 → j ≠ 4 →
      ¬ ((⟦Combinatorics.partitionOfColoring (rep6_2 j)⟧ : Combinatorics.BraceletPattern 6 2) =
          trifoldBracelet ∨
        (⟦Combinatorics.partitionOfColoring (rep6_2 j)⟧ : Combinatorics.BraceletPattern 6 2) =
          bowTieBracelet) := by
    intro j hj6 hj4 h
    fin_cases j
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj4 rfl
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj6 rfl
  fin_cases i
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 0 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 1 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 2 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 3 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    refine ⟨![2, -1], fun a b hab ↦ ?_, ⟨0, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;> norm_num at hab
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]; norm_num
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 5 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨![-(2 + Real.sqrt 3), 1], fun a b hab ↦ ?_, ⟨1, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by ring, by ring, by nlinarith [hs3_sq]⟩

/-- Complete `k = 3` second-order classification on `g60Pattern` (Table 1, row 3, and Section 4.3,
line 273): a `3`-color bracelet pattern admits a non-trivial second-order solution iff it is
`oppositesBracelet` (`(123123)`) or `pattern111232` (`(111232)`). -/
theorem admitsSecondOrderG60_six_three_iff (p : Combinatorics.BraceletPattern 6 3) :
    AdmitsSecondOrderG60 p ↔ p = oppositesBracelet ∨ p = pattern111232 := by
  obtain ⟨i, rfl⟩ := bijective_rep6_3.2 p
  have hne : ∀ j : Fin 14, j ≠ 13 → j ≠ 3 →
      ¬ ((⟦Combinatorics.partitionOfColoring (rep6_3 j)⟧ : Combinatorics.BraceletPattern 6 3) =
          oppositesBracelet ∨
        (⟦Combinatorics.partitionOfColoring (rep6_3 j)⟧ : Combinatorics.BraceletPattern 6 3) =
          pattern111232) := by
    intro j hj13 hj3 h
    fin_cases j
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj3 rfl
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj13 rfl
  fin_cases i
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 1 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 0 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 1 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 2 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hs7_gt : 2 < Real.sqrt 7 := by nlinarith [hs7_sq, Real.sqrt_nonneg 7]
    have hs7_lt : Real.sqrt 7 < 3 := by nlinarith [hs7_sq, Real.sqrt_nonneg 7]
    refine ⟨![Real.sqrt 7, -7 + 2 * Real.sqrt 7, 7], fun a b hab ↦ ?_, ⟨2, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by ring, by ring, by nlinarith [hs7_sq]⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 1 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 4 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 5 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 6 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 7 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 1)) (by decide)),
      fun h ↦ absurd h (hne 8 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 9 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 10 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 11 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 0 = u 2)) (by decide)),
      fun h ↦ absurd h (hne 12 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    refine ⟨![-2, 3, 6], fun a b hab ↦ ?_, ⟨0, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;> norm_num at hab
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]; norm_num

/-- Complete `k = 4` second-order classification on `g60Pattern` (Table 1, row 4): a `4`-color
bracelet pattern admits a non-trivial second-order solution iff it is `iglooBracelet` (`(123432)`)
or `twoPairBracelet` (`(112234)`). -/
theorem admitsSecondOrderG60_six_four_iff (p : Combinatorics.BraceletPattern 6 4) :
    AdmitsSecondOrderG60 p ↔ p = iglooBracelet ∨ p = twoPairBracelet := by
  obtain ⟨i, rfl⟩ := bijective_rep6_4.2 p
  have hne : ∀ j : Fin 11, j ≠ 9 → j ≠ 2 →
      ¬ ((⟦Combinatorics.partitionOfColoring (rep6_4 j)⟧ : Combinatorics.BraceletPattern 6 4) =
          iglooBracelet ∨
        (⟦Combinatorics.partitionOfColoring (rep6_4 j)⟧ : Combinatorics.BraceletPattern 6 4) =
          twoPairBracelet) := by
    intro j hj9 hj2 h
    fin_cases j
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj2 rfl
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
    · exact hj9 rfl
    · rcases h with h | h <;> exact bracelet_ne_of_code _ _ (by decide) h
  fin_cases i
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 0 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 1 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    have hs15_sq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hs15_gt : (38 : ℝ) / 10 < Real.sqrt 15 := by nlinarith [hs15_sq, Real.sqrt_nonneg 15]
    have hs15_lt : Real.sqrt 15 < (39 : ℝ) / 10 := by nlinarith [hs15_sq, Real.sqrt_nonneg 15]
    refine ⟨![-7 + 2 * Real.sqrt 15, 2 + Real.sqrt 15, -16 + 3 * Real.sqrt 15, 11],
      fun a b hab ↦ ?_, ⟨3, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by ring, by ring, by nlinarith [hs15_sq]⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 3 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 4 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 5 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 6 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 7 (by decide) (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj _ h2 ↦
      absurd (hinj (by simp at h2; linarith : u 0 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 8 (by decide) (by decide))⟩
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr ?_⟩
    refine ⟨![1, 0, 2, -1], fun a b hab ↦ ?_, ⟨0, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;> norm_num at hab
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]; norm_num
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 _ ↦
      absurd (hinj (by simp at h1; linarith : u 2 = u 3)) (by decide)),
      fun h ↦ absurd h (hne 10 (by decide) (by decide))⟩

/-- Complete `k = 5` second-order classification on `g60Pattern` (Table 1, row 5): a `5`-color
bracelet pattern admits a non-trivial second-order solution iff it is `almostGeneralBracelet`
(`(112345)`). -/
theorem admitsSecondOrderG60_six_five_iff (p : Combinatorics.BraceletPattern 6 5) :
    AdmitsSecondOrderG60 p ↔ p = almostGeneralBracelet := by
  obtain ⟨i, rfl⟩ := bijective_rep6_5.2 p
  fin_cases i
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    change AdmitsSecondOrderG60 ⟦Combinatorics.partitionOfColoring
      (coloringOfTuple6 ![0, 0, 1, 2, 3, 4] (by decide))⟧
    refine (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr
      ⟨![16, -11, 24, 8, -3], fun a b hab ↦ ?_, ⟨0, by norm_num⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;> norm_num at hab
    · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]; norm_num
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 2 = u 4)) (by decide)),
      fun h ↦ absurd h (bracelet_ne_of_code _ _ (by decide))⟩
  · exact ⟨fun h ↦ absurd h (not_admits_of_lin _ (by decide) fun u hinj h1 h2 ↦
      absurd (hinj (by simp at h1 h2; linarith : u 1 = u 3)) (by decide)),
      fun h ↦ absurd h (bracelet_ne_of_code _ _ (by decide))⟩

/-- Complete `k = 6` second-order classification on `g60Pattern` (Table 1, row 6): the unique
`6`-color bracelet pattern `fullyGeneralBracelet` (`(123456)`) admits a non-trivial second-order
solution. -/
theorem admitsSecondOrderG60_six_six_iff (p : Combinatorics.BraceletPattern 6 6) :
    AdmitsSecondOrderG60 p ↔ p = fullyGeneralBracelet := by
  have hp : p = fullyGeneralBracelet := by
    have : Unique (Combinatorics.BraceletPattern 6 6) :=
      Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp card_braceletPattern_six_six)
    exact Subsingleton.elim _ _
  rw [hp, eq_self_iff_true, iff_true, fullyGeneralBracelet_def]
  refine (admitsSecondOrderG60_tuple_iff _ (by decide)).mpr
    ⟨![2, -4, -1, 0, -2, -3], fun a b hab ↦ ?_, ⟨0, by norm_num⟩, ?_⟩
  · fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;> norm_num at hab
  · rw [secondOrderVelMatrix_g60Pattern_eq_zero_iff]; norm_num

end Papers.arxiv_2108_12483
