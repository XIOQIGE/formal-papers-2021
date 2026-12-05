module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisar Tulenbaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "On the Lie-solvability of Novikov algebras", arXiv:2112.13457,
   https://arxiv.org/abs/2112.13457, DOI: https://doi.org/10.1142/s0219498823501177. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13457.IdentitiesAndIdeals
public import Papers.arxiv_2112_13457.SolvableRightNilpotent
public import Papers.arxiv_2112_13457.CharZeroCounterexample
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Lie.Solvable

/-!
# Lie-Solvable Novikov Algebras

Formalization of Section 3 and the main equivalence theorem of Tulenbaev, Umirbaev, and
Zhelyabin, *"On the Lie-solvability of Novikov algebras"* (`arXiv:2112.13457`), under standard
Lean axioms:

1. **Lie-metabelian Novikov algebras**: `IsLieMetabelian` (`⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0`), equivalence
   with `LieAlgebra.derivedSeries K N 2 = ⊥`, and Lie-solvability bridges.
2. **Vanishing of commutator associators**: `associator ⁅x, y⁆ ⁅z, t⁆ s = 0` over fields of
   characteristic `≠ 2`.
3. **Repaired associativity and commutativity of `[N, N]` and `(N, N, N)`**: unconditional
   `(N, N, N) ≤ [N, N]`, repaired commutativity and associativity under `IsLieMetabelian N`, and
   counterexamples on `NovikovWitt ℚ` without it.
4. **Nilpotency indices**: `(N, N, N)^3 = 0` and `[N, N]^4 = 0` for Lie-metabelian algebras.
5. **Quotients and main theorem**: `NovikovQuotient`, `[N, N]^4 ≤ [[N, N], [N, N]]`,
   `LieAlgebra.IsSolvable N ↔ NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K N h2)`,
   and non-vacuity on `CharZeroSplitExt ℚ`.

## Main declarations

- `IsLieMetabelian`, `isLieMetabelian_def`, `isLieMetabelian_iff`,
  `isLieMetabelian_iff_derivedSeries_two_eq_bot`, `lie_isSolvable_of_isLieMetabelian`,
  `isLieMetabelian_of_derivedSeries_le_two`, `associator_lie_lie_eq_zero`,
  `associator_eq_zero_of_mem_commSubmodule`
- `associatorSubmodule_le_commSubmodule`, `associatorSubalgebra_le_commSubalgebra`,
  `commSubalgebra_mul_comm`, `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`,
  `associatorSubalgebra_mul_assoc`
- `not_isLieMetabelian_novikovWitt`, `not_comm_commSubalgebra_novikovWitt`,
  `not_assoc_commSubalgebra_novikovWitt`, `not_comm_associatorSubalgebra_novikovWitt`,
  `not_assoc_associatorSubalgebra_novikovWitt`
- `associator_mid_comm_mul_comm_eq_zero`, `associator_comm_mul_comm_left_eq_zero`,
  `comm_mul_comm_mul_associator_eq_zero`, `lowerPower_three_associatorSubalgebra`,
  `lowerPower_four_commSubalgebra`
- `NovikovQuotient`, `NovikovQuotient.mk`, `NovikovQuotient.mk_surjective`,
  `NovikovQuotient.mk_eq_zero_iff`, `lowerPower_four_commSubalgebra_le_comm_comm`,
  `commSubalgebra_isRightNilpotent_of_lie_isSolvable`,
  `lie_isSolvable_iff_commSubalgebra_isRightNilpotent`,
  `charZeroSplitExt_comm_ideal_isRightNilpotent`

## Source correspondence

- `main.tex` (Section 3, lines 348–441; Abstract and Section 1):
  -  — `IsLieMetabelian`
  - ,  — `associator_lie_lie_eq_zero`
  -  (repaired) — `associatorSubmodule_le_commSubmodule`,
    `associatorSubalgebra_le_commSubalgebra`, `commSubalgebra_mul_comm`,
    `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`, `associatorSubalgebra_mul_assoc`
  - , , ,  —
    `associator_mid_comm_mul_comm_eq_zero`, `associator_comm_mul_comm_left_eq_zero`,
    `comm_mul_comm_mul_associator_eq_zero`
  -  — `lowerPower_three_associatorSubalgebra`, `lowerPower_four_commSubalgebra`
  -  — `commSubalgebra_isRightNilpotent_of_lie_isSolvable`
  - Abstract and Section 1 equivalence — `lie_isSolvable_iff_commSubalgebra_isRightNilpotent`

## Formalization Notes

- **Corollary 2 (lines 382–385 of `main.tex`)**:
  The statement of Corollary 2 asserts that for *any* Novikov algebra `N` over a field of
  characteristic `≠ 2`, the ideals `(N, N, N)` and `[N, N]` are associative and commutative (and
  `(N, N, N) ⊆ [N, N]`), omitting the hypothesis that `N` is Lie-metabelian.
  Its own proof immediately invokes `(\ref{g1})` and `(\ref{g2})` (Lemma 3). While
  `(N, N, N) ⊆ [N, N]` holds unconditionally (`associatorSubalgebra_le_commSubalgebra`),
  associativity and commutativity of `[N, N]` and `(N, N, N)` fail in general, as witnessed on
  the Novikov–Witt algebra `NovikovWitt ℚ` (`not_comm_commSubalgebra_novikovWitt`,
  `not_assoc_commSubalgebra_novikovWitt`, `not_comm_associatorSubalgebra_novikovWitt`,
  `not_assoc_associatorSubalgebra_novikovWitt`). The repaired results (`commSubalgebra_mul_comm`,
  `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`, `associatorSubalgebra_mul_assoc`)
  restore the missing hypothesis `IsLieMetabelian N`.
-/

public section

namespace Papers.arxiv_2112_13457

open NonAssocAlgebra

/-! ### 1. Lie-metabelian Novikov algebras -/

/-- A left Novikov ring `N` is *Lie-metabelian* if every nested commutator bracket
`⁅⁅x, y⁆, ⁅z, t⁆⁆` vanishes. -/
def IsLieMetabelian (N : Type*) [LeftNovikovRing N] : Prop :=
  ∀ x y z t : N, ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0

/-- Definitional unfolding of `IsLieMetabelian`. -/
theorem isLieMetabelian_def (N : Type*) [LeftNovikovRing N] :
    IsLieMetabelian N = (∀ x y z t : N, ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0) := by
  rfl

/-- Characterization of `IsLieMetabelian N`. -/
@[simp, grind =]
theorem isLieMetabelian_iff (N : Type*) [LeftNovikovRing N] :
    IsLieMetabelian N ↔ ∀ x y z t : N, ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 :=
  Iff.rfl

/-- A left Novikov `K`-algebra `N` is Lie-metabelian if and only if its second Lie derived ideal
`LieAlgebra.derivedSeries K N 2` vanishes. -/
theorem isLieMetabelian_iff_derivedSeries_two_eq_bot (K N : Type*) [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    IsLieMetabelian N ↔ LieAlgebra.derivedSeries K N 2 = ⊥ := by
  constructor
  · intro hMeta
    rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lie_le_iff]
    intro u hu v hv
    change u ∈ (LieAlgebra.derivedSeries K N 1 : Submodule K N) at hu
    change v ∈ (LieAlgebra.derivedSeries K N 1 : Submodule K N) at hv
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hu hv
    rw [LieSubmodule.mem_bot]
    induction hu using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨x, y, rfl⟩
      induction hv using Submodule.span_induction with
      | mem _ hw' => rcases hw' with ⟨z, t, rfl⟩; exact hMeta x y z t
      | zero => exact lie_zero _
      | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
      | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]
    | zero => exact zero_lie _
    | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul _ _ _ ha => rw [smul_lie, ha, smul_zero]
  · intro hbot x y z t
    rw [← LieSubmodule.mem_bot (R := K) (L := N), ← hbot, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie
      (LieSubmodule.lie_mem_lie trivial trivial) (LieSubmodule.lie_mem_lie trivial trivial)

/-- Every Lie-metabelian left Novikov ring is Lie-solvable. -/
theorem lie_isSolvable_of_isLieMetabelian {N : Type*} [LeftNovikovRing N]
    (h : IsLieMetabelian N) : LieAlgebra.IsSolvable N :=
  LieAlgebra.IsSolvable.mk (R := ℤ)
    ((isLieMetabelian_iff_derivedSeries_two_eq_bot ℤ N).mp h)

/-- Any left Novikov `K`-algebra whose Lie derived series vanishes at index `k ≤ 2` is
Lie-metabelian. -/
theorem isLieMetabelian_of_derivedSeries_le_two {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {k : ℕ} (hk : k ≤ 2)
    (h : LieAlgebra.derivedSeries K N k = ⊥) : IsLieMetabelian N := by
  rw [isLieMetabelian_iff_derivedSeries_two_eq_bot K N, LieAlgebra.derivedSeries_def, eq_bot_iff]
  rw [LieAlgebra.derivedSeries_def] at h
  have hle := LieAlgebra.derivedSeriesOfIdeal_antitone (R := K) (L := N) ⊤ hk
  rwa [h] at hle

/-! ### 2. Vanishing of commutator associators -/

private theorem lie_comm_mul_comm_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (a b x y z : N) : ⁅⁅a, b⁆ * x, ⁅y, z⁆⁆ = 0 := by
  rw [comm_mul_eq_half_add_comm h2, smul_lie, add_lie, hMeta (a * x) b y z,
    hMeta a (b * x) y z, add_zero, smul_zero]

/-- In a Lie-metabelian left Novikov `K`-algebra over a field `K` of characteristic `≠ 2`, any
associator with two commutator entries on the left vanishes:
`associator ⁅x, y⁆ ⁅z, t⁆ s = 0`. -/
theorem associator_lie_lie_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (x y z t s : N) : associator ⁅x, y⁆ ⁅z, t⁆ s = 0 := by
  have hcomm : ⁅x, y⁆ * ⁅z, t⁆ = ⁅z, t⁆ * ⁅x, y⁆ := by
    have hlie : ⁅⁅x, y⁆, ⁅z, t⁆⁆ = 0 := hMeta x y z t
    rwa [Ring.lie_def, sub_eq_zero] at hlie
  calc
    associator ⁅x, y⁆ ⁅z, t⁆ s = (⁅x, y⁆ * ⁅z, t⁆) * s - ⁅x, y⁆ * (⁅z, t⁆ * s) :=
      associator_apply _ _ _
    _ = (⁅z, t⁆ * s) * ⁅x, y⁆ - ⁅x, y⁆ * (⁅z, t⁆ * s) := by
      rw [hcomm, LeftNovikovRing.mul_right_comm]
    _ = ⁅⁅z, t⁆ * s, ⁅x, y⁆⁆ := (Ring.lie_def _ _).symm
    _ = 0 := lie_comm_mul_comm_eq_zero h2 hMeta z t s x y

/-- In a Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`,
`associator u v s = 0` for all `u, v ∈ commSubmodule K ⊤ ⊤` and `s : N`. -/
theorem associator_eq_zero_of_mem_commSubmodule {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    {u v : N} (hu : u ∈ commSubmodule K (⊤ : Submodule K N) ⊤)
    (hv : v ∈ commSubmodule K (⊤ : Submodule K N) ⊤) (s : N) :
    associator u v s = 0 := by
  rw [commSubmodule_def] at hu hv
  induction hu using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨x, _, y, _, rfl⟩
    induction hv using Submodule.span_induction with
    | mem _ hw' =>
      rcases hw' with ⟨z, _, t, _, rfl⟩; exact associator_lie_lie_eq_zero h2 hMeta x y z t s
    | zero => simp only [associator_apply, mul_zero, zero_mul, sub_zero]
    | add _ _ _ _ ha hb =>
      simp only [associator_apply, mul_add, add_mul, sub_eq_zero] at ha hb ⊢; grind
    | smul c _ _ ha =>
      simp only [associator_apply, mul_smul_comm, smul_mul_assoc, sub_eq_zero] at ha ⊢
      exact congrArg (c • ·) ha
  | zero => simp only [associator_apply, zero_mul, sub_self]
  | add _ _ _ _ ha hb =>
    simp only [associator_apply, add_mul, sub_eq_zero] at ha hb ⊢; grind
  | smul c _ _ ha =>
    simp only [associator_apply, smul_mul_assoc, sub_eq_zero] at ha ⊢; exact congrArg (c • ·) ha

/-! ### 3. Repaired Corollary 2 and counterexamples on `NovikovWitt ℚ` -/

/-- Over a field `K` of characteristic `≠ 2`, the associator submodule `(N, N, N)` is contained in
the commutator submodule `[N, N]` unconditionally. -/
theorem associatorSubmodule_le_commSubmodule {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    associatorSubmodule K N ≤ commSubmodule K (⊤ : Submodule K N) ⊤ := by
  rw [associatorSubmodule_le_iff]; intro a b c; rw [associator_eq_half_sub_comm h2]
  exact (commSubmodule K (⊤ : Submodule K N) ⊤).smul_mem (2 : K)⁻¹
    ((commSubmodule K (⊤ : Submodule K N) ⊤).sub_mem
      (lie_mem_commSubmodule trivial trivial) (lie_mem_commSubmodule trivial trivial))

/-- Over a field `K` of characteristic `≠ 2`, the associator ideal `associatorSubalgebra K N` is
contained in the commutator ideal `commSubalgebra K N h2` unconditionally. -/
theorem associatorSubalgebra_le_commSubalgebra {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    associatorSubalgebra K N ≤ commSubalgebra K N h2 := fun x hx ↦
  (mem_commSubalgebra_iff h2 x).mpr
    (associatorSubmodule_le_commSubmodule h2 ((mem_associatorSubalgebra_iff x).mp hx))

private theorem mem_derivedSeries_one_of_mem_commSubmodule {K N : Type*} [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] {u : N}
    (hu : u ∈ commSubmodule K (⊤ : Submodule K N) ⊤) :
    u ∈ LieAlgebra.derivedSeries K N 1 := by
  rw [commSubmodule_def] at hu
  change u ∈ (LieAlgebra.derivedSeries K N 1 : Submodule K N)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  refine Submodule.span_mono ?_ hu
  rintro _ ⟨a, _, b, _, rfl⟩; exact ⟨a, b, rfl⟩

private theorem lie_eq_zero_of_mem_commSubmodule {K N : Type*} [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    {u v : N} (hu : u ∈ commSubmodule K (⊤ : Submodule K N) ⊤)
    (hv : v ∈ commSubmodule K (⊤ : Submodule K N) ⊤) : ⁅u, v⁆ = 0 := by
  have hmem : ⁅u, v⁆ ∈ LieAlgebra.derivedSeries K N 2 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie (mem_derivedSeries_one_of_mem_commSubmodule hu)
      (mem_derivedSeries_one_of_mem_commSubmodule hv)
  rw [(isLieMetabelian_iff_derivedSeries_two_eq_bot K N).mp hMeta, LieSubmodule.mem_bot] at hmem
  exact hmem

/-- In a Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`, the
commutator ideal `commSubalgebra K N h2` is commutative. -/
theorem commSubalgebra_mul_comm {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (u v : commSubalgebra K N h2) : u * v = v * u := by
  apply Subtype.ext; apply sub_eq_zero.mp; change ⁅(u : N), (v : N)⁆ = 0
  exact lie_eq_zero_of_mem_commSubmodule hMeta
    ((mem_commSubalgebra_iff h2 (u : N)).mp u.2) ((mem_commSubalgebra_iff h2 (v : N)).mp v.2)

/-- In a Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`, the
commutator ideal `commSubalgebra K N h2` is associative. -/
theorem commSubalgebra_mul_assoc {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (u v w : commSubalgebra K N h2) : (u * v) * w = u * (v * w) := by
  apply Subtype.ext; apply sub_eq_zero.mp; change associator (u : N) (v : N) (w : N) = 0
  exact associator_eq_zero_of_mem_commSubmodule h2 hMeta
    ((mem_commSubalgebra_iff h2 (u : N)).mp u.2) ((mem_commSubalgebra_iff h2 (v : N)).mp v.2)
    (w : N)

/-- In a Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`, the
associator ideal `associatorSubalgebra K N` is commutative. -/
theorem associatorSubalgebra_mul_comm {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (u v : associatorSubalgebra K N) : u * v = v * u := by
  apply Subtype.ext; apply sub_eq_zero.mp; change ⁅(u : N), (v : N)⁆ = 0
  exact lie_eq_zero_of_mem_commSubmodule hMeta
    ((mem_commSubalgebra_iff h2 (u : N)).mp (associatorSubalgebra_le_commSubalgebra h2 u.2))
    ((mem_commSubalgebra_iff h2 (v : N)).mp (associatorSubalgebra_le_commSubalgebra h2 v.2))

/-- In a Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`, the
associator ideal `associatorSubalgebra K N` is associative. -/
theorem associatorSubalgebra_mul_assoc {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (u v w : associatorSubalgebra K N) : (u * v) * w = u * (v * w) := by
  apply Subtype.ext; apply sub_eq_zero.mp; change associator (u : N) (v : N) (w : N) = 0
  exact associator_eq_zero_of_mem_commSubmodule h2 hMeta
    ((mem_commSubalgebra_iff h2 (u : N)).mp (associatorSubalgebra_le_commSubalgebra h2 u.2))
    ((mem_commSubalgebra_iff h2 (v : N)).mp (associatorSubalgebra_le_commSubalgebra h2 v.2))
    (w : N)

private theorem associator_witt002 :
    associator (wittBasis ℚ 0) (wittBasis ℚ 0) (wittBasis ℚ 2) =
      -((2 : ℚ) • wittBasis ℚ 0) := by
  rw [associator_apply, wittBasis_mul, wittBasis_mul, zero_smul, zero_mul, zero_sub,
    mul_smul_comm, wittBasis_mul]
  simp only [Nat.reduceAdd, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ]; norm_num

private theorem associator_witt112 :
    associator (wittBasis ℚ 1) (wittBasis ℚ 1) (wittBasis ℚ 2) =
      -((2 : ℚ) • wittBasis ℚ 2) := by
  rw [associator_apply, wittBasis_mul, wittBasis_mul, one_smul, wittBasis_mul,
    mul_smul_comm, wittBasis_mul]
  simp only [show 2 - 1 + 2 - 1 = 2 by omega]
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← sub_smul]; norm_num

private theorem witt0_mem_associatorSubalgebra :
    wittBasis ℚ 0 ∈ associatorSubalgebra ℚ (NovikovWitt ℚ) := by
  rw [mem_associatorSubalgebra_iff]
  have ha := associator_mem_associatorSubmodule ℚ (wittBasis ℚ 0) (wittBasis ℚ 0) (wittBasis ℚ 2)
  rw [associator_witt002] at ha
  simpa [smul_neg, smul_smul] using
    (associatorSubmodule ℚ (NovikovWitt ℚ)).smul_mem (-(2 : ℚ)⁻¹) ha

private theorem witt2_mem_associatorSubalgebra :
    wittBasis ℚ 2 ∈ associatorSubalgebra ℚ (NovikovWitt ℚ) := by
  rw [mem_associatorSubalgebra_iff]
  have ha := associator_mem_associatorSubmodule ℚ (wittBasis ℚ 1) (wittBasis ℚ 1) (wittBasis ℚ 2)
  rw [associator_witt112] at ha
  simpa [smul_neg, smul_smul] using
    (associatorSubmodule ℚ (NovikovWitt ℚ)).smul_mem (-(2 : ℚ)⁻¹) ha

private theorem witt0_mul_witt2_ne_witt2_mul_witt0 :
    wittBasis ℚ 0 * wittBasis ℚ 2 ≠ wittBasis ℚ 2 * wittBasis ℚ 0 := by
  rw [wittBasis_mul, wittBasis_mul, zero_smul, ← Nat.cast_smul_eq_nsmul ℚ]
  exact fun h ↦ wittBasis_ne_zero ℚ 1 ((smul_eq_zero.mp h).resolve_left (by norm_num))

private theorem witt002_not_assoc :
    (wittBasis ℚ 0 * wittBasis ℚ 0) * wittBasis ℚ 2 ≠
      wittBasis ℚ 0 * (wittBasis ℚ 0 * wittBasis ℚ 2) := by
  intro h
  have ha : associator (wittBasis ℚ 0) (wittBasis ℚ 0) (wittBasis ℚ 2) = 0 := sub_eq_zero.mpr h
  rw [associator_witt002, neg_eq_zero] at ha
  exact wittBasis_ne_zero ℚ 0 ((smul_eq_zero.mp ha).resolve_left (by norm_num))

/-- The Novikov–Witt algebra `NovikovWitt ℚ` is not Lie-metabelian. -/
theorem not_isLieMetabelian_novikovWitt : ¬ IsLieMetabelian (NovikovWitt ℚ) := by
  intro hMeta
  have h := hMeta (wittBasis ℚ 0) (wittBasis ℚ 1) (wittBasis ℚ 1) (wittBasis ℚ 2)
  simp only [wittBasis_lie] at h; norm_num at h; rw [← Int.cast_smul_eq_zsmul ℚ] at h
  exact wittBasis_ne_zero ℚ 1 ((smul_eq_zero.mp h).resolve_left (by norm_num))

/-- Counterexample showing commutativity of `[N, N]` fails without `IsLieMetabelian`:
the commutator ideal of `NovikovWitt ℚ` is not commutative. -/
theorem not_comm_commSubalgebra_novikovWitt :
    ¬ ∀ u v : commSubalgebra ℚ (NovikovWitt ℚ) two_ne_zero, u * v = v * u := fun h ↦
  witt0_mul_witt2_ne_witt2_mul_witt0 <| congrArg Subtype.val <|
    h ⟨wittBasis ℚ 0, associatorSubalgebra_le_commSubalgebra _ witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 2, associatorSubalgebra_le_commSubalgebra _ witt2_mem_associatorSubalgebra⟩

/-- Counterexample showing associativity of `[N, N]` fails without `IsLieMetabelian`:
the commutator ideal of `NovikovWitt ℚ` is not associative. -/
theorem not_assoc_commSubalgebra_novikovWitt :
    ¬ ∀ u v w : commSubalgebra ℚ (NovikovWitt ℚ) two_ne_zero, (u * v) * w = u * (v * w) := fun h ↦
  witt002_not_assoc <| congrArg Subtype.val <|
    h ⟨wittBasis ℚ 0, associatorSubalgebra_le_commSubalgebra _ witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 0, associatorSubalgebra_le_commSubalgebra _ witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 2, associatorSubalgebra_le_commSubalgebra _ witt2_mem_associatorSubalgebra⟩

/-- Counterexample showing commutativity of `(N, N, N)` fails without `IsLieMetabelian`:
the associator ideal of `NovikovWitt ℚ` is not commutative. -/
theorem not_comm_associatorSubalgebra_novikovWitt :
    ¬ ∀ u v : associatorSubalgebra ℚ (NovikovWitt ℚ), u * v = v * u := fun h ↦
  witt0_mul_witt2_ne_witt2_mul_witt0 <| congrArg Subtype.val <|
    h ⟨wittBasis ℚ 0, witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 2, witt2_mem_associatorSubalgebra⟩

/-- Counterexample showing associativity of `(N, N, N)` fails without `IsLieMetabelian`:
the associator ideal of `NovikovWitt ℚ` is not associative. -/
theorem not_assoc_associatorSubalgebra_novikovWitt :
    ¬ ∀ u v w : associatorSubalgebra ℚ (NovikovWitt ℚ), (u * v) * w = u * (v * w) := fun h ↦
  witt002_not_assoc <| congrArg Subtype.val <|
    h ⟨wittBasis ℚ 0, witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 0, witt0_mem_associatorSubalgebra⟩
      ⟨wittBasis ℚ 2, witt2_mem_associatorSubalgebra⟩

/-! ### 4. Identities and nilpotency indices for Lie-metabelian algebras -/

/-- In any Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`,
`associator x ⁅y, z⁆ t * ⁅a, b⁆ = 0`. -/
theorem associator_mid_comm_mul_comm_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (x y z t a b : N) : associator x ⁅y, z⁆ t * ⁅a, b⁆ = 0 := by
  rw [← associator_mul_left]
  exact associator_eq_zero_of_mem_commSubmodule h2 hMeta
    ((commSubmodule_top_isTwoSidedIdeal h2).1 x ⁅a, b⁆ (lie_mem_commSubmodule trivial trivial))
    (lie_mem_commSubmodule trivial trivial) t

/-- In any Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`,
`associator (⁅x, y⁆ * ⁅z, t⁆) a b = 0`. -/
theorem associator_comm_mul_comm_left_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (x y z t a b : N) : associator (⁅x, y⁆ * ⁅z, t⁆) a b = 0 := by
  rw [associator_mul_left, LeftPreLieRing.assoc_symm ⁅x, y⁆ a b]
  exact associator_mid_comm_mul_comm_eq_zero h2 hMeta a x y b z t

/-- In any Lie-metabelian left Novikov `K`-algebra over a field of characteristic `≠ 2`,
`(⁅x, y⁆ * ⁅z, t⁆) * associator a b c = 0`. -/
theorem comm_mul_comm_mul_associator_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    (x y z t a b c : N) : (⁅x, y⁆ * ⁅z, t⁆) * associator a b c = 0 := by
  have hteich := teichmuller_identity (⁅x, y⁆ * ⁅z, t⁆) a b c
  have h1 := associator_comm_mul_comm_left_eq_zero h2 hMeta x y z t a (b * c)
  have h2' := associator_comm_mul_comm_left_eq_zero h2 hMeta x y z t (a * b) c
  have h3 : associator ((⁅x, y⁆ * ⁅z, t⁆) * a) b c = 0 := by
    rw [associator_mul_left, associator_comm_mul_comm_left_eq_zero h2 hMeta x y z t b c, zero_mul]
  have h4 := associator_comm_mul_comm_left_eq_zero h2 hMeta x y z t a b
  rw [h1, h2', h3, h4, zero_mul] at hteich
  simpa only [sub_zero, zero_add, add_zero] using hteich.symm

private theorem comm_mul_comm_mul_assoc_eq_zero {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    {u v w : N} (hu : u ∈ commSubmodule K (⊤ : Submodule K N) ⊤)
    (hv : v ∈ commSubmodule K (⊤ : Submodule K N) ⊤)
    (hw : w ∈ associatorSubmodule K N) : (u * v) * w = 0 := by
  rw [commSubmodule_def] at hu hv; rw [associatorSubmodule_def] at hw
  induction hu using Submodule.span_induction with
  | mem _ hp =>
    rcases hp with ⟨x, _, y, _, rfl⟩
    induction hv using Submodule.span_induction with
    | mem _ hq =>
      rcases hq with ⟨z, _, t, _, rfl⟩
      induction hw using Submodule.span_induction with
      | mem _ hr =>
        rcases hr with ⟨a, b, c, rfl⟩
        exact comm_mul_comm_mul_associator_eq_zero h2 hMeta x y z t a b c
      | zero => exact mul_zero _
      | add _ _ _ _ ha hb => rw [mul_add, ha, hb, add_zero]
      | smul _ _ _ ha => rw [mul_smul_comm, ha, smul_zero]
    | zero => rw [mul_zero, zero_mul]
    | add _ _ _ _ ha hb => rw [mul_add, add_mul, ha, hb, add_zero]
    | smul _ _ _ ha => rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]
  | zero => rw [zero_mul, zero_mul]
  | add _ _ _ _ ha hb => rw [add_mul, add_mul, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_mul_assoc, smul_mul_assoc, ha, smul_zero]

private theorem mul_mem_associatorSubmodule_of_mem_commSubmodule {K N : Type*} [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (x : N)
    {v : N} (hv : v ∈ commSubmodule K (⊤ : Submodule K N) ⊤) :
    x * v ∈ associatorSubmodule K N := by
  rw [commSubmodule_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ hw => rcases hw with ⟨y, _, z, _, rfl⟩; exact mul_comm_mem_associatorSubmodule K x y z
  | zero => rw [mul_zero]; exact (associatorSubmodule K N).zero_mem
  | add _ _ _ _ ha hb => rw [mul_add]; exact (associatorSubmodule K N).add_mem ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact (associatorSubmodule K N).smul_mem c ha

private theorem mem_lowerPower_two_commSubalgebra_mem_associator {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    {x : commSubalgebra K N h2}
    (hx : x ∈ NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 2) :
    (x : N) ∈ associatorSubmodule K N := by
  rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
    NonAssocAlgebra.mulSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨a, _, b, _, rfl⟩
    exact mul_mem_associatorSubmodule_of_mem_commSubmodule (a : N)
      ((mem_commSubalgebra_iff h2 (b : N)).mp b.2)
  | zero => exact (associatorSubmodule K N).zero_mem
  | add _ _ _ _ ha hb => exact (associatorSubmodule K N).add_mem ha hb
  | smul c _ _ ha => exact (associatorSubmodule K N).smul_mem c ha

/-- Over a field `K` of characteristic `≠ 2`, the third lower power of the associator ideal
`(N, N, N)` of any Lie-metabelian left Novikov `K`-algebra vanishes:
`NonAssocAlgebra.lowerPower K (associatorSubalgebra K N) 3 = ⊥`. -/
theorem lowerPower_three_associatorSubalgebra {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N) :
    NonAssocAlgebra.lowerPower K (associatorSubalgebra K N) 3 = ⊥ := by
  let A := associatorSubalgebra K N
  have h21 : ∀ z ∈ NonAssocAlgebra.lowerPower K A 2, ∀ w : A, z * w = 0 := by
    intro z hz w
    rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_def] at hz
    induction hz using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨x₁, _, x₂, _, rfl⟩
      exact Subtype.ext <| comm_mul_comm_mul_assoc_eq_zero h2 hMeta
        ((mem_commSubalgebra_iff h2 (x₁ : N)).mp (associatorSubalgebra_le_commSubalgebra h2 x₁.2))
        ((mem_commSubalgebra_iff h2 (x₂ : N)).mp (associatorSubalgebra_le_commSubalgebra h2 x₂.2))
        ((mem_associatorSubalgebra_iff (w : N)).mp w.2)
    | zero => exact zero_mul w
    | add _ _ _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul _ _ _ ha => rw [smul_mul_assoc, ha, smul_zero]
  rw [eq_bot_iff, NonAssocAlgebra.lowerPower_eq_iSup K A (by omega)]
  refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · rw [show 3 - 1 = 2 by omega] at hy
    rw [associatorSubalgebra_mul_comm h2 hMeta x y]; exact h21 y hy x
  · exact h21 x hx y

private theorem lowerPower_two_mul_two_commSubalgebra {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    {x y : commSubalgebra K N h2}
    (hx : x ∈ NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 2)
    (hy : y ∈ NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 2) : x * y = 0 := by
  have hyA := mem_lowerPower_two_commSubalgebra_mem_associator h2 hy
  rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
    NonAssocAlgebra.mulSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨x₁, _, x₂, _, rfl⟩
    exact Subtype.ext <| comm_mul_comm_mul_assoc_eq_zero h2 hMeta
      ((mem_commSubalgebra_iff h2 (x₁ : N)).mp x₁.2)
      ((mem_commSubalgebra_iff h2 (x₂ : N)).mp x₂.2) hyA
  | zero => exact zero_mul y
  | add _ _ _ _ ha hb => rw [add_mul, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_mul_assoc, ha, smul_zero]

private theorem lowerPower_three_mul_one_commSubalgebra {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N)
    {x y : commSubalgebra K N h2}
    (hx : x ∈ NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 3) : x * y = 0 := by
  let M := commSubalgebra K N h2
  have hsq : ∀ a b : M, a * b ∈ NonAssocAlgebra.lowerPower K M 2 := fun a b ↦ by
    rw [NonAssocAlgebra.lowerPower_two]; exact NonAssocAlgebra.mul_mem_squareSubmodule a b
  have hle : NonAssocAlgebra.lowerPower K M 3 ≤ LinearMap.ker (LinearMap.mulRight K y) := by
    rw [NonAssocAlgebra.lowerPower_eq_iSup K M (by omega)]
    refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro u hu v hv
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [show 3 - 1 = 2 by omega, NonAssocAlgebra.lowerPower_two,
        NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hv
      induction hv using Submodule.span_induction with
      | mem _ hw =>
        rcases hw with ⟨b₁, _, b₂, _, rfl⟩
        rw [commSubalgebra_mul_assoc h2 hMeta u (b₁ * b₂) y,
          commSubalgebra_mul_assoc h2 hMeta b₁ b₂ y,
          ← commSubalgebra_mul_assoc h2 hMeta u b₁ (b₂ * y)]
        exact lowerPower_two_mul_two_commSubalgebra h2 hMeta (hsq u b₁) (hsq b₂ y)
      | zero => rw [mul_zero, zero_mul]
      | add _ _ _ _ hp hq => rw [mul_add, add_mul, hp, hq, add_zero]
      | smul _ _ _ hp => rw [mul_smul_comm, smul_mul_assoc, hp, smul_zero]
    · rw [commSubalgebra_mul_assoc h2 hMeta u v y]
      exact lowerPower_two_mul_two_commSubalgebra h2 hMeta hu (hsq v y)
  exact LinearMap.mem_ker.mp (hle hx)

/-- Over a field `K` of characteristic `≠ 2`, the fourth lower power of the commutator ideal
`[N, N]` of any Lie-metabelian left Novikov `K`-algebra vanishes:
`NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 4 = ⊥`. -/
theorem lowerPower_four_commSubalgebra {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (hMeta : IsLieMetabelian N) :
    NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 4 = ⊥ := by
  rw [eq_bot_iff, NonAssocAlgebra.lowerPower_eq_iSup K (commSubalgebra K N h2) (by omega)]
  refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
  · rw [show 4 - 1 = 3 by omega] at hy
    rw [commSubalgebra_mul_comm h2 hMeta x y]
    exact lowerPower_three_mul_one_commSubalgebra h2 hMeta hy
  · rw [show 4 - 2 = 2 by omega] at hy
    exact lowerPower_two_mul_two_commSubalgebra h2 hMeta hx hy
  · exact lowerPower_three_mul_one_commSubalgebra h2 hMeta hx

/-! ### 5. Quotient left Novikov algebras and the main characterization -/

/-- Quotient of a left Novikov `K`-algebra `N` by a two-sided ideal submodule `I`. -/
@[ext]
structure NovikovQuotient (K : Type*) {N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (I : Submodule K N)
    (hI : IsTwoSidedIdealSubmodule K I) where
  /-- Wraps an element of `N ⧸ I` into `NovikovQuotient K I hI`. -/
  ofQuot ::
  /-- Underlying coset in `N ⧸ I`. -/
  toQuot : N ⧸ I

namespace NovikovQuotient

section Instances

variable {K N : Type*} [CommRing K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
  {I : Submodule K N} {hI : IsTwoSidedIdealSubmodule K I}

instance instZero : Zero (NovikovQuotient K I hI) := ⟨⟨0⟩⟩
instance instInhabited : Inhabited (NovikovQuotient K I hI) := ⟨0⟩
instance instAdd : Add (NovikovQuotient K I hI) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
instance instNeg : Neg (NovikovQuotient K I hI) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
instance instSub : Sub (NovikovQuotient K I hI) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
instance instSMul {S : Type*} [SMul S (N ⧸ I)] : SMul S (NovikovQuotient K I hI) :=
  ⟨fun s x ↦ ⟨s • x.toQuot⟩⟩

@[simp, grind =] theorem zero_toQuot : (0 : NovikovQuotient K I hI).toQuot = 0 := by rfl
@[simp, grind =] theorem add_toQuot (x y : NovikovQuotient K I hI) :
    (x + y).toQuot = x.toQuot + y.toQuot := by rfl
@[simp, grind =] theorem neg_toQuot (x : NovikovQuotient K I hI) :
    (-x).toQuot = -x.toQuot := by rfl
@[simp, grind =] theorem sub_toQuot (x y : NovikovQuotient K I hI) :
    (x - y).toQuot = x.toQuot - y.toQuot := by rfl
@[simp, grind =] theorem smul_toQuot {S : Type*} [SMul S (N ⧸ I)] (s : S)
    (x : NovikovQuotient K I hI) : (s • x).toQuot = s • x.toQuot := by rfl

instance instMul : Mul (NovikovQuotient K I hI) :=
  ⟨fun x y ↦
    ⟨Quotient.liftOn₂' x.toQuot y.toQuot (fun a b : N ↦ (Submodule.Quotient.mk (a * b) : N ⧸ I))
      fun a₁ b₁ a₂ b₂ ha hb ↦ by
        rw [Submodule.quotientRel_def] at ha hb
        rw [Submodule.Quotient.eq,
          show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by
            rw [sub_mul, mul_sub, sub_add_sub_cancel]]
        exact I.add_mem (hI.2 (a₁ - a₂) ha b₁) (hI.1 a₂ (b₁ - b₂) hb)⟩⟩

private theorem induction_on {P : NovikovQuotient K I hI → Prop} (x : NovikovQuotient K I hI)
    (h : ∀ a : N, P ⟨Submodule.Quotient.mk a⟩) : P x := by
  rcases x with ⟨q⟩; exact Submodule.Quotient.induction_on I q h

private theorem induction_on₂ {P : NovikovQuotient K I hI → NovikovQuotient K I hI → Prop}
    (x y : NovikovQuotient K I hI)
    (h : ∀ a b : N, P ⟨Submodule.Quotient.mk a⟩ ⟨Submodule.Quotient.mk b⟩) : P x y :=
  induction_on (P := fun x ↦ P x y) x fun a ↦
    induction_on (P := P ⟨Submodule.Quotient.mk a⟩) y fun b ↦ h a b

private theorem induction_on₃ {P : NovikovQuotient K I hI → NovikovQuotient K I hI →
      NovikovQuotient K I hI → Prop} (x y z : NovikovQuotient K I hI)
    (h : ∀ a b c : N, P ⟨Submodule.Quotient.mk a⟩ ⟨Submodule.Quotient.mk b⟩
      ⟨Submodule.Quotient.mk c⟩) : P x y z :=
  induction_on (P := fun x ↦ P x y z) x fun a ↦
    induction_on₂ (P := P ⟨Submodule.Quotient.mk a⟩) y z fun b c ↦ h a b c

instance instAddCommGroup : AddCommGroup (NovikovQuotient K I hI) :=
  Function.Injective.addCommGroup toQuot (fun _ _ ↦ NovikovQuotient.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module K (NovikovQuotient K I hI) :=
  Function.Injective.module K ⟨⟨toQuot, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ NovikovQuotient.ext) (fun _ _ ↦ rfl)

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NovikovQuotient K I hI) where
  __ := (inferInstance : AddCommGroup (NovikovQuotient K I hI))
  left_distrib x y z := by
    exact induction_on₃ (P := fun x y z ↦ x * (y + z) = x * y + x * z) x y z fun a b c ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (mul_add a b c))
  right_distrib x y z := by
    exact induction_on₃ (P := fun x y z ↦ (x + y) * z = x * z + y * z) x y z fun a b c ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (add_mul a b c))
  zero_mul x := by
    exact induction_on (P := fun x ↦ 0 * x = 0) x fun a ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (zero_mul a))
  mul_zero x := by
    exact induction_on (P := fun x ↦ x * 0 = 0) x fun a ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (mul_zero a))

instance instLeftNovikovRing : LeftNovikovRing (NovikovQuotient K I hI) where
  assoc_symm' x y z := by
    exact induction_on₃ (P := fun x y z ↦ (x * y) * z - x * (y * z) = (y * x) * z - y * (x * z))
      x y z fun a b c ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (LeftPreLieRing.assoc_symm a b c))
  mul_right_comm' x y z := by
    exact induction_on₃ (P := fun x y z ↦ (x * y) * z = (x * z) * y) x y z fun a b c ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (LeftNovikovRing.mul_right_comm a b c))

instance instLeftNovikovAlgebra : LeftNovikovAlgebra K (NovikovQuotient K I hI) where
  smul_assoc r x y := by
    exact induction_on₂ (P := fun x y ↦ (r • x) * y = r • (x * y)) x y fun a b ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (smul_mul_assoc r a b))
  smul_comm r x y := by
    exact induction_on₂ (P := fun x y ↦ r • (x * y) = x * (r • y)) x y fun a b ↦
      NovikovQuotient.ext (congrArg Submodule.Quotient.mk (mul_smul_comm r a b).symm)

end Instances

section QuotientMap

variable (K : Type*) {N : Type*} [CommRing K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
  (I : Submodule K N) (hI : IsTwoSidedIdealSubmodule K I)

/-- Canonical surjective non-unital `K`-algebra homomorphism `N →ₙₐ[K] NovikovQuotient K I hI`. -/
def mk : N →ₙₐ[K] NovikovQuotient K I hI where
  toFun x := ⟨Submodule.Quotient.mk x⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying coset of `NovikovQuotient.mk K I hI x`. -/
@[simp, grind =]
theorem mk_toQuot (x : N) : (mk K I hI x).toQuot = Submodule.Quotient.mk x := by
  rfl

/-- `NovikovQuotient.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk K I hI) := by
  rintro ⟨q⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q; exact ⟨x, rfl⟩

/-- `NovikovQuotient.mk K I hI x = 0` if and only if `x ∈ I`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (x : N) : mk K I hI x = 0 ↔ x ∈ I := by
  rw [NovikovQuotient.ext_iff, mk_toQuot, zero_toQuot]; exact Submodule.Quotient.mk_eq_zero I

end QuotientMap

end NovikovQuotient

private theorem lowerPower_map_le {K A B : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module K A] [Module K B]
    (g : A →ₙₐ[K] B) (gLin : A →ₗ[K] B) (hg : ∀ x : A, gLin x = g x) {n : ℕ} (hn : 1 ≤ n) :
    (NonAssocAlgebra.lowerPower K A n).map gLin ≤ NonAssocAlgebra.lowerPower K B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · omega
    · simp only [Nat.zero_add, NonAssocAlgebra.lowerPower_one, le_top]
    · rw [NonAssocAlgebra.lowerPower_eq_iSup K A (by omega), Submodule.map_le_iff_le_comap]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
      rw [Submodule.mem_comap, hg, map_mul, ← hg, ← hg, show n + 2 = i + (n + 2 - i) by omega]
      exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega)
        (ih i (by omega) (by omega) (Submodule.mem_map_of_mem hx))
        (ih (n + 2 - i) (by omega) (by omega) (Submodule.mem_map_of_mem hy))

/-- Over a field `K` of characteristic `≠ 2`, the fourth lower power of the commutator ideal
`[N, N]` is contained in `[[N, N], [N, N]]`. -/
theorem lowerPower_four_commSubalgebra_le_comm_comm {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    (NonAssocAlgebra.lowerPower K (commSubalgebra K N h2) 4).map
        (subalgebraSubtype (commSubalgebra K N h2)) ≤
      commSubmodule K (commSubmodule K (⊤ : Submodule K N) ⊤)
        (commSubmodule K (⊤ : Submodule K N) ⊤) := by
  let C₁ : Submodule K N := commSubmodule K (⊤ : Submodule K N) ⊤
  have hC₁ := commSubmodule_top_isTwoSidedIdeal (N := N) h2
  let I : Submodule K N := commSubmodule K C₁ C₁
  have hI := commSubmodule_isTwoSidedIdeal h2 hC₁ hC₁
  let Q := NovikovQuotient K I hI
  let π : N →ₙₐ[K] Q := NovikovQuotient.mk K I hI
  have hQMeta : IsLieMetabelian Q := by
    intro x' y' z' t'
    obtain ⟨x, rfl⟩ := NovikovQuotient.mk_surjective K I hI x'
    obtain ⟨y, rfl⟩ := NovikovQuotient.mk_surjective K I hI y'
    obtain ⟨z, rfl⟩ := NovikovQuotient.mk_surjective K I hI z'
    obtain ⟨t, rfl⟩ := NovikovQuotient.mk_surjective K I hI t'
    rw [show ⁅⁅π x, π y⁆, ⁅π z, π t⁆⁆ = π ⁅⁅x, y⁆, ⁅z, t⁆⁆ by
      simp only [Ring.lie_def, map_sub, map_mul], NovikovQuotient.mk_eq_zero_iff]
    exact lie_mem_commSubmodule
      (lie_mem_commSubmodule trivial trivial) (lie_mem_commSubmodule trivial trivial)
  have hQ4 := lowerPower_four_commSubalgebra h2 hQMeta
  have hmap_sub : ∀ w ∈ commSubmodule K (⊤ : Submodule K N) ⊤,
      π w ∈ commSubmodule K (⊤ : Submodule K Q) ⊤ := by
    intro w hw; rw [commSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨a, _, b, _, rfl⟩
      rw [show π ⁅a, b⁆ = ⁅π a, π b⁆ by simp only [Ring.lie_def, map_sub, map_mul]]
      exact lie_mem_commSubmodule trivial trivial
    | zero => rw [map_zero]; exact (commSubmodule K (⊤ : Submodule K Q) ⊤).zero_mem
    | add _ _ _ _ ha hb =>
      rw [map_add]; exact (commSubmodule K (⊤ : Submodule K Q) ⊤).add_mem ha hb
    | smul c _ _ ha =>
      rw [map_smul]; exact (commSubmodule K (⊤ : Submodule K Q) ⊤).smul_mem c ha
  let π_comm : commSubalgebra K N h2 →ₙₐ[K] commSubalgebra K Q h2 :=
    { toFun := fun u ↦ ⟨π (u : N),
        (mem_commSubalgebra_iff h2 _).mpr
          (hmap_sub _ ((mem_commSubalgebra_iff h2 (u : N)).mp u.2))⟩
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun _ _ ↦ Subtype.ext (map_add π _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul π c _) }
  let π_commLin : commSubalgebra K N h2 →ₗ[K] commSubalgebra K Q h2 :=
    { toFun := π_comm, map_add' := map_add π_comm, map_smul' := map_smul π_comm }
  rw [Submodule.map_le_iff_le_comap]; intro u hu
  rw [Submodule.mem_comap, subalgebraSubtype_apply, ← NovikovQuotient.mk_eq_zero_iff K I hI]
  have hmemQ :=
    lowerPower_map_le π_comm π_commLin (fun _ ↦ rfl) (by omega) (Submodule.mem_map_of_mem hu)
  rw [hQ4, Submodule.mem_bot] at hmemQ; exact congrArg Subtype.val hmemQ

private theorem lieDerivedSeries_commSubalgebra_map_le {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (m : ℕ) :
    (LieAlgebra.derivedSeries K (commSubalgebra K N h2) m :
        Submodule K (commSubalgebra K N h2)).map (subalgebraSubtype (commSubalgebra K N h2)) ≤
      (LieAlgebra.derivedSeries K N (m + 1) : Submodule K N) := by
  let M := commSubalgebra K N h2
  induction m with
  | zero =>
    intro x hx; rcases Submodule.mem_map.mp hx with ⟨u, _, huEq⟩
    rw [subalgebraSubtype_apply] at huEq; rw [← huEq]
    exact mem_derivedSeries_one_of_mem_commSubmodule ((mem_commSubalgebra_iff h2 (u : N)).mp u.2)
  | succ m ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hx' := ih (Submodule.mem_map.mpr ⟨x, hx, subalgebraSubtype_apply M x⟩)
    have hy' := ih (Submodule.mem_map.mpr ⟨y, hy, subalgebraSubtype_apply M y⟩)
    have hlie : subalgebraSubtype M ⁅x, y⁆ = ⁅(x : N), (y : N)⁆ := by
      rw [subalgebraSubtype_apply, Ring.lie_def, Ring.lie_def]; rfl
    rw [hlie, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hx' hy'

private theorem comm_commSubmodule_le_map_commSubalgebra {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    commSubmodule K (commSubmodule K (⊤ : Submodule K N) ⊤)
        (commSubmodule K (⊤ : Submodule K N) ⊤) ≤
      (commSubalgebra K (commSubalgebra K N h2) h2).toSubmodule.map
        (subalgebraSubtype (commSubalgebra K N h2)) := by
  rw [commSubmodule_le_iff]; intro a ha b hb
  let M := commSubalgebra K N h2
  refine Submodule.mem_map.mpr ⟨⁅(⟨a, (mem_commSubalgebra_iff h2 a).mpr ha⟩ : M),
    ⟨b, (mem_commSubalgebra_iff h2 b).mpr hb⟩⁆, ?_, ?_⟩
  · rw [commSubalgebra_toSubmodule]; exact lie_mem_commSubmodule trivial trivial
  · rw [subalgebraSubtype_apply, Ring.lie_def, Ring.lie_def]; rfl

private theorem derivedSeries_add_two_le_map_derivedSeries {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N] (m : ℕ) :
    NonAssocAlgebra.derivedSeries K (commSubalgebra K N h2) (m + 2) ≤
      (NonAssocAlgebra.derivedSeries K (commSubalgebra K (commSubalgebra K N h2) h2) m).map
        (subalgebraSubtype (commSubalgebra K (commSubalgebra K N h2) h2)) := by
  let M := commSubalgebra K N h2
  let M₂ := commSubalgebra K M h2
  induction m with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero]
    have hder2 : NonAssocAlgebra.derivedSeries K M 2 ≤ NonAssocAlgebra.lowerPower K M 4 := by
      rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_one,
        ← NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy; exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega) hx hy
    have hmap := le_trans
      (le_trans (Submodule.map_mono hder2) (lowerPower_four_commSubalgebra_le_comm_comm h2))
      (comm_commSubmodule_le_map_commSubalgebra h2)
    intro x hx
    rcases Submodule.mem_map.mp
      (hmap (Submodule.mem_map.mpr ⟨x, hx, subalgebraSubtype_apply M x⟩)) with ⟨y, hy, hyEq⟩
    rw [subalgebraSubtype_apply] at hyEq
    have hxM2 : x ∈ M₂ := (Subtype.ext hyEq : y = x) ▸ hy
    exact Submodule.mem_map.mpr ⟨⟨x, hxM2⟩, trivial, subalgebraSubtype_apply M₂ ⟨x, hxM2⟩⟩
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, NonAssocAlgebra.derivedSeries_succ,
      NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    rcases Submodule.mem_map.mp (ih hx) with ⟨x', hx', rfl⟩
    rcases Submodule.mem_map.mp (ih hy) with ⟨y', hy', rfl⟩
    refine Submodule.mem_map.mpr ⟨x' * y', NonAssocAlgebra.mul_mem_mulSubmodule hx' hy', ?_⟩
    rw [subalgebraSubtype_apply, subalgebraSubtype_apply, subalgebraSubtype_apply]; rfl

private theorem commSubalgebra_isRightNilpotent_of_derivedSeries_eq_bot {K : Type*}
    [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    ∀ {N : Type*} [LeftNovikovRing N] [LeftNovikovAlgebra K N],
      LieAlgebra.derivedSeries K N k = ⊥ →
        NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K N h2) := by
  induction k with
  | zero =>
    intro N _ _ hbot
    exact NonAssocAlgebra.IsNilpotent.isRightNilpotent
      ⟨4, by omega, lowerPower_four_commSubalgebra h2
        (isLieMetabelian_of_derivedSeries_le_two (by omega) hbot)⟩
  | succ k ih =>
    intro N _ _ hbot
    by_cases hk : k + 1 ≤ 2
    · exact NonAssocAlgebra.IsNilpotent.isRightNilpotent
        ⟨4, by omega, lowerPower_four_commSubalgebra h2
          (isLieMetabelian_of_derivedSeries_le_two hk hbot)⟩
    · let M := commSubalgebra K N h2
      have hMbot : LieAlgebra.derivedSeries K M k = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        have hmem : (x : N) ∈ LieAlgebra.derivedSeries K N (k + 1) :=
          lieDerivedSeries_commSubalgebra_map_le h2 k
            (Submodule.mem_map.mpr ⟨x, hx, subalgebraSubtype_apply M x⟩)
        rw [hbot, LieSubmodule.mem_bot] at hmem; exact Subtype.ext hmem
      obtain ⟨m, hm⟩ := isSolvable_of_isRightNilpotent (ih (N := M) hMbot)
      have hMSolv : NonAssocAlgebra.IsSolvable K M := by
        refine ⟨m + 2, eq_bot_iff.mpr ?_⟩
        have hle := derivedSeries_add_two_le_map_derivedSeries (N := N) h2 m
        rwa [hm, Submodule.map_bot] at hle
      exact novikov_isRightNilpotent_of_isSolvable hMSolv

/-- Over a field `K` of characteristic `≠ 2`, if a left Novikov `K`-algebra `N` is Lie-solvable,
then its commutator ideal `commSubalgebra K N h2` is right-nilpotent. -/
theorem commSubalgebra_isRightNilpotent_of_lie_isSolvable {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    (hSolv : LieAlgebra.IsSolvable N) :
    NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K N h2) := by
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff K N).mp hSolv
  exact commSubalgebra_isRightNilpotent_of_derivedSeries_eq_bot h2 k hk

/-- Over a field `K` of characteristic `≠ 2`, a left Novikov `K`-algebra `N` is Lie-solvable
if and only if its commutator ideal `commSubalgebra K N h2` is right-nilpotent. -/
theorem lie_isSolvable_iff_commSubalgebra_isRightNilpotent {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    LieAlgebra.IsSolvable N ↔ NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K N h2) :=
  ⟨commSubalgebra_isRightNilpotent_of_lie_isSolvable h2,
    commSubalgebra_isRightNilpotent_implies_lie_isSolvable h2⟩

/-- Non-vacuity check on `CharZeroSplitExt ℚ`: its commutator ideal is right-nilpotent (while
failing nilpotency). -/
theorem charZeroSplitExt_comm_ideal_isRightNilpotent :
    NonAssocAlgebra.IsRightNilpotent ℚ (commSubalgebra ℚ (CharZeroSplitExt ℚ) two_ne_zero) :=
  commSubalgebra_isRightNilpotent_of_lie_isSolvable two_ne_zero
    (charZeroSplitExt_lie_isSolvable ℚ)

end Papers.arxiv_2112_13457
