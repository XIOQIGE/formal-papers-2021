module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Data.Int.ChineseRemainder

/-!
# GCD–LCM Distributivity and the Non-Coprime Chinese Remainder Theorem

This module formalizes the divisibility identities and the non-coprime Chinese Remainder Theorem
used in the construction of generalized integer splines on edge-weighted graphs (Lauren L. Rose and
Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`, Section 1):

1. **GCD–LCM distributivity over `ℕ` and `Finset`**: `nat_lcm_gcd_right`, `nat_lcm_gcd_left`,
   `nat_gcd_lcm_right`, `nat_gcd_lcm_left`, `finset_gcd_lcm_right`, `finset_gcd_lcm_left`, and
   positivity `finsetLcm_pos` for finite sets of positive natural numbers. All distributivity
   identities hold across all natural numbers, including zero, and on empty `Finset`s.
2. **Simultaneous congruences and the non-coprime Chinese Remainder Theorem**: `Finset` and `Fin n`
   equivalences between simultaneous congruences with a common residue and a congruence modulo
   the LCM (`forall_modEq_finset_iff_modEq_lcm`, `forall_modEq_fin_iff_modEq_lcm`),
   necessary and sufficient pairwise GCD compatibility for solvability
   (`exists_forall_modEq_finset_iff`, `exists_forall_modEq_fin_iff`), uniqueness modulo the
   LCM (`modEq_lcm_of_forall_modEq_finset`, `forall_modEq_finset_of_modEq_lcm`,
   `modEq_lcm_of_forall_modEq_fin`, `forall_modEq_fin_of_modEq_lcm`), and a concrete
   non-coprime benchmark (`noncoprime_crt_example`).

## Main declarations

- `Papers.arxiv_2111_02471.nat_lcm_gcd_right`, `Papers.arxiv_2111_02471.nat_lcm_gcd_left`,
  `Papers.arxiv_2111_02471.nat_gcd_lcm_right`, `Papers.arxiv_2111_02471.nat_gcd_lcm_left`:
  distributivity between `Nat.gcd` and `Nat.lcm` for all natural numbers.
- `Papers.arxiv_2111_02471.finsetLcm_pos`: positivity of `s.lcm f` when `∀ i ∈ s, 0 < f i`.
- `Papers.arxiv_2111_02471.finset_gcd_lcm_right`,
  `Papers.arxiv_2111_02471.finset_gcd_lcm_left`: distributivity of `Nat.gcd` over `Finset.lcm`.
- `Papers.arxiv_2111_02471.forall_modEq_finset_iff_modEq_lcm`,
  `Papers.arxiv_2111_02471.forall_modEq_fin_iff_modEq_lcm`: simultaneous congruences to a
  common residue reduce to a single congruence modulo the LCM.
- `Papers.arxiv_2111_02471.exists_forall_modEq_finset_iff`,
  `Papers.arxiv_2111_02471.exists_forall_modEq_fin_iff`: non-coprime Chinese Remainder Theorem
  existence criteria over `Finset ι` and `Fin n`.
- `Papers.arxiv_2111_02471.modEq_lcm_of_forall_modEq_finset`,
  `Papers.arxiv_2111_02471.forall_modEq_finset_of_modEq_lcm`,
  `Papers.arxiv_2111_02471.modEq_lcm_of_forall_modEq_fin`,
  `Papers.arxiv_2111_02471.forall_modEq_fin_of_modEq_lcm`: uniqueness and invariance of solutions
  modulo the LCM of the moduli.
- `Papers.arxiv_2111_02471.noncoprime_crt_example`: explicit non-coprime system
  `x ≡ 3 [ZMOD 42]` and `x ≡ 27 [ZMOD 30]` solved uniquely modulo `210` by `x = 87`.

## Source correspondence

From `journal.tex` (Section 1):
- `\label{lemma:gcd}`:
  - Items (1)–(2) (associativity of GCD and LCM) are already provided by Mathlib's `Nat.gcd_assoc`
    and `Nat.lcm_assoc`.
  - Item (3) (`[(a, c), (b, c)] = ([a, b], c)`): `nat_lcm_gcd_right`, together with
    `nat_lcm_gcd_left`, `nat_gcd_lcm_right`, `nat_gcd_lcm_left`, `finset_gcd_lcm_right`,
    `finset_gcd_lcm_left`, and `finsetLcm_pos`.
  - Item (4) (two congruences with a common residue modulo `[m, n]`): already provided by Mathlib's
    `Int.modEq_and_modEq_iff_modEq_lcm`, generalized to `Finset ι` and `Fin n` by
    `forall_modEq_finset_iff_modEq_lcm` and `forall_modEq_fin_iff_modEq_lcm`.
- `\label{theorem:CRT}`: `exists_forall_modEq_finset_iff`,
  `modEq_lcm_of_forall_modEq_finset`, `forall_modEq_finset_of_modEq_lcm`,
  `exists_forall_modEq_fin_iff`, `modEq_lcm_of_forall_modEq_fin`,
  `forall_modEq_fin_of_modEq_lcm`, and `noncoprime_crt_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

/-- Distributivity of `Nat.lcm` over `Nat.gcd` on the right, valid for all natural numbers
(including zero). -/
theorem nat_lcm_gcd_right (a b c : ℕ) :
    Nat.lcm (Nat.gcd a c) (Nat.gcd b c) = Nat.gcd (Nat.lcm a b) c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_right b c)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_right a c)]
  refine Nat.eq_of_factorization_eq
    (Nat.lcm_ne_zero (Nat.gcd_ne_zero_right hc) (Nat.gcd_ne_zero_right hc))
    (Nat.gcd_ne_zero_right hc) fun p ↦ ?_
  rw [Nat.factorization_lcm (Nat.gcd_ne_zero_right hc) (Nat.gcd_ne_zero_right hc),
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc,
    Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) hc, Nat.factorization_lcm ha hb]
  simp only [Finsupp.sup_apply, Finsupp.inf_apply]
  exact (inf_sup_right _ _ _).symm

/-- Distributivity of `Nat.lcm` over `Nat.gcd` on the left, valid for all natural numbers
(including zero). -/
theorem nat_lcm_gcd_left (a b c : ℕ) :
    Nat.lcm (Nat.gcd c a) (Nat.gcd c b) = Nat.gcd c (Nat.lcm a b) := by
  rw [Nat.gcd_comm c a, Nat.gcd_comm c b, nat_lcm_gcd_right, Nat.gcd_comm]

/-- Distributivity of `Nat.gcd` over `Nat.lcm` on the right, valid for all natural numbers
(including zero). -/
theorem nat_gcd_lcm_right (a b c : ℕ) :
    Nat.gcd (Nat.lcm a c) (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  refine Nat.eq_of_factorization_eq
    (Nat.gcd_ne_zero_right (Nat.lcm_ne_zero hb hc))
    (Nat.lcm_ne_zero (Nat.gcd_ne_zero_right hb) hc) fun p ↦ ?_
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hc) (Nat.lcm_ne_zero hb hc),
    Nat.factorization_lcm ha hc, Nat.factorization_lcm hb hc,
    Nat.factorization_lcm (Nat.gcd_ne_zero_right hb) hc, Nat.factorization_gcd ha hb]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact (sup_inf_right _ _ _).symm

/-- Distributivity of `Nat.gcd` over `Nat.lcm` on the left, valid for all natural numbers
(including zero). -/
theorem nat_gcd_lcm_left (a b c : ℕ) :
    Nat.gcd (Nat.lcm c a) (Nat.lcm c b) = Nat.lcm c (Nat.gcd a b) := by
  rw [Nat.lcm_comm c a, Nat.lcm_comm c b, nat_gcd_lcm_right, Nat.lcm_comm]

/-- The least common multiple of a `Finset` of positive natural numbers is positive (taking value
`1` on the empty `Finset`). -/
theorem finsetLcm_pos {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hf : ∀ i ∈ s, 0 < f i) :
    0 < s.lcm f :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')

/-- Distributivity of `Nat.gcd _ c` over `Finset.lcm` on the right (including empty `Finset`s and
zero values). -/
theorem finset_gcd_lcm_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    Nat.gcd (s.lcm f) c = s.lcm fun x ↦ Nat.gcd (f x) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert, lcm_eq_nat_lcm, lcm_eq_nat_lcm,
      ← nat_lcm_gcd_right, ih]

/-- Distributivity of `Nat.gcd c _` over `Finset.lcm` on the left (including empty `Finset`s and
zero values). -/
theorem finset_gcd_lcm_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    Nat.gcd c (s.lcm f) = s.lcm fun x ↦ Nat.gcd c (f x) := by
  simp_rw [Nat.gcd_comm c, finset_gcd_lcm_right]

/-- Simultaneous congruences `x ≡ a [ZMOD (m i : ℤ)]` for all `i ∈ s` hold if and only if
`x ≡ a [ZMOD (↑(s.lcm m) : ℤ)]` (including empty `Finset`s and zero moduli). -/
theorem forall_modEq_finset_iff_modEq_lcm {ι : Type*} (s : Finset ι) (x a : ℤ) (m : ι → ℕ) :
    (∀ i ∈ s, x ≡ a [ZMOD (m i : ℤ)]) ↔ x ≡ a [ZMOD (↑(s.lcm m) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd, Finset.lcm_dvd_iff]

/-- Specialization of `forall_modEq_finset_iff_modEq_lcm` to `Fin n`. -/
theorem forall_modEq_fin_iff_modEq_lcm {n : ℕ} (x a : ℤ) (m : Fin n → ℕ) :
    (∀ i : Fin n, x ≡ a [ZMOD (m i : ℤ)]) ↔ x ≡ a [ZMOD (↑(Finset.univ.lcm m) : ℤ)] := by
  simpa using forall_modEq_finset_iff_modEq_lcm Finset.univ x a m

/-- **Non-coprime Chinese Remainder Theorem (existence on a `Finset`).** A finite system of
congruences `x ≡ a i [ZMOD (m i : ℤ)]` for `i ∈ s` has an integer solution `x` if and only if
`a i ≡ a j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]` for all `i, j ∈ s` (including zero moduli, where
congruence modulo `0` is equality). -/
theorem exists_forall_modEq_finset_iff {ι : Type*} (s : Finset ι) (a : ι → ℤ) (m : ι → ℕ) :
    (∃ x : ℤ, ∀ i ∈ s, x ≡ a i [ZMOD (m i : ℤ)]) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] := by
  classical
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    exact ((hx i hi).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))).symm.trans
      ((hx j hj).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
  · induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp⟩
    | @insert k s _ ih =>
      intro hcompat
      obtain ⟨y, hy⟩ := ih fun i hi j hj ↦
        hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      have hyk : y ≡ a k [ZMOD (↑(Int.gcd (↑(s.lcm m) : ℤ) (m k : ℤ)) : ℤ)] := by
        rw [Int.gcd_natCast_natCast, finset_gcd_lcm_right]
        refine (forall_modEq_finset_iff_modEq_lcm s y (a k) fun i ↦ Nat.gcd (m i) (m k)).mp
          fun i hi ↦ ?_
        exact ((hy i hi).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))).trans
          (hcompat i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self _ _))
      obtain ⟨x, hxy, hxk⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd hyk
      refine ⟨x, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxk
      · exact (hxy.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm his))).trans (hy i his)

/-- Any two solutions `x` and `y` of a system of congruences over `s : Finset ι` are congruent
modulo `s.lcm m`. -/
theorem modEq_lcm_of_forall_modEq_finset {ι : Type*} {s : Finset ι} {a : ι → ℤ} {m : ι → ℕ}
    {x y : ℤ} (hx : ∀ i ∈ s, x ≡ a i [ZMOD (m i : ℤ)])
    (hy : ∀ i ∈ s, y ≡ a i [ZMOD (m i : ℤ)]) :
    x ≡ y [ZMOD (↑(s.lcm m) : ℤ)] :=
  (forall_modEq_finset_iff_modEq_lcm s x y m).mp fun i hi ↦ (hx i hi).trans (hy i hi).symm

/-- If `x` solves a system of congruences over `s : Finset ι` and `x ≡ y [ZMOD (↑(s.lcm m) : ℤ)]`,
then `y` also solves the system. -/
theorem forall_modEq_finset_of_modEq_lcm {ι : Type*} {s : Finset ι} {a : ι → ℤ} {m : ι → ℕ}
    {x y : ℤ} (hx : ∀ i ∈ s, x ≡ a i [ZMOD (m i : ℤ)])
    (hxy : x ≡ y [ZMOD (↑(s.lcm m) : ℤ)]) :
    ∀ i ∈ s, y ≡ a i [ZMOD (m i : ℤ)] :=
  fun i hi ↦ ((forall_modEq_finset_iff_modEq_lcm s x y m).mpr hxy i hi).symm.trans (hx i hi)

/-- **Non-coprime Chinese Remainder Theorem (existence on `Fin n`).** A system of `n` integer
congruences `x ≡ a i [ZMOD (m i : ℤ)]` has a solution if and only if
`a i ≡ a j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]` for all `i, j : Fin n`. -/
theorem exists_forall_modEq_fin_iff {n : ℕ} (a : Fin n → ℤ) (m : Fin n → ℕ) :
    (∃ x : ℤ, ∀ i : Fin n, x ≡ a i [ZMOD (m i : ℤ)]) ↔
      ∀ i j : Fin n, a i ≡ a j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] := by
  simpa using exists_forall_modEq_finset_iff Finset.univ a m

/-- Any two solutions `x` and `y` of a system of congruences indexed by `Fin n` are congruent modulo
`Finset.univ.lcm m`. -/
theorem modEq_lcm_of_forall_modEq_fin {n : ℕ} {a : Fin n → ℤ} {m : Fin n → ℕ} {x y : ℤ}
    (hx : ∀ i : Fin n, x ≡ a i [ZMOD (m i : ℤ)])
    (hy : ∀ i : Fin n, y ≡ a i [ZMOD (m i : ℤ)]) :
    x ≡ y [ZMOD (↑(Finset.univ.lcm m) : ℤ)] :=
  modEq_lcm_of_forall_modEq_finset (fun i _ ↦ hx i) (fun i _ ↦ hy i)

/-- If `x` solves a system of congruences indexed by `Fin n` and
`x ≡ y [ZMOD (↑(Finset.univ.lcm m) : ℤ)]`, then `y` also solves the system. -/
theorem forall_modEq_fin_of_modEq_lcm {n : ℕ} {a : Fin n → ℤ} {m : Fin n → ℕ} {x y : ℤ}
    (hx : ∀ i : Fin n, x ≡ a i [ZMOD (m i : ℤ)])
    (hxy : x ≡ y [ZMOD (↑(Finset.univ.lcm m) : ℤ)]) :
    ∀ i : Fin n, y ≡ a i [ZMOD (m i : ℤ)] :=
  fun i ↦ forall_modEq_finset_of_modEq_lcm (fun j _ ↦ hx j) hxy i (Finset.mem_univ i)

/-- Concrete non-coprime Chinese Remainder Theorem witness: `x = 87` satisfies
`x ≡ 3 [ZMOD 42]` and `x ≡ 27 [ZMOD 30]` (with `gcd 42 30 = 6`), and any integer `x` solves the
system if and only if `x ≡ 87 [ZMOD 210]`. -/
theorem noncoprime_crt_example :
    ((87 : ℤ) ≡ 3 [ZMOD 42] ∧ (87 : ℤ) ≡ 27 [ZMOD 30]) ∧
      ∀ x : ℤ, (x ≡ 3 [ZMOD 42] ∧ x ≡ 27 [ZMOD 30] ↔ x ≡ 87 [ZMOD 210]) := by
  let a : Fin 2 → ℤ := fun i ↦ if i = 0 then 3 else 27
  let m : Fin 2 → ℕ := fun i ↦ if i = 0 then 42 else 30
  have h87 : ∀ i : Fin 2, (87 : ℤ) ≡ a i [ZMOD (m i : ℤ)] := by decide
  have hlcm : Finset.univ.lcm m = 210 := by decide
  refine ⟨⟨h87 0, h87 1⟩, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hxi : ∀ i : Fin 2, x ≡ a i [ZMOD (m i : ℤ)] := fun i ↦ by
      by_cases hi : i = 0
      · exact hi ▸ hx.1
      · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have := Fin.val_ne_of_ne hi; omega)
        exact hi1 ▸ hx.2
    simpa [hlcm] using modEq_lcm_of_forall_modEq_fin hxi h87
  · have hx' : x ≡ 87 [ZMOD (↑(Finset.univ.lcm m) : ℤ)] := by simpa [hlcm] using hx
    have hsol := forall_modEq_fin_of_modEq_lcm h87 hx'.symm
    exact ⟨hsol 0, hsol 1⟩

end Papers.arxiv_2111_02471

end
