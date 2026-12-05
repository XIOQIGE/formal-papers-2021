module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Recurrent Sums and
   Partition Identities", arXiv:2101.09089 (v1), https://arxiv.org/abs/2101.09089, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.167-199. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2101_09089.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General Reduction Theorem for Distinct Sequences

This module formalizes Section 4.4 of Roudy El Haddad, *Recurrent Sums and Partition Identities*
(`arXiv:2101.09089v1`), establishing the symmetric-sum reduction formula for recurrent sums of
distinct sequences in terms of finite set partitions `Finpartition (Finset.univ : Finset (Fin m))`,
symmetric group permutations `Equiv.Perm (Fin m)`, and integer partitions `Nat.Partition m`.

## Main declarations

- `Papers.arxiv_2101_09089.finpartitionShape`: integer partition of `m` given by the block
  cardinalities of a set partition of `Fin m`.
- `Papers.arxiv_2101_09089.card_finpartition_with_shape_mul`,
  `Papers.arxiv_2101_09089.card_finpartition_with_shape_nat`,
  `Papers.arxiv_2101_09089.card_finpartition_with_shape`: count of set partitions realizing a
  given integer partition shape.
- `Papers.arxiv_2101_09089.fiberPartition`,
  `Papers.arxiv_2101_09089.card_isotropy_eq_prod_factorial`,
  `Papers.arxiv_2101_09089.sum_finpartition_prod_pred_factorial`,
  `Papers.arxiv_2101_09089.sum_finpartition_le_prod_pred_factorial`,
  `Papers.arxiv_2101_09089.sum_finpartition_le_fiberPartition_eq_card_isotropy`: fiber set
  partition of a tuple, isotropy group cardinality, and cycle-weight refinement identity.
- `Papers.arxiv_2101_09089.permSeq`,
  `Papers.arxiv_2101_09089.general_reduction_theorem`,
  `Papers.arxiv_2101_09089.general_reduction_theorem_by_shape`: symmetric-group sum of general
  recurrent sums expressed over set partitions of `Fin m`.
- `Papers.arxiv_2101_09089.general_reduction_grouped`,
  `Papers.arxiv_2101_09089.general_reduction_weighted_avg`,
  `Papers.arxiv_2101_09089.general_reduction_same_seq`: integer-partition regrouping, normalized
  weighted-average formulation, and specialization to equal sequences.
- `Papers.arxiv_2101_09089.general_reduction_two`,
  `Papers.arxiv_2101_09089.general_reduction_three`,
  `Papers.arxiv_2101_09089.general_reduction_three_expanded`: explicit expansions for `m = 2`
  and `m = 3`.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`), Section 4.4
  (L1185–1275): Eq. ``, Theorem 4.2 (``), Remark
  (L1221–1232), proof (L1233–1255), and Examples 4.4–4.5 for $m = 2, 3$ (L1256–1275).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

open scoped Finset

/-- Local decidability of the refinement order on finite partitions. -/
local instance instDecidableLEFinpartition {α : Type*} [Lattice α] [OrderBot α] [DecidableLE α]
    {a : α} : DecidableRel ((· ≤ ·) : Finpartition a → Finpartition a → Prop) :=
  fun P Q ↦ decidable_of_iff (∀ b ∈ P.parts, ∃ c ∈ Q.parts, b ≤ c) Iff.rfl

/-! ### 1. Integer-partition shape of a set partition and block-size counting -/

/-- The integer partition of `m` recording the block cardinalities of a finite set partition of
`Fin m`. -/
def finpartitionShape {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    Nat.Partition m where
  parts := P.parts.val.map Finset.card
  parts_pos := by
    intro k hk
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hk
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts (Finset.mem_def.mpr hB))
  parts_sum := by
    have hsum := P.sum_card_parts
    rw [Finset.sum_eq_multiset_sum, Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum

/-- The parts multiset of `finpartitionShape P` is the multiset of block cardinalities of `P`. -/
@[simp]
theorem finpartitionShape_parts {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    (finpartitionShape P).parts = P.parts.val.map Finset.card := by
  rfl

/-- Characterization of `finpartitionShape P = p` via the multiset of block cardinalities. -/
theorem finpartitionShape_eq_iff {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m)))
    (p : Nat.Partition m) :
    finpartitionShape P = p ↔ P.parts.val.map Finset.card = p.parts := by
  rw [Nat.Partition.ext_iff, finpartitionShape_parts]

/-- The multiplicity of `i` in `finpartitionShape P` equals the number of blocks of `P` of
cardinality `i`. -/
theorem finpartitionShape_count {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m)))
    (i : ℕ) :
    (finpartitionShape P).parts.count i = #(P.parts.filter fun B ↦ #B = i) := by
  rw [finpartitionShape_parts, Multiset.count_map, ← Finset.card_val, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private theorem prod_parts_by_card {M : Type*} [CommMonoid M] {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (F : Finset (Fin m) → M) :
    ∏ B ∈ P.parts, F B = ∏ i ∈ Finset.Icc 1 m, ∏ B ∈ P.parts with #B = i, F B :=
  (Finset.prod_fiberwise_of_maps_to
    (fun B hB ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (P.nonempty_of_mem_parts hB),
      (Finset.card_le_univ B).trans (by simp)⟩) F).symm

/-- Product of `(#B - 1)!` over the blocks `B` of a set partition `P` grouped by block size
`i ∈ [1, m]`. -/
theorem prod_pred_factorial_eq_prod_Icc {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    ∏ B ∈ P.parts, (#B - 1).factorial =
      ∏ i ∈ Finset.Icc 1 m, (i - 1).factorial ^ (finpartitionShape P).parts.count i := by
  rw [prod_parts_by_card]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcongr : ∏ B ∈ P.parts with #B = i, (#B - 1).factorial =
      ∏ B ∈ P.parts with #B = i, (i - 1).factorial :=
    Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  rw [hcongr, Finset.prod_const, finpartitionShape_count]

private theorem multiset_factorial_prod_cons (m : Multiset ℕ) (a : ℕ) :
    ((a ::ₘ m).map Nat.factorial).prod *
        ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial =
      (m.count a + 1) *
        (a.factorial * ((m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial)) := by
  have hprod : ((a ::ₘ m).map Nat.factorial).prod = a.factorial * (m.map Nat.factorial).prod := by
    rw [Multiset.map_cons, Multiset.prod_cons]
  have hcount : ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial =
      (m.count a + 1) * ∏ j ∈ m.toFinset, (m.count j).factorial := by
    by_cases ha : a ∈ m.toFinset
    · have hto : (a ::ₘ m).toFinset = m.toFinset := by
        rw [Multiset.toFinset_cons, Finset.insert_eq_of_mem ha]
      rw [hto, ← Finset.mul_prod_erase m.toFinset (fun j ↦ ((a ::ₘ m).count j).factorial) ha]
      have herase : ∏ j ∈ m.toFinset.erase a, ((a ::ₘ m).count j).factorial =
          ∏ j ∈ m.toFinset.erase a, (m.count j).factorial :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]
      rw [herase, Multiset.count_cons_self, Nat.factorial_succ, mul_assoc,
        Finset.mul_prod_erase m.toFinset (fun j ↦ (m.count j).factorial) ha]
    · have ha_not : a ∉ m := fun h ↦ ha (Multiset.mem_toFinset.mpr h)
      rw [Multiset.toFinset_cons, Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha_not, zero_add, Nat.factorial_one]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦
        by rw [Multiset.count_cons_of_ne (fun (h : j = a) ↦ ha (h ▸ hj))]
  rw [hprod, hcount]; ring

private theorem sdiff_sup_erase_part {α : Type*} [DecidableEq α] {s A : Finset α}
    (P : Finpartition s) (hAP : A ∈ P.parts) : (P.parts.erase A).sup id = s \ A := by
  ext x; simp only [Finset.mem_sup, Finset.mem_erase, id_eq, Finset.mem_sdiff]
  refine ⟨fun ⟨B, ⟨hBA, hBP⟩, hxB⟩ ↦
    ⟨P.le hBP hxB, fun hxA ↦ hBA (P.eq_of_mem_parts hBP hAP hxB hxA)⟩, ?_⟩
  rintro ⟨hxs, hxA⟩; obtain ⟨B, hBP, hxB⟩ := P.exists_mem hxs
  exact ⟨B, ⟨fun hBA ↦ hxA (hBA ▸ hxB), hBP⟩, hxB⟩

private theorem card_filter_map_card_mul {α : Type*} [DecidableEq α] :
    ∀ (l : Multiset ℕ), (∀ a ∈ l, 0 < a) → ∀ (s : Finset α), #s = l.sum →
      #{P : Finpartition s | P.parts.val.map Finset.card = l} *
        ((l.map Nat.factorial).prod * ∏ j ∈ l.toFinset, (l.count j).factorial) =
          (#s).factorial := by
  intro l; induction l using Multiset.induction_on with
  | empty =>
    intro _ s hs; obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    have hfilt : Finset.univ.filter
        (fun P : Finpartition (∅ : Finset α) ↦ P.parts.val.map Finset.card = 0) =
        {Finpartition.empty (Finset α)} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hP : P.parts = ∅ := P.parts_eq_empty_iff.mpr rfl
      exact ⟨fun _ ↦ Finpartition.ext hP, fun h ↦ by rw [h]; rfl⟩
    rw [hfilt]; simp
  | cons a m ih =>
    intro hl s hs
    have ha_pos : 0 < a := hl a (Multiset.mem_cons_self a m)
    have hm_pos : ∀ b ∈ m, 0 < b := fun b hb ↦ hl b (Multiset.mem_cons_of_mem hb)
    have hs_sum : #s = a + m.sum := by simpa [Multiset.sum_cons] using hs
    let F : Finset (Finpartition s) := {P : Finpartition s | P.parts.val.map Finset.card = a ::ₘ m}
    have hdbl : #F * (m.count a + 1) =
        ∑ A ∈ s.powersetCard a, #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} := by
      have hL : ∑ P ∈ F, ∑ A ∈ s.powersetCard a, (if A ∈ P.parts then 1 else 0) =
          #F * (m.count a + 1) := by
        have hP : ∀ P ∈ F, ∑ A ∈ s.powersetCard a, (if A ∈ P.parts then 1 else 0) =
            m.count a + 1 := fun P hP ↦ by
          rw [Finset.sum_boole, Nat.cast_id]
          have heq : (s.powersetCard a).filter (· ∈ P.parts) =
              P.parts.filter (fun A ↦ a = #A) := by
            ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨P.le h1, h2.symm⟩, h1⟩⟩
          rw [heq, ← Finset.card_val, Finset.filter_val, ← Multiset.count_map,
            (Finset.mem_filter.mp hP).2, Multiset.count_cons_self]
        rw [Finset.sum_congr rfl hP, Finset.sum_const, smul_eq_mul]
      rw [← hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hAne : A ≠ ∅ := Finset.Nonempty.ne_empty (Finset.card_pos.mp (hAcard ▸ ha_pos))
      refine Finset.card_bij
        (fun P hPf ↦ P.ofSubset (Finset.erase_subset A P.parts)
          (sdiff_sup_erase_part P (Finset.mem_filter.mp hPf).2))
        (fun P hPf ↦ ?_) (fun P₁ h₁ P₂ h₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
      · rcases Finset.mem_filter.mp hPf with ⟨hPF, hAP⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hmap := congrArg (Multiset.map Finset.card) (Multiset.cons_erase hAP)
        rw [Multiset.map_cons, hAcard, (Finset.mem_filter.mp hPF).2] at hmap
        simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · a) hmap
      · have hp : P₁.parts.erase A = P₂.parts.erase A := congrArg Finpartition.parts heq
        apply Finpartition.ext
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, hp]
      · have hAnot : A ∉ Q.parts := fun hAQ ↦ by
          obtain ⟨x, hxA⟩ := Finset.card_pos.mp (hAcard ▸ ha_pos)
          exact (Finset.mem_sdiff.mp (Q.le hAQ hxA)).2 hxA
        let P := Q.extend hAne Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hAsub)
        refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [show P.parts = insert A Q.parts from Q.extend_parts _ _ _,
            Finset.insert_val_of_notMem hAnot, Multiset.map_cons, hAcard,
            (Finset.mem_filter.mp hQ).2]
        · rw [Q.extend_parts]; exact Finset.mem_insert_self A Q.parts
        · apply Finpartition.ext
          change (insert A Q.parts).erase A = Q.parts
          exact Finset.erase_insert hAnot
    let Dm := (m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial
    calc #F * (((a ::ₘ m).map Nat.factorial).prod *
            ∏ j ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count j).factorial)
        = (#F * (m.count a + 1)) * (a.factorial * Dm) := by
          rw [multiset_factorial_prod_cons m a]; ring
      _ = ∑ A ∈ s.powersetCard a,
            #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * (a.factorial * Dm) := by
          rw [hdbl, Finset.sum_mul]
      _ = ∑ _A ∈ s.powersetCard a, a.factorial * m.sum.factorial :=
          Finset.sum_congr rfl fun A hA ↦ by
            obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
            have hsA : #(s \ A) = m.sum := by
              rw [Finset.card_sdiff_of_subset hAsub, hs_sum, hAcard]; omega
            calc #{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * (a.factorial * Dm)
                = a.factorial *
                    (#{Q : Finpartition (s \ A) | Q.parts.val.map Finset.card = m} * Dm) := by ring
              _ = a.factorial * m.sum.factorial := by rw [ih hm_pos (s \ A) hsA, hsA]
      _ = (#s).factorial := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, ← mul_assoc,
            ← (by omega : #s - a = m.sum), Nat.choose_mul_factorial_mul_factorial (by omega)]

private theorem shape_denom_pos {m : ℕ} (p : Nat.Partition m) :
    0 < ∏ i ∈ Finset.Icc 1 m, (i.factorial ^ p.parts.count i * (p.parts.count i).factorial) :=
  Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (pow_ne_zero _ i.factorial_ne_zero) (p.parts.count i).factorial_ne_zero

/-- Exact natural-number product formula for the number of set partitions of `Fin m` associated
with a given integer partition `p : Nat.Partition m`:
$|\Omega_p| \cdot \prod_{i=1}^m (i!^{y_i} y_i!) = m!$. -/
theorem card_finpartition_with_shape_mul {m : ℕ} (p : Nat.Partition m) :
    #{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p} *
      ∏ i ∈ Finset.Icc 1 m, (i.factorial ^ p.parts.count i * (p.parts.count i).factorial) =
        m.factorial := by
  have hfilt : Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ finpartitionShape P = p) =
      Finset.univ.filter (fun P ↦ P.parts.val.map Finset.card = p.parts) := by
    ext P; simp [finpartitionShape_eq_iff]
  have hs : #(Finset.univ : Finset (Fin m)) = p.parts.sum := by simp [p.parts_sum]
  have hmul := card_filter_map_card_mul p.parts (fun _ ↦ p.parts_pos) Finset.univ hs
  rw [← hfilt, Finset.card_univ, Fintype.card_fin, Finset.prod_multiset_map_count,
    ← Finset.prod_mul_distrib] at hmul
  have hprod :
      ∏ j ∈ p.parts.toFinset, (j.factorial ^ p.parts.count j * (p.parts.count j).factorial) =
        ∏ i ∈ Finset.Icc 1 m, (i.factorial ^ p.parts.count i * (p.parts.count i).factorial) :=
    Finset.prod_subset
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hj),
        p.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩)
      (fun j _ hj ↦ by simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)])
  rwa [hprod] at hmul

/-- Exact natural-number quotient formula for the number of set partitions of `Fin m` associated
with a given integer partition `p : Nat.Partition m`. -/
theorem card_finpartition_with_shape_nat {m : ℕ} (p : Nat.Partition m) :
    #{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p} =
      m.factorial /
        ∏ i ∈ Finset.Icc 1 m, (i.factorial ^ p.parts.count i * (p.parts.count i).factorial) :=
  (Nat.div_eq_of_eq_mul_left (shape_denom_pos p) (card_finpartition_with_shape_mul p).symm).symm

/-- Every integer partition `p : Nat.Partition m` is realized by at least one set partition of
`Fin m`. -/
theorem card_finpartition_with_shape_pos {m : ℕ} (p : Nat.Partition m) :
    0 < #{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p} := by
  by_contra! hle
  have hmul := card_finpartition_with_shape_mul p
  rw [Nat.eq_zero_of_le_zero hle, zero_mul] at hmul
  exact m.factorial_ne_zero hmul.symm

/-- Number of set partitions of `Fin m` associated with an integer partition `p : Nat.Partition m`
over any characteristic-zero semifield (including `ℚ` and `ℝ`):
$|\Omega_p| = \frac{m!}{\prod_{i=1}^m i!^{y_i} y_i!}$. -/
theorem card_finpartition_with_shape {R : Type*} [Semifield R] [CharZero R] {m : ℕ}
    (p : Nat.Partition m) :
    (#{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p} : R) =
      (m.factorial : R) /
        ∏ i ∈ Finset.Icc 1 m,
          ((i.factorial : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
  have hd_cast : (∏ i ∈ Finset.Icc 1 m,
      ((i.factorial : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      ((∏ i ∈ Finset.Icc 1 m,
        (i.factorial ^ p.parts.count i * (p.parts.count i).factorial) : ℕ) : R) := by
    simp [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
  have hne : (∏ i ∈ Finset.Icc 1 m,
      ((i.factorial : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) ≠ 0 := by
    rw [hd_cast]; exact Nat.cast_ne_zero.mpr (shape_denom_pos p).ne'
  rw [eq_div_iff hne]
  have hcast := congrArg (Nat.cast (R := R)) (card_finpartition_with_shape_mul p)
  simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using hcast

/-! ### 2. Fiber partition, isotropy group cardinality, and cycle-weight refinement -/

/-- The fiber set partition of `Fin m` induced by a tuple `N : Fin m → α`, whose blocks are the
equivalence classes `{j | N i = N j}`. -/
def fiberPartition {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α) :
    Finpartition (Finset.univ : Finset (Fin m)) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image fun i : Fin m ↦ Finset.univ.filter fun j : Fin m ↦ N i = N j)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ ⟨Finset.univ.filter fun j ↦ N i = N j,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩,
      fun B ⟨hB, hiB⟩ ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
        have hki : N k = N i := (Finset.mem_filter.mp hiB).2
        ext j; simp [hki]⟩)
    (fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have himem : i ∈ Finset.univ.filter (fun j : Fin m ↦ N i = N j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      rw [hi] at himem
      exact Finset.notMem_empty i himem)

/-- Explicit description of the blocks of `fiberPartition N`. -/
@[simp]
theorem fiberPartition_parts {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α) :
    (fiberPartition N).parts =
      Finset.univ.image fun i : Fin m ↦ Finset.univ.filter fun j : Fin m ↦ N i = N j := by
  rfl

/-- Two indices belong to the same block of `fiberPartition N` iff `N` takes equal values on
them. -/
@[simp]
theorem mem_part_fiberPartition_iff {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α)
    (i j : Fin m) :
    j ∈ (fiberPartition N).part i ↔ N i = N j := by
  have hpart : (fiberPartition N).part i = Finset.univ.filter fun k ↦ N i = N k :=
    (fiberPartition N).part_eq_of_mem
      (by rw [fiberPartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  rw [hpart, Finset.mem_filter]
  simp

/-- Elements in the same block of `fiberPartition N` have the same `N`-value. -/
theorem eq_of_mem_fiberPartition {m : ℕ} {α : Type*} [DecidableEq α] {N : Fin m → α}
    {C : Finset (Fin m)} (hC : C ∈ (fiberPartition N).parts) {i j : Fin m}
    (hi : i ∈ C) (hj : j ∈ C) : N i = N j := by
  rw [← mem_part_fiberPartition_iff, (fiberPartition N).part_eq_of_mem hC hi]
  exact hj

/-- A set partition `P` refines `fiberPartition N` iff `N` is constant on every block of `P`. -/
theorem le_fiberPartition_iff {m : ℕ} {α : Type*} [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset (Fin m))} {N : Fin m → α} :
    P ≤ fiberPartition N ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, N i = N j := by
  refine ⟨fun h B hB i hi j hj ↦ ?_, fun h B hB ↦ ?_⟩
  · obtain ⟨C, hC, hBC⟩ := h hB
    exact eq_of_mem_fiberPartition hC (hBC hi) (hBC hj)
  · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    exact ⟨(fiberPartition N).part i, (fiberPartition N).part_mem.mpr (Finset.mem_univ i),
      fun j hj ↦ (mem_part_fiberPartition_iff N i j).mpr (h B hB i hi j hj)⟩

private abbrev fiberBlock {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α) (i : Fin m) :
    (fiberPartition N).parts :=
  ⟨(fiberPartition N).part i, (fiberPartition N).part_mem.mpr (Finset.mem_univ i)⟩

private theorem perm_apply_fiberBlock_val {m : ℕ} {α : Type*} [DecidableEq α] {N : Fin m → α}
    (f : ∀ C : (fiberPartition N).parts, C.1 → C.1) {C : (fiberPartition N).parts}
    {i : Fin m} (hi : i ∈ C.1) :
    (f (fiberBlock N i) ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩).1 =
      (f C ⟨i, hi⟩).1 := by
  have hC : fiberBlock N i = C := Subtype.ext ((fiberPartition N).part_eq_of_mem C.2 hi)
  have key : ∀ (D : (fiberPartition N).parts) (_ : D = C) (hi' : i ∈ D.1),
      (f D ⟨i, hi'⟩).1 = (f C ⟨i, hi⟩).1 := by rintro _ rfl _; rfl
  exact key _ hC _

private def isotropyEquivBlockPerm {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α) :
    {σ : Equiv.Perm (Fin m) // ∀ i, N (σ i) = N i} ≃
      ∀ C : (fiberPartition N).parts, Equiv.Perm C.1 where
  toFun σ C :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨σ.1 i, by
        rw [← (fiberPartition N).part_eq_of_mem C.2 hi, mem_part_fiberPartition_iff]
        exact (σ.2 i).symm⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨σ.1.symm i, by
        rw [← (fiberPartition N).part_eq_of_mem C.2 hi, mem_part_fiberPartition_iff]
        have h := σ.2 (σ.1.symm i); rwa [σ.1.apply_symm_apply] at h⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.1.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.1.apply_symm_apply i) }
  invFun g :=
    ⟨{ toFun := fun i ↦
         (g (fiberBlock N i) ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩).1
       invFun := fun i ↦
         ((g (fiberBlock N i)).symm ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩).1
       left_inv := fun i ↦ by
         dsimp only
         set y := g (fiberBlock N i) ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩
         rw [perm_apply_fiberBlock_val (fun C ↦ (g C).symm) y.2, (g _).symm_apply_apply]
       right_inv := fun i ↦ by
         dsimp only
         set y := (g (fiberBlock N i)).symm ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩
         rw [perm_apply_fiberBlock_val (fun C ↦ g C) y.2, (g _).apply_symm_apply] },
      fun i ↦ ((mem_part_fiberPartition_iff N i _).mp
        (g (fiberBlock N i) ⟨i, (fiberPartition N).mem_part (Finset.mem_univ i)⟩).2).symm⟩
  left_inv σ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv g := by
    funext C; apply Equiv.ext; rintro ⟨i, hi⟩
    exact Subtype.ext (perm_apply_fiberBlock_val (fun D ↦ g D) hi)

/-- Cardinality of the isotropy group
$S_m(N) = \{\sigma \in S_m \mid \forall i,\, N_{\sigma(i)} = N_i\}$
as the product of block-size factorials of `fiberPartition N`. -/
theorem card_isotropy_eq_prod_factorial {m : ℕ} {α : Type*} [DecidableEq α] (N : Fin m → α) :
    Fintype.card {σ : Equiv.Perm (Fin m) // ∀ i, N (σ i) = N i} =
      ∏ C ∈ (fiberPartition N).parts, (#C).factorial := by
  rw [Fintype.card_congr (isotropyEquivBlockPerm N), Fintype.card_pi]
  simp_rw [Fintype.card_perm, Fintype.card_coe]
  exact Finset.prod_coe_sort (fiberPartition N).parts (fun C ↦ (#C).factorial)

/-- Summing $\prod_{B \in P} (|B| - 1)!$ over all set partitions `P` of a finite set `S` gives
`(#S)!`, reflecting the decomposition of permutations of `S` into cycle-support blocks. -/
theorem sum_finpartition_prod_pred_factorial {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ P : Finpartition S, ∏ B ∈ P.parts, (#B - 1).factorial = (#S).factorial := by
  suffices ∀ k : ℕ, ∀ T : Finset α, #T = k →
      ∑ P : Finpartition T, ∏ B ∈ P.parts, (#B - 1).factorial = k.factorial from
    this (#S) S rfl
  intro k; refine Nat.strong_induction_on k fun n ih T hT ↦ ?_
  rcases n with _ | n
  · obtain rfl : T = ∅ := Finset.card_eq_zero.mp hT
    have huniv : (Finset.univ : Finset (Finpartition (∅ : Finset α))) =
        {Finpartition.empty (Finset α)} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finpartition.ext (P.parts_eq_empty_iff.mpr rfl)
    rw [huniv, Finset.sum_singleton]; simp
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #T)
    have herase_card : #(T.erase x) = n := by rw [Finset.card_erase_of_mem hx, hT]; omega
    have hfib : ∑ P : Finpartition T, ∏ B ∈ P.parts, (#B - 1).factorial =
        ∑ A ∈ (T.erase x).powerset,
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition T ↦ (P.part x).erase x = A),
            ∏ B ∈ P.parts, (#B - 1).factorial :=
      (Finset.sum_fiberwise_of_maps_to
        (fun P _ ↦ Finset.mem_powerset.mpr
          (Finset.erase_subset_erase x (P.le (P.part_mem.mpr hx)))) _).symm
    have hA : ∀ A ∈ (T.erase x).powerset,
        (∑ P ∈ Finset.univ.filter (fun P : Finpartition T ↦ (P.part x).erase x = A),
          ∏ B ∈ P.parts, (#B - 1).factorial) = (#A).factorial * (n - #A).factorial := fun A hA ↦ by
      have hAsub : A ⊆ T.erase x := Finset.mem_powerset.mp hA
      have hxA : x ∉ A := fun hx' ↦ (Finset.notMem_erase x T) (hAsub hx')
      have hinsSub : insert x A ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨hx, hAsub.trans (Finset.erase_subset x T)⟩
      have hsdiff : #(T \ insert x A) = n - #A := by
        rw [Finset.card_sdiff_of_subset hinsSub, Finset.card_insert_of_notMem hxA, hT]; omega
      rw [← ih (n - #A) (by omega) (T \ insert x A) hsdiff, Finset.mul_sum]
      refine Finset.sum_bij
        (fun P hPf ↦ P.ofSubset (Finset.erase_subset (P.part x) P.parts) (by
          rw [sdiff_sup_erase_part P (P.part_mem.mpr hx), ← (Finset.mem_filter.mp hPf).2,
            Finset.insert_erase (P.mem_part hx)]))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun P₁ h₁ P₂ h₂ heq ↦ ?_)
        (fun Q _ ↦ ?_)
        (fun P hPf ↦ ?_)
      · have hins₁ : P₁.part x = insert x A := by
          rw [← (Finset.mem_filter.mp h₁).2, Finset.insert_erase (P₁.mem_part hx)]
        have hins₂ : P₂.part x = insert x A := by
          rw [← (Finset.mem_filter.mp h₂).2, Finset.insert_erase (P₂.mem_part hx)]
        have hp : P₁.parts.erase (P₁.part x) = P₂.parts.erase (P₂.part x) := by
          simpa only [Finpartition.ofSubset_parts] using congrArg Finpartition.parts heq
        apply Finpartition.ext
        rw [← Finset.insert_erase (P₁.part_mem.mpr hx),
          ← Finset.insert_erase (P₂.part_mem.mpr hx), hp, hins₁, hins₂]
      · let P := Q.extend (Finset.insert_ne_empty x A) Finset.sdiff_disjoint
          (Finset.sdiff_union_of_subset hinsSub)
        have hnot : insert x A ∉ Q.parts := fun hmem ↦
          (Finset.mem_sdiff.mp (Q.le hmem (Finset.mem_insert_self x A))).2
            (Finset.mem_insert_self x A)
        have hpart : P.part x = insert x A :=
          P.part_eq_of_mem (by rw [Q.extend_parts]; exact Finset.mem_insert_self _ _)
            (Finset.mem_insert_self x A)
        refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hpart, Finset.erase_insert hxA]⟩, Finpartition.ext ?_⟩
        simp only [Finpartition.ofSubset_parts]
        rw [hpart, show P.parts = insert (insert x A) Q.parts from Q.extend_parts _ _ _,
          Finset.erase_insert hnot]
      · have hB : P.part x ∈ P.parts := P.part_mem.mpr hx
        have hins : P.part x = insert x A := by
          rw [← (Finset.mem_filter.mp hPf).2, Finset.insert_erase (P.mem_part hx)]
        rw [Finpartition.ofSubset_parts, ← Finset.mul_prod_erase P.parts _ hB, hins,
          Finset.card_insert_of_notMem hxA, Nat.add_sub_cancel]
    rw [hfib, Finset.sum_congr rfl hA]
    have hcard_fib : ∑ A ∈ (T.erase x).powerset, (#A).factorial * (n - #A).factorial =
        ∑ j ∈ Finset.Iic n,
          ∑ A ∈ (T.erase x).powerset with #A = j, (#A).factorial * (n - #A).factorial :=
      (Finset.sum_fiberwise_of_maps_to
        (fun A hA ↦ Finset.mem_Iic.mpr
          ((Finset.card_le_card (Finset.mem_powerset.mp hA)).trans herase_card.le)) _).symm
    have hj : ∀ j ∈ Finset.Iic n,
        ∑ A ∈ (T.erase x).powerset with #A = j, (#A).factorial * (n - #A).factorial =
          n.factorial := fun j hj ↦ by
      have hpow : ((T.erase x).powerset.filter fun A ↦ #A = j) = (T.erase x).powersetCard j := by
        ext A; simp [Finset.mem_powersetCard, Finset.mem_powerset]
      have hcongr : ∑ A ∈ (T.erase x).powersetCard j, (#A).factorial * (n - #A).factorial =
          ∑ _A ∈ (T.erase x).powersetCard j, j.factorial * (n - j).factorial :=
        Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
      rw [hpow, hcongr, Finset.sum_const, Finset.card_powersetCard, herase_card, smul_eq_mul,
        ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (Finset.mem_Iic.mp hj)]
    rw [hcard_fib, Finset.sum_congr rfl hj, Finset.sum_const, Nat.card_Iic, smul_eq_mul,
      Nat.factorial_succ]

private def finpartitionRefineEquiv {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Finpartition S) :
    {P : Finpartition S // P ≤ ρ} ≃ ∀ C : ρ.parts, Finpartition C.1 where
  toFun P C := P.1.restrict (ρ.le C.2)
  invFun Q := ⟨ρ.bind (fun C hC ↦ Q ⟨C, hC⟩), fun B hB ↦ by
    obtain ⟨C, hC, hBC⟩ := Finpartition.mem_bind.mp hB
    exact ⟨C, hC, (Q ⟨C, hC⟩).le hBC⟩⟩
  left_inv P := by
    apply Subtype.ext; apply Finpartition.ext; ext B
    rw [Finpartition.mem_bind]
    refine ⟨fun ⟨C, hC, hBC⟩ ↦ ?_, fun hB ↦ ?_⟩
    · rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hBC
      obtain ⟨hBne, D, hD, rfl⟩ := hBC
      obtain ⟨C', hC', hDC'⟩ := P.2 hD
      have hCC' : C' = C := by
        by_contra hne
        exact hBne (disjoint_self.mp ((ρ.disjoint hC' hC hne).mono (inf_le_left.trans hDC')
          inf_le_right))
      subst hCC'; rwa [inf_eq_left.mpr hDC']
    · obtain ⟨C, hC, hBC⟩ := P.2 hB
      refine ⟨C, hC, ?_⟩
      rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
      exact ⟨P.1.ne_bot hB, B, hB, inf_eq_left.mpr hBC⟩
  right_inv Q := by
    funext ⟨C, hC⟩; apply Finpartition.ext; ext B
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    refine ⟨fun ⟨hBne, E, hE, hEC⟩ ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨D, hD, hED⟩ := Finpartition.mem_bind.mp hE
      have hDC : D = C := by
        by_contra hne
        have hbot : E ⊓ C = ⊥ :=
          disjoint_iff.mp ((ρ.disjoint hD hC hne).mono ((Q ⟨D, hD⟩).le hED) le_rfl)
        exact hBne (hEC.symm.trans hbot)
      subst hDC; rwa [← hEC, inf_eq_left.mpr ((Q ⟨D, hC⟩).le hED)]
    · exact ⟨(Q ⟨C, hC⟩).ne_bot hB, B, Finpartition.mem_bind.mpr ⟨C, hC, hB⟩,
        inf_eq_left.mpr ((Q ⟨C, hC⟩).le hB)⟩

/-- Summing $\prod_{B \in P} (|B| - 1)!$ over all set partitions `P` refining `ρ` (written
`P ≤ ρ` in Mathlib's refinement order, corresponding to $P \succeq \rho$ in the paper) yields
$\prod_{C \in \rho} |C|!$. -/
theorem sum_finpartition_le_prod_pred_factorial {m : ℕ}
    (ρ : Finpartition (Finset.univ : Finset (Fin m))) :
    ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ P ≤ ρ),
      ∏ B ∈ P.parts, (#B - 1).factorial =
        ∏ C ∈ ρ.parts, (#C).factorial := by
  rw [Finset.sum_subtype _ (p := fun P ↦ P ≤ ρ) (fun _ ↦ by simp),
    Fintype.sum_equiv (finpartitionRefineEquiv ρ) _
      (fun Q ↦ ∏ C : ρ.parts, ∏ B ∈ (Q C).parts, (#B - 1).factorial)]
  · rw [(Fintype.prod_sum (fun (C : ρ.parts) (R : Finpartition C.1) ↦
        ∏ B ∈ R.parts, (#B - 1).factorial)).symm]
    simp_rw [sum_finpartition_prod_pred_factorial]
    exact Finset.prod_coe_sort ρ.parts (fun C ↦ (#C).factorial)
  · intro ⟨P, hP⟩
    have hparts : P.parts = ρ.parts.attach.biUnion (fun C ↦ (P.restrict (ρ.le C.2)).parts) := by
      have h := congrArg (fun x ↦ x.1.parts) ((finpartitionRefineEquiv ρ).left_inv ⟨P, hP⟩).symm
      simpa [finpartitionRefineEquiv, Finpartition.bind_parts] using h
    conv_lhs => rw [hparts]
    rw [Finset.prod_biUnion]
    · rw [← Finset.univ_eq_attach]; rfl
    · rintro ⟨C₁, hC₁⟩ - ⟨C₂, hC₂⟩ - hne
      rw [Function.onFun, Finset.disjoint_left]; intro B hB₁ hB₂
      exact (P.restrict (ρ.le hC₁)).ne_bot hB₁
        (disjoint_self.mp ((ρ.disjoint hC₁ hC₂ (fun h ↦ hne (Subtype.ext h))).mono
          ((P.restrict (ρ.le hC₁)).le hB₁) ((P.restrict (ρ.le hC₂)).le hB₂)))

/-- Refinement multiplicity identity for a tuple `N`: summing $\prod_{i=1}^m [(i - 1)!]^{y_i(P)}$
over all set partitions `P` refining `fiberPartition N` equals the isotropy group cardinality
$|S_m(N)|$. -/
theorem sum_finpartition_le_fiberPartition_eq_card_isotropy {m : ℕ} {α : Type*} [DecidableEq α]
    (N : Fin m → α) :
    (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ P ≤ fiberPartition N),
      ∏ i ∈ Finset.Icc 1 m, (i - 1).factorial ^ (finpartitionShape P).parts.count i) =
        Fintype.card {σ : Equiv.Perm (Fin m) // ∀ i, N (σ i) = N i} := by
  simp_rw [← prod_pred_factorial_eq_prod_Icc]
  rw [sum_finpartition_le_prod_pred_factorial, card_isotropy_eq_prod_factorial]

/-! ### 3. Symmetric-group action on sequences and the General Reduction Theorem -/

/-- Permutation of the first `m` sequences of `a : ℕ → ℕ → R` by `σ : Equiv.Perm (Fin m)`, sending
sequence index `k ∈ [1, m]` to `(σ ⟨k - 1, _⟩).1 + 1`. -/
def permSeq {R : Type*} (a : ℕ → ℕ → R) {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ → ℕ → R :=
  fun k N ↦ if h : 1 ≤ k ∧ k ≤ m then a ((σ ⟨k - 1, by omega⟩).1 + 1) N else a k N

/-- Definitional formula for `permSeq`. -/
theorem permSeq_def {R : Type*} (a : ℕ → ℕ → R) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permSeq a σ =
      fun k N ↦ if h : 1 ≤ k ∧ k ≤ m then a ((σ ⟨k - 1, by omega⟩).1 + 1) N else a k N := by
  rfl

/-- Evaluating `permSeq a σ` at `i.1 + 1` for `i : Fin m` selects sequence `(σ i).1 + 1`. -/
@[simp]
theorem permSeq_apply_succ {R : Type*} (a : ℕ → ℕ → R) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (i : Fin m) (N : ℕ) :
    permSeq a σ (i.1 + 1) N = a ((σ i).1 + 1) N := by
  have hk : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨Nat.succ_pos _, i.2⟩
  simp [permSeq, hk]

/-- Permuting an identical sequence family `fun _ ↦ b` leaves it unchanged. -/
@[simp]
theorem permSeq_const {R : Type*} (b : ℕ → R) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permSeq (fun _ ↦ b) σ = fun _ ↦ b := by
  ext k N; simp [permSeq]

/-- Permuting by the identity permutation `1` fixes any sequence family `a`. -/
@[simp]
theorem permSeq_one {R : Type*} (a : ℕ → ℕ → R) (m : ℕ) :
    permSeq a (1 : Equiv.Perm (Fin m)) = a := by
  ext k N
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · simp [permSeq, hk, show k - 1 + 1 = k by omega]
  · simp [permSeq, hk]

private noncomputable def rhsBlockConstEquiv {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (q n : ℕ) :
    (P.parts → Finset.Icc q n) ≃ {N : Fin m → Finset.Icc q n // P ≤ fiberPartition N} where
  toFun g :=
    ⟨fun i ↦ g ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩,
      le_fiberPartition_iff.mpr fun B hB i hi j hj ↦
        congrArg g (Subtype.ext ((P.part_eq_of_mem hB hi).trans (P.part_eq_of_mem hB hj).symm))⟩
  invFun N B := N.1 (P.nonempty_of_mem_parts B.2).choose
  left_inv g := by
    funext ⟨B, hB⟩
    exact congrArg g (Subtype.ext (P.part_eq_of_mem hB (P.nonempty_of_mem_parts hB).choose_spec))
  right_inv N := by
    apply Subtype.ext; funext i
    have hB : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
    exact le_fiberPartition_iff.mp N.2 (P.part i) hB _ (P.nonempty_of_mem_parts hB).choose_spec
      i (P.mem_part (Finset.mem_univ i))

@[simp]
private theorem rhsBlockConstEquiv_apply {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (q n : ℕ)
    (g : P.parts → Finset.Icc q n) (j : Fin m) :
    (rhsBlockConstEquiv P q n g).1 j = g ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ := by
  rfl

/-- **General Reduction Theorem** (block-product form): the sum over all permutations
$\sigma \in S_m$ of the recurrent sum of the $\sigma$-permuted sequence family equals the sum
over all set partitions $P$ of $\{1, \dots, m\}$ of
$\prod_{B \in P} (|B| - 1)! \sum_{N=q}^n \prod_{h \in B} a_{(h); N}$. -/
theorem general_reduction_theorem {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (m q n : ℕ) :
    ∑ σ : Equiv.Perm (Fin m), recurrentSum (permSeq a σ) m q n =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ B ∈ P.parts, ((#B - 1).factorial : R) *
          ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N := by
  have hlhs : ∑ σ : Equiv.Perm (Fin m), recurrentSum (permSeq a σ) m q n =
      ∑ N : Fin m → Finset.Icc q n,
        (Fintype.card {π : Equiv.Perm (Fin m) // ∀ j, N (π j) = N j} : R) *
          ∏ j : Fin m, a (j.1 + 1) (N j).1 := by
    simp_rw [recurrentSum_eq_sum_monotone, permSeq_apply_succ]
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ p : Equiv.Perm (Fin m) × {f : Fin m → Finset.Icc q n // Monotone f},
        (∏ i : Fin m, a ((p.1 i).1 + 1) (p.2.1 i).1) =
          ∏ j : Fin m, a (j.1 + 1) (p.2.1 (p.1.symm j)).1 := fun ⟨σ, f⟩ ↦
      (Equiv.prod_comp σ.symm (fun i ↦ a ((σ i).1 + 1) (f.1 i).1)).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ by simp)
    simp_rw [hrew]
    rw [(Finset.sum_fiberwise_of_maps_to
      (fun (p : Equiv.Perm (Fin m) × {f : Fin m → Finset.Icc q n // Monotone f}) _ ↦
        Finset.mem_univ (p.2.1 ∘ p.1.symm)) _).symm]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    have hconst : ∀ p ∈ Finset.univ.filter
        (fun p : Equiv.Perm (Fin m) × {f : Fin m → Finset.Icc q n // Monotone f} ↦
          p.2.1 ∘ p.1.symm = N),
        (∏ j : Fin m, a (j.1 + 1) (p.2.1 (p.1.symm j)).1) =
          ∏ j : Fin m, a (j.1 + 1) (N j).1 := fun p hp ↦
      Finset.prod_congr rfl fun j _ ↦ by rw [← (Finset.mem_filter.mp hp).2]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    congr 2
    refine Finset.card_bij
      (fun p _ ↦ p.1 * (Tuple.sort N)⁻¹)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      have hfN : N ∘ p.1 = p.2.1 := by
        rw [← (Finset.mem_filter.mp hp).2]; ext i; simp
      have hsort := Tuple.comp_sort_eq_comp_iff_monotone.mpr (hfN.symm ▸ p.2.2)
      have hj := congrFun hsort ((Tuple.sort N)⁻¹ j)
      simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hj
    · have hσ : p₁.1 = p₂.1 := mul_right_cancel heq
      refine Prod.ext hσ (Subtype.ext (funext fun i ↦ ?_))
      have h₁ := congrFun (Finset.mem_filter.mp hp₁).2 (p₁.1 i)
      have h₂ := congrFun (Finset.mem_filter.mp hp₂).2 (p₂.1 i)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h₁ h₂
      rw [h₁, h₂, hσ]
    · let σ : Equiv.Perm (Fin m) := π * Tuple.sort N
      have hmono : Monotone (N ∘ σ) := by
        have heq : N ∘ σ = N ∘ Tuple.sort N := by
          funext i; exact (Finset.mem_filter.mp hπ).2 (Tuple.sort N i)
        rw [heq]; exact Tuple.monotone_sort N
      refine ⟨(σ, ⟨N ∘ σ, hmono⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        mul_inv_cancel_right π (Tuple.sort N)⟩
      ext j; simp
  have hrhs : (∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ B ∈ P.parts, ((#B - 1).factorial : R) *
          ∑ M ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) M) =
      ∑ N : Fin m → Finset.Icc q n,
        (∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ P ≤ fiberPartition N),
          ∏ B ∈ P.parts, ((#B - 1).factorial : R)) *
          ∏ j : Fin m, a (j.1 + 1) (N j).1 := by
    have hP : ∀ P : Finpartition (Finset.univ : Finset (Fin m)),
        (∏ B ∈ P.parts, ((#B - 1).factorial : R) *
          ∑ M ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) M) =
        ∑ N ∈ Finset.univ.filter (fun N : Fin m → Finset.Icc q n ↦ P ≤ fiberPartition N),
          (∏ B ∈ P.parts, ((#B - 1).factorial : R)) *
            ∏ j : Fin m, a (j.1 + 1) (N j).1 := fun P ↦ by
      have hexpand : (∏ B ∈ P.parts, ∑ M ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) M) =
          ∑ g : (P.parts → Finset.Icc q n),
            ∏ B : P.parts, ∏ h ∈ B.1, a (h.1 + 1) (g B).1 := by
        rw [← Finset.prod_coe_sort P.parts]
        simp_rw [← Finset.sum_coe_sort (Finset.Icc q n)]
        exact Fintype.prod_sum fun (B : P.parts) (M : Finset.Icc q n) ↦
          ∏ h ∈ B.1, a (h.1 + 1) M.1
      have hsum_eq : (∑ g : (P.parts → Finset.Icc q n),
          ∏ B : P.parts, ∏ h ∈ B.1, a (h.1 + 1) (g B).1) =
          ∑ N : {N : Fin m → Finset.Icc q n // P ≤ fiberPartition N},
            ∏ j : Fin m, a (j.1 + 1) (N.1 j).1 :=
        Fintype.sum_equiv (rhsBlockConstEquiv P q n) _ _ fun g ↦ by
          simp_rw [rhsBlockConstEquiv_apply]
          have hblk : (∏ B : P.parts, ∏ h ∈ B.1, a (h.1 + 1) (g B).1) =
              ∏ B : P.parts, ∏ h ∈ B.1,
                a (h.1 + 1) (g ⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩).1 :=
            Finset.prod_congr rfl fun B _ ↦ Finset.prod_congr rfl fun h hh ↦ by
              rw [show (⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩ : P.parts) = B from
                Subtype.ext (P.part_eq_of_mem B.2 hh)]
          have hbiU : (∏ B ∈ P.parts, ∏ h ∈ B,
                a (h.1 + 1) (g ⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩).1) =
              ∏ j : Fin m, a (j.1 + 1) (g ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩).1 := by
            have h1 := Finset.prod_biUnion (s := P.parts) (t := id) P.disjoint
              (f := fun j : Fin m ↦
                a (j.1 + 1) (g ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩).1)
            rw [P.biUnion_parts] at h1
            exact h1.symm
          rw [hblk, Finset.prod_coe_sort P.parts
            (fun B ↦ ∏ h ∈ B,
              a (h.1 + 1) (g ⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩).1), hbiU]
      have hsub : (∑ N : {N : Fin m → Finset.Icc q n // P ≤ fiberPartition N},
            ∏ j : Fin m, a (j.1 + 1) (N.1 j).1) =
          ∑ N ∈ Finset.univ.filter (fun N : Fin m → Finset.Icc q n ↦ P ≤ fiberPartition N),
            ∏ j : Fin m, a (j.1 + 1) (N j).1 :=
        (Finset.sum_subtype
          (Finset.univ.filter fun N : Fin m → Finset.Icc q n ↦ P ≤ fiberPartition N)
          (fun _ ↦ by simp) (fun N ↦ ∏ j : Fin m, a (j.1 + 1) (N j).1)).symm
      rw [Finset.prod_mul_distrib, hexpand, hsum_eq, hsub, Finset.mul_sum]
    have hlhs_eq : (∑ P : Finpartition (Finset.univ : Finset (Fin m)),
          ∏ B ∈ P.parts, ((#B - 1).factorial : R) *
            ∑ M ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) M) =
        ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
          ∑ N : Fin m → Finset.Icc q n,
            if P ≤ fiberPartition N then
              (∏ B ∈ P.parts, ((#B - 1).factorial : R)) * ∏ j : Fin m, a (j.1 + 1) (N j).1
            else 0 :=
      Finset.sum_congr rfl fun P _ ↦ (hP P).trans (Finset.sum_filter _ _)
    rw [hlhs_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  congr 1
  have hcast : (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ P ≤ fiberPartition N),
      ∏ B ∈ P.parts, ((#B - 1).factorial : R)) =
    ((∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ P ≤ fiberPartition N),
      ∏ B ∈ P.parts, (#B - 1).factorial : ℕ) : R) := by
    simp [Nat.cast_sum, Nat.cast_prod]
  rw [hcast, sum_finpartition_le_prod_pred_factorial, card_isotropy_eq_prod_factorial]

/-- **General Reduction Theorem** (block-size-grouped form): grouping blocks of `P` by their
cardinality $i \in \{1, \dots, m\}$ with multiplicity $y_i = \mathrm{count}_i(\mathrm{shape}(P))$
recovers the exact product formula over $1 \le i \le m$. -/
theorem general_reduction_theorem_by_shape {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (m q n : ℕ) :
    ∑ σ : Equiv.Perm (Fin m), recurrentSum (permSeq a σ) m q n =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ i ∈ Finset.Icc 1 m,
          ((i - 1).factorial : R) ^ (finpartitionShape P).parts.count i *
            ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N := by
  rw [general_reduction_theorem]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [prod_parts_by_card]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcongr : (∏ B ∈ P.parts with #B = i,
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N) =
    ∏ B ∈ P.parts with #B = i,
      ((i - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N :=
    Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, finpartitionShape_count]

/-! ### 4. Integer-partition regrouping, weighted-average form, and equal-sequence reduction -/

/-- Regrouped General Reduction Theorem: partitioning the set of all set partitions `P` of
`Fin m` according to their associated integer partition `p = finpartitionShape P`. -/
theorem general_reduction_grouped {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (m q n : ℕ) :
    ∑ σ : Equiv.Perm (Fin m), recurrentSum (permSeq a σ) m q n =
      ∑ p : Nat.Partition m,
        ∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ finpartitionShape P = p),
          ∏ i ∈ Finset.Icc 1 m,
            ((i - 1).factorial : R) ^ p.parts.count i *
              ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N := by
  rw [general_reduction_theorem_by_shape,
    (Finset.sum_fiberwise_of_maps_to (fun P _ ↦ Finset.mem_univ (finpartitionShape P)) _).symm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun P hP ↦ ?_
  rw [(Finset.mem_filter.mp hP).2]

private theorem weight_factor_eq_prod_pred_factorial {R : Type*} [Field R] [CharZero R] {m : ℕ}
    (p : Nat.Partition m) :
    (Fintype.card (Equiv.Perm (Fin m)) : R) *
      (1 / (#{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p} : R)) *
        (∏ i ∈ Finset.Icc 1 m,
          (1 / (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i))) =
      ∏ i ∈ Finset.Icc 1 m, ((i - 1).factorial : R) ^ p.parts.count i := by
  set c := #{P : Finpartition (Finset.univ : Finset (Fin m)) | finpartitionShape P = p}
  have hc_ne : (c : R) ≠ 0 := Nat.cast_ne_zero.mpr (card_finpartition_with_shape_pos p).ne'
  have hmul_cast : (m.factorial : R) = (c : R) * ∏ i ∈ Finset.Icc 1 m,
      ((i.factorial : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
    have h := congrArg (Nat.cast (R := R)) (card_finpartition_with_shape_mul p).symm
    simpa [c, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using h
  have hquot : (Fintype.card (Equiv.Perm (Fin m)) : R) * (1 / (c : R)) =
      ∏ i ∈ Finset.Icc 1 m,
        ((i.factorial : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
    rw [Fintype.card_perm, Fintype.card_fin, hmul_cast, mul_right_comm, mul_one_div_cancel hc_ne,
      one_mul]
  rw [hquot, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hifac : (i.factorial : R) = (i : R) * ((i - 1).factorial : R) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : i ≠ 0)).symm
  have hi_ne : (i : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_ne : ((p.parts.count i).factorial : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (p.parts.count i).factorial_ne_zero
  have hipow_ne : (i : R) ^ p.parts.count i ≠ 0 := pow_ne_zero _ hi_ne
  rw [hifac, mul_pow]; field_simp [hy_ne, hipow_ne]

/-- Normalized weighted-average form of the General Reduction Theorem over a characteristic-zero
field:
$$\sum_{\sigma \in S_m} R(\sigma) = |S_m| \sum_{p \vdash m} \frac{1}{|\Omega_p|}
\sum_{P \in \Omega_p} \prod_{i=1}^m \frac{1}{y_i! i^{y_i}}
\prod_{\substack{B \in P \\ |B| = i}} \sum_{N=q}^n \prod_{h \in B} a_{(h); N}.$$ -/
theorem general_reduction_weighted_avg {R : Type*} [Field R] [CharZero R]
    (a : ℕ → ℕ → R) (m q n : ℕ) :
    ∑ σ : Equiv.Perm (Fin m), recurrentSum (permSeq a σ) m q n =
      (Fintype.card (Equiv.Perm (Fin m)) : R) *
        ∑ p : Nat.Partition m,
          (1 / (#{P : Finpartition (Finset.univ : Finset (Fin m)) |
              finpartitionShape P = p} : R)) *
            ∑ P ∈ Finset.univ.filter
                (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ finpartitionShape P = p),
              ∏ i ∈ Finset.Icc 1 m,
                (1 / (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i)) *
                  ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N := by
  rw [general_reduction_grouped, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  symm
  rw [Finset.prod_mul_distrib, ← mul_assoc, weight_factor_eq_prod_pred_factorial p,
    ← Finset.prod_mul_distrib]

/-- Specializing the General Reduction Theorem to an equal sequence family `a k N = b N` cancels
$|S_m|$ and $|\Omega_p|$ and recovers the equal-sequence Reduction Theorem formula for
`sameRecurrentSum`. -/
theorem general_reduction_same_seq {R : Type*} [Field R] [CharZero R]
    (b : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum b m q n =
      ∑ p : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((p.parts.count i).factorial : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, b N ^ i) ^ p.parts.count i := by
  have havg := general_reduction_weighted_avg (fun _ ↦ b) m q n
  simp_rw [permSeq_const, ← sameRecurrentSum_def] at havg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin m)) : R) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  refine mul_left_cancel₀ hperm_ne (havg.trans ?_)
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hPconst : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin m)) ↦ finpartitionShape P = p),
      (∏ i ∈ Finset.Icc 1 m,
        (1 / (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i)) *
          ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ _h ∈ B, b N) =
      ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, b N ^ i) ^ p.parts.count i := fun P hP ↦ by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcongr : (∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ _h ∈ B, b N) =
        ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, b N ^ i :=
      Finset.prod_congr rfl fun B hBf ↦ Finset.sum_congr rfl fun N _ ↦ by
        rw [Finset.prod_const, (Finset.mem_filter.mp hBf).2]
    rw [hcongr, Finset.prod_const, ← finpartitionShape_count, (Finset.mem_filter.mp hP).2,
      mul_pow, one_div_pow, ← one_div_mul_one_div]
    ring
  rw [Finset.sum_congr rfl hPconst, Finset.sum_const, nsmul_eq_mul]
  have hc_ne : (#{P : Finpartition (Finset.univ : Finset (Fin m)) |
      finpartitionShape P = p} : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finpartition_with_shape_pos p).ne'
  rw [← mul_assoc, one_div_mul_cancel hc_ne, one_mul]

/-! ### 5. Explicit specializations for `m = 2` and `m = 3` -/

private def partsEmb {m : ℕ} :
    Finpartition (Finset.univ : Finset (Fin m)) ↪ Finset (Finset (Fin m)) :=
  ⟨Finpartition.parts, fun _ _ h ↦ Finpartition.ext h⟩

@[simp]
private theorem partsEmb_apply {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    partsEmb P = P.parts := by
  rfl

private theorem sum_finpartition_eq_sum_map_parts {R : Type*} [AddCommMonoid R] {m : ℕ}
    (f : Finset (Finset (Fin m)) → R) :
    (∑ P : Finpartition (Finset.univ : Finset (Fin m)), f P.parts) =
      ∑ ps ∈ Finset.univ.map partsEmb, f ps :=
  (Finset.sum_map Finset.univ partsEmb f).symm

private theorem parts_eq_image_part {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    P.parts = Finset.univ.image
      (fun i : Fin m ↦ Finset.univ.filter fun j ↦ P.part j = P.part i) := by
  have hpart : ∀ i : Fin m, (Finset.univ.filter fun j ↦ P.part j = P.part i) = P.part i :=
    fun i ↦ by
      ext j; simp [P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)]
  simp_rw [hpart]
  ext B; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hB ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ P.part_mem.mpr (Finset.mem_univ i)⟩
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
  exact ⟨i, P.part_eq_of_mem hB hi⟩

private theorem map_parts_fin2 :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).map partsEmb =
      {{{0}, {1}}, {{0, 1}}} := by
  ext ps; simp only [Finset.mem_map, Finset.mem_univ, partsEmb_apply, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hps ↦ ?_⟩
  · subst hP; rw [parts_eq_image_part]
    by_cases h01 : P.part 0 = P.part 1
    · right
      have heq : (fun i : Fin 2 ↦ Finset.univ.filter fun j ↦ P.part j = P.part i) =
          fun _ ↦ {0, 1} := by
        funext i; ext j; fin_cases i <;> fin_cases j <;> simp [h01, eq_comm]
      rw [heq]; decide
    · left
      have heq : (fun i : Fin 2 ↦ Finset.univ.filter fun j ↦ P.part j = P.part i) =
          fun i ↦ {i} := by
        funext i; ext j; fin_cases i <;> fin_cases j <;> simp [h01, eq_comm]
      rw [heq]; decide
  · rcases hps with rfl | rfl
    · exact ⟨fiberPartition (fun i : Fin 2 ↦ i.1), by rw [fiberPartition_parts]; decide⟩
    · exact ⟨fiberPartition (fun _ : Fin 2 ↦ 0), by rw [fiberPartition_parts]; decide⟩

private theorem map_parts_fin3 :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 3)))).map partsEmb =
      {{{0}, {1}, {2}}, {{0}, {1, 2}}, {{1}, {0, 2}}, {{2}, {0, 1}}, {{0, 1, 2}}} := by
  ext ps; simp only [Finset.mem_map, Finset.mem_univ, partsEmb_apply, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hps ↦ ?_⟩
  · subst hP; rw [parts_eq_image_part]
    have hstep : ∀ (c : Fin 3 → ℕ), (∀ i j : Fin 3, P.part j = P.part i ↔ c j = c i) →
        (Finset.univ.image fun i : Fin 3 ↦ Finset.univ.filter fun j ↦ P.part j = P.part i) =
          Finset.univ.image fun i : Fin 3 ↦ Finset.univ.filter fun j ↦ c j = c i := by
      intro c hc; congr 1; funext i; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
    by_cases h01 : P.part 0 = P.part 1
    · by_cases h02 : P.part 0 = P.part 2
      · have h12 : P.part 1 = P.part 2 := h01.symm.trans h02
        rw [hstep (fun _ ↦ 0) fun i j ↦ by
          fin_cases i <;> fin_cases j <;>
            first
            | exact iff_of_true rfl rfl
            | exact iff_of_true h01 rfl
            | exact iff_of_true h01.symm rfl
            | exact iff_of_true h02 rfl
            | exact iff_of_true h02.symm rfl
            | exact iff_of_true h12 rfl
            | exact iff_of_true h12.symm rfl]
        decide
      · have h12 : P.part 1 ≠ P.part 2 := fun h ↦ h02 (h01.trans h)
        rw [hstep (fun i ↦ if i = 2 then 1 else 0) fun i j ↦ by
          fin_cases i <;> fin_cases j <;>
            first
            | exact iff_of_true rfl rfl
            | exact iff_of_true h01 (by decide)
            | exact iff_of_true h01.symm (by decide)
            | exact iff_of_false h02 (by decide)
            | exact iff_of_false (Ne.symm h02) (by decide)
            | exact iff_of_false h12 (by decide)
            | exact iff_of_false (Ne.symm h12) (by decide)]
        decide
    · by_cases h02 : P.part 0 = P.part 2
      · have h12 : P.part 1 ≠ P.part 2 := fun h ↦ h01 (h02.trans h.symm)
        rw [hstep (fun i ↦ if i = 1 then 1 else 0) fun i j ↦ by
          fin_cases i <;> fin_cases j <;>
            first
            | exact iff_of_true rfl rfl
            | exact iff_of_true h02 (by decide)
            | exact iff_of_true h02.symm (by decide)
            | exact iff_of_false h01 (by decide)
            | exact iff_of_false (Ne.symm h01) (by decide)
            | exact iff_of_false h12 (by decide)
            | exact iff_of_false (Ne.symm h12) (by decide)]
        decide
      · by_cases h12 : P.part 1 = P.part 2
        · rw [hstep (fun i ↦ if i = 0 then 0 else 1) fun i j ↦ by
            fin_cases i <;> fin_cases j <;>
              first
              | exact iff_of_true rfl rfl
              | exact iff_of_true h12 (by decide)
              | exact iff_of_true h12.symm (by decide)
              | exact iff_of_false h01 (by decide)
              | exact iff_of_false (Ne.symm h01) (by decide)
              | exact iff_of_false h02 (by decide)
              | exact iff_of_false (Ne.symm h02) (by decide)]
          decide
        · rw [hstep (fun i ↦ i.1) fun i j ↦ by
            fin_cases i <;> fin_cases j <;>
              first
              | exact iff_of_true rfl rfl
              | exact iff_of_false h01 (by decide)
              | exact iff_of_false (Ne.symm h01) (by decide)
              | exact iff_of_false h02 (by decide)
              | exact iff_of_false (Ne.symm h02) (by decide)
              | exact iff_of_false h12 (by decide)
              | exact iff_of_false (Ne.symm h12) (by decide)]
          decide
  · rcases hps with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fiberPartition (fun i : Fin 3 ↦ i.1), by rw [fiberPartition_parts]; decide⟩
    · exact ⟨fiberPartition (fun i : Fin 3 ↦ if i = 0 then 0 else 1),
        by rw [fiberPartition_parts]; decide⟩
    · exact ⟨fiberPartition (fun i : Fin 3 ↦ if i = 1 then 0 else 1),
        by rw [fiberPartition_parts]; decide⟩
    · exact ⟨fiberPartition (fun i : Fin 3 ↦ if i = 2 then 0 else 1),
        by rw [fiberPartition_parts]; decide⟩
    · exact ⟨fiberPartition (fun _ : Fin 3 ↦ 0), by rw [fiberPartition_parts]; decide⟩

/-- Order-`2` instance of the General Reduction Theorem for two sequences `a` and `b`:
$$\sum_{N_2=q}^n \sum_{N_1=q}^{N_2} a_{N_2} b_{N_1}
+ \sum_{N_2=q}^n \sum_{N_1=q}^{N_2} b_{N_2} a_{N_1}
= \left(\sum_{N=q}^n a_N\right)\left(\sum_{N=q}^n b_N\right) + \sum_{N=q}^n a_N b_N.$$ -/
theorem general_reduction_two {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (q n : ℕ) :
    (∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, a N₂ * b N₁) +
      (∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, b N₂ * a N₁) =
    (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, b N) +
      ∑ N ∈ Finset.Icc q n, a N * b N := by
  let seq : ℕ → ℕ → R := fun k N ↦ if k = 1 then b N else a N
  have hthm := general_reduction_theorem seq 2 q n
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    sum_finpartition_eq_sum_map_parts (fun ps ↦ ∏ B ∈ ps,
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, seq (h.1 + 1) N),
    map_parts_fin2, Finset.sum_pair (by decide)] at hthm
  have hlhs1 : recurrentSum (permSeq seq (1 : Equiv.Perm (Fin 2))) 2 q n =
      ∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, a N₂ * b N₁ := by
    rw [permSeq_one, recurrentSum_two]
    exact Finset.sum_congr rfl fun N₂ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun N₁ _ ↦ by simp [seq]
  have hlhs2 : recurrentSum (permSeq seq (Equiv.swap (0 : Fin 2) 1)) 2 q n =
      ∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, b N₂ * a N₁ := by
    rw [recurrentSum_two]
    refine Finset.sum_congr rfl fun N₂ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
    rw [show permSeq seq (Equiv.swap (0 : Fin 2) 1) 1 N₁ = a N₁ from
        permSeq_apply_succ seq (Equiv.swap (0 : Fin 2) 1) 0 N₁,
      show permSeq seq (Equiv.swap (0 : Fin 2) 1) 2 N₂ = b N₂ from
        permSeq_apply_succ seq (Equiv.swap (0 : Fin 2) 1) 1 N₂]
  have hrhs1 : (∏ B ∈ ({{0}, {1}} : Finset (Finset (Fin 2))),
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, seq (h.1 + 1) N) =
      (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, b N) := by
    rw [Finset.prod_pair (by decide)]; simp [seq, mul_comm]
  have hrhs2 : (∏ B ∈ ({{0, 1}} : Finset (Finset (Fin 2))),
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, seq (h.1 + 1) N) =
      ∑ N ∈ Finset.Icc q n, a N * b N := by
    rw [Finset.prod_singleton, show (#({0, 1} : Finset (Fin 2)) - 1).factorial = 1 by decide,
      Nat.cast_one, one_mul]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.prod_pair (by decide)]; simp [seq, mul_comm]
  rwa [hlhs1, hlhs2, hrhs1, hrhs2] at hthm

/-- Order-`3` instance of the General Reduction Theorem: explicit 5-term expansion over the
set partitions of `{1, 2, 3}`. -/
theorem general_reduction_three {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (q n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 3), recurrentSum (permSeq a σ) 3 q n =
      (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 2 N) *
          (∑ N ∈ Finset.Icc q n, a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 2 N * a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 2 N) * (∑ N ∈ Finset.Icc q n, a 1 N * a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 3 N) * (∑ N ∈ Finset.Icc q n, a 1 N * a 2 N) +
        2 * ∑ N ∈ Finset.Icc q n, a 1 N * a 2 N * a 3 N := by
  rw [general_reduction_theorem,
    sum_finpartition_eq_sum_map_parts (fun ps ↦ ∏ B ∈ ps,
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N),
    map_parts_fin3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h2pair : ∀ (i j k : Fin 3), i ≠ j →
      (∏ B ∈ ({{k}, {i, j}} : Finset (Finset (Fin 3))),
        ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N) =
      (∑ N ∈ Finset.Icc q n, a (k.1 + 1) N) *
        (∑ N ∈ Finset.Icc q n, a (i.1 + 1) N * a (j.1 + 1) N) := by
    intro i j k hij
    have hne : ({k} : Finset (Fin 3)) ≠ {i, j} := by
      intro h; have := congrArg Finset.card h; simp [Finset.card_pair hij] at this
    rw [Finset.prod_pair hne, Finset.card_singleton, Finset.card_pair hij]
    simp [Finset.prod_pair hij]
  have ht1 : (∏ B ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))),
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N) =
      (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 2 N) *
        (∑ N ∈ Finset.Icc q n, a 3 N) := by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
  have ht5 : (∏ B ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))),
      ((#B - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a (h.1 + 1) N) =
      2 * ∑ N ∈ Finset.Icc q n, a 1 N * a 2 N * a 3 N := by
    rw [Finset.prod_singleton, show (#({0, 1, 2} : Finset (Fin 3)) - 1).factorial = 2 by decide,
      Nat.cast_ofNat]
    congr 1; refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    change a 1 N * (a 2 N * a 3 N) = a 1 N * a 2 N * a 3 N; ring
  rw [ht1, h2pair 1 2 0 (by decide), h2pair 0 2 1 (by decide), h2pair 0 1 2 (by decide), ht5]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Order-`3` instance of the General Reduction Theorem written with the explicit nested triple sum
on the left-hand side. -/
theorem general_reduction_three_expanded {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (q n : ℕ) :
    (∑ σ : Equiv.Perm (Fin 3),
      ∑ N₃ ∈ Finset.Icc q n, ∑ N₂ ∈ Finset.Icc q N₃, ∑ N₁ ∈ Finset.Icc q N₂,
        a ((σ 2).1 + 1) N₃ * a ((σ 1).1 + 1) N₂ * a ((σ 0).1 + 1) N₁) =
      (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 2 N) *
          (∑ N ∈ Finset.Icc q n, a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 2 N * a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 2 N) * (∑ N ∈ Finset.Icc q n, a 1 N * a 3 N) +
        (∑ N ∈ Finset.Icc q n, a 3 N) * (∑ N ∈ Finset.Icc q n, a 1 N * a 2 N) +
        2 * ∑ N ∈ Finset.Icc q n, a 1 N * a 2 N * a 3 N := by
  rw [← general_reduction_three a q n]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [recurrentSum_succ]
  refine Finset.sum_congr rfl fun N₃ _ ↦ ?_
  rw [recurrentSum_two, Finset.mul_sum]; refine Finset.sum_congr rfl fun N₂ _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
  rw [show permSeq a σ 1 N₁ = a ((σ 0).1 + 1) N₁ from permSeq_apply_succ a σ 0 N₁,
    show permSeq a σ 2 N₂ = a ((σ 1).1 + 1) N₂ from permSeq_apply_succ a σ 1 N₂,
    show permSeq a σ 3 N₃ = a ((σ 2).1 + 1) N₃ from permSeq_apply_succ a σ 2 N₃]

end Papers.arxiv_2101_09089
