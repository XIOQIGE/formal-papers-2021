module

/- Source paper attribution (adapted work):
   Title: Dynamical IP*-sets in weak rings
   Authors: Pintu Debnath, Sayan Goswami
   Source: arXiv:2110.08052v1 (2021-10-14 LaTeX source), https://arxiv.org/abs/2110.08052v1
   Copyright: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: Adapted from the source preprint as an AI-generated Lean 4 formalization.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2110_08052.DynamicalLemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Zigzag Dynamical IP*-Theorem in Weak Rings

Formalization of the main zigzag sum-and-product theorem for additive dynamical IP*-sets in
weak rings, together with intended-domain non-vacuity and non-commutative witnesses:

1. **Strong zigzag `ZFS ∪ ZAP` theorem**:
   - `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap`: in any two-sided weak ring
     `(S, +, *)` (`[AddSemigroup S] [Semigroup S] [LeftDistribClass S] [RightDistribClass S]`),
     every additive dynamical IP*-set `A ⊆ S` and any `l` sequences `x : Fin l → ℕ+ → S` admit
     a strictly increasing block sequence `H` whose simultaneous sum subsystems
     `y i n := orderedSum (H n) (hH n) (x i)` satisfy `zfsSet y ∪ zapSet y ⊆ A`.
   - `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing`: variant taking
     `(hS : Papers.arxiv_2110_08052.IsWeakRing S)` directly.
2. **Literal `ZFS ∪ ZFP` statement and subsystem bundling**:
   - `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp` and
     `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp_of_isWeakRing`: the literal `ZFS ∪ ZFP`
     corollaries deduced from `ZFS ∪ ZAP` via `Papers.arxiv_2110_08052.zfpSet_subset_zapSet`.
   - `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_subsystems_zfs_zap`: bundled `IsSumSubsystem`
     form.
3. **Intended-domain non-vacuity and non-commutative witnesses**:
   - `Papers.arxiv_2110_08052.evenTopLeftMatrix_isAddDynamicalIPStarSet`: `{M : Matrix (Fin 2)
     (Fin 2) ℤ | Even (M 0 0)}` is an additive dynamical IP*-set at universe `0` via
     `(ZMod 2, Measure.count)`.
   - `Papers.arxiv_2110_08052.noncomm_matrix_weakRing_zigzag_witness`: instantiates the main theorem
     on two non-commuting matrix sequences in `Matrix (Fin 2) (Fin 2) ℤ`.
   - `Papers.arxiv_2110_08052.pnat_weakRing_zigzag_witness`: instantiates the weak-ring theorem on
     the non-ring weak ring `ℕ+` and `{n : ℕ+ | Even (n : ℕ)}`.

## Main declarations

- `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing`
- `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp_of_isWeakRing`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_subsystems_zfs_zap`
- `Papers.arxiv_2110_08052.evenTopLeftMatrix_isAddDynamicalIPStarSet`,
  `Papers.arxiv_2110_08052.noncomm_matrix_weakRing_zigzag_witness`,
  `Papers.arxiv_2110_08052.pnat_weakRing_zigzag_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Thm. 2.10 (`main.tex:435-444`, literal `ZFS ∪ ZFP` statement):
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp_of_isWeakRing`.
- Proof of Thm. 2.10 (`main.tex:446-513`, strong `ZFS ∪ ZAP` theorem):
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing`,
  `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_subsystems_zfs_zap`.

## Formalization notes

The statement at `main.tex:443` writes `ZFS ∪ ZFP ⊆ A` whereas the inductive proof at
`main.tex:490-512` establishes the stronger `ZFS ∪ ZAP ⊆ A`; both forms are formalized (see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2110_08052

/-! ### 1. Inductive Zigzag Construction and Main Theorem -/

section MainTheorem

private lemma orderedSum_eq_of_eq {ι S : Type*} [LinearOrder ι] [AddSemigroup S]
    {F₁ F₂ : Finset ι} (h : F₁ = F₂) (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) (f : ι → S) :
    orderedSum F₁ h₁ f = orderedSum F₂ h₂ f := by
  subst h
  rfl

private structure ZigzagState {S : Type*} [AddSemigroup S] [Semigroup S]
    {l : ℕ} (x : Fin l → ℕ+ → S) (C : Set S) where
  len : ℕ
  H : ℕ+ → Finset ℕ+
  hH_ne : ∀ n, (H n).Nonempty
  hH_step : ∀ n : ℕ+, (n : ℕ) < len → ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b
  bound : ℕ
  hbound : ∀ n : ℕ+, (n : ℕ) ≤ len → ∀ a ∈ H n, (a : ℕ) ≤ bound
  zfs_sub : zfsFinSet (fun i n ↦ orderedSum (H n) (hH_ne n) (x i)) len ⊆ C
  zap_sub : zapFinSet (fun i n ↦ orderedSum (H n) (hH_ne n) (x i)) len ⊆ C

private noncomputable def zigzagStateNext.{u, v} {S : Type v} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {l : ℕ} {x : Fin l → ℕ+ → S} {C : Set S}
    (hC : IsAddDynamicalIPStarSet.{u} C)
    (hC_quot : ∀ t ∈ C, IsAddDynamicalIPStarSet.{u} (leftAddQuotient t C))
    (st : ZigzagState x C) : ZigzagState x C := by
  classical
  let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (st.H n) (st.hH_ne n) (x i)
  let B_fin : Finset S :=
    ((zfsFinSet_finite y st.len).union (zapFinSet_finite y st.len)).toFinset
  have hB_sub : ∀ s ∈ B_fin, s ∈ C := fun s hs ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hs with hs_zfs | hs_zap
    · exact st.zfs_sub hs_zfs
    · exact st.zap_sub hs_zap
  let D : Set S :=
    C ∩ (⋂ s ∈ B_fin, leftAddQuotient s C) ∩ (⋂ q ∈ B_fin, rightQuotient C q) ∩
      (⋂ p ∈ B_fin, leftQuotient p C) ∩ (⋂ p ∈ B_fin, ⋂ q ∈ B_fin, twoSidedQuotient p C q)
  have hD1 : IsAddDynamicalIPStarSet.{u} (⋂ s ∈ B_fin, leftAddQuotient s C) :=
    IsAddDynamicalIPStarSet.biInter_finset B_fin _
      fun s hs ↦ hC_quot s (hB_sub s hs)
  have hD2 : IsAddDynamicalIPStarSet.{u} (⋂ q ∈ B_fin, rightQuotient C q) :=
    IsAddDynamicalIPStarSet.biInter_finset B_fin _
      fun q _ ↦ hC.rightQuotient q
  have hD3 : IsAddDynamicalIPStarSet.{u} (⋂ p ∈ B_fin, leftQuotient p C) :=
    IsAddDynamicalIPStarSet.biInter_finset B_fin _
      fun p _ ↦ hC.leftQuotient p
  have hD4 : IsAddDynamicalIPStarSet.{u}
      (⋂ p ∈ B_fin, ⋂ q ∈ B_fin, twoSidedQuotient p C q) :=
    IsAddDynamicalIPStarSet.biInter_finset B_fin _
      fun p _ ↦ IsAddDynamicalIPStarSet.biInter_finset B_fin _
        fun q _ ↦ hC.twoSidedQuotient p q
  have hD : IsAddDynamicalIPStarSet.{u} D :=
    (((hC.inter hD1).inter hD2).inter hD3).inter hD4
  have hblocks :=
    exists_finset_gt_forall_orderedSum_mem_of_isAddIPStarSet hD.isAddIPStarSet l x st.bound
  let H_new : Finset ℕ+ := hblocks.choose
  have hH_new : H_new.Nonempty := hblocks.choose_spec.choose
  have hgt_new : ∀ t ∈ H_new, st.bound < (t : ℕ) := hblocks.choose_spec.choose_spec.1
  have hw_mem : ∀ i : Fin l, orderedSum H_new hH_new (x i) ∈ D :=
    hblocks.choose_spec.choose_spec.2
  let w : Fin l → S := fun i ↦ orderedSum H_new hH_new (x i)
  have hwC : ∀ i : Fin l, w i ∈ C := fun i ↦ (hw_mem i).1.1.1.1
  have hw_add : ∀ i : Fin l, ∀ s ∈ B_fin, s + w i ∈ C := fun i s hs ↦
    mem_leftAddQuotient_iff.mp (Set.mem_iInter₂.mp (hw_mem i).1.1.1.2 s hs)
  have hw_right : ∀ i : Fin l, ∀ q ∈ B_fin, w i * q ∈ C := fun i q hq ↦
    mem_rightQuotient_iff.mp (Set.mem_iInter₂.mp (hw_mem i).1.1.2 q hq)
  have hw_left : ∀ i : Fin l, ∀ p ∈ B_fin, p * w i ∈ C := fun i p hp ↦
    mem_leftQuotient_iff.mp (Set.mem_iInter₂.mp (hw_mem i).1.2 p hp)
  have hw_two : ∀ i : Fin l, ∀ p ∈ B_fin, ∀ q ∈ B_fin, p * w i * q ∈ C := fun i p hp q hq ↦
    mem_twoSidedQuotient_iff.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (hw_mem i).2 p hp) q hq)
  have hmem_zfs : ∀ {s : S}, s ∈ zfsFinSet y st.len → s ∈ B_fin := fun hs ↦
    (Set.Finite.mem_toFinset _).mpr (Set.mem_union_left _ hs)
  have hmem_zap : ∀ {s : S}, s ∈ zapFinSet y st.len → s ∈ B_fin := fun hs ↦
    (Set.Finite.mem_toFinset _).mpr (Set.mem_union_right _ hs)
  let H' : ℕ+ → Finset ℕ+ := fun n ↦ if n = st.len.succPNat then H_new else st.H n
  have hH'_ne : ∀ n, (H' n).Nonempty := fun n ↦ by
    dsimp [H']
    split_ifs <;> [exact hH_new; exact st.hH_ne n]
  have hH'_agree : ∀ n : ℕ+, (n : ℕ) ≤ st.len → H' n = st.H n := fun n hn ↦ by
    have hne : n ≠ st.len.succPNat := fun h ↦ by
      have hv := congrArg PNat.val h
      change (n : ℕ) = st.len + 1 at hv
      omega
    dsimp [H']
    rw [ite_eq_right hne]
  let y' : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H' n) (hH'_ne n) (x i)
  have hy'_agree : ∀ (i : Fin l) (n : ℕ+), (n : ℕ) ≤ st.len → y' i n = y i n := fun i n hn ↦
    orderedSum_eq_of_eq (hH'_agree n hn) _ _ (x i)
  have hy'_last : ∀ i : Fin l, y' i st.len.succPNat = w i := fun i ↦
    orderedSum_eq_of_eq (by dsimp [H']; rw [ite_eq_left rfl] : H' st.len.succPNat = H_new) _
      hH_new (x i)
  exact
    { len := st.len + 1
      H := H'
      hH_ne := hH'_ne
      hH_step := fun n hn a ha b hb ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
        · rw [hH'_agree n (le_of_lt hlt)] at ha
          rw [hH'_agree (n + 1) (by change (n : ℕ) + 1 ≤ st.len; omega)] at hb
          exact st.hH_step n hlt a ha b hb
        · rw [hH'_agree n (le_of_eq heq)] at ha
          have hn1 : n + 1 = st.len.succPNat :=
            PNat.eq (by change (n : ℕ) + 1 = st.len + 1; omega)
          have hb' : b ∈ H_new := by dsimp [H'] at hb; rwa [ite_eq_left hn1] at hb
          have h1 : (a : ℕ) ≤ st.bound := st.hbound n (le_of_eq heq) a ha
          have h2 : st.bound < (b : ℕ) := hgt_new b hb'
          change (a : ℕ) < (b : ℕ); omega
      bound := max st.bound (H_new.max' hH_new : ℕ)
      hbound := fun n hn a ha ↦ by
        rcases Nat.lt_or_eq_of_le hn with hlt | heq
        · rw [hH'_agree n (Nat.lt_succ_iff.mp hlt)] at ha
          exact le_trans (st.hbound n (Nat.lt_succ_iff.mp hlt) a ha) (le_max_left _ _)
        · have hns : n = st.len.succPNat := PNat.eq heq
          have ha' : a ∈ H_new := by dsimp [H'] at ha; rwa [ite_eq_left hns] at ha
          exact le_trans (Finset.le_max' H_new a ha') (le_max_right _ _)
      zfs_sub := fun z hz ↦ by
        rcases zfsFinSet_succ_decomp y' st.len hz with h1 | ⟨i, rfl⟩ | ⟨s, hs, i, rfl⟩
        · rw [zfsFinSet_congr hy'_agree] at h1; exact st.zfs_sub h1
        · rw [hy'_last i]; exact hwC i
        · rw [zfsFinSet_congr hy'_agree] at hs; rw [hy'_last i]
          exact hw_add i s (hmem_zfs hs)
      zap_sub := fun z hz ↦ by
        rcases zapFinSet_succ_decomp y' st.len hz with
            h1 | ⟨i, rfl⟩ | ⟨q, hq, i, rfl⟩ | ⟨p, hp, i, rfl⟩ | ⟨p, hp, q, hq, i, rfl⟩
        · rw [zapFinSet_congr hy'_agree] at h1; exact st.zap_sub h1
        · rw [hy'_last i]; exact hwC i
        · rw [zapFinSet_congr hy'_agree] at hq; rw [hy'_last i]
          exact hw_right i q (hmem_zap hq)
        · rw [zapFinSet_congr hy'_agree] at hp; rw [hy'_last i]
          exact hw_left i p (hmem_zap hp)
        · rw [zapFinSet_congr hy'_agree] at hp hq; rw [hy'_last i]
          exact hw_two i p (hmem_zap hp) q (hmem_zap hq) }

/-- **Zigzag Dynamical IP*-Theorem in Weak Rings (strong `ZFS ∪ ZAP` form)**: in any two-sided
weak ring `(S, +, *)`, for any additive dynamical IP*-set `A ⊆ S` and any `l` sequences
`x : Fin l → ℕ+ → S`, there exists a strictly increasing block sequence `H` whose simultaneous sum
subsystems `y i n := orderedSum (H n) (hH n) (x i)` satisfy `zfsSet y ∪ zapSet y ⊆ A`. -/
theorem dynamicalIPStar_zigzag_zfs_zap.{u, v} {S : Type v} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH n) (x i)
      zfsSet y ∪ zapSet y ⊆ A := by
  classical
  obtain ⟨C, hCA, hC, hC_quot⟩ := hA.exists_subset_leftAddQuotient
  let st0 : ZigzagState x C :=
    ⟨0, fun _ ↦ {1}, fun _ ↦ Finset.singleton_nonempty 1, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      0, fun n hn ↦ absurd hn (Nat.not_le_of_gt n.pos),
      by rw [zfsFinSet_zero]; exact Set.empty_subset _,
      by rw [zapFinSet_zero]; exact Set.empty_subset _⟩
  let step : ZigzagState x C → ZigzagState x C := zigzagStateNext.{u, v} hC hC_quot
  let seq : ℕ → ZigzagState x C := Nat.rec st0 (fun _ st ↦ step st)
  have hlen : ∀ m : ℕ, (seq m).len = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (· + 1) ih
  have hagree : ∀ m k : ℕ, m ≤ k → ∀ n : ℕ+, (n : ℕ) ≤ m → (seq k).H n = (seq m).H n := by
    intro m k hmk
    suffices ∀ d : ℕ, ∀ n : ℕ+, (n : ℕ) ≤ m → (seq (m + d)).H n = (seq m).H n by
      rw [← Nat.add_sub_cancel' hmk]
      exact this (k - m)
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro n hn
      have hne : n ≠ (seq (m + d)).len.succPNat := fun h ↦ by
        have hv := congrArg PNat.val h
        rw [hlen (m + d)] at hv
        change (n : ℕ) = m + d + 1 at hv
        omega
      have hst : (seq (m + d + 1)).H n = (seq (m + d)).H n := by
        change (if n = (seq (m + d)).len.succPNat then _ else (seq (m + d)).H n) =
          (seq (m + d)).H n
        rw [ite_eq_right hne]
      exact hst.trans (ih n hn)
  let H : ℕ+ → Finset ℕ+ := fun n ↦ (seq (n : ℕ)).H n
  have hH_ne : ∀ n : ℕ+, (H n).Nonempty := fun n ↦ (seq (n : ℕ)).hH_ne n
  have hcoh : ∀ (k : ℕ) (n : ℕ+), (n : ℕ) ≤ k → (seq k).H n = H n :=
    fun k n hn ↦ hagree (n : ℕ) k hn n le_rfl
  have hH_step : ∀ n : ℕ+, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b := fun n a ha b hb ↦ by
    have ha' : a ∈ (seq ((n : ℕ) + 1)).H n := by rwa [hcoh ((n : ℕ) + 1) n (Nat.le_succ _)]
    have hlt : (n : ℕ) < (seq ((n : ℕ) + 1)).len := by
      rw [hlen ((n : ℕ) + 1)]
      exact Nat.lt_succ_self _
    exact (seq ((n : ℕ) + 1)).hH_step n hlt a ha' b hb
  let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH_ne n) (x i)
  refine ⟨H, hH_ne, hH_step, Set.union_subset ?_ ?_⟩
  · intro z hz
    rw [zfsSet_eq_iUnion_zfsFinSet] at hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have heq := zfsFinSet_congr (x := y)
      (y := fun i n ↦ orderedSum ((seq k).H n) ((seq k).hH_ne n) (x i))
      (fun i n hn ↦ orderedSum_eq_of_eq (hcoh k n hn).symm _ _ (x i))
    have hsub := (seq k).zfs_sub; rw [hlen k] at hsub; exact hCA (hsub (heq ▸ hk))
  · intro z hz
    rw [zapSet_eq_iUnion_zapFinSet] at hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have heq := zapFinSet_congr (x := y)
      (y := fun i n ↦ orderedSum ((seq k).H n) ((seq k).hH_ne n) (x i))
      (fun i n hn ↦ orderedSum_eq_of_eq (hcoh k n hn).symm _ _ (x i))
    have hsub := (seq k).zap_sub; rw [hlen k] at hsub; exact hCA (hsub (heq ▸ hk))

/-- Variant of `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap` taking
`(hS : Papers.arxiv_2110_08052.IsWeakRing S)` explicitly instead of `[LeftDistribClass S]` and
`[RightDistribClass S]`. -/
theorem dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing.{u, v} {S : Type v}
    [AddSemigroup S] [Semigroup S] (hS : IsWeakRing S) {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH n) (x i)
      zfsSet y ∪ zapSet y ⊆ A := by
  obtain ⟨hL, hR⟩ := isWeakRing_iff_distribClass.mp hS
  exact dynamicalIPStar_zigzag_zfs_zap hA l x

/-- **Zigzag Dynamical IP*-Theorem in Weak Rings (literal `ZFS ∪ ZFP` statement)**: in any
two-sided weak ring `(S, +, *)`, for any additive dynamical IP*-set `A ⊆ S` and any `l` sequences
`x : Fin l → ℕ+ → S`, there exists a strictly increasing block sequence `H` whose simultaneous sum
subsystems `y i n := orderedSum (H n) (hH n) (x i)` satisfy `zfsSet y ∪ zfpSet y ⊆ A`. -/
theorem dynamicalIPStar_zigzag_zfs_zfp.{u, v} {S : Type v} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH n) (x i)
      zfsSet y ∪ zfpSet y ⊆ A := by
  obtain ⟨H, hH, hstep, hsub⟩ := dynamicalIPStar_zigzag_zfs_zap hA l x
  exact ⟨H, hH, hstep, Set.union_subset (Set.subset_union_left.trans hsub)
    ((zfpSet_subset_zapSet _).trans (Set.subset_union_right.trans hsub))⟩

/-- Variant of `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp` taking
`(hS : Papers.arxiv_2110_08052.IsWeakRing S)` explicitly instead of `[LeftDistribClass S]` and
`[RightDistribClass S]`. -/
theorem dynamicalIPStar_zigzag_zfs_zfp_of_isWeakRing.{u, v} {S : Type v}
    [AddSemigroup S] [Semigroup S] (hS : IsWeakRing S) {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
      (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
      let y : Fin l → ℕ+ → S := fun i n ↦ orderedSum (H n) (hH n) (x i)
      zfsSet y ∪ zfpSet y ⊆ A := by
  obtain ⟨hL, hR⟩ := isWeakRing_iff_distribClass.mp hS
  exact dynamicalIPStar_zigzag_zfs_zfp hA l x

/-- Bundled subsystem form of `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap`, returning
`y` with `∀ i, Papers.arxiv_2110_08052.IsSumSubsystem (y i) (x i)` and
`zfsSet y ∪ zapSet y ⊆ A`. -/
theorem dynamicalIPStar_zigzag_subsystems_zfs_zap.{u, v} {S : Type v} [AddSemigroup S]
    [Semigroup S] [LeftDistribClass S] [RightDistribClass S] {A : Set S}
    (hA : IsAddDynamicalIPStarSet.{u} A) (l : ℕ) (x : Fin l → ℕ+ → S) :
    ∃ y : Fin l → ℕ+ → S, (∀ i : Fin l, IsSumSubsystem (y i) (x i)) ∧ zfsSet y ∪ zapSet y ⊆ A := by
  obtain ⟨H, hH, hstep, hsub⟩ := dynamicalIPStar_zigzag_zfs_zap hA l x
  exact ⟨fun i n ↦ orderedSum (H n) (hH n) (x i), fun _ ↦ ⟨H, hH, hstep, fun _ ↦ rfl⟩, hsub⟩

end MainTheorem

/-! ### 2. Intended-Domain Non-Vacuity and Non-Commutative Witnesses -/

section Witnesses

private lemma zmod2_addRight_measurePreserving (c : ZMod 2) :
    @MeasureTheory.MeasurePreserving (ZMod 2) (ZMod 2) ⊤ ⊤ (fun x : ZMod 2 ↦ x + c)
      (@MeasureTheory.Measure.count (ZMod 2) ⊤) (@MeasureTheory.Measure.count (ZMod 2) ⊤) := by
  rw [@measurePreserving_iff_forall_measurableSet (ZMod 2) ⊤]
  intro B _
  refine ⟨trivial, ?_⟩
  have himg : (fun x : ZMod 2 ↦ x + c) ⁻¹' B = (fun x : ZMod 2 ↦ x - c) '' B := by
    ext x
    exact ⟨fun hx ↦ ⟨x + c, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [himg]
  exact MeasureTheory.Measure.count_injective_image' (fun x y h ↦ by simpa using h) trivial trivial

/-- In the non-commutative ring `Matrix (Fin 2) (Fin 2) ℤ`, the set `{M | Even (M 0 0)}` of
matrices with even top-left entry is an additive dynamical IP*-set at universe `0`, witnessed by
the modular shift action `T M r = r + ((M 0 0 : ℤ) : ZMod 2)` on `(ZMod 2, Measure.count)`. -/
theorem evenTopLeftMatrix_isAddDynamicalIPStarSet :
    IsAddDynamicalIPStarSet.{0}
      {M : Matrix (Fin 2) (Fin 2) ℤ | Even (M 0 0)} := by
  let mX : MeasurableSpace (ZMod 2) := ⊤
  let μ : MeasureTheory.Measure (ZMod 2) := @MeasureTheory.Measure.count (ZMod 2) mX
  have hμ : MeasureTheory.IsFiniteMeasure μ :=
    @MeasureTheory.Measure.count.isFiniteMeasure (ZMod 2) mX _
  let T : Matrix (Fin 2) (Fin 2) ℤ → ZMod 2 → ZMod 2 := fun M r ↦ r + ((M 0 0 : ℤ) : ZMod 2)
  have hT : @IsAddMeasurePreservingAction (Matrix (Fin 2) (Fin 2) ℤ)
      (ZMod 2) _ mX T μ := by
    rw [@isAddMeasurePreservingAction_iff (Matrix (Fin 2) (Fin 2) ℤ) (ZMod 2) _ mX]
    refine ⟨fun M ↦ zmod2_addRight_measurePreserving ((M 0 0 : ℤ) : ZMod 2),
      fun M N ↦ ?_, fun E hE ↦ ?_⟩
    · funext r
      change r + ((N 0 0 : ℤ) : ZMod 2) + ((M 0 0 : ℤ) : ZMod 2) =
        r + (((M + N) 0 0 : ℤ) : ZMod 2)
      rw [Matrix.add_apply]
      push_cast
      ring
    · have hE0 : E = 0 := by simpa using (hE 0).1
      funext r
      simp [T, hE0]
  refine isAddDynamicalIPStarSet_iff.mpr
    ⟨ZMod 2, mX, μ, hμ, T, {0}, hT, trivial, ?_, fun M hM ↦ ?_⟩
  · change 0 < @MeasureTheory.Measure.count (ZMod 2) mX {0}
    rw [@MeasureTheory.Measure.count_singleton' (ZMod 2) mX 0 trivial]
    exact zero_lt_one
  · change 0 < μ ({0} ∩ T M ⁻¹' {0}) at hM
    have hne : ({0} ∩ T M ⁻¹' {0}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hM
    obtain ⟨r, hr0, hrM⟩ := hne
    rw [Set.mem_singleton_iff] at hr0
    rw [Set.mem_preimage, Set.mem_singleton_iff, hr0] at hrM
    dsimp [T] at hrM
    rw [zero_add, ZMod.intCast_zmod_eq_zero_iff_dvd] at hrM
    exact even_iff_two_dvd.mpr (by simpa using hrM)

private lemma matrix_finset_sum_apply {m n α ι : Type*} [AddCommMonoid α]
    (F : Finset ι) (g : ι → Matrix m n α) (i : m) (j : n) :
    (∑ t ∈ F, g t) i j = ∑ t ∈ F, g t i j := by
  induction F using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Matrix.add_apply, ih, Finset.sum_cons]

/-- Non-commutative intended-domain witness on `Matrix (Fin 2) (Fin 2) ℤ`: verifies
`Papers.arxiv_2110_08052.IsWeakRing (Matrix (Fin 2) (Fin 2) ℤ)`, constructs two non-commuting
sequences `x : Fin 2 → ℕ+ → Matrix (Fin 2) (Fin 2) ℤ` whose initial product `x 0 1 * x 1 1` lies
outside `{M | Even (M 0 0)}`, and instantiates
`Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap` to obtain a block subsystem `y` with
non-commuting opposite-order zigzag products `y 0 1 * y 1 2` and `y 1 2 * y 0 1` inside
`zapSet y ⊆ {M | Even (M 0 0)}`. -/
theorem noncomm_matrix_weakRing_zigzag_witness :
    let x : Fin 2 → ℕ+ → Matrix (Fin 2) (Fin 2) ℤ := fun i n ↦
      if i = 0 then Matrix.of ![![0, (n : ℤ)], ![0, 0]]
      else Matrix.of ![![0, 0], ![(n : ℤ), 0]]
    IsWeakRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      x 0 1 * x 1 1 ≠ x 1 1 * x 0 1 ∧
      x 0 1 * x 1 1 ∉ {M : Matrix (Fin 2) (Fin 2) ℤ | Even (M 0 0)} ∧
      ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
        let y : Fin 2 → ℕ+ → Matrix (Fin 2) (Fin 2) ℤ :=
          fun i n ↦ orderedSum (H n) (hH n) (x i)
        zfsSet y ∪ zapSet y ⊆ {M : Matrix (Fin 2) (Fin 2) ℤ | Even (M 0 0)} ∧
          y 0 1 * y 1 2 ≠ y 1 2 * y 0 1 ∧
          y 0 1 * y 1 2 ∈ zapSet y ∧ y 1 2 * y 0 1 ∈ zapSet y := by
  intro x
  have hWR : IsWeakRing (Matrix (Fin 2) (Fin 2) ℤ) :=
    isWeakRing_iff_distribClass.mpr ⟨inferInstance, inferInstance⟩
  have hx01 : (x 0 1 * x 1 1) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [x]
  have hx10 : (x 1 1 * x 0 1) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [x]
  have hx_nc : x 0 1 * x 1 1 ≠ x 1 1 * x 0 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; omega
  have hx_not : x 0 1 * x 1 1 ∉ {M : Matrix (Fin 2) (Fin 2) ℤ | Even (M 0 0)} := by
    change ¬ Even ((x 0 1 * x 1 1) 0 0); rw [hx01]; exact Int.not_even_one
  obtain ⟨H, hH, hstep, hsub⟩ :=
    dynamicalIPStar_zigzag_zfs_zap evenTopLeftMatrix_isAddDynamicalIPStarSet 2 x
  let y : Fin 2 → ℕ+ → Matrix (Fin 2) (Fin 2) ℤ := fun i n ↦ orderedSum (H n) (hH n) (x i)
  have hy0 : ∀ n : ℕ+, y 0 n 0 0 = 0 ∧ y 0 n 1 0 = 0 ∧ y 0 n 0 1 = ∑ t ∈ H n, (t : ℤ) :=
    fun n ↦ by simp [y, orderedSum_eq_finset_sum, matrix_finset_sum_apply, x]
  have hy1 : ∀ n : ℕ+, y 1 n 0 0 = 0 ∧ y 1 n 0 1 = 0 ∧ y 1 n 1 0 = ∑ t ∈ H n, (t : ℤ) :=
    fun n ↦ by simp [y, orderedSum_eq_finset_sum, matrix_finset_sum_apply, x]
  have hy_mul_pos : 0 < (y 0 1 * y 1 2) 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, (hy0 1).1, (hy0 1).2.2, (hy1 2).2.2]
    simp only [Fin.isValue, zero_mul, zero_add]
    exact mul_pos
      (Finset.sum_pos (fun t _ ↦ Int.natCast_pos.mpr t.pos) (hH 1))
      (Finset.sum_pos (fun t _ ↦ Int.natCast_pos.mpr t.pos) (hH 2))
  have hy_mul_zero : (y 1 2 * y 0 1) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, (hy1 2).1, (hy1 2).2.1, (hy0 1).1, (hy0 1).2.1]
    simp
  have hy_nc : y 0 1 * y 1 2 ≠ y 1 2 * y 0 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; omega
  have hy_mem12 : y 0 1 * y 1 2 ∈ zapSet y := by
    refine zapFinSet_subset_zapSet y 2 ?_; rw [zapFinSet_two_two_eq]; simp
  have hy_mem21 : y 1 2 * y 0 1 ∈ zapSet y := by
    refine zapFinSet_subset_zapSet y 2 ?_; rw [zapFinSet_two_two_eq]; simp
  exact ⟨hWR, hx_nc, hx_not, H, hH, hstep, hsub, hy_nc, hy_mem12, hy_mem21⟩

/-- Non-ring weak-ring witness on `ℕ+`: instantiates
`Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing` on the proper additive
dynamical IP*-subset `{n : ℕ+ | Even (n : ℕ)}` and the sequences `x 0 n = n + n + 1`,
`x 1 n = n + 1`. -/
theorem pnat_weakRing_zigzag_witness :
    let x : Fin 2 → ℕ+ → ℕ+ := fun i n ↦ if i = 0 then n + n + 1 else n + 1
    IsWeakRing ℕ+ ∧ (1 : ℕ+) ∉ {n : ℕ+ | Even (n : ℕ)} ∧
      x 0 1 ∉ {n : ℕ+ | Even (n : ℕ)} ∧
      ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧
        let y : Fin 2 → ℕ+ → ℕ+ := fun i n ↦ orderedSum (H n) (hH n) (x i)
        zfsSet y ∪ zapSet y ⊆ {n : ℕ+ | Even (n : ℕ)} ∧
          y 0 1 + y 1 2 ∈ {n : ℕ+ | Even (n : ℕ)} ∧
          y 0 1 * y 1 2 ∈ {n : ℕ+ | Even (n : ℕ)} := by
  intro x
  have h1 : (1 : ℕ+) ∉ {n : ℕ+ | Even (n : ℕ)} := Nat.not_even_one
  have hx01 : x 0 1 ∉ {n : ℕ+ | Even (n : ℕ)} := by
    change ¬ Even ((1 + 1 + 1 : ℕ+) : ℕ); decide
  obtain ⟨H, hH, hstep, hsub⟩ := dynamicalIPStar_zigzag_zfs_zap_of_isWeakRing isWeakRing_pnat
    even_isAddDynamicalIPStarSet_pnat 2 x
  let y : Fin 2 → ℕ+ → ℕ+ := fun i n ↦ orderedSum (H n) (hH n) (x i)
  have hsum_mem : y 0 1 + y 1 2 ∈ {n : ℕ+ | Even (n : ℕ)} := by
    refine hsub (Set.subset_union_left ?_)
    refine mem_zfsSet_iff.mpr ⟨insert (1 : ℕ+) {2}, Finset.insert_nonempty 1 {2},
      fun t ↦ if t = 1 then 0 else 1, ?_⟩
    rw [orderedSum_insert_of_lt (Finset.singleton_nonempty (2 : ℕ+))
      (fun b hb ↦ by rw [Finset.mem_singleton] at hb; subst hb; decide),
      orderedSum_singleton]
    rfl
  have hprod_mem : y 0 1 * y 1 2 ∈ {n : ℕ+ | Even (n : ℕ)} := by
    refine hsub (Set.subset_union_right (zapFinSet_subset_zapSet y 2 ?_))
    rw [zapFinSet_two_two_eq]; simp
  exact ⟨isWeakRing_pnat, h1, hx01, H, hH, hstep, hsub, hsum_mem, hprod_mem⟩

end Witnesses

end Papers.arxiv_2110_08052

end
