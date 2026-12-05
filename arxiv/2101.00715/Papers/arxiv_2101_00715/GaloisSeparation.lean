module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "Norm
   hypergraphs", arXiv:2101.00715, https://arxiv.org/abs/2101.00715. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteBoxTuran
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.Trace

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galois-Separated Partite Hypergraphs over Finite Field Extensions

This module formalizes the Galois-separation hypergraph construction from Cosmin Pohoata and
Dmitriy Zakharov, *Norm hypergraphs* (`arXiv:2101.00715`), unconditionally in Lean under standard
Lean axioms:

1. **Pairwise `(d - 1)`-basis families and finite-field tower instantiation**:
   `IsPairwiseBasis`, `isPairwiseBasis_def`, `isPairwiseBasis_iff`, `IsPairwiseBasis.ne_zero`,
   `IsPairwiseBasis.div_linearIndependent`, `IsPairwiseBasis.div_basis`,
   `IsPairwiseBasis.div_basis_apply`, `exists_isPairwiseBasis`, `BaseField`, `ExtField`, and
   `exists_isPairwiseBasis_extField`.
2. **Galois linear forms and Galois-separated edge families**:
   `galoisLinearForm`, `galoisLinearForm_def`, `IsGaloisSeparated`, `isGaloisSeparated_def`,
   `isGaloisSeparated_iff`, and automatic non-vanishing of `∑ j, x_j α_j` for `d ≥ 3`
   (`linearCombo_ne_zero_of_isGaloisSeparated`).
3. **Quantitative Galois-separated hypergraph existence via orbit-transversal averaging**:
   `exists_isGaloisSeparated_card_ge` and the prime-power threshold helper
   `two_mul_sub_two_le_pow_pred`.
4. **Unlabelled partite hypergraph embedding reduction**:
   `not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound`, reducing unlabelled
   `K^{(d)}_{s_1, …, s_d}`-freeness of `partiteHypergraph E` to a coordinate-general common
   neighborhood bound.

## Main declarations

- `Papers.arxiv_2101_00715.IsPairwiseBasis`, `isPairwiseBasis_def`, `isPairwiseBasis_iff`,
  `IsPairwiseBasis.ne_zero`, `IsPairwiseBasis.div_linearIndependent`,
  `IsPairwiseBasis.div_basis`, `IsPairwiseBasis.div_basis_apply`
- `Papers.arxiv_2101_00715.exists_isPairwiseBasis`, `BaseField`, `ExtField`,
  `exists_isPairwiseBasis_extField`
- `Papers.arxiv_2101_00715.galoisLinearForm`, `galoisLinearForm_def`,
  `IsGaloisSeparated`, `isGaloisSeparated_def`, `isGaloisSeparated_iff`,
  `linearCombo_ne_zero_of_isGaloisSeparated`
- `Papers.arxiv_2101_00715.exists_isGaloisSeparated_card_ge`,
  `two_mul_sub_two_le_pow_pred`
- `Papers.arxiv_2101_00715.not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound`

## Source correspondence

- `main.tex`:
  - Section 2.1 (lines 156–161): finite-field tower `𝔽_p ⊂ 𝔽_q ⊂ 𝔽_{q'}` (`BaseField`,
    `ExtField`) and `(d - 1)`-wise `𝔽_q`-basis selection (`IsPairwiseBasis`,
    `exists_isPairwiseBasis`, `exists_isPairwiseBasis_extField`).
  - Section 2.1, Lemma 2 and Equation `(3)` (lines 162–177): `galoisLinearForm`,
    `IsGaloisSeparated`, `linearCombo_ne_zero_of_isGaloisSeparated`,
    `exists_isGaloisSeparated_card_ge`, and `two_mul_sub_two_le_pow_pred`.
  - Sections 2.1–2.2 (lines 188–213 and 227–248, coordinate-permutation reduction for unlabelled
    `K_{s_1,…,s_d}^{(d)}` copies):
    `not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound`.
-/

public section

open Finset

namespace Papers.arxiv_2101_00715

/-! ### 1. Pairwise `(d - 1)`-Basis Families and Finite-Field Tower Instantiation -/

/-- A `d`-element family `α : Fin d → Fq'` in an `Fq`-algebra `Fq'` has the pairwise `(d - 1)`-basis
property over `Fq` if omitting any single coordinate `i : Fin d` yields a family that is both
`Fq`-linearly independent and spans `Fq'` over `Fq`. -/
def IsPairwiseBasis {d : ℕ} (Fq : Type*) {Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') : Prop :=
  ∀ i : Fin d,
    LinearIndependent Fq (fun j : {k : Fin d // k ≠ i} ↦ α j.1) ∧
      Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) = ⊤

/-- Definitional unfolding of `IsPairwiseBasis Fq α`. -/
lemma isPairwiseBasis_def {d : ℕ} (Fq : Type*) {Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] (α : Fin d → Fq') :
    IsPairwiseBasis Fq α =
      ∀ i : Fin d,
        LinearIndependent Fq (fun j : {k : Fin d // k ≠ i} ↦ α j.1) ∧
          Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) = ⊤ := by
  rfl

/-- Logical characterization of `IsPairwiseBasis Fq α`. -/
@[simp, grind =]
lemma isPairwiseBasis_iff {d : ℕ} (Fq : Type*) {Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] (α : Fin d → Fq') :
    IsPairwiseBasis Fq α ↔
      ∀ i : Fin d,
        LinearIndependent Fq (fun j : {k : Fin d // k ≠ i} ↦ α j.1) ∧
          Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) = ⊤ := by
  rfl

/-- For `d ≥ 2`, every entry of a family satisfying `IsPairwiseBasis Fq α` is nonzero. -/
lemma IsPairwiseBasis.ne_zero {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d) :
    α i ≠ 0 := by
  let i' : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : i ≠ i' := by
    intro h
    have hv : i.1 = i'.1 := congrArg Fin.val h
    by_cases hi0 : i.1 = 0
    · have hv' : i'.1 = 1 := by simp [i', hi0]
      omega
    · have hv' : i'.1 = 0 := by simp [i', hi0]
      omega
  exact (hα i').1.ne_zero ⟨i, hne⟩

/-- Dividing the `d - 1` entries `α j` (`j ≠ i`) by `α i` preserves `Fq`-linear independence. -/
lemma IsPairwiseBasis.div_linearIndependent {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*} [Field Fq]
    [Field Fq'] [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d) :
    LinearIndependent Fq (fun j : {k : Fin d // k ≠ i} ↦ α j.1 / α i) := by
  have hαi : α i ≠ 0 := hα.ne_zero hd i
  rw [linearIndependent_iff']
  intro s c hsum
  have hsum' : (∑ j ∈ s, c j • α j.1) * (α i)⁻¹ = 0 := by
    rw [Finset.sum_mul]
    simpa only [div_eq_mul_inv, Algebra.smul_def, mul_assoc] using hsum
  have hzero : ∑ j ∈ s, c j • α j.1 = 0 :=
    (mul_eq_zero.mp hsum').resolve_right (inv_ne_zero hαi)
  exact linearIndependent_iff'.mp (hα i).1 s c hzero

private lemma div_span_eq_top {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d) :
    Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1 / α i) = ⊤ := by
  have hαi : α i ≠ 0 := hα.ne_zero hd i
  rw [eq_top_iff]
  intro z _
  have hmem : z * α i ∈ Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) := by
    rw [(hα i).2]
    trivial
  have hdiv : (z * α i) / α i ∈
      Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1 / α i) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro y ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [add_div]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [smul_div_assoc]
      exact Submodule.smul_mem _ c hx
  rwa [mul_div_cancel_right₀ z hαi] at hdiv

/-- For `d ≥ 2`, the ratios `α j / α i` (`j ≠ i`) form an `Fq`-basis of `Fq'`. -/
noncomputable def IsPairwiseBasis.div_basis {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*} [Field Fq]
    [Field Fq'] [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d) :
    Module.Basis {k : Fin d // k ≠ i} Fq Fq' :=
  Module.Basis.mk (hα.div_linearIndependent hd i) (le_of_eq (div_span_eq_top hd hα i).symm)

/-- Coordinate evaluation of `IsPairwiseBasis.div_basis`. -/
@[simp, grind =]
lemma IsPairwiseBasis.div_basis_apply {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d)
    (j : {k : Fin d // k ≠ i}) :
    hα.div_basis hd i j = α j.1 / α i := by
  simp [IsPairwiseBasis.div_basis]

/-- Given any `(d - 1)`-element `Fq`-basis `b` of `Fq'` (`d ≥ 2`), adjoining the sum `∑ j, b j`
produces a `d`-element family `α : Fin d → Fq'` satisfying `IsPairwiseBasis Fq α`. -/
theorem exists_isPairwiseBasis {d : ℕ} (hd : 2 ≤ d) (Fq Fq' : Type*) [Field Fq] [Field Fq']
    [Algebra Fq Fq'] (b : Module.Basis (Fin (d - 1)) Fq Fq') :
    ∃ α : Fin d → Fq', IsPairwiseBasis Fq α := by
  let α : Fin d → Fq' := fun k ↦ if hk : k.1 < d - 1 then b ⟨k.1, hk⟩ else ∑ j : Fin (d - 1), b j
  refine ⟨α, fun i ↦ ?_⟩
  by_cases hi : i.1 < d - 1
  · let m : Fin (d - 1) := ⟨i.1, hi⟩
    let last : {k : Fin d // k ≠ i} :=
      ⟨⟨d - 1, by omega⟩, fun h ↦ by
        have hv : d - 1 = i.1 := congrArg Fin.val h
        omega⟩
    let liftIdx : ∀ r : Fin (d - 1), r ≠ m → {k : Fin d // k ≠ i} := fun r hr ↦
      ⟨⟨r.1, by omega⟩, fun h ↦ by
        have hv : r.1 = i.1 := congrArg Fin.val h
        exact hr (Fin.ext hv)⟩
    have hα_last : α last.1 = ∑ r : Fin (d - 1), b r := by
      simp [α, last]
    have hα_lift : ∀ (r : Fin (d - 1)) (hr : r ≠ m), α (liftIdx r hr).1 = b r := by
      intro r hr
      simp [α, liftIdx, r.2]
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      let c' : Fin (d - 1) → Fq := fun r ↦
        if hr : r = m then c last else c last + c (liftIdx r hr)
      have hsum_eq : ∑ r : Fin (d - 1), c' r • b r =
          ∑ j : {k : Fin d // k ≠ i}, c j • α j.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have hc'm : c' m = c last := by simp [c']
        rw [hc'm, hα_last, Finset.smul_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_assoc]
        congr 1
        have hbij :
            ∑ r ∈ Finset.univ.erase m,
              (if hr : r = m then (0 : Fq') else c (liftIdx r hr) • b r) =
            ∑ j ∈ Finset.univ.erase last, c j • α j.1 := by
          refine Finset.sum_nbij'
            (fun r ↦ if hr : r = m then last else liftIdx r hr)
            (fun j ↦ if hj : j.1.1 < d - 1 then ⟨j.1.1, hj⟩ else m)
            ?_ ?_ ?_ ?_ ?_
          · intro r hr
            have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
            simp only [hrm, ↓reduceDIte]
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hEq
            have hv : r.1 = d - 1 := congrArg (fun x : {k : Fin d // k ≠ i} ↦ x.1.1) hEq
            omega
          · intro j hj
            have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
            have hjlt : j.1.1 < d - 1 := by
              have hne : j.1.1 ≠ d - 1 := fun hv ↦ hjl (Subtype.ext (Fin.ext hv))
              omega
            simp only [hjlt, ↓reduceDIte]
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hEq
            have hv : j.1.1 = i.1 := congrArg (@Fin.val (d - 1)) hEq
            exact j.2 (Fin.ext hv)
          · intro r hr
            have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
            simp only [hrm, ↓reduceDIte, liftIdx, r.2, Fin.eta]
          · intro j hj
            have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
            have hjlt : j.1.1 < d - 1 := by
              have hne : j.1.1 ≠ d - 1 := fun hv ↦ hjl (Subtype.ext (Fin.ext hv))
              omega
            have hrm : (⟨j.1.1, hjlt⟩ : Fin (d - 1)) ≠ m := fun hEq ↦ by
              have hv : j.1.1 = i.1 := congrArg (@Fin.val (d - 1)) hEq
              exact j.2 (Fin.ext hv)
            simp only [hjlt, ↓reduceDIte, hrm, liftIdx]
          · intro r hr
            have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
            simp only [hrm, ↓reduceDIte, hα_lift r hrm]
        rw [← hbij, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
        simp only [c', hrm, ↓reduceDIte, add_smul]
      have hc'0 : ∀ r, c' r = 0 :=
        Fintype.linearIndependent_iff.mp b.linearIndependent c' (hsum_eq.trans hc)
      have hlast0 : c last = 0 := by simpa [c'] using hc'0 m
      intro j
      by_cases hjl : j = last
      · exact hjl ▸ hlast0
      · have hjlt : j.1.1 < d - 1 := by
          have hne : j.1.1 ≠ d - 1 := fun hv ↦ hjl (Subtype.ext (Fin.ext hv))
          omega
        let r : Fin (d - 1) := ⟨j.1.1, hjlt⟩
        have hrm : r ≠ m := fun hEq ↦ by
          have hv : j.1.1 = i.1 := congrArg (@Fin.val (d - 1)) hEq
          exact j.2 (Fin.ext hv)
        have hj_eq : liftIdx r hrm = j := Subtype.ext (Fin.ext rfl)
        have hcr := hc'0 r
        simp only [c', hrm, ↓reduceDIte, hlast0, zero_add, hj_eq] at hcr
        exact hcr
    · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro y ⟨r, rfl⟩
      by_cases hrm : r = m
      · subst hrm
        have hlast_mem : ∑ s : Fin (d - 1), b s ∈
            Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) := by
          rw [← hα_last]
          exact Submodule.subset_span ⟨last, rfl⟩
        have herase_mem : ∑ s ∈ Finset.univ.erase m, b s ∈
            Submodule.span Fq (Set.range fun j : {k : Fin d // k ≠ i} ↦ α j.1) := by
          refine Submodule.sum_mem _ fun s hs ↦ ?_
          have hsm : s ≠ m := (Finset.mem_erase.mp hs).1
          rw [← hα_lift s hsm]
          exact Submodule.subset_span ⟨liftIdx s hsm, rfl⟩
        have hbm : b m = (∑ s : Fin (d - 1), b s) - ∑ s ∈ Finset.univ.erase m, b s := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_sub_cancel_right]
        rw [hbm]
        exact Submodule.sub_mem _ hlast_mem herase_mem
      · rw [← hα_lift r hrm]
        exact Submodule.subset_span ⟨liftIdx r hrm, rfl⟩
  · have hi_eq : i.1 = d - 1 := by omega
    let e : {k : Fin d // k ≠ i} ≃ Fin (d - 1) :=
      { toFun := fun j ↦ ⟨j.1.1, by
          have hne : j.1.1 ≠ d - 1 := fun hv ↦ j.2 (Fin.ext (hv.trans hi_eq.symm))
          omega⟩
        invFun := fun r ↦ ⟨⟨r.1, by omega⟩, fun h ↦ by
          have hv : r.1 = i.1 := congrArg Fin.val h
          omega⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun r ↦ Fin.ext rfl }
    have hfun : (fun j : {k : Fin d // k ≠ i} ↦ α j.1) = ⇑(b.reindex e.symm) := by
      funext j
      have hjlt : j.1.1 < d - 1 := (e j).2
      simp [α, hjlt, Module.Basis.reindex_apply, e]
    rw [hfun]
    exact ⟨(b.reindex e.symm).linearIndependent, (b.reindex e.symm).span_eq⟩

/-- The base finite field `𝔽_{p^r}` of characteristic `p`. -/
noncomputable abbrev BaseField (p r : ℕ) [Fact p.Prime] : Type := GaloisField p r

/-- The degree-`(d - 1)` finite field extension `𝔽_{q^{d-1}}` over `BaseField p r`. -/
noncomputable abbrev ExtField (p r d : ℕ) [Fact p.Prime] : Type :=
  FiniteField.Extension (BaseField p r) p (d - 1)

/-- In the finite-field tower `BaseField p r ⊂ ExtField p r d` (`r ≥ 1`, `d ≥ 2`), there exists a
`d`-element family `α : Fin d → ExtField p r d` satisfying `IsPairwiseBasis (BaseField p r) α`. -/
theorem exists_isPairwiseBasis_extField (p r d : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (hd : 2 ≤ d) :
    let _ : NeZero (d - 1) := ⟨by omega⟩
    ∃ α : Fin d → ExtField p r d, IsPairwiseBasis (BaseField p r) α := by
  let _ : NeZero (d - 1) := ⟨by omega⟩
  have hr_ne : r ≠ 0 := by omega
  have hfin_base : Module.finrank (ZMod p) (BaseField p r) = r := GaloisField.finrank p hr_ne
  have htower :
      Module.finrank (ZMod p) (BaseField p r) *
          Module.finrank (BaseField p r) (ExtField p r d) =
        Module.finrank (ZMod p) (ExtField p r d) :=
    Module.finrank_mul_finrank (ZMod p) (BaseField p r) (ExtField p r d)
  rw [FiniteField.finrank_zmod_extension (BaseField p r) p (d - 1), hfin_base] at htower
  have hfin_ext : Module.finrank (BaseField p r) (ExtField p r d) = d - 1 :=
    Nat.eq_of_mul_eq_mul_left hr htower
  let b : Module.Basis (Fin (d - 1)) (BaseField p r) (ExtField p r d) :=
    (Module.finBasis (BaseField p r) (ExtField p r d)).reindex (finCongr hfin_ext)
  exact exists_isPairwiseBasis hd (BaseField p r) (ExtField p r d) b

/-! ### 2. Galois Linear Forms and Galois-Separated Families -/

/-- The `i`-th projectivized `Fq`-linear form `∑_{j ≠ i} (α_j / α_i) x_j` in `Fq'`. -/
def galoisLinearForm {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') (i : Fin d) (x : Fin d → Fq) : Fq' :=
  ∑ j ∈ Finset.univ.erase i, (α j / α i) * algebraMap Fq Fq' (x j)

/-- Definitional unfolding of `galoisLinearForm α i x`. -/
lemma galoisLinearForm_def {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') (i : Fin d) (x : Fin d → Fq) :
    galoisLinearForm α i x =
      ∑ j ∈ Finset.univ.erase i, (α j / α i) * algebraMap Fq Fq' (x j) := by
  rfl

/-- A finite family `ℱ : Finset (Fin d → Fq)` is Galois-separated with respect to `α` if for every
coordinate `i : Fin d`, every nontrivial automorphism `g ∈ Gal(Fq'/Fq)` (`g ≠ 1`), and every pair
of edges `x, y ∈ ℱ`, `galoisLinearForm α i x ≠ g (galoisLinearForm α i y)`. -/
def IsGaloisSeparated {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) : Prop :=
  ∀ (i : Fin d) (g : Gal(Fq'/Fq)), g ≠ 1 →
    ∀ x ∈ ℱ, ∀ y ∈ ℱ, galoisLinearForm α i x ≠ g (galoisLinearForm α i y)

/-- Definitional unfolding of `IsGaloisSeparated α ℱ`. -/
lemma isGaloisSeparated_def {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    IsGaloisSeparated α ℱ =
      ∀ (i : Fin d) (g : Gal(Fq'/Fq)), g ≠ 1 →
        ∀ x ∈ ℱ, ∀ y ∈ ℱ, galoisLinearForm α i x ≠ g (galoisLinearForm α i y) := by
  rfl

/-- Logical characterization of `IsGaloisSeparated α ℱ`. -/
@[simp, grind =]
lemma isGaloisSeparated_iff {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    IsGaloisSeparated α ℱ ↔
      ∀ (i : Fin d) (g : Gal(Fq'/Fq)), g ≠ 1 →
        ∀ x ∈ ℱ, ∀ y ∈ ℱ, galoisLinearForm α i x ≠ g (galoisLinearForm α i y) := by
  rfl

private lemma card_subtype_ne_fin {d : ℕ} (i : Fin d) :
    Fintype.card {k : Fin d // k ≠ i} = d - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma finrank_and_natCard_gal_of_isPairwiseBasis {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Field Fq'] [Algebra Fq Fq'] [IsGalois Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) :
    Module.finrank Fq Fq' = d - 1 ∧ Nat.card Gal(Fq'/Fq) = d - 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let b₀ := hα.div_basis hd i₀
  have : Module.Finite Fq Fq' := Module.Finite.of_basis b₀
  have hfin : Module.finrank Fq Fq' = d - 1 := by
    rw [Module.finrank_eq_card_basis b₀, card_subtype_ne_fin i₀]
  have hgal : Nat.card Gal(Fq'/Fq) = d - 1 := by
    rw [IsGalois.card_aut_eq_finrank Fq Fq', hfin]
  exact ⟨hfin, hgal⟩

/-- When `d ≥ 3` and `ℱ` is Galois-separated with respect to a pairwise `(d - 1)`-basis `α`, every
edge `x ∈ ℱ` automatically has nonzero `Fq'`-linear combination `∑ j, x_j α_j ≠ 0`. -/
theorem linearCombo_ne_zero_of_isGaloisSeparated {d : ℕ} (hd : 3 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Field Fq'] [Algebra Fq Fq'] [IsGalois Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) {ℱ : Finset (Fin d → Fq)}
    (hℱ : IsGaloisSeparated α ℱ) {x : Fin d → Fq} (hx : x ∈ ℱ) :
    ∑ j : Fin d, algebraMap Fq Fq' (x j) * α j ≠ 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis (by omega) i₀)
  have hgal_fin : Finite Gal(Fq'/Fq) := Finite.of_fintype Gal(Fq'/Fq)
  let _ : Fintype Gal(Fq'/Fq) := Fintype.ofFinite Gal(Fq'/Fq)
  have hcard_gal : Fintype.card Gal(Fq'/Fq) = d - 1 := by
    rw [Fintype.card_eq_nat_card,
      (finrank_and_natCard_gal_of_isPairwiseBasis (by omega) hα).2]
  have hone_lt : 1 < Fintype.card Gal(Fq'/Fq) := by omega
  obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card hone_lt (1 : Gal(Fq'/Fq))
  intro hzero
  have hα0 : α i₀ ≠ 0 := hα.ne_zero (by omega) i₀
  have hsplit : algebraMap Fq Fq' (x i₀) * α i₀ +
      ∑ j ∈ Finset.univ.erase i₀, algebraMap Fq Fq' (x j) * α j = 0 := by
    rw [Finset.add_sum_erase _ (fun j ↦ algebraMap Fq Fq' (x j) * α j) (Finset.mem_univ i₀)]
    exact hzero
  have hL : galoisLinearForm α i₀ x = -algebraMap Fq Fq' (x i₀) := by
    rw [galoisLinearForm_def]
    have hrew : ∑ j ∈ Finset.univ.erase i₀, (α j / α i₀) * algebraMap Fq Fq' (x j) =
        (∑ j ∈ Finset.univ.erase i₀, algebraMap Fq Fq' (x j) * α j) * (α i₀)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    rw [hrew, eq_neg_of_add_eq_zero_right hsplit, neg_mul, mul_inv_cancel_right₀ hα0]
  have hfix : g (galoisLinearForm α i₀ x) = galoisLinearForm α i₀ x := by
    rw [hL, map_neg, g.commutes]
  exact hℱ i₀ g hg x hx x hx hfix.symm

/-! ### 3. Quantitative Galois-Separated Hypergraph Existence via Orbit Transversals -/

private lemma card_fixedFinset_le {d : ℕ} (hd : 3 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Fintype Fq] [Field Fq'] [Fintype Fq'] [DecidableEq Fq']
    [Algebra Fq Fq'] [IsGalois Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α)
    {g : Gal(Fq'/Fq)} (hg : g ≠ 1) :
    #(Finset.univ.filter fun z : Fq' ↦ g z = z) ≤ (Fintype.card Fq) ^ (d - 2) := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis (by omega) i₀)
  have hfin : Module.finrank Fq Fq' = d - 1 :=
    (finrank_and_natCard_gal_of_isPairwiseBasis (by omega) hα).1
  let W : Submodule Fq Fq' := LinearMap.ker (g.toLinearMap - LinearMap.id)
  let _ : Fintype W := Fintype.ofFinite W
  have hW_ne : W ≠ ⊤ := by
    intro htop
    apply hg
    ext z
    have hz : z ∈ W := htop ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
  have hW_rank : Module.finrank Fq W ≤ d - 2 := by
    have hlt : Module.finrank Fq W < Module.finrank Fq Fq' :=
      Submodule.finrank_lt hW_ne
    omega
  have hcard_W : Fintype.card W ≤ (Fintype.card Fq) ^ (d - 2) := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := W)]
    exact Nat.pow_le_pow_right Fintype.card_pos hW_rank
  have hmemW : ∀ z : Fq', z ∈ W ↔ g z = z := fun z ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
      sub_eq_zero]
  have heq_card : #(Finset.univ.filter fun z : Fq' ↦ g z = z) = Fintype.card W := by
    rw [← Finset.card_univ (α := W)]
    refine Finset.card_nbij'
      (fun z ↦ if hz : g z = z then ⟨z, (hmemW z).mpr hz⟩ else 0)
      (fun w ↦ w.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemW w.1).mp w.2⟩
    · intro z hz
      have hgz : g z = z := (Finset.mem_filter.mp hz).2
      simp [hgz]
    · intro w _
      have hw : g w.1 = w.1 := (hmemW w.1).mp w.2
      exact Subtype.ext (by simp [hw])
  exact heq_card ▸ hcard_W

private lemma coord_linearForm_bijective {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Finite Fq] [Field Fq'] [Algebra Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d) :
    Function.Bijective (fun x : Fin d → Fq ↦ (x i, galoisLinearForm α i x)) := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis hd i)
  have : Finite Fq' := Module.finite_of_finite Fq
  let _ : Fintype Fq' := Fintype.ofFinite Fq'
  have hcard_Fq' : Fintype.card Fq' = (Fintype.card Fq) ^ (d - 1) := by
    rw [Module.card_fintype (hα.div_basis hd i), card_subtype_ne_fin i]
  have hcard_eq : Fintype.card (Fin d → Fq) = Fintype.card (Fq × Fq') := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_prod, hcard_Fq',
      ← pow_succ', show d - 1 + 1 = d by omega]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy ↦ ?_, hcard_eq⟩
  have hxi : x i = y i := congrArg Prod.fst hxy
  have hL : galoisLinearForm α i x = galoisLinearForm α i y := congrArg Prod.snd hxy
  let altIdx : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have halt_ne : altIdx ≠ i := by
    intro h
    have hv : altIdx.1 = i.1 := congrArg Fin.val h
    by_cases hi0 : i.1 = 0
    · have hv' : altIdx.1 = 1 := by simp [altIdx, hi0]
      omega
    · have hv' : altIdx.1 = 0 := by simp [altIdx, hi0]
      omega
  have hsum_sub : ∀ z : Fin d → Fq,
      galoisLinearForm α i z = ∑ j : {k : Fin d // k ≠ i}, z j.1 • (α j.1 / α i) := by
    intro z
    rw [galoisLinearForm_def]
    symm
    refine Finset.sum_nbij' (fun j ↦ j.1)
      (fun k ↦ if hk : k = i then ⟨altIdx, halt_ne⟩ else ⟨k, hk⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Subtype.ext (by simp [j.2])
    · intro k hk; simp [(Finset.mem_erase.mp hk).1]
    · intro j _; rw [Algebra.smul_def, mul_comm]
  rw [hsum_sub x, hsum_sub y] at hL
  have hdiff : ∑ j : {k : Fin d // k ≠ i}, (x j.1 - y j.1) • (α j.1 / α i) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hL, sub_self]
  have hj_eq : ∀ j : {k : Fin d // k ≠ i}, x j.1 - y j.1 = 0 :=
    Fintype.linearIndependent_iff.mp (hα.div_linearIndependent hd i) _ hdiff
  funext k
  by_cases hk : k = i
  · exact hk ▸ hxi
  · exact sub_eq_zero.mp (hj_eq ⟨k, hk⟩)

private lemma card_filter_galoisLinearForm_mem {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Fintype Fq] [Field Fq'] [DecidableEq Fq']
    [Algebra Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) (i : Fin d)
    (S : Finset Fq') :
    #(Finset.univ.filter fun x : Fin d → Fq ↦ galoisLinearForm α i x ∈ S) =
      Fintype.card Fq * #S := by
  classical
  let e : (Fin d → Fq) ≃ Fq × Fq' :=
    Equiv.ofBijective _ (coord_linearForm_bijective hd hα i)
  have hcard_prod : #((Finset.univ : Finset Fq) ×ˢ S) = Fintype.card Fq * #S := by
    rw [Finset.card_product, Finset.card_univ]
  rw [← hcard_prod]
  refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpeq : e (e.symm p) = p := e.apply_symm_apply p
    have hsnd : galoisLinearForm α i (e.symm p) = p.2 := congrArg Prod.snd hpeq
    rw [hsnd]
    exact (Finset.mem_product.mp hp).2
  · intro x _; exact e.symm_apply_apply x
  · intro p _; exact e.apply_symm_apply p

private lemma card_fiber_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (i₀ : ι) (w₀ : β i₀) (m : ℕ) (hm : Fintype.card (β i₀) = m) :
    #(Finset.univ.filter fun τ : (i : ι) → β i ↦ τ i₀ = w₀) * m =
      Fintype.card ((i : ι) → β i) := by
  let e := Equiv.piSplitAt i₀ β
  have hcard_pi : Fintype.card ((i : ι) → β i) = m * Fintype.card ((j : {j // j ≠ i₀}) → β j) := by
    rw [Fintype.card_congr e, Fintype.card_prod, hm]
  have hcard_fib : #(Finset.univ.filter fun τ : (i : ι) → β i ↦ τ i₀ = w₀) =
      Fintype.card ((j : {j // j ≠ i₀}) → β j) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij' (fun τ ↦ (e τ).2) (fun f ↦ e.symm (w₀, f)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (e (e.symm (w₀, f))).1 = w₀
      rw [e.apply_symm_apply]
    · intro τ hτ
      dsimp only
      have h1 : (e τ).1 = w₀ := (Finset.mem_filter.mp hτ).2
      have hpair : (w₀, (e τ).2) = e τ := Prod.ext h1.symm rfl
      rw [hpair, e.symm_apply_apply]
    · intro f _
      dsimp only
      rw [e.apply_symm_apply]
  rw [hcard_fib, hcard_pi, mul_comm]

private lemma exists_isGaloisSeparated_card_ge_two {Fq Fq' : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field Fq'] [Algebra Fq Fq']
    [IsGalois Fq Fq'] {α : Fin 2 → Fq'} (hα : IsPairwiseBasis Fq α) :
    ∃ ℱ : Finset (Fin 2 → Fq),
      IsGaloisSeparated α ℱ ∧
        (∀ x ∈ ℱ, ∑ j : Fin 2, algebraMap Fq Fq' (x j) * α j ≠ 0) ∧
        ((Fintype.card Fq : ℝ) ^ 2) / (2 * ((2 - 1 : ℕ) : ℝ) ^ 2) ≤
          (#(TauCeti.UniformHypergraph.partiteHypergraph ℱ).edges : ℝ) := by
  classical
  have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis (le_refl 2) 0)
  have hgal_fin : Finite Gal(Fq'/Fq) := Finite.of_fintype Gal(Fq'/Fq)
  let _ : Fintype Gal(Fq'/Fq) := Fintype.ofFinite Gal(Fq'/Fq)
  have hcard_gal : Fintype.card Gal(Fq'/Fq) = 1 := by
    rw [Fintype.card_eq_nat_card,
      (finrank_and_natCard_gal_of_isPairwiseBasis (le_refl 2) hα).2]
  have hsub : Subsingleton Gal(Fq'/Fq) := Fintype.card_le_one_iff_subsingleton.mp hcard_gal.le
  let ℱ : Finset (Fin 2 → Fq) :=
    Finset.univ.filter fun x : Fin 2 → Fq ↦ ∑ j : Fin 2, algebraMap Fq Fq' (x j) * α j ≠ 0
  let Bad : Finset (Fin 2 → Fq) :=
    Finset.univ.filter fun x : Fin 2 → Fq ↦ ∑ j : Fin 2, algebraMap Fq Fq' (x j) * α j = 0
  have hpart : #ℱ + #Bad = (Fintype.card Fq) ^ 2 := by
    have hdisj : Disjoint ℱ Bad := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hunion : ℱ ∪ Bad = Finset.univ := by
      ext x
      simp only [ℱ, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq _ _
    have hsum : #(ℱ ∪ Bad) = #ℱ + #Bad := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_pi] at hsum
    simpa using hsum.symm
  have hBad_inj : Set.InjOn (fun x : Fin 2 → Fq ↦ x 0) Bad := by
    intro x hx y hy h0
    have h0' : x 0 = y 0 := h0
    have hx0 : algebraMap Fq Fq' (x 0) * α 0 + algebraMap Fq Fq' (x 1) * α 1 = 0 := by
      simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hx).2
    have hy0 : algebraMap Fq Fq' (y 0) * α 0 + algebraMap Fq Fq' (y 1) * α 1 = 0 := by
      simpa [Fin.sum_univ_two] using (Finset.mem_filter.mp hy).2
    have hsub_eq : (algebraMap Fq Fq' (x 1) - algebraMap Fq Fq' (y 1)) * α 1 = 0 := by
      rw [h0'] at hx0
      linear_combination hx0 - hy0
    have hα1 : α 1 ≠ 0 := hα.ne_zero (le_refl 2) 1
    have hmap_eq : algebraMap Fq Fq' (x 1) = algebraMap Fq Fq' (y 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub_eq).resolve_right hα1)
    have h1 : x 1 = y 1 := (algebraMap Fq Fq').injective hmap_eq
    funext k
    fin_cases k
    · exact h0'
    · exact h1
  have hBad_le : #Bad ≤ Fintype.card Fq := by
    rw [← Finset.card_image_of_injOn hBad_inj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hnat_ineq : (Fintype.card Fq) ^ 2 ≤ 2 * #ℱ := by
    nlinarith
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro _ g hg
    exact False.elim (hg (Subsingleton.elim g 1))
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · rw [TauCeti.UniformHypergraph.card_edges_partiteHypergraph]
    have hreal : ((Fintype.card Fq : ℝ) ^ 2) ≤ 2 * (#ℱ : ℝ) := by
      exact_mod_cast hnat_ineq
    norm_num
    linarith

/-- For any finite Galois extension `Fq ⊂ Fq'` equipped with a pairwise `(d - 1)`-basis `α`
(`d ≥ 2`) satisfying `2 d (d - 2) ≤ |Fq|`, there exists a Galois-separated edge family
`ℱ ⊆ Fq^d` whose linear combinations `∑ j, x_j α_j` never vanish and whose associated `d`-partite
hypergraph has at least `|Fq|^d / (2 (d - 1)^d)` hyperedges. -/
theorem exists_isGaloisSeparated_card_ge {d : ℕ} (hd : 2 ≤ d) {Fq Fq' : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field Fq'] [Algebra Fq Fq']
    [IsGalois Fq Fq'] {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α)
    (hq : 2 * d * (d - 2) ≤ Fintype.card Fq) :
    ∃ ℱ : Finset (Fin d → Fq),
      IsGaloisSeparated α ℱ ∧
        (∀ x ∈ ℱ, ∑ j : Fin d, algebraMap Fq Fq' (x j) * α j ≠ 0) ∧
        ((Fintype.card Fq : ℝ) ^ d) / (2 * ((d - 1 : ℕ) : ℝ) ^ d) ≤
          (#(TauCeti.UniformHypergraph.partiteHypergraph ℱ).edges : ℝ) := by
  by_cases hd2 : d = 2
  · subst hd2
    exact exists_isGaloisSeparated_card_ge_two hα
  · classical
    have hd3 : 3 ≤ d := by omega
    let i₀ : Fin d := ⟨0, by omega⟩
    have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis hd i₀)
    have : Finite Fq' := Module.finite_of_finite Fq
    let _ : Fintype Fq' := Fintype.ofFinite Fq'
    let q := Fintype.card Fq
    let G := Gal(Fq'/Fq)
    have hcard_G : Fintype.card G = d - 1 := by
      rw [Fintype.card_eq_nat_card,
        (finrank_and_natCard_gal_of_isPairwiseBasis hd hα).2]
    let fixedFinset (g : G) : Finset Fq' := Finset.univ.filter fun z : Fq' ↦ g z = z
    let SG : Finset Fq' := (Finset.univ.erase (1 : G)).biUnion fixedFinset
    have hSG_le : #SG ≤ (d - 2) * q ^ (d - 2) := by
      have h1 : #SG ≤ ∑ g ∈ Finset.univ.erase (1 : G), #(fixedFinset g) :=
        Finset.card_biUnion_le
      have h2 : ∑ g ∈ Finset.univ.erase (1 : G), #(fixedFinset g) ≤
          ∑ _g ∈ Finset.univ.erase (1 : G), q ^ (d - 2) :=
        Finset.sum_le_sum fun g hg ↦
          card_fixedFinset_le hd3 hα (Finset.mem_erase.mp hg).1
      have hcard_er : #(Finset.univ.erase (1 : G)) = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_G]
        omega
      simpa [hcard_er] using h1.trans h2
    let Good : Finset (Fin d → Fq) :=
      Finset.univ.filter fun x : Fin d → Fq ↦ ∀ i : Fin d, galoisLinearForm α i x ∉ SG
    have hGood_ge : q ^ d ≤ 2 * #Good := by
      let Bad_i (i : Fin d) : Finset (Fin d → Fq) :=
        Finset.univ.filter fun x : Fin d → Fq ↦ galoisLinearForm α i x ∈ SG
      have hcov : (Finset.univ : Finset (Fin d → Fq)) ⊆ Good ∪ Finset.univ.biUnion Bad_i := by
        intro x _
        by_cases hx : ∀ i : Fin d, galoisLinearForm α i x ∉ SG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        · push Not at hx
          rcases hx with ⟨i, hi⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      have huniv_card : #(Finset.univ : Finset (Fin d → Fq)) = q ^ d := by
        simp [q, Fintype.card_pi]
      have hBad_le : ∀ i : Fin d, #(Bad_i i) ≤ (d - 2) * q ^ (d - 1) := fun i ↦ by
        rw [card_filter_galoisLinearForm_mem hd hα i SG]
        calc q * #SG ≤ q * ((d - 2) * q ^ (d - 2)) := Nat.mul_le_mul_left q hSG_le
          _ = (d - 2) * (q * q ^ (d - 2)) := by ring
          _ = (d - 2) * q ^ (d - 1) := by
            rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
      have hunion : q ^ d ≤ #Good + d * ((d - 2) * q ^ (d - 1)) := by
        calc q ^ d = #(Finset.univ : Finset (Fin d → Fq)) := huniv_card.symm
          _ ≤ #(Good ∪ Finset.univ.biUnion Bad_i) := Finset.card_le_card hcov
          _ ≤ #Good + #(Finset.univ.biUnion Bad_i) := Finset.card_union_le _ _
          _ ≤ #Good + ∑ i : Fin d, #(Bad_i i) :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ #Good + ∑ _i : Fin d, (d - 2) * q ^ (d - 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hBad_le i) _
          _ = #Good + d * ((d - 2) * q ^ (d - 1)) := by simp
      have hpenalty : 2 * (d * ((d - 2) * q ^ (d - 1))) ≤ q ^ d := by
        calc 2 * (d * ((d - 2) * q ^ (d - 1)))
            = (2 * d * (d - 2)) * q ^ (d - 1) := by ring
          _ ≤ q * q ^ (d - 1) := Nat.mul_le_mul_right _ hq
          _ = q ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
      omega
    let U : Finset Fq' := Finset.univ \ SG
    have hmem_U : ∀ {z : Fq'}, z ∈ U ↔ z ∉ SG := fun {z} ↦ by simp [U]
    let orb (z : Fq') : Finset Fq' := Finset.univ.image fun g : G ↦ g z
    have hmem_orb_self : ∀ z : Fq', z ∈ orb z := fun z ↦
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, AlgEquiv.one_apply z⟩
    have horb_apply : ∀ (g : G) (z : Fq'), orb (g z) = orb z := fun g z ↦ by
      ext w
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h * g, rfl⟩
      · rintro ⟨h, rfl⟩
        refine ⟨h * g⁻¹, ?_⟩
        calc (h * g⁻¹) (g z) = ((h * g⁻¹) * g) z := rfl
          _ = h z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    have horb_card : ∀ {z : Fq'}, z ∈ U → #(orb z) = d - 1 := fun {z} hz ↦ by
      have hinj : Function.Injective fun g : G ↦ g z := by
        intro g₁ g₂ h12
        have h12' : g₁ z = g₂ z := h12
        by_contra hne
        have hmul_ne : g₂⁻¹ * g₁ ≠ 1 := by
          intro heq
          apply hne
          calc g₁ = g₂ * (g₂⁻¹ * g₁) := by group
            _ = g₂ * 1 := by rw [heq]
            _ = g₂ := mul_one g₂
        have hfix : (g₂⁻¹ * g₁) z = z := by
          calc (g₂⁻¹ * g₁) z = g₂⁻¹ (g₁ z) := rfl
            _ = g₂⁻¹ (g₂ z) := by rw [h12']
            _ = (g₂⁻¹ * g₂) z := rfl
            _ = z := by rw [inv_mul_cancel, AlgEquiv.one_apply]
        have hzSG : z ∈ SG := Finset.mem_biUnion.mpr
          ⟨g₂⁻¹ * g₁, Finset.mem_erase.mpr ⟨hmul_ne, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩⟩
        exact (hmem_U.mp hz) hzSG
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_G]
    let Orbits : Finset (Finset Fq') := U.image orb
    have horb_card_mem : ∀ O : Orbits, Fintype.card O.1 = d - 1 := by
      rintro ⟨O, hO⟩
      rcases Finset.mem_image.mp hO with ⟨z, hz, rfl⟩
      rw [Fintype.card_coe]
      exact horb_card hz
    let Transv := (O : Orbits) → O.1
    have hGood_mem_U : ∀ {x : Fin d → Fq}, x ∈ Good → ∀ i : Fin d,
        galoisLinearForm α i x ∈ U := fun hx i ↦
      hmem_U.mpr ((Finset.mem_filter.mp hx).2 i)
    let orbSub (x : Fin d → Fq) (hx : x ∈ Good) (i : Fin d) : Orbits :=
      ⟨orb (galoisLinearForm α i x), Finset.mem_image_of_mem orb (hGood_mem_U hx i)⟩
    let fam (T : Fin d → Transv) : Finset (Fin d → Fq) :=
      Good.filter fun x ↦ ∀ hx : x ∈ Good, ∀ i : Fin d,
        (T i (orbSub x hx i)).1 = galoisLinearForm α i x
    have hfam_sep : ∀ T : Fin d → Transv, IsGaloisSeparated α (fam T) := by
      intro T i g hg x hx y hy heq
      have hxG : x ∈ Good := (Finset.mem_filter.mp hx).1
      have hyG : y ∈ Good := (Finset.mem_filter.mp hy).1
      have hxT : (T i (orbSub x hxG i)).1 = galoisLinearForm α i x :=
        (Finset.mem_filter.mp hx).2 hxG i
      have hyT : (T i (orbSub y hyG i)).1 = galoisLinearForm α i y :=
        (Finset.mem_filter.mp hy).2 hyG i
      have horb_eq : orbSub x hxG i = orbSub y hyG i := by
        apply Subtype.ext
        change orb (galoisLinearForm α i x) = orb (galoisLinearForm α i y)
        rw [heq, horb_apply]
      have huv : galoisLinearForm α i x = galoisLinearForm α i y := by
        rw [← hxT, ← hyT, horb_eq]
      have hfix : g (galoisLinearForm α i y) = galoisLinearForm α i y :=
        heq.symm.trans huv
      have hySG : galoisLinearForm α i y ∈ SG := Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩⟩
      exact (Finset.mem_filter.mp hyG).2 i hySG
    have hfiber : ∀ (x : Fin d → Fq) (hx : x ∈ Good),
        #(Finset.univ.filter fun T : Fin d → Transv ↦
          ∀ i : Fin d, (T i (orbSub x hx i)).1 = galoisLinearForm α i x) * (d - 1) ^ d =
          Fintype.card (Fin d → Transv) := by
      intro x hx
      let w (i : Fin d) : (orbSub x hx i).1 :=
        ⟨galoisLinearForm α i x, hmem_orb_self _⟩
      let S_i (i : Fin d) : Finset Transv :=
        Finset.univ.filter fun τ : Transv ↦ τ (orbSub x hx i) = w i
      have hfilter_eq :
          (Finset.univ.filter fun T : Fin d → Transv ↦
            ∀ i : Fin d, (T i (orbSub x hx i)).1 = galoisLinearForm α i x) =
          Fintype.piFinset S_i := by
        ext T
        simp [S_i, Fintype.mem_piFinset, w, Subtype.ext_iff]
      rw [hfilter_eq, Fintype.card_piFinset]
      have hpow : (d - 1) ^ d = ∏ _i : Fin d, (d - 1) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      have hprod : (∏ i : Fin d, #(S_i i) * (d - 1)) = ∏ _i : Fin d, Fintype.card Transv := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact card_fiber_pi_eval (β := fun O : Orbits ↦ O.1) (orbSub x hx i) (w i) (d - 1)
          (horb_card_mem (orbSub x hx i))
      rw [hprod]
      simp [Fintype.card_pi]
    have hdouble :
        (∑ T : Fin d → Transv, #(fam T) * (d - 1) ^ d) =
          ∑ _T : Fin d → Transv, #Good := by
      rw [← Finset.sum_mul]
      have hsum_comm : (∑ T : Fin d → Transv, #(fam T)) =
          ∑ x ∈ Good.attach,
            #(Finset.univ.filter fun T : Fin d → Transv ↦
              ∀ i : Fin d, (T i (orbSub x.1 x.2 i)).1 = galoisLinearForm α i x.1) := by
        have hlhs : ∀ T : Fin d → Transv,
            #(fam T) = ∑ x ∈ Good.attach,
              if ∀ i : Fin d, (T i (orbSub x.1 x.2 i)).1 = galoisLinearForm α i x.1
              then 1 else 0 := by
          intro T
          rw [Finset.sum_boole, Nat.cast_id]
          symm
          refine Finset.card_nbij (fun x ↦ x.1) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
            exact ⟨x.2, fun _ ↦ hx.2⟩
          · intro x₁ _ x₂ _ h12
            exact Subtype.ext h12
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_attach _ _, hx.2 hx.1⟩
        simp_rw [hlhs]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hsum_comm, Finset.sum_mul]
      have hrhs : (∑ x ∈ Good.attach,
          #(Finset.univ.filter fun T : Fin d → Transv ↦
            ∀ i : Fin d, (T i (orbSub x.1 x.2 i)).1 = galoisLinearForm α i x.1) *
              (d - 1) ^ d) = #Good * Fintype.card (Fin d → Transv) := by
        calc _ = ∑ _x ∈ Good.attach, Fintype.card (Fin d → Transv) :=
              Finset.sum_congr rfl fun x _ ↦ hfiber x.1 x.2
          _ = #Good.attach * Fintype.card (Fin d → Transv) := by simp
          _ = #Good * Fintype.card (Fin d → Transv) := by rw [Finset.card_attach]
      rw [hrhs, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hTransv_nonempty : Nonempty (Fin d → Transv) := by
      have : ∀ O : Orbits, Nonempty O.1 := fun O ↦
        Fintype.card_pos_iff.mp (by rw [horb_card_mem O]; omega)
      exact ⟨fun _ O ↦ Classical.arbitrary O.1⟩
    obtain ⟨T, -, hT_ge⟩ : ∃ T ∈ (Finset.univ : Finset (Fin d → Transv)),
        #Good ≤ #(fam T) * (d - 1) ^ d := by
      by_contra! hlt
      have hsum_lt : (∑ T : Fin d → Transv, #(fam T) * (d - 1) ^ d) <
          ∑ _T : Fin d → Transv, #Good :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      exact hsum_lt.ne hdouble
    have hnat_bound : q ^ d ≤ 2 * (d - 1) ^ d * #(fam T) := by
      calc q ^ d ≤ 2 * #Good := hGood_ge
        _ ≤ 2 * (#(fam T) * (d - 1) ^ d) := Nat.mul_le_mul_left 2 hT_ge
        _ = 2 * (d - 1) ^ d * #(fam T) := by ring
    refine ⟨fam T, hfam_sep T,
      fun x hx ↦ linearCombo_ne_zero_of_isGaloisSeparated hd3 hα (hfam_sep T) hx, ?_⟩
    rw [TauCeti.UniformHypergraph.card_edges_partiteHypergraph]
    have hden_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) ^ d := by
      have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [div_le_iff₀ hden_pos]
    have hreal : (q : ℝ) ^ d ≤ (2 * ((d - 1 : ℕ) : ℝ) ^ d) * (#(fam T) : ℝ) := by
      have hcast : ((q ^ d : ℕ) : ℝ) ≤ ((2 * (d - 1) ^ d * #(fam T) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_bound
      push_cast at hcast
      linarith
    simpa [q, mul_comm] using hreal

/-- For every `d ≥ 2`, prime `p`, and `m ≥ 2 ^ (d - 1)`, the finite-field threshold inequality
`2 d (d - 2) ≤ p ^ (m - 1)` holds unconditionally. -/
theorem two_mul_sub_two_le_pow_pred {d p m : ℕ} (hd : 2 ≤ d) (hp : p.Prime)
    (hm : 2 ^ (d - 1) ≤ m) :
    2 * d * (d - 2) ≤ p ^ (m - 1) := by
  by_cases hd2 : d = 2
  · subst hd2; simp
  · by_cases hd3 : d = 3
    · subst hd3
      have hm4 : 3 ≤ m - 1 := by norm_num at hm; omega
      calc 2 * 3 * (3 - 2) = 6 := by norm_num
        _ ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hm4
        _ ≤ p ^ (m - 1) := Nat.pow_le_pow_left hp.two_le _
    · have hk3 : 3 ≤ d - 1 := by omega
      have hlin : ∀ k : ℕ, 3 ≤ k → 2 * k ≤ 2 ^ k - 1 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ']
          omega
      have hexp : ∀ k : ℕ, 3 ≤ k → 2 * (k + 1) * (k - 1) ≤ 2 ^ (2 * k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hstep : 2 * (k + 2) * k ≤ 4 * (2 * (k + 1) * (k - 1)) := by
            have hk1 : 1 ≤ k := by omega
            zify [hk1]
            nlinarith
          have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
            ring
          rw [hpow]
          exact hstep.trans (Nat.mul_le_mul_left 4 ih)
      let k := d - 1
      have hdk : 2 * d * (d - 2) = 2 * (k + 1) * (k - 1) := by
        have h1 : d = k + 1 := by omega
        have h2 : k + 1 - 2 = k - 1 := by omega
        rw [h1, h2]
      calc 2 * d * (d - 2) = 2 * (k + 1) * (k - 1) := hdk
        _ ≤ 2 ^ (2 * k) := hexp k hk3
        _ ≤ 2 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by omega) (hlin k hk3)
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hm 1)
        _ ≤ p ^ (m - 1) := Nat.pow_le_pow_left hp.two_le _

/-! ### 4. Unlabelled Partite Hypergraph Embedding Reduction -/

private lemma sigma_mk_eq_rec {ι : Type*} {β : ι → Type*} {a b : ι} (h : a = b) (x : β a) :
    (⟨a, x⟩ : Σ i, β i) = ⟨b, h ▸ x⟩ := by
  subst h; rfl

/-- Coordinate-general reduction for unlabelled `K^{(d)}_{s_1, …, s_d}`-freeness of a `d`-partite
hypergraph `partiteHypergraph E`: if for every target coordinate `k : Fin d` and every collection
of nonempty subsets `A j ⊆ α j` (`j ≠ k`) whose sizes multiply to `∏_{i < d - 1} s_i`, at most
`B < s_{d - 1}` vertices `y : α k` complete all transversals of `A` to edges in `E`, then
`completeMultipartite s` does not embed into `partiteHypergraph E`. -/
theorem not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → Type*} [∀ i, DecidableEq (α i)] (E : Finset ((i : Fin d) → α i))
    (s : Fin d → ℕ) (hs : ∀ i, 1 ≤ s i) (B : ℕ) (hB : B < s ⟨d - 1, by omega⟩)
    (hext : ∀ (k : Fin d) (A : (j : {j : Fin d // j ≠ k}) → Finset (α j.1)),
      (∏ j : {j : Fin d // j ≠ k}, #(A j)) = (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) →
      (∀ j, 1 ≤ #(A j)) →
      ∀ Y : Finset (α k),
        (∀ y ∈ Y, ∀ g : (j : {j : Fin d // j ≠ k}) → α j.1, (∀ j, g j ∈ A j) →
          (fun j : Fin d ↦ if h : j = k then h ▸ y else g ⟨j, h⟩) ∈ E) →
        #Y ≤ B) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
        (TauCeti.UniformHypergraph.partiteHypergraph E) := by
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hφ with ⟨hinj, hhom⟩
  have hfst_inj_of_transv : ∀ u : (i : Fin d) → Fin (s i),
      Function.Injective (fun i : Fin d ↦ (φ ⟨i, u i⟩).1) := by
    intro u
    have he_mem : (Finset.univ.image fun i : Fin d ↦ (⟨i, u i⟩ : Σ i, Fin (s i))) ∈
        (TauCeti.UniformHypergraph.completeMultipartite s).edges :=
      (TauCeti.UniformHypergraph.mem_completeMultipartite_edges_iff s).mpr ⟨u, rfl⟩
    have himg := (TauCeti.UniformHypergraph.isHom_iff.mp hhom) _ he_mem
    rw [Finset.image_image, TauCeti.UniformHypergraph.mem_partiteHypergraph_edges_iff] at himg
    rcases himg with ⟨w, -, hw_eq⟩
    intro i₁ i₂ hfst
    have hm₁ : φ ⟨i₁, u i₁⟩ ∈ Finset.univ.image (fun c : Fin d ↦ (⟨c, w c⟩ : Σ c, α c)) := by
      rw [hw_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
    have hm₂ : φ ⟨i₂, u i₂⟩ ∈ Finset.univ.image (fun c : Fin d ↦ (⟨c, w c⟩ : Σ c, α c)) := by
      rw [hw_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
    rcases Finset.mem_image.mp hm₁ with ⟨c₁, -, hc₁⟩
    rcases Finset.mem_image.mp hm₂ with ⟨c₂, -, hc₂⟩
    have hc_eq : c₁ = c₂ := by
      have h1 : (φ ⟨i₁, u i₁⟩).1 = c₁ := by rw [← hc₁]
      have h2 : (φ ⟨i₂, u i₂⟩).1 = c₂ := by rw [← hc₂]
      exact h1.symm.trans (hfst.trans h2)
    subst hc_eq
    exact congrArg Sigma.fst (hinj (hc₁.symm.trans hc₂))
  let u₀ : (i : Fin d) → Fin (s i) := fun i ↦ ⟨0, hs i⟩
  have hconst_fst : ∀ (i : Fin d) (j : Fin (s i)), (φ ⟨i, j⟩).1 = (φ ⟨i, u₀ i⟩).1 := by
    intro i j
    let u₁ : (m : Fin d) → Fin (s m) := fun m ↦ if h : m = i then h ▸ j else u₀ m
    have hf₁_bij : Function.Bijective (fun m : Fin d ↦ (φ ⟨m, u₁ m⟩).1) :=
      Finite.injective_iff_bijective.mp (hfst_inj_of_transv u₁)
    have hf₀_inj : Function.Injective (fun m : Fin d ↦ (φ ⟨m, u₀ m⟩).1) :=
      hfst_inj_of_transv u₀
    obtain ⟨m, hm⟩ := hf₁_bij.2 (φ ⟨i, u₀ i⟩).1
    by_cases hmi : m = i
    · subst hmi
      simpa [u₁] using hm
    · have hm_eq : (φ ⟨m, u₀ m⟩).1 = (φ ⟨i, u₀ i⟩).1 := by simpa [u₁, hmi] using hm
      exact False.elim (hmi (hf₀_inj hm_eq))
  let σ : Equiv.Perm (Fin d) :=
    Equiv.ofBijective (fun i : Fin d ↦ (φ ⟨i, u₀ i⟩).1)
      (Finite.injective_iff_bijective.mp (hfst_inj_of_transv u₀))
  have hpart : ∀ (i : Fin d) (j : Fin (s i)), (φ ⟨i, j⟩).1 = σ i := hconst_fst
  let ψ (c : Fin d) (j : Fin (s (σ.symm c))) : α c :=
    cast (congrArg α ((hpart (σ.symm c) j).trans (σ.apply_symm_apply c))) (φ ⟨σ.symm c, j⟩).2
  have hψ_eq : ∀ (c : Fin d) (j : Fin (s (σ.symm c))),
      (⟨c, ψ c j⟩ : Σ m, α m) = φ ⟨σ.symm c, j⟩ := fun c j ↦
    Sigma.ext ((hpart (σ.symm c) j).trans (σ.apply_symm_apply c)).symm
      (cast_heq (congrArg α ((hpart (σ.symm c) j).trans (σ.apply_symm_apply c)))
        (φ ⟨σ.symm c, j⟩).2)
  have hψ_inj : ∀ c : Fin d, Function.Injective (ψ c) := fun c j₁ j₂ h ↦ by
    have hφ_eq : φ ⟨σ.symm c, j₁⟩ = φ ⟨σ.symm c, j₂⟩ := by
      rw [← hψ_eq c j₁, ← hψ_eq c j₂, h]
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hinj hφ_eq)).2
  let S (c : Fin d) : Finset (α c) := Finset.univ.image (ψ c)
  have hS_card : ∀ c : Fin d, #(S c) = s (σ.symm c) := fun c ↦ by
    rw [Finset.card_image_of_injective _ (hψ_inj c), Finset.card_univ, Fintype.card_fin]
  let i_last : Fin d := ⟨d - 1, by omega⟩
  let k : Fin d := σ i_last
  let A : (j : {j : Fin d // j ≠ k}) → Finset (α j.1) := fun j ↦ S j.1
  let e_idx : {j : Fin d // j ≠ k} ≃ Fin (d - 1) :=
    { toFun := fun j ↦ ⟨(σ.symm j.1).1, by
        have hne : σ.symm j.1 ≠ i_last := fun h ↦
          j.2 (by rw [← σ.apply_symm_apply j.1, h])
        have hval_ne : (σ.symm j.1).1 ≠ d - 1 := fun hv ↦ hne (Fin.ext hv)
        omega⟩
      invFun := fun r ↦ ⟨σ ⟨r.1, by omega⟩, fun h ↦ by
        have h1 : (⟨r.1, by omega⟩ : Fin d) = i_last := σ.injective h
        have hv : r.1 = d - 1 := congrArg Fin.val h1
        omega⟩
      left_inv := fun j ↦ Subtype.ext (by simp [Fin.eta])
      right_inv := fun r ↦ Fin.ext (by simp) }
  have hprod : (∏ j : {j : Fin d // j ≠ k}, #(A j)) = (∏ r : Fin (d - 1), s ⟨r.1, by omega⟩) := by
    have hterm : ∀ j : {j : Fin d // j ≠ k}, #(A j) = s ⟨(e_idx j).1, by omega⟩ := fun j ↦ by
      simp [A, hS_card, e_idx]
    simp_rw [hterm]
    exact Equiv.prod_comp e_idx (fun r : Fin (d - 1) ↦ s ⟨r.1, by omega⟩)
  have hpos : ∀ j : {j : Fin d // j ≠ k}, 1 ≤ #(A j) := fun j ↦ by
    rw [show #(A j) = s (σ.symm j.1) from hS_card j.1]
    exact hs (σ.symm j.1)
  have hY_ext : ∀ y ∈ S k, ∀ g : (j : {j : Fin d // j ≠ k}) → α j.1, (∀ j, g j ∈ A j) →
      (fun c : Fin d ↦ if h : c = k then h ▸ y else g ⟨c, h⟩) ∈ E := by
    intro y hy g hg
    let w : (c : Fin d) → α c := fun c ↦ if h : c = k then h ▸ y else g ⟨c, h⟩
    have hw_mem : ∀ c : Fin d, w c ∈ S c := fun c ↦ by
      by_cases h : c = k
      · subst h; simpa [w] using hy
      · simpa [w, h] using hg ⟨c, h⟩
    choose t ht using fun c : Fin d ↦ Finset.mem_image.mp (hw_mem c)
    let u : (i : Fin d) → Fin (s i) := fun i ↦ (σ.symm_apply_apply i) ▸ t (σ i)
    have hφu : ∀ i : Fin d, φ ⟨i, u i⟩ = ⟨σ i, w (σ i)⟩ := fun i ↦ by
      have hsig : (⟨i, u i⟩ : Σ m, Fin (s m)) = ⟨σ.symm (σ i), t (σ i)⟩ :=
        (sigma_mk_eq_rec (β := fun m ↦ Fin (s m)) (σ.symm_apply_apply i) (t (σ i))).symm
      rw [hsig, ← hψ_eq (σ i) (t (σ i)), (ht (σ i)).2]
    have he_mem : (Finset.univ.image fun i : Fin d ↦ (⟨i, u i⟩ : Σ i, Fin (s i))) ∈
        (TauCeti.UniformHypergraph.completeMultipartite s).edges :=
      (TauCeti.UniformHypergraph.mem_completeMultipartite_edges_iff s).mpr ⟨u, rfl⟩
    have himg := (TauCeti.UniformHypergraph.isHom_iff.mp hhom) _ he_mem
    rw [Finset.image_image, TauCeti.UniformHypergraph.mem_partiteHypergraph_edges_iff] at himg
    rcases himg with ⟨w', hw'E, hw'eq⟩
    have himg_perm :
        Finset.univ.image (φ ∘ fun i : Fin d ↦ (⟨i, u i⟩ : Σ i, Fin (s i))) =
          Finset.univ.image fun c : Fin d ↦ (⟨c, w c⟩ : Σ c, α c) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hφu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
      · rintro ⟨c, hc⟩
        refine ⟨σ.symm c, ?_⟩
        have hsc : (⟨σ (σ.symm c), w (σ (σ.symm c))⟩ : Σ m, α m) = ⟨c, w c⟩ := by
          rw [σ.apply_symm_apply]
        exact hsc.trans hc
    rw [himg_perm] at hw'eq
    have hw_eq : w' = w := by
      funext c
      have hmem : (⟨c, w' c⟩ : Σ m, α m) ∈
          Finset.univ.image (fun m : Fin d ↦ (⟨m, w m⟩ : Σ m, α m)) := by
        rw [← hw'eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
      rcases Finset.mem_image.mp hmem with ⟨m, -, hm⟩
      injection hm with hmc hval
      subst hmc
      exact eq_of_heq hval.symm
    change w ∈ E
    rwa [← hw_eq]
  have hcard_le : #(S k) ≤ B := hext k A hprod hpos (S k) hY_ext
  have hcard_eq : #(S k) = s ⟨d - 1, by omega⟩ := by
    rw [hS_card k]
    simp [k, i_last]
  omega

end Papers.arxiv_2101_00715

end
