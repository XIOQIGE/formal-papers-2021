module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.KohnertBridge

import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1: Weighted Lattice-Path Formula and Ehrhart Polynomials of Schubert Matroids

Formalization of the weighted lattice-path space $\mathcal{T}_{r,t}$ (`Remark 1`,
`main.tex:126-138`), the main Ehrhart lattice-point enumeration formula (`Theorem \ref{main}`,
`main.tex:112-122, 513-615`), the Figure 1.1 worked example (`main.tex:140-174`), and canonical
Ehrhart polynomial existence and top-degree positivity for Schubert matroids (*On the Ehrhart
Polynomial of Schubert Matroids*, `arXiv:2110.11549`).

## Main declarations

- **Lattice paths & Theorem 1.1**: `blocksSet_prefix_le_of_blockEnd_le`, `latticePathSet`,
  `pathWeightCount`, `pathWeightFabct`, `ehrhartCount_blocksSchubert`,
  `ehrhartCount_blocksSchubert_eq_sum_fFabct`, `ehrhartCount_blocksSchubert_of_isValidRunSeq`,
  `ehrhartCount_schubertMatroid`, `ehrhartCount_schubertMatroid_eq_sum_fFabct`.
- **Figure 1.1 example**: `rFig`, `blocksLen_rFig`, `blocksSet_rFig`, `uSeq_rFig`, `vSeq_rFig`,
  `latticePathSet_rFig_one`, `card_latticePathSet_rFig_one`.
- **Ehrhart polynomials & top degree**: `exists_isEhrhartPoly_schubertMatroid`,
  `schubertMatroidEhrhartPoly`, `schubertEhrhartPoly`, `isEhrhartPoly_natDegree_and_coeff_pos`,
  `basePolytopeDim_schubertMatroid_of_zero_notMem_of_last_mem`,
  `isEhrhartPoly_natDegree_eq_sub_one_and_coeff_pos`.

## Source correspondence & errata

In `main.tex`: Section 1 (`main.tex:112-175`) and Section 3
(`main.tex:513-615, 682-736`). Source discrepancies: None.
-/

public section

open Finset Polynomial
open scoped Pointwise

namespace Papers.arxiv_2110_11549

/-! ### 1. Lattice Paths $\mathcal{T}_{r,t}$ and Theorem 1.1 (`Theorem \ref{main}`) -/

section LatticePathsAndMainTheorem

/-- Block-boundary propagation (`main.tex:682-736`): if `∀ i, β i ≤ t` and prefix dominance holds
at every block boundary `blockEnd L j` (`j ≤ L.length`), then it holds at all `s`. -/
theorem blocksSet_prefix_le_of_blockEnd_le (L : List (ℕ × ℕ)) (t : ℕ)
    (β : Fin (blocksLen L) → ℕ) (hβ_le : ∀ i, β i ≤ t)
    (hboundary : ∀ j ≤ L.length, t * blockOnesPrefix L j ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (blocksLen L) ↦ i.1 < blockEnd L j), β i) :
    ∀ s : Fin (blocksLen L),
      t * ((blocksSet L).filter (· < s)).card ≤ ∑ i ∈ Finset.univ.filter (· < s), β i := by
  intro s; obtain ⟨l, hlo, hhi⟩ := exists_block_of_lt_blocksLen s.isLt
  have hbe_succ := blockEnd_succ_of_lt L l.isLt
  by_cases hs_zero : s.1 ≤ blockEnd L l.1 + L[l.1].1
  · have hflt_eq : (blocksSet L).filter (· < s) =
        (blocksSet L).filter (fun i ↦ i.1 < blockEnd L l.1) := by
      ext i; simp only [Finset.mem_filter, Fin.lt_def]
      refine ⟨fun ⟨hiS, his⟩ ↦ ⟨hiS, ?_⟩, fun ⟨hiS, hilt⟩ ↦ ⟨hiS, lt_of_lt_of_le hilt hlo⟩⟩
      by_contra hge
      have := (mem_blocksSet_iff_of_blockEnd l.isLt (Nat.le_of_not_lt hge)
        (lt_trans his hhi)).mp hiS
      omega
    rw [hflt_eq, card_blocksSet_filter_lt_blockEnd L (Nat.le_of_lt l.isLt)]
    exact (hboundary l.1 (Nat.le_of_lt l.isLt)).trans (Finset.sum_le_sum_of_subset fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hlo)⟩)
  · let R := Finset.univ.filter fun i : Fin (blocksLen L) ↦ s.1 ≤ i.1 ∧ i.1 < blockEnd L (l.1 + 1)
    have hR_sub : R ⊆ blocksSet L := fun i hi ↦
      let ⟨_, his, hilt⟩ := Finset.mem_filter.mp hi
      (mem_blocksSet_iff_of_blockEnd l.isLt (by omega) hilt).mpr (by omega)
    have hU_disj : Disjoint (Finset.univ.filter (· < s)) R :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [Fin.lt_def] at h1; omega
    have hS_disj : Disjoint ((blocksSet L).filter (· < s)) R :=
      hU_disj.mono_left (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hS_u : (blocksSet L).filter (fun i ↦ i.1 < blockEnd L (l.1 + 1)) =
        ((blocksSet L).filter (· < s)) ∪ R := by
      ext i; simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def]
      exact ⟨fun ⟨hiS, hilt⟩ ↦ if his : i.1 < s.1 then Or.inl ⟨hiS, his⟩
        else Or.inr ⟨Nat.le_of_not_lt his, hilt⟩, fun h ↦ h.elim
        (fun ⟨hiS, his⟩ ↦ ⟨hiS, lt_trans his hhi⟩) fun ⟨his, hilt⟩ ↦
          ⟨hR_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his, hilt⟩), hilt⟩⟩
    have hU_u : Finset.univ.filter (fun i : Fin (blocksLen L) ↦ i.1 < blockEnd L (l.1 + 1)) =
        (Finset.univ.filter (· < s)) ∪ R := by
      ext i; simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def]
      exact ⟨fun hilt ↦ if his : i.1 < s.1 then Or.inl his
        else Or.inr ⟨Nat.le_of_not_lt his, hilt⟩,
        fun h ↦ h.elim (fun his ↦ lt_trans his hhi) And.right⟩
    have hbnd := hboundary (l.1 + 1) (Nat.succ_le_of_lt l.isLt)
    rw [← card_blocksSet_filter_lt_blockEnd L (Nat.succ_le_of_lt l.isLt), hS_u,
      Finset.card_union_of_disjoint hS_disj, hU_u, Finset.sum_union hU_disj] at hbnd
    have hR_sum : ∑ i ∈ R, β i ≤ R.card * t := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul R β t (fun i _ ↦ hβ_le i)
    have hmul : t * (((blocksSet L).filter (· < s)).card + R.card) =
        t * ((blocksSet L).filter (· < s)).card + R.card * t := by ring
    omega

/-- The weighted lattice-path set $\mathcal{T}_{r,t}$ (`Theorem \ref{main}`, `Remark 1`,
`main.tex:117-121, 130-132`). -/
def latticePathSet (L : List (ℕ × ℕ)) (t : ℕ) : Finset (Fin L.length → ℤ) :=
  (Fintype.piFinset fun j : Fin L.length ↦
      Finset.Icc (-(t : ℤ) * (vSeq L j.1 : ℤ)) ((t : ℤ) * (uSeq L j.1 : ℤ))).filter
    fun c ↦ ∑ j : Fin L.length, c j = 0 ∧
      ∀ j : Fin L.length, 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k

theorem latticePathSet_def (L : List (ℕ × ℕ)) (t : ℕ) :
    latticePathSet L t =
      (Fintype.piFinset fun j : Fin L.length ↦
          Finset.Icc (-(t : ℤ) * (vSeq L j.1 : ℤ)) ((t : ℤ) * (uSeq L j.1 : ℤ))).filter
        fun c ↦ ∑ j : Fin L.length, c j = 0 ∧
          ∀ j : Fin L.length, 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k := by
  simp only [latticePathSet]

@[simp, grind =]
theorem mem_latticePathSet_iff {L : List (ℕ × ℕ)} {t : ℕ} {c : Fin L.length → ℤ} :
    c ∈ latticePathSet L t ↔
      ∑ j : Fin L.length, c j = 0 ∧
        ∀ j : Fin L.length, -(t : ℤ) * (vSeq L j.1 : ℤ) ≤ c j ∧
          c j ≤ (t : ℤ) * (uSeq L j.1 : ℤ) ∧
          0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k := by
  rw [latticePathSet_def, Finset.mem_filter, Fintype.mem_piFinset]; simp only [Finset.mem_Icc]
  exact ⟨fun ⟨hb, hs, hp⟩ ↦ ⟨hs, fun j ↦ ⟨(hb j).1, (hb j).2, hp j⟩⟩,
    fun ⟨hs, h⟩ ↦ ⟨fun j ↦ ⟨(h j).1, (h j).2.1⟩, hs, fun j ↦ (h j).2.2⟩⟩

/-- Natural-valued lattice-path weight $\prod_j F_{\mathrm{count}}(r_{2j-1}, r_{2j}, c_j, t)$. -/
def pathWeightCount (L : List (ℕ × ℕ)) (t : ℕ) (c : Fin L.length → ℤ) : ℕ :=
  ∏ j : Fin L.length, fCount L[j.1].1 L[j.1].2 (c j) t

theorem pathWeightCount_def (L : List (ℕ × ℕ)) (t : ℕ) (c : Fin L.length → ℤ) :
    pathWeightCount L t c = ∏ j : Fin L.length, fCount L[j.1].1 L[j.1].2 (c j) t := by
  simp only [pathWeightCount]

/-- Real-valued lattice-path weight $\mathrm{wt}(\mathbf{c}) = \prod_j F(r_{2j-1}, r_{2j}, c_j, t)$
(`main.tex:133`). -/
def pathWeightFabct (L : List (ℕ × ℕ)) (t : ℕ) (c : Fin L.length → ℤ) : ℝ :=
  ∏ j : Fin L.length, fFabct L[j.1].1 L[j.1].2 (c j) t

theorem pathWeightFabct_def (L : List (ℕ × ℕ)) (t : ℕ) (c : Fin L.length → ℤ) :
    pathWeightFabct L t c = ∏ j : Fin L.length, fFabct L[j.1].1 L[j.1].2 (c j) t := by
  simp only [pathWeightFabct]

private def blockSliceIdx {L : List (ℕ × ℕ)} (j : Fin L.length)
    (r : Fin (L[j.1].1 + L[j.1].2)) : Fin (blocksLen L) :=
  ⟨blockEnd L j.1 + r.1, by
    have := blockEnd_succ_of_lt L j.isLt; have := blockEnd_le_blocksLen L (j.1 + 1)
    have := r.isLt; omega⟩

private noncomputable def blockSigmaEquiv (L : List (ℕ × ℕ)) :
    (Σ j : Fin L.length, Fin (L[j.1].1 + L[j.1].2)) ≃ Fin (blocksLen L) :=
  Equiv.ofBijective (fun x ↦ blockSliceIdx x.1 x.2) ⟨by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
    have hval : blockEnd L j₁.1 + r₁.1 = blockEnd L j₂.1 + r₂.1 := congrArg Fin.val h
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · have := blockEnd_succ_of_lt L j₁.isLt
        have := blockEnd_mono L (show j₁.1 + 1 ≤ j₂.1 by have := Fin.lt_def.mp hlt; omega)
        have := r₁.isLt; omega
      · exact heq
      · have := blockEnd_succ_of_lt L j₂.isLt
        have := blockEnd_mono L (show j₂.1 + 1 ≤ j₁.1 by have := Fin.lt_def.mp hgt; omega)
        have := r₂.isLt; omega
    subst hj_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval))), fun i ↦ by
    obtain ⟨l, hlo, hhi⟩ := exists_block_of_lt_blocksLen i.isLt
    have := blockEnd_succ_of_lt L l.isLt
    exact ⟨⟨l, ⟨i.1 - blockEnd L l.1, by omega⟩⟩, Fin.ext (by dsimp [blockSliceIdx]; omega)⟩⟩

private lemma blockSliceIdx_lt_blockEnd_iff {L : List (ℕ × ℕ)} (j : Fin L.length)
    (r : Fin (L[j.1].1 + L[j.1].2)) (m : ℕ) :
    (blockSliceIdx j r).1 < blockEnd L m ↔ j.1 < m := by
  dsimp only [blockSliceIdx]; refine ⟨fun hlt ↦ ?_, fun hjm ↦ ?_⟩
  · by_contra hge; have := blockEnd_mono L (Nat.le_of_not_lt hge); omega
  · have := blockEnd_succ_of_lt L j.isLt
    have := blockEnd_mono L (show j.1 + 1 ≤ m by omega); have := r.isLt; omega

private lemma filter_val_lt_succ {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1 + 1) = Finset.univ.filter (· ≤ j) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega

private lemma sum_map_take_eq {α : Type*} (f : α → ℕ) (L : List α) {m : ℕ} (hm : m ≤ L.length) :
    ((L.take m).map f).sum =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ k.1 < m), f L[k.1] := by
  induction m with
  | zero => simp
  | succ r ih =>
      have hr : r < L.length := Nat.lt_of_succ_le hm
      rw [List.take_succ_eq_append_getElem hr, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih (Nat.le_of_lt hr)]
      let kr : Fin L.length := ⟨r, hr⟩
      have hins : Finset.univ.filter (fun k : Fin L.length ↦ k.1 < r + 1) =
          insert kr (Finset.univ.filter (fun k : Fin L.length ↦ k.1 < r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kr]
        exact ⟨fun h ↦ if heq : k.1 = r then Or.inl (Fin.ext heq) else Or.inr (by omega),
          fun h ↦ h.elim (fun e ↦ by subst e; dsimp; omega) fun hlt ↦ by omega⟩
      rw [hins, Finset.sum_insert (by simp [kr]), Nat.add_comm]

private lemma sum_drop_snd_eq (L : List (ℕ × ℕ)) (j : Fin L.length) :
    ((L.drop (j.1 + 1)).map Prod.snd).sum =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ j < k), L[k.1].2 := by
  have hall : (L.map Prod.snd).sum = ∑ k : Fin L.length, L[k.1].2 := by
    have h := sum_map_take_eq Prod.snd L le_rfl
    rwa [List.take_length, Finset.filter_eq_self.mpr fun (k : Fin L.length) _ ↦ k.isLt] at h
  have hsplit : (L.map Prod.snd).sum =
      ((L.take (j.1 + 1)).map Prod.snd).sum + ((L.drop (j.1 + 1)).map Prod.snd).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have htake : ((L.take (j.1 + 1)).map Prod.snd).sum =
      ∑ k ∈ Finset.univ.filter (· ≤ j), L[k.1].2 := by
    rw [sum_map_take_eq Prod.snd L (Nat.succ_le_of_lt j.isLt), filter_val_lt_succ]
  have hpart : (∑ k : Fin L.length, L[k.1].2) = (∑ k ∈ Finset.univ.filter (· ≤ j), L[k.1].2) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ j < k), L[k.1].2 := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)]
    exact Finset.sum_congr (by ext k; simp [le_or_gt k j]) fun _ _ ↦ rfl
  omega

private lemma sum_filter_le_eq_add {n : ℕ} (c : Fin n → ℤ) (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (· ≤ j), c k = (∑ k ∈ Finset.univ.filter (· < j), c k) + c j := by
  have hins : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).symm, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  rw [hins, Finset.sum_insert (by simp), add_comm]

/-- Exact weighted lattice-path formula for any run-pair sequence `L : List (ℕ × ℕ)` and `t : ℕ`
(`main.tex:115, 513-615`). -/
theorem ehrhartCount_blocksSchubert (L : List (ℕ × ℕ)) (t : ℕ) :
    (blocksSchubert L).ehrhartCount t = ∑ c ∈ latticePathSet L t, pathWeightCount L t c := by
  rw [blocksSchubert_def, ehrhartCount_schubertMatroid_eq_card_weights]
  let G := ∀ j : Fin L.length, Fin (L[j.1].1 + L[j.1].2) → Fin (t + 1)
  let eSigma := blockSigmaEquiv L
  let eTuple : (Fin (blocksLen L) → Fin (t + 1)) ≃ G :=
    { toFun := fun β j r ↦ β (eSigma ⟨j, r⟩)
      invFun := fun g i ↦ g (eSigma.symm i).1 (eSigma.symm i).2
      left_inv := fun β ↦ funext fun i ↦ by simp
      right_inv := fun g ↦ funext fun j ↦ funext fun r ↦ by
        change g (eSigma.symm (eSigma ⟨j, r⟩)).1 (eSigma.symm (eSigma ⟨j, r⟩)).2 = g j r
        rw [eSigma.symm_apply_apply] }
  have heTuple_symm : ∀ (g : G) (j : Fin L.length) (r : Fin (L[j.1].1 + L[j.1].2)),
      eTuple.symm g (eSigma ⟨j, r⟩) = g j r := fun g j r ↦ by
    change g (eSigma.symm (eSigma ⟨j, r⟩)).1 (eSigma.symm (eSigma ⟨j, r⟩)).2 = g j r
    rw [eSigma.symm_apply_apply]
  let cOf : G → (Fin L.length → ℤ) := fun g j ↦
    (∑ r : Fin (L[j.1].1 + L[j.1].2), (g j r : ℤ)) - (L[j.1].2 : ℤ) * (t : ℤ)
  have hpref_eq : ∀ (g : G) (m : ℕ), m ≤ L.length →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (blocksLen L) ↦ i.1 < blockEnd L m),
          ((eTuple.symm g i : ℕ) : ℤ)) = (blockOnesPrefix L m : ℤ) * (t : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin L.length ↦ j.1 < m), cOf g j := fun g m hm ↦ by
    have hsum_sig := (eSigma.sum_comp (fun i : Fin (blocksLen L) ↦
      if i.1 < blockEnd L m then ((eTuple.symm g i : ℕ) : ℤ) else 0)).symm
    rw [← Finset.sum_filter] at hsum_sig; rw [hsum_sig, Fintype.sum_sigma]
    have h1 : (∑ j : Fin L.length, ∑ r : Fin (L[j.1].1 + L[j.1].2),
        if (eSigma ⟨j, r⟩).1 < blockEnd L m then ((eTuple.symm g (eSigma ⟨j, r⟩) : ℕ) : ℤ)
        else 0) = ∑ j ∈ Finset.univ.filter (fun j : Fin L.length ↦ j.1 < m),
          ∑ r : Fin (L[j.1].1 + L[j.1].2), (g j r : ℤ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j.1 < m
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hjm hn]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hlt : (eSigma ⟨j, r⟩).1 < blockEnd L m :=
          (blockSliceIdx_lt_blockEnd_iff j r m).mpr hjm
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
        exact congrArg (fun x : Fin (t + 1) ↦ ((x : ℕ) : ℤ)) (heTuple_symm g j r)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
        exact Finset.sum_eq_zero fun r _ ↦ by
          simp [show ¬ ((eSigma ⟨j, r⟩).1 < blockEnd L m) from
            fun h ↦ hjm ((blockSliceIdx_lt_blockEnd_iff j r m).mp h)]
    rw [h1, blockOnesPrefix_def, sum_map_take_eq Prod.snd L hm, Nat.cast_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [cOf]; ring
  have hwt_iff : ∀ g : G,
      IsSchubertKohnertWeight (blocksSet L) t (fun i ↦ (eTuple.symm g i : ℕ)) ↔
        cOf g ∈ latticePathSet L t := fun g ↦ by
    have hcap : ∀ i : Fin (blocksLen L), (eTuple.symm g i : ℕ) ≤ t := fun i ↦
      Nat.lt_succ_iff.mp (eTuple.symm g i).isLt
    have hc_box : ∀ k : Fin L.length,
        -(L[k.1].2 : ℤ) * (t : ℤ) ≤ cOf g k ∧ cOf g k ≤ (L[k.1].1 : ℤ) * (t : ℤ) := fun k ↦ by
      have h0 : (0 : ℤ) ≤ ∑ r : Fin (L[k.1].1 + L[k.1].2), (g k r : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      have hhi : ∑ r : Fin (L[k.1].1 + L[k.1].2), (g k r : ℤ) ≤
          (L[k.1].1 + L[k.1].2 : ℤ) * (t : ℤ) := by
        simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
          fun r : Fin (L[k.1].1 + L[k.1].2) ↦ fun _ ↦
            (by exact_mod_cast Nat.lt_succ_iff.mp (g k r).isLt : (g k r : ℤ) ≤ (t : ℤ))
      dsimp only [cOf]; exact ⟨by linarith, by linarith⟩
    rw [isSchubertKohnertWeight_iff, mem_latticePathSet_iff]
    constructor
    · rintro ⟨_, hsum, hpref⟩
      have htot := hpref_eq g L.length le_rfl
      rw [blockEnd_length, blockOnesPrefix_length, Finset.filter_eq_self.mpr (fun i _ ↦ i.isLt),
        Finset.filter_eq_self.mpr (fun j _ ↦ j.isLt), ← Nat.cast_sum, hsum, card_blocksSet] at htot
      push_cast at htot
      have hcsum : ∑ j : Fin L.length, cOf g j = 0 := by linarith
      have hcpref : ∀ j : Fin L.length, 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), cOf g k := fun j ↦ by
        have hm := hpref_eq g (j.1 + 1) (Nat.succ_le_of_lt j.isLt)
        rw [filter_val_lt_succ] at hm
        have hbnd : t * blockOnesPrefix L (j.1 + 1) ≤ ∑ i ∈ Finset.univ.filter
            (fun i : Fin (blocksLen L) ↦ i.1 < blockEnd L (j.1 + 1)), (eTuple.symm g i : ℕ) := by
          by_cases hbe : blockEnd L (j.1 + 1) < blocksLen L
          · let s : Fin (blocksLen L) := ⟨blockEnd L (j.1 + 1), hbe⟩
            have hp := hpref s
            rwa [show (blocksSet L).filter (· < s) =
                (blocksSet L).filter (fun i ↦ i.1 < blockEnd L (j.1 + 1)) from rfl,
              card_blocksSet_filter_lt_blockEnd L (Nat.succ_le_of_lt j.isLt)] at hp
          · have heq := le_antisymm (blockEnd_le_blocksLen L _) (Nat.le_of_not_lt hbe)
            have hc1 := card_blocksSet_filter_lt_blockEnd L (Nat.succ_le_of_lt j.isLt)
            rw [heq, Finset.filter_eq_self.mpr (fun i _ ↦ i.isLt)] at hc1 ⊢; rw [← hc1, hsum]
        have hbndZ := Int.ofNat_le.mpr hbnd; push_cast at hbndZ; linarith
      refine ⟨hcsum, fun j ↦ ⟨?_, ?_, hcpref j⟩⟩
      · rw [vSeq_def, show L[j.1]?.elim 0 Prod.snd = L[j.1].2 by simp]
        have hv1 : -(t : ℤ) * (L[j.1].2 : ℤ) ≤ cOf g j := by linarith [(hc_box j).1]
        have hv2 : -(t : ℤ) * (((L.take j.1).map Prod.fst).sum : ℤ) ≤ cOf g j := by
          have hpre_lt := sum_filter_le_eq_add (cOf g) j
          have hle_sum := Finset.sum_le_sum (s := Finset.univ.filter (· < j)) fun k _ ↦ (hc_box k).2
          rw [← Finset.sum_mul] at hle_sum
          rw [sum_map_take_eq Prod.fst L (Nat.le_of_lt j.isLt), Nat.cast_sum]
          change -(t : ℤ) * ∑ k ∈ Finset.univ.filter (· < j), (L[k.1].1 : ℤ) ≤ cOf g j
          linarith [hcpref j]
        rcases min_cases (L[j.1].2) (((L.take j.1).map Prod.fst).sum) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> assumption
      · rw [uSeq_def, show L[j.1]?.elim 0 Prod.fst = L[j.1].1 by simp]
        have hu1 : cOf g j ≤ (t : ℤ) * (L[j.1].1 : ℤ) := by linarith [(hc_box j).2]
        have hu2 : cOf g j ≤ (t : ℤ) * (((L.drop (j.1 + 1)).map Prod.snd).sum : ℤ) := by
          have hlt_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (· < j), cOf g k := by
            by_cases hj0 : j.1 = 0
            · rw [show Finset.univ.filter (· < j) = ∅ by ext k; simp [Fin.lt_def, hj0]]; simp
            · let j' : Fin L.length := ⟨j.1 - 1, by omega⟩
              have hfj : Finset.univ.filter (· < j) = Finset.univ.filter (· ≤ j') := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                  Fin.le_iff_val_le_val, j']; omega
              exact hfj ▸ hcpref j'
          have hpart_c : ∑ k : Fin L.length, cOf g k =
              (∑ k ∈ Finset.univ.filter (· < j), cOf g k) + cOf g j +
                ∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ j < k), cOf g k := by
            conv_lhs => rw [show (Finset.univ : Finset (Fin L.length)) =
              (Finset.univ.filter (· ≤ j)) ∪ (Finset.univ.filter fun k ↦ j < k) by
                ext k; simp [le_or_gt k j]]
            rw [Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ not_lt_of_ge a b),
              sum_filter_le_eq_add]
          have hge_gt : -(∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ j < k),
              (L[k.1].2 : ℤ)) * (t : ℤ) ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin L.length ↦ j < k), cOf g k := by
            simpa [Finset.sum_neg_distrib, ← Finset.sum_mul] using
              Finset.sum_le_sum (s := Finset.univ.filter fun k ↦ j < k) fun k _ ↦ (hc_box k).1
          rw [sum_drop_snd_eq L j, Nat.cast_sum]; linarith [hcsum]
        rcases min_cases (L[j.1].1) (((L.drop (j.1 + 1)).map Prod.snd).sum) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> assumption
    · rintro ⟨hcsum, hc_all⟩
      refine ⟨hcap, ?_, blocksSet_prefix_le_of_blockEnd_le L t _ hcap fun m hm ↦ ?_⟩
      · have htot := hpref_eq g L.length le_rfl
        rw [blockEnd_length, blockOnesPrefix_length, Finset.filter_eq_self.mpr (fun i _ ↦ i.isLt),
          Finset.filter_eq_self.mpr (fun j _ ↦ j.isLt), hcsum, add_zero, ← card_blocksSet] at htot
        have htot' : ((∑ x, (eTuple.symm g x : ℕ) : ℕ) : ℤ) =
            ((t * (blocksSet L).card : ℕ) : ℤ) := by push_cast; linarith
        exact Int.ofNat.inj htot'
      · have hpm := hpref_eq g m hm; rw [← Nat.cast_sum] at hpm
        have hcm : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L.length ↦ j.1 < m), cOf g j := by
          cases m with
          | zero => simp
          | succ m' =>
              let jm : Fin L.length := ⟨m', Nat.lt_of_succ_le hm⟩
              simpa [jm] using (filter_val_lt_succ jm).symm ▸ (hc_all jm).2.2
        have hZ : ((t * blockOnesPrefix L m : ℕ) : ℤ) ≤
            ((∑ i ∈ Finset.univ.filter (fun i : Fin (blocksLen L) ↦ i.1 < blockEnd L m),
              (eTuple.symm g i : ℕ) : ℕ) : ℤ) := by rw [Nat.cast_mul]; linarith
        exact_mod_cast hZ
  let W₁ := Finset.univ.filter fun β : Fin (blocksLen L) → Fin (t + 1) ↦
    IsSchubertKohnertWeight (blocksSet L) t (fun i ↦ (β i : ℕ))
  let W₂ := Finset.univ.filter fun g : G ↦ cOf g ∈ latticePathSet L t
  have hcard_eq : W₁.card = W₂.card :=
    Finset.card_bij (fun β _ ↦ eTuple β)
      (fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hwt_iff (eTuple β)).mp (by simpa using (Finset.mem_filter.mp hβ).2)⟩)
      (fun _ _ _ _ h ↦ eTuple.injective h)
      (fun g hg ↦ ⟨eTuple.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hwt_iff g).mpr (Finset.mem_filter.mp hg).2⟩, eTuple.apply_symm_apply g⟩)
  change W₁.card = _
  rw [hcard_eq, Finset.card_eq_sum_card_fiberwise (s := W₂) (t := latticePathSet L t) (f := cOf)
    (fun g hg ↦ (Finset.mem_filter.mp hg).2)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hfib_eq : W₂.filter (fun g ↦ cOf g = c) =
      Fintype.piFinset fun j : Fin L.length ↦
        Finset.univ.filter fun x : Fin (L[j.1].1 + L[j.1].2) → Fin (t + 1) ↦
          ∑ r, (x r : ℤ) = (L[j.1].2 : ℤ) * (t : ℤ) + c j := by
    ext g; rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ j ↦ by subst h; dsimp only [cOf]; ring, fun h ↦ ?_⟩
    have hc_eq : cOf g = c := funext fun j ↦ by dsimp only [cOf]; linarith [h j]
    exact ⟨hc_eq ▸ hc, hc_eq⟩
  rw [hfib_eq, Fintype.card_piFinset, pathWeightCount_def]
  exact Finset.prod_congr rfl fun _ _ ↦ (fCount_def _ _ _ _).symm

/-- Alternating binomial (`fFabct`) form of `ehrhartCount_blocksSchubert` whenever every block pair
`(a, b) ∈ L` satisfies `1 ≤ a + b`. -/
theorem ehrhartCount_blocksSchubert_eq_sum_fFabct {L : List (ℕ × ℕ)}
    (hL : ∀ p ∈ L, 1 ≤ p.1 + p.2) (t : ℕ) :
    ((blocksSchubert L).ehrhartCount t : ℝ) =
      ∑ c ∈ latticePathSet L t, ∏ j : Fin L.length, fFabct L[j.1].1 L[j.1].2 (c j) t := by
  rw [ehrhartCount_blocksSchubert, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [pathWeightCount_def, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    (fFabct_eq_fCount (hL L[j.1] (List.getElem_mem j.isLt)) (c j) t).symm

/-- Every valid run sequence `IsValidRunSeq L` satisfies `ehrhartCount_blocksSchubert_eq_sum_fFabct`
since every `1`-run has positive length `0 < p.2`. -/
theorem ehrhartCount_blocksSchubert_of_isValidRunSeq {L : List (ℕ × ℕ)}
    (hL : IsValidRunSeq L) (t : ℕ) :
    ((blocksSchubert L).ehrhartCount t : ℝ) =
      ∑ c ∈ latticePathSet L t, pathWeightFabct L t c := by
  have hpos : ∀ p ∈ L, 1 ≤ p.1 + p.2 := fun p hp ↦ by
    have := ((isValidRunSeq_def L).mp hL).2.1 p hp; omega
  simpa [pathWeightFabct_def] using ehrhartCount_blocksSchubert_eq_sum_fFabct hpos t

private lemma ehrhartCount_of_blocksLen_eq {L : List (ℕ × ℕ)} {n : ℕ} (hlen : blocksLen L = n)
    {S : Finset (Fin n)} (hS : (blocksSet L).map (Fin.castOrderIso hlen).toEmbedding = S) (t : ℕ) :
    (schubertMatroid S).ehrhartCount t = (blocksSchubert L).ehrhartCount t := by
  subst hlen; subst hS; rw [blocksSchubert_def]; congr 2; ext i; simp

/-- **Theorem 1.1** (`Theorem \ref{main}`, `main.tex:112-122`, combinatorial `fCount` form). -/
theorem ehrhartCount_schubertMatroid {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (schubertMatroid S).ehrhartCount t =
      ∑ c ∈ latticePathSet (runBlocks S) t, pathWeightCount (runBlocks S) t c := by
  rw [ehrhartCount_of_blocksLen_eq (blocksLen_runBlocks S) (blocksSet_runBlocks S) t,
    ehrhartCount_blocksSchubert]

/-- **Theorem 1.1** (`Theorem \ref{main}`, `main.tex:112-122`, `\eqref{ipt}`): under `i_n = 1`
(`⟨n - 1, _⟩ ∈ S`, `main.tex:94`), `i(SM_n(S), t)` equals the `fFabct`-weighted path sum. -/
theorem ehrhartCount_schubertMatroid_eq_sum_fFabct {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hlast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ S) (t : ℕ) :
    ((schubertMatroid S).ehrhartCount t : ℝ) =
      ∑ c ∈ latticePathSet (runBlocks S) t,
        ∏ j : Fin (runBlocks S).length,
          fFabct (runBlocks S)[j.1].1 (runBlocks S)[j.1].2 (c j) t := by
  rw [ehrhartCount_of_blocksLen_eq (blocksLen_runBlocks S) (blocksSet_runBlocks S) t]
  simpa [pathWeightFabct_def] using
    ehrhartCount_blocksSchubert_of_isValidRunSeq (isValidRunSeq_runBlocks hn S hlast) t

end LatticePathsAndMainTheorem

/-! ### 2. Concrete Figure 1.1 Worked Example (`main.tex:140-174`) -/

section Figure11Example

/-- The run-pair sequence `r = [(2, 1), (2, 1), (1, 1)]` of Figure 1.1 (`main.tex:140-174`),
representing `S = {3, 6, 8} ⊆ [8]` (`0`-indexed `{2, 5, 7} ⊆ Fin 8`). -/
abbrev rFig : List (ℕ × ℕ) := [(2, 1), (2, 1), (1, 1)]

theorem rFig_def : rFig = [(2, 1), (2, 1), (1, 1)] := rfl

theorem blocksLen_rFig : blocksLen rFig = 8 := by simp [rFig]

theorem blocksSet_rFig :
    (blocksSet rFig).map (Fin.castOrderIso blocksLen_rFig).toEmbedding = {(2 : Fin 8), 5, 7} := by
  ext i; simp only [Finset.mem_map, RelIso.coe_toEmbedding, mem_blocksSet_iff]
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro ⟨j, hj, rfl⟩
    have hj_lt : j.1 < 8 := j.isLt.trans_eq blocksLen_rFig
    have hmem : blocksMembership [(2, 1), (2, 1), (1, 1)] j.1 = true := hj
    simp only [blocksMembership_cons, blocksMembership_nil] at hmem
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 ∨
      j.1 = 6 ∨ j.1 = 7 by omega) with h | h | h | h | h | h | h | h <;> simp_all [Fin.ext_iff]
  · have hval : i.1 = 2 ∨ i.1 = 5 ∨ i.1 = 7 := by fin_cases i <;> simp at hi ⊢
    refine ⟨⟨i.1, i.isLt.trans_eq blocksLen_rFig.symm⟩, ?_, Fin.ext rfl⟩
    change blocksMembership [(2, 1), (2, 1), (1, 1)] i.1 = true
    rcases hval with h | h | h <;> rw [h] <;> simp [blocksMembership_cons]

theorem uSeq_rFig : (uSeq rFig 0, uSeq rFig 1, uSeq rFig 2) = (2, 1, 0) := by simp [rFig, uSeq_def]

theorem vSeq_rFig : (vSeq rFig 0, vSeq rFig 1, vSeq rFig 2) = (0, 1, 1) := by simp [rFig, vSeq_def]

/-- Exact enumeration of the 5 lattice paths in $\mathcal{T}_{r, 1}$ depicted in Figure 1.1
(`main.tex:141-174`). -/
theorem latticePathSet_rFig_one :
    latticePathSet rFig 1 =
      {![0, 0, 0], ![0, 1, -1], ![1, -1, 0], ![1, 0, -1], ![2, -1, -1]} := by
  have ⟨hu0, hu1, hu2⟩ : uSeq rFig 0 = 2 ∧ uSeq rFig 1 = 1 ∧ uSeq rFig 2 = 0 := by
    simp [rFig, uSeq_def]
  have ⟨hv0, hv1, hv2⟩ : vSeq rFig 0 = 0 ∧ vSeq rFig 1 = 1 ∧ vSeq rFig 2 = 1 := by
    simp [rFig, vSeq_def]
  have hf0 : (Finset.univ.filter fun k : Fin 3 ↦ k ≤ 0) = {0} := by decide
  have hf1 : (Finset.univ.filter fun k : Fin 3 ↦ k ≤ 1) = {0, 1} := by decide
  ext c; rw [mem_latticePathSet_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, hbd⟩ ↦ ?_, ?_⟩
  · change ∑ j : Fin 3, c j = 0 at hsum; rw [Fin.sum_univ_three] at hsum
    have h0 := hbd 0; have h1 := hbd 1; have h2 := hbd 2
    change -(1 : ℤ) * (vSeq rFig 0 : ℤ) ≤ c 0 ∧ c 0 ≤ (1 : ℤ) * (uSeq rFig 0 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≤ 0), c k at h0
    change -(1 : ℤ) * (vSeq rFig 1 : ℤ) ≤ c 1 ∧ c 1 ≤ (1 : ℤ) * (uSeq rFig 1 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≤ 1), c k at h1
    change -(1 : ℤ) * (vSeq rFig 2 : ℤ) ≤ c 2 ∧ c 2 ≤ (1 : ℤ) * (uSeq rFig 2 : ℤ) ∧
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≤ 2), c k at h2
    rw [hv0, hu0, hf0, Finset.sum_singleton] at h0
    rw [hv1, hu1, hf1, Finset.sum_pair (by decide)] at h1; rw [hv2, hu2] at h2
    norm_num at h0 h1 h2; rw [show c = ![c 0, c 1, c 2] by funext j; fin_cases j <;> rfl]
    rcases (show (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) ∨ (c 0 = 0 ∧ c 1 = 1 ∧ c 2 = -1) ∨
        (c 0 = 1 ∧ c 1 = -1 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 1 = 0 ∧ c 2 = -1) ∨
        (c 0 = 2 ∧ c 1 = -1 ∧ c 2 = -1) by omega) with
      ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> simp [e0, e1, e2]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by decide, fun j ↦ ?_⟩ <;> fin_cases j <;>
      (dsimp only; simp only [hv0, hu0, hv1, hu1, hv2, hu2]; decide)

theorem card_latticePathSet_rFig_one : (latticePathSet rFig 1).card = 5 := by
  rw [latticePathSet_rFig_one]; decide

end Figure11Example

/-! ### 3. Ehrhart Polynomial Existence and Top-Degree Positivity -/

section EhrhartPolynomialAndTopDegree

private lemma basePolytope_eq_latticePolytope {n : ℕ} (S : Finset (Fin n)) :
    ∃ V : Finset (Fin n → ℤ), V.Nonempty ∧
      (schubertMatroid S).basePolytope = LatticePolytope.latticePolytope V := by
  let V : Finset (Fin n → ℤ) := (Finset.univ.filter fun B : Finset (Fin n) ↦ B.GaleLe S).image
    fun B i ↦ if i ∈ B then 1 else 0
  refine ⟨V, ⟨fun i ↦ if i ∈ S then 1 else 0, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.galeLe_iff_card_filter_le S S).mpr ⟨rfl, fun _ ↦ le_rfl⟩⟩, rfl⟩⟩,
    ?_⟩
  rw [Matroid.basePolytope_def, LatticePolytope.latticePolytope_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, V, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, rfl⟩; obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    refine ⟨_, ⟨Bf, (schubertMatroid_isBase_iff S Bf).mp hB, rfl⟩, ?_⟩
    ext i; by_cases hi : i ∈ Bf <;> simp [LatticePolytope.intCast_apply, hi]
  · rintro ⟨_, ⟨Bf, hBf, rfl⟩, rfl⟩
    refine ⟨(Bf : Set (Fin n)), (schubertMatroid_isBase_iff S Bf).mpr hBf, ?_⟩
    ext i; by_cases hi : i ∈ Bf <;> simp [LatticePolytope.intCast_apply, hi]

/-- Every `schubertMatroid S` admits an Ehrhart polynomial of degree `≤ basePolytopeDim`. -/
theorem exists_isEhrhartPoly_schubertMatroid {n : ℕ} (S : Finset (Fin n)) :
    ∃ p : ℝ[X], (schubertMatroid S).IsEhrhartPoly p ∧
      p.natDegree ≤ (schubertMatroid S).basePolytopeDim := by
  obtain ⟨V, hV_ne, hP_eq⟩ := basePolytope_eq_latticePolytope S
  obtain ⟨p, hdeg, heval⟩ := LatticePolytope.exists_ehrhartPoly_latticePolytope hV_ne
  refine ⟨p, fun t ↦ by rw [(heval t).symm, ← hP_eq, Matroid.ehrhartCount_eq_ehrCount], ?_⟩
  rwa [Matroid.basePolytopeDim_eq_affineDim, hP_eq]

/-- Canonical Ehrhart polynomial of `schubertMatroid S`. -/
noncomputable def schubertMatroidEhrhartPoly {n : ℕ} (S : Finset (Fin n)) : ℝ[X] :=
  (exists_isEhrhartPoly_schubertMatroid S).choose

theorem isEhrhartPoly_schubertMatroidEhrhartPoly {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroid S).IsEhrhartPoly (schubertMatroidEhrhartPoly S) :=
  (exists_isEhrhartPoly_schubertMatroid S).choose_spec.1

theorem schubertMatroidEhrhartPoly_eq_iff {n : ℕ} (S : Finset (Fin n)) (p : ℝ[X]) :
    p = schubertMatroidEhrhartPoly S ↔ (schubertMatroid S).IsEhrhartPoly p :=
  ⟨fun h ↦ h ▸ isEhrhartPoly_schubertMatroidEhrhartPoly S,
    fun hp ↦ hp.unique (isEhrhartPoly_schubertMatroidEhrhartPoly S)⟩

theorem natDegree_schubertMatroidEhrhartPoly_le_dim {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroidEhrhartPoly S).natDegree ≤ (schubertMatroid S).basePolytopeDim :=
  (exists_isEhrhartPoly_schubertMatroid S).choose_spec.2

/-- Every `schubertMatroid S` has `basePolytopeDim ≤ n - 1` (`∑ i, x i = S.card`). -/
theorem basePolytopeDim_schubertMatroid_le {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroid S).basePolytopeDim ≤ n - 1 := by
  rw [Matroid.basePolytopeDim_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Submodule.finrank_le _).trans (by simp)
  · let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
    have hsub : vectorSpan ℝ (schubertMatroid S).basePolytope ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [φ, vsub_eq_sub, map_sub, LinearMap.sum_apply, LinearMap.proj_apply,
        Matroid.sum_eq_rank_of_mem_basePolytope hx, Matroid.sum_eq_rank_of_mem_basePolytope hy,
        sub_self]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single ⟨0, hn⟩ r, by simp [φ, Pi.single_apply]⟩,
      finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
    exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Canonical Ehrhart polynomial of `blocksSchubert L`. -/
noncomputable def schubertEhrhartPoly (L : List (ℕ × ℕ)) : ℝ[X] :=
  schubertMatroidEhrhartPoly (blocksSet L)

theorem schubertEhrhartPoly_def (L : List (ℕ × ℕ)) :
    schubertEhrhartPoly L = schubertMatroidEhrhartPoly (blocksSet L) := by
  simp only [schubertEhrhartPoly]

theorem isEhrhartPoly_schubertEhrhartPoly (L : List (ℕ × ℕ)) :
    (blocksSchubert L).IsEhrhartPoly (schubertEhrhartPoly L) := by
  rw [blocksSchubert_def, schubertEhrhartPoly_def]
  exact isEhrhartPoly_schubertMatroidEhrhartPoly (blocksSet L)

theorem schubertEhrhartPoly_eq_iff (L : List (ℕ × ℕ)) (p : ℝ[X]) :
    p = schubertEhrhartPoly L ↔ (blocksSchubert L).IsEhrhartPoly p := by
  rw [blocksSchubert_def, schubertEhrhartPoly_def, schubertMatroidEhrhartPoly_eq_iff]

theorem natDegree_schubertEhrhartPoly_le (L : List (ℕ × ℕ)) :
    (schubertEhrhartPoly L).natDegree ≤ blocksLen L - 1 :=
  (natDegree_schubertMatroidEhrhartPoly_le_dim (blocksSet L)).trans
    (basePolytopeDim_schubertMatroid_le (blocksSet L))

private lemma exists_simplex_dirs {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : V.Nonempty) :
    ∃ (v₀ : Fin n → ℤ) (v : Fin (LatticePolytope.affineDim (LatticePolytope.latticePolytope V)) →
        Fin n → ℤ), v₀ ∈ V ∧ (∀ j, v j ∈ V) ∧
      LinearIndependent ℝ (fun j ↦ LatticePolytope.intCast (v j) - LatticePolytope.intCast v₀) := by
  obtain ⟨v₀, hv₀⟩ := hV; set d := LatticePolytope.affineDim (LatticePolytope.latticePolytope V)
  let s : Set (Fin n → ℝ) := LatticePolytope.intCast '' (V : Set (Fin n → ℤ))
  obtain ⟨b, hbt, hb_span, hb_lin⟩ :=
    exists_linearIndependent ℝ ((fun x ↦ x -ᵥ LatticePolytope.intCast v₀) '' s)
  have : Fintype b := (Set.Finite.subset ((V.finite_toSet.image _).image _) hbt).fintype
  have hd_eq : d = Fintype.card b := by
    have hvs : vectorSpan ℝ (LatticePolytope.latticePolytope V) =
        Submodule.span ℝ (Set.range (Subtype.val : b → Fin n → ℝ)) := by
      rw [LatticePolytope.vectorSpan_latticePolytope,
        vectorSpan_eq_span_vsub_set_right ℝ (⟨v₀, hv₀, rfl⟩ : LatticePolytope.intCast v₀ ∈ s),
        ← hb_span, Subtype.range_coe]
    dsimp only [d]; rw [LatticePolytope.affineDim_def, hvs, finrank_span_eq_card hb_lin]
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hd_eq.symm).symm
  have hmem : ∀ j : Fin d, ∃ w ∈ V,
      LatticePolytope.intCast w - LatticePolytope.intCast v₀ = (e j).1 := fun j ↦ by
    rcases hbt (e j).2 with ⟨_, ⟨w, hwV, rfl⟩, hw_eq⟩
    exact ⟨w, hwV, by simpa [vsub_eq_sub] using hw_eq⟩
  refine ⟨v₀, fun j ↦ (hmem j).choose, hv₀, fun j ↦ (hmem j).choose_spec.1, ?_⟩
  rw [show (fun j ↦ LatticePolytope.intCast ((hmem j).choose) - LatticePolytope.intCast v₀) =
    Subtype.val ∘ e from funext fun j ↦ (hmem j).choose_spec.2]
  exact hb_lin.comp e e.injective

private lemma ehrCount_latticePolytope_pow_lb {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : V.Nonempty) {k : ℕ} (hk : 1 ≤ k)
    (hd_pos : 0 < LatticePolytope.affineDim (LatticePolytope.latticePolytope V)) :
    (k + 1) ^ LatticePolytope.affineDim (LatticePolytope.latticePolytope V) ≤
      LatticePolytope.ehrCount (LatticePolytope.latticePolytope V)
        (LatticePolytope.affineDim (LatticePolytope.latticePolytope V) * k) := by
  set d := LatticePolytope.affineDim (LatticePolytope.latticePolytope V)
  obtain ⟨v₀, v, hv₀, hv, hLin⟩ := exists_simplex_dirs hV
  have hle : ∀ w : Fin d → Fin (k + 1), ∑ j : Fin d, (w j : ℕ) ≤ d * k := fun w ↦ by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j : Fin d ↦ fun _ ↦ Nat.lt_succ_iff.mp (w j).isLt
  let zOf : (Fin d → Fin (k + 1)) → (Fin n → ℤ) := fun w ↦
    ((d * k - ∑ j : Fin d, (w j : ℕ) : ℕ) : ℤ) • v₀ + ∑ j : Fin d, ((w j : ℕ) : ℤ) • v j
  have hz_mem : ∀ w,
      zOf w ∈ LatticePolytope.latticeSet (LatticePolytope.latticePolytope V) (d * k) := fun w ↦ by
    have hq_pos : (0 : ℝ) < ((d * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hk
    let c : Fin (d + 1) → ℝ := Fin.snoc (fun j ↦ ((w j : ℕ) : ℝ) / ((d * k : ℕ) : ℝ))
      (((d * k - ∑ j : Fin d, (w j : ℕ) : ℕ) : ℝ) / ((d * k : ℕ) : ℝ))
    let pts : Fin (d + 1) → (Fin n → ℝ) :=
      Fin.snoc (fun j ↦ LatticePolytope.intCast (v j)) (LatticePolytope.intCast v₀)
    rw [LatticePolytope.mem_latticeSet]; refine ⟨∑ i : Fin (d + 1), c i • pts i, ?_, ?_⟩
    · refine (LatticePolytope.convex_latticePolytope V).sum_mem
        (fun i _ ↦ by rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
          simp only [c, Fin.snoc_castSucc, Fin.snoc_last] <;> positivity) ?_ fun i _ ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa [pts] using LatticePolytope.intCast_mem_latticePolytope (hv j)
        · simpa [pts] using LatticePolytope.intCast_mem_latticePolytope hv₀
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_div, ← add_div, ← Nat.cast_sum,
        ← Nat.cast_add, Nat.add_sub_of_le (hle w), div_self hq_pos.ne']
    · dsimp only; rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]; ext i
      simp only [c, pts, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, LatticePolytope.intCast_apply, zOf, Int.cast_add,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [add_comm, ← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
  have hz_inj : Function.Injective zOf := fun w₁ w₂ hz_eq ↦ by
    have hR : ∀ w : Fin d → Fin (k + 1), LatticePolytope.intCast (zOf w) =
        ((d * k : ℕ) : ℝ) • LatticePolytope.intCast v₀ + ∑ j : Fin d, ((w j : ℕ) : ℝ) •
          (LatticePolytope.intCast (v j) - LatticePolytope.intCast v₀) := fun w ↦ by
      ext i
      simp only [zOf, LatticePolytope.intCast_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        Finset.sum_apply, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Nat.cast_sub (hle w), Nat.cast_sum, Int.cast_sub]
      rw [sub_mul, Finset.sum_mul,
        Finset.sum_congr rfl fun j _ ↦ mul_sub ((w j : ℕ) : ℝ) _ _, Finset.sum_sub_distrib]; ring
    have hc := congrArg LatticePolytope.intCast hz_eq
    rw [hR w₁, hR w₂, add_right_inj] at hc
    have hdiff : ∑ j : Fin d, (((w₁ j : ℕ) : ℝ) - ((w₂ j : ℕ) : ℝ)) •
        (LatticePolytope.intCast (v j) - LatticePolytope.intCast v₀) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hc, sub_self]
    funext j
    have hj := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLin _ hdiff j)
    exact Fin.ext (by exact_mod_cast hj)
  have hfin := LatticePolytope.finite_latticeSet_of_isBounded
    (LatticePolytope.isBounded_latticePolytope V) (d * k)
  rw [LatticePolytope.ehrCount_def, Set.ncard_eq_toFinset_card _ hfin]
  simpa [Finset.card_univ, Fintype.card_fun] using Finset.card_le_card_of_injOn zOf
    (s := (Finset.univ : Finset (Fin d → Fin (k + 1)))) (t := hfin.toFinset)
    (fun w _ ↦ hfin.mem_toFinset.mpr (hz_mem w)) (fun _ _ _ _ h ↦ hz_inj h)

/-- For **every** Schubert matroid `schubertMatroid S`, any Ehrhart polynomial `p` has exact degree
`(schubertMatroid S).basePolytopeDim` and positive top coefficient. -/
theorem isEhrhartPoly_natDegree_and_coeff_pos {n : ℕ} {S : Finset (Fin n)} {p : ℝ[X]}
    (hp : (schubertMatroid S).IsEhrhartPoly p) :
    p.natDegree = (schubertMatroid S).basePolytopeDim ∧
      0 < p.coeff (schubertMatroid S).basePolytopeDim := by
  obtain ⟨V, hV_ne, hP_eq⟩ := basePolytope_eq_latticePolytope S
  set d := (schubertMatroid S).basePolytopeDim
  have hd_eq : d = LatticePolytope.affineDim (LatticePolytope.latticePolytope V) := by
    rw [← hP_eq, ← Matroid.basePolytopeDim_eq_affineDim]
  have hdeg_le : p.natDegree ≤ d :=
    ((schubertMatroidEhrhartPoly_eq_iff S p).mpr hp) ▸ natDegree_schubertMatroidEhrhartPoly_le_dim S
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hdeg0 : p.natDegree = 0 := by omega
    have h0 := hp 0; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at h0 ⊢
    simp only [Polynomial.eval_C, Matroid.ehrhartCount_zero, Nat.cast_one] at h0; simp [hd0, h0]
  · have hcoeff_pos : 0 < p.coeff d := by
      by_contra hle0; push Not at hle0
      let C : ℝ := ∑ m ∈ Finset.range d, |p.coeff m|
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      let Bnd : ℝ := C * ((d : ℕ) : ℝ) ^ (d - 1)
      let k : ℕ := Nat.ceil Bnd + 1
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hBnd_lt : Bnd < (k : ℝ) := by
        have := Nat.le_ceil Bnd; dsimp only [k]; push_cast; linarith
      let x : ℝ := ((d * k : ℕ) : ℝ)
      have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast Nat.mul_pos hd_pos hk1
      have heval_lb : ((k + 1 : ℝ) ^ d) ≤ p.eval x := by
        have hlb := ehrCount_latticePolytope_pow_lb hV_ne hk1 (hd_eq ▸ hd_pos)
        rw [← hd_eq, ← hP_eq, ← Matroid.ehrhartCount_eq_ehrCount] at hlb
        have hp_x := hp (d * k); change p.eval x = _ at hp_x; rw [hp_x]; exact_mod_cast hlb
      have heval_eq : p.eval x =
          (∑ m ∈ Finset.range d, p.coeff m * x ^ m) + p.coeff d * x ^ d := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_le (Nat.lt_succ_self d)),
          Finset.sum_range_succ]
      have hlow : ∑ m ∈ Finset.range d, p.coeff m * x ^ m ≤ C * x ^ (d - 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (by rw [Finset.mem_range] at hm; omega)) (abs_nonneg _))
      have htop : p.coeff d * x ^ d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
      have hx_pow : C * x ^ (d - 1) = Bnd * ((k : ℝ) ^ (d - 1)) := by
        dsimp only [x, Bnd]; push_cast; ring
      have heval_ub : p.eval x ≤ Bnd * ((k + 1 : ℝ) ^ (d - 1)) :=
        (by linarith : p.eval x ≤ C * x ^ (d - 1)).trans (hx_pow ▸ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) (d - 1))
          (mul_nonneg hC_nn (by positivity)))
      have hstrict : Bnd * ((k + 1 : ℝ) ^ (d - 1)) < (k + 1 : ℝ) ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith
    exact ⟨le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne'), hcoeff_pos⟩

/-- Base polytope dimension of a connected Schubert matroid (`2 ≤ n`, `0 ∉ S`, `n - 1 ∈ S`). -/
theorem basePolytopeDim_schubertMatroid_of_zero_notMem_of_last_mem {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (h0 : (⟨0, by omega⟩ : Fin n) ∉ S)
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S) :
    (schubertMatroid S).basePolytopeDim = n - 1 := by
  rw [schubertMatroid_def]
  exact basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem hn h0 hlast

/-- Connected Schubert matroid top-degree specialization
(`p.natDegree = n - 1`, `0 < p.coeff (n - 1)`). -/
theorem isEhrhartPoly_natDegree_eq_sub_one_and_coeff_pos {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (h0 : (⟨0, by omega⟩ : Fin n) ∉ S) (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S) {p : ℝ[X]}
    (hp : (schubertMatroid S).IsEhrhartPoly p) :
    p.natDegree = n - 1 ∧ 0 < p.coeff (n - 1) := by
  obtain ⟨hdeg, hpos⟩ := isEhrhartPoly_natDegree_and_coeff_pos hp
  have hdim := basePolytopeDim_schubertMatroid_of_zero_notMem_of_last_mem hn h0 hlast
  exact ⟨hdeg.trans hdim, hdim ▸ hpos⟩

end EhrhartPolynomialAndTopDegree

end Papers.arxiv_2110_11549
