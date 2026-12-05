module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.StandardRep
public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generic Breakline Position, Universal Approximation, and Domain Witnesses

Formalizes Remark 4.4 (Section 4, lines 804–821) of Dereich and Kassing (`arXiv:2108.05643v1`)
together with concrete intended-domain joint non-vacuity witnesses for all regimes of the minimal
representation classification (Section 3, lines 483–720) and the general-position hyperplane
arrangement hypothesis (Section 4, lines 790–802), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_05643.activeHyperplanes`,
  `Papers.arxiv_2108_05643.not_intersectionDimCond_iff_exists_subset_hyperplane`:
  redundant-intersection characterization of failure of the general-position dimension condition.
- `Papers.arxiv_2108_05643.rawNeuronHyperplane`,
  `Papers.arxiv_2108_05643.activeNeuronIndices`,
  `Papers.arxiv_2108_05643.neuronAffineHyperplane`,
  `Papers.arxiv_2108_05643.ae_neuronBreaklines_generalPosition`,
  `Papers.arxiv_2108_05643.ae_card_activeNeuronIndices_le_two`:
  Lebesgue almost-everywhere non-degeneracy, pairwise distinctness, general-position intersection
  dimension, and sharp active-count bound `\le \min(d_0, n)` for shallow ReLU network breaklines.
- `Papers.arxiv_2108_05643.ae_exists_three_activeBreaklines_dim_three`,
  `Papers.arxiv_2108_05643.not_ae_card_activeNeuronIndices_le_two_dim_three`:
  counterexample in dimension `d_0 = 3` (`n = 3`) showing that `\#\rho` equals `3` at a point for
  Lebesgue almost every network, refuting `\#\rho \le 2` when `d_0, n \ge 3`.
- `Papers.arxiv_2108_05643.continuous_response_uncurry`,
  `Papers.arxiv_2108_05643.responseRestrict`,
  `Papers.arxiv_2108_05643.continuous_responseRestrict`,
  `Papers.arxiv_2108_05643.universal_approx_generalPosition`:
  continuity of `\mathbb{W} \mapsto \mathfrak{N}^{\mathbb{W}}|_K` into `C(K, \mathbb{R})` and
  universal uniform approximation on compact sets by shallow ReLU networks in general position.
- `Papers.arxiv_2108_05643.witness_case_one`,
  `Papers.arxiv_2108_05643.witness_case_two`,
  `Papers.arxiv_2108_05643.witness_case_three_pure`,
  `Papers.arxiv_2108_05643.witness_case_three_mixed`,
  `Papers.arxiv_2108_05643.witness_generalPosition_arrangement`:
  intended-domain joint non-vacuity witnesses on `\mathbb{R}^2` and `\mathbb{R}^3`.

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 4, Remark 4.4 (lines 804–821):
  - Redundant-intersection characterization of Eq. `` (line 805):
    `activeHyperplanes`, `not_intersectionDimCond_iff_exists_subset_hyperplane`.
  - Lebesgue almost-everywhere general position of neuron breaklines (line 807):
    `rawNeuronHyperplane`, `activeNeuronIndices`, `neuronAffineHyperplane`,
    `ae_neuronBreaklines_generalPosition`, `ae_card_activeNeuronIndices_le_two`.
  - Continuity into `C(K, \mathbb{R})` and universal approximation under general position
    (lines 808–821): `continuous_response_uncurry`, `responseRestrict`,
    `continuous_responseRestrict`, `universal_approx_generalPosition`.
- `Parameter_space_arXiv.tex`, Section 3 & Section 4 witnesses (lines 483–720, 790–802):
  `witness_case_one`, `witness_case_two`, `witness_case_three_pure`, `witness_case_three_mixed`,
  `witness_generalPosition_arrangement`.

## Formalization Notes

In `Parameter_space_arXiv.tex` (`arXiv:2108.05643v1`), Section 4, Remark 4.4 (line 807), the
parenthetical sentence states that for Lebesgue almost every `\mathbb{W}` in
`\mathcal{W}^{d_0,n,1}`, the active-breakline count `\#\rho(x)` is bounded by `2`. While valid
whenever `d_0 \le 2` or `n \le 2` (`ae_card_activeNeuronIndices_le_two`), for `d_0 \ge 3` and
`n \ge 3` generic `d_0`-tuples of hyperplanes in `\mathbb{R}^{d_0}` meet in a point: for `d_0 = 3`
and `n = 3`, Lebesgue almost every `\mathbb{W} \in \mathcal{W}^{3,3,1}` is non-degenerate with
linearly independent incoming weights and admits `x \in \mathbb{R}^3` with `\#\rho(x) = 3`
(`ae_exists_three_activeBreaklines_dim_three`, `not_ae_card_activeNeuronIndices_le_two_dim_three`).
The sharp dimension-general bound proved in `ae_neuronBreaklines_generalPosition` is
`\#\rho(x) \le \min(d_0, n)`.
-/

public section

open Function MeasureTheory MeasureTheory.Measure Module Set Topology
open scoped Affine InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Redundant-intersection characterization of general position -/

/-- Set `\rho(x) = \{j \in \{1, \dots, n\} : x \in S_j\}` of indices of hyperplanes in `S`
containing `x` (Section 4, line 797). -/
noncomputable def activeHyperplanes {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
    (x : InputSpace d₀) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ x ∈ (S j : Set (InputSpace d₀))

@[simp]
theorem mem_activeHyperplanes_iff {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {x : InputSpace d₀} {j : Fin n} :
    j ∈ activeHyperplanes S x ↔ x ∈ (S j : Set (InputSpace d₀)) := by
  classical
  simp [activeHyperplanes]

/-- When `x` belongs to every `S j` for `j \in I`, the `vectorSpan` of `\bigcap_{j \in I} S_j`
equals the intersection `\bigsqcap_{j \in I} \mathrm{dir}(S_j)` of their direction submodules. -/
private lemma vectorSpan_biInter_eq_iInf_direction {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
    {I : Finset (Fin n)} {x : InputSpace d₀}
    (hx : ∀ j ∈ I, x ∈ (S j : Set (InputSpace d₀))) :
    vectorSpan ℝ (⋂ j ∈ I, (S j : Set (InputSpace d₀))) =
      ⨅ j ∈ I, (S j).direction := by
  have hx_mem : x ∈ ⋂ j ∈ I, (S j : Set (InputSpace d₀)) :=
    Set.mem_iInter₂.mpr fun j hj ↦ hx j hj
  have hmem_iff : ∀ y : InputSpace d₀,
      y ∈ (⋂ j ∈ I, (S j : Set (InputSpace d₀))) ↔
        y -ᵥ x ∈ ⨅ j ∈ I, (S j).direction := fun y ↦ by
    simp only [Set.mem_iInter, Submodule.mem_iInf]
    refine forall₂_congr fun j hj ↦ ?_
    have hxj : x ∈ (S j).1 := hx j hj
    exact ((S j).1.vsub_right_mem_direction_iff_mem hxj y).symm
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have h₁ : y₁ - x ∈ ⨅ j ∈ I, (S j).direction := (hmem_iff y₁).mp hy₁
    have h₂ : y₂ - x ∈ ⨅ j ∈ I, (S j).direction := (hmem_iff y₂).mp hy₂
    change y₁ - y₂ ∈ ⨅ j ∈ I, (S j).direction
    have heq : y₁ - y₂ = (y₁ - x) - (y₂ - x) := by abel
    rw [heq]
    exact Submodule.sub_mem _ h₁ h₂
  · intro w hw
    have hwx : w + x ∈ ⋂ j ∈ I, (S j : Set (InputSpace d₀)) := by
      rw [hmem_iff]
      simpa [vsub_eq_sub] using hw
    have hv : (w + x) -ᵥ x ∈ vectorSpan ℝ (⋂ j ∈ I, (S j : Set (InputSpace d₀))) :=
      vsub_mem_vectorSpan ℝ hwx hx_mem
    simpa [vsub_eq_sub] using hv

/-- Intersecting a submodule `W \le \mathbb{R}^{d_0}` with a hyperplane direction `H.direction`
drops `finrank` by `0` if `W \le H.direction`, and by `1` otherwise. -/
private lemma finrank_inf_hyperplane_direction {d₀ : ℕ}
    (W : Submodule ℝ (InputSpace d₀))
    (H : HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    (W ≤ H.direction ∧ Module.finrank ℝ ↥(W ⊓ H.direction) = Module.finrank ℝ W) ∨
      (¬ W ≤ H.direction ∧
        Module.finrank ℝ ↥(W ⊓ H.direction) + 1 = Module.finrank ℝ W) := by
  by_cases hle : W ≤ H.direction
  · exact Or.inl ⟨hle, by rw [inf_eq_left.mpr hle]⟩
  · right
    refine ⟨hle, ?_⟩
    have hsup : W ⊔ H.direction = ⊤ := by
      have hlt : H.direction < W ⊔ H.direction :=
        lt_of_le_of_ne le_sup_right fun hEq ↦ hle (le_sup_left.trans hEq.symm.le)
      exact H.isCoatom_direction.2 _ hlt
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W H.direction
    have hH := H.finrank_direction_add_one
    have hd₀ : Module.finrank ℝ (InputSpace d₀) = d₀ := finrank_euclideanSpace_fin
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ (InputSpace d₀)) = d₀ := by
      rw [finrank_top, hd₀]
    rw [hsup, htop] at hmod
    rw [hd₀] at hH
    omega

/-- Prefix filtration dimension characterization along `T : Fin m → AffineHyperplane`:
`(finrank (⨅_{t < m} (T t).direction) : ℤ) = d₀ - m` iff no step `t : Fin m` satisfies
`(⨅_{s < t} (T s).direction) ≤ (T t).direction`. -/
private lemma finrank_iInf_direction_eq_sub_iff {d₀ m : ℕ}
    (T : Fin m → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    ((Module.finrank ℝ ↥(⨅ t : Fin m, (T t).direction) : ℤ) = (d₀ : ℤ) - (m : ℤ)) ↔
      ∀ r : Fin m,
        ¬ (⨅ (s : Fin m) (_ : s.1 < r.1), (T s).direction) ≤ (T r).direction := by
  let P : ℕ → Submodule ℝ (InputSpace d₀) := fun k ↦
    ⨅ (s : Fin m) (_ : s.1 < k), (T s).direction
  have hP0 : P 0 = ⊤ := by simp [P]
  have hPm : P m = ⨅ t : Fin m, (T t).direction := by
    ext v
    simp only [P, Submodule.mem_iInf]
    exact ⟨fun h t ↦ h t t.2, fun h t _ ↦ h t⟩
  have hP_succ : ∀ (k : ℕ) (hk : k < m), P (k + 1) = P k ⊓ (T ⟨k, hk⟩).direction := by
    intro k hk
    ext v
    simp only [P, Submodule.mem_inf, Submodule.mem_iInf]
    refine ⟨fun h ↦ ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
      fun ⟨h1, h2⟩ s hs ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · exact h1 s hlt
    · have hs_eq : s = ⟨k, hk⟩ := Fin.ext heq
      rwa [hs_eq]
  have hstep : ∀ (k : ℕ) (hkm : k ≤ m),
      (d₀ : ℤ) - (k : ℤ) ≤ (Module.finrank ℝ ↥(P k) : ℤ) ∧
        (((Module.finrank ℝ ↥(P k) : ℤ) = (d₀ : ℤ) - (k : ℤ)) ↔
          ∀ (r : ℕ) (hr : r < k), ¬ P r ≤ (T ⟨r, lt_of_lt_of_le hr hkm⟩).direction) := by
    intro k
    induction k with
    | zero =>
      intro _
      have htop : Module.finrank ℝ ↥(P 0) = d₀ := by
        rw [hP0, finrank_top, finrank_euclideanSpace_fin]
      rw [htop]
      simp
    | succ k ih =>
      intro hk_succ
      have hk : k ≤ m := Nat.le_of_succ_le hk_succ
      have hlt : k < m := hk_succ
      obtain ⟨hle_prev, hiff_prev⟩ := ih hk
      rw [hP_succ k hlt]
      rcases finrank_inf_hyperplane_direction (P k) (T ⟨k, hlt⟩) with ⟨hsub, heq⟩ | ⟨hnsub, hdrop⟩
      · rw [heq]
        refine ⟨by omega, ⟨fun hEq ↦ ?_, fun hForall ↦ ?_⟩⟩
        · exfalso; omega
        · exact False.elim (hForall k (Nat.lt_succ_self k) hsub)
      · have hcast : (Module.finrank ℝ ↥(P k ⊓ (T ⟨k, hlt⟩).direction) : ℤ) =
            (Module.finrank ℝ ↥(P k) : ℤ) - 1 := by omega
        rw [hcast]
        refine ⟨by omega, ?_⟩
        have hEq_iff : ((Module.finrank ℝ ↥(P k) : ℤ) - 1 = (d₀ : ℤ) - ↑(k + 1)) ↔
            (Module.finrank ℝ ↥(P k) : ℤ) = (d₀ : ℤ) - (k : ℤ) := by omega
        rw [hEq_iff, hiff_prev]
        refine ⟨fun hPrev r hr ↦ ?_, fun hAll r hr ↦ hAll r (Nat.lt_succ_of_lt hr)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | rfl
        · exact hPrev r hrk
        · exact hnsub
  rw [← hPm]
  refine (hstep m le_rfl).2.trans ?_
  exact ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩

/-- Remark 4.4 (Section 4, line 805): a family of affine hyperplanes `S_1, \dots, S_n` in
`\mathbb{R}^{d_0}` fails to satisfy the intersection dimension condition
`\dim(\bigcap_{j \in \rho(x)} S_j) = d_0 - \#\rho(x)` for all `x` with `\rho(x) \neq \emptyset`
if and only if there exist `k \ge 1` and strictly increasing indices `j_1 < \dots < j_k` such that
`\emptyset \neq S_{j_1} \cap \dots \cap S_{j_{k-1}} \subseteq S_{j_k}`. -/
theorem not_intersectionDimCond_iff_exists_subset_hyperplane {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    ¬ (∀ x : InputSpace d₀, (activeHyperplanes S x).Nonempty →
        (Module.finrank ℝ
          (vectorSpan ℝ (⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace d₀)))) : ℤ) =
          (d₀ : ℤ) - ((activeHyperplanes S x).card : ℤ)) ↔
      ∃ (k : ℕ) (hk : 1 ≤ k) (j : Fin k → Fin n),
        StrictMono j ∧
        (⋂ m : Fin (k - 1),
          (S (j ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩) :
            Set (InputSpace d₀))).Nonempty ∧
        (⋂ m : Fin (k - 1),
          (S (j ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩) :
            Set (InputSpace d₀))) ⊆
          (S (j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : Set (InputSpace d₀)) := by
  classical
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · push Not at hnot
    obtain ⟨x, hne, hdim_ne⟩ := hnot
    let I := activeHyperplanes S x
    let m := I.card
    let e : Fin m ≃o I := I.orderIsoOfFin rfl
    let g : Fin m → Fin n := fun t ↦ (e t).1
    have hg_mono : StrictMono g := fun a b hab ↦ e.strictMono hab
    have hxI : ∀ j ∈ I, x ∈ (S j : Set (InputSpace d₀)) :=
      fun _ hj ↦ mem_activeHyperplanes_iff.mp hj
    have hvspan : vectorSpan ℝ (⋂ j ∈ I, (S j : Set (InputSpace d₀))) =
        ⨅ t : Fin m, (S (g t)).direction := by
      rw [vectorSpan_biInter_eq_iInf_direction S hxI]
      ext v
      simp only [Submodule.mem_iInf]
      refine ⟨fun h t ↦ h (g t) (e t).2, fun h j hj ↦ ?_⟩
      simpa [g] using h (e.symm ⟨j, hj⟩)
    rw [hvspan] at hdim_ne
    have hfail := mt (finrank_iInf_direction_eq_sub_iff (fun t ↦ S (g t))).mpr hdim_ne
    push Not at hfail
    obtain ⟨r, hr_le⟩ := hfail
    refine ⟨r.1 + 1, Nat.succ_le_succ (Nat.zero_le r.1),
      fun t ↦ g ⟨t.1, Nat.lt_of_lt_of_le t.2 r.2⟩,
      fun a b hab ↦ hg_mono hab, ⟨x, ?_⟩, fun y hy ↦ ?_⟩
    · refine Set.mem_iInter.mpr fun t ↦ ?_
      exact hxI _ (e ⟨t.1, Nat.lt_trans t.2 r.2⟩).2
    · have hxr : x ∈ (S (g r)).1 := hxI (g r) (e r).2
      have hy_dir : y -ᵥ x ∈ ⨅ (s : Fin m) (_ : s.1 < r.1), (S (g s)).direction := by
        simp only [Submodule.mem_iInf]
        intro s hs
        have hys_set : y ∈ (S (g s) : Set (InputSpace d₀)) := Set.mem_iInter.mp hy ⟨s.1, hs⟩
        have hys : y ∈ (S (g s)).1 := hys_set
        have hxs : x ∈ (S (g s)).1 := hxI (g s) (e s).2
        exact ((S (g s)).1.vsub_right_mem_direction_iff_mem hxs y).mpr hys
      have hyr_dir : y -ᵥ x ∈ (S (g r)).direction := hr_le hy_dir
      have hyr : y ∈ (S (g r)).1 :=
        ((S (g r)).1.vsub_right_mem_direction_iff_mem hxr y).mp hyr_dir
      exact hyr
  · rintro ⟨k, hk, j, hj_mono, ⟨x, hx_inter⟩, hsub⟩ hcond
    have hxk : x ∈ (S (j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : Set (InputSpace d₀)) :=
      hsub hx_inter
    let I := activeHyperplanes S x
    have hj_mem : ∀ t : Fin k, j t ∈ I := fun t ↦ by
      rw [mem_activeHyperplanes_iff]
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt t.2) with hlt | heq
      · exact Set.mem_iInter.mp hx_inter ⟨t.1, hlt⟩
      · have ht : t = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext heq
        rwa [ht]
    have hIne : I.Nonempty := ⟨j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, hj_mem _⟩
    have hdim_eq := hcond x hIne
    let m := I.card
    let e : Fin m ≃o I := I.orderIsoOfFin rfl
    let g : Fin m → Fin n := fun t ↦ (e t).1
    have hg_mono : StrictMono g := fun a b hab ↦ e.strictMono hab
    have hxI : ∀ i ∈ I, x ∈ (S i : Set (InputSpace d₀)) :=
      fun _ hi ↦ mem_activeHyperplanes_iff.mp hi
    have hvspan : vectorSpan ℝ (⋂ i ∈ I, (S i : Set (InputSpace d₀))) =
        ⨅ t : Fin m, (S (g t)).direction := by
      rw [vectorSpan_biInter_eq_iInf_direction S hxI]
      ext v
      simp only [Submodule.mem_iInf]
      refine ⟨fun h t ↦ h (g t) (e t).2, fun h i hi ↦ ?_⟩
      simpa [g] using h (e.symm ⟨i, hi⟩)
    rw [hvspan] at hdim_eq
    have hall := (finrank_iInf_direction_eq_sub_iff (fun t ↦ S (g t))).mp hdim_eq
    let tLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let r : Fin m := e.symm ⟨j tLast, hj_mem tLast⟩
    have hgr : g r = j tLast := by simp [g, r]
    refine hall r (fun w hw ↦ ?_)
    have hwx_inter : w + x ∈ ⋂ u : Fin (k - 1),
        (S (j ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.sub_le k 1)⟩) : Set (InputSpace d₀)) := by
      refine Set.mem_iInter.mpr fun u ↦ ?_
      let tu : Fin k := ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.sub_le k 1)⟩
      let su : Fin m := e.symm ⟨j tu, hj_mem tu⟩
      have hgsu : g su = j tu := by simp [g, su]
      have htu_lt : tu < tLast := Nat.lt_of_lt_of_eq u.2 rfl
      have hsu_lt : su < r := hg_mono.lt_iff_lt.mp (by rw [hgsu, hgr]; exact hj_mono htu_lt)
      have hw_su : w ∈ (S (g su)).direction := by
        simp only [Submodule.mem_iInf] at hw
        exact hw su hsu_lt
      have hx_su : x ∈ (S (g su)).1 := hxI (g su) (e su).2
      have hwx_su : w + x ∈ (S (g su)).1 := by
        rw [← (S (g su)).1.vsub_right_mem_direction_iff_mem hx_su (w + x)]
        simpa [vsub_eq_sub] using hw_su
      have hwx_set : w + x ∈ (S (g su) : Set (InputSpace d₀)) := hwx_su
      rwa [hgsu] at hwx_set
    have hwx_last : w + x ∈ (S (g r)).1 := by
      have hmem : w + x ∈ (S (j tLast) : Set (InputSpace d₀)) := hsub hwx_inter
      rwa [hgr]
    have hx_last : x ∈ (S (g r)).1 := by
      rwa [hgr]
    have hw_last := ((S (g r)).1.vsub_right_mem_direction_iff_mem hx_last (w + x)).mpr hwx_last
    simpa [vsub_eq_sub] using hw_last

/-! ### Lebesgue almost-everywhere general position of neuron breaklines -/

/-- Zero locus `\{x \in \mathbb{R}^{d_0} : w_j^1 \cdot x + b_j^1 = 0\}` of the `j`-th hidden
neuron of `\mathbb{W} \in \mathcal{W}^{d_0, n, 1}`. -/
def rawNeuronHyperplane {d₀ n : ℕ} (W : ParamSpace d₀ n) (j : Fin n) : Set (InputSpace d₀) :=
  {x | ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0}

@[simp]
theorem mem_rawNeuronHyperplane_iff {d₀ n : ℕ} {W : ParamSpace d₀ n} {j : Fin n}
    {x : InputSpace d₀} :
    x ∈ rawNeuronHyperplane W j ↔ ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0 := by
  rfl

/-- Set `\rho(x) = \{j \in \{1, \dots, n\} : w_j^1 \cdot x + b_j^1 = 0\}` of hidden neurons of
`\mathbb{W}` whose breakline locus contains `x`. -/
noncomputable def activeNeuronIndices {d₀ n : ℕ}
    (W : ParamSpace d₀ n) (x : InputSpace d₀) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0

@[simp]
theorem mem_activeNeuronIndices_iff {d₀ n : ℕ} {W : ParamSpace d₀ n}
    {x : InputSpace d₀} {j : Fin n} :
    j ∈ activeNeuronIndices W x ↔ ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0 := by
  classical
  simp [activeNeuronIndices]

private lemma innerLinearMap_ne_zero {d₀ : ℕ} {w : InputSpace d₀} (hw : w ≠ 0) :
    (innerSL ℝ w).toLinearMap ≠ 0 := by
  intro h0
  have hself : ⟪w, w⟫_ℝ = 0 := LinearMap.congr_fun h0 w
  exact hw (inner_self_eq_zero.mp hself)

/-- Bundled affine hyperplane `S_j = \{x \in \mathbb{R}^{d_0} : w_j^1 \cdot x + b_j^1 = 0\}` of
the `j`-th hidden neuron of a non-degenerate network `\mathbb{W}` (Remark 4.4, line 807). -/
noncomputable def neuronAffineHyperplane {d₀ n : ℕ}
    (W : ParamSpace d₀ n) (hW : IsNonDegenerate W) (j : Fin n) :
    HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀) :=
  HyperplaneArrangement.AffineHyperplane.mkOfDual
    (innerLinearMap_ne_zero (isNonDegenerate_iff.mp hW j).2) (-W.2.1 j)

@[simp]
theorem mem_neuronAffineHyperplane_iff {d₀ n : ℕ}
    {W : ParamSpace d₀ n} {hW : IsNonDegenerate W} {j : Fin n} {x : InputSpace d₀} :
    x ∈ neuronAffineHyperplane W hW j ↔ ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0 := by
  rw [neuronAffineHyperplane, HyperplaneArrangement.AffineHyperplane.mem_mkOfDual_iff]
  change ⟪W.1 j, x⟫_ℝ = -W.2.1 j ↔ ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp]
theorem coe_neuronAffineHyperplane {d₀ n : ℕ}
    (W : ParamSpace d₀ n) (hW : IsNonDegenerate W) (j : Fin n) :
    (neuronAffineHyperplane W hW j : Set (InputSpace d₀)) = rawNeuronHyperplane W j := by
  ext x
  exact mem_neuronAffineHyperplane_iff

@[simp]
theorem activeHyperplanes_neuronAffineHyperplane {d₀ n : ℕ}
    (W : ParamSpace d₀ n) (hW : IsNonDegenerate W) (x : InputSpace d₀) :
    activeHyperplanes (neuronAffineHyperplane W hW) x = activeNeuronIndices W x := by
  ext j
  simp

/-- Compatibility of `neuronAffineHyperplane` with `breaklineHyperplane` of `neuronBreakline`
for any orientation cone `O`. -/
theorem coe_neuronAffineHyperplane_eq_breaklineHyperplane {d₀ n : ℕ}
    (O : OrientationCone d₀) (W : ParamSpace d₀ n) (hW : IsNonDegenerate W) (j : Fin n) :
    (neuronAffineHyperplane W hW j : Set (InputSpace d₀)) =
      breaklineHyperplane (neuronBreakline O W j) := by
  ext x
  rw [SetLike.mem_coe, mem_neuronAffineHyperplane_iff, mem_breaklineHyperplane_iff,
    neuronBreakline_apply, OrientationCone.posNormal_def, OrientationCone.offsetOf_def,
    real_inner_smul_left]
  have hw : W.1 j ≠ 0 := (isNonDegenerate_iff.mp hW j).2
  have hor : O.orient (W.1 j) ≠ 0 := by
    rcases O.orient_eq_one_or_neg_one hw with h | h <;> simp [h]
  have hc : O.orient (W.1 j) / ‖W.1 j‖ ≠ 0 := div_ne_zero hor (norm_ne_zero_iff.mpr hw)
  constructor
  · intro hsum
    have hEq : ⟪W.1 j, x⟫_ℝ = -W.2.1 j := by linarith
    rw [hEq]
    ring
  · intro hEq
    have hmul : (O.orient (W.1 j) / ‖W.1 j‖) * (⟪W.1 j, x⟫_ℝ + W.2.1 j) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc

/-- `neuronAffineHyperplane W hW` is injective iff `neuronBreakline O W` is injective. -/
theorem injective_neuronAffineHyperplane_iff_neuronBreakline {d₀ n : ℕ}
    (O : OrientationCone d₀) (W : ParamSpace d₀ n) (hW : IsNonDegenerate W) :
    Function.Injective (neuronAffineHyperplane W hW) ↔
      Function.Injective (neuronBreakline O W) := by
  refine ⟨fun hinj i j hij ↦ hinj ?_, fun hinj i j hij ↦ hinj ?_⟩
  · apply SetLike.coe_injective
    rw [coe_neuronAffineHyperplane_eq_breaklineHyperplane O,
      coe_neuronAffineHyperplane_eq_breaklineHyperplane O, hij]
  · have hni : (neuronBreakline O W i).1 ∈ O.unitSphere := by
      rw [neuronBreakline_apply]
      exact O.posNormal_mem_unitSphere (isNonDegenerate_iff.mp hW i).2
    have hnj : (neuronBreakline O W j).1 ∈ O.unitSphere := by
      rw [neuronBreakline_apply]
      exact O.posNormal_mem_unitSphere (isNonDegenerate_iff.mp hW j).2
    apply eq_of_breaklineHyperplane_eq O hni hnj
    rw [← coe_neuronAffineHyperplane_eq_breaklineHyperplane O W hW,
      ← coe_neuronAffineHyperplane_eq_breaklineHyperplane O W hW, hij]

private lemma isOpenPosMeasure_prod {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    [IsOpenPosMeasure μ] [IsOpenPosMeasure ν] :
    IsOpenPosMeasure (μ.prod ν) := by
  refine ⟨fun U hU ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
  obtain ⟨s, t, hs, ht, ha, hb, hst⟩ := isOpen_prod_iff.mp hU a b hab
  have hpos : (μ.prod ν) (s ×ˢ t) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero (hs.measure_ne_zero μ ⟨a, ha⟩) (ht.measure_ne_zero ν ⟨b, hb⟩)
  exact fun h0 ↦ hpos (measure_mono_null hst h0)

private lemma isOpenPosMeasure_pi {n : ℕ} {α : Fin n → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, IsOpenPosMeasure (μ i)] :
    IsOpenPosMeasure (Measure.pi μ) := by
  refine ⟨fun U hU ⟨f, hf⟩ ↦ ?_⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, t, ht_open, hsub⟩ := hU f hf
  classical
  let s : ∀ i : Fin n, Set (α i) := fun i ↦ if i ∈ I then t i else Set.univ
  have hs_open : ∀ i, IsOpen (s i) := fun i ↦ by
    dsimp only [s]; split_ifs with hi
    · exact (ht_open i hi).1
    · exact isOpen_univ
  have hfs : ∀ i, f i ∈ s i := fun i ↦ by
    dsimp only [s]; split_ifs with hi
    · exact (ht_open i hi).2
    · trivial
  have hpi_sub : Set.pi Set.univ s ⊆ U := by
    intro g hg
    apply hsub
    intro i hi
    have hgi := hg i (Set.mem_univ i)
    simp only [Finset.mem_coe] at hi
    simpa [s, hi] using hgi
  have hpos : Measure.pi μ (Set.pi Set.univ s) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (hs_open i).measure_ne_zero (μ i) ⟨f i, hfs i⟩
  exact fun h0 ↦ hpos (measure_mono_null hpi_sub h0)

private lemma isOpenPosMeasure_paramSpace (d₀ n : ℕ) :
    IsOpenPosMeasure (volume : Measure (ParamSpace d₀ n)) := by
  have : IsOpenPosMeasure (volume : Measure (Fin n → InputSpace d₀)) :=
    isOpenPosMeasure_pi fun _ ↦ volume
  have : IsOpenPosMeasure (volume : Measure (Fin n → ℝ)) :=
    isOpenPosMeasure_pi fun _ ↦ volume
  have : IsOpenPosMeasure ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
    isOpenPosMeasure_prod volume volume
  have : IsOpenPosMeasure ((volume : Measure (Fin n → ℝ)).prod
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))) :=
    isOpenPosMeasure_prod volume _
  exact isOpenPosMeasure_prod volume _

/-- A set of parameters `p : P` admitting a solution `x : X` to a continuous equation
`F (p, x) = y₀` on a proper normed space `X` is a countable union of closed sets, hence Borel
measurable. -/
private lemma measurableSet_exists_apply_eq {P X Y : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [SeminormedAddCommGroup X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (F : P × X → Y) (hF : Continuous F) (y₀ : Y) :
    MeasurableSet {p : P | ∃ x : X, F (p, x) = y₀} := by
  have hEq : {p : P | ∃ x : X, F (p, x) = y₀} =
      ⋃ N : ℕ, {p : P | ∃ x ∈ Metric.closedBall (0 : X) N, F (p, x) = y₀} := by
    ext p
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    exact ⟨N, x, by simpa [Metric.mem_closedBall, dist_zero_right] using hN, hx⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun N ↦ ?_
  let K : Set X := Metric.closedBall (0 : X) N
  have hK : IsCompact K := isCompact_closedBall (0 : X) N
  have hClosed : IsClosed {p : P | ∃ x ∈ K, F (p, x) = y₀} := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
    have hp₀' : ∀ x : ↥K, F (p₀, x.1) ≠ y₀ := fun x hEq0 ↦ hp₀ ⟨x.1, x.2, hEq0⟩
    have hW_open : IsOpen (F ⁻¹' ({y₀}ᶜ)) := isClosed_singleton.isOpen_compl.preimage hF
    have hcov : ∀ x : ↥K,
        ∃ (U : Set P) (V : Set X),
          IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ x.1 ∈ V ∧ U ×ˢ V ⊆ F ⁻¹' ({y₀}ᶜ) := fun x ↦
      isOpen_prod_iff.mp hW_open p₀ x.1 (hp₀' x)
    choose U V hU_open hV_open hpU hxV hUV using hcov
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover V hV_open
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩)
    refine ⟨⋂ x ∈ t, U x, ?_, isOpen_biInter_finset fun x _ ↦ hU_open x,
      Set.mem_iInter₂.mpr fun x _ ↦ hpU x⟩
    intro p hp ⟨y, hyK, hFpy⟩
    obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht_cov hyK)
    have hpUx : p ∈ U x := Set.mem_iInter₂.mp hp x hxt
    exact hUV x ⟨hpUx, hyV⟩ hFpy
  exact hClosed.measurableSet

/-- When `j₀ \notin I` and `I.card < d₀`, for Lebesgue almost every `W₁ : Fin n → InputSpace d₀`,
`W₁ j₀` does not lie in the span of `\{W₁ i : i \in I\}`. -/
private lemma ae_notMem_span_of_notMem {d₀ n : ℕ} {I : Finset (Fin n)} {j₀ : Fin n}
    (hj₀ : j₀ ∉ I) (hcard : I.card < d₀) :
    ∀ᵐ W₁ ∂(volume : Measure (Fin n → InputSpace d₀)),
      W₁ j₀ ∉ Submodule.span ℝ (Set.range fun i : ↥I ↦ W₁ i.1) := by
  rcases n with _ | m
  · exact j₀.elim0
  · classical
    let K : Finset (Fin m) := Finset.univ.filter fun k ↦ j₀.succAbove k ∈ I
    have hK_card : K.card ≤ I.card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ j₀.succAbove k)
        (fun k hk ↦ (Finset.mem_filter.mp hk).2) ?_
      intro k₁ _ k₂ _ hEq
      exact Fin.succAbove_right_injective hEq
    let badSwap : Set ((Fin m → InputSpace d₀) × InputSpace d₀) :=
      {q | ∃ c : ↥K → ℝ, q.2 - ∑ k : ↥K, c k • q.1 k.1 = 0}
    have hbad_meas : MeasurableSet badSwap :=
      measurableSet_exists_apply_eq
        (fun q : ((Fin m → InputSpace d₀) × InputSpace d₀) × (↥K → ℝ) ↦
          q.1.2 - ∑ k : ↥K, q.2 k • q.1.1 k.1) (by fun_prop) 0
    have hae_swap : ∀ᵐ q ∂((volume : Measure (Fin m → InputSpace d₀)).prod
        (volume : Measure (InputSpace d₀))), q ∈ badSwapᶜ := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hbad_meas.compl]
      refine Filter.Eventually.of_forall fun w ↦ ?_
      let V : Submodule ℝ (InputSpace d₀) :=
        Submodule.span ℝ (Set.range fun k : ↥K ↦ w k.1)
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        have hfr_top : Module.finrank ℝ V = d₀ := by
          rw [htop, finrank_top, finrank_euclideanSpace_fin]
        have hfr_le : Module.finrank ℝ V ≤ K.card := by
          have h1 := finrank_span_le_card (R := ℝ) (Set.range fun k : ↥K ↦ w k.1)
          have h2 : (Set.range fun k : ↥K ↦ w k.1).toFinset.card ≤ Fintype.card ↥K := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
          rw [Fintype.card_coe] at h2
          exact h1.trans h2
        omega
      have hnull : (volume : Measure (InputSpace d₀)) (V : Set (InputSpace d₀)) = 0 :=
        Measure.addHaar_submodule volume V hV_ne_top
      have hae_V : ∀ᵐ u ∂(volume : Measure (InputSpace d₀)), u ∉ V := by
        rw [ae_iff]
        simpa using hnull
      change ∀ᵐ u ∂(volume : Measure (InputSpace d₀)), (w, u) ∈ badSwapᶜ
      filter_upwards [hae_V] with u hu ⟨c, hc⟩
      apply hu
      dsimp only at hc
      rw [sub_eq_zero.mp hc]
      refine Submodule.sum_mem V fun k _ ↦ Submodule.smul_mem V (c k) ?_
      exact Submodule.subset_span ⟨k, rfl⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ InputSpace d₀) j₀
    have hmp : MeasurePreserving (Prod.swap ∘ e) volume
        ((volume : Measure (Fin m → InputSpace d₀)).prod (volume : Measure (InputSpace d₀))) :=
      Measure.measurePreserving_swap.comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ InputSpace d₀) j₀)
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_swap] with W₁ hW₁ hmem
    have hrange : (Set.range fun i : ↥I ↦ W₁ i.1) =
        Set.range fun k : ↥K ↦ W₁ (j₀.succAbove k.1) := by
      ext v
      simp only [Set.mem_range, Subtype.exists]
      refine ⟨fun ⟨i, hiI, hEq⟩ ↦ ?_, fun ⟨k, hkK, hEq⟩ ↦
        ⟨j₀.succAbove k, (Finset.mem_filter.mp hkK).2, hEq⟩⟩
      have hij₀ : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hiI)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij₀
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hiI⟩, hEq⟩
    rw [hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hW₁
    refine ⟨fun k ↦ c k, ?_⟩
    have hsum : (c.sum fun k r ↦ r • W₁ (j₀.succAbove k.1)) =
        ∑ k : ↥K, c k • W₁ (j₀.succAbove k.1) :=
      Finsupp.sum_fintype c _ (fun _ ↦ zero_smul ℝ _)
    rw [hsum] at hc
    change W₁ j₀ - ∑ k : ↥K, c k • W₁ (j₀.succAbove k.1) = 0
    exact sub_eq_zero.mpr hc.symm

/-- For every `I : Finset (Fin n)` with `I.card ≤ d₀`, `(W₁ i)_{i \in I}` is linearly independent
for Lebesgue almost every `W₁ : Fin n → InputSpace d₀`. -/
private lemma ae_linearIndependent_of_card_le {d₀ n : ℕ} {I : Finset (Fin n)}
    (hI : I.card ≤ d₀) :
    ∀ᵐ W₁ ∂(volume : Measure (Fin n → InputSpace d₀)),
      LinearIndependent ℝ (fun i : ↥I ↦ W₁ i.1) := by
  classical
  have hall : ∀ i : ↥I, ∀ᵐ W₁ ∂(volume : Measure (Fin n → InputSpace d₀)),
      W₁ i.1 ∉ Submodule.span ℝ (Set.range fun k : ↥(I.erase i.1) ↦ W₁ k.1) := fun i ↦ by
    have herase : (I.erase i.1).card < d₀ := by
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
      rw [Finset.card_erase_of_mem i.2]
      omega
    exact ae_notMem_span_of_notMem (Finset.notMem_erase i.1 I) herase
  rw [← Filter.eventually_all] at hall
  filter_upwards [hall] with W₁ hW₁
  rw [linearIndependent_iff_notMem_span]
  intro i hmem
  apply hW₁ i
  have himg : ((fun k : ↥I ↦ W₁ k.1) '' (Set.univ \ {i})) =
      Set.range fun k : ↥(I.erase i.1) ↦ W₁ k.1 := by
    ext v
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Set.mem_range, Subtype.exists, Finset.mem_erase]
    refine ⟨fun ⟨k, hkI, hne, hEq⟩ ↦ ⟨k, ⟨fun hk_eq ↦ hne (Subtype.ext hk_eq), hkI⟩, hEq⟩,
      fun ⟨k, ⟨hne, hkI⟩, hEq⟩ ↦ ⟨k, hkI, fun hsub ↦ hne (congrArg Subtype.val hsub), hEq⟩⟩
  rwa [himg] at hmem

/-- When `I.card = d₀` and `(W₁ i)_{i \in I}` is linearly independent in `InputSpace d₀`, the
inner-product map `x ↦ fun i : ↥I ↦ ⟪W₁ i.1, x⟫_ℝ` is a linear equivalence
`InputSpace d₀ ≃ₗ[ℝ] (↥I → ℝ)`. -/
private noncomputable def innerEvalLinearEquiv {d₀ n : ℕ} {W₁ : Fin n → InputSpace d₀}
    {I : Finset (Fin n)} (hcard : I.card = d₀)
    (hLI : LinearIndependent ℝ (fun i : ↥I ↦ W₁ i.1)) :
    InputSpace d₀ ≃ₗ[ℝ] (↥I → ℝ) := by
  let L : InputSpace d₀ →ₗ[ℝ] (↥I → ℝ) :=
    { toFun := fun x i ↦ ⟪W₁ i.1, x⟫_ℝ
      map_add' := fun x y ↦ funext fun i ↦ inner_add_right (W₁ i.1) x y
      map_smul' := fun r x ↦ funext fun i ↦ real_inner_smul_right (W₁ i.1) x r }
  have hspan_top : Submodule.span ℝ (Set.range fun i : ↥I ↦ W₁ i.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hLI, Fintype.card_coe, hcard, finrank_euclideanSpace_fin]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have horth : x ∈ (Submodule.span ℝ (Set.range fun i : ↥I ↦ W₁ i.1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    rw [hspan_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact horth
  have hdim_eq : Module.finrank ℝ (InputSpace d₀) = Module.finrank ℝ (↥I → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
    simp [hcard]
  exact LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

@[simp]
private lemma innerEvalLinearEquiv_apply {d₀ n : ℕ} {W₁ : Fin n → InputSpace d₀}
    {I : Finset (Fin n)} (hcard : I.card = d₀)
    (hLI : LinearIndependent ℝ (fun i : ↥I ↦ W₁ i.1))
    (x : InputSpace d₀) (i : ↥I) :
    innerEvalLinearEquiv hcard hLI x i = ⟪W₁ i.1, x⟫_ℝ :=
  rfl

/-- For every `J : Finset (Fin n)` of cardinality `d₀ + 1`, the overdetermined system
`\langle W_1 j, x \rangle + b_1 j = 0` (`j \in J`) has no solution `x` for Lebesgue almost every
`(W_1, b_1)`. -/
private lemma ae_empty_inter_of_card_eq_succ {d₀ n : ℕ} {J : Finset (Fin n)}
    (hJ : J.card = d₀ + 1) :
    ∀ᵐ p ∂((volume : Measure (Fin n → InputSpace d₀)).prod (volume : Measure (Fin n → ℝ))),
      ¬ ∃ x : InputSpace d₀, ∀ j ∈ J, ⟪p.1 j, x⟫_ℝ + p.2 j = 0 := by
  classical
  have hJ_pos : 0 < J.card := by omega
  obtain ⟨j₀, hj₀J⟩ := Finset.card_pos.mp hJ_pos
  let I : Finset (Fin n) := J.erase j₀
  have hj₀I : j₀ ∉ I := Finset.notMem_erase j₀ J
  have hI_card : I.card = d₀ := by
    rw [Finset.card_erase_of_mem hj₀J]
    omega
  let badSet : Set ((Fin n → InputSpace d₀) × (Fin n → ℝ)) :=
    {p | ∃ x : InputSpace d₀, (fun j : ↥J ↦ ⟪p.1 j.1, x⟫_ℝ + p.2 j.1) = 0}
  have hbad_meas : MeasurableSet badSet :=
    measurableSet_exists_apply_eq
      (fun q : ((Fin n → InputSpace d₀) × (Fin n → ℝ)) × InputSpace d₀ ↦
        fun j : ↥J ↦ ⟪q.1.1 j.1, q.2⟫_ℝ + q.1.2 j.1)
      (continuous_pi fun j ↦ by fun_prop) 0
  have hae_compl :
      ∀ᵐ p ∂((volume : Measure (Fin n → InputSpace d₀)).prod (volume : Measure (Fin n → ℝ))),
        p ∈ badSetᶜ := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hbad_meas.compl]
    filter_upwards [ae_linearIndependent_of_card_le hI_card.le] with W₁ hLI
    let eL := innerEvalLinearEquiv hI_card hLI
    let negRes : (Fin n → ℝ) →ₗ[ℝ] (↥I → ℝ) :=
      { toFun := fun b i ↦ -b i.1
        map_add' := fun b₁ b₂ ↦ funext fun i ↦ neg_add (b₁ i.1) (b₂ i.1)
        map_smul' := fun r b ↦ funext fun i ↦ by simp }
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ((innerSL ℝ (W₁ j₀)).toLinearMap.comp (eL.symm.toLinearMap.comp negRes)) +
        LinearMap.proj j₀
    have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.ker φ := by
        rw [htop]
        trivial
      rw [LinearMap.mem_ker] at hmem
      have hneg0 : negRes (Pi.single j₀ (1 : ℝ)) = 0 := by
        ext i
        have hij : i.1 ≠ j₀ := fun hEq ↦ hj₀I (hEq ▸ i.2)
        simp [negRes, hij]
      have hval : φ (Pi.single j₀ (1 : ℝ)) = 1 := by
        simp [φ, hneg0]
      linarith
    have hnull : (volume : Measure (Fin n → ℝ)) (LinearMap.ker φ : Set (Fin n → ℝ)) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne_top
    have hae_ker : ∀ᵐ b₁ ∂(volume : Measure (Fin n → ℝ)), b₁ ∉ LinearMap.ker φ := by
      rw [ae_iff]
      simpa only [Classical.not_not, SetLike.setOfPred_mem_eq] using hnull
    change ∀ᵐ b₁ ∂(volume : Measure (Fin n → ℝ)), (W₁, b₁) ∈ badSetᶜ
    filter_upwards [hae_ker] with b₁ hb₁ ⟨x, hx⟩
    apply hb₁
    rw [LinearMap.mem_ker]
    have hx_eq : eL x = negRes b₁ := by
      ext i
      have hiJ : i.1 ∈ J := Finset.erase_subset j₀ J i.2
      have h0 : ⟪W₁ i.1, x⟫_ℝ + b₁ i.1 = 0 := congrFun hx ⟨i.1, hiJ⟩
      change ⟪W₁ i.1, x⟫_ℝ = -b₁ i.1
      linarith
    have hx_symm : x = eL.symm (negRes b₁) := by
      rw [← hx_eq, eL.symm_apply_apply]
    have hj₀_eq : ⟪W₁ j₀, x⟫_ℝ + b₁ j₀ = 0 := congrFun hx ⟨j₀, hj₀J⟩
    change ⟪W₁ j₀, eL.symm (negRes b₁)⟫_ℝ + b₁ j₀ = 0
    rwa [← hx_symm]
  filter_upwards [hae_compl] with p hp ⟨x, hx⟩
  exact hp ⟨x, funext fun j ↦ hx j.1 j.2⟩

/-- Combined Lebesgue almost-everywhere general-position property of raw weights `(W¹, b¹, W², b²)`
for `0 < d₀`: outgoing weights are nonzero, subsets of size `\le d_0` of incoming weights are
linearly independent, and subsets of size `d_0 + 1` of neuron hyperplanes have empty intersection.
-/
private lemma ae_paramSpace_raw_generalPosition {d₀ n : ℕ} (hd₀ : 0 < d₀) :
    ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)),
      (∀ j : Fin n, W.2.2.1 j ≠ 0 ∧ W.1 j ≠ 0) ∧
      (∀ I : Finset (Fin n), I.card ≤ d₀ → LinearIndependent ℝ (fun i : ↥I ↦ W.1 i.1)) ∧
      (∀ J : Finset (Fin n), J.card = d₀ + 1 →
        ¬ ∃ x : InputSpace d₀, ∀ j ∈ J, ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0) := by
  classical
  have hae_W1 : ∀ᵐ W₁ ∂(volume : Measure (Fin n → InputSpace d₀)),
      ∀ I : Finset (Fin n), I.card ≤ d₀ → LinearIndependent ℝ (fun i : ↥I ↦ W₁ i.1) := by
    rw [Filter.eventually_all]
    intro I
    by_cases hI : I.card ≤ d₀
    · filter_upwards [ae_linearIndependent_of_card_le hI] with W₁ hLI _
      exact hLI
    · exact Filter.Eventually.of_forall fun _ hle ↦ False.elim (hI hle)
  have hae_W2 : ∀ᵐ W₂ ∂(volume : Measure (Fin n → ℝ)), ∀ j : Fin n, W₂ j ≠ 0 := by
    rw [Filter.eventually_all]
    intro j
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj j)
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single j (1 : ℝ) : Fin n → ℝ) ∈ K := by rw [htop]; trivial
      simp [K] at hmem
    have hnull : (volume : Measure (Fin n → ℝ)) (K : Set (Fin n → ℝ)) = 0 :=
      Measure.addHaar_submodule volume K hK_ne
    rw [ae_iff]
    have hset : {W₂ : Fin n → ℝ | ¬ W₂ j ≠ 0} = (K : Set (Fin n → ℝ)) := by
      ext W₂
      simp [K]
    rw [hset]
    exact hnull
  have h1 : ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)),
      ∀ I : Finset (Fin n), I.card ≤ d₀ → LinearIndependent ℝ (fun i : ↥I ↦ W.1 i.1) :=
    Measure.quasiMeasurePreserving_fst.ae hae_W1
  have h2 : ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)),
      ∀ J : Finset (Fin n), J.card = d₀ + 1 →
        ¬ ∃ x : InputSpace d₀, ∀ j ∈ J, ⟪W.1 j, x⟫_ℝ + W.2.1 j = 0 := by
    rw [Filter.eventually_all]
    intro J
    by_cases hJ : J.card = d₀ + 1
    · let badW : Set (ParamSpace d₀ n) :=
        {W | ∃ x : InputSpace d₀, (fun j : ↥J ↦ ⟪W.1 j.1, x⟫_ℝ + W.2.1 j.1) = 0}
      have hbadW_meas : MeasurableSet badW :=
        measurableSet_exists_apply_eq
          (fun q : ParamSpace d₀ n × InputSpace d₀ ↦
            fun j : ↥J ↦ ⟪q.1.1 j.1, q.2⟫_ℝ + q.1.2.1 j.1)
          (continuous_pi fun j ↦ by fun_prop) 0
      have hae_curried := Measure.ae_ae_of_ae_prod (ae_empty_inter_of_card_eq_succ hJ)
      have hae_compl : ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)), W ∈ badWᶜ := by
        rw [show (volume : Measure (ParamSpace d₀ n)) =
          (volume : Measure (Fin n → InputSpace d₀)).prod
            (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)) from rfl]
        rw [Measure.ae_prod_mem_iff_ae_ae_mem hbadW_meas.compl]
        filter_upwards [hae_curried] with W₁ hW₁
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW₁] with rest hrest ⟨x, hx⟩
        exact hrest ⟨x, fun j hj ↦ congrFun hx ⟨j, hj⟩⟩
      filter_upwards [hae_compl] with W hW _ ⟨x, hx⟩
      exact hW ⟨x, funext fun j ↦ hx j.1 j.2⟩
    · exact Filter.Eventually.of_forall fun _ hEq ↦ False.elim (hJ hEq)
  have h3 : ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)), ∀ j : Fin n, W.2.2.1 j ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hae_W2))
  filter_upwards [h1, h2, h3] with W hLI hEmp hW2
  refine ⟨fun j ↦ ⟨hW2 j, ?_⟩, hLI, hEmp⟩
  have hsing : LinearIndependent ℝ (fun i : ↥({j} : Finset (Fin n)) ↦ W.1 i.1) :=
    hLI {j} (by simp; omega)
  exact hsing.ne_zero ⟨j, Finset.mem_singleton_self j⟩

/-- Remark 4.4 (Section 4, line 807): for `0 < d₀`, for Lebesgue almost every parameter
configuration `\mathbb{W} \in \mathcal{W}^{d_0, n, 1}`, `\mathbb{W}` is non-degenerate, its neuron
breaklines `S_1, \dots, S_n` are pairwise distinct, satisfy the general-position intersection
dimension condition `\dim(\bigcap_{j \in \rho(x)} S_j) = d_0 - \#\rho(x)`, and satisfy the sharp
active-breakline count bound `\#\rho(x) \le \min(d_0, n)` for all `x \in \mathbb{R}^{d_0}`. -/
theorem ae_neuronBreaklines_generalPosition {d₀ n : ℕ} (hd₀ : 0 < d₀) :
    ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)),
      ∃ hW : IsNonDegenerate W,
        Function.Injective (neuronAffineHyperplane W hW) ∧
        (∀ x : InputSpace d₀,
          (activeHyperplanes (neuronAffineHyperplane W hW) x).Nonempty →
          (Module.finrank ℝ
            (vectorSpan ℝ (⋂ j ∈ activeHyperplanes (neuronAffineHyperplane W hW) x,
              (neuronAffineHyperplane W hW j : Set (InputSpace d₀)))) : ℤ) =
            (d₀ : ℤ) - ((activeHyperplanes (neuronAffineHyperplane W hW) x).card : ℤ)) ∧
        (∀ x : InputSpace d₀, (activeNeuronIndices W x).card ≤ min d₀ n) := by
  filter_upwards [ae_paramSpace_raw_generalPosition hd₀] with W ⟨hnd_raw, hLI, hEmp⟩
  have hW : IsNonDegenerate W := isNonDegenerate_iff.mpr hnd_raw
  have hcard_le : ∀ x : InputSpace d₀, (activeNeuronIndices W x).card ≤ min d₀ n := fun x ↦ by
    refine le_min ?_ (by simpa using Finset.card_le_univ (activeNeuronIndices W x))
    by_contra hgt
    have hge : d₀ + 1 ≤ (activeNeuronIndices W x).card := by omega
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hge
    exact hEmp J hJ_card ⟨x, fun j hj ↦ mem_activeNeuronIndices_iff.mp (hJ_sub hj)⟩
  refine ⟨hW, ?_, ?_, hcard_le⟩
  · intro j₁ j₂ hEq
    by_contra hne
    classical
    let J₂ : Finset (Fin n) := {j₁, j₂}
    have hJ₂_card : J₂.card = 2 := Finset.card_pair hne
    rcases Nat.eq_or_lt_of_le hd₀ with hd1 | hd2
    · obtain ⟨x, hx₁⟩ := (neuronAffineHyperplane W hW j₁).nonempty_set
      have hx₂ : x ∈ (neuronAffineHyperplane W hW j₂ : Set (InputSpace d₀)) := hEq ▸ hx₁
      refine hEmp J₂ (by omega) ⟨x, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj₂
      · exact mem_neuronAffineHyperplane_iff.mp hx₁
      · rw [Finset.mem_singleton.mp hj₂]
        exact mem_neuronAffineHyperplane_iff.mp hx₂
    · have hLI₂ : LinearIndependent ℝ (fun i : ↥J₂ ↦ W.1 i.1) := hLI J₂ (by omega)
      obtain ⟨u, hu, -⟩ := (HyperplaneArrangement.AffineHyperplane.mkOfDual_eq_mkOfDual_iff
        (innerLinearMap_ne_zero (hnd_raw j₁).2)
        (innerLinearMap_ne_zero (hnd_raw j₂).2) (-W.2.1 j₁) (-W.2.1 j₂)).mp hEq
      have hw_eq : W.1 j₁ = (u : ℝ) • W.1 j₂ := by
        apply ext_inner_right ℝ
        intro x
        have hx := LinearMap.congr_fun hu x
        simpa [real_inner_smul_left] using hx
      let i₁ : ↥J₂ := ⟨j₁, Finset.mem_insert_self j₁ {j₂}⟩
      let i₂ : ↥J₂ := ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)⟩
      have hi₂_mem : W.1 j₂ ∈ (fun k : ↥J₂ ↦ W.1 k.1) '' (Set.univ \ {i₁}) :=
        ⟨i₂, ⟨Set.mem_univ _, fun h ↦ hne (congrArg Subtype.val h).symm⟩, rfl⟩
      apply linearIndependent_iff_notMem_span.mp hLI₂ i₁
      rw [hw_eq]
      exact Submodule.smul_mem _ (u : ℝ) (Submodule.subset_span hi₂_mem)
  · intro x hne
    let I := activeHyperplanes (neuronAffineHyperplane W hW) x
    have hI_eq : I = activeNeuronIndices W x := activeHyperplanes_neuronAffineHyperplane W hW x
    have hI_le : I.card ≤ d₀ := by
      rw [hI_eq]
      exact (hcard_le x).trans (min_le_left d₀ n)
    have hLI_I : LinearIndependent ℝ (fun i : ↥I ↦ W.1 i.1) := hLI I hI_le
    have hxI : ∀ j ∈ I, x ∈ (neuronAffineHyperplane W hW j : Set (InputSpace d₀)) :=
      fun _ hj ↦ mem_activeHyperplanes_iff.mp hj
    rw [vectorSpan_biInter_eq_iInf_direction (neuronAffineHyperplane W hW) hxI]
    let U : Submodule ℝ (InputSpace d₀) :=
      Submodule.span ℝ (Set.range fun i : ↥I ↦ W.1 i.1)
    have horth_eq : (⨅ j ∈ I, (neuronAffineHyperplane W hW j).direction) = Uᗮ := by
      ext v
      simp only [Submodule.mem_iInf, Submodule.mem_orthogonal]
      refine ⟨fun hv u hu ↦ ?_, fun hv j hj ↦ ?_⟩
      · refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
        rintro _ ⟨i, rfl⟩
        have hdir := hv i.1 i.2
        rw [neuronAffineHyperplane,
          HyperplaneArrangement.AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker] at hdir
        exact hdir
      · rw [neuronAffineHyperplane,
          HyperplaneArrangement.AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker]
        exact hv (W.1 j) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    rw [horth_eq]
    have hfr_U : Module.finrank ℝ U = I.card := by
      rw [finrank_span_eq_card hLI_I, Fintype.card_coe]
    have horth_dim := Submodule.finrank_add_finrank_orthogonal U
    rw [hfr_U, finrank_euclideanSpace_fin] at horth_dim
    change (Module.finrank ℝ Uᗮ : ℤ) = (d₀ : ℤ) - (I.card : ℤ)
    omega

/-- Special case of Remark 4.4 (line 807) when `d₀ ≤ 2` or `n ≤ 2`: for `0 < d₀` and
`d₀ ≤ 2 ∨ n ≤ 2`, `\#\rho(x) \le 2` holds for all `x` and Lebesgue almost every `\mathbb{W}`. -/
theorem ae_card_activeNeuronIndices_le_two {d₀ n : ℕ} (hd₀ : 0 < d₀) (h2 : d₀ ≤ 2 ∨ n ≤ 2) :
    ∀ᵐ W ∂(volume : Measure (ParamSpace d₀ n)),
      ∀ x : InputSpace d₀, (activeNeuronIndices W x).card ≤ 2 := by
  filter_upwards [ae_neuronBreaklines_generalPosition hd₀ (n := n)] with W ⟨_, _, _, hcard⟩ x
  have hmin : min d₀ n ≤ 2 := by
    rcases h2 with h | h
    · exact (min_le_left d₀ n).trans h
    · exact (min_le_right d₀ n).trans h
  exact (hcard x).trans hmin

/-- Source-errata counterexample in dimension `d_0 = 3` (`n = 3`) for Remark 4.4 (line 807): for
Lebesgue almost every `\mathbb{W} \in \mathcal{W}^{3, 3, 1}`, `\mathbb{W}` is non-degenerate with
pairwise distinct neuron breaklines and admits a point `x \in \mathbb{R}^3` where all `3` neuron
breaklines meet (`\#\rho(x) = 3 > 2`). -/
theorem ae_exists_three_activeBreaklines_dim_three :
    ∀ᵐ W ∂(volume : Measure (ParamSpace 3 3)),
      ∃ hW : IsNonDegenerate W,
        Function.Injective (neuronAffineHyperplane W hW) ∧
        ∃ x : InputSpace 3, (activeNeuronIndices W x).card = 3 := by
  filter_upwards [ae_paramSpace_raw_generalPosition (d₀ := 3) (n := 3) (by decide),
    ae_neuronBreaklines_generalPosition (d₀ := 3) (n := 3) (by decide)] with
    W ⟨_, hLI, _⟩ ⟨hW, hinj, _, _⟩
  refine ⟨hW, hinj, ?_⟩
  have hcard_univ : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  let eL := innerEvalLinearEquiv hcard_univ (hLI Finset.univ (by simp))
  let x : InputSpace 3 := eL.symm (fun i ↦ -W.2.1 i.1)
  have hact_univ : activeNeuronIndices W x = Finset.univ := by
    ext j
    simp only [mem_activeNeuronIndices_iff, Finset.mem_univ, iff_true]
    have hj : eL x ⟨j, Finset.mem_univ j⟩ = -W.2.1 j := by
      simp [x]
    rw [innerEvalLinearEquiv_apply] at hj
    linarith
  exact ⟨x, by rw [hact_univ]; simp⟩

/-- Consequently, the parenthetical claim in Remark 4.4 (line 807) that `\#\rho` is bounded by `2`
for Lebesgue almost every `\mathbb{W} \in \mathcal{W}^{d_0, n, 1}` does not hold for `d_0 = 3`,
`n = 3`. -/
theorem not_ae_card_activeNeuronIndices_le_two_dim_three :
    ¬ (∀ᵐ W ∂(volume : Measure (ParamSpace 3 3)),
        ∀ x : InputSpace 3, (activeNeuronIndices W x).card ≤ 2) := by
  intro hae2
  have hfalse : ∀ᵐ _W ∂(volume : Measure (ParamSpace 3 3)), False := by
    filter_upwards [ae_exists_three_activeBreaklines_dim_three, hae2] with
      W ⟨_, _, x, hx3⟩ hle2
    have h2 := hle2 x
    omega
  rw [ae_iff] at hfalse
  have hopen := isOpenPosMeasure_paramSpace 3 3
  exact (isOpen_univ.measure_ne_zero (volume : Measure (ParamSpace 3 3)) Set.univ_nonempty)
    (by simpa using hfalse)

/-! ### Continuity on compact sets and universal approximation in general position -/

/-- Joint continuity of `(W, x) \mapsto \mathfrak{N}^W(x)` on
`\mathcal{W}^{d_0, n, 1} \times \mathbb{R}^{d_0}`. -/
theorem continuous_response_uncurry (d₀ n : ℕ) :
    Continuous (fun p : ParamSpace d₀ n × InputSpace d₀ ↦ response p.1 p.2) := by
  have hEq : (fun p : ParamSpace d₀ n × InputSpace d₀ ↦ response p.1 p.2) =
      fun p ↦ p.1.2.2.2 +
        ∑ j : Fin n, p.1.2.2.1 j * Real.relu (⟪p.1.1 j, p.2⟫_ℝ + p.1.2.1 j) :=
    funext fun p ↦ response_apply p.1 p.2
  rw [hEq]
  fun_prop

/-- Restriction `\mathbb{W} \mapsto \mathfrak{N}^{\mathbb{W}}|_K` of the realization function to
a subset `K \subseteq \mathbb{R}^{d_0}` as an element of `C(K, \mathbb{R})`. -/
noncomputable def responseRestrict {d₀ n : ℕ} (K : Set (InputSpace d₀))
    (W : ParamSpace d₀ n) : C(K, ℝ) :=
  ⟨fun x : K ↦ response W x.1, (continuous_response W).comp continuous_subtype_val⟩

@[simp]
theorem responseRestrict_apply {d₀ n : ℕ} (K : Set (InputSpace d₀))
    (W : ParamSpace d₀ n) (x : K) :
    responseRestrict K W x = response W x.1 := by
  rfl

/-- Remark 4.4 (line 820): the mapping `\mathbb{W} \mapsto \mathfrak{N}^{\mathbb{W}}|_K` is
continuous from `\mathcal{W}^{d_0, n, 1}` into `C(K, \mathbb{R})` endowed with the compact-open
topology (uniform convergence when `K` is compact). -/
theorem continuous_responseRestrict {d₀ n : ℕ} (K : Set (InputSpace d₀)) :
    Continuous (responseRestrict (d₀ := d₀) (n := n) K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hEq : (Function.uncurry fun (W : ParamSpace d₀ n) (x : K) ↦ responseRestrict K W x) =
      (fun p : ParamSpace d₀ n × InputSpace d₀ ↦ response p.1 p.2) ∘
        fun q : ParamSpace d₀ n × K ↦ (q.1, q.2.1) := rfl
  rw [hEq]
  exact (continuous_response_uncurry d₀ n).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Uniform perturbation continuity of `response` on any compact subset `K` of `\mathbb{R}^{d_0}`:
for every `\mathbb{W}` and `\delta > 0`, there is an open neighborhood `U` of `\mathbb{W}` on which
`|\mathfrak{N}^{\mathbb{W}'}(x) - \mathfrak{N}^{\mathbb{W}}(x)| < \delta` for all `x \in K`. -/
theorem exists_open_nhds_response_sub_lt_of_isCompact {d₀ n : ℕ}
    {K : Set (InputSpace d₀)} (hK : IsCompact K) (W : ParamSpace d₀ n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ParamSpace d₀ n), IsOpen U ∧ W ∈ U ∧
      ∀ W' ∈ U, ∀ x ∈ K, |response W' x - response W x| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : Set (ParamSpace d₀ n) :=
    responseRestrict K ⁻¹' Metric.ball (responseRestrict K W) δ
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_responseRestrict K)
  have hWU : W ∈ U := Metric.mem_ball_self hδ
  refine ⟨U, hU_open, hWU, fun W' hW' x hx ↦ ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
    ContinuousMap.norm_lt_iff _ hδ] at hW'
  simpa [Real.norm_eq_abs] using hW' ⟨x, hx⟩

/-- Remark 4.4 (lines 808–821): universal approximation on compact subsets `K \subseteq
\mathbb{R}^{d_0}` holds when restricting to non-degenerate shallow ReLU networks whose neuron
breaklines are pairwise distinct and satisfy the general-position intersection dimension condition
`\dim(\bigcap_{j \in \rho(x)} S_j) = d_0 - \#\rho(x)`. -/
theorem universal_approx_generalPosition {d₀ : ℕ}
    {K : Set (InputSpace d₀)} (hK : IsCompact K) {f : InputSpace d₀ → ℝ}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (W : ParamSpace d₀ n) (hW : IsNonDegenerate W),
      Function.Injective (neuronAffineHyperplane W hW) ∧
      (∀ x : InputSpace d₀,
        (activeHyperplanes (neuronAffineHyperplane W hW) x).Nonempty →
        (Module.finrank ℝ
          (vectorSpan ℝ (⋂ j ∈ activeHyperplanes (neuronAffineHyperplane W hW) x,
            (neuronAffineHyperplane W hW j : Set (InputSpace d₀)))) : ℤ) =
          (d₀ : ℤ) - ((activeHyperplanes (neuronAffineHyperplane W hW) x).card : ℤ)) ∧
      (∀ x : InputSpace d₀, (activeNeuronIndices W x).card ≤ min d₀ n) ∧
      (∀ x ∈ K, |f x - response W x| < ε) := by
  rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀
  · let W₀ : ParamSpace 0 0 := (Fin.elim0, Fin.elim0, Fin.elim0, f 0)
    have hW₀ : IsNonDegenerate W₀ := isNonDegenerate_iff.mpr fun j ↦ j.elim0
    refine ⟨0, W₀, hW₀, fun j ↦ j.elim0, ?_, ?_, ?_⟩
    · intro _ ⟨j, _⟩
      exact j.elim0
    · intro x
      simp [activeNeuronIndices]
    · intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, response_apply]
      simpa [W₀] using hε
  · obtain ⟨n, c, w, b, bias, happrox⟩ :=
      Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hK hf (half_pos hε)
    let W₀ : ParamSpace d₀ n := (w, b, c, bias)
    have hW₀_approx : ∀ x ∈ K, |f x - response W₀ x| < ε / 2 := fun x hx ↦ by
      rw [response_eq_reluRidgeNet]
      exact happrox x hx
    obtain ⟨U, hU_open, hW₀U, hU_close⟩ :=
      exists_open_nhds_response_sub_lt_of_isCompact hK W₀ (half_pos hε)
    have hopenPos : IsOpenPosMeasure (volume : Measure (ParamSpace d₀ n)) :=
      isOpenPosMeasure_paramSpace d₀ n
    have hdense :=
      (volume : Measure (ParamSpace d₀ n)).dense_of_ae (ae_neuronBreaklines_generalPosition hd₀)
    obtain ⟨W, hWU, hW, hinj, hdim, hcard⟩ :=
      hdense.inter_open_nonempty U hU_open ⟨W₀, hW₀U⟩
    refine ⟨n, W, hW, hinj, hdim, hcard, fun x hx ↦ ?_⟩
    have h1 := hW₀_approx x hx
    have h2 := hU_close W hWU x hx
    have htri := abs_sub_le (f x) (response W₀ x) (response W x)
    rw [abs_sub_comm (response W₀ x) (response W x)] at htri
    linarith

/-! ### Intended-domain joint non-vacuity witnesses -/

@[simp]
private lemma inner_euclideanSingle_left {d₀ : ℕ} (i : Fin d₀) (x : InputSpace d₀) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : InputSpace d₀), x⟫_ℝ = x.ofLp i := by
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma ofLp_euclideanSingle {d₀ : ℕ} (i j : Fin d₀) (c : ℝ) :
    (EuclideanSpace.single i c : InputSpace d₀).ofLp j = if j = i then c else 0 := by
  rw [← inner_euclideanSingle_left j (EuclideanSpace.single i c), real_inner_comm,
    EuclideanSpace.inner_single_left]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

private lemma euclideanSingle_ne_zero {d₀ : ℕ} (i : Fin d₀) :
    (EuclideanSpace.single i (1 : ℝ) : InputSpace d₀) ≠ 0 := by
  intro h0
  have h1 : (EuclideanSpace.single i (1 : ℝ) : InputSpace d₀).ofLp i = 0 :=
    congrFun (congrArg WithLp.ofLp h0) i
  simp at h1

/-- Standard representation helper for `f(x) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1) + v \cdot x`
with respect to any orientation cone `O : OrientationCone d₀` (`2 ≤ d₀`). -/
private lemma isStdRep_two_coord_relu {d₀ : ℕ} (O : OrientationCone d₀)
    (i₀ i₁ : Fin d₀) (hi : i₀ ≠ i₁) (v : InputSpace d₀) :
    let e₀ : InputSpace d₀ := EuclideanSpace.single i₀ 1
    let e₁ : InputSpace d₀ := EuclideanSpace.single i₁ 1
    let u₀ : InputSpace d₀ := O.posNormal e₀
    let u₁ : InputSpace d₀ := O.posNormal e₁
    let s₀ : ℝ := O.orient e₀
    let s₁ : ℝ := O.orient e₁
    let S : Fin 2 → Breakline d₀ := ![(u₀, 0), (u₁, 0)]
    let Δ : Fin 2 → ℝ := ![1, 1]
    let a : InputSpace d₀ :=
      v + (if s₀ = -1 then -u₀ else 0) + (if s₁ = -1 then -u₁ else 0)
    IsStdRep O (fun x ↦ Real.relu (x.ofLp i₀) + Real.relu (x.ofLp i₁) + ⟪v, x⟫_ℝ) S Δ a 0 ∧
      (∀ σ : Fin 2 → ℝ, IsOrientationVec σ →
        ∃ c₀ c₁ : ℝ, (c₀ = 0 ∨ c₀ = 1) ∧ (c₁ = 0 ∨ c₁ = 1) ∧
          flippedSlope (fun j ↦ (S j).1) Δ a σ = v + c₀ • e₀ + c₁ • e₁) ∧
      IsOrientationVec ![s₀, s₁] ∧
      flippedSlope (fun j ↦ (S j).1) Δ a ![s₀, s₁] = v := by
  classical
  intro e₀ e₁ u₀ u₁ s₀ s₁ S Δ a
  have he₀ : e₀ ≠ 0 := euclideanSingle_ne_zero i₀
  have he₁ : e₁ ≠ 0 := euclideanSingle_ne_zero i₁
  have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hu₀_eq : u₀ = s₀ • e₀ := by simp [u₀, s₀, OrientationCone.posNormal_def, hnorm₀]
  have hu₁_eq : u₁ = s₁ • e₁ := by simp [u₁, s₁, OrientationCone.posNormal_def, hnorm₁]
  have hs₀ : s₀ = 1 ∨ s₀ = -1 := O.orient_eq_one_or_neg_one he₀
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := O.orient_eq_one_or_neg_one he₁
  have hu₀_ne_u₁ : u₀ ≠ u₁ := by
    intro hEq
    have hcoord := congrFun (congrArg WithLp.ofLp hEq) i₀
    rw [hu₀_eq, hu₁_eq] at hcoord
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₀, e₁, ofLp_euclideanSingle,
      ↓reduceIte, hi, mul_one, mul_zero] at hcoord
    rcases hs₀ with h | h <;> linarith
  have h1_ne_m1 : (1 : ℝ) ≠ -1 := by norm_num
  have hrep : IsStdRep O
      (fun x ↦ Real.relu (x.ofLp i₀) + Real.relu (x.ofLp i₁) + ⟪v, x⟫_ℝ) S Δ a 0 :=
    { pos_width := by decide
      normals_mem := fun j ↦ by
        fin_cases j
        · exact O.posNormal_mem_unitSphere he₀
        · exact O.posNormal_mem_unitSphere he₁
      injective_breaklines := fun j₁ j₂ hj ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact False.elim (hu₀_ne_u₁ (congrArg Prod.fst hj))
        · exact False.elim (hu₀_ne_u₁ (congrArg Prod.fst hj).symm)
        · rfl
      kinks_ne_zero := fun j ↦ by fin_cases j <;> simp [Δ]
      eq_response := fun x ↦ by
        rw [stdResponse_apply, Fin.sum_univ_two, add_zero]
        simp only [S, Δ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul]
        have hx₀ : x.ofLp i₀ = s₀ * ⟪u₀, x⟫_ℝ := by
          rw [hu₀_eq, real_inner_smul_left, ← mul_assoc, O.orient_sq_of_ne_zero he₀, one_mul]
          simp [e₀]
        have hx₁ : x.ofLp i₁ = s₁ * ⟪u₁, x⟫_ℝ := by
          rw [hu₁_eq, real_inner_smul_left, ← mul_assoc, O.orient_sq_of_ne_zero he₁, one_mul]
          simp [e₁]
        have hr₀ := relu_orient_eq (Δ := 1) hs₀ (t := ⟪u₀, x⟫_ℝ)
        have hr₁ := relu_orient_eq (Δ := 1) hs₁ (t := ⟪u₁, x⟫_ℝ)
        simp only [one_mul, neg_one_mul] at hr₀ hr₁
        rw [hx₀, hx₁, hr₀, hr₁]
        simp only [a, inner_add_left]
        have hi₀_ite : ⟪if s₀ = -1 then -u₀ else 0, x⟫_ℝ =
            if s₀ = -1 then -⟪u₀, x⟫_ℝ else 0 := by
          split_ifs <;> simp
        have hi₁_ite : ⟪if s₁ = -1 then -u₁ else 0, x⟫_ℝ =
            if s₁ = -1 then -⟪u₁, x⟫_ℝ else 0 := by
          split_ifs <;> simp
        rw [hi₀_ite, hi₁_ite]
        ring }
  refine ⟨hrep, fun σ hσ ↦ ?_, ?_, ?_⟩
  · have hterm : ∀ (s t : ℝ) (w : InputSpace d₀),
        (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
        ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
          (if s = -1 then -(s • w) else 0) + (if t = -1 then s • w else 0) = c • w := by
      intro s t w hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact ⟨0, Or.inl rfl, by simp [h1_ne_m1]⟩
      · exact ⟨1, Or.inr rfl, by simp [h1_ne_m1]⟩
      · exact ⟨1, Or.inr rfl, by simp [h1_ne_m1]⟩
      · exact ⟨0, Or.inl rfl, by simp⟩
    obtain ⟨c₀, hc₀, hsum₀⟩ := hterm s₀ (σ 0) e₀ hs₀ (isOrientationVec_iff.mp hσ 0)
    obtain ⟨c₁, hc₁, hsum₁⟩ := hterm s₁ (σ 1) e₁ hs₁ (isOrientationVec_iff.mp hσ 1)
    refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
    rw [flippedSlope_def, Fin.sum_univ_two]
    simp only [S, Δ, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hu₀_eq, hu₁_eq]
    calc v + (if s₀ = -1 then -(s₀ • e₀) else 0) + (if s₁ = -1 then -(s₁ • e₁) else 0) +
          ((if σ 0 = -1 then s₀ • e₀ else 0) + (if σ 1 = -1 then s₁ • e₁ else 0))
        = v + ((if s₀ = -1 then -(s₀ • e₀) else 0) + (if σ 0 = -1 then s₀ • e₀ else 0)) +
            ((if s₁ = -1 then -(s₁ • e₁) else 0) + (if σ 1 = -1 then s₁ • e₁ else 0)) := by abel
      _ = v + c₀ • e₀ + c₁ • e₁ := by rw [hsum₀, hsum₁]
  · rw [isOrientationVec_iff]
    intro j
    fin_cases j
    · exact hs₀
    · exact hs₁
  · rw [flippedSlope_def, Fin.sum_univ_two]
    dsimp only [S, Δ, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hs₀ with h0 | h0 <;> rcases hs₁ with h1 | h1 <;> simp [h0, h1, h1_ne_m1]
    abel

/-- Concrete non-vacuity witness on `InputSpace 2` (`d_0 = 2`) for Case (i) of the minimal-width
classification (Section 3, line 486): `f(x) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1)` has `n = 2`
distinct breaklines and nonempty `zeroSlopeOrientations` (`J \neq \emptyset`). -/
theorem witness_case_one (O : OrientationCone 2) :
    ∃ (f : InputSpace 2 → ℝ) (S : Fin 2 → Breakline 2) (Δ : Fin 2 → ℝ)
      (a : InputSpace 2) (b : ℝ),
      (∀ x : InputSpace 2, f x = Real.relu (x.ofLp 0) + Real.relu (x.ofLp 1)) ∧
      IsStdRep O f S Δ a b ∧
      (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty := by
  obtain ⟨hrep, _, hσ, hflip⟩ := isStdRep_two_coord_relu O 0 1 (by decide) 0
  refine ⟨fun x ↦ Real.relu (x.ofLp 0) + Real.relu (x.ofLp 1) + ⟪(0 : InputSpace 2), x⟫_ℝ,
    _, _, _, 0, fun x ↦ by simp, hrep, ⟨_, mem_zeroSlopeOrientations_iff.mpr ⟨hσ, hflip⟩⟩⟩

/-- Concrete non-vacuity witness on `InputSpace 2` (`d_0 = 2`) for Case (ii) of the minimal-width
classification (Section 3, line 490): `f(x) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1) + 2 x_0` has
`n = 2` distinct breaklines, `J = \emptyset`, and `J(\mathfrak{n}_0) \neq \emptyset`. -/
theorem witness_case_two (O : OrientationCone 2) :
    ∃ (f : InputSpace 2 → ℝ) (S : Fin 2 → Breakline 2) (Δ : Fin 2 → ℝ)
      (a : InputSpace 2) (b : ℝ),
      (∀ x : InputSpace 2, f x = Real.relu (x.ofLp 0) + Real.relu (x.ofLp 1) + 2 * x.ofLp 0) ∧
      IsStdRep O f S Δ a b ∧
      zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅ ∧
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a (S 0).1).Nonempty := by
  let e₀ : InputSpace 2 := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := euclideanSingle_ne_zero 0
  obtain ⟨hrep, hcoords, hσ, hflip⟩ := isStdRep_two_coord_relu O 0 1 (by decide) ((2 : ℝ) • e₀)
  refine ⟨_, _, _, _, 0, fun x ↦ ?_, hrep, ?_, ?_⟩
  · simp [e₀, real_inner_smul_left]
  · ext σ
    simp only [mem_zeroSlopeOrientations_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hσ_vec h0
    obtain ⟨c₀, c₁, hc₀, _, hform⟩ := hcoords σ hσ_vec
    rw [h0] at hform
    have hval := congrFun (congrArg WithLp.ofLp hform) 0
    simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, e₀, ofLp_euclideanSingle, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero] at hval
    rcases hc₀ with rfl | rfl <;> linarith
  · refine ⟨_, mem_singleNormalOrientations_iff.mpr ⟨hσ, ?_⟩⟩
    rw [hflip]
    have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hspan : (2 : ℝ) • e₀ = (2 * O.orient e₀) • O.posNormal e₀ := by
      rw [OrientationCone.posNormal_def, hnorm₀, div_one, smul_smul, mul_assoc,
        O.orient_sq_of_ne_zero he₀, mul_one]
    rw [hspan]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Concrete non-vacuity witness on `InputSpace 3` (`d_0 = 3`) for the pure Case (iii) regime
(Section 3, line 497 & Remark 3.5(iii), line 712): `f(x) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1)
+ x_2` has `n = 2` distinct breaklines and `J(\mathfrak{n}_{j_1}, \mathfrak{n}_{j_2}) = \emptyset`
(hence `J(\mathfrak{n}_j) = \emptyset` and `J = \emptyset`) for all breakline normals. -/
theorem witness_case_three_pure (O : OrientationCone 3) :
    ∃ (f : InputSpace 3 → ℝ) (S : Fin 2 → Breakline 3) (Δ : Fin 2 → ℝ)
      (a : InputSpace 3) (b : ℝ),
      (∀ x : InputSpace 3, f x = Real.relu (x.ofLp 0) + Real.relu (x.ofLp 1) + x.ofLp 2) ∧
      IsStdRep O f S Δ a b ∧
      (∀ j : Fin 2, singleNormalOrientations (fun k ↦ (S k).1) Δ a (S j).1 = ∅) ∧
      (∀ j₁ j₂ : Fin 2,
        pairNormalOrientations (fun k ↦ (S k).1) Δ a (S j₁).1 (S j₂).1 = ∅) := by
  let e₂ : InputSpace 3 := EuclideanSpace.single 2 1
  obtain ⟨hrep, hcoords, _, _⟩ := isStdRep_two_coord_relu O 0 1 (by decide) e₂
  let S₀ : Fin 2 → Breakline 3 :=
    ![(O.posNormal (EuclideanSpace.single 0 1), 0),
      (O.posNormal (EuclideanSpace.single 1 1), 0)]
  have hpair_empty : ∀ j₁ j₂ : Fin 2,
      pairNormalOrientations (fun k ↦ (S₀ k).1) ![1, 1] _ (S₀ j₁).1 (S₀ j₂).1 = ∅ := fun j₁ j₂ ↦ by
    ext σ
    simp only [mem_pairNormalOrientations_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hσ_vec hmem_span
    obtain ⟨c₀, c₁, _, _, hform⟩ := hcoords σ hσ_vec
    have hcoord2_zero : ∀ u ∈ Submodule.span ℝ {(S₀ j₁).1, (S₀ j₂).1}, u.ofLp 2 = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun r x _ hx ↦ by simp [hx]) hu
      rintro v (rfl | rfl)
      · fin_cases j₁ <;> simp [S₀, OrientationCone.posNormal_def]
      · fin_cases j₂ <;> simp [S₀, OrientationCone.posNormal_def]
    have h0 := hcoord2_zero _ hmem_span
    rw [hform] at h0
    simp [e₂] at h0
  refine ⟨_, S₀, _, _, 0, fun x ↦ ?_, hrep, fun j ↦ ?_, hpair_empty⟩
  · simp [e₂]
  · ext σ
    simp only [mem_singleNormalOrientations_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hσ_vec hmem
    have hsub : ({(S₀ j).1} : Set (InputSpace 3)) ⊆ {(S₀ j).1, (S₀ j).1} := by simp
    have hmem2 : σ ∈ pairNormalOrientations (fun k ↦ (S₀ k).1) ![1, 1] _ (S₀ j).1 (S₀ j).1 :=
      mem_pairNormalOrientations_iff.mpr ⟨hσ_vec, Submodule.span_mono hsub hmem⟩
    rw [hpair_empty j j] at hmem2
    exact hmem2

/-- Concrete non-vacuity witness on `InputSpace 2` (`d_0 = 2`) for the mixed Case (iii) regime
(Section 3, line 499 & Remark 3.5(iii), line 714): `f(x) = \mathrm{relu}(x_0) + \mathrm{relu}(x_1)
+ 2 x_0 + 2 x_1` has `n = 2` distinct breaklines, `J(\mathfrak{n}_j) = \emptyset` for every
breakline normal, and `J(\mathfrak{n}_0, \mathfrak{n}_1) \neq \emptyset`. -/
theorem witness_case_three_mixed (O : OrientationCone 2) :
    ∃ (f : InputSpace 2 → ℝ) (S : Fin 2 → Breakline 2) (Δ : Fin 2 → ℝ)
      (a : InputSpace 2) (b : ℝ),
      (∀ x : InputSpace 2,
        f x = Real.relu (x.ofLp 0) + Real.relu (x.ofLp 1) + 2 * x.ofLp 0 + 2 * x.ofLp 1) ∧
      IsStdRep O f S Δ a b ∧
      (∀ j : Fin 2, singleNormalOrientations (fun k ↦ (S k).1) Δ a (S j).1 = ∅) ∧
      (pairNormalOrientations (fun k ↦ (S k).1) Δ a (S 0).1 (S 1).1).Nonempty := by
  let e₀ : InputSpace 2 := EuclideanSpace.single 0 1
  let e₁ : InputSpace 2 := EuclideanSpace.single 1 1
  have he₀ : e₀ ≠ 0 := euclideanSingle_ne_zero 0
  have he₁ : e₁ ≠ 0 := euclideanSingle_ne_zero 1
  let S₀ : Fin 2 → Breakline 2 := ![(O.posNormal e₀, 0), (O.posNormal e₁, 0)]
  obtain ⟨hrep, hcoords, hσ, hflip⟩ :=
    isStdRep_two_coord_relu O 0 1 (by decide) ((2 : ℝ) • e₀ + (2 : ℝ) • e₁)
  refine ⟨_, S₀, _, _, 0, fun x ↦ ?_, hrep, fun j ↦ ?_, ?_⟩
  · simp only [e₀, e₁, inner_add_left, real_inner_smul_left, inner_euclideanSingle_left]
    ring
  · ext σ
    simp only [mem_singleNormalOrientations_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hσ_vec hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨c₀, c₁, hc₀, hc₁, hform⟩ := hcoords σ hσ_vec
    rw [hform] at hr
    fin_cases j
    · change r • O.posNormal e₀ = (2 : ℝ) • e₀ + (2 : ℝ) • e₁ + c₀ • e₀ + c₁ • e₁ at hr
      rw [OrientationCone.posNormal_def] at hr
      have h1 := congrFun (congrArg WithLp.ofLp hr) 1
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        e₀, e₁, ofLp_euclideanSingle, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, mul_zero,
        mul_one, zero_add, add_zero] at h1
      rcases hc₁ with rfl | rfl <;> linarith
    · change r • O.posNormal e₁ = (2 : ℝ) • e₀ + (2 : ℝ) • e₁ + c₀ • e₀ + c₁ • e₁ at hr
      rw [OrientationCone.posNormal_def] at hr
      have h0 := congrFun (congrArg WithLp.ofLp hr) 0
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        e₀, e₁, ofLp_euclideanSingle, (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, mul_zero,
        mul_one, add_zero] at h0
      rcases hc₀ with rfl | rfl <;> linarith
  · refine ⟨_, mem_pairNormalOrientations_iff.mpr ⟨hσ, ?_⟩⟩
    rw [hflip]
    have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hs0 : (2 : ℝ) • e₀ = (2 * O.orient e₀) • (S₀ 0).1 := by
      change (2 : ℝ) • e₀ = (2 * O.orient e₀) • O.posNormal e₀
      rw [OrientationCone.posNormal_def, hnorm₀, div_one, smul_smul, mul_assoc,
        O.orient_sq_of_ne_zero he₀, mul_one]
    have hs1 : (2 : ℝ) • e₁ = (2 * O.orient e₁) • (S₀ 1).1 := by
      change (2 : ℝ) • e₁ = (2 * O.orient e₁) • O.posNormal e₁
      rw [OrientationCone.posNormal_def, hnorm₁, div_one, smul_smul, mul_assoc,
        O.orient_sq_of_ne_zero he₁, mul_one]
    rw [hs0, hs1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Concrete non-vacuity witness on `InputSpace 2` (`d_0 = 2`) for the general-position hyperplane
arrangement hypothesis (Section 4, lines 790–802): the two coordinate lines `\{x_0 = 0\}` and
`\{x_1 = 0\}` are distinct affine hyperplanes meeting at `0` with `\#\rho(0) = 2` and
`\dim(\bigcap_{j \in \rho(x)} S_j) = 2 - \#\rho(x)` for every `x` with `\rho(x) \neq \emptyset`. -/
theorem witness_generalPosition_arrangement :
    ∃ S : Fin 2 → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace 2),
      Function.Injective S ∧
      (activeHyperplanes S 0).card = 2 ∧
      ∀ x : InputSpace 2, (activeHyperplanes S x).Nonempty →
        (Module.finrank ℝ
          (vectorSpan ℝ (⋂ j ∈ activeHyperplanes S x, (S j : Set (InputSpace 2)))) : ℤ) =
          2 - ((activeHyperplanes S x).card : ℤ) := by
  let W : ParamSpace 2 2 :=
    (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], ![0, 0], ![1, 1], 0)
  have hW : IsNonDegenerate W := by
    rw [isNonDegenerate_iff]
    intro j
    fin_cases j
    · exact ⟨one_ne_zero, euclideanSingle_ne_zero 0⟩
    · exact ⟨one_ne_zero, euclideanSingle_ne_zero 1⟩
  let S := neuronAffineHyperplane W hW
  have hinj : Function.Injective S := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hmem : (EuclideanSpace.single 1 1 : InputSpace 2) ∈ S 0 := by
        rw [mem_neuronAffineHyperplane_iff]
        simp [W]
      have hmem1 : (EuclideanSpace.single 1 1 : InputSpace 2) ∈ S 1 := hij ▸ hmem
      rw [mem_neuronAffineHyperplane_iff] at hmem1
      simp [W] at hmem1
    · exfalso
      have hmem : (EuclideanSpace.single 1 1 : InputSpace 2) ∈ S 0 := by
        rw [mem_neuronAffineHyperplane_iff]
        simp [W]
      have hmem1 : (EuclideanSpace.single 1 1 : InputSpace 2) ∈ S 1 := hij.symm ▸ hmem
      rw [mem_neuronAffineHyperplane_iff] at hmem1
      simp [W] at hmem1
    · rfl
  have h0_univ : activeHyperplanes S 0 = Finset.univ := by
    ext j
    fin_cases j <;> simp [S, W]
  refine ⟨S, hinj, by rw [h0_univ]; simp, fun x hne ↦ ?_⟩
  by_contra hdim_ne
  have hex := (not_intersectionDimCond_iff_exists_subset_hyperplane S).mp
    (fun h ↦ hdim_ne (h x hne))
  obtain ⟨k, hk, j, hj_mono, ⟨_, _⟩, hsub⟩ := hex
  have hk_le : k ≤ 2 := by
    have hinj_j : Function.Injective j := hj_mono.injective
    simpa using Fintype.card_le_of_injective j hinj_j
  interval_cases k
  · have h0_mem : (0 : InputSpace 2) ∈ (S (j 0) : Set (InputSpace 2)) := hsub (by simp)
    have hv_mem : W.1 (j 0) ∈ (S (j 0) : Set (InputSpace 2)) := hsub (by simp)
    rw [SetLike.mem_coe, mem_neuronAffineHyperplane_iff, inner_zero_right, zero_add] at h0_mem
    rw [SetLike.mem_coe, mem_neuronAffineHyperplane_iff, h0_mem, add_zero] at hv_mem
    exact (isNonDegenerate_iff.mp hW (j 0)).2 (inner_self_eq_zero.mp hv_mem)
  · have hj01 : j 0 < j 1 := hj_mono (by decide)
    have hj0 : j 0 = 0 := by omega
    have hj1 : j 1 = 1 := by omega
    have he₁_in : (EuclideanSpace.single 1 1 : InputSpace 2) ∈
        ⋂ m : Fin 1, (S (j ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le 2 1)⟩) : Set (InputSpace 2)) :=
      Set.mem_iInter.mpr fun m ↦ by
        fin_cases m
        change (EuclideanSpace.single 1 1 : InputSpace 2) ∈ (S (j 0) : Set (InputSpace 2))
        rw [hj0, SetLike.mem_coe, mem_neuronAffineHyperplane_iff]
        simp [W]
    have he₁_in1 : (EuclideanSpace.single 1 1 : InputSpace 2) ∈ (S (j 1) : Set (InputSpace 2)) :=
      hsub he₁_in
    rw [hj1, SetLike.mem_coe, mem_neuronAffineHyperplane_iff] at he₁_in1
    simp [W] at he₁_in1

end Papers.arxiv_2108_05643
