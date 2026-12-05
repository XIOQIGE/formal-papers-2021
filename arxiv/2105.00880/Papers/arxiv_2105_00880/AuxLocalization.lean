module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.BallsInBins
public import Papers.arxiv_2105_00880.AuxCycleDecomp
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Auxiliary Monotone Process: Support and Trapping via Balls-in-Bins Embedding (Lemma 5.5)

This module proves Lemma 5.5 and the `antLaw` trapping transfer from
Dirk Erhard and Guilherme Reis, *Stochastic processes with competing reinforcements*,
`arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `antAuxLaw_double_out_null`: stopping-time vertex-departure embedding into `ballsInBinsLaw`.
- `antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_summable_inv`: summable-inverse trapping.
- `antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_lem55`: unified Lemma 5.5.
- `antLaw_antAuxGoodTrajSet_inter_double_out_null`,
  `antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero_of_unicyclic`,
  `antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero`: `antLaw` null-difference transfer.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5 (`\label{lemma:suppYn}`, lines 1172--1179)
  and Section 5.3 (`\label{sec:lemma:suppYn}`, lines 1410--1442).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private abbrev AntSt (V : Type*) (N : ℕ) := (Fin N → V) × (V → V → ℤ)
private abbrev evalAt {α : Type*} (n : ℕ) (ω : ℕ → α) : α := ω n
private lemma measure_inter_eq_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G A : Set α} (hae : ∀ᵐ ω ∂μ, ω ∈ G) : μ (G ∩ A) = μ A :=
  le_antisymm (measure_mono Set.inter_subset_right) ((measure_mono fun _ h ↦ (Classical.em
    (_ ∈ G)).elim (fun hg ↦ Or.inl ⟨hg, h⟩) Or.inr).trans ((measure_union_le (G ∩ A) Gᶜ).trans
    (by rw [show μ Gᶜ = 0 from ae_iff.mp hae, add_zero])))
private lemma hasAntFlowInvariant_parts {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c) :
    IsAntisymmCross c ∧ IsSupportedOnGraph G c ∧
      ∀ w : V, -(N : ℤ) ≤ antTotalFlow G c w ∧ (w ∉ antEndSet x → 0 ≤ antTotalFlow G c w) := by
  classical
  have h := (hasAntFlowInvariant_def G N x₀ x c).mp hinv
  exact ⟨h.1, h.2.1, fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩⟩
private lemma stopDigraph_closed_props {V : Type*} [Fintype V] (G : SimpleGraph V) {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    (∀ v ∈ antStopVerts G x c, ∃ w : V, (antStopDigraph G x c).Adj v w) ∧
    (∀ u v : V, (antStopDigraph G x c).Adj u v → v ∈ antStopVerts G x c) ∧
    (∀ j : Fin N, x j ∈ antStopVerts G x c) ∧
    (∀ u v : V, (antStopDigraph G x c).Adj u v → 0 ≤ c u v) :=
  let ⟨ha, hs, hf⟩ := hasAntFlowInvariant_parts hinv
  ⟨fun _ hv ↦ antStopDigraph_exists_adj G x c ha hs hstop hf hv,
    fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.1,
    fun j ↦ antStopVerts_eq_union G x c ▸ Or.inl (mem_antEndSet_iff.mpr ⟨j, rfl⟩),
    fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.2.2.le⟩
private lemma measurable_fst_seq {V : Type*} [MeasurableSpace V] (N : ℕ) :
    Measurable (fun ω : ℕ → AntSt V N ↦ fun n ↦ (ω n).1) :=
  measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)
private lemma measurableSet_piLE_of_equiv {α : Type*} [MeasurableSpace α] (m : ℕ)
    {S : Set (ℕ → α)} (P : (Fin (m + 1) → α) → Prop) (hP : MeasurableSet {w | P w})
    (hiff : ∀ ω : ℕ → α, ω ∈ S ↔ P (fun i : Fin (m + 1) ↦ ω i.1)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) m] S := by
  rw [show S = {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ {w | P w}} from Set.ext hiff,
    Filtration.piLE_eq_comap_prefix m]; exact ⟨_, hP, rfl⟩

/-! ### Section 4: Eliminating Branching via Balls-in-Bins Embedding -/
section DoubleOutNull
variable {V : Type*}

private abbrev ZOut (D : Digraph V) (z : V) := {u : V // D.Adj z u}
private abbrev zBin (D : Digraph V) (z : V) (c : V → V → ℤ) (v : ZOut D z) : ℕ := (c z v.1).toNat
private lemma antAuxCrossUpdate_apply_eq [DecidableEq V] (c : V → V → ℤ) (x y z w : V) :
    antAuxCrossUpdate c x y z w = if x = z ∧ y = w then c z w + 1 else c z w := by
  by_cases h : x = z ∧ y = w
  · rcases h with ⟨rfl, rfl⟩; simp [antAuxCrossUpdate_self]
  · rw [antAuxCrossUpdate_of_ne _ fun p ↦ h ⟨(Prod.ext_iff.mp p).1.symm,
      (Prod.ext_iff.mp p).2.symm⟩, ite_eq_right h]
private def ValidAuxTraj {N : ℕ} (D : Digraph V) (W : Set V) (ξ₀ : AntSt V N) :
    Set (ℕ → AntSt V N) :=
  {ω | ω 0 = ξ₀ ∧ (∀ n j, (ω n).1 j ∈ W) ∧ ∀ n : ℕ, ∃ (j : Fin N) (w : V), D.Adj ((ω n).1 j) w ∧
    ω (n + 1) = (Function.update (ω n).1 j w, antAuxCrossUpdate (ω n).2 ((ω n).1 j) w)}
private lemma antAuxLaw_ae_validAuxTraj [Finite V] (D : Digraph V) (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] {W : Set V}
    (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    {ξ₀ : AntSt V N} (hξ₀ : ∀ j : Fin N, ξ₀.1 j ∈ W) :
    ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ₀, ω ∈ ValidAuxTraj D W ξ₀ := by
  filter_upwards [antAuxLaw_def D N W₁ hW₁ ξ₀ ▸ markovChainLaw_dirac_ae_apply_zero _ ξ₀,
    antAuxLaw_ae_mem_and_step D N W₁ hW₁ hout hclosed hξ₀] with ω h0' hs'
  exact ⟨h0', hs'.1, hs'.2⟩
private def zStepAt {N : ℕ} (z : V) (π : ℕ → Fin N → V) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ j : Fin N, π (n - 1) j = z ∧ π n j ≠ z
private noncomputable def zTP {N : ℕ} (z : V) (π : ℕ → Fin N → V) : WithTop ℕ := by
  classical
  exact if h : ∃ n : ℕ, zStepAt z π n then WithTop.some (Nat.find h) else ⊤
private noncomputable def zSP {N : ℕ} (z : V) : ℕ → (ℕ → Fin N → V) → WithTop ℕ
  | 0, _ => 0
  | k + 1, π => WithTop.recTopCoe ⊤ (fun r ↦ WithTop.some r + zTP z (pathTail π r)) (zSP z k π)
private noncomputable def zT {N : ℕ} (z : V) (ω : ℕ → AntSt V N) : WithTop ℕ :=
  zTP z (fun n ↦ (ω n).1)
private noncomputable def zS {N : ℕ} (z : V) (k : ℕ) (ω : ℕ → AntSt V N) : WithTop ℕ :=
  zSP z k (fun n ↦ (ω n).1)
private lemma wt_ex_le {x : WithTop ℕ} {m : ℕ} (h : x ≤ WithTop.some m) :
    ∃ n : ℕ, WithTop.some n = x ∧ n ≤ m :=
  let ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  ⟨n, hn, WithTop.coe_le_coe.mp (hn ▸ h)⟩
private lemma zTP_le_coe_iff {N : ℕ} (z : V) (π : ℕ → Fin N → V) (m : ℕ) :
    zTP z π ≤ WithTop.some m ↔ ∃ n : ℕ, n ≤ m ∧ zStepAt z π n := by
  classical
  unfold zTP; split_ifs with h
  · rw [WithTop.coe_le_coe]
    exact ⟨(⟨Nat.find h, ·, Nat.find_spec h⟩), fun ⟨_, m, n⟩ ↦ (Nat.find_le n).trans m⟩
  · exact ⟨fun t ↦ absurd (top_le_iff.mp t) WithTop.coe_ne_top, fun ⟨n, _, hn⟩ ↦ absurd ⟨n, hn⟩ h⟩
private lemma zTP_eq_coe_iff {N : ℕ} (z : V) (π : ℕ → Fin N → V) (n : ℕ) :
    zTP z π = WithTop.some n ↔ zStepAt z π n ∧ ∀ m < n, ¬ zStepAt z π m := by
  classical
  unfold zTP; split_ifs with h
  · rw [WithTop.coe_eq_coe]; exact ⟨(· ▸ ⟨Nat.find_spec h, fun _ hm ↦ Nat.find_min h hm⟩),
      fun ⟨hn, hm⟩ ↦ le_antisymm (Nat.find_le hn) (not_lt.mp fun l ↦ hm _ l (Nat.find_spec h))⟩
  · exact ⟨(absurd · WithTop.top_ne_coe), fun ⟨hn, _⟩ ↦ absurd ⟨n, hn⟩ h⟩
private lemma zSP_succ_top {N : ℕ} {z : V} {k : ℕ} {π : ℕ → Fin N → V} (hk : zSP z k π = ⊤) :
    zSP z (k + 1) π = ⊤ := by rw [zSP, hk, WithTop.recTopCoe_top]
private lemma zSP_succ_coe {N : ℕ} {z : V} {k r : ℕ} {π : ℕ → Fin N → V}
    (hk : zSP z k π = WithTop.some r) :
    zSP z (k + 1) π = WithTop.some r + zTP z (pathTail π r) := by rw [zSP, hk]; rfl
private lemma zSP_succ_some {N : ℕ} {z : V} {k r : ℕ} {π : ℕ → Fin N → V}
    (h : zSP z (k + 1) π = WithTop.some r) : ∃ r₀ d, zSP z k π = WithTop.some r₀ ∧
      zTP z (pathTail π r₀) = WithTop.some d ∧ r = r₀ + d ∧ 1 ≤ d := by
  rcases eq_or_ne (zSP z k π) ⊤ with hk | hk
  · exact absurd (zSP_succ_top hk ▸ h) WithTop.top_ne_coe
  · obtain ⟨r₀, hr0⟩ := WithTop.ne_top_iff_exists.mp hk; rw [zSP_succ_coe hr0.symm] at h
    rcases eq_or_ne (zTP z (pathTail π r₀)) ⊤ with hd | hd
    · rw [hd, WithTop.add_top] at h; exact absurd h WithTop.top_ne_coe
    · obtain ⟨d, hd0⟩ := WithTop.ne_top_iff_exists.mp hd
      rw [← hd0, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
      exact ⟨r₀, d, hr0.symm, hd0.symm, h.symm, ((zTP_eq_coe_iff _ _ _).mp hd0.symm).1.1⟩
private lemma zSP_mono {N : ℕ} (z : V) (π : ℕ → Fin N → V) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    zSP z k₁ π ≤ zSP z k₂ π := by
  induction k₂ with
  | zero => exact (Nat.le_zero.mp hle).symm ▸ le_rfl
  | succ k₂ ih =>
    rcases Nat.le_succ_iff.mp hle with hle' | rfl; swap; · exact le_rfl
    refine (ih hle').trans ?_; rcases eq_or_ne (zSP z k₂ π) ⊤ with hk | hk
    · rw [zSP_succ_top hk]; exact le_top
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hk
      rw [zSP_succ_coe hr.symm, ← hr]; exact (le_self_add : WithTop.some r ≤ _)
private lemma zSP_lt_succ {N : ℕ} {z : V} {k : ℕ} {π : ℕ → Fin N → V} (h : zSP z (k + 1) π ≠ ⊤) :
    zSP z k π < zSP z (k + 1) π := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨_, _, hk, _, rfl, _⟩ := zSP_succ_some hr.symm; rw [hk, ← hr, WithTop.coe_lt_coe]; omega
private lemma zSP_le_untopA {N : ℕ} {z : V} {k : ℕ} {π : ℕ → Fin N → V} (h : zSP z k π ≠ ⊤) :
    k ≤ (zSP z k π).untopA := by
  induction k with | zero => simp | succ k ih =>
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
    obtain ⟨r₀, d, hk, _, rfl, _⟩ := zSP_succ_some hr.symm
    have hkr := ih (hk ▸ WithTop.coe_ne_top); rw [hk] at hkr; rw [← hr]
    change k ≤ r₀ at hkr; change _ ≤ r₀ + d; omega
private lemma zTP_congr_le {N : ℕ} (z : V) {m : ℕ} {π₁ π₂ : ℕ → Fin N → V}
    (h : ∀ t ≤ m, π₁ t = π₂ t) (hle : zTP z π₁ ≤ WithTop.some m) : zTP z π₁ = zTP z π₂ := by
  obtain ⟨n, hn, hle⟩ := wt_ex_le hle
  obtain ⟨⟨hn1, j, hj1, hj2⟩, hn_min⟩ := (zTP_eq_coe_iff z π₁ n).mp hn.symm
  rw [← hn]; symm; rw [zTP_eq_coe_iff]
  exact ⟨⟨hn1, j, (h (n - 1) (by omega)).symm ▸ hj1, (h n hle).symm ▸ hj2⟩, fun k hk ⟨h1, j', hj'⟩ ↦
    hn_min k hk ⟨h1, j', by rw [h (k - 1) (by omega), h k (by omega)]; exact hj'⟩⟩
private lemma zSP_congr_le {N : ℕ} (z : V) {m : ℕ} {π₁ π₂ : ℕ → Fin N → V}
    (h : ∀ t ≤ m, π₁ t = π₂ t) : ∀ k : ℕ, zSP z k π₁ ≤ WithTop.some m → zSP z k π₁ = zSP z k π₂
  | 0, _ => rfl
  | k + 1, hle => by
    obtain ⟨r, hr, _⟩ := wt_ex_le hle; obtain ⟨r₀, d, hr0, hd, rfl, _⟩ := zSP_succ_some hr.symm
    have hht := zTP_congr_le z (m := m - r₀) (π₁ := pathTail π₁ r₀) (π₂ := pathTail π₂ r₀)
      (fun t ht ↦ by simp only [pathTail_apply]; exact h (t + r₀) (by omega))
      (hd ▸ WithTop.coe_le_coe.mpr (by omega))
    rw [zSP_succ_coe hr0, zSP_succ_coe ((zSP_congr_le z h k (hr0 ▸ WithTop.coe_le_coe.mpr
      (by omega))).symm.trans hr0), hht]
private lemma pathTail_fst {N : ℕ} (ω : ℕ → AntSt V N) (n : ℕ) :
    pathTail (fun t ↦ (ω t).1) n = fun t ↦ (pathTail ω n t).1 :=
  funext fun _ ↦ by simp [pathTail_apply]
private lemma isStop_zT [Finite V] (N : ℕ) [MeasurableSpace V] [DiscreteMeasurableSpace V] (z : V) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ AntSt V N)) (zT z) := fun m ↦
  measurableSet_piLE_of_equiv m (fun w : Fin (m + 1) → AntSt V N ↦ ∃ n : Fin (m + 1), 1 ≤ n.1 ∧
      ∃ j : Fin N, (w ⟨n.1 - 1, lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩).1 j = z ∧ (w n).1 j ≠ z)
    MeasurableSet.of_discrete fun _ ↦ by
      simp only [zT, zTP_le_coe_iff, zStepAt, Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hnm, h⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hnm⟩, h⟩,
        fun ⟨n, h⟩ ↦ ⟨n.1, Nat.lt_succ_iff.mp n.2, h⟩⟩
private lemma isStop_zS [Finite V] (N : ℕ) [MeasurableSpace V] [DiscreteMeasurableSpace V] (z : V)
    (k : ℕ) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ AntSt V N)) (zS z k) := by
  induction k with | zero => exact isStoppingTime_const _ 0 | succ k ih =>
    intro m; change MeasurableSet[Filtration.piLE m] _
    rw [show {ω : ℕ → AntSt V N | zS z (k + 1) ω ≤ WithTop.some m} = ⋃ n ∈ Finset.range (m + 1),
        ({ω | zS z k ω = WithTop.some n} ∩ {ω | zT z (pathTail ω n) ≤ WithTop.some (m - n)}) by
      ext ω; simp only [zS, zT, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff, Set.mem_inter_iff]; constructor
      · intro hle; obtain ⟨r, hr, _⟩ := wt_ex_le hle
        obtain ⟨n, d, hn, hd, rfl, _⟩ := zSP_succ_some hr.symm
        exact ⟨n, by omega, hn, by rw [← pathTail_fst, hd, WithTop.coe_le_coe]; omega⟩
      · rintro ⟨n, hnm, hn, hd⟩; obtain ⟨d, hd_eq, _⟩ := wt_ex_le hd
        rw [zSP_succ_coe hn, pathTail_fst, ← hd_eq, ← WithTop.coe_add, WithTop.coe_le_coe]; omega]
    refine Finset.measurableSet_biUnion _ fun n hn ↦ MeasurableSet.inter ((Filtration.piLE.mono
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) _ (ih.measurableSet_eq_of_countable n))
      (measurableSet_piLE_of_equiv m (fun w : Fin (m + 1) → AntSt V N ↦ ∃ r : Fin (m - n + 1),
          1 ≤ r.1 ∧ ∃ j : Fin N,
            (w ⟨(r.1 - 1) + n, by have := Finset.mem_range.mp hn; omega⟩).1 j = z ∧
            (w ⟨r.1 + n, by have := Finset.mem_range.mp hn; omega⟩).1 j ≠ z)
        MeasurableSet.of_discrete fun _ ↦ by
          simp only [zT, zTP_le_coe_iff, zStepAt, Set.mem_ofPred_eq, pathTail_apply]
          exact ⟨fun ⟨r, hrm, h⟩ ↦ ⟨⟨r, Nat.lt_succ_of_le hrm⟩, h⟩,
            fun ⟨r, h⟩ ↦ ⟨r.1, Nat.lt_succ_iff.mp r.2, h⟩⟩)
private lemma binOf_antAuxCrossUpdate {D : Digraph V} {z : V} [DecidableEq (ZOut D z)]
    (c c' : V → V → ℤ) (hc_nn : ∀ u : V, D.Adj z u → 0 ≤ c z u)
    (hrow : ∀ u : V, D.Adj z u → c' z u = c z u) {w : V} (hw : D.Adj z w) :
    zBin D z (antAuxCrossUpdate c' z w) = ballsInBinsAdd (zBin D z c) ⟨w, hw⟩ := by
  classical
  ext ⟨u, hu⟩; dsimp only [zBin]; rw [antAuxCrossUpdate_apply_eq, hrow u hu]
  by_cases h : u = w
  · subst h; rw [ite_eq_left ⟨rfl, rfl⟩, ballsInBinsAdd_apply_self]
    exact (Int.toNat_add (hc_nn u hu) zero_le_one).trans (by simp [zBin])
  · rw [ite_eq_right fun p ↦ h p.2.symm,
      ballsInBinsAdd_apply_of_ne _ _ fun e ↦ h (congrArg Subtype.val e)]
private lemma antAuxKernel_zDep_factor [Finite V] (D : Digraph V) (hloop : D.IsLoopless) (N : ℕ)
    [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {W : Set V} (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (z : V) [Fintype (ZOut D z)]
    [DecidableEq (ZOut D z)] [Nonempty (ZOut D z)] (s s' : AntSt V N)
    (hs'W : ∀ j : Fin N, s'.1 j ∈ W) (hs_nn : ∀ u : V, D.Adj z u → 0 ≤ s.2 z u)
    (hrow : ∀ u : V, D.Adj z u → s'.2 z u = s.2 z u) (u : ZOut D z) :
    antAuxKernel D N W₁ hW₁ s' {s'' | zBin D z s''.2 = ballsInBinsAdd (zBin D z s.2) u} =
      ballsInBinsKernel W₁ hW₁ (zBin D z s.2) {ballsInBinsAdd (zBin D z s.2) u} *
        antAuxKernel D N W₁ hW₁ s'
          {s'' | ∃ v : ZOut D z, zBin D z s''.2 = ballsInBinsAdd (zBin D z s.2) v} := by
  classical
  let _ := Fintype.ofFinite V; set B := zBin D z s.2; let κ := antAuxKernel D N W₁ hW₁
  let Pairs := Finset.univ.filter fun p : Fin N × V ↦ D.Adj (s'.1 p.1) p.2
  let tgt : Fin N × V → AntSt V N :=
    fun p ↦ (Function.update s'.1 p.1 p.2, antAuxCrossUpdate s'.2 (s'.1 p.1) p.2)
  have htgt_inj : Set.InjOn tgt (Pairs : Set (Fin N × V)) := fun ⟨j₁, v₁⟩ h₁ ⟨j₂, v₂⟩ _ heq ↦ by
    have hf : Function.update s'.1 j₁ v₁ = Function.update s'.1 j₂ v₂ := (Prod.ext_iff.mp heq).1
    obtain rfl : j₁ = j₂ := by_contra fun hne ↦ hloop.ne_of_adj (Finset.mem_filter.mp h₁).2
      (by simpa [Function.update_of_ne hne] using (congrFun hf j₁).symm)
    exact Prod.ext rfl (by simpa using congrFun hf j₁)
  have hker (A : Set (AntSt V N)) : κ s' A = ∑ p ∈ Pairs.filter (tgt · ∈ A), κ s' {tgt p} := by
    have hsupp : κ s' (↑(Pairs.image tgt) : Set (AntSt V N))ᶜ = 0 :=
      (Set.biUnion_of_singleton _ ▸ measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ h ↦
        antAuxKernel_apply_eq_zero D N W₁ hW₁ (fun j ↦ hout _ (hs'W j)) fun j v ha heq ↦
          h (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, v⟩, by simp [Pairs, ha], heq.symm⟩))
    rw [← measure_inter_eq_of_ae_mem (G := ↑(Pairs.image tgt)) (ae_iff.mpr hsupp),
      show (↑(Pairs.image tgt) : Set (AntSt V N)) ∩ A = ⋃ p ∈ Pairs.filter (tgt · ∈ A), {tgt p}
        by ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Set.mem_iUnion,
          Finset.mem_filter, Set.mem_singleton_iff]
           exact ⟨fun ⟨⟨p, hp, h⟩, hA⟩ ↦ ⟨p, ⟨hp, h ▸ hA⟩, h.symm⟩,
             fun ⟨p, ⟨hp, hA⟩, h⟩ ↦ ⟨⟨p, hp, h.symm⟩, h ▸ hA⟩⟩,
      measure_biUnion_finset (fun _ h₁ _ h₂ hn ↦ Set.disjoint_singleton.mpr fun e ↦ hn
        (htgt_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 e))
        (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hbin_eq {j : Fin N} {v : V} (hv : D.Adj z v) (hj : s'.1 j = z) :
      zBin D z (tgt (j, v)).2 = ballsInBinsAdd B ⟨v, hv⟩ := by
    change zBin D z (antAuxCrossUpdate s'.2 (s'.1 _) _) = _; rw [hj]
    exact binOf_antAuxCrossUpdate s.2 s'.2 hs_nn hrow hv
  have hbin_ne {j : Fin N} {v : V} (hj : s'.1 j ≠ z) : zBin D z (tgt (j, v)).2 = B :=
    funext fun w ↦ by dsimp only [zBin, tgt, B]; rw [antAuxCrossUpdate_apply_eq,
      ite_eq_right (·.1 |> hj), hrow w.1 w.2]
  have hnot_add (w : ZOut D z) (h : B = ballsInBinsAdd B w) : False := by
    have := congrFun h w; rw [ballsInBinsAdd_apply_self] at this; omega
  let Jz := Finset.univ.filter fun j : Fin N ↦ s'.1 j = z
  have hden_eq {j : Fin N} (hj : j ∈ Jz) :
      (∑ w ∈ Finset.univ.filter (D.Adj (s'.1 j) ·), W₁ (s'.2 (s'.1 j) w).toNat) =
        ∑ w : ZOut D z, W₁ (B w) := by
    rw [(Finset.mem_filter.mp hj).2]; exact Finset.sum_bij (fun w hw ↦ ⟨w,
      (Finset.mem_filter.mp hw).2⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦
      congrArg Subtype.val h) (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩,
      Subtype.eta w w.2⟩) fun w hw ↦ by
        dsimp only [zBin, B]; rw [hrow w (Finset.mem_filter.mp hw).2]
  have hden_pos : 0 < ∑ w : ZOut D z, W₁ (B w) := Finset.sum_pos (fun _ _ ↦ hW₁ _)
    Finset.univ_nonempty
  have hv_val (v : ZOut D z) : κ s' {s'' | zBin D z s''.2 = ballsInBinsAdd B v} =
      ENNReal.ofReal ((Jz.card : ℝ) * ((1 / (N : ℝ)) * (W₁ (B v) / ∑ w, W₁ (B w)))) := by
    let embV : Fin N ↪ Fin N × V := ⟨(·, v.1), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hfilt : Pairs.filter (fun p ↦ zBin D z (tgt p).2 = ballsInBinsAdd B v) = Jz.map embV := by
      ext ⟨j, w⟩; simp only [Pairs, Jz, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, embV]; refine ⟨fun ⟨hadj, hbin⟩ ↦ ?_, fun ⟨j', hj', heq⟩ ↦ ?_⟩
      · by_cases hj : s'.1 j = z
        · exact ⟨j, hj, Prod.ext rfl (congrArg Subtype.val (ballsInBinsAdd_right_injective B
            ((hbin_eq (hj ▸ hadj) hj).symm.trans hbin))).symm⟩
        · exact absurd ((hbin_ne hj).symm.trans hbin) (hnot_add v)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hj' ▸ v.2, hbin_eq v.2 hj'⟩
    rw [hker]; simp only [Set.mem_ofPred_eq]; rw [hfilt, Finset.sum_map]
    change ∑ j ∈ Jz, κ s' {tgt (j, v.1)} = _
    rw [Finset.sum_congr rfl fun j hj ↦ show κ s' {tgt (j, v.1)} =
        ENNReal.ofReal ((1 / (N : ℝ)) * (W₁ (B v) / ∑ w, W₁ (B w))) by
      have hjz : s'.1 j = z := (Finset.mem_filter.mp hj).2; dsimp only [tgt]
      rw [antAuxKernel_apply_step D hloop N W₁ hW₁ s' (hjz ▸ v.2), hden_eq hj, hjz, hrow v.1 v.2],
      Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
  have hany_val : κ s' {s'' | ∃ v : ZOut D z, zBin D z s''.2 = ballsInBinsAdd B v} =
      ENNReal.ofReal ((Jz.card : ℝ) * (1 / (N : ℝ))) := by
    rw [show {s'' : AntSt V N | ∃ v : ZOut D z, zBin D z s''.2 = ballsInBinsAdd B v} =
        ⋃ v ∈ (Finset.univ : Finset (ZOut D z)), {s'' | zBin D z s''.2 = ballsInBinsAdd B v} by
      ext; simp, measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hab (ballsInBinsAdd_right_injective B ((Set.mem_ofPred_eq.mp h1).symm.trans
          (Set.mem_ofPred_eq.mp h2)))) (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hv_val]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (div_nonneg (hW₁ _).le hden_pos.le))]
    congr 1; rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, div_self hden_pos.ne',
      mul_one]
  rw [hv_val u, hany_val, ballsInBinsKernel_apply_singleton_add,
    ← ENNReal.ofReal_mul (div_nonneg (hW₁ _).le hden_pos.le)]; congr 1; ring
private lemma row_const_before_zT {N : ℕ} (D : Digraph V) (hloop : D.IsLoopless) (z : V)
    {s : AntSt V N} {η : ℕ → AntSt V N} (h0 : η 0 = s)
    (hstep : ∀ n : ℕ, ∃ (j : Fin N) (w : V), D.Adj ((η n).1 j) w ∧
      η (n + 1) = (Function.update (η n).1 j w, antAuxCrossUpdate (η n).2 ((η n).1 j) w))
    {n : ℕ} (hmin : ∀ m < n, ¬ zStepAt z (fun k ↦ (η k).1) m) :
    ∀ r < n, ∀ v : V, D.Adj z v → (η r).2 z v = s.2 z v := by
  intro r hr v _; induction r with | zero => rw [h0] | succ r ih =>
    rcases hstep r with ⟨jr, wr, ha, heq⟩
    have hne : (η r).1 jr ≠ z := fun hz ↦ hmin (r + 1) hr ⟨by omega, jr, hz, by
      change (η (r + 1)).1 jr ≠ z; rw [heq]; dsimp only
      rw [Function.update_self]; exact hz ▸ (hloop.ne_of_adj ha).symm⟩
    rw [heq]; dsimp only; rw [antAuxCrossUpdate_of_ne _ fun p ↦ hne (Prod.ext_iff.mp p).1.symm]
    exact ih (Nat.lt_of_succ_lt hr)
private lemma antAuxLaw_zT_le [Finite V] (D : Digraph V) (hloop : D.IsLoopless) (N : ℕ) [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] {W : Set V}
    (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    (z : V) [Fintype (ZOut D z)] [DecidableEq (ZOut D z)] [Nonempty (ZOut D z)] (s : AntSt V N)
    (hsW : ∀ j : Fin N, s.1 j ∈ W) (hs_nn : ∀ u : V, D.Adj z u → 0 ≤ s.2 z u)
    (b_next : ZOut D z → ℕ) :
    antAuxLaw D N W₁ hW₁ s {η | zT z η ≠ ⊤ ∧ zBin D z (stoppedValue evalAt (zT z) η).2 = b_next} ≤
      ballsInBinsKernel W₁ hW₁ (zBin D z s.2) {b_next} := by
  classical
  let _ := Fintype.ofFinite V; set B := zBin D z s.2; let P := antAuxLaw D N W₁ hW₁ s
  change P _ ≤ _
  rw [← measure_inter_eq_of_ae_mem (antAuxLaw_ae_validAuxTraj D N W₁ hW₁ hout hclosed hsW)]
  by_cases hex_u : ∃ u : ZOut D z, b_next = ballsInBinsAdd B u
  · rcases hex_u with ⟨u, rfl⟩
    let NoDep (t : ℕ) : Set (ℕ → AntSt V N) := {η | η 0 = s ∧
      (∀ r ≤ t, ∀ j, (η r).1 j ∈ W) ∧ ∀ r ≤ t, ∀ v : V, D.Adj z v → (η r).2 z v = s.2 z v}
    let Cu : Set (AntSt V N) := {s'' | zBin D z s''.2 = ballsInBinsAdd B u}
    let Cany : Set (AntSt V N) := {s'' | ∃ v : ZOut D z, zBin D z s''.2 = ballsInBinsAdd B v}
    have hNDm (t : ℕ) : MeasurableSet[Filtration.piLE t] (NoDep t) := measurableSet_piLE_of_equiv t
      (fun w : Fin (t + 1) → AntSt V N ↦ w 0 = s ∧ (∀ r, ∀ j, (w r).1 j ∈ W) ∧
        ∀ r, ∀ v : V, D.Adj z v → (w r).2 z v = s.2 z v) MeasurableSet.of_discrete fun _ ↦
      ⟨fun ⟨a, b, c⟩ ↦ ⟨a, fun r ↦ b r.1 (Nat.le_of_lt_succ r.2),
          fun r ↦ c r.1 (Nat.le_of_lt_succ r.2)⟩,
        fun ⟨a, b, c⟩ ↦ ⟨a, fun r hr ↦ b ⟨r, Nat.lt_succ_of_le hr⟩,
          fun r hr ↦ c ⟨r, Nat.lt_succ_of_le hr⟩⟩⟩
    have hsub : ValidAuxTraj D W s ∩ {η | zT z η ≠ ⊤ ∧
        zBin D z (stoppedValue evalAt (zT z) η).2 = ballsInBinsAdd B u} ⊆
        ⋃ t : ℕ, NoDep t ∩ ((fun η ↦ η (t + 1)) ⁻¹' Cu) := by
      rintro η ⟨⟨h0, hW, hstep⟩, hne, hbin⟩; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨hzs, hn_min⟩ := (zTP_eq_coe_iff z (fun k ↦ (η k).1) n).mp hn.symm
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 1 := ⟨n - 1, (Nat.sub_add_cancel hzs.1).symm⟩
      have hsq : stoppedValue evalAt (zT z) η = η (t + 1) := by
        change η (zT z η).untopA = _; rw [← hn]; rfl
      exact Set.mem_iUnion.mpr ⟨t, ⟨h0, fun r _ ↦ hW r, fun r hr ↦ row_const_before_zT D hloop z h0
        hstep hn_min r (by omega)⟩, by change zBin D z (η (t + 1)).2 = _; rw [← hsq]; exact hbin⟩
    have hdisj : Pairwise fun t₁ t₂ : ℕ ↦ Disjoint (NoDep t₁ ∩ ((fun η ↦ η (t₁ + 1)) ⁻¹' Cany))
        (NoDep t₂ ∩ ((fun η ↦ η (t₂ + 1)) ⁻¹' Cany)) := by
      intro t₁ t₂ hne; wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      rw [Set.disjoint_left]; rintro η ⟨_, ⟨v, hv⟩⟩ ⟨⟨_, _, hrow2⟩, _⟩
      have hbad := congrFun (((funext fun w ↦ by dsimp only [zBin, B]; rw [hrow2 (t₁ + 1) (by omega)
        w.1 w.2] : zBin D z (η (t₁ + 1)).2 = B)).symm.trans hv) v
      rw [ballsInBinsAdd_apply_self] at hbad; omega
    have hstep_le (t : ℕ) : P (NoDep t ∩ ((fun η ↦ η (t + 1)) ⁻¹' Cu)) =
        ballsInBinsKernel W₁ hW₁ B {ballsInBinsAdd B u} *
          P (NoDep t ∩ ((fun η ↦ η (t + 1)) ⁻¹' Cany)) := by
      dsimp only [P]; rw [antAuxLaw_def, Measure.markovChainLaw_inter_preimage_eval_succ
          (Measure.dirac s) (antAuxKernel D N W₁ hW₁) t (hNDm t) MeasurableSet.of_discrete,
        Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s)
          (antAuxKernel D N W₁ hW₁) t (hNDm t) MeasurableSet.of_discrete,
        setLIntegral_congr_fun (Filtration.le _ t _ (hNDm t)) fun η hη ↦ antAuxKernel_zDep_factor
          D hloop N W₁ hW₁ hout z s (η t) (hη.2.1 t le_rfl) hs_nn (hη.2.2 t le_rfl) u]
      exact lintegral_const_mul _
        ((Kernel.measurable_coe _ MeasurableSet.of_discrete).comp (measurable_pi_apply t))
    calc P (ValidAuxTraj D W s ∩ _) ≤ ∑' t : ℕ, P (NoDep t ∩ ((fun η ↦ η (t + 1)) ⁻¹' Cu)) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ = ballsInBinsKernel W₁ hW₁ B {ballsInBinsAdd B u} *
            P (⋃ t : ℕ, NoDep t ∩ ((fun η ↦ η (t + 1)) ⁻¹' Cany)) := by
          simp_rw [hstep_le, ENNReal.tsum_mul_left]
          rw [← measure_iUnion hdisj fun t ↦ (Filtration.le _ t _ (hNDm t)).inter
            (MeasurableSet.of_discrete.preimage (measurable_pi_apply (t + 1)))]
      _ ≤ ballsInBinsKernel W₁ hW₁ B {ballsInBinsAdd B u} := by
          simpa using mul_le_mul_of_nonneg_left prob_le_one bot_le
  · suffices h : ValidAuxTraj D W s ∩ {η | zT z η ≠ ⊤ ∧ zBin D z
        (stoppedValue evalAt (zT z) η).2 = b_next} = ∅ by rw [h, measure_empty]; exact bot_le
    ext η; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h0, _, hstep⟩, hne, hbin⟩; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨⟨_, j, hj⟩, hn_min⟩ := (zTP_eq_coe_iff z (fun k ↦ (η k).1) n).mp hn.symm
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 1 := ⟨n - 1, by omega⟩
    have hrow_t := row_const_before_zT D hloop z h0 hstep hn_min t (Nat.lt_succ_self t)
    rcases hstep t with ⟨jt, wt, hadjt, heqt⟩
    obtain rfl : jt = j := by_contra fun hne_j ↦ hj.2 (by
      have hupd := congrFun (congrArg Prod.fst heqt) j; dsimp only at hupd
      rw [Function.update_of_ne (Ne.symm hne_j)] at hupd; exact hupd.trans hj.1)
    have hjz : (η t).1 jt = z := hj.1; have hadjz : D.Adj z wt := hjz ▸ hadjt
    have hsq : stoppedValue evalAt (zT z) η = η (t + 1) := by
      change η (zT z η).untopA = _; rw [← hn]; rfl
    refine hex_u ⟨⟨wt, hadjz⟩, hbin.symm.trans ?_⟩; rw [hsq, heqt]
    change zBin D z (antAuxCrossUpdate (η t).2 ((η t).1 jt) wt) = _; rw [hjz]
    exact binOf_antAuxCrossUpdate s.2 (η t).2 hs_nn hrow_t hadjz
private lemma measurableSet_bins_prefix_eq {S : Type*} [Countable S] (n : ℕ)
    (b : Fin (n + 1) → S → ℕ) : MeasurableSet {η : ℕ → S → ℕ | ∀ i : Fin (n + 1), η i.1 = b i} :=
  (by ext; simp : {η : ℕ → S → ℕ | ∀ i : Fin (n + 1), η i.1 = b i} =
      ⋂ i : Fin (n + 1), (fun η : ℕ → S → ℕ ↦ η i.1) ⁻¹' {b i}) ▸
    .iInter fun i ↦ (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
private lemma ballsInBinsLaw_prefix_eq_map {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (b₀ : S → ℕ) (n : ℕ) (b : Fin (n + 1) → S → ℕ) :
    ballsInBinsLaw W₁ hW₁ b₀ {η | ∀ i : Fin (n + 1), η i.1 = b i} =
      ((ballsInBinsLaw W₁ hW₁ b₀).map fun η (i : Fin (n + 1)) ↦ η i.1) {b} := by
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (measurableSet_singleton b)]; congr 1; ext η; simp [funext_iff]
private lemma antAuxLaw_zS_le [Finite V] (D : Digraph V) (hloop : D.IsLoopless) (N : ℕ) [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V] {W : Set V}
    (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    (z : V) [Fintype (ZOut D z)] [DecidableEq (ZOut D z)] [Nonempty (ZOut D z)] (ξ₀ : AntSt V N) :
    ∀ (k : ℕ) (b : Fin (k + 1) → ZOut D z → ℕ),
      antAuxLaw D N W₁ hW₁ ξ₀ ({ω | ∀ i : Fin (k + 1),
          (∀ j : Fin N, (stoppedValue evalAt (zS z i.1) ω).1 j ∈ W) ∧
          (∀ u : V, D.Adj z u → 0 ≤ (stoppedValue evalAt (zS z i.1) ω).2 z u) ∧
          zBin D z (stoppedValue evalAt (zS z i.1) ω).2 = b i} ∩ {ω | zS z k ω ≠ ⊤}) ≤
        ballsInBinsLaw W₁ hW₁ (zBin D z ξ₀.2) {η | ∀ i : Fin (k + 1), η i.1 = b i} := by
  classical
  let _ := Fintype.ofFinite V
  let Aset (k : ℕ) (b : Fin (k + 1) → ZOut D z → ℕ) : Set (ℕ → AntSt V N) :=
    {ω | ∀ i : Fin (k + 1), let s := stoppedValue evalAt (zS z i.1) ω
      (∀ j : Fin N, s.1 j ∈ W) ∧ (∀ u : V, D.Adj z u → 0 ≤ s.2 z u) ∧ zBin D z s.2 = b i}
  intro k; induction k with
  | zero =>
    intro b; have h0_ae : ∀ᵐ ω ∂antAuxLaw D N W₁ hW₁ ξ₀, ω 0 = ξ₀ :=
      antAuxLaw_def D N W₁ hW₁ ξ₀ ▸ markovChainLaw_dirac_ae_apply_zero _ ξ₀
    by_cases hb0 : b 0 = zBin D z ξ₀.2
    · rw [(mem_ae_iff_prob_eq_one (measurableSet_bins_prefix_eq 0 b)).mp
        ((ae_pure_add_ballsInBinsLaw W₁ hW₁ _).mono fun η hη i ↦ by
          rw [Fin.eq_zero i, Fin.val_zero, hη.1, hb0])]; exact prob_le_one
    · refine le_trans (le_of_eq (measure_mono_null (t := {ω | ¬ ω 0 = ξ₀}) (fun ω ⟨hA, _⟩ h0 ↦
        hb0 (by have hb : zBin D z (ω 0).2 = b 0 := (hA 0).2.2; rw [h0] at hb; exact hb.symm))
        (ae_iff.mp h0_ae))) bot_le
  | succ k ih =>
    intro b; let b' := Fin.init b; let τk := zS (N := N) z k; have hτk := isStop_zS N z k
    have hA_meas : MeasurableSet[hτk.measurableSpace] (Aset k b') :=
      (by ext; simp [Aset] : Aset k b' = ⋂ i : Fin (k + 1), stoppedValue evalAt (zS z i.1) ⁻¹'
        {s | (∀ j : Fin N, s.1 j ∈ W) ∧ (∀ u : V, D.Adj z u → 0 ≤ s.2 z u) ∧
          zBin D z s.2 = b' i}) ▸ .iInter fun i ↦ ((Filtration.adapted_piLE.measurable_stoppedValue
        (isStop_zS N z i.1)).mono ((isStop_zS N z i.1).measurableSpace_mono hτk fun ω ↦
          zSP_mono z _ (Nat.lt_succ_iff.mp i.2)) le_rfl) MeasurableSet.of_discrete
    let Blast : Set (ℕ → AntSt V N) := {η | zT z η ≠ ⊤ ∧
      zBin D z (stoppedValue evalAt (zT z) η).2 = b (Fin.last (k + 1))}
    have hBlast_meas : MeasurableSet Blast := let hτt := isStop_zT N z
      (by ext; simp [Blast] : Blast = (zT (N := N) z ⁻¹' {⊤})ᶜ ∩
        stoppedValue evalAt (zT z) ⁻¹' {s | zBin D z s.2 = b (Fin.last (k + 1))}) ▸
        ((measurableSet_singleton ⊤).preimage hτt.measurable').compl.inter
          ((measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n) hτt.measurable')
            MeasurableSet.of_discrete)
    have hsub : Aset (k + 1) b ∩ {ω | zS z (k + 1) ω ≠ ⊤} ⊆ Aset k b' ∩ {ω | τk ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τk ⁻¹' Blast := by
      rintro ω ⟨hA, hne⟩; have hkne : τk ω ≠ ⊤ := fun ht ↦ hne (zSP_succ_top ht)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hkne
      have hst1 : zS z (k + 1) ω = WithTop.some r + zT z (pathTail ω r) := by
        change zSP z (k + 1) (fun n ↦ (ω n).1) = WithTop.some r + zTP z (fun t ↦ (pathTail ω r t).1)
        rw [zSP_succ_coe hr.symm, pathTail_fst]
      have hd_ne : zT z (pathTail ω r) ≠ ⊤ := fun ht ↦ hne (by rw [hst1, ht, WithTop.add_top])
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hd_ne
      refine ⟨⟨fun i ↦ hA i.castSucc, hkne⟩, ?_⟩
      rw [Set.mem_preimage, show stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τk ω = pathTail ω r
        by change (shift (AntSt V N))^[(τk ω).untopA] ω = _
           rw [← hr]; exact (pathTail_eq_shift_iterate ω r).symm]
      refine ⟨hd_ne, ?_⟩
      have h1 : stoppedValue evalAt (zT z) (pathTail ω r) = ω (r + d) := by
        change pathTail ω r (zT z (pathTail ω r)).untopA = _
        rw [← hd, show (WithTop.some d).untopA = d from rfl, pathTail_apply, Nat.add_comm]
      have h2 : stoppedValue evalAt (zS z (k + 1)) ω = ω (r + d) := by
        change ω (zS z (k + 1) ω).untopA = _
        rw [hst1, ← hd, ← WithTop.coe_add, show (WithTop.some (r + d)).untopA = r + d from rfl]
      rw [h1, ← h2]; exact (hA (Fin.last (k + 1))).2.2
    have hconst_le : antAuxLaw D N W₁ hW₁ ξ₀ (Aset (k + 1) b ∩ {ω | zS z (k + 1) ω ≠ ⊤}) ≤
        ballsInBinsKernel W₁ hW₁ (b' (Fin.last k)) {b (Fin.last (k + 1))} *
          antAuxLaw D N W₁ hW₁ ξ₀ (Aset k b' ∩ {ω | τk ω ≠ ⊤}) := by
      refine (measure_mono hsub).trans ?_
      rw [antAuxLaw_def, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
        (Measure.dirac ξ₀) (antAuxKernel D N W₁ hW₁) hτk hA_meas hBlast_meas]
      refine (setLIntegral_mono' ((hτk.measurableSpace_le _ hA_meas).inter
        ((measurableSet_singleton ⊤).preimage hτk.measurable').compl) fun ω hω ↦ by
          rw [← antAuxLaw_def, ← (hω.1 (Fin.last k)).2.2]
          exact antAuxLaw_zT_le D hloop N W₁ hW₁ hout hclosed z _
            (hω.1 (Fin.last k)).1 (hω.1 (Fin.last k)).2.1 (b (Fin.last (k + 1)))).trans_eq
        (setLIntegral_const _ _)
    refine hconst_le.trans ((mul_le_mul_of_nonneg_left (ih b') bot_le).trans ?_)
    rw [ballsInBinsLaw_prefix_eq_map W₁ hW₁ (zBin D z ξ₀.2) k b',
      ballsInBinsLaw_prefix_eq_map W₁ hW₁ (zBin D z ξ₀.2) (k + 1) b, ballsInBinsLaw_def,
      markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton,
      Fin.prod_univ_castSucc, show ∏ i : Fin k, ballsInBinsKernel W₁ hW₁ (b' i.castSucc)
        {b' i.succ} = ∏ i : Fin k, ballsInBinsKernel W₁ hW₁ (b i.castSucc.castSucc)
          {b i.castSucc.succ} from Finset.prod_congr rfl fun i _ ↦ by
            simp [b', Fin.init, Fin.castSucc_succ],
      show b' 0 = b 0 from rfl, show b (Fin.last k).castSucc = b' (Fin.last k) from rfl,
      Fin.succ_last k]
    exact le_of_eq (by ac_rfl)


private noncomputable def prefixExt {N : ℕ} (T : ℕ) (π : Fin (T + 1) → Fin N → V) : ℕ → Fin N → V :=
  fun n ↦ if h : n ≤ T then π ⟨n, Nat.lt_succ_of_le h⟩ else π (Fin.last T)

private lemma zSP_prefixExt_eq {N : ℕ} (z : V) (T k : ℕ) (π : ℕ → Fin N → V)
    (hle : zSP z k π ≤ WithTop.some T) :
    zSP z k (prefixExt T (fun i : Fin (T + 1) ↦ π i.1)) = zSP z k π :=
  (zSP_congr_le z (π₁ := π) (π₂ := prefixExt T fun i ↦ π i.1)
    (fun _ ht ↦ by dsimp only [prefixExt]; rw [dite_eq_left ht]) k hle).symm

private def NoMonPrefix {N : ℕ} (D : Digraph V) (x₀ : Fin N → V) (z : V) (K M T : ℕ) :
    Set (Fin (T + 1) → Fin N → V) :=
  {π | antAuxGoodPrefix D x₀ T π ∧ zSP z (K + M) (prefixExt T π) ≤ WithTop.some T ∧
    ∀ u : ZOut D z, ∃ i : Fin (K + M), K ≤ i.1 ∧ ∃ r : ℕ, 1 ≤ r ∧ r ≤ T ∧
      zSP z (i.1 + 1) (prefixExt T π) = WithTop.some r ∧ ∃ j : Fin N,
        prefixExt T π (r - 1) j = z ∧ prefixExt T π r j ≠ z ∧ prefixExt T π r j ≠ u.1}

private def NoMonByBins (S : Type*) [DecidableEq S] (K M : ℕ) : Set (ℕ → S → ℕ) :=
  {η | ∀ u : S, ∃ n : ℕ, K ≤ n ∧ n < M ∧ η (n + 1) ≠ ballsInBinsAdd (η n) u}

private def NoMonAfterBins (S : Type*) [DecidableEq S] (K : ℕ) : Set (ℕ → S → ℕ) :=
  {η | ∀ u : S, ∃ n ≥ K, η (n + 1) ≠ ballsInBinsAdd (η n) u}

private lemma antAuxLiftPrefix_row_step [DecidableEq V] {N : ℕ} [NeZero N] {D : Digraph V}
    (hloop : D.IsLoopless) {x₀ : Fin N → V} (c₀ : V → V → ℤ) {T : ℕ}
    {π : Fin (T + 1) → Fin N → V} (hπ : antAuxGoodPrefix D x₀ T π) (z : V) (k : Fin T) (w : V) :
    (antAuxLiftPrefix c₀ π k.succ).2 z w =
      if π k.castSucc (antStepMover D π k) = z ∧ π k.succ (antStepMover D π k) = w then
        (antAuxLiftPrefix c₀ π k.castSucc).2 z w + 1
      else (antAuxLiftPrefix c₀ π k.castSucc).2 z w := by
  have hs := antStepMover_spec hπ k; rw [antAuxLiftPrefix_succ]; dsimp only
  rw [antAuxStepCrossUpdate_eq_of_adj hloop _ hs.1 hs.2, antAuxCrossUpdate_apply_eq]

private lemma zSP_row_eq {N : ℕ} [NeZero N] {D : Digraph V} (hloop : D.IsLoopless)
    {x₀ : Fin N → V} (c₀ : V → V → ℤ) {T : ℕ} {π : Fin (T + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix D x₀ T π) (z : V) {n r₀ r : ℕ} (hrT : r ≤ T)
    (hn : zSP z n (prefixExt T π) = WithTop.some r₀)
    (hn1 : zSP z (n + 1) (prefixExt T π) = WithTop.some r) (w : V) :
    (antAuxLiftPrefix c₀ π ⟨r - 1, Nat.lt_succ_of_le ((Nat.sub_le r 1).trans hrT)⟩).2 z w =
      (antAuxLiftPrefix c₀ π ⟨r₀, Nat.lt_succ_of_le (by
        have h := zSP_lt_succ (hn1 ▸ WithTop.coe_ne_top)
        rw [hn, hn1, WithTop.coe_lt_coe] at h; omega)⟩).2 z w := by
  classical
  obtain ⟨r₀', d, hr0', hd, _, _⟩ := zSP_succ_some hn1; rw [hn, WithTop.coe_eq_coe] at hr0'
  subst hr0'; have hmin := ((zTP_eq_coe_iff z (pathTail (prefixExt T π) r₀) d).mp hd).2
  suffices hrec : ∀ t : ℕ, r₀ ≤ t → t ≤ r - 1 → ∀ ht : t < T + 1,
      (antAuxLiftPrefix c₀ π ⟨t, ht⟩).2 z w =
        (antAuxLiftPrefix c₀ π ⟨r₀, Nat.lt_succ_of_le (by omega)⟩).2 z w from
    hrec (r - 1) (by omega) le_rfl _
  intro t ht1 _ ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1; induction m with
  | zero => rfl
  | succ m ih =>
    let rk : Fin T := ⟨r₀ + m, by omega⟩
    have hnez : π rk.castSucc (antStepMover D π rk) ≠ z := fun hz ↦ hmin (m + 1) (by omega)
      ⟨by omega, antStepMover D π rk, (by
        rw [pathTail_apply, pathTail_apply, show m + 1 - 1 + r₀ = r₀ + m by omega,
          show m + 1 + r₀ = r₀ + m + 1 by omega, prefixExt, prefixExt,
          dite_eq_left (by omega), dite_eq_left (by omega)]
        exact ⟨hz, hz ▸ (hloop.ne_of_adj (antStepMover_spec hπ rk).2).symm⟩)⟩
    have hs := antAuxLiftPrefix_row_step hloop c₀ hπ z rk w
    rw [ite_eq_right (mt And.left hnez)] at hs; exact hs.trans (ih (by omega) (by omega) _)

private lemma antAuxLaw_noMonPrefix_le [Finite V] (D : Digraph V) (hloop : D.IsLoopless) (N : ℕ)
    [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {W : Set V} (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    (ξ₀ : AntSt V N) (hξ₀W : ∀ j : Fin N, ξ₀.1 j ∈ W) (z : V) [Fintype (ZOut D z)]
    [DecidableEq (ZOut D z)] [Nonempty (ZOut D z)] (hξ₀nn : ∀ u : V, D.Adj z u → 0 ≤ ξ₀.2 z u)
    (K M T : ℕ) :
    antAuxLaw D N W₁ hW₁ ξ₀ {ω | (fun i : Fin (T + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D ξ₀.1 z K M T} ≤
      ballsInBinsLaw W₁ hW₁ (zBin D z ξ₀.2) (NoMonByBins (ZOut D z) K (K + M)) := by
  classical
  let _ := Fintype.ofFinite V; let P := antAuxLaw D N W₁ hW₁ ξ₀
  set BL := ballsInBinsLaw W₁ hW₁ (zBin D z ξ₀.2)
  have hlift_nn (π : Fin (T + 1) → Fin N → V) (hπ : antAuxGoodPrefix D ξ₀.1 T π)
      (k : Fin (T + 1)) (u : V) (hu : D.Adj z u) : 0 ≤ (antAuxLiftPrefix ξ₀.2 π k).2 z u := by
    induction k using Fin.inductionOn with
    | zero => rw [antAuxLiftPrefix_zero]; exact hξ₀nn u hu
    | succ rk _ => rw [antAuxLiftPrefix_row_step hloop ξ₀.2 hπ z rk u]; split_ifs <;> omega
  let bOf : (Fin (T + 1) → Fin N → V) → Fin (K + M + 1) → ZOut D z → ℕ := fun π i ↦ zBin D z
    (antAuxLiftPrefix ξ₀.2 π
      ⟨min (zSP z i.1 (prefixExt T π)).untopA T, Nat.lt_succ_of_le (min_le_right _ _)⟩).2
  let Fb := ((Set.toFinite (NoMonPrefix D ξ₀.1 z K M T)).toFinset).image bOf
  have hsub_cov : ValidAuxTraj D W ξ₀ ∩
      {ω | (fun i : Fin (T + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D ξ₀.1 z K M T} ⊆ ⋃ b ∈ Fb,
        ({ω | ∀ i : Fin (K + M + 1),
          (∀ j : Fin N, (stoppedValue evalAt (zS z i.1) ω).1 j ∈ W) ∧
          (∀ u : V, D.Adj z u → 0 ≤ (stoppedValue evalAt (zS z i.1) ω).2 z u) ∧
          zBin D z (stoppedValue evalAt (zS z i.1) ω).2 = b i} ∩ {ω | zS z (K + M) ω ≠ ⊤}) := by
    rintro ω ⟨⟨h0, hW, hstep⟩, hnoMon⟩
    let π : Fin (T + 1) → Fin N → V := fun i ↦ (ω i.1).1; have hπ := hnoMon.1
    have hω_lift (r : ℕ) (hr : r < T + 1) : ω r = antAuxLiftPrefix ξ₀.2 π ⟨r, hr⟩ := by
      induction r with
      | zero => rw [h0, show (⟨0, hr⟩ : Fin (T + 1)) = 0 from rfl, antAuxLiftPrefix_zero]
                exact Prod.ext ((antAuxGoodPrefix_def _ _ _ _).mp hπ).1.symm rfl
      | succ r ih =>
        let rk : Fin T := ⟨r, Nat.lt_of_succ_lt_succ hr⟩; rcases hstep r with ⟨jr, wr, ha, hq⟩
        have hu : π rk.succ = Function.update (π rk.castSucc) jr wr :=
          show (ω (r + 1)).1 = _ by rw [hq]; rfl
        have hw : wr = π rk.succ jr := by rw [hu, Function.update_self]
        obtain rfl : jr = antStepMover D π rk := antStepMover_eq_of_adj hloop hπ (fun i hi ↦
            show π rk.castSucc i = π rk.succ i by rw [hu, Function.update_of_ne hi])
          (show D.Adj (π rk.castSucc jr) (π rk.succ jr) by rw [← hw]; exact ha)
        have hs := antStepMover_spec hπ rk
        rw [show (⟨r + 1, hr⟩ : Fin (T + 1)) = rk.succ from rfl, antAuxLiftPrefix_succ,
          antAuxStepCrossUpdate_eq_of_adj hloop _ hs.1 hs.2, hq, hw,
          congrArg Prod.snd (ih (Nat.lt_trans r.lt_succ_self hr))]
        exact Prod.ext (by rw [hw] at hu; exact hu.symm) rfl
    have h_step_eq (i : Fin (K + M + 1)) :
        zSP z i.1 (prefixExt T π) = zS z i.1 ω ∧ (zS z i.1 ω).untopA ≤ T := by
      have hl := (zSP_mono z (prefixExt T π) (Nat.lt_succ_iff.mp i.2)).trans hnoMon.2.1
      obtain ⟨r, hr, hrT⟩ := wt_ex_le hl
      have heq := zSP_congr_le z (π₁ := prefixExt T π) (π₂ := fun n ↦ (ω n).1)
        (fun _ ht ↦ by dsimp only [prefixExt]; rw [dite_eq_left ht]) i.1 hl
      exact ⟨heq, by change (zSP z i.1 (fun n ↦ (ω n).1)).untopA ≤ T; rw [← heq, ← hr]; exact hrT⟩
    refine Set.mem_iUnion.mpr ⟨bOf π, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem bOf
      ((Set.toFinite _).mem_toFinset.mpr hnoMon), fun i ↦ ?_, fun htop ↦ by
        have hi := (h_step_eq (Fin.last (K + M))).1; have hle := hnoMon.2.1
        change zSP z (K + M) (prefixExt T π) = _ at hi; dsimp only [Fin.val_last] at hi
        rw [hi, htop] at hle; exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top⟩⟩
    obtain ⟨heqi, hlei⟩ := h_step_eq i
    have hsq : stoppedValue evalAt (zS z i.1) ω = antAuxLiftPrefix ξ₀.2 π
        ⟨min (zSP z i.1 (prefixExt T π)).untopA T, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
      change ω (zS z i.1 ω).untopA = _; rw [hω_lift _ (Nat.lt_succ_of_le hlei)]
      congr 2; rw [heqi, min_eq_left hlei]
    exact ⟨fun j ↦ hW _ j, by rw [hsq]; exact hlift_nn π hπ _, by rw [hsq]⟩
  have h_fb_sub : (⋃ b ∈ Fb, {η : ℕ → ZOut D z → ℕ | ∀ i : Fin (K + M + 1), η i.1 = b i}) ⊆
      NoMonByBins (ZOut D z) K (K + M) := by
    rintro η hη u; obtain ⟨_, hbFb, hηb⟩ := Set.mem_iUnion₂.mp hη
    obtain ⟨π, hπFp, rfl⟩ := Finset.mem_image.mp hbFb
    have hnoMon := (Set.toFinite _).mem_toFinset.mp hπFp
    obtain ⟨i, hiK, r, hr1, hrT, hr_eq, j, hjz, hjnez, hjneu⟩ := hnoMon.2.2 u
    refine ⟨i.1, hiK, i.2, fun heq ↦ ?_⟩
    rcases eq_or_ne (zSP z i.1 (prefixExt T π)) ⊤ with hr0 | hne0
    · exact absurd (zSP_succ_top hr0) (hr_eq ▸ WithTop.coe_ne_top)
    · obtain ⟨r₀, hr0⟩ := WithTop.ne_top_iff_exists.mp hne0
      have hrow := zSP_row_eq hloop ξ₀.2 hnoMon.1 z hrT hr0.symm hr_eq u.1
      let rk : Fin T := ⟨r - 1, by omega⟩
      have hpr1 : prefixExt T π (r - 1) = π rk.castSucc := by
        dsimp only [prefixExt]; rw [dite_eq_left (by omega)]; rfl
      have hpr : prefixExt T π r = π rk.succ := by
        dsimp only [prefixExt]; rw [dite_eq_left hrT]; congr 1; exact Fin.ext (by dsimp [rk]; omega)
      rw [hpr1] at hjz; rw [hpr] at hjnez hjneu
      obtain rfl : j = antStepMover D π rk := by_contra fun hn ↦
        hjnez (((antStepMover_spec hnoMon.1 rk).1 j hn).symm.trans hjz)
      have hsu : (antAuxLiftPrefix ξ₀.2 π ⟨r, Nat.lt_succ_of_le hrT⟩).2 z u.1 =
          (antAuxLiftPrefix ξ₀.2 π ⟨r - 1, Nat.lt_succ_of_le ((Nat.sub_le r 1).trans hrT)⟩).2
            z u.1 := by
        rw [show (⟨r, Nat.lt_succ_of_le hrT⟩ : Fin (T + 1)) = rk.succ from
            Fin.ext (by dsimp [rk]; omega),
          show (⟨r - 1, Nat.lt_succ_of_le ((Nat.sub_le r 1).trans hrT)⟩ : Fin (T + 1)) =
            rk.castSucc from rfl, antAuxLiftPrefix_row_step hloop ξ₀.2 hnoMon.1 z rk u.1]
        exact ite_eq_right (mt And.right hjneu)
      have hidx {t₀ : ℕ} (ht₀ : t₀ ≤ T) {k₀ : ℕ}
          (hk₀ : zSP z k₀ (prefixExt T π) = WithTop.some t₀) :
          (⟨min (zSP z k₀ (prefixExt T π)).untopA T, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
            Fin (T + 1)) = ⟨t₀, Nat.lt_succ_of_le ht₀⟩ :=
        Fin.ext (by dsimp only; rw [hk₀]; exact min_eq_left ht₀)
      have hη0 := congrFun (hηb ⟨i.1, Nat.lt_succ_of_le i.2.le⟩) u
      have hη1 := congrFun (hηb ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) u
      have h_add := congrFun heq u; rw [ballsInBinsAdd_apply_self] at h_add
      have hr0_le : r₀ ≤ T := by
        have h := zSP_lt_succ (hr_eq ▸ WithTop.coe_ne_top)
        rw [← hr0, hr_eq, WithTop.coe_lt_coe] at h; omega
      dsimp only [bOf] at hη0 hη1; rw [hidx hr0_le hr0.symm] at hη0; rw [hidx hrT hr_eq] at hη1
      rw [hη1, hη0] at h_add; dsimp only [zBin] at h_add; rw [hsu, hrow] at h_add; omega
  change P _ ≤ BL _; rw [← measure_inter_eq_of_ae_mem
    (antAuxLaw_ae_validAuxTraj D N W₁ hW₁ hout hclosed hξ₀W)]
  calc P (ValidAuxTraj D W ξ₀ ∩ _) ≤ P (⋃ b ∈ Fb, _) := measure_mono hsub_cov
    _ ≤ ∑ b ∈ Fb, P _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ b ∈ Fb, BL {η | ∀ i : Fin (K + M + 1), η i.1 = b i} := Finset.sum_le_sum fun b _ ↦
        antAuxLaw_zS_le D hloop N W₁ hW₁ hout hclosed z ξ₀ (K + M) b
    _ = BL (⋃ b ∈ Fb, {η | ∀ i : Fin (K + M + 1), η i.1 = b i}) := (measure_biUnion_finset
        (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          h (funext fun i ↦ (h1 i).symm.trans (h2 i)))
        (fun _ _ ↦ measurableSet_bins_prefix_eq (K + M) _)).symm
    _ ≤ BL (NoMonByBins (ZOut D z) K (K + M)) := measure_mono h_fb_sub

private lemma antLaw_noMonPrefix_le [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) (z : V) [Fintype (ZOut (antStopDigraph G x c) z)]
    [DecidableEq (ZOut (antStopDigraph G x c) z)] [Nonempty (ZOut (antStopDigraph G x c) z)]
    (K M T : ℕ) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x, c)
      {ω | (fun i : Fin (T + 1) ↦ (ω i.1).1) ∈ NoMonPrefix (antStopDigraph G x c) x z K M T} ≤
      ballsInBinsLaw W₁ hW₁ (zBin (antStopDigraph G x c) z c)
        (NoMonByBins (ZOut (antStopDigraph G x c) z) K (K + M)) := by
  classical
  obtain ⟨hanti, hsupp, _⟩ := hasAntFlowInvariant_parts hinv
  obtain ⟨hout, hclosed, hξW, hξnn⟩ := stopDigraph_closed_props G hinv hstop
  let D := antStopDigraph G x c; let Fp := (Set.toFinite (NoMonPrefix D x z K M T)).toFinset
  let proj : (ℕ → AntSt V N) → Fin (T + 1) → Fin N → V := fun ω i ↦ (ω i.1).1
  have hm : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
  have hd : ∀ a ∈ Fp, ∀ b ∈ Fp, a ≠ b → Disjoint (proj ⁻¹' {a}) (proj ⁻¹' {b}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.symm.trans h2)
  refine le_trans ?_ (antAuxLaw_noMonPrefix_le D (antStopDigraph_isLoopless G x c) N W₁ hW₁
    hout hclosed (x, c) hξW z (fun _ h ↦ hξnn _ _ h) K M T)
  rw [show {ω | proj ω ∈ NoMonPrefix D x z K M T} = ⋃ π ∈ Fp, proj ⁻¹' {π} by ext; simp [Fp],
    measure_biUnion_finset hd (fun _ _ ↦ MeasurableSet.of_discrete.preimage hm),
    measure_biUnion_finset hd (fun _ _ ↦ MeasurableSet.of_discrete.preimage hm)]
  refine Finset.sum_le_sum fun π hπ ↦ ?_
  have hg := ((Set.toFinite _).mem_toFinset.mp hπ).1
  rw [← Measure.map_apply hm (measurableSet_singleton π),
    ← Measure.map_apply hm (measurableSet_singleton π)]
  have hr := (div_le_one (antAuxLaw_prefix_real_pos G N W₁ hW₁ hout T hg)).mp
    (antRnRatio_def G hdeg D N W₁ W₂ hW₁ hW₂ (x, c) T π ▸
      antRnRatio_le_one G hdeg N W₁ W₂ hW₁ hW₂ hanti hsupp hout T hg)
  simp only [Measure.real_def] at hr
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hr

private lemma exists_zSP_eq {N : ℕ} {z : V} {π : ℕ → Fin N → V}
    (hfin : ∀ k : ℕ, zSP z k π ≠ ⊤) {n : ℕ} (hn : zStepAt z π n) :
    ∃ i : ℕ, zSP z (i + 1) π = WithTop.some n := by
  let S := (Finset.range (n + 1)).filter fun i ↦ zSP z i π ≤ WithTop.some n
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.succ_pos, bot_le⟩
  let i := S.max' ⟨0, h0S⟩; have hiS := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hfin i)
  have hr_le : r ≤ n := WithTop.coe_le_coe.mp (hr ▸ hiS.2)
  by_cases heqn : r = n
  · have hi0 : 1 ≤ i := by_contra fun h0 ↦ by
      have hr0 : r = 0 := by simpa [show i = 0 by omega, zSP] using hr
      have := hn.1; omega
    exact ⟨i - 1, by rw [Nat.sub_add_cancel hi0, ← hr, heqn]⟩
  · exfalso
    have hiltn : i < n := by_contra fun hge ↦ by
      have hin : i = n := le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hiS.1)) (by omega)
      have hle := zSP_le_untopA (hfin i); rw [← hr] at hle
      exact absurd (show i ≤ r from hle) (by omega)
    have hgt : WithTop.some n < zSP z (i + 1) π := by_contra fun hle ↦ Nat.not_succ_le_self i
      (Finset.le_max' S (i + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩))
    rcases hn.2 with ⟨j, hj1, hj2⟩
    obtain ⟨d, hd, _⟩ := wt_ex_le ((zTP_le_coe_iff z (pathTail π r) (n - r)).mpr ⟨n - r, le_rfl,
      by omega, j, by simp [pathTail_apply, show n - r - 1 + r = n - 1 by omega, hj1],
      by simp [pathTail_apply, show n - r + r = n by omega, hj2]⟩)
    rw [zSP_succ_coe hr.symm, ← hd, ← WithTop.coe_add, WithTop.coe_lt_coe] at hgt; omega

private lemma noMonPrefix_mono_of_le {N : ℕ} (D : Digraph V) (x₀ : Fin N → V) (z : V)
    {K M₁ M₂ T₁ T₂ : ℕ} (hM : M₁ ≤ M₂) (hT : T₁ ≤ T₂) {ω : ℕ → AntSt V N}
    (hgood : (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N) (h0 : (ω 0).1 = x₀)
    (hle2 : zSP z (K + M₂) (fun n ↦ (ω n).1) ≤ WithTop.some T₂)
    (hnm : (fun i : Fin (T₁ + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D x₀ z K M₁ T₁) :
    (fun i : Fin (T₂ + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D x₀ z K M₂ T₂ := by
  refine ⟨(antAuxGoodPrefix_def _ _ _ _).mpr ⟨h0, fun k ↦ (mem_antAuxGoodTrajSet_iff.mp hgood)
      k.1⟩, by rwa [zSP_prefixExt_eq z T₂ (K + M₂) (fun n ↦ (ω n).1) hle2], fun u ↦ ?_⟩
  rcases hnm.2.2 u with ⟨i, hiK, r, hr1, hrT, hr_eq, j, hjz, hjnez, hjneu⟩
  have hpr : ∀ t ≤ T₁, prefixExt T₁ (fun k : Fin (T₁ + 1) ↦ (ω k.1).1) t =
      prefixExt T₂ (fun k : Fin (T₂ + 1) ↦ (ω k.1).1) t :=
    fun t ht ↦ by simp [prefixExt, ht, ht.trans hT]
  exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.add_le_add_left hM K)⟩, hiK, r, hr1, hrT.trans hT,
    (zSP_congr_le z hpr (i.1 + 1) (hr_eq ▸ WithTop.coe_le_coe.mpr hrT)) ▸ hr_eq, j,
    hpr _ ((Nat.sub_le r 1).trans hrT) ▸ hjz, hpr r hrT ▸ hjnez, hpr r hrT ▸ hjneu⟩

private lemma measurable_ballsInBinsAdd {S : Type*} [DecidableEq S] (u : S) :
    Measurable (fun η : S → ℕ ↦ ballsInBinsAdd η u) :=
  measurable_pi_iff.mpr fun v ↦ by
    by_cases hv : v = u
    · subst hv; simpa [ballsInBinsAdd_apply_self] using (measurable_pi_apply v).add_const 1
    · simpa [ballsInBinsAdd_apply_of_ne _ _ hv] using measurable_pi_apply v

private lemma measure_double_out_null_of_prefix_bound [Finite V] (D : Digraph V) (N : ℕ)
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hsum : Summable (fun k ↦ (W₁ k)⁻¹)) [MeasurableSpace V]
    (ξ₀ : AntSt V N) (z w₁ w₂ : V) (hne : w₁ ≠ w₂)
    (hadj₁ : D.Adj z w₁) (hadj₂ : D.Adj z w₂) [Fintype (ZOut D z)] [DecidableEq (ZOut D z)]
    [Nonempty (ZOut D z)] (μ : Measure (ℕ → AntSt V N))
    (h0_null : μ {ω | ω 0 ≠ ξ₀} = 0)
    (hprefix : ∀ K M T : ℕ, μ {ω | (fun i : Fin (T + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D ξ₀.1 z K M T} ≤
      ballsInBinsLaw W₁ hW₁ (zBin D z ξ₀.2) (NoMonByBins (ZOut D z) K (K + M))) :
    μ {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂} = 0 := by
  classical
  let _ := Fintype.ofFinite V; set BL := ballsInBinsLaw W₁ hW₁ (zBin D z ξ₀.2)
  let E : Set (ℕ → AntSt V N) := {ω | ω 0 = ξ₀} ∩ {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N ∧
    (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧ (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂}
  have hE_eq : μ _ = μ E :=
    (measure_inter_eq_of_ae_mem (ae_iff.mpr (by simpa [ne_eq] using h0_null))).symm
  have h_fin (π : ℕ → Fin N → V) (h1 : (antInfArcDigraph π).Adj z w₁) (k : ℕ) : zSP z k π ≠ ⊤ := by
    rw [antInfArcDigraph_adj] at h1; induction k with
    | zero => simp [zSP]
    | succ k ih =>
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ih; obtain ⟨n, _, j, hnz, hnw⟩ := h1.2 r
      obtain ⟨d, hd, _⟩ := wt_ex_le ((zTP_le_coe_iff z (pathTail π r) (n + 1 - r)).mpr ⟨n + 1 - r,
        le_rfl, by omega, j, by simp [pathTail_apply, show n + 1 - r - 1 + r = n by omega, hnz],
        by simp [pathTail_apply, show n + 1 - r + r = n + 1 by omega, hnw ▸ h1.1.symm]⟩)
      rw [zSP_succ_coe hr.symm, ← hd, ← WithTop.coe_add]; exact WithTop.coe_ne_top
  let EKM (K M T : ℕ) : Set (ℕ → AntSt V N) :=
    E ∩ {ω | (fun i : Fin (T + 1) ↦ (ω i.1).1) ∈ NoMonPrefix D ξ₀.1 z K M T}
  have hE_cov (K : ℕ) : E ⊆ ⋃ M : ℕ, ⋃ T : ℕ, EKM K M T := fun ω hω ↦ by
    let π := fun n ↦ (ω n).1; have hfin := h_fin π hω.2.2.1
    obtain ⟨rK, hrK⟩ := WithTop.ne_top_iff_exists.mp (hfin K)
    have h_u (u : ZOut D z) : ∃ i, K ≤ i ∧ ∃ r, 1 ≤ r ∧ zSP z (i + 1) π = WithTop.some r ∧
        ∃ j : Fin N, π (r - 1) j = z ∧ π r j ≠ z ∧ π r j ≠ u.1 := by
      let wO : ZOut D z := if u = ⟨w₁, hadj₁⟩ then ⟨w₂, hadj₂⟩ else ⟨w₁, hadj₁⟩
      have hwu : wO.1 ≠ u.1 := by by_cases h : u = ⟨w₁, hadj₁⟩ <;> [simp [wO, h, hne.symm];
        (simp only [wO, h, ↓reduceIte, ne_eq]; exact fun e ↦ h (Subtype.ext e.symm))]
      have hadj_w : (antInfArcDigraph π).Adj z wO.1 := by
        dsimp only [wO]; split_ifs; exacts [hω.2.2.2, hω.2.2.1]
      rw [antInfArcDigraph_adj] at hadj_w; obtain ⟨n, _, j, hnz, hnw⟩ := hadj_w.2 rK
      obtain ⟨i, hi⟩ := exists_zSP_eq hfin ⟨Nat.succ_pos n, j, hnz, hnw ▸ hadj_w.1.symm⟩
      have hiK : K ≤ i := by_contra fun hl ↦ by
        have hle := hrK ▸ hi ▸ zSP_mono z π (Nat.succ_le_of_lt (not_le.mp hl))
        rw [WithTop.coe_le_coe] at hle; omega
      exact ⟨i, hiK, n + 1, Nat.succ_pos n, hi, j, hnz, hnw ▸ hadj_w.1.symm, hnw ▸ hwu⟩
    choose iu hiuK ru hru1 hru_eq ju hjuz hjunez hjuneu using h_u
    let M := Finset.univ.sup iu + 1; obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp (hfin (K + M))
    have hru_T (u : ZOut D z) : ru u ≤ T := by
      have hle := zSP_mono z π ((Nat.add_le_add_right (Finset.le_sup (f := iu) (Finset.mem_univ u))
        1).trans (Nat.le_add_left (Finset.univ.sup iu + 1) K))
      rwa [hru_eq u, ← hT, WithTop.coe_le_coe] at hle
    have hpT (t : ℕ) (ht : t ≤ T) : prefixExt T (fun i : Fin (T + 1) ↦ π i.1) t = π t :=
      dite_eq_left ht
    exact Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨T, hω, (antAuxGoodPrefix_def _ _ _ _).mpr
      ⟨congrArg Prod.fst hω.1, fun k ↦ (mem_antAuxGoodTrajSet_iff.mp hω.2.1) k.1⟩,
      by rw [zSP_prefixExt_eq z T (K + M) π (hT ▸ le_rfl), ← hT],
      fun u ↦ ⟨⟨iu u, Nat.lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ u)) (by omega)⟩,
        hiuK u, ru u, hru1 u, hru_T u, by rw [zSP_prefixExt_eq z T (iu u + 1) π
          (hru_eq u ▸ WithTop.coe_le_coe.mpr (hru_T u)), hru_eq u], ju u,
        hpT _ ((Nat.sub_le _ 1).trans (hru_T u)) ▸ hjuz u,
        hpT _ (hru_T u) ▸ hjunez u, hpT _ (hru_T u) ▸ hjuneu u⟩⟩⟩
  have hK_b (K : ℕ) : μ E ≤ BL (NoMonAfterBins (ZOut D z) K) := by
    have hU : ⋃ M : ℕ, NoMonByBins (ZOut D z) K (K + M) = NoMonAfterBins (ZOut D z) K := by
      ext η; simp only [Set.mem_iUnion, NoMonByBins, NoMonAfterBins, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hM⟩ u ↦ let ⟨n, hnK, _, hn⟩ := hM u; ⟨n, hnK, hn⟩, fun h ↦ ?_⟩
      choose fn hK hfne using h; exact ⟨Finset.univ.sup fn + 1, fun u ↦ ⟨fn u, hK u,
        Nat.lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ u)) (by omega), hfne u⟩⟩
    have hmonoM : Monotone fun M ↦ NoMonByBins (ZOut D z) K (K + M) := fun _ _ hM η hη u ↦
      let ⟨n, hK, hnM, hn⟩ := hη u; ⟨n, hK, lt_of_lt_of_le hnM (Nat.add_le_add_left hM K), hn⟩
    have ht2 := tendsto_measure_iUnion_atTop (μ := BL) hmonoM; rw [hU] at ht2
    exact (measure_mono (hE_cov K)).trans (le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop
      (μ := μ) fun M₁ M₂ hM ω hω ↦ by
        obtain ⟨T₁, hωE, hnm⟩ := Set.mem_iUnion.mp hω
        obtain ⟨T₂, hT2⟩ := WithTop.ne_top_iff_exists.mp
          (h_fin (fun n ↦ (ω n).1) hωE.2.2.1 (K + M₂))
        exact Set.mem_iUnion.mpr ⟨max T₁ T₂, hωE, noMonPrefix_mono_of_le D ξ₀.1 z hM
          (le_max_left _ _) hωE.2.1 (congrArg Prod.fst hωE.1)
          (hT2 ▸ WithTop.coe_le_coe.mpr (le_max_right _ _)) hnm⟩) ht2
      fun M ↦ le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ) fun T₁ T₂ hT ω ⟨hω, hnm⟩ ↦
        ⟨hω, noMonPrefix_mono_of_le D ξ₀.1 z le_rfl hT hω.2.1 (congrArg Prod.fst hω.1)
          ((zSP_congr_le z (π₁ := prefixExt T₁ fun i : Fin (T₁ + 1) ↦ (ω i.1).1)
            (π₂ := fun n ↦ (ω n).1) (fun t ht ↦ by simp [prefixExt, ht]) (K + M) hnm.2.1) ▸
            hnm.2.1.trans (WithTop.coe_le_coe.mpr hT)) hnm⟩)
        (Filter.Eventually.of_forall fun T ↦
          (measure_mono Set.inter_subset_right).trans (hprefix K M T)))
  have hmeas_after (K : ℕ) : MeasurableSet (NoMonAfterBins (ZOut D z) K) :=
    (by ext; simp [NoMonAfterBins] : NoMonAfterBins (ZOut D z) K = ⋂ u : ZOut D z,
      ⋃ n : {n : ℕ // K ≤ n}, {η : ℕ → ZOut D z → ℕ | η (n.1 + 1) ≠ ballsInBinsAdd (η n.1) u}) ▸
      .iInter fun u ↦ .iUnion fun n ↦ (measurableSet_eq_fun (measurable_pi_apply (n.1 + 1))
        ((measurable_ballsInBinsAdd u).comp (measurable_pi_apply n.1))).compl
  have ht := tendsto_measure_iInter_atTop (μ := BL) (fun K ↦ (hmeas_after K).nullMeasurableSet)
    (fun _ _ hK _ hη u ↦ let ⟨n, hn, hne'⟩ := hη u; ⟨n, hK.trans hn, hne'⟩) ⟨0, measure_ne_top BL _⟩
  have hInter : ⋂ K : ℕ, NoMonAfterBins (ZOut D z) K = (ballsInBinsMonopolyEvent (ZOut D z))ᶜ := by
    ext η; simp only [Set.mem_iInter, NoMonAfterBins, Set.mem_ofPred_eq, Set.mem_compl_iff,
      ballsInBinsMonopolyEvent_iff_exists, not_exists, not_forall, ne_eq]
    exact ⟨fun h u K ↦ let ⟨n, hn, hn'⟩ := h K u; ⟨n, hn, hn'⟩,
      fun h K u ↦ let ⟨n, hn, hn'⟩ := h u K; ⟨n, hn, hn'⟩⟩
  dsimp only [BL] at ht; rw [hInter, (prob_compl_eq_zero_iff (measurableSet_ballsInBinsMonopolyEvent
    (ZOut D z))).mpr (ballsInBinsLaw_monopolyEvent_eq_one hW₁ hsum (zBin D z ξ₀.2))] at ht
  rw [hE_eq]; exact le_antisymm (ge_of_tendsto' ht hK_b) bot_le

/-- Under `antAuxLaw` with $\Sigma (W_1^{-1}) < \infty$, no vertex `z` can have two distinct
infinitely crossed outgoing arcs `(z, w₁)` and `(z, w₂)` on a monotone trajectory. -/
theorem antAuxLaw_double_out_null [Finite V] (D : Digraph V) (hloop : D.IsLoopless)
    (N : ℕ) [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    (hsum : Summable (fun k ↦ (W₁ k)⁻¹)) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {W : Set V} (hout : ∀ v ∈ W, ∃ w : V, D.Adj v w) (hclosed : ∀ u v : V, D.Adj u v → v ∈ W)
    (ξ₀ : (Fin N → V) × (V → V → ℤ)) (hξ₀W : ∀ j : Fin N, ξ₀.1 j ∈ W)
    (z w₁ w₂ : V) (hne : w₁ ≠ w₂) (hadj₁ : D.Adj z w₁) (hadj₂ : D.Adj z w₂)
    (hξ₀nn : ∀ u : V, D.Adj z u → 0 ≤ ξ₀.2 z u) :
    antAuxLaw D N W₁ hW₁ ξ₀ {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂} = 0 := by
  classical
  let _ := Fintype.ofFinite V; have : Nonempty (ZOut D z) := ⟨⟨w₁, hadj₁⟩⟩
  exact measure_double_out_null_of_prefix_bound D N W₁ hW₁ hsum ξ₀ z w₁ w₂ hne hadj₁ hadj₂ _
    (antAuxLaw_def D N W₁ hW₁ ξ₀ ▸ ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ ξ₀))
    (antAuxLaw_noMonPrefix_le D hloop N W₁ hW₁ hout hclosed ξ₀ hξ₀W z hξ₀nn)

end DoubleOutNull

/-! ### Section 5: Lemma 5.5 and `antLaw` Trapping Transfer -/
section Lemma55
variable {V : Type*}

private def doubleOutBad (D : Digraph V) (N : ℕ) : Set (ℕ → AntSt V N) :=
  ⋃ z : V, ⋃ w₁ : V, ⋃ w₂ : V, ⋃ (_ : w₁ ≠ w₂), ⋃ (_ : D.Adj z w₁), ⋃ (_ : D.Adj z w₂),
    {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧
      (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂}

private lemma measure_doubleOutBad_eq_zero [Countable V] [MeasurableSpace V] (D : Digraph V)
    (N : ℕ) (μ : Measure (ℕ → AntSt V N)) (h : ∀ z w₁ w₂ : V, w₁ ≠ w₂ → D.Adj z w₁ → D.Adj z w₂ →
      μ {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N ∧
        (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧
        (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂} = 0) : μ (doubleOutBad D N) = 0 :=
  measure_iUnion_null fun z ↦ measure_iUnion_null fun w₁ ↦ measure_iUnion_null fun w₂ ↦
    measure_iUnion_null fun hne ↦ measure_iUnion_null fun h1 ↦
      measure_iUnion_null (h z w₁ w₂ hne h1)

private lemma mem_doubleOutBad_of_good_move_not_trap [Finite V] (D : Digraph V) {N : ℕ}
    [NeZero N] {ω : ℕ → AntSt V N} (hg : (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N)
    (hm : (fun n ↦ (ω n).1) ∈ allWalkersMoveIO N) (hnt : (fun n ↦ (ω n).1) ∉ antAuxTrapSet D N) :
    ω ∈ doubleOutBad D N := by
  by_contra hn; exact hnt (antAuxTrapSet_of_no_double_out_arc D hg hm fun z w₁ w₂ h1 h2 i1 i2 ↦
    by_contra fun hne ↦ hn (Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr
      ⟨w₂, Set.mem_iUnion.mpr ⟨hne, Set.mem_iUnion.mpr ⟨h1, Set.mem_iUnion.mpr
        ⟨h2, hg, i1, i2⟩⟩⟩⟩⟩⟩))

/-- Lemma 5.5 (`\label{lemma:suppYn}`, summable-inverse case): if $\Sigma (W_1^{-1}) < \infty$,
then `antAuxTrapSet (antStopDigraph G x c) N` has probability `1` under `antAuxLaw`. -/
theorem antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_summable_inv [Fintype V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    (hsum : Summable (fun k ↦ (W₁ k)⁻¹)) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxTrapSet (antStopDigraph G x c) N} = 1 := by
  classical
  let D := antStopDigraph G x c
  obtain ⟨hout, hclosed, hξW, hξnn⟩ := stopDigraph_closed_props G hinv hstop
  have hB := measure_doubleOutBad_eq_zero D N (antAuxLaw D N W₁ hW₁ (x, c)) fun z w₁ w₂ hn h1 h2 ↦
    antAuxLaw_double_out_null D (antStopDigraph_isLoopless G x c) N W₁ hW₁ hsum hout hclosed
      (x, c) hξW z w₁ w₂ hn h1 h2 fun _ h ↦ hξnn _ _ h
  refine (mem_ae_iff_prob_eq_one ((measurableSet_antAuxTrapSet V D N).preimage
    (measurable_fst_seq N))).mp ?_
  filter_upwards [antAuxLaw_stopDigraph_ae_good_and_move G W₁ hW₁ hinv hstop,
    compl_mem_ae_iff.mpr hB] with ω ⟨hg, hm⟩ hnb
  by_contra hnt; exact hnb (mem_doubleOutBad_of_good_move_not_trap D hg hm hnt)

/-- Unified Lemma 5.5: under either unicyclicity or
$\Sigma (W_1^{-1}) < \infty$, both `antAuxGoodTrajSet` and `antAuxTrapSet` have probability `1`
under `antAuxLaw (antStopDigraph G x c)`. -/
theorem antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_lem55 [Fintype V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c)
    (hcase : Subsingleton (UndirectedCircuit G) ∨ Summable (fun k ↦ (W₁ k)⁻¹)) :
    antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c)
        {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N} = 1 ∧
      antAuxLaw (antStopDigraph G x c) N W₁ hW₁ (x, c)
        {ω | (fun n ↦ (ω n).1) ∈ antAuxTrapSet (antStopDigraph G x c) N} = 1 :=
  ⟨antAuxLaw_stopDigraph_antAuxGoodTrajSet_eq_one G W₁ hW₁ hinv hstop, hcase.elim
    (fun hu ↦ antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_unicyclic G hu W₁ hW₁ hinv hstop)
    (fun hs ↦ antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_summable_inv G W₁ hW₁ hs hinv hstop)⟩

/-- Under `antLaw` started at a stopped flow-invariant state `(x, c)` with
$\Sigma (W_1^{-1}) < \infty$, a monotone trajectory in
`antAuxGoodTrajSet (antStopDigraph G x c)` has probability zero of crossing two distinct outgoing
arcs `(z, w₁)` and `(z, w₂)` infinitely often. -/
theorem antLaw_antAuxGoodTrajSet_inter_double_out_null [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) {N : ℕ} [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (hsum : Summable (fun k ↦ (W₁ k)⁻¹))
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {x₀ x : Fin N → V} {c : V → V → ℤ}
    (hinv : HasAntFlowInvariant G N x₀ x c) (hstop : antEndSet x ⊆ antStrongSet N c)
    (z w₁ w₂ : V) (hne : w₁ ≠ w₂) (hadj₁ : (antStopDigraph G x c).Adj z w₁)
    (hadj₂ : (antStopDigraph G x c).Adj z w₂) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N ∧
        (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₁ ∧
        (antInfArcDigraph (fun n ↦ (ω n).1)).Adj z w₂} = 0 := by
  classical
  let D := antStopDigraph G x c; have : Nonempty {u : V // D.Adj z u} := ⟨⟨w₁, hadj₁⟩⟩
  exact measure_double_out_null_of_prefix_bound D N W₁ hW₁ hsum (x, c) z w₁ w₂ hne hadj₁ hadj₂ _
    (antLaw_def G hdeg N W₁ W₂ hW₁ hW₂ (x, c) ▸ ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ _))
    (antLaw_noMonPrefix_le G hdeg N W₁ W₂ hW₁ hW₂ hinv hstop z)

/-- Unicyclic `antLaw` null-difference: `antAuxGoodTrajSet D N \ antAuxTrapSet D N` has `antLaw`
measure zero when `G` has at most one circuit. -/
theorem antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero_of_unicyclic [Fintype V]
    (G : SimpleGraph V) (huniq : Subsingleton (UndirectedCircuit G))
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) {N : ℕ} [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N ∧
        (fun n ↦ (ω n).1) ∉ antAuxTrapSet (antStopDigraph G x c) N} = 0 :=
  measure_mono_null (t := ((fun ω : ℕ → AntSt V N ↦ fun n ↦ (ω n).1) ⁻¹' allWalkersMoveIO N)ᶜ)
    (fun _ ⟨hg, hnt⟩ hm ↦ hnt (antAuxTrapSet_of_unicyclic_mem G huniq hinv hstop hg hm))
    ((prob_compl_eq_zero_iff ((measurableSet_allWalkersMoveIO V N).preimage
      (measurable_fst_seq N))).mpr (antLaw_allWalkersMoveIO_eq_one G hdeg N W₁ W₂ hW₁ hW₂ (x, c)))

/-- General `antLaw` null-difference for `AntLocalization`: under either unicyclicity or
$\Sigma (W_1^{-1}) < \infty$, `antAuxGoodTrajSet D N \ antAuxTrapSet D N` has `antLaw` measure
zero starting from any stopped flow-invariant state `(x, c)`. -/
theorem antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) {N : ℕ} [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c)
    (hcase : Subsingleton (UndirectedCircuit G) ∨ Summable (fun k ↦ (W₁ k)⁻¹)) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x, c)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x c) N ∧
        (fun n ↦ (ω n).1) ∉ antAuxTrapSet (antStopDigraph G x c) N} = 0 := by
  rcases hcase with huniq | hsum
  · exact antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero_of_unicyclic G huniq hdeg W₁ W₂
      hW₁ hW₂ hinv hstop
  · classical
    let D := antStopDigraph G x c
    exact measure_mono_null (fun _ ⟨hg, hnt⟩ ↦ if hm : _ ∈ allWalkersMoveIO N then
        Or.inr (mem_doubleOutBad_of_good_move_not_trap D hg hm hnt) else Or.inl hm)
      (measure_union_null ((prob_compl_eq_zero_iff ((measurableSet_allWalkersMoveIO V N).preimage
        (measurable_fst_seq N))).mpr (antLaw_allWalkersMoveIO_eq_one G hdeg N W₁ W₂ hW₁ hW₂ (x, c)))
        (measure_doubleOutBad_eq_zero D N (antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x, c))
          (antLaw_antAuxGoodTrajSet_inter_double_out_null G hdeg W₁ W₂ hW₁ hW₂ hsum hinv hstop)))

end Lemma55

end Papers.arxiv_2105_00880
