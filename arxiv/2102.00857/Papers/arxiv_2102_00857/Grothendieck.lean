module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2102_00857.PropertyK
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Quantifying the Grothendieck Property

Formalizes the Grothendieck-property results of Section 4 (`\label{sect:groth}`) of Chen, Kania,
and Ruan:
1. Proposition 4.2 (`isGrothendieck_iff_forall_weakStarNull_cbs_norm_null`): `X` is a
   Grothendieck space iff every weak* null sequence in `X*` admits a norm-null convex block
   subsequence.
2. Example 4.4 (`GQuant_zeroAtInfty`, `GQuant_lp_one`, `GQuant_continuousMap_unitInterval`):
   `G(c₀) = G(ℓ₁) = G(C[0, 1]) = 1`.
3. Theorem 4.5 (`isGrothendieck_iff_GQuant_eq_zero`): `X` is Grothendieck iff `G(X) = 0`.
4. Lemma 4.10 (`limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm`):
   `limsup ‖f_n‖ ≤ ca((f_n)) ≤ 2 limsup ‖f_n‖` for weak* null `(f_n)`.
5. Theorem 4.11 (`K1_le_GQuant_and_GQuant_le_RQuant_strongDual`): `K₁(X) ≤ G(X) ≤ R(X*)`.

## Source correspondence
- `main.tex:367-373` (Proposition 4.2): `isGrothendieck_iff_forall_weakStarNull_cbs_norm_null`.
- `main.tex:381-407` (Example 4.4): `GQuant_zeroAtInfty`,
  `GQuant_lp_one`, `GQuant_continuousMap_unitInterval`.
- `main.tex:411-428` (Theorem 4.5): `isGrothendieck_iff_GQuant_eq_zero`.
- `main.tex:525-528` (Lemma 4.10): `limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm`.
- `main.tex:532-534` (Theorem 4.11): `K1_le_GQuant_and_GQuant_le_RQuant_strongDual`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal ZeroAtInfty

namespace Papers.arxiv_2102_00857

section GrothendieckChar

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_subseq_constant_or_strictMono (k : ℕ → ℕ) :
    (∃ m : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, k (φ n) = m) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  by_cases hbdd : ∃ M : ℕ, ∀ n, k n ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    have hinf : ∃ m ∈ Finset.range (M + 1), Set.Infinite { n : ℕ | k n = m } := by
      by_contra hno
      push Not at hno
      have hfin : (⋃ m ∈ Finset.range (M + 1), { n : ℕ | k n = m }).Finite :=
        (Finset.range (M + 1)).finite_toSet.biUnion fun m hm ↦ hno m hm
      have huniv : Set.univ ⊆ ⋃ m ∈ Finset.range (M + 1), { n : ℕ | k n = m } := fun n _ ↦
        Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM n))) rfl
      exact Set.infinite_univ (hfin.subset huniv)
    obtain ⟨m, _, hm⟩ := hinf
    left
    refine ⟨m, Nat.nth (fun n ↦ k n = m), Nat.nth_strictMono hm, fun n ↦ ?_⟩
    exact Nat.nth_mem_of_infinite hm n
  · push Not at hbdd
    right
    have hnext : ∀ N : ℕ, ∃ n > N, k N < k n := fun N ↦ by
      let M := max (k N) (∑ i ∈ Finset.range (N + 1), k i)
      obtain ⟨n, hn⟩ := hbdd M
      refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
      by_contra hle
      have hn_mem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle_sum : k n ≤ ∑ i ∈ Finset.range (N + 1), k i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn_mem
      omega
    let step : ℕ → { n : ℕ // True } := Nat.rec ⟨0, trivial⟩ fun _ p ↦
      ⟨Nat.find (hnext p.1), trivial⟩
    let φ : ℕ → ℕ := fun n ↦ (step n).1
    have hφ_succ (n : ℕ) : φ n < φ (n + 1) ∧ k (φ n) < k (φ (n + 1)) := by
      have hs := Nat.find_spec (hnext (step n).1)
      exact ⟨hs.1, hs.2⟩
    refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).1,
      strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).2⟩

private lemma limsup_norm_nonneg {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) :
    0 ≤ Filter.limsup (fun n ↦ ‖x n‖) atTop := by
  by_cases hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖)
  · exact Filter.le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _) hbdd
  · rw [Filter.limsup_eq, show {a : ℝ | ∀ᶠ n in atTop, ‖x n‖ ≤ a} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hbdd ⟨a, ha⟩, Real.sInf_empty]

private lemma tendsto_zero_of_limsup_norm_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖))
    (hlim : Filter.limsup (fun n ↦ ‖x n‖) atTop = 0) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hbd : BddBelow { a : ℝ | ∀ᶠ n in atTop, ‖x n‖ ≤ a } :=
    ⟨0, fun a ha ↦ by obtain ⟨n, hn⟩ := ha.exists; exact (norm_nonneg _).trans hn⟩
  rw [Filter.limsup_eq] at hlim
  have hlt : sInf { a : ℝ | ∀ᶠ n in atTop, ‖x n‖ ≤ a } < ε := hlim ▸ hε
  obtain ⟨a, ha, haε⟩ := (csInf_lt_iff hbd hbdd).mp hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  exact ⟨N, fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (x n))] using (hN n hn).trans_lt haε⟩

/-- A Banach space `X` has the Grothendieck property if and only if every weak* null sequence
in `X*` admits a norm-null convex block subsequence. -/
theorem isGrothendieck_iff_forall_weakStarNull_cbs_norm_null [CompleteSpace X] :
    NormedSpace.IsGrothendieck 𝕜 X ↔
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ Tendsto g atTop (𝓝 0) := by
  constructor
  · intro hG f hfw
    have hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) atTop
        (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      rw [NormedSpace.isGrothendieck_iff, NormedSpace.isMGrothendieck_iff_tendsto_zero] at hG
      intro Φ
      simpa only [map_zero] using hG f ((isWeakStarNull_iff_forall_eval 𝕜).mp hfw) Φ trivial
    exact exists_convexBlockSubseq_tendsto_of_tendsto_weak (𝕜 := 𝕜) hweak
  · intro h
    rw [NormedSpace.isGrothendieck_iff, NormedSpace.isMGrothendieck_iff_tendsto_zero]
    intro f hf_w Φ _
    have hfw : IsWeakStarNull 𝕜 f := (isWeakStarNull_iff_forall_eval 𝕜).mpr hf_w
    obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
    have hrange_bdd : Bornology.IsBounded (Set.range f) :=
      isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨n, hn⟩ ↦ hn ▸ hf_bd n⟩
    have hcbs : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ Set.range f) →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u g ∧
          ∃ l : StrongDual 𝕜 X, Tendsto g atTop (𝓝 l) := by
      intro u hu
      choose k hk using hu
      rcases exists_subseq_constant_or_strictMono k with
        ⟨m, φ, hφ_mono, hconst⟩ | ⟨φ, hφ_mono, hkφ_mono⟩
      · refine ⟨u ∘ φ, (Subseq.of_strictMono u hφ_mono).convexBlockSubseq, f m, ?_⟩
        have heq : (u ∘ φ) = fun _ ↦ f m := funext fun n ↦ by
          simp only [Function.comp_apply, ← hk (φ n), hconst n]
        rw [heq]
        exact tendsto_const_nhds
      · have huφ_eq : u ∘ φ = f ∘ (k ∘ φ) := funext fun n ↦ (hk (φ n)).symm
        have huφ_w : IsWeakStarNull 𝕜 (u ∘ φ) := by
          rw [huφ_eq]
          exact hfw.subseq (Subseq.of_strictMono f hkφ_mono)
        obtain ⟨g, hsub, hg_lim⟩ := h (u ∘ φ) huφ_w
        exact ⟨g, (Subseq.of_strictMono u hφ_mono).convexBlockSubseq.trans hsub, 0, hg_lim⟩
    have hcpt : IsCompact (closure (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Set.range f)) :=
      ((tfae_isCompact_closure_toWeakSpace_cbs (𝕜 := 𝕜) hrange_bdd).out 2 1).mp hcbs
    have hweak_zero :
        Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) atTop
          (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) 0)) := by
      by_contra hnot
      rw [tendsto_iff_eventually] at hnot
      push Not at hnot
      obtain ⟨p, hp_ev, hnot_ev⟩ := hnot
      have hfreq : ∃ᶠ n in atTop, ¬ p (toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) := hnot_ev
      obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hsub_mem : ∀ n, f (φ n) ∈ Set.range f := fun n ↦ mem_range_self (φ n)
      obtain ⟨l, ψ, hψ_mono, hl⟩ :=
        TauCeti.isCompact_closure_toWeakSpace_iff.mp hcpt (fun n ↦ f (φ n)) hsub_mem
      have hl_zero : l = 0 := by
        ext x
        let Jx : StrongDual 𝕜 (StrongDual 𝕜 X) := NormedSpace.inclusionInDoubleDual 𝕜 X x
        have hlim1 : Tendsto (fun n ↦ f (φ (ψ n)) x) atTop (𝓝 (l x)) := by
          simpa [Jx, NormedSpace.dual_def] using
            (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hl) Jx
        have hlim2 : Tendsto (fun n ↦ f (φ (ψ n)) x) atTop (𝓝 0) :=
          (hf_w x).comp (hφ_mono.comp hψ_mono).tendsto_atTop
        exact tendsto_nhds_unique hlim1 hlim2
      rw [hl_zero] at hl
      obtain ⟨n, hn⟩ := (hl.eventually hp_ev).exists
      exact hφ_not (ψ n) hn
    simpa only [map_zero] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_zero) Φ

/-- A Banach space `X` has the Grothendieck property if and only if `G(X) = 0`. -/
theorem isGrothendieck_iff_GQuant_eq_zero [CompleteSpace X] :
    NormedSpace.IsGrothendieck 𝕜 X ↔ GQuant 𝕜 X = 0 := by
  rw [isGrothendieck_iff_forall_weakStarNull_cbs_norm_null]
  constructor
  · intro hG
    refine le_antisymm ?_ GQuant_nonneg
    refine GQuant_le_of_forall fun f _ hfw ↦ ?_
    obtain ⟨g, hfg, hg_lim⟩ := hG f hfw
    refine ⟨g, hfg, le_of_eq ?_⟩
    simpa only [norm_zero] using hg_lim.norm.limsup_eq
  · intro hG0 f hfw
    obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let f₀ : ℕ → StrongDual 𝕜 X := fun n ↦ ((R⁻¹ : ℝ) : 𝕜) • f n
    have hf₀_bd (n : ℕ) : ‖f₀ n‖ ≤ 1 := by
      dsimp [f₀]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((hf_bd n).trans (le_max_left M 1))
        (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
    have hf₀_w : IsWeakStarNull 𝕜 f₀ := hfw.smul ((R⁻¹ : ℝ) : 𝕜)
    have hstep : ∀ (u : ℕ → StrongDual 𝕜 X) (hu_bd : ∀ n, ‖u n‖ ≤ 1)
        (hu_w : IsWeakStarNull 𝕜 u) (k : ℕ),
        ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          Filter.limsup (fun n ↦ ‖v n‖) atTop < 1 / ((k : ℝ) + 1) := by
      intro u hu_bd hu_w k
      have hbd_in : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = Filter.limsup (fun n ↦ ‖v n‖) atTop } :=
        ⟨0, fun _ ⟨v, _, hs⟩ ↦ hs ▸ limsup_norm_nonneg v⟩
      have hbdd_outer : BddAbove { r : ℝ | ∃ f' : ℕ → StrongDual 𝕜 X, (∀ n, ‖f' n‖ ≤ 1) ∧
          IsWeakStarNull 𝕜 f' ∧ r = sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X,
            ConvexBlockSubseq 𝕜 f' v ∧ s = Filter.limsup (fun n ↦ ‖v n‖) atTop } } := by
        refine ⟨1, ?_⟩
        rintro _ ⟨f', hf', _, rfl⟩
        have hbd1 : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f' v ∧
            s = Filter.limsup (fun n ↦ ‖v n‖) atTop } :=
          ⟨0, fun _ ⟨v, _, hs⟩ ↦ hs ▸ limsup_norm_nonneg v⟩
        refine (csInf_le hbd1 ⟨f', ConvexBlockSubseq.refl f', rfl⟩).trans ?_
        exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun _ ↦ norm_nonneg _)) (Eventually.of_forall hf')
      have hinf_le : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = Filter.limsup (fun n ↦ ‖v n‖) atTop } ≤ GQuant 𝕜 X := by
        rw [GQuant_def]
        exact le_csSup hbdd_outer ⟨u, hu_bd, hu_w, rfl⟩
      have hlt : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = Filter.limsup (fun n ↦ ‖v n‖) atTop } < 1 / ((k : ℝ) + 1) := by
        rw [hG0] at hinf_le
        exact hinf_le.trans_lt (by positivity)
      obtain ⟨_, ⟨v, huv, rfl⟩, hv_lt⟩ :=
        (csInf_lt_iff hbd_in ⟨_, u, ConvexBlockSubseq.refl u, rfl⟩).mp hlt
      exact ⟨v, huv, hv_lt⟩
    let CbState := Σ' (u : ℕ → StrongDual 𝕜 X), (∀ n, ‖u n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 u
    let stepFn (k : ℕ) (st : CbState) : CbState :=
      let h := hstep st.1 st.2.1 st.2.2 k
      let v := Classical.choose h
      ⟨v, (Classical.choose_spec h).1.norm_le st.2.1,
        st.2.2.convexBlockSubseq (Classical.choose_spec h).1⟩
    let chain : ℕ → CbState := Nat.rec ⟨f₀, hf₀_bd, hf₀_w⟩ stepFn
    have hchain_cbs (k : ℕ) : ConvexBlockSubseq 𝕜 (chain k).1 (chain (k + 1)).1 :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).1
    have hchain_lt (k : ℕ) :
        Filter.limsup (fun n ↦ ‖(chain (k + 1)).1 n‖) atTop < 1 / ((k : ℝ) + 1) :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).2
    obtain ⟨g₀, hfg₀, hg₀_tail⟩ := exists_diag_convexBlockSubseq hchain_cbs
    have hlim_g₀ : Filter.limsup (fun n ↦ ‖g₀ n‖) atTop = 0 := by
      refine le_antisymm ?_ (Filter.le_limsup_of_frequently_le
        (Frequently.of_forall fun _ ↦ norm_nonneg _)
        ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hfg₀.norm_le hf₀_bd n⟩⟩)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have htail_eq : Filter.limsup (fun n ↦ ‖g₀ n‖) atTop =
          Filter.limsup (fun n ↦ ‖g₀ (n + (k + 1))‖) atTop := by
        simp only [Filter.limsup_eq]
        congr 1
        ext a
        simp only [Set.mem_ofPred_eq, eventually_atTop]
        constructor
        · rintro ⟨N, hN⟩; exact ⟨N, fun n hn ↦ hN _ (by omega)⟩
        · rintro ⟨N, hN⟩
          refine ⟨N + (k + 1), fun n hn ↦ ?_⟩
          have hsub := hN (n - (k + 1)) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at hsub
      have htail_le : Filter.limsup (fun n ↦ ‖g₀ (n + (k + 1))‖) atTop ≤
          Filter.limsup (fun n ↦ ‖(chain (k + 1)).1 n‖) atTop := by
        have hcbs_tail := hg₀_tail (k + 1)
        rw [convexBlockSubseq_iff] at hcbs_tail
        rcases hcbs_tail with ⟨m, w, _, hm_strict, hw0, hw1, hg₀_eq⟩
        rw [Filter.limsup_eq, Filter.limsup_eq]
        refine csInf_le_csInf ⟨0, fun a ha ↦ ?_⟩
          ⟨1, Eventually.of_forall fun n ↦ (chain (k + 1)).2.1 n⟩ fun a ha ↦ ?_
        · obtain ⟨n, hn⟩ := ha.exists; exact (norm_nonneg _).trans hn
        · obtain ⟨N, hN⟩ := eventually_atTop.mp ha
          refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          rw [hg₀_eq n]
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ i ∈ Finset.Ico (m n) (m (n + 1)), ‖(w n i : 𝕜) • (chain (k + 1)).1 i‖
              ≤ ∑ i ∈ Finset.Ico (m n) (m (n + 1)), w n i * a := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
                have hiN : N ≤ i :=
                  hn.trans ((hm_strict.id_le n).trans (Finset.mem_Ico.mp hi).1)
                exact mul_le_mul_of_nonneg_left (hN i hiN) (hw0 n i hi)
            _ = a := by rw [← Finset.sum_mul, hw1 n, one_mul]
      exact (htail_eq ▸ htail_le.trans (hchain_lt k).le).trans hk.le
    have hg₀_zero : Tendsto g₀ atTop (𝓝 0) :=
      tendsto_zero_of_limsup_norm_eq_zero
        ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hfg₀.norm_le hf₀_bd n⟩⟩ hlim_g₀
    let g : ℕ → StrongDual 𝕜 X := fun n ↦ ((R : ℝ) : 𝕜) • g₀ n
    have hfg : ConvexBlockSubseq 𝕜 f g := by
      have hf_eq : f = fun n ↦ ((R : ℝ) : 𝕜) • f₀ n := by
        ext n x
        simp only [f₀, smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul]
        rw [mul_inv_cancel₀ hR_pos.ne', RCLike.ofReal_one, one_mul]
      rw [hf_eq]
      exact hfg₀.smul ((R : ℝ) : 𝕜)
    refine ⟨g, hfg, ?_⟩
    simpa [g] using (hg₀_zero.const_smul ((R : ℝ) : 𝕜))

end GrothendieckChar

section GrothendieckExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Quantitative Grothendieck invariant of `c₀`: `G(c₀) = 1`. -/
theorem GQuant_zeroAtInfty : GQuant 𝕜 C₀(ℕ, 𝕜) = 1 := by
  refine le_antisymm GQuant_le_one ?_
  let f : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.evalCLM 𝕜
  have hf_bd (n : ℕ) : ‖f n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [f, ZeroAtInftyContinuousMap.evalCLM_apply] using x.norm_coe_le_norm n
  have hfw : IsWeakStarNull 𝕜 f := by
    rw [isWeakStarNull_iff_forall_eval]
    intro x
    simpa [f, ZeroAtInftyContinuousMap.evalCLM_apply, Nat.cofinite_eq_atTop] using
      x.tendsto_cofinite
  refine le_GQuant_of_witness hf_bd hfw fun g hfg ↦ ?_
  have hg_bd (n : ℕ) : ‖g n‖ ≤ 1 := hfg.norm_le hf_bd n
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, _, hw1, hg_eq⟩
  have hgn (n : ℕ) : 1 ≤ ‖g n‖ := by
    let x : C₀(ℕ, 𝕜) :=
      ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ZeroAtInftyContinuousMap.single i (1 : 𝕜)
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro j
      simp only [x, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
        ZeroAtInftyContinuousMap.single_apply]
      by_cases hj : j ∈ Finset.Ico (k n) (k (n + 1))
      · simp [hj]
      · simp [hj]
    have hgx : g n x = 1 := by
      rw [hg_eq n, sum_apply]
      have hterm : ∀ i ∈ Finset.Ico (k n) (k (n + 1)),
          ((w n i : 𝕜) • f i) x = (w n i : 𝕜) := fun i hi ↦ by
        rw [smul_apply, smul_eq_mul]
        have hfi : f i x = 1 := by
          simp [f, x, ZeroAtInftyContinuousMap.evalCLM_apply,
            ZeroAtInftyContinuousMap.single_apply, hi]
        rw [hfi, mul_one]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hw1 n, map_one]
    calc
      1 = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖g n x‖ := by rw [hgx]
      _ ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
      _ ≤ ‖g n‖ := mul_le_of_le_one_right (norm_nonneg _) hx_norm
  exact Filter.le_limsup_of_frequently_le (Frequently.of_forall hgn)
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hg_bd n⟩⟩

/-- Quantitative Grothendieck invariant of `ℓ₁`: `G(ℓ₁) = 1`. -/
theorem GQuant_lp_one : GQuant 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) = 1 := by
  refine le_antisymm GQuant_le_one ?_
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun n ↦
    ⟨fun i ↦ if i < n then (0 : 𝕜) else 1,
      memℓp_infty ⟨1, fun _ ⟨i, hi⟩ ↦ by subst hi; dsimp only; split_ifs <;> simp⟩⟩
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    fun n ↦ lp.dualEquiv 𝕜 ℕ ∞ 1 (by norm_num) (u n)
  have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    change ‖if i < n then (0 : 𝕜) else 1‖ ≤ 1
    split_ifs <;> simp
  have hf_bd (n : ℕ) : ‖f n‖ ≤ 1 := by
    simpa [f, LinearIsometryEquiv.norm_map] using hu_norm n
  have hfw : IsWeakStarNull 𝕜 f := by
    rw [isWeakStarNull_iff_forall_eval]
    intro x
    have hsumm : Summable (fun i ↦ ‖x i‖) := (lp.hasSum_norm_one x).summable
    have htail : ∀ n, ‖f n x‖ ≤ ∑' i, (if i < n then (0 : ℝ) else ‖x i‖) := fun n ↦ by
      have hsumm_n : Summable (fun i ↦ (if i < n then (0 : 𝕜) else 1) * x i) := by
        refine (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_).of_norm
        split_ifs <;> simp
      calc
        ‖f n x‖ = ‖∑' i, u n i * x i‖ := by rw [lp.dualEquiv_apply]
        _ ≤ ∑' i, ‖u n i * x i‖ := norm_tsum_le_tsum_norm hsumm_n.norm
        _ = ∑' i, (if i < n then (0 : ℝ) else ‖x i‖) := by
            congr 1; ext i; change ‖(if i < n then (0 : 𝕜) else 1) * x i‖ = _
            split_ifs <;> simp
    have htend : Tendsto (fun n ↦ ∑' i, (if i < n then (0 : ℝ) else ‖x i‖)) atTop (𝓝 0) := by
      have heq (n : ℕ) : (∑' i, if i < n then (0 : ℝ) else ‖x i‖) =
          (∑' i, ‖x i‖) - ∑ i ∈ Finset.range n, ‖x i‖ := by
        have hadd := Summable.sum_add_tsum_nat_add n hsumm
        have h1 : (∑' i, if i < n then (0 : ℝ) else ‖x i‖) = ∑' i, ‖x (i + n)‖ := by
          have hfin : Summable (fun i ↦ if i < n then (0 : ℝ) else ‖x i‖) :=
            hsumm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              fun i ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          rw [← hfin.sum_add_tsum_nat_add n]
          have hzero : ∑ i ∈ Finset.range n, (if i < n then (0 : ℝ) else ‖x i‖) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
          rw [hzero, zero_add]
          congr 1; ext i; exact ite_eq_right (by omega)
        linarith
      simp_rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' i, ‖x i‖)).sub hsumm.hasSum.tendsto_sum_nat
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) htail htend
  refine le_GQuant_of_witness hf_bd hfw fun g hfg ↦ ?_
  have hg_bd (n : ℕ) : ‖g n‖ ≤ 1 := hfg.norm_le hf_bd n
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, _, hw1, hg_eq⟩
  have hgn (n : ℕ) : 1 ≤ ‖g n‖ := by
    let e : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 (k (n + 1)) 1
    have he_norm : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have hge : g n e = 1 := by
      rw [hg_eq n, sum_apply]
      have hterm : ∀ i ∈ Finset.Ico (k n) (k (n + 1)),
          ((w n i : 𝕜) • f i) e = (w n i : 𝕜) := fun i hi ↦ by
        rw [smul_apply, smul_eq_mul]
        have hfi : f i e = 1 := by
          dsimp [f, e]
          rw [lp.dualEquiv_apply_single]
          change (if k (n + 1) < i then (0 : 𝕜) else 1) * 1 = 1
          rw [ite_eq_right (by have := (Finset.mem_Ico.mp hi).2; omega), mul_one]
        rw [hfi, mul_one]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hw1 n, map_one]
    calc
      1 = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖g n e‖ := by rw [hge]
      _ ≤ ‖g n‖ * ‖e‖ := (g n).le_opNorm e
      _ = ‖g n‖ := by rw [he_norm, mul_one]
  exact Filter.le_limsup_of_frequently_le (Frequently.of_forall hgn)
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hg_bd n⟩⟩

private def clamp01 (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def stepKern (n : ℕ) (t : ℝ) : ℝ :=
  let δ : ℝ := (2 * ((n : ℝ) + 1))⁻¹
  Set.indicator (Set.Ioo (1 / 2 - δ) (1 / 2)) (fun _ ↦ -((n : ℝ) + 1)) t +
    Set.indicator (Set.Ioo (1 / 2) (1 / 2 + δ)) (fun _ ↦ (n : ℝ) + 1) t

private lemma abs_stepKern_eq (n : ℕ) (t : ℝ) :
    |stepKern n t| =
      let δ : ℝ := (2 * ((n : ℝ) + 1))⁻¹
      Set.indicator (Set.Ioo (1 / 2 - δ) (1 / 2)) (fun _ ↦ (n : ℝ) + 1) t +
        Set.indicator (Set.Ioo (1 / 2) (1 / 2 + δ)) (fun _ ↦ (n : ℝ) + 1) t := by
  dsimp only [stepKern]
  by_cases h1 : t ∈ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2)
  · have h2 : t ∉ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹) :=
      fun h ↦ by linarith [h1.2, h.1]
    simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  · by_cases h2 : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹)
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, abs_zero]

private lemma intervalIntegrable_stepKern_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) {g : ℝ → F} (hg : Continuous g) :
    IntervalIntegrable (fun t ↦ stepKern n t • g t) volume 0 1 := by
  dsimp only [stepKern]
  have heq : (fun t ↦
      (Set.indicator (Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2))
          (fun _ ↦ -((n : ℝ) + 1)) t +
        Set.indicator (Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹))
          (fun _ ↦ (n : ℝ) + 1) t) • g t) =
      fun t ↦ Set.indicator (Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2))
          (fun t ↦ (-((n : ℝ) + 1)) • g t) t +
        Set.indicator (Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹))
          (fun t ↦ ((n : ℝ) + 1) • g t) t := by
    ext t
    rw [add_smul]
    congr 1
    · by_cases h1 : t ∈ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, zero_smul]
    · by_cases h2 : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹)
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, zero_smul]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hint1 : IntegrableOn (fun t ↦ (-((n : ℝ) + 1)) • g t) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((continuous_const.smul hg).intervalIntegrable 0 1)
  have hint2 : IntegrableOn (fun t ↦ ((n : ℝ) + 1) • g t) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((continuous_const.smul hg).intervalIntegrable 0 1)
  exact (hint1.indicator measurableSet_Ioo).add (hint2.indicator measurableSet_Ioo)

private lemma intervalIntegrable_abs_stepKern_mul (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun t ↦ |stepKern n t| * g t) volume 0 1 := by
  have heq : (fun t ↦ |stepKern n t| * g t) =
      fun t ↦ Set.indicator (Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2))
          (fun t ↦ ((n : ℝ) + 1) * g t) t +
        Set.indicator (Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹))
          (fun t ↦ ((n : ℝ) + 1) * g t) t := by
    ext t
    rw [abs_stepKern_eq, add_mul]
    congr 1
    · by_cases h1 : t ∈ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, zero_mul]
    · by_cases h2 : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹)
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, zero_mul]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hint : IntegrableOn (fun t ↦ ((n : ℝ) + 1) * g t) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((continuous_const.mul hg).intervalIntegrable 0 1)
  exact (hint.indicator measurableSet_Ioo).add (hint.indicator measurableSet_Ioo)

private lemma intervalIntegral_stepKern (n : ℕ) :
    ∫ t in (0 : ℝ)..1, stepKern n t = 0 := by
  let δ : ℝ := (2 * ((n : ℝ) + 1))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ n by positivity]
  rw [intervalIntegral.integral_of_le zero_le_one]
  dsimp only [stepKern]
  have hi1 : IntegrableOn (fun _ : ℝ ↦ -((n : ℝ) + 1))
      (Set.Ioo (1 / 2 - δ) (1 / 2)) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi2 : IntegrableOn (fun _ : ℝ ↦ (n : ℝ) + 1)
      (Set.Ioo (1 / 2) (1 / 2 + δ)) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi1' : Integrable ((Set.Ioo (1 / 2 - δ) (1 / 2)).indicator (fun _ ↦ -((n : ℝ) + 1)))
      (volume.restrict (Set.Ioc 0 1)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi1.restrict
  have hi2' : Integrable ((Set.Ioo (1 / 2) (1 / 2 + δ)).indicator (fun _ ↦ (n : ℝ) + 1))
      (volume.restrict (Set.Ioc 0 1)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi2.restrict
  rw [MeasureTheory.integral_add hi1' hi2']
  have hsub1 : Set.Ioo (1 / 2 - δ) (1 / 2) ⊆ Set.Ioc 0 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub2 : Set.Ioo (1 / 2) (1 / 2 + δ) ⊆ Set.Ioc 0 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right hsub1, Set.inter_eq_self_of_subset_right hsub2,
    MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
  ring

private lemma intervalIntegral_abs_stepKern (n : ℕ) :
    ∫ t in (0 : ℝ)..1, |stepKern n t| = 1 := by
  let δ : ℝ := (2 * ((n : ℝ) + 1))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ n by positivity]
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [abs_stepKern_eq]
  have hi1 : IntegrableOn (fun _ : ℝ ↦ (n : ℝ) + 1)
      (Set.Ioo (1 / 2 - δ) (1 / 2)) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi2 : IntegrableOn (fun _ : ℝ ↦ (n : ℝ) + 1)
      (Set.Ioo (1 / 2) (1 / 2 + δ)) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi1' : Integrable ((Set.Ioo (1 / 2 - δ) (1 / 2)).indicator (fun _ ↦ (n : ℝ) + 1))
      (volume.restrict (Set.Ioc 0 1)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi1.restrict
  have hi2' : Integrable ((Set.Ioo (1 / 2) (1 / 2 + δ)).indicator (fun _ ↦ (n : ℝ) + 1))
      (volume.restrict (Set.Ioc 0 1)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi2.restrict
  rw [MeasureTheory.integral_add hi1' hi2']
  have hsub1 : Set.Ioo (1 / 2 - δ) (1 / 2) ⊆ Set.Ioc 0 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub2 : Set.Ioo (1 / 2) (1 / 2 + δ) ⊆ Set.Ioc 0 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right hsub1, Set.inter_eq_self_of_subset_right hsub2,
    MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
  dsimp [δ]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  ring

private lemma stepKern_pos_of_gt {n : ℕ} {t : ℝ} (ht : 1 / 2 < t) :
    0 ≤ stepKern n t := by
  dsimp only [stepKern]
  have h1 : t ∉ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2) := fun h ↦ by linarith [h.2]
  rw [Set.indicator_of_notMem h1, zero_add]
  by_cases h2 : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹)
  · rw [Set.indicator_of_mem h2]; positivity
  · rw [Set.indicator_of_notMem h2]

private lemma stepKern_nonpos_of_lt {n : ℕ} {t : ℝ} (ht : t < 1 / 2) :
    stepKern n t ≤ 0 := by
  dsimp only [stepKern]
  have h2 : t ∉ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹) := fun h ↦ by linarith [h.1]
  rw [Set.indicator_of_notMem h2, add_zero]
  by_cases h1 : t ∈ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2)
  · rw [Set.indicator_of_mem h1]; linarith [show (0 : ℝ) ≤ n by positivity]
  · rw [Set.indicator_of_notMem h1]

/-- Quantitative Grothendieck invariant of `C[0, 1]`: `G(C[0, 1]) = 1`. -/
theorem GQuant_continuousMap_unitInterval : GQuant 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) = 1 := by
  refine le_antisymm GQuant_le_one ?_
  let φ_fn (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, 𝕜)) : 𝕜 :=
    ∫ t in (0 : ℝ)..1, (stepKern n t : 𝕜) • g (clamp01 t)
  have hsmul_eq (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, 𝕜)) (t : ℝ) :
      (stepKern n t : 𝕜) • g (clamp01 t) = stepKern n t • g (clamp01 t) :=
    (RCLike.real_smul_eq_coe_smul _ _).symm
  have hφ_norm (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, 𝕜)) : ‖φ_fn n g‖ ≤ ‖g‖ := by
    have h1 : ‖∫ t in (0 : ℝ)..1, stepKern n t • g (clamp01 t)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖stepKern n t • g (clamp01 t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have h2 : ∫ t in (0 : ℝ)..1, ‖stepKern n t • g (clamp01 t)‖ ≤
        ∫ t in (0 : ℝ)..1, |stepKern n t| * ‖g‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ ↦ ?_
      · exact (intervalIntegrable_stepKern_smul n (g.continuous.comp continuous_clamp01)).norm
      · exact intervalIntegrable_abs_stepKern_mul n continuous_const
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (abs_nonneg _)
    have hφ_eq : φ_fn n g = ∫ t in (0 : ℝ)..1, stepKern n t • g (clamp01 t) := by
      dsimp [φ_fn]; congr 1; ext t; exact hsmul_eq n g t
    calc
      ‖φ_fn n g‖ ≤ ∫ t in (0 : ℝ)..1, |stepKern n t| * ‖g‖ := hφ_eq ▸ h1.trans h2
      _ = (∫ t in (0 : ℝ)..1, |stepKern n t|) * ‖g‖ := intervalIntegral.integral_mul_const _ _
      _ = ‖g‖ := by rw [intervalIntegral_abs_stepKern n, one_mul]
  let φ_lm (n : ℕ) : C(Set.Icc (0 : ℝ) 1, 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := φ_fn n
      map_add' := fun g₁ g₂ ↦ by
        simp only [φ_fn, ContinuousMap.add_apply, smul_add, hsmul_eq]
        exact intervalIntegral.integral_add
          (intervalIntegrable_stepKern_smul n (g₁.continuous.comp continuous_clamp01))
          (intervalIntegrable_stepKern_smul n (g₂.continuous.comp continuous_clamp01))
      map_smul' := fun c g ↦ by
        dsimp [φ_fn]
        have heq : (fun t ↦ (stepKern n t : 𝕜) * (c * g (clamp01 t))) =
            fun t ↦ c • ((stepKern n t : 𝕜) * g (clamp01 t)) := by
          ext t; simp only [smul_eq_mul]; ring
        rw [heq]
        simpa only [smul_eq_mul] using
          intervalIntegral.integral_smul c (fun t ↦ (stepKern n t : 𝕜) * g (clamp01 t)) }
  let f : ℕ → StrongDual 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) :=
    fun n ↦ (φ_lm n).mkContinuous 1 fun g ↦ by
      change ‖φ_fn n g‖ ≤ 1 * ‖g‖
      rw [one_mul]
      exact hφ_norm n g
  have hf_bd (n : ℕ) : ‖f n‖ ≤ 1 := LinearMap.mkContinuous_norm_le (φ_lm n) zero_le_one _
  have hfw : IsWeakStarNull 𝕜 f := by
    rw [isWeakStarNull_iff_forall_eval]
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun t ↦ g (clamp01 t)) (1 / 2) :=
      (g.continuous.comp continuous_clamp01).continuousAt
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < 2 * r)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    change ‖∫ t in (0 : ℝ)..1, (stepKern n t : 𝕜) • g (clamp01 t)‖ < ε
    have hshift : ∫ t in (0 : ℝ)..1, (stepKern n t : 𝕜) • g (clamp01 t) =
        ∫ t in (0 : ℝ)..1, stepKern n t • (g (clamp01 t) - g (clamp01 (1 / 2))) := by
      have hint1 : IntervalIntegrable (fun t ↦ stepKern n t • g (clamp01 t)) volume 0 1 :=
        intervalIntegrable_stepKern_smul n (g.continuous.comp continuous_clamp01)
      have hint2 : IntervalIntegrable
          (fun t ↦ stepKern n t • g (clamp01 (1 / 2))) volume 0 1 :=
        intervalIntegrable_stepKern_smul n continuous_const
      have hzero_c : ∫ t in (0 : ℝ)..1, stepKern n t • g (clamp01 (1 / 2)) = 0 := by
        rw [intervalIntegral.integral_smul_const, intervalIntegral_stepKern, zero_smul]
      have hsub := intervalIntegral.integral_sub hint1 hint2
      simp only [← smul_sub, hzero_c, sub_zero] at hsub
      simp_rw [hsmul_eq]
      exact hsub.symm
    rw [hshift]
    have hbound : ‖∫ t in (0 : ℝ)..1, stepKern n t • (g (clamp01 t) - g (clamp01 (1 / 2)))‖ ≤
        ∫ t in (0 : ℝ)..1, |stepKern n t| * ‖g (clamp01 t) - g (clamp01 (1 / 2))‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      congr 1; ext t; rw [norm_smul, Real.norm_eq_abs]
    have hδr : (2 * ((n : ℝ) + 1))⁻¹ < r := by
      have h1 : 1 / ((N : ℝ) + 1) < 2 * r := hN
      have h2 : (n : ℝ) + 1 ≥ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h2
      have h4 : (2 * ((n : ℝ) + 1))⁻¹ = (1 / ((n : ℝ) + 1)) / 2 := by
        rw [one_div, div_eq_mul_inv, ← mul_inv, mul_comm]
      linarith
    have hmono : ∫ t in (0 : ℝ)..1, |stepKern n t| * ‖g (clamp01 t) - g (clamp01 (1 / 2))‖ ≤
        ∫ t in (0 : ℝ)..1, |stepKern n t| * (ε / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ ↦ ?_
      · exact intervalIntegrable_abs_stepKern_mul n
          ((g.continuous.comp continuous_clamp01).sub continuous_const).norm
      · exact intervalIntegrable_abs_stepKern_mul n continuous_const
      · by_cases ht : stepKern n t = 0
        · simp [ht]
        · have hdist : dist t (1 / 2) < r := by
            rw [Real.dist_eq, abs_sub_lt_iff]
            dsimp only [stepKern] at ht
            by_cases h1 : t ∈ Set.Ioo (1 / 2 - (2 * ((n : ℝ) + 1))⁻¹) (1 / 2)
            · constructor <;> linarith [h1.1, h1.2]
            · have h2 : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((n : ℝ) + 1))⁻¹) := by
                by_contra h2
                apply ht
                rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
              constructor <;> linarith [h2.1, h2.2]
          have hnorm_lt : ‖g (clamp01 t) - g (clamp01 (1 / 2))‖ < ε / 2 := by
            simpa [dist_eq_norm] using hr hdist
          exact mul_le_mul_of_nonneg_left hnorm_lt.le (abs_nonneg _)
    calc
      ‖∫ t in (0 : ℝ)..1, stepKern n t • (g (clamp01 t) - g (clamp01 (1 / 2)))‖
        ≤ ∫ t in (0 : ℝ)..1, |stepKern n t| * (ε / 2) := hbound.trans hmono
      _ = (∫ t in (0 : ℝ)..1, |stepKern n t|) * (ε / 2) := intervalIntegral.integral_mul_const _ _
      _ = ε / 2 := by rw [intervalIntegral_abs_stepKern n, one_mul]
      _ < ε := half_lt_self hε
  refine le_GQuant_of_witness hf_bd hfw fun g hfg ↦ ?_
  have hg_bd (n : ℕ) : ‖g n‖ ≤ 1 := hfg.norm_le hf_bd n
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, hw0, hw1, hg_eq⟩
  have hgn (m : ℕ) : 1 ≤ ‖g m‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε_min : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    let ε' : ℝ := min ε (1 / 2)
    let M₀ : ℝ := (k (m + 1) : ℝ) + 1
    have hM₀_pos : 0 < M₀ := by positivity
    let η : ℝ := ε' / (4 * M₀)
    have hη_pos : 0 < η := by positivity
    have hη_half : η ≤ 1 / 4 := by
      dsimp [η, ε', M₀]
      have h1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have h2 : 1 ≤ (k (m + 1) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k (m + 1) by positivity]
      calc
        min ε (1 / 2) / (4 * ((k (m + 1) : ℝ) + 1)) ≤ (1 / 2) / (4 * 1) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
        _ ≤ 1 / 4 := by norm_num
    let ψR : ℝ → ℝ := fun t ↦ max (-1 : ℝ) (min 1 ((t - 1 / 2) / η))
    have hψR_cont : Continuous ψR :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const η))
    have hψR_abs (t : ℝ) : |ψR t| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    let ψ : C(Set.Icc (0 : ℝ) 1, 𝕜) :=
      { toFun := fun u ↦ (ψR u.1 : 𝕜)
        continuous_toFun := RCLike.continuous_ofReal.comp (hψR_cont.comp continuous_subtype_val) }
    have hψ_norm : ‖ψ‖ ≤ 1 := by
      rw [ContinuousMap.norm_le ψ zero_le_one]
      intro u
      change ‖(ψR u.1 : 𝕜)‖ ≤ 1
      rw [RCLike.norm_ofReal]
      exact hψR_abs u.1
    have hψ_eval (i : ℕ) (hi : i ∈ Finset.Ico (k m) (k (m + 1))) :
        ‖f i ψ - 1‖ ≤ ε' := by
      have hiM : (i : ℝ) + 1 ≤ M₀ := by
        dsimp [M₀]
        exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)
          (le_add_of_nonneg_right zero_le_one)
      have hcont_lhs : Continuous fun t ↦ ψR (clamp01 t).1 :=
        hψR_cont.comp (continuous_subtype_val.comp continuous_clamp01)
      have hint_lhs : IntervalIntegrable
          (fun t ↦ stepKern i t * ψR (clamp01 t).1) volume 0 1 := by
        simpa only [smul_eq_mul] using intervalIntegrable_stepKern_smul i hcont_lhs
      have hint_rhs : IntervalIntegrable (fun t ↦ |stepKern i t|) volume 0 1 := by
        simpa only [mul_one] using
          intervalIntegrable_abs_stepKern_mul i (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      have hfi_eq : f i ψ = ((∫ t in (0 : ℝ)..1, stepKern i t * ψR (clamp01 t).1 : ℝ) : 𝕜) := by
        change ∫ t in (0 : ℝ)..1, (stepKern i t : 𝕜) • (ψR (clamp01 t).1 : 𝕜) = _
        have h1 : (fun t ↦ (stepKern i t : 𝕜) • (ψR (clamp01 t).1 : 𝕜)) =
            fun t ↦ (RCLike.ofRealLI (K := 𝕜)).toContinuousLinearMap
              (stepKern i t * ψR (clamp01 t).1) := by
          ext t; simp [smul_eq_mul, RCLike.ofReal_mul]
        rw [h1, (RCLike.ofRealLI (K := 𝕜)).toContinuousLinearMap.intervalIntegral_comp_comm
          hint_lhs]
        rfl
      have h1_eq : (1 : 𝕜) = ((∫ t in (0 : ℝ)..1, |stepKern i t| : ℝ) : 𝕜) := by
        rw [intervalIntegral_abs_stepKern i, RCLike.ofReal_one]
      rw [hfi_eq, h1_eq, ← map_sub, RCLike.norm_ofReal, ← intervalIntegral.integral_sub,
        ← Real.norm_eq_abs]
      · refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        have hmono : ∫ t in (0 : ℝ)..1, ‖stepKern i t * ψR (clamp01 t).1 - |stepKern i t|‖ ≤
            ∫ t in (0 : ℝ)..1,
              (Set.Ioo (1 / 2 - η) (1 / 2 + η)).indicator (fun _ ↦ 2 * M₀) t := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
          · exact (hint_lhs.sub hint_rhs).norm
          · have hconst_int : IntegrableOn (fun _ : ℝ ↦ 2 * M₀) (Set.Ioc 0 1) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
                (continuous_const.intervalIntegrable 0 1)
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
              (hconst_int.indicator measurableSet_Ioo)
          · rw [Real.norm_eq_abs]
            have hclamp_t : (clamp01 t).1 = t := by
              simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]
            rw [hclamp_t]
            by_cases hwin : t ∈ Set.Ioo (1 / 2 - η) (1 / 2 + η)
            · rw [Set.indicator_of_mem hwin]
              have hkern_le : |stepKern i t| ≤ M₀ := by
                rw [abs_stepKern_eq]
                dsimp only
                by_cases ha : t ∈ Set.Ioo (1 / 2 - (2 * ((i : ℝ) + 1))⁻¹) (1 / 2)
                · have hb : t ∉ Set.Ioo (1 / 2) (1 / 2 + (2 * ((i : ℝ) + 1))⁻¹) :=
                    fun h ↦ by linarith [ha.2, h.1]
                  rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, add_zero]
                  exact hiM
                · by_cases hb : t ∈ Set.Ioo (1 / 2) (1 / 2 + (2 * ((i : ℝ) + 1))⁻¹)
                  · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, zero_add]
                    exact hiM
                  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, add_zero]
                    exact hM₀_pos.le
              calc
                |stepKern i t * ψR t - (|stepKern i t|)|
                  ≤ |stepKern i t * ψR t| + |stepKern i t| := by
                      simpa [abs_abs] using abs_sub (stepKern i t * ψR t) |stepKern i t|
                _ = |stepKern i t| * |ψR t| + |stepKern i t| := by rw [abs_mul]
                _ ≤ |stepKern i t| * 1 + |stepKern i t| := by
                      gcongr; exact hψR_abs t
                _ = 2 * |stepKern i t| := by ring
                _ ≤ 2 * M₀ := by linarith
            · rw [Set.indicator_of_notMem hwin]
              simp only [Set.mem_Ioo, not_and_or, not_lt] at hwin
              have hzero : stepKern i t * ψR t - |stepKern i t| = 0 := by
                rcases hwin with hle | hge
                · have hneg1 : (t - 1 / 2) / η ≤ -1 :=
                    (div_le_iff₀ hη_pos).mpr (by linarith)
                  have hψ_eq : ψR t = -1 := by
                    dsimp [ψR]
                    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                  have hlt : t < 1 / 2 := by linarith
                  rw [hψ_eq, mul_neg_one, abs_of_nonpos (stepKern_nonpos_of_lt hlt), sub_self]
                · have hpos1 : 1 ≤ (t - 1 / 2) / η :=
                    (le_div_iff₀ hη_pos).mpr (by linarith)
                  have hψ_eq : ψR t = 1 := by
                    dsimp [ψR]
                    rw [min_eq_left hpos1, max_eq_right (by norm_num)]
                  have hgt : 1 / 2 < t := by linarith
                  rw [hψ_eq, mul_one, abs_of_nonneg (stepKern_pos_of_gt hgt), sub_self]
              rw [hzero, abs_zero]
        have hint_win : ∫ t in (0 : ℝ)..1,
            (Set.Ioo (1 / 2 - η) (1 / 2 + η)).indicator (fun _ ↦ 2 * M₀) t = ε' := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          have hsub : Set.Ioo (1 / 2 - η) (1 / 2 + η) ⊆ Set.Ioc 0 1 :=
            fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const,
            Real.volume_real_Ioo_of_le (by linarith)]
          dsimp [η]
          field_simp [hM₀_pos.ne']
          ring
        exact hmono.trans_eq hint_win
      · exact hint_lhs
      · exact hint_rhs
    have hdiff : ‖g m ψ - 1‖ ≤ ε' := by
      have hsum_w : ∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) = 1 := by
        simpa [RCLike.ofReal_sum] using congrArg (fun r : ℝ ↦ (r : 𝕜)) (hw1 m)
      have h1 : g m ψ - 1 = ∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) * (f i ψ - 1) := by
        calc
          g m ψ - 1
            = (∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) * f i ψ) -
                (∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜)) * 1 := by
              rw [hg_eq m, sum_apply, hsum_w, one_mul]
              rfl
          _ = ∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) * (f i ψ - 1) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_sub, mul_one]
      rw [h1]
      calc
        ‖∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) * (f i ψ - 1)‖
          ≤ ∑ i ∈ Finset.Ico (k m) (k (m + 1)), ‖(w m i : 𝕜) * (f i ψ - 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Ico (k m) (k (m + 1)), w m i * ε' := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 m i hi)]
            exact mul_le_mul_of_nonneg_left (hψ_eval i hi) (hw0 m i hi)
        _ = ε' := by rw [← Finset.sum_mul, hw1 m, one_mul]
    have hnorm1 : 1 - ε' ≤ ‖g m ψ‖ := by
      have htri : (1 : ℝ) ≤ ‖g m ψ‖ + ‖g m ψ - 1‖ := by
        simpa only [sub_sub_cancel, norm_one] using norm_sub_le (g m ψ) (g m ψ - 1)
      linarith
    have hnorm2 : ‖g m ψ‖ ≤ ‖g m‖ :=
      ((g m).le_opNorm ψ).trans (mul_le_of_le_one_right (norm_nonneg _) hψ_norm)
    linarith [min_le_left ε (1 / 2)]
  exact Filter.le_limsup_of_frequently_le (Frequently.of_forall hgn)
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hg_bd n⟩⟩

end GrothendieckExamples

section Lemma312AndTheorem34

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `(f_n)` is weak* null and norm-bounded in `X*`, then
`limsup ‖f_n‖ ≤ ca((f_n)) ≤ 2 limsup ‖f_n‖`. -/
theorem limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm_of_bdd {f : ℕ → StrongDual 𝕜 X}
    {M : ℝ} (hf_bd : ∀ n, ‖f n‖ ≤ M) (hfw : IsWeakStarNull 𝕜 f) :
    Filter.limsup (fun n ↦ ‖f n‖) atTop ≤ ca f ∧
      ca f ≤ 2 * Filter.limsup (fun n ↦ ‖f n‖) atTop := by
  constructor
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_norm_sub_lt_of_ca_lt hf_bd (lt_add_of_pos_right (ca f) hε)
    have htail : ∀ k ≥ N, ‖f k‖ ≤ ca f + ε := fun k hk ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (ca_nonneg f) hε.le) fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
            inv_mul_cancel₀ hx_pos.ne']
        have hlim : Tendsto (fun l ↦ ‖f k u - f l u‖) atTop (𝓝 ‖f k u‖) := by
          have h0 := (isWeakStarNull_iff_forall_eval 𝕜).mp hfw u
          simpa using (tendsto_const_nhds.sub h0).norm
        have hle_u : ‖f k u‖ ≤ ca f + ε := by
          refine le_of_tendsto hlim ?_
          filter_upwards [eventually_ge_atTop N] with l hl
          calc
            ‖f k u - f l u‖ = ‖(f k - f l) u‖ := rfl
            _ ≤ ‖f k - f l‖ * ‖u‖ := (f k - f l).le_opNorm u
            _ ≤ ca f + ε := by rw [hu_norm, mul_one]; exact (hN k l hk hl).le
        have hfk : ‖f k u‖ = ‖x‖⁻¹ * ‖f k x‖ := by
          dsimp [u]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        rw [hfk] at hle_u
        calc
          ‖f k x‖ = ‖x‖ * (‖x‖⁻¹ * ‖f k x‖) := by field_simp [hx_pos.ne']
          _ ≤ ‖x‖ * (ca f + ε) := mul_le_mul_of_nonneg_left hle_u hx_pos.le
          _ = (ca f + ε) * ‖x‖ := mul_comm _ _
    exact Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ norm_nonneg _))
      (eventually_atTop.mpr ⟨N, htail⟩)
  · suffices h : ∀ c : ℝ, Filter.limsup (fun n ↦ ‖f n‖) atTop < c → ca f ≤ 2 * c by
      by_contra hlt
      push Not at hlt
      let c : ℝ := (ca f / 2 + Filter.limsup (fun n ↦ ‖f n‖) atTop) / 2
      have h1 := h c (by dsimp [c]; linarith)
      dsimp [c] at h1
      linarith
    intro c hc
    have hbdd_b : BddBelow { a : ℝ | ∀ᶠ n in atTop, ‖f n‖ ≤ a } :=
      ⟨0, fun a ha ↦ by obtain ⟨n, hn⟩ := ha.exists; exact (norm_nonneg _).trans hn⟩
    have hne_b : { a : ℝ | ∀ᶠ n in atTop, ‖f n‖ ≤ a }.Nonempty := ⟨M, Eventually.of_forall hf_bd⟩
    rw [Filter.limsup_eq] at hc
    obtain ⟨a, ha, hac⟩ := (csInf_lt_iff hbdd_b hne_b).mp hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    refine (ca_le_of_forall_ge (c := 2 * a) ⟨N, fun k l hk hl ↦ ?_⟩).trans (by linarith)
    exact (norm_sub_le _ _).trans ((add_le_add (hN k hk) (hN l hl)).trans_eq (two_mul a).symm)

/-- For any weak* null sequence `(f_n)` in the dual of a Banach space `X`,
`limsup ‖f_n‖ ≤ ca((f_n)) ≤ 2 limsup ‖f_n‖`. -/
theorem limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm [CompleteSpace X]
    {f : ℕ → StrongDual 𝕜 X} (hfw : IsWeakStarNull 𝕜 f) :
    Filter.limsup (fun n ↦ ‖f n‖) atTop ≤ ca f ∧
      ca f ≤ 2 * Filter.limsup (fun n ↦ ‖f n‖) atTop := by
  obtain ⟨_, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
  exact limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm_of_bdd hf_bd hfw

/-- For any normed space `X`, `K₁(X) ≤ G(X) ≤ R(X*)`. -/
theorem K1_le_GQuant_and_GQuant_le_RQuant_strongDual :
    K1 𝕜 X ≤ GQuant 𝕜 X ∧ GQuant 𝕜 X ≤ RQuant 𝕜 (StrongDual 𝕜 X) := by
  constructor
  · suffices h : ∀ c : ℝ, 0 < c → c < K1 𝕜 X → c ≤ GQuant 𝕜 X by
      rcases K1_nonneg (𝕜 := 𝕜) (X := X) |>.eq_or_lt with h0 | hpos
      · rw [← h0]; exact GQuant_nonneg
      · by_contra hlt
        push Not at hlt
        let c : ℝ := (GQuant 𝕜 X + K1 𝕜 X) / 2
        have h1 := h c (by dsimp [c]; linarith [GQuant_nonneg (𝕜 := 𝕜) (X := X)])
          (by dsimp [c]; linarith)
        dsimp [c] at h1
        linarith
    intro c _ hc_lt
    obtain ⟨f, hf_bd, hfw, hfc⟩ := exists_seq_of_lt_K1 hc_lt
    refine le_GQuant_of_witness hf_bd hfw fun g hfg ↦ ?_
    have hα_le : alpha 𝕜 g ≤ Filter.limsup (fun n ↦ ‖g n‖) atTop := by
      refine alpha_le_of_forall fun K hK ↦ ?_
      have hK_sub : K ⊆ Metric.closedBall (0 : X) 1 :=
        (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK |>.1
      refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
        (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
        ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hfg.norm_le hf_bd n⟩⟩
      exact supEvalOn_le_norm (g n) hK_sub
    exact (hfc g hfg).le.trans hα_le
  · suffices h : ∀ c : ℝ, 0 < c → c < GQuant 𝕜 X → c ≤ RQuant 𝕜 (StrongDual 𝕜 X) by
      rcases GQuant_nonneg (𝕜 := 𝕜) (X := X) |>.eq_or_lt with h0 | hpos
      · rw [← h0]; exact RQuant_nonneg
      · by_contra hlt
        push Not at hlt
        let c : ℝ := (RQuant 𝕜 (StrongDual 𝕜 X) + GQuant 𝕜 X) / 2
        have h1 := h c (by dsimp [c]; linarith [RQuant_nonneg (𝕜 := 𝕜) (X := StrongDual 𝕜 X)])
          (by dsimp [c]; linarith)
        dsimp [c] at h1
        linarith
    intro c _ hc_lt
    obtain ⟨f, hf_bd, hfw, hfc⟩ := exists_seq_of_lt_GQuant hc_lt
    refine le_RQuant_of_witness hf_bd fun g hfg ↦ ?_
    have hgw : IsWeakStarNull 𝕜 g := hfw.convexBlockSubseq hfg
    have hlim := (limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm_of_bdd
      (fun n ↦ hfg.norm_le hf_bd n) hgw).1
    exact (hfc g hfg).le.trans hlim

end Lemma312AndTheorem34

end Papers.arxiv_2102_00857
