module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.RokhlinFormula

import PaperLib.Dynamics.Circle.ExpandingMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Topological Pressure and Equilibrium State (`arXiv:2111.12882`)

Formalizes the open-cover topological pressure bounds, variational characterization, and unique
equilibrium measure from Section 5.2 (`main.tex:796-909`):
- `lemma_log_chi_le_openCoverPressure`: lower bound $\log \chi \le P_{\mathrm{cover}}(T, f)$.
- `openCoverPressure_eq_log_chi`: exact equality $P_{\mathrm{cover}}(T, f) = \log \chi$.
- `potential_zero_lt_log_chi`: strict inequality $f(0) < \log \chi$ at the fixed point.
- `freeEnergy_le_log_chi` and `freeEnergy_eigenEquilibriumMeasure`: variational free-energy
  upper bound and attainment at $\mu = h \nu$.
- `variationalPressure_eq_log_chi`, `eq_eigenEquilibriumMeasure_of_freeEnergy_eq_log_chi`, and
  `proposition_equilibrium_state`: variational pressure $P(T, f) = \log \chi$ and uniqueness of
  the equilibrium measure $\mu = h\nu$.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function MeasureTheory Set

/-! ### Private Helpers for Open-Cover Sums and Transfer Operator Iterates -/

private lemma continuous_inFamilyF {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T) :
    Continuous T :=
  let ⟨_, _, hV, hEq⟩ := inFamilyF_iff.mp hT; hEq ▸ continuous_circleMapOfCoeff hV

private lemma finite_preimage_iterate_inFamilyF {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (n : ℕ) (x : UnitAddCircle) :
    {w : UnitAddCircle | T^[n] w = x}.Finite := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : {w : UnitAddCircle | (circleMapOfCoeff V)^[n + 1] w = x} =
        ⋃ i : Fin (branchCount V),
          {w : UnitAddCircle | (circleMapOfCoeff V)^[n] w = branchInv V i.1 x} := by
      ext w
      simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', Set.mem_iUnion]
      exact ⟨fun hw ↦ let ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hw; ⟨i, hi.symm⟩,
        fun ⟨i, hi⟩ ↦ by rw [hi]; exact circleMapOfCoeff_branchInv hV i.1 x⟩
    rw [heq]; exact Set.finite_iUnion fun i ↦ ih (branchInv V i.1 x)

private lemma transferOp_iterate_apply_eq_subtype_sum {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f φ : C(UnitAddCircle, ℝ)) (n : ℕ) (x : UnitAddCircle)
    [Fintype {w : UnitAddCircle // T^[n] w = x}] :
    ((transferOp hT f)^[n] φ) x =
      ∑ w : {w : UnitAddCircle // T^[n] w = x}, Real.exp (birkhoffSum T f n w.1) * φ w.1 := by
  classical
  rw [transferOp_iterate_apply]
  have hfin := finite_preimage_iterate_inFamilyF hT n x
  have hsupp : (Function.support fun y : UnitAddCircle ↦
      if T^[n] y = x then Real.exp (birkhoffSum T f n y) * φ y else 0) ⊆ hfin.toFinset :=
    fun y hy ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
        Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢; exact hy.1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact (Finset.sum_nbij (fun w : {w : UnitAddCircle // T^[n] w = x} ↦ w.1)
    (fun w _ ↦ hfin.mem_toFinset.mpr w.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hfin.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun w _ ↦ by simp [w.2])).symm

private lemma integral_transferOp_iterate_eq_pow_mul {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f φ : C(UnitAddCircle, ℝ))
    {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ} (hχ_pos : 0 < χ)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle)) :
    ∀ n : ℕ, ∫ x, ((transferOp hT f)^[n] φ) x ∂(ν : Measure UnitAddCircle) =
      χ ^ n * ∫ x, φ x ∂(ν : Measure UnitAddCircle)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply',
      ← integral_transferDualMeasure hT f (ν : Measure UnitAddCircle), hν_eig,
      integral_smul_measure, ENNReal.toReal_ofReal hχ_pos.le, smul_eq_mul,
      integral_transferOp_iterate_eq_pow_mul hT f φ hχ_pos hν_eig n, ← mul_assoc,
      mul_comm χ (χ ^ n), ← pow_succ]

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc
      ∑ b ∈ f a ∪ s.biUnion f, g b
        = ∑ b ∈ (f a ∪ s.biUnion f) \ f a, g b + ∑ b ∈ f a, g b :=
          (Finset.sum_sdiff (Finset.subset_union_left : f a ⊆ f a ∪ s.biUnion f)).symm
      _ ≤ ∑ b ∈ s.biUnion f, g b + ∑ b ∈ f a, g b := by
          have hsub : (f a ∪ s.biUnion f) \ f a ⊆ s.biUnion f := fun x hx ↦ by
            rcases Finset.mem_sdiff.mp hx with ⟨hxu, hxa⟩
            exact (Finset.mem_union.mp hxu).resolve_left hxa
          linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := g) hsub fun b _ _ ↦ hg b]
      _ ≤ (∑ x ∈ s, ∑ b ∈ f x, g b) + ∑ b ∈ f a, g b := by linarith
      _ = ∑ b ∈ f a, g b + ∑ x ∈ s, ∑ b ∈ f x, g b := add_comm _ _

private lemma continuous_birkhoffSum {T : UnitAddCircle → UnitAddCircle} (hT_cont : Continuous T)
    (f : C(UnitAddCircle, ℝ)) (n : ℕ) : Continuous (birkhoffSum T f n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact continuous_zero
  | succ n ih =>
    have heq : birkhoffSum T f (n + 1) = fun x ↦ birkhoffSum T f n x + f (T^[n] x) :=
      funext fun x ↦ birkhoffSum_succ_apply T f n x
    rw [heq]
    exact ih.add (f.continuous.comp (hT_cont.iterate n))

private lemma dist_le_diam_of_mem_circle {s : Set UnitAddCircle} {x y : UnitAddCircle}
    (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ Metric.diam s :=
  Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ s)) hx hy

private lemma injOn_iterate_mem_dynSetCover {T : UnitAddCircle → UnitAddCircle} {ϱ₀ : ℝ}
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    {𝒜 : Set (Set UnitAddCircle)} (hdiam : ∀ A ∈ 𝒜, Metric.diam A < ϱ₀)
    {n : ℕ} (hn : 1 ≤ n) {B : Set UnitAddCircle} (hB : B ∈ Dynamics.dynSetCover T 𝒜 n) :
    Set.InjOn (T^[n]) B := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨A, hA, rfl⟩ := Dynamics.mem_dynSetCover_succ_iff.mp hB
    intro x hx y hy hxy
    have hind : ∀ d : ℕ, d ≤ m + 1 → T^[m + 1 - d] x = T^[m + 1 - d] y := by
      intro d
      induction d with
      | zero => intro _; simpa using hxy
      | succ d ih =>
        intro hd
        have hsucc := ih (by omega)
        have hTeq : T (T^[m + 1 - (d + 1)] x) = T (T^[m + 1 - (d + 1)] y) := by
          rw [← Function.iterate_succ_apply' T (m + 1 - (d + 1)) x,
            ← Function.iterate_succ_apply' T (m + 1 - (d + 1)) y,
            show (m + 1 - (d + 1)).succ = m + 1 - d by omega]
          exact hsucc
        let k : Fin (m + 1) := ⟨m + 1 - (d + 1), by omega⟩
        have hxA : T^[k.1] x ∈ A k := (Set.mem_iInter.mp hx) k
        have hyA : T^[k.1] y ∈ A k := (Set.mem_iInter.mp hy) k
        have hlt : dist (T^[k.1] x) (T^[k.1] y) < ϱ₀ :=
          (dist_le_diam_of_mem_circle hxA hyA).trans_lt (hdiam (A k) (hA k))
        by_contra hne
        linarith [hsep _ _ hTeq hne]
    simpa using hind (m + 1) le_rfl

private lemma pow_le_openCoverPartitionSum_of_diam_lt {T : UnitAddCircle → UnitAddCircle}
    {f : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ ϱ₀ : ℝ}
    (hT : InFamilyF T)
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hχ_pos : 0 < χ)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    {𝒜 : Set (Set UnitAddCircle)} (h𝒜 : Dynamics.IsOpenCover Set.univ 𝒜)
    (hdiam : ∀ A ∈ 𝒜, Metric.diam A < ϱ₀) {n : ℕ} (hn : 1 ≤ n) :
    χ ^ n ≤ openCoverPartitionSum T f 𝒜 n := by
  classical
  have hT_cont := continuous_inFamilyF hT
  have hdyn : Dynamics.IsOpenCover Set.univ (Dynamics.dynSetCover T 𝒜 n) :=
    h𝒜.dynSetCover_univ hT_cont Set.univ n
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_univ.elim_finite_subcover_image hdyn.1 (Set.sUnion_eq_biUnion.symm ▸ hdyn.2)
  have hne : {r : ℝ | ∃ ℬ : Finset (Set UnitAddCircle),
      (ℬ : Set (Set UnitAddCircle)) ⊆ Dynamics.dynSetCover T 𝒜 n ∧
      (Set.univ ⊆ ⋃ B ∈ ℬ, B) ∧
      r = ∑ B ∈ ℬ, if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0}.Nonempty :=
    ⟨_, ht_fin.toFinset, by simpa using ht_sub, by simpa using ht_cov, rfl⟩
  rw [openCoverPartitionSum_def]
  refine le_csInf hne ?_
  rintro _ ⟨ℬ, hℬ_sub, hℬ_cov, rfl⟩
  have hbdd_range : BddAbove (Set.range (birkhoffSum T f n)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (continuous_birkhoffSum hT_cont f n)).bddAbove
  have hpt : ∀ x : UnitAddCircle, ((transferOp hT f)^[n] 1) x ≤
      ∑ B ∈ ℬ, if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0 := by
    intro x
    let _ : Fintype {w : UnitAddCircle // T^[n] w = x} :=
      (finite_preimage_iterate_inFamilyF hT n x).fintype
    rw [transferOp_iterate_apply_eq_subtype_sum hT f 1 n x]
    have hmem_ℬ : ∀ w : {w : UnitAddCircle // T^[n] w = x}, ∃ B ∈ ℬ, w.1 ∈ B := fun w ↦ by
      simpa using hℬ_cov (Set.mem_univ w.1)
    choose φ hφ_mem hφ_in using hmem_ℬ
    have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ by
      have hinj := injOn_iterate_mem_dynSetCover hsep hdiam hn (hℬ_sub (hφ_mem w₁))
      exact Subtype.ext (hinj (hφ_in w₁) (heq ▸ hφ_in w₂) (w₁.2.trans w₂.2.symm))
    have hterm_le : ∀ w : {w : UnitAddCircle // T^[n] w = x},
        Real.exp (birkhoffSum T f n w.1) * (1 : C(UnitAddCircle, ℝ)) w.1 ≤
          if (φ w).Nonempty then Real.exp (sSup (birkhoffSum T f n '' φ w)) else 0 := fun w ↦ by
      have hneB : (φ w).Nonempty := ⟨w.1, hφ_in w⟩
      simp only [hneB, ↓reduceIte, ContinuousMap.one_apply, mul_one]
      exact Real.exp_le_exp.mpr (le_csSup (hbdd_range.mono (Set.image_subset_range _ _))
        ⟨w.1, hφ_in w, rfl⟩)
    calc
      ∑ w : {w : UnitAddCircle // T^[n] w = x},
          Real.exp (birkhoffSum T f n w.1) * (1 : C(UnitAddCircle, ℝ)) w.1
        ≤ ∑ w : {w : UnitAddCircle // T^[n] w = x},
            (if (φ w).Nonempty then Real.exp (sSup (birkhoffSum T f n '' φ w)) else 0) :=
          Finset.sum_le_sum fun w _ ↦ hterm_le w
      _ = ∑ B ∈ Finset.univ.image φ,
            (if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0) :=
          (Finset.sum_image (f := fun B : Set UnitAddCircle ↦
            if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0)
            (fun w₁ _ w₂ _ heq ↦ hφ_inj heq)).symm
      _ ≤ ∑ B ∈ ℬ, (if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun B hB ↦ by
              rcases Finset.mem_image.mp hB with ⟨w, _, rfl⟩
              exact hφ_mem w)
            (fun B _ _ ↦ by split_ifs <;> positivity)
  have hint_eq : ∫ x, ((transferOp hT f)^[n] 1) x ∂(ν : Measure UnitAddCircle) = χ ^ n := by
    rw [integral_transferOp_iterate_eq_pow_mul hT f 1 hχ_pos hν_eig n]
    simp
  calc
    χ ^ n = ∫ x, ((transferOp hT f)^[n] 1) x ∂(ν : Measure UnitAddCircle) := hint_eq.symm
    _ ≤ ∫ _x, (∑ B ∈ ℬ,
          if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0)
          ∂(ν : Measure UnitAddCircle) :=
        integral_mono
          (((transferOp hT f)^[n] 1).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) hpt
    _ = ∑ B ∈ ℬ, if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0 := by simp

private lemma log_chi_le_openCoverPressureForCover {T : UnitAddCircle → UnitAddCircle}
    {f : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ ϱ₀ : ℝ}
    (hT : InFamilyF T)
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hχ_pos : 0 < χ)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    {𝒜 : Set (Set UnitAddCircle)} (h𝒜 : Dynamics.IsOpenCover Set.univ 𝒜)
    (hdiam : ∀ A ∈ 𝒜, Metric.diam A < ϱ₀) :
    ((Real.log χ : ℝ) : EReal) ≤ openCoverPressureForCover T f 𝒜 := by
  rw [openCoverPressureForCover_def]
  refine Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hpow_le : χ ^ n ≤ openCoverPartitionSum T f 𝒜 n :=
    pow_le_openCoverPartitionSum_of_diam_lt hT hsep hχ_pos hν_eig h𝒜 hdiam hn
  have hlog_le : (n : ℝ) * Real.log χ ≤ Real.log (openCoverPartitionSum T f 𝒜 n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hχ_pos n) hpow_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hn_pos).mpr (by linarith))

/-! ### Open-Cover Topological Pressure -/

/-- Lower bound on open-cover topological pressure by the logarithm of the Ruelle–Perron–Frobenius
eigenvalue. -/
theorem lemma_log_chi_le_openCoverPressure {T : UnitAddCircle → UnitAddCircle}
    {f : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle)) :
    ((Real.log χ : ℝ) : EReal) ≤ openCoverPressure T f := by
  obtain ⟨V, σ, hV, hTeq⟩ := inFamilyF_iff.mp hT
  obtain ⟨ϱ₀, hϱ₀_pos, _, _, hsep_V, _, _⟩ := exists_expanding_radius_props hV
  have hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂ := by
    simpa [hTeq] using hsep_V
  rw [openCoverPressure_def]
  refine le_iInf₂ fun ε hε ↦ ?_
  let r : ℝ := min (ε / 3) (ϱ₀ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  let 𝒜 : Set (Set UnitAddCircle) := Set.range (fun x : UnitAddCircle ↦ Metric.ball x r)
  have h𝒜 : Dynamics.IsOpenCover Set.univ 𝒜 := by
    refine ⟨?_, fun x _ ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball
    · exact Set.mem_sUnion.mpr ⟨Metric.ball x r, ⟨x, rfl⟩, Metric.mem_ball_self hr_pos⟩
  have hdiam_ε : ∀ A ∈ 𝒜, Metric.diam A ≤ ε := by
    rintro _ ⟨x, rfl⟩
    exact (Metric.diam_ball hr_pos.le).trans
      (by dsimp [r]; linarith [min_le_left (ε / 3) (ϱ₀ / 3)])
  have hdiam_ϱ : ∀ A ∈ 𝒜, Metric.diam A < ϱ₀ := by
    rintro _ ⟨x, rfl⟩
    exact (Metric.diam_ball hr_pos.le).trans_lt
      (by dsimp [r]; linarith [min_le_right (ε / 3) (ϱ₀ / 3)])
  refine le_trans (log_chi_le_openCoverPressureForCover hT hsep hχ_pos hν_eig h𝒜 hdiam_ϱ) ?_
  exact le_iSup_of_le 𝒜 (le_iSup_of_le ⟨h𝒜, hdiam_ε⟩ le_rfl)

/-- Exact identity equating open-cover topological pressure with the logarithm of the
Ruelle–Perron–Frobenius eigenvalue. -/
theorem openCoverPressure_eq_log_chi {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    openCoverPressure T f = ((Real.log χ : ℝ) : EReal) := by
  classical
  refine le_antisymm ?_ (lemma_log_chi_le_openCoverPressure hT hχ_pos hν_eig)
  obtain ⟨V, σ, hV, hTeq⟩ := inFamilyF_iff.mp hT
  obtain ⟨ϱ₀, ϱ₁, C₁, hϱ₀_pos, hϱ₁_pos, hC₁_pos, hϱ₁_le, hsep, hcompat⟩ :=
    exists_compat_small_radius hT hcomp
  let ε₀ : ℝ := ϱ₁ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hϱ₁_pos
  have hε₀_lt_ϱ₁ : ε₀ < ϱ₁ := half_lt_self hϱ₁_pos
  have hε₀_lt_ϱ₀ : ε₀ < ϱ₀ := hε₀_lt_ϱ₁.trans (hϱ₁_le.trans_lt (half_lt_self hϱ₀_pos))
  have htend1 := proposition_convergence_of_iterates hT hω hΩ hcomp hf hχ_pos hh_pos hh_int
    hν_eig hh_eig 1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend1 1 zero_lt_one
  let u1 : ℕ → C(UnitAddCircle, ℝ) := fun k ↦ (χ⁻¹) ^ k • (transferOp hT f)^[k] 1
  let M₁ : ℝ := max (‖h‖ + 1) (1 + ∑ k ∈ Finset.range N₁, ‖u1 k‖)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hiter1_le : ∀ (k : ℕ) (z : UnitAddCircle), ((transferOp hT f)^[k] 1 z) ≤ M₁ * χ ^ k := by
    intro k z
    have hnorm_le : ‖u1 k‖ ≤ M₁ := by
      by_cases hk : N₁ ≤ k
      · have hd := hN₁ k hk
        rw [show (∫ x, (1 : C(UnitAddCircle, ℝ)) x ∂(ν : Measure UnitAddCircle)) • h = h by
          simp] at hd
        have hd' : ‖u1 k - h‖ < 1 := by simpa [u1, dist_eq_norm] using hd
        have h1 : ‖u1 k‖ ≤ ‖h‖ + 1 := by
          calc
            ‖u1 k‖ = ‖(u1 k - h) + h‖ := by rw [sub_add_cancel]
            _ ≤ ‖u1 k - h‖ + ‖h‖ := norm_add_le _ _
            _ ≤ ‖h‖ + 1 := by linarith
        exact h1.trans (le_max_left _ _)
      · have hk_mem : k ∈ Finset.range N₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
        have h1 : ‖u1 k‖ ≤ 1 + ∑ j ∈ Finset.range N₁, ‖u1 j‖ :=
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (u1 j)) hk_mem).trans (by linarith)
        exact h1.trans (le_max_right _ _)
    have hval : (χ⁻¹) ^ k * ((transferOp hT f)^[k] 1 z) ≤ M₁ := by
      change (u1 k) z ≤ M₁
      exact ((u1 k).norm_coe_le_norm z |>.trans' (le_abs_self _)).trans hnorm_le
    have hpow_pos : 0 < χ ^ k := pow_pos hχ_pos k
    have h1 := mul_le_mul_of_nonneg_left hval hpow_pos.le
    calc
      ((transferOp hT f)^[k] 1 z)
        = χ ^ k * ((χ⁻¹) ^ k * ((transferOp hT f)^[k] 1 z)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hχ_pos.ne', one_pow, one_mul]
      _ ≤ χ ^ k * M₁ := h1
      _ = M₁ * χ ^ k := mul_comm _ _
  rw [openCoverPressure_def]
  refine iInf₂_le_of_le ε₀ hε₀_pos (iSup₂_le fun 𝒜 ⟨h𝒜, hdiam⟩ ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    lebesgue_number_lemma_of_metric_sUnion isCompact_univ h𝒜.1 h𝒜.2
  let r₀ : ℝ := min (δ / 2) ε₀
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) hε₀_pos
  have hr₀_lt_δ : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr₀_le_ε₀ : r₀ ≤ ε₀ := min_le_right _ _
  obtain ⟨Z, hZ_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : UnitAddCircle ↦ Metric.ball z r₀) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr₀_pos⟩)
  have hZ_ne : Z.Nonempty := by
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hZ_cov (Set.mem_univ (0 : UnitAddCircle)))
    exact ⟨z, hz⟩
  let Mf : ℝ := (modulusSeminorm ω f / C₁) * Ω (1 / 2) + ‖f‖
  let C_const : ℝ := (Z.card : ℝ) * Real.exp Mf * M₁
  have hC_pos : 0 < C_const := by
    have hZc : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ_ne.card_pos
    positivity
  have hpart_le : ∀ m : ℕ, openCoverPartitionSum T f 𝒜 (m + 1) ≤ C_const * χ ^ m := by
    intro m
    let _ (z : UnitAddCircle) : Fintype {w : UnitAddCircle // T^[m] w = z} :=
      (finite_preimage_iterate_inFamilyF hT m z).fintype
    have hleb : ∀ x : UnitAddCircle, ∃ A ∈ 𝒜, Metric.ball x δ ⊆ A := fun x ↦
      hδ x (Set.mem_univ x)
    choose A_of hA_mem hA_ball using hleb
    let B (z : UnitAddCircle) (w : {w : UnitAddCircle // T^[m] w = z}) : Set UnitAddCircle :=
      ⋂ j : Fin (m + 1), T^[j.1] ⁻¹' A_of (T^[j.1] w.1)
    let ℬ : Finset (Set UnitAddCircle) :=
      Z.biUnion fun z ↦ Finset.univ.image fun w : {w : UnitAddCircle // T^[m] w = z} ↦ B z w
    have hℬ_sub : (ℬ : Set (Set UnitAddCircle)) ⊆ Dynamics.dynSetCover T 𝒜 (m + 1) := by
      intro E hE
      rw [Finset.mem_coe, Finset.mem_biUnion] at hE
      obtain ⟨z, _, hz⟩ := hE
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact Dynamics.mem_dynSetCover_succ_iff.mpr
        ⟨fun j ↦ A_of (T^[j.1] w.1), fun j ↦ hA_mem _, rfl⟩
    have hℬ_cov : Set.univ ⊆ ⋃ E ∈ ℬ, E := by
      intro x _
      obtain ⟨z, hz, hx_ball⟩ := Set.mem_iUnion₂.mp (hZ_cov (Set.mem_univ (T^[m] x)))
      have hdist : dist z (T^[m] x) < r₀ := by simpa [Metric.mem_ball, dist_comm] using hx_ball
      obtain ⟨τ, hτ_bij, hτ_prop⟩ := exists_paired_preimage_bij hT hsep hϱ₁_le hcompat
        ((lt_of_lt_of_le hdist hr₀_le_ε₀).trans hε₀_lt_ϱ₁) m
      obtain ⟨w, hw⟩ := hτ_bij.surjective ⟨x, rfl⟩
      have hx_mem_B : x ∈ B z w := by
        refine Set.mem_iInter.mpr fun j ↦ ?_
        have hdj := ((hτ_prop w).1 j.1 (by omega)).1
        have hw_eq : (τ w).1 = x := congrArg Subtype.val hw
        rw [hw_eq] at hdj
        have hball_mem : T^[j.1] x ∈ Metric.ball (T^[j.1] w.1) δ := by
          rw [Metric.mem_ball, dist_comm]
          exact (hdj.trans_lt hdist).trans hr₀_lt_δ
        exact hA_ball (T^[j.1] w.1) hball_mem
      exact Set.mem_iUnion₂.mpr ⟨B z w,
        Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩, hx_mem_B⟩
    have hB_bound : ∀ (z : UnitAddCircle) (w : {w : UnitAddCircle // T^[m] w = z})
        {y : UnitAddCircle}, y ∈ B z w →
        birkhoffSum T f (m + 1) y ≤ birkhoffSum T f m w.1 + Mf := by
      intro z w y hyB
      let xseq : ℕ → UnitAddCircle := fun k ↦
        if k ≤ m then T^[m - k] w.1 else (branchInv V 0)^[k - m] w.1
      have hxseq_0 : xseq 0 = z := by simp [xseq, w.2]
      have hxseq_m : xseq m = w.1 := by simp [xseq]
      have hxseq_pre : ∀ k : ℕ, T (xseq (k + 1)) = xseq k := fun k ↦ by
        by_cases hk : k + 1 ≤ m
        · simp only [xseq, hk, (by omega : k ≤ m), ↓reduceIte,
            show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
        · by_cases hk0 : k ≤ m
          · obtain rfl : k = m := by omega
            simp only [xseq, Nat.not_succ_le_self, ↓reduceIte, le_refl, Nat.sub_self,
              Function.iterate_zero, id_eq, Nat.add_sub_cancel_left, Function.iterate_one]
            exact (congrFun hTeq (branchInv V 0 w.1)).trans (circleMapOfCoeff_branchInv hV 0 w.1)
          · simp only [xseq, hk, hk0, ↓reduceIte,
              show k + 1 - m = (k - m) + 1 by omega, Function.iterate_succ_apply']
            exact (congrFun hTeq _).trans (circleMapOfCoeff_branchInv hV 0 _)
      have hy_dist_j : ∀ j : Fin (m + 1), dist (T^[j.1] w.1) (T^[j.1] y) ≤ ε₀ := by
        intro j
        have hyA : T^[j.1] y ∈ A_of (T^[j.1] w.1) := (Set.mem_iInter.mp hyB) j
        have hwA : T^[j.1] w.1 ∈ A_of (T^[j.1] w.1) :=
          hA_ball _ (Metric.mem_ball_self hδ_pos)
        exact (dist_le_diam_of_mem_circle hwA hyA).trans (hdiam _ (hA_mem _))
      have hdist_0 : dist (xseq 0) (T^[m] y) < ϱ₁ := by
        rw [hxseq_0, ← w.2]
        exact (hy_dist_j ⟨m, Nat.lt_succ_self m⟩).trans_lt hε₀_lt_ϱ₁
      obtain ⟨_, _, hex, _⟩ := isTCompatibleWith_iff.mp hcompat
      obtain ⟨y', ⟨hy'0, hy'_pre, hy'_dist, hy'_sum⟩, _⟩ := hex xseq (T^[m] y) hxseq_pre hdist_0
      have hy'_eq : ∀ k : ℕ, k ≤ m → y' k = T^[m - k] y := by
        intro k
        induction k with
        | zero => intro _; simpa using hy'0
        | succ k ih =>
          intro hk
          have hTeq' : T (y' (k + 1)) = T (T^[m - (k + 1)] y) := by
            rw [hy'_pre k, ih (by omega), ← Function.iterate_succ_apply' T (m - (k + 1)) y,
              show (m - (k + 1)).succ = m - k by omega]
          have hd1 : dist (xseq (k + 1)) (y' (k + 1)) < ϱ₀ / 2 :=
            (hy'_dist (k + 1) (Nat.succ_pos k)).2.trans_le hϱ₁_le
          have hd2 : dist (xseq (k + 1)) (T^[m - (k + 1)] y) < ϱ₀ / 2 := by
            have hk1 : k + 1 ≤ m := hk
            simp only [xseq, hk1, ↓reduceIte]
            exact (hy_dist_j ⟨m - (k + 1), by omega⟩).trans_lt
              (hε₀_lt_ϱ₁.trans_le hϱ₁_le)
          have htri : dist (y' (k + 1)) (T^[m - (k + 1)] y) < ϱ₀ := by
            have := dist_triangle (y' (k + 1)) (xseq (k + 1)) (T^[m - (k + 1)] y)
            rw [dist_comm (y' (k + 1)) (xseq (k + 1))] at this
            linarith
          by_contra hne
          linarith [hsep _ _ hTeq' hne]
      have hvar := (isTCompatibleWith_variation_bound hcompat hω hΩ hf
        (fun k _ ↦ hxseq_pre k) (fun k _ ↦ hy'_pre k)
        (fun hm_pos ↦ hy'0 ▸ hy'_sum m hm_pos)).1
      rw [hxseq_m, hy'_eq m le_rfl, Nat.sub_self, Function.iterate_zero, id_eq] at hvar
      have hΩ_le : Ω (dist (xseq 0) (y' 0)) ≤ Ω (1 / 2) :=
        hΩ.monotoneOn dist_nonneg (by norm_num) (Dynamics.dist_le_half_unitAddCircle _ _)
      have hS_le : birkhoffSum T f m y ≤
          birkhoffSum T f m w.1 + (modulusSeminorm ω f / C₁) * Ω (1 / 2) := by
        have h1 : birkhoffSum T f m y - birkhoffSum T f m w.1 ≤
            |birkhoffSum T f m w.1 - birkhoffSum T f m y| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : (modulusSeminorm ω f / C₁) * (Ω (dist (xseq 0) (y' 0)) - Ω (dist w.1 y)) ≤
            (modulusSeminorm ω f / C₁) * Ω (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (modulusSeminorm_nonneg hω f) hC₁_pos.le)
          linarith [hΩ.nonneg (dist_nonneg (x := w.1) (y := y))]
        linarith
      rw [birkhoffSum_succ_apply]
      have hf_le : f (T^[m] y) ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm _)
      dsimp [Mf]; linarith
    let g_E : Set UnitAddCircle → ℝ := fun E ↦
      if E.Nonempty then Real.exp (sSup (birkhoffSum T f (m + 1) '' E)) else 0
    have hsum_B : ∑ E ∈ ℬ, g_E E ≤ C_const * χ ^ m := by
      have hg_nn : ∀ E, 0 ≤ g_E E := fun E ↦ by dsimp [g_E]; split_ifs <;> positivity
      calc
        ∑ E ∈ ℬ, g_E E
          ≤ ∑ z ∈ Z, ∑ E ∈ Finset.univ.image (fun w : {w : UnitAddCircle // T^[m] w = z} ↦
              B z w), g_E E := sum_biUnion_le_of_nonneg Z _ g_E hg_nn
        _ ≤ ∑ z ∈ Z, ∑ w : {w : UnitAddCircle // T^[m] w = z}, g_E (B z w) :=
            Finset.sum_le_sum fun z _ ↦ sum_image_le_of_nonneg Finset.univ (B z) g_E hg_nn
        _ ≤ ∑ z ∈ Z, ∑ w : {w : UnitAddCircle // T^[m] w = z},
              Real.exp Mf * (Real.exp (birkhoffSum T f m w.1) *
                (1 : C(UnitAddCircle, ℝ)) w.1) := by
            refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
            dsimp [g_E]; split_ifs with hneB
            · rw [mul_one, ← Real.exp_add, add_comm Mf]
              refine Real.exp_le_exp.mpr (csSup_le (hneB.image _) ?_)
              rintro _ ⟨y, hy, rfl⟩
              exact hB_bound z w hy
            · positivity
        _ = Real.exp Mf * ∑ z ∈ Z, ((transferOp hT f)^[m] 1) z := by
            simp_rw [← Finset.mul_sum, ← transferOp_iterate_apply_eq_subtype_sum hT f 1 m]
        _ ≤ Real.exp Mf * ∑ _z ∈ Z, (M₁ * χ ^ m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hiter1_le m z)
              (Real.exp_pos _).le
        _ = C_const * χ ^ m := by simp [C_const]; ring
    have hcsInf : openCoverPartitionSum T f 𝒜 (m + 1) ≤ ∑ E ∈ ℬ, g_E E := by
      rw [openCoverPartitionSum_def]
      refine csInf_le ⟨0, ?_⟩ ?_
      · rintro _ ⟨_, _, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · exact ⟨ℬ, hℬ_sub, hℬ_cov, rfl⟩
    exact hcsInf.trans hsum_B
  have hdiam_ϱ : ∀ A ∈ 𝒜, Metric.diam A < ϱ₀ := fun A hA ↦ (hdiam A hA).trans_lt hε₀_lt_ϱ₀
  let u : ℕ → ℝ := fun n ↦ Real.log (openCoverPartitionSum T f 𝒜 n) / (n : ℝ)
  let v : ℕ → ℝ := fun n ↦ Real.log C_const / (n : ℝ) + ((n - 1 : ℕ) : ℝ) / (n : ℝ) * Real.log χ
  have hu_lo : ∀ n : ℕ, 1 ≤ n → Real.log χ ≤ u n := fun n hn ↦ by
    have hpow := pow_le_openCoverPartitionSum_of_diam_lt hT hsep hχ_pos hν_eig h𝒜 hdiam_ϱ hn
    have hlog : (n : ℝ) * Real.log χ ≤ Real.log (openCoverPartitionSum T f 𝒜 n) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hχ_pos n) hpow
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  have hu_hi : ∀ n : ℕ, 1 ≤ n → u n ≤ v n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hpos : 0 < openCoverPartitionSum T f 𝒜 (m + 1) :=
      (pow_pos hχ_pos (m + 1)).trans_le
        (pow_le_openCoverPartitionSum_of_diam_lt hT hsep hχ_pos hν_eig h𝒜 hdiam_ϱ hn)
    have hlog : Real.log (openCoverPartitionSum T f 𝒜 (m + 1)) ≤
        Real.log C_const + (m : ℝ) * Real.log χ := by
      calc
        Real.log (openCoverPartitionSum T f 𝒜 (m + 1))
          ≤ Real.log (C_const * χ ^ m) :=
            Real.log_le_log hpos (hpart_le m)
        _ = Real.log C_const + (m : ℝ) * Real.log χ := by
            rw [Real.log_mul hC_pos.ne' (pow_pos hχ_pos m).ne', Real.log_pow]
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
    dsimp [u, v]
    calc
      Real.log (openCoverPartitionSum T f 𝒜 (m + 1)) / ((m + 1 : ℕ) : ℝ)
        ≤ (Real.log C_const + (m : ℝ) * Real.log χ) / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log C_const / ((m + 1 : ℕ) : ℝ) +
          (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.log χ := by ring
  have hv_tend : Tendsto v atTop (𝓝 (Real.log χ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log C_const / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      dsimp only
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn0]
    simpa [v] using h1.add (h2.mul tendsto_const_nhds)
  have hu_tend : Tendsto u atTop (𝓝 (Real.log χ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv_tend
      (eventually_atTop.mpr ⟨1, hu_lo⟩) (eventually_atTop.mpr ⟨1, hu_hi⟩)
  rw [openCoverPressureForCover_def, (EReal.tendsto_coe.mpr hu_tend).liminf_eq]

/-! ### Eigenvalue Bound at Zero and Variational Characterization -/

/-- Strict potential inequality at the indifferent fixed point from the eigenfunction equation. -/
theorem potential_zero_lt_log_chi {T : UnitAddCircle → UnitAddCircle}
    {f h : C(UnitAddCircle, ℝ)} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_eig : transferOp hT f h = χ • h) :
    f 0 < Real.log χ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  have h0 := congrArg (fun g : C(UnitAddCircle, ℝ) ↦ g 0) hh_eig
  rw [transferOp_apply, transferOpFun_eq_sum hV] at h0
  have hge := branchCount_ge_two hV
  let i0 : Fin (branchCount V) := ⟨0, by omega⟩
  let i1 : Fin (branchCount V) := ⟨1, by omega⟩
  have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨fun e ↦ by have := congrArg Fin.val e; simp [i1, i0] at this,
      Finset.mem_univ _⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin (branchCount V) ↦ Real.exp (f (branchInv V i.1 0)) * h (branchInv V i.1 0))
    (Finset.mem_univ i0)
  have hbr0 : branchInv V i0.1 0 = 0 := by
    rw [branchInv_def, circleRep_zero, zero_add]
    dsimp only [i0]
    rw [Nat.cast_zero, ← liftOfCoeff_zero V, invLiftOfCoeff_liftOfCoeff hV 0]
    rfl
  have htail_pos : 0 < ∑ i ∈ Finset.univ.erase i0,
      Real.exp (f (branchInv V i.1 0)) * h (branchInv V i.1 0) :=
    Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hh_pos _).le)
      ⟨i1, hi1_mem, mul_pos (Real.exp_pos _) (hh_pos _)⟩
  have hlt_mul : Real.exp (f 0) * h 0 < χ * h 0 := by
    change _ = χ * h 0 at h0
    rw [hbr0] at hsplit
    linarith
  have hexp_lt : Real.exp (f 0) < χ := lt_of_mul_lt_mul_right hlt_mul (hh_pos 0).le
  exact (Real.lt_log_iff_exp_lt hχ_pos).mpr hexp_lt

private noncomputable def eigenWeight (T : UnitAddCircle → UnitAddCircle)
    (f h : C(UnitAddCircle, ℝ)) (χ : ℝ) (y : UnitAddCircle) : ℝ :=
  χ⁻¹ * (h y / h (T y)) * Real.exp (f y)

private lemma continuous_eigenWeight {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) (χ : ℝ) :
    Continuous (eigenWeight T f h χ) :=
  (continuous_const.mul (h.continuous.div (h.continuous.comp (continuous_inFamilyF hT))
    fun _ ↦ (hh_pos _).ne')).mul (Real.continuous_exp.comp f.continuous)

private lemma eigenWeight_pos {T : UnitAddCircle → UnitAddCircle} {f h : C(UnitAddCircle, ℝ)}
    {χ : ℝ} (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x) (y : UnitAddCircle) :
    0 < eigenWeight T f h χ y :=
  mul_pos (mul_pos (inv_pos.mpr hχ_pos) (div_pos (hh_pos y) (hh_pos (T y)))) (Real.exp_pos _)

private lemma sum_branchWeight_eigenWeight_eq_one {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hT : InFamilyF (circleMapOfCoeff V))
    {f h : C(UnitAddCircle, ℝ)} {χ : ℝ} (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_eig : transferOp hT f h = χ • h) (x : UnitAddCircle) :
    ∑ i : Fin (branchCount V), Dynamics.branchWeightOf (fun _ ↦ Set.univ)
      (fun i ↦ branchInv V i.1) (eigenWeight (circleMapOfCoeff V) f h χ) i x = 1 := by
  have hx0 := congrArg (fun g : C(UnitAddCircle, ℝ) ↦ g x) hh_eig
  rw [transferOp_apply, transferOpFun_eq_sum hV] at hx0
  change ∑ i : Fin (branchCount V),
      Real.exp (f (branchInv V i.1 x)) * h (branchInv V i.1 x) = χ * h x at hx0
  calc
    ∑ i : Fin (branchCount V), Dynamics.branchWeightOf (fun _ ↦ Set.univ)
        (fun i ↦ branchInv V i.1) (eigenWeight (circleMapOfCoeff V) f h χ) i x
      = ∑ i : Fin (branchCount V),
          (χ * h x)⁻¹ * (Real.exp (f (branchInv V i.1 x)) * h (branchInv V i.1 x)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Dynamics.branchWeightOf_of_mem (D := fun _ ↦ Set.univ) (Set.mem_univ x)]
        dsimp only [eigenWeight]
        rw [circleMapOfCoeff_branchInv hV i.1 x]
        have hχ := hχ_pos.ne'; have hhx := (hh_pos x).ne'
        field_simp [hχ, hhx]
    _ = (χ * h x)⁻¹ * (χ * h x) := by rw [← Finset.mul_sum, hx0]
    _ = 1 := inv_mul_cancel₀ (mul_pos hχ_pos (hh_pos x)).ne'

private lemma integral_log_eigenWeight {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) {f h : C(UnitAddCircle, ℝ)} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (hmp : MeasurePreserving T m m) :
    ∫ y, Real.log (eigenWeight T f h χ y) ∂m = ∫ y, f y ∂m - Real.log χ := by
  have hT_cont := continuous_inFamilyF hT
  have hlog_eq : (fun y ↦ Real.log (eigenWeight T f h χ y)) =
      fun y ↦ (f y - Real.log χ) + (Real.log (h y) - Real.log (h (T y))) := funext fun y ↦ by
    dsimp only [eigenWeight]
    rw [Real.log_mul (mul_pos (inv_pos.mpr hχ_pos) (div_pos (hh_pos y) (hh_pos _))).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (inv_pos.mpr hχ_pos).ne' (div_pos (hh_pos y) (hh_pos _)).ne',
      Real.log_inv, Real.log_div (hh_pos y).ne' (hh_pos _).ne', Real.log_exp]
    ring
  have hf_int : Integrable (fun y ↦ f y - Real.log χ) m :=
    (f.continuous.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlogh_cont : Continuous (fun y ↦ Real.log (h y)) :=
    h.continuous.log fun y ↦ (hh_pos y).ne'
  have hlogh_int : Integrable (fun y ↦ Real.log (h y)) m :=
    hlogh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hloghT_int : Integrable (fun y ↦ Real.log (h (T y))) m :=
    (hlogh_cont.comp hT_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv_int : ∫ y, Real.log (h (T y)) ∂m = ∫ y, Real.log (h y) ∂m := by
    have hm := MeasureTheory.integral_map_of_stronglyMeasurable (μ := m)
      hmp.measurable hlogh_cont.stronglyMeasurable
    rw [hmp.map_eq] at hm
    exact hm.symm
  have hdiff_int : Integrable (fun y ↦ Real.log (h y) - Real.log (h (T y))) m :=
    hlogh_int.sub hloghT_int
  have hdiff0 : ∫ y, (Real.log (h y) - Real.log (h (T y))) ∂m = 0 := by
    rw [integral_sub hlogh_int hloghT_int, hinv_int, sub_self]
  have hsub : ∫ y, (f y - Real.log χ) ∂m = ∫ y, f y ∂m - Real.log χ := by
    rw [integral_sub (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp
  rw [hlog_eq, integral_add hf_int hdiff_int, hdiff0, add_zero, hsub]

/-- Variational free-energy upper bound for every `T`-invariant Borel probability measure. -/
theorem freeEnergy_le_log_chi {T : UnitAddCircle → UnitAddCircle}
    {f h : C(UnitAddCircle, ℝ)} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_eig : transferOp hT f h = χ • h)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (hmp : MeasurePreserving T m m) :
    circleMeasureFreeEnergy T f m ≤ Real.log χ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  let g := eigenWeight (circleMapOfCoeff V) f h χ
  have hg_cont : Continuous g := continuous_eigenWeight hT f h hh_pos χ
  have hg_pos : ∀ y, 0 < g y := eigenWeight_pos hχ_pos hh_pos
  have hlog_int : Integrable (fun y ↦ Real.log (g y)) m :=
    (hg_cont.log fun y ↦ (hg_pos y).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos hmp
    (isGeneratingPartition_branchPartition hV m) (hasMeasurableInverseBranches_branchPartition hV)
    hg_cont.measurable hg_pos hlog_int
    (Eventually.of_forall (sum_branchWeight_eigenWeight_eq_one hV hT hχ_pos hh_pos hh_eig))
  rw [integral_log_eigenWeight hT hχ_pos hh_pos hmp] at hle
  rw [circleMeasureFreeEnergy_def]
  linarith

/-- Free energy of the equilibrium candidate measure $\mu = h \nu$ equals $\log \chi$. -/
theorem freeEnergy_eigenEquilibriumMeasure {T : UnitAddCircle → UnitAddCircle}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    circleMeasureFreeEnergy T f (eigenEquilibriumMeasure ν h) = Real.log χ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  obtain ⟨hprob, hmp, _, _, hJ⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  obtain ⟨_, hrokhlin⟩ := theorem_rokhlin_formula hV hmp hJ
  let μ := eigenEquilibriumMeasure ν h
  have hT_cont := continuous_circleMapOfCoeff hV
  have hlog_eq : (fun y ↦ Real.log (χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y))) =
      fun y ↦ (Real.log χ - f y) +
        (Real.log (h (circleMapOfCoeff V y)) - Real.log (h y)) := funext fun y ↦ by
    rw [Real.log_mul (mul_pos hχ_pos (div_pos (hh_pos _) (hh_pos y))).ne' (Real.exp_pos _).ne',
      Real.log_mul hχ_pos.ne' (div_pos (hh_pos _) (hh_pos y)).ne',
      Real.log_div (hh_pos _).ne' (hh_pos y).ne', Real.log_exp]
    ring
  have hlogh_cont : Continuous (fun y ↦ Real.log (h y)) :=
    h.continuous.log fun y ↦ (hh_pos y).ne'
  have hlogh_int : Integrable (fun y ↦ Real.log (h y)) μ :=
    hlogh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hloghT_int : Integrable (fun y ↦ Real.log (h (circleMapOfCoeff V y))) μ :=
    (hlogh_cont.comp hT_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv_int : ∫ y, Real.log (h (circleMapOfCoeff V y)) ∂μ =
      ∫ y, Real.log (h y) ∂μ := by
    have hm := MeasureTheory.integral_map_of_stronglyMeasurable (μ := μ)
      hmp.measurable hlogh_cont.stronglyMeasurable
    rw [hmp.map_eq] at hm
    exact hm.symm
  have hcf_int : Integrable (fun y ↦ Real.log χ - f y) μ :=
    (continuous_const.sub f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_int : Integrable (fun y ↦ Real.log (h (circleMapOfCoeff V y)) - Real.log (h y)) μ :=
    hloghT_int.sub hlogh_int
  have hdiff0 : ∫ y, (Real.log (h (circleMapOfCoeff V y)) - Real.log (h y)) ∂μ = 0 := by
    rw [integral_sub hloghT_int hlogh_int, hinv_int, sub_self]
  have hsub : ∫ y, (Real.log χ - f y) ∂μ = Real.log χ - ∫ y, f y ∂μ := by
    rw [integral_sub (integrable_const _) (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp
  have hint_tot : ∫ y, Real.log (χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y)) ∂μ =
      Real.log χ - ∫ y, f y ∂μ := by
    rw [hlog_eq, integral_add hcf_int hdiff_int, hdiff0, add_zero, hsub]
  rw [circleMeasureFreeEnergy_def, hrokhlin]
  change (∫ y, Real.log (χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y)) ∂μ) +
    ∫ x, f x ∂μ = Real.log χ
  rw [hint_tot]
  ring

/-- The variational topological pressure equals $\log \chi$. -/
theorem variationalPressure_eq_log_chi {T : UnitAddCircle → UnitAddCircle}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    variationalPressure T f = Real.log χ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  obtain ⟨hprob, hmp, _, _, _⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  have hmem : Real.log χ ∈ {r : ℝ | ∃ m : Measure UnitAddCircle,
      IsProbabilityMeasure m ∧ MeasurePreserving (circleMapOfCoeff V) m m ∧
      r = circleMeasureFreeEnergy (circleMapOfCoeff V) f m} :=
    ⟨eigenEquilibriumMeasure ν h, hprob, hmp,
      (freeEnergy_eigenEquilibriumMeasure hT hχ_pos hh_pos hh_int hν_eig hh_eig).symm⟩
  have hbdd : BddAbove {r : ℝ | ∃ m : Measure UnitAddCircle,
      IsProbabilityMeasure m ∧ MeasurePreserving (circleMapOfCoeff V) m m ∧
      r = circleMeasureFreeEnergy (circleMapOfCoeff V) f m} := by
    refine ⟨Real.log χ, ?_⟩
    rintro r ⟨m, hm_prob, hm_mp, rfl⟩
    exact freeEnergy_le_log_chi hT hχ_pos hh_pos hh_eig hm_mp
  rw [variationalPressure_def]
  exact le_antisymm (csSup_le ⟨Real.log χ, hmem⟩ fun r hr ↦ by
      rcases hr with ⟨m, hm_prob, hm_mp, rfl⟩
      exact freeEnergy_le_log_chi hT hχ_pos hh_pos hh_eig hm_mp)
    (le_csSup hbdd hmem)

/-- Any `T`-invariant Borel probability measure attaining free energy $\log \chi$ coincides with
the equilibrium measure $\mu = h \nu$. -/
theorem eq_eigenEquilibriumMeasure_of_freeEnergy_eq_log_chi
    {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (hmp : MeasurePreserving T m m)
    (hm_eq : circleMeasureFreeEnergy T f m = Real.log χ) :
    m = eigenEquilibriumMeasure ν h := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  let g := eigenWeight (circleMapOfCoeff V) f h χ
  have hg_cont : Continuous g := continuous_eigenWeight hT f h hh_pos χ
  have hg_pos : ∀ y, 0 < g y := eigenWeight_pos hχ_pos hh_pos
  have hlog_int : Integrable (fun y ↦ Real.log (g y)) m :=
    (hg_cont.log fun y ↦ (hg_pos y).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : (MeasureTheory.kolmogorovSinaiEntropy (circleMapOfCoeff V) m).toReal +
      ∫ y, Real.log (g y) ∂m = 0 := by
    rw [integral_log_eigenWeight hT hχ_pos hh_pos hmp]
    rw [circleMeasureFreeEnergy_def] at hm_eq
    linarith
  have hq_ae := (Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff hmp
    (isGeneratingPartition_branchPartition hV m) (hasMeasurableInverseBranches_branchPartition hV)
    hg_cont.measurable hg_pos hlog_int
    (Eventually.of_forall (sum_branchWeight_eigenWeight_eq_one hV hT hχ_pos hh_pos hh_eig))).mp
    hzero
  have hP := isMeasurablePartition_branchPartition hV
  have hbr := hasMeasurableInverseBranches_branchPartition hV
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin (branchCount V))), branchPartition V i) =
      Set.univ := by
    simpa using hP.iUnion_eq_univ
  obtain ⟨_, _, _, _, _⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  have hprob_μ : IsProbabilityMeasure (eigenEquilibriumMeasure ν h) :=
    isProbabilityMeasure_eigenEquilibriumMeasure (fun x ↦ (hh_pos x).le) hh_int
  have hstep1 : ∀ ψ : C(UnitAddCircle, ℝ),
      ∫ x, ψ x ∂m = ∫ x, (h x)⁻¹ * (χ⁻¹ * transferOp hT f (h * ψ) x) ∂m := fun ψ ↦ by
    have hψ_int : Integrable (fun y ↦ ψ y) m :=
      ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hq_eq (i : Fin (branchCount V)) :
        ∫ y in branchPartition V i, ψ y ∂m =
          ∫ x, g (branchInv V i.1 x) * ψ (branchInv V i.1 x) ∂m := by
      have hleft : ∫ y in branchPartition V i, ψ y ∂m =
          ∫ y in branchPartition V i, ψ (branchInv V i.1 (circleMapOfCoeff V y)) ∂m :=
        setIntegral_congr_fun (hP.measurableSet i) fun y hy ↦ by rw [hbr.left_inv i hy]
      rw [hleft, ← Dynamics.integral_branchCondProbOf_mul hmp i
        (f := fun x ↦ ψ (branchInv V i.1 x))
        (ψ.continuous.measurable.comp (measurable_branchInv hV i.1))]
      refine integral_congr_ae ((hq_ae i).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Dynamics.branchWeightOf_of_mem (D := fun _ ↦ Set.univ) (Set.mem_univ x)]
    obtain ⟨x_max, _, hx_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
    have hgψ_int (i : Fin (branchCount V)) :
        Integrable (fun x ↦ g (branchInv V i.1 x) * ψ (branchInv V i.1 x)) m :=
      Integrable.of_bound
        ((hg_cont.measurable.comp (measurable_branchInv hV i.1)).mul
          (ψ.continuous.measurable.comp (measurable_branchInv hV i.1))).aestronglyMeasurable
        (g x_max * ‖ψ‖) <| Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos _)]
          exact mul_le_mul (hx_max (Set.mem_univ _)) (ψ.norm_coe_le_norm _) (abs_nonneg _)
            (hg_pos x_max).le
    have hsum_pt : ∀ x : UnitAddCircle,
        (∑ i : Fin (branchCount V), g (branchInv V i.1 x) * ψ (branchInv V i.1 x)) =
          (h x)⁻¹ * (χ⁻¹ * transferOp hT f (h * ψ) x) := fun x ↦ by
      rw [transferOp_apply, transferOpFun_eq_sum hV, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g, eigenWeight, ContinuousMap.mul_apply]
      rw [circleMapOfCoeff_branchInv hV i.1 x]
      have hχ := hχ_pos.ne'; have hhx := (hh_pos x).ne'
      field_simp [hχ, hhx]
    calc
      ∫ x, ψ x ∂m
        = ∑ i : Fin (branchCount V), ∫ y in branchPartition V i, ψ y ∂m := by
          rw [← setIntegral_univ, ← hcov]
          exact integral_biUnion_finset Finset.univ (fun i _ ↦ hP.measurableSet i)
            (fun _ _ _ _ hne ↦ hP.pairwise_disjoint hne) (fun _ _ ↦ hψ_int.integrableOn)
      _ = ∑ i : Fin (branchCount V),
            ∫ x, g (branchInv V i.1 x) * ψ (branchInv V i.1 x) ∂m :=
          Finset.sum_congr rfl fun i _ ↦ hq_eq i
      _ = ∫ x, (∑ i : Fin (branchCount V),
            g (branchInv V i.1 x) * ψ (branchInv V i.1 x)) ∂m :=
          (integral_finsetSum Finset.univ fun i _ ↦ hgψ_int i).symm
      _ = ∫ x, (h x)⁻¹ * (χ⁻¹ * transferOp hT f (h * ψ) x) ∂m :=
          integral_congr_ae (Eventually.of_forall fun x ↦ hsum_pt x)
  have hstep_n : ∀ (n : ℕ) (ψ : C(UnitAddCircle, ℝ)),
      ∫ x, ψ x ∂m = ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * ψ) x)) ∂m := by
    intro n
    induction n with
    | zero =>
      intro ψ
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [(hh_pos x).ne']
    | succ n ih =>
      intro ψ
      let ψ' : C(UnitAddCircle, ℝ) :=
        ⟨fun x ↦ (h x)⁻¹ * (χ⁻¹ * transferOp hT f (h * ψ) x),
          (h.continuous.inv₀ fun x ↦ (hh_pos x).ne').mul
            (continuous_const.mul (transferOp hT f (h * ψ)).continuous)⟩
      have hhψ' : h * ψ' = χ⁻¹ • transferOp hT f (h * ψ) := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, ψ']
        field_simp [(hh_pos x).ne']
      have hiter_smul : ∀ (k : ℕ) (c : ℝ) (φ₀ : C(UnitAddCircle, ℝ)),
          (transferOp hT f)^[k] (c • φ₀) = c • (transferOp hT f)^[k] φ₀ := by
        intro k c φ₀
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, map_smul]
      calc
        ∫ x, ψ x ∂m = ∫ x, ψ' x ∂m := hstep1 ψ
        _ = ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * ψ') x)) ∂m := ih ψ'
        _ = ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ (n + 1) * ((transferOp hT f)^[n + 1] (h * ψ) x)) ∂m := by
            rw [hhψ', hiter_smul]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [ContinuousMap.smul_apply, smul_eq_mul]
            rw [← Function.iterate_succ_apply (transferOp hT f) n (h * ψ), pow_succ]
            ring
  have hint_eq : ∀ φ : C(UnitAddCircle, ℝ),
      ∫ x, φ x ∂m = ∫ x, φ x ∂(eigenEquilibriumMeasure ν h) := by
    intro φ
    have htend := proposition_convergence_of_iterates hT hω hΩ hcomp hf hχ_pos hh_pos hh_int
      hν_eig hh_eig (h * φ)
    obtain ⟨⟨M_u, hM_u⟩, _⟩ :=
      equicontinuous_and_bounded_normalized_iterates hT hω hΩ hcomp hf hχ_pos hh_pos hh_eig
        (h * φ)
    obtain ⟨x_min, _, hx_min⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
    have hhmin_pos : 0 < h x_min := hh_pos x_min
    let μ := eigenEquilibriumMeasure ν h
    let I : ℝ := ∫ x, φ x ∂μ
    have hI_eq : ∫ x, (h * φ) x ∂(ν : Measure UnitAddCircle) = I := by
      dsimp [I]
      rw [integral_eigenEquilibriumMeasure ν (fun x ↦ (hh_pos x).le)]
    have hpt_tend : ∀ x : UnitAddCircle, Tendsto
        (fun n : ℕ ↦ (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * φ) x)))
        atTop (𝓝 I) := fun x ↦ by
      have heval : Continuous (fun ψ : C(UnitAddCircle, ℝ) ↦ ψ x) :=
        Metric.continuous_iff.mpr fun ψ₁ ε hε ↦ ⟨ε, hε, fun {ψ₂} hψ ↦ by
          rw [Real.dist_eq]
          exact ((ψ₂ - ψ₁).norm_coe_le_norm x).trans_lt (by rwa [← dist_eq_norm])⟩
      have ht_x := (heval.tendsto _).comp htend
      have hlim_x := ht_x.const_mul (h x)⁻¹
      have htarget : (h x)⁻¹ * (((∫ y, (h * φ) y ∂(ν : Measure UnitAddCircle)) • h) x) = I := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [hI_eq]
        field_simp [(hh_pos x).ne']
      rw [htarget] at hlim_x
      exact hlim_x
    have hbound : ∀ n : ℕ, ∀ x : UnitAddCircle,
        ‖(h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * φ) x))‖ ≤ (h x_min)⁻¹ * M_u :=
      fun n x ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hh_pos x))]
        exact mul_le_mul ((inv_le_inv₀ (hh_pos x) hhmin_pos).mpr (hx_min (Set.mem_univ x)))
          (hM_u n x) (abs_nonneg _) (inv_nonneg.mpr hhmin_pos.le)
    have hdom : Tendsto
        (fun n : ℕ ↦ ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * φ) x)) ∂m)
        atTop (𝓝 (∫ _x, I ∂m)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (h x_min)⁻¹ * M_u)
        (fun n ↦ ((h.continuous.inv₀ fun x ↦ (hh_pos x).ne').mul
          (continuous_const.mul ((transferOp hT f)^[n] (h * φ)).continuous)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall (hbound n))
        (Eventually.of_forall hpt_tend)
    have hconst_fn :
        (fun n : ℕ ↦ ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * φ) x)) ∂m) =
          fun _ ↦ ∫ x, φ x ∂m := funext fun n ↦ (hstep_n n φ).symm
    have hconst : Tendsto
        (fun n : ℕ ↦ ∫ x, (h x)⁻¹ * ((χ⁻¹) ^ n * ((transferOp hT f)^[n] (h * φ) x)) ∂m)
        atTop (𝓝 (∫ x, φ x ∂m)) := by
      rw [hconst_fn]
      exact tendsto_const_nhds
    have hI_int : ∫ _x, I ∂m = I := by simp
    rw [hI_int] at hdom
    exact tendsto_nhds_unique hconst hdom
  exact Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ hint_eq ψ.toContinuousMap

/-- The measure $\mu = h \nu$ is the unique equilibrium measure associated with $f$, attaining
both the variational pressure and the open-cover topological pressure $\log \chi$. -/
theorem proposition_equilibrium_state {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    let μ := eigenEquilibriumMeasure ν h
    circleMeasureFreeEnergy T f μ = Real.log χ ∧
      Real.log χ = variationalPressure T f ∧
      ((Real.log χ : ℝ) : EReal) = openCoverPressure T f ∧
      ∀ m : Measure UnitAddCircle, IsProbabilityMeasure m → MeasurePreserving T m m →
        m ≠ μ → circleMeasureFreeEnergy T f m < variationalPressure T f := by
  have hfree := freeEnergy_eigenEquilibriumMeasure hT hχ_pos hh_pos hh_int hν_eig hh_eig
  have hvar := variationalPressure_eq_log_chi hT hχ_pos hh_pos hh_int hν_eig hh_eig
  have hcov := openCoverPressure_eq_log_chi hT hω hΩ hcomp hf hχ_pos hh_pos hh_int hν_eig hh_eig
  refine ⟨hfree, hvar.symm, hcov.symm, fun m _ hmp hne ↦ ?_⟩
  rw [hvar]
  refine lt_of_le_of_ne (freeEnergy_le_log_chi hT hχ_pos hh_pos hh_eig hmp) fun heq ↦ hne ?_
  exact eq_eigenEquilibriumMeasure_of_freeEnergy_eq_log_chi hT hω hΩ hcomp hf hχ_pos hh_pos hh_int
    hν_eig hh_eig hmp heq

end Papers.arxiv_2111_12882
