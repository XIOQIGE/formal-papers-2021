module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TraceMethod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Graph Matrix Norm Bounds (`cor:epsilon-norm-bound`, `cor:frobenius-norm-trick`)

Formalization of Section 6.8 (`cor:epsilon-norm-bound`, `psdness.tex:1483-1504`) and the
Frobenius norm corollary (`cor:frobenius-norm-trick`, `psdness.tex:1894-1905`) of
`arXiv:2111.09250`:

- `AugShape.activeLinSet`: linearization family `S ⊆ α.edgeSupport` for arbitrary augmented
  shapes (including improper shapes, missing edges, and quasi-missing edge indicators).
- `epsilon_norm_bound` (`cor:epsilon-norm-bound`, `psdness.tex:1483-1489`): high-probability
  spectral norm bound for arbitrary set-indexed graph matrices `α.subGraphMatrix n d p ω`,
  combining `matOpNorm_subGraphMatrix_le_ordered`, `quasiIndicator_multiset_convex_comb`,
  `pBiasedCharMultiset_eq_sum_linearizations`, `convex_comb_opNorm_pow_expect_le`,
  `trace_power_ordered_bound`, and `bernoulliAverage_markov_lt`.
- `proper_epsilon_norm_bound` (`cor:epsilon-norm-bound` special case, `psdness.tex:1490-1492`):
  specialized form for proper shapes with `α.E` disjoint from `α.F_miss` and `α.Q_quasi`.
- `cor_frobenius_norm_trick` (`cor:frobenius-norm-trick`, `psdness.tex:1894-1905`): expected
  Frobenius-norm decay bound for permissible proper shapes with `|E(α)| - |V(α)| ≥ C D_SoS`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Active linearization family and general `cor:epsilon-norm-bound` -/

/-- Set of active simple-edge linearizations `S ⊆ α.edgeSupport` of an augmented shape `α`:
every omitted edge `e ∈ α.edgeSupport \ S` either has multiplicity `≥ 2` in `α.E`, or belongs to
`α.F_miss`, or belongs to some quasi-missing edge set `T ∈ α.Q_quasi`. -/
@[expose]
noncomputable def AugShape.activeLinSet (α : AugShape) :
    Finset (Finset (NonDiagEdge α.v)) := by
  classical
  exact α.edgeSupport.powerset.filter fun S ↦
    ∀ e ∈ α.edgeSupport \ S,
      2 ≤ α.E.count e ∨ e ∈ α.F_miss ∨ ∃ T ∈ α.Q_quasi, e ∈ T

/-- Filter characterization of `AugShape.activeLinSet`. -/
theorem AugShape.mem_activeLinSet (α : AugShape) (S : Finset (NonDiagEdge α.v)) :
    S ∈ α.activeLinSet ↔ S ⊆ α.edgeSupport ∧
      ∀ e ∈ α.edgeSupport \ S,
        2 ≤ α.E.count e ∨ e ∈ α.F_miss ∨ ∃ T ∈ α.Q_quasi, e ∈ T := by
  classical
  simp [AugShape.activeLinSet]

/-- `α.edgeSupport` always belongs to `α.activeLinSet`. -/
theorem AugShape.activeLinSet_nonempty (α : AugShape) : α.activeLinSet.Nonempty := by
  classical
  exact ⟨α.edgeSupport, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun _ h ↦ by simp at h⟩⟩

/-- When `α` is proper (`α.E.Nodup`) and `α.E` is disjoint from `α.F_miss` and from every
`T ∈ α.Q_quasi`, `α.activeLinSet` is the singleton `{α.edgeSupport}`. -/
theorem AugShape.activeLinSet_eq_singleton {α : AugShape} (hE : α.E.Nodup)
    (hF : ∀ e ∈ α.E, e ∉ α.F_miss) (hQ : ∀ T ∈ α.Q_quasi, ∀ e ∈ α.E, e ∉ T) :
    α.activeLinSet = {α.edgeSupport} := by
  classical
  ext S
  simp only [AugShape.activeLinSet, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcond⟩
    apply Finset.Subset.antisymm hsub
    intro e he
    by_contra hnot
    have heE : e ∈ α.E := Multiset.mem_toFinset.mp he
    rcases hcond e (Finset.mem_sdiff.mpr ⟨he, hnot⟩) with h2 | hf | ⟨T, hTQ, heT⟩
    · have hc1 : α.E.count e = 1 := (Multiset.nodup_iff_count_eq_one.mp hE) e heE
      omega
    · exact hF e heE hf
    · exact hQ T hTQ e heE heT
  · rintro rfl
    exact ⟨Finset.Subset.refl _, fun _ h ↦ by simp at h⟩

/-- Helper: splitting a multiset character times an independent-set indicator on `F` into the
edges inside `F` and the edges outside `F`. -/
private lemma pBiasedCharMultiset_mul_indSetIndicator_split {ι : Type*} [DecidableEq ι]
    (p : ℝ) (E : Multiset ι) (F : Finset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p E ω * indSetIndicator F ω =
      (Real.sqrt (p / (1 - p))) ^ (E.filter (· ∈ F)).card *
        pBiasedCharMultiset p (E.filter (· ∉ F)) ω * indSetIndicator F ω := by
  have hpart : E = E.filter (· ∈ F) + E.filter (· ∉ F) := (Multiset.filter_add_not (· ∈ F) E).symm
  conv_lhs => rw [hpart, pBiasedCharMultiset_add]
  by_cases hall : ∀ e ∈ F, ω e = false
  · have hind : indSetIndicator F ω = 1 := by rw [indSetIndicator_eq_ite, ite_eq_left hall]
    rw [hind, mul_one, mul_one]
    congr 1
    have hconst : ∀ e ∈ E.filter (· ∈ F), pBiasedChar p (ω e) = Real.sqrt (p / (1 - p)) :=
      fun e he ↦ by rw [hall e (Multiset.mem_filter.mp he).2, pBiasedChar_false]
    exact pBiasedCharMultiset_eq_pow_of_const _ _ _ _ hconst
  · have hind : indSetIndicator F ω = 0 := by rw [indSetIndicator_eq_ite, ite_eq_right hall]
    rw [hind, mul_zero, mul_zero]

private noncomputable def sepLinBound (n D_V : ℕ) (p : ℝ) (α : AugShape)
    (S : Finset (NonDiagEdge α.v)) : ℝ :=
  let β := α.withSimpleEdges S
  Finset.sup' β.separators β.separators_nonempty fun T ↦
    (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ α.vertexExcess *
      (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
      (Real.sqrt ((1 - p) / p)) ^
        ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
          ((β.sepEdges T).card : ℤ))

/-- Helper: ordered-graph-matrix bound under `bernoulliAverage` of the `(2 D_V)`-th power of
`matOpNorm` for an arbitrary shape `α` (possibly improper, with `F_miss` and `Q_quasi`). -/
private theorem ordered_moment_bound_general {n D_SoS D_V : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hDV_log : (D_SoS : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hU : α.U.card ≤ D_SoS) (_hV : α.V.card ≤ D_SoS) (hv : α.v ≤ 3 * D_V) :
    let B₀ : ℝ := 2 * (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
      Finset.sup' α.activeLinSet α.activeLinSet_nonempty (sepLinBound n D_V p α)
    Cslib.BitString.bernoulliAverage p
      (fun ω ↦ (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)) ≤ B₀ ^ (2 * D_V) := by
  classical
  intro B₀
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsqrt_pos : 0 < Real.sqrt ((1 - p) / p) := Real.sqrt_pos.mpr (div_pos h1p hp0)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg h1p.le hp0.le), one_pow, le_div_iff₀ hp0]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hDS_ge1 : (1 : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hDS
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp (1 : ℝ) := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hn_root : (n : ℝ) ^ (1 / (2 * (D_V : ℝ))) ≤ 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine (Real.exp_le_exp.mpr ?_).trans hexp_half
    have hlog_le : Real.log (n : ℝ) ≤ (D_V : ℝ) := le_trans (by nlinarith) hDV_log
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hn_UV_root : (n : ℝ) ^ (((α.U ∩ α.V).card : ℝ) / (2 * (D_V : ℝ))) ≤ 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine (Real.exp_le_exp.mpr ?_).trans hexp_half
    have hUV : ((α.U ∩ α.V).card : ℝ) ≤ (D_SoS : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hU
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsqrt_le : 2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ) ≤ 5 * (D_V : ℝ) := by
    have hvR : (α.v : ℝ) ≤ 3 * (D_V : ℝ) := by exact_mod_cast hv
    have hsq : (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ 2 ≤ (5 * (D_V : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * D_V * α.v : ℕ) : ℝ)]
  -- Step 1: Expand `α.Q_quasi` into convex combination `(κ, w)` of missing-edge sets `H`:
  obtain ⟨κ, w, hw_nn, hw_sum, hw_sub, hw_eq⟩ :=
    quasiIndicator_multiset_convex_comb (ι := NonDiagEdge α.v) hp0 hp12 α.Q_quasi
  let F' : Finset (NonDiagEdge α.v) → Finset (NonDiagEdge α.v) := fun H ↦ α.F_miss ∪ H
  let Ein : Finset (NonDiagEdge α.v) → Multiset (NonDiagEdge α.v) := fun H ↦
    α.E.filter (· ∈ F' H)
  let Eout : Finset (NonDiagEdge α.v) → Multiset (NonDiagEdge α.v) := fun H ↦
    α.E.filter (· ∉ F' H)
  let act : Finset (NonDiagEdge α.v) → Finset (Finset (NonDiagEdge α.v)) := fun H ↦
    (Eout H).toFinset.powerset.filter fun S ↦
      ∀ e ∈ (Eout H).toFinset, (Eout H).count e = 1 → e ∈ S
  let coeff : Finset (NonDiagEdge α.v) → Finset (NonDiagEdge α.v) → ℝ := fun H S ↦
    (Real.sqrt (p / (1 - p))) ^ (Ein H).card * multisetLinCoeff p (Eout H) S
  let K : ℕ := 2 ^ (α.E.card - α.edgeSupport.card)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Step 2: Build the combined convex-combination index set `pairs = κ.sigma act`:
  let pairs := κ.sigma act
  let μ : (Σ _ : Finset (NonDiagEdge α.v), Finset (NonDiagEdge α.v)) → ℝ :=
    fun pr ↦ w pr.1 / (K : ℝ)
  let Mpair : (Σ _ : Finset (NonDiagEdge α.v), Finset (NonDiagEdge α.v)) →
      (NonDiagEdge n → Bool) → Matrix (α.U ↪ Fin n) (α.V ↪ Fin n) ℝ := fun pr ω ↦
    ((K : ℝ) * coeff pr.1 pr.2) •
      ((α.withMissingOnly (F' pr.1)).withSimpleEdges pr.2).orderedGraphMatrix n p ω
  -- Verify `∀ H, (act H).card ≤ K`:
  have hact_le : ∀ H : Finset (NonDiagEdge α.v), (act H).card ≤ K := by
    intro H
    have h1 := card_active_linearizations_le (Eout H)
    have h2 : (Eout H).card - (Eout H).toFinset.card ≤ α.E.card - α.edgeSupport.card := by
      have hcard_split : α.E.card = (Ein H).card + (Eout H).card := by
        have := Multiset.filter_add_not (· ∈ F' H) α.E
        rw [← Multiset.card_add, this]
      have hsupp_eq : α.edgeSupport = (Ein H).toFinset ∪ (Eout H).toFinset := by
        ext e; simp [AugShape.edgeSupport_eq, Ein, Eout]; tauto
      have hsupp_disj : Disjoint (Ein H).toFinset (Eout H).toFinset :=
        Finset.disjoint_left.mpr fun e h1 h2 ↦
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h2)).2
            (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h1)).2
      have hsupp_card : α.edgeSupport.card = (Ein H).toFinset.card + (Eout H).toFinset.card := by
        rw [hsupp_eq, Finset.card_union_of_disjoint hsupp_disj]
      have hEin_le : (Ein H).toFinset.card ≤ (Ein H).card := Multiset.toFinset_card_le _
      have hEout_le : (Eout H).toFinset.card ≤ (Eout H).card := Multiset.toFinset_card_le _
      omega
    change ((Eout H).toFinset.powerset.filter fun S ↦
      ∀ e ∈ (Eout H).toFinset, (Eout H).count e = 1 → e ∈ S).card ≤
        2 ^ (α.E.card - α.edgeSupport.card)
    convert h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  -- Verify `μ` is nonnegative and sums to `≤ 1`:
  have hμ_nn : ∀ pr ∈ pairs, 0 ≤ μ pr := fun pr hpr ↦
    div_nonneg (hw_nn pr.1 (Finset.mem_sigma.mp hpr).1) hK_pos.le
  have hμ_sum : ∑ pr ∈ pairs, μ pr ≤ 1 := by
    rw [Finset.sum_sigma]
    calc ∑ H ∈ κ, ∑ _S ∈ act H, w H / (K : ℝ)
        = ∑ H ∈ κ, ((act H).card : ℝ) * (w H / (K : ℝ)) :=
          Finset.sum_congr rfl fun H _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ H ∈ κ, (K : ℝ) * (w H / (K : ℝ)) :=
          Finset.sum_le_sum fun H hH ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hact_le H)
              (div_nonneg (hw_nn H hH) hK_pos.le)
      _ = ∑ H ∈ κ, w H :=
          Finset.sum_congr rfl fun H _ ↦ mul_div_cancel₀ _ hK_pos.ne'
      _ ≤ 1 := hw_sum
  -- Step 3: Exact identity `α.orderedGraphMatrix n p ω = ∑ pr ∈ pairs, μ pr • Mpair pr ω`:
  have hdecomp : ∀ ω : NonDiagEdge n → Bool,
      α.orderedGraphMatrix n p ω = ∑ pr ∈ pairs, μ pr • Mpair pr ω := by
    intro ω
    ext fU fV
    rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    simp only [pairs, Finset.sum_sigma, μ, Mpair, AugShape.orderedGraphMatrix_apply
      ]
    have hcancel : ∀ (H S : Finset (NonDiagEdge α.v)) (x : ℝ),
        w H / (K : ℝ) * ((K : ℝ) * coeff H S * x) = w H * (coeff H S * x) := fun H S x ↦ by
      field_simp [hK_pos.ne']
    have hstep :
        (∑ H ∈ κ, ∑ S ∈ act H,
          w H / (K : ℝ) * ((K : ℝ) * coeff H S *
            ∑ φ : Fin α.v ↪ Fin n,
              if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
                (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0)) =
        ∑ H ∈ κ, ∑ S ∈ act H,
          w H * (coeff H S *
            ∑ φ : Fin α.v ↪ Fin n,
              if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
                (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0) :=
      Finset.sum_congr rfl fun H _ ↦ Finset.sum_congr rfl fun S _ ↦ hcancel H S _
    change _ = ∑ H ∈ κ, ∑ S ∈ act H,
      w H / (K : ℝ) * ((K : ℝ) * coeff H S *
        ∑ φ : Fin α.v ↪ Fin n,
          if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
            (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0)
    rw [hstep]
    -- Pull `∑ φ` outside `∑ H ∈ κ, ∑ S ∈ act H`:
    have hswap : ∑ H ∈ κ, ∑ S ∈ act H, w H * (coeff H S *
          ∑ φ : Fin α.v ↪ Fin n,
            if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
              (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0) =
        ∑ φ : Fin α.v ↪ Fin n,
          if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
            ∑ H ∈ κ, w H * ∑ S ∈ act H, coeff H S *
              (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω
          else 0 := by
      have h1 : ∀ H ∈ κ, ∑ S ∈ act H, w H * (coeff H S *
            ∑ φ : Fin α.v ↪ Fin n,
              if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
                (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0) =
          ∑ φ : Fin α.v ↪ Fin n, ∑ S ∈ act H,
            w H * (coeff H S *
              if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
                (((α.withMissingOnly (F' H)).withSimpleEdges S).embed φ).weight p ω else 0) := by
        intro H _
        calc ∑ S ∈ act H, w H * (coeff H S * ∑ φ, _)
            = ∑ S ∈ act H, ∑ φ, w H * (coeff H S * _) :=
              Finset.sum_congr rfl fun S _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
          _ = _ := Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hcond : (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v)
      · rw [ite_eq_left hcond]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ by rw [ite_eq_left hcond]
      · rw [ite_eq_right hcond]
        exact Finset.sum_eq_zero fun H _ ↦ Finset.sum_eq_zero fun S _ ↦ by
          rw [ite_eq_right hcond, mul_zero, mul_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hcond : (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      let ωφ : NonDiagEdge α.v → Bool := fun e ↦ ω (mapNonDiagEdge φ e)
      have hE_pull : pBiasedCharMultiset p (α.E.map (mapNonDiagEdge φ)) ω =
          pBiasedCharMultiset p α.E ωφ :=
        pBiasedCharMultiset_map p (mapNonDiagEdge φ) α.E ω
      have hF_pull : ∀ G : Finset (NonDiagEdge α.v),
          indSetIndicator (G.map (mapNonDiagEdgeEmb φ)) ω = indSetIndicator G ωφ := fun G ↦ by
        rw [indSetIndicator_eq_prod, indSetIndicator_eq_prod, Finset.prod_map]; rfl
      have hQ_pull : ((α.Q_quasi.map fun S ↦ S.map (mapNonDiagEdgeEmb φ)).map
            fun S ↦ quasiIndicator p S ω).prod =
          (α.Q_quasi.map fun S ↦ quasiIndicator p S ωφ).prod := by
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun S _ ↦ quasiIndicator_map p (mapNonDiagEdgeEmb φ) S ω
      simp only [AugRibbon.weight_eq,
        AugShape.embed_E, AugShape.embed_F_miss, AugShape.embed_Q_quasi]
      rw [hE_pull, hF_pull α.F_miss, hQ_pull, hw_eq ωφ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have hFH : indSetIndicator α.F_miss ωφ * indSetIndicator H ωφ =
          indSetIndicator (F' H) ωφ := by
        dsimp only [F']
        rw [indSetIndicator_eq_ite, indSetIndicator_eq_ite, indSetIndicator_eq_ite]
        by_cases h1 : ∀ e ∈ α.F_miss, ωφ e = false <;> by_cases h2 : ∀ e ∈ H, ωφ e = false
        · have h12 : ∀ e ∈ α.F_miss ∪ H, ωφ e = false := fun e he ↦
            (Finset.mem_union.mp he).elim (h1 e) (h2 e)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, mul_one]
        · have h12 : ¬ ∀ e ∈ α.F_miss ∪ H, ωφ e = false := fun h ↦
            h2 fun e he ↦ h e (Finset.mem_union_right _ he)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12, mul_zero]
        · have h12 : ¬ ∀ e ∈ α.F_miss ∪ H, ωφ e = false := fun h ↦
            h1 fun e he ↦ h e (Finset.mem_union_left _ he)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12, zero_mul]
        · have h12 : ¬ ∀ e ∈ α.F_miss ∪ H, ωφ e = false := fun h ↦
            h1 fun e he ↦ h e (Finset.mem_union_left _ he)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, zero_mul]
      have hLHS_H : pBiasedCharMultiset p α.E ωφ * indSetIndicator α.F_miss ωφ *
            (w H * indSetIndicator H ωφ) =
          w H * (pBiasedCharMultiset p α.E ωφ * indSetIndicator (F' H) ωφ) := by
        rw [← hFH]; ring
      rw [hLHS_H]; congr 1
      rw [pBiasedCharMultiset_mul_indSetIndicator_split p α.E (F' H) ωφ,
        pBiasedCharMultiset_eq_sum_linearizations hp0 hp1 (Eout H) ωφ,
        Finset.mul_sum, Finset.sum_mul]
      have hact_sum : ∑ S ∈ (Eout H).toFinset.powerset,
            (Real.sqrt (p / (1 - p))) ^ (Ein H).card *
              (multisetLinCoeff p (Eout H) S * pBiasedCharSet p S ωφ) *
              indSetIndicator (F' H) ωφ =
          ∑ S ∈ act H,
            (Real.sqrt (p / (1 - p))) ^ (Ein H).card *
              (multisetLinCoeff p (Eout H) S * pBiasedCharSet p S ωφ) *
              indSetIndicator (F' H) ωφ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hSp hnot ↦ ?_
        simp only [act, Finset.mem_filter, hSp, true_and, not_forall] at hnot
        obtain ⟨e, he, hc1, henotS⟩ := hnot
        rw [multisetLinCoeff_eq_zero_of_count_one hp0 hp1 (Eout H) he henotS hc1]
        ring
      rw [hact_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      change _ = coeff H S * (pBiasedCharMultiset p (S.val.map (mapNonDiagEdge φ)) ω *
          indSetIndicator ((F' H).map (mapNonDiagEdgeEmb φ)) ω *
          ((0 : Multiset (Finset (NonDiagEdge n))).map
            (fun T ↦ quasiIndicator p T ω)).prod)
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, coeff]
      have hS_char : pBiasedCharMultiset p (S.val.map (mapNonDiagEdge φ)) ω =
          pBiasedCharSet p S ωφ := by
        rw [pBiasedCharMultiset_map, pBiasedCharMultiset_val_eq_set]
      rw [hS_char, hF_pull (F' H)]
      ring
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  -- Step 4: Bound `E[tr((Mpair pr * (Mpair pr)ᵀ)^D_V)] ≤ B₀ ^ (2 * D_V)` for every `pr ∈ pairs`:
  have hbound : ∀ pr ∈ pairs,
      ∑ ω : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight p ω *
          ((Mpair pr ω * (Mpair pr ω)ᵀ) ^ D_V).trace ≤ B₀ ^ (2 * D_V) := by
    rintro ⟨H, S⟩ hpr
    obtain ⟨hHκ, hSact⟩ := Finset.mem_sigma.mp hpr
    obtain ⟨hSpow, hScond⟩ := Finset.mem_filter.mp hSact
    have hSsub_out : S ⊆ (Eout H).toFinset := Finset.mem_powerset.mp hSpow
    have hS_in_lin : S ∈ α.activeLinSet := by
      have hSsub : S ⊆ α.edgeSupport := hSsub_out.trans fun e he ↦
        Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, fun e he ↦ ?_⟩
      obtain ⟨heSupp, heNotS⟩ := Finset.mem_sdiff.mp he
      by_cases hFH : e ∈ F' H
      · rcases Finset.mem_union.mp hFH with hf | hh
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr (hw_sub H hHκ e hh))
      · left
        have heOut : e ∈ (Eout H).toFinset :=
          Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp heSupp, hFH⟩)
        have hc_eq : (Eout H).count e = α.E.count e := by
          rw [Multiset.count_filter, ite_eq_left hFH]
        have hpos : 1 ≤ α.E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp heSupp)
        by_contra hlt
        have hc1 : (Eout H).count e = 1 := by omega
        exact heNotS (hScond e heOut hc1)
    -- Bound `|coeff H S| ≤ (√((1-p)/p))^{|E| - |S| - 2 |E_supp \ S|}`:
    have hcoeff_le : |coeff H S| ≤
        (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
      have hlin := abs_multisetLinCoeff_le hp0 hp12 (Eout H) hSsub_out
      have hinv : Real.sqrt (p / (1 - p)) = (Real.sqrt ((1 - p) / p))⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
      dsimp only [coeff]
      rw [abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), hinv, inv_pow,
        ← zpow_natCast, ← _root_.zpow_neg]
      calc (Real.sqrt ((1 - p) / p)) ^ (-((Ein H).card : ℤ)) * |multisetLinCoeff p (Eout H) S|
          ≤ (Real.sqrt ((1 - p) / p)) ^ (-((Ein H).card : ℤ)) *
              (Real.sqrt ((1 - p) / p)) ^
                (((Eout H).card : ℤ) - (S.card : ℤ) - 2 * (((Eout H).toFinset \ S).card : ℤ)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = (Real.sqrt ((1 - p) / p)) ^
              (-((Ein H).card : ℤ) + (((Eout H).card : ℤ) - (S.card : ℤ) -
                2 * (((Eout H).toFinset \ S).card : ℤ))) := (zpow_add₀ hsqrt_pos.ne' _ _).symm
        _ ≤ (Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
            refine zpow_le_zpow_right₀ hsqrt_ge1 ?_
            have hcard_split : α.E.card = (Ein H).card + (Eout H).card := by
              have := Multiset.filter_add_not (· ∈ F' H) α.E
              rw [← Multiset.card_add, this]
            have hsupp_split : α.edgeSupport \ S = (Ein H).toFinset ∪ ((Eout H).toFinset \ S) := by
              ext e
              simp only [AugShape.edgeSupport_eq, Finset.mem_sdiff, Finset.mem_union,
                Multiset.mem_toFinset, Ein, Eout, Multiset.mem_filter]
              constructor
              · rintro ⟨he, hnotS⟩
                by_cases hf : e ∈ F' H
                · left; exact ⟨he, hf⟩
                · right; exact ⟨⟨he, hf⟩, hnotS⟩
              · rintro (⟨he, hf⟩ | ⟨⟨he, _⟩, hnotS⟩)
                · exact ⟨he, fun hS' ↦ (Multiset.mem_filter.mp
                    (Multiset.mem_toFinset.mp (hSsub_out hS'))).2 hf⟩
                · exact ⟨he, hnotS⟩
            have hsupp_disj : Disjoint (Ein H).toFinset ((Eout H).toFinset \ S) :=
              Finset.disjoint_left.mpr fun e h1 h2 ↦
                (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp
                  (Finset.mem_sdiff.mp h2).1)).2
                  (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h1)).2
            have hsupp_card : (α.edgeSupport \ S).card =
                (Ein H).toFinset.card + ((Eout H).toFinset \ S).card := by
              rw [hsupp_split, Finset.card_union_of_disjoint hsupp_disj]
            have hEin_le : (Ein H).toFinset.card ≤ (Ein H).card := Multiset.toFinset_card_le _
            omega
    let β' := (α.withMissingOnly (F' H)).withSimpleEdges S
    have hdisj_β' : ∀ e ∈ β'.E, e ∉ β'.F_miss := fun e he ↦
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (hSsub_out he))).2
    -- Factor scalar `((K : ℝ) * coeff H S)` out of `trace ((Mpair * Mpairᵀ) ^ D_V)`:
    have htr_smul : ∀ ω : NonDiagEdge n → Bool,
        ((Mpair ⟨H, S⟩ ω * (Mpair ⟨H, S⟩ ω)ᵀ) ^ D_V).trace =
          ((K : ℝ) * |coeff H S|) ^ (2 * D_V) *
            ((β'.orderedGraphMatrix n p ω * (β'.orderedGraphMatrix n p ω)ᵀ) ^ D_V).trace := by
      intro ω
      let A : Matrix (α.U ↪ Fin n) (α.V ↪ Fin n) ℝ := β'.orderedGraphMatrix n p ω
      have hmat : Mpair ⟨H, S⟩ ω * (Mpair ⟨H, S⟩ ω)ᵀ =
          (((K : ℝ) * coeff H S) ^ 2) • (A * Aᵀ) := by
        change (((K : ℝ) * coeff H S) • A) * (((K : ℝ) * coeff H S) • A)ᵀ = _
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsmul_pow : ∀ (c : ℝ) (M : Matrix (α.U ↪ Fin n) (α.U ↪ Fin n) ℝ) (m : ℕ),
          (c • M) ^ m = (c ^ m) • M ^ m := by
        intro c M m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hmat, hsmul_pow, Matrix.trace_smul, smul_eq_mul]
      change (((K : ℝ) * coeff H S) ^ 2) ^ D_V *
          ((β'.orderedGraphMatrix n p ω * (β'.orderedGraphMatrix n p ω)ᵀ) ^ D_V).trace = _
      congr 1
      calc (((K : ℝ) * coeff H S) ^ 2) ^ D_V
          = ((K : ℝ) * coeff H S) ^ (2 * D_V) := by rw [← pow_mul]
        _ = (K : ℝ) ^ (2 * D_V) * (coeff H S) ^ (2 * D_V) := mul_pow _ _ _
        _ = (K : ℝ) ^ (2 * D_V) * |coeff H S| ^ (2 * D_V) := by
            rw [pow_mul (coeff H S), pow_mul |coeff H S|, sq_abs]
        _ = ((K : ℝ) * |coeff H S|) ^ (2 * D_V) := (mul_pow _ _ _).symm
    have havg_smul : ∑ ω : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight p ω *
            ((Mpair ⟨H, S⟩ ω * (Mpair ⟨H, S⟩ ω)ᵀ) ^ D_V).trace =
        ((K : ℝ) * |coeff H S|) ^ (2 * D_V) *
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            ((β'.orderedGraphMatrix n p ω * (β'.orderedGraphMatrix n p ω)ᵀ) ^ D_V).trace) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul]
    have htr_bound := trace_power_ordered_bound (n := n) hDV hp0 hp12 β' S.nodup rfl hdisj_β'
    refine (mul_le_mul_of_nonneg_left htr_bound (by positivity)).trans ?_
    obtain ⟨T, hT, hTmax⟩ := Finset.exists_mem_eq_sup' β'.separators_nonempty (fun T ↦
      (n : ℝ) ^ T.card *
        ((4 : ℝ) ^ β'.vertexExcess *
          (n : ℝ) ^ (((β'.v - T.card + β'.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (Real.sqrt ((2 * D_V * β'.v : ℕ) : ℝ)) ^ (β'.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (β'.sepEdges T).card) ^ (2 * D_V))
    rw [hTmax]
    · have hsep : IsVertexSep β'.toShape.simpleGraph β'.U β'.V T := (Finset.mem_filter.mp hT).2
      have hinter : α.U ∩ α.V ⊆ T := inter_subset_of_isVertexSep hsep
      have hTcard : T.card = (α.U ∩ α.V).card + (T \ (α.U ∩ α.V)).card := by
        have h1 : (T \ (α.U ∩ α.V)).card + (α.U ∩ α.V).card = T.card :=
          Finset.card_sdiff_add_card_eq_card (show α.U ∩ α.V ⊆ T from hinter)
        omega
      have hnT_le : (n : ℝ) ^ T.card ≤ ((2 : ℝ) * (2 : ℝ) ^ (α.sepCombExp T)) ^ (2 * D_V) := by
        have h1 : (n : ℝ) ^ (α.U ∩ α.V).card ≤ (2 : ℝ) ^ (2 * D_V) := by
          have := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hn_UV_root (2 * D_V)
          rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul hn_pos.le] at this
          have hexp : ((α.U ∩ α.V).card : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) =
              ((α.U ∩ α.V).card : ℝ) := by push_cast; field_simp [hDV_pos.ne']
          rwa [hexp, Real.rpow_natCast] at this
        have h2 : (n : ℝ) ^ (T \ (α.U ∩ α.V)).card ≤
            ((2 : ℝ) ^ (T \ (α.U ∩ α.V)).card) ^ (2 * D_V) := by
          have hbase : (n : ℝ) ≤ (2 : ℝ) ^ (2 * D_V) := by
            have := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hn_root (2 * D_V)
            rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul hn_pos.le] at this
            have hexp : (1 : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) = 1 := by
              push_cast; field_simp [hDV_pos.ne']
            rwa [hexp, Real.rpow_one] at this
          calc (n : ℝ) ^ (T \ (α.U ∩ α.V)).card
              ≤ ((2 : ℝ) ^ (2 * D_V)) ^ (T \ (α.U ∩ α.V)).card :=
                pow_le_pow_left₀ hn_pos.le hbase _
            _ = ((2 : ℝ) ^ (T \ (α.U ∩ α.V)).card) ^ (2 * D_V) := by
                rw [← pow_mul, mul_comm, pow_mul]
        have h3 : (2 : ℝ) ^ (T \ (α.U ∩ α.V)).card ≤ (2 : ℝ) ^ (α.sepCombExp T) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
        rw [hTcard, pow_add, mul_pow]
        exact mul_le_mul h1 (h2.trans (pow_le_pow_left₀ (by positivity) h3 _))
          (by positivity) (by positivity)
      let β := α.withSimpleEdges S
      have hβ_eq : β'.separators = β.separators ∧ β'.isolatedVerts = β.isolatedVerts ∧
          β'.sepEdges T = β.sepEdges T ∧ β'.vertexExcess = α.vertexExcess ∧
          β'.sepCombExp T = α.sepCombExp T ∧ β'.v = α.v :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hT_in_β : T ∈ β.separators := hβ_eq.1 ▸ hT
      have hinner_le : (K : ℝ) * |coeff H S| *
            (2 * ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card)) ≤ B₀ := by
        have hz_comb : (Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) *
            (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card =
            (Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                ((β.sepEdges T).card : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hsqrt_pos.ne']
        have hstep1 : (K : ℝ) * |coeff H S| *
            (2 * ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card)) ≤
            2 * (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
              ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ α.vertexExcess *
                (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^
                  ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                    ((β.sepEdges T).card : ℤ))) := by
          have hK_eq : (K : ℝ) = (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) := by
            simp [K]
          rw [hK_eq, ← hz_comb]
          calc (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) * |coeff H S| *
                (2 * ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                  (4 : ℝ) ^ α.vertexExcess *
                  (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
                  (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card))
              ≤ (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
                  ((Real.sqrt ((1 - p) / p)) ^
                    ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
                (2 * ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                  (4 : ℝ) ^ α.vertexExcess *
                  (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                  (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card)) := by gcongr
            _ = _ := by ring
        refine hstep1.trans ?_
        dsimp only [B₀]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hT_sup := Finset.le_sup' (f := fun T' ↦
          (n : ℝ) ^ (((α.v - T'.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess *
            (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
            (Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                ((β.sepEdges T').card : ℤ))) hT_in_β
        exact hT_sup.trans (Finset.le_sup' (f := fun S' ↦
          let β' := α.withSimpleEdges S'
          Finset.sup' β'.separators β'.separators_nonempty fun T' ↦
            (n : ℝ) ^ (((α.v - T'.card + β'.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
              (Real.sqrt ((1 - p) / p)) ^
                ((α.E.card : ℤ) - (S'.card : ℤ) - 2 * ((α.edgeSupport \ S').card : ℤ) +
                  ((β'.sepEdges T').card : ℤ))) hS_in_lin)
      rw [hβ_eq.2.1, hβ_eq.2.2.1, hβ_eq.2.2.2.1, hβ_eq.2.2.2.2.1]
      calc ((K : ℝ) * |coeff H S|) ^ (2 * D_V) *
            ((n : ℝ) ^ T.card *
              ((4 : ℝ) ^ α.vertexExcess *
                (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card) ^ (2 * D_V))
          ≤ ((K : ℝ) * |coeff H S|) ^ (2 * D_V) *
            (((2 : ℝ) * (2 : ℝ) ^ (α.sepCombExp T)) ^ (2 * D_V) *
              ((4 : ℝ) ^ α.vertexExcess *
                (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card) ^ (2 * D_V)) := by gcongr
        _ = ((K : ℝ) * |coeff H S| *
              (2 * ((n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ α.vertexExcess *
                (2 * Real.sqrt ((2 * D_V * α.v : ℕ) : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (β.sepEdges T).card))) ^ (2 * D_V) := by
            rw [← mul_pow, ← mul_pow]; congr 1; rw [mul_pow]; ring
        _ ≤ B₀ ^ (2 * D_V) := pow_le_pow_left₀ (by positivity) hinner_le _
  -- Step 5: Apply `convex_comb_opNorm_pow_expect_le`!
  have hB₀_nn : 0 ≤ B₀ := by
    obtain ⟨S₀, hS₀⟩ := α.activeLinSet_nonempty
    let β₀ := α.withSimpleEdges S₀
    obtain ⟨T₀, hT₀⟩ := β₀.separators_nonempty
    have h0 : 0 ≤ (n : ℝ) ^ (((α.v - T₀.card + β₀.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
        (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S₀.card : ℤ) - 2 * ((α.edgeSupport \ S₀).card : ℤ) +
            ((β₀.sepEdges T₀).card : ℤ)) := by positivity
    have hsup1 := h0.trans (Finset.le_sup' (f := fun T' ↦
      (n : ℝ) ^ (((α.v - T'.card + β₀.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
        (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S₀.card : ℤ) - 2 * ((α.edgeSupport \ S₀).card : ℤ) +
            ((β₀.sepEdges T').card : ℤ))) hT₀)
    have hsup2 := hsup1.trans (Finset.le_sup' (f := fun S' ↦
      let β' := α.withSimpleEdges S'
      Finset.sup' β'.separators β'.separators_nonempty fun T' ↦
        (n : ℝ) ^ (((α.v - T'.card + β'.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
          (Real.sqrt ((1 - p) / p)) ^
            ((α.E.card : ℤ) - (S'.card : ℤ) - 2 * ((α.edgeSupport \ S').card : ℤ) +
              ((β'.sepEdges T').card : ℤ))) hS₀)
    exact mul_nonneg (by positivity) hsup2
  have hconv := convex_comb_opNorm_pow_expect_le (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    pairs μ hμ_nn hμ_sum Mpair hDV (pow_nonneg hB₀_nn _) hbound
  unfold Cslib.BitString.bernoulliAverage
  simpa only [← hdecomp] using hconv

/-- **Corollary (`cor:epsilon-norm-bound`, `psdness.tex:1483-1504`)**:
for any `n ≥ 1`, `D_SoS ≥ 1`, `D_V ≥ 1` with `D_SoS * log n ≤ D_V`, `0 < p ≤ 1/2`, `ε' > 0`,
and ANY augmented shape `α` (including improper shapes, missing edge indicators, and quasi-missing
edge indicators) with `|U_α|, |V_α| ≤ D_SoS` and `|V(α)| ≤ 3 * D_V`, the set-indexed graph matrix
`α.subGraphMatrix n d p ω` satisfies `‖M_α‖ ≤
  B` with failure probability strictly less than `ε'`. -/
theorem epsilon_norm_bound {n d D_SoS D_V : ℕ} {p ε' : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hDV_log : (D_SoS : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hε : 0 < ε')
    (α : AugShape) (hU : α.U.card ≤ D_SoS) (hV : α.V.card ≤ D_SoS) (hv : α.v ≤ 3 * D_V) :
    let B : ℝ := 2 * (1 / ε') ^ (1 / (2 * (D_V : ℝ))) *
      (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
      Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
      Finset.sup' α.activeLinSet α.activeLinSet_nonempty fun S ↦
        let β := α.withSimpleEdges S
        Finset.sup' β.separators β.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess *
            (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                ((β.sepEdges T).card : ℤ))
    Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B < matOpNorm (α.subGraphMatrix n d p ω) then (1 : ℝ) else 0) < ε' := by
  intro B
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let B₀ : ℝ := 2 * (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
    Finset.sup' α.activeLinSet α.activeLinSet_nonempty fun S ↦
      let β := α.withSimpleEdges S
      Finset.sup' β.separators β.separators_nonempty fun T ↦
        (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^
            ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
              ((β.sepEdges T).card : ℤ))
  have hB₀_pos : 0 < B₀ := by
    obtain ⟨S₀, hS₀⟩ := α.activeLinSet_nonempty
    let β₀ := α.withSimpleEdges S₀
    obtain ⟨T₀, hT₀⟩ := β₀.separators_nonempty
    have h0 : 0 < (n : ℝ) ^ (((α.v - T₀.card + β₀.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
        (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S₀.card : ℤ) - 2 * ((α.edgeSupport \ S₀).card : ℤ) +
            ((β₀.sepEdges T₀).card : ℤ)) := by positivity
    have hsup1 := lt_of_lt_of_le h0 (Finset.le_sup' (f := fun T' ↦
      (n : ℝ) ^ (((α.v - T'.card + β₀.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
        (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S₀.card : ℤ) - 2 * ((α.edgeSupport \ S₀).card : ℤ) +
            ((β₀.sepEdges T').card : ℤ))) hT₀)
    have hsup2 := lt_of_lt_of_le hsup1 (Finset.le_sup' (f := fun S' ↦
      let β' := α.withSimpleEdges S'
      Finset.sup' β'.separators β'.separators_nonempty fun T' ↦
        (n : ℝ) ^ (((α.v - T'.card + β'.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T') *
          (Real.sqrt ((1 - p) / p)) ^
            ((α.E.card : ℤ) - (S'.card : ℤ) - 2 * ((α.edgeSupport \ S').card : ℤ) +
              ((β'.sepEdges T').card : ℤ))) hS₀)
    exact mul_pos (by positivity) hsup2
  let B_ord : ℝ := (1 / ε') ^ (1 / (2 * (D_V : ℝ))) * B₀
  have hB_ord_pos : 0 < B_ord := mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _) hB₀_pos
  have hfac_pos : 0 < Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hB_eq : B = Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) * B_ord := by
    dsimp only [B, B_ord, B₀]; ring
  have hmom := ordered_moment_bound_general hn hDS hDV hDV_log hp0 hp12 α hU hV hv
  have hmom' : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)) ≤
      ε' * B_ord ^ (2 * D_V) := by
    have hε_pow : ε' * ((1 / ε') ^ (1 / (2 * (D_V : ℝ)))) ^ (2 * D_V) = 1 := by
      rw [← Real.rpow_natCast _ (2 * D_V), ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) / (2 * (D_V : ℝ)) * ((2 * D_V : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hDV_pos.ne']
      rw [hexp, Real.rpow_one, one_div, mul_inv_cancel₀ hε.ne']
    have hpow : ε' * B_ord ^ (2 * D_V) = B₀ ^ (2 * D_V) := by
      dsimp only [B_ord]; rw [mul_pow, ← mul_assoc, hε_pow, one_mul]
    rwa [hpow]
  have hord_lt : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B_ord < matOpNorm (α.orderedGraphMatrix n p ω) then (1 : ℝ) else 0) < ε' := by
    have hev : (fun ω ↦ if B_ord < matOpNorm (α.orderedGraphMatrix n p ω) then (1 : ℝ) else 0) =
        (fun ω ↦ if B_ord ^ (2 * D_V) < (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V)
          then (1 : ℝ) else 0) := by
      funext ω
      have hiff : B_ord < matOpNorm (α.orderedGraphMatrix n p ω) ↔
          B_ord ^ (2 * D_V) < (matOpNorm (α.orderedGraphMatrix n p ω)) ^ (2 * D_V) := by
        constructor
        · intro h; exact pow_lt_pow_left₀ h hB_ord_pos.le (by omega)
        · intro h
          by_contra hle; push Not at hle
          exact not_le_of_gt h (pow_le_pow_left₀ (matOpNorm_nonneg _) hle (2 * D_V))
      simp [hiff]
    rw [hev]
    exact bernoulliAverage_markov_lt hp0.le hp1.le
      (fun ω ↦ pow_nonneg (matOpNorm_nonneg _) _) (pow_pos hB_ord_pos _) hε hmom'
  have hmono : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B < matOpNorm (α.subGraphMatrix n d p ω) then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B_ord < matOpNorm (α.orderedGraphMatrix n p ω) then (1 : ℝ) else 0) := by
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    dsimp only
    by_cases hsub : B < matOpNorm (α.subGraphMatrix n d p ω)
    · have hord : B_ord < matOpNorm (α.orderedGraphMatrix n p ω) := by
        have hbr := matOpNorm_subGraphMatrix_le_ordered α n d p ω
        rw [hB_eq] at hsub
        exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hsub hbr) hfac_pos.le
      rw [ite_eq_left hsub, ite_eq_left hord]
    · rw [ite_eq_right hsub]; split_ifs <;> norm_num
  exact lt_of_le_of_lt hmono hord_lt

/-- **Special case of `cor:epsilon-norm-bound` (`psdness.tex:1490-1492`)**:
when `α` is proper (`α.E.Nodup`) and `α.E` is disjoint from `α.F_miss` and from every
`T ∈ α.Q_quasi`, the linearization supremum collapses to the single proper shape `α`. -/
theorem proper_epsilon_norm_bound {n d D_SoS D_V : ℕ} {p ε' : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hDV_log : (D_SoS : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hε : 0 < ε')
    (α : AugShape) (hE : α.E.Nodup)
    (hF : ∀ e ∈ α.E, e ∉ α.F_miss) (hQ : ∀ T ∈ α.Q_quasi, ∀ e ∈ α.E, e ∉ T)
    (hU : α.U.card ≤ D_SoS) (hV : α.V.card ≤ D_SoS) (hv : α.v ≤ 3 * D_V) :
    let B : ℝ := 2 * (1 / ε') ^ (1 / (2 * (D_V : ℝ))) *
      Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
      Finset.sup' α.separators α.separators_nonempty fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
    Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if B < matOpNorm (α.subGraphMatrix n d p ω) then (1 : ℝ) else 0) < ε' := by
  classical
  have hmain := epsilon_norm_bound (d := d) hn hDS hDV hDV_log hp0 hp12 hε α hU hV hv
  have hsing := α.activeLinSet_eq_singleton hE hF hQ
  have hcard : α.E.card = α.edgeSupport.card := by
    rw [AugShape.edgeSupport_eq]
    exact (@Multiset.toFinset_card_of_nodup _ (Classical.decEq _) _ hE).symm
  have hwith : α.withSimpleEdges α.edgeSupport = α := by
    cases α with
    | mk v E U V F Q =>
      have hval : (AugShape.edgeSupport ⟨v, E, U, V, F, Q⟩).val = E :=
        Multiset.dedup_eq_self.mpr hE
      change AugShape.mk v _ U V F Q = _
      rw [hval]
  have hB_eq :
      2 * (1 / ε') ^ (1 / (2 * (D_V : ℝ))) *
        (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
        Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
        Finset.sup' α.activeLinSet α.activeLinSet_nonempty (fun S ↦
          let β := α.withSimpleEdges S
          Finset.sup' β.separators β.separators_nonempty fun T ↦
            (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^
                ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                  ((β.sepEdges T).card : ℤ))) =
      2 * (1 / ε') ^ (1 / (2 * (D_V : ℝ))) *
        Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
        Finset.sup' α.separators α.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess *
            (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
    have hsup : Finset.sup' α.activeLinSet α.activeLinSet_nonempty (fun S ↦
          let β := α.withSimpleEdges S
          Finset.sup' β.separators β.separators_nonempty fun T ↦
            (n : ℝ) ^ (((α.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^
                ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ) +
                  ((β.sepEdges T).card : ℤ))) =
        Finset.sup' α.separators α.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess *
            (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
      rw [Finset.sup'_congr _ hsing (fun _ _ ↦ rfl), Finset.sup'_singleton]
      dsimp only
      have hrepl : ∀ (β : AugShape) (hβ : β = α),
          Finset.sup' β.separators β.separators_nonempty (fun T ↦
            (n : ℝ) ^ (((β.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (5 * (D_V : ℝ)) ^ (β.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^
                ((α.E.card : ℤ) - (α.edgeSupport.card : ℤ) -
                  2 * ((α.edgeSupport \ α.edgeSupport).card : ℤ) +
                  ((β.sepEdges T).card : ℤ))) =
          Finset.sup' α.separators α.separators_nonempty fun T ↦
            (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess *
              (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
        rintro _ rfl
        refine Finset.sup'_congr _ rfl fun T _ ↦ ?_
        simp [hcard, zpow_natCast]
      convert hrepl (α.withSimpleEdges α.edgeSupport) hwith
      · exact hwith.symm
      · rfl
    rw [hsup, hcard, Nat.sub_self, pow_zero, mul_one]
  simpa only [hB_eq] using hmain

/-! ### Frobenius norm decay corollary (`cor:frobenius-norm-trick`, `psdness.tex:1894-1905`) -/

/-- **Lemma (`cor:frobenius-norm-trick`, `psdness.tex:1894-1905`)**:
for any proper permissible shape `α` with `α.isolatedVerts = ∅`, `α.E` disjoint from `α.F_miss`
and `α.Q_quasi`, `|U_α|, |V_α| ≤ D_SoS`, and `|E(α)| - |V(α)| ≥ m`:
`((k / n)^{w(α)} * (√(p / (1 - p)))^{|E(α)|}) * √(E[tr(M_α M_αᵀ)]) / |Aut(α)| ≤
  (k * √(n * p) / n)^{w(α)} * (2 * D_SoS)^{|nonABVerts|} * (√(n * p))^{(|U| + |V|) / 2} *
  (√(p / (1 - p)))^{|E(α)| - |V(α)|} * (1 / √(1 - p))^{|V(α)|}`
(and in particular, under `p ≤ 1/2`, `√(2) ^ |V(α)|` is absorbed into vertex decay whenever
`w(α) ≥ 1`, yielding exponential decay `(√(2 p))^{|E(α)| - |V(α)|}` in excess edges). -/
theorem frobenius_norm_decay_proper {n d D_SoS : ℕ} {p k : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (α : AugShape) (hE : α.E.Nodup)
    (hF : ∀ e ∈ α.E, e ∉ α.F_miss) (hQ : ∀ T ∈ α.Q_quasi, ∀ e ∈ α.E, e ∉ T)
    (hiso : α.isolatedVerts = ∅)
    (hU : α.U.card ≤ D_SoS) (hV : α.V.card ≤ D_SoS)
    (hperm : α.IsPermissibleShape D_SoS) :
    ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
      Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
        (Fintype.card α.autGroup : ℝ) ≤
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
        (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
        (Real.sqrt 2) ^ α.v *
        ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDS_pos : (0 : ℝ) < (D_SoS : ℝ) := by exact_mod_cast hDS
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
  -- Apply `improper_frobenius_trick_first_part` and simplify using `activeLinSet = {edgeSupport}`:
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 α
  have hcard : α.E.card = α.edgeSupport.card := by
    rw [AugShape.edgeSupport_eq]
    exact (@Multiset.toFinset_card_of_nodup _ (Classical.decEq _) _ hE).symm
  have hwith : α.withSimpleEdges α.edgeSupport = α := by
    cases α with
    | mk v E U V F Q =>
      have hval : (AugShape.edgeSupport ⟨v, E, U, V, F, Q⟩).val = E :=
        Multiset.dedup_eq_self.mpr hE
      change AugShape.mk v _ U V F Q = _
      rw [hval]
  have hfrob_simp : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * (n : ℝ) ^ α.v := by
    dsimp only at hfrob
    refine hfrob.trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _
      (a := ((1 - p) / p) ^ ((α.E.card : ℤ) - (α.edgeSupport.card : ℤ) -
        2 * ((α.edgeSupport \ α.edgeSupport).card : ℤ)) *
        (n : ℝ) ^ (α.v + (α.withSimpleEdges α.edgeSupport).isolatedVerts.card))
      fun S hS ↦ ?_) (by positivity)).trans_eq ?_
    · obtain ⟨hSpow, hScond⟩ := Finset.mem_filter.mp hS
      have hSeq : S = α.edgeSupport := Finset.Subset.antisymm (Finset.mem_powerset.mp hSpow)
        fun e he ↦ by
          by_contra heS
          rcases hScond e (Finset.mem_sdiff.mpr ⟨he, heS⟩) with h2 | hFe | ⟨T, hT, hTe⟩
          · have h1 := Multiset.nodup_iff_count_le_one.mp hE e; omega
          · exact hF e (Multiset.mem_toFinset.mp he) hFe
          · exact hQ T hT e (Multiset.mem_toFinset.mp he) hTe
      rw [hSeq]
    · have hrepl : ∀ (β : AugShape) (hβ : β = α),
          (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
            ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (((1 - p) / p) ^ ((α.E.card : ℤ) - (α.edgeSupport.card : ℤ) -
              2 * ((α.edgeSupport \ α.edgeSupport).card : ℤ)) *
              (n : ℝ) ^ (α.v + β.isolatedVerts.card)) =
          ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (n : ℝ) ^ α.v := by
        rintro _ rfl
        simp [hcard, hiso]
      exact hrepl (α.withSimpleEdges α.edgeSupport) hwith
  -- Bound `√(|U ∩ V|! * v^{v - |U ∩ V|}) / |Aut(α)| ≤ (D_SoS * v)^{v - |U ∩ V|}`:
  have haut_bound : Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
        (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card)) / (Fintype.card α.autGroup : ℝ) ≤
      ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
    have hUV_le_U : (α.U ∩ α.V).card ≤ α.U.card := Finset.card_le_card Finset.inter_subset_left
    have hD_UV : α.dormantVerts.card ≤ (α.U ∩ α.V).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hperm_ind : α.HasPermissibleIndicators := hperm.hasPermissibleIndicators
    have hfac_aut : (α.U ∩ α.V).card.factorial ≤
        D_SoS ^ ((α.U ∩ α.V).card - α.dormantVerts.card) * Fintype.card α.autGroup :=
      (AugShape.factorial_le_pow_mul_factorial hD_UV (hUV_le_U.trans hU)).trans
        (Nat.mul_le_mul_left _ (AugShape.card_dormant_factorial_le_aut hperm_ind))
    have hexp_le : (α.U ∩ α.V).card - α.dormantVerts.card ≤ α.v - (α.U ∩ α.V).card := by
      have h1 : (α.U ∩ α.V).card - α.dormantVerts.card =
          ((α.U ∩ α.V) \ α.dormantVerts).card :=
        (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm
      have h2 : ((α.U ∩ α.V) \ α.dormantVerts).card ≤ (Finset.univ \ (α.U ∪ α.V)).card :=
        hperm_ind.2
      have h3 : (Finset.univ \ (α.U ∪ α.V)).card ≤ (Finset.univ \ (α.U ∩ α.V)).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
          (Finset.inter_subset_left.trans Finset.subset_union_left))
      have h4 : (Finset.univ \ (α.U ∩ α.V)).card = α.v - (α.U ∩ α.V).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hDge1 : (1 : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hDS
    have hfac_ratio : Real.sqrt ((α.U ∩ α.V).card.factorial : ℝ) /
          (Fintype.card α.autGroup : ℝ) ≤ (D_SoS : ℝ) ^ (α.v - (α.U ∩ α.V).card) := by
      have hsq_le : Real.sqrt ((α.U ∩ α.V).card.factorial : ℝ) ≤
          ((α.U ∩ α.V).card.factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((α.U ∩ α.V).card.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        exact (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
      rw [div_le_iff₀ haut_pos]
      calc Real.sqrt ((α.U ∩ α.V).card.factorial : ℝ)
          ≤ ((α.U ∩ α.V).card.factorial : ℝ) := hsq_le
        _ ≤ (D_SoS : ℝ) ^ ((α.U ∩ α.V).card - α.dormantVerts.card) *
              (Fintype.card α.autGroup : ℝ) := by exact_mod_cast hfac_aut
        _ ≤ (D_SoS : ℝ) ^ (α.v - (α.U ∩ α.V).card) * (Fintype.card α.autGroup : ℝ) := by
            gcongr
    have hv_pow : Real.sqrt ((α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card)) ≤
        (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) := by
      by_cases hv0 : α.v = 0
      · simp [hv0]
      · have hv1 : (1 : ℝ) ≤ (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ α.v by omega))
        exact (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_div_right_comm, mul_pow]
    exact mul_le_mul hfac_ratio hv_pow (Real.sqrt_nonneg _) (by positivity)
  -- Combine `hfrob_simp` with the exact `(k, n, p)` exponent factorization:
  have hsqrt_pow : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → Real.sqrt (x ^ m) = (Real.sqrt x) ^ m := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih, pow_succ]
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
        (Fintype.card α.autGroup : ℝ) ≤
      (Real.sqrt (n : ℝ)) ^ α.v * ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
    have h1 := Real.sqrt_le_sqrt hfrob_simp
    rw [Real.sqrt_mul (by positivity), hsqrt_pow _ _ (Nat.cast_nonneg _)] at h1
    calc Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
            (Fintype.card α.autGroup : ℝ)
        ≤ (Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
            (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card)) * (Real.sqrt (n : ℝ)) ^ α.v) /
            (Fintype.card α.autGroup : ℝ) := div_le_div_of_nonneg_right h1 haut_pos.le
      _ = (Real.sqrt (n : ℝ)) ^ α.v *
            (Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
              (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card)) / (Fintype.card α.autGroup : ℝ)) := by ring
      _ ≤ (Real.sqrt (n : ℝ)) ^ α.v * ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) :=
          mul_le_mul_of_nonneg_left haut_bound (by positivity)
  have hbase_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hinv1p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt p * Real.sqrt 2 := by
    rw [← Real.sqrt_mul hp0.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ h1p]; nlinarith
  have hE_split : (Real.sqrt (p / (1 - p))) ^ α.E.card =
      (Real.sqrt (p / (1 - p))) ^ α.v *
        (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast _ α.v, ← zpow_add₀ hbase_pos.ne']
    congr 1; ring
  have hnp_split : (Real.sqrt (n : ℝ)) ^ α.v * (Real.sqrt p) ^ α.v =
      (Real.sqrt ((n : ℝ) * p)) ^ α.vertexExcess *
        (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
    rw [← mul_pow, ← Real.sqrt_mul hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_add (Real.sqrt_pos.mpr (mul_pos hn_pos hp0))]
    congr 1; simp only [AugShape.vertexExcess_eq]; ring
  have hk_comb : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt ((n : ℝ) * p)) ^ α.vertexExcess =
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess := by
    rw [← Real.mul_rpow (div_nonneg hk hn_pos.le) (Real.sqrt_nonneg _)]
    congr 1; ring
  calc ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
        Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
          (Fintype.card α.autGroup : ℝ)
      = ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
          (Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
            (Fintype.card α.autGroup : ℝ)) := by ring
    _ ≤ ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
          ((Real.sqrt (n : ℝ)) ^ α.v * ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card)) :=
        mul_le_mul_of_nonneg_left hsqrt_frob (by positivity)
    _ = (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
        rw [hE_split]; ring
    _ ≤ (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ α.v *
          (Real.sqrt p * Real.sqrt 2) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
        have hv_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinv1p α.v
        gcongr
    _ = ((k / (n : ℝ)) ^ α.vertexExcess * ((Real.sqrt (n : ℝ)) ^ α.v * (Real.sqrt p) ^ α.v)) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v * ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
        rw [mul_pow]; ring
    _ = (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          ((D_SoS : ℝ) * (α.v : ℝ)) ^ (α.v - (α.U ∩ α.V).card) := by
        rw [hnp_split, ← mul_assoc, hk_comb]

end Papers.arxiv_2111_09250
