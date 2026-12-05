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

public import Papers.arxiv_2111_09250.IntersectionCollapse
public import Papers.arxiv_2111_09250.MiddleBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Intersection Pattern Bounds (`psdness.tex` §6.8)

Core-regime per-pattern spectral-norm bounds and probability budget denominator for
`lem:intersection-terms` (`psdness.tex:1262-1269, 1668-1725`):

- `cFunction_le_core_or_triv`: uniform core upper bound on `cFunction` including trivial shapes.
- `pattern_E_card_le`: total Fourier edge bound `|E(τ)| ≤ 21 * E_sum` for collapsed chain patterns.
- `transport_activeLin`: transport of active linearizations from a collapsed pattern to its chain.
- `patDenom`, `patDenom_pos`, `sum_inv_patDenom_le_one`: per-pattern budget denominator whose
  inverse sum over all depth-`j` orbits is at most `1`.
- `intersection_core_pattern_single`: pointwise spectral-norm tail bound for a single collapsed
  intersection pattern whose middle factor lies in the core regime.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Core / Trivial `cFunction` Bound and Active-Linearization Transport -/

/-- Upper bound on `cFunction d D_V C 10 α` valid for BOTH trivial (`|nonABVerts| = 0`) and
core nontrivial `10`-sparse permissible shapes. -/
theorem cFunction_le_core_or_triv {d D_V C : ℕ} (hd : 1 ≤ d) (hC : 4 ≤ C) {α : AugShape}
    (hperm : α.IsPermissibleShape d) (hsp : α.IsSparse 10)
    (hcore : α.nonABVerts.card ≤ C * d ∨ α.E.card ≤ α.nonABVerts.card + C * d) :
    cFunction d D_V C 10 α ≤ 40 * (cBase d C) ^ α.vertexExcess := by
  by_cases hv0 : α.nonABVerts.card = 0
  · have h1 : cFunction d D_V C 10 α = 1 := by simp only [cFunction_eq]; simp [hv0]
    rw [h1]
    have hw_nn : 0 ≤ α.vertexExcess := le_trans (by positivity) α.vertexExcess_ge.2
    have hge1 : (1 : ℝ) ≤ (cBase d C) ^ α.vertexExcess :=
      Real.one_le_rpow (cBase_ge_one hd hC) hw_nn
    linarith
  · exact cFunction_le_core hd hC hperm hsp (by omega) hcore

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Helper: `a ^ x * b ^ (-y) ≤ 1` whenever `1 ≤ a ≤ b`, `0 ≤ y`, and `x ≤ y`. -/
private lemma sep_pow_cancel {a b x y : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hy : 0 ≤ y) (hxy : x ≤ y) :
    a ^ x * b ^ (-y) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  by_cases hx : 0 ≤ x
  · calc a ^ x * b ^ (-y)
        ≤ b ^ x * b ^ (-y) := by gcongr
      _ = b ^ (x + (-y)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ b ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      _ = 1 := Real.rpow_zero _
  · have h1 : a ^ x ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha (by linarith : x ≤ 0)).trans (by simp)
    have h2 : b ^ (-y) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith : -y ≤ 0)).trans (by simp)
    nlinarith [Real.rpow_nonneg ha0.le x, Real.rpow_nonneg hb0.le (-y)]

/-- Helper: `n ^ (m / 2) * √(2 p) ^ m = √(2 n p) ^ E * √(2 n p) ^ (-(E - m))`. -/
private lemma rpow_half_mul_sqrt_pow {n p E : ℝ} {m : ℕ} (hn : 0 < n) (hp : 0 < p) :
    n ^ ((m : ℝ) / 2) * (Real.sqrt (2 * p)) ^ m =
      (Real.sqrt (2 * n * p)) ^ E * (Real.sqrt (2 * n * p)) ^ (-(E - (m : ℝ))) := by
  have h2np : 0 < Real.sqrt (2 * n * p) := Real.sqrt_pos.mpr (by positivity)
  have h1 : n ^ ((m : ℝ) / 2) = (Real.sqrt n) ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring
  rw [h1, ← mul_pow, ← Real.sqrt_mul hn.le, show n * (2 * p) = 2 * n * p by ring,
    ← Real.rpow_natCast, ← Real.rpow_add h2np]
  congr 1; ring

/-- Helper: `((3 * D_V : ℕ) : ℝ) ^ (1 / (2 * (D_V : ℝ))) ≤ 3` for all `D_V ≥ 1`. -/
private lemma three_mul_DV_rpow_le_three {D_V : ℕ} (hDV : 1 ≤ D_V) :
    (((3 * D_V : ℕ) : ℝ)) ^ (1 / (2 * (D_V : ℝ))) ≤ 3 := by
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hnat : 3 * D_V ≤ 3 ^ (2 * D_V) := by
    induction D_V with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ k =>
        have hih := ih (by omega) (by positivity)
        have hpos : 1 ≤ 3 ^ (2 * (k + 1)) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 3 ^ (2 * (k + 1 + 1)) = 9 * 3 ^ (2 * (k + 1)) := by
          rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]; ring
        calc 3 * (k + 1 + 1) = 3 * (k + 1) + 3 := by omega
          _ ≤ 3 ^ (2 * (k + 1)) + 3 * 3 ^ (2 * (k + 1)) :=
              Nat.add_le_add hih (by omega)
          _ ≤ 9 * 3 ^ (2 * (k + 1)) := by omega
          _ = 3 ^ (2 * (k + 1 + 1)) := hpow.symm
  have hR : ((3 * D_V : ℕ) : ℝ) ≤ (3 : ℝ) ^ (2 * D_V) := by exact_mod_cast hnat
  calc (((3 * D_V : ℕ) : ℝ)) ^ (1 / (2 * (D_V : ℝ)))
      ≤ ((3 : ℝ) ^ (2 * D_V)) ^ (1 / (2 * (D_V : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)
    _ = (3 : ℝ) ^ (((2 * D_V : ℕ) : ℝ) * (1 / (2 * (D_V : ℝ)))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ = 3 := by
        have hexp : ((2 * D_V : ℕ) : ℝ) * (1 / (2 * (D_V : ℝ))) = 1 := by
          push_cast; field_simp [hDV_pos.ne']
        rw [hexp, Real.rpow_one]

/-- Helper: finite geometric tail bound `∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1`. -/
private lemma sum_inv_two_pow_succ_le_one (m : ℕ) :
    ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
  have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne]; ring
  rw [h1 m]
  have : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
  linarith

/-- Total Fourier edge count of a collapsed chain pattern `τ := P.toAugShape` satisfies
`|E(τ)| ≤ 21 * E_sum`. -/
theorem pattern_E_card_le {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    ((chainPermOrbitPattern orb).toAugShape.E.card : ℝ) ≤
      21 * ∑ i : Fin (2 * j + 1), (chainFactorShape O i).vertexExcess := by
  classical
  set α := chainFactorShape O
  set P := chainPermOrbitPattern orb
  have hprops := chainFactorShape_props O orb
  have hE_sum : P.toAugShape.E.card = ∑ i : Fin (2 * j + 1), (α i).E.card := by
    change (∑ i : Fin (2 * j + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card = _
    have hms : ∀ (s : Finset (Fin (2 * j + 1)))
        (f : Fin (2 * j + 1) → Multiset (NonDiagEdge P.toAugShape.v)),
        (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]
    trans (∑ i : Fin (2 * j + 1), ((α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card)
    · exact hms Finset.univ _
    · exact Finset.sum_congr rfl fun i _ ↦ Multiset.card_map ..
  rw [hE_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hperm, hsp, _, _⟩ := hprops.1 i
  have hinc : ((α i).edgeSupport \ (α i).nonABEdges).card ≤
      (Finset.univ \ ((α i).U ∪ (α i).V)).card := by
    rw [hperm.card_inc_edges_eq]
    calc (α i).disconnComps.card ≤ (α i).disconnVerts.card := by
          rw [AugShape.disconnComps_eq]; exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      _ ≤ (Finset.univ \ ((α i).U ∪ (α i).V)).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          have hnab := (Finset.mem_sdiff.mp hv).1
          have hnotc := (Finset.mem_sdiff.mp hv).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun huv ↦ hnotc ?_⟩
          refine Finset.mem_filter.mpr ⟨hnab, v, ?_, SimpleGraph.Reachable.rfl⟩
          exact Finset.mem_sdiff.mpr ⟨huv, (Finset.mem_sdiff.mp hnab).2⟩
  have heb := AugShape.edge_bound_single hperm.1 hsp hinc
  rw [show ((2 * 10 + 1 : ℕ) : ℝ) = 21 by norm_num] at heb
  exact heb

/-- Transport an active linearization `S ∈ τ.activeLinSet` along `ψ := chainPermOrbitEmbed`
to `E_lin := S.map (mapNonDiagEdgeEmb ψ)` inside `R := (augChainOfSk x₀.1.1 x₀.2).toRibbon`. -/
theorem transport_activeLin {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O})
    {S : Finset (NonDiagEdge (chainPermOrbitPattern orb).toAugShape.v)}
    (hS : S ∈ (chainPermOrbitPattern orb).toAugShape.activeLinSet) :
    let x₀ := chainPermOrbitRep orb
    let τ := (chainPermOrbitPattern orb).toAugShape
    let ψ := chainPermOrbitEmbed orb
    let R := (augChainOfSk x₀.1.1 x₀.2).toRibbon
    let E_lin := S.map (mapNonDiagEdgeEmb ψ)
    E_lin ⊆ R.edgeSupport ∧
    (R.edgeSupport \ E_lin).card = (τ.edgeSupport \ S).card ∧
    (∀ e ∈ R.edgeSupport \ E_lin, TouchesTwoChainFactors x₀.1.1 x₀.2 e) ∧
    (τ.withSimpleEdges S).isolatedVerts.card = (isolatedVertsOfEdgeSet R E_lin).card ∧
    ∀ T ∈ (τ.withSimpleEdges S).separators,
      let T_R := T.map ψ
      T_R ⊆ R.V ∧
      IsVertexSep (R.withEdges E_lin (by
        intro e he
        have hsub : S ⊆ τ.edgeSupport := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hR : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
        have hsupp : R.edgeSupport = τ.edgeSupport.map (mapNonDiagEdgeEmb ψ) := by
          ext ed; simp only [R, ← hR,
            AugShape.embed_E,
            AugRibbon.toRibbon_E, Ribbon.edgeSupport_eq,
            AugShape.edgeSupport_eq, Finset.mem_map, Multiset.mem_toFinset, Multiset.mem_map]
          rfl
        rw [hsupp]; exact Finset.map_subset_map.mpr hsub he)).simpleGraph R.A R.B T_R ∧
      mvsCard (graphOfEdgeSet E_lin) R.A R.B ≤ T.card ∧
      ((τ.withSimpleEdges S).sepEdges T).card =
        (E_lin.filter fun e ↦ ∀ x ∈ e.1, x ∈ T_R).card := by
  classical
  intro x₀ τ ψ R E_lin
  have hR : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hS_sub : S ⊆ τ.edgeSupport := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hS_drop := (Finset.mem_filter.mp hS).2
  have hV_eq : R.V = Finset.univ.map ψ := by
    change (augChainOfSk x₀.1.1 x₀.2).V = _; rw [← hR]; rfl
  have hA_eq : R.A = τ.U.map ψ := by
    change (augChainOfSk x₀.1.1 x₀.2).A = _; rw [← hR]; rfl
  have hB_eq : R.B = τ.V.map ψ := by
    change (augChainOfSk x₀.1.1 x₀.2).B = _; rw [← hR]; rfl
  have hE_eq : R.E = τ.E.map (mapNonDiagEdge ψ) := by
    change (augChainOfSk x₀.1.1 x₀.2).E = _; rw [← hR]; rfl
  have hF_eq : (augChainOfSk x₀.1.1 x₀.2).F_miss = τ.F_miss.map (mapNonDiagEdgeEmb ψ) := by
    rw [← hR]; rfl
  have hQ_eq : (augChainOfSk x₀.1.1 x₀.2).Q_quasi =
      τ.Q_quasi.map (fun Q ↦ Q.map (mapNonDiagEdgeEmb ψ)) := by rw [← hR]; rfl
  have hsupp_eq : R.edgeSupport = τ.edgeSupport.map (mapNonDiagEdgeEmb ψ) := by
    ext ed; simp only [Ribbon.edgeSupport_eq, AugShape.edgeSupport_eq, hE_eq, Finset.mem_map,
      Multiset.mem_toFinset, Multiset.mem_map]; rfl
  have hElin_sub : E_lin ⊆ R.edgeSupport := by
    rw [hsupp_eq]; exact Finset.map_subset_map.mpr hS_sub
  have hsdiff_eq : R.edgeSupport \ E_lin = (τ.edgeSupport \ S).map (mapNonDiagEdgeEmb ψ) := by
    rw [hsupp_eq, Finset.map_sdiff]
  have hsdiff_card : (R.edgeSupport \ E_lin).card = (τ.edgeSupport \ S).card := by
    rw [hsdiff_eq, Finset.card_map]
  have hdrop : ∀ e ∈ R.edgeSupport \ E_lin, TouchesTwoChainFactors x₀.1.1 x₀.2 e := by
    intro e he
    rw [hsdiff_eq] at he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    have hcond : 2 ≤ (augChainOfSk x₀.1.1 x₀.2).E.count (mapNonDiagEdgeEmb ψ e₀) ∨
        mapNonDiagEdgeEmb ψ e₀ ∈ (augChainOfSk x₀.1.1 x₀.2).F_miss ∨
        ∃ Q ∈ (augChainOfSk x₀.1.1 x₀.2).Q_quasi, mapNonDiagEdgeEmb ψ e₀ ∈ Q := by
      rcases hS_drop e₀ he₀ with h2 | hF | ⟨Q₀, hQ₀, heQ₀⟩
      · refine Or.inl ?_
        have hcnt : (augChainOfSk x₀.1.1 x₀.2).E.count (mapNonDiagEdge ψ e₀) = τ.E.count e₀ := by
          change R.E.count (mapNonDiagEdge ψ e₀) = τ.E.count e₀
          rw [hE_eq, Multiset.count_map_eq_count' _ _ (mapNonDiagEdge_injective ψ)]
        change 2 ≤ (augChainOfSk x₀.1.1 x₀.2).E.count (mapNonDiagEdge ψ e₀)
        rw [hcnt]; exact h2
      · exact Or.inr (Or.inl (hF_eq ▸ Finset.mem_map_of_mem _ hF))
      · exact Or.inr (Or.inr ⟨Q₀.map (mapNonDiagEdgeEmb ψ), hQ_eq ▸ Multiset.mem_map_of_mem _ hQ₀,
          Finset.mem_map_of_mem _ heQ₀⟩)
    have hx₀v := (chainPermOrbitRep_props orb).2.1
    exact activeLin_drop_touchesTwo (mem_validChainItems.mp hx₀v).1
      (mem_validChainItems.mp hx₀v).2.2.1 _
      (hsupp_eq ▸ Finset.mem_map_of_mem _ (Finset.mem_sdiff.mp he₀).1) hcond
  have hadj_iff : ∀ u v : Fin τ.v,
      (graphOfEdgeSet E_lin).Adj (ψ u) (ψ v) ↔
        (τ.withSimpleEdges S).toShape.simpleGraph.Adj u v := by
    intro u v
    have hR : (τ.withSimpleEdges S).toShape.simpleGraph.Adj u v ↔
        ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ S :=
      (@Shape.simpleGraph_adj (τ.withSimpleEdges S).toShape u v).trans
        ⟨fun ⟨h, he⟩ ↦ ⟨h, Finset.mem_val.mp he⟩, fun ⟨h, he⟩ ↦ ⟨h, Finset.mem_val.mpr he⟩⟩
    rw [hR]
    simp only [graphOfEdgeSet_adj, E_lin, Finset.mem_map]
    constructor
    · rintro ⟨hne, e₀, he₀S, hEq⟩
      have huv : u ≠ v := fun h ↦ hne (congrArg ψ h)
      refine ⟨huv, ?_⟩
      have hmk := mapNonDiagEdge_mk ψ huv
      exact (mapNonDiagEdge_injective ψ (hEq.trans hmk.symm)) ▸ he₀S
    · rintro ⟨huv, heS⟩
      exact ⟨fun h ↦ huv (ψ.injective h), ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, heS,
        mapNonDiagEdge_mk ψ huv⟩
  have hiso_eq : isolatedVertsOfEdgeSet R E_lin = (τ.withSimpleEdges S).isolatedVerts.map ψ := by
    let iso : Finset (Fin τ.v) := (τ.withSimpleEdges S).isolatedVerts
    have hiso_mem : ∀ u : Fin τ.v, u ∈ iso ↔ u ∉ τ.U ∧ u ∉ τ.V ∧ ∀ e ∈ S, u ∉ e.1 := fun u ↦ by
      change u ∈ (Finset.univ : Finset (Fin τ.v)).filter
        (fun x ↦ x ∉ τ.U ∧ x ∉ τ.V ∧ ∀ e ∈ S.val, x ∉ e.1) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_val]
    change isolatedVertsOfEdgeSet R E_lin = iso.map ψ
    ext x
    rw [mem_isolatedVertsOfEdgeSet, Finset.mem_map, hV_eq, hA_eq, hB_eq]
    constructor
    · rintro ⟨hxV, hnotA, hnotB, hiso⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxV
      refine ⟨u, (hiso_mem u).mpr ⟨fun hu ↦ hnotA (Finset.mem_map_of_mem ψ hu),
        fun hu ↦ hnotB (Finset.mem_map_of_mem ψ hu), fun e heS hu ↦ ?_⟩, rfl⟩
      have hex : ∃ a b : Fin τ.v, e.1 = s(a, b) := Quot.inductionOn e.1 fun ⟨a, b⟩ ↦ ⟨a, b, rfl⟩
      obtain ⟨a, b, hab⟩ := hex
      have hne : a ≠ b := by
        intro hEq; subst hEq; exact e.2 (by rw [hab]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have he_eq : e = ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext hab
      rw [hab, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact hiso (ψ b) ⟨fun h ↦ hne (ψ.injective h),
          by rw [← mapNonDiagEdge_mk ψ hne, ← he_eq]; exact Finset.mem_map_of_mem _ heS⟩
      · exact hiso (ψ a) ⟨fun h ↦ hne (ψ.injective h).symm, by
          have he_sw : e = ⟨s(u, a), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ :=
            Subtype.ext (by rw [hab, Sym2.eq_swap])
          rw [← mapNonDiagEdge_mk ψ hne.symm, ← he_sw]
          exact Finset.mem_map_of_mem _ heS⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hnotU, hnotV, hnoE⟩ := (hiso_mem u).mp hu
      refine ⟨Finset.mem_map_of_mem ψ (Finset.mem_univ u),
        fun hA ↦ ?_, fun hB ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨u', hu', hEq⟩ := Finset.mem_map.mp hA
        exact hnotU (ψ.injective hEq ▸ hu')
      · obtain ⟨u', hu', hEq⟩ := Finset.mem_map.mp hB
        exact hnotV (ψ.injective hEq ▸ hu')
      · obtain ⟨hne, he⟩ := hy
        obtain ⟨e₀, he₀S, hEq⟩ := Finset.mem_map.mp he
        have hmem : ψ u ∈ (mapNonDiagEdge ψ e₀).1 := by
          change ψ u ∈ (mapNonDiagEdgeEmb ψ e₀).1
          rw [hEq]
          exact Sym2.mem_mk_left (ψ u) y
        obtain ⟨u', hu', hψ⟩ := (mem_mapNonDiagEdge_iff ψ e₀ (ψ u)).mp hmem
        exact hnoE e₀ he₀S (ψ.injective hψ ▸ hu')
  have hiso_card : (τ.withSimpleEdges S).isolatedVerts.card =
    (isolatedVertsOfEdgeSet R E_lin).card := by
    rw [hiso_eq]; exact (Finset.card_map ψ).symm
  refine ⟨hElin_sub, hsdiff_card, hdrop, hiso_card, fun T hT ↦ ?_⟩
  set T_R := T.map ψ
  have hTR_V : T_R ⊆ R.V := by rw [hV_eq]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hTsep : IsVertexSep (τ.withSimpleEdges S).toShape.simpleGraph τ.U τ.V T :=
    (Finset.mem_filter.mp hT).2
  have hgraph_eq : (R.withEdges E_lin hElin_sub).simpleGraph = graphOfEdgeSet E_lin := by
    ext x y; simp [Ribbon.simpleGraph_adj]
  have hsep_R : IsVertexSep (graphOfEdgeSet E_lin) R.A R.B T_R := by
    intro a ha b hb w
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (hA_eq ▸ ha)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hB_eq ▸ hb)
    have hpull : ∀ {x y : Fin τ.v} (p : (graphOfEdgeSet E_lin).Walk (ψ x) (ψ y)),
        ∃ p' : (τ.withSimpleEdges S).toShape.simpleGraph.Walk x y,
          ∀ z ∈ p'.support, ψ z ∈ p.support := by
      intro x y p
      have haux : ∀ {a' b' : Fin n} (p : (graphOfEdgeSet E_lin).Walk a' b')
          (x' y' : Fin τ.v), ψ x' = a' → ψ y' = b' →
          ∃ p' : (τ.withSimpleEdges S).toShape.simpleGraph.Walk x' y',
            ∀ z ∈ p'.support, ψ z ∈ p.support := by
        intro a' b' p
        induction p with
        | nil =>
          intro x' y' hx' hy'
          have hxy : x' = y' := ψ.injective (hx'.trans hy'.symm)
          subst hxy
          exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
            have hz' : z = x' := List.mem_singleton.mp hz
            subst hz'; simp [hx']⟩
        | @cons a' c' b' hac' p' ih =>
          intro x' y' hx' hy'
          have hcV : c' ∈ R.V :=
            R.hE _ (Multiset.mem_toFinset.mp (hElin_sub hac'.2)) c' (Sym2.mem_mk_right _ c')
          obtain ⟨z', _, hz'⟩ := Finset.mem_map.mp (hV_eq ▸ hcV)
          have hxz : (τ.withSimpleEdges S).toShape.simpleGraph.Adj x' z' :=
            (hadj_iff x' z').mp (by rw [hx', hz']; exact hac')
          obtain ⟨q', hq'⟩ := ih z' y' hz' hy'
          refine ⟨SimpleGraph.Walk.cons hxz q', fun w hw ↦ ?_⟩
          change w ∈ x' :: q'.support at hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hx'.symm ▸ SimpleGraph.Walk.start_mem_support _
          · exact List.mem_cons_of_mem _ (hq' w hw')
      exact haux p x y rfl rfl
    obtain ⟨w', hw'⟩ := hpull w
    obtain ⟨z, hz, hzT⟩ := hTsep u hu v hv w'
    exact ⟨ψ z, hw' z hz, Finset.mem_map_of_mem ψ hzT⟩
  have hmvs_le : mvsCard (graphOfEdgeSet E_lin) R.A R.B ≤ T.card := by
    have h1 := mvsCard_le_card hsep_R
    exact h1.trans_eq (Finset.card_map (f := ψ) (s := (T : Finset (Fin τ.v))))
  have hsepE_eq : ((τ.withSimpleEdges S).sepEdges T).map (mapNonDiagEdgeEmb ψ) =
      E_lin.filter fun e ↦ ∀ x ∈ e.1, x ∈ T_R := by
    have hsupp_w : (τ.withSimpleEdges S).edgeSupport = S := by
      change S.val.toFinset = S
      ext e
      rw [Multiset.mem_toFinset, Finset.mem_val]
    let sepE : Finset (NonDiagEdge τ.v) := (τ.withSimpleEdges S).sepEdges T
    have hsepE_eq' : sepE = S.filter fun e ↦ ∀ x ∈ e.1, x ∈ T := by
      ext e
      have h1 : e ∈ sepE ↔ e ∈ (τ.withSimpleEdges S).edgeSupport ∧ ∀ x ∈ e.1, x ∈ T :=
        Finset.mem_filter
      have h2 : e ∈ S.filter (fun e ↦ ∀ x ∈ e.1, x ∈ T) ↔ e ∈ S ∧ ∀ x ∈ e.1, x ∈ T :=
        Finset.mem_filter
      rw [h1, h2, hsupp_w]
      exact Iff.rfl
    change sepE.map (mapNonDiagEdgeEmb ψ) = E_lin.filter fun e ↦ ∀ x ∈ e.1, x ∈ T_R
    rw [hsepE_eq']
    ext ed
    simp only [Finset.mem_map, Finset.mem_filter, E_lin]
    constructor
    · rintro ⟨e₀, ⟨he₀S, he₀T⟩, rfl⟩
      refine ⟨⟨e₀, he₀S, rfl⟩, fun x hx ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := (mem_mapNonDiagEdge_iff ψ e₀ x).mp hx
      exact Finset.mem_map_of_mem ψ (he₀T u hu)
    · rintro ⟨⟨e₀, he₀S, rfl⟩, hT_ed⟩
      refine ⟨e₀, ⟨he₀S, fun u hu ↦ ?_⟩, rfl⟩
      have hψu : ψ u ∈ (mapNonDiagEdge ψ e₀).1 :=
        (mem_mapNonDiagEdge_iff ψ e₀ (ψ u)).mpr ⟨u, hu, rfl⟩
      obtain ⟨w, hw, hEq⟩ := Finset.mem_map.mp (hT_ed (ψ u) hψu)
      exact (ψ.injective hEq) ▸ hw
  refine ⟨hTR_V, hgraph_eq.symm ▸ hsep_R, hmvs_le, ?_⟩
  rw [← hsepE_eq]; exact (Finset.card_map (mapNonDiagEdgeEmb ψ)).symm

/-! ### Inner Supremum & Pointwise Core Bound (`intersection_core_pattern_single`) -/

/-- Helper: inner supremum bound over all active linearizations `S ∈ τ.activeLinSet` and
separators `T ∈ (τ.withSimpleEdges S).separators` for a collapsed chain pattern `τ =
  P.toAugShape`. -/
private lemma intersection_core_sup_bound {n d D_V C j : ℕ} {k p : ℝ}
    (hn : 1 ≤ n) (hDV : 1 ≤ D_V) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p) (hk : 0 ≤ k)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    let x₀ := chainPermOrbitRep orb
    let P := chainPermOrbitPattern orb
    let τ := P.toAugShape
    let E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
    (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card *
      (Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
        let β := τ.withSimpleEdges S
        Finset.sup' β.separators β.separators_nonempty fun T ↦
          (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ τ.vertexExcess *
            (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^
              ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                ((β.sepEdges T).card : ℤ))) ≤
      (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
  classical
  intro x₀ P τ E_sum
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have h2np_pos : 0 < Real.sqrt (2 * (n : ℝ) * p) := Real.sqrt_pos.mpr (by positivity)
  have h2np_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
    rw [Real.one_le_sqrt]; linarith
  have h5DV_ge1 : (1 : ℝ) ≤ 5 * (D_V : ℝ) := by
    have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
    linarith
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup' τ.activeLinSet_nonempty fun S ↦
    let β := τ.withSimpleEdges S
    Finset.sup' β.separators β.separators_nonempty fun T ↦
      (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ τ.vertexExcess *
        (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
        (Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
            ((β.sepEdges T).card : ℤ))
  rw [hSmax]
  set β := τ.withSimpleEdges S
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_mem_eq_sup' β.separators_nonempty fun T ↦
    (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ τ.vertexExcess *
      (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
      (Real.sqrt ((1 - p) / p)) ^
        ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
          ((β.sepEdges T).card : ℤ))
  rw [hTmax]
  -- Transport `S, T` to `R := (augChainOfSk x₀.1.1 x₀.2).toRibbon`!
  obtain ⟨hElin_sub, hsdiff_card, hdrop, hiso_card, hT_tr⟩ := transport_activeLin O orb hS
  obtain ⟨hTR_V, hsep_R, hmvs_le, hsepE_eq⟩ := hT_tr T hT
  set ψ := chainPermOrbitEmbed orb
  set R := (augChainOfSk x₀.1.1 x₀.2).toRibbon
  set E_lin := S.map (mapNonDiagEdgeEmb ψ)
  set T_R := T.map ψ
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hx₀v
  have hR_eq : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hRv_eq : R.V.card = τ.v := by
    have : R.V = Finset.univ.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).V = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hRA_eq : R.A.card = τ.U.card := by
    have : R.A = τ.U.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).A = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hRB_eq : R.B.card = τ.V.card := by
    have : R.B = τ.V.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).B = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hT_le_v : T.card ≤ τ.v := by
    simpa [β, Fintype.card_fin] using Finset.card_le_univ T
  have hconn := aug_chain_connected hval hU
  -- Charging lemma: `(τ.v - T.card) + |I_β| ≤ (|S| - |E_β(T)|) + 2 |E_ph|`!
  have hcharge : (τ.v - T.card) + β.isolatedVerts.card ≤
      (S.card - (β.sepEdges T).card) + 2 * (τ.edgeSupport \ S).card := by
    have hch := intersection_charging_lemma R hconn hElin_sub hTR_V hsep_R
    have hRV_diff : (R.V \ T_R).card = τ.v - T.card := by
      rw [Finset.card_sdiff_of_subset hTR_V, hRv_eq]
      congr 1
      exact Finset.card_map (f := ψ) (s := (T : Finset (Fin τ.v)))
    have hI_eq : @Finset.filter _
        (fun v ↦ ∀ u : Fin n, ¬(R.withEdges E_lin hElin_sub).simpleGraph.Adj v u)
        (Classical.decPred _) (R.V \ (R.A ∪ R.B)) =
        isolatedVertsOfEdgeSet R E_lin := by
      ext v
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ v]
      simp only [mem_isolatedVertsOfEdgeSet, Finset.mem_sdiff, Finset.mem_union,
        not_or, Ribbon.simpleGraph_adj, Ribbon.withEdges_E,
        graphOfEdgeSet_adj, Finset.mem_val]
      tauto
    have hE_diff : (E_lin.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T_R).card =
        S.card - (β.sepEdges T).card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := E_lin) (p := fun e : NonDiagEdge n ↦ ∀ x ∈ e.1, x ∈ T_R)
      have hsepE' : (β.sepEdges T).card = (E_lin.filter fun e ↦ ∀ x ∈ e.1, x ∈ T_R).card :=
        hsepE_eq
      have hElin_c : E_lin.card = S.card := Finset.card_map _
      rw [← hsepE', hElin_c] at htot
      omega
    dsimp only at hch
    rw [hRV_diff, hI_eq, ← hiso_card, hE_diff, hsdiff_card] at hch
    exact hch
  have hsepE_le_S : (β.sepEdges T).card ≤ S.card := by
    rw [hsepE_eq]; exact (Finset.card_filter_le _ _).trans (by simp [E_lin])
  -- Combine `√(p/(1-p))^{|E(τ)|} * √((1-p)/p)^{|E(τ)| - |S| - 2|E_ph| + |E_β(T)|}`:
  have hsqrt_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hsqrt_inv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE_cancel : (Real.sqrt (p / (1 - p))) ^ τ.E.card *
        (Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
            ((β.sepEdges T).card : ℤ)) ≤
      (Real.sqrt (2 * p)) ^ (τ.v - T.card + β.isolatedVerts.card) := by
    have hz : ((τ.E.card : ℤ) - ((τ.E.card : ℤ) - (S.card : ℤ) -
          2 * ((τ.edgeSupport \ S).card : ℤ) + ((β.sepEdges T).card : ℤ))) =
        (((S.card - (β.sepEdges T).card) + 2 * (τ.edgeSupport \ S).card : ℕ) : ℤ) := by
      omega
    have h1 : (Real.sqrt (p / (1 - p))) ^ τ.E.card *
          (Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
              ((β.sepEdges T).card : ℤ)) =
        (Real.sqrt (p / (1 - p))) ^
          ((S.card - (β.sepEdges T).card) + 2 * (τ.edgeSupport \ S).card) := by
      rw [hsqrt_inv, _root_.inv_zpow', ← zpow_natCast, ← zpow_add₀ hsqrt_pos.ne',
        show ((τ.E.card : ℤ) + -((τ.E.card : ℤ) - (S.card : ℤ) -
          2 * ((τ.edgeSupport \ S).card : ℤ) + ((β.sepEdges T).card : ℤ))) =
          (((S.card - (β.sepEdges T).card) + 2 * (τ.edgeSupport \ S).card : ℕ) : ℤ) by omega,
        zpow_natCast]
    rw [h1]
    exact (pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le_1 hcharge).trans
      (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2p _)
  -- Menger tradeoff: compare `τ.v - T.card + |I_β|` with `E_sum`!
  have htr := aug_chain_tradeoff_lin_nat hval hU hElin_sub hdrop
  have hEx_eq := chainVertexExcessSum_eq hval
  have hbd_mono := validMidIntChainSk_bd_mono hval
  have hT₀sk := (isValidMidIntChainSk_pieces hval).1
  have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
  have hvab := augChainOfSk_vab x₀.1.1 (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
    (congrArg Ribbon.B hsk)
  have hRA_chain : R.A = (chainRibbon x₀.1.1 x₀.1.2).A := hvab.2.1
  have hRB_chain : R.B = (chainRibbon x₀.1.1 x₀.1.2).B := hvab.2.2
  set sTP := mvsCard (graphOfEdgeSet E_lin) R.A R.B
  set E_d : ℝ := E_sum - ((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ)
  set δ_T : ℝ := (T.card : ℝ) - ((τ.U.card + τ.V.card : ℕ) : ℝ) / 2
  have htr_R : ((τ.v + β.isolatedVerts.card + chainPairBdSum x₀.1.1 + x₀.1.2.A.card : ℕ) : ℝ) ≤
      ((x₀.1.2.V.card + chainPairVertSum x₀.1.1 + sTP : ℕ) : ℝ) := by
    rw [← hRv_eq, hiso_card]; exact_mod_cast htr
  have hEd_lb : (((τ.U.card + τ.V.card : ℕ) : ℝ) / 2 - (x₀.1.2.A.card : ℝ)) +
      ((T.card : ℝ) - (sTP : ℝ)) ≤ E_d := by
    have hsub_cast : ((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) =
        (τ.v : ℝ) - (T.card : ℝ) + (β.isolatedVerts.card : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hT_le_v]
    dsimp only [E_d, E_sum]
    rw [hEx_eq, ← hRA_chain, ← hRB_chain, hRA_eq, hRB_eq, hsub_cast]
    push_cast at htr_R ⊢
    linarith
  have hEd_nn : 0 ≤ E_d := by
    have h1 : (x₀.1.2.A.card : ℝ) ≤ (τ.U.card : ℝ) := by
      rw [← hRA_eq, hRA_chain]; exact_mod_cast hbd_mono.2.1
    have h2 : (x₀.1.2.A.card : ℝ) ≤ (τ.V.card : ℝ) := by
      rw [← hRB_eq, hRB_chain]; exact_mod_cast hbd_mono.2.2
    have h3 : (sTP : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hmvs_le
    push_cast at hEd_lb
    linarith
  have hδT_le_Ed : δ_T ≤ E_d := by
    have h1 : (x₀.1.2.A.card : ℝ) ≤ (τ.U.card : ℝ) := by
      rw [← hRA_eq, hRA_chain]; exact_mod_cast hbd_mono.2.1
    have h2 : (x₀.1.2.A.card : ℝ) ≤ (τ.V.card : ℝ) := by
      rw [← hRB_eq, hRB_chain]; exact_mod_cast hbd_mono.2.2
    have hs1 : (sTP : ℝ) ≤ (τ.U.card : ℝ) := by
      rw [← hRA_eq]; exact_mod_cast mvsCard_le_left _ _ _
    have hs2 : (sTP : ℝ) ≤ (τ.V.card : ℝ) := by
      rw [← hRB_eq]; exact_mod_cast mvsCard_le_right _ _ _
    dsimp only [δ_T]
    push_cast at hEd_lb ⊢
    linarith
  have hcancel : (5 * (D_V : ℝ)) ^ δ_T * (Real.sqrt (2 * (n : ℝ) * p)) ^ (-E_d) ≤ 1 :=
    sep_pow_cancel h5DV_ge1 hsep_cancel hEd_nn hδT_le_Ed
  have hcomb : (τ.sepCombExp T : ℝ) = τ.vertexExcess + δ_T := by
    have hTsep : IsVertexSep β.toShape.simpleGraph τ.U τ.V T := (Finset.mem_filter.mp hT).2
    exact sepCombExp_eq_vertexExcess_add β hTsep
  have h5DV_split : (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) =
      (5 * (D_V : ℝ)) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ δ_T := by
    rw [← Real.rpow_natCast, hcomb, Real.rpow_add (by positivity)]
  have hn_comb : (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * p)) ^ (τ.v - T.card + β.isolatedVerts.card) =
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ (-E_d) :=
    rpow_half_mul_sqrt_pow hn_pos hp0
  calc (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card *
        ((n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ τ.vertexExcess *
          (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
              ((β.sepEdges T).card : ℤ)))
      = (k / (n : ℝ)) ^ E_sum * (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
          (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
          ((Real.sqrt (p / (1 - p))) ^ τ.E.card *
            (Real.sqrt ((1 - p) / p)) ^
              ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                ((β.sepEdges T).card : ℤ))) := by ring
    _ ≤ (k / (n : ℝ)) ^ E_sum * (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
          (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (2 * p)) ^ (τ.v - T.card + β.isolatedVerts.card) :=
        mul_le_mul_of_nonneg_left hE_cancel (by positivity)
    _ = (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
          ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) *
          ((5 * (D_V : ℝ)) ^ δ_T * (Real.sqrt (2 * (n : ℝ) * p)) ^ (-E_d)) := by
        rw [mul_assoc _ ((n : ℝ) ^ _), hn_comb, h5DV_split]; ring
    _ ≤ (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
          ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) * 1 :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
        rw [mul_one, ← Real.mul_rpow (div_nonneg hk hn_pos.le) h2np_pos.le, div_mul_eq_mul_div]

/-- Per-pattern budget denominator `patDenom`:
`(3 d)^{2j+1} * (∏_i c(α_i)) * 2^{k_i + 1} * (4 d)^{E_sum} * (3 D_V)^{k_i}`. -/
@[expose]
noncomputable def patDenom {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) : ℝ :=
  let α := chainFactorShape O
  let P := chainPermOrbitPattern orb
  let E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
  (3 * (d : ℝ)) ^ (2 * j + 1) *
    (∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i)) *
    (2 : ℝ) ^ (P.numIntersections + 1) *
    (4 * (d : ℝ)) ^ E_sum *
    (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections

/-- Formula for `patDenom`. -/
theorem patDenom_eq {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    patDenom O orb =
      (3 * (d : ℝ)) ^ (2 * j + 1) *
        (∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (chainFactorShape O i)) *
        (2 : ℝ) ^ ((chainPermOrbitPattern orb).numIntersections + 1) *
        (4 * (d : ℝ)) ^ (∑ i : Fin (2 * j + 1), (chainFactorShape O i).vertexExcess) *
        (((3 * D_V : ℕ) : ℝ)) ^ (chainPermOrbitPattern orb).numIntersections := rfl

/-- `patDenom O orb > 0` whenever `1 ≤ d`, `1 ≤ D_V`, `1 ≤ C`. -/
theorem patDenom_pos {n d D_V C j : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 1 ≤ C)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) : 0 < patDenom O orb := by
  unfold patDenom
  have hprod : 0 < ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (chainFactorShape O i) :=
    Finset.prod_pos fun i _ ↦ cFunction_pos hd hDV (by omega) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDV_pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
  positivity

/-- Sum of `(patDenom O orb)⁻¹` over all `(O, orb)` at depth `j` is at most `1`. -/
theorem sum_inv_patDenom_le_one {n d D_V C j : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) :
    ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
      ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹ ≤ 1 := by
  classical
  have hO_bound : ∀ O : {O // O ∈ chainFactorOrbits n d D_V C j},
      ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹ ≤
        ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
          ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹ := by
    intro O
    set α := chainFactorShape O
    set C_prod := ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i)
    set E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
    have hC_pos : 0 < C_prod := Finset.prod_pos fun i _ ↦ cFunction_pos hd hDV (by omega) _
    have hmaps : ∀ orb ∈ (chainPermOrbits O).attach,
        (chainPermOrbitPattern orb).numIntersections ∈ Finset.range (3 * D_V + 1) := fun orb _ ↦ by
      have hgl : Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V :=
        (chainFactorShape_props O orb).2.2.2.1
      have hle : (chainPermOrbitPattern orb).numIntersections ≤
          Fintype.card (AugIntersectionPattern.GluedVerts α) := Nat.sub_le ..
      exact Finset.mem_range.mpr (by omega)
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (chainPermOrbits O).attach) (t := Finset.range (3 * D_V + 1))
      (g := fun orb ↦ (chainPermOrbitPattern orb).numIntersections) hmaps
      (fun orb ↦ (patDenom O orb)⁻¹)
    rw [← hfib]
    have hk_bound : ∀ k ∈ Finset.range (3 * D_V + 1),
        ∑ orb ∈ (chainPermOrbits O).attach.filter
            (fun orb ↦ (chainPermOrbitPattern orb).numIntersections = k), (patDenom O orb)⁻¹ ≤
          ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ := by
      intro k _
      let S_k := (chainPermOrbits O).attach.filter
        fun orb ↦ (chainPermOrbitPattern orb).numIntersections = k
      by_cases hne : S_k.Nonempty
      · obtain ⟨orb₀, horb₀⟩ := hne
        have hprops := chainFactorShape_props O orb₀
        let Pset := S_k.image chainPermOrbitPattern
        have hinj : Set.InjOn chainPermOrbitPattern (S_k : Set {orb // orb ∈ chainPermOrbits O}) :=
          fun o₁ _ o₂ _ hEq ↦
            chainPermOrbits_patterns_nonequiv
              (by rw [hEq]; exact AugIntersectionPattern.patternEquiv_refl _)
        have hPcard : S_k.card = Pset.card := (Finset.card_image_of_injOn hinj).symm
        have hcnt := AugIntersectionPattern.count_nonequivalent_intersection_patterns
          (D_SoS := d) (D_V := D_V) (k := k) hd hprops.2.2.1
          (fun i ↦ (hprops.1 i).2.2.1)
          (fun i ↦ (hprops.1 i).1.2.1)
          (fun i ↦ (hprops.1 i).1.2.2.1)
          hprops.2.2.2.1 Pset
          (fun P hP ↦ by
            obtain ⟨orb, horb, rfl⟩ := Finset.mem_image.mp hP
            exact (Finset.mem_filter.mp horb).2)
          (fun P₁ h₁ P₂ h₂ heq ↦ by
            obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp h₁
            obtain ⟨o₂, _, rfl⟩ := Finset.mem_image.mp h₂
            rw [chainPermOrbits_patterns_nonequiv heq])
        have hSk_le : (S_k.card : ℝ) ≤ (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          rw [hPcard]
          simpa only [E_sum, AugShape.vertexExcess_eq] using hcnt
        have hconst : ∀ orb ∈ S_k, (patDenom O orb)⁻¹ =
            (((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
              ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹ := fun orb horb ↦ by
          have hk_eq : (chainPermOrbitPattern orb).numIntersections = k :=
            (Finset.mem_filter.mp horb).2
          unfold patDenom
          dsimp only
          rw [hk_eq]
          simp only [_root_.mul_inv_rev]
          ring
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hNpos : 0 < (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
          positivity
        calc (S_k.card : ℝ) * ((((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ *
                ((2 : ℝ) ^ (k + 1))⁻¹) *
              ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹)
            = (((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
                ((S_k.card : ℝ) * ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹) := by
              ring
          _ ≤ (((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← div_eq_mul_inv, div_le_one hNpos]
              exact hSk_le
          _ = _ := mul_one _
      · change ∑ orb ∈ S_k, (patDenom O orb)⁻¹ ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    calc ∑ k ∈ Finset.range (3 * D_V + 1), _
        ≤ ∑ k ∈ Finset.range (3 * D_V + 1),
            ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ :=
          Finset.sum_le_sum hk_bound
      _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ *
            ∑ k ∈ Finset.range (3 * D_V + 1), ((2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * C_prod⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_succ_le_one _) (by positivity)
      _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
            ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (α i))⁻¹ := by
          rw [mul_one, Finset.prod_inv_distrib]
  calc ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
        ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹
      ≤ ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
          ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
            ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹ :=
        Finset.sum_le_sum fun O _ ↦ hO_bound O
    _ = ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ *
          ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
            ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ ((3 * (d : ℝ)) ^ (2 * j + 1))⁻¹ * (3 * (d : ℝ)) ^ (2 * j + 1) :=
        mul_le_mul_of_nonneg_left (sum_chainFactorOrbits_inv_cProd_le hd hDV hC) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        positivity)

/-- Helper: pure algebraic product inequality for the core-regime single-pattern bound. -/
private lemma core_pattern_algebra {d D_V j k_i : ℕ} {ε M_m B_c K_dec E_sum w_τ : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMm : 1 ≤ M_m) (hBc : 1 ≤ B_c) (hK_nn : 0 ≤ K_dec)
    (hEw : E_sum = w_τ + (k_i : ℝ)) (hw_nn : 0 ≤ w_τ)
    (hE_half : (j : ℝ) / 2 ≤ E_sum)
    (hdecay : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * B_c ^ 2 * (5 * (D_V : ℝ)) * K_dec) ≤ 1) :
    (16 * (d : ℝ)) *
      ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
      ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
      (2 * ((2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
          ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
          (((3 * D_V : ℕ) : ℝ)) ^ k_i)) ^ (1 / (2 * (D_V : ℝ))) *
        (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
        (4 : ℝ) ^ w_τ * (5 * (D_V : ℝ)) ^ w_τ * K_dec ^ E_sum) ≤ 1 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDV_ge1 : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
  have hE_ge_half : (1 / 2 : ℝ) ≤ E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hE_nn : 0 ≤ E_sum := by linarith
  have h2j1_le : ((2 * j + 1 : ℕ) : ℝ) ≤ 6 * E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast; linarith
  have hki_le : (k_i : ℝ) ≤ E_sum := by linarith
  have hw_le : w_τ ≤ E_sum := by
    have : (0 : ℝ) ≤ (k_i : ℝ) := Nat.cast_nonneg k_i
    linarith
  have hinv_le1 : 1 / (2 * (D_V : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  -- Bound the `(1 / (2 * D_V))`-th root piece cleanly:
  set A_base : ℝ := ((120 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) * B_c
  have hA_ge1 : (1 : ℝ) ≤ A_base := by
    dsimp only [A_base]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)) hBc
  have h120_pow : (3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) ≤
      ((120 * (d : ℝ)) ^ 6) ^ E_sum := by
    rw [← mul_pow, show 3 * (d : ℝ) * 40 = 120 * (d : ℝ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast (120 * (d : ℝ)) 6,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h240_pow : (3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1) ≤
      ((240 * (d : ℝ)) ^ 6) ^ E_sum := by
    rw [← mul_pow, ← mul_pow, show 3 * (d : ℝ) * 40 * 2 = 240 * (d : ℝ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast (240 * (d : ℝ)) 6,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h2k_pow : (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum ≤ (8 * (d : ℝ)) ^ E_sum := by
    have h1 : (2 : ℝ) ^ k_i ≤ (2 : ℝ) ^ E_sum := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
    calc (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum
        ≤ (2 : ℝ) ^ E_sum * (4 * (d : ℝ)) ^ E_sum := by gcongr
      _ = (8 * (d : ℝ)) ^ E_sum := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have hroot_le : ((2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
        ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
        (((3 * D_V : ℕ) : ℝ)) ^ k_i)) ^ (1 / (2 * (D_V : ℝ))) ≤
      ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) ^ E_sum * A_base ^ E_sum * (3 : ℝ) ^ E_sum := by
    have hinner : (2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
          ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
          (((3 * D_V : ℕ) : ℝ)) ^ k_i) ≤
        (4 * (d : ℝ) / ε) * A_base ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i := by
      have hre : (2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
            ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
            (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ k_i) =
          (4 * (d : ℝ) / ε) *
            (((3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1)) *
              ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) * B_c ^ E_sum) *
            (((3 * D_V : ℕ) : ℝ)) ^ k_i := by rw [pow_succ]; ring
      rw [hre]
      have hAb : ((3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1)) *
            ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) * B_c ^ E_sum ≤ A_base ^ E_sum := by
        calc _ ≤ ((120 * (d : ℝ)) ^ 6) ^ E_sum * (8 * (d : ℝ)) ^ E_sum * B_c ^ E_sum := by gcongr
          _ = A_base ^ E_sum := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    have hDV_root : ((((3 * D_V : ℕ) : ℝ)) ^ k_i) ^ (1 / (2 * (D_V : ℝ))) ≤ (3 : ℝ) ^ E_sum := by
      calc ((((3 * D_V : ℕ) : ℝ)) ^ k_i) ^ (1 / (2 * (D_V : ℝ)))
          = ((((3 * D_V : ℕ) : ℝ)) ^ (1 / (2 * (D_V : ℝ)))) ^ k_i := by
            rw [← Real.rpow_natCast (((3 * D_V : ℕ) : ℝ)) k_i,
              ← Real.rpow_mul (by positivity), mul_comm (k_i : ℝ),
              Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ (3 : ℝ) ^ k_i := pow_le_pow_left₀ (by positivity) (three_mul_DV_rpow_le_three hDV) k_i
        _ ≤ (3 : ℝ) ^ E_sum := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
    have hA_root : (A_base ^ E_sum) ^ (1 / (2 * (D_V : ℝ))) ≤ A_base ^ E_sum := by
      rw [← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hA_ge1 (by nlinarith)
    have h4d_ge1 : (1 : ℝ) ≤ 4 * (d : ℝ) / ε := by
      rw [one_le_div hε]; linarith
    have hε_root : (4 * (d : ℝ) / ε) ^ (1 / (2 * (D_V : ℝ))) ≤
        ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) ^ E_sum := by
      rw [← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le h4d_ge1 ?_
      have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
      calc 1 / (2 * (D_V : ℝ)) = (1 / (D_V : ℝ)) * (1 / 2) := by ring
        _ ≤ (1 / (D_V : ℝ)) * E_sum := mul_le_mul_of_nonneg_left hE_ge_half (by positivity)
    calc _ ≤ ((4 * (d : ℝ) / ε) * A_base ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) ^
            (1 / (2 * (D_V : ℝ))) := Real.rpow_le_rpow (by positivity) hinner (by positivity)
      _ = (4 * (d : ℝ) / ε) ^ (1 / (2 * (D_V : ℝ))) *
            (A_base ^ E_sum) ^ (1 / (2 * (D_V : ℝ))) *
            ((((3 * D_V : ℕ) : ℝ)) ^ k_i) ^ (1 / (2 * (D_V : ℝ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) ^ E_sum * A_base ^ E_sum * (3 : ℝ) ^ E_sum := by
          gcongr
  have h5DV_comb : (((3 * D_V : ℕ) : ℝ)) ^ k_i * (5 * (D_V : ℝ)) ^ w_τ ≤
      (5 * (D_V : ℝ)) ^ E_sum := by
    have h35 : ((3 * D_V : ℕ) : ℝ) ≤ 5 * (D_V : ℝ) := by push_cast; linarith
    calc (((3 * D_V : ℕ) : ℝ)) ^ k_i * (5 * (D_V : ℝ)) ^ w_τ
        ≤ (5 * (D_V : ℝ)) ^ k_i * (5 * (D_V : ℝ)) ^ w_τ := by gcongr
      _ = (5 * (D_V : ℝ)) ^ E_sum := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), hEw, add_comm]
  have h64d : 16 * (d : ℝ) * 4 ≤ ((64 * (d : ℝ)) ^ 2) ^ E_sum := by
    rw [show 16 * (d : ℝ) * 4 = 64 * (d : ℝ) by ring,
      ← Real.rpow_natCast (64 * (d : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    conv_lhs => rw [← Real.rpow_one (64 * (d : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h4w : (4 : ℝ) ^ w_τ ≤ (4 : ℝ) ^ E_sum :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_le
  have hconst_le : (64 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
        A_base * 3 * (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 * 4 ≤
      2 ^ 140 * (d : ℝ) ^ 18 * B_c := by
    dsimp only [A_base]
    have hcoef : (64 : ℝ) ^ 2 * 240 ^ 6 * 8 * 120 ^ 6 * 8 * 3 * 2 ^ 21 * 4 ≤ 2 ^ 140 := by
      norm_num
    have hre : (64 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
          (((120 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) * B_c) * 3 * (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 * 4 =
        ((64 : ℝ) ^ 2 * 240 ^ 6 * 8 * 120 ^ 6 * 8 * 3 * 2 ^ 21 * 4) * (d : ℝ) ^ 18 * B_c := by
      ring
    rw [hre]; gcongr
  have hre_lhs : (16 * (d : ℝ)) *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
        ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
        (2 * ((2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
            ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
            (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ k_i)) ^ (1 / (2 * (D_V : ℝ))) *
          (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
          (4 : ℝ) ^ w_τ * (5 * (D_V : ℝ)) ^ w_τ * K_dec ^ E_sum) =
      (16 * (d : ℝ) * 4) *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1)) *
        ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) *
        (((2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
          ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum *
          (((3 * D_V : ℕ) : ℝ)) ^ k_i)) ^ (1 / (2 * (D_V : ℝ)))) *
        (((3 * D_V : ℕ) : ℝ) ^ k_i * (5 * (D_V : ℝ)) ^ w_τ) *
        (4 : ℝ) ^ w_τ * B_c ^ E_sum * M_m ^ (2 * E_sum) *
        (2 : ℝ) ^ (21 * E_sum) * (d : ℝ) ^ (2 * E_sum) * K_dec ^ E_sum := by
    rw [pow_succ (2 : ℝ) k_i]; ring
  rw [hre_lhs]
  calc _ ≤ (((64 * (d : ℝ)) ^ 2) ^ E_sum) *
          (((240 * (d : ℝ)) ^ 6) ^ E_sum) *
          ((8 * (d : ℝ)) ^ E_sum) *
          (((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) ^ E_sum * A_base ^ E_sum * (3 : ℝ) ^ E_sum) *
          ((5 * (D_V : ℝ)) ^ E_sum) *
          (4 : ℝ) ^ E_sum * B_c ^ E_sum * (M_m ^ 2) ^ E_sum *
          ((2 : ℝ) ^ 21) ^ E_sum * ((d : ℝ) ^ 2) ^ E_sum * K_dec ^ E_sum := by
        have hM2 : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
          rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
        have h221 : (2 : ℝ) ^ (21 * E_sum) = ((2 : ℝ) ^ 21) ^ E_sum := by
          rw [← Real.rpow_natCast (2 : ℝ) 21, ← Real.rpow_mul (by positivity)]; push_cast; rfl
        have hd2 : (d : ℝ) ^ (2 * E_sum) = ((d : ℝ) ^ 2) ^ E_sum := by
          rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
        rw [hM2, h221, hd2]
        gcongr
    _ = (((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
          ((64 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
            A_base * 3 * (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 * 4) *
          B_c * M_m ^ 2 * (5 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ (((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
          (2 ^ 140 * (d : ℝ) ^ 18 * B_c) *
          B_c * M_m ^ 2 * (5 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
        gcongr
    _ = (((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
          (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * B_c ^ 2 * (5 * (D_V : ℝ)) * K_dec)) ^ E_sum := by
        congr 1; ring
    _ ≤ 1 := Real.rpow_le_one (by positivity) hdecay hE_nn

/-- **Pointwise core bound (`lem:intersection-terms`, core middle factor)**:
for any `1 ≤ j ≤ 2 d`, `O ∈ chainFactorOrbits`, `orb ∈ chainPermOrbits O` whose middle factor
`α j` lies in the core regime of `cFunction d D_V (C + 1) 10`, with failure probability strictly
less than `(ε / (2 * d)) * (patDenom O orb)⁻¹`:
`|(c_orb * W₀) / |Aut(τ)| | * ‖M_τ‖ ≤ (1 / (16 * d)) * (patDenom O orb)⁻¹`. -/
theorem intersection_core_pattern_single {n d D_V C j : ℕ} {k p ε M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hj : 1 ≤ j)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hdecay : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O})
    (hcore : (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card ≤ (C + 1) * d ∨
      (chainFactorShape O ⟨j, by omega⟩).E.card ≤
        (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card + (C + 1) * d) :
    let x₀ := chainPermOrbitRep orb
    let P := chainPermOrbitPattern orb
    let w := ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
      (Fintype.card P.toAugShape.autGroup : ℝ)
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / (16 * (d : ℝ))) * (patDenom O orb)⁻¹ <
          |w| * matOpNorm (P.toAugShape.subGraphMatrix n d p ω)
      then (1 : ℝ) else 0) < (ε / (2 * (d : ℝ))) * (patDenom O orb)⁻¹ := by
  classical
  intro x₀ P w
  let α := chainFactorShape O
  let τ := P.toAugShape
  set E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
  set B_c := cBase d (C + 1)
  have hBc_ge1 : (1 : ℝ) ≤ B_c := cBase_ge_one hd (by omega)
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hprops := chainFactorShape_props O orb
  have hE_eq : ∑ i : Fin (2 * j + 1), (α i).vertexExcess = E_sum := hprops.2.2.2.2
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  have hval := (mem_validChainItems.mp hx₀v).1
  have hlen₀ := isValidMidIntChainSk_length hval
  have hU_τ : τ.U.card ≤ d := by
    change ((α 0).U.map (P.augFactorEmbed 0)).card ≤ d
    rw [Finset.card_map]; exact (hprops.1 0).1.2.1
  have hV_τ : τ.V.card ≤ d := by
    change ((α (Fin.last (2 * j))).V.map (P.augFactorEmbed (Fin.last (2 * j)))).card ≤ d
    rw [Finset.card_map]; exact (hprops.1 (Fin.last (2 * j))).1.2.2.1
  have hv_τ : τ.v ≤ 3 * D_V := by
    have hgl := hprops.2.2.2.1
    exact (AugIntersectionPattern.card_parts_le_gluedVerts P).trans hgl
  have hden_pos : 0 < patDenom O orb := patDenom_pos hd hDV (by omega) O orb
  have hε'_pos : 0 < (ε / (2 * (d : ℝ))) * (patDenom O orb)⁻¹ := by positivity
  have hprob := epsilon_norm_bound (n := n) (d := d) (D_SoS := d) (D_V := D_V)
    hn hd hDV hDV_log hp0 hp12 hε'_pos τ hU_τ hV_τ hv_τ
  dsimp only at hprob
  set B : ℝ := 2 * (1 / ((ε / (2 * (d : ℝ))) * (patDenom O orb)⁻¹)) ^ (1 / (2 * (D_V : ℝ))) *
    (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
    Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) *
    Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
      let β := τ.withSimpleEdges S
      Finset.sup' β.separators β.separators_nonempty fun T ↦
        (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ τ.vertexExcess *
          (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
              ((β.sepEdges T).card : ℤ))
  -- Deterministic inequality `|w| * B ≤ (1 / (16 * d)) * (patDenom O orb)⁻¹`:
  have hdet : |w| * B ≤ (1 / (16 * (d : ℝ))) * (patDenom O orb)⁻¹ := by
    have haut_pos : (0 : ℝ) < (Fintype.card τ.autGroup : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    -- Step 1: Bound `patDenom O orb`:
    have hCprod_le : ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i) ≤
        (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum := by
      have hfac : ∀ i : Fin (2 * j + 1),
          cFunction d D_V (C + 1) 10 (α i) ≤ 40 * B_c ^ (α i).vertexExcess := fun i ↦ by
        refine cFunction_le_core_or_triv hd (by omega) (hprops.1 i).1 (hprops.1 i).2.1 ?_
        by_cases hij : i.1 = j
        · have hi_eq : i = ⟨j, by omega⟩ := Fin.ext hij
          rw [hi_eq]; exact hcore
        · exact Or.inr (hprops.2.1 i hij).2
      calc ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i)
          ≤ ∏ i : Fin (2 * j + 1), (40 * B_c ^ (α i).vertexExcess) :=
            prod_le_prod_nonneg Finset.univ
              (fun i _ ↦ (cFunction_pos hd hDV (by omega) _).le) fun i _ ↦ hfac i
        _ = (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_sum_of_pos (by linarith : 0 < B_c), hE_eq]
    have hden_le : patDenom O orb ≤
        (3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
          (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections := by
      unfold patDenom; dsimp only; rw [hE_eq]; gcongr
    -- Step 2: Bound `c_orb / |Aut(τ)| * √(|U_τ|! |V_τ|!) ≤ d^{2 E_sum}`:
    have hEw : E_sum = τ.vertexExcess + (P.numIntersections : ℝ) := by
      rw [← hE_eq]
      exact AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections hprops.2.2.1 P
    have hmult_fac : ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
          Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) ≤
        (d : ℝ) ^ (2 * E_sum) := by
      have hnp := (AugIntersectionPattern.bound_np (D_SoS := d) hd hprops.2.2.1
        (fun i ↦ (hprops.1 i).2.2.1) (hprops.1 0).1.2.1 P)
      have hc_le : (chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ) ≤
          (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
            (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) := by
        rw [div_le_iff₀ haut_pos]
        exact (Nat.cast_le.mpr (chainPermOrbitMult_le_numDecomp orb)).trans hnp
      have hfac_ratio : Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) /
            (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) ≤ (d : ℝ) ^ τ.vertexExcess := by
        have hUV_pos : (0 : ℝ) < (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_le_iff₀ hUV_pos]
        have h1 := AugShape.factorial_le_pow_mul_factorial
          (Finset.card_le_card (Finset.inter_subset_left (s₁ := τ.U) (s₂ := τ.V))) hU_τ
        have h2 := AugShape.factorial_le_pow_mul_factorial
          (Finset.card_le_card (Finset.inter_subset_right (s₁ := τ.U) (s₂ := τ.V))) hV_τ
        have hexp : (τ.U.card - (τ.U ∩ τ.V).card) + (τ.V.card - (τ.U ∩ τ.V).card) ≤
            2 * τ.v - (τ.U.card + τ.V.card) := by
          have hu := Finset.card_union_add_card_inter τ.U τ.V
          have hsub : (τ.U ∪ τ.V).card ≤ τ.v := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (τ.U ∪ τ.V)
          have hUVU : (τ.U ∩ τ.V).card ≤ τ.U.card := Finset.card_le_card Finset.inter_subset_left
          have hUVV : (τ.U ∩ τ.V).card ≤ τ.V.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hsq_nat : τ.U.card.factorial * τ.V.card.factorial ≤
            d ^ (2 * τ.v - (τ.U.card + τ.V.card)) * ((τ.U ∩ τ.V).card.factorial) ^ 2 := by
          calc τ.U.card.factorial * τ.V.card.factorial
              ≤ (d ^ (τ.U.card - (τ.U ∩ τ.V).card) * (τ.U ∩ τ.V).card.factorial) *
                (d ^ (τ.V.card - (τ.U ∩ τ.V).card) * (τ.U ∩ τ.V).card.factorial) :=
                Nat.mul_le_mul h1 h2
            _ = d ^ ((τ.U.card - (τ.U ∩ τ.V).card) + (τ.V.card - (τ.U ∩ τ.V).card)) *
                  ((τ.U ∩ τ.V).card.factorial) ^ 2 := by rw [pow_add]; ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd hexp)
        have hle2v : τ.U.card + τ.V.card ≤ 2 * τ.v := by
          have h1 : τ.U.card ≤ τ.v := by simpa [Fintype.card_fin] using Finset.card_le_univ τ.U
          have h2 : τ.V.card ≤ τ.v := by simpa [Fintype.card_fin] using Finset.card_le_univ τ.V
          omega
        have h2w : ((2 * τ.v - (τ.U.card + τ.V.card) : ℕ) : ℝ) = 2 * τ.vertexExcess := by
          rw [Nat.cast_sub hle2v]; simp only [AugShape.vertexExcess_eq]; push_cast; ring
        have hsq_R : ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) ≤
            ((d : ℝ) ^ τ.vertexExcess * (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ τ.vertexExcess) 2,
            ← Real.rpow_mul hd_pos.le, show τ.vertexExcess * (2 : ℕ) = 2 * τ.vertexExcess by
              push_cast; ring, ← h2w, Real.rpow_natCast]
          exact_mod_cast hsq_nat
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_R⟩
      calc ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
            Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ)
          ≤ ((d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
              (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) *
            Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) := by gcongr
        _ = (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) *
              (Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) /
                (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) := by ring
        _ ≤ (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) * (d : ℝ) ^ τ.vertexExcess :=
            by gcongr
        _ = (d : ℝ) ^ (2 * E_sum) := by
            rw [← Real.rpow_add hd_pos, hEw]; congr 1; ring
    -- Step 3: Bound `|chainCondWeight|` via `chainCondWeight_abs_le`:
    have hW_le : |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| ≤
        (2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum) *
          (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
      have h1 := chainCondWeight_abs_le (k := k) hp0 hp12 h8 hx₀v hlen₀
      have hφ := chainPermOrbitFactorEmbeds_spec orb
      have hE_sum_eq : ∑ i : Fin (2 * j + 1), (chainFactor x₀ hlen₀ i).E.card = τ.E.card := by
        have h2 : ∑ i : Fin (2 * j + 1), (α i).E.card = τ.E.card := by
          change _ = (∑ i : Fin (2 * j + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card
          have hms : ∀ (s : Finset (Fin (2 * j + 1)))
              (f : Fin (2 * j + 1) → Multiset (NonDiagEdge τ.v)),
              (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
            intro s f; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih,
              Finset.sum_insert ha]
          symm
          trans (∑ i : Fin (2 * j + 1), ((α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card)
          · exact hms Finset.univ _
          · exact Finset.sum_congr rfl fun i _ ↦ Multiset.card_map ..
        rw [← h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hφ i]; exact Multiset.card_map ..
      have hprod_le : ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x₀ hlen₀ i)| ≤
          M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
        have hfac : ∀ i : Fin (2 * j + 1),
            |stdWeight k p (chainFactor x₀ hlen₀ i)| ≤
              M_m ^ (2 * (α i).vertexExcess) * (k / (n : ℝ)) ^ (α i).vertexExcess *
                (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card := fun i ↦ by
          have hnn : 0 ≤ stdWeight k p (chainFactor x₀ hlen₀ i) := by
            simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
          rw [abs_of_nonneg hnn]
          simp only [stdWeight_eq, ribbonCoeff_eq]
          have hV_i : (chainFactor x₀ hlen₀ i).V.card = (α i).v := by
            rw [← hφ i]
            change (Finset.univ.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).v
            simp [Finset.card_map, Fintype.card_fin]; rfl
          have hA_i : (chainFactor x₀ hlen₀ i).A.card = (α i).U.card := by
            rw [← hφ i]
            change ((α i).U.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).U.card
            simp [Finset.card_map]
          have hB_i : (chainFactor x₀ hlen₀ i).B.card = (α i).V.card := by
            rw [← hφ i]
            change ((α i).V.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).V.card
            simp [Finset.card_map]
          have hnab_i : ((chainFactor x₀ hlen₀ i).toRibbon.V \
              ((chainFactor x₀ hlen₀ i).toRibbon.A ∩ (chainFactor x₀ hlen₀ i).toRibbon.B)).card =
              (α i).nonABVerts.card := by
            rw [← hφ i]
            change ((Finset.univ.map (chainPermOrbitFactorEmbeds orb i)) \
              ((α i).U.map (chainPermOrbitFactorEmbeds orb i) ∩
                (α i).V.map (chainPermOrbitFactorEmbeds orb i))).card = (α i).nonABVerts.card
            rw [← Finset.map_inter, ← Finset.map_sdiff, Finset.card_map]; rfl
          have hm : AugRibbon.mFactor p (chainFactor x₀ hlen₀ i).toRibbon ≤
              M_m ^ (2 * (α i).vertexExcess) := by
            have h1' := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1
              (chainFactor x₀ hlen₀ i).toRibbon
              (by change (chainFactor x₀ hlen₀ i).A.card ≤ d; rw [hA_i]; exact (hprops.1 i).1.2.1)
              (by change (chainFactor x₀ hlen₀ i).B.card ≤ d; rw [hB_i]; exact (hprops.1 i).1.2.2.1)
            have h2' : (((chainFactor x₀ hlen₀ i).toRibbon.V \
                ((chainFactor x₀ hlen₀ i).toRibbon.A ∩
                  (chainFactor x₀ hlen₀ i).toRibbon.B)).card : ℝ)
                ≤ 2 * (α i).vertexExcess := by
              rw [hnab_i]; linarith [(α i).vertexExcess_ge.2]
            exact h1'.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
              (Real.rpow_le_rpow_of_exponent_le hMm_ge1 h2'))
          have hex_i : ((chainFactor x₀ hlen₀ i).toRibbon.V.card : ℝ) -
              (((chainFactor x₀ hlen₀ i).toRibbon.A.card +
                (chainFactor x₀ hlen₀ i).toRibbon.B.card : ℕ) : ℝ) / 2 = (α i).vertexExcess := by
            change ((chainFactor x₀ hlen₀ i).V.card : ℝ) -
              (((chainFactor x₀ hlen₀ i).A.card + (chainFactor x₀ hlen₀ i).B.card : ℕ) : ℝ) / 2 = _
            rw [hV_i, hA_i, hB_i]; rfl
          rw [hex_i, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
            (by positivity)
        calc ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x₀ hlen₀ i)|
            ≤ ∏ i : Fin (2 * j + 1), (M_m ^ (2 * (α i).vertexExcess) *
                (k / (n : ℝ)) ^ (α i).vertexExcess *
                (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) :=
              prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfac i
          _ = (∏ i : Fin (2 * j + 1), M_m ^ (2 * (α i).vertexExcess)) *
              (∏ i : Fin (2 * j + 1), (k / (n : ℝ)) ^ (α i).vertexExcess) *
              (∏ i : Fin (2 * j + 1),
                (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          _ = M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
              rw [← Real.rpow_sum_of_pos (by linarith : 0 < M_m), ← Finset.mul_sum, hE_eq,
                Finset.prod_pow_eq_pow_sum, hE_sum_eq]
              congr 2
              by_cases hk0 : k = 0
              · subst hk0
                have hE_pos : 0 < E_sum := by
                  have h1 := chainVertexExcessSum_ge_half_depth hval
                  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
                  linarith
                rw [zero_div, Real.zero_rpow hE_pos.ne']
                have hex_pos : ∃ i : Fin (2 * j + 1), 0 < (α i).vertexExcess := by
                  by_contra hno; push Not at hno
                  have hle0 : ∑ i : Fin (2 * j + 1), (α i).vertexExcess ≤ 0 :=
                    Finset.sum_nonpos fun i _ ↦ hno i
                  linarith
                obtain ⟨i₀, hi₀⟩ := hex_pos
                exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow hi₀.ne')
              · have hkn_pos : 0 < k / (n : ℝ) :=
                  div_pos (lt_of_le_of_ne hk (Ne.symm hk0)) (by exact_mod_cast hn)
                rw [← Real.rpow_sum_of_pos hkn_pos, hE_eq]
      exact h1.trans (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * j + 1)))
    -- Step 4: Bound `2^{τ.E.card - τ.edgeSupport.card} ≤ 2^{21 E_sum}`:
    have h2E_le : (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) ≤ (2 : ℝ) ^ (21 * E_sum) := by
      have h1 : ((τ.E.card - τ.edgeSupport.card : ℕ) : ℝ) ≤ (τ.E.card : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le ..)
      have h2 := pattern_E_card_le O orb
      rw [hE_eq] at h2
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h1.trans h2)
    -- Step 5: Assemble via `intersection_core_sup_bound` + `core_pattern_algebra`!
    have hsup := intersection_core_sup_bound hn hDV hp0 hp12 hnp_ge1 hk hsep_cancel O orb
    have hw_abs : |w| = ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
        |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| := by
      dsimp only [w]
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg haut_pos.le]
      ring
    have hdiv_eq : 1 / ((ε / (2 * (d : ℝ))) * (patDenom O orb)⁻¹) =
        (2 * (d : ℝ) / ε) * patDenom O orb := by
      field_simp [hε.ne', hd_pos.ne', hden_pos.ne']
    have htarget : 16 * (d : ℝ) * patDenom O orb * (|w| * B) ≤ 1 := by
      rw [hw_abs]
      dsimp only [B]
      rw [hdiv_eq]
      have hre : 16 * (d : ℝ) * patDenom O orb *
            (((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
              |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| *
            (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
              Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ) *
              Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
                let β := τ.withSimpleEdges S
                Finset.sup' β.separators β.separators_nonempty fun T ↦
                  (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                    (4 : ℝ) ^ τ.vertexExcess *
                    (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
                    (Real.sqrt ((1 - p) / p)) ^
                      ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                        ((β.sepEdges T).card : ℤ)))) =
          16 * (d : ℝ) * patDenom O orb *
            (((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
              Real.sqrt ((τ.U.card.factorial * τ.V.card.factorial : ℕ) : ℝ)) *
            |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| *
            (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) *
            (Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
              let β := τ.withSimpleEdges S
              Finset.sup' β.separators β.separators_nonempty fun T ↦
                (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                  (4 : ℝ) ^ τ.vertexExcess *
                  (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
                  (Real.sqrt ((1 - p) / p)) ^
                    ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                      ((β.sepEdges T).card : ℤ))) := by ring
      rw [hre]
      have hsup_nn : 0 ≤ Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
          let β := τ.withSimpleEdges S
          Finset.sup' β.separators β.separators_nonempty fun T ↦
            (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ τ.vertexExcess *
              (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^
                ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                  ((β.sepEdges T).card : ℤ)) := by
        obtain ⟨S₀, hS₀⟩ := τ.activeLinSet_nonempty
        obtain ⟨T₀, hT₀⟩ := (τ.withSimpleEdges S₀).separators_nonempty
        exact le_trans (by positivity)
          ((Finset.le_sup' (f := fun T ↦
            (n : ℝ) ^ (((τ.v - T.card + (τ.withSimpleEdges S₀).isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ τ.vertexExcess *
              (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^
                ((τ.E.card : ℤ) - (S₀.card : ℤ) - 2 * ((τ.edgeSupport \ S₀).card : ℤ) +
                  (((τ.withSimpleEdges S₀).sepEdges T).card : ℤ))) hT₀).trans
          (Finset.le_sup' (f := fun S ↦
            let β := τ.withSimpleEdges S
            Finset.sup' β.separators β.separators_nonempty fun T ↦
              (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ τ.vertexExcess *
                (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^
                  ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                    ((β.sepEdges T).card : ℤ))) hS₀))
      calc _ ≤ 16 * (d : ℝ) * patDenom O orb * ((d : ℝ) ^ (2 * E_sum)) *
            ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum) *
              (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
            (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (21 * E_sum)) *
            (Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
              let β := τ.withSimpleEdges S
              Finset.sup' β.separators β.separators_nonempty fun T ↦
                (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                  (4 : ℝ) ^ τ.vertexExcess *
                  (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
                  (Real.sqrt ((1 - p) / p)) ^
                    ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                      ((β.sepEdges T).card : ℤ))) := by gcongr
        _ = 16 * (d : ℝ) * patDenom O orb * ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
            (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum))) *
            ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card *
              Finset.sup' τ.activeLinSet τ.activeLinSet_nonempty fun S ↦
                let β := τ.withSimpleEdges S
                Finset.sup' β.separators β.separators_nonempty fun T ↦
                  (n : ℝ) ^ (((τ.v - T.card + β.isolatedVerts.card : ℕ) : ℝ) / 2) *
                    (4 : ℝ) ^ τ.vertexExcess *
                    (5 * (D_V : ℝ)) ^ (τ.sepCombExp T) *
                    (Real.sqrt ((1 - p) / p)) ^
                      ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ) +
                        ((β.sepEdges T).card : ℤ))) := by ring
        _ ≤ 16 * (d : ℝ) * patDenom O orb * ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
            (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum))) *
            ((4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum) := by gcongr
        _ ≤ (16 * (d : ℝ)) *
            ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
              (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
              (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections) *
            ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
            (2 * ((2 * (d : ℝ) / ε) * ((3 * (d : ℝ)) ^ (2 * j + 1) *
                ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
                (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
                (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections)) ^ (1 / (2 * (D_V : ℝ))) *
              (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
              (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum) := by
            have hstep : 16 * (d : ℝ) * patDenom O orb *
                  ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
                  (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
                    (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum))) *
                  ((4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
                    (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum) =
                (16 * (d : ℝ)) * patDenom O orb *
                  ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
                  (2 * ((2 * (d : ℝ) / ε) * patDenom O orb) ^ (1 / (2 * (D_V : ℝ))) *
                    (2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
                    (4 : ℝ) ^ τ.vertexExcess * (5 * (D_V : ℝ)) ^ τ.vertexExcess *
                    (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum) := by ring
            rw [hstep]; gcongr
        _ ≤ 1 := core_pattern_algebra hd hDV hj hε hε1 hMm_ge1 hBc_ge1 (by positivity)
            hEw (le_trans (by positivity) τ.vertexExcess_ge.2)
            (chainVertexExcessSum_ge_half_depth hval) hdecay
    have hpos_m : 0 < 16 * (d : ℝ) * patDenom O orb := by positivity
    rw [show (1 / (16 * (d : ℝ))) * (patDenom O orb)⁻¹ = 1 / (16 * (d : ℝ) * patDenom O orb) by
      field_simp [hd_pos.ne', hden_pos.ne'], le_div_iff₀ hpos_m]
    linarith
  -- Compare events using `hdet` and `hprob`:
  refine lt_of_le_of_lt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_) hprob
  by_cases hgt : (1 / (16 * (d : ℝ))) * (patDenom O orb)⁻¹ <
      |w| * matOpNorm (τ.subGraphMatrix n d p ω)
  · have hB_lt : B < matOpNorm (τ.subGraphMatrix n d p ω) := by
      by_contra hle; push Not at hle
      have : |w| * matOpNorm (τ.subGraphMatrix n d p ω) ≤ |w| * B :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg w)
      linarith
    rw [ite_eq_left hgt, ite_eq_left hB_lt]
  · rw [ite_eq_right hgt]; split_ifs <;> norm_num


end Papers.arxiv_2111_09250
