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

public import Papers.arxiv_2111_09250.TruncationEdgeStepOrbit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-`j` Edge-Truncation Single-Item Core Bound (`psdness.tex` §6.9)

Single-item Frobenius core bound for depth-`j` (`j ≤ 2 * d`) edge-truncation terms in
`TruncationEdgeBounds`:

- `step_special_factor_props`: locates the three potentially high-excess inner factors
  (`G₀`, `y.2.2`, `G'₀ᵀ`) inside `augChainOfSk y.2.1.1 y.2.2`.
- `step_weight_prod_bound`: multiplicative weight magnitude bound for `stepWeightL` /
  `stepWeightR` in terms of total vertex excess `E_tot` and composite edge count `τ_tot.E.card`.
- `step_single_core`: normalized single-item Frobenius bound
  `|W_val| * √𝔼[tr(M_{τ_tot} M_{τ_tot}ᵀ)] ≤ D_step⁻¹ * (F_wt * √(2 p)^{m_ex} * (2^80 d^12 n^4)^d)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_nn' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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

/-- Helper: every pair `(G, G')` in a valid `C_c`-capped chain has `midEdges.card ≤ V.card + C_c*d`
and both `G, G' ∈ validLeftMidSkeletons`. -/
private lemma isValidMidIntChainSk_mem_props {n d D_V C_c : ℕ} :
    ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C_c m ps T₀ →
      ∀ q ∈ ps,
        q.1 ∈ validLeftMidSkeletons n d D_V ∧ q.2 ∈ validLeftMidSkeletons n d D_V ∧
        q.1.midEdges.card ≤ q.1.V.card + C_c * d ∧ q.2.midEdges.card ≤ q.2.V.card + C_c * d
  | 0, _, _, ⟨rfl, _, _⟩, _, hq => (List.not_mem_nil hq).elim
  | _ + 1, _, _, ⟨_, _, _, rfl, hrest, hG, hG', _, _, _, hE1, hE2⟩, q, hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hG, hG', hE1, hE2⟩
      · exact isValidMidIntChainSk_mem_props hrest q hq'

/-- Helper: `stepROf` excess definition for `cFunction d D_V C_cf 10`. -/
private def stepROf (d C_cf : ℕ) (α : AugShape) : ℕ :=
  if C_cf * d < α.nonABVerts.card ∧ α.nonABVerts.card + C_cf * d < α.E.card
  then α.E.card - α.nonABVerts.card - C_cf * d else 0

/-- Helper: uniform `cFunction` upper bound using `stepROf`. -/
private lemma cFunction_le_with_stepROf {d D_V C_cf : ℕ} (hd : 1 ≤ d) (hC : 4 ≤ C_cf)
    {α : AugShape} (hperm : α.IsPermissibleShape d) (hsp : α.IsSparse 10) :
    cFunction d D_V C_cf 10 α ≤
      40 * (cBase d C_cf) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ stepROf d C_cf α := by
  by_cases hhi : C_cf * d < α.nonABVerts.card ∧ α.nonABVerts.card + C_cf * d < α.E.card
  · unfold stepROf; rw [ite_eq_left hhi]
    exact cFunction_le_high hd hC hperm hhi.1 hhi.2
  · unfold stepROf; rw [ite_eq_right hhi, pow_zero, mul_one]
    have hcore : α.nonABVerts.card ≤ C_cf * d ∨ α.E.card ≤ α.nonABVerts.card + C_cf * d := by
      by_contra hc; push Not at hc; exact hhi ⟨hc.1, hc.2⟩
    exact cFunction_le_core_or_triv hd hC hperm hsp hcore

/-- Helper: for any `U` with `U.V.card ≤ U.E.card + 2 * d` and `U.A.card ≤ d`,
`U.V.card + stepROf d C_cf (AugShape.ofRibbon U) ≤ U.E.card + 2 * d` (when `4 ≤ C_cf`). -/
private lemma stepROf_add_V_le {n d C_cf : ℕ} (hC : 4 ≤ C_cf) {U : AugRibbon n}
    (hVE : U.V.card ≤ U.E.card + 2 * d) (hAd : U.A.card ≤ d) :
    U.V.card + stepROf d C_cf (AugShape.ofRibbon U) ≤ U.E.card + 2 * d := by
  have hE : (AugShape.ofRibbon U).E.card = U.E.card := ofRibbon_E_card U
  have hnab : U.V.card ≤ (AugShape.ofRibbon U).nonABVerts.card + d := by
    rw [ofRibbon_nonABVerts_card]
    have hsub : U.A ∩ U.B ⊆ U.V := Finset.inter_subset_left.trans U.hA
    have hcs := Finset.card_sdiff_add_card_eq_card hsub
    have hab : (U.A ∩ U.B).card ≤ U.A.card := Finset.card_le_card Finset.inter_subset_left
    change U.V.card ≤ (U.V \ (U.A ∩ U.B)).card + d; omega
  have hCd : d ≤ C_cf * d := Nat.le_mul_of_pos_left d (by omega)
  unfold stepROf; split_ifs <;> omega

/-- Helper: for `U ∈ augLeftSet n d D_V`, `U.A.card ≤ d` and `U.B.card ≤ d`. -/
private lemma augLeftSet_AB_le {n d D_V : ℕ} {U : AugRibbon n} (hU : U ∈ augLeftSet n d D_V) :
    U.A.card ≤ d ∧ U.B.card ≤ d := by
  classical
  obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hU
  have hp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1
  exact ⟨hp.2.1, hp.2.2.1⟩

/-- Helper: `stepROf` agrees on ribbons in the same shape orbit. -/
private lemma stepROf_eq_of_ribbons_eq {n d C_cf : ℕ} {α β : AugShape}
    (hne : (α.ribbons n).Nonempty) (hEq : α.ribbons n = β.ribbons n) :
    stepROf d C_cf α = stepROf d C_cf β := by
  classical
  obtain ⟨R, hRα⟩ := hne
  have hRβ : R ∈ β.ribbons n := hEq ▸ hRα
  obtain ⟨φ₁, _, hφ₁⟩ := Finset.mem_image.mp hRα
  obtain ⟨φ₂, _, hφ₂⟩ := Finset.mem_image.mp hRβ
  have hcard : ∀ (γ : AugShape) (φ : Fin γ.v ↪ Fin n), γ.embed φ = R →
      γ.nonABVerts.card = R.nonABVerts.card ∧ γ.E.card = R.E.card := fun γ φ hφ ↦ by
    have hV : R.V = Finset.univ.map φ := congrArg AugRibbon.V hφ.symm
    have hA : R.A = γ.U.map φ := congrArg AugRibbon.A hφ.symm
    have hB : R.B = γ.V.map φ := congrArg AugRibbon.B hφ.symm
    have hE : R.E = γ.E.map (mapNonDiagEdge φ) := congrArg AugRibbon.E hφ.symm
    have hnab : R.nonABVerts = γ.nonABVerts.map φ := by
      simp only [AugRibbon.nonABVerts_eq, AugShape.nonABVerts_eq, hV, hA, hB, ← Finset.map_inter,
        ← Finset.map_sdiff]
    exact ⟨by rw [hnab, Finset.card_map], by rw [hE, Multiset.card_map]⟩
  obtain ⟨hn1, he1⟩ := hcard α φ₁ hφ₁
  obtain ⟨hn2, he2⟩ := hcard β φ₂ hφ₂
  unfold stepROf; rw [hn1.trans hn2.symm, he1.trans he2.symm]

/-- Helper: `chainFactor` transports along `x₁.mapPerm σ = x₂` without dependent `congrArg`. -/
private lemma chainFactor_eq_of_mapPerm {n j : ℕ} (σ : Equiv.Perm (Fin n)) {x₁ x₂ : ChainItem n}
    (hσ : x₁.mapPerm σ = x₂) (h1 : x₁.1.1.length = j) (h2 : x₂.1.1.length = j)
    (i : Fin (2 * j + 1)) :
    chainFactor x₂ h2 i = (chainFactor x₁ h1 i).mapPerm σ := by
  subst hσ; exact chainFactor_mapPerm σ x₁ h1 i

/-- Helper: `(chainFactorShape O i).ribbons n` equals
`(AugShape.ofRibbon (chainFactor x hlen i)).ribbons n` whenever `x ∈ orb.1` for
`orb ∈ chainPermOrbits O`. -/
private lemma chainFactorShape_ribbons_eq_of_mem {n d D_V C_c j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C_c j})
    (orb : {orb // orb ∈ chainPermOrbits O}) {x : ChainItem n} (hx : x ∈ orb.1)
    (hlen : x.1.1.length = j) (i : Fin (2 * j + 1)) :
    (chainFactorShape O i).ribbons n = (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n := by
  obtain ⟨σ, hσ⟩ := ((chainPermOrbitRep_props orb).2.2.2 x).mp hx
  have hlen₀ := isValidMidIntChainSk_length
    (mem_validChainItems.mp (chainPermOrbitRep_props orb).2.1).1
  have hfi := chainFactor_eq_of_mapPerm σ hσ hlen₀ hlen i
  have hφ := chainPermOrbitFactorEmbeds_spec orb i
  have hrib₀ : (chainFactorShape O i).ribbons n =
      (AugShape.ofRibbon (chainFactor (chainPermOrbitRep orb) hlen₀ i)).ribbons n := by
    have h1 := AugShape.ribbons_eq_perm_orbit (chainFactorShape O i)
      (chainPermOrbitFactorEmbeds orb i)
    have h2 := AugShape.ribbons_eq_perm_orbit
      (AugShape.ofRibbon (chainFactor (chainPermOrbitRep orb) hlen₀ i))
      (AugShape.canonEmbed (chainFactor (chainPermOrbitRep orb) hlen₀ i))
    rw [hφ] at h1
    rw [AugShape.ofRibbon_embed] at h2
    exact h1.trans h2.symm
  rw [hrib₀, hfi]
  exact (AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩

/-- Helper: `stepROf d (C + 1) (α_in i) = 0` for every inner index `i ∉ {0, j + 1, 2 * (j + 1)}`
of a valid step item `y ∈ validStepItemsL n d D_V C j`. -/
private lemma step_inner_rOf_zero {n d D_V C j : ℕ} {y : StepItem n}
    (hy : y ∈ validStepItemsL n d D_V C j)
    (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
    (orb_in : {orb // orb ∈ chainPermOrbits O_in}) (hy_orb : y.2 ∈ orb_in.1)
    (i : Fin (2 * (j + 1) + 1)) (h0 : i.1 ≠ 0) (hm : i.1 ≠ j + 1) (h2 : i.1 ≠ 2 * (j + 1)) :
    stepROf d (C + 1) (chainFactorShape O_in i) = 0 := by
  classical
  obtain ⟨_, _, _, _, hch, ⟨G₀, G'₀, rest₀, hps, hrestSp⟩, _, _, _⟩ := validStepItemsL_props hy
  obtain ⟨hval, _, _, _⟩ := mem_validChainItems.mp hch
  have hlen := isValidMidIntChainSk_length hval
  have hrestVal := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hrestSp).1
  have hlen_r : rest₀.length = j := isValidMidIntChainSk_length hrestVal
  have hrib_eq := chainFactorShape_ribbons_eq_of_mem O_in orb_in hy_orb hlen i
  rw [stepROf_eq_of_ribbons_eq
    (by rw [hrib_eq]; exact ⟨_, AugShape.mem_ofRibbon_ribbons _⟩) hrib_eq]
  have hF_in_rest : ∃ q ∈ rest₀,
      chainFactor y.2 hlen i = augLeftOfMid q.1 ∨
      chainFactor y.2 hlen i = (augLeftOfMid q.2).transpose := by
    have hidx : 1 ≤ i.1 ∧ i.1 - 1 < (chainFactorList rest₀ y.2.2).length := by
      rw [chainFactorList_length, hlen_r]; omega
    have hhi1 : i.1 < (chainFactorList y.2.1.1 y.2.2).length := by
      rw [chainFactorList_length, hlen]; exact i.2
    have hhi2 : i.1 < (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2).length := by
      rw [chainFactorList_length, List.length_cons, hlen_r]; exact i.2
    have hget : chainFactor y.2 hlen i = (chainFactorList rest₀ y.2.2)[i.1 - 1]'hidx.2 := by
      simp only [chainFactor_eq]
      have heq : (chainFactorList y.2.1.1 y.2.2)[i.1]'hhi1 =
          (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[i.1]'hhi2 := by
        simp only [hps]
      rw [heq]
      obtain ⟨m, hmEq⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
      have hsub1 : (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[i.1]'hhi2 =
          (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[m + 1]'(hmEq ▸ hhi2) := by simp only [hmEq]
      rw [hsub1]
      simp only [chainFactorList_cons, List.cons_append,
        List.getElem_cons_succ]
      rw [List.getElem_append_left (by rw [chainFactorList_length, hlen_r]; omega)]
      congr 1; omega
    rw [hget]
    have hroles := chainFactorList_roles rest₀ y.2.2 (i.1 - 1) hidx.2
    rcases lt_or_gt_of_ne (show i.1 - 1 ≠ rest₀.length by omega) with hlt | hgt
    · obtain ⟨q, hq, hqEq⟩ := hroles.2.1 hlt
      exact ⟨q, hq, Or.inl hqEq⟩
    · obtain ⟨q, hq, hqEq⟩ := hroles.2.2 hgt
      exact ⟨q, hq, Or.inr hqEq⟩
  obtain ⟨q, hq, hFq⟩ := hF_in_rest
  obtain ⟨hq1, hq2, hE1, hE2⟩ := isValidMidIntChainSk_mem_props hrestVal q hq
  have hcap_aux : ∀ (G : Ribbon n), G ∈ validLeftMidSkeletons n d D_V →
      G.midEdges.card ≤ G.V.card + C * d →
      (augLeftOfMid G).E.card ≤ (augLeftOfMid G).nonABVerts.card + (C + 1) * d := fun G hG hEc ↦ by
    have hGp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1
    have hGsk := (Finset.mem_filter.mp hG).2
    have hEeq : (augLeftOfMid G).E.card = G.midEdges.card := by
      change G.E.card = G.midEdges.card
      rw [← hGsk.2, ← Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hGp.1)]; rfl
    have hnab : G.V.card ≤ (augLeftOfMid G).nonABVerts.card + d := by
      have hsub : G.A ∩ G.B ⊆ G.V := Finset.inter_subset_left.trans G.hA
      have hcs := Finset.card_sdiff_add_card_eq_card hsub
      have hab : (G.A ∩ G.B).card ≤ G.A.card := Finset.card_le_card Finset.inter_subset_left
      change G.V.card ≤ (G.V \ (G.A ∩ G.B)).card + d; omega
    have hCd : C * d + d = (C + 1) * d := by ring
    omega
  have hle_nab : (AugShape.ofRibbon (chainFactor y.2 hlen i)).E.card ≤
      (AugShape.ofRibbon (chainFactor y.2 hlen i)).nonABVerts.card + (C + 1) * d := by
    rw [ofRibbon_E_card, ofRibbon_nonABVerts_card]
    rcases hFq with hEq | hEq
    · rw [hEq]; exact hcap_aux q.1 hq1 hE1
    · rw [hEq]
      have h1 := hcap_aux q.2 hq2 hE2
      have hnab_tr : (augLeftOfMid q.2).transpose.nonABVerts = (augLeftOfMid q.2).nonABVerts := by
        simp [AugRibbon.nonABVerts_eq, Finset.inter_comm]
      rw [hnab_tr]; exact h1
  unfold stepROf
  exact ite_eq_right fun h ↦ by omega

/-- The three special factors of `y.2` at indices `0`, `j + 1`, and `2 * (j + 1)` are
`augLeftOfMid G₀`, `y.2.2`, and `(augLeftOfMid G'₀).transpose`, each with edge support inside
`augChainOfSk y.2.1.1 y.2.2` and proper edge multiplicity. -/
theorem step_special_factor_props {n d D_V C j : ℕ} {y : StepItem n}
    (hy : y ∈ validStepItemsL n d D_V C j)
    {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)}
    (hps : y.2.1.1 = (G₀, G'₀) :: rest₀) :
    let hlen := isValidMidIntChainSk_length (mem_validChainItems.mp
      (validStepItemsL_props hy).2.2.2.2.1).1
    let R_in := augChainOfSk y.2.1.1 y.2.2
    chainFactor y.2 hlen ⟨0, by omega⟩ = augLeftOfMid G₀ ∧
    chainFactor y.2 hlen ⟨j + 1, by omega⟩ = y.2.2 ∧
    chainFactor y.2 hlen ⟨2 * (j + 1), by omega⟩ = (augLeftOfMid G'₀).transpose ∧
    ∀ F : AugRibbon n,
      F = augLeftOfMid G₀ ∨ F = y.2.2 ∨ F = (augLeftOfMid G'₀).transpose →
      F.toRibbon.edgeSupport ⊆ R_in.toRibbon.edgeSupport ∧
      F.toRibbon.edgeSupport.card = F.E.card ∧
      F.V.card ≤ (AugShape.ofRibbon F).nonABVerts.card + d := by
  classical
  intro hlen R_in
  obtain ⟨_, _, _, _, hch, _, _, _, _⟩ := validStepItemsL_props hy
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
  have hval' := hval; rw [hps] at hval'
  obtain ⟨_, _, _, hEq', hrest, hG₀, hG'₀, _, _, _, _, _⟩ := hval'
  rcases List.cons.inj hEq' with ⟨hp, hrestEq⟩
  rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  subst hrestEq
  have hlen_r := isValidMidIntChainSk_length hrest
  have hf0 : chainFactor y.2 hlen ⟨0, by omega⟩ = augLeftOfMid G₀ := by
    simp only [chainFactor_eq]
    have h1 : 0 < (chainFactorList y.2.1.1 y.2.2).length := by rw [chainFactorList_length]; omega
    have h2 : 0 < (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2).length := by
      rw [chainFactorList_length]; omega
    have : (chainFactorList y.2.1.1 y.2.2)[0]'h1 =
        (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[0]'h2 := by simp only [hps]
    rw [this]; rfl
  have hfm : chainFactor y.2 hlen ⟨j + 1, by omega⟩ = y.2.2 := by
    simp only [chainFactor_eq]
    exact (chainFactorList_roles y.2.1.1 y.2.2 (j + 1)
      (by rw [chainFactorList_length, hlen]; omega)).1 (by omega)
  have hf2 : chainFactor y.2 hlen ⟨2 * (j + 1), by omega⟩ = (augLeftOfMid G'₀).transpose := by
    simp only [chainFactor_eq]
    have h1 : 2 * (j + 1) < (chainFactorList y.2.1.1 y.2.2).length := by
      rw [chainFactorList_length, hlen]; omega
    have h2 : 2 * (j + 1) < (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2).length := by
      rw [chainFactorList_length, List.length_cons, hlen_r]; omega
    have : (chainFactorList y.2.1.1 y.2.2)[2 * (j + 1)]'h1 =
        (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[2 * (j + 1)]'h2 := by simp only [hps]
    rw [this]
    have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have h2' : (2 * j + 1) + 1 < (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2).length :=
      hidx ▸ h2
    have hsub : (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[2 * (j + 1)]'h2 =
        (chainFactorList ((G₀, G'₀) :: rest₀) y.2.2)[(2 * j + 1) + 1]'h2' := by simp only [hidx]
    rw [hsub]
    simp only [chainFactorList_cons, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [chainFactorList_length, hlen_r])]
    simp [chainFactorList_length, hlen_r]
  refine ⟨hf0, hfm, hf2, ?_⟩
  intro F hF
  have hT₀sk := (isValidMidIntChainSk_pieces hval).1
  have hUprop := (mem_permMiddleOfMidSet_props hT₀sk hU).1
  have hUsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
  have hU_Ad : y.2.2.A.card ≤ d := by
    have hT₀v : y.2.1.2 ∈ validMiddleMidSkeletons n d D_V := by
      have hrec : ∀ {m : ℕ} {ps' : List (Ribbon n × Ribbon n)} {T' : Ribbon n},
          IsValidMidIntChainSk n d D_V (D_V ^ 2) m ps' T' → T' ∈ validMiddleMidSkeletons n d D_V :=
        fun {m} ↦ by
          induction m with
          | zero => intro _ _ ⟨_, h, _⟩; exact h
          | succ m ih => intro _ _ ⟨_, _, _, _, h, _⟩; exact ih h
      exact hrec hval
    have hA : y.2.2.A = y.2.1.2.A := congrArg Ribbon.A hUsk
    rw [hA]; exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.1
  have hG₀p := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1
  have hG'₀p := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1
  have hnab_of_Ad : ∀ (H : AugRibbon n), H.A.card ≤ d →
      H.V.card ≤ (AugShape.ofRibbon H).nonABVerts.card + d := fun H hAd ↦ by
    rw [ofRibbon_nonABVerts_card]
    have hsub : H.A ∩ H.B ⊆ H.V := Finset.inter_subset_left.trans H.hA
    have hcs := Finset.card_sdiff_add_card_eq_card hsub
    have hab : (H.A ∩ H.B).card ≤ H.A.card := Finset.card_le_card Finset.inter_subset_left
    change H.V.card ≤ (H.V \ (H.A ∩ H.B)).card + d; omega
  have hE_all := (augChainOfSk_fields_eq_chainFactor hch hlen).2.2.2.1
  have hmem_sum : ∀ (i : Fin (2 * (j + 1) + 1)),
      (chainFactor y.2 hlen i).toRibbon.edgeSupport ⊆ R_in.toRibbon.edgeSupport := fun i e he ↦ by
    simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
      Multiset.mem_toFinset] at he ⊢
    rw [show R_in.E = ∑ k : Fin (2 * (j + 1) + 1), (chainFactor y.2 hlen k).E from hE_all]
    have hms : ∀ (s : Finset (Fin (2 * (j + 1) + 1))) (f : Fin (2 * (j + 1) + 1) →
        Multiset (NonDiagEdge n)), i ∈ s → e ∈ f i → e ∈ ∑ k ∈ s, f k := by
      intro s f hi hfi; induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ hi).elim
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add]
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hfi
        · exact Or.inr (ih his)
    exact hms Finset.univ _ (Finset.mem_univ i) he
  rcases hF with rfl | rfl | rfl
  · refine ⟨hf0 ▸ hmem_sum ⟨0, by omega⟩,
      Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hG₀p.1), hnab_of_Ad _ hG₀p.2.1⟩
  · refine ⟨hfm ▸ hmem_sum ⟨j + 1, by omega⟩,
      Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hUprop), hnab_of_Ad _ hU_Ad⟩
  · refine ⟨hf2 ▸ hmem_sum ⟨2 * (j + 1), by omega⟩,
      Multiset.toFinset_card_of_nodup
        (show (augLeftOfMid G'₀).transpose.E.Nodup from Ribbon.isProper_iff.mp hG'₀p.1),
      hnab_of_Ad _ hG'₀p.2.2.1⟩

/-- Multiplicative weight magnitude bound for `stepWeightL` / `stepWeightR` given a bound
`4 * F_wt * stdWeight G₀ * stdWeight G'₀` on the outermost intersection pair. -/
theorem step_weight_prod_bound {n d D_V C j : ℕ} {k p M_m F_wt : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k) (hF_nn : 0 ≤ F_wt)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    {y : StepItem n} (hy : y ∈ validStepItemsL n d D_V C j)
    {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)}
    (hps : y.2.1.1 = (G₀, G'₀) :: rest₀)
    {wG₀ wG'₀ : ℝ}
    (hwGG' : |wG₀ * wG'₀| ≤
      4 * F_wt * stdWeight k p (augLeftOfMid G₀) * stdWeight k p (augLeftOfMid G'₀)) :
    let E_tot := (AugShape.ofRibbon y.1.1).vertexExcess + chainVertexExcessSum y.2.1.1 y.2.1.2 +
      (AugShape.ofRibbon y.1.2).vertexExcess
    |leftCondWeight n d D_V k p y.1.1 * leftCondWeight n d D_V k p y.1.2 * wG₀ * wG'₀ *
        chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2| ≤
      F_wt * (2 : ℝ) ^ (2 * j + 5) * M_m ^ (2 * E_tot) * (k / (n : ℝ)) ^ E_tot *
        (Real.sqrt (p / (1 - p))) ^ (AugShape.ofRibbon (stepComp y)).E.card := by
  classical
  intro E_tot
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hL, hLsp, hL', hL'sp, hch, ⟨G₁, G'₁, r₁, hps1, hrestSp⟩, _, _, _⟩ :=
    validStepItemsL_props hy
  have hEq1 : (G₀, G'₀) :: rest₀ = (G₁, G'₁) :: r₁ := hps.symm.trans hps1
  rcases List.cons.inj hEq1 with ⟨hpair, rfl⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  obtain ⟨hval, _, hU, hUsp⟩ := mem_validChainItems.mp hch
  have hval' := hval; rw [hps] at hval'
  obtain ⟨_, _, _, hEq', _, hG₀, hG'₀, _, _, _, _, _⟩ := hval'
  rcases List.cons.inj hEq' with ⟨hpair', _⟩
  rcases Prod.mk.inj hpair' with ⟨rfl, rfl⟩
  have hrestVal := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hrestSp).1
  have hrestSpAll := (Finset.mem_filter.mp hrestSp).2
  have hlen_r := isValidMidIntChainSk_length hrestVal
  have hx_rest : ((rest₀, y.2.1.2), y.2.2) ∈ validChainItems n d D_V C j :=
    mem_validChainItems.mpr ⟨hrestVal, hrestSpAll, hU, hUsp⟩
  -- Factor-2 bound for `leftCondWeight` from `leftCondWeight_sub_abs_le`:
  have hleft2 : ∀ U ∈ augLeftSet n d D_V, U.IsSparse 9 →
      |leftCondWeight n d D_V k p U| ≤ 2 * stdWeight k p U := fun U hUm hUsp ↦ by
    have h1 := leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hUm hUsp
    have hnn := stdWeight_nonneg hp0 hp1 hk U
    rw [abs_of_nonneg hnn] at h1
    have hle : |leftCondWeight n d D_V k p U| - stdWeight k p U ≤
        |leftCondWeight n d D_V k p U - stdWeight k p U| := by
      have := abs_sub_abs_le_abs_sub (leftCondWeight n d D_V k p U) (stdWeight k p U)
      rwa [abs_of_nonneg hnn] at this
    nlinarith
  have hwL := hleft2 y.1.1 hL hLsp
  have hwL' := hleft2 y.1.2 hL' hL'sp
  have hwCh := chainCondWeight_abs_le (k := k) hp0 hp12 h8 hx_rest hlen_r
  dsimp only at hwCh
  have hstd_le : ∀ (U : AugRibbon n), U.A.card ≤ d → U.B.card ≤ d →
      stdWeight k p U ≤ M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) *
        (k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
        (Real.sqrt (p / (1 - p))) ^ U.E.card := fun U hA hB ↦ by
    have h := (stdWeight_nonneg_and_le hp0 hp1 hk hMm_ge1 hMm hA hB).2
    linarith [show M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) *
        ((k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ U.E.card) =
        M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) *
        (k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
        (Real.sqrt (p / (1 - p))) ^ U.E.card by ring]
  let x_r : ChainItem n := ((rest₀, y.2.1.2), y.2.2)
  have hrest_fac_AB : ∀ i : Fin (2 * j + 1),
      (chainFactor x_r hlen_r i).A.card ≤ d ∧ (chainFactor x_r hlen_r i).B.card ≤ d := fun i ↦ by
    have hhi : i.1 < (chainFactorList rest₀ y.2.2).length := by
      rw [chainFactorList_length, hlen_r]; exact i.2
    have hroles := chainFactorList_roles rest₀ y.2.2 i.1 hhi
    change ((chainFactorList rest₀ y.2.2)[i.1]'hhi).A.card ≤ d ∧
      ((chainFactorList rest₀ y.2.2)[i.1]'hhi).B.card ≤ d
    rcases lt_trichotomy i.1 rest₀.length with hlt | heq | hgt
    · obtain ⟨q, hq, hEq⟩ := hroles.2.1 hlt
      have hq1 := (isValidMidIntChainSk_mem_props hrestVal q hq).1
      have hp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
      rw [hEq]; exact ⟨hp.2.1, hp.2.2.1⟩
    · have hEq := hroles.1 heq
      have hT₀sk := (isValidMidIntChainSk_pieces hrestVal).1
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      have hT₀v : y.2.1.2 ∈ validMiddleMidSkeletons n d D_V := by
        have hrec : ∀ {m : ℕ} {ps' : List (Ribbon n × Ribbon n)} {T' : Ribbon n},
            IsValidMidIntChainSk n d D_V C m ps' T' → T' ∈ validMiddleMidSkeletons n d D_V :=
          fun {m} ↦ by
            induction m with
            | zero => intro _ _ ⟨_, h, _⟩; exact h
            | succ m ih => intro _ _ ⟨_, _, _, _, h, _⟩; exact ih h
        exact hrec hrestVal
      have hp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1
      rw [hEq, show y.2.2.A = y.2.1.2.A from congrArg Ribbon.A hsk,
        show y.2.2.B = y.2.1.2.B from congrArg Ribbon.B hsk]
      exact ⟨hp.2.1, hp.2.2.1⟩
    · obtain ⟨q, hq, hEq⟩ := hroles.2.2 hgt
      have hq2 := (isValidMidIntChainSk_mem_props hrestVal q hq).2.1
      have hp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
      rw [hEq]; exact ⟨hp.2.2.1, hp.2.1⟩
  have hrest_ex : ∑ i : Fin (2 * j + 1), (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess
      = chainVertexExcessSum rest₀ y.2.1.2 := by
    have hO : chainOrbitTuple j x_r ∈ chainFactorOrbits n d D_V C j :=
      mem_chainFactorOrbits_of_mem hx_rest
    let O_r : {O // O ∈ chainFactorOrbits n d D_V C j} := ⟨_, hO⟩
    let orb_r : {orb // orb ∈ chainPermOrbits O_r} :=
      ⟨@Finset.image _ _ (Classical.decEq _)
          (fun σ : Equiv.Perm (Fin n) ↦ x_r.mapPerm σ) Finset.univ,
        mem_chainPermOrbits_of_mem hx_rest rfl⟩
    have hx_in : x_r ∈ orb_r.1 :=
      (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr
        ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x_r⟩
    obtain ⟨σ, hσ⟩ := ((chainPermOrbitRep_props orb_r).2.2.2 x_r).mp hx_in
    have h1 := (chainFactorShape_props O_r orb_r).2.2.2.2
    have h2 : ∀ i : Fin (2 * j + 1),
        (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess =
          (chainFactorShape O_r i).vertexExcess := fun i ↦ by
      have hrib := chainFactorShape_ribbons_eq_of_mem O_r orb_r hx_in hlen_r i
      have hR := AugShape.mem_ofRibbon_ribbons (n := n) (chainFactor x_r hlen_r i)
      obtain ⟨φ, _, hφ⟩ := Finset.mem_image.mp (hrib.symm ▸ hR)
      rw [ofRibbon_vertexExcess]
      simp only [AugShape.vertexExcess_eq]
      have hV : (chainFactor x_r hlen_r i).V = Finset.univ.map φ := congrArg AugRibbon.V hφ.symm
      have hA : (chainFactor x_r hlen_r i).A = (chainFactorShape O_r i).U.map φ :=
        congrArg AugRibbon.A hφ.symm
      have hB : (chainFactor x_r hlen_r i).B = (chainFactorShape O_r i).V.map φ :=
        congrArg AugRibbon.B hφ.symm
      rw [hV, hA, hB, Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    have h3 : chainVertexExcessSum (chainPermOrbitRep orb_r).1.1 (chainPermOrbitRep orb_r).1.2 =
        chainVertexExcessSum rest₀ y.2.1.2 := by
      have haux : ∀ (ps' : List (Ribbon n × Ribbon n)) (T' : Ribbon n),
          chainVertexExcessSum (ps'.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T'.mapPerm σ) =
            chainVertexExcessSum ps' T' := by
        intro ps' T'; induction ps' with
        | nil => simp
        | cons q r ih =>
          rcases q with ⟨G₁, G'₁⟩
          simp only [List.map_cons, chainVertexExcessSum_cons]; rw [ih]; simp
      have h4 := congrArg (fun x : ChainItem n ↦ chainVertexExcessSum x.1.1 x.1.2) hσ
      exact (haux _ _).symm.trans h4
    rw [Finset.sum_congr rfl fun i _ ↦ h2 i, h1, h3]
  have hrest_E : ∑ i : Fin (2 * j + 1), (chainFactor x_r hlen_r i).E.card =
      (augChainOfSk rest₀ y.2.2).E.card := by
    have hE_all := (augChainOfSk_fields_eq_chainFactor hx_rest hlen_r).2.2.2.1
    change _ = (augChainOfSk x_r.1.1 x_r.2).E.card
    rw [hE_all]
    have hms : ∀ (s : Finset (Fin (2 * j + 1))) (f : Fin (2 * j + 1) → Multiset (NonDiagEdge n)),
        (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]
    exact (hms Finset.univ _).symm
  have hE_tot_sum : (AugShape.ofRibbon y.1.1).vertexExcess +
      (AugShape.ofRibbon y.1.2).vertexExcess +
      (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess +
      (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess +
      chainVertexExcessSum rest₀ y.2.1.2 = E_tot := by
    dsimp only [E_tot]
    rw [hps, chainVertexExcessSum_cons, ofRibbon_vertexExcess (augLeftOfMid G₀),
      ofRibbon_vertexExcess (augLeftOfMid G'₀)]
    change _ + _ + ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
      ((G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2) + _ = _
    push_cast; ring
  have hE_card_sum : y.1.1.E.card + y.1.2.E.card + (augLeftOfMid G₀).E.card +
      (augLeftOfMid G'₀).E.card + (augChainOfSk rest₀ y.2.2).E.card =
      (AugShape.ofRibbon (stepComp y)).E.card := by
    rw [ofRibbon_E_card (stepComp y)]
    change _ = (y.1.1.E + (augChainOfSk y.2.1.1 y.2.2).E + y.1.2.E).card
    rw [hps]
    change _ = (y.1.1.E + ((augLeftOfMid G₀).E + (augChainOfSk rest₀ y.2.2).E +
      (augLeftOfMid G'₀).E) + y.1.2.E).card
    simp only [Multiset.card_add]; omega
  have hE_tot_pos : 0 < E_tot := by
    have h1 := chainVertexExcessSum_ge_half_depth hval
    have h2 : 0 ≤ (AugShape.ofRibbon y.1.1).vertexExcess :=
      le_trans (by positivity) (AugShape.ofRibbon y.1.1).vertexExcess_ge.2
    have h3 : 0 ≤ (AugShape.ofRibbon y.1.2).vertexExcess :=
      le_trans (by positivity) (AugShape.ofRibbon y.1.2).vertexExcess_ge.2
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    dsimp only [E_tot]; linarith
  have hG₀p := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1
  have hG'₀p := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_div, Real.zero_rpow hE_tot_pos.ne', mul_zero, zero_mul]
    have hstd0 : ∀ U : AugRibbon n, 0 < (AugShape.ofRibbon U).vertexExcess →
        stdWeight 0 p U = 0 := fun U hpos ↦ by
      simp only [stdWeight_eq, ribbonCoeff_eq]
      have h1 : (U.V.card : ℝ) - ((U.A.card + U.B.card : ℕ) : ℝ) / 2 =
          (AugShape.ofRibbon U).vertexExcess := (ofRibbon_vertexExcess U).symm
      change AugRibbon.mFactor p U.toRibbon *
        ((0 / (n : ℝ)) ^ ((U.V.card : ℝ) - ((U.A.card + U.B.card : ℕ) : ℝ) / 2) * _) = 0
      rw [h1, zero_div, Real.zero_rpow hpos.ne', zero_mul, mul_zero]
    have hprod_le : |leftCondWeight n d D_V 0 p y.1.1 * leftCondWeight n d D_V 0 p y.1.2 *
          wG₀ * wG'₀ * chainCondWeight n d D_V C 0 p rest₀ y.2.1.2 y.2.2| ≤
        F_wt * (2 : ℝ) ^ (2 * j + 5) *
          (stdWeight 0 p y.1.1 * stdWeight 0 p y.1.2 * stdWeight 0 p (augLeftOfMid G₀) *
            stdWeight 0 p (augLeftOfMid G'₀) *
            ∏ i : Fin (2 * j + 1), |stdWeight 0 p (chainFactor x_r hlen_r i)|) := by
      rw [show leftCondWeight n d D_V 0 p y.1.1 * leftCondWeight n d D_V 0 p y.1.2 * wG₀ * wG'₀ *
            chainCondWeight n d D_V C 0 p rest₀ y.2.1.2 y.2.2 =
          leftCondWeight n d D_V 0 p y.1.1 * leftCondWeight n d D_V 0 p y.1.2 * (wG₀ * wG'₀) *
            chainCondWeight n d D_V C 0 p rest₀ y.2.1.2 y.2.2 by ring]
      simp only [abs_mul]
      have h1 := mul_le_mul hwL hwL' (abs_nonneg _) (by
        have := stdWeight_nonneg hp0 hp1 hk y.1.1; positivity)
      have h2 := mul_le_mul h1 hwGG' (abs_nonneg _) (by
        have := stdWeight_nonneg hp0 hp1 hk y.1.1; have := stdWeight_nonneg hp0 hp1 hk y.1.2
        positivity)
      have h3 := mul_le_mul h2 hwCh (abs_nonneg _) (by
        have := stdWeight_nonneg hp0 hp1 hk y.1.1; have := stdWeight_nonneg hp0 hp1 hk y.1.2
        have := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G₀)
        have := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G'₀); positivity)
      simp only [abs_mul] at h3
      refine h3.trans_eq ?_
      have hpow : (2 : ℝ) * 2 * 4 * (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ (2 * j + 5) := by
        rw [show 2 * j + 5 = (2 * j + 1) + 4 by omega, pow_add]; ring
      calc 2 * stdWeight 0 p y.1.1 * (2 * stdWeight 0 p y.1.2) *
            (4 * F_wt * stdWeight 0 p (augLeftOfMid G₀) * stdWeight 0 p (augLeftOfMid G'₀)) *
            ((2 : ℝ) ^ (2 * j + 1) *
              ∏ i : Fin (2 * j + 1), |stdWeight 0 p (chainFactor x_r hlen_r i)|)
          = F_wt * ((2 : ℝ) * 2 * 4 * (2 : ℝ) ^ (2 * j + 1)) *
              (stdWeight 0 p y.1.1 * stdWeight 0 p y.1.2 * stdWeight 0 p (augLeftOfMid G₀) *
                stdWeight 0 p (augLeftOfMid G'₀) *
                ∏ i : Fin (2 * j + 1), |stdWeight 0 p (chainFactor x_r hlen_r i)|) := by ring
        _ = _ := by rw [hpow]
    have hzero : stdWeight 0 p y.1.1 * stdWeight 0 p y.1.2 * stdWeight 0 p (augLeftOfMid G₀) *
          stdWeight 0 p (augLeftOfMid G'₀) *
          ∏ i : Fin (2 * j + 1), |stdWeight 0 p (chainFactor x_r hlen_r i)| = 0 := by
      by_contra hne
      have hpos_ex : 0 < (AugShape.ofRibbon y.1.1).vertexExcess ∨
          0 < (AugShape.ofRibbon y.1.2).vertexExcess ∨
          0 < (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess ∨
          0 < (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess ∨
          ∃ i : Fin (2 * j + 1),
            0 < (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess := by
        by_contra hno; push Not at hno
        have hsum0 : ∑ i : Fin (2 * j + 1),
            (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ hno.2.2.2.2 i
        rw [hrest_ex] at hsum0; linarith
      rcases hpos_ex with h | h | h | h | ⟨i, h⟩
      · exact hne (by rw [hstd0 _ h]; ring)
      · exact hne (by rw [hstd0 _ h]; ring)
      · exact hne (by rw [hstd0 _ h]; ring)
      · exact hne (by rw [hstd0 _ h]; ring)
      · have hpi : ∏ i : Fin (2 * j + 1), |stdWeight 0 p (chainFactor x_r hlen_r i)| = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hstd0 _ h, abs_zero])
        exact hne (by rw [hpi, mul_zero])
    rw [hzero, mul_zero] at hprod_le; exact hprod_le
  · have hkn_pos : 0 < k / (n : ℝ) := div_pos (lt_of_le_of_ne hk (Ne.symm hk0)) hn_pos
    have hMm_pos : 0 < M_m := by linarith
    have hrest_prod : ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x_r hlen_r i)| ≤
        M_m ^ (2 * chainVertexExcessSum rest₀ y.2.1.2) *
          (k / (n : ℝ)) ^ chainVertexExcessSum rest₀ y.2.1.2 *
          (Real.sqrt (p / (1 - p))) ^ (augChainOfSk rest₀ y.2.2).E.card := by
      calc ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x_r hlen_r i)|
          ≤ ∏ i : Fin (2 * j + 1),
              (M_m ^ (2 * (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess) *
                (k / (n : ℝ)) ^ (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess *
                (Real.sqrt (p / (1 - p))) ^ (chainFactor x_r hlen_r i).E.card) :=
            prod_le_prod_nn' Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              rw [abs_of_nonneg (stdWeight_nonneg hp0 hp1 hk _)]
              exact hstd_le _ (hrest_fac_AB i).1 (hrest_fac_AB i).2
        _ = (∏ i : Fin (2 * j + 1),
              M_m ^ (2 * (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess)) *
            (∏ i : Fin (2 * j + 1),
              (k / (n : ℝ)) ^ (AugShape.ofRibbon (chainFactor x_r hlen_r i)).vertexExcess) *
            (∏ i : Fin (2 * j + 1),
              (Real.sqrt (p / (1 - p))) ^ (chainFactor x_r hlen_r i).E.card) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = M_m ^ (2 * chainVertexExcessSum rest₀ y.2.1.2) *
            (k / (n : ℝ)) ^ chainVertexExcessSum rest₀ y.2.1.2 *
            (Real.sqrt (p / (1 - p))) ^ (augChainOfSk rest₀ y.2.2).E.card := by
            rw [← Real.rpow_sum_of_pos hMm_pos, ← Finset.mul_sum, hrest_ex,
              ← Real.rpow_sum_of_pos hkn_pos, hrest_ex, Finset.prod_pow_eq_pow_sum, hrest_E]
    have hL_bd := hstd_le y.1.1 (augLeftSet_AB_le hL).1 (augLeftSet_AB_le hL).2
    have hL'_bd := hstd_le y.1.2 (augLeftSet_AB_le hL').1 (augLeftSet_AB_le hL').2
    have hG₀_bd := hstd_le (augLeftOfMid G₀) hG₀p.2.1 hG₀p.2.2.1
    have hG'₀_bd := hstd_le (augLeftOfMid G'₀) hG'₀p.2.1 hG'₀p.2.2.1
    have h1 := mul_le_mul (hwL.trans (mul_le_mul_of_nonneg_left hL_bd (by norm_num)))
      (hwL'.trans (mul_le_mul_of_nonneg_left hL'_bd (by norm_num))) (abs_nonneg _) (by positivity)
    have hwGG'_bd : |wG₀ * wG'₀| ≤ 4 * F_wt *
        (M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess) *
          (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G₀).E.card) *
        (M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess) *
          (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G'₀).E.card) := by
      refine hwGG'.trans ?_
      have hnn1 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G₀)
      have hnn2 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G'₀)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG₀_bd (by positivity)) hG'₀_bd hnn2
        (by positivity)
    have h2 := mul_le_mul h1 hwGG'_bd (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul h2
      (hwCh.trans (mul_le_mul_of_nonneg_left hrest_prod (by positivity)))
      (abs_nonneg _) (by positivity)
    rw [show leftCondWeight n d D_V k p y.1.1 * leftCondWeight n d D_V k p y.1.2 * wG₀ * wG'₀ *
          chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2 =
        leftCondWeight n d D_V k p y.1.1 * leftCondWeight n d D_V k p y.1.2 * (wG₀ * wG'₀) *
          chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2 by ring]
    simp only [abs_mul] at h3 ⊢
    refine h3.trans_eq ?_
    have hpow2 : (2 : ℝ) * 2 * 4 * (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ (2 * j + 5) := by
      rw [show 2 * j + 5 = (2 * j + 1) + 4 by omega, pow_add]; ring
    have hMm_comb :
        M_m ^ (2 * (AugShape.ofRibbon y.1.1).vertexExcess) *
        M_m ^ (2 * (AugShape.ofRibbon y.1.2).vertexExcess) *
        M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess) *
        M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess) *
        M_m ^ (2 * chainVertexExcessSum rest₀ y.2.1.2) = M_m ^ (2 * E_tot) := by
      rw [← Real.rpow_add hMm_pos, ← Real.rpow_add hMm_pos, ← Real.rpow_add hMm_pos,
        ← Real.rpow_add hMm_pos]
      congr 1; linarith
    have hkn_comb :
        (k / (n : ℝ)) ^ (AugShape.ofRibbon y.1.1).vertexExcess *
        (k / (n : ℝ)) ^ (AugShape.ofRibbon y.1.2).vertexExcess *
        (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess *
        (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess *
        (k / (n : ℝ)) ^ chainVertexExcessSum rest₀ y.2.1.2 = (k / (n : ℝ)) ^ E_tot := by
      rw [← Real.rpow_add hkn_pos, ← Real.rpow_add hkn_pos, ← Real.rpow_add hkn_pos,
        ← Real.rpow_add hkn_pos, hE_tot_sum]
    have hp_comb :
        (Real.sqrt (p / (1 - p))) ^ y.1.1.E.card *
        (Real.sqrt (p / (1 - p))) ^ y.1.2.E.card *
        (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G₀).E.card *
        (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G'₀).E.card *
        (Real.sqrt (p / (1 - p))) ^ (augChainOfSk rest₀ y.2.2).E.card =
        (Real.sqrt (p / (1 - p))) ^ (AugShape.ofRibbon (stepComp y)).E.card := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hE_card_sum]
    calc _ = F_wt * ((2 : ℝ) * 2 * 4 * (2 : ℝ) ^ (2 * j + 1)) *
            (M_m ^ (2 * (AugShape.ofRibbon y.1.1).vertexExcess) *
              M_m ^ (2 * (AugShape.ofRibbon y.1.2).vertexExcess) *
              M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess) *
              M_m ^ (2 * (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess) *
              M_m ^ (2 * chainVertexExcessSum rest₀ y.2.1.2)) *
            ((k / (n : ℝ)) ^ (AugShape.ofRibbon y.1.1).vertexExcess *
              (k / (n : ℝ)) ^ (AugShape.ofRibbon y.1.2).vertexExcess *
              (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G₀)).vertexExcess *
              (k / (n : ℝ)) ^ (AugShape.ofRibbon (augLeftOfMid G'₀)).vertexExcess *
              (k / (n : ℝ)) ^ chainVertexExcessSum rest₀ y.2.1.2) *
            ((Real.sqrt (p / (1 - p))) ^ y.1.1.E.card *
              (Real.sqrt (p / (1 - p))) ^ y.1.2.E.card *
              (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G₀).E.card *
              (Real.sqrt (p / (1 - p))) ^ (augLeftOfMid G'₀).E.card *
              (Real.sqrt (p / (1 - p))) ^ (augChainOfSk rest₀ y.2.2).E.card) := by ring
      _ = _ := by rw [hpow2, hMm_comb, hkn_comb, hp_comb]

/-- Helper: `x ^ z = (√x ^ z) ^ 2` for `0 ≤ x` and `z : ℤ`. -/
private lemma zpow_eq_sqrt_zpow_sq' {x : ℝ} (hx : 0 ≤ x) (z : ℤ) :
    x ^ z = ((Real.sqrt x) ^ z) ^ 2 := by
  rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm z ((2 : ℕ) : ℤ), _root_.zpow_mul,
    zpow_natCast, Real.sq_sqrt hx]

/-- Helper: algebraic scalar inequality for `step_single_core`. -/
private lemma step_core_algebra {n d D_V j k_i : ℕ} {M_m B_c K_dec E_tot w_τ : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : j ≤ 2 * d)
    (hMm : 1 ≤ M_m) (hBc : 1 ≤ B_c) (hK_nn : 0 ≤ K_dec)
    (hEw : E_tot = w_τ + (k_i : ℝ)) (hw_nn : 0 ≤ w_τ)
    (hdecay : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec ≤ 1) :
    (3 * (d : ℝ)) ^ (2 * j + 5) * (40 : ℝ) ^ (2 * j + 5) * (2 : ℝ) ^ (2 * j + 5) *
      (2 : ℝ) ^ (k_i + 1) * ((d.factorial : ℝ) ^ 2 * Real.sqrt (d.factorial : ℝ)) *
      (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot * M_m ^ (2 * E_tot) * (2 : ℝ) ^ (21 * E_tot) *
      ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) * K_dec ^ E_tot *
      (Real.sqrt (n : ℝ)) ^ (6 * d) ≤
      (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hE_nn : 0 ≤ E_tot := by linarith [Nat.cast_nonneg (α := ℝ) k_i]
  have h2j5_le : 2 * j + 5 ≤ 9 * d := by omega
  have hki_le : (k_i : ℝ) ≤ E_tot := by linarith
  have h3DV : (((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ =
      (3 * (D_V : ℝ)) ^ E_tot := by
    have h3pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_add h3pos, hEw, add_comm]; push_cast; rfl
  have h2ki : (2 : ℝ) ^ k_i ≤ (2 : ℝ) ^ E_tot := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
  have hM2 : M_m ^ (2 * E_tot) = (M_m ^ 2) ^ E_tot := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have h221 : (2 : ℝ) ^ (21 * E_tot) = ((2 : ℝ) ^ 21) ^ E_tot := by
    rw [← Real.rpow_natCast (2 : ℝ) 21, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hE_part : (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot * M_m ^ (2 * E_tot) *
      (2 : ℝ) ^ (21 * E_tot) *
      ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) * K_dec ^ E_tot ≤ 1 := by
    rw [h3DV, hM2, h221]
    calc _ ≤ (2 : ℝ) ^ E_tot * (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot * (M_m ^ 2) ^ E_tot *
            ((2 : ℝ) ^ 21) ^ E_tot * (3 * (D_V : ℝ)) ^ E_tot * K_dec ^ E_tot := by gcongr
      _ = ((2 * (4 * (d : ℝ)) * (2 : ℝ) ^ 21) * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
            K_dec) ^ E_tot := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec) ^ E_tot := by
          refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
          have hcoef : (2 : ℝ) * (4 * (d : ℝ)) * (2 : ℝ) ^ 21 ≤ 2 ^ 90 * (d : ℝ) ^ 11 := by
            have hd10 : (1 : ℝ) ≤ (d : ℝ) ^ 10 := one_le_pow₀ hd_ge1
            have h8 : (2 : ℝ) * 4 * 2 ^ 21 ≤ 2 ^ 90 := by norm_num
            calc (2 : ℝ) * (4 * (d : ℝ)) * (2 : ℝ) ^ 21
                = (2 * 4 * 2 ^ 21) * (d : ℝ) * 1 := by ring
              _ ≤ 2 ^ 90 * (d : ℝ) * (d : ℝ) ^ 10 := by gcongr
              _ = 2 ^ 90 * (d : ℝ) ^ 11 := by ring
          gcongr
      _ ≤ 1 := Real.rpow_le_one (by positivity) hdecay hE_nn
  have h240 : (3 * (d : ℝ)) ^ (2 * j + 5) * (40 : ℝ) ^ (2 * j + 5) * (2 : ℝ) ^ (2 * j + 5) ≤
      (240 ^ 9 * (d : ℝ) ^ 9) ^ d := by
    rw [← mul_pow, ← mul_pow, show 3 * (d : ℝ) * 40 * 2 = 240 * (d : ℝ) by ring]
    calc (240 * (d : ℝ)) ^ (2 * j + 5)
        ≤ (240 * (d : ℝ)) ^ (9 * d) := pow_le_pow_right₀ (by linarith) h2j5_le
      _ = ((240 * (d : ℝ)) ^ 9) ^ d := pow_mul _ 9 d
      _ = (240 ^ 9 * (d : ℝ) ^ 9) ^ d := by rw [mul_pow]
  have hfac : (d.factorial : ℝ) ^ 2 * Real.sqrt (d.factorial : ℝ) ≤ ((d : ℝ) ^ 3) ^ d := by
    have hfl : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    have hf1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hsq : Real.sqrt (d.factorial : ℝ) ≤ (d.factorial : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc (d.factorial : ℝ) ^ 2 * Real.sqrt (d.factorial : ℝ)
        ≤ (d.factorial : ℝ) ^ 2 * (d.factorial : ℝ) := by gcongr
      _ = (d.factorial : ℝ) ^ 3 := by ring
      _ ≤ ((d : ℝ) ^ d) ^ 3 := pow_le_pow_left₀ (by positivity) hfl 3
      _ = ((d : ℝ) ^ 3) ^ d := by rw [← pow_mul, mul_comm d 3, pow_mul]
  have hn_pow : (Real.sqrt (n : ℝ)) ^ (6 * d) ≤ ((n : ℝ) ^ 4) ^ d := by
    have hsq : (Real.sqrt (n : ℝ)) ^ (6 * d) = ((n : ℝ) ^ 3) ^ d := by
      rw [show 6 * d = 2 * (3 * d) by ring, pow_mul, Real.sq_sqrt (by positivity), pow_mul]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hn_ge1 (by omega)) d
  have h2_d : (2 : ℝ) * (240 ^ 9 * (d : ℝ) ^ 9) ^ d * ((d : ℝ) ^ 3) ^ d * ((n : ℝ) ^ 4) ^ d ≤
      (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := le_self_pow₀ (by norm_num) (by omega)
    calc (2 : ℝ) * (240 ^ 9 * (d : ℝ) ^ 9) ^ d * ((d : ℝ) ^ 3) ^ d * ((n : ℝ) ^ 4) ^ d
        ≤ (2 : ℝ) ^ d * (240 ^ 9 * (d : ℝ) ^ 9) ^ d * ((d : ℝ) ^ 3) ^ d * ((n : ℝ) ^ 4) ^ d := by
          gcongr
      _ = (2 * (240 ^ 9 * (d : ℝ) ^ 9) * (d : ℝ) ^ 3 * (n : ℝ) ^ 4) ^ d := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
      _ ≤ (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have hnum : (2 : ℝ) * 240 ^ 9 ≤ 2 ^ 80 := by norm_num
          have hre : 2 * (240 ^ 9 * (d : ℝ) ^ 9) * (d : ℝ) ^ 3 * (n : ℝ) ^ 4 =
              (2 * 240 ^ 9) * (d : ℝ) ^ 12 * (n : ℝ) ^ 4 := by ring
          rw [hre]; gcongr
  have hre : (3 * (d : ℝ)) ^ (2 * j + 5) * (40 : ℝ) ^ (2 * j + 5) * (2 : ℝ) ^ (2 * j + 5) *
        (2 : ℝ) ^ (k_i + 1) * ((d.factorial : ℝ) ^ 2 * Real.sqrt (d.factorial : ℝ)) *
        (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot * M_m ^ (2 * E_tot) * (2 : ℝ) ^ (21 * E_tot) *
        ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) * K_dec ^ E_tot *
        (Real.sqrt (n : ℝ)) ^ (6 * d) =
      (2 * ((3 * (d : ℝ)) ^ (2 * j + 5) * (40 : ℝ) ^ (2 * j + 5) * (2 : ℝ) ^ (2 * j + 5)) *
        ((d.factorial : ℝ) ^ 2 * Real.sqrt (d.factorial : ℝ)) * (Real.sqrt (n : ℝ)) ^ (6 * d)) *
      ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot * M_m ^ (2 * E_tot) *
        (2 : ℝ) ^ (21 * E_tot) *
        ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) * K_dec ^ E_tot) := by
    rw [pow_succ (2 : ℝ) k_i]; ring
  rw [hre]
  calc _ ≤ (2 * (240 ^ 9 * (d : ℝ) ^ 9) ^ d * ((d : ℝ) ^ 3) ^ d * ((n : ℝ) ^ 4) ^ d) * 1 :=
        mul_le_mul (by gcongr) hE_part (by positivity) (by positivity)
    _ = _ := mul_one _
    _ ≤ _ := h2_d

/-- Pure scalar edge/vertex power cancellation helper for `step_single_core`. -/
private lemma step_pn_comb {n d e_card s_card d_card M r_need : ℕ} {p E_tot : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hneed_le : r_need ≤ s_card + 2 * d_card)
    (hcharge : M + r_need ≤ s_card + 2 * d_card + 4 * d)
    (htrade : (M : ℝ) ≤ E_tot + 2 * (d : ℝ)) :
    (Real.sqrt (p / (1 - p))) ^ e_card *
      ((Real.sqrt ((1 - p) / p)) ^ ((e_card : ℤ) - (s_card : ℤ) - 2 * (d_card : ℤ))) *
      (Real.sqrt (n : ℝ)) ^ M ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot * (Real.sqrt (n : ℝ)) ^ (6 * d) *
        (Real.sqrt (2 * p)) ^ r_need := by
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsp_pos : 0 < Real.sqrt (p / (1 - p)) := by positivity
  have hinv_eq : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  set e_eff := s_card + 2 * d_card
  have hp_simp : (Real.sqrt (p / (1 - p))) ^ e_card *
      ((Real.sqrt ((1 - p) / p)) ^ ((e_card : ℤ) - (s_card : ℤ) - 2 * (d_card : ℤ))) =
      (Real.sqrt (p / (1 - p))) ^ e_eff := by
    rw [hinv_eq, _root_.inv_zpow', ← zpow_natCast _ e_card, ← zpow_add₀ hsp_pos.ne']
    rw [show (e_card : ℤ) + -((e_card : ℤ) - (s_card : ℤ) - 2 * (d_card : ℤ)) =
        (e_eff : ℤ) by dsimp only [e_eff]; push_cast; ring, zpow_natCast]
  have h2p_le1 : Real.sqrt (2 * p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsp_le : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - p)]; nlinarith
  have h2np_ge1 : 1 ≤ Real.sqrt (2 * (n : ℝ) * p) := Real.one_le_sqrt.mpr (by linarith)
  have h2np_le_n : Real.sqrt (2 * (n : ℝ) * p) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_mul : Real.sqrt (2 * p) * Real.sqrt (n : ℝ) = Real.sqrt (2 * (n : ℝ) * p) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  set e_rem := e_eff - r_need
  have he_split : e_eff = e_rem + r_need := by omega
  have hrem_bd : (Real.sqrt (2 * p)) ^ e_rem * (Real.sqrt (n : ℝ)) ^ M ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ M * (Real.sqrt (n : ℝ)) ^ (4 * d) := by
    by_cases hM : M ≤ e_rem
    · rw [show e_rem = M + (e_rem - M) by omega, pow_add, mul_comm ((Real.sqrt (2 * p)) ^ M),
        mul_assoc, ← mul_pow, hsqrt_mul, mul_comm ((Real.sqrt (2 * p)) ^ (e_rem - M))]
      have h1 : (Real.sqrt (2 * p)) ^ (e_rem - M) ≤ 1 := pow_le_one₀ (by positivity) h2p_le1
      have h2 : (1 : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ (4 * d) :=
        one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    · have hdiff : M - e_rem ≤ 4 * d := by omega
      rw [show M = e_rem + (M - e_rem) by omega, pow_add, ← mul_assoc, ← mul_pow, hsqrt_mul]
      have h1 : (Real.sqrt (2 * (n : ℝ) * p)) ^ e_rem ≤
          (Real.sqrt (2 * (n : ℝ) * p)) ^ (e_rem + (M - e_rem)) :=
        pow_le_pow_right₀ h2np_ge1 (by omega)
      have h2 : (Real.sqrt (n : ℝ)) ^ (M - e_rem) ≤ (Real.sqrt (n : ℝ)) ^ (4 * d) :=
        pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) hdiff
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hvI_pow : (Real.sqrt (2 * (n : ℝ) * p)) ^ M ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot * (Real.sqrt (n : ℝ)) ^ (2 * d) := by
    calc (Real.sqrt (2 * (n : ℝ) * p)) ^ M
        = (Real.sqrt (2 * (n : ℝ) * p)) ^ (M : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ (E_tot + 2 * (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h2np_ge1 htrade
      _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot *
          (Real.sqrt (2 * (n : ℝ) * p)) ^ ((2 * d : ℕ) : ℝ) := by
          rw [Real.rpow_add (by positivity)]; push_cast; rfl
      _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot * (Real.sqrt (2 * (n : ℝ) * p)) ^ (2 * d) := by
          rw [Real.rpow_natCast]
      _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot * (Real.sqrt (n : ℝ)) ^ (2 * d) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2np_le_n _) (by positivity)
  rw [hp_simp]
  calc (Real.sqrt (p / (1 - p))) ^ e_eff * (Real.sqrt (n : ℝ)) ^ M
      ≤ (Real.sqrt (2 * p)) ^ e_eff * (Real.sqrt (n : ℝ)) ^ M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsp_le _) (by positivity)
    _ = ((Real.sqrt (2 * p)) ^ e_rem * (Real.sqrt (n : ℝ)) ^ M) *
        (Real.sqrt (2 * p)) ^ r_need := by rw [he_split, pow_add]; ring
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ M * (Real.sqrt (n : ℝ)) ^ (4 * d)) *
        (Real.sqrt (2 * p)) ^ r_need :=
        mul_le_mul_of_nonneg_right hrem_bd (by positivity)
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot * (Real.sqrt (n : ℝ)) ^ (2 * d) *
          (Real.sqrt (n : ℝ)) ^ (4 * d)) * (Real.sqrt (2 * p)) ^ r_need :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvI_pow (by positivity))
          (by positivity)
    _ = _ := by
        rw [mul_assoc ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot), ← pow_add,
          show 2 * d + 4 * d = 6 * d by ring]

/-- Pure scalar assembly for `step_single_core` (avoids `whnf` on shape terms). -/
private lemma step_frob_assemble {D_step W_abs S_tr F_wt D_hi dv_ex W_hi kn_E pE_r two21E fac_r
    dv_w p_rem n_vI np_E n6d p_need p_ex target : ℝ}
    (hW_nn : 0 ≤ W_abs) (hS_nn : 0 ≤ S_tr) (hF_nn : 0 ≤ F_wt)
    (hDhi_nn : 0 ≤ D_hi) (hdvex_nn : 0 ≤ dv_ex) (hWhi_nn : 0 ≤ W_hi) (hkn_nn : 0 ≤ kn_E)
    (hpE_nn : 0 ≤ pE_r) (h221_nn : 0 ≤ two21E) (hfac_nn : 0 ≤ fac_r) (hdvw_nn : 0 ≤ dv_w)
    (hnp_nn : 0 ≤ np_E) (hn6d_nn : 0 ≤ n6d)
    (hpneed_nn : 0 ≤ p_need)
    (hD : D_step ≤ D_hi * dv_ex)
    (hW : W_abs ≤ F_wt * W_hi * kn_E * pE_r)
    (hS : S_tr ≤ two21E * fac_r * dv_w * p_rem * n_vI)
    (hpn : pE_r * p_rem * n_vI ≤ np_E * n6d * p_need)
    (hcancel : dv_ex * p_need ≤ p_ex)
    (halg : D_hi * W_hi * two21E * fac_r * dv_w * (kn_E * np_E) * n6d ≤ target) :
    D_step * (W_abs * S_tr) ≤ F_wt * p_ex * target := by
  have h1 : D_step * (W_abs * S_tr) ≤
      (D_hi * dv_ex) * ((F_wt * W_hi * kn_E * pE_r) * (two21E * fac_r * dv_w * p_rem * n_vI)) :=
    mul_le_mul hD (mul_le_mul hW hS hS_nn (by positivity)) (mul_nonneg hW_nn hS_nn) (by positivity)
  have h2 : (D_hi * dv_ex) * ((F_wt * W_hi * kn_E * pE_r) *
        (two21E * fac_r * dv_w * p_rem * n_vI)) =
      F_wt * (D_hi * W_hi * two21E * fac_r * dv_w * kn_E) * dv_ex * (pE_r * p_rem * n_vI) := by
    ring
  have h3 : F_wt * (D_hi * W_hi * two21E * fac_r * dv_w * kn_E) * dv_ex * (pE_r * p_rem * n_vI) ≤
      F_wt * (D_hi * W_hi * two21E * fac_r * dv_w * kn_E) * dv_ex * (np_E * n6d * p_need) :=
    mul_le_mul_of_nonneg_left hpn (by positivity)
  have h4 : F_wt * (D_hi * W_hi * two21E * fac_r * dv_w * kn_E) * dv_ex * (np_E * n6d * p_need) =
      F_wt * (dv_ex * p_need) * (D_hi * W_hi * two21E * fac_r * dv_w * (kn_E * np_E) * n6d) := by
    ring
  have h5 : F_wt * (dv_ex * p_need) *
        (D_hi * W_hi * two21E * fac_r * dv_w * (kn_E * np_E) * n6d) ≤
      F_wt * p_ex * target :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcancel hF_nn) halg (by positivity)
      (mul_nonneg hF_nn (le_trans (mul_nonneg hdvex_nn hpneed_nn) hcancel))
  linarith [h1, h2, h3, h4, h5]

/-- **Core single-item Frobenius bound for depth-`j` edge truncation**:
for any `y ∈ validStepItemsL n d D_V C j` (`24 ≤ C`, `j ≤ 2 * d`), inner pattern `(O_in, orb_in)`,
weight `W_val` bounded with factor `F_wt ≥ 0`, and excess edge count `m_ex ≤ (C / 4) * d`
supported via `hex_charge`:
`|W_val| * √𝔼[tr(M_{τ_tot} M_{τ_tot}ᵀ)] ≤ D_step⁻¹ * (F_wt * √(2 p)^{m_ex} * (2^80 d^12 n^4)^d)`. -/
theorem step_single_core {n d D_V C j m_ex : ℕ} {k p M_m F_wt W_val : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 24 ≤ C) (hj : j ≤ 2 * d)
    (hm_ex : m_ex ≤ (C / 4) * d)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hF_nn : 0 ≤ F_wt)
    (hMm_ge1 : 1 ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1)
    (hdecay : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1)
    {y : StepItem n} (hy : y ∈ validStepItemsL n d D_V C j)
    (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
    (orb_in : {orb // orb ∈ chainPermOrbits O_in}) (hy_orb : y.2 ∈ orb_in.1)
    (hW_bd :
      let E_tot := (AugShape.ofRibbon y.1.1).vertexExcess + chainVertexExcessSum y.2.1.1 y.2.1.2 +
        (AugShape.ofRibbon y.1.2).vertexExcess
      |W_val| ≤ F_wt * (2 : ℝ) ^ (2 * j + 5) * M_m ^ (2 * E_tot) * (k / (n : ℝ)) ^ E_tot *
        (Real.sqrt (p / (1 - p))) ^ (AugShape.ofRibbon (stepComp y)).E.card)
    (hex_charge : ∀ (E_lin_in : Finset (NonDiagEdge n)),
      E_lin_in ⊆ (augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport →
      m_ex ≤ (augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport.card ∧
      (augChainOfSk y.2.1.1 y.2.2).V.card +
        (isolatedVertsOfEdgeSet (augChainOfSk y.2.1.1 y.2.2).toRibbon E_lin_in).card + m_ex ≤
        E_lin_in.card + 2 * ((augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport \ E_lin_in).card +
          (augChainOfSk y.2.1.1 y.2.2).A.card) :
    |W_val| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((AugShape.ofRibbon (stepComp y)).subGraphMatrix n d p ω *
        ((AugShape.ofRibbon (stepComp y)).subGraphMatrix n d p ω)ᵀ)) ≤
      ((3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
        cFunction d D_V (C + 1) 10 (AugShape.ofRibbon y.1.1) *
        cFunction d D_V (C + 1) 10 (AugShape.ofRibbon y.1.2) *
        patDenomCF (C + 1) O_in orb_in)⁻¹ *
      (F_wt * (Real.sqrt (2 * p)) ^ m_ex * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d) := by
  classical
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBc_ge1 : (1 : ℝ) ≤ cBase d (C + 1) := cBase_ge_one hd (by omega)
  obtain ⟨hL, hLsp, hL', hL'sp, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, hpc, _, _⟩ :=
    validStepItemsL_props hy
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
  have hlen := isValidMidIntChainSk_length hval
  set R_in := augChainOfSk y.2.1.1 y.2.2
  set R_tot := stepComp y
  set τ_tot := AugShape.ofRibbon R_tot
  set αL := AugShape.ofRibbon y.1.1
  set αL' := AugShape.ofRibbon y.1.2
  set α_in := chainFactorShape O_in
  set P_in := chainPermOrbitPattern orb_in
  set E_in := ∑ i : Fin (2 * (j + 1) + 1), (α_in i).vertexExcess
  set E_tot := αL.vertexExcess + E_in + αL'.vertexExcess
  set B_c := cBase d (C + 1)
  obtain ⟨hτ_vle, hτ_Ule, _, hE_tot_eq, _, hτ_E21, hv_sum, hE_in_ch, hw_nn⟩ :=
    stepComp_props hy O_in orb_in hy_orb
  have hE_tot_ch : αL.vertexExcess + chainVertexExcessSum y.2.1.1 y.2.1.2 + αL'.vertexExcess =
      E_tot := by dsimp only [E_tot]; rw [← hE_in_ch]
  rw [hE_tot_ch] at hW_bd
  set D_step : ℝ := (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
    cFunction d D_V (C + 1) 10 αL * cFunction d D_V (C + 1) 10 αL' *
    patDenomCF (C + 1) O_in orb_in
  have hD_pos : 0 < D_step := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hf_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hc1 : 0 < cFunction d D_V (C + 1) 10 αL := cFunction_pos hd hDV (by omega) αL
    have hc2 : 0 < cFunction d D_V (C + 1) 10 αL' := cFunction_pos hd hDV (by omega) αL'
    have hpd : 0 < patDenomCF (C + 1) O_in orb_in := patDenomCF_pos hd hDV (by omega) O_in orb_in
    dsimp only [D_step]; positivity
  suffices hmul : D_step * (|W_val| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (τ_tot.subGraphMatrix n d p ω * (τ_tot.subGraphMatrix n d p ω)ᵀ))) ≤
      F_wt * (Real.sqrt (2 * p)) ^ m_ex * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d by
    calc |W_val| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ_tot.subGraphMatrix n d p ω * (τ_tot.subGraphMatrix n d p ω)ᵀ))
        = D_step⁻¹ * (D_step * (|W_val| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ_tot.subGraphMatrix n d p ω * (τ_tot.subGraphMatrix n d p ω)ᵀ)))) := by
          field_simp [hD_pos.ne']
      _ ≤ D_step⁻¹ * _ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hD_pos.le)
  -- Step 1: Bound `D_step` with `(8 * D_V)^(r_L + r_L' + 3 * r_max)`:
  set r_L := stepROf d (C + 1) αL
  set r_L' := stepROf d (C + 1) αL'
  set i0 : Fin (2 * (j + 1) + 1) := ⟨0, by omega⟩
  set im : Fin (2 * (j + 1) + 1) := ⟨j + 1, by omega⟩
  set i2 : Fin (2 * (j + 1) + 1) := ⟨2 * (j + 1), by omega⟩
  set r_0 := stepROf d (C + 1) (α_in i0)
  set r_m := stepROf d (C + 1) (α_in im)
  set r_2 := stepROf d (C + 1) (α_in i2)
  set r_max := max r_0 (max r_m r_2)
  have hperm_sp_L : ∀ U ∈ augLeftSet n d D_V, U.IsSparse 9 →
      (AugShape.ofRibbon U).IsPermissibleShape d ∧ (AugShape.ofRibbon U).IsSparse 10 := by
    intro U hUm hUsp
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hUm
    refine ⟨ofRibbon_isPermissibleShape_of_left hL₁, ?_⟩
    have h9 := (ofRibbon_isSparse (s := 9) (augLeftOfMid L₁)).mpr hUsp
    simp only [AugShape.isSparse_iff] at h9 ⊢
    exact h9.trans (Nat.mul_le_mul_right _ (by omega))
  have hcL := cFunction_le_with_stepROf (D_V := D_V) (C_cf := C + 1) hd (by omega)
    (hperm_sp_L _ hL hLsp).1 (hperm_sp_L _ hL hLsp).2
  have hcL' := cFunction_le_with_stepROf (D_V := D_V) (C_cf := C + 1) hd (by omega)
    (hperm_sp_L _ hL' hL'sp).1 (hperm_sp_L _ hL' hL'sp).2
  have hprops_in := chainFactorShape_props O_in orb_in
  have hcProd_in : ∏ i : Fin (2 * (j + 1) + 1), cFunction d D_V (C + 1) 10 (α_in i) ≤
      (40 : ℝ) ^ (2 * j + 3) * B_c ^ E_in * (8 * (D_V : ℝ)) ^ (3 * r_max) := by
    have hsum_r : ∑ i : Fin (2 * (j + 1) + 1), stepROf d (C + 1) (α_in i) ≤ 3 * r_max := by
      have hsub : Finset.sum Finset.univ (fun i : Fin (2 * (j + 1) + 1) ↦
            stepROf d (C + 1) (α_in i)) =
          ∑ i ∈ ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))), stepROf d (C + 1) (α_in i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact step_inner_rOf_zero hy O_in orb_in hy_orb i
          (fun h ↦ hnot.1 (Fin.ext h)) (fun h ↦ hnot.2.1 (Fin.ext h))
          (fun h ↦ hnot.2.2 (Fin.ext h))
      rw [hsub]
      calc ∑ i ∈ ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))), stepROf d (C + 1) (α_in i)
          ≤ ∑ _i ∈ ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))), r_max :=
            Finset.sum_le_sum fun i hi ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl | rfl <;> omega
        _ = ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))).card * r_max := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * r_max := Nat.mul_le_mul_right _ (by
            calc ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))).card
                ≤ ({im, i2} : Finset (Fin (2 * (j + 1) + 1))).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({i2} : Finset (Fin (2 * (j + 1) + 1))).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp)
    have h8ge1 : (1 : ℝ) ≤ 8 * (D_V : ℝ) := by
      have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
      linarith
    have h40eq : (40 : ℝ) ^ (2 * (j + 1) + 1) = (40 : ℝ) ^ (2 * j + 3) := rfl
    calc ∏ i : Fin (2 * (j + 1) + 1), cFunction d D_V (C + 1) 10 (α_in i)
        ≤ ∏ i : Fin (2 * (j + 1) + 1),
            (40 * B_c ^ (α_in i).vertexExcess * (8 * (D_V : ℝ)) ^ stepROf d (C + 1) (α_in i)) :=
          prod_le_prod_nn' Finset.univ (fun _ _ ↦ (cFunction_pos hd hDV (by omega) _).le) fun i _ ↦
            cFunction_le_with_stepROf (C_cf := C + 1) hd (by omega)
              (hprops_in.1 i).1 (hprops_in.1 i).2.1
      _ = (∏ _i : Fin (2 * (j + 1) + 1), (40 : ℝ)) *
          (∏ i : Fin (2 * (j + 1) + 1), B_c ^ (α_in i).vertexExcess) *
          (∏ i : Fin (2 * (j + 1) + 1), (8 * (D_V : ℝ)) ^ stepROf d (C + 1) (α_in i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (40 : ℝ) ^ (2 * j + 3) * B_c ^ E_in *
          (8 * (D_V : ℝ)) ^ (∑ i : Fin (2 * (j + 1) + 1), stepROf d (C + 1) (α_in i)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h40eq,
            ← Real.rpow_sum_of_pos (by linarith : 0 < B_c), Finset.prod_pow_eq_pow_sum]
      _ ≤ (40 : ℝ) ^ (2 * j + 3) * B_c ^ E_in * (8 * (D_V : ℝ)) ^ (3 * r_max) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h8ge1 hsum_r) (by positivity)
  have hD_le : D_step ≤
      ((3 * (d : ℝ)) ^ (2 * j + 5) * (40 : ℝ) ^ (2 * j + 5) *
        (2 : ℝ) ^ (P_in.numIntersections + 1) * (d.factorial : ℝ) ^ 2 *
        (4 * (d : ℝ)) ^ E_tot * B_c ^ E_tot *
        (((3 * D_V : ℕ) : ℝ)) ^ P_in.numIntersections) *
      (8 * (D_V : ℝ)) ^ (r_L + r_L' + 3 * r_max) := by
    have hE_in_le : E_in ≤ E_tot := by
      have h1 : 0 ≤ αL.vertexExcess := le_trans (by positivity) αL.vertexExcess_ge.2
      have h2 : 0 ≤ αL'.vertexExcess := le_trans (by positivity) αL'.vertexExcess_ge.2
      dsimp only [E_tot]; linarith
    have h4d_ge1 : (1 : ℝ) ≤ 4 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h4d_le : (4 * (d : ℝ)) ^ E_in ≤ (4 * (d : ℝ)) ^ E_tot :=
      Real.rpow_le_rpow_of_exponent_le h4d_ge1 hE_in_le
    have h3deq : (3 * (d : ℝ)) ^ (2 * (j + 1) + 1) = (3 * (d : ℝ)) ^ (2 * j + 3) := rfl
    have hpd_le : patDenomCF (C + 1) O_in orb_in ≤
        (3 * (d : ℝ)) ^ (2 * j + 3) *
          ((40 : ℝ) ^ (2 * j + 3) * B_c ^ E_in * (8 * (D_V : ℝ)) ^ (3 * r_max)) *
          (2 : ℝ) ^ (P_in.numIntersections + 1) * (4 * (d : ℝ)) ^ E_tot *
          (((3 * D_V : ℕ) : ℝ)) ^ P_in.numIntersections := by
      simp only [patDenomCF_eq]
      change (3 * (d : ℝ)) ^ (2 * (j + 1) + 1) *
          (∏ i : Fin (2 * (j + 1) + 1), cFunction d D_V (C + 1) 10 (α_in i)) *
          (2 : ℝ) ^ (P_in.numIntersections + 1) * (4 * (d : ℝ)) ^ E_in *
          (((3 * D_V : ℕ) : ℝ)) ^ P_in.numIntersections ≤ _
      rw [h3deq]
      have h1 := mul_le_mul_of_nonneg_left hcProd_in
        (by positivity : (0 : ℝ) ≤ (3 * (d : ℝ)) ^ (2 * j + 3))
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (P_in.numIntersections + 1))
      have h3 := mul_le_mul h2 h4d_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hBc_comb : B_c ^ αL.vertexExcess * B_c ^ αL'.vertexExcess * B_c ^ E_in = B_c ^ E_tot := by
      rw [← Real.rpow_add (by linarith : 0 < B_c), ← Real.rpow_add (by linarith : 0 < B_c)]
      congr 1; dsimp only [E_tot]; ring
    have h8_comb : (8 * (D_V : ℝ)) ^ r_L * (8 * (D_V : ℝ)) ^ r_L' *
        (8 * (D_V : ℝ)) ^ (3 * r_max) = (8 * (D_V : ℝ)) ^ (r_L + r_L' + 3 * r_max) := by
      rw [← pow_add, ← pow_add]
    have h3d_pow : (3 * (d : ℝ)) ^ 2 * (3 * (d : ℝ)) ^ (2 * j + 3) =
        (3 * (d : ℝ)) ^ (2 * j + 5) := by rw [← pow_add]; congr 1; omega
    have h40_pow : (40 : ℝ) * 40 * (40 : ℝ) ^ (2 * j + 3) = (40 : ℝ) ^ (2 * j + 5) := by
      rw [show (40 : ℝ) * 40 = 40 ^ 2 by ring, ← pow_add]; congr 1; omega
    have hstep1 : (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          cFunction d D_V (C + 1) 10 αL ≤
        (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          (40 * B_c ^ αL.vertexExcess * (8 * (D_V : ℝ)) ^ r_L) :=
      mul_le_mul_of_nonneg_left hcL (by positivity)
    have hstep2 : (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          cFunction d D_V (C + 1) 10 αL * cFunction d D_V (C + 1) 10 αL' ≤
        (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          (40 * B_c ^ αL.vertexExcess * (8 * (D_V : ℝ)) ^ r_L) *
          (40 * B_c ^ αL'.vertexExcess * (8 * (D_V : ℝ)) ^ r_L') :=
      mul_le_mul hstep1 hcL' (cFunction_pos hd hDV (by omega) _).le (by positivity)
    have hstep3 : D_step ≤
        (3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          (40 * B_c ^ αL.vertexExcess * (8 * (D_V : ℝ)) ^ r_L) *
          (40 * B_c ^ αL'.vertexExcess * (8 * (D_V : ℝ)) ^ r_L') *
          ((3 * (d : ℝ)) ^ (2 * j + 3) *
            ((40 : ℝ) ^ (2 * j + 3) * B_c ^ E_in * (8 * (D_V : ℝ)) ^ (3 * r_max)) *
            (2 : ℝ) ^ (P_in.numIntersections + 1) * (4 * (d : ℝ)) ^ E_tot *
            (((3 * D_V : ℕ) : ℝ)) ^ P_in.numIntersections) :=
      mul_le_mul hstep2 hpd_le (patDenomCF_pos hd hDV (by omega) O_in orb_in).le (by positivity)
    refine hstep3.trans_eq ?_
    calc _ = ((3 * (d : ℝ)) ^ 2 * (3 * (d : ℝ)) ^ (2 * j + 3)) *
          ((40 : ℝ) * 40 * (40 : ℝ) ^ (2 * j + 3)) *
          (2 : ℝ) ^ (P_in.numIntersections + 1) * (d.factorial : ℝ) ^ 2 *
          (4 * (d : ℝ)) ^ E_tot *
          (B_c ^ αL.vertexExcess * B_c ^ αL'.vertexExcess * B_c ^ E_in) *
          (((3 * D_V : ℕ) : ℝ)) ^ P_in.numIntersections *
          ((8 * (D_V : ℝ)) ^ r_L * (8 * (D_V : ℝ)) ^ r_L' *
            (8 * (D_V : ℝ)) ^ (3 * r_max)) := by ring
      _ = _ := by rw [h3d_pow, h40_pow, hBc_comb, h8_comb]
  -- Step 2: Apply `improper_frobenius_trick_first_part` on `τ_tot` and pick maximizing `S`:
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 τ_tot
  dsimp only at hfrob
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup' τ_tot.activeLinSet_nonempty fun S ↦
    (((1 - p) / p) ^ ((τ_tot.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ_tot.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card)
  have hfrob_S : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ_tot.subGraphMatrix n d p ω * (τ_tot.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (τ_tot.E.card - τ_tot.edgeSupport.card) *
        ((τ_tot.U ∩ τ_tot.V).card.factorial : ℝ) *
        (τ_tot.v : ℝ) ^ (τ_tot.v - (τ_tot.U ∩ τ_tot.V).card) *
        ((((1 - p) / p) ^ ((τ_tot.E.card : ℤ) - (S.card : ℤ) -
          2 * ((τ_tot.edgeSupport \ S).card : ℤ))) *
          (n : ℝ) ^ (τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card)) :=
    hfrob.trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun S' hS' ↦
        (Finset.le_sup' (f := fun S' ↦
          (((1 - p) / p) ^ ((τ_tot.E.card : ℤ) - (S'.card : ℤ) -
            2 * ((τ_tot.edgeSupport \ S').card : ℤ))) *
            (n : ℝ) ^ (τ_tot.v + (τ_tot.withSimpleEdges S').isolatedVerts.card))
          (show S' ∈ τ_tot.activeLinSet from
            by simpa [AugShape.mem_activeLinSet] using hS')).trans_eq
          hSmax) (by positivity))
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (τ_tot.subGraphMatrix n d p ω * (τ_tot.subGraphMatrix n d p ω)ᵀ)) ≤
      (2 : ℝ) ^ (21 * E_tot) * Real.sqrt (d.factorial : ℝ) *
        (((3 * D_V : ℕ) : ℝ)) ^ τ_tot.vertexExcess *
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ_tot.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ_tot.edgeSupport \ S).card : ℤ))) *
        (Real.sqrt (n : ℝ)) ^ (τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card) := by
    have h4 : (4 : ℝ) ^ (τ_tot.E.card - τ_tot.edgeSupport.card) =
        ((2 : ℝ) ^ (τ_tot.E.card - τ_tot.edgeSupport.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have h2le : (2 : ℝ) ^ (τ_tot.E.card - τ_tot.edgeSupport.card) ≤ (2 : ℝ) ^ (21 * E_tot) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hτ_E21
    have hfac_le : ((τ_tot.U ∩ τ_tot.V).card.factorial : ℝ) ≤
        (Real.sqrt (d.factorial : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast Nat.factorial_le ((Finset.card_le_card Finset.inter_subset_left).trans hτ_Ule)
    have hv_pow : (τ_tot.v : ℝ) ^ (τ_tot.v - (τ_tot.U ∩ τ_tot.V).card) ≤
        ((((3 * D_V : ℕ) : ℝ)) ^ τ_tot.vertexExcess) ^ 2 := by
      have hnab_eq : τ_tot.v - (τ_tot.U ∩ τ_tot.V).card = τ_tot.nonABVerts.card := by
        simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hnab_le : (τ_tot.nonABVerts.card : ℝ) ≤ 2 * τ_tot.vertexExcess := by
        linarith [τ_tot.vertexExcess_ge.2]
      have h3ge1 : (1 : ℝ) ≤ ((3 * D_V : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 3 * D_V by omega)
      calc (τ_tot.v : ℝ) ^ (τ_tot.v - (τ_tot.U ∩ τ_tot.V).card)
          ≤ (((3 * D_V : ℕ) : ℝ)) ^ τ_tot.nonABVerts.card := by
            rw [hnab_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hτ_vle) _
        _ ≤ (((3 * D_V : ℕ) : ℝ)) ^ (2 * τ_tot.vertexExcess) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h3ge1 hnab_le
        _ = ((((3 * D_V : ℕ) : ℝ)) ^ τ_tot.vertexExcess) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h1p_sq := zpow_eq_sqrt_zpow_sq' (x := (1 - p) / p) (by positivity)
      ((τ_tot.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ_tot.edgeSupport \ S).card : ℤ))
    have hn_sq : (n : ℝ) ^ (τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card) =
        ((Real.sqrt (n : ℝ)) ^ (τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hn_pos.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hfrob_S.trans ?_⟩
    rw [h4, h1p_sq, hn_sq]
    have hsq1 : ((2 : ℝ) ^ (τ_tot.E.card - τ_tot.edgeSupport.card)) ^ 2 ≤
        ((2 : ℝ) ^ (21 * E_tot)) ^ 2 := pow_le_pow_left₀ (by positivity) h2le 2
    have hsq2 := mul_le_mul hsq1 hfac_le (Nat.cast_nonneg _) (by positivity)
    have hsq3 := mul_le_mul hsq2 hv_pow (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hsq3 (by positivity)).trans_eq (by ring)
  -- Step 3: Transport active linearization `S` to `R_in` and prove charging inequality:
  obtain ⟨hElin_sub, hScard, hsdiff_card, _, hiso_le, htrade_tot⟩ :=
    stepComp_activeLin_transport hy hS
  set E_lin_in := S.map (mapNonDiagEdgeEmb (AugShape.canonEmbed R_tot)) ∩ R_in.toRibbon.edgeSupport
  change E_lin_in ⊆ R_in.toRibbon.edgeSupport at hElin_sub
  change S.card = y.1.1.E.card + E_lin_in.card + y.1.2.E.card at hScard
  change (τ_tot.edgeSupport \ S).card = (R_in.toRibbon.edgeSupport \ E_lin_in).card at hsdiff_card
  change (τ_tot.withSimpleEdges S).isolatedVerts.card ≤
    (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card at hiso_le
  change τ_tot.v + y.1.1.B.card + y.1.2.B.card =
    y.1.1.V.card + R_in.V.card + y.1.2.V.card at hv_sum
  set e_eff := S.card + 2 * (τ_tot.edgeSupport \ S).card
  set r_need := r_L + r_L' + r_max + m_ex
  have hE_eff_eq : e_eff = y.1.1.E.card + y.1.2.E.card +
      (E_lin_in.card + 2 * (R_in.toRibbon.edgeSupport \ E_lin_in).card) := by
    dsimp only [e_eff]; rw [hScard, hsdiff_card]; omega
  have hr_in_le : r_max + m_ex ≤ R_in.toRibbon.edgeSupport.card ∧
      R_in.V.card + (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card + r_max + m_ex ≤
        E_lin_in.card + 2 * (R_in.toRibbon.edgeSupport \ E_lin_in).card + R_in.A.card := by
    by_cases hrm0 : r_max = 0
    · rw [hrm0, zero_add, add_zero]; exact hex_charge E_lin_in hElin_sub
    · have hach : ∃ idx ∈ ({i0, im, i2} : Finset (Fin (2 * (j + 1) + 1))),
          stepROf d (C + 1) (α_in idx) = r_max := by
        dsimp only [r_max]
        by_cases h1 : r_0 ≥ max r_m r_2
        · exact ⟨i0, by simp, by omega⟩
        · by_cases h2 : r_m ≥ r_2
          · exact ⟨im, by simp, by omega⟩
          · exact ⟨i2, by simp, by omega⟩
      obtain ⟨idx, hidx_mem, hidx_eq⟩ := hach
      set F := chainFactor y.2 hlen idx
      have hF_rib := chainFactorShape_ribbons_eq_of_mem O_in orb_in hy_orb hlen idx
      have hrF : stepROf d (C + 1) (AugShape.ofRibbon F) = r_max :=
        (stepROf_eq_of_ribbons_eq (by rw [hF_rib]; exact ⟨_, AugShape.mem_ofRibbon_ribbons _⟩)
          hF_rib).symm.trans hidx_eq
      have hF_in_3 : F = augLeftOfMid G₀ ∨ F = y.2.2 ∨ F = (augLeftOfMid G'₀).transpose := by
        obtain ⟨hf0, hfm, hf2, _⟩ := step_special_factor_props hy hps
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx_mem
        rcases hidx_mem with rfl | rfl | rfl
        · exact Or.inl hf0
        · exact Or.inr (Or.inl hfm)
        · exact Or.inr (Or.inr hf2)
      obtain ⟨hF_sub, hF_card, hF_nab⟩ := (step_special_factor_props hy hps).2.2.2 F hF_in_3
      change F.toRibbon.edgeSupport ⊆ R_in.toRibbon.edgeSupport at hF_sub
      have hF_hi : (C + 1) * d < (AugShape.ofRibbon F).nonABVerts.card ∧
          (AugShape.ofRibbon F).nonABVerts.card + (C + 1) * d < (AugShape.ofRibbon F).E.card := by
        by_contra hno
        have h0 : stepROf d (C + 1) (AugShape.ofRibbon F) = 0 := by
          unfold stepROf; exact ite_eq_right hno
        omega
      have hF_E_ge : F.V.card + C * d + r_max ≤ F.E.card := by
        have hE := ofRibbon_E_card F
        have hdef : r_max = (AugShape.ofRibbon F).E.card -
            (AugShape.ofRibbon F).nonABVerts.card - (C + 1) * d := by
          rw [← hrF]; unfold stepROf; exact ite_eq_left hF_hi
        have hCd : (C + 1) * d = C * d + d := by ring
        omega
      have hm_le_Cd : m_ex ≤ C * d := hm_ex.trans (Nat.mul_le_mul_right d (by omega))
      have hconn := aug_chain_connected hval hU
      have hch_lin := excess_charging_lin R_in.toRibbon hconn (V₀ := F.V)
        (E₀ := F.toRibbon.edgeSupport) hF_sub
        (fun e he v hv ↦ F.hE e (Multiset.mem_toFinset.mp he) v hv) hElin_sub
      rw [hF_card] at hch_lin
      change R_in.V.card + (isolatedVertsOfEdgeSet R_in.toRibbon E_lin_in).card + F.E.card ≤
        E_lin_in.card + 2 * (R_in.toRibbon.edgeSupport \ E_lin_in).card +
          F.V.card + R_in.A.card at hch_lin
      have hsub_card : F.E.card ≤ R_in.toRibbon.edgeSupport.card := by
        rw [← hF_card]; exact Finset.card_le_card hF_sub
      exact ⟨by omega, by omega⟩
  have hvrL : y.1.1.V.card + r_L ≤ y.1.1.E.card + 2 * d :=
    stepROf_add_V_le (C_cf := C + 1) (by omega)
      (augLeftSet_V_le_E_add_2d hL) (augLeftSet_AB_le hL).1
  have hvrL' : y.1.2.V.card + r_L' ≤ y.1.2.E.card + 2 * d :=
    stepROf_add_V_le (C_cf := C + 1) (by omega)
      (augLeftSet_V_le_E_add_2d hL') (augLeftSet_AB_le hL').1
  have hrL_le_E : r_L ≤ y.1.1.E.card := by
    have := ofRibbon_E_card y.1.1; dsimp only [r_L, αL]; unfold stepROf; split_ifs <;> omega
  have hrL'_le_E : r_L' ≤ y.1.2.E.card := by
    have := ofRibbon_E_card y.1.2; dsimp only [r_L', αL']; unfold stepROf; split_ifs <;> omega
  have hsupp_in_le : R_in.toRibbon.edgeSupport.card ≤
      E_lin_in.card + 2 * (R_in.toRibbon.edgeSupport \ E_lin_in).card := by
    have := Finset.card_sdiff_add_card_eq_card hElin_sub; omega
  have hneed_le : r_need ≤ e_eff := by dsimp only [r_need]; rw [hE_eff_eq]; omega
  have hB1_eq : y.1.1.B.card = R_in.A.card := congrArg Finset.card hpc.1
  have hcharge_tot : τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card + r_need ≤
      e_eff + 4 * d := by dsimp only [r_need]; rw [hE_eff_eq]; omega
  -- Step 4: Combine edge `p`-factors and `√n` vertex factors via pure scalar helper:
  rw [hE_tot_ch] at htrade_tot
  have hpn_comb := step_pn_comb (e_card := τ_tot.E.card) (s_card := S.card)
    (d_card := (τ_tot.edgeSupport \ S).card)
    (M := τ_tot.v + (τ_tot.withSimpleEdges S).isolatedVerts.card) (r_need := r_need)
    hn hp0 hp12 hnp_ge1 hneed_le hcharge_tot (by simpa [Nat.cast_add] using htrade_tot)
  -- Step 5: Assemble via pure scalar helper `step_frob_assemble`:
  have hcancel : (8 * (D_V : ℝ)) ^ (r_L + r_L' + 3 * r_max) * (Real.sqrt (2 * p)) ^ r_need ≤
      (Real.sqrt (2 * p)) ^ m_ex := by
    dsimp only [r_need]
    have h1 : (8 * (D_V : ℝ)) ^ (r_L + r_L' + 3 * r_max) *
        (Real.sqrt (2 * p)) ^ (r_L + r_L' + r_max + m_ex) =
        (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (r_L + r_L') *
        (((8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p)) ^ r_max) * (Real.sqrt (2 * p)) ^ m_ex := by
      rw [pow_add, pow_add, pow_add, pow_add, pow_mul, mul_pow, mul_pow]; ring
    rw [h1]
    have ha : (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (r_L + r_L') ≤ 1 :=
      pow_le_one₀ (by positivity) h8_sqrt
    have hb : ((8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p)) ^ r_max ≤ 1 :=
      pow_le_one₀ (by positivity) h8_cube
    calc _ ≤ 1 * 1 * (Real.sqrt (2 * p)) ^ m_ex :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ha hb (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hkn_np : (k / (n : ℝ)) ^ E_tot * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_tot =
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_tot := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have halg := step_core_algebra (k_i := P_in.numIntersections) hn hd hDV hj hMm_ge1 hBc_ge1
    (by positivity) hE_tot_eq hw_nn hdecay
  have hW_re : |W_val| ≤ F_wt * ((2 : ℝ) ^ (2 * j + 5) * M_m ^ (2 * E_tot)) *
      (k / (n : ℝ)) ^ E_tot * (Real.sqrt (p / (1 - p))) ^ τ_tot.E.card :=
    hW_bd.trans_eq (by ring)
  refine step_frob_assemble (abs_nonneg _) (Real.sqrt_nonneg _) hF_nn
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hD_le hW_re hsqrt_frob hpn_comb hcancel ?_
  rw [hkn_np]
  refine (le_of_eq ?_).trans halg
  ring

end Papers.arxiv_2111_09250
