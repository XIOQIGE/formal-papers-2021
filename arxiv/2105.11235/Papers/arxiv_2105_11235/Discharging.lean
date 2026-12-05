module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krzyziński, Paweł Rzążewski, Szymon
   Tur, "Coloring squares of planar graphs with small maximum degree", arXiv:2105.11235,
   https://arxiv.org/abs/2105.11235. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11235.Defs
public import Papers.arxiv_2105_11235.PlanarSurgery

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discharging Analysis and Final Charge Non-Negativity (`arXiv:2105.11235v1`)

Formalizes Section 3.2 of Mateusz Krzyziński, Paweł Rzążewski, and Szymon Tur (`arXiv:2105.11235v1`)
under standard Lean axioms: charge conservation under rules `R1`–`R6`, non-negativity of final
vertex charges across all degrees `deg(v) = 3, 4, 5, 6, 7, ≥ 8`, non-negativity of final face
charges across all face degrees `deg(f) = 3, 4, ≥ 5`, and the global discharging contradiction.
-/

public section

namespace Papers.arxiv_2105_11235

open Equiv Equiv.Perm Finset SimpleGraph

/-! ### 1. Charge Conservation and Transfer Helpers -/

section ChargeConservation

variable {V : Type*} [Fintype V]

private theorem sum_ite_const {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (c : ℚ) : ∑ x ∈ s, (if P x then c else 0) = ((s.filter P).card : ℚ) * c := by
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ P x), (if P x then c else 0) = 0 := Finset.sum_eq_zero
    fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hx).2 h)
  have h1 : ∑ x ∈ s.filter P, (if P x then c else 0) = ∑ _ ∈ s.filter P, c := Finset.sum_congr
    rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hx).2)
  rw [h0, add_zero, h1, Finset.sum_const, nsmul_eq_mul]

private theorem card_filter_cyclic_nonconsec_le_half {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Prop) [DecidablePred P]
    (hno : ∀ i : Fin m, P i → ¬ P ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) :
    2 * (Finset.univ.filter P).card ≤ m := by
  let shift : Fin m ↪ Fin m := ⟨fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩, fun i j hij ↦ by
    have heq : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    have hi := i.2; have hj := j.2
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hi1, (by omega : j.1 + 1 = m), Nat.mod_self] at heq; omega
    · rw [(by omega : i.1 + 1 = m), Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
    · exact Fin.ext (by omega)⟩
  let A := Finset.univ.filter P
  have hdisj : Disjoint A (A.map shift) := Finset.disjoint_left.mpr fun x hxA hxMap ↦ by
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp hxMap
    exact hno i (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hxA).2
  have hunion := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    (Finset.card_le_univ (A ∪ A.map shift))
  rw [Finset.card_map, Fintype.card_fin] at hunion; simpa only [A, two_mul] using hunion

private theorem card_filter_path_nonconsec : ∀ (n : ℕ) (P : ℕ → Prop) [DecidablePred P],
    (∀ i < n, P i → ¬ P (i + 1)) → 2 * ((Finset.range (n + 1)).filter P).card ≤ n + 2 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro P _ hno; rcases n with _ | _ | m
  · have hc : ((Finset.range 1).filter P).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    change 2 * ((Finset.range 1).filter P).card ≤ 2; omega
  · have hle1 : ((Finset.range 2).filter P).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      obtain ⟨har, haP⟩ := Finset.mem_filter.mp ha; obtain ⟨hbr, hbP⟩ := Finset.mem_filter.mp hb
      rw [Finset.mem_range] at har hbr; by_contra
      rcases (by omega : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno 0 (by omega) haP hbP
      · exact hno 0 (by omega) hbP haP
    change 2 * ((Finset.range 2).filter P).card ≤ 3; omega
  · have hih := ih m (by omega) P fun i hi ↦ hno i (by omega)
    have hsplit : (Finset.range (m + 3)).filter P ⊆
        (Finset.range (m + 1)).filter P ∪ ({m + 1, m + 2} : Finset ℕ).filter P := fun x hx ↦ by
      obtain ⟨hxr, hxP⟩ := Finset.mem_filter.mp hx; rw [Finset.mem_range] at hxr
      by_cases hlt : x < m + 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hxP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp; omega, hxP⟩)
    have hpair : (({m + 1, m + 2} : Finset ℕ).filter P).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        obtain ⟨ham, haP⟩ := Finset.mem_filter.mp ha; obtain ⟨hbm, hbP⟩ := Finset.mem_filter.mp hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
        rcases ham with rfl | rfl <;> rcases hbm with rfl | rfl <;>
          first | rfl | exact False.elim (hno (m + 1) (by omega) ‹_› ‹_›)
    have hcu := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    change 2 * ((Finset.range (m + 3)).filter P).card ≤ m + 4; omega

private theorem finalChargeV_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (v : V) :
    finalChargeV G P v = initChargeV G v + (∑ f : FaceOrbit P, transferFV G P f v) +
      (∑ u : V, transferVV G P u v) - (∑ f : FaceOrbit P, transferVF G P v f) -
      (∑ w : V, transferVV G P v w) := by
  classical
  have hc : ∀ g : FaceOrbit P → ℚ,
      ∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), g f = ∑ f : FaceOrbit P, g f :=
    fun g ↦ Finset.sum_congr (by ext f; simp [@Finset.mem_univ _ (Fintype.ofFinite _)])
      fun _ _ ↦ rfl
  change initChargeV G v +
    (∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), transferFV G P f v) +
    (∑ u : V, transferVV G P u v) -
    (∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), transferVF G P v f) -
    (∑ w : V, transferVV G P v w) = _
  rw [hc (transferFV G P · v), hc (transferVF G P v ·)]

private theorem finalChargeF_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) :
    finalChargeF G P f =
      initChargeF P f + (∑ u : V, transferVF G P u f) - (∑ u : V, transferFV G P f u) := rfl

private theorem transferVF_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u : V) (f : FaceOrbit P)
    [Decidable (IncidentVF P u f)] [Decidable (IsWeirdFaceOrbit G P f)] :
    transferVF G P u f = if IncidentVF P u f then
      (if 5 ≤ G.degree u ∧ faceOrbitLen P f = 3 then (1 / 3 : ℚ) else 0) +
        (if 6 ≤ G.degree u ∧ IsWeirdFaceOrbit G P f then (1 / 6 : ℚ) else 0) else 0 := by
  have hd : transferVF G P u f = @ite ℚ (IncidentVF P u f) (Classical.propDecidable _)
      ((if 5 ≤ G.degree u ∧ faceOrbitLen P f = 3 then (1 / 3 : ℚ) else 0) +
        @ite ℚ (6 ≤ G.degree u ∧ IsWeirdFaceOrbit G P f)
          (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 / 6 : ℚ) 0) 0 := rfl
  rw [hd]; split_ifs <;> rfl

private theorem transferFV_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) (u : V) [Decidable (IncidentVF P u f)] :
    transferFV G P f u =
      if IncidentVF P u f ∧ 5 ≤ faceOrbitLen P f ∧ G.degree u = 3 then (1 / 2 : ℚ) else 0 := by
  have hd : transferFV G P f u = @ite ℚ (IncidentVF P u f ∧ 5 ≤ faceOrbitLen P f ∧ G.degree u = 3)
      (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) (1 / 2 : ℚ) 0 := rfl
  rw [hd]; split_ifs <;> rfl

private theorem transferVV_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u v : V)
    [Decidable (IsBadNeighbor G P u v)] [Decidable (IsVeryBadNeighbor G P u v)] :
    transferVV G P u v = (if G.degree u = 6 ∧ IsBadNeighbor G P u v then (1 / 6 : ℚ) else 0) +
      (if 7 ≤ G.degree u ∧ IsBadNeighbor G P u v then (1 / 3 : ℚ) else 0) +
      (if 7 ≤ G.degree u ∧ IsVeryBadNeighbor G P u v then (1 / 6 : ℚ) else 0) := by
  have hd : transferVV G P u v =
      (@ite ℚ (G.degree u = 6 ∧ IsBadNeighbor G P u v)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 / 6 : ℚ) 0) +
      (@ite ℚ (7 ≤ G.degree u ∧ IsBadNeighbor G P u v)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 / 3 : ℚ) 0) +
      (@ite ℚ (7 ≤ G.degree u ∧ IsVeryBadNeighbor G P u v)
        (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 / 6 : ℚ) 0) := rfl
  rw [hd]; split_ifs <;> rfl

private theorem transferVF_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u : V) (f : FaceOrbit P) : 0 ≤ transferVF G P u f := by
  classical rw [transferVF_apply]; split_ifs <;> norm_num

private theorem transferFV_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) (u : V) : 0 ≤ transferFV G P f u := by
  classical rw [transferFV_apply]; split_ifs <;> norm_num

private theorem transferVV_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u v : V) : 0 ≤ transferVV G P u v := by
  classical rw [transferVV_eq]; split_ifs <;> norm_num

private theorem transferVF_eq_zero_of_degree_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {u : V} (hu : G.degree u ≤ 4) (f : FaceOrbit P) :
    transferVF G P u f = 0 := by
  classical
  have h5 : ¬ 5 ≤ G.degree u := by omega
  have h6 : ¬ 6 ≤ G.degree u := by omega
  rw [transferVF_apply]; simp [h5, h6]

private theorem transferVV_eq_zero_of_degree_le_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {u : V} (hu : G.degree u ≤ 5) (v : V) :
    transferVV G P u v = 0 := by
  classical
  have h6 : G.degree u ≠ 6 := by omega
  have h7 : ¬ 7 ≤ G.degree u := by omega
  rw [transferVV_eq]; simp [h6, h7]

private theorem transferFV_eq_zero_of_degree_ne_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) {v : V} (hv : G.degree v ≠ 3) :
    transferFV G P f v = 0 := by
  classical rw [transferFV_apply]; simp [hv]

private theorem transferVV_eq_zero_of_degree_ne_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (u : V) {v : V} (hv : G.degree v ≠ 5) :
    transferVV G P u v = 0 := by
  classical rw [transferVV_eq]; simp [show ¬ IsBadNeighbor G P u v from fun h ↦ hv h.2.1,
    show ¬ IsVeryBadNeighbor G P u v from fun h ↦ hv h.2.1]

private theorem isBadNeighbor_not_isVeryBadNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {u v : V} (hb : IsBadNeighbor G P u v) :
    ¬ IsVeryBadNeighbor G P u v := fun hvb ↦ by
  obtain ⟨_, _, d, hd_fst, _, hd4, _⟩ := hb
  have h3 : faceLen P d = 3 := hvb.2.2 d hd_fst; have h4 : 4 ≤ faceLen P d := hd4; omega

/-- **Charge Conservation.** Applying discharging rules `R1`–`R6` preserves the sum of vertex and
face charges. -/
theorem sum_finalCharge_eq_sum_initCharge (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] :
    (∑ v : V, finalChargeV G P v) + (∑ f : FaceOrbit P, finalChargeF G P f) =
      (∑ v : V, initChargeV G v) + (∑ f : FaceOrbit P, initChargeF P f) := by
  simp_rw [finalChargeV_eq G P, finalChargeF_eq G P]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hFV : ∑ v : V, ∑ f : FaceOrbit P, transferFV G P f v =
      ∑ f : FaceOrbit P, ∑ v : V, transferFV G P f v := Finset.sum_comm
  have hVF : ∑ v : V, ∑ f : FaceOrbit P, transferVF G P v f =
      ∑ f : FaceOrbit P, ∑ v : V, transferVF G P v f := Finset.sum_comm
  have hVV : ∑ v : V, ∑ u : V, transferVV G P u v =
      ∑ u : V, ∑ v : V, transferVV G P u v := Finset.sum_comm
  linarith

/-- **Total Final Charge Identity.** On a `2`-vertex-connected finite graph, the sum of all final
vertex and face charges equals `-8`. -/
theorem sum_finalCharge_eq_neg_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (h2 : G.IsVertexConnected 2) :
    (∑ v : V, finalChargeV G P v) + (∑ f : FaceOrbit P, finalChargeF G P f) = -8 := by
  rw [sum_finalCharge_eq_sum_initCharge G P, sum_initCharge_eq_neg_eight P h2]

/-- **Global Discharging Contradiction.** On a `2`-vertex-connected finite graph, non-negativity of
all final vertex and face charges yields `False`. -/
theorem false_of_forall_finalCharge_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2)
    (hV : ∀ v : V, 0 ≤ finalChargeV G P v)
    (hF : ∀ f : FaceOrbit P, 0 ≤ finalChargeF G P f) : False := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  have hsum := sum_finalCharge_eq_neg_eight G P h2
  have hV_nonneg : (0 : ℚ) ≤ ∑ v : V, finalChargeV G P v := Finset.sum_nonneg fun v _ ↦ hV v
  have hF_nonneg : (0 : ℚ) ≤ ∑ f : FaceOrbit P, finalChargeF G P f :=
    Finset.sum_nonneg fun f _ ↦ hF f
  linarith

end ChargeConservation

/-! ### 2. Fan Vertex Indexing and Transfer Decompositions -/

section FanHelpers

variable {V : Type*} [Fintype V]

private theorem sum_transferVF_eq_sum_dart_fst {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (h2 : G.IsVertexConnected 2) (v : V)
    [DecidablePred (fun d : G.Dart ↦ d.fst = v)]
    [DecidablePred (IsThreeFace P)] [DecidablePred (IsWeirdFace G P)] :
    ∑ f : FaceOrbit P, transferVF G P v f =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        ((if 5 ≤ G.degree v ∧ IsThreeFace P d then (1 / 3 : ℚ) else 0) +
          (if 6 ≤ G.degree v ∧ IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) := by
  classical
  have hfilter : ∑ f : FaceOrbit P, transferVF G P v f =
      ∑ f ∈ Finset.univ.filter (IncidentVF P v), transferVF G P v f := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IncidentVF P v)]
    suffices ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ IncidentVF P v f), transferVF G P v f = 0 by
      linarith
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    rw [transferVF_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hf).2
  rw [hfilter, sum_incidentVF_eq_sum_dart_fst P h2 v]
  refine Finset.sum_congr (by ext d; simp) fun d hd ↦ ?_
  have hinc : IncidentVF P v (Quotient.mk (SameCycle.setoid P.facePerm) d) :=
    ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
  rw [transferVF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hinc h),
    faceOrbitLen_mk, isWeirdFaceOrbit_mk]
  have hiff : (5 ≤ G.degree v ∧ faceLen P d = 3) ↔ (5 ≤ G.degree v ∧ IsThreeFace P d) := Iff.rfl
  split_ifs <;> first | rfl | tauto

private def fanVertAt {W : Type*} {G : SimpleGraph W} {P : PlanarRotation G} {v : W}
    (F : Fan P v) (k : ℕ) : W := ((P.rot ^ k) F.start).snd

private theorem fanVertAt_inj {W : Type*} {G : SimpleGraph W} {P : PlanarRotation G} {v : W}
    (F : Fan P v) {i j : ℕ} (hi : i ≤ F.len) (hj : j ≤ F.len)
    (heq : fanVertAt F i = fanVertAt F j) : i = j := by
  have hi_fst : ((P.rot ^ i) F.start).fst = v := by
    simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow i F.start
  have hj_fst : ((P.rot ^ j) F.start).fst = v := by
    simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow j F.start
  refine (Fan.eq_and_idx_eq_of_rot_pow_eq hi hj ?_).2
  apply Dart.ext; exact Prod.ext (hi_fst.trans hj_fst.symm) heq

private theorem fan_rot_pow_boundary {W : Type*} {G : SimpleGraph W} {P : PlanarRotation G} {v : W}
    (F : Fan P v) {k : ℕ} (hk : k < F.len) :
    let d := (P.rot ^ k) F.start
    d.fst = v ∧ (P.facePerm d).fst = fanVertAt F (k + 1) ∧
      (P.facePerm (P.facePerm d)).fst = fanVertAt F k := by
  refine ⟨by simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow k F.start, ?_, ?_⟩
  · rw [facePerm_fst_eq_rot_snd]
    change (P.rot ((P.rot ^ k) F.start)).snd = ((P.rot ^ (k + 1)) F.start).snd
    rw [pow_succ', Perm.mul_apply]
  · rw [facePerm_sq_fst_eq_snd (F.isThreeFace_rot_pow k hk)]; rfl

private theorem fanVertAt_adj_succ {W : Type*} {G : SimpleGraph W} {P : PlanarRotation G} {v : W}
    (F : Fan P v) {k : ℕ} (hk : k < F.len) : G.Adj (fanVertAt F k) (fanVertAt F (k + 1)) := by
  have h := adj_snd_rot_snd_of_isThreeFace (F.isThreeFace_rot_pow k hk)
  change G.Adj (((P.rot ^ k) F.start).snd) (((P.rot ^ (k + 1)) F.start).snd)
  rwa [pow_succ', Perm.mul_apply]

private noncomputable def fanAllVerts {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {P : PlanarRotation G} {v : W} (F : Fan P v) : Finset W :=
  Finset.univ.image (fun i : Fin (F.len + 1) ↦ fanVertAt F i.1)

private noncomputable def fanEndVerts {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {P : PlanarRotation G} {v : W} (F : Fan P v) : Finset W :=
  {fanVertAt F 0, fanVertAt F F.len}

private theorem fanAllVerts_disjoint {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {P : PlanarRotation G} {v : W} {F₁ F₂ : Fan P v} (hne : F₁ ≠ F₂) :
    Disjoint (fanAllVerts F₁) (fanAllVerts F₂) := Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦ by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₁; obtain ⟨j, _, hij⟩ := Finset.mem_image.mp hu₂
  have hi_fst : ((P.rot ^ i.1) F₁.start).fst = v := by
    simpa only [zpow_natCast, F₁.start_fst] using P.fst_rot_zpow i.1 F₁.start
  have hj_fst : ((P.rot ^ j.1) F₂.start).fst = v := by
    simpa only [zpow_natCast, F₂.start_fst] using P.fst_rot_zpow j.1 F₂.start
  refine hne (Fan.eq_and_idx_eq_of_rot_pow_eq (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)
    ?_).1
  apply Dart.ext; exact Prod.ext (hi_fst.trans hj_fst.symm) hij.symm

private theorem fanEndVerts_subset_allVerts {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {P : PlanarRotation G} {v : W} (F : Fan P v) : fanEndVerts F ⊆ fanAllVerts F := fun _ hu ↦ by
  rcases Finset.mem_insert.mp hu with rfl | h
  · exact Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_singleton] at h
    exact Finset.mem_image.mpr ⟨⟨F.len, Nat.lt_succ_self _⟩, Finset.mem_univ _, h.symm⟩

private theorem fan_not_adj_four_interior {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : PlanarRotation G} {v : V} (hv7 : G.degree v ≤ 7) (F : Fan P v)
    (h48 : ∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm →
      G.degree d.fst = 4 → 8 ≤ G.degree d.snd)
    {k : ℕ} (hk0 : 0 < k) (hkl : k < F.len) : G.degree (fanVertAt F k) ≠ 4 := fun h4 ↦ by
  let d_vu := (P.rot ^ k) F.start
  have hd_vu_fst : d_vu.fst = v := by
    simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow k F.start
  have hprev_eq : (P.rot ^ (k - 1)) F.start = P.rot⁻¹ d_vu := P.rot.injective (by
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk0, Perm.inv_def,
      P.rot.apply_symm_apply])
  have h3_uv : IsThreeFace P d_vu.symm := by
    have hfp : P.facePerm (P.rot⁻¹ d_vu) = d_vu.symm := by
      rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply]
    change faceLen P d_vu.symm = 3; rw [← hfp, faceLen_facePerm]
    exact hprev_eq ▸ F.isThreeFace_rot_pow (k - 1) (by omega)
  have h8 := h48 d_vu.symm h3_uv (by simpa using F.isThreeFace_rot_pow k hkl) h4
  have hsnd : d_vu.symm.snd = v := hd_vu_fst
  rw [hsnd] at h8; omega

private theorem fan_not_isBadNeighbor_interior {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : PlanarRotation G} (h2 : G.IsVertexConnected 2) {v : V} (F : Fan P v)
    {k : ℕ} (hk0 : 0 < k) (hkl : k < F.len) : ¬ IsBadNeighbor G P v (fanVertAt F k) := by
  rintro ⟨_, _, d, hd_fst, hconsec, hd4, _⟩
  have hd_not3 : ¬ IsThreeFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mp hd4
  let d_vu := (P.rot ^ k) F.start
  have hd_vu_fst : d_vu.fst = v := by
    simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow k F.start
  have hprev_eq : (P.rot ^ (k - 1)) F.start = P.rot⁻¹ d_vu := P.rot.injective (by
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk0, Perm.inv_def,
      P.rot.apply_symm_apply])
  rcases hconsec with hfp | hfpinv
  · have hfpd : P.facePerm d = d_vu := by
      apply Dart.ext; exact Prod.ext (hfp.trans hd_vu_fst.symm) ((P.facePerm_snd d).trans hd_fst)
    exact hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm P d, hfpd]
      exact F.isThreeFace_rot_pow k hkl)
  · have hrot_eq : P.rot (P.facePerm⁻¹ d) = d.symm := by
      simpa only [Perm.inv_def, PlanarRotation.facePerm_apply, Dart.symm_symm] using
        congrArg Dart.symm (P.facePerm.apply_symm_apply d)
    have hy : P.rot (P.facePerm⁻¹ d) = d_vu := by
      apply Dart.ext; exact Prod.ext ((P.fst_rot _).trans (hfpinv.trans hd_vu_fst.symm))
        (by rw [hrot_eq]; exact hd_fst)
    have hpinv_eq : P.facePerm⁻¹ d = P.rot⁻¹ d_vu :=
      P.rot.injective (by rw [hy, Perm.inv_def, P.rot.apply_symm_apply])
    exact hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm_inv P d, hpinv_eq]
      exact hprev_eq ▸ F.isThreeFace_rot_pow (k - 1) (by omega))

private theorem exists_fan_end_of_isBadNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v u : V}
    (hbad : IsBadNeighbor G P v u) :
    ∃ F ∈ fans P v, u = fanVertAt F 0 ∨ u = fanVertAt F F.len := by
  obtain ⟨hvu, hdeg_u, d, hd_fst, hconsec, hd4, hd_other⟩ := hbad
  have hd_not3 : ¬ IsThreeFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mp hd4
  let d_vu : G.Dart := ⟨(v, u), hvu⟩; let d_uv : G.Dart := d_vu.symm; let d₁ := P.facePerm⁻¹ d_vu
  have hd₁_fst : d₁.fst = u := facePerm_inv_fst_eq_snd P d_vu
  have hfp_d₁ : P.facePerm d₁ = d_vu := P.facePerm.apply_symm_apply d_vu
  have hfp_rot_inv : P.facePerm (P.rot⁻¹ d_vu) = d_uv := by
    rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply]
  have hne_uv_d₁ : d_uv ≠ d₁ := fun heq ↦ by
    have hs := congrArg Dart.symm (heq ▸ hfp_d₁)
    have hrot : P.rot d_uv = d_uv := by
      simpa only [PlanarRotation.facePerm_apply, Dart.symm_symm] using hs
    have hper1 := Function.IsPeriodicPt.minimalPeriod_le Nat.one_pos hrot
    rw [minimalPeriod_rot_eq_degree] at hper1; change G.degree u ≤ 1 at hper1; omega
  have hnot_cyc : ¬ P.facePerm.SameCycle d_uv d₁ := fun hsc ↦
    P.fst_ne_of_sameCycle_facePerm h2 hne_uv_d₁ hsc hd₁_fst.symm
  rcases hconsec with hfp | hfpinv
  · have hfpd : P.facePerm d = d_vu := by
      apply Dart.ext; exact Prod.ext hfp ((P.facePerm_snd d).trans hd_fst)
    have hd_eq : d = d₁ := P.facePerm.injective (hfpd.trans hfp_d₁.symm)
    have hd_vu_not3 : ¬ IsThreeFace P d_vu := fun h3 ↦ hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm P d, hfpd]; exact h3)
    have h3_prev : IsThreeFace P (P.rot⁻¹ d_vu) := by
      change faceLen P (P.rot⁻¹ d_vu) = 3; rw [← faceLen_facePerm P (P.rot⁻¹ d_vu), hfp_rot_inv]
      exact hd_other d_uv rfl (hd_eq ▸ hnot_cyc)
    obtain ⟨F, k, _, hkd⟩ := exists_fan_of_isThreeFace P ⟨d_vu, rfl, hd_vu_not3⟩
      (P.fst_rot_inv d_vu) h3_prev
    have hk_succ : (P.rot ^ (k + 1)) F.start = d_vu := by
      rw [pow_succ', Perm.mul_apply, hkd, Perm.inv_def, P.rot.apply_symm_apply]
    have hkl : k + 1 = F.len := by
      by_contra hne; exact hd_vu_not3 (hk_succ ▸ F.isThreeFace_rot_pow (k + 1) (by omega))
    exact ⟨F, mem_fans P v F,
      Or.inr (by change u = ((P.rot ^ F.len) F.start).snd; rw [← hkl, hk_succ])⟩
  · have hrot_eq : P.rot (P.facePerm⁻¹ d) = d.symm := by
      simpa only [Perm.inv_def, PlanarRotation.facePerm_apply, Dart.symm_symm] using
        congrArg Dart.symm (P.facePerm.apply_symm_apply d)
    have hy : P.rot (P.facePerm⁻¹ d) = d_vu := by
      apply Dart.ext; exact Prod.ext ((P.fst_rot _).trans hfpinv) (by rw [hrot_eq]; exact hd_fst)
    have hpinv_eq : P.facePerm⁻¹ d = P.rot⁻¹ d_vu :=
      P.rot.injective (by rw [hy, Perm.inv_def, P.rot.apply_symm_apply])
    have hd_eq : d = d_uv := by
      rw [← hfp_rot_inv, ← hpinv_eq, Perm.inv_def, P.facePerm.apply_symm_apply]
    have hprev_not3 : ¬ IsThreeFace P (P.rot⁻¹ d_vu) := fun h3 ↦ hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm_inv P d, hpinv_eq]; exact h3)
    have h3_vu : IsThreeFace P d_vu := by
      change faceLen P d_vu = 3; rw [← hfp_d₁, faceLen_facePerm]
      exact hd_other d₁ hd₁_fst fun hsc ↦ hnot_cyc (hd_eq ▸ hsc.symm)
    obtain ⟨F, k, _, hkd⟩ := exists_fan_of_isThreeFace P
      ⟨P.rot⁻¹ d_vu, P.fst_rot_inv d_vu, hprev_not3⟩ rfl h3_vu
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rfl
      · have hprev : (P.rot ^ (k - 1)) F.start = P.rot⁻¹ d_vu := P.rot.injective (by
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hkd,
            Perm.inv_def, P.rot.apply_symm_apply])
        exact False.elim (hprev_not3 (hprev ▸ F.isThreeFace_rot_pow (k - 1) (by omega)))
    subst hk0; simp only [pow_zero, Perm.one_apply] at hkd
    exact ⟨F, mem_fans P v F, Or.inl (by change u = ((P.rot ^ 0) F.start).snd; simp [hkd, d_vu])⟩

private theorem exists_fan_interior_of_isVeryBadNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {v u : V}
    (hnot3 : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    (hvbad : IsVeryBadNeighbor G P v u) :
    ∃ F ∈ fans P v, ∃ k : ℕ, 0 < k ∧ k < F.len ∧ u = fanVertAt F k := by
  obtain ⟨hvu, _, hall_u⟩ := hvbad; let d_vu : G.Dart := ⟨(v, u), hvu⟩
  have h3_vu : IsThreeFace P d_vu := by
    change faceLen P d_vu = 3; rw [← faceLen_facePerm_inv P d_vu]
    exact hall_u (P.facePerm⁻¹ d_vu) (facePerm_inv_fst_eq_snd P d_vu)
  have h3_prev : IsThreeFace P (P.rot⁻¹ d_vu) := by
    have hfp : P.facePerm (P.rot⁻¹ d_vu) = d_vu.symm := by
      rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply]
    change faceLen P (P.rot⁻¹ d_vu) = 3; rw [← faceLen_facePerm P (P.rot⁻¹ d_vu), hfp]
    exact hall_u d_vu.symm rfl
  obtain ⟨F, k, _, hkd⟩ := exists_fan_of_isThreeFace P hnot3 (P.fst_rot_inv d_vu) h3_prev
  have hk_succ : (P.rot ^ (k + 1)) F.start = d_vu := by
    rw [pow_succ', Perm.mul_apply, hkd, Perm.inv_def, P.rot.apply_symm_apply]
  have hk1_lt : k + 1 < F.len := by
    by_contra hge
    exact F.not_isThreeFace_rot_pow_len ((by omega : k + 1 = F.len) ▸ hk_succ ▸ h3_vu)
  exact ⟨F, mem_fans P v F, k + 1, Nat.succ_pos k, hk1_lt,
    by change u = ((P.rot ^ (k + 1)) F.start).snd; rw [hk_succ]⟩

private theorem sum_transferVF_fans {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (h2 : G.IsVertexConnected 2)
    {v : V} (hv6 : 6 ≤ G.degree v) (hnot3 : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    [DecidablePred (IsWeirdFace G P)] :
    ∑ f : FaceOrbit P, transferVF G P v f =
      ∑ F ∈ fans P v, ((F.len : ℚ) * (1 / 3 : ℚ) +
        ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ)) := by
  classical
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  rw [sum_transferVF_eq_sum_dart_fst P h2 v]; simp only [(by omega : 5 ≤ G.degree v), hv6, true_and]
  have hsub_D3 : ∑ d ∈ D_v, ((if IsThreeFace P d then (1 / 3 : ℚ) else 0) +
        (if IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d),
        ((1 / 3 : ℚ) + (if IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not D_v (IsThreeFace P)]
    have h0 : ∑ d ∈ D_v.filter (fun d ↦ ¬ IsThreeFace P d),
        ((if IsThreeFace P d then (1 / 3 : ℚ) else 0) +
          (if IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        have hn3 := (Finset.mem_filter.mp hd).2; simp [hn3, show ¬ IsWeirdFace G P d from (hn3 ·.1)]
    have h1 : D_v.filter (IsThreeFace P) =
        Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d) := by ext d; simp [D_v]
    rw [h0, add_zero, h1]
    exact Finset.sum_congr rfl fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2.2]
  rw [hsub_D3, ← biUnion_fans_darts P hnot3,
    Finset.sum_biUnion (fun _ _ _ _ hne ↦ Fan.disjoint_darts hne)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Fan.card_darts, nsmul_eq_mul, sum_ite_const]

private theorem sum_seven_plus_transferVF_VV [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PlanarRotation G) [Fintype (FaceOrbit P)]
    (h2 : G.IsVertexConnected 2) {v : V} (hv7 : 7 ≤ G.degree v)
    (hnot3 : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    [DecidablePred (IsWeirdFace G P)] [DecidablePred (IsBadNeighbor G P v)]
    [DecidablePred (IsVeryBadNeighbor G P v)] :
    (∑ f : FaceOrbit P, transferVF G P v f) + (∑ w : V, transferVV G P v w) ≤
      ∑ F ∈ fans P v, ((F.len : ℚ) * (1 / 3 : ℚ) +
        ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
        (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
        (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ)) := by
  have hVF_eq := sum_transferVF_fans P h2 (by omega : 6 ≤ G.degree v) hnot3
  have hdisj_all : (fans P v : Set (Fan P v)).PairwiseDisjoint fanAllVerts :=
    fun _ _ _ _ hne ↦ fanAllVerts_disjoint hne
  have hn6 : G.degree v ≠ 6 := by omega
  have hVV_eq : ∑ w : V, transferVV G P v w =
      ((Finset.univ.filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
        ((Finset.univ.filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ) := by
    have heq : ∀ w : V, transferVV G P v w = (if IsBadNeighbor G P v w then (1 / 3 : ℚ) else 0) +
        (if IsVeryBadNeighbor G P v w then (1 / 6 : ℚ) else 0) := fun w ↦ by
      rw [transferVV_eq]; simp only [hn6, hv7, false_and, true_and, ↓reduceIte, zero_add]
    simp_rw [heq, Finset.sum_add_distrib, sum_ite_const]
  have hsub_bad : Finset.univ.filter (IsBadNeighbor G P v) ⊆
      (fans P v).biUnion (fun F ↦ (fanAllVerts F).filter (IsBadNeighbor G P v)) := fun w hw ↦ by
    obtain ⟨F, hF, hw_end⟩ := exists_fan_end_of_isBadNeighbor P h2 (Finset.mem_filter.mp hw).2
    refine Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hw).2⟩⟩
    rcases hw_end with rfl | rfl <;>
      [exact Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, rfl⟩;
       exact Finset.mem_image.mpr ⟨⟨F.len, Nat.lt_succ_self _⟩, Finset.mem_univ _, rfl⟩]
  have hsub_vbad : Finset.univ.filter (IsVeryBadNeighbor G P v) ⊆
      (fans P v).biUnion (fun F ↦ (fanAllVerts F).filter (IsVeryBadNeighbor G P v)) := fun w hw ↦ by
    obtain ⟨F, hF, k, _, hkl, rfl⟩ :=
      exists_fan_interior_of_isVeryBadNeighbor P hnot3 (Finset.mem_filter.mp hw).2
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_of_lt hkl⟩, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hw).2⟩⟩
  have hbi_le : ∀ (P' : V → Prop) [DecidablePred P'],
      Finset.univ.filter P' ⊆ (fans P v).biUnion (fun F ↦ (fanAllVerts F).filter P') →
      ((Finset.univ.filter P').card : ℚ) ≤ ∑ F ∈ fans P v, (((fanAllVerts F).filter P').card : ℚ) :=
    fun _ _ hsub ↦ by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion
        fun F₁ h₁ F₂ h₂ hne ↦ (hdisj_all h₁ h₂ hne).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)).le
  have hcard_b := hbi_le (IsBadNeighbor G P v) hsub_bad
  have hcard_vb := hbi_le (IsVeryBadNeighbor G P v) hsub_vbad
  have hrhs : ∑ F ∈ fans P v, ((F.len : ℚ) * (1 / 3 : ℚ) +
        ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
        (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
        (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ)) =
      (∑ F ∈ fans P v, ((F.len : ℚ) * (1 / 3 : ℚ) +
        ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ))) +
      (∑ F ∈ fans P v, (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ)) * (1 / 3 : ℚ) +
      (∑ F ∈ fans P v, (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ)) *
        (1 / 6 : ℚ) := by simp only [Finset.sum_add_distrib, Finset.sum_mul]
  linarith

end FanHelpers

/-! ### 3. Final Vertex Charge Non-Negativity (`deg(v) = 3, 4, 5, 6, 7, ≥ 8`) -/

section VertexCharges

variable {V : Type*} [Fintype V]

private theorem finalChargeV_zero_inflow {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] {v : V}
    (hv3 : G.degree v ≠ 3) (hv5 : G.degree v ≠ 5) :
    finalChargeV G P v = initChargeV G v - (∑ f : FaceOrbit P, transferVF G P v f) -
      (∑ w : V, transferVV G P v w) := by
  rw [finalChargeV_eq G P v,
    Finset.sum_eq_zero fun f _ ↦ transferFV_eq_zero_of_degree_ne_three P f hv3,
    Finset.sum_eq_zero fun u _ ↦ transferVV_eq_zero_of_degree_ne_five P u hv5, add_zero, add_zero]

private theorem sum_transferVF_all_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (h2 : G.IsVertexConnected 2)
    {v : V} (hv6 : 6 ≤ G.degree v) (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d)
    (hnoweird : (∀ d : G.Dart, d.fst = v → IsThreeFace P d) →
      ∀ d : G.Dart, d.fst = v → ¬ IsWeirdFace G P d) :
    ∑ f : FaceOrbit P, transferVF G P v f = (G.degree v : ℚ) * (1 / 3 : ℚ) := by
  classical
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  rw [sum_transferVF_eq_sum_dart_fst P h2 v]
  have hsum : ∑ d ∈ D_v, ((if 5 ≤ G.degree v ∧ IsThreeFace P d then (1 / 3 : ℚ) else 0) +
      (if 6 ≤ G.degree v ∧ IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) = ∑ _ ∈ D_v, (1 / 3 : ℚ) :=
    Finset.sum_congr rfl fun d hd ↦ by
      have hdf := (Finset.mem_filter.mp hd).2
      simp [(by omega : 5 ≤ G.degree v), hv6, hall d hdf, hnoweird hall d hdf]
  rw [hsum, Finset.sum_const, card_dart_fst_eq_degree G v, nsmul_eq_mul]

private theorem fan_weird_at_ends {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : PlanarRotation G} {v : V} (hv4 : G.degree v ≠ 4) (hv7 : G.degree v ≤ 7) (F : Fan P v)
    (h48 : ∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm →
      G.degree d.fst = 4 → 8 ≤ G.degree d.snd)
    {k : ℕ} (hk : k < F.len) (hwk : IsWeirdFace G P ((P.rot ^ k) F.start)) :
    (k = 0 ∧ G.degree (fanVertAt F 0) = 4 ∧ 6 ≤ G.degree (fanVertAt F 1)) ∨
      (k = F.len - 1 ∧ G.degree (fanVertAt F F.len) = 4 ∧
        6 ≤ G.degree (fanVertAt F (F.len - 1))) := by
  obtain ⟨hfst, hfp1, hfp2⟩ := fan_rot_pow_boundary F hk
  obtain ⟨_, hcases⟩ := hwk; dsimp only at hcases; rw [hfst, hfp1, hfp2] at hcases
  rcases hcases with ⟨hv4_eq, _⟩ | ⟨_, h41, h60⟩ | ⟨_, h61, h40⟩
  · exact absurd hv4_eq hv4
  · have hkl : k + 1 = F.len := by
      by_contra hne; exact fan_not_adj_four_interior hv7 F h48 (Nat.succ_pos k) (by omega) h41
    have hk_eq : k = F.len - 1 := by omega
    rw [hkl] at h41; rw [hk_eq] at h60; exact Or.inr ⟨hk_eq, h41, h60⟩
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rfl
      · exact False.elim (fan_not_adj_four_interior hv7 F h48 hpos hk h40)
    subst hk0; exact Or.inl ⟨rfl, h40, h61⟩

private theorem fan_filter_bad_eq_ends [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : PlanarRotation G} (h2 : G.IsVertexConnected 2) {v : V} (F : Fan P v)
    [DecidablePred (IsBadNeighbor G P v)] :
    (fanAllVerts F).filter (IsBadNeighbor G P v) =
      (fanEndVerts F).filter (IsBadNeighbor G P v) := by
  apply Finset.Subset.antisymm
  · intro u hu; obtain ⟨huA, hbu⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
    have hi_end : i.1 = 0 ∨ i.1 = F.len := by
      by_contra hne; exact fan_not_isBadNeighbor_interior h2 F (by omega) (by omega) hbu
    rcases hi_end with heq | heq <;> exact Finset.mem_filter.mpr ⟨by simp [fanEndVerts, heq], hbu⟩
  · exact Finset.filter_subset_filter _ (fanEndVerts_subset_allVerts F)

/-- **Case `deg(v) = 3`.** Every `3`-vertex receives at least `2 * (1/2) = 1` from incident
`5⁺`-faces and loses nothing, so `finalChargeV G P v ≥ 0`. -/
theorem finalChargeV_nonneg_of_degree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : G.degree v = 3)
    (hno3 : ∀ d : G.Dart, IsThreeFace P d → G.degree d.fst ≠ 3)
    (hno24 : ∀ d₁ d₂ : G.Dart, d₁.fst = v → d₂.fst = v →
      ¬ P.facePerm.SameCycle d₁ d₂ → IsFourFace P d₁ → IsFourFace P d₂ → G.degree v ≠ 3) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_eq G P v]
  have hVF0 : ∑ f : FaceOrbit P, transferVF G P v f = 0 :=
    Finset.sum_eq_zero fun f _ ↦ transferVF_eq_zero_of_degree_le_four P (by omega) f
  have hVV_out0 : ∑ w : V, transferVV G P v w = 0 :=
    Finset.sum_eq_zero fun w _ ↦ transferVV_eq_zero_of_degree_le_five P (by omega) w
  have hVV_in0 : ∑ u : V, transferVV G P u v = 0 :=
    Finset.sum_eq_zero fun u _ ↦ transferVV_eq_zero_of_degree_ne_five P u (by omega)
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  have hD_card : D_v.card = 3 := (card_dart_fst_eq_degree G v).trans hv
  have hFV_sum : ∑ f : FaceOrbit P, transferFV G P f v =
      ∑ d ∈ D_v, (if 5 ≤ faceLen P d then (1 / 2 : ℚ) else 0) := by
    have hf : ∑ f : FaceOrbit P, transferFV G P f v =
        ∑ f ∈ Finset.univ.filter (IncidentVF P v), transferFV G P f v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IncidentVF P v)]
      have h0 : ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ IncidentVF P v f), transferFV G P f v = 0 :=
        Finset.sum_eq_zero fun f hmf ↦ by
          rw [transferFV_apply]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hmf).2 h.1)
      linarith
    rw [hf, sum_incidentVF_eq_sum_dart_fst P h2 v]
    refine Finset.sum_congr (by ext d; simp [D_v]) fun d hd ↦ ?_
    have hinc : IncidentVF P v (Quotient.mk (SameCycle.setoid P.facePerm) d) :=
      ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
    rw [transferFV_apply, faceOrbitLen_mk]; simp [hinc, hv]
  have hle1_not5 : (D_v.filter (fun d ↦ ¬ 5 ≤ faceLen P d)).card ≤ 1 :=
    Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ by
      obtain ⟨hd₁v, hn5₁⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨hd₂v, hn5₂⟩ := Finset.mem_filter.mp hd₂
      have h1 := (Finset.mem_filter.mp hd₁v).2; have h2' := (Finset.mem_filter.mp hd₂v).2
      have hl1 := three_le_faceLen P h2 d₁; have hl2 := three_le_faceLen P h2 d₂
      have hne3₁ : faceLen P d₁ ≠ 3 := fun h3 ↦ hno3 d₁ h3 (h1 ▸ hv)
      have hne3₂ : faceLen P d₂ ≠ 3 := fun h3 ↦ hno3 d₂ h3 (h2' ▸ hv)
      by_contra hne
      exact hno24 d₁ d₂ h1 h2'
        (fun hsc ↦ P.fst_ne_of_sameCycle_facePerm h2 hne hsc (h1.trans h2'.symm))
        (by change faceLen P d₁ = 4; omega) (by change faceLen P d₂ = 4; omega) hv
  have hpart := Finset.card_filter_add_card_filter_not (s := D_v) (p := fun d ↦ 5 ≤ faceLen P d)
  have hge2_q : (2 : ℚ) ≤ ((D_v.filter (fun d ↦ 5 ≤ faceLen P d)).card : ℚ) := by
    exact_mod_cast (by omega : 2 ≤ (D_v.filter (fun d ↦ 5 ≤ faceLen P d)).card)
  rw [hFV_sum, sum_ite_const]
  have hinit : initChargeV G v = -1 := by change (G.degree v : ℚ) - 4 = -1; rw [hv]; norm_num
  linarith

/-- **Case `deg(v) = 4`.** A `4`-vertex neither sends nor receives any charge, so
`finalChargeV G P v = 0 ≥ 0`. -/
theorem finalChargeV_nonneg_of_degree_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {v : V} (hv : G.degree v = 4) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_zero_inflow P (by omega) (by omega),
    Finset.sum_eq_zero fun f _ ↦ transferVF_eq_zero_of_degree_le_four P (by omega) f,
    Finset.sum_eq_zero fun w _ ↦ transferVV_eq_zero_of_degree_le_five P (by omega) w]
  have hinit : initChargeV G v = 0 := by change (G.degree v : ℚ) - 4 = 0; rw [hv]; norm_num
  linarith

/-- **Case `deg(v) = 5`.** Depending on whether `v` is incident to `≤ 3`, `4`, or `5` `3`-faces,
rule `R1` loss is compensated by rules `R4`, `R5`, and `R6`. -/
theorem finalChargeV_nonneg_of_degree_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : G.degree v = 5)
    (h5_5 : (∀ d : G.Dart, d.fst = v → IsThreeFace P d) →
      4 ≤ ((G.neighborFinset v).filter fun u ↦ 7 ≤ G.degree u).card)
    (h5_4 : ∀ d : G.Dart, d.fst = v → IsFourPlusFace P d →
      (∀ d' : G.Dart, d'.fst = v → ¬ P.facePerm.SameCycle d' d → IsThreeFace P d') →
      (6 ≤ G.degree (P.facePerm d).fst ∧ 6 ≤ G.degree (P.facePerm⁻¹ d).fst) ∨
        7 ≤ G.degree (P.facePerm d).fst ∨ 7 ≤ G.degree (P.facePerm⁻¹ d).fst) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_eq G P v]
  have hFV0 : ∑ f : FaceOrbit P, transferFV G P f v = 0 :=
    Finset.sum_eq_zero fun f _ ↦ transferFV_eq_zero_of_degree_ne_three P f (by omega)
  have hVV_out0 : ∑ w : V, transferVV G P v w = 0 :=
    Finset.sum_eq_zero fun w _ ↦ transferVV_eq_zero_of_degree_le_five P (by omega) w
  have hinit : initChargeV G v = 1 := by change (G.degree v : ℚ) - 4 = 1; rw [hv]; norm_num
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  have hD_card : D_v.card = 5 := (card_dart_fst_eq_degree G v).trans hv
  have hVF_eq : ∑ f : FaceOrbit P, transferVF G P v f =
      ((D_v.filter (IsThreeFace P)).card : ℚ) * (1 / 3 : ℚ) := by
    rw [sum_transferVF_eq_sum_dart_fst P h2 v]
    have h5 : 5 ≤ G.degree v := by omega
    have h6 : ¬ 6 ≤ G.degree v := by omega
    have hs : ∑ d ∈ D_v, ((if 5 ≤ G.degree v ∧ IsThreeFace P d then (1 / 3 : ℚ) else 0) +
        (if 6 ≤ G.degree v ∧ IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) =
        ∑ d ∈ D_v, (if IsThreeFace P d then (1 / 3 : ℚ) else 0) :=
      Finset.sum_congr rfl fun d _ ↦ by simp [h5, h6]
    rw [hs, sum_ite_const]
  have hpart := Finset.card_filter_add_card_filter_not (s := D_v) (p := IsThreeFace P)
  by_cases hc3 : (D_v.filter (IsThreeFace P)).card ≤ 3
  · have hc3_q : ((D_v.filter (IsThreeFace P)).card : ℚ) ≤ 3 := by exact_mod_cast hc3
    have hVV_nn : (0 : ℚ) ≤ ∑ u : V, transferVV G P u v :=
      Finset.sum_nonneg fun u _ ↦ transferVV_nonneg G P u v
    linarith
  · by_cases hc4 : (D_v.filter (IsThreeFace P)).card = 4
    · obtain ⟨d, hd_sing⟩ := Finset.card_eq_one.mp (by omega :
        (D_v.filter (fun d ↦ ¬ IsThreeFace P d)).card = 1)
      obtain ⟨hd_Dv, hd_not3⟩ := Finset.mem_filter.mp (hd_sing ▸ Finset.mem_singleton_self d)
      have hd_fst : d.fst = v := (Finset.mem_filter.mp hd_Dv).2
      have hd4 : IsFourPlusFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mpr hd_not3
      have hd_other : ∀ d' : G.Dart, d'.fst = v → ¬ P.facePerm.SameCycle d' d → IsThreeFace P d' :=
        fun d' hd'_fst hnsc ↦ by
          by_contra hn3'
          have heq : d' = d := Finset.mem_singleton.mp (hd_sing ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'_fst⟩, hn3'⟩)
          exact hnsc (heq ▸ Perm.SameCycle.refl _ _)
      let u₁ := (P.facePerm d).fst; let u₂ := (P.facePerm⁻¹ d).fst
      have hu₁_bad : IsBadNeighbor G P u₁ v :=
        ⟨((P.facePerm_snd d).trans hd_fst) ▸ (P.facePerm d).adj, hv, d, hd_fst, Or.inl rfl,
          hd4, hd_other⟩
      have hu₂_bad : IsBadNeighbor G P u₂ v := ⟨by
        have hadj := d.adj; rw [hd_fst, ← facePerm_inv_fst_eq_snd P d] at hadj; exact hadj.symm,
        hv, d, hd_fst, Or.inr rfl, hd4, hd_other⟩
      have hne_u : u₁ ≠ u₂ := fun heq ↦ by
        have h2p : ((P.facePerm ^ (2 : ℕ)) (P.facePerm⁻¹ d)).fst =
            ((P.facePerm ^ (0 : ℕ)) (P.facePerm⁻¹ d)).fst := by
          rw [sq, Perm.mul_apply, Perm.inv_def, P.facePerm.apply_symm_apply, pow_zero,
            Perm.one_apply]; exact heq
        have hlen4 : 4 ≤ faceLen P (P.facePerm⁻¹ d) := by rw [faceLen_facePerm_inv]; exact hd4
        have hval : (2 : ℕ) = 0 := congrArg Fin.val
          (P.facePerm_pow_fst_injective h2 (P.facePerm⁻¹ d)
            (a₁ := ⟨2, by change 2 < faceLen P _; omega⟩)
            (a₂ := ⟨0, by change 0 < faceLen P _; omega⟩) h2p)
        omega
      have h13 : ∀ u : V, IsBadNeighbor G P u v → 7 ≤ G.degree u →
          (1 / 3 : ℚ) ≤ transferVV G P u v := fun u hub hu7 ↦ by
        have hn6 : G.degree u ≠ 6 := by omega
        rw [transferVV_eq]; simp [hn6, hu7, hub, isBadNeighbor_not_isVeryBadNeighbor P hub]
      have h16 : ∀ u : V, IsBadNeighbor G P u v → 6 ≤ G.degree u →
          (1 / 6 : ℚ) ≤ transferVV G P u v := fun u hub hu6 ↦ by
        by_cases h7 : 7 ≤ G.degree u
        · linarith [h13 u hub h7]
        · have h6 : G.degree u = 6 := by omega
          rw [transferVV_eq]; simp [h6, hub, isBadNeighbor_not_isVeryBadNeighbor P hub]
      have hVV_ge : (1 / 3 : ℚ) ≤ ∑ u : V, transferVV G P u v := by
        rcases h5_4 d hd_fst hd4 hd_other with ⟨h6₁, h6₂⟩ | h7₁ | h7₂
        · have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({u₁, u₂} : Finset V)) fun x _ _ ↦ transferVV_nonneg G P x v
          rw [Finset.sum_pair hne_u] at hle; linarith [h16 u₁ hu₁_bad h6₁, h16 u₂ hu₂_bad h6₂]
        · exact (h13 u₁ hu₁_bad h7₁).trans
            (Finset.single_le_sum (fun x _ ↦ transferVV_nonneg G P x v) (Finset.mem_univ u₁))
        · exact (h13 u₂ hu₂_bad h7₂).trans
            (Finset.single_le_sum (fun x _ ↦ transferVV_nonneg G P x v) (Finset.mem_univ u₂))
      rw [hc4] at hVF_eq; linarith
    · have hc5 : (D_v.filter (IsThreeFace P)).card = 5 := by omega
      have hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d := fun d hd_fst ↦ by
        have heq : D_v.filter (IsThreeFace P) = D_v :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hmem : d ∈ D_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_fst⟩
        rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
      let S7 := (G.neighborFinset v).filter fun u ↦ 7 ≤ G.degree u
      have hS7_card : (4 : ℚ) ≤ (S7.card : ℚ) := by exact_mod_cast h5_5 hall
      have hle1 : ∑ _ ∈ S7, (1 / 6 : ℚ) ≤ ∑ u ∈ S7, transferVV G P u v :=
        Finset.sum_le_sum fun u hu ↦ by
          obtain ⟨hu_nb, hu7⟩ := Finset.mem_filter.mp hu
          have hvbad : IsVeryBadNeighbor G P u v :=
            ⟨((G.mem_neighborFinset v u).mp hu_nb).symm, hv, hall⟩
          have hn6 : G.degree u ≠ 6 := by omega
          rw [transferVV_eq]
          simp [hn6, hu7, hvbad, show ¬ IsBadNeighbor G P u v from
            fun hb ↦ isBadNeighbor_not_isVeryBadNeighbor P hb hvbad]
      have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S7)
        fun x _ _ ↦ transferVV_nonneg G P x v
      rw [Finset.sum_const, nsmul_eq_mul] at hle1; rw [hc5] at hVF_eq; linarith

/-- **Case `deg(v) = 6`.** Whether `v` is incident to six `3`-faces or at most five `3`-faces, fan
counting bounds the total R1+R2+R4 loss by `2 = 6 - 4`. -/
theorem finalChargeV_nonneg_of_degree_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : G.degree v = 6)
    (hnoweird : (∀ d : G.Dart, d.fst = v → IsThreeFace P d) →
      ∀ d : G.Dart, d.fst = v → ¬ IsWeirdFace G P d)
    (h48 : ∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm →
      G.degree d.fst = 4 → 8 ≤ G.degree d.snd) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_zero_inflow P (by omega) (by omega)]
  have hinit : initChargeV G v = 2 := by change (G.degree v : ℚ) - 4 = 2; rw [hv]; norm_num
  by_cases hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d
  · have hVF := sum_transferVF_all_three P h2 (by omega : 6 ≤ G.degree v) hall hnoweird
    have hVV : ∑ w : V, transferVV G P v w = 0 := Finset.sum_eq_zero fun w _ ↦ by
      have hn7 : ¬ 7 ≤ G.degree v := by omega
      rw [transferVV_eq]; simp [hn7, not_isBadNeighbor_of_forall_isThreeFace P hall]
    rw [hVF, hv] at *; norm_num at *; linarith
  · push Not at hall
    have hVF := sum_transferVF_fans P h2 (by omega : 6 ≤ G.degree v) hall
    have hVV : ∑ w : V, transferVV G P v w =
        ((Finset.univ.filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ) := by
      have heq : ∀ w : V, transferVV G P v w =
          if IsBadNeighbor G P v w then (1 / 6 : ℚ) else 0 := fun w ↦ by
        rw [transferVV_eq]; simp [hv]
      simp_rw [heq, sum_ite_const]
    have hdisj_end : (fans P v : Set (Fan P v)).PairwiseDisjoint fanEndVerts :=
      fun _ _ _ _ hne ↦ (fanAllVerts_disjoint hne).mono
        (fanEndVerts_subset_allVerts _) (fanEndVerts_subset_allVerts _)
    have hsub_bad : Finset.univ.filter (IsBadNeighbor G P v) ⊆
        (fans P v).biUnion (fun F ↦ (fanEndVerts F).filter (IsBadNeighbor G P v)) := fun w hw ↦ by
      have hbw := (Finset.mem_filter.mp hw).2
      obtain ⟨F, hF, hwend⟩ := exists_fan_end_of_isBadNeighbor P h2 hbw
      refine Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨?_, hbw⟩⟩
      rcases hwend with rfl | rfl <;> simp [fanEndVerts]
    have hcard_b : ((Finset.univ.filter (IsBadNeighbor G P v)).card : ℚ) ≤
        ∑ F ∈ fans P v, (((fanEndVerts F).filter (IsBadNeighbor G P v)).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hsub_bad).trans
        (Finset.card_biUnion (fun F₁ h₁ F₂ h₂ hne ↦ (hdisj_end h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))).le
    have hfan_le2 : ∀ F ∈ fans P v, (F.darts.filter (IsWeirdFace G P)).card +
        ((fanEndVerts F).filter (IsBadNeighbor G P v)).card ≤ 2 := fun F _ ↦ by
      let φ : G.Dart → V := fun d ↦
        if G.degree (P.facePerm d).fst = 4 then (P.facePerm d).fst
        else (P.facePerm (P.facePerm d)).fst
      have hφ_bd : ∀ {k : ℕ}, k < F.len →
          φ ((P.rot ^ k) F.start) = fanVertAt F (k + 1) ∨
            φ ((P.rot ^ k) F.start) = fanVertAt F k := fun {k} hk ↦ by
        have hb := fan_rot_pow_boundary F hk
        dsimp only [φ]; split_ifs <;> [exact Or.inl hb.2.1; exact Or.inr hb.2.2]
      have hφ_mem : ∀ d ∈ F.darts.filter (IsWeirdFace G P),
          φ d ∈ (fanEndVerts F).filter (fun u ↦ ¬ IsBadNeighbor G P v u) := fun d hd ↦ by
        obtain ⟨k, hk, rfl⟩ := (F.mem_darts d).mp (Finset.mem_filter.mp hd).1
        have hwk := fan_weird_at_ends (by omega) (by omega) F h48 hk (Finset.mem_filter.mp hd).2
        have hb := fan_rot_pow_boundary F hk
        have hmem_deg : φ ((P.rot ^ k) F.start) ∈ fanEndVerts F ∧
            G.degree (φ ((P.rot ^ k) F.start)) = 4 := by
          rcases hwk with ⟨rfl, h40, h61⟩ | ⟨rfl, h4l, _⟩
          · have hc : G.degree (P.facePerm ((P.rot ^ 0) F.start)).fst ≠ 4 := by
              rw [hb.2.1]; have : 6 ≤ G.degree (fanVertAt F (0 + 1)) := h61; omega
            have hφ_eq : φ ((P.rot ^ 0) F.start) = fanVertAt F 0 := by
              dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc h)), hb.2.2]
            exact ⟨hφ_eq ▸ by simp [fanEndVerts], hφ_eq ▸ h40⟩
          · have hkl : F.len - 1 + 1 = F.len := Nat.sub_add_cancel F.len_pos
            have hc : G.degree (P.facePerm ((P.rot ^ (F.len - 1)) F.start)).fst = 4 := by
              rw [hb.2.1, hkl]; exact h4l
            have hφ_eq : φ ((P.rot ^ (F.len - 1)) F.start) = fanVertAt F F.len := by
              dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc)), hb.2.1, hkl]
            exact ⟨hφ_eq ▸ by simp [fanEndVerts], hφ_eq ▸ h4l⟩
        exact Finset.mem_filter.mpr ⟨hmem_deg.1, fun hbu ↦ by have := hbu.2.1; omega⟩
      have hφ_inj : Set.InjOn φ (F.darts.filter (IsWeirdFace G P)) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
        obtain ⟨k₁, hk₁, rfl⟩ := (F.mem_darts d₁).mp (Finset.mem_filter.mp hd₁).1
        obtain ⟨k₂, hk₂, rfl⟩ := (F.mem_darts d₂).mp (Finset.mem_filter.mp hd₂).1
        have hidx : ∀ (k : ℕ) (_ : k < F.len) (u : V), φ ((P.rot ^ k) F.start) = u →
            (u = fanVertAt F 0 → k = 0) ∧ (u = fanVertAt F F.len → k = F.len - 1) := by
          intro k hk u hφu
          refine ⟨fun h0 ↦ ?_, fun hl ↦ ?_⟩
          · rcases hφ_bd hk with h | h
            · exact absurd (fanVertAt_inj F hk (Nat.zero_le _) (h.symm.trans (hφu.trans h0)))
                (by omega)
            · exact fanVertAt_inj F hk.le (Nat.zero_le _) (h.symm.trans (hφu.trans h0))
          · rcases hφ_bd hk with h | h
            · have := fanVertAt_inj F hk le_rfl (h.symm.trans (hφu.trans hl)); omega
            · exact absurd (fanVertAt_inj F hk.le le_rfl (h.symm.trans (hφu.trans hl))) hk.ne
        have hm1 := (Finset.mem_filter.mp (hφ_mem _ hd₁)).1
        have hi1 := hidx k₁ hk₁ _ rfl; have hi2 := hidx k₂ hk₂ _ heq.symm
        rcases Finset.mem_insert.mp hm1 with h0 | hl
        · rw [hi1.1 h0, hi2.1 h0]
        · rw [Finset.mem_singleton] at hl; rw [hi1.2 hl, hi2.2 hl]
      have hcard_w : (F.darts.filter (IsWeirdFace G P)).card ≤
          ((fanEndVerts F).filter (fun u ↦ ¬ IsBadNeighbor G P v u)).card :=
        (Finset.card_image_of_injOn hφ_inj).symm ▸
          Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
      have hpart_e := Finset.card_filter_add_card_filter_not (s := fanEndVerts F)
        (p := IsBadNeighbor G P v)
      have hend_le2 : (fanEndVerts F).card ≤ 2 := Finset.card_insert_le _ _
      omega
    have hsum_deg_q : ∑ F ∈ fans P v, ((F.len : ℚ) + 1) ≤ 6 := by
      have h := sum_fan_len_add_one_le_degree P v; rw [hv] at h; exact_mod_cast h
    have hsum_t : ∑ F ∈ fans P v, (((F.len : ℚ) * (1 / 3 : ℚ) +
          ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ)) +
          (((fanEndVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ)) ≤
        ∑ F ∈ fans P v, ((F.len : ℚ) + 1) * (1 / 3 : ℚ) := Finset.sum_le_sum fun F hF ↦ by
      have h2q : ((F.darts.filter (IsWeirdFace G P)).card : ℚ) +
          (((fanEndVerts F).filter (IsBadNeighbor G P v)).card : ℚ) ≤ 2 := by
        exact_mod_cast hfan_le2 F hF
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_t; linarith

/-- Fan weight upper bound `α(t)` for a fan of length `t ∈ {1, …, 6}` around a `7`-vertex. -/
def fanAlpha : ℕ → ℚ
  | 1 => 4 / 6 | 2 => 8 / 6 | 3 => 10 / 6 | 4 => 13 / 6 | 5 => 15 / 6 | 6 => 18 / 6 | _ => 0

private theorem fanAlpha_step_bound {α : Type*} (S : Finset α) (f : α → ℕ)
    (hpos : ∀ x ∈ S, 1 ≤ f x) :
    ∀ B ≤ 7, (∑ x ∈ S, (f x + 1)) ≤ B → (∑ x ∈ S, fanAlpha (f x)) ≤
      if B = 0 then 0 else if B = 1 then 0 else if B = 2 then 4 / 6
      else if B = 3 then 8 / 6 else if B = 4 then 10 / 6
      else if B = 5 then 13 / 6 else if B = 6 then 16 / 6 else 18 / 6 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro B _ _; simp only [Finset.sum_empty]; split_ifs <;> norm_num
  | @insert a s ha ih =>
    intro B hB7 hsum; rw [Finset.sum_insert ha] at hsum ⊢
    have hfa1 : 1 ≤ f a := hpos a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx))
      (B - (f a + 1)) (by omega) (by omega)
    rcases (by omega : f a = 1 ∨ f a = 2 ∨ f a = 3 ∨ f a = 4 ∨ f a = 5 ∨ f a = 6) with
      hfa | hfa | hfa | hfa | hfa | hfa <;>
    rcases (by omega : B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 ∨ B = 6 ∨ B = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try omega) <;> (rw [hfa] at hih ⊢; norm_num [fanAlpha] at hih ⊢; linarith)

private theorem fanAlpha_len_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : G.degree v = 7)
    (hnot3 : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    (h48 : ∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm →
      G.degree d.fst = 4 → 8 ≤ G.degree d.snd)
    (hvb_vb : ∀ v₁ v₂ : V, IsVeryBadNeighbor G P v v₁ → IsVeryBadNeighbor G P v v₂ →
      ¬ G.Adj v₁ v₂)
    (hvb_b : ∀ v₁ v₂ : V, IsVeryBadNeighbor G P v v₁ → IsBadNeighbor G P v v₂ → ¬ G.Adj v₁ v₂)
    (hb_b : ∀ v₁ v₂ : V, IsBadNeighbor G P v v₁ → IsBadNeighbor G P v v₂ → ¬ G.Adj v₁ v₂)
    [DecidablePred (IsWeirdFace G P)] [DecidablePred (IsBadNeighbor G P v)]
    [DecidablePred (IsVeryBadNeighbor G P v)] {F : Fan P v} (hF_le6 : F.len ≤ 6) :
    (F.len : ℚ) * (1 / 3 : ℚ) + ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
      (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
      (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ) ≤
      fanAlpha F.len := by
  have hF_pos := F.len_pos
  have hk_weird : ∀ {k : ℕ}, k < F.len → IsWeirdFace G P ((P.rot ^ k) F.start) →
      (k = 0 ∧ G.degree (fanVertAt F 0) = 4 ∧ 6 ≤ G.degree (fanVertAt F 1)) ∨
        (k = F.len - 1 ∧ G.degree (fanVertAt F F.len) = 4 ∧
          6 ≤ G.degree (fanVertAt F (F.len - 1))) :=
    fun hk hwk ↦ fan_weird_at_ends (by omega) (by omega) F h48 hk hwk
  have hbad_ends := fan_filter_bad_eq_ends h2 F
  have hvbad_int : ∀ i : Fin (F.len + 1), IsVeryBadNeighbor G P v (fanVertAt F i.1) →
      0 < i.1 ∧ i.1 < F.len := fun i hvbi ↦ by
    obtain ⟨F', _, k, hk0, hkl, heq⟩ := exists_fan_interior_of_isVeryBadNeighbor P hnot3 hvbi
    have hf1 : ((P.rot ^ i.1) F.start).fst = v := by
      simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow i.1 F.start
    have hf2 : ((P.rot ^ k) F'.start).fst = v := by
      simpa only [zpow_natCast, F'.start_fst] using P.fst_rot_zpow k F'.start
    obtain ⟨rfl, rfl⟩ := Fan.eq_and_idx_eq_of_rot_pow_eq (Nat.lt_succ_iff.mp i.2) hkl.le
      (by apply Dart.ext; exact Prod.ext (hf1.trans hf2.symm) heq)
    exact ⟨hk0, hkl⟩
  by_cases hlen1 : F.len = 1
  · have hF_darts : F.darts = {F.start} := Finset.eq_of_subset_of_card_le
      (fun d hd ↦ by obtain ⟨k, hk, rfl⟩ := (F.mem_darts d).mp hd; simp [(by omega : k = 0)])
      (by rw [Fan.card_darts, hlen1]; simp)
    have hall_eq : fanAllVerts F = {fanVertAt F 0, fanVertAt F 1} := by
      ext u; simp only [fanAllVerts, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h <;> simp [← hi, h],
        fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨⟨0, by omega⟩, rfl⟩;
          exact ⟨⟨1, by omega⟩, rfl⟩]⟩
    have hno_vbad : (fanAllVerts F).filter (IsVeryBadNeighbor G P v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
        have := hvbad_int i (Finset.mem_filter.mp hu).2; omega
    have hbad_le1 : ((fanAllVerts F).filter (IsBadNeighbor G P v)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        have ham := (Finset.mem_filter.mp ha).1; rw [hall_eq] at ham
        have hbm := (Finset.mem_filter.mp hb).1; rw [hall_eq] at hbm
        have hadj01 := fanVertAt_adj_succ F (by omega : 0 < F.len)
        rcases Finset.mem_insert.mp ham with rfl | ha1 <;>
        rcases Finset.mem_insert.mp hbm with rfl | hb1
        · rfl
        · rw [Finset.mem_singleton] at hb1; subst hb1
          exact False.elim (hb_b _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hadj01)
        · rw [Finset.mem_singleton] at ha1; subst ha1
          exact False.elim (hb_b _ _ (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2 hadj01)
        · rw [Finset.mem_singleton] at ha1 hb1; exact ha1.trans hb1.symm
    by_cases hws : IsWeirdFace G P F.start
    · have hw0 := hk_weird (by omega : 0 < F.len) (by simpa using hws)
      have hno_bad : (fanAllVerts F).filter (IsBadNeighbor G P v) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          obtain ⟨huA, hbu⟩ := Finset.mem_filter.mp hu
          have hu5 : G.degree u = 5 := hbu.2.1; rw [hall_eq] at huA
          rcases Finset.mem_insert.mp huA with rfl | hu1
          · rcases hw0 with ⟨_, h4, _⟩ | ⟨_, _, h6⟩ <;>
              [omega; (rw [hlen1] at h6; simp at h6; omega)]
          · rw [Finset.mem_singleton] at hu1; subst hu1
            rcases hw0 with ⟨_, _, h6⟩ | ⟨_, h4, _⟩ <;> [omega; (rw [hlen1] at h4; omega)]
      have hwc : ((F.darts.filter (IsWeirdFace G P)).card : ℚ) ≤ 1 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Fan.card_darts, hlen1])
      rw [hno_bad, hno_vbad, hlen1]; simp [fanAlpha]; linarith
    · have hwc0 : F.darts.filter (IsWeirdFace G P) = ∅ := by
        rw [hF_darts, Finset.filter_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hws]
      have hb_q : (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) ≤ 1 := by
        exact_mod_cast hbad_le1
      rw [hwc0, hno_vbad, hlen1]; simp [fanAlpha]; linarith
  · have hlen2 : 2 ≤ F.len := by omega
    let d_left := F.start; let d_right := (P.rot ^ (F.len - 1)) F.start
    have hw_sub : F.darts.filter (IsWeirdFace G P) ⊆ {d_left, d_right} := fun d hd ↦ by
      obtain ⟨k, hk, rfl⟩ := (F.mem_darts d).mp (Finset.mem_filter.mp hd).1
      rcases hk_weird hk (Finset.mem_filter.mp hd).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [d_left, d_right]
    let L_sc := (if IsWeirdFace G P d_left then 1 else 0) +
      (if IsBadNeighbor G P v (fanVertAt F 0) then 2 else 0) +
      (if IsVeryBadNeighbor G P v (fanVertAt F 1) then 1 else 0)
    let R_sc := (if IsWeirdFace G P d_right then 1 else 0) +
      (if IsBadNeighbor G P v (fanVertAt F F.len) then 2 else 0) +
      (if 3 ≤ F.len ∧ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) then 1 else 0)
    have hL_le2 : L_sc ≤ 2 := by
      dsimp only [L_sc]; by_cases hwl : IsWeirdFace G P d_left
      · rcases hk_weird (by omega : 0 < F.len) (by simpa [d_left] using hwl) with
          ⟨_, h4, h6⟩ | ⟨_, _⟩
        · simp [hwl, show ¬ IsBadNeighbor G P v (fanVertAt F 0) from
            fun hb ↦ by have := hb.2.1; omega,
            show ¬ IsVeryBadNeighbor G P v (fanVertAt F 1) from fun h ↦ by have := h.2.1; omega]
        · omega
      · by_cases hb0 : IsBadNeighbor G P v (fanVertAt F 0)
        · simp [hwl, hb0, show ¬ IsVeryBadNeighbor G P v (fanVertAt F 1) from fun hvb ↦
            hvb_b _ _ hvb hb0 (fanVertAt_adj_succ F (by omega : 0 < F.len)).symm]
        · split_ifs <;> omega
    have hR_le2 : R_sc ≤ 2 := by
      dsimp only [R_sc]; by_cases hwr : IsWeirdFace G P d_right
      · rcases hk_weird (by omega : F.len - 1 < F.len) hwr with ⟨_, _⟩ | ⟨_, h4, h6⟩
        · omega
        · simp [hwr, show ¬ IsBadNeighbor G P v (fanVertAt F F.len) from
            fun hb ↦ by have := hb.2.1; omega,
            show ¬ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) from
            fun h ↦ by have := h.2.1; omega]
      · by_cases hbl : IsBadNeighbor G P v (fanVertAt F F.len)
        · have hnvbl : ¬ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) := fun hvb ↦ by
            have hadj := fanVertAt_adj_succ F (by omega : F.len - 1 < F.len)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ F.len)] at hadj; exact hvb_b _ _ hvb hbl hadj
          simp [hwr, hbl, hnvbl]
        · split_ifs <;> omega
    have hne_0l : fanVertAt F 0 ≠ fanVertAt F F.len := fun heq ↦
      absurd (fanVertAt_inj F (Nat.zero_le _) le_rfl heq) (by omega)
    have hne_d : d_left ≠ d_right := fun heq ↦ by
      have heq' : (P.rot ^ 0) F.start = (P.rot ^ (F.len - 1)) F.start := by
        simpa [d_left, d_right] using heq
      have := (Fan.eq_and_idx_eq_of_rot_pow_eq (Nat.zero_le _) (by omega) heq').2; omega
    have hw_card : (F.darts.filter (IsWeirdFace G P)).card ≤
        (if IsWeirdFace G P d_left then 1 else 0) + (if IsWeirdFace G P d_right then 1 else 0) := by
      have hc := Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨hw_sub hx, (Finset.mem_filter.mp hx).2⟩
      rw [Finset.filter_insert, Finset.filter_singleton] at hc
      by_cases h1 : IsWeirdFace G P d_left <;> by_cases h2' : IsWeirdFace G P d_right <;>
        simp_all [Finset.card_pair hne_d]
    have hb_card : 2 * ((fanAllVerts F).filter (IsBadNeighbor G P v)).card =
        (if IsBadNeighbor G P v (fanVertAt F 0) then 2 else 0) +
          (if IsBadNeighbor G P v (fanVertAt F F.len) then 2 else 0) := by
      rw [hbad_ends]; change 2 * (({fanVertAt F 0, fanVertAt F F.len} : Finset V).filter _).card = _
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases hb0 : IsBadNeighbor G P v (fanVertAt F 0) <;>
      by_cases hbl : IsBadNeighbor G P v (fanVertAt F F.len) <;>
      simp [hb0, hbl, Finset.card_pair hne_0l]
    let M_idx := (Finset.range (F.len - 3)).filter
      (fun j ↦ IsVeryBadNeighbor G P v (fanVertAt F (j + 2)))
    have hvb_split : ((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card ≤
        (if IsVeryBadNeighbor G P v (fanVertAt F 1) then 1 else 0) +
        (if 3 ≤ F.len ∧ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) then 1 else 0) +
        M_idx.card := by
      let evb : Finset V :=
        (if IsVeryBadNeighbor G P v (fanVertAt F 1) then {fanVertAt F 1} else ∅) ∪
        (if 3 ≤ F.len ∧ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) then
          {fanVertAt F (F.len - 1)} else ∅)
      have hsub_vb : (fanAllVerts F).filter (IsVeryBadNeighbor G P v) ⊆
          evb ∪ M_idx.image (fun j ↦ fanVertAt F (j + 2)) := fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
        have hvbu := (Finset.mem_filter.mp hu).2; have ⟨hi0, hil⟩ := hvbad_int i hvbu
        by_cases hi1 : i.1 = 1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by rw [hi1] at hvbu ⊢; simp [hvbu]))
        · by_cases hil1 : i.1 = F.len - 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (by rw [hil1] at hvbu ⊢; simp [(by omega : 3 ≤ F.len), hvbu]))
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.1 - 2,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                by rwa [Nat.sub_add_cancel (by omega : 2 ≤ i.1)]⟩,
              by rw [Nat.sub_add_cancel (by omega : 2 ≤ i.1)]⟩)
      have hc1 := (Finset.card_le_card hsub_vb).trans (Finset.card_union_le _ _)
      have hc2 := Finset.card_union_le
        (if IsVeryBadNeighbor G P v (fanVertAt F 1) then {fanVertAt F 1} else ∅)
        (if 3 ≤ F.len ∧ IsVeryBadNeighbor G P v (fanVertAt F (F.len - 1)) then
          {fanVertAt F (F.len - 1)} else ∅)
      have hc3 : (M_idx.image (fun j ↦ fanVertAt F (j + 2))).card ≤ M_idx.card :=
        Finset.card_image_le
      dsimp only [evb] at hc1; split_ifs at hc2 <;> simp_all <;> omega
    have hM_bound : M_idx.card ≤ if F.len ≤ 3 then 0 else (F.len - 2) / 2 := by
      by_cases hle3 : F.len ≤ 3
      · simp [M_idx, (by omega : F.len - 3 = 0), hle3]
      · have hpath := card_filter_path_nonconsec (F.len - 4)
          (fun j ↦ IsVeryBadNeighbor G P v (fanVertAt F (j + 2)))
          (fun j hj hj1 hj2 ↦ hvb_vb _ _ hj1 hj2 (by
            simpa only [Nat.add_right_comm j 1 2] using fanVertAt_adj_succ F (by omega)))
        have hM_le : 2 * M_idx.card ≤ F.len - 2 := by
          dsimp only [M_idx]; rw [(by omega : F.len - 3 = (F.len - 4) + 1)]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle3]; omega
    have hsum_q : ((F.darts.filter (IsWeirdFace G P)).card : ℚ) +
        2 * (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) +
        (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) ≤ 4 + (M_idx.card : ℚ) := by
      exact_mod_cast (by dsimp only [L_sc, R_sc] at hL_le2 hR_le2; omega :
        (F.darts.filter (IsWeirdFace G P)).card +
          2 * ((fanAllVerts F).filter (IsBadNeighbor G P v)).card +
          ((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card ≤ 4 + M_idx.card)
    rcases (by omega : F.len = 2 ∨ F.len = 3 ∨ F.len = 4 ∨ F.len = 5 ∨ F.len = 6) with
      hl | hl | hl | hl | hl <;>
    · rw [hl] at hM_bound ⊢
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, Nat.reduceDiv] at hM_bound
      have hM_q : (M_idx.card : ℚ) ≤ _ := Nat.cast_le.mpr hM_bound
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hM_q
      norm_num [fanAlpha]; linarith

/-- **Case `deg(v) = 7`.** Using `fanAlpha` (`4/6, 8/6, 10/6, 13/6, 15/6, 18/6`) and pairwise
non-adjacency of bad and very bad neighbors, total loss is at most `3`. -/
theorem finalChargeV_nonneg_of_degree_seven {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : G.degree v = 7)
    (hnoweird : (∀ d : G.Dart, d.fst = v → IsThreeFace P d) →
      ∀ d : G.Dart, d.fst = v → ¬ IsWeirdFace G P d)
    (h48 : ∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm →
      G.degree d.fst = 4 → 8 ≤ G.degree d.snd)
    (hvb_vb : ∀ v₁ v₂ : V, IsVeryBadNeighbor G P v v₁ → IsVeryBadNeighbor G P v v₂ →
      ¬ G.Adj v₁ v₂)
    (hvb_b : ∀ v₁ v₂ : V, IsVeryBadNeighbor G P v v₁ → IsBadNeighbor G P v v₂ → ¬ G.Adj v₁ v₂)
    (hb_b : ∀ v₁ v₂ : V, IsBadNeighbor G P v v₁ → IsBadNeighbor G P v v₂ → ¬ G.Adj v₁ v₂) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_zero_inflow P (by omega) (by omega)]
  have hinit : initChargeV G v = 3 := by change (G.degree v : ℚ) - 4 = 3; rw [hv]; norm_num
  by_cases hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d
  · have hVF := sum_transferVF_all_three P h2 (by omega : 6 ≤ G.degree v) hall hnoweird
    let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
    obtain ⟨d₀, hd₀_mem⟩ : D_v.Nonempty :=
      Finset.card_pos.mp (by rw [card_dart_fst_eq_degree, hv]; decide)
    have hd₀_fst : d₀.fst = v := (Finset.mem_filter.mp hd₀_mem).2
    let cyc : Fin 7 → V := fun i ↦ ((P.rot ^ i.1) d₀).snd
    have hcyc_adj : ∀ i : Fin 7, G.Adj (cyc i) (cyc ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ by
        have hadj := adj_snd_rot_snd_of_isThreeFace (hall ((P.rot ^ i.1) d₀)
          (by simpa only [zpow_natCast, hd₀_fst] using P.fst_rot_zpow i.1 d₀))
        have hrot_eq : P.rot ((P.rot ^ i.1) d₀) = (P.rot ^ ((i.1 + 1) % 7)) d₀ := by
          rw [← Perm.mul_apply, ← pow_succ']
          have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := i.1 + 1)
          rw [(minimalPeriod_rot_eq_degree P d₀).trans (hd₀_fst ▸ hv)] at hmod
          simpa only [Perm.coe_pow] using hmod.symm
        simpa only [cyc, hrot_eq] using hadj
    have hsub : Finset.univ.filter (IsVeryBadNeighbor G P v) ⊆
        (Finset.univ.filter (fun i : Fin 7 ↦ IsVeryBadNeighbor G P v (cyc i))).image cyc :=
      fun u hu ↦ by
        have hvbu := (Finset.mem_filter.mp hu).2
        obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq
          (P.sameCycle_of_fst_eq d₀ ⟨(v, u), hvbu.1⟩ hd₀_fst)
        have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := n)
        rw [(minimalPeriod_rot_eq_degree P d₀).trans (hd₀_fst ▸ hv)] at hmod
        have heq : (P.rot ^ (n % 7)) d₀ = ⟨(v, u), hvbu.1⟩ := by
          simpa only [Perm.coe_pow] using hmod.trans (by simpa only [Perm.coe_pow] using hn)
        have hidx : cyc ⟨n % 7, Nat.mod_lt _ (by omega)⟩ = u := by
          change ((P.rot ^ (n % 7)) d₀).snd = u; rw [heq]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx ▸ hvbu⟩, hidx⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2c := card_filter_cyclic_nonconsec_le_half (by omega : 2 ≤ 7)
      (fun i : Fin 7 ↦ IsVeryBadNeighbor G P v (cyc i))
      (fun i hi hi1 ↦ hvb_vb _ _ hi hi1 (hcyc_adj i))
    have hVV : ∑ w : V, transferVV G P v w ≤ 1 / 2 := by
      have heq : ∀ w : V, transferVV G P v w =
          if IsVeryBadNeighbor G P v w then (1 / 6 : ℚ) else 0 := fun w ↦ by
        rw [transferVV_eq]; simp [hv, not_isBadNeighbor_of_forall_isThreeFace P hall]
      simp_rw [heq, sum_ite_const]
      have hq : ((Finset.univ.filter (IsVeryBadNeighbor G P v)).card : ℚ) ≤ 3 := by
        exact_mod_cast (by omega : (Finset.univ.filter (IsVeryBadNeighbor G P v)).card ≤ 3)
      linarith
    rw [hVF, hv] at *; norm_num at *; linarith
  · push Not at hall
    have hloss := sum_seven_plus_transferVF_VV P h2 (by omega : 7 ≤ G.degree v) hall
    have hsum_deg := sum_fan_len_add_one_le_degree P v; rw [hv] at hsum_deg
    have hsum_alpha : ∑ F ∈ fans P v, fanAlpha F.len ≤ 3 := by
      have hb := fanAlpha_step_bound (fans P v) Fan.len (fun F _ ↦ F.len_pos) 7 le_rfl hsum_deg
      norm_num at hb; exact hb
    have hsum_fan : ∑ F ∈ fans P v, ((F.len : ℚ) * (1 / 3 : ℚ) +
        ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
        (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
        (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ)) ≤
        ∑ F ∈ fans P v, fanAlpha F.len :=
      Finset.sum_le_sum fun F hF ↦ fanAlpha_len_bound P h2 hv hall h48 hvb_vb hvb_b hb_b (by
        have := Finset.single_le_sum (f := fun X : Fan P v ↦ X.len + 1) (fun _ _ ↦ Nat.zero_le _) hF
        omega)
    linarith

/-- **Case `deg(v) ≥ 8`.** Total R1+R2+R5+R6 loss is at most `deg(v) / 2`, so
`finalChargeV G P v ≥ (deg(v) - 4) - deg(v) / 2 ≥ 0`. -/
theorem finalChargeV_nonneg_of_eight_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v : V} (hv : 8 ≤ G.degree v) :
    0 ≤ finalChargeV G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  rw [finalChargeV_zero_inflow P (by omega) (by omega)]
  have hinit : initChargeV G v = (G.degree v : ℚ) - 4 := rfl
  have hv_q : (8 : ℚ) ≤ (G.degree v : ℚ) := by exact_mod_cast hv
  by_cases hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d
  · let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
    have hVF_eq : ∑ f : FaceOrbit P, transferVF G P v f =
        ∑ d ∈ D_v, ((1 / 3 : ℚ) + (if IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) := by
      rw [sum_transferVF_eq_sum_dart_fst P h2 v]
      exact Finset.sum_congr rfl fun d hd ↦ by
        simp [(by omega : 5 ≤ G.degree v), (by omega : 6 ≤ G.degree v),
          hall d (Finset.mem_filter.mp hd).2]
    have hVV_le : ∑ w : V, transferVV G P v w ≤
        ∑ d ∈ D_v, (if IsVeryBadNeighbor G P v d.snd then (1 / 6 : ℚ) else 0) := by
      have heq : ∀ w : V, transferVV G P v w =
          if IsVeryBadNeighbor G P v w then (1 / 6 : ℚ) else 0 := fun w ↦ by
        rw [transferVV_eq]
        simp [(by omega : 7 ≤ G.degree v), not_isBadNeighbor_of_forall_isThreeFace P hall]
      simp_rw [heq, sum_ite_const]
      have hsub : Finset.univ.filter (IsVeryBadNeighbor G P v) ⊆
          (D_v.filter (fun d ↦ IsVeryBadNeighbor G P v d.snd)).image (fun d ↦ d.snd) :=
        fun w hw ↦ Finset.mem_image.mpr ⟨⟨(v, w), (Finset.mem_filter.mp hw).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hw).2⟩, rfl⟩
      have hc : ((Finset.univ.filter (IsVeryBadNeighbor G P v)).card : ℚ) ≤
          ((D_v.filter (fun d ↦ IsVeryBadNeighbor G P v d.snd)).card : ℚ) :=
        Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
      linarith
    have hs : ∑ d ∈ D_v, (((1 / 3 : ℚ) + (if IsWeirdFace G P d then (1 / 6 : ℚ) else 0)) +
          (if IsVeryBadNeighbor G P v d.snd then (1 / 6 : ℚ) else 0)) ≤ ∑ _ ∈ D_v, (1 / 2 : ℚ) :=
      Finset.sum_le_sum fun d hd ↦ by
        by_cases hwd : IsWeirdFace G P d
        · have hnvb : ¬ IsVeryBadNeighbor G P v d.snd := fun hvb ↦ by
            obtain ⟨h3, hcases⟩ := hwd; dsimp only at hcases
            rw [(Finset.mem_filter.mp hd).2, facePerm_sq_fst_eq_snd h3] at hcases
            have h5 : G.degree d.snd = 5 := hvb.2.1; omega
          simp [hwd, hnvb]; norm_num
        · split_ifs <;> norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, card_dart_fst_eq_degree G v, nsmul_eq_mul] at hs
    linarith
  · push Not at hall
    have hloss := sum_seven_plus_transferVF_VV P h2 (by omega : 7 ≤ G.degree v) hall
    have hsum_deg_q : ∑ F ∈ fans P v, ((F.len : ℚ) + 1) ≤ (G.degree v : ℚ) := by
      exact_mod_cast sum_fan_len_add_one_le_degree P v
    have hfan_half : ∀ F ∈ fans P v,
        (F.len : ℚ) * (1 / 3 : ℚ) + ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
          (((fanAllVerts F).filter (IsBadNeighbor G P v)).card : ℚ) * (1 / 3 : ℚ) +
          (((fanAllVerts F).filter (IsVeryBadNeighbor G P v)).card : ℚ) * (1 / 6 : ℚ) ≤
          ((F.len : ℚ) + 1) * (1 / 2 : ℚ) := fun F _ ↦ by
      let B_set := (fanAllVerts F).filter (IsBadNeighbor G P v)
      let VB_set := (fanAllVerts F).filter (IsVeryBadNeighbor G P v)
      have hdisj_bvb : Disjoint B_set VB_set := Finset.disjoint_left.mpr fun _ hub huvb ↦
        isBadNeighbor_not_isVeryBadNeighbor P
          (Finset.mem_filter.mp hub).2 (Finset.mem_filter.mp huvb).2
      have hB_le2 : B_set.card ≤ 2 := by
        rw [show B_set = (fanEndVerts F).filter (IsBadNeighbor G P v) from
          fan_filter_bad_eq_ends h2 F]
        exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
      have hall_card : (fanAllVerts F).card = F.len + 1 := by
        dsimp only [fanAllVerts]
        rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext
          (fanVertAt_inj F (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2) hij)),
          Finset.card_univ, Fintype.card_fin]
      let W_idx := (Finset.range F.len).filter (fun k ↦ IsWeirdFace G P ((P.rot ^ k) F.start))
      have hW_card : W_idx.card = (F.darts.filter (IsWeirdFace G P)).card := by
        have himg : W_idx.image (fun k ↦ (P.rot ^ k) F.start) =
            F.darts.filter (IsWeirdFace G P) := by
          ext d; simp only [W_idx, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Fan.mem_darts]
          exact ⟨fun ⟨k, ⟨hk, hwk⟩, hkd⟩ ↦ ⟨⟨k, hk, hkd⟩, hkd ▸ hwk⟩,
            fun ⟨⟨k, hk, hkd⟩, hwk⟩ ↦ ⟨k, ⟨hk, hkd ▸ hwk⟩, hkd⟩⟩
        rw [← himg, Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦
          (Fan.eq_and_idx_eq_of_rot_pow_eq (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1).le
            (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1).le heq).2]
      rcases W_idx.eq_empty_or_nonempty with hW_emp | hW_ne
      · have hp0 : (F.darts.filter (IsWeirdFace G P)).card = 0 := by rw [← hW_card, hW_emp]; simp
        have hbvb_le : B_set.card + VB_set.card ≤ F.len + 1 := by
          rw [← Finset.card_union_of_disjoint hdisj_bvb, ← hall_card]
          exact Finset.card_le_card
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hF_pos_q : (1 : ℚ) ≤ (F.len : ℚ) := by exact_mod_cast F.len_pos
        have hb_q : (B_set.card : ℚ) ≤ 2 := by exact_mod_cast hB_le2
        have hbvb_q : (B_set.card : ℚ) + (VB_set.card : ℚ) ≤ (F.len : ℚ) + 1 := by
          exact_mod_cast hbvb_le
        rw [hp0]; simp only [Nat.cast_zero, zero_mul, add_zero]
        change (F.len : ℚ) * (1 / 3 : ℚ) + (B_set.card : ℚ) * (1 / 3 : ℚ) +
          (VB_set.card : ℚ) * (1 / 6 : ℚ) ≤ ((F.len : ℚ) + 1) * (1 / 2 : ℚ); linarith
      · let k₀ := W_idx.min' hW_ne; let K_set : Finset ℕ := insert k₀ (W_idx.image (· + 1))
        have hk₀_not : k₀ ∉ W_idx.image (· + 1) := fun hm ↦ by
          obtain ⟨k, hkW, _⟩ := Finset.mem_image.mp hm; have := Finset.min'_le W_idx k hkW; omega
        have hK_card : K_set.card = W_idx.card + 1 := by
          dsimp only [K_set]; rw [Finset.card_insert_of_notMem hk₀_not,
            Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h)]
        have hk_not5 : ∀ k ∈ W_idx,
            G.degree (fanVertAt F k) ≠ 5 ∧ G.degree (fanVertAt F (k + 1)) ≠ 5 := fun k hkW ↦ by
          obtain ⟨hfst, hfp1, hfp2⟩ :=
            fan_rot_pow_boundary F (Finset.mem_range.mp (Finset.mem_filter.mp hkW).1)
          obtain ⟨_, hcases⟩ := (Finset.mem_filter.mp hkW).2
          dsimp only at hcases; rw [hfst, hfp1, hfp2] at hcases
          rcases hcases with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        have hK_le : ∀ m ∈ K_set, m ≤ F.len ∧ G.degree (fanVertAt F m) ≠ 5 := fun m hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · have hk₀_m := Finset.min'_mem W_idx hW_ne
            exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hk₀_m).1).le, (hk_not5 k₀ hk₀_m).1⟩
          · obtain ⟨k, hkW, rfl⟩ := Finset.mem_image.mp hm'
            exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hkW).1, (hk_not5 k hkW).2⟩
        have hK_disj : Disjoint (K_set.image (fanVertAt F)) (B_set ∪ VB_set) :=
          Finset.disjoint_left.mpr fun _ huK huBV ↦ by
            obtain ⟨m, hmK, rfl⟩ := Finset.mem_image.mp huK
            rcases Finset.mem_union.mp huBV with hub | huvb <;>
              [exact (hK_le m hmK).2 (Finset.mem_filter.mp hub).2.2.1;
               exact (hK_le m hmK).2 (Finset.mem_filter.mp huvb).2.2.1]
        have hK_sub : K_set.image (fanVertAt F) ⊆ fanAllVerts F := fun _ huK ↦ by
          obtain ⟨m, hmK, rfl⟩ := Finset.mem_image.mp huK
          exact Finset.mem_image.mpr
            ⟨⟨m, Nat.lt_succ_iff.mpr (hK_le m hmK).1⟩, Finset.mem_univ _, rfl⟩
        have hK_img_card : (K_set.image (fanVertAt F)).card = K_set.card :=
          Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦
            fanVertAt_inj F (hK_le m₁ hm₁).1 (hK_le m₂ hm₂).1 heq
        have htot_verts : (W_idx.card + 1) + (B_set.card + VB_set.card) ≤ F.len + 1 := by
          rw [← hK_card, ← hK_img_card, ← Finset.card_union_of_disjoint hdisj_bvb,
            ← Finset.card_union_of_disjoint hK_disj, ← hall_card]
          exact Finset.card_le_card (Finset.union_subset hK_sub
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
        have hb_q : (B_set.card : ℚ) ≤ 2 := by exact_mod_cast hB_le2
        have hbvb_pq : (B_set.card : ℚ) + (VB_set.card : ℚ) +
            ((F.darts.filter (IsWeirdFace G P)).card : ℚ) ≤ (F.len : ℚ) := by
          exact_mod_cast
            (by omega : B_set.card + VB_set.card + (F.darts.filter (IsWeirdFace G P)).card ≤ F.len)
        change (F.len : ℚ) * (1 / 3 : ℚ) +
          ((F.darts.filter (IsWeirdFace G P)).card : ℚ) * (1 / 6 : ℚ) +
          (B_set.card : ℚ) * (1 / 3 : ℚ) + (VB_set.card : ℚ) * (1 / 6 : ℚ) ≤
          ((F.len : ℚ) + 1) * (1 / 2 : ℚ); linarith
    have hsum_f := Finset.sum_le_sum hfan_half; rw [← Finset.sum_mul] at hsum_f; linarith

end VertexCharges

/-! ### 4. Final Face Charge Non-Negativity (`deg(f) = 3, 4, ≥ 5`) -/

section FaceCharges

variable {V : Type*} [Fintype V]

/-- **Case `deg(f) = 3`.** Every `3`-face receives at least `1` via rules `R1` and `R2` and sends
nothing, so `finalChargeF G P f ≥ 0`. -/
theorem finalChargeF_nonneg_of_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {f : FaceOrbit P} (hf : faceOrbitLen P f = 3)
    (hmin : ∀ u : V, 3 ≤ G.degree u)
    (hno3 : ∀ d : G.Dart, IsThreeFace P d → G.degree d.fst ≠ 3)
    (h466 : ∀ d : G.Dart, IsThreeFace P d → G.degree d.fst = 4 →
      6 ≤ G.degree (P.facePerm d).fst ∧ 6 ≤ G.degree (P.facePerm (P.facePerm d)).fst) :
    0 ≤ finalChargeF G P f := by
  classical
  rw [finalChargeF_eq G P f]
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f; rw [faceOrbitLen_mk] at hf
  have h3 : IsThreeFace P d := hf
  have hFV0 : ∑ u : V, transferFV G P (Quotient.mk _ d) u = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [transferFV_apply, faceOrbitLen_mk, hf]; simp
  let u₀ := d.fst; let u₁ := (P.facePerm d).fst; let u₂ := (P.facePerm (P.facePerm d)).fst
  obtain ⟨hne01, hne02, hne12, _⟩ := three_face_triangle P h3
  have h3_1 : IsThreeFace P (P.facePerm d) := by change faceLen P _ = 3; rwa [faceLen_facePerm]
  have h3_2 : IsThreeFace P (P.facePerm (P.facePerm d)) := by
    change faceLen P _ = 3; rwa [faceLen_facePerm, faceLen_facePerm]
  have hge4 : 4 ≤ G.degree u₀ ∧ 4 ≤ G.degree u₁ ∧ 4 ≤ G.degree u₂ :=
    ⟨by have := hmin u₀; have hn := hno3 d h3; change G.degree u₀ ≠ 3 at hn; omega,
     by have := hmin u₁; have hn := hno3 _ h3_1; change G.degree u₁ ≠ 3 at hn; omega,
     by have := hmin u₂; have hn := hno3 _ h3_2; change G.degree u₂ ≠ 3 at hn; omega⟩
  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({u₀, u₁, u₂} : Finset V))
    fun x _ _ ↦ transferVF_nonneg G P x (Quotient.mk _ d)
  have hsum3 : ∑ x ∈ ({u₀, u₁, u₂} : Finset V), transferVF G P x (Quotient.mk _ d) =
      transferVF G P u₀ (Quotient.mk _ d) + transferVF G P u₁ (Quotient.mk _ d) +
      transferVF G P u₂ (Quotient.mk _ d) := by
    have h0 : u₀ ∉ ({u₁, u₂} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
    rw [Finset.sum_insert h0, Finset.sum_pair hne12, add_assoc]
  have hterm : ∀ u : V, IncidentVF P u (Quotient.mk _ d) → transferVF G P u (Quotient.mk _ d) =
      (if 5 ≤ G.degree u then (1 / 3 : ℚ) else 0) +
      (if 6 ≤ G.degree u ∧ IsWeirdFace G P d then (1 / 6 : ℚ) else 0) := fun u hinc ↦ by
    rw [transferVF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hinc h),
      faceOrbitLen_mk, isWeirdFaceOrbit_mk, hf]; simp
  have h1_le : (1 : ℚ) ≤ ∑ x ∈ ({u₀, u₁, u₂} : Finset V), transferVF G P x (Quotient.mk _ d) := by
    rw [hsum3, hterm u₀ ⟨d, rfl, rfl⟩,
      hterm u₁ ⟨P.facePerm d, rfl, Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)⟩,
      hterm u₂ ⟨P.facePerm (P.facePerm d), rfl,
        Quotient.sound (Perm.SameCycle.symm ⟨2, by simp [sq]⟩)⟩]
    by_cases hall5 : 5 ≤ G.degree u₀ ∧ 5 ≤ G.degree u₁ ∧ 5 ≤ G.degree u₂
    · simp only [hall5.1, hall5.2.1, hall5.2.2, ↓reduceIte]; split_ifs <;> norm_num
    · rcases (by omega : G.degree u₀ = 4 ∨ G.degree u₁ = 4 ∨ G.degree u₂ = 4) with h40 | h41 | h42
      · obtain ⟨h61, h62⟩ := h466 d h3 h40
        have h61' : 6 ≤ G.degree u₁ := h61; have h62' : 6 ≤ G.degree u₂ := h62
        have hwd : IsWeirdFace G P d := ⟨h3, Or.inl ⟨h40, h61', h62'⟩⟩
        simp [h40, (by omega : 5 ≤ G.degree u₁), (by omega : 5 ≤ G.degree u₂), h61', h62', hwd]
        linarith
      · obtain ⟨h62, h60⟩ := h466 (P.facePerm d) h3_1 h41
        rw [facePerm_three_eq h3] at h60
        have h60' : 6 ≤ G.degree u₀ := h60; have h62' : 6 ≤ G.degree u₂ := h62
        have hwd : IsWeirdFace G P d := ⟨h3, Or.inr (Or.inl ⟨h60', h41, h62'⟩)⟩
        simp [h41, (by omega : 5 ≤ G.degree u₀), (by omega : 5 ≤ G.degree u₂), h60', h62', hwd]
        linarith
      · obtain ⟨h60, h61⟩ := h466 (P.facePerm (P.facePerm d)) h3_2 h42
        rw [facePerm_three_eq h3] at h60 h61
        have h60' : 6 ≤ G.degree u₀ := h60; have h61' : 6 ≤ G.degree u₁ := h61
        have hwd : IsWeirdFace G P d := ⟨h3, Or.inr (Or.inr ⟨h60', h61', h42⟩)⟩
        simp [h42, (by omega : 5 ≤ G.degree u₀), (by omega : 5 ≤ G.degree u₁), h60', h61', hwd]
        linarith
  have hinit : initChargeF P (Quotient.mk _ d) = -1 := by
    change (faceOrbitLen P (Quotient.mk _ d) : ℚ) - 4 = -1; rw [faceOrbitLen_mk, hf]; norm_num
  linarith

/-- **Case `deg(f) = 4`.** A `4`-face neither sends nor receives any charge, so
`finalChargeF G P f = 0 ≥ 0`. -/
theorem finalChargeF_nonneg_of_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {f : FaceOrbit P} (hf : faceOrbitLen P f = 4) :
    0 ≤ finalChargeF G P f := by
  classical
  rw [finalChargeF_eq G P f]
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f; rw [faceOrbitLen_mk] at hf
  have hVF0 : ∑ u : V, transferVF G P u (Quotient.mk _ d) = 0 := Finset.sum_eq_zero fun u _ ↦ by
    rw [transferVF_apply, faceOrbitLen_mk, isWeirdFaceOrbit_mk, hf]
    simp [show ¬ IsWeirdFace G P d from fun hw ↦ by have h3 : faceLen P d = 3 := hw.1; omega]
  have hFV0 : ∑ u : V, transferFV G P (Quotient.mk _ d) u = 0 := Finset.sum_eq_zero fun u _ ↦ by
    rw [transferFV_apply, faceOrbitLen_mk, hf]; simp
  have hinit : initChargeF P (Quotient.mk _ d) = 0 := by
    change (faceOrbitLen P (Quotient.mk _ d) : ℚ) - 4 = 0; rw [faceOrbitLen_mk, hf]; norm_num
  linarith

/-- **Case `deg(f) ≥ 5`.** Because no two `3`-vertices are adjacent, at most `⌊deg(f) / 2⌋` vertices
on `f` have degree `3`, bounding R3 loss by `(1/2) * ⌊deg(f) / 2⌋`. -/
theorem finalChargeF_nonneg_of_five_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {f : FaceOrbit P} (hf : 5 ≤ faceOrbitLen P f)
    (hadj3 : ∀ u v : V, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) :
    0 ≤ finalChargeF G P f := by
  classical
  rw [finalChargeF_eq G P f]
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f; rw [faceOrbitLen_mk] at hf
  let m := faceLen P d; have hm5 : 5 ≤ m := hf
  have hVF_nn : (0 : ℚ) ≤ ∑ u : V, transferVF G P u (Quotient.mk _ d) :=
    Finset.sum_nonneg fun u _ ↦ transferVF_nonneg G P u (Quotient.mk _ d)
  let cyc : Fin m → V := fun i ↦ ((P.facePerm ^ i.1) d).fst
  have hcyc_adj : ∀ i : Fin m, G.Adj (cyc i) (cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ by
      have hadj : G.Adj ((P.facePerm ^ i.1) d).fst (P.facePerm ((P.facePerm ^ i.1) d)).fst :=
        P.facePerm_snd _ ▸ (P.facePerm _).adj.symm
      have hfp_eq : P.facePerm ((P.facePerm ^ i.1) d) = (P.facePerm ^ ((i.1 + 1) % m)) d := by
        rw [← Perm.mul_apply, ← pow_succ']
        have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := i.1 + 1)
        rw [← faceLen_def] at hmod; simpa only [Perm.coe_pow] using hmod.symm
      simpa only [cyc, hfp_eq] using hadj
  have h2card := card_filter_cyclic_nonconsec_le_half (by omega : 2 ≤ m)
    (fun i : Fin m ↦ G.degree (cyc i) = 3) (fun i hi hi1 ↦ hadj3 _ _ (hcyc_adj i) hi hi1)
  let S3 := Finset.univ.filter (fun u : V ↦ IncidentVF P u (Quotient.mk _ d) ∧ G.degree u = 3)
  have hsub : S3 ⊆ (Finset.univ.filter (fun i : Fin m ↦ G.degree (cyc i) = 3)).image cyc := by
    intro u hu; obtain ⟨⟨d', hd'_fst, hd'_orb⟩, hu3⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hd'_orb).symm
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := n)
    rw [← faceLen_def] at hmod
    have hidx : cyc ⟨n % m, Nat.mod_lt _ (by omega)⟩ = ((P.facePerm ^ n) d).fst :=
      congrArg (fun x : G.Dart ↦ x.fst) (by simpa only [Perm.coe_pow] using hmod)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hidx, hd'_fst]; exact hu3⟩, hidx.trans hd'_fst⟩
  have hcard_u : 2 * S3.card ≤ m := by
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
  have hFV_eq : ∑ u : V, transferFV G P (Quotient.mk _ d) u = (S3.card : ℚ) * (1 / 2 : ℚ) := by
    have heq : ∀ u : V, transferFV G P (Quotient.mk _ d) u =
        if IncidentVF P u (Quotient.mk _ d) ∧ G.degree u = 3 then (1 / 2 : ℚ) else 0 := fun u ↦ by
      rw [transferFV_apply, faceOrbitLen_mk]
      exact if_congr ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hm5, h3⟩⟩ rfl rfl
    simp_rw [heq, sum_ite_const]; rfl
  have hinit : initChargeF P (Quotient.mk _ d) = (m : ℚ) - 4 := rfl
  by_cases hm5_eq : m = 5
  · have hq : (S3.card : ℚ) ≤ 2 := by exact_mod_cast (by omega : S3.card ≤ 2)
    rw [hm5_eq] at hinit; norm_num at hinit; linarith
  · have h2u_q : 2 * (S3.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcard_u
    have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 6 ≤ m)
    linarith

end FaceCharges

end Papers.arxiv_2105_11235
