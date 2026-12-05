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

public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2105_11235.Defs
public import Papers.arxiv_2105_11235.ForbiddenConfigs
public import Papers.arxiv_2105_11235.PlanarSurgery
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Formalization Notes: Counterexamples and Sharp Repairs (`arXiv:2105.11235v1`)

Provides compiling witnesses for the genuine discrepancies identified in `arXiv:2105.11235v1`:

1. **Zhu–Bu reduction (`main.tex:121`)**: `zhuBu_le_twenty_not_implies_three_mul_add_four` shows
   that `χ₂(G) ≤ 20` for `Δ ≤ 5` does not imply `χ₂(G) ≤ 3 * Δ + 4` when `Δ = 4` (`16 < 20`) or
   `Δ = 5` (`19 < 20`).
2. **Claim `noweirdface` (`forbidden_configurations.tex:107–112`)**: explicit `2`-connected planar
   triangulation `noweirdfaceGraph` on `Fin 34` satisfying all local Claims 1–7 where vertex `0`
   has degree `4 ≤ 7`, every face at `0` is a `3`-face, and every incident `3`-face is weird
   (`noweirdface_counterexample`).
3. **Claim `weirdouter` (`forbidden_configurations.tex:114–120`)**: explicit `2`-connected planar
   graph `weirdouterGraph` on `Fin 38` satisfying all local Claims 1–7 where vertex `0` has degree
   `4 ≤ 7` and has a `3`-face fan `[0, 2, 3], [0, 3, 4], [0, 4, 1]` whose middle `3`-face
   `[0, 3, 4]` is weird, falsifying both outer-face and outer-vertex conclusions
   (`weirdouter_counterexample`).
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_2105_11235

/-! ### 1. Erratum 1: Zhu–Bu Bound Does Not Yield `χ₂(G) ≤ 3Δ + 4` for `Δ ∈ {4, 5}` -/

section ZhuBuErratum

/-- For `Δ = 4` (`3 * 4 + 4 = 16 < 20`) and `Δ = 5` (`3 * 5 + 4 = 19 < 20`), the bound
`χ₂(G) ≤ 20` does not imply `χ₂(G) ≤ 3 * Δ + 4`. -/
theorem zhuBu_le_twenty_not_implies_three_mul_add_four :
    ¬ 20 ≤ 3 * 4 + 4 ∧ ¬ 20 ≤ 3 * 5 + 4 := by
  omega

/-- For every `Δ ≤ 5`, there exists `k ≤ 20` exceeding `3 * Δ + 4`. -/
theorem zhuBu_bound_not_implies_of_le_five {Δ : ℕ} (hΔ : Δ ≤ 5) :
    ∃ k : ℕ, k ≤ 20 ∧ ¬ k ≤ 3 * Δ + 4 :=
  ⟨20, le_rfl, by omega⟩

end ZhuBuErratum

/-! ### 2. Reusable Planar Rotation Constructor and Algebraic/Structural Helpers -/

section PlanarRotationHelpers

private lemma forall_fin_of_all {n : ℕ} (p : Fin n → Bool)
    (h : (List.finRange n).all p = true) : ∀ v : Fin n, p v = true :=
  fun v ↦ List.all_eq_true.mp h v (List.mem_finRange v)

private lemma forall_fin_decide {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (h : (List.finRange n).all (fun v ↦ decide (P v)) = true) : ∀ v : Fin n, P v := fun v ↦
  decide_eq_true_eq.mp (List.all_eq_true.mp h v (List.mem_finRange v))

private lemma forall_mem_decide {n : ℕ} (L : Fin n → List (Fin n))
    (P : Fin n → Fin n → Prop) [DecidableRel P]
    (h : (List.finRange n).all (fun u ↦ (L u).all (fun v ↦ decide (P u v))) = true) :
    ∀ u v : Fin n, v ∈ L u → P u v := fun u v hv ↦
  decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_finRange u)) v hv)

private def listNodupBool {α : Type*} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: t => !decide (a ∈ t) && listNodupBool t

private lemma nodup_of_listNodupBool {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, listNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_listNodupBool h.2⟩

/-- Simple graph on `Fin n` induced by symmetric, loopless cyclic neighbor lists `L`. -/
@[expose] def rotGraph {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v)
    (hirr : ∀ u : Fin n, u ∉ L u) : SimpleGraph (Fin n) where
  Adj u v := v ∈ L u
  symm := ⟨fun _ _ h ↦ hsym _ _ h⟩
  loopless := ⟨fun u h ↦ hirr u h⟩

theorem rotGraph_adj {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (u v : Fin n) : (rotGraph L hsym hirr).Adj u v ↔ v ∈ L u :=
  Iff.rfl

instance instDecidableRelRotGraphAdj {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u) :
    DecidableRel (rotGraph L hsym hirr).Adj :=
  fun u v ↦ decidable_of_iff' (v ∈ L u) (rotGraph_adj L hsym hirr u v)

private lemma neighborFinset_rotGraph {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u) (v : Fin n) :
    (rotGraph L hsym hirr).neighborFinset v = (L v).toFinset := by
  ext w
  simp [SimpleGraph.mem_neighborFinset, rotGraph_adj]

private lemma degree_rotGraph_eq_length {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (v : Fin n) :
    (rotGraph L hsym hirr).degree v = (L v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_rotGraph,
    List.toFinset_card_of_nodup (hnodup v)]

private def finSuccPerm (m : ℕ) : Perm (Fin m) where
  toFun i :=
    ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i)⟩
  invFun i :=
    ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i)⟩
  left_inv i := Fin.ext (by
    dsimp only
    have hi := i.2
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    by_cases h1 : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 + (m - 1) = i.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [show i.1 + 1 = m by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv i := Fin.ext (by
    dsimp only
    have hi := i.2
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add]
      have hlt : m - 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hm, Nat.mod_self]
    · have hlt : i.1 - 1 < m := by omega
      rw [show i.1 + (m - 1) = (i.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi])

private lemma finSuccPerm_pow {m : ℕ} (k : ℕ) (i : Fin m) :
    ((finSuccPerm m ^ k) i).1 = (i.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change (((finSuccPerm m ^ k) i).1 + 1) % m = (i.1 + (k + 1)) % m
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma finSuccPerm_sameCycle {m : ℕ} (i j : Fin m) : (finSuccPerm m).SameCycle i j := by
  refine ⟨((m + j.1 - i.1 : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [finSuccPerm_pow]
  have hi := i.2; have hj := j.2
  rw [show i.1 + (m + j.1 - i.1) = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private def dartEquivSigmaFin {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) :
    (rotGraph L hsym hirr).Dart ≃ Σ v : Fin n, Fin (L v).length where
  toFun d := ⟨d.fst, ⟨(L d.fst).idxOf d.snd, List.idxOf_lt_length_of_mem d.adj⟩⟩
  invFun p := ⟨(p.1, (L p.1)[p.2.1]), List.getElem_mem p.2.2⟩
  left_inv d := by
    apply Dart.ext
    apply Prod.ext
    · rfl
    · have hadj : d.snd ∈ L d.fst := d.adj
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hadj)
  right_inv p := by
    rcases p with ⟨v, ⟨i, hi⟩⟩
    ext
    · rfl
    · exact heq_of_eq (Fin.ext (List.Nodup.idxOf_getElem (hnodup v) i hi))

private lemma card_dart_rotGraph_eq_sum {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) :
    Fintype.card (rotGraph L hsym hirr).Dart = ∑ v : Fin n, (L v).length := by
  rw [Fintype.card_congr (dartEquivSigmaFin L hsym hirr hnodup), Fintype.card_sigma]
  simp

private def rotPermOfList {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) :
    Perm (rotGraph L hsym hirr).Dart :=
  (dartEquivSigmaFin L hsym hirr hnodup).symm.permCongr
    (Perm.sigmaCongrRight fun v ↦ finSuccPerm (L v).length)

private lemma fst_rotPermOfList {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (d : (rotGraph L hsym hirr).Dart) :
    (rotPermOfList L hsym hirr hnodup d).fst = d.fst :=
  rfl

private lemma fst_rotPermOfList_zpow {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (k : ℤ) (d : (rotGraph L hsym hirr).Dart) :
    ((rotPermOfList L hsym hirr hnodup ^ k) d).fst = d.fst := by
  let ρ := rotPermOfList L hsym hirr hnodup
  change ((ρ ^ k) d).fst = d.fst
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih (ρ d)]
    exact fst_rotPermOfList L hsym hirr hnodup d
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih (ρ⁻¹ d)]
    have h := fst_rotPermOfList L hsym hirr hnodup (ρ⁻¹ d)
    rw [Perm.inv_def, ρ.apply_symm_apply] at h
    exact h.symm

private lemma sameCycle_rotPermOfList {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) {d₁ d₂ : (rotGraph L hsym hirr).Dart}
    (hfst : d₁.fst = d₂.fst) : (rotPermOfList L hsym hirr hnodup).SameCycle d₁ d₂ := by
  let e := dartEquivSigmaFin L hsym hirr hnodup
  let σ : Perm (Σ v : Fin n, Fin (L v).length) :=
    Perm.sigmaCongrRight fun v ↦ finSuccPerm (L v).length
  have hσpow : ∀ (k : ℕ) (x : Σ v : Fin n, Fin (L v).length),
      (σ ^ k) x = ⟨x.1, (finSuccPerm (L x.1).length ^ k) x.2⟩ := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      rfl
  let i₁ : Fin (L d₁.fst).length := (e d₁).2
  let i₂ : Fin (L d₁.fst).length :=
    ⟨(L d₁.fst).idxOf d₂.snd, List.idxOf_lt_length_of_mem (hfst ▸ d₂.adj)⟩
  obtain ⟨m, hm⟩ := Perm.SameCycle.exists_nat_pow_eq (finSuccPerm_sameCycle i₁ i₂)
  refine ⟨(m : ℤ), ?_⟩
  rw [zpow_natCast]
  apply e.injective
  have hpow : (e.symm.permCongr σ) ^ m = e.symm.permCongr (σ ^ m) := by
    simpa only [Equiv.permCongrHom_coe] using (map_pow e.symm.permCongrHom σ m).symm
  change e ((e.symm.permCongr σ ^ m) d₁) = e d₂
  rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply, hσpow]
  refine Sigma.ext hfst ((Fin.heq_ext_iff (by dsimp only; rw [show (e d₁).fst = d₁.fst from rfl,
    show (e d₂).fst = d₂.fst from rfl, hfst])).mpr ?_)
  dsimp only
  change ((finSuccPerm (L d₁.fst).length ^ m) i₁).1 = (L d₂.fst).idxOf d₂.snd
  have hm' : ((finSuccPerm (L d₁.fst).length ^ m) i₁).1 = i₂.1 := congrArg Fin.val hm
  rw [hm']
  change (L d₁.fst).idxOf d₂.snd = (L d₂.fst).idxOf d₂.snd
  rw [hfst]

private lemma orbitCount_rotPermOfList {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (hne : ∀ u : Fin n, L u ≠ []) :
    orbitCount (rotPermOfList L hsym hirr hnodup) = n := by
  let ρ := rotPermOfList L hsym hirr hnodup
  have hsc : ∀ d₁ d₂, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
    ⟨fun ⟨k, hk⟩ ↦ by
      have hk' : (ρ ^ k) d₁ = d₂ := hk
      rw [← hk', fst_rotPermOfList_zpow],
    fun h ↦ sameCycle_rotPermOfList L hsym hirr hnodup h⟩
  have hadj : ∀ v : Fin n, ∃ w : Fin n, (rotGraph L hsym hirr).Adj v w := fun v ↦ by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil (L v) (hne v)
    exact ⟨w, hw⟩
  let qEquiv : Quotient (SameCycle.setoid ρ) ≃ Fin n :=
    { toFun := Quotient.lift (fun d ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
      invFun := fun v ↦ ⟦⟨(v, (hadj v).choose), (hadj v).choose_spec⟩⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  rw [orbitCount_def, Nat.card_congr qEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

private def nextNbr {n : ℕ} (L : Fin n → List (Fin n)) (v w : Fin n) : Fin n :=
  let l := L v
  l[(l.idxOf w + 1) % l.length]?.getD w

private def faceStep {n : ℕ} (L : Fin n → List (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  (nextNbr L p.1 p.2, p.1)

private lemma rotPermOfList_snd {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (d : (rotGraph L hsym hirr).Dart) :
    (rotPermOfList L hsym hirr hnodup d).snd = nextNbr L d.fst d.snd := by
  have hadj : d.snd ∈ L d.fst := d.adj
  have hpos : 0 < (L d.fst).length := List.length_pos_of_mem hadj
  have hmod : ((L d.fst).idxOf d.snd + 1) % (L d.fst).length < (L d.fst).length :=
    Nat.mod_lt _ hpos
  change (L d.fst)[((L d.fst).idxOf d.snd + 1) % (L d.fst).length] =
    (L d.fst)[((L d.fst).idxOf d.snd + 1) % (L d.fst).length]?.getD d.snd
  simp only [List.getElem?_eq_getElem hmod, Option.getD_some]

private lemma facePerm_rotPermOfList_toProd {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (d : (rotGraph L hsym hirr).Dart) :
    ((dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup) d).toProd =
      faceStep L d.toProd := by
  change ((rotPermOfList L hsym hirr hnodup d).snd,
    (rotPermOfList L hsym hirr hnodup d).fst) = (nextNbr L d.fst d.snd, d.fst)
  rw [rotPermOfList_snd, fst_rotPermOfList]

private lemma facePerm_rotPermOfList_pow_toProd {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (k : ℕ) (d : (rotGraph L hsym hirr).Dart) :
    (((dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup) ^ k) d).toProd =
      (faceStep L)^[k] d.toProd := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, facePerm_rotPermOfList_toProd, ih, Function.iterate_succ_apply']

private def isThreeStep {n : ℕ} (L : Fin n → List (Fin n)) (p : Fin n × Fin n) : Bool :=
  let p1 := faceStep L p
  let p2 := faceStep L p1
  let p3 := faceStep L p2
  decide (p3 = p) && !decide (p1 = p) && !decide (p2 = p)

private lemma minimalPeriod_three_of_isThreeStep {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) {d : (rotGraph L hsym hirr).Dart}
    (h : isThreeStep L d.toProd = true) :
    Function.minimalPeriod (dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup) d =
      3 := by
  set σ := dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup
  simp only [isThreeStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  rcases h with ⟨⟨h3, h1⟩, h2⟩
  have hper3 : Function.IsPeriodicPt σ 3 d := by
    apply Dart.ext
    rw [← Perm.coe_pow, facePerm_rotPermOfList_pow_toProd]
    exact h3
  set m := Function.minimalPeriod σ d
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have hm_le : m ≤ 3 := hper3.minimalPeriod_le (by decide)
  by_contra hne
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with hm1 | hm2
  · have hfix := Function.isPeriodicPt_minimalPeriod (⇑σ) d
    change σ^[m] d = d at hfix
    rw [hm1, Function.iterate_one] at hfix
    exact h1 ((facePerm_rotPermOfList_toProd L hsym hirr hnodup d).symm.trans
      (congrArg Dart.toProd hfix))
  · have hfix := Function.isPeriodicPt_minimalPeriod (⇑σ) d
    change σ^[m] d = d at hfix
    rw [hm2, ← Perm.coe_pow] at hfix
    have hp := congrArg Dart.toProd hfix
    rw [facePerm_rotPermOfList_pow_toProd] at hp
    exact h2 hp

private noncomputable def orbitPeriod {α : Type*} (σ : Perm α) :
    Quotient (SameCycle.setoid σ) → ℕ :=
  Quotient.lift (Function.minimalPeriod σ) fun _ _ h ↦ Equiv.Perm.SameCycle.minimalPeriod_eq h

private lemma sum_minimalPeriod_orbit_eq_card {α : Type*} [Fintype α]
    (σ : Perm α) [Fintype (Quotient (SameCycle.setoid σ))] :
    ∑ q : Quotient (SameCycle.setoid σ), orbitPeriod σ q = Fintype.card α := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid σ)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_univ] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change Function.minimalPeriod σ x =
    (Finset.univ.filter fun y : α ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧).card
  set m := Function.minimalPeriod σ x
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  have hinj : Function.Injective (fun i : Fin m ↦ (σ ^ i.1) x) := fun i j hij ↦
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 (by simpa [Perm.coe_pow] using hij))
  have heq : Finset.univ.filter (fun y : α ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧) =
      Finset.univ.image (fun i : Fin m ↦ (σ ^ i.1) x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Quotient.sound (Perm.SameCycle.symm ⟨i.1, by simp⟩)⟩
    obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hy).symm
    refine ⟨⟨k % m, Nat.mod_lt k hpos⟩, ?_⟩
    simp only [Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma orbitCount_mul_eq_card_of_minimalPeriod_eq {α : Type*} [Fintype α]
    (σ : Perm α) (k : ℕ) (hk : ∀ x : α, Function.minimalPeriod σ x = k) :
    orbitCount σ * k = Fintype.card α := by
  let _ : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hsum := sum_minimalPeriod_orbit_eq_card σ
  have heach : ∀ q : Quotient (SameCycle.setoid σ), orbitPeriod σ q = k :=
    fun q ↦ Quotient.inductionOn q fun x ↦ hk x
  simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rwa [orbitCount_def, Nat.card_eq_fintype_card]

private lemma orbitCount_of_one_four_and_three {α : Type*} [Fintype α]
    (σ : Perm α) (x₀ : α) (hx₀ : Function.minimalPeriod σ x₀ = 4)
    (hother : ∀ x : α, ¬ σ.SameCycle x x₀ → Function.minimalPeriod σ x = 3) :
    4 + (orbitCount σ - 1) * 3 = Fintype.card α := by
  classical
  let _ : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hsum := sum_minimalPeriod_orbit_eq_card σ
  let q₀ : Quotient (SameCycle.setoid σ) := Quotient.mk (SameCycle.setoid σ) x₀
  have hsplit := Finset.add_sum_erase Finset.univ (orbitPeriod σ) (Finset.mem_univ q₀)
  have hq₀ : orbitPeriod σ q₀ = 4 := hx₀
  have hrest : ∑ q ∈ Finset.univ.erase q₀, orbitPeriod σ q = (Finset.univ.erase q₀).card * 3 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hne : ¬ σ.SameCycle x x₀ := fun h ↦
      (Finset.mem_erase.mp hq).1 (Quotient.sound h)
    exact hother x hne
  rw [hq₀, hrest, Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← orbitCount_def] at hsplit
  omega

private def isFourStep {n : ℕ} (L : Fin n → List (Fin n)) (p : Fin n × Fin n) : Bool :=
  let p1 := faceStep L p
  let p2 := faceStep L p1
  let p3 := faceStep L p2
  let p4 := faceStep L p3
  decide (p4 = p) && !decide (p1 = p) && !decide (p2 = p) && !decide (p3 = p)

private lemma minimalPeriod_four_of_isFourStep {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) {d : (rotGraph L hsym hirr).Dart}
    (h : isFourStep L d.toProd = true) :
    Function.minimalPeriod (dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup) d =
      4 := by
  set σ := dartRev (rotGraph L hsym hirr) * rotPermOfList L hsym hirr hnodup
  simp only [isFourStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  rcases h with ⟨⟨⟨h4, h1⟩, h2⟩, h3⟩
  have hper4 : Function.IsPeriodicPt σ 4 d := by
    apply Dart.ext
    rw [← Perm.coe_pow, facePerm_rotPermOfList_pow_toProd]
    exact h4
  set m := Function.minimalPeriod σ d
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have hm_le : m ≤ 4 := hper4.minimalPeriod_le (by decide)
  by_contra hne
  have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm123 with hm1 | hm2 | hm3
  · have hfix := Function.isPeriodicPt_minimalPeriod (⇑σ) d
    change σ^[m] d = d at hfix
    rw [hm1, Function.iterate_one] at hfix
    exact h1 ((facePerm_rotPermOfList_toProd L hsym hirr hnodup d).symm.trans
      (congrArg Dart.toProd hfix))
  · have hfix := Function.isPeriodicPt_minimalPeriod (⇑σ) d
    change σ^[m] d = d at hfix
    rw [hm2, ← Perm.coe_pow] at hfix
    have hp := congrArg Dart.toProd hfix
    rw [facePerm_rotPermOfList_pow_toProd] at hp
    exact h2 hp
  · have hfix := Function.isPeriodicPt_minimalPeriod (⇑σ) d
    change σ^[m] d = d at hfix
    rw [hm3, ← Perm.coe_pow] at hfix
    have hp := congrArg Dart.toProd hfix
    rw [facePerm_rotPermOfList_pow_toProd] at hp
    exact h3 hp

private lemma rotPermOfList_toProd {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hnodup : ∀ u : Fin n, (L u).Nodup) (d : (rotGraph L hsym hirr).Dart) :
    (rotPermOfList L hsym hirr hnodup d).toProd = (d.fst, nextNbr L d.fst d.snd) :=
  Prod.ext (fst_rotPermOfList L hsym hirr hnodup d) (rotPermOfList_snd L hsym hirr hnodup d)

private lemma sum_fin_eq_list_map_sum {n : ℕ} (f : Fin n → ℕ) :
    ∑ v : Fin n, f v = ((List.finRange n).map f).sum := by
  have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext v; simp
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange n)]

private def listChainBool {n : ℕ} (L : Fin n → List (Fin n)) : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (b ∈ L a) && listChainBool L (b :: t)

private lemma chain_of_listChainBool {n : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u) :
    ∀ {l : List (Fin n)}, listChainBool L l = true → l.IsChain (rotGraph L hsym hirr).Adj
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: t, h => by
    simp only [listChainBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, chain_of_listChainBool L hsym hirr h.2⟩

private def wheelBranchOk {n : ℕ} (L : Fin n → List (Fin n))
    (inWheel : Fin n → Bool) (v : Fin n) (p : List (Fin n)) : Bool :=
  match p, p.getLast? with
  | a :: t, some z =>
    listChainBool L (a :: t) && decide (a ∈ L v) && inWheel z
  | _, _ => false

private def listDisjointBool {n : ℕ} (p₁ p₂ : List (Fin n)) : Bool :=
  p₁.all (fun x ↦ !decide (x ∈ p₂))

private lemma disjoint_of_listDisjointBool {n : ℕ} {p₁ p₂ : List (Fin n)}
    (h : listDisjointBool p₁ p₂ = true) : Disjoint p₁.toFinset p₂.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [List.mem_toFinset] at hx₁ hx₂
  have h1 := List.all_eq_true.mp h x hx₁
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
  exact h1 hx₂

/-- Structural `2`-vertex-connectivity criterion from a wheel `(w, c)` plus, for each non-wheel
vertex `v`, two internally disjoint short lists of vertices leading into the wheel. -/
private theorem isVertexConnected_two_of_wheel {n m : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (hm : 2 ≤ m)
    (w : Fin m → Fin n) (c : Fin n) (hw_inj : Function.Injective w)
    (hw_ne_c : ∀ j : Fin m, w j ≠ c)
    (hadj_c : ∀ j : Fin m, G.Adj (w j) c)
    (hadj_cyc : ∀ j : Fin m, G.Adj (w j) (w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (inWheel : Fin n → Bool)
    (hinWheel : ∀ v : Fin n, inWheel v = true → v = c ∨ ∃ j : Fin m, w j = v)
    (p₁ p₂ : Fin n → List (Fin n))
    (hpath : ∀ v : Fin n, inWheel v = false →
      (p₁ v).IsChain G.Adj ∧ (p₁ v ≠ []) ∧
      (∃ u, (p₁ v).head? = some u ∧ G.Adj v u) ∧
      (∃ z, (p₁ v).getLast? = some z ∧ inWheel z = true) ∧
      (p₂ v).IsChain G.Adj ∧ (p₂ v ≠ []) ∧
      (∃ u, (p₂ v).head? = some u ∧ G.Adj v u) ∧
      (∃ z, (p₂ v).getLast? = some z ∧ inWheel z = true) ∧
      Disjoint (p₁ v).toFinset (p₂ v).toFinset) :
    G.IsVertexConnected 2 := by
  have hm_pos : 0 < m := by omega
  have hwalk_of_chain : ∀ {u : Fin n} (l : List (Fin n)), l.IsChain G.Adj → l ≠ [] →
      ∀ (a : Fin n), l.head? = some a → G.Adj u a →
      ∀ (z : Fin n), l.getLast? = some z →
      ∃ p : G.Walk u z, ∀ y ∈ p.support, y = u ∨ y ∈ l := by
    intro u l hc hne a ha hua z hz
    induction l generalizing u a with
    | nil => exact (hne rfl).elim
    | cons x t ih =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      rcases ha with rfl
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hz
        rcases hz with rfl
        exact ⟨hua.toWalk, fun y hy ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hy
          rcases hy with rfl | rfl <;> simp⟩
      | cons x₂ t₂ =>
        have hxt : G.Adj x x₂ ∧ (x₂ :: t₂).IsChain G.Adj := by
          simpa using List.isChain_cons_cons.mp hc
        obtain ⟨q, hq⟩ := ih hxt.2 (List.cons_ne_nil x₂ t₂) x₂ rfl hxt.1 (by simpa using hz)
        refine ⟨Walk.cons hua q, fun y hy ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hyq
        · exact Or.inl rfl
        · rcases hq y hyq with rfl | hyt
          · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ hyt)
  have hcyc_walk : ∀ (j : ℕ) (hj : j < m), ∃ p : G.Walk (w ⟨j, hj⟩) (w ⟨0, hm_pos⟩),
      ∀ y ∈ p.support, y ≠ c := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Walk.nil, fun y hy ↦ by
        simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        exact hy ▸ hw_ne_c ⟨0, hm_pos⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨q, hq⟩ := ih (by omega)
      have hstep : G.Adj (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) := by
        have h := hadj_cyc ⟨k, by omega⟩
        have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
        simpa [hmod] using h
      refine ⟨Walk.cons hstep.symm q, fun y hy ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hyq
      · exact hw_ne_c ⟨k + 1, hk⟩
      · exact hq y hyq
  let target : Fin n → Fin n := fun x ↦
    if x = w ⟨0, hm_pos⟩ then w ⟨1, hm⟩ else w ⟨0, hm_pos⟩
  have htarget_ne : ∀ x : Fin n, target x ≠ x := fun x ↦ by
    dsimp only [target]
    split_ifs with h0
    · intro h; exact absurd (congrArg Fin.val (hw_inj (h.trans h0))) (by simp)
    · exact Ne.symm h0
  have hadj_c_target : ∀ x : Fin n, G.Adj c (target x) := fun x ↦ by
    dsimp only [target]
    split_ifs
    · exact (hadj_c ⟨1, hm⟩).symm
    · exact (hadj_c ⟨0, hm_pos⟩).symm
  have hwheel_reach : ∀ x v : Fin n, inWheel v = true → v ≠ x →
      ∃ p : G.Walk v (target x), x ∉ p.support := by
    intro x v hv hvx
    by_cases hxc : x = c
    · rcases hinWheel v hv with rfl | ⟨j, rfl⟩
      · exact (hvx hxc.symm).elim
      · have htc : target x = w ⟨0, hm_pos⟩ := by
          simp [target, hxc, (hw_ne_c ⟨0, hm_pos⟩).symm]
        rw [htc]
        obtain ⟨p, hp⟩ := hcyc_walk j.1 j.2
        exact ⟨p, fun hx_mem ↦ hp x hx_mem hxc⟩
    · rcases hinWheel v hv with rfl | ⟨j, rfl⟩
      · refine ⟨(hadj_c_target x).toWalk, fun hx ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with hxc' | hxt
        · exact hxc hxc'
        · exact htarget_ne x hxt.symm
      · refine ⟨Walk.cons (hadj_c j) (hadj_c_target x).toWalk, fun hx ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with hxw | hxc' | hxt
        · exact hvx hxw.symm
        · exact hxc hxc'
        · exact htarget_ne x hxt.symm
  have hreach_target : ∀ x v : Fin n, v ≠ x →
      ∃ p : G.Walk v (target x), x ∉ p.support := by
    intro x v hvx
    by_cases hwv : inWheel v = true
    · exact hwheel_reach x v hwv hvx
    · have hfalse : inWheel v = false := Bool.eq_false_iff.mpr hwv
      obtain ⟨hc1, hne1, ⟨u1, hu1, hvu1⟩, ⟨z1, hz1, hwz1⟩,
        hc2, hne2, ⟨u2, hu2, hvu2⟩, ⟨z2, hz2, hwz2⟩, hdisj⟩ := hpath v hfalse
      by_cases hx1 : x ∈ p₁ v
      · have hx2 : x ∉ p₂ v := fun hx2 ↦
          Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2)
        obtain ⟨q, hq⟩ := hwalk_of_chain (p₂ v) hc2 hne2 u2 hu2 hvu2 z2 hz2
        have hz2_ne : z2 ≠ x := fun hzx ↦ hx2 (hzx ▸ List.mem_of_getLast? hz2)
        obtain ⟨r, hr⟩ := hwheel_reach x z2 hwz2 hz2_ne
        refine ⟨q.append r, fun hx ↦ ?_⟩
        rcases (Walk.mem_support_append_iff q r).mp hx with hxq | hxr
        · exact (hq x hxq).elim (fun hxv ↦ hvx hxv.symm) (fun hxp2 ↦ hx2 hxp2)
        · exact hr hxr
      · obtain ⟨q, hq⟩ := hwalk_of_chain (p₁ v) hc1 hne1 u1 hu1 hvu1 z1 hz1
        have hz1_ne : z1 ≠ x := fun hzx ↦ hx1 (hzx ▸ List.mem_of_getLast? hz1)
        obtain ⟨r, hr⟩ := hwheel_reach x z1 hwz1 hz1_ne
        refine ⟨q.append r, fun hx ↦ ?_⟩
        rcases (Walk.mem_support_append_iff q r).mp hx with hxq | hxr
        · exact (hq x hxq).elim (fun hxv ↦ hvx hxv.symm) (fun hxp1 ↦ hx1 hxp1)
        · exact hr hxr
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hn,
    fun {s} hs ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
    have hbx : b ≠ x := fun h ↦ hb (h ▸ hx)
    obtain ⟨pa, hpa⟩ := hreach_target x a hax
    obtain ⟨pb, hpb⟩ := hreach_target x b hbx
    let p := pa.append pb.reverse
    have hp_supp : ∀ y ∈ p.support, y ∉ s := fun y hy hys ↦ by
      have hyx : y = x := hsub hys hx
      subst hyx
      rcases (Walk.mem_support_append_iff pa pb.reverse).mp hy with hya | hyb
      · exact hpa hya
      · rw [Walk.support_reverse, List.mem_reverse] at hyb
        exact hpb hyb
    exact ⟨p.induce sᶜ hp_supp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hcard_lt : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_le_two.trans_lt (by omega)
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨pa, _⟩ := hreach_target x a (Ne.symm hx.1)
    obtain ⟨pb, _⟩ := hreach_target x b (Ne.symm hx.2)
    exact ⟨(pa.append pb.reverse).induce (∅ : Set (Fin n))ᶜ (fun _ _ ↦ Set.notMem_empty _)⟩

private theorem isVertexConnected_two_of_wheel_bool {n m : ℕ} (L : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ L u → u ∈ L v) (hirr : ∀ u : Fin n, u ∉ L u)
    (hn : 3 ≤ n) (hm : 2 ≤ m)
    (w : Fin m → Fin n) (c : Fin n) (hw_inj : Function.Injective w)
    (hw_ne_c : ∀ j : Fin m, w j ≠ c)
    (hadj_c : ∀ j : Fin m, c ∈ L (w j))
    (hadj_cyc : ∀ j : Fin m, (w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ∈ L (w j))
    (inWheel : Fin n → Bool)
    (hinWheel : ∀ v : Fin n, inWheel v = true → v = c ∨ ∃ j : Fin m, w j = v)
    (p₁ p₂ : Fin n → List (Fin n))
    (hcheck : ∀ v : Fin n,
      (inWheel v || (wheelBranchOk L inWheel v (p₁ v) && wheelBranchOk L inWheel v (p₂ v) &&
        listDisjointBool (p₁ v) (p₂ v))) = true) :
    (rotGraph L hsym hirr).IsVertexConnected 2 := by
  refine isVertexConnected_two_of_wheel (rotGraph L hsym hirr) hn hm w c hw_inj hw_ne_c
    hadj_c hadj_cyc inWheel hinWheel p₁ p₂ fun v hv ↦ ?_
  have hcv := hcheck v
  rw [hv, Bool.false_or] at hcv
  simp only [Bool.and_eq_true] at hcv
  rcases hcv with ⟨⟨hb1, hb2⟩, hdisj⟩
  have hbr : ∀ p : List (Fin n), wheelBranchOk L inWheel v p = true →
      p.IsChain (rotGraph L hsym hirr).Adj ∧ p ≠ [] ∧
      (∃ u, p.head? = some u ∧ (rotGraph L hsym hirr).Adj v u) ∧
      (∃ z, p.getLast? = some z ∧ inWheel z = true) := fun p hp ↦ by
    cases p with
    | nil => simp [wheelBranchOk] at hp
    | cons a t =>
      cases hlast : (a :: t).getLast? with
      | none => exact absurd hlast (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil a t))
      | some z =>
        simp only [wheelBranchOk, hlast, Bool.and_eq_true, decide_eq_true_eq] at hp
        exact ⟨chain_of_listChainBool L hsym hirr hp.1.1, List.cons_ne_nil a t,
          ⟨a, rfl, hp.1.2⟩, ⟨z, rfl, hp.2⟩⟩
  obtain ⟨hc1, hne1, hu1, hz1⟩ := hbr (p₁ v) hb1
  obtain ⟨hc2, hne2, hu2, hz2⟩ := hbr (p₂ v) hb2
  exact ⟨hc1, hne1, hu1, hz1, hc2, hne2, hu2, hz2, disjoint_of_listDisjointBool hdisj⟩

private lemma claims_two_to_seven_of_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PlanarRotation G) (v₀ : V) (h4 : ∀ v : V, 4 ≤ G.degree v)
    (huniq : ∀ v : V, G.degree v = 4 → v = v₀)
    (hadj8 : ∀ w : V, G.Adj v₀ w → G.degree w = 8) :
    (∀ v : V, 3 ≤ G.degree v) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) ∧
      (∀ d : G.Dart, IsThreeFace P d → G.degree d.fst ≠ 3) ∧
      (∀ ⦃v : V⦄ {d₁ d₂ : G.Dart}, d₁.fst = v → d₂.fst = v →
        ¬ P.facePerm.SameCycle d₁ d₂ → IsFourFace P d₁ → IsFourFace P d₂ → G.degree v ≠ 3) ∧
      (∀ d : G.Dart, IsThreeFace P d → G.degree d.fst = 4 →
        6 ≤ G.degree (P.facePerm d).fst ∧ 6 ≤ G.degree (P.facePerm (P.facePerm d)).fst) ∧
      (∀ d : G.Dart, IsThreeFace P d → IsThreeFace P d.symm → G.degree d.fst = 4 →
        8 ≤ G.degree d.snd) := by
  have hne3 : ∀ v : V, G.degree v ≠ 3 := fun v h ↦ by have := h4 v; omega
  refine ⟨fun v ↦ by have := h4 v; omega, fun _ _ _ _ ↦ hne3 _, fun d _ ↦ hne3 d.fst,
    fun v _ _ _ _ _ _ _ ↦ hne3 v, fun d h3 hd4 ↦ ?_, fun d _ _ hd4 ↦ ?_⟩
  · have h0 : d.fst = v₀ := huniq d.fst hd4
    obtain ⟨_, _, _, hv₁, _, hv₂⟩ := three_face_triangle P h3
    rw [h0] at hv₁ hv₂
    have d1 := hadj8 _ hv₁
    have d2 := hadj8 _ hv₂
    omega
  · have h0 : d.fst = v₀ := huniq d.fst hd4
    have hadj : G.Adj v₀ d.snd := h0 ▸ d.adj
    have d8 := hadj8 d.snd hadj
    omega

end PlanarRotationHelpers

/-! ### 3. Erratum 2a: Counterexample to Claim `noweirdface` (`Fin 34`) -/

section NoWeirdFaceCounterexample

/-- Cyclic clockwise neighbor table for the `34`-vertex triangulation `noweirdfaceGraph`. -/
@[expose] def noweirdfaceTable : List (List (Fin 34)) :=
  [ [1, 2, 3, 4],
    [4, 5, 6, 7, 8, 9, 2, 0],
    [1, 9, 10, 11, 12, 13, 3, 0],
    [2, 13, 14, 15, 16, 17, 4, 0],
    [3, 17, 18, 19, 20, 5, 1, 0],
    [20, 21, 6, 1, 4],
    [5, 21, 22, 7, 1],
    [6, 22, 23, 8, 1],
    [7, 23, 24, 9, 1],
    [8, 24, 10, 2, 1],
    [9, 24, 25, 11, 2],
    [10, 25, 26, 12, 2],
    [11, 26, 27, 13, 2],
    [12, 27, 14, 3, 2],
    [13, 27, 28, 15, 3],
    [14, 28, 29, 16, 3],
    [15, 29, 30, 17, 3],
    [16, 30, 18, 4, 3],
    [17, 30, 31, 19, 4],
    [18, 31, 32, 20, 4],
    [19, 32, 21, 5, 4],
    [32, 33, 22, 6, 5, 20],
    [21, 33, 23, 7, 6],
    [22, 33, 24, 8, 7],
    [23, 33, 25, 10, 9, 8],
    [24, 33, 26, 11, 10],
    [25, 33, 27, 12, 11],
    [26, 33, 28, 14, 13, 12],
    [27, 33, 29, 15, 14],
    [28, 33, 30, 16, 15],
    [29, 33, 31, 18, 17, 16],
    [30, 33, 32, 19, 18],
    [31, 33, 21, 20, 19],
    [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21] ]

/-- Adjacency-list lookup function `Fin 34 → List (Fin 34)` for `noweirdfaceGraph`. -/
@[expose] def noweirdfaceList (v : Fin 34) : List (Fin 34) :=
  noweirdfaceTable[v.1]?.getD []

theorem noweirdfaceList_sym : ∀ u v : Fin 34, v ∈ noweirdfaceList u → u ∈ noweirdfaceList v :=
  forall_mem_decide noweirdfaceList (fun u v ↦ u ∈ noweirdfaceList v) (by decide)

theorem noweirdfaceList_irr : ∀ u : Fin 34, u ∉ noweirdfaceList u :=
  forall_fin_decide (fun u ↦ u ∉ noweirdfaceList u) (by decide)

private lemma noweirdfaceList_nodup : ∀ u : Fin 34, (noweirdfaceList u).Nodup := fun u ↦
  nodup_of_listNodupBool
    (forall_fin_of_all (fun x : Fin 34 ↦ listNodupBool (noweirdfaceList x)) (by decide) u)

private lemma noweirdfaceList_ne_nil : ∀ u : Fin 34, noweirdfaceList u ≠ [] :=
  forall_fin_decide (fun u ↦ noweirdfaceList u ≠ []) (by decide)

/-- Explicit `34`-vertex triangulation satisfying Claims 1–7 where vertex `0` has degree `4` and
all incident faces are weird `3`-faces. -/
@[expose] def noweirdfaceGraph : SimpleGraph (Fin 34) :=
  rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr

instance instDecidableRelNoweirdfaceGraphAdj : DecidableRel noweirdfaceGraph.Adj :=
  instDecidableRelRotGraphAdj noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr

private lemma noweirdfaceList_isThreeStep :
    ∀ u v : Fin 34, v ∈ noweirdfaceList u → isThreeStep noweirdfaceList (u, v) = true :=
  forall_mem_decide noweirdfaceList
    (fun u v ↦ isThreeStep noweirdfaceList (u, v) = true) (by decide)

private lemma noweirdface_dart_card : Fintype.card noweirdfaceGraph.Dart = 192 := by
  change Fintype.card (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr).Dart = 192
  rw [card_dart_rotGraph_eq_sum _ _ _ noweirdfaceList_nodup, sum_fin_eq_list_map_sum]
  decide

/-- Planar rotation system on `noweirdfaceGraph` in which all `64` faces have length `3`. -/
def noweirdfaceRot : PlanarRotation noweirdfaceGraph where
  rot := rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
    noweirdfaceList_nodup
  fst_rot := fst_rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
    noweirdfaceList_nodup
  sameCycle_of_fst_eq := fun _ _ h ↦
    sameCycle_rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
      noweirdfaceList_nodup h
  euler_eq_two := by
    change (orbitCount (rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup) : ℤ) +
        orbitCount (dartRev (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr)) +
        orbitCount (dartRev (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr) *
          rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
            noweirdfaceList_nodup) =
      (Nat.card (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr).Dart : ℤ) + 2
    have hV : orbitCount (rotPermOfList noweirdfaceList noweirdfaceList_sym
        noweirdfaceList_irr noweirdfaceList_nodup) = 34 :=
      orbitCount_rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup noweirdfaceList_ne_nil
    have hD : Nat.card (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr).Dart =
        192 := by
      rw [Nat.card_eq_fintype_card]
      exact noweirdface_dart_card
    have hE := (dartRev_isPerfectMatching
      (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr)).two_mul_orbitCount
    have hF : orbitCount (dartRev (rotGraph noweirdfaceList noweirdfaceList_sym
        noweirdfaceList_irr) * rotPermOfList noweirdfaceList noweirdfaceList_sym
        noweirdfaceList_irr noweirdfaceList_nodup) * 3 = 192 := by
      rw [← show Fintype.card (rotGraph noweirdfaceList noweirdfaceList_sym
          noweirdfaceList_irr).Dart = 192 from noweirdface_dart_card]
      exact orbitCount_mul_eq_card_of_minimalPeriod_eq _ 3 fun d ↦
        minimalPeriod_three_of_isThreeStep noweirdfaceList noweirdfaceList_sym
          noweirdfaceList_irr noweirdfaceList_nodup (noweirdfaceList_isThreeStep d.fst d.snd d.adj)
    omega

private lemma noweirdfaceRot_all_three :
    ∀ d : noweirdfaceGraph.Dart, IsThreeFace noweirdfaceRot d := fun d ↦
  minimalPeriod_three_of_isThreeStep noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
    noweirdfaceList_nodup (noweirdfaceList_isThreeStep d.fst d.snd d.adj)

private def noweirdfacePaths1 : List (List (Fin 34)) :=
  [ [1, 5, 21], [5, 21], [10, 25], [14, 28], [18, 31],
    [21], [21], [22], [23], [24], [24], [25], [26], [27], [27], [28],
    [29], [30], [30], [31], [32] ]

private def noweirdfacePaths2 : List (List (Fin 34)) :=
  [ [2, 10, 25], [6, 22], [11, 26], [15, 29], [19, 32],
    [6, 22], [22], [23], [24], [10, 25], [25], [26], [27], [14, 28], [28], [29],
    [30], [18, 31], [31], [32], [21] ]

/-- `noweirdfaceGraph` is `2`-vertex-connected. -/
theorem noweirdfaceGraph_isVertexConnected_two : noweirdfaceGraph.IsVertexConnected 2 := by
  let inWheel : Fin 34 → Bool := fun v ↦ decide (21 ≤ v.1)
  let w : Fin 12 → Fin 34 := fun j ↦ ⟨21 + j.1, by omega⟩
  let p₁ : Fin 34 → List (Fin 34) := fun v ↦ noweirdfacePaths1[v.1]?.getD []
  let p₂ : Fin 34 → List (Fin 34) := fun v ↦ noweirdfacePaths2[v.1]?.getD []
  refine isVertexConnected_two_of_wheel_bool noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
    (by omega) (by omega) w 33
    (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [w] at this; omega))
    (fun j ↦ Fin.ne_of_val_ne (by dsimp [w]; omega))
    (forall_fin_decide (fun j : Fin 12 ↦ (33 : Fin 34) ∈ noweirdfaceList (w j)) (by decide))
    (forall_fin_decide
      (fun j : Fin 12 ↦ (w ⟨(j.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩) ∈ noweirdfaceList (w j))
      (by decide))
    inWheel
    (fun v hv ↦ by
      simp only [inWheel, decide_eq_true_eq] at hv
      by_cases h33 : v.1 = 33
      · exact Or.inl (Fin.ext h33)
      · exact Or.inr ⟨⟨v.1 - 21, by omega⟩, Fin.ext (by dsimp [w]; omega)⟩)
    p₁ p₂
    (forall_fin_of_all (fun v : Fin 34 ↦ inWheel v ||
      (wheelBranchOk noweirdfaceList inWheel v (p₁ v) &&
        wheelBranchOk noweirdfaceList inWheel v (p₂ v) && listDisjointBool (p₁ v) (p₂ v)))
      (by decide))

/-- **Counterexample to Claim `noweirdface` (`forbidden_configurations.tex:107–112`).**
`noweirdfaceGraph` with rotation system `noweirdfaceRot` is Wagner-planar, `2`-vertex-connected,
and satisfies Claims 2–7 of Section 3.1, yet vertex `0` has degree `4 ≤ 7`, all faces incident to
`0` are `3`-faces, and `0` is incident to a weird `3`-face. -/
theorem noweirdface_counterexample :
    noweirdfaceGraph.IsWagnerPlanar ∧
      noweirdfaceGraph.IsVertexConnected 2 ∧
      (∀ v : Fin 34, 3 ≤ noweirdfaceGraph.degree v) ∧
      (∀ ⦃u v : Fin 34⦄, noweirdfaceGraph.Adj u v →
        noweirdfaceGraph.degree u = 3 → noweirdfaceGraph.degree v ≠ 3) ∧
      (∀ d : noweirdfaceGraph.Dart, IsThreeFace noweirdfaceRot d →
        noweirdfaceGraph.degree d.fst ≠ 3) ∧
      (∀ ⦃v : Fin 34⦄ {d₁ d₂ : noweirdfaceGraph.Dart}, d₁.fst = v → d₂.fst = v →
        ¬ noweirdfaceRot.facePerm.SameCycle d₁ d₂ →
        IsFourFace noweirdfaceRot d₁ → IsFourFace noweirdfaceRot d₂ →
        noweirdfaceGraph.degree v ≠ 3) ∧
      (∀ d : noweirdfaceGraph.Dart, IsThreeFace noweirdfaceRot d →
        noweirdfaceGraph.degree d.fst = 4 →
        6 ≤ noweirdfaceGraph.degree (noweirdfaceRot.facePerm d).fst ∧
          6 ≤ noweirdfaceGraph.degree (noweirdfaceRot.facePerm (noweirdfaceRot.facePerm d)).fst) ∧
      (∀ d : noweirdfaceGraph.Dart, IsThreeFace noweirdfaceRot d →
        IsThreeFace noweirdfaceRot d.symm → noweirdfaceGraph.degree d.fst = 4 →
        8 ≤ noweirdfaceGraph.degree d.snd) ∧
      (noweirdfaceGraph.degree 0 = 4 ∧ noweirdfaceGraph.degree 0 ≤ 7) ∧
      (∀ d : noweirdfaceGraph.Dart, d.fst = 0 → IsThreeFace noweirdfaceRot d) ∧
      ∃ d : noweirdfaceGraph.Dart, d.fst = 0 ∧ IsWeirdFace noweirdfaceGraph noweirdfaceRot d := by
  have h2 := noweirdfaceGraph_isVertexConnected_two
  have hconn : noweirdfaceGraph.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have hdeg : ∀ v : Fin 34, noweirdfaceGraph.degree v = (noweirdfaceList v).length :=
    degree_rotGraph_eq_length noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
      noweirdfaceList_nodup
  have h4 : ∀ v : Fin 34, 4 ≤ noweirdfaceGraph.degree v := fun v ↦ by
    rw [hdeg v]
    exact forall_fin_decide (fun x : Fin 34 ↦ 4 ≤ (noweirdfaceList x).length) (by decide) v
  have huniq : ∀ v : Fin 34, noweirdfaceGraph.degree v = 4 → v = 0 := fun v hv ↦ by
    rw [hdeg v] at hv
    exact forall_fin_decide (fun x : Fin 34 ↦ (noweirdfaceList x).length = 4 → x = 0)
      (by decide) v hv
  have hadj8 : ∀ w : Fin 34, noweirdfaceGraph.Adj 0 w → noweirdfaceGraph.degree w = 8 :=
    fun w hw ↦ by
      rw [hdeg w]
      have hw' : w ∈ noweirdfaceList 0 := hw
      have h := List.all_eq_true.mp (by decide :
        (noweirdfaceList 0).all (fun x ↦ decide ((noweirdfaceList x).length = 8)) = true) w hw'
      exact decide_eq_true_eq.mp h
  have hclaims := claims_two_to_seven_of_deg noweirdfaceRot (0 : Fin 34) h4 huniq hadj8
  have h0_deg : noweirdfaceGraph.degree 0 = 4 := by rw [hdeg 0]; decide
  have h1_deg : noweirdfaceGraph.degree 1 = 8 := by rw [hdeg 1]; decide
  have h2_deg : noweirdfaceGraph.degree 2 = 8 := by rw [hdeg 2]; decide
  let d₀ : (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr).Dart :=
    ⟨(0, 1), by decide⟩
  have hd₀_fp : (noweirdfaceRot.facePerm d₀).fst = 2 := by
    change ((dartRev (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr) *
      rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup) d₀).fst = 2
    have h := congrArg Prod.fst
      (facePerm_rotPermOfList_toProd noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup d₀)
    exact h.trans (by decide)
  have hd₀_fp2 : (noweirdfaceRot.facePerm (noweirdfaceRot.facePerm d₀)).fst = 1 := by
    change (((dartRev (rotGraph noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr) *
      rotPermOfList noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup) ^ 2) d₀).fst = 1
    have h := congrArg Prod.fst
      (facePerm_rotPermOfList_pow_toProd noweirdfaceList noweirdfaceList_sym noweirdfaceList_irr
        noweirdfaceList_nodup 2 d₀)
    exact h.trans (by decide)
  refine ⟨noweirdfaceRot.isWagnerPlanar hconn ⟨d₀⟩, h2, hclaims.1, hclaims.2.1, hclaims.2.2.1,
    hclaims.2.2.2.1, hclaims.2.2.2.2.1, hclaims.2.2.2.2.2, ⟨h0_deg, by omega⟩,
    fun d _ ↦ noweirdfaceRot_all_three d, ⟨d₀, rfl, noweirdfaceRot_all_three d₀, Or.inl ?_⟩⟩
  rw [hd₀_fp, hd₀_fp2, h0_deg, h1_deg, h2_deg]
  decide

end NoWeirdFaceCounterexample

/-! ### 4. Erratum 2b: Counterexample to Claim `weirdouter` (`Fin 38`) -/

section WeirdOuterCounterexample

/-- Cyclic clockwise neighbor table for the `38`-vertex planar graph `weirdouterGraph`. -/
@[expose] def weirdouterTable : List (List (Fin 38)) :=
  [ [1, 2, 3, 4],
    [4, 5, 6, 7, 8, 9, 10, 0],
    [0, 10, 11, 12, 13, 14, 15, 3],
    [2, 15, 16, 17, 18, 19, 4, 0],
    [3, 19, 20, 21, 22, 5, 1, 0],
    [22, 23, 6, 1, 4],
    [5, 23, 24, 7, 1],
    [6, 24, 25, 8, 1],
    [7, 25, 26, 9, 1],
    [8, 26, 27, 10, 1],
    [9, 27, 11, 2, 1],
    [10, 27, 28, 12, 2],
    [11, 28, 29, 13, 2],
    [12, 29, 30, 14, 2],
    [13, 30, 31, 15, 2],
    [14, 31, 16, 3, 2],
    [15, 31, 32, 17, 3],
    [16, 32, 33, 18, 3],
    [17, 33, 34, 19, 3],
    [18, 34, 20, 4, 3],
    [19, 34, 35, 21, 4],
    [20, 35, 36, 22, 4],
    [21, 36, 23, 5, 4],
    [36, 37, 24, 6, 5, 22],
    [23, 37, 25, 7, 6],
    [24, 37, 26, 8, 7],
    [25, 37, 27, 9, 8],
    [26, 37, 28, 11, 10, 9],
    [27, 37, 29, 12, 11],
    [28, 37, 30, 13, 12],
    [29, 37, 31, 14, 13],
    [30, 37, 32, 16, 15, 14],
    [31, 37, 33, 17, 16],
    [32, 37, 34, 18, 17],
    [33, 37, 35, 20, 19, 18],
    [34, 37, 36, 21, 20],
    [35, 37, 23, 22, 21],
    [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23] ]

/-- Adjacency-list lookup function `Fin 38 → List (Fin 38)` for `weirdouterGraph`. -/
@[expose] def weirdouterList (v : Fin 38) : List (Fin 38) :=
  weirdouterTable[v.1]?.getD []

theorem weirdouterList_sym : ∀ u v : Fin 38, v ∈ weirdouterList u → u ∈ weirdouterList v :=
  forall_mem_decide weirdouterList (fun u v ↦ u ∈ weirdouterList v) (by decide)

theorem weirdouterList_irr : ∀ u : Fin 38, u ∉ weirdouterList u :=
  forall_fin_decide (fun u ↦ u ∉ weirdouterList u) (by decide)

private lemma weirdouterList_nodup : ∀ u : Fin 38, (weirdouterList u).Nodup := fun u ↦
  nodup_of_listNodupBool
    (forall_fin_of_all (fun x : Fin 38 ↦ listNodupBool (weirdouterList x)) (by decide) u)

private lemma weirdouterList_ne_nil : ∀ u : Fin 38, weirdouterList u ≠ [] :=
  forall_fin_decide (fun u ↦ weirdouterList u ≠ []) (by decide)

/-- Explicit `38`-vertex planar graph satisfying Claims 1–7 where vertex `0` has degree `4` and has
a length-`3` fan `[0, 2, 3], [0, 3, 4], [0, 4, 1]` whose middle `3`-face `[0, 3, 4]` is weird. -/
@[expose] def weirdouterGraph : SimpleGraph (Fin 38) :=
  rotGraph weirdouterList weirdouterList_sym weirdouterList_irr

instance instDecidableRelWeirdouterGraphAdj : DecidableRel weirdouterGraph.Adj :=
  instDecidableRelRotGraphAdj weirdouterList weirdouterList_sym weirdouterList_irr

private lemma weirdouterList_step_check :
    ∀ u v : Fin 38, v ∈ weirdouterList u →
      isThreeStep weirdouterList (u, v) = true ∨
        ((u, v) = (0, 1) ∨ (u, v) = (2, 0) ∨ (u, v) = (10, 2) ∨ (u, v) = (1, 10)) :=
  forall_mem_decide weirdouterList (fun u v ↦
    isThreeStep weirdouterList (u, v) = true ∨
      ((u, v) = (0, 1) ∨ (u, v) = (2, 0) ∨ (u, v) = (10, 2) ∨ (u, v) = (1, 10))) (by decide)

private lemma weirdouter_dart_card : Fintype.card weirdouterGraph.Dart = 214 := by
  change Fintype.card (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr).Dart = 214
  rw [card_dart_rotGraph_eq_sum _ _ _ weirdouterList_nodup, sum_fin_eq_list_map_sum]
  decide

private lemma weirdouter_face_orbitCount_aux :
    let σ := dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr) *
      rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr weirdouterList_nodup
    4 + (orbitCount σ - 1) * 3 = 214 := by
  set σ := dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr) *
    rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr weirdouterList_nodup
  let d01 : (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr).Dart :=
    ⟨(0, 1), by decide⟩
  have hper4 : Function.minimalPeriod σ d01 = 4 :=
    minimalPeriod_four_of_isFourStep weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup (by decide)
  have hstep1 : σ d01 = ⟨(2, 0), by decide⟩ := Dart.ext _ _ (by
    rw [facePerm_rotPermOfList_toProd]; decide)
  have hstep2 : (σ ^ 2) d01 = ⟨(10, 2), by decide⟩ := Dart.ext _ _ (by
    rw [facePerm_rotPermOfList_pow_toProd]; decide)
  have hstep3 : (σ ^ 3) d01 = ⟨(1, 10), by decide⟩ := Dart.ext _ _ (by
    rw [facePerm_rotPermOfList_pow_toProd]; decide)
  have hother : ∀ d : (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr).Dart,
      ¬ σ.SameCycle d d01 → Function.minimalPeriod σ d = 3 := fun d hnc ↦ by
    rcases weirdouterList_step_check d.fst d.snd d.adj with h3 | h4
    · exact minimalPeriod_three_of_isThreeStep weirdouterList weirdouterList_sym
        weirdouterList_irr weirdouterList_nodup h3
    · exfalso
      apply hnc
      rcases h4 with h | h | h | h
      · have hd : d = d01 := Dart.ext _ _ h
        exact hd ▸ Perm.SameCycle.refl _ _
      · have hd : d = σ d01 := Dart.ext _ _ (h.trans (congrArg Dart.toProd hstep1).symm)
        exact hd ▸ Perm.SameCycle.symm ⟨(1 : ℤ), by simp⟩
      · have hd : d = (σ ^ 2) d01 := Dart.ext _ _ (h.trans (congrArg Dart.toProd hstep2).symm)
        exact hd ▸ Perm.SameCycle.symm ⟨(2 : ℤ), by simp⟩
      · have hd : d = (σ ^ 3) d01 := Dart.ext _ _ (h.trans (congrArg Dart.toProd hstep3).symm)
        exact hd ▸ Perm.SameCycle.symm ⟨(3 : ℤ), by simp⟩
  rw [← show Fintype.card (rotGraph weirdouterList weirdouterList_sym
      weirdouterList_irr).Dart = 214 from weirdouter_dart_card]
  exact orbitCount_of_one_four_and_three σ d01 hper4 hother

/-- Planar rotation system on `weirdouterGraph` with one `4`-face `[0, 2, 10, 1]` and `70`
`3`-faces. -/
def weirdouterRot : PlanarRotation weirdouterGraph where
  rot := rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
    weirdouterList_nodup
  fst_rot := fst_rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
    weirdouterList_nodup
  sameCycle_of_fst_eq := fun _ _ h ↦
    sameCycle_rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup h
  euler_eq_two := by
    change (orbitCount (rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup) : ℤ) +
        orbitCount (dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr)) +
        orbitCount (dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr) *
          rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
            weirdouterList_nodup) =
      (Nat.card (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr).Dart : ℤ) + 2
    have hV : orbitCount (rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup) = 38 :=
      orbitCount_rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup weirdouterList_ne_nil
    have hD : Nat.card (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr).Dart =
        214 := by
      rw [Nat.card_eq_fintype_card]
      exact weirdouter_dart_card
    have hE := (dartRev_isPerfectMatching
      (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr)).two_mul_orbitCount
    have hF := weirdouter_face_orbitCount_aux
    omega

private def weirdouterPaths1 : List (List (Fin 38)) :=
  [ [1, 5, 23], [5, 23], [11, 28], [15, 31], [19, 34],
    [23], [23], [24], [25], [26], [27], [27], [28], [29], [30], [31],
    [31], [32], [33], [34], [34], [35], [36] ]

private def weirdouterPaths2 : List (List (Fin 38)) :=
  [ [2, 11, 28], [6, 24], [12, 29], [16, 32], [20, 35],
    [6, 24], [24], [25], [26], [27], [11, 28], [28], [29], [30], [31], [16, 32],
    [32], [33], [34], [20, 35], [35], [36], [23] ]

/-- `weirdouterGraph` is `2`-vertex-connected. -/
theorem weirdouterGraph_isVertexConnected_two : weirdouterGraph.IsVertexConnected 2 := by
  let inWheel : Fin 38 → Bool := fun v ↦ decide (23 ≤ v.1)
  let w : Fin 14 → Fin 38 := fun j ↦ ⟨23 + j.1, by omega⟩
  let p₁ : Fin 38 → List (Fin 38) := fun v ↦ weirdouterPaths1[v.1]?.getD []
  let p₂ : Fin 38 → List (Fin 38) := fun v ↦ weirdouterPaths2[v.1]?.getD []
  refine isVertexConnected_two_of_wheel_bool weirdouterList weirdouterList_sym weirdouterList_irr
    (by omega) (by omega) w 37
    (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [w] at this; omega))
    (fun j ↦ Fin.ne_of_val_ne (by dsimp [w]; omega))
    (forall_fin_decide (fun j : Fin 14 ↦ (37 : Fin 38) ∈ weirdouterList (w j)) (by decide))
    (forall_fin_decide
      (fun j : Fin 14 ↦ (w ⟨(j.1 + 1) % 14, Nat.mod_lt _ (by omega)⟩) ∈ weirdouterList (w j))
      (by decide))
    inWheel
    (fun v hv ↦ by
      simp only [inWheel, decide_eq_true_eq] at hv
      by_cases h37 : v.1 = 37
      · exact Or.inl (Fin.ext h37)
      · exact Or.inr ⟨⟨v.1 - 23, by omega⟩, Fin.ext (by dsimp [w]; omega)⟩)
    p₁ p₂
    (forall_fin_of_all (fun v : Fin 38 ↦ inWheel v ||
      (wheelBranchOk weirdouterList inWheel v (p₁ v) &&
        wheelBranchOk weirdouterList inWheel v (p₂ v) && listDisjointBool (p₁ v) (p₂ v)))
      (by decide))

/-- **Counterexample to Claim `weirdouter` (`forbidden_configurations.tex:114–120`).**
`weirdouterGraph` with rotation system `weirdouterRot` is Wagner-planar, `2`-vertex-connected, and
satisfies Claims 2–7 of Section 3.1, yet vertex `0` has degree `4 ≤ 7` and has a fan `f` of length
`3` containing the middle weird `3`-face dart `d = (0, 3)`, which is not an outer face dart of `f`,
and whose `4`-vertex `0` is not an outer vertex of `f`. -/
theorem weirdouter_counterexample :
    weirdouterGraph.IsWagnerPlanar ∧
      weirdouterGraph.IsVertexConnected 2 ∧
      (∀ v : Fin 38, 3 ≤ weirdouterGraph.degree v) ∧
      (∀ ⦃u v : Fin 38⦄, weirdouterGraph.Adj u v →
        weirdouterGraph.degree u = 3 → weirdouterGraph.degree v ≠ 3) ∧
      (∀ d : weirdouterGraph.Dart, IsThreeFace weirdouterRot d →
        weirdouterGraph.degree d.fst ≠ 3) ∧
      (∀ ⦃v : Fin 38⦄ {d₁ d₂ : weirdouterGraph.Dart}, d₁.fst = v → d₂.fst = v →
        ¬ weirdouterRot.facePerm.SameCycle d₁ d₂ →
        IsFourFace weirdouterRot d₁ → IsFourFace weirdouterRot d₂ →
        weirdouterGraph.degree v ≠ 3) ∧
      (∀ d : weirdouterGraph.Dart, IsThreeFace weirdouterRot d →
        weirdouterGraph.degree d.fst = 4 →
        6 ≤ weirdouterGraph.degree (weirdouterRot.facePerm d).fst ∧
          6 ≤ weirdouterGraph.degree (weirdouterRot.facePerm (weirdouterRot.facePerm d)).fst) ∧
      (∀ d : weirdouterGraph.Dart, IsThreeFace weirdouterRot d →
        IsThreeFace weirdouterRot d.symm → weirdouterGraph.degree d.fst = 4 →
        8 ≤ weirdouterGraph.degree d.snd) ∧
      (weirdouterGraph.degree 0 = 4 ∧ weirdouterGraph.degree 0 ≤ 7) ∧
      ∃ f ∈ fans weirdouterRot 0, ∃ d ∈ f.darts,
        IsWeirdFace weirdouterGraph weirdouterRot d ∧
          d ∉ ({f.start, (weirdouterRot.rot ^ (f.len - 1)) f.start} :
            Finset weirdouterGraph.Dart) ∧
          ∃ u : Fin 38,
            (u = d.fst ∨ u = (weirdouterRot.facePerm d).fst ∨
              u = (weirdouterRot.facePerm (weirdouterRot.facePerm d)).fst) ∧
            weirdouterGraph.degree u = 4 ∧
            u ∉ ({f.start.snd, ((weirdouterRot.rot ^ f.len) f.start).snd} : Finset (Fin 38)) := by
  have h2 := weirdouterGraph_isVertexConnected_two
  have hconn : weirdouterGraph.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have hdeg : ∀ v : Fin 38, weirdouterGraph.degree v = (weirdouterList v).length :=
    degree_rotGraph_eq_length weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup
  have h4 : ∀ v : Fin 38, 4 ≤ weirdouterGraph.degree v := fun v ↦ by
    rw [hdeg v]
    exact forall_fin_decide (fun x : Fin 38 ↦ 4 ≤ (weirdouterList x).length) (by decide) v
  have huniq : ∀ v : Fin 38, weirdouterGraph.degree v = 4 → v = 0 := fun v hv ↦ by
    rw [hdeg v] at hv
    exact forall_fin_decide (fun x : Fin 38 ↦ (weirdouterList x).length = 4 → x = 0)
      (by decide) v hv
  have hadj8 : ∀ w : Fin 38, weirdouterGraph.Adj 0 w → weirdouterGraph.degree w = 8 :=
    fun w hw ↦ by
      rw [hdeg w]
      have hw' : w ∈ weirdouterList 0 := hw
      have h := List.all_eq_true.mp (by decide :
        (weirdouterList 0).all (fun x ↦ decide ((weirdouterList x).length = 8)) = true) w hw'
      exact decide_eq_true_eq.mp h
  have hclaims := claims_two_to_seven_of_deg weirdouterRot (0 : Fin 38) h4 huniq hadj8
  have h0_deg : weirdouterGraph.degree 0 = 4 := by rw [hdeg 0]; decide
  have h3_deg : weirdouterGraph.degree 3 = 8 := by rw [hdeg 3]; decide
  have h4_deg : weirdouterGraph.degree 4 = 8 := by rw [hdeg 4]; decide
  let d01 : weirdouterGraph.Dart := ⟨(0, 1), by decide⟩
  let d02 : weirdouterGraph.Dart := ⟨(0, 2), by decide⟩
  let d03 : weirdouterGraph.Dart := ⟨(0, 3), by decide⟩
  let d04 : weirdouterGraph.Dart := ⟨(0, 4), by decide⟩
  have hrot01 : weirdouterRot.rot d01 = d02 := Dart.ext _ _ (by
    have h := rotPermOfList_toProd weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup ⟨(0, 1), by decide⟩
    exact h.trans (by decide))
  have hrot02 : weirdouterRot.rot d02 = d03 := Dart.ext _ _ (by
    have h := rotPermOfList_toProd weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup ⟨(0, 2), by decide⟩
    exact h.trans (by decide))
  have hrot03 : weirdouterRot.rot d03 = d04 := Dart.ext _ _ (by
    have h := rotPermOfList_toProd weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup ⟨(0, 3), by decide⟩
    exact h.trans (by decide))
  have hrot04 : weirdouterRot.rot d04 = d01 := Dart.ext _ _ (by
    have h := rotPermOfList_toProd weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup ⟨(0, 4), by decide⟩
    exact h.trans (by decide))
  have hrot2 : (weirdouterRot.rot ^ 2) d02 = d04 := by
    rw [pow_two, Perm.mul_apply, hrot02, hrot03]
  have hrot3 : (weirdouterRot.rot ^ 3) d02 = d01 := by
    rw [pow_succ', Perm.mul_apply, hrot2, hrot04]
  have hrotinv : weirdouterRot.rot⁻¹ d02 = d01 := by
    apply weirdouterRot.rot.injective
    rw [Perm.inv_def, weirdouterRot.rot.apply_symm_apply, hrot01]
  have hd01_not3 : ¬ IsThreeFace weirdouterRot d01 := by
    have h4 : faceLen weirdouterRot d01 = 4 := by
      change Function.minimalPeriod (dartRev (rotGraph weirdouterList weirdouterList_sym
        weirdouterList_irr) * rotPermOfList weirdouterList weirdouterList_sym
        weirdouterList_irr weirdouterList_nodup) d01 = 4
      exact minimalPeriod_four_of_isFourStep weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup (by decide)
    change faceLen weirdouterRot d01 = 3 → False
    omega
  have hd02_3 : IsThreeFace weirdouterRot d02 := by
    change Function.minimalPeriod (dartRev (rotGraph weirdouterList weirdouterList_sym
      weirdouterList_irr) * rotPermOfList weirdouterList weirdouterList_sym
      weirdouterList_irr weirdouterList_nodup) d02 = 3
    exact minimalPeriod_three_of_isThreeStep weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup (by decide)
  have hd03_3 : IsThreeFace weirdouterRot d03 := by
    change Function.minimalPeriod (dartRev (rotGraph weirdouterList weirdouterList_sym
      weirdouterList_irr) * rotPermOfList weirdouterList weirdouterList_sym
      weirdouterList_irr weirdouterList_nodup) d03 = 3
    exact minimalPeriod_three_of_isThreeStep weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup (by decide)
  have hd04_3 : IsThreeFace weirdouterRot d04 := by
    change Function.minimalPeriod (dartRev (rotGraph weirdouterList weirdouterList_sym
      weirdouterList_irr) * rotPermOfList weirdouterList weirdouterList_sym
      weirdouterList_irr weirdouterList_nodup) d04 = 3
    exact minimalPeriod_three_of_isThreeStep weirdouterList weirdouterList_sym weirdouterList_irr
      weirdouterList_nodup (by decide)
  let f : Fan weirdouterRot 0 :=
    { start := d02
      len := 3
      start_fst := rfl
      len_pos := by decide
      isThreeFace_rot_pow := fun k hk ↦ by
        interval_cases k
        · simp only [pow_zero, Perm.one_apply]; exact hd02_3
        · simpa [hrot02] using hd03_3
        · simpa [hrot2] using hd04_3
      not_isThreeFace_rot_inv := by simpa [hrotinv] using hd01_not3
      not_isThreeFace_rot_pow_len := by simpa [hrot3] using hd01_not3 }
  have hd03_fp : (weirdouterRot.facePerm d03).fst = 4 := by
    change ((dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr) *
      rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup) d03).fst = 4
    have h := congrArg Prod.fst
      (facePerm_rotPermOfList_toProd weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup d03)
    exact h.trans (by decide)
  have hd03_fp2 : (weirdouterRot.facePerm (weirdouterRot.facePerm d03)).fst = 3 := by
    change (((dartRev (rotGraph weirdouterList weirdouterList_sym weirdouterList_irr) *
      rotPermOfList weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup) ^ 2) d03).fst = 3
    have h := congrArg Prod.fst
      (facePerm_rotPermOfList_pow_toProd weirdouterList weirdouterList_sym weirdouterList_irr
        weirdouterList_nodup 2 d03)
    exact h.trans (by decide)
  have hd03_weird : IsWeirdFace weirdouterGraph weirdouterRot d03 := by
    refine ⟨hd03_3, Or.inl ?_⟩
    rw [hd03_fp, hd03_fp2, h0_deg, h4_deg, h3_deg]
    decide
  refine ⟨weirdouterRot.isWagnerPlanar hconn ⟨d01⟩, h2, hclaims.1, hclaims.2.1, hclaims.2.2.1,
    hclaims.2.2.2.1, hclaims.2.2.2.2.1, hclaims.2.2.2.2.2, ⟨h0_deg, by omega⟩,
    f, mem_fans weirdouterRot 0 f, d03,
    (f.mem_darts d03).mpr ⟨1, by simp [f], by simpa using hrot02⟩, hd03_weird, ?_, 0, Or.inl rfl,
    h0_deg, ?_⟩
  · simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg Dart.toProd h) (by decide),
      fun h ↦ absurd (congrArg Dart.toProd (h.trans hrot2)) (by decide)⟩
  · simp only [f, hrot3, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by decide, by decide⟩

end WeirdOuterCounterexample

/-! ### 5. Sharp Repaired Statements -/

section SharpRepairs

/-- Sharp repaired form of Claim `noweirdface` (`ForbiddenConfigs.lean`): requiring
`5 ≤ G.degree v` (or `G.degree v ≠ 4`) rules out weird `3`-faces around `v`. -/
theorem repaired_noweirdface_of_five_le {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv5 : 5 ≤ G.degree v) (hv : G.degree v ≤ 7)
    (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d) {d : G.Dart} (hd : d.fst = v) :
    ¬ IsWeirdFace G P d :=
  hG.no_weird_face_of_all_three_faces (by omega) hv hall hd

/-- Sharp repaired form of Claim `weirdouter` (`ForbiddenConfigs.lean`): requiring
`5 ≤ G.degree v` (or `G.degree v ≠ 4`) forces every weird `3`-face in a fan at `v` to be an outer
face and every `4`-vertex on its boundary to be an outer vertex. -/
theorem repaired_weirdouter_of_five_le {Δ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv5 : 5 ≤ G.degree v) (hv : G.degree v ≤ 7)
    {f : Fan P v} {d : G.Dart} (hd : d ∈ f.darts) (hw : IsWeirdFace G P d) :
    d ∈ ({f.start, (P.rot ^ (f.len - 1)) f.start} : Finset G.Dart) ∧
      ∀ u : V, (u = d.fst ∨ u = (P.facePerm d).fst ∨ u = (P.facePerm (P.facePerm d)).fst) →
        G.degree u = 4 → u ∈ ({f.start.snd, ((P.rot ^ f.len) f.start).snd} : Finset V) :=
  hG.weird_face_outer_of_fan (by omega) hv hd hw

end SharpRepairs

end Papers.arxiv_2105_11235
