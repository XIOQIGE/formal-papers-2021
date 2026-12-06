module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import Papers.arxiv_2110_02555.Defs
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_02555.PolyTimeOps
public import Papers.arxiv_2110_02555.SubcubicVertexCover

/-!
# Inapproximability and Parameterized Complexity of FC-SRI (Section 4.1, Theorems 6–8)

Formalization of Section 4.1 of `arXiv:2110.02555`:

* **Claims 7 & 8** (`main.tex:760-811`): $6n$-agent reduction `indepToFCSRI` from `IndependentSet`
  to `FC-SRI` preserving the maximum number of first choices identically
  (`maxFirstChoices (indepToFCSRI G) = G.indepNum`).
* **Theorem 6** (`main.tex:813-824`): `GapFCSRI s` is NP-hard for every `0 < s < 1`, and unless
  `P = NP`, `FC-SRI` admits no polynomial-time constant-factor approximation algorithm.
* **Theorem 7** (`main.tex:828-835`): `FCDecSRI` is `W[1]`-hard parameterized by the target number
  of first choices `k`.
* **Theorem 8** (`main.tex:838-846`): `FCDecSRI ∈ XP` parameterized by `k`, via exhaustive search
  over `k`-subsets of agents calling the polynomial-time forced-edge solver `solveForcedEdges`
  (`Nat.choose n k * n ^ 2 ≤ n ^ (k + 2)`).

## Main definitions

* `indepToFCSRI`, `indepMatchingOfSet`, `maxFirstChoices`, `GapFCSRI`, `fcForcedSearch`.

## Main results

* `claim7_indep_forward`, `claim8_indep_backward`, `maxFirstChoices_indepToFCSRI`.
* `GapFCSRI_npHard`, `GapFCSRI_notMem_PromiseP`, `no_polyTime_constApprox_FCSRI`.
* `FCDecSRI_wHard`.
* `FCDecSRI_mem_XP`, `fcForcedSearch_calls_bound`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM SRIInstance

private theorem poly_congr_ip {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### The `6 n`-agent reduction from `IndependentSet` (`main.tex:684-757`) -/

/-- Preference list for agent `6 * i + r` (`0 ≤ r < 6`: `v_i, w_i, x_i, y_i, a_i, b_i`) in the
Section 4.1 reduction `indepToFCSRI G` (`main.tex:751-757`). -/
@[expose] def indepRow (G : Cslib.Complexity.Graph) (i r : ℕ) : List ℕ :=
  let b := 6 * i
  match r with
  | 0 => [b + 4, b + 1] ++ (nbrsIdx G i).map (fun j => 6 * j) ++ [b + 3]
  | 1 => [b + 2, b + 0, b + 4, b + 5]
  | 2 => [b + 4, b + 3, b + 1]
  | 3 => [b + 4, b + 0, b + 2]
  | 4 => [b + 1, b + 5, b + 0, b + 2, b + 3]
  | 5 => [b + 1, b + 4]
  | _ => []

/-- The `6 n`-agent SRI instance associated to a graph `G` (`main.tex:684-757`). -/
@[expose] def indepToFCSRI (G : Cslib.Complexity.Graph) : SRIInstance :=
  ⟨(List.range G.distinctVertices.length).flatMap fun i =>
    (List.range 6).map fun r => indepRow G i r⟩

/-- Partner block for vertex `i` (base `b = 6 * i`) under membership `inS` in an independent set
`S`: if `inS = true`, `{v_i, y_i}, {w_i, x_i}, {a_i, b_i}` (1 first choice); if `inS = false`,
`{v_i, w_i}, {x_i, y_i}, {a_i, b_i}` (0 first choices). -/
@[expose] def indepBlockPartner (b : ℕ) (inS : Bool) : List (Option ℕ) :=
  if inS then
    [some (b + 3), some (b + 2), some (b + 1), some (b + 0), some (b + 5), some (b + 4)]
  else
    [some (b + 1), some (b + 0), some (b + 3), some (b + 2), some (b + 5), some (b + 4)]

/-- Matching of `indepToFCSRI G` induced by a vertex subset `S`. -/
@[expose] def indepMatchingOfSet (G : Cslib.Complexity.Graph) (S : Finset ℕ) : SRIMatching :=
  ⟨(List.range G.distinctVertices.length).flatMap fun i =>
    indepBlockPartner (6 * i) (decide (G.distinctVertices.getD i 0 ∈ S))⟩

private theorem length_flatMap_range_6 {α : Type} (m : ℕ) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = 6) : ((List.range m).flatMap f).length = 6 * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ (n := k), List.flatMap_append, List.length_append, ih,
      List.flatMap_singleton, hf k]
    ring

private theorem getD_flatMap_range_6 {α : Type} (d : α) (m : ℕ) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = 6) {i r : ℕ} (hi : i < m) (hr : r < 6) :
    ((List.range m).flatMap f).getD (6 * i + r) d = (f i).getD r d := by
  induction m with
  | zero => cases hi
  | succ k ih =>
    rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
    have hpre : ((List.range k).flatMap f).length = 6 * k := length_flatMap_range_6 k f hf
    by_cases hik : i < k
    · have hlt : 6 * i + r < ((List.range k).flatMap f).length := by rw [hpre]; omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
      exact ih hik
    · have heq : i = k := by omega
      subst heq
      have htot : 6 * i + r < (((List.range i).flatMap f) ++ f i).length := by
        rw [List.length_append, hpre, hf i]; omega
      rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right (by rw [hpre]; omega)]
      simp only [hpre, show 6 * i + r - 6 * i = r by omega]
      exact (List.getD_eq_getElem (f i) d (by rw [hf i]; exact hr)).symm

theorem indepToFCSRI_numAgents (G : Cslib.Complexity.Graph) :
    (indepToFCSRI G).numAgents = 6 * G.distinctVertices.length :=
  length_flatMap_range_6 _ _ fun _ => by simp

theorem indepToFCSRI_prefList {G : Cslib.Complexity.Graph} {i r : ℕ}
    (hi : i < G.distinctVertices.length) (hr : r < 6) :
    (indepToFCSRI G).prefList (6 * i + r) = indepRow G i r := by
  unfold indepToFCSRI prefList
  rw [getD_flatMap_range_6 [] G.distinctVertices.length _ (fun _ => by simp) hi hr]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem indepMatchingOfSet_length (G : Cslib.Complexity.Graph) (S : Finset ℕ) :
    (indepMatchingOfSet G S).partner.length = 6 * G.distinctVertices.length :=
  length_flatMap_range_6 _ _ fun a => by
    cases decide (G.distinctVertices.getD a 0 ∈ S) <;> rfl

theorem indepMatchingOfSet_ofPartner {G : Cslib.Complexity.Graph} (S : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 6) :
    (indepMatchingOfSet G S).ofPartner (6 * i + r) =
      (indepBlockPartner (6 * i) (decide (G.distinctVertices.getD i 0 ∈ S))).getD r none := by
  unfold indepMatchingOfSet
  rw [SRIMatching.ofPartner_mk]
  exact getD_flatMap_range_6 none G.distinctVertices.length _
    (fun a => by cases decide (G.distinctVertices.getD a 0 ∈ S) <;> rfl) hi hr

private theorem indepMatchingOfSet_ofPartner_mem {G : Cslib.Complexity.Graph} (S : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 6)
    (hiS : G.distinctVertices.getD i 0 ∈ S) :
    (indepMatchingOfSet G S).ofPartner (6 * i + r) =
      (indepBlockPartner (6 * i) true).getD r none := by
  rw [indepMatchingOfSet_ofPartner S hi hr, decide_eq_true hiS]

private theorem indepMatchingOfSet_ofPartner_notMem {G : Cslib.Complexity.Graph} (S : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 6)
    (hiS : G.distinctVertices.getD i 0 ∉ S) :
    (indepMatchingOfSet G S).ofPartner (6 * i + r) =
      (indepBlockPartner (6 * i) false).getD r none := by
  rw [indepMatchingOfSet_ofPartner S hi hr, decide_eq_false hiS]

theorem indepToFCSRI_isWellFormed (G : Cslib.Complexity.Graph) :
    (indepToFCSRI G).IsWellFormed := by
  set I := indepToFCSRI G
  set n := G.distinctVertices.length
  have hn : I.numAgents = 6 * n := indepToFCSRI_numAgents G
  have hdecom : ∀ a < I.numAgents, ∃ i < n, ∃ r < 6, a = 6 * i + r := fun a ha =>
    ⟨a / 6, by omega, a % 6, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
    rw [indepToFCSRI_prefList hi hr]
    unfold indepRow
    interval_cases r
    · have hnd_nb : ((nbrsIdx G i).map (fun j => 6 * j)).Nodup :=
        (List.nodup_range.filter _).map fun _ _ h => by omega
      have hnd1 : ([6 * i + 4, 6 * i + 1] ++ (nbrsIdx G i).map (fun j => 6 * j)).Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, hnd_nb, fun x hx y hy => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, not_false_eq_true, and_true]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx hy
          obtain ⟨j, _, rfl⟩ := hy; omega
      change ([6 * i + 4, 6 * i + 1] ++ (nbrsIdx G i).map (fun j => 6 * j) ++ [6 * i + 3]).Nodup
      rw [List.nodup_append]
      refine ⟨hnd1, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx hy
      subst hy
      rcases hx with (rfl | rfl) | ⟨j, _, rfl⟩ <;> omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]
      omega
  · intro a ha b hb
    obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
    rw [indepToFCSRI_prefList hi hr] at hb
    rw [hn]
    unfold indepRow at hb
    interval_cases r
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hb
      rcases hb with ((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl
      · omega
      · omega
      · have ⟨hj_lt, hadj⟩ := mem_nbrsIdx_iff.mp hj
        have hne : j ≠ i := fun hEq => G.toSimpleGraph.loopless.irrefl _ (hEq ▸ hadj)
        omega
      · omega
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  · have hdir : ∀ a < I.numAgents, ∀ b < I.numAgents, b ∈ I.prefList a → a ∈ I.prefList b := by
      intro a ha b _ hb
      obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
      rw [indepToFCSRI_prefList hi hr] at hb
      unfold indepRow at hb
      interval_cases r
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hb
        rcases hb with ((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
        · have ⟨hj_lt, hadj⟩ := mem_nbrsIdx_iff.mp hj
          have hi_mem : i ∈ nbrsIdx G j := mem_nbrsIdx_iff.mpr ⟨hi, hadj.symm⟩
          rw [show 6 * j = 6 * j + 0 by omega, indepToFCSRI_prefList hj_lt (by omega : 0 < 6)]
          simp [indepRow, hi_mem]
        · rw [indepToFCSRI_prefList hi (by omega : 3 < 6)]; simp [indepRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 2 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 5 < 6)]; simp [indepRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 3 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 2 < 6)]; simp [indepRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 5 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 2 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 3 < 6)]; simp [indepRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
        · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
    exact fun a ha b hb => ⟨hdir a ha b hb, hdir b hb a ha⟩

/-! ### Claims 7 & 8: Forward stability, reverse classification, and exact maximum first choices -/

private theorem not_prefersOpt_first_ip {I : SRIInstance} {M : SRIMatching} {a x b : ℕ}
    {xs : List ℕ} (hpref : I.prefList a = x :: xs) (hM : M.ofPartner a = some x) :
    ¬ I.PrefersOpt a b (M.ofPartner a) := by
  intro hpo; rw [hM] at hpo
  have hlt := hpo.2.2.2; rw [hpref] at hlt; simp at hlt

private theorem eq_first_of_prefersOpt_second_ip {I : SRIInstance} {M : SRIMatching} {a x y b : ℕ}
    {xs : List ℕ} (hpref : I.prefList a = x :: y :: xs) (hxy : x ≠ y)
    (hM : M.ofPartner a = some y) (hpo : I.PrefersOpt a b (M.ofPartner a)) : b = x := by
  rw [hM] at hpo
  have hlt := hpo.2.2.2
  rw [hpref, List.idxOf_cons_ne _ hxy, List.idxOf_cons_self] at hlt
  by_contra hbx
  rw [List.idxOf_cons_ne _ (Ne.symm hbx)] at hlt
  omega

theorem indepMatchingOfSet_isStable {G : Cslib.Complexity.Graph} {S : Finset ℕ}
    (hind : G.toSimpleGraph.IsIndepSet (S : Set ℕ)) :
    (indepToFCSRI G).IsStable (indepMatchingOfSet G S) := by
  set I := indepToFCSRI G
  set M := indepMatchingOfSet G S
  set n := G.distinctVertices.length
  have hwf := indepToFCSRI_isWellFormed G
  have hn : I.numAgents = 6 * n := indepToFCSRI_numAgents G
  have hM_match : I.IsMatching M := by
    refine ⟨by rw [indepMatchingOfSet_length, hn], fun a ha b hab => ?_⟩
    have hi : a / 6 < n := by omega
    have hr : a % 6 < 6 := by omega
    have ha_eq : a = 6 * (a / 6) + a % 6 := by omega
    set i := a / 6; set r := a % 6
    rw [ha_eq] at ha hab ⊢
    have hcase : ∀ (b' : ℕ), b = b' →
        (6 * i + r ≠ b' ∧ b' ∈ I.prefList (6 * i + r) ∧ M.ofPartner b' = some (6 * i + r)) →
        6 * i + r ≠ b ∧ I.Acceptable (6 * i + r) b ∧ M.ofPartner b = some (6 * i + r) := by
      intro b' hEq ⟨hne, hmem, hsym⟩; subst hEq
      exact ⟨hne, (hwf.acceptable_iff ha).mpr hmem, hsym⟩
    by_cases hiS : G.distinctVertices.getD i 0 ∈ S
    · rw [indepMatchingOfSet_ofPartner_mem S hi hr hiS] at hab
      interval_cases r <;>
        simp only [indepBlockPartner, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
          Option.some.injEq] at hab
      all_goals refine hcase _ hab.symm ⟨by omega, ?_, ?_⟩
      · rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 3 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 2 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 2 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 1 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 3 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 0 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 5 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 5 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 4 < 6) hiS]; rfl
    · rw [indepMatchingOfSet_ofPartner_notMem S hi hr hiS] at hab
      interval_cases r <;>
        simp only [indepBlockPartner, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
          List.getD_cons_succ, Option.some.injEq] at hab
      all_goals refine hcase _ hab.symm ⟨by omega, ?_, ?_⟩
      · rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 1 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 1 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 0 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 2 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 3 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 3 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 2 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 4 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 5 < 6) hiS]; rfl
      · rw [indepToFCSRI_prefList hi (by omega : 5 < 6)]; simp [indepRow]
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 4 < 6) hiS]; rfl
  -- Helper: `w_i` never prefers `a_i` or `b_i` over its partner, and `a_i` never prefers
  -- `v_i, x_i, y_i` over `b_i`.
  have hno_a : ∀ i (hi : i < n) z, z ≠ 6 * i + 1 →
      ¬ I.PrefersOpt (6 * i + 4) z (M.ofPartner (6 * i + 4)) := by
    intro i hi z hz hpo
    have hMa : M.ofPartner (6 * i + 4) = some (6 * i + 5) := by
      by_cases hiS : G.distinctVertices.getD i 0 ∈ S
      · rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 4 < 6) hiS]; rfl
      · rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 4 < 6) hiS]; rfl
    have hpref : I.prefList (6 * i + 4) =
        [6 * i + 1, 6 * i + 5, 6 * i + 0, 6 * i + 2, 6 * i + 3] :=
      indepToFCSRI_prefList hi (by omega : 4 < 6)
    exact hz (eq_first_of_prefersOpt_second_ip hpref (by omega) hMa hpo)
  have hno_w_ab : ∀ i (hi : i < n) z, z ≠ 6 * i + 2 → z ≠ 6 * i + 0 →
      ¬ I.PrefersOpt (6 * i + 1) z (M.ofPartner (6 * i + 1)) := by
    intro i hi z hz2 hz0 hpo
    have hpref : I.prefList (6 * i + 1) = [6 * i + 2, 6 * i + 0, 6 * i + 4, 6 * i + 5] :=
      indepToFCSRI_prefList hi (by omega : 1 < 6)
    by_cases hiS : G.distinctVertices.getD i 0 ∈ S
    · have hMw : M.ofPartner (6 * i + 1) = some (6 * i + 2) := by
        rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 1 < 6) hiS]; rfl
      exact not_prefersOpt_first_ip hpref hMw hpo
    · have hMw : M.ofPartner (6 * i + 1) = some (6 * i + 0) := by
        rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 1 < 6) hiS]; rfl
      exact hz2 (eq_first_of_prefersOpt_second_ip hpref (by omega) hMw hpo)
  refine ⟨hM_match, fun a ha b _ hbp => ?_⟩
  have hi : a / 6 < n := by omega
  have hr : a % 6 < 6 := by omega
  have ha_eq : a = 6 * (a / 6) + a % 6 := by omega
  set i := a / 6; set r := a % 6
  rw [ha_eq] at hbp
  have hpa := hbp.2.2.1; have hpb := hbp.2.2.2
  have hpref_a : I.prefList (6 * i + r) = indepRow G i r := indepToFCSRI_prefList hi hr
  by_cases hiS : G.distinctVertices.getD i 0 ∈ S
  · have hMa := indepMatchingOfSet_ofPartner_mem S hi hr hiS
    interval_cases r
    · -- `v_i` matched to `y_i` (last choice): check `a_i`, `w_i`, and `v_j` (`j ∈ nbrsIdx G i`).
      have hb_mem := hpa.1
      rw [hpref_a, indepRow] at hb_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hb_mem
      rcases hb_mem with ((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl
      · exact hno_a i hi (6 * i + 0) (by omega) hpb
      · exact not_prefersOpt_first_ip (indepToFCSRI_prefList hi (by omega : 1 < 6))
          (by rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 1 < 6) hiS]; rfl) hpb
      · have ⟨hj_lt, hadj⟩ := mem_nbrsIdx_iff.mp hj
        have hj_notS : G.distinctVertices.getD j 0 ∉ S := fun hjS =>
          hind hiS hjS (G.toSimpleGraph.ne_of_adj hadj) hadj
        have hMj : M.ofPartner (6 * j + 0) = some (6 * j + 1) := by
          rw [indepMatchingOfSet_ofPartner_notMem S hj_lt (by omega : 0 < 6) hj_notS]; rfl
        have hpf_j : I.prefList (6 * j + 0) =
            (6 * j + 4) :: (6 * j + 1) :: ((nbrsIdx G j).map (fun k => 6 * k) ++ [6 * j + 3]) := by
          rw [indepToFCSRI_prefList hj_lt (by omega : 0 < 6)]; simp [indepRow]
        have hne := eq_first_of_prefersOpt_second_ip hpf_j (by omega) hMj
          (by simpa using hpb)
        omega
      · rw [show M.ofPartner (6 * i + 0) = some (6 * i + 3) from hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_first_ip hpref_a hMa hpa
    · -- `x_i` matched to `w_i`: check `a_i` and `y_i` (matched to `v_i`).
      have hb_mem := hpa.1
      rw [hpref_a, indepRow] at hb_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact hno_a i hi (6 * i + 2) (by omega) hpb
      · have hMy : M.ofPartner (6 * i + 3) = some (6 * i + 0) := by
          rw [indepMatchingOfSet_ofPartner_mem S hi (by omega : 3 < 6) hiS]; rfl
        have hpy : I.prefList (6 * i + 3) = [6 * i + 4, 6 * i + 0, 6 * i + 2] :=
          indepToFCSRI_prefList hi (by omega : 3 < 6)
        have := eq_first_of_prefersOpt_second_ip hpy (by omega) hMy hpb; omega
      · rw [show M.ofPartner (6 * i + 2) = some (6 * i + 1) from hMa] at hpa
        exact hpa.2.ne rfl
    · -- `y_i` matched to `v_i`: only prefers `a_i`.
      have hpy : I.prefList (6 * i + 3) = [6 * i + 4, 6 * i + 0, 6 * i + 2] := hpref_a
      have hb_eq := eq_first_of_prefersOpt_second_ip hpy (by omega) hMa hpa
      subst hb_eq
      exact hno_a i hi (6 * i + 3) (by omega) hpb
    · have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      exact hno_w_ab i hi (6 * i + 4) (by omega) (by omega) hpb
    · have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      exact hno_w_ab i hi (6 * i + 5) (by omega) (by omega) hpb
  · have hMa := indepMatchingOfSet_ofPartner_notMem S hi hr hiS
    interval_cases r
    · -- `v_i` matched to `w_i`: only prefers `a_i`.
      have hpf : I.prefList (6 * i + 0) =
          (6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun k => 6 * k) ++ [6 * i + 3]) := by
        rw [hpref_a]; unfold indepRow; dsimp only; rfl
      have hb_eq := eq_first_of_prefersOpt_second_ip hpf (by omega) hMa hpa
      subst hb_eq
      exact hno_a i hi (6 * i + 0) (by omega) hpb
    · -- `w_i` matched to `v_i`: only prefers `x_i` (matched to `y_i`).
      have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      have hMx : M.ofPartner (6 * i + 2) = some (6 * i + 3) := by
        rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 2 < 6) hiS]; rfl
      have hpx : I.prefList (6 * i + 2) = [6 * i + 4, 6 * i + 3, 6 * i + 1] :=
        indepToFCSRI_prefList hi (by omega : 2 < 6)
      have := eq_first_of_prefersOpt_second_ip hpx (by omega) hMx hpb; omega
    · -- `x_i` matched to `y_i`: only prefers `a_i`.
      have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      exact hno_a i hi (6 * i + 2) (by omega) hpb
    · -- `y_i` matched to `x_i`: check `a_i` and `v_i` (matched to `w_i`).
      have hb_mem := hpa.1
      rw [hpref_a, indepRow] at hb_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact hno_a i hi (6 * i + 3) (by omega) hpb
      · have hMv : M.ofPartner (6 * i + 0) = some (6 * i + 1) := by
          rw [indepMatchingOfSet_ofPartner_notMem S hi (by omega : 0 < 6) hiS]; rfl
        have hpf : I.prefList (6 * i + 0) =
            (6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun k => 6 * k) ++ [6 * i + 3]) := by
          rw [indepToFCSRI_prefList hi (by omega : 0 < 6)]; simp [indepRow]
        have := eq_first_of_prefersOpt_second_ip hpf (by omega) hMv hpb; omega
      · rw [show M.ofPartner (6 * i + 3) = some (6 * i + 2) from hMa] at hpa
        exact hpa.2.ne rfl
    · have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      exact hno_w_ab i hi (6 * i + 4) (by omega) (by omega) hpb
    · have hb_eq := eq_first_of_prefersOpt_second_ip hpref_a (by omega) hMa hpa
      subst hb_eq
      exact hno_w_ab i hi (6 * i + 5) (by omega) (by omega) hpb

private theorem countP_range_mul_6 (n : ℕ) (P : ℕ → Bool) :
    (List.range (6 * n)).countP P =
      ∑ i ∈ Finset.range n, ((List.range 6).countP fun r => P (6 * i + r)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, List.range_add, List.countP_append, ih,
      Finset.sum_range_succ, List.countP_map]
    rfl

theorem indepMatchingOfSet_firstChoiceCount {G : Cslib.Complexity.Graph} {S : Finset ℕ}
    (hSV : ∀ v ∈ S, v ∈ G.vertices) :
    (indepToFCSRI G).firstChoiceCount (indepMatchingOfSet G S) = S.card := by
  set I := indepToFCSRI G
  set M := indepMatchingOfSet G S
  set n := G.distinctVertices.length
  unfold firstChoiceCount countRank
  rw [indepToFCSRI_numAgents, countP_range_mul_6]
  have hblk : ∀ i ∈ Finset.range n,
      ((List.range 6).countP fun r =>
        match M.ofPartner (6 * i + r) with
        | some b => decide (I.rank (6 * i + r) b = 1)
        | none => false) =
      if G.distinctVertices.getD i 0 ∈ S then 1 else 0 := by
    intro i hi_m
    have hi : i < n := Finset.mem_range.mp hi_m
    have h6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
    rw [h6]
    have hp : ∀ r (hr : r < 6), I.prefList (6 * i + r) = indepRow G i r := fun r hr =>
      indepToFCSRI_prefList hi hr
    have hne_03 : 6 * i + 4 ≠ 6 * i + 3 := by omega
    have hne_01 : 6 * i + 4 ≠ 6 * i + 1 := by omega
    by_cases hiS : G.distinctVertices.getD i 0 ∈ S
    · have hm0 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 0 < 6) hiS
      have hm1 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 1 < 6) hiS
      have hm2 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 2 < 6) hiS
      have hm3 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 3 < 6) hiS
      have hm4 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 4 < 6) hiS
      have hm5 := indepMatchingOfSet_ofPartner_mem S hi (by omega : 5 < 6) hiS
      have hr0 : I.rank (6 * i + 0) (6 * i + 3) ≠ 1 := by
        unfold rank; rw [hp 0 (by omega)]
        change (if 6 * i + 3 ∈
            (6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun j => 6 * j) ++ [6 * i + 3]) then
          ((6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun j => 6 * j) ++ [6 * i + 3])).idxOf
            (6 * i + 3) + 1 else 0) ≠ 1
        split_ifs with h
        · rw [List.idxOf_cons_ne _ hne_03]; omega
        · omega
      have hr1 : I.rank (6 * i + 1) (6 * i + 2) = 1 := by
        unfold rank; rw [hp 1 (by omega)]; simp [indepRow]
      have hr2 : I.rank (6 * i + 2) (6 * i + 1) ≠ 1 := by
        unfold rank; rw [hp 2 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 4 ≠ 6 * i + 1)]; omega
        · omega
      have hr3 : I.rank (6 * i + 3) (6 * i + 0) ≠ 1 := by
        unfold rank; rw [hp 3 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 4 ≠ 6 * i + 0)]; omega
        · omega
      have hr4 : I.rank (6 * i + 4) (6 * i + 5) ≠ 1 := by
        unfold rank; rw [hp 4 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 1 ≠ 6 * i + 5)]; omega
        · omega
      have hr5 : I.rank (6 * i + 5) (6 * i + 4) ≠ 1 := by
        unfold rank; rw [hp 5 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 1 ≠ 6 * i + 4)]; omega
        · omega
      simp only [M, List.countP_cons, List.countP_nil, hm0, hm1, hm2, hm3, hm4, hm5,
        indepBlockPartner, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, hiS]
      simp only [hr0, hr1, hr2, hr3, hr4, hr5, decide_false, decide_true]
      rfl
    · have hm0 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 0 < 6) hiS
      have hm1 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 1 < 6) hiS
      have hm2 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 2 < 6) hiS
      have hm3 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 3 < 6) hiS
      have hm4 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 4 < 6) hiS
      have hm5 := indepMatchingOfSet_ofPartner_notMem S hi (by omega : 5 < 6) hiS
      have hr0 : I.rank (6 * i + 0) (6 * i + 1) ≠ 1 := by
        unfold rank; rw [hp 0 (by omega)]
        change (if 6 * i + 1 ∈
            (6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun j => 6 * j) ++ [6 * i + 3]) then
          ((6 * i + 4) :: (6 * i + 1) :: ((nbrsIdx G i).map (fun j => 6 * j) ++ [6 * i + 3])).idxOf
            (6 * i + 1) + 1 else 0) ≠ 1
        split_ifs with h
        · rw [List.idxOf_cons_ne _ hne_01]; omega
        · omega
      have hr1 : I.rank (6 * i + 1) (6 * i + 0) ≠ 1 := by
        unfold rank; rw [hp 1 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 2 ≠ 6 * i + 0)]; omega
        · omega
      have hr2 : I.rank (6 * i + 2) (6 * i + 3) ≠ 1 := by
        unfold rank; rw [hp 2 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 4 ≠ 6 * i + 3)]; omega
        · omega
      have hr3 : I.rank (6 * i + 3) (6 * i + 2) ≠ 1 := by
        unfold rank; rw [hp 3 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 4 ≠ 6 * i + 2)]; omega
        · omega
      have hr4 : I.rank (6 * i + 4) (6 * i + 5) ≠ 1 := by
        unfold rank; rw [hp 4 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 1 ≠ 6 * i + 5)]; omega
        · omega
      have hr5 : I.rank (6 * i + 5) (6 * i + 4) ≠ 1 := by
        unfold rank; rw [hp 5 (by omega)]; simp only [indepRow]
        split_ifs with h
        · rw [List.idxOf_cons_ne _ (by omega : 6 * i + 1 ≠ 6 * i + 4)]; omega
        · omega
      simp only [M, List.countP_cons, List.countP_nil, hm0, hm1, hm2, hm3, hm4, hm5,
        indepBlockPartner, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
        List.getD_cons_succ, hiS]
      simp only [hr0, hr1, hr2, hr3, hr4, hr5, decide_false]
      rfl
  change (∑ i ∈ Finset.range n, ((List.range 6).countP fun r =>
    match M.ofPartner (6 * i + r) with
    | some b => decide (I.rank (6 * i + r) b = 1)
    | none => false)) = S.card
  rw [Finset.sum_congr rfl hblk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun i _ => G.distinctVertices.getD i 0) ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
    exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (hSV v hv))
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, List.getD_eq_getElem _ _ hi⟩
    rwa [List.getD_eq_getElem _ _ hi]

/-- **Claim 7** (`main.tex:760-797`): if `G` has an independent set of size `≥ K`, then
`indepToFCSRI G` admits a stable matching with at least `K` first choices. -/
theorem claim7_indep_forward {G : Cslib.Complexity.Graph} {K : ℕ} {S : Finset ℕ}
    (hSV : ∀ v ∈ S, v ∈ G.vertices) (hind : G.toSimpleGraph.IsIndepSet (S : Set ℕ))
    (hcard : K ≤ S.card) :
    ∃ M, (indepToFCSRI G).IsStable M ∧ K ≤ (indepToFCSRI G).firstChoiceCount M :=
  ⟨indepMatchingOfSet G S, indepMatchingOfSet_isStable hind, by
    rw [indepMatchingOfSet_firstChoiceCount hSV]; exact hcard⟩

/-- Exact classification of every stable matching of `indepToFCSRI G`: every stable matching equals
`indepMatchingOfSet G S` for a unique independent set `S ⊆ G.vertices`. -/
theorem indep_stable_classification {G : Cslib.Complexity.Graph} {M : SRIMatching}
    (hM : (indepToFCSRI G).IsStable M) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      G.toSimpleGraph.IsIndepSet (S : Set ℕ) ∧ M = indepMatchingOfSet G S := by
  set I := indepToFCSRI G
  set n := G.distinctVertices.length
  have hwf := indepToFCSRI_isWellFormed G
  have hn : I.numAgents = 6 * n := indepToFCSRI_numAgents G
  have hM0 : I.IsStable (indepMatchingOfSet G ∅) :=
    indepMatchingOfSet_isStable (by simp [SimpleGraph.IsIndepSet])
  have hmatched : ∀ i < n, ∀ r < 6, ∃ p, M.ofPartner (6 * i + r) = some p := by
    intro i hi r hr
    have hlt : 6 * i + r < I.numAgents := by omega
    have hmem : 6 * i + r ∈ I.matchedSet (indepMatchingOfSet G ∅) := by
      rw [mem_matchedSet_iff]
      refine ⟨hlt, ?_⟩
      rw [indepMatchingOfSet_ofPartner ∅ hi hr]
      interval_cases r <;> simp [indepBlockPartner]
    rw [← matchedSet_eq_of_isStable hM hM0] at hmem
    exact (mem_matchedSet_iff.mp hmem).2
  -- Step 1: In every block `i`, `M(a_i) = some b_i` and `M(b_i) = some a_i`.
  have hab : ∀ i < n, M.ofPartner (6 * i + 4) = some (6 * i + 5) ∧
      M.ofPartner (6 * i + 5) = some (6 * i + 4) := by
    intro i hi
    have hwb_ne : M.ofPartner (6 * i + 1) ≠ some (6 * i + 5) := by
      intro hwb
      have hbw := hM.1.symm hwb
      have hpa : I.PrefersOpt (6 * i + 4) (6 * i + 1) (M.ofPartner (6 * i + 4)) := by
        obtain ⟨q, hq⟩ := hmatched i hi 4 (by omega)
        have hq_ne1 : q ≠ 6 * i + 1 := fun h => by
          have := hM.1.symm (h ▸ hq); rw [hwb] at this; have := Option.some.inj this; omega
        rw [hq]
        have hmem_a := (hM.1.acceptable hq).mem_left
        have hpf : I.prefList (6 * i + 4) =
            [6 * i + 1, 6 * i + 5, 6 * i + 0, 6 * i + 2, 6 * i + 3] :=
          indepToFCSRI_prefList hi (by omega : 4 < 6)
        refine ⟨by rw [hpf]; simp, by rw [hpf]; simp, hmem_a, ?_⟩
        rw [hpf, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hq_ne1)]; omega
      have hpw : I.PrefersOpt (6 * i + 1) (6 * i + 4) (M.ofPartner (6 * i + 1)) := by
        rw [hwb]
        have hpf : I.prefList (6 * i + 1) = [6 * i + 2, 6 * i + 0, 6 * i + 4, 6 * i + 5] :=
          indepToFCSRI_prefList hi (by omega : 1 < 6)
        refine ⟨by rw [hpf]; simp, by rw [hpf]; simp, by rw [hpf]; simp, ?_⟩
        rw [hpf, List.idxOf_cons_ne _ (by omega : 6 * i + 2 ≠ 6 * i + 4),
          List.idxOf_cons_ne _ (by omega : 6 * i + 0 ≠ 6 * i + 4), List.idxOf_cons_self,
          List.idxOf_cons_ne _ (by omega : 6 * i + 2 ≠ 6 * i + 5),
          List.idxOf_cons_ne _ (by omega : 6 * i + 0 ≠ 6 * i + 5),
          List.idxOf_cons_ne _ (by omega : 6 * i + 4 ≠ 6 * i + 5), List.idxOf_cons_self]
        omega
      exact hM.not_blockingPair
        ⟨by omega, (hwf.acceptable_iff (by omega : 6 * i + 4 < I.numAgents)).mpr hpa.1, hpa, hpw⟩
    obtain ⟨q, hq⟩ := hmatched i hi 5 (by omega)
    have hq_mem := (hM.1.acceptable hq).mem_left
    rw [indepToFCSRI_prefList hi (by omega : 5 < 6), indepRow] at hq_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl
    · exact absurd (hM.1.symm hq) hwb_ne
    · exact ⟨hM.1.symm hq, hq⟩
  -- Step 2: Each block `i` is either Case 2 (`w_i-x_i, v_i-y_i`) or Case 1 (`w_i-v_i, x_i-y_i`).
  have hblk : ∀ i < n,
      (M.ofPartner (6 * i + 1) = some (6 * i + 2) ∧ M.ofPartner (6 * i + 2) = some (6 * i + 1) ∧
       M.ofPartner (6 * i + 0) = some (6 * i + 3) ∧ M.ofPartner (6 * i + 3) = some (6 * i + 0)) ∨
      (M.ofPartner (6 * i + 1) = some (6 * i + 0) ∧ M.ofPartner (6 * i + 0) = some (6 * i + 1) ∧
       M.ofPartner (6 * i + 2) = some (6 * i + 3) ∧
       M.ofPartner (6 * i + 3) = some (6 * i + 2)) := by
    intro i hi
    have hne_a : ∀ r < 4, M.ofPartner (6 * i + r) ≠ some (6 * i + 4) := fun r hr h => by
      have := hM.1.symm h; rw [(hab i hi).1] at this; have := Option.some.inj this; omega
    have hne_b : ∀ r < 4, M.ofPartner (6 * i + r) ≠ some (6 * i + 5) := fun r hr h => by
      have := hM.1.symm h; rw [(hab i hi).2] at this; have := Option.some.inj this; omega
    obtain ⟨pw, hpw⟩ := hmatched i hi 1 (by omega)
    have hpw_m := (hM.1.acceptable hpw).mem_left
    rw [indepToFCSRI_prefList hi (by omega : 1 < 6), indepRow] at hpw_m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw_m
    rcases hpw_m with rfl | rfl | rfl | rfl
    · left
      have hxw := hM.1.symm hpw
      obtain ⟨py, hpy⟩ := hmatched i hi 3 (by omega)
      have hpy_m := (hM.1.acceptable hpy).mem_left
      rw [indepToFCSRI_prefList hi (by omega : 3 < 6), indepRow] at hpy_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpy_m
      rcases hpy_m with rfl | rfl | rfl
      · exact absurd hpy (hne_a 3 (by omega))
      · exact ⟨hpw, hxw, hM.1.symm hpy, hpy⟩
      · have := hM.1.symm hpy; rw [hxw] at this; have := Option.some.inj this; omega
    · right
      have hvw := hM.1.symm hpw
      obtain ⟨px, hpx⟩ := hmatched i hi 2 (by omega)
      have hpx_m := (hM.1.acceptable hpx).mem_left
      rw [indepToFCSRI_prefList hi (by omega : 2 < 6), indepRow] at hpx_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx_m
      rcases hpx_m with rfl | rfl | rfl
      · exact absurd hpx (hne_a 2 (by omega))
      · exact ⟨hpw, hvw, hpx, hM.1.symm hpx⟩
      · have := hM.1.symm hpx; rw [hpw] at this; have := Option.some.inj this; omega
    · exact absurd hpw (hne_a 1 (by omega))
    · exact absurd hpw (hne_b 1 (by omega))
  -- Step 3: Define `S = { u_i | M(w_i) = some x_i }`.
  let Si : Finset ℕ := (Finset.range n).filter fun i => M.ofPartner (6 * i + 1) = some (6 * i + 2)
  let S : Finset ℕ := Si.image fun i => G.distinctVertices.getD i 0
  have hmem_S : ∀ i < n,
      G.distinctVertices.getD i 0 ∈ S ↔ M.ofPartner (6 * i + 1) = some (6 * i + 2) := by
    intro i hi
    simp only [S, Si, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj, hMj⟩, hEq⟩
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at hEq
      have := (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
      rwa [← this]
    · intro hMi; exact ⟨i, ⟨hi, hMi⟩, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v hv
    simp only [S, Si, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hv
    rw [List.getD_eq_getElem _ _ hi]
    exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
  · intro u hu v hv _ huv
    simp only [Finset.mem_coe] at hu hv
    have huV : u ∈ G.vertices := by
      simp only [S, Si, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨k, ⟨hk, _⟩, hk_eq⟩ := hu
      rw [← hk_eq, List.getD_eq_getElem _ _ hk]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hk)
    have hvV : v ∈ G.vertices := by
      simp only [S, Si, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv
      obtain ⟨k, ⟨hk, _⟩, hk_eq⟩ := hv
      rw [← hk_eq, List.getD_eq_getElem _ _ hk]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hk)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr huV)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hvV)
    have hi_wx : M.ofPartner (6 * i + 1) = some (6 * i + 2) :=
      (hmem_S i hi).mp (by rwa [List.getD_eq_getElem _ _ hi])
    have hj_wx : M.ofPartner (6 * j + 1) = some (6 * j + 2) :=
      (hmem_S j hj).mp (by rwa [List.getD_eq_getElem _ _ hj])
    have hvi : M.ofPartner (6 * i + 0) = some (6 * i + 3) := by
      rcases hblk i hi with h1 | h2
      · exact h1.2.2.1
      · rw [h2.1] at hi_wx; have := Option.some.inj hi_wx; omega
    have hvj : M.ofPartner (6 * j + 0) = some (6 * j + 3) := by
      rcases hblk j hj with h1 | h2
      · exact h1.2.2.1
      · rw [h2.1] at hj_wx; have := Option.some.inj hj_wx; omega
    have hj_nb : j ∈ nbrsIdx G i := mem_nbrsIdx_iff.mpr ⟨hj, by
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]⟩
    have hi_nb : i ∈ nbrsIdx G j := mem_nbrsIdx_iff.mpr ⟨hi, by
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]; exact huv.symm⟩
    have hij : i ≠ j := fun h => G.toSimpleGraph.loopless.irrefl _ (by subst h; exact huv)
    have hpo_pair : ∀ a b, a < n → b < n → b ∈ nbrsIdx G a →
        M.ofPartner (6 * a + 0) = some (6 * a + 3) →
        I.PrefersOpt (6 * a + 0) (6 * b + 0) (M.ofPartner (6 * a + 0)) := by
      intro a b ha hb hba hMa
      rw [hMa]
      have hpf := indepToFCSRI_prefList ha (by omega : 0 < 6)
      let L1 : List ℕ := [6 * a + 4, 6 * a + 1] ++ (nbrsIdx G a).map (fun k => 6 * k)
      have hmem_L1 : 6 * b + 0 ∈ L1 := by
        simp only [L1, List.mem_append, List.mem_map]
        right; exact ⟨b, hba, by omega⟩
      have hnot_L1 : 6 * a + 3 ∉ L1 := by
        simp only [L1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, not_or, not_exists, not_and]
        exact ⟨⟨by omega, by omega⟩, fun k _ => by omega⟩
      have hpf_eq : I.prefList (6 * a + 0) = L1 ++ [6 * a + 3] := hpf
      refine ⟨by rw [hpf_eq]; exact List.mem_append_left _ hmem_L1,
        by rw [hpf_eq]; exact List.mem_append_left _ hmem_L1,
        by rw [hpf_eq]; simp, ?_⟩
      rw [hpf, indepRow]
      change (L1 ++ [6 * a + 3]).idxOf (6 * b + 0) < (L1 ++ [6 * a + 3]).idxOf (6 * a + 3)
      have h1 : (L1 ++ [6 * a + 3]).idxOf (6 * b + 0) < L1.length := by
        rw [List.idxOf_append_of_mem hmem_L1]; exact List.idxOf_lt_length_of_mem hmem_L1
      have h2 : (L1 ++ [6 * a + 3]).idxOf (6 * a + 3) = L1.length := by
        rw [List.idxOf_append_of_notMem hnot_L1, List.idxOf_cons_self]; omega
      omega
    have hpo_i := hpo_pair i j hi hj hj_nb hvi
    have hpo_j := hpo_pair j i hj hi hi_nb hvj
    exact hM.not_blockingPair
      ⟨by omega, (hwf.acceptable_iff (by rw [hn]; omega)).mpr hpo_i.1,
        hpo_i, hpo_j⟩
  · apply SRIMatching.ext
    apply List.ext_getElem (by rw [hM.1.1, hn, indepMatchingOfSet_length])
    intro a ha₁ ha₂
    rw [← List.getD_eq_getElem M.partner none ha₁,
      ← List.getD_eq_getElem (indepMatchingOfSet G S).partner none ha₂]
    change M.ofPartner a = (indepMatchingOfSet G S).ofPartner a
    have ha_lt : a < 6 * n := by rw [← hn, ← hM.1.1]; exact ha₁
    have hi : a / 6 < n := by omega
    have hr : a % 6 < 6 := by omega
    have ha_eq : a = 6 * (a / 6) + a % 6 := by omega
    set i := a / 6; set r := a % 6
    rw [ha_eq, indepMatchingOfSet_ofPartner S hi hr]
    rcases hblk i hi with h1 | h2
    · have hiS : G.distinctVertices.getD i 0 ∈ S := (hmem_S i hi).mpr h1.1
      rw [decide_eq_true hiS]
      have hab_i := hab i hi
      interval_cases r
      · exact h1.2.2.1
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.2
      · exact hab_i.1
      · exact hab_i.2
    · have hiS : G.distinctVertices.getD i 0 ∉ S := fun h => by
        have := (hmem_S i hi).mp h; rw [h2.1] at this; have := Option.some.inj this; omega
      rw [decide_eq_false hiS]
      have hab_i := hab i hi
      interval_cases r
      · exact h2.2.1
      · exact h2.1
      · exact h2.2.2.1
      · exact h2.2.2.2
      · exact hab_i.1
      · exact hab_i.2

/-- **Claim 8** (`main.tex:799-811`): if `indepToFCSRI G` admits a stable matching with at least
`K` first choices, then `G` has an independent set of size at least `K`. -/
theorem claim8_indep_backward {G : Cslib.Complexity.Graph} {K : ℕ} {M : SRIMatching}
    (hM : (indepToFCSRI G).IsStable M) (hfc : K ≤ (indepToFCSRI G).firstChoiceCount M) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      G.toSimpleGraph.IsIndepSet (S : Set ℕ) ∧ K ≤ S.card := by
  obtain ⟨S, hSV, hind, rfl⟩ := indep_stable_classification hM
  rw [indepMatchingOfSet_firstChoiceCount hSV] at hfc
  exact ⟨S, hSV, hind, hfc⟩

/-- The maximum number of first choices attained by any stable matching of `I` (or `0` if `I`
admits no stable matching). -/
noncomputable def maxFirstChoices (I : SRIInstance) : ℕ :=
  sSup {k : ℕ | ∃ M, I.IsStable M ∧ I.firstChoiceCount M = k}

private theorem firstChoiceCount_le_numAgents (I : SRIInstance) (M : SRIMatching) :
    I.firstChoiceCount M ≤ I.numAgents := by
  unfold firstChoiceCount countRank
  exact (List.countP_le_length).trans (by simp)

theorem firstChoiceCount_le_maxFirstChoices {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsStable M) : I.firstChoiceCount M ≤ maxFirstChoices I :=
  le_csSup ⟨I.numAgents, fun _ ⟨M', _, hEq⟩ => hEq ▸ firstChoiceCount_le_numAgents I M'⟩
    ⟨M, hM, rfl⟩

theorem exists_stable_of_pos_maxFirstChoices {I : SRIInstance} (hpos : 0 < maxFirstChoices I) :
    I.AdmitsStableMatching := by
  by_contra hno
  have hempty : {k : ℕ | ∃ M, I.IsStable M ∧ I.firstChoiceCount M = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨M, hM, _⟩; exact hno ⟨M, hM⟩
  rw [maxFirstChoices, hempty] at hpos; simp at hpos

/-- Exact value identity (`main.tex:821`): the optimal number of first choices in `indepToFCSRI G`
equals the independence number `G.indepNum`. -/
theorem maxFirstChoices_indepToFCSRI (G : Cslib.Complexity.Graph) :
    maxFirstChoices (indepToFCSRI G) = G.indepNum := by
  apply le_antisymm
  · refine csSup_le' fun k ⟨M, hM, hEq⟩ => ?_
    obtain ⟨S, hSV, hind, hcard⟩ := claim8_indep_backward hM hEq.ge
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    exact Graph.le_indepNum_iff.mpr (mem_IndependentSet_iff.mpr
      ⟨T, fun v hv => hSV v (hTS hv), hind.mono (Finset.coe_subset.mpr hTS), hTcard⟩)
  · obtain ⟨S, hSV, hind, hcard⟩ := mem_IndependentSet_iff.mp G.indepNum_mem_IndependentSet
    obtain ⟨M, hM, hfc⟩ := claim7_indep_forward hSV hind hcard.symm.le
    exact le_trans hfc (firstChoiceCount_le_maxFirstChoices hM)

/-! ### Polynomial-time certificate for `indepToFCSRI` -/

private theorem computableInPolyTime_nbrsIdx_ip :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => nbrsIdx p.1 p.2)
      (encPair encGraph encUnary) (encList encUnary) :=
  computableInPolyTime_nbrsIdx

theorem computableInPolyTime_indepToFCSRI :
    ComputableInPolyTime indepToFCSRI encGraph encSRIInstance := by
  let E := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) E encGraph :=
    ComputableInPolyTime.fst _ _
  have hi_u : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hb : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 6 * p.2) E encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 6)
      (ComputableInPolyTime.unary_to_binary.comp hi_u)
  have hadd : ∀ c : ℕ, ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => 6 * p.2 + c) E encNat := fun c =>
    ComputableInPolyTime.binary_add' hb (ComputableInPolyTime.const c)
  have hnb6 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (nbrsIdx p.1 p.2).map fun j => 6 * j)
      E (encList encNat) :=
    ComputableInPolyTime.mapWith
      (f := fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => 6 * q.2)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd E encUnary)))
      (ComputableInPolyTime.id' (encIn := E)) computableInPolyTime_nbrsIdx_ip
  have hr0 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 0)
      E (encList encNat) :=
    poly_congr_ip ((ComputableInPolyTime.listAppend encNat).comp
      ((poly_congr_ip ((ComputableInPolyTime.listAppend encNat).comp
        ((ComputableInPolyTime.cons' (hadd 4)
          (ComputableInPolyTime.cons' (hadd 1) (ComputableInPolyTime.const []))).prod hnb6))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.cons' (hadd 3) (ComputableInPolyTime.const []))))
      fun _ => rfl
  have hr1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 1)
      E (encList encNat) :=
    ComputableInPolyTime.cons' (hadd 2) (ComputableInPolyTime.cons' (hadd 0)
      (ComputableInPolyTime.cons' (hadd 4)
        (ComputableInPolyTime.cons' (hadd 5) (ComputableInPolyTime.const []))))
  have hr2 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 2)
      E (encList encNat) :=
    ComputableInPolyTime.cons' (hadd 4) (ComputableInPolyTime.cons' (hadd 3)
      (ComputableInPolyTime.cons' (hadd 1) (ComputableInPolyTime.const [])))
  have hr3 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 3)
      E (encList encNat) :=
    ComputableInPolyTime.cons' (hadd 4) (ComputableInPolyTime.cons' (hadd 0)
      (ComputableInPolyTime.cons' (hadd 2) (ComputableInPolyTime.const [])))
  have hr4 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 4)
      E (encList encNat) :=
    ComputableInPolyTime.cons' (hadd 1) (ComputableInPolyTime.cons' (hadd 5)
      (ComputableInPolyTime.cons' (hadd 0) (ComputableInPolyTime.cons' (hadd 2)
        (ComputableInPolyTime.cons' (hadd 3) (ComputableInPolyTime.const [])))))
  have hr5 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => indepRow p.1 p.2 5)
      E (encList encNat) :=
    ComputableInPolyTime.cons' (hadd 1)
      (ComputableInPolyTime.cons' (hadd 4) (ComputableInPolyTime.const []))
  have hblk : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (List.range 6).map fun r => indepRow p.1 p.2 r)
      E (encList (encList encNat)) :=
    poly_congr_ip
      (ComputableInPolyTime.cons' hr0 (ComputableInPolyTime.cons' hr1
        (ComputableInPolyTime.cons' hr2 (ComputableInPolyTime.cons' hr3
          (ComputableInPolyTime.cons' hr4
            (ComputableInPolyTime.cons' hr5 (ComputableInPolyTime.const [])))))))
      fun _ => rfl
  have hflat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range 6).map fun r => indepRow G i r)
      encGraph (encList (encList encNat)) :=
    ComputableInPolyTime.flatMapWith
      (f := fun p : Cslib.Complexity.Graph × ℕ => (List.range 6).map fun r => indepRow p.1 p.2 r)
      hblk (ComputableInPolyTime.id' (encIn := encGraph))
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encNat).comp
          Graph.computableInPolyTime_distinctVertices))
  exact poly_congr_ip (computableInPolyTime_mkSRIInstance.comp hflat)
    fun _ => by dsimp only [Function.comp_def, indepToFCSRI]

/-! ### Theorem 6: Constant-factor inapproximability of `FC-SRI` (`main.tex:813-824`) -/

/-- The gap promise problem for **First-Choice-Maximal SRI** with soundness `s`: yes-instances are
well-formed instances with `maxFirstChoices I ≥ k`, and no-instances are well-formed instances with
`maxFirstChoices I ≤ s * k < k`. -/
noncomputable def GapFCSRI (s : ℝ) : PromiseProblem (SRIInstance × ℕ) where
  yes := {p | p.1.IsWellFormed ∧ (p.2 : ℝ) ≤ maxFirstChoices p.1}
  no := {p | p.1.IsWellFormed ∧ (maxFirstChoices p.1 : ℝ) ≤ s * p.2 ∧ s * (p.2 : ℝ) < p.2}
  disjoint := Set.disjoint_left.2 fun _ hyes hno => by linarith [hyes.2, hno.2.1, hno.2.2]

/-- **Theorem 6 (Gap NP-hardness, `main.tex:813-824`)**: for every fixed constant `0 < s < 1`,
`GapFCSRI s` is NP-hard (via gap-preserving reduction from `GapIndependentSet s`). -/
theorem GapFCSRI_npHard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    PromiseProblem.NPHard encSRINat (GapFCSRI s) := by
  refine (GapIndependentSet_npHard hs0 hs1).trans ?_
  refine ⟨fun x => (indepToFCSRI x.graph, x.m), ?_, ?_, ?_⟩
  · exact (poly_congr_ip (computableInPolyTime_indepToFCSRI.comp
        (encIndependentSetInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (encIndependentSetInstance_m_polyTime .id')
  · intro x hx
    rw [GapIndependentSet, PromiseProblem.mem_yes_gapMax] at hx
    exact ⟨indepToFCSRI_isWellFormed x.graph, by rw [maxFirstChoices_indepToFCSRI]; exact hx⟩
  · intro x hx
    rw [GapIndependentSet, PromiseProblem.mem_no_gapMax] at hx
    exact ⟨indepToFCSRI_isWellFormed x.graph,
      by rw [maxFirstChoices_indepToFCSRI]; exact hx.1, hx.2⟩

/-- **Theorem 6 (PromiseP separation, `main.tex:813-824`)**: unless `P = NP`, for every `0 < s < 1`
no polynomial-time algorithm solves `GapFCSRI s`. -/
theorem GapFCSRI_notMem_PromiseP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {β : Type}
    {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapFCSRI s ∉ PromiseP encSRINat :=
  (GapFCSRI_npHard hs0 hs1).notMem_PromiseP h

/-- **Theorem 6 (No constant-factor approximation algorithm for `FC-SRI`, `main.tex:813-824`)**:
unless `P = NP`, for every constant factor `c ≥ 1`, there is no polynomial-time algorithm `alg`
that on every well-formed SRI instance `I` admitting a stable matching returns a stable matching
`M` achieving `(maxFirstChoices I : ℝ) ≤ c * I.firstChoiceCount M`. -/
theorem no_polyTime_constApprox_FCSRI {c : ℝ} (hc : 1 ≤ c) {β : Type} {enc : β ↪ List Bool}
    (hPneNP : P enc ≠ NP enc)
    (alg : SRIInstance → Option SRIMatching)
    (hpoly : ComputableInPolyTime alg encSRIInstance (encOption encSRIMatching))
    (hsound : ∀ I, I.IsWellFormed →
      (∀ M, alg I = some M → I.IsStable M) ∧
      (I.AdmitsStableMatching → ∃ M, alg I = some M ∧
        (maxFirstChoices I : ℝ) ≤ c * I.firstChoiceCount M)) : False := by
  let M_c : ℕ := Nat.ceil c
  have hMc_pos : 0 < M_c := Nat.ceil_pos.mpr (by linarith)
  have hc_le_Mc : c ≤ (M_c : ℝ) := Nat.le_ceil c
  let s : ℝ := 1 / (2 * (M_c : ℝ))
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    have hMc1 : (1 : ℝ) ≤ M_c := Nat.one_le_cast.mpr hMc_pos
    rw [div_lt_one (by positivity)]; linarith
  have hmem : GapFCSRI s ∈ PromiseP encSRINat := by
    let dec : SRIInstance × ℕ → Bool := fun p =>
      if decide (p.2 = 0) then true
      else if isWellFormedBool p.1 then
        match alg p.1 with
        | none => false
        | some M => decide (p.2 ≤ M_c * p.1.firstChoiceCount M)
      else false
    have hdec_poly : ComputableInPolyTime dec encSRINat encBool := by
      have halg := poly_congr_ip (hpoly.comp (ComputableInPolyTime.fst encSRIInstance encNat))
        fun _ => by dsimp only [Function.comp_def]
      have hbody : ComputableInPolyTime
          (fun q : (SRIInstance × ℕ) × SRIMatching =>
            decide (q.1.2 ≤ M_c * q.1.1.firstChoiceCount q.2))
          (encPair encSRINat encSRIMatching) encBool :=
        ComputableInPolyTime.binary_le'
          ((ComputableInPolyTime.snd encSRIInstance encNat).comp
            (ComputableInPolyTime.fst encSRINat encSRIMatching))
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const M_c)
            (ComputableInPolyTime.unary_to_binary.comp
              (poly_congr_ip (computableInPolyTime_firstChoiceCount.comp
                (((ComputableInPolyTime.fst encSRIInstance encNat).comp
                  (ComputableInPolyTime.fst encSRINat encSRIMatching)).prod
                  (ComputableInPolyTime.snd encSRINat encSRIMatching)))
                fun _ => rfl)))
      have hmatch : ComputableInPolyTime
          (fun p : SRIInstance × ℕ => match alg p.1 with
            | none => false | some M => decide (p.2 ≤ M_c * p.1.firstChoiceCount M))
          encSRINat encBool :=
        poly_congr_ip (ComputableInPolyTime.optionElimWithInput
          (body := fun (p : SRIInstance × ℕ) (M : SRIMatching) =>
            decide (p.2 ≤ M_c * p.1.firstChoiceCount M))
          halg (ComputableInPolyTime.const false) hbody) fun p => by cases alg p.1 <;> rfl
      have hbr := ComputableInPolyTime.ite'
        (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
        hmatch (ComputableInPolyTime.const false)
      exact poly_congr_ip (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encSRIInstance encNat)
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const true) hbr) fun p => by
        dsimp only [dec, hbr]; by_cases h0 : p.2 = 0 <;> simp [h0]
    rw [mem_PromiseP_iff]
    refine ⟨dec, hdec_poly, fun p hp => ?_, fun p hp => ?_⟩
    · dsimp only [dec]
      by_cases hk0 : p.2 = 0
      · simp [hk0]
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte,
          (isWellFormedBool_eq_true_iff _).mpr hp.1]
        have hpos : 0 < maxFirstChoices p.1 := by
          have hk1 : (1 : ℝ) ≤ p.2 := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
          exact Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hp.2)
        obtain ⟨M, hM_eq, happrox⟩ :=
          (hsound p.1 hp.1).2 (exists_stable_of_pos_maxFirstChoices hpos)
        rw [hM_eq, decide_eq_true_eq]
        have hreal : (p.2 : ℝ) ≤ (M_c * p.1.firstChoiceCount M : ℕ) := by
          push_cast
          calc (p.2 : ℝ) ≤ maxFirstChoices p.1 := hp.2
            _ ≤ c * p.1.firstChoiceCount M := happrox
            _ ≤ M_c * p.1.firstChoiceCount M :=
              mul_le_mul_of_nonneg_right hc_le_Mc (Nat.cast_nonneg _)
        exact Nat.cast_le.mp hreal
    · dsimp only [dec]
      have hk0 : p.2 ≠ 0 := by
        intro h0; have := hp.2.2; rw [h0] at this; simp at this
      simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte,
        (isWellFormedBool_eq_true_iff _).mpr hp.1]
      cases hM_eq : alg p.1 with
      | none => rfl
      | some M =>
        simp only [decide_eq_false_iff_not]
        have hM_stab : p.1.IsStable M := (hsound p.1 hp.1).1 M hM_eq
        have hfc_le : p.1.firstChoiceCount M ≤ maxFirstChoices p.1 :=
          firstChoiceCount_le_maxFirstChoices hM_stab
        intro hle
        have h1 : (p.2 : ℝ) ≤ (M_c : ℝ) * (p.1.firstChoiceCount M : ℝ) := by
          exact_mod_cast hle
        have h2 : (M_c : ℝ) * (p.1.firstChoiceCount M : ℝ) ≤ (M_c : ℝ) * (s * p.2) :=
          mul_le_mul_of_nonneg_left
            (le_trans (Nat.cast_le.mpr hfc_le) hp.2.1) (Nat.cast_nonneg _)
        have h3 : (M_c : ℝ) * (s * p.2) = (p.2 : ℝ) / 2 := by
          dsimp only [s]; field_simp [show (M_c : ℝ) ≠ 0 by positivity]
        have hk_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        linarith
  exact GapFCSRI_notMem_PromiseP hs0 hs1 hPneNP hmem

/-! ### Theorem 7: `W[1]`-hardness of `FC-DEC-SRI` parameterized by `k` (`main.tex:828-835`) -/

/-- **Theorem 7** (`main.tex:828-835`): `FC-DEC-SRI` is `W[1]`-hard parameterized by the target
number of first choices `k`. -/
theorem FCDecSRI_wHard : WHard 1 encSRINat (·.2) FCDecSRI := by
  refine IndependentSet_wHard.trans ?_
  refine FPTReducible.of_computableInPolyTime
    (f := fun x : IndependentSetInstance => (indepToFCSRI x.graph, x.m))
    ((poly_congr_ip (computableInPolyTime_indepToFCSRI.comp
        (encIndependentSetInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (encIndependentSetInstance_m_polyTime .id'))
    (h := id) (fun _ => le_rfl) fun x => ?_
  rw [mem_IndependentSet_iff, FCDecSRI, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hSV, hind, hcard⟩
    exact ⟨indepToFCSRI_isWellFormed x.graph, claim7_indep_forward hSV hind (by omega)⟩
  · rintro ⟨_, M, hM, hfc⟩
    obtain ⟨S, hSV, hind, hcard⟩ := claim8_indep_backward hM hfc
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T, fun v hv => hSV v (hTS hv), hind.mono (Finset.coe_subset.mpr hTS), hTcard⟩

end Papers.arxiv_2110_02555
