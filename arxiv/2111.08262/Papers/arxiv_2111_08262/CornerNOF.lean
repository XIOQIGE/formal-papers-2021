module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2111_08262.CornerDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corner-Free Sets, NOF `Eval` Complexity, Cap Sets, and Probabilistic Bounds

Formalizes Section 1.1 (Problems 1–2), Section 1.3 (Theorems 6–7), and Section 2.1–2.2
(Proposition 16, Lemmas 17–18, Proposition 19, Remark 20) of `arXiv:2111.08262v1`.

## Main declarations

* Prop. 16: `prop12_lower`, `prop12_upper`, `prop12_coloring_indep_set`,
  `multiCornerColoringNumber_covering_upper` (with standing non-triviality `n ≥ 1`, `|G| ≥ 2`).
* Lemma 17 & Problems 1–2: `evalNOFComplexity_le_clog_add_one`,
  `evalNOFComplexity_three_pi_le_trivial`, `cornerColoringNumber_le_two_pow_evalNOFComplexity`,
  `evalNOFComplexity_le_two_add_clog`, `lemma13_corner_nof_eval`,
  `tfae_problem2_eval_corner_shannon`, `tfae_problem1_zmodTwo`.
* Lemma 18 & cap sets: `threeAPFreeNumber`, `IsLiteralThreeAPFree`,
  `exists_counterexample_lem14_charTwo`, `lem14_cap_sets_corners`,
  `capSetHypergraph_strongPow_indepNum_eq`, `two_pow_le_threeAPFreeNumber_le_three_pow`.
* Prop. 19 / Thm. 6 & Rem. 20 / Thm. 7: `prop15_cornerFreeNumber_lower`,
  `prop15_simple_lowerbound`, `thm4_prob_intro`, `rem16_multiCornerFreeNumber_lower`,
  `thm5_shannonCapacity_lower`, `rem16_evalNOFComplexity_explicit`, `thm5_prob_higher_intro`,
  `exists_counterexample_rem16_missing_k`.
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology

/-! ### 1. Binary Coding, Log Bounds, and Hypergraph Bridges -/

section Helpers

private def encodeBits : ∀ m : ℕ, ℕ → Fin m → Bool
  | 0, _, t => Fin.elim0 t
  | m + 1, a, t => Fin.cases (decide (a % 2 = 1)) (fun j ↦ encodeBits m (a / 2) j) t

private def decodeBits : ∀ m : ℕ, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => (if f 0 then 1 else 0) + 2 * decodeBits m (fun j ↦ f j.succ)

private lemma decodeBits_encodeBits : ∀ (m a : ℕ), a < 2 ^ m →
    decodeBits m (encodeBits m a) = a
  | 0, a, ha => by simp only [decodeBits]; simp only [pow_zero] at ha; omega
  | m + 1, a, ha => by
    have ih := decodeBits_encodeBits m (a / 2) (by rw [pow_succ] at ha; omega)
    simp only [decodeBits, encodeBits, Fin.cases_zero, Fin.cases_succ, ih]
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega

private lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos (one_pos : (0 : ℝ) < 1); norm_num at h; exact h

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)

private lemma clog_two_lt_one_add_logb {c : ℕ} (hc : 1 ≤ c) :
    (Nat.clog 2 c : ℝ) < 1 + Real.logb 2 (c : ℝ) := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · simp
  · have hm : 1 ≤ Nat.clog 2 c := Nat.clog_pos (by decide) hlt
    have hnat : 2 ^ (Nat.clog 2 c - 1) < c :=
      lt_of_not_ge fun hle ↦
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
        by omega
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast hnat : (2 : ℝ) ^ (Nat.clog 2 c - 1) < (c : ℝ))
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num),
      Nat.cast_sub hm, Nat.cast_one] at hlog; linarith

private lemma cast_lt_add_one_add_logb {a k c : ℕ} (h : a ≤ k + Nat.clog 2 c)
    (hc : 1 ≤ c) : (a : ℝ) < (k : ℝ) + 1 + Real.logb 2 (c : ℝ) := by
  have h1 : (a : ℝ) ≤ (k : ℝ) + (Nat.clog 2 c : ℝ) := by exact_mod_cast h
  linarith [clog_two_lt_one_add_logb hc]

private lemma one_le_shannonCapacity_of_nonempty {m : ℕ} {V : Type*} [Finite V]
    (H : DirectedHypergraph m V) (h1 : 1 ≤ (H.strongPow 1).indepNum) :
    (1 : ℝ) ≤ H.shannonCapacity := by
  simpa using ((by exact_mod_cast h1 : (1 : ℝ) ≤ ((H.strongPow 1).indepNum : ℝ)).trans
    ((H.rpow_indepNum_strongPow_le_shannonCapacity le_rfl).trans_eq' (by simp)))

private lemma add_one_le_two_pow_of_pos {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction <;> [decide; (rw [pow_succ]; omega)]

private lemma eventually_const_mul_le_rpow (C r : ℝ) (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ r ^ n := by
  let δ : ℝ := r - 1; have hδ : 0 < δ := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0 / δ ^ 2)
  refine eventually_atTop.mpr ⟨max 2 (N + 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hbin : ((n.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ r ^ n := by
    rw [show r = δ + 1 by dsimp [δ]; ring, add_pow]
    simpa [mul_comm, mul_assoc] using Finset.single_le_sum
      (f := fun k ↦ δ ^ k * 1 ^ (n - k) * n.choose k) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega) : 2 ∈ Finset.range (n + 1))
  have hchoose : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; norm_num
  have hnat : (N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have h1 : (2 * max C 0 / δ ^ 2) * δ ^ 2 ≤ ((n : ℝ) - 1) * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (hN.le.trans (by linarith)) (sq_nonneg δ)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')] at h1
  nlinarith [le_max_left C 0, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private lemma IsMultiCornerFree.subsingleton {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G]
    {S : Set (Fin k → G)} (hS : S.Subsingleton) : IsMultiCornerFree k S := by
  rw [isMultiCornerFree_iff]
  exact fun x d hd hx ↦ ⟨⟨0, hk⟩, fun hm ↦ hd (by simpa using congr_fun (hS hm hx) ⟨0, hk⟩)⟩

/-- Canonical isomorphism `H_{\cor, H} \cong H_{2, \cor, H}`. -/
def cornerHypergraphIsoMultiTwo (H : Type*) [AddCommGroup H] :
    (cornerHypergraph H).Iso (multiCornerHypergraph 2 H) where
  toEquiv := { toFun := fun p ↦ ![p.1, p.2], invFun := fun f ↦ (f 0, f 1)
               left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  mem_edges_iff e := by
    rw [mem_multiCornerHypergraph_edges_iff, mem_cornerHypergraph_edges_iff]
    refine ⟨fun ⟨x, d, hd, hc⟩ ↦ ⟨x 0, x 1, d, hd, ?_⟩, fun ⟨g₁, g₂, d, hd, h⟩ ↦
      ⟨![g₁, g₂], d, hd, h ▸ by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩⟩
    ext i <;> fin_cases i <;> dsimp <;> first
      | exact congrFun (congrFun hc 0) 0 | exact congrFun (congrFun hc 0) 1
      | exact congrFun (congrFun hc 1) 0 | exact congrFun (congrFun hc 1) 1
      | exact congrFun (congrFun hc 2) 0 | exact congrFun (congrFun hc 2) 1

/-- `r_{\angle}(H) = r_{2, \angle}(H)` for every additive commutative group `H`. -/
theorem cornerFreeNumber_eq_multiCornerFreeNumber_two (H : Type*) [AddCommGroup H] :
    cornerFreeNumber H = multiCornerFreeNumber 2 H := by
  rw [cornerFreeNumber_eq_indepNum, multiCornerFreeNumber_eq_indepNum]
  exact (cornerHypergraphIsoMultiTwo H).indepNum_eq

/-- `c_{\angle}(H) = c_{2, \angle}(H)` for every additive commutative group `H`. -/
theorem cornerColoringNumber_eq_multiCornerColoringNumber_two (H : Type*) [AddCommGroup H] :
    cornerColoringNumber H = multiCornerColoringNumber 2 H := by
  let φ := cornerHypergraphIsoMultiTwo H
  have his : ∀ S : Set (H × H), IsMultiCornerFree 2 (φ.toEquiv '' S) ↔ IsCornerFree S := fun S ↦
    by rw [← isIndepSet_multiCornerHypergraph_iff, φ.isIndepSet_image_iff,
      isIndepSet_cornerHypergraph_iff]
  rw [cornerColoringNumber_def, multiCornerColoringNumber_def]; congr 1; ext c
  refine ⟨fun ⟨col, h⟩ ↦ ⟨fun x ↦ col (φ.toEquiv.symm x), fun i ↦ ?_⟩,
    fun ⟨col, h⟩ ↦ ⟨fun p ↦ col (φ.toEquiv p), fun i ↦ ?_⟩⟩
  · rw [show {x | col (φ.toEquiv.symm x) = i} = φ.toEquiv '' {p | col p = i} by ext; simp, his]
    exact h i
  · rw [← his, show φ.toEquiv '' {p | col (φ.toEquiv p) = i} = {x | col x = i} by ext; simp]
    exact h i

/-- Every finite abelian group `H` and `k ≥ 1` satisfy `1 ≤ r_{k, \angle}(H) ≤ |H|^k`. -/
theorem one_le_multiCornerFreeNumber_and_le_card_pow {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    1 ≤ multiCornerFreeNumber k H ∧ multiCornerFreeNumber k H ≤ Fintype.card H ^ k := by
  rw [multiCornerFreeNumber_eq_indepNum]
  refine ⟨?_, by simpa using (multiCornerHypergraph k H).indepNum_le_card⟩
  simpa using DirectedHypergraph.card_le_indepNum (H := multiCornerHypergraph k H)
    (S := ({0} : Finset (Fin k → H))) (isIndepSet_multiCornerHypergraph_iff.mpr <| by
      simpa using IsMultiCornerFree.subsingleton hk Set.subsingleton_singleton)

/-- Every finite abelian group `H` and `k ≥ 1` satisfy `1 ≤ c_{k, \angle}(H) ≤ |H|^k`, and
attain `c_{k, \angle}(H)` by a valid `k`-dimensional corner-free coloring. -/
theorem exists_multiCornerColoring_and_bounds {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    (∃ col : (Fin k → H) → Fin (multiCornerColoringNumber k H),
        ∀ i, IsMultiCornerFree k {p | col p = i}) ∧
      1 ≤ multiCornerColoringNumber k H ∧ multiCornerColoringNumber k H ≤ Fintype.card H ^ k := by
  let S : Set ℕ := {c | ∃ col : (Fin k → H) → Fin c, ∀ i, IsMultiCornerFree k {p | col p = i}}
  have hcard : Fintype.card (Fin k → H) = Fintype.card H ^ k := by simp
  have hmem : Fintype.card H ^ k ∈ S :=
    ⟨fun p ↦ Fin.cast hcard (Fintype.equivFin (Fin k → H) p), fun _ ↦
      IsMultiCornerFree.subsingleton hk fun _ hp _ hq ↦
        (Fintype.equivFin _).injective (Fin.cast_injective hcard (hp.trans hq.symm))⟩
  have hspec : multiCornerColoringNumber k H ∈ S := by
    rw [multiCornerColoringNumber_def]; exact Nat.sInf_mem ⟨_, hmem⟩
  refine ⟨hspec, ?_, by rw [multiCornerColoringNumber_def]; exact Nat.sInf_le hmem⟩
  by_contra hlt; obtain ⟨col, -⟩ := hspec
  exact Fin.elim0 (Fin.cast (by omega : multiCornerColoringNumber k H = 0) (col 0))

/-- Every finite abelian group `H` satisfies `1 ≤ c_{\angle}(H) ≤ |H|^2`. -/
theorem one_le_cornerColoringNumber_and_le_card_sq (H : Type*) [AddCommGroup H] [Fintype H] :
    1 ≤ cornerColoringNumber H ∧ cornerColoringNumber H ≤ Fintype.card H ^ 2 := by
  rw [cornerColoringNumber_eq_multiCornerColoringNumber_two]
  exact (exists_multiCornerColoring_and_bounds (k := 2) (by decide) H).2

/-- Translation preserves `IsMultiCornerFree k`. -/
theorem IsMultiCornerFree.translate {k : ℕ} {H : Type*} [AddCommGroup H]
    {S : Set (Fin k → H)} (hS : IsMultiCornerFree k S) (g : Fin k → H) :
    IsMultiCornerFree k ((fun x ↦ x + g) '' S) := by
  rw [isMultiCornerFree_iff]; intro y d hd ⟨x, hxS, hxy⟩
  obtain ⟨i, hi⟩ := (isMultiCornerFree_iff.mp hS) x d hd hxS
  refine ⟨i, fun ⟨w, hwS, hwy⟩ ↦ hi <| by
    suffices w = fun j : Fin k ↦ if j = i then x j + d else x j from this ▸ hwS
    ext j; have hj := congrFun hwy j; have hxyj := congrFun hxy j
    simp only [Pi.add_apply] at hj hxyj; split_ifs with hji
    · exact add_right_cancel (by
        rw [(by simpa [hji] using hj : w j + g j = y j + d), ← hxyj]; abel)
    · exact add_right_cancel ((by simpa [hji] using hj : w j + g j = y j).trans hxyj.symm)⟩

private lemma evalNOFComplexity_eq_zero_of_card_le_one (m n : ℕ) (G : Type*) [AddCommGroup G]
    [Fintype G] (hG : Fintype.card G ≤ 1) : evalNOFComplexity m (Fin n → G) = 0 := by
  have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG
  let P : CommunicationComplexity.NOFProtocol (fun _ : Fin m ↦ (Fin n → G)) Bool 0 :=
    { speaker := fun t _ ↦ Fin.elim0 t, sendBit := fun t _ _ _ ↦ Fin.elim0 t
      out := fun _ ↦ true }
  rw [evalNOFComplexity_def]
  exact Nat.eq_zero_of_le_zero (CommunicationComplexity.nofComplexity_le_of_computes (P := P)
    fun x ↦ by simp [P, show ∀ i, x i = 0 from fun _ ↦ Subsingleton.elim _ _])

end Helpers

/-! ### 2. Shift Covering, Proposition 16, and Multi-Corner Coloring Bounds -/

section CoveringAndProp12

private lemma exists_translate_sdiff_card_le {V : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] (S U : Finset V) :
    ∃ g : V, Fintype.card V * (U \ S.image (fun x ↦ x + g)).card ≤
      (Fintype.card V - S.card) * U.card := by
  let T : V → Finset V := fun g ↦ S.image (fun x ↦ x + g)
  have hmem : ∀ x g : V, x ∈ T g ↔ x - g ∈ S := fun x g ↦
    ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨s, hs, rfl⟩; simpa using hs,
      fun hx ↦ Finset.mem_image.mpr ⟨x - g, hx, sub_add_cancel x g⟩⟩
  have hcount : ∀ x : V, (∑ g : V, if x ∈ T g then 1 else 0) = S.card := fun x ↦ by
    rw [← Finset.card_filter]
    exact Finset.card_bij (fun g _ ↦ x - g) (fun _ h ↦ (hmem x _).mp (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ sub_right_injective h) (fun s hs ↦ ⟨x - s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmem x _).mpr (by simpa using hs)⟩, by simp⟩)
  have hinter : ∑ g : V, (U ∩ T g).card = U.card * S.card := by
    rw [Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.filter_mem_eq_inter, Finset.card_filter],
      Finset.sum_comm]; simp [hcount]
  have hsum_sdiff : ∑ g : V, (U \ T g).card = (Fintype.card V - S.card) * U.card := by
    have hadd : ∑ g : V, (U \ T g).card + ∑ g : V, (U ∩ T g).card = Fintype.card V * U.card := by
      rw [← Finset.sum_add_distrib]; simp [Finset.card_sdiff_add_card_inter]
    have := Nat.mul_le_mul_right U.card S.card_le_univ
    rw [hinter, mul_comm U.card S.card] at hadd; rw [Nat.sub_mul]; omega
  by_contra hnot; push Not at hnot
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ hnot g
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum_sdiff] at hlt
  exact lt_irrefl _ hlt

private lemma exists_translates_cover_pow {V : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] (S : Finset V) (t : ℕ) :
    ∃ g : Fin t → V, Fintype.card V ^ t *
        (Finset.univ \ Finset.univ.biUnion (fun j ↦ S.image (fun x ↦ x + g j))).card ≤
      (Fintype.card V - S.card) ^ t * Fintype.card V := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ t ih =>
    rcases ih with ⟨g, hg⟩
    let U : Finset V := Finset.univ \ Finset.univ.biUnion (fun j ↦ S.image (fun x ↦ x + g j))
    obtain ⟨g0, hg0⟩ := exists_translate_sdiff_card_le S U; refine ⟨Fin.cons g0 g, ?_⟩
    rw [show Finset.univ \ Finset.univ.biUnion
        (fun j ↦ S.image (fun x ↦ x + (Fin.cons g0 g : Fin (t + 1) → V) j)) =
      U \ S.image (fun x ↦ x + g0) by ext v; simp [U, Fin.exists_fin_succ]; tauto,
      pow_succ, pow_succ]
    linarith [Nat.mul_le_mul_left (Fintype.card V ^ t) hg0,
      Nat.mul_le_mul_left (Fintype.card V - S.card) hg]

private lemma coloring_le_floor_log_of_translate_inv {V : Type*} [AddCommGroup V] [Fintype V]
    {P : Set V → Prop} (hmono : ∀ ⦃S T : Set V⦄, T ⊆ S → P S → P T)
    (htrans : ∀ (S : Set V) (g : V), P S → P ((fun x ↦ x + g) '' S))
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hSP : P (S : Set V)) :
    ∃ (t : ℕ) (col : V → Fin t), (∀ i : Fin t, P {v | col v = i}) ∧
      (t : ℝ) ≤ (Fintype.card V : ℝ) / (S.card : ℝ) * Real.log (Fintype.card V) + 1 := by
  classical
  let N : ℕ := Fintype.card V; let r : ℕ := S.card
  let t : ℕ := Nat.floor ((N : ℝ) / (r : ℝ) * Real.log (N : ℝ)) + 1
  obtain ⟨g, hg⟩ := exists_translates_cover_pow S t
  let U : Finset V := Finset.univ \ Finset.univ.biUnion (fun j ↦ S.image (fun x ↦ x + g j))
  have ⟨hN_pos, hr_pos⟩ : (0 : ℝ) < N ∧ (0 : ℝ) < r := ⟨by positivity, by positivity⟩
  have hexp : ((N - r : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-((r : ℝ) / (N : ℝ))) := by
    rw [Nat.cast_sub S.card_le_univ, sub_div, div_self hN_pos.ne']
    linarith [Real.add_one_le_exp (-((r : ℝ) / (N : ℝ)))]
  have ht_gt : (N : ℝ) / (r : ℝ) * Real.log (N : ℝ) < (t : ℝ) := by
    dsimp [t]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hlog_lt : Real.log (N : ℝ) < (r : ℝ) * (t : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr
    ((by field_simp : Real.log (N : ℝ) * (N : ℝ) =
        (r : ℝ) * ((N : ℝ) / (r : ℝ) * Real.log N)).trans_lt
      (mul_lt_mul_of_pos_left ht_gt hr_pos))
  have hU_lt : (U.card : ℝ) < 1 := calc
    (U.card : ℝ) ≤ (((N - r : ℕ) : ℝ) ^ t * (N : ℝ)) / (N : ℝ) ^ t :=
      (le_div_iff₀ (pow_pos hN_pos t)).mpr (by simpa [mul_comm] using
        (by exact_mod_cast hg : (N : ℝ) ^ t * (U.card : ℝ) ≤ ((N - r : ℕ) : ℝ) ^ t * (N : ℝ)))
    _ = (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ t * (N : ℝ) := by rw [div_pow]; ring
    _ ≤ Real.exp (-((r : ℝ) * (t : ℝ) / (N : ℝ))) * (N : ℝ) := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hexp t).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)) hN_pos.le
    _ < 1 := (mul_lt_mul_of_pos_right ((Real.exp_lt_exp.mpr (neg_lt_neg hlog_lt)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hN_pos])) hN_pos).trans_eq (inv_mul_cancel₀ hN_pos.ne')
  have hcov : ∀ v : V, ∃ j : Fin t, v ∈ S.image (fun x ↦ x + g j) := fun v ↦ by
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hU_lt))
    by_contra hnot; exact Finset.notMem_empty v (hU0 ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, by simpa [Finset.mem_biUnion] using hnot⟩)
  refine ⟨t, fun v ↦ Classical.choose (hcov v), fun i ↦ hmono (fun v hv ↦ ?_)
      (htrans (S : Set V) (g i) hSP), ?_⟩
  · change Classical.choose (hcov v) = i at hv
    exact Finset.mem_image.mp (hv ▸ Classical.choose_spec (hcov v))
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hfl := Nat.floor_le (mul_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg r))
      (Real.log_nonneg hN1))
    dsimp only [t, N, r] at hfl ⊢; rw [Nat.cast_add, Nat.cast_one]; linarith

/-- Lower bound for `k`-dimensional corner colorings (`k ≥ 1`):
`|H|^k ≤ r_{k, \angle}(H) * c_{k, \angle}(H)`. -/
theorem card_pow_le_multiCornerFreeNumber_mul_coloring {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    Fintype.card H ^ k ≤ multiCornerFreeNumber k H * multiCornerColoringNumber k H := by
  classical
  obtain ⟨⟨col, hcol⟩, -, -⟩ := exists_multiCornerColoring_and_bounds hk H
  have hsum : Fintype.card H ^ k = ∑ i : Fin (multiCornerColoringNumber k H),
      (Finset.univ.filter (fun p : Fin k → H ↦ col p = i)).card := by
    simpa using (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin k → H))
      (Finset.univ : Finset (Fin (multiCornerColoringNumber k H))) col).symm
  rw [hsum]
  refine (Finset.sum_le_sum (g := fun _ ↦ multiCornerFreeNumber k H) fun i _ ↦ ?_).trans_eq
    (by simp [mul_comm])
  rw [multiCornerFreeNumber_eq_indepNum]; exact DirectedHypergraph.card_le_indepNum
    (by rw [isIndepSet_multiCornerHypergraph_iff]; simpa [Finset.coe_filter] using hcol i)

/-- Corrected covering upper bound for `c_{k, \angle}(G^n)` (`k ≥ 1`, `n ≥ 1`, `|G| ≥ 2`). -/
theorem multiCornerColoringNumber_covering_upper {k : ℕ} (hk : 1 ≤ k)
    (G : Type*) [AddCommGroup G] [Fintype G] {n : ℕ} (hn : 1 ≤ n) (hG : 2 ≤ Fintype.card G) :
    (multiCornerColoringNumber k (Fin n → G) : ℝ) ≤
      3 * ((n : ℝ) * (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) * Real.log (Fintype.card G)) /
        (multiCornerFreeNumber k (Fin n → G) : ℝ) := by
  classical
  rw [multiCornerFreeNumber_eq_indepNum]
  obtain ⟨S, hScard, hS⟩ :=
    (multiCornerHypergraph k (Fin n → G)).exists_isIndepSet_card_eq_indepNum (by omega)
  rw [isIndepSet_multiCornerHypergraph_iff] at hS
  have hr_pos : 1 ≤ S.card := by
    rw [hScard, ← multiCornerFreeNumber_eq_indepNum]
    exact (one_le_multiCornerFreeNumber_and_le_card_pow hk (Fin n → G)).1
  have hVcard : Fintype.card (Fin k → Fin n → G) = Fintype.card G ^ (k * n) := by
    simp [← pow_mul, mul_comm]
  have hmono : ∀ ⦃A B : Set (Fin k → Fin n → G)⦄, B ⊆ A → IsMultiCornerFree k A →
      IsMultiCornerFree k B := fun _ _ hBA hA ↦ isMultiCornerFree_iff.mpr fun x d hd hx ↦
    let ⟨i, hi⟩ := isMultiCornerFree_iff.mp hA x d hd (hBA hx); ⟨i, fun hm ↦ hi (hBA hm)⟩
  obtain ⟨t, col, hcol, ht⟩ := coloring_le_floor_log_of_translate_inv hmono
    (fun _ g hT ↦ IsMultiCornerFree.translate hT g) hr_pos hS
  have hc_le : (multiCornerColoringNumber k (Fin n → G) : ℝ) ≤ (t : ℝ) := by
    rw [multiCornerColoringNumber_def]
    exact_mod_cast Nat.sInf_le (s := {c : ℕ | ∃ col : (Fin k → Fin n → G) → Fin c,
      ∀ i : Fin c, IsMultiCornerFree k {p | col p = i}}) ⟨col, hcol⟩
  have hlogG : 2 / 3 < Real.log (Fintype.card G : ℝ) :=
    two_thirds_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hG))
  have hlog_ge : 1 / 2 ≤ Real.log (Fintype.card (Fin k → Fin n → G) : ℝ) := by
    rw [hVcard, Nat.cast_pow, Real.log_pow]
    nlinarith [(by exact_mod_cast Nat.mul_pos hk hn : (1 : ℝ) ≤ (k * n : ℕ))]
  have hratio : (1 : ℝ) ≤ (Fintype.card (Fin k → Fin n → G) : ℝ) / (S.card : ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast S.card_le_univ)
  have ht_le : (t : ℝ) ≤ 3 * ((Fintype.card (Fin k → Fin n → G) : ℝ) / (S.card : ℝ) *
      Real.log (Fintype.card (Fin k → Fin n → G) : ℝ)) := by nlinarith
  exact (hc_le.trans ht_le).trans_eq (by
    rw [hVcard, hScard, Nat.cast_pow, Real.log_pow]; push_cast; ring)

/-- Proposition 16 lower bound (`\label{prop:coloring_indep_set}`):
`|G|^{2n} / r_{\angle}(G^n) ≤ c_{\angle}(G^n)`. -/
theorem prop12_lower (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ) :
    (Fintype.card G : ℝ) ^ (2 * n) / (cornerFreeNumber (Fin n → G) : ℝ) ≤
      (cornerColoringNumber (Fin n → G) : ℝ) := by
  have hr_pos : (0 : ℝ) < (cornerFreeNumber (Fin n → G) : ℝ) := by
    exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin n → G)).1
  rw [div_le_iff₀ hr_pos, cornerFreeNumber_eq_multiCornerFreeNumber_two,
    cornerColoringNumber_eq_multiCornerColoringNumber_two]
  have hnat := card_pow_le_multiCornerFreeNumber_mul_coloring (k := 2) (by decide) (Fin n → G)
  rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm n 2] at hnat
  exact_mod_cast hnat.trans_eq (Nat.mul_comm _ _)

/-- Explicit-constant upper bound of Proposition 16 (`c = 6`): for `n ≥ 1` and `|G| ≥ 2`,
`c_{\angle}(G^n) ≤ 6 * (n * |G|^{2n} * \log |G|) / r_{\angle}(G^n)`. -/
theorem prop12_upper (G : Type*) [AddCommGroup G] [Fintype G] {n : ℕ} (hn : 1 ≤ n)
    (hG : 2 ≤ Fintype.card G) :
    (cornerColoringNumber (Fin n → G) : ℝ) ≤
      6 * ((n : ℝ) * (Fintype.card G : ℝ) ^ (2 * n) * Real.log (Fintype.card G)) /
        (cornerFreeNumber (Fin n → G) : ℝ) := by
  rw [cornerColoringNumber_eq_multiCornerColoringNumber_two,
    cornerFreeNumber_eq_multiCornerFreeNumber_two]
  have h := multiCornerColoringNumber_covering_upper (k := 2) (by decide) G hn hG
  push_cast at h; exact h.trans_eq (by ring)

/-- Proposition 16 (`\label{prop:coloring_indep_set}`, `\label{prop:corner_and_color}`):
`|G|^{2n} / r_{\angle}(G^n) ≤ c_{\angle}(G^n) ≤ c * (n |G|^{2n} \log |G|) / r_{\angle}(G^n)`. -/
theorem prop12_coloring_indep_set :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ),
      1 ≤ n → 2 ≤ Fintype.card G →
      (Fintype.card G : ℝ) ^ (2 * n) / (cornerFreeNumber (Fin n → G) : ℝ) ≤
        (cornerColoringNumber (Fin n → G) : ℝ) ∧
      (cornerColoringNumber (Fin n → G) : ℝ) ≤
        c * ((n : ℝ) * (Fintype.card G : ℝ) ^ (2 * n) * Real.log (Fintype.card G)) /
          (cornerFreeNumber (Fin n → G) : ℝ) :=
  ⟨6, by norm_num, fun G _ _ n hn hG ↦ ⟨prop12_lower G n, prop12_upper G hn hG⟩⟩

end CoveringAndProp12

/-! ### 3. Lemma 17, Trivial Eval Bound, and Problems 1 & 2 Equivalences -/

section Lemma13AndProblems

private lemma nofProtocol_transcript_eq_of_step {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : CommunicationComplexity.NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (target : Fin c → Bool)
    (hstep : ∀ (t : Fin c) (hist : Fin t.1 → Bool),
      (∀ s : Fin t.1, hist s = target ⟨s.1, lt_trans s.2 t.2⟩) → P.stepBit x t hist = target t) :
    P.transcript x = target := by
  have hpart : ∀ (m : ℕ) (hm : m ≤ c) (j : Fin m),
      P.partialTranscript x m hm j = target ⟨j.1, lt_of_lt_of_le j.2 hm⟩ := by
    intro m; induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro hm j; by_cases hj : j.1 < m
      · exact (P.partialTranscript_succ_lt x m hm hj).trans (ih (Nat.le_of_succ_le hm) ⟨j.1, hj⟩)
      · obtain rfl : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
        exact (P.partialTranscript_succ_self x m hm).trans
          (hstep ⟨m, hm⟩ _ (ih (Nat.le_of_succ_le hm)))
  exact funext (hpart c le_rfl)

private lemma hasNOFComplexity_evalFun_clog_add_one {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    CommunicationComplexity.HasNOFComplexity (evalFun (k + 1) H)
      (Nat.clog 2 (Fintype.card H) + 1) := by
  classical
  let m : ℕ := Nat.clog 2 (Fintype.card H); let e := Fintype.equivFin H
  have hlt : ∀ h : H, (e h).1 < 2 ^ m := fun h ↦
    lt_of_lt_of_le (e h).2 (Nat.le_pow_clog (by decide) (Fintype.card H))
  let P : CommunicationComplexity.NOFProtocol (fun _ : Fin (k + 1) ↦ H) Bool (m + 1) :=
    { speaker := fun t _ ↦ if t.1 < m then 0 else ⟨1, by omega⟩
      sendBit := fun t i others hist ↦
        if ht : t.1 < m then
          if hi : i = 0 then encodeBits m
            (e (-(∑ j : Fin k, others j.succ (hi ▸ Fin.succ_ne_zero j)))).1 ⟨t.1, ht⟩
          else false
        else if hi : i = ⟨1, by omega⟩ then
          decide ((e (others 0 (hi ▸ Fin.ne_of_lt (by simp [Fin.lt_def])))).1 =
            decodeBits m (fun r ↦ hist ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩))
        else false
      out := fun τ ↦ τ ⟨m, Nat.lt_succ_self m⟩ }
  refine ⟨P, fun x ↦ ?_⟩; let s : H := -(∑ j : Fin k, x j.succ)
  let target : Fin (m + 1) → Bool := fun t ↦
    if ht : t.1 < m then encodeBits m (e s).1 ⟨t.1, ht⟩ else decide ((e (x 0)).1 = (e s).1)
  have htr : P.transcript x = target :=
    nofProtocol_transcript_eq_of_step P x target fun t hist hhist ↦ by
      rw [P.stepBit_eq]; by_cases ht : t.1 < m
      · dsimp only [P, target]; simp [ht]; rfl
      · have hheq : (fun r : Fin m ↦ hist ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩) =
            encodeBits m (e s).1 :=
          funext fun r ↦ by rw [hhist ⟨r.1, by omega⟩]; simp [target, r.isLt]
        dsimp only [P, target]; simp [ht, hheq, decodeBits_encodeBits m (e s).1 (hlt s)]
  rw [P.run_eq, htr]; dsimp only [P, target]; simp only [lt_irrefl, ↓reduceDIte]
  have hiff : (e (x 0)).1 = (e s).1 ↔ ∑ i : Fin (k + 1), x i = 0 := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq, eq_neg_iff_add_eq_zero, Fin.sum_univ_succ]
  by_cases hsum : ∑ i : Fin (k + 1), x i = 0 <;> simp [hiff, hsum]

/-- Trivial deterministic NOF protocol upper bound (L1042): for `k ≥ 1`,
`D_{k+1}(\mathrm{Eval}_H) ≤ ⌈\log_2 |H|⌉ + 1`. -/
theorem evalNOFComplexity_le_clog_add_one {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    evalNOFComplexity (k + 1) H ≤ Nat.clog 2 (Fintype.card H) + 1 := by
  obtain ⟨_, hP⟩ := hasNOFComplexity_evalFun_clog_add_one hk H
  rw [evalNOFComplexity_def]; exact CommunicationComplexity.nofComplexity_le_of_computes hP

/-- Trivial upper bound for `3`-player `Eval_{G^n}` (L1042):
`D_3(\mathrm{Eval}_{G^n}) ≤ ⌈\log_2 (|G|^n)⌉ + 1`. -/
theorem evalNOFComplexity_three_pi_le_trivial (G : Type*) [AddCommGroup G] [Fintype G]
    (n : ℕ) :
    evalNOFComplexity 3 (Fin n → G) ≤ Nat.clog 2 (Fintype.card G ^ n) + 1 := by
  simpa using evalNOFComplexity_le_clog_add_one (k := 2) (by decide) (Fin n → G)

/-- General `(k + 1)`-player NOF upper bound from `k`-dimensional corner colorings (L1125,
sharpened): `D_{k+1}(\mathrm{Eval}_H) ≤ k + \lceil \log_2 c_{k, \angle}(H) \rceil`. -/
theorem evalNOFComplexity_le_add_clog_multiCornerColoringNumber {k : ℕ} (hk : 1 ≤ k)
    (H : Type*) [AddCommGroup H] [Finite H] :
    evalNOFComplexity (k + 1) H ≤ k + Nat.clog 2 (multiCornerColoringNumber k H) := by
  classical
  cases nonempty_fintype H
  obtain ⟨⟨col, hcol⟩, -, -⟩ := exists_multiCornerColoring_and_bounds hk H
  let c := multiCornerColoringNumber k H; let m := Nat.clog 2 c
  have hc_lt : ∀ v : Fin k → H, (col v).1 < 2 ^ m := fun v ↦
    lt_of_lt_of_le (col v).2 (Nat.le_pow_clog (by decide) c)
  let viewPred (i : Fin k) (others : ∀ j : Fin (k + 1), j ≠ i.castSucc → H) : Fin k → H :=
    fun j ↦ if hji : j = i then
      -(∑ r : Fin (k + 1), if hri : r = i.castSucc then 0 else others r hri)
    else others j.castSucc (fun heq ↦ hji (Fin.castSucc_inj.mp heq))
  let P : CommunicationComplexity.NOFProtocol (fun _ : Fin (k + 1) ↦ H) Bool (m + k) :=
    { speaker := fun t _ ↦
        if ht : t.1 < m then Fin.last k else (⟨t.1 - m, by omega⟩ : Fin k).castSucc
      sendBit := fun t i others hist ↦
        if ht : t.1 < m then
          if hi : i = Fin.last k then encodeBits m
            (col fun j ↦ others j.castSucc (hi ▸ (Fin.castSucc_lt_last j).ne)).1 ⟨t.1, ht⟩
          else false
        else let idx : Fin k := ⟨t.1 - m, by omega⟩
          if hi : i = idx.castSucc then
            decide ((col (viewPred idx fun r hr ↦ others r (hi ▸ hr))).1 =
              decodeBits m (fun r ↦ hist ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩))
          else false
      out := fun τ ↦ decide (∀ i : Fin k, τ ⟨m + i.1, by omega⟩ = true) }
  have hviewPred : ∀ (x : Fin (k + 1) → H) (i : Fin k), viewPred i (fun r _ ↦ x r) =
      fun j : Fin k ↦ if j = i then x j.castSucc - ∑ r, x r else x j.castSucc := fun x i ↦ by
    ext j; simp only [viewPred]; split_ifs with hji
    · subst hji
      have h1 : (∑ r : Fin (k + 1), if _ : r = j.castSucc then (0 : H) else x r) +
          (∑ r : Fin (k + 1), if r = j.castSucc then x r else 0) = ∑ r, x r := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      rw [eq_sub_iff_add_eq.mpr h1, neg_sub]
    · rfl
  rw [evalNOFComplexity_def, Nat.add_comm k m]
  refine CommunicationComplexity.nofComplexity_le_of_computes (P := P) fun x ↦ ?_
  let v : Fin k → H := fun j ↦ x j.castSucc; let d : H := -(∑ r : Fin (k + 1), x r)
  let target : Fin (m + k) → Bool := fun t ↦
    if ht : t.1 < m then encodeBits m (col v).1 ⟨t.1, ht⟩
    else decide ((col (fun j ↦ if j = ⟨t.1 - m, by omega⟩ then v j + d else v j)).1 = (col v).1)
  have htr : P.transcript x = target :=
    nofProtocol_transcript_eq_of_step P x target fun t hist hhist ↦ by
      rw [P.stepBit_eq]; by_cases ht : t.1 < m
      · dsimp only [P, target]; simp [ht]; rfl
      · have hheq : (fun r : Fin m ↦ hist ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩) =
            encodeBits m (col v).1 :=
          funext fun r ↦ by rw [hhist ⟨r.1, by omega⟩]; simp [target, r.isLt]
        have hw : viewPred ⟨t.1 - m, by omega⟩ (fun r _ ↦ x r) =
            fun j : Fin k ↦ if j = ⟨t.1 - m, by omega⟩ then v j + d else v j := by
          rw [hviewPred]; ext j; split_ifs <;> simp [v, d, sub_eq_add_neg]
        dsimp only [P, target]
        simp only [ht, ↓reduceDIte, hheq, decodeBits_encodeBits m (col v).1 (hc_lt v), hw]
  rw [P.run_eq, htr]
  have htarget_idx : ∀ i : Fin k, target ⟨m + i.1, by omega⟩ =
      decide ((col (fun j ↦ if j = i then v j + d else v j)).1 = (col v).1) := fun i ↦ by
    dsimp only [target]; simp [show ¬ m + i.1 < m by omega]
  dsimp only [P]; simp_rw [htarget_idx]
  by_cases hsum : ∑ r : Fin (k + 1), x r = 0
  · simp [show d = 0 from by simp [d, hsum], hsum]
  · have hfail : ¬ ∀ i : Fin k,
        (col (fun j ↦ if j = i then v j + d else v j)).1 = (col v).1 := fun hall ↦
      let ⟨i, hi⟩ := (isMultiCornerFree_iff.mp (hcol (col v))) v d (by simp [d, hsum]) rfl
      hi (Fin.ext (hall i))
    simp [hfail, hsum]

/-- Lemma 17 lower bound (`\label{corner_nof_eval}`, Beigel–Gasarch–Glenn 2006):
`c_{\angle}(H) ≤ 2 ^ D_3(\mathrm{Eval}_H)` and `\log_2 c_{\angle}(H) ≤ D_3(\mathrm{Eval}_H)`. -/
theorem cornerColoringNumber_le_two_pow_evalNOFComplexity (H : Type*) [AddCommGroup H]
    [Finite H] :
    cornerColoringNumber H ≤ 2 ^ evalNOFComplexity 3 H ∧
      Real.logb 2 (cornerColoringNumber H : ℝ) ≤ (evalNOFComplexity 3 H : ℝ) := by
  classical
  cases nonempty_fintype H
  obtain ⟨P, hP⟩ : CommunicationComplexity.HasNOFComplexity (evalFun 3 H)
      (evalNOFComplexity 3 H) := by
    rw [evalNOFComplexity_def, CommunicationComplexity.nofComplexity_def]
    exact Nat.sInf_mem (s := {c | CommunicationComplexity.HasNOFComplexity (evalFun 3 H) c})
      ⟨_, hasNOFComplexity_evalFun_clog_add_one (k := 2) (by decide) H⟩
  let c := evalNOFComplexity 3 H; let e := Fintype.equivFin (Fin c → Bool)
  have hecard : Fintype.card (Fin c → Bool) = 2 ^ c := by simp
  let col : H × H → Fin (2 ^ c) :=
    fun p ↦ Fin.cast hecard (e (P.transcript ![p.1, p.2, -(p.1 + p.2)]))
  have hcol_cf : ∀ i : Fin (2 ^ c), IsCornerFree {p : H × H | col p = i} := by
    intro i x₁ y₁ x₂ y₂ hcor; let τ : Fin c → Bool := e.symm (Fin.cast hecard.symm i)
    have hfib : ∀ a b : H, col (a, b) = i → ![a, b, -(a + b)] ∈ P.transcriptFiber τ :=
      fun a b hab ↦ (P.mem_transcriptFiber _ _).mpr <|
        (Equiv.eq_symm_apply e).mpr (Fin.cast_injective hecard (by simpa [col] using hab))
    have hu0 := hfib x₁ y₁ hcor.fst_fst_mem; have hu1 := hfib x₂ y₁ hcor.snd_fst_mem
    have hu2 := hfib x₁ y₂ hcor.fst_snd_mem
    obtain ⟨C, hC, hEq⟩ := P.isCylinderIntersection_transcriptFiber τ
    let w : Fin 3 → H := ![x₁, y₁, -(x₂ + y₁)]
    have hw_fib : w ∈ P.transcriptFiber τ := by
      rw [hEq, Set.mem_iInter]; intro j; fin_cases j
      · exact hC 0 (fun j _ ↦ by fin_cases j <;> simp_all [w]) (Set.mem_iInter.mp (hEq ▸ hu1) 0)
      · exact hC 1 (fun j _ ↦ by fin_cases j <;> simp_all [w, hcor.add_eq_add])
          (Set.mem_iInter.mp (hEq ▸ hu2) 1)
      · exact hC 2 (fun j _ ↦ by fin_cases j <;> simp_all [w]) (Set.mem_iInter.mp (hEq ▸ hu0) 2)
    have hw_true : evalFun 3 H w = true :=
      (P.isMonochromatic_transcriptFiber hP τ hw_fib hu0).trans
        (by simp [evalFun_eq_true_iff, Fin.sum_univ_three, add_assoc])
    rw [evalFun_eq_true_iff, Fin.sum_univ_three] at hw_true
    calc x₁ = w 0 + w 1 + w 2 + x₂ := by dsimp [w]; abel
      _ = x₂ := by rw [hw_true, zero_add]
  have hle : cornerColoringNumber H ≤ 2 ^ evalNOFComplexity 3 H := by
    rw [cornerColoringNumber_def]; exact Nat.sInf_le ⟨col, hcol_cf⟩
  refine ⟨hle, (Real.logb_le_iff_le_rpow (by norm_num)
    (by exact_mod_cast (one_le_cornerColoringNumber_and_le_card_sq H).1)).mpr ?_⟩
  rw [Real.rpow_natCast]; exact_mod_cast hle

/-- Lemma 17 upper bound (`\label{corner_nof_eval}`, Beigel–Gasarch–Glenn 2006):
`D_3(\mathrm{Eval}_H) ≤ 2 + \lceil \log_2 c_{\angle}(H) \rceil` and
`D_3(\mathrm{Eval}_H) < 3 + \log_2 c_{\angle}(H)`. -/
theorem evalNOFComplexity_le_two_add_clog (H : Type*) [AddCommGroup H] [Finite H] :
    evalNOFComplexity 3 H ≤ 2 + Nat.clog 2 (cornerColoringNumber H) ∧
      (evalNOFComplexity 3 H : ℝ) < 3 + Real.logb 2 (cornerColoringNumber H : ℝ) := by
  cases nonempty_fintype H
  have h1 : evalNOFComplexity 3 H ≤ 2 + Nat.clog 2 (cornerColoringNumber H) := by
    rw [cornerColoringNumber_eq_multiCornerColoringNumber_two]
    exact evalNOFComplexity_le_add_clog_multiCornerColoringNumber (k := 2) (by decide) H
  have h := cast_lt_add_one_add_logb h1 (one_le_cornerColoringNumber_and_le_card_sq H).1
  push_cast at h; exact ⟨h1, by linarith⟩

/-- Combined Lemma 17 (`\label{corner_nof_eval}`) specialized to `Fin n → G`. -/
theorem lemma13_corner_nof_eval (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    Real.logb 2 (cornerColoringNumber (Fin n → G) : ℝ) ≤ (evalNOFComplexity 3 (Fin n → G) : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → G) : ℝ) ≤
        2 + (Nat.clog 2 (cornerColoringNumber (Fin n → G)) : ℝ) ∧
      (evalNOFComplexity 3 (Fin n → G) : ℝ) <
        3 + Real.logb 2 (cornerColoringNumber (Fin n → G) : ℝ) :=
  ⟨(cornerColoringNumber_le_two_pow_evalNOFComplexity (Fin n → G)).2,
    by exact_mod_cast (evalNOFComplexity_le_two_add_clog (Fin n → G)).1,
    (evalNOFComplexity_le_two_add_clog (Fin n → G)).2⟩

/-- Problem 2 (`\label{prob:gen}`): for every finite abelian group `G` with `2 ≤ |G|`,
`D_3(\mathrm{Eval}_{G^n}) = \Omega(n)` ↔ `r_{\angle}(G^n) ≤ O(c^n)` (`c < |G|^2`) ↔
`\Theta(H_{\cor, G}) < |G|^2`. -/
theorem tfae_problem2_eval_corner_shannon (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : 2 ≤ Fintype.card G) :
    List.TFAE
      [ ∃ ε : ℝ, 0 < ε ∧
          ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ (evalNOFComplexity 3 (Fin n → G) : ℝ),
        ∃ c : ℝ, c < (Fintype.card G : ℝ) ^ 2 ∧
          ∃ C : ℝ, ∀ n : ℕ, (cornerFreeNumber (Fin n → G) : ℝ) ≤ C * c ^ n,
        (cornerHypergraph G).shannonCapacity < (Fintype.card G : ℝ) ^ 2 ] := by
  let M : ℕ := Fintype.card G; let Θ : ℝ := (cornerHypergraph G).shannonCapacity
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hG
  have hcf_ge1 : ∀ j : ℕ, (1 : ℝ) ≤ cornerFreeNumber (Fin j → G) := fun j ↦ by
    exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin j → G)).1
  tfae_have 3 → 2 := by
    intro hlt; let c : ℝ := (Θ + (M : ℝ) ^ 2) / 2
    have hΘ_ge : (1 : ℝ) ≤ Θ := one_le_shannonCapacity_of_nonempty (cornerHypergraph G) (by
      rw [← cornerFreeNumber_pi_eq_indepNum_strongPow]
      exact (one_le_cornerFreeNumber_and_le_card_sq _).1)
    have hc1 : (1 : ℝ) < c := by dsimp [c]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_cornerFreeNumber_pi_rpow G).eventually
      (Iio_mem_nhds (show Θ < c by dsimp [c]; linarith)))
    refine ⟨c, by dsimp [c]; linarith, max 1 ((M : ℝ) ^ (2 * max N 1)), fun n ↦ ?_⟩
    by_cases hn : max N 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have hraise := Real.rpow_le_rpow (by positivity)
        (hN n (le_trans (le_max_left _ _) hn)).le hn_pos.le
      rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hraise
      exact hraise.trans (le_mul_of_one_le_left (pow_nonneg (by positivity) n) (le_max_left _ _))
    · have hcf_le : (cornerFreeNumber (Fin n → G) : ℝ) ≤ (M : ℝ) ^ (2 * n) := by
        exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin n → G)).2.trans_eq
          (by simp [M, ← pow_mul, mul_comm])
      exact (hcf_le.trans ((pow_le_pow_right₀ (by linarith)
        (by omega : 2 * n ≤ 2 * max N 1)).trans (le_max_right _ _))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc1.le))
  tfae_have 2 → 1 := by
    rintro ⟨c, hc_lt, C, hC⟩
    have hC1 : (1 : ℝ) ≤ C := by linarith [hcf_ge1 0, by simpa using hC 0]
    have hc_pos : 0 < c := by nlinarith [hcf_ge1 1, by simpa using hC 1]
    let α : ℝ := (M : ℝ) ^ 2 / c; let ε : ℝ := Real.logb 2 α / 2
    have hε : 0 < ε :=
      div_pos (Real.logb_pos (by norm_num) ((one_lt_div hc_pos).mpr hc_lt)) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb 2 C / ε)
    refine ⟨ε, hε, eventually_atTop.mpr ⟨max 1 N, fun n hn ↦ ?_⟩⟩
    have hcf_pos : (0 : ℝ) < (cornerFreeNumber (Fin n → G) : ℝ) := by linarith [hcf_ge1 n]
    have hlog_cc := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) <|
      ((show α ^ n / C = (M : ℝ) ^ (2 * n) / (C * c ^ n) by
          dsimp [α]; rw [div_pow, ← pow_mul, div_div, mul_comm (c ^ n) C]).trans_le
        (div_le_div_of_nonneg_left (by positivity) hcf_pos (hC n))).trans (prop12_lower G n)
    rw [Real.logb_div (pow_ne_zero n (by positivity)) (by linarith), Real.logb_pow] at hlog_cc
    have hbound : Real.logb 2 C ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp
      (hN.le.trans (by exact_mod_cast le_trans (le_max_right _ _) hn))
    exact (by dsimp [ε] at *; linarith : ε * (n : ℝ) ≤ (n : ℝ) * Real.logb 2 α -
      Real.logb 2 C).trans (hlog_cc.trans (cornerColoringNumber_le_two_pow_evalNOFComplexity _).2)
  tfae_have 1 → 3 := by
    rintro ⟨ε, hε, hev⟩; obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let r : ℝ := (2 : ℝ) ^ (ε / 2)
    have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_const_mul_le_rpow (48 * Real.log M) r hr1)
    have hev_cf : ∀ᶠ n : ℕ in atTop,
        (cornerFreeNumber (Fin n → G) : ℝ) ^ (1 / (n : ℝ)) ≤ (M : ℝ) ^ 2 / r := by
      rw [eventually_atTop]; refine ⟨max 1 (max N N₁), fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      let cf : ℝ := cornerFreeNumber (Fin n → G); let cc : ℝ := cornerColoringNumber (Fin n → G)
      have hcc_pos : 0 < cc := lt_of_lt_of_le zero_lt_one
        (by dsimp [cc]; exact_mod_cast (one_le_cornerColoringNumber_and_le_card_sq _).1)
      have hcf_pos : 0 < cf := by linarith [hcf_ge1 n]
      have hpow_cc : (2 : ℝ) ^ (ε * (n : ℝ) - 3) < cc :=
        (Real.lt_logb_iff_rpow_lt (by norm_num) hcc_pos).mp (by
          linarith [hN n (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn),
            (evalNOFComplexity_le_two_add_clog (Fin n → G)).2])
      have hcf_le : cf ≤ 6 * ((n : ℝ) * (M : ℝ) ^ (2 * n) * Real.log (M : ℝ)) / cc := by
        rw [le_div_iff₀ hcc_pos, mul_comm]; dsimp [M, cf, cc]
        exact ((le_div_iff₀ hcf_pos).mp (prop12_upper G hn1 hG)).trans_eq (by ring)
      have hpow_split : (2 : ℝ) ^ (ε * (n : ℝ) - 3) = (r ^ n) ^ 2 / 8 := by
        rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; congr 1
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hcf_bound : cf ≤ ((M : ℝ) ^ 2 / r) ^ n := by
        have h1' := hcf_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (hpow_split ▸ hpow_cc.le))
        have hdiv : 48 * Real.log (M : ℝ) * (n : ℝ) * (M : ℝ) ^ (2 * n) / (r ^ n * r ^ n) ≤
            (M : ℝ) ^ (2 * n) / r ^ n := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right (hN₁ n (le_trans ((le_max_right _ _).trans
            (le_max_right _ _)) hn)) (by positivity : 0 ≤ (M : ℝ) ^ (2 * n) * r ^ n)]
        exact (h1'.trans_eq (by ring)).trans
          (hdiv.trans_eq (by rw [div_pow, ← pow_mul, mul_comm 2 n]))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hraise := Real.rpow_le_rpow (z := 1 / (n : ℝ)) hcf_pos.le hcf_bound (by positivity)
      rwa [← Real.rpow_natCast ((M : ℝ) ^ 2 / r) n, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hraise
    exact (le_of_tendsto (tendsto_cornerFreeNumber_pi_rpow G) hev_cf).trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [pow_pos (by positivity : (0 : ℝ) < M) 2]))
  tfae_finish

/-- Problem 1 (`\label{eq:main_question}`): specialization of `tfae_problem2_eval_corner_shannon`
to `G = ZMod 2` (`|G|^2 = 4`). -/
theorem tfae_problem1_zmodTwo :
    List.TFAE
      [ ∃ ε : ℝ, 0 < ε ∧
          ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ (evalNOFComplexity 3 (Fin n → ZMod 2) : ℝ),
        ∃ c : ℝ, c < (4 : ℝ) ∧
          ∃ C : ℝ, ∀ n : ℕ, (cornerFreeNumber (Fin n → ZMod 2) : ℝ) ≤ C * c ^ n,
        (cornerHypergraph (ZMod 2)).shannonCapacity < (4 : ℝ) ] := by
  have h := tfae_problem2_eval_corner_shannon (ZMod 2) (by decide)
  rw [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] at h; exact h

end Lemma13AndProblems

/-! ### 4. Lemma 18 (`\label{lem:cap-sets-corners}`) and Cap-Set Hypergraph -/

section Lemma14AndCapSet

/-- Maximum size `r_3(G)` of a `ThreeAPFree` subset of `G` (`a + c = b + b → a = b`). -/
noncomputable def threeAPFreeNumber (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset G, S.card = s ∧ ThreeAPFree (S : Set G)}

lemma threeAPFreeNumber_def (G : Type*) [AddCommGroup G] :
    threeAPFreeNumber G = sSup {s : ℕ | ∃ S : Finset G, S.card = s ∧ ThreeAPFree (S : Set G)} :=
  by rfl

/-- `r_3(G)` is attained by some finite `ThreeAPFree` subset, and `1 ≤ r_3(G)`. -/
theorem exists_threeAPFree_card_eq (G : Type*) [AddCommGroup G] [Finite G] :
    (∃ S : Finset G, S.card = threeAPFreeNumber G ∧ ThreeAPFree (S : Set G)) ∧
      1 ≤ threeAPFreeNumber G := by
  classical
  cases nonempty_fintype G
  have hbdd : BddAbove {s : ℕ | ∃ S : Finset G, S.card = s ∧ ThreeAPFree (S : Set G)} :=
    ⟨Fintype.card G, fun _ ⟨S, hcard, _⟩ ↦ hcard ▸ S.card_le_univ⟩
  have hne : {s : ℕ | ∃ S : Finset G, S.card = s ∧ ThreeAPFree (S : Set G)}.Nonempty :=
    ⟨1, {0}, Finset.card_singleton 0, by simp⟩
  exact ⟨Nat.sSup_mem hne hbdd, le_csSup hbdd ⟨{0}, Finset.card_singleton 0, by simp⟩⟩

/-- Paper's literal 3-AP-free predicate (L1060-1063): a set `S` contains no three-element
set `{x, x + \lambda, x + 2\lambda}` (`\lambda ≠ 0`, `2 • \lambda ≠ 0`). -/
def IsLiteralThreeAPFree {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ x d : G, d ≠ 0 → 2 • d ≠ 0 → x ∈ S → x + d ∈ S → x + 2 • d ∈ S → False

lemma isLiteralThreeAPFree_def {G : Type*} [AddCommGroup G] (S : Set G) :
    IsLiteralThreeAPFree S =
      ∀ x d : G, d ≠ 0 → 2 • d ≠ 0 → x ∈ S → x + d ∈ S → x + 2 • d ∈ S → False := by rfl

@[simp]
lemma isLiteralThreeAPFree_iff {G : Type*} [AddCommGroup G] {S : Set G} :
    IsLiteralThreeAPFree S ↔
      ∀ x d : G, d ≠ 0 → 2 • d ≠ 0 → x ∈ S → x + d ∈ S → x + 2 • d ∈ S → False := by rfl

/-- Maximum size `r_3^{\mathrm{lit}}(G)` under `IsLiteralThreeAPFree` (L1060-1063). -/
noncomputable def literalThreeAPFreeNumber (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset G, S.card = s ∧ IsLiteralThreeAPFree (S : Set G)}

lemma literalThreeAPFreeNumber_def (G : Type*) [AddCommGroup G] :
    literalThreeAPFreeNumber G =
      sSup {s : ℕ | ∃ S : Finset G, S.card = s ∧ IsLiteralThreeAPFree (S : Set G)} := by rfl

/-- In any group without `2`-torsion (`∀ d, 2 • d = 0 → d = 0`), `IsLiteralThreeAPFree`
coincides with Mathlib's `ThreeAPFree`. -/
theorem isLiteralThreeAPFree_iff_threeAPFree {G : Type*} [AddCommGroup G]
    (h2 : ∀ d : G, 2 • d = 0 → d = 0) {S : Set G} :
    IsLiteralThreeAPFree S ↔ ThreeAPFree S := by
  refine ⟨fun hlit a ha b hb c hc habc ↦ ?_, fun h3 x d hd _ hx hxd hx2d ↦
    hd (by simpa using (h3 hx hxd hx2d (by rw [two_nsmul]; abel)).symm)⟩
  by_contra hne; let d : G := b - a; have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have ha2d : a + 2 • d = c := by
    calc a + 2 • d = b + b - a := by rw [two_nsmul]; dsimp [d]; abel
      _ = c := by rw [← habc, add_sub_cancel_left]
  exact hlit a d hd0 (fun h0 ↦ hd0 (h2 d h0)) ha ((add_sub_cancel a b).symm ▸ hb) (ha2d.symm ▸ hc)

theorem literalThreeAPFreeNumber_eq_threeAPFreeNumber {G : Type*} [AddCommGroup G]
    (h2 : ∀ d : G, 2 • d = 0 → d = 0) :
    literalThreeAPFreeNumber G = threeAPFreeNumber G := by
  simp only [literalThreeAPFreeNumber_def, threeAPFreeNumber_def,
    isLiteralThreeAPFree_iff_threeAPFree h2]

private lemma cornerFreeNumber_zmodTwo_eq_two : cornerFreeNumber (Fin 1 → ZMod 2) = 2 := by
  classical
  have hge : 2 ≤ cornerFreeNumber (Fin 1 → ZMod 2) := by
    let S : Finset ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) := {(0, 0), (0, fun _ ↦ 1)}
    have hx : ∀ p ∈ (S : Set ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2))), p.1 = 0 := fun p hp ↦ by
      rcases (by simpa [S] using hp : p = (0, 0) ∨ p = (0, fun _ ↦ 1)) with rfl | rfl <;> rfl
    have hge' := DirectedHypergraph.card_le_indepNum (H := cornerHypergraph (Fin 1 → ZMod 2))
      (isIndepSet_cornerHypergraph_iff.mpr fun _ _ _ _ h ↦
        (hx _ h.fst_fst_mem).trans (hx _ h.snd_fst_mem).symm)
    rw [← cornerFreeNumber_eq_indepNum, Finset.card_pair (by decide)] at hge'; exact hge'
  have hle : cornerFreeNumber (Fin 1 → ZMod 2) ≤ 2 := by
    rw [cornerFreeNumber_pi_eq_indepNum_strongPow, DirectedHypergraph.indepNum_strongPow_one,
      cornerHypergraphZModTwoIso.indepNum_eq]
    by_contra hlt; push Not at hlt
    obtain ⟨S, _, hS⟩ := f2CornerHypergraphFin4.exists_isIndepSet_card_eq_indepNum (by decide)
    obtain ⟨e, he, hall⟩ := (by decide : ∀ T : Finset (Fin 4), 3 ≤ T.card →
      ∃ e ∈ ({![0, 2, 1], ![1, 3, 0], ![2, 0, 3], ![3, 1, 2]} : Finset (Fin 3 → Fin 4)),
        ∀ i, e i ∈ T) S (by omega)
    exact (DirectedHypergraph.isIndepSet_iff.mp hS e (by simpa using he)).elim
      fun _ h ↦ h (hall _)
  omega

/-- Counterexample for Lemma 18 (L1068): in characteristic `2` (`p = 2`, `n = 1`),
under `IsLiteralThreeAPFree`, `r_3^{\mathrm{lit}}(\mathbb{F}_2) = 2` so `2 * 2 = 4 > 2 =
r_{\angle}(\mathbb{F}_2)`, whereas under Mathlib's `ThreeAPFree`, `r_3(\mathbb{F}_2) = 1`. -/
theorem exists_counterexample_lem14_charTwo :
    literalThreeAPFreeNumber (Fin 1 → ZMod 2) = 2 ∧
    threeAPFreeNumber (Fin 1 → ZMod 2) = 1 ∧
    cornerFreeNumber (Fin 1 → ZMod 2) = 2 ∧
    cornerFreeNumber (Fin 1 → ZMod 2) < 2 ^ 1 * literalThreeAPFreeNumber (Fin 1 → ZMod 2) := by
  have hz2 : ∀ u : ZMod 2, 2 • u = 0 := fun u ↦ by fin_cases u <;> decide
  have huniv : IsLiteralThreeAPFree (Set.univ : Set (Fin 1 → ZMod 2)) :=
    fun _ d _ h2d _ _ _ ↦ h2d (funext fun i ↦ hz2 (d i))
  have huc : (Finset.univ : Finset (Fin 1 → ZMod 2)).card = 2 := by simp [ZMod.card]
  have hle : ∀ s ∈ {s : ℕ | ∃ S : Finset (Fin 1 → ZMod 2),
      S.card = s ∧ IsLiteralThreeAPFree (S : Set (Fin 1 → ZMod 2))}, s ≤ 2 :=
    fun _ ⟨S, hc, _⟩ ↦ hc ▸ S.card_le_univ.trans_eq huc
  have hlit : literalThreeAPFreeNumber (Fin 1 → ZMod 2) = 2 := by
    rw [literalThreeAPFreeNumber_def]
    exact le_antisymm (csSup_le ⟨2, Finset.univ, huc, by simpa using huniv⟩ hle)
      (le_csSup ⟨2, hle⟩ ⟨Finset.univ, huc, by simpa using huniv⟩)
  have h3ap : threeAPFreeNumber (Fin 1 → ZMod 2) = 1 := by
    obtain ⟨⟨S, hScard, hS⟩, h1⟩ := exists_threeAPFree_card_eq (Fin 1 → ZMod 2)
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hS ha hb ha
      (funext fun i ↦ by change a i + a i = b i + b i; rw [← two_nsmul, ← two_nsmul, hz2, hz2])
    omega
  exact ⟨hlit, h3ap, cornerFreeNumber_zmodTwo_eq_two,
    by rw [cornerFreeNumber_zmodTwo_eq_two, hlit]; decide⟩

/-- General Lemma 18 under Mathlib's `ThreeAPFree`: `|G| * r_3(G) ≤ r_{\angle}(G)`. -/
theorem card_mul_threeAPFreeNumber_le_cornerFreeNumber (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card G * threeAPFreeNumber G ≤ cornerFreeNumber G := by
  classical
  obtain ⟨⟨S, hScard, hS⟩, -⟩ := exists_threeAPFree_card_eq G
  let T : Finset (G × G) := Finset.univ.filter (fun p : G × G ↦ p.1 - p.2 ∈ S)
  have hTcard : T.card = Fintype.card G * S.card := by
    simpa [Finset.card_product] using Finset.card_bij (s := T)
      (t := (Finset.univ : Finset G) ×ˢ S) (fun p _ ↦ (p.2, p.1 - p.2))
      (fun _ hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ by
        have hy := congrArg Prod.fst h; have hx := congrArg Prod.snd h
        dsimp at hy hx; rw [hy] at hx; exact Prod.ext (sub_left_inj.mp hx) hy)
      (fun q hq ↦ ⟨(q.2 + q.1, q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hq).2⟩, by simp⟩)
  have hTcf : IsCornerFree (T : Set (G × G)) := fun x₁ y₁ x₂ y₂ hcor ↦ by
    have heq : (x₂ - y₁) + (x₁ - y₂) = (x₁ - y₁) + (x₁ - y₁) := by
      rw [show (x₂ - y₁) + (x₁ - y₂) = (x₂ + y₁) + x₁ - y₁ - y₁ - y₂ from by abel,
        ← hcor.add_eq_add]; abel
    exact (sub_left_inj.mp (hS (Finset.mem_filter.mp hcor.snd_fst_mem).2
      (Finset.mem_filter.mp hcor.fst_fst_mem).2
      (Finset.mem_filter.mp hcor.fst_snd_mem).2 heq)).symm
  rw [cornerFreeNumber_eq_indepNum, ← hScard, ← hTcard]
  exact DirectedHypergraph.card_le_indepNum (isIndepSet_cornerHypergraph_iff.mpr hTcf)

/-- Lemma 18 (`\label{lem:cap-sets-corners}`): for any odd prime `p` (`p ≠ 2`) and `n : ℕ`,
`p^n * r_3(\mathbb{F}_p^n) ≤ r_{\angle}(\mathbb{F}_p^n)`. -/
theorem lem14_cap_sets_corners {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (n : ℕ) :
    p ^ n * literalThreeAPFreeNumber (Fin n → ZMod p) ≤ cornerFreeNumber (Fin n → ZMod p) ∧
      p ^ n * threeAPFreeNumber (Fin n → ZMod p) ≤ cornerFreeNumber (Fin n → ZMod p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2z : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h0)) |>.resolve_left hp.ne_one)
  have h2 : ∀ d : Fin n → ZMod p, 2 • d = 0 → d = 0 := fun d hd ↦ funext fun i ↦
    (mul_eq_zero.mp (by simpa [two_nsmul, two_mul] using congrFun hd i)).resolve_left h2z
  have hmain := card_mul_threeAPFreeNumber_le_cornerFreeNumber (Fin n → ZMod p)
  rw [show Fintype.card (Fin n → ZMod p) = p ^ n by simp [ZMod.card]] at hmain
  exact ⟨literalThreeAPFreeNumber_eq_threeAPFreeNumber h2 ▸ hmain, hmain⟩

/-- Independent sets of `capSetHypergraph.strongPow n` coincide with cap sets
(`Finset.IsCapSet`) in `Fin n → ZMod 3`. -/
theorem isIndepSet_capSetHypergraph_strongPow_iff {n : ℕ} (S : Finset (Fin n → ZMod 3)) :
    (capSetHypergraph.strongPow n).IsIndepSet (S : Set (Fin n → ZMod 3)) ↔ S.IsCapSet := by
  have h3 : ∀ a b c : ZMod 3, a + b + c = 0 ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ (a = b ∧ b = c) := by
    decide
  have hinj : ∀ a b c : ZMod 3, Function.Injective ![a, b, c] ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    fun a b c ↦ ⟨fun h ↦ ⟨fun e ↦ absurd (@h 0 1 e) (by decide),
        fun e ↦ absurd (@h 0 2 e) (by decide), fun e ↦ absurd (@h 1 2 e) (by decide)⟩,
      fun ⟨_, _, _⟩ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hsupp : ∀ f : Fin 3 → ZMod 3, f ∈ capSetHypergraph.adjSupport ↔ f 0 + f 1 + f 2 = 0 := by
    intro f; have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
    rw [DirectedHypergraph.mem_adjSupport_iff, mem_capSetHypergraph_edges_iff]
    refine ⟨fun h ↦ h.elim (fun hi ↦ (h3 _ _ _).mpr (Or.inl ((hinj _ _ _).mp (hf ▸ hi))))
      (fun ⟨v, hv⟩ ↦ by subst hv; fin_cases v <;> decide), fun hs ↦ ((h3 _ _ _).mp hs).elim
      (fun hne ↦ Or.inl (hf ▸ (hinj _ _ _).mpr hne))
      fun ⟨h01, h12⟩ ↦ Or.inr ⟨f 0, by ext i; fin_cases i <;> simp [h01, h12]⟩⟩
  rw [DirectedHypergraph.isIndepSet_iff, Finset.isCapSet_iff]; constructor
  · intro hind x hx y hy z hz hxyz; by_contra hnot
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, ¬ (x j = y j ∧ y j = z j) := by
      by_contra hall; push Not at hall
      exact hnot ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    have hedge : ![x, y, z] ∈ (capSetHypergraph.strongPow n).edges := by
      rw [DirectedHypergraph.mem_strongPow_edges_iff]
      refine ⟨fun j ↦ (hsupp _).mpr (by simpa using congrFun hxyz j), j₀, ?_⟩
      rw [mem_capSetHypergraph_edges_iff]
      have hne := ((h3 (x j₀) (y j₀) (z j₀)).mp (congrFun hxyz j₀)).resolve_right hj₀
      exact (show (fun i : Fin 3 ↦ ![x, y, z] i j₀) = ![x j₀, y j₀, z j₀] from by
        ext i; fin_cases i <;> rfl) ▸ (hinj _ _ _).mpr hne
    obtain ⟨i, hi⟩ := hind ![x, y, z] hedge; fin_cases i <;> exact hi (by assumption)
  · intro hcap e he
    rw [DirectedHypergraph.mem_strongPow_edges_iff] at he; rcases he with ⟨hall, j₀, hj₀⟩
    by_contra hallS; push Not at hallS
    have heq := hcap _ (hallS 0) _ (hallS 1) _ (hallS 2)
      (by ext j; simpa using (hsupp _).mp (hall j))
    rw [mem_capSetHypergraph_edges_iff] at hj₀
    exact absurd (hj₀ (congrFun heq.1 j₀)) (by decide)

/-- Equivalence between `Finset.IsCapSet` and `ThreeAPFree` in `Fin n → ZMod 3`. -/
theorem isCapSet_iff_threeAPFree_set {n : ℕ} (S : Finset (Fin n → ZMod 3)) :
    S.IsCapSet ↔ ThreeAPFree (S : Set (Fin n → ZMod 3)) := by
  rw [Finset.isCapSet_iff_threeAPFree]
  refine ⟨fun h a ha b hb c hc habc ↦ (h a ha b hb c hc (by rw [two_nsmul]; exact habc)).1,
    fun h x hx y hy z hz hxz ↦ ?_⟩
  rw [two_nsmul] at hxz; have hxy := h hx hy hz hxz
  exact ⟨hxy, by subst hxy; exact add_left_cancel hxz.symm⟩

/-- L1085-1086 characterization: `\alpha(H_{\capset}^{\boxtimes n}) = r_3(\mathbb{F}_3^n)`. -/
theorem capSetHypergraph_strongPow_indepNum_eq (n : ℕ) :
    (capSetHypergraph.strongPow n).indepNum = threeAPFreeNumber (Fin n → ZMod 3) := by
  simp only [DirectedHypergraph.indepNum_def, threeAPFreeNumber_def,
    isIndepSet_capSetHypergraph_strongPow_iff, isCapSet_iff_threeAPFree_set]

/-- Elementary bounds `2^n ≤ r_3(\mathbb{F}_3^n) ≤ 3^n` (L1075). -/
theorem two_pow_le_threeAPFreeNumber_le_three_pow (n : ℕ) :
    2 ^ n ≤ threeAPFreeNumber (Fin n → ZMod 3) ∧ threeAPFreeNumber (Fin n → ZMod 3) ≤ 3 ^ n := by
  classical
  let S : Finset (Fin n → ZMod 3) := Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod 3)))
  have hScap : S.IsCapSet := fun x hx y hy z hz hxyz ↦ by
    simp only [S, Fintype.mem_piFinset] at hx hy hz
    have heq := fun i ↦ (by decide : ∀ a b c : ZMod 3, a ∈ ({0, 1} : Finset _) →
      b ∈ ({0, 1} : Finset _) → c ∈ ({0, 1} : Finset _) → a + b + c = 0 → a = b ∧ b = c)
      (x i) (y i) (z i) (hx i) (hy i) (hz i) (congrFun hxyz i)
    exact ⟨funext fun i ↦ (heq i).1, funext fun i ↦ (heq i).2⟩
  have hle : ∀ s ∈ {s : ℕ | ∃ T : Finset (Fin n → ZMod 3),
      T.card = s ∧ ThreeAPFree (T : Set (Fin n → ZMod 3))}, s ≤ 3 ^ n :=
    fun _ ⟨T, hc, _⟩ ↦ hc ▸ (T.card_le_univ.trans_eq (by simp [ZMod.card]))
  rw [threeAPFreeNumber_def]
  exact ⟨(by simp [S] : S.card = 2 ^ n) ▸ le_csSup ⟨3 ^ n, hle⟩
      ⟨S, rfl, (isCapSet_iff_threeAPFree_set S).mp hScap⟩,
    csSup_le ⟨0, ∅, Finset.card_empty, by simp⟩ hle⟩

end Lemma14AndCapSet

/-! ### 5. Bernoulli Alteration, Proposition 19 / Theorem 6, and Remark 20 / Theorem 7 -/

section ProbabilisticBounds

private noncomputable def bernoulliWeight {V : Type*} [Fintype V] (p : ℝ) (A : Finset V) : ℝ :=
  p ^ A.card * (1 - p) ^ (Fintype.card V - A.card)

private lemma one_le_logb_two {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.logb 2 (m : ℝ) :=
  (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm))

private lemma sum_bernoulliWeight_ite_subset {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset V) :
    (∑ A : Finset V, if S ⊆ A then bernoulliWeight p A else 0) = p ^ S.card := by
  rw [← Finset.sum_filter]
  have hbij : ∑ A ∈ Finset.univ.filter (S ⊆ ·), bernoulliWeight p A =
      ∑ B ∈ (Finset.univ \ S).powerset,
        p ^ S.card * (p ^ B.card * (1 - p) ^ ((Finset.univ \ S).card - B.card)) := by
    refine Finset.sum_bij' (fun A _ ↦ A \ S) (fun B _ ↦ S ∪ B)
      (fun _ h ↦ Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
      (fun _ hA ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hA).2)
      (fun _ hB ↦ Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun _ hxB hxS ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hB) hxB)).2 hxS).symm) fun A hA ↦ ?_
    have hadd : (A \ S).card + S.card = A.card := by
      simpa [Finset.inter_eq_right.mpr (Finset.mem_filter.mp hA).2] using
        Finset.card_sdiff_add_card_inter A S
    dsimp [bernoulliWeight]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, ← hadd, add_comm (A \ S).card S.card, pow_add,
      show Fintype.card V - (S.card + (A \ S).card) = Fintype.card V - A.card by omega,
      show Fintype.card V - S.card - (A \ S).card = Fintype.card V - A.card by omega]; ring
  rw [hbij, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

private lemma sum_bernoulliWeight_eq_one {V : Type*} [Fintype V] (p : ℝ) :
    ∑ A : Finset V, bernoulliWeight p A = 1 := by
  classical
  simpa using sum_bernoulliWeight_ite_subset (V := V) p ∅

private lemma sum_bernoulliWeight_mul_card {V : Type*} [Fintype V] (p : ℝ) :
    ∑ A : Finset V, bernoulliWeight p A * (A.card : ℝ) = (Fintype.card V : ℝ) * p := by
  classical
  have hcard : ∀ A : Finset V, bernoulliWeight p A * (A.card : ℝ) =
      ∑ v : V, if ({v} : Finset V) ⊆ A then bernoulliWeight p A else 0 := fun A ↦ by
    simp [Finset.singleton_subset_iff, mul_comm]
  simp_rw [hcard]; rw [Finset.sum_comm]; simp_rw [sum_bernoulliWeight_ite_subset p _]; simp

private lemma sum_bernoulliWeight_mul_badEdges {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (E : Finset (Fin m → V)) (hinj : ∀ e ∈ E, Function.Injective e) :
    ∑ A : Finset V, bernoulliWeight p A *
        ((E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card : ℝ) = (E.card : ℝ) * p ^ m := by
  have hbad : ∀ A : Finset V, bernoulliWeight p A *
      ((E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card : ℝ) =
      ∑ e ∈ E, if Finset.univ.image e ⊆ A then bernoulliWeight p A else 0 := fun A ↦ by
    simp [Finset.image_subset_iff, ← Finset.sum_filter, mul_comm]
  simp_rw [hbad]; rw [Finset.sum_comm, Finset.sum_congr rfl fun e he ↦ by
    rw [sum_bernoulliWeight_ite_subset, Finset.card_image_of_injective _ (hinj e he),
      Finset.card_univ, Fintype.card_fin]]
  simp

private lemma exists_indepSet_pruning {m : ℕ} (hm : 1 ≤ m) {V : Type*} [DecidableEq V]
    {H : DirectedHypergraph m V} (E : Finset (Fin m → V)) (hE : (E : Set (Fin m → V)) = H.edges)
    (A : Finset V) :
    ∃ S ⊆ A, H.IsIndepSet (S : Set V) ∧
      A.card ≤ S.card + (E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card := by
  let k : ℕ := (E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card
  induction hk : k using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases h0 : (E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card = 0
    · refine ⟨A, Finset.Subset.rfl, DirectedHypergraph.isIndepSet_iff.mpr fun e he ↦ ?_, by omega⟩
      by_contra hall; push Not at hall
      have hmem : e ∈ E.filter fun f ↦ ∀ i : Fin m, f i ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hE.symm ▸ he), hall⟩
      have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      let v0 : V := e ⟨0, hm⟩; let A' : Finset V := A.erase v0
      have he0 := (Finset.mem_filter.mp he).2 ⟨0, hm⟩
      have hsub : E.filter (fun f ↦ ∀ i : Fin m, f i ∈ A') ⊂
          E.filter (fun f ↦ ∀ i : Fin m, f i ∈ A) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hf ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hf).1,
            fun i ↦ Finset.erase_subset v0 A ((Finset.mem_filter.mp hf).2 i)⟩, ?_⟩
        intro heq; rw [← heq] at he
        exact Finset.notMem_erase v0 A ((Finset.mem_filter.mp he).2 ⟨0, hm⟩)
      obtain ⟨S, hSA', hS_ind, hS_card⟩ := ih _ (hk ▸ Finset.card_lt_card hsub) A' rfl
      have hA' : A'.card + 1 = A.card := Finset.card_erase_add_one he0
      have := Finset.card_lt_card hsub
      exact ⟨S, hSA'.trans (Finset.erase_subset v0 A), hS_ind, by omega⟩

private lemma indepNum_ge_bernoulli_alteration {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    {H : DirectedHypergraph m V} (E : Finset (Fin m → V))
    (hE : (E : Set (Fin m → V)) = H.edges) (hinj : ∀ e ∈ E, Function.Injective e)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Fintype.card V : ℝ) * p - (E.card : ℝ) * p ^ m ≤ (H.indepNum : ℝ) := by
  classical
  have hpoint : ∀ A : Finset V, (A.card : ℝ) -
      ((E.filter fun e ↦ ∀ i : Fin m, e i ∈ A).card : ℝ) ≤ (H.indepNum : ℝ) := fun A ↦ by
    obtain ⟨S, -, hS_ind, hS_card⟩ := exists_indepSet_pruning hm E hE A
    have := DirectedHypergraph.card_le_indepNum hS_ind; rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : A.card ≤ H.indepNum + (E.filter fun e ↦ ∀ i, e i ∈ A).card)
  have hw0 : ∀ A : Finset V, 0 ≤ bernoulliWeight p A := fun A ↦
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V))) fun A _ ↦
    mul_le_mul_of_nonneg_left (hpoint A) (hw0 A)
  simp_rw [mul_sub, Finset.sum_sub_distrib, sum_bernoulliWeight_mul_card,
    sum_bernoulliWeight_mul_badEdges p E hinj] at hsum
  rwa [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul] at hsum

private lemma multiCornerHypergraph_edges_card_and_inj {k : ℕ} (hk : 1 ≤ k) (H : Type*)
    [AddCommGroup H] [Fintype H] :
    ∃ E : Finset (Fin (k + 1) → Fin k → H),
      (E : Set (Fin (k + 1) → Fin k → H)) = (multiCornerHypergraph k H).edges ∧
      E.card = Fintype.card H ^ k * (Fintype.card H - 1) ∧ ∀ e ∈ E, Function.Injective e := by
  classical
  let E := Finset.univ.filter fun e : Fin (k + 1) → Fin k → H ↦
    e ∈ (multiCornerHypergraph k H).edges
  let f (p : (Fin k → H) × H) : Fin (k + 1) → Fin k → H :=
    Fin.cons p.1 (fun i j ↦ if j = i then p.1 j + p.2 else p.1 j)
  have hEeq : E = (Finset.univ ×ˢ (Finset.univ.erase (0 : H))).image f := by
    ext e; simp only [E, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, ne_eq, and_true, mem_multiCornerHypergraph_edges_iff,
      Prod.exists]
    exact ⟨fun ⟨x, d, hd, h⟩ ↦ ⟨x, d, hd, h.symm⟩, fun ⟨x, d, hd, h⟩ ↦ ⟨x, d, hd, h.symm⟩⟩
  have hfinj : Function.Injective f := fun p q h ↦ by
    have h0 : p.1 = q.1 := by simpa [f] using congrFun h 0
    have h1 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, hk⟩
    simp only [f, show (⟨1, by omega⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).succ from rfl,
      Fin.cons_succ, ite_true, h0, add_right_inj] at h1
    exact Prod.ext h0 h1
  refine ⟨E, by ext; simp [E], by rw [hEeq, Finset.card_image_of_injective _ hfinj]; simp, ?_⟩
  intro e he a b hab
  rcases mem_multiCornerHypergraph_edges_iff.mp (Finset.mem_filter.mp he).2 with ⟨x, d, hd, rfl⟩
  refine Fin.cases ?_ (fun i₁ ↦ ?_) a hab <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) b <;> intro h0
  · rfl
  · exact absurd (by simpa using congrFun h0 i₂) hd
  · exact absurd (by simpa using congrFun h0 i₁) hd
  · by_cases h12 : i₁ = i₂ <;>
      [rw [h12]; exact absurd (by simpa [h12] using congrFun h0 i₁) hd]

/-- Exact probabilistic alteration lower bound for `r_{k, \angle}(H)` (`k ≥ 1`, `2 ≤ |H|`):
`k * |H|^k / ((k + 1) * ((k + 1) * (|H| - 1))^{1/k}) ≤ r_{k, \angle}(H)`. -/
theorem multiCornerFreeNumber_prob_lower_exact {k : ℕ} (hk : 1 ≤ k) (H : Type*)
    [AddCommGroup H] [Fintype H] (hH : 2 ≤ Fintype.card H) :
    (k : ℝ) * (Fintype.card H : ℝ) ^ k /
        ((k + 1 : ℝ) * ((k + 1 : ℝ) * ((Fintype.card H : ℝ) - 1)) ^ (1 / (k : ℝ))) ≤
      (multiCornerFreeNumber k H : ℝ) := by
  classical
  obtain ⟨E, hE, hEcard, hinj⟩ := multiCornerHypergraph_edges_card_and_inj hk H
  let N : ℕ := Fintype.card H; have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hH
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let base : ℝ := (k + 1 : ℝ) * ((N : ℝ) - 1); let p : ℝ := base ^ (-(1 / (k : ℝ)))
  have hbase1 : (1 : ℝ) ≤ base := by
    dsimp [base]; nlinarith [(by exact_mod_cast (by omega : 2 ≤ k + 1) : (2 : ℝ) ≤ k + 1)]
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase1 (neg_nonpos.mpr (by positivity))
  have hpk : p ^ k = 1 / base := by
    dsimp [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), neg_mul,
      one_div_mul_cancel hk_pos.ne', Real.rpow_neg_one, one_div]
  have halt := indepNum_ge_bernoulli_alteration (by omega : 1 ≤ k + 1) E hE hinj
    (Real.rpow_nonneg (by linarith) _) hp1
  rw [← multiCornerFreeNumber_eq_indepNum, show Fintype.card (Fin k → H) = N ^ k by simp [N],
    Nat.cast_pow, show (E.card : ℝ) = (N : ℝ) ^ k * ((N : ℝ) - 1) by
      rw [hEcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]]
    at halt
  have hcalc : (N : ℝ) ^ k * p - (N : ℝ) ^ k * ((N : ℝ) - 1) * p ^ (k + 1) =
      (k : ℝ) * (N : ℝ) ^ k / ((k + 1 : ℝ) * base ^ (1 / (k : ℝ))) := by
    rw [pow_succ, mul_comm (p ^ k) p, hpk, show p = 1 / base ^ (1 / (k : ℝ)) by
      dsimp [p]; rw [Real.rpow_neg (by linarith), inv_eq_one_div]]; dsimp [base]
    have : (N : ℝ) - 1 ≠ 0 := by linarith
    have : ((k + 1 : ℝ) * ((N : ℝ) - 1)) ^ (1 / (k : ℝ)) ≠ 0 := by positivity
    field_simp; ring
  exact hcalc ▸ halt

/-- Remark 20 `n`-level lower bound (L1131): for `k ≥ 1`, `n ≥ 1`, `|G| ≥ 2`,
`k * |G|^{kn} / (|G|^{n/k} * (k + 1)^{(k+1)/k}) ≤ r_{k, \angle}(G^n)`. -/
theorem rem16_multiCornerFreeNumber_lower {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] {n : ℕ} (hn : 1 ≤ n) (hG : 2 ≤ Fintype.card G) :
    (k : ℝ) * (Fintype.card G : ℝ) ^ (k * n) /
        ((Fintype.card G : ℝ) ^ ((n : ℝ) / (k : ℝ)) *
          (k + 1 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))) ≤
      (multiCornerFreeNumber k (Fin n → G) : ℝ) := by
  let M : ℝ := Fintype.card G
  have hcard : Fintype.card (Fin n → G) = Fintype.card G ^ n := by simp
  have hN2 : 2 ≤ Fintype.card (Fin n → G) := hcard ▸
    (le_self_pow₀ (by omega : 1 ≤ Fintype.card G) (by omega : n ≠ 0)).trans' hG
  have h := multiCornerFreeNumber_prob_lower_exact hk (Fin n → G) hN2
  rw [hcard] at h; push_cast at h
  rw [show (M ^ n) ^ k = M ^ (k * n) by rw [← pow_mul, mul_comm]] at h
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr Fintype.card_pos
  have hMn2 : (2 : ℝ) ≤ M ^ n := by dsimp [M]; exact_mod_cast (hcard ▸ hN2)
  have hsub_pos' : 0 < (k + 1 : ℝ) * (M ^ n - 1) := by nlinarith
  have hle_prod : (k + 1 : ℝ) * (M ^ n - 1) ≤ (k + 1 : ℝ) * M ^ n := by nlinarith
  have hrpow : ((k + 1 : ℝ) * (M ^ n - 1)) ^ (1 / (k : ℝ)) ≤
      (k + 1 : ℝ) ^ (1 / (k : ℝ)) * M ^ ((n : ℝ) / (k : ℝ)) :=
    (Real.rpow_le_rpow hsub_pos'.le hle_prod (by positivity)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M n,
        ← Real.rpow_mul hM_pos.le, mul_one_div])
  have hk1_eq : (k + 1 : ℝ) * (k + 1 : ℝ) ^ (1 / (k : ℝ)) =
      (k + 1 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (k + 1 : ℝ)]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < k + 1)]; congr 1; field_simp
  exact (div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hsub_pos' _))
    ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
      (by rw [← mul_assoc, hk1_eq, mul_comm]))).trans h

/-- Theorem 7 bullet 1 (L506, L1133): for every `k ≥ 1` and finite abelian group `G`,
`|G|^{k - 1/k} ≤ \Theta(H_{k, \cor, G})`. -/
theorem thm5_shannonCapacity_lower {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] :
    (Fintype.card G : ℝ) ^ ((k : ℝ) - 1 / (k : ℝ)) ≤
      (multiCornerHypergraph k G).shannonCapacity := by
  by_cases hG : Fintype.card G ≤ 1
  · have hG1 : Fintype.card G = 1 := by have := Fintype.card_pos (α := G); omega
    rw [hG1, Nat.cast_one, Real.one_rpow]
    exact one_le_shannonCapacity_of_nonempty (multiCornerHypergraph k G) (by
      rw [← multiCornerFreeNumber_pi_eq_indepNum_strongPow hk]
      exact (one_le_multiCornerFreeNumber_and_le_card_pow hk (Fin 1 → G)).1)
  · let M : ℕ := Fintype.card G; let c₀ : ℝ := (k : ℝ) / (k + 1 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))
    have ⟨hc₀_pos, hM_pos⟩ : 0 < c₀ ∧ (0 : ℝ) < (M : ℝ) := ⟨by positivity, by positivity⟩
    have hev : ∀ᶠ n : ℕ in atTop, c₀ ^ (1 / (n : ℝ)) * (M : ℝ) ^ ((k : ℝ) - 1 / (k : ℝ)) ≤
        (((multiCornerHypergraph k G).strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ)) := by
      rw [eventually_atTop]; refine ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlow := rem16_multiCornerFreeNumber_lower hk G hn (by omega)
      rw [multiCornerFreeNumber_pi_eq_indepNum_strongPow hk] at hlow
      have hMn : (M : ℝ) ^ (k * n) / (M : ℝ) ^ ((n : ℝ) / (k : ℝ)) =
          (M : ℝ) ^ (((k : ℝ) - 1 / (k : ℝ)) * (n : ℝ)) := by
        rw [← Real.rpow_natCast (M : ℝ) (k * n), ← Real.rpow_sub hM_pos]; congr 1; push_cast; ring
      rw [show (k : ℝ) * (M : ℝ) ^ (k * n) /
          ((M : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (k + 1 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))) =
          c₀ * (M : ℝ) ^ (((k : ℝ) - 1 / (k : ℝ)) * (n : ℝ)) by
        dsimp [c₀]; rw [← hMn]; ring] at hlow
      have hLHS : (c₀ * (M : ℝ) ^ (((k : ℝ) - 1 / (k : ℝ)) * (n : ℝ))) ^ (1 / (n : ℝ)) =
          c₀ ^ (1 / (n : ℝ)) * (M : ℝ) ^ ((k : ℝ) - 1 / (k : ℝ)) := by
        rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul hM_pos.le]
        congr 2; field_simp [hn_pos.ne']
      exact hLHS ▸ Real.rpow_le_rpow (by positivity) hlow (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    exact le_of_tendsto_of_tendsto (by simpa using ((tendsto_const_nhds (x := c₀)).rpow
        (tendsto_const_div_atTop_nhds_zero_nat 1) (Or.inl hc₀_pos.ne')).mul_const _)
      (tendsto_indepNum_strongPow_rpow (by omega) (multiCornerHypergraph k G)) hev

/-- Proposition 19 `n`-level bound (`\label{prop:simple_lowerbound}`, L1112): for `n ≥ 1` and
`|G| ≥ 2`, `2 * |G|^{2n} / (3 * \sqrt{3 * (|G|^n - 1)}) ≤ r_{\angle}(G^n)`. -/
theorem prop15_cornerFreeNumber_lower (G : Type*) [AddCommGroup G] [Fintype G] {n : ℕ}
    (hn : 1 ≤ n) (hG : 2 ≤ Fintype.card G) :
    2 * (Fintype.card G : ℝ) ^ (2 * n) /
        (3 * Real.sqrt (3 * ((Fintype.card G : ℝ) ^ n - 1))) ≤
      (cornerFreeNumber (Fin n → G) : ℝ) := by
  have hN2 : 2 ≤ Fintype.card (Fin n → G) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact (le_self_pow₀ (by omega : 1 ≤ Fintype.card G) (by omega : n ≠ 0)).trans' hG
  have h := multiCornerFreeNumber_prob_lower_exact (k := 2) (by decide) (Fin n → G) hN2
  rw [← cornerFreeNumber_eq_multiCornerFreeNumber_two, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, show ((Fintype.card G : ℝ) ^ n) ^ 2 = (Fintype.card G : ℝ) ^ (2 * n) by
      rw [← pow_mul, mul_comm], show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  simpa using h

/-- Proposition 19 (`\label{prop:simple_lowerbound}`): for every finite abelian group `G`,
`|G|^{3/2} ≤ \Theta(H_{\cor, G})`. -/
theorem prop15_simple_lowerbound (G : Type*) [AddCommGroup G] [Fintype G] :
    (Fintype.card G : ℝ) ^ (3 / 2 : ℝ) ≤ (cornerHypergraph G).shannonCapacity := by
  rw [(cornerHypergraphIsoMultiTwo G).shannonCapacity_eq]
  simpa [show (2 : ℝ) - (2 : ℝ)⁻¹ = 3 / 2 by norm_num] using
    thm5_shannonCapacity_lower (k := 2) (by decide) G

/-- Explicit L1135 upper bound on `(k + 1)`-player `Eval_{G^n}` complexity (`k ≥ 1`, `n ≥ 1`,
`|G| ≥ 2`). -/
theorem rem16_evalNOFComplexity_explicit {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] {n : ℕ} (hn : 1 ≤ n) (hG : 2 ≤ Fintype.card G) :
    (evalNOFComplexity (k + 1) (Fin n → G) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G : ℝ) + Real.logb 2 (n : ℝ) +
        Real.logb 2 (Real.logb 2 (Fintype.card G : ℝ)) +
        (1 + 1 / (k : ℝ)) * Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) + 3 := by
  let M : ℕ := Fintype.card G
  have ⟨hMpos, hn_pos, hk_pos⟩ : (0 : ℝ) < (M : ℝ) ∧ (0 : ℝ) < n ∧ (0 : ℝ) < k :=
    ⟨by positivity, Nat.cast_pos.mpr hn, Nat.cast_pos.mpr hk⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM1 : 1 ≤ Real.logb 2 (M : ℝ) := one_le_logb_two hG
  have hcc_pos : 1 ≤ multiCornerColoringNumber k (Fin n → G) :=
    (exists_multiCornerColoring_and_bounds hk (Fin n → G)).2.1
  have hD_lt := cast_lt_add_one_add_logb
    (evalNOFComplexity_le_add_clog_multiCornerColoringNumber hk (Fin n → G)) hcc_pos
  let denom : ℝ := (M : ℝ) ^ ((n : ℝ) / (k : ℝ)) * (k + 1 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))
  have hc_le : (multiCornerColoringNumber k (Fin n → G) : ℝ) ≤
      (3 * Real.log 2) * Real.logb 2 (M : ℝ) * (n : ℝ) * denom := by
    have hdiv := div_le_div_of_nonneg_left
      (a := 3 * ((n : ℝ) * (k : ℝ) * (M : ℝ) ^ (k * n) * Real.log (M : ℝ)))
      (by positivity) (by positivity : 0 < (k : ℝ) * (M : ℝ) ^ (k * n) / denom)
      (rem16_multiCornerFreeNumber_lower hk G hn hG)
    refine (multiCornerColoringNumber_covering_upper hk G hn hG).trans (hdiv.trans_eq ?_)
    rw [show Real.log (M : ℝ) = Real.log 2 * Real.logb 2 (M : ℝ) by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']]
    have hMk : (M : ℝ) ^ (k * n) ≠ 0 := pow_ne_zero _ hMpos.ne'; field_simp [hk_pos.ne', hMk]
  have hlog_cc :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hcc_pos) hc_le
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hn_pos.ne',
    Real.logb_mul (by positivity) (by linarith : 0 < Real.logb 2 (M : ℝ)).ne',
    show Real.logb 2 denom = (n : ℝ) / (k : ℝ) * Real.logb 2 (M : ℝ) +
      (1 + 1 / (k : ℝ)) * Real.logb 2 ((k : ℝ) + 1) by
      dsimp [denom]; rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos hMpos,
        Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      congr 2; field_simp] at hlog_cc
  linarith [(Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr
    (by linarith [log_two_lt_one, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] :
      3 * Real.log 2 < (2 : ℝ) ^ (2 : ℝ))]

private lemma logb_add_const_le_mul_log {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    Real.logb 2 (n : ℝ) + c ≤ ((1 + max c 0) / Real.log 2) * Real.log (n : ℝ) := by
  have hc := (le_max_left c 0).trans (le_mul_of_one_le_right (le_max_right _ _)
    (one_le_logb_two hn))
  rw [show ((1 + max c 0) / Real.log 2) * Real.log (n : ℝ) =
    Real.logb 2 (n : ℝ) + max c 0 * Real.logb 2 (n : ℝ) by rw [Real.logb]; ring]
  linarith

private lemma evalNOFComplexity_prob_upper {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G]
    [Fintype G] :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (evalNOFComplexity (k + 1) (Fin n → G) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G : ℝ) + C * Real.log (n : ℝ) := by
  by_cases hG : Fintype.card G ≤ 1
  · have hG1 : Fintype.card G = 1 := by have := Fintype.card_pos (α := G); omega
    exact ⟨0, fun n _ ↦ by
      rw [evalNOFComplexity_eq_zero_of_card_le_one (k + 1) n G hG, hG1]; simp⟩
  · let c0 : ℝ := Real.logb 2 (Real.logb 2 (Fintype.card G : ℝ)) +
      (1 + 1 / (k : ℝ)) * Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) + 3
    refine ⟨(1 + max c0 0) / Real.log 2, fun n hn ↦ ?_⟩
    linarith [rem16_evalNOFComplexity_explicit hk G (n := n) (by omega) (by omega),
      logb_add_const_le_mul_log hn c0]

/-- Theorem 6 (`\label{th:prob-intro}`, L488-495): probabilistic lower and upper bounds for any
finite abelian group `G`. -/
theorem thm4_prob_intro (G : Type*) [AddCommGroup G] [Fintype G] :
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (evalNOFComplexity 3 (Fin n → G) : ℝ) ≤
        (Real.logb 2 (Fintype.card G : ℝ) / 2) * (n : ℝ) + C * Real.log (n : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ((Fintype.card G : ℝ) ^ (3 / 2 : ℝ)) ^ n / C ≤ (cornerFreeNumber (Fin n → G) : ℝ)) ∧
    (Fintype.card G : ℝ) ^ (3 / 2 : ℝ) ≤ (cornerHypergraph G).shannonCapacity := by
  refine ⟨?_, ?_, prop15_simple_lowerbound G⟩
  · obtain ⟨C, hC⟩ := evalNOFComplexity_prob_upper (k := 2) (by decide) G
    exact ⟨C, fun n hn ↦ (hC n hn).trans_eq (by push_cast; ring)⟩
  · let C : ℝ := 3 * Real.sqrt 3 / 2
    have hC1 : 1 ≤ C := by dsimp [C]; linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
    refine ⟨C, by positivity, fun n ↦ ?_⟩
    by_cases hcard1 : Fintype.card G ≤ 1 ∨ n = 0
    · have hpow : ((Fintype.card G : ℝ) ^ (3 / 2 : ℝ)) ^ n = 1 := by
        rcases hcard1 with hG | rfl
        · simp [(by have := Fintype.card_pos (α := G); omega : Fintype.card G = 1)]
        · simp
      rw [hpow]
      exact ((div_le_one (by positivity)).mpr hC1).trans
        (by exact_mod_cast (one_le_cornerFreeNumber_and_le_card_sq (Fin n → G)).1)
    · have ⟨hG2, hn0⟩ : 2 ≤ Fintype.card G ∧ 1 ≤ n := by
        have := Fintype.card_pos (α := G); omega
      let M : ℝ := Fintype.card G
      have hMn2 : (2 : ℝ) ≤ M ^ n := by
        dsimp [M]; exact_mod_cast (le_self_pow₀
          (by omega : 1 ≤ Fintype.card G) (by omega)).trans' hG2
      have hsqrt : Real.sqrt (3 * (M ^ n - 1)) ≤ Real.sqrt 3 * M ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num)]
        refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (by linarith)).trans_eq ?_)
          (Real.sqrt_nonneg _)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hpow_eq : (M ^ (3 / 2 : ℝ)) ^ n * M ^ ((n : ℝ) / 2) = M ^ (2 * n) := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity), ← Real.rpow_natCast _ (2 * n)]
        congr 1; push_cast; ring
      have h3 : 3 * Real.sqrt (3 * (M ^ n - 1)) ≤ 2 * C * M ^ ((n : ℝ) / 2) := by
        dsimp [C]; linarith [hsqrt]
      refine le_trans ?_ (prop15_cornerFreeNumber_lower G hn0 hG2)
      rw [div_le_div_iff₀ (by positivity)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by
        change (M ^ (3 / 2 : ℝ)) ^ n * (2 * C * M ^ ((n : ℝ) / 2)) = 2 * M ^ (2 * n) * C
        rw [← hpow_eq]; ring)

/-- Theorem 7 (`\label{th:prob-higher-intro}`, L504-509, and L1137 sublinear corollary). -/
theorem thm5_prob_higher_intro :
    (∀ {k : ℕ}, 1 ≤ k → ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      (Fintype.card G : ℝ) ^ ((k : ℝ) - 1 / (k : ℝ)) ≤
        (multiCornerHypergraph k G).shannonCapacity) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (evalNOFComplexity (k + 1) (Fin n → G) : ℝ) ≤
        (n : ℝ) / (k : ℝ) * Real.logb 2 (Fintype.card G : ℝ) + C * Real.log (n : ℝ) + (k : ℝ)) ∧
    (∀ (G : Type*) [AddCommGroup G] [Fintype G],
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        (evalNOFComplexity (Nat.clog 2 n + 1) (Fin n → G) : ℝ) ≤
          (n : ℝ) / Real.logb 2 (n : ℝ) * Real.logb 2 (Fintype.card G : ℝ) +
            C * Real.log (n : ℝ)) := by
  refine ⟨fun hk G _ _ ↦ thm5_shannonCapacity_lower hk G, fun hk G _ _ ↦ ?_, fun G _ _ ↦ ?_⟩
  · obtain ⟨C, hC⟩ := evalNOFComplexity_prob_upper hk G
    exact ⟨C, fun n hn ↦ le_add_of_le_of_nonneg (hC n hn) (Nat.cast_nonneg _)⟩
  · by_cases hG : Fintype.card G ≤ 1
    · have hG1 : Fintype.card G = 1 := by have := Fintype.card_pos (α := G); omega
      exact ⟨0, fun n _ ↦ by
        rw [evalNOFComplexity_eq_zero_of_card_le_one (Nat.clog 2 n + 1) n G hG, hG1]; simp⟩
    · let M : ℝ := Fintype.card G; let cM : ℝ := max (Real.logb 2 (Real.logb 2 M)) 0 + 6
      refine ⟨(4 + cM) / Real.log 2, fun n hn ↦ ?_⟩
      let k : ℕ := Nat.clog 2 n; have hk1 : 1 ≤ k := Nat.clog_pos (by decide) hn
      have hrem := rem16_evalNOFComplexity_explicit hk1 G (n := n) (by omega) (by omega)
      have hk_ge : Real.logb 2 (n : ℝ) ≤ (k : ℝ) :=
        (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
          (by rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog (by decide) n)
      have hk_le : (k : ℝ) < 1 + Real.logb 2 (n : ℝ) := clog_two_lt_one_add_logb (by omega)
      have hlogn_ge : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
      have hdiv_le : (n : ℝ) / (k : ℝ) * Real.logb 2 M ≤
          (n : ℝ) / Real.logb 2 (n : ℝ) * Real.logb 2 M := by
        gcongr
        exact Real.logb_nonneg (by norm_num) (by dsimp [M]; exact_mod_cast Fintype.card_pos)
      have h1 : (1 + 1 / (k : ℝ)) * Real.logb 2 ((k : ℝ) + 1) ≤ 2 * (k : ℝ) := mul_le_mul
        (by linarith [div_le_one_of_le₀ (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) (by positivity)])
        ((Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
          (by rw [Real.rpow_natCast]; exact_mod_cast add_one_le_two_pow_of_pos hk1))
        (Real.logb_nonneg (by norm_num) (by linarith)) (by norm_num)
      have h2 : Real.logb 2 (Real.logb 2 M) + 3 ≤ cM - 3 := by
        dsimp [cM]; linarith [le_max_left (Real.logb 2 (Real.logb 2 M)) 0]
      have hcM : 0 ≤ cM := by dsimp [cM]; positivity
      have htail : Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 M) +
          (1 + 1 / (k : ℝ)) * Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) + 3 ≤
          (4 + cM) * Real.logb 2 (n : ℝ) := by nlinarith
      rw [show (4 + cM) / Real.log 2 * Real.log (n : ℝ) = (4 + cM) * Real.logb 2 (n : ℝ) by
        rw [Real.logb]; ring]; linarith

/-- Counterexample for Remark 20 (L1127): the missing exponent `k` in `|G|^n` fails
already at `k = 3`, `G = ZMod 2`, `n = 1`, and for every `c : ℝ` at large `n`. -/
theorem exists_counterexample_rem16_missing_k :
    ((1 : ℝ) * 3 * (Fintype.card (ZMod 2) : ℝ) ^ 1 * Real.log (Fintype.card (ZMod 2))) /
        (multiCornerFreeNumber 3 (Fin 1 → ZMod 2) : ℝ) <
      (multiCornerColoringNumber 3 (Fin 1 → ZMod 2) : ℝ) ∧
    ∀ c : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      c * ((n : ℝ) * 3 * (Fintype.card (ZMod 2) : ℝ) ^ n * Real.log (Fintype.card (ZMod 2))) /
        (multiCornerFreeNumber 3 (Fin n → ZMod 2) : ℝ) <
      (multiCornerColoringNumber 3 (Fin n → ZMod 2) : ℝ) := by
  have hr_pos : ∀ n : ℕ, (0 : ℝ) < (multiCornerFreeNumber 3 (Fin n → ZMod 2) : ℝ) := fun n ↦ by
    exact_mod_cast (one_le_multiCornerFreeNumber_and_le_card_pow (k := 3) (by decide) _).1
  have hlow_n : ∀ n : ℕ, (2 : ℝ) ^ (3 * n) / (multiCornerFreeNumber 3 (Fin n → ZMod 2) : ℝ) ≤
      (multiCornerColoringNumber 3 (Fin n → ZMod 2) : ℝ) := fun n ↦ by
    rw [div_le_iff₀ (hr_pos n)]
    have hnat :=
      card_pow_le_multiCornerFreeNumber_mul_coloring (k := 3) (by decide) (Fin n → ZMod 2)
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm n 3] at hnat
    exact_mod_cast hnat.trans_eq (Nat.mul_comm _ _)
  refine ⟨?_, fun c ↦ ?_⟩
  · have hlt : (1 : ℝ) * 3 * (Fintype.card (ZMod 2) : ℝ) ^ 1 * Real.log (Fintype.card (ZMod 2)) <
        (2 : ℝ) ^ (3 * 1) := by rw [ZMod.card]; norm_num; linarith [log_two_lt_one]
    exact (div_lt_div_of_pos_right hlt (hr_pos 1)).trans_le (hlow_n 1)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_const_mul_le_rpow (max c 0 * 3 * Real.log 2 + 1) 4 (by norm_num))
    let m : ℕ := max 1 N
    refine ⟨m, le_max_left _ _, (div_lt_div_of_pos_right ?_ (hr_pos m)).trans_le (hlow_n m)⟩
    rw [ZMod.card, Nat.cast_ofNat]; have hn_le := hN m (le_max_right _ _)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 1 N
    have hcm : c * (3 * Real.log 2 * (m : ℝ)) ≤ max c 0 * (3 * Real.log 2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left c 0)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (by positivity))
    have hstrict : c * (m : ℝ) * 3 * Real.log 2 < (4 : ℝ) ^ m := by linarith
    have hpow : (4 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
    exact (by ring : c * ((m : ℝ) * 3 * (2 : ℝ) ^ m * Real.log 2) =
      (c * (m : ℝ) * 3 * Real.log 2) * (2 : ℝ) ^ m).trans_lt
      ((mul_lt_mul_of_pos_right hstrict (by positivity)).trans_eq hpow)

end ProbabilisticBounds

end Papers.arxiv_2111_08262
