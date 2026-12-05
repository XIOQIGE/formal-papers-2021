module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cem M. Unsal, A. Yavuz Oruc, "Faster
   Quantum Concentration via Grover's Search", arXiv:2103.09818,
   https://arxiv.org/abs/2103.09818. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09818.ClassicalRouting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Regular Fat-and-Slim Concentrator Routing: Case (a)

This module formalizes the heavy-section dichotomy and Case (a) of Algorithm 3
(`\label{alg:classicalRegular}`, lines 9–16, `main.tex:388-412, 435-443, 526-554`) of
Cem M. Unsal and A. Yavuz Oruc, *Faster Quantum Concentration via Grover's Search*
(`arXiv:2103.09818`).

## Main definitions

- `Papers.arxiv_2103_09818.outputBlockList`: ordered duplicate-free list of outputs in `U_j`.
- `Papers.arxiv_2103_09818.regularListInputs`: finset of inputs encoded by section lists
  `R : Fin p → List (Fin m)`.
- `Papers.arxiv_2103_09818.routeRegularCaseA`: Case (a) 5-step pairing when some section
  `j₀` has strictly more than `m - m / p` active inputs (`p ≥ 3, p ∣ m`).

## Main results

- `Papers.arxiv_2103_09818.unique_heavy_section`: at most one section `j` can satisfy
  `|R_j| > m - m / p` for any `p ≥ 2` (`main.tex:391-395`).
- `Papers.arxiv_2103_09818.routeRegularCaseA_spec`: correctness (valid matching of all `m`
  active inputs) and `O(m)` step bound (`≤ 4 * m`) for Case (a).
-/

public section

namespace Papers.arxiv_2103_09818

open Finset

/-! ### Output blocks, section input sets, and flatMap helpers -/

/-- The ordered list of outputs in block `U_j` (`main.tex:167-168`). -/
def outputBlockList (p m : ℕ) (j : Fin p) : List (Fin m) :=
  (List.finRange m).filter fun z ↦ z.val / (m / p) = j.val

theorem mem_outputBlockList (p m : ℕ) (j : Fin p) (z : Fin m) :
    z ∈ outputBlockList p m j ↔ z.val / (m / p) = j.val := by
  simp [outputBlockList]

theorem nodup_outputBlockList (p m : ℕ) (j : Fin p) : (outputBlockList p m j).Nodup :=
  (List.nodup_finRange m).filter _

theorem toFinset_outputBlockList (p m : ℕ) (j : Fin p) :
    (outputBlockList p m j).toFinset = regularOutputBlock p m j := by
  ext z
  rw [List.mem_toFinset, mem_outputBlockList, mem_regularOutputBlock]

theorem length_outputBlockList {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) (j : Fin p) :
    (outputBlockList p m j).length = m / p := by
  rw [← List.toFinset_card_of_nodup (nodup_outputBlockList p m j),
    toFinset_outputBlockList, card_regularOutputBlock hp hpm j]

/-- The set of all active inputs encoded by section lists `R : Fin p → List (Fin m)`. -/
@[expose] def regularListInputs {p m : ℕ} (R : Fin p → List (Fin m)) : Finset (Fin (p * m)) :=
  Finset.univ.biUnion fun j : Fin p ↦
    (R j).toFinset.map ⟨fun k ↦ regularInput p m j k, fun _ _ h ↦ (regularInput_inj h).2⟩

theorem mem_regularListInputs {p m : ℕ} (R : Fin p → List (Fin m)) (u : Fin (p * m)) :
    u ∈ regularListInputs R ↔ ∃ j : Fin p, ∃ k ∈ R j, regularInput p m j k = u := by
  simp only [regularListInputs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    List.mem_toFinset]
  constructor
  · rintro ⟨j, k, hk, rfl⟩; exact ⟨j, k, hk, rfl⟩
  · rintro ⟨j, k, hk, rfl⟩; exact ⟨j, k, hk, rfl⟩

theorem length_flatMap_finRange_filter {α : Type*} {p : ℕ} (P : Fin p → Bool) (f : Fin p → List α) :
    (((List.finRange p).filter P).flatMap f).length =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ P j = true), (f j).length := by
  rw [List.length_flatMap]
  have hnodup : ((List.finRange p).filter P).Nodup := (List.nodup_finRange p).filter _
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext j
  simp

theorem nodup_flatMap_sections {p m : ℕ} (R : Fin p → List (Fin m))
    (hnodup : ∀ j, (R j).Nodup) (ls : List (Fin p)) (hls : ls.Nodup) :
    (ls.flatMap fun j ↦ (R j).map fun k ↦ (j, k)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ (hnodup j).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine hls.imp_of_mem fun {j₁ j₂} _ _ hne ↦ ?_
  intro x hx₁ hx₂
  rcases List.mem_map.mp hx₁ with ⟨k₁, _, rfl⟩
  rcases List.mem_map.mp hx₂ with ⟨k₂, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

theorem nodup_flatMap_outputBlocks {p m : ℕ} (ls : List (Fin p)) (hls : ls.Nodup) :
    (ls.flatMap (outputBlockList p m)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ nodup_outputBlockList p m j, ?_⟩
  refine hls.imp_of_mem fun {j₁ j₂} _ _ hne ↦ ?_
  intro z hz₁ hz₂
  have h1 := (mem_outputBlockList p m j₁ z).mp hz₁
  have h2 := (mem_outputBlockList p m j₂ z).mp hz₂
  exact hne (Fin.ext (h1.symm.trans h2))

/-! ### Uniqueness of the heavy section (`main.tex:388-395`) -/

/-- **Uniqueness of the heavy section in Case (a)** (`main.tex:388-395`): for `p ≥ 2` and
`∑ j, (R j).length = m`, at most one section `j` can have strictly more than `m - m / p`
active inputs. -/
theorem unique_heavy_section {p m : ℕ} (hp : 2 ≤ p) (hpm : p ∣ m) (R : Fin p → List (Fin m))
    (hsum : ∑ j : Fin p, (R j).length = m) {j₁ j₂ : Fin p}
    (h₁ : m - m / p < (R j₁).length) (h₂ : m - m / p < (R j₂).length) : j₁ = j₂ := by
  by_contra hne
  have hle : (R j₁).length + (R j₂).length ≤ ∑ j : Fin p, (R j).length := by
    have hsub : ({j₁, j₂} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset (f := fun j ↦ (R j).length) hsub
    rwa [Finset.sum_pair hne] at hs
  rcases hpm with ⟨b, rfl⟩
  have hdiv : p * b / p = b := Nat.mul_div_cancel_left b (by omega)
  rw [hdiv] at h₁ h₂
  have h2b : 2 * b ≤ p * b := Nat.mul_le_mul_right b hp
  omega

/-! ### Case (a) of Algorithm 3 (`main.tex:436-442`) -/

/-- **Case (a) of Algorithm 3** (`main.tex:436-442`, lines 10–16): routes `m` active inputs
when section `j₀` satisfies `(R j₀).length > m - m / p`. -/
def routeRegularCaseA {p m : ℕ} (hp : 3 ≤ p) (R : Fin p → List (Fin m)) (j₀ : Fin p) :
    Finset (Fin (p * m) × Fin m) × ℕ :=
  let b := m / p
  let jPrev : Fin p := ⟨(j₀.val + p - 1) % p, Nat.mod_lt _ (by omega)⟩
  let jNext : Fin p := ⟨(j₀.val + 1) % p, Nat.mod_lt _ (by omega)⟩
  let diag₀ : List (Fin m) := (R j₀).filter fun k ↦ k.val / b = j₀.val
  let nonDiag₀ : List (Fin m) := (R j₀).filter fun k ↦ k.val / b ≠ j₀.val
  -- Line 11: pair `R_{j₀} ∩ W_{j₀}` with `U_{j₀}`.
  let M₁ : List (Fin (p * m) × Fin m) :=
    (diag₀.map fun k ↦ regularInput p m j₀ k).zip diag₀
  let U₀Rem : List (Fin m) := (outputBlockList p m j₀).filter fun z ↦ z ∉ diag₀
  -- Line 12: pair `⋃_{i ≠ j₀} R_i` with unpaired outputs in `U_{j₀}`.
  let otherList : List (Fin p × Fin m) :=
    ((List.finRange p).filter (· ≠ j₀)).flatMap fun i ↦ (R i).map fun k ↦ (i, k)
  let otherForU₀ : List (Fin p × Fin m) := otherList.take U₀Rem.length
  let otherRem : List (Fin p × Fin m) := otherList.drop U₀Rem.length
  let M₂ : List (Fin (p * m) × Fin m) :=
    (otherForU₀.map fun ik ↦ regularInput p m ik.1 ik.2).zip U₀Rem
  -- Line 13: pair remaining inputs in `R_{j₀ - 1}` with `U_{j₀ + 1}`.
  let remPrev : List (Fin p × Fin m) := otherRem.filter fun ik ↦ ik.1 = jPrev
  let remRest : List (Fin p × Fin m) := otherRem.filter fun ik ↦ ik.1 ≠ jPrev
  let UNext := outputBlockList p m jNext
  let UPrev := outputBlockList p m jPrev
  let M₃ : List (Fin (p * m) × Fin m) :=
    (remPrev.map fun ik ↦ regularInput p m ik.1 ik.2).zip UNext
  let UNextRem : List (Fin m) := UNext.drop remPrev.length
  -- Line 14: pair remaining inputs in `⋃_{i ≠ j₀, j₀ - 1} R_i` with `U_{j₀ - 1}`.
  let M₄ : List (Fin (p * m) × Fin m) :=
    (remRest.map fun ik ↦ regularInput p m ik.1 ik.2).zip UPrev
  let UPrevRem : List (Fin m) := UPrev.drop remRest.length
  -- Line 15: pair remaining inputs in `R_{j₀}` with remaining outputs in `V_{j₀}`.
  let otherBlocks : List (Fin m) :=
    ((List.finRange p).filter fun i ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev).flatMap
      (outputBlockList p m)
  let V₀Rem : List (Fin m) := UNextRem ++ UPrevRem ++ otherBlocks
  let M₅ : List (Fin (p * m) × Fin m) :=
    (nonDiag₀.map fun k ↦ regularInput p m j₀ k).zip V₀Rem
  let steps : ℕ :=
    (R j₀).length + otherList.length + remPrev.length + remRest.length + nonDiag₀.length
  (M₁.toFinset ∪ M₂.toFinset ∪ M₃.toFinset ∪ M₄.toFinset ∪ M₅.toFinset, steps)

/-- Correctness and `O(m)` step bound of Case (a) (`main.tex:402-412, 529-554`). -/
theorem routeRegularCaseA_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m) (R : Fin p → List (Fin m))
    (hnodup : ∀ j, (R j).Nodup) (hsum : ∑ j : Fin p, (R j).length = m)
    (j₀ : Fin p) (hheavy : m - m / p < (R j₀).length) :
    (regularFSCrossbar p m).IsValidMatching (regularListInputs R) (routeRegularCaseA hp R j₀).1 ∧
    (routeRegularCaseA hp R j₀).2 ≤ 4 * m := by
  classical
  have hp0 : 0 < p := by omega
  rcases hpm with ⟨b, rfl⟩
  have hb_eq : p * b / p = b := Nat.mul_div_cancel_left b hp0
  have hpm' : p ∣ p * b := ⟨b, rfl⟩
  let jPrev : Fin p := ⟨(j₀.val + p - 1) % p, Nat.mod_lt _ hp0⟩
  let jNext : Fin p := ⟨(j₀.val + 1) % p, Nat.mod_lt _ hp0⟩
  have hj_ne_prev : jPrev ≠ j₀ := by
    intro h
    have hv : (j₀.val + p - 1) % p = j₀.val := congrArg Fin.val h
    have hlt := j₀.isLt
    by_cases h0 : j₀.val = 0
    · rw [h0] at hv
      rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have : j₀.val + p - 1 = (j₀.val - 1) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have hj_ne_next : jNext ≠ j₀ := by
    intro h
    have hv : (j₀.val + 1) % p = j₀.val := congrArg Fin.val h
    have hlt := j₀.isLt
    by_cases htop : j₀.val + 1 = p
    · rw [htop, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hprev_ne_next : jPrev ≠ jNext := by
    intro h
    have hv : (j₀.val + p - 1) % p = (j₀.val + 1) % p := congrArg Fin.val h
    have hlt := j₀.isLt
    by_cases h0 : j₀.val = 0
    · rw [h0] at hv
      rw [zero_add, Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · by_cases htop : j₀.val + 1 = p
      · have h1 : j₀.val + p - 1 = (j₀.val - 1) + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), htop, Nat.mod_self] at hv
        omega
      · have h1 : j₀.val + p - 1 = (j₀.val - 1) + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv
        omega
  let diag₀ : List (Fin (p * b)) := (R j₀).filter fun k ↦ k.val / (p * b / p) = j₀.val
  let nonDiag₀ : List (Fin (p * b)) := (R j₀).filter fun k ↦ k.val / (p * b / p) ≠ j₀.val
  let M₁ : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (diag₀.map fun k ↦ regularInput p (p * b) j₀ k).zip diag₀
  let U₀Rem : List (Fin (p * b)) := (outputBlockList p (p * b) j₀).filter fun z ↦ z ∉ diag₀
  let otherList : List (Fin p × Fin (p * b)) :=
    ((List.finRange p).filter (· ≠ j₀)).flatMap fun i ↦ (R i).map fun k ↦ (i, k)
  let otherForU₀ : List (Fin p × Fin (p * b)) := otherList.take U₀Rem.length
  let otherRem : List (Fin p × Fin (p * b)) := otherList.drop U₀Rem.length
  let M₂ : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (otherForU₀.map fun ik ↦ regularInput p (p * b) ik.1 ik.2).zip U₀Rem
  let remPrev : List (Fin p × Fin (p * b)) := otherRem.filter fun ik ↦ ik.1 = jPrev
  let remRest : List (Fin p × Fin (p * b)) := otherRem.filter fun ik ↦ ik.1 ≠ jPrev
  let UNext := outputBlockList p (p * b) jNext
  let UPrev := outputBlockList p (p * b) jPrev
  let M₃ : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (remPrev.map fun ik ↦ regularInput p (p * b) ik.1 ik.2).zip UNext
  let UNextRem : List (Fin (p * b)) := UNext.drop remPrev.length
  let M₄ : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (remRest.map fun ik ↦ regularInput p (p * b) ik.1 ik.2).zip UPrev
  let UPrevRem : List (Fin (p * b)) := UPrev.drop remRest.length
  let otherBlocks : List (Fin (p * b)) :=
    ((List.finRange p).filter fun i ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev).flatMap
      (outputBlockList p (p * b))
  let V₀Rem : List (Fin (p * b)) := UNextRem ++ UPrevRem ++ otherBlocks
  let M₅ : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (nonDiag₀.map fun k ↦ regularInput p (p * b) j₀ k).zip V₀Rem
  -- Basic length relations.
  have hdiag_nodup : diag₀.Nodup := (hnodup j₀).filter _
  have hnondiag_nodup : nonDiag₀.Nodup := (hnodup j₀).filter _
  have hU₀_len : (outputBlockList p (p * b) j₀).length = b := by
    simpa [hb_eq] using length_outputBlockList hp0 hpm' j₀
  have hUNext_len : UNext.length = b := by
    simpa [hb_eq] using length_outputBlockList hp0 hpm' jNext
  have hUPrev_len : UPrev.length = b := by
    simpa [hb_eq] using length_outputBlockList hp0 hpm' jPrev
  have hdiag_sub_U₀ : diag₀.toFinset ⊆ (outputBlockList p (p * b) j₀).toFinset := by
    intro k hk
    rw [List.mem_toFinset, mem_outputBlockList]
    have hdiv := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
    simpa using hdiv
  have hU₀Rem_len : U₀Rem.length + diag₀.length = b := by
    have hnodupU := nodup_outputBlockList p (p * b) j₀
    have hdisj : Disjoint U₀Rem.toFinset diag₀.toFinset := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hnot := (List.mem_filter.mp (List.mem_toFinset.mp hz1)).2
      simp only [decide_eq_true_eq] at hnot
      exact hnot (List.mem_toFinset.mp hz2)
    have hunion : U₀Rem.toFinset ∪ diag₀.toFinset = (outputBlockList p (p * b) j₀).toFinset := by
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, U₀Rem, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact List.mem_toFinset.mp (hdiag_sub_U₀ (List.mem_toFinset.mpr h))
      · intro hz
        by_cases hd : z ∈ diag₀
        · exact Or.inr hd
        · exact Or.inl ⟨hz, hd⟩
    calc U₀Rem.length + diag₀.length
        = U₀Rem.toFinset.card + diag₀.toFinset.card := by
            rw [List.toFinset_card_of_nodup (hnodupU.filter _),
              List.toFinset_card_of_nodup hdiag_nodup]
      _ = (U₀Rem.toFinset ∪ diag₀.toFinset).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (outputBlockList p (p * b) j₀).toFinset.card := by rw [hunion]
      _ = (outputBlockList p (p * b) j₀).length := List.toFinset_card_of_nodup hnodupU
      _ = b := hU₀_len
  have hsplit_j₀ : diag₀.length + nonDiag₀.length = (R j₀).length := by
    have h := length_filter_add_length_filter_not (R j₀)
      (fun k : Fin (p * b) ↦ decide (k.val / (p * b / p) = j₀.val))
    have hnot : (R j₀).filter (fun k ↦ !decide (k.val / (p * b / p) = j₀.val)) = nonDiag₀ :=
      List.filter_congr fun k _ ↦ by simp
    rwa [hnot] at h
  have hnondiag_le : nonDiag₀.length ≤ p * b - b := by
    rw [← List.toFinset_card_of_nodup hnondiag_nodup]
    have hsub : nonDiag₀.toFinset ⊆ (regularOutputBlock p (p * b) j₀)ᶜ := by
      intro k hk
      rw [Finset.mem_compl, mem_regularOutputBlock]
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, card_regularOutputBlock hp0 hpm' j₀, hb_eq] at hle
    exact hle
  have hother_len : otherList.length = p * b - (R j₀).length := by
    have h := length_flatMap_finRange_filter (fun i : Fin p ↦ decide (i ≠ j₀))
      (fun i ↦ (R i).map fun k ↦ (i, k))
    simp only [List.length_map, decide_eq_true_eq] at h
    have hfilt : Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀) = Finset.univ.erase j₀ := by
      ext i; simp [ne_comm]
    rw [hfilt] at h
    have hadd := Finset.add_sum_erase Finset.univ
      (fun i : Fin p ↦ (R i).length) (Finset.mem_univ j₀)
    rw [hsum] at hadd
    have hEq : otherList.length = ∑ i ∈ Finset.univ.erase j₀, (R i).length := h
    omega
  have hbp : b ≤ p * b := Nat.le_mul_of_pos_left b hp0
  have hR0_le : (R j₀).length ≤ p * b := by
    calc (R j₀).length ≤ ∑ j : Fin p, (R j).length :=
          Finset.single_le_sum (f := fun j : Fin p ↦ (R j).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      _ = p * b := hsum
  have hU₀Rem_le_other : U₀Rem.length ≤ otherList.length := by omega
  have hother_lt_b : otherList.length < b := by rw [hb_eq] at hheavy; omega
  have hotherRem_len : otherRem.length = p * b - b - nonDiag₀.length := by
    rw [List.length_drop]; omega
  have hrem_split : remPrev.length + remRest.length = otherRem.length := by
    have h := length_filter_add_length_filter_not otherRem
      (fun ik : Fin p × Fin (p * b) ↦ decide (ik.1 = jPrev))
    have hnot : otherRem.filter (fun ik ↦ !decide (ik.1 = jPrev)) = remRest :=
      List.filter_congr fun ik _ ↦ by simp
    rwa [hnot] at h
  have hotherRem_le : otherRem.length ≤ otherList.length := by
    dsimp [otherRem]; rw [List.length_drop]; omega
  have hremPrev_lt : remPrev.length < b := by
    have : remPrev.length ≤ otherRem.length := List.length_filter_le _ _
    omega
  have hremRest_lt : remRest.length < b := by
    have : remRest.length ≤ otherRem.length := List.length_filter_le _ _
    omega
  have hotherBlocks_len : otherBlocks.length = (p - 3) * b := by
    have h := length_flatMap_finRange_filter
      (fun i : Fin p ↦ decide (i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev))
      (outputBlockList p (p * b))
    simp only [decide_eq_true_eq] at h
    have hconst :
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev),
            (outputBlockList p (p * b) i).length =
          (Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev)).card * b := by
      calc _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev), b :=
                Finset.sum_congr rfl fun i _ ↦ by
                  simpa [hb_eq] using length_outputBlockList hp0 hpm' i
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hcard3 :
        (Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev)).card = p - 3 := by
      have hEq :
          Finset.univ.filter (fun i : Fin p ↦ i ≠ j₀ ∧ i ≠ jNext ∧ i ≠ jPrev) =
            ({j₀, jNext, jPrev} : Finset (Fin p))ᶜ := by
        ext i; simp
      rw [hEq, Finset.card_compl, Fintype.card_fin]
      have hc3 : ({j₀, jNext, jPrev} : Finset (Fin p)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hprev_ne_next.symm]
        · simp [hj_ne_next.symm, hj_ne_prev.symm]
      rw [hc3]
    dsimp [otherBlocks]
    rw [h, hconst, hcard3]
  have hV₀Rem_len : V₀Rem.length = nonDiag₀.length := by
    simp only [V₀Rem, List.length_append, UNextRem, UPrevRem, List.length_drop,
      hUNext_len, hUPrev_len, hotherBlocks_len]
    have hpb : 3 * b ≤ p * b := Nat.mul_le_mul_right b hp
    have h3 : (p - 3) * b + 2 * b = p * b - b := by
      have : (p - 3) * b + 3 * b = p * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hp]
      omega
    omega
  -- Nodup proofs.
  have hother_nodup : otherList.Nodup :=
    nodup_flatMap_sections R hnodup _ ((List.nodup_finRange p).filter _)
  have hotherForU₀_nodup : otherForU₀.Nodup := hother_nodup.take
  have hotherRem_nodup : otherRem.Nodup := hother_nodup.drop
  have hremPrev_nodup : remPrev.Nodup := hotherRem_nodup.filter _
  have hremRest_nodup : remRest.Nodup := hotherRem_nodup.filter _
  have hreg_inj : Function.Injective (fun ik : Fin p × Fin (p * b) ↦
      regularInput p (p * b) ik.1 ik.2) := by
    intro a b' h
    rcases regularInput_inj h with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hV₀Rem_nodup : V₀Rem.Nodup := by
    have h1 : UNextRem.Nodup := (nodup_outputBlockList p (p * b) jNext).drop
    have h2 : UPrevRem.Nodup := (nodup_outputBlockList p (p * b) jPrev).drop
    have h3 : otherBlocks.Nodup :=
      nodup_flatMap_outputBlocks _ ((List.nodup_finRange p).filter _)
    refine List.Nodup.append (List.Nodup.append h1 h2 ?_) h3 ?_
    · intro z hz1 hz2
      have h1' := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_drop hz1)
      have h2' := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_drop hz2)
      exact hprev_ne_next.symm (Fin.ext (h1'.symm.trans h2'))
    · intro z hz1 hz2
      rcases List.mem_flatMap.mp hz2 with ⟨i, hi, hzi⟩
      have hi' := (List.mem_filter.mp hi).2
      have hz_i := (mem_outputBlockList p (p * b) i z).mp hzi
      simp only [decide_eq_true_eq] at hi'
      rcases List.mem_append.mp hz1 with hz1 | hz1
      · have hz_n := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_drop hz1)
        exact hi'.2.1 (Fin.ext (hz_i.symm.trans hz_n))
      · have hz_p := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_drop hz1)
        exact hi'.2.2 (Fin.ext (hz_i.symm.trans hz_p))
  -- Validity of each of the 5 matchings.
  let S₁ := (diag₀.map (fun k ↦ regularInput p (p * b) j₀ k)).toFinset
  let S₂ := (otherForU₀.map (fun ik ↦ regularInput p (p * b) ik.1 ik.2)).toFinset
  let S₃ := (remPrev.map (fun ik ↦ regularInput p (p * b) ik.1 ik.2)).toFinset
  let S₄ := (remRest.map (fun ik ↦ regularInput p (p * b) ik.1 ik.2)).toFinset
  let S₅ := (nonDiag₀.map (fun k ↦ regularInput p (p * b) j₀ k)).toFinset
  have hM₁ : (regularFSCrossbar p (p * b)).IsValidMatching S₁ M₁.toFinset := by
    refine isValidMatching_zip (hdiag_nodup.map (fun _ _ h ↦ (regularInput_inj h).2))
      hdiag_nodup (by simp) ?_
    intro ⟨u, z⟩ hp'
    rcases mem_zip_iff_exists_getElem.mp hp' with ⟨t, hx, hy, rfl, rfl⟩
    rw [List.getElem_map, regularFSCrossbar_adj_regularInput]
    exact Or.inr rfl
  have hM₂ : (regularFSCrossbar p (p * b)).IsValidMatching S₂ M₂.toFinset := by
    refine isValidMatching_zip (hotherForU₀_nodup.map hreg_inj)
      ((nodup_outputBlockList p (p * b) j₀).filter _) (by simp [otherForU₀, hU₀Rem_le_other]) ?_
    intro ⟨u, z⟩ hp'
    rcases List.mem_map.mp (List.of_mem_zip hp').1 with ⟨⟨i, k⟩, hik, rfl⟩
    rcases List.mem_flatMap.mp (List.mem_of_mem_take hik) with ⟨i', hi', hmem⟩
    rcases List.mem_map.mp hmem with ⟨k', _, heq⟩
    have hi_eq : i' = i := (Prod.mk.inj heq).1
    have hi_ne : i ≠ j₀ := by
      have := (List.mem_filter.mp hi').2
      simp only [decide_eq_true_eq] at this
      rwa [← hi_eq]
    have hzdiv : z.val / (p * b / p) = j₀.val :=
      (mem_outputBlockList p (p * b) j₀ z).mp (List.mem_filter.mp (List.of_mem_zip hp').2).1
    rw [regularFSCrossbar_adj_regularInput]
    exact Or.inl (by rw [hzdiv]; exact Fin.val_ne_of_ne hi_ne.symm)
  have hM₃ : (regularFSCrossbar p (p * b)).IsValidMatching S₃ M₃.toFinset := by
    refine isValidMatching_zip (hremPrev_nodup.map hreg_inj)
      (nodup_outputBlockList p (p * b) jNext) (by simp [hUNext_len]; omega) ?_
    intro ⟨u, z⟩ hp'
    rcases List.mem_map.mp (List.of_mem_zip hp').1 with ⟨⟨i, k⟩, hik, rfl⟩
    have hi_eq : i = jPrev := by simpa [remPrev] using (List.mem_filter.mp hik).2
    have hzdiv : z.val / (p * b / p) = jNext.val :=
      (mem_outputBlockList p (p * b) jNext z).mp (List.of_mem_zip hp').2
    rw [regularFSCrossbar_adj_regularInput, hi_eq]
    exact Or.inl (by rw [hzdiv]; exact Fin.val_ne_of_ne hprev_ne_next.symm)
  have hM₄ : (regularFSCrossbar p (p * b)).IsValidMatching S₄ M₄.toFinset := by
    refine isValidMatching_zip (hremRest_nodup.map hreg_inj)
      (nodup_outputBlockList p (p * b) jPrev) (by simp [hUPrev_len]; omega) ?_
    intro ⟨u, z⟩ hp'
    rcases List.mem_map.mp (List.of_mem_zip hp').1 with ⟨⟨i, k⟩, hik, rfl⟩
    have hi_ne : i ≠ jPrev := by simpa [remRest] using (List.mem_filter.mp hik).2
    have hzdiv : z.val / (p * b / p) = jPrev.val :=
      (mem_outputBlockList p (p * b) jPrev z).mp (List.of_mem_zip hp').2
    rw [regularFSCrossbar_adj_regularInput]
    exact Or.inl (by rw [hzdiv]; exact Fin.val_ne_of_ne hi_ne.symm)
  have hM₅ : (regularFSCrossbar p (p * b)).IsValidMatching S₅ M₅.toFinset := by
    refine isValidMatching_zip (hnondiag_nodup.map (fun _ _ h ↦ (regularInput_inj h).2))
      hV₀Rem_nodup (by simp [hV₀Rem_len]) ?_
    intro ⟨u, z⟩ hp'
    rcases List.mem_map.mp (List.of_mem_zip hp').1 with ⟨k, _, rfl⟩
    have hz : z ∈ V₀Rem := (List.of_mem_zip hp').2
    rw [regularFSCrossbar_adj_regularInput]
    left
    rcases List.mem_append.mp hz with hz12 | hz3
    · rcases List.mem_append.mp hz12 with hz1 | hz2
      · rw [(mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_drop hz1)]
        exact Fin.val_ne_of_ne hj_ne_next
      · rw [(mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_drop hz2)]
        exact Fin.val_ne_of_ne hj_ne_prev
    · rcases List.mem_flatMap.mp hz3 with ⟨i, hi, hzi⟩
      have hi' := (List.mem_filter.mp hi).2
      simp only [decide_eq_true_eq] at hi'
      rw [(mem_outputBlockList p (p * b) i z).mp hzi]
      exact Fin.val_ne_of_ne hi'.1
  -- Disjointness across inputs.
  have hsec_of_other : ∀ ik ∈ otherList, ik.1 ≠ j₀ := by
    intro ik hik
    rcases List.mem_flatMap.mp hik with ⟨i', hi', hmem⟩
    rcases List.mem_map.mp hmem with ⟨k', _, heq⟩
    have hi_ne : i' ≠ j₀ := by simpa using (List.mem_filter.mp hi').2
    rw [← (Prod.mk.inj heq).1]; exact hi_ne
  have htake_drop_disj : ∀ ik, ik ∈ otherForU₀ → ik ∉ otherRem := by
    intro ik h1 h2
    have h := hother_nodup
    rw [← List.take_append_drop U₀Rem.length otherList, List.nodup_append] at h
    exact h.2.2 ik h1 ik h2 rfl
  have hS12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨k₁, _, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨ik, hik, heq⟩
    exact hsec_of_other ik (List.mem_of_mem_take hik) (regularInput_inj heq).1
  have hS12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    rcases List.mem_map.mp (List.mem_toFinset.mp h3) with ⟨ik, hik, rfl⟩
    have hik_rem : ik ∈ otherRem := (List.mem_filter.mp hik).1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨k₁, _, heq⟩
      exact hsec_of_other ik (List.mem_of_mem_drop hik_rem) (regularInput_inj heq).1.symm
    · rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨ik', hik', heq⟩
      have heq' : ik' = ik := hreg_inj heq
      subst heq'
      exact htake_drop_disj ik' hik' hik_rem
  have hS123_4 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
    rw [Finset.disjoint_left]
    intro u h123 h4
    rcases List.mem_map.mp (List.mem_toFinset.mp h4) with ⟨ik, hik, rfl⟩
    have hik_rem : ik ∈ otherRem := (List.mem_filter.mp hik).1
    have hik_ne : ik.1 ≠ jPrev := by simpa [remRest] using (List.mem_filter.mp hik).2
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨k₁, _, heq⟩
        exact hsec_of_other ik (List.mem_of_mem_drop hik_rem) (regularInput_inj heq).1.symm
      · rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨ik', hik', heq⟩
        have heq' : ik' = ik := hreg_inj heq
        subst heq'
        exact htake_drop_disj ik' hik' hik_rem
    · rcases List.mem_map.mp (List.mem_toFinset.mp h3) with ⟨ik', hik', heq⟩
      have heq' : ik' = ik := hreg_inj heq
      subst heq'
      have hik_eq : ik'.1 = jPrev := by simpa [remPrev] using (List.mem_filter.mp hik').2
      exact hik_ne hik_eq
  have hS1234_5 : Disjoint (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅ := by
    rw [Finset.disjoint_left]
    intro u h1234 h5
    rcases List.mem_map.mp (List.mem_toFinset.mp h5) with ⟨k₅, hk₅, rfl⟩
    have hk₅_ne : k₅.val / (p * b / p) ≠ j₀.val := by
      simpa [nonDiag₀] using (List.mem_filter.mp hk₅).2
    rcases Finset.mem_union.mp h1234 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨k₁, hk₁, heq⟩
          have hk_eq : k₁ = k₅ := (regularInput_inj heq).2
          subst hk_eq
          have hk₁_eq : k₁.val / (p * b / p) = j₀.val := by
            simpa [diag₀] using (List.mem_filter.mp hk₁).2
          exact hk₅_ne hk₁_eq
        · rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨ik, hik, heq⟩
          exact hsec_of_other ik (List.mem_of_mem_take hik) (regularInput_inj heq).1
      · rcases List.mem_map.mp (List.mem_toFinset.mp h3) with ⟨ik, hik, heq⟩
        exact hsec_of_other ik (List.mem_of_mem_drop (List.mem_filter.mp hik).1)
          (regularInput_inj heq).1
    · rcases List.mem_map.mp (List.mem_toFinset.mp h4) with ⟨ik, hik, heq⟩
      exact hsec_of_other ik (List.mem_of_mem_drop (List.mem_filter.mp hik).1)
        (regularInput_inj heq).1
  -- Disjointness across outputs.
  have hO₁_sub : M₁.toFinset.image Prod.snd ⊆ diag₀.toFinset := image_snd_zip_subset _ _
  have hO₂_sub : M₂.toFinset.image Prod.snd ⊆ U₀Rem.toFinset := image_snd_zip_subset _ _
  have hO₃_eq : M₃.toFinset.image Prod.snd = (UNext.take remPrev.length).toFinset := by
    simpa [M₃] using image_snd_zip_eq_take
      (remPrev.map fun ik ↦ regularInput p (p * b) ik.1 ik.2) UNext
  have hO₄_eq : M₄.toFinset.image Prod.snd = (UPrev.take remRest.length).toFinset := by
    simpa [M₄] using image_snd_zip_eq_take
      (remRest.map fun ik ↦ regularInput p (p * b) ik.1 ik.2) UPrev
  have hO₅_sub : M₅.toFinset.image Prod.snd ⊆ V₀Rem.toFinset := image_snd_zip_subset _ _
  have hO12 : Disjoint (M₁.toFinset.image Prod.snd) (M₂.toFinset.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hd : z ∈ diag₀ := List.mem_toFinset.mp (hO₁_sub hz1)
    have hr : z ∈ U₀Rem := List.mem_toFinset.mp (hO₂_sub hz2)
    have hnot : z ∉ diag₀ := by simpa [U₀Rem] using (List.mem_filter.mp hr).2
    exact hnot hd
  have hO12_3 :
      Disjoint ((M₁.toFinset ∪ M₂.toFinset).image Prod.snd) (M₃.toFinset.image Prod.snd) := by
    rw [Finset.image_union, Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro z hz1 hz3
      have h1 : z.val / (p * b / p) = j₀.val := by
        simpa [diag₀] using (List.mem_filter.mp (List.mem_toFinset.mp (hO₁_sub hz1))).2
      rw [hO₃_eq, List.mem_toFinset] at hz3
      have h3 := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_take hz3)
      exact hj_ne_next (Fin.ext (h3.symm.trans h1))
    · rw [Finset.disjoint_left]
      intro z hz2 hz3
      have h2 := (mem_outputBlockList p (p * b) j₀ z).mp
        (List.mem_filter.mp (List.mem_toFinset.mp (hO₂_sub hz2))).1
      rw [hO₃_eq, List.mem_toFinset] at hz3
      have h3 := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_take hz3)
      exact hj_ne_next (Fin.ext (h3.symm.trans h2))
  have hO123_4 :
      Disjoint ((M₁.toFinset ∪ M₂.toFinset ∪ M₃.toFinset).image Prod.snd)
        (M₄.toFinset.image Prod.snd) := by
    rw [Finset.image_union, Finset.image_union, Finset.disjoint_union_left,
      Finset.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz4
      have h1 : z.val / (p * b / p) = j₀.val := by
        simpa [diag₀] using (List.mem_filter.mp (List.mem_toFinset.mp (hO₁_sub hz1))).2
      rw [hO₄_eq, List.mem_toFinset] at hz4
      have h4 := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_take hz4)
      exact hj_ne_prev (Fin.ext (h4.symm.trans h1))
    · rw [Finset.disjoint_left]
      intro z hz2 hz4
      have h2 := (mem_outputBlockList p (p * b) j₀ z).mp
        (List.mem_filter.mp (List.mem_toFinset.mp (hO₂_sub hz2))).1
      rw [hO₄_eq, List.mem_toFinset] at hz4
      have h4 := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_take hz4)
      exact hj_ne_prev (Fin.ext (h4.symm.trans h2))
    · rw [Finset.disjoint_left]
      intro z hz3 hz4
      rw [hO₃_eq, List.mem_toFinset] at hz3
      rw [hO₄_eq, List.mem_toFinset] at hz4
      have h3 := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_take hz3)
      have h4 := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_take hz4)
      exact hprev_ne_next (Fin.ext (h4.symm.trans h3))
  have hO1234_5 :
      Disjoint ((M₁.toFinset ∪ M₂.toFinset ∪ M₃.toFinset ∪ M₄.toFinset).image Prod.snd)
        (M₅.toFinset.image Prod.snd) := by
    have hV_not_j₀ : ∀ z ∈ V₀Rem, z.val / (p * b / p) ≠ j₀.val := by
      intro z hz
      rcases List.mem_append.mp hz with hz12 | hz3
      · rcases List.mem_append.mp hz12 with hz1 | hz2
        · rw [(mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_drop hz1)]
          exact Fin.val_ne_of_ne hj_ne_next
        · rw [(mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_drop hz2)]
          exact Fin.val_ne_of_ne hj_ne_prev
      · rcases List.mem_flatMap.mp hz3 with ⟨i, hi, hzi⟩
        have hi' := (List.mem_filter.mp hi).2
        simp only [decide_eq_true_eq] at hi'
        rw [(mem_outputBlockList p (p * b) i z).mp hzi]
        exact Fin.val_ne_of_ne hi'.1
    rw [Finset.image_union, Finset.image_union, Finset.image_union,
      Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz5
      have h1 : z.val / (p * b / p) = j₀.val := by
        simpa [diag₀] using (List.mem_filter.mp (List.mem_toFinset.mp (hO₁_sub hz1))).2
      exact hV_not_j₀ z (List.mem_toFinset.mp (hO₅_sub hz5)) h1
    · rw [Finset.disjoint_left]
      intro z hz2 hz5
      have h2 := (mem_outputBlockList p (p * b) j₀ z).mp
        (List.mem_filter.mp (List.mem_toFinset.mp (hO₂_sub hz2))).1
      exact hV_not_j₀ z (List.mem_toFinset.mp (hO₅_sub hz5)) h2
    · rw [Finset.disjoint_left]
      intro z hz3 hz5
      rw [hO₃_eq, List.mem_toFinset] at hz3
      have hzV : z ∈ V₀Rem := List.mem_toFinset.mp (hO₅_sub hz5)
      have hz_n := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_take hz3)
      rcases List.mem_append.mp hzV with hz12 | hzB
      · rcases List.mem_append.mp hz12 with hzN | hzP
        · have hnd := nodup_outputBlockList p (p * b) jNext
          have hnd' : (UNext.take remPrev.length ++ UNext.drop remPrev.length).Nodup := by
            rwa [List.take_append_drop]
          rw [List.nodup_append] at hnd'
          exact hnd'.2.2 z hz3 z hzN rfl
        · have hz_p := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_drop hzP)
          exact hprev_ne_next (Fin.ext (hz_p.symm.trans hz_n))
      · rcases List.mem_flatMap.mp hzB with ⟨i, hi, hzi⟩
        have hi' := (List.mem_filter.mp hi).2
        have hzi' := (mem_outputBlockList p (p * b) i z).mp hzi
        simp only [decide_eq_true_eq] at hi'
        exact hi'.2.1 (Fin.ext (hzi'.symm.trans hz_n))
    · rw [Finset.disjoint_left]
      intro z hz4 hz5
      rw [hO₄_eq, List.mem_toFinset] at hz4
      have hzV : z ∈ V₀Rem := List.mem_toFinset.mp (hO₅_sub hz5)
      have hz_p := (mem_outputBlockList p (p * b) jPrev z).mp (List.mem_of_mem_take hz4)
      rcases List.mem_append.mp hzV with hz12 | hzB
      · rcases List.mem_append.mp hz12 with hzN | hzP
        · have hz_n := (mem_outputBlockList p (p * b) jNext z).mp (List.mem_of_mem_drop hzN)
          exact hprev_ne_next (Fin.ext (hz_p.symm.trans hz_n))
        · have hnd := nodup_outputBlockList p (p * b) jPrev
          have hnd' : (UPrev.take remRest.length ++ UPrev.drop remRest.length).Nodup := by
            rwa [List.take_append_drop]
          rw [List.nodup_append] at hnd'
          exact hnd'.2.2 z hz4 z hzP rfl
      · rcases List.mem_flatMap.mp hzB with ⟨i, hi, hzi⟩
        have hi' := (List.mem_filter.mp hi).2
        have hzi' := (mem_outputBlockList p (p * b) i z).mp hzi
        simp only [decide_eq_true_eq] at hi'
        exact hi'.2.2 (Fin.ext (hzi'.symm.trans hz_p))
  have hS_eq : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ = regularListInputs R := by
    ext u
    rw [mem_regularListInputs]
    simp only [Finset.mem_union, S₁, S₂, S₃, S₄, S₅, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ((((⟨k, hk, rfl⟩ | ⟨ik, hik, rfl⟩) | ⟨ik, hik, rfl⟩) | ⟨ik, hik, rfl⟩) | ⟨k, hk, rfl⟩)
      · exact ⟨j₀, k, (List.mem_filter.mp hk).1, rfl⟩
      · rcases List.mem_flatMap.mp (List.mem_of_mem_take hik) with ⟨i, _, hm⟩
        rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
        rw [← heq]; exact ⟨i, k, hk, rfl⟩
      · rcases List.mem_flatMap.mp (List.mem_of_mem_drop (List.mem_filter.mp hik).1) with ⟨i, _, hm⟩
        rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
        rw [← heq]; exact ⟨i, k, hk, rfl⟩
      · rcases List.mem_flatMap.mp (List.mem_of_mem_drop (List.mem_filter.mp hik).1) with ⟨i, _, hm⟩
        rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
        rw [← heq]; exact ⟨i, k, hk, rfl⟩
      · exact ⟨j₀, k, (List.mem_filter.mp hk).1, rfl⟩
    · rintro ⟨i, k, hk, rfl⟩
      by_cases hi : i = j₀
      · subst hi
        by_cases hd : k.val / (p * b / p) = i.val
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨k, List.mem_filter.mpr ⟨hk, by simp [hd]⟩, rfl⟩)))
        · exact Or.inr ⟨k, List.mem_filter.mpr ⟨hk, by simp [hd]⟩, rfl⟩
      · have hik : (i, k) ∈ otherList := by
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi]⟩,
            List.mem_map.mpr ⟨k, hk, rfl⟩⟩
        rw [← List.take_append_drop U₀Rem.length otherList, List.mem_append] at hik
        rcases hik with htk | hdr
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, k), htk, rfl⟩)))
        · by_cases hp' : i = jPrev
          · exact Or.inl (Or.inl (Or.inr ⟨(i, k), List.mem_filter.mpr ⟨hdr, by simp [hp']⟩, rfl⟩))
          · exact Or.inl (Or.inr ⟨(i, k), List.mem_filter.mpr ⟨hdr, by simp [hp']⟩, rfl⟩)
  have hM12 := isValidMatching_union hM₁ hM₂ hS12 hO12
  have hM123 := isValidMatching_union hM12 hM₃ hS12_3 hO12_3
  have hM1234 := isValidMatching_union hM123 hM₄ hS123_4 hO123_4
  have hM12345 := isValidMatching_union hM1234 hM₅ hS1234_5 hO1234_5
  rw [hS_eq] at hM12345
  refine ⟨hM12345, ?_⟩
  have hR0 : (R j₀).length ≤ p * b := by
    calc (R j₀).length ≤ ∑ j : Fin p, (R j).length :=
          Finset.single_le_sum (f := fun j : Fin p ↦ (R j).length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      _ = p * b := hsum
  have hnd : nonDiag₀.length ≤ (R j₀).length := by omega
  have hrsum : remPrev.length + remRest.length ≤ otherList.length := by omega
  have hot : otherList.length ≤ p * b := by omega
  change (R j₀).length + otherList.length + remPrev.length + remRest.length + nonDiag₀.length ≤
    4 * (p * b)
  omega

end Papers.arxiv_2103_09818
