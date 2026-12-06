module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.NPCompleteBase

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Redundant Identifying Codes (RED-IC): Correctness

Completes the proof of **Theorem 3** (`paper.md:68–86`) of Devin C. Jean and Suk J. Seo,
*Fault-tolerant Identifying Codes in Special Classes of Graphs* (`arXiv:2112.01685`), proving
bidirectional correctness of the gadget reduction `toRedIC` from `Cslib.Complexity.EUThreeSAT`
to `RedIC`, and concluding `NPComplete encRedIC RedIC`.

## Main results

* `toRedIC_mem_iff`: `toRedIC φ ∈ RedIC ↔ φ ∈ Cslib.Complexity.EUThreeSAT`.
* `polyTimeReducible_EUThreeSAT_RedIC`: polynomial-time Karp reducibility `EUThreeSAT ≤ₚ RedIC`.
* `redIC_npHard`, `redIC_npComplete`: **Theorem 3** (`paper.md:68`), `RedIC` is NP-complete.
-/

public section

namespace Papers.arxiv_2112_01685

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Bidirectional Correctness of the Gadget Reduction -/

/-- Closed-neighborhood incidence predicate inside the $8$-vertex variable gadget $F_v$. -/
private def varGadgetClosedNbr (a b : Fin 8) : Bool :=
  a == b ||
  (a == 2 && (b == 3 || b == 4 || b == 0 || b == 1)) ||
  (b == 2 && (a == 3 || a == 4 || a == 0 || a == 1)) ||
  (a == 5 && (b == 6 || b == 7 || b == 0 || b == 1)) ||
  (b == 5 && (a == 6 || a == 7 || a == 0 || a == 1))

/-- Every distinct pair `(k₁, k₂)` in a variable gadget other than `{0, 1}` is $2$-distinguished
by the $7$ internal detectors `{2..7} ∪ {if pol then 0 else 1}`. -/
private theorem varGadget_internal_dist2 :
    ∀ (pol : Bool) (k₁ k₂ : Fin 8), k₁ ≠ k₂ → ¬(k₁.val < 2 ∧ k₂.val < 2) →
      ∃ a : Fin 8, ∃ b : Fin 8, a ≠ b ∧
        (2 ≤ a.val ∨ a.val = if pol then 0 else 1) ∧
        (2 ≤ b.val ∨ b.val = if pol then 0 else 1) ∧
        (varGadgetClosedNbr k₁ a != varGadgetClosedNbr k₂ a) = true ∧
        (varGadgetClosedNbr k₁ b != varGadgetClosedNbr k₂ b) = true := by
  decide

/-- Closed-neighborhood characterization of `varGadgetClosedNbr`. -/
private theorem varGadgetClosedNbr_iff (x y : Fin 8) :
    varGadgetClosedNbr x y = true ↔
      (y.val = x.val ∨
        (y.val = 2 ∧ (x.val = 3 ∨ x.val = 4 ∨ x.val = 0 ∨ x.val = 1)) ∨
        (x.val = 2 ∧ (y.val = 3 ∨ y.val = 4 ∨ y.val = 0 ∨ y.val = 1)) ∨
        (y.val = 5 ∧ (x.val = 6 ∨ x.val = 7 ∨ x.val = 0 ∨ x.val = 1)) ∨
        (x.val = 5 ∧ (y.val = 6 ∨ y.val = 7 ∨ y.val = 0 ∨ y.val = 1))) := by
  fin_cases x <;> fin_cases y <;> decide

/-- No core vertex `varV v ka` (`ka ∈ {2..7}`) lies in `N[w]` for any vertex `w` outside `F_v`. -/
private theorem redICGraph_varCore_not_nbr (φ : CNF ℕ) {v ka : ℕ}
    (hka : ka ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ)) {w : ℕ}
    (hw : (∃ v', v' ≠ v ∧ ∃ k' < 8, w = varV v' k') ∨ (∃ j, ∃ r < 3, w = clauseV j r)) :
    ¬(varV v ka = w ∨ (redICGraph φ).toSimpleGraph.Adj w (varV v ka)) := by
  have hka_bnd : 2 ≤ ka ∧ ka < 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hka; omega
  rintro (heq | hadj)
  · rcases hw with ⟨v', hv', k', hk', rfl⟩ | ⟨j, r, _, rfl⟩
    · exact hv' (varV_inj hka_bnd.2 hk' heq).1.symm
    · exact varV_ne_clauseV _ _ _ _ heq
  · rw [redICGraph_adj_iff] at hadj
    rcases hadj with ⟨v', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · have hv_eq : ∀ {a b : ℕ}, a < 8 → b < 8 → w = varV v' a → varV v ka = varV v' b → False :=
        fun ha hb h1 h2 ↦ by
          have hv' : v = v' := (varV_inj hka_bnd.2 hb h2).1
          rcases hw with ⟨v'', hv'', k'', hk'', rfl⟩ | ⟨j, r, _, rfl⟩
          · exact hv'' ((varV_inj hk'' ha h1).1.trans hv'.symm)
          · exact varV_ne_clauseV _ _ _ _ h1.symm
      rcases h with ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1 | h1⟩ |
          ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1 | h1⟩
      all_goals exact hv_eq (by decide) (by decide) h1 h2
    · rcases h with ⟨_, h2 | h2⟩ | ⟨h2, _⟩ <;> exact varV_ne_clauseV _ _ _ _ h2
    · rcases h with ⟨_, h2⟩ | ⟨h2, _⟩
      · split_ifs at h2
        · have := (varV_inj (by decide) hka_bnd.2 h2.symm).2; omega
        · have := (varV_inj (by decide) hka_bnd.2 h2.symm).2; omega
      · exact varV_ne_clauseV _ _ _ _ h2

/-- Non-adjacency inside a single variable gadget `F_{v₁}` in `redICGraph φ`. -/
private theorem redICGraph_var_not_nbr (φ : CNF ℕ) (v₁ : ℕ) {a b : ℕ} (ha : a < 8) (hb : b < 8)
    (hna : ¬(a = b ∨
      (a = 2 ∧ (b = 3 ∨ b = 4 ∨ b = 0 ∨ b = 1)) ∨
      (b = 2 ∧ (a = 3 ∨ a = 4 ∨ a = 0 ∨ a = 1)) ∨
      (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 0 ∨ b = 1)) ∨
      (b = 5 ∧ (a = 6 ∨ a = 7 ∨ a = 0 ∨ a = 1)))) :
    ¬(varV v₁ b = varV v₁ a ∨ (redICGraph φ).toSimpleGraph.Adj (varV v₁ a) (varV v₁ b)) := by
  rintro (heq | hadj)
  · exact hna (Or.inl (varV_inj hb ha heq).2.symm)
  · rw [redICGraph_adj_iff] at hadj
    rcases hadj with ⟨v', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · have hstep : ∀ {c d : ℕ}, c < 8 → d < 8 →
          varV v₁ a = varV v' c → varV v₁ b = varV v' d → a = c ∧ b = d := fun hc hd h1 h2 ↦
        ⟨(varV_inj ha hc h1).2, (varV_inj hb hd h2).2⟩
      rcases h with ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1 | h1⟩ |
          ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨h2, h1 | h1 | h1 | h1⟩
      all_goals
        have ⟨ha', hb'⟩ := hstep (by decide) (by decide) h1 h2
        omega
    · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1⟩ <;> exact varV_ne_clauseV _ _ _ _ h1
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact varV_ne_clauseV _ _ _ _ h1

/-- Forward direction of `toRedIC_mem_iff`: a RED:IC of size `≤ 7N + 3M` on `redICGraph φ`
yields a satisfying assignment for `φ`. -/
private theorem redICGraph_sat_of_mem (φ : CNF ℕ)
    (hmem : RedICInstance.mk (redICGraph φ) (7 * φ.distinctVars.length + 3 * φ.length) ∈ RedIC) :
    ∃ σ, φ.eval σ = true := by
  rw [mem_RedIC_iff] at hmem
  rcases hmem with ⟨_, _, S, hSV, hdom, hdist, hcard⟩
  -- 1. Every leaf in F_v forces itself and its support (y_v or z_v) into S.
  have hvar_forced : ∀ v ∈ φ.distinctVars,
      varV v 2 ∈ S ∧ varV v 3 ∈ S ∧ varV v 4 ∈ S ∧
      varV v 5 ∈ S ∧ varV v 6 ∈ S ∧ varV v 7 ∈ S := by
    intro v hv
    have hleaf : ∀ (leaf sup : ℕ), leaf < 8 → sup < 8 →
        (∀ w, (w = varV v leaf ∨ (redICGraph φ).toSimpleGraph.Adj (varV v leaf) w) →
          w = varV v leaf ∨ w = varV v sup) →
        varV v leaf ∈ S ∧ varV v sup ∈ S := by
      intro leaf sup hlk hsk hnbr
      have hmem : varV v leaf ∈ (redICGraph φ).vertices :=
        mem_redICGraph_vertices.mpr (Or.inl ⟨v, hv, leaf, hlk, rfl⟩)
      obtain ⟨a, haS, b, hbS, hab, ha, hb⟩ := hdom _ hmem
      rcases hnbr a ha with rfl | rfl <;> rcases hnbr b hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨haS, hbS⟩
      · exact ⟨hbS, haS⟩
      · exact absurd rfl hab
    have hleaf_adj : ∀ (leaf sup : ℕ),
        ((leaf = 3 ∧ sup = 2) ∨ (leaf = 4 ∧ sup = 2) ∨
         (leaf = 6 ∧ sup = 5) ∨ (leaf = 7 ∧ sup = 5)) →
        ∀ w, (w = varV v leaf ∨ (redICGraph φ).toSimpleGraph.Adj (varV v leaf) w) →
          w = varV v leaf ∨ w = varV v sup := by
      intro leaf sup hls w hw
      rcases hw with rfl | hadj
      · exact Or.inl rfl
      · rw [redICGraph_adj_iff] at hadj
        rcases hadj with ⟨v', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · rcases hls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h with ⟨h1, _⟩ | ⟨h2, h1 | h1 | h1 | h1⟩ | ⟨h1, _⟩ | ⟨h2,
            h1 | h1 | h1 | h1⟩ <;>
          (rw [varV_eq_iff (by omega) (by omega)] at h1; try omega) <;>
          · have : v = v' := h1.1
            subst this; exact Or.inr h2
        · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1⟩ <;> exact absurd h1 (varV_ne_clauseV _ _ _ _)
        · rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact absurd h1 (varV_ne_clauseV _ _ _ _)
          · rcases hls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (split_ifs at h1 <;> (rw [varV_eq_iff (by omega) (by omega)] at h1; omega))
    have hp := hleaf 3 2 (by omega) (by omega) (hleaf_adj 3 2 (Or.inl ⟨rfl, rfl⟩))
    have hq := hleaf 4 2 (by omega) (by omega) (hleaf_adj 4 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hr := hleaf 6 5 (by omega) (by omega)
      (hleaf_adj 6 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hs := hleaf 7 5 (by omega) (by omega)
      (hleaf_adj 7 5 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    exact ⟨hp.2, hp.1, hq.1, hr.2, hr.1, hs.1⟩
  -- 2. Distinguishing (y_v, p_v) forces at least one of x_v, x̄_v into S.
  have hvar_lit : ∀ v ∈ φ.distinctVars, varV v 0 ∈ S ∨ varV v 1 ∈ S := by
    intro v hv
    have hy_mem : varV v 2 ∈ (redICGraph φ).vertices :=
      mem_redICGraph_vertices.mpr (Or.inl ⟨v, hv, 2, by omega, rfl⟩)
    have hp_mem : varV v 3 ∈ (redICGraph φ).vertices :=
      mem_redICGraph_vertices.mpr (Or.inl ⟨v, hv, 3, by omega, rfl⟩)
    obtain ⟨a, haS, b, hbS, hab, haI, hbI⟩ := hdist _ hy_mem _ hp_mem
      (by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega)
    have hdiff : ∀ w,
        ((w = varV v 2 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v 2) w) ↔
          ¬(w = varV v 3 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v 3) w)) →
        w = varV v 4 ∨ w = varV v 0 ∨ w = varV v 1 := by
      intro w hw
      have hpy : (redICGraph φ).toSimpleGraph.Adj (varV v 3) (varV v 2) := by
        rw [redICGraph_adj_iff]; exact Or.inl ⟨v, hv, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
      have hyp : (redICGraph φ).toSimpleGraph.Adj (varV v 2) (varV v 3) := hpy.symm
      by_cases h1 : w = varV v 2 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v 2) w
      · rcases h1 with rfl | hadj
        · exact absurd (Or.inr hpy) (hw.mp (Or.inl rfl))
        · rw [redICGraph_adj_iff] at hadj
          rcases hadj with ⟨v', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · rcases h with ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨_, h1 | h1 | h1 | h1⟩ |
              ⟨h1, _⟩ | ⟨_, h1 | h1 | h1 | h1⟩ <;>
              (rw [varV_eq_iff (by omega) (by omega)] at h1; try omega)
            · have : v = v' := h1.1
              subst this; exact absurd (Or.inl h2) (hw.mp (Or.inr (h2 ▸ hyp)))
            · have : v = v' := h1.1
              subst this; exact Or.inl h2
            · have : v = v' := h1.1
              subst this; exact Or.inr (Or.inl h2)
            · have : v = v' := h1.1
              subst this; exact Or.inr (Or.inr h2)
          · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1⟩ <;> exact absurd h1 (varV_ne_clauseV _ _ _ _)
          · rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
            · exact absurd h1 (varV_ne_clauseV _ _ _ _)
            · split_ifs at h1 <;> (rw [varV_eq_iff (by omega) (by omega)] at h1; omega)
      · exfalso
        have h2 : w = varV v 3 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v 3) w := by
          by_contra hn; exact h1 (hw.mpr hn)
        rcases h2 with rfl | hadj
        · exact h1 (Or.inr hyp)
        · rw [redICGraph_adj_iff] at hadj
          rcases hadj with ⟨v', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · rcases h with ⟨h1', _⟩ | ⟨h2', h1' | h1' | h1' | h1'⟩ |
              ⟨h1', _⟩ | ⟨_, h1' | h1' | h1' | h1'⟩ <;>
              (rw [varV_eq_iff (by omega) (by omega)] at h1'; try omega)
            have : v = v' := h1'.1
            subst this; exact h1 (Or.inl h2')
          · rcases h with ⟨h1', _⟩ | ⟨_, h1' | h1'⟩ <;>
              exact absurd h1' (varV_ne_clauseV _ _ _ _)
          · rcases h with ⟨h1', _⟩ | ⟨_, h1'⟩
            · exact absurd h1' (varV_ne_clauseV _ _ _ _)
            · split_ifs at h1' <;> (rw [varV_eq_iff (by omega) (by omega)] at h1'; omega)
    rcases hdiff a haI with rfl | rfl | rfl
    · rcases hdiff b hbI with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl hbS
      · exact Or.inr hbS
    · exact Or.inl haS
    · exact Or.inr haS
  -- 3. Every clause gadget H_j forces all 3 vertices {c_j, a_j, b_j} into S.
  have hclause_forced : ∀ j < φ.length,
      clauseV j 0 ∈ S ∧ clauseV j 1 ∈ S ∧ clauseV j 2 ∈ S := by
    intro j hj
    have hleaf : ∀ r : ℕ, (r = 1 ∨ r = 2) → clauseV j r ∈ S ∧ clauseV j 0 ∈ S := by
      intro r hr
      have hmem : clauseV j r ∈ (redICGraph φ).vertices :=
        mem_redICGraph_vertices.mpr (Or.inr ⟨j, hj, r, by omega, rfl⟩)
      obtain ⟨a, haS, b, hbS, hab, ha, hb⟩ := hdom _ hmem
      have hnbr : ∀ w, (w = clauseV j r ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j r) w) →
          w = clauseV j r ∨ w = clauseV j 0 := by
        intro w hw
        rcases hw with rfl | hadj
        · exact Or.inl rfl
        · rw [redICGraph_adj_iff] at hadj
          rcases hadj with ⟨_, _, h⟩ | ⟨j', _, h⟩ | ⟨_, _, h⟩
          · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1 | h1 | h1⟩ | ⟨h1, _⟩ | ⟨_,
              h1 | h1 | h1 | h1⟩ <;>
              exact absurd h1.symm (varV_ne_clauseV _ _ _ _)
          · rcases h with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩ <;>
              (rw [clauseV_eq_iff (by omega) (by omega)] at h1; try omega)
            · have : j = j' := h1.1
              subst this; exact Or.inr h2
            · have : j = j' := h1.1
              subst this; exact Or.inr h2
          · rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
            · rw [clauseV_eq_iff (by omega) (by omega)] at h1; omega
            · exact absurd h1.symm (varV_ne_clauseV _ _ _ _)
      rcases hnbr a ha with rfl | rfl <;> rcases hnbr b hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨haS, hbS⟩
      · exact ⟨hbS, haS⟩
      · exact absurd rfl hab
    have h1 := hleaf 1 (Or.inl rfl)
    have h2 := hleaf 2 (Or.inr rfl)
    exact ⟨h1.2, h1.1, h2.1⟩
  -- 4. Cardinality counting forces EXACTLY ONE of {varV v 0, varV v 1} in S for every v!
  have hvar_exclusive : ∀ v ∈ φ.distinctVars, ¬(varV v 0 ∈ S ∧ varV v 1 ∈ S) := by
    intro v₀ hv₀ ⟨h0, h1⟩
    let F : ℕ → Finset ℕ := fun v ↦
      {varV v 0, varV v 1, varV v 2, varV v 3, varV v 4, varV v 5, varV v 6, varV v 7}
    let H : ℕ → Finset ℕ := fun j ↦ {clauseV j 0, clauseV j 1, clauseV j 2}
    let Vset := φ.distinctVars.toFinset
    let Cset := Finset.range φ.length
    have hVcard : Vset.card = φ.distinctVars.length :=
      List.toFinset_card_of_nodup φ.nodup_distinctVars
    have hcard_var : ∀ (v : ℕ) (A : Finset ℕ), (∀ k ∈ A, k < 8) →
        (A.image (varV v)).card = A.card := fun v A hA ↦
      Finset.card_image_of_injOn fun a ha b hb h ↦ (varV_inj (hA a ha) (hA b hb) h).2
    have hF_ge7 : ∀ v ∈ Vset, 7 ≤ (S ∩ F v).card := by
      intro v hv
      have hv' : v ∈ φ.distinctVars := List.mem_toFinset.mp hv
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hvar_forced v hv'
      rcases hvar_lit v hv' with hlS | hlS
      · let A : Finset ℕ := {0, 2, 3, 4, 5, 6, 7}
        have hAsub : A.image (varV v) ⊆ S ∩ F v := by
          intro w hw
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F, *]
        have hA8 : ∀ k ∈ A, k < 8 := by decide
        have hAcard : A.card = 7 := by decide
        rw [← hAcard, ← hcard_var v A hA8]
        exact Finset.card_le_card hAsub
      · let A : Finset ℕ := {1, 2, 3, 4, 5, 6, 7}
        have hAsub : A.image (varV v) ⊆ S ∩ F v := by
          intro w hw
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F, *]
        have hA8 : ∀ k ∈ A, k < 8 := by decide
        have hAcard : A.card = 7 := by decide
        rw [← hAcard, ← hcard_var v A hA8]
        exact Finset.card_le_card hAsub
    have hF0_ge8 : 8 ≤ (S ∩ F v₀).card := by
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hvar_forced v₀ hv₀
      have hsub : (Finset.range 8).image (varV v₀) ⊆ S ∩ F v₀ := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.mem_range] at hk
        interval_cases k <;> simp [F, *]
      have hc8 : ((Finset.range 8).image (varV v₀)).card = 8 := by
        rw [hcard_var v₀ (Finset.range 8) (fun _ h ↦ Finset.mem_range.mp h), Finset.card_range]
      exact hc8 ▸ Finset.card_le_card hsub
    have hH_ge3 : ∀ j ∈ Cset, 3 ≤ (S ∩ H j).card := by
      intro j hj
      obtain ⟨h0', h1', h2'⟩ := hclause_forced j (Finset.mem_range.mp hj)
      have hsub : H j ⊆ S ∩ H j := by
        intro w hw
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [H, *]
      have hc3 : (H j).card = 3 := by
        unfold H
        rw [Finset.card_insert_of_notMem (by
              intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h <;> (rw [clauseV_eq_iff (by omega) (by omega)] at h; omega)),
          Finset.card_insert_of_notMem (by
              intro h; simp only [Finset.mem_singleton] at h
              rw [clauseV_eq_iff (by omega) (by omega)] at h; omega),
          Finset.card_singleton]
      exact hc3 ▸ Finset.card_le_card hsub
    have hdisjF : (Vset : Set ℕ).PairwiseDisjoint (fun v ↦ S ∩ F v) := by
      have hF_mem : ∀ v w, w ∈ F v → ∃ k < 8, w = varV v k := fun v w hw ↦ by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨k₁, hk₁, rfl⟩ := hF_mem v₁ w (Finset.mem_inter.mp hw1).2
      obtain ⟨k₂, hk₂, heq⟩ := hF_mem v₂ _ (Finset.mem_inter.mp hw2).2
      exact hne (varV_inj hk₁ hk₂ heq).1
    have hdisjH : (Cset : Set ℕ).PairwiseDisjoint (fun j ↦ S ∩ H j) := by
      have hH_mem : ∀ j w, w ∈ H j → ∃ r < 3, w = clauseV j r := fun j w hw ↦ by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨r₁, hr₁, rfl⟩ := hH_mem j₁ w (Finset.mem_inter.mp hw1).2
      obtain ⟨r₂, hr₂, heq⟩ := hH_mem j₂ _ (Finset.mem_inter.mp hw2).2
      exact hne (clauseV_inj hr₁ hr₂ heq).1
    have hdisjFH : Disjoint (Vset.biUnion fun v ↦ S ∩ F v) (Cset.biUnion fun j ↦ S ∩ H j) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hw1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hw2
      have h1' := (Finset.mem_inter.mp hv).2
      have h2' := (Finset.mem_inter.mp hj).2
      simp only [F, H, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      rcases h1' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2' with h | h | h <;> exact varV_ne_clauseV _ _ _ _ h
    have hsubS : (Vset.biUnion fun v ↦ S ∩ F v) ∪ (Cset.biUnion fun j ↦ S ∩ H j) ⊆ S := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).1
      · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).1
    have hsumF : 7 * Vset.card + 1 ≤ ∑ v ∈ Vset, (S ∩ F v).card := by
      have hv0_mem : v₀ ∈ Vset := List.mem_toFinset.mpr hv₀
      rw [← Finset.add_sum_erase _ _ hv0_mem]
      have hrest : 7 * (Vset.erase v₀).card ≤ ∑ v ∈ Vset.erase v₀, (S ∩ F v).card := by
        calc 7 * (Vset.erase v₀).card = ∑ _v ∈ Vset.erase v₀, 7 := by simp [mul_comm]
          _ ≤ ∑ v ∈ Vset.erase v₀, (S ∩ F v).card :=
            Finset.sum_le_sum fun v hv ↦ hF_ge7 v (Finset.mem_of_mem_erase hv)
      have herase : (Vset.erase v₀).card + 1 = Vset.card := Finset.card_erase_add_one hv0_mem
      omega
    have hsumH : 3 * φ.length ≤ ∑ j ∈ Cset, (S ∩ H j).card := by
      calc 3 * φ.length = ∑ _j ∈ Cset, 3 := by simp [Cset, mul_comm]
        _ ≤ ∑ j ∈ Cset, (S ∩ H j).card := Finset.sum_le_sum hH_ge3
    have hle := Finset.card_le_card hsubS
    rw [Finset.card_union_of_disjoint hdisjFH, Finset.card_biUnion hdisjF,
      Finset.card_biUnion hdisjH] at hle
    omega
  -- 5. Define assignment σ v := decide (varV v 0 ∈ S) and verify φ.eval σ = true!
  refine ⟨fun v ↦ decide (varV v 0 ∈ S), ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hc_mem : clauseV j 0 ∈ (redICGraph φ).vertices :=
    mem_redICGraph_vertices.mpr (Or.inr ⟨j, hj, 0, by omega, rfl⟩)
  have ha_mem : clauseV j 1 ∈ (redICGraph φ).vertices :=
    mem_redICGraph_vertices.mpr (Or.inr ⟨j, hj, 1, by omega, rfl⟩)
  obtain ⟨a, haS, b, hbS, hab, haI, hbI⟩ := hdist _ hc_mem _ ha_mem
    (by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega)
  have hdiff_c : ∀ w,
      ((w = clauseV j 0 ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j 0) w) ↔
        ¬(w = clauseV j 1 ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j 1) w)) →
      w = clauseV j 2 ∨
        ∃ o ∈ occurrences φ, o.clause = j ∧ w = varV o.lit.1 (if o.lit.2 then 0 else 1) := by
    intro w hw
    have hca : (redICGraph φ).toSimpleGraph.Adj (clauseV j 0) (clauseV j 1) := by
      rw [redICGraph_adj_iff]; exact Or.inr (Or.inl ⟨j, hj, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
    by_cases h1 : w = clauseV j 0 ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j 0) w
    · rcases h1 with rfl | hadj
      · exact absurd (Or.inr hca.symm) (hw.mp (Or.inl rfl))
      · rw [redICGraph_adj_iff] at hadj
        rcases hadj with ⟨_, _, h⟩ | ⟨j', _, h⟩ | ⟨o, ho, h⟩
        · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1 | h1 | h1⟩ | ⟨h1, _⟩ | ⟨_,
            h1 | h1 | h1 | h1⟩ <;>
            exact absurd h1.symm (varV_ne_clauseV _ _ _ _)
        · rcases h with ⟨h1, h2 | h2⟩ | ⟨_, h1 | h1⟩ <;>
            (rw [clauseV_eq_iff (by omega) (by omega)] at h1; try omega)
          · have : j = j' := h1.1
            subst this; exact absurd (Or.inl h2) (hw.mp (Or.inr (h2 ▸ hca)))
          · have : j = j' := h1.1
            subst this; exact Or.inl h2
        · rcases h with ⟨h1, h2⟩ | ⟨_, h1⟩
          · have ⟨hj_eq, _⟩ := clauseV_inj (by omega) (by omega) h1
            exact Or.inr ⟨o, ho, hj_eq.symm, h2⟩
          · exact absurd h1.symm (varV_ne_clauseV _ _ _ _)
    · exfalso
      have h2 : w = clauseV j 1 ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j 1) w := by
        by_contra hn; exact h1 (hw.mpr hn)
      rcases h2 with rfl | hadj
      · exact h1 (Or.inr hca)
      · rw [redICGraph_adj_iff] at hadj
        rcases hadj with ⟨_, _, h⟩ | ⟨j', _, h⟩ | ⟨_, _, h⟩
        · rcases h with ⟨h1', _⟩ | ⟨_, h1' | h1' | h1' | h1'⟩ | ⟨h1', _⟩ | ⟨_,
            h1' | h1' | h1' | h1'⟩ <;>
            exact absurd h1'.symm (varV_ne_clauseV _ _ _ _)
        · rcases h with ⟨h1', _⟩ | ⟨h2', h1' | h1'⟩ <;>
            (rw [clauseV_eq_iff (by omega) (by omega)] at h1'; try omega)
          have : j = j' := h1'.1
          subst this; exact h1 (Or.inl h2')
        · rcases h with ⟨h1', _⟩ | ⟨_, h1'⟩
          · rw [clauseV_eq_iff (by omega) (by omega)] at h1'; omega
          · exact absurd h1'.symm (varV_ne_clauseV _ _ _ _)
  obtain ⟨o, ho, hoc, hoS⟩ : ∃ o ∈ occurrences φ, o.clause = j ∧
      varV o.lit.1 (if o.lit.2 then 0 else 1) ∈ S := by
    rcases hdiff_c a haI with rfl | ⟨o, ho, hoc, rfl⟩
    · rcases hdiff_c b hbI with rfl | ⟨o, ho, hoc, rfl⟩
      · exact absurd rfl hab
      · exact ⟨o, ho, hoc, hbS⟩
    · exact ⟨o, ho, hoc, haS⟩
  obtain ⟨h1, h2, hlit_eq⟩ := mem_occurrences.mp ho
  rw [Clause.eval_eq_true_iff]
  refine ⟨o.lit, ?_, ?_⟩
  · rcases o with ⟨oc, opos, olit⟩
    dsimp only at hoc h1 h2 hlit_eq
    subst hoc
    rw [hlit_eq]
    exact List.getElem_mem h2
  · have hv_mem : o.lit.1 ∈ φ.distinctVars :=
      CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho)
    cases hb : o.lit.2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hoS
      have hnot0 : varV o.lit.1 0 ∉ S := fun h0 ↦ hvar_exclusive _ hv_mem ⟨h0, hoS⟩
      simp [hnot0]
    · simp only [hb, ↓reduceIte] at hoS
      simp [hoS]

/-- Backward direction of `toRedIC_mem_iff`: a satisfying assignment for an exact-3-distinct
formula `φ` yields a RED:IC of size `≤ 7N + 3M` on `redICGraph φ`. -/
private theorem redICGraph_mem_of_sat (φ : CNF ℕ) (hexact : φ.IsExactThreeDistinct)
    (hK_lo : 2 ≤ 7 * φ.distinctVars.length + 3 * φ.length)
    (hK_hi : 7 * φ.distinctVars.length + 3 * φ.length ≤ (redICGraph φ).vertices.toFinset.card)
    (h : ∃ σ, φ.eval σ = true) :
    RedICInstance.mk (redICGraph φ) (7 * φ.distinctVars.length + 3 * φ.length) ∈ RedIC := by
  rw [mem_RedIC_iff]
  refine ⟨hK_lo, hK_hi, ?_⟩
  rcases h with ⟨σ, hσ⟩
  let S : Finset ℕ :=
    (φ.distinctVars.toFinset.biUnion fun v ↦
      {varV v (if σ v then 0 else 1), varV v 2, varV v 3, varV v 4,
       varV v 5, varV v 6, varV v 7}) ∪
    ((Finset.range φ.length).biUnion fun j ↦ {clauseV j 0, clauseV j 1, clauseV j 2})
  have hS_var : ∀ v ∈ φ.distinctVars,
      varV v 2 ∈ S ∧ varV v 3 ∈ S ∧ varV v 4 ∈ S ∧ varV v 5 ∈ S ∧ varV v 6 ∈ S ∧
      varV v 7 ∈ S ∧ varV v (if σ v then 0 else 1) ∈ S := by
    intro v hv
    have hv' : v ∈ φ.distinctVars.toFinset := List.mem_toFinset.mpr hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨v, hv', by simp⟩
  have hS_clause : ∀ j < φ.length,
      clauseV j 0 ∈ S ∧ clauseV j 1 ∈ S ∧ clauseV j 2 ∈ S := by
    intro j hj
    have hj' : j ∈ Finset.range φ.length := Finset.mem_range.mpr hj
    refine ⟨?_, ?_, ?_⟩ <;>
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, hj', by simp⟩
  have hScard : S.card ≤ 7 * φ.distinctVars.length + 3 * φ.length := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (φ.distinctVars.toFinset.biUnion fun v ↦
        {varV v (if σ v then 0 else 1), varV v 2, varV v 3, varV v 4,
         varV v 5, varV v 6, varV v 7}).card ≤ 7 * φ.distinctVars.length := by
      calc _ ≤ ∑ v ∈ φ.distinctVars.toFinset,
            ({varV v (if σ v then 0 else 1), varV v 2, varV v 3, varV v 4,
              varV v 5, varV v 6, varV v 7} : Finset ℕ).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ φ.distinctVars.toFinset, 7 := Finset.sum_le_sum fun v _ ↦ by
            have := Finset.card_insert_le (varV v (if σ v then 0 else 1))
              {varV v 2, varV v 3, varV v 4, varV v 5, varV v 6, varV v 7}
            have := Finset.card_insert_le (varV v 2)
              {varV v 3, varV v 4, varV v 5, varV v 6, varV v 7}
            have := Finset.card_insert_le (varV v 3)
              {varV v 4, varV v 5, varV v 6, varV v 7}
            have := Finset.card_insert_le (varV v 4) {varV v 5, varV v 6, varV v 7}
            have := Finset.card_insert_le (varV v 5) {varV v 6, varV v 7}
            have := Finset.card_insert_le (varV v 6) {varV v 7}
            simp only [Finset.card_singleton] at *
            omega
        _ = 7 * φ.distinctVars.length := by
            rw [Finset.sum_const, smul_eq_mul,
              List.toFinset_card_of_nodup φ.nodup_distinctVars, mul_comm]
    have h2 : ((Finset.range φ.length).biUnion fun j ↦
        {clauseV j 0, clauseV j 1, clauseV j 2}).card ≤ 3 * φ.length := by
      calc _ ≤ ∑ j ∈ Finset.range φ.length,
            ({clauseV j 0, clauseV j 1, clauseV j 2} : Finset ℕ).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range φ.length, 3 := Finset.sum_le_sum fun j _ ↦ by
            have := Finset.card_insert_le (clauseV j 0) {clauseV j 1, clauseV j 2}
            have := Finset.card_insert_le (clauseV j 1) {clauseV j 2}
            simp only [Finset.card_singleton] at *
            omega
        _ = 3 * φ.length := by simp [mul_comm]
    omega
  have hadj_v_gen : ∀ v ∈ φ.distinctVars, ∀ a b,
      ((a = 2 ∧ (b = 3 ∨ b = 4 ∨ b = 0 ∨ b = 1)) ∨
       (b = 2 ∧ (a = 3 ∨ a = 4 ∨ a = 0 ∨ a = 1)) ∨
       (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 0 ∨ b = 1)) ∨
       (b = 5 ∧ (a = 6 ∨ a = 7 ∨ a = 0 ∨ a = 1))) →
      (redICGraph φ).toSimpleGraph.Adj (varV v a) (varV v b) := by
    intro v hv a b hab
    rw [redICGraph_adj_iff]
    left; refine ⟨v, hv, ?_⟩
    rcases hab with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩))
  have hF_dom2 : ∀ v ∈ φ.distinctVars, ∀ k < 8,
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (a = varV v k ∨ (redICGraph φ).toSimpleGraph.Adj (varV v k) a) ∧
        (b = varV v k ∨ (redICGraph φ).toSimpleGraph.Adj (varV v k) b) ∧
        (∃ ka, ka ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) ∧ a = varV v ka) ∧
        (∃ kb, kb ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) ∧ b = varV v kb) := by
    intro v hv k hk
    obtain ⟨h2, h3, h4, h5, h6, h7, _⟩ := hS_var v hv
    interval_cases k
    · exact ⟨varV v 2, h2, varV v 5, h5, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inr (hadj_v_gen v hv 0 2 (by omega)), Or.inr (hadj_v_gen v hv 0 5 (by omega)),
        ⟨2, by simp, rfl⟩, ⟨5, by simp, rfl⟩⟩
    · exact ⟨varV v 2, h2, varV v 5, h5, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inr (hadj_v_gen v hv 1 2 (by omega)), Or.inr (hadj_v_gen v hv 1 5 (by omega)),
        ⟨2, by simp, rfl⟩, ⟨5, by simp, rfl⟩⟩
    · exact ⟨varV v 3, h3, varV v 4, h4, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inr (hadj_v_gen v hv 2 3 (by omega)), Or.inr (hadj_v_gen v hv 2 4 (by omega)),
        ⟨3, by simp, rfl⟩, ⟨4, by simp, rfl⟩⟩
    · exact ⟨varV v 3, h3, varV v 2, h2, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr (hadj_v_gen v hv 3 2 (by omega)),
        ⟨3, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩
    · exact ⟨varV v 4, h4, varV v 2, h2, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr (hadj_v_gen v hv 4 2 (by omega)),
        ⟨4, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩
    · exact ⟨varV v 6, h6, varV v 7, h7, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inr (hadj_v_gen v hv 5 6 (by omega)), Or.inr (hadj_v_gen v hv 5 7 (by omega)),
        ⟨6, by simp, rfl⟩, ⟨7, by simp, rfl⟩⟩
    · exact ⟨varV v 6, h6, varV v 5, h5, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr (hadj_v_gen v hv 6 5 (by omega)),
        ⟨6, by simp, rfl⟩, ⟨5, by simp, rfl⟩⟩
    · exact ⟨varV v 7, h7, varV v 5, h5, by rw [ne_eq, varV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr (hadj_v_gen v hv 7 5 (by omega)),
        ⟨7, by simp, rfl⟩, ⟨5, by simp, rfl⟩⟩
  -- Helper: no vertex in {2..7} of F_v is in N[w] for any w outside F_v!
  have hF_core_not_nbr : ∀ (v ka : ℕ), ka ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) →
      ∀ w : ℕ, ((∃ v', v' ≠ v ∧ ∃ k' < 8, w = varV v' k') ∨ (∃ j, ∃ r < 3, w = clauseV j r)) →
      ¬(varV v ka = w ∨ (redICGraph φ).toSimpleGraph.Adj w (varV v ka)) :=
    fun _ _ hka _ hw ↦ redICGraph_varCore_not_nbr φ hka hw
  -- Helper: no vertex in H_j is in N[w] for any w ∈ H_{j'} with j' ≠ j!
  have hH_not_nbr : ∀ (j r : ℕ), r < 3 → ∀ (j' r' : ℕ), j' ≠ j → r' < 3 →
      ¬(clauseV j r = clauseV j' r' ∨
        (redICGraph φ).toSimpleGraph.Adj (clauseV j' r') (clauseV j r)) := by
    intro j r hr j' r' hne hr' h
    rcases h with heq | hadj
    · rw [clauseV_eq_iff (by omega) (by omega)] at heq; omega
    · rw [redICGraph_adj_iff] at hadj
      rcases hadj with ⟨_, _, h⟩ | ⟨j'', _, h⟩ | ⟨_, _, h⟩
      · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1 | h1 | h1⟩ | ⟨h1, _⟩ | ⟨_, h1 | h1 | h1 | h1⟩ <;>
          exact varV_ne_clauseV _ _ _ _ h1.symm
      · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
          (rw [clauseV_eq_iff (by omega) (by omega)] at h1 h2; omega)
      · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact varV_ne_clauseV _ _ _ _ h2.symm
  -- Helper: every vertex in H_j has 2 detectors in H_j!
  have hH_dom2 : ∀ j < φ.length, ∀ r < 3,
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (a = clauseV j r ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j r) a) ∧
        (b = clauseV j r ∨ (redICGraph φ).toSimpleGraph.Adj (clauseV j r) b) ∧
        (∃ ra < 3, a = clauseV j ra) ∧ (∃ rb < 3, b = clauseV j rb) := by
    intro j hj r hr
    obtain ⟨h0, h1, h2⟩ := hS_clause j hj
    have h01 : (redICGraph φ).toSimpleGraph.Adj (clauseV j 0) (clauseV j 1) := by
      rw [redICGraph_adj_iff]; exact Or.inr (Or.inl ⟨j, hj, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
    have h02 : (redICGraph φ).toSimpleGraph.Adj (clauseV j 0) (clauseV j 2) := by
      rw [redICGraph_adj_iff]; exact Or.inr (Or.inl ⟨j, hj, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
    interval_cases r
    · exact ⟨clauseV j 1, h1, clauseV j 2, h2,
        by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega,
        Or.inr h01, Or.inr h02, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩⟩
    · exact ⟨clauseV j 1, h1, clauseV j 0, h0,
        by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr h01.symm, ⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
    · exact ⟨clauseV j 2, h2, clauseV j 0, h0,
        by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega,
        Or.inl rfl, Or.inr h02.symm, ⟨2, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
  -- Now prove all 4 conditions for `S`!
  refine ⟨S, fun w hw ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, hScard⟩
  · rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨v, hv, hw'⟩ := Finset.mem_biUnion.mp h1
      have hv' : v ∈ φ.distinctVars := List.mem_toFinset.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rw [mem_redICGraph_vertices]
      left; refine ⟨v, hv', ?_⟩
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨if σ v then 0 else 1, by split_ifs <;> omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
      · exact ⟨7, by omega, rfl⟩
    · obtain ⟨j, hj, hw'⟩ := Finset.mem_biUnion.mp h2
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rw [mem_redICGraph_vertices]
      right; refine ⟨j, hj, ?_⟩
      rcases hw' with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  · rcases mem_redICGraph_vertices.mp hu with ⟨v, hv, k, hk, rfl⟩ | ⟨j, hj, r, hr, rfl⟩
    · obtain ⟨a, haS, b, hbS, hab, ha, hb, _, _⟩ := hF_dom2 v hv k hk
      exact ⟨a, haS, b, hbS, hab, ha, hb⟩
    · obtain ⟨a, haS, b, hbS, hab, ha, hb, _, _⟩ := hH_dom2 j hj r hr
      exact ⟨a, haS, b, hbS, hab, ha, hb⟩
  · -- 2-distinguishing for ALL distinct pairs (u, v)!
    rcases mem_redICGraph_vertices.mp hu with ⟨v₁, hv₁, k₁, hk₁, rfl⟩ | ⟨j₁, hj₁, r₁, hr₁, rfl⟩
    · rcases mem_redICGraph_vertices.mp hv with ⟨v₂, hv₂, k₂, hk₂, rfl⟩ | ⟨j₂, hj₂, r₂, hr₂, rfl⟩
      · by_cases hv12 : v₁ = v₂
        · subst hv12
          have hk12 : k₁ ≠ k₂ := fun h ↦ huv (by rw [h])
          obtain ⟨h2, h3, h4, h5, h6, h7, hlit⟩ := hS_var v₁ hv₁
          have hnot_v : ∀ a b, a < 8 → b < 8 →
              ¬(a = b ∨
                (a = 2 ∧ (b = 3 ∨ b = 4 ∨ b = 0 ∨ b = 1)) ∨
                (b = 2 ∧ (a = 3 ∨ a = 4 ∨ a = 0 ∨ a = 1)) ∨
                (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 0 ∨ b = 1)) ∨
                (b = 5 ∧ (a = 6 ∨ a = 7 ∨ a = 0 ∨ a = 1))) →
              ¬(varV v₁ b = varV v₁ a ∨
                (redICGraph φ).toSimpleGraph.Adj (varV v₁ a) (varV v₁ b)) :=
            fun _ _ ha hb hna ↦ redICGraph_var_not_nbr φ v₁ ha hb hna
          have hsym_in : ∀ m : ℕ, m < 8 →
              ((m = k₁ ∨ (m = 2 ∧ (k₁ = 3 ∨ k₁ = 4 ∨ k₁ = 0 ∨ k₁ = 1)) ∨
                (k₁ = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 0 ∨ m = 1)) ∨
                (m = 5 ∧ (k₁ = 6 ∨ k₁ = 7 ∨ k₁ = 0 ∨ k₁ = 1)) ∨
                (k₁ = 5 ∧ (m = 6 ∨ m = 7 ∨ m = 0 ∨ m = 1))) ↔
               ¬(m = k₂ ∨ (m = 2 ∧ (k₂ = 3 ∨ k₂ = 4 ∨ k₂ = 0 ∨ k₂ = 1)) ∨
                (k₂ = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 0 ∨ m = 1)) ∨
                (m = 5 ∧ (k₂ = 6 ∨ k₂ = 7 ∨ k₂ = 0 ∨ k₂ = 1)) ∨
                (k₂ = 5 ∧ (m = 6 ∨ m = 7 ∨ m = 0 ∨ m = 1)))) →
              ((varV v₁ m = varV v₁ k₁ ∨
                (redICGraph φ).toSimpleGraph.Adj (varV v₁ k₁) (varV v₁ m)) ↔
               ¬(varV v₁ m = varV v₁ k₂ ∨
                 (redICGraph φ).toSimpleGraph.Adj (varV v₁ k₂) (varV v₁ m))) := by
            intro m hm hiff
            have hmk : ∀ k < 8,
                (varV v₁ m = varV v₁ k ∨
                  (redICGraph φ).toSimpleGraph.Adj (varV v₁ k) (varV v₁ m)) ↔
                (m = k ∨ (m = 2 ∧ (k = 3 ∨ k = 4 ∨ k = 0 ∨ k = 1)) ∨
                 (k = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 0 ∨ m = 1)) ∨
                 (m = 5 ∧ (k = 6 ∨ k = 7 ∨ k = 0 ∨ k = 1)) ∨
                 (k = 5 ∧ (m = 6 ∨ m = 7 ∨ m = 0 ∨ m = 1))) := fun k hk ↦ by
              constructor
              · intro h; by_contra hn; exact hnot_v k m hk hm (by omega) h
              · intro h; rcases h with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (hadj_v_gen v₁ hv₁ k m (by omega))
            rw [hmk k₁ hk₁, hmk k₂ hk₂]; exact hiff
          have hpair01 :
              ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
                ((a = varV v₁ 0 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v₁ 0) a) ↔
                  ¬(a = varV v₁ 1 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v₁ 1) a)) ∧
                ((b = varV v₁ 0 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v₁ 0) b) ↔
                  ¬(b = varV v₁ 1 ∨ (redICGraph φ).toSimpleGraph.Adj (varV v₁ 1) b)) := by
            obtain ⟨o, ho, hov⟩ := exists_occurrence_of_mem_vars (CNF.mem_distinctVars.mp hv₁)
            obtain ⟨hj_lt, hp_lt, hlit_eq⟩ := mem_occurrences.mp ho
            have hc_in : clauseV o.clause 0 ∈ S := (hS_clause o.clause hj_lt).1
            have hc_adj_iff : ∀ s : Bool,
                (clauseV o.clause 0 = varV v₁ (if s then 0 else 1) ∨
                  (redICGraph φ).toSimpleGraph.Adj (varV v₁ (if s then 0 else 1))
                    (clauseV o.clause 0)) ↔
                s = o.lit.2 := by
              intro s
              constructor
              · intro h
                rcases h with heq | hadj
                · exact absurd heq.symm (varV_ne_clauseV _ _ _ _)
                · rw [redICGraph_adj_iff] at hadj
                  rcases hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨o', ho', h⟩
                  · rcases h with ⟨_, h2 | h2 | h2 | h2⟩ | ⟨h2, _⟩ |
                      ⟨_, h2 | h2 | h2 | h2⟩ | ⟨h2, _⟩ <;>
                      exact absurd h2.symm (varV_ne_clauseV _ _ _ _)
                  · rcases h with ⟨h1, _⟩ | ⟨_, h1 | h1⟩ <;>
                      exact absurd h1 (varV_ne_clauseV _ _ _ _)
                  · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
                    · exact absurd h1 (varV_ne_clauseV _ _ _ _)
                    · have ⟨hc_eq, _⟩ := clauseV_inj (by omega) (by omega) h1
                      have ⟨hv_eq, hb_eq⟩ := varV_inj (by split_ifs <;> omega)
                        (by split_ifs <;> omega) h2
                      obtain ⟨hj', hp', hlit'⟩ := mem_occurrences.mp ho'
                      have hnodup : (φ[o.clause].map Prod.fst).Nodup :=
                        (hexact _ (List.getElem_mem hj_lt)).2
                      have hpos_eq : o.pos = o'.pos := by
                        have h1' : (φ[o.clause].map Prod.fst)[o.pos]'(by simp [hp_lt]) = v₁ := by
                          simp [← hlit_eq, hov]
                        have h2' :
                            (φ[o.clause].map Prod.fst)[o'.pos]'(by simp [hc_eq, hp']) = v₁ := by
                          simp [hc_eq, ← hlit', ← hv_eq]
                        exact (List.Nodup.getElem_inj_iff hnodup).mp (h1'.trans h2'.symm)
                      have hlit_same : o.lit = o'.lit := by
                        rw [hlit_eq, hlit']
                        simp only [hc_eq, hpos_eq]
                      rw [← hlit_same] at hb_eq
                      cases s <;> cases hb : o.lit.2
                      · rfl
                      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_eq; omega
                      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_eq; omega
                      · rfl
              · rintro rfl
                right
                rw [redICGraph_adj_iff]
                exact Or.inr (Or.inr ⟨o, ho, Or.inr ⟨rfl, by rw [hov]⟩⟩)
            have hc_sym :
                ((clauseV o.clause 0 = varV v₁ 0 ∨
                    (redICGraph φ).toSimpleGraph.Adj (varV v₁ 0) (clauseV o.clause 0)) ↔
                  ¬(clauseV o.clause 0 = varV v₁ 1 ∨
                    (redICGraph φ).toSimpleGraph.Adj (varV v₁ 1) (clauseV o.clause 0))) := by
              have ht := hc_adj_iff true
              have hf := hc_adj_iff false
              simp only [↓reduceIte, Bool.false_eq_true] at ht hf
              rw [ht, hf]
              cases o.lit.2 <;> decide
            refine ⟨varV v₁ (if σ v₁ then 0 else 1), hlit, clauseV o.clause 0, hc_in,
              varV_ne_clauseV _ _ _ _, ?_, hc_sym⟩
            cases hσv : σ v₁
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun h ↦ absurd h (hnot_v 0 1 (by omega) (by omega) (by omega)),
                fun hn ↦ absurd (Or.inl trivial) hn⟩
            · simp only [↓reduceIte]
              refine ⟨fun _ h ↦ hnot_v 1 0 (by omega) (by omega) (by omega) h,
                fun _ ↦ Or.inl trivial⟩
          by_cases h01 : k₁ < 2 ∧ k₂ < 2
          · rcases (by omega : (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 0)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpair01
            · obtain ⟨a, haS, b, hbS, hab, ha, hb⟩ := hpair01
              exact ⟨a, haS, b, hbS, hab,
                ⟨fun h1 h0 ↦ ha.mp h0 h1, fun h0 ↦ by_contra fun h1 ↦ h0 (ha.mpr h1)⟩,
                ⟨fun h1 h0 ↦ hb.mp h0 h1, fun h0 ↦ by_contra fun h1 ↦ h0 (hb.mpr h1)⟩⟩
          · obtain ⟨a, b, hab, ha_mem, hb_mem, ha_diff, hb_diff⟩ :=
              varGadget_internal_dist2 (σ v₁) ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
                (fun h ↦ hk12 (congrArg Fin.val h)) h01
            have hmem_S : ∀ m : Fin 8, (2 ≤ m.val ∨ m.val = if σ v₁ then 0 else 1) →
                varV v₁ m.val ∈ S := by
              intro m hm
              rcases hm with hm2 | hmeq
              · have : m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 6 ∨
                    m.val = 7 := by omega
                rcases this with h | h | h | h | h | h <;> rw [h] <;> assumption
              · rw [hmeq]; exact hlit
            have hsym_of : ∀ m : Fin 8,
                (varGadgetClosedNbr ⟨k₁, hk₁⟩ m != varGadgetClosedNbr ⟨k₂, hk₂⟩ m) = true →
                ((varV v₁ m.val = varV v₁ k₁ ∨
                    (redICGraph φ).toSimpleGraph.Adj (varV v₁ k₁) (varV v₁ m.val)) ↔
                  ¬(varV v₁ m.val = varV v₁ k₂ ∨
                    (redICGraph φ).toSimpleGraph.Adj (varV v₁ k₂) (varV v₁ m.val))) := by
              intro m hm
              refine hsym_in m.val m.isLt ?_
              rw [← varGadgetClosedNbr_iff ⟨k₁, hk₁⟩ m, ← varGadgetClosedNbr_iff ⟨k₂, hk₂⟩ m]
              cases h1 : varGadgetClosedNbr ⟨k₁, hk₁⟩ m <;>
                cases h2 : varGadgetClosedNbr ⟨k₂, hk₂⟩ m <;>
                simp [h1, h2] at hm ⊢
            exact ⟨varV v₁ a.val, hmem_S a ha_mem, varV v₁ b.val, hmem_S b hb_mem,
              fun h ↦ hab (Fin.ext (varV_inj a.isLt b.isLt h).2),
              hsym_of a ha_diff, hsym_of b hb_diff⟩
        · obtain ⟨a, haS, b, hbS, hab, ha, hb, ⟨ka, hka, rfl⟩, ⟨kb, hkb, rfl⟩⟩ :=
            hF_dom2 v₁ hv₁ k₁ hk₁
          have hna := hF_core_not_nbr v₁ ka hka (varV v₂ k₂) (Or.inl ⟨v₂, Ne.symm hv12, k₂,
            hk₂, rfl⟩)
          have hnb := hF_core_not_nbr v₁ kb hkb (varV v₂ k₂) (Or.inl ⟨v₂, Ne.symm hv12, k₂,
            hk₂, rfl⟩)
          exact ⟨varV v₁ ka, haS, varV v₁ kb, hbS, hab,
            ⟨fun _ ↦ hna, fun _ ↦ ha⟩, ⟨fun _ ↦ hnb, fun _ ↦ hb⟩⟩
      · obtain ⟨a, haS, b, hbS, hab, ha, hb, ⟨ka, hka, rfl⟩, ⟨kb, hkb, rfl⟩⟩ :=
          hF_dom2 v₁ hv₁ k₁ hk₁
        have hna := hF_core_not_nbr v₁ ka hka (clauseV j₂ r₂) (Or.inr ⟨j₂, r₂, hr₂, rfl⟩)
        have hnb := hF_core_not_nbr v₁ kb hkb (clauseV j₂ r₂) (Or.inr ⟨j₂, r₂, hr₂, rfl⟩)
        exact ⟨varV v₁ ka, haS, varV v₁ kb, hbS, hab,
          ⟨fun _ ↦ hna, fun _ ↦ ha⟩, ⟨fun _ ↦ hnb, fun _ ↦ hb⟩⟩
    · rcases mem_redICGraph_vertices.mp hv with ⟨v₂, hv₂, k₂, hk₂, rfl⟩ | ⟨j₂, hj₂, r₂, hr₂, rfl⟩
      · obtain ⟨a, haS, b, hbS, hab, ha, hb, ⟨ka, hka, rfl⟩, ⟨kb, hkb, rfl⟩⟩ :=
          hF_dom2 v₂ hv₂ k₂ hk₂
        have hna := hF_core_not_nbr v₂ ka hka (clauseV j₁ r₁) (Or.inr ⟨j₁, r₁, hr₁, rfl⟩)
        have hnb := hF_core_not_nbr v₂ kb hkb (clauseV j₁ r₁) (Or.inr ⟨j₁, r₁, hr₁, rfl⟩)
        exact ⟨varV v₂ ka, haS, varV v₂ kb, hbS, hab,
          ⟨fun h ↦ absurd h hna, fun hn ↦ absurd ha hn⟩,
          ⟨fun h ↦ absurd h hnb, fun hn ↦ absurd hb hn⟩⟩
      · by_cases hj12 : j₁ = j₂
        · subst hj12
          have hr12 : r₁ ≠ r₂ := fun h ↦ huv (by rw [h])
          obtain ⟨h0, h1, h2⟩ := hS_clause j₁ hj₁
          have hsat_j : Clause.eval σ φ[j₁] = true :=
            ((CNF.eval_eq_true_iff σ φ).mp hσ) _ (List.getElem_mem hj₁)
          obtain ⟨l, hl_mem, hl_true⟩ := (Clause.eval_eq_true_iff σ φ[j₁]).mp hsat_j
          obtain ⟨pos, hpos_lt, rfl⟩ := List.mem_iff_getElem.mp hl_mem
          let o : Occurrence ℕ := ⟨j₁, pos, φ[j₁][pos]⟩
          have ho_mem : o ∈ occurrences φ := mem_occurrences.mpr ⟨hj₁, hpos_lt, rfl⟩
          have hv_mem : o.lit.1 ∈ φ.distinctVars :=
            CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho_mem)
          have hlit_in_S : varV o.lit.1 (if o.lit.2 then 0 else 1) ∈ S := by
            have hpol : o.lit.2 = σ o.lit.1 := hl_true.symm
            rw [hpol]
            exact (hS_var o.lit.1 hv_mem).2.2.2.2.2.2
          have hc_adj_lit : (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ 0)
              (varV o.lit.1 (if o.lit.2 then 0 else 1)) := by
            rw [redICGraph_adj_iff]; exact Or.inr (Or.inr ⟨o, ho_mem, Or.inl ⟨rfl, rfl⟩⟩)
          have hleaf_not_lit : ∀ r, (r = 1 ∨ r = 2) →
              ¬(varV o.lit.1 (if o.lit.2 then 0 else 1) = clauseV j₁ r ∨
                (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ r)
                  (varV o.lit.1 (if o.lit.2 then 0 else 1))) := by
            intro r hr h
            rcases h with heq | hadj
            · exact varV_ne_clauseV _ _ _ _ heq
            · rw [redICGraph_adj_iff] at hadj
              rcases hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · rcases h with ⟨h1', _⟩ | ⟨_, h1' | h1' | h1' | h1'⟩ | ⟨h1', _⟩ | ⟨_,
                  h1' | h1' | h1' | h1'⟩ <;>
                  exact varV_ne_clauseV _ _ _ _ h1'.symm
              · rcases h with ⟨_, h2' | h2'⟩ | ⟨h2', _⟩ <;>
                  exact varV_ne_clauseV _ _ _ _ h2'
              · rcases h with ⟨h1', _⟩ | ⟨_, h1'⟩
                · rw [clauseV_eq_iff (by omega) (by omega)] at h1'; omega
                · exact varV_ne_clauseV _ _ _ _ h1'.symm
          have h01 : (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ 0) (clauseV j₁ 1) := by
            rw [redICGraph_adj_iff]; exact Or.inr (Or.inl ⟨j₁, hj₁, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
          have h02 : (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ 0) (clauseV j₁ 2) := by
            rw [redICGraph_adj_iff]; exact Or.inr (Or.inl ⟨j₁, hj₁, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
          have hnot12 : ¬(clauseV j₁ 2 = clauseV j₁ 1 ∨
              (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ 1) (clauseV j₁ 2)) := by
            rintro (heq | hadj)
            · rw [clauseV_eq_iff (by omega) (by omega)] at heq; omega
            · rw [redICGraph_adj_iff] at hadj
              rcases hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · rcases h with ⟨h1', _⟩ | ⟨_, h1' | h1' | h1' | h1'⟩ | ⟨h1', _⟩ | ⟨_,
                  h1' | h1' | h1' | h1'⟩ <;>
                  exact varV_ne_clauseV _ _ _ _ h1'.symm
              · rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;>
                  (rw [clauseV_eq_iff (by omega) (by omega)] at h1'; omega)
              · rcases h with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> exact varV_ne_clauseV _ _ _ _ h2'.symm
          have hnot21 : ¬(clauseV j₁ 1 = clauseV j₁ 2 ∨
              (redICGraph φ).toSimpleGraph.Adj (clauseV j₁ 2) (clauseV j₁ 1)) := by
            rintro (heq | hadj)
            · rw [clauseV_eq_iff (by omega) (by omega)] at heq; omega
            · exact hnot12 (Or.inr hadj.symm)
          interval_cases r₁ <;> interval_cases r₂ <;> try exact absurd rfl hr12
          · exact ⟨clauseV j₁ 2, h2, varV o.lit.1 (if o.lit.2 then 0 else 1), hlit_in_S,
              (varV_ne_clauseV _ _ _ _).symm,
              ⟨fun _ ↦ hnot12, fun _ ↦ Or.inr h02⟩,
              ⟨fun _ ↦ hleaf_not_lit 1 (Or.inl rfl), fun _ ↦ Or.inr hc_adj_lit⟩⟩
          · exact ⟨clauseV j₁ 1, h1, varV o.lit.1 (if o.lit.2 then 0 else 1), hlit_in_S,
              (varV_ne_clauseV _ _ _ _).symm,
              ⟨fun _ ↦ hnot21, fun _ ↦ Or.inr h01⟩,
              ⟨fun _ ↦ hleaf_not_lit 2 (Or.inr rfl), fun _ ↦ Or.inr hc_adj_lit⟩⟩
          · exact ⟨clauseV j₁ 2, h2, varV o.lit.1 (if o.lit.2 then 0 else 1), hlit_in_S,
              (varV_ne_clauseV _ _ _ _).symm,
              ⟨fun h ↦ absurd h hnot12, fun hn ↦ absurd (Or.inr h02) hn⟩,
              ⟨fun h ↦ absurd h (hleaf_not_lit 1 (Or.inl rfl)),
                fun hn ↦ absurd (Or.inr hc_adj_lit) hn⟩⟩
          · exact ⟨clauseV j₁ 1, h1, clauseV j₁ 2, h2,
              by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega,
              ⟨fun _ ↦ hnot21, fun _ ↦ Or.inl rfl⟩,
              ⟨fun h ↦ absurd h hnot12, fun hn ↦ absurd (Or.inl rfl) hn⟩⟩
          · exact ⟨clauseV j₁ 1, h1, varV o.lit.1 (if o.lit.2 then 0 else 1), hlit_in_S,
              (varV_ne_clauseV _ _ _ _).symm,
              ⟨fun h ↦ absurd h hnot21, fun hn ↦ absurd (Or.inr h01) hn⟩,
              ⟨fun h ↦ absurd h (hleaf_not_lit 2 (Or.inr rfl)),
                fun hn ↦ absurd (Or.inr hc_adj_lit) hn⟩⟩
          · exact ⟨clauseV j₁ 1, h1, clauseV j₁ 2, h2,
              by rw [ne_eq, clauseV_eq_iff (by omega) (by omega)]; omega,
              ⟨fun h ↦ absurd h hnot21, fun hn ↦ absurd (Or.inl rfl) hn⟩,
              ⟨fun _ ↦ hnot12, fun _ ↦ Or.inl rfl⟩⟩
        · obtain ⟨a, haS, b, hbS, hab, ha, hb, ⟨ra, hra, rfl⟩, ⟨rb, hrb, rfl⟩⟩ :=
            hH_dom2 j₁ hj₁ r₁ hr₁
          have hna := hH_not_nbr j₁ ra hra j₂ r₂ (Ne.symm hj12) hr₂
          have hnb := hH_not_nbr j₁ rb hrb j₂ r₂ (Ne.symm hj12) hr₂
          exact ⟨clauseV j₁ ra, haS, clauseV j₁ rb, hbS, hab,
            ⟨fun _ ↦ hna, fun _ ↦ ha⟩, ⟨fun _ ↦ hnb, fun _ ↦ hb⟩⟩

/-- Total correctness of `toRedIC`: `toRedIC φ ∈ RedIC ↔ φ ∈ EUThreeSAT`. -/
theorem toRedIC_mem_iff (φ : CNF ℕ) : toRedIC φ ∈ RedIC ↔ φ ∈ EUThreeSAT := by
  cases hsyn : EUThreeSAT.syntaxCheck φ
  · rw [toRedIC_of_syntaxCheck_false hsyn]
    refine iff_of_false fixedNoRedIC_not_mem fun h ↦ ?_
    have htrue := (EUThreeSAT.syntaxCheck_iff φ).mpr h.1
    rw [hsyn] at htrue
    exact Bool.false_ne_true htrue
  · have hexact : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    cases hemp : φ.isEmpty
    · rw [toRedIC_of_nonempty hsyn hemp]
      have hne : φ ≠ [] := fun h ↦ by simp [h] at hemp
      have hlen_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
      have hN_pos : 0 < φ.distinctVars.length := by
        have hc0 : φ[0] ∈ φ := List.getElem_mem hlen_pos
        have hl3 : φ[0].length = 3 := (hexact _ hc0).1
        let o : Occurrence ℕ := ⟨0, 0, φ[0][0]'(by omega)⟩
        have ho : o ∈ occurrences φ := mem_occurrences.mpr ⟨hlen_pos, by dsimp [o]; omega, rfl⟩
        have hv : o.lit.1 ∈ φ.distinctVars :=
          CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho)
        exact List.length_pos_of_mem hv
      have hK_lo : 2 ≤ 7 * φ.distinctVars.length + 3 * φ.length := by omega
      have hK_hi : 7 * φ.distinctVars.length + 3 * φ.length ≤
          (redICGraph φ).vertices.toFinset.card := by
        rw [card_redICGraph_vertices]; omega
      simp only [EUThreeSAT, Set.mem_ofPred_eq, hexact, true_and]
      exact ⟨redICGraph_sat_of_mem φ, redICGraph_mem_of_sat φ hexact hK_lo hK_hi⟩
    · rw [toRedIC_of_isEmpty hsyn hemp]
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      exact iff_of_true fixedYesRedIC_mem ⟨hexact, ⟨fun _ ↦ false, by simp [CNF.eval]⟩⟩

/-- `EUThreeSAT` reduces to `RedIC` in polynomial time. -/
theorem polyTimeReducible_EUThreeSAT_RedIC :
    PolyTimeReducible encCNF encRedIC EUThreeSAT RedIC :=
  ⟨toRedIC, computableInPolyTime_toRedIC, fun φ ↦ (toRedIC_mem_iff φ).symm⟩

/-- `RedIC` is NP-hard. -/
theorem redIC_npHard : NPHard encRedIC RedIC :=
  EUThreeSAT_npHard.trans polyTimeReducible_EUThreeSAT_RedIC

/-- **Theorem 3** (`paper.md:68`): The redundant identifying code decision problem `RedIC` is
NP-complete. -/
theorem redIC_npComplete : NPComplete encRedIC RedIC :=
  ⟨RedIC.mem_NP, redIC_npHard⟩

end Papers.arxiv_2112_01685
