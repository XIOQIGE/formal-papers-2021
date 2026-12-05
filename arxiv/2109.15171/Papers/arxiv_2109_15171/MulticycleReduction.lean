module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_15171.ControlStateNet
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multicycle Reduction via Grinberg–Sevast'yanov Rearrangement

This module formalizes Lemma `lem:multi` (`main.tex:397-435`) of Jérôme Leroux, *"State Complexity
of Protocols With Leaders"* (`arXiv:2109.15171`), proved unconditionally under standard Lean axioms.

## Main results

* `multicycle_reduction` (`lem:multi`, `main.tex:397-435`): given a multicycle `Θ` in a `P`-Petri
  net with control-states `(S, T, E)` with `‖T‖_∞ > 0`, a subset `Q ⊆ P`, and
  `k > ‖Δ(Θ)|_Q‖₁ · (1 + 2|S|‖T‖_∞)^{|P|(|P|+1)}`, extracts a multicycle `Θ'` preserving the sign
  of `Δ(Θ)`, strictly preserving large coordinates (`≥ k` / `≤ -k`), vanishing on `Q`, covering all
  edges occurring at least `k` times in `Θ`, and having length at most
  `(|E| + |P|) · (1 + 2|S|‖T‖_∞)^{|P|(|P|+1)}`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u v w

/-! ### Grinberg–Sevast'yanov Rearrangement Lemma and Minimal Solution Bound -/

/-- One reduction step of Grinberg–Sevast'yanov (1980): given `s : Finset ι` of size `m + 1` with
`m ≥ |P|` and feasible weights `lam : ι → [0, 1]` summing to `m - |P|` with `∑ lam_i v_i = 0`,
there exists an element `j ∈ s` and feasible weights on `s.erase j` with the same sum. -/
private theorem grinberg_sevastyanov_step {P : Type u} {ι : Type w} [Fintype P] [DecidableEq ι]
    (v : ι → P → ℝ) {s : Finset ι} {m : ℕ} (hcard : s.card = m + 1) (hm : Fintype.card P ≤ m)
    {lam : ι → ℝ} (h01 : ∀ i ∈ s, 0 ≤ lam i ∧ lam i ≤ 1)
    (hsum : ∑ i ∈ s, lam i = ((m - Fintype.card P : ℕ) : ℝ))
    (hvec : ∀ p : P, ∑ i ∈ s, lam i * v i p = 0) :
    ∃ (j : ι) (_ : j ∈ s) (lam' : ι → ℝ),
      (∀ i ∈ s.erase j, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
      (∑ i ∈ s.erase j, lam' i = ((m - Fintype.card P : ℕ) : ℝ)) ∧
      (∀ p : P, ∑ i ∈ s.erase j, lam' i * v i p = 0) := by
  classical
  -- Induct on the number of strictly fractional coordinates `F = {i ∈ s | 0 < lam i < 1}`.
  suffices ∀ k : ℕ, ∀ lam : ι → ℝ,
      (s.filter fun i ↦ 0 < lam i ∧ lam i < 1).card = k →
      (∀ i ∈ s, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∑ i ∈ s, lam i = ((m - Fintype.card P : ℕ) : ℝ)) →
      (∀ p : P, ∑ i ∈ s, lam i * v i p = 0) →
      ∃ (j : ι) (_ : j ∈ s) (lam' : ι → ℝ),
        (∀ i ∈ s.erase j, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
        (∑ i ∈ s.erase j, lam' i = ((m - Fintype.card P : ℕ) : ℝ)) ∧
        (∀ p : P, ∑ i ∈ s.erase j, lam' i * v i p = 0) from
    this (s.filter fun i ↦ 0 < lam i ∧ lam i < 1).card lam rfl h01 hsum hvec
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro lam hk h01 hsum hvec
    set F := s.filter fun i ↦ 0 < lam i ∧ lam i < 1
    by_cases hFsmall : F.card ≤ Fintype.card P + 1
    · -- Since `|F| ≤ d + 1`, some coordinate `j ∈ s` must vanish.
      have hex0 : ∃ j ∈ s, lam j = 0 := by
        by_contra hno0
        push Not at hno0
        have hpos : ∀ i ∈ s, 0 < lam i := fun i hi ↦
          lt_of_le_of_ne (h01 i hi).1 (Ne.symm (hno0 i hi))
        have hone : ∀ i ∈ s \ F, lam i = 1 := by
          intro i hi
          rcases Finset.mem_sdiff.mp hi with ⟨his, hinotF⟩
          have h1 := (h01 i his).2
          have h2 : ¬ (0 < lam i ∧ lam i < 1) := fun h ↦ hinotF (Finset.mem_filter.mpr ⟨his, h⟩)
          have h3 := hpos i his
          by_contra hne
          exact h2 ⟨h3, lt_of_le_of_ne h1 hne⟩
        have hsplit : ∑ i ∈ s, lam i = (∑ i ∈ F, lam i) + (∑ i ∈ s \ F, lam i) := by
          have := Finset.sum_sdiff (Finset.filter_subset (fun i ↦ 0 < lam i ∧ lam i < 1) s)
            (f := lam)
          linarith
        have hsdiff_sum : ∑ i ∈ s \ F, lam i = ((s \ F).card : ℝ) := by
          rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsdiff_card : (s \ F).card + F.card = m + 1 := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s), hcard]
        have hsub_cast : ((m - Fintype.card P : ℕ) : ℝ) = (m : ℝ) - (Fintype.card P : ℝ) :=
          Nat.cast_sub hm
        by_cases hFempty : F = ∅
        · have hFc : F.card = 0 := by rw [hFempty, Finset.card_empty]
          have hsc : (s \ F).card = m + 1 := by omega
          rw [hsdiff_sum, hsc, hFempty, Finset.sum_empty, zero_add] at hsplit
          rw [hsum, hsub_cast] at hsplit
          push_cast at hsplit
          have hd0 : (0 : ℝ) ≤ (Fintype.card P : ℝ) := Nat.cast_nonneg _
          linarith
        · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
          have hFsum_pos : 0 < ∑ i ∈ F, lam i := by
            apply Finset.sum_pos' (fun i hi ↦ (h01 i (Finset.mem_of_mem_filter i hi)).1)
            exact ⟨i₀, hi₀, (Finset.mem_filter.mp hi₀).2.1⟩
          have hsc_ge : m - Fintype.card P ≤ (s \ F).card := by omega
          have hsc_ge_r : ((m - Fintype.card P : ℕ) : ℝ) ≤ ((s \ F).card : ℝ) :=
            Nat.cast_le.mpr hsc_ge
          linarith
      rcases hex0 with ⟨j, hjs, hj0⟩
      refine ⟨j, hjs, lam, fun i hi ↦ h01 i (Finset.mem_of_mem_erase hi), ?_, fun p ↦ ?_⟩
      · have := Finset.add_sum_erase s lam hjs
        linarith
      · have := Finset.add_sum_erase s (fun i ↦ lam i * v i p) hjs
        rw [hj0, zero_mul, zero_add] at this
        rw [this, hvec p]
    · -- `|F| > d + 1`: find a nonzero kernel vector `u : F → ℝ` and move to a boundary.
      push Not at hFsmall
      let T : (F → ℝ) →ₗ[ℝ] (Option P → ℝ) :=
        { toFun := fun u o ↦ match o with
            | none => ∑ i : F, u i
            | some p => ∑ i : F, u i * v i.1 p
          map_add' := fun u₁ u₂ ↦ by
            funext o
            cases o with
            | none => simp [Finset.sum_add_distrib]
            | some p => simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            funext o
            cases o with
            | none => simp [Finset.mul_sum]
            | some p => simp [mul_assoc, Finset.mul_sum] }
      have hrank_lt : Module.finrank ℝ (Option P → ℝ) < Module.finrank ℝ (F → ℝ) := by
        rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
        simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Fintype.card_option, Fintype.card_coe]
        exact hFsmall
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker T
        have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Option P → ℝ) :=
          Submodule.finrank_le (LinearMap.range T)
        omega
      have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hu_sum : ∑ i : F, u i = 0 := by
        have := congr_fun hu_ker none
        simpa [T] using this
      have hu_vec : ∀ p : P, ∑ i : F, u i * v i.1 p = 0 := by
        intro p
        have := congr_fun hu_ker (some p)
        simpa [T] using this
      let U : Finset F := Finset.univ.filter fun i : F ↦ u i ≠ 0
      have hU_ne : U.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hu_ne
        funext i
        by_contra hne
        have hmem : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      let step : F → ℝ := fun i ↦ if 0 < u i then (1 - lam i.1) / u i else lam i.1 / (-u i)
      obtain ⟨iStar, hiStarU, hiStarMin⟩ := Finset.exists_min_image U step hU_ne
      let t₀ : ℝ := step iStar
      have hstep_pos : ∀ i ∈ U, 0 < step i := by
        intro i hi
        have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hfrac := (Finset.mem_filter.mp i.2).2
        dsimp [step]
        split_ifs with hpos
        · exact div_pos (by linarith) hpos
        · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          exact div_pos hfrac.1 (by linarith)
      have ht₀_pos : 0 < t₀ := hstep_pos iStar hiStarU
      let lam₁ : ι → ℝ := fun i ↦ if hi : i ∈ F then lam i + t₀ * u ⟨i, hi⟩ else lam i
      have hlam₁_01 : ∀ i ∈ s, 0 ≤ lam₁ i ∧ lam₁ i ≤ 1 := by
        intro i his
        dsimp [lam₁]
        split_ifs with hiF
        · have hfrac := (Finset.mem_filter.mp hiF).2
          by_cases hu0 : u ⟨i, hiF⟩ = 0
          · rw [hu0, mul_zero, add_zero]
            exact ⟨le_of_lt hfrac.1, le_of_lt hfrac.2⟩
          · have hmemU : (⟨i, hiF⟩ : F) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
            have hle : t₀ ≤ step ⟨i, hiF⟩ := hiStarMin ⟨i, hiF⟩ hmemU
            dsimp [step] at hle
            split_ifs at hle with hpos
            · have hmul : t₀ * u ⟨i, hiF⟩ ≤ 1 - lam i := (le_div_iff₀ hpos).mp hle
              constructor <;> nlinarith
            · have hneg : u ⟨i, hiF⟩ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu0
              have hmul : t₀ * (-u ⟨i, hiF⟩) ≤ lam i := (le_div_iff₀ (by linarith)).mp hle
              constructor <;> nlinarith
        · exact h01 i his
      have hlam₁_sum : ∑ i ∈ s, lam₁ i = ((m - Fintype.card P : ℕ) : ℝ) := by
        have hdiff : ∑ i ∈ s, (lam₁ i - lam i) = 0 := by
          have hsub : F ⊆ s := Finset.filter_subset _ s
          rw [← Finset.sum_subset hsub]
          · calc
              ∑ i ∈ F, (lam₁ i - lam i)
                  = ∑ i : F, (lam₁ i.1 - lam i.1) := (Finset.sum_attach F _).symm
              _ = ∑ i : F, t₀ * u i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [lam₁, i.2]
              _ = t₀ * ∑ i : F, u i := (Finset.mul_sum _ _ _).symm
              _ = 0 := by rw [hu_sum, mul_zero]
          · intro i _ hiF
            simp [lam₁, hiF]
        have hsplit : ∑ i ∈ s, (lam₁ i - lam i) = (∑ i ∈ s, lam₁ i) - ∑ i ∈ s, lam i :=
          Finset.sum_sub_distrib _ _
        linarith
      have hlam₁_vec : ∀ p : P, ∑ i ∈ s, lam₁ i * v i p = 0 := by
        intro p
        have hdiff : ∑ i ∈ s, (lam₁ i * v i p - lam i * v i p) = 0 := by
          have hsub : F ⊆ s := Finset.filter_subset _ s
          rw [← Finset.sum_subset hsub]
          · calc
              ∑ i ∈ F, (lam₁ i * v i p - lam i * v i p)
                  = ∑ i : F, (lam₁ i.1 * v i.1 p - lam i.1 * v i.1 p) :=
                (Finset.sum_attach F _).symm
              _ = ∑ i : F, t₀ * (u i * v i.1 p) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [lam₁, i.2, ↓reduceDIte]
                ring
              _ = t₀ * ∑ i : F, u i * v i.1 p := (Finset.mul_sum _ _ _).symm
              _ = 0 := by rw [hu_vec p, mul_zero]
          · intro i _ hiF
            simp [lam₁, hiF]
        have hsplit : ∑ i ∈ s, (lam₁ i * v i p - lam i * v i p) =
            (∑ i ∈ s, lam₁ i * v i p) - ∑ i ∈ s, lam i * v i p := Finset.sum_sub_distrib _ _
        have hv0 := hvec p
        linarith
      let F₁ := s.filter fun i ↦ 0 < lam₁ i ∧ lam₁ i < 1
      have hF₁_sub : F₁ ⊆ F := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨his, hpos1, hlt1⟩
        by_contra hnotF
        have heq : lam₁ i = lam i := by simp [lam₁, hnotF]
        exact hnotF (Finset.mem_filter.mpr ⟨his, heq ▸ hpos1, heq ▸ hlt1⟩)
      have hiStar_notF₁ : iStar.1 ∉ F₁ := by
        intro hmem
        have hfrac := (Finset.mem_filter.mp hmem).2
        have hne : u iStar ≠ 0 := (Finset.mem_filter.mp hiStarU).2
        have hval : lam₁ iStar.1 = lam iStar.1 + t₀ * u iStar := by
          simp [lam₁, iStar.2]
        dsimp [t₀, step] at hval
        split_ifs at hval with hpos
        · have : (1 - lam iStar.1) / u iStar * u iStar = 1 - lam iStar.1 :=
            div_mul_cancel₀ _ (ne_of_gt hpos)
          linarith
        · have hneg : u iStar < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          have : lam iStar.1 / (-u iStar) * u iStar = -lam iStar.1 := by
            have h1 : lam iStar.1 / (-u iStar) * (-u iStar) = lam iStar.1 :=
              div_mul_cancel₀ _ (by linarith)
            linarith
          linarith
      have hF₁_lt : F₁.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hF₁_sub, fun heq ↦ hiStar_notF₁ (by rw [heq]; exact iStar.2)⟩)
      exact ih F₁.card hF₁_lt lam₁ rfl hlam₁_01 hlam₁_sum hlam₁_vec

/-- Grinberg–Sevast'yanov (Steinitz) rearrangement lemma for `ℓ_∞` norm: any finite family of
vectors `v : Fin L → P → ℝ` with `‖v_i‖_∞ ≤ B` and `∑ v_i = 0` can be reordered so every partial
sum has `ℓ_∞` norm at most `|P| · B`. -/
private theorem grinberg_sevastyanov {P : Type u} [Fintype P]
    {L : ℕ} (v : Fin L → P → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv_bound : ∀ i p, |v i p| ≤ B)
    (hv_sum : ∀ p, ∑ i : Fin L, v i p = 0) :
    ∃ ord : List (Fin L), ord.Nodup ∧ ord.length = L ∧
      ∀ m : ℕ, m ≤ L → ∀ p : P,
        |((ord.take m).map fun i ↦ v i p).sum| ≤ (Fintype.card P : ℝ) * B := by
  classical
  -- Build the nested finset chain from `m = L` down to `m = d`.
  have hchain : ∀ (r : ℕ) (s : Finset (Fin L)) (lam : Fin L → ℝ),
      s.card = Fintype.card P + r →
      (∀ i ∈ s, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∑ i ∈ s, lam i = (r : ℝ)) →
      (∀ p : P, ∑ i ∈ s, lam i * v i p = 0) →
      ∃ ord : List (Fin L), ord.Nodup ∧ ord.toFinset = s ∧
        ∀ m : ℕ, m ≤ s.card → ∀ p : P,
          |((ord.take m).map fun i ↦ v i p).sum| ≤ (Fintype.card P : ℝ) * B := by
    intro r
    induction r with
    | zero =>
      intro s lam hcard _ _ _
      refine ⟨s.toList, s.nodup_toList, by simp, fun m hm p ↦ ?_⟩
      have hlen : (s.toList.take m).length ≤ Fintype.card P := by
        rw [List.length_take, Finset.length_toList]
        omega
      calc
        |((s.toList.take m).map fun i ↦ v i p).sum|
            ≤ ((s.toList.take m).map fun i ↦ |v i p|).sum := by
          clear hlen hm hcard
          induction (s.toList.take m) with
          | nil => simp
          | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons]
            exact le_trans (abs_add_le _ _) (add_le_add le_rfl ihl)
        _ ≤ ((s.toList.take m).length : ℝ) * B := by
          clear hlen hm hcard
          induction (s.toList.take m) with
          | nil => simp
          | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hv_bound a p
            linarith
        _ ≤ (Fintype.card P : ℝ) * B :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hB
    | succ r ih =>
      intro s lam hcard h01 hsum hvec
      -- Scale `lam` by `r / (r + 1)` to get sum `r`, then apply `grinberg_sevastyanov_step`.
      let c : ℝ := (r : ℝ) / ((r + 1 : ℕ) : ℝ)
      have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg r) (by positivity)
      have hc1 : c ≤ 1 := by
        dsimp [c]
        rw [div_le_one (by positivity)]
        exact Nat.cast_le.mpr (Nat.le_succ r)
      let lamS : Fin L → ℝ := fun i ↦ c * lam i
      have hS01 : ∀ i ∈ s, 0 ≤ lamS i ∧ lamS i ≤ 1 := fun i hi ↦
        ⟨mul_nonneg hc0 (h01 i hi).1, by nlinarith [h01 i hi]⟩
      have hSsum : ∑ i ∈ s, lamS i = (((Fintype.card P + r) - Fintype.card P : ℕ) : ℝ) := by
        have hsub : (Fintype.card P + r) - Fintype.card P = r := by omega
        rw [hsub]
        calc
          ∑ i ∈ s, c * lam i = c * ∑ i ∈ s, lam i := (Finset.mul_sum _ _ _).symm
          _ = ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) := by rw [hsum]
          _ = (r : ℝ) := div_mul_cancel₀ _ (by positivity)
      have hSvec : ∀ p : P, ∑ i ∈ s, lamS i * v i p = 0 := by
        intro p
        calc
          ∑ i ∈ s, (c * lam i) * v i p = c * ∑ i ∈ s, lam i * v i p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          _ = 0 := by rw [hvec p, mul_zero]
      have hcard' : s.card = (Fintype.card P + r) + 1 := by omega
      rcases grinberg_sevastyanov_step v hcard' (Nat.le_add_right _ _) hS01 hSsum hSvec with
        ⟨j, hjs, lam', h01', hsum', hvec'⟩
      have hsub : (Fintype.card P + r) - Fintype.card P = r := by omega
      rw [hsub] at hsum'
      have hcard_er : (s.erase j).card = Fintype.card P + r := by
        rw [Finset.card_erase_of_mem hjs, hcard]
        omega
      rcases ih (s.erase j) lam' hcard_er h01' hsum' hvec' with ⟨ord', hnd', htoF', hpart'⟩
      have hj_notmem : j ∉ ord' := by
        intro hj
        have : j ∈ s.erase j := htoF' ▸ List.mem_toFinset.mpr hj
        exact (Finset.notMem_erase j s) this
      refine ⟨ord' ++ [j], ?_, ?_, fun m hm p ↦ ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd', List.nodup_singleton j, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hxy
        exact hj_notmem (hxy ▸ hx)
      · ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
        rw [← List.mem_toFinset, htoF', Finset.mem_erase]
        constructor
        · rintro (⟨_, hxs⟩ | rfl)
          · exact hxs
          · exact hjs
        · intro hxs
          by_cases hxj : x = j
          · exact Or.inr hxj
          · exact Or.inl ⟨hxj, hxs⟩
      · have hord'_len : ord'.length = Fintype.card P + r := by
          rw [← List.toFinset_card_of_nodup hnd', htoF', hcard_er]
        by_cases hmlt : m ≤ ord'.length
        · rw [List.take_append_of_le_length hmlt]
          exact hpart' m (by omega) p
        · have hmeq : m = s.card := by omega
          rw [hmeq]
          have htake : (ord' ++ [j]).take s.card = ord' ++ [j] :=
            List.take_of_length_le (by simp [hord'_len, hcard])
          rw [htake]
          have hsum_eq : ((ord' ++ [j]).map fun i ↦ v i p).sum = ∑ i ∈ s, v i p := by
            have hnd_all : (ord' ++ [j]).Nodup := by
              rw [List.nodup_append]
              exact ⟨hnd', List.nodup_singleton j, fun x hx y hy hxy ↦
                hj_notmem ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
            have htoF_all : (ord' ++ [j]).toFinset = s := by
              ext x
              simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
              rw [← List.mem_toFinset, htoF', Finset.mem_erase]
              constructor
              · rintro (⟨_, hxs⟩ | rfl)
                · exact hxs
                · exact hjs
              · intro hxs
                by_cases hxj : x = j
                · exact Or.inr hxj
                · exact Or.inl ⟨hxj, hxs⟩
            rw [← htoF_all, List.sum_toFinset _ hnd_all]
          rw [hsum_eq]
          -- Bound `|∑_{i ∈ s} v i p| = |∑_{i ∈ s} (1 - lam i) * v i p| ≤ d * B`.
          have hshift : ∑ i ∈ s, v i p = ∑ i ∈ s, (1 - lam i) * v i p := by
            have : ∑ i ∈ s, (1 - lam i) * v i p =
                (∑ i ∈ s, v i p) - ∑ i ∈ s, lam i * v i p := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [this, hvec p, sub_zero]
          rw [hshift]
          calc
            |∑ i ∈ s, (1 - lam i) * v i p|
                ≤ ∑ i ∈ s, |(1 - lam i) * v i p| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i ∈ s, (1 - lam i) * |v i p| := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_mul, abs_of_nonneg (by linarith [(h01 i hi).2])]
            _ ≤ ∑ i ∈ s, (1 - lam i) * B := by
              refine Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left (hv_bound i p) (by linarith [(h01 i hi).2])
            _ = (∑ i ∈ s, (1 - lam i)) * B := (Finset.sum_mul _ _ _).symm
            _ = (Fintype.card P : ℝ) * B := by
              have h1 : ∑ i ∈ s, (1 - lam i) = (s.card : ℝ) - ∑ i ∈ s, lam i := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [h1, hcard, hsum]
              push_cast
              ring
  by_cases hLd : L ≤ Fintype.card P
  · -- Small case `L ≤ |P|`: any ordering already has partial sums bounded by `|P| · B`.
    refine ⟨(Finset.univ : Finset (Fin L)).toList, Finset.nodup_toList _, by simp, fun m _ p ↦ ?_⟩
    have hlen : (((Finset.univ : Finset (Fin L)).toList.take m).length : ℝ) ≤ Fintype.card P := by
      have : ((Finset.univ : Finset (Fin L)).toList.take m).length ≤ L := by
        rw [List.length_take, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        exact Nat.min_le_right m L
      exact Nat.cast_le.mpr (le_trans this hLd)
    calc
      |(((Finset.univ : Finset (Fin L)).toList.take m).map fun i ↦ v i p).sum|
          ≤ (((Finset.univ : Finset (Fin L)).toList.take m).map fun i ↦ |v i p|).sum := by
        induction ((Finset.univ : Finset (Fin L)).toList.take m) with
        | nil => simp
        | cons a l ihl =>
          simp only [List.map_cons, List.sum_cons]
          exact le_trans (abs_add_le _ _) (add_le_add le_rfl ihl)
      _ ≤ (((Finset.univ : Finset (Fin L)).toList.take m).length : ℝ) * B := by
        induction ((Finset.univ : Finset (Fin L)).toList.take m) with
        | nil => simp
        | cons a l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hv_bound a p
          linarith
      _ ≤ (Fintype.card P : ℝ) * B := mul_le_mul_of_nonneg_right hlen hB
  · -- Main case `L > |P|`: apply `hchain` to `s = Finset.univ`, `r = L - |P|`.
    push Not at hLd
    let r := L - Fintype.card P
    let lam0 : Fin L → ℝ := fun _ ↦ (r : ℝ) / (L : ℝ)
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard0 : (Finset.univ : Finset (Fin L)).card = Fintype.card P + r := by
      simp [r]; omega
    have h01_0 : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 ≤ lam0 i ∧ lam0 i ≤ 1 := fun _ _ ↦
      ⟨div_nonneg (Nat.cast_nonneg r) (le_of_lt hLpos),
        (div_le_one hLpos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hsum0 : ∑ i ∈ (Finset.univ : Finset (Fin L)), lam0 i = (r : ℝ) := by
      simp only [lam0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ (r : ℝ) (ne_of_gt hLpos)
    have hvec0 : ∀ p : P, ∑ i ∈ (Finset.univ : Finset (Fin L)), lam0 i * v i p = 0 := fun p ↦ by
      simp only [lam0, ← Finset.mul_sum, hv_sum p, mul_zero]
    rcases hchain r Finset.univ lam0 hcard0 h01_0 hsum0 hvec0 with ⟨ord, hnd, htoF, hpart⟩
    have hlen : ord.length = L := by
      rw [← List.toFinset_card_of_nodup hnd, htoF, Finset.card_univ, Fintype.card_fin]
    refine ⟨ord, hnd, hlen, fun m hm p ↦ hpart m (by simpa using hm) p⟩

/-- Minimal zero-sum length bound: if `v : Fin L → P → ℤ` has `|v i p| ≤ M₀`, `∑ v i = 0`, and
no nonempty proper subset sums to `0`, then `L ≤ (2 · |P| · M₀ + 1)^{|P|}`. -/
private theorem minimal_zero_sum_bound {P : Type u} [Fintype P]
    {L : ℕ} (v : Fin L → P → ℤ) (M₀ : ℕ)
    (hv_bound : ∀ i p, (v i p).natAbs ≤ M₀)
    (hv_sum : ∀ p, ∑ i : Fin L, v i p = 0)
    (hmin : ∀ s : Finset (Fin L), s.Nonempty → s ≠ Finset.univ →
      ∃ p : P, ∑ i ∈ s, v i p ≠ 0) :
    L ≤ (2 * Fintype.card P * M₀ + 1) ^ Fintype.card P := by
  classical
  by_cases hL1 : L ≤ 1
  · exact le_trans hL1 (Nat.one_le_pow _ _ (by omega))
  let vR : Fin L → P → ℝ := fun i p ↦ (v i p : ℝ)
  have hvR_bound : ∀ i p, |vR i p| ≤ (M₀ : ℝ) := by
    intro i p
    dsimp [vR]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (hv_bound i p)
  have hvR_sum : ∀ p, ∑ i : Fin L, vR i p = 0 := by
    intro p
    dsimp [vR]
    rw [← Int.cast_sum, hv_sum p, Int.cast_zero]
  rcases grinberg_sevastyanov vR (M₀ : ℝ) (Nat.cast_nonneg M₀) hvR_bound hvR_sum with
    ⟨ord, hnd, hlen, hpart⟩
  -- Define partial sums `ps m : P → ℤ` for `m ∈ Fin (L - 1)` (representing `1 ≤ m + 1 ≤ L - 1`).
  let B := Fintype.card P * M₀
  let ps : Fin (L - 1) → P → ℤ := fun m p ↦ ((ord.take (m.1 + 1)).map fun i ↦ v i p).sum
  -- Every `ps m` is bounded in `[-B, B]^P` and nonzero.
  have hps_bound : ∀ (m : Fin (L - 1)) (p : P), (ps m p).natAbs ≤ B := by
    intro m p
    have hreal := hpart (m.1 + 1) (by omega) p
    have heq : (ps m p : ℝ) = ((ord.take (m.1 + 1)).map fun i ↦ vR i p).sum := by
      dsimp [ps, vR]
      rw [Int.cast_list_sum, List.map_map]
      rfl
    rw [← heq, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hreal
    have hBcast : (Fintype.card P : ℝ) * (M₀ : ℝ) = (B : ℝ) := by
      dsimp [B]; rw [Nat.cast_mul]
    rw [hBcast] at hreal
    exact Nat.cast_le.mp hreal
  have hps_ne_zero : ∀ m : Fin (L - 1), ps m ≠ 0 := by
    intro m h0
    let s : Finset (Fin L) := (ord.take (m.1 + 1)).toFinset
    have hnd_take : (ord.take (m.1 + 1)).Nodup := hnd.take
    have hscard : s.card = m.1 + 1 := by
      rw [List.toFinset_card_of_nodup hnd_take, List.length_take, hlen]
      omega
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hs_ne_univ : s ≠ Finset.univ := by
      intro huniv
      have := congr_arg Finset.card huniv
      rw [hscard, Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases hmin s hs_ne hs_ne_univ with ⟨p, hp⟩
    apply hp
    have hsum_eq : ∑ i ∈ s, v i p = ps m p := List.sum_toFinset _ hnd_take
    rw [hsum_eq, h0]
    rfl
  have hps_ne_of_lt : ∀ a b : Fin (L - 1), a.1 < b.1 → ps a ≠ ps b := by
    intro a b hlt hab
    let prefA := ord.take (a.1 + 1)
    let prefB := ord.take (b.1 + 1)
    let mid := (ord.drop (a.1 + 1)).take (b.1 - a.1)
    have hsplit : prefB = prefA ++ mid := by
      have h1 : b.1 + 1 = (a.1 + 1) + (b.1 - a.1) := by omega
      rw [show prefB = ord.take ((a.1 + 1) + (b.1 - a.1)) by rw [← h1], List.take_add]
    have hndB : prefB.Nodup := hnd.take
    have hndM : mid.Nodup := (hsplit ▸ hndB |> List.nodup_append.mp).2.1
    let s : Finset (Fin L) := mid.toFinset
    have hmid_len : mid.length = b.1 - a.1 := by
      simp only [mid, List.length_take, List.length_drop, hlen]
      omega
    have hscard : s.card = b.1 - a.1 := by
      rw [List.toFinset_card_of_nodup hndM, hmid_len]
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hs_ne_univ : s ≠ Finset.univ := by
      intro huniv
      have := congr_arg Finset.card huniv
      rw [hscard, Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases hmin s hs_ne hs_ne_univ with ⟨p, hp⟩
    apply hp
    have hsumM : ∑ i ∈ s, v i p = (mid.map fun i ↦ v i p).sum := List.sum_toFinset _ hndM
    have hEqB : ps b p = ps a p + (mid.map fun i ↦ v i p).sum := by
      change (prefB.map fun i ↦ v i p).sum = (prefA.map fun i ↦ v i p).sum + _
      rw [hsplit, List.map_append, List.sum_append]
    have hpab : ps a p = ps b p := congr_fun hab p
    omega
  have hps_inj : Function.Injective ps := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact (hps_ne_of_lt a b hlt hab).elim
    · exact Fin.ext heq
    · exact (hps_ne_of_lt b a hgt hab.symm).elim
  -- Encode `ps m` into `(P → Fin (2 * B + 1)) \ {fun _ ↦ B}`.
  let enc : Fin (L - 1) → (P → Fin (2 * B + 1)) := fun m p ↦
    ⟨(ps m p + (B : ℤ)).toNat, by have := hps_bound m p; omega⟩
  have henc_inj : Function.Injective enc := by
    intro a b hab
    apply hps_inj
    funext p
    have hp := congr_arg (fun f ↦ (f p).1) hab
    dsimp [enc] at hp
    have ha := hps_bound a p
    have hb := hps_bound b p
    omega
  let zeroEnc : P → Fin (2 * B + 1) := fun _ ↦ ⟨B, by omega⟩
  have henc_ne : ∀ m, enc m ≠ zeroEnc := by
    intro m heq
    apply hps_ne_zero m
    funext p
    have hp := congr_arg (fun f ↦ (f p).1) heq
    dsimp [enc, zeroEnc] at hp
    have hm := hps_bound m p
    change ps m p = 0
    omega
  have hcard_le : Fintype.card (Fin (L - 1)) ≤
      (Finset.univ.erase zeroEnc : Finset (P → Fin (2 * B + 1))).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn enc
      (fun m _ ↦ Finset.mem_erase.mpr ⟨henc_ne m, Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ henc_inj h)
  rw [Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] at hcard_le
  have hpow_pos : 1 ≤ (2 * B + 1) ^ Fintype.card P := Nat.one_le_pow _ _ (by omega)
  have hB2 : 2 * B + 1 = 2 * Fintype.card P * M₀ + 1 := by dsimp [B]; ring
  rw [hB2] at hcard_le hpow_pos
  omega

/-- The multiplicity `l.count a` equals the cardinality of indices `i : Fin l.length` with
`l[i.1] = a`. -/
private theorem list_count_eq_card_filter_getElem {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (a : α) :
    l.count a = (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = a).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.count_cons, ih]
    have hsplit : (Finset.univ.filter fun i : Fin (x :: l).length ↦ (x :: l)[i.1] = a) =
        (if x = a then {0} else ∅) ∪
          (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = a).map
            ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      cases i using Fin.cases with
      | zero =>
        by_cases hxa : x = a <;> simp [hxa, Fin.succ_ne_zero]
      | succ j =>
        by_cases hxa : x = a <;> simp [hxa, Fin.succ_ne_zero]
    have hdisj : Disjoint (if x = a then ({0} : Finset (Fin (x :: l).length)) else ∅)
        ((Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = a).map
          ⟨Fin.succ, Fin.succ_injective _⟩) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_map.mp hi₂ with ⟨j, _, rfl⟩
      split_ifs at hi₁
      · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hi₁)
      · exact Finset.notMem_empty _ hi₁
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hxa : x = a
    · simp [hxa, Nat.add_comm]
    · simp [hxa]

/-! ### Lemma `lem:multi` (`main.tex:397-435`) -/

/-- Bernoulli-based arithmetic bound comparing `|S| · (2 d M₀ + 1)^d` to `(1 + 2 M₀)^{d(d+1)}`. -/
private theorem multicycle_steinitz_le_bound {d cardS tNorm : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ cardS)
    (hT : 1 ≤ tNorm) :
    cardS * (2 * d * (cardS * tNorm) + 1) ^ d ≤ (1 + 2 * cardS * tNorm) ^ (d * (d + 1)) := by
  set M₀ := cardS * tNorm
  have hM₀ : 1 ≤ M₀ := Nat.mul_pos hS hT
  have hbern : 2 * d * M₀ + 1 ≤ (1 + 2 * M₀) ^ d := by
    have h1 : 1 + d * (2 * M₀) ≤ (1 + 2 * M₀) ^ d := by
      clear hS hT hM₀
      induction d with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have ihm := ih (by omega)
          calc
            1 + (m + 2) * (2 * M₀)
                = (1 + (m + 1) * (2 * M₀)) + 2 * M₀ := by ring
            _ ≤ (1 + 2 * M₀) ^ (m + 1) + 2 * M₀ * (1 + 2 * M₀) ^ (m + 1) :=
              Nat.add_le_add ihm (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
            _ = (1 + 2 * M₀) * (1 + 2 * M₀) ^ (m + 1) := by ring
            _ = (1 + 2 * M₀) ^ (m + 2) := (pow_succ' _ _).symm
    calc
      2 * d * M₀ + 1 = 1 + d * (2 * M₀) := by ring
      _ ≤ (1 + 2 * M₀) ^ d := h1
  have hpow : (2 * d * M₀ + 1) ^ d ≤ (1 + 2 * M₀) ^ (d * d) := by
    calc
      (2 * d * M₀ + 1) ^ d ≤ ((1 + 2 * M₀) ^ d) ^ d := Nat.pow_le_pow_left hbern d
      _ = (1 + 2 * M₀) ^ (d * d) := (pow_mul _ _ _).symm
  have hSle : cardS ≤ (1 + 2 * M₀) ^ d := by
    have h1 : cardS ≤ 1 + 2 * M₀ := by
      have : cardS ≤ M₀ := Nat.le_mul_of_pos_right cardS hT
      omega
    exact le_trans h1 (le_self_pow₀ (by omega) (by omega))
  have hbase_eq : 1 + 2 * M₀ = 1 + 2 * cardS * tNorm := by dsimp [M₀]; ring
  calc
    cardS * (2 * d * M₀ + 1) ^ d
        ≤ (1 + 2 * M₀) ^ d * (1 + 2 * M₀) ^ (d * d) := Nat.mul_le_mul hSle hpow
    _ = (1 + 2 * M₀) ^ (d + d * d) := (pow_add _ _ _).symm
    _ = (1 + 2 * cardS * tNorm) ^ (d * (d + 1)) := by
      rw [hbase_eq]; congr 1; ring

/-- Decompose any multicycle into simple cycles while preserving the Parikh image. -/
private theorem decompose_multicycle_simple {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) :
    ∀ Θ : List (List (S × Transition P × S)), G.IsMulticycle Θ →
      ∃ Θs : List (List (S × Transition P × S)),
        (∀ c ∈ Θs, ∃ v : S, G.IsSimpleCycle v c) ∧
        ∀ e, multicycleParikh Θ e = multicycleParikh Θs e := by
  intro Θ
  induction Θ with
  | nil => intro _; exact ⟨[], by simp, by simp⟩
  | cons θ l ih =>
    intro hΘ
    have hΘ' := G.isMulticycle_iff.mp hΘ
    rcases hΘ' θ (List.mem_cons_self ..) with ⟨s, hs⟩
    rcases hs.decompose_simple with ⟨Θ₁, hΘ₁, hpar₁⟩
    rcases ih (G.isMulticycle_iff.mpr fun θ' hθ' ↦ hΘ' θ' (List.mem_cons_of_mem _ hθ')) with
      ⟨Θ₂, hΘ₂, hpar₂⟩
    refine ⟨Θ₁ ++ Θ₂, fun c hc ↦ (List.mem_append.mp hc).elim (hΘ₁ c) (hΘ₂ c), fun e ↦ ?_⟩
    rw [multicycleParikh_cons, multicycleParikh_append, hpar₁ e, hpar₂ e]

/-- Lemma `lem:multi` (`main.tex:397-435`): given a multicycle `Θ` in a `P`-Petri net with
control-states `(S, T, E)` with `‖T‖_∞ > 0`, a subset `Q ⊆ P`, and
`k > ‖Δ(Θ)|_Q‖₁ · (1 + 2|S|‖T‖_∞)^{|P|(|P|+1)}`, there exists a multicycle `Θ'` preserving the
sign of `Δ(Θ)`, strictly preserving large positive/negative coordinates `≥ k`/`≤ -k`, vanishing on
`Q`, covering all edges with `#Θ(e) ≥ k`, and having length at most
`(|E| + |P|) · (1 + 2|S|‖T‖_∞)^{|P|(|P|+1)}`. -/
theorem multicycle_reduction {P : Type u} {S : Type v} [Fintype P] [Fintype S] [Nonempty S]
    (G : ControlStatePetriNet P S) (hTpos : 0 < G.net.infNorm)
    {Θ : List (List (S × Transition P × S))} (hΘ : G.IsMulticycle Θ)
    (Q : Set P) [Fintype Q]
    {k : ℕ}
    (hk : actionL1Norm (restrictAction Q (multicycleDisp Θ)) *
        (1 + 2 * Fintype.card S * G.net.infNorm) ^ (Fintype.card P * (Fintype.card P + 1)) < k) :
    ∃ Θ' : List (List (S × Transition P × S)),
      G.IsMulticycle Θ' ∧
      (∀ p : P, multicycleDisp Θ p ≤ 0 → multicycleDisp Θ' p ≤ 0) ∧
      (∀ p : P, multicycleDisp Θ p ≤ -(k : ℤ) → multicycleDisp Θ' p < 0) ∧
      (∀ p : P, 0 ≤ multicycleDisp Θ p → 0 ≤ multicycleDisp Θ' p) ∧
      (∀ p : P, (k : ℤ) ≤ multicycleDisp Θ p → 0 < multicycleDisp Θ' p) ∧
      (∀ q : P, q ∈ Q → multicycleDisp Θ' q = 0) ∧
      (∀ e ∈ G.edges, k ≤ multicycleParikh Θ e → 0 < multicycleParikh Θ' e) ∧
      multicycleLength Θ' ≤
        (G.edges.ncard + Fintype.card P) *
          (1 + 2 * Fintype.card S * G.net.infNorm) ^ (Fintype.card P * (Fintype.card P + 1)) := by
  classical
  -- Note `|P| ≥ 1` because `‖T‖_∞ > 0` forces `P` to be nonempty.
  have hd_pos : 1 ≤ Fintype.card P := by
    by_contra h0
    have hEmpty : IsEmpty P := Fintype.card_eq_zero_iff.mp (by omega)
    have hT0 : G.net.infNorm ≤ 0 := by
      rw [PetriNet.infNorm_le_iff]
      intro t _
      rw [Transition.infNorm_eq]
      exact max_le (configInfNorm_le_iff.mpr fun p ↦ hEmpty.elim p)
        (configInfNorm_le_iff.mpr fun p ↦ hEmpty.elim p)
    omega
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos
  -- Step 1: Decompose `Θ` into a list `Θs` of simple cycles with the same Parikh image.
  rcases decompose_multicycle_simple G Θ hΘ with ⟨Θs, hΘs_simple, hΘs_par⟩
  have hΘs_mc : G.IsMulticycle Θs := G.isMulticycle_iff.mpr fun c hc ↦
    let ⟨v, hv⟩ := hΘs_simple c hc
    ⟨v, (G.isSimpleCycle_iff.mp hv).1⟩
  have hΘs_disp : ∀ p : P, multicycleDisp Θ p = multicycleDisp Θs p := by
    intro p
    rw [hΘ.disp_eq_sum_parikh p, hΘs_mc.disp_eq_sum_parikh p]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hΘs_par e]
  -- Step 2: Set up the finite set `C` of distinct simple cycles appearing in `Θs`.
  let C : Finset (List (S × Transition P × S)) := Θs.toFinset
  let sgn : P → ℤ := fun p ↦ if 0 ≤ multicycleDisp Θ p then 1 else -1
  let f₀ : P → ℕ := fun p ↦ (multicycleDisp Θ p).natAbs
  let g₀ : C → ℕ := fun c ↦ Θs.count c.1
  have hg₀_par : ∀ e, multicycleParikh Θ e = ∑ c : C, g₀ c * parikh c.1 e := by
    intro e
    rw [hΘs_par e]
    have hcount : ∀ l : List (List (S × Transition P × S)), (∀ x ∈ l, x ∈ C) →
        multicycleParikh l e = ∑ c : C, l.count c.1 * parikh c.1 e := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        intro hl
        have ha : a ∈ C := hl a (List.mem_cons_self ..)
        rw [multicycleParikh_cons, ihl (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
        have hstep : ∀ c : C, (a :: l).count c.1 * parikh c.1 e =
            (if c = ⟨a, ha⟩ then parikh c.1 e else 0) + l.count c.1 * parikh c.1 e := by
          intro c
          simp only [List.count_cons, beq_iff_eq]
          by_cases hca : c = ⟨a, ha⟩
          · subst hca; simp [Nat.add_mul, Nat.add_comm]
          · have hne : a ≠ c.1 := fun h ↦ hca (Subtype.ext h.symm)
            simp [hne, hca]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ ⟨a, ha⟩ (fun c : C ↦ parikh c.1 e)]
        simp
    exact hcount Θs fun x hx ↦ List.mem_toFinset.mpr hx
  have hg₀_disp : ∀ p : P, multicycleDisp Θ p = ∑ c : C, (g₀ c : ℤ) * pathDisp c.1 p := by
    intro p
    rw [hΘs_disp p]
    have hcount : ∀ l : List (List (S × Transition P × S)), (∀ x ∈ l, x ∈ C) →
        multicycleDisp l p = ∑ c : C, (l.count c.1 : ℤ) * pathDisp c.1 p := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        intro hl
        have ha : a ∈ C := hl a (List.mem_cons_self ..)
        rw [multicycleDisp_cons, ihl (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
        have hstep : ∀ c : C, ((a :: l).count c.1 : ℤ) * pathDisp c.1 p =
            (if c = ⟨a, ha⟩ then pathDisp c.1 p else 0) + (l.count c.1 : ℤ) * pathDisp c.1 p := by
          intro c
          simp only [List.count_cons, beq_iff_eq]
          by_cases hca : c = ⟨a, ha⟩
          · subst hca; simp [add_mul, add_comm]
          · have hne : a ≠ c.1 := fun h ↦ hca (Subtype.ext h.symm)
            simp [hne, hca]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ ⟨a, ha⟩ (fun c : C ↦ pathDisp c.1 p)]
        simp
    exact hcount Θs fun x hx ↦ List.mem_toFinset.mpr hx
  -- Homogeneous linear system `Sol (α, β)` (`main.tex:421`).
  let Sol : (P → ℕ) × (C → ℕ) → Prop := fun sol ↦
    ∀ p : P, sgn p * (sol.1 p : ℤ) = ∑ c : C, (sol.2 c : ℤ) * pathDisp c.1 p
  have hf₀g₀_sol : Sol (f₀, g₀) := by
    intro p
    rw [← hg₀_disp p]
    dsimp [sgn, f₀]
    split_ifs with hnonneg
    · omega
    · omega
  -- Step 3: Decompose `(f₀, g₀)` into a list `H` of minimal nonzero solutions of `Sol`.
  let solNorm : (P → ℕ) × (C → ℕ) → ℕ := fun sol ↦ (∑ p : P, sol.1 p) + ∑ c : C, sol.2 c
  let IsMinSol : (P → ℕ) × (C → ℕ) → Prop := fun sol ↦
    Sol sol ∧ 0 < solNorm sol ∧
    ∀ sol' : (P → ℕ) × (C → ℕ), Sol sol' → 0 < solNorm sol' →
      sol'.1 ≤ sol.1 → sol'.2 ≤ sol.2 → sol' = sol
  have hdecomp_sol : ∀ n : ℕ, ∀ sol : (P → ℕ) × (C → ℕ),
      solNorm sol = n → Sol sol →
      ∃ H : List ((P → ℕ) × (C → ℕ)),
        (∀ x ∈ H, IsMinSol x) ∧
        (∀ p : P, sol.1 p = (H.map fun x ↦ x.1 p).sum) ∧
        (∀ c : C, sol.2 c = (H.map fun x ↦ x.2 c).sum) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro sol hnorm hsol
      by_cases h0 : solNorm sol = 0
      · have h1 : ∀ p, sol.1 p = 0 := fun p ↦ by
          have : sol.1 p ≤ solNorm sol := le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ p)) (Nat.le_add_right _ _)
          omega
        have h2 : ∀ c, sol.2 c = 0 := fun c ↦ by
          have : sol.2 c ≤ solNorm sol := le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ c)) (Nat.le_add_left _ _)
          omega
        exact ⟨[], by simp, fun p ↦ by simp [h1 p], fun c ↦ by simp [h2 c]⟩
      · have hpos : 0 < solNorm sol := Nat.pos_of_ne_zero h0
        by_cases hmin : IsMinSol sol
        · exact ⟨[sol], by simp [hmin], fun p ↦ by simp, fun c ↦ by simp⟩
        · have hex : ∃ sol' : (P → ℕ) × (C → ℕ), Sol sol' ∧ 0 < solNorm sol' ∧
              sol'.1 ≤ sol.1 ∧ sol'.2 ≤ sol.2 ∧ sol' ≠ sol := by
            by_contra hno
            push Not at hno
            exact hmin ⟨hsol, hpos, hno⟩
          rcases hex with ⟨sol₁, hsol₁, hpos₁, hle1, hle2, hne⟩
          let sol₂ : (P → ℕ) × (C → ℕ) := (fun p ↦ sol.1 p - sol₁.1 p, fun c ↦ sol.2 c - sol₁.2 c)
          have hadd1 : ∀ p, sol.1 p = sol₁.1 p + sol₂.1 p :=
            fun p ↦ (Nat.add_sub_of_le (hle1 p)).symm
          have hadd2 : ∀ c, sol.2 c = sol₁.2 c + sol₂.2 c :=
            fun c ↦ (Nat.add_sub_of_le (hle2 c)).symm
          have hnorm_add : solNorm sol = solNorm sol₁ + solNorm sol₂ := by
            have s1 : ∑ p : P, sol.1 p = (∑ p : P, sol₁.1 p) + ∑ p : P, sol₂.1 p := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ ↦ hadd1 p
            have s2 : ∑ c : C, sol.2 c = (∑ c : C, sol₁.2 c) + ∑ c : C, sol₂.2 c := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ ↦ hadd2 c
            change (∑ p : P, sol.1 p) + (∑ c : C, sol.2 c) =
              ((∑ p : P, sol₁.1 p) + (∑ c : C, sol₁.2 c)) +
              ((∑ p : P, sol₂.1 p) + (∑ c : C, sol₂.2 c))
            rw [s1, s2]
            omega
          have hpos₂ : 0 < solNorm sol₂ := by
            by_contra h02
            apply hne
            apply Prod.ext
            · funext p
              have hp2 : sol₂.1 p ≤ solNorm sol₂ :=
                le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))
                  (Nat.le_add_right _ _)
              have := hadd1 p
              omega
            · funext c
              have hc2 : sol₂.2 c ≤ solNorm sol₂ :=
                le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))
                  (Nat.le_add_left _ _)
              have := hadd2 c
              omega
          have hsol₂ : Sol sol₂ := by
            intro p
            have h1 := hsol p
            have h2 := hsol₁ p
            have h3 : (sol.1 p : ℤ) = (sol₁.1 p : ℤ) + (sol₂.1 p : ℤ) := by
              exact_mod_cast hadd1 p
            have h4 : ∑ c : C, (sol.2 c : ℤ) * pathDisp c.1 p =
                (∑ c : C, (sol₁.2 c : ℤ) * pathDisp c.1 p) +
                ∑ c : C, (sol₂.2 c : ℤ) * pathDisp c.1 p := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hc : (sol.2 c : ℤ) = (sol₁.2 c : ℤ) + (sol₂.2 c : ℤ) := by
                exact_mod_cast hadd2 c
              rw [hc, add_mul]
            rw [h3, mul_add, h4] at h1
            linarith
          rcases ih (solNorm sol₁) (by omega) sol₁ rfl hsol₁ with ⟨H₁, hH₁, hH₁p, hH₁c⟩
          rcases ih (solNorm sol₂) (by omega) sol₂ rfl hsol₂ with ⟨H₂, hH₂, hH₂p, hH₂c⟩
          refine ⟨H₁ ++ H₂, fun x hx ↦ (List.mem_append.mp hx).elim (hH₁ x) (hH₂ x),
            fun p ↦ ?_, fun c ↦ ?_⟩
          · rw [List.map_append, List.sum_append, ← hH₁p p, ← hH₂p p, hadd1 p]
          · rw [List.map_append, List.sum_append, ← hH₁c c, ← hH₂c c, hadd2 c]
  rcases hdecomp_sol (solNorm (f₀, g₀)) (f₀, g₀) rfl hf₀g₀_sol with ⟨H, hHmin, hHp, hHc⟩
  -- Step 4: Bound `solNorm x ≤ B₀` for every minimal solution `x ∈ H` via Grinberg–Sevast'yanov.
  let M₀ := Fintype.card S * G.net.infNorm
  let B₀ := (2 * Fintype.card P * M₀ + 1) ^ Fintype.card P
  let K := (1 + 2 * Fintype.card S * G.net.infNorm) ^ (Fintype.card P * (Fintype.card P + 1))
  have hSB₀_le_K : Fintype.card S * B₀ ≤ K :=
    multicycle_steinitz_le_bound hd_pos hS_pos hTpos
  have hB₀_le_K : B₀ ≤ K := le_trans (Nat.le_mul_of_pos_left B₀ hS_pos) hSB₀_le_K
  have hmin_bound : ∀ x ∈ H, solNorm x ≤ B₀ := by
    intro x hxH
    rcases hHmin x hxH with ⟨hxsol, hxpos, hxmin⟩
    -- Expand `x` into a list of `L = solNorm x` tagged vectors of type `P ⊕ C`.
    let tagsP : List (P ⊕ C) :=
      (Finset.univ : Finset P).toList.flatMap fun p ↦ List.replicate (x.1 p) (Sum.inl p)
    let tagsC : List (P ⊕ C) :=
      (Finset.univ : Finset C).toList.flatMap fun c ↦ List.replicate (x.2 c) (Sum.inr c)
    let tags : List (P ⊕ C) := tagsP ++ tagsC
    have htagsP_count : ∀ p : P, tagsP.count (Sum.inl p) = x.1 p := by
      intro p
      have hndP : (Finset.univ : Finset P).toList.Nodup := Finset.nodup_toList _
      have hmemP : p ∈ (Finset.univ : Finset P).toList := by simp
      have hgen : ∀ l : List P, l.Nodup →
          (l.flatMap fun q ↦ List.replicate (x.1 q) (Sum.inl q : P ⊕ C)).count (Sum.inl p) =
            if p ∈ l then x.1 p else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons q l ihl =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.count_append, ihl hnd.2]
          by_cases hpq : p = q
          · subst hpq
            simp [hnd.1]
          · have hne : (Sum.inl q : P ⊕ C) ≠ Sum.inl p := fun h ↦ hpq (Sum.inl.inj h).symm
            simp [hpq, List.count_replicate, hne]
      simp [tagsP, hgen _ hndP, hmemP]
    have htagsP_inr : ∀ c : C, tagsP.count (Sum.inr c) = 0 := by
      intro c
      rw [List.count_eq_zero]
      intro hmem
      rcases List.mem_flatMap.mp hmem with ⟨p, _, hp⟩
      have := List.eq_of_mem_replicate hp
      nomatch this
    have htagsC_count : ∀ c : C, tagsC.count (Sum.inr c) = x.2 c := by
      intro c
      have hndC : (Finset.univ : Finset C).toList.Nodup := Finset.nodup_toList _
      have hgen : ∀ l : List C, l.Nodup →
          (l.flatMap fun q ↦ List.replicate (x.2 q) (Sum.inr q : P ⊕ C)).count (Sum.inr c) =
            if c ∈ l then x.2 c else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons q l ihl =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.count_append, ihl hnd.2]
          by_cases hcq : c = q
          · subst hcq
            simp [hnd.1]
          · have hne : (Sum.inr q : P ⊕ C) ≠ Sum.inr c := fun h ↦ hcq (Sum.inr.inj h).symm
            simp [hcq, List.count_replicate, hne]
      dsimp only [tagsC]
      rw [hgen _ hndC]
      simp
    have htagsC_inl : ∀ p : P, tagsC.count (Sum.inl p) = 0 := by
      intro p
      rw [List.count_eq_zero]
      intro hmem
      rcases List.mem_flatMap.mp hmem with ⟨c, _, hc⟩
      have := List.eq_of_mem_replicate hc
      nomatch this
    have htags_len : tags.length = solNorm x := by
      have hlenP : tagsP.length = ∑ p : P, x.1 p := by
        dsimp [tagsP]
        rw [List.length_flatMap]
        simp only [List.length_replicate]
        rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
        simp
      have hlenC : tagsC.length = ∑ c : C, x.2 c := by
        dsimp [tagsC]
        rw [List.length_flatMap]
        simp only [List.length_replicate]
        rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
        simp
      rw [List.length_append, hlenP, hlenC]
    let tagVec : (P ⊕ C) → P → ℤ := fun t p ↦ match t with
      | Sum.inl q => if q = p then sgn q else 0
      | Sum.inr c => -pathDisp c.1 p
    let v : Fin tags.length → P → ℤ := fun i p ↦ tagVec tags[i.1] p
    have hv_bound : ∀ i p, (v i p).natAbs ≤ M₀ := by
      intro i p
      dsimp only [v, tagVec]
      cases htag : tags[i.1] with
      | inl q =>
        dsimp only
        split_ifs
        · have hsgn : (sgn q).natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
          have hM₀ : 1 ≤ M₀ := Nat.mul_pos hS_pos hTpos
          omega
        · exact Nat.zero_le _
      | inr c =>
        dsimp only
        rcases hΘs_simple c.1 (List.mem_toFinset.mp c.2) with ⟨w, hw⟩
        simpa [Int.natAbs_neg] using hw.disp_natAbs_le p
    have hsum_sub : ∀ (s : Finset (Fin tags.length)),
        let a : P → ℕ := fun p ↦ (s.filter fun i ↦ tags[i.1] = Sum.inl p).card
        let b : C → ℕ := fun c ↦ (s.filter fun i ↦ tags[i.1] = Sum.inr c).card
        (∀ p : P, ∑ i ∈ s, v i p = sgn p * (a p : ℤ) - ∑ c : C, (b c : ℤ) * pathDisp c.1 p) ∧
        (s.card = (∑ p : P, a p) + ∑ c : C, b c) := by
      intro s a b
      have hpart : ∀ p : P, ∑ i ∈ s, v i p =
          (∑ q : P, ((s.filter fun i ↦ tags[i.1] = Sum.inl q).card : ℤ) *
            tagVec (Sum.inl q) p) +
          (∑ c : C, ((s.filter fun i ↦ tags[i.1] = Sum.inr c).card : ℤ) *
            tagVec (Sum.inr c) p) := by
        intro p
        have hfib : ∑ i ∈ s, v i p =
            ∑ t : P ⊕ C, ∑ i ∈ s.filter (fun i ↦ tags[i.1] = t), v i p := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin tags.length ↦ tags[i.1])
            (fun _ _ ↦ Finset.mem_univ _)]
        rw [hfib, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hconst : ∀ i ∈ s.filter (fun i ↦ tags[i.1] = Sum.inl q),
              v i p = tagVec (Sum.inl q) p := fun i hi ↦ by
            dsimp only [v]; rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hconst : ∀ i ∈ s.filter (fun i ↦ tags[i.1] = Sum.inr c),
              v i p = tagVec (Sum.inr c) p := fun i hi ↦ by
            dsimp only [v]; rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      constructor
      · intro p
        rw [hpart p]
        have hP : ∑ q : P, ((a q : ℤ) * tagVec (Sum.inl q) p) = sgn p * (a p : ℤ) := by
          have : ∀ q : P, (a q : ℤ) * tagVec (Sum.inl q) p =
              if q = p then sgn p * (a p : ℤ) else 0 := by
            intro q
            dsimp [tagVec]
            split_ifs with hqp
            · subst hqp; ring
            · ring
          simp_rw [this]
          simp
        have hC : ∑ c : C, (b c : ℤ) * tagVec (Sum.inr c) p =
            -∑ c : C, (b c : ℤ) * pathDisp c.1 p := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp [tagVec]; ring
        change (∑ q : P, (a q : ℤ) * tagVec (Sum.inl q) p) +
          (∑ c : C, (b c : ℤ) * tagVec (Sum.inr c) p) = _
        rw [hP, hC, sub_eq_add_neg]
      · have hfib : s.card = ∑ t : P ⊕ C, (s.filter fun i ↦ tags[i.1] = t).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise (f := fun i : Fin tags.length ↦ tags[i.1])
            (s := s) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
        rw [hfib, Fintype.sum_sum_type]
    have hcount_univ_P : ∀ p : P,
        (Finset.univ.filter fun i : Fin tags.length ↦ tags[i.1] = Sum.inl p).card = x.1 p := by
      intro p
      rw [← list_count_eq_card_filter_getElem tags (Sum.inl p), List.count_append,
        htagsP_count p, htagsC_inl p, add_zero]
    have hcount_univ_C : ∀ c : C,
        (Finset.univ.filter fun i : Fin tags.length ↦ tags[i.1] = Sum.inr c).card = x.2 c := by
      intro c
      rw [← list_count_eq_card_filter_getElem tags (Sum.inr c), List.count_append,
        htagsP_inr c, htagsC_count c, zero_add]
    have hv_sum : ∀ p : P, ∑ i : Fin tags.length, v i p = 0 := by
      intro p
      have h1 := (hsum_sub Finset.univ).1 p
      simp only [hcount_univ_P, hcount_univ_C] at h1
      rw [h1, hxsol p, sub_self]
    have hmin_v : ∀ s : Finset (Fin tags.length), s.Nonempty → s ≠ Finset.univ →
        ∃ p : P, ∑ i ∈ s, v i p ≠ 0 := by
      intro s hs_ne hs_ne_univ
      by_contra hall0
      push Not at hall0
      let a : P → ℕ := fun p ↦ (s.filter fun i ↦ tags[i.1] = Sum.inl p).card
      let b : C → ℕ := fun c ↦ (s.filter fun i ↦ tags[i.1] = Sum.inr c).card
      have hsol_ab : Sol (a, b) := by
        intro p
        have h1 := (hsum_sub s).1 p
        have h2 := hall0 p
        dsimp [a, b] at h1 ⊢
        linarith
      have hnorm_ab : solNorm (a, b) = s.card := ((hsum_sub s).2).symm
      have hpos_ab : 0 < solNorm (a, b) := hnorm_ab ▸ Finset.card_pos.mpr hs_ne
      have hle_a : a ≤ x.1 := fun p ↦ by
        rw [← hcount_univ_P p]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
      have hle_b : b ≤ x.2 := fun c ↦ by
        rw [← hcount_univ_C c]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
      have heq_x : (a, b) = x := hxmin (a, b) hsol_ab hpos_ab hle_a hle_b
      have hcard_eq : s.card = tags.length := by
        rw [← hnorm_ab, heq_x, htags_len]
      apply hs_ne_univ
      exact Finset.eq_univ_of_card s (by simpa using hcard_eq)
    rw [← htags_len]
    exact minimal_zero_sum_bound v M₀ hv_bound hv_sum hmin_v
  -- Step 5: Split `H` into `H₀` (vanishing on `Q`) and `H₁` (positive somewhere on `Q`).
  let isZeroQ : ((P → ℕ) × (C → ℕ)) → Bool := fun x ↦ decide (∀ q ∈ Q, x.1 q = 0)
  let H₀ := H.filter isZeroQ
  let H₁ := H.filter fun x ↦ !isZeroQ x
  have hH_split_gen : ∀ (l : List ((P → ℕ) × (C → ℕ))) (Ffn : ((P → ℕ) × (C → ℕ)) → ℕ),
      (l.map Ffn).sum =
        ((l.filter isZeroQ).map Ffn).sum + ((l.filter fun x ↦ !isZeroQ x).map Ffn).sum := by
    intro l Ffn
    induction l with
    | nil => simp
    | cons x l ihl =>
      cases h : isZeroQ x <;> simp [h, ihl] <;> omega
  have hH_split : ∀ (Ffn : ((P → ℕ) × (C → ℕ)) → ℕ),
      (H.map Ffn).sum = (H₀.map Ffn).sum + (H₁.map Ffn).sum := hH_split_gen H
  have hH₁_len : H₁.length ≤ actionL1Norm (restrictAction Q (multicycleDisp Θ)) := by
    have hge1 : ∀ x ∈ H₁, 1 ≤ ∑ q : Q, x.1 q.1 := by
      intro x hx
      have hnot : ¬ ∀ q ∈ Q, x.1 q = 0 := by
        have hb : (!isZeroQ x) = true := (List.mem_filter.mp hx).2
        rw [Bool.not_eq_true'] at hb
        exact of_decide_eq_false hb
      push Not at hnot
      rcases hnot with ⟨q, hqQ, hqne⟩
      have hqpos : 1 ≤ x.1 q := Nat.pos_of_ne_zero hqne
      exact le_trans hqpos (Finset.single_le_sum (f := fun r : Q ↦ x.1 r.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨q, hqQ⟩))
    have hlen_le_sum : ∀ l : List ((P → ℕ) × (C → ℕ)),
        (∀ x ∈ l, 1 ≤ ∑ q : Q, x.1 q.1) → l.length ≤ (l.map fun x ↦ ∑ q : Q, x.1 q.1).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x l ihl =>
        intro hl
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hx1 := hl x (List.mem_cons_self ..)
        have htl := ihl (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
        omega
    have h1 : H₁.length ≤ (H₁.map fun x ↦ ∑ q : Q, x.1 q.1).sum := hlen_le_sum H₁ hge1
    have h2 : (H₁.map fun x ↦ ∑ q : Q, x.1 q.1).sum ≤ (H.map fun x ↦ ∑ q : Q, x.1 q.1).sum := by
      have := hH_split (fun x ↦ ∑ q : Q, x.1 q.1)
      omega
    have h3 : (H.map fun x ↦ ∑ q : Q, x.1 q.1).sum =
        actionL1Norm (restrictAction Q (multicycleDisp Θ)) := by
      rw [actionL1Norm_eq_sum]
      have hswap : ∀ l : List ((P → ℕ) × (C → ℕ)),
          (l.map fun x ↦ ∑ q : Q, x.1 q.1).sum = ∑ q : Q, (l.map fun x ↦ x.1 q.1).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl, Finset.sum_add_distrib]
      rw [hswap H]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hHp q.1, restrictAction_apply]
    omega
  -- Step 6: Pick witnesses in `H₀` for frequent edges `F` and large coordinates `R`.
  have hsum_le_len_mul : ∀ (fn : ((P → ℕ) × (C → ℕ)) → ℕ) (l : List ((P → ℕ) × (C → ℕ))),
      (∀ x ∈ l, fn x ≤ K) → (l.map fn).sum ≤ l.length * K := by
    intro fn l
    induction l with
    | nil => intro _; simp
    | cons x l ihl =>
      intro hl
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := hl x (List.mem_cons_self ..)
      have h2 := ihl (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      omega
  have hex_pos_of_sum_pos : ∀ (fn : ((P → ℕ) × (C → ℕ)) → ℕ) (l : List ((P → ℕ) × (C → ℕ))),
      0 < (l.map fn).sum → ∃ x ∈ l, 0 < fn x := by
    intro fn l
    induction l with
    | nil => simp
    | cons x l ihl =>
      intro hp
      simp only [List.map_cons, List.sum_cons] at hp
      by_cases hx : 0 < fn x
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · rcases ihl (by omega) with ⟨y, hy, hpy⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
  let F : Finset (S × Transition P × S) :=
    G.edges_finite.toFinset.filter fun e ↦ k ≤ multicycleParikh Θ e
  let R : Finset P := Finset.univ.filter fun p ↦ k ≤ (multicycleDisp Θ p).natAbs
  have hex_edge : ∀ e ∈ F, ∃ x ∈ H₀, 0 < ∑ c : C, x.2 c * parikh c.1 e := by
    intro e heF
    have hke : k ≤ multicycleParikh Θ e := (Finset.mem_filter.mp heF).2
    let eCount : ((P → ℕ) × (C → ℕ)) → ℕ := fun x ↦ ∑ c : C, x.2 c * parikh c.1 e
    have hsum_all : (H.map eCount).sum = multicycleParikh Θ e := by
      rw [hg₀_par e]
      have hswap : ∀ l : List ((P → ℕ) × (C → ℕ)),
          (l.map eCount).sum = ∑ c : C, (l.map fun x ↦ x.2 c).sum * parikh c.1 e := by
        intro l
        induction l with
        | nil => simp
        | cons x l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl, eCount]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
      rw [hswap H]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [← hHc c]
    have hsum_H₁ : (H₁.map eCount).sum ≤ H₁.length * K := by
      refine hsum_le_len_mul eCount H₁ fun x hx ↦ ?_
      have hxH : x ∈ H := (List.mem_filter.mp hx).1
      have he_le : eCount x ≤ ∑ c : C, x.2 c := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rcases hΘs_simple c.1 (List.mem_toFinset.mp c.2) with ⟨w, hw⟩
        simpa using Nat.mul_le_mul_left (x.2 c) (hw.parikh_le_one e)
      exact le_trans he_le (le_trans (Nat.le_add_left _ _) (le_trans (hmin_bound x hxH) hB₀_le_K))
    have hH₁_lt_k : (H₁.map eCount).sum < k :=
      lt_of_le_of_lt (le_trans hsum_H₁ (Nat.mul_le_mul_right K hH₁_len)) hk
    have hH₀_pos : 0 < (H₀.map eCount).sum := by
      have hsp := hH_split eCount
      omega
    exact hex_pos_of_sum_pos eCount H₀ hH₀_pos
  have hex_coord : ∀ p ∈ R, ∃ x ∈ H₀, 0 < x.1 p := by
    intro p hpR
    have hkp : k ≤ f₀ p := (Finset.mem_filter.mp hpR).2
    have hsum_all : (H.map fun x ↦ x.1 p).sum = f₀ p := (hHp p).symm
    have hsum_H₁ : (H₁.map fun x ↦ x.1 p).sum ≤ H₁.length * K := by
      refine hsum_le_len_mul (fun x ↦ x.1 p) H₁ fun x hx ↦ ?_
      have hxH : x ∈ H := (List.mem_filter.mp hx).1
      have hle_norm : x.1 p ≤ solNorm x :=
        le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))
          (Nat.le_add_right _ _)
      exact le_trans hle_norm (le_trans (hmin_bound x hxH) hB₀_le_K)
    have hH₁_lt_k : (H₁.map fun x ↦ x.1 p).sum < k :=
      lt_of_le_of_lt (le_trans hsum_H₁ (Nat.mul_le_mul_right K hH₁_len)) hk
    have hH₀_pos : 0 < (H₀.map fun x ↦ x.1 p).sum := by
      have hsp := hH_split (fun x ↦ x.1 p)
      omega
    exact hex_pos_of_sum_pos (fun x ↦ x.1 p) H₀ hH₀_pos
  -- Step 7: Combine chosen witnesses from `H₀` into `(α', β')` and materialize `Θ'`.
  let xEdge : F → (P → ℕ) × (C → ℕ) := fun e ↦ (hex_edge e.1 e.2).choose
  have hxEdge_mem : ∀ e : F, xEdge e ∈ H₀ := fun e ↦ (hex_edge e.1 e.2).choose_spec.1
  have hxEdge_pos : ∀ e : F, 0 < ∑ c : C, (xEdge e).2 c * parikh c.1 e.1 :=
    fun e ↦ (hex_edge e.1 e.2).choose_spec.2
  let xCoord : R → (P → ℕ) × (C → ℕ) := fun p ↦ (hex_coord p.1 p.2).choose
  have hxCoord_mem : ∀ p : R, xCoord p ∈ H₀ := fun p ↦ (hex_coord p.1 p.2).choose_spec.1
  have hxCoord_pos : ∀ p : R, 0 < (xCoord p).1 p.1 := fun p ↦ (hex_coord p.1 p.2).choose_spec.2
  let α' : P → ℕ := fun p ↦ (∑ e : F, (xEdge e).1 p) + ∑ r : R, (xCoord r).1 p
  let β' : C → ℕ := fun c ↦ (∑ e : F, (xEdge e).2 c) + ∑ r : R, (xCoord r).2 c
  let Θ' : List (List (S × Transition P × S)) :=
    (Finset.univ : Finset C).toList.flatMap fun c ↦ List.replicate (β' c) c.1
  have hΘ'_mc : G.IsMulticycle Θ' := G.isMulticycle_iff.mpr fun θ hθ ↦ by
    rcases List.mem_flatMap.mp hθ with ⟨c, _, hc⟩
    rw [List.eq_of_mem_replicate hc]
    exact (G.isMulticycle_iff.mp hΘs_mc) c.1 (List.mem_toFinset.mp c.2)
  have hΘ'_par : ∀ e, multicycleParikh Θ' e = ∑ c : C, β' c * parikh c.1 e := by
    intro e
    dsimp [Θ']
    have hgen : ∀ l : List C, l.Nodup →
        multicycleParikh (l.flatMap fun c ↦ List.replicate (β' c) c.1) e =
          ∑ c ∈ l.toFinset, β' c * parikh c.1 e := by
      intro l
      induction l with
      | nil => simp
      | cons c l ihl =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, multicycleParikh_append, ihl hnd.2, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
        congr 1
        clear ihl hnd
        induction (β' c) with
        | zero => simp
        | succ m ihm =>
          rw [List.replicate_succ, multicycleParikh_cons, ihm]
          ring
    rw [hgen _ (Finset.nodup_toList _)]
    simp
  have hΘ'_disp : ∀ p : P, multicycleDisp Θ' p = ∑ c : C, (β' c : ℤ) * pathDisp c.1 p := by
    intro p
    dsimp [Θ']
    have hgen : ∀ l : List C, l.Nodup →
        multicycleDisp (l.flatMap fun c ↦ List.replicate (β' c) c.1) p =
          ∑ c ∈ l.toFinset, (β' c : ℤ) * pathDisp c.1 p := by
      intro l
      induction l with
      | nil => simp
      | cons c l ihl =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, multicycleDisp_append, ihl hnd.2, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
        congr 1
        clear ihl hnd
        induction (β' c) with
        | zero => simp
        | succ m ihm =>
          rw [List.replicate_succ, multicycleDisp_cons, ihm]
          push_cast
          ring
    rw [hgen _ (Finset.nodup_toList _)]
    simp
  have hΘ'_len : multicycleLength Θ' = ∑ c : C, β' c * c.1.length := by
    dsimp [Θ']
    have hgen : ∀ l : List C, l.Nodup →
        multicycleLength (l.flatMap fun c ↦ List.replicate (β' c) c.1) =
          ∑ c ∈ l.toFinset, β' c * c.1.length := by
      intro l
      induction l with
      | nil => simp
      | cons c l ihl =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, multicycleLength_append, ihl hnd.2, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
        congr 1
        clear ihl hnd
        induction (β' c) with
        | zero => simp
        | succ m ihm =>
          rw [List.replicate_succ, multicycleLength_cons, ihm]
          ring
    rw [hgen _ (Finset.nodup_toList _)]
    simp
  have hα'β'_sol : ∀ p : P, multicycleDisp Θ' p = sgn p * (α' p : ℤ) := by
    intro p
    have hE : ∑ e : F, sgn p * ((xEdge e).1 p : ℤ) =
        ∑ c : C, (∑ e : F, ((xEdge e).2 c : ℤ)) * pathDisp c.1 p := by
      have hsolE : ∀ e : F, sgn p * ((xEdge e).1 p : ℤ) =
          ∑ c : C, ((xEdge e).2 c : ℤ) * pathDisp c.1 p :=
        fun e ↦ (hHmin _ (List.mem_filter.mp (hxEdge_mem e)).1).1 p
      simp_rw [hsolE]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    have hR : ∑ r : R, sgn p * ((xCoord r).1 p : ℤ) =
        ∑ c : C, (∑ r : R, ((xCoord r).2 c : ℤ)) * pathDisp c.1 p := by
      have hsolR : ∀ r : R, sgn p * ((xCoord r).1 p : ℤ) =
          ∑ c : C, ((xCoord r).2 c : ℤ) * pathDisp c.1 p :=
        fun r ↦ (hHmin _ (List.mem_filter.mp (hxCoord_mem r)).1).1 p
      simp_rw [hsolR]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    calc
      multicycleDisp Θ' p = ∑ c : C, (β' c : ℤ) * pathDisp c.1 p := hΘ'_disp p
      _ = ∑ c : C, ((∑ e : F, ((xEdge e).2 c : ℤ)) + ∑ r : R, ((xCoord r).2 c : ℤ)) *
            pathDisp c.1 p := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hβc : (β' c : ℤ) =
            (∑ e : F, ((xEdge e).2 c : ℤ)) + ∑ r : R, ((xCoord r).2 c : ℤ) := by
          change (((∑ e : F, (xEdge e).2 c) + ∑ r : R, (xCoord r).2 c : ℕ) : ℤ) = _
          rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        rw [hβc]
      _ = (∑ c : C, (∑ e : F, ((xEdge e).2 c : ℤ)) * pathDisp c.1 p) +
          (∑ c : C, (∑ r : R, ((xCoord r).2 c : ℤ)) * pathDisp c.1 p) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ e : F, sgn p * ((xEdge e).1 p : ℤ)) + ∑ r : R, sgn p * ((xCoord r).1 p : ℤ) := by
        rw [← hE, ← hR]
      _ = sgn p * (α' p : ℤ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        have hαc : (α' p : ℤ) =
            (∑ e : F, ((xEdge e).1 p : ℤ)) + ∑ r : R, ((xCoord r).1 p : ℤ) := by
          change (((∑ e : F, (xEdge e).1 p) + ∑ r : R, (xCoord r).1 p : ℕ) : ℤ) = _
          rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        rw [hαc]
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
  refine ⟨Θ', hΘ'_mc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Δ(Θ)(p) ≤ 0 → Δ(Θ')(p) ≤ 0`.
    intro p hp
    rw [hα'β'_sol p]
    by_cases hp0 : multicycleDisp Θ p = 0
    · have hf0 : f₀ p = 0 := by simp [f₀, hp0]
      have hH0 : ∀ x ∈ H, x.1 p = 0 := by
        intro x hx
        have hsum0 : (H.map fun y ↦ y.1 p).sum = 0 := (hHp p).symm.trans hf0
        have hle : x.1 p ≤ (H.map fun y ↦ y.1 p).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
        omega
      have hα0 : α' p = 0 := by
        have s1 : ∑ e : F, (xEdge e).1 p = 0 :=
          Finset.sum_eq_zero fun e _ ↦ hH0 _ (List.mem_filter.mp (hxEdge_mem e)).1
        have s2 : ∑ r : R, (xCoord r).1 p = 0 :=
          Finset.sum_eq_zero fun r _ ↦ hH0 _ (List.mem_filter.mp (hxCoord_mem r)).1
        change (∑ e : F, (xEdge e).1 p) + ∑ r : R, (xCoord r).1 p = 0
        rw [s1, s2]
      simp [hα0]
    · have hlt : multicycleDisp Θ p < 0 := lt_of_le_of_ne hp hp0
      have hsgn : sgn p = -1 := by simp [sgn, not_le.mpr hlt]
      rw [hsgn]
      omega
  · -- `Δ(Θ)(p) ≤ -k → Δ(Θ')(p) < 0`.
    intro p hp
    rw [hα'β'_sol p]
    have hlt : multicycleDisp Θ p < 0 := by omega
    have hsgn : sgn p = -1 := by simp [sgn, not_le.mpr hlt]
    have hpR : p ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩
    have hαpos : 0 < α' p := by
      have h1 : 0 < (xCoord ⟨p, hpR⟩).1 p := hxCoord_pos ⟨p, hpR⟩
      have h2 : (xCoord ⟨p, hpR⟩).1 p ≤ ∑ r : R, (xCoord r).1 p :=
        Finset.single_le_sum (f := fun r : R ↦ (xCoord r).1 p)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_left _ _))
    rw [hsgn]
    omega
  · -- `0 ≤ Δ(Θ)(p) → 0 ≤ Δ(Θ')(p)`.
    intro p hp
    rw [hα'β'_sol p]
    have hsgn : sgn p = 1 := by simp [sgn, hp]
    rw [hsgn, one_mul]
    exact Nat.cast_nonneg _
  · -- `k ≤ Δ(Θ)(p) → 0 < Δ(Θ')(p)`.
    intro p hp
    rw [hα'β'_sol p]
    have hnonneg : 0 ≤ multicycleDisp Θ p := by omega
    have hsgn : sgn p = 1 := by simp [sgn, hnonneg]
    have hpR : p ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩
    have hαpos : 0 < α' p := by
      have h1 : 0 < (xCoord ⟨p, hpR⟩).1 p := hxCoord_pos ⟨p, hpR⟩
      have h2 : (xCoord ⟨p, hpR⟩).1 p ≤ ∑ r : R, (xCoord r).1 p :=
        Finset.single_le_sum (f := fun r : R ↦ (xCoord r).1 p)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_left _ _))
    rw [hsgn, one_mul]
    exact Nat.cast_pos.mpr hαpos
  · -- `q ∈ Q → Δ(Θ')(q) = 0`.
    intro q hqQ
    rw [hα'β'_sol q]
    have hα0 : α' q = 0 := by
      have s1 : ∑ e : F, (xEdge e).1 q = 0 := Finset.sum_eq_zero fun e _ ↦
        of_decide_eq_true (List.mem_filter.mp (hxEdge_mem e)).2 q hqQ
      have s2 : ∑ r : R, (xCoord r).1 q = 0 := Finset.sum_eq_zero fun r _ ↦
        of_decide_eq_true (List.mem_filter.mp (hxCoord_mem r)).2 q hqQ
      change (∑ e : F, (xEdge e).1 q) + ∑ r : R, (xCoord r).1 q = 0
      rw [s1, s2]
    simp [hα0]
  · -- `e ∈ E ∧ #Θ(e) ≥ k → #Θ'(e) > 0`.
    intro e heE hke
    rw [hΘ'_par e]
    have heF : e ∈ F := Finset.mem_filter.mpr ⟨G.edges_finite.mem_toFinset.mpr heE, hke⟩
    have hpos : 0 < ∑ c : C, (xEdge ⟨e, heF⟩).2 c * parikh c.1 e := hxEdge_pos ⟨e, heF⟩
    have hle : ∑ c : C, (xEdge ⟨e, heF⟩).2 c * parikh c.1 e ≤ ∑ c : C, β' c * parikh c.1 e := by
      refine Finset.sum_le_sum fun c _ ↦ Nat.mul_le_mul_right _ ?_
      change (xEdge ⟨e, heF⟩).2 c ≤ (∑ e' : F, (xEdge e').2 c) + ∑ r : R, (xCoord r).2 c
      exact le_trans (Finset.single_le_sum (f := fun e' : F ↦ (xEdge e').2 c)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨e, heF⟩ : F))) (Nat.le_add_right _ _)
    exact lt_of_lt_of_le hpos hle
  · -- Length bound `|Θ'| ≤ (|E| + |P|) · K`.
    rw [hΘ'_len]
    have hβ_sum : ∑ c : C, β' c ≤ (F.card + R.card) * B₀ := by
      have hsplit : ∑ c : C, β' c =
          (∑ e : F, ∑ c : C, (xEdge e).2 c) + ∑ r : R, ∑ c : C, (xCoord r).2 c := by
        change ∑ c : C, ((∑ e : F, (xEdge e).2 c) + ∑ r : R, (xCoord r).2 c) = _
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hsplit]
      have hE : ∑ e : F, ∑ c : C, (xEdge e).2 c ≤ F.card * B₀ := by
        calc
          ∑ e : F, ∑ c : C, (xEdge e).2 c ≤ ∑ _e : F, B₀ := Finset.sum_le_sum fun e _ ↦
            le_trans (Nat.le_add_left _ _) (hmin_bound _ (List.mem_filter.mp (hxEdge_mem e)).1)
          _ = F.card * B₀ := by simp
      have hR : ∑ r : R, ∑ c : C, (xCoord r).2 c ≤ R.card * B₀ := by
        calc
          ∑ r : R, ∑ c : C, (xCoord r).2 c ≤ ∑ _r : R, B₀ := Finset.sum_le_sum fun r _ ↦
            le_trans (Nat.le_add_left _ _) (hmin_bound _ (List.mem_filter.mp (hxCoord_mem r)).1)
          _ = R.card * B₀ := by simp
      calc
        (∑ e : F, ∑ c : C, (xEdge e).2 c) + ∑ r : R, ∑ c : C, (xCoord r).2 c
            ≤ F.card * B₀ + R.card * B₀ := Nat.add_le_add hE hR
        _ = (F.card + R.card) * B₀ := by ring
    have hF_le : F.card ≤ G.edges.ncard := by
      rw [Set.ncard_eq_toFinset_card _ G.edges_finite]
      exact Finset.card_filter_le _ _
    have hR_le : R.card ≤ Fintype.card P := by
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    calc
      ∑ c : C, β' c * c.1.length
          ≤ ∑ c : C, β' c * Fintype.card S := Finset.sum_le_sum fun c _ ↦
            Nat.mul_le_mul_left _ (let ⟨v, hv⟩ := hΘs_simple c.1 (List.mem_toFinset.mp c.2);
              hv.length_le_card)
      _ = (∑ c : C, β' c) * Fintype.card S := (Finset.sum_mul _ _ _).symm
      _ ≤ ((F.card + R.card) * B₀) * Fintype.card S := Nat.mul_le_mul_right _ hβ_sum
      _ = (F.card + R.card) * (Fintype.card S * B₀) := by ring
      _ ≤ (G.edges.ncard + Fintype.card P) * K :=
        Nat.mul_le_mul (Nat.add_le_add hF_le hR_le) hSB₀_le_K

end Papers.arxiv_2109_15171
