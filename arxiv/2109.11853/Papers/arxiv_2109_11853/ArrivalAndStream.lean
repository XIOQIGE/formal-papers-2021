module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.DecisionSketch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arrival Handling (`HandleArrival`) and Chronological Stream Execution

Formalizes Algorithm 2 (`HandleArrival`, `main.tex:601-650`), its invariant-restoration lemma
(`main.tex:654-715`), and full chronological sliding-window execution (`runDecisionSketch`)
for de Berg, Monemizadeh, and Zhong, *"$k$-Center Clustering with Outliers in the Sliding-Window
Model"* (`arXiv:2109.11853`).

## Main definitions

* `Papers.arxiv_2109_11853.handleArrival`: Algorithm 2 (`main.tex:601-650`).
* `Papers.arxiv_2109_11853.StreamEvent`, `runDecisionSketch`: chronological event-stream
  execution of the decision sketch up to any query time `t`.

## Main results

* `handleArrival_invariants`: Lemma (`main.tex:654-656`), restoring `(Inv-1)`–`(Inv-5)` after an
  arrival in a space of doubling dimension `d`.
* `runDecisionSketch_invariants`: proves `(Inv-1)`–`(Inv-5)` hold at every query time `t` for
  any valid sliding-window stream.
-/

public section

namespace Papers.arxiv_2109_11853

/-! ### Step 4(b): greedy mini-ball creation -/

/-- Step 4(b) helper: greedily insert points of `L` into existing mini-balls of radius `ε * ρ`
or create new mini-balls centered at uncovered points (`main.tex:639-643`). -/
noncomputable def insertIntoMiniBalls {X : Type*} [PseudoMetricSpace X] (ε ρ : ℝ) :
    List (TimedPoint X) → Finset X × (X → Finset (TimedPoint X)) →
      Finset X × (X → Finset (TimedPoint X))
  | [], st => st
  | q :: qs, (centers, rep) => by
      classical
      exact insertIntoMiniBalls ε ρ qs <|
        if hex : ∃ c ∈ centers, dist q.point c ≤ ε * ρ then
          let c := hex.choose
          (centers, fun x ↦ if x = c then insert q (rep x) else rep x)
        else
          (insert q.point centers,
            fun x ↦ if x = q.point then {q} else rep x)

private theorem insertIntoMiniBalls_spec {X : Type*} [PseudoMetricSpace X]
    (ε ρ : ℝ) (hερ : 0 ≤ ε * ρ)
    (L : List (TimedPoint X)) (hnd : L.Nodup)
    (centers₀ : Finset X) (rep₀ : X → Finset (TimedPoint X))
    (hspread₀ : (centers₀ : Set X).Pairwise fun c₁ c₂ ↦ ε * ρ < dist c₁ c₂)
    (hdist₀ : ∀ c ∈ centers₀, ∀ p ∈ rep₀ c, dist p.point c ≤ ε * ρ)
    (hout₀ : ∀ c, c ∉ centers₀ → rep₀ c = ∅)
    (hdisj₀ : (centers₀ : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (rep₀ c₁) (rep₀ c₂))
    (hL_disj : ∀ q ∈ L, ∀ c ∈ centers₀, q ∉ rep₀ c) :
    let res := insertIntoMiniBalls ε ρ L (centers₀, rep₀)
    centers₀ ⊆ res.1 ∧
      (∀ c ∈ res.1, c ∈ centers₀ ∨ ∃ q ∈ L, q.point = c) ∧
      ((res.1 : Set X).Pairwise fun c₁ c₂ ↦ ε * ρ < dist c₁ c₂) ∧
      (∀ c ∈ centers₀, rep₀ c ⊆ res.2 c) ∧
      (∀ c ∈ res.1, ∀ p ∈ res.2 c, dist p.point c ≤ ε * ρ) ∧
      (∀ c, c ∉ res.1 → res.2 c = ∅) ∧
      ((res.1 : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (res.2 c₁) (res.2 c₂)) ∧
      (∀ p, (∃ c ∈ res.1, p ∈ res.2 c) ↔ (∃ c ∈ centers₀, p ∈ rep₀ c) ∨ p ∈ L) := by
  classical
  induction L generalizing centers₀ rep₀ with
  | nil =>
    refine ⟨Finset.Subset.rfl, fun c hc ↦ Or.inl hc, hspread₀, fun _ _ ↦ Finset.Subset.rfl,
      hdist₀, hout₀, hdisj₀, fun p ↦ by simp [insertIntoMiniBalls]⟩
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    simp only [insertIntoMiniBalls]
    split_ifs with hex
    · set c₀ := hex.choose
      have hc₀_mem : c₀ ∈ centers₀ := hex.choose_spec.1
      have hqc₀ : dist q.point c₀ ≤ ε * ρ := hex.choose_spec.2
      let rep₁ : X → Finset (TimedPoint X) :=
        fun x ↦ if x = c₀ then insert q (rep₀ x) else rep₀ x
      have hdist₁ : ∀ c ∈ centers₀, ∀ p ∈ rep₁ c, dist p.point c ≤ ε * ρ := by
        intro c hc p hp
        by_cases hcc₀ : c = c₀
        · simp only [rep₁, hcc₀, ↓reduceIte, Finset.mem_insert] at hp
          rcases hp with rfl | hp'
          · rwa [hcc₀]
          · exact hdist₀ c hc p (by rwa [hcc₀])
        · simp only [rep₁, hcc₀, ↓reduceIte] at hp
          exact hdist₀ c hc p hp
      have hout₁ : ∀ c, c ∉ centers₀ → rep₁ c = ∅ := by
        intro c hc
        have hne : c ≠ c₀ := fun h ↦ hc (h ▸ hc₀_mem)
        simp [rep₁, hne, hout₀ c hc]
      have hdisj₁ : (centers₀ : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (rep₁ c₁) (rep₁ c₂) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        by_cases h1 : c₁ = c₀
        · have h2 : c₂ ≠ c₀ := fun h ↦ hne (h1.trans h.symm)
          simp only [rep₁, h1, ↓reduceIte, Finset.mem_insert] at hp₁
          simp only [rep₁, h2, ↓reduceIte] at hp₂
          rcases hp₁ with rfl | hp₁'
          · exact hL_disj p List.mem_cons_self c₂ hc₂ hp₂
          · rw [← h1] at hp₁'
            exact Finset.disjoint_left.1 (hdisj₀ hc₁ hc₂ hne) hp₁' hp₂
        · by_cases h2 : c₂ = c₀
          · simp only [rep₁, h1, ↓reduceIte] at hp₁
            simp only [rep₁, h2, ↓reduceIte, Finset.mem_insert] at hp₂
            rcases hp₂ with rfl | hp₂'
            · exact hL_disj p List.mem_cons_self c₁ hc₁ hp₁
            · rw [← h2] at hp₂'
              exact Finset.disjoint_left.1 (hdisj₀ hc₁ hc₂ hne) hp₁ hp₂'
          · simp only [rep₁, h1, h2, ↓reduceIte] at hp₁ hp₂
            exact Finset.disjoint_left.1 (hdisj₀ hc₁ hc₂ hne) hp₁ hp₂
      have hqs_disj : ∀ q' ∈ qs, ∀ c ∈ centers₀, q' ∉ rep₁ c := by
        intro q' hq' c hc hmem
        by_cases hcc₀ : c = c₀
        · simp only [rep₁, hcc₀, ↓reduceIte, Finset.mem_insert] at hmem
          rcases hmem with rfl | hmem'
          · exact hnd.1 hq'
          · exact hL_disj q' (List.mem_cons_of_mem _ hq') c₀ hc₀_mem hmem'
        · simp only [rep₁, hcc₀, ↓reduceIte] at hmem
          exact hL_disj q' (List.mem_cons_of_mem _ hq') c hc hmem
      obtain ⟨hsub, hsrc, hspr, hmono, hdst, hout, hdj, hunion⟩ :=
        ih hnd.2 centers₀ rep₁ hspread₀ hdist₁ hout₁ hdisj₁ hqs_disj
      refine ⟨hsub, ?_, hspr, ?_, hdst, hout, hdj, ?_⟩
      · intro c hc
        rcases hsrc c hc with hc₀ | ⟨q', hq'qs, rfl⟩
        · exact Or.inl hc₀
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq'qs, rfl⟩
      · intro c hc
        have hstep : rep₀ c ⊆ rep₁ c := by
          by_cases hcc₀ : c = c₀
          · simp [rep₁, hcc₀, Finset.subset_insert]
          · simp [rep₁, hcc₀]
        exact hstep.trans (hmono c hc)
      · intro p
        rw [hunion p]
        constructor
        · rintro (⟨c, hc, hpc⟩ | hpqs)
          · by_cases hcc₀ : c = c₀
            · simp only [rep₁, hcc₀, ↓reduceIte, Finset.mem_insert] at hpc
              rcases hpc with rfl | hpc'
              · exact Or.inr List.mem_cons_self
              · exact Or.inl ⟨c₀, hc₀_mem, hpc'⟩
            · simp only [rep₁, hcc₀, ↓reduceIte] at hpc
              exact Or.inl ⟨c, hc, hpc⟩
          · exact Or.inr (List.mem_cons_of_mem _ hpqs)
        · rintro (⟨c, hc, hpc⟩ | hpcons)
          · left
            refine ⟨c, hc, ?_⟩
            by_cases hcc₀ : c = c₀
            · rw [hcc₀] at hpc; simp [rep₁, hcc₀, hpc]
            · simp [rep₁, hcc₀, hpc]
          · rcases List.mem_cons.1 hpcons with rfl | hpqs
            · exact Or.inl ⟨c₀, hc₀_mem, by simp [rep₁]⟩
            · exact Or.inr hpqs
    · push Not at hex
      have hq_not_in : q.point ∉ centers₀ := fun hmem ↦ by
        have := hex q.point hmem
        rw [dist_self] at this
        linarith
      let centers₁ : Finset X := insert q.point centers₀
      let rep₁ : X → Finset (TimedPoint X) :=
        fun x ↦ if x = q.point then {q} else rep₀ x
      have hspread₁ : (centers₁ : Set X).Pairwise fun c₁ c₂ ↦ ε * ρ < dist c₁ c₂ := by
        intro c₁ hc₁ c₂ hc₂ hne
        simp only [centers₁, Finset.coe_insert, Set.mem_insert_iff] at hc₁ hc₂
        rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
        · exact absurd rfl hne
        · exact hex c₂ hc₂
        · rw [dist_comm]; exact hex c₁ hc₁
        · exact hspread₀ hc₁ hc₂ hne
      have hdist₁ : ∀ c ∈ centers₁, ∀ p ∈ rep₁ c, dist p.point c ≤ ε * ρ := by
        intro c hc p hp
        by_cases hcq : c = q.point
        · simp only [rep₁, hcq, ↓reduceIte, Finset.mem_singleton] at hp
          rw [hp, hcq, dist_self]
          exact hερ
        · simp only [rep₁, hcq, ↓reduceIte] at hp
          have hc₀ : c ∈ centers₀ := (Finset.mem_insert.1 hc).resolve_left hcq
          exact hdist₀ c hc₀ p hp
      have hout₁ : ∀ c, c ∉ centers₁ → rep₁ c = ∅ := by
        intro c hc
        simp only [centers₁, Finset.mem_insert, not_or] at hc
        simp [rep₁, hc.1, hout₀ c hc.2]
      have hdisj₁ : (centers₁ : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (rep₁ c₁) (rep₁ c₂) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [centers₁, Finset.coe_insert, Set.mem_insert_iff] at hc₁ hc₂
        by_cases h1 : c₁ = q.point
        · have h2 : c₂ ≠ q.point := fun h ↦ hne (h1.trans h.symm)
          have hc₂₀ : c₂ ∈ centers₀ := hc₂.resolve_left h2
          simp only [rep₁, h1, ↓reduceIte, Finset.mem_singleton] at hp₁
          simp only [rep₁, h2, ↓reduceIte] at hp₂
          rw [hp₁] at hp₂
          exact hL_disj q List.mem_cons_self c₂ hc₂₀ hp₂
        · by_cases h2 : c₂ = q.point
          · have hc₁₀ : c₁ ∈ centers₀ := hc₁.resolve_left h1
            simp only [rep₁, h1, ↓reduceIte] at hp₁
            simp only [rep₁, h2, ↓reduceIte, Finset.mem_singleton] at hp₂
            rw [hp₂] at hp₁
            exact hL_disj q List.mem_cons_self c₁ hc₁₀ hp₁
          · have hc₁₀ : c₁ ∈ centers₀ := hc₁.resolve_left h1
            have hc₂₀ : c₂ ∈ centers₀ := hc₂.resolve_left h2
            simp only [rep₁, h1, h2, ↓reduceIte] at hp₁ hp₂
            exact Finset.disjoint_left.1 (hdisj₀ hc₁₀ hc₂₀ hne) hp₁ hp₂
      have hqs_disj : ∀ q' ∈ qs, ∀ c ∈ centers₁, q' ∉ rep₁ c := by
        intro q' hq' c hc hmem
        by_cases hcq : c = q.point
        · simp only [rep₁, hcq, ↓reduceIte, Finset.mem_singleton] at hmem
          rw [hmem] at hq'
          exact hnd.1 hq'
        · simp only [rep₁, hcq, ↓reduceIte] at hmem
          have hc₀ : c ∈ centers₀ := (Finset.mem_insert.1 hc).resolve_left hcq
          exact hL_disj q' (List.mem_cons_of_mem _ hq') c hc₀ hmem
      obtain ⟨hsub, hsrc, hspr, hmono, hdst, hout, hdj, hunion⟩ :=
        ih hnd.2 centers₁ rep₁ hspread₁ hdist₁ hout₁ hdisj₁ hqs_disj
      refine ⟨(Finset.subset_insert _ _).trans hsub, ?_, hspr, ?_, hdst, hout, hdj, ?_⟩
      · intro c hc
        rcases hsrc c hc with hc₁ | ⟨q', hq'qs, rfl⟩
        · rcases Finset.mem_insert.1 hc₁ with rfl | hc₀
          · exact Or.inr ⟨q, List.mem_cons_self, rfl⟩
          · exact Or.inl hc₀
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq'qs, rfl⟩
      · intro c hc
        have hne : c ≠ q.point := fun h ↦ hq_not_in (h ▸ hc)
        have hstep : rep₀ c = rep₁ c := by simp [rep₁, hne]
        rw [hstep]
        exact hmono c (Finset.mem_insert_of_mem hc)
      · intro p
        rw [hunion p]
        constructor
        · rintro (⟨c, hc, hpc⟩ | hpqs)
          · by_cases hcq : c = q.point
            · simp only [rep₁, hcq, ↓reduceIte, Finset.mem_singleton] at hpc
              rw [hpc]
              exact Or.inr List.mem_cons_self
            · simp only [rep₁, hcq, ↓reduceIte] at hpc
              exact Or.inl ⟨c, (Finset.mem_insert.1 hc).resolve_left hcq, hpc⟩
          · exact Or.inr (List.mem_cons_of_mem _ hpqs)
        · rintro (⟨c, hc, hpc⟩ | hpcons)
          · have hne : c ≠ q.point := fun h ↦ hq_not_in (h ▸ hc)
            exact Or.inl ⟨c, Finset.mem_insert_of_mem hc, by simp [rep₁, hne, hpc]⟩
          · rcases List.mem_cons.1 hpcons with rfl | hpqs
            · exact Or.inl ⟨p.point, Finset.mem_insert_self _ _, by simp [rep₁]⟩
            · exact Or.inr hpqs

/-! ### Algorithm 2 (`HandleArrival`) and Invariant Preservation Lemma -/

/-- Algorithm 2 (`HandleArrival`, `main.tex:601-650`), parameterized by any constant-factor
`StrictDecisionOracle` at scale `ρ`. -/
noncomputable def handleArrival {X : Type*} [PseudoMetricSpace X] {k z : ℕ} {ρ c₀ : ℝ}
    (oracle : StrictDecisionOracle X k z ρ c₀) (W ε : ℝ)
    (sk : DecisionSketch X) (p_new : TimedPoint X) : DecisionSketch X := by
  classical
  let rep1 : X → Finset (TimedPoint X) :=
    if hex : ∃ c ∈ sk.centers, dist p_new.point c ≤ ε * ρ then
      fun x ↦ if x = hex.choose then insert p_new (sk.rep x) else sk.rep x
    else
      sk.rep
  let Q : Finset (TimedPoint X) := insert p_new sk.allPoints
  let L : List (TimedPoint X) := sortDesc Q
  let validIdx : Finset ℕ :=
    (Finset.range (L.length + 1)).filter fun i ↦ (oracle.decide (L.take i).toFinset).isSome
  exact if hne : validIdx.Nonempty then
    let iStar : ℕ := validIdx.max' hne
    let QiStar : Finset (TimedPoint X) := (L.take iStar).toFinset
    let Cstar : Finset X := (oracle.decide QiStar).getD ∅
    let tau' : ℝ := if hi : iStar < L.length then max sk.tau (expTime W L[iStar]) else sk.tau
    let inExp : X → Prop := fun x ↦ ∃ c ∈ Cstar, dist x c ≤ 2 * c₀ * ρ + ε * ρ
    let reused : Finset X := sk.centers.filter inExp
    let rep4a : X → Finset (TimedPoint X) :=
      fun c ↦ if c ∈ reused then rep1 c ∩ QiStar else ∅
    let Z : Finset (TimedPoint X) := QiStar \ (reused.biUnion rep4a)
    let Z_in : Finset (TimedPoint X) := Z.filter fun q ↦ inExp q.point
    let st4b := insertIntoMiniBalls ε ρ Z_in.toList (reused, rep4a)
    let centers' := st4b.1
    let rep' : X → Finset (TimedPoint X) := fun c ↦ keepNewest (z + 1) (st4b.2 c)
    let pOut' : Finset (TimedPoint X) := Z \ Z_in
    { tau := tau'
      centers := centers'
      rep := rep'
      pOut := pOut' }
  else
    sk

/-- **Invariant Preservation Lemma (`main.tex:654-656`)**: after `handleArrival` processes the
arrival of `p_new` at time `t = p_new.arrTime`, all five invariants `(Inv-1)`–`(Inv-5)` are
restored. -/
theorem handleArrival_invariants {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t_prev : ℝ}
    {sk : DecisionSketch X} {p_new : TimedPoint X}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W) (hk : 0 < k)
    (hρ : 0 < ρ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht_lt : t_prev < p_new.arrTime)
    (hact_eq : ∀ p, p ∈ activePoints stream W p_new.arrTime ↔
      p ∈ activePoints stream W t_prev ∨ p = p_new)
    (oracle : StrictDecisionOracle X k z ρ c₀)
    (hinv : SketchInvariants stream W d ρ ε c₀ k z t_prev sk) :
    SketchInvariants stream W d ρ ε c₀ k z p_new.arrTime
      (handleArrival oracle W ε sk p_new) := by
  classical
  have hc₀ : 1 ≤ c₀ := oracle.c₀_ge_one
  have hερ_pos : 0 < ε * ρ := mul_pos hε0 hρ
  have hp_act : p_new ∈ activePoints stream W p_new.arrTime := (hact_eq p_new).2 (Or.inr rfl)
  have hp_not_prev : p_new ∉ activePoints stream W t_prev := fun h ↦
    lt_irrefl p_new.arrTime (lt_of_le_of_lt (mem_activePoints.1 h).2.1 ht_lt)
  have hp_not_all : p_new ∉ sk.allPoints := fun h ↦ hp_not_prev (hinv.allPoints_subset h)
  let rep1 : X → Finset (TimedPoint X) :=
    if hex : ∃ c ∈ sk.centers, dist p_new.point c ≤ ε * ρ then
      fun x ↦ if x = hex.choose then insert p_new (sk.rep x) else sk.rep x
    else
      sk.rep
  let Q : Finset (TimedPoint X) := insert p_new sk.allPoints
  let L : List (TimedPoint X) := sortDesc Q
  let validIdx : Finset ℕ :=
    (Finset.range (L.length + 1)).filter fun i ↦ (oracle.decide (L.take i).toFinset).isSome
  have h0_valid : 0 ∈ validIdx := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _), ?_⟩
    by_contra hnone
    have hdec : oracle.decide ∅ = none := by
      cases h : oracle.decide ∅ with
      | none => rfl
      | some _ => exact absurd (by simp [h]) hnone
    have hgt := oracle.complete ∅ hdec
    rw [optRadius_eq_zero_of_card_le (Nat.zero_le z)] at hgt
    linarith
  have hne : validIdx.Nonempty := ⟨0, h0_valid⟩
  set iStar : ℕ := validIdx.max' hne
  set QiStar : Finset (TimedPoint X) := (L.take iStar).toFinset
  set Cstar : Finset X := (oracle.decide QiStar).getD ∅
  set tau' : ℝ := if hi : iStar < L.length then max sk.tau (expTime W L[iStar]) else sk.tau
  set inExp : X → Prop := fun x ↦ ∃ c ∈ Cstar, dist x c ≤ 2 * c₀ * ρ + ε * ρ
  set reused : Finset X := sk.centers.filter inExp
  set rep4a : X → Finset (TimedPoint X) := fun c ↦ if c ∈ reused then rep1 c ∩ QiStar else ∅
  set Z : Finset (TimedPoint X) := QiStar \ (reused.biUnion rep4a)
  set Z_in : Finset (TimedPoint X) := Z.filter fun q ↦ inExp q.point
  set st4b := insertIntoMiniBalls ε ρ Z_in.toList (reused, rep4a)
  set centers' := st4b.1
  set rep' : X → Finset (TimedPoint X) := fun c ↦ keepNewest (z + 1) (st4b.2 c)
  set pOut' : Finset (TimedPoint X) := Z \ Z_in
  have hsk_eq : handleArrival oracle W ε sk p_new =
      { tau := tau', centers := centers', rep := rep', pOut := pOut' } := by
    simp [handleArrival, hne, rep1, Q, L, validIdx, iStar, QiStar, Cstar, tau', inExp,
      reused, rep4a, Z, Z_in, st4b, centers', rep', pOut']
  rw [hsk_eq]
  have hQ_sub_act : Q ⊆ activePoints stream W p_new.arrTime := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hp_act
    · exact (hact_eq p).2 (Or.inl (hinv.allPoints_subset hp'))
  have hQ_sub_stream : Q ⊆ stream := hQ_sub_act.trans (activePoints_subset stream W _)
  have hQ_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.arrTime = q.arrTime → p = q :=
    fun p hp q hq heq ↦ hvalid.arrTime_inj p (hQ_sub_stream hp) q (hQ_sub_stream hq) heq
  have hL_gt : L.Pairwise fun a b ↦ b.arrTime < a.arrTime := sortDesc_pairwise_gt hQ_inj
  have hQi_sub_Q : QiStar ⊆ Q := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact mem_sortDesc.1 (List.mem_of_mem_take hp)
  have hQi_sub_act : QiStar ⊆ activePoints stream W p_new.arrTime := hQi_sub_Q.trans hQ_sub_act
  have hiStar_mem : iStar ∈ validIdx := Finset.max'_mem validIdx hne
  have hdec_some : oracle.decide QiStar = some Cstar := by
    have hisSome : (oracle.decide QiStar).isSome = true := (Finset.mem_filter.1 hiStar_mem).2
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hisSome
    have : Cstar = C := by simp [Cstar, hC]
    rwa [this]
  have hCstar_sol : IsValidKCenterSolution k z QiStar Cstar (2 * c₀ * ρ) :=
    (oracle.sound QiStar Cstar hdec_some).1
  have hrep_sub_rep1 : ∀ c ∈ sk.centers, sk.rep c ⊆ rep1 c := by
    intro c _
    by_cases hex : ∃ c' ∈ sk.centers, dist p_new.point c' ≤ ε * ρ
    · simp only [rep1, hex, ↓reduceDIte]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    · simp only [rep1, hex, ↓reduceDIte]
      exact Finset.Subset.rfl
  have hrep1_dist : ∀ c ∈ sk.centers, ∀ p ∈ rep1 c, dist p.point c ≤ ε * ρ := by
    intro c hc p hp
    by_cases hex : ∃ c' ∈ sk.centers, dist p_new.point c' ≤ ε * ρ
    · simp only [rep1, hex, ↓reduceDIte] at hp
      by_cases hceq : c = hex.choose
      · simp only [hceq, ↓reduceIte, Finset.mem_insert] at hp
        rcases hp with rfl | hp'
        · rw [hceq]; exact hex.choose_spec.2
        · exact (hinv.inv3_mem hex.choose hex.choose_spec.1 p hp').2 |> fun h ↦ by rwa [hceq]
      · simp only [hceq, ↓reduceIte] at hp
        exact (hinv.inv3_mem c hc p hp).2
    · simp only [rep1, hex, ↓reduceDIte] at hp
      exact (hinv.inv3_mem c hc p hp).2
  have hrep1_disj : (sk.centers : Set X).Pairwise fun c₁ c₂ ↦ Disjoint (rep1 c₁) (rep1 c₂) := by
    intro c₁ hc₁ c₂ hc₂ hne_c
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    by_cases hex : ∃ c' ∈ sk.centers, dist p_new.point c' ≤ ε * ρ
    · simp only [rep1, hex, ↓reduceDIte] at hp₁ hp₂
      by_cases h1 : c₁ = hex.choose
      · have h2 : c₂ ≠ hex.choose := fun h ↦ hne_c (h1.trans h.symm)
        simp only [h1, ↓reduceIte, Finset.mem_insert] at hp₁
        simp only [h2, ↓reduceIte] at hp₂
        rcases hp₁ with rfl | hp₁'
        · exact hp_not_all (DecisionSketch.mem_allPoints.2
            (Or.inl (DecisionSketch.mem_pIn.2 ⟨c₂, hc₂, hp₂⟩)))
        · rw [← h1] at hp₁'
          exact Finset.disjoint_left.1 (hinv.inv3_disjoint hc₁ hc₂ hne_c) hp₁' hp₂
      · by_cases h2 : c₂ = hex.choose
        · simp only [h1, ↓reduceIte] at hp₁
          simp only [h2, ↓reduceIte, Finset.mem_insert] at hp₂
          rcases hp₂ with rfl | hp₂'
          · exact hp_not_all (DecisionSketch.mem_allPoints.2
              (Or.inl (DecisionSketch.mem_pIn.2 ⟨c₁, hc₁, hp₁⟩)))
          · rw [← h2] at hp₂'
            exact Finset.disjoint_left.1 (hinv.inv3_disjoint hc₁ hc₂ hne_c) hp₁ hp₂'
        · simp only [h1, h2, ↓reduceIte] at hp₁ hp₂
          exact Finset.disjoint_left.1 (hinv.inv3_disjoint hc₁ hc₂ hne_c) hp₁ hp₂
    · simp only [rep1, hex, ↓reduceDIte] at hp₁ hp₂
      exact Finset.disjoint_left.1 (hinv.inv3_disjoint hc₁ hc₂ hne_c) hp₁ hp₂
  have hreused_sub : reused ⊆ sk.centers := Finset.filter_subset _ _
  have h4b := insertIntoMiniBalls_spec ε ρ hερ_pos.le Z_in.toList (Finset.nodup_toList Z_in)
    reused rep4a
    (hinv.inv2_spread.mono (Finset.coe_subset.2 hreused_sub))
    (fun c hc p hp ↦ by
      simp only [rep4a, hc, ↓reduceIte, Finset.mem_inter] at hp
      exact hrep1_dist c (hreused_sub hc) p hp.1)
    (fun c hc ↦ by simp [rep4a, hc])
    (fun c₁ hc₁ c₂ hc₂ hne_c ↦ by
      simp only [rep4a, Finset.mem_coe.1 hc₁, Finset.mem_coe.1 hc₂, ↓reduceIte]
      exact (hrep1_disj (hreused_sub hc₁) (hreused_sub hc₂) hne_c).mono
        Finset.inter_subset_left Finset.inter_subset_left)
    (fun q hq c hc hmem ↦ by
      have hqZ : q ∈ Z := (Finset.mem_filter.1 (Finset.mem_toList.1 hq)).1
      exact (Finset.mem_sdiff.1 hqZ).2 (Finset.mem_biUnion.2 ⟨c, hc, hmem⟩))
  obtain ⟨h4b_sub, h4b_src, h4b_spread, h4b_mono, h4b_dist, h4b_out, h4b_disj, h4b_union⟩ := h4b
  have h4b_mem_Qi : ∀ c ∈ centers', st4b.2 c ⊆ QiStar := by
    intro c hc p hp
    rcases (h4b_union p).1 ⟨c, hc, hp⟩ with ⟨c', hc', hp'⟩ | hpZin
    · simp only [rep4a, hc', ↓reduceIte, Finset.mem_inter] at hp'
      exact hp'.2
    · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hpZin)).1).1
  have htau_ge : sk.tau ≤ tau' := by
    simp only [tau']
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hdiscard_le_tau : ∀ q ∈ Q, q ∉ QiStar → expTime W q ≤ tau' := by
    intro q hqQ hq_not
    have hqL : q ∈ L := mem_sortDesc.2 hqQ
    obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hqL
    have hiq_ge : iStar ≤ iq := by
      by_contra hlt
      push Not at hlt
      have : q ∈ L.take iStar := by
        rw [← hiq_eq]
        have hlt' : iq < (L.take iStar).length := by
          rw [List.length_take]
          exact Nat.lt_min.2 ⟨hlt, hiq_lt⟩
        have hget : (L.take iStar)[iq]'hlt' = L[iq]'hiq_lt := List.getElem_take
        rw [← hget]
        exact List.getElem_mem hlt'
      exact hq_not (List.mem_toFinset.2 this)
    have hiStar_lt : iStar < L.length := lt_of_le_of_lt hiq_ge hiq_lt
    have hq_arr_le : q.arrTime ≤ L[iStar].arrTime := by
      rw [← hiq_eq]
      rcases eq_or_lt_of_le hiq_ge with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.1 hL_gt iStar iq hiStar_lt hiq_lt hlt).le
    have hexp_le : expTime W q ≤ expTime W L[iStar] := expTime_le_expTime_iff.2 hq_arr_le
    simp only [tau', hiStar_lt, ↓reduceDIte]
    exact hexp_le.trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (Inv-1)
    intro t' ht' hlt
    by_cases hlt_old : t' < sk.tau
    · exact hinv.inv1 t' (ht_lt.le.trans ht') hlt_old
    · simp only [tau'] at hlt
      split_ifs at hlt with hi
      · have hlt_exp : t' < expTime W L[iStar] := by
          rcases max_choice sk.tau (expTime W L[iStar]) with hmax | hmax
          · rw [hmax] at hlt; exact absurd hlt hlt_old
          · rwa [hmax] at hlt
        have hnot_valid : iStar + 1 ∉ validIdx := fun hmem ↦
          Nat.not_succ_le_self iStar (Finset.le_max' validIdx (iStar + 1) hmem)
        have hdec_none : oracle.decide (L.take (iStar + 1)).toFinset = none := by
          have hmem_range : iStar + 1 ∈ Finset.range (L.length + 1) :=
            Finset.mem_range.2 (Nat.succ_lt_succ hi)
          have hnot_some : ¬ (oracle.decide (L.take (iStar + 1)).toFinset).isSome = true :=
            fun hs ↦ hnot_valid (Finset.mem_filter.2 ⟨hmem_range, hs⟩)
          cases h : oracle.decide (L.take (iStar + 1)).toFinset with
          | none => rfl
          | some _ => exact absurd (by simp [h]) hnot_some
        have hopt_gt : 2 * ρ < optRadius k z (L.take (iStar + 1)).toFinset :=
          oracle.complete _ hdec_none
        have hsub_t' : (L.take (iStar + 1)).toFinset ⊆ activePoints stream W t' := by
          intro q hq
          rw [List.mem_toFinset] at hq
          obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hq
          have hiq_le : iq ≤ iStar :=
            Nat.lt_succ_iff.1 (Nat.lt_min.1 (by rwa [List.length_take] at hiq_lt)).1
          have hiq_L : iq < L.length :=
            (Nat.lt_min.1 (by rwa [List.length_take] at hiq_lt)).2
          have hq_eq : L[iq]'hiq_L = q := by simpa [List.getElem_take] using hiq_eq
          have hqQ : q ∈ Q := mem_sortDesc.1 (hq_eq ▸ List.getElem_mem hiq_L)
          have hq_act : q ∈ activePoints stream W p_new.arrTime := hQ_sub_act hqQ
          have hq_arr_ge : L[iStar].arrTime ≤ q.arrTime := by
            rw [← hq_eq]
            rcases eq_or_lt_of_le hiq_le with rfl | hlt_i
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.1 hL_gt iq iStar hiq_L hi hlt_i).le
          refine mem_activePoints.2 ⟨hQ_sub_stream hqQ,
            (mem_activePoints.1 hq_act).2.1.trans ht', ?_⟩
          exact lt_of_lt_of_le hlt_exp (expTime_le_expTime_iff.2 hq_arr_ge)
        exact lt_of_lt_of_le hopt_gt (optRadius_mono_points (Or.inl hk) hsub_t')
      · exact absurd hlt hlt_old
  · -- (Inv-2a)
    intro c hc
    rcases h4b_src c hc with hc_reused | ⟨q, hq, rfl⟩
    · exact hinv.inv2_stream c (hreused_sub hc_reused)
    · have hqQ : q ∈ Q :=
        hQi_sub_Q (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hq)).1).1
      exact ⟨q, hQ_sub_stream hqQ, rfl⟩
  · -- (Inv-2b)
    exact h4b_spread
  · -- (Inv-3a)
    intro c hc p hp
    have hp4b : p ∈ st4b.2 c := keepNewest_subset (z + 1) _ hp
    exact ⟨hQi_sub_act (h4b_mem_Qi c hc hp4b), h4b_dist c hc p hp4b⟩
  · -- (Inv-3b)
    intro c hc
    change keepNewest (z + 1) (st4b.2 c) = ∅
    rw [show st4b.2 c = ∅ from h4b_out c hc, keepNewest_empty]
  · -- (Inv-3c)
    intro c₁ hc₁ c₂ hc₂ hne_c
    exact (h4b_disj hc₁ hc₂ hne_c).mono (keepNewest_subset _ _) (keepNewest_subset _ _)
  · -- (Inv-3d)
    intro c _
    rw [keepNewest_card]
    exact Nat.min_le_left _ _
  · -- (Inv-3e)
    intro p hp
    exact hQi_sub_act (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hp).1).1
  · -- (Inv-3f)
    rw [Finset.disjoint_left]
    intro p hpIn hpOut
    obtain ⟨c, hc, hpc⟩ := DecisionSketch.mem_pIn.1 hpIn
    have hp4b : p ∈ st4b.2 c := keepNewest_subset (z + 1) _ hpc
    have hpZ : p ∈ Z := (Finset.mem_sdiff.1 hpOut).1
    have hp_not_Zin : p ∉ Z_in := (Finset.mem_sdiff.1 hpOut).2
    rcases (h4b_union p).1 ⟨c, hc, hp4b⟩ with ⟨c', hc', hpc'⟩ | hpZin
    · exact (Finset.mem_sdiff.1 hpZ).2 (Finset.mem_biUnion.2 ⟨c', hc', hpc'⟩)
    · exact hp_not_Zin (Finset.mem_toList.1 hpZin)
  · -- (Inv-4)
    intro p hp hp_not
    by_cases hpQ : p ∈ Q
    · by_cases hpQi : p ∈ QiStar
      · have hp_in_4b : ∃ c ∈ centers', p ∈ st4b.2 c := by
          rw [h4b_union p]
          by_cases hp_reused : ∃ c ∈ reused, p ∈ rep4a c
          · exact Or.inl hp_reused
          · have hpZ : p ∈ Z := Finset.mem_sdiff.2 ⟨hpQi, fun hmem ↦ by
              obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.1 hmem
              exact hp_reused ⟨c, hc, hpc⟩⟩
            by_cases hpExp : inExp p.point
            · exact Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hpZ, hpExp⟩))
            · exfalso
              exact hp_not (DecisionSketch.mem_allPoints.2
                (Or.inr (Finset.mem_sdiff.2 ⟨hpZ, fun h ↦ hpExp (Finset.mem_filter.1 h).2⟩)))
        obtain ⟨c, hc, hp4b⟩ := hp_in_4b
        have hp_evicted : p ∉ rep' c := fun hmem ↦
          hp_not (DecisionSketch.mem_allPoints.2 (Or.inl (DecisionSketch.mem_pIn.2 ⟨c, hc, hmem⟩)))
        have hinj_c : ∀ a ∈ st4b.2 c, ∀ b ∈ st4b.2 c, a.arrTime = b.arrTime → a = b :=
          fun a ha b hb heq ↦ hQ_inj a (hQi_sub_Q (h4b_mem_Qi c hc ha))
            b (hQi_sub_Q (h4b_mem_Qi c hc hb)) heq
        obtain ⟨hfull, hnewer⟩ := keepNewest_evicted_lt hinj_c hp4b hp_evicted
        exact Or.inr ⟨c, hc, h4b_dist c hc p hp4b, hfull, hnewer⟩
      · exact Or.inl (hdiscard_le_tau p hpQ hpQi)
    · have hp_ne_new : p ≠ p_new := fun h ↦ hpQ (h ▸ Finset.mem_insert_self _ _)
      have hp_prev : p ∈ activePoints stream W t_prev :=
        ((hact_eq p).1 hp).resolve_right hp_ne_new
      have hp_not_old : p ∉ sk.allPoints := fun h ↦ hpQ (Finset.mem_insert_of_mem h)
      rcases hinv.inv4 p hp_prev hp_not_old with htau_old | ⟨b, hb, hpb, hfull, hnewer⟩
      · exact Or.inl (htau_old.trans htau_ge)
      · by_cases hsub_Qi : sk.rep b ⊆ QiStar
        · have hb_reused : b ∈ reused := by
            refine Finset.mem_filter.2 ⟨hb, ?_⟩
            by_contra hnot_exp
            obtain ⟨O, -, hOz, hOcov⟩ := coversWithOutliers_iff.1 hCstar_sol.covers
            have hex_q : ∃ q ∈ sk.rep b, q ∉ O := by
              by_contra hall
              push Not at hall
              have := (Finset.card_le_card hall).trans hOz
              omega
            obtain ⟨q, hqb, hqO⟩ := hex_q
            obtain ⟨c, hcC, hqc⟩ := hOcov q (hsub_Qi hqb) hqO
            have hqb_dist : dist q.point b ≤ ε * ρ := (hinv.inv3_mem b hb q hqb).2
            apply hnot_exp
            refine ⟨c, hcC, ?_⟩
            calc dist b c ≤ dist b q.point + dist q.point c := dist_triangle _ _ _
              _ = dist q.point b + dist q.point c := by rw [dist_comm b q.point]
              _ ≤ ε * ρ + 2 * c₀ * ρ := add_le_add hqb_dist hqc
              _ = 2 * c₀ * ρ + ε * ρ := by ring
          have hb_centers' : b ∈ centers' := h4b_sub hb_reused
          have hrep_sub_4b : sk.rep b ⊆ st4b.2 b := by
            intro q hqb
            refine h4b_mono b hb_reused ?_
            simp only [rep4a, hb_reused, ↓reduceIte, Finset.mem_inter]
            exact ⟨hrep_sub_rep1 b hb hqb, hsub_Qi hqb⟩
          have hinj_b : ∀ a ∈ st4b.2 b, ∀ a' ∈ st4b.2 b, a.arrTime = a'.arrTime → a = a' :=
            fun a ha a' ha' heq ↦ hQ_inj a (hQi_sub_Q (h4b_mem_Qi b hb_centers' ha))
              a' (hQi_sub_Q (h4b_mem_Qi b hb_centers' ha')) heq
          obtain ⟨hfull', hnewer'⟩ :=
            keepNewest_preserves_newer hinj_b hrep_sub_4b hfull hnewer
          exact Or.inr ⟨b, hb_centers', hpb, hfull', hnewer'⟩
        · rw [Finset.not_subset] at hsub_Qi
          obtain ⟨q, hqb, hq_not⟩ := hsub_Qi
          have hqQ : q ∈ Q :=
            Finset.mem_insert_of_mem (DecisionSketch.mem_allPoints.2
              (Or.inl (DecisionSketch.mem_pIn.2 ⟨b, hb, hqb⟩)))
          have hpq_lt : expTime W p < expTime W q := expTime_lt_expTime_iff.2 (hnewer q hqb)
          exact Or.inl (hpq_lt.le.trans (hdiscard_le_tau q hqQ hq_not))
  · -- (Inv-5a)
    have hall_inExp : ∀ x ∈ centers', inExp x := by
      intro x hx
      rcases h4b_src x hx with hx_reused | ⟨q, hq, rfl⟩
      · exact (Finset.mem_filter.1 hx_reused).2
      · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hq)).2
    let R : ℝ := (2 * c₀ + 1) * ρ
    have hR_nonneg : 0 ≤ R := by nlinarith
    have hδR : ε * ρ ≤ 2 * R := by nlinarith
    have hsub_union : centers' ⊆ Cstar.biUnion fun c ↦
        centers'.filter fun x ↦ dist x c ≤ R := by
      intro x hx
      obtain ⟨c, hcC, hxc⟩ := hall_inExp x hx
      refine Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_filter.2 ⟨hx, ?_⟩⟩
      nlinarith
    have hpiece : ∀ c ∈ Cstar,
        ((centers'.filter fun x ↦ dist x c ≤ R).card : ℝ) ≤ (4 * R / (ε * ρ)) ^ d := by
      intro c _
      refine hd.card_le_of_separated_subset_closedBall_of_le (x₀ := c) hR_nonneg hερ_pos hδR ?_ ?_
      · intro x hx
        exact Metric.mem_closedBall.2 (Finset.mem_filter.1 hx).2
      · exact h4b_spread.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hratio_eq : 4 * R / (ε * ρ) = 4 * (2 * c₀ + 1) / ε := by
      simp only [R]
      field_simp [hρ.ne', hε0.ne']
    have hcard_nat : centers'.card ≤
        ∑ c ∈ Cstar, (centers'.filter fun x ↦ dist x c ≤ R).card :=
      (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    calc (centers'.card : ℝ)
        ≤ (∑ c ∈ Cstar, (centers'.filter fun x ↦ dist x c ≤ R).card : ℕ) := by
            exact_mod_cast hcard_nat
      _ = ∑ c ∈ Cstar, ((centers'.filter fun x ↦ dist x c ≤ R).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _c ∈ Cstar, (4 * R / (ε * ρ)) ^ d := Finset.sum_le_sum hpiece
      _ = (Cstar.card : ℝ) * (4 * (2 * c₀ + 1) / ε) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul, hratio_eq]
      _ ≤ (k : ℝ) * (4 * (2 * c₀ + 1) / ε) ^ d := by
          have hCk : (Cstar.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hCstar_sol.card_le
          have hpow : 0 ≤ (4 * (2 * c₀ + 1) / ε) ^ d := by positivity
          exact mul_le_mul_of_nonneg_right hCk hpow
  · -- (Inv-5b)
    obtain ⟨O, -, hOz, hOcov⟩ := coversWithOutliers_iff.1 hCstar_sol.covers
    have hsub_O : pOut' ⊆ O := by
      intro q hq
      have hqZ : q ∈ Z := (Finset.mem_sdiff.1 hq).1
      have hqQi : q ∈ QiStar := (Finset.mem_sdiff.1 hqZ).1
      have hnot_exp : ¬ inExp q.point := fun h ↦
        (Finset.mem_sdiff.1 hq).2 (Finset.mem_filter.2 ⟨hqZ, h⟩)
      by_contra hqO
      obtain ⟨c, hcC, hqc⟩ := hOcov q hqQi hqO
      exact hnot_exp ⟨c, hcC, by linarith⟩
    exact (Finset.card_le_card hsub_O).trans hOz

/-! ### Full chronological stream execution (`runDecisionSketch`) -/

/-- A sliding-window stream event: either an arrival or a departure of a timed point. -/
inductive StreamEvent (X : Type*) where
  /-- Point `p` arrives at `p.arrTime`. -/
  | arrival (p : TimedPoint X)
  /-- Point `p` expires at `expTime W p`. -/
  | departure (p : TimedPoint X)

/-- Event timestamp of a `StreamEvent`. -/
@[expose] def StreamEvent.time {X : Type*} (W : ℝ) : StreamEvent X → ℝ
  | .arrival p => p.arrTime
  | .departure p => expTime W p

/-- Sort a finite set of stream events in increasing chronological order. -/
noncomputable def sortEventsAsc {X : Type*} (W : ℝ) (E : Finset (StreamEvent X)) :
    List (StreamEvent X) := by
  classical
  exact if hE : E.Nonempty then
    let hex := Finset.exists_min_image E (StreamEvent.time W) hE
    let e := hex.choose
    e :: sortEventsAsc W (E.erase e)
  else
    []
termination_by E.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hex.choose_spec.1

private theorem sortEventsAsc_spec {X : Type*} (W : ℝ) (E : Finset (StreamEvent X)) :
    (∀ e, e ∈ sortEventsAsc W E ↔ e ∈ E) ∧
      (sortEventsAsc W E).Nodup ∧
      (sortEventsAsc W E).Pairwise fun a b ↦ a.time W ≤ b.time W := by
  classical
  induction h : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rw [sortEventsAsc]
    split_ifs with hE
    · set hex := Finset.exists_min_image E (StreamEvent.time W) hE
      have hmem : hex.choose ∈ E := hex.choose_spec.1
      have hlt : (E.erase hex.choose).card < n := h ▸ Finset.card_erase_lt_of_mem hmem
      obtain ⟨hmem_rec, hnd_rec, hpw_rec⟩ := ih _ hlt (E.erase hex.choose) rfl
      refine ⟨?_, ?_, ?_⟩
      · intro e
        simp only [List.mem_cons, hmem_rec, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨-, heE⟩)
          · exact hmem
          · exact heE
        · intro heE
          by_cases heq : e = hex.choose
          · exact Or.inl heq
          · exact Or.inr ⟨heq, heE⟩
      · rw [List.nodup_cons]
        exact ⟨by rw [hmem_rec]; exact Finset.notMem_erase _ _, hnd_rec⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb ↦ hex.choose_spec.2 b (Finset.mem_erase.1 ((hmem_rec b).1 hb)).2, hpw_rec⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      exact ⟨by simp, List.nodup_nil, List.Pairwise.nil⟩

private theorem mem_sortEventsAsc {X : Type*} {W : ℝ} {E : Finset (StreamEvent X)}
    {e : StreamEvent X} : e ∈ sortEventsAsc W E ↔ e ∈ E :=
  (sortEventsAsc_spec W E).1 e

private theorem sortEventsAsc_nodup {X : Type*} (W : ℝ) (E : Finset (StreamEvent X)) :
    (sortEventsAsc W E).Nodup :=
  (sortEventsAsc_spec W E).2.1

private theorem sortEventsAsc_pairwise_le {X : Type*} (W : ℝ) (E : Finset (StreamEvent X)) :
    (sortEventsAsc W E).Pairwise fun a b ↦ a.time W ≤ b.time W :=
  (sortEventsAsc_spec W E).2.2

/-- All arrival and departure events of `stream` with timestamp at most `t`. -/
noncomputable def eventsUpTo {X : Type*} (stream : Finset (TimedPoint X)) (W t : ℝ) :
    Finset (StreamEvent X) := by
  classical
  let arrs : Finset (StreamEvent X) :=
    (stream.filter fun p ↦ p.arrTime ≤ t).image StreamEvent.arrival
  let deps : Finset (StreamEvent X) :=
    (stream.filter fun p ↦ expTime W p ≤ t).image StreamEvent.departure
  exact arrs ∪ deps

/-- Execute a single stream event on a `DecisionSketch`. -/
noncomputable def processEvent {X : Type*} [PseudoMetricSpace X] {k z : ℕ} {ρ c₀ : ℝ}
    (oracle : StrictDecisionOracle X k z ρ c₀) (W ε : ℝ)
    (sk : DecisionSketch X) : StreamEvent X → DecisionSketch X
  | .arrival p => handleArrival oracle W ε sk p
  | .departure p => handleDeparture sk p

/-- Run the decision sketch chronologically on `stream` up to query time `t`. -/
noncomputable def runDecisionSketch {X : Type*} [PseudoMetricSpace X] {k z : ℕ} {ρ c₀ : ℝ}
    (oracle : StrictDecisionOracle X k z ρ c₀) (stream : Finset (TimedPoint X))
    (W ε t : ℝ) : DecisionSketch X := by
  classical
  let t₀ : ℝ :=
    if h : stream.Nonempty then
      min t ((Finset.exists_min_image stream TimedPoint.arrTime h).choose.arrTime - 1)
    else
      t - 1
  exact (sortEventsAsc W (eventsUpTo stream W t)).foldl (processEvent oracle W ε)
    (emptyDecisionSketch t₀)

private theorem validStream_event_time_inj {X : Type*} {stream : Finset (TimedPoint X)} {W t : ℝ}
    (hvalid : ValidStream stream W) {e₁ e₂ : StreamEvent X}
    (h₁ : e₁ ∈ eventsUpTo stream W t) (h₂ : e₂ ∈ eventsUpTo stream W t)
    (heq : e₁.time W = e₂.time W) : e₁ = e₂ := by
  classical
  have hmem : ∀ e ∈ eventsUpTo stream W t, match e with
      | .arrival p => p ∈ stream
      | .departure p => p ∈ stream := by
    intro e he
    simp only [eventsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
    rcases he with ⟨p, ⟨hp, -⟩, rfl⟩ | ⟨p, ⟨hp, -⟩, rfl⟩ <;> exact hp
  have hm₁ := hmem e₁ h₁
  have hm₂ := hmem e₂ h₂
  cases e₁ with
  | arrival p₁ =>
    cases e₂ with
    | arrival p₂ => exact congrArg StreamEvent.arrival (hvalid.arrTime_inj p₁ hm₁ p₂ hm₂ heq)
    | departure p₂ => exact absurd heq (hvalid.arrTime_ne_expTime p₁ hm₁ p₂ hm₂)
  | departure p₁ =>
    cases e₂ with
    | arrival p₂ => exact absurd heq.symm (hvalid.arrTime_ne_expTime p₂ hm₂ p₁ hm₁)
    | departure p₂ => exact congrArg StreamEvent.departure (hvalid.expTime_inj hm₁ hm₂ heq)

/-- **Full-stream invariant theorem**: running `runDecisionSketch` chronologically on any valid
stream in a doubling space restores `(Inv-1)`–`(Inv-5)` at every query time `t`. -/
theorem runDecisionSketch_invariants {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W) (hk : 0 < k)
    (hρ : 0 < ρ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (oracle : StrictDecisionOracle X k z ρ c₀) :
    SketchInvariants stream W d ρ ε c₀ k z t (runDecisionSketch oracle stream W ε t) := by
  classical
  let t₀ : ℝ :=
    if h : stream.Nonempty then
      min t ((Finset.exists_min_image stream TimedPoint.arrTime h).choose.arrTime - 1)
    else
      t - 1
  have ht₀_lt : ∀ p ∈ stream, t₀ < p.arrTime := by
    intro p hp
    have hne : stream.Nonempty := ⟨p, hp⟩
    simp only [t₀, hne, ↓reduceDIte]
    have hmin := (Finset.exists_min_image stream TimedPoint.arrTime hne).choose_spec.2 p hp
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ht₀_le_t : t₀ ≤ t := by
    by_cases hne : stream.Nonempty
    · simp only [t₀, hne, ↓reduceDIte]
      exact min_le_left _ _
    · simp only [t₀, hne, ↓reduceDIte]
      linarith
  have hempty : activePoints stream W t₀ = ∅ := by
    ext p
    simp only [mem_activePoints, Finset.notMem_empty, iff_false, not_and]
    intro hp hle
    exact absurd (lt_of_lt_of_le (ht₀_lt p hp) hle) (lt_irrefl _)
  have hinit : SketchInvariants stream W d ρ ε c₀ k z t₀ (emptyDecisionSketch t₀) :=
    SketchInvariants.of_empty hempty hε0 (le_trans zero_le_one oracle.c₀_ge_one)
  let E := eventsUpTo stream W t
  let L := sortEventsAsc W E
  have hL_lt : L.Pairwise fun a b ↦ a.time W < b.time W :=
    ((sortEventsAsc_pairwise_le W E).and (sortEventsAsc_nodup W E)).imp_of_mem
      fun {a b} ha hb ⟨hle, hne⟩ ↦
        lt_of_le_of_ne hle fun heq ↦
          hne (validStream_event_time_inj hvalid (mem_sortEventsAsc.1 ha)
            (mem_sortEventsAsc.1 hb) heq)
  have hno_event : ∀ (a b : ℝ), a ≤ b →
      (∀ p ∈ stream, ¬ (a < p.arrTime ∧ p.arrTime ≤ b)) →
      (∀ p ∈ stream, ¬ (a < expTime W p ∧ expTime W p ≤ b)) →
      activePoints stream W a = activePoints stream W b := by
    intro a b hab hno_arr hno_dep
    ext p
    simp only [mem_activePoints]
    constructor
    · rintro ⟨hp, ha_arr, ha_exp⟩
      refine ⟨hp, ha_arr.trans hab, ?_⟩
      by_contra hle
      push Not at hle
      exact hno_dep p hp ⟨ha_exp, hle⟩
    · rintro ⟨hp, hb_arr, hb_exp⟩
      refine ⟨hp, ?_, lt_of_le_of_lt hab hb_exp⟩
      by_contra hgt
      push Not at hgt
      exact hno_arr p hp ⟨hgt, hb_arr⟩
  have hfold : ∀ (xs : List (StreamEvent X)) (t_cur : ℝ) (sk : DecisionSketch X),
      t_cur ≤ t →
      (∀ e ∈ xs, e ∈ E ∧ t_cur < e.time W ∧ e.time W ≤ t) →
      (∀ e ∈ E, t_cur < e.time W → e ∈ xs) →
      (xs.Pairwise fun a b ↦ a.time W < b.time W) →
      SketchInvariants stream W d ρ ε c₀ k z t_cur sk →
      SketchInvariants stream W d ρ ε c₀ k z t (xs.foldl (processEvent oracle W ε) sk) := by
    intro xs
    induction xs with
    | nil =>
      intro t_cur sk hle _ hcov _ hinv_cur
      refine hinv_cur.const_window hle (hno_event t_cur t hle ?_ ?_)
      · intro p hp ⟨h1, h2⟩
        have he : StreamEvent.arrival p ∈ E :=
          Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, h2⟩, rfl⟩)
        exact absurd (hcov _ he h1) List.not_mem_nil
      · intro p hp ⟨h1, h2⟩
        have he : StreamEvent.departure p ∈ E :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, h2⟩, rfl⟩)
        exact absurd (hcov _ he h1) List.not_mem_nil
    | cons e rest ih =>
      intro t_cur sk _ hall hcov hpair hinv_cur
      rw [List.pairwise_cons] at hpair
      have he_info := hall e List.mem_cons_self
      have he_gt : t_cur < e.time W := he_info.2.1
      have he_le : e.time W ≤ t := he_info.2.2
      have hnone_between : ∀ e' ∈ E, t_cur < e'.time W → e.time W ≤ e'.time W := by
        intro e' he' hgt'
        rcases List.mem_cons.1 (hcov e' he' hgt') with rfl | he'_rest
        · exact le_rfl
        · exact (hpair.1 e' he'_rest).le
      have hstep_inv : SketchInvariants stream W d ρ ε c₀ k z (e.time W)
          (processEvent oracle W ε sk e) := by
        cases e with
        | arrival p =>
          have hp_mem : p ∈ stream := by
            have heE := he_info.1
            simp only [E, eventsUpTo, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter] at heE
            rcases heE with ⟨q, ⟨hq, -⟩, hqeq⟩ | ⟨q, -, hqeq⟩
            · injection hqeq with hqp; exact hqp ▸ hq
            · cases hqeq
          refine handleArrival_invariants hd hvalid hk hρ hε0 hε1 he_gt ?_ oracle hinv_cur
          intro q
          simp only [mem_activePoints]
          constructor
          · rintro ⟨hq, hq_arr, hq_exp⟩
            by_cases hqp : q = p
            · exact Or.inr hqp
            · left
              refine ⟨hq, ?_, lt_of_lt_of_le he_gt hq_exp.le⟩
              by_contra hgt
              push Not at hgt
              have hqE : StreamEvent.arrival q ∈ E := Finset.mem_union_left _
                (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hq_arr.trans he_le⟩, rfl⟩)
              have hge := hnone_between _ hqE hgt
              exact hqp (hvalid.arrTime_inj q hq p hp_mem (le_antisymm hq_arr hge))
          · rintro (⟨hq, hq_arr, hq_exp⟩ | rfl)
            · refine ⟨hq, hq_arr.trans he_gt.le, ?_⟩
              by_contra hle_exp
              push Not at hle_exp
              have hqE : StreamEvent.departure q ∈ E := Finset.mem_union_right _
                (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hle_exp.trans he_le⟩, rfl⟩)
              have hge := hnone_between _ hqE hq_exp
              exact hvalid.arrTime_ne_expTime p hp_mem q hq (le_antisymm hge hle_exp)
            · exact ⟨hp_mem, le_rfl, by linarith [hvalid.window_pos, expTime_sub_arrTime W q]⟩
        | departure p =>
          have hp_mem : p ∈ stream := by
            have heE := he_info.1
            simp only [E, eventsUpTo, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter] at heE
            rcases heE with ⟨q, -, hqeq⟩ | ⟨q, ⟨hq, -⟩, hqeq⟩
            · cases hqeq
            · injection hqeq with hqp; exact hqp ▸ hq
          refine handleDeparture_invariants he_gt ?_ hinv_cur
          intro q
          simp only [mem_activePoints]
          constructor
          · rintro ⟨hq, hq_arr, hq_exp⟩
            have hqp : q ≠ p := fun h ↦ lt_irrefl _ (h ▸ hq_exp)
            refine ⟨⟨hq, ?_, lt_trans he_gt hq_exp⟩, hqp⟩
            by_contra hgt
            push Not at hgt
            have hqE : StreamEvent.arrival q ∈ E := Finset.mem_union_left _
              (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hq_arr.trans he_le⟩, rfl⟩)
            have hge := hnone_between _ hqE hgt
            exact hvalid.arrTime_ne_expTime q hq p hp_mem (le_antisymm hq_arr hge)
          · rintro ⟨⟨hq, hq_arr, hq_exp⟩, hqp⟩
            refine ⟨hq, hq_arr.trans he_gt.le, ?_⟩
            by_contra hle_exp
            push Not at hle_exp
            have hqE : StreamEvent.departure q ∈ E := Finset.mem_union_right _
              (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hle_exp.trans he_le⟩, rfl⟩)
            have hge := hnone_between _ hqE hq_exp
            exact hqp (hvalid.expTime_inj hq hp_mem (le_antisymm hle_exp hge))
      refine ih (e.time W) (processEvent oracle W ε sk e) he_le ?_ ?_ hpair.2 hstep_inv
      · intro e' he'
        exact ⟨(hall e' (List.mem_cons_of_mem _ he')).1, hpair.1 e' he',
          (hall e' (List.mem_cons_of_mem _ he')).2.2⟩
      · intro e' he' hgt'
        rcases List.mem_cons.1 (hcov e' he' (he_gt.trans hgt')) with rfl | he'_rest
        · exact absurd hgt' (lt_irrefl _)
        · exact he'_rest
  change SketchInvariants stream W d ρ ε c₀ k z t
    (L.foldl (processEvent oracle W ε) (emptyDecisionSketch t₀))
  refine hfold L t₀ (emptyDecisionSketch t₀) ht₀_le_t ?_ ?_ hL_lt hinit
  · intro e he
    have heE : e ∈ E := mem_sortEventsAsc.1 he
    simp only [E, eventsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at heE
    rcases heE with ⟨p, ⟨hp, hle⟩, rfl⟩ | ⟨p, ⟨hp, hle⟩, rfl⟩
    · exact ⟨mem_sortEventsAsc.1 he, ht₀_lt p hp, hle⟩
    · refine ⟨mem_sortEventsAsc.1 he, ?_, hle⟩
      have := ht₀_lt p hp
      unfold StreamEvent.time
      linarith [hvalid.window_pos, expTime_sub_arrTime W p]
  · intro e he _
    exact mem_sortEventsAsc.2 he

end Papers.arxiv_2109_11853
