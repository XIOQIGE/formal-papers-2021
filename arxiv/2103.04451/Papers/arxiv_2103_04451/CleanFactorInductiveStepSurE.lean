module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.CleanFactorBaseStep
public import Papers.arxiv_2103_04451.CleanFactorInductiveStepN

/-!
# Clean-Factor Bijection Induction: Inductive Step for `H_sur`, `H_E`, and Full Induction

Proves the inductive steps `cleanHSur_step` and `cleanHE_step` (`4 ≤ k`) of Theorem 1
and combines the `k = 2, 3` base cases with the `k ≥ 4` inductive steps via
strong induction in `cleanFactor_invariants`.

## Main declarations

- `cleanHSur_step`: surjectivity recursion step `H_sur(k)` for `4 ≤ k`.
- `cleanHE_step`: level-`(k - 2)` neighbourhood equivalence step `H_E(k)` for `4 ≤ k`.
- `cleanFactor_invariants`: strong induction establishing `CleanHN`, `CleanHTar`, `CleanHInj`,
  `CleanHSur`, and `CleanHE` for all `2 ≤ k`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Theorem 1 (lines 683–728): recursion step for `H_sur(k)` and `H_E(k)`
    (`k ≥ 4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section ChainHelpers

private noncomputable def charChainOfVertex {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) {k : ℕ} (n : ℕ) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    Fin (n - 1) → Finset (PartZero H) :=
  fun i ↦ cleanCharO H P hP x (i.1 + 1)

private lemma strictMono_charChainOfVertex {W₀ : Type u} [Fintype W₀]
    {H : OrderedPartiteGraph W₀ 2} {k n m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hnm : n ≤ m)
    (hHTar : CleanHTar H m) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨m, by omega⟩) :
    StrictMono (charChainOfVertex H n hP x) := by
  intro i j hij
  exact (cleanHTar_mem_part H hm hmk hHTar hP hx).2 (i.1 + 1) (j.1 + 1) (by omega)
    (by omega) (by omega)

private lemma mem_charChainOfVertex {W₀ : Type u} [Fintype W₀]
    {H : OrderedPartiteGraph W₀ 2} {k n m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hnm : n ≤ m)
    (hHTar : CleanHTar H m) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨m, by omega⟩) (i : Fin (n - 1)) :
    charChainOfVertex H n hP x i ∈ nonSimpleFamilyInters (baseFamily H) :=
  (cleanHTar_mem_part H hm hmk hHTar hP hx).1 (i.1 + 1) (by omega) (by omega)

private lemma levelNbr_ne_of_prefix_ne {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) {m : ℕ} (hm : 3 ≤ m)
    (hHNPrev : CleanHN H m) (hHTarPrev : CleanHTar H m)
    (hHSurPred3 : 4 ≤ m → CleanHSur H (m - 2))
    {P' : PartiteGraphAt (m + 1)} (hP' : factorSeries cleanFactorCandidates H m = some P')
    (O : Fin m → Finset (PartZero H)) {y₁ z : P'.Vertex}
    (hy₁part : y₁ ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩)
    (hzpart : z ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩)
    (hy₁_pref : ∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
      cleanCharO H P' hP' y₁ q = O ⟨q - 1, by have := hqm; omega⟩)
    (hz_not_pref : ¬ ∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
      cleanCharO H P' hP' z q = O ⟨q - 1, by have := hqm; omega⟩) :
    (m = 3 → P'.graph.levelNbr ⟨0, by omega⟩ y₁ ≠ P'.graph.levelNbr ⟨0, by omega⟩ z) ∧
    (4 ≤ m → P'.graph.levelNbr ⟨m - 2, by omega⟩ y₁ ≠
      P'.graph.levelNbr ⟨m - 2, by omega⟩ z) := by
  push Not at hz_not_pref
  obtain ⟨q, hq1, hqm, hqne⟩ := hz_not_pref
  refine ⟨?_, ?_⟩
  · rintro rfl hpeq
    obtain rfl : q = 1 := by omega
    have h0 : cleanCharO H P' hP' z 1 = cleanCharO H P' hP' y₁ 1 := by
      simpa using
        (cleanCharO_eq_of_levelNbr_eq H hP' (p := 0) (by omega) (by omega) hpeq).symm
    exact hqne (h0.trans (hy₁_pref 1 le_rfl le_rfl))
  · intro hm4 hpeq
    have hHSur_m2 : CleanHSur H (m - 2) := hHSurPred3 hm4
    have hWeq : cleanWSet H P' hP' y₁ (m - 2) = cleanWSet H P' hP' z (m - 2) := by
      rw [← cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hy₁part (by omega)
          (by omega),
        ← cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hzpart (by omega)
          (by omega)]
      exact hpeq
    rcases Nat.lt_trichotomy q (m - 3) with hqlt | rfl | hqgt
    · obtain ⟨t₁, ht₁part, ht₁char⟩ :=
        cleanHSur_mem_part H (by omega : 2 ≤ m - 2) (by omega) hHSur_m2 hP'
          (charChainOfVertex H (m - 2) hP' z)
          (strictMono_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev
            hP' hzpart)
          (mem_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev hP' hzpart)
      have ht₁z : t₁ ∈ cleanWSet H P' hP' z (m - 2) := by
        rw [mem_cleanWSet_iff_of_lt (by omega)]
        refine ⟨ht₁part, fun r hr1 hr2 ↦ ?_, ?_, ?_⟩
        · have hr := ht₁char ⟨r - 1, by omega⟩
          simp only [charChainOfVertex, show r - 1 + 1 = r by omega] at hr
          exact hr
        · have hr := ht₁char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr
          rw [hr]
        · have hr := ht₁char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr
          rw [hr]
          exact ((cleanHTar_mem_part H (by omega : 2 ≤ m) le_rfl hHTarPrev hP' hzpart).2
            (m - 2 - 1) (m - 2) (by omega) (by omega) (by omega)).subset
      have ht₁y : t₁ ∈ cleanWSet H P' hP' y₁ (m - 2) := by rw [hWeq]; exact ht₁z
      rw [mem_cleanWSet_iff_of_lt (by omega)] at ht₁y
      have hq_t := ht₁char ⟨q - 1, by omega⟩
      simp only [charChainOfVertex, show q - 1 + 1 = q by omega] at hq_t
      exact hqne (hq_t.symm.trans ((ht₁y.2.1 q hq1 (by omega)).trans
        (hy₁_pref q hq1 (by omega))))
    · obtain ⟨t₁, ht₁part, ht₁char⟩ :=
        cleanHSur_mem_part H (by omega : 2 ≤ m - 2) (by omega) hHSur_m2 hP'
          (charChainOfVertex H (m - 2) hP' z)
          (strictMono_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev
            hP' hzpart)
          (mem_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev hP' hzpart)
      have ht₁z : t₁ ∈ cleanWSet H P' hP' z (m - 2) := by
        rw [mem_cleanWSet_iff_of_lt (by omega)]
        refine ⟨ht₁part, fun r hr1 hr2 ↦ ?_, ?_, ?_⟩
        · have hr := ht₁char ⟨r - 1, by omega⟩
          simp only [charChainOfVertex, show r - 1 + 1 = r by omega] at hr; exact hr
        · have hr := ht₁char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr; rw [hr]
        · have hr := ht₁char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr; rw [hr]
          exact ((cleanHTar_mem_part H (by omega : 2 ≤ m) le_rfl hHTarPrev hP' hzpart).2
            (m - 2 - 1) (m - 2) (by omega) (by omega) (by omega)).subset
      have ht₁y : t₁ ∈ cleanWSet H P' hP' y₁ (m - 2) := by rw [hWeq]; exact ht₁z
      rw [mem_cleanWSet_iff_of_lt (by omega)] at ht₁y
      have hq_t := ht₁char ⟨m - 4, by omega⟩
      simp only [charChainOfVertex, show m - 4 + 1 = m - 3 by omega] at hq_t
      have hsub_yz : cleanCharO H P' hP' y₁ (m - 3) ⊆ cleanCharO H P' hP' z (m - 3) := by
        rw [← hq_t, show m - 3 = m - 2 - 1 by omega]; exact ht₁y.2.2.1
      obtain ⟨t₂, ht₂part, ht₂char⟩ :=
        cleanHSur_mem_part H (by omega : 2 ≤ m - 2) (by omega) hHSur_m2 hP'
          (charChainOfVertex H (m - 2) hP' y₁)
          (strictMono_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev
            hP' hy₁part)
          (mem_charChainOfVertex (by omega : 2 ≤ m) le_rfl (by omega) hHTarPrev hP' hy₁part)
      have ht₂y : t₂ ∈ cleanWSet H P' hP' y₁ (m - 2) := by
        rw [mem_cleanWSet_iff_of_lt (by omega)]
        refine ⟨ht₂part, fun r hr1 hr2 ↦ ?_, ?_, ?_⟩
        · have hr := ht₂char ⟨r - 1, by omega⟩
          simp only [charChainOfVertex, show r - 1 + 1 = r by omega] at hr; exact hr
        · have hr := ht₂char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr; rw [hr]
        · have hr := ht₂char ⟨m - 4, by omega⟩
          simp only [charChainOfVertex, show m - 4 + 1 = m - 2 - 1 by omega] at hr; rw [hr]
          exact ((cleanHTar_mem_part H (by omega : 2 ≤ m) le_rfl hHTarPrev hP' hy₁part).2
            (m - 2 - 1) (m - 2) (by omega) (by omega) (by omega)).subset
      have ht₂z : t₂ ∈ cleanWSet H P' hP' z (m - 2) := by rw [← hWeq]; exact ht₂y
      rw [mem_cleanWSet_iff_of_lt (by omega)] at ht₂z
      have hq_t₂ := ht₂char ⟨m - 4, by omega⟩
      simp only [charChainOfVertex, show m - 4 + 1 = m - 3 by omega] at hq_t₂
      have hsub_zy : cleanCharO H P' hP' z (m - 3) ⊆ cleanCharO H P' hP' y₁ (m - 3) := by
        rw [← hq_t₂, show m - 3 = m - 2 - 1 by omega]; exact ht₂z.2.2.1
      exact hqne ((Finset.Subset.antisymm hsub_zy hsub_yz).trans
        (hy₁_pref (m - 3) (by omega) (by omega)))
    · obtain rfl : q = m - 2 := by omega
      have hqne' : cleanCharO H P' hP' z (m - 2) ≠ cleanCharO H P' hP' y₁ (m - 2) := by
        rw [hy₁_pref (m - 2) (by omega) le_rfl]; exact hqne
      have hnot_both :
          (¬ cleanCharO H P' hP' z (m - 2) ⊆ cleanCharO H P' hP' y₁ (m - 2)) ∨
          (¬ cleanCharO H P' hP' y₁ (m - 2) ⊆ cleanCharO H P' hP' z (m - 2)) := by
        by_cases h1 : cleanCharO H P' hP' z (m - 2) ⊆ cleanCharO H P' hP' y₁ (m - 2)
        · exact Or.inr fun h2 ↦ hqne' (Finset.Subset.antisymm h1 h2)
        · exact Or.inl h1
      have check_not_sub : ∀ {a b : P'.Vertex},
          a ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ →
          b ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ →
          cleanWSet H P' hP' b (m - 2) = cleanWSet H P' hP' a (m - 2) →
          ¬ cleanCharO H P' hP' a (m - 2) ⊆ cleanCharO H P' hP' b (m - 2) → False := by
        intro a b ha_p hb_p hWab hnot
        let C : Fin (m - 2 - 1) → Finset (PartZero H) := fun i ↦
          if h : i.1 < m - 4 then cleanCharO H P' hP' a (i.1 + 1)
          else cleanCharO H P' hP' a (m - 2)
        have hTar := cleanHTar_mem_part H (by omega : 2 ≤ m) le_rfl hHTarPrev hP' ha_p
        have hC_mono : StrictMono C := by
          intro i j hij
          have hi : i.1 < m - 4 := by omega
          by_cases hj : j.1 < m - 4
          · simp only [C, hi, hj, ↓reduceDIte]
            exact hTar.2 (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega)
          · simp only [C, hi, hj, ↓reduceDIte]
            exact hTar.2 (i.1 + 1) (m - 2) (by omega) (by omega) (by omega)
        have hC_mem : ∀ i, C i ∈ nonSimpleFamilyInters (baseFamily H) := fun i ↦ by
          by_cases hi : i.1 < m - 4
          · simp only [C, hi, ↓reduceDIte]
            exact hTar.1 (i.1 + 1) (by omega) (by omega)
          · simp only [C, hi, ↓reduceDIte]
            exact hTar.1 (m - 2) (by omega) (by omega)
        obtain ⟨t, htpart, htchar⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m - 2) (by omega)
          hHSur_m2 hP' C hC_mono hC_mem
        have ht_last : cleanCharO H P' hP' t (m - 2 - 1) = cleanCharO H P' hP' a (m - 2) := by
          have hi := htchar ⟨m - 4, by omega⟩
          simp only [C, show ¬ (m - 4 < m - 4) by omega, ↓reduceDIte] at hi
          rwa [show m - 4 + 1 = m - 2 - 1 by omega] at hi
        have hta : t ∈ cleanWSet H P' hP' a (m - 2) := by
          rw [mem_cleanWSet_iff_of_lt (by omega)]
          refine ⟨htpart, fun r hr1 hr2 ↦ ?_, ?_, ?_⟩
          · have hi := htchar ⟨r - 1, by omega⟩
            simp only [C, show r - 1 < m - 4 by omega, ↓reduceDIte,
              show r - 1 + 1 = r by omega] at hi
            exact hi
          · rw [ht_last]
            exact (hTar.2 (m - 2 - 1) (m - 2) (by omega) (by omega) (by omega)).subset
          · rw [ht_last]
        have htb : t ∈ cleanWSet H P' hP' b (m - 2) := by rw [hWab]; exact hta
        rw [mem_cleanWSet_iff_of_lt (by omega)] at htb
        have htb2 := htb.2.2.2
        rw [ht_last] at htb2
        exact hnot htb2
      rcases hnot_both with h1 | h2
      · exact check_not_sub hzpart hy₁part hWeq h1
      · exact check_not_sub hy₁part hzpart hWeq.symm h2

end ChainHelpers

private theorem factorSeries_succ_of_nonempty
    {cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)}
    {W₀ : Type u} [Fintype W₀] {H : OrderedPartiteGraph W₀ 2}
    {m : ℕ} (hm : 1 ≤ m) {P : PartiteGraphAt (m + 1)}
    (h : factorSeries cand H m = some P)
    (hne : (maximalCandidates (cand P.graph)).Nonempty)
    [Fintype (P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) })] :
    factorSeries cand H (m + 1) =
      some ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) },
        factorise P.graph (cand P.graph) hne⟩ := by
  cases m with
  | zero => omega
  | succ n => exact factorSeries_succ_succ_of_nonempty h hne

section InductiveSurAndE

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Inductive step for `H_sur(k)` (`4 ≤ k`). -/
theorem cleanHSur_step {k : ℕ} (hk : 4 ≤ k) (hHN : CleanHN H k) (hHTar : CleanHTar H k)
    (hHNPrev : CleanHN H (k - 1)) (hHTarPrev : CleanHTar H (k - 1))
    (hHSurPrev : CleanHSur H (k - 1)) (hHSurPred : CleanHSur H (k - 2))
    (hHSurPred3 : 5 ≤ k → CleanHSur H (k - 3)) :
    CleanHSur H k := by
  rw [cleanHSur_iff]
  intro O hOmono hOmem
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  let O_pref : Fin (m - 1) → Finset (PartZero H) := fun i ↦ O ⟨i.1, by omega⟩
  have hO_pref_mono : StrictMono O_pref := fun i j hij ↦ hOmono hij
  have hO_pref_mem : ∀ i, O_pref i ∈ nonSimpleFamilyInters (baseFamily H) := fun i ↦ hOmem _
  obtain ⟨P', hP', _, _, _⟩ := (cleanHSur_iff H m).mp hHSurPrev O_pref hO_pref_mono hO_pref_mem
  have : DecidableEq P'.Vertex := Classical.decEq _
  let Y : Finset P'.Vertex := by
    classical
    exact Finset.univ.filter fun y ↦
      y ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ ∧
      (∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
        cleanCharO H P' hP' y q = O ⟨q - 1, by have := hqm; omega⟩) ∧
      O ⟨m - 2, by omega⟩ ⊆ cleanCharO H P' hP' y (m - 1) ∧
      cleanCharO H P' hP' y (m - 1) ⊆ O ⟨m - 1, by omega⟩
  have mem_Y_iff : ∀ y : P'.Vertex, y ∈ Y ↔
      y ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ ∧
      (∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
        cleanCharO H P' hP' y q = O ⟨q - 1, by have := hqm; omega⟩) ∧
      O ⟨m - 2, by omega⟩ ⊆ cleanCharO H P' hP' y (m - 1) ∧
      cleanCharO H P' hP' y (m - 1) ⊆ O ⟨m - 1, by omega⟩ := fun y ↦ by simp [Y]
  have exists_y_of_mid : ∀ Q : Finset (PartZero H),
      Q ∈ nonSimpleFamilyInters (baseFamily H) →
      O ⟨m - 2, by omega⟩ ⊆ Q → Q ⊆ O ⟨m - 1, by omega⟩ →
      ∃ y : P'.Vertex, y ∈ Y ∧ cleanCharO H P' hP' y (m - 1) = Q := by
    intro Q hQmem hQlo hQhi
    let O_Q : Fin (m - 1) → Finset (PartZero H) := fun i ↦
      if h : i.1 < m - 2 then O ⟨i.1, by omega⟩ else Q
    have hO_Q_mono : StrictMono O_Q := by
      intro i j hij
      by_cases hj : j.1 < m - 2
      · have hi : i.1 < m - 2 := lt_trans hij hj
        simp only [O_Q, hi, hj, ↓reduceDIte]; exact hOmono hij
      · have hj_eq : j.1 = m - 2 := by omega
        have hi : i.1 < m - 2 := by omega
        simp only [O_Q, hi, hj, ↓reduceDIte]
        exact lt_of_lt_of_le (hOmono (show (⟨i.1, by omega⟩ : Fin m) < ⟨m - 2, by omega⟩ from
          Fin.mk_lt_mk.mpr hi)) hQlo
    have hO_Q_mem : ∀ i, O_Q i ∈ nonSimpleFamilyInters (baseFamily H) := fun i ↦ by
      by_cases hi : i.1 < m - 2 <;> simp [O_Q, hi, hQmem, hOmem]
    obtain ⟨y, hypart, hychar⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m) le_rfl hHSurPrev hP'
      O_Q hO_Q_mono hO_Q_mem
    have hym1 : cleanCharO H P' hP' y (m - 1) = Q := by
      have hi := hychar ⟨m - 2, by omega⟩
      simp only [O_Q, show ¬ (m - 2 < m - 2) by omega, ↓reduceDIte,
        show m - 2 + 1 = m - 1 by omega] at hi
      exact hi
    refine ⟨y, (mem_Y_iff y).mpr ⟨hypart, fun q hq1 hqm ↦ ?_, hym1 ▸ hQlo, hym1 ▸ hQhi⟩, hym1⟩
    have hi := hychar ⟨q - 1, by omega⟩
    simp only [O_Q, show q - 1 < m - 2 by omega, ↓reduceDIte, show q - 1 + 1 = q by omega] at hi
    exact hi
  have hO_lt : O ⟨m - 2, by omega⟩ ⊂ O ⟨m - 1, by omega⟩ :=
    hOmono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨y₁, hy₁Y, hy₁m1⟩ := exists_y_of_mid (O ⟨m - 2, by omega⟩) (hOmem _) le_rfl hO_lt.subset
  obtain ⟨y₂, hy₂Y, hy₂m1⟩ := exists_y_of_mid (O ⟨m - 1, by omega⟩) (hOmem _) hO_lt.subset le_rfl
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hO_lt.ne
    (hy₁m1.symm.trans ((congrArg (fun v ↦ cleanCharO H P' hP' v (m - 1)) h).trans hy₂m1))
  have hYsub : (Y : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ := fun y hy ↦
    ((mem_Y_iff y).mp hy).1
  have hYcard : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂⟩
  have hY1c : 2 ≤ (P'.graph.commonLevelNbrFinset Y ⟨1, by omega⟩).card := by
    have hKcard : 2 ≤ (containing (baseFamily H) (O ⟨m - 1, by omega⟩)).card :=
      (mem_nonSimpleFamilyInters_iff.mp (hOmem _)).2.2
    let f : PartOne H ↪ P'.Vertex :=
      ⟨fun c ↦ cleanSeriesEmbedBase H hP' c.1,
        (cleanSeriesEmbedBase H hP').injective.comp Subtype.val_injective⟩
    have hsub : (containing (baseFamily H) (O ⟨m - 1, by omega⟩)).map f ⊆
        P'.graph.commonLevelNbrFinset Y ⟨1, by omega⟩ := by
      intro w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
      rw [OrderedPartiteGraph.mem_commonLevelNbrFinset]
      refine ⟨(cleanSeriesEmbedBase_mem_part_one_iff H hP' c.1).mpr c.2, fun y hyY ↦ ?_⟩
      have hy := (mem_Y_iff y).mp hyY
      dsimp [f]
      rw [← mem_cleanNbr1,
        ← containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m) le_rfl hP' hy.1]
      exact containing_anti hy.2.2.2 hc
    exact hKcard.trans ((Finset.card_map f).symm.trans_le (Finset.card_le_card hsub))
  have hYmc : 2 ≤ (P'.graph.commonLevelNbrFinset Y ⟨m - 1, by omega⟩).card := by
    let T₁ : Fin (m - 2) → Finset (PartZero H) := fun i ↦
      if h : i.1 < m - 3 then O ⟨i.1, by omega⟩ else O ⟨m - 3, by omega⟩
    let T₂ : Fin (m - 2) → Finset (PartZero H) := fun i ↦
      if h : i.1 < m - 3 then O ⟨i.1, by omega⟩ else O ⟨m - 2, by omega⟩
    have hT₁_mono : StrictMono T₁ := by
      intro i j hij
      by_cases hj : j.1 < m - 3
      · have hi : i.1 < m - 3 := lt_trans hij hj
        simp only [T₁, hi, hj, ↓reduceDIte]; exact hOmono hij
      · have hi : i.1 < m - 3 := by omega
        simp only [T₁, hi, hj, ↓reduceDIte]; exact hOmono (Fin.mk_lt_mk.mpr hi)
    have hT₂_mono : StrictMono T₂ := by
      intro i j hij
      by_cases hj : j.1 < m - 3
      · have hi : i.1 < m - 3 := lt_trans hij hj
        simp only [T₂, hi, hj, ↓reduceDIte]; exact hOmono hij
      · have hi : i.1 < m - 3 := by omega
        simp only [T₂, hi, hj, ↓reduceDIte]; exact hOmono (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨t₁, ht₁part, ht₁char⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m - 1) (by omega)
      hHSurPred hP' T₁ hT₁_mono fun i ↦ by
        by_cases hi : i.1 < m - 3 <;> simp [T₁, hi, hOmem]
    obtain ⟨t₂, ht₂part, ht₂char⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m - 1) (by omega)
      hHSurPred hP' T₂ hT₂_mono fun i ↦ by
        by_cases hi : i.1 < m - 3 <;> simp [T₂, hi, hOmem]
    have ht₁_last : cleanCharO H P' hP' t₁ (m - 2) = O ⟨m - 3, by omega⟩ := by
      have hi := ht₁char ⟨m - 3, by omega⟩
      simp only [T₁, show ¬ (m - 3 < m - 3) by omega, ↓reduceDIte,
        show m - 3 + 1 = m - 2 by omega] at hi
      exact hi
    have ht₂_last : cleanCharO H P' hP' t₂ (m - 2) = O ⟨m - 2, by omega⟩ := by
      have hi := ht₂char ⟨m - 3, by omega⟩
      simp only [T₂, show ¬ (m - 3 < m - 3) by omega, ↓reduceDIte,
        show m - 3 + 1 = m - 2 by omega] at hi
      exact hi
    have ht₁₂ : t₁ ≠ t₂ := fun h ↦
      (hOmono (show (⟨m - 3, by omega⟩ : Fin m) < ⟨m - 2, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))).ne
        (ht₁_last.symm.trans
          ((congrArg (fun v ↦ cleanCharO H P' hP' v (m - 2)) h).trans ht₂_last))
    have ht₁_mem : t₁ ∈ P'.graph.commonLevelNbrFinset Y ⟨m - 1, by omega⟩ := by
      rw [OrderedPartiteGraph.mem_commonLevelNbrFinset]
      refine ⟨ht₁part, fun y hyY ↦ ?_⟩
      have hy := (mem_Y_iff y).mp hyY
      suffices t₁ ∈ P'.graph.levelNbr ⟨m - 1, by omega⟩ y from
        ((OrderedPartiteGraph.mem_levelNbr_iff (G := P'.graph)).mp this).1
      rw [cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hy.1 (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)]
      refine ⟨ht₁part, fun q hq1 hqm ↦ ?_, ?_, ?_⟩
      · have hq := ht₁char ⟨q - 1, by omega⟩
        simp only [T₁, show q - 1 < m - 3 by omega, ↓reduceDIte, show q - 1 + 1 = q by omega] at hq
        exact hq.trans (hy.2.1 q hq1 (by omega)).symm
      · rw [show m - 1 - 1 = m - 2 by omega, hy.2.1 (m - 2) (by omega) le_rfl, ht₁_last]
        exact le_rfl
      · rw [show m - 1 - 1 = m - 2 by omega, ht₁_last]
        exact (hOmono (show (⟨m - 3, by omega⟩ : Fin m) < ⟨m - 2, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))).le.trans hy.2.2.1
    have ht₂_mem : t₂ ∈ P'.graph.commonLevelNbrFinset Y ⟨m - 1, by omega⟩ := by
      rw [OrderedPartiteGraph.mem_commonLevelNbrFinset]
      refine ⟨ht₂part, fun y hyY ↦ ?_⟩
      have hy := (mem_Y_iff y).mp hyY
      suffices t₂ ∈ P'.graph.levelNbr ⟨m - 1, by omega⟩ y from
        ((OrderedPartiteGraph.mem_levelNbr_iff (G := P'.graph)).mp this).1
      rw [cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hy.1 (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)]
      refine ⟨ht₂part, fun q hq1 hqm ↦ ?_, ?_, ?_⟩
      · have hq := ht₂char ⟨q - 1, by omega⟩
        simp only [T₂, show q - 1 < m - 3 by omega, ↓reduceDIte, show q - 1 + 1 = q by omega] at hq
        exact hq.trans (hy.2.1 q hq1 (by omega)).symm
      · rw [show m - 1 - 1 = m - 2 by omega, hy.2.1 (m - 2) (by omega) le_rfl, ht₂_last]
        exact (hOmono (show (⟨m - 3, by omega⟩ : Fin m) < ⟨m - 2, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))).le
      · rw [show m - 1 - 1 = m - 2 by omega, ht₂_last]
        exact hy.2.2.1
    exact Finset.one_lt_card.mpr ⟨t₁, ht₁_mem, t₂, ht₂_mem, ht₁₂⟩
  have hYcom : 2 ≤ (P'.graph.commonNbrFinset Y).card :=
    hY1c.trans (Finset.card_le_card fun w hw ↦
      P'.graph.mem_commonNbrFinset.mpr
        ((OrderedPartiteGraph.mem_commonLevelNbrFinset (G := P'.graph)).mp hw).2)
  have hY_lvl_eq : ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 → ∀ a ∈ Y, ∀ b ∈ Y,
      P'.graph.levelNbr ⟨p, by omega⟩ a = P'.graph.levelNbr ⟨p, by omega⟩ b := by
    intro p hp hp1 a haY b hbY
    have ha := (mem_Y_iff a).mp haY
    have hb := (mem_Y_iff b).mp hbY
    by_cases hp0 : p = 0
    · subst hp0
      have h0 : cleanNbr0 H P' hP' a = cleanNbr0 H P' hP' b := by
        simpa [cleanCharO_one] using
          (ha.2.1 1 le_rfl (by omega)).trans (hb.2.1 1 le_rfl (by omega)).symm
      ext w; rw [OrderedPartiteGraph.mem_levelNbr_iff, OrderedPartiteGraph.mem_levelNbr_iff]
      constructor <;> rintro ⟨hadj, hwpart⟩ <;> refine ⟨?_, hwpart⟩
      · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP' hwpart
        rw [← hu] at hadj ⊢; exact mem_cleanNbr0.mp (h0 ▸ mem_cleanNbr0.mpr hadj)
      · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP' hwpart
        rw [← hu] at hadj ⊢; exact mem_cleanNbr0.mp (h0.symm ▸ mem_cleanNbr0.mpr hadj)
    · rw [cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' ha.1 (by omega) (by omega),
        cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hb.1 (by omega) (by omega)]
      ext w
      rw [mem_cleanWSet_iff_of_lt (by omega), mem_cleanWSet_iff_of_lt (by omega)]
      refine and_congr_right fun _ ↦ ?_
      have hsub1 : cleanCharO H P' hP' a (p - 1) = cleanCharO H P' hP' b (p - 1) :=
        (ha.2.1 (p - 1) (by omega) (by omega)).trans (hb.2.1 (p - 1) (by omega) (by omega)).symm
      have hsub2 : cleanCharO H P' hP' a p = cleanCharO H P' hP' b p :=
        (ha.2.1 p (by omega) hp).trans (hb.2.1 p (by omega) hp).symm
      simp only [hsub1, hsub2]
      refine and_congr_left' (forall₂_congr fun q hq1 ↦ forall_congr' fun hq2 ↦ ?_)
      rw [(ha.2.1 q hq1 (by omega)).trans (hb.2.1 q hq1 (by omega)).symm]
  have hYcand : Y ∪ P'.graph.commonNbrFinset Y ∈ cleanFactorCandidates P'.graph := by
    rcases Nat.lt_trichotomy m 4 with hm3 | hm4 | hm4
    · obtain rfl : m = 3 := by omega
      rw [mem_cleanFactorCandidates_four_iff]
      exact ⟨Y, hYsub, hYcard, hYcom, Finset.coe_union _ _, hYmc, hY1c,
        fun a ha b hb ↦ hY_lvl_eq 0 (by omega) (by omega) a ha b hb⟩
    · subst hm4
      rw [mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ 4 + 1)]
      simp only [Nat.add_sub_cancel]
      have hidx : (⟨4 + 1 - 2, by omega⟩ : Fin (4 + 1)) = ⟨4 - 1, by omega⟩ := Fin.ext (by simp)
      refine ⟨Y, hYsub, hYcard, hYcom, Finset.coe_union _ _, ?_,
        fun a ha b hb ↦ hY_lvl_eq 2 le_rfl (by omega) a ha b hb, ?_⟩
      · rw [hidx]; exact hYmc
      · exact hY1c
    · rw [mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]
      have hidx : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; have := hm; omega)
      refine ⟨Y, hYsub, hYcard, hYcom, Finset.coe_union _ _, ?_,
        fun a ha b hb ↦ hY_lvl_eq (m - 2) le_rfl (by omega) a ha b hb, ?_⟩
      · rw [hidx]; exact hYmc
      · exact hY1c
  have hYmax : Y ∪ P'.graph.commonNbrFinset Y ∈
      maximalCandidates (cleanFactorCandidates P'.graph) := by
    refine union_commonNbrFinset_mem_maximalCandidates (by omega : 2 ≤ m) hYsub hYcard hYcand ?_
    intro z hzpart hznotY
    by_cases hpref : ∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
        cleanCharO H P' hP' z q = O ⟨q - 1, by have := hqm; omega⟩
    · refine Or.inr ?_
      have hnot_sub : (¬ O ⟨m - 2, by omega⟩ ⊆ cleanCharO H P' hP' z (m - 1)) ∨
          (¬ cleanCharO H P' hP' z (m - 1) ⊆ O ⟨m - 1, by omega⟩) := by
        by_cases hlo : O ⟨m - 2, by omega⟩ ⊆ cleanCharO H P' hP' z (m - 1)
        · exact Or.inr fun hhi ↦ hznotY ((mem_Y_iff z).mpr ⟨hzpart, hpref, hlo, hhi⟩)
        · exact Or.inl hlo
      rcases hnot_sub with hlo_not | hhi_not
      · let O_pref2 : Fin (m - 1 - 1) → Finset (PartZero H) := fun i ↦
          if h : i.1 < m - 3 then O ⟨i.1, by omega⟩ else O ⟨m - 2, by omega⟩
        have hO_pref2_mono : StrictMono O_pref2 := by
          intro i j hij
          have hi : i.1 < m - 3 := by omega
          by_cases hj : j.1 < m - 3
          · simp only [O_pref2, hi, hj, ↓reduceDIte]; exact hOmono hij
          · simp only [O_pref2, hi, hj, ↓reduceDIte]
            exact hOmono (Fin.mk_lt_mk.mpr (by omega))
        have hO_pref2_mem : ∀ i, O_pref2 i ∈ nonSimpleFamilyInters (baseFamily H) := fun i ↦ by
          by_cases hi : i.1 < m - 3 <;> simp [O_pref2, hi, hOmem]
        obtain ⟨t', ht'part, ht'char⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m - 1) (by omega)
          hHSurPred hP' O_pref2 hO_pref2_mono hO_pref2_mem
        have ht'_last : cleanCharO H P' hP' t' (m - 2) = O ⟨m - 2, by omega⟩ := by
          have hi := ht'char ⟨m - 3, by omega⟩
          simp only [O_pref2, show ¬ (m - 3 < m - 3) by omega, ↓reduceDIte,
            show m - 3 + 1 = m - 2 by omega] at hi
          exact hi
        refine ⟨t', P'.graph.mem_commonNbrFinset.mpr fun y hyY ↦ ?_, fun hadj ↦ hlo_not ?_⟩
        · have hy := (mem_Y_iff y).mp hyY
          suffices t' ∈ P'.graph.levelNbr ⟨m - 1, by omega⟩ y from
            ((OrderedPartiteGraph.mem_levelNbr_iff (G := P'.graph)).mp this).1
          rw [cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hy.1 (by omega) (by omega),
            mem_cleanWSet_iff_of_lt (by omega)]
          refine ⟨ht'part, fun q hq1 hqm ↦ ?_, ?_, ?_⟩
          · have hq := ht'char ⟨q - 1, by omega⟩
            simp only [O_pref2, show q - 1 < m - 3 by omega, ↓reduceDIte,
              show q - 1 + 1 = q by omega] at hq
            exact hq.trans (hy.2.1 q hq1 (by omega)).symm
          · rw [show m - 1 - 1 = m - 2 by omega, hy.2.1 (m - 2) (by omega) le_rfl, ht'_last]
            exact (hOmono (show (⟨m - 3, by omega⟩ : Fin m) < ⟨m - 2, by omega⟩ from
              Fin.mk_lt_mk.mpr (by omega))).le
          · rw [show m - 1 - 1 = m - 2 by omega, ht'_last]
            exact hy.2.2.1
        · have htz : t' ∈ cleanWSet H P' hP' z (m - 1) := by
            rw [← cleanHN_mem_part H (by omega : 2 ≤ m) le_rfl hHNPrev hP' hzpart (by omega)
              (by omega), OrderedPartiteGraph.mem_levelNbr_iff]
            exact ⟨hadj, ht'part⟩
          rw [mem_cleanWSet_iff_of_lt (by omega)] at htz
          have hsub := htz.2.2.2
          rwa [show m - 1 - 1 = m - 2 by omega, ht'_last] at hsub
      · have hKnot : ¬ containing (baseFamily H) (O ⟨m - 1, by omega⟩) ⊆
            containing (baseFamily H) (cleanCharO H P' hP' z (m - 1)) := fun hsub ↦
          hhi_not (subset_of_containing_subset (mem_nonSimpleFamilyInters_iff.mp (hOmem _)).1 hsub)
        obtain ⟨c, hcO, hcz⟩ := Finset.not_subset.mp hKnot
        refine ⟨cleanSeriesEmbedBase H hP' c.1, P'.graph.mem_commonNbrFinset.mpr fun y hyY ↦ ?_,
          fun hadj ↦ hcz ?_⟩
        · have hy := (mem_Y_iff y).mp hyY
          rw [← mem_cleanNbr1,
            ← containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m) le_rfl hP' hy.1]
          exact containing_anti hy.2.2.2 hcO
        · rw [containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m) le_rfl hP' hzpart,
            mem_cleanNbr1]
          exact hadj
    · refine Or.inl fun X' hX' hsub hzX' ↦ ?_
      have hy₁ := (mem_Y_iff y₁).mp hy₁Y
      have hy₁_mem_X' : y₁ ∈ (X' : Set P'.Vertex) := hsub (Finset.mem_union_left _ hy₁Y)
      have hz_mem_X' : z ∈ (X' : Set P'.Vertex) := hzX'
      have mem_S'_of : ∀ {S' : Finset P'.Vertex},
          (S' : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ →
          2 ≤ S'.card →
          (X' : Set P'.Vertex) = (S' : Set P'.Vertex) ∪ P'.graph.commonNbrFinset S' →
          ∀ {w : P'.Vertex}, w ∈ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ →
            w ∈ (X' : Set P'.Vertex) → w ∈ S' := by
        intro S' hS'sub hS'c hX'eq w hwpart hwX'
        rw [hX'eq] at hwX'
        refine hwX'.elim id fun hc ↦ ?_
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
        rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hc
        exact absurd (hc s hs) (P'.graph.not_adj_of_mem_part (hS'sub hs) hwpart)
      have h_lvl_ne := levelNbr_ne_of_prefix_ne H hm hHNPrev hHTarPrev
        (fun hm4 ↦ by simpa [show m + 1 - 3 = m - 2 by omega] using hHSurPred3 (by omega))
        hP' O hy₁.1 hzpart hy₁.2.1 hpref
      rcases Nat.lt_trichotomy m 4 with hm3 | hm4 | hm4
      · obtain rfl : m = 3 := by omega
        obtain ⟨S', hS'sub, hS'c, _, hX'eq, _, _, h0eq⟩ := mem_cleanFactorCandidates_four_iff.mp hX'
        have hy₁S' := mem_S'_of hS'sub hS'c hX'eq hy₁.1 hy₁_mem_X'
        have hzS' := mem_S'_of hS'sub hS'c hX'eq hzpart hz_mem_X'
        exact h_lvl_ne.1 rfl (h0eq y₁ hy₁S' z hzS')
      · subst hm4
        obtain ⟨S', hS'sub, hS'c, _, hX'eq, _, h2eq, _⟩ :=
          (mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ 4 + 1)).mp hX'
        have hy₁S' := mem_S'_of hS'sub hS'c hX'eq hy₁.1 hy₁_mem_X'
        have hzS' := mem_S'_of hS'sub hS'c hX'eq hzpart hz_mem_X'
        exact h_lvl_ne.2 le_rfl (h2eq y₁ hy₁S' z hzS')
      · obtain ⟨S', hS'sub, hS'c, _, hX'eq, _, hm2eq, _⟩ :=
          (mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ m + 1)).mp hX'
        have hy₁S' := mem_S'_of hS'sub hS'c hX'eq hy₁.1 hy₁_mem_X'
        have hzS' := mem_S'_of hS'sub hS'c hX'eq hzpart hz_mem_X'
        exact h_lvl_ne.2 hm4.le (hm2eq y₁ hy₁S' z hzS')
  have hne : (maximalCandidates (cleanFactorCandidates P'.graph)).Nonempty :=
    ⟨Y ∪ P'.graph.commonNbrFinset Y, hYmax⟩
  have hsm : (factorSeries cleanFactorCandidates H (m + 1)).isSome := by
    rw [factorSeries_succ_of_nonempty (by omega : 1 ≤ m) hP' hne]
    simp
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hsm
  let X₀ : { X : Finset P'.Vertex // X ∈ maximalCandidates (cleanFactorCandidates P'.graph) } :=
    ⟨Y ∪ P'.graph.commonNbrFinset Y, hYmax⟩
  let x : P.Vertex := (cleanSeriesStepIso H hP' hP) (Sum.inr X₀)
  have hx : x ∈ P.graph.part ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
    change cleanSeriesStepIso H hP' hP (Sum.inr X₀) ∈ P.graph.part (Fin.last (m + 1))
    rw [PartiteIso.map_part_iff, factorise_part_last]
    exact Set.mem_range_self _
  have hNm : P.graph.levelNbrFinset ⟨m, by omega⟩ x =
      Y.map (cleanSeriesStepEmbed H hP' hP) := by
    ext w
    simp only [OrderedPartiteGraph.mem_levelNbrFinset, Finset.mem_map]
    constructor
    · rintro ⟨hadj, hwpart⟩
      obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
        (Nat.lt_succ_self m) hwpart
      refine ⟨v, ?_, rfl⟩
      have hadj' : P.graph.graph.Adj (cleanSeriesStepIso H hP' hP (Sum.inr X₀))
          (cleanSeriesStepEmbed H hP' hP v) := hadj
      rw [stepIso_inr_adj_stepEmbed_iff] at hadj'
      have hvX : v ∈ (X₀.1 : Set P'.Vertex) := hadj'
      rw [show (X₀.1 : Set P'.Vertex) = ↑Y ∪ ↑(P'.graph.commonNbrFinset Y) from
        Finset.coe_union _ _] at hvX
      refine hvX.elim id fun hvc ↦ ?_
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hvc
      exact absurd (hvc y₁ hy₁Y) (P'.graph.not_adj_of_mem_part (hYsub hy₁Y) hv)
    · rintro ⟨v, hvY, rfl⟩
      refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (Nat.lt_succ_self m) v).mpr
        (hYsub hvY)⟩
      change P.graph.graph.Adj (cleanSeriesStepIso H hP' hP (Sum.inr X₀))
        (cleanSeriesStepEmbed H hP' hP v)
      rw [stepIso_inr_adj_stepEmbed_iff]
      exact Finset.mem_union_left _ hvY
  have ha₁_mem : cleanSeriesStepEmbed H hP' hP y₁ ∈ P.graph.levelNbr ⟨m, by omega⟩ x := by
    rw [OrderedPartiteGraph.mem_levelNbr_iff, ← OrderedPartiteGraph.mem_levelNbrFinset, hNm]
    exact Finset.mem_map.mpr ⟨y₁, hy₁Y, rfl⟩
  have ha₁W : cleanSeriesStepEmbed H hP' hP y₁ ∈ cleanWSet H P hP x m := by
    rwa [← (cleanHN_iff H (m + 1)).mp hHN hP hx (j := m) (by omega) (by omega)]
  rw [mem_cleanWSet_iff_of_lt (by omega)] at ha₁W
  have h_pref_x : ∀ q, 1 ≤ q → ∀ (hqm : q ≤ m - 2),
      cleanCharO H P hP x q = O ⟨q - 1, by have := hqm; omega⟩ := by
    intro q hq1 hqm
    rw [← ha₁W.2.1 q hq1 hqm, ← cleanSeriesLift_succ H hP' hP,
      cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y₁ (by omega)]
    exact ((mem_Y_iff y₁).mp hy₁Y).2.1 q hq1 hqm
  have hx_char_mem : ∀ q, 1 ≤ q → q ≤ m →
      cleanCharO H P hP x q ∈ nonSimpleFamilyInters (baseFamily H) := fun q hq1 hqm ↦
    ((cleanHTar_iff H (m + 1)).mp hHTar hP hx).1 q hq1 (by omega)
  have h_sub_of_hx : ∀ Q : Finset (PartZero H),
      Q ∈ nonSimpleFamilyInters (baseFamily H) →
      cleanCharO H P hP x (m - 1) ⊆ Q → Q ⊆ cleanCharO H P hP x m →
      O ⟨m - 2, by omega⟩ ⊆ Q ∧ Q ⊆ O ⟨m - 1, by omega⟩ := by
    intro Q hQ hQlo hQhi
    let O_Q : Fin (m - 1) → Finset (PartZero H) := fun i ↦
      if h : i.1 < m - 2 then O ⟨i.1, by omega⟩ else Q
    have hO_Q_mono : StrictMono O_Q := by
      intro i j hij
      by_cases hj : j.1 < m - 2
      · have hi : i.1 < m - 2 := lt_trans hij hj
        simp only [O_Q, hi, hj, ↓reduceDIte]; exact hOmono hij
      · have hi : i.1 < m - 2 := by omega
        simp only [O_Q, hi, hj, ↓reduceDIte]
        have hxi : O ⟨i.1, by omega⟩ = cleanCharO H P hP x (i.1 + 1) :=
          (h_pref_x (i.1 + 1) (by omega) (by omega)).symm
        rw [hxi]
        exact lt_of_lt_of_le (((cleanHTar_iff H (m + 1)).mp hHTar hP hx).2 (i.1 + 1) (m - 1)
          (by omega) (by omega) (by omega)) hQlo
    have hO_Q_mem : ∀ i, O_Q i ∈ nonSimpleFamilyInters (baseFamily H) := fun i ↦ by
      by_cases hi : i.1 < m - 2 <;> simp [O_Q, hi, hQ, hOmem]
    obtain ⟨y, hypart, hychar⟩ := cleanHSur_mem_part H (by omega : 2 ≤ m) le_rfl hHSurPrev hP'
      O_Q hO_Q_mono hO_Q_mem
    have hym1 : cleanCharO H P' hP' y (m - 1) = Q := by
      have hi := hychar ⟨m - 2, by omega⟩
      simp only [O_Q, show ¬ (m - 2 < m - 2) by omega, ↓reduceDIte,
        show m - 2 + 1 = m - 1 by omega] at hi
      exact hi
    have hyW : cleanSeriesStepEmbed H hP' hP y ∈ cleanWSet H P hP x m := by
      rw [mem_cleanWSet_iff_of_lt (by omega)]
      refine ⟨(cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (j := m) (by omega) y).mpr hypart,
        fun q hq1 hqm ↦ ?_, ?_, ?_⟩
      · rw [← cleanSeriesLift_succ H hP' hP,
          cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y (by omega), h_pref_x q hq1 hqm]
        have hi := hychar ⟨q - 1, by omega⟩
        simp only [O_Q, show q - 1 < m - 2 by omega, ↓reduceDIte, show q - 1 + 1 = q by omega] at hi
        exact hi
      · rw [← cleanSeriesLift_succ H hP' hP,
          cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y (by omega), hym1]
        exact hQlo
      · rw [← cleanSeriesLift_succ H hP' hP,
          cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y (by omega), hym1]
        exact hQhi
    have hyN : cleanSeriesStepEmbed H hP' hP y ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x := by
      rw [OrderedPartiteGraph.mem_levelNbrFinset, ← OrderedPartiteGraph.mem_levelNbr_iff,
        (cleanHN_iff H (m + 1)).mp hHN hP hx (j := m) (by omega) (by omega)]
      exact hyW
    rw [hNm, Finset.mem_map] at hyN
    obtain ⟨y', hy'Y, hy'eq⟩ := hyN
    have hy_eq : y' = y := (cleanSeriesStepEmbed H hP' hP).injective hy'eq
    have hy_prop := (mem_Y_iff y').mp hy'Y
    rw [hy_eq, hym1] at hy_prop
    exact ⟨hy_prop.2.2.1, hy_prop.2.2.2⟩
  have ha₂_mem : cleanSeriesStepEmbed H hP' hP y₂ ∈ P.graph.levelNbr ⟨m, by omega⟩ x := by
    rw [OrderedPartiteGraph.mem_levelNbr_iff, ← OrderedPartiteGraph.mem_levelNbrFinset, hNm]
    exact Finset.mem_map.mpr ⟨y₂, hy₂Y, rfl⟩
  have ha₂W : cleanSeriesStepEmbed H hP' hP y₂ ∈ cleanWSet H P hP x m := by
    rwa [← (cleanHN_iff H (m + 1)).mp hHN hP hx (j := m) (by omega) (by omega)]
  rw [mem_cleanWSet_iff_of_lt (by omega)] at ha₂W
  have hxm1 : cleanCharO H P hP x (m - 1) = O ⟨m - 2, by omega⟩ := by
    refine Finset.Subset.antisymm ?_ ?_
    · have h1 := ha₁W.2.2.1
      rw [← cleanSeriesLift_succ H hP' hP,
        cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y₁ (by omega), hy₁m1] at h1
      exact h1
    · exact (h_sub_of_hx (cleanCharO H P hP x (m - 1)) (hx_char_mem (m - 1) (by omega) (by omega))
        le_rfl (((cleanHTar_iff H (m + 1)).mp hHTar hP hx).2 (m - 1) m (by omega) (by omega)
          (by omega)).subset).1
  have hxm : cleanCharO H P hP x m = O ⟨m - 1, by omega⟩ := by
    refine Finset.Subset.antisymm ?_ ?_
    · exact (h_sub_of_hx (cleanCharO H P hP x m) (hx_char_mem m (by omega) le_rfl)
        (((cleanHTar_iff H (m + 1)).mp hHTar hP hx).2 (m - 1) m (by omega) (by omega)
          (by omega)).subset le_rfl).2
    · have h2 := ha₂W.2.2.2
      rw [← cleanSeriesLift_succ H hP' hP,
        cleanCharO_cleanSeriesLift H (Nat.le_succ m) hP' hP y₂ (by omega), hy₂m1] at h2
      exact h2
  refine ⟨P, hP, x, hx, fun i ↦ ?_⟩
  have hi_lt : i.1 < m + 1 - 1 := i.isLt
  rcases Nat.lt_trichotomy (i.1 + 1) (m - 1) with hlt | heq | hgt
  · exact h_pref_x (i.1 + 1) (by omega) (by omega)
  · have hi_eq : i = ⟨m - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_eq, show m - 2 + 1 = m - 1 by omega, hxm1]
  · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_eq, show m - 1 + 1 = m by omega, hxm]

/-- Inductive step for `H_E(k)` (`4 ≤ k`). -/
theorem cleanHE_step {k : ℕ} (hk : 4 ≤ k) (hHN : CleanHN H k) (hHTar : CleanHTar H k)
    (hHSurPred : CleanHSur H (k - 2)) : CleanHE H k := by
  rw [cleanHE_iff]
  intro P hP y₁ y₂ hy₁ hy₂ hNeq p hp hp1
  have hsub_pred : ∀ {a b : P.Vertex}, a ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
      b ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ →
      P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ a =
        P.graph.levelNbr ⟨k - 2, Nat.lt_succ_of_le (Nat.sub_le k 2)⟩ b →
      (∀ q, 1 ≤ q → q ≤ k - 4 → cleanCharO H P hP a q = cleanCharO H P hP b q) ∧
        cleanCharO H P hP b (k - 3) ⊆ cleanCharO H P hP a (k - 3) := by
    intro a b ha hb hNab
    obtain ⟨t, htpart, htchar⟩ := cleanHSur_mem_part H (by omega : 2 ≤ k - 2) (by omega)
      hHSurPred hP (charChainOfVertex H (k - 2) hP a)
      (strictMono_charChainOfVertex (by omega : 2 ≤ k) le_rfl (by omega) hHTar hP ha)
      (mem_charChainOfVertex (by omega : 2 ≤ k) le_rfl (by omega) hHTar hP ha)
    have hta : t ∈ cleanWSet H P hP a (k - 2) := by
      rw [mem_cleanWSet_iff_of_lt (by omega)]
      refine ⟨htpart, fun q hq1 hqk ↦ ?_, ?_, ?_⟩
      · have hq := htchar ⟨q - 1, by omega⟩
        simp only [charChainOfVertex, show q - 1 + 1 = q by omega] at hq; exact hq
      · have hq := htchar ⟨k - 4, by omega⟩
        simp only [charChainOfVertex, show k - 4 + 1 = k - 2 - 1 by omega] at hq; rw [hq]
      · have hq := htchar ⟨k - 4, by omega⟩
        simp only [charChainOfVertex, show k - 4 + 1 = k - 2 - 1 by omega] at hq; rw [hq]
        exact ((cleanHTar_iff H k).mp hHTar hP ha).2 (k - 2 - 1) (k - 2) (by omega) (by omega)
          (by omega) |>.subset
    have htb : t ∈ cleanWSet H P hP b (k - 2) := by
      rw [← (cleanHN_iff H k).mp hHN hP hb (j := k - 2) (by omega) (by omega), ← hNab,
        (cleanHN_iff H k).mp hHN hP ha (j := k - 2) (by omega) (by omega)]
      exact hta
    rw [mem_cleanWSet_iff_of_lt (by omega)] at htb
    refine ⟨fun q hq1 hqk ↦ ?_, ?_⟩
    · have hq := htchar ⟨q - 1, by omega⟩
      simp only [charChainOfVertex, show q - 1 + 1 = q by omega] at hq
      exact hq.symm.trans (htb.2.1 q hq1 hqk)
    · have hq := htchar ⟨k - 4, by omega⟩
      simp only [charChainOfVertex, show k - 4 + 1 = k - 3 by omega] at hq
      rw [← hq, show k - 3 = k - 2 - 1 by omega]
      exact htb.2.2.1
  obtain ⟨hpref_eq, hsub1⟩ := hsub_pred hy₁ hy₂ hNeq
  obtain ⟨_, hsub2⟩ := hsub_pred hy₂ hy₁ hNeq.symm
  have hchar_all : ∀ q, 1 ≤ q → q ≤ k - 3 → cleanCharO H P hP y₁ q = cleanCharO H P hP y₂ q := by
    intro q hq1 hqk
    rcases Nat.lt_or_eq_of_le hqk with hlt | rfl
    · exact hpref_eq q hq1 (by omega)
    · exact Finset.Subset.antisymm hsub2 hsub1
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : cleanNbr0 H P hP y₁ = cleanNbr0 H P hP y₂ := by
      simpa [cleanCharO_one] using hchar_all 1 le_rfl (by omega)
    ext w; rw [OrderedPartiteGraph.mem_levelNbr_iff, OrderedPartiteGraph.mem_levelNbr_iff]
    constructor <;> rintro ⟨hadj, hwpart⟩ <;> refine ⟨?_, hwpart⟩
    · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP hwpart
      rw [← hu] at hadj ⊢; exact mem_cleanNbr0.mp (h0 ▸ mem_cleanNbr0.mpr hadj)
    · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP hwpart
      rw [← hu] at hadj ⊢; exact mem_cleanNbr0.mp (h0.symm ▸ mem_cleanNbr0.mpr hadj)
  · rcases eq_or_lt_of_le hp with rfl | hplt
    · exact hNeq
    · have hp2 : 2 ≤ p := by omega
      rw [(cleanHN_iff H k).mp hHN hP hy₁ hp2 (by omega),
        (cleanHN_iff H k).mp hHN hP hy₂ hp2 (by omega)]
      ext w
      rw [mem_cleanWSet_iff_of_lt (by omega), mem_cleanWSet_iff_of_lt (by omega)]
      refine and_congr_right fun _ ↦ ?_
      have hsub_p1 : cleanCharO H P hP y₁ (p - 1) = cleanCharO H P hP y₂ (p - 1) :=
        hchar_all (p - 1) (by omega) (by omega)
      have hsub_p : cleanCharO H P hP y₁ p = cleanCharO H P hP y₂ p :=
        hchar_all p (by omega) (by omega)
      simp only [hsub_p1, hsub_p]
      refine and_congr_left' (forall₂_congr fun q hq1 ↦ forall_congr' fun hq2 ↦ ?_)
      rw [hchar_all q hq1 (by omega)]

/-- Complete strong induction for Theorem 1: for all `k ≥ 2`, `H_N(k)`,
`H_tar(k)`, `H_inj(k)`, `H_sur(k)`, and (for `k ≥ 4`) `H_E(k)` hold. -/
theorem cleanFactor_invariants : ∀ (k : ℕ), 2 ≤ k →
    CleanHN H k ∧ CleanHTar H k ∧ CleanHInj H k ∧ CleanHSur H k ∧ (4 ≤ k → CleanHE H k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases Nat.lt_trichotomy k 3 with hk2 | rfl | hk4
    · obtain rfl : k = 2 := by omega
      exact ⟨cleanHN_two H, cleanHTar_two H, cleanHInj_two H, cleanHSur_two H, fun h ↦ by omega⟩
    · exact ⟨cleanHN_three H, cleanHTar_three H, cleanHInj_three H, cleanHSur_three H,
        fun h ↦ by omega⟩
    · have hk4' : 4 ≤ k := by omega
      obtain ⟨hHN1, hHTar1, hHInj1, hHSur1, hHE1⟩ := ih (k - 1) (by omega) (by omega)
      obtain ⟨_, _, hHInj2, hHSur2, _⟩ := ih (k - 2) (by omega) (by omega)
      have hHE1' : 5 ≤ k → CleanHE H (k - 1) := fun hk5 ↦ hHE1 (by omega)
      have hHN : CleanHN H k := cleanHN_step H hk4' (by exact hHN1) hHE1'
      have hHTar : CleanHTar H k := cleanHTar_step H hk4' (by exact hHN) (by exact hHTar1)
        (by exact hHInj1) (by exact hHInj2)
      have hHInj : CleanHInj H k := cleanHInj_step H hk4' (by exact hHN)
      have hHSur : CleanHSur H k := cleanHSur_step H hk4' (by exact hHN) (by exact hHTar)
        (by exact hHN1) (by exact hHTar1) (by exact hHSur1) (by exact hHSur2)
        fun hk5 ↦ (ih (k - 3) (by omega) (by omega)).2.2.2.1
      have hHE : 4 ≤ k → CleanHE H k := fun _ ↦ cleanHE_step H hk4' (by exact hHN)
        (by exact hHTar) (by exact hHSur2)
      exact ⟨hHN, hHTar, hHInj, hHSur, hHE⟩

end InductiveSurAndE

end Papers.arxiv_2103_04451

