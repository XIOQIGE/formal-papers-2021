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

public import Papers.arxiv_2103_04451.CleanFactorStepHelpers

/-!
# Clean-Factor Bijection Induction: Inductive Step for `H_N`, `H_tar`, and `H_inj`

Lifts lower-step invariants (`CleanHN`, `CleanHTar`, `CleanHInj`, `CleanHSur`) across
`cleanSeriesLift` to arbitrary levels `2 ≤ m ≤ k`, and proves the inductive steps
`cleanHN_step`, `cleanHTar_step`, and `cleanHInj_step` for `k ≥ 4` in Theorem 1.

## Main declarations

- `cleanHN_mem_part`, `cleanHTar_mem_part`, `cleanHInj_mem_part`, `cleanHSur_mem_part`.
- `cleanCharO_eq_of_levelNbr_eq`, `cleanCharO_pred_subset_of_mem_levelNbr`.
- `cleanHN_step`, `cleanHTar_step`, `cleanHInj_step`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Theorem 1 (lines 626–682): recursion step for `H_N(k)`, `H_tar(k)`,
    and `H_inj(k)` (`k ≥ 4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section LiftInvariants

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Lift `CleanHN H m` along `cleanSeriesLift` to vertices in `P.graph.part m` at any later step
`k ≥ m`. -/
theorem cleanHN_mem_part {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hHN : CleanHN H m)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m, by omega⟩) {j : ℕ} (hj2 : 2 ≤ j) (hjm : j < m) :
    P.graph.levelNbr ⟨j, by omega⟩ x = cleanWSet H P hP x j := by
  have hs := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H)
    (by omega : 1 ≤ m) hmk (by rw [hP]; rfl)
  obtain ⟨Pm, hPm⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨x₀, hx₀, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hPm hP (j := m) (by omega) hx
  rw [cleanSeriesLift_image_levelNbr H hmk hPm hP (j := j) (by omega) x₀,
    (cleanHN_iff H m).mp hHN hPm hx₀ hj2 hjm,
    ← cleanWSet_cleanSeriesLift H hmk hPm hP x₀ (j := j) (by omega)]

/-- Lift `CleanHTar H m` along `cleanSeriesLift` to vertices in `P.graph.part m` at any later
step `k ≥ m`. -/
theorem cleanHTar_mem_part {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hHTar : CleanHTar H m)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m, by omega⟩) :
    (∀ j, 1 ≤ j → j < m → cleanCharO H P hP x j ∈ nonSimpleFamilyInters (baseFamily H)) ∧
    (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < m →
      cleanCharO H P hP x j₁ ⊂ cleanCharO H P hP x j₂) := by
  have hs := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H)
    (by omega : 1 ≤ m) hmk (by rw [hP]; rfl)
  obtain ⟨Pm, hPm⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨x₀, hx₀, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hPm hP (j := m) (by omega) hx
  obtain ⟨h1, h2⟩ := (cleanHTar_iff H m).mp hHTar hPm hx₀
  refine ⟨fun j hj1 hjm ↦ ?_, fun j₁ j₂ hj1 hj12 hj2m ↦ ?_⟩
  · rw [cleanCharO_cleanSeriesLift H hmk hPm hP x₀ (by omega)]; exact h1 j hj1 hjm
  · rw [cleanCharO_cleanSeriesLift H hmk hPm hP x₀ (by omega),
      cleanCharO_cleanSeriesLift H hmk hPm hP x₀ (by omega)]
    exact h2 j₁ j₂ hj1 hj12 hj2m

/-- Lift `CleanHInj H m` along `cleanSeriesLift` to vertices in `P.graph.part m` at any later
step `k ≥ m`. -/
theorem cleanHInj_mem_part {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hHInj : CleanHInj H m)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x y : P.Vertex} (hx : x ∈ P.graph.part ⟨m, by omega⟩)
    (hy : y ∈ P.graph.part ⟨m, by omega⟩)
    (hseq : ∀ j, 1 ≤ j → j < m → cleanCharO H P hP x j = cleanCharO H P hP y j) : x = y := by
  have hs := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H)
    (by omega : 1 ≤ m) hmk (by rw [hP]; rfl)
  obtain ⟨Pm, hPm⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨x₀, hx₀, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hPm hP (j := m) (by omega) hx
  obtain ⟨y₀, hy₀, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hPm hP (j := m) (by omega) hy
  refine congrArg _ ((cleanHInj_iff H m).mp hHInj hPm hx₀ hy₀ ?_)
  simp only [cleanCharSeq_def]; congr 1; funext i
  have hi := hseq (i.1 + 1) (by omega) (by omega)
  rwa [cleanCharO_cleanSeriesLift H hmk hPm hP x₀ (by omega),
    cleanCharO_cleanSeriesLift H hmk hPm hP y₀ (by omega)] at hi

/-- Lift `CleanHSur H m` along `cleanSeriesLift` into `P.graph.part m` when `factorSeries ... k`
is defined (`some P`). -/
theorem cleanHSur_mem_part {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (hHSur : CleanHSur H m)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (O : Fin (m - 1) → Finset (PartZero H)) (hOmono : StrictMono O)
    (hOmem : ∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H)) :
    ∃ x : P.Vertex, x ∈ P.graph.part ⟨m, by omega⟩ ∧
      ∀ i : Fin (m - 1), cleanCharO H P hP x (i.1 + 1) = O i := by
  obtain ⟨Pm, hPm, x₀, hx₀, hOx⟩ := (cleanHSur_iff H m).mp hHSur O hOmono hOmem
  refine ⟨cleanSeriesLift H hmk hPm hP x₀,
    (cleanSeriesLift_mem_part_iff H hmk hPm hP (j := m) (by omega) x₀).mpr hx₀, fun i ↦ ?_⟩
  rw [cleanCharO_cleanSeriesLift H hmk hPm hP x₀ (by omega)]
  exact hOx i

end LiftInvariants

section StepProperties

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Equal level-`p` neighbourhoods (`p = 0` or `2 ≤ p < k + 1`) imply equal characteristic sets
(`1` when `p = 0`, `p` when `p ≥ 2`). -/
theorem cleanCharO_eq_of_levelNbr_eq {k : ℕ} {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x y : P.Vertex} {p : ℕ}
    (hp : p ≤ k) (hp1 : p ≠ 1) (hN : P.graph.levelNbr ⟨p, by omega⟩ x =
      P.graph.levelNbr ⟨p, by omega⟩ y) :
    cleanCharO H P hP x (if p = 0 then 1 else p) =
      cleanCharO H P hP y (if p = 0 then 1 else p) := by
  have hNf : P.graph.levelNbrFinset ⟨p, by omega⟩ x = P.graph.levelNbrFinset ⟨p, by omega⟩ y :=
    Finset.coe_injective (by simpa [OrderedPartiteGraph.coe_levelNbrFinset] using hN)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, cleanCharO_one]
    ext u
    have hu : cleanSeriesEmbedBase H hP u.1 ∈ P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x ↔
        cleanSeriesEmbedBase H hP u.1 ∈ P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ y := by
      rw [hNf]
    simp only [OrderedPartiteGraph.mem_levelNbrFinset] at hu
    simpa [mem_cleanNbr0, (cleanSeriesEmbedBase_mem_part_zero_iff H hP u.1).mpr u.2] using hu
  · have hp2 : 2 ≤ p := by omega
    simp only [hp0, ↓reduceIte]
    rw [cleanCharO_of_two_le H P hP x hp2 (by omega),
      cleanCharO_of_two_le H P hP y hp2 (by omega), hNf]

/-- Proposition A from `Multipartie.tex`: for `m ≥ 3`, `x ∈ V_{m+1}`, and `z ∈ N_{m-1}(x)`,
we have `O_{m-2}(z) ⊆ O_{m-1}(x)`. -/
theorem cleanCharO_pred_subset_of_mem_levelNbr {m : ℕ} (hm : 3 ≤ m)
    {P : PartiteGraphAt (m + 2)} (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {x z : P.Vertex} (hx : x ∈ P.graph.part ⟨m + 1, by omega⟩)
    (hz : z ∈ P.graph.levelNbr ⟨m - 1, by omega⟩ x) :
    cleanCharO H P hP z (m - 2) ⊆ cleanCharO H P hP x (m - 1) := by
  have hz_and := (OrderedPartiteGraph.mem_levelNbr_iff (G := P.graph)).mp hz
  have hzpart : z ∈ P.graph.part ⟨m - 1, by omega⟩ := hz_and.2
  have hzfin : z ∈ P.graph.levelNbrFinset ⟨m - 1, by omega⟩ x :=
    P.graph.mem_levelNbrFinset.mpr hz_and
  have hKsub : containing (baseFamily H) (cleanCharO H P hP x (m - 1)) ⊆
      containing (baseFamily H) (cleanCharO H P hP z (m - 2)) := by
    rw [containing_cleanCharO_eq_iInter H (by omega : 2 ≤ m - 1) (by omega) hP x,
      ← show m - 1 - 1 = m - 2 by omega,
      containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m - 1) (by omega) hP hzpart]
    intro w hw
    exact mem_finsetInter.mp hw z hzfin
  exact subset_of_containing_subset
    (cleanCharO_mem_familyClosure H (by omega : 1 ≤ m - 1) (by omega) (by omega) (by omega) hP hx)
    hKsub

end StepProperties

section InductiveN

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

private lemma cleanWSet_congr_of_charO_eq {k j : ℕ} (hjk : j < k + 1)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {a x : P.Vertex}
    (hchar : ∀ q, 1 ≤ q → q ≤ j → cleanCharO H P hP a q = cleanCharO H P hP x q) :
    cleanWSet H P hP a j = cleanWSet H P hP x j := by
  ext y
  rw [mem_cleanWSet_iff_of_lt hjk, mem_cleanWSet_iff_of_lt hjk]
  refine and_congr_right fun _ ↦ ?_
  have hq : ∀ q, 1 ≤ q → q ≤ j - 2 → cleanCharO H P hP a q = cleanCharO H P hP x q :=
    fun q hq1 hq2 ↦ hchar q hq1 (by omega)
  have hsub1 : cleanCharO H P hP a (j - 1) = cleanCharO H P hP x (j - 1) := by
    rcases Nat.lt_trichotomy j 2 with hj1 | rfl | hj3
    · have hj0 : j - 1 = 0 := by omega
      simp [hj0]
    · exact hchar 1 le_rfl (by omega)
    · exact hchar (j - 1) (by omega) (by omega)
  have hsub2 : cleanCharO H P hP a j = cleanCharO H P hP x j := by
    cases j with
    | zero => simp
    | succ j' => exact hchar (j' + 1) (by omega) le_rfl
  simp only [hsub1, hsub2]
  refine and_congr_left' (forall₂_congr fun q hq1 ↦ forall_congr' fun hq2 ↦ ?_)
  rw [hq q hq1 hq2]

private lemma cleanCharO_mem_familyClosure_last {m j : ℕ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {P : PartiteGraphAt (m + 2)} (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m + 1, by omega⟩) :
    cleanCharO H P hP x j ∈ familyClosure (baseFamily H) :=
  cleanCharO_mem_familyClosure H (k := m + 1) (m := m + 1) (j := j)
    hj1 (by omega) (by omega) (by omega) hP hx

private lemma cleanHN_step_last {m : ℕ} (hm : 3 ≤ m) (hHNprev : CleanHN H m)
    {P' : PartiteGraphAt (m + 1)} (hP' : factorSeries cleanFactorCandidates H m = some P')
    {P : PartiteGraphAt (m + 2)} (hP : factorSeries cleanFactorCandidates H (m + 1) = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m + 1, by omega⟩)
    (X : maximalCandidates (cleanFactorCandidates P'.graph)) (S : Finset P'.Vertex)
    (hxEq : x = (cleanSeriesStepIso H hP' hP) (Sum.inr X))
    (hSsub : (S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩)
    (hScard : 2 ≤ S.card) (hcom : 2 ≤ (P'.graph.commonNbrFinset S).card)
    (hXeq : (X.1 : Set P'.Vertex) = (S : Set P'.Vertex) ∪ P'.graph.commonNbrFinset S)
    (hNm : P.graph.levelNbrFinset ⟨m, by omega⟩ x = S.map (cleanSeriesStepEmbed H hP' hP))
    (h1c : 2 ≤ (P'.graph.commonLevelNbrFinset S ⟨1, by omega⟩).card)
    (hmc : 2 ≤ (P'.graph.commonLevelNbrFinset S ⟨m - 1, by omega⟩).card)
    (h3eq : m = 3 → ∀ a ∈ S, ∀ b ∈ S,
      P'.graph.levelNbr ⟨0, by omega⟩ a = P'.graph.levelNbr ⟨0, by omega⟩ b)
    (h4eq : 4 ≤ m → ∀ a ∈ S, ∀ b ∈ S,
      P'.graph.levelNbr ⟨m - 2, by omega⟩ a = P'.graph.levelNbr ⟨m - 2, by omega⟩ b)
    (hPx_eq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 →
        P.graph.levelNbr ⟨p, by omega⟩ a = P.graph.levelNbr ⟨p, by omega⟩ x)
    (hchar_eq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ q, 1 ≤ q → q ≤ m - 2 → cleanCharO H P hP a q = cleanCharO H P hP x q) :
    P.graph.levelNbr ⟨m, by omega⟩ x = cleanWSet H P hP x m := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hNcard : 2 ≤ (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card := by
    simpa [Nat.add_sub_cancel] using two_le_card_levelNbrFinset_pred H (by omega : 2 ≤ m + 1) hP hx
  ext y
  rw [OrderedPartiteGraph.mem_levelNbr_iff, mem_cleanWSet_iff_of_lt (by omega)]
  constructor
  · rintro ⟨hadj, hypart⟩
    have hyN : y ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x :=
      P.graph.mem_levelNbrFinset.mpr ⟨hadj, hypart⟩
    refine ⟨hypart, fun q hq1 hqm ↦ hchar_eq y hyN q hq1 hqm, ?_, ?_⟩
    · have hKsub : containing (baseFamily H) (cleanCharO H P hP y (m - 1)) ⊆
          containing (baseFamily H) (cleanCharO H P hP x (m - 1)) := by
        rw [containing_cleanCharO_eq_iInter H (by omega : 2 ≤ m - 1) (by omega) hP x,
          containing_cleanCharO_eq_iInter H (by omega : 2 ≤ m - 1) (by omega) hP y]
        intro w hw
        refine mem_finsetInter.mpr fun b hb ↦ mem_finsetInter.mp hw b ?_
        rw [OrderedPartiteGraph.mem_levelNbrFinset, ← OrderedPartiteGraph.mem_levelNbr_iff,
          levelNbr_lt_eq_iInter_of_mem_part_last H (by omega) (by omega) hP hx,
          Set.mem_iInter₂] at hb
        have hb' := hb y (Finset.mem_coe.mpr hyN)
        rw [OrderedPartiteGraph.mem_levelNbr_iff] at hb'
        exact P.graph.mem_levelNbrFinset.mpr hb'
      have hcl : cleanCharO H P hP y (m - 1) ∈ familyClosure (baseFamily H) :=
        cleanCharO_mem_familyClosure H (k := m + 1) (m := m) (j := m - 1)
          (by omega) (by omega) (by omega) (by omega) hP hypart
      exact subset_of_containing_subset hcl hKsub
    · have hKsub : containing (baseFamily H) (cleanCharO H P hP x m) ⊆
          containing (baseFamily H) (cleanCharO H P hP y (m - 1)) := by
        rw [containing_cleanCharO_eq_iInter H (by omega : 2 ≤ m) (by omega) hP x,
          containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m) (by omega) hP hypart]
        intro w hw
        exact mem_finsetInter.mp hw y hyN
      have hcl : cleanCharO H P hP x m ∈ familyClosure (baseFamily H) :=
        cleanCharO_mem_familyClosure_last H hm (by omega) le_rfl hP hx
      exact subset_of_containing_subset hcl hKsub
  · rintro ⟨hypart, hq_eq, hsub1, hsub2⟩
    refine ⟨?_, hypart⟩
    obtain ⟨y', hy'part, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
      (j := m) (by omega) hypart
    suffices hy'S : y' ∈ S by
      have hy'N : cleanSeriesStepEmbed H hP' hP y' ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x := by
        rw [hNm]; exact Finset.mem_map.mpr ⟨y', hy'S, rfl⟩
      exact (P.graph.mem_levelNbrFinset.mp hy'N).1
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card)
    have ha₀part := (P.graph.mem_levelNbrFinset.mp ha₀).2
    have hy_eq_x_lt : ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 →
        P.graph.levelNbr ⟨p, by omega⟩ x =
          P.graph.levelNbr ⟨p, by omega⟩ (cleanSeriesStepEmbed H hP' hP y') := by
      intro p hp hp1
      by_cases hp0 : p = 0
      · subst hp0
        have h0 : cleanNbr0 H P hP (cleanSeriesStepEmbed H hP' hP y') = cleanNbr0 H P hP x := by
          simpa [cleanCharO_one] using hq_eq 1 le_rfl (by omega)
        ext w; rw [OrderedPartiteGraph.mem_levelNbr_iff, OrderedPartiteGraph.mem_levelNbr_iff]
        constructor <;> rintro ⟨hadj, hwpart⟩ <;> refine ⟨?_, hwpart⟩
        · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP hwpart
          rw [← hu] at hadj ⊢
          exact mem_cleanNbr0.mp (h0 ▸ mem_cleanNbr0.mpr hadj)
        · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP hwpart
          rw [← hu] at hadj ⊢
          exact mem_cleanNbr0.mp (h0.symm ▸ mem_cleanNbr0.mpr hadj)
      · have hp2 : 2 ≤ p := by omega
        rw [← hPx_eq a₀ ha₀ p hp hp1,
          cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP ha₀part hp2 (by omega),
          cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP hypart hp2 (by omega)]
        refine cleanWSet_congr_of_charO_eq H (by omega) hP fun q hq1 hqp ↦ ?_
        exact (hchar_eq a₀ ha₀ q hq1 (hqp.trans hp)).trans (hq_eq q hq1 (hqp.trans hp)).symm
    have hKsub : cleanNbr1 H P hP x ⊆ cleanNbr1 H P hP (cleanSeriesStepEmbed H hP' hP y') := by
      rw [← containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m + 1) le_rfl hP hx,
        show m + 1 - 1 = m from rfl,
        ← containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m) (by omega) hP hypart]
      exact containing_anti hsub2
    have hm1_sub : P.graph.levelNbr ⟨m - 1, by omega⟩ x ⊆
        P.graph.levelNbr ⟨m - 1, by omega⟩ (cleanSeriesStepEmbed H hP' hP y') := by
      intro z hz
      rw [cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP hypart (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)]
      have hza : z ∈ P.graph.levelNbr ⟨m - 1, by omega⟩ a₀ := by
        rw [levelNbr_lt_eq_iInter_of_mem_part_last H (by omega) (by omega) hP hx,
          Set.mem_iInter₂] at hz
        exact hz a₀ (Finset.mem_coe.mpr ha₀)
      rw [cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP ha₀part (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)] at hza
      refine ⟨hza.1, fun q hq1 hqm ↦ ?_, ?_, ?_⟩
      · have h1 := hza.2.1 q hq1 hqm
        have h2 := hchar_eq a₀ ha₀ q hq1 (by omega)
        have h3 := hq_eq q hq1 (by omega)
        exact h1.trans (h2.trans h3.symm)
      · have h1 := hza.2.2.1
        have h2 := hchar_eq a₀ ha₀ (m - 2) (by omega) (by omega)
        have h3 := hq_eq (m - 2) (by omega) (by omega)
        rw [show m - 1 - 1 = m - 2 by omega] at h1 ⊢
        rw [h3, ← h2]
        exact h1
      · exact (cleanCharO_pred_subset_of_mem_levelNbr H (by omega) hP hx hz).trans hsub1
    have hadj_com : ∀ w ∈ P'.graph.commonNbrFinset S, P'.graph.graph.Adj y' w := by
      intro w hw
      obtain ⟨q, hq⟩ := P'.graph.exists_mem_part w
      have hwcom := P'.graph.mem_commonNbrFinset.mp hw
      obtain ⟨s₀, hs₀⟩ := hSne
      by_cases hqm : q.1 = m
      · have hq' : q = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hqm
        exact absurd (hwcom s₀ hs₀) (P'.graph.not_adj_of_mem_part (hSsub hs₀) (hq' ▸ hq))
      · have hqlt : q.1 < m := by omega
        have hwP : cleanSeriesStepEmbed H hP' hP w ∈ P.graph.levelNbr ⟨q.1, by omega⟩ x := by
          rw [OrderedPartiteGraph.mem_levelNbr_iff, hxEq, stepIso_inr_adj_stepEmbed_iff,
            ← Finset.mem_coe, hXeq]
          exact ⟨Or.inr hw, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (j := q.1)
            (by omega) w).mpr hq⟩
        have hw_y : cleanSeriesStepEmbed H hP' hP w ∈
            P.graph.levelNbr ⟨q.1, by omega⟩ (cleanSeriesStepEmbed H hP' hP y') := by
          by_cases hq1 : q.1 = 1
          · rw [OrderedPartiteGraph.mem_levelNbr_iff]
            refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (j := q.1)
              (by omega) w).mpr hq⟩
            have hw1 : w ∈ P'.graph.part ⟨1, by omega⟩ := by
              convert hq using 2; exact Fin.ext hq1.symm
            obtain ⟨c, hc⟩ := exists_cleanSeriesEmbedBase_of_mem_part_one H hP' (h1 := by omega)
              hw1
            have hc_mem : c ∈ cleanNbr1 H P hP x := by
              rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP' hP, hc]
              exact ((OrderedPartiteGraph.mem_levelNbr_iff (G := P.graph)).mp hwP).1
            have hc_y := hKsub hc_mem
            rwa [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP' hP, hc] at hc_y
          · by_cases hqm1 : q.1 = m - 1
            · simp only [hqm1] at hwP ⊢
              exact hm1_sub hwP
            · rw [← hy_eq_x_lt q.1 (by omega) hq1]
              exact hwP
        exact (cleanSeriesStepEmbed_adj_iff H hP' hP y' w).mp
          ((OrderedPartiteGraph.mem_levelNbr_iff (G := P.graph)).mp hw_y).1
    have hcom_eq : P'.graph.commonNbrFinset (insert y' S) = P'.graph.commonNbrFinset S := by
      apply Finset.Subset.antisymm (P'.graph.commonNbrFinset_anti (Finset.subset_insert _ _))
      intro w hw; rw [P'.graph.mem_commonNbrFinset]; intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact hadj_com w hw
      · exact (P'.graph.mem_commonNbrFinset.mp hw) a haS
    have hcom_lvl : ∀ i : Fin (m + 1),
        P'.graph.commonLevelNbrFinset (insert y' S) i = P'.graph.commonLevelNbrFinset S i := by
      intro i; ext w; simp only [OrderedPartiteGraph.mem_commonLevelNbrFinset, Finset.mem_insert]
      exact and_congr_right fun _ ↦ ⟨fun h a ha ↦ h a (.inr ha),
        fun h a ha ↦ ha.elim (fun ha' ↦ ha' ▸ hadj_com w (P'.graph.mem_commonNbrFinset.mpr h))
          (h a)⟩
    have hS'sub : (insert y' S : Set P'.Vertex) ⊆ P'.graph.part ⟨m, Nat.lt_succ_self m⟩ := by
      intro v hv
      rw [Set.mem_insert_iff] at hv
      rcases hv with rfl | hvS
      exacts [hy'part, hSsub hvS]
    have hy_lvl_eq : ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 →
        ∀ b ∈ insert y' S, ∀ a ∈ insert y' S,
          P'.graph.levelNbr ⟨p, by omega⟩ b = P'.graph.levelNbr ⟨p, by omega⟩ a := by
      intro p hp hp1
      obtain ⟨s₀, hs₀⟩ := hSne
      have hs₀N : cleanSeriesStepEmbed H hP' hP s₀ ∈
          P.graph.levelNbrFinset ⟨m, by omega⟩ x := by
        rw [hNm]; exact Finset.mem_map.mpr ⟨s₀, hs₀, rfl⟩
      have hstep_eq : P'.graph.levelNbr ⟨p, by omega⟩ y' =
          P'.graph.levelNbr ⟨p, by omega⟩ s₀ := by
        have heq := (hy_eq_x_lt p hp hp1).symm.trans (hPx_eq _ hs₀N p hp hp1).symm
        simp only [← cleanSeriesLift_succ H hP' hP] at heq
        rw [cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) y',
          cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) s₀]
          at heq
        exact Set.image_injective.mpr (cleanSeriesLift H (Nat.le_succ m) hP' hP).injective heq
      have hS_eq : ∀ a ∈ S, P'.graph.levelNbr ⟨p, by omega⟩ a =
          P'.graph.levelNbr ⟨p, by omega⟩ s₀ := fun a ha ↦ by
        rcases Nat.lt_trichotomy m 4 with hm3 | hm4 | hm4
        · obtain rfl : m = 3 := by omega
          obtain rfl : p = 0 := by omega
          exact h3eq rfl a ha s₀ hs₀
        · subst hm4
          have hpm : P'.graph.levelNbr ⟨p, by omega⟩ a =
              P'.graph.levelNbr ⟨p, by omega⟩ s₀ := by
            rw [← (Set.image_injective.mpr
              (cleanSeriesLift H (Nat.le_succ 4) hP' hP).injective).eq_iff,
              ← cleanSeriesLift_image_levelNbr H (Nat.le_succ 4) hP' hP (j := p) (by omega) a,
              ← cleanSeriesLift_image_levelNbr H (Nat.le_succ 4) hP' hP (j := p) (by omega) s₀]
            simp only [cleanSeriesLift_succ H hP' hP]
            have haN : cleanSeriesStepEmbed H hP' hP a ∈
                P.graph.levelNbrFinset ⟨4, by omega⟩ x := by
              rw [hNm]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
            exact (hPx_eq _ haN p hp hp1).trans (hPx_eq _ hs₀N p hp hp1).symm
          exact hpm
        · have hpm : P'.graph.levelNbr ⟨p, by omega⟩ a =
              P'.graph.levelNbr ⟨p, by omega⟩ s₀ := by
            rw [← (Set.image_injective.mpr
              (cleanSeriesLift H (Nat.le_succ m) hP' hP).injective).eq_iff,
              ← cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) a,
              ← cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) s₀]
            simp only [cleanSeriesLift_succ H hP' hP]
            have haN : cleanSeriesStepEmbed H hP' hP a ∈
                P.graph.levelNbrFinset ⟨m, by omega⟩ x := by
              rw [hNm]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
            exact (hPx_eq _ haN p hp hp1).trans (hPx_eq _ hs₀N p hp hp1).symm
          exact hpm
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · rfl
      · exact hstep_eq.trans (hS_eq b hbS).symm
      · exact (hS_eq a haS).trans hstep_eq.symm
      · exact (hS_eq a haS).trans (hS_eq b hbS).symm
    have hX'mem : insert y' S ∪ P'.graph.commonNbrFinset (insert y' S) ∈
        cleanFactorCandidates P'.graph := by
      rcases Nat.lt_trichotomy m 4 with hm3 | hm4 | hm4
      · obtain rfl : m = 3 := by omega
        rw [mem_cleanFactorCandidates_four_iff]
        exact ⟨insert y' S, by simpa [Finset.coe_insert] using hS'sub,
          le_trans hScard (Finset.card_le_card (Finset.subset_insert _ _)),
          by rw [hcom_eq]; exact hcom, Finset.coe_union _ _,
          by rw [hcom_lvl 2]; exact hmc, by rw [hcom_lvl 1]; exact h1c,
          fun a ha b hb ↦ hy_lvl_eq 0 (by omega) (by omega) a ha b hb⟩
      · subst hm4
        rw [mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ 4 + 1)]
        simp only [Nat.add_sub_cancel]
        have hidx : (⟨4 + 1 - 2, by omega⟩ : Fin (4 + 1)) = ⟨4 - 1, by omega⟩ :=
          Fin.ext (by simp)
        refine ⟨insert y' S, by simpa [Finset.coe_insert] using hS'sub,
          le_trans hScard (Finset.card_le_card (Finset.subset_insert _ _)),
          by rw [hcom_eq]; exact hcom, Finset.coe_union _ _,
          ?_, fun a ha b hb ↦ hy_lvl_eq 2 le_rfl (by omega) a ha b hb, ?_⟩
        · rw [hidx, hcom_lvl ⟨4 - 1, by omega⟩]; exact hmc
        · rw [hcom_lvl ⟨1, by omega⟩]; exact h1c
      · rw [mem_cleanFactorCandidates_five_le_iff (by omega : 5 ≤ m + 1)]
        simp only [Nat.add_sub_cancel]
        have hidx : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp; have := hm; omega)
        refine ⟨insert y' S, by simpa [Finset.coe_insert] using hS'sub,
          le_trans hScard (Finset.card_le_card (Finset.subset_insert _ _)),
          by rw [hcom_eq]; exact hcom, Finset.coe_union _ _,
          ?_, fun a ha b hb ↦ hy_lvl_eq (m - 2) le_rfl (by omega) a ha b hb, ?_⟩
        · rw [hidx, hcom_lvl ⟨m - 1, by omega⟩]; exact hmc
        · rw [hcom_lvl ⟨1, by omega⟩]; exact h1c
    have hX'sub := (mem_maximalCandidates_iff.mp X.2).2 _ hX'mem (by
      intro w hw
      have hw' : w ∈ (X.1 : Set P'.Vertex) := hw
      rw [hXeq] at hw'
      rcases hw' with hwS | hwcom
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hwS)
      · exact Finset.mem_union_right _ (hcom_eq ▸ hwcom))
    have hy'mem : y' ∈ (X.1 : Set P'.Vertex) :=
      hX'sub (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    rw [hXeq] at hy'mem
    exact hy'mem.resolve_right fun hy'com ↦ by
      obtain ⟨s₀, hs₀⟩ := hSne
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hy'com
      exact P'.graph.not_adj_of_mem_part (hSsub hs₀) hy'part (hy'com s₀ hs₀)

/-- Inductive step for `H_N(k)` (`4 ≤ k`). -/
theorem cleanHN_step {k : ℕ} (hk : 4 ≤ k) (hHNprev : CleanHN H (k - 1))
    (hHEprev : 5 ≤ k → CleanHE H (k - 1)) : CleanHN H k := by
  rw [cleanHN_iff]
  intro P hP x hx j hj2 hjk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X, S, hxEq, hSsub, hScard, hcom, hXeq, hNm, h1c, hmc, -, h3eq, h4eq⟩ :=
    exists_cleanCand_spec_of_mem_part_last H (by omega : 2 ≤ m) hP' hP hx
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hNcard : 2 ≤ (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card := by
    simpa [Nat.add_sub_cancel] using two_le_card_levelNbrFinset_pred H (by omega : 2 ≤ m + 1) hP hx
  have hPm_eq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ b ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 →
        P.graph.levelNbr ⟨p, by omega⟩ a = P.graph.levelNbr ⟨p, by omega⟩ b := by
    intro a ha b hb p hp hp1
    obtain ⟨a', ha'part, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
      (j := m) (by omega) (P.graph.mem_levelNbrFinset.mp ha).2
    obtain ⟨b', hb'part, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
      (j := m) (by omega) (P.graph.mem_levelNbrFinset.mp hb).2
    have ha'S : a' ∈ S := by
      rw [hNm, Finset.mem_map] at ha; obtain ⟨a₀, ha₀, h0⟩ := ha
      exact (cleanSeriesStepEmbed H hP' hP).injective h0 ▸ ha₀
    have hb'S : b' ∈ S := by
      rw [hNm, Finset.mem_map] at hb; obtain ⟨b₀, hb₀, h0⟩ := hb
      exact (cleanSeriesStepEmbed H hP' hP).injective h0 ▸ hb₀
    have hP'_eq : P'.graph.levelNbr ⟨p, by omega⟩ a' = P'.graph.levelNbr ⟨p, by omega⟩ b' := by
      rcases Nat.lt_trichotomy m 4 with hm3 | hm4 | hm4
      · obtain rfl : m = 3 := by omega
        obtain rfl : p = 0 := by omega
        exact h3eq rfl a' ha'S b' hb'S
      · subst hm4
        exact (cleanHE_iff H 4).mp (hHEprev (by omega)) hP' ha'part hb'part
          (h4eq (by omega) a' ha'S b' hb'S) p hp hp1
      · exact (cleanHE_iff H m).mp (hHEprev (by omega)) hP' ha'part hb'part
          (h4eq (by omega) a' ha'S b' hb'S) p hp hp1
    simp only [← cleanSeriesLift_succ H hP' hP]
    rw [cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) a',
      cleanSeriesLift_image_levelNbr H (Nat.le_succ m) hP' hP (j := p) (by omega) b', hP'_eq]
  have hPx_eq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ (p : ℕ) (hp : p ≤ m - 2), p ≠ 1 →
        P.graph.levelNbr ⟨p, by omega⟩ a = P.graph.levelNbr ⟨p, by omega⟩ x := fun a ha p hp hp1 ↦
    levelNbr_eq_of_forall_mem_levelNbrFinset H (by omega) (by omega) hP hx
      (fun a' ha' b' hb' ↦ hPm_eq a' ha' b' hb' p hp hp1) ha
  have hchar_eq : ∀ a ∈ P.graph.levelNbrFinset ⟨m, by omega⟩ x,
      ∀ q, 1 ≤ q → q ≤ m - 2 → cleanCharO H P hP a q = cleanCharO H P hP x q := by
    intro a ha q hq1 hqm
    rcases eq_or_ne q 1 with rfl | hqne
    · simpa only [show (0 : ℕ) = 0 from rfl, ↓reduceIte] using
        cleanCharO_eq_of_levelNbr_eq H hP (p := 0) (by omega) (by omega) (hPx_eq a ha 0 (by omega)
          (by omega))
    · have hq0 : q ≠ 0 := by omega
      simpa only [hq0, ↓reduceIte] using
        cleanCharO_eq_of_levelNbr_eq H hP (p := q) (by omega) hqne (hPx_eq a ha q hqm hqne)
  have h_le_sub2 : ∀ {j₀ : ℕ}, 2 ≤ j₀ → ∀ (hj₀m : j₀ ≤ m - 2),
      P.graph.levelNbr ⟨j₀, by omega⟩ x = cleanWSet H P hP x j₀ := by
    intro j₀ hj₀2 hj₀m
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card)
    have ha₀part := (P.graph.mem_levelNbrFinset.mp ha₀).2
    rw [← hPx_eq a₀ ha₀ j₀ hj₀m (by omega),
      cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP ha₀part hj₀2 (by omega)]
    exact cleanWSet_congr_of_charO_eq H (by omega) hP fun q hq1 hqj ↦
      hchar_eq a₀ ha₀ q hq1 (hqj.trans hj₀m)
  have h_last : P.graph.levelNbr ⟨m, by omega⟩ x = cleanWSet H P hP x m :=
    cleanHN_step_last H hm hHNprev hP' hP hx X S hxEq hSsub hScard hcom hXeq hNm h1c hmc h3eq
      h4eq hPx_eq hchar_eq
  rcases Nat.lt_trichotomy j (m - 1) with hlt | rfl | hgt
  · exact h_le_sub2 hj2 (by omega)
  · ext z
    rw [OrderedPartiteGraph.mem_levelNbr_iff, mem_cleanWSet_iff_of_lt (by omega)]
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card)
    have ha₀part := (P.graph.mem_levelNbrFinset.mp ha₀).2
    have ha₀W : a₀ ∈ cleanWSet H P hP x m := by
      rw [← h_last, OrderedPartiteGraph.mem_levelNbr_iff]; exact P.graph.mem_levelNbrFinset.mp ha₀
    rw [mem_cleanWSet_iff_of_lt (by omega)] at ha₀W
    constructor
    · intro hz
      have hz_a₀ : z ∈ P.graph.levelNbr ⟨m - 1, by omega⟩ a₀ := by
        rw [← OrderedPartiteGraph.mem_levelNbr_iff,
          levelNbr_lt_eq_iInter_of_mem_part_last H (by omega) (by omega) hP hx,
          Set.mem_iInter₂] at hz
        exact hz a₀ (Finset.mem_coe.mpr ha₀)
      rw [cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP ha₀part (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)] at hz_a₀
      refine ⟨hz_a₀.1, fun q hq1 hqm ↦ (hz_a₀.2.1 q hq1 hqm).trans
        (hchar_eq a₀ ha₀ q hq1 (by omega)), ?_,
        cleanCharO_pred_subset_of_mem_levelNbr H (by omega) hP hx
          ((OrderedPartiteGraph.mem_levelNbr_iff (G := P.graph)).mpr hz)⟩
      rw [show m - 1 - 1 = m - 2 by omega] at hz_a₀ ⊢
      rw [← hchar_eq a₀ ha₀ (m - 2) (by omega) (by omega)]
      exact hz_a₀.2.2.1
    · rintro ⟨hzpart, hzq, hsub1, hsub2⟩
      rw [← OrderedPartiteGraph.mem_levelNbr_iff,
        levelNbr_lt_eq_iInter_of_mem_part_last H (by omega) (by omega) hP hx, Set.mem_iInter₂]
      intro a ha
      have hapart := (P.graph.mem_levelNbrFinset.mp (Finset.mem_coe.mp ha)).2
      have haW : a ∈ cleanWSet H P hP x m := by
        rw [← h_last, OrderedPartiteGraph.mem_levelNbr_iff]
        exact P.graph.mem_levelNbrFinset.mp (Finset.mem_coe.mp ha)
      rw [mem_cleanWSet_iff_of_lt (by omega)] at haW
      rw [cleanHN_mem_part H (by omega) (Nat.le_succ m) hHNprev hP hapart (by omega) (by omega),
        mem_cleanWSet_iff_of_lt (by omega)]
      refine ⟨hzpart, fun q hq1 hqm ↦ (hzq q hq1 hqm).trans
        (hchar_eq a (Finset.mem_coe.mp ha) q hq1 (by omega)).symm, ?_, hsub2.trans haW.2.2.1⟩
      rw [show m - 1 - 1 = m - 2 by omega] at hsub1 ⊢
      rwa [hchar_eq a (Finset.mem_coe.mp ha) (m - 2) (by omega) (by omega)]
  · obtain rfl : j = m := by omega
    exact h_last

end InductiveN

section InductiveTarAndInj

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Inductive step for `H_tar(k)` (`4 ≤ k`). -/
theorem cleanHTar_step {k : ℕ} (hk : 4 ≤ k) (hHN : CleanHN H k) (hHTarPrev : CleanHTar H (k - 1))
    (hHInjPrev : CleanHInj H (k - 1)) (hHInjPred : CleanHInj H (k - 2)) : CleanHTar H k := by
  rw [cleanHTar_iff]
  intro P hP x hx
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ m) hP
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨X, S, hxEq, hSsub, -, -, hXeq, -, -, hmc, -⟩ :=
    exists_cleanCand_spec_of_mem_part_last H (by omega : 2 ≤ m) hP' hP hx
  have hNcard : 2 ≤ (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card := by
    simpa [Nat.add_sub_cancel] using two_le_card_levelNbrFinset_pred H (by omega : 2 ≤ m + 1) hP hx
  have hNpred_card : 2 ≤ (P.graph.levelNbrFinset ⟨m - 1, by omega⟩ x).card := by
    rw [hxEq, levelNbrFinset_lt_eq_map_of_stepIso H (by omega) hP' hP hSsub hXeq, Finset.card_map]
    exact hmc
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
    (by omega : 0 < (P.graph.levelNbrFinset ⟨m, by omega⟩ x).card)
  have ha₀part := (P.graph.mem_levelNbrFinset.mp ha₀).2
  have ha₀W : a₀ ∈ cleanWSet H P hP x m := by
    rw [← (cleanHN_iff H (m + 1)).mp hHN hP hx (j := m) (by omega) (by omega),
      OrderedPartiteGraph.mem_levelNbr_iff]
    exact P.graph.mem_levelNbrFinset.mp ha₀
  rw [mem_cleanWSet_iff_of_lt (by omega)] at ha₀W
  obtain ⟨ha_mem, ha_lt⟩ := cleanHTar_mem_part H (by omega : 2 ≤ m) (Nat.le_succ m) hHTarPrev hP
    ha₀part
  have hsub_step : ∀ {r : ℕ}, 2 ≤ r → ∀ (hrm : r ≤ m),
      2 ≤ (P.graph.levelNbrFinset ⟨r, by omega⟩ x).card → CleanHInj H r →
      cleanCharO H P hP x (r - 1) ⊂ cleanCharO H P hP x r := by
    intro r hr2 hrm hrc hInjR
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hrc
    have hw₁ : b₁ ∈ cleanWSet H P hP x r := by
      rw [← (cleanHN_iff H (m + 1)).mp hHN hP hx (j := r) hr2 (by omega),
        OrderedPartiteGraph.mem_levelNbr_iff]
      exact P.graph.mem_levelNbrFinset.mp hb₁
    have hw₂ : b₂ ∈ cleanWSet H P hP x r := by
      rw [← (cleanHN_iff H (m + 1)).mp hHN hP hx (j := r) hr2 (by omega),
        OrderedPartiteGraph.mem_levelNbr_iff]
      exact P.graph.mem_levelNbrFinset.mp hb₂
    rw [mem_cleanWSet_iff_of_lt (by omega)] at hw₁ hw₂
    have hsub : cleanCharO H P hP x (r - 1) ⊆ cleanCharO H P hP x r :=
      hw₁.2.2.1.trans hw₁.2.2.2
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hne ?_⟩
    refine cleanHInj_mem_part H hr2 (by omega) hInjR hP hw₁.1 hw₂.1 fun q hq1 hqr ↦ ?_
    rcases Nat.lt_or_eq_of_le (show q ≤ r - 1 by omega) with hqlt | rfl
    · exact (hw₁.2.1 q hq1 (by omega)).trans (hw₂.2.1 q hq1 (by omega)).symm
    · have h1 := Finset.Subset.antisymm (heq ▸ hw₁.2.2.2) hw₁.2.2.1
      have h2 := Finset.Subset.antisymm (heq ▸ hw₂.2.2.2) hw₂.2.2.1
      exact h1.trans h2.symm
  have hss_m1 : cleanCharO H P hP x (m - 2) ⊂ cleanCharO H P hP x (m - 1) := by
    simpa [show m - 1 - 1 = m - 2 by omega] using
      hsub_step (by omega) (by omega) hNpred_card hHInjPred
  have hss_m : cleanCharO H P hP x (m - 1) ⊂ cleanCharO H P hP x m :=
    hsub_step (by omega) le_rfl hNcard hHInjPrev
  have hstrict : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < m + 1 →
      cleanCharO H P hP x j₁ ⊂ cleanCharO H P hP x j₂ := by
    intro j₁ j₂ hj1 hj12 hj2
    have hstep : ∀ j, 1 ≤ j → j < m → cleanCharO H P hP x j ⊂ cleanCharO H P hP x (j + 1) := by
      intro j hj1 hjm
      rcases Nat.lt_trichotomy j (m - 2) with hjlt | rfl | hjgt
      · rw [← ha₀W.2.1 j hj1 (by omega), ← ha₀W.2.1 (j + 1) (by omega) (by omega)]
        exact ha_lt j (j + 1) hj1 (Nat.lt_succ_self j) (by omega)
      · rw [show m - 2 + 1 = m - 1 by omega]; exact hss_m1
      · obtain rfl : j = m - 1 := by omega
        rw [show m - 1 + 1 = m by omega]; exact hss_m
    obtain ⟨d, hd⟩ : ∃ d, j₂ = j₁ + d + 1 := ⟨j₂ - j₁ - 1, by omega⟩
    subst hd
    induction d with
    | zero => exact hstep j₁ hj1 (by omega)
    | succ d ih =>
      have hih := ih (by omega) (by omega)
      exact hih.trans (hstep (j₁ + d + 1) (by omega) (by omega))
  have hO1_card : 2 ≤ (cleanCharO H P hP x 1).card := by
    rw [← ha₀W.2.1 1 le_rfl (by omega)]
    exact (mem_nonSimpleFamilyInters_iff.mp (ha_mem 1 le_rfl (by omega))).2.1
  have hKm_card : 2 ≤ (containing (baseFamily H) (cleanCharO H P hP x m)).card := by
    have hpred : containing (baseFamily H) (cleanCharO H P hP x (m + 1 - 1)) =
        cleanNbr1 H P hP x :=
      containing_cleanCharO_pred_eq_cleanNbr1 H (by omega : 2 ≤ m + 1) le_rfl hP hx
    simp only [Nat.add_sub_cancel] at hpred
    rw [hpred]
    exact two_le_card_cleanNbr1_of_mem_part_last H (by omega) hP hx
  refine ⟨fun j hj1 hjm ↦ ?_, hstrict⟩
  have hcl := cleanCharO_mem_familyClosure H hj1 (by omega) (by omega) (by omega) hP hx
  have hO1_sub : cleanCharO H P hP x 1 ⊆ cleanCharO H P hP x j := by
    rcases eq_or_lt_of_le hj1 with rfl | hgt
    · exact le_rfl
    · exact (hstrict 1 j le_rfl hgt hjm).subset
  have hOj_sub : cleanCharO H P hP x j ⊆ cleanCharO H P hP x m := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjm) with rfl | hlt
    · exact le_rfl
    · exact (hstrict j m hj1 hlt (Nat.lt_succ_self m)).subset
  exact mem_nonSimpleFamilyInters_iff.mpr ⟨hcl,
    hO1_card.trans (Finset.card_le_card hO1_sub),
    hKm_card.trans (Finset.card_le_card (containing_anti hOj_sub))⟩

/-- Inductive step for `H_inj(k)` (`4 ≤ k`). -/
theorem cleanHInj_step {k : ℕ} (hk : 4 ≤ k) (hHN : CleanHN H k) : CleanHInj H k := by
  rw [cleanHInj_iff]
  intro P hP x y hx hy hseq
  have hchar : ∀ q, 1 ≤ q → q ≤ k - 1 → cleanCharO H P hP x q = cleanCharO H P hP y q := by
    intro q hq1 hqk
    have hq := congrArg (fun L ↦ L[q - 1]?) hseq
    simpa [cleanCharSeq_def, show q - 1 < k - 1 by omega, show q - 1 + 1 = q by omega] using hq
  apply eq_of_levelNbr_pred_eq H (by omega) hP hx hy
  rw [(cleanHN_iff H k).mp hHN hP hx (by omega) (by omega),
    (cleanHN_iff H k).mp hHN hP hy (by omega) (by omega)]
  exact cleanWSet_congr_of_charO_eq H (by omega) hP hchar

end InductiveTarAndInj

end Papers.arxiv_2103_04451

