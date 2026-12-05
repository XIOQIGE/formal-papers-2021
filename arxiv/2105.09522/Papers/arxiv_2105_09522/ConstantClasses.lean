module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.GeneralIntegerProgramming
public import Papers.arxiv_2105_09522.Defs
public import Papers.arxiv_2105_09522.OfflineGreedy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-to-Multi-Platform Reduction and Constant-Class Integer Programming

Formalizes Section 3.2 (`Constant number of classes`, `main.tex:522-599`), Lemma 2, Theorem 1, and
Theorem 6 of Sankar, Louis, Nasre, and Nimbhorkar
(`arXiv:2105.09522`).

## Main definitions

* `IsSinglePlatformFeasible`, `sequentialMultiPlatform`: single-platform restriction and
  sequential multi-platform matching algorithm (`main.tex:532-536`).
* `itemType`, `typeBucket`, `TypeIPFeasible`, `typeIPToIntegerProgram`: the `2^Δ`-variable
  type-based integer program representation (`main.tex:578-595`), bridged directly to
  `Cslib.Complexity.IntegerProgram`.
* `solveTypeIP`, `constantClassHalfApprox`: exact single-platform type-box solver and the
  resulting `1/2`-approximation for arbitrary platforms with constant class count.
* `MultiPlatformTypeIPFeasible`, `solveMultiPlatformConstantClasses`: multi-platform type-based
  IP and exact solver for constant platforms and constant classes (`main.tex:282, 597`).

## Main results

* `lemma_single_to_mul_platform` (`\label{lemma:single-to-mul-platform}`, `main.tex:528-564`):
  an `α`-approximation for single-platform CMM yields an `α / (1 + α)`-approximation for
  multi-platform Many-to-One CMM.
* `thm_approx_delta_lam_via_lemma2` (`main.tex:523`): alternative unweighted Many-to-One proof
  of Theorem 2 via Lemma 2 and Proposition 2.
* `typeIP_equiv_gmis`, `typeIPToIntegerProgram_feasible_iff` (`\label{thm:constant_classes_formal}`,
  `main.tex:568-598`): exact `2^Δ`-variable IP representation of single-platform CMM / GMIS.
* `typeIP_zero_one_counterexample` (`main.tex:594`): compiling counterexample showing the literal
  binary restriction `x_S ∈ {0, 1}` fails to capture `OPT`.
* `thm_constant_classes_exact`, `thm_constant_classes_half_approx`
  (`\label{thm:constant-classes}`, `main.tex:280-284, 568`):
  polynomial search-space exact solver for constant `|P|` and `Δ`, and `1/2`-approximation for
  arbitrary `|P|` and constant `Δ`.
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### Lemma 2: Single-to-Multi-Platform Reduction (`lemma:single-to-mul-platform`) -/

section SingleToMultiPlatform

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Single-platform feasibility of item set `S` on platform `p` restricted to available items
`avail` (`main.tex:533-536`). -/
def IsSinglePlatformFeasible (I : ManyToOneCMM A P) (p : P) (avail S : Finset A) : Prop :=
  S ⊆ avail ∧
  S ⊆ I.platformNeighbors p ∧
  S.card ≤ I.platformQuota p ∧
  ∀ c ∈ I.platformClasses p, (S ∩ c.members).card ≤ c.quota

theorem isSinglePlatformFeasible_iff {I : ManyToOneCMM A P} {p : P} {avail S : Finset A} :
    IsSinglePlatformFeasible I p avail S ↔
      S ⊆ avail ∧
      S ⊆ I.platformNeighbors p ∧
      S.card ≤ I.platformQuota p ∧
      ∀ c ∈ I.platformClasses p, (S ∩ c.members).card ≤ c.quota :=
  Iff.rfl

/-- Sequential multi-platform execution (`main.tex:535-536`): given a single-platform algorithm
`alg p avail` and a platform ordering `ps`, run `alg` on each platform in turn on the remaining
unmatched items. -/
def sequentialMultiPlatformAux [Fintype A] (alg : P → Finset A → Finset A) :
    Finset A → List P → Finset (A × P)
  | _, [] => ∅
  | used, p :: rest =>
    let picked := alg p (Finset.univ \ used)
    picked.image (fun a => (a, p)) ∪ sequentialMultiPlatformAux alg (used ∪ picked) rest

/-- Output matching of the sequential multi-platform algorithm. -/
def sequentialMultiPlatform [Fintype A] (alg : P → Finset A → Finset A) (ps : List P) :
    Finset (A × P) :=
  sequentialMultiPlatformAux alg ∅ ps

/-- List of item sets matched to each platform `ps[i]` during `sequentialMultiPlatform`. -/
def sequentialPicks [Fintype A] (alg : P → Finset A → Finset A) :
    Finset A → List P → List (P × Finset A)
  | _, [] => []
  | used, p :: rest =>
    let picked := alg p (Finset.univ \ used)
    (p, picked) :: sequentialPicks alg (used ∪ picked) rest

private theorem mem_sequentialMultiPlatformAux_used [Fintype A] (alg : P → Finset A → Finset A)
    (hsub : ∀ p avail, alg p avail ⊆ avail) :
    ∀ (used : Finset A) (ps : List P) {a : A} {p : P},
      (a, p) ∈ sequentialMultiPlatformAux alg used ps → a ∉ used ∧ p ∈ ps
  | _, [], _, _, h => absurd h (Finset.notMem_empty _)
  | used, q :: rest, a, p, h => by
    simp only [sequentialMultiPlatformAux, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨a', ha', heq⟩ | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have ha'sub := hsub q (Finset.univ \ used) ha'
      exact ⟨(Finset.mem_sdiff.mp ha'sub).2, List.mem_cons_self⟩
    · have ⟨hnot, hmem⟩ := mem_sequentialMultiPlatformAux_used alg hsub (used ∪ alg q _) rest hrest
      exact ⟨fun ha => hnot (Finset.mem_union_left _ ha), List.mem_cons_of_mem q hmem⟩

private theorem isFeasible_sequentialMultiPlatformAux [Fintype A] (I : ManyToOneCMM A P)
    (alg : P → Finset A → Finset A)
    (hfeas : ∀ p avail, IsSinglePlatformFeasible I p avail (alg p avail)) :
    ∀ (used : Finset A) {ps : List P} (_hnd : ps.Nodup),
      I.IsFeasible (sequentialMultiPlatformAux alg used ps)
  | _, [], _ => I.isFeasible_empty
  | used, q :: rest, hnd => by
    have hqnot : q ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hrest := isFeasible_sequentialMultiPlatformAux I alg hfeas
      (used ∪ alg q (Finset.univ \ used)) hnd'
    have hq := hfeas q (Finset.univ \ used)
    have hsub_all : ∀ p avail, alg p avail ⊆ avail := fun p avail => (hfeas p avail).1
    rw [ManyToOneCMM.isFeasible_iff] at hrest ⊢
    let M₁ := (alg q (Finset.univ \ used)).image (fun a => (a, q))
    let M₂ := sequentialMultiPlatformAux alg (used ∪ alg q (Finset.univ \ used)) rest
    have hMeq : sequentialMultiPlatformAux alg used (q :: rest) = M₁ ∪ M₂ := rfl
    rw [hMeq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Finset.union_subset ?_ hrest.1
      intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact ManyToOneCMM.mem_platformNeighbors.mp (hq.2.1 ha)
    · intro a
      by_cases ha : a ∈ alg q (Finset.univ \ used)
      · have hnot2 : ∀ p, (a, p) ∉ M₂ := fun p hmem =>
          (mem_sequentialMultiPlatformAux_used alg hsub_all _ rest hmem).1
            (Finset.mem_union_right _ ha)
        have hmp : ManyToOneCMM.matchedPlatforms (M₁ ∪ M₂) a = {q} := by
          ext p
          simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.mem_union, Finset.mem_singleton,
            M₁, Finset.mem_image]
          constructor
          · rintro (⟨a', _, heq⟩ | h2)
            · exact (Prod.mk.inj heq).2.symm
            · exact absurd h2 (hnot2 p)
          · rintro rfl
            exact Or.inl ⟨a, ha, rfl⟩
        rw [hmp]
        simp
      · have hmp : ManyToOneCMM.matchedPlatforms (M₁ ∪ M₂) a =
            ManyToOneCMM.matchedPlatforms M₂ a := by
          ext p
          simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.mem_union, M₁, Finset.mem_image]
          constructor
          · rintro (⟨a', ha', heq⟩ | h2)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd ha' ha
            · exact h2
          · exact Or.inr
        rw [hmp]
        exact hrest.2.1 a
    · intro p
      by_cases hpq : p = q
      · subst hpq
        have hmi : ManyToOneCMM.matchedItems (M₁ ∪ M₂) p = alg p (Finset.univ \ used) := by
          ext a
          simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_union, M₁, Finset.mem_image]
          constructor
          · rintro (⟨a', ha', heq⟩ | h2)
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact ha'
            · exact absurd (mem_sequentialMultiPlatformAux_used alg hsub_all _ rest h2).2 hqnot
          · intro ha; exact Or.inl ⟨a, ha, rfl⟩
        rw [hmi]
        exact hq.2.2.1
      · have hmi : ManyToOneCMM.matchedItems (M₁ ∪ M₂) p = ManyToOneCMM.matchedItems M₂ p := by
          ext a
          simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_union, M₁, Finset.mem_image]
          constructor
          · rintro (⟨_, _, heq⟩ | h2)
            · exact absurd (Prod.mk.inj heq).2.symm hpq
            · exact h2
          · exact Or.inr
        rw [hmi]
        exact hrest.2.2.1 p
    · intro p c hcm
      by_cases hpq : p = q
      · subst hpq
        have hmi : ManyToOneCMM.matchedItems (M₁ ∪ M₂) p = alg p (Finset.univ \ used) := by
          ext a
          simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_union, M₁, Finset.mem_image]
          constructor
          · rintro (⟨a', ha', heq⟩ | h2)
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact ha'
            · exact absurd (mem_sequentialMultiPlatformAux_used alg hsub_all _ rest h2).2 hqnot
          · intro ha; exact Or.inl ⟨a, ha, rfl⟩
        rw [hmi]
        exact hq.2.2.2 c hcm
      · have hmi : ManyToOneCMM.matchedItems (M₁ ∪ M₂) p = ManyToOneCMM.matchedItems M₂ p := by
          ext a
          simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_union, M₁, Finset.mem_image]
          constructor
          · rintro (⟨_, _, heq⟩ | h2)
            · exact absurd (Prod.mk.inj heq).2.symm hpq
            · exact h2
          · exact Or.inr
        rw [hmi]
        exact hrest.2.2.2 p c hcm

/-- Core inductive charging inequality for Lemma 2 (`main.tex:535-563`): for any suffix `ps` of
platforms, any `used` items already matched earlier, and any feasible `OPT` matching items only to
platforms in `ps` (with `OPT` disjoint in items across platforms),
`α · |{e ∈ OPT : e.1 ∉ used}| ≤ (1 + α) · |M|` where
`M = sequentialMultiPlatformAux alg used ps`. -/
private theorem sequentialMultiPlatformAux_charging [Fintype A] (I : ManyToOneCMM A P)
    (alg : P → Finset A → Finset A) {α : ℝ} (hα : 0 ≤ α)
    (hfeas : ∀ p avail, IsSinglePlatformFeasible I p avail (alg p avail))
    (happrox : ∀ p avail S, IsSinglePlatformFeasible I p avail S →
      α * (S.card : ℝ) ≤ ((alg p avail).card : ℝ)) :
    ∀ (used : Finset A) {ps : List P} (_hnd : ps.Nodup)
      {OPT : Finset (A × P)} (_hOPT : I.IsFeasible OPT)
      (_hOPTps : ∀ e ∈ OPT, e.2 ∈ ps),
      α * ((OPT.filter (fun e => e.1 ∉ used)).card : ℝ) ≤
        (1 + α) * ((sequentialMultiPlatformAux alg used ps).card : ℝ)
  | _, [], _, OPT, _, hOPTps => by
    have hOPT0 : OPT = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      exact absurd (hOPTps e he) List.not_mem_nil
    simp [hOPT0, sequentialMultiPlatformAux]
  | used, q :: rest, hnd, OPT, hOPT, hOPTps => by
    have hqnot : q ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hsub_all : ∀ p avail, alg p avail ⊆ avail := fun p avail => (hfeas p avail).1
    let picked := alg q (Finset.univ \ used)
    let M₁ := picked.image (fun a => (a, q))
    let M₂ := sequentialMultiPlatformAux alg (used ∪ picked) rest
    -- M₁ and M₂ are disjoint (M₁ has platform q, M₂ has platforms in rest, q ∉ rest)
    have hdisjM : Disjoint M₁ M₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he₁
      exact hqnot (mem_sequentialMultiPlatformAux_used alg hsub_all _ rest he₂).2
    have hMcard : (sequentialMultiPlatformAux alg used (q :: rest)).card =
        picked.card + M₂.card := by
      change (M₁ ∪ M₂).card = picked.card + M₂.card
      rw [Finset.card_union_of_disjoint hdisjM]
      congr 1
      exact Finset.card_image_of_injective picked fun _ _ h => (Prod.mk.inj h).1
    -- Split OPT into edges at q and edges in rest
    let OPTq := OPT.filter (fun e => e.2 = q)
    let OPTrest := OPT.filter (fun e => e.2 ≠ q)
    have hOPTrest_feas : I.IsFeasible OPTrest := hOPT.subset (Finset.filter_subset _ _)
    have hOPTrest_ps : ∀ e ∈ OPTrest, e.2 ∈ rest := by
      intro e he
      obtain ⟨heO, hneq⟩ := Finset.mem_filter.mp he
      rcases List.mem_cons.mp (hOPTps e heO) with rfl | hr
      · exact absurd rfl hneq
      · exact hr
    have hih := sequentialMultiPlatformAux_charging I alg hα hfeas happrox
      (used ∪ picked) hnd' hOPTrest_feas hOPTrest_ps
    -- Split OPT \ used into three disjoint parts:
    -- (1) V_q^0: edges at q with item not in used (feasible on q in avail = univ \ used)
    -- (2) edges in OPTrest with item in picked (at most |picked|, since OPT is many-to-one!)
    -- (3) edges in OPTrest with item not in used ∪ picked (bounded by IH!)
    let A1 := OPTq.filter (fun e => e.1 ∉ used)
    let A2 := OPTrest.filter (fun e => e.1 ∉ used ∧ e.1 ∈ picked)
    let A3 := OPTrest.filter (fun e => e.1 ∉ used ∪ picked)
    have hsplit : OPT.filter (fun e => e.1 ∉ used) ⊆ (A1 ∪ A2) ∪ A3 := by
      intro e he
      obtain ⟨heO, henot⟩ := Finset.mem_filter.mp he
      by_cases hq : e.2 = q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heO, hq⟩, henot⟩))
      · by_cases hp : e.1 ∈ picked
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heO, hq⟩, henot, hp⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨heO, hq⟩, ?_⟩)
          simp only [Finset.mem_union, not_or]
          exact ⟨henot, hp⟩
    have hcard_le : (OPT.filter (fun e => e.1 ∉ used)).card ≤ A1.card + A2.card + A3.card := by
      calc (OPT.filter (fun e => e.1 ∉ used)).card
          ≤ ((A1 ∪ A2) ∪ A3).card := Finset.card_le_card hsplit
        _ ≤ (A1 ∪ A2).card + A3.card := Finset.card_union_le _ _
        _ ≤ A1.card + A2.card + A3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    -- Bound (1): A1.image Prod.fst is feasible on (I, q, univ \ used), so α * |A1| ≤ |picked|
    have hA1 : α * (A1.card : ℝ) ≤ (picked.card : ℝ) := by
      let S1 : Finset A := A1.image Prod.fst
      have hS1card : S1.card = A1.card := by
        refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
        have hx2 : x.2 = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hy2 : y.2 = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        exact Prod.ext hxy (hx2.trans hy2.symm)
      have hS1feas : IsSinglePlatformFeasible I q (Finset.univ \ used) S1 := by
        have hOPTm := ManyToOneCMM.isFeasible_iff.mp hOPT
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha
          obtain ⟨e, heA1, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heA1).2⟩
        · intro a ha
          obtain ⟨e, heA1, rfl⟩ := Finset.mem_image.mp ha
          have heO := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).1
          have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).2
          exact ManyToOneCMM.mem_platformNeighbors.mpr (by rw [← heq]; exact hOPTm.1 heO)
        · have hsub : S1 ⊆ ManyToOneCMM.matchedItems OPT q := by
            intro a ha
            obtain ⟨e, heA1, rfl⟩ := Finset.mem_image.mp ha
            have heO := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).1
            have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).2
            exact ManyToOneCMM.mem_matchedItems.mpr (by rwa [← heq])
          exact (Finset.card_le_card hsub).trans (hOPTm.2.2.1 q)
        · intro c hcm
          have hsub : S1 ⊆ ManyToOneCMM.matchedItems OPT q := by
            intro a ha
            obtain ⟨e, heA1, rfl⟩ := Finset.mem_image.mp ha
            have heO := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).1
            have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp heA1).1).2
            exact ManyToOneCMM.mem_matchedItems.mpr (by rwa [← heq])
          exact (Finset.card_le_card (Finset.inter_subset_inter_right hsub)).trans
            (hOPTm.2.2.2 q c hcm)
      rw [← hS1card]
      exact happrox q (Finset.univ \ used) S1 hS1feas
    -- Bound (2): |A2| ≤ |picked| since Prod.fst is injective on OPT (many-to-one)
    have hA2 : A2.card ≤ picked.card := by
      have hOPTm := ManyToOneCMM.isFeasible_iff.mp hOPT
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro e he
        exact (Finset.mem_filter.mp he).2.2
      · intro e₁ he₁ e₂ he₂ heq
        have he₁O : e₁ ∈ OPT := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
        have he₂O : e₂ ∈ OPT := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
        have hdeg := hOPTm.2.1 e₁.1
        have hm₁ : e₁.2 ∈ ManyToOneCMM.matchedPlatforms OPT e₁.1 :=
          ManyToOneCMM.mem_matchedPlatforms.mpr he₁O
        have hm₂ : e₂.2 ∈ ManyToOneCMM.matchedPlatforms OPT e₁.1 :=
          ManyToOneCMM.mem_matchedPlatforms.mpr (by rw [heq]; exact he₂O)
        have hsub : ({e₁.2, e₂.2} : Finset P) ⊆ ManyToOneCMM.matchedPlatforms OPT e₁.1 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hm₁
          · rw [Finset.mem_singleton.mp hp']; exact hm₂
        have h2 : e₁.2 = e₂.2 := by
          by_contra hne
          have hc : ({e₁.2, e₂.2} : Finset P).card = 2 := Finset.card_pair hne
          have hle := (Finset.card_le_card hsub).trans hdeg
          omega
        exact Prod.ext heq h2
    -- Combine (1), (2), (3)
    have hcardR : ((OPT.filter (fun e => e.1 ∉ used)).card : ℝ) ≤
        (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := by exact_mod_cast hcard_le
    have hA2R : (A2.card : ℝ) ≤ (picked.card : ℝ) := by exact_mod_cast hA2
    have hMcardR : ((sequentialMultiPlatformAux alg used (q :: rest)).card : ℝ) =
        (picked.card : ℝ) + (M₂.card : ℝ) := by exact_mod_cast hMcard
    rw [hMcardR]
    have hαA2 : α * (A2.card : ℝ) ≤ α * (picked.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA2R hα
    have hαsum : α * ((OPT.filter (fun e => e.1 ∉ used)).card : ℝ) ≤
        α * (A1.card : ℝ) + α * (A2.card : ℝ) + α * (A3.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hcardR hα
      linarith
    linarith

/-- **Lemma 2** (`\label{lemma:single-to-mul-platform}`, `main.tex:528-564`): given an
`α`-approximation algorithm `alg` (`0 ≤ α`) for single-platform CMM on item-restricted instances,
running `alg` sequentially across platforms yields a feasible Many-to-One CMM matching achieving
an `α / (1 + α)`-approximation. -/
theorem lemma_single_to_mul_platform [Fintype A] (I : ManyToOneCMM A P)
    (alg : P → Finset A → Finset A) {α : ℝ} (hα : 0 ≤ α)
    (hfeas : ∀ p avail, IsSinglePlatformFeasible I p avail (alg p avail))
    (happrox : ∀ p avail S, IsSinglePlatformFeasible I p avail S →
      α * (S.card : ℝ) ≤ ((alg p avail).card : ℝ))
    {ps : List P} (hnd : ps.Nodup) (hcov : ∀ p : P, p ∈ ps) :
    let M := sequentialMultiPlatform alg ps
    I.IsFeasible M ∧ (α / (1 + α)) * (I.optCard : ℝ) ≤ (M.card : ℝ) := by
  refine ⟨isFeasible_sequentialMultiPlatformAux I alg hfeas ∅ hnd, ?_⟩
  obtain ⟨OPT, hOPTfeas, hOPTcard⟩ := I.exists_isFeasible_card_eq_optCard
  have hchg := sequentialMultiPlatformAux_charging I alg hα hfeas happrox
    ∅ hnd hOPTfeas (fun e _ => hcov e.2)
  have hfilt : OPT.filter (fun e => e.1 ∉ (∅ : Finset A)) = OPT := by
    ext e; simp
  rw [hfilt, hOPTcard] at hchg
  change α * (I.optCard : ℝ) ≤ (1 + α) * ((sequentialMultiPlatform alg ps).card : ℝ) at hchg
  have hpos : (0 : ℝ) < 1 + α := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

/-- Alternative proof of unweighted Many-to-One Theorem 2 via Lemma 2 and Proposition 2
(`main.tex:523`): combining a `1 / Δ` single-platform algorithm with Lemma 2 yields
`(1 / Δ) / (1 + 1 / Δ) = 1 / (Δ + 1)`. -/
theorem thm_approx_delta_lam_via_lemma2 [Fintype A] (I : ManyToOneCMM A P) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (alg : P → Finset A → Finset A)
    (hfeas : ∀ p avail, IsSinglePlatformFeasible I p avail (alg p avail))
    (happrox : ∀ p avail S, IsSinglePlatformFeasible I p avail S →
      (1 / (Δ : ℝ)) * (S.card : ℝ) ≤ ((alg p avail).card : ℝ))
    {ps : List P} (hnd : ps.Nodup) (hcov : ∀ p : P, p ∈ ps) :
    let M := sequentialMultiPlatform alg ps
    I.IsFeasible M ∧ (1 / ((Δ + 1 : ℕ) : ℝ)) * (I.optCard : ℝ) ≤ (M.card : ℝ) := by
  have hα : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have hres := lemma_single_to_mul_platform I alg hα hfeas happrox hnd hcov
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hratio : (1 / (Δ : ℝ)) / (1 + 1 / (Δ : ℝ)) = 1 / ((Δ + 1 : ℕ) : ℝ) := by
    push_cast
    have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
    have hΔ1ne : (Δ : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hΔne, hΔ1ne]
  simpa only [hratio] using hres

end SingleToMultiPlatform

/-! ### Type-Based Integer Program (`thm:constant_classes_formal`, `main.tex:568-598`) -/

section ConstantClassesIP

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The `Δ`-bit incidence type of a vertex `v` in a `Δ`-hyperedge GMIS instance
(`main.tex:573, 580-583`): the set of hyperedges containing `v`. -/
def itemType {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (v : V) : Finset (Fin Δ) :=
  H.incidentEdges v

/-- The type bucket `T_S = ⋂_{e ∈ S} e ∩ ⋂_{e ∉ S} eᶜ` (`main.tex:582`): all vertices having
exact hyperedge incidence set `S`. -/
def typeBucket {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (S : Finset (Fin Δ)) : Finset V :=
  Finset.univ.filter (fun v => itemType H v = S)

/-- Verification that `typeBucket H S` matches the intersection formula in `main.tex:582`:
`v ∈ typeBucket H S ↔ (∀ e ∈ S, v ∈ H.edge e) ∧ (∀ e ∉ S, v ∉ H.edge e)`. -/
theorem mem_typeBucket_iff {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (S : Finset (Fin Δ)) (v : V) :
    v ∈ typeBucket H S ↔ (∀ e ∈ S, v ∈ H.edge e) ∧ (∀ e ∉ S, v ∉ H.edge e) := by
  simp only [typeBucket, itemType, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.ext_iff, GMISInstance.mem_incidentEdges]
  constructor
  · intro h
    exact ⟨fun e he => (h e).mpr he, fun e he hv => he ((h e).mp hv)⟩
  · rintro ⟨h1, h2⟩ e
    exact ⟨fun hv => by_contra fun he => h2 e he hv, h1 e⟩

/-- Distinct type buckets are disjoint. -/
theorem disjoint_typeBucket {Δ : ℕ} (H : GMISInstance V (Fin Δ)) {S₁ S₂ : Finset (Fin Δ)}
    (hne : S₁ ≠ S₂) : Disjoint (typeBucket H S₁) (typeBucket H S₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 : itemType H v = S₁ := (Finset.mem_filter.mp hv₁).2
  have h2 : itemType H v = S₂ := (Finset.mem_filter.mp hv₂).2
  exact hne (h1.symm.trans h2)

/-- Feasibility of a `2^Δ`-variable nonnegative integer vector `x : Finset (Fin Δ) → ℕ` in the
type-based integer program (`main.tex:586-594`, repaired from `x_S ∈ {0, 1}` to `x_S ∈ ℕ`). -/
def TypeIPFeasible {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (x : Finset (Fin Δ) → ℕ) : Prop :=
  (∀ e : Fin Δ, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S), x S ≤ H.quota e) ∧
  ∀ S : Finset (Fin Δ), x S ≤ (typeBucket H S).card

theorem typeIPFeasible_iff {Δ : ℕ} {H : GMISInstance V (Fin Δ)} {x : Finset (Fin Δ) → ℕ} :
    TypeIPFeasible H x ↔
      (∀ e : Fin Δ,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S), x S ≤ H.quota e) ∧
      ∀ S : Finset (Fin Δ), x S ≤ (typeBucket H S).card :=
  Iff.rfl

instance instDecidableTypeIPFeasible {Δ : ℕ} (H : GMISInstance V (Fin Δ))
    (x : Finset (Fin Δ) → ℕ) : Decidable (TypeIPFeasible H x) :=
  decidable_of_iff _ typeIPFeasible_iff.symm

/-- Reconstruct a vertex subset of `V` from a type-count vector `x` by taking the first `x S`
elements from each bucket `typeBucket H S`. -/
noncomputable def matchingOfTypeVector {Δ : ℕ} (H : GMISInstance V (Fin Δ))
    (x : Finset (Fin Δ) → ℕ) : Finset V := by
  classical
  exact Finset.univ.biUnion (fun S : Finset (Fin Δ) =>
    ((typeBucket H S).toList.take (x S)).toFinset)

/-- **Exact equivalence between single-platform CMM / GMIS and the `2^Δ`-variable Type IP**
(`main.tex:578-595`):
1. Every feasible set `M` yields a feasible `2^Δ`-variable integer vector with `∑ x_S = |M|`.
2. Every feasible `2^Δ`-variable integer vector `x` reconstructs a feasible set `M` with
   `|M| = ∑ x_S`. -/
theorem typeIP_equiv_gmis {Δ : ℕ} (H : GMISInstance V (Fin Δ)) :
    (∀ M : Finset V, H.IsFeasible M →
      let x : Finset (Fin Δ) → ℕ := fun S => (M ∩ typeBucket H S).card
      TypeIPFeasible H x ∧ ∑ S : Finset (Fin Δ), x S = M.card) ∧
    (∀ x : Finset (Fin Δ) → ℕ, TypeIPFeasible H x →
      let M := matchingOfTypeVector H x
      H.IsFeasible M ∧ M.card = ∑ S : Finset (Fin Δ), x S) := by
  classical
  constructor
  · intro M hM
    let x : Finset (Fin Δ) → ℕ := fun S => (M ∩ typeBucket H S).card
    have hdisj : ((Finset.univ : Finset (Finset (Fin Δ))) : Set (Finset (Fin Δ))).PairwiseDisjoint
        (fun S => M ∩ typeBucket H S) := by
      intro S₁ _ S₂ _ hne
      exact (disjoint_typeBucket H hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hpart : ∀ e : Fin Δ,
        (Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S)).biUnion
          (fun S => M ∩ typeBucket H S) = M ∩ H.edge e := by
      intro e
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_typeBucket_iff]
      constructor
      · rintro ⟨S, heS, hvM, h1, _⟩
        exact ⟨hvM, h1 e heS⟩
      · rintro ⟨hvM, hve⟩
        refine ⟨itemType H v, GMISInstance.mem_incidentEdges.mpr hve, hvM, ?_, ?_⟩
        · intro e' he'; exact GMISInstance.mem_incidentEdges.mp he'
        · intro e' he' hv'; exact he' (GMISInstance.mem_incidentEdges.mpr hv')
    have hall : (Finset.univ : Finset (Finset (Fin Δ))).biUnion
        (fun S => M ∩ typeBucket H S) = M := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        typeBucket, Finset.mem_filter]
      exact ⟨fun ⟨_, hvM, _⟩ => hvM, fun hvM => ⟨itemType H v, hvM, rfl⟩⟩
    refine ⟨⟨fun e => ?_, fun S => Finset.card_le_card Finset.inter_subset_right⟩, ?_⟩
    · have hsum := Finset.card_biUnion (s := Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S))
        (t := fun S => M ∩ typeBucket H S)
        (fun S₁ _ S₂ _ hne => hdisj (Finset.mem_univ S₁) (Finset.mem_univ S₂) hne)
      rw [hpart e] at hsum
      rw [← hsum]
      exact GMISInstance.isFeasible_iff.mp hM e
    · have hsum := Finset.card_biUnion (s := Finset.univ)
        (t := fun S => M ∩ typeBucket H S)
        (fun S₁ _ S₂ _ hne => hdisj (Finset.mem_univ S₁) (Finset.mem_univ S₂) hne)
      rw [hall] at hsum
      exact hsum.symm
  · intro x hx
    let part : Finset (Fin Δ) → Finset V :=
      fun S => ((typeBucket H S).toList.take (x S)).toFinset
    have hpart_sub : ∀ S, part S ⊆ typeBucket H S := by
      intro S v hv
      exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hpart_card : ∀ S, (part S).card = x S := by
      intro S
      have hnd : ((typeBucket H S).toList.take (x S)).Nodup :=
        (Finset.nodup_toList _).sublist (List.take_sublist _ _)
      rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_toList,
        Nat.min_eq_left (hx.2 S)]
    have hdisj :
        ((Finset.univ : Finset (Finset (Fin Δ))) : Set (Finset (Fin Δ))).PairwiseDisjoint part := by
      intro S₁ _ S₂ _ hne
      exact (disjoint_typeBucket H hne).mono (hpart_sub S₁) (hpart_sub S₂)
    have hMeq : matchingOfTypeVector H x = Finset.univ.biUnion part := rfl
    refine ⟨?_, ?_⟩
    · rw [GMISInstance.isFeasible_iff]
      intro e
      have hinter : matchingOfTypeVector H x ∩ H.edge e =
          (Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S)).biUnion part := by
        ext v
        simp only [hMeq, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨S, hvS⟩, hve⟩
          have hvB := (mem_typeBucket_iff H S v).mp (hpart_sub S hvS)
          have heS : e ∈ S := by_contra fun hnot => hvB.2 e hnot hve
          exact ⟨S, heS, hvS⟩
        · rintro ⟨S, heS, hvS⟩
          have hvB := (mem_typeBucket_iff H S v).mp (hpart_sub S hvS)
          exact ⟨⟨S, hvS⟩, hvB.1 e heS⟩
      rw [hinter, Finset.card_biUnion (fun S₁ _ S₂ _ hne =>
        hdisj (Finset.mem_univ S₁) (Finset.mem_univ S₂) hne)]
      simpa only [hpart_card] using hx.1 e
    · rw [hMeq, Finset.card_biUnion (fun S₁ _ S₂ _ hne =>
        hdisj (Finset.mem_univ S₁) (Finset.mem_univ S₂) hne)]
      simp only [hpart_card]

/-- **Bridge to `Cslib.Complexity.IntegerProgram`** (`main.tex:569, 585-597`): explicit
`Cslib.Complexity.IntegerProgram` with exactly `2^Δ` integer variables encoding whether `H` has a
feasible GMIS solution of cardinality at least `k`. -/
noncomputable def typeIPToIntegerProgram {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (k : ℕ) :
    Cslib.Complexity.IntegerProgram :=
  let eFin : Finset (Fin Δ) ≃ Fin (2 ^ Δ) :=
    (Fintype.equivFin (Finset (Fin Δ))).trans (finCongr (by simp))
  let edgeIneqs : List Cslib.Complexity.IntegerProgram.Inequality :=
    (List.finRange Δ).map fun e =>
      { coeffs := (List.finRange (2 ^ Δ)).map fun j =>
          if e ∈ eFin.symm j then (1 : ℤ) else 0
        rhs := (H.quota e : ℤ) }
  let upperIneqs : List Cslib.Complexity.IntegerProgram.Inequality :=
    (List.finRange (2 ^ Δ)).map fun j =>
      { coeffs := (List.finRange (2 ^ Δ)).map fun j' => if j' = j then (1 : ℤ) else 0
        rhs := ((typeBucket H (eFin.symm j)).card : ℤ) }
  let lowerIneqs : List Cslib.Complexity.IntegerProgram.Inequality :=
    (List.finRange (2 ^ Δ)).map fun j =>
      { coeffs := (List.finRange (2 ^ Δ)).map fun j' => if j' = j then (-1 : ℤ) else 0
        rhs := 0 }
  let objIneq : Cslib.Complexity.IntegerProgram.Inequality :=
    { coeffs := List.replicate (2 ^ Δ) (-1 : ℤ)
      rhs := -(k : ℤ) }
  { numVars := 2 ^ Δ
    constraints := objIneq :: (edgeIneqs ++ upperIneqs ++ lowerIneqs) }

/-- The integer program `typeIPToIntegerProgram H k` has exactly `2^Δ` variables
(`main.tex:569, 597`). -/
theorem typeIPToIntegerProgram_numVars {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (k : ℕ) :
    (typeIPToIntegerProgram H k).numVars = 2 ^ Δ := by
  rfl

/-- Exact feasibility equivalence between `typeIPToIntegerProgram H k` (in
`Cslib.Complexity.IntegerProgram.Feasible`) and `k ≤ H.optCard` (`main.tex:569, 585-597`). -/
theorem typeIPToIntegerProgram_feasible_iff {Δ : ℕ} (H : GMISInstance V (Fin Δ)) (k : ℕ) :
    typeIPToIntegerProgram H k ∈ Cslib.Complexity.IntegerProgram.Feasible ↔ k ≤ H.optCard := by
  let eFin : Finset (Fin Δ) ≃ Fin (2 ^ Δ) :=
    (Fintype.equivFin (Finset (Fin Δ))).trans (finCongr (by simp))
  have hget_map : ∀ (f : Fin (2 ^ Δ) → ℤ) (j : Fin (2 ^ Δ)),
      ((List.finRange (2 ^ Δ)).map f).getD j.1 0 = f j := by
    intro f j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.2]),
      List.getElem_map, List.getElem_finRange]
    rfl
  have hget_rep : ∀ (c : ℤ) (j : Fin (2 ^ Δ)),
      (List.replicate (2 ^ Δ) c).getD j.1 0 = c := by
    intro c j
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [j.2]
  have hunit_sum : ∀ (x : Fin (2 ^ Δ) → ℤ) (j : Fin (2 ^ Δ)) (c : ℤ),
      (∑ j' : Fin (2 ^ Δ), (if j' = j then c else 0) * x j') = c * x j := by
    intro x j c
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  change (∃ x : Fin (2 ^ Δ) → ℤ, ∀ c ∈ (typeIPToIntegerProgram H k).constraints,
      ∑ j : Fin (2 ^ Δ), c.coeffs.getD j.1 0 * x j ≤ c.rhs) ↔ k ≤ H.optCard
  constructor
  · rintro ⟨x, hx⟩
    have hx_obj : ∑ j : Fin (2 ^ Δ), (List.replicate (2 ^ Δ) (-1 : ℤ)).getD j.1 0 * x j ≤
        -(k : ℤ) :=
      hx _ (List.mem_cons_self)
    have hx_edge : ∀ e : Fin Δ,
        ∑ j : Fin (2 ^ Δ), (if e ∈ eFin.symm j then (1 : ℤ) else 0) * x j ≤ (H.quota e : ℤ) := by
      intro e
      let ineq : Cslib.Complexity.IntegerProgram.Inequality :=
        { coeffs := (List.finRange (2 ^ Δ)).map fun j =>
            if e ∈ eFin.symm j then (1 : ℤ) else 0
          rhs := (H.quota e : ℤ) }
      have hmem : ineq ∈ (typeIPToIntegerProgram H k).constraints := by
        simp only [typeIPToIntegerProgram, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl (Or.inl ⟨e, List.mem_finRange e, rfl⟩))
      simpa only [ineq, hget_map] using hx _ hmem
    have hx_upper : ∀ j : Fin (2 ^ Δ), x j ≤ ((typeBucket H (eFin.symm j)).card : ℤ) := by
      intro j
      let ineq : Cslib.Complexity.IntegerProgram.Inequality :=
        { coeffs := (List.finRange (2 ^ Δ)).map fun j' => if j' = j then (1 : ℤ) else 0
          rhs := ((typeBucket H (eFin.symm j)).card : ℤ) }
      have hmem : ineq ∈ (typeIPToIntegerProgram H k).constraints := by
        simp only [typeIPToIntegerProgram, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨j, List.mem_finRange j, rfl⟩))
      have h := hx _ hmem
      simp only [ineq, hget_map, hunit_sum, one_mul] at h
      exact h
    have hx_nonneg : ∀ j : Fin (2 ^ Δ), 0 ≤ x j := by
      intro j
      let ineq : Cslib.Complexity.IntegerProgram.Inequality :=
        { coeffs := (List.finRange (2 ^ Δ)).map fun j' => if j' = j then (-1 : ℤ) else 0
          rhs := (0 : ℤ) }
      have hmem : ineq ∈ (typeIPToIntegerProgram H k).constraints := by
        simp only [typeIPToIntegerProgram, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨j, List.mem_finRange j, rfl⟩)
      have h := hx _ hmem
      simp only [ineq, hget_map, hunit_sum, neg_mul, one_mul] at h
      linarith
    let xN : Finset (Fin Δ) → ℕ := fun S => (x (eFin S)).toNat
    have hxN_cast : ∀ S : Finset (Fin Δ), (xN S : ℤ) = x (eFin S) :=
      fun S => Int.toNat_of_nonneg (hx_nonneg (eFin S))
    have hxN_feas : TypeIPFeasible H xN := by
      refine ⟨fun e => ?_, fun S => ?_⟩
      · have hle := hx_edge e
        have hsum_eq :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S), (xN S : ℤ)) =
              ∑ j : Fin (2 ^ Δ), (if e ∈ eFin.symm j then (1 : ℤ) else 0) * x j := by
          have hstep : ∑ j : Fin (2 ^ Δ), (if e ∈ eFin.symm j then (1 : ℤ) else 0) * x j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ Δ) => e ∈ eFin.symm j), x j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
          rw [hstep]
          refine Finset.sum_bij (fun S _ => eFin S) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hS ⊢
            exact hS
          · intro S₁ _ S₂ _ h; exact eFin.injective h
          · intro j hj
            refine ⟨eFin.symm j, ?_, eFin.apply_symm_apply j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro S _; exact hxN_cast S
        have hle' : ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S), xN S : ℕ) : ℤ) ≤
            (H.quota e : ℤ) := by
          rw [Nat.cast_sum, hsum_eq]; exact hle
        exact_mod_cast hle'
      · have hle : (xN S : ℤ) ≤ ((typeBucket H S).card : ℤ) := by
          rw [hxN_cast S]
          simpa only [Equiv.symm_apply_apply] using hx_upper (eFin S)
        exact_mod_cast hle
    obtain ⟨hMfeas, hMcard⟩ := (typeIP_equiv_gmis H).2 xN hxN_feas
    have hk_le : k ≤ ∑ S : Finset (Fin Δ), xN S := by
      simp only [hget_rep, neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hx_obj
      have hsum_eq : ((∑ S : Finset (Fin Δ), xN S : ℕ) : ℤ) = ∑ j : Fin (2 ^ Δ), x j := by
        rw [Nat.cast_sum]
        refine Finset.sum_bij (fun S _ => eFin S) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eFin.injective h)
          (fun j _ => ⟨eFin.symm j, Finset.mem_univ _, eFin.apply_symm_apply j⟩)
          (fun S _ => hxN_cast S)
      have hle' : (k : ℤ) ≤ ((∑ S : Finset (Fin Δ), xN S : ℕ) : ℤ) := by
        rw [hsum_eq]; exact hx_obj
      exact_mod_cast hle'
    exact hk_le.trans (hMcard ▸ H.card_le_optCard hMfeas)
  · intro hk
    obtain ⟨M, hMfeas, hMcard⟩ := H.exists_isFeasible_card_eq_optCard
    obtain ⟨hxN_feas, hxN_sum⟩ := (typeIP_equiv_gmis H).1 M hMfeas
    let xN : Finset (Fin Δ) → ℕ := fun S => (M ∩ typeBucket H S).card
    refine ⟨fun j => (xN (eFin.symm j) : ℤ), fun c hc => ?_⟩
    simp only [typeIPToIntegerProgram, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with rfl | ((⟨e, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩)
    · simp only [hget_rep, neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      have hsum_eq : ∑ j : Fin (2 ^ Δ), (xN (eFin.symm j) : ℤ) =
          ((∑ S : Finset (Fin Δ), xN S : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_bij (fun j _ => eFin.symm j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eFin.symm.injective h)
          (fun S _ => ⟨eFin S, Finset.mem_univ _, eFin.symm_apply_apply S⟩)
          (fun _ _ => rfl)
      rw [hsum_eq, hxN_sum, hMcard]
      exact_mod_cast hk
    · simp only [hget_map]
      have hsum_eq :
          ∑ j : Fin (2 ^ Δ), (if e ∈ eFin.symm j then (1 : ℤ) else 0) * (xN (eFin.symm j) : ℤ) =
            ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin Δ) => e ∈ S), xN S : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        have hstep :
            ∑ j : Fin (2 ^ Δ), (if e ∈ eFin.symm j then (1 : ℤ) else 0) * (xN (eFin.symm j) : ℤ) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ Δ) => e ∈ eFin.symm j),
                (xN (eFin.symm j) : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [hstep]
        refine Finset.sum_bij (fun j _ => eFin.symm j) ?_
          (fun _ _ _ _ h => eFin.symm.injective h) ?_ (fun _ _ => rfl)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro S hS
          refine ⟨eFin S, ?_, eFin.symm_apply_apply S⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hS ⊢
          exact hS
      rw [hsum_eq]
      exact_mod_cast hxN_feas.1 e
    · simp only [hget_map, hunit_sum, one_mul]
      exact_mod_cast hxN_feas.2 (eFin.symm j)
    · simp only [hget_map, hunit_sum, neg_mul, one_mul, neg_nonpos]
      exact Nat.cast_nonneg _

/-- **Counterexample to the literal binary constraint `x_S ∈ {0, 1}` in `main.tex:594`**:
with 2 items (`Fin 2`) in a single class (`Fin 1`) of quota `2`, the CMM optimum is `2`, while
every feasible type vector restricted to `x_S ∈ {0, 1}` has objective at most `1 < 2`. -/
theorem typeIP_zero_one_counterexample :
    ∃ (H : GMISInstance (Fin 2) (Fin 1)),
      H.optCard = 2 ∧
      ∀ x : Finset (Fin 1) → ℕ, TypeIPFeasible H x → (∀ S, x S ≤ 1) →
        ∑ S : Finset (Fin 1), x S ≤ 1 := by
  let H : GMISInstance (Fin 2) (Fin 1) :=
    { edge := fun _ => Finset.univ
      quota := fun _ => 2 }
  refine ⟨H, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · obtain ⟨T, _, hT⟩ := H.exists_isFeasible_card_eq_optCard
      rw [← hT]
      exact (Finset.card_le_univ T).trans (by simp)
    · have hall : H.IsFeasible Finset.univ := by
        rw [GMISInstance.isFeasible_iff]
        intro i
        simp [H]
      simpa using H.card_le_optCard hall
  · intro x hx h01
    have hempty : (typeBucket H ∅).card = 0 := by
      have h0 : typeBucket H ∅ = ∅ := by
        ext v
        simp only [mem_typeBucket_iff, Finset.notMem_empty, false_implies, iff_false]
        rintro ⟨_, h2⟩
        exact h2 0 not_false (by simp [H])
      simp [h0]
    have hxempty : x ∅ = 0 := Nat.eq_zero_of_le_zero (hempty ▸ hx.2 ∅)
    have huniv_eq : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right
        ext i
        simp [Fin.eq_zero i, h0]
      · left
        ext i
        simp [Fin.eq_zero i, h0]
    have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by
      intro h
      have : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) := h ▸ Finset.mem_univ 0
      exact Finset.notMem_empty 0 this
    rw [huniv_eq, Finset.sum_pair hne, hxempty, zero_add]
    exact h01 Finset.univ

/-! ### Exact Type-Box Solver and Constant-Class Polynomial-Time Results -/

/-- The finite search box `∏_S {0, …, |typeBucket H S|}` of candidate type vectors for a
`Δ`-class single-platform instance. -/
def typeBox {Δ : ℕ} (H : GMISInstance V (Fin Δ)) : Finset (Finset (Fin Δ) → ℕ) :=
  Fintype.piFinset (fun S => Finset.range ((typeBucket H S).card + 1))

/-- Cardinality of the type search box is bounded by `(|V| + 1) ^ (2^Δ)`, which is polynomial in
`n = |V|` for every fixed constant `Δ` (`main.tex:282`). -/
theorem card_typeBox_le {Δ : ℕ} (H : GMISInstance V (Fin Δ)) :
    (typeBox H).card ≤ (Fintype.card V + 1) ^ (2 ^ Δ) := by
  rw [typeBox, Fintype.card_piFinset]
  calc ∏ S : Finset (Fin Δ), (Finset.range ((typeBucket H S).card + 1)).card
      = ∏ S : Finset (Fin Δ), ((typeBucket H S).card + 1) := by simp
    _ ≤ ∏ _S : Finset (Fin Δ), (Fintype.card V + 1) := by
        refine Finset.prod_le_prod fun S _ => ?_
        exact Nat.add_le_add_right (Finset.card_le_univ _) 1
    _ = (Fintype.card V + 1) ^ (2 ^ Δ) := by
        simp [Finset.prod_const]

/-- Exact solver for `Δ`-class GMIS / single-platform CMM searching the finite type box
`typeBox H` (`≤ (n + 1) ^ (2^Δ)` candidates). -/
noncomputable def solveTypeIP {Δ : ℕ} (H : GMISInstance V (Fin Δ)) : Finset V := by
  classical
  let feas := (typeBox H).filter (fun x => TypeIPFeasible H x)
  have hne : feas.Nonempty := by
    refine ⟨fun _ => 0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [typeBox, Fintype.mem_piFinset]
      intro S
      exact Finset.mem_range.mpr (Nat.succ_pos _)
    · exact ⟨fun _ => by simp, fun _ => Nat.zero_le _⟩
  exact matchingOfTypeVector H (feas.exists_max_image (fun x => ∑ S, x S) hne).choose

/-- Exact optimality of `solveTypeIP H` (`main.tex:282, 569`). -/
theorem solveTypeIP_optimal {Δ : ℕ} (H : GMISInstance V (Fin Δ)) :
    H.IsFeasible (solveTypeIP H) ∧ (solveTypeIP H).card = H.optCard := by
  classical
  let feas := (typeBox H).filter (fun x => TypeIPFeasible H x)
  have hne : feas.Nonempty := by
    refine ⟨fun _ => 0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [typeBox, Fintype.mem_piFinset]
      intro S
      exact Finset.mem_range.mpr (Nat.succ_pos _)
    · exact ⟨fun _ => by simp, fun _ => Nat.zero_le _⟩
  let xstar := (feas.exists_max_image (fun x => ∑ S, x S) hne).choose
  have hxstar_spec := (feas.exists_max_image (fun x => ∑ S, x S) hne).choose_spec
  have hxstar_feas : TypeIPFeasible H xstar := (Finset.mem_filter.mp hxstar_spec.1).2
  have hsol : solveTypeIP H = matchingOfTypeVector H xstar := rfl
  obtain ⟨hMfeas, hMcard⟩ := (typeIP_equiv_gmis H).2 xstar hxstar_feas
  refine ⟨hsol ▸ hMfeas, le_antisymm (H.card_le_optCard (hsol ▸ hMfeas)) ?_⟩
  obtain ⟨OPT, hOPTfeas, hOPTcard⟩ := H.exists_isFeasible_card_eq_optCard
  obtain ⟨hxOPT_feas, hxOPT_sum⟩ := (typeIP_equiv_gmis H).1 OPT hOPTfeas
  let xOPT : Finset (Fin Δ) → ℕ := fun S => (OPT ∩ typeBucket H S).card
  have hxOPT_mem : xOPT ∈ feas := by
    refine Finset.mem_filter.mpr ⟨?_, hxOPT_feas⟩
    rw [typeBox, Fintype.mem_piFinset]
    intro S
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hxOPT_feas.2 S))
  have hle := hxstar_spec.2 xOPT hxOPT_mem
  rw [hsol, hMcard, ← hOPTcard, ← hxOPT_sum]
  exact hle

/-- Single-platform GMIS representation of platform `p` restricted to `avail` in a Many-to-One
CMM instance, with `Δ + 1` hyperedges (`1` overall quota + `Δ` class quotas). -/
def platformRestrictedGMIS {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) (avail : Finset A) :
    GMISInstance {a : A // a ∈ avail ∩ I.platformNeighbors p}
      (Fin ((I.platformClasses p).length + 1)) where
  edge idx :=
    if h : idx.1 < (I.platformClasses p).length then
      ((I.platformClasses p)[idx.1].members).subtype (· ∈ avail ∩ I.platformNeighbors p)
    else Finset.univ
  quota idx :=
    if h : idx.1 < (I.platformClasses p).length then (I.platformClasses p)[idx.1].quota
    else I.platformQuota p

theorem isFeasible_platformRestrictedGMIS_iff {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) (avail : Finset A)
    (S : Finset {a : A // a ∈ avail ∩ I.platformNeighbors p}) :
    (platformRestrictedGMIS I p avail).IsFeasible S ↔
      IsSinglePlatformFeasible I p avail (S.map (Function.Embedding.subtype _)) := by
  let M := S.map (Function.Embedding.subtype _)
  have hMsub : M ⊆ avail ∩ I.platformNeighbors p := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.2
  have hcard_c : ∀ (k : ℕ) (hk : k < (I.platformClasses p).length),
      (S ∩ ((I.platformClasses p)[k].members).subtype (· ∈ avail ∩ I.platformNeighbors p)).card =
        (M ∩ (I.platformClasses p)[k].members).card := by
    intro k hk
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext a
    simp only [M, Finset.mem_map, Finset.mem_inter, Finset.mem_subtype,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, hx, ⟨hxS, hxc⟩, h⟩ => h ▸ ⟨⟨x, hx, hxS, rfl⟩, hxc⟩,
      fun ⟨⟨x, hx, hxS, h⟩, hxc⟩ => ⟨x, hx, ⟨hxS, h.symm ▸ hxc⟩, h⟩⟩
  rw [GMISInstance.isFeasible_iff, isSinglePlatformFeasible_iff]
  constructor
  · intro hS
    refine ⟨hMsub.trans Finset.inter_subset_left, hMsub.trans Finset.inter_subset_right, ?_, ?_⟩
    · have hq := hS ⟨(I.platformClasses p).length, Nat.lt_succ_self _⟩
      simp only [platformRestrictedGMIS, lt_irrefl, ↓reduceDIte, Finset.inter_univ] at hq
      simpa only [M, Finset.card_map] using hq
    · intro c hcm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
      have hq := hS ⟨k, Nat.lt_succ_of_lt hk⟩
      simp only [platformRestrictedGMIS, hk, ↓reduceDIte] at hq
      rwa [← hcard_c k hk]
  · rintro ⟨_, _, hq, hc⟩ idx
    simp only [platformRestrictedGMIS]
    split_ifs with hk
    · rw [hcard_c idx.1 hk]
      exact hc _ (List.getElem_mem hk)
    · rw [Finset.inter_univ]
      simpa only [M, Finset.card_map] using hq

/-- Exact single-platform solver via `solveTypeIP` on `platformRestrictedGMIS`. -/
noncomputable def exactSinglePlatformAlg {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) (avail : Finset A) : Finset A :=
  (solveTypeIP (platformRestrictedGMIS I p avail)).map (Function.Embedding.subtype _)

theorem exactSinglePlatformAlg_spec {A P : Type*} [DecidableEq A] [DecidableEq P]
    (I : ManyToOneCMM A P) (p : P) (avail : Finset A) :
    IsSinglePlatformFeasible I p avail (exactSinglePlatformAlg I p avail) ∧
      ∀ S : Finset A, IsSinglePlatformFeasible I p avail S →
        S.card ≤ (exactSinglePlatformAlg I p avail).card := by
  have hopt := solveTypeIP_optimal (platformRestrictedGMIS I p avail)
  refine ⟨(isFeasible_platformRestrictedGMIS_iff I p avail _).mp hopt.1, fun S hS => ?_⟩
  let S' : Finset {a : A // a ∈ avail ∩ I.platformNeighbors p} :=
    S.subtype (· ∈ avail ∩ I.platformNeighbors p)
  have hS'map : S'.map (Function.Embedding.subtype _) = S := by
    ext a
    simp only [S', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨x, _, hx, h⟩ => h ▸ hx,
      fun ha => ⟨a, Finset.mem_inter.mpr ⟨hS.1 ha, hS.2.1 ha⟩, ha, rfl⟩⟩
  have hS'feas : (platformRestrictedGMIS I p avail).IsFeasible S' :=
    (isFeasible_platformRestrictedGMIS_iff I p avail S').mpr (hS'map ▸ hS)
  have hle := (platformRestrictedGMIS I p avail).card_le_optCard hS'feas
  have hS'card : S'.card = S.card := by rw [← hS'map, Finset.card_map]
  have halg_card : (exactSinglePlatformAlg I p avail).card =
      (solveTypeIP (platformRestrictedGMIS I p avail)).card := Finset.card_map _
  omega

/-- **Theorem 1 (part 2) & Theorem 6 (`\label{thm:constant-classes}`, `main.tex:283, 569`)**:
for an arbitrary number of platforms
each having at most `Δ` classes, combining the single-platform `2^(Δ+1)`-variable Type IP solver
with Lemma 2 yields a feasible Many-to-One matching achieving a `1 / 2` approximation, with each
platform's search box of size at most `(|A| + 1) ^ (2 ^ (Δ + 1))` (polynomial in `|A|` for
constant `Δ`). -/
theorem thm_constant_classes_half_approx {A P : Type*} [DecidableEq A] [DecidableEq P] [Fintype A]
    (I : ManyToOneCMM A P) {Δ : ℕ} (hΔ : ∀ p : P, (I.platformClasses p).length ≤ Δ)
    {ps : List P} (hnd : ps.Nodup) (hcov : ∀ p : P, p ∈ ps) :
    let M := sequentialMultiPlatform (exactSinglePlatformAlg I) ps
    I.IsFeasible M ∧
      (1 / 2 : ℝ) * (I.optCard : ℝ) ≤ (M.card : ℝ) ∧
      ∀ p : P, ∀ avail : Finset A,
        (typeBox (platformRestrictedGMIS I p avail)).card ≤
          (Fintype.card A + 1) ^ (2 ^ (Δ + 1)) := by
  have hhalf := lemma_single_to_mul_platform I (exactSinglePlatformAlg I) (α := 1)
    (by norm_num)
    (fun p avail => (exactSinglePlatformAlg_spec I p avail).1)
    (fun p avail S hS => by
      simpa only [one_mul] using
        (Nat.cast_le (α := ℝ)).mpr ((exactSinglePlatformAlg_spec I p avail).2 S hS))
    hnd hcov
  refine ⟨hhalf.1, ?_, fun p avail => ?_⟩
  · norm_num at hhalf
    exact hhalf.2
  · have hbox := card_typeBox_le (platformRestrictedGMIS I p avail)
    have hcard_sub : Fintype.card {a : A // a ∈ avail ∩ I.platformNeighbors p} ≤
        Fintype.card A := by
      simpa only [Fintype.card_coe] using Finset.card_le_univ (avail ∩ I.platformNeighbors p)
    have hpow1 : (Fintype.card {a : A // a ∈ avail ∩ I.platformNeighbors p} + 1) ^
        (2 ^ ((I.platformClasses p).length + 1)) ≤
        (Fintype.card A + 1) ^ (2 ^ ((I.platformClasses p).length + 1)) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hcard_sub 1) _
    have hpow2 : (Fintype.card A + 1) ^ (2 ^ ((I.platformClasses p).length + 1)) ≤
        (Fintype.card A + 1) ^ (2 ^ (Δ + 1)) :=
      Nat.pow_le_pow_right (Nat.succ_pos _)
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hΔ p) 1))
    exact hbox.trans (hpow1.trans hpow2)

/-! ### Constant Number of Platforms and Constant Number of Classes (`main.tex:282, 597`) -/

/-- Global type of an item `a : A` across `k` platforms each with at most `Δ` classes: for each
platform `p : Fin k`, records whether `(a, p) ∈ I.edges` together with membership in each class
of `p`. -/
def globalItemType {A : Type*} [DecidableEq A] {k Δ : ℕ} (I : ManyToOneCMM A (Fin k))
    (a : A) : Fin k → Bool × (Fin Δ → Bool) :=
  fun p =>
    (decide ((a, p) ∈ I.edges),
      fun r => if h : r.1 < (I.platformClasses p).length then
        decide (a ∈ ((I.platformClasses p)[r.1]).members)
      else false)

/-- Global type bucket of all items sharing global type `t`. -/
def globalTypeBucket {A : Type*} [DecidableEq A] [Fintype A] {k Δ : ℕ}
    (I : ManyToOneCMM A (Fin k)) (t : Fin k → Bool × (Fin Δ → Bool)) : Finset A :=
  Finset.univ.filter (fun a => globalItemType I a = t)

/-- Feasibility of a multi-platform type-assignment integer vector `x t p : ℕ` (number of items of
global type `t` matched to platform `p`) (`main.tex:597`). -/
def MultiPlatformTypeIPFeasible {A : Type*} [DecidableEq A] [Fintype A] {k Δ : ℕ}
    (I : ManyToOneCMM A (Fin k))
    (x : (Fin k → Bool × (Fin Δ → Bool)) → Fin k → ℕ) : Prop :=
  (∀ t p, (t p).1 = false → x t p = 0) ∧
  (∀ t, ∑ p : Fin k, x t p ≤ (globalTypeBucket I t).card) ∧
  (∀ p : Fin k, ∑ t, x t p ≤ I.platformQuota p) ∧
  (∀ (p : Fin k) (r : Fin (I.platformClasses p).length) (hr : r.1 < Δ),
    ∑ t ∈ Finset.univ.filter (fun t => (t p).2 ⟨r.1, hr⟩ = true), x t p ≤
      ((I.platformClasses p)[r]).quota)

theorem multiPlatformTypeIPFeasible_iff {A : Type*} [DecidableEq A] [Fintype A] {k Δ : ℕ}
    {I : ManyToOneCMM A (Fin k)} {x : (Fin k → Bool × (Fin Δ → Bool)) → Fin k → ℕ} :
    MultiPlatformTypeIPFeasible I x ↔
      (∀ t p, (t p).1 = false → x t p = 0) ∧
      (∀ t, ∑ p : Fin k, x t p ≤ (globalTypeBucket I t).card) ∧
      (∀ p : Fin k, ∑ t, x t p ≤ I.platformQuota p) ∧
      (∀ (p : Fin k) (r : Fin (I.platformClasses p).length) (hr : r.1 < Δ),
        ∑ t ∈ Finset.univ.filter (fun t => (t p).2 ⟨r.1, hr⟩ = true), x t p ≤
          ((I.platformClasses p)[r]).quota) :=
  Iff.rfl

/-- Partition a duplicate-free list into consecutive slices of specified lengths indexed by
`Fin k`. -/
def takeSlices {A : Type*} : {k : ℕ} → (Fin k → ℕ) → List A → Fin k → List A
  | 0, _, _, p => Fin.elim0 p
  | _ + 1, sz, l, p =>
    Fin.cases (l.take (sz 0))
      (fun q => takeSlices (fun i => sz i.succ) (l.drop (sz 0)) q) p

private theorem takeSlices_spec {A : Type*} :
    ∀ {k : ℕ} (sz : Fin k → ℕ) (l : List A),
      l.Nodup → ∑ p : Fin k, sz p ≤ l.length →
      (∀ p, (takeSlices sz l p).Nodup) ∧
      (∀ p, (takeSlices sz l p).length = sz p) ∧
      (∀ p, ∀ a ∈ takeSlices sz l p, a ∈ l) ∧
      (∀ p q : Fin k, p ≠ q → ∀ a, a ∈ takeSlices sz l p → a ∉ takeSlices sz l q)
  | 0, _, _, _, _ =>
    ⟨fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
  | m + 1, sz, l, hnd, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    have h0le : sz 0 ≤ l.length := by omega
    have hdrople : ∑ i : Fin m, sz i.succ ≤ (l.drop (sz 0)).length := by
      rw [List.length_drop]; omega
    have hnd_take : (l.take (sz 0)).Nodup := hnd.sublist (List.take_sublist _ _)
    have hnd_drop : (l.drop (sz 0)).Nodup := hnd.sublist (List.drop_sublist _ _)
    have hdisj_td : ∀ a, a ∈ l.take (sz 0) → a ∉ l.drop (sz 0) := by
      intro a ha1 ha2
      have happ : l.take (sz 0) ++ l.drop (sz 0) = l := List.take_append_drop _ _
      rw [← happ, List.nodup_append] at hnd
      exact hnd.2.2 a ha1 a ha2 rfl
    obtain ⟨hnd', hlen', hmem', hdisj'⟩ :=
      takeSlices_spec (fun i => sz i.succ) (l.drop (sz 0)) hnd_drop hdrople
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p; refine Fin.cases hnd_take hnd' p
    · intro p
      refine Fin.cases ?_ hlen' p
      simp [takeSlices, List.length_take, Nat.min_eq_left h0le]
    · intro p a ha
      refine Fin.cases (fun ha' => List.mem_of_mem_take ha')
        (fun q ha' => List.mem_of_mem_drop (hmem' q a ha')) p ha
    · intro p q hpq a hap haq
      refine Fin.cases (motive := fun p => p ≠ q → a ∈ takeSlices sz l p → a ∉ takeSlices sz l q)
        (fun h0q ha0 => Fin.cases (fun h => absurd rfl h)
          (fun q' _ haq' => hdisj_td a ha0 (hmem' q' a haq')) q h0q)
        (fun p' hp'q hap' => Fin.cases (fun _ ha0 => hdisj_td a ha0 (hmem' p' a hap'))
          (fun q' hpq' haq' => hdisj' p' q' (fun h => hpq' (congrArg Fin.succ h)) a hap' haq')
          q hp'q)
        p hpq hap haq

/-- **Theorem 1 (part 1)** (`\label{thm:constant-classes}`, `main.tex:282, 597`): when there is a
constant number `k = |P|` of platforms each with at most `Δ` classes, Many-to-One CMM is
equivalently represented by a multi-platform type IP with `k · 2 ^ (k · (Δ + 1))` nonnegative
integer variables bounded by `n = |A|`, yielding an exact solver over a search box of size at most
`(n + 1) ^ (k · 2 ^ (k · (Δ + 1)))` (polynomial in `n` for fixed constants `k` and `Δ`). -/
theorem thm_constant_classes_exact {A : Type*} [DecidableEq A] [Fintype A] {k Δ : ℕ}
    (I : ManyToOneCMM A (Fin k)) (hΔ : ∀ p : Fin k, (I.platformClasses p).length ≤ Δ) :
    let T := Fin k → Bool × (Fin Δ → Bool)
    Fintype.card (T × Fin k) = k * 2 ^ (k * (Δ + 1)) ∧
    (∃ box : Finset (T → Fin k → ℕ),
      box.card ≤ (Fintype.card A + 1) ^ (k * 2 ^ (k * (Δ + 1))) ∧
      (∀ x ∈ box, MultiPlatformTypeIPFeasible I x →
        ∃ M : Finset (A × Fin k), I.IsFeasible M ∧ M.card = ∑ t, ∑ p, x t p) ∧
      ∃ xstar ∈ box, MultiPlatformTypeIPFeasible I xstar ∧
        ∑ t, ∑ p, xstar t p = I.optCard) := by
  classical
  let T := Fin k → Bool × (Fin Δ → Bool)
  have hTcard : Fintype.card T = 2 ^ (k * (Δ + 1)) := by
    simp only [T, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_succ', ← pow_mul, Nat.mul_comm (Δ + 1) k]
  have hvarcard : Fintype.card (T × Fin k) = k * 2 ^ (k * (Δ + 1)) := by
    rw [Fintype.card_prod, hTcard, Fintype.card_fin, Nat.mul_comm]
  refine ⟨hvarcard, ?_⟩
  let box : Finset (T → Fin k → ℕ) :=
    Fintype.piFinset fun t => Fintype.piFinset fun _p =>
      Finset.range ((globalTypeBucket I t).card + 1)
  have hbox_card : box.card ≤ (Fintype.card A + 1) ^ (k * 2 ^ (k * (Δ + 1))) := by
    rw [Fintype.card_piFinset]
    calc ∏ t : T, (Fintype.piFinset fun _p : Fin k =>
            Finset.range ((globalTypeBucket I t).card + 1)).card
        = ∏ t : T, ((globalTypeBucket I t).card + 1) ^ k := by
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [Fintype.card_piFinset]
          simp [Finset.prod_const]
      _ ≤ ∏ _t : T, (Fintype.card A + 1) ^ k := by
          refine Finset.prod_le_prod fun t _ => ?_
          exact Nat.pow_le_pow_left (Nat.add_le_add_right (Finset.card_le_univ _) 1) k
      _ = ((Fintype.card A + 1) ^ k) ^ Fintype.card T := by simp [Finset.prod_const]
      _ = (Fintype.card A + 1) ^ (k * 2 ^ (k * (Δ + 1))) := by
          rw [← pow_mul, hTcard]
  refine ⟨box, hbox_card, ?_, ?_⟩
  · -- Soundness: every feasible x ∈ box reconstructs a feasible matching of size ∑ t, ∑ p, x t p
    intro x _hxbox hx
    let slices : T → Fin k → Finset A :=
      fun t p => (takeSlices (x t) (globalTypeBucket I t).toList p).toFinset
    let M : Finset (A × Fin k) :=
      Finset.univ.biUnion fun t : T =>
        Finset.univ.biUnion fun p : Fin k => (slices t p).image (fun a => (a, p))
    have hsl : ∀ t : T,
        (∀ p, (slices t p).card = x t p) ∧
        (∀ p, slices t p ⊆ globalTypeBucket I t) ∧
        (∀ p q : Fin k, p ≠ q → Disjoint (slices t p) (slices t q)) := by
      intro t
      have hlen : ∑ p : Fin k, x t p ≤ (globalTypeBucket I t).toList.length := by
        rw [Finset.length_toList]; exact hx.2.1 t
      obtain ⟨hnd, hl, hm, hd⟩ := takeSlices_spec (x t) _ (Finset.nodup_toList _) hlen
      refine ⟨fun p => by rw [List.toFinset_card_of_nodup (hnd p), hl p],
        fun p a ha => Finset.mem_toList.mp (hm p a (List.mem_toFinset.mp ha)),
        fun p q hpq => Finset.disjoint_left.mpr fun a ha1 ha2 =>
          hd p q hpq a (List.mem_toFinset.mp ha1) (List.mem_toFinset.mp ha2)⟩
    have hdisj_bucket : ∀ t₁ t₂ : T, t₁ ≠ t₂ →
        Disjoint (globalTypeBucket I t₁) (globalTypeBucket I t₂) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    have hMmem : ∀ a p, (a, p) ∈ M ↔ a ∈ slices (globalItemType I a) p := by
      intro a p
      simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨t, p', a', ha', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have ht : globalItemType I a' = t := (Finset.mem_filter.mp ((hsl t).2.1 p' ha')).2
        rwa [ht]
      · intro ha
        exact ⟨globalItemType I a, p, a, ha, rfl⟩
    have hMfeas : I.IsFeasible M := by
      rw [ManyToOneCMM.isFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        rcases e with ⟨a, p⟩
        have ha := (hMmem a p).mp he
        by_contra hnot
        have hfalse : (globalItemType (Δ := Δ) I a p).1 = false := by
          simp [globalItemType, hnot]
        have hx0 := hx.1 (globalItemType I a) p hfalse
        have hcard0 : (slices (globalItemType I a) p).card = 0 := by rw [(hsl _).1 p, hx0]
        exact Finset.notMem_empty a (Finset.card_eq_zero.mp hcard0 ▸ ha)
      · intro a
        by_cases hne : (ManyToOneCMM.matchedPlatforms M a).Nonempty
        · obtain ⟨p, hp⟩ := hne
          have hsub : ManyToOneCMM.matchedPlatforms M a ⊆ {p} := by
            intro q hq
            rw [Finset.mem_singleton]
            by_contra hqp
            exact Finset.disjoint_left.mp ((hsl (globalItemType I a)).2.2 q p hqp)
              ((hMmem a q).mp (ManyToOneCMM.mem_matchedPlatforms.mp hq))
              ((hMmem a p).mp (ManyToOneCMM.mem_matchedPlatforms.mp hp))
          exact (Finset.card_le_card hsub).trans (by simp)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      · intro p
        have hmi : ManyToOneCMM.matchedItems M p = Finset.univ.biUnion (fun t => slices t p) := by
          ext a
          simp only [ManyToOneCMM.mem_matchedItems, hMmem, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          exact ⟨fun ha => ⟨globalItemType I a, ha⟩, fun ⟨t, hat⟩ => by
            have ht : globalItemType I a = t := (Finset.mem_filter.mp ((hsl t).2.1 p hat)).2
            rwa [ht]⟩
        rw [hmi, Finset.card_biUnion (fun t₁ _ t₂ _ hne =>
          (hdisj_bucket t₁ t₂ hne).mono ((hsl t₁).2.1 p) ((hsl t₂).2.1 p))]
        simpa only [(hsl _).1 p] using hx.2.2.1 p
      · intro p c hcm
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hcm
        have hrΔ : r < Δ := lt_of_lt_of_le hr (hΔ p)
        have hinter : ManyToOneCMM.matchedItems M p ∩ ((I.platformClasses p)[r]).members =
            (Finset.univ.filter (fun t : T => (t p).2 ⟨r, hrΔ⟩ = true)).biUnion
              (fun t => slices t p) := by
          ext a
          simp only [Finset.mem_inter, ManyToOneCMM.mem_matchedItems, hMmem, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ha, hac⟩
            refine ⟨globalItemType I a, ?_, ha⟩
            simp [globalItemType, hr, hac]
          · rintro ⟨t, htc, hat⟩
            have ht : globalItemType I a = t := (Finset.mem_filter.mp ((hsl t).2.1 p hat)).2
            subst ht
            simp only [globalItemType, hr, ↓reduceDIte, decide_eq_true_eq] at htc
            exact ⟨hat, htc⟩
        rw [hinter, Finset.card_biUnion (fun t₁ _ t₂ _ hne =>
          (hdisj_bucket t₁ t₂ hne).mono ((hsl t₁).2.1 p) ((hsl t₂).2.1 p))]
        exact (Finset.sum_congr rfl fun t _ => (hsl t).1 p).trans_le (hx.2.2.2 p ⟨r, hr⟩ hrΔ)
    have hMcard : M.card = ∑ t : T, ∑ p : Fin k, x t p := by
      have hdisj_t : ∀ t₁ ∈ (Finset.univ : Finset T), ∀ t₂ ∈ (Finset.univ : Finset T),
          t₁ ≠ t₂ →
          Disjoint (Finset.univ.biUnion fun p : Fin k => (slices t₁ p).image (fun a => (a, p)))
            (Finset.univ.biUnion fun p : Fin k => (slices t₂ p).image (fun a => (a, p))) := by
        intro t₁ _ t₂ _ hne
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨p₁, _, he₁'⟩ := Finset.mem_biUnion.mp he₁
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he₁'
        obtain ⟨p₂, _, he₂'⟩ := Finset.mem_biUnion.mp he₂
        obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp he₂'
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Finset.disjoint_left.mp (hdisj_bucket t₁ t₂ hne)
          ((hsl t₁).2.1 p₂ ha₁) ((hsl t₂).2.1 p₂ ha₂)
      rw [Finset.card_biUnion hdisj_t]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdisj_p : ∀ p₁ ∈ (Finset.univ : Finset (Fin k)),
          ∀ p₂ ∈ (Finset.univ : Finset (Fin k)), p₁ ≠ p₂ →
          Disjoint ((slices t p₁).image (fun a => (a, p₁)))
            ((slices t p₂).image (fun a => (a, p₂))) := by
        intro p₁ _ p₂ _ hne
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp he₂
        exact hne (Prod.mk.inj heq).2.symm
      rw [Finset.card_biUnion hdisj_p]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), (hsl t).1 p]
    exact ⟨M, hMfeas, hMcard⟩
  · -- Completeness: an optimal matching induces a feasible vector xstar ∈ box attaining optCard
    obtain ⟨OPT, hOPTfeas, hOPTcard⟩ := I.exists_isFeasible_card_eq_optCard
    have hOPTm := ManyToOneCMM.isFeasible_iff.mp hOPTfeas
    let xstar : T → Fin k → ℕ :=
      fun t p => (ManyToOneCMM.matchedItems OPT p ∩ globalTypeBucket I t).card
    have hdisj_p : ∀ (t : T) (p₁ p₂ : Fin k), p₁ ≠ p₂ →
        Disjoint (ManyToOneCMM.matchedItems OPT p₁ ∩ globalTypeBucket I t)
          (ManyToOneCMM.matchedItems OPT p₂ ∩ globalTypeBucket I t) := by
      intro t p₁ p₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have hm₁ : p₁ ∈ ManyToOneCMM.matchedPlatforms OPT a :=
        ManyToOneCMM.mem_matchedPlatforms.mpr
          (ManyToOneCMM.mem_matchedItems.mp (Finset.mem_inter.mp ha₁).1)
      have hm₂ : p₂ ∈ ManyToOneCMM.matchedPlatforms OPT a :=
        ManyToOneCMM.mem_matchedPlatforms.mpr
          (ManyToOneCMM.mem_matchedItems.mp (Finset.mem_inter.mp ha₂).1)
      have hsub : ({p₁, p₂} : Finset (Fin k)) ⊆ ManyToOneCMM.matchedPlatforms OPT a := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hm₁
        · rw [Finset.mem_singleton.mp hq']; exact hm₂
      have hle := (Finset.card_le_card hsub).trans (hOPTm.2.1 a)
      rw [Finset.card_pair hne] at hle
      omega
    have hdisj_t : ∀ p (t₁ t₂ : T), t₁ ≠ t₂ →
        Disjoint (ManyToOneCMM.matchedItems OPT p ∩ globalTypeBucket I t₁)
          (ManyToOneCMM.matchedItems OPT p ∩ globalTypeBucket I t₂) := by
      intro p t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have h1 : globalItemType I a = t₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).2).2
      have h2 : globalItemType I a = t₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).2).2
      exact hne (h1.symm.trans h2)
    have hsum_t : ∀ t : T, ∑ p : Fin k, xstar t p ≤ (globalTypeBucket I t).card := by
      intro t
      rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj_p t p₁ p₂ hne)]
      refine Finset.card_le_card ?_
      intro a ha
      obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_inter.mp hap).2
    have hsum_p : ∀ p : Fin k, ∑ t : T, xstar t p = (ManyToOneCMM.matchedItems OPT p).card := by
      intro p
      rw [← Finset.card_biUnion (fun t₁ _ t₂ _ hne => hdisj_t p t₁ t₂ hne)]
      congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        globalTypeBucket, Finset.mem_filter]
      exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨globalItemType I a, ha, rfl⟩⟩
    have hxstar_box : xstar ∈ box := by
      rw [Fintype.mem_piFinset]
      intro t
      rw [Fintype.mem_piFinset]
      intro p
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right))
    have hxstar_feas : MultiPlatformTypeIPFeasible I xstar := by
      refine ⟨?_, hsum_t, fun p => by rw [hsum_p p]; exact hOPTm.2.2.1 p, ?_⟩
      · intro t p hfalse
        have hempty : ManyToOneCMM.matchedItems OPT p ∩ globalTypeBucket I t = ∅ := by
          ext a
          simp only [Finset.mem_inter, ManyToOneCMM.mem_matchedItems, globalTypeBucket,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hap, rfl⟩
          simp only [globalItemType, decide_eq_false_iff_not] at hfalse
          exact hfalse (hOPTm.1 hap)
        simp [xstar, hempty]
      · intro p r hrΔ
        rw [← Finset.card_biUnion (fun t₁ _ t₂ _ hne => hdisj_t p t₁ t₂ hne)]
        have hsub :
            (Finset.univ.filter (fun t : T => (t p).2 ⟨r.1, hrΔ⟩ = true)).biUnion
              (fun t => ManyToOneCMM.matchedItems OPT p ∩ globalTypeBucket I t) ⊆
              ManyToOneCMM.matchedItems OPT p ∩ ((I.platformClasses p)[r]).members := by
          intro a ha
          obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨haM, haB⟩ := Finset.mem_inter.mp hat
          have hteq : globalItemType I a = t := (Finset.mem_filter.mp haB).2
          have htc : (t p).2 ⟨r.1, hrΔ⟩ = true := (Finset.mem_filter.mp ht).2
          rw [← hteq] at htc
          simp only [globalItemType, r.2, ↓reduceDIte, decide_eq_true_eq] at htc
          exact Finset.mem_inter.mpr ⟨haM, htc⟩
        exact (Finset.card_le_card hsub).trans (hOPTm.2.2.2 p _ (List.getElem_mem r.2))
    have htotal : ∑ t : T, ∑ p : Fin k, xstar t p = I.optCard := by
      rw [Finset.sum_comm]
      simp only [hsum_p, ManyToOneCMM.card_matchedItems, ← hOPTcard]
      rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1
      ext e
      simp
    exact ⟨xstar, hxstar_box, hxstar_feas, htotal⟩

end ConstantClassesIP

end Papers.arxiv_2105_09522
