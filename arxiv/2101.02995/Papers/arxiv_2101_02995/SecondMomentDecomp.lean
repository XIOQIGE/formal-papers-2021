module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Papers.arxiv_2101_02995.AnalyticEstimates
public import Papers.arxiv_2101_02995.RandomSubgraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Second-Moment Decompositions for Cycle Blow-Up Subgraphs

Combinatorial decompositions for the second moments $\mathbb{E}[X^2]$ and $\mathbb{E}[Y^2]$ of
the derangement and permutation counts in the uniform $m$-arc random subgraph $G_{k,\ell}(m)$ of
the directed $\ell$-cycle blow-up $D_{k,\ell}$.

## Main declarations

- `unifExpect_derangementRV_sq_eq_decomp`: exact combinatorial decomposition of
  $\mathbb{E}[X^2]$ indexed by shared-arc totals $b$ and part compositions $v \in S_b$.
- `unifExpect_permRV_sq_le_decomp`: combinatorial upper bound on $\mathbb{E}[Y^2]$
  indexed by per-part fixed-point counts $(i, j)$, shared-arc totals $b$, and compositions
  $v \in S_b$.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`), Section 2.2.3:
  - `\label{eqn:EX2}` (lines 414–417): `unifExpect_derangementRV_sq_eq_decomp`.
  - `\label{eqn:EYsquared}` (lines 458–462): `unifExpect_permRV_sq_le_decomp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section SharedArcHelpers

private def sharedArcVerts (k ℓ : ℕ) (P P' : Equiv.Perm (Fin k × Fin ℓ))
    (c : Fin ℓ) : Finset (Fin k) :=
  Finset.univ.filter fun x ↦ P (x, c) ≠ (x, c) ∧ P' (x, c) = P (x, c)

private lemma mem_sharedArcVerts_iff {k ℓ : ℕ} {P P' : Equiv.Perm (Fin k × Fin ℓ)}
    {c : Fin ℓ} {x : Fin k} :
    x ∈ sharedArcVerts k ℓ P P' c ↔ P (x, c) ≠ (x, c) ∧ P' (x, c) = P (x, c) := by
  simp [sharedArcVerts]

private lemma sharedArcVerts_subset_sdiff_fixedInPart {k ℓ : ℕ}
    (P P' : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) :
    sharedArcVerts k ℓ P P' c ⊆ Finset.univ \ fixedInPart k ℓ P c := by
  intro x hx; rw [mem_sharedArcVerts_iff] at hx; simp [mem_fixedInPart_iff, hx.1]

private lemma disjoint_fixedInPart_sharedArcVerts {k ℓ : ℕ}
    (P P' : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) :
    Disjoint (fixedInPart k ℓ P' c) (sharedArcVerts k ℓ P P' c) := by
  rw [Finset.disjoint_left]; intro x hx' hx
  exact (mem_sharedArcVerts_iff.mp hx).1
    ((mem_sharedArcVerts_iff.mp hx).2.symm.trans (mem_fixedInPart_iff.mp hx'))

private lemma card_partArcs_inter_eq {k ℓ : ℕ} (P P' : Equiv.Perm (Fin k × Fin ℓ))
    (c : Fin ℓ) :
    (partArcs k ℓ P c ∩ partArcs k ℓ P' c).card = (sharedArcVerts k ℓ P P' c).card := by
  symm; refine Finset.card_bij (fun x _ ↦ ((x, c), P (x, c))) ?_ ?_ ?_
  · intro x hx; rw [mem_sharedArcVerts_iff] at hx
    rw [Finset.mem_inter, mem_partArcs_iff, mem_partArcs_iff, mem_permArcs_iff, mem_permArcs_iff]
    exact ⟨⟨⟨hx.1, rfl⟩, rfl⟩, ⟨by rw [hx.2]; exact hx.1, hx.2.symm⟩, rfl⟩
  · exact fun _ _ _ _ h ↦ congrArg (fun e ↦ e.1.1) h
  · intro e he
    rw [Finset.mem_inter, mem_partArcs_iff, mem_partArcs_iff,
      mem_permArcs_iff, mem_permArcs_iff] at he
    rcases he with ⟨⟨⟨hne, he2⟩, h1c⟩, ⟨⟨_, he2'⟩, _⟩⟩
    have he1 : e.1 = (e.1.1, c) := Prod.ext rfl h1c
    have hP : P (e.1.1, c) ≠ (e.1.1, c) := by rw [← he1]; exact hne
    have hEq : P' (e.1.1, c) = P (e.1.1, c) := by rw [← he1, ← he2, ← he2']
    exact ⟨e.1.1, mem_sharedArcVerts_iff.mpr ⟨hP, hEq⟩, Prod.ext he1.symm (by rw [← he1, he2])⟩

private lemma card_permArcs_inter_eq_sum {k ℓ : ℕ}
    (P P' : Equiv.Perm (Fin k × Fin ℓ)) :
    (permArcs P ∩ permArcs P').card = ∑ c : Fin ℓ, (sharedArcVerts k ℓ P P' c).card := by
  have hbi : permArcs P ∩ permArcs P' =
      Finset.univ.biUnion fun c : Fin ℓ ↦ partArcs k ℓ P c ∩ partArcs k ℓ P' c := by
    ext e; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_partArcs_iff]
    exact ⟨fun ⟨hP, hP'⟩ ↦ ⟨e.1.2, ⟨hP, rfl⟩, ⟨hP', rfl⟩⟩,
      fun ⟨_, ⟨hP, _⟩, ⟨hP', _⟩⟩ ↦ ⟨hP, hP'⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint
      (fun c ↦ partArcs k ℓ P c ∩ partArcs k ℓ P' c) := fun c hc d hd hcd ↦
    (pairwiseDisjoint_partArcs k ℓ P hc hd hcd).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ card_partArcs_inter_eq P P' c

private lemma card_permArcs_inter_le {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P)
    (P' : Equiv.Perm (Fin k × Fin ℓ)) :
    (permArcs P ∩ permArcs P').card ≤ k * ℓ :=
  (Finset.card_le_card Finset.inter_subset_left).trans
    ((card_permArcs_cycleBlowup hℓ hP).le.trans (Nat.mul_le_mul_right ℓ (Nat.sub_le k _)))

private lemma card_permArcs_union_eq {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {P P' : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) (hP' : IsPerm (cycleBlowup k ℓ) P') :
    (permArcs P ∪ permArcs P').card =
      2 * k * ℓ -
        (fixedPerPart k ℓ (by omega) P + fixedPerPart k ℓ (by omega) P') * ℓ -
        (permArcs P ∩ permArcs P').card := by
  have hunion := Finset.card_union_add_card_inter (permArcs P) (permArcs P')
  rw [card_permArcs_cycleBlowup hℓ hP, card_permArcs_cycleBlowup hℓ hP'] at hunion
  have hi := fixedPerPart_le (by omega) P
  have hj := fixedPerPart_le (by omega) P'
  have hsum : (k - fixedPerPart k ℓ (by omega) P) * ℓ +
      (k - fixedPerPart k ℓ (by omega) P') * ℓ =
      2 * k * ℓ - (fixedPerPart k ℓ (by omega) P + fixedPerPart k ℓ (by omega) P') * ℓ := by
    have hij := Nat.mul_le_mul_right ℓ (show fixedPerPart k ℓ (by omega) P +
      fixedPerPart k ℓ (by omega) P' ≤ 2 * k by omega)
    zify [hi, hj, hij]; ring
  omega

private lemma snd_apply_eq_nextPart {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) {x : Fin k} {c : Fin ℓ}
    (hx : x ∉ fixedInPart k ℓ P c) :
    (P (x, c)).2 = nextPart ℓ c :=
  (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp
    ((hP (x, c)).resolve_left fun h ↦ hx (mem_fixedInPart_iff.mpr h))

private lemma symm_snd_eq_of_notMem_fixedInPart {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) (c : Fin ℓ) {y : Fin k}
    (hy : y ∉ fixedInPart k ℓ P (nextPart ℓ c)) :
    (P.symm (y, nextPart ℓ c)).2 = c := by
  have hne : P (y, nextPart ℓ c) ≠ (y, nextPart ℓ c) := fun h ↦ hy (mem_fixedInPart_iff.mpr h)
  have hpre_ne : P (P.symm (y, nextPart ℓ c)) ≠ P.symm (y, nextPart ℓ c) := by
    rw [P.apply_symm_apply]; exact fun heq ↦ hne ((congrArg P heq).trans (P.apply_symm_apply _))
  have hadj := (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp
    ((hP (P.symm (y, nextPart ℓ c))).resolve_left hpre_ne)
  rw [P.apply_symm_apply] at hadj; exact nextPart_injective ℓ hadj.symm

private lemma injective_moved_fst {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) {c : Fin ℓ} {x₁ x₂ : Fin k}
    (hx₁ : x₁ ∉ fixedInPart k ℓ P c) (hx₂ : x₂ ∉ fixedInPart k ℓ P c)
    (heq : (P (x₁, c)).1 = (P (x₂, c)).1) : x₁ = x₂ :=
  congrArg Prod.fst (P.injective (Prod.ext heq
    ((snd_apply_eq_nextPart hP hx₁).trans (snd_apply_eq_nextPart hP hx₂).symm)))

private lemma perm_apply_pair_eq {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) {x : Fin k} {c : Fin ℓ}
    (hx : x ∉ fixedInPart k ℓ P c) :
    P (x, c) = ((P (x, c)).1, nextPart ℓ c) :=
  Prod.ext rfl (snd_apply_eq_nextPart hP hx)

private lemma perm_apply_fst_symm_eq {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) {y : Fin k} {c : Fin ℓ}
    (hy : y ∉ fixedInPart k ℓ P (nextPart ℓ c)) :
    P ((P.symm (y, nextPart ℓ c)).1, c) = (y, nextPart ℓ c) := by
  have hp : P.symm (y, nextPart ℓ c) = ((P.symm (y, nextPart ℓ c)).1, c) :=
    Prod.ext rfl (symm_snd_eq_of_notMem_fixedInPart hP c hy)
  rw [← hp, P.apply_symm_apply]

private lemma perm_symm_fst_apply_eq {k ℓ : ℕ} {P : Equiv.Perm (Fin k × Fin ℓ)}
    (hP : IsPerm (cycleBlowup k ℓ) P) {x : Fin k} {c : Fin ℓ}
    (hx : x ∉ fixedInPart k ℓ P c) :
    P.symm ((P (x, c)).1, nextPart ℓ c) = (x, c) := by
  rw [← perm_apply_pair_eq hP hx, P.symm_apply_apply]

private lemma card_subtype_notMem {k : ℕ} (U : Finset (Fin k)) :
    Fintype.card {x : Fin k // x ∉ U} = k - U.card := by
  have hsub : {x : Fin k // x ∉ U} ≃ ↑(Finset.univ \ U) := Equiv.subtypeEquivRight fun _ ↦
    (Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ _))).symm
  rw [Fintype.card_congr hsub, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]

private lemma card_sdiff_powersetCard {k t : ℕ} (U : Finset (Fin k)) :
    Fintype.card ↑((Finset.univ \ U).powersetCard t) = (k - U.card).choose t := by
  rw [Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]

private lemma card_equiv_avoid_inj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (S : Finset α) (f : S → β) (hinj : Function.Injective f) :
    (Fintype.card {τ : α ≃ β // ∀ a : S, τ a.1 ≠ f a} : ℝ) =
      avoidMatchingCount (Fintype.card α) S.card := by
  classical
  let S_img : Finset β := Finset.univ.image f
  have hSimg_card : S_img.card = S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let eS : {a : α // a ∈ S} ≃ {y : β // y ∈ S_img} :=
    Equiv.ofBijective (fun a ↦ ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ by obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy; exact ⟨a, Subtype.ext ha⟩⟩
  have hcompl_eq : Fintype.card {a : α // a ∉ S} = Fintype.card {y : β // y ∉ S_img} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe]; rw [hcard, hSimg_card]
  let eC := Fintype.equivOfCardEq hcompl_eq
  let e₀ : α ≃ β :=
    { toFun := fun a ↦ if ha : a ∈ S then (eS ⟨a, ha⟩).1 else (eC ⟨a, ha⟩).1
      invFun := fun y ↦ if hy : y ∈ S_img then (eS.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, hy⟩).1
      left_inv := fun a ↦ by
        by_cases ha : a ∈ S <;> [simp [ha, (eS ⟨a, ha⟩).2]; simp [ha, (eC ⟨a, ha⟩).2]]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ S_img
        · simp [hy, (eS.symm ⟨y, hy⟩).2]
        · simp [hy, (eC.symm ⟨y, hy⟩).2] }
  have he₀_apply : ∀ a : S, e₀ a.1 = f a := fun a ↦ by
    dsimp [e₀]; simp only [a.2, ↓reduceDIte]; rfl
  let filtτ := Finset.univ.filter fun τ : α ≃ β ↦ ∀ a ∈ S, τ a ≠ e₀ a
  have hcard_type : Fintype.card {τ : α ≃ β // ∀ a : S, τ a.1 ≠ f a} = filtτ.card := by
    rw [Fintype.card_of_subtype filtτ fun τ ↦ by
      simp only [filtτ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h a ↦ by rw [← he₀_apply a]; exact h a.1 a.2,
        fun h a ha ↦ by simpa [he₀_apply ⟨a, ha⟩] using h ⟨a, ha⟩⟩]
  rw [hcard_type, card_equiv_avoid_eq_avoidMatchingCount e₀ S]

private lemma sum_shared_fiberwise {k ℓ i j : ℕ} (hℓ : 2 ≤ ℓ)
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P)
    (hPi : fixedPerPart k ℓ (by omega) P = i)
    (S : Finset (Equiv.Perm (Fin k × Fin ℓ)))
    (hS : ∀ P' ∈ S, IsPerm (cycleBlowup k ℓ) P' ∧ fixedPerPart k ℓ (by omega) P' = j)
    (f : ℕ → ℝ) :
    ∑ P' ∈ S, f (permArcs P ∪ permArcs P').card =
      ∑ b ∈ Finset.range (k * ℓ + 1),
        f (2 * k * ℓ - (i + j) * ℓ - b) *
          ∑ v ∈ compSet ℓ b,
            ((S.filter fun P' ↦
              (fun c ↦ (sharedArcVerts k ℓ P P' c).card) = v).card : ℝ) := by
  have hmaps_b : (S : Set (Equiv.Perm (Fin k × Fin ℓ))).MapsTo
      (fun P' ↦ (permArcs P ∩ permArcs P').card) (Finset.range (k * ℓ + 1)) := fun P' _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]; exact card_permArcs_inter_le hℓ hP P'
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcongr_b :
      ∑ P' ∈ S with (permArcs P ∩ permArcs P').card = b, f (permArcs P ∪ permArcs P').card =
        ∑ _P' ∈ S with (permArcs P ∩ permArcs _P').card = b,
          f (2 * k * ℓ - (i + j) * ℓ - b) := by
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    rw [Finset.mem_filter] at hP'; obtain ⟨hP'perm, hP'j⟩ := hS P' hP'.1
    rw [card_permArcs_union_eq hℓ hP hP'perm, hPi, hP'j, hP'.2]
  rw [hcongr_b, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  let S_b := S.filter fun P' ↦ (permArcs P ∩ permArcs P').card = b
  have hmaps_v : (S_b : Set (Equiv.Perm (Fin k × Fin ℓ))).MapsTo
      (fun P' c ↦ (sharedArcVerts k ℓ P P' c).card) (compSet ℓ b) := fun P' hP' ↦ by
    rw [Finset.mem_coe, mem_compSet_iff, ← card_permArcs_inter_eq_sum]
    exact (Finset.mem_filter.mp hP').2
  have hcard_v : (S_b.card : ℝ) = ∑ v ∈ compSet ℓ b,
      ((S_b.filter fun P' ↦ (fun c ↦ (sharedArcVerts k ℓ P P' c).card) = v).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps_v
  rw [hcard_v]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfilt_eq : S_b.filter (fun P' ↦ (fun c ↦ (sharedArcVerts k ℓ P P' c).card) = v) =
      S.filter (fun P' ↦ (fun c ↦ (sharedArcVerts k ℓ P P' c).card) = v) := by
    ext P'; simp only [S_b, Finset.mem_filter]
    refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, ?_⟩, h3⟩⟩
    rw [card_permArcs_inter_eq_sum, h3]; exact mem_compSet_iff.mp hv
  rw [hfilt_eq]

end SharedArcHelpers

section DerangementSecondMoment

private def derangPartEquiv {k ℓ : ℕ} {D : Equiv.Perm (Fin k × Fin ℓ)}
    (hD : IsDerangement (cycleBlowup k ℓ) D) (c : Fin ℓ) : Fin k ≃ Fin k where
  toFun x := (D (x, c)).1
  invFun y := (D.symm (y, nextPart ℓ c)).1
  left_inv x := congrArg Prod.fst (perm_symm_fst_apply_eq hD.isPerm
    fun h ↦ hD.2 (x, c) (mem_fixedInPart_iff.mp h))
  right_inv y := congrArg Prod.fst (perm_apply_fst_symm_eq hD.isPerm
    fun h ↦ hD.2 (y, nextPart ℓ c) (mem_fixedInPart_iff.mp h))

private lemma derang_eq_pair {k ℓ : ℕ} {D : Equiv.Perm (Fin k × Fin ℓ)}
    (hD : IsDerangement (cycleBlowup k ℓ) D) (x : Fin k) (c : Fin ℓ) :
    D (x, c) = (derangPartEquiv hD c x, nextPart ℓ c) :=
  perm_apply_pair_eq hD.isPerm fun h ↦ hD.2 (x, c) (mem_fixedInPart_iff.mp h)

private lemma tau_symm_nextPart {k ℓ : ℕ} (d : Fin ℓ → Fin k ≃ Fin k)
    (B : Fin ℓ → Finset (Fin k))
    (τ : ∀ c : Fin ℓ, {x : Fin k // x ∉ B c} ≃ {y : Fin k // y ∉ (B c).image (d c)})
    {c c₀ : Fin ℓ} (hc₀ : c₀ = c) {x : Fin k} (hx : x ∉ B c)
    (hy : (τ c ⟨x, hx⟩).1 ∉ (B c₀).image (d c₀)) :
    ((τ c₀).symm ⟨(τ c ⟨x, hx⟩).1, hy⟩).1 = x := by
  rcases hc₀ with rfl; exact congrArg Subtype.val ((τ c₀).symm_apply_apply ⟨x, hx⟩)

private noncomputable def assembleDerang {k ℓ : ℕ} (d : Fin ℓ → Fin k ≃ Fin k)
    (B : Fin ℓ → Finset (Fin k))
    (τ : ∀ c : Fin ℓ, {x : Fin k // x ∉ B c} ≃ {y : Fin k // y ∉ (B c).image (d c)}) :
    Equiv.Perm (Fin k × Fin ℓ) where
  toFun p :=
    if hx : p.1 ∈ B p.2 then (d p.2 p.1, nextPart ℓ p.2)
    else ((τ p.2 ⟨p.1, hx⟩).1, nextPart ℓ p.2)
  invFun p :=
    let c₀ := (nextPartEquiv ℓ).symm p.2
    if hy : p.1 ∈ (B c₀).image (d c₀) then ((d c₀).symm p.1, c₀)
    else (((τ c₀).symm ⟨p.1, hy⟩).1, c₀)
  left_inv := by
    rintro ⟨x, c⟩; dsimp only
    have hc₀ : (nextPartEquiv ℓ).symm (nextPart ℓ c) = c := (nextPartEquiv ℓ).symm_apply_apply c
    by_cases hx : x ∈ B c
    · generalize hp : (if hx' : x ∈ B c then (d c x, nextPart ℓ c)
        else ((τ c ⟨x, hx'⟩).1, nextPart ℓ c)) = p
      have hp' : p = (d c x, nextPart ℓ c) := hp.symm.trans (by simp [hx]); subst hp'
      have hy : d c x ∈ (B ((nextPartEquiv ℓ).symm (nextPart ℓ c))).image
          (d ((nextPartEquiv ℓ).symm (nextPart ℓ c))) := by
        simpa [hc₀] using Finset.mem_image_of_mem (d c) hx
      simp only [hy, ↓reduceDIte]; exact Prod.ext (by rw [hc₀, (d c).symm_apply_apply]) hc₀
    · generalize hp : (if hx' : x ∈ B c then (d c x, nextPart ℓ c)
        else ((τ c ⟨x, hx'⟩).1, nextPart ℓ c)) = p
      have hp' : p = ((τ c ⟨x, hx⟩).1, nextPart ℓ c) := hp.symm.trans (by simp [hx]); subst hp'
      have hny : (τ c ⟨x, hx⟩).1 ∉ (B ((nextPartEquiv ℓ).symm (nextPart ℓ c))).image
          (d ((nextPartEquiv ℓ).symm (nextPart ℓ c))) := by simpa [hc₀] using (τ c ⟨x, hx⟩).2
      simp only [hny, ↓reduceDIte]; exact Prod.ext (tau_symm_nextPart d B τ hc₀ hx hny) hc₀
  right_inv := by
    rintro ⟨y, c'⟩; dsimp only; set c := (nextPartEquiv ℓ).symm c'
    have hc' : nextPart ℓ c = c' := (nextPartEquiv ℓ).apply_symm_apply c'
    by_cases hy : y ∈ (B c).image (d c)
    · generalize hq : (if hy' : y ∈ (B c).image (d c) then ((d c).symm y, c)
        else (((τ c).symm ⟨y, hy'⟩).1, c)) = q
      have hq' : q = ((d c).symm y, c) := hq.symm.trans (by simp [hy]); subst hq'
      have hx : (d c).symm y ∈ B c := by
        obtain ⟨x, hxB, hxy⟩ := Finset.mem_image.mp hy; rwa [← hxy, (d c).symm_apply_apply]
      simp only [hx, ↓reduceDIte, (d c).apply_symm_apply, hc']
    · generalize hq : (if hy' : y ∈ (B c).image (d c) then ((d c).symm y, c)
        else (((τ c).symm ⟨y, hy'⟩).1, c)) = q
      have hq' : q = (((τ c).symm ⟨y, hy⟩).1, c) := hq.symm.trans (by simp [hy]); subst hq'
      simp only [((τ c).symm ⟨y, hy⟩).2, ↓reduceDIte]
      exact Prod.ext (congrArg Subtype.val ((τ c).apply_symm_apply ⟨y, hy⟩)) hc'

private lemma isDerangement_assembleDerang {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (d : Fin ℓ → Fin k ≃ Fin k) (B : Fin ℓ → Finset (Fin k))
    (τ : ∀ c : Fin ℓ, {x : Fin k // x ∉ B c} ≃ {y : Fin k // y ∉ (B c).image (d c)}) :
    IsDerangement (cycleBlowup k ℓ) (assembleDerang d B τ) := by
  refine ⟨fun ⟨x, c⟩ ↦ Or.inr ?_, fun ⟨x, c⟩ hfix ↦ ?_⟩
  · dsimp [assembleDerang]; split_ifs <;> simp
  · have hsnd : (assembleDerang d B τ (x, c)).2 = nextPart ℓ c := by
      dsimp [assembleDerang]; split_ifs <;> rfl
    exact nextPart_ne_self hℓ c (hsnd.symm.trans (congrArg Prod.snd hfix))

private lemma sharedArcVerts_assembleDerang {k ℓ : ℕ}
    {D : Equiv.Perm (Fin k × Fin ℓ)} (hD : IsDerangement (cycleBlowup k ℓ) D)
    (B : Fin ℓ → Finset (Fin k))
    (τ : ∀ c : Fin ℓ,
      {x : Fin k // x ∉ B c} ≃ {y : Fin k // y ∉ (B c).image (derangPartEquiv hD c)})
    (havoid : ∀ (c : Fin ℓ) (x : {x : Fin k // x ∉ B c}),
      (τ c x).1 ≠ derangPartEquiv hD c x.1)
    (c : Fin ℓ) :
    sharedArcVerts k ℓ D (assembleDerang (derangPartEquiv hD) B τ) c = B c := by
  ext x; rw [mem_sharedArcVerts_iff]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hx ↦ ⟨hD.2 (x, c), ?_⟩⟩
  · by_contra hx
    have h1 : (assembleDerang (derangPartEquiv hD) B τ (x, c)).1 = (τ c ⟨x, hx⟩).1 := by
      simp [assembleDerang, hx]
    exact havoid c ⟨x, hx⟩ (h1.symm.trans (congrArg Prod.fst heq))
  · simp [assembleDerang, hx, ← derang_eq_pair hD x c]

private lemma sigma_derang_ext {k ℓ : ℕ} {D : Equiv.Perm (Fin k × Fin ℓ)}
    (hD : IsDerangement (cycleBlowup k ℓ) D) (v : Fin ℓ → ℕ)
    (B₁ B₂ : ∀ c : Fin ℓ, (Finset.univ : Finset (Fin k)).powersetCard (v c))
    (τ₁ : ∀ c : Fin ℓ,
      {τ : {x : Fin k // x ∉ (B₁ c).1} ≃
          {y : Fin k // y ∉ (B₁ c).1.image (derangPartEquiv hD c)} //
        ∀ x : {x : Fin k // x ∉ (B₁ c).1}, (τ x).1 ≠ derangPartEquiv hD c x.1})
    (τ₂ : ∀ c : Fin ℓ,
      {τ : {x : Fin k // x ∉ (B₂ c).1} ≃
          {y : Fin k // y ∉ (B₂ c).1.image (derangPartEquiv hD c)} //
        ∀ x : {x : Fin k // x ∉ (B₂ c).1}, (τ x).1 ≠ derangPartEquiv hD c x.1})
    (hB : ∀ c : Fin ℓ, (B₁ c).1 = (B₂ c).1)
    (hτ : ∀ (c : Fin ℓ) (x : Fin k) (hx₁ : x ∉ (B₁ c).1) (hx₂ : x ∉ (B₂ c).1),
      ((τ₁ c).1 ⟨x, hx₁⟩).1 = ((τ₂ c).1 ⟨x, hx₂⟩).1) :
    (⟨B₁, τ₁⟩ :
      Σ B : (∀ c : Fin ℓ, (Finset.univ : Finset (Fin k)).powersetCard (v c)),
        ∀ c : Fin ℓ,
          {τ : {x : Fin k // x ∉ (B c).1} ≃
              {y : Fin k // y ∉ (B c).1.image (derangPartEquiv hD c)} //
            ∀ x : {x : Fin k // x ∉ (B c).1}, (τ x).1 ≠ derangPartEquiv hD c x.1}) =
      ⟨B₂, τ₂⟩ := by
  have hBeq : B₁ = B₂ := funext fun c ↦ Subtype.ext (hB c); subst hBeq; congr 1; funext c
  exact Subtype.ext (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (hτ c x hx hx))

private noncomputable def derangAvoidEquiv {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {D : Equiv.Perm (Fin k × Fin ℓ)} (hD : IsDerangement (cycleBlowup k ℓ) D)
    (v : Fin ℓ → ℕ) :
    {D' : Equiv.Perm (Fin k × Fin ℓ) //
      IsDerangement (cycleBlowup k ℓ) D' ∧
        ∀ c, (sharedArcVerts k ℓ D D' c).card = v c} ≃
      Σ B : (∀ c : Fin ℓ, (Finset.univ : Finset (Fin k)).powersetCard (v c)),
        ∀ c : Fin ℓ,
          {τ : {x : Fin k // x ∉ (B c).1} ≃
              {y : Fin k // y ∉ (B c).1.image (derangPartEquiv hD c)} //
            ∀ x : {x : Fin k // x ∉ (B c).1}, (τ x).1 ≠ derangPartEquiv hD c x.1} where
  toFun D' :=
    let B : ∀ c : Fin ℓ, (Finset.univ : Finset (Fin k)).powersetCard (v c) := fun c ↦
      ⟨sharedArcVerts k ℓ D D'.1 c, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, D'.2.2 c⟩⟩
    let τ : ∀ c : Fin ℓ,
        {x : Fin k // x ∉ (B c).1} ≃
          {y : Fin k // y ∉ (B c).1.image (derangPartEquiv hD c)} := fun c ↦
      { toFun := fun x ↦ ⟨(D'.1 (x.1, c)).1, by
          intro himg; obtain ⟨x₀, hx₀, hEq⟩ := Finset.mem_image.mp himg
          have hpair₁ := perm_apply_pair_eq D'.2.1.isPerm
            fun h ↦ D'.2.1.2 (x.1, c) (mem_fixedInPart_iff.mp h)
          have hpair₀ : D'.1 (x₀, c) = (derangPartEquiv hD c x₀, nextPart ℓ c) :=
            (mem_sharedArcVerts_iff.mp hx₀).2.trans (derang_eq_pair hD x₀ c)
          have hD'eq : D'.1 (x.1, c) = D'.1 (x₀, c) := by rw [hpair₁, hpair₀, hEq]
          have hxx₀ : x.1 = x₀ := congrArg Prod.fst (D'.1.injective hD'eq)
          exact x.2 (hxx₀ ▸ hx₀)⟩
        invFun := fun y ↦ ⟨(D'.1.symm (y.1, nextPart ℓ c)).1, by
          intro hmem
          have hD' := perm_apply_fst_symm_eq D'.2.1.isPerm
            fun h ↦ D'.2.1.2 (y.1, nextPart ℓ c) (mem_fixedInPart_iff.mp h)
          have hD_eq := (hD'.symm.trans (mem_sharedArcVerts_iff.mp hmem).2).trans
            (derang_eq_pair hD _ c)
          exact y.2 (Finset.mem_image.mpr ⟨_, hmem, (congrArg Prod.fst hD_eq).symm⟩)⟩
        left_inv := fun x ↦ Subtype.ext (congrArg Prod.fst (perm_symm_fst_apply_eq D'.2.1.isPerm
          fun h ↦ D'.2.1.2 (x.1, c) (mem_fixedInPart_iff.mp h)))
        right_inv := fun y ↦ Subtype.ext (congrArg Prod.fst (perm_apply_fst_symm_eq D'.2.1.isPerm
          fun h ↦ D'.2.1.2 (y.1, nextPart ℓ c) (mem_fixedInPart_iff.mp h))) }
    ⟨B, fun c ↦ ⟨τ c, fun x heq ↦ by
      have hsnd := snd_apply_eq_nextPart D'.2.1.isPerm
        fun h ↦ D'.2.1.2 (x.1, c) (mem_fixedInPart_iff.mp h)
      have hD'D : D'.1 (x.1, c) = D (x.1, c) := by
        rw [derang_eq_pair hD x.1 c]; exact Prod.ext heq hsnd
      exact x.2 (mem_sharedArcVerts_iff.mpr ⟨hD.2 (x.1, c), hD'D⟩)⟩⟩
  invFun p :=
    ⟨assembleDerang (derangPartEquiv hD) (fun c ↦ (p.1 c).1) (fun c ↦ (p.2 c).1),
      isDerangement_assembleDerang hℓ _ _ _, fun c ↦ by
      rw [sharedArcVerts_assembleDerang hD _ _ (fun c ↦ (p.2 c).2) c]
      exact (Finset.mem_powersetCard.mp (p.1 c).2).2⟩
  left_inv D' := by
    refine Subtype.ext (Equiv.ext fun ⟨x, c⟩ ↦ ?_)
    dsimp [assembleDerang]; split_ifs with hx
    · exact ((mem_sharedArcVerts_iff.mp hx).2.trans (derang_eq_pair hD x c)).symm
    · exact (perm_apply_pair_eq D'.2.1.isPerm
        fun h ↦ D'.2.1.2 (x, c) (mem_fixedInPart_iff.mp h)).symm
  right_inv p := by
    rcases p with ⟨B, τ⟩
    refine sigma_derang_ext hD v _ B _ τ (fun c ↦ sharedArcVerts_assembleDerang hD
      (fun c ↦ (B c).1) (fun c ↦ (τ c).1) (fun c ↦ (τ c).2) c) ?_
    intro c x _ hx₂
    change (assembleDerang (derangPartEquiv hD) (fun c ↦ (B c).1)
      (fun c ↦ (τ c).1) (x, c)).1 = ((τ c).1 ⟨x, hx₂⟩).1
    simp [assembleDerang, hx₂]

private lemma card_derangFiber {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {D : Equiv.Perm (Fin k × Fin ℓ)} (hD : IsDerangement (cycleBlowup k ℓ) D)
    (v : Fin ℓ → ℕ) :
    (((derangementFinset (cycleBlowup k ℓ)).filter
        (fun D' ↦ (fun c ↦ (sharedArcVerts k ℓ D D' c).card) = v)).card : ℝ) =
      ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) := by
  classical
  let filt := (derangementFinset (cycleBlowup k ℓ)).filter
    (fun D' ↦ (fun c ↦ (sharedArcVerts k ℓ D D' c).card) = v)
  have hsub : filt.card = Nat.card {D' : Equiv.Perm (Fin k × Fin ℓ) //
      IsDerangement (cycleBlowup k ℓ) D' ∧
        ∀ c, (sharedArcVerts k ℓ D D' c).card = v c} := by
    rw [← Nat.subtype_card filt]; intro D'; simp [filt, mem_derangementFinset_iff, funext_iff]
  rw [hsub, Nat.card_congr (derangAvoidEquiv hℓ hD v), Nat.card_eq_fintype_card,
    Fintype.card_sigma]; push_cast
  have hfiber : ∀ B : (∀ c : Fin ℓ, (Finset.univ : Finset (Fin k)).powersetCard (v c)),
      (Fintype.card (∀ c : Fin ℓ,
        {τ : {x : Fin k // x ∉ (B c).1} ≃
            {y : Fin k // y ∉ (B c).1.image (derangPartEquiv hD c)} //
          ∀ x : {x : Fin k // x ∉ (B c).1},
            (τ x).1 ≠ derangPartEquiv hD c x.1}) : ℝ) =
        ∏ c : Fin ℓ, avoidMatchingCount (k - v c) (k - v c) := fun B ↦ by
    rw [Fintype.card_pi]; push_cast; refine Finset.prod_congr rfl fun c _ ↦ ?_
    let d := derangPartEquiv hD c
    let Dom := {x : Fin k // x ∉ (B c).1}
    let Cod := {y : Fin k // y ∉ (B c).1.image d}
    have hcard_dom : Fintype.card Dom = k - v c := by
      rw [card_subtype_notMem, (Finset.mem_powersetCard.mp (B c).2).2]
    have hcard_cod : Fintype.card Cod = k - v c := by
      rw [card_subtype_notMem, Finset.card_image_of_injective _ d.injective,
        (Finset.mem_powersetCard.mp (B c).2).2]
    let f : ↥(Finset.univ : Finset Dom) → Cod := fun x ↦ ⟨d x.1.1, fun himg ↦ by
      obtain ⟨x₀, hx₀, hEq⟩ := Finset.mem_image.mp himg; exact x.1.2 (d.injective hEq ▸ hx₀)⟩
    have hfinj : Function.Injective f := fun _ _ heq ↦
      Subtype.ext (Subtype.ext (d.injective (congrArg Subtype.val heq)))
    have heq_type : {τ : Dom ≃ Cod // ∀ x : Dom, (τ x).1 ≠ d x.1} ≃
        {τ : Dom ≃ Cod // ∀ x : ↥(Finset.univ : Finset Dom), τ x.1 ≠ f x} :=
      Equiv.subtypeEquivRight fun τ ↦ ⟨fun h x heq ↦ h x.1 (congrArg Subtype.val heq),
        fun h x heq ↦ h ⟨x, Finset.mem_univ _⟩ (Subtype.ext heq)⟩
    rw [Fintype.card_congr heq_type,
      card_equiv_avoid_inj (hcard_dom.trans hcard_cod.symm) Finset.univ f hfinj,
      Finset.card_univ, hcard_dom]
  simp_rw [hfiber]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; rw [← Finset.prod_mul_distrib]

/-- Exact combinatorial decomposition for the second moment `E[X^2]` of the derangement count
in `G_{k, ℓ}(m)` when `2 ≤ ℓ` and `2 * k * ℓ ≤ m`. -/
theorem unifExpect_derangementRV_sq_eq_decomp {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 * k * ℓ ≤ m) :
    unifExpect k ℓ m (fun E ↦ (derangementRV k ℓ E) ^ 2) =
      (k.factorial : ℝ) ^ ℓ *
        ∑ b ∈ Finset.range (k * ℓ + 1),
          (((k ^ 2 * ℓ - (2 * k * ℓ - b)).choose (m - (2 * k * ℓ - b)) : ℝ) /
            ((k ^ 2 * ℓ).choose m : ℝ)) *
          ∑ v ∈ compSet ℓ b,
            ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) := by
  rw [unifExpect_derangementRV_sq_eq_sum hℓ hm]
  let f : ℕ → ℝ := fun t ↦ ((k ^ 2 * ℓ - t).choose (m - t) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)
  have hinner : ∀ D ∈ derangementFinset (cycleBlowup k ℓ),
      (∑ D' ∈ derangementFinset (cycleBlowup k ℓ), f (permArcs D ∪ permArcs D').card) =
        ∑ b ∈ Finset.range (k * ℓ + 1),
          f (2 * k * ℓ - b) *
            ∑ v ∈ compSet ℓ b,
              ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) := by
    intro D hD; have hD_der := mem_derangementFinset_iff.mp hD
    have hD_zero : fixedPerPart k ℓ (by omega) D = 0 :=
      (isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero hℓ).mp hD_der |>.2
    have hS : ∀ D' ∈ derangementFinset (cycleBlowup k ℓ),
        IsPerm (cycleBlowup k ℓ) D' ∧ fixedPerPart k ℓ (by omega) D' = 0 := fun D' hD' ↦
      ⟨(mem_derangementFinset_iff.mp hD').isPerm,
        (isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero hℓ).mp
          (mem_derangementFinset_iff.mp hD') |>.2⟩
    rw [sum_shared_fiberwise hℓ hD_der.isPerm hD_zero _ hS f]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [zero_add, zero_mul, Nat.sub_zero]
    exact congrArg _ (Finset.sum_congr rfl fun v _ ↦ card_derangFiber hℓ hD_der v)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    ← derangementCount_eq_card_derangementFinset, derangementCount_cycleBlowup k ℓ hℓ]
  push_cast; rfl

end DerangementSecondMoment

section PermSecondMoment

private lemma choose_mul_sub_factorial_eq_div {k i : ℕ} (hik : i ≤ k) :
    (k.choose i : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) / (i.factorial : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  exact_mod_cast (by rw [mul_right_comm]; exact Nat.choose_mul_factorial_mul_factorial hik)

private abbrev PermDom {k : ℕ} (F' B : Finset (Fin k)) : Type := {x : Fin k // x ∉ F' ∪ B}
private abbrev PermCod {k : ℕ} (F'next B' : Finset (Fin k)) : Type := {y : Fin k // y ∉ F'next ∪ B'}

private def permAvoidSet {k ℓ : ℕ} (P : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ)
    (B F' F'next : Finset (Fin k)) : Finset (PermDom F' B) :=
  Finset.univ.filter fun a ↦
    a.1 ∉ fixedInPart k ℓ P c ∧ (P (a.1, c)).1 ∉ F'next ∪ (B.image fun x ↦ (P (x, c)).1)

private abbrev PermAvoid {k ℓ : ℕ} (P : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ)
    (B F' F'next : Finset (Fin k)) : Type :=
  {τ : PermDom F' B ≃ PermCod F'next (B.image fun x ↦ (P (x, c)).1) //
    ∀ a ∈ permAvoidSet P c B F' F'next, (τ a).1 ≠ (P (a.1, c)).1}

private abbrev PermBF (k ℓ j : ℕ) (P : Equiv.Perm (Fin k × Fin ℓ)) (v : Fin ℓ → ℕ) : Type :=
  Σ B : (∀ c : Fin ℓ, ↑((Finset.univ \ fixedInPart k ℓ P c).powersetCard (v c))),
    ∀ c : Fin ℓ, ↑((Finset.univ \ (B c).1).powersetCard j)

private abbrev PermTarget (k ℓ j : ℕ) (P : Equiv.Perm (Fin k × Fin ℓ)) (v : Fin ℓ → ℕ) :=
  Σ bf : PermBF k ℓ j P v, ∀ c : Fin ℓ, PermAvoid P c (bf.1 c).1 (bf.2 c).1 (bf.2 (nextPart ℓ c)).1

private lemma card_permAvoidSet_ge {k ℓ i j vc : ℕ}
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P) (c : Fin ℓ)
    (hFc : (fixedInPart k ℓ P c).card = i) {B F' F'next : Finset (Fin k)}
    (hB_sub : B ⊆ Finset.univ \ fixedInPart k ℓ P c) (hB_card : B.card = vc)
    (hF'_card : F'.card = j) (hF'next_card : F'next.card = j) :
    k - i - vc - 2 * j ≤ (permAvoidSet P c B F' F'next).card := by
  classical
  let F := fixedInPart k ℓ P c; let B' := B.image fun x ↦ (P (x, c)).1
  let E := Finset.univ \ (F ∪ B)
  have hE_card : E.card = k - i - vc := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_union_of_disjoint (Finset.subset_sdiff.mp hB_sub).2.symm, hFc, hB_card]; omega
  let Bad₁ := E ∩ F'; let Bad₂ := E.filter fun x ↦ (P (x, c)).1 ∈ F'next
  have hBad₁ : Bad₁.card ≤ j := (Finset.card_le_card Finset.inter_subset_right).trans_eq hF'_card
  have hBad₂ : Bad₂.card ≤ j := by
    rw [← hF'next_card]; refine Finset.card_le_card_of_injOn (fun x ↦ (P (x, c)).1)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) fun x₁ hx₁ x₂ hx₂ heq ↦ injective_moved_fst hP
      (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₁).1).2 (Finset.mem_union_left _ h))
      (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2 (Finset.mem_union_left _ h)) heq
  have hsub : E \ (Bad₁ ∪ Bad₂) ⊆ (permAvoidSet P c B F' F'next).image Subtype.val := by
    intro x hx; rw [Finset.mem_sdiff, Finset.mem_union] at hx; rcases hx with ⟨hxE, hnot⟩
    have hxE' := Finset.mem_sdiff.mp hxE
    have hxnotF : x ∉ F := fun h ↦ hxE'.2 (Finset.mem_union_left _ h)
    have hxnotB : x ∉ B := fun h ↦ hxE'.2 (Finset.mem_union_right _ h)
    have hPnotB' : (P (x, c)).1 ∉ B' := by
      intro hmem; obtain ⟨x₀, hx₀, hEq⟩ := Finset.mem_image.mp hmem
      exact hxnotB ((injective_moved_fst hP hxnotF
        (Finset.mem_sdiff.mp (hB_sub hx₀)).2 hEq.symm) ▸ hx₀)
    have hxDom : x ∉ F' ∪ B := fun h ↦ (Finset.mem_union.mp h).elim
      (fun hF' ↦ hnot (Or.inl (Finset.mem_inter.mpr ⟨hxE, hF'⟩))) hxnotB
    refine Finset.mem_image.mpr ⟨⟨x, hxDom⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnotF,
      fun h ↦ (Finset.mem_union.mp h).elim
        (fun hFn ↦ hnot (Or.inr (Finset.mem_filter.mpr ⟨hxE, hFn⟩))) hPnotB'⟩, rfl⟩
  have hle_S := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsdiff := Finset.card_sdiff_add_card_inter E (Bad₁ ∪ Bad₂)
  have hinter_le : (E ∩ (Bad₁ ∪ Bad₂)).card ≤ 2 * j :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le Bad₁ Bad₂).trans (by omega))
  omega

private lemma card_permAvoid_factor_le {k ℓ i j vc : ℕ}
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P) (c : Fin ℓ)
    (hFc : (fixedInPart k ℓ P c).card = i) {B F' F'next : Finset (Fin k)}
    (hB_sub : B ⊆ Finset.univ \ fixedInPart k ℓ P c) (hB_card : B.card = vc)
    (hF'_sub : F' ⊆ Finset.univ \ B) (hF'_card : F'.card = j)
    (hF'next_card : F'next.card = j) (hjv : j + vc ≤ k) :
    (Fintype.card (PermAvoid P c B F' F'next) : ℝ) ≤
      avoidMatchingCount (k - j - vc) (k - i - vc - 2 * j) := by
  classical
  let B' := B.image fun x ↦ (P (x, c)).1
  have hB'_card : B'.card = vc := by
    rw [← hB_card]; refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦
      injective_moved_fst hP (Finset.mem_sdiff.mp (hB_sub hx₁)).2
        (Finset.mem_sdiff.mp (hB_sub hx₂)).2 heq
  have hcard_Dom : Fintype.card (PermDom F' B) = k - j - vc := by
    rw [card_subtype_notMem, Finset.card_union_of_disjoint (Finset.subset_sdiff.mp hF'_sub).2,
      hF'_card, hB_card]; omega
  have hcard_Cod_eq : Fintype.card (PermCod F'next B') = k - (F'next ∪ B').card :=
    card_subtype_notMem (F'next ∪ B')
  by_cases hdisj_next : Disjoint F'next B'
  · have hcard_Cod : Fintype.card (PermCod F'next B') = k - j - vc := by
      rw [hcard_Cod_eq, Finset.card_union_of_disjoint hdisj_next, hF'next_card, hB'_card]; omega
    let S := permAvoidSet P c B F' F'next
    let imgS : S → PermCod F'next B' := fun a ↦ ⟨(P (a.1.1, c)).1, (Finset.mem_filter.mp a.2).2.2⟩
    have himgS_inj : Function.Injective imgS := fun a₁ a₂ heq ↦ Subtype.ext (Subtype.ext
      (injective_moved_fst hP (Finset.mem_filter.mp a₁.2).2.1
        (Finset.mem_filter.mp a₂.2).2.1 (congrArg Subtype.val heq)))
    have heq_type : PermAvoid P c B F' F'next ≃
        {τ : PermDom F' B ≃ PermCod F'next B' // ∀ a : S, τ a.1 ≠ imgS a} :=
      Equiv.subtypeEquivRight fun τ ↦ ⟨fun h a heq ↦ h a.1 a.2 (congrArg Subtype.val heq),
        fun h a ha heq ↦ h ⟨a, ha⟩ (Subtype.ext heq)⟩
    have hS_le : S.card ≤ k - j - vc := by simpa [hcard_Dom] using Finset.card_le_univ S
    rw [Fintype.card_congr heq_type,
      card_equiv_avoid_inj (hcard_Dom.trans hcard_Cod.symm) S imgS himgS_inj, hcard_Dom]
    exact avoidMatchingCount_anti
      (card_permAvoidSet_ge hP c hFc hB_sub hB_card hF'_card hF'next_card) hS_le
  · have hinter_pos := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj_next)
    have hunion_lt : (F'next ∪ B').card < j + vc := by
      have h := Finset.card_union_add_card_inter F'next B'; omega
    have hlt_card : Fintype.card (PermDom F' B) < Fintype.card (PermCod F'next B') := by
      rw [hcard_Dom, hcard_Cod_eq]; omega
    have hempty : IsEmpty (PermAvoid P c B F' F'next) :=
      ⟨fun ⟨τ, _⟩ ↦ hlt_card.ne (Fintype.card_congr τ)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]; exact avoidMatchingCount_nonneg (by omega)

private noncomputable def permFiberMap {k ℓ j : ℕ} (hℓ : 2 ≤ ℓ)
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P) (v : Fin ℓ → ℕ) :
    {P' : Equiv.Perm (Fin k × Fin ℓ) //
      IsPerm (cycleBlowup k ℓ) P' ∧ fixedPerPart k ℓ (by omega) P' = j ∧
        ∀ c, (sharedArcVerts k ℓ P P' c).card = v c} →
      PermTarget k ℓ j P v := fun ⟨P', hP'perm, hP'j, hP'v⟩ ↦
  let B : ∀ c : Fin ℓ, ↑((Finset.univ \ fixedInPart k ℓ P c).powersetCard (v c)) := fun c ↦
    ⟨sharedArcVerts k ℓ P P' c, Finset.mem_powersetCard.mpr
      ⟨sharedArcVerts_subset_sdiff_fixedInPart P P' c, hP'v c⟩⟩
  let F' : ∀ c : Fin ℓ, ↑((Finset.univ \ (B c).1).powersetCard j) := fun c ↦
    ⟨fixedInPart k ℓ P' c, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, disjoint_fixedInPart_sharedArcVerts P P' c⟩,
        (card_fixedInPart_eq hℓ hP'perm c).trans hP'j⟩⟩
  let bf : PermBF k ℓ j P v := ⟨B, F'⟩
  let τ : ∀ c : Fin ℓ, PermAvoid P c (bf.1 c).1 (bf.2 c).1 (bf.2 (nextPart ℓ c)).1 := fun c ↦
    ⟨{ toFun := fun x ↦ ⟨(P' (x.1, c)).1, by
        intro hy
        have hsnd := snd_apply_eq_nextPart hP'perm fun h ↦ x.2 (Finset.mem_union_left _ h)
        rcases Finset.mem_union.mp hy with hyF' | hyB'
        · rw [mem_fixedInPart_iff] at hyF'
          have hpair : P' (x.1, c) = P' ((P' (x.1, c)).1, nextPart ℓ c) := by
            rw [hyF']; exact Prod.ext rfl hsnd
          exact nextPart_ne_self hℓ c (congrArg Prod.snd (P'.injective hpair)).symm
        · obtain ⟨x₀, hx₀, hEq⟩ := Finset.mem_image.mp hyB'
          have hx₀_sh := mem_sharedArcVerts_iff.mp hx₀
          have hpair₀ : P' (x₀, c) = ((P (x₀, c)).1, nextPart ℓ c) := hx₀_sh.2.trans
            (Prod.ext rfl (snd_apply_eq_nextPart hP fun h ↦ hx₀_sh.1 (mem_fixedInPart_iff.mp h)))
          have hpair : P' (x.1, c) = ((P' (x.1, c)).1, nextPart ℓ c) := Prod.ext rfl hsnd
          have hP'eq : P' (x.1, c) = P' (x₀, c) := by rw [hpair, hpair₀, hEq]
          have hxx₀ : x.1 = x₀ := congrArg Prod.fst (P'.injective hP'eq)
          exact x.2 (Finset.mem_union_right _ (hxx₀ ▸ hx₀))⟩
       invFun := fun y ↦ ⟨(P'.symm (y.1, nextPart ℓ c)).1, by
        intro hx
        have hP'eq := perm_apply_fst_symm_eq hP'perm fun h ↦ y.2 (Finset.mem_union_left _ h)
        rcases Finset.mem_union.mp hx with hxF' | hxB
        · rw [mem_fixedInPart_iff] at hxF'; rw [hxF'] at hP'eq
          exact nextPart_ne_self hℓ c (congrArg Prod.snd hP'eq).symm
        · have hfst := congrArg Prod.fst (hP'eq.symm.trans (mem_sharedArcVerts_iff.mp hxB).2)
          exact y.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hxB, hfst.symm⟩))⟩
       left_inv := fun x ↦ Subtype.ext (congrArg Prod.fst (perm_symm_fst_apply_eq hP'perm
        fun h ↦ x.2 (Finset.mem_union_left _ h)))
       right_inv := fun y ↦ Subtype.ext (congrArg Prod.fst (perm_apply_fst_symm_eq hP'perm
        fun h ↦ y.2 (Finset.mem_union_left _ h))) },
      fun a ha heq ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hEq : P' (a.1, c) = P (a.1, c) := Prod.ext heq
          ((snd_apply_eq_nextPart hP'perm fun h ↦ a.2 (Finset.mem_union_left _ h)).trans
            (snd_apply_eq_nextPart hP ha'.1).symm)
        exact a.2 (Finset.mem_union_right _ (mem_sharedArcVerts_iff.mpr
          ⟨fun h ↦ ha'.1 (mem_fixedInPart_iff.mpr h), hEq⟩))⟩
  ⟨bf, τ⟩

private lemma permFiberMap_injective {k ℓ j : ℕ} (hℓ : 2 ≤ ℓ)
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P) (v : Fin ℓ → ℕ) :
    Function.Injective (permFiberMap hℓ hP v (j := j)) := by
  rintro ⟨P₁, hP₁perm, hP₁j, hP₁v⟩ ⟨P₂, hP₂perm, hP₂j, hP₂v⟩ heq
  let evalAt (c : Fin ℓ) (x : Fin k) : PermTarget k ℓ j P v → Option (Fin k) := fun t ↦
    if hx : x ∉ (t.1.2 c).1 ∪ (t.1.1 c).1 then some ((t.2 c).1 ⟨x, hx⟩).1 else none
  refine Subtype.ext (Equiv.ext fun ⟨x, c⟩ ↦ ?_)
  have hB : sharedArcVerts k ℓ P P₁ c = sharedArcVerts k ℓ P P₂ c :=
    congrArg (fun t : PermTarget k ℓ j P v ↦ (t.1.1 c).1) heq
  have hF' : fixedInPart k ℓ P₁ c = fixedInPart k ℓ P₂ c :=
    congrArg (fun t : PermTarget k ℓ j P v ↦ (t.1.2 c).1) heq
  by_cases hxF' : x ∈ fixedInPart k ℓ P₁ c
  · exact (mem_fixedInPart_iff.mp hxF').trans (mem_fixedInPart_iff.mp (hF' ▸ hxF')).symm
  · by_cases hxB : x ∈ sharedArcVerts k ℓ P P₁ c
    · exact (mem_sharedArcVerts_iff.mp hxB).2.trans
        (mem_sharedArcVerts_iff.mp (hB ▸ hxB)).2.symm
    · have hx₁ : x ∉ fixedInPart k ℓ P₁ c ∪ sharedArcVerts k ℓ P P₁ c :=
        fun h ↦ (Finset.mem_union.mp h).elim hxF' hxB
      have hx₂ : x ∉ fixedInPart k ℓ P₂ c ∪ sharedArcVerts k ℓ P P₂ c := by
        simpa [hF', hB] using hx₁
      have hev := congrArg (evalAt c x) heq
      dsimp [evalAt, permFiberMap] at hev; simp only [hx₁, hx₂] at hev
      exact Prod.ext (Option.some.inj hev) ((snd_apply_eq_nextPart hP₁perm hxF').trans
        (snd_apply_eq_nextPart hP₂perm (hF' ▸ hxF')).symm)

private lemma card_permFiber_le {k ℓ i j : ℕ} (hℓ : 2 ≤ ℓ)
    {P : Equiv.Perm (Fin k × Fin ℓ)} (hP : IsPerm (cycleBlowup k ℓ) P)
    (hPi : fixedPerPart k ℓ (by omega) P = i) (v : Fin ℓ → ℕ) :
    (((permFinset (cycleBlowup k ℓ)).filter (fun P' ↦
        fixedPerPart k ℓ (by omega) P' = j ∧
          ∀ c, (sharedArcVerts k ℓ P P' c).card = v c)).card : ℝ) ≤
      ∏ c : Fin ℓ,
        ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) := by
  classical
  let filt := (permFinset (cycleBlowup k ℓ)).filter (fun P' ↦
    fixedPerPart k ℓ (by omega) P' = j ∧ ∀ c, (sharedArcVerts k ℓ P P' c).card = v c)
  have hterm_nn : ∀ c : Fin ℓ,
      0 ≤ ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
        avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) := fun c ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (avoidMatchingCount_nonneg (by omega))
  by_cases hvalid : ∀ c : Fin ℓ, v c ≤ k - i ∧ j ≤ k - v c
  · have hsub : filt.card ≤ Fintype.card (PermTarget k ℓ j P v) := by
      have hsub_eq : filt.card = Fintype.card {P' : Equiv.Perm (Fin k × Fin ℓ) //
          IsPerm (cycleBlowup k ℓ) P' ∧ fixedPerPart k ℓ (by omega) P' = j ∧
            ∀ c, (sharedArcVerts k ℓ P P' c).card = v c} :=
        (Fintype.card_of_subtype filt fun _ ↦ by simp [filt, mem_permFinset_iff]).symm
      rw [hsub_eq]; exact Fintype.card_le_of_injective _ (permFiberMap_injective hℓ hP v)
    have hsum_le : (filt.card : ℝ) ≤ ∑ _bf : PermBF k ℓ j P v,
        ∏ c : Fin ℓ, avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) := by
      refine (Nat.cast_le.mpr hsub).trans ?_; rw [Fintype.card_sigma]; push_cast
      refine Finset.sum_le_sum fun bf _ ↦ ?_; rw [Fintype.card_pi]; push_cast
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun c _ ↦ ?_
      have hBc := Finset.mem_powersetCard.mp (bf.1 c).2
      have hF'c := Finset.mem_powersetCard.mp (bf.2 c).2
      exact card_permAvoid_factor_le hP c ((card_fixedInPart_eq hℓ hP c).trans hPi) hBc.1 hBc.2
        hF'c.1 hF'c.2 (Finset.mem_powersetCard.mp (bf.2 (nextPart ℓ c)).2).2
        (by have := hvalid c; omega)
    have hcard_BF : (Fintype.card (PermBF k ℓ j P v) : ℝ) =
        (∏ c : Fin ℓ, ((k - i).choose (v c) : ℝ)) * (∏ c : Fin ℓ, ((k - v c).choose j : ℝ)) := by
      rw [Fintype.card_sigma]
      have hF'_const : ∀ B : (∀ c : Fin ℓ,
          ↑((Finset.univ \ fixedInPart k ℓ P c).powersetCard (v c))),
          (Fintype.card (∀ c : Fin ℓ, ↑((Finset.univ \ (B c).1).powersetCard j)) : ℝ) =
            ∏ c : Fin ℓ, ((k - v c).choose j : ℝ) := fun B ↦ by
        rw [Fintype.card_pi]; push_cast; refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [card_sdiff_powersetCard, (Finset.mem_powersetCard.mp (B c).2).2]
      push_cast; simp_rw [hF'_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_pi]; push_cast; congr 1
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [card_sdiff_powersetCard, (card_fixedInPart_eq hℓ hP c).trans hPi]
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_BF,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  · have hempty : filt = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro P' hP'; have hP'm := Finset.mem_filter.mp hP'
      refine hvalid fun c ↦ ⟨?_, ?_⟩
      · have hsub := Finset.card_le_card (sharedArcVerts_subset_sdiff_fixedInPart P P' c)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          card_fixedInPart_eq hℓ hP c, hPi, hP'm.2.2 c] at hsub; exact hsub
      · have hcard := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
          disjoint_fixedInPart_sharedArcVerts P P' c⟩)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          card_fixedInPart_eq hℓ (mem_permFinset_iff.mp hP'm.1) c, hP'm.2.1, hP'm.2.2 c] at hcard
        exact hcard
    change (filt.card : ℝ) ≤ _; rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact Finset.prod_nonneg fun c _ ↦ hterm_nn c

/-- Combinatorial upper bound for the second moment `E[Y^2]` of the permutation count in
`G_{k, ℓ}(m)` when `2 ≤ ℓ` and `2 * k * ℓ ≤ m`. -/
theorem unifExpect_permRV_sq_le_decomp {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 * k * ℓ ≤ m) :
    unifExpect k ℓ m (fun E ↦ (permRV k ℓ E) ^ 2) ≤
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (k + 1),
          ∑ b ∈ Finset.range (k * ℓ + 1),
            (((k ^ 2 * ℓ - (2 * k * ℓ - (i + j) * ℓ - b)).choose
                (m - (2 * k * ℓ - (i + j) * ℓ - b)) : ℝ) /
              ((k ^ 2 * ℓ).choose m : ℝ)) *
              (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
              ∑ v ∈ compSet ℓ b,
                ∏ c : Fin ℓ,
                  ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
                    avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) := by
  rw [unifExpect_permRV_sq_eq_sum hℓ hm]
  let f : ℕ → ℝ := fun t ↦ ((k ^ 2 * ℓ - t).choose (m - t) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by dsimp [f]; positivity
  have hmaps_ij : (permFinset (cycleBlowup k ℓ) : Set (Equiv.Perm (Fin k × Fin ℓ))).MapsTo
      (fun P ↦ fixedPerPart k ℓ (by omega) P) (Finset.range (k + 1)) := fun P _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]; exact fixedPerPart_le (by omega) P
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_ij]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hinner : ∀ P ∈ (permFinset (cycleBlowup k ℓ)).filter
      (fun P ↦ fixedPerPart k ℓ (by omega) P = i),
      (∑ P' ∈ permFinset (cycleBlowup k ℓ), f (permArcs P ∪ permArcs P').card) ≤
        ∑ j ∈ Finset.range (k + 1),
          ∑ b ∈ Finset.range (k * ℓ + 1),
            f (2 * k * ℓ - (i + j) * ℓ - b) *
              ∑ v ∈ compSet ℓ b,
                ∏ c : Fin ℓ,
                  ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
                    avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) := by
    intro P hPm
    have hPm' := Finset.mem_filter.mp hPm; have hP := mem_permFinset_iff.mp hPm'.1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_ij]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let S_j := (permFinset (cycleBlowup k ℓ)).filter (fun P' ↦ fixedPerPart k ℓ (by omega) P' = j)
    have hS : ∀ P' ∈ S_j, IsPerm (cycleBlowup k ℓ) P' ∧ fixedPerPart k ℓ (by omega) P' = j :=
      fun P' hP' ↦ ⟨mem_permFinset_iff.mp (Finset.mem_filter.mp hP').1,
        (Finset.mem_filter.mp hP').2⟩
    rw [sum_shared_fiberwise hℓ hP hPm'.2 S_j hS f]
    refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ ↦ ?_) (hf_nn _)
    have hfilt_eq : S_j.filter (fun P' ↦ (fun c ↦ (sharedArcVerts k ℓ P P' c).card) = v) =
        (permFinset (cycleBlowup k ℓ)).filter (fun P' ↦
          fixedPerPart k ℓ (by omega) P' = j ∧
            ∀ c, (sharedArcVerts k ℓ P P' c).card = v c) := by
      ext P'; simp [S_j, Finset.mem_filter, funext_iff, and_assoc]
    rw [hfilt_eq]; exact card_permFiber_le hℓ hP hPm'.2 v
  refine (Finset.sum_le_sum hinner).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_permFinset_fixedPerPart k ℓ i hℓ]; push_cast
  rw [choose_mul_sub_factorial_eq_div hik, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

end PermSecondMoment

end Papers.arxiv_2101_02995
