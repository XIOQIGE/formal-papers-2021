module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Saucan, "Hypernetworks: From Posets to
   Geometry", arXiv:2101.06429, https://arxiv.org/abs/2101.06429. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06429.DirectedEuler
public import Papers.arxiv_2101_06429.OrderComplexEuler

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on genuine mathematical carriers satisfying all standing and local
assumptions of Emil Saucan, *Hypernetworks: From Posets to Geometry* (`arXiv:2101.06429`),
witnessing the seven statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2101_06429.erratum_dag_not_ranked_witness`: an acyclic `5`-vertex directed
  network whose reachability poset is not ranked (`main.tex` §2.2, line 150).
- `Papers.arxiv_2101_06429.erratum_coveringChainComplex_not_downward_closed`: covering chains on
  `Fin 3` fail downward closure under nonempty subsets (`main.tex` §2.3, line 157).
- `Papers.arxiv_2101_06429.erratum_inclusiveParallel_breaks_ricci_and_gaussBonnet`: inclusive-OR
  edge parallelism breaks Forman–Ricci curvature and Gauss–Bonnet on the `2`-simplex `Fin 3`
  (`main.tex` §2.4, line 204).
- `Papers.arxiv_2101_06429.erratum_R2_constant_eq_24_false`: `1 + 6 * 3 + 3^2 ≠ 24` and
  `curvR2` evaluates to `10 ≠ 24` on the `2`-simplex `Fin 3` (`main.tex` §2.5, line 243).
- `Papers.arxiv_2101_06429.erratum_gaussBonnet_plus_false`: literal `eq:Bloch-GaussBonnet+`
  fails on the `2`-simplex `Fin 3` (`main.tex` §2.5, lines 251–253).
- `Papers.arxiv_2101_06429.erratum_gaussBonnet_plusplus_false`: literal `eq:Bloch-GaussBonnet++`
  fails on the `2`-simplex `Fin 3` (`main.tex` §2.5, lines 259–261).
- `Papers.arxiv_2101_06429.erratum_directedEulerChar_28_false`: literal `χ_{I/O}` with `+ 28`
  fails on `directedTriangleComplex` (`main.tex` §3, lines 296–301).

## Source correspondence

- `main.tex` lines 150, 157, 204, 243, 251–253, 259–261, 296–301.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06429

section Errata1_AcyclicDigraphNotRanked

/-- Directed arcs of a `5`-vertex acyclic network with paths `0 → 1 → 2 → 4` (length `3`) and
`0 → 3 → 4` (length `2`), both saturated in the reachability poset. -/
private def unrankedDagRel (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

private lemma unrankedDagRel_lt {u v : Fin 5} (h : unrankedDagRel u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma unrankedDagRel_acyclic : ∀ v : Fin 5, ¬ Relation.TransGen unrankedDagRel v v := by
  intro v hv
  have hlt : ∀ a b : Fin 5, Relation.TransGen unrankedDagRel a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact unrankedDagRel_lt h
    | tail _ hbc ih => exact ih.trans (unrankedDagRel_lt hbc)
  exact lt_irrefl v (hlt v v hv)

/-- Disproof for `main.tex` line 150: a finite acyclic directed network (`5` vertices,
strictly increasing arcs) whose induced reachability poset `dagPartialOrder` is not ranked. -/
theorem erratum_dag_not_ranked_witness :
    ∃ (V : Type) (_ : Finite V) (R : V → V → Prop)
      (hacyc : ∀ v : V, ¬ Relation.TransGen R v v),
      ¬ @IsRanked V (dagPartialOrder R hacyc) := by
  let P : PartialOrder (Fin 5) := dagPartialOrder unrankedDagRel unrankedDagRel_acyclic
  refine ⟨Fin 5, inferInstance, unrankedDagRel, unrankedDagRel_acyclic, ?_⟩
  rintro ⟨ρ, _, hcov⟩
  have hreach : ∀ a b : Fin 5, Relation.ReflTransGen unrankedDagRel a b → a = b ∨
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
      (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by
    intro a b hab
    induction hab with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rcases ih with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        all_goals simp_all
  have mkCov : ∀ a b : Fin 5, a ≠ b → unrankedDagRel a b →
      (∀ r : Fin 5, Relation.ReflTransGen unrankedDagRel a r →
        Relation.ReflTransGen unrankedDagRel r b → r = a ∨ r = b) →
      @CovBy (Fin 5) P.toLT a b := by
    intro a b hab hrel hbet
    refine (@covBy_iff_lt_and_not_exists_between (Fin 5) P a b).mpr
      ⟨@lt_of_le_of_ne (Fin 5) P a b (.single hrel) hab, ?_⟩
    rintro ⟨r, har, hrb⟩
    rcases hbet r (@le_of_lt (Fin 5) P.toPreorder a r har)
        (@le_of_lt (Fin 5) P.toPreorder r b hrb) with rfl | rfl
    · exact @ne_of_lt (Fin 5) P.toPreorder _ _ har rfl
    · exact @ne_of_lt (Fin 5) P.toPreorder _ _ hrb rfl
  have c01 : @CovBy (Fin 5) P.toLT 0 1 := mkCov 0 1 (by decide)
    (Or.inl ⟨rfl, rfl⟩) fun r h1 h2 ↦ by
      have hr1 := hreach 0 r h1
      have hr2 := hreach r 1 h2
      fin_cases r <;> simp_all
  have c12 : @CovBy (Fin 5) P.toLT 1 2 := mkCov 1 2 (by decide)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun r h1 h2 ↦ by
      have hr1 := hreach 1 r h1
      have hr2 := hreach r 2 h2
      fin_cases r <;> simp_all
  have c24 : @CovBy (Fin 5) P.toLT 2 4 := mkCov 2 4 (by decide)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun r h1 h2 ↦ by
      have hr1 := hreach 2 r h1
      have hr2 := hreach r 4 h2
      fin_cases r <;> simp_all
  have c03 : @CovBy (Fin 5) P.toLT 0 3 := mkCov 0 3 (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) fun r h1 h2 ↦ by
      have hr1 := hreach 0 r h1
      have hr2 := hreach r 3 h2
      fin_cases r <;> simp_all
  have c34 : @CovBy (Fin 5) P.toLT 3 4 := mkCov 3 4 (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) fun r h1 h2 ↦ by
      have hr1 := hreach 3 r h1
      have hr2 := hreach r 4 h2
      fin_cases r <;> simp_all
  have e1 := hcov 0 1 c01
  have e2 := hcov 1 2 c12
  have e3 := hcov 2 4 c24
  have e4 := hcov 0 3 c03
  have e5 := hcov 3 4 c34
  omega

end Errata1_AcyclicDigraphNotRanked

section Errata2_CoveringOrderComplex

/-- Disproof for `main.tex` line 157: defining simplices of `Δ(P)` as covering chains
`p_0 ⋖ p_1 ⋖ ... ⋖ p_m` is not closed under taking nonempty faces on the finite ranked poset
`Fin 3`: `{0, 1, 2}` is a covering chain `0 ⋖ 1 ⋖ 2`, yet its nonempty subset `{0, 2}` is not a
covering chain. -/
theorem erratum_coveringChainComplex_not_downward_closed :
    let isCoveringChain (σ : Finset (Fin 3)) : Prop :=
      σ.Nonempty ∧
        ∃ (k : ℕ) (f : Fin (k + 1) → Fin 3),
          (∀ i : Fin k, f i.castSucc ⋖ f i.succ) ∧
          σ = Finset.univ.image f
    ∃ (σ τ : Finset (Fin 3)),
      isCoveringChain σ ∧ τ ⊆ σ ∧ τ.Nonempty ∧ ¬ isCoveringChain τ := by
  intro isCoveringChain
  have c01 : (0 : Fin 3) ⋖ 1 := by
    refine covBy_iff_lt_and_not_exists_between.mpr ⟨by decide, ?_⟩
    rintro ⟨r, h1, h2⟩
    fin_cases r <;> simp_all
  have c12 : (1 : Fin 3) ⋖ 2 := by
    refine covBy_iff_lt_and_not_exists_between.mpr ⟨by decide, ?_⟩
    rintro ⟨r, h1, h2⟩
    fin_cases r <;> simp_all
  have hc : isCoveringChain {0, 1, 2} := by
    refine ⟨⟨0, by simp⟩, 2, id, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact c01
      · exact c12
    · ext x; fin_cases x <;> simp
  refine ⟨{0, 1, 2}, {0, 2}, hc, fun x hx ↦ by simp at hx ⊢; tauto, ⟨0, by simp⟩, ?_⟩
  rintro ⟨_, k, f, hf, hEq⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hc1 : ({0, 2} : Finset (Fin 3)).card ≤ 1 := by
      rw [hEq]
      exact Finset.card_image_le.trans (by simp)
    have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    omega
  · have hstep0 : f ⟨0, Nat.succ_pos k⟩ ⋖ f ⟨1, by omega⟩ := hf ⟨0, hkpos⟩
    have h0mem : f ⟨0, Nat.succ_pos k⟩ ∈ ({0, 2} : Finset (Fin 3)) :=
      hEq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
    have h1mem : f ⟨1, by omega⟩ ∈ ({0, 2} : Finset (Fin 3)) :=
      hEq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
    have hlt01 := hstep0.lt
    rcases h0mem with h0 | h0 <;> rcases h1mem with h1' | h1' <;> rw [h0, h1'] at hstep0 hlt01
    · exact lt_irrefl _ hlt01
    · exact hstep0.2 (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
    · exact absurd hlt01 (by decide)
    · exact lt_irrefl _ hlt01

end Errata2_CoveringOrderComplex

section Errata3_To_7_CurvatureAndGaussBonnet

/-- Disproof for `main.tex` line 204: on the full `2`-simplex `⊤` on `Fin 3`, every pair of
distinct edges is inclusive-parallel, yielding `2` inclusive-parallel edges for `{0, 1}`, hence
inclusive `Ric_F = 1 - 2 + 2 = 1` instead of `3`, violating combinatorial Gauss–Bonnet
(`0 - 3 + 10 = 7 ≠ 1`). -/
theorem erratum_inclusiveParallel_breaks_ricci_and_gaussBonnet :
    let K := (⊤ : AbstractSimplicialComplex (Fin 3))
    let hK : K.faces.Finite := Set.toFinite _
    let inclusiveParallel (e₁ e₂ : Finset (Fin 3)) : Prop :=
      e₁ ∈ K ∧ e₂ ∈ K ∧ e₁.card = 2 ∧ e₂.card = 2 ∧ e₁ ≠ e₂ ∧
        ((∃ t ∈ K, t.card = 3 ∧ e₁ ⊆ t ∧ e₂ ⊆ t) ∨ (∃ v : Fin 3, v ∈ e₁ ∧ v ∈ e₂))
    let incParFinset (e : Finset (Fin 3)) : Finset (Finset (Fin 3)) := by
      classical exact (faceFinset K hK 1).filter fun ê ↦ inclusiveParallel e ê
    let incRicF (e : Finset (Fin 3)) : ℤ :=
      ((trianglesContainingEdge K hK e).card : ℤ) - ((incParFinset e).card : ℤ) + 2
    incRicF {0, 1} = 1 ∧
      ricF K hK {0, 1} = 3 ∧
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
          (∑ e ∈ faceFinset K hK 1, (incRicF e : ℚ)) +
          (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) ≠
        (K.eulerChar : ℚ) := by
  classical
  intro K hK inclusiveParallel incParFinset incRicF
  have h1 : incRicF {0, 1} = 1 := by
    have htri : trianglesContainingEdge K hK {0, 1} = {{0, 1, 2}} := by
      ext t
      simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
        Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      constructor
      · rintro ⟨⟨_, ht3⟩, hsub⟩
        have ht : t ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun x _ ↦ by fin_cases x <;> simp
        exact Finset.eq_of_subset_of_card_le ht (by rw [ht3]; decide)
      · rintro rfl; exact ⟨⟨⟨0, by simp⟩, by decide⟩, by decide⟩
    have hpar : incParFinset {0, 1} = {{0, 2}, {1, 2}} := by
      ext ê
      simp only [incParFinset, Finset.mem_filter, mem_faceFinset_iff, inclusiveParallel,
        K, TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hê2⟩, _, _, _, _, hne, _⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hê2
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact absurd rfl hne
          | exact absurd (Finset.pair_comm _ _) hne
          | exact Or.inl rfl
          | exact Or.inr rfl
          | exact Or.inl (Finset.pair_comm _ _)
          | exact Or.inr (Finset.pair_comm _ _)
      · rintro (rfl | rfl)
        · refine ⟨⟨⟨0, by simp⟩, by decide⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, by decide, by decide,
            by decide, Or.inr ⟨0, by simp, by simp⟩⟩
        · refine ⟨⟨⟨1, by simp⟩, by decide⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, by decide, by decide,
            by decide, Or.inr ⟨1, by simp, by simp⟩⟩
    dsimp only [incRicF]
    rw [htri, hpar]
    decide
  have hric : ricF K hK {0, 1} = 3 := filledTriangle_gauss_bonnet_witness.2.2.2.1
  have hF1 : faceFinset K hK 1 = {{0, 1}, {0, 2}, {1, 2}} := by
    ext e
    simp only [mem_faceFinset_iff, K, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact Or.inl (Finset.pair_comm _ _)
        | exact Or.inr (Or.inl (Finset.pair_comm _ _))
        | exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · rintro (rfl | rfl | rfl) <;> exact ⟨Finset.insert_nonempty _ _, by decide⟩
  have hinc_all : ∀ e ∈ faceFinset K hK 1, incRicF e = 1 := by
    intro e he
    rw [hF1] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact h1
    · have htri : trianglesContainingEdge K hK {0, 2} = {{0, 1, 2}} := by
        ext t
        simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
          Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
        constructor
        · rintro ⟨⟨_, ht3⟩, _⟩
          have ht : t ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun x _ ↦ by fin_cases x <;> simp
          exact Finset.eq_of_subset_of_card_le ht (by rw [ht3]; decide)
        · rintro rfl; exact ⟨⟨⟨0, by simp⟩, by decide⟩, by decide⟩
      have hpar : incParFinset {0, 2} = {{0, 1}, {1, 2}} := by
        ext ê
        simp only [incParFinset, Finset.mem_filter, mem_faceFinset_iff, inclusiveParallel,
          K, TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hê2⟩, _, _, _, _, hne, _⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hê2
          fin_cases a <;> fin_cases b <;>
            first
            | exact absurd rfl hab
            | exact absurd rfl hne
            | exact absurd (Finset.pair_comm _ _) hne
            | exact Or.inl rfl
            | exact Or.inr rfl
            | exact Or.inl (Finset.pair_comm _ _)
            | exact Or.inr (Finset.pair_comm _ _)
        · rintro (rfl | rfl)
          · refine ⟨⟨⟨0, by simp⟩, by decide⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, by decide, by decide,
              by decide, Or.inr ⟨0, by simp, by simp⟩⟩
          · refine ⟨⟨⟨1, by simp⟩, by decide⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, by decide, by decide,
              by decide, Or.inr ⟨2, by simp, by simp⟩⟩
      dsimp only [incRicF]; rw [htri, hpar]; decide
    · have htri : trianglesContainingEdge K hK {1, 2} = {{0, 1, 2}} := by
        ext t
        simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
          Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
        constructor
        · rintro ⟨⟨_, ht3⟩, _⟩
          have ht : t ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun x _ ↦ by fin_cases x <;> simp
          exact Finset.eq_of_subset_of_card_le ht (by rw [ht3]; decide)
        · rintro rfl; exact ⟨⟨⟨0, by simp⟩, by decide⟩, by decide⟩
      have hpar : incParFinset {1, 2} = {{0, 1}, {0, 2}} := by
        ext ê
        simp only [incParFinset, Finset.mem_filter, mem_faceFinset_iff, inclusiveParallel,
          K, TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hê2⟩, _, _, _, _, hne, _⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hê2
          fin_cases a <;> fin_cases b <;>
            first
            | exact absurd rfl hab
            | exact absurd rfl hne
            | exact absurd (Finset.pair_comm _ _) hne
            | exact Or.inl rfl
            | exact Or.inr rfl
            | exact Or.inl (Finset.pair_comm _ _)
            | exact Or.inr (Finset.pair_comm _ _)
        · rintro (rfl | rfl)
          · refine ⟨⟨⟨0, by simp⟩, by decide⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, by decide, by decide,
              by decide, Or.inr ⟨1, by simp, by simp⟩⟩
          · refine ⟨⟨⟨0, by simp⟩, by decide⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, by decide, by decide,
              by decide, Or.inr ⟨2, by simp, by simp⟩⟩
      dsimp only [incRicF]; rw [htri, hpar]; decide
  have hgb := filledTriangle_gauss_bonnet_witness.2.2.2.2
  have hric_sum : (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) = 9 := by
    rw [hF1]
    have hdisj : ({0, 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      decide
    have hdisj2 : ({0, 2} : Finset (Fin 3)) ≠ ({1, 2} : Finset (Fin 3)) := by decide
    have hc_e : ∀ e ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
        ricF K hK e = 3 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hric
      · rw [ricF_eq K hK (by decide)
          (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, by simp⟩)]
        have htri : (trianglesContainingEdge K hK {0, 2}).card = 1 := by
          have : trianglesContainingEdge K hK {0, 2} = {{0, 1, 2}} := by
            ext t; simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
              Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
            exact ⟨fun ⟨⟨_, hc⟩, _⟩ ↦ Finset.eq_of_subset_of_card_le
              (fun x _ ↦ by fin_cases x <;> simp) (by rw [hc]; decide),
              fun h ↦ h ▸ ⟨⟨⟨0, by simp⟩, by decide⟩, by decide⟩⟩
          rw [this]; decide
        have hd0 : vertexDegree K hK 0 = 2 := by simpa [K] using vertexDegree_top (0 : Fin 3)
        have hd2 : vertexDegree K hK 2 = 2 := by simpa [K] using vertexDegree_top (2 : Fin 3)
        rw [htri, hd0, hd2]; norm_num
      · rw [ricF_eq K hK (by decide)
          (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨1, by simp⟩)]
        have htri : (trianglesContainingEdge K hK {1, 2}).card = 1 := by
          have : trianglesContainingEdge K hK {1, 2} = {{0, 1, 2}} := by
            ext t; simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
              Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
            exact ⟨fun ⟨⟨_, hc⟩, _⟩ ↦ Finset.eq_of_subset_of_card_le
              (fun x _ ↦ by fin_cases x <;> simp) (by rw [hc]; decide),
              fun h ↦ h ▸ ⟨⟨⟨0, by simp⟩, by decide⟩, by decide⟩⟩
          rw [this]; decide
        have hd1 : vertexDegree K hK 1 = 2 := by simpa [K] using vertexDegree_top (1 : Fin 3)
        have hd2 : vertexDegree K hK 2 = 2 := by simpa [K] using vertexDegree_top (2 : Fin 3)
        rw [htri, hd1, hd2]; norm_num
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hc_e e he], Finset.sum_insert hdisj,
      Finset.sum_pair hdisj2]
    norm_num
  have hinc_sum : (∑ e ∈ faceFinset K hK 1, (incRicF e : ℚ)) = 3 := by
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hinc_all e he], hF1]
    have hdisj : ({0, 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      decide
    have hdisj2 : ({0, 2} : Finset (Fin 3)) ≠ ({1, 2} : Finset (Fin 3)) := by decide
    rw [Finset.sum_insert hdisj, Finset.sum_pair hdisj2]
    norm_num
  refine ⟨h1, hric, ?_⟩
  have he : (K.eulerChar : ℚ) = 1 := by
    have := filledTriangle_gauss_bonnet_witness.2.1
    exact_mod_cast this
  rw [he]
  intro hbad
  rw [hinc_sum] at hbad
  rw [hric_sum] at hgb
  linarith

/-- Disproof for `main.tex` line 243 (`eq:R0R2+`): `1 + 6 * 3 + 3^2 = 28 ≠ 24`, and on the full
`2`-simplex on `Fin 3`, the canonical curvature `curvR2` evaluates to `10 ≠ 24`. -/
theorem erratum_R2_constant_eq_24_false :
    (1 + 6 * 3 + 3 ^ 2 : ℤ) ≠ 24 ∧
      curvR2 (⊤ : AbstractSimplicialComplex (Fin 3)) (Set.toFinite _) {0, 1, 2} = 10 := by
  refine ⟨by decide, curvR2_eq_ten ?_⟩
  rw [mem_faceFinset_iff]
  exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, by simp⟩, by decide⟩

/-- Disproof for `main.tex` lines 251–253 (`eq:Bloch-GaussBonnet+`): on the `2`-simplex `⊤`
on `Fin 3`, the literal formula over `F_2` with `+ 24` evaluates to `0 - 3 + 24 = 21 ≠ 1`, and
even with the index repaired to `F_1` while keeping `+ 24` it evaluates to `0 - 9 + 24 = 15 ≠ 1`.
-/
theorem erratum_gaussBonnet_plus_false :
    let K := (⊤ : AbstractSimplicialComplex (Fin 3))
    let hK : K.faces.Finite := Set.toFinite _
    ((K.eulerChar : ℚ) ≠
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
        (∑ e ∈ faceFinset K hK 2, (ricF K hK e : ℚ)) + 24) ∧
    ((K.eulerChar : ℚ) ≠
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
        (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) + 24) := by
  intro K hK
  have he : (K.eulerChar : ℚ) = 1 := by
    exact_mod_cast filledTriangle_gauss_bonnet_witness.2.1
  have hF0 : (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) = 0 := by
    classical
    have hf0 : faceFinset K hK 0 = {{0}, {1}, {2}} := by
      ext σ; simp only [mem_faceFinset_iff, K, TauCeti.AbstractSimplicialComplex.mem_top_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hc⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases a <;> simp
      · rintro (rfl | rfl | rfl) <;> exact ⟨Finset.singleton_nonempty _, by decide⟩
    have hv : ∀ v : Fin 3, curvR0 K hK {v} = 0 := fun v ↦ by
      rw [curvR0_singleton]
      have hdv : vertexDegree K hK v = 2 := by simpa [K] using vertexDegree_top v
      rw [hdv]
      norm_num
    rw [hf0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hv 0, hv 1, hv 2]
    norm_num
  have hf2 : faceFinset K hK 2 = {{0, 1, 2}} := by
    ext t; simp only [mem_faceFinset_iff, K, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
      (by rw [hc]; decide), fun h ↦ h ▸ ⟨⟨0, by simp⟩, by decide⟩⟩
  have hF2 : (∑ e ∈ faceFinset K hK 2, (ricF K hK e : ℚ)) = 3 := by
    rw [hf2, Finset.sum_singleton, ricF_def]
    have htri : trianglesContainingEdge K hK {0, 1, 2} = {{0, 1, 2}} := by
      ext t; simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
        Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      constructor
      · rintro ⟨⟨_, hc⟩, _⟩
        exact Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
          (by rw [hc]; decide)
      · rintro rfl
        exact ⟨⟨⟨0, by simp⟩, by decide⟩, Finset.Subset.rfl⟩
    have hpar : parallelEdges K hK {0, 1, 2} = ∅ := by
      ext ê
      simp only [Finset.notMem_empty, iff_false]
      intro h
      have hcard : ({0, 1, 2} : Finset (Fin 3)).card = 2 :=
        (mem_parallelEdges_iff.mp h).2.2.2.2.1
      revert hcard
      decide
    rw [htri, hpar]
    norm_num
  have hF1 : (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) = 9 := by
    have hgb := filledTriangle_gauss_bonnet_witness.2.2.2.2
    have hR2 : (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 10 := by
      rw [hf2, Finset.sum_singleton, curvR2_eq_ten]
      rw [hf2]
      exact Finset.mem_singleton_self _
    rw [hF0, hR2] at hgb
    linarith
  constructor <;> intro heq
  · rw [he, hF0, hF2] at heq; norm_num at heq
  · rw [he, hF0, hF1] at heq; norm_num at heq

/-- Disproof for `main.tex` lines 259–261 (`eq:Bloch-GaussBonnet++`): on the `2`-simplex `⊤` on
`Fin 3`, the literal formula over `F_2` with `9 * #{t > e}`, `+ ∑ deg(v)`, and `+ 24` evaluates to
`0 - (4 + 9 * 1 + 6) + 24 = 5 ≠ 1`, and with the index repaired to `F_1` evaluates to
`0 - 3 * (4 + 9 * 1 + 4) + 24 = -27 ≠ 1`. -/
theorem erratum_gaussBonnet_plusplus_false :
    let K := (⊤ : AbstractSimplicialComplex (Fin 3))
    let hK : K.faces.Finite := Set.toFinite _
    ((K.eulerChar : ℚ) ≠
      (∑ v : Fin 3, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) -
          (vertexDegree K hK v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset K hK 2,
          (4 + 9 * ((trianglesContainingEdge K hK e).card : ℚ) +
            ∑ v ∈ e, (vertexDegree K hK v : ℚ))) + 24) ∧
    ((K.eulerChar : ℚ) ≠
      (∑ v : Fin 3, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) -
          (vertexDegree K hK v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset K hK 1,
          (4 + 9 * ((trianglesContainingEdge K hK e).card : ℚ) +
            ∑ v ∈ e, (vertexDegree K hK v : ℚ))) + 24) := by
  intro K hK
  have he : (K.eulerChar : ℚ) = 1 := by
    exact_mod_cast filledTriangle_gauss_bonnet_witness.2.1
  have hd : ∀ v : Fin 3, vertexDegree K hK v = 2 := fun v ↦ by
    simpa [K] using vertexDegree_top v
  have hf2 : faceFinset K hK 2 = {{0, 1, 2}} := by
    ext t; simp only [mem_faceFinset_iff, K, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
      (by rw [hc]; decide), fun h ↦ h ▸ ⟨⟨0, by simp⟩, by decide⟩⟩
  have htri : ∀ e : Finset (Fin 3), e ∈ K → trianglesContainingEdge K hK e = {{0, 1, 2}} :=
    fun e _ ↦ by
      ext t; simp only [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff,
        Finset.mem_singleton, K, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      exact ⟨fun ⟨⟨_, hc⟩, _⟩ ↦ Finset.eq_of_subset_of_card_le
        (fun x _ ↦ by fin_cases x <;> simp) (by rw [hc]; decide),
        fun h ↦ h ▸ ⟨⟨⟨0, by simp⟩, by decide⟩, fun x _ ↦ by fin_cases x <;> simp⟩⟩
  have hsum_v :
      (∑ v : Fin 3, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) -
          (vertexDegree K hK v : ℚ) ^ 2)) = 0 := by
    simp_rw [hd]
    norm_num
  constructor <;> intro heq
  · rw [he, hsum_v, hf2, Finset.sum_singleton,
      htri _ (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, by simp⟩)] at heq
    have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    simp_rw [hd, Finset.sum_const, nsmul_eq_mul, hc3] at heq
    norm_num at heq
  · have hterm : ∀ e ∈ faceFinset K hK 1,
        (4 + 9 * ((trianglesContainingEdge K hK e).card : ℚ) +
          ∑ v ∈ e, (vertexDegree K hK v : ℚ)) = 17 := fun e he1 ↦ by
      obtain ⟨heK, he2⟩ := mem_faceFinset_iff.mp he1
      rw [htri e heK, Finset.card_singleton]
      simp_rw [hd, Finset.sum_const, nsmul_eq_mul, he2]
      norm_num
    have hf1 : (faceFinset K hK 1).card = 3 := by
      rw [card_faceFinset_eq_faceCount, K.faceCount_def]
      have hpre : K.toPreAbstractSimplicialComplex =
          PreAbstractSimplicialComplex.simplex Finset.univ := by
        ext σ
        change σ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)) ↔
          σ ∈ PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 3))
        rw [TauCeti.AbstractSimplicialComplex.mem_top_iff, PreAbstractSimplicialComplex.mem_simplex]
        simp [Finset.subset_univ]
      rw [hpre, PreAbstractSimplicialComplex.faceCount_simplex]
      decide
    rw [he, hsum_v, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hf1] at heq
    norm_num at heq

/-- Disproof for `main.tex` lines 296–301 (`χ_{I/O}` with `+ 28 * #orientedTriangles`): on
`directedTriangleComplex`, the literal `+ 28` expression evaluates to `19 ≠ 1`. -/
theorem erratum_directedEulerChar_28_false :
    let D := directedTriangleComplex
    (∑ v : Fin 3, (1 + (3 : ℚ) / 2 * (D.ioDegree v : ℚ) - (D.ioDegree v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset D.complex D.finite_faces 1,
          (4 + 3 * ((D.orientedTrianglesContainingEdge e).card : ℚ) -
            ∑ v ∈ e, (D.ioDegree v : ℚ))) +
        28 * (D.orientedTriangles.card : ℚ) ≠
      D.directedEulerChar := by
  intro D heq
  have hdiff : D.directedEulerChar =
      (∑ v : Fin 3, (1 + (3 : ℚ) / 2 * (D.ioDegree v : ℚ) - (D.ioDegree v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset D.complex D.finite_faces 1,
          (4 + 3 * ((D.orientedTrianglesContainingEdge e).card : ℚ) -
            ∑ v ∈ e, (D.ioDegree v : ℚ))) +
        10 * (D.orientedTriangles.card : ℚ) := rfl
  have hc : D.orientedTriangles.card = 1 := by
    rw [show D.orientedTriangles = {{0, 1, 2}} from directedTriangleComplex_orientedTriangles]
    decide
  rw [hdiff, hc] at heq
  norm_num at heq

end Errata3_To_7_CurvatureAndGaussBonnet

end Papers.arxiv_2101_06429
