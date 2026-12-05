module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2110_05230.PermSumSubmatrix
import Papers.arxiv_2110_05230.BipartiteGreedy
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Bipartite Correspondence and List Packing via the Lovász Local Lemma

This module completes Section 7 of *Packing list-colourings* (`listpack.tex:1053-1100`,
`327-329`, `204-206`), using standard Lean axioms only:
- `isDPPackable_bipartite_of_lll`, `lem_bipartite`, and `lem_bipartite_list`: repaired bipartite
  packing theorem (`lem:bipartite`) for `0 < ε < 1`, proved via the symmetric Lovász Local Lemma
  and `cor_low_probability_zerotransversal_sharp`;
- `counterexample_lem_bipartite`: refutation of the literal unguarded statement of `lem:bipartite`
  without `ε < 1` (at `ε = 10` on complete bipartite graphs `K_{ΔB, ΔA}`);
- `thm_bipartitecorr` and `thm_bipartite`: asymptotic upper bounds
  `χ_c⋆(G) ≤ (1 + ε) Δ / log Δ` and `χ_ℓ⋆(G) ≤ (1 + ε) Δ / log Δ` for bipartite graphs of maximum
  degree at most `Δ`.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset MeasureTheory ProbabilityTheory Filter

section PartialMatchingExtension

/-- Any partial matching between two `k`-element fibers of a `DPCover` extends to a permutation of
`Fin k`. -/
private lemma exists_perm_extending_dpCover {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : G.DPCover (fun _ ↦ k)) (a b : V) :
    ∃ m : Equiv.Perm (Fin k), ∀ x y : Fin k, C.graph.Adj ⟨a, x⟩ ⟨b, y⟩ → m x = y := by
  classical
  by_cases hab : G.Adj a b
  · let S : Finset (Fin k) :=
      Finset.univ.filter fun x ↦ ∃ y : Fin k, C.graph.Adj ⟨a, x⟩ ⟨b, y⟩
    let T : Finset (Fin k) :=
      Finset.univ.filter fun y ↦ ∃ x : Fin k, C.graph.Adj ⟨a, x⟩ ⟨b, y⟩
    have hS : ∀ x : S, ∃ y : Fin k, C.graph.Adj ⟨a, x.1⟩ ⟨b, y⟩ :=
      fun x ↦ (Finset.mem_filter.mp x.2).2
    have hT : ∀ y : T, ∃ x : Fin k, C.graph.Adj ⟨a, x⟩ ⟨b, y.1⟩ :=
      fun y ↦ (Finset.mem_filter.mp y.2).2
    let eST : S ≃ T :=
      { toFun := fun x ↦
          ⟨(hS x).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, (hS x).choose_spec⟩⟩
        invFun := fun y ↦
          ⟨(hT y).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1, (hT y).choose_spec⟩⟩
        left_inv := fun x ↦ Subtype.ext <|
          C.adj_unique_left hab _ _ _ (hT _).choose_spec (hS x).choose_spec
        right_inv := fun y ↦ Subtype.ext <|
          C.adj_unique_right hab _ _ _ (hS _).choose_spec (hT y).choose_spec }
    have hcardST : S.card = T.card := by
      simpa [Fintype.card_coe] using Fintype.card_congr eST
    have hcardC : Fintype.card {x : Fin k // x ∉ S} = Fintype.card {y : Fin k // y ∉ T} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hcardST]
    let eC : {x : Fin k // x ∉ S} ≃ {y : Fin k // y ∉ T} := Fintype.equivOfCardEq hcardC
    let m : Equiv.Perm (Fin k) :=
      { toFun := fun x ↦ if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (eC ⟨x, hx⟩).1
        invFun := fun y ↦ if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, hy⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x ∈ S
          · have hmem : (eST ⟨x, hx⟩).1 ∈ T := (eST ⟨x, hx⟩).2
            simp only [hx, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (eST.symm_apply_apply ⟨x, hx⟩)
          · have hmem : (eC ⟨x, hx⟩).1 ∉ T := (eC ⟨x, hx⟩).2
            simp only [hx, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (eC.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun y ↦ by
          by_cases hy : y ∈ T
          · have hmem : (eST.symm ⟨y, hy⟩).1 ∈ S := (eST.symm ⟨y, hy⟩).2
            simp only [hy, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (eST.apply_symm_apply ⟨y, hy⟩)
          · have hmem : (eC.symm ⟨y, hy⟩).1 ∉ S := (eC.symm ⟨y, hy⟩).2
            simp only [hy, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy⟩) }
    refine ⟨m, fun x y hadj ↦ ?_⟩
    have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hadj⟩
    simp only [m, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact C.adj_unique_right hab x _ y (hS ⟨x, hx⟩).choose_spec hadj
  · exact ⟨1, fun x y hadj ↦ False.elim (C.not_adj_of_not_adj x y hab hadj)⟩

end PartialMatchingExtension

section FiniteUniformProduct

/-- The uniform probability measure on a finite product space `Z → α` with discrete σ-algebra `⊤`.
-/
private noncomputable def uniformPiMeasure (Z α : Type*) [Fintype Z] [DecidableEq Z] [Fintype α] :
    @Measure (Z → α) ⊤ :=
  @Measure.uniformOfFinset (Z → α) ⊤ Finset.univ

private lemma uniformPiMeasure_isProbabilityMeasure (Z α : Type*) [Fintype Z] [DecidableEq Z]
    [Fintype α] [Nonempty α] :
    @IsProbabilityMeasure (Z → α) ⊤ (uniformPiMeasure Z α) := by
  let _ : MeasurableSpace (Z → α) := ⊤
  have _ : MeasurableSingletonClass (Z → α) := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩
  rw [uniformPiMeasure, Measure.uniformOfFinset_apply]
  have hne : ((Finset.univ : Finset (Z → α)).card : ENNReal) ≠ 0 := by
    exact_mod_cast (Finset.univ_nonempty (α := Z → α)).card_pos.ne'
  have hcard : (Finset.univ.filter fun x : Z → α ↦ x ∈ Set.univ).card =
      (Finset.univ : Finset (Z → α)).card := by
    congr 1; ext x; simp
  simpa [hcard] using ENNReal.div_self hne (ENNReal.natCast_ne_top _)

private lemma uniformPiMeasure_apply_iInter {Z α : Type*} [Fintype Z] [DecidableEq Z] [Fintype α]
    [Nonempty α] (S : Finset Z) (sets : Z → Set α) [∀ z, DecidablePred (· ∈ sets z)] :
    let _ : MeasurableSpace (Z → α) := ⊤
    uniformPiMeasure Z α (⋂ z ∈ S, (fun ω : Z → α ↦ ω z) ⁻¹' sets z) =
      ∏ z ∈ S, ((Finset.univ.filter fun a : α ↦ a ∈ sets z).card : ENNReal) /
        (Fintype.card α : ENNReal) := by
  classical
  let _ : MeasurableSpace (Z → α) := ⊤
  have _ : MeasurableSingletonClass (Z → α) := ⟨fun _ ↦ trivial⟩
  rw [uniformPiMeasure, Measure.uniformOfFinset_apply]
  let U : Z → Finset α := fun z ↦
    if z ∈ S then Finset.univ.filter fun a : α ↦ a ∈ sets z else Finset.univ
  have hfilt : (Finset.univ.filter fun ω : Z → α ↦
      ω ∈ ⋂ z ∈ S, (fun ω : Z → α ↦ ω z) ⁻¹' sets z) = Fintype.piFinset U := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage,
      Fintype.mem_piFinset, U]
    constructor
    · intro h z; split_ifs with hz
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z hz⟩
      · exact Finset.mem_univ _
    · intro h z hz
      have h' := h z
      simp only [hz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      exact h'
  have hnum : (((Finset.univ.filter fun ω : Z → α ↦
      ω ∈ ⋂ z ∈ S, (fun ω : Z → α ↦ ω z) ⁻¹' sets z).card : ℕ) : ENNReal) =
      ∏ z : Z, ((U z).card : ENNReal) := by
    rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
  have hden : (((Finset.univ : Finset (Z → α)).card : ℕ) : ENNReal) =
      ∏ _z : Z, (Fintype.card α : ENNReal) := by
    rw [Finset.card_univ, Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ]
  have hα_ne0 : (Fintype.card α : ENNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hden_ne0 : (∏ _z : Z, (Fintype.card α : ENNReal)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hα_ne0
  have hden_ne_top : (∏ _z : Z, (Fintype.card α : ENNReal)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _
  rw [hnum, hden]
  have hdiv : (∏ z : Z, ((U z).card : ENNReal)) / (∏ _z : Z, (Fintype.card α : ENNReal)) =
      ∏ z : Z, ((U z).card : ENNReal) / (Fintype.card α : ENNReal) := by
    have hmul : ∏ z : Z, ((U z).card : ENNReal) =
        (∏ z : Z, ((U z).card : ENNReal) / (Fintype.card α : ENNReal)) *
          ∏ _z : Z, (Fintype.card α : ENNReal) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun z _ ↦
        (ENNReal.div_mul_cancel hα_ne0 (ENNReal.natCast_ne_top _)).symm
    rw [hmul, ENNReal.mul_div_cancel_right hden_ne0 hden_ne_top]
  rw [hdiv]
  have hterm : ∀ z : Z, ((U z).card : ENNReal) / (Fintype.card α : ENNReal) =
      if z ∈ S then ((Finset.univ.filter fun a : α ↦ a ∈ sets z).card : ENNReal) /
        (Fintype.card α : ENNReal) else 1 := by
    intro z; dsimp only [U]; split_ifs with hz
    · rfl
    · rw [Finset.card_univ]
      exact ENNReal.div_self hα_ne0 (ENNReal.natCast_ne_top _)
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext z; simp

private lemma iIndepFun_eval_uniformPiMeasure (Z α : Type*) [Fintype Z] [DecidableEq Z] [Fintype α]
    [Nonempty α] :
    let _ : MeasurableSpace (Z → α) := ⊤
    let _ : MeasurableSpace α := ⊤
    iIndepFun (fun z (ω : Z → α) ↦ ω z) (uniformPiMeasure Z α) := by
  classical
  let _ : MeasurableSpace (Z → α) := ⊤
  let _ : MeasurableSpace α := ⊤
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rw [uniformPiMeasure_apply_iInter S sets]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  have hsingle := uniformPiMeasure_apply_iInter (Z := Z) (α := α) {z} sets
  simpa using hsingle.symm

private lemma uniformPiMeasure_real_preimage_comp_inj {Z α : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype α] [Nonempty α] {n : ℕ} (g : Fin n → Z) (hg : Function.Injective g)
    (φ : Fin n → Equiv.Perm α) (E : Set (Fin n → α)) :
    let _ : MeasurableSpace (Z → α) := ⊤
    (uniformPiMeasure Z α).real ((fun ω r ↦ φ r (ω (g r))) ⁻¹' E) =
      (@Measure.uniformOfFinset (Fin n → α) ⊤ Finset.univ).real E := by
  classical
  let _ : MeasurableSpace (Z → α) := ⊤
  have _ : MeasurableSingletonClass (Z → α) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin n → α) := ⊤
  have _ : MeasurableSingletonClass (Fin n → α) := ⟨fun _ ↦ trivial⟩
  let F : (Z → α) → (Fin n → α) := fun ω r ↦ φ r (ω (g r))
  let R := {z : Z // z ∉ Finset.univ.image g}
  let e : (Z → α) ≃ (Fin n → α) × (R → α) :=
    { toFun := fun ω ↦ (F ω, fun z ↦ ω z.1)
      invFun := fun p z ↦
        if h : ∃ r : Fin n, g r = z then (φ h.choose).symm (p.1 h.choose)
        else p.2 ⟨z, by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩; exact h ⟨r, hr⟩⟩
      left_inv := fun ω ↦ by
        funext z
        by_cases h : ∃ r : Fin n, g r = z
        · simp only [h, ↓reduceDIte, F, Equiv.symm_apply_apply, h.choose_spec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨π, ψ⟩ ↦ by
        ext r
        · have h : ∃ r' : Fin n, g r' = g r := ⟨r, rfl⟩
          simp only [F, h, ↓reduceDIte]
          have hr : h.choose = r := hg h.choose_spec
          rw [hr, Equiv.apply_symm_apply]
        · have h : ¬ ∃ r' : Fin n, g r' = r.1 := by
            rintro ⟨r', hr'⟩
            exact r.2 (Finset.mem_image.mpr ⟨r', Finset.mem_univ _, hr'⟩)
          simp only [h, ↓reduceDIte]
          rfl }
  have hcard_all : Fintype.card (Z → α) = Fintype.card (Fin n → α) * Fintype.card (R → α) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hcard_filt :
      (Finset.univ.filter fun ω : Z → α ↦ F ω ∈ E).card =
        (Finset.univ.filter fun π : Fin n → α ↦ π ∈ E).card * Fintype.card (R → α) := by
    rw [← Finset.card_univ (α := R → α), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_)
      (fun ω₁ _ ω₂ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _⟩
    · refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      have hp1 : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      change (e (e.symm p)).1 ∈ E
      rw [hp1]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  rw [uniformPiMeasure, Measure.real, Measure.real, Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Set.mem_preimage]
  have hF_filt : (Finset.univ.filter fun ω : Z → α ↦ F ω ∈ E).card =
      (Finset.univ.filter fun ω : Z → α ↦ (fun r ↦ φ r (ω (g r))) ∈ E).card := rfl
  rw [← hF_filt, hcard_filt, Finset.card_univ, Finset.card_univ, hcard_all]
  push_cast
  have hR_ne : (Fintype.card (R → α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := R → α)).ne'
  exact mul_div_mul_right _ _ hR_ne

private lemma measurableSet_blockSigma_preimage {Z α : Type*} [Finite α] {n : ℕ}
    (g : Fin n → Z) (φ : Fin n → Equiv.Perm α) (E : Set (Fin n → α)) :
    let _ : MeasurableSpace α := ⊤
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (ω : Z → α) ↦ ω z) (Set.range g)]
      ((fun ω r ↦ φ r (ω (g r))) ⁻¹' E) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Z → α) :=
    TauCeti.Probability.blockSigma (fun z (ω : Z → α) ↦ ω z) (Set.range g)
  have hF : Measurable (fun (ω : Z → α) (r : Fin n) ↦ φ r (ω (g r))) :=
    Measurable.of_eval fun r ↦
      measurable_from_top.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun z (ω : Z → α) ↦ ω z) (Set.mem_range_self r))
  exact hF (Set.toFinite E).measurableSet

end FiniteUniformProduct

section BipartiteLLL

/-- **Repaired Theorem `lem:bipartite` (packability form)** (`listpack.tex:1053-1060`):
for every `0 < ε < 1`, there exists `Δ₀ ≥ 1` such that every finite bipartite graph `G` with
bipartition `part : G.Coloring Bool` and part-wise maximum degrees `ΔA ≤ ΔB` satisfying
`Δ₀ ≤ ΔA` and `3 * e * ΔA * (ΔB - 1) * k^2 * exp(-ΔA^(ε/3)) < 1` (with
`k = ⌈(1 + ε) * ΔA / log ΔA⌉`) is `k`-correspondence-packable. -/
theorem isDPPackable_bipartite_of_lll {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (part : G.Coloring Bool) {ΔA ΔB : ℕ}, Δ₀ ≤ ΔA → ΔA ≤ ΔB →
      (∀ v : V, part v = false → G.degree v ≤ ΔA) →
      (∀ v : V, part v = true → G.degree v ≤ ΔB) →
      let k : ℕ := Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ))
      (3 : ℝ) * Real.exp 1 * (ΔA : ℝ) * ((ΔB : ℝ) - 1) * (k : ℝ) ^ 2 *
        Real.exp (-((ΔA : ℝ) ^ (ε / 3))) < 1 →
      IsDPPackable G k := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (cor_low_probability_zerotransversal_sharp hε0 hε1)
  refine ⟨max 7 N₀, by omega, ?_⟩
  intro V _ G _ part ΔA ΔB hΔA_ge hΔAB hΔA hΔB
  dsimp only
  intro hLLL
  classical
  set k : ℕ := Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ))
  have hΔA7 : 7 ≤ ΔA := le_trans (le_max_left 7 N₀) hΔA_ge
  have hΔA_N₀ : N₀ ≤ ΔA := le_trans (le_max_right 7 N₀) hΔA_ge
  have hΔB7 : 7 ≤ ΔB := le_trans hΔA7 hΔAB
  rw [isDPPackable_iff]
  intro C
  -- Extend each partial matching of `C` to a full permutation `m a b : Equiv.Perm (Fin k)`.
  have hm_ex : ∀ a b : V,
      ∃ m : Equiv.Perm (Fin k), ∀ x y : Fin k, C.graph.Adj ⟨a, x⟩ ⟨b, y⟩ → m x = y :=
    fun a b ↦ exists_perm_extending_dpCover C a b
  choose m hm using hm_ex
  -- Index `ΔA` coordinate slots for each `a` with `part a = false`: actual neighbors plus dummy.
  let Aset := {v : V // part v = false}
  let Z := V ⊕ (V × Fin ΔA)
  let nbr : Aset → Fin ΔA → Z := fun a r ↦
    if h : r.1 < (G.neighborFinset a.1).card then
      Sum.inl (((G.neighborFinset a.1).equivFin.symm ⟨r.1, h⟩).1)
    else
      Sum.inr (a.1, r)
  have hnbr_inj : ∀ a : Aset, Function.Injective (nbr a) := by
    intro a r₁ r₂ hEq
    by_cases h₁ : r₁.1 < (G.neighborFinset a.1).card <;>
      by_cases h₂ : r₂.1 < (G.neighborFinset a.1).card
    · simp only [nbr, h₁, h₂, ↓reduceDIte] at hEq
      have hfin := ((G.neighborFinset a.1).equivFin.symm).injective
        (Subtype.ext (Sum.inl.inj hEq))
      exact Fin.ext (Fin.mk.inj hfin)
    · simp only [nbr, h₁, h₂, ↓reduceDIte, reduceCtorEq] at hEq
    · simp only [nbr, h₁, h₂, ↓reduceDIte, reduceCtorEq] at hEq
    · simp only [nbr, h₁, h₂, ↓reduceDIte] at hEq
      exact (Prod.mk.inj (Sum.inr.inj hEq)).2
  have hnbr_cover : ∀ (a : Aset) (b : V), G.Adj a.1 b → ∃ r : Fin ΔA, nbr a r = Sum.inl b := by
    intro a b hab
    have hb_mem : b ∈ G.neighborFinset a.1 := (SimpleGraph.mem_neighborFinset G a.1 b).mpr hab
    let e := (G.neighborFinset a.1).equivFin
    let idx := e ⟨b, hb_mem⟩
    have hlt : idx.1 < ΔA := lt_of_lt_of_le idx.2 (by
      rw [G.card_neighborFinset_eq_degree]; exact hΔA a.1 a.2)
    refine ⟨⟨idx.1, hlt⟩, ?_⟩
    simp only [nbr, idx.2, ↓reduceDIte]
    congr 1
    exact congrArg Subtype.val (e.symm_apply_apply ⟨b, hb_mem⟩)
  -- Define the product probability space `Ω = Z → Equiv.Perm (Fin k)`.
  let Ω := Z → Equiv.Perm (Fin k)
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  let P : Measure Ω := uniformPiMeasure Z (Equiv.Perm (Fin k))
  have _ : IsProbabilityMeasure P := uniformPiMeasure_isProbabilityMeasure Z (Equiv.Perm (Fin k))
  let Ξ : Z → Ω → Equiv.Perm (Fin k) := fun z ω ↦ ω z
  have hΞ_meas : ∀ z : Z, Measurable (Ξ z) := fun _ ↦ measurable_from_top
  have hΞ_indep : iIndepFun Ξ P := iIndepFun_eval_uniformPiMeasure Z (Equiv.Perm (Fin k))
  -- Fiberwise bijections `φ a r` mapping `ω (nbr a r)` to `(ω (Sum.inl b))⁻¹ * m a b` or `ω (...)`.
  let φ : Aset → Fin ΔA → Equiv.Perm (Equiv.Perm (Fin k)) := fun a r ↦
    match nbr a r with
    | Sum.inl b =>
      { toFun := fun τ ↦ τ⁻¹ * m a.1 b
        invFun := fun σ ↦ m a.1 b * σ⁻¹
        left_inv := fun τ ↦ by simp
        right_inv := fun σ ↦ by simp }
    | Sum.inr _ => Equiv.refl _
  let permTuple : Aset → Ω → (Fin ΔA → Equiv.Perm (Fin k)) :=
    fun a ω r ↦ φ a r (ω (nbr a r))
  let badBase : Set (Fin ΔA → Equiv.Perm (Fin k)) :=
    {π | ¬ HasZeroTransversal (sumPermMatrix k ΔA π)}
  let badEvent : Aset → Set Ω := fun a ↦ permTuple a ⁻¹' badBase
  let supp : Aset → Set Z := fun a ↦ Set.range (nbr a)
  -- Dependency digraph on `Aset`: overlapping supports.
  let D : Digraph Aset := ⟨fun a₁ a₂ ↦ a₁ ≠ a₂ ∧ ¬ Disjoint (supp a₁) (supp a₂)⟩
  have hD : IsEventDependencyDigraph D badEvent P :=
    isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep supp
      (fun a ↦ measurableSet_blockSigma_preimage (nbr a) (φ a) badBase)
      (fun _ _ hne hnd ↦ ⟨hne.symm, hnd⟩)
  -- Probability bound for each `badEvent a` via `cor_low_probability_zerotransversal_sharp`.
  set p : ℝ := (2.6 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-((ΔA : ℝ) ^ (ε / 3)))
  have hp_bound : ∀ a ∈ (Finset.univ : Finset Aset), P.real (badEvent a) ≤ p := by
    intro a _
    have hpush : P.real (badEvent a) = (uniformPermTupleMeasure k ΔA).real badBase := by
      simpa [P, badEvent, permTuple, uniformPermTupleMeasure_def] using
        uniformPiMeasure_real_preimage_comp_inj (nbr a) (hnbr_inj a) (φ a) badBase
    rw [hpush]
    exact (hN₀ ΔA hΔA_N₀).le
  -- Out-degree bound `≤ ΔA * (ΔB - 1)`.
  set d : ℕ := ΔA * (ΔB - 1)
  have hdeg : ∀ a ∈ (Finset.univ : Finset Aset), (D.outNeighborFinsetIn Finset.univ a).card ≤
    d := by
    intro a _
    let N₂ : Finset V := (G.neighborFinset a.1).biUnion fun b ↦ (G.neighborFinset b).erase a.1
    have hsub : (D.outNeighborFinsetIn Finset.univ a).image Subtype.val ⊆ N₂ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨a₂, ha₂, rfl⟩
      have hadj := (Digraph.mem_outNeighborFinsetIn.mp ha₂).2.2
      have hne : a.1 ≠ a₂.1 := fun h ↦ hadj.1 (Subtype.ext h)
      have hnd := hadj.2
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
      dsimp only [nbr] at hr₁ hr₂
      split_ifs at hr₁ with h₁
      · split_ifs at hr₂ with h₂
        · have hb_eq : ((G.neighborFinset a.1).equivFin.symm ⟨r₁.1, h₁⟩).1 =
              ((G.neighborFinset a₂.1).equivFin.symm ⟨r₂.1, h₂⟩).1 :=
            Sum.inl.inj (hr₁.trans hr₂.symm)
          set b := ((G.neighborFinset a.1).equivFin.symm ⟨r₁.1, h₁⟩).1
          have hb₁ : b ∈ G.neighborFinset a.1 :=
            ((G.neighborFinset a.1).equivFin.symm ⟨r₁.1, h₁⟩).2
          have hb₂ : b ∈ G.neighborFinset a₂.1 :=
            hb_eq ▸ ((G.neighborFinset a₂.1).equivFin.symm ⟨r₂.1, h₂⟩).2
          have ha₂_nb : a₂.1 ∈ G.neighborFinset b :=
            (SimpleGraph.mem_neighborFinset G b a₂.1).mpr
              ((SimpleGraph.mem_neighborFinset G a₂.1 b).mp hb₂).symm
          exact Finset.mem_biUnion.mpr ⟨b, hb₁, Finset.mem_erase.mpr ⟨hne.symm, ha₂_nb⟩⟩
        · rw [← hr₁] at hr₂; cases hr₂
      · split_ifs at hr₂ with h₂
        · rw [← hr₁] at hr₂; cases hr₂
        · have hpair := Prod.mk.inj (Sum.inr.inj (hr₁.trans hr₂.symm))
          exact False.elim (hne hpair.1)
    calc (D.outNeighborFinsetIn Finset.univ a).card
        = ((D.outNeighborFinsetIn Finset.univ a).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ N₂.card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ G.neighborFinset a.1, ((G.neighborFinset b).erase a.1).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ G.neighborFinset a.1, (ΔB - 1) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hab : G.Adj a.1 b := (SimpleGraph.mem_neighborFinset G a.1 b).mp hb
            have ha_in : a.1 ∈ G.neighborFinset b :=
              (SimpleGraph.mem_neighborFinset G b a.1).mpr hab.symm
            have hpb : part b = true := by
              have hne := part.valid hab
              cases h : part b
              · exact False.elim (hne (a.2.trans h.symm))
              · rfl
            rw [Finset.card_erase_of_mem ha_in, G.card_neighborFinset_eq_degree]
            exact Nat.sub_le_sub_right (hΔB b hpb) 1
      _ = (G.neighborFinset a.1).card * (ΔB - 1) := by simp
      _ ≤ ΔA * (ΔB - 1) := by
            rw [G.card_neighborFinset_eq_degree]
            exact Nat.mul_le_mul_right _ (hΔA a.1 a.2)
  -- Verify the symmetric LLL condition `e * p * (d + 1) ≤ 1`.
  have hcrit : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1 := by
    have hd_cast : (d : ℝ) = (ΔA : ℝ) * ((ΔB : ℝ) - 1) := by
      dsimp only [d]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ΔB), Nat.cast_one]
    have hd_ge : (42 : ℝ) ≤ (d : ℝ) := by
      have hΔB_sub : 6 ≤ ΔB - 1 := by omega
      have : 42 ≤ d := by dsimp only [d]; nlinarith
      exact_mod_cast this
    have hcoeff : (2.6 : ℝ) * ((d : ℝ) + 1) ≤ 3 * (d : ℝ) := by linarith
    have hpos : 0 ≤ Real.exp 1 * (k : ℝ) ^ 2 * Real.exp (-((ΔA : ℝ) ^ (ε / 3))) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
    have hlhs : Real.exp 1 * p * ((d : ℝ) + 1) =
        ((2.6 : ℝ) * ((d : ℝ) + 1)) *
          (Real.exp 1 * (k : ℝ) ^ 2 * Real.exp (-((ΔA : ℝ) ^ (ε / 3)))) := by
      dsimp only [p]; ring
    have hrhs : (3 * (d : ℝ)) *
        (Real.exp 1 * (k : ℝ) ^ 2 * Real.exp (-((ΔA : ℝ) ^ (ε / 3)))) =
        (3 : ℝ) * Real.exp 1 * (ΔA : ℝ) * ((ΔB : ℝ) - 1) * (k : ℝ) ^ 2 *
          Real.exp (-((ΔA : ℝ) ^ (ε / 3))) := by
      rw [hd_cast]; ring
    linarith
  obtain ⟨ω, hω⟩ :=
    exists_forall_notMem_of_symmetric_lovasz_local_lemma hD hp_bound hdeg hcrit
  -- Extract a `0`-transversal `σ a` for every `a` with `part a = false`.
  have hσ_ex : ∀ a : Aset,
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, sumPermMatrix k ΔA (permTuple a ω) i (σ i) = 0 := by
    intro a
    have hnot : ω ∉ badEvent a := hω a (Finset.mem_univ a)
    exact hasZeroTransversal_iff.mp (by simpa [badEvent, badBase] using hnot)
  choose σ hσ using hσ_ex
  -- Assemble the `k`-fold correspondence packing `c`.
  let c : Fin k → V → Fin k := fun i v ↦
    if hv : part v = false then σ ⟨v, hv⟩ i else ω (Sum.inl v) i
  rw [hasProperDPPacking_iff]
  refine ⟨c, isProperDPPacking_iff.mpr ⟨?_, ?_⟩⟩
  · intro i u v huv hCadj
    have hcheck : ∀ (a b : V) (ha : part a = false) (hb : part b = true),
        G.Adj a b → ¬ C.graph.Adj ⟨a, σ ⟨a, ha⟩ i⟩ ⟨b, ω (Sum.inl b) i⟩ := by
      intro a b ha _ hab hAdj
      obtain ⟨r, hr⟩ := hnbr_cover ⟨a, ha⟩ b hab
      have hsum0 : sumPermMatrix k ΔA (permTuple ⟨a, ha⟩ ω) i (σ ⟨a, ha⟩ i) = 0 :=
        hσ ⟨a, ha⟩ i
      rw [sumPermMatrix_apply] at hsum0
      have hterm0 : permMatrix (permTuple ⟨a, ha⟩ ω r) i (σ ⟨a, ha⟩ i) = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) r (Finset.mem_univ r)
      rw [permMatrix_apply] at hterm0
      have hne : permTuple ⟨a, ha⟩ ω r (σ ⟨a, ha⟩ i) ≠ i := by
        intro heq; simp [heq] at hterm0
      have hperm_eq : permTuple ⟨a, ha⟩ ω r = (ω (Sum.inl b))⁻¹ * m a b := by
        simp only [permTuple, φ, hr]
        rfl
      have hm_eq : m a b (σ ⟨a, ha⟩ i) = ω (Sum.inl b) i := hm a b _ _ hAdj
      apply hne
      rw [hperm_eq, Equiv.Perm.mul_apply, hm_eq]
      exact (ω (Sum.inl b)).symm_apply_apply i
    dsimp only [c] at hCadj
    by_cases hu : part u = false <;> by_cases hv : part v = false
    · exact part.valid huv (hu.trans hv.symm)
    · have hv' : part v = true := by cases h : part v <;> simp_all
      simp only [hu, hv, ↓reduceDIte] at hCadj
      exact hcheck u v hu hv' huv hCadj
    · have hu' : part u = true := by cases h : part u <;> simp_all
      simp only [hu, hv, ↓reduceDIte] at hCadj
      exact hcheck v u hv hu' huv.symm hCadj.symm
    · have hu' : part u = true := by cases h : part u <;> simp_all
      have hv' : part v = true := by cases h : part v <;> simp_all
      exact part.valid huv (hu'.trans hv'.symm)
  · intro v i₁ i₂ hEq
    dsimp only [c] at hEq
    split_ifs at hEq with hv
    · exact (σ ⟨v, hv⟩).injective hEq
    · exact (ω (Sum.inl v)).injective hEq

/-- **Repaired Theorem `lem:bipartite`** (`listpack.tex:1053-1060`):
for `0 < ε < 1` and `Δ₀ ≤ ΔA ≤ ΔB`, if `3 * e * ΔA * (ΔB - 1) * k^2 * exp(-ΔA^(ε/3)) < 1`
with `k = ⌈(1 + ε) * ΔA / log ΔA⌉`, then `dpPackingNumber G ≤ k`. -/
theorem lem_bipartite {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (part : G.Coloring Bool) {ΔA ΔB : ℕ}, Δ₀ ≤ ΔA → ΔA ≤ ΔB →
      (∀ v : V, part v = false → G.degree v ≤ ΔA) →
      (∀ v : V, part v = true → G.degree v ≤ ΔB) →
      let k : ℕ := Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ))
      (3 : ℝ) * Real.exp 1 * (ΔA : ℝ) * ((ΔB : ℝ) - 1) * (k : ℝ) ^ 2 *
        Real.exp (-((ΔA : ℝ) ^ (ε / 3))) < 1 →
      dpPackingNumber G ≤ k := by
  obtain ⟨Δ₀, hΔ₀, hpack⟩ := isDPPackable_bipartite_of_lll hε0 hε1
  refine ⟨max Δ₀ 2, by omega, fun {V} _ G _ part {ΔA ΔB} hA hAB hdA hdB hLLL ↦ ?_⟩
  have hΔA_pos : (0 : ℝ) < (ΔA : ℝ) := by exact_mod_cast (by omega : 0 < ΔA)
  have hlog_pos : 0 < Real.log (ΔA : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ΔA))
  have hk_pos : 0 < Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ)) :=
    Nat.ceil_pos.mpr (by positivity)
  exact dpPackingNumber_le_of_isDPPackable hk_pos
    (hpack G part (le_trans (le_max_left _ _) hA) hAB hdA hdB hLLL)

/-- **Repaired Theorem `lem:bipartite` (list-packing consequence)** (`listpack.tex:1053-1060`):
under the same hypotheses as `lem_bipartite`, `listPackingNumber G ≤ k`. -/
theorem lem_bipartite_list {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (part : G.Coloring Bool) {ΔA ΔB : ℕ}, Δ₀ ≤ ΔA → ΔA ≤ ΔB →
      (∀ v : V, part v = false → G.degree v ≤ ΔA) →
      (∀ v : V, part v = true → G.degree v ≤ ΔB) →
      let k : ℕ := Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ))
      (3 : ℝ) * Real.exp 1 * (ΔA : ℝ) * ((ΔB : ℝ) - 1) * (k : ℝ) ^ 2 *
        Real.exp (-((ΔA : ℝ) ^ (ε / 3))) < 1 →
      listPackingNumber G ≤ k := by
  obtain ⟨Δ₀, hΔ₀, hpack⟩ := isDPPackable_bipartite_of_lll hε0 hε1
  refine ⟨max Δ₀ 2, by omega, fun {V} _ G _ part {ΔA ΔB} hA hAB hdA hdB hLLL ↦ ?_⟩
  have hΔA_pos : (0 : ℝ) < (ΔA : ℝ) := by exact_mod_cast (by omega : 0 < ΔA)
  have hlog_pos : 0 < Real.log (ΔA : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ΔA))
  have hk_pos : 0 < Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ)) :=
    Nat.ceil_pos.mpr (by positivity)
  exact listPackingNumber_le_of_isListPackable hk_pos
    (isListPackable_of_isDPPackable
      (hpack G part (le_trans (le_max_left _ _) hA) hAB hdA hdB hLLL))

end BipartiteLLL

section CounterexampleAndAsymptotics

private lemma real_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma nat_factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (m + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m)

/-- Counterexample showing the literal unguarded statement of `lem:bipartite`
(`listpack.tex:1053-1060`) is false without `ε < 1`: at `ε = 10`, for arbitrarily large `ΔA`,
choosing `ΔB = max (ΔA ^ ΔA) (((2 * ΔA - 1).factorial) ^ (ΔA - 1))` makes `K_{ΔB, ΔA}` satisfy
the Local Lemma inequality while `dpPackingNumber K_{ΔB, ΔA} = 2 * ΔA > ⌈11 * ΔA / log ΔA⌉`. -/
theorem counterexample_lem_bipartite :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Δ₀ : ℕ, ∃ (ΔA ΔB : ℕ)
      (part : (completeBipartiteGraph (Fin ΔB) (Fin ΔA)).Coloring Bool),
      Δ₀ ≤ ΔA ∧ ΔA ≤ ΔB ∧
      (∀ [DecidableRel (completeBipartiteGraph (Fin ΔB) (Fin ΔA)).Adj] v,
        part v = false → (completeBipartiteGraph (Fin ΔB) (Fin ΔA)).degree v ≤ ΔA) ∧
      (∀ [DecidableRel (completeBipartiteGraph (Fin ΔB) (Fin ΔA)).Adj] v,
        part v = true → (completeBipartiteGraph (Fin ΔB) (Fin ΔA)).degree v ≤ ΔB) ∧
      let k : ℕ := Nat.ceil ((1 + ε) * (ΔA : ℝ) / Real.log (ΔA : ℝ))
      (3 : ℝ) * Real.exp 1 * (ΔA : ℝ) * ((ΔB : ℝ) - 1) * (k : ℝ) ^ 2 *
        Real.exp (-((ΔA : ℝ) ^ (ε / 3))) < 1 ∧
      ¬ (dpPackingNumber (completeBipartiteGraph (Fin ΔB) (Fin ΔA)) ≤ k) := by
  refine ⟨10, by norm_num, fun Δ₀ ↦ ?_⟩
  set b : ℕ := max (max Δ₀ 100) (Nat.ceil (Real.exp 12))
  set a : ℕ := max (b ^ b) (((2 * b - 1).factorial) ^ (b - 1))
  set G := completeBipartiteGraph (Fin a) (Fin b)
  let part : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v ↦ match v with | Sum.inl _ => false | Sum.inr _ => true) (by
      rintro (x₁ | y₁) (x₂ | y₂) hadj <;> simp [G, completeBipartiteGraph] at hadj ⊢)
  have hb_Δ₀ : Δ₀ ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb100 : 100 ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb_exp : Real.exp 12 ≤ (b : ℝ) :=
    (Nat.le_ceil (Real.exp 12)).trans (by exact_mod_cast le_max_right (max Δ₀ 100) _)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlog12 : (12 : ℝ) ≤ Real.log (b : ℝ) := (Real.le_log_iff_exp_le hb_pos).mpr hb_exp
  have hba : b ≤ a :=
    le_trans (Nat.le_self_pow (by omega) b) (le_max_left _ _)
  have hdegA : ∀ [DecidableRel G.Adj] v, part v = false → G.degree v ≤ b := by
    intro _
    rintro (x | y) hv
    · have hsub : G.neighborFinset (Sum.inl x) ⊆
          Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) := by
        rintro (x' | y') hw
        · rw [SimpleGraph.mem_neighborFinset] at hw
          simp [G, completeBipartiteGraph] at hw
        · exact Finset.mem_image.mpr ⟨y', Finset.mem_univ _, rfl⟩
      calc G.degree (Sum.inl x)
          = (G.neighborFinset (Sum.inl x)).card := (G.card_neighborFinset_eq_degree _).symm
        _ ≤ (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
        _ = b := by simp
    · exact Bool.noConfusion hv
  have hdegB : ∀ [DecidableRel G.Adj] v, part v = true → G.degree v ≤ a := by
    intro _
    rintro (x | y) hv
    · exact Bool.noConfusion hv
    · have hsub : G.neighborFinset (Sum.inr y) ⊆
          Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b) := by
        rintro (x' | y') hw
        · exact Finset.mem_image.mpr ⟨x', Finset.mem_univ _, rfl⟩
        · rw [SimpleGraph.mem_neighborFinset] at hw
          simp [G, completeBipartiteGraph] at hw
      calc G.degree (Sum.inr y)
          = (G.neighborFinset (Sum.inr y)).card := (G.card_neighborFinset_eq_degree _).symm
        _ ≤ (Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
        _ = a := by simp
  set k : ℕ := Nat.ceil ((1 + 10 : ℝ) * (b : ℝ) / Real.log (b : ℝ))
  have hk_lt : k < 2 * b := by
    have hlt : (k : ℝ) < (1 + 10 : ℝ) * (b : ℝ) / Real.log (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : (1 + 10 : ℝ) * (b : ℝ) / Real.log (b : ℝ) ≤ (11 / 12 : ℝ) * (b : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log (b : ℝ))]
      nlinarith
    have hb_real : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb100
    have hcast : (k : ℝ) < (2 * b : ℕ) := by push_cast; linarith
    exact_mod_cast hcast
  have hdp_eq : dpPackingNumber G = 2 * b := (cor_bipartite (by omega : 2 ≤ b) le_rfl).2.2
  -- Upper bound `a ≤ (2 * b) ^ (2 * b ^ 2)`.
  have ha_le : a ≤ (2 * b) ^ (2 * b ^ 2) := by
    have h1 : b ^ b ≤ (2 * b) ^ (2 * b ^ 2) :=
      (Nat.pow_le_pow_left (by omega) b).trans
        (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hfac : (2 * b - 1).factorial ≤ (2 * b) ^ (2 * b) :=
      (nat_factorial_le_pow (2 * b - 1)).trans <|
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : ((2 * b - 1).factorial) ^ (b - 1) ≤ (2 * b) ^ (2 * b ^ 2) := by
      calc ((2 * b - 1).factorial) ^ (b - 1)
          ≤ ((2 * b) ^ (2 * b)) ^ (b - 1) := Nat.pow_le_pow_left hfac _
        _ = (2 * b) ^ (2 * b * (b - 1)) := (Nat.pow_mul _ _ _).symm
        _ ≤ (2 * b) ^ (2 * b ^ 2) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.sub_le b 1])
    exact max_le h1 h2
  -- Verify the LLL inequality via logarithms.
  have hLLL : (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2 *
      Real.exp (-((b : ℝ) ^ ((10 : ℝ) / 3))) < 1 := by
    have ha_gt1 : (1 : ℝ) < (a : ℝ) := by
      have : 1 < a := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := Nat.ceil_pos.mpr (by positivity)
      exact_mod_cast this
    have hpre_pos : 0 < (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2 := by
      have : 0 < (a : ℝ) - 1 := by linarith
      positivity
    have hlog_lt : Real.log ((3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2) <
        (b : ℝ) ^ ((10 : ℝ) / 3) := by
      have ha_real : (a : ℝ) - 1 ≤ (2 * (b : ℝ)) ^ (2 * b ^ 2) := by
        have : (a : ℝ) ≤ ((2 * b : ℕ) : ℝ) ^ (2 * b ^ 2) := by exact_mod_cast ha_le
        push_cast at this
        linarith
      have hk_sq : (k : ℝ) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 := by
        have : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk_lt.le
        nlinarith
      have hprod_le : (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2 ≤
          (3 : ℝ) * Real.exp 1 * (b : ℝ) * (2 * (b : ℝ)) ^ (2 * b ^ 2) * (2 * (b : ℝ)) ^ 2 := by
        have h1 : (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) ≤
            (3 : ℝ) * Real.exp 1 * (b : ℝ) * (2 * (b : ℝ)) ^ (2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left ha_real (by positivity)
        exact mul_le_mul h1 hk_sq (by positivity) (by positivity)
      have hlog_mono := Real.log_le_log hpre_pos hprod_le
      have hlog_rhs :
          Real.log ((3 : ℝ) * Real.exp 1 * (b : ℝ) * (2 * (b : ℝ)) ^ (2 * b ^ 2) *
              (2 * (b : ℝ)) ^ 2) =
            Real.log 3 + 1 + Real.log (b : ℝ) +
              (((2 * b ^ 2 : ℕ) : ℝ) + 2) * Real.log (2 * (b : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
          Real.log_exp, Real.log_pow, Real.log_pow]
        ring
      have hlog3 : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlog2b : Real.log (2 * (b : ℝ)) ≤ 2 * Real.log (b : ℝ) := by
        rw [Real.log_mul (by norm_num) hb_pos.ne']
        linarith
      have hlogb_le_2b : Real.log (b : ℝ) ≤ Real.log (2 * (b : ℝ)) :=
        Real.log_le_log hb_pos (by linarith)
      have hb_real : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb100
      have hlog_step1 :
          Real.log 3 + 1 + Real.log (b : ℝ) +
              (((2 * b ^ 2 : ℕ) : ℝ) + 2) * Real.log (2 * (b : ℝ)) ≤
            6 * (b : ℝ) ^ 2 * Real.log (b : ℝ) := by
        have hcast : ((2 * b ^ 2 : ℕ) : ℝ) = 2 * (b : ℝ) ^ 2 := by push_cast; ring
        rw [hcast]
        have h3 : (3 : ℝ) * (b : ℝ) ^ 2 * Real.log (2 * (b : ℝ)) ≤
            6 * (b : ℝ) ^ 2 * Real.log (b : ℝ) := by nlinarith
        have hsq : (10000 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
        have hlog2b_ge : (12 : ℝ) ≤ Real.log (2 * (b : ℝ)) := by linarith
        have h4 : Real.log 3 + 1 + Real.log (b : ℝ) + 2 * Real.log (2 * (b : ℝ)) ≤
            (b : ℝ) ^ 2 * Real.log (2 * (b : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤
            Real.log (2 * (b : ℝ)))]
        linarith
      have hlogb_rpow : Real.log (b : ℝ) ≤ 3 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
        have := real_log_le_rpow_div hb_pos (by norm_num : (0 : ℝ) < 1 / 3)
        linarith
      have hsplit : (b : ℝ) ^ ((10 : ℝ) / 3) =
          (b : ℝ) * (b : ℝ) ^ 2 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (b : ℝ) ^ ((10 : ℝ) / 3) = (b : ℝ) ^ ((3 : ℝ) + 1 / 3) := by
          congr 1; norm_num
        rw [h1, Real.rpow_add hb_pos, show (b : ℝ) ^ (3 : ℝ) = (b : ℝ) * (b : ℝ) ^ 2 by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      have hrpow_pos : 0 < (b : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hb_pos _
      have hfinal : 6 * (b : ℝ) ^ 2 * Real.log (b : ℝ) < (b : ℝ) ^ ((10 : ℝ) / 3) := by
        rw [hsplit]
        have h1 : 6 * (b : ℝ) ^ 2 * Real.log (b : ℝ) ≤
            18 * (b : ℝ) ^ 2 * (b : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
        have h2 : 18 * (b : ℝ) ^ 2 * (b : ℝ) ^ ((1 : ℝ) / 3) <
            (b : ℝ) * (b : ℝ) ^ 2 * (b : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right (by nlinarith [sq_pos_of_pos hb_pos]) hrpow_pos
        linarith
      linarith [hlog_mono, hlog_rhs, hlog_step1, hfinal]
    have hexp_lt : (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2 <
        Real.exp ((b : ℝ) ^ ((10 : ℝ) / 3)) :=
      (Real.log_lt_iff_lt_exp hpre_pos).mp hlog_lt
    calc (3 : ℝ) * Real.exp 1 * (b : ℝ) * ((a : ℝ) - 1) * (k : ℝ) ^ 2 *
            Real.exp (-((b : ℝ) ^ ((10 : ℝ) / 3)))
        < Real.exp ((b : ℝ) ^ ((10 : ℝ) / 3)) * Real.exp (-((b : ℝ) ^ ((10 : ℝ) / 3))) :=
          mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨b, a, part, hb_Δ₀, hba, hdegA, hdegB, hLLL, ?_⟩
  rw [hdp_eq]
  omega

/-- Common asymptotic helper deriving `IsDPPackable G k` with `0 < k` and
`k ≤ (1 + ε) * Δ / log Δ` for sufficiently large `Δ` from `isDPPackable_bipartite_of_lll`. -/
private lemma exists_isDPPackable_bipartite_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Coloring Bool → ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      (∀ v : V, G.degree v ≤ Δ) →
      ∃ k : ℕ, 0 < k ∧ IsDPPackable G k ∧
        (k : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨Δ₁, _, hpack⟩ := isDPPackable_bipartite_of_lll hε'0 hε'1
  set M₁ : ℕ := Nat.ceil ((30 / ε') ^ (6 / ε')) + 1
  set M₂ : ℕ := Nat.ceil ((4 / ε) ^ 2) + 1
  refine ⟨max (max Δ₁ 40) (max M₁ M₂), ?_⟩
  intro V _ G _ part Δ hΔ hdeg
  have hΔ₁ : Δ₁ ≤ Δ := le_trans (le_max_left _ _) ((le_max_left _ _).trans hΔ)
  have hΔ40 : 40 ≤ Δ := le_trans (le_max_right _ _) ((le_max_left _ _).trans hΔ)
  have hΔM₁ : M₁ ≤ Δ := le_trans (le_max_left _ _) ((le_max_right _ _).trans hΔ)
  have hΔM₂ : M₂ ≤ Δ := le_trans (le_max_right _ _) ((le_max_right _ _).trans hΔ)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hΔ_real40 : (40 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ40
  have hlog2 : (2 : ℝ) ≤ Real.log (Δ : ℝ) := by
    rw [Real.le_log_iff_exp_le hΔ_pos]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log (Δ : ℝ) := by linarith
  set k : ℕ := Nat.ceil ((1 + ε') * (Δ : ℝ) / Real.log (Δ : ℝ))
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk_lt_add : (k : ℝ) < (1 + ε') * (Δ : ℝ) / Real.log (Δ : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  -- Bound `k ≤ (1 + ε) * Δ / log Δ`.
  have hk_le_target : (k : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
    have hlog_sqrt : Real.log (Δ : ℝ) ≤ 2 * (Δ : ℝ) ^ ((1 : ℝ) / 2) := by
      have := real_log_le_rpow_div hΔ_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hsqrt_gt : 4 / ε ≤ (Δ : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (4 / ε) ^ 2 ≤ (Δ : ℝ) := by
        have hceil := Nat.le_ceil ((4 / ε) ^ 2)
        have hM₂ : (Nat.ceil ((4 / ε) ^ 2) : ℝ) ≤ (Δ : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((4 / ε) ^ 2) ≤ Δ)
        exact hceil.trans hM₂
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show ((4 / ε) ^ 2) ^ ((1 : ℝ) / 2) = 4 / ε by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at h2
      exact h2
    have h1_le : (1 : ℝ) ≤ (ε / 2) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
      rw [le_div_iff₀ hlog_pos, one_mul]
      have hsq : (Δ : ℝ) ^ ((1 : ℝ) / 2) * (Δ : ℝ) ^ ((1 : ℝ) / 2) = (Δ : ℝ) := by
        rw [← Real.rpow_add hΔ_pos]; norm_num
      have hmul : (4 / ε) * (Δ : ℝ) ^ ((1 : ℝ) / 2) ≤ (Δ : ℝ) :=
        calc (4 / ε) * (Δ : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (Δ : ℝ) ^ ((1 : ℝ) / 2) * (Δ : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hsqrt_gt (Real.rpow_nonneg hΔ_pos.le _)
          _ = (Δ : ℝ) := hsq
      have hcancel : (ε / 2) * ((4 / ε) * (Δ : ℝ) ^ ((1 : ℝ) / 2)) =
          2 * (Δ : ℝ) ^ ((1 : ℝ) / 2) := by
        field_simp; ring
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by linarith : (0 : ℝ) ≤ ε / 2)
      linarith
    have hdiff : (1 + ε') * (Δ : ℝ) / Real.log (Δ : ℝ) + (ε / 2) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤
        (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hlog_pos]
      nlinarith
    linarith
  -- Verify the LLL hypothesis for `ΔA = ΔB = Δ`.
  have hLLL : (3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2 *
      Real.exp (-((Δ : ℝ) ^ (ε' / 3))) < 1 := by
    have hk_le_2Δ : (k : ℝ) ≤ 2 * (Δ : ℝ) := by
      have h1 : (1 + ε') * (Δ : ℝ) / Real.log (Δ : ℝ) ≤ (Δ : ℝ) := by
        rw [div_le_iff₀ hlog_pos]; nlinarith
      linarith
    have hpre_pos : 0 < (3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
      positivity
    have hpre_le : (3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2 ≤
        40 * (Δ : ℝ) ^ 4 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hk2 : (k : ℝ) ^ 2 ≤ 4 * (Δ : ℝ) ^ 2 := by nlinarith
      have hΔ1 : (Δ : ℝ) * ((Δ : ℝ) - 1) ≤ (Δ : ℝ) ^ 2 := by nlinarith
      have hΔ1_nn : 0 ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) := by nlinarith
      have h1 : (3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) ≤ 9 * (Δ : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos 1]
      nlinarith
    have hlog_lt : Real.log ((3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2) <
        (Δ : ℝ) ^ (ε' / 3) := by
      have h1 : Real.log ((3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2) ≤
          Real.log 40 + 4 * Real.log (Δ : ℝ) := by
        calc Real.log ((3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2)
            ≤ Real.log (40 * (Δ : ℝ) ^ 4) := Real.log_le_log hpre_pos hpre_le
          _ = Real.log 40 + Real.log ((Δ : ℝ) ^ 4) :=
              Real.log_mul (by norm_num) (by positivity)
          _ = Real.log 40 + 4 * Real.log (Δ : ℝ) := by
              rw [Real.log_pow]; norm_num
      have hlog40 : Real.log 40 ≤ Real.log (Δ : ℝ) := Real.log_le_log (by norm_num) hΔ_real40
      have hlog_rpow : Real.log (Δ : ℝ) ≤ (Δ : ℝ) ^ (ε' / 6) / (ε' / 6) :=
        real_log_le_rpow_div hΔ_pos (by positivity)
      have hfive : 5 * Real.log (Δ : ℝ) ≤ (30 / ε') * (Δ : ℝ) ^ (ε' / 6) := by
        have hrew : (5 : ℝ) * ((Δ : ℝ) ^ (ε' / 6) / (ε' / 6)) =
            (30 / ε') * (Δ : ℝ) ^ (ε' / 6) := by field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hlog_rpow (by norm_num : (0 : ℝ) ≤ 5)]
      have hgt : 30 / ε' < (Δ : ℝ) ^ (ε' / 6) := by
        have hlt_base : (30 / ε') ^ (6 / ε') < (Δ : ℝ) := by
          have hceil := Nat.le_ceil ((30 / ε') ^ (6 / ε'))
          have hM₁ : (Nat.ceil ((30 / ε') ^ (6 / ε')) : ℝ) + 1 ≤ (Δ : ℝ) := by
            exact_mod_cast hΔM₁
          linarith
        have hpow := Real.rpow_lt_rpow (by positivity) hlt_base (by positivity : (0 : ℝ) < ε' / 6)
        rw [← Real.rpow_mul (by positivity), show (6 / ε') * (ε' / 6) = 1 by field_simp,
          Real.rpow_one] at hpow
        exact hpow
      have hsplit : (Δ : ℝ) ^ (ε' / 3) = (Δ : ℝ) ^ (ε' / 6) * (Δ : ℝ) ^ (ε' / 6) := by
        rw [← Real.rpow_add hΔ_pos]; congr 1; ring
      have hrpow_pos : 0 < (Δ : ℝ) ^ (ε' / 6) := Real.rpow_pos_of_pos hΔ_pos _
      have hmul_lt := mul_lt_mul_of_pos_right hgt hrpow_pos
      linarith
    have hexp_lt := (Real.log_lt_iff_lt_exp hpre_pos).mp hlog_lt
    calc (3 : ℝ) * Real.exp 1 * (Δ : ℝ) * ((Δ : ℝ) - 1) * (k : ℝ) ^ 2 *
            Real.exp (-((Δ : ℝ) ^ (ε' / 3)))
        < Real.exp ((Δ : ℝ) ^ (ε' / 3)) * Real.exp (-((Δ : ℝ) ^ (ε' / 3))) :=
          mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨k, hk_pos, hpack G part hΔ₁ le_rfl (fun v _ ↦ hdeg v) (fun v _ ↦ hdeg v) hLLL,
    hk_le_target⟩

/-- **Theorem `thm:bipartitecorr`** (`listpack.tex:327-329`):
for every `ε > 0`, for all sufficiently large `Δ`, every finite bipartite graph `G` with maximum
degree at most `Δ` satisfies `χ_c⋆(G) ≤ (1 + ε) * Δ / log Δ`. -/
theorem thm_bipartitecorr : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Coloring Bool → ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
    (∀ v : V, G.degree v ≤ Δ) →
    (dpPackingNumber G : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
  intro ε hε
  obtain ⟨Δ₀, hΔ₀⟩ := exists_isDPPackable_bipartite_le hε
  refine ⟨Δ₀, fun {V} _ G _ part {Δ} hΔ hdeg ↦ ?_⟩
  obtain ⟨k, hk_pos, hk_pack, hk_le⟩ := hΔ₀ G part hΔ hdeg
  have hle : (dpPackingNumber G : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast dpPackingNumber_le_of_isDPPackable hk_pos hk_pack
  exact hle.trans hk_le

/-- **Theorem `thm:bipartite`** (`listpack.tex:204-206`):
for every `ε > 0`, for all sufficiently large `Δ`, every finite bipartite graph `G` with maximum
degree at most `Δ` satisfies `χ_ℓ⋆(G) ≤ (1 + ε) * Δ / log Δ`. -/
theorem thm_bipartite : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Coloring Bool → ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
    (∀ v : V, G.degree v ≤ Δ) →
    (listPackingNumber G : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) := by
  intro ε hε
  obtain ⟨Δ₀, hΔ₀⟩ := exists_isDPPackable_bipartite_le hε
  refine ⟨Δ₀, fun {V} _ G _ part {Δ} hΔ hdeg ↦ ?_⟩
  obtain ⟨k, hk_pos, hk_pack, hk_le⟩ := hΔ₀ G part hΔ hdeg
  have hle : (listPackingNumber G : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast listPackingNumber_le_of_isListPackable hk_pos
      (isListPackable_of_isDPPackable hk_pack)
  exact hle.trans hk_le

end CounterexampleAndAsymptotics

end Papers.arxiv_2110_05230
