module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.Foundations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Switch-Set Ordering and Super-Switch Theory

Formalization of Section 3 of Xavier Badin de Montjoye, *A Recursive Algorithm for Solving Simple
Stochastic Games* (`arXiv:2110.01030`): switch-set monotonicity on binary SSGs, super-switches,
the repaired super-switch counting theorem (with the sharp hypothesis `S_σ ⊆ T`), and its
Tripathi–Valkanova–Kumar corollary (`T = V_MAX`).

## Main definitions

* `Papers.arxiv_2110_01030.SSG.IsSuperSwitch`: `(σ, T)`-super-switch (`main.tex:411`).
* `Papers.arxiv_2110_01030.SSG.switchedSet`: switched vertex set `D_{σ,σ'}` (`main.tex:561`).

## Main results

* `Papers.arxiv_2110_01030.SSG.isOptimalMax_fixVertices_switchSet`:
  Lemma `lem:opt_switch` (`main.tex:376-378`).
* `Papers.arxiv_2110_01030.SSG.maxValue_lt_of_switchSet_ssubset`:
  Proposition `prop:set_inclusion` (`main.tex:387-389`).
* `Papers.arxiv_2110_01030.SSG.maxValue_eq_and_agreesOn_of_switchSet_eq`:
  Lemma `lem:eq_vv` (`main.tex:397-399`).
* `Papers.arxiv_2110_01030.SSG.maxValue_lt_of_isSuperSwitch`:
  Lemma (`main.tex:551-553`).
* `Papers.arxiv_2110_01030.SSG.exists_superSwitches_of_switchSet_subset`:
  sharp repaired Theorem `thm:tripathi_super_switch` (`main.tex:563-565`) under `S_σ ⊆ T`.
* `Papers.arxiv_2110_01030.SSG.tripathi_valkanova_kumar_switches`:
  the `T = V_MAX` specialization (`main.tex:579`).
-/

public section

namespace Papers.arxiv_2110_01030

open Finset

namespace SSG

section SwitchSetLemmas

variable {V : Type*} [Fintype V] (G : SSG V)

/-- If a MAX vertex `x ∈ S_σ` has outdegree `2`, then its unique other out-neighbour belongs to
the improvement set `IS_σ(x)`. -/
theorem mem_improvementSet_of_ne_of_card_eq_two {σ : MaxStrategy G} {x y : V}
    (hx : G.kind x = .max) (hcard : (G.outNbrs x).card = 2)
    (hxS : x ∈ G.switchSet σ) (hy : y ∈ G.outNbrs x) (hne : y ≠ σ.choose x hx) :
    y ∈ G.improvementSet σ x := by
  classical
  obtain ⟨_, z, hz, hlt⟩ := G.mem_switchSet.mp hxS
  have hzne : z ≠ σ.choose x hx := by
    intro h
    rw [h, ← G.maxValue_max σ hx] at hlt
    exact lt_irrefl _ hlt
  have hpair : ({σ.choose x hx, z} : Finset V) ⊆ G.outNbrs x := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact σ.mem_outNbrs x hx
    · rw [Finset.mem_singleton.mp hw']; exact hz
  have hpair_card : ({σ.choose x hx, z} : Finset V).card = 2 :=
    Finset.card_pair hzne.symm
  have heq : ({σ.choose x hx, z} : Finset V) = G.outNbrs x :=
    Finset.eq_of_subset_of_card_le hpair (by omega)
  rw [← heq] at hy
  rcases Finset.mem_insert.mp hy with h1 | h2
  · exact absurd h1 hne
  · rw [Finset.mem_singleton.mp h2]
    exact G.mem_improvementSet.mpr ⟨hz, hlt⟩

/-- Equal value vectors have equal switch sets. -/
theorem switchSet_eq_of_maxValue_eq {σ₁ σ₂ : MaxStrategy G}
    (hv : G.maxValue σ₁ = G.maxValue σ₂) : G.switchSet σ₁ = G.switchSet σ₂ := by
  ext x
  simp only [G.mem_switchSet, hv]

/-- If `S_σ ⊆ T`, then `σ` is optimal in `G_{|T[σ]}`. -/
theorem isOptimalMax_fixVertices_of_switchSet_subset [DecidableEq V] {σ : MaxStrategy G}
    {T : Finset V} (hST : G.switchSet σ ⊆ T) :
    (G.fixVertices T σ).IsOptimalMax (G.restrictMaxStrategy T σ σ) :=
  (G.isOptimalMax_fixVertices_iff (fun _ _ _ => rfl)).mpr hST

/-- **Lemma `lem:opt_switch` (`main.tex:376-378`, Tripathi–Valkanova–Kumar 2011)**:
For any MAX strategy `σ`, `σ` is optimal in `G_{|S_σ[σ]}`. -/
theorem isOptimalMax_fixVertices_switchSet [DecidableEq V] (σ : MaxStrategy G) :
    (G.fixVertices (G.switchSet σ) σ).IsOptimalMax
      (G.restrictMaxStrategy (G.switchSet σ) σ σ) :=
  G.isOptimalMax_fixVertices_of_switchSet_subset Finset.Subset.rfl

/-- **Proposition `prop:set_inclusion` (`main.tex:387-389`)**:
In a binary SSG, if `S_σ ⊂ S_{σ'}`, then `v_{σ'} < v_σ`. -/
theorem maxValue_lt_of_switchSet_ssubset (hbin : G.IsBinary) {σ σ' : MaxStrategy G}
    (hsub : G.switchSet σ ⊂ G.switchSet σ') : G.maxValue σ' < G.maxValue σ := by
  classical
  by_cases hagree : G.AgreesOn (G.switchSet σ) σ' σ
  · have hle : G.maxValue σ' ≤ G.maxValue σ :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree
        (G.isOptimalMax_fixVertices_switchSet σ)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hSeq : G.switchSet σ' = G.switchSet σ := G.switchSet_eq_of_maxValue_eq heq
    exact hsub.2 (by rw [hSeq])
  · let σ'' : MaxStrategy G :=
      ⟨fun x hx => if x ∈ G.switchSet σ then σ.choose x hx else σ'.choose x hx,
       fun x hx => by
        by_cases h : x ∈ G.switchSet σ
        · simp [h, σ.mem_outNbrs x hx]
        · simp [h, σ'.mem_outNbrs x hx]⟩
    have hsw : G.IsSwitch σ' σ'' := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        apply hagree
        intro x hxS hx
        have h1 := congrArg (fun s : MaxStrategy G => s.choose x hx) heq
        simpa [σ'', hxS] using h1.symm
      · intro x hx hnotS'
        have hnotS : x ∉ G.switchSet σ := fun h => hnotS' (hsub.1 h)
        simp [σ'', hnotS]
      · intro x hx hne
        have hxS : x ∈ G.switchSet σ := by
          by_contra hnot
          exact hne (by simp [σ'', hnot])
        have hxS' : x ∈ G.switchSet σ' := hsub.1 hxS
        exact G.mem_improvementSet_of_ne_of_card_eq_two hx (hbin x hx) hxS'
          (σ''.mem_outNbrs x hx) hne
    have hlt : G.maxValue σ' < G.maxValue σ'' := G.maxValue_lt_of_isSwitch hsw
    have hagree'' : G.AgreesOn (G.switchSet σ) σ'' σ := by
      intro x hxS hx; simp [σ'', hxS]
    have hle : G.maxValue σ'' ≤ G.maxValue σ :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree''
        (G.isOptimalMax_fixVertices_switchSet σ)
    exact lt_of_lt_of_le hlt hle

/-- **Lemma `lem:eq_vv` (`main.tex:397-399`)**:
In a binary SSG, if `S_σ = S_{σ'}`, then `v_σ = v_{σ'}` and `σ` agrees with `σ'` on `S_σ`. -/
theorem maxValue_eq_and_agreesOn_of_switchSet_eq (hbin : G.IsBinary) {σ σ' : MaxStrategy G}
    (heq : G.switchSet σ = G.switchSet σ') :
    G.maxValue σ = G.maxValue σ' ∧ G.AgreesOn (G.switchSet σ) σ σ' := by
  classical
  have hstep : ∀ (a b : MaxStrategy G), G.switchSet a = G.switchSet b →
      ¬ G.AgreesOn (G.switchSet a) a b → G.maxValue b < G.maxValue a := by
    intro a b hab hdis
    let c : MaxStrategy G :=
      ⟨fun x hx => if x ∈ G.switchSet a then a.choose x hx else b.choose x hx,
       fun x hx => by
        by_cases h : x ∈ G.switchSet a
        · simp [h, a.mem_outNbrs x hx]
        · simp [h, b.mem_outNbrs x hx]⟩
    have hsw : G.IsSwitch b c := by
      refine ⟨?_, ?_, ?_⟩
      · intro hcb
        apply hdis
        intro x hxS hx
        have h1 := congrArg (fun s : MaxStrategy G => s.choose x hx) hcb
        simpa [c, hxS] using h1
      · intro x hx hnot
        have hnot' : x ∉ G.switchSet a := by rwa [hab]
        simp [c, hnot']
      · intro x hx hne
        have hxSa : x ∈ G.switchSet a := by
          by_contra hnot
          exact hne (by simp [c, hnot])
        have hxSb : x ∈ G.switchSet b := by rwa [← hab]
        exact G.mem_improvementSet_of_ne_of_card_eq_two hx (hbin x hx) hxSb
          (c.mem_outNbrs x hx) hne
    have hlt := G.maxValue_lt_of_isSwitch hsw
    have hle : G.maxValue c ≤ G.maxValue a :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl)
        (fun x hxS hx => by simp [c, hxS]) (G.isOptimalMax_fixVertices_switchSet a)
    exact lt_of_lt_of_le hlt hle
  have hagree : G.AgreesOn (G.switchSet σ) σ σ' := by
    by_contra hdis
    have h1 : G.maxValue σ' < G.maxValue σ := hstep σ σ' heq hdis
    have hdis' : ¬ G.AgreesOn (G.switchSet σ') σ' σ := by
      intro h
      exact hdis fun x hxS hx => (h x (heq ▸ hxS) hx).symm
    have h2 : G.maxValue σ < G.maxValue σ' := hstep σ' σ heq.symm hdis'
    exact lt_asymm h1 h2
  refine ⟨?_, hagree⟩
  have hopt1 := G.isOptimalMax_fixVertices_switchSet σ
  have hopt2 := G.isOptimalMax_fixVertices_switchSet σ'
  have hle1 : G.maxValue σ' ≤ G.maxValue σ :=
    G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl)
      (fun x hxS hx => (hagree x hxS hx).symm) hopt1
  have hle2 : G.maxValue σ ≤ G.maxValue σ' :=
    G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl)
      (fun x hxS hx => hagree x (heq ▸ hxS) hx) hopt2
  exact le_antisymm hle2 hle1

end SwitchSetLemmas

/-! ### Super-switches and Theorem `thm:tripathi_super_switch` -/

section SuperSwitchDefs

variable {V : Type*} [DecidableEq V] (G : SSG V)

/-- The set `D_{σ,σ'} = {x ∈ T | σ(x) ≠ σ'(x)}` of vertices switched in `T` (`main.tex:561`). -/
def switchedSet (σ σ' : MaxStrategy G) (T : Finset V) : Finset V :=
  T.filter fun x => ∃ (hx : G.kind x = .max), σ.choose x hx ≠ σ'.choose x hx

theorem mem_switchedSet {σ σ' : MaxStrategy G} {T : Finset V} {x : V} :
    x ∈ G.switchedSet σ σ' T ↔
      x ∈ T ∧ ∃ (hx : G.kind x = .max), σ.choose x hx ≠ σ'.choose x hx := by
  simp [switchedSet]

theorem switchedSet_subset (σ σ' : MaxStrategy G) (T : Finset V) :
    G.switchedSet σ σ' T ⊆ T :=
  Finset.filter_subset _ _

/-- Strategy mixing `σ'` on `E` and `σ` outside `E`. -/
def mixStrategy (σ σ' : MaxStrategy G) (E : Finset V) : MaxStrategy G where
  choose x hx := if x ∈ E then σ'.choose x hx else σ.choose x hx
  mem_outNbrs x hx := by
    by_cases h : x ∈ E
    · simp [h, σ'.mem_outNbrs x hx]
    · simp [h, σ.mem_outNbrs x hx]

theorem mixStrategy_choose_of_mem (σ σ' : MaxStrategy G) {E : Finset V} {x : V}
    (hxE : x ∈ E) (hx : G.kind x = .max) :
    (G.mixStrategy σ σ' E).choose x hx = σ'.choose x hx := by
  simp [mixStrategy, hxE]

theorem mixStrategy_choose_of_not_mem (σ σ' : MaxStrategy G) {E : Finset V} {x : V}
    (hxE : x ∉ E) (hx : G.kind x = .max) :
    (G.mixStrategy σ σ' E).choose x hx = σ.choose x hx := by
  simp [mixStrategy, hxE]

end SuperSwitchDefs

section SuperSwitch

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SSG V)

/-- A strategy `σ'` is a `(σ, T)`-super-switch (`main.tex:411`) if it is obtained from an
intermediate `σ`-switch `σ_mid` agreeing with `σ` outside `T` by taking an optimal strategy of
`G_{|T[σ_mid]}` (identified with a strategy of `G` agreeing with `σ_mid` on `T`). -/
@[expose] def IsSuperSwitch (σ : MaxStrategy G) (T : Finset V) (σ' : MaxStrategy G) : Prop :=
  ∃ σ_mid : MaxStrategy G,
    G.IsSwitch σ σ_mid ∧
    (∀ x (hx : G.kind x = .max), x ∉ T → σ_mid.choose x hx = σ.choose x hx) ∧
    G.AgreesOn T σ' σ_mid ∧
    (G.fixVertices T σ_mid).IsOptimalMax (G.restrictMaxStrategy T σ_mid σ')

/-- Equivalent direct characterization of `(σ, T)`-super-switches. -/
theorem isSuperSwitch_iff {σ : MaxStrategy G} {T : Finset V} {σ' : MaxStrategy G} :
    G.IsSuperSwitch σ T σ' ↔
      (G.switchedSet σ σ' T).Nonempty ∧
      (∀ x ∈ G.switchedSet σ σ' T, ∀ (hx : G.kind x = .max),
        σ'.choose x hx ∈ G.improvementSet σ x) ∧
      G.switchSet σ' ⊆ T := by
  constructor
  · rintro ⟨σ_mid, hsw, hout, hagree, hopt⟩
    have hD_ne : (G.switchedSet σ σ' T).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hsw.1
      ext x hx
      by_cases hxT : x ∈ T
      · by_contra hne
        have hne' : σ.choose x hx ≠ σ'.choose x hx := by
          rw [hagree x hxT hx]; exact Ne.symm hne
        have hxD : x ∈ G.switchedSet σ σ' T := G.mem_switchedSet.mpr ⟨hxT, hx, hne'⟩
        rw [hemp] at hxD
        exact Finset.notMem_empty x hxD
      · exact hout x hx hxT
    refine ⟨hD_ne, ?_, ?_⟩
    · intro x hxD hx
      obtain ⟨hxT, _, hne⟩ := G.mem_switchedSet.mp hxD
      have hmid : σ'.choose x hx = σ_mid.choose x hx := hagree x hxT hx
      rw [hmid]
      exact hsw.2.2 x hx (by rw [← hmid]; exact Ne.symm hne)
    · exact (G.isOptimalMax_fixVertices_iff hagree).mp hopt
  · rintro ⟨hD_ne, himp, hsub⟩
    let σ_mid := G.mixStrategy σ σ' T
    refine ⟨σ_mid, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro heq
        obtain ⟨x, hxD⟩ := hD_ne
        obtain ⟨hxT, hx, hne⟩ := G.mem_switchedSet.mp hxD
        have h1 := congrArg (fun s : MaxStrategy G => s.choose x hx) heq
        simp only [σ_mid, G.mixStrategy_choose_of_mem σ σ' hxT hx] at h1
        exact hne h1.symm
      · intro x hx hnotS
        by_cases hxT : x ∈ T
        · rw [G.mixStrategy_choose_of_mem σ σ' hxT hx]
          by_contra hne
          have hxD : x ∈ G.switchedSet σ σ' T := G.mem_switchedSet.mpr ⟨hxT, hx, Ne.symm hne⟩
          have hlt := (G.mem_improvementSet.mp (himp x hxD hx)).2
          exact hnotS (G.mem_switchSet.mpr ⟨hx, σ'.choose x hx, σ'.mem_outNbrs x hx, hlt⟩)
        · exact G.mixStrategy_choose_of_not_mem σ σ' hxT hx
      · intro x hx hne
        have hxT : x ∈ T := by
          by_contra hnot
          exact hne (G.mixStrategy_choose_of_not_mem σ σ' hnot hx)
        rw [G.mixStrategy_choose_of_mem σ σ' hxT hx] at hne ⊢
        exact himp x (G.mem_switchedSet.mpr ⟨hxT, hx, Ne.symm hne⟩) hx
    · intro x hx hxT
      exact G.mixStrategy_choose_of_not_mem σ σ' hxT hx
    · intro x hxT hx
      exact (G.mixStrategy_choose_of_mem σ σ' hxT hx).symm
    · exact (G.isOptimalMax_fixVertices_iff (fun x hxT hx =>
        (G.mixStrategy_choose_of_mem σ σ' hxT hx).symm)).mpr hsub

/-- **Lemma (`main.tex:551-553`)**: Every `(σ, T)`-super-switch `σ'` strictly increases value:
`v_σ < v_{σ'}`. -/
theorem maxValue_lt_of_isSuperSwitch {σ : MaxStrategy G} {T : Finset V} {σ' : MaxStrategy G}
    (hss : G.IsSuperSwitch σ T σ') : G.maxValue σ < G.maxValue σ' := by
  rcases hss with ⟨σ_mid, hsw, _, hagree, hopt⟩
  have hlt : G.maxValue σ < G.maxValue σ_mid := G.maxValue_lt_of_isSwitch hsw
  have hle : G.maxValue σ_mid ≤ G.maxValue σ' :=
    G.maxValue_le_of_isOptimalMax_fixVertices hagree (fun _ _ _ => rfl) hopt
  exact lt_of_lt_of_le hlt hle

/-! #### Auxiliary subgame machinery for Theorem `thm:tripathi_super_switch` -/

/-- The restricted subgame `G'` from `main.tex:568,574`: vertices in `T \ K` are fixed to `σ`,
and each MAX vertex `x ∈ K` has its out-neighbourhood restricted to `{σ(x), σ'(x)}`. -/
private def binarySubgame (T K : Finset V) (σ σ' : MaxStrategy G)
    (hKdiff : ∀ x ∈ K, ∀ (hx : G.kind x = .max), σ.choose x hx ≠ σ'.choose x hx) : SSG V where
  kind := (G.fixVertices (T \ K) σ).kind
  outNbrs x :=
    if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
    else (G.fixVertices (T \ K) σ).outNbrs x
  two_le_card_max x hx := by
    by_cases h : x ∈ K ∧ G.kind x = .max
    · rw [dite_eq_left h, Finset.card_pair (hKdiff x h.1 h.2)]
    · rw [dite_eq_right h]
      exact (G.fixVertices (T \ K) σ).two_le_card_max x hx
  two_le_card_min x hx := by
    have hnot : ¬ (x ∈ K ∧ G.kind x = .max) := by
      intro h
      have hmin := (G.fixVertices_kind_eq_min_iff (T \ K) σ x).mp hx
      exact absurd (h.2.symm.trans hmin) (by decide)
    rw [dite_eq_right hnot]
    exact (G.fixVertices (T \ K) σ).two_le_card_min x hx
  prob := (G.fixVertices (T \ K) σ).prob
  prob_nonneg := (G.fixVertices (T \ K) σ).prob_nonneg
  prob_eq_zero_of_not_mem x hx y hy := by
    have hnot : ¬ (x ∈ K ∧ G.kind x = .max) := by
      intro h
      have hmax : (G.fixVertices (T \ K) σ).kind x = .max :=
        (G.fixVertices_kind_eq_max_iff (T \ K) σ x).mpr
          ⟨fun hmem => (Finset.mem_sdiff.mp hmem).2 h.1, h.2⟩
      exact absurd (hmax.symm.trans hx) (by decide)
    rw [dite_eq_right hnot] at hy
    exact (G.fixVertices (T \ K) σ).prob_eq_zero_of_not_mem x hx y hy
  sum_prob_random x hx := by
    have hnot : ¬ (x ∈ K ∧ G.kind x = .max) := by
      intro h
      have hmax : (G.fixVertices (T \ K) σ).kind x = .max :=
        (G.fixVertices_kind_eq_max_iff (T \ K) σ x).mpr
          ⟨fun hmem => (Finset.mem_sdiff.mp hmem).2 h.1, h.2⟩
      exact absurd (hmax.symm.trans hx) (by decide)
    rw [dite_eq_right hnot]
    exact (G.fixVertices (T \ K) σ).sum_prob_random x hx
  sinkVal := (G.fixVertices (T \ K) σ).sinkVal
  sinkVal_nonneg x hx := (G.fixVertices (T \ K) σ).sinkVal_nonneg x hx
  sinkVal_le_one x hx := (G.fixVertices (T \ K) σ).sinkVal_le_one x hx

/-- Any strategy `s` agreeing with `σ` on `T \ K` and choosing from `{σ(x), σ'(x)}` on `K`
lifts to `binarySubgame T K σ σ'` with the exact same value vector. -/
private theorem binarySubgame_lift {T K : Finset V} {σ σ' : MaxStrategy G}
    (hKdiff : ∀ x ∈ K, ∀ (hx : G.kind x = .max), σ.choose x hx ≠ σ'.choose x hx)
    (s : MaxStrategy G) (hagreeK : G.AgreesOn (T \ K) s σ)
    (htwo : ∀ x ∈ K, ∀ (hx : G.kind x = .max),
      s.choose x hx = σ.choose x hx ∨ s.choose x hx = σ'.choose x hx) :
    let G' := G.binarySubgame T K σ σ' hKdiff
    ∃ s' : MaxStrategy G',
      (∀ x (hx : G'.kind x = .max),
        s'.choose x hx = s.choose x ((G.fixVertices_kind_eq_max_iff (T \ K) σ x).mp hx).2) ∧
      G'.maxValue s' = G.maxValue s := by
  intro G'
  let s' : MaxStrategy G' :=
    ⟨fun x hx => s.choose x ((G.fixVertices_kind_eq_max_iff (T \ K) σ x).mp hx).2,
     fun x hx => by
      have hx' := (G.fixVertices_kind_eq_max_iff (T \ K) σ x).mp hx
      by_cases hxK : x ∈ K
      · have hcond : x ∈ K ∧ G.kind x = .max := ⟨hxK, hx'.2⟩
        change s.choose x hx'.2 ∈
          if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
          else (G.fixVertices (T \ K) σ).outNbrs x
        rw [dite_eq_left hcond]
        rcases htwo x hxK hx'.2 with h1 | h2
        · rw [h1]; exact Finset.mem_insert_self _ _
        · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hcond : ¬ (x ∈ K ∧ G.kind x = .max) := fun h => hxK h.1
        change s.choose x hx'.2 ∈
          if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
          else (G.fixVertices (T \ K) σ).outNbrs x
        rw [dite_eq_right hcond, G.fixVertices_outNbrs_of_max (T \ K) σ hx]
        exact s.mem_outNbrs x hx'.2⟩
  refine ⟨s', fun _ _ => rfl, ?_⟩
  have hminOp : ∀ u, G'.minOp s' u =
      (G.fixVertices (T \ K) σ).minOp (G.restrictMaxStrategy (T \ K) σ s) u := by
    intro u
    funext x
    cases hkind : G'.kind x with
    | max =>
      rw [G'.minOp_max s' u hkind, (G.fixVertices (T \ K) σ).minOp_max _ u hkind,
        G.restrictMaxStrategy_choose (T \ K) σ s hkind]
    | min =>
      rw [G'.minOp_min s' u hkind, (G.fixVertices (T \ K) σ).minOp_min _ u hkind]
      have hnot : ¬ (x ∈ K ∧ G.kind x = .max) := by
        intro h
        have hm := (G.fixVertices_kind_eq_min_iff (T \ K) σ x).mp hkind
        exact absurd (h.2.symm.trans hm) (by decide)
      have hnbr : G'.outNbrs x = (G.fixVertices (T \ K) σ).outNbrs x := by
        change (if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
          else (G.fixVertices (T \ K) σ).outNbrs x) = _
        exact dite_eq_right hnot
      congr 1
    | random =>
      rw [G'.minOp_random s' u hkind, (G.fixVertices (T \ K) σ).minOp_random _ u hkind]
      rfl
    | sink =>
      rw [G'.minOp_sink s' u hkind, (G.fixVertices (T \ K) σ).minOp_sink _ u hkind]
      rfl
  have hval_eq : G'.maxValue s' =
      (G.fixVertices (T \ K) σ).maxValue (G.restrictMaxStrategy (T \ K) σ s) := by
    funext x
    have hiter : ∀ t, (G'.minOp s')^[t] 0 =
        ((G.fixVertices (T \ K) σ).minOp (G.restrictMaxStrategy (T \ K) σ s))^[t] 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hminOp]
    have ht := ((G.fixVertices (T \ K) σ).tendsto_minOp_iterate_zero
      (G.restrictMaxStrategy (T \ K) σ s) x).congr fun t => congrFun (hiter t).symm x
    exact tendsto_nhds_unique (G'.tendsto_minOp_iterate_zero s' x) ht
  rw [hval_eq, G.maxValue_fixVertices hagreeK]

/-- Choose an optimal strategy of `G_{|T[mix(σ, σ', E)]}`, extended back to `G`. -/
private noncomputable def subSuper (T : Finset V) (σ σ' : MaxStrategy G) (E : Finset V) :
    MaxStrategy G :=
  G.extendMaxStrategy T (G.mixStrategy σ σ' E)
    (G.fixVertices T (G.mixStrategy σ σ' E)).exists_optimalMax.choose

private theorem subSuper_agreesOn (T : Finset V) (σ σ' : MaxStrategy G) (E : Finset V) :
    G.AgreesOn T (G.subSuper T σ σ' E) (G.mixStrategy σ σ' E) :=
  G.extendMaxStrategy_agreesOn T _ _

private theorem subSuper_optimal (T : Finset V) (σ σ' : MaxStrategy G) (E : Finset V) :
    (G.fixVertices T (G.mixStrategy σ σ' E)).IsOptimalMax
      (G.restrictMaxStrategy T (G.mixStrategy σ σ' E) (G.subSuper T σ σ' E)) := by
  rw [subSuper, G.restrict_extendMaxStrategy]
  exact (G.fixVertices T (G.mixStrategy σ σ' E)).exists_optimalMax.choose_spec

private theorem subSuper_switchSet_subset (T : Finset V) (σ σ' : MaxStrategy G) (E : Finset V) :
    G.switchSet (G.subSuper T σ σ' E) ⊆ T :=
  (G.isOptimalMax_fixVertices_iff (G.subSuper_agreesOn T σ σ' E)).mp
    (G.subSuper_optimal T σ σ' E)

private theorem maxValue_subSuper_eq_of_opt {T : Finset V} {σ σ' σt : MaxStrategy G}
    {E : Finset V} (hagree : G.AgreesOn T σt (G.mixStrategy σ σ' E))
    (hopt : G.switchSet σt ⊆ T) :
    G.maxValue σt = G.maxValue (G.subSuper T σ σ' E) := by
  have h1 : G.maxValue σt ≤ G.maxValue (G.subSuper T σ σ' E) :=
    G.maxValue_le_of_isOptimalMax_fixVertices (G.subSuper_agreesOn T σ σ' E) hagree
      (G.subSuper_optimal T σ σ' E)
  have h2 : G.maxValue (G.subSuper T σ σ' E) ≤ G.maxValue σt :=
    G.maxValue_le_of_isOptimalMax_fixVertices hagree (G.subSuper_agreesOn T σ σ' E)
      ((G.isOptimalMax_fixVertices_iff hagree).mpr hopt)
  exact le_antisymm h1 h2

private theorem subSuper_isSuperSwitch {T : Finset V} {σ σ' : MaxStrategy G}
    (hss : G.IsSuperSwitch σ T σ') {E : Finset V}
    (hED : E ⊆ G.switchedSet σ σ' T) (hEne : E.Nonempty) :
    G.IsSuperSwitch σ T (G.subSuper T σ σ' E) := by
  obtain ⟨_, himp, _⟩ := G.isSuperSwitch_iff.mp hss
  rw [G.isSuperSwitch_iff]
  have hswEq : G.switchedSet σ (G.subSuper T σ σ' E) T = E := by
    ext x
    rw [G.mem_switchedSet]
    constructor
    · rintro ⟨hxT, hx, hne⟩
      rw [G.subSuper_agreesOn T σ σ' E x hxT hx] at hne
      by_contra hxE
      exact hne (G.mixStrategy_choose_of_not_mem σ σ' hxE hx).symm
    · intro hxE
      obtain ⟨hxT, hx, hne⟩ := G.mem_switchedSet.mp (hED hxE)
      refine ⟨hxT, hx, ?_⟩
      rw [G.subSuper_agreesOn T σ σ' E x hxT hx, G.mixStrategy_choose_of_mem σ σ' hxE hx]
      exact hne
  refine ⟨by rw [hswEq]; exact hEne, ?_, G.subSuper_switchSet_subset T σ σ' E⟩
  intro x hxsw hx
  rw [hswEq] at hxsw
  have hxT : x ∈ T := G.switchedSet_subset σ σ' T (hED hxsw)
  rw [G.subSuper_agreesOn T σ σ' E x hxT hx, G.mixStrategy_choose_of_mem σ σ' hxsw hx]
  exact himp x (hED hxsw) hx

/-- Key subgame lemma for `thm:tripathi_super_switch`: assuming `S_σ ⊆ T`, for any nonempty
`K ⊆ D_{σ,σ'}`, let `K' = {x ∈ K | v_{σ_K}(σ(x)) > v_{σ_K}(x)}`. Then `K' ⊂ K` and
`v_{σ_{K'}} ≤ v_{σ_K}`. -/
private theorem subSuper_backSwitch_bound {T : Finset V} {σ σ' : MaxStrategy G}
    (hST : G.switchSet σ ⊆ T) (hss : G.IsSuperSwitch σ T σ')
    {K : Finset V} (hKD : K ⊆ G.switchedSet σ σ' T) (hKne : K.Nonempty) :
    let K' := K.filter fun x =>
      ∃ (hx : G.kind x = .max),
        G.maxValue (G.subSuper T σ σ' K) x <
          G.maxValue (G.subSuper T σ σ' K) (σ.choose x hx)
    K' ⊂ K ∧ G.maxValue (G.subSuper T σ σ' K') ≤ G.maxValue (G.subSuper T σ σ' K) := by
  intro K'
  have hKdiff : ∀ x ∈ K, ∀ (hx : G.kind x = .max), σ.choose x hx ≠ σ'.choose x hx := by
    intro x hxK hx
    obtain ⟨_, _, hne⟩ := G.mem_switchedSet.mp (hKD hxK)
    exact hne
  let G' := G.binarySubgame T K σ σ' hKdiff
  have hKT : K ⊆ T := hKD.trans (G.switchedSet_subset σ σ' T)
  let σK := G.subSuper T σ σ' K
  let σK' := G.subSuper T σ σ' K'
  obtain ⟨sK, hsK_ch, hsK_val⟩ := G.binarySubgame_lift hKdiff σK
    (fun x hxS hx => by
      obtain ⟨hxT, hxnotK⟩ := Finset.mem_sdiff.mp hxS
      rw [G.subSuper_agreesOn T σ σ' K x hxT hx, G.mixStrategy_choose_of_not_mem σ σ' hxnotK hx])
    (fun x hxK hx => by
      right
      rw [G.subSuper_agreesOn T σ σ' K x (hKT hxK) hx, G.mixStrategy_choose_of_mem σ σ' hxK hx])
  -- Compute the switch set of sK in G': it is literally K'.
  have hS'_eq : G'.switchSet sK = K' := by
    ext x
    rw [G'.mem_switchSet, hsK_val]
    constructor
    · rintro ⟨hmax', y, hy, hlt⟩
      have hx' := (G.fixVertices_kind_eq_max_iff (T \ K) σ x).mp hmax'
      have hxK : x ∈ K := by
        by_contra hnotK
        have hyG : y ∈ G.outNbrs x := by
          have hcond : ¬ (x ∈ K ∧ G.kind x = .max) := fun h => hnotK h.1
          change y ∈ if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
            else (G.fixVertices (T \ K) σ).outNbrs x at hy
          rw [dite_eq_right hcond, G.fixVertices_outNbrs_of_max (T \ K) σ hmax'] at hy
          exact hy
        have hxS : x ∈ G.switchSet σK := G.mem_switchSet.mpr ⟨hx'.2, y, hyG, hlt⟩
        exact hx'.1 (Finset.mem_sdiff.mpr ⟨G.subSuper_switchSet_subset T σ σ' K hxS, hnotK⟩)
      have hcond : x ∈ K ∧ G.kind x = .max := ⟨hxK, hx'.2⟩
      change y ∈ if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
        else (G.fixVertices (T \ K) σ).outNbrs x at hy
      rw [dite_eq_left hcond] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨hxK, hx'.2, hlt⟩
      · rw [Finset.mem_singleton.mp hy'] at hlt
        have hch : σK.choose x hx'.2 = σ'.choose x hx'.2 := by
          rw [G.subSuper_agreesOn T σ σ' K x (hKT hxK) hx'.2,
            G.mixStrategy_choose_of_mem σ σ' hxK hx'.2]
        rw [← hch, ← G.maxValue_max σK hx'.2] at hlt
        exact absurd hlt (lt_irrefl _)
    · intro hxK'
      obtain ⟨hxK, hx, hlt⟩ := Finset.mem_filter.mp hxK'
      have hmax' : G'.kind x = .max :=
        (G.fixVertices_kind_eq_max_iff (T \ K) σ x).mpr
          ⟨fun hmem => (Finset.mem_sdiff.mp hmem).2 hxK, hx⟩
      refine ⟨hmax', σ.choose x hx, ?_, hlt⟩
      have hcond : x ∈ K ∧ G.kind x = .max := ⟨hxK, hx⟩
      change σ.choose x hx ∈ if h : x ∈ K ∧ G.kind x = .max then {σ.choose x h.2, σ'.choose x h.2}
        else (G.fixVertices (T \ K) σ).outNbrs x
      rw [dite_eq_left hcond]
      exact Finset.mem_insert_self _ _
  -- Part 1: K' ⊂ K.
  have hK'_ssub : K' ⊂ K := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    let σBack : MaxStrategy G :=
      ⟨fun x hx => if x ∈ K then σ.choose x hx else σK.choose x hx,
       fun x hx => by
        by_cases h : x ∈ K
        · simp [h, σ.mem_outNbrs x hx]
        · simp [h, σK.mem_outNbrs x hx]⟩
    have hswBack : G.IsSwitch σK σBack := by
      refine ⟨?_, ?_, ?_⟩
      · intro hbeq
        obtain ⟨x, hxK⟩ := hKne
        obtain ⟨hxT, hx, hne⟩ := G.mem_switchedSet.mp (hKD hxK)
        have h1 := congrArg (fun s : MaxStrategy G => s.choose x hx) hbeq
        simp only [σBack, hxK, ↓reduceIte] at h1
        rw [G.subSuper_agreesOn T σ σ' K x hxT hx,
          G.mixStrategy_choose_of_mem σ σ' hxK hx] at h1
        exact hne h1
      · intro x hx hnotS
        have hnotK : x ∉ K := by
          intro hxK
          obtain ⟨_, _, hlt⟩ := Finset.mem_filter.mp (heq.symm ▸ hxK : x ∈ K')
          exact hnotS (G.mem_switchSet.mpr ⟨hx, σ.choose x hx, σ.mem_outNbrs x hx, hlt⟩)
        simp [σBack, hnotK]
      · intro x hx hne
        have hxK : x ∈ K := by
          by_contra hnot
          exact hne (by simp [σBack, hnot])
        obtain ⟨_, _, hlt⟩ := Finset.mem_filter.mp (heq.symm ▸ hxK : x ∈ K')
        simpa [σBack, hxK] using G.mem_improvementSet.mpr ⟨σ.mem_outNbrs x hx, hlt⟩
    have hlt1 : G.maxValue σK < G.maxValue σBack := G.maxValue_lt_of_isSwitch hswBack
    have hagreeBack : G.AgreesOn T σBack σ := by
      intro x hxT hx
      by_cases hxK : x ∈ K
      · simp [σBack, hxK]
      · simp only [σBack, hxK, ↓reduceIte]
        rw [G.subSuper_agreesOn T σ σ' K x hxT hx,
          G.mixStrategy_choose_of_not_mem σ σ' hxK hx]
    have hle1 : G.maxValue σBack ≤ G.maxValue σ :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagreeBack
        (G.isOptimalMax_fixVertices_of_switchSet_subset hST)
    have hlt0 : G.maxValue σ < G.maxValue σK :=
      G.maxValue_lt_of_isSuperSwitch (G.subSuper_isSuperSwitch hss hKD hKne)
    exact not_lt_of_ge hle1 (lt_trans hlt0 hlt1)
  -- Part 2: v_{σK'} ≤ v_{σK}.
  obtain ⟨sK', hsK'_ch, hsK'_val⟩ := G.binarySubgame_lift hKdiff σK'
    (fun x hxS hx => by
      obtain ⟨hxT, hxnotK⟩ := Finset.mem_sdiff.mp hxS
      have hxnotK' : x ∉ K' := fun h => hxnotK (hK'_ssub.1 h)
      rw [G.subSuper_agreesOn T σ σ' K' x hxT hx, G.mixStrategy_choose_of_not_mem σ σ' hxnotK' hx])
    (fun x hxK hx => by
      rw [G.subSuper_agreesOn T σ σ' K' x (hKT hxK) hx]
      by_cases hxK' : x ∈ K'
      · right; exact G.mixStrategy_choose_of_mem σ σ' hxK' hx
      · left; exact G.mixStrategy_choose_of_not_mem σ σ' hxK' hx)
  have hopt_sK : (G'.fixVertices K' sK).IsOptimalMax (G'.restrictMaxStrategy K' sK sK) := by
    rw [← hS'_eq]
    exact G'.isOptimalMax_fixVertices_switchSet sK
  have hagree_sK' : G'.AgreesOn K' sK' sK := by
    intro x hxK' hmax'
    have hx := ((G.fixVertices_kind_eq_max_iff (T \ K) σ x).mp hmax').2
    rw [hsK'_ch x hmax', hsK_ch x hmax']
    have hxK : x ∈ K := hK'_ssub.1 hxK'
    rw [G.subSuper_agreesOn T σ σ' K' x (hKT hxK) hx,
      G.mixStrategy_choose_of_mem σ σ' hxK' hx,
      G.subSuper_agreesOn T σ σ' K x (hKT hxK) hx,
      G.mixStrategy_choose_of_mem σ σ' hxK hx]
  have hle_val : G.maxValue σK' ≤ G.maxValue σK := by
    rw [← hsK'_val, ← hsK_val]
    exact G'.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree_sK' hopt_sK
  exact ⟨hK'_ssub, hle_val⟩

/-- Two-element case (`main.tex:570`): for distinct `x, y ∈ D_{σ,σ'}` (with `S_σ ⊆ T`),
if `¬ (v_{σ_{y}} < v_{σ_{x}})` and `v_{σ_{x}} ≠ v_{σ_{y}}`, then `σ'(y) ∈ IS_{σ_{x}}(y)`. -/
private theorem improvement_of_singleton_not_gt {T : Finset V} {σ σ' : MaxStrategy G}
    (hST : G.switchSet σ ⊆ T) (hss : G.IsSuperSwitch σ T σ')
    {x y : V} (hxD : x ∈ G.switchedSet σ σ' T) (hyD : y ∈ G.switchedSet σ σ' T)
    (hxy : x ≠ y)
    (hnotgt : ¬ (G.maxValue (G.subSuper T σ σ' {y}) < G.maxValue (G.subSuper T σ σ' {x})))
    (hne : G.maxValue (G.subSuper T σ σ' {x}) ≠ G.maxValue (G.subSuper T σ σ' {y})) :
    ∀ (hy : G.kind y = .max),
      σ'.choose y hy ∈ G.improvementSet (G.subSuper T σ σ' {x}) y := by
  intro hy
  obtain ⟨hxT, hx, hxne⟩ := G.mem_switchedSet.mp hxD
  obtain ⟨hyT, _, _⟩ := G.mem_switchedSet.mp hyD
  have hKT : ({x, y} : Finset V) ⊆ G.switchedSet σ σ' T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxD
    · rw [Finset.mem_singleton.mp hz']; exact hyD
  let σx := G.subSuper T σ σ' {x}
  let σy := G.subSuper T σ σ' {y}
  refine G.mem_improvementSet.mpr ⟨σ'.mem_outNbrs y hy, ?_⟩
  by_contra hnotlt
  have hx_not_back : ¬ (G.maxValue σx x < G.maxValue σx (σ.choose x hx)) := by
    intro hlt_back
    let σBack : MaxStrategy G :=
      ⟨fun z hz => if z = x then σ.choose z hz else σx.choose z hz,
       fun z hz => by
        by_cases h : z = x
        · subst h; simp [σ.mem_outNbrs z hz]
        · simp [h, σx.mem_outNbrs z hz]⟩
    have hsw : G.IsSwitch σx σBack := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        have h1 := congrArg (fun s : MaxStrategy G => s.choose x hx) heq
        simp only [σBack, ↓reduceIte] at h1
        rw [G.subSuper_agreesOn T σ σ' {x} x hxT hx,
          G.mixStrategy_choose_of_mem σ σ' (Finset.mem_singleton_self x) hx] at h1
        exact hxne h1
      · intro z hz hnotS
        by_cases hzx : z = x
        · subst hzx
          exact absurd (G.mem_switchSet.mpr ⟨hz, σ.choose z hz, σ.mem_outNbrs z hz, hlt_back⟩)
            hnotS
        · simp [σBack, hzx]
      · intro z hz hnez
        by_cases hzx : z = x
        · subst hzx
          simpa [σBack] using G.mem_improvementSet.mpr ⟨σ.mem_outNbrs z hz, hlt_back⟩
        · simp [σBack, hzx] at hnez
    have hlt1 := G.maxValue_lt_of_isSwitch hsw
    have hagree : G.AgreesOn T σBack σ := by
      intro z hzT hz
      by_cases hzx : z = x
      · simp [σBack, hzx]
      · simp only [σBack, hzx, ↓reduceIte]
        rw [G.subSuper_agreesOn T σ σ' {x} z hzT hz,
          G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzx]) hz]
    have hle1 : G.maxValue σBack ≤ G.maxValue σ :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree
        (G.isOptimalMax_fixVertices_of_switchSet_subset hST)
    have hlt0 : G.maxValue σ < G.maxValue σx :=
      G.maxValue_lt_of_isSuperSwitch (G.subSuper_isSuperSwitch hss
        (Finset.singleton_subset_iff.mpr hxD) (Finset.singleton_nonempty x))
    exact not_lt_of_ge hle1 (lt_trans hlt0 hlt1)
  have hKdiff : ∀ z ∈ ({x, y} : Finset V), ∀ (hz : G.kind z = .max),
      σ.choose z hz ≠ σ'.choose z hz :=
    fun z hz _ => (G.mem_switchedSet.mp (hKT hz)).2.choose_spec
  let G' := G.binarySubgame T {x, y} σ σ' hKdiff
  obtain ⟨sx', _, hsx'_val⟩ := G.binarySubgame_lift hKdiff σx
    (fun z hz hzmax => by
      obtain ⟨hzT, hznot⟩ := Finset.mem_sdiff.mp hz
      have hzx : z ≠ x := fun h => hznot (h ▸ Finset.mem_insert_self x {y})
      rw [G.subSuper_agreesOn T σ σ' {x} z hzT hzmax,
        G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzx]) hzmax])
    (fun z hz hzmax => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · right
        rw [G.subSuper_agreesOn T σ σ' {z} z hxT hzmax,
          G.mixStrategy_choose_of_mem σ σ' (Finset.mem_singleton_self z) hzmax]
      · obtain rfl := Finset.mem_singleton.mp hz'
        left
        rw [G.subSuper_agreesOn T σ σ' {x} z hyT hzmax,
          G.mixStrategy_choose_of_not_mem σ σ' (by simp [hxy.symm]) hzmax])
  obtain ⟨sy', _, hsy'_val⟩ := G.binarySubgame_lift hKdiff σy
    (fun z hz hzmax => by
      obtain ⟨hzT, hznot⟩ := Finset.mem_sdiff.mp hz
      have hzy : z ≠ y := fun h =>
        hznot (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [G.subSuper_agreesOn T σ σ' {y} z hzT hzmax,
        G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzy]) hzmax])
    (fun z hz hzmax => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · left
        rw [G.subSuper_agreesOn T σ σ' {y} z hxT hzmax,
          G.mixStrategy_choose_of_not_mem σ σ' (by simp [hxy]) hzmax]
      · obtain rfl := Finset.mem_singleton.mp hz'
        right
        rw [G.subSuper_agreesOn T σ σ' {z} z hyT hzmax,
          G.mixStrategy_choose_of_mem σ σ' (Finset.mem_singleton_self z) hzmax])
  have hemp : G'.switchSet sx' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hzS
    obtain ⟨hmax', w, hw, hlt⟩ := G'.mem_switchSet.mp hzS
    rw [hsx'_val] at hlt
    have hz' := (G.fixVertices_kind_eq_max_iff (T \ {x, y}) σ z).mp hmax'
    by_cases hzK : z ∈ ({x, y} : Finset V)
    · have hcond : z ∈ ({x, y} : Finset V) ∧ G.kind z = .max := ⟨hzK, hz'.2⟩
      change w ∈ if h : z ∈ ({x, y} : Finset V) ∧ G.kind z = .max then
          {σ.choose z h.2, σ'.choose z h.2}
        else (G.fixVertices (T \ {x, y}) σ).outNbrs z at hw
      rw [dite_eq_left hcond] at hw
      rcases Finset.mem_insert.mp hzK with rfl | hzK'
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hx_not_back hlt
        · rw [Finset.mem_singleton.mp hw'] at hlt
          have hch : σx.choose z hx = σ'.choose z hx := by
            rw [G.subSuper_agreesOn T σ σ' {z} z hxT hx,
              G.mixStrategy_choose_of_mem σ σ' (Finset.mem_singleton_self z) hx]
          rw [← hch, ← G.maxValue_max σx hx] at hlt
          exact lt_irrefl _ hlt
      · obtain rfl := Finset.mem_singleton.mp hzK'
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · have hch : σx.choose z hy = σ.choose z hy := by
            rw [G.subSuper_agreesOn T σ σ' {x} z hyT hy,
              G.mixStrategy_choose_of_not_mem σ σ' (by simp [hxy.symm]) hy]
          rw [← hch, ← G.maxValue_max σx hy] at hlt
          exact lt_irrefl _ hlt
        · rw [Finset.mem_singleton.mp hw'] at hlt
          exact hnotlt hlt
    · have hcond : ¬ (z ∈ ({x, y} : Finset V) ∧ G.kind z = .max) := fun h => hzK h.1
      change w ∈ if h : z ∈ ({x, y} : Finset V) ∧ G.kind z = .max then
          {σ.choose z h.2, σ'.choose z h.2}
        else (G.fixVertices (T \ {x, y}) σ).outNbrs z at hw
      rw [dite_eq_right hcond, G.fixVertices_outNbrs_of_max (T \ {x, y}) σ hmax'] at hw
      have hzS_G : z ∈ G.switchSet σx := G.mem_switchSet.mpr ⟨hz'.2, w, hw, hlt⟩
      exact hz'.1 (Finset.mem_sdiff.mpr ⟨G.subSuper_switchSet_subset T σ σ' {x} hzS_G, hzK⟩)
  have hopt_sx' : G'.IsOptimalMax sx' := (G'.isOptimalMax_iff_switchSet_eq_empty sx').mpr hemp
  have hle : G.maxValue σy ≤ G.maxValue σx := by
    rw [← hsy'_val, ← hsx'_val]
    exact G'.maxValue_le_of_isOptimalMax hopt_sx' sy'
  exact hnotgt (lt_of_le_of_ne hle hne.symm)

/-- Equal-singleton tie lemma: if all singletons `x ∈ K` have the same value vector `v₀`, then
for every nonempty `E ⊆ K`, `v_{σ_E} = v₀`. -/
private theorem maxValue_subSuper_eq_of_singletons_eq {T : Finset V} {σ σ' : MaxStrategy G}
    (hST : G.switchSet σ ⊆ T) (hss : G.IsSuperSwitch σ T σ')
    {K : Finset V} (hKD : K ⊆ G.switchedSet σ σ' T) {v₀ : V → ℝ}
    (hsingle : ∀ x ∈ K, G.maxValue (G.subSuper T σ σ' {x}) = v₀) :
    ∀ E : Finset V, E ⊆ K → E.Nonempty → G.maxValue (G.subSuper T σ σ' E) = v₀ := by
  intro E
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | _ m ih =>
    intro hEK hEne
    by_cases hm1 : m ≤ 1
    · have hE1 : E.card = 1 := by
        have := Finset.card_pos.mpr hEne; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hE1
      exact hsingle x (hEK (Finset.mem_singleton_self x))
    · obtain ⟨x, hxE, y, hyE, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      have hED : E ⊆ G.switchedSet σ σ' T := hEK.trans hKD
      have hET : E ⊆ T := hED.trans (G.switchedSet_subset σ σ' T)
      have hEdiff : ∀ z ∈ E, ∀ (hz : G.kind z = .max), σ.choose z hz ≠ σ'.choose z hz :=
        fun z hz _ => (G.mem_switchedSet.mp (hED hz)).2.choose_spec
      let G' := G.binarySubgame T E σ σ' hEdiff
      let σx := G.subSuper T σ σ' {x}
      let σE := G.subSuper T σ σ' E
      obtain ⟨sx', _, hsx'_val⟩ := G.binarySubgame_lift hEdiff σx
        (fun z hz hzmax => by
          obtain ⟨hzT, hznotE⟩ := Finset.mem_sdiff.mp hz
          have hzx : z ≠ x := fun h => hznotE (h ▸ hxE)
          rw [G.subSuper_agreesOn T σ σ' {x} z hzT hzmax,
            G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzx]) hzmax])
        (fun z hz hzmax => by
          rw [G.subSuper_agreesOn T σ σ' {x} z (hET hz) hzmax]
          by_cases hzx : z = x
          · right; exact G.mixStrategy_choose_of_mem σ σ' (by simp [hzx]) hzmax
          · left; exact G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzx]) hzmax)
      obtain ⟨sE', _, hsE'_val⟩ := G.binarySubgame_lift hEdiff σE
        (fun z hz hzmax => by
          obtain ⟨hzT, hznotE⟩ := Finset.mem_sdiff.mp hz
          rw [G.subSuper_agreesOn T σ σ' E z hzT hzmax,
            G.mixStrategy_choose_of_not_mem σ σ' hznotE hzmax])
        (fun z hz hzmax => by
          right
          rw [G.subSuper_agreesOn T σ σ' E z (hET hz) hzmax,
            G.mixStrategy_choose_of_mem σ σ' hz hzmax])
      -- Step 1: sx' is optimal in G', so v_{σ_E} ≤ v₀.
      have hsx'_opt : G'.IsOptimalMax sx' := by
        rw [G'.isOptimalMax_iff_switchSet_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro z hzS
        obtain ⟨hmax', w, hw, hlt⟩ := G'.mem_switchSet.mp hzS
        rw [hsx'_val] at hlt
        have hz' := (G.fixVertices_kind_eq_max_iff (T \ E) σ z).mp hmax'
        by_cases hzE : z ∈ E
        · have hcond : z ∈ E ∧ G.kind z = .max := ⟨hzE, hz'.2⟩
          change w ∈ if h : z ∈ E ∧ G.kind z = .max then {σ.choose z h.2, σ'.choose z h.2}
            else (G.fixVertices (T \ E) σ).outNbrs z at hw
          rw [dite_eq_left hcond] at hw
          have hvx : G.maxValue σx = v₀ := hsingle x (hEK hxE)
          have hvy : G.maxValue (G.subSuper T σ σ' {y}) = v₀ := hsingle y (hEK hyE)
          have hvz : G.maxValue (G.subSuper T σ σ' {z}) = v₀ := hsingle z (hEK hzE)
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · by_cases hzx : z = x
            · subst hzx
              have hch : (G.subSuper T σ σ' {y}).choose z hz'.2 = σ.choose z hz'.2 := by
                rw [G.subSuper_agreesOn T σ σ' {y} z (hET hxE) hz'.2,
                  G.mixStrategy_choose_of_not_mem σ σ' (by simp [hxy]) hz'.2]
              have heq1 := G.maxValue_max (G.subSuper T σ σ' {y}) hz'.2
              rw [hch, hvy] at heq1
              rw [hvx, ← heq1] at hlt
              exact lt_irrefl _ hlt
            · have hch : σx.choose z hz'.2 = σ.choose z hz'.2 := by
                rw [G.subSuper_agreesOn T σ σ' {x} z (hET hzE) hz'.2,
                  G.mixStrategy_choose_of_not_mem σ σ' (by simp [hzx]) hz'.2]
              rw [← hch, ← G.maxValue_max σx hz'.2] at hlt
              exact lt_irrefl _ hlt
          · rw [Finset.mem_singleton.mp hw'] at hlt
            have hch : (G.subSuper T σ σ' {z}).choose z hz'.2 = σ'.choose z hz'.2 := by
              rw [G.subSuper_agreesOn T σ σ' {z} z (hET hzE) hz'.2,
                G.mixStrategy_choose_of_mem σ σ' (Finset.mem_singleton_self z) hz'.2]
            have heq1 := G.maxValue_max (G.subSuper T σ σ' {z}) hz'.2
            rw [hch, hvz] at heq1
            rw [hvx, ← heq1] at hlt
            exact lt_irrefl _ hlt
        · have hcond : ¬ (z ∈ E ∧ G.kind z = .max) := fun h => hzE h.1
          change w ∈ if h : z ∈ E ∧ G.kind z = .max then {σ.choose z h.2, σ'.choose z h.2}
            else (G.fixVertices (T \ E) σ).outNbrs z at hw
          rw [dite_eq_right hcond, G.fixVertices_outNbrs_of_max (T \ E) σ hmax'] at hw
          have hzS_G : z ∈ G.switchSet σx := G.mem_switchSet.mpr ⟨hz'.2, w, hw, hlt⟩
          exact hz'.1 (Finset.mem_sdiff.mpr ⟨G.subSuper_switchSet_subset T σ σ' {x} hzS_G, hzE⟩)
      have hle_upper : G.maxValue σE ≤ v₀ := by
        rw [← hsingle x (hEK hxE), ← hsx'_val, ← hsE'_val]
        exact G'.maxValue_le_of_isOptimalMax hsx'_opt sE'
      -- Step 2: v₀ ≤ v_{σ_E} via subSuper_backSwitch_bound and IH.
      obtain ⟨hE'_ssub, hE'_le⟩ := G.subSuper_backSwitch_bound hST hss hED hEne
      let E' := E.filter fun z =>
        ∃ (hz : G.kind z = .max),
          G.maxValue (G.subSuper T σ σ' E) z <
            G.maxValue (G.subSuper T σ σ' E) (σ.choose z hz)
      have hle_lower : v₀ ≤ G.maxValue σE := by
        by_cases hE'ne : E'.Nonempty
        · have hcard_lt : E'.card < m := hcard ▸ Finset.card_lt_card hE'_ssub
          have hE'_val : G.maxValue (G.subSuper T σ σ' E') = v₀ :=
            ih E'.card hcard_lt E' rfl (hE'_ssub.1.trans hEK) hE'ne
          exact hE'_val ▸ hE'_le
        · rw [Finset.not_nonempty_iff_eq_empty] at hE'ne
          have hsE'_opt : G'.IsOptimalMax sE' := by
            rw [G'.isOptimalMax_iff_switchSet_eq_empty, Finset.eq_empty_iff_forall_notMem]
            intro z hzS
            obtain ⟨hmax', w, hw, hlt⟩ := G'.mem_switchSet.mp hzS
            rw [hsE'_val] at hlt
            have hz' := (G.fixVertices_kind_eq_max_iff (T \ E) σ z).mp hmax'
            by_cases hzE : z ∈ E
            · have hcond : z ∈ E ∧ G.kind z = .max := ⟨hzE, hz'.2⟩
              change w ∈ if h : z ∈ E ∧ G.kind z = .max then {σ.choose z h.2, σ'.choose z h.2}
                else (G.fixVertices (T \ E) σ).outNbrs z at hw
              rw [dite_eq_left hcond] at hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · have hzE' : z ∈ E' := Finset.mem_filter.mpr ⟨hzE, hz'.2, hlt⟩
                rw [hE'ne] at hzE'
                exact Finset.notMem_empty z hzE'
              · rw [Finset.mem_singleton.mp hw'] at hlt
                have hch : σE.choose z hz'.2 = σ'.choose z hz'.2 := by
                  rw [G.subSuper_agreesOn T σ σ' E z (hET hzE) hz'.2,
                    G.mixStrategy_choose_of_mem σ σ' hzE hz'.2]
                rw [← hch, ← G.maxValue_max σE hz'.2] at hlt
                exact lt_irrefl _ hlt
            · have hcond : ¬ (z ∈ E ∧ G.kind z = .max) := fun h => hzE h.1
              change w ∈ if h : z ∈ E ∧ G.kind z = .max then {σ.choose z h.2, σ'.choose z h.2}
                else (G.fixVertices (T \ E) σ).outNbrs z at hw
              rw [dite_eq_right hcond, G.fixVertices_outNbrs_of_max (T \ E) σ hmax'] at hw
              have hzS_G : z ∈ G.switchSet σE := G.mem_switchSet.mpr ⟨hz'.2, w, hw, hlt⟩
              exact hz'.1 (Finset.mem_sdiff.mpr ⟨G.subSuper_switchSet_subset T σ σ' E hzS_G, hzE⟩)
          rw [← hsingle x (hEK hxE), ← hsx'_val, ← hsE'_val]
          exact G'.maxValue_le_of_isOptimalMax hsE'_opt sx'
      exact le_antisymm hle_upper hle_lower

private theorem nat_le_two_pow_sub_one (k : ℕ) : k ≤ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Strong form of the repaired Theorem `thm:tripathi_super_switch` producing at least
`|D_{σ,σ'}| - 1` distinct nonempty proper subsets `E ⊂ D_{σ,σ'}` whose corresponding
`(σ, T)`-super-switches satisfy `v_σ < v_{σ_E} ≤ v_{σ'}`. -/
theorem exists_superSwitch_subsets_of_switchSet_subset {T : Finset V} {σ σ' : MaxStrategy G}
    (hST : G.switchSet σ ⊆ T) (hss : G.IsSuperSwitch σ T σ') :
    ∃ ℱ : Finset (Finset V),
      (G.switchedSet σ σ' T).card - 1 ≤ ℱ.card ∧
      ∀ E ∈ ℱ, E.Nonempty ∧ E ⊂ G.switchedSet σ σ' T ∧
        ∃ σ'' : MaxStrategy G,
          G.IsSuperSwitch σ T σ'' ∧
          G.switchedSet σ σ'' T = E ∧
          G.AgreesOn T σ'' (G.mixStrategy σ σ' E) ∧
          G.maxValue σ < G.maxValue σ'' ∧
          G.maxValue σ'' ≤ G.maxValue σ' := by
  generalize hn : (G.switchedSet σ σ' T).card = n
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hn1 : n ≤ 1
    · refine ⟨∅, by omega, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hDne : (G.switchedSet σ σ' T).Nonempty := Finset.card_pos.mp (by omega)
      let D := G.switchedSet σ σ' T
      have hDn : D.card = n := hn
      let score : V → ℝ := fun x => ∑ w : V, G.maxValue (G.subSuper T σ σ' {x}) w
      obtain ⟨x₀, hx₀D, hx₀min⟩ := Finset.exists_mem_eq_inf' hDne score
      let v₀ := G.maxValue (G.subSuper T σ σ' {x₀})
      let K : Finset V := D.filter fun x => G.maxValue (G.subSuper T σ σ' {x}) = v₀
      have hx₀K : x₀ ∈ K := Finset.mem_filter.mpr ⟨hx₀D, rfl⟩
      have hKD : K ⊆ D := Finset.filter_subset _ _
      have hKne : K.Nonempty := ⟨x₀, hx₀K⟩
      have hK_eq : ∀ E : Finset V, E ⊆ K → E.Nonempty → G.maxValue (G.subSuper T σ σ' E) = v₀ :=
        G.maxValue_subSuper_eq_of_singletons_eq hST hss hKD
          (fun x hxK => (Finset.mem_filter.mp hxK).2)
      have hpack : ∀ E : Finset V, E.Nonempty → E ⊂ D →
          G.maxValue (G.subSuper T σ σ' E) ≤ G.maxValue σ' →
          E.Nonempty ∧ E ⊂ D ∧
            ∃ σ'' : MaxStrategy G, G.IsSuperSwitch σ T σ'' ∧ G.switchedSet σ σ'' T = E ∧
              G.AgreesOn T σ'' (G.mixStrategy σ σ' E) ∧
              G.maxValue σ < G.maxValue σ'' ∧ G.maxValue σ'' ≤ G.maxValue σ' := by
        intro E hEne hEss hEle
        refine ⟨hEne, hEss, G.subSuper T σ σ' E, G.subSuper_isSuperSwitch hss hEss.1 hEne, ?_,
          G.subSuper_agreesOn T σ σ' E,
          G.maxValue_lt_of_isSuperSwitch (G.subSuper_isSuperSwitch hss hEss.1 hEne), hEle⟩
        ext z
        rw [G.mem_switchedSet]
        constructor
        · rintro ⟨hzT, hz, hne⟩
          rw [G.subSuper_agreesOn T σ σ' E z hzT hz] at hne
          by_contra hzE
          exact hne (G.mixStrategy_choose_of_not_mem σ σ' hzE hz).symm
        · intro hzE
          obtain ⟨hzT, hz, hne⟩ := G.mem_switchedSet.mp (hEss.1 hzE)
          refine ⟨hzT, hz, ?_⟩
          rw [G.subSuper_agreesOn T σ σ' E z hzT hz, G.mixStrategy_choose_of_mem σ σ' hzE hz]
          exact hne
      by_cases hKall : K = D
      · have hvD : G.maxValue σ' = v₀ := by
          have h1 : G.maxValue σ' = G.maxValue (G.subSuper T σ σ' D) := by
            refine G.maxValue_subSuper_eq_of_opt ?_ (G.isSuperSwitch_iff.mp hss).2.2
            intro z hzT hz
            by_cases hzD : z ∈ D
            · rw [G.mixStrategy_choose_of_mem σ σ' hzD hz]
            · rw [G.mixStrategy_choose_of_not_mem σ σ' hzD hz]
              by_contra hne
              exact hzD (G.mem_switchedSet.mpr ⟨hzT, hz, Ne.symm hne⟩)
          rw [h1, ← hKall, hK_eq K Finset.Subset.rfl hKne]
        let ℱ : Finset (Finset V) := (D.powerset.erase ∅).erase D
        have hcardℱ : n - 1 ≤ ℱ.card := by
          have hmem1 : ∅ ∈ D.powerset := Finset.empty_mem_powerset D
          have hmem2 : D ∈ D.powerset.erase ∅ :=
            Finset.mem_erase.mpr ⟨hDne.ne_empty, Finset.mem_powerset_self D⟩
          have h1 : ℱ.card = 2 ^ D.card - 2 := by
            rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
              Finset.card_powerset]
            omega
          have h2 : n ≤ 2 ^ n - 1 := nat_le_two_pow_sub_one n
          have h3 : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
          rw [h1, hDn]
          omega
        refine ⟨ℱ, hcardℱ, fun E hE => ?_⟩
        have hEne : E.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hE).2).1
        have hEsub : E ⊆ D :=
          Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hE).2).2
        have hEneD : E ≠ D := (Finset.mem_erase.mp hE).1
        have hEval : G.maxValue (G.subSuper T σ σ' E) ≤ G.maxValue σ' := by
          rw [hvD, hK_eq E (hKall.symm ▸ hEsub) hEne]
        exact hpack E hEne (Finset.ssubset_iff_subset_ne.mpr ⟨hEsub, hEneD⟩) hEval
      · let σK := G.subSuper T σ σ' K
        have hσK_val : G.maxValue σK = v₀ := hK_eq K Finset.Subset.rfl hKne
        have hKss : K ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hKD, hKall⟩
        have hRem_ne : (D \ K).Nonempty := Finset.sdiff_nonempty.mpr fun h => hKall
          (Finset.Subset.antisymm hKD h)
        have hsw_K : G.switchedSet σK σ' T = D \ K := by
          ext z
          rw [Finset.mem_sdiff, G.mem_switchedSet, G.mem_switchedSet]
          constructor
          · rintro ⟨hzT, hz, hne⟩
            rw [G.subSuper_agreesOn T σ σ' K z hzT hz] at hne
            have hznotK : z ∉ K := fun hzK => hne (G.mixStrategy_choose_of_mem σ σ' hzK hz)
            rw [G.mixStrategy_choose_of_not_mem σ σ' hznotK hz] at hne
            exact ⟨⟨hzT, hz, hne⟩, hznotK⟩
          · rintro ⟨⟨hzT, hz, hne⟩, hznotK⟩
            refine ⟨hzT, hz, ?_⟩
            rw [G.subSuper_agreesOn T σ σ' K z hzT hz,
              G.mixStrategy_choose_of_not_mem σ σ' hznotK hz]
            exact hne
        have hss_K : G.IsSuperSwitch σK T σ' := by
          rw [G.isSuperSwitch_iff]
          refine ⟨by rw [hsw_K]; exact hRem_ne, ?_, (G.isSuperSwitch_iff.mp hss).2.2⟩
          intro y hyRem hy
          rw [hsw_K] at hyRem
          obtain ⟨hyD, hynotK⟩ := Finset.mem_sdiff.mp hyRem
          have hyne : G.maxValue (G.subSuper T σ σ' {x₀}) ≠ G.maxValue (G.subSuper T σ σ' {y}) :=
            fun heq => hynotK (Finset.mem_filter.mpr ⟨hyD, heq.symm⟩)
          have hxy : x₀ ≠ y := fun h => hynotK (h ▸ hx₀K)
          have hnotgt : ¬ (G.maxValue (G.subSuper T σ σ' {y}) <
              G.maxValue (G.subSuper T σ σ' {x₀})) := by
            intro hlt
            obtain ⟨hle, w, hw⟩ := Pi.lt_def.mp hlt
            have hsc_lt : score y < score x₀ :=
              Finset.sum_lt_sum (fun u _ => hle u) ⟨w, Finset.mem_univ w, hw⟩
            have hsc_le : score x₀ ≤ score y := by
              rw [← hx₀min]
              exact Finset.inf'_le score hyD
            linarith
          have himp_x₀ := G.improvement_of_singleton_not_gt hST hss hx₀D hyD hxy hnotgt hyne hy
          rw [G.mem_improvementSet] at himp_x₀ ⊢
          refine ⟨himp_x₀.1, ?_⟩
          rw [hσK_val]
          exact himp_x₀.2
        have hlt_K : G.maxValue σK < G.maxValue σ' := G.maxValue_lt_of_isSuperSwitch hss_K
        have hcard_rem : (G.switchedSet σK σ' T).card < n := by
          rw [hsw_K, Finset.card_sdiff_of_subset hKD, hDn]
          have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
          have hKle : K.card ≤ n := hDn ▸ Finset.card_le_card hKD
          omega
        obtain ⟨ℱ_rem, hcard_rem_ge, hℱ_rem⟩ :=
          ih (G.switchedSet σK σ' T).card hcard_rem (G.subSuper_switchSet_subset T σ σ' K) hss_K rfl
        let ℱ_K : Finset (Finset V) := K.powerset.erase ∅
        let ℱ_up : Finset (Finset V) := ℱ_rem.image (fun F => K ∪ F)
        let ℱ : Finset (Finset V) := ℱ_K ∪ ℱ_up
        have hdisj : Disjoint ℱ_K ℱ_up := by
          rw [Finset.disjoint_left]
          intro E hE1 hE2
          have hEK : E ⊆ K := Finset.mem_powerset.mp (Finset.mem_erase.mp hE1).2
          rcases Finset.mem_image.mp hE2 with ⟨F, hF, rfl⟩
          obtain ⟨hFne, hFss, _⟩ := hℱ_rem F hF
          obtain ⟨y, hyF⟩ := hFne
          have hyRem : y ∈ D \ K := hsw_K ▸ hFss.1 hyF
          exact (Finset.mem_sdiff.mp hyRem).2 (hEK (Finset.mem_union_right K hyF))
        have hinj : Set.InjOn (fun F : Finset V => K ∪ F) (ℱ_rem : Set (Finset V)) := by
          intro F₁ hF₁ F₂ hF₂ heq
          dsimp only at heq
          have hdis1 : Disjoint K F₁ := Finset.disjoint_left.mpr fun z hzK hzF =>
            (Finset.mem_sdiff.mp (hsw_K ▸ (hℱ_rem F₁ hF₁).2.1.1 hzF)).2 hzK
          have hdis2 : Disjoint K F₂ := Finset.disjoint_left.mpr fun z hzK hzF =>
            (Finset.mem_sdiff.mp (hsw_K ▸ (hℱ_rem F₂ hF₂).2.1.1 hzF)).2 hzK
          have h1 : (K ∪ F₁) \ K = F₁ := Finset.union_sdiff_cancel_left hdis1
          have h2 : (K ∪ F₂) \ K = F₂ := Finset.union_sdiff_cancel_left hdis2
          rw [← h1, ← h2, heq]
        have hcardℱ : n - 1 ≤ ℱ.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
          have h1 : K.card ≤ ℱ_K.card := by
            rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset K), Finset.card_powerset]
            exact nat_le_two_pow_sub_one K.card
          have h2 : (D \ K).card - 1 ≤ ℱ_rem.card := hsw_K ▸ hcard_rem_ge
          have h3 : (D \ K).card = n - K.card := by
            rw [Finset.card_sdiff_of_subset hKD, hDn]
          have h4 : K.card < n := hDn ▸ Finset.card_lt_card hKss
          omega
        refine ⟨ℱ, hcardℱ, fun E hE => ?_⟩
        rcases Finset.mem_union.mp hE with hEK_mem | hEup
        · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hEK_mem).1
          have hEK : E ⊆ K := Finset.mem_powerset.mp (Finset.mem_erase.mp hEK_mem).2
          have hEss : E ⊂ D := lt_of_le_of_lt hEK hKss
          have hEle : G.maxValue (G.subSuper T σ σ' E) ≤ G.maxValue σ' := by
            rw [hK_eq E hEK hEne, ← hσK_val]
            exact le_of_lt hlt_K
          exact hpack E hEne hEss hEle
        · rcases Finset.mem_image.mp hEup with ⟨F, hF, rfl⟩
          obtain ⟨hFne, hFss, σ'', hss'', _, hagree'', _, hle''⟩ := hℱ_rem F hF
          have hFsub : F ⊆ D \ K := hsw_K ▸ hFss.1
          have hEss : K ∪ F ⊂ D := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset hKD (hFsub.trans Finset.sdiff_subset), ?_⟩
            intro heq
            have hdis : Disjoint K F := Finset.disjoint_left.mpr fun z hzK hzF =>
              (Finset.mem_sdiff.mp (hFsub hzF)).2 hzK
            have hF_eq : F = D \ K := by
              rw [← Finset.union_sdiff_cancel_left hdis, heq]
            exact hFss.2 (by rw [hsw_K, hF_eq])
          have hagree_mix : G.AgreesOn T σ'' (G.mixStrategy σ σ' (K ∪ F)) := by
            intro z hzT hz
            rw [hagree'' z hzT hz]
            by_cases hzF : z ∈ F
            · rw [G.mixStrategy_choose_of_mem σK σ' hzF hz,
                G.mixStrategy_choose_of_mem σ σ' (Finset.mem_union_right K hzF) hz]
            · rw [G.mixStrategy_choose_of_not_mem σK σ' hzF hz,
                G.subSuper_agreesOn T σ σ' K z hzT hz]
              by_cases hzK : z ∈ K
              · rw [G.mixStrategy_choose_of_mem σ σ' hzK hz,
                  G.mixStrategy_choose_of_mem σ σ' (Finset.mem_union_left F hzK) hz]
              · have hzKF : z ∉ K ∪ F := fun h =>
                  (Finset.mem_union.mp h).elim hzK hzF
                rw [G.mixStrategy_choose_of_not_mem σ σ' hzK hz,
                  G.mixStrategy_choose_of_not_mem σ σ' hzKF hz]
          have hsub_eq : G.maxValue (G.subSuper T σ σ' (K ∪ F)) = G.maxValue σ'' :=
            (G.maxValue_subSuper_eq_of_opt hagree_mix (G.isSuperSwitch_iff.mp hss'').2.2).symm
          exact hpack (K ∪ F) (hKne.mono Finset.subset_union_left) hEss (hsub_eq ▸ hle'')

/-- **Theorem `thm:tripathi_super_switch` (`main.tex:563-565`, sharp repaired version)**:
Assuming `S_σ ⊆ T`, for any `(σ, T)`-super-switch `σ'`, there exist at least `|D_{σ,σ'}| - 1`
distinct `(σ, T)`-super-switches `σ'' ≠ σ'` (in fact disagreeing with `σ'` on `T`) such that
`v_σ < v_{σ''} ≤ v_{σ'}`. -/
theorem exists_superSwitches_of_switchSet_subset {T : Finset V} {σ σ' : MaxStrategy G}
    (hST : G.switchSet σ ⊆ T) (hss : G.IsSuperSwitch σ T σ') :
    ∃ 𝒮 : Finset (MaxStrategy G),
      (G.switchedSet σ σ' T).card - 1 ≤ 𝒮.card ∧
      ∀ σ'' ∈ 𝒮,
        G.IsSuperSwitch σ T σ'' ∧ ¬ G.AgreesOn T σ'' σ' ∧ σ'' ≠ σ' ∧
          G.maxValue σ < G.maxValue σ'' ∧ G.maxValue σ'' ≤ G.maxValue σ' := by
  obtain ⟨ℱ, hcard, hℱ⟩ := G.exists_superSwitch_subsets_of_switchSet_subset hST hss
  let pick : Finset V → MaxStrategy G := fun E =>
    if h : E ∈ ℱ then (hℱ E h).2.2.choose else σ'
  let 𝒮 : Finset (MaxStrategy G) := ℱ.image pick
  have hinj : Set.InjOn pick (ℱ : Set (Finset V)) := by
    intro E₁ hE₁ E₂ hE₂ heq
    have hE₁' : E₁ ∈ ℱ := Finset.mem_coe.mp hE₁
    have hE₂' : E₂ ∈ ℱ := Finset.mem_coe.mp hE₂
    have hsw₁ : G.switchedSet σ (pick E₁) T = E₁ := by
      dsimp only [pick]
      rw [dite_eq_left hE₁']
      exact (hℱ E₁ hE₁').2.2.choose_spec.2.1
    have hsw₂ : G.switchedSet σ (pick E₂) T = E₂ := by
      dsimp only [pick]
      rw [dite_eq_left hE₂']
      exact (hℱ E₂ hE₂').2.2.choose_spec.2.1
    rw [← hsw₁, ← hsw₂, heq]
  refine ⟨𝒮, by rwa [Finset.card_image_of_injOn hinj], ?_⟩
  intro σ'' hσ''
  rcases Finset.mem_image.mp hσ'' with ⟨E, hE, rfl⟩
  dsimp only [pick]
  rw [dite_eq_left hE]
  obtain ⟨hEne, hEss, hex⟩ := hℱ E hE
  set s := hex.choose
  obtain ⟨hss_s, hsw_s, _, hlt_s, hle_s⟩ := hex.choose_spec
  have hdis : ¬ G.AgreesOn T s σ' := by
    intro hagree
    have hsw_eq : G.switchedSet σ s T = G.switchedSet σ σ' T := by
      ext x
      simp only [G.mem_switchedSet]
      constructor
      · rintro ⟨hxT, hx, hne⟩; exact ⟨hxT, hx, hagree x hxT hx ▸ hne⟩
      · rintro ⟨hxT, hx, hne⟩; exact ⟨hxT, hx, (hagree x hxT hx).symm ▸ hne⟩
    rw [hsw_s] at hsw_eq
    exact hEss.2 hsw_eq.symm.subset
  have hne : s ≠ σ' := fun heq => hdis (by rw [heq]; exact fun _ _ _ => rfl)
  exact ⟨hss_s, hdis, hne, hlt_s, hle_s⟩

/-- **Specialization to `T = V_MAX` (`main.tex:579`, Tripathi–Valkanova–Kumar 2011)**:
Since `S_σ ⊆ V_MAX` always holds, for any `σ`-switch `σ'` there are at least
`|{x ∈ V_MAX | σ(x) ≠ σ'(x)}| - 1` `σ`-switches `σ'' ≠ σ'` with `v_σ < v_{σ''} ≤ v_{σ'}`. -/
theorem tripathi_valkanova_kumar_switches {σ σ' : MaxStrategy G} (hsw : G.IsSwitch σ σ') :
    ∃ 𝒮 : Finset (MaxStrategy G),
      (G.switchedSet σ σ' G.maxVertices).card - 1 ≤ 𝒮.card ∧
      ∀ σ'' ∈ 𝒮, G.IsSwitch σ σ'' ∧ σ'' ≠ σ' ∧
        G.maxValue σ < G.maxValue σ'' ∧ G.maxValue σ'' ≤ G.maxValue σ' := by
  have hss : G.IsSuperSwitch σ G.maxVertices σ' := by
    refine ⟨σ', hsw, fun x hx hnot => absurd (G.mem_maxVertices.mpr hx) hnot,
      fun _ _ _ => rfl, ?_⟩
    exact (G.isOptimalMax_fixVertices_iff (fun _ _ _ => rfl)).mpr
      (G.switchSet_subset_maxVertices σ')
  obtain ⟨𝒮, hcard, h𝒮⟩ :=
    G.exists_superSwitches_of_switchSet_subset (G.switchSet_subset_maxVertices σ) hss
  refine ⟨𝒮, hcard, fun σ'' hσ'' => ?_⟩
  obtain ⟨hss'', _, hne, hlt, hle⟩ := h𝒮 σ'' hσ''
  rcases hss'' with ⟨σ_mid, hsw_mid, _, hagree, _⟩
  have hEq : σ'' = σ_mid := by
    ext x hx
    exact hagree x (G.mem_maxVertices.mpr hx) hx
  exact ⟨hEq ▸ hsw_mid, hne, hlt, hle⟩

end SuperSwitch

end SSG

end Papers.arxiv_2110_01030
