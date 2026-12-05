module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.QAOA1

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-!
# Factorization and Multi-Vertex Crossover Engine for QAOA$_2$ (`arXiv:2101.05513`)

This module builds the general operator-factorization and crossover-elimination tools used in
Appendix B (`\label{sec:proofqaoa2formula}`) of `arXiv:2101.05513`:

* **Master Factorization Lemma** (`trace_initialState_noncommProd_add_zero`): factors
  $\mathrm{Tr}[\rho_0 (\prod_{w \in W} (A_w + B_w Z)) Q] =
  (\prod_{w \in W} \mathrm{Tr}[\rho_0 A_w]) \mathrm{Tr}[\rho_0 Q]$ when
  $\mathrm{Tr}[\rho_0 B_w] = 0$ and each $A_w, B_w$ acts on `{w}` disjoint from the support of
  `Z` and `Q`.
* **Multi-vertex crossover elimination** (`trace_initialState_crossover_biUnion`): simultaneously
  eliminates outer crossover star edges around a neighborhood `U`, applying iterated dephasing
  locally to each factor.
* **Anticommutation and conjugation helpers** (`zzExpProd_conj_of_anticommute`,
  `mul_zzExpProd_of_anticommute`, `zzExpProd_star_eq_noncommProd`, `xExpProd_conj_noncommProd`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section FactorizationAndCrossover

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma actsOn_noncommProd_const {ι : Type*} {S : Finset V} (s : Finset ι)
    {F : ι → Matrix (V → Bool) (V → Bool) ℂ}
    (hF : ∀ i ∈ s, ActsOn S (F i))
    (hcomm : (s : Set ι).Pairwise (fun i j ↦ Commute (F i) (F j))) :
    ActsOn S (s.noncommProd F hcomm) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact actsOn_one.mono (Finset.empty_subset _)
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a F hcomm hat]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
        (hcomm.mono (Finset.subset_insert a t)))

private lemma commute_noncommProd_right {ι : Type*} (s : Finset ι)
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    {F : ι → Matrix (V → Bool) (V → Bool) ℂ}
    (hM : ∀ i ∈ s, Commute M (F i))
    (hcomm : (s : Set ι).Pairwise (fun i j ↦ Commute (F i) (F j))) :
    Commute M (s.noncommProd F hcomm) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact Commute.one_right M
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a F hcomm hat]
    exact (hM a (Finset.mem_insert_self a t)).mul_right
      (ih (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
        (hcomm.mono (Finset.subset_insert a t)))

/-- **Master Factorization Lemma**: if `Z` and `Q` act on `S₀` disjoint from `W`, each `A w` and
`B w` acts on `{w}`, the factors `A w + B w * Z` pairwise commute, and `Tr(ρ₀ B w) = 0` for all
`w ∈ W`, then
$$\mathrm{Tr}\!\left[\rho_0 \left(\prod_{w \in W} (A_w + B_w Z)\right) Q\right] =
\left(\prod_{w \in W} \mathrm{Tr}[\rho_0 A_w]\right) \mathrm{Tr}[\rho_0 Q].$$ -/
theorem trace_initialState_noncommProd_add_zero {S₀ W : Finset V}
    {Z Q : Matrix (V → Bool) (V → Bool) ℂ}
    {A B : V → Matrix (V → Bool) (V → Bool) ℂ}
    (hdisj : Disjoint S₀ W) (hZ : ActsOn S₀ Z) (hQ : ActsOn S₀ Q)
    (hA : ∀ w ∈ W, ActsOn ({w} : Finset V) (A w))
    (hB : ∀ w ∈ W, ActsOn ({w} : Finset V) (B w))
    (hB0 : ∀ w ∈ W, (initialState V * B w).trace = 0)
    (hcomm : (W : Set V).Pairwise (fun w₁ w₂ ↦ Commute (A w₁ + B w₁ * Z) (A w₂ + B w₂ * Z))) :
    (initialState V * (W.noncommProd (fun w ↦ A w + B w * Z) hcomm * Q)).trace =
      (∏ w ∈ W, (initialState V * A w).trace) * (initialState V * Q).trace := by
  induction W using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.prod_empty, one_mul, one_mul]
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a _ hcomm hat, Finset.prod_insert hat]
    have hdisj' : Disjoint S₀ t := hdisj.mono_right (Finset.subset_insert a t)
    have ha_not_S₀ : a ∉ S₀ :=
      Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a t)
    have hA_a : ActsOn ({a} : Finset V) (A a) := hA a (Finset.mem_insert_self a t)
    have hB_a : ActsOn ({a} : Finset V) (B a) := hB a (Finset.mem_insert_self a t)
    have hB0_a : (initialState V * B a).trace = 0 := hB0 a (Finset.mem_insert_self a t)
    have hA' : ∀ w ∈ t, ActsOn ({w} : Finset V) (A w) :=
      fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
    have hB' : ∀ w ∈ t, ActsOn ({w} : Finset V) (B w) :=
      fun w hw ↦ hB w (Finset.mem_insert_of_mem hw)
    have hB0' : ∀ w ∈ t, (initialState V * B w).trace = 0 :=
      fun w hw ↦ hB0 w (Finset.mem_insert_of_mem hw)
    have hcomm' : (t : Set V).Pairwise
        (fun w₁ w₂ ↦ Commute (A w₁ + B w₁ * Z) (A w₂ + B w₂ * Z)) :=
      hcomm.mono (Finset.subset_insert a t)
    let R : Matrix (V → Bool) (V → Bool) ℂ :=
      t.noncommProd (fun w ↦ A w + B w * Z) hcomm' * Q
    have hR : ActsOn (S₀ ∪ t) R := by
      have hprod : ActsOn (S₀ ∪ t) (t.noncommProd (fun w ↦ A w + B w * Z) hcomm') :=
        actsOn_noncommProd_const t (fun w hw ↦ by
          have hw_sub : ({w} : Finset V) ⊆ S₀ ∪ t :=
            Finset.singleton_subset_iff.mpr (Finset.mem_union_right S₀ hw)
          exact ((hA' w hw).mono hw_sub).add
            (((hB' w hw).mono hw_sub).mul (hZ.mono Finset.subset_union_left))) hcomm'
      exact hprod.mul (hQ.mono Finset.subset_union_left)
    have hZR : ActsOn (S₀ ∪ t) (Z * R) :=
      (hZ.mono Finset.subset_union_left).mul hR
    have hdisj_a : Disjoint ({a} : Finset V) (S₀ ∪ t) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]
      exact not_or.mpr ⟨ha_not_S₀, hat⟩
    calc
      (initialState V * ((A a + B a * Z) * t.noncommProd (fun w ↦ A w + B w * Z) hcomm' * Q)).trace
          = (initialState V * (A a * R + B a * (Z * R))).trace := by
              simp only [R, add_mul, Matrix.mul_assoc]
      _ = (initialState V * (A a * R)).trace + (initialState V * (B a * (Z * R))).trace := by
            rw [mul_add, trace_add]
      _ = (initialState V * A a).trace * (initialState V * R).trace +
            (initialState V * B a).trace * (initialState V * (Z * R)).trace := by
            rw [hA_a.trace_initialState_mul_of_disjoint hdisj_a hR,
              hB_a.trace_initialState_mul_of_disjoint hdisj_a hZR]
      _ = (initialState V * A a).trace * (initialState V * R).trace := by
            rw [hB0_a, zero_mul, add_zero]
      _ = (initialState V * A a).trace *
            ((∏ w ∈ t, (initialState V * A w).trace) * (initialState V * Q).trace) := by
            rw [ih hdisj' hA' hB' hB0' hcomm']
      _ = ((initialState V * A a).trace * ∏ w ∈ t, (initialState V * A w).trace) *
            (initialState V * Q).trace := by ring

/-- `ActsOn S` is preserved by iterated dephasing `(dephaseOp j γ)^[d]` when `j ∈ S`. -/
theorem actsOn_dephaseOp_iterate {S : Finset V} {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : ActsOn S M) (hj : j ∈ S) (γ : ℝ) (d : ℕ) :
    ActsOn S ((dephaseOp j γ)^[d] M) := by
  induction d with
  | zero => exact hS
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dephaseOp hj γ

/-- Commutation with `sigmaZ k` is preserved by `dephaseOp j γ`. -/
theorem commute_sigmaZ_dephaseOp {j k : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : Commute (sigmaZ k) M) (γ : ℝ) :
    Commute (sigmaZ k) (dephaseOp j γ M) := by
  rw [dephaseOp_eq]
  have h1 : Commute (sigmaZ k) (((Real.cos (γ / 2) : ℂ) ^ 2) • M) := hM.smul_right _
  have hZ : Commute (sigmaZ k) (sigmaZ j) := sigmaZ_comm k j
  have h2 : Commute (sigmaZ k) (((Real.sin (γ / 2) : ℂ) ^ 2) • (sigmaZ j * M * sigmaZ j)) :=
    ((hZ.mul_right hM).mul_right hZ).smul_right _
  exact h1.add_right h2

/-- Commutation with `sigmaZ k` is preserved by iterated dephasing `(dephaseOp j γ)^[d]`. -/
theorem commute_sigmaZ_dephaseOp_iterate {j k : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : Commute (sigmaZ k) M) (γ : ℝ) (d : ℕ) :
    Commute (sigmaZ k) ((dephaseOp j γ)^[d] M) := by
  induction d with
  | zero => exact hM
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact commute_sigmaZ_dephaseOp ih γ

private lemma zzExpProd_biUnion_insert {a : V} {t : Finset V} (hat : a ∉ t)
    {Y : V → Finset V}
    (hw_not_Ya : ∀ w ∈ t, w ∉ Y a) (θ : ℝ) :
    zzExpProd ((insert a t).biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))) θ =
      zzExpProd ((Y a).image (fun y ↦ s(a, y))) θ *
        zzExpProd (t.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))) θ := by
  rw [Finset.biUnion_insert, zzExpProd_union]
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he1 with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_biUnion.mp he2 with ⟨w, hw, hew⟩
  rcases Finset.mem_image.mp hew with ⟨y₂, _, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hwa, _⟩ | ⟨hwy₁, _⟩
  · exact hat (hwa ▸ hw)
  · exact hw_not_Ya w hw (hwy₁ ▸ hy₁)

/-- `ActsOn` for a `biUnion` of star $ZZ$-exponentials. -/
theorem actsOn_zzExpProd_biUnion {S_base U : Finset V} {Y : V → Finset V}
    (hU : U ⊆ S_base) (hdisj_base : ∀ w ∈ U, Disjoint S_base (Y w)) (θ : ℝ) :
    ActsOn (S_base ∪ U.biUnion Y)
      (zzExpProd (U.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))) θ) := by
  induction U using Finset.induction with
  | empty =>
    rw [Finset.biUnion_empty, Finset.biUnion_empty, zzExpProd_empty]
    exact actsOn_one.mono (Finset.empty_subset _)
  | insert a t hat ih =>
    have haS : a ∈ S_base := hU (Finset.mem_insert_self a t)
    have htS : t ⊆ S_base := Finset.Subset.trans (Finset.subset_insert a t) hU
    have hda : Disjoint S_base (Y a) := hdisj_base a (Finset.mem_insert_self a t)
    have hdt : ∀ w ∈ t, Disjoint S_base (Y w) :=
      fun w hw ↦ hdisj_base w (Finset.mem_insert_of_mem hw)
    have hsub1 : S_base ∪ Y a ⊆ S_base ∪ (insert a t).biUnion Y := by
      rw [Finset.biUnion_insert]
      exact Finset.union_subset_union_right Finset.subset_union_left
    have hsub2 : S_base ∪ t.biUnion Y ⊆ S_base ∪ (insert a t).biUnion Y := by
      rw [Finset.biUnion_insert]
      exact Finset.union_subset_union_right Finset.subset_union_right
    let Ea := (Y a).image (fun y ↦ s(a, y))
    let Et := t.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))
    have hsplit : (insert a t).biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y))) =
        (Ea \ Et) ∪ Et := by
      rw [Finset.biUnion_insert, Finset.sdiff_union_self_eq_union]
    rw [hsplit, zzExpProd_union Finset.sdiff_disjoint]
    have hact_sdiff : ∀ (s : Finset (Sym2 V)), s ⊆ Ea → ActsOn (S_base ∪ Y a) (zzExpProd s θ) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        rw [zzExpProd_empty]
        exact actsOn_one.mono (Finset.empty_subset _)
      | insert e s' hes ihs =>
        intro hs
        rw [zzExpProd_insert hes]
        have he_mem : e ∈ Ea := hs (Finset.mem_insert_self e s')
        rcases Finset.mem_image.mp he_mem with ⟨y, hy, rfl⟩
        rw [zzOpSym2_mk]
        have hpair : ({a, y} : Finset V) ⊆ S_base ∪ Y a := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ haS
          · exact Finset.mem_union_right _ hy
        exact ((actsOn_exp_neg_I_zzOp a y θ).mono hpair).mul
          (ihs (Finset.Subset.trans (Finset.subset_insert s(a, y) s') hs))
    exact ((hact_sdiff (Ea \ Et) Finset.sdiff_subset).mono hsub1).mul ((ih htS hdt).mono hsub2)

/-- **Multi-vertex crossover elimination**: simultaneously eliminates outer crossover star edges
`U.biUnion (fun w ↦ (Y w).image (s(w, ·)))` inside `Tr(ρ₀ ·)`, replacing each commuting factor
`F w` by its iterated dephasing `(dephaseOp w γ)^[(Y w).card] (F w)`. -/
theorem trace_initialState_crossover_biUnion {S_base U : Finset V} {Y : V → Finset V}
    {L R : Matrix (V → Bool) (V → Bool) ℂ}
    {F : V → Matrix (V → Bool) (V → Bool) ℂ}
    (hU : U ⊆ S_base)
    (hdisj_base : ∀ w ∈ U, Disjoint S_base (Y w))
    (hdisj_Y : (U : Set V).PairwiseDisjoint Y)
    (hL : ActsOn S_base L) (hR : ActsOn S_base R)
    (hF_acts : ∀ w ∈ U, ActsOn S_base (F w))
    (hL_comm : ∀ w ∈ U, Commute (sigmaZ w) L)
    (hR_comm : ∀ w ∈ U, Commute (sigmaZ w) R)
    (hF_commZ : ∀ w₁ ∈ U, ∀ w₂ ∈ U, w₁ ≠ w₂ → Commute (sigmaZ w₁) (F w₂))
    (hcommF : (U : Set V).Pairwise (fun w₁ w₂ ↦ Commute (F w₁) (F w₂)))
    (γ : ℝ)
    (hcommF' : (U : Set V).Pairwise (fun w₁ w₂ ↦
      Commute ((dephaseOp w₁ γ)^[(Y w₁).card] (F w₁))
        ((dephaseOp w₂ γ)^[(Y w₂).card] (F w₂)))) :
    (initialState V *
        (zzExpProd (U.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))) (γ / 2) *
          (L * U.noncommProd F hcommF * R) *
          zzExpProd (U.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))) (-(γ / 2)))).trace =
      (initialState V *
        (L * U.noncommProd (fun w ↦ (dephaseOp w γ)^[(Y w).card] (F w)) hcommF' * R)).trace := by
  induction U using Finset.induction generalizing L with
  | empty =>
    simp only [Finset.biUnion_empty, zzExpProd_empty, one_mul, mul_one, Finset.noncommProd_empty]
  | insert a t hat ih =>
    have haS : a ∈ S_base := hU (Finset.mem_insert_self a t)
    have htS : t ⊆ S_base := Finset.Subset.trans (Finset.subset_insert a t) hU
    have hda : Disjoint S_base (Y a) := hdisj_base a (Finset.mem_insert_self a t)
    have hdt : ∀ w ∈ t, Disjoint S_base (Y w) :=
      fun w hw ↦ hdisj_base w (Finset.mem_insert_of_mem hw)
    have hdisj_t : ∀ w ∈ t, Disjoint (Y a) (Y w) := fun w hw ↦
      hdisj_Y (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hw) (fun h ↦ hat (h ▸ hw))
    have hw_not_Ya : ∀ w ∈ t, w ∉ Y a := fun w hw h ↦
      Finset.disjoint_left.mp hda (htS hw) h
    have hcommF_t : (t : Set V).Pairwise (fun w₁ w₂ ↦ Commute (F w₁) (F w₂)) :=
      hcommF.mono (Finset.subset_insert a t)
    have hcommF'_t : (t : Set V).Pairwise (fun w₁ w₂ ↦
        Commute ((dephaseOp w₁ γ)^[(Y w₁).card] (F w₁))
          ((dephaseOp w₂ γ)^[(Y w₂).card] (F w₂))) :=
      hcommF'.mono (Finset.subset_insert a t)
    rw [zzExpProd_biUnion_insert hat hw_not_Ya (γ / 2),
      zzExpProd_biUnion_insert hat hw_not_Ya (-(γ / 2))]
    let Ea := (Y a).image (fun y ↦ s(a, y))
    let Et := t.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))
    have hrearr :
        zzExpProd Ea (γ / 2) * zzExpProd Et (γ / 2) *
            (L * (insert a t).noncommProd F hcommF * R) *
            (zzExpProd Ea (-(γ / 2)) * zzExpProd Et (-(γ / 2))) =
          zzExpProd Ea (γ / 2) *
            (zzExpProd Et (γ / 2) * (L * (insert a t).noncommProd F hcommF * R) *
              zzExpProd Et (-(γ / 2))) *
            zzExpProd Ea (-(γ / 2)) := by
      rw [(zzExpProd_comm Ea Et (-(γ / 2)) (-(γ / 2))).eq]
      simp only [Matrix.mul_assoc]
    rw [hrearr]
    have hact_prod : ActsOn S_base ((insert a t).noncommProd F hcommF) :=
      actsOn_noncommProd_const (insert a t) hF_acts hcommF
    have hact_inner : ActsOn (S_base ∪ t.biUnion Y)
        (zzExpProd Et (γ / 2) * (L * (insert a t).noncommProd F hcommF * R) *
          zzExpProd Et (-(γ / 2))) :=
      ((actsOn_zzExpProd_biUnion htS hdt (γ / 2)).mul
        (((hL.mul hact_prod).mul hR).mono Finset.subset_union_left)).mul
        (actsOn_zzExpProd_biUnion htS hdt (-(γ / 2)))
    have hdisj_outer : Disjoint (S_base ∪ t.biUnion Y) (Y a) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hda, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro w hw
      exact (hdisj_t w hw).symm
    rw [trace_initialState_crossover_finset hact_inner (Finset.mem_union_left _ haS) hdisj_outer γ]
    rw [Finset.noncommProd_insert_of_notMem t a F hcommF hat]
    have hcommZa_prod : Commute (sigmaZ a) (t.noncommProd F hcommF_t) :=
      commute_noncommProd_right t (fun w hw ↦
        hF_commZ a (Finset.mem_insert_self a t) w (Finset.mem_insert_of_mem hw)
          (fun h ↦ hat (h ▸ hw))) hcommF_t
    have hcommZa_L : Commute (sigmaZ a) L := hL_comm a (Finset.mem_insert_self a t)
    have hcommZa_R : Commute (sigmaZ a) R := hR_comm a (Finset.mem_insert_self a t)
    have hcommZa_tR : Commute (sigmaZ a) (t.noncommProd F hcommF_t * R) :=
      hcommZa_prod.mul_right hcommZa_R
    have hpush :
        (dephaseOp a γ)^[(Y a).card]
            (zzExpProd Et (γ / 2) * (L * (F a * t.noncommProd F hcommF_t) * R) *
              zzExpProd Et (-(γ / 2))) =
          zzExpProd Et (γ / 2) *
            ((L * (dephaseOp a γ)^[(Y a).card] (F a)) * t.noncommProd F hcommF_t * R) *
            zzExpProd Et (-(γ / 2)) := by
      rw [dephaseOp_iterate_mul_of_commute_right (commute_sigmaZ_zzExpProd a Et (-(γ / 2))),
        dephaseOp_iterate_mul_of_commute_left (commute_sigmaZ_zzExpProd a Et (γ / 2))]
      have hassoc : L * (F a * t.noncommProd F hcommF_t) * R =
          L * (F a * (t.noncommProd F hcommF_t * R)) := by simp only [Matrix.mul_assoc]
      rw [hassoc, dephaseOp_iterate_mul_of_commute_left hcommZa_L,
        dephaseOp_iterate_mul_of_commute_right hcommZa_tR]
      simp only [Matrix.mul_assoc]
    rw [hpush]
    have hL' : ActsOn S_base (L * (dephaseOp a γ)^[(Y a).card] (F a)) :=
      hL.mul (actsOn_dephaseOp_iterate (hF_acts a (Finset.mem_insert_self a t)) haS γ _)
    have hL'_comm : ∀ w ∈ t, Commute (sigmaZ w) (L * (dephaseOp a γ)^[(Y a).card] (F a)) := by
      intro w hw
      have hwa : w ≠ a := fun h ↦ hat (h ▸ hw)
      exact (hL_comm w (Finset.mem_insert_of_mem hw)).mul_right
        (commute_sigmaZ_dephaseOp_iterate
          (hF_commZ w (Finset.mem_insert_of_mem hw) a (Finset.mem_insert_self a t) hwa) γ _)
    rw [ih htS hdt (hdisj_Y.subset (Finset.subset_insert a t)) hL'
      (fun w hw ↦ hF_acts w (Finset.mem_insert_of_mem hw)) hL'_comm
      (fun w hw ↦ hR_comm w (Finset.mem_insert_of_mem hw))
      (fun w₁ hw₁ w₂ hw₂ hne ↦
        hF_commZ w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne)
      hcommF_t hcommF'_t]
    rw [Finset.noncommProd_insert_of_notMem t a _ hcommF' hat]
    simp only [Matrix.mul_assoc]

/-- Conjugating `M` by `zzExpProd F (γ / 2)` when every `e ∈ F` anticommutes with `M` yields
`zzExpProd F γ * M`. -/
theorem zzExpProd_conj_of_anticommute {F : Finset (Sym2 V)}
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hanti : ∀ e ∈ F, zzOpSym2 e * M = -(M * zzOpSym2 e)) (γ : ℝ) :
    zzExpProd F (γ / 2) * M * zzExpProd F (-(γ / 2)) = zzExpProd F γ * M := by
  induction F using Finset.induction with
  | empty => simp
  | insert e s hes ih =>
    have hanti_e : zzOpSym2 e * M = -(M * zzOpSym2 e) := hanti e (Finset.mem_insert_self e s)
    have hanti_s : ∀ e' ∈ s, zzOpSym2 e' * M = -(M * zzOpSym2 e') :=
      fun e' he' ↦ hanti e' (Finset.mem_insert_of_mem he')
    rw [zzExpProd_insert hes (γ / 2), zzExpProd_insert hes (-(γ / 2)), zzExpProd_insert hes γ]
    have hcomm_neg : Commute
        (NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e))
        (zzExpProd s (-(γ / 2))) := by
      rw [← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
    have hcomm_pos : Commute
        (NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e))
        (zzExpProd s γ) := by
      rw [← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
    have hconj_e :
        NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e) * M *
            NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e) =
          NormedSpace.exp ((-Complex.I * (γ : ℂ)) • zzOpSym2 e) * M := by
      have h := exp_conj_of_anticommute (zzOpSym2_mul_self e) hanti_e (-(γ / 2))
      have he1 : Complex.I * ((-(γ / 2) : ℝ) : ℂ) = -Complex.I * ((γ / 2 : ℝ) : ℂ) := by
        push_cast; ring
      have he3 : Complex.I * ((2 * -(γ / 2) : ℝ) : ℂ) = -Complex.I * (γ : ℂ) := by
        push_cast; ring
      simpa only [he1, he3] using h
    calc
      NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e) * zzExpProd s (γ / 2) * M *
          (NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e) *
            zzExpProd s (-(γ / 2)))
          = NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e) *
              (zzExpProd s (γ / 2) * M * zzExpProd s (-(γ / 2))) *
              NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e) := by
              rw [hcomm_neg.eq]; simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e) *
            (zzExpProd s γ * M) *
            NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e) := by
            rw [ih hanti_s]
      _ = zzExpProd s γ *
            (NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 e) * M *
              NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 e)) := by
            rw [← Matrix.mul_assoc, hcomm_pos.eq]; simp only [Matrix.mul_assoc]
      _ = zzExpProd s γ * (NormedSpace.exp ((-Complex.I * (γ : ℂ)) • zzOpSym2 e) * M) := by
            rw [hconj_e]
      _ = NormedSpace.exp ((-Complex.I * (γ : ℂ)) • zzOpSym2 e) * zzExpProd s γ * M := by
            have hcomm_g : Commute (zzExpProd s γ)
                (NormedSpace.exp ((-Complex.I * (γ : ℂ)) • zzOpSym2 e)) := by
              rw [← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
            rw [← Matrix.mul_assoc, hcomm_g.eq]

/-- Moving an operator `M` that anticommutes with every `zzOpSym2 e` (`e ∈ F`) past
`zzExpProd F θ` negates the angle `θ`. -/
theorem mul_zzExpProd_of_anticommute {F : Finset (Sym2 V)}
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hanti : ∀ e ∈ F, zzOpSym2 e * M = -(M * zzOpSym2 e)) (θ : ℝ) :
    M * zzExpProd F θ = zzExpProd F (-θ) * M := by
  induction F using Finset.induction with
  | empty => simp
  | insert e s hes ih =>
    have hanti_e := hanti e (Finset.mem_insert_self e s)
    have hanti_s : ∀ e' ∈ s, zzOpSym2 e' * M = -(M * zzOpSym2 e') :=
      fun e' he' ↦ hanti e' (Finset.mem_insert_of_mem he')
    rw [zzExpProd_insert hes θ, zzExpProd_insert hes (-θ)]
    have hpass : M * NormedSpace.exp ((-Complex.I * (θ : ℂ)) • zzOpSym2 e) =
        NormedSpace.exp ((-Complex.I * ((-θ : ℝ) : ℂ)) • zzOpSym2 e) * M := by
      have h := mul_exp_I_of_anticommute (zzOpSym2_mul_self e) hanti_e (-θ)
      have he1 : Complex.I * ((-θ : ℝ) : ℂ) = -Complex.I * (θ : ℂ) := by push_cast; ring
      simpa only [he1] using h
    rw [← Matrix.mul_assoc, hpass, Matrix.mul_assoc, ih hanti_s, ← Matrix.mul_assoc]

/-- Star `zzExpProd` expressed as a `Finset.noncommProd` over the outer vertices `W` (`u ∉ W`). -/
theorem zzExpProd_star_eq_noncommProd {u : V} {W : Finset V} (hu : u ∉ W) (θ : ℝ)
    (hcomm : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ w₁)))
        (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ w₂))))) :
    zzExpProd (W.image (fun w ↦ s(u, w))) θ =
      W.noncommProd (fun w ↦ NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ w)))
        hcomm := by
  induction W using Finset.induction with
  | empty =>
    rw [Finset.image_empty, zzExpProd_empty, Finset.noncommProd_empty]
  | insert a t hat ih =>
    have ha_not_t : s(u, a) ∉ t.image (fun w ↦ s(u, w)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, haw⟩ | ⟨hua, _⟩
      · exact hat (haw ▸ hw)
      · exact hu (hua ▸ Finset.mem_insert_self a t)
    rw [Finset.image_insert, zzExpProd_insert ha_not_t, zzOpSym2_mk,
      Finset.noncommProd_insert_of_notMem t a _ hcomm hat,
      ih (fun h ↦ hu (Finset.mem_insert_of_mem h)) (hcomm.mono (Finset.subset_insert a t))]

/-- Conjugating a commuting `W.noncommProd F` by `xExpProd W β` conjugates each factor `F w` by
`exp(i β σ_w^x)` provided each `F w` commutes with `sigmaX w'` for all `w' ∈ W` with `w' ≠ w`. -/
theorem xExpProd_conj_noncommProd {W : Finset V}
    {F : V → Matrix (V → Bool) (V → Bool) ℂ} (β : ℝ)
    (hcomm : (W : Set V).Pairwise (fun w₁ w₂ ↦ Commute (F w₁) (F w₂)))
    (hX : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Commute (sigmaX w₁) (F w₂))
    (hcomm' : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX w₁) * F w₁ *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX w₁))
        (NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX w₂) * F w₂ *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX w₂)))) :
    xExpProd W β * W.noncommProd F hcomm * xExpProd W (-β) =
      W.noncommProd (fun w ↦
        NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX w) * F w *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX w)) hcomm' := by
  induction W using Finset.induction with
  | empty =>
    rw [xExpProd_empty, xExpProd_empty, Finset.noncommProd_empty, Finset.noncommProd_empty,
      one_mul, mul_one]
  | insert a t hat ih =>
    have hcomm_t := hcomm.mono (Finset.subset_insert a t)
    have hcomm'_t := hcomm'.mono (Finset.subset_insert a t)
    rw [xExpProd_insert hat β, xExpProd_insert hat (-β),
      Finset.noncommProd_insert_of_notMem t a F hcomm hat,
      Finset.noncommProd_insert_of_notMem t a _ hcomm' hat]
    have hneg_a : (Complex.I * ((-β : ℝ) : ℂ)) • sigmaX a = (-Complex.I * (β : ℂ)) • sigmaX a := by
      congr 1; push_cast; ring
    have hcomm_Xt_Fa : Commute (xExpProd t β) (F a) := by
      rw [xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      exact ((Commute.sum_left t _ _ fun w hw ↦
        hX w (Finset.mem_insert_of_mem hw) a (Finset.mem_insert_self a t)
          (fun h ↦ hat (h ▸ hw))).smul_left _).exp_left
    have hcomm_Xa_Ft : Commute (NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a))
        (t.noncommProd F hcomm_t) := by
      have hZa : Commute (sigmaX a) (t.noncommProd F hcomm_t) :=
        commute_noncommProd_right t (fun w hw ↦
          hX a (Finset.mem_insert_self a t) w (Finset.mem_insert_of_mem hw)
            (fun h ↦ hat (h ▸ hw))) hcomm_t
      open scoped Matrix.Norms.Operator in
      exact (hZa.smul_left _).exp_left
    have hcomm_Xa_Xt : Commute (NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a))
        (xExpProd t β) := by
      rw [← hneg_a, ← xExpProd_singleton]
      exact xExpProd_comm _ _ _ _
    rw [hneg_a]
    calc
      NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX a) * xExpProd t β *
          (F a * t.noncommProd F hcomm_t) *
          (NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a) * xExpProd t (-β))
          = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX a) * (xExpProd t β * F a) *
              (t.noncommProd F hcomm_t * NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a)) *
              xExpProd t (-β) := by simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX a) * (F a * xExpProd t β) *
            (NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a) * t.noncommProd F hcomm_t) *
            xExpProd t (-β) := by rw [hcomm_Xt_Fa.eq, ← hcomm_Xa_Ft.eq]
      _ = NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX a) * F a *
            (xExpProd t β * NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a)) *
            t.noncommProd F hcomm_t * xExpProd t (-β) := by simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp ((Complex.I * (β : ℂ)) • sigmaX a) * F a *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • sigmaX a)) *
            (xExpProd t β * t.noncommProd F hcomm_t * xExpProd t (-β)) := by
            rw [← hcomm_Xa_Xt.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [ih hcomm_t (fun w₁ hw₁ w₂ hw₂ hne ↦
              hX w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne) hcomm'_t]

/-- `ActsOn` closure for `W.noncommProd F` when each `F w` acts on `S₀ ∪ {w}`. -/
theorem actsOn_noncommProd_union {W : Finset V} {S₀ : Finset V}
    {F : V → Matrix (V → Bool) (V → Bool) ℂ}
    (hF : ∀ w ∈ W, ActsOn (S₀ ∪ {w}) (F w))
    (hcomm : (W : Set V).Pairwise (fun w₁ w₂ ↦ Commute (F w₁) (F w₂))) :
    ActsOn (S₀ ∪ W) (W.noncommProd F hcomm) := by
  induction W using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact actsOn_one.mono (Finset.empty_subset _)
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a F hcomm hat]
    have ha_sub : S₀ ∪ {a} ⊆ S₀ ∪ insert a t :=
      Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a t))
    have ht_sub : S₀ ∪ t ⊆ S₀ ∪ insert a t :=
      Finset.union_subset_union_right (Finset.subset_insert a t)
    exact ((hF a (Finset.mem_insert_self a t)).mono ha_sub).mul
      ((ih (fun w hw ↦ hF w (Finset.mem_insert_of_mem hw))
        (hcomm.mono (Finset.subset_insert a t))).mono ht_sub)

/-- Cancel all edges outside `E_act ⊆ E` that commute with `M` under `zzExpProd` conjugation. -/
theorem zzExpProd_cancel_sdiff {E E_act : Finset (Sym2 V)} (hsub : E_act ⊆ E)
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hcomm : ∀ e ∈ E \ E_act, Commute (zzOpSym2 e) M) (θ : ℝ) :
    zzExpProd E θ * M * zzExpProd E (-θ) = zzExpProd E_act θ * M * zzExpProd E_act (-θ) := by
  have hsplit : E = E_act ∪ (E \ E_act) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hsplit, zzExpProd_union Finset.disjoint_sdiff, zzExpProd_union Finset.disjoint_sdiff,
    (zzExpProd_comm E_act (E \ E_act) (-θ) (-θ)).eq]
  calc
    zzExpProd E_act θ * zzExpProd (E \ E_act) θ * M *
        (zzExpProd (E \ E_act) (-θ) * zzExpProd E_act (-θ))
        = zzExpProd E_act θ * (zzExpProd (E \ E_act) θ * M * zzExpProd (E \ E_act) (-θ)) *
            zzExpProd E_act (-θ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [zzExpProd_conj_of_commute hcomm]

/-- Cancel all qubits outside `S` under mixing-Hamiltonian conjugation when `ActsOn S M`. -/
theorem xExpProd_cancel_sdiff {S : Finset V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : ActsOn S M) (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) * M *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) =
      xExpProd S β * M * xExpProd S (-β) := by
  rw [← xExpProd_univ, ← xExpProd_univ_neg]
  have huniv : (Finset.univ : Finset V) = S ∪ (Finset.univ \ S) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
  rw [huniv, xExpProd_union Finset.disjoint_sdiff, xExpProd_union Finset.disjoint_sdiff,
    (xExpProd_comm S (Finset.univ \ S) (-β) (-β)).eq]
  have hcomm_out : ∀ a ∈ Finset.univ \ S, Commute (sigmaX a) M := fun a ha ↦
    (actsOn_sigmaX a).commute_of_disjoint
      (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp ha).2) hM
  calc
    xExpProd S β * xExpProd (Finset.univ \ S) β * M *
        (xExpProd (Finset.univ \ S) (-β) * xExpProd S (-β))
        = xExpProd S β * (xExpProd (Finset.univ \ S) β * M * xExpProd (Finset.univ \ S) (-β)) *
            xExpProd S (-β) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [xExpProd_conj_of_commute hcomm_out]

/-- `zzOpSym2 e` anticommutes with `sigmaX u` when `u ∈ e` and `¬ e.IsDiag`. -/
theorem zzOpSym2_anticommute_sigmaX {u : V} {e : Sym2 V} (hu : u ∈ e) (hdiag : ¬ e.IsDiag) :
    zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [zzOpSym2_mk]
    simp only [Sym2.mem_iff] at hu
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag
    rcases hu with rfl | rfl
    · calc
        sigmaZ u * sigmaZ b * sigmaX u
            = sigmaZ u * (sigmaZ b * sigmaX u) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u * (sigmaX u * sigmaZ b) := by rw [sigmaZ_mul_sigmaX_of_ne hab.symm]
        _ = (sigmaZ u * sigmaX u) * sigmaZ b := by simp only [Matrix.mul_assoc]
        _ = (-(sigmaX u * sigmaZ u)) * sigmaZ b := by rw [sigmaZ_mul_sigmaX_self]
        _ = -(sigmaX u * (sigmaZ u * sigmaZ b)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    · calc
        sigmaZ a * sigmaZ u * sigmaX u
            = sigmaZ a * (sigmaZ u * sigmaX u) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ a * (-(sigmaX u * sigmaZ u)) := by rw [sigmaZ_mul_sigmaX_self]
        _ = -((sigmaZ a * sigmaX u) * sigmaZ u) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(sigmaX u * (sigmaZ a * sigmaZ u)) := by
              rw [sigmaZ_mul_sigmaX_of_ne hab]; simp only [Matrix.mul_assoc]

/-- `zzOpSym2 e` anticommutes with `sigmaY u` when `u ∈ e` and `¬ e.IsDiag`. -/
theorem zzOpSym2_anticommute_sigmaY {u : V} {e : Sym2 V} (hu : u ∈ e) (hdiag : ¬ e.IsDiag) :
    zzOpSym2 e * sigmaY u = -(sigmaY u * zzOpSym2 e) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [zzOpSym2_mk]
    simp only [Sym2.mem_iff] at hu
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag
    have hanti : ∀ w : V, sigmaZ w * sigmaY w = -(sigmaY w * sigmaZ w) := fun w ↦ by
      rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
    rcases hu with rfl | rfl
    · calc
        sigmaZ u * sigmaZ b * sigmaY u
            = sigmaZ u * (sigmaZ b * sigmaY u) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u * (sigmaY u * sigmaZ b) := by rw [sigmaZ_mul_sigmaY_of_ne hab.symm]
        _ = (sigmaZ u * sigmaY u) * sigmaZ b := by simp only [Matrix.mul_assoc]
        _ = (-(sigmaY u * sigmaZ u)) * sigmaZ b := by rw [hanti]
        _ = -(sigmaY u * (sigmaZ u * sigmaZ b)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    · calc
        sigmaZ a * sigmaZ u * sigmaY u
            = sigmaZ a * (sigmaZ u * sigmaY u) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ a * (-(sigmaY u * sigmaZ u)) := by rw [hanti]
        _ = -((sigmaZ a * sigmaY u) * sigmaZ u) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(sigmaY u * (sigmaZ a * sigmaZ u)) := by
              rw [sigmaZ_mul_sigmaY_of_ne hab]; simp only [Matrix.mul_assoc]

/-- `zzOpSym2 e` commutes with any operator acting on a set `S` disjoint from `e`. -/
theorem commute_zzOpSym2_of_disjoint {S : Finset V} {e : Sym2 V}
    (h : ∀ v ∈ e, v ∉ S) {M : Matrix (V → Bool) (V → Bool) ℂ} (hM : ActsOn S M) :
    Commute (zzOpSym2 e) M := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [zzOpSym2_mk]
    have ha : a ∉ S := h a (by simp)
    have hb : b ∉ S := h b (by simp)
    have hZ : ActsOn ({a, b} : Finset V) (sigmaZ a * sigmaZ b) :=
      ((actsOn_sigmaZ a).mono (Finset.singleton_subset_iff.mpr (by simp))).mul
        ((actsOn_sigmaZ b).mono (Finset.singleton_subset_iff.mpr (by simp)))
    have hdisj : Disjoint ({a, b} : Finset V) S := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hZ.commute_of_disjoint hdisj hM

/-- Unitarity of a single QAOA stage `qaoaStage G γ β`. -/
theorem qaoaStage_unitary (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : ℝ) :
    (qaoaStage G γ β)ᴴ * qaoaStage G γ β = 1 := by
  rw [conjTranspose_qaoaStage, qaoaStage_eq]
  have hnegJ : (-Complex.I * (β : ℂ)) • mixingHamiltonian V =
      -((Complex.I * (β : ℂ)) • mixingHamiltonian V) := by rw [← neg_smul]; congr 1; ring
  have hnegC : (-Complex.I * (γ : ℂ)) • problemHamiltonian G =
      -((Complex.I * (γ : ℂ)) • problemHamiltonian G) := by rw [← neg_smul]; congr 1; ring
  calc
    NormedSpace.exp ((Complex.I * (γ : ℂ)) • problemHamiltonian G) *
        NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) *
        (NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) *
          NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G))
        = NormedSpace.exp ((Complex.I * (γ : ℂ)) • problemHamiltonian G) *
            (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixingHamiltonian V) *
              NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V)) *
            NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G) := by
            simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((Complex.I * (γ : ℂ)) • problemHamiltonian G) *
          NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G) := by
          rw [hnegJ, exp_mul_exp_neg, mul_one]
    _ = 1 := by rw [hnegC, exp_mul_exp_neg]

end FactorizationAndCrossover

end Papers.arxiv_2101_05513
