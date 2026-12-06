module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.Obstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.ModelTheory.FiniteModelTheory.HighGirthStructure

/-!
# Obstructions for `MP_∅^σ` and Counterexamples to Theorem 6.1 (Section 6.2)

This module formalizes Section 6.2 (`mpartition_arxiv.tex:985-1095`) of Barsukov and Kanté
(`arXiv:2107.13809`): Propositions 6.10--6.17 comparing `Obs_∅^⊂`, `Obs_∅^→`, `Obs_⋆^⊂`, and
`Obs_⋆^→` (including the Feder--Vardi high-girth separation of `K_2` and infinite families of
minimal obstructions), together with the formalization-note counterexample on `Obs_∅^→` duality.
-/

public section

namespace Papers.arxiv_2107_13809

open PaperLib Function Turing.MultiTapeTM Cslib.Complexity

/-! ### 4. Section 6.2: Obstructions in `Cat_∅`, Acyclicity, and Infinite Separation -/

/-- Family `𝒢_{G_∅}` of all `(⋆, σ)`-structures on `Fin G.numVerts` obtained from `G` by replacing
every `∅`-tuple with some value in `{0, 1, ⋆}` (`mpartition_arxiv.tex:1002-1004`). -/
@[expose] def starCompletions {σ : FinSignature} (G : FinRelStruct σ PosetEmpty) :
    Set (FinRelStruct σ PosetStar) :=
  { G' | ∃ h : G'.numVerts = G.numVerts, ∀ i (t : Fin (σ.arity i) → Fin G'.numVerts),
      G.struct.interp i (Fin.cast h ∘ t) ≤ posetStarEmbedEmpty (G'.struct.interp i t) }

/-- For every fixed `G`, `starCompletions G` is finite (`mpartition_arxiv.tex:1033`). -/
theorem finite_starCompletions {σ : FinSignature} (G : FinRelStruct σ PosetEmpty) :
    (starCompletions G).Finite :=
  (finite_finRelStruct_of_numVerts_eq σ PosetStar G.numVerts).subset fun _ ⟨h, _⟩ ↦ h

/-- **Proposition 6.10 (`prop:emptycoversstar`, `mpartition_arxiv.tex:1006-1010`)**:
(1) when `Obs_∅^→(H)` is a duality set for `MP_∅^σ(H)`, every `G_⋆ ∈ Obs_⋆^→(H)` admits some
`G_∅ ∈ Obs_∅^→(H)` with `G_∅ → G_⋆` and no strictly intermediate `G'_⋆ ∈ Cat_⋆`
(`G_∅ → G'_⋆ → G_⋆` with `G_⋆ ↛ G'_⋆`);
(2) unconditionally, for every `G_∅ ∈ Obs_∅^→(H)`, the set of `G_⋆ ∈ Obs_⋆^→(H)` with `G_∅ → G_⋆`
is finite (every such `G_⋆` has `G_⋆.numVerts ≤ G_∅.numVerts` and is isomorphic to the core of some
element of `starCompletions G_∅`). -/
theorem prop_emptycoversstar {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    (IsDualitySet ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty →
      Prop))) (liftStarToEmpty H)
        (ObsHomEmpty (liftStarToEmpty H)) →
      ∀ Gs ∈ ObsHomStar H, ∃ Ge ∈ ObsHomEmpty (liftStarToEmpty H),
        Nonempty (Ge.struct.Hom (liftStarToEmpty Gs).struct) ∧
        ¬ ∃ Gs' : FinRelStruct σ PosetStar,
          Nonempty (Ge.struct.Hom (liftStarToEmpty Gs').struct) ∧
          Nonempty (Gs'.struct.Hom Gs.struct) ∧
          ¬ Nonempty (Gs.struct.Hom Gs'.struct)) ∧
    (∀ Ge ∈ ObsHomEmpty (liftStarToEmpty H),
      { Gs ∈ ObsHomStar H | Nonempty (Ge.struct.Hom (liftStarToEmpty Gs).struct) }.Finite) := by
  refine ⟨fun hdual Gs hGs ↦ ?_, fun Ge hGe ↦ ?_⟩
  · have hno : ¬ Nonempty ((liftStarToEmpty Gs).struct.Hom (liftStarToEmpty H).struct) :=
      (RelStruct.hom_mapVal_iff posetStarEmbedEmpty).not.mpr hGs.2.1
    obtain ⟨Ge, hGe, hf⟩ := (hdual (liftStarToEmpty Gs)).mp hno
    refine ⟨Ge, hGe, hf, ?_⟩
    rintro ⟨Gs', ⟨f1⟩, hf2, hnot⟩
    obtain ⟨g⟩ := hGs.2.2 Gs' hf2 hnot
    exact hGe.2.1 ⟨(g.mapVal posetStarEmbedEmpty.toOrderHom).comp f1⟩
  · rw [obsSet_finite_iff_bounded_numVerts]
    refine ⟨Ge.numVerts, fun Gs ⟨hGs, ⟨f⟩⟩ ↦ ?_⟩
    -- Pull `Gs` back along `f` to `Gs'' ∈ starCompletions Ge` on `Fin Ge.numVerts`.
    let Gs'' : FinRelStruct σ PosetStar :=
      { numVerts := Ge.numVerts
        struct := { interp := fun i t ↦ Gs.struct.interp i (f ∘ t) } }
    have h1 : Nonempty (Ge.struct.Hom (liftStarToEmpty Gs'').struct) :=
      ⟨⟨id, fun i t ↦ f.map_rel i t⟩⟩
    have h2 : Nonempty (Gs''.struct.Hom Gs.struct) := ⟨⟨f, fun _ _ ↦ le_rfl⟩⟩
    have hback : Nonempty (Gs.struct.Hom Gs''.struct) := by
      by_contra hnot
      obtain ⟨g⟩ := hGs.2.2 Gs'' h2 hnot
      obtain ⟨f1⟩ := h1
      exact hGe.2.1 ⟨(g.mapVal posetStarEmbedEmpty.toOrderHom).comp f1⟩
    obtain ⟨g⟩ := hback
    obtain ⟨f2⟩ := h2
    have hbij : Bijective (f2.comp g) := hGs.1 (f2.comp g)
    simpa using Fintype.card_le_of_injective g (Injective.of_comp hbij.injective)

/-- **Corollary 6.11 (`mpartition_arxiv.tex:1029`)**: when `Obs_∅^→(H)` is a duality set for
`MP_∅^σ(H)`, if `Obs_∅^→(H)` is finite then `Obs_⋆^→(H)` is finite. -/
theorem cor_obsHomStar_finite_of_obsHomEmpty_finite {σ : FinSignature}
    (H : FinRelStruct σ PosetStar)
    (hdual : IsDualitySet ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty →
      Prop))) (liftStarToEmpty H)
      (ObsHomEmpty (liftStarToEmpty H)))
    (hfin : (ObsHomEmpty (liftStarToEmpty H)).Finite) :
    (ObsHomStar H).Finite := by
  obtain ⟨hcover, hfiber⟩ := prop_emptycoversstar H
  refine (hfin.biUnion fun Ge hGe ↦ hfiber Ge hGe).subset fun Gs hGs ↦ ?_
  obtain ⟨Ge, hGe, hf, _⟩ := hcover hdual Gs hGs
  exact Set.mem_biUnion hGe ⟨hGs, hf⟩

/-- **Proposition 6.12 (`mpartition_arxiv.tex:1039`)**: unconditionally for every signature `σ` and
every `(⋆, σ)`-structure `H`, `liftStarToEmpty '' Obs_⋆^⊂(H) ⊆ Obs_∅^⊂(H)`, so if `Obs_∅^⊂(H)` is
finite then `Obs_⋆^⊂(H)` is finite. -/
theorem prop_obsInclStar_finite_of_obsInclEmpty_finite {σ : FinSignature}
    (H : FinRelStruct σ PosetStar) :
    liftStarToEmpty '' ObsInclStar H ⊆ ObsInclEmpty (liftStarToEmpty H) ∧
    ((ObsInclEmpty (liftStarToEmpty H)).Finite → (ObsInclStar H).Finite) := by
  have hsub : liftStarToEmpty '' ObsInclStar H ⊆ ObsInclEmpty (liftStarToEmpty H) := by
    rintro _ ⟨G, hG, rfl⟩
    refine ⟨(RelStruct.hom_mapVal_iff posetStarEmbedEmpty).not.mpr hG.1, fun v ↦ ?_⟩
    exact (RelStruct.hom_mapVal_iff posetStarEmbedEmpty).mpr (hG.2 v)
  exact ⟨hsub, fun hfin ↦
    Set.Finite.of_finite_image (hfin.subset hsub)
      (subposetLift posetStarEmbedEmpty).injective.injOn⟩

/-- **Proposition 6.13 (`mpartition_arxiv.tex:1061`)**: when `Obs_∅^→(H)` is a duality set for
`MP_∅^σ(H)`, if `Obs_∅^→(H)` is finite then `Obs_∅^⊂(H)` is finite. -/
theorem prop_obsInclEmpty_finite_of_obsHomEmpty_finite {σ : FinSignature}
    (H : FinRelStruct σ PosetEmpty)
    (hdual : IsDualitySet ((RelEmbedding.refl ((· ≤ ·) : PosetEmpty → PosetEmpty →
      Prop))) H (ObsHomEmpty H))
    (hfin : (ObsHomEmpty H).Finite) :
    (ObsInclEmpty H).Finite := by
  obtain ⟨B, hB⟩ := (obsSet_finite_iff_bounded_numVerts _).mp hfin
  rw [obsSet_finite_iff_bounded_numVerts]
  refine ⟨B, fun G hG ↦ ?_⟩
  obtain ⟨T, hT, ⟨f⟩⟩ := (hdual G).mp hG.1
  have hsurj : Surjective f := hG.surjective_of_hom hT.2.1 f
  have hle : G.numVerts ≤ T.numVerts := by simpa using Fintype.card_le_of_surjective f hsurj
  exact hle.trans (hB T hT)

/-- **Proposition 6.14 (`mpartition_arxiv.tex:1077`)**: `Obs_∅^→(H) ⊆ Obs_∅^⊂(H)`, so if
`Obs_∅^⊂(H)` is finite then `Obs_∅^→(H)` is finite. -/
theorem prop_obsHomEmpty_finite_of_obsInclEmpty_finite {σ : FinSignature}
    (H : FinRelStruct σ PosetEmpty) (hfin : (ObsInclEmpty H).Finite) :
    (ObsHomEmpty H).Finite :=
  hfin.subset fun _ ↦ obs_hom_min_inc_min

/-- **Lemma 6.16 (`lem:girth_general`, `mpartition_arxiv.tex:1091`, Feder--Vardi 1998)**: for any
finite Boolean relational `σ`-structures `G, H` and any `l : ℕ`, there exists a finite Boolean
`σ`-structure `G'` with no incidence cycle of length strictly less than `l` such that `G' → G` and
`(G → H ↔ G' → H)`. -/
theorem lem_girth_general {σ : FinSignature} (G H : FinRelStruct σ Bool) (l : ℕ) :
    ∃ G' : FinRelStruct σ Bool,
      Nonempty (G'.struct.Hom G.struct) ∧
      G'.struct.HasGirthAtLeast l ∧
      (Nonempty (G.struct.Hom H.struct) ↔ Nonempty (G'.struct.Hom H.struct)) := by
  obtain ⟨G', hG'G, hgirth, hiff⟩ := FinRelStruct.exists_highGirth_hom_iff G H l
  exact ⟨G', hG'G, hgirth, hiff.symm⟩

/-- **Proposition 6.15 (`prop:nocycle`, `mpartition_arxiv.tex:1085`)**: for every `(∅, σ)`-target
`H` (in particular every `⋆`-target `H`) and every `G ∈ Obs_∅^→(H)`, the corresponding Boolean
relational structure `toCSP G` contains no incidence cycle. -/
theorem prop_nocycle {σ : FinSignature} {H G : FinRelStruct σ PosetEmpty}
    (hG : G ∈ ObsHomEmpty H) : ¬ (toCSP G).struct.HasCycle := by
  intro hcyc
  have hcore : (toCSP G).struct.IsCore := (isCore_toCSP_iff G).mpr hG.1
  have hno : ¬ Nonempty ((toCSP G).struct.Hom (toCSP H).struct) :=
    (hom_toCSP_iff G H).not.mpr hG.2.1
  obtain ⟨G'csp, hG'G, hnotGG', hG'H⟩ :=
    FinRelStruct.exists_strict_hom_below_of_isCore_of_hasCycle (toCSP G) (toCSP H) hcore hcyc hno
  let G' := ofCSP G'csp
  have hcsp : toCSP G' = G'csp := toCSP_ofCSP G'csp
  have h1 : Nonempty (G'.struct.Hom G.struct) :=
    (hom_toCSP_iff G' G).mp (by rw [hcsp]; exact hG'G)
  have h2 : ¬ Nonempty (G.struct.Hom G'.struct) :=
    fun hc ↦ hnotGG' (by have hh := (hom_toCSP_iff G G').mpr hc; rwa [hcsp] at hh)
  have h3 : Nonempty (G'.struct.Hom H.struct) := hG.2.2 G' h1 h2
  exact hG'H (by have hh := (hom_toCSP_iff G' H).mpr h3; rwa [hcsp] at hh)

/-- The `2`-vertex `01`-clique `K₂` (`E(0, 0) = E(1, 1) = 0`, `E(0, 1) = E(1, 0) = 1`,
`mpartition_arxiv.tex:1104`). -/
@[expose] def cliqueK2 : FinRelStruct FinSignature.dirGraphSig Poset01 where
  numVerts := 2
  struct := { interp := fun _ t ↦ if t 0 = t 1 then .zero else .one }

/-- Directed `n`-cycle `∅`-graph `dirCycleEmpty n` with `E(i, (i + 1) mod n) = 1` and `∅` elsewhere
(`mpartition_arxiv.tex:1110`). -/
@[expose] def dirCycleEmpty (n : ℕ) : FinRelStruct FinSignature.dirGraphSig PosetEmpty where
  numVerts := n
  struct :=
    { interp := fun _ t ↦
        if n > 0 ∧ (t 0).1 + 1 ≡ (t 1).1 [MOD n] then .one else .empty }

private theorem dirCycleEmpty_odd_mem_obsInclEmpty (k : ℕ) :
    dirCycleEmpty (2 * k + 3) ∈ ObsInclEmpty (lift01ToEmpty cliqueK2) := by
  have hn : 0 < 2 * k + 3 := Nat.succ_pos _
  have hmod_iff : ∀ a b : Fin (2 * k + 3),
      a.1 + 1 ≡ b.1 [MOD (2 * k + 3)] ↔ (a.1 + 1) % (2 * k + 3) = b.1 := fun a b ↦ by
    rw [Nat.ModEq, Nat.mod_eq_of_lt b.2]
  refine ⟨?_, fun (v : Fin (2 * k + 3)) ↦ ?_⟩
  · rintro ⟨f⟩
    let f0 : Fin (2 * k + 3) → Fin 2 := f
    have hstep : ∀ i : ℕ, (hi : i + 1 < 2 * k + 3) →
        f0 ⟨i + 1, hi⟩ ≠ f0 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      intro i hi heq
      let a : Fin (2 * k + 3) := ⟨i, Nat.lt_of_succ_lt hi⟩
      let b : Fin (2 * k + 3) := ⟨i + 1, hi⟩
      have hrel : (dirCycleEmpty (2 * k + 3)).struct.interp 0 ![a, b] ≤
          poset01EmbedEmpty (if f0 a = f0 b then .zero else .one) := f.map_rel 0 ![a, b]
      have h1 : (dirCycleEmpty (2 * k + 3)).struct.interp 0 ![a, b] = .one := by
        simp [dirCycleEmpty, a, b, hn, hmod_iff, Nat.mod_eq_of_lt hi]
      rw [h1, ite_eq_left heq.symm] at hrel; cases hrel
    have hfin2 : ∀ a b c : Fin 2, a ≠ b → (a = c ↔ b ≠ c) := by decide
    have hpar : ∀ i : ℕ, (hi : i < 2 * k + 3) →
        (f0 ⟨i, hi⟩ = f0 ⟨0, hn⟩ ↔ i % 2 = 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [hfin2 _ _ _ (hstep i hi), ne_eq, not_congr (ih (Nat.lt_of_succ_lt hi))]; omega
    have hlast_lt : 2 * k + 2 < 2 * k + 3 := by omega
    have hlast : f0 ⟨2 * k + 2, hlast_lt⟩ = f0 ⟨0, hn⟩ :=
      (hpar (2 * k + 2) hlast_lt).mpr (by omega)
    let a : Fin (2 * k + 3) := ⟨2 * k + 2, hlast_lt⟩
    let b : Fin (2 * k + 3) := ⟨0, hn⟩
    have hrel : (dirCycleEmpty (2 * k + 3)).struct.interp 0 ![a, b] ≤
        poset01EmbedEmpty (if f0 a = f0 b then .zero else .one) := f.map_rel 0 ![a, b]
    have h1 : (dirCycleEmpty (2 * k + 3)).struct.interp 0 ![a, b] = .one := by
      simp [dirCycleEmpty, a, b, hn, hmod_iff]
    rw [h1, ite_eq_left hlast] at hrel; cases hrel
  · let dist (x : Fin (2 * k + 3)) : ℕ := (x.1 + (2 * k + 3) - v.1) % (2 * k + 3)
    let g (x : {u : Fin (2 * k + 3) // u ≠ v}) : Fin 2 := if dist x.1 % 2 = 0 then 0 else 1
    refine ⟨⟨g, fun r (t : Fin 2 → {u : Fin (2 * k + 3) // u ≠ v}) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    change (if 2 * k + 3 > 0 ∧ (t 0).1.1 + 1 ≡ (t 1).1.1 [MOD (2 * k + 3)] then
        PosetEmpty.one else .empty) ≤
      poset01EmbedEmpty (if g (t 0) = g (t 1) then .zero else .one)
    split_ifs with hc heq
    · have hsucc_mod := (hmod_iff (t 0).1 (t 1).1).mp hc.2
      have h1ne : dist (t 1).1 ≠ 0 := by
        dsimp only [dist]
        have ht1 : (t 1).1.1 < 2 * k + 3 := (t 1).1.2
        have hv2 : v.1 < 2 * k + 3 := v.2
        have hnev : (t 1).1.1 ≠ v.1 := fun e ↦ (t 1).2 (Fin.ext e)
        intro hm
        by_cases hlt : (t 1).1.1 < v.1
        · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
        · have heq' : (t 1).1.1 + (2 * k + 3) - v.1 =
              (2 * k + 3) + ((t 1).1.1 - v.1) := by omega
          rw [heq', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm; omega
      have hd : dist (t 1).1 = dist (t 0).1 + 1 := by
        have ht0 : (t 0).1.1 < 2 * k + 3 := (t 0).1.2
        have hv2 : v.1 < 2 * k + 3 := v.2
        have hm : (dist (t 0).1 + 1) % (2 * k + 3) = dist (t 1).1 := by
          dsimp only [dist]
          rw [Nat.mod_add_mod]
          have h1 : (t 0).1.1 + (2 * k + 3) - v.1 + 1 =
              (t 0).1.1 + 1 + (2 * k + 3) - v.1 := by omega
          rw [h1]
          by_cases hlast : (t 0).1.1 + 1 < 2 * k + 3
          · rw [Nat.mod_eq_of_lt hlast] at hsucc_mod; rw [hsucc_mod]
          · have han : (t 0).1.1 + 1 = 2 * k + 3 := by omega
            have hb0 : (t 1).1.1 = 0 := by
              rw [han, Nat.mod_self] at hsucc_mod; exact hsucc_mod.symm
            rw [han, hb0]
            have heq' : (2 * k + 3) + (2 * k + 3) - v.1 =
                (2 * k + 3) + (0 + (2 * k + 3) - v.1) := by omega
            rw [heq', Nat.add_mod_left]
        have hlt : dist (t 0).1 + 1 < 2 * k + 3 := by
          have hd0 : dist (t 0).1 < 2 * k + 3 := Nat.mod_lt _ hn
          by_contra hge
          have he : dist (t 0).1 + 1 = 2 * k + 3 := by omega
          rw [he, Nat.mod_self] at hm; exact h1ne hm.symm
        rw [Nat.mod_eq_of_lt hlt] at hm
        exact hm.symm
      have hdiff : g (t 0) ≠ g (t 1) := by
        dsimp only [g]; rw [hd]
        by_cases hm : dist (t 0).1 % 2 = 0
        · have hne0 : (dist (t 0).1 + 1) % 2 ≠ 0 := by omega
          simp [hm, hne0]
        · have heq0 : (dist (t 0).1 + 1) % 2 = 0 := by omega
          simp [hm, heq0]
      exact (hdiff heq).elim
    · exact le_rfl
    · exact bot_le
    · exact bot_le

/-- **Proposition 6.17 (`prop:emptyset_obstruction_infinite`, `mpartition_arxiv.tex:1104`)**: for
the `2`-vertex `01`-clique `K₂`, `Obs_{01}^⊂(K₂)` is finite (every inclusion-minimal
`01`-obstruction
has at most `3` vertices, hence by Theorem 6.1 all four sets `Obs_{01}^⊂(K₂)`, `Obs_{01}^→(K₂)`,
`Obs_⋆^⊂(K₂)`, `Obs_⋆^→(K₂)` are finite), whereas `Obs_∅^⊂(K₂)` is infinite. -/
theorem prop_emptyset_obstruction_infinite :
    (ObsIncl01 (lift01ToStar cliqueK2)).Finite ∧
    (ObsInclEmpty (lift01ToEmpty cliqueK2)).Infinite := by
  refine ⟨?_, ?_⟩
  · -- Direct proof that every `G ∈ ObsIncl01 K₂` has `G.numVerts ≤ 3`:
    -- A `01`-graph `G` maps to `K₂` iff `R(x, y) := (E^G(x, y) = 0)` is an equivalence relation
    -- with at most `2` classes (every failure is witnessed on `≤ 3` vertices!).
    rw [obsSet_finite_iff_bounded_numVerts]
    refine ⟨3, fun G hG ↦ ?_⟩
    by_contra hgt
    have hn4 : 4 ≤ G.numVerts := by omega
    have hsub3 : ∀ a b c : Fin G.numVerts,
        ∃ f : ({a, b, c} : Set (Fin G.numVerts)) → Fin 2,
          ∀ x y : ({a, b, c} : Set (Fin G.numVerts)),
            G.struct.interp 0 ![x.1, y.1] = (if f x = f y then .zero else .one) := by
      intro a b c
      let S : Finset (Fin G.numVerts) := {a, b, c}
      have hcard : S.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have hne : (S : Set (Fin G.numVerts)) ≠ Set.univ := by
        intro heq
        have : S = Finset.univ := Finset.coe_injective (by simpa using heq)
        rw [this, Finset.card_fin] at hcard; omega
      have hcoe : (S : Set (Fin G.numVerts)) = {a, b, c} := by simp [S]
      obtain ⟨f⟩ := hG.hom_induce_of_ne_univ hne
      let toS (x : ({a, b, c} : Set (Fin G.numVerts))) : (S : Set (Fin G.numVerts)) :=
        ⟨x.1, hcoe.symm ▸ x.2⟩
      let f' : ({a, b, c} : Set (Fin G.numVerts)) → Fin 2 := fun x ↦ f (toS x)
      refine ⟨f', fun x y ↦ ?_⟩
      have hrel : poset01EmbedStar (G.struct.interp 0 (Subtype.val ∘ ![toS x, toS y])) ≤
          poset01EmbedStar (if f' x = f' y then .zero else .one) :=
        f.map_rel 0 ![toS x, toS y]
      have hcomp : (Subtype.val ∘ ![toS x, toS y]) = ![x.1, y.1] :=
        funext fun s ↦ by fin_cases s <;> rfl
      rw [hcomp] at hrel
      have h01 := poset01EmbedStar.map_rel_iff.mp hrel
      by_cases he : f' x = f' y
      · rw [ite_eq_left he] at h01 ⊢
        cases h1 : G.struct.interp 0 ![x.1, y.1]
        · rfl
        · rw [h1] at h01; cases h01
      · rw [ite_eq_right he] at h01 ⊢
        cases h1 : G.struct.interp 0 ![x.1, y.1]
        · rw [h1] at h01; cases h01
        · rfl
    let R (x y : Fin G.numVerts) : Prop := G.struct.interp 0 ![x, y] = .zero
    have hrefl : ∀ x, R x x := fun x ↦ by
      obtain ⟨f, hf⟩ := hsub3 x x x
      simpa [R] using hf ⟨x, by simp⟩ ⟨x, by simp⟩
    have hsymm : ∀ x y, R x y → R y x := fun x y hxy ↦ by
      obtain ⟨f, hf⟩ := hsub3 x y y
      have h1 := hf ⟨x, by simp⟩ ⟨y, by simp⟩
      have h2 := hf ⟨y, by simp⟩ ⟨x, by simp⟩
      dsimp at h1 h2; rw [hxy] at h1
      have hfeq : f ⟨x, by simp⟩ = f ⟨y, by simp⟩ := by
        by_cases h : f ⟨x, by simp⟩ = f ⟨y, by simp⟩
        · exact h
        · rw [ite_eq_right h] at h1; cases h1
      simpa [R, hfeq.symm] using h2
    have htrans : ∀ x y z, R x y → R y z → R x z := fun x y z hxy hyz ↦ by
      obtain ⟨f, hf⟩ := hsub3 x y z
      have h1 := hf ⟨x, by simp⟩ ⟨y, by simp⟩
      have h2 := hf ⟨y, by simp⟩ ⟨z, by simp⟩
      have h3 := hf ⟨x, by simp⟩ ⟨z, by simp⟩
      dsimp at h1 h2 h3; rw [hxy] at h1; rw [hyz] at h2
      have hf1 : f ⟨x, by simp⟩ = f ⟨y, by simp⟩ := by
        by_cases h : f ⟨x, by simp⟩ = f ⟨y, by simp⟩
        · exact h
        · rw [ite_eq_right h] at h1; cases h1
      have hf2 : f ⟨y, by simp⟩ = f ⟨z, by simp⟩ := by
        by_cases h : f ⟨y, by simp⟩ = f ⟨z, by simp⟩
        · exact h
        · rw [ite_eq_right h] at h2; cases h2
      simpa [R, hf1.trans hf2] using h3
    have hfin2_3 : ∀ a b c : Fin 2, a = b ∨ b = c ∨ a = c := by decide
    have htwo : ∀ x y z, R x y ∨ R y z ∨ R x z := fun x y z ↦ by
      obtain ⟨f, hf⟩ := hsub3 x y z
      let fx := f ⟨x, by simp⟩; let fy := f ⟨y, by simp⟩; let fz := f ⟨z, by simp⟩
      rcases hfin2_3 fx fy fz with h | h | h
      · exact Or.inl (by simpa [R, fx, fy, h] using hf ⟨x, by simp⟩ ⟨y, by simp⟩)
      · exact Or.inr (Or.inl (by simpa [R, fy, fz, h] using hf ⟨y, by simp⟩ ⟨z, by simp⟩))
      · exact Or.inr (Or.inr (by simpa [R, fx, fz, h] using hf ⟨x, by simp⟩ ⟨z, by simp⟩))
    let v₀ : Fin G.numVerts := ⟨0, by omega⟩
    refine hG.1 ⟨⟨fun x ↦ if decide (R v₀ x) then (0 : Fin 2) else (1 : Fin 2),
      fun r (t : Fin 2 → Fin G.numVerts) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    have ht : t = ![t 0, t 1] := funext fun s ↦ by fin_cases s <;> rfl
    rw [ht]
    change poset01EmbedStar (G.struct.interp 0 ![t 0, t 1]) ≤
      poset01EmbedStar (if (if decide (R v₀ (t 0)) then (0 : Fin 2) else 1) =
        (if decide (R v₀ (t 1)) then 0 else 1) then .zero else .one)
    rw [poset01EmbedStar.map_rel_iff]
    suffices heq : G.struct.interp 0 ![t 0, t 1] =
        (if (if decide (R v₀ (t 0)) then (0 : Fin 2) else 1) =
          (if decide (R v₀ (t 1)) then 0 else 1) then .zero else .one) from heq.le
    by_cases h0 : R v₀ (t 0) <;> by_cases h1 : R v₀ (t 1)
    · simp only [decide_eq_true_eq, h0, h1, ↓reduceIte]
      exact htrans _ _ _ (hsymm _ _ h0) h1
    · simp only [decide_eq_true_eq, h0, h1, ↓reduceIte, Fin.zero_ne_one]
      cases hv : G.struct.interp 0 ![t 0, t 1]
      · exact (h1 (htrans _ _ _ h0 hv)).elim
      · rfl
    · simp only [decide_eq_true_eq, h0, h1, ↓reduceIte, Fin.zero_ne_one.symm]
      cases hv : G.struct.interp 0 ![t 0, t 1]
      · exact (h0 (htrans _ _ _ h1 (hsymm _ _ hv))).elim
      · rfl
    · simp only [decide_eq_true_eq, h0, h1, ↓reduceIte]
      rcases htwo v₀ (t 0) (t 1) with ha | hb | hc
      · exact (h0 ha).elim
      · exact hb
      · exact (h1 hc).elim
  · have hinj : Injective fun k : ℕ ↦ dirCycleEmpty (2 * k + 3) := fun k₁ k₂ h ↦ by
      have := congrArg FinRelStruct.numVerts h; dsimp [dirCycleEmpty] at this; omega
    exact (Set.infinite_range_of_injective hinj).mono
      (Set.range_subset_iff.mpr dirCycleEmpty_odd_mem_obsInclEmpty)

/-- **Source note counterexample for Propositions 6.7 (`∅`), 6.10, 6.13, and Corollary 6.11 without
the `Obs_∅^→(H)` duality-set assumption (`mpartition_arxiv.tex:932,1006,1029,1061`)**: on the
nontrivial `2`-vertex bipartite `⋆`-graph `H_bip` (`E(0,0) = E(1,1) = 0`, `E(0,1) = E(1,0) = ⋆`),
`Obs_∅^→(H_bip) = ∅` is finite (every `G ∉ MP_∅(H_bip)` contains an odd undirected cycle of
`1`-edges and hence an incidence cycle, ruled out by Proposition 6.15), yet `MP_∅(H_bip)` does not
have finite duality and both `Obs_∅^⊂(H_bip)` and `Obs_⋆^→(H_bip)` are infinite! -/
theorem obsHomEmpty_empty_counterexample :
    ∃ H : FinRelStruct FinSignature.dirGraphSig PosetStar,
      IsNontrivialTarget H ∧
      ObsHomEmpty (liftStarToEmpty H) = ∅ ∧
      (ObsHomEmpty (liftStarToEmpty H)).Finite ∧
      ¬ HasFiniteDualityEmpty (liftStarToEmpty H) ∧
      (ObsInclEmpty (liftStarToEmpty H)).Infinite ∧
      (ObsHomStar H).Infinite := by
  let H : FinRelStruct FinSignature.dirGraphSig PosetStar :=
    { numVerts := 2
      struct := { interp := fun _ t ↦ if t 0 = t 1 then .zero else .star } }
  have hnt : IsNontrivialTarget H := by
    rintro ⟨x, hx⟩; have := hx 0; simp [H] at this
  -- `G → liftStarToEmpty H` iff the relation `1 ≤ E^G(u, v)` is `2`-colorable!
  have h2col : ∀ G : FinRelStruct FinSignature.dirGraphSig PosetEmpty,
      Nonempty (G.struct.Hom (liftStarToEmpty H).struct) ↔
        ∃ c : Fin G.numVerts → Fin 2, ∀ u v : Fin G.numVerts,
          (.one : PosetEmpty) ≤ G.struct.interp 0 ![u, v] → c u ≠ c v := by
    intro G
    refine ⟨fun ⟨f⟩ ↦ ⟨f, fun u v huv heq ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, fun r t ↦ ?_⟩⟩⟩
    · have hle : PosetEmpty.one ≤
          posetStarEmbedEmpty (if f u = f v then .zero else .star) :=
        huv.trans (f.map_rel 0 ![u, v])
      simp only [heq, ↓reduceIte] at hle; cases hle
    · obtain rfl : r = 0 := Fin.eq_zero r
      have ht : t = ![t 0, t 1] := by ext s; fin_cases s <;> rfl
      rw [ht]
      change G.struct.interp 0 ![t 0, t 1] ≤ posetStarEmbedEmpty (if c (t 0) =
        c (t 1) then .zero else .star)
      split_ifs with heq
      · have hn1 : ¬ (.one : PosetEmpty) ≤ G.struct.interp 0 ![t 0, t 1] :=
          fun h1 ↦ hc (t 0) (t 1) h1 heq
        cases hv : G.struct.interp 0 ![t 0, t 1]
        · exact bot_le
        · exact le_rfl
        · exact (hn1 (hv ▸ le_rfl)).elim
        · exact (hn1 (hv ▸ le_top)).elim
      · exact le_top
  -- If `toCSP G` has no incidence cycle, then its `R_{0,1}` (`1 ≤ E^G`) graph is a simple forest,
  -- hence `2`-colorable!
  have hforest_2col : ∀ (n : ℕ), ∀ G : FinRelStruct FinSignature.dirGraphSig PosetEmpty,
      G.numVerts = n → ¬ (toCSP G).struct.HasCycle →
      Nonempty (G.struct.Hom (liftStarToEmpty H).struct) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hGn hacyc
      rw [h2col]
      by_cases hn0 : n = 0
      · exact ⟨fun v ↦ (Nat.not_lt_zero v.1 (hn0 ▸ hGn ▸ v.2)).elim,
          fun u ↦ (Nat.not_lt_zero u.1 (hn0 ▸ hGn ▸ u.2)).elim⟩
      let adj (u v : Fin G.numVerts) : Prop :=
        (.one : PosetEmpty) ≤ G.struct.interp 0 ![u, v] ∨
        (.one : PosetEmpty) ≤ G.struct.interp 0 ![v, u]
      have hirrefl : ∀ u, ¬ adj u u := by
        rintro u (hu | hu) <;> {
          refine hacyc ⟨1, (RelStruct.hasIncidenceCycle_one_iff _).mpr ?_⟩
          refine ⟨cspSym1 0, ![u, u], (toCSP_interp_sym1_iff G 0 ![u, u]).mpr hu, fun hinj ↦ ?_⟩
          let i0 : Fin ((cspSig FinSignature.dirGraphSig).arity (cspSym1 0)) := ⟨0, by decide⟩
          let i1 : Fin ((cspSig FinSignature.dirGraphSig).arity (cspSym1 0)) := ⟨1, by decide⟩
          have h01_eq : i0 = i1 := hinj rfl
          exact absurd (congrArg Fin.val h01_eq) (by decide) }
      have hno_both : ∀ u v, (.one : PosetEmpty) ≤ G.struct.interp 0 ![u, v] →
          ¬ (.one : PosetEmpty) ≤ G.struct.interp 0 ![v, u] := by
        intro u v huv hvu
        have hne : u ≠ v := fun e ↦ hirrefl u (Or.inl (e ▸ huv))
        refine hacyc ⟨2, (RelStruct.hasIncidenceCycle_iff_of_two_le _ (by decide)).mpr ?_⟩
        let e : Fin 2 → (toCSP G).struct.Hyperedge := fun i ↦
          if i = 0 then ⟨cspSym1 0, ![u, v], (toCSP_interp_sym1_iff G 0 ![u, v]).mpr huv⟩
          else ⟨cspSym1 0, ![v, u], (toCSP_interp_sym1_iff G 0 ![v, u]).mpr hvu⟩
        refine ⟨![u, v], e, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
          fun i j h ↦ ?_, fun j ↦ ?_⟩
        · by_cases hi : i = 0 <;> by_cases hj : j = 0
          · exact hi.trans hj.symm
          · simp only [e, hi, hj, ↓reduceIte] at h
            injection h with _ hh
            exact (hne (congrFun hh 0)).elim
          · simp only [e, hi, hj, ↓reduceIte] at h
            injection h with _ hh
            exact (hne (congrFun hh 0).symm).elim
          · omega
        · by_cases hj : j = 0
          · subst hj; exact ⟨⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩
          · have hj1 : j = 1 := by omega
            subst hj1; exact ⟨⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩
      -- Find a vertex `w` of `adj`-degree `≤ 1` (if every vertex had degree `≥ 2`, a maximal simple
      -- `adj`-path would close into an incidence cycle of length `≥ 3`!).
      have hleaf : ∃ w : Fin G.numVerts, ∀ y₁ y₂ : Fin G.numVerts,
          adj w y₁ → adj w y₂ → y₁ = y₂ := by
        classical
        by_contra hmin2
        push Not at hmin2
        -- Build an injective list `[x_0, ..., x_k]` with `adj x_i x_{i+1}` of maximum length.
        let isPath (ls : List (Fin G.numVerts)) : Prop :=
          ls ≠ [] ∧ ls.Nodup ∧ ∀ i : ℕ, (hi : i + 1 < ls.length) → adj ls[i] ls[i + 1]
        have hbd : ∀ ls, isPath ls → ls.length ≤ n := fun ls ⟨_, hnd, _⟩ ↦ by
          simpa [hGn] using hnd.length_le_card
        have hex : ∃ k : ℕ, k ≤ n ∧ ∃ ls, isPath ls ∧ ls.length = k :=
          ⟨1, by omega, [⟨0, by omega⟩], ⟨by simp, by simp, fun i hi ↦ by simp at hi⟩, rfl⟩
        let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ ∃ ls, isPath ls ∧ ls.length = k
        have hSne : S.Nonempty :=
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            [⟨0, by omega⟩], ⟨by simp, by simp, fun _ hi ↦ by simp at hi⟩, rfl⟩⟩
        let k := S.max' hSne
        obtain ⟨_, ls, ⟨hls_ne, hls_nd, hls_adj⟩, hls_len0⟩ :=
          Finset.mem_filter.mp (S.max'_mem hSne)
        have hls_len : ls.length = k := hls_len0
        have hk1 : 1 ≤ k := by rw [← hls_len]; exact List.length_pos_of_ne_nil hls_ne
        let last := ls[k - 1]'(by omega)
        obtain ⟨y₁, y₂, hy₁, hy₂, hyne⟩ := hmin2 last
        have hmem_of_adj : ∀ y, adj last y → y ∈ ls := by
          intro y hy
          by_contra hyn
          let ls' := ls ++ [y]
          have hpath' : isPath ls' := by
            refine ⟨by simp [ls'],
              hls_nd.append (by simp) fun a ha hb ↦ hyn ((List.mem_singleton.mp hb) ▸ ha),
              fun i hi ↦ ?_⟩
            simp only [ls', List.length_append, List.length_singleton, hls_len] at hi
            by_cases hlt : i + 1 < k
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              exact hls_adj i (by omega)
            · have hik : i = k - 1 := by omega
              subst hik
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simpa [hls_len, last] using hy
          have hk' : k + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by
              have hbd' := hbd ls' hpath'
              simp only [ls', List.length_append, List.length_singleton, hls_len] at hbd'
              omega),
             ls', hpath', by simp [ls', hls_len]⟩
          exact absurd (S.le_max' (k + 1) hk') (by omega)
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (hmem_of_adj y₁ hy₁)
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp (hmem_of_adj y₂ hy₂)
        have hne_prev : ∃ idx : ℕ, ∃ hidx : idx < ls.length, idx + 2 < k ∧ adj last ls[idx] := by
          have hi1_ne : i₁ ≠ k - 1 := fun e ↦ hirrefl last (by subst e; exact hy₁)
          have hi2_ne : i₂ ≠ k - 1 := fun e ↦ hirrefl last (by subst e; exact hy₂)
          have hi12 : i₁ ≠ i₂ := fun e ↦ hyne (by subst e; rfl)
          by_cases h1 : i₁ + 2 < k
          · exact ⟨i₁, hi₁, h1, hy₁⟩
          · exact ⟨i₂, hi₂, by omega, hy₂⟩
        obtain ⟨idx, hidx, hgap, hclose⟩ := hne_prev
        let m := k - idx
        have hm3 : 3 ≤ m := by omega
        refine hacyc ⟨m, (RelStruct.hasIncidenceCycle_iff_of_two_le _ (by omega)).mpr ?_⟩
        let x (j : Fin m) : Fin G.numVerts := ls[idx + j.1]'(by omega)
        have hx_inj : Injective x := fun j₁ j₂ h ↦ by
          have := (hls_nd.getElem_inj_iff).mp h; ext; omega
        have hx_adj : ∀ j : Fin m, adj (x j) (x (RelStruct.cycleNext j)) := by
          intro j
          by_cases hlt : j.1 + 1 < m
          · have hcn : (RelStruct.cycleNext j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlt
            have h1 : x (RelStruct.cycleNext j) = ls[(idx + j.1) + 1]'(by omega) := by
              simp only [x, hcn, add_assoc]
            rw [h1]
            exact hls_adj (idx + j.1) (by omega)
          · have hlast_j : idx + j.1 = k - 1 := by omega
            have hcn0 : (RelStruct.cycleNext j).1 = 0 := by
              rw [RelStruct.cycleNext_val]
              have : j.1 + 1 = m := by omega
              simp [this]
            have h0 : x j = last := by simp only [x, last, hlast_j]
            have h1 : x (RelStruct.cycleNext j) = ls[idx] := by
              simp only [x, hcn0, add_zero]
            rw [h0, h1]
            exact hclose
        let mkEdge (u v : Fin G.numVerts) (huv : adj u v) : (toCSP G).struct.Hyperedge :=
          if h : (.one : PosetEmpty) ≤ G.struct.interp 0 ![u, v] then
            ⟨cspSym1 0, ![u, v], (toCSP_interp_sym1_iff G 0 ![u, v]).mpr h⟩
          else
            ⟨cspSym1 0, ![v, u], (toCSP_interp_sym1_iff G 0 ![v, u]).mpr (huv.resolve_left h)⟩
        refine ⟨x, fun j ↦ mkEdge (x j) (x (RelStruct.cycleNext j)) (hx_adj j), hx_inj,
          fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
        · have hpair : ({x j₁, x (RelStruct.cycleNext j₁)} : Set _) =
              {x j₂, x (RelStruct.cycleNext j₂)} := by
            have hr : Set.range (mkEdge (x j₁) (x (RelStruct.cycleNext j₁)) (hx_adj j₁)).tuple =
                Set.range (mkEdge (x j₂) (x (RelStruct.cycleNext j₂)) (hx_adj j₂)).tuple :=
              congrArg (fun e ↦ Set.range e.tuple) heq
            have hrng : ∀ a b : Fin G.numVerts, Set.range (![a, b] : Fin 2 → _) = {a, b} := by
              intro a b; ext z; simp [or_comm]
            dsimp only [mkEdge] at hr
            by_cases h1 : (.one : PosetEmpty) ≤
                G.struct.interp 0 ![x j₁, x (RelStruct.cycleNext j₁)] <;>
              by_cases h2 : (.one : PosetEmpty) ≤
                G.struct.interp 0 ![x j₂, x (RelStruct.cycleNext j₂)]
            · rw [dite_eq_left h1, dite_eq_left h2] at hr
              change Set.range (![x j₁, x (RelStruct.cycleNext j₁)] : Fin 2 → _) =
                Set.range (![x j₂, x (RelStruct.cycleNext j₂)] : Fin 2 → _) at hr
              rwa [hrng, hrng] at hr
            · rw [dite_eq_left h1, dite_eq_right h2] at hr
              change Set.range (![x j₁, x (RelStruct.cycleNext j₁)] : Fin 2 → _) =
                Set.range (![x (RelStruct.cycleNext j₂), x j₂] : Fin 2 → _) at hr
              rw [hrng, hrng, Set.pair_comm (x (RelStruct.cycleNext j₂))] at hr; exact hr
            · rw [dite_eq_right h1, dite_eq_left h2] at hr
              change Set.range (![x (RelStruct.cycleNext j₁), x j₁] : Fin 2 → _) =
                Set.range (![x j₂, x (RelStruct.cycleNext j₂)] : Fin 2 → _) at hr
              rw [hrng, hrng, Set.pair_comm (x (RelStruct.cycleNext j₁))] at hr; exact hr
            · rw [dite_eq_right h1, dite_eq_right h2] at hr
              change Set.range (![x (RelStruct.cycleNext j₁), x j₁] : Fin 2 → _) =
                Set.range (![x (RelStruct.cycleNext j₂), x j₂] : Fin 2 → _) at hr
              rw [hrng, hrng, Set.pair_comm (x (RelStruct.cycleNext j₁)),
                Set.pair_comm (x (RelStruct.cycleNext j₂))] at hr; exact hr
          have hmem1 : x j₁ ∈ ({x j₂, x (RelStruct.cycleNext j₂)} : Set _) :=
            hpair ▸ Set.mem_insert _ _
          have hmem2 : x (RelStruct.cycleNext j₁) ∈
              ({x j₂, x (RelStruct.cycleNext j₂)} : Set _) :=
            hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
          rcases hmem1 with h1 | h1
          · exact hx_inj h1
          · have hj1 := hx_inj h1
            rcases hmem2 with h2 | h2
            · have hj2 := hx_inj h2
              -- `j₁ = next j₂` and `next j₁ = j₂` implies `m = 2`, contradicting `m ≥ 3`!
              have v1 := congrArg Fin.val hj1
              have v2 := congrArg Fin.val hj2
              simp only [RelStruct.cycleNext_val] at v1 v2
              by_cases a1 : j₁.1 + 1 < m <;> by_cases a2 : j₂.1 + 1 < m
              · rw [Nat.mod_eq_of_lt a1] at v2; rw [Nat.mod_eq_of_lt a2] at v1; omega
              · have : j₂.1 + 1 = m := by omega
                rw [this, Nat.mod_self] at v1; rw [Nat.mod_eq_of_lt a1] at v2; omega
              · have : j₁.1 + 1 = m := by omega
                rw [this, Nat.mod_self] at v2; rw [Nat.mod_eq_of_lt a2] at v1; omega
              · omega
            · exact (RelStruct.cycleNext_ne_self (by omega) j₁ (hx_inj (h1.trans
              h2.symm)).symm).elim
        · dsimp only [mkEdge]
          by_cases h : (.one : PosetEmpty) ≤
              G.struct.interp 0 ![x j, x (RelStruct.cycleNext j)]
          · rw [dite_eq_left h]; exact ⟨⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩
          · rw [dite_eq_right h]; exact ⟨⟨(1 : Fin 2), rfl⟩, ⟨(0 : Fin 2), rfl⟩⟩
      obtain ⟨w, hw⟩ := hleaf
      let Gw := finDeleteVertex G w
      have hGw_acyc : ¬ (toCSP Gw).struct.HasCycle := by
        rintro ⟨m, hm⟩
        have hemb := finDeleteVertexEmbed G w
        exact hacyc ⟨m, hm.of_injective_hom (homEquivToCSP Gw G hemb.toHom) hemb.injective⟩
      have hGw_n : Gw.numVerts = n - 1 := by rw [← hGn]; rfl
      obtain ⟨cw, hcw⟩ := (h2col Gw).mp
        (ih (n - 1) (by omega) Gw hGw_n hGw_acyc)
      have hiso := finDeleteVertexIso G w
      let cDel (x : {x : Fin G.numVerts // x ≠ w}) : Fin 2 := cw (hiso.symm x)
      have hcDel : ∀ x y : {x : Fin G.numVerts // x ≠ w},
          (.one : PosetEmpty) ≤ G.struct.interp 0 ![x.1, y.1] → cDel x ≠ cDel y := by
        intro x y hxy
        have heq : Gw.struct.interp 0 ![hiso.symm x, hiso.symm y] =
            G.struct.interp 0 ![x.1, y.1] := by
          have h1 : hiso.symm ∘ ![x, y] = ![hiso.symm x, hiso.symm y] :=
            funext fun s ↦ by fin_cases s <;> rfl
          have h2 : Subtype.val ∘ ![x, y] = ![x.1, y.1] :=
            funext fun s ↦ by fin_cases s <;> rfl
          have hm := (hiso.symm.map_rel' 0 ![x, y]).symm
          change Gw.struct.interp 0 (hiso.symm ∘ ![x, y]) =
            G.struct.interp 0 (Subtype.val ∘ ![x, y]) at hm
          rwa [h1, h2] at hm
        exact hcw _ _ (heq ▸ hxy)
      -- Choose `w`'s color opposite to its unique (if any) `adj`-neighbor!
      classical
      let c (x : Fin G.numVerts) : Fin 2 :=
        if hxw : x = w then
          if hnb : ∃ y : {y : Fin G.numVerts // y ≠ w}, adj w y.1 then 1 - cDel hnb.choose
          else 0
        else cDel ⟨x, hxw⟩
      refine ⟨c, fun u v huv ↦ ?_⟩
      have hne_uv : u ≠ v := fun e ↦ hirrefl u (Or.inl (e ▸ huv))
      by_cases hu : u = w
      · subst hu
        have hv : v ≠ u := hne_uv.symm
        have hnb : ∃ y : {y : Fin G.numVerts // y ≠ u}, adj u y.1 := ⟨⟨v, hv⟩, Or.inl huv⟩
        have hyeq : hnb.choose = ⟨v, hv⟩ := Subtype.ext (hw _ _ hnb.choose_spec (Or.inl huv))
        simp only [c, ↓reduceDIte, hnb, hyeq, hv]
        generalize cDel ⟨v, hv⟩ = b; fin_cases b <;> decide
      · by_cases hv : v = w
        · subst hv
          have hnb : ∃ y : {y : Fin G.numVerts // y ≠ v}, adj v y.1 := ⟨⟨u, hu⟩, Or.inr huv⟩
          have hyeq : hnb.choose = ⟨u, hu⟩ := Subtype.ext (hw _ _ hnb.choose_spec (Or.inr huv))
          simp only [c, hu, ↓reduceDIte, hnb, hyeq]
          generalize cDel ⟨u, hu⟩ = b; fin_cases b <;> decide
        · simp only [c, hu, hv, ↓reduceDIte]
          exact hcDel ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hempty : ObsHomEmpty (liftStarToEmpty H) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦
      hG.2.1 (hforest_2col G.numVerts G rfl (prop_nocycle hG))
  -- Odd directed `01`-cycles (and `∅`-cycles) give infinitely many obstructions in `ObsInclEmpty`
  -- and `ObsHomStar`!
  have hcyc_incl : ∀ k : ℕ, dirCycleEmpty (2 * k + 3) ∈ ObsInclEmpty (liftStarToEmpty H) := by
    intro k
    obtain ⟨hno, hdel⟩ := dirCycleEmpty_odd_mem_obsInclEmpty k
    have hK2_to_H : (lift01ToEmpty cliqueK2).struct.Hom (liftStarToEmpty H).struct :=
      ⟨id, fun r t ↦ by
        obtain rfl : r = 0 := Fin.eq_zero r
        change poset01EmbedEmpty (if t 0 = t 1 then .zero else .one) ≤
          posetStarEmbedEmpty (if t 0 = t 1 then .zero else .star)
        split_ifs <;> decide⟩
    refine ⟨?_, fun v ↦ let ⟨f⟩ := hdel v; ⟨hK2_to_H.comp f⟩⟩
    intro hh
    obtain ⟨c, hc⟩ := (h2col _).mp hh
    refine hno ⟨⟨c, fun r (t : Fin 2 → Fin (2 * k + 3)) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    change (if 2 * k + 3 > 0 ∧ (t 0).1 + 1 ≡ (t 1).1 [MOD (2 * k + 3)] then
        PosetEmpty.one else .empty) ≤
      poset01EmbedEmpty (if c (t 0) = c (t 1) then .zero else .one)
    split_ifs with h1 h2
    · have hle : (.one : PosetEmpty) ≤ (dirCycleEmpty (2 * k + 3)).struct.interp 0 ![t 0, t 1] := by
        change PosetEmpty.one ≤
          if 2 * k + 3 > 0 ∧ (t 0).1 + 1 ≡ (t 1).1 [MOD (2 * k + 3)] then .one else .empty
        rw [ite_eq_left h1]
      exact (hc (t 0) (t 1) hle h2).elim
    · exact le_rfl
    · exact bot_le
    · exact bot_le
  let odd01 (k : ℕ) : FinRelStruct FinSignature.dirGraphSig Poset01 :=
    { numVerts := 2 * k + 3
      struct :=
        { interp := fun _ t ↦
            if (t 0).1 + 1 ≡ (t 1).1 [MOD (2 * k + 3)] then .one else .zero } }
  have hodd01_incl : ∀ k : ℕ, odd01 k ∈ ObsIncl01 H := by
    intro k
    obtain ⟨hno, hdel⟩ := hcyc_incl k
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro ⟨f⟩
      refine hno ⟨(f.mapVal posetStarEmbedEmpty.toOrderHom).comp ⟨id, fun r t ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      change (dirCycleEmpty (2 * k + 3)).struct.interp 0 t ≤
        poset01EmbedEmpty ((odd01 k).struct.interp 0 t)
      dsimp [dirCycleEmpty, odd01]
      split_ifs with h1 h2
      · rfl
      · exact (h2 h1.2).elim
      · exact bot_le
      · exact bot_le
    · obtain ⟨f⟩ := hdel v
      refine ⟨⟨f, fun r t ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      change poset01EmbedStar ((odd01 k).struct.interp 0 (Subtype.val ∘ t)) ≤
        if f (t 0) = f (t 1) then .zero else .star
      split_ifs with heq
      · have hnot : ¬ ((t 0).1.1 + 1 ≡ (t 1).1.1 [MOD (2 * k + 3)]) := by
          intro hmod
          have hrel : (if 2 * k + 3 > 0 ∧ (t 0).1.1 + 1 ≡ (t 1).1.1 [MOD (2 * k + 3)] then
              PosetEmpty.one else .empty) ≤
            posetStarEmbedEmpty (if f (t 0) = f (t 1) then .zero else .star) := f.map_rel 0 t
          rw [ite_eq_left ⟨Nat.succ_pos _, hmod⟩, ite_eq_left heq] at hrel
          cases hrel
        change poset01EmbedStar (if (t 0).1.1 + 1 ≡ (t 1).1.1 [MOD (2 * k + 3)] then
          Poset01.one else .zero) ≤ .zero
        rw [ite_eq_right hnot]; exact le_rfl
      · exact le_top
  have hinf_empty : (ObsInclEmpty (liftStarToEmpty H)).Infinite :=
    (Set.infinite_range_of_injective (f := fun k ↦ dirCycleEmpty (2 * k + 3)) fun k₁ k₂ h ↦ by
      have hv : 2 * k₁ + 3 = 2 * k₂ + 3 := congrArg FinRelStruct.numVerts h
      omega).mono (Set.range_subset_iff.mpr hcyc_incl)
  have hinf_01 : (ObsHom01 H).Infinite := by
    rw [← prop_homimpliesinclusion H]
    exact (Set.infinite_range_of_injective (f := odd01) fun k₁ k₂ h ↦ by
      have hv : 2 * k₁ + 3 = 2 * k₂ + 3 := congrArg FinRelStruct.numVerts h
      omega).mono (Set.range_subset_iff.mpr hodd01_incl)
  have hinf_star : (ObsHomStar H).Infinite := by
    rw [prop_hommin_star_01 (fun _ ↦ le_rfl) H]
    exact hinf_01.image ((subposetLift poset01EmbedStar).injective.injOn)
  have hno_fd : ¬ HasFiniteDualityEmpty (liftStarToEmpty H) := by
    intro hfd
    obtain ⟨_, hdual⟩ :=
      (hasFiniteDuality_iff_obsHom_finite_and_isDualitySet _ (liftStarToEmpty H)).mp hfd
    have hno0 := (hcyc_incl 0).1
    obtain ⟨A, hA, _⟩ := (hdual _).mp hno0
    have hA' : A ∈ ObsHomEmpty (liftStarToEmpty H) := hA
    rw [hempty] at hA'; exact hA'
  exact ⟨H, hnt, hempty, by simp [hempty], hno_fd, hinf_empty, hinf_star⟩

end Papers.arxiv_2107_13809
