module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Magaud, "Integrating an Automated
   Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant", arXiv:2107.05493,
   https://arxiv.org/abs/2107.05493, DOI: https://doi.org/10.4204/EPTCS.336.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05493.BipSaturation
public import Papers.arxiv_2107_05493.SyntheticEquivalence

import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Defs

/-!
# Paper Example Lemmas (`ex2`, `LABC`, `LB`, `LAC`), `Bip` Certification, and Non-Vacuity

This module formalizes every concrete theorem and generated lemma from Figures 1–2,
Sections 3–4, and Appendix B (`main.tex:138-169, 226-263, 290-332, 452-511`) of
Nicolas Magaud, *Integrating an Automated Prover for Projective Geometry as a New Tactic in
the Coq Proof Assistant* (`arXiv:2107.05493`, PxTP 2021), together with concrete
intended-domain joint non-vacuity witnesses in `PG(3, ℚ)` and `PG(3, 𝔽₂)`.

## Main definitions

- `Papers.arxiv_2107_05493.ex2Goal`: exact 4-hypothesis Coq goal `Lemma ex2` from Fig. 2
  left (`main.tex:229-236`).
- `Papers.arxiv_2107_05493.labcProblem`, `lbProblem`, `lacProblem`: exact canonicalized
  `Bip` statements `LABC`, `LB`, `LAC` from Section 4 and Appendix B
  (`main.tex:300-305, 467-484`).

## Main results

- `Papers.arxiv_2107_05493.ex2` and `labc`: direct generalized theorems on any `ListMatroid`
  (noting `rk [C, D] = 2` is not required for the deduction).
- `Papers.arxiv_2107_05493.lb`: direct generalized `LB` (`S.rk [B] = 1`).
- `Papers.arxiv_2107_05493.labcProblem_valid`, `lbProblem_valid`, `lacProblem_valid`:
  validity of the verbatim 4-hypothesis generated lemmas `LABC`, `LB`, `LAC`.
- `Papers.arxiv_2107_05493.ex2Goal_valid_via_solve_using`: derivation of `ex2Goal` from
  `LABC` via `solve_using_sound` (`main.tex:321-324`).
- `Papers.arxiv_2107_05493.bipProverCertifies_labc_two`,
  `bipProverCertifies_labc_saturate`, `ex2Goal_valid_via_bip`: verification that the `Bip`
  rank-interval saturation engine mechanically certifies `LABC` and `ex2` in 2 passes.
- `Papers.arxiv_2107_05493.ex2_nonvacuity_projSpace3D`, `ex2_nonvacuity_rat`,
  `ex2_nonvacuity_zmod2`, `desargues_3d_nonvacuity_projSpace3D`: non-degenerate geometric
  witnesses in `PG(3, K)` (`K = ℚ`, `ZMod 2`, and arbitrary division rings `K`).
-/

public section

open Submodule
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2107_05493

/-! ### 1. Direct Paper Lemmas (`ex2`, `LABC`, `LB`) -/

section DirectLemmas

variable {Point : Type*}

/-- Step `HABCm2` of `pprove_ex2.v` (`main.tex:488-502`): `rk [A, B, C] ≥ 2` deduced from
`rk [A, C] = 2` using `rule_5`. -/
theorem labc_ge_two (M : ListMatroid Point) (A B C : Point) (hAC : M.rk [A, C] = 2) :
    2 ≤ M.rk [A, B, C] :=
  rule_5 M [A, C] [A, B, C] 2 2 (le_of_eq hAC.symm) le_rfl (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)

/-- Direct rank-space formalization of `Lemma LABC` (`main.tex:300-305, 481-510`), following the
step-by-step structure of `pprove_ex2.v` (`HABCm2` via `rule_5`, `HABCm3` via submodularity,
`HABCM` via `matroid1_b`). Stated in sharpest form on any `ListMatroid` (without the
mathematically redundant hypothesis `rk [C, D] = 2`). -/
theorem labc (M : ListMatroid Point) (A B C D : Point)
    (hAC : M.rk [A, C] = 2)
    (hABD : M.rk [A, B, D] = 3)
    (hACD : M.rk [A, C, D] = 2) :
    M.rk [A, B, C] = 3 := by
  classical
  -- Step 1 (`HABCm3`, `main.tex:503`): `rk [A, B, C] ≥ 3` via monotonicity + submodularity.
  have hABCD_ge : 3 ≤ M.rk ([A, B, C] ++ [A, C, D]) :=
    rule_5 M [A, B, D] ([A, B, C] ++ [A, C, D]) 3 3 (le_of_eq hABD.symm) le_rfl (by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto)
  have hInter_ge : 2 ≤ M.rk (listInter [A, B, C] [A, C, D]) :=
    rule_5 M [A, C] (listInter [A, B, C] [A, C, D]) 2 2 (le_of_eq hAC.symm) le_rfl (by
      intro x hx
      simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto)
  have hABCm3 : 3 ≤ M.rk [A, B, C] := by
    have hsub := rule_submod_min M [A, B, C] [A, C, D] (listInter [A, B, C] [A, C, D]) 3 2 2
      (fun _ ↦ mem_listInter) hABCD_ge hInter_ge (le_of_eq hACD)
    omega
  -- Step 2 (`HABCM`, `main.tex:505-509`): `rk [A, B, C] ≤ 3` by `matroid1_b`.
  have hABCM : M.rk [A, B, C] ≤ 3 := M.matroid1_b [A, B, C]
  omega

/-- Direct rank-space formalization of `Lemma ex2` (Fig. 2 left, `main.tex:229-236`), proved by
reordering points via `rk_compat` and applying `labc` (`main.tex:311-324`). Stated in sharpest
form on any `ListMatroid` (without the redundant hypothesis `rk [C, D] = 2`). -/
theorem ex2 (M : ListMatroid Point) (A B C D : Point)
    (hADB : M.rk [A, D, B] = 3)
    (hACD : M.rk [A, C, D] = 2)
    (hCA : M.rk [C, A] = 2) :
    M.rk [A, C, B] = 3 := by
  have hAC : M.rk [A, C] = 2 := by
    rw [M.rk_eq_of_mem_iff (Y := [C, A]) fun x ↦ by simp; tauto]
    exact hCA
  have hABD : M.rk [A, B, D] = 3 := by
    rw [M.rk_eq_of_mem_iff (Y := [A, D, B]) fun x ↦ by simp; tauto]
    exact hADB
  rw [M.rk_eq_of_mem_iff (Y := [A, B, C]) fun x ↦ by simp; tauto]
  exact labc M A B C D hAC hABD hACD

/-- Direct formalization of intermediate `Lemma LB` (`main.tex:467-470`): every point `B` has
exact singleton rank `1`. -/
theorem lb (S : ProjectiveRankSpace3D Point) (B : Point) : S.rk [B] = 1 :=
  S.rk_singleton_eq_one B

end DirectLemmas

/-! ### 2. Verbatim 4-Hypothesis Coq/Bip Goals and Automated Certification -/

section ConcreteProblems

/-- Verbatim 4-hypothesis Coq goal `Lemma ex2` from Fig. 2 left (`main.tex:229-236`), with
variables `0 ↦ A`, `1 ↦ B`, `2 ↦ C`, `3 ↦ D`. -/
def ex2Goal (Point : Type*) : CoqRankGoal Point 4 where
  extraDomain := Set.univ
  rankHyps :=
    [⟨[0, 3, 1], 3⟩, ⟨[0, 2, 3], 2⟩, ⟨[2, 0], 2⟩, ⟨[2, 3], 2⟩]
  concl := ⟨[0, 2, 1], 3⟩

/-- Verbatim 4-hypothesis canonicalized `Bip` problem for `Lemma LABC` (`main.tex:300-305,
481-484`) and Fig. 2 right (`main.tex:240-258`). -/
def labcProblem : BipProblem 4 where
  hyps :=
    [⟨{0, 2}, 2⟩, ⟨{0, 1, 3}, 3⟩, ⟨{2, 3}, 2⟩, ⟨{0, 2, 3}, 2⟩]
  concl := ⟨{0, 1, 2}, 3⟩

/-- Verbatim 4-hypothesis intermediate lemma `LB` from `pprove_ex2.v` (`main.tex:467-470`). -/
def lbProblem : BipProblem 4 where
  hyps := labcProblem.hyps
  concl := ⟨{1}, 1⟩

/-- Verbatim 4-hypothesis intermediate lemma `LAC` from `pprove_ex2.v` (`main.tex:473-476`). -/
def lacProblem : BipProblem 4 where
  hyps := labcProblem.hyps
  concl := ⟨{0, 2}, 2⟩

/-- `Lemma LB` (`main.tex:467-470`) is valid in every 3D projective rank space. -/
theorem lbProblem_valid {Point : Type*} (S : ProjectiveRankSpace3D Point) :
    lbProblem.Valid S.toListMatroid := by
  rw [BipProblem.valid_iff]
  intro env _
  change S.toListMatroid.rk ((canonicalList ({1} : Finset (Fin 4))).map env) = 1
  rw [rk_map_canonicalList_eq S.toListMatroid env (pts := [1]) (by decide)]
  exact S.rk_singleton_eq_one (env 1)

/-- `Lemma LAC` (`main.tex:473-476`) is valid in every list matroid. -/
theorem lacProblem_valid {Point : Type*} (M : ListMatroid Point) :
    lacProblem.Valid M := by
  rw [BipProblem.valid_iff]
  intro env hhyps
  rw [BipProblem.satisfiesHyps_iff] at hhyps
  exact hhyps ⟨{0, 2}, 2⟩ (by simp [lacProblem, labcProblem])

/-- `Lemma LABC` (`main.tex:300-305, 481-484`) is valid in every list matroid. -/
theorem labcProblem_valid {Point : Type*} (M : ListMatroid Point) :
    labcProblem.Valid M := by
  rw [BipProblem.valid_iff]
  intro env hhyps
  rw [BipProblem.satisfiesHyps_iff] at hhyps
  have hAC : M.rk [env 0, env 2] = 2 := by
    have h := hhyps ⟨{0, 2}, 2⟩ (by simp [labcProblem])
    rw [rk_map_canonicalList_eq M env (pts := [0, 2]) (by decide)] at h
    exact h
  have hABD : M.rk [env 0, env 1, env 3] = 3 := by
    have h := hhyps ⟨{0, 1, 3}, 3⟩ (by simp [labcProblem])
    rw [rk_map_canonicalList_eq M env (pts := [0, 1, 3]) (by decide)] at h
    exact h
  have hACD : M.rk [env 0, env 2, env 3] = 2 := by
    have h := hhyps ⟨{0, 2, 3}, 2⟩ (by simp [labcProblem])
    rw [rk_map_canonicalList_eq M env (pts := [0, 2, 3]) (by decide)] at h
    exact h
  change M.rk ((canonicalList ({0, 1, 2} : Finset (Fin 4))).map env) = 3
  rw [rk_map_canonicalList_eq M env (pts := [0, 1, 2]) (by decide)]
  exact labc M (env 0) (env 1) (env 2) (env 3) hAC hABD hACD

/-- Formalization of `Require Import pprove_ex2. solve_using LABC.` (`main.tex:321-324`):
validity of `ex2Goal` follows directly from `labcProblem_valid` via `solve_using_sound`. -/
theorem ex2Goal_valid_via_solve_using {Point : Type*} (M : ListMatroid Point) :
    (ex2Goal Point).Valid M := by
  refine solve_using_sound (P := labcProblem) ?_ ?_ rfl (labcProblem_valid M)
  · intro c hc
    simp only [labcProblem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨⟨[2, 0], 2⟩, by simp [ex2Goal], by decide, rfl⟩
    · exact ⟨⟨[0, 3, 1], 3⟩, by simp [ex2Goal], by decide, rfl⟩
    · exact ⟨⟨[2, 3], 2⟩, by simp [ex2Goal], by decide, rfl⟩
    · exact ⟨⟨[0, 2, 3], 2⟩, by simp [ex2Goal], by decide, rfl⟩
  · exact (by decide : ([0, 2, 1] : List (Fin 4)).toFinset = {0, 1, 2})

private lemma bipProverCertifies_two_of_hyps (P : BipProblem 4)
    (hAC : ⟨{0, 2}, 2⟩ ∈ P.hyps)
    (hABD : ⟨{0, 1, 3}, 3⟩ ∈ P.hyps)
    (hACD : ⟨{0, 2, 3}, 2⟩ ∈ P.hyps)
    (hconcl : P.concl = ⟨{0, 1, 2}, 3⟩) :
    bipProverCertifies P 2 = true := by
  let T0 := initTable P
  let T1 := satStep T0
  let T2 := satStep T1
  have hlo_AC0 : 2 ≤ (T0 {0, 2}).lo := le_initTable_lo_of_mem_hyps hAC
  have hlo_ABD0 : 3 ≤ (T0 {0, 1, 3}).lo := le_initTable_lo_of_mem_hyps hABD
  have hhi_ACD0 : (T0 {0, 2, 3}).hi ≤ 2 := initTable_hi_le_of_mem_hyps hACD
  have hhi_ABC0 : (T0 {0, 1, 2}).hi ≤ 3 :=
    (initTable_hi_le_card P {0, 1, 2}).trans (by decide)
  -- Pass 1: monotonicity raises `lo {0, 1, 2, 3}` to at least `3`, while preserving `lo {0, 2}`
  -- and upper bounds on `{0, 2, 3}` and `{0, 1, 2}`.
  have hlo_ABCD1 : 3 ≤ (T1 {0, 1, 2, 3}).lo := by
    have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ {0, 1, 2, 3} := by decide
    have hstep := satStep_lo_ge_mono T0 hsub
    have hmin : 3 ≤ min (T0 {0, 1, 3}).lo 5 := le_min hlo_ABD0 (by omega)
    exact hmin.trans hstep
  have hlo_AC1 : 2 ≤ (T1 {0, 2}).lo := hlo_AC0.trans (satStep_tightens T0 {0, 2}).1
  have hhi_ACD1 : (T1 {0, 2, 3}).hi ≤ 2 := (satStep_tightens T0 {0, 2, 3}).2.trans hhi_ACD0
  have hhi_ABC1 : (T1 {0, 1, 2}).hi ≤ 3 := (satStep_tightens T0 {0, 1, 2}).2.trans hhi_ABC0
  -- Pass 2: submodularity on `{0, 1, 2}` and `{0, 2, 3}` raises `lo {0, 1, 2}` to at least `3`.
  have hlo_ABC2 : 3 ≤ (T2 {0, 1, 2}).lo := by
    have hstep := satStep_lo_ge_submod T1 ({0, 1, 2} : Finset (Fin 4)) ({0, 2, 3} : Finset (Fin 4))
    have hunion : ({0, 1, 2} : Finset (Fin 4)) ∪ {0, 2, 3} = {0, 1, 2, 3} := by decide
    have hinter : ({0, 1, 2} : Finset (Fin 4)) ∩ {0, 2, 3} = {0, 2} := by decide
    rw [hunion, hinter] at hstep
    have hmin : 3 ≤ min ((T1 {0, 1, 2, 3}).lo + (T1 {0, 2}).lo - (T1 {0, 2, 3}).hi) 5 := by omega
    exact hmin.trans hstep
  have hhi_ABC2 : (T2 {0, 1, 2}).hi ≤ 3 := (satStep_tightens T1 {0, 1, 2}).2.trans hhi_ABC1
  refine bipProverCertifies_of_bounds ?_ ?_
  · rw [hconcl]
    exact hlo_ABC2
  · rw [hconcl]
    exact hhi_ABC2

/-- The `Bip` saturation engine certifies `labcProblem` in 2 passes (`main.tex:186-201, 481-510`).
-/
theorem bipProverCertifies_labc_two : bipProverCertifies labcProblem 2 = true :=
  bipProverCertifies_two_of_hyps labcProblem (by simp [labcProblem]) (by simp [labcProblem])
    (by simp [labcProblem]) rfl

/-- Full fixed-point saturation `saturate labcProblem` certifies `labcProblem`. -/
theorem bipProverCertifies_labc_saturate :
    bipProverCertifies labcProblem (tableMeasure (initTable labcProblem)) = true :=
  bipProverCertifies_saturate_of_steps labcProblem 2 bipProverCertifies_labc_two

/-- The `Bip` saturation engine certifies `lbProblem` immediately at initialization (`0` steps). -/
theorem bipProverCertifies_lb_zero : bipProverCertifies lbProblem 0 = true := by
  refine bipProverCertifies_of_bounds ?_ ?_
  · change 1 ≤ (initTable lbProblem {1}).lo
    exact le_initTable_lo_of_nonempty lbProblem (Finset.singleton_nonempty 1)
  · change (initTable lbProblem {1}).hi ≤ 1
    exact (initTable_hi_le_card lbProblem {1}).trans (by decide)

/-- The `Bip` saturation engine certifies `lacProblem` immediately at initialization (`0` steps).
-/
theorem bipProverCertifies_lac_zero : bipProverCertifies lacProblem 0 = true := by
  refine bipProverCertifies_of_bounds ?_ ?_
  · change 2 ≤ (initTable lacProblem {0, 2}).lo
    exact le_initTable_lo_of_mem_hyps (c := ⟨{0, 2}, 2⟩) (by simp [lacProblem, labcProblem])
  · change (initTable lacProblem {0, 2}).hi ≤ 2
    exact initTable_hi_le_of_mem_hyps (c := ⟨{0, 2}, 2⟩) (by simp [lacProblem, labcProblem])

/-- End-to-end automated certification of `ex2Goal` through `translateGoal` + 2-pass `Bip`
saturation (`bip_tactic_sound`, `main.tex:208-332`). -/
theorem ex2Goal_valid_via_bip {Point : Type*} (S : ProjectiveRankSpace3D Point) :
    (ex2Goal Point).Valid S.toListMatroid := by
  refine bip_tactic_sound S 2 ?_
  refine bipProverCertifies_two_of_hyps (translateGoal (ex2Goal Point)) ?_ ?_ ?_ ?_
  · rw [translateGoal_hyps]
    refine List.mem_map.mpr ⟨⟨[2, 0], 2⟩, by simp [ex2Goal], ?_⟩
    exact BipConstraint.ext (by decide) rfl
  · rw [translateGoal_hyps]
    refine List.mem_map.mpr ⟨⟨[0, 3, 1], 3⟩, by simp [ex2Goal], ?_⟩
    exact BipConstraint.ext (by decide) rfl
  · rw [translateGoal_hyps]
    refine List.mem_map.mpr ⟨⟨[0, 2, 3], 2⟩, by simp [ex2Goal], ?_⟩
    exact BipConstraint.ext (by decide) rfl
  · rw [translateGoal_concl]
    exact BipConstraint.ext (by decide : ([0, 2, 1] : List (Fin 4)).toFinset = {0, 1, 2}) rfl

end ConcreteProblems

/-! ### 3. Intended-Domain Non-Vacuity Witnesses in `PG(3, K)` (`ℚ`, `ZMod 2`, General `K`) -/

section NonVacuity

private lemma fin4_vec_ne_zero {K : Type*} [DivisionRing K] (v : Fin 4 → K)
    (i : Fin 4) (hi : v i ≠ 0) : v ≠ 0 := by
  intro h
  exact hi (congr_fun h i)

private lemma mk_ne_mk_of_coord_zero {K : Type*} [DivisionRing K]
    {u v : Fin 4 → K} (hu : u ≠ 0) (hv : v ≠ 0) (i : Fin 4) (hui : u i ≠ 0) (hvi : v i = 0) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K u v hu hv).mp heq
  have hval := congr_fun hc i
  simp only [Pi.smul_apply, smul_eq_mul, hvi, mul_zero] at hval
  exact hui hval.symm

private lemma rk_three_linearIndep {K : Type*} [DivisionRing K]
    {u v w : Fin 4 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hli : LinearIndependent K ![u, v, w]) :
    (projSpace3D K).rk
      [Projectivization.mk K u hu, Projectivization.mk K v hv, Projectivization.mk K w hw] = 3 := by
  let P0 := Projectivization.mk K u hu
  let P1 := Projectivization.mk K v hv
  let P2 := Projectivization.mk K w hw
  obtain ⟨c0, hc0⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨c1, hc1⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  obtain ⟨c2, hc2⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  have hspan :
      span K (Projectivization.rep '' ({x | x ∈ [P0, P1, P2]} : Set _)) =
        span K (Set.range ![u, v, w]) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, hp, rfl⟩
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [← hc0]
        exact Submodule.smul_mem _ (c0 : K) (Submodule.subset_span ⟨0, rfl⟩)
      · rw [← hc1]
        exact Submodule.smul_mem _ (c1 : K) (Submodule.subset_span ⟨1, rfl⟩)
      · rw [← hc2]
        exact Submodule.smul_mem _ (c2 : K) (Submodule.subset_span ⟨2, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h0 : u = (c0⁻¹ : Kˣ) • P0.rep := by rw [← hc0, inv_smul_smul]
        change u ∈ span K (Projectivization.rep '' ({x | x ∈ [P0, P1, P2]} : Set _))
        rw [h0]
        exact Submodule.smul_mem _ (c0⁻¹ : Kˣ).val (Submodule.subset_span ⟨P0, by simp, rfl⟩)
      · have h1 : v = (c1⁻¹ : Kˣ) • P1.rep := by rw [← hc1, inv_smul_smul]
        change v ∈ span K (Projectivization.rep '' ({x | x ∈ [P0, P1, P2]} : Set _))
        rw [h1]
        exact Submodule.smul_mem _ (c1⁻¹ : Kˣ).val (Submodule.subset_span ⟨P1, by simp, rfl⟩)
      · have h2 : w = (c2⁻¹ : Kˣ) • P2.rep := by rw [← hc2, inv_smul_smul]
        change w ∈ span K (Projectivization.rep '' ({x | x ∈ [P0, P1, P2]} : Set _))
        rw [h2]
        exact Submodule.smul_mem _ (c2⁻¹ : Kˣ).val (Submodule.subset_span ⟨P2, by simp, rfl⟩)
  rw [projSpace3D_rk_eq_finrank, hspan, finrank_span_eq_card hli]
  simp

private lemma rk_three_collinear_sum {K : Type*} [DivisionRing K]
    {u v : Fin 4 → K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0)
    (hne : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    (projSpace3D K).rk
      [Projectivization.mk K u hu, Projectivization.mk K (u + v) huv,
        Projectivization.mk K v hv] = 2 := by
  let P := Projectivization.mk K u hu
  let Q := Projectivization.mk K (u + v) huv
  let R := Projectivization.mk K v hv
  obtain ⟨cu, hcu⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨cv, hcv⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  obtain ⟨cuv, hcuv⟩ := Projectivization.exists_smul_eq_mk_rep K (u + v) huv
  have hQmem : Q.rep ∈ span K (Projectivization.rep '' ({P, R} : Set _)) := by
    have hu' : u = (cu⁻¹ : Kˣ) • P.rep := by rw [← hcu, inv_smul_smul]
    have hv' : v = (cv⁻¹ : Kˣ) • R.rep := by rw [← hcv, inv_smul_smul]
    rw [← hcuv, hu', hv']
    refine Submodule.smul_mem _ (cuv : K) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ (cu⁻¹ : Kˣ).val (Submodule.subset_span ⟨P, by simp, rfl⟩)
    · exact Submodule.smul_mem _ (cv⁻¹ : Kˣ).val (Submodule.subset_span ⟨R, by simp, rfl⟩)
  have hspan :
      span K (Projectivization.rep '' ({x | x ∈ [P, Q, R]} : Set _)) =
        span K (Projectivization.rep '' ({P, R} : Set _)) := by
    have hset : ({x | x ∈ [P, Q, R]} : Set _) = insert Q {P, R} := by ext x; simp; tauto
    rw [hset, Set.image_insert_eq]
    exact Submodule.span_insert_eq_span hQmem
  rw [projSpace3D_rk_eq_finrank, hspan, ← projMatroid_rk_eq_finrank]
  have hPR : ({P, R} : Set (ℙ K (Fin 4 → K))) = {x | x ∈ [P, R]} := by ext x; simp
  rw [hPR, ← projSpace3D_rk]
  exact (projSpace3D K).rk_pair_eq_two_of_ne hne

/-- Joint non-vacuity of `ex2` / `LABC` (Fig. 1 `fig:triangle` and Fig. 2 `fig:input`,
`main.tex:138-169, 226-263`) over any division ring `K`: there exist four pairwise distinct
projective points `A, B, C, D ∈ ℙ K (Fin 4 → K)` in `projSpace3D K` satisfying all four
hypotheses of `ex2` and `LABC` simultaneously. -/
theorem ex2_nonvacuity_projSpace3D (K : Type*) [DivisionRing K] :
    ∃ A B C D : ℙ K (Fin 4 → K),
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      (projSpace3D K).rk [A, D, B] = 3 ∧
      (projSpace3D K).rk [A, C, D] = 2 ∧
      (projSpace3D K).rk [C, A] = 2 ∧
      (projSpace3D K).rk [C, D] = 2 ∧
      (projSpace3D K).rk [A, C, B] = 3 := by
  let uA : Fin 4 → K := ![1, 0, 0, 0]
  let uD : Fin 4 → K := ![0, 1, 0, 0]
  let uB : Fin 4 → K := ![0, 0, 1, 0]
  have huA : uA ≠ 0 := fin4_vec_ne_zero uA 0 (by simp [uA])
  have huD : uD ≠ 0 := fin4_vec_ne_zero uD 1 (by simp [uD])
  have huB : uB ≠ 0 := fin4_vec_ne_zero uB 2 (by simp [uB])
  have huC : uA + uD ≠ 0 := fin4_vec_ne_zero (uA + uD) 0 (by simp [uA, uD])
  let A := Projectivization.mk K uA huA
  let D := Projectivization.mk K uD huD
  let B := Projectivization.mk K uB huB
  let C := Projectivization.mk K (uA + uD) huC
  have hAB : A ≠ B := mk_ne_mk_of_coord_zero huA huB 0 (by simp [uA]) (by simp [uB])
  have hAD : A ≠ D := mk_ne_mk_of_coord_zero huA huD 0 (by simp [uA]) (by simp [uD])
  have hBD : B ≠ D := mk_ne_mk_of_coord_zero huB huD 2 (by simp [uB]) (by simp [uD])
  have hAC : A ≠ C :=
    Ne.symm (mk_ne_mk_of_coord_zero huC huA 1 (by simp [uA, uD]) (by simp [uA]))
  have hCD : C ≠ D := mk_ne_mk_of_coord_zero huC huD 0 (by simp [uA, uD]) (by simp [uD])
  have hBC : B ≠ C := mk_ne_mk_of_coord_zero huB huC 2 (by simp [uB]) (by simp [uA, uD])
  have hli : LinearIndependent K ![uA, uD, uB] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_three, uA, uD, uB] using congr_fun hg 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_three, uA, uD, uB] using congr_fun hg 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_three, uA, uD, uB] using congr_fun hg 2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hADB : (projSpace3D K).rk [A, D, B] = 3 := rk_three_linearIndep huA huD huB hli
  have hACD : (projSpace3D K).rk [A, C, D] = 2 := rk_three_collinear_sum huA huD huC hAD
  have hCA : (projSpace3D K).rk [C, A] = 2 := (projSpace3D K).rk_pair_eq_two_of_ne hAC.symm
  have hCD_rk : (projSpace3D K).rk [C, D] = 2 := (projSpace3D K).rk_pair_eq_two_of_ne hCD
  have hACB : (projSpace3D K).rk [A, C, B] = 3 :=
    ex2 (projSpace3D K).toListMatroid A B C D hADB hACD hCA
  exact ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, hADB, hACD, hCA, hCD_rk, hACB⟩

private lemma ex2_nonvacuity_labc (K : Type*) [DivisionRing K] :
    ∃ env : Fin 4 → ℙ K (Fin 4 → K),
      Function.Injective env ∧
      labcProblem.SatisfiesHyps (projSpace3D K).toListMatroid env := by
  obtain ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, hADB, hACD, hCA, hCD_rk, _⟩ :=
    ex2_nonvacuity_projSpace3D K
  let env : Fin 4 → ℙ K (Fin 4 → K) := ![A, B, C, D]
  refine ⟨env, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hAB hij).elim
    · exact (hAC hij).elim
    · exact (hAD hij).elim
    · exact (hAB hij.symm).elim
    · rfl
    · exact (hBC hij).elim
    · exact (hBD hij).elim
    · exact (hAC hij.symm).elim
    · exact (hBC hij.symm).elim
    · rfl
    · exact (hCD hij).elim
    · exact (hAD hij.symm).elim
    · exact (hBD hij.symm).elim
    · exact (hCD hij.symm).elim
    · rfl
  · rw [BipProblem.satisfiesHyps_iff]
    intro c hc
    simp only [labcProblem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [rk_map_canonicalList_eq (projSpace3D K).toListMatroid env (pts := [0, 2]) (by decide)]
      change (projSpace3D K).rk [A, C] = 2
      rw [(projSpace3D K).toListMatroid.rk_eq_of_mem_iff (Y := [C, A]) fun x ↦ by simp; tauto]
      exact hCA
    · rw [rk_map_canonicalList_eq (projSpace3D K).toListMatroid env (pts := [0, 1, 3]) (by decide)]
      change (projSpace3D K).rk [A, B, D] = 3
      rw [(projSpace3D K).toListMatroid.rk_eq_of_mem_iff (Y := [A, D, B]) fun x ↦ by simp; tauto]
      exact hADB
    · rw [rk_map_canonicalList_eq (projSpace3D K).toListMatroid env (pts := [2, 3]) (by decide)]
      exact hCD_rk
    · rw [rk_map_canonicalList_eq (projSpace3D K).toListMatroid env (pts := [0, 2, 3]) (by decide)]
      exact hACD

/-- Concrete non-vacuity of `ex2` / `LABC` in rational projective 3-space `PG(3, ℚ)`. -/
theorem ex2_nonvacuity_rat :
    ∃ env : Fin 4 → ℙ ℚ (Fin 4 → ℚ),
      Function.Injective env ∧
      labcProblem.SatisfiesHyps (projSpace3D ℚ).toListMatroid env :=
  ex2_nonvacuity_labc ℚ

/-- Concrete non-vacuity of `ex2` / `LABC` in the smallest projective 3-space `PG(3, 𝔽₂)`. -/
theorem ex2_nonvacuity_zmod2 :
    ∃ env : Fin 4 → ℙ (ZMod 2) (Fin 4 → ZMod 2),
      Function.Injective env ∧
      labcProblem.SatisfiesHyps (projSpace3D (ZMod 2)).toListMatroid env :=
  ex2_nonvacuity_labc (ZMod 2)

/-- Joint non-vacuity of 3D Desargues' theorem (`desargues_3d_exists`) over any division ring
`K`: two perspective triangles `(A, B, C)` and `(A', B', C')` in distinct planes of `PG(3, K)`
from center `O`. -/
theorem desargues_3d_nonvacuity_projSpace3D (K : Type*) [DivisionRing K] :
    ∃ O A B C A' B' C' : ℙ K (Fin 4 → K),
      (projSpace3D K).rk [A, B, C] = 3 ∧
      (projSpace3D K).rk [A', B', C'] = 3 ∧
      (projSpace3D K).rk [A, B, C, A', B', C'] = 4 ∧
      (projSpace3D K).rk [O, A, A'] = 2 ∧
      (projSpace3D K).rk [O, B, B'] = 2 ∧
      (projSpace3D K).rk [O, C, C'] = 2 := by
  let uA : Fin 4 → K := ![1, 0, 0, 0]
  let uB : Fin 4 → K := ![0, 1, 0, 0]
  let uC : Fin 4 → K := ![0, 0, 1, 0]
  let uO : Fin 4 → K := ![0, 0, 0, 1]
  have huA : uA ≠ 0 := fin4_vec_ne_zero uA 0 (by simp [uA])
  have huB : uB ≠ 0 := fin4_vec_ne_zero uB 1 (by simp [uB])
  have huC : uC ≠ 0 := fin4_vec_ne_zero uC 2 (by simp [uC])
  have huO : uO ≠ 0 := fin4_vec_ne_zero uO 3 (by simp [uO])
  have huA' : uO + uA ≠ 0 := fin4_vec_ne_zero (uO + uA) 0 (by simp [uO, uA])
  have huB' : uO + uB ≠ 0 := fin4_vec_ne_zero (uO + uB) 1 (by simp [uO, uB])
  have huC' : uO + uC ≠ 0 := fin4_vec_ne_zero (uO + uC) 2 (by simp [uO, uC])
  let A := Projectivization.mk K uA huA
  let B := Projectivization.mk K uB huB
  let C := Projectivization.mk K uC huC
  let O := Projectivization.mk K uO huO
  let A' := Projectivization.mk K (uO + uA) huA'
  let B' := Projectivization.mk K (uO + uB) huB'
  let C' := Projectivization.mk K (uO + uC) huC'
  have hli1 : LinearIndependent K ![uA, uB, uC] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_three, uA, uB, uC] using congr_fun hg 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_three, uA, uB, uC] using congr_fun hg 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_three, uA, uB, uC] using congr_fun hg 2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hli2 : LinearIndependent K ![uO + uA, uO + uB, uO + uC] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_three, uO, uA, uB, uC] using congr_fun hg 0
    have h1 : g 1 = 0 := by simpa [Fin.sum_univ_three, uO, uA, uB, uC] using congr_fun hg 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_three, uO, uA, uB, uC] using congr_fun hg 2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hOA : O ≠ A := mk_ne_mk_of_coord_zero huO huA 3 (by simp [uO]) (by simp [uA])
  have hOB : O ≠ B := mk_ne_mk_of_coord_zero huO huB 3 (by simp [uO]) (by simp [uB])
  have hOC : O ≠ C := mk_ne_mk_of_coord_zero huO huC 3 (by simp [uO]) (by simp [uC])
  have hOAA' : (projSpace3D K).rk [O, A, A'] = 2 := by
    rw [(projSpace3D K).toListMatroid.rk_eq_of_mem_iff (Y := [O, A', A]) fun x ↦ by simp; tauto]
    exact rk_three_collinear_sum huO huA huA' hOA
  have hOBB' : (projSpace3D K).rk [O, B, B'] = 2 := by
    rw [(projSpace3D K).toListMatroid.rk_eq_of_mem_iff (Y := [O, B', B]) fun x ↦ by simp; tauto]
    exact rk_three_collinear_sum huO huB huB' hOB
  have hOCC' : (projSpace3D K).rk [O, C, C'] = 2 := by
    rw [(projSpace3D K).toListMatroid.rk_eq_of_mem_iff (Y := [O, C', C]) fun x ↦ by simp; tauto]
    exact rk_three_collinear_sum huO huC huC' hOC
  have hSpace : (projSpace3D K).rk [A, B, C, A', B', C'] = 4 := by
    refine le_antisymm ((projSpace3D K).rk_upper_dim _) ?_
    rw [projSpace3D_rk_eq_finrank]
    have htop : span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B', C']} : Set _)) = ⊤ := by
      obtain ⟨cA, hcA⟩ := Projectivization.exists_smul_eq_mk_rep K uA huA
      obtain ⟨cB, hcB⟩ := Projectivization.exists_smul_eq_mk_rep K uB huB
      obtain ⟨cC, hcC⟩ := Projectivization.exists_smul_eq_mk_rep K uC huC
      obtain ⟨cA', hcA'⟩ := Projectivization.exists_smul_eq_mk_rep K (uO + uA) huA'
      have huA_mem : uA ∈ span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B',
        C']} : Set _)) := by
        rw [show uA = (cA⁻¹ : Kˣ) • A.rep by rw [← hcA, inv_smul_smul]]
        exact Submodule.smul_mem _ (cA⁻¹ : Kˣ).val (Submodule.subset_span ⟨A, by simp, rfl⟩)
      have huB_mem : uB ∈ span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B',
        C']} : Set _)) := by
        rw [show uB = (cB⁻¹ : Kˣ) • B.rep by rw [← hcB, inv_smul_smul]]
        exact Submodule.smul_mem _ (cB⁻¹ : Kˣ).val (Submodule.subset_span ⟨B, by simp, rfl⟩)
      have huC_mem : uC ∈ span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B',
        C']} : Set _)) := by
        rw [show uC = (cC⁻¹ : Kˣ) • C.rep by rw [← hcC, inv_smul_smul]]
        exact Submodule.smul_mem _ (cC⁻¹ : Kˣ).val (Submodule.subset_span ⟨C, by simp, rfl⟩)
      have huA'_mem :
          uO + uA ∈ span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B', C']} : Set _)) := by
        rw [show uO + uA = (cA'⁻¹ : Kˣ) • A'.rep by rw [← hcA', inv_smul_smul]]
        exact Submodule.smul_mem _ (cA'⁻¹ : Kˣ).val (Submodule.subset_span ⟨A', by simp, rfl⟩)
      have huO_mem : uO ∈ span K (Projectivization.rep '' ({x | x ∈ [A, B, C, A', B',
        C']} : Set _)) := by
        have hsub : uO = (uO + uA) - uA := by abel
        rw [hsub]
        exact Submodule.sub_mem _ huA'_mem huA_mem
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • uA + v 1 • uB + v 2 • uC + v 3 • uO := by
        ext i; fin_cases i <;> simp [uA, uB, uC, uO]
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ huA_mem) (Submodule.smul_mem _ _ huB_mem))
          (Submodule.smul_mem _ _ huC_mem))
        (Submodule.smul_mem _ _ huO_mem)
    rw [htop, finrank_top, Module.finrank_fin_fun]
  exact ⟨O, A, B, C, A', B', C',
    rk_three_linearIndep huA huB huC hli1,
    rk_three_linearIndep huA' huB' huC' hli2,
    hSpace, hOAA', hOBB', hOCC'⟩

end NonVacuity

end Papers.arxiv_2107_05493
