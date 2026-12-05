module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2105_02355.Filtration
import TauCeti.Algebra.Module.Submodule.Quotient

/-!
# Height-Ordered Rearrangement of $\Delta$-Filtrations

This module proves that in a homological system $(\Delta; \Omega, \le)$, any $\Delta$-filtration
$F$ of a finitely generated module $M$ can be rearranged into a $\Delta$-filtration $F'$ of $M$ of
the same length and the same factor multiplicities $\ell_\omega(F') = \ell_\omega(F)$ whose factor
heights are antitone (non-increasing from bottom to top) under standard Lean axioms
(`arXiv:2105.02355v1`).

The proof proceeds by adjacent transposition of inverted consecutive factors: whenever two adjacent
subquotients $M_{i+1} / M_i \simeq_\Lambda \Delta_{\omega_i}$ and
$M_{i+2} / M_{i+1} \simeq_\Lambda \Delta_{\omega_{i+1}}$ satisfy
$h(\omega_i) < h(\omega_{i+1})$, vanishing of
$\mathrm{Ext}^1_\Lambda(\Delta_{\omega_{i+1}}, \Delta_{\omega_i})$ splits the short exact sequence
$$0 \to M_{i+1}/M_i \to M_{i+2}/M_i \to M_{i+2}/M_{i+1} \to 0$$
and pulls back the complement to an intermediate submodule $M_i \subsetneq N \subsetneq M_{i+2}$
interchanging the two factors while strictly decreasing the number of height inversions.

## Main declarations

* `Papers.arxiv_2105_02355.exists_submodule_swap_of_height_lt`: splits an adjacent height
  inversion in a $\Delta$-filtration to obtain an intermediate submodule $N$ swapping the two
  adjacent factors.
* `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent`: the $\Delta$-filtration obtained by
  replacing step $i + 1$ with the swapped intermediate submodule, together with
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_length`,
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_factorIndex_eq_swap`,
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_factorIndex_left`,
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_factorIndex_right`,
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_factorIndex_of_ne`,
  `Papers.arxiv_2105_02355.DeltaFiltration.swapAdjacent_multiplicity`, and
  `Papers.arxiv_2105_02355.DeltaFiltration.exists_swapAdjacent`.
* `Papers.arxiv_2105_02355.exists_deltaFiltration_antitone_height` and
  `Papers.arxiv_2105_02355.exists_deltaFiltration_height_ge`: existence of a length- and
  multiplicity-preserving $\Delta$-filtration with antitone factor heights.

## Source correspondence

* `main.tex`:
  - Proposition `\ref{arrangement}` (lines 171–204): `exists_submodule_swap_of_height_lt`,
    `DeltaFiltration.swapAdjacent`, `exists_deltaFiltration_antitone_height`, and
    `exists_deltaFiltration_height_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

open CategoryTheory

universe u v

/-! ### Adjacent transposition of a $\Delta$-filtration -/

private theorem lt_of_le_of_subquotient_nontrivial {Λ : Type u} [Ring Λ]
    {M : Type v} [AddCommGroup M] [Module Λ M] {P Q : Submodule Λ M}
    (hle : P ≤ Q) (hnt : Nontrivial (↥Q ⧸ P.comap Q.subtype)) :
    P < Q := by
  refine lt_of_le_of_ne hle fun heq => ?_
  have htop : P.comap Q.subtype = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ => heq ▸ hx
  have hsub : Subsingleton (↥Q ⧸ P.comap Q.subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact false_of_nontrivial_of_subsingleton (↥Q ⧸ P.comap Q.subtype)

private noncomputable def linearEquivToFGObjIso {Λ : Type u} [Ring Λ]
    {X : Type v} [AddCommGroup X] [Module Λ X] (Y : FGModuleCat.{v} Λ)
    (e : X ≃ₗ[Λ] Y) : Y.obj ≅ ModuleCat.of Λ X where
  hom := ModuleCat.ofHom e.symm.toLinearMap
  inv := ModuleCat.ofHom e.toLinearMap
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun y => e.apply_symm_apply y)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)

private noncomputable def subquotientCongrIndex {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) {i j : Fin F.length} (h : i = j) :
    F.subquotient i ≃ₗ[Λ] F.subquotient j := by
  subst h
  exact LinearEquiv.refl Λ _

private theorem swapStep_apply_eq {α : Type*} {j k : ℕ} (h : j = k) (a b : α) :
    (if j = k then a else b) = a := by
  split_ifs
  rfl

private theorem swapStep_apply_ne {α : Type*} {j k : ℕ} (h : j ≠ k) (a b : α) :
    (if j = k then a else b) = b := by
  split_ifs with hjk
  · exact absurd hjk h
  · rfl

/-- Given a $\Delta$-filtration `F` in a homological system and an adjacent pair of indices `i`
and `i + 1` whose factor heights satisfy $h(\omega_i) < h(\omega_{i+1})$, there exists an
intermediate submodule $N$ strictly between `F.step ⟨i, _⟩` and `F.step ⟨i + 2, _⟩` that
interchanges the two adjacent subquotient factors. -/
theorem exists_submodule_swap_of_height_lt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    ∃ N : Submodule Λ M,
      F.step ⟨i, by omega⟩ < N ∧ N < F.step ⟨i + 2, by omega⟩ ∧
        Nonempty ((↥N ⧸ (F.step ⟨i, by omega⟩).comap N.subtype) ≃ₗ[Λ]
          Δ (F.factorIndex ⟨i + 1, hi⟩)) ∧
        Nonempty ((↥(F.step ⟨i + 2, by omega⟩) ⧸
          N.comap (F.step ⟨i + 2, by omega⟩).subtype) ≃ₗ[Λ]
          Δ (F.factorIndex ⟨i, by omega⟩)) := by
  let i₀ : Fin F.length := ⟨i, by omega⟩
  let i₁ : Fin F.length := ⟨i + 1, hi⟩
  let A : Submodule Λ M := F.step i₀.castSucc
  let B : Submodule Λ M := F.step i₀.succ
  let C : Submodule Λ M := F.step i₁.succ
  have hAB : A ≤ B := F.step_le_succ i₀
  have hBC : B ≤ C := F.step_le_succ i₁
  have hAC : A ≤ C := hAB.trans hBC
  let A_C : Submodule Λ ↥C := A.comap C.subtype
  let B_C : Submodule Λ ↥C := B.comap C.subtype
  have hAC_le : A_C ≤ B_C := Submodule.comap_mono hAB
  let f : F.subquotient i₀ →ₗ[Λ] (↥C ⧸ A_C) :=
    Submodule.mapQ (A.comap B.subtype) A_C (Submodule.inclusion hBC) (fun _ hx => hx)
  let g : (↥C ⧸ A_C) →ₗ[Λ] F.subquotient i₁ :=
    Submodule.mapQ A_C B_C LinearMap.id hAC_le
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk (Submodule.inclusion hBC x) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  have hg : Function.Surjective g := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      change Submodule.Quotient.mk y = (0 : ↥C ⧸ B_C) ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨Submodule.Quotient.mk ⟨y.1, hy⟩, rfl⟩
      · rintro ⟨q, hq⟩
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (Submodule.inclusion hBC x) = Submodule.Quotient.mk y at hq
          rw [Submodule.Quotient.eq] at hq
          have hy_eq : (y : M) = (x : M) - ((x : M) - (y : M)) := (sub_sub_cancel _ _).symm
          change (y : M) ∈ B
          rw [hy_eq]
          exact B.sub_mem x.2 (hAB hq)
  obtain ⟨e₀⟩ := F.subquotient_iso_factorIndex i₀
  obtain ⟨e₁⟩ := F.subquotient_iso_factorIndex i₁
  have hExt : Subsingleton
      (CategoryTheory.Abelian.Ext.{v}
        (ModuleCat.of Λ (F.subquotient i₁)) (ModuleCat.of Λ (F.subquotient i₀)) 1) :=
    subsingleton_ext_of_iso
      (linearEquivToFGObjIso (Δ (F.factorIndex i₁)) e₁)
      (linearEquivToFGObjIso (Δ (F.factorIndex i₀)) e₀)
      (IsHomologicalSystem.subsingleton_ext_of_height_ge (le_of_lt hHeight))
  obtain ⟨Nbar, _, ⟨eNbar⟩, ⟨eQuot⟩⟩ :=
    exists_isCompl_of_subsingleton_ext f g hf hg hex hExt
  let N_C : Submodule Λ ↥C := Nbar.comap A_C.mkQ
  let N : Submodule Λ M := N_C.map C.subtype
  have hAC_map : A_C.map C.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_of_le_right hAC]
  have hAC_NC : A_C ≤ N_C := by
    intro x hx
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Nbar.zero_mem
  have hAN_le : A ≤ N := by
    rw [← hAC_map]
    exact Submodule.map_mono hAC_NC
  have hNC_le : N ≤ C := Submodule.map_subtype_le C N_C
  have hN_comap : N.comap C.subtype = N_C :=
    Submodule.comap_map_eq_of_injective (Submodule.subtype_injective C) N_C
  have hker_phi : LinearMap.ker (A_C.mkQ.submoduleComap Nbar) = A_C.comap N_C.subtype := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact Submodule.Quotient.mk_eq_zero A_C
  have hsurj_phi : Function.Surjective (A_C.mkQ.submoduleComap Nbar) :=
    LinearMap.submoduleComap_surjective_of_surjective A_C.mkQ Nbar (Submodule.mkQ_surjective A_C)
  let eNA : (↥N ⧸ A.comap N.subtype) ≃ₗ[Λ] Δ (F.factorIndex i₁) :=
    (Submodule.subquotientEquivOfEq A N (A_C.map C.subtype) (N_C.map C.subtype)
      hAC_map.symm rfl).trans
      ((LinearMap.mapSubquotientEquivOfInjective C.subtype
        (Submodule.subtype_injective C) A_C N_C).trans
        ((Submodule.quotEquivOfEq _ _ hker_phi.symm).trans
          ((LinearMap.quotKerEquivOfSurjective (A_C.mkQ.submoduleComap Nbar) hsurj_phi).trans
            (eNbar.trans e₁))))
  have hNbar_map : N_C.map A_C.mkQ = Nbar :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A_C) Nbar
  let eCN : (↥C ⧸ N.comap C.subtype) ≃ₗ[Λ] Δ (F.factorIndex i₀) :=
    (Submodule.quotEquivOfEq (N.comap C.subtype) N_C hN_comap).trans
      ((Submodule.quotientQuotientEquivQuotient A_C N_C hAC_NC).symm.trans
        ((Submodule.quotEquivOfEq (N_C.map A_C.mkQ) Nbar hNbar_map).trans
          (eQuot.trans e₀)))
  have hAN_lt : A < N := lt_of_le_of_subquotient_nontrivial hAN_le
    (@Equiv.nontrivial _ _ eNA.toEquiv (IsHomologicalSystem.nontrivial (F.factorIndex i₁)))
  have hNC_lt : N < C := lt_of_le_of_subquotient_nontrivial hNC_le
    (@Equiv.nontrivial _ _ eCN.toEquiv (IsHomologicalSystem.nontrivial (F.factorIndex i₀)))
  exact ⟨N, hAN_lt, hNC_lt, ⟨eNA⟩, ⟨eCN⟩⟩

/-- Swapping two adjacent factors $i$ and $i + 1$ of a $\Delta$-filtration `F` when
$h(\omega_i) < h(\omega_{i+1})$ produces a new $\Delta$-filtration of the same length with the
factors at $i$ and $i + 1$ interchanged. -/
noncomputable def DeltaFiltration.swapAdjacent
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    DeltaFiltration Δ M :=
  let hN := exists_submodule_swap_of_height_lt F i hi hHeight
  let N := hN.choose
  { length := F.length
    step := fun k => if k.val = i + 1 then N else F.step k
    step_zero := by
      exact (swapStep_apply_ne (by simp) N (F.step 0)).trans F.step_zero
    step_last := by
      have hlast : (⟨F.length, Nat.lt_succ_self _⟩ : Fin (F.length + 1)).val ≠ i + 1 := by
        simp only
        omega
      exact (swapStep_apply_ne hlast N (F.step ⟨F.length, Nat.lt_succ_self _⟩)).trans F.step_last
    strictMono := by
      obtain ⟨hAN, hNC, _, _⟩ := hN.choose_spec
      intro a b hab
      have hab' : a.val < b.val := hab
      by_cases ha : a.val = i + 1
      · have hb : b.val ≠ i + 1 := by omega
        change (if a.val = i + 1 then N else F.step a) < (if b.val = i + 1 then N else F.step b)
        rw [swapStep_apply_eq ha, swapStep_apply_ne hb]
        exact lt_of_lt_of_le hNC (F.step_mono (Fin.mk_le_mk.mpr (by omega)))
      · by_cases hb : b.val = i + 1
        · change (if a.val = i + 1 then N else F.step a) <
            (if b.val = i + 1 then N else F.step b)
          rw [swapStep_apply_ne ha, swapStep_apply_eq hb]
          exact lt_of_le_of_lt (F.step_mono (Fin.mk_le_mk.mpr (by omega))) hAN
        · change (if a.val = i + 1 then N else F.step a) <
            (if b.val = i + 1 then N else F.step b)
          rw [swapStep_apply_ne ha, swapStep_apply_ne hb]
          exact F.strictMono hab
    quot_iso := by
      obtain ⟨_, _, hNA, hCN⟩ := hN.choose_spec
      intro j
      by_cases hj0 : j.val = i
      · have h1 : j.castSucc.val ≠ i + 1 := by simp [hj0]
        have h2 : j.succ.val = i + 1 := by simp [hj0]
        have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) =
            F.step ⟨i, by omega⟩ :=
          (swapStep_apply_ne h1 N (F.step j.castSucc)).trans (congrArg F.step (Fin.ext hj0))
        have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) = N :=
          swapStep_apply_eq h2 N (F.step j.succ)
        obtain ⟨e⟩ := hNA
        exact ⟨F.factorIndex ⟨i + 1, hi⟩,
          ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans e⟩⟩
      · by_cases hj1 : j.val = i + 1
        · have h1 : j.castSucc.val = i + 1 := by simp [hj1]
          have h2 : j.succ.val ≠ i + 1 := by simp [hj1]
          have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) = N :=
            swapStep_apply_eq h1 N (F.step j.castSucc)
          have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) =
              F.step ⟨i + 2, by omega⟩ :=
            (swapStep_apply_ne h2 N (F.step j.succ)).trans
              (congrArg F.step (Fin.ext (by simp [hj1])))
          obtain ⟨e⟩ := hCN
          exact ⟨F.factorIndex ⟨i, by omega⟩,
            ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans e⟩⟩
        · have h1 : j.castSucc.val ≠ i + 1 := by simp [hj1]
          have h2 : j.succ.val ≠ i + 1 := by simp [hj0]
          have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) =
              F.step j.castSucc := swapStep_apply_ne h1 N (F.step j.castSucc)
          have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) =
              F.step j.succ := swapStep_apply_ne h2 N (F.step j.succ)
          obtain ⟨e⟩ := F.subquotient_iso_factorIndex j
          exact ⟨F.factorIndex j,
            ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans e⟩⟩ }

/-- Adjacent transposition preserves the length of a $\Delta$-filtration. -/
@[simp]
theorem DeltaFiltration.swapAdjacent_length
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    (F.swapAdjacent i hi hHeight).length = F.length :=
  rfl

private theorem swapAdjacent_subquotient_iso
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩))
    (j : Fin F.length) :
    Nonempty ((F.swapAdjacent i hi hHeight).subquotient j ≃ₗ[Λ]
      F.subquotient (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) := by
  let hN := exists_submodule_swap_of_height_lt F i hi hHeight
  let N := hN.choose
  obtain ⟨_, _, hNA, hCN⟩ := hN.choose_spec
  let i₀ : Fin F.length := ⟨i, by omega⟩
  let i₁ : Fin F.length := ⟨i + 1, hi⟩
  by_cases hj0 : j.val = i
  · have hji₀ : j = i₀ := Fin.ext hj0
    have hsw : Equiv.swap i₀ i₁ j = i₁ := by rw [hji₀, Equiv.swap_apply_left]
    have h1 : j.castSucc.val ≠ i + 1 := by simp [hj0]
    have h2 : j.succ.val = i + 1 := by simp [hj0]
    have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) =
        F.step ⟨i, by omega⟩ :=
      (swapStep_apply_ne h1 N (F.step j.castSucc)).trans (congrArg F.step (Fin.ext hj0))
    have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) = N :=
      swapStep_apply_eq h2 N (F.step j.succ)
    obtain ⟨eNA⟩ := hNA
    obtain ⟨e₁⟩ := F.subquotient_iso_factorIndex i₁
    exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans
      ((eNA.trans e₁.symm).trans (subquotientCongrIndex F hsw.symm))⟩
  · by_cases hj1 : j.val = i + 1
    · have hji₁ : j = i₁ := Fin.ext hj1
      have hsw : Equiv.swap i₀ i₁ j = i₀ := by rw [hji₁, Equiv.swap_apply_right]
      have h1 : j.castSucc.val = i + 1 := by simp [hj1]
      have h2 : j.succ.val ≠ i + 1 := by simp [hj1]
      have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) = N :=
        swapStep_apply_eq h1 N (F.step j.castSucc)
      have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) =
          F.step ⟨i + 2, by omega⟩ :=
        (swapStep_apply_ne h2 N (F.step j.succ)).trans
          (congrArg F.step (Fin.ext (by simp [hj1])))
      obtain ⟨eCN⟩ := hCN
      obtain ⟨e₀⟩ := F.subquotient_iso_factorIndex i₀
      exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans
        ((eCN.trans e₀.symm).trans (subquotientCongrIndex F hsw.symm))⟩
    · have hne0 : j ≠ i₀ := fun h => hj0 (congrArg Fin.val h)
      have hne1 : j ≠ i₁ := fun h => hj1 (congrArg Fin.val h)
      have hsw : Equiv.swap i₀ i₁ j = j := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      have h1 : j.castSucc.val ≠ i + 1 := by simp [hj1]
      have h2 : j.succ.val ≠ i + 1 := by simp [hj0]
      have hs1 : (if j.castSucc.val = i + 1 then N else F.step j.castSucc) =
          F.step j.castSucc := swapStep_apply_ne h1 N (F.step j.castSucc)
      have hs2 : (if j.succ.val = i + 1 then N else F.step j.succ) =
          F.step j.succ := swapStep_apply_ne h2 N (F.step j.succ)
      exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _ hs1 hs2).trans
        (subquotientCongrIndex F hsw.symm)⟩

/-- Adjacent transposition permutes the factor indices of `F` by swapping positions `i` and
`i + 1`. -/
theorem DeltaFiltration.swapAdjacent_factorIndex_eq_swap
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩))
    (j : Fin F.length) :
    (F.swapAdjacent i hi hHeight).factorIndex j =
      F.factorIndex (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j) := by
  obtain ⟨e₁⟩ := swapAdjacent_subquotient_iso F i hi hHeight j
  obtain ⟨e₂⟩ := F.subquotient_iso_factorIndex (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)
  exact (F.swapAdjacent i hi hHeight).factorIndex_eq_of_iso ⟨e₁.trans e₂⟩

/-- The factor index of `F.swapAdjacent` at position `i` equals the original factor index at
position `i + 1`. -/
@[simp]
theorem DeltaFiltration.swapAdjacent_factorIndex_left
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    (F.swapAdjacent i hi hHeight).factorIndex ⟨i, Nat.lt_of_succ_lt hi⟩ =
      F.factorIndex ⟨i + 1, hi⟩ := by
  let i₀ : Fin F.length := ⟨i, Nat.lt_of_succ_lt hi⟩
  change (F.swapAdjacent i hi hHeight).factorIndex i₀ = F.factorIndex ⟨i + 1, hi⟩
  rw [F.swapAdjacent_factorIndex_eq_swap i hi hHeight i₀, Equiv.swap_apply_left]

/-- The factor index of `F.swapAdjacent` at position `i + 1` equals the original factor index at
position `i`. -/
@[simp]
theorem DeltaFiltration.swapAdjacent_factorIndex_right
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    (F.swapAdjacent i hi hHeight).factorIndex ⟨i + 1, hi⟩ =
      F.factorIndex ⟨i, by omega⟩ := by
  let i₁ : Fin F.length := ⟨i + 1, hi⟩
  change (F.swapAdjacent i hi hHeight).factorIndex i₁ = F.factorIndex ⟨i, by omega⟩
  rw [F.swapAdjacent_factorIndex_eq_swap i hi hHeight i₁, Equiv.swap_apply_right]

/-- The factor index of `F.swapAdjacent` at any position `j` other than `i` and `i + 1` agrees
with `F.factorIndex j`. -/
theorem DeltaFiltration.swapAdjacent_factorIndex_of_ne
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩))
    {j : Fin F.length} (hj0 : j.val ≠ i) (hj1 : j.val ≠ i + 1) :
    (F.swapAdjacent i hi hHeight).factorIndex j = F.factorIndex j := by
  have hne0 : j ≠ ⟨i, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
  have hne1 : j ≠ ⟨i + 1, hi⟩ := fun h => hj1 (congrArg Fin.val h)
  rw [F.swapAdjacent_factorIndex_eq_swap i hi hHeight j, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private theorem multiplicity_eq_card_factorIndex
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) (ω : Ω) :
    F.multiplicity ω = Nat.card { i : Fin F.length // F.factorIndex i = ω } := by
  rw [DeltaFiltration.multiplicity_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨F.factorIndex_eq_of_iso, fun h => h ▸ F.subquotient_iso_factorIndex i⟩)

/-- Adjacent transposition preserves all factor multiplicities $\ell_\omega(F)$. -/
@[simp]
theorem DeltaFiltration.swapAdjacent_multiplicity
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩))
    (ω : Ω) :
    (F.swapAdjacent i hi hHeight).multiplicity ω = F.multiplicity ω := by
  rw [multiplicity_eq_card_factorIndex (F.swapAdjacent i hi hHeight) ω,
    multiplicity_eq_card_factorIndex F ω]
  exact Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩)
      fun j : Fin F.length => by
        rw [F.swapAdjacent_factorIndex_eq_swap i hi hHeight j]
        exact Iff.rfl)

/-- Existential form of the adjacent factor transposition for a $\Delta$-filtration `F`. -/
theorem DeltaFiltration.exists_swapAdjacent
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M)
    (i : ℕ) (hi : i + 1 < F.length)
    (hHeight : preorderHeight (F.factorIndex ⟨i, by omega⟩) <
      preorderHeight (F.factorIndex ⟨i + 1, hi⟩)) :
    ∃ F' : DeltaFiltration Δ M,
      ∃ hlen : F'.length = F.length,
        (∀ ω : Ω, F'.multiplicity ω = F.multiplicity ω) ∧
        (∀ j : Fin F'.length,
          F'.factorIndex j =
            F.factorIndex (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨j.val, hlen ▸ j.isLt⟩)) :=
  ⟨F.swapAdjacent i hi hHeight,
    F.swapAdjacent_length i hi hHeight,
    F.swapAdjacent_multiplicity i hi hHeight,
    fun j => F.swapAdjacent_factorIndex_eq_swap i hi hHeight j⟩

/-! ### Inversion-count induction and height-ordered filtrations -/

private theorem exists_adjacent_lt_of_not_antitone {n : ℕ} (f : Fin n → ℕ)
    (h : ¬ ∀ i j : Fin n, i ≤ j → f j ≤ f i) :
    ∃ (k : ℕ) (hk : k + 1 < n), f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := by
  by_contra hadj
  push Not at hadj
  apply h
  intro i j hij
  have hstep : ∀ b : ℕ, ∀ hb : b < n, i.val ≤ b → f ⟨b, hb⟩ ≤ f i := by
    intro b
    induction b with
    | zero =>
      intro hb hi0
      have hiz : (⟨0, hb⟩ : Fin n) = i := Fin.ext (Nat.eq_zero_of_le_zero hi0).symm
      rw [hiz]
    | succ b ih =>
      intro hb hib
      rcases eq_or_lt_of_le hib with heq | hlt
      · have hij' : (⟨b + 1, hb⟩ : Fin n) = i := Fin.ext heq.symm
        rw [hij']
      · have hb' : b < n := by omega
        exact (hadj b hb).trans (ih hb' (by omega))
  exact hstep j.val j.isLt hij

private def inversionCount {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 < f p.2).card

private theorem inversionCount_swap_lt {n : ℕ} (f : Fin n → ℕ)
    (k : ℕ) (hk : k + 1 < n)
    (h : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) :
    inversionCount (f ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) < inversionCount f := by
  let i₀ : Fin n := ⟨k, by omega⟩
  let i₁ : Fin n := ⟨k + 1, hk⟩
  let σ : Fin n ≃ Fin n := Equiv.swap i₀ i₁
  let g : Fin n → ℕ := f ∘ σ
  let Sf : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 < f p.2
  let Sg : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ g p.1 < g p.2
  let τ : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodCongr σ σ
  have hσ_val : ∀ x : Fin n,
      (x = i₀ ∧ (σ x).val = k + 1) ∨
      (x = i₁ ∧ (σ x).val = k) ∨
      (x ≠ i₀ ∧ x ≠ i₁ ∧ (σ x).val = x.val) := by
    intro x
    by_cases h0 : x = i₀
    · refine Or.inl ⟨h0, ?_⟩
      rw [h0, Equiv.swap_apply_left]
    · by_cases h1 : x = i₁
      · refine Or.inr (Or.inl ⟨h1, ?_⟩)
        rw [h1, Equiv.swap_apply_right]
      · refine Or.inr (Or.inr ⟨h0, h1, ?_⟩)
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hσ_lt : ∀ a b : Fin n, a < b → ¬ (a = i₀ ∧ b = i₁) → σ a < σ b := by
    intro a b hab hne
    change (σ a).val < (σ b).val
    have hab' : a.val < b.val := hab
    rcases hσ_val a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨ha0, ha1, ha⟩ <;>
      rcases hσ_val b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨hb0, hb1, hb⟩
    · exact absurd hab' (by omega)
    · exact absurd ⟨rfl, rfl⟩ hne
    · have hne1 : b.val ≠ k + 1 := fun hv => hb1 (Fin.ext hv)
      have ha' : i₀.val = k := rfl
      omega
    · have ha' : i₁.val = k + 1 := rfl
      have hb' : i₀.val = k := rfl
      omega
    · exact absurd hab' (by omega)
    · have ha' : i₁.val = k + 1 := rfl
      omega
    · have hb' : i₀.val = k := rfl
      omega
    · have hne0 : a.val ≠ k := fun hv => ha0 (Fin.ext hv)
      have hb' : i₁.val = k + 1 := rfl
      omega
    · omega
  have hsub : Sg.map τ.toEmbedding ⊆ Sf := by
    rintro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    rw [Finset.mem_filter] at hab
    rcases hab with ⟨_, hab_lt, hgab⟩
    have hne : ¬ (a = i₀ ∧ b = i₁) := by
      rintro ⟨rfl, rfl⟩
      have hg0 : g i₀ = f i₁ := by simp [g, σ]
      have hg1 : g i₁ = f i₀ := by simp [g, σ]
      rw [hg0, hg1] at hgab
      exact absurd (lt_trans h hgab) (lt_irrefl _)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσ_lt a b hab_lt hne, hgab⟩
  have hmem : (i₀, i₁) ∈ Sf := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), h⟩
  have hnmem : (i₀, i₁) ∉ Sg.map τ.toEmbedding := by
    intro hcontra
    rw [Finset.mem_map] at hcontra
    obtain ⟨⟨a, b⟩, hab, heq⟩ := hcontra
    rw [Finset.mem_filter] at hab
    have ha : σ a = i₀ := congrArg Prod.fst heq
    have hb : σ b = i₁ := congrArg Prod.snd heq
    have ha' : a = i₁ := by
      have := congrArg σ ha
      simpa [σ] using this
    have hb' : b = i₀ := by
      have := congrArg σ hb
      simpa [σ] using this
    have hlt : i₁.val < i₀.val := ha' ▸ hb' ▸ hab.2.1
    have hi₀ : i₀.val = k := rfl
    have hi₁ : i₁.val = k + 1 := rfl
    omega
  have hssub : Sg.map τ.toEmbedding ⊂ Sf :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨(i₀, i₁), hmem, hnmem⟩
  have hcard := Finset.card_lt_card hssub
  rwa [Finset.card_map] at hcard

/-- Any $\Delta$-filtration `F` of a finitely generated module $M$ over a homological system admits
a rearrangement $F'$ of $M$ having the same length and factor multiplicities such that the heights
of the successive factors are non-increasing: $h(\omega_j) \le h(\omega_i)$ whenever $i \le j$. -/
theorem exists_deltaFiltration_antitone_height
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) :
    ∃ F' : DeltaFiltration Δ M,
      F'.length = F.length ∧
        (∀ ω : Ω, F'.multiplicity ω = F.multiplicity ω) ∧
        (∀ i j : Fin F'.length, i ≤ j →
          preorderHeight (F'.factorIndex j) ≤ preorderHeight (F'.factorIndex i)) := by
  have hmain : ∀ m : ℕ, ∀ F₀ : DeltaFiltration Δ M,
      inversionCount (fun i : Fin F₀.length => preorderHeight (F₀.factorIndex i)) = m →
      ∃ F' : DeltaFiltration Δ M,
        F'.length = F₀.length ∧
          (∀ ω : Ω, F'.multiplicity ω = F₀.multiplicity ω) ∧
          (∀ i j : Fin F'.length, i ≤ j →
            preorderHeight (F'.factorIndex j) ≤ preorderHeight (F'.factorIndex i)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro F₀ hm
      by_cases hant : ∀ i j : Fin F₀.length, i ≤ j →
          preorderHeight (F₀.factorIndex j) ≤ preorderHeight (F₀.factorIndex i)
      · exact ⟨F₀, rfl, fun _ => rfl, hant⟩
      · obtain ⟨k, hk, hlt⟩ :=
          exists_adjacent_lt_of_not_antitone
            (fun i : Fin F₀.length => preorderHeight (F₀.factorIndex i)) hant
        let F₁ := F₀.swapAdjacent k hk hlt
        have hcomp :
            (fun i : Fin F₁.length => preorderHeight (F₁.factorIndex i)) =
              (fun i : Fin F₀.length => preorderHeight (F₀.factorIndex i)) ∘
                Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
          ext i
          exact congrArg preorderHeight (F₀.swapAdjacent_factorIndex_eq_swap k hk hlt i)
        have hlt_inv :
            inversionCount (fun i : Fin F₁.length => preorderHeight (F₁.factorIndex i)) < m := by
          rw [hcomp, ← hm]
          exact inversionCount_swap_lt
            (fun i : Fin F₀.length => preorderHeight (F₀.factorIndex i)) k hk hlt
        obtain ⟨F', hlen, hmult, hant'⟩ := ih _ hlt_inv F₁ rfl
        exact ⟨F', hlen.trans (F₀.swapAdjacent_length k hk hlt),
          fun ω => (hmult ω).trans (F₀.swapAdjacent_multiplicity k hk hlt ω), hant'⟩
  exact hmain _ F rfl

/-- Any $\Delta$-filtration `F` of a finitely generated module $M$ over a homological system admits
a $\Delta$-filtration $F'$ of $M$ of the same length and factor multiplicities $\ell_\omega(F') =
\ell_\omega(F)$ such that whenever $i \le j$, $M'_{i+1} \⧸ M'_i \simeq_\Lambda \Delta_\omega$, and
$M'_{j+1} \⧸ M'_j \simeq_\Lambda \Delta_{\omega'}$, one has $h(\omega') \le h(\omega)$. -/
theorem exists_deltaFiltration_height_ge
    {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) :
    ∃ F' : DeltaFiltration Δ M,
      F'.length = F.length ∧
        (∀ ω : Ω, F'.multiplicity ω = F.multiplicity ω) ∧
        (∀ (i j : Fin F'.length) {ω ω' : Ω}, i ≤ j →
          Nonempty (F'.subquotient i ≃ₗ[Λ] Δ ω) →
          Nonempty (F'.subquotient j ≃ₗ[Λ] Δ ω') →
          preorderHeight ω' ≤ preorderHeight ω) := by
  obtain ⟨F', hlen, hmult, hant⟩ := exists_deltaFiltration_antitone_height F
  refine ⟨F', hlen, hmult, fun i j {ω ω'} hij hi hj => ?_⟩
  rw [← F'.factorIndex_eq_of_iso hi, ← F'.factorIndex_eq_of_iso hj]
  exact hant i j hij

end Papers.arxiv_2105_02355
