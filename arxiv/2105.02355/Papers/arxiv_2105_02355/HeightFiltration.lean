module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2105_02355.Arrangement
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Height Filtrations ($h$-Filtrations)

This module formalizes $h$-filtrations of finitely generated modules over a homological system
$(\Delta; \Omega, \le)$, proving both their existence for $\Delta$-filtered modules and the
uniqueness of their filtration steps and factor multiplicities (``) under standard
Lean axioms (`arXiv:2105.02355v1`).

Given a finite homological system $(\Delta; \Omega, \le)$ whose preorder height function has
maximum $a = \mathrm{preorderMaxHeight}\;\Omega$, an $h$-filtration of $M$ is a descending chain
of submodules
$$M = W_0 \supseteq W_1 \supseteq \cdots \supseteq W_a = \{0\}$$
indexed by `Fin (preorderMaxHeight Ω + 1)` such that each successive subquotient
$W_i / W_{i+1}$ is isomorphic to a direct sum
$\bigoplus_{h(\omega) = i + 1} \Delta_\omega^{n_\omega}$ for multiplicities
$n_\omega \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2105_02355.HeightFiltration`: structure bundling a descending filtration
  indexed by `Fin (preorderMaxHeight Ω + 1)`, multiplicity function `mult : Ω → ℕ`, and
  subquotient direct-sum decompositions.
* `Papers.arxiv_2105_02355.HeightFiltration.subquotient`,
  `Papers.arxiv_2105_02355.HeightFiltration.subquotient_def`,
  `Papers.arxiv_2105_02355.HeightFiltration.step_succ_le`,
  `Papers.arxiv_2105_02355.HeightFiltration.congr`,
  `Papers.arxiv_2105_02355.HeightFiltration.congr_mult`: subquotient API and equivalence
  transport for $h$-filtrations.
* `Papers.arxiv_2105_02355.exists_heightFiltration_of_deltaFiltration` and
  `Papers.arxiv_2105_02355.exists_heightFiltration`: existence of an $h$-filtration for any
  $\Delta$-filtration or $\Delta$-filtered module, preserving factor multiplicities.
* `Papers.arxiv_2105_02355.heightFiltration_step_eq`: uniqueness of the filtration steps
  `W.step k` in a homological system, proved by descending induction via trace submodules.
* `Papers.arxiv_2105_02355.heightFiltration_mult_eq`: uniqueness of the multiplicities
  `W.mult ω` over an Artinian ring via Krull–Schmidt decomposition of each subquotient.

## Source correspondence

* `main.tex`:
  - Definition of $h$-filtrations and Proposition `\ref{slices}` (lines 213–237):
    `HeightFiltration`, `exists_heightFiltration_of_deltaFiltration`, `exists_heightFiltration`,
    `heightFiltration_step_eq`, and `heightFiltration_mult_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

open CategoryTheory DirectSum

universe u v

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-! ### Height filtrations and basic API -/

/-- An $h$-filtration of a finitely generated $\Lambda$-module $M$ with respect to a family
$\Delta = \{\Delta_\omega\}_{\omega \in \Omega}$ is a descending chain of submodules
$M = W_0 \supseteq W_1 \supseteq \cdots \supseteq W_a = \{0\}$ indexed by
`Fin (preorderMaxHeight Ω + 1)` together with multiplicities `mult : Ω → ℕ` such that each
successive subquotient $W_i / W_{i+1}$ is isomorphic to
$\bigoplus_{h(\omega) = i + 1} \Delta_\omega^{\mathrm{mult}(\omega)}$. -/
@[ext]
structure HeightFiltration {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) where
  /-- The descending chain of submodules $W_0, W_1, \dots, W_a \le M$. -/
  step : Fin (preorderMaxHeight Ω + 1) → Submodule Λ M
  /-- The top step $W_0$ is the whole module $\top$. -/
  step_zero : step 0 = ⊤
  /-- The bottom step $W_a$ is the zero submodule $\bot$. -/
  step_last : step ⟨preorderMaxHeight Ω, Nat.lt_succ_self _⟩ = ⊥
  /-- Antitonicity $W_j \le W_i$ whenever $i \le j$. -/
  antitone : Antitone step
  /-- The multiplicity $n_\omega \in \mathbb{N}$ of $\Delta_\omega$ in its height slice. -/
  mult : Ω → ℕ
  /-- Each slice $W_i \⧸ W_{i+1}$ is $\Lambda$-linearly isomorphic to the direct sum of
  $n_\omega$ copies of $\Delta_\omega$ over all $\omega \in \Omega$ of height $i + 1$. -/
  quot_iso : ∀ i : Fin (preorderMaxHeight Ω), Nonempty
    ((↥(step i.castSucc) ⧸ (step i.succ).comap (step i.castSucc).subtype) ≃ₗ[Λ]
      ⨁ ω : { ω : Ω // preorderHeight ω = i.1 + 1 }, Fin (mult ω) → Δ ω)

/-- The $i$-th successive subquotient $W_i \⧸ W_{i+1}$ of an $h$-filtration `W`. -/
abbrev HeightFiltration.subquotient {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (W : HeightFiltration Δ M) (i : Fin (preorderMaxHeight Ω)) : Type v :=
  ↥(W.step i.castSucc) ⧸ (W.step i.succ).comap (W.step i.castSucc).subtype

/-- Unfolding identity for `HeightFiltration.subquotient`. -/
theorem HeightFiltration.subquotient_def {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (W : HeightFiltration Δ M) (i : Fin (preorderMaxHeight Ω)) :
    W.subquotient i =
      (↥(W.step i.castSucc) ⧸ (W.step i.succ).comap (W.step i.castSucc).subtype) :=
  rfl

/-- Each step `W.step i.succ` of an $h$-filtration is contained in `W.step i.castSucc`. -/
theorem HeightFiltration.step_succ_le {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (W : HeightFiltration Δ M) (i : Fin (preorderMaxHeight Ω)) :
    W.step i.succ ≤ W.step i.castSucc :=
  W.antitone (Fin.castSucc_le_succ i)

/-- Transport of an $h$-filtration along a $\Lambda$-linear equivalence $M \simeq_\Lambda M'$. -/
noncomputable def HeightFiltration.congr {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} {M M' : FGModuleCat.{v} Λ}
    (W : HeightFiltration Δ M) (e : M ≃ₗ[Λ] M') :
    HeightFiltration Δ M' where
  step := fun k => (W.step k).map (e : M →ₗ[Λ] M')
  step_zero := by
    rw [W.step_zero, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  step_last := by simp [W.step_last]
  antitone := fun _ _ hab => Submodule.map_mono (W.antitone hab)
  mult := W.mult
  quot_iso := fun i => by
    obtain ⟨iso⟩ := W.quot_iso i
    exact ⟨(LinearMap.mapSubquotientEquivOfInjective (e : M →ₗ[Λ] M') e.injective
      (W.step i.succ) (W.step i.castSucc)).trans iso⟩

/-- Transporting an $h$-filtration along a $\Lambda$-linear equivalence preserves its
multiplicities. -/
@[simp]
theorem HeightFiltration.congr_mult {Λ : Type u} [Ring Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} {M M' : FGModuleCat.{v} Λ}
    (W : HeightFiltration Δ M) (e : M ≃ₗ[Λ] M') :
    (W.congr e).mult = W.mult :=
  rfl

/-! ### Subquotient short exact sequences and `Ext^1` helpers -/

private noncomputable def moduleCatIsoOfLinearEquiv {Λ : Type u} [Ring Λ]
    {X Y : Type v} [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]
    (e : X ≃ₗ[Λ] Y) : ModuleCat.of Λ X ≅ ModuleCat.of Λ Y where
  hom := ModuleCat.ofHom e.toLinearMap
  inv := ModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y => e.apply_symm_apply y)

private def subquotientIncl {Λ : Type u} [Ring Λ] {M : Type v} [AddCommGroup M] [Module Λ M]
    (A : Submodule Λ M) {B C : Submodule Λ M} (hBC : B ≤ C) :
    (↥B ⧸ A.comap B.subtype) →ₗ[Λ] (↥C ⧸ A.comap C.subtype) :=
  Submodule.mapQ (A.comap B.subtype) (A.comap C.subtype) (Submodule.inclusion hBC)
    (fun _ hx => hx)

private def subquotientProj {Λ : Type u} [Ring Λ] {M : Type v} [AddCommGroup M] [Module Λ M]
    {A B : Submodule Λ M} (C : Submodule Λ M) (hAB : A ≤ B) :
    (↥C ⧸ A.comap C.subtype) →ₗ[Λ] (↥C ⧸ B.comap C.subtype) :=
  Submodule.mapQ (A.comap C.subtype) (B.comap C.subtype) LinearMap.id (Submodule.comap_mono hAB)

private theorem subquotientIncl_injective {Λ : Type u} [Ring Λ] {M : Type v}
    [AddCommGroup M] [Module Λ M] (A : Submodule Λ M) {B C : Submodule Λ M} (hBC : B ≤ C) :
    Function.Injective (subquotientIncl A hBC) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk (Submodule.inclusion hBC x) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr hq

private theorem subquotientProj_surjective {Λ : Type u} [Ring Λ] {M : Type v}
    [AddCommGroup M] [Module Λ M] {A B : Submodule Λ M} (C : Submodule Λ M) (hAB : A ≤ B) :
    Function.Surjective (subquotientProj C hAB) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩

private theorem subquotientIncl_exact_subquotientProj {Λ : Type u} [Ring Λ] {M : Type v}
    [AddCommGroup M] [Module Λ M] {A B C : Submodule Λ M} (hAB : A ≤ B) (hBC : B ≤ C) :
    Function.Exact (subquotientIncl A hBC) (subquotientProj C hAB) := by
  rw [LinearMap.exact_iff]
  ext z
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Submodule.Quotient.mk y = (0 : ↥C ⧸ B.comap C.subtype) ↔ _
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

private noncomputable def moduleCatBiprodIsoProd {Λ : Type u} [Ring Λ]
    (K Q : Type v) [AddCommGroup K] [Module Λ K] [AddCommGroup Q] [Module Λ Q] :
    (ModuleCat.of Λ K ⊞ ModuleCat.of Λ Q : ModuleCat.{v} Λ) ≅ ModuleCat.of Λ (K × Q) where
  hom := CategoryTheory.Limits.biprod.desc
    (ModuleCat.ofHom (LinearMap.inl Λ K Q)) (ModuleCat.ofHom (LinearMap.inr Λ K Q))
  inv := CategoryTheory.Limits.biprod.lift
    (ModuleCat.ofHom (LinearMap.fst Λ K Q)) (ModuleCat.ofHom (LinearMap.snd Λ K Q))
  hom_inv_id := CategoryTheory.Limits.biprod.hom_ext' _ _
    (CategoryTheory.Limits.biprod.hom_ext _ _ (by simp; rfl) (by simp; rfl))
    (CategoryTheory.Limits.biprod.hom_ext _ _ (by simp; rfl) (by simp; rfl))
  inv_hom_id := by
    rw [CategoryTheory.Limits.biprod.lift_desc]
    refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x, y⟩ => ?_)
    simp

private theorem subsingleton_ext_of_prod_equiv {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    (X : ModuleCat.{v} Λ) {K E Q : Type v}
    [AddCommGroup K] [Module Λ K] [AddCommGroup E] [Module Λ E] [AddCommGroup Q] [Module Λ Q]
    (e : E ≃ₗ[Λ] K × Q)
    (hK : Subsingleton (CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ K) 1))
    (hQ : Subsingleton (CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ Q) 1)) :
    Subsingleton (CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ E) 1) := by
  let eBiprod : ModuleCat.of Λ E ≅ ModuleCat.of Λ K ⊞ ModuleCat.of Λ Q :=
    (moduleCatIsoOfLinearEquiv e).trans (moduleCatBiprodIsoProd K Q).symm
  have hProd : Subsingleton
      (CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ K) 1 ×
        CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ Q) 1) :=
    instSubsingletonProd
  have hBiprod : Subsingleton
      (CategoryTheory.Abelian.Ext.{v} X (ModuleCat.of Λ K ⊞ ModuleCat.of Λ Q) 1) :=
    @Equiv.subsingleton _ _
      (CategoryTheory.Abelian.Ext.addEquivBiprod (X := X)
        (Y₁ := ModuleCat.of Λ K) (Y₂ := ModuleCat.of Λ Q) (n := 1)).toEquiv
      hProd
  exact subsingleton_ext_of_iso (Iso.refl _) eBiprod.symm hBiprod

private noncomputable def directSumFinSuccEquiv (Λ : Type u) [Ring Λ] {n : ℕ}
    (M : Fin (n + 1) → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module Λ (M k)] :
    ((⨁ k : Fin n, M k.castSucc) × M ⟨n, Nat.lt_succ_self n⟩) ≃ₗ[Λ]
      ⨁ k : Fin (n + 1), M k := by
  classical
  let optEquiv : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun x => match x with
        | none => ⟨n, Nat.lt_succ_self n⟩
        | some k => k.castSucc
      invFun := fun k => if h : k.1 < n then some ⟨k.1, h⟩ else none
      left_inv := by
        rintro (a | k)
        · simp
        · simp
      right_inv := by
        intro k
        by_cases h : k.1 < n
        · simp [h]
        · have hk : n = k.1 := by omega
          simp only [h, ↓reduceDIte]
          exact Fin.ext hk }
  exact (LinearEquiv.prodComm Λ _ _).trans
    ((DirectSum.lequivProdDirectSum (R := Λ) (α := fun x => M (optEquiv x))).symm.trans
      (DirectSum.lequivCongrLeft Λ optEquiv.symm).symm)

/-! ### Existence of $h$-filtrations -/

private theorem deltaFiltration_interval_aux
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F' : DeltaFiltration Δ M) (p c n : ℕ) :
    ∀ (hp : p + n ≤ F'.length)
      (_hconst : ∀ k : Fin n, preorderHeight (F'.factorIndex ⟨p + k.1, by omega⟩) = c),
      (∀ ω : Ω, c ≤ preorderHeight ω →
        Subsingleton (CategoryTheory.Abelian.Ext.{v}
          (ModuleCat.of Λ (Δ ω))
          (ModuleCat.of Λ (↥(F'.step ⟨p + n, Nat.lt_succ_of_le hp⟩) ⧸
            (F'.step ⟨p, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right p n) hp)⟩).comap
              (F'.step ⟨p + n, Nat.lt_succ_of_le hp⟩).subtype)) 1)) ∧
      Nonempty ((↥(F'.step ⟨p + n, Nat.lt_succ_of_le hp⟩) ⧸
        (F'.step ⟨p, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right p n) hp)⟩).comap
          (F'.step ⟨p + n, Nat.lt_succ_of_le hp⟩).subtype) ≃ₗ[Λ]
        ⨁ k : Fin n, Δ (F'.factorIndex ⟨p + k.1, by omega⟩)) := by
  induction n with
  | zero =>
    intro hp _
    let P := F'.step ⟨p, Nat.lt_succ_of_le hp⟩
    let Q₀ := ↥P ⧸ P.comap P.subtype
    have htop : P.comap P.subtype = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ => hx
    have hsub : Subsingleton Q₀ := Submodule.Quotient.subsingleton_iff.mpr htop
    refine ⟨fun ω _ => ?_, ⟨?_⟩⟩
    · change Subsingleton (CategoryTheory.Abelian.Ext.{v}
        (ModuleCat.of Λ (Δ ω)) (ModuleCat.of Λ Q₀) 1)
      have hid : (𝟙 (ModuleCat.of Λ Q₀)) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
      refine subsingleton_of_forall_eq 0 fun x => ?_
      rw [← CategoryTheory.Abelian.Ext.comp_mk₀_id x, hid,
        CategoryTheory.Abelian.Ext.mk₀_zero, CategoryTheory.Abelian.Ext.comp_zero]
    · exact
        { toFun := 0
          invFun := 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          map_smul' := fun _ _ => Subsingleton.elim _ _ }
  | succ n ih =>
    intro hp hconst
    have hp' : p + n ≤ F'.length := by omega
    have hconst' : ∀ k : Fin n, preorderHeight (F'.factorIndex ⟨p + k.1, by omega⟩) = c :=
      fun k => hconst ⟨k.1, by omega⟩
    obtain ⟨ihExt, ⟨ihIso⟩⟩ := ih hp' hconst'
    let A := F'.step ⟨p, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right p (n + 1)) hp)⟩
    let B := F'.step ⟨p + n, Nat.lt_succ_of_le hp'⟩
    let C := F'.step ⟨p + (n + 1), Nat.lt_succ_of_le hp⟩
    have hAB : A ≤ B := F'.step_mono (Fin.mk_le_mk.mpr (by omega))
    have hBC : B ≤ C := F'.step_mono (Fin.mk_le_mk.mpr (by omega))
    let f := subquotientIncl A hBC
    let g := subquotientProj C hAB
    have hf := subquotientIncl_injective A hBC
    have hg := subquotientProj_surjective C hAB
    have hex := subquotientIncl_exact_subquotientProj hAB hBC
    let j : Fin F'.length := ⟨p + n, by omega⟩
    have hjB : B = F'.step j.castSucc := rfl
    have hjC : C = F'.step j.succ := congrArg F'.step (Fin.ext (Nat.add_assoc p n 1))
    obtain ⟨ej⟩ := F'.subquotient_iso_factorIndex j
    let eBC : (↥C ⧸ B.comap C.subtype) ≃ₗ[Λ] Δ (F'.factorIndex j) :=
      (Submodule.subquotientEquivOfEq B C (F'.step j.castSucc) (F'.step j.succ) hjB hjC).trans ej
    have hj_height : preorderHeight (F'.factorIndex j) = c := hconst ⟨n, Nat.lt_succ_self n⟩
    have hExt_AB : Subsingleton (CategoryTheory.Abelian.Ext.{v}
        (ModuleCat.of Λ (↥C ⧸ B.comap C.subtype))
        (ModuleCat.of Λ (↥B ⧸ A.comap B.subtype)) 1) :=
      subsingleton_ext_of_iso (moduleCatIsoOfLinearEquiv eBC.symm) (Iso.refl _)
        (ihExt (F'.factorIndex j) (hj_height ▸ le_rfl))
    obtain ⟨eProd⟩ := exists_linearEquiv_prod_of_subsingleton_ext f g hf hg hex hExt_AB
    have hExt : ∀ ω : Ω, c ≤ preorderHeight ω →
        Subsingleton (CategoryTheory.Abelian.Ext.{v}
          (ModuleCat.of Λ (Δ ω))
          (ModuleCat.of Λ (↥C ⧸ A.comap C.subtype)) 1) := by
      intro ω hω
      have hExt_j : Subsingleton (CategoryTheory.Abelian.Ext.{v}
          (ModuleCat.of Λ (Δ ω)) (ModuleCat.of Λ (Δ (F'.factorIndex j))) 1) :=
        IsHomologicalSystem.subsingleton_ext_of_height_ge (hj_height.symm ▸ hω)
      have hExt_BC : Subsingleton (CategoryTheory.Abelian.Ext.{v}
          (ModuleCat.of Λ (Δ ω)) (ModuleCat.of Λ (↥C ⧸ B.comap C.subtype)) 1) :=
        subsingleton_ext_of_iso (Iso.refl _) (moduleCatIsoOfLinearEquiv eBC.symm) hExt_j
      exact subsingleton_ext_of_prod_equiv (ModuleCat.of Λ (Δ ω)) eProd (ihExt ω hω) hExt_BC
    refine ⟨hExt, ⟨?_⟩⟩
    let Mfam : Fin (n + 1) → Type v := fun k => Δ (F'.factorIndex ⟨p + k.1, by omega⟩)
    let eStep : (↥C ⧸ A.comap C.subtype) ≃ₗ[Λ] ↥C ⧸ A.comap C.subtype := LinearEquiv.refl Λ _
    exact eStep.trans (eProd.trans ((ihIso.prodCongr eBC).trans (directSumFinSuccEquiv Λ Mfam)))

private theorem mem_downward_finset_iff_val_lt_card {m : ℕ} (A : Finset (Fin m))
    (hdown : ∀ {a b : Fin m}, a ≤ b → b ∈ A → a ∈ A) (j : Fin m) :
    j ∈ A ↔ j.1 < A.card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ A := fun x hx => hdown (Finset.mem_Iic.mp hx) hj
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hj
    have hsub : A ⊆ Finset.Iio j := by
      intro x hx
      rw [Finset.mem_Iio]
      by_contra hle
      exact hj (hdown (not_lt.mp hle) hx)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

private noncomputable def reindexHeightSliceEquiv
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F' : DeltaFiltration Δ M)
    (p q c : ℕ) (hpq : p ≤ q) (hq : q ≤ F'.length)
    (hmem : ∀ j : Fin F'.length, preorderHeight (F'.factorIndex j) = c ↔ p ≤ j.1 ∧ j.1 < q) :
    (⨁ k : Fin (q - p), Δ (F'.factorIndex ⟨p + k.1, by omega⟩)) ≃ₗ[Λ]
      ⨁ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω) → Δ ω := by
  classical
  let Idx := { j : Fin F'.length // preorderHeight (F'.factorIndex j) = c }
  let eFinIdx : Fin (q - p) ≃ Idx :=
    { toFun := fun k => ⟨⟨p + k.1, by omega⟩, (hmem ⟨p + k.1, by omega⟩).mpr
        ⟨by dsimp only; omega, by dsimp only; have hk := k.isLt; omega⟩⟩
      invFun := fun ⟨j, hj⟩ => ⟨j.1 - p, by have := (hmem j).mp hj; omega⟩
      left_inv := fun k => Fin.ext (by simp)
      right_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by
        have := (hmem j).mp hj
        simp only
        omega)) }
  let eIdxSigma :
      Idx ≃ Σ ω : { ω : Ω // preorderHeight ω = c },
        { j : Fin F'.length // F'.factorIndex j = ω.1 } :=
    { toFun := fun ⟨j, hj⟩ => ⟨⟨F'.factorIndex j, hj⟩, ⟨j, rfl⟩⟩
      invFun := fun ⟨⟨_, hω⟩, ⟨j, hj⟩⟩ => ⟨j, hj.symm ▸ hω⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨ω, hω⟩, ⟨j, hj⟩⟩
        dsimp only at hj
        subst hj
        rfl }
  let eFiber : ∀ ω : { ω : Ω // preorderHeight ω = c },
      { j : Fin F'.length // F'.factorIndex j = ω.1 } ≃ Fin (F'.multiplicity ω.1) := fun ω =>
    let eSub : { j : Fin F'.length // F'.factorIndex j = ω.1 } ≃
        { j : Fin F'.length // Nonempty (F'.subquotient j ≃ₗ[Λ] Δ ω.1) } :=
      Equiv.subtypeEquivRight fun j =>
        ⟨fun h => h ▸ F'.subquotient_iso_factorIndex j, F'.factorIndex_eq_of_iso⟩
    let hcard : Fintype.card { j : Fin F'.length // F'.factorIndex j = ω.1 } =
        F'.multiplicity ω.1 := by
      rw [DeltaFiltration.multiplicity_def, Nat.card_eq_fintype_card]
      exact Fintype.card_congr eSub
    Fintype.equivFinOfCardEq hcard
  let eTotal : Fin (q - p) ≃
      Σ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1) :=
    eFinIdx.trans (eIdxSigma.trans (Equiv.sigmaCongrRight eFiber))
  have hidx_eq : ∀ s : (Σ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1)),
      F'.factorIndex ⟨p + (eTotal.symm s).1, by omega⟩ = s.1.1 := by
    intro s
    have h1 : (eFinIdx (eTotal.symm s)).1 = ⟨p + (eTotal.symm s).1, by omega⟩ := rfl
    have h2 : (eIdxSigma (eFinIdx (eTotal.symm s))).1.1 =
        F'.factorIndex ⟨p + (eTotal.symm s).1, by omega⟩ := rfl
    have h3 : (eTotal (eTotal.symm s)).1.1 = (eIdxSigma (eFinIdx (eTotal.symm s))).1.1 := rfl
    rw [eTotal.apply_symm_apply s] at h3
    exact h3.symm
  let eCongr :
      (⨁ s : (Σ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1)),
        Δ (F'.factorIndex ⟨p + (eTotal.symm s).1, by omega⟩)) ≃ₗ[Λ]
      (⨁ s : (Σ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1)),
        Δ s.1.1) :=
    DirectSum.congrLinearEquiv fun s =>
      FGModuleCat.isoToLinearEquiv (eqToIso (congrArg Δ (hidx_eq s)))
  let eCurry :
      (⨁ s : (Σ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1)),
        Δ s.1.1) ≃ₗ[Λ]
      (⨁ ω : { ω : Ω // preorderHeight ω = c }, ⨁ _ : Fin (F'.multiplicity ω.1), Δ ω.1) :=
    DirectSum.sigmaLcurryEquiv Λ
      (δ := fun (ω : { ω : Ω // preorderHeight ω = c }) (_ : Fin (F'.multiplicity ω.1)) =>
        (Δ ω.1 : Type v))
  let ePi :
      (⨁ ω : { ω : Ω // preorderHeight ω = c }, ⨁ _ : Fin (F'.multiplicity ω.1), Δ ω.1) ≃ₗ[Λ]
      (⨁ ω : { ω : Ω // preorderHeight ω = c }, Fin (F'.multiplicity ω.1) → Δ ω.1) :=
    DirectSum.congrLinearEquiv fun ω =>
      DirectSum.linearEquivFunOnFintype Λ (Fin (F'.multiplicity ω.1)) (fun _ => Δ ω.1)
  exact (DirectSum.lequivCongrLeft Λ eTotal).trans (eCongr.trans (eCurry.trans ePi))

/-- Every $\Delta$-filtration `F` of a finitely generated module $M$ over a homological system
induces an $h$-filtration `W` of $M$ whose multiplicities `W.mult ω` agree with `F.multiplicity ω`
for all $\omega \in \Omega$. -/
theorem exists_heightFiltration_of_deltaFiltration
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) :
    ∃ W : HeightFiltration Δ M, ∀ ω : Ω, W.mult ω = F.multiplicity ω := by
  classical
  obtain ⟨F', _, hmult, hant⟩ := exists_deltaFiltration_antitone_height F
  let S : ℕ → Finset (Fin F'.length) := fun k =>
    Finset.univ.filter fun j : Fin F'.length => k < preorderHeight (F'.factorIndex j)
  let cut : ℕ → ℕ := fun k => (S k).card
  have hS_down : ∀ k : ℕ, ∀ {a b : Fin F'.length}, a ≤ b → b ∈ S k → a ∈ S k := by
    intro k a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ a, lt_of_lt_of_le hb.2 (hant a b hab)⟩
  have hmem_cut : ∀ (k : ℕ) (j : Fin F'.length),
      k < preorderHeight (F'.factorIndex j) ↔ j.1 < cut k := by
    intro k j
    rw [← mem_downward_finset_iff_val_lt_card (S k) (hS_down k) j]
    simp [S]
  have hcut_le : ∀ k : ℕ, cut k ≤ F'.length := fun k =>
    (Finset.card_filter_le _ _).trans (Finset.card_fin F'.length).le
  have hcut_zero : cut 0 = F'.length := by
    have hS0 : S 0 = Finset.univ := by
      ext j
      simp [S, preorderHeight_pos]
    simp [cut, hS0]
  have hcut_max : cut (preorderMaxHeight Ω) = 0 := by
    have hSmax : S (preorderMaxHeight Ω) = ∅ := by
      ext j
      simp [S, not_lt.mpr (preorderHeight_le_preorderMaxHeight (F'.factorIndex j))]
    simp [cut, hSmax]
  have hcut_anti : Antitone cut := by
    intro k₁ k₂ hk
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt hk hj.2⟩
  let W : HeightFiltration Δ M :=
    { step := fun k => F'.step ⟨cut k.1, Nat.lt_succ_of_le (hcut_le k.1)⟩
      step_zero := by
        have hidx : (⟨cut 0, Nat.lt_succ_of_le (hcut_le 0)⟩ : Fin (F'.length + 1)) =
            ⟨F'.length, Nat.lt_succ_self _⟩ := Fin.ext hcut_zero
        change F'.step ⟨cut 0, Nat.lt_succ_of_le (hcut_le 0)⟩ = ⊤
        rw [hidx, F'.step_last]
      step_last := by
        have hidx : (⟨cut (preorderMaxHeight Ω),
            Nat.lt_succ_of_le (hcut_le (preorderMaxHeight Ω))⟩ : Fin (F'.length + 1)) = 0 :=
          Fin.ext hcut_max
        change F'.step ⟨cut (preorderMaxHeight Ω),
          Nat.lt_succ_of_le (hcut_le (preorderMaxHeight Ω))⟩ = ⊥
        rw [hidx, F'.step_zero]
      antitone := fun k₁ k₂ hk => F'.step_mono (Fin.mk_le_mk.mpr (hcut_anti hk))
      mult := F'.multiplicity
      quot_iso := fun i => by
        let p := cut (i.1 + 1)
        let q := cut i.1
        have hpq : p ≤ q := hcut_anti (Nat.le_succ i.1)
        have hq : q ≤ F'.length := hcut_le i.1
        have hmem_slice : ∀ j : Fin F'.length,
            preorderHeight (F'.factorIndex j) = i.1 + 1 ↔ p ≤ j.1 ∧ j.1 < q := by
          intro j
          dsimp only [p, q]
          rw [← not_lt, ← hmem_cut i.1 j, ← hmem_cut (i.1 + 1) j]
          omega
        have hconst : ∀ k : Fin (q - p),
            preorderHeight (F'.factorIndex ⟨p + k.1, by omega⟩) = i.1 + 1 := fun k =>
          (hmem_slice ⟨p + k.1, by omega⟩).mpr
            ⟨by dsimp only; omega, by dsimp only; have hk := k.isLt; omega⟩
        obtain ⟨_, ⟨eInt⟩⟩ :=
          deltaFiltration_interval_aux F' p (i.1 + 1) (q - p) (by omega) hconst
        have hp_eq : (⟨p + (q - p), by omega⟩ : Fin (F'.length + 1)) =
            ⟨cut i.castSucc.1, Nat.lt_succ_of_le (hcut_le i.castSucc.1)⟩ :=
          Fin.ext (by simp only [q, Fin.val_castSucc]; omega)
        have hq_eq : (⟨p, by omega⟩ : Fin (F'.length + 1)) =
            ⟨cut i.succ.1, Nat.lt_succ_of_le (hcut_le i.succ.1)⟩ :=
          Fin.ext rfl
        let eEq := Submodule.subquotientEquivOfEq
          (F'.step ⟨cut i.succ.1, Nat.lt_succ_of_le (hcut_le i.succ.1)⟩)
          (F'.step ⟨cut i.castSucc.1, Nat.lt_succ_of_le (hcut_le i.castSucc.1)⟩)
          (F'.step ⟨p, by omega⟩) (F'.step ⟨p + (q - p), by omega⟩)
          (congrArg F'.step hq_eq.symm) (congrArg F'.step hp_eq.symm)
        exact ⟨eEq.trans (eInt.trans
          (reindexHeightSliceEquiv F' p q (i.1 + 1) hpq hq hmem_slice))⟩ }
  exact ⟨W, hmult⟩

/-- Every $\Delta$-filtered module over a homological system admits an $h$-filtration. -/
theorem exists_heightFiltration
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (hM : IsDeltaFiltered Δ M) :
    Nonempty (HeightFiltration Δ M) := by
  obtain ⟨F⟩ := hM
  exact ⟨(exists_heightFiltration_of_deltaFiltration F).choose⟩

/-! ### Uniqueness of $h$-filtrations -/

private theorem subsingleton_linearMap_of_shortExact {Λ : Type u} [Ring Λ]
    {L A B C : Type v} [AddCommGroup L] [Module Λ L]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    {f : A →ₗ[Λ] B} {g : B →ₗ[Λ] C}
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hA : Subsingleton (L →ₗ[Λ] A)) (hC : Subsingleton (L →ₗ[Λ] C)) :
    Subsingleton (L →ₗ[Λ] B) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  have hgφ : g.comp φ = 0 := @Subsingleton.elim _ hC (g.comp φ) 0
  have hmem : ∀ x : L, φ x ∈ LinearMap.range f := fun x =>
    (hex (φ x)).mp (by rw [← LinearMap.comp_apply, hgφ, LinearMap.zero_apply])
  choose ψ hψ using hmem
  let ψLin : L →ₗ[Λ] A :=
    { toFun := ψ
      map_add' := fun x y => hf (by rw [map_add, hψ, hψ, hψ, map_add])
      map_smul' := fun r x => hf (by rw [map_smul, hψ, hψ, map_smul]; rfl) }
  have hψ0 : ψLin = 0 := @Subsingleton.elim _ hA ψLin 0
  ext x
  have hx0 : ψ x = 0 := LinearMap.congr_fun hψ0 x
  rw [← hψ x, hx0, map_zero, LinearMap.zero_apply]

private theorem subsingleton_linearMap_directSum {Λ : Type u} [Ring Λ]
    {L : Type v} [AddCommGroup L] [Module Λ L]
    {ι : Type*} (n : ι → ℕ) (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    (h : ∀ i : ι, Subsingleton (L →ₗ[Λ] M i)) :
    Subsingleton (L →ₗ[Λ] ⨁ i : ι, Fin (n i) → M i) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  ext x i k
  let proj : (⨁ j : ι, Fin (n j) → M j) →ₗ[Λ] M i :=
    (LinearMap.proj k).comp (DirectSum.component Λ ι (fun j => Fin (n j) → M j) i)
  have hcomp : proj.comp φ = 0 := @Subsingleton.elim _ (h i) (proj.comp φ) 0
  exact LinearMap.congr_fun hcomp x

private theorem subsingleton_linearMap_of_directSum_domain {Λ : Type u} [Ring Λ]
    {R : Type v} [AddCommGroup R] [Module Λ R]
    {ι : Type*} (n : ι → ℕ) (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    (h : ∀ i : ι, Subsingleton (M i →ₗ[Λ] R)) :
    Subsingleton ((⨁ i : ι, Fin (n i) → M i) →ₗ[Λ] R) := by
  classical
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  apply DirectSum.linearMap_ext
  intro i
  let ePi := DirectSum.linearEquivFunOnFintype Λ (Fin (n i)) (fun _ => M i)
  have hpi : (φ.comp (DirectSum.lof Λ ι (fun j => Fin (n j) → M j) i)).comp ePi.toLinearMap =
      0 := by
    apply DirectSum.linearMap_ext
    intro k
    exact @Subsingleton.elim _ (h i) _ 0
  refine LinearMap.ext fun f => ?_
  have h1 := LinearMap.congr_fun hpi (ePi.symm f)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ePi, LinearEquiv.apply_symm_apply,
    LinearMap.zero_apply] at h1
  exact h1

private theorem subsingleton_linearMap_quot_step_of_lt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (W : HeightFiltration Δ M) (ω : Ω)
    (m : ℕ) (hm : m ≤ preorderMaxHeight Ω) (hlt : m < preorderHeight ω) :
    Subsingleton (Δ ω →ₗ[Λ] M ⧸ W.step ⟨m, by omega⟩) := by
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) = 0 := Fin.ext rfl
    have hsub : Subsingleton (M ⧸ W.step ⟨0, by omega⟩) :=
      Submodule.Quotient.subsingleton_iff.mpr (by rw [h0, W.step_zero])
    exact subsingleton_of_forall_eq 0 fun φ =>
      LinearMap.ext fun x => Subsingleton.elim (φ x) 0
  | succ m ih =>
    let j : Fin (preorderMaxHeight Ω) := ⟨m, by omega⟩
    let P := W.step j.succ
    let R := W.step j.castSucc
    have hPR : P ≤ R := W.step_succ_le j
    have hRtop : R ≤ (⊤ : Submodule Λ M) := le_top
    let eTop : (↥(⊤ : Submodule Λ M) ⧸ P.comap (⊤ : Submodule Λ M).subtype) ≃ₗ[Λ] M ⧸ P :=
      Submodule.Quotient.equiv (P.comap (⊤ : Submodule Λ M).subtype) P Submodule.topEquiv
        (by ext x; simp)
    let eTopR : (↥(⊤ : Submodule Λ M) ⧸ R.comap (⊤ : Submodule Λ M).subtype) ≃ₗ[Λ] M ⧸ R :=
      Submodule.Quotient.equiv (R.comap (⊤ : Submodule Λ M).subtype) R Submodule.topEquiv
        (by ext x; simp)
    let f : W.subquotient j →ₗ[Λ] M ⧸ P :=
      eTop.toLinearMap.comp (subquotientIncl P hRtop)
    let g : (M ⧸ P) →ₗ[Λ] (M ⧸ R) :=
      eTopR.toLinearMap.comp ((subquotientProj (⊤ : Submodule Λ M) hPR).comp eTop.symm.toLinearMap)
    have hf : Function.Injective f :=
      eTop.injective.comp (subquotientIncl_injective P hRtop)
    have hex : Function.Exact f g := by
      have hex0 := subquotientIncl_exact_subquotientProj hPR hRtop
      rw [LinearMap.exact_iff] at hex0 ⊢
      ext z
      obtain ⟨y, rfl⟩ := eTop.surjective z
      simp only [f, g, LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, EmbeddingLike.map_eq_zero_iff]
      constructor
      · intro hy
        have hy' : y ∈ LinearMap.range (subquotientIncl P hRtop) := by
          rw [← hex0, LinearMap.mem_ker]
          exact hy
        obtain ⟨a, ha⟩ := hy'
        exact ⟨a, congrArg eTop ha⟩
      · rintro ⟨a, ha⟩
        have ha' : subquotientIncl P hRtop a = y := eTop.injective ha
        rw [← LinearMap.mem_ker, hex0]
        exact ⟨a, ha'⟩
    obtain ⟨eQ⟩ := W.quot_iso j
    have hSubQ : Subsingleton (Δ ω →ₗ[Λ] W.subquotient j) := by
      have hDirect : Subsingleton (Δ ω →ₗ[Λ]
          ⨁ ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 }, Fin (W.mult ω') → Δ ω') :=
        subsingleton_linearMap_directSum
          (fun ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 } => W.mult ω'.1)
          (fun ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 } => Δ ω'.1)
          fun ω' => IsHomologicalSystem.subsingleton_linearMap_of_height_gt (by
            have hω' : preorderHeight ω'.1 = m + 1 := ω'.2
            omega)
      exact ⟨fun φ₁ φ₂ => by
        have h12 : eQ.toLinearMap.comp φ₁ = eQ.toLinearMap.comp φ₂ :=
          @Subsingleton.elim _ hDirect _ _
        ext x
        exact eQ.injective (LinearMap.congr_fun h12 x)⟩
    have hSubR : Subsingleton (Δ ω →ₗ[Λ] M ⧸ R) := ih (by omega) (by omega)
    exact subsingleton_linearMap_of_shortExact hf hex hSubQ hSubR

private theorem heightFiltration_step_le_of_succ_eq
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ}
    (W₁ W₂ : HeightFiltration Δ M) (i : Fin (preorderMaxHeight Ω))
    (hU : W₁.step i.succ = W₂.step i.succ) :
    W₁.step i.castSucc ≤ W₂.step i.castSucc := by
  let U := W₁.step i.succ
  let V₁ := W₁.step i.castSucc
  let V₂ := W₂.step i.castSucc
  have hUV₁ : U ≤ V₁ := W₁.step_succ_le i
  have hUV₂ : U ≤ V₂ := by
    dsimp only [U, V₂]
    rw [hU]
    exact W₂.step_succ_le i
  let Q := M ⧸ U
  let V₁' : Submodule Λ Q := V₁.map U.mkQ
  let V₂' : Submodule Λ Q := V₂.map U.mkQ
  have hkerV₁ : LinearMap.ker (U.mkQ.comp V₁.subtype) = U.comap V₁.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrangeV₁ : LinearMap.range (U.mkQ.comp V₁.subtype) = V₁' := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  obtain ⟨eW₁⟩ := W₁.quot_iso i
  let eV₁ : ↥V₁' ≃ₗ[Λ]
      ⨁ ω : { ω : Ω // preorderHeight ω = i.1 + 1 }, Fin (W₁.mult ω) → Δ ω :=
    ((LinearEquiv.ofEq _ _ hrangeV₁).symm.trans
      ((LinearMap.quotKerEquivRange (U.mkQ.comp V₁.subtype)).symm.trans
        (Submodule.quotEquivOfEq _ _ hkerV₁))).trans eW₁
  let eQV₂ : (Q ⧸ V₂') ≃ₗ[Λ] M ⧸ V₂ := Submodule.quotientQuotientEquivQuotient U V₂ hUV₂
  have hHom_omega : ∀ ω : { ω : Ω // preorderHeight ω = i.1 + 1 },
      Subsingleton (Δ ω.1 →ₗ[Λ] Q ⧸ V₂') := by
    intro ω
    have hSubM : Subsingleton (Δ ω.1 →ₗ[Λ] M ⧸ V₂) :=
      subsingleton_linearMap_quot_step_of_lt W₂ ω.1 i.1 (Nat.le_of_lt i.isLt)
        (by rw [ω.2]; exact Nat.lt_succ_self i.1)
    exact ⟨fun φ₁ φ₂ => by
      have h12 : eQV₂.toLinearMap.comp φ₁ = eQV₂.toLinearMap.comp φ₂ :=
        @Subsingleton.elim _ hSubM _ _
      ext x
      exact eQV₂.injective (LinearMap.congr_fun h12 x)⟩
  have hHom_sum : Subsingleton
      ((⨁ ω : { ω : Ω // preorderHeight ω = i.1 + 1 }, Fin (W₁.mult ω) → Δ ω) →ₗ[Λ] Q ⧸ V₂') :=
    subsingleton_linearMap_of_directSum_domain
      (fun ω : { ω : Ω // preorderHeight ω = i.1 + 1 } => W₁.mult ω.1)
      (fun ω : { ω : Ω // preorderHeight ω = i.1 + 1 } => Δ ω.1) hHom_omega
  have hHom_V₁' : Subsingleton (↥V₁' →ₗ[Λ] Q ⧸ V₂') :=
    ⟨fun φ₁ φ₂ => by
      have h12 : φ₁.comp eV₁.symm.toLinearMap = φ₂.comp eV₁.symm.toLinearMap :=
        @Subsingleton.elim _ hHom_sum _ _
      ext x
      have hx := LinearMap.congr_fun h12 (eV₁ x)
      simpa using hx⟩
  have hV₁'_le : V₁' ≤ V₂' := by
    calc
      V₁' = LinearMap.range V₁'.subtype := (Submodule.range_subtype V₁').symm
      _ ≤ traceSubmodule (Λ := Λ) ↥V₁' Q := range_le_traceSubmodule V₁'.subtype
      _ ≤ V₂' := traceSubmodule_le_of_subsingleton_hom hHom_V₁'
  have hker_le : LinearMap.ker U.mkQ ≤ V₂ := by
    rw [Submodule.ker_mkQ]
    exact hUV₂
  calc
    V₁ ≤ (V₁.map U.mkQ).comap U.mkQ := Submodule.le_comap_map (f := U.mkQ) (p := V₁)
    _ = V₁'.comap U.mkQ := rfl
    _ ≤ V₂'.comap U.mkQ := Submodule.comap_mono hV₁'_le
    _ = V₂ := Submodule.comap_map_eq_self hker_le

/-- In a homological system, any two $h$-filtrations of a module $M$ have the exact same
filtration submodules `W₁.step k = W₂.step k` at every level `k`. -/
theorem heightFiltration_step_eq
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ}
    (W₁ W₂ : HeightFiltration Δ M) (k : Fin (preorderMaxHeight Ω + 1)) :
    W₁.step k = W₂.step k := by
  let a := preorderMaxHeight Ω
  have hdesc : ∀ d : ℕ, ∀ hd : d ≤ a,
      W₁.step ⟨a - d, by omega⟩ = W₂.step ⟨a - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have ha : (⟨a - 0, by omega⟩ : Fin (a + 1)) = ⟨a, Nat.lt_succ_self _⟩ := Fin.ext rfl
      rw [ha, W₁.step_last, W₂.step_last]
    | succ d ih =>
      intro hd
      let i : Fin a := ⟨a - (d + 1), by omega⟩
      have hi_cast : i.castSucc = ⟨a - (d + 1), by omega⟩ := Fin.ext rfl
      have hi_succ : i.succ = ⟨a - d, by omega⟩ := Fin.ext (by simp [i]; omega)
      have hU : W₁.step i.succ = W₂.step i.succ := by
        rw [hi_succ]
        exact ih (by omega)
      rw [← hi_cast]
      exact le_antisymm
        (heightFiltration_step_le_of_succ_eq W₁ W₂ i hU)
        (heightFiltration_step_le_of_succ_eq W₂ W₁ i hU.symm)
  have hk_eq : k = ⟨a - (a - k.1), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hk_eq]
  exact hdesc (a - k.1) (by omega)

private theorem isIndecomposableModule_delta
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ] (ω : Ω) :
    TauCeti.IsIndecomposableModule Λ (Δ ω) := by
  let F := forget₂ (FGModuleCat.{v} Λ) (ModuleCat.{v} Λ)
  have hBij : Function.Bijective
      (F.map : (Δ ω ⟶ Δ ω) → (F.obj (Δ ω) ⟶ F.obj (Δ ω))) :=
    ⟨fun _ _ h => FGModuleCat.hom_ext (ModuleCat.hom_ext_iff.mp h),
     fun f => ⟨FGModuleCat.ofHom f.hom, rfl⟩⟩
  have hInd : Indecomposable (Δ ω).obj :=
    Functor.indecomposable_obj_of_map_bijective F (IsHomologicalSystem.indecomposable ω) hBij
  exact (TauCeti.indecomposable_iff_isIndecomposableModule (Δ ω).obj).mp hInd

private theorem sigma_mk_cast {α : Type*} {β : α → Type*} {b : α} (p : Σ x, β x)
    (h : p.1 = b) :
    (⟨b, cast (congrArg β h) p.2⟩ : Σ x, β x) = p := by
  rcases p with ⟨a, y⟩
  dsimp only at h
  subst h
  rfl

private theorem sigma_snd_cast_eq {α : Type*} {β : α → Type*} {a : α}
    (p q : Σ x, β x) (hp : p.1 = a) (hq : q.1 = a)
    (hpq : (⟨a, cast (congrArg β hp) p.2⟩ : Σ x, β x) = q) :
    cast (congrArg β hq) q.2 = cast (congrArg β hp) p.2 := by
  rcases p with ⟨a₁, x₁⟩
  rcases q with ⟨a₂, x₂⟩
  dsimp only at hp hq
  subst hp hq
  cases hpq
  rfl

/-- Over an Artinian ring $\Lambda$, any two $h$-filtrations of a finitely generated module $M$
over a homological system have the exact same multiplicities `W₁.mult ω = W₂.mult ω`. -/
theorem heightFiltration_mult_eq
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ}
    (W₁ W₂ : HeightFiltration Δ M) (ω : Ω) :
    W₁.mult ω = W₂.mult ω := by
  classical
  have h1 : 1 ≤ preorderHeight ω := one_le_preorderHeight ω
  have h2 : preorderHeight ω ≤ preorderMaxHeight Ω := preorderHeight_le_preorderMaxHeight ω
  let i : Fin (preorderMaxHeight Ω) := ⟨preorderHeight ω - 1, by omega⟩
  let Ωi := { ω' : Ω // preorderHeight ω' = i.1 + 1 }
  let ω₀ : Ωi := ⟨ω, by dsimp only [i]; omega⟩
  have hcast : W₁.step i.castSucc = W₂.step i.castSucc :=
    heightFiltration_step_eq W₁ W₂ i.castSucc
  have hsucc : W₁.step i.succ = W₂.step i.succ :=
    heightFiltration_step_eq W₁ W₂ i.succ
  let eSub : W₁.subquotient i ≃ₗ[Λ] W₂.subquotient i :=
    Submodule.subquotientEquivOfEq _ _ _ _ hsucc hcast
  let uncurryIso : ∀ W : HeightFiltration Δ M,
      W.subquotient i ≃ₗ[Λ] ⨁ p : (Σ ω' : Ωi, Fin (W.mult ω'.1)), Δ p.1.1 := fun W =>
    (W.quot_iso i).some.trans
      ((DirectSum.congrLinearEquiv fun ω' =>
        (DirectSum.linearEquivFunOnFintype Λ (Fin (W.mult ω'.1))
          (fun _ => Δ ω'.1)).symm).trans
        (DirectSum.sigmaLcurryEquiv Λ
          (δ := fun (ω' : Ωi) (_ : Fin (W.mult ω'.1)) => (Δ ω'.1 : Type v))).symm)
  let e₁ := uncurryIso W₁
  let e₂ := eSub.trans (uncurryIso W₂)
  have hNoethM : IsNoetherian Λ M := inferInstance
  have hNoethSub : IsNoetherian Λ (W₁.subquotient i) :=
    isNoetherian_quotient ((W₁.step i.succ).comap (W₁.step i.castSucc).subtype)
  have hArtSub : IsArtinian Λ (W₁.subquotient i) :=
    IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hNoethSub
  obtain ⟨eBij, heIso⟩ := TauCeti.exists_equiv_linearEquiv_of_directSum e₁ e₂
    (fun p => isIndecomposableModule_delta p.1.1)
    (fun q => isIndecomposableModule_delta q.1.1)
  have hfst : ∀ (ω' : Ωi) (x : Fin (W₁.mult ω'.1)), (eBij ⟨ω', x⟩).1 = ω' := by
    intro ω' x
    by_contra hne
    have hne' : ω'.1 ≠ (eBij ⟨ω', x⟩).1.1 := fun h => hne (Subtype.ext h.symm)
    obtain ⟨iso⟩ := heIso ⟨ω', x⟩
    let catIso : Δ ω'.1 ≅ Δ (eBij ⟨ω', x⟩).1.1 :=
      { hom := FGModuleCat.ofHom iso.toLinearMap
        inv := FGModuleCat.ofHom iso.symm.toLinearMap
        hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun z => iso.symm_apply_apply z)
        inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun y => iso.apply_symm_apply y) }
    exact (IsHomologicalSystem.pairwise_noniso hne').false catIso
  have hfst_symm : ∀ (ω' : Ωi) (y : Fin (W₂.mult ω'.1)), (eBij.symm ⟨ω', y⟩).1 = ω' := by
    intro ω' y
    have h := hfst (eBij.symm ⟨ω', y⟩).1 (eBij.symm ⟨ω', y⟩).2
    rw [Sigma.eta, eBij.apply_symm_apply ⟨ω', y⟩] at h
    exact h.symm
  let eFiber : Fin (W₁.mult ω) ≃ Fin (W₂.mult ω) :=
    { toFun := fun x => cast (congrArg (fun ω' : Ωi => Fin (W₂.mult ω'.1)) (hfst ω₀ x))
        (eBij ⟨ω₀, x⟩).2
      invFun := fun y => cast (congrArg (fun ω' : Ωi => Fin (W₁.mult ω'.1)) (hfst_symm ω₀ y))
        (eBij.symm ⟨ω₀, y⟩).2
      left_inv := fun x => by
        dsimp only
        let q := eBij ⟨ω₀, x⟩
        let y : Fin (W₂.mult ω₀.1) :=
          cast (congrArg (fun ω' : Ωi => Fin (W₂.mult ω'.1)) (hfst ω₀ x)) q.2
        have hy : (⟨ω₀, y⟩ : Σ ω' : Ωi, Fin (W₂.mult ω'.1)) = q :=
          sigma_mk_cast q (hfst ω₀ x)
        have hback : eBij.symm ⟨ω₀, y⟩ = ⟨ω₀, x⟩ := by
          rw [hy]
          exact eBij.symm_apply_apply ⟨ω₀, x⟩
        exact (sigma_snd_cast_eq (eBij.symm ⟨ω₀, y⟩) ⟨ω₀, x⟩ (hfst_symm ω₀ y) rfl
          (by rw [sigma_mk_cast _ (hfst_symm ω₀ y), hback])).symm
      right_inv := fun y => by
        dsimp only
        let p := eBij.symm ⟨ω₀, y⟩
        let x : Fin (W₁.mult ω₀.1) :=
          cast (congrArg (fun ω' : Ωi => Fin (W₁.mult ω'.1)) (hfst_symm ω₀ y)) p.2
        have hx : (⟨ω₀, x⟩ : Σ ω' : Ωi, Fin (W₁.mult ω'.1)) = p :=
          sigma_mk_cast p (hfst_symm ω₀ y)
        have hback : eBij ⟨ω₀, x⟩ = ⟨ω₀, y⟩ := by
          rw [hx]
          exact eBij.apply_symm_apply ⟨ω₀, y⟩
        exact (sigma_snd_cast_eq (eBij ⟨ω₀, x⟩) ⟨ω₀, y⟩ (hfst ω₀ x) rfl
          (by rw [sigma_mk_cast _ (hfst ω₀ x), hback])).symm }
  have hcard := Fintype.card_congr eFiber
  simpa using hcard

end Papers.arxiv_2105_02355
