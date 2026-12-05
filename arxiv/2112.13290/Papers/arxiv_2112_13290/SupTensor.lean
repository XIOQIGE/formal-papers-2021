module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Balan, Alexander Kurz, "An
   equational approach to enriched distributivity", arXiv:2112.13290,
   https://arxiv.org/abs/2112.13290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13290.CompletelyDistributive

/-!
# Tensor Product of a Complete Lattice with a Quantale (`A ⊗_{Sup} V`)

Formalization of Remark 3.4(3) (`main.tex:832–837`) of Adriana Balan and Alexander Kurz,
*"An equational approach to enriched distributivity"* (`arXiv:2112.13290v1`), constructing the
sup-lattice tensor product `SupTensor A V` (`A ⊗_{Sup} V`) as the free cocomplete `V`-category over
a complete lattice `A` and exhibiting `M₃ ⊗_{Sup} V` as a cocomplete skeletal `V`-category that
fails `V`-complete distributivity whenever `V` is nontrivial and completely distributive.

## Main declarations

* `Papers.arxiv_2112_13290.SupTensor`: Galois lattice of join-to-meet maps `A → V`, realizing
  `A ⊗_{Sup} V`.
* `Papers.arxiv_2112_13290.SupTensor.instCompleteLattice` and
  `Papers.arxiv_2112_13290.SupTensor.instQuantaleModule`: complete lattice and `V`-module
  (`V-Sup`) structures on `SupTensor A V`.
* `Papers.arxiv_2112_13290.SupTensor.unit` and
  `Papers.arxiv_2112_13290.SupTensor.supTensorEquiv`: universal property identifying
  `sSupHom A M` with `QuantaleModuleHom V (SupTensor A V) M`.
* `Papers.arxiv_2112_13290.SupTensor.diamondM3CompleteLattice`,
  `Papers.arxiv_2112_13290.SupTensor.supTensor_diamondM3_not_isDistribLattice`, and
  `Papers.arxiv_2112_13290.SupTensor.supTensor_diamondM3_not_isCompletelyDistributive`:
  Remark 3.4(3) counterexample showing `M₃ ⊗_{Sup} V` is not `V`-completely distributive when `V`
  is nontrivial and completely distributive.

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`), Remark 3.4(3) (`L832–837`).
-/

public section

namespace Papers.arxiv_2112_13290

universe v u u₁

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

/-- **Remark 3.4(3) (`main.tex:834`, Joyal–Tierney / Pedicchio–Tholen / Shmuely)**: concrete
tensor product `A ⊗_{Sup} V` in the category of complete sup-lattices, realized as the Galois
lattice of join-to-meet maps `φ : A → V` sending `sSup S` to `⨅ a ∈ S, φ a`. -/
structure SupTensor (A : Type u) (V : Type v) [CompleteLattice A] [CompleteLattice V] :
    Type (max u v) where
  /-- Underlying join-to-meet map `A → V`. -/
  toFun : A → V
  /-- Compatibility with arbitrary joins in `A`: `toFun (sSup S) = ⨅ a ∈ S, toFun a`. -/
  map_sSup' : ∀ S : Set A, toFun (sSup S) = ⨅ a ∈ S, toFun a

namespace SupTensor

instance instFunLike {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] :
    FunLike (SupTensor A V) A V where
  coe := SupTensor.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
lemma ext {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    {φ ψ : SupTensor A V} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
lemma map_sSup {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    (φ : SupTensor A V) (S : Set A) : φ (sSup S) = ⨅ a ∈ S, φ a :=
  φ.map_sSup' S

lemma antitone {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    (φ : SupTensor A V) {a b : A} (h : a ≤ b) : φ b ≤ φ a := by
  have hs := φ.map_sSup {a, b}
  rw [sSup_pair, sup_eq_right.mpr h] at hs
  rw [hs]
  exact iInf₂_le a (by simp)

lemma map_bot {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    (φ : SupTensor A V) : φ ⊥ = ⊤ := by
  have hs := φ.map_sSup ∅
  rw [sSup_empty] at hs
  rw [hs]
  exact top_unique (le_iInf₂ fun _ h ↦ False.elim h)

@[instance_reducible]
noncomputable instance instCompleteLattice {A : Type u} {V : Type v}
    [CompleteLattice A] [CompleteLattice V] : CompleteLattice (SupTensor A V) where
  le φ ψ := ∀ a : A, φ a ≤ ψ a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ a := (h₁ a).trans (h₂ a)
  le_antisymm _ _ h₁ h₂ := SupTensor.ext fun a ↦ le_antisymm (h₁ a) (h₂ a)
  inf φ ψ :=
    { toFun := fun a ↦ φ a ⊓ ψ a
      map_sSup' := fun S ↦ by
        change φ (sSup S) ⊓ ψ (sSup S) = ⨅ a ∈ S, φ a ⊓ ψ a
        rw [φ.map_sSup, ψ.map_sSup]
        refine le_antisymm ?_ ?_
        · exact le_iInf₂ fun a ha ↦ inf_le_inf (iInf₂_le a ha) (iInf₂_le a ha)
        · exact le_inf (le_iInf₂ fun a ha ↦ (iInf₂_le a ha).trans inf_le_left)
            (le_iInf₂ fun a ha ↦ (iInf₂_le a ha).trans inf_le_right) }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ a := le_inf (h₁ a) (h₂ a)
  top :=
    { toFun := fun _ ↦ ⊤
      map_sSup' := fun _ ↦ (top_unique (le_iInf₂ fun _ _ ↦ le_rfl)).symm }
  le_top _ _ := le_top
  sInf Φ :=
    { toFun := fun a ↦ ⨅ φ ∈ Φ, φ a
      map_sSup' := fun S ↦ by
        refine le_antisymm ?_ ?_
        · refine le_iInf₂ fun a ha ↦ le_iInf₂ fun φ hφ ↦ ?_
          exact (iInf₂_le φ hφ).trans (by rw [φ.map_sSup]; exact iInf₂_le a ha)
        · refine le_iInf₂ fun φ hφ ↦ ?_
          change ⨅ a ∈ S, ⨅ ψ ∈ Φ, ψ a ≤ φ (sSup S)
          rw [φ.map_sSup]
          exact le_iInf₂ fun a ha ↦ (iInf₂_le a ha).trans (iInf₂_le φ hφ) }
  isGLB_sInf Φ :=
    ⟨fun φ hφ a ↦ iInf₂_le φ hφ, fun _ hψ a ↦ le_iInf₂ fun φ hφ ↦ hψ hφ a⟩
  bot :=
    let _ := Classical.propDecidable
    { toFun := fun a ↦ if a = ⊥ then ⊤ else ⊥
      map_sSup' := fun S ↦ by
        change (if sSup S = ⊥ then (⊤ : V) else ⊥) = ⨅ a ∈ S, if a = ⊥ then ⊤ else ⊥
        by_cases hS : ∀ a ∈ S, a = ⊥
        · have hs : sSup S = ⊥ := sSup_eq_bot.mpr hS
          simp only [hs, ↓reduceIte]
          exact (top_unique (le_iInf₂ fun a ha ↦ by simp only [hS a ha, ↓reduceIte, le_rfl])).symm
        · have hs : sSup S ≠ ⊥ := fun h ↦ hS (sSup_eq_bot.mp h)
          simp only [hs, ↓reduceIte]
          rcases not_forall.mp hS with ⟨a₀, ha₀⟩
          rcases not_imp.mp ha₀ with ⟨ha₀S, ha₀ne⟩
          have hle : (⨅ a ∈ S, if a = ⊥ then (⊤ : V) else ⊥) ≤ ⊥ :=
            (iInf₂_le a₀ ha₀S).trans (by simp only [ha₀ne, ↓reduceIte, le_rfl])
          exact (le_bot_iff.mp hle).symm }
  bot_le φ a := by
    classical
    change (if a = ⊥ then (⊤ : V) else ⊥) ≤ φ a
    by_cases ha : a = ⊥
    · subst ha; simp only [↓reduceIte, φ.map_bot, le_rfl]
    · simp only [ha, ↓reduceIte, bot_le]
  sup φ ψ :=
    { toFun := fun a ↦ ⨅ χ ∈ {χ : SupTensor A V | (∀ x, φ x ≤ χ x) ∧ (∀ x, ψ x ≤ χ x)}, χ a
      map_sSup' := fun S ↦ by
        refine le_antisymm ?_ ?_
        · refine le_iInf₂ fun a ha ↦ le_iInf₂ fun χ hχ ↦ ?_
          exact (iInf₂_le χ hχ).trans (by rw [χ.map_sSup]; exact iInf₂_le a ha)
        · refine le_iInf₂ fun χ hχ ↦ ?_
          change ⨅ a ∈ S,
            ⨅ ψ' ∈ ({χ : SupTensor A V | (∀ x, φ x ≤ χ x) ∧ (∀ x, ψ x ≤ χ x)}), ψ' a ≤
              χ (sSup S)
          rw [χ.map_sSup]
          exact le_iInf₂ fun a ha ↦ (iInf₂_le a ha).trans (iInf₂_le χ hχ) }
  le_sup_left _ _ _ := le_iInf₂ fun _ h ↦ h.1 _
  le_sup_right _ _ _ := le_iInf₂ fun _ h ↦ h.2 _
  sup_le _ _ χ h₁ h₂ a := iInf₂_le χ ⟨h₁, h₂⟩
  sSup Φ :=
    { toFun := fun a ↦ ⨅ χ ∈ {χ : SupTensor A V | ∀ φ ∈ Φ, ∀ x, φ x ≤ χ x}, χ a
      map_sSup' := fun S ↦ by
        refine le_antisymm ?_ ?_
        · refine le_iInf₂ fun a ha ↦ le_iInf₂ fun χ hχ ↦ ?_
          exact (iInf₂_le χ hχ).trans (by rw [χ.map_sSup]; exact iInf₂_le a ha)
        · refine le_iInf₂ fun χ hχ ↦ ?_
          change ⨅ a ∈ S, ⨅ ψ' ∈ ({χ : SupTensor A V | ∀ φ ∈ Φ, ∀ x, φ x ≤ χ x}), ψ' a ≤
            χ (sSup S)
          rw [χ.map_sSup]
          exact le_iInf₂ fun a ha ↦ (iInf₂_le a ha).trans (iInf₂_le χ hχ) }
  isLUB_sSup Φ :=
    ⟨fun φ hφ a ↦ le_iInf₂ fun χ hχ ↦ hχ φ hφ a,
      fun χ hχ a ↦ iInf₂_le χ fun φ hφ x ↦ hχ hφ x⟩

@[simp]
lemma le_iff {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    {φ ψ : SupTensor A V} : φ ≤ ψ ↔ ∀ a : A, φ a ≤ ψ a := Iff.rfl

@[simp]
lemma inf_apply {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    (φ ψ : SupTensor A V) (a : A) : (φ ⊓ ψ) a = φ a ⊓ ψ a := rfl

@[simp]
lemma sInf_apply {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V]
    (Φ : Set (SupTensor A V)) (a : A) : (sInf Φ) a = ⨅ φ ∈ Φ, φ a := rfl

/-- Pointwise cotensor operation `(v ▷ φ)(a) = v ⇨ᵣ φ a` in `SupTensor A V`. -/
noncomputable def cotensorFn {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) (φ : SupTensor A V) :
    SupTensor A V where
  toFun a := v ⇨ᵣ φ a
  map_sSup' S := by
    change v ⇨ᵣ φ (sSup S) = ⨅ a ∈ S, v ⇨ᵣ φ a
    rw [φ.map_sSup, rightMulResiduation_iInf]
    refine iInf_congr fun a ↦ ?_
    exact rightMulResiduation_iInf v _

@[simp]
lemma cotensorFn_apply {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) (φ : SupTensor A V) (a : A) :
    cotensorFn v φ a = v ⇨ᵣ φ a := by rfl

/-- Tensor operation `v ⋆ φ = sInf {ψ | φ ≤ cotensorFn v ψ}` in `SupTensor A V`. -/
noncomputable def tensorFn {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) (φ : SupTensor A V) :
    SupTensor A V :=
  sInf {ψ : SupTensor A V | φ ≤ cotensorFn v ψ}

lemma tensorFn_le_iff {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) (φ ψ : SupTensor A V) :
    tensorFn v φ ≤ ψ ↔ φ ≤ cotensorFn v ψ := by
  constructor
  · intro h a
    have hcot : ∀ χ ∈ {χ : SupTensor A V | φ ≤ cotensorFn v χ}, φ a ≤ v ⇨ᵣ χ a :=
      fun χ hχ ↦ hχ a
    have hle : φ a ≤ v ⇨ᵣ (sInf {χ : SupTensor A V | φ ≤ cotensorFn v χ}) a := by
      rw [sInf_apply, rightMulResiduation_iInf]
      refine le_iInf fun χ ↦ ?_
      rw [rightMulResiduation_iInf]
      exact le_iInf fun hχ ↦ hcot χ hχ
    exact hle.trans (rightMulResiduation_mono_right v (h a))
  · intro h
    exact sInf_le h

/-- Canonical `QuantaleModule V (SupTensor A V)` instance realizing `A ⊗_{Sup} V` as a cocomplete
skeletal `V`-category. -/
@[instance_reducible]
noncomputable instance instQuantaleModule {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] :
    QuantaleModule V (SupTensor A V) :=
  QuantaleModule.ofSymmetric tensorFn cotensorFn tensorFn_le_iff
    (fun φ ↦ eq_of_forall_ge_iff fun ψ ↦ by
      have h1 : cotensorFn (1 : V) ψ = ψ := SupTensor.ext fun a ↦ by
        rw [cotensorFn_apply, Quantale.one_rightMulResiduation]
      rw [tensorFn_le_iff, h1])
    (fun v w φ ↦ eq_of_forall_ge_iff fun ψ ↦ by
      have hvw : cotensorFn (v * w) ψ = cotensorFn w (cotensorFn v ψ) :=
        SupTensor.ext fun a ↦ by
          rw [cotensorFn_apply, cotensorFn_apply, cotensorFn_apply,
            Quantale.rightMulResiduation_rightMulResiduation]
      rw [tensorFn_le_iff, tensorFn_le_iff, hvw, ← tensorFn_le_iff])
    (fun S φ ↦ eq_of_forall_ge_iff fun ψ ↦ by
      rw [tensorFn_le_iff, iSup₂_le_iff]
      simp_rw [tensorFn_le_iff, le_iff, cotensorFn_apply]
      constructor
      · intro h v hv a
        rw [Quantale.le_rightMulResiduation_iff]
        have ha := Quantale.le_rightMulResiduation_iff.mp (h a)
        rw [sSup_mul_distrib] at ha
        exact (le_iSup₂_of_le v hv le_rfl).trans ha
      · intro h a
        rw [Quantale.le_rightMulResiduation_iff, sSup_mul_distrib]
        exact iSup₂_le fun v hv ↦ Quantale.le_rightMulResiduation_iff.mp (h v hv a))

lemma quantaleModule_cotensor_eq {A : Type u} {V : Type v} [CompleteLattice A]
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) (φ : SupTensor A V) :
    QuantaleModule.cotensor V v φ = cotensorFn v φ := by
  refine eq_of_forall_le_iff fun ψ ↦ ?_
  rw [← QuantaleModule.tensor_le_iff_le_cotensor]
  change tensorFn v ψ ≤ φ ↔ ψ ≤ cotensorFn v φ
  exact tensorFn_le_iff v ψ φ

private noncomputable def unitFn {A : Type u} {V : Type v} [CompleteLattice A]
    [CompleteLattice V] [One V] (a : A) : SupTensor A V :=
  let _ := Classical.propDecidable
  { toFun := fun x ↦ if x = ⊥ then ⊤ else if x ≤ a then (1 : V) else ⊥
    map_sSup' := fun S ↦ by
      by_cases hS : ∀ x ∈ S, x = ⊥
      · have hs : sSup S = ⊥ := sSup_eq_bot.mpr hS
        simp only [hs, ↓reduceIte]
        refine (top_unique (le_iInf₂ fun x hx ↦ ?_)).symm
        simp only [hS x hx, ↓reduceIte, le_rfl]
      · have hs : sSup S ≠ ⊥ := fun h ↦ hS (sSup_eq_bot.mp h)
        simp only [hs, ↓reduceIte]
        by_cases hsa : sSup S ≤ a
        · simp only [hsa, ↓reduceIte]
          refine le_antisymm ?_ ?_
          · refine le_iInf₂ fun x hx ↦ ?_
            split_ifs with hx0 hxa
            · exact le_top
            · exact le_rfl
            · exact False.elim (hxa ((le_sSup hx).trans hsa))
          · rcases not_forall.mp hS with ⟨x₀, hx₀⟩
            rcases not_imp.mp hx₀ with ⟨hx₀S, hx₀ne⟩
            have hx₀a : x₀ ≤ a := (le_sSup hx₀S).trans hsa
            exact (iInf₂_le x₀ hx₀S).trans (by simp [hx₀ne, hx₀a])
        · simp only [hsa, ↓reduceIte]
          refine (le_bot_iff.mp ?_).symm
          have hex : ∃ x ∈ S, ¬ x ≤ a := by
            by_contra hno
            exact hsa (sSup_le fun x hx ↦ by by_contra hx'; exact hno ⟨x, hx, hx'⟩)
          rcases hex with ⟨x₀, hx₀S, hx₀a⟩
          have hx₀ne : x₀ ≠ ⊥ := fun h ↦ hx₀a (h ▸ bot_le)
          exact (iInf₂_le x₀ hx₀S).trans (by simp [hx₀ne, hx₀a]) }

/-- Canonical embedding `a ↦ a ⊗ 1` of a complete lattice `A` into `A ⊗_{Sup} V`. -/
noncomputable def unit {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] [One V] :
    sSupHom A (SupTensor A V) :=
  let _ := Classical.propDecidable
  { toFun := fun a ↦ unitFn a
    map_sSup' := fun S ↦ by
      refine le_antisymm ?_ ?_
      · intro x
        change unitFn (V := V) (sSup S) x ≤ (sSup ((unitFn (V := V)) '' S)) x
        by_cases hx0 : x = ⊥
        · subst hx0
          rw [(unitFn (V := V) (sSup S)).map_bot]
          change (⊤ : V) ≤ ⨅ χ ∈ {χ : SupTensor A V | ∀ φ ∈ (unitFn (V := V)) '' S,
            ∀ y, φ y ≤ χ y}, χ ⊥
          refine le_iInf₂ fun (χ : SupTensor A V) _ ↦ ?_
          rw [χ.map_bot]
        · by_cases hxS : x ≤ sSup S
          · have hfn : unitFn (V := V) (sSup S) x = (1 : V) := by
              change (if x = ⊥ then (⊤ : V) else if x ≤ sSup S then 1 else ⊥) = 1
              simp only [hx0, ↓reduceIte, hxS]
            rw [hfn]
            exact le_iInf₂ fun (χ : SupTensor A V) hχ ↦ by
              have h1 : ∀ a ∈ S, (1 : V) ≤ χ a := fun a ha ↦ by
                have hxa : unitFn (V := V) a a ≤ χ a := hχ _ ⟨a, ha, rfl⟩ a
                by_cases ha0 : a = ⊥
                · rw [ha0, χ.map_bot]; exact le_top
                · have hfn1 : unitFn (V := V) a a = (1 : V) := by
                    change (if a = ⊥ then (⊤ : V) else if a ≤ a then 1 else ⊥) = 1
                    simp only [ha0, ↓reduceIte, le_rfl]
                  rwa [hfn1] at hxa
              have hcs : (1 : V) ≤ χ (sSup S) := by
                rw [χ.map_sSup]
                exact le_iInf₂ h1
              exact hcs.trans (χ.antitone hxS)
          · have hfn : unitFn (V := V) (sSup S) x = (⊥ : V) := by
              change (if x = ⊥ then (⊤ : V) else if x ≤ sSup S then 1 else ⊥) = ⊥
              simp only [hx0, ↓reduceIte, hxS]
            rw [hfn]; exact bot_le
      · refine sSup_le ?_
        rintro _ ⟨a, haS, rfl⟩ x
        change (if x = ⊥ then (⊤ : V) else if x ≤ a then (1 : V) else ⊥) ≤
          (if x = ⊥ then ⊤ else if x ≤ sSup S then 1 else ⊥)
        split_ifs with hx0 hxa hxs
        · exact le_rfl
        · exact le_rfl
        · exact False.elim (hxs (hxa.trans (le_sSup haS)))
        · exact bot_le
        · exact bot_le }

lemma unit_apply_bot {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] [One V]
    (a : A) : unit (V := V) a ⊥ = ⊤ :=
  (unit (V := V) a).map_bot

lemma unit_apply_of_le {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] [One V]
    {a x : A} (hx : x ≠ ⊥) (hxa : x ≤ a) :
    unit (V := V) a x = 1 := by
  classical
  change (if x = ⊥ then (⊤ : V) else if x ≤ a then (1 : V) else ⊥) = 1
  simp [hx, hxa]

lemma unit_apply_of_not_le {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] [One V]
    {a x : A} (hxa : ¬ x ≤ a) :
    unit (V := V) a x = ⊥ := by
  classical
  have hx : x ≠ ⊥ := fun h ↦ hxa (h ▸ bot_le)
  change (if x = ⊥ then (⊤ : V) else if x ≤ a then (1 : V) else ⊥) = ⊥
  simp [hx, hxa]

lemma unit_apply_self {A : Type u} {V : Type v} [CompleteLattice A] [CompleteLattice V] [One V]
    {a : A} (ha : a ≠ ⊥) : unit (V := V) a a = 1 :=
  unit_apply_of_le ha le_rfl

private lemma eq_iSup_tensor_unit {A : Type u} {V : Type v} [CompleteLattice A]
    [instM : CommMonoid V] [instCL : CompleteLattice V] [instQ : IsQuantale V]
    (φ : SupTensor A V) :
    φ = ⨆ a : A, @QuantaleModule.tensor V (SupTensor A V) instM instCL instQ
      instCompleteLattice instQuantaleModule (φ a) (unit (V := V) a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ ?_)
  · intro x
    by_cases hx0 : x = ⊥
    · subst hx0; rw [φ.map_bot, SupTensor.map_bot]
    · have hle : QuantaleModule.tensor (V := V) (A := SupTensor A V) (φ x) (unit (V := V) x) ≤
          ⨆ a : A, QuantaleModule.tensor (V := V) (A := SupTensor A V) (φ a) (unit (V := V) a) :=
        le_iSup (fun a : A ↦
          QuantaleModule.tensor (V := V) (A := SupTensor A V) (φ a) (unit (V := V) a)) x
      have hxle : unit (V := V) x ≤
          QuantaleModule.cotensor V (φ x)
            (QuantaleModule.tensor (V := V) (A := SupTensor A V) (φ x) (unit (V := V) x)) :=
        QuantaleModule.tensor_le_iff_le_cotensor.mp le_rfl
      have h1 := hxle x
      rw [unit_apply_self hx0, quantaleModule_cotensor_eq, cotensorFn_apply,
        one_le_rightMulResiduation_iff] at h1
      exact h1.trans (hle x)
  · change QuantaleModule.tensor (V := V) (A := SupTensor A V) (φ a) (unit (V := V) a) ≤ φ
    rw [QuantaleModule.tensor_le_iff_le_cotensor, quantaleModule_cotensor_eq]
    intro x
    rw [cotensorFn_apply]
    by_cases hx0 : x = ⊥
    · subst hx0; rw [φ.map_bot, Quantale.rightMulResiduation_top]; exact le_top
    · by_cases hxa : x ≤ a
      · rw [unit_apply_of_le hx0 hxa, one_le_rightMulResiduation_iff]
        exact φ.antitone hxa
      · rw [unit_apply_of_not_le hxa]
        exact bot_le

/-- Canonical extension of a `sSupHom A M` into a `QuantaleModuleHom V (SupTensor A V) M`. -/
noncomputable def liftHom {A : Type u} {V : Type v} {M : Type u₁}
    [CompleteLattice A] [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [CompleteLattice M] [QuantaleModule V M] (f : sSupHom A M) :
    QuantaleModuleHom V (SupTensor A V) M :=
  let G : M → SupTensor A V := fun m ↦
    { toFun := fun a ↦ QuantaleModule.hom V (f a) m
      map_sSup' := fun S ↦ by
        rw [sSupHomClass.map_sSup f S]
        refine le_antisymm ?_ ?_
        · refine le_iInf₂ fun a ha ↦ ?_
          rw [QuantaleModule.le_hom_iff]
          have hle : f a ≤ sSup (f '' S) := le_sSup ⟨a, ha, rfl⟩
          exact (QuantaleModule.tensor_mono_right _ hle).trans
            (QuantaleModule.le_hom_iff.mp le_rfl)
        · rw [QuantaleModule.le_hom_iff, QuantaleModule.tensor_sSup]
          refine iSup₂_le ?_
          rintro _ ⟨a, ha, rfl⟩
          exact QuantaleModule.le_hom_iff.mp (iInf₂_le a ha) }
  let F : SupTensor A V → M := fun φ ↦ sInf {m : M | φ ≤ G m}
  have hadj : ∀ (φ : SupTensor A V) (m : M), F φ ≤ m ↔ φ ≤ G m := fun φ m ↦ by
    refine ⟨fun h a ↦ ?_, fun h ↦ sInf_le h⟩
    have hGm : ∀ n ∈ {n : M | φ ≤ G n}, φ a ≤ QuantaleModule.hom V (f a) n := fun n hn ↦ hn a
    have hle : φ a ≤ QuantaleModule.hom V (f a) (F φ) := by
      rw [QuantaleModule.le_hom_iff, le_sInf_iff]
      intro n hn
      exact QuantaleModule.le_hom_iff.mp (hGm n hn)
    refine hle.trans ?_
    change QuantaleModule.hom V (f a) (F φ) ≤ QuantaleModule.hom V (f a) m
    rw [QuantaleModule.le_hom_iff]
    exact (QuantaleModule.le_hom_iff.mp le_rfl).trans h
  have hGcot : ∀ (v : V) (m : M),
      G (QuantaleModule.cotensor V v m) = QuantaleModule.cotensor V v (G m) := fun v m ↦ by
    rw [quantaleModule_cotensor_eq]
    ext a
    change QuantaleModule.hom V (f a) (QuantaleModule.cotensor V v m) =
      v ⇨ᵣ QuantaleModule.hom V (f a) m
    refine eq_of_forall_le_iff fun w ↦ ?_
    rw [QuantaleModule.le_hom_iff, ← QuantaleModule.tensor_le_iff_le_cotensor,
      ← QuantaleModule.mul_tensor, Quantale.le_rightMulResiduation_iff,
      QuantaleModule.le_hom_iff]
  { toFun := F
    map_sSup' := fun Φ ↦ by
      have hgc : GaloisConnection F G := hadj
      rw [hgc.l_sSup, sSup_image]
    map_tensor' := fun v φ ↦ by
      refine eq_of_forall_ge_iff fun m ↦ ?_
      rw [hadj, QuantaleModule.tensor_le_iff_le_cotensor, ← hGcot, ← hadj,
        QuantaleModule.tensor_le_iff_le_cotensor] }

lemma liftHom_apply_unit {A : Type u} {V : Type v} {M : Type u₁}
    [CompleteLattice A] [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [CompleteLattice M] [QuantaleModule V M] (f : sSupHom A M) (a : A) :
    liftHom f (unit (V := V) a) = f a := by
  refine eq_of_forall_ge_iff fun m ↦ ?_
  change sInf {n : M | ∀ x : A, unit (V := V) a x ≤ QuantaleModule.hom V (f x) n} ≤ m ↔ f a ≤ m
  have hfbot : f ⊥ = ⊥ := by
    rw [← sSup_empty, sSupHomClass.map_sSup f ∅, Set.image_empty, sSup_empty]
  have hmem : (∀ x : A, unit (V := V) a x ≤ QuantaleModule.hom V (f x) m) ↔ f a ≤ m := by
    constructor
    · intro h
      by_cases ha : a = ⊥
      · subst ha; rw [hfbot]; exact bot_le
      · have h1 := h a
        rwa [unit_apply_self ha, QuantaleModule.one_le_hom_iff] at h1
    · intro h x
      by_cases hx0 : x = ⊥
      · subst hx0
        rw [hfbot, unit_apply_bot]
        exact QuantaleModule.le_hom_iff.mpr (by simp)
      · by_cases hxa : x ≤ a
        · rw [unit_apply_of_le hx0 hxa, QuantaleModule.one_le_hom_iff]
          exact (OrderHomClass.mono f hxa).trans h
        · rw [unit_apply_of_not_le hxa]
          exact bot_le
  refine ⟨fun h ↦ hmem.mp fun x ↦ ?_, fun h ↦ sInf_le (hmem.mpr h)⟩
  have hGm : ∀ n ∈ {n : M | ∀ y : A, unit (V := V) a y ≤ QuantaleModule.hom V (f y) n},
      unit (V := V) a x ≤ QuantaleModule.hom V (f x) n := fun n hn ↦ hn x
  have hle : unit (V := V) a x ≤ QuantaleModule.hom V (f x) (sInf
      {n : M | ∀ y : A, unit (V := V) a y ≤ QuantaleModule.hom V (f y) n}) := by
    rw [QuantaleModule.le_hom_iff, le_sInf_iff]
    intro n hn
    exact QuantaleModule.le_hom_iff.mp (hGm n hn)
  refine hle.trans ?_
  rw [QuantaleModule.le_hom_iff]
  exact (QuantaleModule.le_hom_iff.mp le_rfl).trans h

/-- Universal property of `SupTensor A V` (`A ⊗_{Sup} V`, Joyal–Tierney / Pedicchio–Tholen,
`main.tex:834`): `sSup`-homomorphisms `A → M` correspond bijectively to `QuantaleModuleHom`s
`A ⊗_{Sup} V → M` for any `QuantaleModule V M`. -/
noncomputable def supTensorEquiv {A : Type u} {V : Type v} {M : Type u₁}
    [CompleteLattice A] [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [CompleteLattice M] [QuantaleModule V M] :
    sSupHom A M ≃ QuantaleModuleHom V (SupTensor A V) M where
  toFun := liftHom
  invFun g := g.tosSupHom.comp SupTensor.unit
  left_inv f := sSupHom.ext fun a ↦ liftHom_apply_unit f a
  right_inv g := QuantaleModuleHom.ext fun φ ↦ by
    have hmap : ∀ (h : QuantaleModuleHom V (SupTensor A V) M),
        h φ = ⨆ a : A, QuantaleModule.tensor (φ a) (h (unit (V := V) a)) := fun h ↦ by
      conv_lhs => rw [eq_iSup_tensor_unit φ]
      rw [iSup, sSupHomClass.map_sSup h]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [QuantaleModuleHom.map_tensor]
        exact le_iSup (fun b : A ↦ QuantaleModule.tensor (φ b) (h (unit (V := V) b))) a
      · refine iSup_le fun a ↦ ?_
        rw [← QuantaleModuleHom.map_tensor]
        exact le_sSup ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hmap (liftHom (g.tosSupHom.comp SupTensor.unit)), hmap g]
    refine iSup_congr fun a ↦ ?_
    rw [liftHom_apply_unit]
    rfl

private lemma diamondM3_upper_ab {d : DiamondM3} (ha : .a ≤ d) (hb : .b ≤ d) : d = .top := by
  cases d <;> revert ha hb <;> decide

private lemma diamondM3_upper_ac {d : DiamondM3} (ha : .a ≤ d) (hc : .c ≤ d) : d = .top := by
  cases d <;> revert ha hc <;> decide

private lemma diamondM3_upper_bc {d : DiamondM3} (hb : .b ≤ d) (hc : .c ≤ d) : d = .top := by
  cases d <;> revert hb hc <;> decide

private lemma diamondM3_lower_ab {d : DiamondM3} (ha : d ≤ .a) (hb : d ≤ .b) : d = .bot := by
  cases d <;> revert ha hb <;> decide

private lemma diamondM3_lower_ac {d : DiamondM3} (ha : d ≤ .a) (hc : d ≤ .c) : d = .bot := by
  cases d <;> revert ha hc <;> decide

private lemma diamondM3_lower_bc {d : DiamondM3} (hb : d ≤ .b) (hc : d ≤ .c) : d = .bot := by
  cases d <;> revert hb hc <;> decide

/-- Canonical `CompleteLattice` structure on the 5-element diamond lattice `DiamondM3`, extending
`DiamondM3.instLattice` with no global orphan instance. -/
@[instance_reducible]
noncomputable def diamondM3CompleteLattice : CompleteLattice DiamondM3 :=
  { __ := DiamondM3.instLattice
    __ := DiamondM3.instOrderTop
    __ := DiamondM3.instOrderBot
    sSup S :=
      let _ := Classical.propDecidable
      if DiamondM3.top ∈ S then .top
      else if (DiamondM3.a ∈ S ∧ DiamondM3.b ∈ S) ∨ (DiamondM3.a ∈ S ∧ DiamondM3.c ∈ S) ∨
          (DiamondM3.b ∈ S ∧ DiamondM3.c ∈ S) then .top
      else if DiamondM3.a ∈ S then .a
      else if DiamondM3.b ∈ S then .b
      else if DiamondM3.c ∈ S then .c
      else .bot
    isLUB_sSup S := ⟨fun x hx ↦ by
      classical
      split_ifs with h1 h2 ha hb hc
      · exact le_top
      · exact le_top
      · cases x
        · exact bot_le
        · exact le_rfl
        · exact False.elim (h2 (Or.inl ⟨ha, hx⟩))
        · exact False.elim (h2 (Or.inr (Or.inl ⟨ha, hx⟩)))
        · exact False.elim (h1 hx)
      · cases x
        · exact bot_le
        · exact False.elim (ha hx)
        · exact le_rfl
        · exact False.elim (h2 (Or.inr (Or.inr ⟨hb, hx⟩)))
        · exact False.elim (h1 hx)
      · cases x
        · exact bot_le
        · exact False.elim (ha hx)
        · exact False.elim (hb hx)
        · exact le_rfl
        · exact False.elim (h1 hx)
      · cases x
        · exact le_rfl
        · exact False.elim (ha hx)
        · exact False.elim (hb hx)
        · exact False.elim (hc hx)
        · exact False.elim (h1 hx),
      fun d hd ↦ by
        classical
        split_ifs with h1 h2 ha hb' hc
        · exact hd h1
        · rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2c⟩ | ⟨h2b, h2c⟩
          · rw [diamondM3_upper_ab (hd h2a) (hd h2b)]
          · rw [diamondM3_upper_ac (hd h2a) (hd h2c)]
          · rw [diamondM3_upper_bc (hd h2b) (hd h2c)]
        · exact hd ha
        · exact hd hb'
        · exact hd hc
        · exact bot_le⟩
    sInf S :=
      let _ := Classical.propDecidable
      if DiamondM3.bot ∈ S then .bot
      else if (DiamondM3.a ∈ S ∧ DiamondM3.b ∈ S) ∨ (DiamondM3.a ∈ S ∧ DiamondM3.c ∈ S) ∨
          (DiamondM3.b ∈ S ∧ DiamondM3.c ∈ S) then .bot
      else if DiamondM3.a ∈ S then .a
      else if DiamondM3.b ∈ S then .b
      else if DiamondM3.c ∈ S then .c
      else .top
    isGLB_sInf S := ⟨fun x hx ↦ by
      classical
      split_ifs with h1 h2 ha hb hc
      · exact bot_le
      · exact bot_le
      · cases x
        · exact False.elim (h1 hx)
        · exact le_rfl
        · exact False.elim (h2 (Or.inl ⟨ha, hx⟩))
        · exact False.elim (h2 (Or.inr (Or.inl ⟨ha, hx⟩)))
        · exact le_top
      · cases x
        · exact False.elim (h1 hx)
        · exact False.elim (ha hx)
        · exact le_rfl
        · exact False.elim (h2 (Or.inr (Or.inr ⟨hb, hx⟩)))
        · exact le_top
      · cases x
        · exact False.elim (h1 hx)
        · exact False.elim (ha hx)
        · exact False.elim (hb hx)
        · exact le_rfl
        · exact le_top
      · cases x
        · exact False.elim (h1 hx)
        · exact False.elim (ha hx)
        · exact False.elim (hb hx)
        · exact False.elim (hc hx)
        · exact le_rfl,
      fun d hd ↦ by
        classical
        split_ifs with h1 h2 ha hb' hc
        · exact hd h1
        · rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2c⟩ | ⟨h2b, h2c⟩
          · rw [diamondM3_lower_ab (hd h2a) (hd h2b)]
          · rw [diamondM3_lower_ac (hd h2a) (hd h2c)]
          · rw [diamondM3_lower_bc (hd h2b) (hd h2c)]
        · exact hd ha
        · exact hd hb'
        · exact hd hc
        · exact le_top⟩ }

/-- `M₃ ⊗_{Sup} V` is NEVER a distributive lattice whenever `V` is nontrivial (`main.tex:834`,
Shmuely 1979). -/
theorem supTensor_diamondM3_not_isDistribLattice (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [Nontrivial V] :
    let _ := diamondM3CompleteLattice
    ¬ IsDistribLattice (SupTensor DiamondM3 V) := by
  dsimp only
  let _ := diamondM3CompleteLattice
  intro hdist
  have hne : (1 : V) ≠ ⊥ := fun h1 ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have h0 : ∀ z : V, z = ⊥ := fun z ↦ by
      calc z = 1 * z := (one_mul z).symm
        _ = ⊥ * z := by rw [h1]
        _ = ⊥ := Quantale.bot_mul
    exact hxy ((h0 x).trans (h0 y).symm)
  let ha := unit (V := V) DiamondM3.a
  let hb := unit (V := V) DiamondM3.b
  let hc := unit (V := V) DiamondM3.c
  have hbc : hb ⊔ hc = unit DiamondM3.top := by
    have hsup : sSup ({DiamondM3.b, DiamondM3.c} : Set DiamondM3) = .top := by
      rw [sSup_pair]; decide
    rw [← hsup, sSupHomClass.map_sSup (unit (V := V)) {DiamondM3.b, DiamondM3.c},
      Set.image_pair, sSup_pair]
  have hab : ha ⊓ hb = unit DiamondM3.bot := by
    ext x
    by_cases hx0 : x = ⊥
    · subst hx0; simp [SupTensor.map_bot]
    · rw [inf_apply]
      rcases x with _ | _ | _ | _ | _
      · exact absurd rfl hx0
      · rw [unit_apply_self hx0, unit_apply_of_not_le (by decide), inf_bot_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_self hx0, bot_inf_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_of_not_le (by decide), bot_inf_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_of_not_le (by decide), bot_inf_eq,
          unit_apply_of_not_le (by decide)]
  have hac : ha ⊓ hc = unit DiamondM3.bot := by
    ext x
    by_cases hx0 : x = ⊥
    · subst hx0; simp [SupTensor.map_bot]
    · rw [inf_apply]
      rcases x with _ | _ | _ | _ | _
      · exact absurd rfl hx0
      · rw [unit_apply_self hx0, unit_apply_of_not_le (by decide), inf_bot_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_of_not_le (by decide), bot_inf_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_self hx0, bot_inf_eq,
          unit_apply_of_not_le (by decide)]
      · rw [unit_apply_of_not_le (by decide), unit_apply_of_not_le (by decide), bot_inf_eq,
          unit_apply_of_not_le (by decide)]
  have heq := hdist.inf_sup_left ha hb hc
  rw [hbc, hab, hac, sup_idem] at heq
  have hval := congrArg (fun φ : SupTensor DiamondM3 V ↦ φ DiamondM3.a) heq
  have ha_top : ha ⊓ unit DiamondM3.top = ha :=
    inf_eq_left.mpr (OrderHomClass.mono (unit (V := V)) le_top)
  rw [ha_top, unit_apply_self (by decide : DiamondM3.a ≠ ⊥),
    unit_apply_of_not_le (by decide : ¬ DiamondM3.a ≤ .bot)] at hval
  exact hne hval

private theorem isDistribLattice_of_equiv_minimalAxioms {α β : Type*}
    (cl₁ : CompleteLattice α) (L₂ : Lattice β)
    (e : α ≃ β) (he : ∀ x y : α, cl₁.le x y ↔ L₂.le (e x) (e y))
    (hmin : @CompletelyDistribLattice.MinimalAxioms α cl₁) :
    @IsDistribLattice β L₂ := by
  let cdl : CompletelyDistribLattice α := @CompletelyDistribLattice.ofMinimalAxioms α cl₁ hmin
  let iso : @OrderIso α β cl₁.toLE L₂.toLE :=
    { toEquiv := e, map_rel_iff' := fun {x y} ↦ (he x y).symm }
  have hdist₁ : @IsDistribLattice α cl₁.toLattice :=
    @IsDistribLattice.of_inf_sup_le α cl₁.toLattice fun a b c ↦
      (@_root_.inf_sup_left α
        (@CompletelyDistribLattice.toCompleteDistribLattice _ cdl).toDistribLattice a b c).le
  exact @OrderIso.isDistribLattice α β cl₁.toLattice L₂ hdist₁ iso

/-- **Remark 3.4(3) counterexample (`main.tex:832–837`)**: if `V` is nontrivial and completely
distributive as a lattice, then `M₃ ⊗_{Sup} V` is a cocomplete skeletal `V`-category which is
NOT `V`-completely distributive. -/
theorem supTensor_diamondM3_not_isCompletelyDistributive (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] [Nontrivial V]
    (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V)) :
    let _ := diamondM3CompleteLattice
    let _ := QuantaleModule.toEnrichedCategory V (SupTensor DiamondM3 V)
    let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V)
      (A := SupTensor DiamondM3 V)
    ¬ IsCompletelyDistributive V (SupTensor DiamondM3 V) := by
  dsimp only
  let _ := diamondM3CompleteLattice
  let _ := QuantaleModule.toEnrichedCategory V (SupTensor DiamondM3 V)
  let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V)
    (A := SupTensor DiamondM3 V)
  intro hcdT
  have hsk := QuantaleModule.toEnrichedCategory_skeletal (V := V) (A := SupTensor DiamondM3 V)
  obtain ⟨minAx⟩ := completelyDistribLattice_of_isCompletelyDistributive hcdV hsk hcdT
  have hdist : IsDistribLattice (SupTensor DiamondM3 V) :=
    isDistribLattice_of_equiv_minimalAxioms
      (completeLatticeOfEnrichedCocomplete V (SupTensor DiamondM3 V) hsk)
      instCompleteLattice.toLattice (Equiv.refl _)
      (fun φ ψ ↦ (completeLatticeOfEnrichedCocomplete_le_iff V (SupTensor DiamondM3 V)
        hsk φ ψ).trans (by
          rw [QuantaleModule.toEnrichedCategory_hom, QuantaleModule.one_le_hom_iff]; rfl))
      minAx
  exact supTensor_diamondM3_not_isDistribLattice V hdist

end SupTensor

end Papers.arxiv_2112_13290
