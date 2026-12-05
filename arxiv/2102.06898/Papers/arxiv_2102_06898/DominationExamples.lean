module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2102_06898.Axioms
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.CountableDim
public import Papers.arxiv_2102_06898.CountableDomination
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PointwiseFinsupp

/-!
# Domination Counterexamples and Dimension Bounds (`p:dim`, `ex:combo`, `ex:SDnotAr`)

This module formalizes Section 3.2 and Proposition `\ref{p:dim}` of McCarthy, Mikkola, and Thomas
(`arXiv:2102.06898v1`):
1. `ComboMixture` (`Example \ref{ex:combo}`): indifferent and incomparable preorders satisfy
   `SI` and `MC`; `ComboMixture M₁ M₂ M₃` preserves `SI`, `MR`, `MC`, `CD` and adds `mixDim`.
2. `NormBallSpace` (`Example \ref{ex:SDnotAr}`, part 1): `(w, b) ≤ (v, a) ↔ ‖v - w‖ ≤ a - b` on
   `W × ℝ` satisfies `SI`, `MC`, `SD`, `CD`, antisymmetry, and directedness, has dimension
   `Module.rank ℝ W + 1`, and fails `Ar` when `W` is nontrivial.
3. `NormBallSeq` (`Example \ref{ex:SDnotAr}`, part 2): `ℕ →₀ NormBallSpace W` with the pointwise
   preorder satisfies `SI`, `MC`, and `CD`, while failing `SD` and `Ar`.
4. Proposition `\ref{p:dim}`: countable dimension implies `CD`, and the converse fails even under
   `MC` (and `MR`).

## Source correspondence

* `main.tex`:
  * Section 3.2 (lines 1277–1328): Proposition `\ref{p:dim}`, Example `\ref{ex:combo}`, Example
    `\ref{ex:SDnotAr}`.
  * Appendix C (lines 2839–2847): Proof of Proposition `\ref{p:dim}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

universe u v w

/-! ### Complete Indifference and Complete Incomparability -/

/-- A complete indifference preorder (`∀ x y, x ≤ y`) satisfies strong independence `SI`. -/
theorem isMixturePreorder_of_indifferent {M : Type*} [MixtureSpace M] [Preorder M]
    (hindiff : ∀ x y : M, x ≤ y) : IsMixturePreorder M where
  mix_le_mix_iff _ _ _ _ _ _ := ⟨fun _ ↦ hindiff _ _, fun _ ↦ hindiff _ _⟩

/-- A complete indifference preorder (`∀ x y, x ≤ y`) satisfies mixture continuity `MC`. -/
theorem isMixtureContinuous_of_indifferent {M : Type*} [MixtureSpace M] [Preorder M]
    (hindiff : ∀ x y : M, x ≤ y) : IsMixtureContinuous M :=
  fun _ y z _ ↦ hindiff z y

/-- A complete incomparability preorder (`∀ x y, x ≤ y → x = y`) satisfies strong independence
`SI`. -/
theorem isMixturePreorder_of_incomparable {M : Type*} [MixtureSpace M] [Preorder M]
    (hincomp : ∀ x y : M, x ≤ y → x = y) : IsMixturePreorder M where
  mix_le_mix_iff x y z α h0 _ := by
    have hα : α ≠ 0 := fun hz ↦ h0.ne' hz
    exact ⟨fun hxy ↦ by rw [hincomp x y hxy],
      fun hmix ↦ by rw [MixtureSpace.mix_left_cancel x y z α hα (hincomp _ _ hmix)]⟩

/-- A complete incomparability preorder (`∀ x y, x ≤ y → x = y`) satisfies mixture continuity
`MC`. -/
theorem isMixtureContinuous_of_incomparable {M : Type*} [MixtureSpace M] [Preorder M]
    (hincomp : ∀ x y : M, x ≤ y → x = y) : IsMixtureContinuous M := by
  intro x y z hlt
  rcases lt_iff_le_not_ge.mp (hlt 1 zero_lt_one) with ⟨hle, hnot⟩
  exact False.elim (hnot (le_of_eq (hincomp z (MixtureSpace.mix x y 1) hle).symm))

/-! ### Example `\ref{ex:combo}`: Product with Indifferent and Incomparable Factors -/

/-- Wrapper around `M₁ × M₂ × M₃` equipping the triple product with componentwise mixing and the
product preorder without registering an orphan global `Preorder` on `Prod`. -/
@[ext]
structure ComboMixture (M₁ M₂ M₃ : Type*) where
  /-- First mixture-space component. -/
  fst : M₁
  /-- Second mixture-space component. -/
  snd : M₂
  /-- Third mixture-space component. -/
  thd : M₃

namespace ComboMixture

variable {M₁ M₂ M₃ : Type*}

instance instMixtureSpace [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃] :
    MixtureSpace (ComboMixture M₁ M₂ M₃) where
  nonempty := ⟨⟨Classical.arbitrary M₁, Classical.arbitrary M₂, Classical.arbitrary M₃⟩⟩
  mix p q α :=
    ⟨MixtureSpace.mix p.1 q.1 α, MixtureSpace.mix p.2 q.2 α, MixtureSpace.mix p.3 q.3 α⟩
  mix_symm p q α := ComboMixture.ext (MixtureSpace.mix_symm p.1 q.1 α)
    (MixtureSpace.mix_symm p.2 q.2 α) (MixtureSpace.mix_symm p.3 q.3 α)
  mix_self p α := ComboMixture.ext (MixtureSpace.mix_self p.1 α)
    (MixtureSpace.mix_self p.2 α) (MixtureSpace.mix_self p.3 α)
  mix_left_cancel p q r α hα h := ComboMixture.ext
    (MixtureSpace.mix_left_cancel p.1 q.1 r.1 α hα (congrArg ComboMixture.fst h))
    (MixtureSpace.mix_left_cancel p.2 q.2 r.2 α hα (congrArg ComboMixture.snd h))
    (MixtureSpace.mix_left_cancel p.3 q.3 r.3 α hα (congrArg ComboMixture.thd h))
  mix_assoc p q r α β h := ComboMixture.ext (MixtureSpace.mix_assoc p.1 q.1 r.1 α β h)
    (MixtureSpace.mix_assoc p.2 q.2 r.2 α β h) (MixtureSpace.mix_assoc p.3 q.3 r.3 α β h)

@[simp] theorem mix_fst [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    (p q : ComboMixture M₁ M₂ M₃) (α : unitInterval) :
    (MixtureSpace.mix p q α).fst = MixtureSpace.mix p.fst q.fst α := rfl
@[simp] theorem mix_snd [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    (p q : ComboMixture M₁ M₂ M₃) (α : unitInterval) :
    (MixtureSpace.mix p q α).snd = MixtureSpace.mix p.snd q.snd α := rfl
@[simp] theorem mix_thd [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    (p q : ComboMixture M₁ M₂ M₃) (α : unitInterval) :
    (MixtureSpace.mix p q α).thd = MixtureSpace.mix p.thd q.thd α := rfl

/-- Canonical mixture equivalence between `ComboMixture M₁ M₂ M₃` and `M₁ × M₂ × M₃`. -/
def toProdEquiv (M₁ M₂ M₃ : Type*) [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃] :
    MixtureEquiv (ComboMixture M₁ M₂ M₃) (M₁ × M₂ × M₃) where
  toFun p := (p.1, p.2, p.3)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mix' _ _ _ := rfl

@[simp] theorem toProdEquiv_apply [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    (p : ComboMixture M₁ M₂ M₃) : toProdEquiv M₁ M₂ M₃ p = (p.1, p.2, p.3) := rfl
@[simp] theorem toProdEquiv_symm_apply [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    (q : M₁ × M₂ × M₃) : (toProdEquiv M₁ M₂ M₃).symm q = ⟨q.1, q.2.1, q.2.2⟩ := rfl

instance instPreorder [Preorder M₁] [Preorder M₂] [Preorder M₃] :
    Preorder (ComboMixture M₁ M₂ M₃) where
  le p q := p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p.3 ≤ q.3
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem le_iff [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (p q : ComboMixture M₁ M₂ M₃) : p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p.3 ≤ q.3 := Iff.rfl

instance instIsMixturePreorder [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    [Preorder M₁] [Preorder M₂] [Preorder M₃]
    [IsMixturePreorder M₁] [IsMixturePreorder M₂] [IsMixturePreorder M₃] :
    IsMixturePreorder (ComboMixture M₁ M₂ M₃) where
  mix_le_mix_iff p q r α h0 h1 := by
    simp only [le_iff, mix_fst, mix_snd, mix_thd]
    exact and_congr (IsMixturePreorder.mix_le_mix_iff p.1 q.1 r.1 α h0 h1)
      (and_congr (IsMixturePreorder.mix_le_mix_iff p.2 q.2 r.2 α h0 h1)
        (IsMixturePreorder.mix_le_mix_iff p.3 q.3 r.3 α h0 h1))

theorem le_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y)
    (p q : ComboMixture M₁ M₂ M₃) : p ≤ q ↔ p.1 ≤ q.1 ∧ p.3 = q.3 :=
  ⟨fun h ↦ ⟨h.1, h₃ p.3 q.3 h.2.2⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h₂ p.2 q.2, h3 ▸ le_rfl⟩⟩

theorem lt_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y)
    (p q : ComboMixture M₁ M₂ M₃) : p < q ↔ p.1 < q.1 ∧ p.3 = q.3 := by
  simp only [lt_iff_le_not_ge, le_iff_of_indiff_incomp h₂ h₃, eq_comm (a := q.3)]; tauto

/-- A product with a nontrivial completely incomparable factor fails both downward and upward
directedness (`main.tex` lines 1324–1325). -/
theorem not_directed_of_nontrivial_incomp [Nonempty M₁] [Nonempty M₂]
    [Preorder M₁] [Preorder M₂] [Preorder M₃] [Nontrivial M₃]
    (h₃ : ∀ x y : M₃, x ≤ y → x = y) :
    (¬ ∀ x y : ComboMixture M₁ M₂ M₃, ∃ z, z ≤ x ∧ z ≤ y) ∧
    (¬ ∀ x y : ComboMixture M₁ M₂ M₃, ∃ z, x ≤ z ∧ y ≤ z) := by
  obtain ⟨x₁⟩ := ‹Nonempty M₁›; obtain ⟨x₂⟩ := ‹Nonempty M₂›
  obtain ⟨a, b, hab⟩ := exists_pair_ne M₃
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hza, hzb⟩ := h ⟨x₁, x₂, a⟩ ⟨x₁, x₂, b⟩
    exact hab ((h₃ z.3 a hza.2.2).symm.trans (h₃ z.3 b hzb.2.2))
  · obtain ⟨z, haz, hbz⟩ := h ⟨x₁, x₂, a⟩ ⟨x₁, x₂, b⟩
    exact hab ((h₃ a z.3 haz.2.2).trans (h₃ b z.3 hbz.2.2).symm)

section ExampleCombo

variable [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]

/-- The product mixture preorder `ComboMixture M₁ M₂ M₃` satisfies `SI` when `M₁` satisfies `SI`,
`M₂` has complete indifference, and `M₃` has complete incomparability. -/
theorem isMixturePreorder_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    [IsMixturePreorder M₁] (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y) :
    IsMixturePreorder (ComboMixture M₁ M₂ M₃) := by
  let _ := isMixturePreorder_of_indifferent h₂; let _ := isMixturePreorder_of_incomparable h₃
  infer_instance

private def liftFst (u : MixtureHom M₁ ℝ) : MixtureHom (ComboMixture M₁ M₂ M₃) ℝ where
  toFun p := u p.1
  map_mix' p q α := u.map_mix p.1 q.1 α

private noncomputable def liftThd (L : EfficientEmbedding.EfficientVectorSpace M₃ →ₗ[ℝ] ℝ) :
    MixtureHom (ComboMixture M₁ M₂ M₃) ℝ where
  toFun p := L (EfficientEmbedding.canonicalEfficientEmbedding M₃ p.3)
  map_mix' p q α := by
    change L (EfficientEmbedding.canonicalEfficientEmbedding M₃ (MixtureSpace.mix p.3 q.3 α)) = _
    rw [(EfficientEmbedding.canonicalEfficientEmbedding M₃).map_mix, map_add, map_smul, map_smul]
    rfl

private def embedFst (x₂ : M₂) (x₃ : M₃) : MixtureHom M₁ (ComboMixture M₁ M₂ M₃) where
  toFun x₁ := ⟨x₁, x₂, x₃⟩
  map_mix' _ _ α :=
    ComboMixture.ext rfl (MixtureSpace.mix_self x₂ α).symm (MixtureSpace.mix_self x₃ α).symm

/-- `Example \ref{ex:combo}` (`MR` equivalence): `ComboMixture M₁ M₂ M₃` satisfies `MR` iff `M₁`
does. -/
theorem hasMultiRep_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y) :
    HasMultiRep (ComboMixture M₁ M₂ M₃) ↔ HasMultiRep M₁ := by
  constructor
  · rintro ⟨U, ⟨f₀, hf₀⟩, hU⟩
    obtain ⟨x₂⟩ := MixtureSpace.nonempty (M := M₂); obtain ⟨x₃⟩ := MixtureSpace.nonempty (M := M₃)
    let ι := embedFst (M₁ := M₁) x₂ x₃
    refine ⟨(fun f : MixtureHom (ComboMixture M₁ M₂ M₃) ℝ ↦ f.comp ι) '' U,
      ⟨f₀.comp ι, f₀, hf₀, rfl⟩, fun x₁ y₁ ↦ ?_⟩
    have hle : y₁ ≤ x₁ ↔ ι y₁ ≤ ι x₁ := ⟨fun h ↦ ⟨h, le_rfl, le_rfl⟩, fun h ↦ h.1⟩
    rw [hle, hU (ι x₁) (ι y₁)]
    exact ⟨fun h _ ⟨f, hf, he⟩ ↦ he ▸ h f hf, fun h f hf ↦ h (f.comp ι) ⟨f, hf, rfl⟩⟩
  · rintro ⟨U₁, ⟨u₀, hu₀⟩, hU₁⟩
    let e₃ := EfficientEmbedding.canonicalEfficientEmbedding M₃
    refine ⟨liftFst '' U₁ ∪ Set.range liftThd,
      ⟨liftFst u₀, Or.inl ⟨u₀, hu₀, rfl⟩⟩, fun p q ↦ ?_⟩
    rw [le_iff_of_indiff_incomp h₂ h₃ q p, hU₁ p.1 q.1]
    refine ⟨fun ⟨hpq₁, hpq₃⟩ f hf ↦ ?_, fun h ↦
      ⟨fun u hu ↦ h (liftFst u) (Or.inl ⟨u, hu, rfl⟩), e₃.injective (sub_eq_zero.mp ?_)⟩⟩
    · rcases hf with ⟨u, hu, rfl⟩ | ⟨L, rfl⟩
      · exact hpq₁ u hu
      · change L (e₃ q.3) ≤ L (e₃ p.3); rw [hpq₃]
    · let b := Module.Basis.ofVectorSpace ℝ (EfficientEmbedding.EfficientVectorSpace M₃)
      rw [b.ext_elem_iff]; intro i
      have h1 : b.repr (e₃ q.3) i ≤ b.repr (e₃ p.3) i :=
        h (liftThd (b.coord i)) (Or.inr ⟨_, rfl⟩)
      have h2 : -b.repr (e₃ q.3) i ≤ -b.repr (e₃ p.3) i :=
        h (liftThd (-b.coord i)) (Or.inr ⟨_, rfl⟩)
      rw [neg_le_neg_iff] at h2
      simp [map_sub, le_antisymm h1 h2]

/-- `Example \ref{ex:combo}` (`MC` equivalence): `ComboMixture M₁ M₂ M₃` satisfies `MC` iff `M₁`
does. -/
theorem isMixtureContinuous_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y) :
    IsMixtureContinuous (ComboMixture M₁ M₂ M₃) ↔ IsMixtureContinuous M₁ := by
  constructor
  · intro hMC x₁ y₁ z₁ hlt
    obtain ⟨x₂⟩ := MixtureSpace.nonempty (M := M₂); obtain ⟨x₃⟩ := MixtureSpace.nonempty (M := M₃)
    let ι := embedFst (M₁ := M₁) x₂ x₃
    exact ((le_iff (ι z₁) (ι y₁)).mp (hMC (ι x₁) (ι y₁) (ι z₁) fun α hα ↦ by
      rw [← ι.map_mix, lt_iff_of_indiff_incomp h₂ h₃]; exact ⟨hlt α hα, rfl⟩)).1
  · intro hMC₁ x y z hlt
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf1 : half ≠ 1 := fun h ↦ by
      have hv : ((half : unitInterval) : ℝ) = 1 := congrArg Subtype.val h; norm_num [half] at hv
    have hz1 := (lt_iff_of_indiff_incomp h₂ h₃ z (MixtureSpace.mix x y 1)).mp (hlt 1 zero_lt_one)
    have hzh := (lt_iff_of_indiff_incomp h₂ h₃ z (MixtureSpace.mix x y half)).mp
      (hlt half (by change (0 : ℝ) < 1 / 2; norm_num))
    have hzx : z.3 = x.3 := by simpa using hz1.2
    have hxy_eq : x.3 = y.3 := MixtureSpace.mix_right_cancel hhalf1
      ((MixtureSpace.mix_self x.3 half).trans (hzx.symm.trans hzh.2))
    refine (le_iff_of_indiff_incomp h₂ h₃ z y).mpr ⟨hMC₁ x.1 y.1 z.1 fun α hα ↦ ?_,
      hzx.trans hxy_eq⟩
    exact ((lt_iff_of_indiff_incomp h₂ h₃ z (MixtureSpace.mix x y α)).mp (hlt α hα)).1

private theorem weaklyDominates_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y)
    {p q : ComboMixture M₁ M₂ M₃ × ComboMixture M₁ M₂ M₃}
    (hp : p ∈ PreorderGraph (ComboMixture M₁ M₂ M₃))
    (hq : q ∈ PreorderGraph (ComboMixture M₁ M₂ M₃)) :
    WeaklyDominates (ComboMixture M₁ M₂ M₃) p q ↔
      WeaklyDominates M₁ (p.1.1, p.2.1) (q.1.1, q.2.1) := by
  rw [weaklyDominates_iff, weaklyDominates_iff]
  refine exists_congr fun α ↦ and_congr Iff.rfl <| and_congr Iff.rfl ?_
  rw [le_iff_of_indiff_incomp h₂ h₃]
  simp only [mix_fst, mix_thd, h₃ p.2.3 p.1.3 hp.2.2, h₃ q.2.3 q.1.3 hq.2.2, and_true]

/-- `Example \ref{ex:combo}` (`CD` equivalence): `ComboMixture M₁ M₂ M₃` satisfies `CD` iff `M₁`
does. -/
theorem hasCountableDomination_iff_of_indiff_incomp [Preorder M₁] [Preorder M₂] [Preorder M₃]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y) :
    HasCountableDomination (ComboMixture M₁ M₂ M₃) ↔ HasCountableDomination M₁ := by
  obtain ⟨x₂⟩ := MixtureSpace.nonempty (M := M₂); obtain ⟨x₃⟩ := MixtureSpace.nonempty (M := M₃)
  let ι := embedFst (M₁ := M₁) x₂ x₃
  constructor
  · rintro ⟨D, hDsub, hDcount, hdom⟩
    refine ⟨(fun p ↦ (p.1.1, p.2.1)) '' D, fun _ ⟨p, hpD, hpe⟩ ↦ hpe ▸ (hDsub hpD).1,
      hDcount.image _, fun ⟨s₁, t₁⟩ hst ↦ ?_⟩
    have hq : (ι s₁, ι t₁) ∈ PreorderGraph (ComboMixture M₁ M₂ M₃) := ⟨hst, le_rfl, le_rfl⟩
    obtain ⟨p, hpD, hpw⟩ := hdom (ι s₁, ι t₁) hq
    exact ⟨_, ⟨p, hpD, rfl⟩, (weaklyDominates_iff_of_indiff_incomp h₂ h₃ (hDsub hpD) hq).mp hpw⟩
  · rintro ⟨D₁, hD₁sub, hD₁count, hdom₁⟩
    refine ⟨(fun p ↦ (ι p.1, ι p.2)) '' D₁,
      fun _ ⟨⟨x₁, y₁⟩, hxy, hpe⟩ ↦ hpe ▸ ⟨hD₁sub hxy, le_rfl, le_rfl⟩, hD₁count.image _,
      fun ⟨s, t⟩ hst ↦ ?_⟩
    obtain ⟨⟨x₁, y₁⟩, hxyD, hdom⟩ := hdom₁ (s.1, t.1) hst.1
    exact ⟨_, ⟨(x₁, y₁), hxyD, rfl⟩,
      (weaklyDominates_iff_of_indiff_incomp h₂ h₃ ⟨hD₁sub hxyD, le_rfl, le_rfl⟩ hst).mpr hdom⟩

end ExampleCombo

private noncomputable def prodEfficientEmbedding
    (M₁ : Type u) (M₂ : Type v) (M₃ : Type w)
    [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃] :
    EfficientEmbedding (ComboMixture M₁ M₂ M₃)
      (EfficientEmbedding.EfficientVectorSpace M₁ ×
       EfficientEmbedding.EfficientVectorSpace M₂ ×
       EfficientEmbedding.EfficientVectorSpace M₃) :=
  let e₁ := EfficientEmbedding.canonicalEfficientEmbedding M₁
  let e₂ := EfficientEmbedding.canonicalEfficientEmbedding M₂
  let e₃ := EfficientEmbedding.canonicalEfficientEmbedding M₃
  { toFun := fun p ↦ (e₁ p.1, e₂ p.2, e₃ p.3)
    map_mix' := fun p q α ↦ by ext <;> simp [e₁.map_mix, e₂.map_mix, e₃.map_mix]
    injective' := fun p q h ↦ ComboMixture.ext (e₁.injective (congrArg Prod.fst h))
      (e₂.injective (congrArg (fun z ↦ z.2.1) h))
      (e₃.injective (congrArg (fun z ↦ z.2.2) h))
    span_sub_eq_top' := by
      rw [eq_top_iff]; intro z _
      obtain ⟨x₁₀⟩ := MixtureSpace.nonempty (M := M₁)
      obtain ⟨x₂₀⟩ := MixtureSpace.nonempty (M := M₂)
      obtain ⟨x₃₀⟩ := MixtureSpace.nonempty (M := M₃)
      let S := Submodule.span ℝ {a | ∃ p q : ComboMixture M₁ M₂ M₃,
        a = (e₁ p.1, e₂ p.2, e₃ p.3) - (e₁ q.1, e₂ q.2, e₃ q.3)}
      rcases e₁.eq_pos_smul_sub z.1 with ⟨l₁, _, x₁, y₁, hz₁⟩
      rcases e₂.eq_pos_smul_sub z.2.1 with ⟨l₂, _, x₂, y₂, hz₂⟩
      rcases e₃.eq_pos_smul_sub z.2.2 with ⟨l₃, _, x₃, y₃, hz₃⟩
      have h1 : (z.1, 0, 0) ∈ S := (show (z.1, 0, 0) =
          l₁ • ((e₁ x₁, e₂ x₂₀, e₃ x₃₀) - (e₁ y₁, e₂ x₂₀, e₃ x₃₀)) by ext <;> simp [hz₁]) ▸
        Submodule.smul_mem _ l₁ (Submodule.subset_span ⟨⟨x₁, x₂₀, x₃₀⟩, ⟨y₁, x₂₀, x₃₀⟩, rfl⟩)
      have h2 : (0, z.2.1, 0) ∈ S := (show (0, z.2.1, 0) =
          l₂ • ((e₁ x₁₀, e₂ x₂, e₃ x₃₀) - (e₁ x₁₀, e₂ y₂, e₃ x₃₀)) by ext <;> simp [hz₂]) ▸
        Submodule.smul_mem _ l₂ (Submodule.subset_span ⟨⟨x₁₀, x₂, x₃₀⟩, ⟨x₁₀, y₂, x₃₀⟩, rfl⟩)
      have h3 : (0, 0, z.2.2) ∈ S := (show (0, 0, z.2.2) =
          l₃ • ((e₁ x₁₀, e₂ x₂₀, e₃ x₃) - (e₁ x₁₀, e₂ x₂₀, e₃ y₃)) by ext <;> simp [hz₃]) ▸
        Submodule.smul_mem _ l₃ (Submodule.subset_span ⟨⟨x₁₀, x₂₀, x₃⟩, ⟨x₁₀, x₂₀, y₃⟩, rfl⟩)
      exact (show z = (z.1, 0, 0) + (0, z.2.1, 0) + (0, 0, z.2.2) by ext <;> simp) ▸
        S.add_mem (S.add_mem h1 h2) h3 }

/-- `Example \ref{ex:combo}` (universe-polymorphic dimension additivity):
`mixDim (ComboMixture M₁ M₂ M₃)` equals the lifted sum of `mixDim M₁`, `mixDim M₂`,
`mixDim M₃`. -/
theorem lift_mixDim (M₁ : Type u) (M₂ : Type v) (M₃ : Type w)
    [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃] :
    mixDim (ComboMixture M₁ M₂ M₃) =
      Cardinal.lift.{max v w, u} (mixDim M₁) +
      Cardinal.lift.{max u w, v} (mixDim M₂) +
      Cardinal.lift.{max u v, w} (mixDim M₃) := by
  rw [mixDim_eq_rank (prodEfficientEmbedding M₁ M₂ M₃), rank_prod, rank_prod,
    ← mixDim_eq_rank (EfficientEmbedding.canonicalEfficientEmbedding M₁),
    ← mixDim_eq_rank (EfficientEmbedding.canonicalEfficientEmbedding M₂),
    ← mixDim_eq_rank (EfficientEmbedding.canonicalEfficientEmbedding M₃),
    Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_lift, add_assoc]

/-- `Example \ref{ex:combo}` (dimension additivity):
`mixDim (ComboMixture M₁ M₂ M₃) = mixDim M₁ + mixDim M₂ + mixDim M₃`. -/
theorem mixDim_eq (M₁ M₂ M₃ : Type u) [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃] :
    mixDim (ComboMixture M₁ M₂ M₃) = mixDim M₁ + mixDim M₂ + mixDim M₃ := by
  simpa using lift_mixDim M₁ M₂ M₃

/-- Full summary of `Example \ref{ex:combo}`: starting from countable-dimensional `M₁` satisfying
`SI` and `MC`, combining with indifferent `M₂` and incomparable `M₃` yields `SI`, `MC`, `MR`,
`CD`, and `mixDim = mixDim M₁ + mixDim M₂ + mixDim M₃`. -/
theorem example_combo_summary (M₁ M₂ M₃ : Type u)
    [MixtureSpace M₁] [MixtureSpace M₂] [MixtureSpace M₃]
    [Preorder M₁] [Preorder M₂] [Preorder M₃] [IsMixturePreorder M₁]
    (h₂ : ∀ x y : M₂, x ≤ y) (h₃ : ∀ x y : M₃, x ≤ y → x = y)
    (hMC₁ : IsMixtureContinuous M₁) (hdim₁ : mixDim M₁ ≤ Cardinal.aleph0) :
    IsMixturePreorder (ComboMixture M₁ M₂ M₃) ∧
    IsMixtureContinuous (ComboMixture M₁ M₂ M₃) ∧
    HasMultiRep (ComboMixture M₁ M₂ M₃) ∧
    HasCountableDomination (ComboMixture M₁ M₂ M₃) ∧
    mixDim (ComboMixture M₁ M₂ M₃) = mixDim M₁ + mixDim M₂ + mixDim M₃ :=
  ⟨isMixturePreorder_of_indiff_incomp h₂ h₃,
    (isMixtureContinuous_iff_of_indiff_incomp h₂ h₃).mpr hMC₁,
    (hasMultiRep_iff_of_indiff_incomp h₂ h₃).mpr
      (isMixtureContinuous_imp_hasMultiRep_of_countable_mixDim hdim₁ hMC₁),
    (hasCountableDomination_iff_of_indiff_incomp h₂ h₃).mpr
      (countable_mixDim_imp_hasCountableDomination hdim₁),
    mixDim_eq M₁ M₂ M₃⟩

end ComboMixture

/-! ### Example `\ref{ex:SDnotAr}` Part 1: Normed-Ball Preorder on `W × ℝ` -/

private theorem exists_dom_ratio {C : ℝ} (hC : 0 ≤ C) :
    ∃ α : unitInterval, 0 < α ∧ α < 1 ∧ ∀ x : ℝ, x ≤ C → (1 - (α : ℝ)) * x ≤ (α : ℝ) := by
  let α : unitInterval := ⟨(C + 1) / (C + 2),
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
  refine ⟨α, by change (0 : ℝ) < (C + 1) / (C + 2); positivity,
    by change (C + 1) / (C + 2) < 1; rw [div_lt_one (by linarith)]; linarith, fun x hx ↦ ?_⟩
  have h1α : 1 - (α : ℝ) = 1 / (C + 2) := by
    change 1 - (C + 1) / (C + 2) = 1 / (C + 2); field_simp [show C + 2 ≠ 0 by linarith]; ring
  have hm : (1 / (C + 2)) * x ≤ C / (C + 2) := by
    have := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 1 / (C + 2) by positivity)
    linarith [show (1 / (C + 2)) * C = C / (C + 2) by ring]
  have hd : C / (C + 2) ≤ (C + 1) / (C + 2) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [h1α]; exact hm.trans hd

/-- Wrapper around `W × ℝ` for Example `\ref{ex:SDnotAr}` (`(w, b) ≤ (v, a) ↔ ‖v - w‖ ≤ a - b`),
avoiding an orphan global `Preorder` instance on `W × ℝ`. -/
@[ext]
structure NormBallSpace (W : Type*) where
  /-- Vector coordinate in `W`. -/
  fst : W
  /-- Real height coordinate in `ℝ`. -/
  snd : ℝ

namespace NormBallSpace

section Algebra

variable {W : Type*}

instance [Zero W] : Zero (NormBallSpace W) := ⟨⟨0, 0⟩⟩
instance [Add W] : Add (NormBallSpace W) := ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩
instance [Neg W] : Neg (NormBallSpace W) := ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩
instance [Sub W] : Sub (NormBallSpace W) := ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩
instance [SMul ℕ W] : SMul ℕ (NormBallSpace W) := ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩
instance [SMul ℤ W] : SMul ℤ (NormBallSpace W) := ⟨fun z x ↦ ⟨z • x.1, z • x.2⟩⟩
instance [SMul ℝ W] : SMul ℝ (NormBallSpace W) := ⟨fun c x ↦ ⟨c • x.1, c * x.2⟩⟩

@[simp] theorem zero_fst [Zero W] : (0 : NormBallSpace W).fst = 0 := rfl
@[simp] theorem zero_snd [Zero W] : (0 : NormBallSpace W).snd = 0 := rfl

theorem toProd_injective : Function.Injective (fun x : NormBallSpace W ↦ (x.1, x.2)) :=
  fun _ _ h ↦ NormBallSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance instAddCommGroup [AddCommGroup W] : AddCommGroup (NormBallSpace W) :=
  toProd_injective.addCommGroup (fun x ↦ (x.1, x.2)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [AddCommGroup W] [Module ℝ W] : Module ℝ (NormBallSpace W) :=
  toProd_injective.module ℝ
    { toFun := fun x ↦ (x.1, x.2), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instMixtureSpace [AddCommGroup W] [Module ℝ W] : MixtureSpace (NormBallSpace W) :=
  MixtureSpace.ofModule

instance instIsModuleMixtureSpace [AddCommGroup W] [Module ℝ W] :
    MixtureSpace.IsModuleMixtureSpace (NormBallSpace W) :=
  MixtureSpace.isModuleMixtureSpace_ofModule (NormBallSpace W)

@[simp] theorem mix_fst [AddCommGroup W] [Module ℝ W] (x y : NormBallSpace W)
    (α : unitInterval) : (MixtureSpace.mix x y α).fst = (α : ℝ) • x.fst + (1 - (α : ℝ)) • y.fst :=
  rfl
@[simp] theorem mix_snd [AddCommGroup W] [Module ℝ W] (x y : NormBallSpace W)
    (α : unitInterval) : (MixtureSpace.mix x y α).snd = (α : ℝ) * x.snd + (1 - (α : ℝ)) * y.snd :=
  rfl

/-- Canonical linear equivalence `NormBallSpace W ≃ₗ[ℝ] W × ℝ`. -/
def toProdLinearEquiv (W : Type*) [AddCommGroup W] [Module ℝ W] :
    NormBallSpace W ≃ₗ[ℝ] W × ℝ where
  toFun x := (x.1, x.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toProdLinearEquiv_apply [AddCommGroup W] [Module ℝ W] (x : NormBallSpace W) :
    toProdLinearEquiv W x = (x.1, x.2) := rfl
@[simp] theorem toProdLinearEquiv_symm_apply [AddCommGroup W] [Module ℝ W] (p : W × ℝ) :
    (toProdLinearEquiv W).symm p = ⟨p.1, p.2⟩ := rfl

end Algebra

section Order

variable {W : Type*} [NormedAddCommGroup W]

instance instPartialOrder : PartialOrder (NormBallSpace W) where
  le x y := ‖y.1 - x.1‖ ≤ y.2 - x.2
  le_refl x := by simp
  le_trans x y z hxy hyz := by
    have := norm_add_le (z.1 - y.1) (y.1 - x.1); rw [sub_add_sub_cancel] at this; linarith
  le_antisymm x y hxy hyx := by
    have hrev : ‖y.1 - x.1‖ ≤ x.2 - y.2 := norm_sub_rev x.1 y.1 ▸ hyx
    have hnn : 0 ≤ ‖y.1 - x.1‖ := norm_nonneg _
    exact NormBallSpace.ext
      (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) hnn))).symm (by linarith)

theorem le_iff (x y : NormBallSpace W) : x ≤ y ↔ ‖y.1 - x.1‖ ≤ y.2 - x.2 := Iff.rfl

/-- Indifference in `NormBallSpace W` implies equality (`x ~ y → x = y`). -/
theorem eq_of_le_of_le {x y : NormBallSpace W} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  le_antisymm hxy hyx

/-- `NormBallSpace W` is downward directed (`∀ x y, ∃ z, z ≤ x ∧ z ≤ y`). -/
theorem exists_le_le (x y : NormBallSpace W) : ∃ z : NormBallSpace W, z ≤ x ∧ z ≤ y :=
  ⟨⟨0, min (x.2 - ‖x.1‖) (y.2 - ‖y.1‖)⟩,
    by rw [le_iff, sub_zero]; linarith [min_le_left (x.2 - ‖x.1‖) (y.2 - ‖y.1‖)],
    by rw [le_iff, sub_zero]; linarith [min_le_right (x.2 - ‖x.1‖) (y.2 - ‖y.1‖)]⟩

/-- `NormBallSpace W` is upward directed (`∀ x y, ∃ z, x ≤ z ∧ y ≤ z`). -/
theorem exists_ge_ge (x y : NormBallSpace W) : ∃ z : NormBallSpace W, x ≤ z ∧ y ≤ z :=
  ⟨⟨0, max (x.2 + ‖x.1‖) (y.2 + ‖y.1‖)⟩,
    by rw [le_iff, zero_sub, norm_neg]; linarith [le_max_left (x.2 + ‖x.1‖) (y.2 + ‖y.1‖)],
    by rw [le_iff, zero_sub, norm_neg]; linarith [le_max_right (x.2 + ‖x.1‖) (y.2 + ‖y.1‖)]⟩

end Order

instance instIsMixturePreorder {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    IsMixturePreorder (NormBallSpace W) where
  mix_le_mix_iff x y z α h0 _ := by
    have hα : (0 : ℝ) < α := h0
    have hfst : (MixtureSpace.mix y z α).1 - (MixtureSpace.mix x z α).1 = (α : ℝ) • (y.1 - x.1) :=
      by simp only [mix_fst, smul_sub]; abel
    have hsnd : (MixtureSpace.mix y z α).2 - (MixtureSpace.mix x z α).2 = (α : ℝ) * (y.2 - x.2) :=
      by simp only [mix_snd]; ring
    rw [le_iff, le_iff, hfst, hsnd, norm_smul, Real.norm_of_nonneg hα.le]
    exact (mul_le_mul_iff_right₀ hα).symm

theorem le_of_forall_pos_le_mix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x y z : NormBallSpace W} (h : ∀ α : unitInterval, 0 < α → z ≤ MixtureSpace.mix x y α) :
    z ≤ y := by
  rw [le_iff]; by_contra! hgt
  let K : ℝ := |x.2 - y.2| + ‖y.1 - x.1‖ + 1
  have hK : 0 < K := by positivity
  let α₀ : ℝ := min 1 ((‖y.1 - z.1‖ - (y.2 - z.2)) / (2 * K))
  have hα₀_pos : 0 < α₀ := lt_min one_pos (div_pos (sub_pos.mpr hgt) (by positivity))
  let α : unitInterval := ⟨α₀, hα₀_pos.le, min_le_left _ _⟩
  have hα := (le_iff z (MixtureSpace.mix x y α)).mp (h α hα₀_pos)
  have heq : y.1 - z.1 = ((MixtureSpace.mix x y α).1 - z.1) + α₀ • (y.1 - x.1) := by
    rw [mix_fst]; simp only [smul_sub, sub_smul, one_smul]; abel
  have htri : ‖y.1 - z.1‖ ≤ ‖(MixtureSpace.mix x y α).1 - z.1‖ + α₀ * ‖y.1 - x.1‖ := by
    have hna := norm_add_le ((MixtureSpace.mix x y α).1 - z.1) (α₀ • (y.1 - x.1))
    rwa [← heq, norm_smul, Real.norm_of_nonneg hα₀_pos.le] at hna
  have hsnd : (MixtureSpace.mix x y α).2 - z.2 = (y.2 - z.2) + α₀ * (x.2 - y.2) := by
    rw [mix_snd]; change α₀ * x.2 + (1 - α₀) * y.2 - z.2 = _; ring
  have h1 : α₀ * (x.2 - y.2 + ‖y.1 - x.1‖) ≤ α₀ * K :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (x.2 - y.2)]) hα₀_pos.le
  have h2 : α₀ * K ≤ (‖y.1 - z.1‖ - (y.2 - z.2)) / 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (min_le_right 1 ((‖y.1 - z.1‖ - (y.2 - z.2)) / (2 * K))) hK.le
    linarith [show ((‖y.1 - z.1‖ - (y.2 - z.2)) / (2 * K)) * K =
      (‖y.1 - z.1‖ - (y.2 - z.2)) / 2 by field_simp [hK.ne']]
  linarith

/-- `Example \ref{ex:SDnotAr}` (part 1): `NormBallSpace W` satisfies mixture continuity `MC`. -/
theorem isMixtureContinuous (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    IsMixtureContinuous (NormBallSpace W) :=
  fun _ _ _ hlt ↦ le_of_forall_pos_le_mix fun α hα ↦ le_of_lt (hlt α hα)

theorem weaklyDominates_unit_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v w : NormBallSpace W) (α : unitInterval) :
    MixtureSpace.mix (0 : NormBallSpace W) v α ≤
        MixtureSpace.mix (⟨0, 1⟩ : NormBallSpace W) w α ↔
      (1 - (α : ℝ)) * (‖v.1 - w.1‖ + (v.2 - w.2)) ≤ (α : ℝ) := by
  have hfst : (MixtureSpace.mix (⟨0, 1⟩ : NormBallSpace W) w α).1 -
      (MixtureSpace.mix (0 : NormBallSpace W) v α).1 = (1 - (α : ℝ)) • (w.1 - v.1) := by
    simp only [mix_fst, zero_fst, smul_zero, zero_add, smul_sub]
  have hsnd : (MixtureSpace.mix (⟨0, 1⟩ : NormBallSpace W) w α).2 -
      (MixtureSpace.mix (0 : NormBallSpace W) v α).2 = (α : ℝ) - (1 - (α : ℝ)) * (v.2 - w.2) := by
    simp only [mix_snd, zero_snd]; ring
  rw [le_iff, hfst, hsnd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr α.2.2), norm_sub_rev]
  constructor <;> intro h <;> linarith

/-- `Example \ref{ex:SDnotAr}` (part 1): `((0, 1), (0, 0))` weakly dominates every pair in
`PreorderGraph (NormBallSpace W)`. -/
theorem unit_weaklyDominates_all {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((⟨0, 1⟩, 0) : NormBallSpace W × NormBallSpace W) ∈ PreorderGraph (NormBallSpace W) ∧
    ∀ q ∈ PreorderGraph (NormBallSpace W),
      WeaklyDominates (NormBallSpace W) (⟨0, 1⟩, 0) q := by
  refine ⟨by rw [mem_preorderGraph_iff, le_iff]; simp, fun ⟨v, w⟩ hvw ↦ ?_⟩
  rw [mem_preorderGraph_iff] at hvw
  obtain ⟨α, hα0, hα1, hdom⟩ := exists_dom_ratio
    (add_nonneg (norm_nonneg (v.1 - w.1)) (le_trans (norm_nonneg (v.1 - w.1)) hvw))
  exact ⟨α, hα0, hα1, (weaklyDominates_unit_iff v w α).mpr (hdom _ le_rfl)⟩

/-- `Example \ref{ex:SDnotAr}` (part 1): `NormBallSpace W` satisfies singleton domination `SD`. -/
theorem hasSingletonDomination (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    HasSingletonDomination (NormBallSpace W) :=
  ⟨(⟨0, 1⟩, 0), unit_weaklyDominates_all.1, unit_weaklyDominates_all.2⟩

/-- `Example \ref{ex:SDnotAr}` (part 1): `NormBallSpace W` satisfies countable domination `CD`. -/
theorem hasCountableDomination (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    HasCountableDomination (NormBallSpace W) :=
  hasSingletonDomination_imp_hasCountableDomination (hasSingletonDomination W)

/-- `Example \ref{ex:SDnotAr}` (part 1): `mixDim (NormBallSpace W) = Module.rank ℝ W + 1`. -/
theorem mixDim_eq (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    mixDim (NormBallSpace W) = Module.rank ℝ W + 1 := by
  rw [mixDim_eq_rank (EfficientEmbedding.self (NormBallSpace W)), (toProdLinearEquiv W).rank_eq,
    rank_prod, CommSemiring.rank_self]; simp

/-- `Example \ref{ex:SDnotAr}` (part 1): when `W` is nontrivial, `NormBallSpace W` fails `Ar`
because `(⟨v, 1⟩, 0) ∈ Γ_≻` (with `‖v‖ = 1`) does not weakly dominate `(⟨0, 1⟩, 0)`. -/
theorem not_isArchimedeanDom (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W] :
    ¬ IsArchimedeanDom (NormBallSpace W) := by
  intro hAr
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let v : W := ‖w₀‖⁻¹ • w₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hp : (⟨v, 1⟩, (0 : NormBallSpace W)) ∈ StrictPreorderGraph (NormBallSpace W) := by
    rw [mem_strictPreorderGraph_iff, lt_iff_le_not_ge, le_iff, le_iff]
    exact ⟨by simp [hv_norm], by simp [hv_norm]⟩
  have hq : (⟨0, 1⟩, (0 : NormBallSpace W)) ∈ PreorderGraph (NormBallSpace W) := by
    rw [mem_preorderGraph_iff, le_iff]; simp
  obtain ⟨α, _, hα1, hmix⟩ := hAr _ hp _ hq
  rw [le_iff, mix_fst, mix_fst, mix_snd, mix_snd] at hmix
  simp only [zero_fst, zero_snd, smul_zero, add_zero, sub_zero, mul_zero, zero_add, mul_one,
    norm_smul, Real.norm_of_nonneg α.2.1, hv_norm] at hmix
  linarith [show (α : ℝ) < 1 from hα1]

end NormBallSpace

/-! ### Example `\ref{ex:SDnotAr}` Part 2: Finitely Supported Sequences over `W × ℝ` -/

/-- Finitely supported sequences `ℕ →₀ NormBallSpace W` with the pointwise preorder
(`Example \ref{ex:SDnotAr}`, part 2). -/
@[ext]
structure NormBallSeq (W : Type*) [AddCommGroup W] where
  /-- Underlying finitely supported sequence `ℕ →₀ NormBallSpace W`. -/
  toFinsupp : ℕ →₀ NormBallSpace W

namespace NormBallSeq

section Core

variable {W : Type*} [AddCommGroup W]

instance instFunLike : FunLike (NormBallSeq W) ℕ (NormBallSpace W) where
  coe f := f.toFinsupp
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

instance instZero : Zero (NormBallSeq W) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (NormBallSeq W) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
noncomputable instance instNeg : Neg (NormBallSeq W) := ⟨fun f ↦ ⟨-f.1⟩⟩
noncomputable instance instSub : Sub (NormBallSeq W) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
noncomputable instance instSMulNat : SMul ℕ (NormBallSeq W) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
noncomputable instance instSMulInt : SMul ℤ (NormBallSeq W) := ⟨fun z f ↦ ⟨z • f.1⟩⟩
noncomputable instance instSMulReal [Module ℝ W] : SMul ℝ (NormBallSeq W) := ⟨fun c f ↦ ⟨c • f.1⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : NormBallSeq W) n = 0 := rfl
@[simp] theorem add_apply (f g : NormBallSeq W) (n : ℕ) : (f + g) n = f n + g n := rfl
@[simp] theorem neg_apply (f : NormBallSeq W) (n : ℕ) : (-f) n = -f n := rfl
@[simp] theorem sub_apply (f g : NormBallSeq W) (n : ℕ) : (f - g) n = f n - g n := rfl
@[simp] theorem smul_apply [Module ℝ W] (c : ℝ) (f : NormBallSeq W) (n : ℕ) :
    (c • f) n = c • f n := rfl

noncomputable instance instAddCommGroup : AddCommGroup (NormBallSeq W) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule [Module ℝ W] : Module ℝ (NormBallSeq W) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f n ↦ f n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

noncomputable instance instMixtureSpace [Module ℝ W] : MixtureSpace (NormBallSeq W) :=
  MixtureSpace.ofModule

instance instIsModuleMixtureSpace [Module ℝ W] :
    MixtureSpace.IsModuleMixtureSpace (NormBallSeq W) :=
  MixtureSpace.isModuleMixtureSpace_ofModule (NormBallSeq W)

theorem mix_apply [Module ℝ W] (f g : NormBallSeq W) (α : unitInterval) (n : ℕ) :
    MixtureSpace.mix f g α n = MixtureSpace.mix (f n) (g n) α := by
  rw [MixtureSpace.module_mix_eq, MixtureSpace.module_mix_eq]; rfl

/-- Characteristic sequence `(0, 1_A)` supported on `A : Finset ℕ` (`main.tex` line 1327). -/
noncomputable def indicator (A : Finset ℕ) : NormBallSeq W :=
  ⟨Finsupp.indicator A fun _ _ ↦ ⟨0, 1⟩⟩

@[simp] theorem indicator_apply_of_mem {A : Finset ℕ} {n : ℕ} (hn : n ∈ A) :
    (indicator A : NormBallSeq W) n = ⟨0, 1⟩ := Finsupp.indicator_of_mem hn _
@[simp] theorem indicator_apply_of_notMem {A : Finset ℕ} {n : ℕ} (hn : n ∉ A) :
    (indicator A : NormBallSeq W) n = 0 := Finsupp.indicator_of_notMem hn _

@[simp] theorem support_indicator_eq (A : Finset ℕ) :
    (indicator A : NormBallSeq W).toFinsupp.support = A := by
  ext n; rw [Finsupp.mem_support_iff]; change (indicator A : NormBallSeq W) n ≠ 0 ↔ n ∈ A
  by_cases hn : n ∈ A <;> simp [hn, NormBallSpace.ext_iff]

end Core

/-- Canonical linear equivalence `NormBallSeq W ≃ₗ[ℝ] (ℕ →₀ NormBallSpace W)`. -/
def toFinsuppLinearEquiv (W : Type*) [AddCommGroup W] [Module ℝ W] :
    NormBallSeq W ≃ₗ[ℝ] (ℕ →₀ NormBallSpace W) where
  toFun f := f.toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Order

variable {W : Type*} [NormedAddCommGroup W]

instance instPartialOrder : PartialOrder (NormBallSeq W) where
  le g f := ∀ n : ℕ, g n ≤ f n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := (h1 n).trans (h2 n)
  le_antisymm _ _ h1 h2 := DFunLike.coe_injective (funext fun n ↦ le_antisymm (h1 n) (h2 n))

theorem le_iff (g f : NormBallSeq W) : g ≤ f ↔ ∀ n : ℕ, g n ≤ f n := Iff.rfl

theorem indicator_nonneg (A : Finset ℕ) : (0 : NormBallSeq W) ≤ indicator A := fun n ↦ by
  by_cases hn : n ∈ A <;> simp [hn, NormBallSpace.le_iff]

end Order

instance instIsMixturePreorder {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    IsMixturePreorder (NormBallSeq W) where
  mix_le_mix_iff g f h α h0 h1 := by
    simp only [le_iff, mix_apply]
    exact forall_congr' fun n ↦ IsMixturePreorder.mix_le_mix_iff (g n) (f n) (h n) α h0 h1

/-- `Example \ref{ex:SDnotAr}` (part 2): `NormBallSeq W` satisfies mixture continuity `MC`. -/
theorem isMixtureContinuous (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    IsMixtureContinuous (NormBallSeq W) := fun f g h hlt n ↦
  NormBallSpace.le_of_forall_pos_le_mix fun α hα ↦ by
    simpa only [mix_apply] using (le_iff h (MixtureSpace.mix f g α)).mp (le_of_lt (hlt α hα)) n

/-- `Example \ref{ex:SDnotAr}` (part 2): `D = {(indicator A, 0) | A finite}` witnesses `CD`. -/
theorem hasCountableDomination_via_indicators (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] :
    let D : Set (NormBallSeq W × NormBallSeq W) := Set.range fun A : Finset ℕ ↦ (indicator A, 0)
    D ⊆ PreorderGraph (NormBallSeq W) ∧ D.Countable ∧
      ∀ q ∈ PreorderGraph (NormBallSeq W), ∃ p ∈ D, WeaklyDominates (NormBallSeq W) p q := by
  refine ⟨fun _ ⟨A, hA⟩ ↦ hA ▸ indicator_nonneg A, Set.countable_range _, fun ⟨f, g⟩ hfg ↦ ?_⟩
  rw [mem_preorderGraph_iff] at hfg
  let A : Finset ℕ := (f - g).toFinsupp.support
  have hterm : ∀ n : ℕ, 0 ≤ ‖(f n).1 - (g n).1‖ + ((f n).2 - (g n).2) := fun n ↦
    add_nonneg (norm_nonneg _)
      (le_trans (norm_nonneg ((f n).1 - (g n).1)) ((NormBallSpace.le_iff _ _).mp (hfg n)))
  obtain ⟨α, hα0, hα1, hdom⟩ := exists_dom_ratio (Finset.sum_nonneg fun n _ ↦ hterm n)
  refine ⟨(indicator A, 0), ⟨A, rfl⟩, α, hα0, hα1, fun n ↦ ?_⟩
  simp only [mix_apply, zero_apply]
  by_cases hn : n ∈ A
  · rw [indicator_apply_of_mem hn, NormBallSpace.weaklyDominates_unit_iff]
    exact hdom _ (Finset.single_le_sum (fun m _ ↦ hterm m) hn)
  · have hfg_eq : f n = g n := sub_eq_zero.mp (Finsupp.notMem_support_iff.mp hn)
    rw [indicator_apply_of_notMem hn, hfg_eq]

/-- `Example \ref{ex:SDnotAr}` (part 2): `NormBallSeq W` satisfies countable domination `CD`. -/
theorem hasCountableDomination (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    HasCountableDomination (NormBallSeq W) :=
  ⟨_, hasCountableDomination_via_indicators W⟩

/-- `Example \ref{ex:SDnotAr}` (part 2): `NormBallSeq W` fails singleton domination `SD`. -/
theorem not_hasSingletonDomination (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ¬ HasSingletonDomination (NormBallSeq W) := by
  rintro ⟨⟨f, g⟩, _, hdom⟩
  let N : ℕ := (f.toFinsupp.support ∪ g.toFinsupp.support).sup Nat.succ
  have hN : N ∉ f.toFinsupp.support ∪ g.toFinsupp.support := fun hm ↦
    Nat.lt_irrefl N (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hm))
  have hfN : f N = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hN (Finset.mem_union_left _ h)
  have hgN : g N = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hN (Finset.mem_union_right _ h)
  obtain ⟨α, _, hα1, hmix⟩ := hdom (indicator {N}, 0) (indicator_nonneg {N})
  have hN_le := (le_iff _ _).mp hmix N
  simp only [mix_apply, hfN, hgN, indicator_apply_of_mem (Finset.mem_singleton_self N),
    zero_apply, NormBallSpace.le_iff, NormBallSpace.mix_fst, NormBallSpace.mix_snd,
    NormBallSpace.zero_fst, NormBallSpace.zero_snd, smul_zero, add_zero, sub_zero, norm_zero,
    mul_zero, zero_add, mul_one] at hN_le
  linarith [show (α : ℝ) < 1 from hα1]

/-- `Example \ref{ex:SDnotAr}` (part 2): `NormBallSeq W` fails the Archimedean axiom `Ar`. -/
theorem not_isArchimedeanDom (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ¬ IsArchimedeanDom (NormBallSeq W) :=
  fun hAr ↦ not_hasSingletonDomination W (isArchimedeanDom_imp_hasSingletonDomination hAr)

/-- Mixture dimension of `NormBallSeq W`: `Cardinal.aleph0 * (Module.rank ℝ W + 1)`. -/
theorem mixDim_eq (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    mixDim (NormBallSeq W) = Cardinal.aleph0 * (Module.rank ℝ W + 1) := by
  rw [mixDim_eq_rank (EfficientEmbedding.self (NormBallSeq W)), (toFinsuppLinearEquiv W).rank_eq,
    rank_finsupp, Cardinal.mk_nat, ← mixDim_eq_rank (EfficientEmbedding.self (NormBallSpace W)),
    NormBallSpace.mixDim_eq W]; simp

end NormBallSeq

/-! ### Proposition `\ref{p:dim}`: Countable Domination Does Not Imply Countable Dimension -/

@[instance_reducible]
private def completeIndifferencePreorder (M : Type*) : Preorder M :=
  { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl := fun _ ↦ trivial,
    le_trans := fun _ _ _ _ _ ↦ trivial, lt_iff_le_not_ge := fun _ _ ↦ by simp }

@[instance_reducible]
private def completeIncomparabilityPreorder (M : Type*) : Preorder M :=
  { le := (· = ·), lt := fun _ _ ↦ False, le_refl := fun _ ↦ rfl,
    le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2,
    lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm] }

/-- Concrete witness refuting the converse of Proposition `\ref{p:dim}` via
`Example \ref{ex:combo}`: `M₁ = FinsuppPointwise (ULift Unit)` (1-dimensional, satisfying `MC`,
and hence `MR` by Theorem `\ref{t:count}` and `CD` by Proposition `\ref{p:dim}`) combined with
uncountable-dimensional `ℝ →₀ ℝ` factors `M₂` (indifferent) and `M₃` (incomparable). -/
theorem exists_isMixtureContinuous_hasMultiRep_hasCountableDomination_uncountable_mixDim :
    ∃ (M : Type u) (_ : MixtureSpace M) (P : Preorder M) (_ : @IsMixturePreorder M _ P),
      @IsMixtureContinuous M _ P ∧ @HasMultiRep M _ P ∧
      @HasCountableDomination M _ P ∧ Cardinal.aleph0 < mixDim M := by
  let M₁ := FinsuppPointwise (ULift.{u} Unit)
  let M₂ := ULift.{u} ℝ →₀ ℝ
  let M₃ := ULift.{u} ℝ →₀ ℝ
  let _ : MixtureSpace M₂ := MixtureSpace.ofModule
  let _ : MixtureSpace.IsModuleMixtureSpace M₂ := MixtureSpace.isModuleMixtureSpace_ofModule M₂
  let _ : MixtureSpace M₃ := MixtureSpace.ofModule
  let P₂ : Preorder M₂ := completeIndifferencePreorder M₂
  let P₃ : Preorder M₃ := completeIncomparabilityPreorder M₃
  let eqv : M₁ ≃ₗ[ℝ] (ULift.{u} Unit →₀ ℝ) :=
    ⟨⟨⟨fun f ↦ f.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdim₁ : mixDim M₁ ≤ Cardinal.aleph0 := by
    rw [mixDim_eq_rank (EfficientEmbedding.self M₁), eqv.rank_eq, rank_finsupp_self]; simp
  obtain ⟨hSI, hMC, hMR, hCD, hdim⟩ :=
    @ComboMixture.example_combo_summary M₁ M₂ M₃ _ _ _ _ P₂ P₃ _ (fun _ _ ↦ trivial)
      (fun _ _ h ↦ h) (FinsuppPointwise.isMixtureContinuous (ULift.{u} Unit)) hdim₁
  have hdim₂ : Cardinal.aleph0 < mixDim M₂ := by
    rw [mixDim_eq_rank (EfficientEmbedding.self M₂), rank_finsupp_self,
      Cardinal.aleph0_lt_lift, Cardinal.aleph0_lt_mk_iff]
    exact Equiv.ulift.symm.injective.uncountable
  exact ⟨ComboMixture M₁ M₂ M₃, inferInstance, @ComboMixture.instPreorder M₁ M₂ M₃ _ P₂ P₃, hSI,
    hMC, hMR, hCD, hdim ▸ lt_of_lt_of_le hdim₂ (le_trans le_add_self le_self_add)⟩

/-- Proposition `\ref{p:dim}` (converse failure): countable domination does not imply countable
mixture dimension, even for mixture preorders satisfying `MC`. -/
theorem not_forall_hasCountableDomination_imp_countable_mixDim :
    ¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      IsMixtureContinuous M → HasCountableDomination M → mixDim M ≤ Cardinal.aleph0 := by
  intro h
  obtain ⟨M, _, P, _, hMC, _, hCD, hdim⟩ :=
    exists_isMixtureContinuous_hasMultiRep_hasCountableDomination_uncountable_mixDim.{u}
  exact absurd (h M hMC hCD) (not_le_of_gt hdim)

/-- Proposition `\ref{p:dim}`: countable mixture dimension implies `CD`, while the converse fails
even for mixture preorders satisfying `MC`. -/
theorem prop_dim :
    (∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      mixDim M ≤ Cardinal.aleph0 → HasCountableDomination M) ∧
    ¬ (∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      IsMixtureContinuous M → HasCountableDomination M → mixDim M ≤ Cardinal.aleph0) :=
  ⟨fun _ _ _ _ h ↦ countable_mixDim_imp_hasCountableDomination h,
    not_forall_hasCountableDomination_imp_countable_mixDim⟩

end Papers.arxiv_2102_06898
