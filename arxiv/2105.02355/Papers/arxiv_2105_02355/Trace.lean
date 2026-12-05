module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Trace Submodules and Direct-Sum Additivity

This module formalizes the trace submodule $\mathrm{tr}_L(N)$ of a left $\Lambda$-module $L$ on a
left $\Lambda$-module $N$ over a ring $\Lambda$, together with its functoriality, vanishing under
vanishing homomorphism spaces, and additivity on direct sums and quotients.

## Main declarations

* `Papers.arxiv_2105_02355.traceSubmodule`: the trace submodule $\mathrm{tr}_L(N)$ defined as the
  supremum of the ranges of all $\Lambda$-linear maps $L \to_\Lambda N$.
* `Papers.arxiv_2105_02355.traceSubmodule_def`: unfolding identity for `traceSubmodule`.
* `Papers.arxiv_2105_02355.mem_traceSubmodule_iff`: membership in `traceSubmodule L N` as a
  finite sum of images of $\Lambda$-linear maps $L \to_\Lambda N$.
* `Papers.arxiv_2105_02355.range_le_traceSubmodule`: the range of every $f : L \to_\Lambda N$ is
  contained in `traceSubmodule L N`.
* `Papers.arxiv_2105_02355.traceSubmodule_self`: $\mathrm{tr}_L(L) = \top$.
* `Papers.arxiv_2105_02355.traceSubmodule_eq_top_of_linearEquiv`: if $L \simeq_\Lambda N$, then
  $\mathrm{tr}_L(N) = \top$.
* `Papers.arxiv_2105_02355.map_traceSubmodule_le`: functoriality
  $g(\mathrm{tr}_L(N)) \le \mathrm{tr}_L(N')$ for $g : N \to_\Lambda N'$.
* `Papers.arxiv_2105_02355.traceSubmodule_le_iff`: universal property characterizing
  $\mathrm{tr}_L(N) \le K$.
* `Papers.arxiv_2105_02355.traceSubmodule_le_of_subsingleton_hom`,
  `Papers.arxiv_2105_02355.traceSubmodule_eq_of_subsingleton_hom`, and
  `Papers.arxiv_2105_02355.traceSubmodule_eq_bot_of_subsingleton_hom`: trace bounds and
  factorizations when $\mathrm{Hom}_\Lambda(L, N \⧸ U) = 0$ or $\mathrm{Hom}_\Lambda(L, N) = 0$.
* `Papers.arxiv_2105_02355.traceSubmodule_eq_of_height_split`: if a submodule $U \le M$ satisfies
  $\mathrm{tr}_U(M) \le U$, then $\mathrm{tr}_U(M) = U$.
* `Papers.arxiv_2105_02355.traceSubmoduleCongr`,
  `Papers.arxiv_2105_02355.disjoint_traceSubmodule_of_isCompl`,
  `Papers.arxiv_2105_02355.traceSubmodule_isCompl`,
  `Papers.arxiv_2105_02355.traceSubmodule_prod_eq`,
  `Papers.arxiv_2105_02355.traceSubmoduleProdEquiv`, and
  `Papers.arxiv_2105_02355.traceSubmoduleIsComplEquivProd`: equivalence invariance and
  direct-sum additivity of the trace submodule for internal complements and Cartesian products.
* `Papers.arxiv_2105_02355.quotProdEquivProdQuot` and
  `Papers.arxiv_2105_02355.quotientIsComplEquivProd`: linear equivalence
  $M \⧸ (U_1 \oplus U_2) \simeq_\Lambda (M_1 \⧸ U_1) \times (M_2 \⧸ U_2)$ for complementary
  submodules $M_1, M_2 \le M$ and submodules $U_1 \le M_1$, $U_2 \le M_2$.

## Source correspondence

Formalizes the definition of $\mathrm{tr}_L(N)$ (lines 207–210) and the trace-submodule and
quotient-decomposition tools used in Proposition `\ref{slices}` and Corollary `\ref{additivity}` of
Jesús Efrén Pérez Terrazas, *A note on homological systems* (`arXiv:2105.02355v1`), under standard
Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

/-- The trace submodule `traceSubmodule L N` of a `Λ`-module `L` on a `Λ`-module `N`, defined as
the supremum of the ranges of all `Λ`-linear maps from `L` to `N`. -/
def traceSubmodule {Λ : Type*} [Ring Λ] (L N : Type*) [AddCommGroup L] [Module Λ L]
    [AddCommGroup N] [Module Λ N] : Submodule Λ N :=
  ⨆ f : L →ₗ[Λ] N, LinearMap.range f

/-- Unfolding identity for `traceSubmodule L N` as the supremum of ranges of `Λ`-linear maps
`L →ₗ[Λ] N`. -/
theorem traceSubmodule_def {Λ : Type*} [Ring Λ] (L N : Type*) [AddCommGroup L] [Module Λ L]
    [AddCommGroup N] [Module Λ N] :
    traceSubmodule (Λ := Λ) L N = ⨆ f : L →ₗ[Λ] N, LinearMap.range f :=
  rfl

/-- An element `x : N` lies in `traceSubmodule L N` if and only if `x` is a finite sum of
images `f i (y i)` of `Λ`-linear maps `f i : L →ₗ[Λ] N`. -/
theorem mem_traceSubmodule_iff {Λ : Type*} [Ring Λ] {L N : Type*} [AddCommGroup L] [Module Λ L]
    [AddCommGroup N] [Module Λ N] {x : N} :
    x ∈ traceSubmodule (Λ := Λ) L N ↔
      ∃ (n : ℕ) (f : Fin n → L →ₗ[Λ] N) (y : Fin n → L), ∑ i, f i (y i) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, f, y, hx⟩ ↦ ?_⟩
  · rw [traceSubmodule_def] at hx
    refine Submodule.iSup_induction (fun g : L →ₗ[Λ] N ↦ LinearMap.range g)
      (motive := fun z : N ↦
        ∃ (n : ℕ) (f : Fin n → L →ₗ[Λ] N) (y : Fin n → L), ∑ i, f i (y i) = z)
      hx (fun g _ hz ↦ ?_) ?_ (fun _ _ ha hb ↦ ?_)
    · obtain ⟨y, rfl⟩ := hz
      exact ⟨1, fun _ ↦ g, fun _ ↦ y, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · obtain ⟨n, f₁, y₁, rfl⟩ := ha
      obtain ⟨k, f₂, y₂, rfl⟩ := hb
      exact ⟨n + k, Fin.append f₁ f₂, Fin.append y₁ y₂, by simp [Fin.sum_univ_add]⟩
  · rw [← hx, traceSubmodule_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (f i) ⟨y i, rfl⟩

/-- The range of every `Λ`-linear map `f : L →ₗ[Λ] N` is contained in `traceSubmodule L N`. -/
theorem range_le_traceSubmodule {Λ : Type*} [Ring Λ] {L N : Type*} [AddCommGroup L] [Module Λ L]
    [AddCommGroup N] [Module Λ N] (f : L →ₗ[Λ] N) :
    LinearMap.range f ≤ traceSubmodule (Λ := Λ) L N := by
  rw [traceSubmodule_def]
  exact le_iSup (fun g : L →ₗ[Λ] N ↦ LinearMap.range g) f

/-- The trace submodule of a `Λ`-module `L` on itself is the whole module `⊤`. -/
@[simp]
theorem traceSubmodule_self {Λ : Type*} [Ring Λ] (L : Type*) [AddCommGroup L] [Module Λ L] :
    traceSubmodule (Λ := Λ) L L = ⊤ :=
  top_unique <| (LinearMap.range_id (R := Λ) (M := L)).symm.trans_le
    (range_le_traceSubmodule LinearMap.id)

/-- If `e : L ≃ₗ[Λ] N` is a `Λ`-linear equivalence, then `traceSubmodule L N = ⊤`. -/
theorem traceSubmodule_eq_top_of_linearEquiv {Λ : Type*} [Ring Λ] {L N : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] (e : L ≃ₗ[Λ] N) :
    traceSubmodule (Λ := Λ) L N = ⊤ :=
  top_unique <| (LinearMap.range_eq_top.mpr e.surjective).symm.trans_le
    (range_le_traceSubmodule (e : L →ₗ[Λ] N))

/-- For any `Λ`-linear map `g : N →ₗ[Λ] N'`, the image of `traceSubmodule L N` under `g` is
contained in `traceSubmodule L N'`. -/
theorem map_traceSubmodule_le {Λ : Type*} [Ring Λ] (L : Type*) {N N' : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    (g : N →ₗ[Λ] N') :
    (traceSubmodule (Λ := Λ) L N).map g ≤ traceSubmodule (Λ := Λ) L N' := by
  rw [traceSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun f ↦ ?_
  rw [← LinearMap.range_comp]
  exact range_le_traceSubmodule (g.comp f)

/-- `traceSubmodule L N ≤ K` if and only if every `Λ`-linear map `L →ₗ[Λ] N` has range
contained in `K`. -/
theorem traceSubmodule_le_iff {Λ : Type*} [Ring Λ] {L N : Type*} [AddCommGroup L] [Module Λ L]
    [AddCommGroup N] [Module Λ N] {K : Submodule Λ N} :
    traceSubmodule (Λ := Λ) L N ≤ K ↔ ∀ f : L →ₗ[Λ] N, LinearMap.range f ≤ K := by
  rw [traceSubmodule_def, iSup_le_iff]

/-- If `L →ₗ[Λ] N ⧸ U` is a subsingleton (so every `Λ`-linear map `L →ₗ[Λ] N ⧸ U` is zero),
then `traceSubmodule L N ≤ U`. -/
theorem traceSubmodule_le_of_subsingleton_hom {Λ : Type*} [Ring Λ] {L N : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] {U : Submodule Λ N}
    (h : Subsingleton (L →ₗ[Λ] N ⧸ U)) :
    traceSubmodule (Λ := Λ) L N ≤ U := by
  refine traceSubmodule_le_iff.mpr fun f ↦ ?_
  rintro _ ⟨y, rfl⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change (U.mkQ.comp f) y = 0
  rw [@Subsingleton.elim _ h (U.mkQ.comp f) 0]
  rfl

/-- If `L →ₗ[Λ] N ⧸ U` is a subsingleton, then every `Λ`-linear map `L →ₗ[Λ] N` factors
through `U`, so `traceSubmodule L N = (traceSubmodule L U).map U.subtype`. -/
theorem traceSubmodule_eq_of_subsingleton_hom {Λ : Type*} [Ring Λ] {L N : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] {U : Submodule Λ N}
    (h : Subsingleton (L →ₗ[Λ] N ⧸ U)) :
    traceSubmodule (Λ := Λ) L N = (traceSubmodule (Λ := Λ) L U).map U.subtype := by
  refine le_antisymm ?_ (map_traceSubmodule_le L U.subtype)
  refine traceSubmodule_le_iff.mpr fun f ↦ ?_
  have hf : ∀ y : L, f y ∈ U := fun y ↦
    traceSubmodule_le_of_subsingleton_hom h (range_le_traceSubmodule f ⟨y, rfl⟩)
  let f' : L →ₗ[Λ] U := f.codRestrict U hf
  have hcomp : U.subtype.comp f' = f := LinearMap.ext fun _ ↦ rfl
  rw [← hcomp, LinearMap.range_comp]
  exact Submodule.map_mono (range_le_traceSubmodule f')

/-- If `L →ₗ[Λ] N` is a subsingleton, then `traceSubmodule L N = ⊥`. -/
theorem traceSubmodule_eq_bot_of_subsingleton_hom {Λ : Type*} [Ring Λ] {L N : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N]
    (h : Subsingleton (L →ₗ[Λ] N)) :
    traceSubmodule (Λ := Λ) L N = ⊥ := by
  rw [eq_bot_iff]
  refine traceSubmodule_le_iff.mpr fun f ↦ ?_
  rw [@Subsingleton.elim _ h f 0, LinearMap.range_zero]

/-- If a submodule `U : Submodule Λ M` satisfies `traceSubmodule U M ≤ U`, then
`traceSubmodule U M = U`. -/
theorem traceSubmodule_eq_of_height_split {Λ : Type*} [Ring Λ] {M : Type*} [AddCommGroup M]
    [Module Λ M] {U : Submodule Λ M} (h : traceSubmodule (Λ := Λ) U M ≤ U) :
    traceSubmodule (Λ := Λ) U M = U :=
  le_antisymm h <| (Submodule.range_subtype U).symm.trans_le (range_le_traceSubmodule U.subtype)

/-- A `Λ`-linear equivalence `e : N ≃ₗ[Λ] N'` induces a `Λ`-linear equivalence between
`traceSubmodule L N` and `traceSubmodule L N'`. -/
def traceSubmoduleCongr {Λ : Type*} [Ring Λ] (L : Type*) {N N' : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    (e : N ≃ₗ[Λ] N') :
    traceSubmodule (Λ := Λ) L N ≃ₗ[Λ] traceSubmodule (Λ := Λ) L N' where
  toFun x := ⟨e x, map_traceSubmodule_le L (e : N →ₗ[Λ] N') ⟨x, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y, map_traceSubmodule_le L (e.symm : N' →ₗ[Λ] N) ⟨y, y.2, rfl⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' c x := Subtype.ext (e.map_smul c x)

@[simp]
theorem traceSubmoduleCongr_apply {Λ : Type*} [Ring Λ] (L : Type*) {N N' : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    (e : N ≃ₗ[Λ] N') (x : traceSubmodule (Λ := Λ) L N) :
    ((traceSubmoduleCongr L e x : traceSubmodule (Λ := Λ) L N') : N') = e (x : N) :=
  rfl

@[simp]
theorem traceSubmoduleCongr_symm_apply {Λ : Type*} [Ring Λ] (L : Type*) {N N' : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    (e : N ≃ₗ[Λ] N') (y : traceSubmodule (Λ := Λ) L N') :
    (((traceSubmoduleCongr L e).symm y : traceSubmodule (Λ := Λ) L N) : N) = e.symm (y : N') :=
  rfl

/-- For complementary submodules `M₁, M₂ : Submodule Λ M`, the embedded trace submodules
`(traceSubmodule L M₁).map M₁.subtype` and `(traceSubmodule L M₂).map M₂.subtype` are disjoint
in `M`. -/
theorem disjoint_traceSubmodule_of_isCompl {Λ : Type*} [Ring Λ] (L : Type*) {M : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂) :
    Disjoint ((traceSubmodule (Λ := Λ) L M₁).map M₁.subtype)
      ((traceSubmodule (Λ := Λ) L M₂).map M₂.subtype) :=
  h.disjoint.mono (Submodule.map_subtype_le M₁ _) (Submodule.map_subtype_le M₂ _)

private theorem traceSubmodule_eq_sup_of_isCompl {Λ : Type*} [Ring Λ] (L : Type*) {M : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂) :
    traceSubmodule (Λ := Λ) L M =
      (traceSubmodule (Λ := Λ) L M₁).map M₁.subtype ⊔
        (traceSubmodule (Λ := Λ) L M₂).map M₂.subtype := by
  refine le_antisymm ?_
    (sup_le (map_traceSubmodule_le L M₁.subtype) (map_traceSubmodule_le L M₂.subtype))
  refine traceSubmodule_le_iff.mpr fun f ↦ ?_
  rintro _ ⟨y, rfl⟩
  have h1 : M₁.projection M₂ h (f y) ∈ (traceSubmodule (Λ := Λ) L M₁).map M₁.subtype := by
    refine ⟨(M₁.projectionOnto M₂ h).comp f y, ?_, rfl⟩
    exact range_le_traceSubmodule ((M₁.projectionOnto M₂ h).comp f) ⟨y, rfl⟩
  have h2 : M₂.projection M₁ h.symm (f y) ∈ (traceSubmodule (Λ := Λ) L M₂).map M₂.subtype := by
    refine ⟨(M₂.projectionOnto M₁ h.symm).comp f y, ?_, rfl⟩
    exact range_le_traceSubmodule ((M₂.projectionOnto M₁ h.symm).comp f) ⟨y, rfl⟩
  rw [← Submodule.projection_add_projection_eq_self h (f y)]
  exact Submodule.add_mem_sup h1 h2

/-- For complementary submodules `M₁, M₂ : Submodule Λ M`, `traceSubmodule L M` decomposes as the
internal direct sum of `(traceSubmodule L M₁).map M₁.subtype` and
`(traceSubmodule L M₂).map M₂.subtype`: their pullbacks to `traceSubmodule L M` are complementary
(`IsCompl`), and their supremum in `M` equals `traceSubmodule L M`. -/
theorem traceSubmodule_isCompl {Λ : Type*} [Ring Λ] (L : Type*) {M : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂) :
    IsCompl
      (((traceSubmodule (Λ := Λ) L M₁).map M₁.subtype).comap
        (traceSubmodule (Λ := Λ) L M).subtype)
      (((traceSubmodule (Λ := Λ) L M₂).map M₂.subtype).comap
        (traceSubmodule (Λ := Λ) L M).subtype) ∧
    traceSubmodule (Λ := Λ) L M =
      (traceSubmodule (Λ := Λ) L M₁).map M₁.subtype ⊔
        (traceSubmodule (Λ := Λ) L M₂).map M₂.subtype := by
  have hsup := traceSubmodule_eq_sup_of_isCompl L h
  have hdisj := disjoint_traceSubmodule_of_isCompl L h
  refine ⟨⟨?_, ?_⟩, hsup⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨x, _⟩ hx₁ hx₂
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hx₁ hx₂)
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hxT⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ hxT)
    exact Submodule.mem_sup.mpr
      ⟨⟨a, map_traceSubmodule_le L M₁.subtype ha⟩, ha,
       ⟨b, map_traceSubmodule_le L M₂.subtype hb⟩, hb, Subtype.ext hab⟩

/-- The trace submodule of `L` on a product `M₁ × M₂` equals the product submodule
`(traceSubmodule L M₁).prod (traceSubmodule L M₂)`. -/
theorem traceSubmodule_prod_eq {Λ : Type*} [Ring Λ] (L M₁ M₂ : Type*)
    [AddCommGroup L] [Module Λ L] [AddCommGroup M₁] [Module Λ M₁]
    [AddCommGroup M₂] [Module Λ M₂] :
    traceSubmodule (Λ := Λ) L (M₁ × M₂) =
      (traceSubmodule (Λ := Λ) L M₁).prod (traceSubmodule (Λ := Λ) L M₂) := by
  refine le_antisymm ?_ ?_
  · refine traceSubmodule_le_iff.mpr fun f ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_prod.mpr
      ⟨range_le_traceSubmodule ((LinearMap.fst Λ M₁ M₂).comp f) ⟨y, rfl⟩,
       range_le_traceSubmodule ((LinearMap.snd Λ M₁ M₂).comp f) ⟨y, rfl⟩⟩
  · rw [Submodule.prod_le_iff]
    exact ⟨map_traceSubmodule_le L (LinearMap.inl Λ M₁ M₂),
      map_traceSubmodule_le L (LinearMap.inr Λ M₁ M₂)⟩

/-- The trace submodule of `L` on a product `M₁ × M₂` is linearly equivalent to the product
`traceSubmodule L M₁ × traceSubmodule L M₂`. -/
def traceSubmoduleProdEquiv {Λ : Type*} [Ring Λ] (L M₁ M₂ : Type*)
    [AddCommGroup L] [Module Λ L] [AddCommGroup M₁] [Module Λ M₁]
    [AddCommGroup M₂] [Module Λ M₂] :
    traceSubmodule (Λ := Λ) L (M₁ × M₂) ≃ₗ[Λ]
      traceSubmodule (Λ := Λ) L M₁ × traceSubmodule (Λ := Λ) L M₂ :=
  (LinearEquiv.ofEq _ _ (traceSubmodule_prod_eq L M₁ M₂)).trans
    (Submodule.prodEquiv (traceSubmodule (Λ := Λ) L M₁) (traceSubmodule (Λ := Λ) L M₂))

@[simp]
theorem traceSubmoduleProdEquiv_apply {Λ : Type*} [Ring Λ] (L M₁ M₂ : Type*)
    [AddCommGroup L] [Module Λ L] [AddCommGroup M₁] [Module Λ M₁]
    [AddCommGroup M₂] [Module Λ M₂]
    (x : traceSubmodule (Λ := Λ) L (M₁ × M₂)) :
    ((traceSubmoduleProdEquiv L M₁ M₂ x).1 : M₁) = (x : M₁ × M₂).1 ∧
      ((traceSubmoduleProdEquiv L M₁ M₂ x).2 : M₂) = (x : M₁ × M₂).2 :=
  ⟨rfl, rfl⟩

@[simp]
theorem traceSubmoduleProdEquiv_symm_apply {Λ : Type*} [Ring Λ] (L M₁ M₂ : Type*)
    [AddCommGroup L] [Module Λ L] [AddCommGroup M₁] [Module Λ M₁]
    [AddCommGroup M₂] [Module Λ M₂]
    (y : traceSubmodule (Λ := Λ) L M₁ × traceSubmodule (Λ := Λ) L M₂) :
    ((traceSubmoduleProdEquiv L M₁ M₂).symm y : M₁ × M₂) = ((y.1 : M₁), (y.2 : M₂)) :=
  rfl

/-- For complementary submodules `M₁, M₂ : Submodule Λ M`, `traceSubmodule L M` is linearly
equivalent to `traceSubmodule L M₁ × traceSubmodule L M₂`. -/
noncomputable def traceSubmoduleIsComplEquivProd {Λ : Type*} [Ring Λ] (L : Type*) {M : Type*}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂) :
    traceSubmodule (Λ := Λ) L M ≃ₗ[Λ]
      traceSubmodule (Λ := Λ) L M₁ × traceSubmodule (Λ := Λ) L M₂ :=
  (traceSubmoduleCongr L (Submodule.prodEquivOfIsCompl M₁ M₂ h).symm).trans
    (traceSubmoduleProdEquiv L M₁ M₂)

/-- The quotient of a product `M₁ × M₂` by a product submodule `U₁.prod U₂` is linearly
equivalent to `(M₁ ⧸ U₁) × (M₂ ⧸ U₂)`. -/
noncomputable def quotProdEquivProdQuot {Λ : Type*} [Ring Λ] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
    (U₁ : Submodule Λ M₁) (U₂ : Submodule Λ M₂) :
    ((M₁ × M₂) ⧸ U₁.prod U₂) ≃ₗ[Λ] (M₁ ⧸ U₁) × (M₂ ⧸ U₂) :=
  let φ : M₁ × M₂ →ₗ[Λ] (M₁ ⧸ U₁) × (M₂ ⧸ U₂) := U₁.mkQ.prodMap U₂.mkQ
  have hker : U₁.prod U₂ = LinearMap.ker φ := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, LinearMap.range_prodMap, Submodule.range_mkQ,
      Submodule.range_mkQ, Submodule.prod_top]
  (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)

/-- For complementary submodules `M₁, M₂ : Submodule Λ M` and submodules `U₁ : Submodule Λ M₁` and
`U₂ : Submodule Λ M₂`, the quotient `M ⧸ (U₁.map M₁.subtype ⊔ U₂.map M₂.subtype)` is linearly
equivalent to `(M₁ ⧸ U₁) × (M₂ ⧸ U₂)`. -/
noncomputable def quotientIsComplEquivProd {Λ : Type*} [Ring Λ] {M : Type*} [AddCommGroup M]
    [Module Λ M] {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂)
    (U₁ : Submodule Λ M₁) (U₂ : Submodule Λ M₂) :
    (M ⧸ (U₁.map M₁.subtype ⊔ U₂.map M₂.subtype)) ≃ₗ[Λ] (M₁ ⧸ U₁) × (M₂ ⧸ U₂) :=
  let e := Submodule.prodEquivOfIsCompl M₁ M₂ h
  let hmap : (U₁.prod U₂).map (e : M₁ × M₂ →ₗ[Λ] M) =
      U₁.map M₁.subtype ⊔ U₂.map M₂.subtype :=
    (Submodule.coe_prodEquivOfIsCompl M₁ M₂ h).symm ▸
      LinearMap.coprod_map_prod M₁.subtype M₂.subtype U₁ U₂
  (Submodule.Quotient.equiv (U₁.prod U₂) _ e hmap).symm.trans (quotProdEquivProdQuot U₁ U₂)

@[simp]
theorem quotientIsComplEquivProd_apply_mk {Λ : Type*} [Ring Λ] {M : Type*} [AddCommGroup M]
    [Module Λ M] {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂)
    (U₁ : Submodule Λ M₁) (U₂ : Submodule Λ M₂) (x : M) :
    quotientIsComplEquivProd h U₁ U₂ (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (M₁.projectionOnto M₂ h x),
       Submodule.Quotient.mk (M₂.projectionOnto M₁ h.symm x)) := by
  simp [quotientIsComplEquivProd, quotProdEquivProdQuot]

@[simp]
theorem quotientIsComplEquivProd_symm_apply_mk {Λ : Type*} [Ring Λ] {M : Type*}
    [AddCommGroup M] [Module Λ M] {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂)
    (U₁ : Submodule Λ M₁) (U₂ : Submodule Λ M₂) (x₁ : M₁) (x₂ : M₂) :
    (quotientIsComplEquivProd h U₁ U₂).symm
        (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) =
      Submodule.Quotient.mk ((x₁ : M) + (x₂ : M)) := by
  rw [LinearEquiv.symm_apply_eq, ← Submodule.coe_prodEquivOfIsCompl' M₁ M₂ h (x₁, x₂)]
  simp [quotientIsComplEquivProd, quotProdEquivProdQuot]

end Papers.arxiv_2105_02355
