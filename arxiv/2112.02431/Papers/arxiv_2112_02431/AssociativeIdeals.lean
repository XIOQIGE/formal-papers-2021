module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Waldemar Hołubowski,
   Bogdana Oliynyk, "Ideals of general linear Lie algebras of infinite-dimensional vector
   spaces", arXiv:2112.02431v1, https://arxiv.org/abs/2112.02431v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Basic

import PaperLib.RingTheory.SimpleRing.Herstein
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Associative Ideals, Jacobson's Classification, Perfection, and Lie-Ideal Lemmas

This module develops the associative-ideal and Lie-ideal foundations for the classification of
ideals of the general linear Lie algebra $\mathfrak{gl}(V) = \mathrm{End}_{\mathbb{F}}(V)^{(-)}$
of an infinite-dimensional vector space $V$:

- **Two-sided ideals as Lie ideals**: `TwoSidedIdeal.toLieIdeal` embeds the lattice of two-sided
  ideals of an associative unital $R$-algebra into `LieIdeal R A` with full order-reflection API.
- **Rank-bounded ideals $I_\alpha$ and Jacobson's classification**: over any division ring $D$ and
  left $D$-vector space $V$, `Module.End.rankLtIdeal D V α hα` defines the two-sided ideal
  $I_\alpha = \{f \in \mathrm{End}_D(V) \mid \dim_D \mathrm{im}(f) < \alpha\}$ for every infinite
  cardinal $\alpha \ge \aleph_0$, matching `Module.End.finiteRankIdeal` at $\alpha = \aleph_0$ and
  strictly increasing for $\aleph_0 \le \alpha \le \dim_D V$. Every two-sided ideal of
  $\mathrm{End}_D(V)$ is closed under rank comparison
  (`Module.End.mem_twoSidedIdeal_of_rank_range_le`), contains `finiteRankIdeal D V` when nonzero,
  and over an infinite-dimensional space equals $\bot$, $I_\alpha$
  ($\aleph_0 \le \alpha \le \dim_D V$), or $\top$
  (`Module.End.twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top`).
- **Lie ideals $I_\alpha$, scalar center $\mathbb{F} \cdot \mathrm{Id}_V$, and perfection of
  $\mathfrak{gl}(V)$**: `Module.End.rankLtLieIdeal`, `Module.End.scalarLieIdeal` (identified with
  `Subring.center (Module.End F V)` and disjoint from $I_\alpha$ for $\alpha \le \dim_F V$), the
  two-commutator decomposition `Module.End.exists_eq_lie_add_lie_of_not_finite`, and perfection
  `Module.End.lie_top_top_eq_top` ($[\mathfrak{gl}(V), \mathfrak{gl}(V)] = \mathfrak{gl}(V)$).
- **Alahmadi–Alsulami and Herstein lemmas**: characteristic-free ideal containment
  `LieIdeal.bracket_twoSidedIdealSpan_bracket_le` ($[\mathrm{id}_A([U, U]), A] \le U$) and
  centrality of abelian Lie ideals in prime algebras over fields of characteristic $\neq 2$
  (`LieIdeal.le_center_of_bracket_eq_bot`, `LieIdeal.le_subalgebraCenter_of_bracket_eq_bot`).

## Main declarations

* `TwoSidedIdeal.toLieIdeal`, `TwoSidedIdeal.toLieIdeal_def`, `TwoSidedIdeal.mem_toLieIdeal_iff`,
  `TwoSidedIdeal.toLieIdeal_injective`, `TwoSidedIdeal.toLieIdeal_inj`,
  `TwoSidedIdeal.toLieIdeal_le_iff`, `TwoSidedIdeal.toLieIdeal_bot`,
  `TwoSidedIdeal.toLieIdeal_top`, `TwoSidedIdeal.toLieIdeal_mono`.
* `Module.End.rankLtIdeal`, `Module.End.rankLtIdeal_def`, `Module.End.mem_rankLtIdeal_iff`,
  `Module.End.rankLtIdeal_aleph0_eq_finiteRankIdeal`, `Module.End.rankLtIdeal_mono`,
  `Module.End.rankLtIdeal_ne_bot`, `Module.End.rankLtIdeal_ne_top`,
  `Module.End.exists_proj_range_eq`, `Module.End.exists_proj_rank_eq`,
  `Module.End.rankLtIdeal_strictMono`, `Module.End.rankLtIdeal_eq_iff`.
* `Module.End.mem_twoSidedIdeal_of_rank_range_le`, `Module.End.finiteRankIdeal_le_of_ne_bot`,
  `Module.End.twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top`.
* `Module.End.rankLtLieIdeal`, `Module.End.rankLtLieIdeal_def`,
  `Module.End.mem_rankLtLieIdeal_iff`, `Module.End.rankLtLieIdeal_mono`,
  `Module.End.rankLtLieIdeal_strictMono`, `Module.End.scalarLieIdeal`,
  `Module.End.scalarLieIdeal_def`, `Module.End.mem_scalarLieIdeal_iff`,
  `Module.End.scalarLieIdeal_eq_center`, `Module.End.disjoint_scalarLieIdeal_rankLtLieIdeal`.
* `Module.End.exists_eq_lie_add_lie_of_not_finite`, `Module.End.lie_top_top_eq_top`.
* `LieIdeal.bracket_twoSidedIdealSpan_bracket_le`, `LieIdeal.le_center_of_bracket_eq_bot`,
  `LieIdeal.le_subalgebraCenter_of_bracket_eq_bot`.

## Source correspondence

* `main.tex`:
  * Introduction (line 84, rank-bounded ideals $I_\alpha$) — `Module.End.rankLtIdeal`,
    `Module.End.rankLtIdeal_aleph0_eq_finiteRankIdeal`, `Module.End.rankLtLieIdeal`,
    `Module.End.scalarLieIdeal`, `Module.End.scalarLieIdeal_eq_center`.
  * Introduction (line 88, Jacobson's Theorem) — `Module.End.mem_twoSidedIdeal_of_rank_range_le`,
    `Module.End.finiteRankIdeal_le_of_ne_bot`,
    `Module.End.twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top`.
  * Introduction (line 115, perfection of $\mathfrak{gl}(V)$) —
    `Module.End.exists_eq_lie_add_lie_of_not_finite`, `Module.End.lie_top_top_eq_top`.
  * Section 1, Lemma 1 (lines 128–131, Alahmadi–Alsulami) —
    `LieIdeal.bracket_twoSidedIdealSpan_bracket_le` (proved over an arbitrary commutative ring
    without assuming characteristic $\neq 2$).
  * Section 1, Lemma 2 (lines 136–138, Herstein) —
    `LieIdeal.le_center_of_bracket_eq_bot`, `LieIdeal.le_subalgebraCenter_of_bracket_eq_bot`.
-/

public section

universe u v

namespace Papers.arxiv_2112_02431

/-! ### 1. Two-sided ideals of associative algebras as Lie ideals -/

namespace TwoSidedIdeal

section ToLieIdeal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable (R) in
/-- Every two-sided ideal `I` of an associative unital `R`-algebra `A` is a Lie ideal of `A`
equipped with its commutator bracket `⁅a, b⁆ = a * b - b * a`. -/
def toLieIdeal (I : TwoSidedIdeal A) : LieIdeal R A where
  carrier := (I : Set A)
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' c {x} hx := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left (algebraMap R A c) x hx
  lie_mem {a x} hx := by
    change a * x - x * a ∈ I
    exact I.sub_mem (I.mul_mem_left a x hx) (I.mul_mem_right x a hx)

variable (R) in
/-- Definitional carrier equality for `TwoSidedIdeal.toLieIdeal`. -/
theorem toLieIdeal_def (I : TwoSidedIdeal A) :
    (toLieIdeal R I : Set A) = (I : Set A) := by
  rfl

/-- Membership in `TwoSidedIdeal.toLieIdeal R I` coincides with membership in `I`. -/
@[simp, grind =]
theorem mem_toLieIdeal_iff {I : TwoSidedIdeal A} {x : A} :
    x ∈ toLieIdeal R I ↔ x ∈ I := by
  rfl

variable (R) in
/-- The map `TwoSidedIdeal.toLieIdeal R` from two-sided ideals to Lie ideals is injective. -/
theorem toLieIdeal_injective :
    Function.Injective (toLieIdeal R (A := A)) := fun I J h ↦ by
  ext x
  have hx := SetLike.ext_iff.mp h x
  simpa only [mem_toLieIdeal_iff] using hx

/-- Two two-sided ideals induce the same Lie ideal if and only if they are equal. -/
@[simp]
theorem toLieIdeal_inj {I J : TwoSidedIdeal A} :
    toLieIdeal R I = toLieIdeal R J ↔ I = J :=
  (toLieIdeal_injective R).eq_iff

/-- Inclusion of induced Lie ideals is equivalent to inclusion of two-sided ideals. -/
@[simp]
theorem toLieIdeal_le_iff {I J : TwoSidedIdeal A} :
    toLieIdeal R I ≤ toLieIdeal R J ↔ I ≤ J := by
  rfl

/-- The zero two-sided ideal induces the zero Lie ideal. -/
@[simp]
theorem toLieIdeal_bot : toLieIdeal R (⊥ : TwoSidedIdeal A) = ⊥ := by
  ext x
  simp [TwoSidedIdeal.mem_bot]

/-- The improper two-sided ideal induces the improper Lie ideal. -/
@[simp]
theorem toLieIdeal_top : toLieIdeal R (⊤ : TwoSidedIdeal A) = ⊤ := by
  ext x
  simp [TwoSidedIdeal.mem_top]

/-- `TwoSidedIdeal.toLieIdeal` is monotone with respect to inclusion. -/
theorem toLieIdeal_mono {I J : TwoSidedIdeal A} (h : I ≤ J) :
    toLieIdeal R I ≤ toLieIdeal R J :=
  toLieIdeal_le_iff.mpr h

end ToLieIdeal

end TwoSidedIdeal

/-! ### 2. Rank-bounded ideals $I_\alpha$ and projections -/

namespace Module.End

section RankLtIdeal

variable {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module D V]

variable (D V) in
/-- For an infinite cardinal `α ≥ ℵ₀`, the **rank-bounded ideal**
$I_\alpha = \{f \in \mathrm{End}_D(V) \mid \dim_D \mathrm{im}(f) < \alpha\}$,
bundled as a two-sided ideal of `Module.End D V`. -/
noncomputable def rankLtIdeal (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α) :
    TwoSidedIdeal (Module.End D V) :=
  TwoSidedIdeal.mk' {f : Module.End D V | Module.rank D (LinearMap.range f) < α}
    (by
      change Module.rank D (LinearMap.range (0 : Module.End D V)) < α
      rw [LinearMap.range_zero, rank_bot]
      exact Cardinal.aleph0_pos.trans_le hα)
    (fun {f g} hf hg ↦ by
      have hle : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g :=
        LinearMap.range_add_le f g
      exact ((Submodule.rank_mono hle).trans
        (Submodule.rank_add_le_rank_add_rank _ _)).trans_lt (Cardinal.add_lt_of_lt hα hf hg))
    (fun {f} hf ↦ by
      change Module.rank D (LinearMap.range (-f)) < α
      rwa [LinearMap.range_neg])
    (fun {h f} hf ↦ by
      change Module.rank D (LinearMap.range (h.comp f)) < α
      have hr : LinearMap.range (h.comp f) = LinearMap.range (h.comp (LinearMap.range f).subtype) :=
        by
        ext x
        simp [LinearMap.mem_range]
      rw [hr]
      exact (rank_range_le (h.comp (LinearMap.range f).subtype)).trans_lt hf)
    (fun {f h} hf ↦ by
      change Module.rank D (LinearMap.range (f.comp h)) < α
      exact (Submodule.rank_mono (LinearMap.range_comp_le_range h f)).trans_lt hf)

variable (D V) in
/-- Definitional carrier equality for `Module.End.rankLtIdeal`. -/
theorem rankLtIdeal_def (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α) :
    (rankLtIdeal D V α hα : Set (Module.End D V)) =
      {f : Module.End D V | Module.rank D (LinearMap.range f) < α} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for `Module.End.rankLtIdeal`: `f ∈ rankLtIdeal D V α hα` if and only if
`Module.rank D (LinearMap.range f) < α`. -/
@[simp, grind =]
theorem mem_rankLtIdeal_iff {α : Cardinal.{v}} {hα : Cardinal.aleph0 ≤ α} {f : Module.End D V} :
    f ∈ rankLtIdeal D V α hα ↔ Module.rank D (LinearMap.range f) < α :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

variable (D V) in
/-- At `α = ℵ₀`, `Module.End.rankLtIdeal` coincides with `Module.End.finiteRankIdeal`. -/
theorem rankLtIdeal_aleph0_eq_finiteRankIdeal :
    rankLtIdeal D V Cardinal.aleph0 le_rfl = Module.End.finiteRankIdeal D V := by
  ext f
  simp only [mem_rankLtIdeal_iff, Module.End.mem_finiteRankIdeal_iff, Module.rank_lt_aleph0_iff]

/-- Monotonicity of `Module.End.rankLtIdeal` in the cardinal bound `α`. -/
theorem rankLtIdeal_mono {α β : Cardinal.{v}} {hα : Cardinal.aleph0 ≤ α} {hβ : Cardinal.aleph0 ≤ β}
    (h : α ≤ β) :
    rankLtIdeal D V α hα ≤ rankLtIdeal D V β hβ := fun _ hf ↦
  mem_rankLtIdeal_iff.mpr ((mem_rankLtIdeal_iff.mp hf).trans_le h)

variable (D V) in
/-- Whenever `V` is nontrivial, `Module.End.rankLtIdeal D V α hα` is nonzero (`≠ ⊥`). -/
theorem rankLtIdeal_ne_bot [Nontrivial V] {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) :
    rankLtIdeal D V α hα ≠ ⊥ := by
  intro hbot
  have hle : Module.End.finiteRankIdeal D V ≤ rankLtIdeal D V α hα := by
    rw [← rankLtIdeal_aleph0_eq_finiteRankIdeal D V]
    exact rankLtIdeal_mono hα
  exact Module.End.finiteRankIdeal_ne_bot D V (le_bot_iff.mp (hle.trans hbot.le))

/-- Whenever `α ≤ Module.rank D V`, `Module.End.rankLtIdeal D V α hα` is proper (`≠ ⊤`). -/
theorem rankLtIdeal_ne_top {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank D V) :
    rankLtIdeal D V α hα ≠ ⊤ := by
  intro htop
  have h1 : (1 : Module.End D V) ∈ rankLtIdeal D V α hα :=
    htop ▸ TwoSidedIdeal.mem_top _
  rw [mem_rankLtIdeal_iff, Module.End.one_eq_id, LinearMap.range_id, rank_top] at h1
  exact hαV.not_gt h1

/-- Every subspace `W` of a vector space `V` over a division ring `D` is the range of an
idempotent endomorphism `p` fixing `W` pointwise. -/
theorem exists_proj_range_eq (W : Submodule D V) :
    ∃ p : Module.End D V, p * p = p ∧ LinearMap.range p = W ∧ ∀ w ∈ W, p w = w := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  exact ⟨W.projection W' hcompl, Submodule.isIdempotentElem_projection hcompl,
    Submodule.range_projection hcompl, fun _ hw ↦ Submodule.projection_apply_of_mem_left hcompl hw⟩

/-- For every cardinal `κ ≤ Module.rank D V`, there exists an idempotent endomorphism `p` of `V`
whose range has rank exactly `κ`. -/
theorem exists_proj_rank_eq {κ : Cardinal.{v}} (hκ : κ ≤ Module.rank D V) :
    ∃ p : Module.End D V, p * p = p ∧ Module.rank D (LinearMap.range p) = κ := by
  obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp hκ
  obtain ⟨p, hp_idem, hp_range, _⟩ := exists_proj_range_eq (Submodule.span D s)
  exact ⟨p, hp_idem, by rw [hp_range, rank_span_set hs_indep, hs_card]⟩

/-- Strict monotonicity of `Module.End.rankLtIdeal` on cardinals `ℵ₀ ≤ α < β ≤ Module.rank D V`. -/
theorem rankLtIdeal_strictMono {α β : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαβ : α < β)
    (hβV : β ≤ Module.rank D V) :
    rankLtIdeal D V α hα < rankLtIdeal D V β (hα.trans hαβ.le) := by
  refine lt_of_le_of_ne (rankLtIdeal_mono hαβ.le) fun heq ↦ ?_
  obtain ⟨p, _, hp_rank⟩ := exists_proj_rank_eq (D := D) (V := V) (hαβ.le.trans hβV)
  have hpβ : p ∈ rankLtIdeal D V β (hα.trans hαβ.le) := by
    rw [mem_rankLtIdeal_iff, hp_rank]
    exact hαβ
  have hpα : p ∈ rankLtIdeal D V α hα := heq ▸ hpβ
  rw [mem_rankLtIdeal_iff, hp_rank] at hpα
  exact hpα.false

/-- On cardinals `ℵ₀ ≤ α, β ≤ Module.rank D V`, `rankLtIdeal D V α hα = rankLtIdeal D V β hβ`
if and only if `α = β`. -/
theorem rankLtIdeal_eq_iff {α β : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank D V) (hβ : Cardinal.aleph0 ≤ β) (hβV : β ≤ Module.rank D V) :
    rankLtIdeal D V α hα = rankLtIdeal D V β hβ ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact ((rankLtIdeal_strictMono hα hlt hβV).ne h).elim
  · rfl
  · exact ((rankLtIdeal_strictMono hβ hgt hαV).ne h.symm).elim

end RankLtIdeal

/-! ### 3. Jacobson's classification of two-sided ideals of `Module.End D V` -/

section JacobsonTheorem

variable {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- Every two-sided ideal of `Module.End D V` is downward-closed under image rank: if `f ∈ I` and
`Module.rank D (LinearMap.range g) ≤ Module.rank D (LinearMap.range f)`, then `g ∈ I`. -/
theorem mem_twoSidedIdeal_of_rank_range_le {I : TwoSidedIdeal (Module.End D V)}
    {f g : Module.End D V} (hf : f ∈ I)
    (hle : Module.rank D (LinearMap.range g) ≤ Module.rank D (LinearMap.range f)) :
    g ∈ I := by
  classical
  let bg := Module.Free.chooseBasis D (LinearMap.range g)
  let bf := Module.Free.chooseBasis D (LinearMap.range f)
  have hmk : Cardinal.mk (Module.Free.ChooseBasisIndex D (LinearMap.range g)) ≤
      Cardinal.mk (Module.Free.ChooseBasisIndex D (LinearMap.range f)) := by
    rwa [bg.mk_eq_rank'', bf.mk_eq_rank'']
  obtain ⟨⟨e, he_inj⟩⟩ := (Cardinal.le_def _ _).mp hmk
  have hpre : ∀ i, ∃ u : V, f u = (bf (e i) : V) := fun i ↦
    LinearMap.mem_range.mp (bf (e i)).2
  choose u hu using hpre
  let φ : LinearMap.range g →ₗ[D] V := bg.constr ℕ u
  let h₂ : Module.End D V := φ.comp g.rangeRestrict
  let w : Module.Free.ChooseBasisIndex D (LinearMap.range f) → V := fun j ↦
    if h : ∃ i, e i = j then (bg h.choose : V) else 0
  have hw : ∀ i, w (e i) = (bg i : V) := fun i ↦ by
    dsimp only [w]
    split_ifs with hex
    · rw [he_inj hex.choose_spec]
    · exact (hex ⟨i, rfl⟩).elim
  let ψ : LinearMap.range f →ₗ[D] V := bf.constr ℕ w
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let h₁ : Module.End D V := ψ.comp ((LinearMap.range f).projectionOnto K hK)
  have hh₁_range : ∀ y : LinearMap.range f, h₁ (y : V) = ψ y := fun y ↦ by
    simp [h₁]
  have hcomp : h₁.comp (f.comp φ) = (LinearMap.range g).subtype := by
    apply bg.ext
    intro i
    change h₁ (f (φ (bg i))) = (bg i : V)
    rw [show φ (bg i) = u i by simp [φ], hu i, hh₁_range (bf (e i))]
    simp [ψ, hw i]
  have hfac : h₁ * f * h₂ = g := by
    ext v
    change (h₁.comp (f.comp φ)) (g.rangeRestrict v) = g v
    rw [hcomp]
    rfl
  rw [← hfac]
  exact I.mul_mem_right (h₁ * f) h₂ (I.mul_mem_left h₁ f hf)

/-- Every nonzero two-sided ideal of `Module.End D V` contains `Module.End.finiteRankIdeal D V`. -/
theorem finiteRankIdeal_le_of_ne_bot {I : TwoSidedIdeal (Module.End D V)} (hI : I ≠ ⊥) :
    Module.End.finiteRankIdeal D V ≤ I := by
  have ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra! h
    exact hI (le_bot_iff.mp fun x hx ↦ (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  have ⟨v₀, hv₀⟩ : ∃ v₀ : V, f v₀ ≠ 0 := by
    by_contra! h
    exact hf0 (LinearMap.ext h)
  have hrank_f : (1 : Cardinal.{v}) ≤ Module.rank D (LinearMap.range f) := by
    have : Nontrivial (LinearMap.range f) :=
      ⟨⟨⟨f v₀, ⟨v₀, rfl⟩⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
    exact Cardinal.one_le_iff_pos.mpr (rank_pos (R := D) (M := LinearMap.range f))
  intro g hg
  have : Module.Finite D (LinearMap.range g) := Module.End.mem_finiteRankIdeal_iff.mp hg
  let b := Module.finBasis D (LinearMap.range g)
  let p : Fin (Module.finrank D (LinearMap.range g)) → Module.End D V := fun k ↦
    (LinearMap.toSpanSingleton D V (b k : V)).comp ((b.coord k).comp g.rangeRestrict)
  have hsum : ∑ k, p k = g := by
    ext v
    rw [LinearMap.sum_apply]
    change ∑ k, (b.repr (g.rangeRestrict v) k) • (b k : V) = g v
    have hrepr := congrArg Subtype.val (b.sum_repr (g.rangeRestrict v))
    simpa only [Submodule.coe_sum, SetLike.val_smul, LinearMap.codRestrict_apply] using hrepr
  rw [← hsum]
  refine sum_mem fun k _ ↦ mem_twoSidedIdeal_of_rank_range_le hfI ?_
  have hle : LinearMap.range (p k) ≤ D ∙ (b k : V) :=
    (LinearMap.range_comp_le_range _ _).trans (by rw [LinearMap.span_singleton_eq_range])
  exact (Submodule.rank_mono hle).trans ((rank_span_le _).trans (by simp [hrank_f]))

/-- **Jacobson's classification of two-sided ideals of `Module.End D V`**: for any
infinite-dimensional left vector space `V` over a division ring `D`, every two-sided ideal `I` of
`Module.End D V` is equal to `⊥`, `rankLtIdeal D V α hα` for some cardinal
`ℵ₀ ≤ α ≤ Module.rank D V`, or `⊤`. -/
theorem twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top (hinf : ¬ Module.Finite D V)
    (I : TwoSidedIdeal (Module.End D V)) :
    I = ⊥ ∨
      (∃ (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α),
        α ≤ Module.rank D V ∧ I = rankLtIdeal D V α hα) ∨
      I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  by_cases htop : I = ⊤
  · exact Or.inr (Or.inr htop)
  refine Or.inr (Or.inl ?_)
  let S : Set Cardinal.{v} := {κ | ∀ f ∈ I, Module.rank D (LinearMap.range f) < κ}
  have hV_mem : Module.rank D V ∈ S := by
    intro f hf
    refine lt_of_le_of_ne (rank_range_le f) fun heq ↦ htop ?_
    have h1 : (1 : Module.End D V) ∈ I := mem_twoSidedIdeal_of_rank_range_le hf (by
      rw [Module.End.one_eq_id, LinearMap.range_id, rank_top, heq])
    exact eq_top_iff.mpr fun g _ ↦ by simpa using I.mul_mem_left g 1 h1
  let α : Cardinal.{v} := sInf S
  have hα_mem : α ∈ S := csInf_mem ⟨Module.rank D V, hV_mem⟩
  have hα_le_V : α ≤ Module.rank D V := csInf_le (OrderBot.bddBelow S) hV_mem
  have hα_inf : Cardinal.aleph0 ≤ α := by
    by_contra hlt
    push Not at hlt
    have hV_inf : Cardinal.aleph0 ≤ Module.rank D V := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    obtain ⟨p, _, hp_rank⟩ :=
      exists_proj_rank_eq (D := D) (V := V) (hlt.le.trans hV_inf)
    have hp_fin : p ∈ Module.End.finiteRankIdeal D V := by
      rw [Module.End.mem_finiteRankIdeal_iff, ← Module.rank_lt_aleph0_iff, hp_rank]
      exact hlt
    have hp_I : p ∈ I := finiteRankIdeal_le_of_ne_bot hbot hp_fin
    exact (hα_mem p hp_I).ne hp_rank
  refine ⟨α, hα_inf, hα_le_V, le_antisymm ?_ ?_⟩
  · intro f hf
    exact mem_rankLtIdeal_iff.mpr (hα_mem f hf)
  · intro g hg
    have hlt : Module.rank D (LinearMap.range g) < α := mem_rankLtIdeal_iff.mp hg
    have hnot : Module.rank D (LinearMap.range g) ∉ S := fun hmem ↦
      hlt.not_ge (csInf_le (OrderBot.bddBelow S) hmem)
    simp only [S, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨f, hfI, hle⟩ := hnot
    exact mem_twoSidedIdeal_of_rank_range_le hfI hle

end JacobsonTheorem

/-! ### 4. Lie ideals $I_\alpha$, scalar Lie ideal, and center of `Module.End F V` -/

section RankLtLieAndScalar

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

variable (F V) in
/-- For an infinite cardinal `α ≥ ℵ₀`, the rank-bounded ideal `rankLtIdeal F V α hα` viewed as a
Lie ideal of $\mathfrak{gl}(V) = \mathrm{End}_F(V)^{(-)}$. -/
noncomputable def rankLtLieIdeal (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α) :
    LieIdeal F (Module.End F V) :=
  TwoSidedIdeal.toLieIdeal F (rankLtIdeal F V α hα)

variable (F V) in
/-- Definitional expansion of `Module.End.rankLtLieIdeal`. -/
theorem rankLtLieIdeal_def (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α) :
    rankLtLieIdeal F V α hα = TwoSidedIdeal.toLieIdeal F (rankLtIdeal F V α hα) := by
  rfl

/-- Membership criterion for `Module.End.rankLtLieIdeal`: `f ∈ rankLtLieIdeal F V α hα` if and
only if `Module.rank F (LinearMap.range f) < α`. -/
@[simp, grind =]
theorem mem_rankLtLieIdeal_iff {α : Cardinal.{v}} {hα : Cardinal.aleph0 ≤ α}
    {f : Module.End F V} :
    f ∈ rankLtLieIdeal F V α hα ↔ Module.rank F (LinearMap.range f) < α := by
  rw [rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff, mem_rankLtIdeal_iff]

/-- Monotonicity of `Module.End.rankLtLieIdeal` in the cardinal bound `α`. -/
theorem rankLtLieIdeal_mono {α β : Cardinal.{v}} {hα : Cardinal.aleph0 ≤ α}
    {hβ : Cardinal.aleph0 ≤ β} (h : α ≤ β) :
    rankLtLieIdeal F V α hα ≤ rankLtLieIdeal F V β hβ :=
  TwoSidedIdeal.toLieIdeal_mono (rankLtIdeal_mono h)

/-- Strict monotonicity of `Module.End.rankLtLieIdeal` on `ℵ₀ ≤ α < β ≤ Module.rank F V`. -/
theorem rankLtLieIdeal_strictMono {α β : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α) (hαβ : α < β)
    (hβV : β ≤ Module.rank F V) :
    rankLtLieIdeal F V α hα < rankLtLieIdeal F V β (hα.trans hαβ.le) := by
  have hlt := rankLtIdeal_strictMono (D := F) (V := V) hα hαβ hβV
  exact lt_of_le_of_ne (TwoSidedIdeal.toLieIdeal_mono hlt.le) fun heq ↦
    hlt.ne ((TwoSidedIdeal.toLieIdeal_inj (R := F)).mp heq)

variable (F V) in
/-- The **scalar Lie ideal** $\mathbb{F} \cdot \mathrm{Id}_V$ of $\mathfrak{gl}(V)$, with carrier
`F ∙ (1 : Module.End F V)`. -/
def scalarLieIdeal : LieIdeal F (Module.End F V) :=
  { (F ∙ (1 : Module.End F V) : Submodule F (Module.End F V)) with
    lie_mem := fun {a x} hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h0 : ⁅a, c • (1 : Module.End F V)⁆ = 0 := by
        rw [lie_smul, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero]
      rw [h0]
      exact Submodule.zero_mem _ }

variable (F V) in
/-- Definitional carrier equality for `Module.End.scalarLieIdeal`. -/
theorem scalarLieIdeal_def :
    (scalarLieIdeal F V : Set (Module.End F V)) =
      (F ∙ (1 : Module.End F V) : Set (Module.End F V)) := by
  rfl

/-- Membership criterion for `Module.End.scalarLieIdeal`: `f ∈ scalarLieIdeal F V` if and only if
`f = c • 1` for some `c : F`. -/
@[simp, grind =]
theorem mem_scalarLieIdeal_iff {f : Module.End F V} :
    f ∈ scalarLieIdeal F V ↔ ∃ c : F, f = c • (1 : Module.End F V) := by
  change f ∈ F ∙ (1 : Module.End F V) ↔ _
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

variable (F V) in
/-- The underlying set of `Module.End.scalarLieIdeal F V` equals the ring center
`Subring.center (Module.End F V)`. -/
theorem scalarLieIdeal_eq_center :
    (scalarLieIdeal F V : Set (Module.End F V)) = Subring.center (Module.End F V) := by
  ext f
  simp only [SetLike.mem_coe, mem_scalarLieIdeal_iff, Subring.coe_center,
    Module.End.mem_center_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, Set.center_eq_univ (M := F) ▸ Set.mem_univ c, ?_⟩
    ext v
    rfl
  · rintro ⟨c, _, rfl⟩
    exact ⟨c, LinearMap.ext fun _ ↦ rfl⟩

/-- Whenever `α ≤ Module.rank F V`, the scalar Lie ideal `scalarLieIdeal F V` and the
rank-bounded Lie ideal `rankLtLieIdeal F V α hα` are disjoint. -/
theorem disjoint_scalarLieIdeal_rankLtLieIdeal {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank F V) :
    Disjoint (scalarLieIdeal F V) (rankLtLieIdeal F V α hα) := by
  rw [disjoint_iff, eq_bot_iff]
  intro f hf
  obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hf.1
  have hlt : Module.rank F (LinearMap.range (c • (1 : Module.End F V))) < α :=
    mem_rankLtLieIdeal_iff.mp hf.2
  by_cases hc : c = 0
  · simp [hc]
  · exfalso
    have hsurj : Function.Surjective (c • (1 : Module.End F V)) := fun v ↦
      ⟨c⁻¹ • v, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, rank_top] at hlt
    exact hαV.not_gt hlt

end RankLtLieAndScalar

/-! ### 5. Perfection of $\mathfrak{gl}(V)$ -/

section Perfection

/-- Helper: if `e : ℕ × ι ≃ ι` reindexes a basis `b` of `V` and `T` vanishes on every basis vector
`b (e (n + 1, j))`, then `T` is a single ring commutator `⁅B, S⁆`. -/
private theorem exists_eq_lie_of_basis_shift {D : Type u} {V : Type v} {ι : Type v}
    [DivisionRing D] [AddCommGroup V] [Module D V] (b : Module.Basis ι D V)
    (e : ℕ × ι ≃ ι) (T : Module.End D V)
    (hT : ∀ (n : ℕ) (j : ι), T (b (e (n + 1, j))) = 0) :
    ∃ B S : Module.End D V, T = ⁅B, S⁆ := by
  let S : Module.End D V :=
    b.constr ℕ fun i ↦ b (e ((e.symm i).1 + 1, (e.symm i).2))
  have hS : ∀ (n : ℕ) (j : ι), S (b (e (n, j))) = b (e (n + 1, j)) := fun n j ↦ by
    simp [S]
  let g : ℕ → ι → V
    | 0, _ => 0
    | n + 1, j => (S ^ n) (T (b (e (0, j))))
  let B : Module.End D V :=
    b.constr ℕ fun i ↦ g (e.symm i).1 (e.symm i).2
  have hB : ∀ (n : ℕ) (j : ι), B (b (e (n, j))) = g n j := fun n j ↦ by
    simp [B]
  refine ⟨B, S, ?_⟩
  apply b.ext
  intro i
  obtain ⟨⟨n, j⟩, rfl⟩ := e.surjective i
  change T (b (e (n, j))) = B (S (b (e (n, j)))) - S (B (b (e (n, j))))
  rw [hS, hB, hB]
  cases n with
  | zero =>
    simp [g]
  | succ m =>
    rw [hT m j]
    change 0 = (S ^ (m + 1)) (T (b (e (0, j)))) - S ((S ^ m) (T (b (e (0, j)))))
    rw [pow_succ']
    exact (sub_self _).symm

/-- Over any division ring `D` and infinite-dimensional left `D`-vector space `V`, every linear
endomorphism `T : Module.End D V` is a sum of two ring commutators `⁅b₁, s₁⁆ + ⁅b₂, s₂⁆`. -/
theorem exists_eq_lie_add_lie_of_not_finite {D : Type u} {V : Type v} [DivisionRing D]
    [AddCommGroup V] [Module D V] (hinf : ¬ Module.Finite D V) (T : Module.End D V) :
    ∃ b₁ s₁ b₂ s₂ : Module.End D V, T = ⁅b₁, s₁⁆ + ⁅b₂, s₂⁆ := by
  classical
  let b := Module.Free.chooseBasis D V
  let ι := Module.Free.ChooseBasisIndex D V
  have hinf_ι : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis b)
  have hcard : Cardinal.mk (ℕ × ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, v}]
    exact Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk ι)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let P_A : Module.End D V :=
    b.constr ℕ fun i ↦ if (e.symm i).1 = 0 then b i else 0
  let P_B : Module.End D V := 1 - P_A
  have hPA_zero : ∀ j : ι, P_A (b (e (0, j))) = b (e (0, j)) := fun j ↦ by
    simp [P_A]
  have hPA_succ : ∀ (n : ℕ) (j : ι), P_A (b (e (n + 1, j))) = 0 := fun n j ↦ by
    simp [P_A]
  have hPB_zero : ∀ j : ι, P_B (b (e (0, j))) = 0 := fun j ↦ by
    simp [P_B, hPA_zero]
  obtain ⟨b₁, s₁, h₁⟩ := exists_eq_lie_of_basis_shift b e (T * P_A) fun n j ↦ by
    change T (P_A (b (e (n + 1, j)))) = 0
    rw [hPA_succ, map_zero]
  let e' : ℕ × ι ≃ ι :=
    { toFun := fun p ↦ match p with
        | (0, j) => e ((e.symm j).1 + 1, (e.symm j).2)
        | (n + 1, j) => e (0, e (n, j))
      invFun := fun i ↦ match e.symm i with
        | (0, y) => ((e.symm y).1 + 1, (e.symm y).2)
        | (m + 1, y) => (0, e (m, y))
      left_inv := fun p ↦ by
        rcases p with ⟨_ | n, j⟩
        · simp
        · simp
      right_inv := fun i ↦ by
        rcases h : e.symm i with ⟨_ | m, y⟩
        · have hi : i = e (0, y) := by rw [← h, Equiv.apply_symm_apply]
          simp [hi]
        · have hi : i = e (m + 1, y) := by rw [← h, Equiv.apply_symm_apply]
          simp [hi] }
  obtain ⟨b₂, s₂, h₂⟩ := exists_eq_lie_of_basis_shift b e' (T * P_B) fun n j ↦ by
    change T (P_B (b (e (0, e (n, j))))) = 0
    rw [hPB_zero, map_zero]
  refine ⟨b₁, s₁, b₂, s₂, ?_⟩
  rw [← h₁, ← h₂, ← mul_add]
  simp [P_B]

section LiePerfect

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Perfection of $\mathfrak{gl}(V)$**: for any infinite-dimensional vector space `V` over a
field `F`, the derived ideal `⁅⊤, ⊤⁆` of `Module.End F V` equals `⊤`. -/
theorem lie_top_top_eq_top {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    (hinf : ¬ Module.Finite F V) :
    ⁅(⊤ : LieIdeal F (Module.End F V)), (⊤ : LieIdeal F (Module.End F V))⁆ = ⊤ := by
  rw [eq_top_iff]
  intro T _
  obtain ⟨b₁, s₁, b₂, s₂, rfl⟩ := exists_eq_lie_add_lie_of_not_finite hinf T
  exact add_mem
    (LieSubmodule.lie_mem_lie (show b₁ ∈ (⊤ : LieIdeal F (Module.End F V)) from trivial)
      (show s₁ ∈ (⊤ : LieIdeal F (Module.End F V)) from trivial))
    (LieSubmodule.lie_mem_lie (show b₂ ∈ (⊤ : LieIdeal F (Module.End F V)) from trivial)
      (show s₂ ∈ (⊤ : LieIdeal F (Module.End F V)) from trivial))

end LiePerfect

end Perfection

end Module.End

/-! ### 6. Alahmadi–Alsulami and Herstein lemmas for Lie ideals of associative algebras -/

namespace LieIdeal

section AssociativeLieLemmas

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Alahmadi–Alsulami ideal-containment lemma**: for any associative unital `F`-algebra `A` over
a commutative ring `F` and any Lie ideal `U : LieIdeal F A`, the commutator of the two-sided ideal
generated by `⁅U, U⁆` with `A` lies inside `U`. -/
theorem bracket_twoSidedIdealSpan_bracket_le {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (U : LieIdeal F A) :
    ⁅TwoSidedIdeal.toLieIdeal F (TwoSidedIdeal.span (↑⁅U, U⁆ : Set A)), ⊤⁆ ≤ U := by
  let L : AddSubgroup A := U.toSubmodule.toAddSubgroup
  have hL : L.IsLieIdeal := AddSubgroup.isLieIdeal_iff.mpr fun _ {_} hu ↦ U.lie_mem hu
  let J : TwoSidedIdeal A :=
    TwoSidedIdeal.span {z : A | ∃ t ∈ hL.normalizerSubring, ∃ u ∈ L, ⁅t, u⁆ = z}
  have hUU_le_J : ⁅U, U⁆ ≤ TwoSidedIdeal.toLieIdeal F J := by
    rw [LieSubmodule.lie_le_iff]
    intro x hx y hy
    rw [TwoSidedIdeal.mem_toLieIdeal_iff]
    exact TwoSidedIdeal.subset_span ⟨x, hL.le_normalizerSubring hx, y, hy, rfl⟩
  have hspan_le : TwoSidedIdeal.span (↑⁅U, U⁆ : Set A) ≤ J :=
    TwoSidedIdeal.span_le.mpr fun z hz ↦ TwoSidedIdeal.mem_toLieIdeal_iff.mp (hUU_le_J hz)
  rw [LieSubmodule.lie_le_iff]
  intro x hx r _
  have hxJ : x ∈ J := hspan_le (TwoSidedIdeal.mem_toLieIdeal_iff.mp hx)
  exact (hL.mem_normalizerSubring_iff.mp (hL.span_lie_normalizerSubring_subset hxJ)) r

/-- **Herstein's lemma on abelian Lie ideals in prime algebras**: if `A` is a unital associative
prime algebra over a field `F` of characteristic `≠ 2` and `U : LieIdeal F A` satisfies
`⁅U, U⁆ = ⊥`, then `U` is contained in `Subring.center A`. -/
theorem le_center_of_bracket_eq_bot {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsPrimeRing A]
    (hchar : ringChar F ≠ 2) (U : LieIdeal F A) (hU : ⁅U, U⁆ = ⊥) :
    (U : Set A) ⊆ Subring.center A := by
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h2A : ∀ x : A, 2 * x = 0 → x = 0 := fun x hx ↦ by
    have hsmul : (2 : F) • x = 0 := by
      rw [Algebra.smul_def, map_ofNat]
      exact hx
    calc
      x = (1 : F) • x := (one_smul F x).symm
      _ = ((2 : F)⁻¹ * (2 : F)) • x := by rw [inv_mul_cancel₀ h2F]
      _ = (2 : F)⁻¹ • ((2 : F) • x) := mul_smul _ _ _
      _ = 0 := by rw [hsmul, smul_zero]
  intro b hb
  refine Ring.mem_center_of_forall_lie_lie_eq_zero h2A fun r ↦ ?_
  have hbr : ⁅b, r⁆ ∈ U := by
    rw [← lie_skew]
    exact neg_mem (U.lie_mem hb)
  have hmem : ⁅b, ⁅b, r⁆⁆ ∈ (⊥ : LieIdeal F A) :=
    hU ▸ LieSubmodule.lie_mem_lie hb hbr
  exact (LieSubmodule.mem_bot _).mp hmem

/-- `Subalgebra.center` form of Herstein's lemma: under the hypotheses of
`LieIdeal.le_center_of_bracket_eq_bot`, `U` is contained in `Subalgebra.center F A`. -/
theorem le_subalgebraCenter_of_bracket_eq_bot {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [IsPrimeRing A] (hchar : ringChar F ≠ 2) (U : LieIdeal F A) (hU : ⁅U, U⁆ = ⊥) :
    (U : Set A) ⊆ Subalgebra.center F A := fun _ hx ↦
  Subalgebra.mem_center_iff.mpr
    (Subring.mem_center_iff.mp (le_center_of_bracket_eq_bot hchar U hU hx))

end AssociativeLieLemmas

end LieIdeal

end Papers.arxiv_2112_02431
