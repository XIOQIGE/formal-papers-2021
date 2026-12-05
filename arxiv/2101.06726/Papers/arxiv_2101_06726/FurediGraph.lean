module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Livinsky, "A construction for bipatite
   Tur\'an numbers", arXiv:2101.06726, https://arxiv.org/abs/2101.06726. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Füredi's Algebraic Graphs $G(q, t)$ and $K_{2, t + 1}$-Freeness

This module formalizes Section 1 (Introduction and Theorem 1.1) of Ivan Livinsky,
*A construction for bipartite Turán numbers* (`arXiv:2101.06726v1`):

1. **General `(F, H)` quotient-graph construction**: for any field `F` and subgroup
   `H : Subgroup Fˣ`, `FurediVertex F H` is the quotient of `{ p : F × F // p ≠ 0 }` by scalar
   multiplication from `H`, and `furediSubgroupGraph F H` joins distinct classes `⟨a, b⟩ ≠ ⟨x, y⟩`
   whenever `a * x + b * y` lies in the image of `H` in `F` (`memUnitsSubgroup H`).
2. **Canonical finite-field realization $G(q, t)$ and uniqueness**: for any prime power `q`
   (`hq : IsPrimePow q`) and `t : ℕ`, `GaloisFieldOfPrimePow q hq` has cardinality `q`,
   `unitsPowKerSubgroup F t` is the unique subgroup of `Fˣ` of order `t` when `t ∣ |F| - 1`, and
   `furediGraph q hq t` realizes $G(q, t)$ uniquely up to graph isomorphism
   (`nonempty_iso_furediGraph`).
3. **Vertex count, affine lines, exact vertex degrees, and edge lower bound**: `FurediVertex F H`
   has `(|F|^2 - 1) / |H|` vertices (`(q^2 - 1) / t` for $G(q, t)$); each affine line
   `a * x + b * y = c` (`c ≠ 0`) contains `|F|` pairwise inequivalent points; each vertex `⟨a, b⟩`
   has degree `|F| - 1` if `a^2 + b^2 ∈ H` and degree `|F|` otherwise; and $G(q, t)$ has at least
   `(q^2 - 1)(q - 1) / (2 t)` edges.
4. **Common-neighbor ratio injection and $K_{2, t + 1}$-freeness**: any two distinct vertices with
   a common raw neighbor have linearly independent representatives (`det ≠ 0`), the common-neighbor
   dot-product ratio `commonRawAdjRatio` takes values in `H`, injects common raw neighbors into `H`,
   and transforms affinely (`α + β * r`) on linear combinations, proving that $G(q, t)$ is
   $K_{2, t + 1}$-free (`free_completeBipartiteGraph_two_furediGraph`).

## Main declarations

- `Papers.arxiv_2101_06726.furediSetoid`, `Papers.arxiv_2101_06726.FurediVertex`,
  `Papers.arxiv_2101_06726.FurediVertex.mk`
- `Papers.arxiv_2101_06726.memUnitsSubgroup`, `Papers.arxiv_2101_06726.furediRawAdj`,
  `Papers.arxiv_2101_06726.furediSubgroupGraph`
- `Papers.arxiv_2101_06726.unitsPowKerSubgroup`,
  `Papers.arxiv_2101_06726.natCard_unitsPowKerSubgroup`,
  `Papers.arxiv_2101_06726.eq_unitsPowKerSubgroup_of_card_eq`
- `Papers.arxiv_2101_06726.GaloisFieldOfPrimePow`,
  `Papers.arxiv_2101_06726.card_galoisFieldOfPrimePow`,
  `Papers.arxiv_2101_06726.FurediQTVertex`, `Papers.arxiv_2101_06726.furediGraph`
- `Papers.arxiv_2101_06726.furediVertexEquiv`,
  `Papers.arxiv_2101_06726.furediSubgroupGraphCongr`,
  `Papers.arxiv_2101_06726.nonempty_iso_furediGraph`
- `Papers.arxiv_2101_06726.natCard_mul_card_furediVertex`,
  `Papers.arxiv_2101_06726.card_furediVertex`,
  `Papers.arxiv_2101_06726.mul_card_furediQTVertex`,
  `Papers.arxiv_2101_06726.card_furediQTVertex`
- `Papers.arxiv_2101_06726.ne_zero_of_mem_furediAffineLine`,
  `Papers.arxiv_2101_06726.card_furediAffineLine`,
  `Papers.arxiv_2101_06726.injOn_mk_furediAffineLine`,
  `Papers.arxiv_2101_06726.card_filter_furediRawAdj`
- `Papers.arxiv_2101_06726.degree_furediSubgroupGraph_mk_eq_card_sub_one_iff`,
  `Papers.arxiv_2101_06726.degree_furediSubgroupGraph_mk_eq_card_iff`,
  `Papers.arxiv_2101_06726.degree_furediSubgroupGraph_eq_or`,
  `Papers.arxiv_2101_06726.degree_furediGraph_eq_or`
- `Papers.arxiv_2101_06726.le_two_mul_natCard_mul_card_edgeFinset_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph`
- `Papers.arxiv_2101_06726.det_ne_zero_of_common_furediRawAdj`,
  `Papers.arxiv_2101_06726.existsUnique_linear_combination_of_det_ne_zero`,
  `Papers.arxiv_2101_06726.commonRawAdjRatio`,
  `Papers.arxiv_2101_06726.memUnitsSubgroup_commonRawAdjRatio`,
  `Papers.arxiv_2101_06726.injOn_commonRawAdjRatio`,
  `Papers.arxiv_2101_06726.commonRawAdjRatio_linear_combination`,
  `Papers.arxiv_2101_06726.memUnitsSubgroup_add_mul_commonRawAdjRatio`
- `Papers.arxiv_2101_06726.free_completeBipartiteGraph_two_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_two_furediGraph`

## Source correspondence

All references below correspond to `arXiv:2101.06726v1` (`main.tex`,
Section 1, lines 35–82, and vertex-degree criterion at line 155):

- Construction of $V(G(q, t))$ and edge relation $ax + by \in H$ (lines 38–48):
  `Papers.arxiv_2101_06726.furediSetoid`, `Papers.arxiv_2101_06726.FurediVertex`,
  `Papers.arxiv_2101_06726.memUnitsSubgroup`, `Papers.arxiv_2101_06726.furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.furediGraph`, `Papers.arxiv_2101_06726.nonempty_iso_furediGraph`.
- Vertex count $(q^2 - 1) / t$, line $ax + by = h$ of size $q$, vertex degrees $q$ or $q - 1$, and
  edge bound $\frac{1}{2t}(q^2 - 1)(q - 1)$ (lines 43–53 and 155):
  `Papers.arxiv_2101_06726.card_furediQTVertex`,
  `Papers.arxiv_2101_06726.card_furediAffineLine`,
  `Papers.arxiv_2101_06726.injOn_mk_furediAffineLine`,
  `Papers.arxiv_2101_06726.degree_furediSubgroupGraph_mk_eq_card_sub_one_iff`,
  `Papers.arxiv_2101_06726.degree_furediGraph_eq_or`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph`.
- Theorem 1.1 (``, lines 55–79):
  `Papers.arxiv_2101_06726.det_ne_zero_of_common_furediRawAdj`,
  `Papers.arxiv_2101_06726.injOn_commonRawAdjRatio`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_two_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_two_furediGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06726

open Finset SimpleGraph

/-! ### 1. General `(F, H)` Quotient Carrier and Füredi Subgroup Graph -/

section GeneralConstruction

/-- Scalar-multiplication equivalence relation on `(F × F) \ {(0, 0)}` induced by a multiplicative
subgroup `H : Subgroup Fˣ`: `(a₁, b₁) ≈ (a₂, b₂)` iff `a₁ = h * a₂` and `b₁ = h * b₂` for some
`h ∈ H`. -/
def furediSetoid (F : Type*) [Field F] (H : Subgroup Fˣ) : Setoid { p : F × F // p ≠ 0 } where
  r p₁ p₂ := ∃ h : H, p₁.1.1 = ((h : Fˣ) : F) * p₂.1.1 ∧ p₁.1.2 = ((h : Fˣ) : F) * p₂.1.2
  iseqv :=
    { refl := fun p ↦ ⟨1, by simp, by simp⟩
      symm := fun {p₁ p₂} ⟨h, h1, h2⟩ ↦
        ⟨h⁻¹, by
          have hne : ((h : Fˣ) : F) ≠ 0 := Units.ne_zero (h : Fˣ)
          simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
          rw [h1, inv_mul_cancel_left₀ hne],
          by
          have hne : ((h : Fˣ) : F) ≠ 0 := Units.ne_zero (h : Fˣ)
          simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
          rw [h2, inv_mul_cancel_left₀ hne]⟩
      trans := fun {p₁ p₂ p₃} ⟨h₁, ha₁, hb₁⟩ ⟨h₂, ha₂, hb₂⟩ ↦
        ⟨h₁ * h₂, by
          simp only [Subgroup.coe_mul, Units.val_mul]
          rw [ha₁, ha₂, mul_assoc],
          by
          simp only [Subgroup.coe_mul, Units.val_mul]
          rw [hb₁, hb₂, mul_assoc]⟩ }

@[simp]
theorem furediSetoid_rel_iff {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p₁ p₂ : { p : F × F // p ≠ 0 }} :
    (furediSetoid F H).r p₁ p₂ ↔
      ∃ h : H, p₁.1.1 = ((h : Fˣ) : F) * p₂.1.1 ∧ p₁.1.2 = ((h : Fˣ) : F) * p₂.1.2 :=
  Iff.rfl

/-- Vertex type `(F × F \ {(0, 0)}) / H` of Füredi's algebraic graph associated with a field `F`
and a subgroup `H : Subgroup Fˣ`. -/
@[expose]
def FurediVertex (F : Type*) [Field F] (H : Subgroup Fˣ) : Type _ :=
  Quotient (furediSetoid F H)

/-- Equivalence class `⟨p.1, p.2⟩` in `FurediVertex F H` of a nonzero pair `p : F × F`. -/
def FurediVertex.mk {F : Type*} [Field F] {H : Subgroup Fˣ} (p : F × F) (hp : p ≠ 0) :
    FurediVertex F H :=
  Quotient.mk (furediSetoid F H) ⟨p, hp⟩

theorem FurediVertex.mk_def {F : Type*} [Field F] {H : Subgroup Fˣ} (p : F × F) (hp : p ≠ 0) :
    FurediVertex.mk (H := H) p hp = Quotient.mk (furediSetoid F H) ⟨p, hp⟩ := by
  rw [FurediVertex.mk]

/-- Induction principle for `FurediVertex F H` reducing properties to nonzero coordinate pairs. -/
@[elab_as_elim]
theorem FurediVertex.ind {F : Type*} [Field F] {H : Subgroup Fˣ}
    {motive : FurediVertex F H → Prop}
    (hmk : ∀ (p : F × F) (hp : p ≠ 0), motive (FurediVertex.mk p hp))
    (v : FurediVertex F H) : motive v :=
  Quotient.ind (fun q ↦ hmk q.1 q.2) v

/-- Every vertex of `FurediVertex F H` is represented by some nonzero pair `p : F × F`. -/
theorem FurediVertex.exists_rep {F : Type*} [Field F] {H : Subgroup Fˣ} (v : FurediVertex F H) :
    ∃ (p : F × F) (hp : p ≠ 0), FurediVertex.mk p hp = v :=
  FurediVertex.ind (fun p hp ↦ ⟨p, hp, rfl⟩) v

@[simp, grind =]
theorem FurediVertex.mk_eq_mk_iff {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ : F × F} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    FurediVertex.mk (H := H) p₁ hp₁ = FurediVertex.mk p₂ hp₂ ↔
      ∃ h : H, p₁.1 = ((h : Fˣ) : F) * p₂.1 ∧ p₁.2 = ((h : Fˣ) : F) * p₂.2 :=
  Quotient.eq

/-- Scaling a nonzero pair `p : F × F` by an element `u ∈ H` preserves its `FurediVertex` class. -/
theorem FurediVertex.mk_smul_eq {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p : F × F} (hp : p ≠ 0) {u : Fˣ} (hu : u ∈ H) :
    FurediVertex.mk (H := H) ((u : F) * p.1, (u : F) * p.2)
        (fun h0 ↦ hp (by
          have h1 : (u : F) * p.1 = 0 := congrArg Prod.fst h0
          have h2 : (u : F) * p.2 = 0 := congrArg Prod.snd h0
          exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (Units.ne_zero u))
            ((mul_eq_zero.mp h2).resolve_left (Units.ne_zero u)))) =
      FurediVertex.mk p hp :=
  (FurediVertex.mk_eq_mk_iff _ hp).mpr ⟨⟨u, hu⟩, rfl, rfl⟩

/-- When `F` is finite, `FurediVertex F H` is finite. -/
@[expose]
instance instFiniteFurediVertex (F : Type*) [Field F] [Finite F] (H : Subgroup Fˣ) :
    Finite (FurediVertex F H) :=
  Quot.finite _

/-- Canonical `Fintype` instance on `FurediVertex F H` when `[Fintype F]`. -/
noncomputable instance instFintypeFurediVertex (F : Type*) [Field F] [Fintype F]
    (H : Subgroup Fˣ) : Fintype (FurediVertex F H) :=
  Fintype.ofFinite _

/-- Predicate that a field element `z : F` belongs to the image in `F` of `H : Subgroup Fˣ`. -/
def memUnitsSubgroup {F : Type*} [Field F] (H : Subgroup Fˣ) (z : F) : Prop :=
  ∃ u : Fˣ, u ∈ H ∧ (u : F) = z

theorem memUnitsSubgroup_def {F : Type*} [Field F] (H : Subgroup Fˣ) (z : F) :
    memUnitsSubgroup H z ↔ ∃ u : Fˣ, u ∈ H ∧ (u : F) = z :=
  Iff.rfl

@[simp]
theorem zero_notMem_memUnitsSubgroup {F : Type*} [Field F] (H : Subgroup Fˣ) :
    ¬ memUnitsSubgroup H (0 : F) := by
  rintro ⟨u, _, hu⟩
  exact Units.ne_zero u hu

@[simp]
theorem one_memUnitsSubgroup {F : Type*} [Field F] (H : Subgroup Fˣ) :
    memUnitsSubgroup H (1 : F) :=
  ⟨1, H.one_mem, Units.val_one⟩

@[simp, grind =]
theorem coe_memUnitsSubgroup_iff {F : Type*} [Field F] (H : Subgroup Fˣ) (u : Fˣ) :
    memUnitsSubgroup H (u : F) ↔ u ∈ H :=
  ⟨fun ⟨v, hv, heq⟩ ↦ by
    have huv : v = u := Units.ext heq
    exact huv ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Any field element in `memUnitsSubgroup H` is nonzero. -/
theorem memUnitsSubgroup.ne_zero {F : Type*} [Field F] {H : Subgroup Fˣ} {z : F}
    (hz : memUnitsSubgroup H z) : z ≠ 0 := by
  rcases hz with ⟨u, _, rfl⟩
  exact Units.ne_zero u

/-- `memUnitsSubgroup H` is closed under multiplication. -/
theorem memUnitsSubgroup.mul {F : Type*} [Field F] {H : Subgroup Fˣ} {x y : F}
    (hx : memUnitsSubgroup H x) (hy : memUnitsSubgroup H y) :
    memUnitsSubgroup H (x * y) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  exact ⟨u * v, H.mul_mem hu hv, Units.val_mul u v⟩

/-- `memUnitsSubgroup H` is closed under inversion in `F`. -/
theorem memUnitsSubgroup.inv {F : Type*} [Field F] {H : Subgroup Fˣ} {x : F}
    (hx : memUnitsSubgroup H x) :
    memUnitsSubgroup H x⁻¹ := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨u⁻¹, H.inv_mem hu, Units.val_inv_eq_inv_val u⟩

/-- `memUnitsSubgroup H` is closed under division in `F`. -/
theorem memUnitsSubgroup.div {F : Type*} [Field F] {H : Subgroup Fˣ} {x y : F}
    (hx : memUnitsSubgroup H x) (hy : memUnitsSubgroup H y) :
    memUnitsSubgroup H (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

@[simp, grind =]
theorem mul_memUnitsSubgroup_iff {F : Type*} [Field F] {H : Subgroup Fˣ} {u : Fˣ} (hu : u ∈ H)
    (z : F) :
    memUnitsSubgroup H ((u : F) * z) ↔ memUnitsSubgroup H z :=
  ⟨fun h ↦ by
    have hinv : memUnitsSubgroup H ((u⁻¹ : Fˣ) : F) := ⟨u⁻¹, H.inv_mem hu, rfl⟩
    have hprod := hinv.mul h
    rwa [Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (Units.ne_zero u)] at hprod,
    fun h ↦ (memUnitsSubgroup.mul ⟨u, hu, rfl⟩ h)⟩

@[simp, grind =]
theorem memUnitsSubgroup_mul_iff {F : Type*} [Field F] {H : Subgroup Fˣ} {u : Fˣ} (hu : u ∈ H)
    (z : F) :
    memUnitsSubgroup H (z * (u : F)) ↔ memUnitsSubgroup H z := by
  rw [mul_comm, mul_memUnitsSubgroup_iff hu]

/-- Raw (possibly reflexive) bilinear incidence relation `a * x + b * y ∈ H` lifted to
`FurediVertex F H`. -/
def furediRawAdj {F : Type*} [Field F] (H : Subgroup Fˣ) :
    FurediVertex F H → FurediVertex F H → Prop :=
  Quotient.lift₂
    (fun p q : { p : F × F // p ≠ 0 } ↦ memUnitsSubgroup H (p.1.1 * q.1.1 + p.1.2 * q.1.2))
    (fun p₁ q₁ p₂ q₂ ⟨h₁, hp1, hp2⟩ ⟨h₂, hq1, hq2⟩ ↦ by
      simp only [hp1, hp2, hq1, hq2]
      have hfactor :
          ((h₁ : Fˣ) : F) * p₂.1.1 * (((h₂ : Fˣ) : F) * q₂.1.1) +
              ((h₁ : Fˣ) : F) * p₂.1.2 * (((h₂ : Fˣ) : F) * q₂.1.2) =
            (((h₁ * h₂ : H) : Fˣ) : F) * (p₂.1.1 * q₂.1.1 + p₂.1.2 * q₂.1.2) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        ring
      rw [hfactor]
      exact propext (mul_memUnitsSubgroup_iff (h₁ * h₂).2 _))

@[simp, grind =]
theorem furediRawAdj_mk {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p q : F × F} (hp : p ≠ 0) (hq : q ≠ 0) :
    furediRawAdj H (FurediVertex.mk p hp) (FurediVertex.mk q hq) ↔
      memUnitsSubgroup H (p.1 * q.1 + p.2 * q.2) :=
  Iff.rfl

/-- Symmetry of the raw bilinear incidence relation `furediRawAdj H`. -/
theorem furediRawAdj_comm {F : Type*} [Field F] {H : Subgroup Fˣ}
    {u v : FurediVertex F H} :
    furediRawAdj H u v ↔ furediRawAdj H v u := by
  induction u using FurediVertex.ind with | hmk p hp =>
  induction v using FurediVertex.ind with | hmk q hq =>
  simp only [furediRawAdj_mk]
  rw [show p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2 by ring]

/-- Füredi's simple graph on `FurediVertex F H`: distinct vertices `u ≠ v` are adjacent iff
`furediRawAdj H u v` holds (`a * x + b * y ∈ H`). -/
@[expose]
def furediSubgroupGraph (F : Type*) [Field F] (H : Subgroup Fˣ) :
    SimpleGraph (FurediVertex F H) where
  Adj u v := u ≠ v ∧ furediRawAdj H u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, furediRawAdj_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem furediSubgroupGraph_def (F : Type*) [Field F] (H : Subgroup Fˣ)
    (u v : FurediVertex F H) :
    (furediSubgroupGraph F H).Adj u v ↔ u ≠ v ∧ furediRawAdj H u v :=
  Iff.rfl

@[simp, grind =]
theorem furediSubgroupGraph_adj {F : Type*} [Field F] (H : Subgroup Fˣ)
    (u v : FurediVertex F H) :
    (furediSubgroupGraph F H).Adj u v ↔ u ≠ v ∧ furediRawAdj H u v :=
  Iff.rfl

/-- Coordinate characterization of adjacency in `furediSubgroupGraph F H`. -/
theorem furediSubgroupGraph_adj_mk {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p q : F × F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (furediSubgroupGraph F H).Adj (FurediVertex.mk p hp) (FurediVertex.mk q hq) ↔
      FurediVertex.mk (H := H) p hp ≠ FurediVertex.mk q hq ∧
        memUnitsSubgroup H (p.1 * q.1 + p.2 * q.2) :=
  Iff.rfl

/-- Classical decidability of adjacency on `furediSubgroupGraph F H`, enabling `.degree` and
`.edgeFinset` without extra `[DecidableRel]` binders. -/
noncomputable instance instDecidableRelFurediSubgroupGraphAdj (F : Type*) [Field F]
    (H : Subgroup Fˣ) : DecidableRel (furediSubgroupGraph F H).Adj :=
  Classical.decRel _

end GeneralConstruction

/-! ### 2. Unique Subgroup of Order `t`, Canonical $G(q, t)$, and Graph Isomorphism -/

section CanonicalGraph

/-- The `t`-torsion subgroup `{ u : Fˣ | u ^ t = 1 }` of `Fˣ`. -/
def unitsPowKerSubgroup (F : Type*) [Field F] (t : ℕ) : Subgroup Fˣ :=
  (powMonoidHom t).ker

theorem unitsPowKerSubgroup_def (F : Type*) [Field F] (t : ℕ) :
    unitsPowKerSubgroup F t = (powMonoidHom t).ker := by
  rw [unitsPowKerSubgroup]

@[simp, grind =]
theorem mem_unitsPowKerSubgroup_iff {F : Type*} [Field F] {t : ℕ} {u : Fˣ} :
    u ∈ unitsPowKerSubgroup F t ↔ u ^ t = 1 :=
  Iff.rfl

@[simp, grind =]
theorem memUnitsSubgroup_unitsPowKerSubgroup_iff {F : Type*} [Field F] {t : ℕ} {z : F} :
    memUnitsSubgroup (unitsPowKerSubgroup F t) z ↔ z ≠ 0 ∧ z ^ t = 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_unitsPowKerSubgroup_iff] at hu
    exact ⟨Units.ne_zero u, by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]⟩
  · rintro ⟨hz, hpow⟩
    refine ⟨Units.mk0 z hz, ?_, rfl⟩
    rw [mem_unitsPowKerSubgroup_iff]
    ext
    simpa using hpow

/-- Divisibility `s ∣ t` induces subgroup inclusion
`unitsPowKerSubgroup F s ≤ unitsPowKerSubgroup F t`. -/
theorem unitsPowKerSubgroup_le_of_dvd {F : Type*} [Field F] {s t : ℕ} (h : s ∣ t) :
    unitsPowKerSubgroup F s ≤ unitsPowKerSubgroup F t := by
  rcases h with ⟨k, rfl⟩
  intro u hu
  rw [mem_unitsPowKerSubgroup_iff] at hu ⊢
  rw [pow_mul, hu, one_pow]

/-- In a finite field `F`, whenever `t ∣ Fintype.card F - 1`, the subgroup
`unitsPowKerSubgroup F t` has cardinality `t`. -/
theorem natCard_unitsPowKerSubgroup {F : Type*} [Field F] [Fintype F] {t : ℕ}
    (ht : t ∣ Fintype.card F - 1) :
    Nat.card (unitsPowKerSubgroup F t) = t := by
  classical
  have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos_units : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht hpos_units
  apply le_antisymm
  · have hle := IsCyclic.card_pow_eq_one_le (α := Fˣ) ht_pos
    have heq : Nat.card (unitsPowKerSubgroup F t) = #{a : Fˣ | a ^ t = 1} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_unitsPowKerSubgroup_iff)
    exact heq.trans_le hle
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 :=
      (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard_units
    rcases ht with ⟨k, hk⟩
    have hsub : Subgroup.zpowers (g ^ k) ≤ unitsPowKerSubgroup F t := by
      rw [Subgroup.zpowers_le, mem_unitsPowKerSubgroup_iff, ← pow_mul, mul_comm, ← hk, ← hord,
        pow_orderOf_eq_one]
    have hcard_zpow : Nat.card (Subgroup.zpowers (g ^ k)) = t := by
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_zero : k = 0 := by omega
        rw [hk_zero, mul_zero] at hk
        omega
      rw [Nat.card_zpowers, orderOf_pow g, hord, hk, mul_comm t k,
        Nat.gcd_eq_right (dvd_mul_right k t), Nat.mul_div_cancel_left t hk_pos]
    calc
      t = Nat.card (Subgroup.zpowers (g ^ k)) := hcard_zpow.symm
      _ ≤ Nat.card (unitsPowKerSubgroup F t) := Subgroup.card_le_of_le hsub

/-- `Fintype.card` form of `natCard_unitsPowKerSubgroup`. -/
theorem card_unitsPowKerSubgroup {F : Type*} [Field F] [Fintype F] {t : ℕ}
    [Fintype (unitsPowKerSubgroup F t)] (ht : t ∣ Fintype.card F - 1) :
    Fintype.card (unitsPowKerSubgroup F t) = t := by
  rw [Fintype.card_eq_nat_card, natCard_unitsPowKerSubgroup ht]

/-- Uniqueness of subgroups of `Fˣ` of order `t` in a finite field `F`: every subgroup `H ≤ Fˣ`
with `Nat.card H = t` equals `unitsPowKerSubgroup F t`. -/
theorem eq_unitsPowKerSubgroup_of_card_eq {F : Type*} [Field F] [Finite F]
    {H : Subgroup Fˣ} {t : ℕ} (hH : Nat.card H = t) :
    H = unitsPowKerSubgroup F t := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hdvd : t ∣ Fintype.card F - 1 := by
    rw [← hH, ← hcard_units]
    exact Subgroup.card_subgroup_dvd_card H
  have hle : H ≤ unitsPowKerSubgroup F t := by
    intro u hu
    rw [mem_unitsPowKerSubgroup_iff, ← hH]
    have hpow : (⟨u, hu⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    exact congrArg Subtype.val hpow
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [hH, natCard_unitsPowKerSubgroup hdvd])

/-- Canonical finite field $\mathrm{GF}(q)$ of prime-power cardinality `q`, constructed as
`GaloisField q.minFac (q.factorization q.minFac)`. -/
@[expose]
def GaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) : Type :=
  @GaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac)

/-- Field structure on `GaloisFieldOfPrimePow q hq`. -/
noncomputable instance instFieldGaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Field (GaloisFieldOfPrimePow q hq) :=
  @instFieldGaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac)

/-- Finiteness of `GaloisFieldOfPrimePow q hq`. -/
@[expose]
instance instFiniteGaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Finite (GaloisFieldOfPrimePow q hq) :=
  @instFiniteGaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac)

/-- Canonical `Fintype` instance on `GaloisFieldOfPrimePow q hq`. -/
noncomputable instance instFintypeGaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Fintype (GaloisFieldOfPrimePow q hq) :=
  Fintype.ofFinite _

/-- Characteristic `q.minFac` instance on `GaloisFieldOfPrimePow q hq`. -/
@[expose]
instance instCharPGaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    CharP (GaloisFieldOfPrimePow q hq) q.minFac :=
  @instCharPGaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac)

/-- Inhabited instance on `GaloisFieldOfPrimePow q hq`. -/
noncomputable instance instInhabitedGaloisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Inhabited (GaloisFieldOfPrimePow q hq) :=
  ⟨0⟩

/-- The `Nat.card` of `GaloisFieldOfPrimePow q hq` equals `q`. -/
theorem natCard_galoisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Nat.card (GaloisFieldOfPrimePow q hq) = q := by
  let hp : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  have hcard := @GaloisField.card q.minFac hp (q.factorization q.minFac)
    (Nat.factorization_minFac_ne_zero hq.one_lt)
  exact hcard.trans hq.minFac_pow_factorization_eq

@[simp]
theorem card_galoisFieldOfPrimePow (q : ℕ) (hq : IsPrimePow q) :
    Fintype.card (GaloisFieldOfPrimePow q hq) = q := by
  rw [Fintype.card_eq_nat_card, natCard_galoisFieldOfPrimePow]

/-- Vertex type $V(G(q, t))$ of Füredi's canonical graph $G(q, t)$ over $\mathrm{GF}(q)$. -/
@[expose]
def FurediQTVertex (q : ℕ) (hq : IsPrimePow q) (t : ℕ) : Type :=
  FurediVertex (GaloisFieldOfPrimePow q hq)
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)

theorem furediQTVertex_def (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    FurediQTVertex q hq t =
      FurediVertex (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) :=
  rfl

/-- Finiteness of `FurediQTVertex q hq t`. -/
@[expose]
instance instFiniteFurediQTVertex (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    Finite (FurediQTVertex q hq t) :=
  instFiniteFurediVertex (GaloisFieldOfPrimePow q hq) _

/-- Canonical `Fintype` instance on `FurediQTVertex q hq t`. -/
noncomputable instance instFintypeFurediQTVertex (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    Fintype (FurediQTVertex q hq t) :=
  instFintypeFurediVertex (GaloisFieldOfPrimePow q hq) _

/-- Füredi's canonical simple graph $G(q, t)$ on `FurediQTVertex q hq t`. -/
@[expose]
noncomputable def furediGraph (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    SimpleGraph (FurediQTVertex q hq t) :=
  furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)

theorem furediGraph_def (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    furediGraph q hq t =
      furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) :=
  rfl

/-- Classical decidability of adjacency on `furediGraph q hq t`. -/
noncomputable instance instDecidableRelFurediGraphAdj (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    DecidableRel (furediGraph q hq t).Adj :=
  instDecidableRelFurediSubgroupGraphAdj (GaloisFieldOfPrimePow q hq) _

/-- Applying an injective ring equivalence entrywise preserves nonzeroness in `F₁ × F₁`. -/
theorem FurediVertex.map_pair_ne_zero {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    {p : F₁ × F₁} (hp : p ≠ 0) : (e p.1, e p.2) ≠ (0 : F₂ × F₂) := by
  intro h0
  apply hp
  ext
  · exact e.injective (by simpa using congrArg Prod.fst h0)
  · exact e.injective (by simpa using congrArg Prod.snd h0)

/-- Equivalence `FurediVertex F₁ H₁ ≃ FurediVertex F₂ H₂` induced by a field isomorphism
`e : F₁ ≃+* F₂` mapping `H₁` onto `H₂`. -/
def furediVertexEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] {H₁ : Subgroup F₁ˣ}
    {H₂ : Subgroup F₂ˣ} (e : F₁ ≃+* F₂)
    (he : ∀ u : F₁ˣ, u ∈ H₁ ↔ Units.mapEquiv e.toMulEquiv u ∈ H₂) :
    FurediVertex F₁ H₁ ≃ FurediVertex F₂ H₂ where
  toFun := Quotient.lift
    (fun p ↦ FurediVertex.mk (e p.1.1, e p.1.2) (FurediVertex.map_pair_ne_zero e p.2))
    (fun p₁ p₂ ⟨h, ha, hb⟩ ↦ by
      rw [FurediVertex.mk_eq_mk_iff]
      refine ⟨⟨Units.mapEquiv e.toMulEquiv h.1, (he h.1).mp h.2⟩, ?_, ?_⟩
      · simp [ha]
      · simp [hb])
  invFun := Quotient.lift
    (fun p ↦ FurediVertex.mk (e.symm p.1.1, e.symm p.1.2)
      (FurediVertex.map_pair_ne_zero e.symm p.2))
    (fun p₁ p₂ ⟨h, ha, hb⟩ ↦ by
      rw [FurediVertex.mk_eq_mk_iff]
      have hmem : Units.mapEquiv e.symm.toMulEquiv h.1 ∈ H₁ := by
        rw [he]
        have hid : Units.mapEquiv e.toMulEquiv (Units.mapEquiv e.symm.toMulEquiv h.1) = h.1 := by
          ext
          exact e.apply_symm_apply _
        exact hid.symm ▸ h.2
      refine ⟨⟨Units.mapEquiv e.symm.toMulEquiv h.1, hmem⟩, ?_, ?_⟩
      · simp [ha]
      · simp [hb])
  left_inv v := by
    induction v using FurediVertex.ind with | hmk p hp =>
    change FurediVertex.mk (e.symm (e p.1), e.symm (e p.2)) _ = FurediVertex.mk p hp
    simp only [RingEquiv.symm_apply_apply, Prod.mk.eta]
  right_inv v := by
    induction v using FurediVertex.ind with | hmk p hp =>
    change FurediVertex.mk (e (e.symm p.1), e (e.symm p.2)) _ = FurediVertex.mk p hp
    simp only [RingEquiv.apply_symm_apply, Prod.mk.eta]

@[simp, grind =]
theorem furediVertexEquiv_mk {F₁ F₂ : Type*} [Field F₁] [Field F₂] {H₁ : Subgroup F₁ˣ}
    {H₂ : Subgroup F₂ˣ} (e : F₁ ≃+* F₂)
    (he : ∀ u : F₁ˣ, u ∈ H₁ ↔ Units.mapEquiv e.toMulEquiv u ∈ H₂)
    (p : F₁ × F₁) (hp : p ≠ 0) :
    furediVertexEquiv e he (FurediVertex.mk p hp) =
      FurediVertex.mk (e p.1, e p.2) (FurediVertex.map_pair_ne_zero e hp) := by
  rw [furediVertexEquiv]
  rfl

@[simp, grind =]
theorem furediVertexEquiv_symm_mk {F₁ F₂ : Type*} [Field F₁] [Field F₂] {H₁ : Subgroup F₁ˣ}
    {H₂ : Subgroup F₂ˣ} (e : F₁ ≃+* F₂)
    (he : ∀ u : F₁ˣ, u ∈ H₁ ↔ Units.mapEquiv e.toMulEquiv u ∈ H₂)
    (p : F₂ × F₂) (hp : p ≠ 0) :
    (furediVertexEquiv e he).symm (FurediVertex.mk p hp) =
      FurediVertex.mk (e.symm p.1, e.symm p.2) (FurediVertex.map_pair_ne_zero e.symm hp) := by
  rw [furediVertexEquiv]
  rfl

/-- Graph isomorphism `furediSubgroupGraph F₁ H₁ ≃g furediSubgroupGraph F₂ H₂` induced by a field
isomorphism `e : F₁ ≃+* F₂` mapping `H₁` onto `H₂`. -/
def furediSubgroupGraphCongr {F₁ F₂ : Type*} [Field F₁] [Field F₂] {H₁ : Subgroup F₁ˣ}
    {H₂ : Subgroup F₂ˣ} (e : F₁ ≃+* F₂)
    (he : ∀ u : F₁ˣ, u ∈ H₁ ↔ Units.mapEquiv e.toMulEquiv u ∈ H₂) :
    furediSubgroupGraph F₁ H₁ ≃g furediSubgroupGraph F₂ H₂ where
  toEquiv := furediVertexEquiv e he
  map_rel_iff' {u v} := by
    induction u using FurediVertex.ind with | hmk p hp =>
    induction v using FurediVertex.ind with | hmk q hq =>
    simp only [furediSubgroupGraph_adj]
    refine and_congr (not_congr ((furediVertexEquiv e he).injective.eq_iff)) ?_
    simp only [furediVertexEquiv_mk, furediRawAdj_mk]
    have hmap : e p.1 * e q.1 + e p.2 * e q.2 = e (p.1 * q.1 + p.2 * q.2) := by simp
    rw [hmap]
    constructor
    · rintro ⟨w, hw, hew⟩
      have hw1 : Units.mapEquiv e.symm.toMulEquiv w ∈ H₁ := by
        rw [he]
        have hid : Units.mapEquiv e.toMulEquiv (Units.mapEquiv e.symm.toMulEquiv w) = w := by
          ext
          exact e.apply_symm_apply _
        exact hid.symm ▸ hw
      refine ⟨Units.mapEquiv e.symm.toMulEquiv w, hw1, ?_⟩
      simpa using (congrArg e.symm hew).trans (e.symm_apply_apply _)
    · rintro ⟨u₀, hu₀, hu₀_eq⟩
      exact ⟨Units.mapEquiv e.toMulEquiv u₀, (he u₀).mp hu₀, by simp [← hu₀_eq]⟩

@[simp, grind =]
theorem furediSubgroupGraphCongr_apply_mk {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {H₁ : Subgroup F₁ˣ} {H₂ : Subgroup F₂ˣ} (e : F₁ ≃+* F₂)
    (he : ∀ u : F₁ˣ, u ∈ H₁ ↔ Units.mapEquiv e.toMulEquiv u ∈ H₂)
    (p : F₁ × F₁) (hp : p ≠ 0) :
    furediSubgroupGraphCongr e he (FurediVertex.mk p hp) =
      FurediVertex.mk (e p.1, e p.2) (FurediVertex.map_pair_ne_zero e hp) := by
  rw [furediSubgroupGraphCongr]
  exact furediVertexEquiv_mk e he p hp

/-- Uniqueness of $G(q, t)$ up to graph isomorphism: for any finite field `F` of cardinality `q`
(`hq : IsPrimePow q`) and any subgroup `H : Subgroup Fˣ` of cardinality `t`,
`furediSubgroupGraph F H` is isomorphic to `furediGraph q hq t`. -/
theorem nonempty_iso_furediGraph {F : Type*} [Field F] [Fintype F] {H : Subgroup Fˣ} {q t : ℕ}
    (hq : IsPrimePow q) (hF : Fintype.card F = q) (hH : Nat.card H = t) :
    Nonempty (furediSubgroupGraph F H ≃g furediGraph q hq t) := by
  have hH_eq : H = unitsPowKerSubgroup F t := eq_unitsPowKerSubgroup_of_card_eq hH
  subst hH_eq
  let e : F ≃+* GaloisFieldOfPrimePow q hq :=
    FiniteField.ringEquivOfCardEq (hF.trans (card_galoisFieldOfPrimePow q hq).symm)
  refine ⟨furediSubgroupGraphCongr e fun u ↦ ?_⟩
  simp only [mem_unitsPowKerSubgroup_iff, ← map_pow]
  exact ⟨fun h ↦ by rw [h, map_one],
    fun h ↦ (Units.mapEquiv e.toMulEquiv).injective (h.trans (map_one _).symm)⟩

end CanonicalGraph

/-! ### 3. Vertex Count, Affine Lines, Exact Vertex Degrees, and Edge Lower Bound -/

section CountingAndDegrees

/-- Orbit-counting identity `Nat.card H * Fintype.card (FurediVertex F H) = Fintype.card F ^ 2 - 1`
for any finite field `F` and subgroup `H : Subgroup Fˣ`. -/
theorem natCard_mul_card_furediVertex {F : Type*} [Field F] [Fintype F] (H : Subgroup Fˣ) :
    Nat.card H * Fintype.card (FurediVertex F H) = Fintype.card F ^ 2 - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let S := { p : F × F // p ≠ 0 }
  have hS_card : Fintype.card S = Fintype.card F ^ 2 - 1 := by
    have h0 : Fintype.card { p : F × F // p = 0 } = 1 :=
      @Fintype.card_unique { p : F × F // p = 0 } ⟨⟨0, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩ _
    rw [Fintype.card_subtype_compl, Fintype.card_prod, h0, sq]
  let π : S → FurediVertex F H := Quotient.mk (furediSetoid F H)
  have hfiber : ∀ v : FurediVertex F H, #(Finset.univ.filter fun p : S ↦ π p = v) = Nat.card H := by
    intro v
    obtain ⟨p₀, hp₀, rfl⟩ := FurediVertex.exists_rep v
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine (Fintype.card_congr (α := H)
      (β := Finset.univ.filter fun p : S ↦ π p = FurediVertex.mk p₀ hp₀)
      { toFun := fun (h : H) ↦
          ⟨⟨(((h : Fˣ) : F) * p₀.1, ((h : Fˣ) : F) * p₀.2), fun h0 ↦ hp₀ (by
              have h1 : ((h : Fˣ) : F) * p₀.1 = 0 := congrArg Prod.fst h0
              have h2 : ((h : Fˣ) : F) * p₀.2 = 0 := congrArg Prod.snd h0
              exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (Units.ne_zero (h : Fˣ)))
                ((mul_eq_zero.mp h2).resolve_left (Units.ne_zero (h : Fˣ))))⟩,
            mem_filter.mpr ⟨mem_univ _, FurediVertex.mk_smul_eq hp₀ h.2⟩⟩
        invFun := fun q ↦ by
          have hrel : ∃ h : H, q.1.1.1 = ((h : Fˣ) : F) * p₀.1 ∧ q.1.1.2 = ((h : Fˣ) : F) * p₀.2 :=
            (FurediVertex.mk_eq_mk_iff q.1.2 hp₀).mp (mem_filter.mp q.2).2
          exact hrel.choose
        left_inv := fun h ↦ by
          have hrel :
              ∃ h' : H, ((h : Fˣ) : F) * p₀.1 = ((h' : Fˣ) : F) * p₀.1 ∧
                ((h : Fˣ) : F) * p₀.2 = ((h' : Fˣ) : F) * p₀.2 :=
            ⟨h, rfl, rfl⟩
          rcases hrel.choose_spec with ⟨h1, h2⟩
          have hp_or : p₀.1 ≠ 0 ∨ p₀.2 ≠ 0 := by
            by_contra hboth
            push Not at hboth
            exact hp₀ (Prod.ext hboth.1 hboth.2)
          have hval : ((hrel.choose : Fˣ) : F) = ((h : Fˣ) : F) := by
            rcases hp_or with hp1 | hp2
            · exact mul_right_cancel₀ hp1 h1.symm
            · exact mul_right_cancel₀ hp2 h2.symm
          ext1
          exact Units.ext hval
        right_inv := fun q ↦ by
          have hrel : ∃ h : H, q.1.1.1 = ((h : Fˣ) : F) * p₀.1 ∧ q.1.1.2 = ((h : Fˣ) : F) * p₀.2 :=
            (FurediVertex.mk_eq_mk_iff q.1.2 hp₀).mp (mem_filter.mp q.2).2
          rcases hrel.choose_spec with ⟨h1, h2⟩
          ext1
          ext1
          exact Prod.ext h1.symm h2.symm }).symm
  have hsum :
      Fintype.card S = ∑ v : FurediVertex F H, #(Finset.univ.filter fun p : S ↦ π p = v) := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun p _ ↦ mem_univ (π p)
  rw [← hS_card, hsum]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Number of vertices `(Fintype.card F ^ 2 - 1) / Nat.card H` in `FurediVertex F H`. -/
theorem card_furediVertex {F : Type*} [Field F] [Fintype F] (H : Subgroup Fˣ) :
    Fintype.card (FurediVertex F H) = (Fintype.card F ^ 2 - 1) / Nat.card H := by
  have _ : Finite H := inferInstance
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [← natCard_mul_card_furediVertex H, Nat.mul_div_cancel_left _ hpos]

/-- Exact product formula `t * Fintype.card (FurediQTVertex q hq t) = q ^ 2 - 1` when
`t ∣ q - 1`. -/
theorem mul_card_furediQTVertex {q t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    t * Fintype.card (FurediQTVertex q hq t) = q ^ 2 - 1 := by
  have h := natCard_mul_card_furediVertex
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)
  rw [natCard_unitsPowKerSubgroup (by simpa using ht), card_galoisFieldOfPrimePow] at h
  exact h

/-- Number of vertices `(q ^ 2 - 1) / t` in $G(q, t)$ when `hq : IsPrimePow q` and `t ∣ q - 1`. -/
theorem card_furediQTVertex {q t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    Fintype.card (FurediQTVertex q hq t) = (q ^ 2 - 1) / t := by
  have hpos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  rw [← mul_card_furediQTVertex hq ht, Nat.mul_div_cancel_left _ hpos]

/-- Every point `xy : F × F` on an affine line `p.1 * xy.1 + p.2 * xy.2 = c` with `c ≠ 0` is
nonzero. -/
theorem ne_zero_of_mem_furediAffineLine {F : Type*} [Field F] {p xy : F × F} {c : F} (hc : c ≠ 0)
    (hxy : p.1 * xy.1 + p.2 * xy.2 = c) : xy ≠ 0 := by
  rintro rfl
  simp only [Prod.fst_zero, mul_zero, Prod.snd_zero, add_zero] at hxy
  exact hc hxy.symm

private noncomputable def furediAffineLineEquiv {F : Type*} [Field F] {p : F × F} (hp : p ≠ 0)
    (c : F) :
    F ≃ { xy : F × F // p.1 * xy.1 + p.2 * xy.2 = c } := by
  classical
  exact if hp1 : p.1 ≠ 0 then
    { toFun := fun y ↦ ⟨((c - p.2 * y) / p.1, y), by rw [mul_div_cancel₀ _ hp1]; ring⟩
      invFun := fun xy ↦ xy.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        ext1
        refine Prod.ext ?_ rfl
        dsimp only
        have hx : p.1 * x = c - p.2 * y := eq_sub_of_add_eq hxy
        rw [← hx, mul_div_cancel_left₀ x hp1] }
  else
    have hp2 : p.2 ≠ 0 := fun hp2 ↦ hp (Prod.ext (not_not.mp hp1) hp2)
    { toFun := fun x ↦ ⟨(x, (c - p.1 * x) / p.2), by rw [mul_div_cancel₀ _ hp2]; ring⟩
      invFun := fun xy ↦ xy.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        ext1
        refine Prod.ext rfl ?_
        dsimp only
        have hy : p.2 * y = c - p.1 * x := eq_sub_of_add_eq' hxy
        rw [← hy, mul_div_cancel_left₀ y hp2] }

/-- For any nonzero `p : F × F` and any `c : F`, the affine line
`{ xy : F × F // p.1 * xy.1 + p.2 * xy.2 = c }` has cardinality `Nat.card F`. -/
theorem natCard_furediAffineLine {F : Type*} [Field F] {p : F × F} (hp : p ≠ 0) (c : F) :
    Nat.card { xy : F × F // p.1 * xy.1 + p.2 * xy.2 = c } = Nat.card F :=
  Nat.card_congr (furediAffineLineEquiv hp c).symm

/-- Over a `[Fintype F]`, the affine line `p.1 * xy.1 + p.2 * xy.2 = c` (`p ≠ 0`) contains exactly
`Fintype.card F` points. -/
theorem card_furediAffineLine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : F × F} (hp : p ≠ 0) (c : F) :
    #(Finset.univ.filter fun xy : F × F ↦ p.1 * xy.1 + p.2 * xy.2 = c) = Fintype.card F := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (furediAffineLineEquiv hp c).symm

/-- Distinct points on an affine line `p.1 * xy.1 + p.2 * xy.2 = c` (`c ≠ 0`) map to distinct
classes in `FurediVertex F H`. -/
theorem injOn_mk_furediAffineLine {F : Type*} [Field F] (H : Subgroup Fˣ) {p : F × F} {c : F}
    (hc : c ≠ 0) {xy₁ xy₂ : F × F}
    (h₁ : p.1 * xy₁.1 + p.2 * xy₁.2 = c) (h₂ : p.1 * xy₂.1 + p.2 * xy₂.2 = c)
    (heq : FurediVertex.mk (H := H) xy₁ (ne_zero_of_mem_furediAffineLine hc h₁) =
      FurediVertex.mk xy₂ (ne_zero_of_mem_furediAffineLine hc h₂)) :
    xy₁ = xy₂ := by
  obtain ⟨h, hx, hy⟩ := (FurediVertex.mk_eq_mk_iff _ _).mp heq
  have hc_eq : ((h : Fˣ) : F) * c = c := by
    calc
      ((h : Fˣ) : F) * c = ((h : Fˣ) : F) * (p.1 * xy₂.1 + p.2 * xy₂.2) := by rw [h₂]
      _ = p.1 * (((h : Fˣ) : F) * xy₂.1) + p.2 * (((h : Fˣ) : F) * xy₂.2) := by ring
      _ = p.1 * xy₁.1 + p.2 * xy₁.2 := by rw [← hx, ← hy]
      _ = c := h₁
  have hh1 : ((h : Fˣ) : F) = 1 := mul_right_cancel₀ hc (hc_eq.trans (one_mul c).symm)
  rw [hh1, one_mul] at hx hy
  exact Prod.ext hx hy

private noncomputable def rawAdjNormalizedRep {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p : F × F} (hp : p ≠ 0)
    (v : { v : FurediVertex F H // furediRawAdj H (FurediVertex.mk p hp) v }) :
    { xy : F × F // p.1 * xy.1 + p.2 * xy.2 = 1 } :=
  let q := (FurediVertex.exists_rep v.1).choose
  let hq_ne : q ≠ 0 := (FurediVertex.exists_rep v.1).choose_spec.choose
  let hq_eq : FurediVertex.mk q hq_ne = v.1 :=
    (FurediVertex.exists_rep v.1).choose_spec.choose_spec
  let hmem : memUnitsSubgroup H (p.1 * q.1 + p.2 * q.2) := by
    have hv := v.2
    rwa [← hq_eq, furediRawAdj_mk] at hv
  let u : Fˣ := hmem.choose
  ⟨(((u⁻¹ : Fˣ) : F) * q.1, ((u⁻¹ : Fˣ) : F) * q.2), by
    have hu_eq : (u : F) = p.1 * q.1 + p.2 * q.2 := hmem.choose_spec.2
    have hcalc :
        p.1 * (((u⁻¹ : Fˣ) : F) * q.1) + p.2 * (((u⁻¹ : Fˣ) : F) * q.2) =
          ((u⁻¹ : Fˣ) : F) * (p.1 * q.1 + p.2 * q.2) := by ring
    rw [hcalc, ← hu_eq, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero u)]⟩

private lemma mk_rawAdjNormalizedRep_eq {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p : F × F} (hp : p ≠ 0)
    (v : { v : FurediVertex F H // furediRawAdj H (FurediVertex.mk p hp) v }) :
    FurediVertex.mk (H := H) (rawAdjNormalizedRep H hp v).1
        (ne_zero_of_mem_furediAffineLine one_ne_zero (rawAdjNormalizedRep H hp v).2) =
      v.1 := by
  dsimp only [rawAdjNormalizedRep]
  let q := (FurediVertex.exists_rep v.1).choose
  have hq_ne : q ≠ 0 := (FurediVertex.exists_rep v.1).choose_spec.choose
  have hq_eq : FurediVertex.mk q hq_ne = v.1 :=
    (FurediVertex.exists_rep v.1).choose_spec.choose_spec
  have hmem : memUnitsSubgroup H (p.1 * q.1 + p.2 * q.2) := by
    have hv := v.2
    rwa [← hq_eq, furediRawAdj_mk] at hv
  exact (FurediVertex.mk_smul_eq hq_ne (H.inv_mem hmem.choose_spec.1)).trans hq_eq

private noncomputable def rawAdjEquivAffineLine {F : Type*} [Field F] (H : Subgroup Fˣ)
    {p : F × F} (hp : p ≠ 0) :
    { xy : F × F // p.1 * xy.1 + p.2 * xy.2 = 1 } ≃
      { v : FurediVertex F H // furediRawAdj H (FurediVertex.mk p hp) v } where
  toFun xy :=
    ⟨FurediVertex.mk xy.1 (ne_zero_of_mem_furediAffineLine one_ne_zero xy.2), by
      rw [furediRawAdj_mk, xy.2]
      exact one_memUnitsSubgroup H⟩
  invFun := rawAdjNormalizedRep H hp
  left_inv xy := by
    ext1
    exact injOn_mk_furediAffineLine H one_ne_zero (rawAdjNormalizedRep H hp _).2 xy.2
      (mk_rawAdjNormalizedRep_eq H hp _)
  right_inv v := by
    ext1
    exact mk_rawAdjNormalizedRep_eq H hp v

/-- For every vertex `u : FurediVertex F H`, exactly `Fintype.card F` vertices `v` satisfy the raw
incidence relation `furediRawAdj H u v`. -/
theorem card_filter_furediRawAdj {F : Type*} [Field F] [Fintype F] (H : Subgroup Fˣ)
    (u : FurediVertex F H) [DecidablePred (furediRawAdj H u)] :
    #(Finset.univ.filter (furediRawAdj H u)) = Fintype.card F := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  induction u using FurediVertex.ind with | hmk p hp =>
  exact Nat.card_congr ((furediAffineLineEquiv hp 1).trans (rawAdjEquivAffineLine H hp)).symm

private lemma degree_furediSubgroupGraph_eq_ite {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) (u : FurediVertex F H) [Decidable (furediRawAdj H u u)] :
    (furediSubgroupGraph F H).degree u =
      if furediRawAdj H u u then Fintype.card F - 1 else Fintype.card F := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hnb : (furediSubgroupGraph F H).neighborFinset u =
      (Finset.univ.filter (furediRawAdj H u)).erase u := by
    ext v
    simp only [mem_neighborFinset, furediSubgroupGraph_adj, mem_erase, mem_filter, mem_univ,
      true_and, ne_comm]
  rw [hnb]
  split_ifs with huu
  · have hmem : u ∈ Finset.univ.filter (furediRawAdj H u) := mem_filter.mpr ⟨mem_univ _, huu⟩
    rw [Finset.card_erase_of_mem hmem, card_filter_furediRawAdj]
  · have hnot : u ∉ Finset.univ.filter (furediRawAdj H u) :=
      fun h ↦ huu (mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hnot, card_filter_furediRawAdj]

/-- Exact vertex-degree criterion in `furediSubgroupGraph F H`:
`⟨p.1, p.2⟩` has degree `Fintype.card F - 1` if and only if `p.1 ^ 2 + p.2 ^ 2 ∈ H`. -/
theorem degree_furediSubgroupGraph_mk_eq_card_sub_one_iff {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) {p : F × F} (hp : p ≠ 0) :
    (furediSubgroupGraph F H).degree (FurediVertex.mk p hp) = Fintype.card F - 1 ↔
      memUnitsSubgroup H (p.1 ^ 2 + p.2 ^ 2) := by
  classical
  rw [degree_furediSubgroupGraph_eq_ite H (FurediVertex.mk p hp), furediRawAdj_mk, ← sq, ← sq]
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  split_ifs with h
  · simp only [h]
  · simp only [h, iff_false]
    omega

/-- Complementary vertex-degree criterion in `furediSubgroupGraph F H`:
`⟨p.1, p.2⟩` has degree `Fintype.card F` if and only if `p.1 ^ 2 + p.2 ^ 2 ∉ H`. -/
theorem degree_furediSubgroupGraph_mk_eq_card_iff {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) {p : F × F} (hp : p ≠ 0) :
    (furediSubgroupGraph F H).degree (FurediVertex.mk p hp) = Fintype.card F ↔
      ¬ memUnitsSubgroup H (p.1 ^ 2 + p.2 ^ 2) := by
  classical
  rw [degree_furediSubgroupGraph_eq_ite H (FurediVertex.mk p hp), furediRawAdj_mk, ← sq, ← sq]
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    omega
  · simp only [h, not_false_eq_true]

/-- Every vertex of `furediSubgroupGraph F H` has degree either `Fintype.card F` or
`Fintype.card F - 1`. -/
theorem degree_furediSubgroupGraph_eq_or {F : Type*} [Field F] [Fintype F] (H : Subgroup Fˣ)
    (v : FurediVertex F H) :
    (furediSubgroupGraph F H).degree v = Fintype.card F ∨
      (furediSubgroupGraph F H).degree v = Fintype.card F - 1 := by
  classical
  rw [degree_furediSubgroupGraph_eq_ite H v]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Minimum degree bound `Fintype.card F - 1 ≤ degree v` on `furediSubgroupGraph F H`. -/
theorem card_sub_one_le_degree_furediSubgroupGraph {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) (v : FurediVertex F H) :
    Fintype.card F - 1 ≤ (furediSubgroupGraph F H).degree v := by
  rcases degree_furediSubgroupGraph_eq_or H v with h | h <;> omega

/-- Maximum degree bound `degree v ≤ Fintype.card F` on `furediSubgroupGraph F H`. -/
theorem degree_furediSubgroupGraph_le_card {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) (v : FurediVertex F H) :
    (furediSubgroupGraph F H).degree v ≤ Fintype.card F := by
  rcases degree_furediSubgroupGraph_eq_or H v with h | h <;> omega

/-- Every vertex of $G(q, t)$ has degree either `q` or `q - 1`. -/
theorem degree_furediGraph_eq_or {q : ℕ} (hq : IsPrimePow q) (t : ℕ)
    (v : FurediQTVertex q hq t) :
    (furediGraph q hq t).degree v = q ∨ (furediGraph q hq t).degree v = q - 1 := by
  let v' :
      FurediVertex (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) := v
  have h := degree_furediSubgroupGraph_eq_or
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) v'
  rw [card_galoisFieldOfPrimePow] at h
  have hdeg :
      (furediGraph q hq t).degree v =
        (furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
          (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).degree v' := by
    rw [← (furediGraph q hq t).card_neighborSet_eq_degree v,
      ← (furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).card_neighborSet_eq_degree v']
    exact Fintype.card_congr (Equiv.refl _)
  rwa [hdeg]

/-- Clearing-denominators natural-number edge lower bound on `furediSubgroupGraph F H`:
`(Fintype.card F ^ 2 - 1) * (Fintype.card F - 1) ≤ 2 * Nat.card H * #edgeFinset`. -/
theorem le_two_mul_natCard_mul_card_edgeFinset_furediSubgroupGraph {F : Type*} [Field F]
    [Fintype F] (H : Subgroup Fˣ) :
    (Fintype.card F ^ 2 - 1) * (Fintype.card F - 1) ≤
      2 * Nat.card H * #(furediSubgroupGraph F H).edgeFinset := by
  have hsum :
      Fintype.card (FurediVertex F H) * (Fintype.card F - 1) ≤
        2 * #(furediSubgroupGraph F H).edgeFinset := by
    rw [← (furediSubgroupGraph F H).sum_degrees_eq_twice_card_edges]
    calc
      Fintype.card (FurediVertex F H) * (Fintype.card F - 1)
        = ∑ _v : FurediVertex F H, (Fintype.card F - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ v : FurediVertex F H, (furediSubgroupGraph F H).degree v :=
            Finset.sum_le_sum fun v _ ↦ card_sub_one_le_degree_furediSubgroupGraph H v
  calc
    (Fintype.card F ^ 2 - 1) * (Fintype.card F - 1)
      = Nat.card H * (Fintype.card (FurediVertex F H) * (Fintype.card F - 1)) := by
          rw [← mul_assoc, natCard_mul_card_furediVertex]
    _ ≤ Nat.card H * (2 * #(furediSubgroupGraph F H).edgeFinset) :=
          Nat.mul_le_mul_left (Nat.card H) hsum
    _ = 2 * Nat.card H * #(furediSubgroupGraph F H).edgeFinset := by ring

/-- Natural-number edge lower bound
`(q ^ 2 - 1) * (q - 1) ≤ 2 * t * #(furediGraph q hq t).edgeFinset` when `hq : IsPrimePow q` and
`t ∣ q - 1`. -/
theorem le_two_mul_mul_card_edgeFinset_furediGraph {q t : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) :
    (q ^ 2 - 1) * (q - 1) ≤ 2 * t * #(furediGraph q hq t).edgeFinset := by
  have h := le_two_mul_natCard_mul_card_edgeFinset_furediSubgroupGraph
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)
  rw [card_galoisFieldOfPrimePow, natCard_unitsPowKerSubgroup (by simpa using ht)] at h
  have hedge :
      #(furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
          (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).edgeFinset =
        #(furediGraph q hq t).edgeFinset := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr (Equiv.refl _)
  rwa [← hedge]

/-- Real-number edge lower bound `((q : ℝ)^2 - 1) * ((q : ℝ) - 1) / (2 * t) ≤ #E(G(q, t))`
when `hq : IsPrimePow q` and `t ∣ q - 1`. -/
theorem div_le_card_edgeFinset_furediGraph {q t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    ((q : ℝ) ^ 2 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (#(furediGraph q hq t).edgeFinset : ℝ) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  have h2t_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  rw [div_le_iff₀ h2t_pos]
  have hnat : (((q ^ 2 - 1) * (q - 1) : ℕ) : ℝ) ≤
      ((2 * t * #(furediGraph q hq t).edgeFinset : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_mul_card_edgeFinset_furediGraph hq ht
  push_cast [hq1, hq2] at hnat
  linarith

end CountingAndDegrees

/-! ### 4. Common-Neighbor Ratio Injection, Theorem 1.1, and Concrete Benchmarks -/

section CommonNeighborsAndK2t

/-- If two distinct vertices `⟨p₁⟩ ≠ ⟨p₂⟩` in `FurediVertex F H` share a common raw neighbor, then
the $2 \times 2$ determinant `p₁.1 * p₂.2 - p₁.2 * p₂.1` is nonzero. -/
theorem det_ne_zero_of_common_furediRawAdj {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ : F × F} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hne : FurediVertex.mk (H := H) p₁ hp₁ ≠ FurediVertex.mk p₂ hp₂)
    {w : FurediVertex F H}
    (hw₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w)
    (hw₂ : furediRawAdj H (FurediVertex.mk p₂ hp₂) w) :
    p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 := by
  induction w using FurediVertex.ind with | hmk q hq =>
  rw [furediRawAdj_mk] at hw₁ hw₂
  intro hdet
  have hdiv : memUnitsSubgroup H ((p₁.1 * q.1 + p₁.2 * q.2) / (p₂.1 * q.1 + p₂.2 * q.2)) :=
    hw₁.div hw₂
  rcases hdiv with ⟨u, hu, hu_eq⟩
  have hq2_ne : p₂.1 * q.1 + p₂.2 * q.2 ≠ 0 := hw₂.ne_zero
  apply hne
  rw [FurediVertex.mk_eq_mk_iff]
  refine ⟨⟨u, hu⟩, ?_, ?_⟩
  · rw [hu_eq, div_mul_eq_mul_div, eq_div_iff hq2_ne]
    linear_combination q.2 * hdet
  · rw [hu_eq, div_mul_eq_mul_div, eq_div_iff hq2_ne]
    linear_combination -q.1 * hdet

/-- Unique linear-combination representation in `F × F` relative to a basis `(p₁, p₂)` with
nonzero determinant `p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0`. -/
theorem existsUnique_linear_combination_of_det_ne_zero {F : Type*} [Field F]
    {p₁ p₂ : F × F} (hdet : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0) (p₃ : F × F) :
    ∃! ab : F × F,
      ab.1 * p₁.1 + ab.2 * p₂.1 = p₃.1 ∧ ab.1 * p₁.2 + ab.2 * p₂.2 = p₃.2 := by
  let det : F := p₁.1 * p₂.2 - p₁.2 * p₂.1
  refine ⟨((p₃.1 * p₂.2 - p₃.2 * p₂.1) / det, (p₁.1 * p₃.2 - p₁.2 * p₃.1) / det), ⟨?_, ?_⟩, ?_⟩
  · dsimp only [det]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring
  · dsimp only [det]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    ext
    · dsimp [det]
      rw [eq_div_iff hdet]
      linear_combination p₂.2 * h1 - p₂.1 * h2
    · dsimp [det]
      rw [eq_div_iff hdet]
      linear_combination p₁.1 * h2 - p₁.2 * h1

/-- Scale-invariant dot-product ratio `(p₂ · q) / (p₁ · q)` on `w = ⟨q⟩ : FurediVertex F H`. -/
def commonRawAdjRatio {F : Type*} [Field F] (H : Subgroup Fˣ) (p₁ p₂ : F × F) :
    FurediVertex F H → F :=
  Quotient.lift
    (fun q : { q : F × F // q ≠ 0 } ↦
      (p₂.1 * q.1.1 + p₂.2 * q.1.2) / (p₁.1 * q.1.1 + p₁.2 * q.1.2))
    (fun q₁ q₂ ⟨h, hx, hy⟩ ↦ by
      simp only [hx, hy]
      have hnum :
          p₂.1 * (((h : Fˣ) : F) * q₂.1.1) + p₂.2 * (((h : Fˣ) : F) * q₂.1.2) =
            ((h : Fˣ) : F) * (p₂.1 * q₂.1.1 + p₂.2 * q₂.1.2) := by ring
      have hden :
          p₁.1 * (((h : Fˣ) : F) * q₂.1.1) + p₁.2 * (((h : Fˣ) : F) * q₂.1.2) =
            ((h : Fˣ) : F) * (p₁.1 * q₂.1.1 + p₁.2 * q₂.1.2) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (Units.ne_zero (h : Fˣ))])

@[simp, grind =]
theorem commonRawAdjRatio_mk {F : Type*} [Field F] (H : Subgroup Fˣ) (p₁ p₂ q : F × F)
    (hq : q ≠ 0) :
    commonRawAdjRatio H p₁ p₂ (FurediVertex.mk q hq) =
      (p₂.1 * q.1 + p₂.2 * q.2) / (p₁.1 * q.1 + p₁.2 * q.2) := by
  simp only [commonRawAdjRatio, FurediVertex.mk_def, Quotient.lift_mk]

/-- Whenever `w` is a common raw neighbor of `⟨p₁⟩` and `⟨p₂⟩`, the ratio
`commonRawAdjRatio H p₁ p₂ w` belongs to `memUnitsSubgroup H`. -/
theorem memUnitsSubgroup_commonRawAdjRatio {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ : F × F} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) {w : FurediVertex F H}
    (hw₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w)
    (hw₂ : furediRawAdj H (FurediVertex.mk p₂ hp₂) w) :
    memUnitsSubgroup H (commonRawAdjRatio H p₁ p₂ w) := by
  induction w using FurediVertex.ind with | hmk q hq =>
  rw [furediRawAdj_mk] at hw₁ hw₂
  rw [commonRawAdjRatio_mk]
  exact hw₂.div hw₁

/-- Injectivity of `commonRawAdjRatio H p₁ p₂` on common raw neighbors of two distinct vertices
`⟨p₁⟩ ≠ ⟨p₂⟩`. -/
theorem injOn_commonRawAdjRatio {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ : F × F} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hne : FurediVertex.mk (H := H) p₁ hp₁ ≠ FurediVertex.mk p₂ hp₂)
    {w₁ w₂ : FurediVertex F H}
    (hw₁₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w₁)
    (hw₁₂ : furediRawAdj H (FurediVertex.mk p₂ hp₂) w₁)
    (hw₂₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w₂)
    (hratio : commonRawAdjRatio H p₁ p₂ w₁ = commonRawAdjRatio H p₁ p₂ w₂) :
    w₁ = w₂ := by
  have hdet : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 :=
    det_ne_zero_of_common_furediRawAdj hp₁ hp₂ hne hw₁₁ hw₁₂
  induction w₁ using FurediVertex.ind with | hmk q₁ hq₁ =>
  induction w₂ using FurediVertex.ind with | hmk q₂ hq₂ =>
  rw [furediRawAdj_mk] at hw₁₁ hw₂₁
  rw [commonRawAdjRatio_mk, commonRawAdjRatio_mk] at hratio
  have h1_ne : p₁.1 * q₁.1 + p₁.2 * q₁.2 ≠ 0 := hw₁₁.ne_zero
  have h2_ne : p₁.1 * q₂.1 + p₁.2 * q₂.2 ≠ 0 := hw₂₁.ne_zero
  obtain ⟨u, hu, hu_eq⟩ := hw₁₁.div hw₂₁
  have hlin1 : p₁.1 * (q₁.1 - (u : F) * q₂.1) + p₁.2 * (q₁.2 - (u : F) * q₂.2) = 0 := by
    rw [hu_eq]
    field_simp
    ring
  have hlin2 : p₂.1 * (q₁.1 - (u : F) * q₂.1) + p₂.2 * (q₁.2 - (u : F) * q₂.2) = 0 := by
    have hcross :
        (p₂.1 * q₁.1 + p₂.2 * q₁.2) * (p₁.1 * q₂.1 + p₁.2 * q₂.2) =
          (p₂.1 * q₂.1 + p₂.2 * q₂.2) * (p₁.1 * q₁.1 + p₁.2 * q₁.2) :=
      (div_eq_div_iff h1_ne h2_ne).mp hratio
    rw [hu_eq]
    field_simp
    linear_combination hcross
  rw [FurediVertex.mk_eq_mk_iff]
  refine ⟨⟨u, hu⟩, ?_, ?_⟩
  · have hd1 : (p₁.1 * p₂.2 - p₁.2 * p₂.1) * (q₁.1 - (u : F) * q₂.1) = 0 := by
      linear_combination p₂.2 * hlin1 - p₁.2 * hlin2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hdet)
  · have hd2 : (p₁.1 * p₂.2 - p₁.2 * p₂.1) * (q₁.2 - (u : F) * q₂.2) = 0 := by
      linear_combination p₁.1 * hlin2 - p₂.1 * hlin1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hdet)

/-- Affine linearity of `commonRawAdjRatio`: if `p₃ = α • p₁ + β • p₂` and `furediRawAdj H ⟨p₁⟩ w`
holds, then `commonRawAdjRatio H p₁ p₃ w = α + β * commonRawAdjRatio H p₁ p₂ w`. -/
theorem commonRawAdjRatio_linear_combination {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ p₃ : F × F} (hp₁ : p₁ ≠ 0) {α β : F}
    (hp₃₁ : α * p₁.1 + β * p₂.1 = p₃.1) (hp₃₂ : α * p₁.2 + β * p₂.2 = p₃.2)
    {w : FurediVertex F H} (hw₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w) :
    commonRawAdjRatio H p₁ p₃ w = α + β * commonRawAdjRatio H p₁ p₂ w := by
  induction w using FurediVertex.ind with | hmk q hq =>
  rw [furediRawAdj_mk] at hw₁
  have hden : p₁.1 * q.1 + p₁.2 * q.2 ≠ 0 := hw₁.ne_zero
  rw [commonRawAdjRatio_mk, commonRawAdjRatio_mk, ← hp₃₁, ← hp₃₂]
  field_simp
  ring

/-- If `p₃ = α • p₁ + β • p₂` (`p₃ ≠ 0`) and `w` is a common raw neighbor of `⟨p₁⟩` and `⟨p₃⟩`,
then `α + β * commonRawAdjRatio H p₁ p₂ w` belongs to `memUnitsSubgroup H`. -/
theorem memUnitsSubgroup_add_mul_commonRawAdjRatio {F : Type*} [Field F] {H : Subgroup Fˣ}
    {p₁ p₂ p₃ : F × F} (hp₁ : p₁ ≠ 0) (hp₃ : p₃ ≠ 0) {α β : F}
    (hp₃₁ : α * p₁.1 + β * p₂.1 = p₃.1) (hp₃₂ : α * p₁.2 + β * p₂.2 = p₃.2)
    {w : FurediVertex F H}
    (hw₁ : furediRawAdj H (FurediVertex.mk p₁ hp₁) w)
    (hw₃ : furediRawAdj H (FurediVertex.mk p₃ hp₃) w) :
    memUnitsSubgroup H (α + β * commonRawAdjRatio H p₁ p₂ w) := by
  rw [← commonRawAdjRatio_linear_combination hp₁ hp₃₁ hp₃₂ hw₁]
  exact memUnitsSubgroup_commonRawAdjRatio hp₁ hp₃ hw₁ hw₃

private lemma inject_commonRawAdj_into_H {F : Type*} [Field F] {H : Subgroup Fˣ}
    {u₁ u₂ : FurediVertex F H} (hne : u₁ ≠ u₂) :
    ∃ f : { w : FurediVertex F H // furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w } → H,
      Function.Injective f := by
  induction u₁ using FurediVertex.ind with | hmk p₁ hp₁ =>
  induction u₂ using FurediVertex.ind with | hmk p₂ hp₂ =>
  refine ⟨fun w ↦
    let hm := memUnitsSubgroup_commonRawAdjRatio hp₁ hp₂ w.2.1 w.2.2
    ⟨hm.choose, hm.choose_spec.1⟩, fun w₁ w₂ heq ↦ ?_⟩
  have hm₁ := memUnitsSubgroup_commonRawAdjRatio hp₁ hp₂ w₁.2.1 w₁.2.2
  have hm₂ := memUnitsSubgroup_commonRawAdjRatio hp₁ hp₂ w₂.2.1 w₂.2.2
  have hval : ((hm₁.choose : Fˣ) : F) = ((hm₂.choose : Fˣ) : F) :=
    congrArg (fun h : H ↦ ((h : Fˣ) : F)) heq
  have hratio : commonRawAdjRatio H p₁ p₂ w₁.1 = commonRawAdjRatio H p₁ p₂ w₂.1 :=
    hm₁.choose_spec.2.symm.trans (hval.trans hm₂.choose_spec.2)
  ext1
  exact injOn_commonRawAdjRatio hp₁ hp₂ hne w₁.2.1 w₁.2.2 w₂.2.1 hratio

/-- Any two distinct vertices `u₁ ≠ u₂` of `FurediVertex F H` (`[Finite H]`) have at most
`Nat.card H` common raw neighbors. -/
theorem natCard_commonRawAdj_le {F : Type*} [Field F] {H : Subgroup Fˣ} [Finite H]
    {u₁ u₂ : FurediVertex F H} (hne : u₁ ≠ u₂) :
    Nat.card { w : FurediVertex F H // furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w } ≤
      Nat.card H := by
  obtain ⟨f, hf⟩ := inject_commonRawAdj_into_H hne
  exact Nat.card_le_card_of_injective f hf

/-- For any field `F` and finite subgroup `H : Subgroup Fˣ` with `Nat.card H = t`,
`furediSubgroupGraph F H` is $K_{2, t + 1}$-free. -/
theorem free_completeBipartiteGraph_two_furediSubgroupGraph {F : Type*} [Field F]
    {H : Subgroup Fˣ} [Finite H] {t : ℕ} (hH : Nat.card H = t) :
    (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free (furediSubgroupGraph F H) := by
  rintro ⟨c⟩
  have hne01 : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin (t + 1)) ≠ Sum.inl 1 := by
    intro h
    injection h with h01
    exact Fin.zero_ne_one h01
  have hne : c (Sum.inl 0) ≠ c (Sum.inl 1) := fun h ↦ hne01 (c.injective h)
  obtain ⟨f, hf⟩ := inject_commonRawAdj_into_H hne
  let g : Fin (t + 1) → { w : FurediVertex F H //
      furediRawAdj H (c (Sum.inl 0)) w ∧ furediRawAdj H (c (Sum.inl 1)) w } :=
    fun j ↦
      ⟨c (Sum.inr j),
        (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2,
        (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ hj ↦
    Sum.inr_injective (c.injective (congrArg Subtype.val hj))
  have hle : Nat.card (Fin (t + 1)) ≤ Nat.card H :=
    Nat.card_le_card_of_injective (f ∘ g) (hf.comp hg_inj)
  rw [Nat.card_fin, hH] at hle
  omega

/-- For every prime power `q` and every `t ∣ q - 1`, Füredi's graph $G(q, t)$ is
$K_{2, t + 1}$-free. -/
theorem free_completeBipartiteGraph_two_furediGraph {q t : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) :
    (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free (furediGraph q hq t) :=
  free_completeBipartiteGraph_two_furediSubgroupGraph
    (natCard_unitsPowKerSubgroup (by simpa using ht))

/-! ### 5. Concrete Intended-Domain Benchmark (`q = 5, t = 2`) -/

/-- The graph $G(5, 2)$ over $\mathrm{GF}(5)$ with quadratic-residue subgroup of order `2` has
`(5^2 - 1) / 2 = 12` vertices. -/
theorem card_furediQTVertex_five_two :
    Fintype.card (FurediQTVertex 5 (Nat.Prime.isPrimePow (by decide)) 2) = 12 := by
  rw [card_furediQTVertex (Nat.Prime.isPrimePow (by decide)) (by decide)]
  decide

/-- The graph $G(5, 2)$ has at least `24` edges. -/
theorem twenty_four_le_card_edgeFinset_furediGraph_five_two :
    24 ≤ #(furediGraph 5 (Nat.Prime.isPrimePow (by decide)) 2).edgeFinset := by
  have h := le_two_mul_mul_card_edgeFinset_furediGraph
    (q := 5) (t := 2) (Nat.Prime.isPrimePow (by decide)) (by decide)
  omega

/-- The `12`-vertex graph $G(5, 2)$ is $K_{2, 3}$-free. -/
theorem free_completeBipartiteGraph_two_three_furediGraph_five_two :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free
      (furediGraph 5 (Nat.Prime.isPrimePow (by decide)) 2) :=
  free_completeBipartiteGraph_two_furediGraph (Nat.Prime.isPrimePow (by decide)) (by decide)

end CommonNeighborsAndK2t

end Papers.arxiv_2101_06726
