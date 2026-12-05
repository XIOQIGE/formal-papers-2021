module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Polarity $C_4$-Free Graphs $H_q$ and $H_q'$

This module formalizes the Erdős–Pach–Pollack–Tuza projective polarity graph $H_q$ on the
projective plane $\mathbb{P}^2(F)$ and its punctured $C_4$-free subgraph $H_q' = H_q - z - M$ from
Dankelmann and Mafunda, *On the difference between proximity and other distance parameters in
triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`), together with the exact
distance and diameter structure of $H_q'$ and the characteristic-$2$ nucleus phenomenon, under
standard Lean axioms.

## Main declarations

* Projective polarity graph $H_q$: `vecDot`, `vecDot_def`, `IsSelfOrthogonal`,
  `isSelfOrthogonal_def`, `isSelfOrthogonal_iff`, `isSelfOrthogonal_mk`,
  `instDecidableIsSelfOrthogonal`, `orthogonalityGraph`, `orthogonalityGraph_def`,
  `orthogonalityGraph_adj`, `instDecidableRelOrthogonalityGraphAdj`, `orthogonalityGraph_adj_mk`,
  `card_projectivization_fin3`, `degree_orthogonalityGraph`, `cycleFour_free_orthogonalityGraph`,
  `exists_isSelfOrthogonal`.
* Punctured polarity graph $H_q' = H_q - z - M$ and perfect matching $M$:
  `puncturedOrthogonalityGraph`, `puncturedOrthogonalityGraph_def`,
  `puncturedOrthogonalityGraph_adj`, `instDecidableRelPuncturedOrthogonalityGraphAdj`,
  `card_puncturedProj_fin3`, `cycleFour_free_puncturedOrthogonalityGraph`,
  `punctured_endpoints_not_selfOrthogonal_and_not_adj`, `puncturedMatchingEquiv`,
  `adj_puncturedMatchingEquiv`, `adj_iff_eq_puncturedMatchingEquiv`,
  `degree_puncturedOrthogonalityGraph`, `minDegree_puncturedOrthogonalityGraph_eq_sub_one_iff`,
  `minDegree_puncturedOrthogonalityGraph_eq_card_of_no_selfOrthogonal`,
  `exists_selfOrthogonal_neighbor_of_char_ne_two`, `exists_valid_puncture_of_four_le_card`,
  `connected_puncturedOrthogonalityGraph`, `dist_puncturedOrthogonalityGraph_endpoints`,
  `diam_puncturedOrthogonalityGraph`.
* Characteristic-$2$ nucleus characterization and $\mathbb{F}_4$ counterexample:
  `charTwoNucleus`, `isSelfOrthogonal_iff_adj_charTwoNucleus`,
  `exists_charTwo_nonNucleus_minDegree_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`):
* Section 3, Example 3.2 (``, lines 452–463): `orthogonalityGraph`,
  `puncturedOrthogonalityGraph`, `punctured_endpoints_not_selfOrthogonal_and_not_adj`,
  `puncturedMatchingEquiv`, `degree_puncturedOrthogonalityGraph`,
  `connected_puncturedOrthogonalityGraph`, `dist_puncturedOrthogonalityGraph_endpoints`,
  `diam_puncturedOrthogonalityGraph`.

## Formalization Notes

In `arXiv:2106.02500v1`, Section 3, Example 3.2 (lines 462–469) states that for any prime power
$q = \delta + 1 \ge 4$, any self-orthogonal vertex $z$ of $H_q$, and any two neighbors $u, v$ of
$z$, the graph $H_q' = H_q - z - M$ has minimum degree $q - 1 = \delta$. When
$\mathrm{char}(\mathbb{F}_q) = 2$, the self-orthogonal vertices of $H_q$ are precisely the $q + 1$
neighbors of the nucleus $[1 : 1 : 1]$ (`isSelfOrthogonal_iff_adj_charTwoNucleus`). If neither $u$
nor $v$ is chosen to be the nucleus (for instance over $\mathbb{F}_4$, `GaloisField 2 2`), then no
vertex in $(N_{H_q}(u) \setminus \{z\}) \cup (N_{H_q}(v) \setminus \{z\})$ is self-orthogonal, so
$H_q'$ has minimum degree $q = \delta + 1$ rather than $q - 1 = \delta$
(`exists_charTwo_nonNucleus_minDegree_ne`). In odd characteristic every choice of $z, u, v$ yields
minimum degree $q - 1$ (`exists_selfOrthogonal_neighbor_of_char_ne_two`), and in characteristic $2$
selecting one of $u$ or $v$ to be the nucleus restores $\delta(H_q') = q - 1$
(`exists_valid_puncture_of_four_le_card`).
-/

public section

open scoped BigOperators Finset LinearAlgebra.Projectivization

namespace Papers.arxiv_2106_02500

/-! ### 1. Projective Polarity Graph $H_q$ -/

section PolarityGraph

/-- Scoped `Fintype` instance on the projective plane over a finite field. -/
noncomputable scoped instance instFintypeProjectivizationFin3 (F : Type*) [Field F] [Finite F] :
    Fintype (Projectivization F (Fin 3 → F)) :=
  Fintype.ofFinite _

/-- Scoped `Fintype` instance on the punctured projective plane over a finite field. -/
noncomputable scoped instance instFintypePuncturedProjFin3 (F : Type*) [Field F] [Finite F]
    (z : Projectivization F (Fin 3 → F)) :
    Fintype {x : Projectivization F (Fin 3 → F) // x ≠ z} :=
  Fintype.ofFinite _

/-- Scoped Fintype instance on Galois fields `GaloisField p n`. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact (Nat.Prime p)] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite _

/-- Standard symmetric bilinear dot product on $F^3$. -/
def vecDot {F : Type*} [Field F] (x y : Fin 3 → F) : F :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Definitional expansion of `vecDot`. -/
theorem vecDot_def {F : Type*} [Field F] (x y : Fin 3 → F) :
    vecDot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by rfl

private lemma vecDot_comm {F : Type*} [Field F] (x y : Fin 3 → F) :
    vecDot x y = vecDot y x := by
  simp only [vecDot_def]; ring

private lemma vecDot_smul_left {F : Type*} [Field F] (c : F) (x y : Fin 3 → F) :
    vecDot (c • x) y = c * vecDot x y := by
  simp only [vecDot_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma vecDot_smul_right {F : Type*} [Field F] (c : F) (x y : Fin 3 → F) :
    vecDot x (c • y) = c * vecDot x y := by
  simp only [vecDot_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma vecDot_add_left {F : Type*} [Field F] (x y w : Fin 3 → F) :
    vecDot (x + y) w = vecDot x w + vecDot y w := by
  simp only [vecDot_def, Pi.add_apply]; ring

private lemma vecDot_sub_left {F : Type*} [Field F] (x y w : Fin 3 → F) :
    vecDot (x - y) w = vecDot x w - vecDot y w := by
  simp only [vecDot_def, Pi.sub_apply]; ring

private lemma vecDot_eq_zero_of_mk_eq {F : Type*} [Field F] {u u' v v' : Fin 3 → F}
    {hu : u ≠ 0} {hu' : u' ≠ 0} {hv : v ≠ 0} {hv' : v' ≠ 0}
    (h1 : Projectivization.mk F u hu = Projectivization.mk F u' hu')
    (h2 : Projectivization.mk F v hv = Projectivization.mk F v' hv') :
    vecDot u v = 0 ↔ vecDot u' v' = 0 := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F u u' hu hu').mp h1
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff F v v' hv hv').mp h2
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, vecDot_smul_left, vecDot_smul_right]
  simp [a.ne_zero, b.ne_zero]

private def vecCross {F : Type*} [Field F] (u v : Fin 3 → F) : Fin 3 → F
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

private lemma vecDot_vecCross_left {F : Type*} [Field F] (u v : Fin 3 → F) :
    vecDot u (vecCross u v) = 0 := by
  simp only [vecDot_def, vecCross]; ring

private lemma vecDot_vecCross_right {F : Type*} [Field F] (u v : Fin 3 → F) :
    vecDot v (vecCross u v) = 0 := by
  simp only [vecDot_def, vecCross]; ring

private lemma vecCross_vecCross {F : Type*} [Field F] (u v w : Fin 3 → F) :
    vecCross (vecCross u v) w = vecDot u w • v - vecDot v w • u := by
  ext i
  fin_cases i
  · change vecCross (vecCross u v) w 0 = vecDot u w * v 0 - vecDot v w * u 0
    simp only [vecCross, vecDot_def]; ring
  · change vecCross (vecCross u v) w 1 = vecDot u w * v 1 - vecDot v w * u 1
    simp only [vecCross, vecDot_def]; ring
  · change vecCross (vecCross u v) w 2 = vecDot u w * v 2 - vecDot v w * u 2
    simp only [vecCross, vecDot_def]; ring

private lemma vecCross_eq_zero_iff_mk_eq {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    vecCross u v = 0 ↔ Projectivization.mk F u hu = Projectivization.mk F v hv := by
  constructor
  · intro hcr
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congr_fun hcr 0
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congr_fun hcr 1
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congr_fun hcr 2
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := Function.ne_iff.mp hu
    have hvis : (v i / u i) • u = v := by
      ext j
      fin_cases i
      · have hi0 : u 0 ≠ 0 := hi
        fin_cases j
        · change (v 0 / u 0) * u 0 = v 0; exact div_mul_cancel₀ _ hi0
        · change (v 0 / u 0) * u 1 = v 1; rw [div_mul_eq_mul_div, div_eq_iff hi0]
          linear_combination -h2
        · change (v 0 / u 0) * u 2 = v 2; rw [div_mul_eq_mul_div, div_eq_iff hi0]
          linear_combination h1
      · have hi1 : u 1 ≠ 0 := hi
        fin_cases j
        · change (v 1 / u 1) * u 0 = v 0; rw [div_mul_eq_mul_div, div_eq_iff hi1]
          linear_combination h2
        · change (v 1 / u 1) * u 1 = v 1; exact div_mul_cancel₀ _ hi1
        · change (v 1 / u 1) * u 2 = v 2; rw [div_mul_eq_mul_div, div_eq_iff hi1]
          linear_combination -h0
      · have hi2 : u 2 ≠ 0 := hi
        fin_cases j
        · change (v 2 / u 2) * u 0 = v 0; rw [div_mul_eq_mul_div, div_eq_iff hi2]
          linear_combination -h1
        · change (v 2 / u 2) * u 1 = v 1; rw [div_mul_eq_mul_div, div_eq_iff hi2]
          linear_combination h0
        · change (v 2 / u 2) * u 2 = v 2; exact div_mul_cancel₀ _ hi2
    exact ((Projectivization.mk_eq_mk_iff' F v u hv hu).mpr ⟨v i / u i, hvis⟩).symm
  · intro hmk
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F u v hu hv).mp hmk
    ext j
    fin_cases j <;>
      simp only [vecCross, Pi.zero_apply, ← ha, Pi.smul_apply, smul_eq_mul] <;>
      ring

private lemma exists_unique_common_neighbor_proj {F : Type*} [Field F]
    {x y : Projectivization F (Fin 3 → F)} (hxy : x ≠ y) :
    ∃! w : Projectivization F (Fin 3 → F),
      vecDot x.rep w.rep = 0 ∧ vecDot y.rep w.rep = 0 := by
  let cr := vecCross x.rep y.rep
  have hcr_ne : cr ≠ 0 := fun h ↦ hxy <| by
    rw [← x.mk_rep, ← y.mk_rep]
    exact (vecCross_eq_zero_iff_mk_eq x.rep_ne_zero y.rep_ne_zero).mp h
  let w₀ := Projectivization.mk F cr hcr_ne
  refine ⟨w₀, ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
  · have hmk : Projectivization.mk F w₀.rep w₀.rep_ne_zero = Projectivization.mk F cr hcr_ne :=
      w₀.mk_rep
    exact (vecDot_eq_zero_of_mk_eq (rfl : Projectivization.mk F x.rep x.rep_ne_zero =
      Projectivization.mk F x.rep x.rep_ne_zero) hmk).mpr (vecDot_vecCross_left x.rep y.rep)
  · have hmk : Projectivization.mk F w₀.rep w₀.rep_ne_zero = Projectivization.mk F cr hcr_ne :=
      w₀.mk_rep
    exact (vecDot_eq_zero_of_mk_eq (rfl : Projectivization.mk F y.rep y.rep_ne_zero =
      Projectivization.mk F y.rep y.rep_ne_zero) hmk).mpr (vecDot_vecCross_right x.rep y.rep)
  · have hcc : vecCross cr w.rep = 0 := by
      rw [show cr = vecCross x.rep y.rep from rfl, vecCross_vecCross, hw.1, hw.2,
        zero_smul, zero_smul, sub_self]
    have h1 := (vecCross_eq_zero_iff_mk_eq hcr_ne w.rep_ne_zero).mp hcc
    exact (w.mk_rep.symm.trans h1.symm).trans rfl

/-- A point $[x]$ in $\mathbb{P}^2(F)$ is self-orthogonal (absolute) when
$x_0^2 + x_1^2 + x_2^2 = 0$. -/
def IsSelfOrthogonal {F : Type*} [Field F] (x : Projectivization F (Fin 3 → F)) : Prop :=
  vecDot x.rep x.rep = 0

/-- Definitional expansion of `IsSelfOrthogonal`. -/
theorem isSelfOrthogonal_def {F : Type*} [Field F] (x : Projectivization F (Fin 3 → F)) :
    IsSelfOrthogonal x = (vecDot x.rep x.rep = 0) := by rfl

/-- Logical characterization of `IsSelfOrthogonal`. -/
@[simp, grind =] theorem isSelfOrthogonal_iff {F : Type*} [Field F]
    {x : Projectivization F (Fin 3 → F)} :
    IsSelfOrthogonal x ↔ vecDot x.rep x.rep = 0 := by rfl

/-- Characterization of `IsSelfOrthogonal` on a projective point `Projectivization.mk F v hv`. -/
theorem isSelfOrthogonal_mk {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) :
    IsSelfOrthogonal (Projectivization.mk F v hv) ↔ vecDot v v = 0 := by
  rw [isSelfOrthogonal_iff]
  exact vecDot_eq_zero_of_mk_eq (Projectivization.mk_rep _) (Projectivization.mk_rep _)
/-- Classical decidability of `IsSelfOrthogonal`. -/
noncomputable instance instDecidableIsSelfOrthogonal {F : Type*} [Field F]
    (x : Projectivization F (Fin 3 → F)) : Decidable (IsSelfOrthogonal x) :=
  Classical.propDecidable _

/-- The Erdős–Rényi projective polarity graph $H_q$ on $\mathbb{P}^2(F)$: distinct projective
points $[x] \ne [y]$ are adjacent if and only if $x \cdot y = 0$. -/
def orthogonalityGraph (F : Type*) [Field F] :
    SimpleGraph (Projectivization F (Fin 3 → F)) where
  Adj x y := x ≠ y ∧ vecDot x.rep y.rep = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [vecDot_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional adjacency characterization of `orthogonalityGraph`. -/
theorem orthogonalityGraph_def {F : Type*} [Field F]
    {x y : Projectivization F (Fin 3 → F)} :
    (orthogonalityGraph F).Adj x y ↔ x ≠ y ∧ vecDot x.rep y.rep = 0 := by rfl
/-- Adjacency characterization of `orthogonalityGraph` with `x` and `y` explicit. -/
@[simp, grind =] theorem orthogonalityGraph_adj {F : Type*} [Field F]
    (x y : Projectivization F (Fin 3 → F)) :
    (orthogonalityGraph F).Adj x y ↔ x ≠ y ∧ vecDot x.rep y.rep = 0 := by rfl
/-- Classical decidability of adjacency in `orthogonalityGraph F`. -/
noncomputable instance instDecidableRelOrthogonalityGraphAdj (F : Type*) [Field F] :
    DecidableRel (orthogonalityGraph F).Adj := Classical.decRel _

/-- Adjacency characterization of `orthogonalityGraph` on projective representatives. -/
theorem orthogonalityGraph_adj_mk {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (orthogonalityGraph F).Adj (Projectivization.mk F u hu) (Projectivization.mk F v hv) ↔
      Projectivization.mk F u hu ≠ Projectivization.mk F v hv ∧ vecDot u v = 0 := by
  rw [orthogonalityGraph_def]
  exact and_congr Iff.rfl
    (vecDot_eq_zero_of_mk_eq (Projectivization.mk_rep _) (Projectivization.mk_rep _))

/-- Cardinality of $\mathbb{P}^2(\mathbb{F}_q)$ is $q^2 + q + 1$. -/
theorem card_projectivization_fin3 (F : Type*) [Field F] [Fintype F] :
    Fintype.card (Projectivization F (Fin 3 → F)) =
      Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)]
  simp [Finset.sum_range_succ]; ring

private lemma card_orthogonality_ker_proj {F : Type*} [Field F] [Fintype F]
    (x : Projectivization F (Fin 3 → F)) :
    Nat.card {w : Projectivization F (Fin 3 → F) // vecDot x.rep w.rep = 0} =
      Fintype.card F + 1 := by
  classical
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun v ↦ vecDot x.rep v
      map_add' := fun u v ↦ by rw [vecDot_comm, vecDot_add_left, vecDot_comm, vecDot_comm v]
      map_smul' := fun c v ↦ by simp [vecDot_smul_right] }
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hx : x.rep = 0 := by
      ext i
      have h := DFunLike.congr_fun h0 (Pi.single i 1)
      fin_cases i <;> simpa [φ, vecDot_def] using h
    exact x.rep_ne_zero hx
  have hker_rank : Module.finrank F (LinearMap.ker φ) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ) hφ_ne
    rw [Module.finrank_fin_fun] at h
    omega
  let toKer : Projectivization F (LinearMap.ker φ) → Projectivization F (Fin 3 → F) :=
    Projectivization.map (LinearMap.ker φ).subtype (LinearMap.ker φ).injective_subtype
  have htoKer_mem : ∀ p : Projectivization F (LinearMap.ker φ), vecDot x.rep (toKer p).rep = 0 :=
    fun p ↦ by
      induction p using Projectivization.ind with | h v hv =>
      have hv0 : (φ.ker.subtype v : Fin 3 → F) ≠ 0 := fun h ↦ hv (Subtype.ext h)
      have hmk : Projectivization.mk F (toKer (Projectivization.mk F v hv)).rep
          (toKer (Projectivization.mk F v hv)).rep_ne_zero =
          Projectivization.mk F (v : Fin 3 → F) hv0 := by
        simp [toKer, Projectivization.map_mk]
      exact (vecDot_eq_zero_of_mk_eq
        (rfl : Projectivization.mk F x.rep x.rep_ne_zero =
          Projectivization.mk F x.rep x.rep_ne_zero) hmk).mpr v.2
  let e : Projectivization F (LinearMap.ker φ) ≃
      {w : Projectivization F (Fin 3 → F) // vecDot x.rep w.rep = 0} :=
    { toFun := fun p ↦ ⟨toKer p, htoKer_mem p⟩
      invFun := fun w ↦ by
        refine Projectivization.mk F ⟨w.1.rep, w.2⟩ ?_
        intro h0
        exact w.1.rep_ne_zero (congrArg Subtype.val h0)
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        dsimp only [toKer]
        have h1 : Projectivization.mk F (toKer (Projectivization.mk F v hv)).rep
            (toKer (Projectivization.mk F v hv)).rep_ne_zero =
            Projectivization.mk F (v : Fin 3 → F) (fun h ↦ hv (Subtype.ext h)) := by
          simp [toKer, Projectivization.map_mk]
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h1
        refine (Projectivization.mk_eq_mk_iff F _ _ _ hv).mpr ⟨a, ?_⟩
        ext i
        exact congr_fun ha i
      right_inv := fun w ↦ by
        ext1
        dsimp only [toKer]
        rw [Projectivization.map_mk]
        exact w.1.mk_rep }
  rw [← Nat.card_congr e, Projectivization.card_of_finrank_two F (LinearMap.ker φ) hker_rank,
    Nat.card_eq_fintype_card]

/-- In `orthogonalityGraph F`, every non-self-orthogonal vertex has degree $q + 1$, and every
self-orthogonal vertex has degree $q$. -/
theorem degree_orthogonalityGraph {F : Type*} [Field F] [Fintype F]
    (x : Projectivization F (Fin 3 → F)) :
    (orthogonalityGraph F).degree x =
      if IsSelfOrthogonal x then Fintype.card F else Fintype.card F + 1 := by
  classical
  let Kset := {w : Projectivization F (Fin 3 → F) // vecDot x.rep w.rep = 0}
  have hKcard : Nat.card Kset = Fintype.card F + 1 := card_orthogonality_ker_proj x
  have hdeg_eq : (orthogonalityGraph F).degree x =
      Fintype.card {w : Projectivization F (Fin 3 → F) // x ≠ w ∧ vecDot x.rep w.rep = 0} := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hdeg_eq]
  split_ifs with hself
  · have hxmem : vecDot x.rep x.rep = 0 := isSelfOrthogonal_iff.mp hself
    let e : {w : Projectivization F (Fin 3 → F) // x ≠ w ∧ vecDot x.rep w.rep = 0} ⊕ Unit ≃
        Kset :=
      { toFun := Sum.elim (fun w ↦ ⟨w.1, w.2.2⟩) (fun _ ↦ ⟨x, hxmem⟩)
        invFun := fun k ↦ if h : x = k.1 then Sum.inr () else Sum.inl ⟨k.1, h, k.2⟩
        left_inv := fun s ↦ by
          rcases s with w | ⟨⟩
          · dsimp only [Sum.elim_inl]
            split_ifs with h
            · exact absurd h w.2.1
            · rfl
          · simp
        right_inv := fun k ↦ by
          dsimp only; split_ifs with h
          · exact Subtype.ext h
          · rfl }
    have hsum := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_eq_nat_card (α := Kset), hKcard] at hsum
    omega
  · let e : {w : Projectivization F (Fin 3 → F) // x ≠ w ∧ vecDot x.rep w.rep = 0} ≃ Kset :=
      { toFun := fun w ↦ ⟨w.1, w.2.2⟩
        invFun := fun k ↦ ⟨k.1, fun h ↦ hself (isSelfOrthogonal_iff.mpr <| by
          have hk := k.2; rw [← h] at hk; exact hk), k.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_eq_nat_card (α := Kset), hKcard]

/-- `orthogonalityGraph F` is $C_4$-free over every field `F`. -/
theorem cycleFour_free_orthogonalityGraph (F : Type*) [Field F] :
    (SimpleGraph.cycleGraph 4).Free (orthogonalityGraph F) := by
  rintro ⟨f⟩
  have h01 : (orthogonalityGraph F).Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h03 : (orthogonalityGraph F).Adj (f 0) (f 3) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3)
  have h21 : (orthogonalityGraph F).Adj (f 2) (f 1) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1)
  have h23 : (orthogonalityGraph F).Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj h02
  have h1w : f 1 = w := hw (f 1) ⟨h01.2, h21.2⟩
  have h3w : f 3 = w := hw (f 3) ⟨h03.2, h23.2⟩
  exact h13 (h1w.trans h3w.symm)

private lemma card_sq_eq_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (y : F) :
    #{x : F | x ^ 2 = y} ≤ 2 := by
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C y
  have hp0 : p ≠ 0 := fun h ↦ by
    have hdeg := congrArg Polynomial.natDegree h
    have hX : p.natDegree = 2 := by simp [p]
    simp [hX] at hdeg
  have hsub_r : Finset.univ.filter (fun x : F ↦ x ^ 2 = y) ⊆ p.roots.toFinset :=
    fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
      simp [p, hx.2]
  calc #(Finset.univ.filter fun x : F ↦ x ^ 2 = y)
      ≤ #p.roots.toFinset := Finset.card_le_card hsub_r
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = 2 := by simp [p]

private lemma exists_sq_add_sq_eq_zero_of_finite_field (F : Type*) [Field F] [Finite F] :
    ∃ a b : F, a ^ 2 + b ^ 2 + 1 = 0 := by
  classical
  have := Fintype.ofFinite F
  by_cases h2 : (2 : F) = 0
  · refine ⟨1, 0, ?_⟩
    have h11 : (1 : F) + 1 = 0 := by linear_combination h2
    simp [h11]
  · let S : Finset F := Finset.univ.image fun a : F ↦ a ^ 2
    let T : Finset F := Finset.univ.image fun b : F ↦ -(b ^ 2 + 1)
    have hcard_S : Fintype.card F < 2 * #S := by
      have h0mem : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
      have hfib0 : #{x : F | x ^ 2 = (0 : F)} = 1 := by
        have hsing : Finset.univ.filter (fun x : F ↦ x ^ 2 = (0 : F)) = {0} := by
          ext x; simp
        rw [hsing, Finset.card_singleton]
      have hlt : ∑ y ∈ S, #{x : F | x ^ 2 = y} < ∑ _y ∈ S, 2 := by
        refine Finset.sum_lt_sum (fun y _ ↦ card_sq_eq_le_two y) ⟨0, h0mem, ?_⟩
        rw [hfib0]; decide
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun x : F ↦ x ^ 2) fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩]
      simpa [mul_comm] using hlt
    have hT_card : #T = #S := by
      dsimp only [S, T]
      have : Finset.univ.image (fun b : F ↦ -(b ^ 2 + 1)) =
          S.image (fun y : F ↦ -(y + 1)) := by
        ext z; simp [S]
      rw [this]
      exact Finset.card_image_of_injective _ fun x y h ↦ by
        have h1 := neg_inj.mp h
        exact add_right_cancel h1
    have hnot : ¬ Disjoint S T := fun hd ↦ by
      have hle : #(S ∪ T) ≤ Fintype.card F := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hd, hT_card] at hle
      omega
    obtain ⟨y, hyS, hyT⟩ := Finset.not_disjoint_iff.mp hnot
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hyS
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hyT
    refine ⟨a, b, ?_⟩
    linear_combination -hb

/-- Every projective polarity graph `orthogonalityGraph F` over a finite field `F` contains at
least one self-orthogonal vertex. -/
theorem exists_isSelfOrthogonal (F : Type*) [Field F] [Finite F] :
    ∃ z : Projectivization F (Fin 3 → F), IsSelfOrthogonal z := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_zero_of_finite_field F
  let v : Fin 3 → F := fun | 0 => a | 1 => b | 2 => 1
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 2)
  refine ⟨Projectivization.mk F v hv, (isSelfOrthogonal_mk hv).mpr ?_⟩
  have hd : vecDot v v = a ^ 2 + b ^ 2 + 1 := by
    simp only [vecDot_def, v]
    ring
  rw [hd, hab]

end PolarityGraph

/-! ### 2. Punctured Polarity Graph $H_q' = H_q - z - M$ and Perfect Matching $M$ -/

section PuncturedPolarityGraph

private lemma card_orthogonality_neighbors_selfOrthogonal {F : Type*} [Field F] [Fintype F]
    (z : Projectivization F (Fin 3 → F)) (hz : IsSelfOrthogonal z) :
    #((orthogonalityGraph F).neighborFinset z) = Fintype.card F := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, degree_orthogonalityGraph,
    ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

/-- Punctured Erdős–Rényi polarity graph $H_q' = H_q - z - M$ on $\mathbb{P}^2(F) \setminus \{z\}$:
start from the induced subgraph of `orthogonalityGraph F` on `{x // x ≠ z}`, and remove the
set $M$ of all edges joining a vertex in $N_{H_q}(u) \setminus \{z\}$ to a vertex in
$N_{H_q}(v) \setminus \{z\}$. -/
def puncturedOrthogonalityGraph (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) :
    SimpleGraph {x : Projectivization F (Fin 3 → F) // x ≠ z} where
  Adj x y :=
    (orthogonalityGraph F).Adj x.1 y.1 ∧
      ¬ (((orthogonalityGraph F).Adj u x.1 ∧ (orthogonalityGraph F).Adj v y.1) ∨
         ((orthogonalityGraph F).Adj v x.1 ∧ (orthogonalityGraph F).Adj u y.1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (Or.elim h'
    (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩
/-- Definitional adjacency characterization of `puncturedOrthogonalityGraph`. -/
theorem puncturedOrthogonalityGraph_def {F : Type*} [Field F]
    (z u v : Projectivization F (Fin 3 → F))
    {x y : {x : Projectivization F (Fin 3 → F) // x ≠ z}} :
    (puncturedOrthogonalityGraph F z u v).Adj x y ↔
      (orthogonalityGraph F).Adj x.1 y.1 ∧
        ¬ (((orthogonalityGraph F).Adj u x.1 ∧ (orthogonalityGraph F).Adj v y.1) ∨
           ((orthogonalityGraph F).Adj v x.1 ∧ (orthogonalityGraph F).Adj u y.1)) := by rfl
/-- Adjacency characterization of `puncturedOrthogonalityGraph` with vertices explicit. -/
@[simp, grind =] theorem puncturedOrthogonalityGraph_adj {F : Type*} [Field F]
    (z u v : Projectivization F (Fin 3 → F))
    (x y : {x : Projectivization F (Fin 3 → F) // x ≠ z}) :
    (puncturedOrthogonalityGraph F z u v).Adj x y ↔
      (orthogonalityGraph F).Adj x.1 y.1 ∧
        ¬ (((orthogonalityGraph F).Adj u x.1 ∧ (orthogonalityGraph F).Adj v y.1) ∨
           ((orthogonalityGraph F).Adj v x.1 ∧ (orthogonalityGraph F).Adj u y.1)) := by rfl
/-- Classical decidability of adjacency in `puncturedOrthogonalityGraph F z u v`. -/
noncomputable instance instDecidableRelPuncturedOrthogonalityGraphAdj (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) :
    DecidableRel (puncturedOrthogonalityGraph F z u v).Adj := Classical.decRel _

private lemma puncturedOrthogonalityGraph_comm (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) :
    puncturedOrthogonalityGraph F z u v = puncturedOrthogonalityGraph F z v u := by
  ext x y
  simp only [puncturedOrthogonalityGraph_adj]
  tauto

/-- Cardinality of the vertex set of `puncturedOrthogonalityGraph F z u v` is $q^2 + q$. -/
theorem card_puncturedProj_fin3 (F : Type*) [Field F] [Fintype F]
    (z : Projectivization F (Fin 3 → F)) :
    Fintype.card {x : Projectivization F (Fin 3 → F) // x ≠ z} =
      Fintype.card F ^ 2 + Fintype.card F := by
  classical
  let e : {x : Projectivization F (Fin 3 → F) // x ≠ z} ⊕ Unit ≃
      Projectivization F (Fin 3 → F) :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ z)
      invFun := fun x ↦ if h : x = z then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := fun s ↦ by
        rcases s with x | ⟨⟩
        · dsimp only [Sum.elim_inl]
          split_ifs with h
          · exact absurd h x.2
          · rfl
        · simp
      right_inv := fun x ↦ by
        dsimp only; split_ifs with h
        · exact h.symm
        · rfl }
  have hsum := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit, card_projectivization_fin3] at hsum
  omega

/-- `puncturedOrthogonalityGraph F z u v` is $C_4$-free because it maps injectively via a graph
homomorphism into `orthogonalityGraph F`. -/
theorem cycleFour_free_puncturedOrthogonalityGraph (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) :
    (SimpleGraph.cycleGraph 4).Free (puncturedOrthogonalityGraph F z u v) := by
  let fHom : puncturedOrthogonalityGraph F z u v →g orthogonalityGraph F :=
    ⟨Subtype.val, fun h ↦ h.1⟩
  rintro ⟨c⟩
  refine cycleFour_free_orthogonalityGraph F ⟨⟨fHom.comp c.toHom, ?_⟩⟩
  exact Subtype.coe_injective.comp c.injective

private lemma orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal {F : Type*} [Field F]
    {z x y : Projectivization F (Fin 3 → F)} (hz : IsSelfOrthogonal z)
    (hx : (orthogonalityGraph F).Adj z x) (hy : (orthogonalityGraph F).Adj z y) :
    ¬ (orthogonalityGraph F).Adj x y := by
  intro hxy
  have hx0 : vecDot x.rep z.rep = 0 := by rw [vecDot_comm]; exact hx.2
  have hxy0 : vecDot x.rep y.rep = 0 := hxy.2
  obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hx.1
  have hzw : z = w := hw z ⟨isSelfOrthogonal_iff.mp hz, hx0⟩
  have hyw : y = w := hw y ⟨hy.2, hxy0⟩
  exact hy.1 (hyw.trans hzw.symm).symm

private lemma exists_unique_orthogonality_neighbor_of_not_adj_selfOrthogonal {F : Type*} [Field F]
    {z x : Projectivization F (Fin 3 → F)} (hxz : x ≠ z)
    (hnadj : ¬ (orthogonalityGraph F).Adj z x) :
    ∃! w : Projectivization F (Fin 3 → F),
      (orthogonalityGraph F).Adj z w ∧ (orthogonalityGraph F).Adj x w := by
  have hxnot0 : vecDot z.rep x.rep ≠ 0 := fun h ↦ hnadj ⟨hxz.symm, h⟩
  obtain ⟨w, hw, hwuniq⟩ := exists_unique_common_neighbor_proj hxz.symm
  have hw_ne_z : w ≠ z := fun h ↦ hxnot0 (by rw [← h, vecDot_comm]; exact hw.2)
  have hw_ne_x : w ≠ x := fun h ↦ hxnot0 (by rw [← h]; exact hw.1)
  refine ⟨w, ⟨⟨hw_ne_z.symm, hw.1⟩, ⟨hw_ne_x.symm, hw.2⟩⟩, fun y hy ↦ hwuniq y ⟨hy.1.2, hy.2.2⟩⟩

private lemma not_selfOrthogonal_of_adj_selfOrthogonal {F : Type*} [Field F]
    {z x : Projectivization F (Fin 3 → F)} (hz : IsSelfOrthogonal z)
    (hx : (orthogonalityGraph F).Adj z x) :
    ¬ IsSelfOrthogonal x := by
  intro hxself
  have hx0 : vecDot x.rep z.rep = 0 := by rw [vecDot_comm]; exact hx.2
  obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hx.1
  have hzw : z = w := hw z ⟨isSelfOrthogonal_iff.mp hz, hx0⟩
  have hxw : x = w := hw x ⟨hx.2, isSelfOrthogonal_iff.mp hxself⟩
  exact hx.1 (hzw.trans hxw.symm)

/-- If `z` is self-orthogonal and `u, v` are neighbors of `z` in `orthogonalityGraph F`, then
neither `u` nor `v` is self-orthogonal and `u` is not adjacent to `v`. -/
theorem punctured_endpoints_not_selfOrthogonal_and_not_adj {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) :
    ¬ IsSelfOrthogonal u ∧ ¬ IsSelfOrthogonal v ∧ ¬ (orthogonalityGraph F).Adj u v :=
  ⟨not_selfOrthogonal_of_adj_selfOrthogonal hz hu,
   not_selfOrthogonal_of_adj_selfOrthogonal hz hv,
   orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hv⟩

private lemma exists_common_neighbor_orthogonalityGraph {F : Type*} [Field F]
    {x y : Projectivization F (Fin 3 → F)} (hxy : x ≠ y)
    (hnadj : ¬ (orthogonalityGraph F).Adj x y) :
    ∃! w : Projectivization F (Fin 3 → F),
      (orthogonalityGraph F).Adj x w ∧ (orthogonalityGraph F).Adj y w := by
  have hdot : vecDot x.rep y.rep ≠ 0 := fun h ↦ hnadj ⟨hxy, h⟩
  obtain ⟨w, hw, hwuniq⟩ := exists_unique_common_neighbor_proj hxy
  have hwx : w ≠ x := fun h ↦ hdot (by rw [← h, vecDot_comm]; exact hw.2)
  have hwy : w ≠ y := fun h ↦ hdot (by rw [← h]; exact hw.1)
  refine ⟨w, ⟨⟨hwx.symm, hw.1⟩, ⟨hwy.symm, hw.2⟩⟩, fun w' hw' ↦ hwuniq w' ⟨hw'.1.2, hw'.2.2⟩⟩

private lemma disjoint_neighbors_punctured {F : Type*} [Field F]
    {z u v x : Projectivization F (Fin 3 → F)}
    (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) (hxz : x ≠ z) :
    ¬ ((orthogonalityGraph F).Adj u x ∧ (orthogonalityGraph F).Adj v x) := by
  rintro ⟨hux, hvx⟩
  obtain ⟨w, -, hwuniq⟩ := exists_unique_common_neighbor_proj huv
  have hzw : z = w := hwuniq z ⟨by rw [vecDot_comm]; exact hu.2, by rw [vecDot_comm]; exact hv.2⟩
  have hxw : x = w := hwuniq x ⟨hux.2, hvx.2⟩
  exact hxz (hxw.trans hzw.symm)

private lemma exists_unique_matching_partner {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (x : {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj u w}) :
    ∃! y : {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj v w},
      (orthogonalityGraph F).Adj x.1 y.1 := by
  have hnot_vx : ¬ (orthogonalityGraph F).Adj v x.1 := fun hvx ↦
    disjoint_neighbors_punctured hu hv huv x.2.1 ⟨x.2.2, hvx⟩
  have hxv : x.1 ≠ v := fun h ↦
    orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hv (h ▸ x.2.2)
  obtain ⟨m, ⟨hxm, hvm⟩, hmuniq⟩ :=
    exists_common_neighbor_orthogonalityGraph hxv (fun h ↦ hnot_vx h.symm)
  have hmz : m ≠ z := fun h ↦
    orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu (h ▸ hxm.symm) x.2.2
  refine ⟨⟨m, hmz, hvm⟩, hxm, fun y hy ↦ Subtype.ext (hmuniq y.1 ⟨hy, y.2.2⟩)⟩

/-- Perfect-matching equivalence induced by the edge set $M$ between $N_{H_q}(u) \setminus \{z\}$
and $N_{H_q}(v) \setminus \{z\}$ in `orthogonalityGraph F`. -/
noncomputable def puncturedMatchingEquiv {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj u w} ≃
      {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj v w} where
  toFun x := (exists_unique_matching_partner hz hu hv huv x).choose
  invFun y := (exists_unique_matching_partner hz hv hu huv.symm y).choose
  left_inv x := by
    let y := (exists_unique_matching_partner hz hu hv huv x).choose
    have hxy : (orthogonalityGraph F).Adj x.1 y.1 :=
      (exists_unique_matching_partner hz hu hv huv x).choose_spec.1
    exact ((exists_unique_matching_partner hz hv hu huv.symm y).choose_spec.2 x hxy.symm).symm
  right_inv y := by
    let x := (exists_unique_matching_partner hz hv hu huv.symm y).choose
    have hyx : (orthogonalityGraph F).Adj y.1 x.1 :=
      (exists_unique_matching_partner hz hv hu huv.symm y).choose_spec.1
    exact ((exists_unique_matching_partner hz hu hv huv x).choose_spec.2 y hyx.symm).symm

/-- Every vertex `x` of $N_{H_q}(u) \setminus \{z\}$ is adjacent in `orthogonalityGraph F` to its
partner `puncturedMatchingEquiv hz hu hv huv x` in $N_{H_q}(v) \setminus \{z\}$. -/
theorem adj_puncturedMatchingEquiv {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (x : {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj u w}) :
    (orthogonalityGraph F).Adj x.1 (puncturedMatchingEquiv hz hu hv huv x).1 :=
  (exists_unique_matching_partner hz hu hv huv x).choose_spec.1

/-- Adjacency in `orthogonalityGraph F` between $N_{H_q}(u) \setminus \{z\}$ and
$N_{H_q}(v) \setminus \{z\}$ is a perfect matching realized by `puncturedMatchingEquiv`. -/
theorem adj_iff_eq_puncturedMatchingEquiv {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (x : {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj u w})
    (y : {w : Projectivization F (Fin 3 → F) // w ≠ z ∧ (orthogonalityGraph F).Adj v w}) :
    (orthogonalityGraph F).Adj x.1 y.1 ↔ y = puncturedMatchingEquiv hz hu hv huv x :=
  ⟨(exists_unique_matching_partner hz hu hv huv x).choose_spec.2 y,
   fun h ↦ h ▸ adj_puncturedMatchingEquiv hz hu hv huv x⟩

private lemma degree_punctured_of_adj_u {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (x : {w : Projectivization F (Fin 3 → F) // w ≠ z})
    (hzx : ¬ (orthogonalityGraph F).Adj z x.1)
    (hux : (orthogonalityGraph F).Adj u x.1) :
    (puncturedOrthogonalityGraph F z u v).degree x =
      if IsSelfOrthogonal x.1 then Fintype.card F - 1 else Fintype.card F := by
  classical
  let H' := puncturedOrthogonalityGraph F z u v
  let H := orthogonalityGraph F
  have h_deg_H : H.degree x.1 =
      if IsSelfOrthogonal x.1 then Fintype.card F else Fintype.card F + 1 :=
    degree_orthogonalityGraph x.1
  have hx_not_vx : ¬ H.Adj v x.1 := fun hvx ↦
    disjoint_neighbors_punctured hu hv huv x.2 ⟨hux, hvx⟩
  have hx_ne_v : x.1 ≠ v := fun h ↦
    orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hv (h ▸ hux)
  obtain ⟨m, ⟨hxm, hvm⟩, hmuniq⟩ :=
    exists_common_neighbor_orthogonalityGraph hx_ne_v (fun h ↦ hx_not_vx h.symm)
  let e : H'.neighborSet x ⊕ Unit ≃ H.neighborSet x.1 :=
    { toFun := Sum.elim (fun y ↦ ⟨y.1.1, y.2.1⟩) (fun _ ↦ ⟨m, hxm⟩)
      invFun := fun y ↦
        if hym : y.1 = m then Sum.inr ()
        else
          let hyx : H.Adj x.1 y.1 := y.2
          let hyz : y.1 ≠ z := fun h ↦ hzx (by have h' := hyx.symm; rw [h] at h'; exact h')
          Sum.inl ⟨⟨y.1, hyz⟩, ⟨hyx, by
            rintro (⟨-, hvy⟩ | ⟨hvx', -⟩)
            · exact hym (hmuniq y.1 ⟨hyx, hvy⟩)
            · exact hx_not_vx hvx'⟩⟩
      left_inv := fun s ↦ by
        rcases s with y | ⟨⟩
        · dsimp only [Sum.elim_inl]
          split_ifs with h
          · exact False.elim (y.2.2 (Or.inl ⟨hux, h ▸ hvm⟩))
          · rfl
        · simp
      right_inv := fun y ↦ by
        dsimp only; split_ifs with h
        · exact SetCoe.ext h.symm
        · rfl }
  have hcard_e := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit, SimpleGraph.card_neighborSet_eq_degree,
    SimpleGraph.card_neighborSet_eq_degree, h_deg_H] at hcard_e
  change H'.degree x + 1 = _ at hcard_e
  change H'.degree x = _
  split_ifs at hcard_e ⊢ <;> omega

/-- Exact degree formula for every vertex `x` of `puncturedOrthogonalityGraph F z u v` when `z` is
self-orthogonal and `u, v` are distinct neighbors of `z` in `orthogonalityGraph F`. -/
theorem degree_puncturedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (x : {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (puncturedOrthogonalityGraph F z u v).degree x =
      if (orthogonalityGraph F).Adj z x.1 then
        Fintype.card F
      else if (orthogonalityGraph F).Adj u x.1 ∨ (orthogonalityGraph F).Adj v x.1 then
        if IsSelfOrthogonal x.1 then Fintype.card F - 1 else Fintype.card F
      else
        if IsSelfOrthogonal x.1 then Fintype.card F else Fintype.card F + 1 := by
  classical
  let H' := puncturedOrthogonalityGraph F z u v
  let H := orthogonalityGraph F
  have h_deg_H : H.degree x.1 =
      if IsSelfOrthogonal x.1 then Fintype.card F else Fintype.card F + 1 :=
    degree_orthogonalityGraph x.1
  by_cases hzx : H.Adj z x.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzx h)]
    have hx_not_self : ¬ IsSelfOrthogonal x.1 :=
      not_selfOrthogonal_of_adj_selfOrthogonal hz hzx
    have hx_deg : H.degree x.1 = Fintype.card F + 1 := by
      rw [h_deg_H, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_self)]
    have hy_not_uv_adj : ∀ y : {w // w ≠ z}, H.Adj x.1 y.1 →
        ¬ ((H.Adj u x.1 ∧ H.Adj v y.1) ∨ (H.Adj v x.1 ∧ H.Adj u y.1)) := by
      rintro _ _ (⟨hux, -⟩ | ⟨hvx, -⟩)
      · exact orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hzx hux
      · exact orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hv hzx hvx
    let e : H'.neighborSet x ⊕ Unit ≃ H.neighborSet x.1 :=
      { toFun := Sum.elim (fun y ↦ ⟨y.1.1, y.2.1⟩) (fun _ ↦ ⟨z, hzx.symm⟩)
        invFun := fun y ↦
          if hyz : y.1 = z then Sum.inr ()
          else Sum.inl ⟨⟨y.1, hyz⟩, ⟨y.2, hy_not_uv_adj ⟨y.1, hyz⟩ y.2⟩⟩
        left_inv := fun s ↦ by
          rcases s with y | ⟨⟩
          · dsimp only [Sum.elim_inl]
            split_ifs with h
            · exact absurd h y.1.2
            · rfl
          · simp
        right_inv := fun y ↦ by
          dsimp only; split_ifs with h
          · exact SetCoe.ext h.symm
          · rfl }
    have hcard_e := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_unit, SimpleGraph.card_neighborSet_eq_degree,
      SimpleGraph.card_neighborSet_eq_degree, hx_deg] at hcard_e
    change H'.degree x = Fintype.card F
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzx)]
    by_cases hxuv : H.Adj u x.1 ∨ H.Adj v x.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxuv h)]
      rcases hxuv with hux | hvx
      · exact degree_punctured_of_adj_u hz hu hv huv x hzx hux
      · have hdeg_eq : H'.degree x = (puncturedOrthogonalityGraph F z v u).degree x := by
          dsimp only [H']
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet,
            puncturedOrthogonalityGraph_comm F z u v]
        exact hdeg_eq.trans (degree_punctured_of_adj_u hz hv hu huv.symm x hzx hvx)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxuv)]
      push Not at hxuv
      let e : H'.neighborSet x ≃ H.neighborSet x.1 :=
        { toFun := fun y ↦ ⟨y.1.1, y.2.1⟩
          invFun := fun y ↦
            let hyx : H.Adj x.1 y.1 := y.2
            let hyz : y.1 ≠ z := fun h ↦ hzx (by have h' := hyx.symm; rw [h] at h'; exact h')
            ⟨⟨y.1, hyz⟩, ⟨hyx, by
              rintro (⟨hux, -⟩ | ⟨hvx, -⟩)
              · exact hxuv.1 hux
              · exact hxuv.2 hvx⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
        SimpleGraph.card_neighborSet_eq_degree, h_deg_H]

/-- Minimum degree of `puncturedOrthogonalityGraph F z u v` equals `q - 1` if and only if
there exists a self-orthogonal vertex `y ≠ z` adjacent to `u` or `v` in `orthogonalityGraph F`. -/
theorem minDegree_puncturedOrthogonalityGraph_eq_sub_one_iff {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (puncturedOrthogonalityGraph F z u v).minDegree = Fintype.card F - 1 ↔
      ∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
        ((orthogonalityGraph F).Adj u y ∨ (orthogonalityGraph F).Adj v y) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnonempty : Nonempty {x : Projectivization F (Fin 3 → F) // x ≠ z} :=
    ⟨⟨u, hu.1.symm⟩⟩
  have hdeg_ge : ∀ x : {x // x ≠ z},
      Fintype.card F - 1 ≤ (puncturedOrthogonalityGraph F z u v).degree x := fun x ↦ by
    rw [degree_puncturedOrthogonalityGraph hz hu hv huv x]
    split_ifs <;> omega
  constructor
  · intro hmin
    obtain ⟨x, hx⟩ := (puncturedOrthogonalityGraph F z u v).exists_minimal_degree_vertex
    rw [hmin] at hx
    have hx_deg := degree_puncturedOrthogonalityGraph hz hu hv huv x
    change Fintype.card F - 1 = (puncturedOrthogonalityGraph F z u v).degree x at hx
    rw [← hx] at hx_deg
    by_cases hzx : (orthogonalityGraph F).Adj z x.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzx h)] at hx_deg; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzx)] at hx_deg
      by_cases huv_x : (orthogonalityGraph F).Adj u x.1 ∨ (orthogonalityGraph F).Adj v x.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv_x h)] at hx_deg
        by_cases hxself : IsSelfOrthogonal x.1
        · exact ⟨x.1, x.2, hxself, huv_x⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxself)] at hx_deg; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv_x)] at hx_deg
        split_ifs at hx_deg <;> omega
  · rintro ⟨y, hyz, hyself, hyuv⟩
    have hnot_zy : ¬ (orthogonalityGraph F).Adj z y := fun hzy ↦
      not_selfOrthogonal_of_adj_selfOrthogonal hz hzy hyself
    let py : {x // x ≠ z} := ⟨y, hyz⟩
    have hpy_deg : (puncturedOrthogonalityGraph F z u v).degree py = Fintype.card F - 1 := by
      rw [degree_puncturedOrthogonalityGraph hz hu hv huv py,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_zy),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyuv h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hyself h)]
    exact le_antisymm (hpy_deg ▸ (puncturedOrthogonalityGraph F z u v).minDegree_le_degree py)
      (SimpleGraph.le_minDegree_of_forall_le_degree _ _ hdeg_ge)

/-- When no self-orthogonal vertex `y ≠ z` is adjacent to `u` or `v`, the minimum degree of
`puncturedOrthogonalityGraph F z u v` equals `Fintype.card F` (i.e. $q$, not $q - 1$). -/
theorem minDegree_puncturedOrthogonalityGraph_eq_card_of_no_selfOrthogonal {F : Type*} [Field F]
    [Fintype F] {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hnone : ¬ ∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
      ((orthogonalityGraph F).Adj u y ∨ (orthogonalityGraph F).Adj v y)) :
    (puncturedOrthogonalityGraph F z u v).minDegree = Fintype.card F := by
  classical
  have hnonempty : Nonempty {x : Projectivization F (Fin 3 → F) // x ≠ z} :=
    ⟨⟨u, hu.1.symm⟩⟩
  let pu : {x // x ≠ z} := ⟨u, hu.1.symm⟩
  have hpu_deg : (puncturedOrthogonalityGraph F z u v).degree pu = Fintype.card F := by
    rw [degree_puncturedOrthogonalityGraph hz hu hv huv pu,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  refine le_antisymm (hpu_deg ▸ (puncturedOrthogonalityGraph F z u v).minDegree_le_degree pu) ?_
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
  rw [degree_puncturedOrthogonalityGraph hz hu hv huv x]
  split_ifs with hzx huv_x hself
  · exact le_rfl
  · exfalso; exact hnone ⟨x.1, x.2, hself, huv_x⟩
  · exact le_rfl
  · exact le_rfl
  · exact Nat.le_succ _

private lemma vecDot_linear_right {F : Type*} [Field F] (u : Fin 3 → F) (a b : F)
    (x y : Fin 3 → F) :
    vecDot u (a • x - b • y) = a * vecDot u x - b * vecDot u y := by
  simp only [vecDot_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma vecDot_linear_self {F : Type*} [Field F] (a b : F) (x y : Fin 3 → F) :
    vecDot (a • x - b • y) (a • x - b • y) =
      a ^ 2 * vecDot x x - 2 * a * b * vecDot x y + b ^ 2 * vecDot y y := by
  simp only [vecDot_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Over any field of characteristic not $2$, for every self-orthogonal point `z` and neighbor `u`
of `z` in `orthogonalityGraph F`, there exists a second self-orthogonal point `y ≠ z` adjacent to
`u`. -/
theorem exists_selfOrthogonal_neighbor_of_char_ne_two {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {z u : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u) :
    ∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
      (orthogonalityGraph F).Adj u y := by
  classical
  have hnot_u : vecDot u.rep u.rep ≠ 0 :=
    fun h ↦ not_selfOrthogonal_of_adj_selfOrthogonal hz hu (isSelfOrthogonal_iff.mpr h)
  have hzr0 : vecDot z.rep z.rep = 0 := isSelfOrthogonal_iff.mp hz
  have hzu0 : vecDot z.rep u.rep = 0 := hu.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, z.rep i ≠ 0 := Function.ne_iff.mp z.rep_ne_zero
  let e : Fin 3 → F := Pi.single i 1
  have hze : vecDot z.rep e ≠ 0 := by
    have hval : vecDot z.rep e = z.rep i := by fin_cases i <;> simp [e, vecDot_def]
    rw [hval]; exact hi
  let w : Fin 3 → F := vecDot u.rep u.rep • e - vecDot u.rep e • u.rep
  have huw : vecDot u.rep w = 0 := by
    dsimp only [w]; rw [vecDot_linear_right]; ring
  have hzw : vecDot z.rep w ≠ 0 := by
    have hval : vecDot z.rep w = vecDot u.rep u.rep * vecDot z.rep e := by
      dsimp only [w]; rw [vecDot_linear_right, hzu0]; ring
    rw [hval]; exact mul_ne_zero hnot_u hze
  let vt : Fin 3 → F := (2 * vecDot z.rep w) • w - vecDot w w • z.rep
  have hzvt : vecDot z.rep vt ≠ 0 := by
    have hval : vecDot z.rep vt = 2 * vecDot z.rep w ^ 2 := by
      dsimp only [vt]; rw [vecDot_linear_right, hzr0]; ring
    rw [hval]; exact mul_ne_zero h2 (pow_ne_zero 2 hzw)
  have hvt_ne : vt ≠ 0 := fun h0 ↦ hzvt (by simp [h0, vecDot_def])
  let y := Projectivization.mk F vt hvt_ne
  have hy_self : IsSelfOrthogonal y := by
    rw [isSelfOrthogonal_mk]
    dsimp only [vt]; rw [vecDot_linear_self, vecDot_comm w z.rep, hzr0]; ring
  have hyz : y ≠ z := fun hyz_eq ↦ hzvt <| by
    have hmk : Projectivization.mk F vt hvt_ne = Projectivization.mk F z.rep z.rep_ne_zero :=
      hyz_eq.trans z.mk_rep.symm
    exact (vecDot_eq_zero_of_mk_eq
      (rfl : Projectivization.mk F z.rep z.rep_ne_zero =
        Projectivization.mk F z.rep z.rep_ne_zero) hmk).mpr hzr0
  have huy_dot : vecDot u.rep y.rep = 0 := by
    have huvt : vecDot u.rep vt = 0 := by
      dsimp only [vt]; rw [vecDot_linear_right, huw, vecDot_comm u.rep z.rep, hzu0]; ring
    exact (vecDot_eq_zero_of_mk_eq
      (rfl : Projectivization.mk F u.rep u.rep_ne_zero =
        Projectivization.mk F u.rep u.rep_ne_zero) y.mk_rep).mpr huvt
  have huy_ne : u ≠ y := fun h ↦
    not_selfOrthogonal_of_adj_selfOrthogonal hz hu (h ▸ hy_self)
  exact ⟨y, hyz, hy_self, huy_ne, huy_dot⟩

/-- For every finite field $F$ with $|F| = q \ge 4$, there exist a self-orthogonal point `z`, two
distinct neighbors `u, v` of `z` in `orthogonalityGraph F`, and a self-orthogonal vertex `y ≠ z`
adjacent to `u` so that `puncturedOrthogonalityGraph F z u v` achieves minimum degree $q - 1$. -/
theorem exists_valid_puncture_of_four_le_card {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    ∃ z u v y : Projectivization F (Fin 3 → F),
      IsSelfOrthogonal z ∧
      (orthogonalityGraph F).Adj z u ∧
      (orthogonalityGraph F).Adj z v ∧
      u ≠ v ∧
      y ≠ z ∧ IsSelfOrthogonal y ∧
      (orthogonalityGraph F).Adj u y := by
  classical
  by_cases h2 : (2 : F) = 0
  · have h11 : (1 : F) + 1 = 0 := by linear_combination h2
    let v1 : Fin 3 → F := fun | 0 => 1 | 1 => 1 | 2 => 0
    let v2 : Fin 3 → F := fun | 0 => 1 | 1 => 0 | 2 => 1
    have hv1 : v1 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hv2 : v2 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    let z := Projectivization.mk F v1 hv1
    let z2 := Projectivization.mk F v2 hv2
    have hz : IsSelfOrthogonal z := by rw [isSelfOrthogonal_mk]; simp [vecDot_def, v1, h11]
    have hz2 : IsSelfOrthogonal z2 := by rw [isSelfOrthogonal_mk]; simp [vecDot_def, v2, h11]
    have hzz2 : z ≠ z2 := fun h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F v1 v2 hv1 hv2).mp h
      have h2' : c = 0 := by simpa [v1, v2] using congr_fun hc 2
      have h0' : c = 1 := by simpa [v1, v2] using congr_fun hc 0
      exact one_ne_zero (h0'.symm.trans h2')
    have hnot_z2 : ¬ (orthogonalityGraph F).Adj z z2 := fun h ↦
      not_selfOrthogonal_of_adj_selfOrthogonal hz h hz2
    obtain ⟨u, ⟨hzu, hz2u⟩, -⟩ :=
      exists_unique_orthogonality_neighbor_of_not_adj_selfOrthogonal hzz2.symm hnot_z2
    let S := ((orthogonalityGraph F).neighborFinset z).erase u
    have hScard : 3 ≤ #S := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hzu),
        card_orthogonality_neighbors_selfOrthogonal z hz]
      omega
    obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    obtain ⟨hvu, hvz_mem⟩ := Finset.mem_erase.mp hvS
    exact ⟨z, u, v, z2, hz, hzu, (SimpleGraph.mem_neighborFinset _ _ _).mp hvz_mem,
      hvu.symm, hzz2.symm, hz2, hz2u.symm⟩
  · obtain ⟨z, hz⟩ := exists_isSelfOrthogonal F
    have hcardNz : #((orthogonalityGraph F).neighborFinset z) = Fintype.card F :=
      card_orthogonality_neighbors_selfOrthogonal z hz
    obtain ⟨u, huN, v, hvN, huv⟩ := Finset.one_lt_card.mp
      (by omega : 1 < #((orthogonalityGraph F).neighborFinset z))
    have hu := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
    have hv := (SimpleGraph.mem_neighborFinset _ _ _).mp hvN
    obtain ⟨y, hyz, hyself, huy⟩ := exists_selfOrthogonal_neighbor_of_char_ne_two h2 hz hu
    exact ⟨z, u, v, y, hz, hu, hv, huv, hyz, hyself, huy⟩

/-! ### 3. Connectedness, Endpoint Distance $4$, and Diameter $4$ of $H_q'$ -/

private lemma exists_neighbor_avoiding_two {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hq : 4 ≤ Fintype.card F)
    (x p : {w : Projectivization F (Fin 3 → F) // w ≠ z})
    (h_one : ∃ s : Finset {w : Projectivization F (Fin 3 → F) // w ≠ z}, #s ≤ 2 ∧
      ∀ a : {w // w ≠ z}, (puncturedOrthogonalityGraph F z u v).Adj x a →
        (a.1 = p.1 ∨ (orthogonalityGraph F).Adj p.1 a.1) → a ∈ s) :
    ∃ a : {w : Projectivization F (Fin 3 → F) // w ≠ z},
      (puncturedOrthogonalityGraph F z u v).Adj x a ∧
      a.1 ≠ p.1 ∧ ¬ (orthogonalityGraph F).Adj p.1 a.1 := by
  classical
  let H' := puncturedOrthogonalityGraph F z u v
  obtain ⟨s, hs_card, hs_mem⟩ := h_one
  have hdeg : 3 ≤ #(H'.neighborFinset x) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      degree_puncturedOrthogonalityGraph hz hu hv huv x]
    split_ifs <;> omega
  have hsub : ∃ a ∈ H'.neighborFinset x, a ∉ s := by
    by_contra! hsub_s
    have hle : #(H'.neighborFinset x) ≤ #s := Finset.card_le_card hsub_s
    omega
  obtain ⟨a, ha, ha_not_s⟩ := hsub
  rw [SimpleGraph.mem_neighborFinset] at ha
  refine ⟨a, ha, fun h ↦ ha_not_s (hs_mem a ha (Or.inl h)),
    fun h ↦ ha_not_s (hs_mem a ha (Or.inr h))⟩

private lemma exists_adj_of_degree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (h : 0 < G.degree x) : ∃ y : V, G.Adj x y := by
  rw [← G.card_neighborFinset_eq_degree] at h
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h
  exact ⟨y, (G.mem_neighborFinset x y).mp hy⟩

private lemma punctured_adj_common_of_not_adj_uv {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {a : Projectivization F (Fin 3 → F)} (haz : a ≠ z)
    (hnaz : ¬ (orthogonalityGraph F).Adj z a)
    (hnau : ¬ (orthogonalityGraph F).Adj u a)
    (hnav : ¬ (orthogonalityGraph F).Adj v a) :
    ∃ b : {w : Projectivization F (Fin 3 → F) // w ≠ z},
      (puncturedOrthogonalityGraph F z u v).Adj ⟨u, hu.ne.symm⟩ b ∧
      (puncturedOrthogonalityGraph F z u v).Adj b ⟨a, haz⟩ := by
  have hau : a ≠ u := fun h ↦ hnaz (h ▸ hu)
  obtain ⟨b, ⟨hub, hab⟩, -⟩ :=
    exists_common_neighbor_orthogonalityGraph hau.symm (fun h ↦ hnau h)
  have hbz : b ≠ z := fun h ↦ hnaz (h ▸ hab.symm)
  have hnot_bv : ¬ (orthogonalityGraph F).Adj v b := fun hvb ↦
    disjoint_neighbors_punctured hu hv huv hbz ⟨hub, hvb⟩
  have hb_u_adj : (puncturedOrthogonalityGraph F z u v).Adj ⟨u, hu.ne.symm⟩ ⟨b, hbz⟩ := by
    refine ⟨hub, ?_⟩
    rintro (⟨huu, -⟩ | ⟨hvu, -⟩)
    · exact (orthogonalityGraph F).loopless.irrefl u huu
    · exact orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hv hu hvu
  have hb_a_adj : (puncturedOrthogonalityGraph F z u v).Adj ⟨b, hbz⟩ ⟨a, haz⟩ := by
    refine ⟨hab.symm, ?_⟩
    rintro (⟨-, hva⟩ | ⟨hvb, -⟩)
    · exact hnav hva
    · exact hnot_bv hvb
  exact ⟨⟨b, hbz⟩, hb_u_adj, hb_a_adj⟩

private def inCore {F : Type*} [Field F] (z u v : Projectivization F (Fin 3 → F))
    (w : {x : Projectivization F (Fin 3 → F) // x ≠ z}) : Prop :=
  ¬ (orthogonalityGraph F).Adj z w.1 ∧
    ¬ (orthogonalityGraph F).Adj u w.1 ∧
    ¬ (orthogonalityGraph F).Adj v w.1

private lemma inCore_comm {F : Type*} [Field F] {z u v : Projectivization F (Fin 3 → F)}
    {w : {x : Projectivization F (Fin 3 → F) // x ≠ z}} :
    inCore z u v w ↔ inCore z v u w := by
  dsimp only [inCore]; tauto

private lemma punctured_adj_iff_of_inCore_left {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    {r t : {x : Projectivization F (Fin 3 → F) // x ≠ z}}
    (hr : inCore z u v r) :
    (puncturedOrthogonalityGraph F z u v).Adj r t ↔
      (orthogonalityGraph F).Adj r.1 t.1 := by
  rw [puncturedOrthogonalityGraph_adj]
  exact and_iff_left (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [hr.2.1 h, hr.2.2 h])

private lemma dist_le_two_of_inCore {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    {r s : {x : Projectivization F (Fin 3 → F) // x ≠ z}}
    (hr : inCore z u v r) (hs : inCore z u v s) :
    (puncturedOrthogonalityGraph F z u v).Reachable r s ∧
      (puncturedOrthogonalityGraph F z u v).dist r s ≤ 2 := by
  by_cases hrs : r = s
  · subst hrs
    exact ⟨SimpleGraph.Reachable.refl r, by simp⟩
  · by_cases hadj : (orthogonalityGraph F).Adj r.1 s.1
    · have hadj' : (puncturedOrthogonalityGraph F z u v).Adj r s :=
        (punctured_adj_iff_of_inCore_left hr).mpr hadj
      have h1 : (puncturedOrthogonalityGraph F z u v).dist r s ≤ 1 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj' .nil)
      exact ⟨hadj'.reachable, by omega⟩
    · have hrs1 : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
      obtain ⟨w, ⟨hrw, hsw⟩, -⟩ := exists_common_neighbor_orthogonalityGraph hrs1 hadj
      have hwz : w ≠ z := fun h ↦ hr.1 (h ▸ hrw.symm)
      let pw : {x // x ≠ z} := ⟨w, hwz⟩
      have h1 : (puncturedOrthogonalityGraph F z u v).Adj r pw :=
        (punctured_adj_iff_of_inCore_left hr).mpr hrw
      have h2 : (puncturedOrthogonalityGraph F z u v).Adj pw s :=
        ((punctured_adj_iff_of_inCore_left hs).mpr hsw).symm
      let W := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)
      exact ⟨W.reachable, SimpleGraph.dist_le W⟩

private lemma dist_u_le_two_of_inCore {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {r : {x : Projectivization F (Fin 3 → F) // x ≠ z}}
    (hr : inCore z u v r) :
    (puncturedOrthogonalityGraph F z u v).Reachable ⟨u, hu.ne.symm⟩ r ∧
      (puncturedOrthogonalityGraph F z u v).dist ⟨u, hu.ne.symm⟩ r ≤ 2 := by
  obtain ⟨b, h1, h2⟩ :=
    punctured_adj_common_of_not_adj_uv hz hu hv huv r.2 hr.1 hr.2.1 hr.2.2
  let W := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)
  exact ⟨W.reachable, SimpleGraph.dist_le W⟩

private lemma dist_v_le_two_of_inCore {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {r : {x : Projectivization F (Fin 3 → F) // x ≠ z}}
    (hr : inCore z u v r) :
    (puncturedOrthogonalityGraph F z u v).Reachable ⟨v, hv.ne.symm⟩ r ∧
      (puncturedOrthogonalityGraph F z u v).dist ⟨v, hv.ne.symm⟩ r ≤ 2 := by
  rw [puncturedOrthogonalityGraph_comm F z u v]
  exact dist_u_le_two_of_inCore hz hv hu huv.symm (inCore_comm.mp hr)

private lemma exists_inCore_adj_of_adj_u {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {x : {w : Projectivization F (Fin 3 → F) // w ≠ z}}
    (hux : (orthogonalityGraph F).Adj u x.1) :
    ∃ r : {w : Projectivization F (Fin 3 → F) // w ≠ z},
      inCore z u v r ∧ (puncturedOrthogonalityGraph F z u v).Adj x r := by
  classical
  have hxu : x.1 ≠ u := hux.ne.symm
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  obtain ⟨c, -, hc_uniq⟩ := exists_unique_common_neighbor_proj hxu
  have hforb : ∃ s : Finset {w : Projectivization F (Fin 3 → F) // w ≠ z}, #s ≤ 2 ∧
      ∀ a : {w // w ≠ z}, (puncturedOrthogonalityGraph F z u v).Adj x a →
        (a.1 = pu.1 ∨ (orthogonalityGraph F).Adj pu.1 a.1) → a ∈ s := by
    by_cases hcz : c = z
    · refine ⟨{pu}, by simp, fun a hxa ha ↦ ?_⟩
      rcases ha with hau | hua
      · exact Finset.mem_singleton.mpr (Subtype.ext hau)
      · have hac : a.1 = c := hc_uniq a.1 ⟨hxa.1.2, hua.2⟩
        exact absurd (hac.trans hcz) a.2
    · refine ⟨{pu, ⟨c, hcz⟩}, (Finset.card_insert_le _ _).trans (by simp), fun a hxa ha ↦ ?_⟩
      rcases ha with hau | hua
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hau))
      · have hac : a.1 = c := hc_uniq a.1 ⟨hxa.1.2, hua.2⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext hac)))
  obtain ⟨r, hxr, hru, hnur⟩ := exists_neighbor_avoiding_two hz hu hv huv hq x pu hforb
  have hnvr : ¬ (orthogonalityGraph F).Adj v r.1 := fun hvr ↦ hxr.2 (Or.inl ⟨hux, hvr⟩)
  have hnzr : ¬ (orthogonalityGraph F).Adj z r.1 := fun hzr ↦ by
    obtain ⟨w, -, hw_uniq⟩ := exists_unique_common_neighbor_proj x.2
    have huw : u = w := hw_uniq u ⟨hux.symm.2, hu.2⟩
    have hrw : r.1 = w := hw_uniq r.1 ⟨hxr.1.2, hzr.2⟩
    exact hru (hrw.trans huw.symm)
  exact ⟨r, ⟨hnzr, hnur, hnvr⟩, hxr⟩

private lemma exists_inCore_adj_or_eq {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {x : {w : Projectivization F (Fin 3 → F) // w ≠ z}}
    (hxu : x.1 ≠ u) (hxv : x.1 ≠ v) :
    ∃ r : {w : Projectivization F (Fin 3 → F) // w ≠ z},
      inCore z u v r ∧ (r = x ∨ (puncturedOrthogonalityGraph F z u v).Adj x r) := by
  classical
  by_cases hzx : (orthogonalityGraph F).Adj z x.1
  · have hdeg : (puncturedOrthogonalityGraph F z u v).degree x = Fintype.card F := by
      rw [degree_puncturedOrthogonalityGraph hz hu hv huv x,
        ite_eq_left_iff.mpr (fun h ↦ absurd hzx h)]
    obtain ⟨r, hxr⟩ := exists_adj_of_degree_pos (puncturedOrthogonalityGraph F z u v)
      (x := x) (by omega)
    have hnzr : ¬ (orthogonalityGraph F).Adj z r.1 := fun hzr ↦
      orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hzx hzr hxr.1
    have hnur : ¬ (orthogonalityGraph F).Adj u r.1 := fun hur ↦ by
      obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hxu
      have hzw : z = w := hw z ⟨hzx.symm.2, hu.symm.2⟩
      have hrw : r.1 = w := hw r.1 ⟨hxr.1.2, hur.2⟩
      exact r.2 (hrw.trans hzw.symm)
    have hnvr : ¬ (orthogonalityGraph F).Adj v r.1 := fun hvr ↦ by
      obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hxv
      have hzw : z = w := hw z ⟨hzx.symm.2, hv.symm.2⟩
      have hrw : r.1 = w := hw r.1 ⟨hxr.1.2, hvr.2⟩
      exact r.2 (hrw.trans hzw.symm)
    exact ⟨r, ⟨hnzr, hnur, hnvr⟩, Or.inr hxr⟩
  · by_cases hux : (orthogonalityGraph F).Adj u x.1
    · obtain ⟨r, hr, hxr⟩ := exists_inCore_adj_of_adj_u hq hz hu hv huv hux
      exact ⟨r, hr, Or.inr hxr⟩
    · by_cases hvx : (orthogonalityGraph F).Adj v x.1
      · rw [puncturedOrthogonalityGraph_comm F z u v]
        obtain ⟨r, hr, hxr⟩ := exists_inCore_adj_of_adj_u hq hz hv hu huv.symm hvx
        exact ⟨r, inCore_comm.mp hr, Or.inr hxr⟩
      · exact ⟨x, ⟨hzx, hux, hvx⟩, Or.inl rfl⟩

private lemma exists_inCore {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    ∃ r₀ : {w : Projectivization F (Fin 3 → F) // w ≠ z}, inCore z u v r₀ := by
  classical
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  have hdeg : (puncturedOrthogonalityGraph F z u v).degree pu = Fintype.card F := by
    rw [degree_puncturedOrthogonalityGraph hz hu hv huv pu,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  obtain ⟨x, hux⟩ := exists_adj_of_degree_pos (puncturedOrthogonalityGraph F z u v)
    (x := pu) (by omega)
  have hxu : x.1 ≠ u := fun h ↦ hux.ne (Subtype.ext h.symm)
  have hxv : x.1 ≠ v := fun h ↦
    orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hv (h ▸ hux.1)
  obtain ⟨r₀, hr₀, -⟩ := exists_inCore_adj_or_eq hq hz hu hv huv hxu hxv
  exact ⟨r₀, hr₀⟩

/-- For any finite field $F$ with $|F| \ge 4$, self-orthogonal vertex `z`, and distinct neighbors
`u, v` of `z`, the punctured polarity graph `puncturedOrthogonalityGraph F z u v` is connected. -/
theorem connected_puncturedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (puncturedOrthogonalityGraph F z u v).Connected := by
  obtain ⟨r₀, hr₀⟩ := exists_inCore hq hz hu hv huv
  have hreach : ∀ x : {w : Projectivization F (Fin 3 → F) // w ≠ z},
      (puncturedOrthogonalityGraph F z u v).Reachable x r₀ := fun x ↦ by
    by_cases hxu : x.1 = u
    · have hx : x = ⟨u, hu.ne.symm⟩ := Subtype.ext hxu
      rw [hx]
      exact (dist_u_le_two_of_inCore hz hu hv huv hr₀).1
    · by_cases hxv : x.1 = v
      · have hx : x = ⟨v, hv.ne.symm⟩ := Subtype.ext hxv
        rw [hx]
        exact (dist_v_le_two_of_inCore hz hu hv huv hr₀).1
      · obtain ⟨r, hr, hrx⟩ := exists_inCore_adj_or_eq hq hz hu hv huv hxu hxv
        rcases hrx with rfl | hadj
        · exact (dist_le_two_of_inCore hr hr₀).1
        · exact hadj.reachable.trans (dist_le_two_of_inCore hr hr₀).1
  exact { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm, nonempty := ⟨r₀⟩ }

/-- In `puncturedOrthogonalityGraph F z u v` over a finite field with $|F| \ge 4$, the distance
between the endpoints `u` and `v` equals $4$. -/
theorem dist_puncturedOrthogonalityGraph_endpoints {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (puncturedOrthogonalityGraph F z u v).dist ⟨u, hu.ne.symm⟩ ⟨v, hv.ne.symm⟩ = 4 := by
  have hconn := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  obtain ⟨r₀, hr₀⟩ := exists_inCore hq hz hu hv huv
  have hle : (puncturedOrthogonalityGraph F z u v).dist ⟨u, hu.ne.symm⟩ ⟨v, hv.ne.symm⟩ ≤ 4 := by
    have h1 := (dist_u_le_two_of_inCore hz hu hv huv hr₀).2
    have h2 := (dist_v_le_two_of_inCore hz hu hv huv hr₀).2
    have htri := hconn.dist_triangle (u := ⟨u, hu.ne.symm⟩) (v := r₀) (w := ⟨v, hv.ne.symm⟩)
    rw [(puncturedOrthogonalityGraph F z u v).dist_comm (u := r₀) (v := ⟨v, hv.ne.symm⟩)] at htri
    omega
  have hno_short : ∀ (p1 p2 : {w // w ≠ z})
      (W : (puncturedOrthogonalityGraph F z u v).Walk p1 p2),
      p1 = ⟨u, hu.ne.symm⟩ → p2 = ⟨v, hv.ne.symm⟩ → 4 ≤ W.length := by
    intro p1 p2 W hp1 hp2
    match p1, p2, W with
    | _, _, .nil =>
      exact absurd (congrArg Subtype.val (hp1.symm.trans hp2)) huv
    | _, _, .cons h1 .nil =>
      subst hp1; subst hp2
      exact absurd h1.1 (orthogonalityGraph_not_adj_neighbor_of_selfOrthogonal hz hu hv)
    | _, _, .cons (v := a) h1 (.cons h2 .nil) =>
      subst hp1; subst hp2
      exact absurd ⟨h1.1, h2.1.symm⟩ (disjoint_neighbors_punctured hu hv huv a.2)
    | _, _, .cons h1 (.cons h2 (.cons h3 .nil)) =>
      subst hp1; subst hp2
      exact absurd (Or.inl ⟨h1.1, h3.1.symm⟩) h2.2
    | _, _, .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨W, hW⟩ := hconn.exists_walk_length_eq_dist ⟨u, hu.ne.symm⟩ ⟨v, hv.ne.symm⟩
  exact le_antisymm hle (hW ▸ hno_short _ _ W rfl rfl)

/-- For any finite field $F$ with $|F| \ge 4$, self-orthogonal vertex `z`, and distinct neighbors
`u, v` of `z`, the diameter of `puncturedOrthogonalityGraph F z u v` equals $4$. -/
theorem diam_puncturedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (puncturedOrthogonalityGraph F z u v).diam = 4 := by
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  have hconn := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have : Nonempty {w : Projectivization F (Fin 3 → F) // w ≠ z} := ⟨pu⟩
  have hend : (puncturedOrthogonalityGraph F z u v).dist pu pv = 4 :=
    dist_puncturedOrthogonalityGraph_endpoints hq hz hu hv huv
  have hge : 4 ≤ (puncturedOrthogonalityGraph F z u v).diam :=
    hend ▸ SimpleGraph.dist_le_diam hconn.ediam_ne_top
  have hpair_le : ∀ x y : {w // w ≠ z}, (puncturedOrthogonalityGraph F z u v).dist x y ≤ 4 := by
    have h_end_core : ∀ p : {w // w ≠ z}, (p = pu ∨ p = pv) →
        ∀ r : {w // w ≠ z}, inCore z u v r →
          (puncturedOrthogonalityGraph F z u v).dist p r ≤ 2 := by
      rintro p (rfl | rfl) r hr
      · exact (dist_u_le_two_of_inCore hz hu hv huv hr).2
      · exact (dist_v_le_two_of_inCore hz hu hv huv hr).2
    intro x y
    by_cases hxp : x = pu ∨ x = pv
    · by_cases hyp : y = pu ∨ y = pv
      · rcases hxp with rfl | rfl <;> rcases hyp with rfl | rfl
        · simp
        · exact hend.le
        · rw [(puncturedOrthogonalityGraph F z u v).dist_comm]; exact hend.le
        · simp
      · push Not at hyp
        obtain ⟨ry, hry, hxy⟩ := exists_inCore_adj_or_eq hq hz hu hv huv
          (fun h ↦ hyp.1 (Subtype.ext h)) (fun h ↦ hyp.2 (Subtype.ext h))
        have h1 := h_end_core x hxp ry hry
        have h2 : (puncturedOrthogonalityGraph F z u v).dist ry y ≤ 1 := by
          rcases hxy with rfl | hadj
          · simp
          · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm .nil)
        have htri := hconn.dist_triangle (u := x) (v := ry) (w := y)
        omega
    · push Not at hxp
      obtain ⟨rx, hrx, hxx⟩ := exists_inCore_adj_or_eq hq hz hu hv huv
        (fun h ↦ hxp.1 (Subtype.ext h)) (fun h ↦ hxp.2 (Subtype.ext h))
      have hx1 : (puncturedOrthogonalityGraph F z u v).dist x rx ≤ 1 := by
        rcases hxx with rfl | hadj
        · simp
        · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
      by_cases hyp : y = pu ∨ y = pv
      · have h2 : (puncturedOrthogonalityGraph F z u v).dist rx y ≤ 2 := by
          rw [(puncturedOrthogonalityGraph F z u v).dist_comm]
          exact h_end_core y hyp rx hrx
        have htri := hconn.dist_triangle (u := x) (v := rx) (w := y)
        omega
      · push Not at hyp
        obtain ⟨ry, hry, hyy⟩ := exists_inCore_adj_or_eq hq hz hu hv huv
          (fun h ↦ hyp.1 (Subtype.ext h)) (fun h ↦ hyp.2 (Subtype.ext h))
        have hmid := (dist_le_two_of_inCore hrx hry).2
        have hy1 : (puncturedOrthogonalityGraph F z u v).dist ry y ≤ 1 := by
          rcases hyy with rfl | hadj
          · simp
          · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm .nil)
        have htri1 := hconn.dist_triangle (u := x) (v := rx) (w := y)
        have htri2 := hconn.dist_triangle (u := rx) (v := ry) (w := y)
        omega
  obtain ⟨a, b, hab⟩ := (puncturedOrthogonalityGraph F z u v).exists_dist_eq_diam
  exact le_antisymm (hab ▸ hpair_le a b) hge

end PuncturedPolarityGraph

/-! ### 4. Characteristic-$2$ Nucleus and $\mathbb{F}_4$ Minimum-Degree Counterexample -/

section CharacteristicTwo

/-- The nucleus $[1 : 1 : 1]$ of the standard symmetric bilinear form on $F^3$. -/
def charTwoNucleus (F : Type*) [Field F] : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F (fun _ ↦ 1) (fun h ↦ one_ne_zero (congr_fun h 0))

/-- In characteristic $2$, a point of $\mathbb{P}^2(F)$ is self-orthogonal if and only if it is
adjacent to the nucleus `[1 : 1 : 1]` in `orthogonalityGraph F`. -/
theorem isSelfOrthogonal_iff_adj_charTwoNucleus {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (w : Projectivization F (Fin 3 → F)) :
    IsSelfOrthogonal w ↔ (orthogonalityGraph F).Adj (charTwoNucleus F) w := by
  have h11 : (1 : F) + 1 = 0 := by linear_combination h2
  have hnuc_not_self : ¬ IsSelfOrthogonal (charTwoNucleus F) := by
    rw [charTwoNucleus, isSelfOrthogonal_mk]
    have hd : vecDot (fun _ : Fin 3 ↦ (1 : F)) (fun _ ↦ 1) = 1 := by
      simp only [vecDot_def]; linear_combination h11
    rw [hd]
    exact one_ne_zero
  have hsq : ∀ v : Fin 3 → F, vecDot v v = (vecDot (fun _ ↦ 1) v) ^ 2 := fun v ↦ by
    simp only [vecDot_def]
    linear_combination -(v 0 * v 1 + v 0 * v 2 + v 1 * v 2) * h2
  rw [← w.mk_rep, isSelfOrthogonal_mk, charTwoNucleus, orthogonalityGraph_adj_mk]
  constructor
  · intro h0
    have hdot0 : vecDot (fun _ ↦ 1) w.rep = 0 := sq_eq_zero_iff.mp ((hsq w.rep).symm.trans h0)
    refine ⟨fun heq ↦ hnuc_not_self ?_, hdot0⟩
    rw [charTwoNucleus, heq, isSelfOrthogonal_mk]
    exact h0
  · rintro ⟨-, hdot0⟩
    rw [hsq, hdot0, sq, zero_mul]

private lemma exists_nonNucleus_minDegree_eq_card_of_char_two {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (hq : 4 ≤ Fintype.card F) :
    ∃ z u v : Projectivization F (Fin 3 → F),
      IsSelfOrthogonal z ∧
      (orthogonalityGraph F).Adj z u ∧
      (orthogonalityGraph F).Adj z v ∧
      u ≠ v ∧
      u ≠ charTwoNucleus F ∧
      v ≠ charTwoNucleus F ∧
      ¬ (∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
        ((orthogonalityGraph F).Adj u y ∨ (orthogonalityGraph F).Adj v y)) := by
  classical
  have h11 : (1 : F) + 1 = 0 := by linear_combination h2
  let zv : Fin 3 → F := fun | 0 => 1 | 1 => 1 | 2 => 0
  have hzv : zv ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  let z := Projectivization.mk F zv hzv
  have hz : IsSelfOrthogonal z := by
    rw [isSelfOrthogonal_mk]; simp [vecDot_def, zv, h11]
  have hznuc : (orthogonalityGraph F).Adj z (charTwoNucleus F) :=
    ((isSelfOrthogonal_iff_adj_charTwoNucleus h2 z).mp hz).symm
  let T : Finset (Projectivization F (Fin 3 → F)) :=
    ((orthogonalityGraph F).neighborFinset z).erase (charTwoNucleus F)
  have hTcard : 3 ≤ #T := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hznuc),
      card_orthogonality_neighbors_selfOrthogonal z hz]
    omega
  obtain ⟨u, huT, v, hvT, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #T)
  obtain ⟨hu_nuc, huz_mem⟩ := Finset.mem_erase.mp huT
  obtain ⟨hv_nuc, hvz_mem⟩ := Finset.mem_erase.mp hvT
  have hu : (orthogonalityGraph F).Adj z u := (SimpleGraph.mem_neighborFinset _ _ _).mp huz_mem
  have hv : (orthogonalityGraph F).Adj z v := (SimpleGraph.mem_neighborFinset _ _ _).mp hvz_mem
  refine ⟨z, u, v, hz, hu, hv, huv, hu_nuc, hv_nuc, ?_⟩
  rintro ⟨y, hyz, hyself, hyuv⟩
  have hynuc : (orthogonalityGraph F).Adj (charTwoNucleus F) y :=
    (isSelfOrthogonal_iff_adj_charTwoNucleus h2 y).mp hyself
  rcases hyuv with huy | hvy
  · obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hu_nuc
    exact hyz ((hw y ⟨huy.2, hynuc.2⟩).trans (hw z ⟨hu.symm.2, hznuc.symm.2⟩).symm)
  · obtain ⟨w, -, hw⟩ := exists_unique_common_neighbor_proj hv_nuc
    exact hyz ((hw y ⟨hvy.2, hynuc.2⟩).trans (hw z ⟨hv.symm.2, hznuc.symm.2⟩).symm)

/-- Over $\mathbb{F}_4$ (`GaloisField 2 2`, $q = 4$, $\delta = q - 1 = 3$), choosing neighbors
$u, v$ of a self-orthogonal point $z$ that both avoid the nucleus `[1 : 1 : 1]` leaves no
self-orthogonal vertex adjacent to $u$ or $v$ other than $z$, yielding
`(puncturedOrthogonalityGraph (GaloisField 2 2) z u v).minDegree = 4` ($\ne 3$). -/
theorem exists_charTwo_nonNucleus_minDegree_ne :
    ∃ z u v : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2),
      IsSelfOrthogonal z ∧
      (orthogonalityGraph (GaloisField 2 2)).Adj z u ∧
      (orthogonalityGraph (GaloisField 2 2)).Adj z v ∧
      u ≠ v ∧
      ¬ (∃ y : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2),
        y ≠ z ∧ IsSelfOrthogonal y ∧
          ((orthogonalityGraph (GaloisField 2 2)).Adj u y ∨
           (orthogonalityGraph (GaloisField 2 2)).Adj v y)) ∧
      (puncturedOrthogonalityGraph (GaloisField 2 2) z u v).minDegree = 4 := by
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  obtain ⟨z, u, v, hz, hu, hv, huv, -, -, hnone⟩ :=
    exists_nonNucleus_minDegree_eq_card_of_char_two (F := GaloisField 2 2) h2 (by omega)
  refine ⟨z, u, v, hz, hu, hv, huv, hnone, ?_⟩
  rw [minDegree_puncturedOrthogonalityGraph_eq_card_of_no_selfOrthogonal hz hu hv huv hnone, hcard]

end CharacteristicTwo

end Papers.arxiv_2106_02500
