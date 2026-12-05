module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2109_12620.Defs

import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Derived Residuals and Subnormal $p$-Step Chains on $n$-Slices

This module develops the derived residual $D^\infty(H)$ of a subgroup, its slicewise extension
$D^\infty(\bar{\mathcal{S}})$ on $n$-slices, and the subnormal prime-power step relation
`SlicePStep` underlying Proposition 5.6 (lines 959–974) of Ibrahima Tounkara, *Simplicial Burnside
ring* (`arXiv:2109.12620`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12620.derivedResidual`: the derived residual $D^\infty(H) =
  \bigcap_{k \in \mathbb{N}} D^k(H)$ of a subgroup $H \le G$.
- `Papers.arxiv_2109_12620.derivedResidual_le`,
  `Papers.arxiv_2109_12620.derivedResidual_mono`,
  `Papers.arxiv_2109_12620.derivedResidual_conj`,
  `Papers.arxiv_2109_12620.derivedResidual_characteristic`,
  `Papers.arxiv_2109_12620.derivedResidual_eq_bot_iff_isSolvable`,
  `Papers.arxiv_2109_12620.derivedResidual_commutator_eq_self`,
  `Papers.arxiv_2109_12620.derivedResidual_eq_of_normal_isSolvable_quotient`,
  `Papers.arxiv_2109_12620.derivedResidual_mulSubgroup_of_isPGroup`: lattice, conjugation,
  characteristicity, solvability, perfectness, and solvable/$p$-quotient invariance of
  $D^\infty(H)$.
- `Papers.arxiv_2109_12620.sliceDerivedResidual`: the coordinatewise derived residual
  $D^\infty(\bar{\mathcal{S}}) = (D^\infty(S_0), \dots, D^\infty(S_n))$ on `Slice n G`.
- `Papers.arxiv_2109_12620.SlicePStep`, `Papers.arxiv_2109_12620.SlicePStepChain`: elementary
  $p$-group extension step $\bar{\mathcal{S}} \mapsto P\bar{\mathcal{S}}$ for
  $P \le N_G(\bar{\mathcal{S}})$ and the equivalence relation it generates.
- `Papers.arxiv_2109_12620.exists_normal_prime_quotient_of_derivedResidual_lt`,
  `Papers.arxiv_2109_12620.exists_reflTransGen_slicePStep_zero_derivedResidual`,
  `Papers.arxiv_2109_12620.exists_eqvGen_slicePStep_sliceDerivedResidual`: extraction of normal
  prime-index steps, unconditional directed reduction at coordinate $0$, and repaired symmetric
  chain reduction of $D^\infty(\bar{\mathcal{S}})$ to $\bar{\mathcal{S}}$ under normality of
  each $D^\infty(S_j)$ in $S_n$.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 5,
  Proposition 5.6, L959–974):
  - `derivedResidual`, `sliceDerivedResidual`: $D^\infty(H)$ and $D^\infty(\bar{\mathcal{S}})$.
  - `exists_reflTransGen_slicePStep_zero_derivedResidual`: unconditional reduction of the $0$-th
    coordinate $S_0$ to $D^\infty(S_0)$ by directed `SlicePStep` steps.
  - `exists_eqvGen_slicePStep_sliceDerivedResidual`: symmetric `SlicePStep` chain connecting
    $D^\infty(\bar{\mathcal{S}})$ to $\bar{\mathcal{S}}$ when each $D^\infty(S_j)$ is normal in
    $S_n$, reflecting the symmetric relation $\overline{I}_{\bar{\mathcal{K}}_{i-1},0} \cap
    \overline{I}_{\bar{\mathcal{K}}_i,0} \neq \emptyset$ in the source proof together with the
    additional normality hypothesis required for coordinates $j \ge 1$.
  - `exists_slice_normal_derivedResidual_not_reflTransGen_slicePStep`: demonstrates on the
    $1$-slice $(\bot, \top)$ of `Equiv.Perm (Fin 2)` that directed
    `Relation.ReflTransGen SlicePStep` does not connect $D^\infty(\bar{\mathcal{S}})$ to
    $\bar{\mathcal{S}}$ in general even under the normality hypothesis.
-/

public section

namespace Papers.arxiv_2109_12620

open scoped Pointwise commutatorElement Papers.arxiv_2109_12620

/-! ### Derived residual $D^\infty(H)$ of a subgroup -/

section DerivedResidual

/-- The derived residual $D^\infty(H) = \bigcap_{k \in \mathbb{N}} D^k(H)$ of a subgroup
$H \le G$, viewed as a subgroup of $G$. -/
def derivedResidual {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  ⨅ k : ℕ, (Subgroup.derivedSeries H k).map H.subtype

lemma derivedResidual_def {G : Type*} [Group G] (H : Subgroup G) :
    derivedResidual H = ⨅ k : ℕ, (Subgroup.derivedSeries H k).map H.subtype := by
  rfl

@[simp]
theorem mem_derivedResidual_iff {G : Type*} [Group G] {H : Subgroup G} {x : G} :
    x ∈ derivedResidual H ↔ ∀ k : ℕ, x ∈ (Subgroup.derivedSeries H k).map H.subtype := by
  rw [derivedResidual_def, Subgroup.mem_iInf]

theorem derivedResidual_le {G : Type*} [Group G] (H : Subgroup G) : derivedResidual H ≤ H := by
  refine (iInf_le (fun k ↦ (Subgroup.derivedSeries H k).map H.subtype) 0).trans_eq ?_
  rw [Subgroup.derivedSeries_zero, Subgroup.map_top, H.range_subtype]

theorem derivedResidual_mono {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    derivedResidual H ≤ derivedResidual K := by
  refine le_iInf fun k ↦ (iInf_le (fun k ↦ (Subgroup.derivedSeries H k).map H.subtype) k).trans ?_
  have hsub : H.subtype = K.subtype.comp (Subgroup.inclusion h) := by
    ext ⟨x, hx⟩; rfl
  rw [hsub, ← Subgroup.map_map]
  exact Subgroup.map_mono (Subgroup.map_derivedSeries_le_derivedSeries (Subgroup.inclusion h) k)

theorem derivedResidual_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (H : Subgroup G) :
    derivedResidual (H.map e.toMonoidHom) = (derivedResidual H).map e.toMonoidHom := by
  let eH : H ≃* H.map e.toMonoidHom := H.equivMapOfInjective e.toMonoidHom e.injective
  have hcomm :
      (H.map e.toMonoidHom).subtype.comp eH.toMonoidHom = e.toMonoidHom.comp H.subtype := by
    ext ⟨x, hx⟩; rfl
  ext y
  rw [mem_derivedResidual_iff, Subgroup.mem_map_equiv]
  simp only [mem_derivedResidual_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← Subgroup.map_derivedSeries_eq (f := eH.toMonoidHom) eH.surjective k, Subgroup.map_map,
    hcomm, ← Subgroup.map_map, Subgroup.mem_map_equiv]

private lemma conj_smul_eq_map {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map_equiv]
  rfl

theorem derivedResidual_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    derivedResidual (MulAut.conj g • H) = MulAut.conj g • derivedResidual H := by
  rw [conj_smul_eq_map, conj_smul_eq_map]
  exact derivedResidual_map_mulEquiv (MulAut.conj g) H

theorem derivedResidual_subgroupOf_eq_iInf {G : Type*} [Group G] (H : Subgroup G) :
    (derivedResidual H).subgroupOf H = ⨅ k : ℕ, Subgroup.derivedSeries H k := by
  rw [derivedResidual_def, Subgroup.subgroupOf, Subgroup.comap_iInf]
  refine iInf_congr fun k ↦ ?_
  exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _

theorem derivedResidual_characteristic {G : Type*} [Group G] (H : Subgroup G) :
    ((derivedResidual H).subgroupOf H).Characteristic := by
  rw [derivedResidual_subgroupOf_eq_iInf]
  infer_instance

theorem derivedResidual_normal_subgroupOf {G : Type*} [Group G] (H : Subgroup G) :
    ((derivedResidual H).subgroupOf H).Normal :=
  let _ := derivedResidual_characteristic H
  Subgroup.normal_of_characteristic _

private lemma exists_derivedSeries_stabilizes {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ N : ℕ, Subgroup.derivedSeries H (N + 1) = Subgroup.derivedSeries H N := by
  let S : Set ℕ := Set.range fun k : ℕ ↦ Nat.card (Subgroup.derivedSeries H k)
  have hne : S.Nonempty := ⟨Nat.card (Subgroup.derivedSeries H 0), 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.sInf_mem hne
  refine ⟨N, Subgroup.eq_of_le_of_card_ge (Subgroup.derivedSeries_antitone H (Nat.le_succ N)) ?_⟩
  have hle : sInf S ≤ Nat.card (Subgroup.derivedSeries H (N + 1)) := Nat.sInf_le ⟨N + 1, rfl⟩
  rwa [← hN] at hle

private lemma derivedSeries_add_eq_of_succ_eq {G : Type*} [Group G] (H : Subgroup G) {N : ℕ}
    (hN : Subgroup.derivedSeries H (N + 1) = Subgroup.derivedSeries H N) (m : ℕ) :
    Subgroup.derivedSeries H (N + m) = Subgroup.derivedSeries H N := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, ih, ← Subgroup.derivedSeries_succ, hN]

private lemma exists_derivedSeries_eq_derivedResidual {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    ∃ N : ℕ, (Subgroup.derivedSeries H N).map H.subtype = derivedResidual H ∧
      Subgroup.derivedSeries H (N + 1) = Subgroup.derivedSeries H N := by
  obtain ⟨N, hN⟩ := exists_derivedSeries_stabilizes H
  refine ⟨N, le_antisymm ?_ (iInf_le (fun k ↦ (Subgroup.derivedSeries H k).map H.subtype) N), hN⟩
  refine le_iInf fun k ↦ Subgroup.map_mono ?_
  rcases le_or_gt k N with hk | hk
  · exact Subgroup.derivedSeries_antitone H hk
  · have hadd : N + (k - N) = k := Nat.add_sub_of_le hk.le
    rw [← hadd, derivedSeries_add_eq_of_succ_eq H hN]

theorem derivedResidual_eq_bot_iff_isSolvable {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    derivedResidual H = ⊥ ↔ Group.IsSolvable H := by
  refine ⟨fun hbot ↦ ?_, fun ⟨⟨k, hk⟩⟩ ↦ ?_⟩
  · obtain ⟨N, hNeq, _⟩ := exists_derivedSeries_eq_derivedResidual H
    rw [hbot, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] at hNeq
    exact ⟨⟨N, hNeq⟩⟩
  · rw [← le_bot_iff]
    refine (iInf_le (fun j ↦ (Subgroup.derivedSeries H j).map H.subtype) k).trans_eq ?_
    rw [hk, Subgroup.map_bot]

theorem commutator_derivedResidual_eq_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ⁅derivedResidual H, derivedResidual H⁆ = derivedResidual H := by
  obtain ⟨N, hNeq, hsucc⟩ := exists_derivedSeries_eq_derivedResidual H
  calc
    ⁅derivedResidual H, derivedResidual H⁆
        = ⁅(Subgroup.derivedSeries H N).map H.subtype,
            (Subgroup.derivedSeries H N).map H.subtype⁆ := by rw [hNeq]
    _ = ⁅Subgroup.derivedSeries H N, Subgroup.derivedSeries H N⁆.map H.subtype :=
        (Subgroup.map_commutator _ _ H.subtype).symm
    _ = (Subgroup.derivedSeries H (N + 1)).map H.subtype := rfl
    _ = (Subgroup.derivedSeries H N).map H.subtype := by rw [hsucc]
    _ = derivedResidual H := hNeq

theorem derivedResidual_commutator_eq_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ((⁅(⊤ : Subgroup (derivedResidual H)), ⊤⁆ : Subgroup (derivedResidual H)).map
      (derivedResidual H).subtype) = derivedResidual H := by
  rw [← _root_.commutator_def (derivedResidual H), Subgroup.map_subtype_commutator,
    commutator_derivedResidual_eq_self]

theorem derivedResidual_eq_self_of_perfect {G : Type*} [Group G] (K : Subgroup G)
    (hK : ⁅K, K⁆ = K) : derivedResidual K = K := by
  have hstep : ∀ m : ℕ, (Subgroup.derivedSeries K m).map K.subtype = K := by
    intro m
    induction m with
    | zero => rw [Subgroup.derivedSeries_zero, Subgroup.map_top, K.range_subtype]
    | succ m ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih, hK]
  rw [derivedResidual_def]
  simp only [hstep, iInf_const]

@[simp]
theorem derivedResidual_idem {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    derivedResidual (derivedResidual H) = derivedResidual H :=
  derivedResidual_eq_self_of_perfect (derivedResidual H) (commutator_derivedResidual_eq_self H)

theorem derivedResidual_le_of_normal_isSolvable_quotient {G : Type*} [Group G] {N H : Subgroup G}
    (hNH : N ≤ H) [(N.subgroupOf H).Normal] (hsolv : Group.IsSolvable (H ⧸ N.subgroupOf H)) :
    derivedResidual H ≤ N := by
  obtain ⟨k, hk⟩ := hsolv
  have hmap : (Subgroup.derivedSeries H k).map (QuotientGroup.mk' (N.subgroupOf H)) = ⊥ := by
    rw [← le_bot_iff, ← hk]
    exact Subgroup.map_derivedSeries_le_derivedSeries (QuotientGroup.mk' (N.subgroupOf H)) k
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
  refine (iInf_le (fun j ↦ (Subgroup.derivedSeries H j).map H.subtype) k).trans ?_
  calc
    (Subgroup.derivedSeries H k).map H.subtype ≤ (N.subgroupOf H).map H.subtype :=
      Subgroup.map_mono hmap
    _ = N := Subgroup.map_subgroupOf_eq_of_le hNH

theorem derivedResidual_eq_of_normal_isSolvable_quotient {G : Type*} [Group G] [Finite G]
    {N H : Subgroup G} (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    (hsolv : Group.IsSolvable (H ⧸ N.subgroupOf H)) :
    derivedResidual N = derivedResidual H := by
  refine le_antisymm (derivedResidual_mono hNH) ?_
  have hDN : derivedResidual H ≤ N := derivedResidual_le_of_normal_isSolvable_quotient hNH hsolv
  calc
    derivedResidual H = derivedResidual (derivedResidual H) := (derivedResidual_idem H).symm
    _ ≤ derivedResidual N := derivedResidual_mono hDN

theorem derivedResidual_eq_of_normal_isPGroup_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {N H : Subgroup G} (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    (hpq : IsPGroup p (H ⧸ N.subgroupOf H)) :
    derivedResidual N = derivedResidual H := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent (H ⧸ N.subgroupOf H) := hpq.isNilpotent
  exact derivedResidual_eq_of_normal_isSolvable_quotient hNH inferInstance

theorem derivedResidual_mulSubgroup_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {P H : Subgroup G} (hP : IsPGroup p P)
    (hPN : P ≤ Subgroup.normalizer (H : Set G)) :
    derivedResidual (P ⊔ H) = derivedResidual H := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : (H.subgroupOf P).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hPN
  let _ : (H.subgroupOf (P ⊔ H)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hPN
  let e : P ⧸ H.subgroupOf P ≃* (P ⊔ H : Subgroup G) ⧸ H.subgroupOf (P ⊔ H) :=
    QuotientGroup.quotientInfEquivProdNormalizerQuotient P H hPN
  have hpq : IsPGroup p ((P ⊔ H : Subgroup G) ⧸ H.subgroupOf (P ⊔ H)) :=
    (hP.to_quotient (H.subgroupOf P)).of_equiv e
  exact (derivedResidual_eq_of_normal_isPGroup_quotient hp le_sup_right hpq).symm

end DerivedResidual

/-! ### Slice derived residual $D^\infty(\bar{\mathcal{S}})$ -/

section SliceDerivedResidual

variable {n : ℕ} {G : Type*} [Group G]

/-- The coordinatewise derived residual $D^\infty(\bar{\mathcal{S}}) = (D^\infty(S_0), \dots,
D^\infty(S_n))$ of an $n$-slice $\bar{\mathcal{S}}$. -/
def sliceDerivedResidual (S : Slice n G) : Slice n G where
  toFun i := derivedResidual (S i)
  monotone' _ _ h := derivedResidual_mono (S.monotone h)

@[simp]
theorem sliceDerivedResidual_apply (S : Slice n G) (i : Fin (n + 1)) :
    sliceDerivedResidual S i = derivedResidual (S i) := by
  rfl

theorem sliceDerivedResidual_le (S : Slice n G) : sliceDerivedResidual S ≤ S := fun i ↦
  derivedResidual_le (S i)

theorem sliceDerivedResidual_mono {S T : Slice n G} (h : S ≤ T) :
    sliceDerivedResidual S ≤ sliceDerivedResidual T := fun i ↦
  derivedResidual_mono (h i)

theorem sliceDerivedResidual_smul (g : G) (S : Slice n G) :
    sliceDerivedResidual (g • S) = g • sliceDerivedResidual S :=
  DFunLike.ext _ _ fun i ↦ derivedResidual_conj g (S i)

theorem sliceDerivedResidual_conjRight (S : Slice n G) (g : G) :
    sliceDerivedResidual (conjRight S g) = conjRight (sliceDerivedResidual S) g := by
  rw [conjRight_def, conjRight_def, sliceDerivedResidual_smul]

theorem IsConjSlice.sliceDerivedResidual {S T : Slice n G} (h : IsConjSlice S T) :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual T) := by
  rw [isConjSlice_iff] at h ⊢
  rcases h with ⟨g, rfl⟩
  exact ⟨g, (sliceDerivedResidual_smul g S).symm⟩

theorem IsSubconjSlice.sliceDerivedResidual {S T : Slice n G} (h : IsSubconjSlice S T) :
    IsSubconjSlice (sliceDerivedResidual S) (sliceDerivedResidual T) := by
  rw [isSubconjSlice_iff] at h ⊢
  rcases h with ⟨g, hg⟩
  exact ⟨g, by rw [← sliceDerivedResidual_smul]; exact sliceDerivedResidual_mono hg⟩

@[simp]
theorem sliceDerivedResidual_idem [Finite G] (S : Slice n G) :
    sliceDerivedResidual (sliceDerivedResidual S) = sliceDerivedResidual S :=
  DFunLike.ext _ _ fun i ↦ derivedResidual_idem (S i)

theorem sliceDerivedResidual_mulSubgroupSlice [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} (hP : IsPGroup p P) {S : Slice n G} (hPN : P ≤ sliceNormalizer S) :
    sliceDerivedResidual (mulSubgroupSlice hPN) = sliceDerivedResidual S :=
  DFunLike.ext _ _ fun i ↦ by
    rw [sliceDerivedResidual_apply, sliceDerivedResidual_apply, mulSubgroupSlice_apply]
    exact derivedResidual_mulSubgroup_of_isPGroup hp hP fun x hx ↦
      (mem_sliceNormalizer_iff.mp (hPN hx)) i

theorem sliceDerivedResidual_eq_bot_iff [Finite G] (S : Slice n G) :
    (∀ i : Fin (n + 1), sliceDerivedResidual S i = ⊥) ↔
      Group.IsSolvable (S (Fin.last n)) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · exact (derivedResidual_eq_bot_iff_isSolvable (S (Fin.last n))).mp (h (Fin.last n))
  · have : Group.IsSolvable (S i) :=
      Group.isSolvable_of_isSolvable_injective
        (Subgroup.inclusion_injective (S.monotone (Fin.le_last i)))
    exact (derivedResidual_eq_bot_iff_isSolvable (S i)).mpr this

end SliceDerivedResidual

/-! ### Coordinate-$0$ replacement, `SlicePStep`, and subnormal prime-power chains -/

section SlicePStep

variable {n : ℕ} {G : Type*} [Group G]

/-- Replace the $0$-th coordinate of an $n$-slice $\bar{\mathcal{S}}$ by $H \sqcap S_0$, which
equals $H$ whenever $H \le S_0$. -/
def Slice.withZero (S : Slice n G) (H : Subgroup G) : Slice n G where
  toFun i := if i = 0 then H ⊓ S 0 else S i
  monotone' i j hij := by
    dsimp
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]
      exact inf_le_right.trans (S.monotone (Fin.zero_le j))
    · subst hj
      exact absurd (le_antisymm hij (Fin.zero_le i)) hi
    · simp [hi, hj, S.monotone hij]

@[simp]
theorem Slice.withZero_apply_zero (S : Slice n G) (H : Subgroup G) :
    (S.withZero H) 0 = H ⊓ S 0 := by
  change (if (0 : Fin (n + 1)) = 0 then H ⊓ S 0 else S 0) = H ⊓ S 0
  simp

@[simp]
theorem Slice.withZero_apply_of_ne_zero (S : Slice n G) (H : Subgroup G) {i : Fin (n + 1)}
    (hi : i ≠ 0) : (S.withZero H) i = S i := by
  change (if i = 0 then H ⊓ S 0 else S i) = S i
  simp [hi]

theorem Slice.withZero_apply_of_le (S : Slice n G) {H : Subgroup G} (hH : H ≤ S 0) :
    (S.withZero H) 0 = H := by
  rw [Slice.withZero_apply_zero, inf_of_le_left hH]

theorem Slice.withZero_le (S : Slice n G) (H : Subgroup G) : S.withZero H ≤ S := by
  intro i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

@[simp]
theorem Slice.withZero_self (S : Slice n G) : S.withZero (S 0) = S :=
  DFunLike.ext _ _ fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]

/-- Elementary $p$-group extension step on $n$-slices: $\bar{\mathcal{T}} = P\bar{\mathcal{S}}$
for some prime $p$ and $p$-subgroup $P \le N_G(\bar{\mathcal{S}})$. -/
def SlicePStep (S T : Slice n G) : Prop :=
  ∃ (p : ℕ) (P : Subgroup G),
    p.Prime ∧ IsPGroup p P ∧ ∃ hPN : P ≤ sliceNormalizer S, T = mulSubgroupSlice hPN

theorem slicePStep_iff {S T : Slice n G} :
    SlicePStep S T ↔
      ∃ (p : ℕ) (P : Subgroup G),
        p.Prime ∧ IsPGroup p P ∧ ∃ hPN : P ≤ sliceNormalizer S, T = mulSubgroupSlice hPN :=
  Iff.rfl

theorem SlicePStep.smul (g : G) {S T : Slice n G} (h : SlicePStep S T) :
    SlicePStep (g • S) (g • T) := by
  rcases h with ⟨p, P, hp, hP, hPN, rfl⟩
  let P' : Subgroup G := P.map (MulAut.conj g).toMonoidHom
  have hP' : IsPGroup p P' := hP.map (MulAut.conj g).toMonoidHom
  have hPN' : P' ≤ sliceNormalizer (g • S) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sliceNormalizer_iff]
    intro i
    rw [smul_slice_apply, conj_smul_eq_map, Subgroup.mem_normalizer_iff_map_conj_eq]
    have hxi : x ∈ Subgroup.normalizer (S i : Set G) := (mem_sliceNormalizer_iff.mp (hPN hx)) i
    have hmap := Subgroup.mem_normalizer_iff_map_conj_eq.mp hxi
    have hconj :
        ((MulAut.conj ((MulAut.conj g).toMonoidHom x) : MulAut G) : G →* G).comp
            (MulAut.conj g).toMonoidHom =
          (MulAut.conj g).toMonoidHom.comp ((MulAut.conj x : MulAut G) : G →* G) := by
      ext y; simp [MulAut.conj_apply, mul_assoc]
    rw [Subgroup.map_map, hconj, ← Subgroup.map_map, hmap]
  refine ⟨p, P', hp, hP', hPN', DFunLike.ext _ _ fun i ↦ ?_⟩
  simp only [smul_slice_apply, mulSubgroupSlice_apply, conj_smul_eq_map, Subgroup.map_sup]
  rfl

theorem sliceDerivedResidual_eq_of_slicePStep [Finite G] {S T : Slice n G} (h : SlicePStep S T) :
    sliceDerivedResidual T = sliceDerivedResidual S := by
  rcases h with ⟨p, P, hp, hP, hPN, rfl⟩
  exact sliceDerivedResidual_mulSubgroupSlice hp hP hPN

/-- Equivalence relation on $\Pi_n(G)$ generated by elementary $p$-group extension steps
`SlicePStep`. -/
def SlicePStepChain (S T : Slice n G) : Prop :=
  Relation.EqvGen SlicePStep S T

lemma slicePStepChain_def :
    @SlicePStepChain n G _ = Relation.EqvGen SlicePStep := by
  rfl

@[simp]
theorem slicePStepChain_iff {S T : Slice n G} :
    SlicePStepChain S T ↔ Relation.EqvGen SlicePStep S T :=
  Iff.rfl

theorem SlicePStep.slicePStepChain {S T : Slice n G} (h : SlicePStep S T) :
    SlicePStepChain S T :=
  Relation.EqvGen.rel S T h

theorem SlicePStepChain.refl (S : Slice n G) : SlicePStepChain S S :=
  Relation.EqvGen.refl S

theorem SlicePStepChain.symm {S T : Slice n G} (h : SlicePStepChain S T) :
    SlicePStepChain T S :=
  Relation.EqvGen.symm S T h

theorem SlicePStepChain.trans {R S T : Slice n G} (h₁ : SlicePStepChain R S)
    (h₂ : SlicePStepChain S T) : SlicePStepChain R T :=
  Relation.EqvGen.trans R S T h₁ h₂

theorem SlicePStepChain.smul (g : G) {S T : Slice n G} (h : SlicePStepChain S T) :
    SlicePStepChain (g • S) (g • T) := by
  induction h with
  | rel _ _ hab => exact (hab.smul g).slicePStepChain
  | refl => exact SlicePStepChain.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sliceDerivedResidual_eq_of_slicePStepChain [Finite G] {S T : Slice n G}
    (h : SlicePStepChain S T) :
    sliceDerivedResidual S = sliceDerivedResidual T := by
  induction h with
  | rel _ _ hab => exact (sliceDerivedResidual_eq_of_slicePStep hab).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem isConjSlice_sliceDerivedResidual_of_eqvGen [Finite G] {S T : Slice n G}
    (h : Relation.EqvGen (fun A B : Slice n G ↦ SlicePStep A B ∨ IsConjSlice A B) S T) :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual T) := by
  induction h with
  | rel A B hab =>
    rcases hab with hstep | hconj
    · rw [sliceDerivedResidual_eq_of_slicePStep hstep]
      exact isConjSlice_refl _
    · exact hconj.sliceDerivedResidual
  | refl => exact isConjSlice_refl _
  | symm _ _ _ ih => exact isConjSlice_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact isConjSlice_trans ih₁ ih₂

private lemma derivedSeries_eq_top_of_commutator_eq_top
    (hcomm : _root_.commutator G = ⊤) (k : ℕ) : Subgroup.derivedSeries G k = ⊤ := by
  induction k with
  | zero => exact Subgroup.derivedSeries_zero G
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, ih, ← _root_.commutator_def, hcomm]

theorem exists_normal_prime_quotient_of_derivedResidual_lt [Finite G] {H : Subgroup G}
    (h : derivedResidual H < H) :
    ∃ (K : Subgroup G) (p : ℕ) (P : Subgroup G),
      (K.subgroupOf H).Normal ∧ p.Prime ∧ IsPGroup p P ∧
        derivedResidual H ≤ K ∧ K < H ∧ P ≤ H ∧ P ⊔ K = H := by
  have hcomm_ne : _root_.commutator H ≠ ⊤ := by
    intro htop
    have hEq : derivedResidual H = H := by
      refine le_antisymm (derivedResidual_le H) ?_
      rw [derivedResidual_def]
      refine le_iInf fun k ↦ ?_
      rw [derivedSeries_eq_top_of_commutator_eq_top htop k, Subgroup.map_top, H.range_subtype]
    exact h.ne hEq
  have hAb_nt : Nontrivial (Group.Abelianization H) := by
    obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hcomm_ne)
    refine ⟨⟨Group.Abelianization.of x, 1, ?_⟩⟩
    intro h1
    apply hx
    rw [← Group.Abelianization.ker_of H, MonoidHom.mem_ker]
    exact h1
  obtain hbot | ⟨M, hM, -⟩ := eq_top_or_exists_le_coatom (⊥ : Subgroup (Group.Abelianization H))
  · exact absurd hbot bot_ne_top
  have hp : M.index.Prime := (Subgroup.isCoatom_iff_index_prime M).mp hM
  let p := M.index
  have : Fact p.Prime := ⟨hp⟩
  let K₀ : Subgroup H := M.comap Group.Abelianization.of
  have hK₀_norm : K₀.Normal := inferInstance
  have hcomm_le : _root_.commutator H ≤ K₀ := by
    rw [← Group.Abelianization.ker_of H]
    exact Subgroup.comap_mono (f := Group.Abelianization.of) bot_le
  have hK₀_index : K₀.index = p := by
    have hsurj : Function.Surjective ((QuotientGroup.mk' M).comp Group.Abelianization.of) :=
      (QuotientGroup.mk'_surjective M).comp Quotient.mk''_surjective
    have hker : ((QuotientGroup.mk' M).comp Group.Abelianization.of).ker = K₀ := by
      ext x; simp [K₀]
    let e : H ⧸ K₀ ≃* Group.Abelianization H ⧸ M :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card]
  have hK₀_lt : K₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : K₀.index = 1 := by rw [htop, Subgroup.index_top]
    rw [hK₀_index] at h1
    exact hp.ne_one h1
  let K : Subgroup G := K₀.map H.subtype
  have hK_sub : K.subgroupOf H = K₀ :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  have hKN : (K.subgroupOf H).Normal := by rwa [hK_sub]
  have hDK : derivedResidual H ≤ K := by
    refine (iInf_le (fun k ↦ (Subgroup.derivedSeries H k).map H.subtype) 1).trans ?_
    rw [Subgroup.derivedSeries_one]
    exact Subgroup.map_mono hcomm_le
  have hKH : K < H := by
    refine lt_of_le_of_ne (Subgroup.map_subtype_le K₀) fun hEq ↦ hK₀_lt.ne ?_
    rw [← hK_sub, hEq, Subgroup.subgroupOf_self]
  let S_p : Sylow p H := Classical.arbitrary (Sylow p H)
  let P : Subgroup G := (S_p : Subgroup H).map H.subtype
  have hP : IsPGroup p P := S_p.isPGroup.map H.subtype
  have hPH : P ≤ H := Subgroup.map_subtype_le _
  have hsup_top : (S_p : Subgroup H) ⊔ K₀ = ⊤ := by
    rw [← Subgroup.index_eq_one]
    have hdvdK : ((S_p : Subgroup H) ⊔ K₀).index ∣ K₀.index :=
      Subgroup.index_dvd_of_le le_sup_right
    have hdvdP : ((S_p : Subgroup H) ⊔ K₀).index ∣ (S_p : Subgroup H).index :=
      Subgroup.index_dvd_of_le le_sup_left
    rw [hK₀_index] at hdvdK
    rcases (Nat.dvd_prime hp).mp hdvdK with h1 | hp_eq
    · exact h1
    · exfalso
      rw [hp_eq] at hdvdP
      exact S_p.not_dvd_index hdvdP
  have hPK : P ⊔ K = H := by
    rw [← Subgroup.map_sup, hsup_top, Subgroup.map_top, H.range_subtype]
  exact ⟨K, p, P, hKN, hp, hP, hDK, hKH, hPH, hPK⟩

private lemma derivedResidual_eq_of_derivedResidual_le [Finite G] {H M : Subgroup G}
    (hDM : derivedResidual M ≤ H) (hHM : H ≤ M) :
    derivedResidual H = derivedResidual M := by
  refine le_antisymm (derivedResidual_mono hHM) ?_
  calc
    derivedResidual M = derivedResidual (derivedResidual M) := (derivedResidual_idem M).symm
    _ ≤ derivedResidual H := derivedResidual_mono hDM

private lemma reflTransGen_slicePStep_withZero_of_card [Finite G] (S : Slice n G) :
    ∀ (m : ℕ) (H : Subgroup G), Nat.card H = m → derivedResidual (S 0) ≤ H → H ≤ S 0 →
      Relation.ReflTransGen SlicePStep (S.withZero (derivedResidual (S 0))) (S.withZero H) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro H hm hDH hHS
  by_cases hEq : derivedResidual (S 0) = H
  · rw [← hEq]
  · have hlt : derivedResidual (S 0) < H := lt_of_le_of_ne hDH hEq
    have hD_eq : derivedResidual H = derivedResidual (S 0) :=
      derivedResidual_eq_of_derivedResidual_le hDH hHS
    have hHlt : derivedResidual H < H := hD_eq ▸ hlt
    obtain ⟨K, p, P, hKN, hp, hP, hDK, hKH, hPH, hPK⟩ :=
      exists_normal_prime_quotient_of_derivedResidual_lt hHlt
    have hD_le_K : derivedResidual (S 0) ≤ K := hD_eq ▸ hDK
    have hK_le_S0 : K ≤ S 0 := hKH.le.trans hHS
    have hcard_lt : Nat.card K < m := hm ▸ Subgroup.card_lt_of_lt hKH
    have hchain := ih (Nat.card K) hcard_lt K rfl hD_le_K hK_le_S0
    have hPN : P ≤ sliceNormalizer (S.withZero K) := by
      intro x hx
      rw [mem_sliceNormalizer_iff]
      intro i
      by_cases hi : i = 0
      · subst hi
        rw [Slice.withZero_apply_of_le _ hK_le_S0]
        exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKH.le).mp hKN (hPH hx)
      · rw [Slice.withZero_apply_of_ne_zero _ _ hi]
        exact Subgroup.le_normalizer (S.monotone (Fin.zero_le i) (hHS (hPH hx)))
    have hmul : mulSubgroupSlice hPN = S.withZero H := by
      refine DFunLike.ext _ _ fun i ↦ ?_
      rw [mulSubgroupSlice_apply]
      by_cases hi : i = 0
      · subst hi
        rw [Slice.withZero_apply_of_le _ hK_le_S0, Slice.withZero_apply_of_le _ hHS, hPK]
      · rw [Slice.withZero_apply_of_ne_zero _ _ hi, Slice.withZero_apply_of_ne_zero _ _ hi]
        exact sup_of_le_right (hPH.trans (hHS.trans (S.monotone (Fin.zero_le i))))
    exact hchain.tail ⟨p, P, hp, hP, hPN, hmul.symm⟩

theorem exists_reflTransGen_slicePStep_zero_derivedResidual [Finite G] (S : Slice n G) :
    Relation.ReflTransGen SlicePStep (S.withZero (derivedResidual (S 0))) S := by
  have h := reflTransGen_slicePStep_withZero_of_card S (Nat.card (S 0)) (S 0) rfl
    (derivedResidual_le (S 0)) le_rfl
  rwa [Slice.withZero_self] at h

private def partialDerivedSlice (S : Slice n G) (k : ℕ) : Slice n G where
  toFun i := if i.1 < k then derivedResidual (S i) else S i
  monotone' a b hab := by
    dsimp
    split_ifs with ha hb hb
    · exact derivedResidual_mono (S.monotone hab)
    · exact (derivedResidual_le (S a)).trans (S.monotone hab)
    · exfalso
      have : a.1 ≤ b.1 := hab
      omega
    · exact S.monotone hab

private lemma partialDerivedSlice_apply (S : Slice n G) (k : ℕ) (i : Fin (n + 1)) :
    partialDerivedSlice S k i = if i.1 < k then derivedResidual (S i) else S i := rfl

private lemma partialDerivedSlice_zero (S : Slice n G) : partialDerivedSlice S 0 = S :=
  DFunLike.ext _ _ fun i ↦ by
    rw [partialDerivedSlice_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero i.1)

private lemma partialDerivedSlice_full (S : Slice n G) :
    partialDerivedSlice S (n + 1) = sliceDerivedResidual S :=
  DFunLike.ext _ _ fun i ↦ by
    rw [partialDerivedSlice_apply, sliceDerivedResidual_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h

private def replaceAt (S : Slice n G) (j : Fin (n + 1)) (H : Subgroup G)
    (hDH : derivedResidual (S j) ≤ H) (hHS : H ≤ S j) : Slice n G where
  toFun i := if i.1 < j.1 then derivedResidual (S i) else if i = j then H else S i
  monotone' a b hab := by
    have hab' : a.1 ≤ b.1 := hab
    dsimp
    by_cases ha : a.1 < j.1
    · by_cases hb : b.1 < j.1
      · simp [ha, hb, derivedResidual_mono (S.monotone hab)]
      · by_cases hbj : b = j
        · subst hbj
          simp [ha, (derivedResidual_mono (S.monotone hab)).trans hDH]
        · simp [ha, hb, hbj, (derivedResidual_le (S a)).trans (S.monotone hab)]
    · have hb : ¬ b.1 < j.1 := by omega
      by_cases haj : a = j
      · subst haj
        by_cases hbj : b = a
        · subst hbj; simp
        · simp [hb, hbj, hHS.trans (S.monotone hab)]
      · have hbj : b ≠ j := fun h ↦ haj (Fin.ext (by subst h; omega))
        simp [ha, hb, haj, hbj, S.monotone hab]

private lemma replaceAt_apply (S : Slice n G) (j : Fin (n + 1)) (H : Subgroup G)
    (hDH : derivedResidual (S j) ≤ H) (hHS : H ≤ S j) (i : Fin (n + 1)) :
    replaceAt S j H hDH hHS i =
      if i.1 < j.1 then derivedResidual (S i) else if i = j then H else S i := rfl

private lemma replaceAt_top (S : Slice n G) (j : Fin (n + 1)) :
    replaceAt S j (S j) (derivedResidual_le (S j)) le_rfl = partialDerivedSlice S j.1 := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [replaceAt_apply, partialDerivedSlice_apply]
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · rfl

private lemma replaceAt_bot (S : Slice n G) (j : Fin (n + 1)) :
    replaceAt S j (derivedResidual (S j)) le_rfl (derivedResidual_le (S j)) =
      partialDerivedSlice S (j.1 + 1) := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [replaceAt_apply, partialDerivedSlice_apply]
  by_cases h1 : i.1 < j.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_lt h1) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : i = j
    · subst h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self _) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) h2]

private lemma eqvGen_slicePStep_replaceAt_of_card [Finite G] (S : Slice n G)
    (hnorm : ∀ i : Fin (n + 1),
      ((derivedResidual (S i)).subgroupOf (S (Fin.last n))).Normal)
    (j : Fin (n + 1)) :
    ∀ (m : ℕ) (H : Subgroup G) (hDH : derivedResidual (S j) ≤ H) (hHS : H ≤ S j),
      Nat.card H = m →
      Relation.EqvGen SlicePStep
        (replaceAt S j (derivedResidual (S j)) le_rfl (derivedResidual_le (S j)))
        (replaceAt S j H hDH hHS) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro H hDH hHS hm
  by_cases hEq : derivedResidual (S j) = H
  · subst hEq
    exact Relation.EqvGen.refl _
  · have hlt : derivedResidual (S j) < H := lt_of_le_of_ne hDH hEq
    have hD_eq : derivedResidual H = derivedResidual (S j) :=
      derivedResidual_eq_of_derivedResidual_le hDH hHS
    have hHlt : derivedResidual H < H := hD_eq ▸ hlt
    obtain ⟨K, p, P, hKN, hp, hP, hDK, hKH, hPH, hPK⟩ :=
      exists_normal_prime_quotient_of_derivedResidual_lt hHlt
    have hD_le_K : derivedResidual (S j) ≤ K := hD_eq ▸ hDK
    have hK_le_Sj : K ≤ S j := hKH.le.trans hHS
    have hcard_lt : Nat.card K < m := hm ▸ Subgroup.card_lt_of_lt hKH
    have hchain := ih (Nat.card K) hcard_lt K hD_le_K hK_le_Sj rfl
    let T_K := replaceAt S j K hD_le_K hK_le_Sj
    let T_H := replaceAt S j H hDH hHS
    have hP_le_last : P ≤ S (Fin.last n) :=
      hPH.trans (hHS.trans (S.monotone (Fin.le_last j)))
    have hPN_K : P ≤ sliceNormalizer T_K := by
      intro x hx
      rw [mem_sliceNormalizer_iff]
      intro i
      dsimp only [T_K]
      rw [replaceAt_apply]
      split_ifs with h1 h2
      · have hDi_le : derivedResidual (S i) ≤ S (Fin.last n) :=
          (derivedResidual_le (S i)).trans (S.monotone (Fin.le_last i))
        exact (Subgroup.normal_subgroupOf_iff_le_normalizer hDi_le).mp (hnorm i) (hP_le_last hx)
      · exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKH.le).mp hKN (hPH hx)
      · have hji : j ≤ i := Fin.mk_le_mk.mpr (by
          by_contra hlt'
          exact h2 (Fin.ext (by omega)))
        exact Subgroup.le_normalizer (S.monotone hji (hHS (hPH hx)))
    have hPN_H : P ≤ sliceNormalizer T_H := by
      intro x hx
      rw [mem_sliceNormalizer_iff]
      intro i
      dsimp only [T_H]
      rw [replaceAt_apply]
      split_ifs with h1 h2
      · have hDi_le : derivedResidual (S i) ≤ S (Fin.last n) :=
          (derivedResidual_le (S i)).trans (S.monotone (Fin.le_last i))
        exact (Subgroup.normal_subgroupOf_iff_le_normalizer hDi_le).mp (hnorm i) (hP_le_last hx)
      · exact Subgroup.le_normalizer (hPH hx)
      · have hji : j ≤ i := Fin.mk_le_mk.mpr (by
          by_contra hlt'
          exact h2 (Fin.ext (by omega)))
        exact Subgroup.le_normalizer (S.monotone hji (hHS (hPH hx)))
    have hmul_eq : mulSubgroupSlice hPN_K = mulSubgroupSlice hPN_H := by
      refine DFunLike.ext _ _ fun i ↦ ?_
      rw [mulSubgroupSlice_apply, mulSubgroupSlice_apply]
      dsimp only [T_K, T_H]
      rw [replaceAt_apply, replaceAt_apply]
      split_ifs with h1 h2
      · rfl
      · rw [hPK, sup_of_le_right hPH]
      · rfl
    have hstepK : SlicePStep T_K (mulSubgroupSlice hPN_H) :=
      ⟨p, P, hp, hP, hPN_K, hmul_eq.symm⟩
    have hstepH : SlicePStep T_H (mulSubgroupSlice hPN_H) :=
      ⟨p, P, hp, hP, hPN_H, rfl⟩
    exact Relation.EqvGen.trans _ _ _ hchain
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstepK)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstepH)))

theorem exists_eqvGen_slicePStep_sliceDerivedResidual [Finite G] (S : Slice n G)
    (hnorm : ∀ j : Fin (n + 1),
      ((derivedResidual (S j)).subgroupOf (S (Fin.last n))).Normal) :
    Relation.EqvGen SlicePStep (sliceDerivedResidual S) S := by
  have hstep : ∀ k : ℕ, k ≤ n + 1 →
      Relation.EqvGen SlicePStep (partialDerivedSlice S k) S := by
    intro k hk
    induction k with
    | zero =>
      rw [partialDerivedSlice_zero]
      exact Relation.EqvGen.refl S
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      let j : Fin (n + 1) := ⟨k, hk⟩
      have hcoord := eqvGen_slicePStep_replaceAt_of_card S hnorm j (Nat.card (S j)) (S j)
        (derivedResidual_le (S j)) le_rfl rfl
      rw [replaceAt_bot, replaceAt_top] at hcoord
      have hcoord' :
          Relation.EqvGen SlicePStep (partialDerivedSlice S (k + 1)) (partialDerivedSlice S k) :=
        hcoord
      exact Relation.EqvGen.trans _ _ _ hcoord' ihk
  rw [← partialDerivedSlice_full]
  exact hstep (n + 1) le_rfl

theorem exists_slicePStepChain_sliceDerivedResidual [Finite G] (S : Slice n G)
    (hnorm : ∀ j : Fin (n + 1),
      ((derivedResidual (S j)).subgroupOf (S (Fin.last n))).Normal) :
    SlicePStepChain (sliceDerivedResidual S) S :=
  exists_eqvGen_slicePStep_sliceDerivedResidual S hnorm

private lemma eq_coord_one_of_reflTransGen_slicePStep {A B : Slice 1 G}
    (h : Relation.ReflTransGen SlicePStep A B) (hA : A 0 = A 1) : B 0 = B 1 := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih =>
    rcases hstep with ⟨p, P, hp, hP, hPN, rfl⟩
    rw [mulSubgroupSlice_apply, mulSubgroupSlice_apply, ih]

theorem exists_slice_normal_derivedResidual_not_reflTransGen_slicePStep :
    ∃ (S : Slice 1 (Equiv.Perm (Fin 2))),
      (∀ j : Fin 2, ((derivedResidual (S j)).subgroupOf (S (Fin.last 1))).Normal) ∧
        ¬ Relation.ReflTransGen SlicePStep (sliceDerivedResidual S) S := by
  let S : Slice 1 (Equiv.Perm (Fin 2)) :=
    { toFun := fun i ↦ if i = 0 then ⊥ else ⊤
      monotone' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all }
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 2)) :=
    Group.isSolvable_of_comm (by decide)
  have hbot : ∀ j : Fin 2, derivedResidual (S j) = ⊥ := fun j ↦
    (derivedResidual_eq_bot_iff_isSolvable (S j)).mpr inferInstance
  have hnorm : ∀ j : Fin 2,
      ((derivedResidual (S j)).subgroupOf (S (Fin.last 1))).Normal := fun j ↦ by
    rw [hbot j, Subgroup.bot_subgroupOf]
    infer_instance
  refine ⟨S, hnorm, fun hchain ↦ ?_⟩
  have hD : (sliceDerivedResidual S) 0 = (sliceDerivedResidual S) 1 := by
    rw [sliceDerivedResidual_apply, sliceDerivedResidual_apply, hbot 0, hbot 1]
  have hS : S 0 = S 1 := eq_coord_one_of_reflTransGen_slicePStep hchain hD
  have hswap : Equiv.swap (0 : Fin 2) 1 ∈ (S 0 : Subgroup (Equiv.Perm (Fin 2))) := by
    rw [hS]
    trivial
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  exact hne (Subgroup.mem_bot.mp hswap)

end SlicePStep

end Papers.arxiv_2109_12620
