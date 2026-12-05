module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Dahmen, Gábor Lukács, "Long colimits
   of topological groups IV: Spaces with socks", arXiv:2109.02092,
   https://arxiv.org/abs/2109.02092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02092.Defs
public import PaperLib.Topology.Order.LongLine
public import Mathlib.SetTheory.Ordinal.Topology

import PaperLib.Topology.Cardinal.CompactSneider
import PaperLib.Topology.Order.LinearContinuum
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Socks on Ordered Spaces, Basic Examples, and Stabilization

This module formalizes Section 2's order-theoretic sock constructions and the metrizable
stabilization theorems from `socks.tex`, working under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Totally ordered spaces (`basic:prop:totallyordered`)**: every $\kappa$-long totally ordered
  space ($\aleph_0 \le \kappa$) in which every bounded-above subset has a supremum is locally
  compact and carries a $\kappa$-sock given by $p_\alpha(x) = \min(x, \alpha)$
  (`kappaSockOfLinearOrder`, `basic_prop_totallyOrdered`).
- **Long ordinals (`basic:cor:delta`)**: every $\kappa$-long ordinal initial segment
  `Set.Iio δ` ($\aleph_0 \le \kappa$) carries a $\kappa$-sock (`kappaSockOfOrdinal`,
  `basic_cor_delta`); in particular `Set.Iio (Cardinal.aleph 1).ord` has a sock
  (`basic_cor_omega_one`) and compact weight $\aleph_0$ (`compactWeight_omega_one`).
- **Closed Long Ray (`basic:cor:longray`)**: `ClosedLongRay` carries the explicit sock
  $p_\alpha(x) = \min(x, \alpha)$ (`closedLongRaySock`) and has compact weight $\aleph_0$
  (`basic_cor_longRay`).
- **Eventual constancy and metrizable factorization (`basic:lemma:evconst`,
  `basic:thm:evalpha`)**: sequentially LUB-continuous maps from an $\aleph_0$-long $\omega$-cpo
  into a metrizable space are eventually constant (`basic_lemma_evconst`), and consequently
  every continuous map $g : X \to M$ from a space with a sock satisfying
  $p_\alpha \circ p_\beta = p_\alpha$ ($\alpha \le \beta$) into a metrizable space factors as
  $g = g \circ p_{\alpha_0}$ for some $\alpha_0$ (`basic_thm_evalpha`).

## Source correspondence

- `socks.tex`:
  - Proposition (`\label{basic:prop:totallyordered}`, lines 364--396): `kappaSockOfLinearOrder`,
    `basic_prop_totallyOrdered`.
  - Corollary (`\label{basic:cor:delta}`, lines 400--404): `kappaSockOfOrdinal`,
    `basic_cor_delta`, `basic_cor_omega_one`, `compactWeight_omega_one`.
  - Corollary (`\label{basic:cor:longray}`, lines 411--423): `closedLongRaySock`,
    `basic_cor_longRay`.
  - Lemma (`\label{basic:lemma:evconst}`, lines 722--787): `basic_lemma_evconst`.
  - Theorem (`\label{basic:thm:evalpha}`, lines 713--818): `basic_thm_evalpha`.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology PaperLib.TopologicalSpace

namespace Papers.arxiv_2109_02092

universe u v w z

section TotallyOrdered

/-- Any linearly ordered topological space in which every bounded-above subset has a least upper
bound is locally compact (using compactness of closed intervals and the existence of a minimum
element from the supremum of `∅`). -/
theorem locallyCompactSpace_of_forall_bddAbove_exists_isLUB {I : Type u} [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I]
    (hsup : ∀ ⦃S : Set I⦄, BddAbove S → ∃ s : I, IsLUB S s) :
    LocallyCompactSpace I := by
  rcases isEmpty_or_nonempty I with hemp | hne
  · infer_instance
  · have : CompactIccSpace I :=
      OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB fun _ _ hbdd ↦ hsup hbdd
    obtain ⟨x₀, hx₀⟩ := hsup bddAbove_empty
    have hx₀_le : ∀ y : I, x₀ ≤ y := fun y ↦ hx₀.2 (by simp)
    have : WeaklyLocallyCompactSpace I := ⟨fun x ↦ by
      by_cases htop : ∀ y : I, y ≤ x
      · refine ⟨Set.univ, ?_, Filter.univ_mem⟩
        have huniv : (Set.univ : Set I) = Set.Icc x₀ x := by
          ext y
          exact ⟨fun _ ↦ ⟨hx₀_le y, htop y⟩, fun _ ↦ Set.mem_univ y⟩
        rw [huniv]
        exact isCompact_Icc
      · push Not at htop
        obtain ⟨y, hxy⟩ := htop
        refine ⟨Set.Iic y, ?_, Iic_mem_nhds hxy⟩
        have hiic : Set.Iic y = Set.Icc x₀ y := by
          ext z
          exact ⟨fun hz ↦ ⟨hx₀_le z, hz⟩, fun hz ↦ hz.2⟩
        rw [hiic]
        exact isCompact_Icc⟩
    exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Explicit $\kappa$-sock $p_\alpha(x) = \min(x, \alpha)$ on a $\kappa$-long totally ordered
space ($\aleph_0 \le \kappa$) in which every bounded-above subset has a supremum. -/
noncomputable def kappaSockOfLinearOrder (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (I : Type u) [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
    (hlong : Order.IsKappaLong κ I)
    (hsup : ∀ ⦃S : Set I⦄, BddAbove S → ∃ s : I, IsLUB S s) :
    KappaSock κ I I where
  toFun α := ⟨fun x ↦ min x α, continuous_id.min continuous_const⟩
  isKappaLong := hlong
  isOmegaCpo s _ :=
    hsup ((hlong.isCountablyDirected hκ).bddAbove (Set.countable_range s))
  idempotent α := by
    ext x
    simp
  isCompact_range α := by
    have : Nonempty I := hlong.nonempty
    have : CompactIccSpace I :=
      OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB fun _ _ hbdd ↦ hsup hbdd
    obtain ⟨x₀, hx₀⟩ := hsup bddAbove_empty
    have hx₀_le : ∀ y : I, x₀ ≤ y := fun y ↦ hx₀.2 (by simp)
    have hrange : Set.range (fun x : I ↦ min x α) = Set.Icc x₀ α := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨hx₀_le _, min_le_right x α⟩
      · rintro ⟨_, hyα⟩
        exact ⟨y, min_eq_left hyα⟩
    change IsCompact (Set.range (fun x : I ↦ min x α))
    rw [hrange]
    exact isCompact_Icc
  comp_le {α β} h := by
    ext x
    simp [min_assoc, min_eq_left h]
  cofinal_compacts K hK := by
    have : Nonempty I := hlong.nonempty
    obtain ⟨α, hα⟩ := hK.bddAbove
    refine ⟨α, fun x hx ↦ ?_⟩
    exact ⟨x, min_eq_left (hα hx)⟩
  tendsto_isLUB s hs γ hγ := by
    let F : C(I × I, I) := ⟨fun p : I × I ↦ min p.2 p.1, continuous_snd.min continuous_fst⟩
    have heq : (fun α : I ↦ (⟨fun x ↦ min x α,
        continuous_id.min continuous_const⟩ : C(I, I))) = F.curry := by
      ext α x
      rfl
    have hcont : Continuous (fun α : I ↦ (⟨fun x ↦ min x α,
        continuous_id.min continuous_const⟩ : C(I, I))) := by
      rw [heq]
      exact F.curry.continuous
    exact (hcont.tendsto γ).comp (tendsto_atTop_isLUB hs hγ)

/-- Definitional equation for the maps in `kappaSockOfLinearOrder`. -/
theorem kappaSockOfLinearOrder_toFun (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (I : Type u) [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
    (hlong : Order.IsKappaLong κ I)
    (hsup : ∀ ⦃S : Set I⦄, BddAbove S → ∃ s : I, IsLUB S s) (α : I) :
    (kappaSockOfLinearOrder κ hκ I hlong hsup).toFun α =
      ⟨fun x ↦ min x α, continuous_id.min continuous_const⟩ := by
  unfold kappaSockOfLinearOrder
  rfl

/-- Pointwise evaluation of `kappaSockOfLinearOrder`. -/
@[simp, grind =]
theorem kappaSockOfLinearOrder_apply (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (I : Type u) [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
    (hlong : Order.IsKappaLong κ I)
    (hsup : ∀ ⦃S : Set I⦄, BddAbove S → ∃ s : I, IsLUB S s) (α x : I) :
    (kappaSockOfLinearOrder κ hκ I hlong hsup).toFun α x = min x α := by
  rw [kappaSockOfLinearOrder_toFun]
  rfl

/-- **Proposition (`basic:prop:totallyordered`)**: every $\kappa$-long totally ordered space
($\aleph_0 \le \kappa$) in which every bounded-above subset has a supremum admits a $\kappa$-sock
indexed by itself. -/
theorem basic_prop_totallyOrdered {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (I : Type u) [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
    (hlong : Order.IsKappaLong κ I)
    (hsup : ∀ ⦃S : Set I⦄, BddAbove S → ∃ s : I, IsLUB S s) :
    HasKappaSock κ I :=
  hasKappaSock_of_kappaSock (kappaSockOfLinearOrder κ hκ I hlong hsup)

end TotallyOrdered

section OrdinalsAndLongRay

private theorem forall_bddAbove_exists_isLUB_Iio {δ : Ordinal.{u}} (hpos : 0 < δ) :
    ∀ ⦃S : Set (Set.Iio δ)⦄, BddAbove S → ∃ s : Set.Iio δ, IsLUB S s := by
  intro S hbdd
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨⟨0, hpos⟩, fun _ hx ↦ False.elim hx, fun x _ ↦ ?_⟩
    exact Subtype.coe_le_coe.mp zero_le
  · obtain ⟨u, hu⟩ := hbdd
    let A : Set Ordinal.{u} := Subtype.val '' S
    have hAne : A.Nonempty := hSne.image _
    have hAbdd : BddAbove A := ⟨u.1, by rintro _ ⟨x, hx, rfl⟩; exact hu hx⟩
    have hAlub : IsLUB A (sSup A) := isLUB_csSup hAne hAbdd
    have hsup_lt : sSup A < δ := (hAlub.2 fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hu hx).trans_lt u.2
    refine ⟨⟨sSup A, hsup_lt⟩, ?_, ?_⟩
    · intro x hx
      exact hAlub.1 ⟨x, hx, rfl⟩
    · intro b hb
      exact hAlub.2 fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hb hx

/-- Explicit $\kappa$-sock $p_\alpha(x) = \min(x, \alpha)$ on a $\kappa$-long ordinal initial
segment `Set.Iio δ` ($\aleph_0 \le \kappa$). -/
noncomputable def kappaSockOfOrdinal (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (δ : Ordinal.{u}) (hlong : Order.IsKappaLong κ (Set.Iio δ)) :
    KappaSock κ (Set.Iio δ) (Set.Iio δ) :=
  let : OrderTopology (Set.Iio δ) := orderTopology_of_ordConnected
  have hpos : 0 < δ := by
    obtain ⟨x, hx⟩ := hlong.nonempty
    exact zero_le.trans_lt hx
  kappaSockOfLinearOrder κ hκ (Set.Iio δ) hlong (forall_bddAbove_exists_isLUB_Iio hpos)

/-- Definitional equation for the maps in `kappaSockOfOrdinal`. -/
theorem kappaSockOfOrdinal_toFun (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (δ : Ordinal.{u}) (hlong : Order.IsKappaLong κ (Set.Iio δ)) (α : Set.Iio δ) :
    (kappaSockOfOrdinal κ hκ δ hlong).toFun α =
      ⟨fun x ↦ min x α, continuous_id.min continuous_const⟩ := by
  unfold kappaSockOfOrdinal
  exact kappaSockOfLinearOrder_toFun _ _ _ _ _ α

/-- Pointwise evaluation of `kappaSockOfOrdinal`. -/
@[simp, grind =]
theorem kappaSockOfOrdinal_apply (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (δ : Ordinal.{u}) (hlong : Order.IsKappaLong κ (Set.Iio δ)) (α x : Set.Iio δ) :
    (kappaSockOfOrdinal κ hκ δ hlong).toFun α x = min x α := by
  rw [kappaSockOfOrdinal_toFun]
  rfl

/-- **Corollary (`basic:cor:delta`, part 1)**: every $\kappa$-long ordinal initial segment
`Set.Iio δ` ($\aleph_0 \le \kappa$) with the order topology has a $\kappa$-sock. -/
theorem basic_cor_delta {κ : Cardinal.{u + 1}} (hκ : Cardinal.aleph0 ≤ κ)
    (δ : Ordinal.{u}) (hlong : Order.IsKappaLong κ (Set.Iio δ)) :
    HasKappaSock κ (Set.Iio δ) :=
  hasKappaSock_of_kappaSock (kappaSockOfOrdinal κ hκ δ hlong)

/-- **Corollary (`basic:cor:delta`, part 2)**: the first uncountable ordinal
$\omega_1 = \mathrm{ord}(\aleph_1)$ equipped with the order topology has a sock. -/
theorem basic_cor_omega_one : HasSock (Set.Iio (Cardinal.aleph.{u} 1).ord) :=
  hasSock_iff.mpr
    (basic_cor_delta le_rfl (Cardinal.aleph.{u} 1).ord Order.isKappaLong_aleph0_Iio_ord_aleph_one)

/-- Every compact subset of $\omega_1$ is countable and second-countable, so
`compactWeight (Set.Iio (Cardinal.aleph 1).ord) = ℵ₀`. -/
@[simp]
theorem compactWeight_omega_one :
    compactWeight (Set.Iio (Cardinal.aleph.{u} 1).ord) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_compactWeight _)
  rw [compactWeight_le_iff]
  intro K hK
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : OrderTopology (Set.Iio (Cardinal.aleph.{u} 1).ord) := orderTopology_of_ordConnected
  have hmk : (#↥K : Cardinal.{u + 1}) ≤ Cardinal.aleph0 := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨α, _, hmax⟩ := hK.exists_isGreatest hKne
      have hlt : α.1.card < Cardinal.aleph.{u} 1 := Cardinal.lt_ord.mp α.2
      have hle : α.1.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp hlt
      have hsucc_le : (α.1 + 1).card ≤ Cardinal.aleph0 := by
        rw [Ordinal.card_add, Ordinal.card_one]
        exact Cardinal.add_le_of_le le_rfl hle Cardinal.one_le_aleph0
      let f : ↥K → Set.Iio (α.1 + 1) := fun x ↦
        ⟨x.1.1, (Subtype.coe_le_coe.mpr (hmax x.2)).trans_lt (Order.lt_succ α.1)⟩
      have hfinj : Function.Injective f := fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio (α.1 + 1) ↦ z.1) h))
      calc (#↥K : Cardinal.{u + 1})
          ≤ #(Set.Iio (α.1 + 1)) := Cardinal.mk_le_of_injective hfinj
        _ = Cardinal.lift.{u + 1} (α.1 + 1).card := Ordinal.cardinalMk_Iio _
        _ ≤ Cardinal.lift.{u + 1} (Cardinal.aleph0 : Cardinal.{u}) :=
          Cardinal.lift_le.mpr hsucc_le
        _ = Cardinal.aleph0 := Cardinal.lift_aleph0
  rw [engelkingWeight_def]
  exact max_le le_rfl ((topologicalWeight_le_mk ↥K).trans hmk)

/-- Explicit sock $p_\alpha(x) = \min(x, \alpha)$ on the Closed Long Ray `ClosedLongRay`. -/
noncomputable def closedLongRaySock :
    KappaSock (Cardinal.aleph0 : Cardinal.{1}) ClosedLongRay ClosedLongRay :=
  kappaSockOfLinearOrder (Cardinal.aleph0 : Cardinal.{1}) le_rfl ClosedLongRay
    (by simpa only [Cardinal.lift_aleph0] using
      Order.isKappaLong_lift_iff.{1, 1, 0}.mpr ClosedLongRay.isKappaLong_aleph0)
    fun S hbdd ↦ by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨⊥, fun _ hx ↦ False.elim hx, fun x _ ↦ bot_le⟩
      · exact ClosedLongRay.forall_bddAbove_exists_isLUB hSne hbdd

/-- Definitional equation for the maps in `closedLongRaySock`. -/
theorem closedLongRaySock_toFun (α : ClosedLongRay) :
    closedLongRaySock.toFun α = ⟨fun x ↦ min x α, continuous_id.min continuous_const⟩ := by
  unfold closedLongRaySock
  exact kappaSockOfLinearOrder_toFun _ _ _ _ _ α

/-- Pointwise evaluation of `closedLongRaySock`. -/
@[simp, grind =]
theorem closedLongRaySock_apply (α x : ClosedLongRay) :
    closedLongRaySock.toFun α x = min x α := by
  rw [closedLongRaySock_toFun]
  rfl

/-- **Corollary (`basic:cor:longray`)**: the Closed Long Ray `ClosedLongRay` with the order
topology has a sock and countable compact weight ($\aleph_0$). -/
theorem basic_cor_longRay :
    HasSock ClosedLongRay ∧ compactWeight ClosedLongRay = Cardinal.aleph0 :=
  ⟨hasSock_of_kappaSock closedLongRaySock, ClosedLongRay.compactWeight_eq_aleph0⟩

end OrdinalsAndLongRay

section Stabilization

/-- **Lemma (`basic:lemma:evconst`)**: if $(\mathbb{I}, \le)$ is a long ($\aleph_0$-long)
$\omega$-cpo, $M$ is a metrizable space, and $f : \mathbb{I} \to M$ preserves limits of monotone
$\mathbb{N}$-sequences at their suprema, then $f$ is eventually constant. -/
theorem basic_lemma_evconst {I : Type v} [Preorder I]
    (hlong : Order.IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) I) (hcpo : Order.IsOmegaCpo I)
    {M : Type u} [TopologicalSpace M] [MetrizableSpace M] {f : I → M}
    (hf : ∀ (α : ℕ → I), Monotone α → ∀ γ : I, IsLUB (Set.range α) γ →
      Tendsto (f ∘ α) atTop (𝓝 (f γ))) :
    ∃ α₀ : I, ∀ β ≥ α₀, f β = f α₀ :=
  Order.exists_forall_eq_of_tendsto_isLUB hlong hcpo hf

open scoped Uniformity in
/-- **Theorem (`basic:thm:evalpha`)**: let $X$ be a space with a sock
$\{p_\alpha\}_{\alpha \in \mathbb{I}}$ such that $p_\alpha \circ p_\beta = p_\alpha$ whenever
$\alpha \le \beta$, and let $g : X \to M$ be a continuous map into a metrizable space $M$. Then
there exists $\alpha_0 \in \mathbb{I}$ such that $g = g \circ p_{\alpha_0}$. -/
theorem basic_thm_evalpha {X : Type u} [TopologicalSpace X] {I : Type v} [PartialOrder I]
    (p : KappaSock (Cardinal.aleph0 : Cardinal.{w}) X I)
    (hp_comm : ∀ {α β : I}, α ≤ β → (p.toFun α).comp (p.toFun β) = p.toFun α)
    {M : Type z} [TopologicalSpace M] [MetrizableSpace M] (g : C(X, M)) :
    ∃ α₀ : I, g = g.comp (p.toFun α₀) := by
  let hm : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hM_basis : (𝓤 M).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {q : M × M | @dist M hm.toDist q.1 q.2 < 1 / ((n : ℝ) + 1)} := by
    refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hnU⟩ ↦ ?_⟩
    · obtain ⟨ε, hεpos, hεU⟩ :=
        (@Metric.mem_uniformity_dist M hm.toPseudoMetricSpace U).mp hU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hεpos
      exact ⟨n, trivial, fun ⟨a, b⟩ hab ↦ hεU (hab.trans hn)⟩
    · refine (@Metric.mem_uniformity_dist M hm.toPseudoMetricSpace U).mpr
        ⟨1 / ((n : ℝ) + 1), by positivity, fun {a b} hab ↦ hnU hab⟩
  have : (𝓤 (UniformFun X M)).IsCountablyGenerated :=
    (UniformFun.hasBasis_uniformity_of_basis X M hM_basis).isCountablyGenerated
  have : MetrizableSpace (UniformFun X M) := UniformSpace.metrizableSpace
  let f : I → UniformFun X M := fun α ↦ UniformFun.ofFun (g.comp (p.toFun α))
  have hf_seq : ∀ (s : ℕ → I), Monotone s → ∀ γ : I, IsLUB (Set.range s) γ →
      Tendsto (f ∘ s) atTop (𝓝 (f γ)) := by
    intro s hs γ hγ
    rw [UniformFun.tendsto_iff_tendstoUniformly]
    have htend : Tendsto (fun k ↦ g.comp (p.toFun (s k))) atTop (𝓝 (g.comp (p.toFun γ))) :=
      ((ContinuousMap.continuous_postcomp g).tendsto (p.toFun γ)).comp
        (p.tendsto_isLUB s hs γ hγ)
    have hunifOn : TendstoUniformlyOn (fun k x ↦ g (p.toFun (s k) x))
        (fun x ↦ g (p.toFun γ x)) atTop (p.compactSet γ) :=
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend
        (p.compactSet γ) (p.isCompact_compactSet γ)
    intro U hU
    filter_upwards [hunifOn U hU] with k hk x
    have hy : p.toFun γ x ∈ p.compactSet γ :=
      (p.mem_compactSet_iff γ (p.toFun γ x)).mpr ⟨x, rfl⟩
    have hcomm : p.toFun (s k) (p.toFun γ x) = p.toFun (s k) x :=
      DFunLike.congr_fun (hp_comm (hγ.1 ⟨k, rfl⟩)) x
    have hidem : p.toFun γ (p.toFun γ x) = p.toFun γ x := p.apply_apply γ x
    simpa [f, hcomm, hidem] using hk (p.toFun γ x) hy
  obtain ⟨α₀, hα₀⟩ := basic_lemma_evconst p.isKappaLong p.isOmegaCpo hf_seq
  refine ⟨α₀, ?_⟩
  ext x
  obtain ⟨α₁, hα₁⟩ := p.cofinal_compacts {x} isCompact_singleton
  have : IsDirectedOrder I := p.isKappaLong.isDirectedOrder (by norm_num)
  obtain ⟨β, hα₀β, hα₁β⟩ := directed_of (· ≤ ·) α₀ α₁
  have hx_mem : x ∈ p.compactSet β :=
    p.compactSet_mono hα₁β ((p.mem_compactSet_iff α₁ x).mpr (hα₁ (Set.mem_singleton x)))
  have hfix : p.toFun β x = x := p.apply_eq_self_of_mem_compactSet hx_mem
  have heq : f β = f α₀ := hα₀ β hα₀β
  have hx_eq : g (p.toFun β x) = g (p.toFun α₀ x) := congrFun (congrArg UniformFun.toFun heq) x
  simpa [hfix] using hx_eq

end Stabilization

end Papers.arxiv_2109_02092
