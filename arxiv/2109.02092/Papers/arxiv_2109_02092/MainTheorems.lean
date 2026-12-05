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
public import Papers.arxiv_2109_02092.OrderAndExamples
public import Papers.arxiv_2109_02092.Constructions
public import Papers.arxiv_2109_02092.SockMain
public import PaperLib.Topology.Homeomorph.CompactSupportTopology
public import PaperLib.Topology.Order.LongLine
public import PaperLib.Topology.Cardinal.CompactWeight
public import Mathlib.SetTheory.Ordinal.Topology

import PaperLib.Order.Domain.OmegaCpo

/-!
# The Long Line, Finite Mixed Products, and Theorem A (`main:thm:product`)

This module derives the remaining examples and the flagship product theorem of Dahmen and Lukács
(`arXiv:2109.02092`), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **`basic:cor:longline`**: gluing two copies of `ClosedLongRay` along `⊥` equips the Long Line
  `LongLine` with a unique compatible sock (`longLineSock`, `longLineSock_comp_quot`,
  `basic_cor_longLine`) and countable compact weight $\aleph_0$.
- **`basic:cor:long`**: for every $n, m, l < \omega$ and compact Tychonoff/regular space $C$,
  the product
  $$\mathbb{L}^n \times (\mathbb{L}_{\ge 0})^m \times (\omega_1)^l \times C$$
  admits a sock (`basic_cor_long_hasSock`); when $C$ is compact metrizable, the product has
  compact weight $\aleph_0$ (`basic_cor_long_compactWeight`, `basic_cor_long`).
- **Theorem A (`main:thm:product`)**: for every compact metrizable space $C$ and $n, m, l < \omega$,
  the product $\mathbb{L}^n \times (\mathbb{L}_{\ge 0})^m \times (\omega_1)^l \times C$ has the
  Compactly Supported Homeomorphism Property (`main_thm_product`) and $\aleph_0$-tightness
  (`main_thm_product_tight`).
- **Joint non-vacuity checks**: explicit verification on the non-compact, non-metrizable product
  `n = m = l = 1`, `C = Set.Icc (0 : ℝ) 1` and on `ClosedLongRay` for `basic_thm_evalpha`.

## Source correspondence

- `socks.tex`:
  - Corollary (`\label{basic:cor:longline}`, lines 600--618): `longLineSock`,
    `longLineSock_comp_quot`, `basic_cor_longLine`.
  - Corollary (`\label{basic:cor:long}`, lines 692--701): `basic_cor_long_hasSock`,
    `basic_cor_long_compactWeight`, `basic_cor_long`.
  - Theorem A (`\label{main:thm:product}`, lines 267--273, 842--844): `main_thm_product_tight`,
    `main_thm_product`.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology Homeomorph PaperLib.TopologicalSpace

namespace Papers.arxiv_2109_02092

universe u

section LongLineSock

private theorem longLine_quotientMap_const (α : ClosedLongRay × ClosedLongRay)
    {x₁ x₂ : ClosedLongRay ⊕ ClosedLongRay}
    (hx : LongLine.quotientMap x₁ = LongLine.quotientMap x₂) :
    LongLine.quotientMap ((KappaSock.sum closedLongRaySock closedLongRaySock).toFun α x₁) =
      LongLine.quotientMap ((KappaSock.sum closedLongRaySock closedLongRaySock).toFun α x₂) := by
  have hcoe : (⇑LongLine.quotientMap :
      ClosedLongRay ⊕ ClosedLongRay → LongLine) =
        Sum.elim ⇑(TauCeti.DoubleAlong.inl {(⊥ : ClosedLongRay)})
          ⇑(TauCeti.DoubleAlong.inr {(⊥ : ClosedLongRay)}) := by
    rw [LongLine.quotientMap_def]
    exact TauCeti.DoubleAlong.coe_quotientMap {(⊥ : ClosedLongRay)}
  have hsum : ∀ z : ClosedLongRay ⊕ ClosedLongRay,
      LongLine.quotientMap z = Sum.elim ⇑LongLine.inl ⇑LongLine.inr z := fun z ↦ by
    rw [LongLine.inl_def, LongLine.inr_def]
    exact congrFun hcoe z
  cases x₁ with
  | inl y₁ =>
    cases x₂ with
    | inl y₂ =>
      have hinj : LongLine.inl y₁ = LongLine.inl y₂ := by
        simpa only [hsum, Sum.elim_inl] using hx
      rw [LongLine.inl_def] at hinj
      rcases (TauCeti.DoubleAlong.inl_eq_inl_iff _).mp hinj with rfl
      rfl
    | inr y₂ =>
      have heq : LongLine.inl y₁ = LongLine.inr y₂ := by
        simpa only [hsum, Sum.elim_inl, Sum.elim_inr] using hx
      rw [LongLine.inl_def, LongLine.inr_def] at heq
      obtain ⟨rfl, hy₁⟩ := (TauCeti.DoubleAlong.inl_eq_inr_iff _).mp heq
      have hbot : y₁ = ⊥ := mem_singleton_iff.mp hy₁
      subst hbot
      simp only [KappaSock.sum_apply_inl, KappaSock.sum_apply_inr, closedLongRaySock_apply,
        min_eq_left bot_le, hsum, Sum.elim_inl, Sum.elim_inr, LongLine.inl_bot, LongLine.inr_bot]
  | inr y₁ =>
    cases x₂ with
    | inl y₂ =>
      have heq : LongLine.inr y₁ = LongLine.inl y₂ := by
        simpa only [hsum, Sum.elim_inl, Sum.elim_inr] using hx
      rw [LongLine.inl_def, LongLine.inr_def] at heq
      obtain ⟨rfl, hy₁⟩ := (TauCeti.DoubleAlong.inr_eq_inl_iff _).mp heq
      have hbot : y₁ = ⊥ := mem_singleton_iff.mp hy₁
      subst hbot
      simp only [KappaSock.sum_apply_inl, KappaSock.sum_apply_inr, closedLongRaySock_apply,
        min_eq_left bot_le, hsum, Sum.elim_inl, Sum.elim_inr, LongLine.inl_bot, LongLine.inr_bot]
    | inr y₂ =>
      have hinj : LongLine.inr y₁ = LongLine.inr y₂ := by
        simpa only [hsum, Sum.elim_inr] using hx
      rw [LongLine.inr_def] at hinj
      rcases (TauCeti.DoubleAlong.inr_eq_inr_iff _).mp hinj with rfl
      rfl

/-- Explicit sock on `LongLine` descended along `LongLine.quotientMap` from
`KappaSock.sum closedLongRaySock closedLongRaySock`. -/
noncomputable def longLineSock :
    KappaSock (Cardinal.aleph0 : Cardinal.{1}) LongLine (ClosedLongRay × ClosedLongRay) :=
  quotientSock LongLine.quotientMap LongLine.isQuotientMap_quotientMap
    LongLine.isKCoveringMap_quotientMap
    (KappaSock.sum closedLongRaySock closedLongRaySock)
    longLine_quotientMap_const

/-- Commutativity of the quotient-sock diagram for `longLineSock`. -/
theorem longLineSock_comp_quot (α : ClosedLongRay × ClosedLongRay) :
    (longLineSock.toFun α).comp LongLine.quotientMap =
      LongLine.quotientMap.comp
        ((KappaSock.sum closedLongRaySock closedLongRaySock).toFun α) :=
  quotientSock_comp_quot LongLine.quotientMap LongLine.isQuotientMap_quotientMap
    LongLine.isKCoveringMap_quotientMap
    (KappaSock.sum closedLongRaySock closedLongRaySock)
    longLine_quotientMap_const α

/-- **Corollary (`basic:cor:longline`)**: the Long Line `LongLine` has a sock and countable
compact weight (`Cardinal.aleph0`). -/
theorem basic_cor_longLine :
    HasSock LongLine ∧ compactWeight LongLine = Cardinal.aleph0 := by
  refine ⟨hasSock_of_kappaSock longLineSock, ?_⟩
  refine le_antisymm ?_ (aleph0_le_compactWeight LongLine)
  have hkw : compactWeight LongLine ≤ compactWeight (ClosedLongRay ⊕ ClosedLongRay) :=
    basic_prop_kw' LongLine.quotientMap.continuous LongLine.isKCoveringMap_quotientMap
  let e : (ClosedLongRay ⊕ ClosedLongRay) ≃ₜ Σ _ : Bool, ClosedLongRay :=
    { toFun := Sum.elim (fun x ↦ ⟨false, x⟩) (fun x ↦ ⟨true, x⟩)
      invFun := fun p ↦ match p.1 with | false => Sum.inl p.2 | true => Sum.inr p.2
      left_inv := by rintro (x | x) <;> rfl
      right_inv := by rintro ⟨(_ | _), x⟩ <;> rfl
      continuous_toFun :=
        (continuous_sigmaMk (σ := fun _ : Bool ↦ ClosedLongRay) (i := false)).sumElim
          (continuous_sigmaMk (σ := fun _ : Bool ↦ ClosedLongRay) (i := true))
      continuous_invFun := continuous_sigma fun | false => continuous_inl | true => continuous_inr }
  have hsigma : compactWeight (ClosedLongRay ⊕ ClosedLongRay) =
      compactWeight (Σ _ : Bool, ClosedLongRay) :=
    e.compactWeight_eq
  have hcoprod : compactWeight (Σ _ : Bool, ClosedLongRay) =
      ⨆ _ : Bool, Cardinal.lift.{0, 1} (compactWeight ClosedLongRay) :=
    basic_prop_sock_coprod_a Bool (fun _ ↦ ClosedLongRay)
  have hsup : (⨆ _ : Bool, Cardinal.lift.{0, 1} (compactWeight ClosedLongRay)) =
      Cardinal.aleph0 := by
    simp [ClosedLongRay.compactWeight_eq_aleph0]
  exact hkw.trans_eq (hsigma.trans (hcoprod.trans hsup))

end LongLineSock

section ProductCorollaries

private theorem compactWeight_piFin_le (n : ℕ) (X : Type u) [TopologicalSpace X] :
    compactWeight (Fin n → X) ≤ compactWeight X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : SecondCountableTopology (Fin 0 → X) := inferInstance
    rw [compactWeight_eq_aleph0_of_secondCountableTopology (Fin 0 → X)]
    exact aleph0_le_compactWeight X
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hle := compactWeight_pi_le (J := Fin n) (fun _ ↦ X)
    have hfin : Cardinal.lift.{u, 0} #(Fin n) ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_fin, Cardinal.lift_natCast]
      exact (Cardinal.natCast_lt_aleph0).le
    have hsup : (⨆ _ : Fin n, Cardinal.lift.{0, u} (compactWeight X)) = compactWeight X := by
      simp
    rw [hsup] at hle
    have hmul : Cardinal.lift.{u, 0} #(Fin n) * compactWeight X ≤
        Cardinal.aleph0 * compactWeight X := mul_le_mul' hfin le_rfl
    have heq : Cardinal.aleph0 * compactWeight X = compactWeight X :=
      Cardinal.mul_eq_right (aleph0_le_compactWeight X) (aleph0_le_compactWeight X)
        Cardinal.aleph0_ne_zero
    exact hle.trans (hmul.trans_eq heq)

/-- **Corollary (`basic:cor:long`, part 1)**: for every compact regular (in particular, compact
Tychonoff or compact Hausdorff) space `C` and `n, m, l : ℕ`, the product space
`LongLine^n × ClosedLongRay^m × ω₁^l × C` has a sock. -/
theorem basic_cor_long_hasSock (C : Type u) [TopologicalSpace C] [CompactSpace C]
    [RegularSpace C] (n m l : ℕ) :
    HasSock ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
      (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) := by
  have hL : HasSock (Fin n → LongLine) :=
    HasSock.piFin n basic_cor_longLine.1
  have hR : HasSock (Fin m → ClosedLongRay) :=
    HasSock.piFin m basic_cor_longRay.1
  have hO : HasSock (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) :=
    HasSock.piFin l basic_cor_omega_one
  have hC : HasSock C :=
    hasSock_iff.mpr (hasKappaSock_of_compactSpace (Cardinal.aleph0 : Cardinal.{u}) C)
  exact HasSock.prod hL (HasSock.prod hR (HasSock.prod hO hC))

/-- **Corollary (`basic:cor:long`, part 2)**: for every compact metrizable space `C` and
`n, m, l : ℕ`, the product space `LongLine^n × ClosedLongRay^m × ω₁^l × C` has compact weight
`Cardinal.aleph0`. -/
theorem basic_cor_long_compactWeight (C : Type u) [TopologicalSpace C] [CompactSpace C]
    [MetrizableSpace C] (n m l : ℕ) :
    compactWeight ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
      (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_compactWeight _)
  let _ : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  have hL : compactWeight (Fin n → LongLine) ≤ Cardinal.aleph0 :=
    (compactWeight_piFin_le n LongLine).trans basic_cor_longLine.2.le
  have hR : compactWeight (Fin m → ClosedLongRay) ≤ Cardinal.aleph0 :=
    (compactWeight_piFin_le m ClosedLongRay).trans basic_cor_longRay.2.le
  have hO : compactWeight (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) ≤ Cardinal.aleph0 :=
    (compactWeight_piFin_le l (Set.Iio (Cardinal.aleph.{0} 1).ord)).trans
      compactWeight_omega_one.le
  have hC : compactWeight C = Cardinal.aleph0 :=
    compactWeight_eq_aleph0_of_secondCountableTopology C
  have hOC : compactWeight ((Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) ≤
      Cardinal.aleph0 := by
    refine (compactWeight_prod_le _ _).trans (max_le ?_ ?_)
    · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 1}.mpr hO
    · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{1, u}.mpr hC.le
  have hROC : compactWeight ((Fin m → ClosedLongRay) ×
      (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) ≤ Cardinal.aleph0 := by
    refine (compactWeight_prod_le _ _).trans (max_le ?_ ?_)
    · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{max 1 u, 1}.mpr hR
    · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{1, max 1 u}.mpr hOC
  refine (compactWeight_prod_le _ _).trans (max_le ?_ ?_)
  · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{max 1 u, 1}.mpr hL
  · simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{1, max 1 u}.mpr hROC

/-- **Corollary (`basic:cor:long`)**: for every compact metrizable space `C` and `n, m, l : ℕ`,
`LongLine^n × ClosedLongRay^m × ω₁^l × C` has a sock and countable compact weight. -/
theorem basic_cor_long (C : Type u) [TopologicalSpace C] [CompactSpace C] [MetrizableSpace C]
    (n m l : ℕ) :
    HasSock ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
        (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) ∧
      compactWeight ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
        (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) = Cardinal.aleph0 :=
  ⟨basic_cor_long_hasSock C n m l, basic_cor_long_compactWeight C n m l⟩

/-- Strengthened version of Theorem A (`main:thm:product`): for every compact metrizable space `C`
and `n, m, l : ℕ`, `LongLine^n × ClosedLongRay^m × ω₁^l × C` has `HasCSHP` and
`compactSupportStoneCechTopology` is countably tight (`≤ ℵ₀`). -/
theorem main_thm_product_tight (C : Type u) [TopologicalSpace C] [CompactSpace C]
    [MetrizableSpace C] (n m l : ℕ) :
    HasCSHP ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
        (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) ∧
      @topologicalTightness _ (compactSupportStoneCechTopology
        ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
          (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C)) ≤ Cardinal.aleph0 := by
  let _ : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  exact main_thm_sock le_rfl (hasSock_iff.mp (basic_cor_long_hasSock C n m l))
    (basic_cor_long_compactWeight C n m l).le

/-- **Theorem A (`main:thm:product`)**: for every compact metrizable space `C` and `n, m, l : ℕ`,
the product space `LongLine^n × ClosedLongRay^m × ω₁^l × C` has the Compactly Supported
Homeomorphism Property (`TopologicalSpace.HasCSHP`). -/
theorem main_thm_product (C : Type u) [TopologicalSpace C] [CompactSpace C] [MetrizableSpace C]
    (n m l : ℕ) :
    HasCSHP ((Fin n → LongLine) × (Fin m → ClosedLongRay) ×
      (Fin l → Set.Iio (Cardinal.aleph.{0} 1).ord) × C) :=
  (main_thm_product_tight C n m l).1

end ProductCorollaries

section NonVacuity

/-- Intended-domain joint witness for `main_thm_product`, `basic_cor_long`, `main_thm_sock`,
and `basic_thm_evalpha`: the non-compact, non-metrizable product
`LongLine¹ × ClosedLongRay¹ × ω₁¹ × [0, 1]` simultaneously satisfies every hypothesis and
conclusion, and `ClosedLongRay` witnesses stabilization for `basic_thm_evalpha`. -/
theorem witness_intended_domain_nonvacuous :
    let P := (Fin 1 → LongLine) × (Fin 1 → ClosedLongRay) ×
      (Fin 1 → Set.Iio (Cardinal.aleph.{0} 1).ord) × Set.Icc (0 : ℝ) 1
    Nontrivial P ∧ ¬ CompactSpace P ∧ HasSock P ∧ compactWeight P = Cardinal.aleph0 ∧
      HasCSHP P ∧
      ∀ g : C(ClosedLongRay, ℝ), ∃ α₀ : ClosedLongRay,
        g = g.comp (closedLongRaySock.toFun α₀) := by
  let C := Set.Icc (0 : ℝ) 1
  let P := (Fin 1 → LongLine) × (Fin 1 → ClosedLongRay) ×
    (Fin 1 → Set.Iio (Cardinal.aleph.{0} 1).ord) × C
  have hntP : Nontrivial P := by
    let p₀ : P := (fun _ ↦ LongLine.origin, fun _ ↦ ⊥,
      fun _ ↦ ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩, ⟨0, le_rfl, zero_le_one⟩)
    let p₁ : P := (fun _ ↦ LongLine.origin, fun _ ↦ ⊥,
      fun _ ↦ ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩, ⟨1, zero_le_one, le_rfl⟩)
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have hval := congrArg (fun z : P ↦ (z.2.2.2 : ℝ)) h
    norm_num [p₀, p₁] at hval
  have hncP : ¬ CompactSpace P := by
    intro hcomp
    let f : P → LongLine := fun z ↦ z.1 0
    have hf : Continuous f := (continuous_apply 0).comp continuous_fst
    have hsurj : Function.Surjective f := fun y ↦
      ⟨(fun _ ↦ y, fun _ ↦ ⊥, fun _ ↦ ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩,
        ⟨0, le_rfl, zero_le_one⟩), rfl⟩
    have hcompL : CompactSpace LongLine :=
      isCompact_univ_iff.mp (hsurj.range_eq ▸ isCompact_range hf)
    exact LongLine.not_compactSpace hcompL
  have hsock : HasSock P := basic_cor_long_hasSock C 1 1 1
  have hkw : compactWeight P = Cardinal.aleph0 := basic_cor_long_compactWeight C 1 1 1
  have hcshp : HasCSHP P := main_thm_product C 1 1 1
  refine ⟨hntP, hncP, hsock, hkw, hcshp, fun g ↦ ?_⟩
  refine basic_thm_evalpha closedLongRaySock (fun {α β} h ↦ ?_) g
  apply ContinuousMap.ext
  intro x
  simp [min_assoc, min_eq_right h]

end NonVacuity

end Papers.arxiv_2109_02092
