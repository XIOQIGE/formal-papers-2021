module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Defs

import Mathlib.Data.Finset.Sort
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Unrestricted (`K = ∞`) State Space `BV_{∞,𝒫}(a, b)` and Extended Jumps (`arXiv:2106.06470v2`)

Extended-real measurable space `L0ERealIoo`, finite partitions `IntervalPartition`,
piecewise-escaped bounded variation space `MemBVInftyP` (`BV_{∞,𝒫}(a, b)`), finite locus
`finiteLocus` (`𝓕(u)`), canonical real truncation `finitePartFun`, and extended approximate
one-sided limits and jump set (`extRightLim`, `extLeftLim`, `extJumpSet`, `extJumpAbs`).

## Main declarations

- `Papers.«arxiv-2106.06470».L0ERealIoo`, `L1Ioo.toL0EReal`, `TendstoAEL0`.
- `Papers.«arxiv-2106.06470».IntervalPartition`, `BVInftyRep`, `MemBVInftyP`, `finiteLocus`,
  `finitePartFun`, `BVInftyRep.finiteLocus_eq`, `BVInftyRep.memBV_finitePartFun`.
- `Papers.«arxiv-2106.06470».HasExtApproxRightLim`, `HasExtApproxLeftLim`, `extRightLim`,
  `extLeftLim`, `extJumpSet`, `extJumpAbs`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned` (lines 470–475, 491–493).

## Formalization notes

None.
-/

@[expose] public section
open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Extended-real measurable classes `L⁰((a, b); EReal)` and partitions `𝒫` -/

/-- The space `L⁰((a, b); EReal)` of `ℒ¹`-a.e. equivalence classes of `EReal`-valued functions. -/
abbrev L0ERealIoo (a b : ℝ) : Type := ℝ →ₘ[volume.restrict (Ioo a b)] EReal

/-- Canonical inclusion `L¹(a, b) → L⁰((a, b); EReal)` via `(u x : EReal)`. -/
noncomputable def L1Ioo.toL0EReal {a b : ℝ} (u : L1Ioo a b) : L0ERealIoo a b :=
  AEEqFun.mk (fun x ↦ ((u : ℝ → ℝ) x : EReal))
    ((continuous_coe_real_ereal.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable)

/-- Almost-everywhere evaluation of `L1Ioo.toL0EReal u` on `(a, b)`. -/
theorem L1Ioo.coeFn_toL0EReal {a b : ℝ} (u : L1Ioo a b) :
    (L1Ioo.toL0EReal u : ℝ → EReal) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ((u : ℝ → ℝ) x : EReal) :=
  AEEqFun.coeFn_mk _ _

/-- Injectivity of `L1Ioo.toL0EReal : L¹(a, b) → L⁰((a, b); EReal)`. -/
theorem L1Ioo.toL0EReal_injective {a b : ℝ} :
    Injective (L1Ioo.toL0EReal (a := a) (b := b)) := fun u₁ u₂ h ↦ by
  refine Lp.ext_iff.mpr ?_
  have hae : (fun x ↦ ((u₁ : ℝ → ℝ) x : EReal)) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ((u₂ : ℝ → ℝ) x : EReal) :=
    (L1Ioo.coeFn_toL0EReal u₁).symm.trans (by rw [h]; exact L1Ioo.coeFn_toL0EReal u₂)
  exact hae.mono fun _ hx ↦ EReal.coe_eq_coe_iff.mp hx

/-- Pointwise a.e. convergence `u_n → u` on `(a, b)` in `L⁰((a, b); EReal)`. -/
def TendstoAEL0 (a b : ℝ) (uSeq : ℕ → L0ERealIoo a b) (u : L0ERealIoo a b) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ (uSeq n : ℝ → EReal) x) atTop
    (𝓝 ((u : ℝ → EReal) x))

/-- Finite strictly increasing partition `a = x_0 < x_1 < ... < x_m = b` (`𝒫`, `main.tex:470`). -/
structure IntervalPartition (a b : ℝ) where
  /-- Number of subintervals `m`. -/
  m : ℕ
  /-- Partition nodes `x_0, ..., x_m`. -/
  pts : Fin (m + 1) → ℝ
  /-- Left endpoint `x_0 = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint `x_m = b`. -/
  pts_last : pts (Fin.last m) = b
  /-- Strict monotonicity `x_0 < x_1 < ... < x_m`. -/
  strictMono : StrictMono pts

section PartitionAPI
variable {a b : ℝ}

/-- Every partition of `(a, b)` with `a < b` has `1 ≤ m`. -/
theorem IntervalPartition.one_le_m (P : IntervalPartition a b) (hab : a < b) : 1 ≤ P.m := by
  by_contra h
  have hm0 : P.m = 0 := Nat.eq_zero_of_not_pos h
  have h0last : (0 : Fin (P.m + 1)) = Fin.last P.m := by ext; simp [hm0]
  have h1 := P.pts_zero
  rw [h0last, P.pts_last] at h1
  exact hab.ne h1.symm

/-- Open subinterval `(x_{i-1}, x_i)` (`i : Fin P.m`) of `P : IntervalPartition a b`. -/
def IntervalPartition.subinterval (P : IntervalPartition a b) (i : Fin P.m) : Set ℝ :=
  Ioo (P.pts i.castSucc) (P.pts i.succ)

/-- Interior partition points `{x_1, ..., x_{m-1}} = (a, b) ∩ range P.pts`. -/
def IntervalPartition.interiorPts (P : IntervalPartition a b) : Set ℝ :=
  Ioo a b ∩ range P.pts

/-- Trivial `1`-interval partition `(a, b)` when `a < b`. -/
def IntervalPartition.trivial (hab : a < b) : IntervalPartition a b where
  m := 1
  pts := ![a, b]
  pts_zero := rfl
  pts_last := rfl
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Two-interval partition `(a, c, b)` for `a < c < b`. -/
def IntervalPartition.twoPt {c : ℝ} (hac : a < c) (hcb : c < b) : IntervalPartition a b where
  m := 2
  pts := ![a, c, b]
  pts_zero := rfl
  pts_last := rfl
  strictMono i j hij := by
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · simpa using hac
    · simpa using hac.trans hcb
    · exact (Nat.not_lt_zero _ hij).elim
    · exact (lt_irrefl _ hij).elim
    · simpa using hcb
    · exact (Nat.not_lt_zero _ hij).elim
    · exact ((by decide : ¬(2 : Fin 3) < 1) hij).elim
    · exact (lt_irrefl _ hij).elim

/-- Every subinterval `(x_{i-1}, x_i)` satisfies `x_{i-1} < x_i` and `⊆ (a, b)`. -/
theorem IntervalPartition.subinterval_props (P : IntervalPartition a b) (i : Fin P.m) :
    P.pts i.castSucc < P.pts i.succ ∧ P.subinterval i ⊆ Ioo a b :=
  ⟨P.strictMono Fin.castSucc_lt_succ, fun _ hx ↦
    ⟨by linarith [P.pts_zero, P.strictMono.monotone (Fin.zero_le i.castSucc), hx.1],
      by linarith [P.pts_last, P.strictMono.monotone (Fin.le_last i.succ), hx.2]⟩⟩

/-- Subintervals of `P` are pairwise disjoint. -/
theorem IntervalPartition.pairwise_disjoint_subinterval (P : IntervalPartition a b) :
    Pairwise fun i j : Fin P.m ↦ Disjoint (P.subinterval i) (P.subinterval j) := by
  intro i j hij; rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hxi.2, hxj.1, P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · exact hij rfl
  · linarith [hxj.2, hxi.1, P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Finiteness of `P.interiorPts`. -/
theorem IntervalPartition.finite_interiorPts (P : IntervalPartition a b) :
    P.interiorPts.Finite := (finite_range P.pts).subset inter_subset_right

/-- Null Lebesgue measure of `P.interiorPts`. -/
theorem IntervalPartition.volume_interiorPts (P : IntervalPartition a b) :
    volume P.interiorPts = 0 := P.finite_interiorPts.countable.measure_zero volume

/-- Exact cardinality `# P.interiorPts = P.m - 1` when `a < b`. -/
theorem IntervalPartition.ncard_interiorPts_eq (P : IntervalPartition a b) (hab : a < b) :
    P.interiorPts.ncard = P.m - 1 := by
  let S : Set (Fin (P.m + 1)) := {j | 0 < j.1 ∧ j.1 < P.m}
  have himg : P.interiorPts = P.pts '' S := by
    ext x; simp only [IntervalPartition.interiorPts, mem_inter_iff, mem_Ioo, mem_range, mem_image,
      S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hax, hxb⟩, j, rfl⟩
      refine ⟨j, ⟨Nat.pos_of_ne_zero fun hj0 ↦
          hax.ne (by rw [show j = 0 from Fin.ext hj0, P.pts_zero]),
        lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun hjm ↦
          hxb.ne (by rw [show j = Fin.last P.m from Fin.ext hjm, P.pts_last])⟩, rfl⟩
    · rintro ⟨j, ⟨hj0, hjm⟩, rfl⟩
      have h0j : (0 : Fin (P.m + 1)) < j := hj0
      have hjl : j < Fin.last P.m := hjm
      exact ⟨⟨by linarith [P.pts_zero, P.strictMono h0j],
        by linarith [P.pts_last, P.strictMono hjl]⟩, j, rfl⟩
  rw [himg, ncard_image_of_injective _ P.strictMono.injective]
  have himg2 : Fin.val '' S = Ioo 0 P.m := by
    ext k; simp only [mem_image, S, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨_, hk, he⟩ ↦ he ▸ hk, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← ncard_image_of_injective S Fin.val_injective, himg2, Set.ncard_eq_toFinset_card',
    Set.toFinset_Ioo, Nat.card_Ioo]
  have := P.one_le_m hab; omega

/-- Decomposition `(a, b) \ {x_1, ..., x_{m-1}} = ⋃_{i=1}^m (x_{i-1}, x_i)`. -/
theorem IntervalPartition.sdiff_interiorPts_eq_iUnion (P : IntervalPartition a b) :
    Ioo a b \ P.interiorPts = ⋃ i : Fin P.m, P.subinterval i := by
  ext x; simp only [Set.mem_sdiff, IntervalPartition.interiorPts, mem_inter_iff, mem_range,
    mem_iUnion]
  constructor
  · rintro ⟨hx, hnot⟩
    let J : Finset (Fin (P.m + 1)) := Finset.univ.filter fun j ↦ P.pts j ≤ x
    have h0 : (0 : Fin (P.m + 1)) ∈ J := by simp [J, P.pts_zero, hx.1.le]
    let j₀ := J.max' ⟨0, h0⟩
    have hj₀_le : P.pts j₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem J ⟨0, h0⟩)).2
    have hj₀_lt : P.pts j₀ < x := hj₀_le.lt_of_ne fun heq ↦ hnot ⟨hx, j₀, heq⟩
    have hj₀_not_last : j₀ ≠ Fin.last P.m := fun hl ↦ by
      rw [hl, P.pts_last] at hj₀_lt; exact hx.2.not_gt hj₀_lt
    let i : Fin P.m := ⟨j₀.1, lt_of_le_of_ne (Nat.le_of_lt_succ j₀.2)
      fun hv ↦ hj₀_not_last (Fin.ext hv)⟩
    have hcast : i.castSucc = j₀ := Fin.ext rfl
    refine ⟨i, hcast ▸ hj₀_lt, ?_⟩
    by_contra hge
    have hge' : P.pts i.succ ≤ x := le_of_not_gt hge
    have hle := Finset.le_max' J i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge'⟩)
    exact (Fin.castSucc_lt_succ (i := i)).not_ge (hcast ▸ hle)
  · rintro ⟨i, hxi⟩
    refine ⟨(P.subinterval_props i).2 hxi, fun ⟨_, j, hj⟩ ↦ ?_⟩
    subst hj
    rcases le_or_gt j i.castSucc with hle | hgt
    · exact (P.strictMono.monotone hle).not_gt hxi.1
    · have hle : i.succ ≤ j := hgt
      exact (P.strictMono.monotone hle).not_gt hxi.2

/-- Partition constructed from any finite subset `S ⊆ (a, b)` with `interiorPts = S`. -/
noncomputable def IntervalPartition.ofFinset (hab : a < b) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Ioo a b) : IntervalPartition a b := by
  classical
  let T : Finset ℝ := insert a (insert b S)
  have ha_mem : a ∈ T := Finset.mem_insert_self a _
  have hb_mem : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self b S)
  have hcard : 2 ≤ T.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ T := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (by simp [hab.ne] : ({a, b} : Finset ℝ).card = 2) ▸ Finset.card_le_card hsub
  let m := T.card - 1
  have hm : T.card = m + 1 := by omega
  let e : Fin (m + 1) ≃o T := T.orderIsoOfFin hm
  refine
    { m := m
      pts := fun j ↦ (e j).1
      pts_zero := ?_
      pts_last := ?_
      strictMono := fun _ _ hij ↦ e.strictMono hij }
  · have hle0 : (e 0).1 ≤ a :=
      (Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨a, ha_mem⟩)))).trans_eq (by simp)
    refine le_antisymm hle0 ?_
    have hmem := (e 0).2; simp only [T, Finset.mem_insert] at hmem
    rcases hmem with heq | heq | hs
    · exact heq.ge
    · linarith [hab, heq]
    · exact (hS hs).1.le
  · have hgel : b ≤ (e (Fin.last m)).1 := (by simp : (e (e.symm ⟨b, hb_mem⟩)).1 = b) ▸
      Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last (e.symm ⟨b, hb_mem⟩)))
    refine le_antisymm ?_ hgel
    have hmem := (e (Fin.last m)).2; simp only [T, Finset.mem_insert] at hmem
    rcases hmem with heq | heq | hs
    · linarith [hab, heq]
    · exact heq.le
    · exact (hS hs).2.le

/-- The interior points of `IntervalPartition.ofFinset hab S hS` equal `S`. -/
theorem IntervalPartition.interiorPts_ofFinset (hab : a < b) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Ioo a b) :
    (IntervalPartition.ofFinset hab S hS).interiorPts = (S : Set ℝ) := by
  classical
  let T : Finset ℝ := insert a (insert b S)
  have hcard : 2 ≤ T.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ T := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [T]
    exact (by simp [hab.ne] : ({a, b} : Finset ℝ).card = 2) ▸ Finset.card_le_card hsub
  have hm : T.card = T.card - 1 + 1 := by omega
  have hrange : range (IntervalPartition.ofFinset hab S hS).pts = (T : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (T.orderIsoOfFin hm j).2
    · intro hx
      refine ⟨(T.orderIsoOfFin hm).symm ⟨x, hx⟩, ?_⟩
      change ((T.orderIsoOfFin hm) ((T.orderIsoOfFin hm).symm ⟨x, hx⟩)).1 = x
      exact congrArg Subtype.val ((T.orderIsoOfFin hm).apply_symm_apply ⟨x, hx⟩)
  ext x
  rw [IntervalPartition.interiorPts, mem_inter_iff, hrange]
  simp only [T, mem_Ioo, Finset.mem_coe, Finset.mem_insert]
  exact ⟨fun ⟨⟨hax, hxb⟩, h⟩ ↦ (h.resolve_left hax.ne').resolve_left hxb.ne,
    fun hx ↦ ⟨hS hx, Or.inr (Or.inr hx)⟩⟩

end PartitionAPI

/-! ### 2. `BV_{∞,𝒫}(a, b)`, `𝓕(u)`, `finitePartFun`, `extRightLim`/`extLeftLim`, and `J_u` -/

/-- Piecewise decomposition witness `u = w + ∑_{i=1}^m α_i χ_{(x_{i-1}, x_i)}` (`eq:u-w-alphai`). -/
structure BVInftyRep (a b : ℝ) (u : L0ERealIoo a b) where
  /-- Underlying interval partition `(x_0, ..., x_m) ∈ 𝒫`. -/
  part : IntervalPartition a b
  /-- Real-valued `BV(a, b)` component `w`. -/
  w : ℝ → ℝ
  /-- Membership `w ∈ BV(a, b)`. -/
  memBV_w : MemBV volume (iooOpens a b) w
  /-- Escape value `α_i ∈ {-∞, 0, +∞}` on each subinterval `(x_{i-1}, x_i)`. -/
  α : Fin part.m → EReal
  /-- Three-valuedness `α_i ∈ {⊥, 0, ⊤}`. -/
  α_mem : ∀ i, α i ∈ ({⊥, 0, ⊤} : Set EReal)
  /-- Almost-everywhere decomposition `u = w + α_i` on `(x_{i-1}, x_i)`. -/
  ae_eq : ∀ i : Fin part.m, ∀ᵐ x ∂volume.restrict (part.subinterval i),
    (u : ℝ → EReal) x = (w x : EReal) + α i

/-- Membership predicate `u ∈ BV_{∞,𝒫}(a, b)` (`main.tex:471–474`). -/
def MemBVInftyP (a b : ℝ) (u : L0ERealIoo a b) : Prop := Nonempty (BVInftyRep a b u)

/-- Finite locus `𝓕(u)` (`main.tex:474`): open set of points in `(a, b)` possessing an open
neighborhood where `u` is finite almost everywhere. -/
def finiteLocus (a b : ℝ) (u : L0ERealIoo a b) : Set ℝ :=
  {x ∈ Ioo a b | ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo a b ∧
    ∀ᵐ y ∂volume.restrict (Ioo (x - δ) (x + δ)), (u : ℝ → EReal) y ≠ ⊥ ∧ (u : ℝ → EReal) y ≠ ⊤}

/-- Real-valued truncation `u · χ_{𝓕(u)}` of `u : L0ERealIoo a b` onto `𝓕(u)`. -/
noncomputable def finitePartFun (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) : ℝ := by
  classical exact if x ∈ finiteLocus a b u then ((u : ℝ → EReal) x).toReal else 0

/-- Extended approximate right limit `u(x+) = L` in `EReal` at `x`. -/
def HasExtApproxRightLim (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) (L : EReal) : Prop :=
  ∀ U ∈ 𝓝 L, Tendsto (fun ρ : ℝ ↦
    volume.real {y ∈ Ioo x (x + ρ) ∩ Ioo a b | (u : ℝ → EReal) y ∉ U} / ρ) (𝓝[>] 0) (𝓝 0)

/-- Extended approximate left limit `u(x-) = L` in `EReal` at `x`. -/
def HasExtApproxLeftLim (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) (L : EReal) : Prop :=
  ∀ U ∈ 𝓝 L, Tendsto (fun ρ : ℝ ↦
    volume.real {y ∈ Ioo (x - ρ) x ∩ Ioo a b | (u : ℝ → EReal) y ∉ U} / ρ) (𝓝[>] 0) (𝓝 0)

/-- Extended approximate right limit value `u(x+) ∈ EReal` (`0` if undefined). -/
noncomputable def extRightLim (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) : EReal := by
  classical exact if h : ∃ L, HasExtApproxRightLim a b u x L then h.choose else 0

/-- Extended approximate left limit value `u(x-) ∈ EReal` (`0` if undefined). -/
noncomputable def extLeftLim (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) : EReal := by
  classical exact if h : ∃ L, HasExtApproxLeftLim a b u x L then h.choose else 0

/-- Extended jump set `J_u = {x ∈ (a, b) : u(x+) ≠ u(x-)}` (`main.tex:474`). -/
def extJumpSet (a b : ℝ) (u : L0ERealIoo a b) : Set ℝ :=
  {x ∈ Ioo a b | extRightLim a b u x ≠ extLeftLim a b u x}

/-- Extended jump amplitude `|[u](x)| ∈ ℝ≥0∞` (`0` when `u(x+) = u(x-)`, finite `|u(x+) - u(x-)|`
when both limits are finite reals, and `⊤` at infinite jumps). -/
noncomputable def extJumpAbs (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) : ℝ≥0∞ :=
  let r := extRightLim a b u x
  let l := extLeftLim a b u x
  if r = l then 0
  else if r ≠ ⊥ ∧ r ≠ ⊤ ∧ l ≠ ⊥ ∧ l ≠ ⊤ then ENNReal.ofReal |r.toReal - l.toReal|
  else ⊤

section BVInftyAPI
variable {a b : ℝ} {u : L0ERealIoo a b}

/-- Defining equivalence for `TendstoAEL0`. -/
theorem tendstoAEL0_iff (a b : ℝ) (uSeq : ℕ → L0ERealIoo a b) (u : L0ERealIoo a b) :
    TendstoAEL0 a b uSeq u ↔ ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun n ↦ (uSeq n : ℝ → EReal) x) atTop (𝓝 ((u : ℝ → EReal) x)) := Iff.rfl
/-- Unfolding identity for `IntervalPartition.subinterval`. -/
theorem IntervalPartition.subinterval_def (P : IntervalPartition a b) (i : Fin P.m) :
    P.subinterval i = Ioo (P.pts i.castSucc) (P.pts i.succ) := rfl
/-- Unfolding identity for `IntervalPartition.interiorPts`. -/
theorem IntervalPartition.interiorPts_def (P : IntervalPartition a b) :
    P.interiorPts = Ioo a b ∩ range P.pts := rfl
/-- Defining equivalence for `MemBVInftyP`. -/
theorem memBVInftyP_iff (a b : ℝ) (u : L0ERealIoo a b) :
    MemBVInftyP a b u ↔ Nonempty (BVInftyRep a b u) := Iff.rfl
/-- Membership equivalence for `finiteLocus`. -/
theorem mem_finiteLocus_iff {x : ℝ} :
    x ∈ finiteLocus a b u ↔ x ∈ Ioo a b ∧ ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo a b ∧
      ∀ᵐ y ∂volume.restrict (Ioo (x - δ) (x + δ)),
        (u : ℝ → EReal) y ≠ ⊥ ∧ (u : ℝ → EReal) y ≠ ⊤ := Iff.rfl
/-- Evaluation of `finitePartFun` on `finiteLocus`. -/
theorem finitePartFun_of_mem {x : ℝ} (hx : x ∈ finiteLocus a b u) :
    finitePartFun a b u x = ((u : ℝ → EReal) x).toReal := by
  classical rw [finitePartFun, ite_eq_left hx]
/-- Evaluation of `finitePartFun` outside `finiteLocus`. -/
theorem finitePartFun_of_notMem {x : ℝ} (hx : x ∉ finiteLocus a b u) :
    finitePartFun a b u x = 0 := by
  classical rw [finitePartFun, ite_eq_right hx]
/-- Defining equivalence for `HasExtApproxRightLim`. -/
theorem hasExtApproxRightLim_iff (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) (L : EReal) :
    HasExtApproxRightLim a b u x L ↔ ∀ U ∈ 𝓝 L, Tendsto (fun ρ : ℝ ↦
      volume.real {y ∈ Ioo x (x + ρ) ∩ Ioo a b | (u : ℝ → EReal) y ∉ U} / ρ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl
/-- Defining equivalence for `HasExtApproxLeftLim`. -/
theorem hasExtApproxLeftLim_iff (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) (L : EReal) :
    HasExtApproxLeftLim a b u x L ↔ ∀ U ∈ 𝓝 L, Tendsto (fun ρ : ℝ ↦
      volume.real {y ∈ Ioo (x - ρ) x ∩ Ioo a b | (u : ℝ → EReal) y ∉ U} / ρ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl
/-- Membership equivalence for `extJumpSet`. -/
@[simp] theorem mem_extJumpSet_iff {x : ℝ} :
    x ∈ extJumpSet a b u ↔ x ∈ Ioo a b ∧ extRightLim a b u x ≠ extLeftLim a b u x := Iff.rfl
/-- Evaluation identity for `extJumpAbs`. -/
theorem extJumpAbs_apply (a b : ℝ) (u : L0ERealIoo a b) (x : ℝ) :
    extJumpAbs a b u x =
      if extRightLim a b u x = extLeftLim a b u x then 0
      else if extRightLim a b u x ≠ ⊥ ∧ extRightLim a b u x ≠ ⊤ ∧
          extLeftLim a b u x ≠ ⊥ ∧ extLeftLim a b u x ≠ ⊤ then
        ENNReal.ofReal |(extRightLim a b u x).toReal - (extLeftLim a b u x).toReal|
      else ⊤ := rfl

/-- Inclusion `finiteLocus a b u ⊆ Ioo a b`. -/
theorem finiteLocus_subset_Ioo : finiteLocus a b u ⊆ Ioo a b := fun _ hx ↦ hx.1

/-- Openness of `finiteLocus a b u`. -/
theorem isOpen_finiteLocus : IsOpen (finiteLocus a b u) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨_, δ, hδ, hsub, hae⟩
  refine ⟨Ioo (x - δ) (x + δ), ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  intro z hz
  let η := min (z - (x - δ)) ((x + δ) - z)
  have hη : 0 < η := lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)
  have hsub_z : Ioo (z - η) (z + η) ⊆ Ioo (x - δ) (x + δ) := fun y hy ↦
    ⟨by linarith [min_le_left (z - (x - δ)) ((x + δ) - z), hy.1],
      by linarith [min_le_right (z - (x - δ)) ((x + δ) - z), hy.2]⟩
  exact ⟨hsub hz, η, hη, hsub_z.trans hsub, ae_restrict_of_ae_restrict_of_subset hsub_z hae⟩

/-- For `u₀ ∈ L¹(a, b)`, `finiteLocus a b (L1Ioo.toL0EReal u₀) = Ioo a b`. -/
theorem finiteLocus_toL0EReal (u₀ : L1Ioo a b) :
    finiteLocus a b (L1Ioo.toL0EReal u₀) = Ioo a b := by
  refine Subset.antisymm finiteLocus_subset_Ioo fun x hx ↦ ⟨hx, ?_⟩
  let δ := min (x - a) (b - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hsub : Ioo (x - δ) (x + δ) ⊆ Ioo a b := fun y hy ↦
    ⟨by linarith [min_le_left (x - a) (b - x), hy.1],
      by linarith [min_le_right (x - a) (b - x), hy.2]⟩
  refine ⟨δ, hδ, hsub, (ae_restrict_of_ae_restrict_of_subset hsub
    (L1Ioo.coeFn_toL0EReal u₀)).mono fun y hy ↦ ?_⟩
  rw [hy]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Every `BV(a, b)` function embeds into `BV_{∞,𝒫}(a, b)` when `a < b`. -/
theorem memBVInftyP_of_memBV (hab : a < b) {u₀ : L1Ioo a b}
    (hu₀ : MemBV volume (iooOpens a b) u₀) : MemBVInftyP a b (L1Ioo.toL0EReal u₀) := by
  refine ⟨{
    part := IntervalPartition.trivial hab, w := u₀, memBV_w := hu₀,
    α := fun _ ↦ 0, α_mem := fun _ ↦ by simp, ae_eq := fun i ↦ ?_ }⟩
  fin_cases i
  have hsub : (IntervalPartition.trivial hab).subinterval ⟨0, Nat.zero_lt_one⟩ ⊆ Ioo a b :=
    ((IntervalPartition.trivial hab).subinterval_props ⟨0, Nat.zero_lt_one⟩).2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (L1Ioo.coeFn_toL0EReal u₀)] with x hx
  rw [hx, add_zero]

private lemma ae_notMem_interiorPts (P : IntervalPartition a b) (A : Set ℝ) :
    ∀ᵐ y ∂volume.restrict A, y ∉ P.interiorPts := by
  refine ae_iff.mpr (nonpos_iff_eq_zero.mp ?_)
  exact (Measure.restrict_apply_le A _).trans
    ((measure_mono fun y hy ↦ by simpa using hy).trans_eq P.volume_interiorPts)

/-- Exact agreement `𝓕(u) = (⋃_{i : α_i = 0} [x_{i-1}, x_i])°` (`main.tex:474`). -/
theorem BVInftyRep.finiteLocus_eq (rep : BVInftyRep a b u) :
    finiteLocus a b u =
      interior (⋃ (i : Fin rep.part.m) (_ : rep.α i = 0),
        Icc (rep.part.pts i.castSucc) (rep.part.pts i.succ)) := by
  let S := ⋃ (i : Fin rep.part.m) (_ : rep.α i = 0),
    Icc (rep.part.pts i.castSucc) (rep.part.pts i.succ)
  have hS_sub : S ⊆ Icc a b := by
    rintro x ⟨_, ⟨i, rfl⟩, _, ⟨_, rfl⟩, hx⟩
    exact ⟨by linarith [rep.part.pts_zero, rep.part.strictMono.monotone (Fin.zero_le i.castSucc),
        hx.1],
      by linarith [rep.part.pts_last, rep.part.strictMono.monotone (Fin.le_last i.succ), hx.2]⟩
  refine Subset.antisymm (fun x ⟨hx, δ, hδ, hsub, hae⟩ ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_interior]
    refine ⟨Ioo (x - δ) (x + δ), ?_, isOpen_Ioo, by linarith, by linarith⟩
    intro y hy
    have hy_ioo : y ∈ Ioo a b := hsub hy
    have hα0 : ∀ i : Fin rep.part.m, (Ioo (x - δ) (x + δ) ∩ rep.part.subinterval i).Nonempty →
        rep.α i = 0 := by
      intro i hne
      rcases rep.α_mem i with hbot | hzero | htop
      · exfalso
        have hpos := (isOpen_Ioo.inter isOpen_Ioo).measure_pos volume hne
        have hae_int : ∀ᵐ z ∂volume.restrict (Ioo (x - δ) (x + δ) ∩ rep.part.subinterval i),
            False := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
            ae_restrict_of_ae_restrict_of_subset inter_subset_right (rep.ae_eq i)] with z hz1 hz2
          rw [hbot, EReal.add_bot] at hz2; exact hz1.1 hz2
        rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
          univ_inter] at hae_int
        exact hpos.ne' hae_int
      · exact hzero
      · exfalso
        have hpos := (isOpen_Ioo.inter isOpen_Ioo).measure_pos volume hne
        have hae_int : ∀ᵐ z ∂volume.restrict (Ioo (x - δ) (x + δ) ∩ rep.part.subinterval i),
            False := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
            ae_restrict_of_ae_restrict_of_subset inter_subset_right (rep.ae_eq i)] with z hz1 hz2
          rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hz2; exact hz1.2 hz2
        rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
          univ_inter] at hae_int
        exact hpos.ne' hae_int
    by_cases hy_int : y ∈ rep.part.interiorPts
    · obtain ⟨_, j, rfl⟩ := hy_int
      have hj_not_last : j ≠ Fin.last rep.part.m := fun hl ↦ by
        rw [hl, rep.part.pts_last] at hy_ioo; exact hy_ioo.2.ne rfl
      let i : Fin rep.part.m := ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
        fun hv ↦ hj_not_last (Fin.ext hv)⟩
      have hcast : i.castSucc = j := Fin.ext rfl
      have hy_cast : rep.part.pts i.castSucc ∈ Ioo (x - δ) (x + δ) := hcast ▸ hy
      have hlt : rep.part.pts i.castSucc < min (x + δ) (rep.part.pts i.succ) :=
        lt_min hy_cast.2 (rep.part.subinterval_props i).1
      let z := (rep.part.pts i.castSucc + min (x + δ) (rep.part.pts i.succ)) / 2
      have hz_def : z = (rep.part.pts i.castSucc + min (x + δ) (rep.part.pts i.succ)) / 2 := rfl
      have hz_mem : z ∈ Ioo (x - δ) (x + δ) ∩ rep.part.subinterval i :=
        ⟨⟨by linarith [hy_cast.1, hlt, hz_def],
            by linarith [min_le_left (x + δ) (rep.part.pts i.succ), hlt, hz_def]⟩,
          ⟨by linarith [hlt, hz_def],
            by linarith [min_le_right (x + δ) (rep.part.pts i.succ), hlt, hz_def]⟩⟩
      refine mem_iUnion₂.mpr ⟨i, hα0 i ⟨z, hz_mem⟩, ?_⟩
      rw [← hcast]
      exact ⟨le_rfl, (rep.part.subinterval_props i).1.le⟩
    · have hy_un : y ∈ ⋃ i : Fin rep.part.m, rep.part.subinterval i := by
        rw [← rep.part.sdiff_interiorPts_eq_iUnion]; exact ⟨hy_ioo, hy_int⟩
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy_un
      exact mem_iUnion₂.mpr ⟨i, hα0 i ⟨y, hy, hyi⟩, Ioo_subset_Icc_self hyi⟩
  · obtain ⟨U, hUS, hUo, hxU⟩ := mem_interior.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hioo_ball : Ioo (x - r) (x + r) ⊆ Metric.ball x r := fun z hz ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hball_S : Ioo (x - r) (x + r) ⊆ S := (hioo_ball.trans hball).trans hUS
    have hsub_icc : Ioo (x - r) (x + r) ⊆ Icc a b := hball_S.trans hS_sub
    have hsub_ioo : Ioo (x - r) (x + r) ⊆ Ioo a b := fun z hz ↦
      ⟨lt_of_le_of_ne (hsub_icc hz).1 fun heq ↦ by
          have hz' : x - r < a := heq ▸ hz.1
          linarith [(hsub_icc (show (x - r + a) / 2 ∈ Ioo (x - r) (x + r) from
            ⟨by linarith, by linarith [hz.2]⟩)).1],
        lt_of_le_of_ne (hsub_icc hz).2 fun heq ↦ by
          have hz' : b < x + r := heq ▸ hz.2
          linarith [(hsub_icc (show (b + (x + r)) / 2 ∈ Ioo (x - r) (x + r) from
            ⟨by linarith [hz.1], by linarith⟩)).2]⟩
    refine ⟨hsub_ioo ⟨by linarith, by linarith⟩, r, hr, hsub_ioo, ?_⟩
    have hnot_int := ae_notMem_interiorPts rep.part (Ioo (x - r) (x + r))
    have hae_all : ∀ᵐ y ∂volume.restrict (Ioo (x - r) (x + r)), ∀ i : Fin rep.part.m,
        y ∈ rep.part.subinterval i → (u : ℝ → EReal) y = (rep.w y : EReal) + rep.α i := by
      rw [ae_all_iff]; intro i
      have hi := (ae_restrict_iff' measurableSet_Ioo).mp (rep.ae_eq i)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hi] with y hy _ hyi; exact hy hyi
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_int, hae_all]
      with y hy_ball hy_nint hy_eq
    have hy_un : y ∈ ⋃ i : Fin rep.part.m, rep.part.subinterval i := by
      rw [← rep.part.sdiff_interiorPts_eq_iUnion]; exact ⟨hsub_ioo hy_ball, hy_nint⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy_un
    obtain ⟨_, ⟨j, rfl⟩, _, ⟨hαj, rfl⟩, hyj⟩ := hball_S hy_ball
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · linarith [hyi.2, hyj.1, rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · rfl
      · linarith [hyj.2, hyi.1, rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
    subst hij
    rw [hy_eq i hyi, hαj, add_zero]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Every subinterval `(x_{i-1}, x_i)` with `α_i = 0` lies inside `finiteLocus a b u`, while
every subinterval with `α_i ≠ 0` is disjoint from `finiteLocus a b u`. -/
theorem BVInftyRep.subinterval_finiteLocus_dichotomy (rep : BVInftyRep a b u) (i : Fin rep.part.m) :
    (rep.α i = 0 → rep.part.subinterval i ⊆ finiteLocus a b u) ∧
      (rep.α i ≠ 0 → Disjoint (rep.part.subinterval i) (finiteLocus a b u)) := by
  rw [rep.finiteLocus_eq]
  refine ⟨fun h0 ↦ isOpen_Ioo.subset_interior_iff.mpr (fun x hx ↦
      mem_iUnion₂.mpr ⟨i, h0, Ioo_subset_Icc_self hx⟩),
    fun hne ↦ Set.disjoint_iff.mpr fun x ⟨hxi, hxf⟩ ↦ hne ?_⟩
  obtain ⟨_, ⟨j, rfl⟩, _, ⟨hαj, rfl⟩, hxj⟩ := interior_subset hxf
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hxi.2, hxj.1, rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · rfl
    · linarith [hxj.2, hxi.1, rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
  exact hij ▸ hαj

/-- Agreement `finitePartFun a b u =ᵐ rep.w` on `finiteLocus a b u`. -/
theorem BVInftyRep.finitePartFun_ae_eq_on_finiteLocus (rep : BVInftyRep a b u) :
    finitePartFun a b u =ᵐ[volume.restrict (finiteLocus a b u)] rep.w := by
  classical
  have hnot_int := ae_notMem_interiorPts rep.part (finiteLocus a b u)
  have hae_all : ∀ᵐ y ∂volume.restrict (finiteLocus a b u), ∀ i : Fin rep.part.m,
      y ∈ rep.part.subinterval i → (u : ℝ → EReal) y = (rep.w y : EReal) + rep.α i := by
    rw [ae_all_iff]; intro i
    have hi := (ae_restrict_iff' measurableSet_Ioo).mp (rep.ae_eq i)
    rw [ae_restrict_iff' isOpen_finiteLocus.measurableSet]
    filter_upwards [hi] with y hy _ hyi; exact hy hyi
  filter_upwards [ae_restrict_mem isOpen_finiteLocus.measurableSet, hnot_int, hae_all]
    with y hyF hy_nint hy_eq
  have hy_un : y ∈ ⋃ i : Fin rep.part.m, rep.part.subinterval i := by
    rw [← rep.part.sdiff_interiorPts_eq_iUnion]; exact ⟨finiteLocus_subset_Ioo hyF, hy_nint⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy_un
  have hα0 : rep.α i = 0 := by
    by_contra hne
    exact Set.disjoint_iff.mp ((rep.subinterval_finiteLocus_dichotomy i).2 hne) ⟨hyi, hyF⟩
  rw [finitePartFun, ite_eq_left hyF, hy_eq i hyi, hα0, add_zero, EReal.toReal_coe]

private lemma boundedVariationOn_indicator_Ici (t : ℝ) :
    BoundedVariationOn ((Ici t).indicator fun _ : ℝ ↦ (1 : ℝ)) univ := by
  let f : ℝ → ℝ := (Ici t).indicator fun _ ↦ 1
  have hmono : Monotone f := fun x y hxy ↦ by
    dsimp only [f]
    by_cases hx : t ≤ x
    · rw [indicator_of_mem hx, indicator_of_mem (hx.trans hxy)]
    · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
  change BoundedVariationOn f univ
  rw [BoundedVariationOn, eVariationOn]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := 1)))
  rintro ⟨n, u_pts, hu_mono, _⟩
  have hterm (i : ℕ) : edist (f (u_pts (i + 1))) (f (u_pts i)) =
      ENNReal.ofReal (f (u_pts (i + 1)) - f (u_pts i)) := by
    rw [edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hmono (hu_mono (Nat.le_succ i))))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hmono (hu_mono (Nat.le_succ i))),
    Finset.sum_range_sub (fun j ↦ f (u_pts j)) n]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle1 : f (u_pts n) ≤ 1 := by
    dsimp only [f]
    by_cases h : t ≤ u_pts n
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact zero_le_one
  have hge0 : 0 ≤ f (u_pts 0) := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  linarith

/-- For every `u ∈ BV_{∞,𝒫}(a, b)`, `finitePartFun a b u` belongs to `BV(a, b)` (Remark 2.4). -/
theorem BVInftyRep.memBV_finitePartFun (rep : BVInftyRep a b u) :
    MemBV volume (iooOpens a b) (finitePartFun a b u) := by
  classical
  rcases le_or_gt b a with hba | hab
  · exact (memBV_congr_ae (by simp [Ioo_eq_empty_of_le hba, Filter.EventuallyEq])).mp MemBV.zero
  · obtain ⟨wR, hwR_bv, -, -, -, -, hwR_ae, -, -⟩ :=
      exists_rightContinuous_univ_bv_rep_Ioo hab rep.memBV_w
    let S₀ : Finset (Fin rep.part.m) := Finset.univ.filter fun i ↦ rep.α i = 0
    let stepFun : Fin rep.part.m → ℝ → ℝ := fun i ↦
      (Ici (rep.part.pts i.castSucc)).indicator (fun _ ↦ (1 : ℝ)) -
        (Ici (rep.part.pts i.succ)).indicator (fun _ ↦ (1 : ℝ))
    have hstep_bv (i : Fin rep.part.m) : BoundedVariationOn (stepFun i) univ :=
      (boundedVariationOn_indicator_Ici _).sub (boundedVariationOn_indicator_Ici _)
    have h0_bv : BoundedVariationOn (0 : ℝ → ℝ) univ := by
      rw [BoundedVariationOn]
      refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) ENNReal.zero_lt_top)
      rintro ⟨n, _, _, _⟩; simp
    have hsum_bv : ∀ F : Finset (Fin rep.part.m),
        BoundedVariationOn (∑ i ∈ F, stepFun i) univ :=
      Finset.induction (by simpa only [Finset.sum_empty] using h0_bv) fun i G hiG ih ↦ by
        rw [Finset.sum_insert hiG]; exact (hstep_bv i).add ih
    let v : ℝ → ℝ := wR * ∑ i ∈ S₀, stepFun i
    have hv_bv : BoundedVariationOn v univ := hwR_bv.mul (hsum_bv S₀)
    have hv_memBV : MemBV volume (iooOpens a b) v :=
      memBV_iff.mpr ⟨((hv_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
        isCompact_Icc).mono_set Ioo_subset_Icc_self, hv_bv.totalVariationOn_lt_top (iooOpens a b)⟩
    refine (memBV_congr_ae ?_).mp hv_memBV
    have hnot_int := ae_notMem_interiorPts rep.part (Ioo a b)
    have hF_ae : (fun x ↦ finitePartFun a b u x) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ if x ∈ finiteLocus a b u then wR x else 0 := by
      have h1 := rep.finitePartFun_ae_eq_on_finiteLocus.trans
        (ae_restrict_of_ae_restrict_of_subset finiteLocus_subset_Ioo hwR_ae.symm)
      rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_finiteLocus.measurableSet] at h1
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h1] with x hx _
      by_cases hxF : x ∈ finiteLocus a b u
      · rw [ite_eq_left hxF]; exact hx hxF
      · rw [finitePartFun, ite_eq_right hxF, ite_eq_right hxF]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_int, hF_ae] with x hxioo hxnint hxF_eq
    dsimp only [v, Pi.mul_apply]; rw [Finset.sum_apply, hxF_eq]
    have hx_un : x ∈ ⋃ i : Fin rep.part.m, rep.part.subinterval i := by
      rw [← rep.part.sdiff_interiorPts_eq_iUnion]; exact ⟨hxioo, hxnint⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_un
    have hstep_val (j : Fin rep.part.m) : stepFun j x = if j = i then 1 else 0 := by
      dsimp only [stepFun, Pi.sub_apply]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, indicator_of_mem hxi.1.le, indicator_of_notMem (not_le.mpr hxi.2)]
        simp
      · rw [ite_eq_right hji]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · have hle : rep.part.pts j.succ ≤ rep.part.pts i.castSucc :=
            rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          rw [indicator_of_mem ((rep.part.subinterval_props j).1.le.trans (hle.trans hxi.1.le)),
            indicator_of_mem (hle.trans hxi.1.le), sub_self]
        · exact (hji rfl).elim
        · have hle : rep.part.pts i.succ ≤ rep.part.pts j.castSucc :=
            rep.part.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          rw [indicator_of_notMem (not_le.mpr (hxi.2.trans_le hle)),
            indicator_of_notMem (not_le.mpr
              (hxi.2.trans_le (hle.trans (rep.part.subinterval_props j).1.le))), sub_self]
    simp_rw [hstep_val]
    by_cases hα0 : rep.α i = 0
    · have hiS : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩
      rw [Finset.sum_ite_eq' S₀ i (fun _ ↦ (1 : ℝ)), ite_eq_left hiS, mul_one,
        ite_eq_left ((rep.subinterval_finiteLocus_dichotomy i).1 hα0 hxi)]
    · have hiS : i ∉ S₀ := fun hm ↦ hα0 (Finset.mem_filter.mp hm).2
      rw [Finset.sum_ite_eq' S₀ i (fun _ ↦ (1 : ℝ)), ite_eq_right hiS, mul_zero,
        ite_eq_right fun hxf ↦ Set.disjoint_iff.mp
          ((rep.subinterval_finiteLocus_dichotomy i).2 hα0) ⟨hxi, hxf⟩]

/-- Uniqueness of `HasExtApproxRightLim` on `[a, b)`. -/
theorem HasExtApproxRightLim.unique {x : ℝ} (hx : x ∈ Ico a b) {L₁ L₂ : EReal}
    (h₁ : HasExtApproxRightLim a b u x L₁) (h₂ : HasExtApproxRightLim a b u x L₂) : L₁ = L₂ := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
  have hsum := (h₁ U₁ (hU₁.mem_nhds hx₁)).add (h₂ U₂ (hU₂.mem_nhds hx₂))
  rw [add_zero] at hsum
  have hev : ∀ᶠ ρ in 𝓝[>] 0,
      volume.real {y ∈ Ioo x (x + ρ) ∩ Ioo a b | (u : ℝ → EReal) y ∉ U₁} / ρ +
        volume.real {y ∈ Ioo x (x + ρ) ∩ Ioo a b | (u : ℝ → EReal) y ∉ U₂} / ρ < 1 :=
    hsum.eventually (gt_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ ρ in 𝓝[>] 0, 0 < ρ ∧ ρ < b - x :=
    eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (sub_pos.mpr hx.2)).mono fun _ h1 h2 ↦ ⟨h2, h1⟩)
  obtain ⟨ρ, hlt1, hρ0, hρb⟩ := (hev.and hsmall).exists
  have hinter : Ioo x (x + ρ) ∩ Ioo a b = Ioo x (x + ρ) :=
    inter_eq_left.mpr fun y hy ↦ ⟨hx.1.trans_lt hy.1, hy.2.trans_le (by linarith)⟩
  rw [hinter] at hlt1
  let A₁ : Set ℝ := {y ∈ Ioo x (x + ρ) | (u : ℝ → EReal) y ∉ U₁}
  let A₂ : Set ℝ := {y ∈ Ioo x (x + ρ) | (u : ℝ → EReal) y ∉ U₂}
  have hcov : Ioo x (x + ρ) ⊆ A₁ ∪ A₂ := fun y hy ↦ by
    by_cases hm : (u : ℝ → EReal) y ∈ U₁
    · exact Or.inr ⟨hy, fun hm2 ↦ Set.disjoint_iff.mp hdisj ⟨hm, hm2⟩⟩
    · exact Or.inl ⟨hy, hm⟩
  have hfinIoo : volume (Ioo x (x + ρ)) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hfin1 : volume A₁ ≠ ⊤ := ((measure_mono fun _ (hy : _ ∈ A₁) ↦ hy.1).trans_lt hfinIoo).ne
  have hfin2 : volume A₂ ≠ ⊤ := ((measure_mono fun _ (hy : _ ∈ A₂) ↦ hy.1).trans_lt hfinIoo).ne
  have hvol : ρ ≤ volume.real A₁ + volume.real A₂ := by
    have h0 : volume.real (Ioo x (x + ρ)) ≤ volume.real (A₁ ∪ A₂) :=
      measureReal_mono hcov
        (lt_of_le_of_lt (measure_union_le A₁ A₂)
          (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfin2.lt_top⟩)).ne
    rw [Real.volume_real_Ioo, add_sub_cancel_left, max_eq_left hρ0.le] at h0
    exact h0.trans (measureReal_union_le A₁ A₂)
  have hge1 : 1 ≤ volume.real A₁ / ρ + volume.real A₂ / ρ := by
    rw [← add_div, one_le_div hρ0]; exact hvol
  linarith

/-- Evaluation `extRightLim a b u x = L` when `HasExtApproxRightLim a b u x L` holds on `[a, b)`. -/
theorem HasExtApproxRightLim.extRightLim_eq {x : ℝ} (hx : x ∈ Ico a b) {L : EReal}
    (h : HasExtApproxRightLim a b u x L) : extRightLim a b u x = L := by
  classical
  have hex : ∃ L', HasExtApproxRightLim a b u x L' := ⟨L, h⟩
  rw [extRightLim, dite_eq_left hex]; exact hex.choose_spec.unique hx h

/-- Uniqueness of `HasExtApproxLeftLim` on `(a, b]`. -/
theorem HasExtApproxLeftLim.unique {x : ℝ} (hx : x ∈ Ioc a b) {L₁ L₂ : EReal}
    (h₁ : HasExtApproxLeftLim a b u x L₁) (h₂ : HasExtApproxLeftLim a b u x L₂) : L₁ = L₂ := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
  have hsum := (h₁ U₁ (hU₁.mem_nhds hx₁)).add (h₂ U₂ (hU₂.mem_nhds hx₂))
  rw [add_zero] at hsum
  have hev : ∀ᶠ ρ in 𝓝[>] 0,
      volume.real {y ∈ Ioo (x - ρ) x ∩ Ioo a b | (u : ℝ → EReal) y ∉ U₁} / ρ +
        volume.real {y ∈ Ioo (x - ρ) x ∩ Ioo a b | (u : ℝ → EReal) y ∉ U₂} / ρ < 1 :=
    hsum.eventually (gt_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ ρ in 𝓝[>] 0, 0 < ρ ∧ ρ < x - a :=
    eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (sub_pos.mpr hx.1)).mono fun _ h1 h2 ↦ ⟨h2, h1⟩)
  obtain ⟨ρ, hlt1, hρ0, hρa⟩ := (hev.and hsmall).exists
  have hinter : Ioo (x - ρ) x ∩ Ioo a b = Ioo (x - ρ) x :=
    inter_eq_left.mpr fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans_le hx.2⟩
  rw [hinter] at hlt1
  let A₁ : Set ℝ := {y ∈ Ioo (x - ρ) x | (u : ℝ → EReal) y ∉ U₁}
  let A₂ : Set ℝ := {y ∈ Ioo (x - ρ) x | (u : ℝ → EReal) y ∉ U₂}
  have hcov : Ioo (x - ρ) x ⊆ A₁ ∪ A₂ := fun y hy ↦ by
    by_cases hm : (u : ℝ → EReal) y ∈ U₁
    · exact Or.inr ⟨hy, fun hm2 ↦ Set.disjoint_iff.mp hdisj ⟨hm, hm2⟩⟩
    · exact Or.inl ⟨hy, hm⟩
  have hfinIoo : volume (Ioo (x - ρ) x) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hfin1 : volume A₁ ≠ ⊤ := ((measure_mono fun _ (hy : _ ∈ A₁) ↦ hy.1).trans_lt hfinIoo).ne
  have hfin2 : volume A₂ ≠ ⊤ := ((measure_mono fun _ (hy : _ ∈ A₂) ↦ hy.1).trans_lt hfinIoo).ne
  have hvol : ρ ≤ volume.real A₁ + volume.real A₂ := by
    have h0 : volume.real (Ioo (x - ρ) x) ≤ volume.real (A₁ ∪ A₂) :=
      measureReal_mono hcov
        (lt_of_le_of_lt (measure_union_le A₁ A₂)
          (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfin2.lt_top⟩)).ne
    rw [Real.volume_real_Ioo, sub_sub_cancel, max_eq_left hρ0.le] at h0
    exact h0.trans (measureReal_union_le A₁ A₂)
  have hge1 : 1 ≤ volume.real A₁ / ρ + volume.real A₂ / ρ := by
    rw [← add_div, one_le_div hρ0]; exact hvol
  linarith

/-- Evaluation `extLeftLim a b u x = L` when `HasExtApproxLeftLim a b u x L` holds on `(a, b]`. -/
theorem HasExtApproxLeftLim.extLeftLim_eq {x : ℝ} (hx : x ∈ Ioc a b) {L : EReal}
    (h : HasExtApproxLeftLim a b u x L) : extLeftLim a b u x = L := by
  classical
  have hex : ∃ L', HasExtApproxLeftLim a b u x L' := ⟨L, h⟩
  rw [extLeftLim, dite_eq_left hex]; exact hex.choose_spec.unique hx h

end BVInftyAPI

end Papers.arxiv_2106_06470
