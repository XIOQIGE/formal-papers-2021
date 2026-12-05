module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concave Duality for Increasing Functions on `[0, ∞)`

Formalization of Section 3 of Ghilli, Lorenz, and
Resmerita, *Nonconvex flexible sparsity regularization: theory and monotone numerical schemes*
(`arXiv:2111.06281`).

## Main declarations

- **Class `CI` and affine majorants**:
  `Papers.arxiv_2111_06281.IsConcaveIncreasing`,
  `Papers.arxiv_2111_06281.isConcaveIncreasing_iff`,
  `Papers.arxiv_2111_06281.isConcaveIncreasing_coe_iff`,
  `Papers.arxiv_2111_06281.majSet`,
  `Papers.arxiv_2111_06281.isConcaveIncreasing_iInf_maj`,
  `Papers.arxiv_2111_06281.iInf_majSet_eq`.
- **Concave conjugate and biconjugate**:
  `Papers.arxiv_2111_06281.concaveConj`,
  `Papers.arxiv_2111_06281.concaveConj_eq_fenchelConjugate`,
  `Papers.arxiv_2111_06281.isConcaveIncreasing_concaveConj`,
  `Papers.arxiv_2111_06281.upperSemicontinuousOn_concaveConj`,
  `Papers.arxiv_2111_06281.concaveConj_concaveConj_eq`.
- **Superdifferential and Fenchel duality**:
  `Papers.arxiv_2111_06281.superdiff`,
  `Papers.arxiv_2111_06281.superdiffReal`,
  `Papers.arxiv_2111_06281.superdiffReal_eq_superdiff_coe`,
  `Papers.arxiv_2111_06281.mem_superdiff_iff_neg_mem_subdifferential`,
  `Papers.arxiv_2111_06281.mem_superdiffReal_of_hasDerivAt`,
  `Papers.arxiv_2111_06281.fenchel_ineq`,
  `Papers.arxiv_2111_06281.fenchel_eq_iff_mem_superdiff`,
  `Papers.arxiv_2111_06281.mem_superdiff_concaveConj_iff`,
  `Papers.arxiv_2111_06281.fenchel_ineq_real`,
  `Papers.arxiv_2111_06281.fenchel_eq_iff_mem_superdiffReal`.
- **Power penalty example and counterexamples**:
  `Papers.arxiv_2111_06281.concaveConj_rpow_attained`,
  `Papers.arxiv_2111_06281.concaveConj_rpow_pos`,
  `Papers.arxiv_2111_06281.concaveConj_rpow_zero`,
  `Papers.arxiv_2111_06281.concaveConj_sqrt_pos`,
  `Papers.arxiv_2111_06281.sqrt_eq_iInf_Ioi`,
  `Papers.arxiv_2111_06281.stepIndicatorZero`,
  `Papers.arxiv_2111_06281.constBot_concaveConj_eq_top`.

## Formalization Notes

1. **Empty index set in affine-majorant infimum**: taking the infimum of `s * t + l` over an
   empty subset `M ⊆ [0, ∞) × [-∞, ∞)` yields `⊤` (`+∞`), violating membership in `CI`; `M`
   must be nonempty.
2. **Upper semicontinuity required for representation**: `stepIndicatorZero` (`0` at `0`, `1` on
   `(0, ∞)`) belongs to `CI`, yet its majorant infimum and double concave conjugate both equal
   `1 ≠ 0` at `s = 0`. Adding `UpperSemicontinuousOn ψ (Ici 0)` restores equality.
3. **Properness required for `ψ^⊕ ∈ CI` and `t > 0` in `√s`**: when `ψ ≡ ⊥`, `ψ^⊕ ≡ ⊤ ∉ CI`;
   requiring `∃ s₀ ≥ 0, ψ s₀ ≠ ⊥` ensures `ψ^⊕ ∈ CI`. For `ψ(s) = √s`, `ψ^⊕(0) = ⊥`, so `t = 0`
   contributes `⊤` and the dual representation of `√s` is an infimum over `t > 0`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2111_06281

/-! ### Extended-real helper lemmas -/

private lemma neg_iSup_eq_iInf_neg {ι : Sort*} (g : ι → EReal) :
    -(⨆ i, g i) = ⨅ i, -g i := by
  refine le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.2 (le_iSup g i)) ?_
  rw [EReal.le_neg]
  exact iSup_le fun i ↦ EReal.le_neg.1 (iInf_le (fun j ↦ -g j) i)

private lemma le_coe_sub_comm {r : ℝ} {a b : EReal} :
    a ≤ (r : EReal) - b ↔ b ≤ (r : EReal) - a := by
  induction a <;> induction b <;> try (simp [← EReal.coe_sub]; done)
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

private lemma biInf_maj_le {M : Set (ℝ × EReal)} {p : ℝ × EReal} (hp : p ∈ M) (s : ℝ) :
    (⨅ q ∈ M, (((s * q.1 : ℝ) : EReal) + q.2)) ≤ ((s * p.1 : ℝ) : EReal) + p.2 :=
  iInf_le_of_le p (iInf_le_of_le hp le_rfl)

private lemma convex_epigraph_toConvexEReal_iff (ψ : ℝ → EReal) :
    Convex ℝ {p : ℝ × ℝ | (if 0 ≤ p.1 then -ψ p.1 else ⊤) ≤ (p.2 : EReal)} ↔
      Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ p.1} := by
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod (-LinearMap.snd ℝ ℝ ℝ)
  have hTT : ∀ p : ℝ × ℝ, T (T p) = p := fun ⟨x, y⟩ ↦ by simp [T]
  have hpre : {p : ℝ × ℝ | (if 0 ≤ p.1 then -ψ p.1 else ⊤) ≤ (p.2 : EReal)} =
      T ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ p.1} := by
    ext ⟨x, y⟩
    have hx1 : (T (x, y)).1 = x := rfl
    have hx2 : (T (x, y)).2 = -y := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hx1, hx2, EReal.coe_neg]
    by_cases hx : 0 ≤ x
    · simp [hx, EReal.neg_le]
    · simp [hx]
  have himg : T '' {p : ℝ × ℝ | (if 0 ≤ p.1 then -ψ p.1 else ⊤) ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ p.1} := by
    rw [hpre]; exact Set.image_preimage_eq _ fun p ↦ ⟨T p, hTT p⟩
  exact ⟨fun h ↦ himg ▸ h.linear_image T, fun h ↦ hpre ▸ h.linear_preimage T⟩

private lemma lowerSemicontinuous_toConvexEReal_iff (ψ : ℝ → EReal) :
    LowerSemicontinuous (fun s ↦ if 0 ≤ s then -ψ s else ⊤) ↔
      UpperSemicontinuousOn ψ (Ici 0) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage, upperSemicontinuousOn_iff_preimage_Ici]
  constructor
  · intro h b
    refine ⟨{s : ℝ | (if 0 ≤ s then -ψ s else ⊤) ≤ -b}, h (-b), ?_⟩
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hs, hsb⟩ <;> exact ⟨hs, by simpa [hs] using EReal.neg_le_neg_iff.2 hsb⟩
  · intro h y
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    obtain ⟨v, hv_closed, hv_eq⟩ := h (-y)
    have hpre : (fun s ↦ if 0 ≤ s then -ψ s else ⊤) ⁻¹' Set.Iic y = Ici 0 ∩ v := by
      rw [← hv_eq]
      ext s
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ici]
      by_cases hs : 0 ≤ s
      · simp only [hs, ite_true, true_and, EReal.neg_le]
      · simp [hs, hy]
    rw [hpre]
    exact isClosed_Ici.inter hv_closed

/-! ### Class `CI` and affine majorants -/

/-- The class `CI` of extended-real functions `ψ : [0, ∞) → [-∞, ∞)` that are concave and
nondecreasing on `[0, ∞)`. -/
structure IsConcaveIncreasing (ψ : ℝ → EReal) : Prop where
  /-- `ψ` never takes the value `+∞` (`⊤`) on `[0, ∞)`. -/
  ne_top : ∀ s ≥ 0, ψ s ≠ ⊤
  /-- `ψ` is nondecreasing on `[0, ∞)`. -/
  monotoneOn : MonotoneOn ψ (Ici 0)
  /-- The real hypograph of `ψ` on `[0, ∞)` is convex. -/
  convex_hypograph : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ p.1}

/-- Unfolding equivalence for `IsConcaveIncreasing`. -/
theorem isConcaveIncreasing_iff (ψ : ℝ → EReal) :
    IsConcaveIncreasing ψ ↔
      (∀ s ≥ 0, ψ s ≠ ⊤) ∧ MonotoneOn ψ (Ici 0) ∧
        Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ p.1} :=
  ⟨fun h ↦ ⟨h.ne_top, h.monotoneOn, h.convex_hypograph⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Two functions agreeing on `[0, ∞)` satisfy `IsConcaveIncreasing` simultaneously. -/
theorem isConcaveIncreasing_congr {ψ₁ ψ₂ : ℝ → EReal} (h : ∀ s ≥ 0, ψ₁ s = ψ₂ s) :
    IsConcaveIncreasing ψ₁ ↔ IsConcaveIncreasing ψ₂ := by
  have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ₁ p.1} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ ψ₂ p.1} := by
    ext ⟨s, r⟩; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hs, hr⟩ <;> exact ⟨hs, by simpa [h s hs] using hr⟩
  have hmono : MonotoneOn ψ₁ (Ici 0) ↔ MonotoneOn ψ₂ (Ici 0) :=
    ⟨fun hm s hs t ht hst ↦ by simpa [h s hs, h t ht] using hm hs ht hst,
      fun hm s hs t ht hst ↦ by simpa [h s hs, h t ht] using hm hs ht hst⟩
  have htop : (∀ s ≥ 0, ψ₁ s ≠ ⊤) ↔ (∀ s ≥ 0, ψ₂ s ≠ ⊤) :=
    ⟨fun ht s hs ↦ by simpa [h s hs] using ht s hs,
      fun ht s hs ↦ by simpa [h s hs] using ht s hs⟩
  simp only [isConcaveIncreasing_iff, heq, hmono, htop]

/-- Pointwise extended-real Jensen inequality for functions in `CI`. -/
theorem IsConcaveIncreasing.le_convex_combo {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    {s₁ s₂ a b : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * ψ s₁ + (b : EReal) * ψ s₂ ≤ ψ (a * s₁ + b * s₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_ne (ψ s₁) ⊥ with h₁ | h₁
  · rw [h₁, EReal.coe_mul_bot_of_pos ha', EReal.bot_add]; exact bot_le
  rcases eq_or_ne (ψ s₂) ⊥ with h₂ | h₂
  · rw [h₂, EReal.coe_mul_bot_of_pos hb', EReal.add_bot]; exact bot_le
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, ψ s₁ = r₁ :=
    ⟨(ψ s₁).toReal, (EReal.coe_toReal (hψ.ne_top s₁ hs₁) h₁).symm⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ, ψ s₂ = r₂ :=
    ⟨(ψ s₂).toReal, (EReal.coe_toReal (hψ.ne_top s₂ hs₂) h₂).symm⟩
  have hmem := hψ.convex_hypograph (x := (s₁, r₁)) (y := (s₂, r₂))
    ⟨hs₁, hr₁.symm.le⟩ ⟨hs₂, hr₂.symm.le⟩ ha hb hab
  simpa [hr₁, hr₂, smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add] using hmem.2

/-- Pointwise real-representative concavity inequality for functions in `CI`. -/
theorem IsConcaveIncreasing.coe_combo_le {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    {s₁ s₂ r₁ r₂ a b : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hr₁ : (r₁ : EReal) ≤ ψ s₁) (hr₂ : (r₂ : EReal) ≤ ψ s₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * r₁ + b * r₂ : ℝ) : EReal) ≤ ψ (a * s₁ + b * s₂) := by
  have h := hψ.convex_hypograph (x := (s₁, r₁)) (y := (s₂, r₂)) ⟨hs₁, hr₁⟩ ⟨hs₂, hr₂⟩ ha hb hab
  simpa [smul_eq_mul] using h.2

/-- A finite-valued function `ψ : ℝ → ℝ` coerced into `EReal` belongs to `CI` if and only if
it is concave and nondecreasing on `[0, ∞)`. -/
@[simp]
theorem isConcaveIncreasing_coe_iff (ψ : ℝ → ℝ) :
    IsConcaveIncreasing (fun s ↦ (ψ s : EReal)) ↔
      ConcaveOn ℝ (Ici 0) ψ ∧ MonotoneOn ψ (Ici 0) := by
  rw [isConcaveIncreasing_iff]
  have hmono : MonotoneOn (fun s ↦ (ψ s : EReal)) (Ici 0) ↔ MonotoneOn ψ (Ici 0) :=
    ⟨fun hm s hs t ht hst ↦ EReal.coe_le_coe_iff.1 (hm hs ht hst),
      fun hm s hs t ht hst ↦ EReal.coe_le_coe_iff.2 (hm hs ht hst)⟩
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ (ψ p.1 : EReal)} ↔
      ConcaveOn ℝ (Ici 0) ψ := by
    constructor
    · intro hc
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hmem := hc (x := (x, ψ x)) (y := (y, ψ y)) ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩ ha hb hab
      exact EReal.coe_le_coe_iff.1 (by simpa [smul_eq_mul] using hmem.2)
    · intro hc p₁ hp₁ p₂ hp₂ a b ha hb hab
      refine ⟨by simpa [smul_eq_mul] using convex_Ici (0 : ℝ) hp₁.1 hp₂.1 ha hb hab, ?_⟩
      have h1 : p₁.2 ≤ ψ p₁.1 := EReal.coe_le_coe_iff.1 hp₁.2
      have h2 : p₂.2 ≤ ψ p₂.1 := EReal.coe_le_coe_iff.1 hp₂.2
      have h3 : a * p₁.2 + b * p₂.2 ≤ a * ψ p₁.1 + b * ψ p₂.1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      have h4 := hc.2 hp₁.1 hp₂.1 ha hb hab
      simp only [smul_eq_mul] at h4 ⊢
      exact EReal.coe_le_coe_iff.2 (h3.trans h4)
  rw [hmono, hconv]
  exact ⟨fun ⟨_, hm, hc⟩ ↦ ⟨hc, hm⟩, fun ⟨hc, hm⟩ ↦ ⟨fun _ _ ↦ EReal.coe_ne_top _, hm, hc⟩⟩

/-- A real concave function on `[0, ∞)` right-continuous at `0` is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_of_concaveOn {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (h0 : ContinuousWithinAt ψ (Ici 0) 0) : ContinuousOn ψ (Ici 0) := by
  have hcont_int : ContinuousOn ψ (Ioi 0) := by
    have hneg := hconc.neg.continuousOn_interior
    rw [interior_Ici] at hneg
    simpa using hneg.neg
  intro s hs
  rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hs_pos
  · exact h0
  · exact (hcont_int.continuousAt (isOpen_Ioi.mem_nhds hs_pos)).continuousWithinAt

/-- A real concave function on `[0, ∞)` right-continuous at `0` is upper semicontinuous in
`EReal` on `[0, ∞)`. -/
theorem upperSemicontinuousOn_coe_of_concaveOn {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (h0 : ContinuousWithinAt ψ (Ici 0) 0) :
    UpperSemicontinuousOn (fun s ↦ (ψ s : EReal)) (Ici 0) :=
  (continuous_coe_real_ereal.comp_continuousOn
    (continuousOn_Ici_of_concaveOn hconc h0)).upperSemicontinuousOn

/-- The set `maj(ψ)` of slope-intercept pairs `(t, l) ∈ [0, ∞) × [-∞, ∞)` parameterizing affine
functions `s ↦ s * t + l` that majorize `ψ` on `[0, ∞)`. -/
def majSet (ψ : ℝ → EReal) : Set (ℝ × EReal) :=
  {p | 0 ≤ p.1 ∧ p.2 ≠ ⊤ ∧ ∀ s ≥ 0, ψ s ≤ ((s * p.1 : ℝ) : EReal) + p.2}

/-- Membership characterization for `majSet`. -/
@[simp]
theorem mem_majSet_iff {ψ : ℝ → EReal} {p : ℝ × EReal} :
    p ∈ majSet ψ ↔ 0 ≤ p.1 ∧ p.2 ≠ ⊤ ∧ ∀ s ≥ 0, ψ s ≤ ((s * p.1 : ℝ) : EReal) + p.2 :=
  Iff.rfl

/-- For any nonempty set `M ⊆ [0, ∞) × [-∞, ∞)`, the lower envelope
`s ↦ ⨅ p ∈ M, (s * p.1 + p.2)` belongs to `CI`. -/
theorem isConcaveIncreasing_iInf_maj {M : Set (ℝ × EReal)} (hM_ne : M.Nonempty)
    (hM : ∀ p ∈ M, 0 ≤ p.1 ∧ p.2 ≠ ⊤) :
    IsConcaveIncreasing (fun s ↦ ⨅ p ∈ M, (((s * p.1 : ℝ) : EReal) + p.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s _
    obtain ⟨p₀, hp₀⟩ := hM_ne
    refine ne_top_of_le_ne_top ?_ (biInf_maj_le hp₀ s)
    exact EReal.add_ne_top (EReal.coe_ne_top _) (hM p₀ hp₀).2
  · intro s₁ _ s₂ _ hle
    refine le_iInf₂ fun p hp ↦ (biInf_maj_le hp s₁).trans ?_
    exact add_le_add (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right hle (hM p hp).1)) le_rfl
  · have heq :
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ (q.2 : EReal) ≤ ⨅ p ∈ M, (((q.1 * p.1 : ℝ) : EReal) + p.2)} =
        {q : ℝ × ℝ | 0 ≤ q.1} ∩
          ⋂ p ∈ M, {q : ℝ × ℝ | (q.2 : EReal) ≤ ((q.1 * p.1 : ℝ) : EReal) + p.2} := by
      ext ⟨s, r⟩; simp [le_iInf_iff]
    rw [heq]
    refine (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      (convex_iInter₂ fun p hp ↦ ?_)
    have hptop : p.2 ≠ ⊤ := (hM p hp).2
    induction hp2 : p.2 with
    | bot =>
      simp only [EReal.add_bot, le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
      exact convex_empty
    | coe l =>
      have hsub : {q : ℝ × ℝ | (q.2 : EReal) ≤ ((q.1 * p.1 : ℝ) : EReal) + (l : EReal)} =
          {q : ℝ × ℝ | q.2 - p.1 * q.1 ≤ l} := by
        ext ⟨s, r⟩; simp only [Set.mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
      rw [hsub]
      exact convex_halfSpace_le ((LinearMap.snd ℝ ℝ ℝ - p.1 • LinearMap.fst ℝ ℝ ℝ).isLinear) l
    | top => exact absurd hp2 hptop

/-- Every lower envelope `s ↦ ⨅ p ∈ M, (s * p.1 + p.2)` with `p.2 ≠ ⊤` is upper
semicontinuous on `ℝ`. -/
theorem upperSemicontinuous_iInf_maj {M : Set (ℝ × EReal)} (hM : ∀ p ∈ M, p.2 ≠ ⊤) :
    UpperSemicontinuous (fun s ↦ ⨅ p ∈ M, (((s * p.1 : ℝ) : EReal) + p.2)) := by
  refine upperSemicontinuous_iInf fun p ↦ upperSemicontinuous_iInf fun hp ↦ ?_
  have hptop : p.2 ≠ ⊤ := hM p hp
  induction hp2 : p.2 with
  | bot => simp only [EReal.add_bot]; exact upperSemicontinuous_const
  | coe l =>
    simp only [← EReal.coe_add]
    exact (continuous_coe_real_ereal.comp
      ((continuous_id.mul continuous_const).add continuous_const)).upperSemicontinuous
  | top => exact absurd hp2 hptop

/-! ### Concave conjugate and Fenchel–Moreau biconjugate -/

/-- The concave conjugate `ψ^⊕(t) = ⨅ s ≥ 0, (s * t - ψ(s))` of `ψ : ℝ → EReal`. -/
def concaveConj (ψ : ℝ → EReal) (t : ℝ) : EReal :=
  ⨅ s ∈ Ici (0 : ℝ), (((s * t : ℝ) : EReal) - ψ s)

/-- Unfolding formula for `concaveConj`. -/
theorem concaveConj_def (ψ : ℝ → EReal) (t : ℝ) :
    concaveConj ψ t = ⨅ s ∈ Ici (0 : ℝ), (((s * t : ℝ) : EReal) - ψ s) := rfl

/-- Every `s ≥ 0` bounds `concaveConj ψ t` from above by `s * t - ψ s`. -/
theorem concaveConj_le (ψ : ℝ → EReal) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    concaveConj ψ t ≤ ((s * t : ℝ) : EReal) - ψ s :=
  iInf_le_of_le s (iInf_le_of_le hs le_rfl)

/-- Characterization of lower bounds on `concaveConj ψ t`. -/
theorem le_concaveConj_iff {ψ : ℝ → EReal} {t : ℝ} {a : EReal} :
    a ≤ concaveConj ψ t ↔ ∀ s ≥ 0, a ≤ ((s * t : ℝ) : EReal) - ψ s := le_iInf₂_iff

/-- A lower bound valid for every `s ≥ 0` bounds `concaveConj ψ t` from below. -/
theorem le_concaveConj {ψ : ℝ → EReal} {t : ℝ} {a : EReal}
    (h : ∀ s ≥ 0, a ≤ ((s * t : ℝ) : EReal) - ψ s) : a ≤ concaveConj ψ t := le_iInf₂ h

/-- Two functions agreeing on `[0, ∞)` have identical concave conjugates everywhere. -/
theorem concaveConj_congr {ψ₁ ψ₂ : ℝ → EReal} (h : ∀ s ≥ 0, ψ₁ s = ψ₂ s) :
    concaveConj ψ₁ = concaveConj ψ₂ := by
  ext t; exact iInf_congr fun s ↦ iInf_congr fun hs ↦ by rw [h s hs]

/-- Bridge between the concave conjugate and the Legendre–Fenchel conjugate:
`ψ^⊕(t) = -(-ψ)^*(-t)`, where `-ψ` is extended by `+∞` on `(-∞, 0)`. -/
theorem concaveConj_eq_fenchelConjugate (ψ : ℝ → EReal) (t : ℝ) :
    concaveConj ψ t =
      -TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ if 0 ≤ s then -ψ s else ⊤) (-t) := by
  rw [TauCeti.fenchelConjugate_apply, neg_iSup_eq_iInf_neg, concaveConj_def]
  refine le_antisymm (le_iInf fun s ↦ ?_) (le_iInf₂ fun s hs ↦ (iInf_le _ s).trans ?_)
  · by_cases hs : 0 ≤ s
    · refine (iInf_le_of_le s (iInf_le_of_le hs le_rfl)).trans ?_
      rw [innerₗ_apply_apply, Real.inner_apply, EReal.neg_coe_sub, ite_eq_left hs]
      rw [show s * (-t) = -(s * t) by ring, EReal.coe_neg]
      simp only [sub_eq_add_neg, neg_neg]; rw [add_comm]
    · simp [hs]
  · rw [innerₗ_apply_apply, Real.inner_apply, EReal.neg_coe_sub, ite_eq_left (mem_Ici.1 hs)]
    rw [show s * (-t) = -(s * t) by ring, EReal.coe_neg]
    simp only [sub_eq_add_neg, neg_neg]; rw [add_comm]

/-- For `ψ ∈ CI` that is not identically `⊥` on `[0, ∞)`, `ψ^⊕` belongs to `CI`. -/
theorem isConcaveIncreasing_concaveConj {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (hprop : ∃ s₀ ≥ 0, ψ s₀ ≠ ⊥) : IsConcaveIncreasing (concaveConj ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    obtain ⟨s₀, hs₀, hbot⟩ := hprop
    refine ne_top_of_le_ne_top ?_ (concaveConj_le ψ hs₀ t)
    rw [sub_eq_add_neg]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (mt EReal.neg_eq_top_iff.1 hbot)
  · intro t₁ _ t₂ _ hle
    refine le_concaveConj fun s hs ↦ (concaveConj_le ψ hs t₁).trans ?_
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hle hs)) le_rfl
  · have heq :
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.2 : EReal) ≤ concaveConj ψ p.1} =
        {p : ℝ × ℝ | 0 ≤ p.1} ∩
          ⋂ s ∈ Ici (0 : ℝ), {p : ℝ × ℝ | (p.2 : EReal) ≤ ((s * p.1 : ℝ) : EReal) - ψ s} := by
      ext ⟨t, r⟩; simp [le_concaveConj_iff]
    rw [heq]
    refine (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      (convex_iInter₂ fun s hs ↦ ?_)
    have htop := hψ.ne_top s hs
    induction hψs : ψ s with
    | bot => simp only [EReal.coe_sub_bot, le_top, Set.ofPred_true]; exact convex_univ
    | coe v =>
      have hsub : {p : ℝ × ℝ | (p.2 : EReal) ≤ ((s * p.1 : ℝ) : EReal) - (v : EReal)} =
          {p : ℝ × ℝ | p.2 - s * p.1 ≤ -v} := by
        ext ⟨t, r⟩; simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
      rw [hsub]
      exact convex_halfSpace_le ((LinearMap.snd ℝ ℝ ℝ - s • LinearMap.fst ℝ ℝ ℝ).isLinear) (-v)
    | top => exact absurd hψs htop

/-- The concave conjugate of any extended-real function is upper semicontinuous on `ℝ`. -/
theorem upperSemicontinuous_concaveConj (ψ : ℝ → EReal) :
    UpperSemicontinuous (concaveConj ψ) := by
  have hlsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ
    (fun s : ℝ ↦ if 0 ≤ s then -ψ s else ⊤)
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hlsc
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  have hpre : concaveConj ψ ⁻¹' Ici y =
      Neg.neg ⁻¹' (TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ if 0 ≤ s then -ψ s else ⊤) ⁻¹' Iic (-y)) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic,
      concaveConj_eq_fenchelConjugate, EReal.le_neg]
  rw [hpre]
  exact (hlsc (-y)).preimage continuous_neg

/-- The concave conjugate of any extended-real function is upper semicontinuous on `[0, ∞)`. -/
theorem upperSemicontinuousOn_concaveConj (ψ : ℝ → EReal) :
    UpperSemicontinuousOn (concaveConj ψ) (Ici 0) :=
  (upperSemicontinuous_concaveConj ψ).upperSemicontinuousOn _

/-- Weak biconjugate inequality: `ψ(s) ≤ (ψ^⊕)^⊕(s)` for all `s ≥ 0`. -/
theorem le_concaveConj_concaveConj (ψ : ℝ → EReal) {s : ℝ} (hs : 0 ≤ s) :
    ψ s ≤ concaveConj (concaveConj ψ) s := by
  refine le_concaveConj fun t ht ↦ le_coe_sub_comm.1 ?_
  rw [mul_comm t s]; exact concaveConj_le ψ hs t

/-- Exact equality between the affine-majorant lower envelope over `maj(ψ)` and the double
concave conjugate `(ψ^⊕)^⊕`, valid for every `ψ : ℝ → EReal` and every `s : ℝ`. -/
theorem iInf_majSet_eq_concaveConj_concaveConj (ψ : ℝ → EReal) (s : ℝ) :
    (⨅ p ∈ majSet ψ, (((s * p.1 : ℝ) : EReal) + p.2)) = concaveConj (concaveConj ψ) s := by
  by_cases htop : ∃ s₀ ≥ 0, ψ s₀ = ⊤
  · obtain ⟨s₀, hs₀, hψs₀⟩ := htop
    have hmaj : majSet ψ = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by
      have hle := hp.2.2 s₀ hs₀; rw [hψs₀, top_le_iff] at hle
      exact hp.2.1 ((EReal.add_eq_top_iff.1 hle).resolve_left fun h ↦ EReal.coe_ne_top _ h.1).2
    have hconj : ∀ t ≥ 0, concaveConj ψ t = ⊥ := fun t _ ↦
      le_bot_iff.1 (by simpa [hψs₀] using concaveConj_le ψ hs₀ t)
    rw [hmaj, iInf_emptyset]
    exact (top_le_iff.1 (le_concaveConj fun t ht ↦ by rw [hconj t ht, EReal.coe_sub_bot])).symm
  push Not at htop
  by_cases hprop : ∃ s₀ ≥ 0, ψ s₀ ≠ ⊥
  · refine le_antisymm ?_ ?_
    · refine le_concaveConj fun t ht ↦ ?_
      rcases eq_or_ne (concaveConj ψ t) ⊥ with hbot | hbot
      · rw [hbot, EReal.coe_sub_bot]; exact le_top
      have hctop : concaveConj ψ t ≠ ⊤ := by
        obtain ⟨s₀, hs₀, hbot₀⟩ := hprop
        refine ne_top_of_le_ne_top ?_ (concaveConj_le ψ hs₀ t)
        rw [sub_eq_add_neg]
        exact EReal.add_ne_top (EReal.coe_ne_top _) (mt EReal.neg_eq_top_iff.1 hbot₀)
      obtain ⟨c, hc⟩ : ∃ c : ℝ, concaveConj ψ t = c :=
        ⟨(concaveConj ψ t).toReal, (EReal.coe_toReal hctop hbot).symm⟩
      have hmem : (t, (-c : EReal)) ∈ majSet ψ := by
        refine ⟨ht, EReal.coe_ne_top _, fun r hr ↦ ?_⟩
        have hle := concaveConj_le ψ hr t
        rw [hc, le_coe_sub_comm, ← EReal.coe_sub] at hle
        exact hle.trans (by
          rw [← EReal.coe_neg, ← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by linarith))
      refine (biInf_maj_le hmem s).trans ?_
      rw [hc, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    · refine le_iInf₂ fun p hp ↦ ?_
      obtain ⟨s₀, hs₀, hbot₀⟩ := hprop
      have hpbot : p.2 ≠ ⊥ := fun hbot ↦ by
        have h1 := hp.2.2 s₀ hs₀; rw [hbot, EReal.add_bot, le_bot_iff] at h1; exact hbot₀ h1
      obtain ⟨l, hl⟩ : ∃ l : ℝ, p.2 = l := ⟨p.2.toReal, (EReal.coe_toReal hp.2.1 hpbot).symm⟩
      have hconj_ge : (-l : EReal) ≤ concaveConj ψ p.1 := by
        refine le_concaveConj fun r hr ↦ ?_
        have hle := hp.2.2 r hr; rw [hl, ← EReal.coe_add] at hle
        rw [← EReal.coe_neg, le_coe_sub_comm, ← EReal.coe_sub]
        exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
      refine (concaveConj_le (concaveConj ψ) hp.1 s).trans ?_
      rw [hl, ← EReal.coe_add]
      refine EReal.coe_sub_le_comm.1 ?_
      rw [← EReal.coe_sub]
      exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hconj_ge
  · push Not at hprop
    have hmem : ((0 : ℝ), (⊥ : EReal)) ∈ majSet ψ :=
      ⟨le_rfl, bot_ne_top, fun r hr ↦ by rw [hprop r hr]; exact bot_le⟩
    have hbot_lhs : (⨅ p ∈ majSet ψ, (((s * p.1 : ℝ) : EReal) + p.2)) = ⊥ :=
      le_bot_iff.1 ((biInf_maj_le hmem s).trans_eq (by simp))
    have hconj_top : concaveConj ψ 0 = ⊤ :=
      top_le_iff.1 (le_concaveConj fun r hr ↦ by rw [hprop r hr, EReal.coe_sub_bot])
    have hbot_rhs : concaveConj (concaveConj ψ) s = ⊥ :=
      le_bot_iff.1 (by simpa [hconj_top] using concaveConj_le (concaveConj ψ) le_rfl s)
    rw [hbot_lhs, hbot_rhs]

private lemma fenchelConjugate_toConvexEReal_eq {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (hprop : ∃ s₀ ≥ 0, ψ s₀ ≠ ⊥) (u : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ if 0 ≤ s then -ψ s else ⊤) u =
      if u ≤ 0 then -concaveConj ψ (-u) else ⊤ := by
  by_cases hu : u ≤ 0
  · rw [ite_eq_left hu]
    have h := concaveConj_eq_fenchelConjugate ψ (-u)
    rw [neg_neg] at h
    rw [← neg_neg (TauCeti.fenchelConjugate (innerₗ ℝ) _ u), ← h]
  · rw [ite_eq_right hu]
    have hu_pos : 0 < u := lt_of_not_ge hu
    obtain ⟨s₀, hs₀, hbot⟩ := hprop
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, ψ s₀ = r₀ :=
      ⟨(ψ s₀).toReal, (EReal.coe_toReal (hψ.ne_top s₀ hs₀) hbot).symm⟩
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_)
    set s := max s₀ ((M - r₀ + 1) / u)
    have hs_ge : s₀ ≤ s := le_max_left _ _
    have hs_nonneg : 0 ≤ s := hs₀.trans hs_ge
    have hmono : (r₀ : EReal) ≤ ψ s := hr₀ ▸ hψ.monotoneOn hs₀ hs_nonneg hs_ge
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun r ↦ if 0 ≤ r then -ψ r else ⊤) s u
    have hterm : ((M + 1 : ℝ) : EReal) ≤
        ((innerₗ ℝ s u : ℝ) : EReal) - (if 0 ≤ s then -ψ s else ⊤) := by
      rw [ite_eq_left hs_nonneg, innerₗ_apply_apply, Real.inner_apply, sub_eq_add_neg, neg_neg]
      have hsu : M - r₀ + 1 ≤ s * u := by
        have := le_max_right s₀ ((M - r₀ + 1) / u); rwa [div_le_iff₀ hu_pos] at this
      calc
        ((M + 1 : ℝ) : EReal) ≤ ((s * u + r₀ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
        _ = ((s * u : ℝ) : EReal) + (r₀ : EReal) := EReal.coe_add _ _
        _ ≤ ((s * u : ℝ) : EReal) + ψ s := add_le_add le_rfl hmono
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans (hterm.trans hsub)

/-- **Double concave conjugate theorem (Fenchel–Moreau for `CI`)**: if `ψ ∈ CI` is upper
semicontinuous on `[0, ∞)`, then `(ψ^⊕)^⊕(s) = ψ(s)` for all `s ≥ 0`. -/
theorem concaveConj_concaveConj_eq {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (husc : UpperSemicontinuousOn ψ (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    concaveConj (concaveConj ψ) s = ψ s := by
  by_cases hprop : ∃ s₀ ≥ 0, ψ s₀ ≠ ⊥
  · let f : ℝ → EReal := fun r ↦ if 0 ≤ r then -ψ r else ⊤
    have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      (convex_epigraph_toConvexEReal_iff ψ).2 hψ.convex_hypograph
    have hf_lsc : LowerSemicontinuous f := (lowerSemicontinuous_toConvexEReal_iff ψ).2 husc
    have hf_bot : ∀ r, f r ≠ ⊥ := fun r ↦ by by_cases hr : 0 ≤ r <;> simp [f, hr, hψ.ne_top]
    have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf_bot
    have hfun : (fun t : ℝ ↦ if 0 ≤ t then -concaveConj ψ t else ⊤) =
        fun t : ℝ ↦ TauCeti.fenchelConjugate (innerₗ ℝ) f (-t) := by
      ext t; rw [fenchelConjugate_toConvexEReal_eq hψ hprop (-t), neg_neg]
      by_cases ht : 0 ≤ t
      · simp [ht, show -t ≤ 0 by linarith]
      · simp [ht, show ¬ (-t ≤ 0) by linarith]
    have hreidx : TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun t : ℝ ↦ TauCeti.fenchelConjugate (innerₗ ℝ) f (-t)) (-s) =
        TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) f) s := by
      simp only [TauCeti.fenchelConjugate_apply]
      refine le_antisymm (iSup_le fun t ↦ (le_iSup _ (-t)).trans_eq' ?_)
          (iSup_le fun u ↦ (le_iSup _ (-u)).trans_eq' ?_) <;>
        · rw [innerₗ_apply_apply, Real.inner_apply, innerₗ_apply_apply, Real.inner_apply]; simp
    calc
      concaveConj (concaveConj ψ) s
          = -TauCeti.fenchelConjugate (innerₗ ℝ)
              (fun t ↦ if 0 ≤ t then -concaveConj ψ t else ⊤) (-s) :=
            concaveConj_eq_fenchelConjugate (concaveConj ψ) s
      _ = -TauCeti.fenchelConjugate (innerₗ ℝ)
            (TauCeti.fenchelConjugate (innerₗ ℝ) f) s := by rw [hfun, hreidx]
      _ = -f s := by rw [hfm]
      _ = ψ s := by simp [f, hs]
  · push Not at hprop
    have hconj_top : concaveConj ψ 0 = ⊤ :=
      top_le_iff.1 (le_concaveConj fun r hr ↦ by rw [hprop r hr, EReal.coe_sub_bot])
    have hbot_lhs : concaveConj (concaveConj ψ) s = ⊥ :=
      le_bot_iff.1 (by simpa [hconj_top] using concaveConj_le (concaveConj ψ) le_rfl s)
    rw [hbot_lhs, hprop s hs]

/-- **Repaired affine-majorant representation**: if `ψ ∈ CI` is upper semicontinuous on `[0, ∞)`,
then `ψ(s) = ⨅ (t, l) ∈ maj(ψ), (s * t + l)` for all `s ≥ 0`. -/
theorem iInf_majSet_eq {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (husc : UpperSemicontinuousOn ψ (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    (⨅ p ∈ majSet ψ, (((s * p.1 : ℝ) : EReal) + p.2)) = ψ s := by
  rw [iInf_majSet_eq_concaveConj_concaveConj ψ s]; exact concaveConj_concaveConj_eq hψ husc hs

/-- Real-valued double concave conjugate specialization: if `ψ : ℝ → ℝ` is concave and
nondecreasing on `[0, ∞)` and right-continuous at `0`, then `(ψ^⊕)^⊕(s) = ψ(s)` for `s ≥ 0`. -/
theorem concaveConj_concaveConj_coe_eq {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) (h0 : ContinuousWithinAt ψ (Ici 0) 0) {s : ℝ} (hs : 0 ≤ s) :
    concaveConj (concaveConj (fun r ↦ (ψ r : EReal))) s = (ψ s : EReal) :=
  concaveConj_concaveConj_eq ((isConcaveIncreasing_coe_iff ψ).2 ⟨hconc, hmono⟩)
    (upperSemicontinuousOn_coe_of_concaveOn hconc h0) hs

/-! ### Counterexamples to unrestricted representation -/

/-- The discontinuous indicator `ψ(0) = 0`, `ψ(s) = 1` (`s > 0`), which belongs to `CI` yet
fails upper semicontinuity at `0`. -/
def stepIndicatorZero (s : ℝ) : ℝ :=
  if 0 < s then 1 else 0

@[simp] theorem stepIndicatorZero_zero : stepIndicatorZero 0 = 0 := by simp [stepIndicatorZero]

@[simp]
theorem stepIndicatorZero_of_pos {s : ℝ} (hs : 0 < s) : stepIndicatorZero s = 1 := by
  simp [stepIndicatorZero, hs]

/-- `stepIndicatorZero` belongs to `CI`. -/
theorem isConcaveIncreasing_coe_stepIndicatorZero :
    IsConcaveIncreasing (fun s ↦ (stepIndicatorZero s : EReal)) := by
  rw [isConcaveIncreasing_coe_iff]
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x _ y _ hxy ↦ ?_⟩
  · simp only [smul_eq_mul, stepIndicatorZero]
    by_cases hax : 0 < a * x + b * y
    · rw [ite_eq_left hax]
      have h1 : (if 0 < x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : (if 0 < y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      nlinarith
    · have hzero : a * x + b * y = 0 := le_antisymm (not_lt.1 hax)
        (add_nonneg (mul_nonneg ha (mem_Ici.1 hx)) (mul_nonneg hb (mem_Ici.1 hy)))
      have hax0 : a * x = 0 := by
        nlinarith [mul_nonneg ha (mem_Ici.1 hx), mul_nonneg hb (mem_Ici.1 hy)]
      have hby0 : b * y = 0 := by
        nlinarith [mul_nonneg ha (mem_Ici.1 hx), mul_nonneg hb (mem_Ici.1 hy)]
      rw [ite_eq_right hax]
      have hx0 : a * (if 0 < x then (1 : ℝ) else 0) = 0 := by
        rcases mul_eq_zero.1 hax0 with rfl | rfl <;> simp
      have hy0 : b * (if 0 < y then (1 : ℝ) else 0) = 0 := by
        rcases mul_eq_zero.1 hby0 with rfl | rfl <;> simp
      linarith
  · simp only [stepIndicatorZero]
    split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd (lt_of_lt_of_le h1 hxy) h2;
      exact zero_le_one; exact le_rfl]

/-- Every majorizing affine function of `stepIndicatorZero` has intercept at least `1`, so the
majorant infimum at `0` is `1 ≠ 0 = stepIndicatorZero 0`. -/
theorem iInf_majSet_stepIndicatorZero_zero :
    (⨅ p ∈ majSet (fun s ↦ (stepIndicatorZero s : EReal)),
      (((0 * p.1 : ℝ) : EReal) + p.2)) = 1 := by
  have hmem : ((0 : ℝ), (1 : EReal)) ∈ majSet (fun s ↦ (stepIndicatorZero s : EReal)) := by
    refine ⟨le_rfl, EReal.coe_ne_top _, fun s _ ↦ ?_⟩
    simp only [mul_zero, EReal.coe_zero, zero_add]
    by_cases hs : 0 < s <;> simp [stepIndicatorZero, hs]
  refine le_antisymm ((biInf_maj_le hmem 0).trans_eq (by simp)) (le_iInf₂ fun p hp ↦ ?_)
  have hpbot : p.2 ≠ ⊥ := fun hbot ↦ by
    have h1 := hp.2.2 1 zero_le_one; dsimp only at h1
    rw [hbot, EReal.add_bot, le_bot_iff, stepIndicatorZero_of_pos zero_lt_one] at h1
    exact EReal.coe_ne_bot 1 h1
  obtain ⟨l, hl⟩ : ∃ l : ℝ, p.2 = l := ⟨p.2.toReal, (EReal.coe_toReal hp.2.1 hpbot).symm⟩
  have hl_ge : 1 ≤ l := by
    by_contra! hlt
    have hp1 : 0 < p.1 + 1 := by linarith [hp.1]
    set s := (1 - l) / (2 * (p.1 + 1))
    have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
    have hmaj : (stepIndicatorZero s : EReal) ≤ ((s * p.1 : ℝ) : EReal) + p.2 := hp.2.2 s hs_pos.le
    rw [stepIndicatorZero_of_pos hs_pos, hl, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmaj
    have hbound : s * p.1 ≤ (1 - l) / 2 := by
      simp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hp.1, sub_pos.2 hlt]
    linarith
  simpa [hl] using EReal.coe_le_coe_iff.2 hl_ge

/-- The concave conjugate of `stepIndicatorZero` equals `-1` on `[0, ∞)`. -/
theorem concaveConj_stepIndicatorZero {t : ℝ} (ht : 0 ≤ t) :
    concaveConj (fun s ↦ (stepIndicatorZero s : EReal)) t = (-1 : EReal) := by
  have hge : (-1 : EReal) ≤ concaveConj (fun s ↦ (stepIndicatorZero s : EReal)) t := by
    refine le_concaveConj fun s hs ↦ ?_
    rw [← EReal.coe_sub, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    by_cases hs_pos : 0 < s
    · rw [stepIndicatorZero_of_pos hs_pos]; nlinarith [mul_nonneg hs ht]
    · have hs0 : s = 0 := le_antisymm (not_lt.1 hs_pos) hs
      rw [hs0, stepIndicatorZero_zero]; linarith
  refine le_antisymm ?_ hge
  have htop : concaveConj (fun s ↦ (stepIndicatorZero s : EReal)) t ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (concaveConj_le (fun s ↦ (stepIndicatorZero s : EReal)) zero_le_one t)
  have hbot : concaveConj (fun s ↦ (stepIndicatorZero s : EReal)) t ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1)) hge
  obtain ⟨c, hc⟩ : ∃ c : ℝ, concaveConj (fun s ↦ (stepIndicatorZero s : EReal)) t = c :=
    ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  rw [hc, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  by_contra! hlt
  set s := (c + 1) / (2 * (t + 1))
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have hle := concaveConj_le (fun r ↦ (stepIndicatorZero r : EReal)) hs_pos.le t
  rw [hc, stepIndicatorZero_of_pos hs_pos, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  have hst : s * t ≤ (c + 1) / 2 := by
    simp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- At `s = 0`, the double concave conjugate of `stepIndicatorZero` equals `1 ≠ 0`. -/
theorem concaveConj_concaveConj_stepIndicatorZero_zero :
    concaveConj (concaveConj (fun s ↦ (stepIndicatorZero s : EReal))) 0 = 1 := by
  rw [← iInf_majSet_eq_concaveConj_concaveConj]; exact iInf_majSet_stepIndicatorZero_zero

/-- For `ψ ≡ ⊥`, the concave conjugate is identically `⊤` and hence fails `CI`. -/
@[simp]
theorem constBot_concaveConj_eq_top (t : ℝ) :
    concaveConj (fun _ : ℝ ↦ (⊥ : EReal)) t = ⊤ :=
  top_le_iff.1 (le_concaveConj fun _ _ ↦ by rw [EReal.coe_sub_bot])

/-- `concaveConj (fun _ ↦ ⊥)` fails `IsConcaveIncreasing`. -/
theorem not_isConcaveIncreasing_concaveConj_constBot :
    ¬ IsConcaveIncreasing (concaveConj (fun _ : ℝ ↦ (⊥ : EReal))) :=
  fun h ↦ h.ne_top 0 le_rfl (constBot_concaveConj_eq_top 0)

/-! ### Superdifferential `∂̂ψ` -/

/-- The superdifferential `∂̂ψ(s)` of `ψ : ℝ → EReal` at `s`: the set of `s* ≥ 0` such that
`ψ(r) ≤ ψ(s) + s*(r - s)` for all `r ≥ 0`. -/
def superdiff (ψ : ℝ → EReal) (s : ℝ) : Set ℝ :=
  {sStar | 0 ≤ sStar ∧ ∀ r ≥ 0, ψ r ≤ ψ s + ((sStar * (r - s) : ℝ) : EReal)}

@[simp]
theorem mem_superdiff_iff {ψ : ℝ → EReal} {s sStar : ℝ} :
    sStar ∈ superdiff ψ s ↔
      0 ≤ sStar ∧ ∀ r ≥ 0, ψ r ≤ ψ s + ((sStar * (r - s) : ℝ) : EReal) := Iff.rfl

/-- Real-valued superdifferential `∂̂ψ(s)` of `ψ : ℝ → ℝ` at `s`. -/
def superdiffReal (ψ : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {sStar | 0 ≤ sStar ∧ ∀ r ≥ 0, ψ r ≤ ψ s + sStar * (r - s)}

@[simp]
theorem mem_superdiffReal_iff {ψ : ℝ → ℝ} {s sStar : ℝ} :
    sStar ∈ superdiffReal ψ s ↔ 0 ≤ sStar ∧ ∀ r ≥ 0, ψ r ≤ ψ s + sStar * (r - s) := Iff.rfl

/-- Equivalence between `superdiffReal` and `superdiff` of the real-to-`EReal` coercion. -/
theorem superdiffReal_eq_superdiff_coe (ψ : ℝ → ℝ) (s : ℝ) :
    superdiffReal ψ s = superdiff (fun r ↦ (ψ r : EReal)) s := by
  ext sStar; simp only [mem_superdiffReal_iff, mem_superdiff_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_; norm_cast

/-- Relation between the concave superdifferential and `TauCeti.subdifferential`:
`s* ∈ ∂̂ψ(s)` if and only if `-s* ∈ ∂(-ψ)(s)` (extending `-ψ` by `+∞` off `[0, ∞)`). -/
theorem mem_superdiff_iff_neg_mem_subdifferential {ψ : ℝ → EReal} {s sStar : ℝ}
    (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) (hbot : ψ s ≠ ⊥) (htop : ψ s ≠ ⊤) :
    sStar ∈ superdiff ψ s ↔
      -sStar ∈ TauCeti.subdifferential (innerₗ ℝ) (fun r ↦ if 0 ≤ r then -ψ r else ⊤) s := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ψ s = y := ⟨(ψ s).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [mem_superdiff_iff, TauCeti.mem_subdifferential_iff]
  simp only [hs, ite_true, hy, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ne_top, not_false_eq_true,
    EReal.neg_eq_top_iff, EReal.coe_ne_bot, true_and, hsStar]
  constructor
  · intro h r
    by_cases hr : 0 ≤ r
    · simp only [hr, ite_true, innerₗ_apply_apply, Real.inner_apply]
      have h1 := h r hr; rw [← EReal.coe_add] at h1
      rw [← EReal.coe_neg, ← EReal.coe_add]
      cases hψr : ψ r with
      | bot => simp
      | coe v =>
        rw [hψr, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
      | top => exact absurd h1 (not_le_of_gt (by rw [hψr]; exact EReal.coe_lt_top _))
    · simp [hr]
  · intro h r hr
    have h1 := h r; simp only [hr, ite_true, innerₗ_apply_apply, Real.inner_apply] at h1
    rw [← EReal.coe_neg, ← EReal.coe_add] at h1
    rw [← EReal.coe_add]
    cases hψr : ψ r with
    | bot => exact bot_le
    | coe v =>
      rw [hψr, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
      rw [EReal.coe_le_coe_iff]; linarith
    | top => rw [hψr, EReal.neg_top, le_bot_iff] at h1; exact absurd h1 (EReal.coe_ne_bot _)

/-- If `ψ : ℝ → ℝ` is concave and nondecreasing on `[0, ∞)` and right-differentiable at `s ≥ 0`
within `[0, ∞)`, then its derivative `d` is nonnegative and lies in `superdiffReal ψ s`. -/
theorem mem_superdiffReal_of_hasDerivWithinAt {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) {s d : ℝ} (hs : 0 ≤ s) (hd : HasDerivWithinAt ψ d (Ici 0) s) :
    d ∈ superdiffReal ψ s := by
  have hd_right : HasDerivWithinAt ψ d (Ioi s) s :=
    hd.mono fun r hr ↦ hs.trans (le_of_lt (mem_Ioi.1 hr))
  have hd_nonneg : 0 ≤ d := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd_right
    refine ge_of_tendsto hd_right ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : s < r := mem_Ioi.1 hr
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hmono hs (hs.trans hr'.le) hr'.le)) (sub_pos.2 hr').le
  refine ⟨hd_nonneg, fun r hr ↦ ?_⟩
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have hslope := hconc.neg.slope_le_of_hasDerivWithinAt hr hs hrs hd.neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hrs)] at hslope
    simp only [Pi.neg_apply] at hslope; linarith
  · simp
  · have hslope := hconc.neg.le_slope_of_hasDerivWithinAt hs hr hsr hd.neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hsr)] at hslope
    simp only [Pi.neg_apply] at hslope; linarith

/-- If `ψ : ℝ → ℝ` is concave and nondecreasing on `[0, ∞)` and differentiable at `s ≥ 0` with
derivative `d`, then `d` is nonnegative and lies in `superdiffReal ψ s`. -/
theorem mem_superdiffReal_of_hasDerivAt {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) {s d : ℝ} (hs : 0 ≤ s) (hd : HasDerivAt ψ d s) :
    d ∈ superdiffReal ψ s :=
  mem_superdiffReal_of_hasDerivWithinAt hconc hmono hs hd.hasDerivWithinAt

/-! ### Theorem 3.5: Fenchel inequality and Fenchel equality -/

/-- **Fenchel inequality** for `ψ ∈ CI`: for proper `ψ ∈ CI` (`∃ s₀ ≥ 0, ψ s₀ ≠ ⊥`),
`ψ(s) + ψ^⊕(s*) ≤ s * s*` for all `s, s* ≥ 0`. -/
theorem fenchel_ineq {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (hprop : ∃ s₀ ≥ 0, ψ s₀ ≠ ⊥) {s sStar : ℝ} (hs : 0 ≤ s) (_hsStar : 0 ≤ sStar) :
    ψ s + concaveConj ψ sStar ≤ ((s * sStar : ℝ) : EReal) := by
  have _hctop : concaveConj ψ sStar ≠ ⊤ := by
    obtain ⟨s₀, hs₀, hbot⟩ := hprop
    refine ne_top_of_le_ne_top ?_ (concaveConj_le ψ hs₀ sStar)
    rw [sub_eq_add_neg]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (mt EReal.neg_eq_top_iff.1 hbot)
  rcases eq_or_ne (ψ s) ⊥ with hbot | hbot
  · rw [hbot, EReal.bot_add]; exact bot_le
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ψ s = y :=
    ⟨(ψ s).toReal, (EReal.coe_toReal (hψ.ne_top s hs) hbot).symm⟩
  have hle := concaveConj_le ψ hs sStar
  rw [hy] at hle ⊢
  exact (add_le_add le_rfl hle).trans_eq (by rw [← EReal.coe_sub, ← EReal.coe_add, add_sub_cancel])

/-- **Fenchel equality** for `ψ ∈ CI`: for `s, s* ≥ 0` with `ψ(s) ≠ ⊥`,
`ψ(s) + ψ^⊕(s*) = s * s*` if and only if `s* ∈ ∂̂ψ(s)`. -/
theorem fenchel_eq_iff_mem_superdiff {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    {s sStar : ℝ} (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) (hbot : ψ s ≠ ⊥) :
    ψ s + concaveConj ψ sStar = ((s * sStar : ℝ) : EReal) ↔ sStar ∈ superdiff ψ s := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ψ s = y :=
    ⟨(ψ s).toReal, (EReal.coe_toReal (hψ.ne_top s hs) hbot).symm⟩
  constructor
  · intro heq
    refine ⟨hsStar, fun r hr ↦ ?_⟩
    have hconj : concaveConj ψ sStar = ((s * sStar - y : ℝ) : EReal) := by
      rw [hy] at heq; rw [EReal.coe_sub, ← heq, EReal.add_sub_cancel_left]
    have hle := concaveConj_le ψ hr sStar
    rw [hconj, le_coe_sub_comm, ← EReal.coe_sub] at hle
    have hsub : ψ r ≤ ((y + sStar * (r - s) : ℝ) : EReal) :=
      hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
    rw [hy, ← EReal.coe_add]; exact hsub
  · intro hmem
    have hge : ((s * sStar - y : ℝ) : EReal) ≤ concaveConj ψ sStar := by
      refine le_concaveConj fun r hr ↦ le_coe_sub_comm.1 ?_
      rw [← EReal.coe_sub]
      have h1 := hmem.2 r hr; rw [hy, ← EReal.coe_add] at h1
      exact h1.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hle := concaveConj_le ψ hs sStar; rw [hy, ← EReal.coe_sub] at hle
    have hconj : concaveConj ψ sStar = ((s * sStar - y : ℝ) : EReal) := le_antisymm hle hge
    rw [hy, hconj, ← EReal.coe_add, add_sub_cancel]

/-- At a supergradient `s* ∈ ∂̂ψ(s)` where `ψ(s) ≠ ⊥`, `ψ^⊕(s*) = s * s* - ψ(s)`. -/
theorem concaveConj_eq_sub_of_mem_superdiff {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    {s sStar : ℝ} (hs : 0 ≤ s) (hbot : ψ s ≠ ⊥) (hmem : sStar ∈ superdiff ψ s) :
    concaveConj ψ sStar = ((s * sStar : ℝ) : EReal) - ψ s := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ψ s = y :=
    ⟨(ψ s).toReal, (EReal.coe_toReal (hψ.ne_top s hs) hbot).symm⟩
  have heq := (fenchel_eq_iff_mem_superdiff hψ hs hmem.1 hbot).2 hmem
  rw [hy] at heq ⊢; rw [← heq, EReal.add_sub_cancel_left]

/-- **Supergradient reciprocity (forward direction)**: for `ψ ∈ CI`, `s ≥ 0`, `ψ(s) ≠ ⊥`,
if `s* ∈ ∂̂ψ(s)` then `s ∈ ∂̂(ψ^⊕)(s*)`. -/
theorem mem_superdiff_concaveConj_of_mem_superdiff {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    {s sStar : ℝ} (hs : 0 ≤ s) (hbot : ψ s ≠ ⊥) (hmem : sStar ∈ superdiff ψ s) :
    s ∈ superdiff (concaveConj ψ) sStar := by
  have heq := concaveConj_eq_sub_of_mem_superdiff hψ hs hbot hmem
  refine ⟨hs, fun t ht ↦ ?_⟩; rw [heq]
  have hle := concaveConj_le ψ hs t
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ψ s = y :=
    ⟨(ψ s).toReal, (EReal.coe_toReal (hψ.ne_top s hs) hbot).symm⟩
  rw [hy, ← EReal.coe_sub] at hle ⊢
  exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- **Supergradient reciprocity (equivalence)**: for upper semicontinuous `ψ ∈ CI`, `s, s* ≥ 0`
with `ψ(s) ≠ ⊥` and `ψ^⊕(s*) ≠ ⊥`, `s* ∈ ∂̂ψ(s) ↔ s ∈ ∂̂(ψ^⊕)(s*)`. -/
theorem mem_superdiff_concaveConj_iff {ψ : ℝ → EReal} (hψ : IsConcaveIncreasing ψ)
    (husc : UpperSemicontinuousOn ψ (Ici 0)) {s sStar : ℝ} (hs : 0 ≤ s) (hsStar : 0 ≤ sStar)
    (hbot : ψ s ≠ ⊥) (hbotStar : concaveConj ψ sStar ≠ ⊥) :
    sStar ∈ superdiff ψ s ↔ s ∈ superdiff (concaveConj ψ) sStar := by
  have hci : IsConcaveIncreasing (concaveConj ψ) :=
    isConcaveIncreasing_concaveConj hψ ⟨s, hs, hbot⟩
  rw [← fenchel_eq_iff_mem_superdiff hψ hs hsStar hbot,
    ← fenchel_eq_iff_mem_superdiff hci hsStar hs hbotStar,
    concaveConj_concaveConj_eq hψ husc hs, add_comm, mul_comm s sStar]

/-- **Real-valued Fenchel inequality**: for `ψ : ℝ → ℝ` concave and nondecreasing on `[0, ∞)`,
`ψ(s) + ψ^⊕(s*) ≤ s * s*` for all `s, s* ≥ 0`. -/
theorem fenchel_ineq_real {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) {s sStar : ℝ} (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    (ψ s : EReal) + concaveConj (fun r ↦ (ψ r : EReal)) sStar ≤ ((s * sStar : ℝ) : EReal) :=
  fenchel_ineq ((isConcaveIncreasing_coe_iff ψ).2 ⟨hconc, hmono⟩)
    ⟨0, le_rfl, EReal.coe_ne_bot _⟩ hs hsStar

/-- **Real-valued Fenchel equality**: for `ψ : ℝ → ℝ` concave and nondecreasing on `[0, ∞)` and
`s, s* ≥ 0`, `ψ(s) + ψ^⊕(s*) = s * s*` if and only if `s* ∈ superdiffReal ψ s`. -/
theorem fenchel_eq_iff_mem_superdiffReal {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) {s sStar : ℝ} (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    (ψ s : EReal) + concaveConj (fun r ↦ (ψ r : EReal)) sStar = ((s * sStar : ℝ) : EReal) ↔
      sStar ∈ superdiffReal ψ s := by
  rw [superdiffReal_eq_superdiff_coe]
  exact fenchel_eq_iff_mem_superdiff ((isConcaveIncreasing_coe_iff ψ).2 ⟨hconc, hmono⟩)
    hs hsStar (EReal.coe_ne_bot _)

/-- Real-valued specialization: if `s* ∈ superdiffReal ψ s`, then `ψ^⊕(s*) = s * s* - ψ(s)`. -/
theorem concaveConj_coe_eq_of_mem_superdiffReal {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hmono : MonotoneOn ψ (Ici 0)) {s sStar : ℝ} (hs : 0 ≤ s) (hmem : sStar ∈ superdiffReal ψ s) :
    concaveConj (fun r ↦ (ψ r : EReal)) sStar = ((s * sStar - ψ s : ℝ) : EReal) := by
  rw [superdiffReal_eq_superdiff_coe] at hmem
  rw [concaveConj_eq_sub_of_mem_superdiff ((isConcaveIncreasing_coe_iff ψ).2 ⟨hconc, hmono⟩)
    hs (EReal.coe_ne_bot _) hmem, ← EReal.coe_sub]

/-- Affine majorant bound in subtraction form: `(ψ s : EReal) ≤ (s * s* : EReal) - ψ^⊕(s*)`. -/
theorem le_sub_concaveConj_coe (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (sStar : ℝ) :
    (ψ s : EReal) ≤ ((s * sStar : ℝ) : EReal) - concaveConj (fun r ↦ (ψ r : EReal)) sStar :=
  le_coe_sub_comm.1 (concaveConj_le (fun r ↦ (ψ r : EReal)) hs sStar)

/-! ### Power example (`s ↦ s^p` for `0 < p < 1` and `√s`) -/

/-- For `0 ≤ p ≤ 1`, `s ↦ s ^ p` belongs to `CI` and is upper semicontinuous on `[0, ∞)`. -/
theorem isConcaveIncreasing_rpow {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsConcaveIncreasing (fun s : ℝ ↦ ((s ^ p : ℝ) : EReal)) ∧
      UpperSemicontinuousOn (fun s : ℝ ↦ ((s ^ p : ℝ) : EReal)) (Ici 0) := by
  have hconc : ConcaveOn ℝ (Ici 0) (fun s : ℝ ↦ s ^ p) := Real.concaveOn_rpow hp₀ hp₁
  have hmono : MonotoneOn (fun s : ℝ ↦ s ^ p) (Ici 0) :=
    fun s hs t _ hst ↦ Real.rpow_le_rpow hs hst hp₀
  exact ⟨(isConcaveIncreasing_coe_iff _).2 ⟨hconc, hmono⟩,
    upperSemicontinuousOn_coe_of_concaveOn hconc
      (Real.continuous_rpow_const hp₀).continuousWithinAt⟩

/-- Attainment of the infimum in `(· ^ p)^⊕(t)` at `s₀ = (t / p) ^ (1 / (p - 1))` for
`0 < p < 1` and `t > 0`. -/
theorem concaveConj_rpow_attained {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ht : 0 < t) :
    concaveConj (fun s : ℝ ↦ ((s ^ p : ℝ) : EReal)) t =
      (((t / p) ^ (1 / (p - 1)) * t - ((t / p) ^ (1 / (p - 1))) ^ p : ℝ) : EReal) := by
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.2 hp₁.ne
  set s₀ : ℝ := (t / p) ^ (1 / (p - 1))
  have htp_pos : 0 < t / p := div_pos ht hp₀
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos htp_pos _
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ p) t s₀ := by
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hs₀_pos.ne')
    have hpow : p * s₀ ^ (p - 1) = t := by
      simp only [s₀, ← Real.rpow_mul htp_pos.le, one_div_mul_cancel hp_sub, Real.rpow_one]
      field_simp
    rwa [hpow] at h1
  have hconc : ConcaveOn ℝ (Ici 0) (fun s : ℝ ↦ s ^ p) := Real.concaveOn_rpow hp₀.le hp₁.le
  have hmono : MonotoneOn (fun s : ℝ ↦ s ^ p) (Ici 0) :=
    fun a ha _ _ hab ↦ Real.rpow_le_rpow ha hab hp₀.le
  exact concaveConj_coe_eq_of_mem_superdiffReal hconc hmono hs₀_pos.le
    (mem_superdiffReal_of_hasDerivAt hconc hmono hs₀_pos.le hd)

/-- **Power example (`0 < p < 1`, `t > 0`)**: the concave conjugate of `ψ(s) = s ^ p` at `t > 0`
equals `((1 / p ^ (1 / (p - 1)) - 1 / p ^ (p / (p - 1))) * t ^ (p / (p - 1)) : ℝ)`. -/
theorem concaveConj_rpow_pos {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ht : 0 < t) :
    concaveConj (fun s : ℝ ↦ ((s ^ p : ℝ) : EReal)) t =
      (((1 / p ^ (1 / (p - 1)) - 1 / p ^ (p / (p - 1))) * t ^ (p / (p - 1)) : ℝ) : EReal) := by
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.2 hp₁.ne
  rw [concaveConj_rpow_attained hp₀ hp₁ ht]
  congr 1
  have htp_pos : 0 < t / p := div_pos ht hp₀
  have hexp1 : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp; ring
  have hexp2 : 1 / (p - 1) * p = p / (p - 1) := by ring
  have h1 : (t / p) ^ (1 / (p - 1)) * t = (1 / p ^ (1 / (p - 1))) * t ^ (p / (p - 1)) := by
    rw [Real.div_rpow ht.le hp₀.le, ← hexp1, Real.rpow_add ht, Real.rpow_one]; ring
  have h2 : ((t / p) ^ (1 / (p - 1))) ^ p = (1 / p ^ (p / (p - 1))) * t ^ (p / (p - 1)) := by
    rw [← Real.rpow_mul htp_pos.le, hexp2, Real.div_rpow ht.le hp₀.le]; ring
  rw [h1, h2]; ring

/-- **Power example (`0 < p < 1`, `t = 0`)**: `(· ^ p)^⊕(0) = ⊥`. -/
theorem concaveConj_rpow_zero {p : ℝ} (hp₀ : 0 < p) :
    concaveConj (fun s : ℝ ↦ ((s ^ p : ℝ) : EReal)) 0 = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun M ↦ ?_
  set s := (max 1 (-M + 1)) ^ (1 / p)
  have hmax : 0 < max 1 (-M + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs_nonneg : 0 ≤ s := (Real.rpow_pos_of_pos hmax (1 / p)).le
  have hle := concaveConj_le (fun r : ℝ ↦ ((r ^ p : ℝ) : EReal)) hs_nonneg 0
  have hsp : s ^ p = max 1 (-M + 1) := by
    simp only [s, ← Real.rpow_mul hmax.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  refine hle.trans_lt ?_
  rw [mul_zero, EReal.coe_zero, zero_sub, hsp, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
  linarith [le_max_right 1 (-M + 1)]

/-- **Square-root concave conjugate (`p = 1/2`, `t > 0`)**: `(√·)^⊕(t) = -1 / (4 * t)`. -/
theorem concaveConj_sqrt_pos {t : ℝ} (ht : 0 < t) :
    concaveConj (fun s : ℝ ↦ (Real.sqrt s : EReal)) t = ((-(1 / (4 * t)) : ℝ) : EReal) := by
  have hcongr : concaveConj (fun s : ℝ ↦ (Real.sqrt s : EReal)) =
      concaveConj (fun s : ℝ ↦ ((s ^ (1 / 2 : ℝ) : ℝ) : EReal)) :=
    concaveConj_congr fun s _ ↦ by rw [Real.sqrt_eq_rpow]
  rw [hcongr, concaveConj_rpow_pos (by norm_num) (by norm_num) ht]
  congr 1
  rw [show 1 / ((1 / 2 : ℝ) - 1) = -2 by norm_num,
    show (1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1) = -1 by norm_num,
    show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num,
    show (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 by rw [Real.rpow_neg_one]; norm_num, Real.rpow_neg_one]
  ring

/-- **Square-root concave conjugate at `t = 0`**: `(√·)^⊕(0) = ⊥`. -/
theorem concaveConj_sqrt_zero :
    concaveConj (fun s : ℝ ↦ (Real.sqrt s : EReal)) 0 = ⊥ := by
  rw [concaveConj_congr (ψ₂ := fun s : ℝ ↦ ((s ^ (1 / 2 : ℝ) : ℝ) : EReal))
    fun s _ ↦ by rw [Real.sqrt_eq_rpow]]
  exact concaveConj_rpow_zero (by norm_num)

/-- **Square-root dual representation**: for all `s ≥ 0`,
`√s = ⨅ t ∈ Ioi (0 : ℝ), (s * t + 1 / (4 * t))`. -/
theorem sqrt_eq_iInf_Ioi {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s : EReal) = ⨅ t ∈ Ioi (0 : ℝ), (((s * t + 1 / (4 * t) : ℝ) : EReal)) := by
  have hci : IsConcaveIncreasing (fun r : ℝ ↦ (Real.sqrt r : EReal)) :=
    (isConcaveIncreasing_coe_iff Real.sqrt).2
      ⟨Real.strictConcaveOn_sqrt.concaveOn, fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h⟩
  have husc : UpperSemicontinuousOn (fun r : ℝ ↦ (Real.sqrt r : EReal)) (Ici 0) :=
    upperSemicontinuousOn_coe_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn
      Real.continuous_sqrt.continuousWithinAt
  rw [← concaveConj_concaveConj_eq hci husc hs, concaveConj_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun t ht ↦ (iInf_le_of_le t (iInf_le_of_le (le_of_lt ht) le_rfl)).trans ?_
    rw [concaveConj_sqrt_pos ht, ← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 (by linarith)
  · refine le_iInf₂ fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [concaveConj_sqrt_zero, EReal.coe_sub_bot]; exact le_top
    · refine (iInf_le_of_le t (iInf_le_of_le ht_pos le_rfl)).trans ?_
      rw [concaveConj_sqrt_pos ht_pos, ← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 (by linarith)

end Papers.arxiv_2111_06281
