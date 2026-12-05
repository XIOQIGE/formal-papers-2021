module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2101_00748.Defs
public import Papers.arxiv_2101_00748.SphereFourier

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Papers.arxiv_2101_00748.DotProductPaths
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Double-Kernel Cycle Functionals and Fourier Remainder Bounds

Double-kernel cycle functionals (`distDoubleSum`, `prodDoubleSum`), cycle-count double-sum
identities, Fourier remainder bounds (`doubleDistRemA`, `doubleDistRemB`, `doubleDistRemC`), and
distance, dot-product, and concise functional bounds (`arXiv:2101.00748v1`).

## Main declarations

- `Papers.arxiv_2101_00748.distDoubleSum`, `prodDoubleSum`,
  `distCycleCount_add_eq_distDoubleSum`, `prodCycleCount_add_eq_prodDoubleSum`.
- `Papers.arxiv_2101_00748.doubleDistRemA`, `doubleDistRemB`, `doubleDistRemC`,
  `distDoubleSum_eq_main_add_rem`, `doubleDistRemA_norm_le`, `doubleDistRemB_norm_le`,
  `doubleDistRemC_norm_le`.
- `Papers.arxiv_2101_00748.abs_distDoubleSum_sub_le`, `abs_distDoubleSum_sub_le_two`,
  `abs_distDoubleSum_sub_le_gamma`, `abs_prodDoubleSum_sub_le_zpow`, `abs_prodDoubleSum_sub_le`,
  `abs_distDoubleSum_sub_le_concise`, `abs_distDoubleSum_sub_le_concise_two`,
  `abs_prodDoubleSum_sub_le_concise`, `abs_prodDoubleSum_sub_le_concise_two`.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`): Section 3
  (, ,
  , , `main.tex:429-651`).

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2101_00748

section DoubleSums

/-- Distance double-kernel bilinear functional $\mathcal{T}_t^{\mathrm{dist}}(f, g)$. -/
noncomputable def distDoubleSum {F : Type*} [Ring F] [Fintype F] {d : ℕ} (t : F)
    (f g : (Fin d → F) × (Fin d → F) → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ w, f (x, y) * g (z, w) * distKernel t x z * distKernel t y w
theorem distDoubleSum_def {F : Type*} [Ring F] [Fintype F] {d : ℕ} (t : F)
    (f g : (Fin d → F) × (Fin d → F) → ℝ) : distDoubleSum t f g =
    ∑ x, ∑ y, ∑ z, ∑ w, f (x, y) * g (z, w) * distKernel t x z * distKernel t y w := by rfl
@[simp, grind =] theorem distDoubleSum_zero_left {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ) : distDoubleSum t 0 g = 0 := by
  simp [distDoubleSum_def]
@[simp, grind =] theorem distDoubleSum_zero_right {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) × (Fin d → F) → ℝ) : distDoubleSum t f 0 = 0 := by
  simp [distDoubleSum_def]
/-- `distDoubleSum t f g` is nonnegative whenever `f` and `g` are pointwise nonnegative. -/
theorem distDoubleSum_nonneg {F : Type*} [Ring F] [Fintype F] {d : ℕ} (t : F)
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    0 ≤ distDoubleSum t f g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (hf _) (hg _)) (distKernel_nonneg ..)) (distKernel_nonneg ..)

/-- Dot-product double-kernel bilinear functional $\mathcal{T}_t^{\mathrm{prod}}(f, g)$. -/
noncomputable def prodDoubleSum {F : Type*} [Semiring F] [Fintype F] {d : ℕ} (t : F)
    (f g : (Fin d → F) × (Fin d → F) → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ w, f (x, y) * g (z, w) * prodKernel t x z * prodKernel t y w
theorem prodDoubleSum_def {F : Type*} [Semiring F] [Fintype F] {d : ℕ} (t : F)
    (f g : (Fin d → F) × (Fin d → F) → ℝ) : prodDoubleSum t f g =
    ∑ x, ∑ y, ∑ z, ∑ w, f (x, y) * g (z, w) * prodKernel t x z * prodKernel t y w := by rfl
@[simp, grind =] theorem prodDoubleSum_zero_left {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ) : prodDoubleSum t 0 g = 0 := by
  simp [prodDoubleSum_def]
@[simp, grind =] theorem prodDoubleSum_zero_right {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) × (Fin d → F) → ℝ) : prodDoubleSum t f 0 = 0 := by
  simp [prodDoubleSum_def]
/-- `prodDoubleSum t f g` is nonnegative whenever `f` and `g` are pointwise nonnegative. -/
theorem prodDoubleSum_nonneg {F : Type*} [Semiring F] [Fintype F] {d : ℕ} (t : F)
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    0 ≤ prodDoubleSum t f g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (hf _) (hg _)) (prodKernel_nonneg ..)) (prodKernel_nonneg ..)

private def isPathRel {α : Type*} (E : Finset α) (R : α → α → Prop) (k : ℕ)
    (u : Fin (k + 1) → α) : Prop := (∀ i, u i ∈ E) ∧ ∀ i : Fin k, R (u i.castSucc) (u i.succ)

private lemma cycSucc_mk_lt {n m : ℕ} (hm : m + 1 < n) :
    cycSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ := Fin.ext (val_cycSucc_of_lt hm)

private def cycleSplitEquiv {α : Type*} (E : Finset α) (R : α → α → Prop) (a b : ℕ) :
    {c : Fin (a + b + 2) → α // (∀ k, c k ∈ E) ∧ ∀ k, R (c k) (c (cycSucc k))} ≃
      {p : (Fin (a + 1) → α) × (Fin (b + 1) → α) // isPathRel E R a p.1 ∧
        isPathRel E R b p.2 ∧ R (p.1 (Fin.last a)) (p.2 0) ∧ R (p.2 (Fin.last b)) (p.1 0)} where
  toFun c := ⟨(fun i ↦ c.1 ⟨i.1, by omega⟩, fun j ↦ c.1 ⟨a + 1 + j.1, by omega⟩),
    ⟨⟨fun _ ↦ c.2.1 _, fun i ↦ by have h := c.2.2 ⟨i.1, by omega⟩; rwa [cycSucc_mk_lt _] at h⟩,
     ⟨fun _ ↦ c.2.1 _, fun j ↦ by
       have h := c.2.2 ⟨a + 1 + j.1, by omega⟩; rwa [cycSucc_mk_lt _] at h⟩,
     by have h := c.2.2 ⟨a, by omega⟩; rwa [cycSucc_mk_lt _] at h,
     by have h := c.2.2 ⟨a + b + 1, by omega⟩
        rw [show cycSucc (⟨a + b + 1, by omega⟩ : Fin (a + b + 2)) = ⟨0, by omega⟩ from
          Fin.ext (val_cycSucc_of_eq rfl), show (⟨a + b + 1, by omega⟩ : Fin (a + b + 2)) =
          ⟨a + 1 + (Fin.last b).1, by omega⟩ from Fin.ext (by dsimp; omega)] at h; exact h⟩⟩
  invFun p := ⟨fun k ↦ if h : k.1 < a + 1 then p.1.1 ⟨k.1, h⟩ else p.1.2 ⟨k.1 - (a + 1), by omega⟩,
    ⟨fun k ↦ by dsimp only; split_ifs; exacts [p.2.1.1 _, p.2.2.1.1 _], fun k ↦ by
      dsimp only; split_ifs with h1 h2 h2
      · have hc : (cycSucc k).1 = k.1 + 1 := val_cycSucc_of_lt (by omega)
        exact (Fin.ext hc : (⟨(cycSucc k).1, h2⟩ : Fin (a + 1)) =
          (⟨k.1, by omega⟩ : Fin a).succ) ▸ p.2.1.2 ⟨k.1, by omega⟩
      · have hk2 : k.1 = a := by have := val_cycSucc_of_lt (by omega : k.1 + 1 < a + b + 2); omega
        have hc : (cycSucc k).1 = a + 1 := by rw [val_cycSucc_of_lt (by omega), hk2]
        rw [show (⟨k.1, h1⟩ : Fin (a + 1)) = Fin.last a from Fin.ext hk2, show
          (⟨(cycSucc k).1 - (a + 1), _⟩ : Fin (b + 1)) = 0 from Fin.ext (by dsimp; omega)]
        exact p.2.2.2.1
      · have hk3 : k.1 + 1 = a + b + 2 := by
          by_contra hlt; have := val_cycSucc_of_lt (by omega : k.1 + 1 < a + b + 2); omega
        have hc : (cycSucc k).1 = 0 := val_cycSucc_of_eq hk3
        rw [show (⟨k.1 - (a + 1), _⟩ : Fin (b + 1)) = Fin.last b from Fin.ext (by dsimp; omega),
          show (⟨(cycSucc k).1, h2⟩ : Fin (a + 1)) = 0 from Fin.ext hc]; exact p.2.2.2.2
      · have hk3 : k.1 + 1 < a + b + 2 := by
          by_contra hge; have := val_cycSucc_of_eq (by omega : k.1 + 1 = a + b + 2); omega
        have hc : (cycSucc k).1 = k.1 + 1 := val_cycSucc_of_lt hk3
        let j : Fin b := ⟨k.1 - (a + 1), by omega⟩
        exact (Fin.ext (by dsimp [j]; omega) : (⟨(cycSucc k).1 - (a + 1), _⟩ : Fin (b + 1)) =
          j.succ) ▸ p.2.2.1.2 j⟩⟩
  left_inv c := Subtype.ext (funext fun k ↦ by
    dsimp only; split_ifs; exacts [rfl, congrArg c.1 (Fin.ext (by dsimp; omega))])
  right_inv p := Subtype.ext (Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun j ↦ by
    dsimp only; split_ifs with h
    exacts [absurd h (by omega), congrArg p.1.2 (Fin.ext (by dsimp; omega))]))

private lemma ncard_cycle_eq_sum_pinned {α : Type*} [Fintype α] (E : Finset α)
    (R : α → α → Prop) (K : α → α → ℝ) (h1 : ∀ u v, R u v → K u v = 1)
    (h0 : ∀ u v, ¬R u v → K u v = 0) (a b : ℕ) :
    ({c : Fin (a + b + 2) → α | (∀ k, c k ∈ E) ∧ ∀ k, R (c k) (c (cycSucc k))}.ncard : ℝ) =
      ∑ x : α, ∑ y : α, ∑ z : α, ∑ w : α,
        ({u : Fin (a + 1) → α | isPathRel E R a u ∧ u 0 = x ∧ u (Fin.last a) = y}.ncard : ℝ) *
          ({v : Fin (b + 1) → α | isPathRel E R b v ∧ v 0 = w ∧ v (Fin.last b) = z}.ncard : ℝ) *
          K z x * K y w := by
  classical
  rw [Set.ncard_ofPred, Nat.card_congr (cycleSplitEquiv E R a b), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  let T := Finset.univ.filter fun p : (Fin (a + 1) → α) × (Fin (b + 1) → α) ↦ isPathRel E R a p.1
    ∧ isPathRel E R b p.2 ∧ R (p.1 (Fin.last a)) (p.2 0) ∧ R (p.2 (Fin.last b)) (p.1 0)
  let ep : (Fin (a + 1) → α) × (Fin (b + 1) → α) → α × α × α × α :=
    fun p ↦ (p.1 0, p.1 (Fin.last a), p.2 (Fin.last b), p.2 0)
  change (T.card : ℝ) = _
  rw [Finset.card_eq_sum_card_fiberwise (f := ep) (s := T) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((T.filter fun p ↦ ep p = (x, y, z, w)).card : ℝ) = _
  by_cases hR : R z x ∧ R y w
  · rw [show T.filter (fun p ↦ ep p = (x, y, z, w)) = (Finset.univ.filter fun u : Fin (a + 1) → α ↦
        isPathRel E R a u ∧ u 0 = x ∧ u (Fin.last a) = y) ×ˢ (Finset.univ.filter fun v :
        Fin (b + 1) → α ↦ isPathRel E R b v ∧ v 0 = w ∧ v (Fin.last b) = z) from by
        ext ⟨u, v⟩; simp only [T, ep, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, hv, _⟩, h1', h2', h3', h4'⟩ ↦ ⟨⟨hu, h1', h2'⟩, ⟨hv, h4', h3'⟩⟩,
          fun ⟨⟨hu, h1', h2'⟩, ⟨hv, h4', h3'⟩⟩ ↦ ⟨⟨hu, hv, by simpa [h2', h4'] using hR.2,
            by simpa [h3', h1'] using hR.1⟩, h1', h2', h3', h4'⟩⟩,
      Finset.card_product, Nat.cast_mul, h1 z x hR.1, h1 y w hR.2, mul_one, mul_one]
  · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ hp ↦ by
      simp only [T, ep, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
      exact hR ⟨by simpa [hp.2.2.2.1, hp.2.1] using hp.1.2.2.2,
        by simpa [hp.2.2.1, hp.2.2.2.2] using hp.1.2.2.1⟩), Nat.cast_zero]
    rcases not_and_or.mp hR with h | h <;> simp [h0 _ _ h]

/-- Cycle-count double-sum identity for distance cycles of length `a + b + 2`. -/
theorem distCycleCount_add_eq_distDoubleSum {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (a b : ℕ) : (distCycleCount E t (a + b + 2) : ℝ) =
      distDoubleSum t (Function.uncurry (distPinnedPathCount E t a))
        (Function.uncurry (distPinnedPathCount E t b)) := by
  rw [distCycleCount_def, distDoubleSum_def]; simp_rw [isDistCycleTuple_def]
  rw [ncard_cycle_eq_sum_pinned E (fun u v ↦ sqDist u v = t) (distKernel t)
    (fun _ _ ↦ distKernel_of_eq) (fun _ _ ↦ distKernel_of_ne) a b]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.uncurry_apply_pair]; rw [distPinnedPathCount_comm E t b z w,
    distPinnedPathCount_def, distPinnedPathCount_def, distKernel_comm t z x]
  simp_rw [isDistPathTuple_def, isPathRel]

/-- Cycle-count double-sum identity for dot-product cycles of length `a + b + 2`. -/
theorem prodCycleCount_add_eq_prodDoubleSum {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (a b : ℕ) : (prodCycleCount E t (a + b + 2) : ℝ) =
      prodDoubleSum t (Function.uncurry (prodPinnedPathCount E t a))
        (Function.uncurry (prodPinnedPathCount E t b)) := by
  rw [prodCycleCount_def, prodDoubleSum_def]; simp_rw [isProdCycleTuple_def]
  rw [ncard_cycle_eq_sum_pinned E (fun u v ↦ u ⬝ᵥ v = t) (prodKernel t)
    (fun _ _ ↦ prodKernel_of_eq) (fun _ _ ↦ prodKernel_of_ne) a b]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.uncurry_apply_pair]; rw [prodPinnedPathCount_comm E t b z w,
    prodPinnedPathCount_def, prodPinnedPathCount_def, prodKernel_comm t z x]
  simp_rw [isProdPathTuple_def, isPathRel]

end DoubleSums

section FourierRemainder

/-- Nonzero-frequency double remainder term $R_A$ ($m \ne 0, \ell \ne 0$) in `distDoubleSum`. -/
noncomputable def doubleDistRemA {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : ℂ :=
  (Fintype.card F : ℂ) ^ (4 * d) * ∑ m, Set.indicator {m | m ≠ 0} (fun m ↦ ∑ ℓ,
    Set.indicator {ℓ | ℓ ≠ 0} (fun ℓ ↦ ffDFT ψ (sphereIndicator F d t) m *
      ffDFT ψ (sphereIndicator F d t) ℓ * star (ffDFT2 ψ f m ℓ) * ffDFT2 ψ g m ℓ) ℓ) m
theorem doubleDistRemA_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (ψ : AddChar F ℂ)
    (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : doubleDistRemA ψ t f g =
    (Fintype.card F : ℂ) ^ (4 * d) * ∑ m, Set.indicator {m | m ≠ 0} (fun m ↦ ∑ ℓ,
      Set.indicator {ℓ | ℓ ≠ 0} (fun ℓ ↦ ffDFT ψ (sphereIndicator F d t) m *
        ffDFT ψ (sphereIndicator F d t) ℓ * star (ffDFT2 ψ f m ℓ) *
          ffDFT2 ψ g m ℓ) ℓ) m := by rfl

/-- Mixed Fourier remainder term $R_B$ ($m \ne 0, \ell = 0$) in `distDoubleSum`. -/
noncomputable def doubleDistRemB {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : ℂ :=
  (Fintype.card F : ℂ) ^ (4 * d) * ∑ m, Set.indicator {m | m ≠ 0} (fun m ↦
    ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) 0 *
      star (ffDFT2 ψ f m 0) * ffDFT2 ψ g m 0) m
theorem doubleDistRemB_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (ψ : AddChar F ℂ)
    (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : doubleDistRemB ψ t f g =
    (Fintype.card F : ℂ) ^ (4 * d) * ∑ m, Set.indicator {m | m ≠ 0} (fun m ↦
      ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) 0 *
        star (ffDFT2 ψ f m 0) * ffDFT2 ψ g m 0) m := by rfl

/-- Mixed Fourier remainder term $R_C$ ($m = 0, \ell \ne 0$) in `distDoubleSum`. -/
noncomputable def doubleDistRemC {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : ℂ :=
  (Fintype.card F : ℂ) ^ (4 * d) * ∑ ℓ, Set.indicator {ℓ | ℓ ≠ 0} (fun ℓ ↦
    ffDFT ψ (sphereIndicator F d t) 0 * ffDFT ψ (sphereIndicator F d t) ℓ *
      star (ffDFT2 ψ f 0 ℓ) * ffDFT2 ψ g 0 ℓ) ℓ
theorem doubleDistRemC_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ} (ψ : AddChar F ℂ)
    (t : F) (f g : (Fin d → F) × (Fin d → F) → ℝ) : doubleDistRemC ψ t f g =
    (Fintype.card F : ℂ) ^ (4 * d) * ∑ ℓ, Set.indicator {ℓ | ℓ ≠ 0} (fun ℓ ↦
      ffDFT ψ (sphereIndicator F d t) 0 * ffDFT ψ (sphereIndicator F d t) ℓ *
        star (ffDFT2 ψ f 0 ℓ) * ffDFT2 ψ g 0 ℓ) ℓ := by rfl

@[simp, grind =] theorem doubleDistRemA_zero_left {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemA ψ t 0 g = 0 := by simp [doubleDistRemA_def, ffDFT2_def]
@[simp, grind =] theorem doubleDistRemA_zero_right {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemA ψ t f 0 = 0 := by simp [doubleDistRemA_def, ffDFT2_def]
@[simp, grind =] theorem doubleDistRemB_zero_left {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemB ψ t 0 g = 0 := by simp [doubleDistRemB_def, ffDFT2_def]
@[simp, grind =] theorem doubleDistRemB_zero_right {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemB ψ t f 0 = 0 := by simp [doubleDistRemB_def, ffDFT2_def]
@[simp, grind =] theorem doubleDistRemC_zero_left {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemC ψ t 0 g = 0 := by simp [doubleDistRemC_def, ffDFT2_def]
@[simp, grind =] theorem doubleDistRemC_zero_right {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (ψ : AddChar F ℂ) (t : F) (f : (Fin d → F) × (Fin d → F) → ℝ) :
    doubleDistRemC ψ t f 0 = 0 := by simp [doubleDistRemC_def, ffDFT2_def]

private lemma sum_indicator_ne_zero_eq_sum_erase {α M : Type*} [Fintype α] [DecidableEq α]
    [Zero α] [AddCommMonoid M] (h : α → M) :
    (∑ m : α, Set.indicator {m : α | m ≠ 0} h m) = ∑ m ∈ Finset.univ.erase (0 : α), h m := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : α)),
    Set.indicator_of_notMem (by simp), zero_add]
  exact Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem (Finset.mem_erase.mp hm).1 _

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  refine (le_abs_self _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq s a b

private lemma norm_sum_subset_mul_le {ι : Type*} [Fintype ι] (s : Finset ι) (T : ι → ℂ)
    (na nb : ι → ℝ) (c ca cb la lb : ℝ) (hc : 0 ≤ c) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hna : ∀ i, 0 ≤ na i) (hnb : ∀ i, 0 ≤ nb i)
    (hterm : ∀ i ∈ s, ‖T i‖ ≤ c * (na i * nb i))
    (ha : ∑ i, na i ^ 2 = ca * la ^ 2) (hb : ∑ i, nb i ^ 2 = cb * lb ^ 2) :
    ‖∑ i ∈ s, T i‖ ≤ c * ((Real.sqrt ca * la) * (Real.sqrt cb * lb)) := by
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ na nb
  rw [ha, hb, Real.sqrt_mul hca, Real.sqrt_mul hcb, Real.sqrt_sq hla, Real.sqrt_sq hlb] at hcs
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_); rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun i _ _ ↦ mul_nonneg (hna i) (hnb i)).trans hcs) hc

/-- Fourier decomposition of `distDoubleSum t f g` into the zero-frequency term plus
`doubleDistRemA`, `doubleDistRemB`, and `doubleDistRemC`. -/
theorem distDoubleSum_eq_main_add_rem {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F)
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    (distDoubleSum t f g : ℂ) =
      (((Fintype.card F : ℝ) ^ (-(2 * (d : ℤ))) * ((sphereSet F d t).ncard : ℝ) ^ 2 *
          l1Norm f * l1Norm g : ℝ) : ℂ) +
        doubleDistRemA ψ t f g + doubleDistRemB ψ t f g + doubleDistRemC ψ t f g := by
  classical
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let T : (Fin d → F) → (Fin d → F) → ℂ := fun m ℓ ↦ ffDFT ψ (sphereIndicator F d t) m *
    ffDFT ψ (sphereIndicator F d t) ℓ * star (ffDFT2 ψ f m ℓ) * ffDFT2 ψ g m ℓ
  let U0 : Finset (Fin d → F) := Finset.univ.erase 0
  have hexp : (distDoubleSum t f g : ℂ) = (Fintype.card F : ℂ) ^ (4 * d) * ∑ m, ∑ ℓ, T m ℓ := by
    rw [← sum_double_distKernel_eq_ffDFT2 hψ t f g, distDoubleSum_def]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [distKernel_comm t _ w]
  have hsplit : (∑ m, ∑ ℓ, T m ℓ) =
      T 0 0 + (∑ m ∈ U0, ∑ ℓ ∈ U0, T m ℓ) + (∑ m ∈ U0, T m 0) + ∑ ℓ ∈ U0, T 0 ℓ := by
    simp_rw [← Finset.add_sum_erase Finset.univ (T _) (Finset.mem_univ (0 : Fin d → F))]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d → F)),
      Finset.sum_add_distrib]; ring
  have hm0 : (Fintype.card F : ℂ) ^ (4 * d) * T 0 0 = (((Fintype.card F : ℝ) ^ (-(2 * (d : ℤ))) *
      ((sphereSet F d t).ncard : ℝ) ^ 2 * l1Norm f * l1Norm g : ℝ) : ℂ) := by
    simp only [T]; rw [ffDFT_sphereIndicator_zero, ffDFT2_zero_zero_eq_of_nonneg ψ hf,
      ffDFT2_zero_zero_eq_of_nonneg ψ hg, star_mul', star_inv₀, star_pow, star_natCast,
      RCLike.star_def, Complex.conj_ofReal]; push_cast
    rw [show -(2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      show 4 * d = 2 * d + (d + d) by omega, pow_add, pow_add]; field_simp
  rw [hexp, hsplit, mul_add, mul_add, mul_add, hm0, doubleDistRemA_def, doubleDistRemB_def,
    doubleDistRemC_def]; simp_rw [sum_indicator_ne_zero_eq_sum_erase]; rfl

/-- Norm bound $|R_A| \le 4 |F|^{d - 1} \|f\|_{\ell^2} \|g\|_{\ell^2}$ for `doubleDistRemA`. -/
theorem doubleDistRemA_norm_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} {t : F} (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hd : 1 ≤ d)
    (ht : t ≠ 0) (f g : (Fin d → F) × (Fin d → F) → ℝ) :
    ‖doubleDistRemA ψ t f g‖ ≤ 4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g := by
  classical
  set q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let U0 : Finset (Fin d → F) := Finset.univ.erase 0
  let T : (Fin d → F) × (Fin d → F) → ℂ := fun p ↦ ffDFT ψ (sphereIndicator F d t) p.1 *
    ffDFT ψ (sphereIndicator F d t) p.2 * star (ffDFT2 ψ f p.1 p.2) * ffDFT2 ψ g p.1 p.2
  rw [doubleDistRemA_def, sum_indicator_ne_zero_eq_sum_erase]
  simp_rw [sum_indicator_ne_zero_eq_sum_erase, norm_mul, norm_pow, Complex.norm_natCast]
  rw [← Finset.sum_product' (s := U0) (t := U0)]
  have hterm : ∀ p ∈ U0 ×ˢ U0, ‖T p‖ ≤
      4 * q ^ (-((d : ℝ) + 1)) * (‖ffDFT2 ψ f p.1 p.2‖ * ‖ffDFT2 ψ g p.1 p.2‖) := fun p hp ↦ by
    have hm := norm_ffDFT_sphereIndicator_le hchar hψ ht
      (Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1)
    have hℓ := norm_ffDFT_sphereIndicator_le hchar hψ ht
      (Finset.ne_of_mem_erase (Finset.mem_product.mp hp).2)
    have hmul := mul_le_mul hm hℓ (norm_nonneg _) (by positivity)
    rw [mul_mul_mul_comm, show (2 : ℝ) * 2 = 4 by norm_num, ← Real.rpow_add hq_pos,
      show -(((d : ℝ) + 1) / 2) + -(((d : ℝ) + 1) / 2) = -((d : ℝ) + 1) by ring] at hmul
    dsimp only [T]; simp only [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  have hsum := norm_sum_subset_mul_le (U0 ×ˢ U0) T (fun p ↦ ‖ffDFT2 ψ f p.1 p.2‖)
    (fun p ↦ ‖ffDFT2 ψ g p.1 p.2‖) (4 * q ^ (-((d : ℝ) + 1))) ((q ^ (2 * d))⁻¹) ((q ^ (2 * d))⁻¹)
    (l2Norm f) (l2Norm g) (by positivity) (by positivity) (by positivity) (l2Norm_nonneg f)
    (l2Norm_nonneg g) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hterm
    (by simp_rw [Fintype.sum_prod_type]; exact sum_norm_ffDFT2_sq hψ f)
    (by simp_rw [Fintype.sum_prod_type]; exact sum_norm_ffDFT2_sq hψ g)
  have hq_exp : q ^ (4 * d) * (4 * q ^ (-((d : ℝ) + 1))) *
      (Real.sqrt ((q ^ (2 * d))⁻¹) * Real.sqrt ((q ^ (2 * d))⁻¹)) = 4 * q ^ (d - 1) := by
    rw [Real.mul_self_sqrt (by positivity), show q ^ (4 * d) * (4 * q ^ (-((d : ℝ) + 1))) *
        (q ^ (2 * d))⁻¹ = 4 * (q ^ (4 * d) * q ^ (-((d : ℝ) + 1)) * (q ^ (2 * d))⁻¹) by ring,
      ← Real.rpow_natCast q (4 * d), ← Real.rpow_natCast q (2 * d), ← Real.rpow_neg hq_pos.le,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_natCast, Nat.cast_sub hd]
    congr 2; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [← hq_exp]; ring)

private lemma doubleDistRem_marginal_norm_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} {t : F} (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hd : 1 ≤ d)
    (ht : t ≠ 0) (u v : (Fin d → F) → ℝ) :
    (Fintype.card F : ℝ) ^ (4 * d) * ‖∑ m : Fin d → F, Set.indicator {m | m ≠ 0} (fun m ↦
      ffDFT ψ (sphereIndicator F d t) m * ffDFT ψ (sphereIndicator F d t) 0 *
        star (((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ u m) *
        (((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ v m)) m‖ ≤
      4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) * l2Norm u * l2Norm v := by
  classical
  set q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let U0 : Finset (Fin d → F) := Finset.univ.erase 0
  let T : (Fin d → F) → ℂ := fun m ↦ ffDFT ψ (sphereIndicator F d t) m *
    ffDFT ψ (sphereIndicator F d t) 0 * star (((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ u m) *
    (((Fintype.card F : ℂ) ^ d)⁻¹ * ffDFT ψ v m)
  rw [sum_indicator_ne_zero_eq_sum_erase]
  have hS0 : ‖ffDFT ψ (sphereIndicator F d t) 0‖ ≤ (q ^ d)⁻¹ * (2 * q ^ (d - 1)) := by
    rw [norm_ffDFT_sphereIndicator_zero, zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_left (ncard_sphereSet_le hchar hd ht) (by positivity)
  let C : ℝ := 2 * q ^ (-(((d : ℝ) + 1) / 2)) * ((q ^ d)⁻¹ * (2 * q ^ (d - 1))) *
    ((q ^ d)⁻¹ * (q ^ d)⁻¹)
  have hterm : ∀ m ∈ U0, ‖T m‖ ≤ C * (‖ffDFT ψ u m‖ * ‖ffDFT ψ v m‖) := fun m hm ↦ by
    have hdm := norm_ffDFT_sphereIndicator_le hchar hψ ht (Finset.mem_erase.mp hm).1
    dsimp only [T, C]; simp only [norm_mul, norm_star, norm_inv, norm_pow, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hdm hS0 (norm_nonneg _) (by positivity)) (by positivity))
      (by positivity)).trans_eq (by ring)
  have hsum := norm_sum_subset_mul_le U0 T (fun m ↦ ‖ffDFT ψ u m‖) (fun m ↦ ‖ffDFT ψ v m‖) C
    ((q ^ d)⁻¹) ((q ^ d)⁻¹) (l2Norm u) (l2Norm v) (by positivity) (by positivity) (by positivity)
    (l2Norm_nonneg u) (l2Norm_nonneg v) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hterm
    (sum_norm_ffDFT_sq hψ u) (sum_norm_ffDFT_sq hψ v)
  have hq_exp : q ^ (4 * d) * C * (Real.sqrt ((q ^ d)⁻¹) * Real.sqrt ((q ^ d)⁻¹)) =
      4 * q ^ (((d : ℝ) - 3) / 2) := by
    have hc : q ^ (4 * d) * (q ^ d)⁻¹ * (q ^ d)⁻¹ * (q ^ d)⁻¹ * (q ^ d)⁻¹ = 1 := by
      rw [show 4 * d = d + d + d + d by omega, pow_add, pow_add, pow_add]; field_simp
    dsimp only [C]; rw [Real.mul_self_sqrt (by positivity), show q ^ (4 * d) * (2 * q ^ (-(((d : ℝ)
        + 1) / 2)) * ((q ^ d)⁻¹ * (2 * q ^ (d - 1))) * ((q ^ d)⁻¹ * (q ^ d)⁻¹)) * (q ^ d)⁻¹ =
      4 * (q ^ (4 * d) * (q ^ d)⁻¹ * (q ^ d)⁻¹ * (q ^ d)⁻¹ * (q ^ d)⁻¹) * (q ^ (d - 1) *
        q ^ (-(((d : ℝ) + 1) / 2))) by ring, hc, mul_one, ← Real.rpow_natCast, Nat.cast_sub hd,
      ← Real.rpow_add hq_pos]; congr 2; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [← hq_exp]; ring)

/-- Norm bound $|R_B| \le 4 |F|^{(d - 3)/2} \|F\|_{\ell^2} \|G\|_{\ell^2}$ for
`doubleDistRemB`. -/
theorem doubleDistRemB_norm_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} {t : F} (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hd : 1 ≤ d)
    (ht : t ≠ 0) (f g : (Fin d → F) × (Fin d → F) → ℝ) :
    ‖doubleDistRemB ψ t f g‖ ≤ 4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
        l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) := by
  rw [doubleDistRemB_def, norm_mul, norm_pow, Complex.norm_natCast]
  simp_rw [ffDFT2_zero_right]; exact doubleDistRem_marginal_norm_le hchar hψ hd ht _ _

/-- Norm bound $|R_C| \le 4 |F|^{(d - 3)/2} \|F'\|_{\ell^2} \|G'\|_{\ell^2}$ for
`doubleDistRemC`. -/
theorem doubleDistRemC_norm_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} {t : F} (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hd : 1 ≤ d)
    (ht : t ≠ 0) (f g : (Fin d → F) × (Fin d → F) → ℝ) :
    ‖doubleDistRemC ψ t f g‖ ≤ 4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
        l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w)) := by
  rw [doubleDistRemC_def, norm_mul, norm_pow, Complex.norm_natCast]
  simp_rw [ffDFT2_zero_left, mul_comm (ffDFT ψ (sphereIndicator F d t) 0)]
  exact doubleDistRem_marginal_norm_le hchar hψ hd ht _ _

end FourierRemainder

section FunctionalTheorems

private lemma distDoubleSum_split_bound {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hchar : ringChar F ≠ 2) (hd : 1 ≤ d) (ht : t ≠ 0)
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      (Fintype.card F : ℝ) ^ (-(2 * (d : ℤ))) *
          |((sphereSet F d t).ncard : ℝ) ^ 2 - (Fintype.card F : ℝ) ^ (2 * d - 2)| *
          l1Norm f * l1Norm g + 4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  let ψ := AddChar.FiniteField.stdAddChar F; have hψ := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pow : q ^ (-(2 * (d : ℤ))) * q ^ (2 * d - 2) = q ^ (-2 : ℤ) := by
    rw [← zpow_natCast q (2 * d - 2), ← zpow_add₀ hq_pos.ne', Nat.cast_sub (by omega : 2 ≤ 2 * d)]
    congr 1; push_cast; ring
  set M0 : ℝ := q ^ (-(2 * (d : ℤ))) *
    (((sphereSet F d t).ncard : ℝ) ^ 2 - q ^ (2 * d - 2)) * l1Norm f * l1Norm g
  have hdiffC : ((distDoubleSum t f g - q ^ (-2 : ℤ) * l1Norm f * l1Norm g : ℝ) : ℂ) =
      (M0 : ℂ) + doubleDistRemA ψ t f g + doubleDistRemB ψ t f g + doubleDistRemC ψ t f g := by
    rw [Complex.ofReal_sub, distDoubleSum_eq_main_add_rem hψ t hf hg]
    have hmain : (((q ^ (-(2 * (d : ℤ))) * ((sphereSet F d t).ncard : ℝ) ^ 2 *
          l1Norm f * l1Norm g : ℝ) : ℂ)) - (((q ^ (-2 : ℤ) * l1Norm f * l1Norm g : ℝ) : ℂ)) =
        (M0 : ℂ) := by dsimp only [M0]; rw [← Complex.ofReal_sub, ← hq_pow]; congr 1; ring
    dsimp only [q] at hmain; rw [add_sub_right_comm, add_sub_right_comm, add_sub_right_comm, hmain]
  have hM0_abs : |M0| = q ^ (-(2 * (d : ℤ))) *
      |((sphereSet F d t).ncard : ℝ) ^ 2 - q ^ (2 * d - 2)| * l1Norm f * l1Norm g := by
    dsimp only [M0]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (l1Norm_nonneg f), abs_of_nonneg (l1Norm_nonneg g)]
  have hnorm_split : |distDoubleSum t f g - q ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      |M0| + ‖doubleDistRemA ψ t f g‖ + ‖doubleDistRemB ψ t f g‖ + ‖doubleDistRemC ψ t f g‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC, ← Real.norm_eq_abs M0,
      ← Complex.norm_real M0]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  dsimp only [q] at hnorm_split hM0_abs; linarith [doubleDistRemA_norm_le hchar hψ hd ht f g,
    doubleDistRemB_norm_le hchar hψ hd ht f g, doubleDistRemC_norm_le hchar hψ hd ht f g]

/-- Distance double-kernel functional bound in odd characteristic for `2 ≤ d` and `t ≠ 0`. -/
theorem abs_distDoubleSum_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) + 2) / 2)) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_exp : (Fintype.card F : ℝ) ^ (-(2 * (d : ℤ))) *
      (3 * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 2) / 2)) =
      3 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_intCast (Fintype.card F : ℝ) (-(2 * (d : ℤ)))]
    push_cast; rw [mul_left_comm, ← Real.rpow_add hq_pos]; congr 2; ring
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (abs_sq_ncard_sphereSet_sub_le hchar hd ht) (by positivity)).trans_eq hq_exp)
    (l1Norm_nonneg f)) (l1Norm_nonneg g)
  linarith [distDoubleSum_split_bound hchar (by omega : 1 ≤ d) ht hf hg]

/-- Sharp `d = 2` distance double-kernel functional bound in odd characteristic for `t ≠ 0`. -/
theorem abs_distDoubleSum_sub_le_two {F : Type*} [Field F] [Fintype F] {t : F}
    {f g : (Fin 2 → F) × (Fin 2 → F) → ℝ} (hchar : ringChar F ≠ 2) (ht : t ≠ 0)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (-3 : ℤ) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (-(1 / 2 : ℝ)) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit := distDoubleSum_split_bound (d := 2) hchar (by decide : 1 ≤ 2) ht hf hg
  have hq_exp : (Fintype.card F : ℝ) ^ (-4 : ℤ) * (3 * (Fintype.card F : ℝ)) =
      3 * (Fintype.card F : ℝ) ^ (-3 : ℤ) := by
    rw [mul_left_comm, ← zpow_add_one₀ hq_pos.ne']; norm_num
  rw [show (-(2 * ((2 : ℕ) : ℤ))) = (-4 : ℤ) by norm_num, show 2 * 2 - 2 = 2 from rfl,
    show (2 - 1 : ℕ) = 1 from rfl, pow_one,
    show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num] at hsplit
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (abs_sq_ncard_sphereSet_two_sub_le hchar ht) (by positivity)).trans_eq hq_exp)
    (l1Norm_nonneg f)) (l1Norm_nonneg g)]

/-- Unified distance double-kernel functional bound using `gammaExp d` for `2 ≤ d` and `t ≠ 0`. -/
theorem abs_distDoubleSum_sub_le_gamma {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (gammaExp d - 2) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  by_cases hd2 : d = 2
  · subst hd2; rw [show gammaExp 2 - 2 = ((-3 : ℤ) : ℝ) by rw [gammaExp_two]; norm_num,
      Real.rpow_intCast, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
      show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num]
    exact abs_distDoubleSum_sub_le_two hchar ht hf hg
  · rw [show gammaExp d - 2 = -(((d : ℝ) + 2) / 2) by rw [gammaExp_of_ne_two hd2]; ring]
    exact abs_distDoubleSum_sub_le hchar hd ht hf hg

private lemma prodKernel_eq_char_sum_local {F : Type*} [Field F] [Fintype F] {d : ℕ} (t : F)
    (x y : Fin d → F) : (prodKernel t x y : ℂ) = (Fintype.card F : ℂ)⁻¹ *
      ∑ α : F, AddChar.FiniteField.stdAddChar F (α * (x ⬝ᵥ y - t)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hxy : x ⬝ᵥ y = t
  · rw [prodKernel_of_eq hxy, Complex.ofReal_one, sub_eq_zero.mpr hxy]; simp [hq]
  · rw [prodKernel_of_ne hxy, Complex.ofReal_zero, show (∑ α : F, AddChar.FiniteField.stdAddChar F
      (α * (x ⬝ᵥ y - t))) = 0 by simpa only [AddChar.mulShift_apply, mul_comm (x ⬝ᵥ y - t)] using
        AddChar.sum_eq_zero_of_ne_one ((AddChar.FiniteField.isPrimitive_stdAddChar F)
          (sub_ne_zero.mpr hxy)), mul_zero]

private lemma prod_bilinear_dilation_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (g : (Fin d → F) × (Fin d → F) → ℝ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ z : Fin d → F, ∑ w : Fin d → F, g (z, w) * g (a • z, b • w) ≤ l2Norm g ^ 2 := by
  have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ((Fin d → F) × (Fin d → F)))
    g (fun p ↦ g (a • p.1, b • p.2))
  let e : ((Fin d → F) × (Fin d → F)) ≃ ((Fin d → F) × (Fin d → F)) :=
    { toFun := fun p ↦ (a • p.1, b • p.2), invFun := fun p ↦ (a⁻¹ • p.1, b⁻¹ • p.2)
      left_inv := fun p ↦ Prod.ext (inv_smul_smul₀ ha p.1) (inv_smul_smul₀ hb p.2)
      right_inv := fun p ↦ Prod.ext (smul_inv_smul₀ ha p.1) (smul_inv_smul₀ hb p.2) }
  have he : (∑ p : (Fin d → F) × (Fin d → F), g (a • p.1, b • p.2) ^ 2) = ∑ p, g p ^ 2 :=
    e.sum_comp (fun p ↦ g p ^ 2)
  rwa [he, ← sq_l2Norm, Real.sqrt_sq (l2Norm_nonneg g), ← sq, Fintype.sum_prod_type] at hcs

private lemma addChar_dot_sub_mul {F : Type*} [Field F] {d : ℕ} (ψ : AddChar F ℂ)
    (t α α' : F) (u p p' : Fin d → F) : ψ (α * (u ⬝ᵥ p - t)) * ψ (-(α' * (u ⬝ᵥ p' - t))) =
      ψ (t * (α' - α)) * ψ ((α • p - α' • p') ⬝ᵥ u) := by
  rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]; congr 1
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm p u, dotProduct_comm p' u]; ring

private lemma sum_dot_prod_pair_collapse {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : F) (g : (Fin d → F) × (Fin d → F) → ℝ)
    {α α' β β' : F} (hα' : α' ≠ 0) (hβ' : β' ≠ 0) :
    ∑ u : (Fin d → F) × (Fin d → F),
        (∑ p, (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t))) *
        starRingEnd ℂ (∑ p', (g p' : ℂ) * ψ (α' * (u.1 ⬝ᵥ p'.1 - t)) *
          ψ (β' * (u.2 ⬝ᵥ p'.2 - t))) =
      (Fintype.card F : ℂ) ^ (2 * d) * (ψ (t * (α' - α)) * ψ (t * (β' - β)) *
        ∑ p, (g p : ℂ) * (g ((α'⁻¹ * α) • p.1, (β'⁻¹ * β) • p.2) : ℂ)) := by
  classical
  have hchar_pos : 0 < ringChar F := (CharP.char_is_prime F _).pos
  let C := ψ (t * (α' - α)) * ψ (t * (β' - β))
  have hexp (u : (Fin d → F) × (Fin d → F)) :
      (∑ p, (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t))) *
        starRingEnd ℂ (∑ p', (g p' : ℂ) * ψ (α' * (u.1 ⬝ᵥ p'.1 - t)) *
          ψ (β' * (u.2 ⬝ᵥ p'.2 - t))) = ∑ p, ∑ p', (g p : ℂ) * (g p' : ℂ) * C *
        (ψ ((α • p.1 - α' • p'.1) ⬝ᵥ u.1) * ψ ((β • p.2 - β' • p'.2) ⬝ᵥ u.2)) := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, AddChar.starComp_apply hchar_pos,
      AddChar.inv_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [show (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t)) *
        ((g p' : ℂ) * ψ (-(α' * (u.1 ⬝ᵥ p'.1 - t))) * ψ (-(β' * (u.2 ⬝ᵥ p'.2 - t)))) =
      (g p : ℂ) * (g p' : ℂ) * ((ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (-(α' * (u.1 ⬝ᵥ p'.1 - t)))) *
        (ψ (β * (u.2 ⬝ᵥ p.2 - t)) * ψ (-(β' * (u.2 ⬝ᵥ p'.2 - t))))) by ring,
      addChar_dot_sub_mul, addChar_dot_sub_mul]; dsimp only [C]; ring
  have hsmul : ∀ (a a' : F) (_ : a' ≠ 0) (x y : Fin d → F),
      a • x - a' • y = 0 ↔ (a'⁻¹ * a) • x = y := fun a a' ha' x y ↦ sub_eq_zero.trans
    ⟨fun h ↦ by rw [← smul_smul, h, inv_smul_smul₀ ha'],
     fun h ↦ by rw [← h, ← smul_smul, smul_inv_smul₀ ha']⟩
  have houter (p : (Fin d → F) × (Fin d → F)) : (∑ u : (Fin d → F) × (Fin d → F), ∑ p',
      (g p : ℂ) * (g p' : ℂ) * C * (ψ ((α • p.1 - α' • p'.1) ⬝ᵥ u.1) *
        ψ ((β • p.2 - β' • p'.2) ⬝ᵥ u.2))) = (Fintype.card F : ℂ) ^ (2 * d) * C *
      ((g p : ℂ) * (g ((α'⁻¹ * α) • p.1, (β'⁻¹ * β) • p.2) : ℂ)) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have hinner_u : ∀ p' : (Fin d → F) × (Fin d → F),
        (∑ u : (Fin d → F) × (Fin d → F),
          ψ ((α • p.1 - α' • p'.1) ⬝ᵥ u.1) * ψ ((β • p.2 - β' • p'.2) ⬝ᵥ u.2)) =
          ∑ u₁, ∑ u₂, ψ ((α • p.1 - α' • p'.1) ⬝ᵥ u₁) *
            ψ ((β • p.2 - β' • p'.2) ⬝ᵥ u₂) := fun _ ↦ Fintype.sum_prod_type _
    simp_rw [hinner_u]
    have hp' : ∀ p' : (Fin d → F) × (Fin d → F), (∑ u₁, ∑ u₂,
        ψ ((α • p.1 - α' • p'.1) ⬝ᵥ u₁) * ψ ((β • p.2 - β' • p'.2) ⬝ᵥ u₂)) =
        if ((α'⁻¹ * α) • p.1, (β'⁻¹ * β) • p.2) = p' then (Fintype.card F : ℂ) ^ (2 * d) else 0 :=
      fun p' ↦ by
        rw [← Finset.sum_mul_sum, AddChar.sum_apply_dotProduct hψ,
          AddChar.sum_apply_dotProduct hψ, Fintype.card_fin]
        simp_rw [hsmul α α' hα', hsmul β β' hβ']
        by_cases ha : (α'⁻¹ * α) • p.1 = p'.1 <;> by_cases hb : (β'⁻¹ * β) • p.2 = p'.2 <;>
          simp [ha, hb, Prod.ext_iff, ← pow_add, two_mul]
    simp_rw [hp', mul_ite, mul_zero]; rw [Finset.sum_ite_eq Finset.univ
      ((α'⁻¹ * α) • p.1, (β'⁻¹ * β) • p.2), ite_eq_left (Finset.mem_univ _)]; ring
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ ↦ houter p,
    ← Finset.mul_sum]; dsimp only [C]; ring

private lemma norm_prodDouble_remD_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0)
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hg : ∀ p, 0 ≤ g p) :
    ‖((Fintype.card F : ℂ) ^ (-2 : ℤ)) * ∑ u : (Fin d → F) × (Fin d → F), (f u : ℂ) *
        ∑ α ∈ (Finset.univ : Finset F).erase 0, ∑ β ∈ (Finset.univ : Finset F).erase 0,
          ∑ p, (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t))‖ ≤
      2 * (Fintype.card F : ℝ) ^ ((d : ℤ) - 1) * l2Norm f * l2Norm g := by
  let U0 : Finset F := (Finset.univ : Finset F).erase 0; let U2 := U0 ×ˢ U0
  let K : (Fin d → F) × (Fin d → F) → F × F → ℂ := fun u γ ↦
    ∑ p, (g p : ℂ) * ψ (γ.1 * (u.1 ⬝ᵥ p.1 - t)) * ψ (γ.2 * (u.2 ⬝ᵥ p.2 - t))
  let H : (Fin d → F) × (Fin d → F) → ℂ := fun u ↦ ∑ γ ∈ U2, K u γ
  set q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let G : F → F → ℝ := fun a b ↦ ∑ z, ∑ w, g (z, w) * g (a • z, b • w)
  let cFun : F → ℝ := fun a ↦ if a = 1 then (U0.card : ℝ) else -1
  have hS_real : ∑ u : (Fin d → F) × (Fin d → F), ‖H u‖ ^ 2 =
      q ^ (2 * d) * ∑ a ∈ U0, ∑ b ∈ U0, cFun a * cFun b * G a b := by
    refine Complex.ofReal_injective ?_; push_cast
    have hexp (u) : (‖H u‖ : ℂ) ^ 2 = ∑ γ ∈ U2, ∑ γ' ∈ U2, K u γ * starRingEnd ℂ (K u γ') := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [H]; rw [map_sum, Finset.sum_mul_sum]
    have hinner : ∀ γ ∈ U2, ∀ γ' ∈ U2, (∑ u, K u γ * starRingEnd ℂ (K u γ')) = (q : ℂ) ^ (2 * d) *
        (ψ (t * (γ'.1 - γ.1)) * ψ (t * (γ'.2 - γ.2)) * (G (γ'.1⁻¹ * γ.1) (γ'.2⁻¹ * γ.2) : ℂ)) :=
      fun _ _ γ' hγ' ↦ by
        rw [show (∑ u, K u _ * starRingEnd ℂ (K u γ')) = _ from sum_dot_prod_pair_collapse hψ t g
          (Finset.ne_of_mem_erase (Finset.mem_product.mp hγ').1)
          (Finset.ne_of_mem_erase (Finset.mem_product.mp hγ').2)]
        simp only [G, Complex.ofReal_sum, Complex.ofReal_mul, Fintype.sum_prod_type]; rfl
    have hmem : ∀ γ : F × F, γ ∈ U2 ↔ γ.1 ≠ 0 ∧ γ.2 ≠ 0 := fun γ ↦ by simp [U2, U0]
    have hre : ∀ γ' ∈ U2, (∑ γ ∈ U2, ψ (t * (γ'.1 - γ.1)) * ψ (t * (γ'.2 - γ.2)) *
        (G (γ'.1⁻¹ * γ.1) (γ'.2⁻¹ * γ.2) : ℂ)) = ∑ c ∈ U2, ψ (γ'.1 * (t * (1 - c.1))) *
        ψ (γ'.2 * (t * (1 - c.2))) * (G c.1 c.2 : ℂ) := fun γ' hγ' ↦ by
      obtain ⟨hα', hβ'⟩ := (hmem γ').mp hγ'
      exact Finset.sum_bij (fun γ _ ↦ (γ'.1⁻¹ * γ.1, γ'.2⁻¹ * γ.2)) (fun γ hγ ↦ (hmem _).mpr
        ⟨mul_ne_zero (inv_ne_zero hα') ((hmem γ).mp hγ).1, mul_ne_zero (inv_ne_zero hβ')
          ((hmem γ).mp hγ).2⟩) (fun _ _ _ _ h ↦ Prod.ext (mul_left_cancel₀ (inv_ne_zero hα')
        (congrArg Prod.fst h)) (mul_left_cancel₀ (inv_ne_zero hβ') (congrArg Prod.snd h)))
        (fun c hc ↦ ⟨(γ'.1 * c.1, γ'.2 * c.2), (hmem _).mpr ⟨mul_ne_zero hα' ((hmem c).mp hc).1,
          mul_ne_zero hβ' ((hmem c).mp hc).2⟩, Prod.ext (inv_mul_cancel_left₀ hα' _)
          (inv_mul_cancel_left₀ hβ' _)⟩) (fun γ _ ↦
          by
            congr 2 <;> [congr 1; congr 1] <;>
              [linear_combination t * mul_inv_cancel_left₀ hα' γ.1;
               linear_combination t * mul_inv_cancel_left₀ hβ' γ.2])
    have hc_val : ∀ x : F, (∑ γ ∈ U0, ψ (γ * (t * (1 - x)))) = (cFun x : ℂ) := fun x ↦ by
      by_cases hx : x = 1; · simp [cFun, hx]
      · simp only [cFun, hx, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
        exact AddChar.sum_mulShift_erase_zero_of_ne_zero hψ
          (mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm hx)))
    simp_rw [hexp]; rw [Finset.sum_comm, Finset.sum_congr rfl fun γ hγ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun γ' hγ' ↦ hinner γ hγ γ' hγ'), Finset.sum_comm,
      Finset.sum_congr rfl fun γ' hγ' ↦ by rw [← Finset.mul_sum, hre γ' hγ'], ← Finset.mul_sum,
      Finset.sum_comm]; congr 1; simp_rw [← Finset.sum_mul]
    rw [show U2 = U0 ×ˢ U0 from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, hc_val a, hc_val b]
  have hc_sum : ∑ a ∈ U0, |cFun a| ≤ 2 * q := by
    rw [← Finset.add_sum_erase U0 _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
    have ht : ∀ a ∈ U0.erase 1, |cFun a| = 1 := fun a ha ↦ by rw [show cFun a = -1 from
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase ha), abs_neg, abs_one]
    have hrest : ∑ a ∈ U0.erase 1, |cFun a| ≤ q := by
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (U0.erase 1))
    linarith [(by simpa [cFun, q] using Finset.card_le_univ U0 : |cFun 1| ≤ q)]
  have hS_le : ∑ u : (Fin d → F) × (Fin d → F), ‖H u‖ ^ 2 ≤ (2 * q ^ (d + 1) * l2Norm g) ^ 2 := by
    have hterm : ∀ a ∈ U0, ∀ b ∈ U0, cFun a * cFun b * G a b ≤
        |cFun a| * |cFun b| * l2Norm g ^ 2 := fun a ha b hb ↦ (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (hg (z, w)) (hg (a • z, b • w)))]
      exact mul_le_mul_of_nonneg_left (prod_bilinear_dilation_le g
        (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb)) (by positivity)
    have hsum_bound : ∑ a ∈ U0, ∑ b ∈ U0, cFun a * cFun b * G a b ≤ 4 * q ^ 2 * l2Norm g ^ 2 := by
      refine (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb).trans ?_
      simp_rw [← Finset.sum_mul]; rw [← Finset.sum_mul_sum]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hc_sum hc_sum
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq
        (by ring)
    rw [hS_real]; exact (mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans_eq (by
      rw [mul_pow, mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 by ring, pow_add]; ring)
  rw [show (∑ u : (Fin d → F) × (Fin d → F), (f u : ℂ) * ∑ α ∈ U0, ∑ β ∈ U0, ∑ p,
        (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t))) = ∑ u, (f u : ℂ) * H u
      from Finset.sum_congr rfl fun u _ ↦ congrArg ((f u : ℂ) * ·) (by simp only [H, K, U2,
        Finset.sum_product])]
  have hcs : ‖∑ u, (f u : ℂ) * H u‖ ≤ l2Norm f * (2 * q ^ (d + 1) * l2Norm g) := by
    have h2 := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ((Fin d → F) × (Fin d → F)))
      (fun u ↦ |f u|) (fun u ↦ ‖H u‖)
    simp_rw [sq_abs] at h2; rw [← l2Norm_def] at h2
    exact ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))).trans (h2.trans
        (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hS_le).trans_eq
          (Real.sqrt_sq (mul_nonneg (by positivity) (l2Norm_nonneg g)))) (l2Norm_nonneg f)))
  rw [norm_mul, norm_zpow, Complex.norm_natCast]
  have hpow : q ^ (-2 : ℤ) * (l2Norm f * (2 * q ^ (d + 1) * l2Norm g)) =
      2 * q ^ ((d : ℤ) - 1) * l2Norm f * l2Norm g := by
    rw [show q ^ (-2 : ℤ) * (l2Norm f * (2 * q ^ (d + 1) * l2Norm g)) =
        2 * (q ^ (-2 : ℤ) * q ^ (d + 1)) * l2Norm f * l2Norm g by ring,
      ← zpow_natCast q (d + 1), ← zpow_add₀ hq_pos.ne']; congr 4; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq hpow

/-- Dot-product double-kernel functional bound (integer-power form for arbitrary `d : ℕ`). -/
theorem abs_prodDoubleSum_sub_le_zpow {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hg : ∀ p, 0 ≤ g p) :
    |prodDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      2 * (Fintype.card F : ℝ) ^ ((d : ℤ) - 1) * l2Norm f * l2Norm g +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  classical
  let ψ := AddChar.FiniteField.stdAddChar F; have hψ := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Fx := fun x ↦ ∑ y, f (x, y); let Gz := fun z ↦ ∑ w, g (z, w)
  let Fy := fun y ↦ ∑ x, f (x, y); let Gw := fun w ↦ ∑ z, g (z, w)
  have hFx_nn (x) : 0 ≤ Fx x := Finset.sum_nonneg fun y _ ↦ hf (x, y)
  have hGz_nn (z) : 0 ≤ Gz z := Finset.sum_nonneg fun w _ ↦ hg (z, w)
  have hFy_nn (y) : 0 ≤ Fy y := Finset.sum_nonneg fun x _ ↦ hf (x, y)
  have hGw_nn (w) : 0 ≤ Gw w := Finset.sum_nonneg fun z _ ↦ hg (z, w)
  let R_D := ∑ u, ∑ p, f u * g p * (prodKernel t u.1 p.1 - q⁻¹) * (prodKernel t u.2 p.2 - q⁻¹)
  let R_E := q⁻¹ * ((∑ x, ∑ z, Fx x * Gz z * prodKernel t x z) - q⁻¹ * l1Norm Fx * l1Norm Gz)
  let R_F := q⁻¹ * ((∑ y, ∑ w, Fy y * Gw w * prodKernel t y w) - q⁻¹ * l1Norm Fy * l1Norm Gw)
  have hsplit_R : prodDoubleSum t f g - q ^ (-2 : ℤ) * l1Norm f * l1Norm g = R_D + R_E + R_F := by
    have hq2 : q ^ (-2 : ℤ) = q⁻¹ * q⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, sq, mul_inv]
    have h1_sum : (∑ u, ∑ p, f u * g p * prodKernel t u.1 p.1) =
        ∑ x, ∑ z, Fx x * Gz z * prodKernel t x z := by
      simp_rw [Fintype.sum_prod_type, Fx, Gz, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have h2_sum : (∑ u, ∑ p, f u * g p * prodKernel t u.2 p.2) =
        ∑ y, ∑ w, Fy y * Gw w * prodKernel t y w := by
      simp_rw [Fintype.sum_prod_type, Fy, Gw, Finset.sum_mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    have hp_sum : prodDoubleSum t f g = ∑ u, ∑ p,
        f u * g p * prodKernel t u.1 p.1 * prodKernel t u.2 p.2 := by
      rw [prodDoubleSum_def]; simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ u p : (Fin d → F) × (Fin d → F), f u * g p * (prodKernel t u.1 p.1 - q⁻¹) *
        (prodKernel t u.2 p.2 - q⁻¹) = (f u * g p * prodKernel t u.1 p.1 * prodKernel t u.2 p.2 -
        q⁻¹ * (f u * g p * prodKernel t u.1 p.1)) - q⁻¹ * (f u * g p * prodKernel t u.2 p.2) +
        q ^ (-2 : ℤ) * (f u * g p) := fun _ _ ↦ by rw [hq2]; ring
    dsimp only [R_D, R_E, R_F]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← hp_sum, h1_sum, h2_sum, ← Finset.sum_mul, l1Norm_of_nonneg hf, l1Norm_of_nonneg hg,
      l1Norm_of_nonneg hFx_nn, l1Norm_of_nonneg hGz_nn, l1Norm_of_nonneg hFy_nn,
      l1Norm_of_nonneg hGw_nn]
    dsimp only [Fx, Gz, Fy, Gw]; rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type g,
      show (∑ y, ∑ x, f (x, y)) = ∑ u, f u from Finset.sum_comm.trans
        (Fintype.sum_prod_type f).symm, show (∑ w, ∑ z, g (z, w)) = ∑ u, g u from
        Finset.sum_comm.trans (Fintype.sum_prod_type g).symm, hq2]; ring
  have hRD_C : (R_D : ℂ) = ((Fintype.card F : ℂ) ^ (-2 : ℤ)) *
      ∑ u : (Fin d → F) × (Fin d → F), (f u : ℂ) *
        ∑ α ∈ (Finset.univ : Finset F).erase 0, ∑ β ∈ (Finset.univ : Finset F).erase 0,
          ∑ p, (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t)) := by
    let U0 : Finset F := (Finset.univ : Finset F).erase 0
    have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdiff : ∀ x y : Fin d → F, (prodKernel t x y : ℂ) - (q : ℂ)⁻¹ =
        (q : ℂ)⁻¹ * ∑ α ∈ U0, ψ (α * (x ⬝ᵥ y - t)) := fun x y ↦ by
      rw [prodKernel_eq_char_sum_local, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
        zero_mul, ψ.map_zero_eq_one]; simp only [q, Complex.ofReal_natCast, U0]; ring
    dsimp only [R_D]; push_cast
    rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add₀ hqC, zpow_neg_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hp_eq : ∀ p : (Fin d → F) × (Fin d → F), (f u : ℂ) * (g p : ℂ) *
        ((prodKernel t u.1 p.1 : ℂ) - (q : ℂ)⁻¹) * ((prodKernel t u.2 p.2 : ℂ) - (q : ℂ)⁻¹) =
        ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹ * (f u : ℂ)) * ∑ α ∈ U0, ∑ β ∈ U0,
          (g p : ℂ) * ψ (α * (u.1 ⬝ᵥ p.1 - t)) * ψ (β * (u.2 ⬝ᵥ p.2 - t)) := fun p ↦ by
      rw [hdiff u.1 p.1, hdiff u.2 p.2]; dsimp only [q]; push_cast
      rw [show (f u : ℂ) * (g p : ℂ) * ((Fintype.card F : ℂ)⁻¹ * ∑ α ∈ U0,
          ψ (α * (u.1 ⬝ᵥ p.1 - t))) * ((Fintype.card F : ℂ)⁻¹ * ∑ β ∈ U0,
          ψ (β * (u.2 ⬝ᵥ p.2 - t))) =
        ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹ * (f u : ℂ)) *
          ((∑ α ∈ U0, ψ (α * (u.1 ⬝ᵥ p.1 - t))) *
            (∑ β ∈ U0, (g p : ℂ) * ψ (β * (u.2 ⬝ᵥ p.2 - t)))) by rw [← Finset.mul_sum]; ring]
      rw [Finset.sum_mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl fun p _ ↦ hp_eq p, ← Finset.mul_sum, mul_assoc]
    congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hRD_le : |R_D| ≤ 2 * q ^ ((d : ℤ) - 1) * l2Norm f * l2Norm g := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hRD_C]; exact norm_prodDouble_remD_le hψ ht hg
  have hq_exp : q⁻¹ * q ^ (((d : ℝ) - 1) / 2) = q ^ (((d : ℝ) - 3) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
  have hRE_le : |R_E| ≤ q ^ (((d : ℝ) - 3) / 2) * (l2Norm Fx * l2Norm Gz) := by
    dsimp only [R_E]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    exact (mul_le_mul_of_nonneg_left (abs_sum_prodKernel_sub_le ht hFx_nn hGz_nn)
      (by positivity)).trans_eq (by rw [← hq_exp]; ring)
  have hRF_le : |R_F| ≤ q ^ (((d : ℝ) - 3) / 2) * (l2Norm Fy * l2Norm Gw) := by
    dsimp only [R_F]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    exact (mul_le_mul_of_nonneg_left (abs_sum_prodKernel_sub_le ht hFy_nn hGw_nn)
      (by positivity)).trans_eq (by rw [← hq_exp]; ring)
  rw [hsplit_R]; exact ((abs_add_le _ _).trans (add_le_add (abs_add_le R_D R_E) le_rfl)).trans
    ((add_le_add (add_le_add hRD_le hRE_le) hRF_le).trans_eq
      (by dsimp only [q, Fx, Gz, Fy, Gw]; rw [mul_add]; ring))

/-- Dot-product double-kernel functional bound over an arbitrary finite field for `t ≠ 0`. -/
theorem abs_prodDoubleSum_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hg : ∀ p, 0 ≤ g p) :
    |prodDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      2 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have hpow : (Fintype.card F : ℝ) ^ ((d : ℤ) - 1) ≤ (Fintype.card F : ℝ) ^ (d - 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos :
        (1 : ℝ) ≤ (Fintype.card F : ℝ))
    · rw [← zpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  linarith [abs_prodDoubleSum_sub_le_zpow ht hf hg, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
      (l2Norm_nonneg f)) (l2Norm_nonneg g)]

/-- Unified concise functional bound for `distDoubleSum` using `gammaExp d`. -/
theorem abs_distDoubleSum_sub_le_concise {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hchar : ringChar F ≠ 2) (hd : 2 ≤ d) (ht : t ≠ 0)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (gammaExp d - 2) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) :=
  abs_distDoubleSum_sub_le_gamma hchar hd ht hf hg

/-- Unified concise `d = 2` functional bound for `distDoubleSum`. -/
theorem abs_distDoubleSum_sub_le_concise_two {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    {f g : (Fin d → F) × (Fin d → F) → ℝ} (hchar : ringChar F ≠ 2) (hd : d = 2) (ht : t ≠ 0)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    |distDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (-3 : ℤ) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have h := abs_distDoubleSum_sub_le_gamma hchar (by omega : 2 ≤ d) ht hf hg
  rwa [show gammaExp d - 2 = ((-3 : ℤ) : ℝ) by rw [hd, gammaExp_two]; norm_num,
    Real.rpow_intCast] at h

/-- Unified concise functional bound for `prodDoubleSum` matching the distance form. -/
theorem abs_prodDoubleSum_sub_le_concise {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hg : ∀ p, 0 ≤ g p) :
    |prodDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (gammaExp d - 2) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have h1 := mul_nonneg (mul_nonneg (by positivity :
    0 ≤ 3 * (Fintype.card F : ℝ) ^ (gammaExp d - 2)) (l1Norm_nonneg f)) (l1Norm_nonneg g)
  have h2 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (Fintype.card F : ℝ) ^ (d - 1))
    (l2Norm_nonneg f)) (l2Norm_nonneg g)
  have h3 := mul_nonneg (by positivity : 0 ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2))
    (add_nonneg (mul_nonneg (l2Norm_nonneg fun x ↦ ∑ y, f (x, y))
      (l2Norm_nonneg fun z ↦ ∑ w, g (z, w))) (mul_nonneg (l2Norm_nonneg fun y ↦ ∑ x, f (x, y))
      (l2Norm_nonneg fun w ↦ ∑ z, g (z, w))))
  linarith [abs_prodDoubleSum_sub_le ht hf hg]

/-- Unified concise `d = 2` functional bound for `prodDoubleSum`. -/
theorem abs_prodDoubleSum_sub_le_concise_two {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (hd : d = 2) (ht : t ≠ 0) {f g : (Fin d → F) × (Fin d → F) → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hg : ∀ p, 0 ≤ g p) :
    |prodDoubleSum t f g - (Fintype.card F : ℝ) ^ (-2 : ℤ) * l1Norm f * l1Norm g| ≤
      3 * (Fintype.card F : ℝ) ^ (-3 : ℤ) * l1Norm f * l1Norm g +
        4 * (Fintype.card F : ℝ) ^ (d - 1) * l2Norm f * l2Norm g +
        4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 3) / 2) *
          (l2Norm (fun x ↦ ∑ y, f (x, y)) * l2Norm (fun z ↦ ∑ w, g (z, w)) +
            l2Norm (fun y ↦ ∑ x, f (x, y)) * l2Norm (fun w ↦ ∑ z, g (z, w))) := by
  have h := abs_prodDoubleSum_sub_le_concise ht hf hg
  rwa [show gammaExp d - 2 = ((-3 : ℤ) : ℝ) by rw [hd, gammaExp_two]; norm_num,
    Real.rpow_intCast] at h

end FunctionalTheorems

end Papers.arxiv_2101_00748
