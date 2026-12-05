module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Matrix.Ryser
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2102_04579.AdaptiveOptics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Overlap Estimation for Adaptive Linear Optics (Section 4.2 and Appendix C)

This module formalizes Section 4.2 and Appendix C of
*Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`), establishing:

- The non-adaptive (`k = 0`) output-state inner-product identities (`main.tex:784, 796, 804`).
- The adaptive (`k > 0`) output-state inner-product sum formula Eq. `overlapS`
  (`main.tex:826-828`).
- **Lemma 1** (`lem:overlapS` / `lemapp:overlapS`, `main.tex:859-888, 1103-1280`): expressing
  `⟨ψ_p | ψ_q⟩` as a sum over `binom(n, r)^2` products of three permanents
  `Per(A^i) Per(B^j) Per(C^{i, j})` of sizes `r`, `r`, and `n - r`, via generalized Laplace
  expansions and Percus's permanent composition formula.
- Exact evaluation bridge via Ryser's formula (`CslibFrontier.Foundations.Data.Matrix.Ryser`),
  spectral-norm contraction bounds (`l2OpNorm`), and the normalized overlap formula
  (`main.tex:918`).

## Main definitions

- `nonAdaptiveOutputState`: `k = 0` Fock output state `Û |t⟩` (`main.tex:784`).
- `overlapMatA`, `overlapMatB`, `overlapMatUTilde`, `overlapMatVTilde`, `overlapMatC`:
  the `r × r`, `r × r`, and `(n - r) × (n - r)` matrices of Lemma 1
  (`main.tex:872, 878, 884, 1235, 1241`).
- `normalizedOverlap`: normalized output-state overlap `|⟨ψ_p | ψ_q⟩|^2 / (⟨ψ_p|ψ_p⟩ ⟨ψ_q|ψ_q⟩)`
  (`main.tex:918`).
- `l2OpNorm`: spectral norm (largest singular value) of a complex matrix (`main.tex:1030, 1035`).

## Main results

- `inner_nonAdaptiveOutputState`, `inner_nonAdaptiveOutputState_standardInput`: `k = 0` overlap
  formulas (`main.tex:796, 804`).
- `inner_outputState_eq_sum`: Eq. `overlapS` (`main.tex:826-828`).
- `lemma_overlap_adaptive`: Lemma 1 (`lem:overlapS` / `lemapp:overlapS`,
  `main.tex:859-888, 1103-1280`).
- `card_overlap_terms`, `card_overlap_terms_le_four_pow`, `lemma_overlap_adaptive_ryser`:
  term-count bounds and Ryser evaluation bridge (`main.tex:890`).
- `l2OpNorm_submatrix_unitary_le_one`, `l2OpNorm_overlapMatC_le_one`: spectral-norm contraction
  bounds for unitary submatrices and `C^{i, j}`.
- `normalizedOverlap_eq_inner_normalized`, `normalizedOverlap_le_one`: normalized overlap
  identities (`main.tex:918`).
-/

public section

namespace Papers.arxiv_2102_04579

open scoped BigOperators Matrix ComplexConjugate

/-! ### Helper lemma for fiber cardinalities of composed index maps -/

/-- Fiber cardinality of a composite map `f ∘ g` equals the sum of fiber cardinalities of `g`
over the fiber of `f`. -/
private lemma card_filter_comp {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [DecidableEq γ] (f : β → γ) (g : α → β) (c : γ) :
    (Finset.univ.filter fun a ↦ f (g a) = c).card =
      ∑ b ∈ Finset.univ.filter fun b ↦ f b = c,
        (Finset.univ.filter fun a ↦ g a = b).card := by
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a ↦ f (g a) = c),
      g a ∈ Finset.univ.filter (fun b ↦ f b = c) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hfb : f b = c := (Finset.mem_filter.mp hb).2
  rw [← Finset.card_eq_sum_ones]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, hfb], h⟩⟩

/-! ### Section 4.2: Non-adaptive (`k = 0`) output states and overlaps -/

/-- Non-adaptive (`k = 0`) output state `|φ⟩ = Û |t⟩ ∈ FockSpace m n` of an `m`-mode
interferometer `U` with `n`-photon input `t ∈ Φ_{m, n}` (`main.tex:784`). -/
noncomputable def nonAdaptiveOutputState {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (t : FockIndex m n) : FockSpace m n :=
  (WithLp.equiv 2 (FockIndex m n → ℂ)).symm fun s ↦ fockMatrix U n s t

/-- Entrywise formula for `nonAdaptiveOutputState` (`main.tex:784`). -/
theorem nonAdaptiveOutputState_apply {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (t s : FockIndex m n) :
    (nonAdaptiveOutputState U t).ofLp s =
      (repeatSquare U s.1 t.1 s.sum_eq t.sum_eq).permanent /
        (Real.sqrt (multiFact s.1 * multiFact t.1) : ℂ) := by
  change fockMatrix U n s t = _
  rw [fockMatrix_apply U s t, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Inner product of two non-adaptive (`k = 0`) output states (`main.tex:796`):
`⟨φ | ψ⟩ = Per[(U† V)_{t, t}] / t!`. -/
theorem inner_nonAdaptiveOutputState {m n : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (t : FockIndex m n) :
    inner ℂ (nonAdaptiveOutputState U t) (nonAdaptiveOutputState V t) =
      (repeatSquare (Uᴴ * V) t.1 t.1 t.sum_eq t.sum_eq).permanent / (multiFact t.1 : ℂ) := by
  rw [PiLp.inner_apply]
  have hsum : ∑ s : FockIndex m n,
      inner ℂ ((nonAdaptiveOutputState U t).ofLp s) ((nonAdaptiveOutputState V t).ofLp s) =
      ((fockMatrix U n)ᴴ * fockMatrix V n) t t := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, nonAdaptiveOutputState,
      WithLp.equiv_symm_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.star_def, mul_comm]
  rw [hsum, ← fockMatrix_conjTranspose, ← fockMatrix_mul, fockMatrix_apply]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Inner product of two non-adaptive (`k = 0`) output states with standard input
`t = (1^n, 0^{m-n})` (`main.tex:804`): `⟨φ | ψ⟩ = Per[(U† V)_n]`, where `(U† V)_n` is the
top-left `n × n` submatrix of `U† V`. -/
theorem inner_nonAdaptiveOutputState_standardInput {m n : ℕ} (hn : n ≤ m)
    (U V : Matrix (Fin m) (Fin m) ℂ) :
    inner ℂ (nonAdaptiveOutputState U (standardInputIndex hn))
        (nonAdaptiveOutputState V (standardInputIndex hn)) =
      ((Uᴴ * V).submatrix (Fin.castLE hn) (Fin.castLE hn)).permanent := by
  rw [inner_nonAdaptiveOutputState]
  have hst : (standardInputIndex hn).1 = standardInput m n := standardInputIndex_val hn
  have hcongr : ∀ {t₁ t₂ : Fin m → ℕ} (ht : t₁ = t₂) (h1 : ∑ i, t₁ i = n) (h2 : ∑ i, t₂ i = n),
      repeatSquare (Uᴴ * V) t₁ t₁ h1 h1 = repeatSquare (Uᴴ * V) t₂ t₂ h2 h2 := by
    rintro t₁ _ rfl _ _; rfl
  rw [hcongr hst _ (sum_standardInput hn), hst, multiFact_standardInput]
  simp only [Nat.cast_one, div_one]
  symm
  apply permanent_submatrix_eq_permanent_repeatSquare
  · intro a
    rw [standardInput_apply]
    by_cases ha : a.1 < n
    · have h1 : (Finset.univ.filter fun x : Fin n ↦ Fin.castLE hn x = a) = {⟨a.1, ha⟩} := by
        ext x
        simp [Fin.ext_iff]
      rw [h1, Finset.card_singleton]
      simp [ha]
    · have h0 : (Finset.univ.filter fun x : Fin n ↦ Fin.castLE hn x = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ h
        exact ha (h ▸ x.2)
      rw [h0, Finset.card_empty]
      simp [ha]
  · intro a
    rw [standardInput_apply]
    by_cases ha : a.1 < n
    · have h1 : (Finset.univ.filter fun x : Fin n ↦ Fin.castLE hn x = a) = {⟨a.1, ha⟩} := by
        ext x
        simp [Fin.ext_iff]
      rw [h1, Finset.card_singleton]
      simp [ha]
    · have h0 : (Finset.univ.filter fun x : Fin n ↦ Fin.castLE hn x = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ h
        exact ha (h ▸ x.2)
      rw [h0, Finset.card_empty]
      simp [ha]

/-! ### Section 4.2 and Appendix C: Eq. `overlapS` and Lemma 1 (`lem:overlapS`) -/

/-- Orthogonality of embedded adaptive output states with different adaptive photon counts
`r₁ ≠ r₂` (`main.tex:822`). -/
theorem inner_embedSectorState_outputState_of_ne {m n k r₁ r₂ : ℕ}
    (U V : Matrix (Fin m) (Fin m) ℂ) (hn : n ≤ m) (hk : k ≤ m)
    (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n) (hne : r₁ ≠ r₂)
    (p : FockIndex k r₁) (q : FockIndex k r₂) :
    inner ℂ (embedSectorState (outputState U hn hk hr₁ p))
      (embedSectorState (outputState V hn hk hr₂ q)) = 0 := by
  rw [inner_embedSectorState hr₁ hr₂]
  simp [hne]

/-- Eq. `overlapS` (`main.tex:826-828, 1136`): inner product of unnormalized adaptive output states
`|ψ_p⟩` and `|ψ_q⟩` with equal adaptive photon number `|p| = |q| = r`. -/
theorem inner_outputState_eq_sum {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r) :
    inner ℂ (outputState U hn hk hr p) (outputState V hn hk hr q) =
      (((Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact q.1) : ℂ))⁻¹) *
        ∑ s : FockIndex (m - k) (n - r),
          ((multiFact s.1 : ℂ)⁻¹) *
            (repeatSquare Uᴴ (standardInput m n) (concatIndex hk p.1 s.1)
              (sum_standardInput hn)
              (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))).permanent *
            (repeatSquare V (concatIndex hk q.1 s.1) (standardInput m n)
              (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr q.2 s.2))
              (sum_standardInput hn)).permanent := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RCLike.inner_apply, outputState_apply, outputState_apply]
  have hconj : (starRingEnd ℂ)
      ((repeatSquare U (concatIndex hk p.1 s.1) (standardInput m n)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))
          (sum_standardInput hn)).permanent /
        ((Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ))) =
      (repeatSquare Uᴴ (standardInput m n) (concatIndex hk p.1 s.1)
          (sum_standardInput hn)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))).permanent /
        ((Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ)) := by
    rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, star_permanent_repeatSquare]
  rw [hconj]
  have hsq : (Real.sqrt (multiFact s.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ) =
      (multiFact s.1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hp_ne : (Real.sqrt (multiFact p.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos p.1))).ne'
  have hq_ne : (Real.sqrt (multiFact q.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos q.1))).ne'
  have hs_ne : (Real.sqrt (multiFact s.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos s.1))).ne'
  have hms_ne : (multiFact s.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos s.1).ne'
  rw [← hsq]
  field_simp [hp_ne, hq_ne, hs_ne]

/-- The `r × r` matrix `A^i = U†_{(i, 0^{m-n}), (p, 0^{m-k})}` in Lemma 1 (`main.tex:872, 1191`). -/
def overlapMatA {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (p : FockIndex k r) (i : Fin n → ℕ) (hi : i ∈ binaryVec n r) :
    Matrix (Fin r) (Fin r) ℂ :=
  repeatSquare Uᴴ (padRight hn i) (padRight hk p.1)
    (by rw [sum_padRight, sum_of_mem_binaryVec hi])
    (by rw [sum_padRight, p.sum_eq])

/-- The `r × r` matrix `B^j = V_{(q, 0^{m-k}), (j, 0^{m-n})}` in Lemma 1 (`main.tex:878, 1210`). -/
def overlapMatB {m n k r : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (q : FockIndex k r) (j : Fin n → ℕ) (hj : j ∈ binaryVec n r) :
    Matrix (Fin r) (Fin r) ℂ :=
  repeatSquare V (padRight hk q.1) (padRight hn j)
    (by rw [sum_padRight, q.sum_eq])
    (by rw [sum_padRight, sum_of_mem_binaryVec hj])

/-- The `(n - r) × (m - k)` matrix `Ũ^{p, i} = U†_{(1^n - i, 0^{m-n}), (0^k, 1^{m-k})}` in
Appendix C (`main.tex:1235`). -/
def overlapMatUTilde {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (i : Fin n → ℕ) (hi : i ∈ binaryVec n r) :
    Matrix (Fin (n - r)) (Fin (m - k)) ℂ :=
  Uᴴ.submatrix
    (fun x ↦ repeatIdx (padRight hn (compBinary i))
      (Fin.cast (show ∑ a, padRight hn (compBinary i) a = n - r by
        rw [sum_padRight, sum_compBinary_of_mem hi]).symm x))
    (fun y ↦ Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k y))

/-- The `(m - k) × (n - r)` matrix `Ṽ^{q, j} = V_{(0^k, 1^{m-k}), (1^n - j, 0^{m-n})}` in
Appendix C (`main.tex:1241`). -/
def overlapMatVTilde {m n k r : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (j : Fin n → ℕ) (hj : j ∈ binaryVec n r) :
    Matrix (Fin (m - k)) (Fin (n - r)) ℂ :=
  V.submatrix
    (fun y ↦ Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k y))
    (fun z ↦ repeatIdx (padRight hn (compBinary j))
      (Fin.cast (show ∑ a, padRight hn (compBinary j) a = n - r by
        rw [sum_padRight, sum_compBinary_of_mem hj]).symm z))

/-- The `(n - r) × (n - r)` matrix `C^{i, j} = Ũ^{p, i} Ṽ^{q, j}` in Lemma 1
(`main.tex:884, 1273`). -/
def overlapMatC {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (i j : Fin n → ℕ)
    (hi : i ∈ binaryVec n r) (hj : j ∈ binaryVec n r) :
    Matrix (Fin (n - r)) (Fin (n - r)) ℂ :=
  overlapMatUTilde U hn hk i hi * overlapMatVTilde V hn hk j hj

/-- Generalized column Laplace expansion of `Per(M_{t, (p, s)})` along the `r` columns
corresponding to `p` (Eqs. `expandU`–`expandU2`, `main.tex:1157-1186`). -/
private lemma permanent_repeatSquare_standard_concat_cols {m n k r : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin m) R) (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n)
    (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    (repeatSquare M (standardInput m n) (concatIndex hk p.1 s.1)
        (sum_standardInput hn)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))).permanent =
      ∑ i ∈ (binaryVec n r).attach,
        (repeatSquare M (padRight hn i.1) (padRight hk p.1)
          (by rw [sum_padRight, sum_of_mem_binaryVec i.2])
          (by rw [sum_padRight, p.sum_eq])).permanent *
        (repeatSquare M (padRight hn (compBinary i.1)) (padLeft hk s.1)
          (by rw [sum_padRight, sum_compBinary_of_mem i.2])
          (by rw [sum_padLeft, s.sum_eq])).permanent := by
  let rowF : Fin n → Fin m := Fin.castLE hn
  let colF : Fin n → Fin m := fun x ↦
    if hx : x.1 < r then
      Fin.castLE hk (repeatIdx p.1 (Fin.cast p.sum_eq.symm ⟨x.1, hx⟩))
    else
      Fin.cast (Nat.add_sub_of_le hk)
        (Fin.natAdd k (repeatIdx s.1 (Fin.cast s.sum_eq.symm ⟨x.1 - r, by omega⟩)))
  have hrowF : ∀ a : Fin m,
      (Finset.univ.filter fun x : Fin n ↦ rowF x = a).card = standardInput m n a := by
    intro a
    rw [standardInput_apply]
    by_cases ha : a.1 < n
    · have h1 : (Finset.univ.filter fun x : Fin n ↦ rowF x = a) = {⟨a.1, ha⟩} := by
        ext x; simp [rowF, Fin.ext_iff]
      rw [h1, Finset.card_singleton]
      simp [ha]
    · have h0 : (Finset.univ.filter fun x : Fin n ↦ rowF x = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ h
        exact ha (h ▸ x.2)
      rw [h0, Finset.card_empty]
      simp [ha]
  have hcolF_lt : ∀ x : Fin n, x.1 < r → (colF x).1 < k := fun x hx ↦ by
    simp only [colF, hx, ↓reduceDIte, Fin.val_castLE]
    exact (repeatIdx p.1 _).2
  have hcolF_ge : ∀ x : Fin n, ¬ x.1 < r → k ≤ (colF x).1 := fun x hx ↦ by
    simp only [colF, hx, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd]
    omega
  have hcolF : ∀ b : Fin m,
      (Finset.univ.filter fun x : Fin n ↦ colF x = b).card = concatIndex hk p.1 s.1 b := by
    intro b
    by_cases hb : b.1 < k
    · have hb_eq : b = Fin.castLE hk ⟨b.1, hb⟩ := by ext; rfl
      rw [hb_eq, concatIndex_castLE, ← card_filter_repeatIdx_cast_eq p.1 p.sum_eq ⟨b.1, hb⟩]
      refine Finset.card_bij
        (fun x hx ↦ ⟨x.1, by
          by_contra hge
          have hk_le := hcolF_ge x hge
          have hfx := (Finset.mem_filter.mp hx).2
          rw [hfx] at hk_le
          exact not_le_of_gt hb hk_le⟩) ?_ ?_ ?_
      · intro x hx
        have hfx := (Finset.mem_filter.mp hx).2
        have hlt : x.1 < r := by
          by_contra hge
          have hk_le := hcolF_ge x hge
          rw [hfx] at hk_le
          exact not_le_of_gt hb hk_le
        simp only [colF, hlt, ↓reduceDIte] at hfx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.ext (by simpa using congrArg Fin.val hfx)
      · intro x₁ _ x₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro y hy
        have hfy := (Finset.mem_filter.mp hy).2
        refine ⟨⟨y.1, lt_of_lt_of_le y.2 hr⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colF, y.2, ↓reduceDIte]
        exact Fin.ext (by simpa using congrArg Fin.val hfy)
    · have hb_eq : b = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨b.1 - k, by omega⟩) := by
        ext; simp; omega
      rw [hb_eq, concatIndex_natAdd,
        ← card_filter_repeatIdx_cast_eq s.1 s.sum_eq ⟨b.1 - k, by omega⟩]
      refine Finset.card_bij
        (fun x hx ↦ ⟨x.1 - r, by
          have hfx := (Finset.mem_filter.mp hx).2
          have hge : ¬ x.1 < r := by
            intro hlt
            have hlt_k := hcolF_lt x hlt
            rw [hfx] at hlt_k
            simp at hlt_k
          omega⟩) ?_ ?_ ?_
      · intro x hx
        have hfx := (Finset.mem_filter.mp hx).2
        have hge : ¬ x.1 < r := by
          intro hlt
          have hlt_k := hcolF_lt x hlt
          rw [hfx] at hlt_k
          simp at hlt_k
        simp only [colF, hge, ↓reduceDIte] at hfx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval := congrArg Fin.val hfx
        simp only [Fin.val_cast, Fin.val_natAdd] at hval
        exact Fin.ext (Nat.add_left_cancel hval)
      · intro x₁ hx₁ x₂ hx₂ h
        have hge1 : ¬ x₁.1 < r := by
          intro hlt
          have hlt_k := hcolF_lt x₁ hlt
          rw [(Finset.mem_filter.mp hx₁).2] at hlt_k
          simp at hlt_k
        have hge2 : ¬ x₂.1 < r := by
          intro hlt
          have hlt_k := hcolF_lt x₂ hlt
          rw [(Finset.mem_filter.mp hx₂).2] at hlt_k
          simp at hlt_k
        have hv : x₁.1 - r = x₂.1 - r := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro y hy
        have hfy := (Finset.mem_filter.mp hy).2
        refine ⟨⟨r + y.1, by omega⟩, ?_, by ext; simp⟩
        have hge : ¬ r + y.1 < r := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colF, hge, ↓reduceDIte]
        have hsub : (⟨r + y.1 - r, by omega⟩ : Fin (n - r)) = y := by ext; simp
        rw [hsub, hfy]
  have hper_eq : (repeatSquare M (standardInput m n) (concatIndex hk p.1 s.1)
      (sum_standardInput hn)
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))).permanent =
      (M.submatrix rowF colF).permanent :=
    (permanent_submatrix_eq_permanent_repeatSquare M rowF colF
      (standardInput m n) (concatIndex hk p.1 s.1)
      (sum_standardInput hn)
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2)) hrowF hcolF).symm
  rw [hper_eq]
  have hstd : standardInput n r ∈ binaryVec n r := by
    rw [mem_binaryVec]
    refine ⟨sum_standardInput hr, fun x ↦ ?_⟩
    rw [standardInput_apply]
    split_ifs <;> omega
  rw [permanent_laplace_cols (M.submatrix rowF colF) (standardInput n r) hstd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow_comp : ∀ (d : ℕ) (v : Fin n → ℕ) (hv : ∑ x, v x = d) (a : Fin m),
      (Finset.univ.filter fun x : Fin d ↦
        rowF (repeatIdx v (Fin.cast hv.symm x)) = a).card = padRight hn v a := by
    intro d v hv a
    rw [card_filter_comp rowF (fun x : Fin d ↦ repeatIdx v (Fin.cast hv.symm x)) a]
    simp_rw [card_filter_repeatIdx_cast_eq v hv]
    by_cases ha : a.1 < n
    · have ha_eq : a = Fin.castLE hn ⟨a.1, ha⟩ := by ext; rfl
      have hfilt : (Finset.univ.filter fun x : Fin n ↦ rowF x = a) = {⟨a.1, ha⟩} := by
        ext x; simp [rowF, Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      conv_rhs => rw [ha_eq]
      rw [padRight_castLE]
    · have hfilt : (Finset.univ.filter fun x : Fin n ↦ rowF x = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ h
        exact ha (h ▸ x.2)
      rw [hfilt, Finset.sum_empty]
      have ha_eq : a = Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd n ⟨a.1 - n, by omega⟩) := by
        ext; simp; omega
      conv_rhs => rw [ha_eq]
      rw [padRight_natAdd]
  have hcol_first : ∀ b : Fin m,
      (Finset.univ.filter fun y : Fin r ↦
        colF (repeatIdx (standardInput n r)
          (Fin.cast (sum_of_mem_binaryVec hstd).symm y)) = b).card = padRight hk p.1 b := by
    intro b
    rw [card_filter_comp colF
      (fun y : Fin r ↦ repeatIdx (standardInput n r) (Fin.cast (sum_of_mem_binaryVec hstd).symm y))
      b]
    simp_rw [card_filter_repeatIdx_cast_eq (standardInput n r) (sum_of_mem_binaryVec hstd)]
    by_cases hb : b.1 < k
    · have hb_eq : b = Fin.castLE hk ⟨b.1, hb⟩ := by ext; rfl
      have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ colF x = b),
          standardInput n r x = 1 := fun x hx ↦ by
        have hlt : x.1 < r := by
          by_contra hge
          have hk_le := hcolF_ge x hge
          rw [(Finset.mem_filter.mp hx).2] at hk_le
          exact not_le_of_gt hb hk_le
        simp [standardInput_apply, hlt]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hcolF b]
      conv_lhs => rw [hb_eq]
      conv_rhs => rw [hb_eq]
      rw [concatIndex_castLE, padRight_castLE]
    · have h0 : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ colF x = b),
          standardInput n r x = 0 := fun x hx ↦ by
        have hge : ¬ x.1 < r := by
          intro hlt
          have hlt_k := hcolF_lt x hlt
          rw [(Finset.mem_filter.mp hx).2] at hlt_k
          exact hb hlt_k
        simp [standardInput_apply, hge]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
      have hb_eq : b = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨b.1 - k, by omega⟩) := by
        ext; simp; omega
      conv_rhs => rw [hb_eq]
      rw [padRight_natAdd]
  have hcol_second : ∀ b : Fin m,
      (Finset.univ.filter fun y : Fin (n - r) ↦
        colF (repeatIdx (compBinary (standardInput n r))
          (Fin.cast (sum_compBinary_of_mem hstd).symm y)) = b).card = padLeft hk s.1 b := by
    intro b
    rw [card_filter_comp colF
      (fun y : Fin (n - r) ↦ repeatIdx (compBinary (standardInput n r))
        (Fin.cast (sum_compBinary_of_mem hstd).symm y)) b]
    simp_rw [card_filter_repeatIdx_cast_eq
      (compBinary (standardInput n r)) (sum_compBinary_of_mem hstd)]
    by_cases hb : b.1 < k
    · have h0 : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ colF x = b),
          compBinary (standardInput n r) x = 0 := fun x hx ↦ by
        have hlt : x.1 < r := by
          by_contra hge
          have hk_le := hcolF_ge x hge
          rw [(Finset.mem_filter.mp hx).2] at hk_le
          exact not_le_of_gt hb hk_le
        rw [compBinary_apply, standardInput_apply]
        simp [hlt]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
      have hb_eq : b = Fin.castLE hk ⟨b.1, hb⟩ := by ext; rfl
      conv_rhs => rw [hb_eq]
      rw [padLeft_castLE]
    · have hb_eq : b = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨b.1 - k, by omega⟩) := by
        ext; simp; omega
      have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ colF x = b),
          compBinary (standardInput n r) x = 1 := fun x hx ↦ by
        have hge : ¬ x.1 < r := by
          intro hlt
          have hlt_k := hcolF_lt x hlt
          rw [(Finset.mem_filter.mp hx).2] at hlt_k
          exact hb hlt_k
        rw [compBinary_apply, standardInput_apply]
        simp [hge]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hcolF b]
      conv_lhs => rw [hb_eq]
      conv_rhs => rw [hb_eq]
      rw [concatIndex_natAdd, padLeft_natAdd]
  have hf1 : (repeatSquare (M.submatrix rowF colF) i.1 (standardInput n r)
        (sum_of_mem_binaryVec i.2) (sum_of_mem_binaryVec hstd)).permanent =
      (repeatSquare M (padRight hn i.1) (padRight hk p.1)
        (by rw [sum_padRight, sum_of_mem_binaryVec i.2])
        (by rw [sum_padRight, p.sum_eq])).permanent := by
    have hsub : repeatSquare (M.submatrix rowF colF) i.1 (standardInput n r)
        (sum_of_mem_binaryVec i.2) (sum_of_mem_binaryVec hstd) =
        M.submatrix
          (fun x ↦ rowF (repeatIdx i.1 (Fin.cast (sum_of_mem_binaryVec i.2).symm x)))
          (fun y ↦ colF (repeatIdx (standardInput n r)
            (Fin.cast (sum_of_mem_binaryVec hstd).symm y))) := by
      ext x y; simp [repeatSquare_apply]
    rw [hsub]
    exact permanent_submatrix_eq_permanent_repeatSquare M _ _ _ _ _ _
      (hrow_comp r i.1 (sum_of_mem_binaryVec i.2)) hcol_first
  have hf2 : (repeatSquare (M.submatrix rowF colF) (compBinary i.1)
        (compBinary (standardInput n r))
        (sum_compBinary_of_mem i.2) (sum_compBinary_of_mem hstd)).permanent =
      (repeatSquare M (padRight hn (compBinary i.1)) (padLeft hk s.1)
        (by rw [sum_padRight, sum_compBinary_of_mem i.2])
        (by rw [sum_padLeft, s.sum_eq])).permanent := by
    have hsub : repeatSquare (M.submatrix rowF colF) (compBinary i.1)
        (compBinary (standardInput n r))
        (sum_compBinary_of_mem i.2) (sum_compBinary_of_mem hstd) =
        M.submatrix
          (fun x ↦ rowF (repeatIdx (compBinary i.1)
            (Fin.cast (sum_compBinary_of_mem i.2).symm x)))
          (fun y ↦ colF (repeatIdx (compBinary (standardInput n r))
            (Fin.cast (sum_compBinary_of_mem hstd).symm y))) := by
      ext x y; simp [repeatSquare_apply]
    rw [hsub]
    exact permanent_submatrix_eq_permanent_repeatSquare M _ _ _ _ _ _
      (hrow_comp (n - r) (compBinary i.1) (sum_compBinary_of_mem i.2)) hcol_second
  rw [hf1, hf2]

/-- Generalized row Laplace expansion of `Per(M_{(q, s), t})` along the `r` rows corresponding to
`q` (Eqs. `expandV`–`expandV2`, `main.tex:1196-1219`). -/
private lemma permanent_repeatSquare_concat_standard_rows {m n k r : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin m) R) (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n)
    (q : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    (repeatSquare M (concatIndex hk q.1 s.1) (standardInput m n)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr q.2 s.2))
        (sum_standardInput hn)).permanent =
      ∑ j ∈ (binaryVec n r).attach,
        (repeatSquare M (padRight hk q.1) (padRight hn j.1)
          (by rw [sum_padRight, q.sum_eq])
          (by rw [sum_padRight, sum_of_mem_binaryVec j.2])).permanent *
        (repeatSquare M (padLeft hk s.1) (padRight hn (compBinary j.1))
          (by rw [sum_padLeft, s.sum_eq])
          (by rw [sum_padRight, sum_compBinary_of_mem j.2])).permanent := by
  rw [← permanent_repeatSquare_transpose M,
    permanent_repeatSquare_standard_concat_cols Mᵀ hn hk hr q s]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [permanent_repeatSquare_transpose M, permanent_repeatSquare_transpose M]

/-- Helper for Eq. `main.tex:1247`: `repeatSquare` of `overlapMatUTilde` matches the
complementary `Uᴴ` permanent. -/
private lemma permanent_repeatSquare_overlapMatUTilde {m n k r : ℕ}
    (U : Matrix (Fin m) (Fin m) ℂ) (hn : n ≤ m) (hk : k ≤ m)
    (i : Fin n → ℕ) (hi : i ∈ binaryVec n r) (s : FockIndex (m - k) (n - r)) :
    (repeatSquare (overlapMatUTilde U hn hk i hi) (fun _ : Fin (n - r) ↦ 1) s.1
        (by simp) s.sum_eq).permanent =
      (repeatSquare Uᴴ (padRight hn (compBinary i)) (padLeft hk s.1)
        (by rw [sum_padRight, sum_compBinary_of_mem hi])
        (by rw [sum_padLeft, s.sum_eq])).permanent := by
  have hone : ∑ _ : Fin (n - r), (1 : ℕ) = n - r := by simp
  have hpi : ∑ a, padRight hn (compBinary i) a = n - r := by
    rw [sum_padRight, sum_compBinary_of_mem hi]
  let rU : Fin (n - r) → Fin m := fun x ↦
    repeatIdx (padRight hn (compBinary i)) (Fin.cast hpi.symm x)
  let cU : Fin (m - k) → Fin m := fun y ↦ Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k y)
  have hsub : repeatSquare (overlapMatUTilde U hn hk i hi) (fun _ : Fin (n - r) ↦ 1) s.1
      hone s.sum_eq =
      Uᴴ.submatrix
        (fun x ↦ rU (repeatIdx (fun _ : Fin (n - r) ↦ 1) (Fin.cast hone.symm x)))
        (fun y ↦ cU (repeatIdx s.1 (Fin.cast s.sum_eq.symm y))) := by
    ext x y
    simp [repeatSquare_apply, overlapMatUTilde, rU, cU]
  rw [hsub]
  apply permanent_submatrix_eq_permanent_repeatSquare
  · intro a
    rw [card_filter_comp rU
      (fun x : Fin (n - r) ↦ repeatIdx (fun _ : Fin (n - r) ↦ 1) (Fin.cast hone.symm x)) a]
    simp_rw [card_filter_repeatIdx_cast_eq (fun _ : Fin (n - r) ↦ 1) hone]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_repeatIdx_cast_eq (padRight hn (compBinary i)) hpi a
  · intro b
    rw [card_filter_comp cU (fun y : Fin (n - r) ↦ repeatIdx s.1 (Fin.cast s.sum_eq.symm y)) b]
    simp_rw [card_filter_repeatIdx_cast_eq s.1 s.sum_eq]
    by_cases hb : b.1 < k
    · have hfilt : (Finset.univ.filter fun y : Fin (m - k) ↦ cU y = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ h
        have hv := congrArg Fin.val h
        simp only [cU, Fin.val_cast, Fin.val_natAdd] at hv
        omega
      rw [hfilt, Finset.sum_empty]
      have hb_eq : b = Fin.castLE hk ⟨b.1, hb⟩ := by ext; rfl
      conv_rhs => rw [hb_eq]
      rw [padLeft_castLE]
    · have hfilt : (Finset.univ.filter fun y : Fin (m - k) ↦ cU y = b) =
          {⟨b.1 - k, by omega⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          cU, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [hfilt, Finset.sum_singleton]
      have hb_eq : b = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨b.1 - k, by omega⟩) := by
        ext; simp; omega
      conv_rhs => rw [hb_eq]
      rw [padLeft_natAdd]

/-- Helper for Eq. `main.tex:1247`: `repeatSquare` of `overlapMatVTilde` matches the
complementary `V` permanent. -/
private lemma permanent_repeatSquare_overlapMatVTilde {m n k r : ℕ}
    (V : Matrix (Fin m) (Fin m) ℂ) (hn : n ≤ m) (hk : k ≤ m)
    (j : Fin n → ℕ) (hj : j ∈ binaryVec n r) (s : FockIndex (m - k) (n - r)) :
    (repeatSquare (overlapMatVTilde V hn hk j hj) s.1 (fun _ : Fin (n - r) ↦ 1)
        s.sum_eq (by simp)).permanent =
      (repeatSquare V (padLeft hk s.1) (padRight hn (compBinary j))
        (by rw [sum_padLeft, s.sum_eq])
        (by rw [sum_padRight, sum_compBinary_of_mem hj])).permanent := by
  have hone : ∑ _ : Fin (n - r), (1 : ℕ) = n - r := by simp
  have hpj : ∑ a, padRight hn (compBinary j) a = n - r := by
    rw [sum_padRight, sum_compBinary_of_mem hj]
  let rV : Fin (m - k) → Fin m := fun y ↦ Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k y)
  let cV : Fin (n - r) → Fin m := fun z ↦
    repeatIdx (padRight hn (compBinary j)) (Fin.cast hpj.symm z)
  have hsub : repeatSquare (overlapMatVTilde V hn hk j hj) s.1 (fun _ : Fin (n - r) ↦ 1)
      s.sum_eq hone =
      V.submatrix
        (fun x ↦ rV (repeatIdx s.1 (Fin.cast s.sum_eq.symm x)))
        (fun y ↦ cV (repeatIdx (fun _ : Fin (n - r) ↦ 1) (Fin.cast hone.symm y))) := by
    ext x y
    simp [repeatSquare_apply, overlapMatVTilde, rV, cV]
  rw [hsub]
  apply permanent_submatrix_eq_permanent_repeatSquare
  · intro b
    rw [card_filter_comp rV (fun x : Fin (n - r) ↦ repeatIdx s.1 (Fin.cast s.sum_eq.symm x)) b]
    simp_rw [card_filter_repeatIdx_cast_eq s.1 s.sum_eq]
    by_cases hb : b.1 < k
    · have hfilt : (Finset.univ.filter fun y : Fin (m - k) ↦ rV y = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ h
        have hv := congrArg Fin.val h
        simp only [rV, Fin.val_cast, Fin.val_natAdd] at hv
        omega
      rw [hfilt, Finset.sum_empty]
      have hb_eq : b = Fin.castLE hk ⟨b.1, hb⟩ := by ext; rfl
      conv_rhs => rw [hb_eq]
      rw [padLeft_castLE]
    · have hfilt : (Finset.univ.filter fun y : Fin (m - k) ↦ rV y = b) =
          {⟨b.1 - k, by omega⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          rV, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [hfilt, Finset.sum_singleton]
      have hb_eq : b = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨b.1 - k, by omega⟩) := by
        ext; simp; omega
      conv_rhs => rw [hb_eq]
      rw [padLeft_natAdd]
  · intro a
    rw [card_filter_comp cV
      (fun y : Fin (n - r) ↦ repeatIdx (fun _ : Fin (n - r) ↦ 1) (Fin.cast hone.symm y)) a]
    simp_rw [card_filter_repeatIdx_cast_eq (fun _ : Fin (n - r) ↦ 1) hone]
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_repeatIdx_cast_eq (padRight hn (compBinary j)) hpj a

/-- **Lemma 1** (`lem:overlapS` / `lemapp:overlapS`, `main.tex:859-888, 1103-1280`):
the inner product of unnormalized output states `|ψ_p⟩` and `|ψ_q⟩` of `m`-mode interferometers
`U` and `V` with `k` adaptive measurements and outcomes `p, q ∈ Φ_{k, r}` satisfies
`⟨ψ_p | ψ_q⟩ = (√(p! q!))⁻¹ ∑_{i, j ∈ {0, 1}^n, |i| = |j| = r} Per(A^i) Per(B^j) Per(C^{i, j})`. -/
theorem lemma_overlap_adaptive {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r) :
    inner ℂ (outputState U hn hk hr p) (outputState V hn hk hr q) =
      (((Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact q.1) : ℂ))⁻¹) *
        ∑ i ∈ (binaryVec n r).attach, ∑ j ∈ (binaryVec n r).attach,
          (overlapMatA U hn hk p i.1 i.2).permanent *
          (overlapMatB V hn hk q j.1 j.2).permanent *
          (overlapMatC U V hn hk i.1 j.1 i.2 j.2).permanent := by
  rw [inner_outputState_eq_sum]
  congr 1
  have hexpand : ∀ s : FockIndex (m - k) (n - r),
      ((multiFact s.1 : ℂ)⁻¹) *
        (repeatSquare Uᴴ (standardInput m n) (concatIndex hk p.1 s.1)
          (sum_standardInput hn)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))).permanent *
        (repeatSquare V (concatIndex hk q.1 s.1) (standardInput m n)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr q.2 s.2))
          (sum_standardInput hn)).permanent =
      ∑ i ∈ (binaryVec n r).attach, ∑ j ∈ (binaryVec n r).attach,
        (overlapMatA U hn hk p i.1 i.2).permanent *
        (overlapMatB V hn hk q j.1 j.2).permanent *
        (((multiFact s.1 : ℂ)⁻¹) *
          (repeatSquare Uᴴ (padRight hn (compBinary i.1)) (padLeft hk s.1)
            (by rw [sum_padRight, sum_compBinary_of_mem i.2])
            (by rw [sum_padLeft, s.sum_eq])).permanent *
          (repeatSquare V (padLeft hk s.1) (padRight hn (compBinary j.1))
            (by rw [sum_padLeft, s.sum_eq])
            (by rw [sum_padRight, sum_compBinary_of_mem j.2])).permanent) := by
    intro s
    rw [permanent_repeatSquare_standard_concat_cols Uᴴ hn hk hr p s,
      permanent_repeatSquare_concat_standard_rows V hn hk hr q s]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [overlapMatA, overlapMatB]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hone : ∑ _ : Fin (n - r), (1 : ℕ) = n - r := by simp
  have hpercus := permanent_repeatSquare_mul
    (overlapMatUTilde U hn hk i.1 i.2) (overlapMatVTilde V hn hk j.1 j.2)
    (fun _ : Fin (n - r) ↦ 1) (fun _ : Fin (n - r) ↦ 1) hone hone
  have hC : (repeatSquare (overlapMatC U V hn hk i.1 j.1 i.2 j.2)
      (fun _ : Fin (n - r) ↦ 1) (fun _ : Fin (n - r) ↦ 1) hone hone).permanent =
      (overlapMatC U V hn hk i.1 j.1 i.2 j.2).permanent := by
    symm
    have hid : overlapMatC U V hn hk i.1 j.1 i.2 j.2 =
        (overlapMatC U V hn hk i.1 j.1 i.2 j.2).submatrix id id := by ext x y; rfl
    conv_lhs => rw [hid]
    exact permanent_submatrix_eq_permanent_repeatSquare _ id id _ _ hone hone
      (fun x ↦ by
        have h : (Finset.univ.filter fun y : Fin (n - r) ↦ id y = x) = {x} := by ext y; simp
        rw [h, Finset.card_singleton])
      (fun y ↦ by
        have h : (Finset.univ.filter fun x : Fin (n - r) ↦ id x = y) = {y} := by ext x; simp
        rw [h, Finset.card_singleton])
  rw [← hC]
  change _ = (repeatSquare (overlapMatUTilde U hn hk i.1 i.2 * overlapMatVTilde V hn hk j.1 j.2)
    (fun _ : Fin (n - r) ↦ 1) (fun _ : Fin (n - r) ↦ 1) hone hone).permanent
  rw [hpercus]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [permanent_repeatSquare_overlapMatUTilde, permanent_repeatSquare_overlapMatVTilde]

/-- Number of summands in Lemma 1 (`main.tex:890`): `|{(i, j) ∈ {0,1}^n × {0,1}^n : |i|=|j|=r}|`
equals `binom(n, r)^2`. -/
theorem card_overlap_terms (n r : ℕ) :
    ((binaryVec n r) ×ˢ (binaryVec n r)).card = (n.choose r) ^ 2 := by
  rw [Finset.card_product, card_binaryVec, sq]

/-- Worst-case upper bound on the number of summands in Lemma 1 (`main.tex:890`):
`binom(n, r)^2 ≤ 4^n`. -/
theorem card_overlap_terms_le_four_pow (n r : ℕ) :
    (n.choose r) ^ 2 ≤ 4 ^ n := by
  have h1 : n.choose r ≤ 2 ^ n := by
    by_cases hr : r ≤ n
    · calc
        n.choose r ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
      exact Nat.zero_le _
  calc
    (n.choose r) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (2 ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 4 ^ n := by norm_num

/-- Exact evaluation bridge connecting Lemma 1's permanents to Ryser's `O(2^d)` Boolean-sum formula
(`CslibFrontier.Foundations.Data.Matrix.Ryser.Matrix.permanent_eq_ryser_bool`, `main.tex:890`). -/
theorem permanent_eq_ryser_eval {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    M.permanent =
      ∑ e : Fin d → Bool,
        (∏ j : Fin d, if e j then (1 : ℂ) else -1) *
          ∏ i : Fin d, ∑ j : Fin d, if e j then M i j else 0 :=
  Matrix.permanent_eq_ryser_bool M

/-! ### Spectral norm (`l2OpNorm`) and contraction bounds for unitary submatrices -/

/-- Spectral norm (largest singular value, `L²` operator norm) of an `a × b` complex matrix
(`main.tex:1030, 1035`). -/
noncomputable def l2OpNorm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖

/-- Nonnegativity of `l2OpNorm`. -/
theorem l2OpNorm_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : 0 ≤ l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg A

/-- Matrix-vector operator-norm bound `‖A x‖₂ ≤ ‖A‖ · ‖x‖₂`. -/
theorem l2OpNorm_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (x : EuclideanSpace ℂ (Fin b)) :
    ‖(WithLp.equiv 2 (Fin a → ℂ)).symm (A *ᵥ x.ofLp)‖ ≤ l2OpNorm A * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mulVec A x

/-- Characterization of `l2OpNorm A ≤ C` via `‖A x‖₂ ≤ C ‖x‖₂` on Euclidean vectors. -/
theorem l2OpNorm_le_of_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ (Fin b),
      ‖(WithLp.equiv 2 (Fin a → ℂ)).symm (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    l2OpNorm A ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- Submultiplicativity `‖A * B‖ ≤ ‖A‖ · ‖B‖`. -/
theorem l2OpNorm_mul_le {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin b) (Fin c) ℂ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

/-- Adjoint invariance `‖Aᴴ‖ = ‖A‖`. -/
theorem l2OpNorm_conjTranspose {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) :
    l2OpNorm Aᴴ = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_conjTranspose A

/-- Transpose invariance `‖Aᵀ‖ = ‖A‖`. -/
theorem l2OpNorm_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) :
    l2OpNorm Aᵀ = l2OpNorm A := by
  have hle : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ),
      l2OpNorm Mᵀ ≤ l2OpNorm M := fun {p q} M ↦ by
    apply l2OpNorm_le_of_mulVec Mᵀ (l2OpNorm_nonneg M)
    intro x
    let xbar : EuclideanSpace ℂ (Fin p) := (WithLp.equiv 2 (Fin p → ℂ)).symm fun i ↦ star (x.ofLp i)
    have hxbar : ‖xbar‖ = ‖x‖ := by
      have hsq : ‖xbar‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [xbar]
      nlinarith [norm_nonneg xbar, norm_nonneg x]
    have hmv : ‖(WithLp.equiv 2 (Fin q → ℂ)).symm (Mᵀ *ᵥ x.ofLp)‖ =
        ‖(WithLp.equiv 2 (Fin q → ℂ)).symm (Mᴴ *ᵥ xbar.ofLp)‖ := by
      have hsq : ‖(WithLp.equiv 2 (Fin q → ℂ)).symm (Mᵀ *ᵥ x.ofLp)‖ ^ 2 =
          ‖(WithLp.equiv 2 (Fin q → ℂ)).symm (Mᴴ *ᵥ xbar.ofLp)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : (Mᴴ *ᵥ xbar.ofLp) j = star ((Mᵀ *ᵥ x.ofLp) j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
            xbar, WithLp.equiv_symm_apply, star_sum, star_mul']
        simp [hcoord]
      nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin q → ℂ)).symm (Mᵀ *ᵥ x.ofLp)),
        norm_nonneg ((WithLp.equiv 2 (Fin q → ℂ)).symm (Mᴴ *ᵥ xbar.ofLp))]
    rw [hmv, ← l2OpNorm_conjTranspose M, ← hxbar]
    exact l2OpNorm_mulVec Mᴴ xbar
  exact le_antisymm (hle A) (by simpa using hle Aᵀ)

/-- Every unitary matrix has spectral norm at most `1`. -/
theorem l2OpNorm_unitary_le_one {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) : l2OpNorm U ≤ 1 := by
  apply l2OpNorm_le_of_mulVec U zero_le_one
  intro x
  rw [one_mul]
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖(WithLp.equiv 2 (Fin m → ℂ)).symm (U *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
    have hdot : star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUhU,
        Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
    have hterm : ∀ w : Fin m → ℂ, ∀ i, (star (w i) * w i).re = ‖w i‖ ^ 2 := fun w i ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm] at hre
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa using hre
  nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin m → ℂ)).symm (U *ᵥ x.ofLp)), norm_nonneg x]

/-- Selecting a submatrix along injective row and column maps does not increase the spectral
norm. -/
theorem l2OpNorm_submatrix_injective_le {m l a b : ℕ} (M : Matrix (Fin m) (Fin l) ℂ)
    {f : Fin a → Fin m} {g : Fin b → Fin l}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    l2OpNorm (M.submatrix f g) ≤ l2OpNorm M := by
  classical
  apply l2OpNorm_le_of_mulVec (M.submatrix f g) (l2OpNorm_nonneg M)
  intro x
  let yFun : Fin l → ℂ := fun j ↦
    if h : ∃ z : Fin b, g z = j then x.ofLp (Classical.choose h) else 0
  let y : EuclideanSpace ℂ (Fin l) := (WithLp.equiv 2 (Fin l → ℂ)).symm yFun
  have hy_at : ∀ z : Fin b, yFun (g z) = x.ofLp z := fun z ↦ by
    have hex : ∃ z' : Fin b, g z' = g z := ⟨z, rfl⟩
    simp only [yFun, hex, ↓reduceDIte]
    have hch : Classical.choose hex = z := hg (Classical.choose_spec hex)
    rw [hch]
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsupp : ∑ j : Fin l, ‖y.ofLp j‖ ^ 2 =
          ∑ j ∈ Finset.univ.image g, ‖y.ofLp j‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hnot : ¬ ∃ z : Fin b, g z = j := by
          intro ⟨z, hz⟩
          exact hj (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
        simp [y, yFun, hnot]
      rw [hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [y, hy_at z]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hmv : ∀ i : Fin a, ((M.submatrix f g) *ᵥ x.ofLp) i = (M *ᵥ y.ofLp) (f i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsupp : ∑ j : Fin l, M (f i) j * y.ofLp j =
        ∑ j ∈ Finset.univ.image g, M (f i) j * y.ofLp j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hnot : ¬ ∃ z : Fin b, g z = j := by
        intro ⟨z, hz⟩
        exact hj (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
      simp [y, yFun, hnot]
    rw [hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [y, hy_at z]
  have hle_sq : ‖(WithLp.equiv 2 (Fin a → ℂ)).symm ((M.submatrix f g) *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖(WithLp.equiv 2 (Fin m → ℂ)).symm (M *ᵥ y.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin a, ‖((M.submatrix f g) *ᵥ x.ofLp) i‖ ^ 2
          = ∑ i : Fin a, ‖(M *ᵥ y.ofLp) (f i)‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hmv i]
      _ = ∑ k ∈ Finset.univ.image f, ‖(M *ᵥ y.ofLp) k‖ ^ 2 :=
            (Finset.sum_image (f := fun k ↦ ‖(M *ᵥ y.ofLp) k‖ ^ 2)
              (fun _ _ _ _ h ↦ hf h)).symm
      _ ≤ ∑ k : Fin m, ‖(M *ᵥ y.ofLp) k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
  have hle1 : ‖(WithLp.equiv 2 (Fin a → ℂ)).symm ((M.submatrix f g) *ᵥ x.ofLp)‖ ≤
      ‖(WithLp.equiv 2 (Fin m → ℂ)).symm (M *ᵥ y.ofLp)‖ := by
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin a → ℂ)).symm ((M.submatrix f g) *ᵥ x.ofLp)),
      norm_nonneg ((WithLp.equiv 2 (Fin m → ℂ)).symm (M *ᵥ y.ofLp))]
  calc
    ‖(WithLp.equiv 2 (Fin a → ℂ)).symm ((M.submatrix f g) *ᵥ x.ofLp)‖
        ≤ ‖(WithLp.equiv 2 (Fin m → ℂ)).symm (M *ᵥ y.ofLp)‖ := hle1
    _ ≤ l2OpNorm M * ‖y‖ := l2OpNorm_mulVec M y
    _ = l2OpNorm M * ‖x‖ := by rw [hy_norm]

/-- Every submatrix of a unitary matrix (with distinct rows and columns) has spectral norm at most
`1` (`main.tex:1057`). -/
theorem l2OpNorm_submatrix_unitary_le_one {m a b : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {f : Fin a → Fin m} {g : Fin b → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    l2OpNorm (U.submatrix f g) ≤ 1 :=
  (l2OpNorm_submatrix_injective_le U hf hg).trans (l2OpNorm_unitary_le_one hU)

/-- For unitary `U` and `V`, the `(n - r) × (n - r)` matrix `C^{i, j}` in Lemma 1 has spectral
norm at most `1`. -/
theorem l2OpNorm_overlapMatC_le_one {m n k r : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (i j : Fin n → ℕ)
    (hi : i ∈ binaryVec n r) (hj : j ∈ binaryVec n r) :
    l2OpNorm (overlapMatC U V hn hk i j hi hj) ≤ 1 := by
  have hpi : ∑ a, padRight hn (compBinary i) a = n - r := by
    rw [sum_padRight, sum_compBinary_of_mem hi]
  have hpj : ∑ a, padRight hn (compBinary j) a = n - r := by
    rw [sum_padRight, sum_compBinary_of_mem hj]
  have hpad_le : ∀ (v : Fin n → ℕ), (∀ x, v x ≤ 1) → ∀ a : Fin m, padRight hn v a ≤ 1 := by
    intro v hv a
    by_cases ha : a.1 < n
    · have ha_eq : a = Fin.castLE hn ⟨a.1, ha⟩ := by ext; rfl
      conv_lhs => rw [ha_eq]
      rw [padRight_castLE]
      exact hv _
    · have ha_eq : a = Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd n ⟨a.1 - n, by omega⟩) := by
        ext; simp; omega
      conv_lhs => rw [ha_eq]
      rw [padRight_natAdd]
      exact Nat.zero_le 1
  have hnat_inj : Function.Injective (fun y : Fin (m - k) ↦
      Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k y)) := fun y₁ y₂ h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_cast, Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  have hri : Function.Injective (fun x : Fin (n - r) ↦
      repeatIdx (padRight hn (compBinary i)) (Fin.cast hpi.symm x)) := by
    intro x₁ x₂ h
    exact Fin.cast_injective _ (repeatIdx_injective_of_le_one
      (hpad_le (compBinary i) (mem_binaryVec.mp (compBinary_mem_binaryVec hi)).2) h)
  have hrj : Function.Injective (fun z : Fin (n - r) ↦
      repeatIdx (padRight hn (compBinary j)) (Fin.cast hpj.symm z)) := by
    intro z₁ z₂ h
    exact Fin.cast_injective _ (repeatIdx_injective_of_le_one
      (hpad_le (compBinary j) (mem_binaryVec.mp (compBinary_mem_binaryVec hj)).2) h)
  have hUh : Uᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  have h1 : l2OpNorm (overlapMatUTilde U hn hk i hi) ≤ 1 :=
    l2OpNorm_submatrix_unitary_le_one hUh hri hnat_inj
  have h2 : l2OpNorm (overlapMatVTilde V hn hk j hj) ≤ 1 :=
    l2OpNorm_submatrix_unitary_le_one hV hnat_inj hrj
  calc
    l2OpNorm (overlapMatC U V hn hk i j hi hj)
        ≤ l2OpNorm (overlapMatUTilde U hn hk i hi) * l2OpNorm (overlapMatVTilde V hn hk j hj) :=
          l2OpNorm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (l2OpNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! ### Normalized overlap (`main.tex:918`) -/

/-- Normalized overlap of adaptive output states (`main.tex:918`):
`|⟨ψ_p | ψ_q⟩|^2 / (⟨ψ_p | ψ_p⟩ ⟨ψ_q | ψ_q⟩)`. -/
noncomputable def normalizedOverlap {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r) : ℝ :=
  ‖inner ℂ (outputState U hn hk hr p) (outputState V hn hk hr q)‖ ^ 2 /
    (‖outputState U hn hk hr p‖ ^ 2 * ‖outputState V hn hk hr q‖ ^ 2)

/-- Nonnegativity of `normalizedOverlap`. -/
theorem normalizedOverlap_nonneg {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r) :
    0 ≤ normalizedOverlap U V hn hk hr p q := by
  unfold normalizedOverlap
  positivity

/-- Upper bound `normalizedOverlap ≤ 1` by Cauchy–Schwarz. -/
theorem normalizedOverlap_le_one {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r) :
    normalizedOverlap U V hn hk hr p q ≤ 1 := by
  unfold normalizedOverlap
  by_cases h0 : ‖outputState U hn hk hr p‖ ^ 2 * ‖outputState V hn hk hr q‖ ^ 2 = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : 0 < ‖outputState U hn hk hr p‖ ^ 2 * ‖outputState V hn hk hr q‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (outputState U hn hk hr p) (outputState V hn hk hr q)
    calc
      ‖inner ℂ (outputState U hn hk hr p) (outputState V hn hk hr q)‖ ^ 2
          ≤ (‖outputState U hn hk hr p‖ * ‖outputState V hn hk hr q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖outputState U hn hk hr p‖ ^ 2 * ‖outputState V hn hk hr q‖ ^ 2 := mul_pow _ _ 2

/-- Whenever `|ψ_p⟩ ≠ 0` and `|ψ_q⟩ ≠ 0`, `normalizedOverlap` equals the squared inner product of
the unit-normalized physical output states `(‖ψ_p‖⁻¹) |ψ_p⟩` and `(‖ψ_q‖⁻¹) |ψ_q⟩`
(`main.tex:813, 918`). -/
theorem normalizedOverlap_eq_inner_normalized {m n k r : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p q : FockIndex k r)
    (hp : outputState U hn hk hr p ≠ 0) (hq : outputState V hn hk hr q ≠ 0) :
    normalizedOverlap U V hn hk hr p q =
      ‖inner ℂ (((‖outputState U hn hk hr p‖⁻¹ : ℝ) : ℂ) • outputState U hn hk hr p)
        (((‖outputState V hn hk hr q‖⁻¹ : ℝ) : ℂ) • outputState V hn hk hr q)‖ ^ 2 := by
  unfold normalizedOverlap
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have hp0 : ‖outputState U hn hk hr p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hq0 : ‖outputState V hn hk hr q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp [hp0, hq0]

/-- Rewriting the denominator of `normalizedOverlap` in terms of `adapProb`
(`main.tex:822, 918`). -/
theorem normalizedOverlap_eq_adapProb_div {m n k r : ℕ}
    (𝒰 𝒱 : AdaptiveInterferometer m k) (hn : n ≤ m) (hr : r ≤ n) (p q : FockIndex k r) :
    normalizedOverlap (𝒰.unitaryAt p.1) (𝒱.unitaryAt q.1) hn 𝒰.hk hr p q =
      ‖inner ℂ (outputState (𝒰.unitaryAt p.1) hn 𝒰.hk hr p)
          (outputState (𝒱.unitaryAt q.1) hn 𝒱.hk hr q)‖ ^ 2 /
        (adapProb 𝒰 hn hr p * adapProb 𝒱 hn hr q) := by
  unfold normalizedOverlap
  rw [norm_outputState_sq_eq_adapProb 𝒰 hn hr p, norm_outputState_sq_eq_adapProb 𝒱 hn hr q]

/-- Self-overlap of any nonzero adaptive output state equals `1`. -/
theorem normalizedOverlap_self {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p : FockIndex k r)
    (hp : 0 < ‖outputState U hn hk hr p‖ ^ 2) :
    normalizedOverlap U U hn hk hr p p = 1 := by
  unfold normalizedOverlap
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq]
  exact div_self (mul_ne_zero hp.ne' hp.ne')

end Papers.arxiv_2102_04579

end
