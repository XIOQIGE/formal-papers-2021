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

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Dot-Product Functional Bounds, Path Kernel Sums, and Path Asymptotics over $F^d$

Bilinear character-sum estimates for the dot-product kernel, smoothing bounds for the mean-zero
dot-product incidence operator, kernel-sum representations of path counts, the Blakley–Roy lower
bound for paths in symmetric nonnegative kernels, recursive odd/even path decompositions, and
asymptotic path counts on dot-product graphs over arbitrary finite fields (`arXiv:2101.00748v1`).

All results hold over an arbitrary finite field $F$ without characteristic restrictions or
decidable-equality typeclasses on public signatures.

## Main declarations

- **Dot-product bilinear functional, edge bound, and smoothing**:
  - `Papers.arxiv_2101_00748.abs_sum_prodKernel_sub_le`: bilinear dot-product remainder bound
    $|\sum_{x, y} f(x) g(y) D_t(x, y) - |F|^{-1} \|f\|_{\ell^1} \|g\|_{\ell^1}| \le
    \|f\|_{\ell^2} \|g\|_{\ell^2} |F|^{(d - 1)/2}$ for $t \ne 0$ and $f, g \ge 0$.
  - `Papers.arxiv_2101_00748.abs_prodPathCount_one_sub_le`: Hart–Iosevich edge-count bound
    $|\mathcal{P}_1^{\mathrm{prod}}(E) - |E|^2 |F|^{-1}| \le |F|^{(d - 1)/2} |E|$.
  - `Papers.arxiv_2101_00748.abs_l2Inner_zeroMeanEdgeOp_dotProduct_le`: finite-field Sobolev
    bound $|\langle T_{t, 0}^{\mathrm{prod}} f, g \rangle| \le
    |F|^{(d - 1)/2} \|f\|_{\ell^2} \|g\|_{\ell^2}$ for $t \ne 0$.
  - `Papers.arxiv_2101_00748.isSmoothingOfOrder_dotProduct`: the dot-product operator is
    smoothing of order $(d - 1) / 2$ with uniform constant $1$ for $d \ge 2$ and $t \ne 0$.
- **Kernel-sum representations and Blakley–Roy path lower bounds**:
  - `Papers.arxiv_2101_00748.prodPathCount_eq_sum_prodKernel`,
    `Papers.arxiv_2101_00748.distPathCount_eq_sum_distKernel`: path counts expressed as sums of
    products of set indicators and $\{0, 1\}$ edge kernels.
  - `Papers.arxiv_2101_00748.sum_path_prod_ge_pow_div`: Blakley–Roy inequality
    $(\sum_{x, y \in E} K(x, y))^k / |E|^{k - 1} \le \sum_{x \in E^{k + 1}} \prod_i K(x_i, x_{i+1})$
    for any nonempty finite set $E$ and symmetric nonnegative kernel $K$.
  - `Papers.arxiv_2101_00748.prodPathCount_ge_pow_one_div`,
    `Papers.arxiv_2101_00748.distPathCount_ge_pow_one_div`: path lower bounds
    $\mathcal{P}_1(E)^k / |E|^{k - 1} \le \mathcal{P}_k(E)$ for dot-product and distance graphs.
- **Recursive path decompositions, upper bound, and asymptotic**:
  - `Papers.arxiv_2101_00748.abs_prodPathCount_odd_sub_le`,
    `Papers.arxiv_2101_00748.abs_prodPathCount_even_sub_le`: recursive odd and even path
    decomposition estimates for $\mathcal{P}_{2k + 1}^{\mathrm{prod}}(E)$ and
    $\mathcal{P}_{2k}^{\mathrm{prod}}(E)$.
  - `Papers.arxiv_2101_00748.prodPathCount_le_card_mul_pow`: inductive upper bound
    $\mathcal{P}_k^{\mathrm{prod}}(E) \le |E| ((|E| + |F|^{(d + 1)/2}) / |F|)^k$.
  - `Papers.arxiv_2101_00748.abs_prodPathCount_sub_le_of_le`,
    `Papers.arxiv_2101_00748.abs_prodPathCount_sub_le`: asymptotic path count
    $|\mathcal{P}_k^{\mathrm{prod}}(E) - |E|^{k + 1} / |F|^k| \le
    (k / \log 2) |F|^{(d + 1)/2} (|E|^k / |F|^k)$ when $|E|$ exceeds
    $(k / \log 2) |F|^{(d + 1)/2}$.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`):
  - Section 1 (, ,
    , , `main.tex:132-137, 257-270`):
    `abs_prodPathCount_one_sub_le`, `abs_l2Inner_zeroMeanEdgeOp_dotProduct_le`,
    `isSmoothingOfOrder_dotProduct`.
  - Section 2 (, , ,
    `main.tex:279-420`): `abs_sum_prodKernel_sub_le`, `prodPathCount_eq_sum_prodKernel`,
    `distPathCount_eq_sum_distKernel`, `sum_path_prod_ge_pow_div`,
    `prodPathCount_ge_pow_one_div`, `distPathCount_ge_pow_one_div`,
    `abs_prodPathCount_odd_sub_le`, `abs_prodPathCount_even_sub_le`,
    `prodPathCount_le_card_mul_pow`, `abs_prodPathCount_sub_le_of_le`,
    `abs_prodPathCount_sub_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Kernel-sum representations of path counts -/

section PathKernelSums

private lemma ncard_path_eq_sum_piFinset {α : Type*} (E : Finset α) (R : α → α → Prop)
    (K : α → α → ℝ) (h1 : ∀ x y, R x y → K x y = 1) (h0 : ∀ x y, ¬R x y → K x y = 0) (k : ℕ) :
    ({x : Fin (k + 1) → α |
        (∀ i, x i ∈ E) ∧ ∀ i : Fin k, R (x i.castSucc) (x i.succ)}.ncard : ℝ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ E),
        ∏ i : Fin k, K (x i.castSucc) (x i.succ) := by
  classical
  let P : Finset (Fin (k + 1) → α) := Fintype.piFinset (fun _ : Fin (k + 1) ↦ E)
  let S := P.filter fun x ↦ ∀ i : Fin k, R (x i.castSucc) (x i.succ)
  have hcoe : (S : Set (Fin (k + 1) → α)) =
      {x : Fin (k + 1) → α | (∀ i, x i ∈ E) ∧ ∀ i : Fin k, R (x i.castSucc) (x i.succ)} := by
    ext x; simp [S, P]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [Nat.cast_one]
    exact (Finset.prod_eq_one fun i _ ↦ h1 _ _ (hx i)).symm
  · rw [Nat.cast_zero]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ _ hi)).symm

private lemma sum_piFinset_eq_sum_setIndicator {α : Type*} [Fintype α] (E : Finset α) (k : ℕ)
    (G : (Fin (k + 1) → α) → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ E), G x) =
      ∑ x : Fin (k + 1) → α, (∏ i : Fin (k + 1), setIndicator E (x i)) * G x := by
  classical
  have hterm : ∀ x : Fin (k + 1) → α,
      (∏ i : Fin (k + 1), setIndicator E (x i)) * G x =
        if x ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ E) then G x else 0 := by
    intro x
    split_ifs with hx
    · have hx' : ∀ i, x i ∈ E := Fintype.mem_piFinset.mp hx
      rw [Finset.prod_eq_one (fun i _ ↦ setIndicator_of_mem (hx' i)), one_mul]
    · have hx' : ¬∀ i, x i ∈ E := fun h ↦ hx (Fintype.mem_piFinset.mpr h)
      push Not at hx'
      obtain ⟨i, hi⟩ := hx'
      rw [Finset.prod_eq_zero (f := fun j ↦ setIndicator E (x j)) (Finset.mem_univ i)
        (setIndicator_of_notMem hi), zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_piFinset_two_eq {α : Type*} (E : Finset α) (K : α → α → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ E), ∏ i : Fin 1, K (x i.castSucc) (x i.succ)) =
      ∑ u ∈ E, ∑ v ∈ E, K u v := by
  let e : (Fin 2 → ↥E) ≃ ↥(Fintype.piFinset fun _ : Fin 2 ↦ E) :=
    { toFun := fun w ↦ ⟨fun i ↦ (w i).1, Fintype.mem_piFinset.mpr fun i ↦ (w i).2⟩
      invFun := fun x ↦ fun i ↦ ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : (↥E × ↥E) ≃ (Fin 2 → ↥E) :=
    { toFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2)
      invFun := fun w ↦ (w 0, w 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext (Fin.cases rfl fun i ↦ by rw [Fin.eq_zero i]; rfl) }
  rw [← Finset.sum_coe_sort (Fintype.piFinset fun _ : Fin 2 ↦ E), ← e.sum_comp, ← e2.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [Fin.prod_univ_one]
  change (∑ u : ↥E, ∑ v : ↥E, K u.1 v.1) = ∑ u ∈ E, ∑ v ∈ E, K u v
  rw [Finset.sum_coe_sort E (fun u ↦ ∑ v : ↥E, K u v.1)]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort E (fun v ↦ K u v)

/-- Kernel-sum representation of the dot-product path count $\mathcal{P}_k^{\mathrm{prod}}(E)$ over
a finite semiring. -/
theorem prodPathCount_eq_sum_prodKernel {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    (prodPathCount E t k : ℝ) =
      ∑ x : Fin (k + 1) → Fin d → F,
        (∏ i : Fin (k + 1), setIndicator E (x i)) *
          ∏ i : Fin k, prodKernel t (x i.castSucc) (x i.succ) := by
  rw [prodPathCount_def]
  simp_rw [isProdPathTuple_def]
  rw [ncard_path_eq_sum_piFinset E (fun u v ↦ u ⬝ᵥ v = t) (prodKernel t)
    (fun _ _ ↦ prodKernel_of_eq) (fun _ _ ↦ prodKernel_of_ne), sum_piFinset_eq_sum_setIndicator]

/-- Kernel-sum representation of the distance path count $\mathcal{P}_k^{\mathrm{dist}}(E)$ over a
finite ring. -/
theorem distPathCount_eq_sum_distKernel {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    (distPathCount E t k : ℝ) =
      ∑ x : Fin (k + 1) → Fin d → F,
        (∏ i : Fin (k + 1), setIndicator E (x i)) *
          ∏ i : Fin k, distKernel t (x i.castSucc) (x i.succ) := by
  rw [distPathCount_def]
  simp_rw [isDistPathTuple_def]
  rw [ncard_path_eq_sum_piFinset E (fun u v ↦ sqDist u v = t) (distKernel t)
    (fun _ _ ↦ distKernel_of_eq) (fun _ _ ↦ distKernel_of_ne), sum_piFinset_eq_sum_setIndicator]

private lemma prodPathCount_one_eq_sum_prodKernel {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    (prodPathCount E t 1 : ℝ) =
      ∑ x : Fin d → F, ∑ y : Fin d → F, setIndicator E x * setIndicator E y * prodKernel t x y := by
  classical
  rw [prodPathCount_def]
  simp_rw [isProdPathTuple_def]
  rw [ncard_path_eq_sum_piFinset E (fun u v ↦ u ⬝ᵥ v = t) (prodKernel t)
    (fun _ _ ↦ prodKernel_of_eq) (fun _ _ ↦ prodKernel_of_ne), sum_piFinset_two_eq]
  have houter : ∀ x : Fin d → F,
      (∑ y : Fin d → F, setIndicator E x * setIndicator E y * prodKernel t x y) =
        if x ∈ E then ∑ y ∈ E, prodKernel t x y else 0 := by
    intro x
    split_ifs with hx
    · simp_rw [setIndicator_of_mem hx, one_mul]
      have hy : ∀ y : Fin d → F, setIndicator E y * prodKernel t x y =
          if y ∈ E then prodKernel t x y else 0 := fun y ↦ by
        split_ifs with hyE
        · rw [setIndicator_of_mem hyE, one_mul]
        · rw [setIndicator_of_notMem hyE, zero_mul]
      simp_rw [hy, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp_rw [setIndicator_of_notMem hx, zero_mul, Finset.sum_const_zero]
  simp_rw [houter, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end PathKernelSums

/-! ### 2. Dot-product bilinear functional bound and smoothing -/

section DotProductBilinear

private lemma prodKernel_eq_char_sum {F : Type*} [Field F] [Fintype F] {d : ℕ} (t : F)
    (x y : Fin d → F) :
    (prodKernel t x y : ℂ) =
      (Fintype.card F : ℂ)⁻¹ *
        ∑ α : F, AddChar.FiniteField.stdAddChar F (α * (x ⬝ᵥ y - t)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hψ := AddChar.FiniteField.isPrimitive_stdAddChar F
  by_cases hxy : x ⬝ᵥ y = t
  · rw [prodKernel_of_eq hxy, Complex.ofReal_one, sub_eq_zero.mpr hxy]; simp [hq]
  · rw [prodKernel_of_ne hxy, Complex.ofReal_zero]
    have hsum : ∑ α : F, AddChar.FiniteField.stdAddChar F (α * (x ⬝ᵥ y - t)) = 0 := by
      have hmul := AddChar.sum_eq_zero_of_ne_one (hψ (sub_ne_zero.mpr hxy))
      simpa only [AddChar.mulShift_apply, mul_comm (x ⬝ᵥ y - t)] using hmul
    rw [hsum, mul_zero]

private lemma sum_units_dilation_nonneg {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (g : (Fin d → F) → ℝ) :
    0 ≤ ∑ a ∈ (Finset.univ : Finset F).erase 0, ∑ y : Fin d → F, g y * g (a • y) := by
  let U0 : Finset F := (Finset.univ : Finset F).erase 0
  have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hU0_pos : (0 : ℝ) < (U0.card : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    exact Nat.cast_pos.mpr (by omega)
  have hscale : (U0.card : ℝ) * (∑ a ∈ U0, ∑ y : Fin d → F, g y * g (a • y)) =
      ∑ y : Fin d → F, (∑ b ∈ U0, g (b • y)) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    have hb_step : ∀ b ∈ U0, (∑ a ∈ U0, ∑ y : Fin d → F, g y * g (a • y)) =
        ∑ y : Fin d → F, g (b • y) * ∑ c ∈ U0, g (c • y) := by
      intro b hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      let ey : (Fin d → F) ≃ (Fin d → F) :=
        { toFun := (b • ·), invFun := (b⁻¹ • ·)
          left_inv := inv_smul_smul₀ hb0, right_inv := smul_inv_smul₀ hb0 }
      have h1 : ∀ a ∈ U0, (∑ y : Fin d → F, g y * g (a • y)) =
          ∑ y : Fin d → F, g (b • y) * g ((a * b) • y) := fun a _ ↦ by
        rw [← ey.sum_comp]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [ey, smul_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun a _ ↦ a * b)
        (fun a ha ↦ Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.ne_of_mem_erase ha) hb0,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ hEq ↦ mul_right_cancel₀ hb0 hEq)
        (fun c hc ↦ ⟨c * b⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.ne_of_mem_erase hc)
          (inv_ne_zero hb0), Finset.mem_univ _⟩, inv_mul_cancel_right₀ hb0 c⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hb_step, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, sq]
  have hsq_nonneg : 0 ≤ ∑ y : Fin d → F, (∑ b ∈ U0, g (b • y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← hscale] at hsq_nonneg
  exact nonneg_of_mul_nonneg_right hsq_nonneg hU0_pos

private lemma sum_norm_sq_char_dotProduct_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {t : F} (ht : t ≠ 0) (g : (Fin d → F) → ℝ) :
    (∑ x : Fin d → F,
        ‖∑ α ∈ (Finset.univ : Finset F).erase 0,
          ∑ y : Fin d → F,
            (g y : ℂ) * AddChar.FiniteField.stdAddChar F (α * (x ⬝ᵥ y - t))‖ ^ 2) ≤
      (Fintype.card F : ℝ) ^ (d + 1) * l2Norm g ^ 2 := by
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hchar_pos : 0 < ringChar F := (CharP.char_is_prime F _).pos
  let U0 : Finset F := (Finset.univ : Finset F).erase 0
  let H : (Fin d → F) → ℂ := fun x ↦
    ∑ α ∈ U0, ∑ y : Fin d → F, (g y : ℂ) * ψ (α * (x ⬝ᵥ y - t))
  let S : F → ℝ := fun a ↦ ∑ y : Fin d → F, g y * g (a • y)
  have hident_C : ((∑ x : Fin d → F, ‖H x‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) ^ d *
        (((U0.card : ℝ) * S 1) - ∑ a ∈ U0.erase 1, S a) : ℝ) : ℂ) := by
    push_cast
    have hnorm_sq : ∀ x : Fin d → F, (‖H x‖ : ℂ) ^ 2 = H x * starRingEnd ℂ (H x) := fun x ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp_rw [hnorm_sq]
    have hexpand : ∀ x : Fin d → F, H x * starRingEnd ℂ (H x) =
        ∑ α ∈ U0, ∑ α' ∈ U0, ∑ y : Fin d → F, ∑ y' : Fin d → F,
          (g y : ℂ) * (g y' : ℂ) * ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x) := by
      intro x
      simp only [H, map_sum, map_mul, Complex.conj_ofReal, AddChar.starComp_apply hchar_pos,
        AddChar.inv_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      have harg : α * (x ⬝ᵥ y - t) + -(α' * (x ⬝ᵥ y' - t)) =
          t * (α' - α) + ((α • y - α' • y') ⬝ᵥ x) := by
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          dotProduct_comm y x, dotProduct_comm y' x]; ring
      have hmulψ : ψ (α * (x ⬝ᵥ y - t)) * ψ (-(α' * (x ⬝ᵥ y' - t))) =
          ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x) := by
        rw [← ψ.map_add_eq_mul, harg, ψ.map_add_eq_mul]
      calc ((g y : ℂ) * ψ (α * (x ⬝ᵥ y - t))) * ((g y' : ℂ) * ψ (-(α' * (x ⬝ᵥ y' - t))))
          = (g y : ℂ) * (g y' : ℂ) * (ψ (α * (x ⬝ᵥ y - t)) * ψ (-(α' * (x ⬝ᵥ y' - t)))) := by ring
        _ = (g y : ℂ) * (g y' : ℂ) * ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x) := by
          rw [hmulψ]; ring
    simp_rw [hexpand]
    have hcomm_x :
        (∑ x : Fin d → F, ∑ α ∈ U0, ∑ α' ∈ U0, ∑ y : Fin d → F, ∑ y' : Fin d → F,
            (g y : ℂ) * (g y' : ℂ) * ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x)) =
          ∑ α ∈ U0, ∑ α' ∈ U0, ∑ y : Fin d → F, ∑ y' : Fin d → F, ∑ x : Fin d → F,
            (g y : ℂ) * (g y' : ℂ) * ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [hcomm_x]
    have hinner_x : ∀ (α α' : F) (y y' : Fin d → F),
        (∑ x : Fin d → F,
            (g y : ℂ) * (g y' : ℂ) * ψ (t * (α' - α)) * ψ ((α • y - α' • y') ⬝ᵥ x)) =
          (Fintype.card F : ℂ) ^ d *
            (ψ (t * (α' - α)) * if α • y = α' • y' then (g y : ℂ) * (g y' : ℂ) else 0) := by
      intro α α' y y'
      rw [← Finset.mul_sum, AddChar.sum_apply_dotProduct hψ, Fintype.card_fin]
      simp_rw [sub_eq_zero]
      split_ifs <;> ring
    simp_rw [hinner_x, ← Finset.mul_sum]
    congr 1
    have hy_collapse : ∀ α ∈ U0, ∀ α' ∈ U0,
        (∑ y : Fin d → F, ∑ y' : Fin d → F,
            if α • y = α' • y' then (g y : ℂ) * (g y' : ℂ) else 0) =
          (S ((α')⁻¹ * α) : ℂ) := by
      intro α _ α' hα'
      have hα'0 : α' ≠ 0 := Finset.ne_of_mem_erase hα'
      simp only [S, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have heq_iff : ∀ y' : Fin d → F, (α • y = α' • y') ↔ (((α')⁻¹ * α) • y = y') := by
        intro y'
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← smul_smul, h, inv_smul_smul₀ hα'0]
        · rw [← h, ← smul_smul, smul_inv_smul₀ hα'0]
      simp_rw [heq_iff]
      rw [Finset.sum_ite_eq Finset.univ (((α')⁻¹ * α) • y)]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hcollapse2 :
        (∑ α ∈ U0, ∑ α' ∈ U0, ψ (t * (α' - α)) *
            ∑ y : Fin d → F, ∑ y' : Fin d → F,
              if α • y = α' • y' then (g y : ℂ) * (g y' : ℂ) else 0) =
          ∑ α' ∈ U0, ∑ α ∈ U0, ψ (t * (α' - α)) * (S ((α')⁻¹ * α) : ℂ) := by
      rw [Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun α' hα' ↦ by
        rw [hy_collapse α hα α' hα']]
      exact Finset.sum_comm
    rw [hcollapse2]
    have hreindex_a : ∀ α' ∈ U0, (∑ α ∈ U0, ψ (t * (α' - α)) * (S ((α')⁻¹ * α) : ℂ)) =
        ∑ a ∈ U0, ψ (α' * (t * (1 - a))) * (S a : ℂ) := by
      intro α' hα'
      have hα'0 : α' ≠ 0 := Finset.ne_of_mem_erase hα'
      refine Finset.sum_bij (fun α _ ↦ (α')⁻¹ * α)
        (fun α hα ↦ Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hα'0)
          (Finset.ne_of_mem_erase hα), Finset.mem_univ _⟩)
        (fun α₁ _ α₂ _ hEq ↦ by
          rw [← mul_inv_cancel_left₀ hα'0 α₁, hEq, mul_inv_cancel_left₀ hα'0])
        (fun a ha ↦ ⟨α' * a, Finset.mem_erase.mpr ⟨mul_ne_zero hα'0
          (Finset.ne_of_mem_erase ha), Finset.mem_univ _⟩, inv_mul_cancel_left₀ hα'0 a⟩)
        (fun α _ ↦ ?_)
      congr 2
      linear_combination t * mul_inv_cancel_left₀ hα'0 α
    rw [Finset.sum_congr rfl hreindex_a, Finset.sum_comm]
    have h1_mem : (1 : F) ∈ U0 := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have ha1 : (∑ α' ∈ U0, ψ (α' * (t * (1 - 1))) * (S 1 : ℂ)) = (U0.card : ℂ) * (S 1 : ℂ) := by
      simp
    have ha_ne : ∀ a ∈ U0.erase 1,
        (∑ α' ∈ U0, ψ (α' * (t * (1 - a))) * (S a : ℂ)) = -(S a : ℂ) := by
      intro a ha
      have hb : t * (1 - a) ≠ 0 :=
        mul_ne_zero ht (sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm)
      rw [← Finset.sum_mul, AddChar.sum_mulShift_erase_zero_of_ne_zero hψ hb, neg_one_mul]
    rw [ha1, Finset.sum_congr rfl ha_ne, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [Complex.ofReal_injective hident_C]
  have hcard_U0 : (U0.card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have h1_mem : (1 : F) ∈ U0 := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  have hS1_add : S 1 + ∑ a ∈ U0.erase 1, S a = ∑ a ∈ U0, S a := Finset.add_sum_erase U0 S h1_mem
  have hS1_eq : S 1 = l2Norm g ^ 2 := by
    rw [sq_l2Norm]; exact Finset.sum_congr rfl fun y _ ↦ by rw [one_smul, sq]
  have hsum_nonneg : 0 ≤ ∑ a ∈ U0, S a := sum_units_dilation_nonneg g
  have hinner_le : (U0.card : ℝ) * S 1 - ∑ a ∈ U0.erase 1, S a ≤
      (Fintype.card F : ℝ) * l2Norm g ^ 2 := by rw [hcard_U0, ← hS1_eq]; linarith
  calc (Fintype.card F : ℝ) ^ d * ((U0.card : ℝ) * S 1 - ∑ a ∈ U0.erase 1, S a)
      ≤ (Fintype.card F : ℝ) ^ d * ((Fintype.card F : ℝ) * l2Norm g ^ 2) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = (Fintype.card F : ℝ) ^ (d + 1) * l2Norm g ^ 2 := by rw [pow_succ]; ring

private lemma abs_sum_prodKernel_sub_sum_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (f g : (Fin d → F) → ℝ) :
    |(∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * prodKernel t x y) -
        (Fintype.card F : ℝ)⁻¹ * (∑ x : Fin d → F, f x) * (∑ y : Fin d → F, g y)| ≤
      l2Norm f * l2Norm g * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  classical
  set ψ := AddChar.FiniteField.stdAddChar F with hψ_def
  let U0 : Finset F := (Finset.univ : Finset F).erase 0
  let H : (Fin d → F) → ℂ := fun x ↦ ∑ α ∈ U0, ∑ y : Fin d → F, (g y : ℂ) * ψ (α * (x ⬝ᵥ y - t))
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set R_val : ℝ := (∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * prodKernel t x y) -
    q⁻¹ * (∑ x : Fin d → F, f x) * (∑ y : Fin d → F, g y)
  have hR_C : (R_val : ℂ) = (q : ℂ)⁻¹ * ∑ x : Fin d → F, (f x : ℂ) * H x := by
    simp only [R_val, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sum]
    simp_rw [prodKernel_eq_char_sum, ← hψ_def]
    have hsplit : ∀ (x y : Fin d → F), (∑ α : F, ψ (α * (x ⬝ᵥ y - t))) =
        1 + ∑ α ∈ U0, ψ (α * (x ⬝ᵥ y - t)) := fun x y ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul, ψ.map_zero_eq_one]
    simp_rw [hsplit]
    have hxy : ∀ x : Fin d → F,
        (∑ y : Fin d → F, (f x : ℂ) * (g y : ℂ) *
            ((Fintype.card F : ℂ)⁻¹ * (1 + ∑ α ∈ U0, ψ (α * (x ⬝ᵥ y - t))))) =
          (q : ℂ)⁻¹ * (f x : ℂ) * (∑ y : Fin d → F, (g y : ℂ)) +
            (q : ℂ)⁻¹ * ((f x : ℂ) * H x) := by
      intro x
      have hH_swap : H x = ∑ y : Fin d → F, (g y : ℂ) * ∑ α ∈ U0, ψ (α * (x ⬝ᵥ y - t)) := by
        simp only [H]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hH_swap, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by simp only [q, Complex.ofReal_natCast]; ring
    simp_rw [hxy, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have habs_le : |R_val| ≤ q⁻¹ * ∑ x : Fin d → F, |f x| * ‖H x‖ := by
    have hnorm := congrArg norm hR_C
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hq_pos] at hnorm
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr hq_pos.le)
    exact le_of_eq (Finset.sum_congr rfl fun x _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hcs : (∑ x : Fin d → F, |f x| * ‖H x‖) ^ 2 ≤ l2Norm f ^ 2 * ∑ x : Fin d → F, ‖H x‖ ^ 2 := by
    simpa only [sq_abs, sq_l2Norm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ |f x|) (fun x ↦ ‖H x‖)
  have hH_bound : ∑ x : Fin d → F, ‖H x‖ ^ 2 ≤ q ^ (d + 1) * l2Norm g ^ 2 :=
    sum_norm_sq_char_dotProduct_le ht g
  have hpow_eq : q⁻¹ ^ 2 * q ^ (d + 1) = (q ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
    have h1 : q⁻¹ ^ 2 = q ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq_pos.le]; norm_num
    have h2 : q ^ (d + 1) = q ^ ((d : ℝ) + 1) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    have h3 : (q ^ (((d : ℝ) - 1) / 2)) ^ 2 = q ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    rw [h1, h2, h3, ← Real.rpow_add hq_pos]; congr 1; ring
  have hsq : |R_val| ^ 2 ≤ (l2Norm f * l2Norm g * q ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
    calc |R_val| ^ 2 ≤ (q⁻¹ * ∑ x : Fin d → F, |f x| * ‖H x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = q⁻¹ ^ 2 * (∑ x : Fin d → F, |f x| * ‖H x‖) ^ 2 := mul_pow _ _ 2
      _ ≤ q⁻¹ ^ 2 * (l2Norm f ^ 2 * ∑ x : Fin d → F, ‖H x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ q⁻¹ ^ 2 * (l2Norm f ^ 2 * (q ^ (d + 1) * l2Norm g ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_bound (sq_nonneg _)) (sq_nonneg _)
      _ = l2Norm f ^ 2 * l2Norm g ^ 2 * (q⁻¹ ^ 2 * q ^ (d + 1)) := by ring
      _ = (l2Norm f * l2Norm g * q ^ (((d : ℝ) - 1) / 2)) ^ 2 := by rw [hpow_eq]; ring
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g)) (Real.rpow_nonneg hq_pos.le _))

/-- Bilinear dot-product remainder bound for nonnegative functions on $F^d$ and nonzero target
dot product $t \ne 0$. -/
theorem abs_sum_prodKernel_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F} (ht : t ≠ 0)
    {f g : (Fin d → F) → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    |(∑ x : Fin d → F, ∑ y : Fin d → F, f x * g y * prodKernel t x y) -
        (Fintype.card F : ℝ)⁻¹ * l1Norm f * l1Norm g| ≤
      l2Norm f * l2Norm g * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  rw [l1Norm_of_nonneg hf, l1Norm_of_nonneg hg]
  exact abs_sum_prodKernel_sub_sum_le ht f g

/-- Hart–Iosevich remainder bound for the number of dot-product edges (`prodPathCount E t 1`) on a
finite subset $E \subseteq F^d$ with $t \ne 0$. -/
theorem abs_prodPathCount_one_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) :
    |(prodPathCount E t 1 : ℝ) - (E.card : ℝ) ^ 2 * (Fintype.card F : ℝ)⁻¹| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
  have hmain := abs_sum_prodKernel_sub_le ht (setIndicator_nonneg E) (setIndicator_nonneg E)
  rw [← prodPathCount_one_eq_sum_prodKernel, l1Norm_setIndicator, l2Norm_setIndicator,
    Real.mul_self_sqrt (Nat.cast_nonneg E.card)] at hmain
  have hmain' : |(prodPathCount E t 1 : ℝ) - (E.card : ℝ) ^ 2 * (Fintype.card F : ℝ)⁻¹| =
      |(prodPathCount E t 1 : ℝ) - (Fintype.card F : ℝ)⁻¹ * (E.card : ℝ) * (E.card : ℝ)| := by
    congr 1; ring
  rw [hmain', mul_comm ((Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2))]
  exact hmain

private lemma sum_prodKernel_left_of_ne_zero {F : Type*} [Field F] [Fintype F] {d : ℕ} (t : F)
    {y : Fin d → F} (hy : y ≠ 0) :
    (∑ z : Fin d → F, prodKernel t z y) = (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d := by
  classical
  set ψ := AddChar.FiniteField.stdAddChar F with hψ_def
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  apply Complex.ofReal_injective
  push_cast
  simp_rw [prodKernel_eq_char_sum, ← hψ_def, ← Finset.mul_sum]
  congr 1
  have hsplit : ∀ (z : Fin d → F) (α : F),
      ψ (α * (z ⬝ᵥ y - t)) = ψ (-(α * t)) * ψ ((α • y) ⬝ᵥ z) := fun z α ↦ by
    rw [← ψ.map_add_eq_mul]; congr 1
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm y z]; ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_dotProduct hψ, Fintype.card_fin]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro α _ hα0
    have hαy : α • y ≠ 0 := (smul_ne_zero_iff.mpr ⟨hα0, hy⟩)
    simp [hαy]
  · intro h0; exact absurd (Finset.mem_univ (0 : F)) h0

/-- Finite-field Sobolev bound for the mean-zero dot-product incidence operator at $t \ne 0$. -/
theorem abs_l2Inner_zeroMeanEdgeOp_dotProduct_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {t : F} (ht : t ≠ 0) (f g : (Fin d → F) → ℝ) :
    |l2Inner (zeroMeanEdgeOp (fun x y : Fin d → F ↦ x ⬝ᵥ y) t f) g| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by
  classical
  let f0 : (Fin d → F) → ℝ := fun y ↦ if y = 0 then 0 else f y
  have hcard_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hedge_f0 : ∀ x : Fin d → F,
      phiEdgeOp (fun u v : Fin d → F ↦ u ⬝ᵥ v) t f x =
        ∑ y : Fin d → F, prodKernel t x y * f0 y := by
    intro x
    rw [← prodEdgeOp_def, prodEdgeOp_eq_sum_prodKernel]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = 0
    · subst hy
      have h0 : x ⬝ᵥ (0 : Fin d → F) ≠ t := by rw [dotProduct_zero]; exact ht.symm
      rw [prodKernel_of_ne h0, zero_mul, zero_mul]
    · simp [f0, hy]
  have hmean_f0 :
      (Fintype.card F : ℝ) ^ (-(d : ℤ)) *
          (∑ z : Fin d → F, phiEdgeOp (fun u v : Fin d → F ↦ u ⬝ᵥ v) t f z) =
        (Fintype.card F : ℝ)⁻¹ * ∑ y : Fin d → F, f0 y := by
    simp_rw [hedge_f0]; rw [Finset.sum_comm]
    have hcol : ∀ y : Fin d → F, (∑ z : Fin d → F, prodKernel t z y * f0 y) =
        (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d * f0 y := fun y ↦ by
      by_cases hy : y = 0
      · simp [f0, hy]
      · rw [← Finset.sum_mul, sum_prodKernel_left_of_ne_zero t hy]
    simp_rw [hcol, ← Finset.mul_sum]
    have hpow_cancel : (Fintype.card F : ℝ) ^ (-(d : ℤ)) *
        ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d) = (Fintype.card F : ℝ)⁻¹ := by
      rw [← mul_comm ((Fintype.card F : ℝ) ^ d), ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ hcard_ne, neg_add_cancel, zpow_zero, one_mul]
    rw [← mul_assoc, hpow_cancel]
  have hinner_eq : l2Inner (zeroMeanEdgeOp (fun u v : Fin d → F ↦ u ⬝ᵥ v) t f) g =
      (∑ x : Fin d → F, ∑ y : Fin d → F, g x * f0 y * prodKernel t x y) -
        (Fintype.card F : ℝ)⁻¹ * (∑ x : Fin d → F, g x) * (∑ y : Fin d → F, f0 y) := by
    rw [l2Inner_def]
    simp_rw [zeroMeanEdgeOp_def, hmean_f0, hedge_f0, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    · rw [← Finset.mul_sum]; ring
  have hf0_norm : l2Norm f0 ≤ l2Norm f := by
    rw [l2Norm_def, l2Norm_def]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun y _ ↦ ?_)
    by_cases hy : y = 0
    · simp only [f0, hy, ↓reduceIte, zero_pow two_ne_zero]; exact sq_nonneg _
    · simp only [f0, hy, ↓reduceIte, le_rfl]
  rw [hinner_eq]
  calc |(∑ x : Fin d → F, ∑ y : Fin d → F, g x * f0 y * prodKernel t x y) -
        (Fintype.card F : ℝ)⁻¹ * (∑ x : Fin d → F, g x) * (∑ y : Fin d → F, f0 y)|
      ≤ l2Norm g * l2Norm f0 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) :=
        abs_sum_prodKernel_sub_sum_le ht g f0
    _ ≤ l2Norm g * l2Norm f * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf0_norm (l2Norm_nonneg g)) (by positivity)
    _ = (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g := by ring

private lemma ncard_dotProduct_left_eq_sum {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (y : Fin d → F) :
    ({z : Fin d → F | z ⬝ᵥ y = t}.ncard : ℝ) = ∑ z : Fin d → F, prodKernel t z y := by
  classical
  let S : Finset (Fin d → F) := Finset.univ.filter fun z ↦ z ⬝ᵥ y = t
  have hcoe : (S : Set (Fin d → F)) = {z : Fin d → F | z ⬝ᵥ y = t} := by ext z; simp [S]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rw [Nat.cast_one, prodKernel_of_eq hz]
  · rw [Nat.cast_zero, prodKernel_of_ne hz]

private lemma ncard_dotProduct_pair_eq_sum {F : Type*} [Semiring F] [Fintype F] {d : ℕ} (t : F) :
    ({p : (Fin d → F) × (Fin d → F) | p.1 ⬝ᵥ p.2 = t}.ncard : ℝ) =
      ∑ y : Fin d → F, ∑ z : Fin d → F, prodKernel t z y := by
  classical
  let S : Finset ((Fin d → F) × (Fin d → F)) := Finset.univ.filter fun p ↦ p.1 ⬝ᵥ p.2 = t
  have hcoe : (S : Set ((Fin d → F) × (Fin d → F))) =
      {p : (Fin d → F) × (Fin d → F) | p.1 ⬝ᵥ p.2 = t} := by ext p; simp [S]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rw [Nat.cast_one, prodKernel_of_eq hz]
  · rw [Nat.cast_zero, prodKernel_of_ne hz]

/-- For dimension $d \ge 2$ and nonzero target $t \ne 0$, the dot-product operator is smoothing of
order $(d - 1) / 2$ with uniform constant `1`. -/
theorem isSmoothingOfOrder_dotProduct {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    IsSmoothingOfOrder 1 (fun x y : Fin d → F ↦ x ⬝ᵥ y) t (((d : ℝ) - 1) / 2) := by
  classical
  rw [isSmoothingOfOrder_def]
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_fiber : q⁻¹ * q ^ d = q ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_neg_one q, ← Real.rpow_natCast q d, ← Real.rpow_add hq_pos]
    congr 1; ring
  have hpow_pair : q ^ d * (q⁻¹ * q ^ d) = q ^ (2 * (d : ℝ) - 1) := by
    rw [hpow_fiber, ← Real.rpow_natCast q d, ← Real.rpow_add hq_pos]
    congr 1; ring
  have hsum_zero : (∑ z : Fin d → F, prodKernel t z 0) = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ prodKernel_of_ne ?_
    rw [dotProduct_zero]; exact ht.symm
  have hy_bound : ∀ y : Fin d → F,
      ({z : Fin d → F | z ⬝ᵥ y = t}.ncard : ℝ) ≤ 1 * q ^ ((d : ℝ) - 1) := by
    intro y
    rw [ncard_dotProduct_left_eq_sum, one_mul]
    by_cases hy : y = 0
    · subst hy
      rw [hsum_zero]
      exact Real.rpow_nonneg hq_pos.le _
    · rw [sum_prodKernel_left_of_ne_zero t hy, hpow_fiber]
  have hx_bound : ∀ x : Fin d → F,
      ({y : Fin d → F | x ⬝ᵥ y = t}.ncard : ℝ) ≤ 1 * q ^ ((d : ℝ) - 1) := by
    intro x
    have hset : {y : Fin d → F | x ⬝ᵥ y = t} = {y : Fin d → F | y ⬝ᵥ x = t} := by
      ext y; simp only [Set.mem_ofPred_eq, dotProduct_comm]
    rw [hset]
    exact hy_bound x
  have hpair_bound : (2 : ℝ)⁻¹ * q ^ (2 * (d : ℝ) - 1) ≤
      ({p : (Fin d → F) × (Fin d → F) | p.1 ⬝ᵥ p.2 = t}.ncard : ℝ) := by
    rw [ncard_dotProduct_pair_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d → F)), hsum_zero, zero_add]
    have hsum_ne :
        (∑ y ∈ (Finset.univ : Finset (Fin d → F)).erase 0, ∑ z : Fin d → F, prodKernel t z y) =
          (q ^ d - 1) * (q⁻¹ * q ^ d) := by
      have hterm : ∀ y ∈ (Finset.univ : Finset (Fin d → F)).erase 0,
          (∑ z : Fin d → F, prodKernel t z y) = q⁻¹ * q ^ d := fun y hy ↦
        sum_prodKernel_left_of_ne_zero t (Finset.ne_of_mem_erase hy)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d → F)), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin,
        Nat.cast_sub (Nat.one_le_pow d (Fintype.card F) Fintype.card_pos), Nat.cast_pow,
        Nat.cast_one]
    rw [hsum_ne]
    have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hcard_ge2
    have hqd_ge2 : (2 : ℝ) ≤ q ^ d :=
      le_trans (le_trans hq_ge2 (pow_one q).symm.le) (pow_le_pow_right₀ (by linarith) (by omega))
    have hhalf : (2 : ℝ)⁻¹ * q ^ d ≤ q ^ d - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ q⁻¹ * q ^ d)
    calc (2 : ℝ)⁻¹ * q ^ (2 * (d : ℝ) - 1)
        = (2 : ℝ)⁻¹ * (q ^ d * (q⁻¹ * q ^ d)) := by rw [hpow_pair]
      _ = (2 : ℝ)⁻¹ * q ^ d * (q⁻¹ * q ^ d) := by ring
      _ ≤ (q ^ d - 1) * (q⁻¹ * q ^ d) := hmul
  refine ⟨zero_lt_one, by linarith, by omega, Fintype.card_pos, hx_bound, hy_bound,
    hpair_bound, fun f g ↦ ?_⟩
  have hexp : 1 * q ^ ((d : ℝ) - 1) * q ^ (-(((d : ℝ) - 1) / 2)) =
      q ^ (((d : ℝ) - 1) / 2) := by
    rw [one_mul, ← Real.rpow_add hq_pos]
    congr 1; ring
  rw [hexp]
  exact abs_l2Inner_zeroMeanEdgeOp_dotProduct_le ht f g

end DotProductBilinear

/-! ### 3. Blakley–Roy path lower bound for symmetric nonnegative kernels -/

section BlakleyRoy

private noncomputable def markovPathWeight {V : Type*} [Fintype V] (A : V → V → ℝ) (S : ℝ) :
    ∀ m : ℕ, (Fin (m + 2) → V) → ℝ
  | 0, w => A (w 0) (w 1) / S
  | m + 1, w =>
    let u := w (Fin.last (m + 1)).castSucc
    let deg_u := ∑ v : V, A u v
    markovPathWeight A S m (Fin.init w) *
      if deg_u = 0 then 0 else A u (w (Fin.last (m + 2))) / deg_u

private noncomputable def markovLogDegSum {V : Type*} [Fintype V] (A : V → V → ℝ) :
    ∀ m : ℕ, (Fin (m + 2) → V) → ℝ
  | 0, _ => 0
  | m + 1, w =>
    markovLogDegSum A m (Fin.init w) + Real.log (∑ v : V, A (w (Fin.last (m + 1)).castSucc) v)

private lemma eq_zero_of_deg_eq_zero {V : Type*} [Fintype V] {A : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ A u v) {u : V} (hdeg : (∑ z : V, A u z) = 0) (v : V) : A u v = 0 :=
  le_antisymm ((Finset.single_le_sum (fun z _ ↦ hNonneg u z) (Finset.mem_univ v)).trans_eq hdeg)
    (hNonneg u v)

private lemma markovPathWeight_nonneg {V : Type*} [Fintype V] {A : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ A u v) {S : ℝ} (hS : 0 < S) :
    ∀ (m : ℕ) (w : Fin (m + 2) → V), 0 ≤ markovPathWeight A S m w
  | 0, _ => div_nonneg (hNonneg _ _) hS.le
  | m + 1, w => by
    unfold markovPathWeight
    refine mul_nonneg (markovPathWeight_nonneg hNonneg hS m (Fin.init w)) ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hNonneg _ _) (Finset.sum_nonneg fun _ _ ↦ hNonneg _ _)

private lemma markovPathWeight_eq_zero_of_last_deg_zero {V : Type*} [Fintype V] {A : V → V → ℝ}
    (hSymm : ∀ u v, A u v = A v u) (hNonneg : ∀ u v, 0 ≤ A u v) (S : ℝ) :
    ∀ (m : ℕ) (w : Fin (m + 2) → V),
      (∑ z : V, A (w (Fin.last (m + 1))) z) = 0 → markovPathWeight A S m w = 0
  | 0, w, hz => by
    unfold markovPathWeight
    change (∑ z : V, A (w 1) z) = 0 at hz
    rw [hSymm, eq_zero_of_deg_eq_zero hNonneg hz, zero_div]
  | m + 1, w, hz => by
    unfold markovPathWeight
    have h0 : A (w (Fin.last (m + 1)).castSucc) (w (Fin.last (m + 2))) = 0 := by
      rw [hSymm]; exact eq_zero_of_deg_eq_zero hNonneg hz _
    simp [h0]

private lemma sum_snoc_markovPathWeight {V : Type*} [Fintype V] {A : V → V → ℝ}
    (hSymm : ∀ u v, A u v = A v u) (hNonneg : ∀ u v, 0 ≤ A u v) (S : ℝ) (m : ℕ)
    (w : Fin (m + 2) → V) :
    (∑ z : V, markovPathWeight A S (m + 1) (Fin.snoc w z)) = markovPathWeight A S m w := by
  have hstep : ∀ z : V, markovPathWeight A S (m + 1) (Fin.snoc w z) =
      markovPathWeight A S m w *
        if (∑ v : V, A (w (Fin.last (m + 1))) v) = 0 then 0
        else A (w (Fin.last (m + 1))) z / ∑ v : V, A (w (Fin.last (m + 1))) v := fun z ↦ by
    simp [markovPathWeight, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hstep, ← Finset.mul_sum]
  by_cases hdeg : (∑ v : V, A (w (Fin.last (m + 1))) v) = 0
  · rw [markovPathWeight_eq_zero_of_last_deg_zero hSymm hNonneg S m w hdeg, zero_mul]
  · have hite : ∀ z : V,
        (if (∑ v : V, A (w (Fin.last (m + 1))) v) = 0 then 0
          else A (w (Fin.last (m + 1))) z / ∑ v : V, A (w (Fin.last (m + 1))) v) =
          A (w (Fin.last (m + 1))) z / ∑ v : V, A (w (Fin.last (m + 1))) v := fun _ ↦ by
      simp [hdeg]
    simp_rw [hite, ← Finset.sum_div, div_self hdeg, mul_one]

private lemma sum_markovPathWeight_last_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hSymm : ∀ u v, A u v = A v u) (hNonneg : ∀ u v, 0 ≤ A u v) (S : ℝ) :
    ∀ (m : ℕ) (z : V),
      (∑ w : Fin (m + 2) → V, if w (Fin.last (m + 1)) = z then markovPathWeight A S m w else 0) =
        (∑ v : V, A z v) / S
  | 0, z => by
    let e2 : (V × V) ≃ (Fin 2 → V) :=
      { toFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2), invFun := fun w ↦ (w 0, w 1)
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ funext (Fin.cases rfl fun i ↦ by rw [Fin.eq_zero i]; rfl) }
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ u : V,
        (∑ v : V, if e2 (u, v) (Fin.last 1) = z then markovPathWeight A S 0 (e2 (u, v)) else 0) =
          A z u / S := fun u ↦ by
      have heval : ∀ v : V,
          (if e2 (u, v) (Fin.last 1) = z then markovPathWeight A S 0 (e2 (u, v)) else 0) =
            if v = z then A u v / S else 0 := fun _ ↦ rfl
      simp_rw [heval]; simp [hSymm u z]
    simp_rw [hinner, ← Finset.sum_div]
  | m + 1, z => by
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V)).sum_comp, Fintype.sum_prod_type]
    have hsnoc : ∀ (v : V) (w' : Fin (m + 2) → V),
        (if Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V) (v, w') (Fin.last (m + 2)) = z then
            markovPathWeight A S (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V) (v, w'))
          else 0) =
          if v = z then
            markovPathWeight A S m w' *
              if (∑ x : V, A (w' (Fin.last (m + 1))) x) = 0 then 0
              else A (w' (Fin.last (m + 1))) z / ∑ x : V, A (w' (Fin.last (m + 1))) x
          else 0 := fun v w' ↦ by
      by_cases hvz : v = z
      · subst hvz
        simp [Fin.snocEquiv, markovPathWeight, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
      · simp [Fin.snocEquiv, Fin.snoc_last, hvz]
    simp_rw [hsnoc]
    rw [Finset.sum_eq_single z (fun v _ hvz ↦ by simp [hvz])
      (fun hz' ↦ absurd (Finset.mem_univ z) hz')]
    simp only [↓reduceIte]
    have hgroup :
        (∑ w' : Fin (m + 2) → V, markovPathWeight A S m w' *
            if (∑ x : V, A (w' (Fin.last (m + 1))) x) = 0 then 0
            else A (w' (Fin.last (m + 1))) z / ∑ x : V, A (w' (Fin.last (m + 1))) x) =
          ∑ u : V, (∑ w' : Fin (m + 2) → V,
              if w' (Fin.last (m + 1)) = u then markovPathWeight A S m w' else 0) *
            if (∑ x : V, A u x) = 0 then 0 else A u z / ∑ x : V, A u x := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      symm
      rw [Finset.sum_eq_single (w' (Fin.last (m + 1)))
        (fun u _ hu ↦ by simp [hu.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hgroup]
    simp_rw [sum_markovPathWeight_last_eq hSymm hNonneg S m]
    have hcancel : ∀ u : V, ((∑ v : V, A u v) / S) *
        (if (∑ x : V, A u x) = 0 then 0 else A u z / ∑ x : V, A u x) = A z u / S := fun u ↦ by
      split_ifs with hu
      · rw [mul_zero, hSymm z u, eq_zero_of_deg_eq_zero hNonneg hu z, zero_div]
      · rw [hSymm z u, div_mul_div_cancel₀' hu]
    simp_rw [hcancel, ← Finset.sum_div]

private lemma sum_markovPathWeight_eq_one {V : Type*} [Fintype V]
    {A : V → V → ℝ} (hSymm : ∀ u v, A u v = A v u) (hNonneg : ∀ u v, 0 ≤ A u v) {S : ℝ}
    (hS_eq : S = ∑ u : V, ∑ v : V, A u v) (hS : 0 < S) (m : ℕ) :
    (∑ w : Fin (m + 2) → V, markovPathWeight A S m w) = 1 := by
  classical
  have hpart : (∑ w : Fin (m + 2) → V, markovPathWeight A S m w) =
      ∑ z : V, ∑ w : Fin (m + 2) → V,
        if w (Fin.last (m + 1)) = z then markovPathWeight A S m w else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by simp
  rw [hpart]
  simp_rw [sum_markovPathWeight_last_eq hSymm hNonneg S m, ← Finset.sum_div, ← hS_eq,
    div_self hS.ne']

private lemma sum_markovPathWeight_mul_log_eq {V : Type*} [Fintype V]
    {A : V → V → ℝ} (hSymm : ∀ u v, A u v = A v u) (hNonneg : ∀ u v, 0 ≤ A u v) (S : ℝ) :
    ∀ m : ℕ,
      (∑ w : Fin (m + 2) → V, markovPathWeight A S m w * markovLogDegSum A m w) =
        (m : ℝ) * ∑ u : V, ((∑ v : V, A u v) / S) * Real.log (∑ v : V, A u v)
  | 0 => by simp [markovLogDegSum]
  | m + 1 => by
    classical
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hinner : ∀ w' : Fin (m + 2) → V,
        (∑ z : V, markovPathWeight A S (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V) (z, w')) *
            markovLogDegSum A (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V) (z, w'))) =
          markovPathWeight A S m w' *
            (markovLogDegSum A m w' + Real.log (∑ v : V, A (w' (Fin.last (m + 1))) v)) := by
      intro w'
      have hlog : ∀ z : V,
          markovLogDegSum A (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 3) ↦ V) (z, w')) =
            markovLogDegSum A m w' + Real.log (∑ v : V, A (w' (Fin.last (m + 1))) v) := fun z ↦ by
        simp [Fin.snocEquiv, markovLogDegSum, Fin.init_snoc, Fin.snoc_castSucc]
      simp_rw [hlog, ← Finset.sum_mul]; congr 1
      exact sum_snoc_markovPathWeight hSymm hNonneg S m w'
    simp_rw [hinner, mul_add, Finset.sum_add_distrib,
      sum_markovPathWeight_mul_log_eq hSymm hNonneg S m]
    have hlast : (∑ w' : Fin (m + 2) → V,
        markovPathWeight A S m w' * Real.log (∑ v : V, A (w' (Fin.last (m + 1))) v)) =
        ∑ u : V, ((∑ v : V, A u v) / S) * Real.log (∑ v : V, A u v) := by
      have hgroup : (∑ w' : Fin (m + 2) → V,
          markovPathWeight A S m w' * Real.log (∑ v : V, A (w' (Fin.last (m + 1))) v)) =
          ∑ u : V, (∑ w' : Fin (m + 2) → V,
              if w' (Fin.last (m + 1)) = u then markovPathWeight A S m w' else 0) *
            Real.log (∑ v : V, A u v) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        symm
        rw [Finset.sum_eq_single (w' (Fin.last (m + 1)))
          (fun u _ hu ↦ by simp [hu.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hgroup]; simp_rw [sum_markovPathWeight_last_eq hSymm hNonneg S m]
    rw [hlast, Nat.cast_add, Nat.cast_one]; ring

private lemma markovPathWeight_mul_exp_eq {V : Type*} [Fintype V] {A : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ A u v) {S : ℝ} (hS : 0 < S) :
    ∀ (m : ℕ) (w : Fin (m + 2) → V),
      S * (markovPathWeight A S m w * Real.exp (markovLogDegSum A m w)) =
        ∏ i : Fin (m + 1), A (w i.castSucc) (w i.succ)
  | 0, w => by
    rw [Fin.prod_univ_one]
    simp only [markovPathWeight, markovLogDegSum, Real.exp_zero, mul_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    exact mul_div_cancel₀ _ hS.ne'
  | m + 1, w => by
    unfold markovPathWeight markovLogDegSum
    dsimp only
    rw [Real.exp_add]
    set u := w (Fin.last (m + 1)).castSucc
    set deg_u := ∑ v : V, A u v
    have hfactor :
        S * ((markovPathWeight A S m (Fin.init w) *
            (if deg_u = 0 then 0 else A u (w (Fin.last (m + 2))) / deg_u)) *
          (Real.exp (markovLogDegSum A m (Fin.init w)) * Real.exp (Real.log deg_u))) =
          (S * (markovPathWeight A S m (Fin.init w) *
            Real.exp (markovLogDegSum A m (Fin.init w)))) *
            ((if deg_u = 0 then 0 else A u (w (Fin.last (m + 2))) / deg_u) *
              Real.exp (Real.log deg_u)) := by ring
    rw [hfactor, markovPathWeight_mul_exp_eq hNonneg hS m (Fin.init w)]
    have hstep_edge : (if deg_u = 0 then 0 else A u (w (Fin.last (m + 2))) / deg_u) *
        Real.exp (Real.log deg_u) = A u (w (Fin.last (m + 2))) := by
      split_ifs with h0
      · rw [zero_mul, eq_zero_of_deg_eq_zero hNonneg h0]
      · have hpos : 0 < deg_u :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ hNonneg _ _) (Ne.symm h0)
        rw [Real.exp_log hpos, div_mul_cancel₀ _ h0]
    rw [hstep_edge]
    symm
    rw [Fin.prod_univ_castSucc]
    rfl

private lemma exp_sum_mul_le_sum_mul_exp {ι : Type*} [Fintype ι] {p f : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i : ι, p i) = 1) :
    Real.exp (∑ i : ι, p i * f i) ≤ ∑ i : ι, p i * Real.exp (f i) := by
  set μ := ∑ i : ι, p i * f i
  have hsum_le : (∑ i : ι, p i * (f i - μ)) ≤ ∑ i : ι, p i * (Real.exp (f i - μ) - 1) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (f i - μ)]) (hp i)
  have hlhs : (∑ i : ι, p i * (f i - μ)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]; exact sub_self μ
  have hrhs : (∑ i : ι, p i * (Real.exp (f i - μ) - 1)) =
      Real.exp (-μ) * (∑ i : ι, p i * Real.exp (f i)) - 1 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_eq_add_neg (f _) μ, Real.exp_add]
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hrhs] at hsum_le
  have h1 : 1 ≤ Real.exp (-μ) * ∑ i : ι, p i * Real.exp (f i) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos μ).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2

private lemma log_div_card_le_sum_deg_log {V : Type*} [Fintype V] [Nonempty V] {d : V → ℝ}
    (hd : ∀ u, 0 ≤ d u) {S : ℝ} (hS_eq : S = ∑ u : V, d u) (hS : 0 < S) :
    Real.log (S / (Fintype.card V : ℝ)) ≤ ∑ u : V, (d u / S) * Real.log (d u) := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := S / N
  have hμ : 0 < μ := div_pos hS hN
  have hsum_w : (∑ u : V, d u / S) = 1 := by rw [← Finset.sum_div, ← hS_eq, div_self hS.ne']
  have hpoint : ∀ u : V, (d u / S) * (Real.log μ - Real.log (d u)) ≤ 1 / N - d u / S := fun u ↦ by
    by_cases hu : d u = 0
    · rw [hu, zero_div, zero_mul, sub_zero]; exact div_nonneg zero_le_one hN.le
    · have hu_pos : 0 < d u := lt_of_le_of_ne (hd u) (Ne.symm hu)
      have hexp : Real.log μ - Real.log (d u) ≤ μ / d u - 1 := by
        have h := Real.add_one_le_exp (Real.log μ - Real.log (d u))
        rw [Real.exp_sub, Real.exp_log hμ, Real.exp_log hu_pos] at h; linarith
      have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg (hd u) hS.le)
      have hsimpl : (d u / S) * (μ / d u - 1) = 1 / N - d u / S := by
        simp only [μ]; field_simp [hu_pos.ne', hS.ne', hN.ne']
      rwa [hsimpl] at hmul
  have hsum_le : (∑ u : V, (d u / S) * (Real.log μ - Real.log (d u))) ≤
      ∑ u : V, (1 / N - d u / S) := Finset.sum_le_sum fun u _ ↦ hpoint u
  have hrhs : (∑ u : V, (1 / N - d u / S)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_w]
    linarith [mul_one_div_cancel hN.ne']
  have hlhs : (∑ u : V, (d u / S) * (Real.log μ - Real.log (d u))) =
      Real.log μ - ∑ u : V, (d u / S) * Real.log (d u) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w, one_mul]
  rw [hlhs, hrhs] at hsum_le; linarith

/-- Blakley–Roy path lower bound for any nonempty finite set `E` and symmetric nonnegative kernel
`K`: the total weight of length-`k` paths in `E` is at least
$(\sum_{x, y \in E} K(x, y))^k / |E|^{k - 1}$. -/
theorem sum_path_prod_ge_pow_div {α : Type*} {E : Finset α} (hE : E.Nonempty) {K : α → α → ℝ}
    (hSymm : ∀ x y, K x y = K y x) (hNonneg : ∀ x y, 0 ≤ K x y) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x ∈ E, ∑ y ∈ E, K x y) ^ k / (E.card : ℝ) ^ (k - 1) ≤
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ E),
        ∏ i : Fin k, K (x i.castSucc) (x i.succ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rw [Nat.add_sub_cancel]
  have : Nonempty ↥E := hE.coe_sort
  let A : ↥E → ↥E → ℝ := fun u v ↦ K u.1 v.1
  have hA_symm : ∀ u v : ↥E, A u v = A v u := fun u v ↦ hSymm u.1 v.1
  have hA_nonneg : ∀ u v : ↥E, 0 ≤ A u v := fun u v ↦ hNonneg u.1 v.1
  set S : ℝ := ∑ u : ↥E, ∑ v : ↥E, A u v with hS_def
  have hS_sum : (∑ x ∈ E, ∑ y ∈ E, K x y) = S := by
    rw [hS_def]; dsimp only [A]; symm
    rw [Finset.sum_coe_sort E (fun x ↦ ∑ v : ↥E, K x v.1)]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_coe_sort E (fun y ↦ K x y)
  let e : (Fin (m + 2) → ↥E) ≃ ↥(Fintype.piFinset fun _ : Fin (m + 2) ↦ E) :=
    { toFun := fun w ↦ ⟨fun i ↦ (w i).1, Fintype.mem_piFinset.mpr fun i ↦ (w i).2⟩
      invFun := fun x ↦ fun i ↦ ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrhs_eq : (∑ x ∈ Fintype.piFinset (fun _ : Fin (m + 2) ↦ E),
      ∏ i : Fin (m + 1), K (x i.castSucc) (x i.succ)) =
      ∑ w : Fin (m + 2) → ↥E, ∏ i : Fin (m + 1), A (w i.castSucc) (w i.succ) := by
    rw [← Finset.sum_coe_sort (Fintype.piFinset fun _ : Fin (m + 2) ↦ E), ← e.sum_comp]; rfl
  rw [hS_sum, hrhs_eq, ← Fintype.card_coe E]
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hA_nonneg u v
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0, zero_pow (Nat.succ_ne_zero m), zero_div]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hA_nonneg _ _
  · set N : ℝ := (Fintype.card ↥E : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hgibbs : Real.log (S / N) ≤
        ∑ u : ↥E, ((∑ v : ↥E, A u v) / S) * Real.log (∑ v : ↥E, A u v) :=
      log_div_card_le_sum_deg_log (fun u ↦ Finset.sum_nonneg fun v _ ↦ hA_nonneg u v) hS_def hS_pos
    have hexp_le : (S / N) ^ m ≤
        Real.exp (∑ w : Fin (m + 2) → ↥E, markovPathWeight A S m w * markovLogDegSum A m w) := by
      rw [sum_markovPathWeight_mul_log_eq hA_symm hA_nonneg S m]
      calc (S / N) ^ m = Real.exp ((m : ℝ) * Real.log (S / N)) := by
            rw [Real.exp_nat_mul, Real.exp_log (div_pos hS_pos hN_pos)]
        _ ≤ Real.exp ((m : ℝ) * ∑ u : ↥E, ((∑ v : ↥E, A u v) / S) * Real.log (∑ v : ↥E, A u v)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgibbs (Nat.cast_nonneg m))
    have hjensen := exp_sum_mul_le_sum_mul_exp (f := markovLogDegSum A m)
      (markovPathWeight_nonneg hA_nonneg hS_pos m)
      (sum_markovPathWeight_eq_one hA_symm hA_nonneg hS_def hS_pos m)
    have hmul := mul_le_mul_of_nonneg_left (hexp_le.trans hjensen) hS_pos.le
    rw [Finset.mul_sum] at hmul
    simp_rw [markovPathWeight_mul_exp_eq hA_nonneg hS_pos m] at hmul
    rw [div_pow, ← mul_div_assoc, ← pow_succ'] at hmul
    exact hmul

/-- Blakley–Roy lower bound for dot-product path counts:
$\mathcal{P}_1^{\mathrm{prod}}(E)^k / |E|^{k - 1} \le \mathcal{P}_k^{\mathrm{prod}}(E)$ for any
nonempty finite subset $E \subseteq F^d$ and $k \ge 1$. -/
theorem prodPathCount_ge_pow_one_div {F : Type*} [CommSemiring F] {d : ℕ}
    {E : Finset (Fin d → F)} (hE : E.Nonempty) (t : F) {k : ℕ} (hk : 1 ≤ k) :
    (prodPathCount E t 1 : ℝ) ^ k / (E.card : ℝ) ^ (k - 1) ≤ (prodPathCount E t k : ℝ) := by
  rw [prodPathCount_def, prodPathCount_def]
  simp_rw [isProdPathTuple_def]
  rw [ncard_path_eq_sum_piFinset E (fun u v ↦ u ⬝ᵥ v = t) (prodKernel t)
      (fun _ _ ↦ prodKernel_of_eq) (fun _ _ ↦ prodKernel_of_ne) 1, sum_piFinset_two_eq,
    ncard_path_eq_sum_piFinset E (fun u v ↦ u ⬝ᵥ v = t) (prodKernel t)
      (fun _ _ ↦ prodKernel_of_eq) (fun _ _ ↦ prodKernel_of_ne) k]
  exact sum_path_prod_ge_pow_div hE (prodKernel_comm t) (prodKernel_nonneg t) hk

/-- Blakley–Roy lower bound for distance path counts:
$\mathcal{P}_1^{\mathrm{dist}}(E)^k / |E|^{k - 1} \le \mathcal{P}_k^{\mathrm{dist}}(E)$ for any
nonempty finite subset $E \subseteq F^d$ and $k \ge 1$. -/
theorem distPathCount_ge_pow_one_div {F : Type*} [Ring F] {d : ℕ}
    {E : Finset (Fin d → F)} (hE : E.Nonempty) (t : F) {k : ℕ} (hk : 1 ≤ k) :
    (distPathCount E t 1 : ℝ) ^ k / (E.card : ℝ) ^ (k - 1) ≤ (distPathCount E t k : ℝ) := by
  rw [distPathCount_def, distPathCount_def]
  simp_rw [isDistPathTuple_def]
  rw [ncard_path_eq_sum_piFinset E (fun u v ↦ sqDist u v = t) (distKernel t)
      (fun _ _ ↦ distKernel_of_eq) (fun _ _ ↦ distKernel_of_ne) 1, sum_piFinset_two_eq,
    ncard_path_eq_sum_piFinset E (fun u v ↦ sqDist u v = t) (distKernel t)
      (fun _ _ ↦ distKernel_of_eq) (fun _ _ ↦ distKernel_of_ne) k]
  exact sum_path_prod_ge_pow_div hE (distKernel_comm t) (distKernel_nonneg t) hk

end BlakleyRoy

/-! ### 4. Recursive path decompositions and upper bound -/

section RecursiveBounds

private noncomputable def startProdPathFn {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : ℕ → (Fin d → F) → ℝ
  | 0, x => setIndicator E x
  | m + 1, x => setIndicator E x * ∑ y : Fin d → F, prodKernel t x y * startProdPathFn E t m y

private lemma startProdPathFn_zero {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (x : Fin d → F) :
    startProdPathFn E t 0 x = setIndicator E x := rfl

private lemma startProdPathFn_succ {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (m : ℕ) (x : Fin d → F) :
    startProdPathFn E t (m + 1) x =
      setIndicator E x * ∑ y : Fin d → F, prodKernel t x y * startProdPathFn E t m y := rfl

private lemma startProdPathFn_nonneg {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : ∀ (m : ℕ) (x : Fin d → F), 0 ≤ startProdPathFn E t m x
  | 0, x => setIndicator_nonneg E x
  | m + 1, x =>
    mul_nonneg (setIndicator_nonneg E x)
      (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (prodKernel_nonneg t x y) (startProdPathFn_nonneg E t m y))

private lemma setIndicator_mul_startProdPathFn {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (m : ℕ) (x : Fin d → F) :
    setIndicator E x * startProdPathFn E t m x = startProdPathFn E t m x := by
  have hsq : setIndicator E x * setIndicator E x = setIndicator E x := by
    rw [← sq, setIndicator_sq_eq_self]
  cases m with
  | zero => exact hsq
  | succ m => rw [startProdPathFn_succ, ← mul_assoc, hsq]

private lemma sum_head_mul_prodPath_eq {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    ∀ (m : ℕ) (g : (Fin d → F) → ℝ),
      (∑ z : Fin (m + 1) → Fin d → F,
          g (z 0) * ((∏ i : Fin (m + 1), setIndicator E (z i)) *
            ∏ i : Fin m, prodKernel t (z i.castSucc) (z i.succ))) =
        ∑ x : Fin d → F, g x * startProdPathFn E t m x
  | 0, g => by
    let e1 : (Fin d → F) ≃ (Fin 1 → Fin d → F) :=
      { toFun := fun x _ ↦ x, invFun := fun z ↦ z 0
        left_inv := fun _ ↦ rfl, right_inv := fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
    rw [← e1.sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [e1, startProdPathFn_zero]
  | m + 1, g => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin d → F)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit : ∀ z' : Fin (m + 1) → Fin d → F,
        g (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin d → F) (x, z') 0) *
            ((∏ i : Fin (m + 2),
                setIndicator E (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin d → F) (x, z') i)) *
              ∏ i : Fin (m + 1),
                prodKernel t
                  (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin d → F) (x, z') i.castSucc)
                  (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin d → F) (x, z') i.succ)) =
          (g x * setIndicator E x) *
            (prodKernel t x (z' 0) * ((∏ i : Fin (m + 1), setIndicator E (z' i)) *
              ∏ i : Fin m, prodKernel t (z' i.castSucc) (z' i.succ))) := fun z' ↦ by
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
      have hp1 : (∏ i : Fin (m + 2),
          setIndicator E (@Fin.cons (m + 1) (fun _ ↦ Fin d → F) x z' i)) =
          setIndicator E x * ∏ i : Fin (m + 1), setIndicator E (z' i) := by
        rw [Fin.prod_univ_succ]; simp
      have hp2 : (∏ i : Fin (m + 1),
          prodKernel t (@Fin.cons (m + 1) (fun _ ↦ Fin d → F) x z' i.castSucc)
            (@Fin.cons (m + 1) (fun _ ↦ Fin d → F) x z' i.succ)) =
          prodKernel t x (z' 0) * ∏ i : Fin m, prodKernel t (z' i.castSucc) (z' i.succ) := by
        rw [Fin.prod_univ_succ]; simp
      rw [hp1, hp2]; ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_head_mul_prodPath_eq E t m (fun y ↦ prodKernel t x y),
      startProdPathFn_succ]
    ring

private lemma sum_startProdPathFn_eq {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (m : ℕ) :
    (∑ x : Fin d → F, startProdPathFn E t m x) = (prodPathCount E t m : ℝ) := by
  have h := sum_head_mul_prodPath_eq E t m (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [← h, prodPathCount_eq_sum_prodKernel]

private lemma sum_startProdPathFn_mul_eq {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    ∀ a b : ℕ,
      (∑ x : Fin d → F, startProdPathFn E t a x * startProdPathFn E t b x) =
        (prodPathCount E t (a + b) : ℝ)
  | 0, b => by
    rw [zero_add, ← sum_startProdPathFn_eq E t b]
    exact Finset.sum_congr rfl fun x _ ↦ setIndicator_mul_startProdPathFn E t b x
  | a + 1, b => by
    have hshift : (∑ x : Fin d → F, startProdPathFn E t (a + 1) x * startProdPathFn E t b x) =
        ∑ y : Fin d → F, startProdPathFn E t a y * startProdPathFn E t (b + 1) y := by
      have hlhs : ∀ x : Fin d → F, startProdPathFn E t (a + 1) x * startProdPathFn E t b x =
          ∑ y : Fin d → F,
            startProdPathFn E t a y * (prodKernel t y x * startProdPathFn E t b x) := fun x ↦ by
        rw [startProdPathFn_succ, mul_comm (setIndicator E x), mul_assoc,
          setIndicator_mul_startProdPathFn, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [prodKernel_comm t x y]; ring
      simp_rw [hlhs]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, startProdPathFn_succ, ← mul_assoc,
        mul_comm (startProdPathFn E t a y) (setIndicator E y), setIndicator_mul_startProdPathFn]
    rw [hshift, sum_startProdPathFn_mul_eq E t a (b + 1)]
    congr 2; omega

private lemma sum_startProdPathFn_prodKernel_eq {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (a b : ℕ) :
    (∑ x : Fin d → F, ∑ y : Fin d → F,
        startProdPathFn E t a x * startProdPathFn E t b y * prodKernel t x y) =
      (prodPathCount E t (a + b + 1) : ℝ) := by
  have hinner : ∀ x : Fin d → F,
      (∑ y : Fin d → F, startProdPathFn E t a x * startProdPathFn E t b y * prodKernel t x y) =
        startProdPathFn E t a x * startProdPathFn E t (b + 1) x := fun x ↦ by
    rw [startProdPathFn_succ, ← mul_assoc, mul_comm (startProdPathFn E t a x) (setIndicator E x),
      setIndicator_mul_startProdPathFn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hinner]
  exact sum_startProdPathFn_mul_eq E t a (b + 1)

private lemma l1Norm_startProdPathFn {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (m : ℕ) :
    l1Norm (startProdPathFn E t m) = (prodPathCount E t m : ℝ) := by
  rw [l1Norm_of_nonneg (startProdPathFn_nonneg E t m), sum_startProdPathFn_eq]

private lemma l2Norm_startProdPathFn {F : Type*} [CommSemiring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (m : ℕ) :
    l2Norm (startProdPathFn E t m) = Real.sqrt (prodPathCount E t (2 * m) : ℝ) := by
  rw [l2Norm_def, two_mul, ← sum_startProdPathFn_mul_eq E t m m]; simp_rw [sq]

/-- Odd-length dot-product path decomposition estimate:
$|\mathcal{P}_{2k + 1}^{\mathrm{prod}}(E) - |F|^{-1} \mathcal{P}_k^{\mathrm{prod}}(E)^2| \le
|F|^{(d - 1)/2} \mathcal{P}_{2k}^{\mathrm{prod}}(E)$ for $t \ne 0$. -/
theorem abs_prodPathCount_odd_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) (k : ℕ) :
    |(prodPathCount E t (2 * k + 1) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (prodPathCount E t k : ℝ) ^ 2| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (prodPathCount E t (2 * k) : ℝ) := by
  have hmain := abs_sum_prodKernel_sub_le ht (startProdPathFn_nonneg E t k)
    (startProdPathFn_nonneg E t k)
  rw [sum_startProdPathFn_prodKernel_eq, ← two_mul, l1Norm_startProdPathFn,
    l2Norm_startProdPathFn, Real.mul_self_sqrt (Nat.cast_nonneg _),
    mul_assoc (Fintype.card F : ℝ)⁻¹, ← sq, mul_comm (prodPathCount E t (2 * k) : ℝ)] at hmain
  exact hmain

/-- Even-length dot-product path decomposition estimate for $k \ge 1$ and $t \ne 0$:
$|\mathcal{P}_{2k}^{\mathrm{prod}}(E) - |F|^{-1} \mathcal{P}_k^{\mathrm{prod}}(E)
\mathcal{P}_{k - 1}^{\mathrm{prod}}(E)| \le |F|^{(d - 1)/2}
\sqrt{\mathcal{P}_{2k}^{\mathrm{prod}}(E) \mathcal{P}_{2k - 2}^{\mathrm{prod}}(E)}$. -/
theorem abs_prodPathCount_even_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) {k : ℕ} (hk : 1 ≤ k) :
    |(prodPathCount E t (2 * k) : ℝ) -
        (Fintype.card F : ℝ)⁻¹ * (prodPathCount E t k : ℝ) *
          (prodPathCount E t (k - 1) : ℝ)| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) *
        Real.sqrt ((prodPathCount E t (2 * k) : ℝ) * (prodPathCount E t (2 * k - 2) : ℝ)) := by
  have hmain := abs_sum_prodKernel_sub_le ht (startProdPathFn_nonneg E t k)
    (startProdPathFn_nonneg E t (k - 1))
  have hlen : k + (k - 1) + 1 = 2 * k := by omega
  have hlen2 : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [sum_startProdPathFn_prodKernel_eq, hlen, l1Norm_startProdPathFn, l1Norm_startProdPathFn,
    l2Norm_startProdPathFn, l2Norm_startProdPathFn, hlen2,
    ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt _)] at hmain
  exact hmain

/-- Inductive upper bound $\mathcal{P}_k^{\mathrm{prod}}(E) \le
|E| ((|E| + |F|^{(d + 1)/2}) / |F|)^k$ for dot-product paths of arbitrary length $k$ at
$t \ne 0$. -/
theorem prodPathCount_le_card_mul_pow {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) (E : Finset (Fin d → F)) (k : ℕ) :
    (prodPathCount E t k : ℝ) ≤
      (E.card : ℝ) *
        (((E.card : ℝ) + (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) /
          (Fintype.card F : ℝ)) ^ k := by
  set q : ℝ := (Fintype.card F : ℝ)
  set M : ℝ := (E.card : ℝ)
  set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  set r : ℝ := q ^ (((d : ℝ) - 1) / 2)
  set X : ℝ := (M + Q) / q
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg E.card
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq_pos _
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hX_pos : 0 < X := div_pos (add_pos_of_nonneg_of_pos hM_nonneg hQ_pos) hq_pos
  have hr_eq : r = Q / q := by
    refine eq_div_of_mul_eq hq_pos.ne' ?_
    calc r * q = q ^ (((d : ℝ) - 1) / 2) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = q ^ (((d : ℝ) - 1) / 2 + 1) := (Real.rpow_add hq_pos _ _).symm
      _ = Q := by congr 1; ring
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [M]
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        rw [show m + m = 2 * m from (two_mul m).symm]
        set A : ℝ := (prodPathCount E t (2 * m) : ℝ)
        set B : ℝ := (prodPathCount E t (2 * m - 2) : ℝ)
        set C : ℝ := (prodPathCount E t m : ℝ) * (prodPathCount E t (m - 1) : ℝ)
        have hA_nonneg : 0 ≤ A := Nat.cast_nonneg _
        have hB_nonneg : 0 ≤ B := Nat.cast_nonneg _
        have hC_nonneg : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hB_le : B ≤ M * X ^ (2 * m - 2) := ih (2 * m - 2) (by omega)
        have hC_le : C ≤ M ^ 2 * X ^ (2 * m - 1) := by
          have hexp : m + (m - 1) = 2 * m - 1 := by omega
          calc C ≤ (M * X ^ m) * (M * X ^ (m - 1)) :=
                mul_le_mul (ih m (by omega)) (ih (m - 1) (by omega)) (Nat.cast_nonneg _)
                  (mul_nonneg hM_nonneg (by positivity))
            _ = M ^ 2 * (X ^ m * X ^ (m - 1)) := by ring
            _ = M ^ 2 * X ^ (2 * m - 1) := by rw [← pow_add, hexp]
        by_cases hlow : A ≤ q⁻¹ * C
        · have hMq_le_X : M / q ≤ X :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ_pos.le) hq_pos.le
          have hexp : (2 * m - 1) + 1 = 2 * m := by omega
          calc A ≤ q⁻¹ * (M ^ 2 * X ^ (2 * m - 1)) :=
                hlow.trans (mul_le_mul_of_nonneg_left hC_le (inv_nonneg.mpr hq_pos.le))
            _ = M * X ^ (2 * m - 1) * (M / q) := by ring
            _ ≤ M * X ^ (2 * m - 1) * X :=
                mul_le_mul_of_nonneg_left hMq_le_X (mul_nonneg hM_nonneg (by positivity))
            _ = M * X ^ (2 * m) := by rw [mul_assoc, ← pow_succ, hexp]
        · push Not at hlow
          have hsub_le : A - q⁻¹ * C ≤ r * Real.sqrt (A * B) := by
            simpa only [A, B, C, q, r, mul_assoc] using
              (abs_le.mp (abs_prodPathCount_even_sub_le ht E hm1)).2
          have hsq1 : (A - q⁻¹ * C) ^ 2 ≤ r ^ 2 * (A * B) := by
            have h := pow_le_pow_left₀ (sub_nonneg.mpr hlow.le) hsub_le 2
            rwa [mul_pow, Real.sq_sqrt (mul_nonneg hA_nonneg hB_nonneg)] at h
          have hcomp : (A - q⁻¹ * C - r ^ 2 * B / 2) ^ 2 ≤
              q⁻¹ * r ^ 2 * B * C + r ^ 4 * B ^ 2 / 4 := by nlinarith
          set W : ℝ := M * X ^ (2 * m - 2) * (Q * (2 * M + Q) / (2 * q ^ 2))
          have hrhs_le_W_sq : q⁻¹ * r ^ 2 * B * C + r ^ 4 * B ^ 2 / 4 ≤ W ^ 2 := by
            have hBC : B * C ≤ M ^ 3 * X ^ (4 * m - 3) := by
              have hexp : (2 * m - 2) + (2 * m - 1) = 4 * m - 3 := by omega
              calc B * C ≤ (M * X ^ (2 * m - 2)) * (M ^ 2 * X ^ (2 * m - 1)) :=
                    mul_le_mul hB_le hC_le hC_nonneg (mul_nonneg hM_nonneg (by positivity))
                _ = M ^ 3 * (X ^ (2 * m - 2) * X ^ (2 * m - 1)) := by ring
                _ = M ^ 3 * X ^ (4 * m - 3) := by rw [← pow_add, hexp]
            have hB2 : B ^ 2 ≤ M ^ 2 * X ^ (4 * m - 4) := by
              have hexp : (2 * m - 2) * 2 = 4 * m - 4 := by omega
              calc B ^ 2 ≤ (M * X ^ (2 * m - 2)) ^ 2 := pow_le_pow_left₀ hB_nonneg hB_le 2
                _ = M ^ 2 * X ^ (4 * m - 4) := by rw [mul_pow, ← pow_mul, hexp]
            have hterm1 : q⁻¹ * r ^ 2 * B * C ≤ q⁻¹ * r ^ 2 * (M ^ 3 * X ^ (4 * m - 3)) := by
              rw [mul_assoc (q⁻¹ * r ^ 2)]; exact mul_le_mul_of_nonneg_left hBC (by positivity)
            have hterm2 : r ^ 4 * B ^ 2 / 4 ≤ r ^ 4 * (M ^ 2 * X ^ (4 * m - 4)) / 4 := by
              nlinarith [pow_pos hr_pos 4]
            have halg : q⁻¹ * r ^ 2 * (M ^ 3 * X ^ (4 * m - 3)) +
                r ^ 4 * (M ^ 2 * X ^ (4 * m - 4)) / 4 = W ^ 2 := by
              have hexp1 : 4 * m - 3 = (4 * m - 4) + 1 := by omega
              have hexp2 : (2 * m - 2) * 2 = 4 * m - 4 := by omega
              have hsc : q⁻¹ * (Q / q) ^ 2 * M * ((M + Q) / q) + (Q / q) ^ 4 / 4 =
                  (Q * (2 * M + Q) / (2 * q ^ 2)) ^ 2 := by
                field_simp [hq_pos.ne']; ring
              dsimp only [W]
              rw [hexp1, pow_succ X (4 * m - 4), mul_pow, mul_pow M, ← pow_mul X, hexp2, hr_eq]
              dsimp only [X]
              linear_combination M ^ 2 * ((M + Q) / q) ^ (4 * m - 4) * hsc
            linarith
          have hroot : A - q⁻¹ * C - r ^ 2 * B / 2 ≤ W :=
            le_of_sq_le_sq (hcomp.trans hrhs_le_W_sq) (by positivity)
          have hqC : q⁻¹ * C ≤ q⁻¹ * (M ^ 2 * X ^ (2 * m - 1)) :=
            mul_le_mul_of_nonneg_left hC_le (inv_nonneg.mpr hq_pos.le)
          have hrB : r ^ 2 * B / 2 ≤ r ^ 2 * (M * X ^ (2 * m - 2)) / 2 := by
            nlinarith [sq_nonneg r]
          have hfinal_alg : q⁻¹ * (M ^ 2 * X ^ (2 * m - 1)) +
              r ^ 2 * (M * X ^ (2 * m - 2)) / 2 + W = M * X ^ (2 * m) := by
            have hexp1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
            have hexp2 : 2 * m = (2 * m - 2) + 2 := by omega
            have hsc : q⁻¹ * M * ((M + Q) / q) + (Q / q) ^ 2 / 2 +
                Q * (2 * M + Q) / (2 * q ^ 2) = ((M + Q) / q) ^ 2 := by
              field_simp [hq_pos.ne']; ring
            dsimp only [W]
            conv_rhs => rw [hexp2]
            rw [hexp1, pow_succ X (2 * m - 2), pow_add X (2 * m - 2) 2, hr_eq]
            dsimp only [X]
            linear_combination M * ((M + Q) / q) ^ (2 * m - 2) * hsc
          linarith
      · set P_m : ℝ := (prodPathCount E t m : ℝ)
        set P_2m : ℝ := (prodPathCount E t (2 * m) : ℝ)
        have hPm : P_m ≤ M * X ^ m := ih m (by omega)
        have hP2m : P_2m ≤ M * X ^ (2 * m) := ih (2 * m) (by omega)
        have hodd := (abs_le.mp (abs_prodPathCount_odd_sub_le ht E m)).2
        have hPm_sq : P_m ^ 2 ≤ M ^ 2 * X ^ (2 * m) := by
          calc P_m ^ 2 ≤ (M * X ^ m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPm 2
            _ = M ^ 2 * X ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]
        calc (prodPathCount E t (2 * m + 1) : ℝ) ≤ q⁻¹ * P_m ^ 2 + r * P_2m := by linarith
          _ ≤ q⁻¹ * (M ^ 2 * X ^ (2 * m)) + r * (M * X ^ (2 * m)) :=
              add_le_add (mul_le_mul_of_nonneg_left hPm_sq (inv_nonneg.mpr hq_pos.le))
                (mul_le_mul_of_nonneg_left hP2m hr_pos.le)
          _ = M * X ^ (2 * m + 1) := by
              have hsc : q⁻¹ * M + Q / q = (M + Q) / q := by field_simp [hq_pos.ne']
              rw [pow_succ X (2 * m), hr_eq]
              dsimp only [X]
              linear_combination M * ((M + Q) / q) ^ (2 * m) * hsc

end RecursiveBounds

/-! ### 5. Dot-product path count asymptotic -/

section PathAsymptotic

private lemma one_add_mul_pow_sub_one_le :
    ∀ (k : ℕ) {t c : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ c → (1 + t * c) ^ k - 1 ≤ t * ((1 + c) ^ k - 1)
  | 0, _, _, _, _, _ => by simp
  | k + 1, t, c, ht0, ht1, hc0 => by
    have ih := one_add_mul_pow_sub_one_le k ht0 ht1 hc0
    have hpow_ge : 0 ≤ (1 + c) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hmul : ((1 + t * c) ^ k - 1) * (1 + t * c) ≤ t * ((1 + c) ^ k - 1) * (1 + c) :=
      (mul_le_mul_of_nonneg_right ih (by nlinarith)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg ht0 hpow_ge))
    have h1 : (1 + t * c) ^ (k + 1) - 1 = ((1 + t * c) ^ k - 1) * (1 + t * c) + t * c := by
      rw [pow_succ]; ring
    have h2 : t * ((1 + c) ^ (k + 1) - 1) = t * ((1 + c) ^ k - 1) * (1 + c) + t * c := by
      rw [pow_succ]; ring
    linarith

private lemma one_add_pow_sub_one_le_div_log_two {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ Real.log 2 / (k : ℝ)) :
    (1 + x) ^ k - 1 ≤ ((k : ℝ) / Real.log 2) * x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := Real.log 2 / (k : ℝ)
  have hc_pos : 0 < c := div_pos hlog2_pos hk_pos
  set s : ℝ := x / c
  have hs0 : 0 ≤ s := div_nonneg hx0 hc_pos.le
  have hs1 : s ≤ 1 := (div_le_one hc_pos).mpr hx
  have hc_pow : (1 + c) ^ k ≤ 2 := by
    calc (1 + c) ^ k ≤ (Real.exp c) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp c]) k
      _ = Real.exp ((k : ℝ) * c) := (Real.exp_nat_mul c k).symm
      _ = Real.exp (Real.log 2) := by congr 1; simp only [c]; exact mul_div_cancel₀ _ hk_pos.ne'
      _ = 2 := Real.exp_log zero_lt_two
  calc (1 + x) ^ k - 1 = (1 + s * c) ^ k - 1 := by rw [div_mul_cancel₀ x hc_pos.ne']
    _ ≤ s * ((1 + c) ^ k - 1) := one_add_mul_pow_sub_one_le k hs0 hs1 hc_pos.le
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left (by linarith) hs0
    _ = ((k : ℝ) / Real.log 2) * x := by simp only [s, c]; field_simp [hlog2_pos.ne', hk_pos.ne']

/-- Asymptotic count of dot-product paths of length `k` on $E \subseteq F^d$ at $t \ne 0$ under
the non-strict threshold $(k / \log 2) |F|^{(d + 1)/2} \le |E|$. -/
theorem abs_prodPathCount_sub_le_of_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ}
    (hE : ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(prodPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
      ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le_one : Real.log 2 ≤ 1 :=
      (Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp 1])).trans_eq (Real.log_exp 1)
    set q : ℝ := (Fintype.card F : ℝ)
    set M : ℝ := (E.card : ℝ)
    set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hq_pos _
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hE
    have hE_ne : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hM_pos)
    set x : ℝ := Q / M
    have hx_pos : 0 < x := div_pos hQ_pos hM_pos
    have hx_le : x ≤ Real.log 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hM_pos hk_pos]
      have h1 := mul_le_mul_of_nonneg_right hE hlog2_pos.le
      have hcancel : ((k : ℝ) / Real.log 2) * Q * Real.log 2 = Q * (k : ℝ) := by
        field_simp [hlog2_pos.ne']
      linarith
    have hupper : (prodPathCount E t k : ℝ) - M ^ (k + 1) / q ^ k ≤
        ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
      have hp_up := prodPathCount_le_card_mul_pow ht E k
      have hfac : M * ((M + Q) / q) ^ k = (M ^ (k + 1) / q ^ k) * (1 + x) ^ k := by
        have h1 : (M + Q) / q = (M / q) * (1 + x) := by
          simp only [x]; field_simp [hM_pos.ne', hq_pos.ne']
        rw [h1, mul_pow, div_pow, pow_succ']; ring
      have hmul := mul_le_mul_of_nonneg_left
        (one_add_pow_sub_one_le_div_log_two hk hx_pos.le hx_le)
        (div_nonneg (pow_nonneg hM_pos.le (k + 1)) (pow_nonneg hq_pos.le k))
      have hrhs_eq : (M ^ (k + 1) / q ^ k) * (((k : ℝ) / Real.log 2) * x) =
          ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
        simp only [x, pow_succ]; field_simp [hM_pos.ne', hq_pos.ne']
      calc (prodPathCount E t k : ℝ) - M ^ (k + 1) / q ^ k
          ≤ M * ((M + Q) / q) ^ k - M ^ (k + 1) / q ^ k := sub_le_sub_right hp_up _
        _ = (M ^ (k + 1) / q ^ k) * ((1 + x) ^ k - 1) := by rw [hfac]; ring
        _ ≤ (M ^ (k + 1) / q ^ k) * (((k : ℝ) / Real.log 2) * x) := hmul
        _ = ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := hrhs_eq
    have hlower : M ^ (k + 1) / q ^ k - (prodPathCount E t k : ℝ) ≤
        ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
      have hx_le_one : x ≤ 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact hx_le.trans ((div_le_one hk_pos).mpr (hlog2_le_one.trans hk1))
      have hP1 := (abs_le.mp (abs_prodPathCount_one_sub_le ht E)).1
      have hr_eq : q ^ (((d : ℝ) - 1) / 2) = Q / q := by
        refine eq_div_of_mul_eq hq_pos.ne' ?_
        calc q ^ (((d : ℝ) - 1) / 2) * q = q ^ (((d : ℝ) - 1) / 2) * q ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = q ^ (((d : ℝ) - 1) / 2 + 1) := (Real.rpow_add hq_pos _ _).symm
          _ = Q := by congr 1; ring
      have hP1_ge : (M ^ 2 / q) * (1 - x) ≤ (prodPathCount E t 1 : ℝ) := by
        rw [hr_eq] at hP1
        have h2 : (M ^ 2 / q) * (1 - x) = M ^ 2 * q⁻¹ - (Q / q) * M := by
          simp only [x]; field_simp [hM_pos.ne', hq_pos.ne']
        linarith
      have hpow_ge : (M ^ (k + 1) / q ^ k) * (1 - x) ^ k ≤ (prodPathCount E t k : ℝ) := by
        have hpow_le : ((M ^ 2 / q) * (1 - x)) ^ k / M ^ (k - 1) ≤
            (prodPathCount E t 1 : ℝ) ^ k / M ^ (k - 1) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hx_le_one)) hP1_ge k)
            (by positivity)
        have hfac : ((M ^ 2 / q) * (1 - x)) ^ k / M ^ (k - 1) =
            (M ^ (k + 1) / q ^ k) * (1 - x) ^ k := by
          have hexp : 2 * k = (k + 1) + (k - 1) := by omega
          rw [mul_pow, div_pow, ← pow_mul, hexp, pow_add]
          field_simp [hM_pos.ne', hq_pos.ne']
        exact hfac ▸ hpow_le.trans (prodPathCount_ge_pow_one_div hE_ne t hk)
      have hbern : 1 - ((k : ℝ) / Real.log 2) * x ≤ (1 - x) ^ k := by
        have hb1 : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
          simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) k
        have hk_div : (k : ℝ) ≤ (k : ℝ) / Real.log 2 := by
          simpa using div_le_div_of_nonneg_left hk_pos.le hlog2_pos hlog2_le_one
        linarith [mul_le_mul_of_nonneg_right hk_div hx_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hbern
        (div_nonneg (pow_nonneg hM_pos.le (k + 1)) (pow_nonneg hq_pos.le k))
      have hlhs_eq : (M ^ (k + 1) / q ^ k) * (1 - ((k : ℝ) / Real.log 2) * x) =
          M ^ (k + 1) / q ^ k - ((k : ℝ) / Real.log 2) * Q * (M ^ k / q ^ k) := by
        simp only [x, pow_succ]; field_simp [hM_pos.ne', hq_pos.ne']
      linarith [hmul.trans hpow_ge]
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

/-- Asymptotic count of dot-product paths of length `k` on $E \subseteq F^d$ at $t \ne 0$ when
$|E| > (k / \log 2) |F|^{(d + 1)/2}$. -/
theorem abs_prodPathCount_sub_le {F : Type*} [Field F] [Fintype F] {d : ℕ} {t : F}
    (ht : t ≠ 0) {E : Finset (Fin d → F)} {k : ℕ}
    (hE : ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) < (E.card : ℝ)) :
    |(prodPathCount E t k : ℝ) - (E.card : ℝ) ^ (k + 1) / (Fintype.card F : ℝ) ^ k| ≤
      ((k : ℝ) / Real.log 2) * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) *
        ((E.card : ℝ) ^ k / (Fintype.card F : ℝ) ^ k) :=
  abs_prodPathCount_sub_le_of_le ht hE.le

end PathAsymptotic

end Papers.arxiv_2101_00748
