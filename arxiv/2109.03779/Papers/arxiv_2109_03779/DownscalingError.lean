module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Occorsio, Giuliana Ramella, Woula
   Themistoclakis, "Lagrange-Chebyshev Interpolation for image resizing", arXiv:2109.03779,
   https://arxiv.org/abs/2109.03779. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03779.InterpolationAndMatrix
public import Papers.arxiv_2109_03779.ImageQualityMetrics

import Mathlib.Tactic.FinCases

/-!
# Odd-Scale Downscaling Error Estimates and Exactness

This module formalizes the odd-scale Chebyshev grid nesting property, the mean squared error
upper bound, and the noise-free exact reproduction identities for Lagrange-Chebyshev image
downscaling:

1. **Odd-scale Chebyshev zero grid nesting**: the order-preserving index embedding
   `oddDownscaleIndex` sending $k \in \mathrm{Fin}\,N$ to $(2\ell - 1)k + (\ell - 1) \in
   \mathrm{Fin}\,((2\ell - 1)N)$, its one-based index identity, injectivity, and exact coincidence
   of first-kind Chebyshev zero nodes $x_k^N = x_i^n$ whenever $n = (2\ell - 1)N$ with $\ell > 0$.
2. **Pointwise odd-downscaling output evaluation**: exact subgrid evaluation formulas for both
   gray-level (`lciResizeGray_odd_downscale_apply`) and three-channel RGB
   (`lciResizeRGB_odd_downscale_apply`) resized images.
3. **Odd-scale MSE bound and noise-free exactness**: the error estimate
   $\mathrm{MSE}(I^{\mathrm{res}}, I^{\mathrm{out}}) \le
   (2\ell - 1)^2 \mathrm{MSE}(I, I^{\mathrm{in}})$
   and noise-free exactness ($I^{\mathrm{in}} = I \implies I^{\mathrm{out}} = I^{\mathrm{res}}$,
   $\mathrm{MSE} = 0$, $\mathrm{PSNR} = \top$, $\mathrm{SSIM} = 1$) for gray-level and RGB images.
4. **Concrete non-vacuity and sharpness witnesses**: non-constant noise-free $3\times$ gray-level
   and RGB downscaling witnesses, a noisy $3\times$ downscaling MSE witness, and an even-scale
   $2\times$ non-exactness counterexample.

## Main declarations

* `Papers.arxiv_2109_03779.oddDownscaleIndex`,
  `Papers.arxiv_2109_03779.oddDownscaleIndex_def`,
  `Papers.arxiv_2109_03779.oddDownscaleIndex_val`,
  `Papers.arxiv_2109_03779.oddDownscaleIndex_val_eq_div_two`,
  `Papers.arxiv_2109_03779.injective_oddDownscaleIndex`,
  `Papers.arxiv_2109_03779.chebyshevNode_odd_downscale`,
  `Papers.arxiv_2109_03779.chebyshevNode_odd_mul_eq`: odd-scale Chebyshev zero index embedding
  and nodal nesting identities.
* `Papers.arxiv_2109_03779.lciResizeGray_odd_downscale_apply`,
  `Papers.arxiv_2109_03779.lciResizeRGB_odd_downscale_apply`: pointwise odd-downscaling output
  evaluation for gray-level and RGB images.
* `Papers.arxiv_2109_03779.mseGray_lciResize_le`,
  `Papers.arxiv_2109_03779.mseRGB_lciResize_le`,
  `Papers.arxiv_2109_03779.lciResizeGray_eq_of_input_eq`,
  `Papers.arxiv_2109_03779.lciResizeRGB_eq_of_input_eq`,
  `Papers.arxiv_2109_03779.mseGray_lciResize_eq_zero_of_input_eq`,
  `Papers.arxiv_2109_03779.psnrGray_lciResize_eq_top_of_input_eq`,
  `Papers.arxiv_2109_03779.ssim_lciResize_eq_one_of_input_eq`,
  `Papers.arxiv_2109_03779.ssim_default_lciResize_eq_one_of_input_eq`,
  `Papers.arxiv_2109_03779.mseRGB_lciResize_eq_zero_of_input_eq`,
  `Papers.arxiv_2109_03779.psnrRGB_lciResize_eq_top_of_input_eq`,
  `Papers.arxiv_2109_03779.ssimRGB_lciResize_eq_one_of_input_eq`,
  `Papers.arxiv_2109_03779.ssimRGB_default_lciResize_eq_one_of_input_eq`,
  `Papers.arxiv_2109_03779.proposition_4_1_gray`,
  `Papers.arxiv_2109_03779.proposition_4_1_rgb`: odd-scale downscaling error estimates and
  noise-free exactness theorems.
* `Papers.arxiv_2109_03779.downscale3x_gray_noiseFree_witness`,
  `Papers.arxiv_2109_03779.downscale3x_rgb_noiseFree_witness`,
  `Papers.arxiv_2109_03779.downscale3x_gray_noisy_witness`,
  `Papers.arxiv_2109_03779.downscale2x_even_nonExact_witness`: concrete non-vacuity and
  sharpness witnesses.

## Source correspondence

`LCI_arXiv.tex`:
* Section 4 (Model analysis): odd-scale Chebyshev zero grid nesting (``), MSE bound
  (``), noise-free output identity (``), and vanishing MSE / unit
  SSIM (``) for gray-level and RGB color images (``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_03779

/-! ### Odd-scale Chebyshev zero grid nesting -/

/-- Order-preserving index embedding $k \mapsto (2\ell - 1)k + (\ell - 1)$ mapping `Fin N` into
`Fin ((2 * l - 1) * N)` for $\ell > 0$. -/
def oddDownscaleIndex (N l : ℕ) (hl : 0 < l) (k : Fin N) : Fin ((2 * l - 1) * N) :=
  ⟨(2 * l - 1) * k.1 + (l - 1), by
    have hlt : l - 1 < 2 * l - 1 := by omega
    calc
      (2 * l - 1) * k.1 + (l - 1)
        < (2 * l - 1) * k.1 + (2 * l - 1) := Nat.add_lt_add_left hlt _
      _ = (2 * l - 1) * (k.1 + 1) := (Nat.mul_add_one (2 * l - 1) k.1).symm
      _ ≤ (2 * l - 1) * N := Nat.mul_le_mul_left (2 * l - 1) k.isLt⟩

/-- Definitional formula for `oddDownscaleIndex`. -/
theorem oddDownscaleIndex_def (N l : ℕ) (hl : 0 < l) (k : Fin N) :
    oddDownscaleIndex N l hl k =
      ⟨(2 * l - 1) * k.1 + (l - 1), by
        have hlt : l - 1 < 2 * l - 1 := by omega
        calc
          (2 * l - 1) * k.1 + (l - 1)
            < (2 * l - 1) * k.1 + (2 * l - 1) := Nat.add_lt_add_left hlt _
          _ = (2 * l - 1) * (k.1 + 1) := (Nat.mul_add_one (2 * l - 1) k.1).symm
          _ ≤ (2 * l - 1) * N := Nat.mul_le_mul_left (2 * l - 1) k.isLt⟩ := by
  rfl

/-- Natural-number index value of `oddDownscaleIndex N l hl k`. -/
@[simp, grind =]
theorem oddDownscaleIndex_val (N l : ℕ) (hl : 0 < l) (k : Fin N) :
    (oddDownscaleIndex N l hl k).1 = (2 * l - 1) * k.1 + (l - 1) := by
  rfl

/-- One-based index formula $i = \frac{(2\ell - 1)(2k - 1) + 1}{2}$ for `oddDownscaleIndex`. -/
theorem oddDownscaleIndex_val_eq_div_two (N l : ℕ) (hl : 0 < l) (k : Fin N) :
    (oddDownscaleIndex N l hl k).1 + 1 =
      ((2 * l - 1) * (2 * (k.1 + 1) - 1) + 1) / 2 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
  have h1 : 2 * (l' + 1) - 1 = 2 * l' + 1 := by omega
  have h2 : 2 * (k.1 + 1) - 1 = 2 * k.1 + 1 := by omega
  rw [oddDownscaleIndex_val, h1, h2, Nat.add_sub_cancel]
  have hmul :
      (2 * l' + 1) * (2 * k.1 + 1) + 1 = 2 * ((2 * l' + 1) * k.1 + l' + 1) := by
    ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

/-- Injectivity of `oddDownscaleIndex N l hl` for every $\ell > 0$. -/
theorem injective_oddDownscaleIndex (N l : ℕ) (hl : 0 < l) :
    Function.Injective (oddDownscaleIndex N l hl) := by
  intro k₁ k₂ hk
  have hval : (2 * l - 1) * k₁.1 + (l - 1) = (2 * l - 1) * k₂.1 + (l - 1) := by
    simpa only [oddDownscaleIndex_val] using congr_arg Fin.val hk
  have hpos : 0 < 2 * l - 1 := by omega
  exact Fin.ext (Nat.mul_left_cancel hpos (Nat.add_right_cancel hval))

private lemma chebyshevNode_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) {k₁ : Fin n₁} {k₂ : Fin n₂}
    (hk : k₁.1 = k₂.1) :
    chebyshevNode n₁ k₁ = chebyshevNode n₂ k₂ := by
  subst hn
  congr 1
  exact Fin.ext hk

/-- Odd-scale nesting of first-kind Chebyshev zero nodes: for $N > 0$ and $\ell > 0$, the
coarse node `chebyshevNode N k` coincides with the fine node
`chebyshevNode ((2 * l - 1) * N) (oddDownscaleIndex N l hl k)`. -/
theorem chebyshevNode_odd_downscale {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (k : Fin N) :
    chebyshevNode N k = chebyshevNode ((2 * l - 1) * N) (oddDownscaleIndex N l hl k) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
  rw [chebyshevNode_succ_eq_chebyshevZeroNode,
    Polynomial.Chebyshev.chebyshevZeroNode_odd_mul N' l' k,
    ← chebyshevNode_succ_eq_chebyshevZeroNode]
  have hsub : (2 * l' + 1) * (N' + 1) - 1 + 1 = (2 * l' + 1) * (N' + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos (2 * l')) (Nat.succ_pos N'))
  have h1 : 2 * (l' + 1) - 1 = 2 * l' + 1 := by omega
  refine chebyshevNode_congr (by rw [hsub, h1]) ?_
  simp only [Fin.val_cast, Polynomial.Chebyshev.chebyshevZeroOddEmbed_val, oddDownscaleIndex_val,
    h1, Nat.add_sub_cancel]

/-- General odd-factor Chebyshev node nesting identity for $n = (2\ell - 1)N$. -/
theorem chebyshevNode_odd_mul_eq {N n l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (k : Fin N) :
    chebyshevNode N k =
      chebyshevNode n (Fin.cast (by rw [hn]) (oddDownscaleIndex N l hl k)) := by
  rw [chebyshevNode_odd_downscale hN hl k]
  exact chebyshevNode_congr hn.symm rfl

/-! ### Pointwise odd-downscaling output evaluation -/

/-- Pointwise odd-downscaling evaluation for gray-level images: when $n = (2\ell - 1)N$ and
$m = (2\ell - 1)M$ with $N, M, \ell > 0$, the resized output entry at $(k, h)$ equals the input
entry at the nested Chebyshev grid indices. -/
theorem lciResizeGray_odd_downscale_apply {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    (Iin : Matrix (Fin n) (Fin m) ℝ) (k : Fin N) (h : Fin M) :
    lciResizeGray Iin N M k h =
      Iin (Fin.cast (by rw [hn]) (oddDownscaleIndex N l hl k))
        (Fin.cast (by rw [hm]) (oddDownscaleIndex M l hl h)) := by
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (by omega) hN
  have hm_pos : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by omega) hM
  rw [lciResizeGray_apply, chebyshevNode_odd_mul_eq hN hl hn k,
    chebyshevNode_odd_mul_eq hM hl hm h]
  exact lciEval_chebyshevNode hn_pos hm_pos Iin _ _

/-- Pointwise odd-downscaling evaluation for three-channel RGB images: when $n = (2\ell - 1)N$
and $m = (2\ell - 1)M$ with $N, M, \ell > 0$, each channel $c$ of the resized output image at
$(k, h)$ equals the corresponding input channel entry at the nested Chebyshev grid indices. -/
theorem lciResizeRGB_odd_downscale_apply {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ) (c : Fin 3) (k : Fin N) (h : Fin M) :
    lciResizeRGB Iin N M c k h =
      Iin c (Fin.cast (by rw [hn]) (oddDownscaleIndex N l hl k))
        (Fin.cast (by rw [hm]) (oddDownscaleIndex M l hl h)) := by
  rw [lciResizeRGB_apply, lciResizeGray_odd_downscale_apply hN hM hl hn hm (Iin c) k h]

/-! ### Odd-scale downscaling MSE bound and noise-free exactness -/

/-- Odd-scale downscaling MSE bound for gray-level images: when $n = (2\ell - 1)N$ and
$m = (2\ell - 1)M$ with $N, M, \ell > 0$,
$\mathrm{MSE}(I^{\mathrm{res}}, I^{\mathrm{out}}) \le
(2\ell - 1)^2 \mathrm{MSE}(I, I^{\mathrm{in}})$. -/
theorem mseGray_lciResize_le (f fTilde : ℝ × ℝ → ℝ) {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M) :
    mseGray (sampleGrayImage f N M) (lciResizeGray (sampleGrayImage fTilde n m) N M) ≤
      (2 * (l : ℝ) - 1) ^ 2 * mseGray (sampleGrayImage f n m) (sampleGrayImage fTilde n m) := by
  let ιN : Fin N → Fin n := fun k ↦ Fin.cast (by rw [hn]) (oddDownscaleIndex N l hl k)
  let ιM : Fin M → Fin m := fun h ↦ Fin.cast (by rw [hm]) (oddDownscaleIndex M l hl h)
  let φ : Fin N × Fin M → Fin n × Fin m := Prod.map ιN ιM
  have hιN : Function.Injective ιN :=
    (Fin.cast_injective _).comp (injective_oddDownscaleIndex N l hl)
  have hιM : Function.Injective ιM :=
    (Fin.cast_injective _).comp (injective_oddDownscaleIndex M l hl)
  have hφ : Function.Injective φ := hιN.prodMap hιM
  have hentry : ∀ kh : Fin N × Fin M,
      (sampleGrayImage f N M kh.1 kh.2 -
        lciResizeGray (sampleGrayImage fTilde n m) N M kh.1 kh.2) ^ 2 =
      (sampleGrayImage f n m (φ kh).1 (φ kh).2 -
        sampleGrayImage fTilde n m (φ kh).1 (φ kh).2) ^ 2 := fun kh ↦ by
    rw [sampleGrayImage_apply, chebyshevNode_odd_mul_eq hN hl hn kh.1,
      chebyshevNode_odd_mul_eq hM hl hm kh.2,
      lciResizeGray_odd_downscale_apply hN hM hl hn hm (sampleGrayImage fTilde n m) kh.1 kh.2]
    rfl
  have hsum :
      ∑ k : Fin N, ∑ h : Fin M,
        (sampleGrayImage f N M k h -
          lciResizeGray (sampleGrayImage fTilde n m) N M k h) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin m,
        (sampleGrayImage f n m i j - sampleGrayImage fTilde n m i j) ^ 2 := by
    let g : Fin n × Fin m → ℝ := fun ij ↦
      (sampleGrayImage f n m ij.1 ij.2 - sampleGrayImage fTilde n m ij.1 ij.2) ^ 2
    have hprod :
        ∑ kh : Fin N × Fin M,
          (sampleGrayImage f N M kh.1 kh.2 -
            lciResizeGray (sampleGrayImage fTilde n m) N M kh.1 kh.2) ^ 2 ≤
        ∑ ij : Fin n × Fin m, g ij :=
      calc
        ∑ kh : Fin N × Fin M,
            (sampleGrayImage f N M kh.1 kh.2 -
              lciResizeGray (sampleGrayImage fTilde n m) N M kh.1 kh.2) ^ 2
          = ∑ kh : Fin N × Fin M, g (φ kh) :=
            Finset.sum_congr rfl fun kh _ ↦ hentry kh
        _ = ∑ ij ∈ Finset.univ.image φ, g ij :=
            (Finset.sum_image (fun x _ y _ hxy ↦ hφ hxy)).symm
        _ ≤ ∑ ij : Fin n × Fin m, g ij :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hprod
    exact hprod
  rw [mseGray_eq_sum_sq, mseGray_eq_sum_sq]
  have hl_ge : 1 ≤ 2 * l := by omega
  have hnR : (n : ℝ) = (2 * (l : ℝ) - 1) * (N : ℝ) := by
    rw [hn, Nat.cast_mul, Nat.cast_sub hl_ge]
    push_cast
    rfl
  have hmR : (m : ℝ) = (2 * (l : ℝ) - 1) * (M : ℝ) := by
    rw [hm, Nat.cast_mul, Nat.cast_sub hl_ge]
    push_cast
    rfl
  have hl_pos : (0 : ℝ) < 2 * (l : ℝ) - 1 := by
    have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hNM_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := by positivity
  have hrhs :
      (2 * (l : ℝ) - 1) ^ 2 *
        ((∑ i : Fin n, ∑ j : Fin m,
          (sampleGrayImage f n m i j - sampleGrayImage fTilde n m i j) ^ 2) /
          ((n : ℝ) * (m : ℝ))) =
      (∑ i : Fin n, ∑ j : Fin m,
        (sampleGrayImage f n m i j - sampleGrayImage fTilde n m i j) ^ 2) /
        ((N : ℝ) * (M : ℝ)) := by
    rw [hnR, hmR]
    field_simp [hl_pos.ne', hNM_pos.ne']
  rw [hrhs]
  exact div_le_div_of_nonneg_right hsum hNM_pos.le

/-- Odd-scale downscaling MSE bound for three-channel RGB images: when $n = (2\ell - 1)N$ and
$m = (2\ell - 1)M$ with $N, M, \ell > 0$,
$\mathrm{MSE}(\mathbf{I}^{\mathrm{res}}, \mathbf{I}^{\mathrm{out}}) \le
(2\ell - 1)^2 \mathrm{MSE}(\mathbf{I}, \mathbf{I}^{\mathrm{in}})$. -/
theorem mseRGB_lciResize_le (f fTilde : ℝ × ℝ → Fin 3 → ℝ) {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M) :
    mseRGB (sampleRGBImage f N M) (lciResizeRGB (sampleRGBImage fTilde n m) N M) ≤
      (2 * (l : ℝ) - 1) ^ 2 * mseRGB (sampleRGBImage f n m) (sampleRGBImage fTilde n m) := by
  rw [mseRGB_eq_mean_mseGray, mseRGB_eq_mean_mseGray, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simp only [sampleRGBImage_apply, lciResizeRGB_apply]
  exact mseGray_lciResize_le (fun p ↦ f p c) (fun p ↦ fTilde p c) hN hM hl hn hm

/-- Noise-free odd-scale downscaling output identity for gray-level images: when $n = (2\ell - 1)N$
and $m = (2\ell - 1)M$ with $N, M, \ell > 0$ and $I^{\mathrm{in}} = I$, the resized output
equals $I^{\mathrm{res}}$. -/
theorem lciResizeGray_eq_of_input_eq {f : ℝ × ℝ → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleGrayImage f n m) :
    lciResizeGray Iin N M = sampleGrayImage f N M := by
  ext k h
  rw [lciResizeGray_odd_downscale_apply hN hM hl hn hm Iin k h, hI,
    sampleGrayImage_apply, sampleGrayImage_apply,
    ← chebyshevNode_odd_mul_eq hN hl hn k, ← chebyshevNode_odd_mul_eq hM hl hm h]

/-- Noise-free odd-scale downscaling output identity for three-channel RGB images: when
$n = (2\ell - 1)N$ and $m = (2\ell - 1)M$ with $N, M, \ell > 0$ and
$\mathbf{I}^{\mathrm{in}} = \mathbf{I}$, the resized RGB output equals
$\mathbf{I}^{\mathrm{res}}$. -/
theorem lciResizeRGB_eq_of_input_eq {f : ℝ × ℝ → Fin 3 → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleRGBImage f n m) :
    lciResizeRGB Iin N M = sampleRGBImage f N M := by
  ext c k h
  rw [lciResizeRGB_apply,
    lciResizeGray_eq_of_input_eq hN hM hl hn hm (by rw [hI, sampleRGBImage_apply]),
    sampleRGBImage_entry, sampleGrayImage_apply]

/-- Vanishing gray-level MSE for noise-free odd-scale downscaling. -/
theorem mseGray_lciResize_eq_zero_of_input_eq {f : ℝ × ℝ → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleGrayImage f n m) :
    mseGray (sampleGrayImage f N M) (lciResizeGray Iin N M) = 0 := by
  rw [lciResizeGray_eq_of_input_eq hN hM hl hn hm hI, mseGray_self]

/-- Infinite gray-level PSNR (`⊤`) for noise-free odd-scale downscaling. -/
theorem psnrGray_lciResize_eq_top_of_input_eq {f : ℝ × ℝ → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleGrayImage f n m)
    (maxVal : ℝ := 255) :
    psnrGray (sampleGrayImage f N M) (lciResizeGray Iin N M) maxVal = ⊤ := by
  rw [lciResizeGray_eq_of_input_eq hN hM hl hn hm hI, psnrGray_self _ maxVal]

/-- Unit gray-level SSIM for noise-free odd-scale downscaling and any positive stabilization
constants $c_1, c_2 > 0$. -/
theorem ssim_lciResize_eq_one_of_input_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {f : ℝ × ℝ → ℝ} {N M n m l : ℕ} (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleGrayImage f n m) :
    ssim c₁ c₂ (sampleGrayImage f N M) (lciResizeGray Iin N M) = 1 := by
  rw [lciResizeGray_eq_of_input_eq hN hM hl hn hm hI, ssim_self hc₁ hc₂]

/-- Unit gray-level SSIM for noise-free odd-scale downscaling with the default 8-bit stabilization
constants `ssimC1`, `ssimC2`. -/
theorem ssim_default_lciResize_eq_one_of_input_eq
    {f : ℝ × ℝ → ℝ} {N M n m l : ℕ} (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleGrayImage f n m) :
    ssim ssimC1 ssimC2 (sampleGrayImage f N M) (lciResizeGray Iin N M) = 1 :=
  ssim_lciResize_eq_one_of_input_eq ssimC1_pos ssimC2_pos hN hM hl hn hm hI

/-- Vanishing RGB MSE for noise-free odd-scale downscaling. -/
theorem mseRGB_lciResize_eq_zero_of_input_eq {f : ℝ × ℝ → Fin 3 → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleRGBImage f n m) :
    mseRGB (sampleRGBImage f N M) (lciResizeRGB Iin N M) = 0 := by
  rw [lciResizeRGB_eq_of_input_eq hN hM hl hn hm hI, mseRGB_self]

/-- Infinite RGB PSNR (`⊤`) for noise-free odd-scale downscaling. -/
theorem psnrRGB_lciResize_eq_top_of_input_eq {f : ℝ × ℝ → Fin 3 → ℝ} {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleRGBImage f n m)
    (maxVal : ℝ := 255) :
    psnrRGB (sampleRGBImage f N M) (lciResizeRGB Iin N M) maxVal = ⊤ := by
  rw [lciResizeRGB_eq_of_input_eq hN hM hl hn hm hI, psnrRGB_self _ maxVal]

/-- Unit RGB SSIM for noise-free odd-scale downscaling and any positive stabilization constants
$c_1, c_2 > 0$. -/
theorem ssimRGB_lciResize_eq_one_of_input_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {f : ℝ × ℝ → Fin 3 → ℝ} {N M n m l : ℕ} (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleRGBImage f n m) :
    ssimRGB c₁ c₂ (sampleRGBImage f N M) (lciResizeRGB Iin N M) = 1 := by
  rw [lciResizeRGB_eq_of_input_eq hN hM hl hn hm hI, ssimRGB_self hc₁ hc₂]

/-- Unit RGB SSIM for noise-free odd-scale downscaling with the default 8-bit stabilization
constants `ssimC1`, `ssimC2`. -/
theorem ssimRGB_default_lciResize_eq_one_of_input_eq
    {f : ℝ × ℝ → Fin 3 → ℝ} {N M n m l : ℕ} (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M)
    {Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ} (hI : Iin = sampleRGBImage f n m) :
    ssimRGB ssimC1 ssimC2 (sampleRGBImage f N M) (lciResizeRGB Iin N M) = 1 :=
  ssimRGB_lciResize_eq_one_of_input_eq ssimC1_pos ssimC2_pos hN hM hl hn hm hI

/-- Combined odd-scale downscaling MSE bound and noise-free exactness theorem for gray-level
images. -/
theorem proposition_4_1_gray (f fTilde : ℝ × ℝ → ℝ) {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M) :
    mseGray (sampleGrayImage f N M) (lciResizeGray (sampleGrayImage fTilde n m) N M) ≤
      (2 * (l : ℝ) - 1) ^ 2 *
        mseGray (sampleGrayImage f n m) (sampleGrayImage fTilde n m) ∧
    (sampleGrayImage f n m = sampleGrayImage fTilde n m →
      mseGray (sampleGrayImage f N M) (lciResizeGray (sampleGrayImage fTilde n m) N M) = 0 ∧
      psnrGray (sampleGrayImage f N M) (lciResizeGray (sampleGrayImage fTilde n m) N M) = ⊤ ∧
      ssim ssimC1 ssimC2 (sampleGrayImage f N M)
        (lciResizeGray (sampleGrayImage fTilde n m) N M) = 1 ∧
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
        ssim c₁ c₂ (sampleGrayImage f N M)
          (lciResizeGray (sampleGrayImage fTilde n m) N M) = 1) := by
  refine ⟨mseGray_lciResize_le f fTilde hN hM hl hn hm, fun hI ↦ ?_⟩
  refine ⟨mseGray_lciResize_eq_zero_of_input_eq hN hM hl hn hm hI.symm,
    psnrGray_lciResize_eq_top_of_input_eq hN hM hl hn hm hI.symm,
    ssim_default_lciResize_eq_one_of_input_eq hN hM hl hn hm hI.symm,
    fun hc₁ hc₂ ↦ ssim_lciResize_eq_one_of_input_eq hc₁ hc₂ hN hM hl hn hm hI.symm⟩

/-- Combined odd-scale downscaling MSE bound and noise-free exactness theorem for three-channel
RGB color images. -/
theorem proposition_4_1_rgb (f fTilde : ℝ × ℝ → Fin 3 → ℝ) {N M n m l : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hl : 0 < l)
    (hn : n = (2 * l - 1) * N) (hm : m = (2 * l - 1) * M) :
    mseRGB (sampleRGBImage f N M) (lciResizeRGB (sampleRGBImage fTilde n m) N M) ≤
      (2 * (l : ℝ) - 1) ^ 2 *
        mseRGB (sampleRGBImage f n m) (sampleRGBImage fTilde n m) ∧
    (sampleRGBImage f n m = sampleRGBImage fTilde n m →
      mseRGB (sampleRGBImage f N M) (lciResizeRGB (sampleRGBImage fTilde n m) N M) = 0 ∧
      psnrRGB (sampleRGBImage f N M) (lciResizeRGB (sampleRGBImage fTilde n m) N M) = ⊤ ∧
      ssimRGB ssimC1 ssimC2 (sampleRGBImage f N M)
        (lciResizeRGB (sampleRGBImage fTilde n m) N M) = 1 ∧
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
        ssimRGB c₁ c₂ (sampleRGBImage f N M)
          (lciResizeRGB (sampleRGBImage fTilde n m) N M) = 1) := by
  refine ⟨mseRGB_lciResize_le f fTilde hN hM hl hn hm, fun hI ↦ ?_⟩
  refine ⟨mseRGB_lciResize_eq_zero_of_input_eq hN hM hl hn hm hI.symm,
    psnrRGB_lciResize_eq_top_of_input_eq hN hM hl hn hm hI.symm,
    ssimRGB_default_lciResize_eq_one_of_input_eq hN hM hl hn hm hI.symm,
    fun hc₁ hc₂ ↦ ssimRGB_lciResize_eq_one_of_input_eq hc₁ hc₂ hN hM hl hn hm hI.symm⟩

/-! ### Concrete intended-domain non-vacuity and sharpness witnesses -/

private lemma downscale3x_params :
    0 < (2 : ℕ) ∧ 0 < (3 : ℕ) ∧ 0 < (2 : ℕ) ∧
      (6 : ℕ) = (2 * 2 - 1) * 2 ∧ (9 : ℕ) = (2 * 2 - 1) * 3 := by
  decide

private lemma chebyshevNode_three_zero_ne_one : chebyshevNode 3 0 ≠ chebyshevNode 3 1 :=
  (injective_chebyshevNode (by omega)).ne (by decide)

/-- Concrete noise-free gray-level $3\times$ downscaling witness ($\ell = 2$, $6 \times 9 \to
2 \times 3$) on the non-constant affine image $f(x, y) = 2x + 3y + 1$: verifies exact output
reproduction, zero MSE, infinite PSNR, and unit SSIM. -/
theorem downscale3x_gray_noiseFree_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
    let Iin := sampleGrayImage f 6 9
    let Ires := sampleGrayImage f 2 3
    let Iout := lciResizeGray Iin 2 3
    (∃ k₁ h₁ k₂ h₂, Ires k₁ h₁ ≠ Ires k₂ h₂) ∧
      Iout = Ires ∧
      mseGray Ires Iout = 0 ∧
      psnrGray Ires Iout = ⊤ ∧
      ssim ssimC1 ssimC2 Ires Iout = 1 := by
  dsimp only
  set f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
  set Iin := sampleGrayImage f 6 9
  set Ires := sampleGrayImage f 2 3
  obtain ⟨hN, hM, hl, hn, hm⟩ := downscale3x_params
  have hnc : ∃ k₁ h₁ k₂ h₂, Ires k₁ h₁ ≠ Ires k₂ h₂ := by
    refine ⟨0, 0, 0, 1, ?_⟩
    simp only [Ires, sampleGrayImage_apply, f]
    intro heq
    exact chebyshevNode_three_zero_ne_one (by linarith)
  have hI : Iin = sampleGrayImage f 6 9 := rfl
  exact ⟨hnc,
    lciResizeGray_eq_of_input_eq hN hM hl hn hm hI,
    mseGray_lciResize_eq_zero_of_input_eq hN hM hl hn hm hI,
    psnrGray_lciResize_eq_top_of_input_eq hN hM hl hn hm hI,
    ssim_default_lciResize_eq_one_of_input_eq hN hM hl hn hm hI⟩

/-- Concrete noise-free RGB $3\times$ downscaling witness ($\ell = 2$, $6 \times 9 \to 2 \times 3$)
on a non-constant three-channel affine color image: verifies exact output reproduction, zero RGB
MSE, infinite RGB PSNR, and unit RGB SSIM. -/
theorem downscale3x_rgb_noiseFree_witness :
    let f : ℝ × ℝ → Fin 3 → ℝ := fun p c ↦ ![2 * p.1 + 1, 3 * p.2 + 2, p.1 + p.2 + 3] c
    let Iin := sampleRGBImage f 6 9
    let Ires := sampleRGBImage f 2 3
    let Iout := lciResizeRGB Iin 2 3
    (∃ c k₁ h₁ k₂ h₂, Ires c k₁ h₁ ≠ Ires c k₂ h₂) ∧
      Iout = Ires ∧
      mseRGB Ires Iout = 0 ∧
      psnrRGB Ires Iout = ⊤ ∧
      ssimRGB ssimC1 ssimC2 Ires Iout = 1 := by
  dsimp only
  set f : ℝ × ℝ → Fin 3 → ℝ := fun p c ↦ ![2 * p.1 + 1, 3 * p.2 + 2, p.1 + p.2 + 3] c
  set Iin := sampleRGBImage f 6 9
  set Ires := sampleRGBImage f 2 3
  obtain ⟨hN, hM, hl, hn, hm⟩ := downscale3x_params
  have hnc : ∃ c k₁ h₁ k₂ h₂, Ires c k₁ h₁ ≠ Ires c k₂ h₂ := by
    refine ⟨0, 0, 0, 1, 0, ?_⟩
    simp only [Ires, sampleRGBImage_entry, f, Matrix.cons_val_zero]
    intro heq
    exact (injective_chebyshevNode (by omega)).ne (by decide) (by linarith :
      chebyshevNode 2 0 = chebyshevNode 2 1)
  have hI : Iin = sampleRGBImage f 6 9 := rfl
  exact ⟨hnc,
    lciResizeRGB_eq_of_input_eq hN hM hl hn hm hI,
    mseRGB_lciResize_eq_zero_of_input_eq hN hM hl hn hm hI,
    psnrRGB_lciResize_eq_top_of_input_eq hN hM hl hn hm hI,
    ssimRGB_default_lciResize_eq_one_of_input_eq hN hM hl hn hm hI⟩

/-- Concrete noisy gray-level $3\times$ downscaling witness ($\ell = 2$, $6 \times 9 \to
2 \times 3$): exhibits a perturbed input `Iin ≠ I` with strictly positive output error satisfying
$\mathrm{MSE}(I^{\mathrm{res}}, I^{\mathrm{out}}) \le 9\,\mathrm{MSE}(I, I^{\mathrm{in}})$. -/
theorem downscale3x_gray_noisy_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
    let fTilde : ℝ × ℝ → ℝ := fun p ↦ f p + 1
    let I := sampleGrayImage f 6 9
    let Iin := sampleGrayImage fTilde 6 9
    let Ires := sampleGrayImage f 2 3
    let Iout := lciResizeGray Iin 2 3
    (∃ k₁ h₁ k₂ h₂, Ires k₁ h₁ ≠ Ires k₂ h₂) ∧
      Iin ≠ I ∧
      0 < mseGray Ires Iout ∧
      mseGray Ires Iout ≤ 9 * mseGray I Iin := by
  dsimp only
  set f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
  set fTilde : ℝ × ℝ → ℝ := fun p ↦ f p + 1
  set I := sampleGrayImage f 6 9
  set Iin := sampleGrayImage fTilde 6 9
  set Ires := sampleGrayImage f 2 3
  set Iout := lciResizeGray Iin 2 3
  obtain ⟨hN, hM, hl, hn, hm⟩ := downscale3x_params
  have hnc : ∃ k₁ h₁ k₂ h₂, Ires k₁ h₁ ≠ Ires k₂ h₂ := by
    refine ⟨0, 0, 0, 1, ?_⟩
    simp only [Ires, sampleGrayImage_apply, f]
    intro heq
    exact chebyshevNode_three_zero_ne_one (by linarith)
  have hne : Iin ≠ I := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Iin, I, sampleGrayImage_apply, fTilde] at h00
    linarith
  have hmse_pos : 0 < mseGray Ires Iout := by
    have hentry : ∀ (k : Fin 2) (h : Fin 3), (Ires k h - Iout k h) ^ 2 = 1 := fun k h ↦ by
      dsimp only [Ires, Iout]
      rw [lciResizeGray_odd_downscale_apply hN hM hl hn hm Iin k h]
      simp only [Iin, sampleGrayImage_apply, fTilde]
      rw [← chebyshevNode_odd_mul_eq hN hl hn k, ← chebyshevNode_odd_mul_eq hM hl hm h]
      ring
    rw [mseGray_eq_sum_sq]
    simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmse_le : mseGray Ires Iout ≤ 9 * mseGray I Iin := by
    have hbound := mseGray_lciResize_le f fTilde hN hM hl hn hm
    norm_num at hbound
    exact hbound
  exact ⟨hnc, hne, hmse_pos, hmse_le⟩

/-- Sharpness counterexample for even-scale downscaling ($s = 2$, $2 \times 2 \to 1 \times 1$): on
the non-constant image $f(x, y) = x^2 + x$ with noise-free input `Iin = sampleGrayImage f 2 2`,
the downscaled output fails to match `sampleGrayImage f 1 1` and incurs strictly positive MSE. -/
theorem downscale2x_even_nonExact_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.1
    let Iin := sampleGrayImage f 2 2
    (∃ i₁ j₁ i₂ j₂, Iin i₁ j₁ ≠ Iin i₂ j₂) ∧
      lciResizeGray Iin 1 1 0 0 = 1 / 2 ∧
      sampleGrayImage f 1 1 0 0 = 0 ∧
      lciResizeGray Iin 1 1 0 0 ≠ sampleGrayImage f 1 1 0 0 ∧
      0 < mseGray (sampleGrayImage f 1 1) (lciResizeGray Iin 1 1) := by
  dsimp only
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.1
  set Iin := sampleGrayImage f 2 2
  have hnode1 : chebyshevNode 1 0 = 0 := by
    rw [chebyshevNode_eq_cos, ← Real.cos_pi_div_two]
    congr 1
    simp only [Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one]
    ring
  have hnode20 : chebyshevNode 2 0 = Real.sqrt 2 / 2 := by
    rw [chebyshevNode_eq_cos, ← Real.cos_pi_div_four]
    congr 1
    simp only [Fin.val_zero, CharP.cast_eq_zero]
    ring
  have hnode21 : chebyshevNode 2 1 = -(Real.sqrt 2 / 2) := by
    rw [chebyshevNode_eq_cos, ← Real.cos_pi_div_four, ← Real.cos_pi_sub]
    congr 1
    simp only [Fin.val_one, Nat.cast_one]
    ring
  have hsqrt_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hl0 : (lagrangeBasis 2 0).eval 0 = 1 / 2 := by
    rw [eval_lagrangeBasis_eq_prod,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide,
      Finset.prod_singleton, hnode20, hnode21,
      show (0 - -(Real.sqrt 2 / 2)) / (Real.sqrt 2 / 2 - -(Real.sqrt 2 / 2)) =
        (Real.sqrt 2 / 2) / Real.sqrt 2 by ring,
      div_div_cancel_left₀ hsqrt_ne]
    norm_num
  have hl1 : (lagrangeBasis 2 1).eval 0 = 1 / 2 := by
    rw [eval_lagrangeBasis_eq_prod,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} from by decide,
      Finset.prod_singleton, hnode20, hnode21,
      show (0 - Real.sqrt 2 / 2) / (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) =
        (Real.sqrt 2 / 2) / Real.sqrt 2 by ring,
      div_div_cancel_left₀ hsqrt_ne]
    norm_num
  have hnc : ∃ i₁ j₁ i₂ j₂, Iin i₁ j₁ ≠ Iin i₂ j₂ := by
    refine ⟨0, 0, 1, 0, ?_⟩
    simp only [Iin, sampleGrayImage_apply, f, hnode20, hnode21]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hout : lciResizeGray Iin 1 1 0 0 = 1 / 2 := by
    rw [lciResizeGray_apply, hnode1, lciEval_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Iin, sampleGrayImage_apply, f, hnode20, hnode21, hl0, hl1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    ring
  have hres : sampleGrayImage f 1 1 0 0 = 0 := by
    simp only [f, sampleGrayImage_apply, hnode1]
    norm_num
  have hne : lciResizeGray Iin 1 1 0 0 ≠ sampleGrayImage f 1 1 0 0 := by
    rw [hout, hres]
    norm_num
  have hmse : 0 < mseGray (sampleGrayImage f 1 1) (lciResizeGray Iin 1 1) := by
    rw [mseGray_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one, hres, hout]
    norm_num
  exact ⟨hnc, hout, hres, hne, hmse⟩

end Papers.arxiv_2109_03779

end
