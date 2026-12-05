module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.TubalScalars

/-!
# Conjugation Involution on Transform Indices for Doubly Real-Preserving Transforms

Any doubly real-preserving invertible matrix `L : Matrix (Fin p) (Fin p) ℂ` induces a canonical
involution `τ : Fin p → Fin p` on transform indices such that `(φ_L(a))(τ k) = conj(φ_L(a)(k))`
for every tubal scalar `a : Fin p → ℝ`. Consequently, any complex vector `c : Fin p → ℂ`
satisfying `c (τ k) = conj(c k)` has real inverse transform `φ_L⁻¹(c) ∈ ℝ^p`.

## Main declarations

- `conjInvol`: chosen conjugation involution `τ : Fin p → Fin p` for a doubly real-preserving `L`.
- `phiMap_conjInvol`, `conjInvol_involutive`: defining properties of `conjInvol L`.
- `isRealVec_phiInvComplex_of_conj_inv`, `phiMap_phiInvMap_of_conj_inv`: real inverse transform
  criterion for `τ`-conjugate-symmetric complex vectors.

## Source correspondence

Supports Sections 2.5 and 3.2–3.3 of `main.tex`
(`arXiv:2105.00793`), ensuring T-SVD factors `U, V` and low-tubal-rank factors `B, C` lie in
the real tubal scalar module `𝕂_p(L)`.
-/

public section

namespace Papers.arxiv_2105_00793

private lemma mul_inv_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    L * L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hL)

private lemma ofRealVec_inj {p : ℕ} : Function.Injective (ofRealVec (p := p)) := by
  intro a b h
  ext k
  simpa using congr_arg Complex.re (congr_fun h k)

private lemma phiMap_inj {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    Function.Injective (phiMap L) := by
  intro a b h
  apply ofRealVec_inj
  have ha := congr_arg (phiInvComplex L) h
  simpa [phiInvComplex_phiMap hL] using ha

private lemma phiMap_neg {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) :
    phiMap L (-a) = -phiMap L a := by
  ext k
  simp [phiMap_apply]

private lemma phiMap_sub {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) :
    phiMap L (a - b) = phiMap L a - phiMap L b := by
  rw [sub_eq_add_neg, phiMap_add, phiMap_neg, ← sub_eq_add_neg]

private lemma decomp_complex_vec {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L)
    (v : Fin p → ℂ) :
    v = phiMap L (reVec (phiInvComplex L v)) +
      Complex.I • phiMap L (reVec (phiInvComplex L (-Complex.I • v))) := by
  set w := phiInvComplex L v
  have hmulI : phiInvComplex L (-Complex.I • v) = -Complex.I • w := by
    ext j
    simp only [w, phiInvComplex_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hw : w = ofRealVec (reVec w) + Complex.I • ofRealVec (reVec (-Complex.I • w)) := by
    ext j
    apply Complex.ext
    · simp
    · simp [Complex.mul_im]
  calc
    v = L.mulVec w := by
          simp [w, phiInvComplex_def, Matrix.mulVec_mulVec, mul_inv_isUnit hL]
    _ = L.mulVec (ofRealVec (reVec w) + Complex.I • ofRealVec (reVec (-Complex.I • w))) := by
          rw [← hw]
    _ = phiMap L (reVec w) + Complex.I • phiMap L (reVec (-Complex.I • w)) := by
          ext j
          simp only [phiMap_apply, ofRealVec_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = phiMap L (reVec (phiInvComplex L v)) +
          Complex.I • phiMap L (reVec (phiInvComplex L (-Complex.I • v))) := by
          rw [hmulI]

private lemma phiMap_add_I_smul_injective {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L)
    {a₁ b₁ a₂ b₂ : Fin p → ℝ}
    (h : phiMap L a₁ + Complex.I • phiMap L b₁ = phiMap L a₂ + Complex.I • phiMap L b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hinv_add : ∀ x y : Fin p → ℝ,
      phiInvComplex L (phiMap L x + Complex.I • phiMap L y) =
        ofRealVec x + Complex.I • ofRealVec y := by
    intro x y
    have hlin : phiInvComplex L (phiMap L x + Complex.I • phiMap L y) =
        phiInvComplex L (phiMap L x) + Complex.I • phiInvComplex L (phiMap L y) := by
      ext j
      simp only [phiInvComplex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlin, phiInvComplex_phiMap hL, phiInvComplex_phiMap hL]
  have h1 := congr_arg (phiInvComplex L) h
  rw [hinv_add, hinv_add] at h1
  refine ⟨?_, ?_⟩
  · ext j
    simpa using congr_arg Complex.re (congr_fun h1 j)
  · ext j
    simpa using congr_arg Complex.im (congr_fun h1 j)

private lemma conjVec_decomp {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a b : Fin p → ℝ) :
    conjVec (phiMap L a + Complex.I • phiMap L b) =
      phiMap L (tubalTranspose L a) + Complex.I • phiMap L (-tubalTranspose L b) := by
  ext j
  simp only [conjVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul,
    Complex.star_def, Complex.conj_I, phiMap_tubalTranspose hL, phiMap_neg, Pi.neg_apply]
  ring

private lemma single_one_decomp {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (k : Fin p) :
    let a := reVec (phiInvComplex L (Pi.single k 1))
    let b := reVec (phiInvComplex L (-Complex.I • Pi.single k 1))
    Pi.single k (1 : ℂ) = phiMap L a + Complex.I • phiMap L b ∧
      tubalTranspose L a = a ∧ tubalTranspose L b = -b := by
  intro a b
  have hdec : Pi.single k (1 : ℂ) = phiMap L a + Complex.I • phiMap L b :=
    decomp_complex_vec hL.1.1 (Pi.single k 1)
  have hconj : conjVec (Pi.single k (1 : ℂ)) = Pi.single k (1 : ℂ) := by
    ext j
    simp only [conjVec_apply, Pi.single_apply]
    split_ifs <;> simp
  have hsym : phiMap L a + Complex.I • phiMap L b =
      phiMap L (tubalTranspose L a) + Complex.I • phiMap L (-tubalTranspose L b) := by
    rw [← hdec, ← hconj, hdec, conjVec_decomp hL]
  obtain ⟨ha, hb⟩ := phiMap_add_I_smul_injective hL.1.1 hsym
  refine ⟨hdec, ha.symm, ?_⟩
  have hb' := congr_arg Neg.neg hb
  simpa using hb'.symm

private lemma exists_conj_index {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (k : Fin p) :
    ∃ l : Fin p, ∀ x : Fin p → ℝ, phiMap L x l = star (phiMap L x k) := by
  by_cases hreal : ∀ x : Fin p → ℝ, (phiMap L x k).im = 0
  · refine ⟨k, fun x ↦ ?_⟩
    apply Complex.ext
    · simp
    · simp only [Complex.star_def, Complex.conj_im, hreal x, neg_zero]
  · push Not at hreal
    rcases hreal with ⟨x₀, hx₀⟩
    obtain ⟨hdec, _, hb_anti⟩ := single_one_decomp hL k
    set a := reVec (phiInvComplex L (Pi.single k 1))
    set b := reVec (phiInvComplex L (-Complex.I • Pi.single k 1))
    by_cases hex_off : ∃ l : Fin p, l ≠ k ∧ phiMap L b l ≠ 0
    · rcases hex_off with ⟨l, hlk, hbl⟩
      have hal : phiMap L a l = -Complex.I * phiMap L b l := by
        have h0 := congr_fun hdec l
        simp only [Pi.single_apply, hlk, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at h0
        linear_combination -h0
      have hv_formula : ∀ x : Fin p → ℝ,
          tubalTranspose L (tubalMul L x b) =
            (phiMap L x k).im • a - (phiMap L x k).re • b := by
        intro x
        set u := tubalMul L x a
        set v := tubalMul L x b
        set r := (phiMap L x k).re
        set s := (phiMap L x k).im
        have huv : phiMap L u + Complex.I • phiMap L v = Pi.single k (phiMap L x k) := by
          ext j
          have hj := congr_fun hdec j
          simp only [u, v, phiMap_tubalMul hL.1, hadamardVec_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hj ⊢
          split_ifs at hj ⊢ with hjk
          · subst hjk
            calc
              phiMap L x j * phiMap L a j + Complex.I * (phiMap L x j * phiMap L b j)
                = phiMap L x j * (phiMap L a j + Complex.I * phiMap L b j) := by ring
              _ = phiMap L x j * 1 := by rw [← hj]
              _ = phiMap L x j := mul_one _
          · calc
              phiMap L x j * phiMap L a j + Complex.I * (phiMap L x j * phiMap L b j)
                = phiMap L x j * (phiMap L a j + Complex.I * phiMap L b j) := by ring
              _ = phiMap L x j * 0 := by rw [← hj]
              _ = 0 := mul_zero _
        have hconj_uv : phiMap L (tubalTranspose L u) + Complex.I • phiMap L (-tubalTranspose L v) =
            Pi.single k (star (phiMap L x k)) := by
          rw [← conjVec_decomp hL, huv]
          ext j
          simp only [conjVec_apply, Pi.single_apply]
          split_ifs <;> simp
        have hsingle_star : Pi.single k (star (phiMap L x k)) =
            phiMap L (r • a + s • b) + Complex.I • phiMap L (r • b - s • a) := by
          ext j
          have hj := congr_fun hdec j
          simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            phiMap_add, phiMap_sub, phiMap_smul, Pi.sub_apply] at hj ⊢
          split_ifs at hj ⊢ with hjk
          · subst hjk
            have hstar_x : star (phiMap L x j) = (r : ℂ) - (s : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [r, s]
            rw [hstar_x]
            calc
              (r : ℂ) - (s : ℂ) * Complex.I
                = ((r : ℂ) - (s : ℂ) * Complex.I) *
                    (phiMap L a j + Complex.I * phiMap L b j) := by rw [← hj, mul_one]
              _ = (r : ℂ) * phiMap L a j + (s : ℂ) * phiMap L b j +
                    Complex.I * ((r : ℂ) * phiMap L b j - (s : ℂ) * phiMap L a j) := by
                  ring_nf
                  rw [Complex.I_sq]
                  ring
          · have ha0 : phiMap L a j = -Complex.I * phiMap L b j := by linear_combination hj.symm
            rw [ha0]
            ring_nf
            rw [Complex.I_sq]
            ring
        obtain ⟨_, hv_eq⟩ := phiMap_add_I_smul_injective hL.1.1 (hconj_uv.trans hsingle_star)
        have hv_eq' := congr_arg Neg.neg hv_eq
        simpa [sub_eq_add_neg, add_comm] using hv_eq'
      have hrel : ∀ x : Fin p → ℝ,
          star (phiMap L x l) * star (phiMap L b l) = -phiMap L x k * phiMap L b l := by
        intro x
        have hl := congr_fun (congr_arg (phiMap L) (hv_formula x)) l
        rw [phiMap_tubalTranspose hL] at hl
        simp only [conjVec_apply, phiMap_tubalMul hL.1, hadamardVec_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, phiMap_sub, phiMap_smul, hal] at hl
        have hx_decomp : (((phiMap L x k).re : ℂ) + ((phiMap L x k).im : ℂ) * Complex.I) =
            phiMap L x k := Complex.re_add_im (phiMap L x k)
        calc
          star (phiMap L x l) * star (phiMap L b l)
            = star (phiMap L b l * phiMap L x l) :=
                (star_mul (phiMap L b l) (phiMap L x l)).symm
          _ = star (phiMap L x l * phiMap L b l) := by rw [mul_comm]
          _ = ((phiMap L x k).im : ℂ) * (-Complex.I * phiMap L b l) -
                ((phiMap L x k).re : ℂ) * phiMap L b l := hl
          _ = -(((phiMap L x k).re : ℂ) + ((phiMap L x k).im : ℂ) * Complex.I) *
                phiMap L b l := by ring
          _ = -phiMap L x k * phiMap L b l := by rw [hx_decomp]
      have hb_star : star (phiMap L b l) = -phiMap L b l := by
        have h1 := hrel (tubalOne L)
        simp only [phiMap_tubalOne hL.1, star_one, one_mul, neg_mul] at h1
        exact h1
      refine ⟨l, fun x ↦ ?_⟩
      have hx := hrel x
      rw [hb_star] at hx
      have hx' : star (phiMap L x l) * phiMap L b l = phiMap L x k * phiMap L b l := by
        linear_combination -hx
      have hconj_l : star (phiMap L x l) = phiMap L x k := mul_right_cancel₀ hbl hx'
      simpa using congr_arg star hconj_l
    · push Not at hex_off
      have hb_single : phiMap L b = Pi.single k (phiMap L b k) := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [Pi.single_apply, hjk, ↓reduceIte, hex_off j hjk]
      have hb_re_zero : (phiMap L b k).re = 0 := by
        have h1 := congr_fun (congr_arg (phiMap L) hb_anti) k
        rw [phiMap_tubalTranspose hL, phiMap_neg, Pi.neg_apply] at h1
        simp only [conjVec_apply, Complex.star_def] at h1
        have hre := congr_arg Complex.re h1
        simp only [Complex.conj_re, Complex.neg_re] at hre
        linarith
      set y := (phiMap L b k).im
      have hbk_eq : phiMap L b k = (y : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, hb_re_zero]
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, add_zero, y]
      have ha_single : phiMap L a = Pi.single k ((1 + y : ℝ) : ℂ) := by
        ext j
        have hj := congr_fun hdec j
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, hbk_eq] at hj ⊢
          push_cast
          calc
            phiMap L a j = 1 - Complex.I * ((y : ℂ) * Complex.I) := by linear_combination -hj
            _ = 1 - (y : ℂ) * Complex.I ^ 2 := by ring
            _ = 1 + (y : ℂ) := by rw [Complex.I_sq]; ring
        · simp only [Pi.single_apply, hjk, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, hex_off j hjk, mul_zero, add_zero] at hj ⊢
          exact hj.symm
      by_cases hy : 1 + y = 0
      · have hy_neg : y = -1 := by linarith
        have hbk_negI : phiMap L b = Pi.single k (-Complex.I) := by
          rw [hb_single, hbk_eq, hy_neg]
          push_cast
          ring_nf
        have h1_eq : Pi.single k (phiMap L x₀ k) =
            phiMap L (-((phiMap L x₀ k).im • b)) +
              Complex.I • phiMap L ((phiMap L x₀ k).re • b) := by
          ext j
          simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            phiMap_neg, phiMap_smul, Pi.neg_apply, hbk_negI]
          split_ifs with hjk
          · subst hjk
            calc
              phiMap L x₀ j
                = ((phiMap L x₀ j).re : ℂ) + ((phiMap L x₀ j).im : ℂ) * Complex.I :=
                    (Complex.re_add_im (phiMap L x₀ j)).symm
              _ = -(((phiMap L x₀ j).im : ℂ) * -Complex.I) +
                    Complex.I * (((phiMap L x₀ j).re : ℂ) * -Complex.I) := by
                  calc
                    ((phiMap L x₀ j).re : ℂ) + ((phiMap L x₀ j).im : ℂ) * Complex.I
                      = ((phiMap L x₀ j).re : ℂ) * (-(Complex.I ^ 2)) +
                          ((phiMap L x₀ j).im : ℂ) * Complex.I := by
                          rw [Complex.I_sq]; ring
                    _ = -(((phiMap L x₀ j).im : ℂ) * -Complex.I) +
                          Complex.I * (((phiMap L x₀ j).re : ℂ) * -Complex.I) := by ring
          · simp only [mul_zero, neg_zero, add_zero]
        have h2_eq : Pi.single k (phiMap L x₀ k) =
            phiMap L 0 + Complex.I • phiMap L (tubalMul L x₀ b) := by
          ext j
          simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiMap_zero,
            Pi.zero_apply, zero_add, phiMap_tubalMul hL.1, hadamardVec_apply, hbk_negI]
          split_ifs with hjk
          · subst hjk
            calc
              phiMap L x₀ j
                = phiMap L x₀ j * (-(Complex.I ^ 2)) := by rw [Complex.I_sq]; ring
              _ = Complex.I * (phiMap L x₀ j * -Complex.I) := by ring
          · simp only [mul_zero]
        obtain ⟨hzero, _⟩ := phiMap_add_I_smul_injective hL.1.1 (h1_eq.symm.trans h2_eq)
        have hzero_k := congr_fun (congr_arg (phiMap L) hzero) k
        simp only [phiMap_neg, phiMap_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          hbk_negI, Pi.single_eq_same, phiMap_zero, Pi.zero_apply] at hzero_k
        have him_c : ((phiMap L x₀ k).im : ℂ) = 0 := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          linear_combination hzero_k
        exact False.elim (hx₀ (Complex.ofReal_eq_zero.mp him_c))
      · set c := (1 + y)⁻¹ • a
        have hc_single : phiMap L c = Pi.single k 1 := by
          ext j
          simp only [c, phiMap_smul, Pi.smul_apply, smul_eq_mul, ha_single, Pi.single_apply]
          split_ifs with hjk
          · subst hjk
            have hyc : ((1 + y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
            push_cast at hyc ⊢
            exact inv_mul_cancel₀ hyc
          · simp
        have h1_eq : Pi.single k (phiMap L x₀ k) =
            phiMap L ((phiMap L x₀ k).re • c) +
              Complex.I • phiMap L ((phiMap L x₀ k).im • c) := by
          ext j
          simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            phiMap_smul, hc_single]
          split_ifs with hjk
          · subst hjk
            simp only [mul_one]
            calc
              phiMap L x₀ j
                = ((phiMap L x₀ j).re : ℂ) + ((phiMap L x₀ j).im : ℂ) * Complex.I :=
                    (Complex.re_add_im (phiMap L x₀ j)).symm
              _ = ((phiMap L x₀ j).re : ℂ) + Complex.I * ((phiMap L x₀ j).im : ℂ) := by ring
          · simp only [mul_zero, add_zero]
        have h2_eq : Pi.single k (phiMap L x₀ k) =
            phiMap L (tubalMul L x₀ c) + Complex.I • phiMap L 0 := by
          ext j
          simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            phiMap_tubalMul hL.1, hadamardVec_apply, hc_single, phiMap_zero,
            Pi.zero_apply, mul_zero, add_zero]
          split_ifs with hjk
          · subst hjk; simp
          · simp only [mul_zero]
        obtain ⟨_, him_eq⟩ := phiMap_add_I_smul_injective hL.1.1 (h1_eq.symm.trans h2_eq)
        have him_k := congr_fun (congr_arg (phiMap L) him_eq) k
        simp only [phiMap_smul, Pi.smul_apply, smul_eq_mul, hc_single, Pi.single_eq_same,
          mul_one, phiMap_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at him_k
        exact False.elim (hx₀ him_k)

/-- Canonical conjugation involution `τ : Fin p → Fin p` associated to a doubly real-preserving
transformation `L`. -/
noncomputable def conjInvol {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (k : Fin p) : Fin p :=
  Classical.choose (exists_conj_index hL k)

/-- `(φ_L(a))(conjInvol hL k) = conj(φ_L(a)(k))` for every `a : Fin p → ℝ`. -/
theorem phiMap_conjInvol {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a : Fin p → ℝ) (k : Fin p) :
    phiMap L a (conjInvol hL k) = star (phiMap L a k) :=
  Classical.choose_spec (exists_conj_index hL k) a

/-- `conjInvol hL` is an involution on `Fin p`. -/
theorem conjInvol_involutive {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (k : Fin p) :
    conjInvol hL (conjInvol hL k) = k := by
  by_contra hne
  obtain ⟨hdec, _, _⟩ := single_one_decomp hL k
  set a := reVec (phiInvComplex L (Pi.single k 1))
  set b := reVec (phiInvComplex L (-Complex.I • Pi.single k 1))
  have h1 := congr_fun hdec (conjInvol hL (conjInvol hL k))
  have h0 := congr_fun hdec k
  have ha_eq : phiMap L a (conjInvol hL (conjInvol hL k)) = phiMap L a k := by
    rw [phiMap_conjInvol hL, phiMap_conjInvol hL, star_star]
  have hb_eq : phiMap L b (conjInvol hL (conjInvol hL k)) = phiMap L b k := by
    rw [phiMap_conjInvol hL, phiMap_conjInvol hL, star_star]
  simp only [Pi.single_apply, hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ha_eq, hb_eq] at h1 h0
  rw [← h0] at h1
  exact zero_ne_one h1

theorem conjInvol_injective {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) : Function.Injective (conjInvol hL) := by
  intro k₁ k₂ h
  have h' := congr_arg (conjInvol hL) h
  rwa [conjInvol_involutive hL, conjInvol_involutive hL] at h'

theorem conjInvol_surjective {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) : Function.Surjective (conjInvol hL) :=
  fun k ↦ ⟨conjInvol hL k, conjInvol_involutive hL k⟩

/-- If `c : Fin p → ℂ` satisfies `c (conjInvol hL k) = conj(c k)` for all `k`, then its
inverse transform `L⁻¹ c` has zero imaginary part in every coordinate. -/
theorem isRealVec_phiInvComplex_of_conj_inv {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {c : Fin p → ℂ}
    (hc : ∀ k : Fin p, c (conjInvol hL k) = star (c k)) :
    IsRealVec (phiInvComplex L c) := by
  have hdec := decomp_complex_vec hL.1.1 c
  set a := reVec (phiInvComplex L c)
  set b := reVec (phiInvComplex L (-Complex.I • c))
  have hb_zero_at : ∀ k : Fin p, phiMap L b k = 0 := by
    intro k
    have h1 := congr_fun hdec (conjInvol hL k)
    have h0 := congr_fun hdec k
    rw [hc k, h0] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul,
      Complex.star_def, Complex.conj_I, phiMap_conjInvol hL] at h1
    have hmul : Complex.I * (starRingEnd ℂ) (phiMap L b k) = 0 := by
      linear_combination -(1 / 2 : ℂ) * h1
    have hstar0 : (starRingEnd ℂ) (phiMap L b k) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
    simpa using congr_arg (starRingEnd ℂ) hstar0
  have hb_phi_zero : phiMap L b = 0 := funext hb_zero_at
  have hb_zero : b = 0 := phiMap_inj hL.1.1 (hb_phi_zero.trans (phiMap_zero L).symm)
  intro j
  have hbj := congr_fun hb_zero j
  simp only [b, reVec_apply, phiInvComplex_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hbj
  have hsum_im : (∑ i : Fin p, L⁻¹ j i * (-Complex.I * c i)).re =
      (∑ i : Fin p, L⁻¹ j i * c i).im := by
    simp only [Complex.re_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [phiInvComplex_apply, ← hsum_im]
  exact hbj

/-- If `c : Fin p → ℂ` is `conjInvol hL`-conjugate-symmetric, then `φ_L(φ_L⁻¹(c)) = c`. -/
theorem phiMap_phiInvMap_of_conj_inv {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {c : Fin p → ℂ}
    (hc : ∀ k : Fin p, c (conjInvol hL k) = star (c k)) :
    phiMap L (phiInvMap L c) = c :=
  phiMap_phiInvMap_of_isRealVec hL.1.1 (isRealVec_phiInvComplex_of_conj_inv hL hc)

end Papers.arxiv_2105_00793
