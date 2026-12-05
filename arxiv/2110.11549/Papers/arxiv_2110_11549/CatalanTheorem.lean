module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.Catalan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Ehrhart Formula for $(a,b)$-Catalan Matroids (Theorem 1.7)

Completion of the signed-appearance proof (`Proposition \ref{pp56}` and the zero-last
`Proposition`), proof of `Theorem \ref{coro3}` (`\eqref{freef}` and `\eqref{pathm}`) in both
pointwise and polynomial forms, `Example \ref{exm}`, explicit evaluations for `n = 2, 3, 4, 9`
(including a counterexample to the missing square at `n = 4`), and the two Catalan positivity
conjectures for Neil J. Y. Fan and Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*
(`arXiv:2110.11549`).

## Main declarations

- **Remaining path cases (`main.tex:1425-1508`)**: `prop_nonneg_last_zero`, `prop_pp56`.
- **Theorem 1.7 (`Theorem \ref{coro3}`)**: `sum_freePathSet_catalanPathWeight` (`\eqref{guod}`),
  `catalan_ehrhartCount_rec` (`\eqref{freef}`), `catalanEhrhartPoly_rec`,
  `catalanEhrhartPoly_rec_of_transversal`.
- **Examples & Erratum 5 (`main.tex:272-298, 1113-1122`)**: `GammaSet_six`, `example_exm`,
  `GammaSet_two`, `GammaSet_three`, `GammaSet_four`, `catalanEhrhartPoly_two`,
  `catalanEhrhartPoly_three`, `catalanEhrhartPoly_four`, `catalan_four_erratum_counterexample`,
  `GammaSet_nine`, `catalanEhrhartPoly_nine`, `catalanBarCompEhrhartPoly_four_three_two`.
- **Catalan conjectures (`main.tex:301-310`)**: `CatalanDiffPosConjecture`,
  `CatalanBarPosConjecture`, `isEhrhartPositive_catalanSchubert_of_barPos`.

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:258-310`): `Theorem \ref{coro3}`, `n = 2, 3, 4, 9`, and open conjectures.
- Section 5 (`main.tex:986-995, 1076-1080, 1113-1122, 1425-1508`): `\eqref{pathm}`, `\eqref{guod}`,
  `Example \ref{exm}`, `Proposition \ref{pp56}`, and the zero-last `Proposition`.

## Formalization Notes

- At `main.tex:278`, the term for `n = 4` is printed as `+\frac{1}{2} i(\overline{\mathbf{C}}_2, t)`
  without the exponent `^2` or superscript `^{a,b}`. The exact coefficient from `\eqref{freef}` is
  `+\frac{1}{2} i(\overline{\mathbf{C}}_2^{a,b}, t)^2` (`catalanEhrhartPoly_four`); at
  `(a, b, t) = (1, 1, 2)`, `(catalanSchubert 4 1 1).ehrhartCount 2 = 509` whereas the printed
  un-squared formula evaluates to `499` (`catalan_four_erratum_counterexample`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Zero-Last and Negative-Path Cases (`Proposition \ref{pp56}`, `main.tex:1425-1508`) -/

section RemainingPathCases

private lemma card_filter_cyclicShiftR_eq_of_forall_lt_ne {n T m₀ : ℕ}
    {c d dT : Fin n → ℤ} (hT : cyclicShiftR T d = dT)
    (hne : ∀ k < m₀, cyclicShiftR k d ≠ c) (hneT : ∀ k < m₀, cyclicShiftR k dT ≠ c) :
    ((Finset.range T).filter fun j ↦ cyclicShiftR j d = c).card =
      ((Finset.range T).filter fun r ↦ cyclicShiftR r d = cyclicShiftL m₀ c).card := by
  refine Finset.card_bij (fun j _ ↦ j - m₀) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_)
    fun r hr ↦ ?_
  · obtain ⟨hjT, hjEq⟩ := Finset.mem_filter.mp hj
    have hjm : m₀ ≤ j := by_contra fun hlt ↦ hne j (by omega) hjEq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hjT; omega),
      by rw [← cyclicShiftL_cyclicShiftR_of_le hjm, hjEq]⟩
  · have : m₀ ≤ j₁ := by_contra fun hlt ↦ hne j₁ (by omega) (Finset.mem_filter.mp hj₁).2
    have : m₀ ≤ j₂ := by_contra fun hlt ↦ hne j₂ (by omega) (Finset.mem_filter.mp hj₂).2
    omega
  · obtain ⟨hrT, hrEq⟩ := Finset.mem_filter.mp hr; have := Finset.mem_range.mp hrT
    have hj_eq : cyclicShiftR (r + m₀) d = c := by
      rw [Nat.add_comm, cyclicShiftR_add, hrEq, cyclicShiftR_cyclicShiftL]
    have hrm_lt : r + m₀ < T := by_contra fun hgeT ↦ hneT (r + m₀ - T) (by omega) <| by
      rw [← hT, ← cyclicShiftR_add, show r + m₀ - T + T = r + m₀ by omega, hj_eq]
    exact ⟨r + m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm_lt, hj_eq⟩, by omega⟩

private lemma catalanBarCompPathSet_shift_period {n a b t : ℕ} (hn : 1 ≤ n) {σ : List ℕ}
    (hσ : IsComp n σ) {c'' : Fin σ.sum → ℤ} (hc'' : c'' ∈ catalanBarCompPathSet a b t σ) :
    let hsum := (isComp_iff.mp hσ).2
    let d : Fin n → ℤ := c'' ∘ Fin.cast hsum.symm
    d ∈ catalanBarPathSet n a b t ∧
      cyclicShiftR (compPeriodSum σ) d ∈ catalanBarPathSet n a b t := by
  intro hsum d
  have hσ1 := (isComp_iff.mp hσ).1
  have hcast : ∀ {p q : ℕ} (e : p = q) {f : Fin p → ℤ},
      f ∈ catalanBarPathSet p a b t ↔ (f ∘ Fin.cast e.symm) ∈ catalanBarPathSet q a b t :=
    fun e f ↦ by subst e; exact Iff.rfl
  refine ⟨(hcast hsum).mp
    (catalanBarCompPathSet_subset_catalanBarPathSet a b t (by omega) hσ1 hc''), ?_⟩
  have hp_le := compLeastPeriod_le_length σ
  have hc''_eq : (d ∘ Fin.cast hsum) ∈ catalanBarCompPathSet a b t σ := by
    convert hc'' using 1; ext i; rfl
  have hrot := (cyclicShiftR_mem_catalanBarCompPathSet_rotate σ hsum hp_le d).mp hc''_eq
  rw [← compPeriodSum_def] at hrot
  have hrot_pos : 1 ≤ (σ.rotate (compLeastPeriod σ)).sum := by
    rw [(List.rotate_perm σ _).sum_eq]; omega
  have hrot_1 : ∀ x ∈ σ.rotate (compLeastPeriod σ), 1 ≤ x :=
    fun x hx ↦ hσ1 x ((List.rotate_perm σ _).mem_iff.mp hx)
  have hmem_rot :
      (cyclicShiftR (compPeriodSum σ) d ∘ Fin.cast ((List.rotate_perm σ _).sum_eq.trans hsum)) ∈
        catalanBarCompPathSet a b t (σ.rotate (compLeastPeriod σ)) := by
    convert hrot using 1
  have hb := catalanBarCompPathSet_subset_catalanBarPathSet a b t hrot_pos hrot_1 hmem_rot
  exact (hcast ((List.rotate_perm σ _).sum_eq.trans hsum)).mp hb

private lemma signedAppearanceCount_eq_of_cyclicShiftL {n a b t m₀ : ℕ} (hn : 1 ≤ n)
    {c : Fin n → ℤ}
    (hstep : ∀ {σ : List ℕ} (hσ : IsComp n σ) (c'' : Fin σ.sum → ℤ),
      c'' ∈ catalanBarCompPathSet a b t σ →
      ((Finset.range (compPeriodSum σ)).filter fun r ↦
        cyclicShiftR r (c'' ∘ Fin.cast (isComp_iff.mp hσ).2.symm) = c).card =
      ((Finset.range (compPeriodSum σ)).filter fun r ↦
        cyclicShiftR r (c'' ∘ Fin.cast (isComp_iff.mp hσ).2.symm) = cyclicShiftL m₀ c).card) :
    signedAppearanceCount n a b t c = signedAppearanceCount n a b t (cyclicShiftL m₀ c) := by
  have hn_comp : IsComp n [n] := isComp_iff.mpr
    ⟨fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by simp⟩
  have hcomp_eq : ∀ {σ : List ℕ} (hσ : IsComp n σ),
      compAppearanceCount a b t c σ = compAppearanceCount a b t (cyclicShiftL m₀ c) σ := by
    intro σ hσ
    rw [compAppearanceCount_eq a b t c (isComp_iff.mp hσ).2,
      compAppearanceCount_eq a b t (cyclicShiftL m₀ c) (isComp_iff.mp hσ).2]
    exact Finset.sum_congr rfl fun c'' hc'' ↦ hstep hσ c'' hc''
  rw [signedAppearanceCount_def, signedAppearanceCount_def, hcomp_eq hn_comp]
  congr 1; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [hcomp_eq (mem_GammaSet_iff.mp hσ).1.isComp]

/-- Final `Proposition` (`main.tex:1498-1508`): every nonzero `c ∈ freePathSet n a b t` with
`IsNonnegPath c` and `c ⟨n - 1, _⟩ = 0` has signed appearance count `1` in `\eqref{jihe}`. -/
theorem prop_nonneg_last_zero {n a b t : ℕ} (hn : 2 ≤ n) {c : Fin n → ℤ}
    (hc : c ∈ freePathSet n a b t) (hc0 : c ≠ 0) (hnn : IsNonnegPath c)
    (hlast : c ⟨n - 1, by omega⟩ = 0) :
    signedAppearanceCount n a b t c = 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hS : S.Nonempty := by
    by_contra hemp; apply hc0; ext i
    exact not_not.mp fun hni ↦ Finset.notMem_empty i (Finset.not_nonempty_iff_eq_empty.mp hemp ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩)
  let qFin := S.max' hS
  have hq_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hq_ne : c qFin ≠ 0 := hq_mem.2
  have hzero_gt : ∀ j : Fin n, qFin < j → c j = 0 := fun j hj ↦ by
    by_contra hnj
    exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩))
  let q : ℕ := qFin.1
  have hq_lt : q < n - 1 := by
    by_contra hge
    have hq_eq : qFin = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [q] at *; have := qFin.isLt; omega)
    exact hq_ne (hq_eq ▸ hlast)
  let m₀ : ℕ := n - 1 - q
  have hm₀1 : 1 ≤ m₀ := by dsimp [m₀]; omega
  have hshift_eq : cyclicShiftL m₀ c = cyclicShiftR (q + 1) c := by
    rw [show m₀ = n - (q + 1) by dsimp [m₀]; omega, cyclicShiftL_sub (by dsimp [q]; omega)]
  have hsum_c : ∑ i : Fin n, c i = 0 := (mem_freePathSet_iff.mp hc).1
  have hpre_q1 : pathPrefix c (q + 1) = 0 := by
    have htail : ∀ k, q + 1 ≤ k → k ≤ n → pathPrefix c k = pathPrefix c (q + 1) := by
      intro k hqk hkn; induction k, hqk using Nat.le_induction with
      | base => rfl
      | succ k hqk ih =>
          rw [pathPrefix_succ_of_lt c hkn, hzero_gt ⟨k, hkn⟩ (Fin.lt_def.mpr (by
            change (qFin : ℕ) < k; dsimp only [q] at *; omega)), add_zero, ih (by omega)]
    have hn_eq := htail n (by dsimp [q]; omega) le_rfl
    rw [pathPrefix_length, hsum_c] at hn_eq; exact hn_eq.symm
  have hc'_nn : IsNonnegPath (cyclicShiftL m₀ c) := by
    rw [hshift_eq, isNonnegPath_cyclicShiftR_iff (by omega) hsum_c (by omega)]
    intro j hj; rw [hpre_q1]; exact isNonnegPath_iff_pathPrefix.mp hnn j hj.le
  have hc'_last : (cyclicShiftL m₀ c) ⟨n - 1, by omega⟩ ≠ 0 := by
    rw [hshift_eq, cyclicShiftR_apply_of_pos (by omega)]
    convert hq_ne using 2; ext; dsimp [q]
    rw [show n - 1 + (qFin.1 + 1) = n + qFin.1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt qFin.isLt]
  have hc'_bar : cyclicShiftL m₀ c ∈ catalanBarPathSet n a b t := by
    rw [mem_catalanBarPathSet_iff_of_pos (by omega), ← freePathSet_filter_isNonnegPath,
      Finset.mem_filter]
    exact ⟨⟨mem_freePathSet_cyclicShiftL.mpr hc, hc'_nn⟩, hc'_last⟩
  have hne_bar : ∀ d ∈ catalanBarPathSet n a b t, ∀ k < m₀, cyclicShiftR k d ≠ c := by
    intro d hd k hkm hkd
    have hd_last : d ⟨n - 1, by omega⟩ ≠ 0 :=
      (mem_catalanBarPathSet_iff_of_pos (by omega)).mp hd |>.2
    have hd_eq : ∀ i : Fin n, d i = cyclicShiftL k c i := congrFun (by
      rw [← hkd, cyclicShiftL_cyclicShiftR])
    have hidx : d ⟨n - 1, by omega⟩ = 0 := by
      rw [hd_eq]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [cyclicShiftL_zero, hlast]
      · have hkn : k < n := by dsimp only [m₀] at hkm; omega
        rw [cyclicShiftL_def, Nat.mod_eq_of_lt hkn, cyclicShiftR_apply_of_pos (by omega)]
        refine hzero_gt _ (Fin.mk_lt_mk.mpr ?_)
        change qFin.1 < (n - 1 + (n - k)) % n
        rw [show n - 1 + (n - k) = n + (n - 1 - k) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        dsimp only [m₀, q] at hkm; omega
    exact hd_last hidx
  rw [signedAppearanceCount_eq_of_cyclicShiftL (by omega) (m₀ := m₀) (fun hσ c'' hc'' ↦ by
    obtain ⟨hd, hdT⟩ := catalanBarCompPathSet_shift_period (by omega) hσ hc''
    exact card_filter_cyclicShiftR_eq_of_forall_lt_ne rfl (hne_bar _ hd) (hne_bar _ hdT))]
  exact prop_53 (by omega) hc'_bar

/-- **Proposition 5.6** (`Proposition \ref{pp56}`, `main.tex:1425-1491`): every negative free path
(`¬ IsNonnegPath c`) has signed appearance count `1` in `\eqref{jihe}` (including when
`c' = L^{n - k}(c)` happens to satisfy `c'_{n-1} = 0`, handled via `prop_nonneg_last_zero`). -/
theorem prop_pp56 {n a b t : ℕ} (hn : 1 ≤ n) {c : Fin n → ℤ} (hc : c ∈ freePathSet n a b t)
    (hneg : ¬ IsNonnegPath c) :
    signedAppearanceCount n a b t c = 1 := by
  have hsum : ∑ i : Fin n, c i = 0 := (mem_freePathSet_iff.mp hc).1
  obtain ⟨k, hk1, hkn, _, _, hnn', h0pos, hleast⟩ :=
    exists_least_cyclicShiftL_isNonnegPath hn hsum hneg
  let m₀ : ℕ := n - k
  have hm₀1 : 1 ≤ m₀ := by dsimp [m₀]; omega
  let c' : Fin n → ℤ := cyclicShiftL m₀ c
  have hc'_free : c' ∈ freePathSet n a b t := mem_freePathSet_cyclicShiftL.mpr hc
  have hc'_ne0 : c' ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩; simp only [Pi.zero_apply] at h0
    dsimp only [c', m₀] at h0; omega
  rw [signedAppearanceCount_eq_of_cyclicShiftL hn (m₀ := m₀) (fun hσ c'' hc'' ↦ by
    obtain ⟨hd, hdT⟩ := catalanBarCompPathSet_shift_period hn hσ hc''
    exact card_filter_cyclicShiftR_eq_of_least_shiftL hm₀1 hneg hleast
      (mem_catalanPathSet_iff.mp (mem_catalanBarPathSet_iff.mp hd).1).2.1
      (mem_catalanPathSet_iff.mp (mem_catalanBarPathSet_iff.mp hdT).1).2.1)]
  by_cases hlast : c' ⟨n - 1, by omega⟩ = 0
  · exact prop_nonneg_last_zero (by omega) hc'_free hc'_ne0 hnn' hlast
  · exact prop_53 hn ((mem_catalanBarPathSet_iff_of_pos hn).mpr
      ⟨(freePathSet_filter_isNonnegPath n a b t).symm ▸ Finset.mem_filter.mpr ⟨hc'_free, hnn'⟩,
        hlast⟩)

end RemainingPathCases

/-! ### 2. Weight Equation `\eqref{guod}` and Theorem 1.7 (`Theorem \ref{coro3}`) -/

section TheoremCoro3

private lemma zero_mem_freePathSet (n a b t : ℕ) : (0 : Fin n → ℤ) ∈ freePathSet n a b t :=
  mem_freePathSet_iff.mpr ⟨by simp, fun _ ↦ by
    simp only [Pi.zero_apply]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
      (Nat.cast_nonneg _), mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩⟩

private lemma catalanPathWeight_zero (n a b t : ℕ) :
    catalanPathWeight a b t (0 : Fin n → ℤ) = (fCount a b 0 t) ^ n := by
  simp [catalanPathWeight_def]

private lemma sum_freePathSet_compAppearanceCount {n a b t : ℕ} (hn : 1 ≤ n) {σ : List ℕ}
    (hσ : IsComp n σ) :
    ∑ c ∈ (freePathSet n a b t).erase 0,
        (compAppearanceCount a b t c σ : ℤ) * (catalanPathWeight a b t c : ℤ) =
      (compPeriodSum σ : ℤ) *
        ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℤ) := by
  have hsum := (isComp_iff.mp hσ).2
  have hzero : compAppearanceCount a b t (0 : Fin n → ℤ) σ = 0 := by
    rw [compAppearanceCount_eq a b t 0 hsum, Finset.sum_eq_zero]
    intro c'' hc''
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    have hdr := (catalanBarCompPathSet_shift_period hn hσ hc'').1
    have hlast := (mem_catalanBarPathSet_iff_of_pos hn).mp hdr |>.2
    have h0 : cyclicShiftR r (c'' ∘ Fin.cast hsum.symm) ⟨(n - 1 + (n - r % n)) % n, by
        exact Nat.mod_lt _ hn⟩ = 0 := by
      have := congrFun hr ⟨(n - 1 + (n - r % n)) % n, Nat.mod_lt _ hn⟩; simpa using this
    rw [cyclicShiftR_apply_of_pos hn] at h0
    have hr_div : n - r % n + r = (r / n + 1) * n := by
      have hda := Nat.div_add_mod r n; have hrm := Nat.mod_lt r hn
      rw [Nat.add_mul, one_mul, Nat.mul_comm (r / n) n]; omega
    have hidx : ((n - 1 + (n - r % n)) % n + r) % n = n - 1 := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hr_div, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    exact hlast (by convert h0 using 2; exact Fin.ext hidx.symm)
  have hadd0 := Finset.add_sum_erase (freePathSet n a b t)
    (fun c ↦ (compAppearanceCount a b t c σ : ℤ) * (catalanPathWeight a b t c : ℤ))
    (zero_mem_freePathSet n a b t)
  rw [hzero, Nat.cast_zero, zero_mul, zero_add] at hadd0
  rw [hadd0]
  have heq_double :
      ∑ c ∈ freePathSet n a b t,
          (compAppearanceCount a b t c σ : ℤ) * (catalanPathWeight a b t c : ℤ) =
        ∑ c'' ∈ catalanBarCompPathSet a b t σ,
          ∑ r ∈ Finset.range (compPeriodSum σ),
            ∑ c ∈ freePathSet n a b t,
              if cyclicShiftR r (c'' ∘ Fin.cast hsum.symm) = c then
                (catalanPathWeight a b t c : ℤ)
              else 0 := by
    simp only [compAppearanceCount_eq a b t _ hsum, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c'' _ ↦ ?_
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul, ite_mul, one_mul, zero_mul]
    exact Finset.sum_comm
  rw [heq_double]
  have hinner : ∀ c'' ∈ catalanBarCompPathSet a b t σ, ∀ r ∈ Finset.range (compPeriodSum σ),
      (∑ c ∈ freePathSet n a b t,
        if cyclicShiftR r (c'' ∘ Fin.cast hsum.symm) = c then
          (catalanPathWeight a b t c : ℤ)
        else 0) = (catalanPathWeight a b t c'' : ℤ) := by
    intro c'' hc'' r _
    have hd := (catalanBarCompPathSet_shift_period hn hσ hc'').1
    have hd_free : cyclicShiftR r (c'' ∘ Fin.cast hsum.symm) ∈ freePathSet n a b t :=
      mem_freePathSet_cyclicShiftR.mpr (catalanPathSet_subset_freePathSet n a b t
        (mem_catalanBarPathSet_iff.mp hd).1)
    rw [Finset.sum_ite_eq]; simp only [hd_free, ↓reduceIte, catalanPathWeight_cyclicShiftR]
    congr 1; rw [catalanPathWeight_def, catalanPathWeight_def,
      ← (finCongr hsum.symm).prod_comp]
    rfl
  trans ∑ c'' ∈ catalanBarCompPathSet a b t σ,
      ∑ _r ∈ Finset.range (compPeriodSum σ), (catalanPathWeight a b t c'' : ℤ)
  · exact Finset.sum_congr rfl fun c'' hc'' ↦ Finset.sum_congr rfl fun r hr ↦ hinner c'' hc'' r hr
  · have hsum_c : (∑ c'' ∈ catalanBarCompPathSet a b t σ,
        ∑ _r ∈ Finset.range (compPeriodSum σ), (catalanPathWeight a b t c'' : ℤ)) =
        (compPeriodSum σ : ℤ) *
          ((∑ c'' ∈ catalanBarCompPathSet a b t σ, catalanPathWeight a b t c'' : ℕ) : ℤ) := by
      simp [Finset.sum_const, Finset.card_range, Finset.mul_sum, Nat.cast_sum, mul_comm]
    rw [hsum_c, sum_catalanBarCompPathSet_weight]
    congr 2; simp_rw [catalanBarEhrhartCount_def]

/-- Weighted path identity `\eqref{guod}` (`main.tex:1078-1080`) for `n ≥ 2`. -/
theorem sum_freePathSet_catalanPathWeight {n : ℕ} (hn : 2 ≤ n) (a b t : ℕ) :
    (∑ c ∈ freePathSet n a b t, (catalanPathWeight a b t c : ℤ)) =
      (n : ℤ) * (catalanBarEhrhartCount n a b t : ℤ) + (fCount a b 0 t : ℤ) ^ n +
        ∑ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) *
          ((n * compOrbitCard σ / σ.length : ℕ) : ℤ) *
          ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℤ) := by
  have hall : ∀ c ∈ (freePathSet n a b t).erase 0, signedAppearanceCount n a b t c = 1 := by
    intro c hc
    obtain ⟨hc_ne, hc_free⟩ := Finset.mem_erase.mp hc
    by_cases hnn : IsNonnegPath c
    · by_cases hlast : c ⟨n - 1, by omega⟩ = 0
      · exact prop_nonneg_last_zero hn hc_free hc_ne hnn hlast
      · exact prop_53 (by omega) ((mem_catalanBarPathSet_iff_of_pos (by omega)).mpr
          ⟨(freePathSet_filter_isNonnegPath n a b t).symm ▸ Finset.mem_filter.mpr ⟨hc_free, hnn⟩,
            hlast⟩)
    · exact prop_pp56 (by omega) hc_free hnn
  have h1 : (∑ c ∈ (freePathSet n a b t).erase 0, (catalanPathWeight a b t c : ℤ)) =
      ∑ c ∈ (freePathSet n a b t).erase 0,
        signedAppearanceCount n a b t c * (catalanPathWeight a b t c : ℤ) := by
    refine Finset.sum_congr rfl fun c hc ↦ by rw [hall c hc, one_mul]
  have hsum_split : (∑ c ∈ freePathSet n a b t, (catalanPathWeight a b t c : ℤ)) =
      (fCount a b 0 t : ℤ) ^ n +
        ∑ c ∈ (freePathSet n a b t).erase 0, (catalanPathWeight a b t c : ℤ) := by
    have h0 := Finset.add_sum_erase (freePathSet n a b t)
      (fun c ↦ (catalanPathWeight a b t c : ℤ)) (zero_mem_freePathSet n a b t)
    rw [catalanPathWeight_zero, Nat.cast_pow] at h0; exact h0.symm
  have hn_comp : IsComp n [n] := isComp_iff.mpr
    ⟨fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by simp⟩
  have hT_n : compPeriodSum [n] = n := by
    rw [compPeriodSum_def]
    have hpos := compLeastPeriod_pos (List.cons_ne_nil n [])
    have hle := compLeastPeriod_le_length [n]
    rw [show compLeastPeriod [n] = 1 by simp only [List.length_singleton] at hle; omega]
    simp
  have hrhs_n := sum_freePathSet_compAppearanceCount (a := a) (b := b) (t := t) (by omega) hn_comp
  rw [hT_n, List.map_singleton, List.prod_singleton] at hrhs_n
  have hrhs_gamma : ∀ σ ∈ GammaSet n,
      (∑ c ∈ (freePathSet n a b t).erase 0,
        ((-1 : ℤ) ^ (σ.length - 1) * (compAppearanceCount a b t c σ : ℤ)) *
          (catalanPathWeight a b t c : ℤ)) =
      (-1 : ℤ) ^ (σ.length - 1) * ((n * compOrbitCard σ / σ.length : ℕ) : ℤ) *
        ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℤ) := by
    intro σ hσ
    have hσG := (mem_GammaSet_iff.mp hσ).1
    have hσ_ne := hσG.ne_nil
    have hσ_sum : σ.sum = n := (isGammaComp_iff.mp hσG).2.2
    have hT := compPeriodSum_eq_div hσ_ne
    rw [hσ_sum] at hT
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_freePathSet_compAppearanceCount (by omega) hσG.isComp, hT, ← mul_assoc]
  rw [hsum_split, h1]
  simp_rw [signedAppearanceCount_def, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [hrhs_n, Finset.sum_comm, Finset.sum_congr rfl hrhs_gamma]
  ring

private lemma cast_map_prod (σ : List ℕ) (f : ℕ → ℕ) :
    ((σ.map f).prod : ℝ) = (σ.map fun m ↦ (f m : ℝ)).prod := by
  induction σ with
  | nil => simp
  | cons m σ ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Nat.cast_mul, ih]

/-- **Theorem 1.7** (`Theorem \ref{coro3}`, `\eqref{pathm}` and `\eqref{freef}`, pointwise for all
`t : ℕ` when `n ≥ 2`). -/
theorem catalan_ehrhartCount_rec {n : ℕ} (hn : 2 ≤ n) (a b t : ℕ) :
    (fCount (n * a) (n * b) 0 t : ℤ) =
        (n : ℤ) * (catalanBarEhrhartCount n a b t : ℤ) + (fCount a b 0 t : ℤ) ^ n +
          ∑ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) *
            ((n * compOrbitCard σ / σ.length : ℕ) : ℤ) *
            ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℤ) ∧
      ((catalanSchubert n a b).ehrhartCount t : ℝ) =
        (1 / (n : ℝ)) * (fCount (n * a) (n * b) 0 t : ℝ) -
          (1 / (n : ℝ)) * (fCount a b 0 t : ℝ) ^ n +
          (fCount a b 0 t : ℝ) * ((catalanSchubert (n - 1) a b).ehrhartCount t : ℝ) +
          ∑ σ ∈ GammaSet n, (-1 : ℝ) ^ σ.length *
            ((compOrbitCard σ : ℝ) / (σ.length : ℝ)) *
            ((σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod) := by
  have hpathm : (fCount (n * a) (n * b) 0 t : ℤ) =
      (n : ℤ) * (catalanBarEhrhartCount n a b t : ℤ) + (fCount a b 0 t : ℤ) ^ n +
        ∑ σ ∈ GammaSet n, (-1 : ℤ) ^ (σ.length - 1) *
          ((n * compOrbitCard σ / σ.length : ℕ) : ℤ) *
          ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℤ) := by
    rw [fCount_mul_eq_sum_freePathSet, Nat.cast_sum]
    exact sum_freePathSet_catalanPathWeight hn a b t
  refine ⟨hpathm, ?_⟩
  have hR : (fCount (n * a) (n * b) 0 t : ℝ) =
      (n : ℝ) * (catalanBarEhrhartCount n a b t : ℝ) + (fCount a b 0 t : ℝ) ^ n +
        ∑ σ ∈ GammaSet n, (-1 : ℝ) ^ (σ.length - 1) *
          ((n * compOrbitCard σ / σ.length : ℕ) : ℝ) *
          ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) hpathm
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_sum] using hc
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_cast :
      (∑ σ ∈ GammaSet n, (-1 : ℝ) ^ (σ.length - 1) *
          ((n * compOrbitCard σ / σ.length : ℕ) : ℝ) *
          ((σ.map fun m ↦ catalanBarEhrhartCount m a b t).prod : ℝ)) =
        (n : ℝ) * ∑ σ ∈ GammaSet n, (-1 : ℝ) ^ (σ.length - 1) *
          ((compOrbitCard σ : ℝ) / (σ.length : ℝ)) *
          (σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσG := (mem_GammaSet_iff.mp hσ).1
    have hσ_len_pos : (σ.length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (isGammaComp_iff.mp hσG).1; omega)
    have hdiv : compPeriodSum σ = n * compOrbitCard σ / σ.length := by
      rw [← (isGammaComp_iff.mp hσG).2.2]; exact compPeriodSum_eq_div hσG.ne_nil
    have hmul : (compPeriodSum σ : ℝ) * (σ.length : ℝ) = (n : ℝ) * (compOrbitCard σ : ℝ) := by
      exact_mod_cast ((isGammaComp_iff.mp hσG).2.2 ▸ compPeriodSum_mul_length σ)
    have hT : ((n * compOrbitCard σ / σ.length : ℕ) : ℝ) =
        (n : ℝ) * (compOrbitCard σ : ℝ) / (σ.length : ℝ) := by
      rw [← hdiv]; field_simp [hσ_len_pos]; exact hmul
    rw [hT, cast_map_prod]; ring
  rw [hsum_cast] at hR
  have hbar := congrArg (Nat.cast (R := ℝ))
    (ehrhartCount_catalanSchubert_eq_add (by omega : 1 ≤ n) a b t)
  push_cast at hbar
  have hneg_sum :
      -(∑ σ ∈ GammaSet n, (-1 : ℝ) ^ (σ.length - 1) *
          ((compOrbitCard σ : ℝ) / (σ.length : ℝ)) *
          (σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod) =
        ∑ σ ∈ GammaSet n, (-1 : ℝ) ^ σ.length *
          ((compOrbitCard σ : ℝ) / (σ.length : ℝ)) *
          (σ.map fun m ↦ (catalanBarEhrhartCount m a b t : ℝ)).prod := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hlen1 : 1 ≤ σ.length := by have := (isGammaComp_iff.mp (mem_GammaSet_iff.mp hσ).1).1; omega
    have hpow : (-1 : ℝ) ^ σ.length = -((-1 : ℝ) ^ (σ.length - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlen1, pow_succ]
      ring
    rw [hpow]; ring
  have hmul := congrArg ((1 / (n : ℝ)) * ·) hR
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hn0, one_mul, one_mul] at hmul
  linarith

/-- Polynomial form of **Theorem 1.7** (`Theorem \ref{coro3}`, `main.tex:258-270`) for
`n ≥ 2` and `1 ≤ a + b`. -/
theorem catalanEhrhartPoly_rec {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (_hab : 1 ≤ a + b) :
    catalanEhrhartPoly n a b =
      C (1 / (n : ℝ)) * fPoly (n * a) (n * b) 0 - C (1 / (n : ℝ)) * fPoly a b 0 ^ n +
        fPoly a b 0 * catalanEhrhartPoly (n - 1) a b +
        ∑ σ ∈ GammaSet n, C ((-1 : ℝ) ^ σ.length * ((compOrbitCard σ : ℝ) / (σ.length : ℝ))) *
          catalanBarCompEhrhartPoly σ a b := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, ← Polynomial.coe_evalRingHom, map_add, map_sub, map_mul, map_pow,
    map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  rw [catalanEhrhartPoly_eval, catalanEhrhartPoly_eval,
    fPoly_eval_eq_fCount a b (c := 0) (by omega) (by omega),
    fPoly_eval_eq_fCount (n * a) (n * b) (c := 0) (by nlinarith) (by omega)]
  have hrec := (catalan_ehrhartCount_rec hn a b t).2
  convert hrec using 2
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [catalanBarCompEhrhartPoly_eval_eq_prod]

/-- Generalized polynomial form of `Theorem \ref{coro3}` over any transversal `T` of the cyclic
equivalence classes of `IsGammaComp n`. -/
theorem catalanEhrhartPoly_rec_of_transversal {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (hab : 1 ≤ a + b)
    (T : Finset (List ℕ))
    (hT_mem : ∀ τ ∈ T, IsGammaComp n τ)
    (hT_uniq : ∀ σ, IsGammaComp n σ → ∃! τ, τ ∈ T ∧ CompCyclicEquiv σ τ) :
    catalanEhrhartPoly n a b =
      C (1 / (n : ℝ)) * fPoly (n * a) (n * b) 0 - C (1 / (n : ℝ)) * fPoly a b 0 ^ n +
        fPoly a b 0 * catalanEhrhartPoly (n - 1) a b +
        ∑ τ ∈ T, C ((-1 : ℝ) ^ τ.length * ((compOrbitCard τ : ℝ) / (τ.length : ℝ))) *
          catalanBarCompEhrhartPoly τ a b := by
  rw [catalanEhrhartPoly_rec hn hab]; congr 1
  refine Finset.sum_bij (fun σ hσ ↦ Classical.choose (hT_uniq σ (mem_GammaSet_iff.mp hσ).1).exists)
    (fun σ hσ ↦ (Classical.choose_spec (hT_uniq σ (mem_GammaSet_iff.mp hσ).1).exists).1)
    (fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ by
      have heq1 := (Classical.choose_spec (hT_uniq σ₁ (mem_GammaSet_iff.mp hσ₁).1).exists).2
      have heq2 := (Classical.choose_spec (hT_uniq σ₂ (mem_GammaSet_iff.mp hσ₂).1).exists).2
      exact eq_of_mem_GammaSet_of_compCyclicEquiv hσ₁ hσ₂ (heq1.trans (hEq ▸ heq2.symm)))
    (fun τ hτ ↦ by
      obtain ⟨σ, ⟨hσG, hτσ⟩, _⟩ := existsUnique_mem_GammaSet_of_isGammaComp (hT_mem τ hτ)
      have heq := Classical.choose_spec (hT_uniq σ (mem_GammaSet_iff.mp hσG).1).exists
      refine ⟨σ, hσG, (hT_uniq σ (mem_GammaSet_iff.mp hσG).1).unique heq ⟨hτ, hτσ.symm⟩⟩)
    (fun σ hσ ↦ by
      have heq := (Classical.choose_spec (hT_uniq σ (mem_GammaSet_iff.mp hσ).1).exists).2
      have hlen : σ.length =
          (Classical.choose (hT_uniq σ (mem_GammaSet_iff.mp hσ).1).exists).length := heq.length_eq
      have hcard : compOrbitCard σ =
          compOrbitCard (Classical.choose (hT_uniq σ (mem_GammaSet_iff.mp hσ).1).exists) := by
        rw [compOrbitCard_def, compOrbitCard_def]
        exact congrArg Finset.card (compOrbit_eq_of_compCyclicEquiv heq)
      rw [hlen, hcard, catalanBarCompEhrhartPoly_eq_of_compCyclicEquiv heq])

end TheoremCoro3

/-! ### 3. Examples, Erratum 5, and Catalan Positivity Conjectures -/

section ExamplesAndConjectures

private lemma isGammaComp_length_le {n : ℕ} {σ : List ℕ} (h : IsGammaComp n σ) :
    2 * σ.length ≤ n := by
  obtain ⟨_, hall2, hsum⟩ := isGammaComp_iff.mp h
  have hls : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := fun l hl ↦ by
    induction l with | nil => simp | cons a _ ih =>
    have := hl a List.mem_cons_self
    have := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; omega
  exact hsum ▸ hls σ hall2

private lemma GammaSet_empty_of_lt_four {n : ℕ} (hn : n < 4) : GammaSet n = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ ?_
  have hG := (mem_GammaSet_iff.mp hσ).1
  have := (isGammaComp_iff.mp hG).1
  have := isGammaComp_length_le hG
  omega

theorem GammaSet_two : GammaSet 2 = ∅ := GammaSet_empty_of_lt_four (by omega)
theorem GammaSet_three : GammaSet 3 = ∅ := GammaSet_empty_of_lt_four (by omega)

theorem GammaSet_four : GammaSet 4 = {[2, 2]} := by
  ext σ; simp only [mem_GammaSet_iff, isGammaComp_iff, Finset.mem_singleton]
  refine ⟨fun ⟨⟨h2, hall2, hsum⟩, _⟩ ↦ ?_, ?_⟩
  · have hlen := isGammaComp_length_le (isGammaComp_iff.mpr ⟨h2, hall2, hsum⟩)
    rcases σ with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at h2 hlen hsum <;> try omega
    have := hall2 x (by simp); have := hall2 y (by simp)
    simp [show x = 2 by omega, show y = 2 by omega]
  · rintro rfl; refine ⟨⟨by decide, fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide, by decide⟩, fun τ hτ ↦ ?_⟩
    rw [compOrbit_def, Finset.mem_image] at hτ
    obtain ⟨k, hk, rfl⟩ := hτ
    simp only [Finset.mem_range, List.length_cons, List.length_nil] at hk
    interval_cases k <;> decide

theorem GammaSet_six : GammaSet 6 = {[2, 4], [3, 3], [2, 2, 2]} := by
  have hmem : ∀ σ ∈ ({[2, 4], [3, 3], [2, 2, 2]} : Finset (List ℕ)), σ ∈ GammaSet 6 := by
    intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl <;>
      refine mem_GammaSet_iff.mpr ⟨isGammaComp_iff.mpr ⟨by decide, fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide, by decide⟩, fun τ hτ ↦ ?_⟩ <;>
      · rw [compOrbit_def, Finset.mem_image] at hτ; obtain ⟨k, hk, rfl⟩ := hτ
        simp only [Finset.mem_range, List.length_cons, List.length_nil] at hk
        interval_cases k <;> decide
  ext σ; refine ⟨fun hσ ↦ ?_, fun hσ ↦ hmem σ hσ⟩
  have hG := (mem_GammaSet_iff.mp hσ).1
  obtain ⟨h2, hall2, hsum⟩ := isGammaComp_iff.mp hG
  have hlen := isGammaComp_length_le hG
  rcases σ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at h2 hlen hsum <;> try omega
  · have := hall2 x (by simp); have := hall2 y (by simp)
    have hmem_orb : [y, x] ∈ compOrbit [x, y] := by
      rw [compOrbit_def]; exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩
    have hmin := (mem_GammaSet_iff.mp hσ).2 [y, x] hmem_orb
    have hxy : x ≤ y := by
      by_contra hlt
      exact absurd hmin (not_le_of_gt (List.Lex.rel (Nat.lt_of_not_ge hlt) : [y, x] < [x, y]))
    have hx23 : x = 2 ∨ x = 3 := by omega
    rcases hx23 with rfl | rfl <;> [simp [show y = 4 by omega]; simp [show y = 3 by omega]]
  · have := hall2 x (by simp); have := hall2 y (by simp); have := hall2 z (by simp)
    simp [show x = 2 by omega, show y = 2 by omega, show z = 2 by omega]

private lemma pathComp_exm_eq :
    ∀ {c : Fin 6 → ℤ}, c ∈ catalanBarPathSet 6 2 3 1 →
      (c ∘ Fin.cast (by decide : ([2, 2, 2] : List ℕ).sum = 6)) ∈
        catalanBarCompPathSet 2 3 1 [2, 2, 2] →
      pathComp c = [2, 2, 2] := by
  intro c hc hcomp
  have h222_comp : IsComp 6 [2, 2, 2] := isComp_iff.mpr ⟨fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega, by decide⟩
  have hbm := (mem_catalanBarCompPathSet_iff_isBlockMerge hc h222_comp).mp hcomp
  have h2 : ∀ x ∈ pathComp c, 2 ≤ x := fun _ hx ↦ two_le_of_mem_pathComp hc hx
  set π := pathComp c
  obtain ⟨k₁, hk₁1, hk₁le, hk₁sum, hbm₁⟩ := (isBlockMerge_cons_iff π 2 [2, 2]).mp hbm
  have hlen₁ : 1 ≤ π.length := by omega
  rcases π with _ | ⟨a₁, π₁⟩; · simp at hlen₁
  have hk₁_eq : k₁ = 1 := by
    by_contra hne; have hk₂ : 2 ≤ k₁ := by omega
    rcases π₁ with _ | ⟨a₂, π₂⟩; · simp at hk₁le; omega
    have ha₁ := h2 a₁ List.mem_cons_self; have ha₂ := h2 a₂ (by simp)
    have hsub := congrArg List.sum (List.take_append_drop 2 ((a₁ :: a₂ :: π₂).take k₁))
    rw [List.take_take, show min 2 k₁ = 2 by omega, List.sum_append] at hsub
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsub
    omega
  subst hk₁_eq; simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    add_zero, List.drop_succ_cons, List.drop_zero] at hk₁sum hbm₁
  subst hk₁sum
  have h2₁ : ∀ x ∈ π₁, 2 ≤ x := fun x hx ↦ h2 x (List.mem_cons_of_mem 2 hx)
  obtain ⟨k₂, hk₂1, hk₂le, hk₂sum, hbm₂⟩ := (isBlockMerge_cons_iff π₁ 2 [2]).mp hbm₁
  rcases π₁ with _ | ⟨a₂, π₂⟩; · simp at hk₂le; omega
  have hk₂_eq : k₂ = 1 := by
    by_contra hne; have hk₃ : 2 ≤ k₂ := by omega
    rcases π₂ with _ | ⟨a₃, π₃⟩; · simp at hk₂le; omega
    have ha₂ := h2₁ a₂ List.mem_cons_self; have ha₃ := h2₁ a₃ (by simp)
    have hsub := congrArg List.sum (List.take_append_drop 2 ((a₂ :: a₃ :: π₃).take k₂))
    rw [List.take_take, show min 2 k₂ = 2 by omega, List.sum_append] at hsub
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsub
    omega
  subst hk₂_eq; simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    add_zero, List.drop_succ_cons, List.drop_zero] at hk₂sum hbm₂
  subst hk₂sum
  have h2₂ : ∀ x ∈ π₂, 2 ≤ x := fun x hx ↦ h2₁ x (List.mem_cons_of_mem 2 hx)
  obtain ⟨k₃, hk₃1, hk₃le, hk₃sum, hbm₃⟩ := (isBlockMerge_cons_iff π₂ 2 []).mp hbm₂
  rw [isBlockMerge_nil_iff, List.drop_eq_nil_iff] at hbm₃
  have hk₃_eq : k₃ = π₂.length := by omega
  rw [hk₃_eq, List.take_length] at hk₃sum
  rcases π₂ with _ | ⟨a₃, _ | ⟨a₄, π₄⟩⟩
  · simp at hk₃sum
  · simp only [List.sum_singleton] at hk₃sum; subst hk₃sum; rfl
  · have ha₃ := h2₂ a₃ List.mem_cons_self; have ha₄ := h2₂ a₄ (by simp)
    simp only [List.sum_cons] at hk₃sum; omega

/-- **Example 5.1** (`Example \ref{exm}`, `main.tex:1113-1122`): for
`c = ![1, -1, 2, -2, 1, -1]`, we have `c ∈ catalanBarPathSet 6 2 3 1` and exact appearance
counts `3, 3, 0, 1` summing to `1` in `\eqref{lizz}`. -/
theorem example_exm :
    let c : Fin 6 → ℤ := ![1, -1, 2, -2, 1, -1]
    c ∈ catalanBarPathSet 6 2 3 1 ∧
      compAppearanceCount 2 3 1 c [6] = 3 ∧
      compAppearanceCount 2 3 1 c [2, 4] = 3 ∧
      compAppearanceCount 2 3 1 c [3, 3] = 0 ∧
      compAppearanceCount 2 3 1 c [2, 2, 2] = 1 ∧
      signedAppearanceCount 6 2 3 1 c = 1 := by
  let c : Fin 6 → ℤ := ![1, -1, 2, -2, 1, -1]
  have hc_bar : c ∈ catalanBarPathSet 6 2 3 1 := by
    rw [mem_catalanBarPathSet_iff_of_pos (by decide), mem_catalanPathSet_iff, isNonnegPath_iff]
    decide
  have hnil : ∀ f : Fin ([] : List ℕ).sum → ℤ, f ∈ catalanBarCompPathSet 2 3 1 [] := fun f ↦ by
    have hsum := sum_catalanBarCompPathSet_weight 2 3 1 []; rw [List.map_nil, List.prod_nil] at hsum
    obtain ⟨g, hg⟩ := show (catalanBarCompPathSet 2 3 1 []).Nonempty by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; omega
    rwa [show f = g from funext fun x ↦ Fin.elim0 (Fin.cast List.sum_nil x)]
  have hcomp222 : (c ∘ Fin.cast (by decide : ([2, 2, 2] : List ℕ).sum = 6)) ∈
      catalanBarCompPathSet 2 3 1 [2, 2, 2] := by
    rw [mem_catalanBarCompPathSet_cons_iff, mem_catalanBarCompPathSet_cons_iff,
      mem_catalanBarCompPathSet_cons_iff]
    refine ⟨?_, ⟨?_, ⟨?_, hnil _⟩⟩⟩ <;>
      · rw [mem_catalanBarPathSet_iff_of_pos (by decide), mem_catalanPathSet_iff, isNonnegPath_iff]
        decide
  have hpc : pathComp c = [2, 2, 2] := pathComp_exm_eq hc_bar hcomp222
  have hc6 : IsComp 6 [6] := isComp_iff.mpr ⟨fun x hx ↦ by simp at hx; omega, by decide⟩
  have hc222 : IsComp 6 [2, 2, 2] := isComp_iff.mpr ⟨fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega, by decide⟩
  have ha6 : compAppearanceCount 2 3 1 c [6] = 3 := by
    rw [prop_lemma55 (by decide) hc_bar hc6, hpc]
    have hflt : ((Finset.univ : Finset (Fin 3)).powerset.filter fun K ↦
        K.Nonempty ∧ CompCyclicEquiv (contractedComp [2, 2, 2] K) [6]) =
        (Finset.univ : Finset (Fin 3)).powerset.filter fun K ↦ K.card = 1 := by
      ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨fun ⟨_, heq⟩ ↦ by simpa [contractedComp_length] using heq.length_eq, fun hc1 ↦ ?_⟩
      have hK : K.Nonempty := Finset.card_pos.mp (by omega)
      have hlen : (contractedComp [2, 2, 2] K).length = 1 := by
        rw [contractedComp_length, hc1]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
      have hsum := contractedComp_sum (π := [2, 2, 2]) hK
      rw [hx, List.sum_singleton] at hsum
      refine ⟨hK, ?_⟩; rw [hx, hsum]; exact CompCyclicEquiv.refl [6]
    rw [hflt]; decide
  have ha222 : compAppearanceCount 2 3 1 c [2, 2, 2] = 1 := by
    rw [prop_lemma55 (by decide) hc_bar hc222, hpc]
    have hflt : ((Finset.univ : Finset (Fin 3)).powerset.filter fun K ↦
        K.Nonempty ∧ CompCyclicEquiv (contractedComp [2, 2, 2] K) [2, 2, 2]) =
        {Finset.univ} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hEq ↦ ?_⟩
      · have hlen := heq.length_eq; rw [contractedComp_length] at hlen
        exact Finset.eq_univ_of_card K (by simpa using hlen)
      · subst hEq
        have hK : (Finset.univ : Finset (Fin 3)).Nonempty := by decide
        have hlen : (contractedComp [2, 2, 2] Finset.univ).length = 3 := by
          rw [contractedComp_length]; decide
        have hsum : (contractedComp [2, 2, 2] Finset.univ).sum = 6 :=
          contractedComp_sum hK
        have h2 : ∀ x ∈ contractedComp [2, 2, 2] Finset.univ, 2 ≤ x :=
          two_le_of_mem_contractedComp (fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> omega) _
        rcases hcc : contractedComp [2, 2, 2] Finset.univ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
          simp [hcc] at hlen hsum
        have hx2 := h2 x (hcc ▸ by simp)
        have hy2 := h2 y (hcc ▸ by simp)
        have hz2 := h2 z (hcc ▸ by simp)
        have : x = 2 ∧ y = 2 ∧ z = 2 := ⟨by omega, by omega, by omega⟩
        rcases this with ⟨rfl, rfl, rfl⟩; exact ⟨hK, CompCyclicEquiv.refl [2, 2, 2]⟩
    rw [hflt, Finset.card_singleton]
  have ha33 : compAppearanceCount 2 3 1 c [3, 3] = 0 := by
    rw [compAppearanceCount_eq 2 3 1 c (by decide : ([3, 3] : List ℕ).sum = 6), Finset.sum_eq_zero]
    intro c'' hc''
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hr_eq
    have hr_lt : r < 6 := by
      have := Finset.mem_range.mp hr
      have hta := congrArg List.sum (List.take_append_drop (compLeastPeriod [3, 3]) [3, 3])
      rw [List.sum_append, ← compPeriodSum_def] at hta
      simp only [List.sum_cons, List.sum_nil, add_zero] at hta; omega
    have hfirst := (mem_catalanBarCompPathSet_cons_iff.mp hc'').1
    have hsum3' : ∑ i : Fin 3, c'' ⟨i.1, by simp; omega⟩ = 0 :=
      (mem_catalanPathSet_iff.mp (mem_catalanBarPathSet_iff.mp hfirst).1).1
    have hsum3 : ∑ i : Fin 3, (c'' ∘ Fin.cast (by decide : ([3, 3] : List ℕ).sum = 6).symm)
        ⟨i.1, by omega⟩ = 0 := hsum3'
    have hc''_eq : (c'' ∘ Fin.cast (by decide : ([3, 3] : List ℕ).sum = 6).symm) =
        cyclicShiftL r c := by rw [← hr_eq, cyclicShiftL_cyclicShiftR]
    rw [hc''_eq] at hsum3
    have hdec : ∀ r0 < 6, ∑ i : Fin 3, cyclicShiftL r0 c ⟨i.1, by omega⟩ ≠ 0 := by
      intro r0 hr0
      rw [cyclicShiftL_def, Nat.mod_eq_of_lt hr0]
      simp_rw [cyclicShiftR_apply_of_pos (by decide : 1 ≤ 6)]
      have h0 : ∀ s < 7, ∑ i : Fin 3, c ⟨(i.1 + s) % 6, Nat.mod_lt _ (by decide)⟩ ≠ 0 :=
        by decide
      exact h0 (6 - r0) (by omega)
    exact hdec r hr_lt hsum3
  have ha24 : compAppearanceCount 2 3 1 c [2, 4] = 3 := by
    have hs := prop_53 (by decide) hc_bar
    rw [signedAppearanceCount_def, GammaSet_six] at hs
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    simp only [List.length_cons, List.length_nil] at hs
    rw [ha6, ha33, ha222] at hs
    omega
  exact ⟨hc_bar, ha6, ha24, ha33, ha222, prop_53 (by decide) hc_bar⟩

/-- Specialization of `Theorem \ref{coro3}` at `n = 2` (`main.tex:274`). -/
theorem catalanEhrhartPoly_two {a b : ℕ} (hab : 1 ≤ a + b) :
    catalanEhrhartPoly 2 a b =
      C (1 / 2 : ℝ) * fPoly (2 * a) (2 * b) 0 + C (1 / 2 : ℝ) * fPoly a b 0 ^ 2 := by
  rw [catalanEhrhartPoly_rec (by decide) hab, GammaSet_two, Finset.sum_empty, add_zero]
  simp only [show (2 - 1 : ℕ) = 1 by rfl, catalanEhrhartPoly_one, Nat.cast_ofNat]
  have hhalf : (1 : ℝ[X]) - C (1 / 2 : ℝ) = C (1 / 2 : ℝ) := by
    rw [← map_one C, ← map_sub]; norm_num
  calc
    C (1 / 2 : ℝ) * fPoly (2 * a) (2 * b) 0 - C (1 / 2 : ℝ) * fPoly a b 0 ^ 2 +
        fPoly a b 0 * fPoly a b 0
      = C (1 / 2 : ℝ) * fPoly (2 * a) (2 * b) 0 +
          ((1 : ℝ[X]) - C (1 / 2 : ℝ)) * fPoly a b 0 ^ 2 := by ring
    _ = C (1 / 2 : ℝ) * fPoly (2 * a) (2 * b) 0 + C (1 / 2 : ℝ) * fPoly a b 0 ^ 2 := by rw [hhalf]

/-- Specialization of `Theorem \ref{coro3}` at `n = 3` (`main.tex:275-276`). -/
theorem catalanEhrhartPoly_three {a b : ℕ} (hab : 1 ≤ a + b) :
    catalanEhrhartPoly 3 a b =
      C (1 / 3 : ℝ) * fPoly (3 * a) (3 * b) 0 - C (1 / 3 : ℝ) * fPoly a b 0 ^ 3 +
        fPoly a b 0 * catalanEhrhartPoly 2 a b := by
  rw [catalanEhrhartPoly_rec (by decide) hab, GammaSet_three, Finset.sum_empty, add_zero]
  simp only [show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]

/-- Repaired specialization of `Theorem \ref{coro3}` at `n = 4` (`main.tex:277-278`):
the last term is `+\frac{1}{2} i(\overline{\mathbf{C}}_2^{a,b}, t)^2` (squared). -/
theorem catalanEhrhartPoly_four {a b : ℕ} (hab : 1 ≤ a + b) :
    catalanEhrhartPoly 4 a b =
      C (1 / 4 : ℝ) * fPoly (4 * a) (4 * b) 0 - C (1 / 4 : ℝ) * fPoly a b 0 ^ 4 +
        fPoly a b 0 * catalanEhrhartPoly 3 a b +
        C (1 / 2 : ℝ) * catalanBarEhrhartPoly 2 a b ^ 2 := by
  rw [catalanEhrhartPoly_rec (by decide) hab, GammaSet_four, Finset.sum_singleton]
  have hd : compOrbitCard [2, 2] = 1 := by
    rw [compOrbitCard_def, compOrbit_def]; decide
  rw [hd, catalanBarCompEhrhartPoly_def]
  simp only [show (4 - 1 : ℕ) = 3 by rfl, List.length_cons, List.length_nil, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat, Nat.cast_one]
  norm_num [sq]

/-- Counterexample to the printed `n = 4` formula at `main.tex:278` (missing `^2` on
`i(\overline{\mathbf{C}}_2^{a,b}, t)`): at `(a, b, t) = (1, 1, 2)`,
`(catalanSchubert 4 1 1).ehrhartCount 2 = 509` whereas the displayed expression without `^2`
evaluates to `499`. -/
theorem catalan_four_erratum_counterexample :
    ((catalanSchubert 4 1 1).ehrhartCount 2 : ℝ) = 509 ∧
      (1 / 4 : ℝ) * (fCount 4 4 0 2 : ℝ) - (1 / 4 : ℝ) * (fCount 1 1 0 2 : ℝ) ^ 4 +
          (fCount 1 1 0 2 : ℝ) * ((catalanSchubert 3 1 1).ehrhartCount 2 : ℝ) +
          (1 / 2 : ℝ) * (catalanBarEhrhartCount 2 1 1 2 : ℝ) = 499 ∧
      ((catalanSchubert 4 1 1).ehrhartCount 2 : ℝ) ≠
        (1 / 4 : ℝ) * (fCount 4 4 0 2 : ℝ) - (1 / 4 : ℝ) * (fCount 1 1 0 2 : ℝ) ^ 4 +
          (fCount 1 1 0 2 : ℝ) * ((catalanSchubert 3 1 1).ehrhartCount 2 : ℝ) +
          (1 / 2 : ℝ) * (catalanBarEhrhartCount 2 1 1 2 : ℝ) := by
  have hfeval : ∀ x y : ℕ, (fPoly x y 0).eval ((2 : ℕ) : ℝ) = (fCount x y 0 2 : ℝ) :=
    fun x y ↦ fPoly_eval_eq_fCount x y (by omega) (by omega)
  have hf1 : (fCount 1 1 0 2 : ℝ) = 3 := by
    rw [← fFabct_eq_fCount (by decide), fFabct_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [paperChoose_def, Nat.choose]
  have hf2 : (fCount 2 2 0 2 : ℝ) = 19 := by
    rw [← fFabct_eq_fCount (by decide), fFabct_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [paperChoose_def, Nat.choose]
  have hf3 : (fCount 3 3 0 2 : ℝ) = 141 := by
    rw [← fFabct_eq_fCount (by decide), fFabct_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [paperChoose_def, Nat.choose]
  have hf4 : (fCount 4 4 0 2 : ℝ) = 1107 := by
    rw [← fFabct_eq_fCount (by decide), fFabct_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [paperChoose_def, Nat.choose]
  have hc2 : ((catalanSchubert 2 1 1).ehrhartCount 2 : ℝ) = 14 := by
    have h := congrArg (Polynomial.eval ((2 : ℕ) : ℝ))
      (catalanEhrhartPoly_two (a := 1) (b := 1) (by decide))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Nat.mul_one] at h
    rw [catalanEhrhartPoly_eval, hfeval 2 2, hfeval 1 1, hf2, hf1] at h
    linarith
  have hc3 : ((catalanSchubert 3 1 1).ehrhartCount 2 : ℝ) = 80 := by
    have h := congrArg (Polynomial.eval ((2 : ℕ) : ℝ))
      (catalanEhrhartPoly_three (a := 1) (b := 1) (by decide))
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Nat.mul_one] at h
    rw [catalanEhrhartPoly_eval, catalanEhrhartPoly_eval, hfeval 3 3, hfeval 1 1, hf3, hf1,
      hc2] at h
    linarith
  have hbar2 : (catalanBarEhrhartCount 2 1 1 2 : ℝ) = 5 := by
    have h := congrArg (Nat.cast (R := ℝ))
      (ehrhartCount_catalanSchubert_eq_add (by decide : 1 ≤ 2) 1 1 2)
    push_cast at h; rw [hc2, ehrhartCount_catalanSchubert_one, hf1] at h
    linarith
  have hc4 : ((catalanSchubert 4 1 1).ehrhartCount 2 : ℝ) = 509 := by
    have h := congrArg (Polynomial.eval ((2 : ℕ) : ℝ))
      (catalanEhrhartPoly_four (a := 1) (b := 1) (by decide))
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Nat.mul_one] at h
    rw [catalanEhrhartPoly_eval, catalanEhrhartPoly_eval, catalanBarEhrhartPoly_eval,
      hfeval 4 4, hfeval 1 1, hf4, hf1, hc3, hbar2] at h
    linarith
  refine ⟨hc4, ?_, ?_⟩
  · rw [hf4, hf1, hc3, hbar2]; norm_num
  · rw [hc4, hf4, hf1, hc3, hbar2]; norm_num

private def gamma9Paper : Finset (List ℕ) :=
  {[7, 2], [6, 3], [5, 4], [5, 2, 2], [4, 3, 2], [4, 2, 3], [3, 3, 3], [3, 2, 2, 2]}

private lemma exists_mem_gamma9Paper_of_isGammaComp {σ : List ℕ} (hσ : IsGammaComp 9 σ) :
    ∃ τ ∈ gamma9Paper, CompCyclicEquiv σ τ := by
  obtain ⟨h2, hall2, hsum⟩ := isGammaComp_iff.mp hσ
  have hlen := isGammaComp_length_le hσ
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h2 hlen hsum <;> try omega
  · have ha : a ∈ Finset.Icc 2 7 := Finset.mem_Icc.mpr ⟨hall2 a (by simp), by
      have := hall2 b (by simp); omega⟩
    have hb : b ∈ Finset.Icc 2 7 := Finset.mem_Icc.mpr ⟨hall2 b (by simp), by
      have := hall2 a (by simp); omega⟩
    have hdec : ∀ x ∈ Finset.Icc 2 7, ∀ y ∈ Finset.Icc 2 7, x + y = 9 →
        ∃ τ ∈ gamma9Paper, CompCyclicEquiv [x, y] τ := by decide
    exact hdec a ha b hb hsum
  · have ha : a ∈ Finset.Icc 2 5 := Finset.mem_Icc.mpr ⟨hall2 a (by simp), by
      have := hall2 b (by simp); have := hall2 c (by simp); omega⟩
    have hb : b ∈ Finset.Icc 2 5 := Finset.mem_Icc.mpr ⟨hall2 b (by simp), by
      have := hall2 a (by simp); have := hall2 c (by simp); omega⟩
    have hc : c ∈ Finset.Icc 2 5 := Finset.mem_Icc.mpr ⟨hall2 c (by simp), by
      have := hall2 a (by simp); have := hall2 b (by simp); omega⟩
    have hdec : ∀ x ∈ Finset.Icc 2 5, ∀ y ∈ Finset.Icc 2 5, ∀ z ∈ Finset.Icc 2 5,
        x + y + z = 9 → ∃ τ ∈ gamma9Paper, CompCyclicEquiv [x, y, z] τ := by decide
    exact hdec a ha b hb c hc (by omega)
  · have ha : a ∈ Finset.Icc 2 3 := Finset.mem_Icc.mpr ⟨hall2 a (by simp), by
      have := hall2 b (by simp); have := hall2 c (by simp); have := hall2 d (by simp); omega⟩
    have hb : b ∈ Finset.Icc 2 3 := Finset.mem_Icc.mpr ⟨hall2 b (by simp), by
      have := hall2 a (by simp); have := hall2 c (by simp); have := hall2 d (by simp); omega⟩
    have hc : c ∈ Finset.Icc 2 3 := Finset.mem_Icc.mpr ⟨hall2 c (by simp), by
      have := hall2 a (by simp); have := hall2 b (by simp); have := hall2 d (by simp); omega⟩
    have hd : d ∈ Finset.Icc 2 3 := Finset.mem_Icc.mpr ⟨hall2 d (by simp), by
      have := hall2 a (by simp); have := hall2 b (by simp); have := hall2 c (by simp); omega⟩
    have hdec : ∀ x ∈ Finset.Icc 2 3, ∀ y ∈ Finset.Icc 2 3, ∀ z ∈ Finset.Icc 2 3,
        ∀ w ∈ Finset.Icc 2 3, x + y + z + w = 9 →
        ∃ τ ∈ gamma9Paper, CompCyclicEquiv [x, y, z, w] τ := by decide
    exact hdec a ha b hb c hc d hd (by omega)

/-- Canonical lexicographically minimal transversal `GammaSet 9` (`main.tex:280-284`). -/
theorem GammaSet_nine :
    GammaSet 9 =
      {[2, 7], [3, 6], [4, 5], [2, 2, 5], [2, 3, 4], [2, 4, 3], [3, 3, 3], [2, 2, 2, 3]} := by
  let L9 : Finset (List ℕ) :=
    {[2, 7], [3, 6], [4, 5], [2, 2, 5], [2, 3, 4], [2, 4, 3], [3, 3, 3], [2, 2, 2, 3]}
  have hmem_L9 : ∀ τ ∈ L9, τ ∈ GammaSet 9 := by
    intro τ hτ
    have hmin_k : ∀ τ ∈ L9, ∀ k ∈ Finset.range τ.length, τ ≤ τ.rotate k := by decide
    have hmin : ∀ υ ∈ compOrbit τ, τ ≤ υ := fun υ hυ ↦ by
      rw [compOrbit_def, Finset.mem_image] at hυ
      obtain ⟨k, hk, rfl⟩ := hυ
      exact hmin_k τ hτ k hk
    have hG : ∀ τ ∈ L9, IsGammaComp 9 τ := by
      intro x hx
      simp only [L9, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact isGammaComp_iff.mpr ⟨by decide, fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> decide, by decide⟩
    exact mem_GammaSet_iff.mpr ⟨hG τ hτ, hmin⟩
  have hL9_equiv : ∀ σ ∈ gamma9Paper, ∃ τ ∈ L9, CompCyclicEquiv σ τ := by decide
  ext σ; refine ⟨fun hσ ↦ ?_, fun hσ ↦ hmem_L9 σ hσ⟩
  obtain ⟨υ, hυ, hσυ⟩ := exists_mem_gamma9Paper_of_isGammaComp (mem_GammaSet_iff.mp hσ).1
  obtain ⟨τ, hτ, hυτ⟩ := hL9_equiv υ hυ
  rwa [eq_of_mem_GammaSet_of_compCyclicEquiv hσ (hmem_L9 τ hτ) (hσυ.trans hυτ)]

/-- Symmetry note `i(\overline{\mathbf{C}}_{(4,3,2)}^{a,b}, t) =
i(\overline{\mathbf{C}}_{(4,2,3)}^{a,b}, t)` (`main.tex:297`). -/
theorem catalanBarCompEhrhartPoly_four_three_two (a b : ℕ) :
    catalanBarCompEhrhartPoly [4, 3, 2] a b = catalanBarCompEhrhartPoly [4, 2, 3] a b := by
  simp only [catalanBarCompEhrhartPoly_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil]; ring

/-- Exact specialization of `Theorem \ref{coro3}` at `n = 9` (`main.tex:280-297`). -/
theorem catalanEhrhartPoly_nine {a b : ℕ} (hab : 1 ≤ a + b) :
    catalanEhrhartPoly 9 a b =
      C (1 / 9 : ℝ) * fPoly (9 * a) (9 * b) 0 - C (1 / 9 : ℝ) * fPoly a b 0 ^ 9 +
        fPoly a b 0 * catalanEhrhartPoly 8 a b +
        catalanBarCompEhrhartPoly [7, 2] a b + catalanBarCompEhrhartPoly [6, 3] a b +
        catalanBarCompEhrhartPoly [5, 4] a b - catalanBarCompEhrhartPoly [5, 2, 2] a b -
        catalanBarCompEhrhartPoly [4, 3, 2] a b - catalanBarCompEhrhartPoly [4, 2, 3] a b -
        C (1 / 3 : ℝ) * catalanBarCompEhrhartPoly [3, 3, 3] a b +
        catalanBarCompEhrhartPoly [3, 2, 2, 2] a b := by
  have hT_mem : ∀ τ ∈ gamma9Paper, IsGammaComp 9 τ := by
    intro τ hτ
    simp only [gamma9Paper, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isGammaComp_iff.mpr ⟨by decide, fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> decide, by decide⟩
  have hT_neq : ∀ σ ∈ gamma9Paper, ∀ τ ∈ gamma9Paper, σ ≠ τ → ¬ CompCyclicEquiv σ τ := by decide
  have hrec := catalanEhrhartPoly_rec_of_transversal (n := 9) (by decide) hab gamma9Paper hT_mem
    fun σ hσ ↦ by
      obtain ⟨τ, hτ, hστ⟩ := exists_mem_gamma9Paper_of_isGammaComp hσ
      exact ⟨τ, ⟨hτ, hστ⟩, fun τ' ⟨hτ', hστ'⟩ ↦ by_contra fun hne ↦
        hT_neq τ hτ τ' hτ' (Ne.symm hne) (hστ.symm.trans hστ')⟩
  rw [hrec]
  have hcards :
      compOrbitCard [7, 2] = 2 ∧ compOrbitCard [6, 3] = 2 ∧ compOrbitCard [5, 4] = 2 ∧
      compOrbitCard [5, 2, 2] = 3 ∧ compOrbitCard [4, 3, 2] = 3 ∧ compOrbitCard [4, 2, 3] = 3 ∧
      compOrbitCard [3, 3, 3] = 1 ∧ compOrbitCard [3, 2, 2, 2] = 4 := by
    simp only [compOrbitCard_def, compOrbit_def]; decide
  have hsum : ∑ τ ∈ gamma9Paper,
      C ((-1 : ℝ) ^ τ.length * ((compOrbitCard τ : ℝ) / (τ.length : ℝ))) *
        catalanBarCompEhrhartPoly τ a b =
      catalanBarCompEhrhartPoly [7, 2] a b + catalanBarCompEhrhartPoly [6, 3] a b +
        catalanBarCompEhrhartPoly [5, 4] a b - catalanBarCompEhrhartPoly [5, 2, 2] a b -
        catalanBarCompEhrhartPoly [4, 3, 2] a b - catalanBarCompEhrhartPoly [4, 2, 3] a b -
        C (1 / 3 : ℝ) * catalanBarCompEhrhartPoly [3, 3, 3] a b +
        catalanBarCompEhrhartPoly [3, 2, 2, 2] a b := by
    simp only [gamma9Paper]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1, hcards.2.2.2.2.2.1,
      hcards.2.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2]
    have hlen : ([7, 2] : List ℕ).length = 2 ∧ ([6, 3] : List ℕ).length = 2 ∧
        ([5, 4] : List ℕ).length = 2 ∧ ([5, 2, 2] : List ℕ).length = 3 ∧
        ([4, 3, 2] : List ℕ).length = 3 ∧ ([4, 2, 3] : List ℕ).length = 3 ∧
        ([3, 3, 3] : List ℕ).length = 3 ∧ ([3, 2, 2, 2] : List ℕ).length = 4 := by decide
    rw [hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1, hlen.2.2.2.2.1, hlen.2.2.2.2.2.1,
      hlen.2.2.2.2.2.2.1, hlen.2.2.2.2.2.2.2]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [show (-1 : ℝ) ^ 2 * (2 / 2) = 1 by norm_num,
      show (-1 : ℝ) ^ 3 * (3 / 3) = -1 by norm_num,
      show (-1 : ℝ) ^ 3 * (1 / 3) = -(1 / 3 : ℝ) by norm_num,
      show (-1 : ℝ) ^ 4 * (4 / 4) = 1 by norm_num]
    simp only [Polynomial.C_neg, map_one]; ring
  rw [hsum, show (9 - 1 : ℕ) = 8 by rfl]; simp only [Nat.cast_ofNat]; ring

/-- **Catalan Difference Positivity Conjecture** (`main.tex:301-303`): for `a, b, n ≥ 1`,
`F(na, nb, 0, t) - F(a, b, 0, t)^n` has nonnegative coefficients. -/
def CatalanDiffPosConjecture : Prop :=
  ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
    IsPolyCoeffNonneg (fPoly (n * a) (n * b) 0 - fPoly a b 0 ^ n)

theorem catalanDiffPosConjecture_def :
    CatalanDiffPosConjecture ↔
      ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
        IsPolyCoeffNonneg (fPoly (n * a) (n * b) 0 - fPoly a b 0 ^ n) := Iff.rfl

/-- **Strict-Return Catalan Positivity Conjecture** (`main.tex:305-308`): for `a, b, n ≥ 1`,
`catalanBarEhrhartPoly n a b` has nonnegative coefficients. -/
def CatalanBarPosConjecture : Prop :=
  ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
    IsPolyCoeffNonneg (catalanBarEhrhartPoly n a b)

theorem catalanBarPosConjecture_def :
    CatalanBarPosConjecture ↔
      ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n →
        IsPolyCoeffNonneg (catalanBarEhrhartPoly n a b) := Iff.rfl

/-- Positivity of `catalanBarEhrhartPoly m a b` for `1 ≤ m ≤ n` implies Ehrhart positivity of
`catalanSchubert n a b` (`main.tex:310`). -/
theorem isEhrhartPositive_catalanSchubert_of_barPos {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 1 ≤ n)
    (hbar : ∀ m : ℕ, 1 ≤ m → m ≤ n → IsPolyCoeffNonneg (catalanBarEhrhartPoly m a b)) :
    (catalanSchubert n a b).IsEhrhartPositive := by
  have hpos_f : ∀ k < a + b, 0 < (fPoly a b 0).coeff k := fun k hk ↦ by
    rw [fPoly_zero_eq_unifEhrhartPoly ha hb]
    exact Matroid.coeff_unifEhrhartPoly_pos hb (by omega) hk
  have hnn_f := isPolyCoeffNonneg_iff.mp (isPolyCoeffNonneg_fPoly_zero ha hb)
  have hrec : ∀ m, 1 ≤ m → m ≤ n →
      IsPolyCoeffNonneg (catalanEhrhartPoly m a b) ∧
        ∀ k < m * (a + b), 0 < (catalanEhrhartPoly m a b).coeff k := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
        rw [catalanEhrhartPoly_one, one_mul]
        exact ⟨isPolyCoeffNonneg_fPoly_zero ha hb, hpos_f⟩
    | succ m hm1 ih =>
        obtain ⟨ih_nn, ih_pos⟩ := ih (by omega)
        have hbar_nn := isPolyCoeffNonneg_iff.mp (hbar (m + 1) (by omega) hmn)
        have ih_nn' := isPolyCoeffNonneg_iff.mp ih_nn
        have hsum_eq : catalanEhrhartPoly (m + 1) a b =
            catalanBarEhrhartPoly (m + 1) a b + fPoly a b 0 * catalanEhrhartPoly m a b := by
          rw [catalanBarEhrhartPoly_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel]
          ring
        have hnn_succ : IsPolyCoeffNonneg (catalanEhrhartPoly (m + 1) a b) := by
          rw [hsum_eq, isPolyCoeffNonneg_iff]; intro k
          rw [Polynomial.coeff_add, Polynomial.coeff_mul]
          exact add_nonneg (hbar_nn k)
            (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hnn_f x.1) (ih_nn' x.2))
        refine ⟨hnn_succ, fun k hk ↦ ?_⟩
        by_cases htop : k = (m + 1) * (a + b) - 1
        · subst htop
          have hp := isEhrhartPoly_catalanSchubert (m + 1) a b
          have hp_sch : (schubertMatroid (blocksSet (catalanBlocks (m + 1) a b))).IsEhrhartPoly
              (catalanEhrhartPoly (m + 1) a b) := by
            rw [← blocksSchubert_def, ← catalanSchubert_def]; exact hp
          have htop_pos := (isEhrhartPoly_natDegree_and_coeff_pos hp_sch).2
          have hdim := basePolytopeDim_catalanSchubert (by omega : 1 ≤ m + 1) ha hb
          rwa [← blocksSchubert_def, ← catalanSchubert_def, hdim] at htop_pos
        · let A := a + b; let B := m * (a + b)
          have hA : 1 ≤ A := by dsimp [A]; omega
          have hB : 1 ≤ B := Nat.mul_pos hm1 (by omega)
          have hmul_ab : (m + 1) * (a + b) = B + A := Nat.add_one_mul m (a + b)
          have hk_lt : k < A + B - 1 := by omega
          let i : ℕ := min k (A - 1)
          let j : ℕ := k - i
          have hi_lt : i < A := by dsimp [i]; omega
          have hj_lt : j < B := by dsimp [i, j]; omega
          have hij : i + j = k := by dsimp [i, j]; omega
          have hmul_pos : 0 < (fPoly a b 0 * catalanEhrhartPoly m a b).coeff k := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hnn_f x.1) (ih_nn' x.2))
              ⟨(i, j), Finset.mem_antidiagonal.mpr hij,
                mul_pos (hpos_f i hi_lt) (ih_pos j hj_lt)⟩
          rw [hsum_eq, Polynomial.coeff_add]; linarith [hbar_nn k]
  have hp := isEhrhartPoly_catalanSchubert n a b
  have hp_sch : (schubertMatroid (blocksSet (catalanBlocks n a b))).IsEhrhartPoly
      (catalanEhrhartPoly n a b) := by
    rw [← blocksSchubert_def, ← catalanSchubert_def]; exact hp
  have hdeg := (isEhrhartPoly_natDegree_and_coeff_pos hp_sch).1
  have hdim := basePolytopeDim_catalanSchubert hn ha hb
  rw [← blocksSchubert_def, ← catalanSchubert_def, hdim] at hdeg
  have hD : 1 ≤ n * (a + b) := Nat.mul_pos hn (by omega)
  exact ⟨catalanEhrhartPoly n a b, hp, by rwa [hdim], fun m hm ↦
    (hrec n hn le_rfl).2 m (by rw [hdim] at hm; omega)⟩

end ExamplesAndConjectures

end Papers.arxiv_2110_11549
