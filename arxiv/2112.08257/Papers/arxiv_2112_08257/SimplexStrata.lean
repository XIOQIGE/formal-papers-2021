module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2112_08257.AlternatingSums

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Ordered Simplices, Alternating-Sum Strata, and Exact Cardinality

Discrete ordered simplices $\Delta_d^D = \{0 \le n_1 < \dots < n_d \le N - 1\}$, their
stratification $D_d(l)$ by integer alternating sum, boundary strata, and the stars-and-bars
bijection proving $\# D_{2k - 1}(l) = \binom{l}{k - 1} \binom{N - 1 - l}{k - 1}$ in Pavle Saksida,
*Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Discrete ordered simplices**: `simplexDomain`, `card_simplexDomain`,
  `simplexDomain_eq_empty_of_gt`, `sum_simplexDomain_one`.
- **Alternating-sum strata**: `simplexStratum`, `sum_simplexDomain_eq_sum_simplexStratum`,
  `simplexStratum_eq_empty_of_lt_zero`, `simplexStratum_eq_empty_of_le`,
  `simplexStratum_even_zero_eq_empty`, `simplexStratum_zero_eq_empty_of_two_le`,
  `simplexStratum_last_eq_empty_of_two_lt`, `simplexStratum_one`, `simplexStratum_one_last`,
  `simplexStratum_odd_last_eq_empty`.
- **Exact odd-stratum cardinality**: `card_simplexStratum_odd`.

## Source correspondence

- Section 5, discrete ordered simplex $\Delta_d^D$ (lines 899--902), alternating-sum strata
  $D_d(l)$ (lines 913--926), boundary strata (lines 918, 982--983), and Section 6 reuse
  (lines 1234--1244).
- Section 5, Remark 2 exact stratum cardinality (lines 1055--1075, eq. on line 1069).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2112_08257

/-! ### 3. Discrete Ordered Simplices, Alternating-Sum Strata, and Cardinality -/

/-- The discrete ordered $d$-simplex
$\Delta_d^D = \{f : \mathrm{Fin}\,d \to \mathrm{Fin}\,N \mid \mathrm{StrictMono}\,f\}$. -/
def simplexDomain (N d : ℕ) : Finset (Fin d → Fin N) :=
  Finset.univ.filter StrictMono

/-- Defining equation for `simplexDomain`. -/
theorem simplexDomain_def (N d : ℕ) :
    simplexDomain N d = Finset.univ.filter StrictMono := by
  rfl

@[simp, grind =]
theorem mem_simplexDomain_iff {N d : ℕ} {f : Fin d → Fin N} :
    f ∈ simplexDomain N d ↔ StrictMono f := by
  simp [simplexDomain_def]

@[simp, grind =]
theorem simplexDomain_zero (N : ℕ) : simplexDomain N 0 = {default} := by
  ext f
  simp only [mem_simplexDomain_iff, Subsingleton.strictMono, Finset.mem_singleton, true_iff]
  exact Subsingleton.elim f default

/-- The discrete ordered $d$-simplex `simplexDomain N d` has cardinality `N.choose d`. -/
@[simp, grind =]
theorem card_simplexDomain (N d : ℕ) : (simplexDomain N d).card = N.choose d := by
  have hbij :
      (simplexDomain N d).card = ((Finset.univ : Finset (Fin N)).powersetCard d).card := by
    refine Finset.card_bij (fun f _ ↦ Finset.univ.image f) ?_ ?_ ?_
    · intro f hf
      rw [mem_simplexDomain_iff] at hf
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    · intro f₁ hf₁ f₂ hf₂ himg
      rw [mem_simplexDomain_iff] at hf₁ hf₂
      have hr₁ : Set.range f₁ = ↑(Finset.univ.image f₁) := by simp
      have hr₂ : Set.range f₂ = ↑(Finset.univ.image f₁) := by simp [himg]
      exact
        (Finset.orderEmbOfFin_unique (s := Finset.univ.image f₁)
          (by rw [Finset.card_image_of_injective _ hf₁.injective, Finset.card_fin])
          (fun i ↦ by rw [← Finset.mem_coe, ← hr₁]; exact Set.mem_range_self i) hf₁).trans
        (Finset.orderEmbOfFin_unique (s := Finset.univ.image f₁)
          (by rw [Finset.card_image_of_injective _ hf₁.injective, Finset.card_fin])
          (fun i ↦ by rw [← Finset.mem_coe, ← hr₂]; exact Set.mem_range_self i) hf₂).symm
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ s.orderEmbOfFin hs.2 i, (mem_simplexDomain_iff).mpr
        (s.orderEmbOfFin hs.2).strictMono, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact s.orderEmbOfFin_mem hs.2 i
      · intro hx
        have hmem : x ∈ Set.range (s.orderEmbOfFin hs.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        exact hmem
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- When `N < d`, there are no strictly increasing maps `Fin d → Fin N`. -/
theorem simplexDomain_eq_empty_of_gt {N d : ℕ} (h : N < d) : simplexDomain N d = ∅ := by
  rw [← Finset.card_eq_zero, card_simplexDomain]
  exact Nat.choose_eq_zero_of_lt h

/-- Summing over `simplexDomain N 1` equals summing over `Fin N` via constant `1`-tuples. -/
theorem sum_simplexDomain_one {M : Type*} [AddCommMonoid M] (N : ℕ) (g : (Fin 1 → Fin N) → M) :
    ∑ f ∈ simplexDomain N 1, g f = ∑ n : Fin N, g (fun _ ↦ n) := by
  refine Finset.sum_bij (fun f _ ↦ f 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun f _ ↦ congr_arg g (funext fun i ↦ by fin_cases i; rfl))
  · intro f₁ _ f₂ _ h0
    exact funext fun i ↦ by fin_cases i; exact h0
  · intro n _
    exact ⟨fun _ ↦ n, mem_simplexDomain_iff.mpr (Subsingleton.strictMono _), rfl⟩

/-- The $l$-th alternating-sum stratum
$D_d(l) = \{f \in \Delta_d^D \mid \sum_{k=0}^{d-1} (-1)^{d - 1 - k} f(k) = l\}$ of the discrete
ordered $d$-simplex. -/
def simplexStratum (N d : ℕ) (l : ℤ) : Finset (Fin d → Fin N) :=
  (simplexDomain N d).filter (fun f ↦ altSum (fun k ↦ (f k : ℤ)) = l)

/-- Defining equation for `simplexStratum`. -/
theorem simplexStratum_def (N d : ℕ) (l : ℤ) :
    simplexStratum N d l =
      (simplexDomain N d).filter (fun f ↦ altSum (fun k ↦ (f k : ℤ)) = l) := by
  rfl

@[simp, grind =]
theorem mem_simplexStratum_iff {N d : ℕ} {l : ℤ} {f : Fin d → Fin N} :
    f ∈ simplexStratum N d l ↔ StrictMono f ∧ altSum (fun k ↦ (f k : ℤ)) = l := by
  simp [simplexStratum_def]

private lemma strictMono_finVal_int (N : ℕ) : StrictMono (fun m : Fin N ↦ (m : ℤ)) :=
  fun _ _ h ↦ Int.ofNat_lt.mpr h

/-- Every ordered tuple `f ∈ simplexDomain N d` has nonnegative integer alternating sum. -/
theorem altSum_nonneg_of_mem_simplexDomain {N d : ℕ} {f : Fin d → Fin N}
    (hf : f ∈ simplexDomain N d) :
    0 ≤ altSum (fun k ↦ (f k : ℤ)) := by
  rw [mem_simplexDomain_iff] at hf
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · exact le_of_lt (altSum_even_pos (by omega) (strictMono_finVal_int N) hf)
  · have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    have hle := le_altSum_odd (N := N) (k := k + 1) (by omega) (strictMono_finVal_int N)
      (hf.comp (Fin.castOrderIso hlen.symm).strictMono)
    rw [show ((fun m : Fin N ↦ (m : ℤ)) ∘ f ∘ ⇑(Fin.castOrderIso hlen.symm)) =
        (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen.symm from rfl,
      altSum_comp_cast hlen.symm] at hle
    exact le_trans (Nat.cast_nonneg _) hle

/-- For `0 < N` and `1 ≤ d`, every ordered tuple `f ∈ simplexDomain N d` has integer alternating
sum at most `N - 1`. -/
theorem altSum_le_pred_of_mem_simplexDomain {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    {f : Fin d → Fin N} (hf : f ∈ simplexDomain N d) :
    altSum (fun k ↦ (f k : ℤ)) ≤ (N - 1 : ℤ) := by
  rw [mem_simplexDomain_iff] at hf
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have hlen : (2 * k - 1) + 1 = 2 * k := by omega
    let w : Fin ((2 * k - 1) + 1) → ℤ := (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen
    have hw : altSum (fun i ↦ (f i : ℤ)) = altSum w := (altSum_comp_cast hlen _).symm
    conv at hw => rhs; rw [← Fin.cons_self_tail w]
    rw [hw, altSum_cons]
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_smul, ← sub_eq_add_neg]
    have htail_mono : StrictMono (fun i : Fin (2 * k - 1) ↦ f ⟨(i : ℕ) + 1, by omega⟩) :=
      fun a b hab ↦ hf (by rw [Fin.lt_def] at hab ⊢; dsimp; omega)
    have htail_le : altSum (Fin.tail w) ≤ ((⟨N - 1, by omega⟩ : Fin N) : ℤ) :=
      altSum_odd_le_last hk hN (strictMono_finVal_int N) htail_mono
    have hw0 : 0 ≤ w 0 := Nat.cast_nonneg _
    have hcast : (((⟨N - 1, by omega⟩ : Fin N) : ℤ)) = (N - 1 : ℤ) := by dsimp; omega
    linarith
  · have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    have hle := altSum_odd_le_last (N := N) (k := k + 1) (by omega) hN (strictMono_finVal_int N)
      (hf.comp (Fin.castOrderIso hlen.symm).strictMono)
    rw [show ((fun m : Fin N ↦ (m : ℤ)) ∘ f ∘ ⇑(Fin.castOrderIso hlen.symm)) =
        (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen.symm from rfl,
      altSum_comp_cast hlen.symm] at hle
    have hcast : (((⟨N - 1, by omega⟩ : Fin N) : ℤ)) = (N - 1 : ℤ) := by dsimp; omega
    linarith

/-- Disjoint fiberwise decomposition of any sum over `simplexDomain N d` (`0 < N`, `1 ≤ d`) across
its strata `simplexStratum N d (l : ℤ)` for `l ∈ Finset.range N`. -/
theorem sum_simplexDomain_eq_sum_simplexStratum {M : Type*} [AddCommMonoid M] {N d : ℕ}
    (hN : 0 < N) (hd : 1 ≤ d) (g : (Fin d → Fin N) → M) :
    ∑ f ∈ simplexDomain N d, g f =
      ∑ l ∈ Finset.range N, ∑ f ∈ simplexStratum N d (l : ℤ), g f := by
  have hmaps :
      ∀ f ∈ simplexDomain N d,
        (altSum (fun k ↦ (f k : ℤ))).toNat ∈ Finset.range N := by
    intro f hf
    have h0 := altSum_nonneg_of_mem_simplexDomain hf
    have h1 := altSum_le_pred_of_mem_simplexDomain hN hd hf
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  congr 1
  ext f
  simp only [Finset.mem_filter, simplexStratum_def]
  constructor
  · rintro ⟨hf, rfl⟩
    refine ⟨hf, ?_⟩
    exact (Int.toNat_of_nonneg (altSum_nonneg_of_mem_simplexDomain hf)).symm
  · rintro ⟨hf, heq⟩
    exact ⟨hf, by omega⟩

/-- Every stratum at negative level `l < 0` is empty. -/
theorem simplexStratum_eq_empty_of_lt_zero {N d : ℕ} {l : ℤ} (hl : l < 0) :
    simplexStratum N d l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [simplexStratum_def, Finset.mem_filter] at hf
  have h0 := altSum_nonneg_of_mem_simplexDomain hf.1
  omega

/-- For `0 < N` and `1 ≤ d`, every stratum at level `N ≤ l` is empty. -/
theorem simplexStratum_eq_empty_of_le {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d) {l : ℤ}
    (hl : (N : ℤ) ≤ l) :
    simplexStratum N d l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [simplexStratum_def, Finset.mem_filter] at hf
  have h1 := altSum_le_pred_of_mem_simplexDomain hN hd hf.1
  omega

/-- Every positive even-dimensional stratum at `l = 0` is empty. -/
theorem simplexStratum_even_zero_eq_empty {N k : ℕ} (hk : 1 ≤ k) :
    simplexStratum N (2 * k) 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_simplexStratum_iff] at hf
  exact (altSum_even_pos hk (strictMono_finVal_int N) hf.1).ne' hf.2

/-- For every dimension `2 ≤ d`, the zero stratum `simplexStratum N d 0` is empty. -/
theorem simplexStratum_zero_eq_empty_of_two_le {N d : ℕ} (hd : 2 ≤ d) :
    simplexStratum N d 0 = ∅ := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · exact simplexStratum_even_zero_eq_empty (by omega)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [mem_simplexStratum_iff] at hf
    have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    have hlt := lt_altSum_odd (N := N) (k := k + 1) (by omega) (strictMono_finVal_int N)
      (hf.1.comp (Fin.castOrderIso hlen.symm).strictMono)
    rw [show ((fun m : Fin N ↦ (m : ℤ)) ∘ f ∘ ⇑(Fin.castOrderIso hlen.symm)) =
        (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen.symm from rfl,
      altSum_comp_cast hlen.symm] at hlt
    have h0 : (0 : ℤ) ≤ (f (Fin.cast hlen.symm ⟨0, by omega⟩) : ℤ) := Nat.cast_nonneg _
    linarith [hf.2]

/-- For `0 < N` and `2 < d`, the top stratum `simplexStratum N d (N - 1 : ℤ)` is empty. -/
theorem simplexStratum_last_eq_empty_of_two_lt {N d : ℕ} (hN : 0 < N) (hd : 2 < d) :
    simplexStratum N d (N - 1 : ℤ) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_simplexStratum_iff] at hf
  have hcast : (((⟨N - 1, by omega⟩ : Fin N) : ℤ)) = (N - 1 : ℤ) := by dsimp; omega
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hk2 : 2 ≤ k := by omega
    have hlen : (2 * k - 1) + 1 = 2 * k := by omega
    let w : Fin ((2 * k - 1) + 1) → ℤ := (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen
    have hw : altSum (fun i ↦ (f i : ℤ)) = altSum w := (altSum_comp_cast hlen _).symm
    conv at hw => rhs; rw [← Fin.cons_self_tail w]
    rw [hw, altSum_cons] at hf
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_smul, ← sub_eq_add_neg] at hf
    have htail_mono : StrictMono (fun i : Fin (2 * k - 1) ↦ f ⟨(i : ℕ) + 1, by omega⟩) :=
      fun a b hab ↦ hf.1 (by rw [Fin.lt_def] at hab ⊢; dsimp; omega)
    have htail_lt : altSum (Fin.tail w) < ((⟨N - 1, by omega⟩ : Fin N) : ℤ) :=
      altSum_odd_lt_last (by omega) hN (strictMono_finVal_int N) htail_mono (Or.inl hk2)
    have hw0 : 0 ≤ w 0 := Nat.cast_nonneg _
    linarith [hf.2, hcast]
  · have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    have hlt := altSum_odd_lt_last (N := N) (k := k + 1) (by omega) hN (strictMono_finVal_int N)
      (hf.1.comp (Fin.castOrderIso hlen.symm).strictMono) (Or.inl (by omega))
    rw [show ((fun m : Fin N ↦ (m : ℤ)) ∘ f ∘ ⇑(Fin.castOrderIso hlen.symm)) =
        (fun i ↦ (f i : ℤ)) ∘ Fin.cast hlen.symm from rfl,
      altSum_comp_cast hlen.symm, hcast] at hlt
    exact hlt.ne hf.2

/-- In dimension `d = 1`, each stratum `simplexStratum N 1 (l : ℤ)` (`l < N`) consists solely of
the constant singleton tuple `fun _ ↦ ⟨l, hl⟩`. -/
theorem simplexStratum_one {N l : ℕ} (hl : l < N) :
    simplexStratum N 1 (l : ℤ) = {fun _ ↦ ⟨l, hl⟩} := by
  ext f
  simp only [mem_simplexStratum_iff, Subsingleton.strictMono, true_and, altSum_one,
    Finset.mem_singleton, Nat.cast_inj]
  constructor
  · intro hf
    ext i
    fin_cases i
    simpa using hf
  · rintro rfl
    rfl

/-- For `0 < N`, the top `d = 1` stratum `simplexStratum N 1 (N - 1 : ℤ)` consists solely of the
singleton tuple at `N - 1`. -/
theorem simplexStratum_one_last {N : ℕ} (hN : 0 < N) :
    simplexStratum N 1 (N - 1 : ℤ) = {fun _ ↦ ⟨N - 1, by omega⟩} := by
  have hcast : (N - 1 : ℤ) = ((N - 1 : ℕ) : ℤ) := by omega
  rw [hcast]
  exact simplexStratum_one (by omega)

/-- For `0 < N` and `2 ≤ k`, the odd stratum `simplexStratum N (2 * k - 1) (N - 1 : ℤ)` is empty. -/
theorem simplexStratum_odd_last_eq_empty {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ k) :
    simplexStratum N (2 * k - 1) (N - 1 : ℤ) = ∅ :=
  simplexStratum_last_eq_empty_of_two_lt hN (by omega)

/-! #### Stars-and-bars bijection for `card_simplexStratum_odd` -/

private def stratumToPairsAux {N m : ℕ} (f : Fin (2 * m + 1) → Fin N) (q : ℕ)
    (hq : q ≤ m) : ℕ :=
  (f 0 : ℕ) + ∑ j : Fin q, ((f ⟨2 * j + 2, by omega⟩ : ℕ) - (f ⟨2 * j + 1, by omega⟩ : ℕ))

private lemma stratumToPairsAux_zero {N m : ℕ} (f : Fin (2 * m + 1) → Fin N) :
    stratumToPairsAux f 0 (Nat.zero_le m) = (f 0 : ℕ) := by
  simp [stratumToPairsAux]

private lemma stratumToPairsAux_succ {N m : ℕ} (f : Fin (2 * m + 1) → Fin N) {q : ℕ}
    (hq : q + 1 ≤ m) :
    stratumToPairsAux f (q + 1) hq =
      stratumToPairsAux f q (by omega) +
        ((f ⟨2 * q + 2, by omega⟩ : ℕ) - (f ⟨2 * q + 1, by omega⟩ : ℕ)) := by
  simp only [stratumToPairsAux, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  omega

private lemma stratumToPairsAux_lt_succ {N m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) {q : ℕ} (hq : q + 1 ≤ m) :
    stratumToPairsAux f q (by omega) < stratumToPairsAux f (q + 1) hq := by
  rw [stratumToPairsAux_succ]
  have hlt : (f ⟨2 * q + 1, by omega⟩ : ℕ) < (f ⟨2 * q + 2, by omega⟩ : ℕ) :=
    hf (show (⟨2 * q + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * q + 2, by omega⟩ by
      simp [Fin.lt_def])
  omega

private lemma stratumToPairsAux_strictMono {N m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) {q₁ q₂ : ℕ} (hq₁ : q₁ ≤ m) (hq₂ : q₂ ≤ m) (hlt : q₁ < q₂) :
    stratumToPairsAux f q₁ hq₁ < stratumToPairsAux f q₂ hq₂ := by
  induction q₂ with
  | zero => omega
  | succ q₂ ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact stratumToPairsAux_lt_succ hf hq₂
    · exact lt_trans (ih (by omega) hlt') (stratumToPairsAux_lt_succ hf hq₂)

private lemma stratumToPairsAux_top {N l m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) (halt : altSum (fun k ↦ (f k : ℤ)) = (l : ℤ)) :
    stratumToPairsAux f m le_rfl = l := by
  have hcast : (stratumToPairsAux f m le_rfl : ℤ) = altSum (fun k ↦ (f k : ℤ)) := by
    rw [altSum_odd_eq_first_add_sum_pairs]
    simp only [stratumToPairsAux, Nat.cast_add, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : (f ⟨2 * j + 1, by omega⟩ : ℕ) ≤ (f ⟨2 * j + 2, by omega⟩ : ℕ) :=
      le_of_lt (hf (show (⟨2 * j + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * j + 2, by omega⟩ by
        simp [Fin.lt_def]))
    exact Nat.cast_sub hle
  omega

private lemma stratumToPairsAux_lt_odd_entry {N m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) :
    ∀ r : ℕ, (hr : r < m) →
      stratumToPairsAux f r (by omega) < (f ⟨2 * r + 1, by omega⟩ : ℕ)
  | 0, hr => by
    rw [stratumToPairsAux_zero]
    exact hf (show (0 : Fin (2 * m + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  | r + 1, hr => by
    have ih := stratumToPairsAux_lt_odd_entry hf r (by omega)
    have h12 : (f ⟨2 * r + 1, by omega⟩ : ℕ) < (f ⟨2 * r + 2, by omega⟩ : ℕ) :=
      hf (show (⟨2 * r + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * r + 2, by omega⟩ by
        simp [Fin.lt_def])
    have h23 : (f ⟨2 * r + 2, by omega⟩ : ℕ) < (f ⟨2 * (r + 1) + 1, by omega⟩ : ℕ) :=
      hf (show (⟨2 * r + 2, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * (r + 1) + 1, by omega⟩ by
        simp [Fin.lt_def]; omega)
    rw [stratumToPairsAux_succ f (by omega)]
    omega

private def pairsToStratumVal {N l m : ℕ} (a : Fin m → Fin l) (b : Fin m → Fin (N - 1 - l))
    (i : Fin (2 * m + 1)) : ℕ :=
  let aExt : Fin (m + 1) → ℕ := Fin.snoc (fun r ↦ (a r : ℕ)) l
  aExt ⟨(i : ℕ) / 2, by omega⟩ +
    if h : 0 < (i : ℕ) then (b ⟨((i : ℕ) - 1) / 2, by omega⟩ : ℕ) + 1 else 0

private lemma pairsToStratumVal_lt {N l m : ℕ} (hl : l < N) (a : Fin m → Fin l)
    (b : Fin m → Fin (N - 1 - l)) (i : Fin (2 * m + 1)) :
    pairsToStratumVal a b i < N := by
  dsimp only [pairsToStratumVal]
  have ha :
      (Fin.snoc (fun r ↦ (a r : ℕ)) l : Fin (m + 1) → ℕ) ⟨(i : ℕ) / 2, by omega⟩ ≤ l := by
    rcases eq_or_lt_of_le (show (i : ℕ) / 2 ≤ m by omega) with heq | hlt
    · have hlast : (⟨(i : ℕ) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
      rw [hlast, Fin.snoc_last]
    · have hcs : (⟨(i : ℕ) / 2, by omega⟩ : Fin (m + 1)) = (⟨(i : ℕ) / 2, hlt⟩ : Fin m).castSucc :=
        rfl
      rw [hcs, Fin.snoc_castSucc]
      exact le_of_lt (a ⟨(i : ℕ) / 2, hlt⟩).isLt
  split_ifs with h
  · have hb := (b ⟨((i : ℕ) - 1) / 2, by omega⟩).isLt
    omega
  · omega

private lemma aExt_strictMono {l m : ℕ} {a : Fin m → Fin l} (ha : StrictMono a) :
    StrictMono (Fin.snoc (fun r ↦ (a r : ℕ)) l : Fin (m + 1) → ℕ) := by
  intro i j hij
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
  · have hjl : j = Fin.last m := Fin.ext hj
    have hi_lt : (i : ℕ) < m := by omega
    have hics : i = (⟨(i : ℕ), hi_lt⟩ : Fin m).castSucc := rfl
    rw [hjl, Fin.snoc_last, hics, Fin.snoc_castSucc]
    exact (a ⟨(i : ℕ), hi_lt⟩).isLt
  · have hi_lt : (i : ℕ) < m := lt_trans hij hj
    have hics : i = (⟨(i : ℕ), hi_lt⟩ : Fin m).castSucc := rfl
    have hjcs : j = (⟨(j : ℕ), hj⟩ : Fin m).castSucc := rfl
    rw [hics, hjcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact ha (by rw [Fin.lt_def] at hij ⊢; exact hij)

private def stratumToBVal {N m : ℕ} (f : Fin (2 * m + 1) → Fin N) (r : Fin m) : ℕ :=
  (f ⟨2 * r + 1, by omega⟩ : ℕ) - stratumToPairsAux f r (le_of_lt r.isLt) - 1

private lemma stratumToBVal_strictMono {N m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) : StrictMono (stratumToBVal f) := by
  rcases m with _ | m
  · exact Subsingleton.strictMono _
  · rw [Fin.strictMono_iff_lt_succ]
    intro r
    simp only [stratumToBVal, Fin.val_castSucc, Fin.val_succ]
    have hlt := stratumToPairsAux_lt_odd_entry hf r (by omega)
    have hstep := stratumToPairsAux_succ f (q := r) (by omega)
    have h12 : (f ⟨2 * r + 1, by omega⟩ : ℕ) < (f ⟨2 * r + 2, by omega⟩ : ℕ) :=
      hf (show (⟨2 * r + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) < ⟨2 * r + 2, by omega⟩ by
        simp [Fin.lt_def])
    have h23 : (f ⟨2 * r + 2, by omega⟩ : ℕ) < (f ⟨2 * ((r : ℕ) + 1) + 1, by omega⟩ : ℕ) :=
      hf (show (⟨2 * r + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) <
          ⟨2 * ((r : ℕ) + 1) + 1, by omega⟩ by simp [Fin.lt_def]; omega)
    omega

private lemma stratumToBVal_lt {N l m : ℕ} {f : Fin (2 * m + 1) → Fin N}
    (hf : StrictMono f) (htop : stratumToPairsAux f m le_rfl = l) (r : Fin m) :
    stratumToBVal f r < N - 1 - l := by
  have hr_lt := r.isLt
  have hle : stratumToBVal f r ≤ stratumToBVal f ⟨m - 1, by omega⟩ :=
    (stratumToBVal_strictMono hf).monotone (by simp only [Fin.le_def]; omega)
  dsimp only [stratumToBVal] at hle ⊢
  have hodd := stratumToPairsAux_lt_odd_entry hf (m - 1) (by omega)
  have hm : stratumToPairsAux f m le_rfl =
      stratumToPairsAux f (m - 1) (by omega) +
        ((f ⟨2 * (m - 1) + 2, by omega⟩ : ℕ) - (f ⟨2 * (m - 1) + 1, by omega⟩ : ℕ)) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using
      stratumToPairsAux_succ f (q := m - 1) (by omega)
  have hlast := (f ⟨2 * (m - 1) + 2, by omega⟩).isLt
  omega

private def simplexStratumOddSuccEquiv {N l m : ℕ} (hl : l < N) :
    {f // f ∈ simplexStratum N (2 * m + 1) (l : ℤ)} ≃
      {a // a ∈ simplexDomain l m} × {b // b ∈ simplexDomain (N - 1 - l) m} where
  toFun := fun ⟨f, hf⟩ ↦
    have hf_mono : StrictMono f := (mem_simplexStratum_iff.mp hf).1
    have htop : stratumToPairsAux f m le_rfl = l :=
      stratumToPairsAux_top hf_mono (mem_simplexStratum_iff.mp hf).2
    (⟨fun r ↦ ⟨stratumToPairsAux f r (le_of_lt r.isLt),
        htop ▸ stratumToPairsAux_strictMono hf_mono (le_of_lt r.isLt) le_rfl r.isLt⟩,
      mem_simplexDomain_iff.mpr fun r₁ r₂ hr ↦
        stratumToPairsAux_strictMono hf_mono (le_of_lt r₁.isLt) (le_of_lt r₂.isLt) hr⟩,
     ⟨fun r ↦ ⟨stratumToBVal f r, stratumToBVal_lt hf_mono htop r⟩,
      mem_simplexDomain_iff.mpr fun _ _ hr ↦ stratumToBVal_strictMono hf_mono hr⟩)
  invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    ⟨fun i ↦ ⟨pairsToStratumVal a b i, pairsToStratumVal_lt hl a b i⟩, by
      rw [mem_simplexDomain_iff] at ha hb
      have ha_ext := aExt_strictMono ha
      have hf_mono :
          StrictMono (fun i : Fin (2 * m + 1) ↦
            (⟨pairsToStratumVal a b i, pairsToStratumVal_lt hl a b i⟩ : Fin N)) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, pairsToStratumVal]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0]
        · have hp₁ : 0 < (i : ℕ) := by omega
          have hp₂ : 0 < (i : ℕ) + 1 := by omega
          by_cases hmod : (i : ℕ) % 2 = 1
          · have hdiv : ((i : ℕ) + 1 - 1) / 2 = ((i : ℕ) - 1) / 2 := by omega
            have ha_lt := ha_ext (a := ⟨(i : ℕ) / 2, by omega⟩)
              (b := ⟨((i : ℕ) + 1) / 2, by omega⟩) (by rw [Fin.lt_def]; dsimp; omega)
            simp only [hp₁, hp₂, ↓reduceDIte, hdiv]; omega
          · have hadiv : ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 := by omega
            have hb_lt := hb (a := ⟨((i : ℕ) - 1) / 2, by omega⟩)
              (b := ⟨((i : ℕ) + 1 - 1) / 2, by omega⟩) (by rw [Fin.lt_def]; dsimp; omega)
            simp only [hp₁, hp₂, ↓reduceDIte, hadiv]; omega
      refine mem_simplexStratum_iff.mpr ⟨hf_mono, ?_⟩
      rw [altSum_odd_eq_first_add_sum_pairs]
      have htel : ∀ q : ℕ, (hq : q ≤ m) →
          ((pairsToStratumVal a b 0 : ℤ) +
            ∑ j : Fin q, ((pairsToStratumVal a b ⟨2 * j + 2, by omega⟩ : ℤ) -
              (pairsToStratumVal a b ⟨2 * j + 1, by omega⟩ : ℤ))) =
            ((Fin.snoc (fun r ↦ (a r : ℕ)) l : Fin (m + 1) → ℕ)
              ⟨q, Nat.lt_succ_of_le hq⟩ : ℤ) := by
        intro q hq
        induction q with
        | zero => simp [pairsToStratumVal]
        | succ q ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← add_assoc, ih (by omega)]
          simp only [pairsToStratumVal, show 0 < 2 * q + 2 by omega, show 0 < 2 * q + 1 by omega,
            ↓reduceDIte, show (2 * q + 2) / 2 = q + 1 by omega,
            show (2 * q + 2 - 1) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega,
            show (2 * q + 1 - 1) / 2 = q by omega]
          push_cast; ring
      rw [htel m le_rfl]
      change (((Fin.snoc (fun r ↦ (a r : ℕ)) l : Fin (m + 1) → ℕ) (Fin.last m)) : ℤ) = (l : ℤ)
      rw [Fin.snoc_last]⟩
  left_inv := by
    rintro ⟨f, hf⟩
    have hf_mono : StrictMono f := (mem_simplexStratum_iff.mp hf).1
    have htop := stratumToPairsAux_top hf_mono (mem_simplexStratum_iff.mp hf).2
    ext i
    simp only [pairsToStratumVal, stratumToBVal]
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      simp only [Fin.val_zero, Nat.zero_div, lt_irrefl, ↓reduceDIte, add_zero]
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have h0 := stratumToPairsAux_zero f
        change l = (f 0 : ℕ); omega
      · rw [show (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, hm_pos⟩ : Fin m).castSucc from rfl,
          Fin.snoc_castSucc, stratumToPairsAux_zero]
    · have hpos : 0 < (i : ℕ) := by omega
      simp only [hpos, ↓reduceDIte]
      have hr : ((i : ℕ) - 1) / 2 < m := by omega
      have hodd_lt := stratumToPairsAux_lt_odd_entry hf_mono (((i : ℕ) - 1) / 2) hr
      by_cases hmod : (i : ℕ) % 2 = 1
      · have hi_eq : (i : ℕ) = 2 * (((i : ℕ) - 1) / 2) + 1 := by omega
        have hcs : (⟨(i : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
            (⟨((i : ℕ) - 1) / 2, hr⟩ : Fin m).castSucc := by ext; dsimp; omega
        rw [hcs, Fin.snoc_castSucc]; dsimp only
        have hfeq : (f ⟨2 * (((i : ℕ) - 1) / 2) + 1, by omega⟩ : ℕ) = (f i : ℕ) := by
          congr 2; exact Fin.ext hi_eq.symm
        omega
      · have hi_eq : (i : ℕ) = 2 * (((i : ℕ) - 1) / 2) + 2 := by omega
        have hdiv : (i : ℕ) / 2 = ((i : ℕ) - 1) / 2 + 1 := by omega
        have hstep := stratumToPairsAux_succ f (q := ((i : ℕ) - 1) / 2) (by omega)
        have h12 : (f ⟨2 * (((i : ℕ) - 1) / 2) + 1, by omega⟩ : ℕ) <
            (f ⟨2 * (((i : ℕ) - 1) / 2) + 2, by omega⟩ : ℕ) :=
          hf_mono (show (⟨2 * (((i : ℕ) - 1) / 2) + 1, by omega⟩ : Fin (2 * m + 1)) <
              ⟨2 * (((i : ℕ) - 1) / 2) + 2, by omega⟩ by simp [Fin.lt_def])
        have ha_val :
            (Fin.snoc (fun q : Fin m ↦ stratumToPairsAux f q (le_of_lt q.isLt)) l :
                Fin (m + 1) → ℕ) ⟨(i : ℕ) / 2, by omega⟩ =
              stratumToPairsAux f (((i : ℕ) - 1) / 2 + 1) (by omega) := by
          rcases eq_or_lt_of_le (show ((i : ℕ) - 1) / 2 + 1 ≤ m by omega) with hrm | hrm
          · rw [show (⟨(i : ℕ) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m by ext; simp [hdiv, hrm],
              Fin.snoc_last]
            simpa [hrm] using htop.symm
          · rw [show (⟨(i : ℕ) / 2, by omega⟩ : Fin (m + 1)) =
                (⟨((i : ℕ) - 1) / 2 + 1, hrm⟩ : Fin m).castSucc by ext; exact hdiv,
              Fin.snoc_castSucc]
        rw [ha_val]
        have hfeq : (f ⟨2 * (((i : ℕ) - 1) / 2) + 2, by omega⟩ : ℕ) = (f i : ℕ) := by
          congr 2; exact Fin.ext hi_eq.symm
        omega
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let g : Fin (2 * m + 1) → Fin N :=
      fun i ↦ ⟨pairsToStratumVal a b i, pairsToStratumVal_lt hl a b i⟩
    have haux_eq :
        ∀ q : ℕ, (hq : q < m) → stratumToPairsAux g q (le_of_lt hq) = (a ⟨q, hq⟩ : ℕ) := by
      intro q hq
      induction q with
      | zero =>
        rw [stratumToPairsAux_zero]
        simp only [g, pairsToStratumVal, Fin.val_zero, Nat.zero_div, lt_irrefl, ↓reduceDIte,
          add_zero]
        rw [show (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, hq⟩ : Fin m).castSucc from rfl,
          Fin.snoc_castSucc]
      | succ q ih =>
        rw [stratumToPairsAux_succ g (by omega), ih (by omega)]
        simp only [g, pairsToStratumVal, show 0 < 2 * q + 2 by omega, show 0 < 2 * q + 1 by omega,
          ↓reduceDIte, show (2 * q + 2) / 2 = q + 1 by omega,
          show (2 * q + 2 - 1) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega,
          show (2 * q + 1 - 1) / 2 = q by omega]
        rw [show (⟨q + 1, by omega⟩ : Fin (m + 1)) = (⟨q + 1, hq⟩ : Fin m).castSucc from rfl,
          show (⟨q, by omega⟩ : Fin (m + 1)) = (⟨q, by omega⟩ : Fin m).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
        have hal : (a ⟨q, by omega⟩ : ℕ) < (a ⟨q + 1, hq⟩ : ℕ) :=
          (mem_simplexDomain_iff.mp ha) (by rw [Fin.lt_def]; dsimp; omega)
        omega
    refine Prod.ext (Subtype.ext (funext fun r ↦ Fin.ext (haux_eq r r.isLt)))
      (Subtype.ext (funext fun r ↦ Fin.ext ?_))
    change (g ⟨2 * r + 1, by omega⟩ : ℕ) - stratumToPairsAux g r (le_of_lt r.isLt) - 1 =
      (b r : ℕ)
    rw [haux_eq r r.isLt]
    simp only [g, pairsToStratumVal, show 0 < 2 * (r : ℕ) + 1 by omega, ↓reduceDIte,
      show (2 * (r : ℕ) + 1) / 2 = r by omega, show (2 * (r : ℕ) + 1 - 1) / 2 = r by omega,
      Fin.eta]
    rw [show (⟨(r : ℕ), by omega⟩ : Fin (m + 1)) = r.castSucc from rfl, Fin.snoc_castSucc]
    omega

/-- Exact stars-and-bars cardinality of odd-dimensional strata: for `l < N` and `1 ≤ k`,
`(simplexStratum N (2 * k - 1) (l : ℤ)).card = l.choose (k - 1) * (N - 1 - l).choose (k - 1)`. -/
theorem card_simplexStratum_odd {N l k : ℕ} (hl : l < N) (hk : 1 ≤ k) :
    (simplexStratum N (2 * k - 1) (l : ℤ)).card =
      l.choose (k - 1) * (N - 1 - l).choose (k - 1) := by
  have hd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hd, ← Fintype.card_coe, Fintype.card_congr (simplexStratumOddSuccEquiv hl),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_simplexDomain, card_simplexDomain]


end Papers.arxiv_2112_08257

end
