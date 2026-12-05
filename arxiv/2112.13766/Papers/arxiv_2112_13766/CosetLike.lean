module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Mobius
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import PaperLib.Analysis.Analytic.ExponentialDirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Coset-Like Lattices, Damm–Johnsen Minimal Examples, and Partition Lattices

Formalization of Section 5 and Section 5.1 of Besfort Shala, *"The Probabilistic Zeta Function of
a Finite Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

* Definitions of `StronglyCosetLike`, `WeaklyCosetLike`, and `localSum` (`S(q)`), together with
  `probZeta_eq_sum_localSum`, `stronglyCosetLike_imp_weaklyCosetLike`, and the Dirichlet series
  uniqueness characterization `weaklyCosetLike_iff_forall_localSum_eq_zero`.
* Order-isomorphism invariance (`OrderIso.stronglyCosetLike_iff`, `OrderIso.weaklyCosetLike_iff`).
* Coatom maximality criterion `not_weaklyCosetLike_of_max_joinIrredsBelow`.
* Damm–Johnsen minimal weakly-but-not-strongly coset-like lattices `DammJohnsen1 k` and
  `DammJohnsen2 k`, including explicit formulas for `k = 0`, Case-1 erratum repairs, and sharp
  `4 ∣ k` characterizations.
* Explicit computation of `probZeta` on $\Pi_5$ (`probZeta_finpartition_five`) and complete
  classification of coset-like partition lattices $\Pi_n$ (`stronglyCosetLike_finpartition_iff`,
  `weaklyCosetLike_finpartition_iff`).

## Main declarations

- `StronglyCosetLike`, `WeaklyCosetLike`, `localSum`, `probZeta_eq_sum_localSum`,
  `stronglyCosetLike_imp_weaklyCosetLike`, `weaklyCosetLike_iff_forall_localSum_eq_zero`
- `OrderIso.stronglyCosetLike_iff`, `OrderIso.weaklyCosetLike_iff`,
  `not_weaklyCosetLike_of_max_joinIrredsBelow`
- `DJ1Base`, `DJ2Base`, `AdjoinAtom`, `DammJohnsen1`, `DammJohnsen2`, `card_dammJohnsen1`,
  `card_dammJohnsen2`
- `probZeta_dammJohnsen1_zero`, `weaklyCosetLike_dammJohnsen1_zero`,
  `not_stronglyCosetLike_dammJohnsen1_zero`, `indexJoinIrreds_dammJohnsen1_zero_v3`,
  `indexJoinIrreds_dammJohnsen1_zero_v4`, `probZeta_dammJohnsen2_zero`,
  `weaklyCosetLike_dammJohnsen2_zero`, `not_stronglyCosetLike_dammJohnsen2_zero`,
  `indexJoinIrreds_dammJohnsen2_zero_v4`
- `weaklyCosetLike_dammJohnsen1_iff`, `stronglyCosetLike_dammJohnsen1_iff`,
  `weakly_and_not_strongly_dammJohnsen1_iff`, `weaklyCosetLike_dammJohnsen2_iff`,
  `stronglyCosetLike_dammJohnsen2_iff`, `weakly_and_not_strongly_dammJohnsen2_iff`,
  `not_weaklyCosetLike_dammJohnsen1_two`, `not_weaklyCosetLike_dammJohnsen2_two`,
  `dammJohnsen_weakly_not_strongly_mod_three`
- `probZeta_finpartition_five`, `stronglyCosetLike_finpartition_iff`,
  `weaklyCosetLike_finpartition_iff`

## Source correspondence

- `paper.tex`, Section 5 and Section 5.1 (`lines 193–272`):
  - Eq. `P(\Pi_5, s)` (`paper.tex:197`): `probZeta_finpartition_five`
  - Definition (`paper.tex:201–203`): `StronglyCosetLike`
  - Definition (`paper.tex:207–209`): `WeaklyCosetLike`
  - Local sums (`paper.tex:211`): `localSum`, `probZeta_eq_sum_localSum`,
    `weaklyCosetLike_iff_forall_localSum_eq_zero`
  - Damm–Johnsen examples (`paper.tex:214–235`): `DammJohnsen1`, `DammJohnsen2`
  - Lemma (`paper.tex:238–241`): `not_weaklyCosetLike_of_max_joinIrredsBelow`
  - Proposition (`paper.tex:253–255`): `stronglyCosetLike_finpartition_iff`
  - Theorem (`paper.tex:265–267`): `weaklyCosetLike_finpartition_iff`

## Formalization Notes

- At `paper.tex:222`, Diagram 1 has `[J : J_3] = 4` (`|J_3| = 2`) and `[J : J_4] = 8 / 3`
  (`|J_4| = 3`), whereas the source prints `[J : J_3] = 8 / 3`.
- At `paper.tex:222, 234`, adjoining `k` new atoms to Diagram 1 or Diagram 2 preserves weak
  coset-likeness if and only if `4 ∣ k` (not for every `k % 3 ≠ 1`, e.g. `k = 2` fails).
-/

namespace Papers.arxiv_2112_13766

open Finset

public section

/-! ### 1. Coset-Like Definitions, Local Sums, and Dirichlet Uniqueness -/

section CosetLikeDefs

/-- A finite lattice `L` is **strongly coset-like** if `|J_x|` divides `|J(L)|` for every
nonzero element `x ∈ L \ {⊥}` (Section 5). -/
def StronglyCosetLike (L : Type*) [Lattice L] [OrderBot L] [Fintype L] : Prop :=
  ∀ x : L, x ≠ ⊥ → #(joinIrredsBelow L x) ∣ #(joinIrreds L)

/-- Definitional unfolding of `StronglyCosetLike`. -/
theorem stronglyCosetLike_def (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    StronglyCosetLike L = (∀ x : L, x ≠ ⊥ → #(joinIrredsBelow L x) ∣ #(joinIrreds L)) := by
  rfl

/-- Characterization of `StronglyCosetLike L`. -/
theorem stronglyCosetLike_iff (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    StronglyCosetLike L ↔ ∀ x : L, x ≠ ⊥ → #(joinIrredsBelow L x) ∣ #(joinIrreds L) := by
  exact Iff.rfl

/-- A finite bounded lattice `L` is **weakly coset-like** if its probabilistic zeta function
`probZeta L` is a finite ordinary Dirichlet series `∑_{n=1}^N c_n n^{-s}` with complex
coefficients (Section 5). -/
def WeaklyCosetLike (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℂ), ∀ s : ℂ, probZeta L s = ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-s)

/-- Definitional unfolding of `WeaklyCosetLike`. -/
theorem weaklyCosetLike_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] :
    WeaklyCosetLike L = (∃ (N : ℕ) (c : ℕ → ℂ), ∀ s : ℂ,
      probZeta L s = ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-s)) := by rfl

/-- Characterization of `WeaklyCosetLike L`. -/
theorem weaklyCosetLike_iff (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] :
    WeaklyCosetLike L ↔ ∃ (N : ℕ) (c : ℕ → ℂ), ∀ s : ℂ,
      probZeta L s = ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-s) := by exact Iff.rfl

/-- The local sum `S(q) = ∑_{x ≠ ⊥, [J : J_x] = q} μ(x, ⊤)` at a rational ratio `q : ℚ`
(Section 5). -/
noncomputable def localSum (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (q : ℚ) : ℤ :=
  ∑ x ∈ (Finset.univ.erase (⊥ : L)).filter (fun x ↦ indexJoinIrreds L x = q),
    IncidenceAlgebra.mu ℤ x ⊤

/-- Definitional unfolding of `localSum`. -/
theorem localSum_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (q : ℚ) :
    localSum L q = ∑ x ∈ (Finset.univ.erase (⊥ : L)).filter (fun x ↦ indexJoinIrreds L x = q),
      IncidenceAlgebra.mu ℤ x ⊤ := by rfl

/-- Grouping `probZeta L s` by the rational index ratios `q = [J : J_x]` expresses `P(L, s)` as
`∑_q S(q) q^{-s}` (Section 5). -/
theorem probZeta_eq_sum_localSum (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (s : ℂ) :
    probZeta L s = ∑ q ∈ (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L),
      (localSum L q : ℂ) * (q : ℂ) ^ (-s) := by
  rw [probZeta_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase (⊥ : L))
    (t := (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L)) (g := indexJoinIrreds L)
    (fun _ hx ↦ Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [localSum_def, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

private lemma localSum_eq_zero_of_notMem {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] {q : ℚ}
    (hq : q ∉ (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L)) : localSum L q = 0 := by
  rw [localSum_def, Finset.filter_eq_empty_iff.mpr fun x hx heq ↦
    hq (Finset.mem_image.mpr ⟨x, hx, heq⟩), Finset.sum_empty]

private lemma re_ratCast_cpow_neg (z : ℂ) {q : ℚ} (hq : 0 < q) (t : ℝ) :
    (z * (q : ℂ) ^ (-(t : ℂ))).re = z.re * Real.exp (-Real.log (q : ℝ) * t) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hpow : ((q : ℝ) : ℂ) ^ (-(t : ℂ)) = (((q : ℝ) ^ (-t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hqR.le (-t)]
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, hpow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos hqR,
    show Real.log (q : ℝ) * -t = -Real.log (q : ℝ) * t by ring]

/-- A finite bounded lattice `L` is weakly coset-like if and only if all non-positive-integer
local sums `localSum L q` vanish (Section 5). -/
theorem weaklyCosetLike_iff_forall_localSum_eq_zero {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] :
    WeaklyCosetLike L ↔ ∀ q : ℚ, (¬ ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = q) → localSum L q = 0 := by
  constructor
  · rintro ⟨N, c, hc⟩ q hq_not_nat
    by_cases hq_mem : q ∈ (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L)
    · let Qset := (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L)
      let Mset := (Finset.Icc 1 N).image (Nat.cast : ℕ → ℚ)
      let S := Qset ∪ Mset
      have hS_pos : ∀ r ∈ S, (0 : ℚ) < r := fun r hr ↦ by
        rcases Finset.mem_union.mp hr with hrQ | hrM
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hrQ
          have hx_ne : x ≠ ⊥ := (Finset.mem_erase.mp hx).1
          let _ : Nontrivial L := ⟨⟨x, ⊥, hx_ne⟩⟩; exact indexJoinIrreds_pos hx_ne
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hrM
          exact Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hScard : 0 < #S := Finset.card_pos.mpr ⟨q, Finset.mem_union_left _ hq_mem⟩
      let emb : Fin #S ↪o ℚ := S.orderEmbOfFin rfl
      have hemb_pos (j : Fin #S) : (0 : ℚ) < emb j := hS_pos _ (S.orderEmbOfFin_mem rfl j)
      let M : ℝ := Real.log ((emb ⟨#S - 1, Nat.sub_lt hScard zero_lt_one⟩ : ℚ) : ℝ)
      let lam : ℕ → ℝ := fun j ↦ if hj : j < #S then Real.log ((emb ⟨j, hj⟩ : ℚ) : ℝ)
        else M + ((j - #S + 1 : ℕ) : ℝ)
      have hlam_strict : StrictMono lam := fun i j hij ↦ by
        by_cases hj : j < #S
        · have hi : i < #S := hij.trans hj; simp only [lam, hi, hj, ↓reduceDIte]
          exact Real.log_lt_log (Rat.cast_pos.mpr (hemb_pos ⟨i, hi⟩))
            (Rat.cast_lt.mpr (emb.strictMono (Fin.mk_lt_mk.mpr hij)))
        · by_cases hi : i < #S
          · have hlog_le : Real.log ((emb ⟨i, hi⟩ : ℚ) : ℝ) ≤ M :=
              Real.log_le_log (Rat.cast_pos.mpr (hemb_pos ⟨i, hi⟩))
                (Rat.cast_le.mpr (emb.strictMono.monotone (by change i ≤ #S - 1; omega)))
            have : (0 : ℝ) < ((j - #S + 1 : ℕ) : ℝ) := by positivity
            simp only [lam, hi, hj, ↓reduceDIte]; linarith
          · simp only [lam, hi, hj, ↓reduceDIte]
            have : ((i - #S + 1 : ℕ) : ℝ) < ((j - #S + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
      let cRat : ℚ → ℝ := fun r ↦ ∑ n ∈ Finset.Icc 1 N, if (n : ℚ) = r then (c n).re else 0
      let α : ℕ → ℝ := fun j ↦
        if hj : j < #S then (localSum L (emb ⟨j, hj⟩) : ℝ) - cRat (emb ⟨j, hj⟩) else 0
      have hα_summ : Summable fun j : ℕ ↦ |α j| / |lam j| ^ (0 : ℝ) := by
        simp only [Real.rpow_zero, div_one]
        exact summable_of_ne_finset_zero (s := Finset.range #S) fun j hj ↦ by
          simp [α, Finset.mem_range.not.mp hj]
      have hzero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, PaperLib.Real.expDirichletSeries α lam t = 0 :=
        fun t _ ↦ by
        rw [PaperLib.Real.expDirichletSeries_def, tsum_eq_sum (s := Finset.range #S) fun j hj ↦ by
          simp [α, Finset.mem_range.not.mp hj]]
        have hLHS : ∑ j ∈ Finset.range #S, α j * Real.exp (-lam j * t) =
            ∑ r ∈ S, ((localSum L r : ℝ) - cRat r) * Real.exp (-Real.log (r : ℝ) * t) := by
          refine Finset.sum_bij (fun j hj ↦ emb ⟨j, Finset.mem_range.mp hj⟩)
            (fun j hj ↦ S.orderEmbOfFin_mem rfl ⟨j, Finset.mem_range.mp hj⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val (emb.injective h))
            (fun r hr ↦ by
              obtain ⟨j, hj⟩ : r ∈ Set.range emb := (S.range_orderEmbOfFin rfl).symm ▸ hr
              exact ⟨j.1, Finset.mem_range.mpr j.isLt, hj⟩)
            (fun j hj ↦ by simp [α, lam, Finset.mem_range.mp hj, emb])
        have hsum1 : ∑ r ∈ S, (localSum L r : ℝ) * Real.exp (-Real.log (r : ℝ) * t) =
            (probZeta L (t : ℂ)).re := by
          rw [probZeta_eq_sum_localSum, Complex.re_sum, ← Finset.sum_subset Finset.subset_union_left
            (fun r _ hrQ ↦ by rw [localSum_eq_zero_of_notMem hrQ, Int.cast_zero, zero_mul])]
          refine Finset.sum_congr rfl fun r hrQ ↦ ?_
          rw [re_ratCast_cpow_neg _ (hS_pos r (Finset.subset_union_left hrQ)) t]; norm_cast
        have hsum2 : ∑ r ∈ S, cRat r * Real.exp (-Real.log (r : ℝ) * t) =
            (∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ))).re := by
          rw [Complex.re_sum, ← Finset.sum_subset Finset.subset_union_right (fun r _ hrM ↦ by
            have : cRat r = 0 := Finset.sum_eq_zero fun n hn ↦
              ite_eq_right_iff.mpr fun heq ↦ (hrM (Finset.mem_image.mpr ⟨n, hn, heq⟩)).elim
            rw [this, zero_mul]),
            Finset.sum_image (fun _ _ _ _ hab ↦ Nat.cast_injective hab)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hcRat_n : cRat (n : ℚ) = (c n).re := by
            dsimp only [cRat]
            rw [Finset.sum_eq_single n (fun m _ hm ↦ ite_eq_right_iff.mpr fun heq ↦
              (hm (Nat.cast_injective heq)).elim) (fun hnot ↦ (hnot hn).elim)]; simp
          have hre := re_ratCast_cpow_neg (c n) (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1) t
          rw [show ((n : ℚ) : ℂ) = (n : ℂ) by norm_cast] at hre; rw [hcRat_n, hre]
        simp_rw [sub_mul, Finset.sum_sub_distrib] at hLHS
        rw [hLHS, hsum1, hsum2, hc (t : ℂ), sub_self]
      have hall := PaperLib.Real.eq_zero_of_expDirichletSeries_eq_zero_on_Ioo
        hlam_strict le_rfl hα_summ zero_lt_one hzero
      obtain ⟨j, hj⟩ : q ∈ Set.range emb :=
        (S.range_orderEmbOfFin rfl).symm ▸ Finset.mem_union_left Mset hq_mem
      have hαj := hall j.1; simp only [α, j.isLt, ↓reduceDIte, hj] at hαj
      have hc0 : cRat q = 0 := Finset.sum_eq_zero fun n hn ↦
        ite_eq_right_iff.mpr fun heq ↦ (hq_not_nat ⟨n, (Finset.mem_Icc.mp hn).1, heq⟩).elim
      rwa [hc0, sub_zero, Int.cast_eq_zero] at hαj
    · exact localSum_eq_zero_of_notMem hq_mem
  · intro hzero; refine ⟨#(joinIrreds L), fun n ↦ (localSum L (n : ℚ) : ℂ), fun s ↦ ?_⟩
    rw [probZeta_eq_sum_localSum]
    let Q := (Finset.univ.erase (⊥ : L)).image (indexJoinIrreds L)
    let M := (Finset.Icc 1 #(joinIrreds L)).image (Nat.cast : ℕ → ℚ)
    have hsplit_Q : ∑ q ∈ Q, (localSum L q : ℂ) * (q : ℂ) ^ (-s) =
        ∑ q ∈ Q ∩ M, (localSum L q : ℂ) * (q : ℂ) ^ (-s) := by
      refine (Finset.sum_subset Finset.inter_subset_left fun q hqQ hqI ↦ ?_).symm
      have hnot : ¬ ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = q := by
        rintro ⟨n, hn1, rfl⟩; obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp hqQ
        have hJx := card_joinIrredsBelow_pos (Finset.mem_erase.mp hx).1
        have hmul : n * #(joinIrredsBelow L x) = #(joinIrreds L) := by
          exact_mod_cast (by rw [← hx_eq, indexJoinIrreds_def,
            div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hJx.ne')] :
            (n : ℚ) * (#(joinIrredsBelow L x) : ℚ) = (#(joinIrreds L) : ℚ))
        exact hqI (Finset.mem_inter.mpr ⟨hqQ, Finset.mem_image.mpr
          ⟨n, Finset.mem_Icc.mpr ⟨hn1, hmul ▸ Nat.le_mul_of_pos_right n hJx⟩, rfl⟩⟩)
      rw [hzero q hnot, Int.cast_zero, zero_mul]
    have hsplit_M : ∑ q ∈ Q ∩ M, (localSum L q : ℂ) * (q : ℂ) ^ (-s) =
        ∑ q ∈ M, (localSum L q : ℂ) * (q : ℂ) ^ (-s) :=
      Finset.sum_subset Finset.inter_subset_right fun q hqM hqI ↦ by
        rw [localSum_eq_zero_of_notMem (fun hq ↦ hqI (Finset.mem_inter.mpr ⟨hq, hqM⟩)),
          Int.cast_zero, zero_mul]
    rw [hsplit_Q, hsplit_M, Finset.sum_image (fun _ _ _ _ hab ↦ Nat.cast_injective hab)]; simp

/-- Every strongly coset-like finite lattice is weakly coset-like (Section 5). -/
theorem stronglyCosetLike_imp_weaklyCosetLike {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (h : StronglyCosetLike L) : WeaklyCosetLike L := by
  rw [weaklyCosetLike_iff_forall_localSum_eq_zero]; intro q hnot
  refine localSum_eq_zero_of_notMem fun hq ↦ hnot ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq; have hx_ne := (Finset.mem_erase.mp hx).1
  let _ : Nontrivial L := ⟨⟨x, ⊥, hx_ne⟩⟩; obtain ⟨k, hk⟩ := h x hx_ne
  have hJx := card_joinIrredsBelow_pos hx_ne
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦
    (card_joinIrreds_pos L).ne' (by rw [hk, h0, mul_zero])
  exact ⟨k, hk1, by rw [indexJoinIrreds_def, hk, Nat.cast_mul]
                    field_simp [Nat.cast_ne_zero.mpr hJx.ne']⟩

private lemma OrderIso.card_joinIrreds_eq {L₁ L₂ : Type*} [Lattice L₁] [Fintype L₁]
    [Lattice L₂] [Fintype L₂] (e : L₁ ≃o L₂) : #(joinIrreds L₁) = #(joinIrreds L₂) :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun _ hx ↦ mem_joinIrreds.mpr (e.supIrred_iff.mpr (mem_joinIrreds.mp hx)))
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, mem_joinIrreds.mpr (e.symm.supIrred_iff.mpr (mem_joinIrreds.mp hy)),
      e.apply_symm_apply y⟩)

private lemma OrderIso.card_joinIrredsBelow_eq {L₁ L₂ : Type*} [Lattice L₁] [Fintype L₁]
    [Lattice L₂] [Fintype L₂] (e : L₁ ≃o L₂) (x : L₁) :
    #(joinIrredsBelow L₁ x) = #(joinIrredsBelow L₂ (e x)) :=
  Finset.card_bij (fun j _ ↦ e j) (fun _ hj ↦ let ⟨h1, h2⟩ := mem_joinIrredsBelow.mp hj
    mem_joinIrredsBelow.mpr ⟨e.supIrred_iff.mpr h1, e.monotone h2⟩) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ let ⟨h1, h2⟩ := mem_joinIrredsBelow.mp hy; ⟨e.symm y, mem_joinIrredsBelow.mpr
      ⟨e.symm.supIrred_iff.mpr h1, e.symm_apply_le.mpr h2⟩, e.apply_symm_apply y⟩)

/-- Order isomorphisms preserve strong coset-likeness. -/
theorem OrderIso.stronglyCosetLike_iff {L₁ L₂ : Type*} [Lattice L₁] [OrderBot L₁] [Fintype L₁]
    [Lattice L₂] [OrderBot L₂] [Fintype L₂] (e : L₁ ≃o L₂) :
    StronglyCosetLike L₁ ↔ StronglyCosetLike L₂ := by
  rw [stronglyCosetLike_def L₁, stronglyCosetLike_def L₂]; refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hdiv := h (e.symm y) (fun h0 ↦ hy (e.symm.injective (h0.trans e.symm.map_bot.symm)))
    rwa [OrderIso.card_joinIrredsBelow_eq e (e.symm y), e.apply_symm_apply,
      OrderIso.card_joinIrreds_eq e] at hdiv
  · have hdiv := h (e x) (fun h0 ↦ hx (e.injective (h0.trans e.map_bot.symm)))
    rwa [← OrderIso.card_joinIrredsBelow_eq e x, ← OrderIso.card_joinIrreds_eq e] at hdiv

/-- Order isomorphisms preserve weak coset-likeness. -/
theorem OrderIso.weaklyCosetLike_iff {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Fintype L₁]
    [LocallyFiniteOrder L₁] [DecidableEq L₁] [Lattice L₂] [BoundedOrder L₂] [Fintype L₂]
    [LocallyFiniteOrder L₂] [DecidableEq L₂] (e : L₁ ≃o L₂) :
    WeaklyCosetLike L₁ ↔ WeaklyCosetLike L₂ := by
  rw [weaklyCosetLike_def L₁, weaklyCosetLike_def L₂]
  exact exists₂_congr fun N c ↦ forall_congr' fun s ↦ by rw [OrderIso.probZeta_eq e s]

end CosetLikeDefs

/-! ### 2. Coatom Maximality Criterion -/

section MaximalityLemma

/-- If a proper nonzero element `x` maximizes `|J_x|` among all proper nonzero elements and
`|J_x|` does not divide `|J(L)|`, then `L` is not weakly coset-like (Section 5). -/
theorem not_weaklyCosetLike_of_max_joinIrredsBelow {L : Type*} [Lattice L] [BoundedOrder L]
    [Nontrivial L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L]
    {x : L} (hx_bot : x ≠ ⊥) (hx_top : x ≠ ⊤)
    (hmax : ∀ y : L, y ≠ ⊥ → y ≠ ⊤ → #(joinIrredsBelow L y) ≤ #(joinIrredsBelow L x))
    (hdvd : ¬ #(joinIrredsBelow L x) ∣ #(joinIrreds L)) : ¬ WeaklyCosetLike L := by
  have hcoatom : ∀ y : L, y ≠ ⊥ → y ≠ ⊤ →
      #(joinIrredsBelow L x) ≤ #(joinIrredsBelow L y) → IsCoatom y := fun y _ hy_top hle ↦
    ⟨hy_top, fun z hyz ↦ by
      by_contra hz_top
      have hsub : joinIrredsBelow L y ⊆ joinIrredsBelow L z := fun j hj ↦
        let ⟨h1, h2⟩ := mem_joinIrredsBelow.mp hj; mem_joinIrredsBelow.mpr ⟨h1, h2.trans hyz.le⟩
      have hset := Finset.eq_of_subset_of_card_le hsub
        ((hmax z (bot_le.trans_lt hyz).ne' hz_top).trans hle)
      exact hyz.ne (by rw [← sup_joinIrredsBelow y, ← sup_joinIrredsBelow z, hset])⟩
  have hx_coatom : IsCoatom x := hcoatom x hx_bot hx_top le_rfl
  have hq_not_nat : ¬ ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = indexJoinIrreds L x := by
    rintro ⟨n, _, hn⟩; have hJx := card_joinIrredsBelow_pos hx_bot
    have hmul : n * #(joinIrredsBelow L x) = #(joinIrreds L) := by
      exact_mod_cast (by rw [hn, indexJoinIrreds_def,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hJx.ne')] :
        (n : ℚ) * (#(joinIrredsBelow L x) : ℚ) = (#(joinIrreds L) : ℚ))
    exact hdvd ⟨n, by rw [← hmul, mul_comm]⟩
  let F := (Finset.univ.erase (⊥ : L)).filter (fun y ↦ indexJoinIrreds L y = indexJoinIrreds L x)
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx_bot, Finset.mem_univ _⟩, rfl⟩
  have hmu : ∀ y ∈ F, IncidenceAlgebra.mu ℤ y ⊤ = (-1 : ℤ) := fun y hy ↦ by
    by_cases hyx : y = x
    · subst hyx; exact mu_top_of_isCoatom hx_coatom
    · have hy_bot : y ≠ ⊥ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
      have hJ : (0 : ℚ) < #(joinIrreds L) := Nat.cast_pos.mpr (card_joinIrreds_pos L)
      have hJy : (0 : ℚ) < #(joinIrredsBelow L y) :=
        Nat.cast_pos.mpr (card_joinIrredsBelow_pos hy_bot)
      have hJx : (0 : ℚ) < #(joinIrredsBelow L x) :=
        Nat.cast_pos.mpr (card_joinIrredsBelow_pos hx_bot)
      have hy_idx := (Finset.mem_filter.mp hy).2
      rw [indexJoinIrreds_def, indexJoinIrreds_def] at hy_idx
      have hcard_eq : #(joinIrredsBelow L y) = #(joinIrredsBelow L x) := by
        exact_mod_cast (mul_left_cancel₀ hJ.ne' ((div_eq_div_iff hJy.ne' hJx.ne').mp hy_idx)).symm
      have hy_top : y ≠ ⊤ := by
        rintro rfl; rw [joinIrredsBelow_top] at hcard_eq; exact hdvd (hcard_eq ▸ dvd_refl _)
      exact mu_top_of_isCoatom (hcoatom y hy_bot hy_top hcard_eq.ge)
  intro hw; have hzero := (weaklyCosetLike_iff_forall_localSum_eq_zero.mp hw) _ hq_not_nat
  rw [localSum_def, show ∑ y ∈ F, IncidenceAlgebra.mu ℤ y ⊤ = -(#F : ℤ) by
    rw [Finset.sum_congr rfl hmu, Finset.sum_const, nsmul_eq_mul]; ring,
    neg_eq_zero, Int.natCast_eq_zero] at hzero
  exact (Finset.card_pos.mpr ⟨x, hxF⟩).ne' hzero

end MaximalityLemma

/-! ### 3. Damm–Johnsen Minimal Examples and `k`-Atom Families -/

section DammJohnsen

/-- Base 10-element lattice of Damm–Johnsen Diagram 1. -/
inductive DJ1Base : Type | bot | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | top deriving DecidableEq
/-- Canonical `Fintype` instance on `DJ1Base`. -/
instance instFintypeDJ1Base : Fintype DJ1Base :=
  ⟨⟨([.bot, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .top] : List DJ1Base), by decide⟩,
    fun x ↦ by cases x <;> simp⟩
/-- Order relation on `DJ1Base`. -/
def DJ1Base.le : DJ1Base → DJ1Base → Bool
  | .bot, _ | _, .top | .v1, .v1 | .v8, .v8 | .v6, .v6 | .v7, .v7 => true
  | .v2, .v2 | .v2, .v3 | .v2, .v4 | .v2, .v8 | .v3, .v3 | .v3, .v4 | .v3, .v8 => true
  | .v4, .v4 | .v4, .v8 | .v5, .v5 | .v5, .v6 | .v5, .v7 => true
  | _, _ => false
/-- Binary join on `DJ1Base`. -/
def DJ1Base.sup (a b : DJ1Base) : DJ1Base := if a.le b then b else if b.le a then a else .top
/-- Binary meet on `DJ1Base`. -/
def DJ1Base.inf (a b : DJ1Base) : DJ1Base :=
  if a.le b then a else if b.le a then b
  else match a, b with | .v6, .v7 | .v7, .v6 => .v5 | _, _ => .bot
/-- Lattice structure on `DJ1Base`. -/
instance instLatticeDJ1Base : Lattice DJ1Base :=
  { le := fun a b ↦ a.le b = true, le_refl := by decide,
    le_trans := by intro a; cases a <;> decide, le_antisymm := by decide,
    sup := DJ1Base.sup, le_sup_left := by decide, le_sup_right := by decide,
    sup_le := by intro a; cases a <;> decide, inf := DJ1Base.inf,
    inf_le_left := by decide, inf_le_right := by decide, le_inf := by intro a; cases a <;> decide }
/-- Decidability of `≤` on `DJ1Base`. -/
instance instDecidableLEDJ1Base : DecidableRel ((· ≤ ·) : DJ1Base → DJ1Base → Prop) :=
  fun a b ↦ Bool.decEq (a.le b) true
/-- Decidability of `<` on `DJ1Base`. -/
instance instDecidableLTDJ1Base : DecidableRel ((· < ·) : DJ1Base → DJ1Base → Prop) :=
  fun a b ↦ decidable_of_iff (a.le b = true ∧ ¬ b.le a = true) Iff.rfl
/-- Bounded order structure on `DJ1Base`. -/
instance instBoundedOrderDJ1Base : BoundedOrder DJ1Base :=
  { bot := .bot, top := .top, bot_le := by decide, le_top := by decide }
/-- Locally finite order instance on `DJ1Base`. -/
instance instLocallyFiniteOrderDJ1Base : LocallyFiniteOrder DJ1Base := Fintype.toLocallyFiniteOrder
/-- `DJ1Base` has distinct bottom and top elements. -/
instance instNontrivialDJ1Base : Nontrivial DJ1Base := ⟨⟨.bot, .top, by decide⟩⟩

/-- Base 11-element lattice of Damm–Johnsen Diagram 2. -/
inductive DJ2Base : Type | bot | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | top
  deriving DecidableEq
/-- Canonical `Fintype` instance on `DJ2Base`. -/
instance instFintypeDJ2Base : Fintype DJ2Base :=
  ⟨⟨([.bot, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .top] : List DJ2Base), by decide⟩,
    fun x ↦ by cases x <;> simp⟩
/-- Order relation on `DJ2Base`. -/
def DJ2Base.le : DJ2Base → DJ2Base → Bool
  | .bot, _ | _, .top => true
  | .v1, .v1 | .v1, .v2 | .v1, .v4 | .v1, .v5 | .v1, .v6 | .v1, .v7 | .v1, .v8 | .v1, .v9 => true
  | .v2, .v2 | .v2, .v4 | .v2, .v5 | .v2, .v6 | .v2, .v7 | .v2, .v8 | .v2, .v9 => true
  | .v3, .v3 | .v3, .v4 | .v3, .v5 | .v3, .v6 | .v3, .v7 => true
  | .v4, .v4 | .v4, .v5 | .v4, .v6 | .v4, .v7 => true
  | .v5, .v5 | .v6, .v6 | .v7, .v7 | .v8, .v8 | .v9, .v9 => true
  | _, _ => false
/-- Binary join on `DJ2Base`. -/
def DJ2Base.sup (a b : DJ2Base) : DJ2Base :=
  if a.le b then b else if b.le a then a
  else match a, b with | .v1, .v3 | .v3, .v1 | .v2, .v3 | .v3, .v2 => .v4 | _, _ => .top
/-- Binary meet on `DJ2Base`. -/
def DJ2Base.inf (a b : DJ2Base) : DJ2Base :=
  if a.le b then a else if b.le a then b
  else match a, b with
    | .v5, .v6 | .v6, .v5 | .v5, .v7 | .v7, .v5 | .v6, .v7 | .v7, .v6 => .v4
    | .v3, _ | _, .v3 => .bot | _, _ => .v2
/-- Lattice structure on `DJ2Base`. -/
instance instLatticeDJ2Base : Lattice DJ2Base :=
  { le := fun a b ↦ a.le b = true, le_refl := by decide,
    le_trans := by intro a; cases a <;> decide, le_antisymm := by decide,
    sup := DJ2Base.sup, le_sup_left := by decide, le_sup_right := by decide,
    sup_le := by intro a; cases a <;> decide, inf := DJ2Base.inf,
    inf_le_left := by decide, inf_le_right := by decide, le_inf := by intro a; cases a <;> decide }
/-- Decidability of `≤` on `DJ2Base`. -/
instance instDecidableLEDJ2Base : DecidableRel ((· ≤ ·) : DJ2Base → DJ2Base → Prop) :=
  fun a b ↦ Bool.decEq (a.le b) true
/-- Decidability of `<` on `DJ2Base`. -/
instance instDecidableLTDJ2Base : DecidableRel ((· < ·) : DJ2Base → DJ2Base → Prop) :=
  fun a b ↦ decidable_of_iff (a.le b = true ∧ ¬ b.le a = true) Iff.rfl
/-- Bounded order structure on `DJ2Base`. -/
instance instBoundedOrderDJ2Base : BoundedOrder DJ2Base :=
  { bot := .bot, top := .top, bot_le := by decide, le_top := by decide }
/-- Locally finite order instance on `DJ2Base`. -/
instance instLocallyFiniteOrderDJ2Base : LocallyFiniteOrder DJ2Base := Fintype.toLocallyFiniteOrder
/-- `DJ2Base` has distinct bottom and top elements. -/
instance instNontrivialDJ2Base : Nontrivial DJ2Base := ⟨⟨.bot, .top, by decide⟩⟩

/-- Result of adjoining `k` isolated atoms (`⊥ ⋖ extra i ⋖ ⊤`) to a bounded lattice `B`. -/
inductive AdjoinAtom (B : Type*) (k : ℕ) : Type _ | base (b : B) | extra (i : Fin k)
  deriving DecidableEq
/-- Canonical `Fintype` instance on `AdjoinAtom B k`. -/
instance instFintypeAdjoinAtom (B : Type*) [Fintype B] (k : ℕ) : Fintype (AdjoinAtom B k) :=
  Fintype.ofEquiv (B ⊕ Fin k)
    { toFun := fun | .inl b => .base b | .inr i => .extra i
      invFun := fun | .base b => .inl b | .extra i => .inr i
      left_inv := by rintro (b | i) <;> rfl, right_inv := by rintro (b | i) <;> rfl }
private def adjoinSumEquiv (B : Type*) (k : ℕ) : AdjoinAtom B k ≃ B ⊕ Fin k where
  toFun | .base b => .inl b | .extra i => .inr i
  invFun | .inl b => .base b | .inr i => .extra i
  left_inv := by rintro (b | i) <;> rfl
  right_inv := by rintro (b | i) <;> rfl
private lemma card_adjoinAtom (B : Type*) [Fintype B] (k : ℕ) :
    Fintype.card (AdjoinAtom B k) = Fintype.card B + k := by
  rw [Fintype.card_congr (adjoinSumEquiv B k), Fintype.card_sum, Fintype.card_fin]
/-- Order relation on `AdjoinAtom B k`. -/
def AdjoinAtom.le {B : Type*} [LE B] [BoundedOrder B] {k : ℕ} :
    AdjoinAtom B k → AdjoinAtom B k → Prop
  | .base a, .base b => a ≤ b | .base a, .extra _ => a = ⊥
  | .extra _, .base b => b = ⊤ | .extra i, .extra j => i = j
/-- Binary join on `AdjoinAtom B k`. -/
def AdjoinAtom.sup {B : Type*} [Lattice B] [BoundedOrder B] [DecidableEq B] {k : ℕ} :
    AdjoinAtom B k → AdjoinAtom B k → AdjoinAtom B k
  | .base a, .base b => .base (a ⊔ b)
  | .base a, .extra i | .extra i, .base a => if a = ⊥ then .extra i else .base ⊤
  | .extra i, .extra j => if i = j then .extra i else .base ⊤
/-- Binary meet on `AdjoinAtom B k`. -/
def AdjoinAtom.inf {B : Type*} [Lattice B] [BoundedOrder B] [DecidableEq B] {k : ℕ} :
    AdjoinAtom B k → AdjoinAtom B k → AdjoinAtom B k
  | .base a, .base b => .base (a ⊓ b)
  | .base a, .extra i | .extra i, .base a => if a = ⊤ then .extra i else .base ⊥
  | .extra i, .extra j => if i = j then .extra i else .base ⊥
/-- Lattice structure on `AdjoinAtom B k`. -/
instance instLatticeAdjoinAtom (B : Type*) [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] (k : ℕ) : Lattice (AdjoinAtom B k) where
  le := AdjoinAtom.le
  le_refl := by rintro (a | i) <;> simp [AdjoinAtom.le]
  le_trans := by
    rintro (a | i) (b | j) (c | m) hab hbc <;> dsimp only [AdjoinAtom.le] at hab hbc ⊢
    · exact hab.trans hbc
    · exact le_bot_iff.mp (hab.trans hbc.le)
    · exact hab ▸ bot_le
    · exact hab
    · exact top_le_iff.mp (hab ▸ hbc)
    · exact (bot_ne_top (hbc.symm.trans hab)).elim
    · exact hbc
    · exact hab.trans hbc
  le_antisymm := by
    rintro (a | i) (b | j) hab hba <;> dsimp only [AdjoinAtom.le] at hab hba
    · exact congrArg AdjoinAtom.base (le_antisymm hab hba)
    · exact (bot_ne_top (hab.symm.trans hba)).elim
    · exact (bot_ne_top (hba.symm.trans hab)).elim
    · exact congrArg AdjoinAtom.extra hab
  sup := AdjoinAtom.sup
  le_sup_left := by
    rintro (a | i) (b | j) <;> dsimp [AdjoinAtom.sup] <;>
      (try split_ifs) <;> simp [AdjoinAtom.le, *]
  le_sup_right := by
    rintro (a | i) (b | j) <;> dsimp [AdjoinAtom.sup] <;>
      (try split_ifs) <;> simp [AdjoinAtom.le, *]
  sup_le := by
    rintro (a | i) (b | j) (c | m) hac hbc <;>
      dsimp [AdjoinAtom.sup, AdjoinAtom.le] at hac hbc ⊢ <;> (try split_ifs) <;> simp_all
  inf := AdjoinAtom.inf
  inf_le_left := by
    rintro (a | i) (b | j) <;> dsimp [AdjoinAtom.inf] <;>
      (try split_ifs) <;> simp [AdjoinAtom.le, *]
  inf_le_right := by
    rintro (a | i) (b | j) <;> dsimp [AdjoinAtom.inf] <;>
      (try split_ifs) <;> simp [AdjoinAtom.le, *]
  le_inf := by
    rintro (a | i) (b | j) (c | m) hab hac <;>
      dsimp [AdjoinAtom.inf, AdjoinAtom.le] at hab hac ⊢ <;> (try split_ifs) <;> simp_all
/-- Decidability of `≤` on `AdjoinAtom B k`. -/
instance instDecidableLEAdjoinAtom (B : Type*) [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] [DecidableLE B] (k : ℕ) :
    DecidableRel ((· ≤ ·) : AdjoinAtom B k → AdjoinAtom B k → Prop)
  | .base a, .base b => inferInstanceAs (Decidable (a ≤ b))
  | .base a, .extra _ => inferInstanceAs (Decidable (a = ⊥))
  | .extra _, .base b => inferInstanceAs (Decidable (b = ⊤))
  | .extra i, .extra j => inferInstanceAs (Decidable (i = j))
/-- Decidability of `<` on `AdjoinAtom B k`. -/
instance instDecidableLTAdjoinAtom (B : Type*) [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] [DecidableLE B] (k : ℕ) :
    DecidableRel ((· < ·) : AdjoinAtom B k → AdjoinAtom B k → Prop) := decidableLTOfDecidableLE
/-- Bounded order structure on `AdjoinAtom B k`. -/
instance instBoundedOrderAdjoinAtom (B : Type*) [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] (k : ℕ) : BoundedOrder (AdjoinAtom B k) :=
  { bot := .base ⊥, top := .base ⊤,
    bot_le := by rintro (b | i) <;> simp [LE.le, AdjoinAtom.le],
    le_top := by rintro (a | i) <;> simp [LE.le, AdjoinAtom.le] }
/-- `AdjoinAtom B k` has distinct bottom and top elements whenever `B` does. -/
instance instNontrivialAdjoinAtom (B : Type*) [PartialOrder B] [BoundedOrder B] [Nontrivial B]
    (k : ℕ) : Nontrivial (AdjoinAtom B k) :=
  ⟨⟨.base (⊥ : B), .base (⊤ : B), fun h ↦ bot_ne_top (AdjoinAtom.base.inj h)⟩⟩
/-- Locally finite order instance on `AdjoinAtom B k`. -/
instance instLocallyFiniteOrderAdjoinAtom (B : Type*) [Lattice B] [BoundedOrder B]
    [Nontrivial B] [Fintype B] [DecidableEq B] [DecidableLE B] (k : ℕ) :
    LocallyFiniteOrder (AdjoinAtom B k) := Fintype.toLocallyFiniteOrder

/-- Damm–Johnsen Diagram 1 lattice with `k` additional atoms (`10 + k` vertices). -/
abbrev DammJohnsen1 (k : ℕ) : Type := AdjoinAtom DJ1Base k
/-- Damm–Johnsen Diagram 2 lattice with `k` additional atoms (`11 + k` vertices). -/
abbrev DammJohnsen2 (k : ℕ) : Type := AdjoinAtom DJ2Base k
/-- Number of elements of `DammJohnsen1 k` equals `10 + k`. -/
theorem card_dammJohnsen1 (k : ℕ) : Fintype.card (DammJohnsen1 k) = 10 + k := by
  rw [card_adjoinAtom, show Fintype.card DJ1Base = 10 by decide]
/-- Number of elements of `DammJohnsen2 k` equals `11 + k`. -/
theorem card_dammJohnsen2 (k : ℕ) : Fintype.card (DammJohnsen2 k) = 11 + k := by
  rw [card_adjoinAtom, show Fintype.card DJ2Base = 11 by decide]

private lemma adjoin_supIrred_base_iff {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] {k : ℕ} (htop : ¬ SupIrred (⊤ : B)) (b : B) :
    SupIrred (.base b : AdjoinAtom B k) ↔ SupIrred b := by
  rw [supIrred_iff_ne_bot_and_forall, supIrred_iff_ne_bot_and_forall]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun h ↦ hb (by subst h; rfl), fun {x y} hxy ↦
      (@hs (.base x) (.base y) (congrArg AdjoinAtom.base hxy)).imp
        AdjoinAtom.base.inj AdjoinAtom.base.inj⟩,
    fun ⟨hb, hs⟩ ↦ ⟨fun h ↦ hb (AdjoinAtom.base.inj h), fun {x y} hxy ↦ ?_⟩⟩
  by_cases hbtop : b = ⊤
  · subst hbtop; exact (htop (supIrred_iff_ne_bot_and_forall.mpr ⟨hb, fun h ↦ hs h⟩)).elim
  · rcases x with u | i
    · rcases y with v | j
      · rcases @hs u v (AdjoinAtom.base.inj hxy) with rfl | rfl <;> simp
      · exact (hbtop (hxy ▸ le_sup_right : AdjoinAtom.extra j ≤ AdjoinAtom.base b)).elim
    · exact (hbtop (hxy ▸ le_sup_left : AdjoinAtom.extra i ≤ AdjoinAtom.base b)).elim
private lemma adjoin_isAtom_extra {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] {k : ℕ} (i : Fin k) : IsAtom (.extra i : AdjoinAtom B k) :=
  ⟨fun h ↦ (nomatch h), fun y hy ↦ by
    rcases y with b | j <;> [obtain rfl : b = ⊥ := hy.le; obtain rfl : j = i := hy.le]
    · rfl
    · exact (hy.ne rfl).elim⟩
private lemma adjoin_isCoatom_extra {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] {k : ℕ} (i : Fin k) : IsCoatom (.extra i : AdjoinAtom B k) :=
  ⟨fun h ↦ (nomatch h), fun y hy ↦ by
    rcases y with b | j <;> [obtain rfl : b = ⊤ := hy.le; obtain rfl : i = j := hy.le]
    · rfl
    · exact (hy.ne rfl).elim⟩
private lemma adjoin_card_joinIrreds {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] (k : ℕ) (htop : ¬ SupIrred (⊤ : B)) :
    #(joinIrreds (AdjoinAtom B k)) = #(joinIrreds B) + k := by
  have hS : joinIrreds (AdjoinAtom B k) =
      (joinIrreds B).image .base ∪ (Finset.univ : Finset (Fin k)).image .extra := by
    ext x; rw [mem_joinIrreds, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases x with b | i
    · rw [adjoin_supIrred_base_iff htop]
      refine ⟨fun hb ↦ Or.inl ⟨b, mem_joinIrreds.mpr hb, rfl⟩, ?_⟩
      rintro (⟨c, hc, hcb⟩ | ⟨_, _, h⟩)
      · exact (AdjoinAtom.base.inj hcb) ▸ mem_joinIrreds.mp hc
      · cases h
    · exact ⟨fun _ ↦ Or.inr ⟨i, Finset.mem_univ _, rfl⟩, fun _ ↦ (adjoin_isAtom_extra i).supIrred⟩
  rw [hS, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ AdjoinAtom.base.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ AdjoinAtom.extra.inj h),
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.disjoint_left]; intro _ h1 h2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
private lemma adjoin_card_joinIrredsBelow_base {B : Type*} [Lattice B] [BoundedOrder B]
    [Nontrivial B] [Fintype B] [DecidableEq B] {k : ℕ} (htop : ¬ SupIrred (⊤ : B))
    {b : B} (hb : b ≠ ⊤) :
    #(joinIrredsBelow (AdjoinAtom B k) (.base b)) = #(joinIrredsBelow B b) := by
  refine Finset.card_bij (fun x _ ↦ AdjoinAtom.casesOn x id (fun _ ↦ ⊥)) ?_ ?_ ?_
  · rintro (c | i) hx
    · exact mem_joinIrredsBelow.mpr ⟨(adjoin_supIrred_base_iff htop c).mp
        (mem_joinIrredsBelow.mp hx).1, (mem_joinIrredsBelow.mp hx).2⟩
    · exact (hb (mem_joinIrredsBelow.mp hx).2).elim
  · rintro (c₁ | i₁) hx₁ (c₂ | i₂) hx₂ h
    · exact congrArg AdjoinAtom.base h
    · exact (hb (mem_joinIrredsBelow.mp hx₂).2).elim
    all_goals exact (hb (mem_joinIrredsBelow.mp hx₁).2).elim
  · intro c hc; let ⟨h1, h2⟩ := mem_joinIrredsBelow.mp hc
    exact ⟨.base c, mem_joinIrredsBelow.mpr ⟨(adjoin_supIrred_base_iff htop c).mpr h1, h2⟩, rfl⟩
private lemma adjoin_card_joinIrredsBelow_extra {B : Type*} [Lattice B] [BoundedOrder B]
    [Nontrivial B] [Fintype B] [DecidableEq B] {k : ℕ} (i : Fin k) :
    #(joinIrredsBelow (AdjoinAtom B k) (.extra i)) = 1 := by
  have heq : joinIrredsBelow (AdjoinAtom B k) (.extra i) = {.extra i} := by
    ext x; rw [mem_joinIrredsBelow, Finset.mem_singleton]
    rcases x with b | j
    · exact ⟨fun ⟨h1, (h2 : b = ⊥)⟩ ↦ (h1.ne_bot (by subst h2; rfl)).elim, by rintro ⟨⟩⟩
    · exact ⟨fun ⟨_, (h2 : j = i)⟩ ↦ congrArg AdjoinAtom.extra h2,
        fun h ↦ by cases h; exact ⟨(adjoin_isAtom_extra i).supIrred, le_rfl⟩⟩
  rw [heq, Finset.card_singleton]
private lemma adjoin_mu_top_base {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] [LocallyFiniteOrder B] [DecidableLE B] (k : ℕ) {b : B}
    (hb : b ≠ ⊥) :
    IncidenceAlgebra.mu ℤ (.base b : AdjoinAtom B k) ⊤ = IncidenceAlgebra.mu ℤ b (⊤ : B) := by
  let e : Set.Ici b ≃o Set.Ici (.base b : AdjoinAtom B k) :=
    { toFun := fun c ↦ ⟨.base c.1, (c.2 : b ≤ c.1)⟩
      invFun := fun | ⟨.base c, hc⟩ => ⟨c, hc⟩ | ⟨.extra _, hc⟩ => False.elim (hb hc)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by cases u with | base _ => rfl | extra _ => exact (hb hu).elim
      map_rel_iff' := Iff.rfl }
  have hm := OrderIso.mu_map (𝕜 := ℤ) e ⟨b, le_rfl⟩ ⟨⊤, le_top⟩
  change IncidenceAlgebra.mu ℤ (⟨(.base b : AdjoinAtom B k), le_rfl⟩ : Set.Ici _) ⟨⊤, le_top⟩ =
    IncidenceAlgebra.mu ℤ (⟨b, le_rfl⟩ : Set.Ici b) ⟨⊤, le_top⟩ at hm
  rwa [IncidenceAlgebra.mu_subtype_Ici, IncidenceAlgebra.mu_subtype_Ici] at hm
private noncomputable def baseMuSum (B : Type) [Lattice B] [BoundedOrder B] [Fintype B]
    [LocallyFiniteOrder B] [DecidableEq B] (d : ℕ) : ℤ :=
  ∑ b ∈ ((Finset.univ.erase (⊥ : B)).erase ⊤).filter (fun b ↦ #(joinIrredsBelow B b) = d),
    IncidenceAlgebra.mu ℤ b ⊤
private lemma adjoin_localSum_eq_ite {B : Type} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] [LocallyFiniteOrder B] [DecidableLE B] (k : ℕ)
    (htop : ¬ SupIrred (⊤ : B)) (q : ℚ) :
    localSum (AdjoinAtom B k) q = (if q = 1 then (1 : ℤ) else 0) +
      (∑ b ∈ ((Finset.univ.erase (⊥ : B)).erase ⊤).filter
        (fun b ↦ ((#(joinIrreds B) + k : ℕ) : ℚ) / (#(joinIrredsBelow B b) : ℚ) = q),
          IncidenceAlgebra.mu ℤ b ⊤) -
      (if q = (#(joinIrreds B) + k : ℕ) then (k : ℤ) else 0) := by
  have hJ_ad := adjoin_card_joinIrreds (B := B) k htop
  let f : AdjoinAtom B k → ℤ := fun x ↦
    if x ≠ ⊥ ∧ indexJoinIrreds (AdjoinAtom B k) x = q then IncidenceAlgebra.mu ℤ x ⊤ else 0
  have hsum : localSum (AdjoinAtom B k) q = ∑ x : AdjoinAtom B k, f x := by
    rw [localSum_def, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [Finset.mem_filter, Finset.mem_erase, and_comm])
      fun _ _ ↦ rfl
  rw [hsum, Fintype.sum_equiv (adjoinSumEquiv B k) f
    (Sum.elim (fun b ↦ f (.base b)) (fun i ↦ f (.extra i))) (fun x ↦ by cases x <;> rfl),
    Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hf_top : f (.base ⊤) = if q = 1 then 1 else 0 := by
    change f ⊤ = _; have ht : (⊤ : AdjoinAtom B k) ≠ ⊥ ∧
        indexJoinIrreds (AdjoinAtom B k) ⊤ = q ↔ q = 1 := by
      rw [indexJoinIrreds_top]; exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨top_ne_bot, h.symm⟩⟩
    simp only [f, ht, IncidenceAlgebra.mu_self]
  have hbase_rest : ∑ b ∈ Finset.univ.erase (⊤ : B), f (.base b) =
      ∑ b ∈ ((Finset.univ.erase (⊥ : B)).erase ⊤).filter
        (fun b ↦ ((#(joinIrreds B) + k : ℕ) : ℚ) / (#(joinIrredsBelow B b) : ℚ) = q),
          IncidenceAlgebra.mu ℤ b ⊤ := by
    rw [← Finset.add_sum_erase (Finset.univ.erase (⊤ : B)) _
      (Finset.mem_erase.mpr ⟨bot_ne_top, Finset.mem_univ _⟩)]
    have hf_bot : f (.base ⊥) = 0 := by change f ⊥ = 0; simp [f]
    rw [hf_bot, zero_add, Finset.erase_right_comm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun b hb ↦ adjoin_mu_top_base k
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).1
    ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨⟨ht, hb⟩, _, hi⟩ ↦ ⟨⟨ht, hb⟩, ?_⟩,
      fun ⟨⟨ht, hb⟩, hi⟩ ↦ ⟨⟨ht, hb⟩, fun h ↦ hb (AdjoinAtom.base.inj h), ?_⟩⟩
    · rwa [indexJoinIrreds_def, hJ_ad, adjoin_card_joinIrredsBelow_base htop ht] at hi
    · rwa [indexJoinIrreds_def, hJ_ad, adjoin_card_joinIrredsBelow_base htop ht]
  have hextra : ∑ i : Fin k, f (.extra i) =
      -(if q = (#(joinIrreds B) + k : ℕ) then (k : ℤ) else 0) := by
    have hidx (i : Fin k) :
        indexJoinIrreds (AdjoinAtom B k) (.extra i) = (#(joinIrreds B) + k : ℕ) := by
      rw [indexJoinIrreds_def, hJ_ad, adjoin_card_joinIrredsBelow_extra]; simp
    by_cases hq : q = (#(joinIrreds B) + k : ℕ)
    · have hval (i : Fin k) : f (.extra i) = -1 := by
        simp only [f, hidx i, hq, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte,
          mu_top_of_isCoatom (adjoin_isCoatom_extra i)]
      rw [ite_eq_left hq]; simp [hval]
    · have hval (i : Fin k) : f (.extra i) = 0 :=
        ite_eq_right fun h ↦ (hq ((hidx i).symm.trans h.2).symm).elim
      rw [ite_eq_right hq]; simp [hval]
  rw [← Finset.add_sum_erase Finset.univ (fun b : B ↦ f (.base b)) (Finset.mem_univ ⊤),
    hf_top, hbase_rest, hextra, sub_eq_add_neg, add_assoc]
private lemma adjoin_localSum_div {B : Type} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] [LocallyFiniteOrder B] [DecidableLE B] (k : ℕ)
    (htop : ¬ SupIrred (⊤ : B)) (hJ : #(joinIrreds B) = 8) (d : ℕ) (hd : 1 < d ∧ d < 8) :
    localSum (AdjoinAtom B k) (((8 + k : ℕ) : ℚ) / (d : ℚ)) = baseMuSum B d := by
  rw [adjoin_localSum_eq_ite k htop, hJ]
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast (lt_trans zero_lt_one hd.1)
  have h8k_pos : (0 : ℚ) < ((8 + k : ℕ) : ℚ) := by positivity
  have hq1 : ((8 + k : ℕ) : ℚ) / d ≠ 1 := fun h ↦ by
    have : 8 + k = d := by exact_mod_cast (div_eq_one_iff_eq hd_pos.ne').mp h
    omega
  have hq8k : ((8 + k : ℕ) : ℚ) / d ≠ ((8 + k : ℕ) : ℚ) := fun h ↦ by
    have hmul := (div_eq_iff hd_pos.ne').mp h
    have : d = 1 := by exact_mod_cast (mul_left_cancel₀ h8k_pos.ne'
      (by linarith : ((8 + k : ℕ) : ℚ) * 1 = ((8 + k : ℕ) : ℚ) * d)).symm
    omega
  simp only [hq1, hq8k, ↓reduceIte, zero_add, sub_zero, baseMuSum]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_erase, and_congr_right_iff]
  rintro ⟨_, hb_bot, _⟩
  have hJb : (0 : ℚ) < #(joinIrredsBelow B b) := Nat.cast_pos.mpr (card_joinIrredsBelow_pos hb_bot)
  exact ⟨fun heq ↦ by exact_mod_cast (mul_left_cancel₀ h8k_pos.ne'
    ((div_eq_div_iff hJb.ne' hd_pos.ne').mp heq)).symm, fun heq ↦ by rw [heq]⟩
private lemma adjoin_weaklyCosetLike_iff {B : Type} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] [LocallyFiniteOrder B] [DecidableLE B] (k : ℕ)
    (htop : ¬ SupIrred (⊤ : B)) (hJ : #(joinIrreds B) = 8)
    (hJb : ∀ b : B, b ≠ ⊥ → b ≠ ⊤ → #(joinIrredsBelow B b) ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hs3 : baseMuSum B 3 = 0) (hs4 : baseMuSum B 4 ≠ 0) :
    WeaklyCosetLike (AdjoinAtom B k) ↔ 4 ∣ k := by
  rw [weaklyCosetLike_iff_forall_localSum_eq_zero]; refine ⟨fun hw ↦ ?_, ?_⟩
  · by_contra h4
    have hnot : ¬ ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = ((8 + k : ℕ) : ℚ) / 4 := by
      rintro ⟨n, _, hn⟩
      have : 4 * n = 8 + k := by exact_mod_cast (show (4 : ℚ) * n = (8 + k : ℕ) by linarith)
      exact h4 ⟨n - 2, by omega⟩
    have hdiv := adjoin_localSum_div k htop hJ 4 (by decide)
    simp only [Nat.cast_ofNat] at hdiv; exact hs4 (hdiv ▸ hw (((8 + k : ℕ) : ℚ) / 4) hnot)
  · rintro ⟨m, rfl⟩ q hq_not_nat
    by_cases hq3 : q = ((8 + 4 * m : ℕ) : ℚ) / 3
    · have hdiv := adjoin_localSum_div (4 * m) htop hJ 3 (by decide)
      simp only [Nat.cast_ofNat] at hdiv; rw [hq3, hdiv, hs3]
    · rw [adjoin_localSum_eq_ite (4 * m) htop q, hJ]
      have hq1 : q ≠ 1 := fun h ↦ hq_not_nat ⟨1, le_rfl, h ▸ by norm_num⟩
      have hq8 : q ≠ ((8 + 4 * m : ℕ) : ℚ) := fun h ↦ hq_not_nat ⟨8 + 4 * m, by omega, h ▸ by ring⟩
      have hemp : (((Finset.univ.erase (⊥ : B)).erase ⊤).filter
          (fun b ↦ ((8 + 4 * m : ℕ) : ℚ) / (#(joinIrredsBelow B b) : ℚ) = q)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro b hb heq
        have hm := hJb b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          (Finset.mem_erase.mp hb).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · rw [h] at heq; exact hq_not_nat ⟨8 + 4 * m, by omega, by rw [← heq]; push_cast; ring⟩
        · rw [h] at heq; exact hq_not_nat ⟨4 + 2 * m, by omega, by rw [← heq]; push_cast; ring⟩
        · rw [h] at heq; exact hq3 heq.symm
        · rw [h] at heq; exact hq_not_nat ⟨2 + m, by omega, by rw [← heq]; push_cast; ring⟩
      simp only [hq1, hq8, ↓reduceIte, hemp, Finset.sum_empty]; norm_num
private lemma adjoin_stronglyCosetLike_iff {B : Type} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] (k : ℕ)
    (htop : ¬ SupIrred (⊤ : B)) (hJ : #(joinIrreds B) = 8)
    (hJb : ∀ b : B, b ≠ ⊥ → b ≠ ⊤ → #(joinIrredsBelow B b) ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hb3 : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤ ∧ #(joinIrredsBelow B b) = 3)
    (hb4 : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤ ∧ #(joinIrredsBelow B b) = 4) :
    StronglyCosetLike (AdjoinAtom B k) ↔ 4 ∣ k ∧ k % 3 = 1 := by
  have hJ_ad : #(joinIrreds (AdjoinAtom B k)) = 8 + k := by rw [adjoin_card_joinIrreds k htop, hJ]
  rw [stronglyCosetLike_iff]; refine ⟨fun h ↦ ?_, fun ⟨h4, h3⟩ x hx ↦ ?_⟩
  · obtain ⟨b3, hb3_bot, hb3_top, hb3_c⟩ := hb3; obtain ⟨b4, hb4_bot, hb4_top, hb4_c⟩ := hb4
    have h3 : 3 ∣ 8 + k := by
      have hd := h (.base b3) (fun h0 ↦ hb3_bot (AdjoinAtom.base.inj h0))
      rwa [hJ_ad, adjoin_card_joinIrredsBelow_base htop hb3_top, hb3_c] at hd
    have h4 : 4 ∣ 8 + k := by
      have hd := h (.base b4) (fun h0 ↦ hb4_bot (AdjoinAtom.base.inj h0))
      rwa [hJ_ad, adjoin_card_joinIrredsBelow_base htop hb4_top, hb4_c] at hd
    omega
  · rw [hJ_ad]; rcases x with b | i
    · by_cases hb_top : b = ⊤
      · subst hb_top; change #(joinIrredsBelow (AdjoinAtom B k) ⊤) ∣ 8 + k
        rw [joinIrredsBelow_top, hJ_ad]
      · rw [adjoin_card_joinIrredsBelow_base htop hb_top]
        have hm := hJb b (fun h0 ↦ hx (congrArg AdjoinAtom.base h0)) hb_top
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;> (rw [h]; first | exact one_dvd _ | omega)
    · rw [adjoin_card_joinIrredsBelow_extra]; exact one_dvd _
private def adjoinZeroOrderIso (B : Type*) [Lattice B] [BoundedOrder B] [Nontrivial B]
    [DecidableEq B] : AdjoinAtom B 0 ≃o B where
  toFun | .base b => b | .extra i => i.elim0
  invFun := .base
  left_inv := by rintro (b | i) <;> first | rfl | exact i.elim0
  right_inv _ := rfl
  map_rel_iff' := by rintro (a | i) (b | j) <;> first | rfl | exact i.elim0 | exact j.elim0
private lemma mu_top_eq_of_rec {B : Type} [PartialOrder B] [BoundedOrder B] [Fintype B]
    [LocallyFiniteOrder B] [DecidableEq B] [DecidableLT B] (f : B → ℤ) (htop : f ⊤ = 1)
    (hrec : ∀ a : B, a ≠ ⊤ → f a = -∑ x ∈ Finset.univ.filter (a < ·), f x) (b : B) :
    IncidenceAlgebra.mu ℤ b ⊤ = f b := by
  induction hn : #(Finset.Ioi b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hb : b = ⊤
    · subst hb; rw [IncidenceAlgebra.mu_self, htop]
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hb, hrec b hb]
      congr 1; refine Finset.sum_congr (by ext x; simp) fun x hx ↦ ?_
      have hbx : b < x := (Finset.mem_filter.mp hx).2
      have hsub : Finset.Ioi x ⊂ Finset.Ioi b := by
        rw [Finset.ssubset_iff_of_subset fun z hz ↦
          Finset.mem_Ioi.mpr (hbx.trans (Finset.mem_Ioi.mp hz))]
        exact ⟨x, Finset.mem_Ioi.mpr hbx, fun hx ↦ lt_irrefl x (Finset.mem_Ioi.mp hx)⟩
      exact ih #(Finset.Ioi x) (hn ▸ Finset.card_lt_card hsub) x rfl
private lemma filter_base_eq {B : Type} [Lattice B] [BoundedOrder B] [Fintype B] [DecidableEq B]
    {d : ℕ} {s : Finset B} (hs : ∀ b, (b ≠ ⊤ ∧ b ≠ ⊥ ∧ #(joinIrredsBelow B b) = d) ↔ b ∈ s) :
    ((Finset.univ.erase (⊥ : B)).erase ⊤).filter (fun b ↦ #(joinIrredsBelow B b) = d) = s := by
  ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ (hs b).mp ⟨h1, h2, h3⟩,
    fun h ↦ let ⟨h1, h2, h3⟩ := (hs b).mpr h; ⟨⟨h1, h2⟩, h3⟩⟩
private lemma dj1Base_supIrred_iff (b : DJ1Base) :
    SupIrred b ↔ b ∈ ({.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8} : Finset DJ1Base) := by
  rw [supIrred_iff_ne_bot_and_forall]
  have h : ∀ a c d : DJ1Base, a ⊔ c = d ↔ a.sup c = d := fun _ _ _ ↦ Iff.rfl
  simp_rw [h]; cases b
  · simp [Bot.bot]
  all_goals try exact iff_of_true ⟨by decide, fun {a c} ↦ by revert a c; decide⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h1⟩ ↦ by rcases @h1 .v1 .v2 (by decide) with h2 | h2 <;> cases h2) (by decide)
private lemma dj1Base_not_supIrred_top : ¬ SupIrred (⊤ : DJ1Base) := by
  change ¬ SupIrred DJ1Base.top; rw [dj1Base_supIrred_iff]; decide
private lemma dj1Base_card_joinIrreds : #(joinIrreds DJ1Base) = 8 := by
  rw [show joinIrreds DJ1Base = {.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8} by
    ext b; rw [mem_joinIrreds, dj1Base_supIrred_iff]]; decide
private lemma dj1Base_card_joinIrredsBelow (b : DJ1Base) :
    #(joinIrredsBelow DJ1Base b) = match b with
      | .bot => 0 | .v1 => 1 | .v2 => 1 | .v3 => 2 | .v4 => 3
      | .v5 => 1 | .v6 => 2 | .v7 => 2 | .v8 => 4 | .top => 8 := by
  rw [show joinIrredsBelow DJ1Base b =
      ({.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8} : Finset DJ1Base).filter (· ≤ b) by
    ext j; rw [mem_joinIrredsBelow, dj1Base_supIrred_iff, Finset.mem_filter]]; cases b <;> decide
private lemma dj1Base_mem_1234 (b : DJ1Base) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    #(joinIrredsBelow DJ1Base b) ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  rw [dj1Base_card_joinIrredsBelow]
  cases b <;> first | exact absurd rfl hb_bot | exact absurd rfl hb_top | decide
private lemma dj1Base_mu_top (b : DJ1Base) :
    IncidenceAlgebra.mu ℤ b ⊤ =
      match b with | .bot => 2 | .v1 | .v6 | .v7 | .v8 => -1 | .v5 | .top => 1 | _ => 0 :=
  mu_top_eq_of_rec (B := DJ1Base)
    (fun | .bot => 2 | .v1 | .v6 | .v7 | .v8 => -1 | .v5 | .top => 1 | _ => 0) rfl (by decide) b
private lemma dj1Base_muSum34 : baseMuSum DJ1Base 3 = 0 ∧ baseMuSum DJ1Base 4 = -1 := by
  refine ⟨?_, ?_⟩ <;> [rw [baseMuSum, filter_base_eq (s := {.v4}) (fun b ↦ by
      rw [dj1Base_card_joinIrredsBelow]; simp only [Finset.mem_singleton]; cases b <;> decide)];
    rw [baseMuSum, filter_base_eq (s := {.v8}) (fun b ↦ by
      rw [dj1Base_card_joinIrredsBelow]; simp only [Finset.mem_singleton]; cases b <;> decide)]] <;>
    simp [dj1Base_mu_top]
private lemma dj2Base_supIrred_iff (b : DJ2Base) :
    SupIrred b ↔ b ∈ ({.v1, .v2, .v3, .v5, .v6, .v7, .v8, .v9} : Finset DJ2Base) := by
  rw [supIrred_iff_ne_bot_and_forall]
  have h : ∀ a c d : DJ2Base, a ⊔ c = d ↔ a.sup c = d := fun _ _ _ ↦ Iff.rfl
  simp_rw [h]; cases b
  · simp [Bot.bot]
  all_goals try exact iff_of_true ⟨by decide, fun {a c} ↦ by revert a c; decide⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h1⟩ ↦ by rcases @h1 .v2 .v3 (by decide) with h2 | h2 <;> cases h2) (by decide)
  · exact iff_of_false
      (fun ⟨_, h1⟩ ↦ by rcases @h1 .v5 .v6 (by decide) with h2 | h2 <;> cases h2) (by decide)
private lemma dj2Base_not_supIrred_top : ¬ SupIrred (⊤ : DJ2Base) := by
  change ¬ SupIrred DJ2Base.top; rw [dj2Base_supIrred_iff]; decide
private lemma dj2Base_card_joinIrreds : #(joinIrreds DJ2Base) = 8 := by
  rw [show joinIrreds DJ2Base = {.v1, .v2, .v3, .v5, .v6, .v7, .v8, .v9} by
    ext b; rw [mem_joinIrreds, dj2Base_supIrred_iff]]; decide
private lemma dj2Base_card_joinIrredsBelow (b : DJ2Base) :
    #(joinIrredsBelow DJ2Base b) = match b with
      | .bot => 0 | .v1 => 1 | .v2 => 2 | .v3 => 1 | .v4 => 3 | .v5 => 4
      | .v6 => 4 | .v7 => 4 | .v8 => 3 | .v9 => 3 | .top => 8 := by
  rw [show joinIrredsBelow DJ2Base b =
      ({.v1, .v2, .v3, .v5, .v6, .v7, .v8, .v9} : Finset DJ2Base).filter (· ≤ b) by
    ext j; rw [mem_joinIrredsBelow, dj2Base_supIrred_iff, Finset.mem_filter]]; cases b <;> decide
private lemma dj2Base_mem_1234 (b : DJ2Base) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    #(joinIrredsBelow DJ2Base b) ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  rw [dj2Base_card_joinIrredsBelow]
  cases b <;> first | exact absurd rfl hb_bot | exact absurd rfl hb_top | decide
private lemma dj2Base_mu_top (b : DJ2Base) :
    IncidenceAlgebra.mu ℤ b ⊤ = match b with
      | .v5 | .v6 | .v7 | .v8 | .v9 => -1 | .v2 | .v4 => 2 | .top => 1 | _ => 0 :=
  mu_top_eq_of_rec (B := DJ2Base)
    (fun | .v5 | .v6 | .v7 | .v8 | .v9 => -1 | .v2 | .v4 => 2 | .top => 1 | _ => 0)
    rfl (by decide) b
private lemma dj2Base_muSum34 : baseMuSum DJ2Base 3 = 0 ∧ baseMuSum DJ2Base 4 = -3 := by
  refine ⟨?_, ?_⟩ <;> [rw [baseMuSum, filter_base_eq (s := {.v4, .v8, .v9}) (fun b ↦ by
      rw [dj2Base_card_joinIrredsBelow]; simp only [Finset.mem_insert, Finset.mem_singleton]
      cases b <;> decide)];
    rw [baseMuSum, filter_base_eq (s := {.v5, .v6, .v7}) (fun b ↦ by
      rw [dj2Base_card_joinIrredsBelow]; simp only [Finset.mem_insert, Finset.mem_singleton]
      cases b <;> decide)]] <;> simp [Finset.sum_insert, dj2Base_mu_top]
private lemma adjoin_index_base {B : Type*} [Lattice B] [BoundedOrder B] [Nontrivial B]
    [Fintype B] [DecidableEq B] (htop : ¬ SupIrred (⊤ : B)) {b : B} (hb : b ≠ ⊤) :
    indexJoinIrreds (AdjoinAtom B 0) (.base b) =
      (#(joinIrreds B) : ℚ) / (#(joinIrredsBelow B b) : ℚ) := by
  rw [indexJoinIrreds_def, adjoin_card_joinIrreds 0 htop, Nat.cast_add, Nat.cast_zero, add_zero,
    adjoin_card_joinIrredsBelow_base htop hb]

/-- Probabilistic zeta function of Damm–Johnsen Diagram 1 (`k = 0`):
`P(L, s) = 1 - 2^{-s} - 2 · 4^{-s}`. -/
theorem probZeta_dammJohnsen1_zero (s : ℂ) :
    probZeta (DammJohnsen1 0) s = 1 - (2 : ℂ) ^ (-s) - 2 * (4 : ℂ) ^ (-s) := by
  rw [OrderIso.probZeta_eq (adjoinZeroOrderIso DJ1Base) s, probZeta_def,
    show Finset.univ.erase (⊥ : DJ1Base) = {.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .top} by
      ext x; cases x <;> simp [Bot.bot]]
  simp [Finset.sum_insert, dj1Base_mu_top, indexJoinIrreds_def,
    dj1Base_card_joinIrreds, dj1Base_card_joinIrredsBelow]; norm_num; ring
/-- Damm–Johnsen Diagram 1 (`k = 0`) is weakly coset-like. -/
theorem weaklyCosetLike_dammJohnsen1_zero : WeaklyCosetLike (DammJohnsen1 0) :=
  (adjoin_weaklyCosetLike_iff 0 dj1Base_not_supIrred_top dj1Base_card_joinIrreds
    dj1Base_mem_1234 dj1Base_muSum34.1 (by rw [dj1Base_muSum34.2]; norm_num)).mpr (dvd_zero 4)
/-- Damm–Johnsen Diagram 1 (`k = 0`) is not strongly coset-like. -/
theorem not_stronglyCosetLike_dammJohnsen1_zero : ¬ StronglyCosetLike (DammJohnsen1 0) := by
  rw [adjoin_stronglyCosetLike_iff 0 dj1Base_not_supIrred_top dj1Base_card_joinIrreds
    dj1Base_mem_1234 ⟨.v4, by decide, by decide, dj1Base_card_joinIrredsBelow .v4⟩
    ⟨.v8, by decide, by decide, dj1Base_card_joinIrredsBelow .v8⟩]; norm_num
/-- In Diagram 1 (`k = 0`), vertex `3` has join index `[J : J_3] = 4` (repairing the source
value `8 / 3`). -/
theorem indexJoinIrreds_dammJohnsen1_zero_v3 :
    indexJoinIrreds (DammJohnsen1 0) (.base .v3) = 4 := by
  rw [adjoin_index_base dj1Base_not_supIrred_top (by decide), dj1Base_card_joinIrreds,
    dj1Base_card_joinIrredsBelow]; norm_num
/-- In Diagram 1 (`k = 0`), vertex `4` has join index `[J : J_4] = 8 / 3`. -/
theorem indexJoinIrreds_dammJohnsen1_zero_v4 :
    indexJoinIrreds (DammJohnsen1 0) (.base .v4) = 8 / 3 := by
  rw [adjoin_index_base dj1Base_not_supIrred_top (by decide), dj1Base_card_joinIrreds,
    dj1Base_card_joinIrredsBelow]; norm_num

/-- Probabilistic zeta function of Damm–Johnsen Diagram 2 (`k = 0`):
`P(L, s) = 1 - 3 · 2^{-s} + 2 · 4^{-s}`. -/
theorem probZeta_dammJohnsen2_zero (s : ℂ) :
    probZeta (DammJohnsen2 0) s = 1 - 3 * (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s) := by
  rw [OrderIso.probZeta_eq (adjoinZeroOrderIso DJ2Base) s, probZeta_def,
    show Finset.univ.erase (⊥ : DJ2Base) = {.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .top} by
      ext x; cases x <;> simp [Bot.bot]]
  simp [Finset.sum_insert, dj2Base_mu_top, indexJoinIrreds_def,
    dj2Base_card_joinIrreds, dj2Base_card_joinIrredsBelow]; norm_num; ring
/-- Damm–Johnsen Diagram 2 (`k = 0`) is weakly coset-like. -/
theorem weaklyCosetLike_dammJohnsen2_zero : WeaklyCosetLike (DammJohnsen2 0) :=
  (adjoin_weaklyCosetLike_iff 0 dj2Base_not_supIrred_top dj2Base_card_joinIrreds
    dj2Base_mem_1234 dj2Base_muSum34.1 (by rw [dj2Base_muSum34.2]; norm_num)).mpr (dvd_zero 4)
/-- Damm–Johnsen Diagram 2 (`k = 0`) is not strongly coset-like. -/
theorem not_stronglyCosetLike_dammJohnsen2_zero : ¬ StronglyCosetLike (DammJohnsen2 0) := by
  rw [adjoin_stronglyCosetLike_iff 0 dj2Base_not_supIrred_top dj2Base_card_joinIrreds
    dj2Base_mem_1234 ⟨.v4, by decide, by decide, dj2Base_card_joinIrredsBelow .v4⟩
    ⟨.v5, by decide, by decide, dj2Base_card_joinIrredsBelow .v5⟩]; norm_num
/-- In Diagram 2 (`k = 0`), vertex `4` has join index `[J : J_4] = 8 / 3`. -/
theorem indexJoinIrreds_dammJohnsen2_zero_v4 :
    indexJoinIrreds (DammJohnsen2 0) (.base .v4) = 8 / 3 := by
  rw [adjoin_index_base dj2Base_not_supIrred_top (by decide), dj2Base_card_joinIrreds,
    dj2Base_card_joinIrredsBelow]; norm_num

/-- Exact weak coset-likeness criterion for `DammJohnsen1 k`: `WeaklyCosetLike ↔ 4 ∣ k`. -/
theorem weaklyCosetLike_dammJohnsen1_iff (k : ℕ) : WeaklyCosetLike (DammJohnsen1 k) ↔ 4 ∣ k :=
  adjoin_weaklyCosetLike_iff k dj1Base_not_supIrred_top dj1Base_card_joinIrreds
    dj1Base_mem_1234 dj1Base_muSum34.1 (by rw [dj1Base_muSum34.2]; norm_num)
/-- Exact strong coset-likeness criterion for `DammJohnsen1 k`: `4 ∣ k ∧ k % 3 = 1`. -/
theorem stronglyCosetLike_dammJohnsen1_iff (k : ℕ) :
    StronglyCosetLike (DammJohnsen1 k) ↔ 4 ∣ k ∧ k % 3 = 1 :=
  adjoin_stronglyCosetLike_iff k dj1Base_not_supIrred_top dj1Base_card_joinIrreds
    dj1Base_mem_1234 ⟨.v4, by decide, by decide, dj1Base_card_joinIrredsBelow .v4⟩
    ⟨.v8, by decide, by decide, dj1Base_card_joinIrredsBelow .v8⟩
/-- Sharp criterion for `DammJohnsen1 k` to be weakly but not strongly coset-like. -/
theorem weakly_and_not_strongly_dammJohnsen1_iff (k : ℕ) :
    (WeaklyCosetLike (DammJohnsen1 k) ∧ ¬ StronglyCosetLike (DammJohnsen1 k)) ↔ 4 ∣ k ∧ k % 3 ≠ 1 :=
  by rw [weaklyCosetLike_dammJohnsen1_iff, stronglyCosetLike_dammJohnsen1_iff]; tauto
/-- Exact weak coset-likeness criterion for `DammJohnsen2 k`: `WeaklyCosetLike ↔ 4 ∣ k`. -/
theorem weaklyCosetLike_dammJohnsen2_iff (k : ℕ) : WeaklyCosetLike (DammJohnsen2 k) ↔ 4 ∣ k :=
  adjoin_weaklyCosetLike_iff k dj2Base_not_supIrred_top dj2Base_card_joinIrreds
    dj2Base_mem_1234 dj2Base_muSum34.1 (by rw [dj2Base_muSum34.2]; norm_num)
/-- Exact strong coset-likeness criterion for `DammJohnsen2 k`: `4 ∣ k ∧ k % 3 = 1`. -/
theorem stronglyCosetLike_dammJohnsen2_iff (k : ℕ) :
    StronglyCosetLike (DammJohnsen2 k) ↔ 4 ∣ k ∧ k % 3 = 1 :=
  adjoin_stronglyCosetLike_iff k dj2Base_not_supIrred_top dj2Base_card_joinIrreds
    dj2Base_mem_1234 ⟨.v4, by decide, by decide, dj2Base_card_joinIrredsBelow .v4⟩
    ⟨.v5, by decide, by decide, dj2Base_card_joinIrredsBelow .v5⟩
/-- Sharp criterion for `DammJohnsen2 k` to be weakly but not strongly coset-like. -/
theorem weakly_and_not_strongly_dammJohnsen2_iff (k : ℕ) :
    (WeaklyCosetLike (DammJohnsen2 k) ∧ ¬ StronglyCosetLike (DammJohnsen2 k)) ↔ 4 ∣ k ∧ k % 3 ≠ 1 :=
  by rw [weaklyCosetLike_dammJohnsen2_iff, stronglyCosetLike_dammJohnsen2_iff]; tauto
/-- Adjoining `k = 2` atoms (`2 % 3 ≠ 1`) to Diagram 1 yields a `12`-element lattice that is not
weakly coset-like (counterexample to the unconstrained `k % 3 ≠ 1` claim). -/
theorem not_weaklyCosetLike_dammJohnsen1_two : ¬ WeaklyCosetLike (DammJohnsen1 2) := by
  rw [weaklyCosetLike_dammJohnsen1_iff]; decide
/-- Adjoining `k = 2` atoms (`2 % 3 ≠ 1`) to Diagram 2 yields a `13`-element lattice that is not
weakly coset-like (counterexample to the unconstrained `k % 3 ≠ 1` claim). -/
theorem not_weaklyCosetLike_dammJohnsen2_two : ¬ WeaklyCosetLike (DammJohnsen2 2) := by
  rw [weaklyCosetLike_dammJohnsen2_iff]; decide
/-- Infinite families of weakly-but-not-strongly coset-like lattices in every residue class modulo
`3`, realized by `DammJohnsen1 (12m)`, `DammJohnsen1 (12m + 8)`, and `DammJohnsen2 (12m)`. -/
theorem dammJohnsen_weakly_not_strongly_mod_three (m : ℕ) :
    (WeaklyCosetLike (DammJohnsen1 (12 * m)) ∧ ¬ StronglyCosetLike (DammJohnsen1 (12 * m)) ∧
      Fintype.card (DammJohnsen1 (12 * m)) % 3 = 1) ∧
    (WeaklyCosetLike (DammJohnsen1 (12 * m + 8)) ∧
      ¬ StronglyCosetLike (DammJohnsen1 (12 * m + 8)) ∧
      Fintype.card (DammJohnsen1 (12 * m + 8)) % 3 = 0) ∧
    (WeaklyCosetLike (DammJohnsen2 (12 * m)) ∧ ¬ StronglyCosetLike (DammJohnsen2 (12 * m)) ∧
      Fintype.card (DammJohnsen2 (12 * m)) % 3 = 2) := by
  refine ⟨⟨(weaklyCosetLike_dammJohnsen1_iff _).mpr ⟨3 * m, by ring⟩, ?_, ?_⟩,
    ⟨(weaklyCosetLike_dammJohnsen1_iff _).mpr ⟨3 * m + 2, by ring⟩, ?_, ?_⟩,
    ⟨(weaklyCosetLike_dammJohnsen2_iff _).mpr ⟨3 * m, by ring⟩, ?_, ?_⟩⟩ <;>
    simp [stronglyCosetLike_dammJohnsen1_iff, stronglyCosetLike_dammJohnsen2_iff,
      card_dammJohnsen1, card_dammJohnsen2] <;> omega

end DammJohnsen

/-! ### 4. Partition Lattices `Π_n` and `P(Π_5, s)` (`Section 5.1`, ) -/

section PartitionLatticeCosetLike

private lemma isAtom_pairPartition {α : Type*} [DecidableEq α] {s : Finset α}
    {x y : α} (hxy : {x, y} ⊆ s) (hne : x ≠ y) :
    IsAtom (Finpartition.pairPartition s x y hxy) := by
  refine ⟨Finpartition.pairPartition_ne_bot hne, fun Q hQ ↦
    Finpartition.eq_bot_iff_forall_card_eq_one.mpr fun B hB ↦ ?_⟩
  obtain ⟨C, hC, hBC⟩ := hQ.le hB
  rcases Finpartition.mem_parts_pairPartition.mp hC with rfl | ⟨k, -, rfl⟩
  · refine le_antisymm ?_ (Q.nonempty_of_mem_parts hB).card_pos
    by_contra hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
    have hsame : Q.SameBlock x y := (Q.sameBlock_iff x y).mpr ⟨B, hB, by
      rcases Finset.mem_insert.mp (hBC ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (hBC hb) with rfl | hb'
      · exact (hab rfl).elim
      · exact ⟨ha, (Finset.mem_singleton.mp hb') ▸ hb⟩
      · exact ⟨hb, (Finset.mem_singleton.mp ha') ▸ ha⟩
      · exact (hab ((Finset.mem_singleton.mp ha').trans
          (Finset.mem_singleton.mp hb').symm)).elim⟩
    exact hQ.not_ge (Finpartition.pairPartition_le_iff.mpr hsame)
  · rcases Finset.subset_singleton_iff.mp hBC with h0 | rfl
    · exact ((Q.nonempty_of_mem_parts hB).ne_empty h0).elim
    · exact Finset.card_singleton k
private lemma mem_of_sup_eq_of_supIrred {L : Type*} [SemilatticeSup L] [OrderBot L]
    {p : L} (hp : SupIrred p) {T : Finset L} (hT : T.Nonempty) (hsup : T.sup id = p) : p ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hT; exact (Finset.notMem_empty x hx).elim
  | insert a s _ ih =>
    by_cases hs : s = ∅
    · subst hs; simp only [Finset.sup_insert, Finset.sup_empty, id_eq, sup_bot_eq] at hsup
      rw [hsup]; exact Finset.mem_singleton_self _
    · rw [Finset.sup_insert] at hsup
      rcases (supIrred_iff_ne_bot_and_forall.mp hp).2 _ _ hsup with rfl | hs_eq
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (Finset.nonempty_iff_ne_empty.mpr hs) hs_eq)
private lemma supIrred_finpartition_iff {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : SupIrred P ↔
      ∃ x y, ∃ (hxy : {x, y} ⊆ s), x ≠ y ∧ P = Finpartition.pairPartition s x y hxy := by
  refine ⟨fun hP ↦ ?_, fun ⟨_, _, hxy, hne, h⟩ ↦ h ▸ (isAtom_pairPartition hxy hne).supIrred⟩
  classical
  let S : Finset (Finpartition s) := Finset.univ.filter fun Q ↦
    Q ≤ P ∧ ∃ x y, ∃ (hxy : {x, y} ⊆ s), x ≠ y ∧ Q = Finpartition.pairPartition s x y hxy
  have hS_ne : S.Nonempty := by
    have hnot : ¬ ∀ B ∈ P.parts, #B = 1 :=
      mt Finpartition.eq_bot_iff_forall_card_eq_one.mpr hP.ne_bot
    push Not at hnot; obtain ⟨B, hB, hcard⟩ := hnot
    obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp
      (Nat.lt_of_le_of_ne (P.nonempty_of_mem_parts hB).card_pos (Ne.symm hcard))
    have hxy : {x, y} ⊆ s :=
      Finset.insert_subset (P.le hB hx) (Finset.singleton_subset_iff.mpr (P.le hB hy))
    exact ⟨Finpartition.pairPartition s x y hxy, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finpartition.pairPartition_le_iff.mpr ((P.sameBlock_iff x y).mpr ⟨B, hB, hx, hy⟩),
      x, y, hxy, hxy_ne, rfl⟩⟩
  have hS_sup : S.sup id = P := by
    refine le_antisymm (Finset.sup_le fun Q hQ ↦ (Finset.mem_filter.mp hQ).2.1) ?_
    rw [Finpartition.le_iff_forall_part_subset]; intro a b hb
    by_cases ha : a ∈ s
    · by_cases hab : a = b
      · subst hab; exact (S.sup id).mem_part ha
      · have hxy : {a, b} ⊆ s :=
          Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (P.part_subset a hb))
        have hQ_le : Finpartition.pairPartition s a b hxy ≤ P :=
          Finpartition.pairPartition_le_iff.mpr ((P.sameBlock_iff a b).mpr
            ⟨P.part a, P.part_mem.mpr ha, P.mem_part ha, hb⟩)
        have hsup_same : (S.sup id).SameBlock a b := Finpartition.pairPartition_le_iff.mp
          (Finset.le_sup (f := id)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_le, a, b, hxy, hab, rfl⟩))
        obtain ⟨C, hC, haC, hbC⟩ := ((S.sup id).sameBlock_iff a b).mp hsup_same
        rw [(S.sup id).part_eq_of_mem hC haC]; exact hbC
    · exact absurd hb (by rw [P.part_eq_empty.2 ha]; simp)
  exact (Finset.mem_filter.mp (mem_of_sup_eq_of_supIrred hP hS_ne hS_sup)).2.2
private lemma pairPartition_pairParts {α : Type*} [DecidableEq α] {s : Finset α}
    {x y : α} (hxy : {x, y} ⊆ s) (hne : x ≠ y) :
    ((Finpartition.pairPartition s x y hxy).parts.filter (fun B ↦ #B = 2)).biUnion id =
      {x, y} := by
  have hf : (Finpartition.pairPartition s x y hxy).parts.filter (fun B ↦ #B = 2) = {{x, y}} := by
    ext B; simp only [Finset.mem_filter, Finpartition.mem_parts_pairPartition, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | ⟨k, -, rfl⟩, h2⟩ <;> [rfl; simp at h2],
      by rintro rfl; exact ⟨Or.inl rfl, Finset.card_pair hne⟩⟩
  rw [hf, Finset.singleton_biUnion, id_eq]
private lemma card_joinIrredsBelow_finpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) :
    #(joinIrredsBelow (Finpartition s) P) = ∑ B ∈ P.parts, (#B).choose 2 := by
  classical
  have hbij : #(joinIrredsBelow (Finpartition s) P) = #(P.parts.biUnion (·.powersetCard 2)) := by
    refine Finset.card_bij (fun Q _ ↦ (Q.parts.filter (fun B ↦ #B = 2)).biUnion id) ?_ ?_ ?_
    · intro Q hQ; obtain ⟨hsup, hQP⟩ := mem_joinIrredsBelow.mp hQ
      obtain ⟨x, y, hxy, hne, rfl⟩ := (supIrred_finpartition_iff Q).mp hsup
      rw [pairPartition_pairParts hxy hne]
      obtain ⟨B, hB, hxB, hyB⟩ :=
        (P.sameBlock_iff x y).mp (Finpartition.pairPartition_le_iff.mp hQP)
      exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB), Finset.card_pair hne⟩⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      obtain ⟨x₁, y₁, h₁, hne₁, rfl⟩ :=
        (supIrred_finpartition_iff Q₁).mp (mem_joinIrredsBelow.mp hQ₁).1
      obtain ⟨x₂, y₂, h₂, hne₂, rfl⟩ :=
        (supIrred_finpartition_iff Q₂).mp (mem_joinIrredsBelow.mp hQ₂).1
      rw [pairPartition_pairParts h₁ hne₁, pairPartition_pairParts h₂ hne₂] at heq
      exact Finpartition.ext (by ext B; simp only [Finpartition.mem_parts_pairPartition, heq])
    · intro U hU; obtain ⟨B, hB, hUB⟩ := Finset.mem_biUnion.mp hU
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hUB
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      have hxy : {x, y} ⊆ s := hsub.trans (P.le hB)
      exact ⟨Finpartition.pairPartition s x y hxy, mem_joinIrredsBelow.mpr
        ⟨(isAtom_pairPartition hxy hne).supIrred, Finpartition.pairPartition_le_iff.mpr
          ((P.sameBlock_iff x y).mpr ⟨B, hB, hsub (Finset.mem_insert_self _ _),
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)⟩,
        pairPartition_pairParts hxy hne⟩
  rw [hbij, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun B _ ↦ Finset.card_powersetCard 2 B
  · intro B₁ hB₁ B₂ hB₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro U hU₁ hU₂; obtain ⟨hsub₁, hcard₁⟩ := Finset.mem_powersetCard.mp hU₁
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hcard₁ ▸ by omega : 0 < #U)
    exact Finset.disjoint_left.mp (P.disjoint hB₁ hB₂ hne)
      (hsub₁ hz) ((Finset.mem_powersetCard.mp hU₂).1 hz)
private lemma card_joinIrreds_finpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : #(joinIrreds (Finpartition s)) = (#s).choose 2 := by
  rw [← joinIrredsBelow_top, card_joinIrredsBelow_finpartition,
    Finpartition.parts_top hs.ne_empty, Finset.sum_singleton]
private lemma choose2_add_le (a b : ℕ) :
    (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (b + 1 + 1).choose 2 = (b + 1) + (b + 1).choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (b + 1) 1
    have h2 : (a + (b + 1) + 1).choose 2 = (a + b + 1) + (a + b + 1).choose 2 := by
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_one_right]
    omega
private lemma sum_choose2_le_of_nonempty {α : Type*} {T : Finset (Finset α)}
    (hT : T.Nonempty) (hpos : ∀ B ∈ T, 1 ≤ #B) :
    ∑ B ∈ T, (#B).choose 2 ≤ ((∑ B ∈ T, #B) - (#T - 1)).choose 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hT; exact (Finset.notMem_empty x hx).elim
  | insert B T hBT ih =>
    by_cases hTe : T = ∅
    · subst hTe; simp
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
      have ih' := ih hTne fun C hC ↦ hpos C (Finset.mem_insert_of_mem hC)
      have hB1 : 1 ≤ #B := hpos B (Finset.mem_insert_self _ _)
      have hTle : #T ≤ ∑ C ∈ T, #C := by
        simpa using Finset.sum_le_sum (fun C hC ↦ hpos C (Finset.mem_insert_of_mem hC))
      have h1 : 1 ≤ (∑ C ∈ T, #C) - (#T - 1) := by have := hTne.card_pos; omega
      obtain ⟨a, ha⟩ : ∃ a, #B = a + 1 := ⟨#B - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, (∑ C ∈ T, #C) - (#T - 1) = b + 1 :=
        ⟨(∑ C ∈ T, #C) - (#T - 1) - 1, by omega⟩
      rw [Finset.sum_insert hBT, Finset.sum_insert hBT, Finset.card_insert_of_notMem hBT]
      calc (#B).choose 2 + ∑ C ∈ T, (#C).choose 2
          ≤ (a + 1).choose 2 + (b + 1).choose 2 := by rw [← ha, ← hb]; omega
        _ ≤ (a + b + 1).choose 2 := choose2_add_le a b
        _ = (#B + ∑ C ∈ T, #C - (#T + 1 - 1)).choose 2 := by
            congr 1; have := hTne.card_pos; omega
private lemma card_joinIrredsBelow_finpartition_le {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {P : Finpartition s} (hP : P ≠ ⊤) :
    #(joinIrredsBelow (Finpartition s) P) ≤ (#s - 1).choose 2 := by
  rw [card_joinIrredsBelow_finpartition]
  have h2 : 2 ≤ #P.parts := Finpartition.lt_top_iff_two_le_card_parts.mp (lt_top_iff_ne_top.mpr hP)
  refine (sum_choose2_le_of_nonempty (P.parts_nonempty hs.ne_empty)
    fun B hB ↦ (P.nonempty_of_mem_parts hB).card_pos).trans ?_
  rw [P.sum_card_parts]; exact Nat.choose_le_choose 2 (by omega)

private abbrev P5Tuple := ℕ × ℕ × ℕ × ℕ
private def p5At (t : P5Tuple) : ℕ → ℕ
  | 0 => 0 | 1 => t.1 | 2 => t.2.1 | 3 => t.2.2.1 | _ => t.2.2.2
private def p5IdemB (t : P5Tuple) : Bool :=
  p5At t t.1 == t.1 && p5At t t.2.1 == t.2.1 &&
    p5At t t.2.2.1 == t.2.2.1 && p5At t t.2.2.2 == t.2.2.2
private def p5Parts (t : P5Tuple) : ℕ :=
  1 + (if t.1 = 1 then 1 else 0) + (if t.2.1 = 2 then 1 else 0) +
    (if t.2.2.1 = 3 then 1 else 0) + (if t.2.2.2 = 4 then 1 else 0)
private def p5Cnt (t : P5Tuple) (y : ℕ) : ℕ :=
  (if 0 = y then 1 else 0) + (if t.1 = y then 1 else 0) + (if t.2.1 = y then 1 else 0) +
    (if t.2.2.1 = y then 1 else 0) + (if t.2.2.2 = y then 1 else 0)
private def p5Joins (t : P5Tuple) : ℕ :=
  (p5Cnt t 0).choose 2 + (p5Cnt t 1).choose 2 + (p5Cnt t 2).choose 2 +
    (p5Cnt t 3).choose 2 + (p5Cnt t 4).choose 2
private def p5List : List P5Tuple :=
  ((List.range 2).flatMap fun a₁ ↦ (List.range 3).flatMap fun a₂ ↦
    (List.range 4).flatMap fun a₃ ↦ (List.range 5).map fun a₄ ↦ (a₁, a₂, a₃, a₄)).filter
    fun t ↦ p5IdemB t && decide (p5Parts t < 5)
private def p5Fn (t : P5Tuple) (i : Fin 5) : Fin 5 := ⟨p5At t i.1 % 5, Nat.mod_lt _ (by omega)⟩
private noncomputable def p5MinRep (P : Finpartition (Finset.univ : Finset (Fin 5)))
    (i : Fin 5) : Fin 5 := (P.part i).min' ⟨i, P.mem_part (Finset.mem_univ i)⟩
private noncomputable def toP5 (P : Finpartition (Finset.univ : Finset (Fin 5))) : P5Tuple :=
  ((p5MinRep P 1).1, (p5MinRep P 2).1, (p5MinRep P 3).1, (p5MinRep P 4).1)
private lemma p5MinRep_zero (P : Finpartition (Finset.univ : Finset (Fin 5))) : p5MinRep P 0 = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ 0))))
private lemma p5MinRep_eq_iff (P : Finpartition (Finset.univ : Finset (Fin 5))) (i j : Fin 5) :
    p5MinRep P j = p5MinRep P i ↔ j ∈ P.part i := by
  refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
  · have hm : p5MinRep P i ∈ P.part j :=
      h ▸ Finset.min'_mem (P.part j) ⟨j, P.mem_part (Finset.mem_univ j)⟩
    have hpeq := P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i))
      (P.part_mem.mpr (Finset.mem_univ j)) (Finset.min'_mem _ _) hm
    exact hpeq ▸ P.mem_part (Finset.mem_univ j)
  · have hpeq := (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mp hj
    exact le_antisymm (Finset.min'_le _ _ (hpeq ▸ Finset.min'_mem _ _))
      (Finset.min'_le _ _ (hpeq.symm ▸ Finset.min'_mem _ _))
private lemma p5MinRep_idem (P : Finpartition (Finset.univ : Finset (Fin 5))) (i : Fin 5) :
    p5MinRep P (p5MinRep P i) = p5MinRep P i :=
  (p5MinRep_eq_iff P i (p5MinRep P i)).mpr (Finset.min'_mem _ _)
private lemma p5Fn_toP5 (P : Finpartition (Finset.univ : Finset (Fin 5))) (i : Fin 5) :
    p5Fn (toP5 P) i = p5MinRep P i := by
  fin_cases i
  · exact (p5MinRep_zero P).symm
  all_goals exact Fin.ext (Nat.mod_eq_of_lt (p5MinRep P _).isLt)
private lemma ker_p5Fn_toP5 (P : Finpartition (Finset.univ : Finset (Fin 5))) :
    Finpartition.ker (p5Fn (toP5 P)) = P := by
  refine Finpartition.ext_of_part fun i _ ↦ ?_
  rw [Finpartition.part_ker_eq_filter]; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, p5Fn_toP5]; rw [eq_comm, p5MinRep_eq_iff]
private lemma p5At_lt {t : P5Tuple} (hb : t.1 < 2 ∧ t.2.1 < 3 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 5)
    {k : ℕ} (hk : k < 5) : p5At t k < 5 := by
  rcases k with _ | _ | _ | _ | _ <;> simp [p5At] <;> omega
private lemma p5IdemB_eq_forall {t : P5Tuple}
    (hb : t.1 < 2 ∧ t.2.1 < 3 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 5)
    (hi : p5IdemB t = true) (i : Fin 5) : p5Fn t (p5Fn t i) = p5Fn t i := by
  simp only [p5IdemB, Bool.and_eq_true, beq_iff_eq] at hi; rcases hi with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hp (k : Fin 5) : (p5Fn t k).1 = p5At t k.1 := Nat.mod_eq_of_lt (p5At_lt hb k.isLt)
  refine Fin.ext ?_; rw [hp, hp]
  fin_cases i <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h4
private lemma toP5_ker {t : P5Tuple} (hb : t.1 < 2 ∧ t.2.1 < 3 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 5)
    (hi : p5IdemB t = true) : toP5 (Finpartition.ker (p5Fn t)) = t := by
  have hle (i : Fin 5) : p5Fn t i ≤ i := by
    fin_cases i <;> simp [p5Fn, p5At, Fin.le_def] <;> omega
  have hmin (i : Fin 5) : p5MinRep (Finpartition.ker (p5Fn t)) i = p5Fn t i := by
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
    · rw [Finpartition.part_ker_eq_filter, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (p5IdemB_eq_forall hb hi i).symm⟩
    · rw [Finpartition.part_ker_eq_filter, Finset.mem_filter] at hj; exact hj.2 ▸ hle j
  simp only [toP5, hmin, p5Fn]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals exact Nat.mod_eq_of_lt (by simp [p5At]; omega)
private lemma card_parts_toP5 (P : Finpartition (Finset.univ : Finset (Fin 5))) :
    #P.parts = p5Parts (toP5 P) := by
  rw [← Finpartition.card_filter_forall_mem_part_ge P]
  have hmin (x : Fin 5) : (∀ y ∈ P.part x, x ≤ y) ↔ p5MinRep P x = x :=
    ⟨fun h ↦ le_antisymm (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ x)))
      (h _ (Finset.min'_mem _ _)), fun h y hy ↦ h ▸ Finset.min'_le _ _ hy⟩
  simp only [hmin, Finset.card_filter, Fin.sum_univ_five, p5MinRep_zero, ↓reduceIte,
    toP5, p5Parts, Fin.ext_iff]; rfl
private lemma card_joinIrredsBelow_toP5 (P : Finpartition (Finset.univ : Finset (Fin 5))) :
    #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin 5))) P) = p5Joins (toP5 P) := by
  rw [card_joinIrredsBelow_finpartition]
  let F : Fin 5 → Finset (Fin 5) := fun y ↦ Finset.univ.filter (fun j ↦ p5MinRep P j = y)
  have hF_part (y : Fin 5) (hy : p5MinRep P y = y) : F y = P.part y := by
    ext j; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hy, p5MinRep_eq_iff, hy]
  have hF_empty (y : Fin 5) (hy : p5MinRep P y ≠ y) : F y = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ h ↦ hy (h ▸ p5MinRep_idem P j)
  have hbij : ∑ B ∈ P.parts, (#B).choose 2 =
      ∑ y ∈ Finset.univ.filter (fun y : Fin 5 ↦ p5MinRep P y = y), (#(F y)).choose 2 := by
    refine Finset.sum_bij (fun B hB ↦ B.min' (P.nonempty_of_mem_parts hB)) ?_ ?_ ?_ ?_
    · intro B hB; have hpeq := P.part_eq_of_mem hB (Finset.min'_mem _ (P.nonempty_of_mem_parts hB))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p5MinRep, hpeq]⟩
    · intro B₁ hB₁ B₂ hB₂ heq; exact P.eq_of_mem_parts hB₁ hB₂
        (heq ▸ Finset.min'_mem B₁ (P.nonempty_of_mem_parts hB₁))
        (Finset.min'_mem B₂ (P.nonempty_of_mem_parts hB₂))
    · intro y hy; exact ⟨P.part y, P.part_mem.mpr (Finset.mem_univ y), (Finset.mem_filter.mp hy).2⟩
    · intro B hB; have hpeq := P.part_eq_of_mem hB (Finset.min'_mem _ (P.nonempty_of_mem_parts hB))
      rw [hF_part _ (by simp [p5MinRep, hpeq]), hpeq]
  have hsum5 : ∑ y ∈ Finset.univ.filter (fun y : Fin 5 ↦ p5MinRep P y = y), (#(F y)).choose 2 =
      ∑ y : Fin 5, (#(F y)).choose 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
    rw [hF_empty y (by simpa using hy), Finset.card_empty]; rfl
  have hcnt (y : Fin 5) : #(F y) = p5Cnt (toP5 P) y.1 := by
    simp only [F, Finset.card_filter, Fin.sum_univ_five, p5MinRep_zero, toP5, p5Cnt, Fin.ext_iff]
    rfl
  rw [hbij, hsum5, Fin.sum_univ_five, hcnt 0, hcnt 1, hcnt 2, hcnt 3, hcnt 4]; rfl
private lemma list_map_sum_tally (f : ℕ × ℕ → ℂ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p ∈ [(1, 10), (2, 6), (2, 4), (3, 3), (3, 2), (4, 1)]) : (l.map f).sum =
      (l.count (1, 10) : ℂ) * f (1, 10) + (l.count (2, 6) : ℂ) * f (2, 6) +
        (l.count (2, 4) : ℂ) * f (2, 4) + (l.count (3, 3) : ℂ) * f (3, 3) +
        (l.count (3, 2) : ℂ) * f (3, 2) + (l.count (4, 1) : ℂ) * f (4, 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp); have ih' := ih fun p hp ↦ hl p (by simp [hp])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ih'] <;> ring
private lemma sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → ℂ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.nodup_cons] at hl; simp [mt List.mem_toFinset.mp hl.1, ih hl.2]

/-- Explicit formula for the probabilistic zeta function of the partition lattice `Π_5`
(`paper.tex:197`). -/
theorem probZeta_finpartition_five (s : ℂ) :
    probZeta (Finpartition (Finset.univ : Finset (Fin 5))) s =
      1 - 5 * ((5 / 3 : ℂ) ^ (-s)) - 10 * ((5 / 2 : ℂ) ^ (-s)) +
        20 * ((10 / 3 : ℂ) ^ (-s)) + 6 * ((5 : ℂ) ^ (-(s - 1))) -
        6 * ((10 : ℂ) ^ (-(s - 1))) := by
  let term : ℕ × ℕ → ℂ := fun p ↦
    ((-1 : ℂ) ^ (p.1 - 1) * ((p.1 - 1).factorial : ℂ)) * (((10 : ℚ) / (p.2 : ℚ) : ℚ) : ℂ) ^ (-s)
  rw [probZeta_def]
  have hp5_mem : ∀ t : P5Tuple,
      t ∈ p5List ↔ t.1 < 2 ∧ t.2.1 < 3 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 5 ∧
        p5IdemB t = true ∧ p5Parts t < 5 := fun t ↦ by
    simp only [p5List, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨_, h1, ⟨_, h2, ⟨_, h3, ⟨_, h4, rfl⟩⟩⟩⟩, hi, hlt⟩ ↦ ⟨h1, h2, h3, h4, hi, hlt⟩,
      fun ⟨h1, h2, h3, h4, hi, hlt⟩ ↦ ⟨⟨t.1, h1, ⟨t.2.1, h2, ⟨t.2.2.1, h3, ⟨t.2.2.2, h4, rfl⟩⟩⟩⟩,
        hi, hlt⟩⟩
  have hbij :
      (∑ P ∈ Finset.univ.erase (⊥ : Finpartition (Finset.univ : Finset (Fin 5))),
        (IncidenceAlgebra.mu ℤ P ⊤ : ℂ) *
          (indexJoinIrreds (Finpartition (Finset.univ : Finset (Fin 5))) P : ℂ) ^ (-s)) =
        ∑ t ∈ p5List.toFinset, term (p5Parts t, p5Joins t) := by
    refine Finset.sum_bij (fun P _ ↦ toP5 P) ?_ ?_ ?_ ?_
    · intro P hP; rw [List.mem_toFinset, hp5_mem]
      refine ⟨Nat.lt_succ_of_le (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ 1))),
        Nat.lt_succ_of_le (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ 2))),
        Nat.lt_succ_of_le (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ 3))),
        (p5MinRep P 4).isLt, ?_, ?_⟩
      · have hid (k : Fin 5) : (p5MinRep P (p5MinRep P k)).1 = (p5MinRep P k).1 :=
          congrArg Fin.val (p5MinRep_idem P k)
        have hAt (k : Fin 5) : p5At (toP5 P) k.1 = (p5MinRep P k).1 := by
          fin_cases k <;> simp [p5At, toP5, p5MinRep_zero]
        simp only [p5IdemB, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨by simpa [toP5] using (hAt (p5MinRep P 1)).trans (hid 1),
          by simpa [toP5] using (hAt (p5MinRep P 2)).trans (hid 2)⟩,
          by simpa [toP5] using (hAt (p5MinRep P 3)).trans (hid 3)⟩,
          by simpa [toP5] using (hAt (p5MinRep P 4)).trans (hid 4)⟩
      · rw [← card_parts_toP5 P]
        simpa using Finpartition.bot_lt_iff_card_parts_lt.mp
          (bot_lt_iff_ne_bot.mpr (Finset.mem_erase.mp hP).1)
    · intro P₁ _ P₂ _ heq; rw [← ker_p5Fn_toP5 P₁, ← ker_p5Fn_toP5 P₂, heq]
    · intro t ht; rw [List.mem_toFinset, hp5_mem] at ht
      rcases ht with ⟨h1, h2, h3, h4, hi, hlt⟩
      have hb : t.1 < 2 ∧ t.2.1 < 3 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 5 := ⟨h1, h2, h3, h4⟩
      refine ⟨Finpartition.ker (p5Fn t),
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, toP5_ker hb hi⟩
      intro hbot; have hcard : #(Finpartition.ker (p5Fn t)).parts = 5 := by simp [hbot]
      rw [card_parts_toP5, toP5_ker hb hi] at hcard; omega
    · intro P _; rw [IncidenceAlgebra.mu_top_finpartition Finset.univ_nonempty P,
        indexJoinIrreds_def, card_joinIrreds_finpartition Finset.univ_nonempty,
        card_joinIrredsBelow_toP5, card_parts_toP5]; simp [term, Nat.choose]
  have hnodup : p5List.Nodup := by decide
  let pairs := p5List.map fun t ↦ (p5Parts t, p5Joins t)
  have hall : pairs.all (· ∈ ([(1, 10), (2, 6), (2, 4), (3, 3), (3, 2), (4, 1)] :
      List (ℕ × ℕ))) = true := by decide
  have hcnt : pairs.count (1, 10) = 1 ∧ pairs.count (2, 6) = 5 ∧ pairs.count (2, 4) = 10 ∧
      pairs.count (3, 3) = 10 ∧ pairs.count (3, 2) = 15 ∧ pairs.count (4, 1) = 10 := by decide
  rw [hbij, sum_toFinset_eq_map_sum p5List hnodup,
    show (p5List.map fun t ↦ term (p5Parts t, p5Joins t)) = pairs.map term by simp [pairs],
    list_map_sum_tally term _ (fun p hp ↦ by simpa using List.all_eq_true.mp hall p hp),
    hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2.1, hcnt.2.2.2.2.2]
  have hcpow (a : ℂ) (ha : a ≠ 0) : a ^ (-(s - 1)) = a * a ^ (-s) := by
    rw [show -(s - 1) = 1 + (-s) by ring, Complex.cpow_add _ _ ha, Complex.cpow_one]
  rw [hcpow 5 (by norm_num), hcpow 10 (by norm_num)]
  simp only [term]; norm_num [Nat.factorial]; ring
private lemma splitPartition_zero_facts {n : ℕ} (hn : 5 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    let s : Finset (Fin n) := Finset.univ
    let P₀ := Finpartition.splitPartition s {0}
      (Finset.singleton_nonempty _) (Finset.subset_univ _)
    P₀ ≠ ⊥ ∧ P₀ ≠ ⊤ ∧ #(joinIrredsBelow (Finpartition s) P₀) = (n - 1).choose 2 ∧
      ¬ #(joinIrredsBelow (Finpartition s) P₀) ∣ #(joinIrreds (Finpartition s)) := by
  have : NeZero n := ⟨by omega⟩
  let s : Finset (Fin n) := Finset.univ
  let P₀ := Finpartition.splitPartition s {0} (Finset.singleton_nonempty _) (Finset.subset_univ _)
  have hs0 : (s \ {0}).Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  have hne_parts : ({0} : Finset (Fin n)) ≠ s \ {0} := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc; omega
  have hparts : #P₀.parts = 2 := by
    rw [Finpartition.parts_splitPartition hs0, Finset.card_pair hne_parts]
  have hbot : P₀ ≠ ⊥ := (Finpartition.bot_lt_iff_card_parts_lt.mpr (by
    rw [hparts, Finset.card_univ, Fintype.card_fin]; omega)).ne'
  have htop : P₀ ≠ ⊤ := (Finpartition.lt_top_iff_two_le_card_parts.mpr (by rw [hparts])).ne
  have hjP₀ : #(joinIrredsBelow (Finpartition s) P₀) = (n - 1).choose 2 := by
    rw [card_joinIrredsBelow_finpartition, Finpartition.parts_splitPartition hs0,
      Finset.sum_pair hne_parts, Finset.card_singleton,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]; simp
  have hndvd : ¬ #(joinIrredsBelow (Finpartition s) P₀) ∣ #(joinIrreds (Finpartition s)) := by
    rw [hjP₀, card_joinIrreds_finpartition ⟨0, Finset.mem_univ _⟩,
      Finset.card_univ, Fintype.card_fin]
    have hrec : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring
    rw [hrec, Nat.dvd_add_right (dvd_refl _)]; intro hdvd
    have hle : (n - 1).choose 2 ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : (n - 1).choose 2 * 2 = (n - 1) * (n - 2) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n - 1)).two_dvd
    have hlt : (n - 1) * 2 < (n - 1) * (n - 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  exact ⟨hbot, htop, hjP₀, hndvd⟩

/-- The partition lattice `Π_n` is strongly coset-like if and only if `n ≤ 4`
(`paper.tex:253–255`). -/
theorem stronglyCosetLike_finpartition_iff (n : ℕ) :
    StronglyCosetLike (Finpartition (Finset.univ : Finset (Fin n))) ↔ n ≤ 4 := by
  refine ⟨fun h ↦ ?_, fun hn P hP ↦ ?_⟩
  · by_contra hgt; obtain ⟨hbot, -, -, hndvd⟩ := splitPartition_zero_facts (Nat.lt_of_not_ge hgt)
    exact hndvd (h _ hbot)
  · by_cases htop : P = ⊤
    · subst htop; rw [joinIrredsBelow_top]
    · have hlt_card : #P.parts < n := by
        simpa using Finpartition.bot_lt_iff_card_parts_lt.mp (bot_lt_iff_ne_bot.mpr hP)
      have h2_card : 2 ≤ #P.parts :=
        Finpartition.lt_top_iff_two_le_card_parts.mp (lt_top_iff_ne_top.mpr htop)
      have hs_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hpos : 1 ≤ #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin n))) P) :=
        card_joinIrredsBelow_pos hP
      have hle : #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin n))) P) ≤
          (n - 1).choose 2 := by simpa using card_joinIrredsBelow_finpartition_le hs_ne htop
      rw [card_joinIrreds_finpartition hs_ne, Finset.card_univ, Fintype.card_fin]
      rcases eq_or_ne n 3 with rfl | hne3
      · have h1 : #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin 3))) P) = 1 := by
          norm_num [Nat.choose] at hle; omega
        rw [h1]; exact one_dvd _
      · have h4 : n = 4 := by omega
        subst h4; norm_num [Nat.choose] at hle ⊢
        rcases (by omega :
            #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin 4))) P) = 1 ∨
            #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin 4))) P) = 2 ∨
            #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin 4))) P) = 3) with
          hj | hj | hj <;> rw [hj] <;> norm_num

/-- The partition lattice `Π_n` is weakly coset-like if and only if `n ≤ 4`
(`paper.tex:265–267`). -/
theorem weaklyCosetLike_finpartition_iff (n : ℕ) :
    WeaklyCosetLike (Finpartition (Finset.univ : Finset (Fin n))) ↔ n ≤ 4 := by
  refine ⟨fun hw ↦ ?_, fun hn ↦
    stronglyCosetLike_imp_weaklyCosetLike ((stronglyCosetLike_finpartition_iff n).mpr hn)⟩
  by_contra hgt; have hn5 : 5 ≤ n := Nat.lt_of_not_ge hgt
  have : NeZero n := ⟨by omega⟩
  let s : Finset (Fin n) := Finset.univ
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  let P₀ := Finpartition.splitPartition s {0} (Finset.singleton_nonempty _) (Finset.subset_univ _)
  obtain ⟨hbot, htop, hjP₀, hndvd⟩ := splitPartition_zero_facts hn5
  let _ : Nontrivial (Finpartition s) := ⟨⟨P₀, ⊥, hbot⟩⟩
  refine not_weaklyCosetLike_of_max_joinIrredsBelow hbot htop (fun Q _ hQ_top ↦ ?_) hndvd hw
  rw [hjP₀]; simpa [s] using card_joinIrredsBelow_finpartition_le hs_ne hQ_top

end PartitionLatticeCosetLike

end

end Papers.arxiv_2112_13766
