module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.BetaPerturbation

/-!
# Section 3.3 Two-Stage Special Perturbations (`g ↦ σ ↦ θ`, `(C1)–(C6)`, `arXiv:2104.03999`)

Two-stage piecewise-affine perturbation theorem for circle maps admitting a nice piecewise affine
lift `IsNicePALift G` (`exists_specialPerturbation_of_isNicePALift`): takes Stage-1 `g ↦ σ` from
`BetaPerturbation`, chooses rational parameters for $\Psi[\varepsilon, a', d, e, h']$ separating
the inner endpoints from the rational vertex images of `σ` (`Eq. e:23`, `Eq. a:3`), glues `θ`,
constructs the refined `MarkedCirclePartition Q` with `MarkedPartitionInQPi Q` and `P₀ ≺ Q`, and
verifies `dist θ g < ρ`, `(C1)–(C6)`, `lift_span_lt`, `Eq. e:9`, and conditional Lebesgue measure
preservation, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03999».exists_specialPerturbation_of_isNicePALift`: full Section 3.3
  two-step perturbation `g ↦ σ ↦ θ` satisfying `(C1)–(C6)`, `MarkedPartitionInQPi Q`, `P₀ ≺ Q`,
  `Eq. e:9`, and conditional Lebesgue measure preservation.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{sec:PartitionsSpecialPerturbations}`, `\label{e:7}`, `\label{e:9}`,
    `\label{e:6}`, `\label{e:8}`, `\label{e:23}`, `\label{a:3}`, `(C1)–(C5)`, `(C6)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

section Stage2Helpers

private lemma posAffineMap_image_Icc {q₀ q₁ u v : ℝ} (hq : q₀ < q₁) :
    posAffineMap q₀ q₁ 0 1 '' Set.Icc (posAffineMap 0 1 q₀ q₁ u) (posAffineMap 0 1 q₀ q₁ v) =
      Set.Icc u v := by
  have hL : ∀ t : ℝ, posAffineMap q₀ q₁ 0 1 (posAffineMap 0 1 q₀ q₁ t) = t := fun t ↦ by
    have hne : q₁ - q₀ ≠ 0 := (sub_pos.mpr hq).ne'
    simp only [posAffineMap_def, zero_add, sub_zero, div_one]; field_simp; ring
  have hmono : Monotone (posAffineMap 0 1 q₀ q₁) := fun x y hxy ↦ by
    simp only [posAffineMap_def, sub_zero, div_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (sub_pos.mpr hq).le) q₀
  have hmono' : Monotone (posAffineMap q₀ q₁ 0 1) := fun x y hxy ↦ by
    simp only [posAffineMap_def, zero_add, sub_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxy q₀)
      (div_nonneg zero_le_one (sub_pos.mpr hq).le)
  ext t
  refine ⟨?_, fun ht ↦ ⟨posAffineMap 0 1 q₀ q₁ t, ⟨hmono ht.1, hmono ht.2⟩, hL t⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨by simpa [hL u] using hmono' hx.1, by simpa [hL v] using hmono' hx.2⟩

private lemma orientAffineMap_image_Icc_mid (pos : Bool) {c d eps : ℝ} (hcd : c ≤ d)
    (heps : eps ≤ 1 - eps) :
    orientAffineMap pos 0 1 c d '' Set.Icc eps (1 - eps) =
      Set.Icc (c + eps * (d - c)) (d - eps * (d - c)) := by
  ext y
  cases pos
  · simp only [Set.mem_image, Set.mem_Icc, orientAffineMap_false, negAffineMap_def,
      sub_zero, div_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    · intro hy
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · exact ⟨1 / 2, ⟨by linarith, by linarith⟩, by linarith⟩
      · refine ⟨(d - y) / (d - c), ⟨?_, ?_⟩, ?_⟩
        · rw [le_div_iff₀ (sub_pos.mpr hlt)]; linarith [hy.2]
        · rw [div_le_iff₀ (sub_pos.mpr hlt)]; linarith [hy.1]
        · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; ring
  · simp only [Set.mem_image, Set.mem_Icc, orientAffineMap_true, posAffineMap_def,
      sub_zero, div_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · intro hy
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · exact ⟨1 / 2, ⟨by linarith, by linarith⟩, by linarith⟩
      · refine ⟨(y - c) / (d - c), ⟨?_, ?_⟩, ?_⟩
        · rw [le_div_iff₀ (sub_pos.mpr hlt)]; linarith [hy.1]
        · rw [div_le_iff₀ (sub_pos.mpr hlt)]; linarith [hy.2]
        · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; ring

private lemma theta_image_circleIcc_eq {Theta : ℝ → ℝ} {θ : CircleMap}
    (hTheta : IsCircleMapLift Theta θ) {u v : ℝ} :
    θ '' circleIcc u v = ((↑) : ℝ → UnitAddCircle) '' (Theta '' Set.Icc u v) := by
  rw [circleIcc_def, ← Set.image_comp,
    show θ ∘ ((↑) : ℝ → UnitAddCircle) = ((↑) : ℝ → UnitAddCircle) ∘ Theta from
      funext fun x ↦ (hTheta.semiconj x).symm,
    Set.image_comp]

private lemma dist_coe_lt_of_mem_circleIcc_collar {z₀ w : UnitAddCircle} {u₀ u₁ q_ref μ : ℝ}
    (hu₀ : q_ref - μ < u₀) (hu₁ : u₁ < q_ref + μ) (hz₀ : z₀ = (q_ref : UnitAddCircle))
    (hw : w ∈ circleIcc u₀ u₁) : dist w z₀ < μ := by
  obtain ⟨t, ht, rfl⟩ := (mem_circleIcc_iff u₀ u₁ w).mp hw
  have h1 := UnitAddCircle.dist_coe_le_abs_add_int_sub t q_ref 0
  rw [Int.cast_zero, add_zero] at h1
  have habs : |t - q_ref| < μ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hz₀]
  exact h1.trans_lt habs

private lemma a_lt_q_local (P : MarkedCirclePartition) (i : Fin P.size) : P.a i < P.q i.succ :=
  ((P.a_lt_b i).trans (P.b_lt_c i)).trans ((P.c_lt_d i).trans (P.d_lt i))

private lemma q_lt_d_local (P : MarkedCirclePartition) (i : Fin P.size) : P.q i.castSucc < P.d i :=
  ((P.lt_a i).trans (P.a_lt_b i)).trans (P.b_lt_c i) |>.trans (P.c_lt_d i)

private lemma q_lt_b_local (P : MarkedCirclePartition) (i : Fin P.size) : P.q i.castSucc < P.b i :=
  (P.lt_a i).trans (P.a_lt_b i)

private lemma c_lt_q_local (P : MarkedCirclePartition) (i : Fin P.size) : P.c i < P.q i.succ :=
  (P.c_lt_d i).trans (P.d_lt i)

private lemma circleIcc_union_of_le_local {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    circleIcc u v ∪ circleIcc v w = circleIcc u w := by
  rw [circleIcc_def, circleIcc_def, circleIcc_def, ← Set.image_union,
    Set.Icc_union_Icc_eq_Icc huv hvw]

private lemma k_prev_shift_mem_local (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q (P.prev i).succ + ((if i.val = 0 then (-1 : ℤ) else 0) : ℤ) = P.q i.castSucc := by
  rw [P.q_prev_succ_eq]; split_ifs <;> simp

private lemma k_next_shift_mem_local (P : MarkedCirclePartition) (i : Fin P.size) :
    P.q (P.next i).castSucc + ((if i.val + 1 = P.size then (1 : ℤ) else 0) : ℤ) =
      P.q i.succ := by
  rw [P.q_succ_eq_next]; split_ifs <;> simp

private lemma left_collar_eq_local (P : MarkedCirclePartition) (i : Fin P.size) :
    let k : ℤ := if i.val = 0 then -1 else 0
    P.c (P.prev i) + k ≤ P.q i.castSucc ∧ (P.R2 (P.prev i) ∪ P.R1 (P.prev i)) ∪
      (P.L1 i ∪ P.L2 i) = circleIcc (P.c (P.prev i) + k) (P.b i) := by
  intro k; have h := k_prev_shift_mem_local P i
  have hle : P.c (P.prev i) + k ≤ P.q i.castSucc := by linarith [c_lt_q_local P (P.prev i)]
  exact ⟨hle, by rw [P.R2_union_R1, ← circleIcc_add_int _ _ k, h, P.L1_union_L2 i,
    circleIcc_union_of_le_local hle (q_lt_b_local P i).le]⟩

private lemma right_collar_eq_local (P : MarkedCirclePartition) (i : Fin P.size) :
    let k : ℤ := if i.val + 1 = P.size then 1 else 0
    P.q i.succ ≤ P.b (P.next i) + k ∧ (P.R2 i ∪ P.R1 i) ∪
      (P.L1 (P.next i) ∪ P.L2 (P.next i)) = circleIcc (P.c i) (P.b (P.next i) + k) := by
  intro k; have h := k_next_shift_mem_local P i
  have hle : P.q i.succ ≤ P.b (P.next i) + k := by linarith [q_lt_b_local P (P.next i)]
  exact ⟨hle, by rw [P.L1_union_L2, ← circleIcc_add_int _ _ k, h, P.R2_union_R1 i,
    circleIcc_union_of_le_local (c_lt_q_local P i).le hle]⟩

private lemma stage2_subdiv_chain {M : ℕ} {p₀ : ℝ} {q : Fin (M + 1) → ℝ}
    (hq_sub : Order.IsStrictIntervalSubdivision q p₀ (p₀ + 1))
    {eps_v a'_v d_v e_v h'_v : ℝ} (hpsi : PsiParams eps_v a'_v d_v e_v h'_v) (j : Fin M) :
    q j.castSucc < posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3) ∧
    posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3) <
      posAffineMap 0 1 (q j.castSucc) (q j.succ) d_v ∧
    posAffineMap 0 1 (q j.castSucc) (q j.succ) d_v <
      posAffineMap 0 1 (q j.castSucc) (q j.succ) e_v ∧
    posAffineMap 0 1 (q j.castSucc) (q j.succ) e_v <
      posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3) ∧
    posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3) < q j.succ := by
  have hpsi_sub := isStrictIntervalSubdivision_psiNodes hpsi
  have hpos : 0 < q j.succ - q j.castSucc := sub_pos.mpr (hq_sub.apply_castSucc_lt_succ j)
  have hmono : StrictMono (posAffineMap 0 1 (q j.castSucc) (q j.succ)) := fun u v huv ↦ by
    simp only [posAffineMap_def, sub_zero, div_one]
    linarith [mul_lt_mul_of_pos_left huv hpos]
  have h0 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v 0) = q j.castSucc := by
    rw [psiNodes_def]; simp
  have h1 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v ⟨11, by decide⟩) = q j.succ := by
    rw [psiNodes_def]; simp
  have h4 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v ⟨4, by decide⟩) =
      posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3) := by
    rw [psiNodes_def]; rfl
  have h5 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v ⟨5, by decide⟩) =
      posAffineMap 0 1 (q j.castSucc) (q j.succ) d_v := by
    rw [psiNodes_def]; rfl
  have h6 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v ⟨6, by decide⟩) =
      posAffineMap 0 1 (q j.castSucc) (q j.succ) e_v := by
    rw [psiNodes_def]; rfl
  have h7 : posAffineMap 0 1 (q j.castSucc) (q j.succ)
      (psiNodes eps_v a'_v d_v e_v h'_v ⟨7, by decide⟩) =
      posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3) := by
    rw [psiNodes_def]; rfl
  have hlt04 := hmono (hpsi_sub.strictMono (by decide : (0 : Fin 12) < ⟨4, by decide⟩))
  have hlt45 :=
    hmono (hpsi_sub.strictMono (by decide : (⟨4, by decide⟩ : Fin 12) < ⟨5, by decide⟩))
  have hlt56 :=
    hmono (hpsi_sub.strictMono (by decide : (⟨5, by decide⟩ : Fin 12) < ⟨6, by decide⟩))
  have hlt67 :=
    hmono (hpsi_sub.strictMono (by decide : (⟨6, by decide⟩ : Fin 12) < ⟨7, by decide⟩))
  have hlt7B :=
    hmono (hpsi_sub.strictMono (by decide : (⟨7, by decide⟩ : Fin 12) < ⟨11, by decide⟩))
  rw [h0] at hlt04; rw [h4] at hlt04 hlt45; rw [h5] at hlt45 hlt56
  rw [h6] at hlt56 hlt67; rw [h7] at hlt67 hlt7B; rw [h1] at hlt7B
  exact ⟨hlt04, hlt45, hlt56, hlt67, hlt7B⟩

private lemma stage2_sigma_img {M : ℕ} {p₀ : ℝ} {q : Fin (M + 1) → ℝ}
    (hq_sub : Order.IsStrictIntervalSubdivision q p₀ (p₀ + 1))
    {c_j d_j : Fin M → ℝ} {s_j : Fin M → Bool} {Sigma : ℝ → ℝ} {σ : CircleMap}
    (hc_lt_d : ∀ j : Fin M, c_j j < d_j j)
    (hSigma_lift : IsCircleMapLift Sigma σ)
    (hSigma_subcell : ∀ (j : Fin M), ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
      Sigma x = orientAffineMap (s_j j) (q j.castSucc) (q j.succ) (c_j j) (d_j j) x)
    (j : Fin M) :
    σ '' circleIcc (q j.castSucc) (q j.succ) = circleIcc (c_j j) (d_j j) := by
  rw [theta_image_circleIcc_eq hSigma_lift, circleIcc_def]
  congr 1
  have heq_on : Set.EqOn Sigma
      (fun x ↦ orientAffineMap (s_j j) 0 1 (c_j j) (d_j j)
        (posAffineMap (q j.castSucc) (q j.succ) 0 1 x))
      (Set.Icc (q j.castSucc) (q j.succ)) := fun x hx ↦ by
    rw [hSigma_subcell j x hx]
    exact (orientAffineMap_zero_one_comp_posAffineMap (s_j j) (q j.castSucc) (q j.succ)
      (c_j j) (d_j j) x).symm
  have heq_fn :
      (fun x ↦ orientAffineMap (s_j j) 0 1 (c_j j) (d_j j)
        (posAffineMap (q j.castSucc) (q j.succ) 0 1 x)) =
        orientAffineMap (s_j j) 0 1 (c_j j) (d_j j) ∘
          posAffineMap (q j.castSucc) (q j.succ) 0 1 := rfl
  have hpos_Icc : posAffineMap (q j.castSucc) (q j.succ) 0 1 ''
      Set.Icc (q j.castSucc) (q j.succ) = Set.Icc (0 : ℝ) 1 := by
    have h := posAffineMap_image_Icc (hq_sub.apply_castSucc_lt_succ j) (u := 0) (v := 1)
    simpa only [posAffineMap_left, posAffineMap_right (zero_ne_one' ℝ)] using h
  rw [heq_on.image_eq, heq_fn, Set.image_comp, hpos_Icc,
    orientAffineMap_image_Icc (hc_lt_d j).le (s_j j)]

private lemma stage2Theta {g : CircleMap} {G : ℝ → ℝ} (hG_lift : IsCircleMapLift G g)
    {M : ℕ} (hM : 0 < M) {p₀ : ℝ} {d : ℤ} {q : Fin (M + 1) → ℝ}
    (hq_sub : Order.IsStrictIntervalSubdivision q p₀ (p₀ + 1))
    {c_j d_j : Fin M → ℝ} {s_j : Fin M → Bool} {Sigma : ℝ → ℝ}
    {eps_v a'_v d_v e_v h'_v ρ : ℝ} (hρ : 0 < ρ)
    (hpsi : PsiParams eps_v a'_v d_v e_v h'_v)
    (hc_lt_d : ∀ j : Fin M, c_j j < d_j j)
    (hspan_lt : ∀ j : Fin M, d_j j - c_j j < min (ρ / 2) (1 / 16))
    (hG_cell : ∀ (j : Fin M), ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
      G x ∈ Set.Icc (c_j j) (d_j j))
    (hSigma_deg : ∀ x : ℝ, Sigma (x + 1) = Sigma x + d)
    (hSigma_subcell : ∀ (j : Fin M), ∀ x ∈ Set.Icc (q j.castSucc) (q j.succ),
      Sigma x = orientAffineMap (s_j j) (q j.castSucc) (q j.succ) (c_j j) (d_j j) x)
    (hSigma_lmp : MeasurePreserving g volume volume → IsCircleLMPLift Sigma) :
    ∃ θ : CircleMap,
      (MeasurePreserving g volume volume → MeasurePreserving θ volume volume) ∧
      dist θ g < ρ ∧
      (∀ j : Fin M, θ '' circleIcc (q j.castSucc) (q j.succ) = circleIcc (c_j j) (d_j j)) ∧
      (∀ j : Fin M,
        θ '' circleIcc (q j.castSucc)
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3)) =
        θ '' circleIcc (q j.castSucc) (q j.succ)) ∧
      (∀ j : Fin M,
        θ '' circleIcc (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3))
          (q j.succ) =
        θ '' circleIcc (q j.castSucc) (q j.succ)) ∧
      (∀ j : Fin M,
        θ '' circleIcc
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3))
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3)) =
        circleIcc (c_j j + eps_v * (d_j j - c_j j)) (d_j j - eps_v * (d_j j - c_j j))) ∧
      (∀ j : Fin M, ∃ a b : ℝ,
        b - a < 1 / 4 ∧ circleMapLift θ '' Set.Icc (q j.castSucc) (q j.succ) ⊆ Set.Icc a b) := by
  have heps_le : eps_v ≤ 1 - eps_v := hpsi.eps_lt_one_sub_eps.le
  let thetaPiece : Fin M → ℝ → ℝ := fun j x ↦
    orientAffineMap (s_j j) 0 1 (c_j j) (d_j j)
      (psiReal eps_v a'_v d_v e_v h'_v (posAffineMap (q j.castSucc) (q j.succ) 0 1 x))
  have htheta_left : ∀ j : Fin M, thetaPiece j (q j.castSucc) = Sigma (q j.castSucc) := fun j ↦ by
    dsimp only [thetaPiece]
    rw [posAffineMap_left, psiReal_zero hpsi,
      hSigma_subcell j (q j.castSucc) ⟨le_rfl, (hq_sub.apply_castSucc_lt_succ j).le⟩]
    have hcomp := orientAffineMap_zero_one_comp_posAffineMap (s_j j) (q j.castSucc) (q j.succ)
      (c_j j) (d_j j) (q j.castSucc)
    rw [posAffineMap_left] at hcomp
    exact hcomp
  have htheta_right : ∀ j : Fin M, thetaPiece j (q j.succ) = Sigma (q j.succ) := fun j ↦ by
    dsimp only [thetaPiece]
    rw [posAffineMap_right (hq_sub.apply_castSucc_lt_succ j).ne, psiReal_one hpsi,
      hSigma_subcell j (q j.succ) ⟨(hq_sub.apply_castSucc_lt_succ j).le, le_rfl⟩]
    have hcomp := orientAffineMap_zero_one_comp_posAffineMap (s_j j) (q j.castSucc) (q j.succ)
      (c_j j) (d_j j) (q j.succ)
    rw [posAffineMap_right (hq_sub.apply_castSucc_lt_succ j).ne] at hcomp
    exact hcomp
  have htheta_match : ∀ j : Fin M, ∀ hj : j.val + 1 < M,
      thetaPiece j (q j.succ) =
        thetaPiece ⟨j.val + 1, hj⟩ (q (⟨j.val + 1, hj⟩ : Fin M).castSucc) := fun j hj ↦ by
    rw [htheta_right j, htheta_left ⟨j.val + 1, hj⟩]
    rfl
  let Theta₀ : ℝ → ℝ := glueOnSubdivision q thetaPiece
  have hTheta₀_cont : ContinuousOn Theta₀ (Set.Icc p₀ (p₀ + 1)) :=
    continuousOn_glueOnSubdivision hM hq_sub htheta_match fun j ↦
      ((continuous_orientAffineMap _ _ _ _ _).comp
        ((continuous_psiReal hpsi).comp (continuous_posAffineMap _ _ _ _))).continuousOn
  have hTheta₀_deg : Theta₀ (p₀ + 1) = Theta₀ p₀ + (d : ℝ) := by
    let jL : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
    let j0 : Fin M := ⟨0, hM⟩
    have hjL_succ : jL.succ = Fin.last M := Fin.ext (by simp [jL]; omega)
    have hj0_cast : j0.castSucc = 0 := Fin.ext rfl
    have h0_mem : p₀ ∈ Set.Icc (q j0.castSucc) (q j0.succ) := by
      rw [hj0_cast, hq_sub.isIntervalSubdivision.apply_zero]
      exact ⟨le_rfl, (hq_sub.isIntervalSubdivision.apply_zero ▸ hj0_cast ▸
        hq_sub.apply_castSucc_lt_succ j0).le⟩
    have h1_mem : p₀ + 1 ∈ Set.Icc (q jL.castSucc) (q jL.succ) := by
      rw [hjL_succ, hq_sub.isIntervalSubdivision.apply_last]
      exact ⟨(hq_sub.isIntervalSubdivision.apply_last ▸ hjL_succ ▸
        hq_sub.apply_castSucc_lt_succ jL).le, le_rfl⟩
    dsimp only [Theta₀]
    calc glueOnSubdivision q thetaPiece (p₀ + 1)
        = thetaPiece jL (q jL.succ) := by
            rw [glueOnSubdivision_eq_piece hq_sub.strictMono htheta_match jL h1_mem,
              hjL_succ, hq_sub.isIntervalSubdivision.apply_last]
      _ = Sigma (p₀ + 1) := by
            rw [htheta_right jL, hjL_succ, hq_sub.isIntervalSubdivision.apply_last]
      _ = Sigma p₀ + (d : ℝ) := hSigma_deg p₀
      _ = thetaPiece j0 (q j0.castSucc) + (d : ℝ) := by
            rw [htheta_left j0, hj0_cast, hq_sub.isIntervalSubdivision.apply_zero]
      _ = glueOnSubdivision q thetaPiece p₀ + (d : ℝ) := by
            rw [glueOnSubdivision_eq_piece hq_sub.strictMono htheta_match j0 h0_mem,
              hj0_cast, hq_sub.isIntervalSubdivision.apply_zero]
  let Theta : ℝ → ℝ := shiftedPeriodicLift p₀ d Theta₀
  have hTheta_cont : Continuous Theta := continuous_shiftedPeriodicLift hTheta₀_cont hTheta₀_deg
  have hTheta_deg : ∀ x : ℝ, Theta (x + 1) = Theta x + (d : ℝ) :=
    shiftedPeriodicLift_add_one p₀ d Theta₀
  have hTheta_Icc : ∀ x ∈ Set.Icc p₀ (p₀ + 1), Theta x = Theta₀ x := fun x hx ↦
    shiftedPeriodicLift_eq_of_mem_Icc hTheta₀_deg hx
  let θ : CircleMap := liftToCircleMap Theta hTheta_cont hTheta_deg
  have hTheta_lift : IsCircleMapLift Theta θ := by
    rw [show (θ : UnitAddCircle → UnitAddCircle) = liftToCircle Theta from
      funext (liftToCircleMap_apply Theta hTheta_cont hTheta_deg)]
    exact isCircleMapLift_liftToCircle hTheta_cont hTheta_deg
  have hTheta_piece : ∀ (j : Fin M) (x : ℝ), x ∈ Set.Icc (q j.castSucc) (q j.succ) →
      Theta x = thetaPiece j x := fun j x hx ↦ by
    have hx_p₀ : x ∈ Set.Icc p₀ (p₀ + 1) :=
      ⟨(hq_sub.isIntervalSubdivision.mem_Icc j.castSucc).1.trans hx.1,
       hx.2.trans (hq_sub.isIntervalSubdivision.mem_Icc j.succ).2⟩
    rw [hTheta_Icc x hx_p₀]
    dsimp only [Theta₀]
    exact glueOnSubdivision_eq_piece hq_sub.strictMono htheta_match j hx
  have hTheta_img_cell : ∀ (j : Fin M) (u v : ℝ),
      (thetaPiece j '' Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) u)
        (posAffineMap 0 1 (q j.castSucc) (q j.succ) v)) =
      (orientAffineMap (s_j j) 0 1 (c_j j) (d_j j) ''
        (psiReal eps_v a'_v d_v e_v h'_v '' Set.Icc u v)) := fun j u v ↦ by
    change (orientAffineMap (s_j j) 0 1 (c_j j) (d_j j) ∘
        psiReal eps_v a'_v d_v e_v h'_v ∘ posAffineMap (q j.castSucc) (q j.succ) 0 1) '' _ = _
    rw [Set.image_comp, Set.image_comp, posAffineMap_image_Icc (hq_sub.apply_castSucc_lt_succ j)]
  have hθ_img_arc : ∀ j : Fin M,
      θ '' circleIcc (q j.castSucc) (q j.succ) = circleIcc (c_j j) (d_j j) := fun j ↦ by
    rw [theta_image_circleIcc_eq hTheta_lift, circleIcc_def]
    congr 1
    have heq_on : Set.EqOn Theta (thetaPiece j) (Set.Icc (q j.castSucc) (q j.succ)) :=
      fun x hx ↦ hTheta_piece j x hx
    rw [heq_on.image_eq,
      show Set.Icc (q j.castSucc) (q j.succ) =
          Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) 0)
            (posAffineMap 0 1 (q j.castSucc) (q j.succ) 1) by
        simp only [posAffineMap_left, posAffineMap_right (zero_ne_one' ℝ)],
      hTheta_img_cell j 0 1, psiReal_image_Icc hpsi,
      orientAffineMap_image_Icc (hc_lt_d j).le (s_j j)]
  refine ⟨θ, ?_, ?_, hθ_img_arc, ?_, ?_, ?_, ?_⟩
  · intro hg_mp
    have hSigma_lmp' : IsCircleLMPLift Sigma := hSigma_lmp hg_mp
    have hTheta_lam : ∀ j : Fin M,
        LambdaEquivOn (Set.Icc (q j.castSucc) (q j.succ)) Theta Sigma := fun j ↦ by
      rw [lambdaEquivOn_iff]; intro A hA
      have hpre1 : Theta ⁻¹' A ∩ Set.Icc (q j.castSucc) (q j.succ) =
          thetaPiece j ⁻¹' A ∩ Set.Icc (q j.castSucc) (q j.succ) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨hAx, hx⟩ ↦ ⟨hTheta_piece j x hx ▸ hAx, hx⟩,
          fun ⟨hAx, hx⟩ ↦ ⟨(hTheta_piece j x hx).symm ▸ hAx, hx⟩⟩
      have hpre2 : Sigma ⁻¹' A ∩ Set.Icc (q j.castSucc) (q j.succ) =
          orientAffineMap (s_j j) (q j.castSucc) (q j.succ) (c_j j) (d_j j) ⁻¹' A ∩
            Set.Icc (q j.castSucc) (q j.succ) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨hAx, hx⟩ ↦ ⟨hSigma_subcell j x hx ▸ hAx, hx⟩,
          fun ⟨hAx, hx⟩ ↦ ⟨(hSigma_subcell j x hx).symm ▸ hAx, hx⟩⟩
      rw [hpre1, hpre2]
      have hcomp := lambdaEquivOn_orientAffineMap_comp
        (hq_sub.apply_castSucc_lt_succ j) (c_j j) (d_j j) (s_j j) (psiLMP hpsi)
      simp only [psiLMP_coe, intervalMapReal_psiMap] at hcomp
      exact (lambdaEquivOn_iff.mp hcomp) A hA
    have hTheta_lmp : IsCircleLMPLift Theta :=
      isCircleLMPLift_of_lambdaEquivOn_subdivision hSigma_lmp' hTheta_cont hTheta_deg
        hq_sub.isIntervalSubdivision hTheta_lam
    obtain ⟨θ', hθ'⟩ := isCircleLMPLift_iff.mp hTheta_lmp
    have heq_fn : (θ : UnitAddCircle → UnitAddCircle) = (θ'.1 : UnitAddCircle → UnitAddCircle) :=
      (eq_liftToCircle_of_isCircleMapLift hTheta_lift).trans
        (eq_liftToCircle_of_isCircleMapLift hθ').symm
    have hmp := θ'.2
    rwa [← heq_fn] at hmp
  · have hpt : ∀ z : UnitAddCircle, dist (θ z) (g z) ≤ min (ρ / 2) (1 / 16) := fun z ↦ by
      let x : ℝ := (AddCircle.equivIco (1 : ℝ) p₀ z : ℝ)
      have hx_Ico : x ∈ Set.Ico p₀ (p₀ + 1) := (AddCircle.equivIco (1 : ℝ) p₀ z).2
      have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
      obtain ⟨j, hj, _⟩ := hq_sub.isIntervalSubdivision.existsUnique_mem_Ico hx_Ico
      have hjIcc : x ∈ Set.Icc (q j.castSucc) (q j.succ) := Set.Ico_subset_Icc_self hj
      have hThetax : Theta x ∈ Set.Icc (c_j j) (d_j j) := by
        rw [hTheta_piece j x hjIcc]
        dsimp only [thetaPiece]
        exact orientAffineMap_mem_Icc (hc_lt_d j).le (s_j j) (psiReal_mem_Icc hpsi _)
      have habs : |Theta x - G x| ≤ d_j j - c_j j :=
        abs_sub_le_of_mem_Icc hThetax (hG_cell j x hjIcc)
      rw [← hx_coe, ← hTheta_lift.semiconj x, ← hG_lift.semiconj x, dist_eq_norm,
        ← AddCircle.coe_sub]
      have hnorm : ‖((Theta x - G x : ℝ) : UnitAddCircle)‖ ≤ |Theta x - G x| := by
        simpa using UnitAddCircle.norm_coe_le_abs_add_int (Theta x - G x) 0
      exact hnorm.trans (habs.trans (hspan_lt j).le)
    have hle : dist θ g ≤ min (ρ / 2) (1 / 16) :=
      (ContinuousMap.dist_le (le_min (half_pos hρ).le (by norm_num))).mpr hpt
    exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ))
  · intro j
    rw [hθ_img_arc j, theta_image_circleIcc_eq hTheta_lift, circleIcc_def]
    congr 1
    have hch := stage2_subdiv_chain hq_sub hpsi j
    have hsub : Set.Icc (q j.castSucc)
        (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3)) ⊆
        Set.Icc (q j.castSucc) (q j.succ) :=
      Set.Icc_subset_Icc_right (hch.2.1.trans (hch.2.2.1.trans (hch.2.2.2.1.trans hch.2.2.2.2))).le
    rw [Set.EqOn.image_eq (fun x hx ↦ hTheta_piece j x (hsub hx))]
    have hIcc : Set.Icc (q j.castSucc)
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3)) =
        Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) 0)
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3)) := by
      rw [posAffineMap_left]
    rw [hIcc, hTheta_img_cell j 0 (a'_v + 2 * eps_v / 3),
      psiReal_image_L1 hpsi, orientAffineMap_image_Icc (hc_lt_d j).le (s_j j)]
  · intro j
    rw [hθ_img_arc j, theta_image_circleIcc_eq hTheta_lift, circleIcc_def]
    congr 1
    have hch := stage2_subdiv_chain hq_sub hpsi j
    have hsub : Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3))
        (q j.succ) ⊆ Set.Icc (q j.castSucc) (q j.succ) :=
      Set.Icc_subset_Icc_left (hch.1.trans (hch.2.1.trans (hch.2.2.1.trans hch.2.2.2.1))).le
    rw [Set.EqOn.image_eq (fun x hx ↦ hTheta_piece j x (hsub hx))]
    have hIcc : Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3))
          (q j.succ) =
        Set.Icc (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3))
          (posAffineMap 0 1 (q j.castSucc) (q j.succ) 1) := by
      simp only [posAffineMap_right (zero_ne_one' ℝ)]
    rw [hIcc, hTheta_img_cell j (h'_v - 2 * eps_v / 3) 1,
      psiReal_image_R1 hpsi, orientAffineMap_image_Icc (hc_lt_d j).le (s_j j)]
  · intro j
    rw [theta_image_circleIcc_eq hTheta_lift, circleIcc_def]
    congr 1
    have hch := stage2_subdiv_chain hq_sub hpsi j
    have hsub : Set.Icc
        (posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3))
        (posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3)) ⊆
        Set.Icc (q j.castSucc) (q j.succ) :=
      Set.Icc_subset_Icc hch.1.le hch.2.2.2.2.le
    rw [Set.EqOn.image_eq (fun x hx ↦ hTheta_piece j x (hsub hx)),
      hTheta_img_cell j (a'_v + 2 * eps_v / 3) (h'_v - 2 * eps_v / 3),
      psiReal_image_mid hpsi, orientAffineMap_image_Icc_mid (s_j j) (hc_lt_d j).le heps_le]
  · intro j
    obtain ⟨k, hk⟩ :=
      (isCircleMapLift_circleMapLift θ.continuous).exists_int_sub_eq_of_isCircleMapLift hTheta_lift
    refine ⟨c_j j + (k : ℝ), d_j j + (k : ℝ), ?_, ?_⟩
    · have : d_j j - c_j j < 1 / 16 := (hspan_lt j).trans_le (min_le_right _ _)
      linarith
    · rintro y ⟨x, hx, rfl⟩
      have hTx : Theta x ∈ Set.Icc (c_j j) (d_j j) := by
        rw [hTheta_piece j x hx]
        exact orientAffineMap_mem_Icc (hc_lt_d j).le (s_j j) (psiReal_mem_Icc hpsi _)
      have hcx : circleMapLift θ x = Theta x + (k : ℝ) := by linarith [hk x]
      exact ⟨by linarith [hTx.1, hcx], by linarith [hTx.2, hcx]⟩

private lemma stage2_C2 (Q : MarkedCirclePartition) (θ : CircleMap)
    {c_j d_j : Fin Q.size → ℝ} {d_v e_v μ : ℝ}
    (hQb : ∀ j : Fin Q.size, Q.b j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) d_v)
    (hQc : ∀ j : Fin Q.size, Q.c j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) e_v)
    (hc_lt_d : ∀ j : Fin Q.size, c_j j < d_j j)
    (hspan_lt : ∀ j : Fin Q.size, d_j j - c_j j < 1)
    (hspan_len : ∀ j : Fin Q.size, Q.q j.succ - Q.q j.castSucc ≤ 1)
    (hd_pos : 0 < d_v) (hd_lt_μ : d_v < μ) (h1e_pos : 0 < 1 - e_v) (h1e_lt_μ : 1 - e_v < μ)
    (hθ_img_arc : ∀ j : Fin Q.size, θ '' Q.arc j = circleIcc (c_j j) (d_j j))
    (hcd_not_ball : ∀ (j : Fin Q.size) (idx : Fin (Q.size + 1)) (u₀ u₁ : ℝ),
      Q.q idx - μ < u₀ → u₁ < Q.q idx + μ →
      ((c_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁ ∧
        ((d_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁)
    {i j : Fin Q.size} (hne : (θ '' Q.arc j ∩ (Q.L1 i ∪ Q.L2 i)).Nonempty) :
    Q.L1 i ∪ Q.L2 i ⊆ θ '' Q.arc j ∧ Q.R1 (Q.prev i) ∪ Q.R2 (Q.prev i) ⊆ θ '' Q.arc j := by
  obtain ⟨_, hcol⟩ := left_collar_eq_local Q i
  let k : ℤ := if i.val = 0 then -1 else 0
  have hk_shift := k_prev_shift_mem_local Q i
  have hq_lo : Q.q i.castSucc - μ < Q.c (Q.prev i) + k := by
    have hce : Q.q (Q.prev i).succ - Q.c (Q.prev i) =
        (Q.q (Q.prev i).succ - Q.q (Q.prev i).castSucc) * (1 - e_v) := by
      rw [hQc (Q.prev i), posAffineMap_def, sub_zero, div_one]; ring
    have hlen1 := hspan_len (Q.prev i)
    have hmul : (Q.q (Q.prev i).succ - Q.q (Q.prev i).castSucc) * (1 - e_v) < μ := by
      nlinarith [sub_pos.mpr (Q.q_castSucc_lt_succ (Q.prev i))]
    linarith [hk_shift, hce]
  have hq_hi : Q.b i < Q.q i.castSucc + μ := by
    have hbd : Q.b i - Q.q i.castSucc = (Q.q i.succ - Q.q i.castSucc) * d_v := by
      rw [hQb i, posAffineMap_def, sub_zero, div_one]; ring
    have hlen2 := hspan_len i
    have hmul : (Q.q i.succ - Q.q i.castSucc) * d_v < μ := by
      nlinarith [sub_pos.mpr (Q.q_castSucc_lt_succ i)]
    linarith [hbd]
  obtain ⟨hc_not, hd_not⟩ := hcd_not_ball j i.castSucc (Q.c (Q.prev i) + k) (Q.b i) hq_lo hq_hi
  have hne_col : (circleIcc (c_j j) (d_j j) ∩
      circleIcc (Q.c (Q.prev i) + k) (Q.b i)).Nonempty := by
    obtain ⟨z, hzθ, hzL⟩ := hne
    rw [hθ_img_arc j] at hzθ
    exact ⟨z, hzθ, hcol ▸ Set.mem_union_right _ hzL⟩
  have hsub_col : circleIcc (Q.c (Q.prev i) + k) (Q.b i) ⊆ θ '' Q.arc j := by
    rw [hθ_img_arc j]
    exact circleIcc_subset_of_inter_of_endpoints_notMem (hc_lt_d j) (hspan_lt j) hne_col
      hc_not hd_not
  rw [← hcol] at hsub_col
  refine ⟨Set.subset_union_right.trans hsub_col,
    fun z hz ↦ hsub_col (Set.mem_union_left _ ?_)⟩
  rcases hz with h1 | h2
  exacts [Or.inr h1, Or.inl h2]

private lemma stage2_C3 (Q : MarkedCirclePartition) (θ : CircleMap)
    {c_j d_j : Fin Q.size → ℝ} {d_v e_v μ : ℝ}
    (hQb : ∀ j : Fin Q.size, Q.b j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) d_v)
    (hQc : ∀ j : Fin Q.size, Q.c j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) e_v)
    (hc_lt_d : ∀ j : Fin Q.size, c_j j < d_j j)
    (hspan_lt : ∀ j : Fin Q.size, d_j j - c_j j < 1)
    (hspan_len : ∀ j : Fin Q.size, Q.q j.succ - Q.q j.castSucc ≤ 1)
    (hd_pos : 0 < d_v) (hd_lt_μ : d_v < μ) (h1e_pos : 0 < 1 - e_v) (h1e_lt_μ : 1 - e_v < μ)
    (hθ_img_arc : ∀ j : Fin Q.size, θ '' Q.arc j = circleIcc (c_j j) (d_j j))
    (hcd_not_ball : ∀ (j : Fin Q.size) (idx : Fin (Q.size + 1)) (u₀ u₁ : ℝ),
      Q.q idx - μ < u₀ → u₁ < Q.q idx + μ →
      ((c_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁ ∧
        ((d_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁)
    {i j : Fin Q.size} (hne : (θ '' Q.arc j ∩ (Q.R1 i ∪ Q.R2 i)).Nonempty) :
    Q.R1 i ∪ Q.R2 i ⊆ θ '' Q.arc j ∧ Q.L1 (Q.next i) ∪ Q.L2 (Q.next i) ⊆ θ '' Q.arc j := by
  obtain ⟨_, hcol⟩ := right_collar_eq_local Q i
  let k : ℤ := if i.val + 1 = Q.size then 1 else 0
  have hk_shift := k_next_shift_mem_local Q i
  have hq_lo : Q.q i.succ - μ < Q.c i := by
    have hce : Q.q i.succ - Q.c i = (Q.q i.succ - Q.q i.castSucc) * (1 - e_v) := by
      rw [hQc i, posAffineMap_def, sub_zero, div_one]; ring
    have hlen1 := hspan_len i
    have hmul : (Q.q i.succ - Q.q i.castSucc) * (1 - e_v) < μ := by
      nlinarith [sub_pos.mpr (Q.q_castSucc_lt_succ i)]
    linarith [hce]
  have hq_hi : Q.b (Q.next i) + k < Q.q i.succ + μ := by
    have hbd : Q.b (Q.next i) - Q.q (Q.next i).castSucc =
        (Q.q (Q.next i).succ - Q.q (Q.next i).castSucc) * d_v := by
      rw [hQb (Q.next i), posAffineMap_def, sub_zero, div_one]; ring
    have hlen2 := hspan_len (Q.next i)
    have hmul : (Q.q (Q.next i).succ - Q.q (Q.next i).castSucc) * d_v < μ := by
      nlinarith [sub_pos.mpr (Q.q_castSucc_lt_succ (Q.next i))]
    linarith [hk_shift, hbd]
  obtain ⟨hc_not, hd_not⟩ := hcd_not_ball j i.succ (Q.c i) (Q.b (Q.next i) + k) hq_lo hq_hi
  have hne_col : (circleIcc (c_j j) (d_j j) ∩
      circleIcc (Q.c i) (Q.b (Q.next i) + k)).Nonempty := by
    obtain ⟨z, hzθ, hzR⟩ := hne
    rw [hθ_img_arc j] at hzθ
    exact ⟨z, hzθ, hcol ▸ Set.mem_union_left _ (Set.union_comm _ _ ▸ hzR)⟩
  have hsub_col : circleIcc (Q.c i) (Q.b (Q.next i) + k) ⊆ θ '' Q.arc j := by
    rw [hθ_img_arc j]
    exact circleIcc_subset_of_inter_of_endpoints_notMem (hc_lt_d j) (hspan_lt j) hne_col
      hc_not hd_not
  rw [← hcol] at hsub_col
  refine ⟨fun z hz ↦ hsub_col (Set.mem_union_left _ ?_),
    Set.subset_union_right.trans hsub_col⟩
  rcases hz with h1 | h2
  exacts [Or.inr h1, Or.inl h2]

end Stage2Helpers

section TwoStagePerturbation

/-- **Section 3.3 Two-Stage Perturbation (`g ↦ σ ↦ θ`, `(C1)–(C6)`)**: given a circle map `g` with
nice piecewise affine lift `G` (`IsNicePALift G`), precision `ε > 0`, proximity `ρ > 0`, and any
optional prior partition `P_opt` in `qPiSet`, constructs perturbations `σ, θ : CircleMap` and
a refined marked partition `Q` satisfying `MarkedPartitionInQPi Q`, `P₀ ≺ Q`, `Eq. e:9`,
`dist θ g < ρ`, `(C1)–(C6)`, `lift_span_lt`, and measure preservation whenever `g` preserves
Lebesgue measure. -/
theorem exists_specialPerturbation_of_isNicePALift {g : CircleMap} {G : ℝ → ℝ}
    (hG_lift : IsCircleMapLift G g) (hG_nice : IsNicePALift G)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (P_opt : Option MarkedCirclePartition)
    (hP_opt : ∀ P₀, P_opt = some P₀ → MarkedPartitionInQPi P₀) :
    ∃ (θ σ : CircleMap) (Q : MarkedCirclePartition) (η δ : ℝ),
      (MeasurePreserving g volume volume → MeasurePreserving θ volume volume) ∧
      dist θ g < ρ ∧
      SatisfiesPerturbationConditions θ Q ε η δ ∧
      MarkedPartitionInQPi Q ∧
      (∀ P₀, P_opt = some P₀ → RefinesMarked P₀ Q) ∧
      (∀ i : Fin Q.size,
        3 ≤ Nat.card {j : Fin Q.size | (σ '' Q.arc i ∩ Q.arc j).Nonempty}) := by
  classical
  obtain ⟨M, p₀, d, q, c_j, d_j, s_j, Sigma, σ, L_min, goal_mesh, hM3, hp₀_qPi, hq_sub, hq_qPi,
      hLmin_pos, hgm_pos, hgm_eps, hgm_quart, hgm_Lmin, hq_step_lt, hc_lt_d, hL_ge_Lmin,
      hspan_lt, hcd_rat, hG_cell, hSigma_cont, hSigma_deg, hSigma_lift, hSigma_subcell,
      hSigma_lmp, hcut⟩ :=
    exists_beta_perturbation_of_isNicePALift hG_lift hG_nice hε hρ P_opt hP_opt
  have hMpos : 0 < M := by omega
  have hdist_node_pos : ∀ pair : Fin M × Fin (M + 1),
      0 < min (dist ((c_j pair.1 : ℝ) : UnitAddCircle) ((q pair.2 : ℝ) : UnitAddCircle))
        (dist ((d_j pair.1 : ℝ) : UnitAddCircle) ((q pair.2 : ℝ) : UnitAddCircle)) := fun pair ↦ by
    obtain ⟨⟨qc, hqc⟩, ⟨qd, hqd⟩⟩ := hcd_rat pair.1
    refine lt_min (dist_pos.mpr fun h ↦ ?_) (dist_pos.mpr fun h ↦ ?_)
    · exact disjoint_coe_qPiSet_rat (hq_qPi pair.2) qc (hqc ▸ h.symm)
    · exact disjoint_coe_qPiSet_rat (hq_qPi pair.2) qd (hqd ▸ h.symm)
  let μ_raw : ℝ := Finset.univ.inf' ⟨(⟨0, hMpos⟩, 0), Finset.mem_univ _⟩
    (fun pair : Fin M × Fin (M + 1) ↦
      min (dist ((c_j pair.1 : ℝ) : UnitAddCircle) ((q pair.2 : ℝ) : UnitAddCircle))
        (dist ((d_j pair.1 : ℝ) : UnitAddCircle) ((q pair.2 : ℝ) : UnitAddCircle)))
  have hμ_raw_pos : 0 < μ_raw := (Finset.lt_inf'_iff _).mpr fun pair _ ↦ hdist_node_pos pair
  let μ : ℝ := min (1 / 4 : ℝ) μ_raw
  have hμ_pos : 0 < μ := lt_min (by norm_num) hμ_raw_pos
  have hμ_dist : ∀ (j : Fin M) (idx : Fin (M + 1)),
      μ ≤ dist ((c_j j : ℝ) : UnitAddCircle) ((q idx : ℝ) : UnitAddCircle) ∧
        μ ≤ dist ((d_j j : ℝ) : UnitAddCircle) ((q idx : ℝ) : UnitAddCircle) := fun j idx ↦
    have hle := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (j, idx)))
    ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
  obtain ⟨r_q, eps_q, a'_q, d_q, e_q, h'_q, _, _, _, _, _, _, _, _, hpsi, hd_lt_μ, he_gt_μ, _⟩ :=
    exists_rat_psiParams_within hμ_pos
  let eps_v : ℝ := (eps_q : ℝ)
  let a'_v : ℝ := (a'_q : ℝ)
  let d_v : ℝ := (d_q : ℝ)
  let e_v : ℝ := (e_q : ℝ)
  let h'_v : ℝ := (h'_q : ℝ)
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := psiParams_iff.mp hpsi
  have heps_pos : 0 < eps_v := hpsi.eps_pos
  let Q : MarkedCirclePartition :=
    { size := M
      three_le := hM3
      q := q
      strictMono_q := hq_sub.strictMono
      span_one := by
        rw [hq_sub.isIntervalSubdivision.apply_last, hq_sub.isIntervalSubdivision.apply_zero]
      a := fun j ↦ posAffineMap 0 1 (q j.castSucc) (q j.succ) (a'_v + 2 * eps_v / 3)
      b := fun j ↦ posAffineMap 0 1 (q j.castSucc) (q j.succ) d_v
      c := fun j ↦ posAffineMap 0 1 (q j.castSucc) (q j.succ) e_v
      d := fun j ↦ posAffineMap 0 1 (q j.castSucc) (q j.succ) (h'_v - 2 * eps_v / 3)
      lt_a := fun j ↦ (stage2_subdiv_chain hq_sub hpsi j).1
      a_lt_b := fun j ↦ (stage2_subdiv_chain hq_sub hpsi j).2.1
      b_lt_c := fun j ↦ (stage2_subdiv_chain hq_sub hpsi j).2.2.1
      c_lt_d := fun j ↦ (stage2_subdiv_chain hq_sub hpsi j).2.2.2.1
      d_lt := fun j ↦ (stage2_subdiv_chain hq_sub hpsi j).2.2.2.2 }
  have hQ_in_qPi : MarkedPartitionInQPi Q := markedPartitionInQPi_iff.mpr ⟨hq_qPi, fun j ↦
    ⟨by simpa only [psiNodes_def] using
        posAffineMap_psiNodes_mem_qPiSet (hq_qPi _) (hq_qPi _)
          eps_q a'_q d_q e_q h'_q ⟨4, by decide⟩,
     by simpa only [psiNodes_def] using
        posAffineMap_psiNodes_mem_qPiSet (hq_qPi _) (hq_qPi _)
          eps_q a'_q d_q e_q h'_q ⟨5, by decide⟩,
     by simpa only [psiNodes_def] using
        posAffineMap_psiNodes_mem_qPiSet (hq_qPi _) (hq_qPi _)
          eps_q a'_q d_q e_q h'_q ⟨6, by decide⟩,
     by simpa only [psiNodes_def] using
        posAffineMap_psiNodes_mem_qPiSet (hq_qPi _) (hq_qPi _)
          eps_q a'_q d_q e_q h'_q ⟨7, by decide⟩⟩⟩
  have hQ_mesh_lt : Q.mesh < goal_mesh := by
    rw [Q.mesh_def]
    exact (Finset.sup'_lt_iff _).mpr fun j _ ↦ hq_step_lt j
  have hQ_mesh_Lmin : 3 * Q.mesh < L_min := by linarith [hQ_mesh_lt, hgm_Lmin, hLmin_pos]
  obtain ⟨θ, hmp_imp, hdist_θg, hθ_img_arc, hθ_img_L1, hθ_img_R1, hθ_img_mid, hθ_span⟩ :=
    stage2Theta hG_lift hMpos hq_sub hρ hpsi hc_lt_d hspan_lt hG_cell hSigma_deg hSigma_subcell
      hSigma_lmp
  have hSigma_img : ∀ j : Fin M, σ '' Q.arc j = circleIcc (c_j j) (d_j j) := fun j ↦
    Q.arc_def j ▸ stage2_sigma_img hq_sub hc_lt_d hSigma_lift hSigma_subcell j
  have he9 : ∀ j : Fin Q.size,
      3 ≤ Nat.card {k : Fin Q.size | (σ '' Q.arc j ∩ Q.arc k).Nonempty} := fun j ↦ by
    rw [hSigma_img j]
    exact three_le_card_arc_inter_circleIcc Q (by linarith [hQ_mesh_Lmin, hL_ge_Lmin j])
  have href : ∀ P₀, P_opt = some P₀ → RefinesMarked P₀ Q := fun P₀ hopt ↦
    refinesMarked_iff.mpr fun x hx ↦ hcut P₀ hopt x hx
  let η : ℝ := min (1 / 32 : ℝ) ((eps_v * L_min) / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity [heps_pos, hLmin_pos])
  have hη_lt : η < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  let subgap : Fin M → ℝ := fun j ↦
    min (Q.a j - Q.q j.castSucc)
      (min (Q.b j - Q.a j) (min (Q.c j - Q.b j) (min (Q.d j - Q.c j) (Q.q j.succ - Q.d j))))
  have hsubgap_pos : ∀ j : Fin M, 0 < subgap j := fun j ↦
    lt_min (sub_pos.mpr (Q.lt_a j))
      (lt_min (sub_pos.mpr (Q.a_lt_b j))
        (lt_min (sub_pos.mpr (Q.b_lt_c j))
          (lt_min (sub_pos.mpr (Q.c_lt_d j)) (sub_pos.mpr (Q.d_lt j)))))
  let j₀ : Fin M := ⟨0, hMpos⟩
  let subarcMin : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ subgap
  have hsubarcMin_pos : 0 < subarcMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hsubgap_pos j
  let δ : ℝ := min (η / 2) (subarcMin / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (by positivity)
  have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hcd_not_ball : ∀ (j : Fin M) (idx : Fin (M + 1)) (u₀ u₁ : ℝ),
      Q.q idx - μ < u₀ → u₁ < Q.q idx + μ →
      ((c_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁ ∧
        ((d_j j : ℝ) : UnitAddCircle) ∉ circleIcc u₀ u₁ := fun j idx u₀ u₁ hu₀ hu₁ ↦
    ⟨fun hc ↦ (hμ_dist j idx).1.not_gt (dist_coe_lt_of_mem_circleIcc_collar hu₀ hu₁ rfl hc),
     fun hd ↦ (hμ_dist j idx).2.not_gt (dist_coe_lt_of_mem_circleIcc_collar hu₀ hu₁ rfl hd)⟩
  have hspan_len : ∀ j : Fin M, Q.q j.succ - Q.q j.castSucc ≤ 1 := fun j ↦
    le_trans (sub_le_sub (hq_sub.isIntervalSubdivision.mem_Icc j.succ).2
      (hq_sub.isIntervalSubdivision.mem_Icc j.castSucc).1) (by ring_nf; exact le_rfl)
  have hspan_lt1 : ∀ j : Fin M, d_j j - c_j j < 1 := fun j ↦
    (hspan_lt j).trans_le ((min_le_right _ _).trans (by norm_num))
  have hθ_img_arc' : ∀ j : Fin Q.size, θ '' Q.arc j = circleIcc (c_j j) (d_j j) :=
    fun j ↦ Q.arc_def j ▸ hθ_img_arc j
  have hQb : ∀ j : Fin M, Q.b j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) d_v :=
    fun _ ↦ rfl
  have hQc : ∀ j : Fin M, Q.c j = posAffineMap 0 1 (Q.q j.castSucc) (Q.q j.succ) e_v :=
    fun _ ↦ rfl
  have hd_pos : 0 < d_v := by linarith [hp1, hp2, hp3]
  have h1e_pos : 0 < 1 - e_v := by linarith [hp5, hp6, hp1]
  have h1e_lt : 1 - e_v < μ := by linarith [he_gt_μ]
  have hcond : SatisfiesPerturbationConditions θ Q ε η δ :=
    { eps_pos := hε
      delta_pos := hδ_pos
      delta_lt_eta := hδ_lt_η
      eta_lt := hη_lt
      mesh_lt := hQ_mesh_lt.trans_le (le_min hgm_eps hgm_quart)
      subarc_diam_gt := fun j ↦ by
        have hj : subarcMin ≤ subgap j := Finset.inf'_le subgap (Finset.mem_univ j)
        have hδ_le : δ ≤ subarcMin / 4 := min_le_right _ _
        have h2δ : 2 * δ < subgap j := by linarith
        dsimp only [subgap] at h2δ
        exact ⟨lt_of_lt_of_le h2δ (min_le_left _ _),
          lt_of_lt_of_le h2δ ((min_le_right _ _).trans (min_le_left _ _)),
          lt_of_lt_of_le h2δ
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
          lt_of_lt_of_le h2δ ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
          lt_of_lt_of_le h2δ ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
      C1 := fun j ↦ by
        rw [hθ_img_arc' j]
        exact exists_arc_subset_circleIcc Q (by linarith [hQ_mesh_Lmin, hL_ge_Lmin j])
      C2 := fun i j hne ↦ stage2_C2 Q θ hQb hQc hc_lt_d hspan_lt1 hspan_len hd_pos hd_lt_μ
        h1e_pos h1e_lt hθ_img_arc' hcd_not_ball hne
      C3 := fun i j hne ↦ stage2_C3 Q θ hQb hQc hc_lt_d hspan_lt1 hspan_len hd_pos hd_lt_μ
        h1e_pos h1e_lt hθ_img_arc' hcd_not_ball hne
      C4 := fun j ↦ ⟨Q.L1_def j ▸ Q.arc_def j ▸ hθ_img_L1 j,
        Q.R1_def j ▸ Q.arc_def j ▸ hθ_img_R1 j⟩
      C5 := fun j z ⟨y, hy_mid, hzy⟩ ↦ by
        rw [Q.L2_union_M_union_R2 j, hθ_img_mid j] at hy_mid
        obtain ⟨y', hy', rfl⟩ := (mem_circleIcc_iff _ _ y).mp hy_mid
        let z' : ℝ := circleNearestLift y' z
        have hz'_coe : (z' : UnitAddCircle) = z := coe_circleNearestLift y' z
        have hdist_z' : |z' - y'| < 4 * η := by
          rw [← Real.dist_eq, dist_circleNearestLift_self]; exact hzy
        have h4η_le : 4 * η ≤ eps_v * (d_j j - c_j j) := by
          have h1 : 4 * η ≤ (eps_v * L_min) / 2 := by
            have : η ≤ (eps_v * L_min) / 8 := min_le_right _ _
            linarith
          have h2 : eps_v * L_min ≤ eps_v * (d_j j - c_j j) :=
            mul_le_mul_of_nonneg_left (hL_ge_Lmin j) heps_pos.le
          linarith [show (0 : ℝ) < eps_v * L_min by positivity [heps_pos, hLmin_pos]]
        have hz'_mem : z' ∈ Set.Icc (c_j j) (d_j j) :=
          ⟨by linarith [hy'.1, (abs_lt.mp hdist_z').1, h4η_le],
           by linarith [hy'.2, (abs_lt.mp hdist_z').2, h4η_le]⟩
        rw [hθ_img_arc' j]
        exact (mem_circleIcc_iff _ _ _).mpr ⟨z', hz'_mem, hz'_coe⟩
      lift_span_lt := hθ_span }
  exact ⟨θ, σ, Q, η, δ, hmp_imp, hdist_θg, hcond, hQ_in_qPi, href, he9⟩

end TwoStagePerturbation

end Papers.arxiv_2104_03999
