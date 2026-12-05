module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00857.JamesDistortion
public import Papers.arxiv_2102_00857.Preliminaries

/-!
# Bourgain–Pfitzner Weak* Convex Block Compactness

Proves Bourgain's theorem (`[Bo, Proposition 3.11]`; cf. `[Pf, Proposition 11]`) under standard
Lean axioms: if a Banach space `X` over `ℝ` or `ℂ` contains no subspace isomorphic to `ℓ₁`,
then every bounded sequence in `X*` admits a weak* convergent convex block subsequence.

## Main declarations
* `bourgain_pfitzner_weakStar_convexBlockCompact`: every sequence in `B_{X*}` admits a weak*
  convergent convex block subsequence when `¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X`.

## Source correspondence
- `main.tex:557` (`[Bo, Prop. 3.11]`, `[Pf, Prop. 11]`):
  `bourgain_pfitzner_weakStar_convexBlockCompact`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section Oscillation

private noncomputable def oscReal (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (g : ℕ → StrongDual 𝕜 X) : ℝ :=
  sSup { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧
    r = Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop -
      Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop }

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma re_apply_abs_le_one {g : ℕ → StrongDual 𝕜 X} (hg : ∀ n, ‖g n‖ ≤ 1)
    {x : X} (hx : ‖x‖ ≤ 1) (n : ℕ) : |RCLike.re (g n x)| ≤ 1 := by
  have h1 : |RCLike.re (g n x)| ≤ ‖g n x‖ := RCLike.abs_re_le_norm _
  have h2 : ‖g n x‖ ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
  have h3 : ‖g n‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul (hg n) hx (norm_nonneg x) zero_le_one
  linarith

private lemma isBoundedUnder_re_le {g : ℕ → StrongDual 𝕜 X} (hg : ∀ n, ‖g n‖ ≤ 1)
    {x : X} (hx : ‖x‖ ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ RCLike.re (g n x)) :=
  ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (re_apply_abs_le_one hg hx n)).2⟩⟩

private lemma isBoundedUnder_re_ge {g : ℕ → StrongDual 𝕜 X} (hg : ∀ n, ‖g n‖ ≤ 1)
    {x : X} (hx : ‖x‖ ≤ 1) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ RCLike.re (g n x)) :=
  ⟨-1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (re_apply_abs_le_one hg hx n)).1⟩⟩

private lemma oscReal_bddAbove {g : ℕ → StrongDual 𝕜 X} (hg : ∀ n, ‖g n‖ ≤ 1) :
    BddAbove { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧
      r = Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop -
        Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop } := by
  refine ⟨2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsup : Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop ≤ 1 :=
    Filter.limsup_le_of_le (isBoundedUnder_re_ge hg hx).isCoboundedUnder_le
      (Eventually.of_forall fun n ↦ (abs_le.mp (re_apply_abs_le_one hg hx n)).2)
  have hinf : (-1 : ℝ) ≤ Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop :=
    Filter.le_liminf_of_le (isBoundedUnder_re_le hg hx).isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ (abs_le.mp (re_apply_abs_le_one hg hx n)).1)
  linarith

private lemma oscReal_nonneg {g : ℕ → StrongDual 𝕜 X} : 0 ≤ oscReal 𝕜 g := by
  have h0 : (0 : ℝ) ∈ { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧
      r = Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop -
        Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop } := by
    refine ⟨0, by simp, ?_⟩
    simp [Filter.limsup_const, Filter.liminf_const]
  by_cases hbd : BddAbove { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧
      r = Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop -
        Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop }
  · exact le_csSup hbd h0
  · exact Real.sSup_of_not_bddAbove hbd ▸ le_rfl

private lemma oscReal_tail_shift (g : ℕ → StrongDual 𝕜 X) (k : ℕ) :
    oscReal 𝕜 (fun n ↦ g (n + k)) = oscReal 𝕜 g := by
  have hsup (x : X) : Filter.limsup (fun n ↦ RCLike.re (g (n + k) x)) atTop =
      Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop := by
    simp only [Filter.limsup_eq]
    congr 1; ext a
    simp only [Set.mem_ofPred_eq, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N + k, fun m hm ↦ by
        simpa only [Nat.sub_add_cancel (Nat.le_of_add_left_le hm)] using
          hN (m - k) (Nat.le_sub_of_add_le hm)⟩
    · rintro ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ hN (n + k) (hn.trans (Nat.le_add_right n k))⟩
  have hinf (x : X) : Filter.liminf (fun n ↦ RCLike.re (g (n + k) x)) atTop =
      Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop := by
    simp only [Filter.liminf_eq]
    congr 1; ext a
    simp only [Set.mem_ofPred_eq, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N + k, fun m hm ↦ by
        simpa only [Nat.sub_add_cancel (Nat.le_of_add_left_le hm)] using
          hN (m - k) (Nat.le_sub_of_add_le hm)⟩
    · rintro ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ hN (n + k) (hn.trans (Nat.le_add_right n k))⟩
  simp only [oscReal, hsup, hinf]

private lemma oscReal_convexBlockSubseq_le {f g : ℕ → StrongDual 𝕜 X}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hfg : ConvexBlockSubseq 𝕜 f g) : oscReal 𝕜 g ≤ oscReal 𝕜 f := by
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, hw0, hw1, hg_eq⟩
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    rw [hg_eq n]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ‖(w n i : 𝕜) • f i‖
        ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
          exact mul_le_of_le_one_right (hw0 n i hi) (hf i)
      _ = 1 := hw1 n
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsup : Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop ≤
      Filter.limsup (fun i ↦ RCLike.re (f i x)) atTop := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine csInf_le_csInf ⟨-1, fun a ha ↦ ?_⟩ (isBoundedUnder_re_le hf hx) fun a ha ↦ ?_
    · obtain ⟨n, hn⟩ := ha.exists
      exact (abs_le.mp (re_apply_abs_le_one hg_bd hx n)).1.trans hn
    · rw [mem_ofPred_eq, eventually_atTop] at ha ⊢
      obtain ⟨N, hN⟩ := ha
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hg_eq n, sum_apply, map_sum]
      calc
        ∑ i ∈ Finset.Ico (k n) (k (n + 1)), RCLike.re (((w n i : 𝕜) • f i) x)
          = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * RCLike.re (f i x) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [smul_apply, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
              RCLike.ofReal_im, zero_mul, sub_zero]
        _ ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * a := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 n i hi)
            exact hN i (hn.trans ((hk_strict.id_le n).trans (Finset.mem_Ico.mp hi).1))
        _ = a := by rw [← Finset.sum_mul, hw1 n, one_mul]
  have hinf : Filter.liminf (fun i ↦ RCLike.re (f i x)) atTop ≤
      Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop := by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    refine csSup_le_csSup ⟨1, fun a ha ↦ ?_⟩ (isBoundedUnder_re_ge hf hx) fun a ha ↦ ?_
    · obtain ⟨n, hn⟩ := ha.exists
      exact hn.trans (abs_le.mp (re_apply_abs_le_one hg_bd hx n)).2
    · rw [mem_ofPred_eq, eventually_atTop] at ha ⊢
      obtain ⟨N, hN⟩ := ha
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hg_eq n, sum_apply, map_sum]
      calc
        a = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * a := by
            rw [← Finset.sum_mul, hw1 n, one_mul]
        _ ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * RCLike.re (f i x) := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 n i hi)
            exact hN i (hn.trans ((hk_strict.id_le n).trans (Finset.mem_Ico.mp hi).1))
        _ = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), RCLike.re (((w n i : 𝕜) • f i) x) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [smul_apply, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
              RCLike.ofReal_im, zero_mul, sub_zero]
  have hdiff : Filter.limsup (fun n ↦ RCLike.re (g n x)) atTop -
      Filter.liminf (fun n ↦ RCLike.re (g n x)) atTop ≤
      Filter.limsup (fun i ↦ RCLike.re (f i x)) atTop -
      Filter.liminf (fun i ↦ RCLike.re (f i x)) atTop := sub_le_sub hsup hinf
  exact hdiff.trans (le_csSup (oscReal_bddAbove hf) ⟨x, hx, rfl⟩)

private lemma isWeakStarCauchy_of_oscReal_eq_zero {g : ℕ → StrongDual 𝕜 X}
    (hg : ∀ n, ‖g n‖ ≤ 1) (h0 : oscReal 𝕜 g = 0) : IsWeakStarCauchy 𝕜 g := by
  rw [isWeakStarCauchy_iff]
  intro x
  by_cases hx0 : x = 0
  · subst hx0; simp only [map_zero]; exact cauchySeq_const 0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let y : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp [y]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ hx_pos.ne']
  have hre_tend (z : X) (hz : ‖z‖ ≤ 1) :
      ∃ L : ℝ, Tendsto (fun n ↦ RCLike.re (g n z)) atTop (𝓝 L) := by
    have hsup_le : Filter.limsup (fun n ↦ RCLike.re (g n z)) atTop -
        Filter.liminf (fun n ↦ RCLike.re (g n z)) atTop ≤ 0 :=
      (le_csSup (oscReal_bddAbove hg) ⟨z, hz, rfl⟩).trans_eq h0
    have hinf_le := Filter.liminf_le_limsup (isBoundedUnder_re_le hg hz)
      (isBoundedUnder_re_ge hg hz)
    have heq : Filter.liminf (fun n ↦ RCLike.re (g n z)) atTop =
        Filter.limsup (fun n ↦ RCLike.re (g n z)) atTop := by linarith
    exact ⟨Filter.limsup (fun n ↦ RCLike.re (g n z)) atTop,
      tendsto_of_liminf_eq_limsup heq rfl (isBoundedUnder_re_le hg hz)
        (isBoundedUnder_re_ge hg hz)⟩
  obtain ⟨L₁, hL₁⟩ := hre_tend y hy_norm
  have htend_y : ∃ L : 𝕜, Tendsto (fun n ↦ g n y) atTop (𝓝 L) := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · refine ⟨(L₁ : 𝕜), ?_⟩
      have heq : (fun n ↦ g n y) = fun n ↦ (RCLike.re (g n y) : 𝕜) := funext fun n ↦ by
        conv_lhs => rw [← RCLike.re_add_im (g n y), hI, mul_zero, add_zero]
      rw [heq]
      exact (RCLike.continuous_ofReal.tendsto L₁).comp hL₁
    · have hyI_norm : ‖(-(RCLike.I : 𝕜)) • y‖ ≤ 1 := by
        rw [norm_smul, norm_neg, RCLike.norm_I_of_ne_zero hI, one_mul]
        exact hy_norm
      obtain ⟨L₂, hL₂⟩ := hre_tend ((-(RCLike.I : 𝕜)) • y) hyI_norm
      have him : Tendsto (fun n ↦ RCLike.im (g n y)) atTop (𝓝 L₂) := by
        refine hL₂.congr fun n ↦ ?_
        rw [map_smul, smul_eq_mul, neg_mul, map_neg, RCLike.I_mul_re, neg_neg]
      refine ⟨(L₁ : 𝕜) + (L₂ : 𝕜) * (RCLike.I : 𝕜), ?_⟩
      have heq : (fun n ↦ g n y) = fun n ↦
          (RCLike.re (g n y) : 𝕜) + (RCLike.im (g n y) : 𝕜) * (RCLike.I : 𝕜) :=
        funext fun n ↦ (RCLike.re_add_im (g n y)).symm
      rw [heq]
      exact ((RCLike.continuous_ofReal.tendsto L₁).comp hL₁).add
        (((RCLike.continuous_ofReal.tendsto L₂).comp him).mul tendsto_const_nhds)
  obtain ⟨L, hL⟩ := htend_y
  have hgx : Tendsto (fun n ↦ g n x) atTop (𝓝 ((‖x‖ : 𝕜) * L)) := by
    have heq (n : ℕ) : g n x = (‖x‖ : 𝕜) * g n y := by
      dsimp [y]
      rw [map_smul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hx_pos.ne', RCLike.ofReal_one, one_mul]
    simp_rw [heq]
    exact tendsto_const_nhds.mul hL
  exact hgx.cauchySeq

private lemma exists_stabilized_convexBlockSubseq {f : ℕ → StrongDual 𝕜 X}
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ (∀ n, ‖g n‖ ≤ 1) ∧
      ∀ h : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 g h → oscReal 𝕜 g ≤ oscReal 𝕜 h := by
  classical
  have hstep : ∀ (u : ℕ → StrongDual 𝕜 X) (k : ℕ),
      ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
        oscReal 𝕜 v < sInf { r : ℝ | ∃ z, ConvexBlockSubseq 𝕜 u z ∧ r = oscReal 𝕜 z } +
          1 / ((k : ℝ) + 1) := by
    intro u k
    let S : Set ℝ := { r : ℝ | ∃ z, ConvexBlockSubseq 𝕜 u z ∧ r = oscReal 𝕜 z }
    have hS_bd : BddBelow S := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ oscReal_nonneg⟩
    have hS_ne : S.Nonempty := ⟨oscReal 𝕜 u, u, ConvexBlockSubseq.refl u, rfl⟩
    have hlt : sInf S < sInf S + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨v, huv, rfl⟩, hv⟩ := (csInf_lt_iff hS_bd hS_ne).mp hlt
    exact ⟨v, huv, hv⟩
  let State := Σ' u : ℕ → StrongDual 𝕜 X, ∀ n, ‖u n‖ ≤ 1
  let next (k : ℕ) (st : State) : State :=
    let h := hstep st.1 k
    ⟨Classical.choose h, (Classical.choose_spec h).1.norm_le st.2⟩
  let chain : ℕ → State := Nat.rec ⟨f, hf⟩ next
  have hchain_cbs (k : ℕ) : ConvexBlockSubseq 𝕜 (chain k).1 (chain (k + 1)).1 :=
    (Classical.choose_spec (hstep (chain k).1 k)).1
  have hchain_lt (k : ℕ) :
      oscReal 𝕜 (chain (k + 1)).1 <
        sInf { r : ℝ | ∃ z, ConvexBlockSubseq 𝕜 (chain k).1 z ∧ r = oscReal 𝕜 z } +
          1 / ((k : ℝ) + 1) :=
    (Classical.choose_spec (hstep (chain k).1 k)).2
  obtain ⟨g, hfg, hg_tail⟩ := exists_diag_convexBlockSubseq hchain_cbs
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := hfg.norm_le hf
  refine ⟨g, hfg, hg_bd, fun h hgh ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨p, wp, _, hp_mono, hwp0, hwp1, hp_eq⟩ := (convexBlockSubseq_iff 𝕜).mp hgh
  have htail_cbs : ConvexBlockSubseq 𝕜 (fun n ↦ g (n + k)) (fun n ↦ h (n + (k + 1))) := by
    rw [convexBlockSubseq_iff]
    let r : ℕ → ℕ := fun
      | 0 => 0
      | n + 1 => p (n + (k + 1) + 1) - k
    have hk_le : k ≤ p (k + 1) := (Nat.le_succ k).trans (hp_mono.id_le (k + 1))
    have hr0 : r 0 = 0 := rfl
    have hr_mono : StrictMono r := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      cases n with
      | zero =>
        change 0 < p (0 + (k + 1) + 1) - k
        have : p (k + 1) < p (0 + (k + 1) + 1) := hp_mono (by omega)
        omega
      | succ m =>
        change p (m + (k + 1) + 1) - k < p (m + 1 + (k + 1) + 1) - k
        have hlt1 : k ≤ p (m + (k + 1) + 1) :=
          hk_le.trans (hp_mono.monotone (by omega))
        have hlt2 : p (m + (k + 1) + 1) < p (m + 1 + (k + 1) + 1) := hp_mono (by omega)
        omega
    let u : ℕ → ℕ → ℝ := fun n j ↦
      if j + k ∈ Finset.Ico (p (n + (k + 1))) (p (n + (k + 1) + 1)) then
        wp (n + (k + 1)) (j + k) else 0
    have hsub (n : ℕ) : Finset.Ico (p (n + (k + 1))) (p (n + (k + 1) + 1)) ⊆
        Finset.image (· + k) (Finset.Ico (r n) (r (n + 1))) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_image]
      have hik : k ≤ i := (hk_le.trans (hp_mono.monotone (Nat.le_add_left _ _))).trans hi.1
      refine ⟨i - k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.sub_add_cancel hik⟩
      · cases n with
        | zero => exact Nat.zero_le _
        | succ m =>
          change p (m + (k + 1) + 1) - k ≤ i - k
          have h1 : m + (k + 1) + 1 = m + 1 + (k + 1) := by omega
          rw [h1]
          exact Nat.sub_le_sub_right hi.1 k
      · cases n with
        | zero =>
          change i - k < p (0 + (k + 1) + 1) - k
          exact Nat.sub_lt_sub_right hik hi.2
        | succ m =>
          change i - k < p (m + 1 + (k + 1) + 1) - k
          exact Nat.sub_lt_sub_right hik hi.2
    refine ⟨r, u, hr0, hr_mono, fun n j _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp [u]; split_ifs with hj
      · exact hwp0 (n + (k + 1)) (j + k) hj
      · exact le_rfl
    · have hite : (∑ j ∈ Finset.Ico (r n) (r (n + 1)), u n j) =
          ∑ i ∈ Finset.image (· + k) (Finset.Ico (r n) (r (n + 1))),
            if i ∈ Finset.Ico (p (n + (k + 1))) (p (n + (k + 1) + 1)) then
              wp (n + (k + 1)) i else 0 := by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
      rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub n), hwp1 (n + (k + 1))]
    · rw [hp_eq (n + (k + 1))]
      have hite : (∑ j ∈ Finset.Ico (r n) (r (n + 1)), (u n j : 𝕜) • g (j + k)) =
          ∑ i ∈ Finset.image (· + k) (Finset.Ico (r n) (r (n + 1))),
            if i ∈ Finset.Ico (p (n + (k + 1))) (p (n + (k + 1) + 1)) then
              (wp (n + (k + 1)) i : 𝕜) • g i else 0 := by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [u]; split_ifs <;> simp
      rw [hite, ← Finset.sum_filter
          (p := fun i ↦ i ∈ Finset.Ico (p (n + (k + 1))) (p (n + (k + 1) + 1))),
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub n)]
  have hchain_cbs_k : ConvexBlockSubseq 𝕜 (chain k).1 (fun n ↦ h (n + (k + 1))) :=
    (hg_tail k).trans htail_cbs
  let S : Set ℝ := { r : ℝ | ∃ z, ConvexBlockSubseq 𝕜 (chain k).1 z ∧ r = oscReal 𝕜 z }
  have hS_bd : BddBelow S := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ oscReal_nonneg⟩
  have hinf_le : sInf S ≤ oscReal 𝕜 h := by
    rw [← oscReal_tail_shift h (k + 1)]
    exact csInf_le hS_bd ⟨fun n ↦ h (n + (k + 1)), hchain_cbs_k, rfl⟩
  have hosc_g : oscReal 𝕜 g ≤ oscReal 𝕜 (chain (k + 1)).1 := by
    rw [← oscReal_tail_shift g (k + 1)]
    exact oscReal_convexBlockSubseq_le (chain (k + 1)).2 (hg_tail (k + 1))
  have hlt_k : oscReal 𝕜 (chain (k + 1)).1 < sInf S + 1 / ((k : ℝ) + 1) := hchain_lt k
  linarith

end Oscillation

section BinaryTreeSplitting

private lemma exists_strictMono_tendsto_limsup {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (Filter.limsup u atTop)) := by
  let L : ℝ := Filter.limsup u atTop
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hu n)).2⟩⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨-1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hu n)).1⟩⟩
  have hstep : ∀ k N : ℕ,
      ∃ n ≥ N, L - 1 / ((k : ℝ) + 1) < u n ∧ u n < L + 1 / ((k : ℝ) + 1) := by
    intro k N
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev : ∀ᶠ n in atTop, u n < L + 1 / ((k : ℝ) + 1) :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_le
    have hfreq : ∃ᶠ n in atTop, L - 1 / ((k : ℝ) + 1) < u n := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : L ≤ L - 1 / ((k : ℝ) + 1) := Filter.limsup_le_of_le
        hbdd_ge.isCoboundedUnder_le (hnot.mono fun n hn ↦ le_of_not_gt hn)
      linarith
    obtain ⟨n, ⟨hnN, h1⟩, h2⟩ :=
      (((eventually_ge_atTop N).and hev).and_frequently hfreq).exists
    exact ⟨n, hnN, h2, h1⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun k prev ↦
    Classical.choose (hstep (k + 1) (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    change φ k < Classical.choose (hstep (k + 1) (φ k + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (hstep (k + 1) (φ k + 1))).1
  have hφ_bounds (k : ℕ) :
      L - 1 / ((k : ℝ) + 1) < u (φ k) ∧ u (φ k) < L + 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (φ k + 1))).2
  refine ⟨φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 := (hφ_bounds k).1
  have h2 := (hφ_bounds k).2
  have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  constructor <;> linarith

private lemma exists_strictMono_tendsto_liminf {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 (Filter.liminf u atTop)) := by
  have hneg : ∀ n, |(-u n)| ≤ 1 := fun n ↦ by simpa [abs_neg] using hu n
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_strictMono_tendsto_limsup hneg
  refine ⟨ψ, hψ_mono, ?_⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hu n)).2⟩⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨-1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hu n)).1⟩⟩
  have hbdd_neg_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ -u n) :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hneg n)).2⟩⟩
  have hbdd_neg_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ -u n) :=
    ⟨-1, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hneg n)).1⟩⟩
  have hinf_eq : Filter.liminf u atTop = -Filter.limsup (fun n ↦ -u n) atTop := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hfreq : ∃ᶠ n in atTop,
          Filter.limsup (fun m ↦ -u m) atTop - ε < -u n := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        have hle := Filter.limsup_le_of_le hbdd_neg_ge.isCoboundedUnder_le
          (hnot.mono fun n hn ↦ le_of_not_gt hn)
        linarith
      have hfreq' : ∃ᶠ n in atTop, u n ≤ -Filter.limsup (fun m ↦ -u m) atTop + ε :=
        hfreq.mono fun n hn ↦ by linarith
      exact Filter.liminf_le_of_frequently_le hfreq' hbdd_ge
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ n in atTop, -u n < Filter.limsup (fun m ↦ -u m) atTop + ε :=
        Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_neg_le
      have hev' : ∀ᶠ n in atTop, -Filter.limsup (fun m ↦ -u m) atTop - ε ≤ u n :=
        hev.mono fun n hn ↦ by linarith
      linarith [Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge hev']
  rw [hinf_eq]
  simpa using hψ_lim.neg

private lemma exists_strictMono_interleave {φ ψ : ℕ → ℕ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    ∃ (p q : ℕ → ℕ), StrictMono p ∧ StrictMono q ∧
      ∀ k, ψ (p k) < φ (q k) ∧ φ (q k) < ψ (p (k + 1)) := by
  let step : ℕ → ℕ × ℕ → ℕ × ℕ := fun _ prev ↦
    let p_next := max (prev.1 + 1) (φ prev.2 + 1)
    let q_next := max (prev.2 + 1) (ψ p_next + 1)
    (p_next, q_next)
  let seq : ℕ → ℕ × ℕ := Nat.rec (0, ψ 0 + 1) step
  let p : ℕ → ℕ := fun k ↦ (seq k).1
  let q : ℕ → ℕ := fun k ↦ (seq k).2
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun k ↦ by
    change (seq k).1 < max ((seq k).1 + 1) (φ (seq k).2 + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hq_mono : StrictMono q := strictMono_nat_of_lt_succ fun k ↦ by
    change (seq k).2 < max ((seq k).2 + 1) (ψ (max ((seq k).1 + 1) (φ (seq k).2 + 1)) + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨p, q, hp_mono, hq_mono, fun k ↦ ⟨?_, ?_⟩⟩
  · cases k with
    | zero =>
      change ψ 0 < φ (ψ 0 + 1)
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hφ.id_le (ψ 0 + 1))
    | succ k =>
      change ψ (seq (k + 1)).1 < φ (max ((seq k).2 + 1) (ψ (seq (k + 1)).1 + 1))
      exact lt_of_lt_of_le (Nat.lt_succ_self _)
        ((le_max_right _ _).trans (hφ.id_le _))
  · change φ (seq k).2 < ψ (max ((seq k).1 + 1) (φ (seq k).2 + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans (hψ.id_le _))

private structure SplitTreeState (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (g : ℕ → StrongDual 𝕜 X) (M : ℝ) (N : ℕ) where
  x : Fin N → X
  a : Fin N → ℝ
  b : Fin N → ℝ
  hx : ∀ j, ‖x j‖ ≤ 1
  hab : ∀ j, M / 2 ≤ b j - a j
  K : ℕ → ℕ
  hK0 : K 0 = 0
  hK_strict : StrictMono K
  w : (Fin N → Bool) → ℕ → ℕ → ℝ
  hw0 : ∀ s n i, i ∈ Finset.Ico (K n) (K (n + 1)) → 0 ≤ w s n i
  hw1 : ∀ s n, ∑ i ∈ Finset.Ico (K n) (K (n + 1)), w s n i = 1
  hsep : ∀ s n j,
    let fsn : StrongDual 𝕜 X := ∑ i ∈ Finset.Ico (K n) (K (n + 1)), (w s n i : 𝕜) • g i
    if s j = true then b j ≤ RCLike.re (fsn (x j)) else RCLike.re (fsn (x j)) ≤ a j

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def splitTreeState_zero (g : ℕ → StrongDual 𝕜 X) {M : ℝ} :
    SplitTreeState 𝕜 X g M 0 where
  x := Fin.elim0
  a := Fin.elim0
  b := Fin.elim0
  hx := fun j ↦ j.elim0
  hab := fun j ↦ j.elim0
  K := id
  hK0 := rfl
  hK_strict := strictMono_id
  w := fun _ n i ↦ if i = n then 1 else 0
  hw0 := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  hw1 := fun _ n ↦ by simp
  hsep := fun _ _ j ↦ j.elim0

private lemma exists_splitTreeState_succ {g : ℕ → StrongDual 𝕜 X} (hg_bd : ∀ n, ‖g n‖ ≤ 1)
    {M : ℝ} (hM_pos : 0 < M)
    (hstab : ∀ h : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 g h → oscReal 𝕜 g ≤ oscReal 𝕜 h)
    (hM_eq : oscReal 𝕜 g = M) {N : ℕ} (st : SplitTreeState 𝕜 X g M N) :
    ∃ st' : SplitTreeState 𝕜 X g M (N + 1), ∀ i : Fin N, st'.x i.castSucc = st.x i := by
  classical
  let h : (Fin N → Bool) → ℕ → StrongDual 𝕜 X := fun s n ↦
    ∑ i ∈ Finset.Ico (st.K n) (st.K (n + 1)), (st.w s n i : 𝕜) • g i
  have hh_cbs (s : Fin N → Bool) : ConvexBlockSubseq 𝕜 g (h s) := by
    rw [convexBlockSubseq_iff]
    exact ⟨st.K, st.w s, st.hK0, st.hK_strict, st.hw0 s, st.hw1 s, fun _ ↦ rfl⟩
  have hh_bd (s : Fin N → Bool) (n : ℕ) : ‖h s n‖ ≤ 1 := (hh_cbs s).norm_le hg_bd n
  let C : ℝ := (2 : ℝ) ^ N
  have hC_eq : (Fintype.card (Fin N → Bool) : ℝ) = C := by simp [C]
  have hC_pos : 0 < C := by positivity
  let w_avg : ℕ → ℕ → ℝ := fun n i ↦ C⁻¹ * ∑ s : Fin N → Bool, st.w s n i
  let H : ℕ → StrongDual 𝕜 X := fun n ↦
    ∑ i ∈ Finset.Ico (st.K n) (st.K (n + 1)), (w_avg n i : 𝕜) • g i
  have hH_cbs : ConvexBlockSubseq 𝕜 g H := by
    rw [convexBlockSubseq_iff]
    refine ⟨st.K, w_avg, st.hK0, st.hK_strict, ?_, ?_, fun _ ↦ rfl⟩
    · intro n i hi
      exact mul_nonneg (inv_nonneg.mpr hC_pos.le)
        (Finset.sum_nonneg fun s _ ↦ st.hw0 s n i hi)
    · intro n
      simp only [w_avg, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [st.hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hC_eq,
        inv_mul_cancel₀ hC_pos.ne']
  have hH_eq (n : ℕ) : H n = ((C⁻¹ : ℝ) : 𝕜) • ∑ s : Fin N → Bool, h s n := by
    dsimp [H, h, w_avg]
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_sum, Finset.sum_smul, Finset.smul_sum, ← smul_smul]
  have hH_osc : oscReal 𝕜 H = M := le_antisymm
    ((oscReal_convexBlockSubseq_le hg_bd hH_cbs).trans_eq hM_eq)
    (hM_eq.symm.trans_le (hstab H hH_cbs))
  let ε : ℝ := M / (16 * C)
  have hε_pos : 0 < ε := by positivity
  have hlt_osc : M - ε < oscReal 𝕜 H := by rw [hH_osc]; linarith
  have hne_osc : { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧
      r = Filter.limsup (fun n ↦ RCLike.re (H n x)) atTop -
        Filter.liminf (fun n ↦ RCLike.re (H n x)) atTop }.Nonempty :=
    ⟨0, 0, by simp, by simp⟩
  obtain ⟨_, ⟨xN, hxN_norm, hdiff_eq⟩, hdiff_lt⟩ :=
    (lt_csSup_iff (oscReal_bddAbove (hH_cbs.norm_le hg_bd)) hne_osc).mp hlt_osc
  have hH_abs (n : ℕ) : |RCLike.re (H n xN)| ≤ 1 :=
    re_apply_abs_le_one (hH_cbs.norm_le hg_bd) hxN_norm n
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lim⟩ := exists_strictMono_tendsto_limsup hH_abs
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_lim⟩ := exists_strictMono_tendsto_liminf hH_abs
  let Icc1 := Set.Icc (-1 : ℝ) 1
  have : CompactSpace Icc1 := isCompact_iff_compactSpace.mp isCompact_Icc
  let fφ : ℕ → (Fin N → Bool) → Icc1 := fun k s ↦
    ⟨RCLike.re (h s (φ₀ k) xN), abs_le.mp (re_apply_abs_le_one (hh_bd s) hxN_norm (φ₀ k))⟩
  obtain ⟨β_sub, rφ, hrφ_mono, hrφ_tend⟩ := CompactSpace.tendsto_subseq fφ
  let fψ : ℕ → (Fin N → Bool) → Icc1 := fun k s ↦
    ⟨RCLike.re (h s (ψ₀ k) xN), abs_le.mp (re_apply_abs_le_one (hh_bd s) hxN_norm (ψ₀ k))⟩
  obtain ⟨α_sub, rψ, hrψ_mono, hrψ_tend⟩ := CompactSpace.tendsto_subseq fψ
  let φ := φ₀ ∘ rφ
  let ψ := ψ₀ ∘ rψ
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hrφ_mono
  have hψ_mono : StrictMono ψ := hψ₀_mono.comp hrψ_mono
  let β : (Fin N → Bool) → ℝ := fun s ↦ (β_sub s).1
  let α : (Fin N → Bool) → ℝ := fun s ↦ (α_sub s).1
  have hφ_s_lim (s : Fin N → Bool) :
      Tendsto (fun k ↦ RCLike.re (h s (φ k) xN)) atTop (𝓝 (β s)) :=
    continuous_subtype_val.tendsto (β_sub s) |>.comp ((tendsto_pi_nhds.mp hrφ_tend) s)
  have hψ_s_lim (s : Fin N → Bool) :
      Tendsto (fun k ↦ RCLike.re (h s (ψ k) xN)) atTop (𝓝 (α s)) :=
    continuous_subtype_val.tendsto (α_sub s) |>.comp ((tendsto_pi_nhds.mp hrψ_tend) s)
  have havg_β : C⁻¹ * ∑ s, β s = Filter.limsup (fun n ↦ RCLike.re (H n xN)) atTop := by
    have hsum_lim : Tendsto (fun k ↦ C⁻¹ * ∑ s : Fin N → Bool, RCLike.re (h s (φ k) xN)) atTop
        (𝓝 (C⁻¹ * ∑ s : Fin N → Bool, β s)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun s _ ↦ hφ_s_lim s)
    have hH_sub : Tendsto (fun k ↦ RCLike.re (H (φ k) xN)) atTop
        (𝓝 (Filter.limsup (fun n ↦ RCLike.re (H n xN)) atTop)) :=
      hφ₀_lim.comp hrφ_mono.tendsto_atTop
    have heq_fun : (fun k ↦ C⁻¹ * ∑ s : Fin N → Bool, RCLike.re (h s (φ k) xN)) =
        (fun k ↦ RCLike.re (H (φ k) xN)) := by
      ext k
      simp only [hH_eq (φ k), smul_apply, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero, sum_apply, map_sum]
    rw [heq_fun] at hsum_lim
    exact tendsto_nhds_unique hsum_lim hH_sub
  have havg_α : C⁻¹ * ∑ s, α s = Filter.liminf (fun n ↦ RCLike.re (H n xN)) atTop := by
    have hsum_lim : Tendsto (fun k ↦ C⁻¹ * ∑ s : Fin N → Bool, RCLike.re (h s (ψ k) xN)) atTop
        (𝓝 (C⁻¹ * ∑ s : Fin N → Bool, α s)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun s _ ↦ hψ_s_lim s)
    have hH_sub : Tendsto (fun k ↦ RCLike.re (H (ψ k) xN)) atTop
        (𝓝 (Filter.liminf (fun n ↦ RCLike.re (H n xN)) atTop)) :=
      hψ₀_lim.comp hrψ_mono.tendsto_atTop
    have heq_fun : (fun k ↦ C⁻¹ * ∑ s : Fin N → Bool, RCLike.re (h s (ψ k) xN)) =
        (fun k ↦ RCLike.re (H (ψ k) xN)) := by
      ext k
      simp only [hH_eq (ψ k), smul_apply, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero, sum_apply, map_sum]
    rw [heq_fun] at hsum_lim
    exact tendsto_nhds_unique hsum_lim hH_sub
  obtain ⟨p, q, hp_mono, hq_mono, hpq⟩ := exists_strictMono_interleave hφ_mono hψ_mono
  have hinter_bound (s₁ s₂ : Fin N → Bool) : β s₁ - α s₂ ≤ M := by
    let idx : ℕ → ℕ := fun j ↦ if Even j then ψ (p (j / 2)) else φ (q (j / 2))
    have hidx_mono : StrictMono idx := by
      refine strictMono_nat_of_lt_succ fun j ↦ ?_
      rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · have hj_even : Even (2 * m) := even_two_mul m
        have hj1_odd : ¬ Even (2 * m + 1) := fun h ↦ by obtain ⟨r, hr⟩ := h; omega
        have hm2 : (2 * m) / 2 = m := by omega
        have hj1m : (2 * m + 1) / 2 = m := by omega
        dsimp only [idx]
        rw [ite_eq_left hj_even, ite_eq_right hj1_odd, hm2, hj1m]
        exact (hpq m).1
      · have hj_odd : ¬ Even (2 * m + 1) := fun h ↦ by obtain ⟨r, hr⟩ := h; omega
        have hj1_even : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
        have hm2 : (2 * m + 1) / 2 = m := by omega
        have hj1m : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        dsimp only [idx]
        rw [ite_eq_right hj_odd, ite_eq_left hj1_even, hm2, hj1m]
        exact (hpq m).2
    let Kint : ℕ → ℕ := fun
      | 0 => 0
      | j + 1 => st.K (idx j + 1)
    have hKint_mono : StrictMono Kint := strictMono_nat_of_lt_succ fun j ↦ by
      cases j with
      | zero =>
        change 0 < st.K (idx 0 + 1)
        rw [← st.hK0]
        exact st.hK_strict (Nat.succ_pos _)
      | succ j =>
        change st.K (idx j + 1) < st.K (idx (j + 1) + 1)
        exact st.hK_strict (Nat.succ_lt_succ (hidx_mono (Nat.lt_succ_self j)))
    have hsub_int (j : ℕ) :
        Finset.Ico (st.K (idx j)) (st.K (idx j + 1)) ⊆
          Finset.Ico (Kint j) (Kint (j + 1)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi ⊢
      refine ⟨?_, hi.2⟩
      cases j with
      | zero => exact Nat.zero_le _
      | succ j =>
        change st.K (idx j + 1) ≤ i
        exact (st.hK_strict.monotone (Nat.succ_le_of_lt (hidx_mono (Nat.lt_succ_self j)))).trans
          hi.1
    let wint : ℕ → ℕ → ℝ := fun j i ↦
      if i ∈ Finset.Ico (st.K (idx j)) (st.K (idx j + 1)) then
        st.w (if Even j then s₂ else s₁) (idx j) i else 0
    let v : ℕ → StrongDual 𝕜 X := fun j ↦
      ∑ i ∈ Finset.Ico (Kint j) (Kint (j + 1)), (wint j i : 𝕜) • g i
    have hv_cbs : ConvexBlockSubseq 𝕜 g v := by
      rw [convexBlockSubseq_iff]
      refine ⟨Kint, wint, rfl, hKint_mono, fun j i _ ↦ ?_, fun j ↦ ?_, fun _ ↦ rfl⟩
      · by_cases hi : i ∈ Finset.Ico (st.K (idx j)) (st.K (idx j + 1))
        · simp only [wint, ite_eq_left hi]; exact st.hw0 _ (idx j) i hi
        · simp only [wint, ite_eq_right hi]; exact le_rfl
      · simp only [wint]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub_int j), st.hw1]
    have hv_eq (j : ℕ) : v j = h (if Even j then s₂ else s₁) (idx j) := by
      dsimp [v, wint, h]
      have hite : (∑ i ∈ Finset.Ico (Kint j) (Kint (j + 1)),
            ((if i ∈ Finset.Ico (st.K (idx j)) (st.K (idx j + 1)) then
                st.w (if Even j then s₂ else s₁) (idx j) i else 0 : ℝ) : 𝕜) • g i) =
          ∑ i ∈ Finset.Ico (Kint j) (Kint (j + 1)),
            if i ∈ Finset.Ico (st.K (idx j)) (st.K (idx j + 1)) then
              (st.w (if Even j then s₂ else s₁) (idx j) i : 𝕜) • g i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub_int j)]
    have hv_osc : oscReal 𝕜 v = M := le_antisymm
      ((oscReal_convexBlockSubseq_le hg_bd hv_cbs).trans_eq hM_eq)
      (hM_eq.symm.trans_le (hstab v hv_cbs))
    have hv_abs (j : ℕ) : |RCLike.re (v j xN)| ≤ 1 :=
      re_apply_abs_le_one (hv_cbs.norm_le hg_bd) hxN_norm j
    have hv_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ RCLike.re (v j xN)) :=
      ⟨1, eventually_atTop.mpr ⟨0, fun j _ ↦ (abs_le.mp (hv_abs j)).2⟩⟩
    have hv_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ RCLike.re (v j xN)) :=
      ⟨-1, eventually_atTop.mpr ⟨0, fun j _ ↦ (abs_le.mp (hv_abs j)).1⟩⟩
    have hsup_ge : β s₁ ≤ Filter.limsup (fun j ↦ RCLike.re (v j xN)) atTop := by
      have hodd : Tendsto (fun k ↦ RCLike.re (v (2 * k + 1) xN)) atTop (𝓝 (β s₁)) := by
        have heq : (fun k ↦ RCLike.re (v (2 * k + 1) xN)) =
            (fun k ↦ RCLike.re (h s₁ (φ (q k)) xN)) := by
          ext k
          have hno : ¬ Even (2 * k + 1) := fun h ↦ by obtain ⟨r, hr⟩ := h; omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          rw [hv_eq (2 * k + 1)]
          dsimp only [idx]
          simp_rw [ite_eq_right hno, hdiv]
        rw [heq]
        exact (hφ_s_lim s₁).comp hq_mono.tendsto_atTop
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hfreq : ∃ᶠ j in atTop, β s₁ - δ ≤ RCLike.re (v j xN) := by
        rw [Filter.frequently_atTop]
        intro J
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hodd δ hδ
        let k := max K₀ J
        refine ⟨2 * k + 1, by omega, ?_⟩
        have hdist := (abs_lt.mp (Real.dist_eq _ _ ▸ hK₀ k (le_max_left _ _))).1
        linarith
      linarith [Filter.le_limsup_of_frequently_le hfreq hv_bdd_le]
    have hinf_le : Filter.liminf (fun j ↦ RCLike.re (v j xN)) atTop ≤ α s₂ := by
      have heven : Tendsto (fun k ↦ RCLike.re (v (2 * k) xN)) atTop (𝓝 (α s₂)) := by
        have heq : (fun k ↦ RCLike.re (v (2 * k) xN)) =
            (fun k ↦ RCLike.re (h s₂ (ψ (p k)) xN)) := by
          ext k
          have hev : Even (2 * k) := ⟨k, by ring⟩
          have hdiv : (2 * k) / 2 = k := by omega
          rw [hv_eq (2 * k)]
          dsimp only [idx]
          simp_rw [ite_eq_left hev, hdiv]
        rw [heq]
        exact (hψ_s_lim s₂).comp hp_mono.tendsto_atTop
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hfreq : ∃ᶠ j in atTop, RCLike.re (v j xN) ≤ α s₂ + δ := by
        rw [Filter.frequently_atTop]
        intro J
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp heven δ hδ
        let k := max K₀ J
        refine ⟨2 * k, by omega, ?_⟩
        have hdist := (abs_lt.mp (Real.dist_eq _ _ ▸ hK₀ k (le_max_left _ _))).2
        linarith
      linarith [Filter.liminf_le_of_frequently_le hfreq hv_bdd_ge]
    have hosc_bound : Filter.limsup (fun j ↦ RCLike.re (v j xN)) atTop -
        Filter.liminf (fun j ↦ RCLike.re (v j xN)) atTop ≤ M :=
      hv_osc ▸ le_csSup (oscReal_bddAbove (hv_cbs.norm_le hg_bd)) ⟨xN, hxN_norm, rfl⟩
    linarith
  have hsum_gt : (C : ℝ) * (M - ε) < ∑ s : Fin N → Bool, (β s - α s) := by
    have heq : ∑ s : Fin N → Bool, (β s - α s) =
        C * (Filter.limsup (fun n ↦ RCLike.re (H n xN)) atTop -
          Filter.liminf (fun n ↦ RCLike.re (H n xN)) atTop) := by
      rw [Finset.sum_sub_distrib, ← havg_β, ← havg_α]
      field_simp [hC_pos.ne']
    rw [heq, ← hdiff_eq]
    exact mul_lt_mul_of_pos_left hdiff_lt hC_pos
  have hdiag_gt (s₀ : Fin N → Bool) : M - C * ε < β s₀ - α s₀ := by
    have hother : ∑ s ∈ Finset.univ.erase s₀, (β s - α s) ≤ (C - 1) * M := by
      calc
        ∑ s ∈ Finset.univ.erase s₀, (β s - α s)
          ≤ ∑ _s ∈ Finset.univ.erase s₀, M :=
            Finset.sum_le_sum fun s _ ↦ hinter_bound s s
        _ = ((Finset.univ.erase s₀).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (C - 1) * M := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
              Nat.cast_sub (Fintype.card_pos), Nat.cast_one, hC_eq]
    have hsplit : ∑ s : Fin N → Bool, (β s - α s) =
        (β s₀ - α s₀) + ∑ s ∈ Finset.univ.erase s₀, (β s - α s) :=
      (Finset.add_sum_erase Finset.univ (fun s ↦ β s - α s) (Finset.mem_univ s₀)).symm
    nlinarith
  let s₀ : Fin N → Bool := fun _ ↦ true
  let aN : ℝ := α s₀ + C * ε + ε
  let bN : ℝ := β s₀ - C * ε - ε
  have haN_lt (s : Fin N → Bool) : α s < aN := by
    have h1 := hinter_bound s s₀
    have h2 := hdiag_gt s
    dsimp [aN]; linarith
  have hbN_gt (s : Fin N → Bool) : bN < β s := by
    have h1 := hinter_bound s₀ s
    have h2 := hdiag_gt s
    dsimp [bN]; linarith
  have habN : M / 2 ≤ bN - aN := by
    have h2 := hdiag_gt s₀
    have hC1 : (1 : ℝ) ≤ C := by
      dsimp [C]; exact_mod_cast Nat.one_le_two_pow
    have hCε : C * ε = M / 16 := by dsimp [ε]; field_simp [hC_pos.ne']
    have hε_le : ε ≤ M / 16 := by
      dsimp [ε]
      exact div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith)
    dsimp [aN, bN]
    linarith
  have htail_ev : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ s : Fin N → Bool,
      bN ≤ RCLike.re (h s (φ (q k)) xN) ∧ RCLike.re (h s (ψ (p k)) xN) ≤ aN := by
    have hev_s (s : Fin N → Bool) :
        ∀ᶠ k in atTop, bN ≤ RCLike.re (h s (φ (q k)) xN) ∧
          RCLike.re (h s (ψ (p k)) xN) ≤ aN := by
      have h1 := ((hφ_s_lim s).comp hq_mono.tendsto_atTop).eventually
        (eventually_ge_nhds (hbN_gt s))
      have h2 := ((hψ_s_lim s).comp hp_mono.tendsto_atTop).eventually
        (eventually_le_nhds (haN_lt s))
      exact h1.and h2
    have hall : ∀ᶠ k in atTop, ∀ s : Fin N → Bool,
        bN ≤ RCLike.re (h s (φ (q k)) xN) ∧ RCLike.re (h s (ψ (p k)) xN) ≤ aN :=
      eventually_all.mpr hev_s
    exact eventually_atTop.mp hall
  let K₀ := Classical.choose htail_ev
  have hK₀_spec := Classical.choose_spec htail_ev
  let n' : ℕ → ℕ := fun k ↦ φ (q (k + K₀))
  let m' : ℕ → ℕ := fun k ↦ ψ (p (k + K₀))
  have hm'n' (k : ℕ) : m' k < n' k ∧ n' k < m' (k + 1) := by
    simpa [n', m', Nat.add_right_comm] using hpq (k + K₀)
  let K' : ℕ → ℕ := fun
    | 0 => 0
    | k + 1 => st.K (n' k + 1)
  have hK'_mono : StrictMono K' := strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero =>
      change 0 < st.K (n' 0 + 1)
      rw [← st.hK0]
      exact st.hK_strict (Nat.succ_pos _)
    | succ k =>
      change st.K (n' k + 1) < st.K (n' (k + 1) + 1)
      exact st.hK_strict (Nat.succ_lt_succ ((hm'n' k).2.trans (hm'n' (k + 1)).1))
  let w' : (Fin (N + 1) → Bool) → ℕ → ℕ → ℝ := fun s' k i ↦
    let s := Fin.init s'
    let idx := if s' (Fin.last N) = true then n' k else m' k
    if i ∈ Finset.Ico (st.K idx) (st.K (idx + 1)) then st.w s idx i else 0
  have hsub' (k : ℕ) (b : Bool) :
      let idx := if b = true then n' k else m' k
      Finset.Ico (st.K idx) (st.K (idx + 1)) ⊆ Finset.Ico (K' k) (K' (k + 1)) := by
    intro idx i hi
    rw [Finset.mem_Ico] at hi ⊢
    refine ⟨?_, ?_⟩
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        change st.K (n' k + 1) ≤ i
        have hle : n' k + 1 ≤ idx := by
          dsimp [idx]; split_ifs
          · exact Nat.succ_le_of_lt ((hm'n' k).2.trans (hm'n' (k + 1)).1)
          · exact Nat.succ_le_of_lt (hm'n' k).2
        exact (st.hK_strict.monotone hle).trans hi.1
    · change i < st.K (n' k + 1)
      have hle : idx + 1 ≤ n' k + 1 := by
        dsimp [idx]; split_ifs
        · exact le_rfl
        · exact Nat.succ_le_succ (hm'n' k).1.le
      exact hi.2.trans_le (st.hK_strict.monotone hle)
  let st' : SplitTreeState 𝕜 X g M (N + 1) :=
    { x := Fin.snoc st.x xN
      a := Fin.snoc st.a aN
      b := Fin.snoc st.b bN
      hx := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hxN_norm
        · simpa using st.hx i
      hab := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using habN
        · simpa using st.hab i
      K := K'
      hK0 := rfl
      hK_strict := hK'_mono
      w := w'
      hw0 := fun s' k i _ ↦ by
        dsimp [w']
        by_cases hi : i ∈ Finset.Ico (st.K (if s' (Fin.last N) = true then n' k else m' k))
            (st.K ((if s' (Fin.last N) = true then n' k else m' k) + 1))
        · simp only [hi, ↓reduceIte]; exact st.hw0 _ _ i hi
        · simp only [hi, ↓reduceIte]; exact le_rfl
      hw1 := fun s' k ↦ by
        dsimp [w']
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub' k (s' (Fin.last N))), st.hw1]
      hsep := fun s' k j ↦ by
        dsimp only
        let s := Fin.init s'
        let idx := if s' (Fin.last N) = true then n' k else m' k
        have hfsn : (∑ i ∈ Finset.Ico (K' k) (K' (k + 1)), (w' s' k i : 𝕜) • g i) = h s idx := by
          dsimp [w', h]
          have hite : (∑ i ∈ Finset.Ico (K' k) (K' (k + 1)),
                ((if i ∈ Finset.Ico (st.K idx) (st.K (idx + 1)) then
                    st.w s idx i else 0 : ℝ) : 𝕜) • g i) =
              ∑ i ∈ Finset.Ico (K' k) (K' (k + 1)),
                if i ∈ Finset.Ico (st.K idx) (st.K (idx + 1)) then
                  (st.w s idx i : 𝕜) • g i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hsub' k (s' (Fin.last N)))]
        rw [hfsn]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]
          have hk_spec := hK₀_spec (k + K₀) (Nat.le_add_left K₀ k) s
          dsimp [idx]
          split_ifs with hsN
          · exact hk_spec.1
          · exact hk_spec.2
        · have hj_eq : Fin.snoc (α := fun _ ↦ X) st.x xN i.castSucc = st.x i := by
            simp only [Fin.snoc_castSucc]
          have ha_eq : Fin.snoc (α := fun _ ↦ ℝ) st.a aN i.castSucc = st.a i := by
            simp only [Fin.snoc_castSucc]
          have hb_eq : Fin.snoc (α := fun _ ↦ ℝ) st.b bN i.castSucc = st.b i := by
            simp only [Fin.snoc_castSucc]
          have hs_eq : s' i.castSucc = s i := rfl
          rw [hj_eq, ha_eq, hb_eq, hs_eq]
          exact st.hsep s idx i }
  exact ⟨st', fun i ↦ by dsimp [st']; simp⟩

end BinaryTreeSplitting

section MainTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Bourgain–Pfitzner theorem**: if a Banach space `X` over `ℝ` or `ℂ` contains no subspace
isomorphic to `ℓ₁`, then every bounded sequence in `X*` admits a weak* convergent convex block
subsequence. -/
theorem bourgain_pfitzner_weakStar_convexBlockCompact [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X)
    {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
      ∃ f₀ : StrongDual 𝕜 X, IsWeakStarTendsto 𝕜 g f₀ := by
  classical
  obtain ⟨g, hfg, hg_bd, hstab⟩ := exists_stabilized_convexBlockSubseq hf
  rcases (oscReal_nonneg (𝕜 := 𝕜) (g := g)).eq_or_lt with h0 | hM_pos
  · have hcau := isWeakStarCauchy_of_oscReal_eq_zero hg_bd h0.symm
    obtain ⟨f₀, hf₀⟩ := isWeakStarCauchy_iff_exists_isWeakStarTendsto.mp hcau
    exact ⟨g, hfg, f₀, hf₀⟩
  · exfalso
    let M : ℝ := oscReal 𝕜 g
    let st : ∀ N : ℕ, SplitTreeState 𝕜 X g M N :=
      Nat.rec (splitTreeState_zero g)
        (fun _ prev ↦ Classical.choose (exists_splitTreeState_succ hg_bd hM_pos hstab rfl prev))
    let y : ℕ → X := fun j ↦ (st (j + 1)).x (Fin.last j)
    have hy_bd (j : ℕ) : ‖y j‖ ≤ 1 := (st (j + 1)).hx (Fin.last j)
    have hy_prefix (N : ℕ) (j : Fin N) : (st N).x j = y j.1 := by
      induction N with
      | zero => exact j.elim0
      | succ N ih =>
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rfl
        · have hprev := Classical.choose_spec
            (exists_splitTreeState_succ hg_bd hM_pos hstab rfl (st N)) i
          change (Classical.choose
            (exists_splitTreeState_succ hg_bd hM_pos hstab rfl (st N))).x i.castSucc = y i.1
          rw [hprev]
          exact ih i
    have hlb : ∀ (N : ℕ) (r : ℕ → ℝ),
        (M / 4) * ∑ i ∈ Finset.range N, |r i| ≤ ‖∑ i ∈ Finset.range N, (r i : 𝕜) • y i‖ := by
      intro N r
      let sPos : Fin N → Bool := fun j ↦ decide (0 ≤ r j.1)
      let sNeg : Fin N → Bool := fun j ↦ decide (r j.1 < 0)
      let fPos : StrongDual 𝕜 X := ∑ i ∈ Finset.Ico ((st N).K 0) ((st N).K 1),
        ((st N).w sPos 0 i : 𝕜) • g i
      let fNeg : StrongDual 𝕜 X := ∑ i ∈ Finset.Ico ((st N).K 0) ((st N).K 1),
        ((st N).w sNeg 0 i : 𝕜) • g i
      have hf_norm (s : Fin N → Bool) :
          ‖∑ i ∈ Finset.Ico ((st N).K 0) ((st N).K 1), ((st N).w s 0 i : 𝕜) • g i‖ ≤ 1 := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ i ∈ Finset.Ico ((st N).K 0) ((st N).K 1), ‖((st N).w s 0 i : 𝕜) • g i‖
            ≤ ∑ i ∈ Finset.Ico ((st N).K 0) ((st N).K 1), (st N).w s 0 i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ((st N).hw0 s 0 i hi)]
              exact mul_le_of_le_one_right ((st N).hw0 s 0 i hi) (hg_bd i)
          _ = 1 := (st N).hw1 s 0
      have hfPos_norm : ‖fPos‖ ≤ 1 := hf_norm sPos
      have hfNeg_norm : ‖fNeg‖ ≤ 1 := hf_norm sNeg
      let S : X := ∑ i ∈ Finset.range N, (r i : 𝕜) • y i
      have hterm (j : Fin N) :
          (M / 2) * |r j.1| ≤ r j.1 * (RCLike.re (fPos (y j.1)) - RCLike.re (fNeg (y j.1))) := by
        have hp := (st N).hsep sPos 0 j
        have hn := (st N).hsep sNeg 0 j
        rw [hy_prefix N j] at hp hn
        have hab := (st N).hab j
        by_cases hr : 0 ≤ r j.1
        · have hsP : sPos j = true := decide_eq_true hr
          have hsN : sNeg j = false := decide_eq_false (not_lt.mpr hr)
          simp only [hsP, hsN, ↓reduceIte, Bool.false_eq_true] at hp hn
          rw [abs_of_nonneg hr, mul_comm (M / 2) _]
          have hdiff : M / 2 ≤ RCLike.re (fPos (y j.1)) - RCLike.re (fNeg (y j.1)) := by
            dsimp only [fPos, fNeg] at hp hn ⊢
            linarith
          exact mul_le_mul_of_nonneg_left hdiff hr
        · have hr_lt : r j.1 < 0 := lt_of_not_ge hr
          have hsP : sPos j = false := decide_eq_false hr
          have hsN : sNeg j = true := decide_eq_true hr_lt
          simp only [hsP, hsN, ↓reduceIte, Bool.false_eq_true] at hp hn
          rw [abs_of_neg hr_lt]
          have h1 : RCLike.re (fPos (y j.1)) - RCLike.re (fNeg (y j.1)) ≤ -(M / 2) := by
            dsimp only [fPos, fNeg] at hp hn ⊢
            linarith
          nlinarith
      have hsum_eval :
          (M / 2) * ∑ i ∈ Finset.range N, |r i| ≤ RCLike.re (fPos S) - RCLike.re (fNeg S) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ (M / 2) * |r i|)]
        calc
          ∑ j : Fin N, (M / 2) * |r j.1|
            ≤ ∑ j : Fin N, r j.1 * (RCLike.re (fPos (y j.1)) - RCLike.re (fNeg (y j.1))) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = RCLike.re (fPos S) - RCLike.re (fNeg S) := by
              simp only [S, map_sum, map_smul, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
                RCLike.ofReal_im, zero_mul, sub_zero,
                ← Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib, mul_sub]
      have hre_bound : RCLike.re (fPos S) - RCLike.re (fNeg S) ≤ 2 * ‖S‖ := by
        have h1 : RCLike.re (fPos S) ≤ ‖S‖ :=
          (RCLike.re_le_norm _).trans ((fPos.le_opNorm S).trans
            ((mul_le_of_le_one_left (norm_nonneg S) hfPos_norm)))
        have h2 : -RCLike.re (fNeg S) ≤ ‖S‖ :=
          (neg_le.mp (abs_le.mp (RCLike.abs_re_le_norm (fNeg S))).1).trans
            ((fNeg.le_opNorm S).trans (mul_le_of_le_one_left (norm_nonneg S) hfNeg_norm))
        linarith
      linarith
    obtain ⟨T, c, hc, hT⟩ :=
      exists_clm_lp_one_lower_bound_of_real_l1_lower_bound y hy_bd (by linarith : 0 < M / 4) hlb
    exact hno ((embedsIso_iff_exists_clm_lower_bound (𝕜 := 𝕜)).mpr ⟨T, c, hc, hT⟩)

end MainTheorem

end Papers.arxiv_2102_00857

