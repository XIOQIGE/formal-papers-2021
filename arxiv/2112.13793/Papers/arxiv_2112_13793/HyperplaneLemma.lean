module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gubkin, "On unique tensor rank
   decomposition of 3-tensors", arXiv:2112.13793, https://arxiv.org/abs/2112.13793. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Hyperplane Incidence Permutation Lemma (`arXiv:2112.13793`)

Formalization of the hyperplane incidence permutation lemma (Lemma 12.5.3.5 of Landsberg,
*Tensors: Geometry and Applications*, 2012) from Pavel Gubkin, *On unique tensor rank
decomposition of 3-tensors* (`main.tex`, `arXiv:2112.13793v1`,
Section 2, Lemma 3, lines 180–202).

Given two indexed families `x, v : Fin n → W` in a `d`-dimensional vector space `W` over an
arbitrary field `K` such that `v` spans `W`, each `x i` is nonzero (automatic when `2 ≤ n` from
pairwise non-parallelism), the `x i` are pairwise non-parallel, and every hyperplane `H`
containing at least `d - 1` vectors of `v` contains at least as many vectors of `x`, downward
induction on subspace dimension `m = d - 1, …, 1` yields a permutation `π : Equiv.Perm (Fin n)`
and nonzero scalars `c : Fin n → K` with `v i = c i • x (π i)`.

## Main declarations

- `Papers.arxiv_2112_13793.exists_perm_smul_of_hyperplane_card_le`: hyperplane incidence
  permutation lemma (Lemma 3) for arbitrary `n, d : ℕ`.
- `Papers.arxiv_2112_13793.exists_perm_smul_of_hyperplane_card_le_of_two_le`: specialization to
  `2 ≤ n` deducing `∀ i, x i ≠ 0` directly from pairwise non-parallelism.
- `Papers.arxiv_2112_13793.exists_perm_smul_of_dual_support_le`: dual-functional support bridge
  deducing the hyperplane incidence hypothesis from linear-functional support bounds.
- `Papers.arxiv_2112_13793.exists_perm_smul_of_hyperplane_card_le_witness_rat`: concrete
  non-vacuity witness on `Fin 3 → ℚ` with `n = 4` and `d = 3`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 2, Lemma 3 (lines 180–202, citing Landsberg 2012, Lemma 12.5.3.5):
  `exists_perm_smul_of_hyperplane_card_le` and
  `exists_perm_smul_of_hyperplane_card_le_of_two_le` (with `d = 0` and `d = 1` handled directly
  and `2 ≤ d` proved by downward induction on `m = d - 1 - k` down to `m = 1`).
- Section 2, dual hyperplane functional bridge (lines 282–294):
  `exists_perm_smul_of_dual_support_le`.
-/

public section

namespace Papers.arxiv_2112_13793

section HyperplaneLemma

private lemma finrank_sup_span_singleton_of_notMem {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {H : Submodule K W} [FiniteDimensional K H] {w : W} (hw : w ∉ H) :
    Module.finrank K ↥(H ⊔ Submodule.span K {w}) = Module.finrank K H + 1 := by
  have hw0 : w ≠ 0 := fun h ↦ hw (h ▸ H.zero_mem)
  have hinf : H ⊓ Submodule.span K {w} = ⊥ := eq_bot_iff.mpr fun y ⟨hyH, hyw⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hyw with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hw ((H.smul_mem_iff hc).mp hyH))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span K {w})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hsup

private lemma card_filter_split {α : Type*} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hq : ∀ a, q a → p a) :
    (Finset.univ.filter p).card =
      (Finset.univ.filter q).card + ((Finset.univ.filter fun a ↦ ¬ q a).filter p).card := by
  classical
  have hunion : Finset.univ.filter p =
      (Finset.univ.filter q) ∪ ((Finset.univ.filter fun a ↦ ¬ q a).filter p) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hp ↦ by by_cases hqa : q a <;> [exact Or.inl hqa; exact Or.inr ⟨hqa, hp⟩],
      fun h ↦ h.elim (hq a) And.right⟩
  have hdisj : Disjoint (Finset.univ.filter q) ((Finset.univ.filter fun a ↦ ¬ q a).filter p) :=
    Finset.disjoint_left.mpr fun a ha hna ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hna).1).2 (Finset.mem_filter.mp ha).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma ncard_eq_card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {i : Fin n | p i}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

private lemma hyperplane_card_le_downward {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n d : ℕ} {x v : Fin n → W}
    (hd : 2 ≤ d) (hW : Module.finrank K W = d)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hhyp : ∀ H : Submodule K W, Module.finrank K H + 1 = d →
      d - 1 ≤ {i : Fin n | v i ∈ H}.ncard →
      {i : Fin n | v i ∈ H}.ncard ≤ {i : Fin n | x i ∈ H}.ncard) :
    ∀ (k : ℕ), 1 ≤ d - 1 - k → ∀ H : Submodule K W,
      Module.finrank K H = d - 1 - k →
      d - 1 - k ≤ {i : Fin n | v i ∈ H}.ncard →
      {i : Fin n | v i ∈ H}.ncard ≤ {i : Fin n | x i ∈ H}.ncard := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ H hH hcard
    rw [Nat.sub_zero] at hH hcard
    exact hhyp H (by omega) hcard
  | succ k ih =>
    intro hm_pos H hH hcard
    rw [ncard_eq_card_filter, ncard_eq_card_filter]
    rw [ncard_eq_card_filter] at hcard
    let m : ℕ := d - 1 - (k + 1)
    change 1 ≤ m at hm_pos
    change Module.finrank K H = m at hH
    change m ≤ (Finset.univ.filter fun i ↦ v i ∈ H).card at hcard
    have hm1_pos : 1 ≤ d - 1 - k := by omega
    have hm1_eq : m + 1 = d - 1 - k := by omega
    have hm1_lt : m + 1 < d := by omega
    let I_v : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ∈ H
    let I_x : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ∈ H
    let J_out : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ∉ H
    let J_x_out : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ∉ H
    let F_of (i : Fin n) : Submodule K W := H ⊔ Submodule.span K {v i}
    let F_set : Finset (Submodule K W) := J_out.image F_of
    have hF_prop : ∀ F ∈ F_set, H ≤ F ∧ Module.finrank K F = d - 1 - k := by
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨i, hi, rfl⟩
      have hvi : v i ∉ H := (Finset.mem_filter.mp hi).2
      refine ⟨le_sup_left, ?_⟩
      rw [finrank_sup_span_singleton_of_notMem hvi, hH, hm1_eq]
    have hF_card : 2 ≤ F_set.card := by
      have hex1 : ∃ i₁, i₁ ∈ J_out := by
        by_contra! hall
        have htop : (⊤ : Submodule K W) ≤ H := by
          rw [← hspan, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_contra hvi
          exact hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
        have := Submodule.finrank_mono htop
        rw [finrank_top, hW, hH] at this
        omega
      obtain ⟨i₁, hi₁⟩ := hex1
      have hF₁ := hF_prop (F_of i₁) (Finset.mem_image_of_mem F_of hi₁)
      have hex2 : ∃ i₂ ∈ J_out, v i₂ ∉ F_of i₁ := by
        by_contra! hall
        have htop : (⊤ : Submodule K W) ≤ F_of i₁ := by
          rw [← hspan, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hvi : v i ∈ H
          · exact hF₁.1 hvi
          · exact hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
        have := Submodule.finrank_mono htop
        rw [finrank_top, hW, hF₁.2] at this
        omega
      obtain ⟨i₂, hi₂, hvi₂⟩ := hex2
      have hne : F_of i₁ ≠ F_of i₂ := fun h ↦
        hvi₂ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v i₂)))
      refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun F hF ↦ ?_)
      rcases Finset.mem_insert.mp hF with rfl | hF2
      · exact Finset.mem_image_of_mem F_of hi₁
      · rw [Finset.mem_singleton.mp hF2]
        exact Finset.mem_image_of_mem F_of hi₂
    have huniq_F : ∀ {w : W}, w ∉ H → (F_set.filter fun F ↦ w ∈ F).card ≤ 1 := by
      intro w hw
      rw [Finset.card_le_one_iff]
      intro F₁ F₂ hF₁ hF₂
      have h1 := hF_prop F₁ (Finset.mem_filter.mp hF₁).1
      have h2 := hF_prop F₂ (Finset.mem_filter.mp hF₂).1
      have hHw_dim : Module.finrank K ↥(H ⊔ Submodule.span K {w}) = d - 1 - k := by
        rw [finrank_sup_span_singleton_of_notMem hw, hH, hm1_eq]
      have heq1 : H ⊔ Submodule.span K {w} = F₁ := Submodule.eq_of_le_of_finrank_eq
        (sup_le h1.1 (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hF₁).2)))
        (hHw_dim.trans h1.2.symm)
      have heq2 : H ⊔ Submodule.span K {w} = F₂ := Submodule.eq_of_le_of_finrank_eq
        (sup_le h2.1 (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hF₂).2)))
        (hHw_dim.trans h2.2.symm)
      exact heq1.symm.trans heq2
    have hF_ineq : ∀ F ∈ F_set,
        I_v.card + (J_out.filter fun j ↦ v j ∈ F).card ≤
          I_x.card + (J_x_out.filter fun j ↦ x j ∈ F).card := by
      intro F hF
      obtain ⟨hHF, hFdim⟩ := hF_prop F hF
      rcases Finset.mem_image.mp hF with ⟨i₀, hi₀, rfl⟩
      have hv_split : (Finset.univ.filter fun j ↦ v j ∈ F_of i₀).card =
          I_v.card + (J_out.filter fun j ↦ v j ∈ F_of i₀).card :=
        card_filter_split (fun j ↦ v j ∈ F_of i₀) (fun j ↦ v j ∈ H) (fun _ hj ↦ hHF hj)
      have hx_split : (Finset.univ.filter fun j ↦ x j ∈ F_of i₀).card =
          I_x.card + (J_x_out.filter fun j ↦ x j ∈ F_of i₀).card :=
        card_filter_split (fun j ↦ x j ∈ F_of i₀) (fun j ↦ x j ∈ H) (fun _ hj ↦ hHF hj)
      have hi₀_mem : i₀ ∈ J_out.filter fun j ↦ v j ∈ F_of i₀ :=
        Finset.mem_filter.mpr ⟨hi₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
      have hpos_B : 1 ≤ (J_out.filter fun j ↦ v j ∈ F_of i₀).card :=
        Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
      have hge_m1 : d - 1 - k ≤ {j : Fin n | v j ∈ F_of i₀}.ncard := by
        rw [ncard_eq_card_filter, hv_split]
        change m ≤ I_v.card at hcard
        omega
      have hih := ih hm1_pos (F_of i₀) hFdim hge_m1
      rwa [ncard_eq_card_filter, ncard_eq_card_filter, hv_split, hx_split] at hih
    have hsum_F := Finset.sum_le_sum hF_ineq
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_F
    have hsum_Bv : ∑ F ∈ F_set, (J_out.filter fun j ↦ v j ∈ F).card = J_out.card := by
      have hswap : ∑ F ∈ F_set, (J_out.filter fun j ↦ v j ∈ F).card =
          ∑ j ∈ J_out, (F_set.filter fun F ↦ v j ∈ F).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h1 : ∀ j ∈ J_out, (F_set.filter fun F ↦ v j ∈ F).card = 1 := fun j hj ↦
        le_antisymm (huniq_F (Finset.mem_filter.mp hj).2)
          (Finset.card_pos.mpr ⟨F_of j, Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem F_of hj,
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩⟩)
      rw [hswap, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_Bx : ∑ F ∈ F_set, (J_x_out.filter fun j ↦ x j ∈ F).card ≤ J_x_out.card := by
      have hswap : ∑ F ∈ F_set, (J_x_out.filter fun j ↦ x j ∈ F).card =
          ∑ j ∈ J_x_out, (F_set.filter fun F ↦ x j ∈ F).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      exact (Finset.sum_le_sum fun j hj ↦ huniq_F (Finset.mem_filter.mp hj).2).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have hv_part : I_v.card + J_out.card = n := by
      simpa [I_v, J_out] using
        Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ v i ∈ H) (s := Finset.univ)
    have hx_part : I_x.card + J_x_out.card = n := by
      simpa [I_x, J_x_out] using
        Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ x i ∈ H) (s := Finset.univ)
    have hcomb : F_set.card * I_v.card + J_out.card ≤ F_set.card * I_x.card + J_x_out.card := by
      omega
    have hsplit_s : F_set.card = (F_set.card - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hmul_v : F_set.card * I_v.card = (F_set.card - 1) * I_v.card + I_v.card := by
      conv_lhs => rw [hsplit_s, add_mul, one_mul]
    have hmul_x : F_set.card * I_x.card = (F_set.card - 1) * I_x.card + I_x.card := by
      conv_lhs => rw [hsplit_s, add_mul, one_mul]
    have hmul : (F_set.card - 1) * I_v.card ≤ (F_set.card - 1) * I_x.card := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Let `W` be a `d`-dimensional vector space over a field `K`, and let `x, v : Fin n → W` be
families such that `v` spans `W`, every `x i` is nonzero, no two distinct `x i` and `x j` are
parallel, and every hyperplane `H` containing at least `d - 1` vectors of `v` contains at least
as many vectors of `x`. Then there exist a permutation `π : Equiv.Perm (Fin n)` and nonzero
scalars `c : Fin n → K` such that `v i = c i • x (π i)` for all `i`. -/
theorem exists_perm_smul_of_hyperplane_card_le {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {n d : ℕ} {x v : Fin n → W}
    (hW : Module.finrank K W = d)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hhyp : ∀ H : Submodule K W, Module.finrank K H + 1 = d →
      d - 1 ≤ {i : Fin n | v i ∈ H}.ncard →
      {i : Fin n | v i ∈ H}.ncard ≤ {i : Fin n | x i ∈ H}.ncard) :
    ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → K),
      (∀ i, c i ≠ 0) ∧ ∀ i, v i = c i • x (π i) := by
  classical
  have hfin : FiniteDimensional K W :=
    Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range v))
  rcases d with _ | _ | d
  · have hsub : Subsingleton W := Module.finrank_zero_iff.mp hW
    have hempty : IsEmpty (Fin n) := ⟨fun i ↦ hx0 i (Subsingleton.elim _ _)⟩
    exact ⟨Equiv.refl (Fin n), fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i ↦ IsEmpty.elim hempty i⟩
  · have hn_ne : n ≠ 0 := by
      intro hn0
      subst hn0
      have hbot : (⊤ : Submodule K W) ≤ ⊥ := by
        rw [← hspan]
        simp
      have := Submodule.finrank_mono hbot
      rw [finrank_top, finrank_bot, hW] at this
      omega
    have hn_le : n ≤ 1 := by
      by_contra! hn_gt
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
      have htop : Submodule.span K {x i1} = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton (hx0 i1)).trans hW.symm)
      exact hx_np i0 i1 hne (htop ▸ Submodule.mem_top)
    have hsub_fin : Subsingleton (Fin n) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    have hv0 : ∀ i : Fin n, v i ≠ 0 := fun i hvi ↦ by
      have hrange : Set.range v ⊆ {0} := by
        rintro _ ⟨j, rfl⟩
        rw [hsub_fin.elim j i, hvi]
        rfl
      have hbot : (⊤ : Submodule K W) ≤ ⊥ := by
        rw [← hspan, Submodule.span_le]
        exact hrange.trans (by simp)
      have := Submodule.finrank_mono hbot
      rw [finrank_top, finrank_bot, hW] at this
      omega
    have hmem : ∀ i : Fin n, v i ∈ Submodule.span K {x i} := fun i ↦ by
      have htop : Submodule.span K {x i} = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton (hx0 i)).trans hW.symm)
      rw [htop]
      exact Submodule.mem_top
    choose c hc using fun i ↦ Submodule.mem_span_singleton.mp (hmem i)
    refine ⟨Equiv.refl (Fin n), c, fun i hci ↦ hv0 i ?_, fun i ↦ ?_⟩
    · rw [← hc i, hci, zero_smul]
    · simp only [Equiv.refl_apply, (hc i).symm]
  · have hm1 : ∀ H : Submodule K W, Module.finrank K H = 1 →
        1 ≤ (Finset.univ.filter fun i ↦ v i ∈ H).card →
        (Finset.univ.filter fun i ↦ v i ∈ H).card ≤
          (Finset.univ.filter fun i ↦ x i ∈ H).card := by
      intro H hH hcard
      have hsub : d + 2 - 1 - d = 1 := by omega
      have hdown := hyperplane_card_le_downward (by omega) hW hspan hhyp d (by omega) H
        (hH.trans hsub.symm) (by rwa [ncard_eq_card_filter, hsub])
      rwa [ncard_eq_card_filter, ncard_eq_card_filter] at hdown
    let J_nz : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
    let I_z : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = 0
    let L_set : Finset (Submodule K W) := J_nz.image fun j ↦ Submodule.span K {v j}
    let vIn (L : Submodule K W) : ℕ := (Finset.univ.filter fun i ↦ v i ∈ L).card
    let xIn (L : Submodule K W) : ℕ := (Finset.univ.filter fun i ↦ x i ∈ L).card
    have hL_dim : ∀ L ∈ L_set, Module.finrank K L = 1 := by
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨j, hj, rfl⟩
      exact finrank_span_singleton (Finset.mem_filter.mp hj).2
    have hL_card : 2 ≤ L_set.card := by
      have hex1 : ∃ j₁, j₁ ∈ J_nz := by
        by_contra! hall
        have hbot : (⊤ : Submodule K W) ≤ ⊥ := by
          rw [← hspan, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          by_contra hvj
          exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
        have := Submodule.finrank_mono hbot
        rw [finrank_top, finrank_bot, hW] at this
        omega
      obtain ⟨j₁, hj₁⟩ := hex1
      let L₁ : Submodule K W := Submodule.span K {v j₁}
      have hL₁_dim : Module.finrank K L₁ = 1 :=
        finrank_span_singleton (Finset.mem_filter.mp hj₁).2
      have hex2 : ∃ j₂ ∈ J_nz, v j₂ ∉ L₁ := by
        by_contra! hall
        have htop : (⊤ : Submodule K W) ≤ L₁ := by
          rw [← hspan, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          by_cases hvj : v j = 0
          · simp [hvj]
          · exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
        have := Submodule.finrank_mono htop
        rw [finrank_top, hW, hL₁_dim] at this
        omega
      obtain ⟨j₂, hj₂, hvj₂⟩ := hex2
      have hne : L₁ ≠ Submodule.span K {v j₂} := fun h ↦
        hvj₂ (h ▸ Submodule.mem_span_singleton_self (v j₂))
      refine (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun L hL ↦ ?_)
      rcases Finset.mem_insert.mp hL with rfl | hL2
      · exact Finset.mem_image_of_mem _ hj₁
      · rw [Finset.mem_singleton.mp hL2]
        exact Finset.mem_image_of_mem _ hj₂
    have hvIn_le_xIn : ∀ L ∈ L_set, vIn L ≤ xIn L := by
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
      have hdim : Module.finrank K ↥(Submodule.span K {v j}) = 1 :=
        hL_dim _ hL
      have hge1 : 1 ≤ vIn (Submodule.span K {v j}) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Submodule.mem_span_singleton_self _⟩⟩
      exact hm1 _ hdim hge1
    have hspan_eq_of_mem : ∀ {w : W} {L : Submodule K W}, w ≠ 0 → L ∈ L_set → w ∈ L →
        Submodule.span K {w} = L := fun {w L} hw0 hL hwL ↦ by
      have hdim := hL_dim L hL
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
        ((finrank_span_singleton hw0).trans hdim.symm)
    have huniq_L : ∀ {w : W}, w ≠ 0 → (L_set.filter fun L ↦ w ∈ L).card ≤ 1 := by
      intro w hw0
      rw [Finset.card_le_one_iff]
      intro L₁ L₂ hL₁ L₂_mem
      exact (hspan_eq_of_mem hw0 (Finset.mem_filter.mp hL₁).1
        (Finset.mem_filter.mp hL₁).2).symm.trans
        (hspan_eq_of_mem hw0 (Finset.mem_filter.mp L₂_mem).1 (Finset.mem_filter.mp L₂_mem).2)
    have hsum_xIn_le : ∑ L ∈ L_set, xIn L ≤ n := by
      have hswap : ∑ L ∈ L_set, xIn L = ∑ i : Fin n, (L_set.filter fun L ↦ x i ∈ L).card := by
        simp only [xIn, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      exact (Finset.sum_le_sum fun i _ ↦ huniq_L (hx0 i)).trans (by simp)
    have hsum_vIn_eq : ∑ L ∈ L_set, vIn L = L_set.card * I_z.card + J_nz.card := by
      have hswap : ∑ L ∈ L_set, vIn L = ∑ i : Fin n, (L_set.filter fun L ↦ v i ∈ L).card := by
        simp only [vIn, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ v i = 0)]
      have hIz_sum : ∑ i ∈ I_z, (L_set.filter fun L ↦ v i ∈ L).card = L_set.card * I_z.card := by
        have hterm : ∀ i ∈ I_z, (L_set.filter fun L ↦ v i ∈ L).card = L_set.card := fun i hi ↦ by
          have hvi : v i = 0 := (Finset.mem_filter.mp hi).2
          rw [Finset.filter_eq_self.mpr fun L _ ↦ hvi ▸ L.zero_mem]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      have hJnz_sum : ∑ i ∈ J_nz, (L_set.filter fun L ↦ v i ∈ L).card = J_nz.card := by
        have hterm : ∀ i ∈ J_nz, (L_set.filter fun L ↦ v i ∈ L).card = 1 := fun i hi ↦
          le_antisymm (huniq_L (Finset.mem_filter.mp hi).2) (Finset.card_pos.mpr
            ⟨Submodule.span K {v i}, Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ hi, Submodule.mem_span_singleton_self (v i)⟩⟩)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      have hI_eq : Finset.univ.filter (fun i : Fin n ↦ v i = 0) = I_z := rfl
      have hJ_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ v i = 0) = J_nz := rfl
      rw [hI_eq, hJ_eq, hIz_sum, hJnz_sum]
    have hv_part : I_z.card + J_nz.card = n := by
      simpa [I_z, J_nz] using
        Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ v i = 0) (s := Finset.univ)
    have hsum_le_chain : L_set.card * I_z.card + J_nz.card ≤ I_z.card + J_nz.card := by
      rw [← hsum_vIn_eq, hv_part]
      exact (Finset.sum_le_sum hvIn_le_xIn).trans hsum_xIn_le
    have hIz_zero : I_z.card = 0 := by
      have h2 : 2 * I_z.card ≤ L_set.card * I_z.card := Nat.mul_le_mul_right I_z.card hL_card
      omega
    have hv0 : ∀ i : Fin n, v i ≠ 0 := fun i hvi ↦ by
      have him : i ∈ I_z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
      have hpos := Finset.card_pos.mpr ⟨i, him⟩
      omega
    have hJnz_univ : J_nz = Finset.univ := by
      rw [Finset.filter_eq_self]
      exact fun i _ ↦ hv0 i
    have hsum_vIn : ∑ L ∈ L_set, vIn L = n := by
      rw [hsum_vIn_eq, hIz_zero, mul_zero, zero_add, hJnz_univ, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : ∑ L ∈ L_set, vIn L = ∑ L ∈ L_set, xIn L :=
      le_antisymm (Finset.sum_le_sum hvIn_le_xIn) (hsum_xIn_le.trans_eq hsum_vIn.symm)
    have hx_in_Lset : ∀ i : Fin n, Submodule.span K {x i} ∈ L_set := fun i ↦ by
      have hswap : ∑ i' : Fin n, (L_set.filter fun L ↦ x i' ∈ L).card = n := by
        calc ∑ i' : Fin n, (L_set.filter fun L ↦ x i' ∈ L).card
            = ∑ L ∈ L_set, xIn L := by
                simp only [xIn, Finset.card_filter]
                exact Finset.sum_comm
          _ = n := hsum_eq.symm.trans hsum_vIn
      have hle : ∀ i' ∈ (Finset.univ : Finset (Fin n)),
          (L_set.filter fun L ↦ x i' ∈ L).card ≤ 1 := fun i' _ ↦ huniq_L (hx0 i')
      have hc1 := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hswap) i (Finset.mem_univ i)
      obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hc1
      rcases Finset.mem_filter.mp (hL ▸ Finset.mem_singleton_self L) with ⟨hL_in, hxi_in⟩
      rwa [hspan_eq_of_mem (hx0 i) hL_in hxi_in]
    have hcard_fiber : ∀ L : Submodule K W,
        Fintype.card {i : Fin n // Submodule.span K {v i} = L} =
          Fintype.card {j : Fin n // Submodule.span K {x j} = L} := fun L ↦ by
      by_cases hL : L ∈ L_set
      · have hv_iff : ∀ i : Fin n, Submodule.span K {v i} = L ↔ v i ∈ L := fun i ↦
          ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hv0 i) hL⟩
        have hx_iff : ∀ j : Fin n, Submodule.span K {x j} = L ↔ x j ∈ L := fun j ↦
          ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hx0 j) hL⟩
        have h_eq := (Finset.sum_eq_sum_iff_of_le hvIn_le_xIn).mp hsum_eq L hL
        simpa only [vIn, xIn, Fintype.card_subtype, hv_iff, hx_iff] using h_eq
      · have : IsEmpty {i : Fin n // Submodule.span K {v i} = L} :=
          ⟨fun ⟨i, hi⟩ ↦ hL (hi ▸ Finset.mem_image_of_mem _ (hJnz_univ ▸ Finset.mem_univ i))⟩
        have : IsEmpty {j : Fin n // Submodule.span K {x j} = L} :=
          ⟨fun ⟨j, hj⟩ ↦ hL (hj ▸ hx_in_Lset j)⟩
        simp
    let ef (L : Submodule K W) := Fintype.equivOfCardEq (hcard_fiber L)
    let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv ef
    have hmem : ∀ i : Fin n, v i ∈ Submodule.span K {x (π i)} := fun i ↦ by
      have hmap : Submodule.span K {x (π i)} = Submodule.span K {v i} :=
        Equiv.ofFiberEquiv_map ef i
      rw [hmap]
      exact Submodule.mem_span_singleton_self (v i)
    choose c hc using fun i ↦ Submodule.mem_span_singleton.mp (hmem i)
    refine ⟨π, c, fun i hci ↦ hv0 i ?_, fun i ↦ (hc i).symm⟩
    rw [← hc i, hci, zero_smul]

/-- Specialization of `exists_perm_smul_of_hyperplane_card_le` to `2 ≤ n`, where nonvanishing
`∀ i, x i ≠ 0` follows automatically from pairwise non-parallelism `x i ∉ Submodule.span K {x j}`.
-/
theorem exists_perm_smul_of_hyperplane_card_le_of_two_le {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {n d : ℕ} (hn : 2 ≤ n) {x v : Fin n → W}
    (hW : Module.finrank K W = d)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hhyp : ∀ H : Submodule K W, Module.finrank K H + 1 = d →
      d - 1 ≤ {i : Fin n | v i ∈ H}.ncard →
      {i : Fin n | v i ∈ H}.ncard ≤ {i : Fin n | x i ∈ H}.ncard) :
    ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → K),
      (∀ i, c i ≠ 0) ∧ ∀ i, v i = c i • x (π i) := by
  have hx0 : ∀ i : Fin n, x i ≠ 0 := fun i hxi ↦ by
    let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h
      by_cases hi0 : i.1 = 0 <;> simp [j, hi0] at hval
    exact hx_np i j hij (hxi ▸ Submodule.zero_mem _)
  exact exists_perm_smul_of_hyperplane_card_le hW hspan hx0 hx_np hhyp

/-- Dual-functional support bridge for the hyperplane incidence permutation lemma: if `v` spans a
`d`-dimensional `K`-vector space `W`, every `x i` is nonzero, the `x i` are pairwise non-parallel,
and every nonzero linear functional `f : Module.Dual K W` with
`{i | f (v i) ≠ 0}.ncard ≤ n - d + 1` satisfies
`{i | f (x i) ≠ 0}.ncard ≤ {i | f (v i) ≠ 0}.ncard`, then `v` is a permutation and nonzero
rescaling of `x`. -/
theorem exists_perm_smul_of_dual_support_le {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {n d : ℕ} {x v : Fin n → W}
    (hW : Module.finrank K W = d)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hx0 : ∀ i, x i ≠ 0)
    (hx_np : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j})
    (hdual : ∀ f : Module.Dual K W, f ≠ 0 →
      {i : Fin n | f (v i) ≠ 0}.ncard ≤ n - d + 1 →
      {i : Fin n | f (x i) ≠ 0}.ncard ≤ {i : Fin n | f (v i) ≠ 0}.ncard) :
    ∃ (π : Equiv.Perm (Fin n)) (c : Fin n → K),
      (∀ i, c i ≠ 0) ∧ ∀ i, v i = c i • x (π i) := by
  classical
  have hfin : FiniteDimensional K W :=
    Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range v))
  refine exists_perm_smul_of_hyperplane_card_le hW hspan hx0 hx_np ?_
  intro H hH hvH
  have hquot : Module.finrank K (W ⧸ H) = 1 := by
    have hadd := H.finrank_quotient_add_finrank
    rw [hW] at hadd
    omega
  obtain ⟨f, hf0, hfker⟩ := Submodule.exists_dual_ker_eq_of_finrank_quotient_eq_one H hquot
  have hv_iff : ∀ i : Fin n, v i ∈ H ↔ ¬ f (v i) ≠ 0 := fun i ↦ by
    rw [← hfker, LinearMap.mem_ker, not_not]
  have hx_iff : ∀ i : Fin n, x i ∈ H ↔ ¬ f (x i) ≠ 0 := fun i ↦ by
    rw [← hfker, LinearMap.mem_ker, not_not]
  have hv_part : {i : Fin n | v i ∈ H}.ncard + {i : Fin n | f (v i) ≠ 0}.ncard = n := by
    rw [ncard_eq_card_filter, ncard_eq_card_filter]
    have h := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ f (v i) ≠ 0)
      (s := Finset.univ)
    simpa [hv_iff, add_comm] using h
  have hx_part : {i : Fin n | x i ∈ H}.ncard + {i : Fin n | f (x i) ≠ 0}.ncard = n := by
    rw [ncard_eq_card_filter, ncard_eq_card_filter]
    have h := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ f (x i) ≠ 0)
      (s := Finset.univ)
    simpa [hx_iff, add_comm] using h
  have hle : {i : Fin n | f (v i) ≠ 0}.ncard ≤ n - d + 1 := by omega
  have hdual_f := hdual f hf0 hle
  omega

/-- Concrete non-vacuity witness for `exists_perm_smul_of_hyperplane_card_le` on `Fin 3 → ℚ` with
`n = 4` and `d = 3`, where `v` is a nontrivial derangement and non-unit rescaling of `x`. -/
theorem exists_perm_smul_of_hyperplane_card_le_witness_rat :
    ∃ x v : Fin 4 → Fin 3 → ℚ,
      Module.finrank ℚ (Fin 3 → ℚ) = 3 ∧
      Submodule.span ℚ (Set.range v) = ⊤ ∧
      (∀ i, x i ≠ 0) ∧
      (∀ i j, i ≠ j → x i ∉ Submodule.span ℚ {x j}) ∧
      (∀ H : Submodule ℚ (Fin 3 → ℚ), Module.finrank ℚ H + 1 = 3 →
        3 - 1 ≤ {i : Fin 4 | v i ∈ H}.ncard →
        {i : Fin 4 | v i ∈ H}.ncard ≤ {i : Fin 4 | x i ∈ H}.ncard) ∧
      (∀ i, v i ∉ Submodule.span ℚ {x i}) ∧
      (∀ i j, v i ≠ x j) ∧
      ∃ (π : Equiv.Perm (Fin 4)) (c : Fin 4 → ℚ),
        (∀ i, c i ≠ 0) ∧ (∀ i, v i = c i • x (π i)) ∧ π ≠ 1 ∧ ∀ i, c i ≠ 1 := by
  classical
  let e : Fin 3 → Fin 3 → ℚ := fun j ↦ Pi.single j (1 : ℚ)
  let x : Fin 4 → Fin 3 → ℚ := fun i ↦ match i with
    | 0 => e 0
    | 1 => e 1
    | 2 => e 2
    | 3 => fun _ ↦ 1
  let π₀ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
  let c₀ : Fin 4 → ℚ := ![2, 3, -1, 5]
  let v : Fin 4 → Fin 3 → ℚ := fun i ↦ c₀ i • x (π₀ i)
  have hW : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
  have hc₀_nz : ∀ i : Fin 4, c₀ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [c₀]
  have hπ0 : π₀ 0 = 1 := by decide
  have hπ1 : π₀ 1 = 0 := by decide
  have hπ2 : π₀ 2 = 3 := by decide
  have hπ3 : π₀ 3 = 2 := by decide
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hbasis : Submodule.span ℚ (Set.range e) = ⊤ := by
      have h1 := (Pi.basisFun ℚ (Fin 3)).span_eq
      have he_eq : ⇑(Pi.basisFun ℚ (Fin 3)) = e := funext fun j ↦ Pi.basisFun_apply ℚ (Fin 3) j
      rwa [he_eq] at h1
    have he_mem : ∀ j : Fin 3, e j ∈ Submodule.span ℚ (Set.range v) := fun j ↦ by
      fin_cases j <;> dsimp
      · have h1 : v 1 = (3 : ℚ) • e 0 := by simp [v, c₀, hπ1, x]
        have he0 : e 0 = (3 : ℚ)⁻¹ • v 1 := by rw [h1, smul_smul]; norm_num
        rw [he0]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · have h0 : v 0 = (2 : ℚ) • e 1 := by simp [v, c₀, hπ0, x]
        have he1 : e 1 = (2 : ℚ)⁻¹ • v 0 := by rw [h0, smul_smul]; norm_num
        rw [he1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · have h3 : v 3 = (5 : ℚ) • e 2 := by simp [v, c₀, hπ3, x]
        have he2 : e 2 = (5 : ℚ)⁻¹ • v 3 := by rw [h3, smul_smul]; norm_num
        rw [he2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)
    have hle : Submodule.span ℚ (Set.range e) ≤ Submodule.span ℚ (Set.range v) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact he_mem j)
    rw [hbasis] at hle
    exact hle Submodule.mem_top
  have hx0 : ∀ i : Fin 4, x i ≠ 0 := fun i h ↦ by
    fin_cases i
    · have := congrFun h 0; simp [x, e] at this
    · have := congrFun h 1; simp [x, e] at this
    · have := congrFun h 2; simp [x, e] at this
    · have := congrFun h 0; simp [x] at this
  have hx_np : ∀ i j : Fin 4, i ≠ j → x i ∉ Submodule.span ℚ {x j} := fun i j hij hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨k, hk⟩
    fin_cases j
    · have h1 := congrFun hk 1
      have h2 := congrFun hk 2
      fin_cases i
      · exact absurd rfl hij
      · simp [x, e] at h1
      · simp [x, e] at h2
      · simp [x, e] at h1
    · have h0 := congrFun hk 0
      have h2 := congrFun hk 2
      fin_cases i
      · simp [x, e] at h0
      · exact absurd rfl hij
      · simp [x, e] at h2
      · simp [x, e] at h0
    · have h0 := congrFun hk 0
      have h1 := congrFun hk 1
      fin_cases i
      · simp [x, e] at h0
      · simp [x, e] at h1
      · exact absurd rfl hij
      · simp [x, e] at h0
    · have h0 := congrFun hk 0
      have h1 := congrFun hk 1
      have h2 := congrFun hk 2
      fin_cases i
      · simp [x, e] at h0 h1; linarith
      · simp [x, e] at h0 h1; linarith
      · simp [x, e] at h0 h2; linarith
      · exact absurd rfl hij
  have hhyp : ∀ H : Submodule ℚ (Fin 3 → ℚ), Module.finrank ℚ H + 1 = 3 →
      3 - 1 ≤ {i : Fin 4 | v i ∈ H}.ncard →
      {i : Fin 4 | v i ∈ H}.ncard ≤ {i : Fin 4 | x i ∈ H}.ncard := fun H _ _ ↦ by
    rw [ncard_eq_card_filter, ncard_eq_card_filter]
    have hcard_eq : (Finset.univ.filter fun i ↦ v i ∈ H).card =
        (Finset.univ.filter fun i ↦ x (π₀ i) ∈ H).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      exact H.smul_mem_iff (hc₀_nz i)
    rw [hcard_eq]
    have himg : (Finset.univ.filter fun i ↦ x (π₀ i) ∈ H).image π₀ =
        Finset.univ.filter fun i ↦ x i ∈ H := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi,
        fun hj ↦ ⟨π₀.symm j, by simpa using hj, π₀.apply_symm_apply j⟩⟩
    rw [← himg, Finset.card_image_of_injective _ π₀.injective]
  have hv_np : ∀ i : Fin 4, v i ∉ Submodule.span ℚ {x i} := fun i hmem ↦ by
    have hmem' : x (π₀ i) ∈ Submodule.span ℚ {x i} :=
      (Submodule.smul_mem_iff _ (hc₀_nz i)).mp hmem
    have hne : π₀ i ≠ i := by fin_cases i <;> decide
    exact hx_np (π₀ i) i hne hmem'
  have hx_val : ∀ j : Fin 4, ∀ a : Fin 3, x j a = 0 ∨ x j a = 1 := fun j a ↦ by
    fin_cases j <;> fin_cases a <;> simp [x, e]
  have hv_ne_x : ∀ i j : Fin 4, v i ≠ x j := fun i j hij ↦ by
    fin_cases i
    · have h := congrFun hij 1
      simp [v, c₀, hπ0, x, e] at h
      rcases hx_val j 1 with h0 | h1 <;> linarith
    · have h := congrFun hij 0
      simp [v, c₀, hπ1, x, e] at h
      rcases hx_val j 0 with h0 | h1 <;> linarith
    · have h := congrFun hij 0
      simp [v, c₀, hπ2, x] at h
      rcases hx_val j 0 with h0 | h1 <;> linarith
    · have h := congrFun hij 2
      simp [v, c₀, hπ3, x, e] at h
      rcases hx_val j 2 with h0 | h1 <;> linarith
  obtain ⟨π, c, hc, hvc⟩ := exists_perm_smul_of_hyperplane_card_le hW hspan hx0 hx_np hhyp
  have hpi_ne : π ≠ 1 := fun h1 ↦ hv_np 0 (by
    rw [hvc 0, h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hc_ne_one : ∀ i : Fin 4, c i ≠ 1 := fun i hci ↦ hv_ne_x i (π i) (by
    rw [hvc i, hci, one_smul])
  exact ⟨x, v, hW, hspan, hx0, hx_np, hhyp, hv_np, hv_ne_x, π, c, hc, hvc, hpi_ne, hc_ne_one⟩

end HyperplaneLemma

end Papers.arxiv_2112_13793
