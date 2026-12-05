module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00774.TriplesAndLines
import Mathlib.Tactic.LinearCombination

/-!
# Section 3 (Part 1B): Dimension and Geometry of $\mathcal{R}_i$ (Propositions 3, 4, and 5)

This module formalizes Propositions 3, 4, and 5 of Section 3 (*Switching construction*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Line-moment identity on $\mathcal{R}_i$**:
   - `sum_line_mul_eq_zero_of_mem_tripleSubspace`: for every `c ∈ tripleSubspace F m P_i` and every
     nonzero direction `v : Fin m → F`, $\sum_{t \in F} t \cdot c(P_i + t v) = 0$.
2. **Propositions 3, 4, and 5**:
   - **Proposition 4** (``, `proposition_4`): every triple
     $\mathbf{c} \in \mathcal{R}_i$ lies on an affine line passing through $P_i$.
   - **Proposition 3** (``, `card_linesThrough`, `natCard_lines_through`,
     `finrank_tripleSubspace`, `proposition_3`): each point $P_i \in AG(m, q)$ lies on
     $[m]_q = \frac{q^m - 1}{q - 1}$ affine lines (`AffineSubspace.linesThrough`),
     $\dim \mathcal{R}_i = q^m - [m]_q - 1$, $d(\mathcal{R}_i) = 3$, and for $m = 1$
     we have $\mathcal{R}_i = {RM}_q(q - 3, 1)$ (`tripleSubspace_one_eq_rmCodimTwo`), while for
     $q \ge 3$ and $m \ge 2$ the inclusion is strict (`tripleSubspace_lt_rmCodimTwo`).
   - **Proposition 5** (``, `rmSubconstituent`, `proposition_5`): for any weight-$2$
     word $\mathbf{x} \in {RM}_q^{(2)}((q - 1)m - 2, m)$ with
     $\mathrm{supp}(\mathbf{x}) = \{P_j, P_k\}$ and $P_i \ne P_j, P_k$ collinear with $P_j, P_k$,
     there exists a triple $\mathbf{c} \in \mathcal{R}_i$ with
     $\mathrm{supp}(\mathbf{c}) = \{P_i, P_j, P_k\}$ and $d(\mathbf{c}, \mathbf{x}) = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators Affine

variable (F : Type*) [Field F] [Fintype F]

/-! ### 1. Line-Moment Identity on $\mathcal{R}_i$ -/

/-- **Line-moment identity on $\mathcal{R}_i$**: for every `c ∈ tripleSubspace F m P_i` and every
nonzero direction vector `v : Fin m → F` (`v ≠ 0`),
$\sum_{t \in F} t \cdot c(P_i + t \cdot v) = 0$. -/
theorem sum_line_mul_eq_zero_of_mem_tripleSubspace [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {c : (Fin m → F) → F} (hc : c ∈ tripleSubspace F m P_i) {v : Fin m → F} (hv : v ≠ 0) :
    ∑ t : F, t * c (P_i + t • v) = 0 := by
  rw [tripleSubspace_def] at hc
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro c ⟨hTrip, hc1⟩
    have hPi_mem : P_i ∈ wordSupport c := mem_wordSupport.mpr (by rw [hc1]; exact one_ne_zero)
    let l : AffineSubspace F (Fin m → F) := line[F, P_i, P_i + v]
    have hne_v : P_i ≠ P_i + v := fun h ↦ hv (add_eq_left.mp h.symm)
    have hl : l.IsLine := AffineSubspace.isLine_affineSpan_pair hne_v
    have hPi_l : P_i ∈ l := left_mem_affineSpan_pair F P_i (P_i + v)
    have hPt_l : ∀ t : F, P_i + t • v ∈ l := fun t ↦
      (mem_affineSpan_pair_iff F).mpr ⟨t, by simp⟩
    by_cases hex : ∃ Q ∈ wordSupport c, Q ≠ P_i ∧ Q ∈ l
    · rcases hex with ⟨P_j, hPj_supp, hPj_ne, hPj_l⟩
      have hl_eq : l = line[F, P_i, P_j] :=
        (hl.eq_affineSpan_pair hPi_l hPj_l hPj_ne.symm).symm
      have hsupp_l : (wordSupport c : Set (Fin m → F)) ⊆ l := by
        rw [hl_eq]
        exact ((liesOnLine_iff F).mp
          (liesOnLine_affineSpan_pair_of_isTriple F hTrip hPi_mem hPj_supp hPj_ne.symm)).2
      rcases (mem_rmCodimTwo_iff F).mp ((isTriple_iff F).mp hTrip).1 with ⟨hsum0, hsumP⟩
      have hvec0 : ∑ Q : Fin m → F, c Q • (Q - P_i) = 0 := by
        simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, hsumP]
      have hvec_line : (∑ t : F, (t * c (P_i + t • v)) • v) =
          ∑ Q : Fin m → F, c Q • (Q - P_i) := by
        have himg : (∑ t : F, (t * c (P_i + t • v)) • v) =
            ∑ Q ∈ Finset.univ.image (fun t : F ↦ P_i + t • v), c Q • (Q - P_i) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [mul_comm t, mul_smul]
          · intro t₁ _ t₂ _ h
            have : (t₁ - t₂) • v = 0 := by
              rw [sub_smul]
              exact sub_eq_zero.mpr (add_left_cancel h)
            exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
        rw [himg]
        refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ_not ↦ ?_
        by_cases hQ_supp : Q ∈ wordSupport c
        · exfalso
          apply hQ_not
          have hQ_mem : Q ∈ l := hsupp_l hQ_supp
          obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff F).mp hQ_mem
          simp only [add_sub_cancel_left] at ht
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
        · rw [mem_wordSupport, not_not] at hQ_supp
          simp [hQ_supp]
      rw [hvec0, ← Finset.sum_smul] at hvec_line
      exact (smul_eq_zero.mp hvec_line).resolve_right hv
    · push Not at hex
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t = 0
      · subst ht; simp
      · have hne_Pi : P_i + t • v ≠ P_i := by
          intro h
          have : t • v = 0 := add_eq_left.mp h
          exact ht ((smul_eq_zero.mp this).resolve_right hv)
        have hnot_supp : P_i + t • v ∉ wordSupport c := fun hsupp ↦
          hex (P_i + t • v) hsupp hne_Pi (hPt_l t)
        rw [mem_wordSupport, not_not] at hnot_supp
        simp [hnot_supp]
  · simp
  · intro x y _ _ hx hy
    simp [mul_add, Finset.sum_add_distrib, hx, hy]
  · intro a x _ hx
    have : (∑ t : F, t * (a • x) (P_i + t • v)) = a * ∑ t : F, t * x (P_i + t • v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, hx, mul_zero]

/-! ### 2. Propositions 3, 4, and 5 -/

/-- **Proposition 4** (``): for any $q \ge 3$ and $m \ge 1$, every triple
$\mathbf{c} \in \mathcal{R}_i \le {RM}_q((q - 1)m - 2, m)$ lies on an affine line passing through
the point $P_i$. -/
theorem proposition_4 [DecidableEq F] {m : ℕ} {P_i : Fin m → F} {c : (Fin m → F) → F}
    (hc_trip : IsTriple F c) (hc_mem : c ∈ tripleSubspace F m P_i) :
    ∃ l : AffineSubspace F (Fin m → F), P_i ∈ l ∧ LiesOnLine F c l := by
  have hcard : #(wordSupport c) = 3 := ((isTriple_iff F).mp hc_trip).2
  have hex_ne : ∃ P_a ∈ wordSupport c, P_a ≠ P_i := by
    obtain ⟨P_a, hPa_supp, hPa_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simp [hcard] : #({P_i} : Finset (Fin m → F)) < #(wordSupport c))
    exact ⟨P_a, hPa_supp, Finset.notMem_singleton.mp hPa_not⟩
  rcases hex_ne with ⟨P_a, hPa_supp, hPa_ne⟩
  let v : Fin m → F := P_a - P_i
  have hv : v ≠ 0 := sub_ne_zero.mpr hPa_ne
  have hline_sum := sum_line_mul_eq_zero_of_mem_tripleSubspace F hc_mem hv
  have hex_t2 : ∃ t₂ : F, t₂ ≠ 0 ∧ t₂ ≠ 1 ∧ c (P_i + t₂ • v) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_eq : (∑ t : F, t * c (P_i + t • v)) = c P_a := by
      rw [Finset.sum_eq_single (1 : F)]
      · simp [v]
      · intro t _ ht1
        by_cases ht0 : t = 0
        · subst ht0; simp
        · simp [hall t ht0 ht1]
      · simp
    exact (mem_wordSupport.mp hPa_supp) (hsum_eq.symm.trans hline_sum)
  rcases hex_t2 with ⟨t₂, _, ht₂1, hct₂⟩
  let P_b : Fin m → F := P_i + t₂ • v
  have hPb_supp : P_b ∈ wordSupport c := mem_wordSupport.mpr hct₂
  have hPa_ne_Pb : P_a ≠ P_b := by
    intro h
    have : (1 - t₂) • v = 0 := by
      rw [sub_smul, one_smul]
      dsimp [P_b, v] at h ⊢
      linear_combination h
    exact ht₂1 (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)).symm
  have hlies := liesOnLine_affineSpan_pair_of_isTriple F hc_trip hPa_supp hPb_supp hPa_ne_Pb
  have hPi_in : P_i ∈ line[F, P_a, P_b] := by
    have hl_eq : line[F, P_i, P_a] = line[F, P_a, P_b] :=
      ((AffineSubspace.isLine_affineSpan_pair hPa_ne.symm).eq_affineSpan_pair
        (right_mem_affineSpan_pair F P_i P_a)
        ((mem_affineSpan_pair_iff F).mpr ⟨t₂, rfl⟩) hPa_ne_Pb).symm
    rw [← hl_eq]
    exact left_mem_affineSpan_pair F P_i P_a
  exact ⟨line[F, P_a, P_b], hPi_in, hlies⟩

/-- In $AG(m, q)$, each point $P_i \in F^m$ has exactly
$[m]_q = \frac{q^m - 1}{q - 1}$ affine lines passing through it
(Section 3, proof of Proposition 3, p. 3). -/
theorem card_linesThrough {m : ℕ} (P_i : Fin m → F) :
    (AffineSubspace.linesThrough F P_i).card = QAnalogue.qInt (Fintype.card F) m := by
  have hmul := AffineSubspace.mul_card_linesThrough (K := F) (V := Fin m → F) P_i
  rw [Nat.card_eq_fintype_card, Module.finrank_fin_fun] at hmul
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqA := qInt_nat_mul_sub_one (by omega : 1 ≤ Fintype.card F) m
  have hmul' :
      (AffineSubspace.linesThrough F P_i).card * (Fintype.card F - 1) =
        QAnalogue.qInt (Fintype.card F) m * (Fintype.card F - 1) := by
    rw [mul_comm, hmul, hqA]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) hmul'

/-- In $AG(m, q)$, the subtype of affine lines passing through $P_i \in F^m$ has cardinality
$[m]_q$ (Section 3, proof of Proposition 3, p. 3). -/
theorem natCard_lines_through {m : ℕ} (P_i : Fin m → F) :
    Nat.card {l : AffineSubspace F (Fin m → F) // l.IsLine ∧ P_i ∈ l} =
      QAnalogue.qInt (Fintype.card F) m := by
  classical
  let L := AffineSubspace.linesThrough F P_i
  have heq : Nat.card {l : AffineSubspace F (Fin m → F) // l.IsLine ∧ P_i ∈ l} =
      Fintype.card L := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨l, hl⟩ ↦ ⟨l, (AffineSubspace.mem_linesThrough_iff).mpr hl⟩
        invFun := fun ⟨l, hl⟩ ↦ ⟨l, (AffineSubspace.mem_linesThrough_iff).mp hl⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Fintype.card_coe, card_linesThrough F P_i]

/-- In $AG(m, q)$, each point $P_i \in F^m$ has exactly $\frac{q^m - 1}{q - 1}$ affine lines
passing through it (Section 3, proof of Proposition 3, p. 3). -/
theorem natCard_lines_through_eq_div {m : ℕ} (P_i : Fin m → F) :
    Nat.card {l : AffineSubspace F (Fin m → F) // l.IsLine ∧ P_i ∈ l} =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  rw [natCard_lines_through F P_i, qInt_nat_eq_div (Fintype.one_lt_card)]

/-- **Proposition 3 (Dimension of $\mathcal{R}_i$)** (``): for any finite field $F$
with $q = |F| \ge 3$, $m \ge 1$, and basepoint $P_i \in F^m$,
$$\dim_F \mathcal{R}_i = q^m - [m]_q - 1.$$ -/
@[simp]
theorem finrank_tripleSubspace [DecidableEq F] {m : ℕ} (P_i : Fin m → F) :
    Module.finrank F (tripleSubspace F m P_i) =
      Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1 := by
  classical
  let L : Finset (AffineSubspace F (Fin m → F)) := AffineSubspace.linesThrough F P_i
  have hL_spec : ∀ l : L, ∃ Q : Fin m → F, Q ∈ l.1 ∧ Q ≠ P_i := fun l ↦
    ((AffineSubspace.mem_linesThrough_iff).mp l.2).1.exists_ne_mem P_i
  let rep : L → Fin m → F := fun l ↦ Classical.choose (hL_spec l)
  have hrep_mem : ∀ l : L, rep l ∈ l.1 := fun l ↦ (Classical.choose_spec (hL_spec l)).1
  have hrep_ne : ∀ l : L, rep l ≠ P_i := fun l ↦ (Classical.choose_spec (hL_spec l)).2
  have hrep_line : ∀ l : L, line[F, P_i, rep l] = l.1 := fun l ↦
    have hmem := (AffineSubspace.mem_linesThrough_iff).mp l.2
    hmem.1.eq_affineSpan_pair hmem.2 (hrep_mem l) (hrep_ne l).symm
  have hrep_inj : Function.Injective rep := by
    intro l₁ l₂ h
    apply Subtype.ext
    rw [← hrep_line l₁, ← hrep_line l₂, h]
  let S : Finset (Fin m → F) := L.attach.image rep
  have hcard_S : #S = QAnalogue.qInt (Fintype.card F) m := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach, card_linesThrough F P_i]
  have hPi_notMem_S : P_i ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
    intro l
    exact hrep_ne l
  let U : Finset (Fin m → F) := Finset.univ \ insert P_i S
  have hcard_U : #U = Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1 := by
    have hsub : insert P_i S ⊆ (Finset.univ : Finset (Fin m → F)) := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hPi_notMem_S, hcard_S,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
  let res : tripleSubspace F m P_i →ₗ[F] (U → F) :=
    { toFun := fun c Q ↦ c.1 Q.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    have hU0 : ∀ Q ∈ U, c Q = 0 := fun Q hQ ↦ congrFun hker ⟨Q, hQ⟩
    have hS0 : ∀ l : L, c (rep l) = 0 := by
      intro l
      let Q₀ := rep l
      have hQ₀_ne : Q₀ ≠ P_i := hrep_ne l
      let v := Q₀ - P_i
      have hv : v ≠ 0 := sub_ne_zero.mpr hQ₀_ne
      have hsum := sum_line_mul_eq_zero_of_mem_tripleSubspace F hc hv
      have hsingle : (∑ t : F, t * c (P_i + t • v)) = c Q₀ := by
        rw [Finset.sum_eq_single (1 : F)]
        · simp [v, Q₀]
        · intro t _ ht1
          by_cases ht0 : t = 0
          · subst ht0; simp
          · have hPt_ne : P_i + t • v ≠ P_i := by
              intro h; exact ht0 ((smul_eq_zero.mp (add_eq_left.mp h)).resolve_right hv)
            have hPt_U : P_i + t • v ∈ U := by
              rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
              refine ⟨Finset.mem_univ _, hPt_ne, ?_⟩
              simp only [S, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
              intro l' hl'
              have hmem_l : P_i + t • v ∈ l.1 := by
                rw [← hrep_line l]
                exact (mem_affineSpan_pair_iff F).mpr ⟨t, rfl⟩
              have hmem_l' := (AffineSubspace.mem_linesThrough_iff).mp l'.2
              have hmem_l0 := (AffineSubspace.mem_linesThrough_iff).mp l.2
              have hl_eq : l'.1 = l.1 := hmem_l'.1.eq_of_mem_of_ne hmem_l0.1 hPt_ne.symm
                hmem_l'.2 (hl' ▸ hrep_mem l') hmem_l0.2 hmem_l
              have hl'_eq : l' = l := Subtype.ext hl_eq
              subst hl'_eq
              have : (t - 1) • v = 0 := by
                rw [sub_smul, one_smul]
                dsimp [v, Q₀] at hl' ⊢
                linear_combination -hl'
              exact ht1 (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv))
            simp [hU0 _ hPt_U]
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact hsingle.symm.trans hsum
    have hnotPi0 : ∀ Q : Fin m → F, Q ≠ P_i → c Q = 0 := by
      intro Q hQ
      by_cases hQS : Q ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_attach, true_and] at hQS
        rcases hQS with ⟨l, rfl⟩
        exact hS0 l
      · refine hU0 Q ?_
        simp [U, hQ, hQS]
    have hPi0 : c P_i = 0 := by
      have hsum0 := ((mem_rmCodimTwo_iff F).mp (tripleSubspace_le_rmCodimTwo F m P_i hc)).1
      rw [Finset.sum_eq_single P_i (fun Q _ hQ ↦ hnotPi0 Q hQ) (by simp)] at hsum0
      exact hsum0
    ext Q
    by_cases hQ : Q = P_i
    · subst hQ; exact hPi0
    · exact hnotPi0 Q hQ
  have hres_surj : Function.Surjective res := by
    have hbasis : ∀ Q : U, ∃ c ∈ tripleSubspace F m P_i,
        ∀ Q' : U, c Q'.1 = if Q' = Q then 1 else 0 := by
      rintro ⟨Q, hQ⟩
      have hQ_sdiff := Finset.mem_sdiff.mp hQ
      have hQ_not_ins : Q ≠ P_i ∧ Q ∉ S := by
        simpa [Finset.mem_insert, not_or] using hQ_sdiff.2
      have hQ_ne_Pi : Q ≠ P_i := hQ_not_ins.1
      have hQ_not_S : Q ∉ S := hQ_not_ins.2
      let l₀ : AffineSubspace F (Fin m → F) := line[F, P_i, Q]
      have hl₀_mem : l₀ ∈ L := (AffineSubspace.mem_linesThrough_iff).mpr
        ⟨AffineSubspace.isLine_affineSpan_pair hQ_ne_Pi.symm, left_mem_affineSpan_pair F P_i Q⟩
      let Q₀ : Fin m → F := rep ⟨l₀, hl₀_mem⟩
      have hQ₀_S : Q₀ ∈ S := Finset.mem_image.mpr ⟨⟨l₀, hl₀_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hQ₀_ne_Pi : Q₀ ≠ P_i := hrep_ne ⟨l₀, hl₀_mem⟩
      have hQ_ne_Q₀ : Q ≠ Q₀ := fun h ↦ hQ_not_S (h ▸ hQ₀_S)
      have hQ_mem_span : Q ∈ line[F, P_i, Q₀] := by
        rw [hrep_line ⟨l₀, hl₀_mem⟩]
        exact right_mem_affineSpan_pair F P_i Q
      obtain ⟨u, hQ_eq⟩ := (mem_affineSpan_pair_iff F).mp hQ_mem_span
      have htrip := isTriple_collinearTriple F hQ₀_ne_Pi.symm hQ_ne_Pi.symm hQ_ne_Q₀.symm hQ_eq
      let c₀ := collinearTriple F P_i Q₀ Q u
      have hc₀_mem : c₀ ∈ tripleSubspace F m P_i :=
        mem_tripleSubspace_of_isTriple_of_eq_one F htrip.1 htrip.2.1
      have hu1 : u - 1 ≠ 0 := by
        intro h0
        apply hQ_ne_Q₀
        have : u = 1 := sub_eq_zero.mp h0
        simp [hQ_eq, this]
      let c := (u - 1) • c₀
      refine ⟨c, Submodule.smul_mem _ _ hc₀_mem, ?_⟩
      rintro ⟨Q', hQ'⟩
      by_cases hQQ' : Q' = Q
      · have heq_sub : (⟨Q', hQ'⟩ : U) = ⟨Q, hQ⟩ := Subtype.ext hQQ'
        rw [ite_eq_left heq_sub]
        change (u - 1) * c₀ Q' = 1
        dsimp [c₀]
        rw [hQQ', htrip.2.2.2.1, mul_one_div_cancel hu1]
      · have hne_sub : (⟨Q', hQ'⟩ : U) ≠ ⟨Q, hQ⟩ := fun h ↦ hQQ' (congrArg Subtype.val h)
        rw [ite_eq_right hne_sub]
        have hQ'_not_ins : Q' ≠ P_i ∧ Q' ∉ S := by
          simpa [Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hQ').2
        have hQ'_ne_Pi : Q' ≠ P_i := hQ'_not_ins.1
        have hQ'_ne_Q₀ : Q' ≠ Q₀ := fun h ↦ hQ'_not_ins.2 (h ▸ hQ₀_S)
        have hQ'_not_supp : Q' ∉ wordSupport c₀ := by
          rw [htrip.2.2.2.2]
          simp [hQ'_ne_Pi, hQ'_ne_Q₀, hQQ']
        rw [mem_wordSupport, not_not] at hQ'_not_supp
        simp [c, hQ'_not_supp]
    intro f
    choose c hc_mem hc_eval using hbasis
    refine ⟨⟨∑ Q : U, f Q • c Q,
      Submodule.sum_mem _ fun Q _ ↦ Submodule.smul_mem _ (f Q) (hc_mem Q)⟩, ?_⟩
    ext Q'
    change (∑ Q : U, f Q • c Q) Q'.1 = f Q'
    simp [Finset.sum_apply, hc_eval]
  let equiv : tripleSubspace F m P_i ≃ₗ[F] (U → F) :=
    LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  rw [equiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard_U]

/-- **Proposition 3** (``): for any finite field $F$ ($q = |F|$) and basepoint
$P_i \in F^m$, $\mathcal{R}_i \le {RM}_q((q - 1)m - 2, m)$ has dimension
$q^m - [m]_q - 1$. -/
theorem proposition_3 [DecidableEq F] {m : ℕ} (P_i : Fin m → F) :
    tripleSubspace F m P_i ≤ rmCodimTwo F m ∧
      Module.finrank F (tripleSubspace F m P_i) =
        Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1 :=
  ⟨tripleSubspace_le_rmCodimTwo F m P_i, finrank_tripleSubspace F P_i⟩

/-- For $q \ge 3$ and $m \ge 1$, there exists a triple `c ∈ tripleSubspace F m P_i` with
`c P_i = 1`. -/
theorem exists_isTriple_mem_tripleSubspace [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) (P_i : Fin m → F) :
    ∃ c ∈ tripleSubspace F m P_i, IsTriple F c ∧ c P_i = 1 := by
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_ne_one_of_three_le_card F hq
  let i₀ : Fin m := ⟨0, hm⟩
  let v : Fin m → F := Pi.single i₀ (1 : F)
  let P_j : Fin m → F := P_i + v
  let P_k : Fin m → F := P_i + a • (P_j - P_i)
  have hij : P_i ≠ P_j := by
    intro h
    have h0 := congrFun h i₀
    simp [P_j, v] at h0
  have hik : P_i ≠ P_k := by
    intro h
    have h0 := congrFun h i₀
    simp [P_k, P_j, v, ha0] at h0
  have hjk : P_j ≠ P_k := by
    intro h
    have h0 : P_i i₀ + 1 = P_i i₀ + a := by
      simpa [P_k, P_j, v] using congrFun h i₀
    exact ha1 (add_left_cancel h0).symm
  have htrip := isTriple_collinearTriple F hij hik hjk rfl
  exact ⟨collinearTriple F P_i P_j P_k a,
    mem_tripleSubspace_of_isTriple_of_eq_one F htrip.1 htrip.2.1, htrip.1, htrip.2.1⟩

/-- The minimum distance of `tripleSubspace F m P_i` is `3` for $q \ge 3$ and $m \ge 1$
(Section 3, p. 3). -/
@[simp]
theorem hammingMinDist_tripleSubspace [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) (P_i : Fin m → F) :
    (tripleSubspace F m P_i : Set ((Fin m → F) → F)).hammingMinDist = 3 := by
  obtain ⟨r, hr_mem, hr_trip, _⟩ := exists_isTriple_mem_tripleSubspace F hq hm P_i
  have hr0 : r ≠ 0 := by intro h; subst h; simp at hr_trip
  have hne_bot : (tripleSubspace F m P_i).toAddSubgroup ≠ ⊥ := by
    intro hbot
    exact hr0 ((AddSubgroup.eq_bot_iff_forall _).mp hbot r hr_mem)
  refine le_antisymm ?_ ?_
  · rw [← ((isTriple_iff F).mp hr_trip).2]
    exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hr_mem hr0
  · rw [show (tripleSubspace F m P_i : Set ((Fin m → F) → F)) =
        ((tripleSubspace F m P_i).toAddSubgroup : Set ((Fin m → F) → F)) from rfl]
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    exact three_le_hammingNorm_of_mem_rmCodimTwo F (tripleSubspace_le_rmCodimTwo F m P_i hx) hx0

/-- For $m = 1$, $\mathcal{R}_i = {RM}_q(q - 3, 1)$ (Section 3, display equation after
Proposition 3, p. 3). -/
theorem tripleSubspace_one_eq_rmCodimTwo [DecidableEq F] (P_i : Fin 1 → F) :
    tripleSubspace F 1 P_i = rmCodimTwo F 1 := by
  refine Submodule.eq_of_le_of_finrank_eq (tripleSubspace_le_rmCodimTwo F 1 P_i) ?_
  rw [finrank_tripleSubspace, finrank_rmCodimTwo, pow_one, QAnalogue.qInt_one_right]

/-- For $m = 1$, $\dim {RM}_q(q - 3, 1) = \dim \mathcal{R}_i = q - 2$
(Section 3, display equation after Proposition 3, p. 3). -/
theorem finrank_rmCodimTwo_eq_finrank_tripleSubspace_one [DecidableEq F]
    (P_i : Fin 1 → F) :
    Module.finrank F (rmCodimTwo F 1) = Fintype.card F - 2 ∧
      Module.finrank F (tripleSubspace F 1 P_i) = Fintype.card F - 2 := by
  refine ⟨?_, ?_⟩
  · rw [finrank_rmCodimTwo, pow_one]; omega
  · rw [finrank_tripleSubspace, pow_one, QAnalogue.qInt_one_right]; omega

omit [Field F] [Fintype F] in
/-- When $q \ge 2$ and $m \ge 2$, the strict inequality $m < [m]_q$ holds. -/
theorem lt_qInt_of_two_le {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    m < QAnalogue.qInt q m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    omega
  | succ k _ ih =>
    rw [QAnalogue.qInt_succ]
    have hpow : 2 ≤ q ^ k := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ q ^ k :=
          Nat.pow_le_pow_left hq k |> le_trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega

/-- When $q \ge 3$ and $m \ge 2$, $\mathcal{R}_i$ is a strict subspace of
${RM}_q((q - 1)m - 2, m)$. -/
theorem tripleSubspace_lt_rmCodimTwo [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) :
    tripleSubspace F m P_i < rmCodimTwo F m := by
  refine lt_of_le_of_ne (tripleSubspace_le_rmCodimTwo F m P_i) ?_
  intro hEq
  have hdim := congrArg (fun S : Submodule F ((Fin m → F) → F) ↦ Module.finrank F S) hEq
  rw [finrank_tripleSubspace, finrank_rmCodimTwo] at hdim
  have hlt : m < QAnalogue.qInt (Fintype.card F) m := lt_qInt_of_two_le (by omega) hm
  have hle : QAnalogue.qInt (Fintype.card F) m + 1 ≤ Fintype.card F ^ m := by
    have h1 := qInt_nat_mul_sub_one (by omega : 1 ≤ Fintype.card F) m
    have h2 : QAnalogue.qInt (Fintype.card F) m ≤
        QAnalogue.qInt (Fintype.card F) m * (Fintype.card F - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-- When $q \ge 3$ and $m \ge 2$, there exists a codeword
`z ∈ rmCodimTwo F m \ tripleSubspace F m P_i`. -/
theorem exists_mem_rmCodimTwo_notMem_tripleSubspace [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) (P_i : Fin m → F) :
    ∃ z ∈ rmCodimTwo F m, z ∉ tripleSubspace F m P_i := by
  by_contra hall
  push Not at hall
  exact (tripleSubspace_lt_rmCodimTwo F hq hm P_i).not_ge hall

/-- The $t$-th *subconstituent*
${RM}_q^{(t)}((q - 1)m - 2, m) = \{x \in F^{F^m} \mid d(x, {RM}_q((q - 1)m - 2, m)) = t\}$
of ${RM}_q((q - 1)m - 2, m)$ (Section 3, p. 3). -/
def rmSubconstituent [DecidableEq F] (m t : ℕ) : Set ((Fin m → F) → F) :=
  codeDistShell (rmCodimTwo F m : Set ((Fin m → F) → F)) t

@[simp]
theorem mem_rmSubconstituent_iff [DecidableEq F] {m t : ℕ} {x : (Fin m → F) → F} :
    x ∈ rmSubconstituent F m t ↔
      hammingDistInf x (rmCodimTwo F m : Set ((Fin m → F) → F)) = t :=
  Iff.rfl

/-- **Proposition 5** (``): let $q \ge 3$ and $m \ge 1$. Let
$\mathbf{x} \in {RM}_q^{(2)}((q - 1)m - 2, m)$ have $\mathrm{wt}(\mathbf{x}) = 2$ and
$\mathrm{supp}(\mathbf{x}) = \{P_j, P_k\}$. If $P_i \ne P_j$, $P_i \ne P_k$, and $P_i, P_j, P_k$
are collinear (`Collinear F {P_i, P_j, P_k}`), then there exists a triple
$\mathbf{c} \in \mathcal{R}_i$ such that $\mathrm{supp}(\mathbf{c}) = \{P_i, P_j, P_k\}$ and
$d(\mathbf{c}, \mathbf{x}) = 2$. -/
theorem proposition_5 [DecidableEq F] {m : ℕ} {x : (Fin m → F) → F}
    (hx : x ∈ rmSubconstituent F m 2) (hwt : hammingNorm x = 2)
    {P_i P_j P_k : Fin m → F} (hsupp : wordSupport x = {P_j, P_k})
    (hij : P_i ≠ P_j) (hik : P_i ≠ P_k)
    (hcoll : Collinear F ({P_i, P_j, P_k} : Set (Fin m → F))) :
    ∃ c ∈ tripleSubspace F m P_i,
      IsTriple F c ∧ wordSupport c = {P_i, P_j, P_k} ∧ hammingDist c x = 2 := by
  have hjk : P_j ≠ P_k := by
    intro h
    subst h
    rw [← card_wordSupport] at hwt
    simp [hsupp] at hwt
  have hPk_line : P_k ∈ line[F, P_i, P_j] :=
    (collinear_triple_iff_mem_affineSpan_pair F hij).mp hcoll
  obtain ⟨t, hPk⟩ := (mem_affineSpan_pair_iff F).mp hPk_line
  have htrip0 := isTriple_collinearTriple F hij hik hjk hPk
  let c₀ := collinearTriple F P_i P_j P_k t
  have hc₀_mem : c₀ ∈ tripleSubspace F m P_i :=
    mem_tripleSubspace_of_isTriple_of_eq_one F htrip0.1 htrip0.2.1
  have hPj_supp0 : P_j ∈ wordSupport c₀ := by rw [htrip0.2.2.2.2]; simp
  have hc₀_Pj : c₀ P_j ≠ 0 := mem_wordSupport.mp hPj_supp0
  have hPj_suppx : P_j ∈ wordSupport x := by rw [hsupp]; simp
  have hx_Pj : x P_j ≠ 0 := mem_wordSupport.mp hPj_suppx
  let lam : F := x P_j * (c₀ P_j)⁻¹
  have hlam : lam ≠ 0 := mul_ne_zero hx_Pj (inv_ne_zero hc₀_Pj)
  let c := lam • c₀
  have hc_mem : c ∈ tripleSubspace F m P_i := Submodule.smul_mem _ lam hc₀_mem
  have hc_trip : IsTriple F c := htrip0.1.smul F hlam
  have hc_supp : wordSupport c = {P_i, P_j, P_k} := by
    rw [wordSupport_smul F hlam, htrip0.2.2.2.2]
  refine ⟨c, hc_mem, hc_trip, hc_supp, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [hammingDist_eq_hammingNorm, ← card_wordSupport]
    have hsub : wordSupport (-c + x) ⊆ {P_i, P_k} := by
      intro P hP
      rw [mem_wordSupport] at hP
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases hnot with ⟨hPi, hPk'⟩
      apply hP
      by_cases hPj : P = P_j
      · subst hPj
        simp [c, lam, mul_assoc, inv_mul_cancel₀ hc₀_Pj]
      · have hnot_c : P ∉ wordSupport c := by rw [hc_supp]; simp [hPi, hPj, hPk']
        have hnot_x : P ∉ wordSupport x := by rw [hsupp]; simp [hPj, hPk']
        rw [mem_wordSupport, not_not] at hnot_c hnot_x
        simp [hnot_c, hnot_x]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [hammingDist_comm]
    have hc_rm : c ∈ rmCodimTwo F m := tripleSubspace_le_rmCodimTwo F m P_i hc_mem
    have hinf := hammingDistInf_le (y := x) hc_rm
    rwa [(mem_rmSubconstituent_iff F).mp hx] at hinf

end Papers.arxiv_2111_00774

end
