module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04844.ConcreteGraphs
public import Papers.arxiv_2112_04844.OneDimPowerIdeal
public import Papers.arxiv_2112_04844.StructuralGraphs
public import Papers.arxiv_2112_04844.GirthThreeVanishing
public import Papers.arxiv_2112_04844.Proposition32And38
public import Papers.arxiv_2112_04844.Theorem37Sufficiency

import Mathlib.Tactic.FinCases

/-!
# Theorem 3.7 Necessity and Critical-Exponent Characterization

Formalizes the necessity direction and combined characterization of Theorem 3.7 (`\label{3n-2}`)
of Chu–Lu (`arXiv:2112.04844`), proved under standard Lean axioms.

## Main declarations

* `exists_embedding_G1Prime_or_Fk_of_isZeroCriticalExponent_three_mul_sub_two`:
  if `Δ.cliqueNum ≤ 3`, `3 ≤ n`, and `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a
  `0`-th critical exponent of degree `3 * n - 2`, then `Δ` contains an induced copy of
  `\mathbb{G}'_1` or `\mathbb{F}_k` (`2 ≤ k ≤ n - 1`).
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_three_mul_sub_two_iff`: full
  characterization of graphs with `Δ.egirth = 3` whose maximum `0`-th
  critical-exponent degree in power `n ≥ 3` equals `3 * n - 2`.

## Source correspondence

`main.tex` (`arXiv:2112.04844`, lines 693–722):
* Theorem 3.7 (`\label{3n-2}`, necessity):
  `exists_embedding_G1Prime_or_Fk_of_isZeroCriticalExponent_three_mul_sub_two`.
* Theorem 3.7 (`\label{3n-2}`, full equivalence):
  `exists_isZeroCriticalExponent_three_mul_sub_two_iff`.
-/

public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

section Section3Critical

private lemma deg_add_crit {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma iff_true_crit {P Q : Prop} (hp : P) (hq : Q) : P ↔ Q := ⟨fun _ ↦ hq, fun _ ↦ hp⟩

private lemma iff_false_crit {P Q : Prop} (hp : ¬ P) (hq : ¬ Q) : P ↔ Q :=
  ⟨fun h ↦ (hp h).elim, fun h ↦ (hq h).elim⟩

private lemma intersecting_pairs_of_three {S : Type*} {x y z a₁ b₁ a₂ b₂ : S}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (ha1 : a₁ = x ∨ a₁ = y ∨ a₁ = z) (hb1 : b₁ = x ∨ b₁ = y ∨ b₁ = z)
    (ha2 : a₂ = x ∨ a₂ = y ∨ a₂ = z) (hb2 : b₂ = x ∨ b₂ = y ∨ b₂ = z) :
    (({a₁, b₁} : Set S) ∩ {a₂, b₂}).Nonempty := by
  by_contra hnot
  have h1' : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ :=
    ⟨fun h ↦ hnot ⟨a₁, by simp, by simp [h]⟩, fun h ↦ hnot ⟨a₁, by simp, by simp [h]⟩,
     fun h ↦ hnot ⟨b₁, by simp, by simp [h]⟩, fun h ↦ hnot ⟨b₁, by simp, by simp [h]⟩⟩
  rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;>
    rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;> simp_all

private lemma sum_finset_single {S : Type*} [DecidableEq S] (A : Finset S) (x : S) :
    ∑ y ∈ A, (Finsupp.single x 1 : S →₀ ℕ) y = if x ∈ A then 1 else 0 := by
  simp [Finsupp.single_apply, Finset.sum_ite_eq]

private lemma cliqueNum_induce_le_crit {V : Type*} [Finite V] {Δ : SimpleGraph V}
    (S : Finset V) : (Δ.induce (S : Set V)).cliqueNum ≤ Δ.cliqueNum := by
  classical
  obtain ⟨t, ht⟩ := (Δ.induce (S : Set V)).exists_isNClique_cliqueNum
  have hcl : Δ.IsClique ((t.image Subtype.val : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ht.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
  calc (Δ.induce (S : Set V)).cliqueNum = t.card := ht.2.symm
    _ = (t.image Subtype.val).card := (Finset.card_image_of_injective t Subtype.val_injective).symm
    _ ≤ Δ.cliqueNum := hcl.card_le_cliqueNum

private lemma clique_card_le_three_crit {V : Type*} [Finite V] {H : SimpleGraph V}
    (hcl : H.cliqueNum ≤ 3) {T : Finset V} (hT : H.IsClique (T : Set V)) : T.card ≤ 3 :=
  hT.card_le_cliqueNum.trans hcl

private lemma list_sum_eq_length_imp {V : Type*} (w : (V →₀ ℕ) → ℕ)
    (hw : ∀ a b, w (a + b) = w a + w b) :
    ∀ (l : List (V →₀ ℕ)), (∀ m ∈ l, 1 ≤ w m) → w l.sum = l.length → ∀ m ∈ l, w m = 1
  | [], _, _, _, hm => by simp at hm
  | x :: xs, hge, heq, m, hm => by
    rw [List.sum_cons, hw, List.length_cons] at heq
    have hx := hge x List.mem_cons_self
    have hxs := list_weighted_sum_ge w hw 1 xs fun y hy ↦ hge y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hm with rfl | hm'
    · omega
    · exact list_sum_eq_length_imp w hw xs (fun y hy ↦ hge y (List.mem_cons_of_mem _ hy))
        (by omega) m hm'

private lemma exists_embedding_G1Prime_of_four {V : Type*} {H : SimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h01 : H.Adj v₀ v₁) (h12 : H.Adj v₁ v₂) (h02 : H.Adj v₀ v₂)
    (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (hn03 : ¬ H.Adj v₀ v₃)
    (hn13 : ¬ H.Adj v₁ v₃) (hn23 : ¬ H.Adj v₂ v₃) : Nonempty (graphG1Prime ↪g H) := by
  let g : Fin 4 → V := fun i ↦ match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hinj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [g] at hij
    all_goals first
      | rfl
      | exact absurd hij h01.ne | exact absurd hij h01.ne.symm
      | exact absurd hij h02.ne | exact absurd hij h02.ne.symm
      | exact absurd hij h12.ne | exact absurd hij h12.ne.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
  refine ⟨⟨⟨g, hinj⟩, fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> dsimp [g]
  all_goals first
    | exact iff_false_crit (H.loopless.irrefl _) (graphG1Prime.loopless.irrefl _)
    | exact iff_true_crit h01 (by decide) | exact iff_true_crit h01.symm (by decide)
    | exact iff_true_crit h02 (by decide) | exact iff_true_crit h02.symm (by decide)
    | exact iff_true_crit h12 (by decide) | exact iff_true_crit h12.symm (by decide)
    | exact iff_false_crit hn03 (by decide) | exact iff_false_crit (fun h ↦ hn03 h.symm) (by decide)
    | exact iff_false_crit hn13 (by decide) | exact iff_false_crit (fun h ↦ hn13 h.symm) (by decide)
    | exact iff_false_crit hn23 (by decide) | exact iff_false_crit (fun h ↦ hn23 h.symm) (by decide)

private lemma not_cliqueFree_three_of_isZeroCriticalExponent {S K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {H : SimpleGraph S} {n : ℕ} (hn : 3 ≤ n) {b : S →₀ ℕ}
    (hb : IsZeroCriticalExponent ((H.oneDimComplex.stanleyReisnerIdeal K) ^ n) b)
    (hdeg : b.sum (fun _ c ↦ c) = 3 * n - 2) (hcf : H.CliqueFree 3) : False := by
  classical
  rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_cliqueFree K hcf] at hb
  obtain ⟨m, r, hgood⟩ := exists_isGoodDecomposition (Hᶜ.edgeIdeal_le_idealOfVars_self (R := K)) b
  obtain ⟨hm_lt, hrsqf, hrind⟩ :=
    isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent hb hgood
  obtain ⟨hb_eq, hm_min⟩ := hgood
  obtain ⟨es, hcard, _, rfl⟩ :=
    (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hm_min
  have hm_deg : (edgeMultisetExponent es).sum (fun _ c ↦ c) ≤ 2 * (n - 1) := by
    rw [edgeMultisetExponent_sum_deg, hcard]; omega
  have hr_cl : H.IsClique (r.support : Set S) := fun x hx y hy hxy ↦
    by_contra fun hnadj ↦ hrind hx hy hxy ⟨hxy, hnadj⟩
  have hr_card : r.support.card ≤ 2 := by
    by_contra hgt
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ r.support.card)
    exact hcf t ⟨hr_cl.subset (Finset.coe_subset.mpr hts), ht3⟩
  have hr_deg : r.sum (fun _ c ↦ c) ≤ 2 := by
    rw [Finsupp.sum]
    calc ∑ v ∈ r.support, r v ≤ ∑ _v ∈ r.support, 1 := Finset.sum_le_sum fun v _ ↦ hrsqf v
      _ = r.support.card := by simp
      _ ≤ 2 := hr_card
  have hb_deg := congrArg (fun f : S →₀ ℕ ↦ f.sum (fun _ c ↦ c)) hb_eq
  rw [deg_add_crit, hdeg] at hb_deg
  omega

private lemma not_isZeroCritical_of_two_disjoint_nonEdges {S K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {H : SimpleGraph S} {n : ℕ} (hn : 3 ≤ n) {b : S →₀ ℕ}
    (hb : IsZeroCriticalExponent ((H.oneDimComplex.stanleyReisnerIdeal K) ^ n) b)
    (hdeg : b.sum (fun _ c ↦ c) = 3 * n - 2) (hpos : ∀ x : S, 1 ≤ b x)
    (hle : ∀ x : S, b x ≤ n - 1) {u₁ v₁ u₂ v₂ : S} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (h12a : u₁ ≠ u₂) (h12b : u₁ ≠ v₂) (h12c : v₁ ≠ u₂) (h12d : v₁ ≠ v₂)
    (hn1 : ¬ H.Adj u₁ v₁) (hn2 : ¬ H.Adj u₂ v₂)
    (hT : ∀ x : S, b x = n - 1 → x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂) : False := by
  classical
  have hna := ((isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim H).pow n)).mp hb).1
  let e₁ : S →₀ ℕ := Finsupp.single u₁ 1 + Finsupp.single v₁ 1
  let e₂ : S →₀ ℕ := Finsupp.single u₂ 1 + Finsupp.single v₂ 1
  have he_apply : ∀ x : S,
      (e₁ + e₂) x = if x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂ then 1 else 0 := fun x ↦ by
    simp only [e₁, e₂, Finsupp.add_apply]
    by_cases hx1 : x = u₁
    · subst hx1
      simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h12a,
        Finsupp.single_eq_of_ne h12b]
    · by_cases hx2 : x = v₁
      · subst hx2
        simp [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h12c,
          Finsupp.single_eq_of_ne h12d]
      · by_cases hx3 : x = u₂
        · subst hx3
          simp [Finsupp.single_eq_of_ne h12a.symm, Finsupp.single_eq_of_ne h12c.symm,
            Finsupp.single_eq_of_ne h2]
        · by_cases hx4 : x = v₂
          · subst hx4
            simp [Finsupp.single_eq_of_ne h12b.symm, Finsupp.single_eq_of_ne h12d.symm,
              Finsupp.single_eq_of_ne h2.symm]
          · rw [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2,
              Finsupp.single_eq_of_ne hx3, Finsupp.single_eq_of_ne hx4]
            split_ifs with h
            · rcases h with rfl | rfl | rfl | rfl <;> contradiction
            · rfl
  have he_le : e₁ + e₂ ≤ b := fun x ↦ by
    rw [he_apply]; split_ifs
    · exact hpos x
    · exact Nat.zero_le _
  let c : S →₀ ℕ := b - (e₁ + e₂)
  have hb_eq : b = c + e₁ + e₂ := by
    rw [add_assoc]; exact (tsub_add_cancel_of_le he_le).symm
  have he1_deg : e₁.sum (fun _ k ↦ k) = 2 := by
    simp [e₁, deg_add_crit, Finsupp.sum_single_index]
  have he2_deg : e₂.sum (fun _ k ↦ k) = 2 := by
    simp [e₂, deg_add_crit, Finsupp.sum_single_index]
  have hc_deg : 3 * (n - 2) ≤ c.sum (fun _ k ↦ k) := by
    have h := congrArg (fun f : S →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hb_eq
    rw [deg_add_crit, deg_add_crit, he1_deg, he2_deg, hdeg] at h; omega
  have hc_max : ∀ x : S, c x ≤ n - 2 := fun x ↦ by
    have hbx := hle x
    simp only [c, Finsupp.tsub_apply, he_apply]
    split_ifs with hx
    · omega
    · have hne : b x ≠ n - 1 := fun h ↦ hx (hT x h)
      omega
  have hc_mem := monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge (R := K) H c (n - 2)
    hc_deg hc_max
  have he1_mem := monomial_single_add_single_mem_oneDim (R := K) h1 hn1
  have he2_mem := monomial_single_add_single_mem_oneDim (R := K) h2 hn2
  have hmem : monomial b (1 : K) ∈ (H.oneDimComplex.stanleyReisnerIdeal K) ^ n := by
    rw [show n = (n - 2) + 1 + 1 by omega, pow_succ, pow_succ, hb_eq,
      show monomial (c + e₁ + e₂) (1 : K) = monomial c 1 * monomial e₁ 1 * monomial e₂ 1 by
        rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hc_mem he1_mem) he2_mem
  exact hna hmem

private lemma case_delta_one {S K : Type*} [Fintype S] [CommRing K] [IsReduced K]
    [Nontrivial K] {H : SimpleGraph S} (hcard : 5 ≤ Fintype.card S) (hcl : H.cliqueNum ≤ 3)
    {n : ℕ} (hn : 3 ≤ n) {b : S →₀ ℕ}
    (hb : IsZeroCriticalExponent ((H.oneDimComplex.stanleyReisnerIdeal K) ^ n) b)
    (hdeg : b.sum (fun _ c ↦ c) = 3 * n - 2) (hpos : ∀ x : S, 1 ≤ b x)
    (hle : ∀ x : S, b x ≤ n - 1) (v₁ : S) (hv₁ : b v₁ = n - 1)
    (hrest : ∀ x : S, x ≠ v₁ → b x ≠ n - 1) : False := by
  classical
  let X : Finset S := Finset.univ.erase v₁
  have hXcard : 4 ≤ X.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ]; omega
  have hXsum : ∑ x ∈ X, b x = 2 * n - 1 := by
    have htot : b v₁ + ∑ x ∈ X, b x = 3 * n - 2 := by
      rw [Finset.add_sum_erase Finset.univ (fun x ↦ b x) (Finset.mem_univ v₁),
        ← hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    omega
  have hT : ∀ x : S, b x = n - 1 → x = v₁ := fun x hx ↦
    by_contra fun hne ↦ hrest x hne hx
  by_cases hAdj : ∀ x ∈ X, H.Adj v₁ x
  · obtain ⟨k, hk⟩ := ((isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim H).pow n)).mp hb).2 v₁
    obtain ⟨l, hlen, hmin, hle_l⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim H)).mp hk
    let wX : (S →₀ ℕ) → ℕ := fun g ↦ ∑ x ∈ X, g x
    have hwX_add : ∀ g₁ g₂, wX (g₁ + g₂) = wX g₁ + wX g₂ := fun g₁ g₂ ↦ by
      simp only [wX, Finsupp.add_apply, Finset.sum_add_distrib]
    have hge2 : ∀ m ∈ l, 2 ≤ wX m := fun m hm ↦ by
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, z, huv, hvz, huz, rfl⟩
      · have hu_ne : u ≠ v₁ := fun h ↦ by
          subst h; exact hnadj (hAdj v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩))
        have hv_ne : v ≠ v₁ := fun h ↦ by
          subst h; exact hnadj (hAdj u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)).symm
        have huX : u ∈ X := Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩
        have hvX : v ∈ X := Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩
        simp only [wX, Finsupp.add_apply, Finset.sum_add_distrib, sum_finset_single, huX, hvX,
          ite_true]
        omega
      · have hmemX : ∀ x : S, x ≠ v₁ → x ∈ X := fun x hx ↦
          Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
        simp only [wX, Finsupp.add_apply, Finset.sum_add_distrib, sum_finset_single]
        have huv' := huv.ne; have hvz' := hvz.ne; have huz' := huz.ne
        by_cases hu : u = v₁
        · subst hu
          simp [hmemX v huv'.symm, hmemX z huz'.symm]
        · by_cases hv : v = v₁
          · subst hv
            simp [hmemX u huv', hmemX z hvz'.symm]
          · simp [hmemX u hu, hmemX v hv]
    have hbound := list_weighted_sum_ge wX hwX_add 2 l hge2
    have hle_X : wX l.sum ≤ wX (b + Finsupp.single v₁ k) :=
      Finset.sum_le_sum fun x _ ↦ hle_l x
    have hv1_not : v₁ ∉ X := Finset.notMem_erase v₁ Finset.univ
    have hwX_rhs : wX (b + Finsupp.single v₁ k) = 2 * n - 1 := by
      have hconst : ∀ x ∈ X, (b + Finsupp.single v₁ k) x = b x := fun x hx ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
      rw [show wX (b + Finsupp.single v₁ k) = ∑ x ∈ X, b x from Finset.sum_congr rfl hconst]
      exact hXsum
    rw [hlen] at hbound; omega
  · let M : Finset S := X.filter (fun x ↦ ¬ H.Adj v₁ x)
    have hMne : M.Nonempty := by
      push Not at hAdj; obtain ⟨x, hx, hnx⟩ := hAdj
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hnx⟩⟩
    by_cases hex : ∃ w ∈ M, ∃ y ∈ X.erase w, ∃ z ∈ X.erase w, y ≠ z ∧ ¬ H.Adj y z
    · obtain ⟨w, hwM, y, hy, z, hz, hyz, hnyz⟩ := hex
      have hwX := (Finset.mem_filter.mp hwM).1
      have hnw := (Finset.mem_filter.mp hwM).2
      have hwy : w ≠ y := (Finset.ne_of_mem_erase hy).symm
      have hwz : w ≠ z := (Finset.ne_of_mem_erase hz).symm
      have hyX := Finset.mem_of_mem_erase hy
      have hzX := Finset.mem_of_mem_erase hz
      exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
        (Finset.ne_of_mem_erase hwX).symm hyz (Finset.ne_of_mem_erase hyX).symm
        (Finset.ne_of_mem_erase hzX).symm hwy hwz hnw hnyz fun x hx ↦ Or.inl (hT x hx)
    · push Not at hex
      have hM_cl : ∀ w ∈ M, H.IsClique ((X.erase w : Finset S) : Set S) := fun w hw ↦
        fun y hy z hz hyz ↦ hex w hw y hy z hz hyz
      have hM2 : 2 ≤ M.card := by
        by_contra hlt
        have hM1 : M.card = 1 := by
          have := Finset.card_pos.mpr hMne; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hM1
        have hwM : w ∈ M := by rw [hw_eq]; simp
        have hwX := (Finset.mem_filter.mp hwM).1
        have hcl_ins : H.IsClique ((insert v₁ (X.erase w) : Finset S) : Set S) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
            Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | ⟨hxX, hxw⟩ <;> rcases hy with rfl | ⟨hyX, hyw⟩
          · exact (hxy rfl).elim
          · by_contra hnadj
            have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hyX, hnadj⟩
            rw [hw_eq, Finset.mem_singleton] at hyM
            exact hyw hyM
          · by_contra hnadj
            have hxM : x ∈ M := Finset.mem_filter.mpr ⟨hxX, fun h ↦ hnadj h.symm⟩
            rw [hw_eq, Finset.mem_singleton] at hxM
            exact hxw hxM
          · exact hM_cl w hwM (Finset.mem_erase.mpr ⟨hxw, hxX⟩)
              (Finset.mem_erase.mpr ⟨hyw, hyX⟩) hxy
        have hcard_ins : 4 ≤ (insert v₁ (X.erase w)).card := by
          rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase v₁ Finset.univ
            (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hwX]
          omega
        have := clique_card_le_three_crit hcl hcl_ins; omega
      obtain ⟨w₁, hw₁M, w₂, hw₂M, hw12⟩ := Finset.one_lt_card.mp hM2
      have hw₁X := (Finset.mem_filter.mp hw₁M).1
      have hnw₁ := (Finset.mem_filter.mp hw₁M).2
      have hw₂X := (Finset.mem_filter.mp hw₂M).1
      have hnw₂ := (Finset.mem_filter.mp hw₂M).2
      have hX_le4 : X.card ≤ 4 := by
        have h3 := clique_card_le_three_crit hcl (hM_cl w₁ hw₁M)
        rw [Finset.card_erase_of_mem hw₁X] at h3; omega
      have hX_eq4 : X.card = 4 := by omega
      let U : Finset S := (X.erase w₁).erase w₂
      have hw₂_er : w₂ ∈ X.erase w₁ := Finset.mem_erase.mpr ⟨hw12.symm, hw₂X⟩
      have hU2 : U.card = 2 := by
        rw [Finset.card_erase_of_mem hw₂_er, Finset.card_erase_of_mem hw₁X, hX_eq4]
      obtain ⟨u₁, u₂, hu12, hU_eq⟩ := Finset.card_eq_two.mp hU2
      have hu₁U : u₁ ∈ U := by rw [hU_eq]; simp
      have hu₂U : u₂ ∈ U := by rw [hU_eq]; simp
      have hu₁_er1 : u₁ ∈ X.erase w₁ := Finset.mem_of_mem_erase hu₁U
      have hu₂_er1 : u₂ ∈ X.erase w₁ := Finset.mem_of_mem_erase hu₂U
      have hu₁_X : u₁ ∈ X := Finset.mem_of_mem_erase hu₁_er1
      have hu₂_X : u₂ ∈ X := Finset.mem_of_mem_erase hu₂_er1
      have hu₁_w₂ : u₁ ≠ w₂ := Finset.ne_of_mem_erase hu₁U
      have hu₂_w₂ : u₂ ≠ w₂ := Finset.ne_of_mem_erase hu₂U
      have hu₁_w₁ : u₁ ≠ w₁ := Finset.ne_of_mem_erase hu₁_er1
      have hu₂_w₁ : u₂ ≠ w₁ := Finset.ne_of_mem_erase hu₂_er1
      have hcl1 := hM_cl w₁ hw₁M
      have hcl2 := hM_cl w₂ hw₂M
      have hadj_u1u2 : H.Adj u₁ u₂ := hcl1 hu₁_er1 hu₂_er1 hu12
      have hadj_u1w2 : H.Adj u₁ w₂ := hcl1 hu₁_er1 hw₂_er hu₁_w₂
      have hadj_u2w2 : H.Adj u₂ w₂ := hcl1 hu₂_er1 hw₂_er hu₂_w₂
      have hw₁_er2 : w₁ ∈ X.erase w₂ := Finset.mem_erase.mpr ⟨hw12, hw₁X⟩
      have hu₁_er2 : u₁ ∈ X.erase w₂ := Finset.mem_erase.mpr ⟨hu₁_w₂, hu₁_X⟩
      have hu₂_er2 : u₂ ∈ X.erase w₂ := Finset.mem_erase.mpr ⟨hu₂_w₂, hu₂_X⟩
      have hadj_u1w1 : H.Adj u₁ w₁ := hcl2 hu₁_er2 hw₁_er2 hu₁_w₁
      have hadj_u2w1 : H.Adj u₂ w₁ := hcl2 hu₂_er2 hw₁_er2 hu₂_w₁
      have hnw12 : ¬ H.Adj w₁ w₂ := fun hadj12 ↦ by
        have hX_cl : H.IsClique (X : Set S) := fun a ha b hb hab ↦ by
          by_cases haw1 : a = w₁
          · subst haw1
            by_cases hbw2 : b = w₂
            · exact hbw2 ▸ hadj12
            · exact hcl2 hw₁_er2 (Finset.mem_erase.mpr ⟨hbw2, hb⟩) hab
          · by_cases hbw1 : b = w₁
            · subst hbw1
              by_cases haw2 : a = w₂
              · exact haw2 ▸ hadj12.symm
              · exact hcl2 (Finset.mem_erase.mpr ⟨haw2, ha⟩) hw₁_er2 hab
            · exact hcl1 (Finset.mem_erase.mpr ⟨haw1, ha⟩) (Finset.mem_erase.mpr ⟨hbw1, hb⟩) hab
        have := clique_card_le_three_crit hcl hX_cl; omega
      have hadj_v1u1 : H.Adj v₁ u₁ := by_contra fun hn1 ↦
        not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
          (Finset.ne_of_mem_erase hu₁_X).symm hw12 (Finset.ne_of_mem_erase hw₁X).symm
          (Finset.ne_of_mem_erase hw₂X).symm hu₁_w₁ hu₁_w₂ hn1 hnw12 fun x hx ↦ Or.inl (hT x hx)
      have hadj_v1u2 : H.Adj v₁ u₂ := by_contra fun hn2 ↦
        not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
          (Finset.ne_of_mem_erase hu₂_X).symm hw12 (Finset.ne_of_mem_erase hw₁X).symm
          (Finset.ne_of_mem_erase hw₂X).symm hu₂_w₁ hu₂_w₂ hn2 hnw12 fun x hx ↦ Or.inl (hT x hx)
      have hS_parts : ∀ z : S, z = v₁ ∨ z = w₁ ∨ z = w₂ ∨ z = u₁ ∨ z = u₂ := fun z ↦ by
        by_cases hz1 : z = v₁
        · exact Or.inl hz1
        · have hzX : z ∈ X := Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ _⟩
          by_cases hzw1 : z = w₁
          · exact Or.inr (Or.inl hzw1)
          · by_cases hzw2 : z = w₂
            · exact Or.inr (Or.inr (Or.inl hzw2))
            · have hzU : z ∈ U := Finset.mem_erase.mpr ⟨hzw2, Finset.mem_erase.mpr ⟨hzw1, hzX⟩⟩
              rw [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hzU
              rcases hzU with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hu1_all : ∀ z : S, z ≠ u₁ → H.Adj u₁ z := fun z hzu ↦ by
        rcases hS_parts z with rfl | rfl | rfl | rfl | rfl
        · exact hadj_v1u1.symm
        · exact hadj_u1w1
        · exact hadj_u1w2
        · exact (hzu rfl).elim
        · exact hadj_u1u2
      have hu2_all : ∀ z : S, z ≠ u₂ → H.Adj u₂ z := fun z hzu ↦ by
        rcases hS_parts z with rfl | rfl | rfl | rfl | rfl
        · exact hadj_v1u2.symm
        · exact hadj_u2w1
        · exact hadj_u2w2
        · exact hadj_u1u2.symm
        · exact (hzu rfl).elim
      have hnon_sub : ∀ p q : S, p ≠ q → ¬ H.Adj p q → p = v₁ ∨ p = w₁ ∨ p = w₂ :=
        fun p q hpq hnpq ↦ by
          rcases hS_parts p with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hnpq (hu1_all q hpq.symm)).elim
          · exact (hnpq (hu2_all q hpq.symm)).elim
      have hint : ∀ a₁ b₁ a₂ b₂ : S, a₁ ≠ b₁ → ¬ H.Adj a₁ b₁ → a₂ ≠ b₂ → ¬ H.Adj a₂ b₂ →
          (({a₁, b₁} : Set S) ∩ {a₂, b₂}).Nonempty := fun a₁ b₁ a₂ b₂ h1 hn1 h2 hn2 ↦
        intersecting_pairs_of_three h1 h2 (hnon_sub a₁ b₁ h1 hn1)
          (hnon_sub b₁ a₁ h1.symm (fun h ↦ hn1 h.symm)) (hnon_sub a₂ b₂ h2 hn2)
          (hnon_sub b₂ a₂ h2.symm (fun h ↦ hn2 h.symm))
      obtain ⟨e⟩ := pairwise_intersecting_nonEdges_iso_E3 hcard hcl hint
      exact not_isZeroCriticalExponent_of_iso_graphEk e n b hb

private lemma exists_not_adj_in_Y_of_adj {S K : Type*} [CommRing K] [IsReduced K] [Nontrivial K]
    {H : SimpleGraph S} {n : ℕ} (hn : 3 ≤ n) {b : S →₀ ℕ}
    (hb : IsZeroCriticalExponent ((H.oneDimComplex.stanleyReisnerIdeal K) ^ n) b)
    {p q : S} (hpq : p ≠ q) (hadj : H.Adj p q) (hq : b q = n - 1) (Y : Finset S)
    (hY : ∀ x : S, x ∈ Y ↔ x ≠ p ∧ x ≠ q) (hYsum : ∑ y ∈ Y, b y = n) :
    ∃ y ∈ Y, ¬ H.Adj p y := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := ((isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim H).pow n)).mp hb).2 p
  obtain ⟨l, hlen, hmin, hle⟩ :=
    (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim H)).mp hk
  let wY : (S →₀ ℕ) → ℕ := fun g ↦ ∑ y ∈ Y, g y
  have hwY_add : ∀ g₁ g₂, wY (g₁ + g₂) = wY g₁ + wY g₂ := fun g₁ g₂ ↦ by
    simp only [wY, Finsupp.add_apply, Finset.sum_add_distrib]
  have hge1 : ∀ m ∈ l, 1 ≤ wY m := fun m hm ↦ by
    rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
        ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, z, huv, hvz, huz, rfl⟩
    · simp only [wY, Finsupp.add_apply, Finset.sum_add_distrib, sum_finset_single]
      by_cases hu : u ∈ Y
      · simp only [hu, ite_true]; omega
      · by_cases hv : v ∈ Y
        · simp only [hv, ite_true]; omega
        · exfalso
          have hu' : u = p ∨ u = q := by have := (hY u).not.mp hu; tauto
          have hv' : v = p ∨ v = q := by have := (hY v).not.mp hv; tauto
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact huv rfl
          · exact hnadj hadj
          · exact hnadj hadj.symm
          · exact huv rfl
    · simp only [wY, Finsupp.add_apply, Finset.sum_add_distrib, sum_finset_single]
      have huv' := huv.ne; have hvz' := hvz.ne; have huz' := huz.ne
      by_cases hu : u ∈ Y
      · simp only [hu, ite_true]; omega
      · by_cases hv : v ∈ Y
        · simp only [hv, ite_true]; omega
        · have hu' : u = p ∨ u = q := by have := (hY u).not.mp hu; tauto
          have hv' : v = p ∨ v = q := by have := (hY v).not.mp hv; tauto
          have hz : z ∈ Y := (hY z).mpr ⟨fun h ↦ by
              rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all,
            fun h ↦ by
              rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all⟩
          simp only [hz, ite_true]; omega
  have hsum_ge := list_weighted_sum_ge wY hwY_add 1 l hge1
  have hwY_le : wY l.sum ≤ n := by
    have h1 : wY l.sum ≤ wY (b + Finsupp.single p k) :=
      Finset.sum_le_sum fun y _ ↦ hle y
    have hconst : ∀ y ∈ Y, (b + Finsupp.single p k) y = b y := fun y hy ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne ((hY y).mp hy).1, add_zero]
    rw [show wY (b + Finsupp.single p k) = ∑ y ∈ Y, b y from Finset.sum_congr rfl hconst,
      hYsum] at h1
    exact h1
  have hwY_eq : wY l.sum = l.length := by omega
  have heq1 := list_sum_eq_length_imp wY hwY_add l hge1 hwY_eq
  have hq_ge1 : ∀ m ∈ l, 1 ≤ m q := fun m hm ↦ by
    have hm1 := heq1 m hm
    rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
        ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, z, huv, hvz, huz, rfl⟩
    · simp only [Finsupp.add_apply]
      by_cases huq : u = q
      · subst huq; simp only [Finsupp.single_eq_same]; omega
      · by_cases hvq : v = q
        · subst hvq; simp only [Finsupp.single_eq_same]; omega
        · exfalso
          by_cases hup : u = p
          · subst hup
            exact hnadj (hnot v ((hY v).mpr ⟨huv.symm, hvq⟩))
          · by_cases hvp : v = p
            · subst hvp
              exact hnadj (hnot u ((hY u).mpr ⟨huv, huq⟩)).symm
            · have huY : u ∈ Y := (hY u).mpr ⟨hup, huq⟩
              have hvY : v ∈ Y := (hY v).mpr ⟨hvp, hvq⟩
              have hw2 : wY (Finsupp.single u 1 + Finsupp.single v 1) = 2 := by
                simp [wY, Finset.sum_add_distrib, sum_finset_single, huY, hvY]
              omega
    · simp only [Finsupp.add_apply]
      by_cases huq : u = q
      · subst huq; simp only [Finsupp.single_eq_same]; omega
      · by_cases hvq : v = q
        · subst hvq; simp only [Finsupp.single_eq_same]; omega
        · by_cases hzq : z = q
          · subst hzq; simp only [Finsupp.single_eq_same]; omega
          · exfalso
            have huv' := huv.ne; have hvz' := hvz.ne; have huz' := huz.ne
            have hw2 : 2 ≤ wY (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single z 1) := by
              simp only [wY, Finsupp.add_apply, Finset.sum_add_distrib, sum_finset_single]
              by_cases hup : u = p
              · subst hup
                simp [(hY v).mpr ⟨huv'.symm, hvq⟩, (hY z).mpr ⟨huz'.symm, hzq⟩]
              · by_cases hvp : v = p
                · subst hvp
                  simp [(hY u).mpr ⟨huv', huq⟩, (hY z).mpr ⟨hvz'.symm, hzq⟩]
                · simp [(hY u).mpr ⟨hup, huq⟩, (hY v).mpr ⟨hvp, hvq⟩]
            omega
  have hq_sum := list_weighted_sum_ge (fun g : S →₀ ℕ ↦ g q)
    (fun a b ↦ Finsupp.add_apply a b q) 1 l hq_ge1
  have hq_le : l.sum q ≤ n - 1 := by
    have h := hle q
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpq.symm, add_zero, hq] at h
    exact h
  omega

private lemma case_delta_two {S K : Type*} [Fintype S] [CommRing K] [IsReduced K]
    [Nontrivial K] {H : SimpleGraph S} (hcard : 5 ≤ Fintype.card S) (hcl : H.cliqueNum ≤ 3)
    {n : ℕ} (hn : 3 ≤ n) {b : S →₀ ℕ}
    (hb : IsZeroCriticalExponent ((H.oneDimComplex.stanleyReisnerIdeal K) ^ n) b)
    (hdeg : b.sum (fun _ c ↦ c) = 3 * n - 2) (hpos : ∀ x : S, 1 ≤ b x)
    (hle : ∀ x : S, b x ≤ n - 1) {v₁ v₂ : S} (hv12 : v₁ ≠ v₂)
    (hv₁ : b v₁ = n - 1) (hv₂ : b v₂ = n - 1)
    (hrest : ∀ x : S, x ≠ v₁ → x ≠ v₂ → b x ≠ n - 1)
    (hnoG1p : ¬ Nonempty (graphG1Prime ↪g H))
    (hnoFk : ∀ k : ℕ, 2 ≤ k → k ≤ n - 1 → ¬ Nonempty (graphFk k ↪g H)) : False := by
  classical
  let Y : Finset S := (Finset.univ.erase v₁).erase v₂
  have hY : ∀ x : S, x ∈ Y ↔ x ≠ v₁ ∧ x ≠ v₂ := fun x ↦ by
    simp only [Y, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hv₂_in : v₂ ∈ Finset.univ.erase v₁ := Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_univ _⟩
  have hYcard : 3 ≤ Y.card := by
    rw [Finset.card_erase_of_mem hv₂_in, Finset.card_erase_of_mem (Finset.mem_univ v₁),
      Finset.card_univ]
    omega
  have hYsum : ∑ y ∈ Y, b y = n := by
    have h1 : b v₁ + ∑ x ∈ Finset.univ.erase v₁, b x = 3 * n - 2 := by
      rw [Finset.add_sum_erase Finset.univ (fun x ↦ b x) (Finset.mem_univ v₁),
        ← hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have h2 : b v₂ + ∑ y ∈ Y, b y = ∑ x ∈ Finset.univ.erase v₁, b x :=
      Finset.add_sum_erase (Finset.univ.erase v₁) (fun x ↦ b x) hv₂_in
    omega
  have hT : ∀ x : S, b x = n - 1 → x = v₁ ∨ x = v₂ := fun x hx ↦ by
    by_contra hnot; push Not at hnot; exact hrest x hnot.1 hnot.2 hx
  by_cases hadj12 : H.Adj v₁ v₂
  · obtain ⟨y₁, hy₁Y, hny₁⟩ := exists_not_adj_in_Y_of_adj hn hb hv12 hadj12 hv₂ Y hY hYsum
    obtain ⟨y₂, hy₂Y, hny₂⟩ := exists_not_adj_in_Y_of_adj hn hb hv12.symm hadj12.symm hv₁ Y
      (fun x ↦ by rw [hY]; tauto) hYsum
    by_cases hy12 : y₁ = y₂
    · subst hy12
      let y₀ := y₁
      have hy₀_ne1 : y₀ ≠ v₁ := ((hY y₀).mp hy₁Y).1
      have hy₀_ne2 : y₀ ≠ v₂ := ((hY y₀).mp hy₁Y).2
      have hadj_U : ∀ u ∈ Y.erase y₀, H.Adj v₁ u ∧ H.Adj v₂ u := fun u hu ↦ by
        have huy0 := Finset.ne_of_mem_erase hu
        have huY := Finset.mem_of_mem_erase hu
        have hu_ne1 := ((hY u).mp huY).1
        have hu_ne2 := ((hY u).mp huY).2
        refine ⟨by_contra fun hnu ↦ ?_, by_contra fun hnu ↦ ?_⟩
        · exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
            hu_ne1.symm hy₀_ne2.symm hv12 hy₀_ne1.symm hu_ne2 huy0 hnu hny₂
            fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
        · exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
            hy₀_ne1.symm hu_ne2.symm hv12 hu_ne1.symm hy₀_ne2 huy0.symm hny₁ hnu
            fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      let U : Finset S := Y.erase y₀
      let k : ℕ := U.card
      have hk2 : 2 ≤ k := by
        dsimp [k, U]; rw [Finset.card_erase_of_mem hy₁Y]; omega
      have hk_le : k ≤ n - 1 := by
        have hY_le : Y.card ≤ n := by
          calc Y.card = ∑ _y ∈ Y, 1 := by simp
            _ ≤ ∑ y ∈ Y, b y := Finset.sum_le_sum fun y _ ↦ hpos y
            _ = n := hYsum
        dsimp [k, U]; rw [Finset.card_erase_of_mem hy₁Y]; omega
      have hU_indep : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → ¬ H.Adj u u' := fun u hu u' hu' huu' hadju ↦ by
        let Q : Finset S := {v₁, v₂, u, u'}
        have huY := Finset.mem_of_mem_erase hu
        have hu'Y := Finset.mem_of_mem_erase hu'
        have hu_ne1 := ((hY u).mp huY).1; have hu_ne2 := ((hY u).mp huY).2
        have hu'_ne1 := ((hY u').mp hu'Y).1; have hu'_ne2 := ((hY u').mp hu'Y).2
        have hQcard : Q.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hv12, hu_ne1.symm, hu'_ne1.symm]),
            Finset.card_insert_of_notMem (by simp [hu_ne2.symm, hu'_ne2.symm]),
            Finset.card_pair huu']
        have hQcl : H.IsClique (Q : Set S) := fun a ha c hc hac ↦ by
          simp only [Q, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hc
          rcases ha with ha | ha | ha | ha <;> rcases hc with hc | hc | hc | hc
          all_goals rw [ha, hc] at hac ⊢
          all_goals first
            | exact (hac rfl).elim
            | exact hadj12 | exact hadj12.symm
            | exact (hadj_U u hu).1 | exact (hadj_U u hu).1.symm
            | exact (hadj_U u' hu').1 | exact (hadj_U u' hu').1.symm
            | exact (hadj_U u hu).2 | exact (hadj_U u hu).2.symm
            | exact (hadj_U u' hu').2 | exact (hadj_U u' hu').2.symm
            | exact hadju | exact hadju.symm
        have := clique_card_le_three_crit hcl hQcl; omega
      have hU_adj_y0 : ∀ u ∈ U, H.Adj y₀ u := fun u hu ↦ by_contra fun hnyu ↦ by
        have huy0 := Finset.ne_of_mem_erase hu
        exact hnoG1p (exists_embedding_G1Prime_of_four hadj12 (hadj_U u hu).2 (hadj_U u hu).1
          hy₀_ne1.symm hy₀_ne2.symm huy0 hny₁ hny₂ (fun h ↦ hnyu h.symm))
      let eU : Fin k ≃ U := U.equivFin.symm
      let g : Fin (k + 3) → S := fun i ↦
        if h : i.val < k then (eU ⟨i.val, h⟩).1
        else if i.val = k then v₁
        else if i.val = k + 1 then v₂
        else y₀
      have hgU : ∀ {i : Fin (k + 3)} (hi : i.val < k), g i ∈ U := fun {i} hi ↦ by
        simp only [g, hi, ↓reduceDIte]; exact (eU ⟨i.val, hi⟩).2
      have hgv : ∀ {x : Fin (k + 3)}, ¬ x.val < k →
          (x.val = k ∧ g x = v₁) ∨ (x.val = k + 1 ∧ g x = v₂) ∨
            (x.val = k + 2 ∧ g x = y₀) := fun {x} hx ↦ by
        have hxLt := x.isLt
        by_cases h1 : x.val = k
        · exact Or.inl ⟨h1, by simp [g, h1]⟩
        · by_cases h2 : x.val = k + 1
          · exact Or.inr (Or.inl ⟨h2, by simp [g, h2]⟩)
          · exact Or.inr (Or.inr ⟨by omega, by simp [g, hx, h1, h2]⟩)
      have hU_nots : ∀ {x : S}, x ∈ U → x ≠ v₁ ∧ x ≠ v₂ ∧ x ≠ y₀ := fun hx ↦
        ⟨((hY _).mp (Finset.mem_of_mem_erase hx)).1,
         ((hY _).mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩
      have hinj : Function.Injective g := fun i j hij ↦ by
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [g, hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (eU.injective (Subtype.ext hij)))
        · have hn' := hU_nots (hgU hi)
          rcases hgv hj with ⟨_, hgj⟩ | ⟨_, hgj⟩ | ⟨_, hgj⟩ <;> rw [hgj] at hij
          · exact (hn'.1 hij).elim
          · exact (hn'.2.1 hij).elim
          · exact (hn'.2.2 hij).elim
        · have hn' := hU_nots (hgU hj)
          rcases hgv hi with ⟨_, hgi⟩ | ⟨_, hgi⟩ | ⟨_, hgi⟩ <;> rw [hgi] at hij
          · exact (hn'.1 hij.symm).elim
          · exact (hn'.2.1 hij.symm).elim
          · exact (hn'.2.2 hij.symm).elim
        · rcases hgv hi with ⟨hi1, hgi⟩ | ⟨hi1, hgi⟩ | ⟨hi1, hgi⟩ <;>
            rcases hgv hj with ⟨hj1, hgj⟩ | ⟨hj1, hgj⟩ | ⟨hj1, hgj⟩ <;> rw [hgi, hgj] at hij
          all_goals first
            | exact Fin.ext (by omega)
            | exact (hv12 hij).elim | exact (hv12 hij.symm).elim
            | exact (hy₀_ne1 hij.symm).elim | exact (hy₀_ne1 hij).elim
            | exact (hy₀_ne2 hij.symm).elim | exact (hy₀_ne2 hij).elim
      have hmap : ∀ {i j : Fin (k + 3)}, H.Adj (g i) (g j) ↔ (graphFk k).Adj i j := by
        intro i j
        rw [graphFk_adj]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · have hgi := hgU hi; have hgj := hgU hj
          refine iff_false_crit (fun hadj ↦ ?_) (by omega)
          by_cases heq : g i = g j
          · exact H.loopless.irrefl _ (heq ▸ hadj)
          · exact hU_indep _ hgi _ hgj heq hadj
        · have hgi := hgU hi
          refine iff_true_crit ?_ (Or.inl ⟨hi, by omega⟩)
          rcases hgv hj with ⟨_, hgj⟩ | ⟨_, hgj⟩ | ⟨_, hgj⟩ <;> rw [hgj]
          · exact (hadj_U _ hgi).1.symm
          · exact (hadj_U _ hgi).2.symm
          · exact (hU_adj_y0 _ hgi).symm
        · have hgj := hgU hj
          refine iff_true_crit ?_ (Or.inr (Or.inl ⟨hj, by omega⟩))
          rcases hgv hi with ⟨_, hgi⟩ | ⟨_, hgi⟩ | ⟨_, hgi⟩ <;> rw [hgi]
          · exact (hadj_U _ hgj).1
          · exact (hadj_U _ hgj).2
          · exact hU_adj_y0 _ hgj
        · rcases hgv hi with ⟨hi1, hgi⟩ | ⟨hi1, hgi⟩ | ⟨hi1, hgi⟩ <;>
            rcases hgv hj with ⟨hj1, hgj⟩ | ⟨hj1, hgj⟩ | ⟨hj1, hgj⟩ <;> rw [hgi, hgj]
          all_goals first
            | exact iff_false_crit (H.loopless.irrefl _) (by omega)
            | exact iff_true_crit hadj12 (by omega)
            | exact iff_true_crit hadj12.symm (by omega)
            | exact iff_false_crit hny₁ (by omega)
            | exact iff_false_crit (fun h ↦ hny₁ h.symm) (by omega)
            | exact iff_false_crit hny₂ (by omega)
            | exact iff_false_crit (fun h ↦ hny₂ h.symm) (by omega)
      exact hnoFk k hk2 hk_le ⟨⟨⟨g, hinj⟩, hmap⟩⟩
    · have hy₁_ne1 := ((hY y₁).mp hy₁Y).1; have hy₁_ne2 := ((hY y₁).mp hy₁Y).2
      have hy₂_ne1 := ((hY y₂).mp hy₂Y).1; have hy₂_ne2 := ((hY y₂).mp hy₂Y).2
      exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
        hy₁_ne1.symm hy₂_ne2.symm hv12 hy₂_ne1.symm hy₁_ne2 hy12 hny₁ hny₂
        fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
  · by_cases hex : ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ ¬ H.Adj y₁ y₂
    · obtain ⟨y₁, hy₁Y, y₂, hy₂Y, hy12, hny12⟩ := hex
      exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle hv12 hy12
        ((hY y₁).mp hy₁Y).1.symm ((hY y₂).mp hy₂Y).1.symm
        ((hY y₁).mp hy₁Y).2.symm ((hY y₂).mp hy₂Y).2.symm hadj12 hny12
        fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · push Not at hex
      have hYcl : H.IsClique (Y : Set S) := fun a ha b hb hab ↦ hex a ha b hb hab
      have hY_le3 : Y.card ≤ 3 := clique_card_le_three_crit hcl hYcl
      have hY_eq3 : Y.card = 3 := by omega
      have hcard5 : 5 ≤ Fintype.card S := hcard
      have hex1 : ∃ y₁ ∈ Y, ¬ H.Adj v₁ y₁ := by
        by_contra hnot; push Not at hnot
        have hcl_ins : H.IsClique ((insert v₁ Y : Finset S) : Set S) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | haY <;> rcases hb with rfl | hbY
          · exact (hab rfl).elim
          · exact hnot b hbY
          · exact (hnot a haY).symm
          · exact hYcl haY hbY hab
        have hcard4 : (insert v₁ Y).card = 4 := by
          rw [Finset.card_insert_of_notMem (fun h ↦ ((hY v₁).mp h).1 rfl), hY_eq3]
        have := clique_card_le_three_crit hcl hcl_ins; omega
      have hex2 : ∃ y₂ ∈ Y, ¬ H.Adj v₂ y₂ := by
        by_contra hnot; push Not at hnot
        have hcl_ins : H.IsClique ((insert v₂ Y : Finset S) : Set S) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | haY <;> rcases hb with rfl | hbY
          · exact (hab rfl).elim
          · exact hnot b hbY
          · exact (hnot a haY).symm
          · exact hYcl haY hbY hab
        have hcard4 : (insert v₂ Y).card = 4 := by
          rw [Finset.card_insert_of_notMem (fun h ↦ ((hY v₂).mp h).2 rfl), hY_eq3]
        have := clique_card_le_three_crit hcl hcl_ins; omega
      obtain ⟨y₁, hy₁Y, hny₁⟩ := hex1
      obtain ⟨y₂, hy₂Y, hny₂⟩ := hex2
      by_cases hy12 : y₁ = y₂
      · subst hy12
        let y₀ := y₁
        have hadj_U : ∀ u ∈ Y.erase y₀, H.Adj v₁ u ∧ H.Adj v₂ u := fun u hu ↦ by
          have huy0 := Finset.ne_of_mem_erase hu
          have huY := Finset.mem_of_mem_erase hu
          have hu_ne1 := ((hY u).mp huY).1; have hu_ne2 := ((hY u).mp huY).2
          have hy₀_ne1 := ((hY y₀).mp hy₁Y).1; have hy₀_ne2 := ((hY y₀).mp hy₁Y).2
          refine ⟨by_contra fun hnu ↦ ?_, by_contra fun hnu ↦ ?_⟩
          · exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
              hu_ne1.symm hy₀_ne2.symm hv12 hy₀_ne1.symm hu_ne2 huy0 hnu hny₂
              fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
          · exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
              hy₀_ne1.symm hu_ne2.symm hv12 hu_ne1.symm hy₀_ne2 huy0.symm hny₁ hnu
              fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
        have hnon_sub : ∀ p q : S, p ≠ q → ¬ H.Adj p q → p = v₁ ∨ p = v₂ ∨ p = y₀ :=
          fun p q hpq hnpq ↦ by
            by_cases hp1 : p = v₁
            · exact Or.inl hp1
            · by_cases hp2 : p = v₂
              · exact Or.inr (Or.inl hp2)
              · by_cases hpy : p = y₀
                · exact Or.inr (Or.inr hpy)
                · exfalso
                  have hpU : p ∈ Y.erase y₀ := Finset.mem_erase.mpr ⟨hpy, (hY p).mpr ⟨hp1, hp2⟩⟩
                  have hpY := Finset.mem_of_mem_erase hpU
                  by_cases hq1 : q = v₁
                  · exact hnpq (hq1 ▸ (hadj_U p hpU).1.symm)
                  · by_cases hq2 : q = v₂
                    · exact hnpq (hq2 ▸ (hadj_U p hpU).2.symm)
                    · exact hnpq (hYcl hpY ((hY q).mpr ⟨hq1, hq2⟩) hpq)
        have hint : ∀ a₁ b₁ a₂ b₂ : S, a₁ ≠ b₁ → ¬ H.Adj a₁ b₁ → a₂ ≠ b₂ → ¬ H.Adj a₂ b₂ →
            (({a₁, b₁} : Set S) ∩ {a₂, b₂}).Nonempty := fun a₁ b₁ a₂ b₂ h1 hn1 h2 hn2 ↦
          intersecting_pairs_of_three h1 h2 (hnon_sub a₁ b₁ h1 hn1)
            (hnon_sub b₁ a₁ h1.symm (fun h ↦ hn1 h.symm)) (hnon_sub a₂ b₂ h2 hn2)
            (hnon_sub b₂ a₂ h2.symm (fun h ↦ hn2 h.symm))
        obtain ⟨e⟩ := pairwise_intersecting_nonEdges_iso_E3 hcard5 hcl hint
        exact not_isZeroCriticalExponent_of_iso_graphEk e n b hb
      · have hy₁_ne1 := ((hY y₁).mp hy₁Y).1; have hy₁_ne2 := ((hY y₁).mp hy₁Y).2
        have hy₂_ne1 := ((hY y₂).mp hy₂Y).1; have hy₂_ne2 := ((hY y₂).mp hy₂Y).2
        exact not_isZeroCritical_of_two_disjoint_nonEdges hn hb hdeg hpos hle
          hy₁_ne1.symm hy₂_ne2.symm hv12 hy₂_ne1.symm hy₁_ne2 hy12 hny₁ hny₂
          fun x hx ↦ (hT x hx).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))

/-- **Theorem 3.7, necessity**: if `Δ.cliqueNum ≤ 3`, `3 ≤ n`, and
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a `0`-th critical exponent `a` of degree
`3 * n - 2`, then `Δ` contains an induced copy of `\mathbb{G}'_1` or `\mathbb{F}_k` for some
`2 ≤ k ≤ n - 1`. -/
theorem exists_embedding_G1Prime_or_Fk_of_isZeroCriticalExponent_three_mul_sub_two
    {V K : Type*} [Finite V] [CommRing K] [IsReduced K] [Nontrivial K]
    {Δ : SimpleGraph V} (hcl : Δ.cliqueNum ≤ 3) {n : ℕ} (hn : 3 ≤ n)
    {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (hdeg : a.sum (fun _ c ↦ c) = 3 * n - 2) :
    Nonempty (graphG1Prime ↪g Δ) ∨ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ Nonempty (graphFk k ↪g Δ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := a.support
  let Δu : SimpleGraph S := Δ.induce (S : Set V)
  let aS : S →₀ ℕ := a.comapDomain Subtype.val Subtype.val_injective.injOn
  have haS : IsZeroCriticalExponent ((Δu.oneDimComplex.stanleyReisnerIdeal K) ^ n) aS := by
    have h1 := isZeroCriticalExponent_comap_rename_subtype ((isMonomialIdeal_oneDim Δ).pow n)
      ha (Set.Subset.refl (a.support : Set V))
    rwa [comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex_pow K Δ (S : Set V) n] at h1
  have hpos : ∀ x : S, 1 ≤ aS x := fun x ↦ by
    rw [Finsupp.comapDomain_apply]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp x.2)
  have hle : ∀ x : S, aS x ≤ n - 1 := fun x ↦
    Nat.le_sub_one_of_lt
      (lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal
        (isSquarefreeMonomialIdeal_oneDim Δu) haS x)
  have haSdeg : aS.sum (fun _ c ↦ c) = 3 * n - 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have heq : ∑ x : S, aS x = ∑ x ∈ S, a x := by
      simp only [aS, Finsupp.comapDomain_apply]
      exact Finset.sum_coe_sort S a
    rw [heq]; exact hdeg
  have hclu : Δu.cliqueNum ≤ 3 := (cliqueNum_induce_le_crit S).trans hcl
  have hS_ge4 : 4 ≤ Fintype.card S := by
    have hsum_le : 3 * n - 2 ≤ Fintype.card S * (n - 1) := by
      rw [← haSdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      calc ∑ x : S, aS x ≤ ∑ _x : S, (n - 1) := Finset.sum_le_sum fun x _ ↦ hle x
        _ = Fintype.card S * (n - 1) := by simp
    by_contra hlt
    have hmul : Fintype.card S * (n - 1) ≤ 3 * (n - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hS4 : Fintype.card S = 4
  · rcases card_four_cliqueNum_le_three_classification (H := Δu) hS4 hclu with
        hcf | hG1p | hG1 | hE2
    · exact (not_cliqueFree_three_of_isZeroCriticalExponent hn haS haSdeg hcf).elim
    · obtain ⟨e⟩ := hG1p
      exact Or.inl ⟨(SimpleGraph.Embedding.induce (S : Set V)).comp e.symm.toRelEmbedding⟩
    · obtain ⟨e⟩ := hG1
      exact (not_isZeroCriticalExponent_of_iso_graphG1 e n aS haS).elim
    · obtain ⟨e⟩ := hE2
      exact (not_isZeroCriticalExponent_of_iso_graphEk e n aS haS).elim
  · have hS5 : 5 ≤ Fintype.card S := by omega
    by_contra hnot
    have hnoG1p : ¬ Nonempty (graphG1Prime ↪g Δu) := fun ⟨f⟩ ↦
      hnot (Or.inl ⟨(SimpleGraph.Embedding.induce (S : Set V)).comp f⟩)
    have hnoFk : ∀ k : ℕ, 2 ≤ k → k ≤ n - 1 → ¬ Nonempty (graphFk k ↪g Δu) :=
      fun k hk2 hkn ⟨f⟩ ↦
        hnot (Or.inr ⟨k, hk2, hkn, ⟨(SimpleGraph.Embedding.induce (S : Set V)).comp f⟩⟩)
    let T : Finset S := Finset.univ.filter (fun x ↦ aS x = n - 1)
    have hT_le2 : T.card ≤ 2 := by
      by_contra hgt
      have hT3 : 3 ≤ T.card := by omega
      have hsumT : ∑ x ∈ T, aS x = T.card * (n - 1) := by
        calc ∑ x ∈ T, aS x = ∑ _x ∈ T, (n - 1) :=
              Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = T.card * (n - 1) := by simp
      have hsum_compl : Fintype.card S - T.card ≤ ∑ x ∈ Finset.univ \ T, aS x := by
        calc Fintype.card S - T.card = (Finset.univ \ T).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          _ = ∑ _x ∈ Finset.univ \ T, 1 := by simp
          _ ≤ ∑ x ∈ Finset.univ \ T, aS x := Finset.sum_le_sum fun x _ ↦ hpos x
      have hsplit : ∑ x ∈ T, aS x + ∑ x ∈ Finset.univ \ T, aS x = 3 * n - 2 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T),
          ← haSdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hT_le_card : T.card ≤ Fintype.card S := by
        simpa using Finset.card_le_univ T
      by_cases h3 : T.card = 3
      · rw [h3] at hsumT hsum_compl
        omega
      · have h4 : 4 ≤ T.card := by omega
        have h4mul : 4 * (n - 1) ≤ T.card * (n - 1) := Nat.mul_le_mul_right _ h4
        omega
    have hT_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hT_cases with h0 | h1 | h2
    · have hno_n1 : ∀ x : S, aS x ≠ n - 1 := fun x hx ↦ by
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [Finset.card_eq_zero.mp h0] at hxT
        simp at hxT
      by_cases hdisj : ∃ u₁ v₁ u₂ v₂ : S, u₁ ≠ v₁ ∧ ¬ Δu.Adj u₁ v₁ ∧ u₂ ≠ v₂ ∧
          ¬ Δu.Adj u₂ v₂ ∧ ¬ (({u₁, v₁} : Set S) ∩ {u₂, v₂}).Nonempty
      · obtain ⟨u₁, v₁, u₂, v₂, h1, hn1, h2, hn2, hdj⟩ := hdisj
        rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hdj
        exact not_isZeroCritical_of_two_disjoint_nonEdges hn haS haSdeg hpos hle h1 h2
          (fun h ↦ hdj u₁ ⟨by simp, by simp [h]⟩) (fun h ↦ hdj u₁ ⟨by simp, by simp [h]⟩)
          (fun h ↦ hdj v₁ ⟨by simp, by simp [h]⟩) (fun h ↦ hdj v₁ ⟨by simp, by simp [h]⟩)
          hn1 hn2 (fun x hx ↦ (hno_n1 x hx).elim)
      · push Not at hdisj
        obtain ⟨e⟩ := pairwise_intersecting_nonEdges_iso_E3 hS5 hclu hdisj
        exact not_isZeroCriticalExponent_of_iso_graphEk e n aS haS
    · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp h1
      have hv₁T : v₁ ∈ T := by rw [hv₁_eq]; simp
      have hv₁ : aS v₁ = n - 1 := (Finset.mem_filter.mp hv₁T).2
      have hrest : ∀ x : S, x ≠ v₁ → aS x ≠ n - 1 := fun x hx hax ↦ by
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
        rw [hv₁_eq, Finset.mem_singleton] at hxT
        exact hx hxT
      exact case_delta_one hS5 hclu hn haS haSdeg hpos hle v₁ hv₁ hrest
    · obtain ⟨v₁, v₂, hv12, hv12_eq⟩ := Finset.card_eq_two.mp h2
      have hv₁T : v₁ ∈ T := by rw [hv12_eq]; simp
      have hv₂T : v₂ ∈ T := by rw [hv12_eq]; simp
      have hv₁ : aS v₁ = n - 1 := (Finset.mem_filter.mp hv₁T).2
      have hv₂ : aS v₂ = n - 1 := (Finset.mem_filter.mp hv₂T).2
      have hrest : ∀ x : S, x ≠ v₁ → x ≠ v₂ → aS x ≠ n - 1 := fun x hx1 hx2 hax ↦ by
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
        rw [hv12_eq, Finset.mem_insert, Finset.mem_singleton] at hxT
        exact hxT.elim hx1 hx2
      exact case_delta_two hS5 hclu hn haS haSdeg hpos hle hv12 hv₁ hv₂ hrest hnoG1p hnoFk

/-- **Theorem 3.7, full characterization**: if `Δ.egirth = 3` and `3 ≤ n`,
then the maximum degree of a `0`-th critical exponent of
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` is `3 * n - 2` if and only if `Δ.cliqueNum = 3`
and `Δ` contains an induced copy of `\mathbb{G}'_1` or `\mathbb{F}_k` for some
`2 ≤ k ≤ n - 1`. -/
theorem exists_isZeroCriticalExponent_three_mul_sub_two_iff
    {V K : Type*} [Finite V] [CommRing K] [IsReduced K] [Nontrivial K]
    {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3)
    {n : ℕ} (hn : 3 ≤ n) :
    ((∃ a : V →₀ ℕ,
        IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
          a.sum (fun _ c ↦ c) = 3 * n - 2) ∧
      (∀ a : V →₀ ℕ,
        IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a →
          a.sum (fun _ c ↦ c) ≤ 3 * n - 2)) ↔
    Δ.cliqueNum = 3 ∧
      (Nonempty (graphG1Prime ↪g Δ) ∨ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ Nonempty (graphFk k ↪g Δ)) := by
  constructor
  · rintro ⟨⟨a, ha, hdeg⟩, hmax⟩
    have hnot_cf : ¬ Δ.CliqueFree 3 := fun hcf ↦ by
      have h4 := four_le_egirth_of_cliqueFree_three hcf
      rw [hgirth] at h4
      exact absurd (ENat.natCast_le_natCast.mp h4) (by decide)
    rw [CliqueFree] at hnot_cf; push Not at hnot_cf
    obtain ⟨s, hs⟩ := hnot_cf
    have hcl_ge3 : 3 ≤ Δ.cliqueNum := hs.2 ▸ hs.1.card_le_cliqueNum
    have hcl_le3 : Δ.cliqueNum ≤ 3 := by
      by_contra hgt
      obtain ⟨b, hb, hbdeg⟩ := exists_isZeroCriticalExponent_three_mul_sub_one_of_four_le_cliqueNum
        (K := K) (by omega : 4 ≤ Δ.cliqueNum) hn
      have := hmax b hb
      omega
    have hcl3 : Δ.cliqueNum = 3 := le_antisymm hcl_le3 hcl_ge3
    exact ⟨hcl3,
      exists_embedding_G1Prime_or_Fk_of_isZeroCriticalExponent_three_mul_sub_two
        hcl_le3 hn ha hdeg⟩
  · rintro ⟨hcl3, hemb⟩
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases hemb with hG1p | ⟨k, hk2, hkn, hFk⟩
      · exact exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_G1Prime hcl3.le hn hG1p
      · exact exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_Fk hn hk2 hkn hFk
    · have hle := sum_le_three_mul_sub_one_of_isZeroCriticalExponent ha
      by_contra hgt
      have heq : a.sum (fun _ c ↦ c) = 3 * n - 1 := by omega
      have h4 := four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one ha heq
      omega

end Section3Critical

end Papers.arxiv_2112_04844
