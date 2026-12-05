module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.PlanarCGGClassification

import Mathlib.Topology.Sequences

/-!
# Strong Packability, Reflection Along an Edge, and `C_4`

Formalizes Lemma 8 (`lem:StronglyPackable`), repaired Lemma 9 (`lem:reflection`), shared
length-set family helpers, and strong packability of `C_4` from Section 4 of Cranston, Nie,
Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`) under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Filter Topology

/-! ### Section 4.1 (part 1): Strong Packability Implies Convex-Packability (Lemma 8) -/

section StronglyPackableToConvex

private lemma finShift_cwDist_shift {n : ℕ} (s₁ s₂ x : Fin n) :
    finShift s₁.val (finShift (cwDist s₁ s₂) x) = finShift s₂.val x := by
  rw [finShift_add]; ext
  change (x.val + (cwDist s₁ s₂ + s₁.val)) % n = (x.val + s₂.val) % n
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt; have hx := x.isLt
  by_cases hle : s₁.val ≤ s₂.val
  · rw [cwDist_of_le hle]; congr 1; omega
  · rw [cwDist_of_gt (by omega)]
    have h1 : x.val + ((s₂.val + n - s₁.val) + s₁.val) = (x.val + s₂.val) + n := by omega
    rw [h1, Nat.add_mod_right]

private lemma disjoint_edgeFinset_shift_of_not_half {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) (hcard : c.lengthSet.card = cggEdgeCount G)
    (hnot_half : ¬ (Even n ∧ n / 2 ∈ c.lengthSet)) {s₁ s₂ : Fin n} (hs : s₁ ≠ s₂) :
    Disjoint (c.shift s₁.val).edgeFinset (c.shift s₂.val).edgeFinset := by
  rw [Finset.disjoint_left]; intro e he₁ he₂
  rw [CGGCopy.edgeFinset_shift, Finset.mem_image] at he₁ he₂
  rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
  have hlen_eq : edgeCyclicLen e₁ = edgeCyclicLen e₂ := by
    have := congrArg edgeCyclicLen heq; simpa [edgeCyclicLen_map_finShift] using this.symm
  have hinj_len : Set.InjOn edgeCyclicLen (c.edgeFinset : Set (Sym2 (Fin n))) :=
    Finset.card_image_iff.mp
      (by change c.lengthSet.card = c.edgeFinset.card; rw [hcard, c.card_edgeFinset])
  have he₁₂ : e₁ = e₂ := hinj_len he₁ he₂ hlen_eq
  subst he₁₂
  induction e₁ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using c.not_isDiag_of_mem_edgeFinset he₁
    have hmem_len : cyclicLen u v ∈ c.lengthSet := Finset.mem_image.mpr ⟨s(u, v), he₁, rfl⟩
    let δ : ℕ := cwDist s₁ s₂
    have hδ_lt : δ < n := cwDist_lt s₁ s₂
    have heq' : s(u, v) = s(finShift δ u, finShift δ v) := by
      apply Sym2.map.injective (finShift_injective s₁.val)
      change s(finShift s₁.val u, finShift s₁.val v) =
        s(finShift s₁.val (finShift δ u), finShift s₁.val (finShift δ v))
      rw [finShift_cwDist_shift, finShift_cwDist_shift]; exact heq.symm
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨hu, _⟩ | ⟨hu, hv⟩
    · have hcw : cwDist u (finShift δ u) = 0 := by rw [← hu, cwDist_self]
      rw [cwDist_finShift_right, Nat.mod_eq_of_lt hδ_lt] at hcw
      exact hs (cwDist_eq_zero_iff.mp hcw)
    · have hcw1 : cwDist u v = δ := by rw [hv, cwDist_finShift_right, Nat.mod_eq_of_lt hδ_lt]
      have hcw2 : cwDist v u = δ := by rw [hu, cwDist_finShift_right, Nat.mod_eq_of_lt hδ_lt]
      have hsum := cwDist_add_cwDist_eq huv
      have hhalf : min (cwDist u v) (cwDist v u) = n / 2 := by omega
      exact hnot_half ⟨⟨δ, by omega⟩, (hhalf : cyclicLen u v = n / 2) ▸ hmem_len⟩

private lemma card_sub_one_le_card_filter_not_half {n : ℕ} {S : Finset (Finset ℕ)}
    (hdisj : (S : Set (Finset ℕ)).PairwiseDisjoint id) :
    S.card - 1 ≤ (S.filter (fun A ↦ ¬ (Even n ∧ n / 2 ∈ A))).card := by
  classical
  set S' := S.filter (fun A ↦ ¬ (Even n ∧ n / 2 ∈ A))
  set B := S.filter (fun A ↦ Even n ∧ n / 2 ∈ A)
  have hpart : B.card + S'.card = S.card := Finset.card_filter_add_card_filter_not _
  have hB_le : B.card ≤ 1 := by
    rw [Finset.card_le_one]; intro A₁ hA₁ A₂ hA₂; rw [Finset.mem_filter] at hA₁ hA₂
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hA₁.1 hA₂.1 hne) hA₁.2.2 hA₂.2.2
  omega

private lemma isCGGPackingSize_of_finset {m n N : ℕ} {G : SimpleGraph (Fin m)}
    (f : Fin N → Finset ℕ) (hf_card : ∀ i : Fin N, (f i).card = cggEdgeCount G)
    (hf_disj : Pairwise (fun i j : Fin N ↦ Disjoint (f i) (f j)))
    (hf_not : ∀ i : Fin N, ¬ (Even n ∧ n / 2 ∈ f i))
    (hf_real : ∀ i : Fin N, ∃ c : CGGCopy G n, c.lengthSet = f i) :
    IsCGGPackingSize G n (N * n) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.mul_zero]; exact isCGGPackingSize_zero G 0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨copyOf, hcopyOf_spec⟩ :
      ∃ g : Fin N → CGGCopy G n, ∀ i : Fin N, (g i).lengthSet = f i :=
    ⟨fun i ↦ Classical.choose (hf_real i), fun i ↦ Classical.choose_spec (hf_real i)⟩
  let fstIdx : Fin (N * n) → Fin N :=
    fun idx ↦ ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm N n ▸ idx.isLt)⟩
  let sndIdx : Fin (N * n) → Fin n := fun idx ↦ ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨fun idx ↦ (copyOf (fstIdx idx)).shift (sndIdx idx).val, fun idx₁ idx₂ hne ↦ ?_⟩
  dsimp only
  by_cases hi : fstIdx idx₁ = fstIdx idx₂
  · have hs : sndIdx idx₁ ≠ sndIdx idx₂ := fun hs_eq ↦ by
      apply hne; ext
      have hdiv : idx₁.val / n = idx₂.val / n := congrArg Fin.val hi
      have hmod : idx₁.val % n = idx₂.val % n := congrArg Fin.val hs_eq
      rw [← Nat.div_add_mod idx₁.val n, ← Nat.div_add_mod idx₂.val n, hdiv, hmod]
    rw [hi]
    exact disjoint_edgeFinset_shift_of_not_half (copyOf (fstIdx idx₂))
      (by rw [hcopyOf_spec]; exact hf_card _) (by rw [hcopyOf_spec]; exact hf_not _) hs
  · rw [Finset.disjoint_left]; intro edge he₁ he₂
    have hl₁ : edgeCyclicLen edge ∈ f (fstIdx idx₁) := by
      rw [← hcopyOf_spec (fstIdx idx₁), ← CGGCopy.lengthSet_shift _ (sndIdx idx₁).val]
      exact Finset.mem_image_of_mem _ he₁
    have hl₂ : edgeCyclicLen edge ∈ f (fstIdx idx₂) := by
      rw [← hcopyOf_spec (fstIdx idx₂), ← CGGCopy.lengthSet_shift _ (sndIdx idx₂).val]
      exact Finset.mem_image_of_mem _ he₂
    exact Finset.disjoint_left.mp (hf_disj hi) hl₁ hl₂

private lemma mul_le_cggPackingNum_of_packable {m n : ℕ} {G : SimpleGraph (Fin m)}
    (hG : 0 < cggEdgeCount G) {S : Finset (Finset ℕ)} (hS : IsPackableLengthSetCollection G n S) :
    (S.card - 1) * n ≤ cggPackingNum G n := by
  classical
  set S' := S.filter (fun A ↦ ¬ (Even n ∧ n / 2 ∈ A))
  refine le_trans (Nat.mul_le_mul_right n (@card_sub_one_le_card_filter_not_half n S hS.2.2.1))
    (le_cggPackingNum hG ?_)
  let f : Fin S'.card → Finset ℕ := fun i ↦ (S'.equivFin.symm i).1
  have hf_inj : Function.Injective f := fun i j h ↦ S'.equivFin.symm.injective (Subtype.ext h)
  exact isCGGPackingSize_of_finset f
    (fun i ↦ hS.2.1 _ (Finset.mem_filter.mp (S'.equivFin.symm i).2).1)
    (fun i j hij ↦ hS.2.2.1 (Finset.mem_filter.mp (S'.equivFin.symm i).2).1
      (Finset.mem_filter.mp (S'.equivFin.symm j).2).1 (fun h ↦ hij (hf_inj h)))
    (fun i ↦ (Finset.mem_filter.mp (S'.equivFin.symm i).2).2)
    (fun i ↦ hS.2.2.2 _ (Finset.mem_filter.mp (S'.equivFin.symm i).2).1)

/-- `c / n → 0` as `n → ∞` for `c ≥ 0`. -/
lemma tendsto_const_div_nat_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
  have h1 : c < ε * (n : ℝ) := by
    have hlt := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hNn); linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hc (le_of_lt hn_pos)), div_lt_iff₀ hn_pos]
  linarith

/-- **Lemma 8** (`lem:StronglyPackable`): Every strongly packable CGG is convex-packable. -/
theorem IsStronglyPackable.isConvexPackable {m : ℕ} {G : SimpleGraph (Fin m)}
    (h : IsStronglyPackable G) : IsConvexPackable G := by
  rcases h with ⟨hG, S, hS, ht⟩
  refine ⟨hG, ?_⟩
  let e : ℕ := cggEdgeCount G
  let ratio : ℕ → ℝ := fun n ↦ ((cggPackingNum G n * e : ℕ) : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ)
  let lower : ℕ → ℝ := fun n ↦
    ((((S n).card * e : ℕ) : ℝ) / ((n : ℝ) / 2) - 2 * (e : ℝ) / (n : ℝ)) *
      ((n : ℝ) / ((n : ℝ) - 1))
  have h_n_div_pred : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_nat_atTop 1 (by norm_num))).inv₀ (by norm_num)
    simp only [sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  have h_lower : Tendsto lower atTop (nhds 1) := by
    have hsub := ht.sub (tendsto_const_div_nat_atTop (2 * (e : ℝ)) (by positivity))
    rw [sub_zero] at hsub; simpa [lower, mul_one] using hsub.mul h_n_div_pred
  have h_le : ∀ᶠ n in atTop, lower n ≤ ratio n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hchoose_pos : (0 : ℝ) < ((Nat.choose n 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hchoose_eq : ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
      have h2r : ((Nat.choose n 2 * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h2r
      linarith
    have hpack_lo :
        ((((S n).card - 1) * n * e : ℕ) : ℝ) ≤ ((cggPackingNum G n * e : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right e (mul_le_cggPackingNum_of_packable hG (hS n)))
    by_cases hcard0 : (S n).card = 0
    · simp only [lower, ratio, hcard0, Nat.zero_mul, Nat.cast_zero, zero_div, zero_sub]
      have : 0 ≤ 2 * (e : ℝ) / (n : ℝ) := by positivity
      have : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
      have : 0 ≤ ((cggPackingNum G n * e : ℕ) : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ) := by positivity
      nlinarith
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hcard0),
        Nat.cast_one] at hpack_lo
      have hlow_eq : lower n =
          (((S n).card : ℝ) - 1) * (n : ℝ) * (e : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ) := by
        dsimp [lower]; rw [hchoose_eq, Nat.cast_mul]; field_simp
      rw [hlow_eq]; exact div_le_div_of_nonneg_right hpack_lo (le_of_lt hchoose_pos)
  have h_ge : ∀ᶠ n in atTop, ratio n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hn))]
    exact_mod_cast cggPackingNum_mul_le G n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds h_le h_ge

end StronglyPackableToConvex

/-! ### Section 4.1 (part 2): Reflection Along a Non-Crossed Edge (Repaired Lemma 9) -/

section ReflectionLemma

private def swapSeg {m : ℕ} (t i : Fin m) : Fin m :=
  if i.val ≤ t.val then ⟨t.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else i

private lemma swapSeg_of_le {m : ℕ} {t i : Fin m} (h : i.val ≤ t.val) :
    swapSeg t i = ⟨t.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ :=
  ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))

private lemma swapSeg_of_gt {m : ℕ} {t i : Fin m} (h : t.val < i.val) : swapSeg t i = i :=
  ite_eq_right_iff.mpr (fun hle ↦ by omega)

private lemma swapSeg_swapSeg {m : ℕ} (t i : Fin m) : swapSeg t (swapSeg t i) = i := by
  by_cases h : i.val ≤ t.val
  · rw [swapSeg_of_le h, swapSeg_of_le (by dsimp only; omega)]; ext; dsimp only; omega
  · have hgt : t.val < i.val := Nat.lt_of_not_ge h; rw [swapSeg_of_gt hgt, swapSeg_of_gt hgt]

private lemma not_cyclicCrosses_zero_iff {m : ℕ} (t u v : Fin m) :
    ¬ CyclicCrosses ⟨0, t.pos⟩ t u v ↔
      (u.val ≤ t.val ∧ v.val ≤ t.val) ∨
      ((u.val = 0 ∨ t.val ≤ u.val) ∧ (v.val = 0 ∨ t.val ≤ v.val)) := by
  by_cases ht0 : t.val = 0
  · have htr : (u.val ≤ t.val ∧ v.val ≤ t.val) ∨
        ((u.val = 0 ∨ t.val ≤ u.val) ∧ (v.val = 0 ∨ t.val ≤ v.val)) := by omega
    simp only [htr, iff_true]; exact fun hc ↦ cyclicCrosses_ne_left hc (Fin.ext ht0.symm)
  have ht_pos : 0 < t.val := by omega
  change ¬ ((InOpenCwArc ⟨0, t.pos⟩ t u ∧ InOpenCwArc t ⟨0, t.pos⟩ v) ∨
    (InOpenCwArc ⟨0, t.pos⟩ t v ∧ InOpenCwArc t ⟨0, t.pos⟩ u)) ↔ _
  rw [inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt]
  simp only [Fin.lt_def]; omega

private lemma reflectAlongEdge_adj_of_not_cross {m : ℕ} {G : SimpleGraph (Fin m)} {t : Fin m}
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) (i j : Fin m) :
    (reflectAlongEdge G t).Adj i j ↔
      if i.val ≤ t.val ∧ j.val ≤ t.val then G.Adj (swapSeg t i) (swapSeg t j) else G.Adj i j := by
  rw [reflectAlongEdge_adj_iff]
  split_ifs with hle
  · rw [swapSeg_of_le hle.1, swapSeg_of_le hle.2]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨hi, hj, h⟩)
      · exact h
      · by_cases hij : i = j
        · subst hij; exact False.elim (G.loopless.irrefl _ h)
        · have hswap : (i.val = 0 ∧ j.val = t.val) ∨ (i.val = t.val ∧ j.val = 0) := by
            have : i.val ≠ j.val := fun e ↦ hij (Fin.ext e); omega
          have hsub : ∀ {a b : Fin m}, a.val = 0 ∧ b.val = t.val →
              (⟨t.val - a.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Fin m) = b ∧
              (⟨t.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Fin m) = a :=
            fun hab ↦ ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
          rcases hswap with h0t | ht0
          · rcases hsub h0t with ⟨hi', hj'⟩; rw [hi', hj']; exact h.symm
          · rcases hsub ⟨ht0.2, ht0.1⟩ with ⟨hj', hi'⟩; rw [hi', hj']; exact h.symm
    · exact fun h ↦ Or.inl ⟨hle.1, hle.2, h⟩
  · constructor
    · rintro (⟨hi, hj, _⟩ | ⟨_, _, h⟩)
      · exact False.elim (hle ⟨hi, hj⟩)
      · exact h
    · intro h
      rcases (not_cyclicCrosses_zero_iff t i j).mp (hnc i j h) with hle' | hge'
      · exact False.elim (hle hle')
      · exact Or.inr ⟨hge'.1, hge'.2, h⟩

private lemma reflectAlongEdge_not_cross {m : ℕ} {G : SimpleGraph (Fin m)} (t : Fin m)
    {u v : Fin m} (h : (reflectAlongEdge G t).Adj u v) : ¬ CyclicCrosses ⟨0, t.pos⟩ t u v := by
  rw [not_cyclicCrosses_zero_iff, reflectAlongEdge_adj_iff] at *
  rcases h with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩

private def reflectMapEdge {m : ℕ} (t : Fin m) : Sym2 (Fin m) → Sym2 (Fin m) :=
  Sym2.lift ⟨fun u v ↦ if u.val ≤ t.val ∧ v.val ≤ t.val then s(swapSeg t u, swapSeg t v)
    else s(u, v), fun u v ↦ by
      dsimp only
      by_cases h : u.val ≤ t.val ∧ v.val ≤ t.val
      · have h' : v.val ≤ t.val ∧ u.val ≤ t.val := ⟨h.2, h.1⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
            ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h')), Sym2.eq_swap]
      · have h' : ¬ (v.val ≤ t.val ∧ u.val ≤ t.val) := fun h1 ↦ h ⟨h1.2, h1.1⟩
        rw [ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h h1)),
            ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h' h1)), Sym2.eq_swap]⟩

private lemma reflectMapEdge_invol {m : ℕ} (t : Fin m) (e : Sym2 (Fin m)) :
    reflectMapEdge t (reflectMapEdge t e) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only [reflectMapEdge]; simp only [Sym2.lift_mk]; split_ifs with h1
    · simp only [Sym2.lift_mk]
      have hswap : (swapSeg t u).val ≤ t.val ∧ (swapSeg t v).val ≤ t.val := by
        rw [swapSeg_of_le h1.1, swapSeg_of_le h1.2]; dsimp only; omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hswap)),
          swapSeg_swapSeg, swapSeg_swapSeg]
    · simp only [Sym2.lift_mk]
      rw [ite_eq_right_iff.mpr (fun h2 ↦ False.elim (h1 h2))]

private lemma reflectMapEdge_mem {m : ℕ} {G : SimpleGraph (Fin m)} [Fintype G.edgeSet]
    {t : Fin m} [Fintype (reflectAlongEdge G t).edgeSet]
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) (e : Sym2 (Fin m)) :
    e ∈ (reflectAlongEdge G t).edgeFinset ↔ reflectMapEdge t e ∈ G.edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, reflectMapEdge, Sym2.lift_mk,
      reflectAlongEdge_adj_of_not_cross hnc]
    split_ifs <;> rfl

private lemma cyclicLen_swapSeg {m : ℕ} {t u v : Fin m}
    (hu : u.val ≤ t.val) (hv : v.val ≤ t.val) :
    cyclicLen (swapSeg t u) (swapSeg t v) = cyclicLen u v := by
  rw [swapSeg_of_le hu, swapSeg_of_le hv]
  by_cases huv : u = v
  · subst huv; simp
  let u' : Fin m := ⟨t.val - u.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  let v' : Fin m := ⟨t.val - v.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  change cyclicLen u' v' = cyclicLen u v
  have hne : u' ≠ v' := fun h ↦
    huv (Fin.ext (by have := congrArg Fin.val h; dsimp only [u', v'] at this; omega))
  have hsum1 := cwDist_add_cwDist_eq huv
  have hsum2 := cwDist_add_cwDist_eq hne
  rw [cyclicLen_def, cyclicLen_def]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
  · have ha := cwDist_of_le (le_of_lt hlt)
    have hb := cwDist_of_le (u := v') (v := u') (by dsimp only [u', v']; omega)
    rw [ha] at hsum1 ⊢; rw [hb] at hsum2 ⊢; dsimp only [u', v'] at *; omega
  · have ha := cwDist_of_le (u := v) (v := u) (le_of_lt hlt)
    have hb := cwDist_of_le (u := u') (v := v') (by dsimp only [u', v']; omega)
    rw [ha] at hsum1 ⊢; rw [hb] at hsum2 ⊢; dsimp only [u', v'] at *; omega

private lemma edgeCyclicLen_reflectMapEdge {m : ℕ} (t : Fin m) (e : Sym2 (Fin m)) :
    edgeCyclicLen (reflectMapEdge t e) = edgeCyclicLen e := by
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only [reflectMapEdge]; simp only [Sym2.lift_mk]
    split_ifs with h
    · simp only [edgeCyclicLen_mk]; exact cyclicLen_swapSeg h.1 h.2
    · rfl

private lemma inOpenCwArc_swapSeg {m : ℕ} {t a b c : Fin m}
    (ha : a.val ≤ t.val) (hb : b.val ≤ t.val) (hc : c.val ≤ t.val)
    (h : InOpenCwArc a b c) : InOpenCwArc (swapSeg t b) (swapSeg t a) (swapSeg t c) := by
  rw [inOpenCwArc_iff_lt] at h ⊢
  rw [swapSeg_of_le ha, swapSeg_of_le hb, swapSeg_of_le hc]
  simp only [Fin.lt_def] at h ⊢; omega

private lemma cyclicCrosses_swapSeg_of_le {m : ℕ} {t u v x y : Fin m}
    (hu : u.val ≤ t.val) (hv : v.val ≤ t.val) (hx : x.val ≤ t.val) (hy : y.val ≤ t.val)
    (h : CyclicCrosses u v x y) :
    CyclicCrosses (swapSeg t u) (swapSeg t v) (swapSeg t x) (swapSeg t y) := by
  rw [cyclicCrosses_swap_left]
  rw [CyclicCrosses_def] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨inOpenCwArc_swapSeg hu hv hx h1, inOpenCwArc_swapSeg hv hu hy h2⟩
  · exact Or.inr ⟨inOpenCwArc_swapSeg hu hv hy h1, inOpenCwArc_swapSeg hv hu hx h2⟩

private lemma not_cyclicCrosses_of_le_of_out {m : ℕ} {t u v x y : Fin m}
    (hu : u.val ≤ t.val) (hv : v.val ≤ t.val)
    (hx : x.val = 0 ∨ t.val ≤ x.val) (hy : y.val = 0 ∨ t.val ≤ y.val) :
    ¬ CyclicCrosses u v x y := by
  intro hc
  rw [CyclicCrosses_def, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt,
    inOpenCwArc_iff_lt, inOpenCwArc_iff_lt] at hc
  simp only [Fin.lt_def] at hc; omega

/-- Reflecting a plane CGG along any chord `{0, t}` yields a plane CGG. -/
theorem isPlaneCGG_reflectAlongEdge {m : ℕ} {G : SimpleGraph (Fin m)} (hG : IsPlaneCGG G)
    (t : Fin m) : IsPlaneCGG (reflectAlongEdge G t) := by
  intro u v x y huv hxy hcr
  rw [reflectAlongEdge_adj_iff] at huv hxy
  rcases huv with ⟨hu, hv, huv'⟩ | ⟨hu, hv, huv'⟩ <;>
  rcases hxy with ⟨hx, hy, hxy'⟩ | ⟨hx, hy, hxy'⟩
  · rw [← swapSeg_of_le hu, ← swapSeg_of_le hv] at huv'
    rw [← swapSeg_of_le hx, ← swapSeg_of_le hy] at hxy'
    exact hG huv' hxy' (cyclicCrosses_swapSeg_of_le hu hv hx hy hcr)
  · exact not_cyclicCrosses_of_le_of_out hu hv hx hy hcr
  · exact not_cyclicCrosses_of_le_of_out hx hy hu hv ((cyclicCrosses_symm _ _ _ _).mp hcr)
  · exact hG huv' hxy' hcr

/-- Reflection along a non-crossed chord `{0, t}` preserves the number of edges of each cyclic
length `d` (in particular, extremal edges when `d = 1`). -/
theorem card_edgeFinset_filter_edgeCyclicLen_reflectAlongEdge {m : ℕ}
    (G : SimpleGraph (Fin m)) [Fintype G.edgeSet]
    (t : Fin m) [Fintype (reflectAlongEdge G t).edgeSet]
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) (d : ℕ) :
    ((reflectAlongEdge G t).edgeFinset.filter (fun e ↦ edgeCyclicLen e = d)).card =
      (G.edgeFinset.filter (fun e ↦ edgeCyclicLen e = d)).card := by
  refine Finset.card_bij (fun e _ ↦ reflectMapEdge t e) ?_ ?_ ?_
  · intro e he; rw [Finset.mem_filter] at he ⊢
    exact ⟨(reflectMapEdge_mem hnc e).mp he.1, (edgeCyclicLen_reflectMapEdge t e).trans he.2⟩
  · intro e₁ _ e₂ _ h; rw [← reflectMapEdge_invol t e₁, h, reflectMapEdge_invol]
  · intro e he; rw [Finset.mem_filter] at he
    refine ⟨reflectMapEdge t e, Finset.mem_filter.mpr ⟨?_, ?_⟩, reflectMapEdge_invol t e⟩
    · rw [reflectMapEdge_mem hnc, reflectMapEdge_invol]; exact he.1
    · rw [edgeCyclicLen_reflectMapEdge]; exact he.2

/-- Reflection along a non-crossed chord `{0, t}` preserves the edge count of `G`. -/
theorem cggEdgeCount_reflectAlongEdge {m : ℕ} (G : SimpleGraph (Fin m)) (t : Fin m)
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) :
    cggEdgeCount (reflectAlongEdge G t) = cggEdgeCount G := by
  classical
  change (reflectAlongEdge G t).edgeFinset.card = G.edgeFinset.card
  refine Finset.card_bij (fun e _ ↦ reflectMapEdge t e)
    (fun e he ↦ (reflectMapEdge_mem hnc e).mp he)
    (fun e₁ _ e₂ _ h ↦ by rw [← reflectMapEdge_invol t e₁, h, reflectMapEdge_invol])
    (fun e he ↦ ⟨reflectMapEdge t e, by
      rw [reflectMapEdge_mem hnc, reflectMapEdge_invol]; exact he, reflectMapEdge_invol t e⟩)

/-- Reflecting twice along a non-crossed chord `{0, t}` recovers `G`. -/
theorem reflectAlongEdge_involutive {m : ℕ} (G : SimpleGraph (Fin m)) (t : Fin m)
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) :
    reflectAlongEdge (reflectAlongEdge G t) t = G := by
  ext i j
  rw [reflectAlongEdge_adj_of_not_cross (fun _ _ h ↦ reflectAlongEdge_not_cross t h),
    reflectAlongEdge_adj_of_not_cross hnc, reflectAlongEdge_adj_of_not_cross hnc]
  split_ifs with hle hle'
  · rw [swapSeg_swapSeg, swapSeg_swapSeg]
  · exfalso; apply hle'; rw [swapSeg_of_le hle.1, swapSeg_of_le hle.2]; dsimp only; omega
  · rfl

private lemma isCyclicCw_of_strictMono_cwDist {m n : ℕ} {x₀ : Fin n} {ψ : Fin m → Fin n}
    (h : StrictMono (fun i ↦ cwDist x₀ (ψ i))) : IsCyclicCw ψ := by
  let f : Fin m → Fin n := fun i ↦ ⟨cwDist x₀ (ψ i), cwDist_lt x₀ (ψ i)⟩
  have heq : ψ = finShift x₀.val ∘ f := by
    funext i
    have h2 : finShift x₀.val (f i) = finShift (cwDist x₀ (ψ i)) x₀ := by
      ext; change (cwDist x₀ (ψ i) + x₀.val) % n = (x₀.val + cwDist x₀ (ψ i)) % n
      rw [Nat.add_comm]
    exact (h2.trans (finShift_cwDist x₀ (ψ i))).symm
  rw [heq]; exact (StrictMono.isCyclicCw (fun _ _ hij ↦ h hij)).finShift_comp x₀.val

private lemma inOpenCwArc_zero_iff {m : ℕ} (a b : Fin m) :
    InOpenCwArc ⟨0, a.pos⟩ a b ↔ 0 < a.val ∧ 0 < b.val ∧ b.val < a.val := by
  change 0 < cwDist ⟨0, a.pos⟩ b ∧ cwDist ⟨0, a.pos⟩ b < cwDist ⟨0, a.pos⟩ a ↔ _
  rw [cwDist_of_le (Nat.zero_le _), cwDist_of_le (Nat.zero_le _)]; dsimp only; omega

private lemma exists_reflect_cggCopy_of_isCyclicCw {m n : ℕ} {G : SimpleGraph (Fin m)}
    (t : Fin m) (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v)
    (φ : Fin m → Fin n) (hφ : IsCyclicCw φ) :
    ∃ c' : CGGCopy (reflectAlongEdge G t) n,
      c'.lengthSet = (⟨⟨φ, hφ.1⟩, Or.inl hφ⟩ : CGGCopy G n).lengthSet := by
  classical
  let z0 : Fin m := ⟨0, t.pos⟩
  let φ' : Fin m → Fin n := fun i ↦
    if i.val ≤ t.val then finShift (cwDist (φ (swapSeg t i)) (φ t)) (φ z0) else φ i
  have harc_swap : ∀ i : Fin m, i.val ≤ t.val →
      cwDist (φ z0) (φ (swapSeg t i)) ≤ cwDist (φ z0) (φ t) := fun i hi ↦ by
    have hsw : (swapSeg t i).val ≤ t.val := by rw [swapSeg_of_le hi]; dsimp only; omega
    refine hφ.inClosedCwArc ?_; change cwDist z0 (swapSeg t i) ≤ cwDist z0 t
    rw [cwDist_of_le (by dsimp only [z0]; omega), cwDist_of_le (by dsimp only [z0]; omega)]
    dsimp only [z0]; omega
  have hcw_le : ∀ i : Fin m, i.val ≤ t.val →
      cwDist (φ z0) (φ' i) = cwDist (φ z0) (φ t) - cwDist (φ z0) (φ (swapSeg t i)) := fun i hi ↦ by
    have hadd := cwDist_add_cwDist_of_le (harc_swap i hi)
    have hlt_n : cwDist (φ (swapSeg t i)) (φ t) < n := cwDist_lt _ _
    have hφ'i : φ' i = finShift (cwDist (φ (swapSeg t i)) (φ t)) (φ z0) :=
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hi))
    rw [hφ'i, cwDist_finShift_right, Nat.mod_eq_of_lt hlt_n]; omega
  have hφ'_0 : φ' z0 = φ z0 := by
    have hsw : swapSeg t z0 = t := by
      rw [swapSeg_of_le (Nat.zero_le _)]; ext; dsimp only [z0]; omega
    dsimp only [φ']
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Nat.zero_le _))),
      hsw, cwDist_self, finShift_zero]
  have hφ'_t : φ' t = φ t := by
    have hsw : swapSeg t t = z0 := by rw [swapSeg_of_le le_rfl]; ext; dsimp only [z0]; omega
    dsimp only [φ']
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn le_rfl)), hsw, finShift_cwDist]
  have hcw_gt : ∀ i : Fin m, t.val < i.val →
      cwDist (φ z0) (φ t) < cwDist (φ z0) (φ i) := fun i hi ↦ by
    by_cases ht0 : t = z0
    · rw [ht0, cwDist_self]
      exact cwDist_pos_iff.mpr fun h ↦ by
        have hiz : i = z0 := hφ.1 h.symm; rw [hiz, ht0] at hi; exact lt_irrefl _ hi
    · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h ↦ ht0 (Fin.ext h)
      exact (hφ.2 z0 t i ((inOpenCwArc_zero_iff i t).mpr ⟨by omega, ht_pos, hi⟩)).2
  have hmono : StrictMono (fun i ↦ cwDist (φ z0) (φ' i)) := by
    intro i j hij; dsimp only; have hij_val : i.val < j.val := hij
    by_cases hj : j.val ≤ t.val
    · have hi : i.val ≤ t.val := by omega
      rw [hcw_le i hi, hcw_le j hj]
      have hsw_lt : (swapSeg t j).val < (swapSeg t i).val := by
        rw [swapSeg_of_le hj, swapSeg_of_le hi]; dsimp only; omega
      have hle_t := harc_swap i hi
      by_cases hj_eq_t : j = t
      · subst hj_eq_t
        have hsw_t : swapSeg j j = z0 := by rw [swapSeg_of_le hj]; ext; dsimp only [z0]; omega
        have hsw_i_ne : swapSeg j i ≠ z0 := fun h0 ↦ by
          have := congrArg Fin.val h0; rw [swapSeg_of_le hi] at this
          dsimp only [z0] at this; omega
        have hpos_i : 0 < cwDist (φ z0) (φ (swapSeg j i)) :=
          cwDist_pos_iff.mpr (fun h ↦ hsw_i_ne (hφ.1 h.symm))
        rw [hsw_t, cwDist_self]; omega
      · have hsw_j_pos : 0 < (swapSeg t j).val := by
          rw [swapSeg_of_le hj]; dsimp only
          have : j.val ≠ t.val := fun h ↦ hj_eq_t (Fin.ext h); omega
        have harc : InOpenCwArc z0 (swapSeg t i) (swapSeg t j) :=
          (inOpenCwArc_zero_iff (swapSeg t i) (swapSeg t j)).mpr ⟨by omega, hsw_j_pos, hsw_lt⟩
        have hlt_φ := (hφ.2 z0 (swapSeg t j) (swapSeg t i) harc).2; omega
    · have hj_gt : t.val < j.val := by omega
      have hφj : φ' j = φ j := by dsimp only [φ']; exact ite_eq_right_iff.mpr (fun hle ↦ by omega)
      rw [hφj]
      by_cases hi : i.val ≤ t.val
      · rw [hcw_le i hi]; have hlt := hcw_gt j hj_gt; omega
      · have hi_gt : t.val < i.val := by omega
        have hφi : φ' i = φ i := by dsimp only [φ']; exact ite_eq_right_iff.mpr (fun hle ↦ by omega)
        rw [hφi]
        exact (hφ.2 z0 i j ((inOpenCwArc_zero_iff j i).mpr ⟨by omega, by omega, hij_val⟩)).2
  have hφ'_cw : IsCyclicCw φ' := isCyclicCw_of_strictMono_cwDist hmono
  refine ⟨⟨⟨φ', hφ'_cw.1⟩, Or.inl hφ'_cw⟩, ?_⟩
  have hlen_le : ∀ i j : Fin m, i.val ≤ t.val → j.val ≤ t.val →
      cyclicLen (φ' i) (φ' j) = cyclicLen (φ (swapSeg t i)) (φ (swapSeg t j)) := by
    intro i j hi hj; by_cases hij : i = j
    · subst hij; simp
    have hci := hcw_le i hi; have hcj := hcw_le j hj
    have hbound_i := harc_swap i hi; have hbound_j := harc_swap j hj
    have hφ'ij : φ' i ≠ φ' j := fun h ↦ hij (hφ'_cw.1 h)
    have hsw_ne : swapSeg t i ≠ swapSeg t j :=
      fun h ↦ hij (by rw [← swapSeg_swapSeg t i, ← swapSeg_swapSeg t j, h])
    have hφsw_ij : φ (swapSeg t i) ≠ φ (swapSeg t j) := fun h ↦ hsw_ne (hφ.1 h)
    have hsum1 := cwDist_add_cwDist_eq hφ'ij; have hsum2 := cwDist_add_cwDist_eq hφsw_ij
    change min (cwDist (φ' i) (φ' j)) (cwDist (φ' j) (φ' i)) =
      min (cwDist (φ (swapSeg t i)) (φ (swapSeg t j)))
        (cwDist (φ (swapSeg t j)) (φ (swapSeg t i)))
    rcases le_total (cwDist (φ z0) (φ' i)) (cwDist (φ z0) (φ' j)) with h12 | h21
    · have ha1 := cwDist_add_cwDist_of_le h12
      have ha2 := cwDist_add_cwDist_of_le (by omega : cwDist (φ z0) (φ (swapSeg t j)) ≤
        cwDist (φ z0) (φ (swapSeg t i)))
      omega
    · have ha1 := cwDist_add_cwDist_of_le h21
      have ha2 := cwDist_add_cwDist_of_le (by omega : cwDist (φ z0) (φ (swapSeg t i)) ≤
        cwDist (φ z0) (φ (swapSeg t j)))
      omega
  have hφ'_out : ∀ i : Fin m, i.val = 0 ∨ t.val ≤ i.val → φ' i = φ i := by
    rintro i (hi0 | hit)
    · have : i = z0 := Fin.ext hi0; subst this; exact hφ'_0
    · rcases eq_or_lt_of_le hit with heq | hgt
      · have : i = t := Fin.ext heq.symm; subst this; exact hφ'_t
      · exact ite_eq_right_iff.mpr (fun hle ↦ by omega)
  ext l
  change l ∈ (⟨⟨φ', hφ'_cw.1⟩, Or.inl hφ'_cw⟩ : CGGCopy (reflectAlongEdge G t) n).edgeFinset.image
    edgeCyclicLen ↔
    l ∈ (⟨⟨φ, hφ.1⟩, Or.inl hφ⟩ : CGGCopy G n).edgeFinset.image edgeCyclicLen
  simp only [Finset.mem_image, CGGCopy.mem_edgeFinset]
  constructor
  · rintro ⟨e, ⟨i, j, hadj, rfl⟩, rfl⟩
    rw [reflectAlongEdge_adj_of_not_cross hnc] at hadj
    split_ifs at hadj with hle
    · exact ⟨s(φ (swapSeg t i), φ (swapSeg t j)), ⟨swapSeg t i, swapSeg t j, hadj, rfl⟩,
        (hlen_le i j hle.1 hle.2).symm⟩
    · rcases (not_cyclicCrosses_zero_iff t i j).mp (hnc i j hadj) with hle' | hge'
      · exact False.elim (hle hle')
      · refine ⟨s(φ i, φ j), ⟨i, j, hadj, rfl⟩, ?_⟩
        change cyclicLen (φ i) (φ j) = cyclicLen (φ' i) (φ' j)
        rw [hφ'_out i hge'.1, hφ'_out j hge'.2]
  · rintro ⟨e, ⟨i, j, hadj, rfl⟩, rfl⟩
    rcases (not_cyclicCrosses_zero_iff t i j).mp (hnc i j hadj) with hle | hge
    · have hsw_le : (swapSeg t i).val ≤ t.val ∧ (swapSeg t j).val ≤ t.val := by
        rw [swapSeg_of_le hle.1, swapSeg_of_le hle.2]; dsimp only; omega
      refine ⟨s(φ' (swapSeg t i), φ' (swapSeg t j)), ⟨swapSeg t i, swapSeg t j, ?_, rfl⟩, ?_⟩
      · rw [reflectAlongEdge_adj_of_not_cross hnc,
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hsw_le)), swapSeg_swapSeg, swapSeg_swapSeg]
        exact hadj
      · change cyclicLen (φ' (swapSeg t i)) (φ' (swapSeg t j)) = cyclicLen (φ i) (φ j)
        rw [hlen_le _ _ hsw_le.1 hsw_le.2, swapSeg_swapSeg, swapSeg_swapSeg]
    · refine ⟨s(φ' i, φ' j), ⟨i, j, ?_, rfl⟩, ?_⟩
      · rw [reflectAlongEdge_adj_iff]; exact Or.inr ⟨hge.1, hge.2, hadj⟩
      · change cyclicLen (φ' i) (φ' j) = cyclicLen (φ i) (φ j)
        rw [hφ'_out i hge.1, hφ'_out j hge.2]

/-- **Repaired Lemma 9** (`lem:reflection`): If `G` is strongly packable and no edge of `G`
crosses the reflection chord `{0, t}`, then `reflectAlongEdge G t` is strongly packable. -/
theorem IsStronglyPackable.reflectAlongEdge {m : ℕ} {G : SimpleGraph (Fin m)} (t : Fin m)
    (h : IsStronglyPackable G) (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) :
    IsStronglyPackable (reflectAlongEdge G t) := by
  rcases h with ⟨hG, S, hS, ht⟩
  have hcount := cggEdgeCount_reflectAlongEdge G t hnc
  refine ⟨by rw [hcount]; exact hG, S, fun n ↦ ?_, by simpa [hcount] using ht⟩
  refine ⟨(hS n).1, fun A hA ↦ by rw [hcount]; exact (hS n).2.1 A hA, (hS n).2.2.1, fun A hA ↦ ?_⟩
  rcases (hS n).2.2.2 A hA with ⟨c, rfl⟩
  rcases c.cyclicMono with hcw | hccw
  · obtain ⟨c', hc'⟩ := exists_reflect_cggCopy_of_isCyclicCw t hnc c.emb hcw
    exact ⟨c', by simpa using hc'⟩
  · obtain ⟨c', hc'⟩ := exists_reflect_cggCopy_of_isCyclicCw t hnc c.reflect.emb
      ((isCyclicCw_finReflect_comp_iff c.emb).mpr hccw)
    exact ⟨c', hc'.trans (CGGCopy.lengthSet_reflect c)⟩

end ReflectionLemma

/-! ### Helper Infrastructure for Explicit Length-Set Packings -/

section LengthSetFamilyHelpers

private lemma tendsto_stronglyPackable_of_linear_card (e M α C : ℕ)
    (he : 0 < e) (hM : 0 < M) (hMe : M = 2 * α * e) (S : ℕ → Finset (Finset ℕ))
    (hsub : ∀ n : ℕ, ∀ A ∈ S n, A ⊆ Finset.Icc 1 (n / 2))
    (hcard : ∀ n : ℕ, ∀ A ∈ S n, A.card = e)
    (hdisj : ∀ n : ℕ, (S n : Set (Finset ℕ)).PairwiseDisjoint id)
    (hlo : ∀ n : ℕ, M * (C + 1) ≤ n → α * (n / M - C) ≤ (S n).card) :
    Tendsto (fun n : ℕ ↦ (((S n).card * e : ℕ) : ℝ) / ((n : ℝ) / 2)) atTop (nhds 1) := by
  classical
  let ratio : ℕ → ℝ := fun n ↦ (((S n).card * e : ℕ) : ℝ) / ((n : ℝ) / 2)
  let lower : ℕ → ℝ := fun n ↦ 1 - (2 * (α : ℝ) * (e : ℝ) * ((C : ℝ) + 1)) / (n : ℝ)
  have h_lower : Tendsto lower atTop (nhds 1) := by
    have h0 := tendsto_const_div_nat_atTop (2 * (α : ℝ) * (e : ℝ) * ((C : ℝ) + 1)) (by positivity)
    simpa [lower, sub_zero] using tendsto_const_nhds.sub h0
  have h_le : ∀ᶠ n in atTop, lower n ≤ ratio n := by
    filter_upwards [eventually_ge_atTop (M * (C + 1))] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ M := hM; have : 1 ≤ C + 1 := by omega
      have : 1 ≤ n := by nlinarith
      positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiv_ge : (n : ℝ) / (M : ℝ) - 1 ≤ ((n / M : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod' n M; have hrem := Nat.mod_lt n hM
      have h1 : (n : ℝ) < (((n / M : ℕ) : ℝ) + 1) * (M : ℝ) :=
        by exact_mod_cast (by nlinarith : n < (n / M + 1) * M)
      rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]; linarith
    have hsub_le : C ≤ n / M :=
      Nat.le_trans (Nat.le_succ C)
        ((Nat.le_div_iff_mul_le hM).mpr (by linarith [hn] : (C + 1) * M ≤ n))
    have hcard_real : (α : ℝ) * (((n / M : ℕ) : ℝ) - (C : ℝ)) ≤ ((S n).card : ℝ) := by
      have h1 : ((α * (n / M - C) : ℕ) : ℝ) ≤ ((S n).card : ℝ) := by exact_mod_cast hlo n hn
      rwa [Nat.cast_mul, Nat.cast_sub hsub_le] at h1
    have hMe_real : (M : ℝ) = 2 * (α : ℝ) * (e : ℝ) := by exact_mod_cast hMe
    have hα_pos : (0 : ℝ) < (α : ℝ) := by
      have : 0 < α := by_contra fun h0 ↦ by nlinarith
      positivity
    have h2 : (α : ℝ) * ((n : ℝ) / (M : ℝ) - ((C : ℝ) + 1)) ≤ ((S n).card : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (e : ℝ))
    dsimp [lower, ratio]; rw [Nat.cast_mul, le_div_iff₀ (by positivity)]
    have h4 : (α : ℝ) * ((n : ℝ) / (M : ℝ) - ((C : ℝ) + 1)) * (e : ℝ) =
        (n : ℝ) / 2 - (α : ℝ) * (e : ℝ) * ((C : ℝ) + 1) := by rw [hMe_real]; field_simp
    have hmul : (1 - 2 * (α : ℝ) * (e : ℝ) * ((C : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / 2) =
        (n : ℝ) / 2 - (α : ℝ) * (e : ℝ) * ((C : ℝ) + 1) := by field_simp
    linarith
  have h_ge : ∀ᶠ n in atTop, ratio n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbi_card : ((S n).biUnion id).card = (S n).card * e := by
      rw [Finset.card_biUnion (fun _ hA₁ _ hA₂ hne ↦ hdisj n hA₁ hA₂ hne)]
      dsimp only [id]; rw [Finset.sum_congr rfl (fun A hA ↦ hcard n A hA)]; simp
    have hmul_le : (S n).card * e ≤ n / 2 :=
      hbi_card ▸ le_trans (Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩; exact hsub n A hA hxA) (by simp)
    dsimp [ratio]; rw [div_le_one (by linarith)]
    have h1 : (((S n).card * e : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hmul_le
    have hdiv : ((n / 2 * 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
    push_cast at hdiv; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds h_le h_ge

/-- Build an `IsStronglyPackable G` witness from two disjoint families of realized length sets
whose total size is at least `α * (n / M - C)` where `M = 2 * α * cggEdgeCount G`. -/
lemma isStronglyPackable_of_two_families {m : ℕ} {G : SimpleGraph (Fin m)} {ι₁ ι₂ : Type*}
    (e M α C : ℕ) (hG : cggEdgeCount G = e) (he : 0 < e) (hM : 0 < M) (hMe : M = 2 * α * e)
    (D₁ : ℕ → Finset ι₁) (F₁ : ℕ → ι₁ → Finset ℕ)
    (D₂ : ℕ → Finset ι₂) (F₂ : ℕ → ι₂ → Finset ℕ)
    (h1 : ∀ n, M * (C + 1) ≤ n → ∀ i ∈ D₁ n,
      (∃ c : CGGCopy G n, c.lengthSet = F₁ n i) ∧ (F₁ n i).card = e)
    (h2 : ∀ n, M * (C + 1) ≤ n → ∀ j ∈ D₂ n,
      (∃ c : CGGCopy G n, c.lengthSet = F₂ n j) ∧ (F₂ n j).card = e)
    (hd1 : ∀ n, M * (C + 1) ≤ n → (D₁ n : Set ι₁).PairwiseDisjoint (F₁ n))
    (hd2 : ∀ n, M * (C + 1) ≤ n → (D₂ n : Set ι₂).PairwiseDisjoint (F₂ n))
    (hd12 : ∀ n, M * (C + 1) ≤ n → ∀ i ∈ D₁ n, ∀ j ∈ D₂ n, Disjoint (F₁ n i) (F₂ n j))
    (hcard_tot : ∀ n, M * (C + 1) ≤ n → α * (n / M - C) ≤ (D₁ n).card + (D₂ n).card) :
    IsStronglyPackable G := by
  classical
  let S : ℕ → Finset (Finset ℕ) := fun n ↦
    if M * (C + 1) ≤ n then (D₁ n).image (F₁ n) ∪ (D₂ n).image (F₂ n) else ∅
  have hprops : ∀ n : ℕ, ∀ A ∈ S n,
      A ⊆ Finset.Icc 1 (n / 2) ∧ A.card = e ∧ ∃ c : CGGCopy G n, c.lengthSet = A := by
    intro n A hA; dsimp only [S] at hA; split_ifs at hA with hn
    · rcases Finset.mem_union.mp hA with hA1 | hA2
      · rcases Finset.mem_image.mp hA1 with ⟨i, hi, rfl⟩
        obtain ⟨⟨c, hc⟩, hcd⟩ := h1 n hn i hi; exact ⟨hc ▸ c.lengthSet_subset_Icc, hcd, c, hc⟩
      · rcases Finset.mem_image.mp hA2 with ⟨j, hj, rfl⟩
        obtain ⟨⟨c, hc⟩, hcd⟩ := h2 n hn j hj; exact ⟨hc ▸ c.lengthSet_subset_Icc, hcd, c, hc⟩
    · simp at hA
  have hdisj : ∀ n : ℕ, (S n : Set (Finset ℕ)).PairwiseDisjoint id := fun n A hA B hB hne ↦ by
    dsimp only [S] at hA hB; split_ifs at hA hB with hn
    · rcases Finset.mem_union.mp hA with hA1 | hA2 <;> rcases Finset.mem_union.mp hB with hB1 | hB2
      · rcases Finset.mem_image.mp hA1 with ⟨_, hi₁, rfl⟩
        rcases Finset.mem_image.mp hB1 with ⟨_, hi₂, rfl⟩
        exact hd1 n hn hi₁ hi₂ (fun hi ↦ hne (congrArg _ hi))
      · rcases Finset.mem_image.mp hA1 with ⟨_, hi, rfl⟩
        rcases Finset.mem_image.mp hB2 with ⟨_, hj, rfl⟩
        exact hd12 n hn _ hi _ hj
      · rcases Finset.mem_image.mp hA2 with ⟨_, hj, rfl⟩
        rcases Finset.mem_image.mp hB1 with ⟨_, hi, rfl⟩
        exact (hd12 n hn _ hi _ hj).symm
      · rcases Finset.mem_image.mp hA2 with ⟨_, hj₁, rfl⟩
        rcases Finset.mem_image.mp hB2 with ⟨_, hj₂, rfl⟩
        exact hd2 n hn hj₁ hj₂ (fun hj ↦ hne (congrArg _ hj))
    · simp at hA
  have ht : Tendsto (fun n : ℕ ↦ (((S n).card * e : ℕ) : ℝ) / ((n : ℝ) / 2)) atTop (nhds 1) := by
    refine tendsto_stronglyPackable_of_linear_card e M α C he hM hMe S
      (fun n A hA ↦ (hprops n A hA).1) (fun n A hA ↦ (hprops n A hA).2.1) hdisj fun n hn ↦ ?_
    have hinj1 : Set.InjOn (F₁ n) (D₁ n : Set ι₁) := fun _ hi₁ i₂ hi₂ heq ↦ by
      by_contra hne; have hd : Disjoint (F₁ n _) (F₁ n i₂) := hd1 n hn hi₁ hi₂ hne
      have hnil : F₁ n i₂ = ⊥ := disjoint_self.mp (heq ▸ hd)
      have hc := (h1 n hn i₂ hi₂).2; rw [hnil] at hc; simp at hc; omega
    have hinj2 : Set.InjOn (F₂ n) (D₂ n : Set ι₂) := fun _ hj₁ j₂ hj₂ heq ↦ by
      by_contra hne; have hd : Disjoint (F₂ n _) (F₂ n j₂) := hd2 n hn hj₁ hj₂ hne
      have hnil : F₂ n j₂ = ⊥ := disjoint_self.mp (heq ▸ hd)
      have hc := (h2 n hn j₂ hj₂).2; rw [hnil] at hc; simp at hc; omega
    have hdisj_img : Disjoint ((D₁ n).image (F₁ n)) ((D₂ n).image (F₂ n)) := by
      rw [Finset.disjoint_left]; intro _ hA1 hA2
      rcases Finset.mem_image.mp hA1 with ⟨_, hi, rfl⟩
      rcases Finset.mem_image.mp hA2 with ⟨j, hj, heq⟩
      have hd := hd12 n hn _ hi j hj
      have hnil : F₂ n j = ⊥ := disjoint_self.mp (heq ▸ hd)
      have hc := (h2 n hn j hj).2; rw [hnil] at hc; simp at hc; omega
    dsimp only [S]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hn)),
      Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
    exact hcard_tot n hn
  refine ⟨by rw [hG]; exact he, S, fun n ↦ ⟨fun A hA ↦ (hprops n A hA).1,
    fun A hA ↦ by rw [hG]; exact (hprops n A hA).2.1, hdisj n,
    fun A hA ↦ (hprops n A hA).2.2⟩, by simpa [hG] using ht⟩

/-- Cyclic length between `a ≤ b` in `Fin n` when `b - a ≤ n / 2`. -/
lemma cyclicLen_of_sub_le_half {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : a ≤ b ∧ b - a ≤ n / 2) : cyclicLen (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ = b - a := by
  by_cases hlt : a < b
  · change min (cwDist (⟨a, ha⟩ : Fin n) ⟨b, hb⟩) (cwDist (⟨b, hb⟩ : Fin n) ⟨a, ha⟩) = b - a
    rw [cwDist_of_le (by dsimp only; exact h.1), cwDist_of_gt (by dsimp only; exact hlt)]
    dsimp only; omega
  · have heq : a = b := by omega
    subst heq; simp

/-- Cyclic length between `a ≤ b` in `Fin n` when `n - (b - a) ≤ n / 2`. -/
lemma cyclicLen_of_sub_gt_half {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : a ≤ b ∧ n - (b - a) ≤ n / 2) : cyclicLen (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ = n - (b - a) := by
  by_cases hlt : a < b
  · change min (cwDist (⟨a, ha⟩ : Fin n) ⟨b, hb⟩) (cwDist (⟨b, hb⟩ : Fin n) ⟨a, ha⟩) = n - (b - a)
    rw [cwDist_of_le (by dsimp only; exact h.1), cwDist_of_gt (by dsimp only; exact hlt)]
    dsimp only; omega
  · omega

/-- A strictly increasing vertex placement `Fin m → ℕ` below `n` is clockwise cyclic in `Fin n`. -/
lemma isCyclicCw_of_strictMono {m n : ℕ} {v : Fin m → ℕ}
    (hm : StrictMono v) (hlt : ∀ i, v i < n) : IsCyclicCw (fun i ↦ (⟨v i, hlt i⟩ : Fin n)) :=
  StrictMono.isCyclicCw (fun _ _ hab ↦ Fin.lt_def.mpr (hm hab))

/-- Pre-composing a clockwise cyclic map with `finShift k` remains clockwise cyclic. -/
lemma isCyclicCw_comp_finShift {m n : ℕ} (k : ℕ) {f : Fin m → Fin n}
    (hf : IsCyclicCw f) : IsCyclicCw (fun i ↦ f (finShift k i)) :=
  ⟨hf.1.comp (finShift_injective k), fun _ _ _ h ↦
    hf.2 _ _ _ ⟨by simpa [cwDist_finShift] using h.1, by simpa [cwDist_finShift] using h.2⟩⟩

/-- Construct a `CGGCopy G n` with prescribed length set `S` from an explicit edge list `E`
and matching cyclic lengths `L`. -/
lemma exists_cggCopy_of_list {m n : ℕ} (G : SimpleGraph (Fin m))
    {E : List (Fin m × Fin m)}
    (hadj : ∀ u v : Fin m, G.Adj u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E)
    (v : Fin m → ℕ) (hv_lt : ∀ i, v i < n)
    (hcw : IsCyclicCw (fun i ↦ (⟨v i, hv_lt i⟩ : Fin n)))
    (L : List ℕ) (S : Finset ℕ) (hS : S = L.toFinset) (hnodup : L.Nodup)
    (hmatch : List.Forall₂
      (fun p x ↦ cyclicLen (⟨v p.1, hv_lt p.1⟩ : Fin n) ⟨v p.2, hv_lt p.2⟩ = x) E L) :
    (∃ c : CGGCopy G n, c.lengthSet = S) ∧ S.card = L.length := by
  classical
  let f : Fin m → Fin n := fun i ↦ ⟨v i, hv_lt i⟩
  let c : CGGCopy G n := ⟨⟨f, hcw.1⟩, Or.inl hcw⟩
  have hmem : ∀ l : ℕ, l ∈ L ↔ ∃ p ∈ E, cyclicLen (f p.1) (f p.2) = l := by
    clear hadj hS hnodup
    induction hmatch with
    | nil => simp
    | cons h _ ih => simp [ih, eq_comm, f, h]
  have hset : c.lengthSet = L.toFinset := by
    ext l
    change l ∈ c.edgeFinset.image edgeCyclicLen ↔ l ∈ L.toFinset
    simp only [Finset.mem_image, CGGCopy.mem_edgeFinset, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      rcases (hadj a b).mp hab with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, cyclicLen_comm _ _⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      exact ⟨s(f a, f b), ⟨a, b, (hadj a b).mpr (Or.inl hp), rfl⟩, rfl⟩
  exact ⟨⟨c, hset.trans hS.symm⟩, by rw [hS, List.toFinset_card_of_nodup hnodup]⟩

/-- A function `Fin k → ℕ` with `v i < v (i + 1)` for all `i + 1 < k` is strictly monotone. -/
lemma strictMono_fin {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ i (hi : i + 1 < k), v ⟨i, by omega⟩ < v ⟨i + 1, hi⟩) : StrictMono v := by
  have hstep : ∀ d a (ha : a + d < k), d ≠ 0 → v ⟨a, by omega⟩ < v ⟨a + d, ha⟩ := by
    intro d; induction d with
    | zero => intro _ _ h0; exact absurd rfl h0
    | succ d ih =>
      intro a ha _; by_cases hd0 : d = 0
      · subst hd0; simpa using h a ha
      · exact lt_trans (ih a (by omega) hd0) (h (a + d) (by omega))
  intro a b hab
  have hd : a.val + (b.val - a.val) < k := by omega
  have heq : (⟨a.val + (b.val - a.val), hd⟩ : Fin k) = b := Fin.ext (by dsimp only; omega)
  exact heq ▸ hstep (b.val - a.val) a.val hd (by omega)

end LengthSetFamilyHelpers

/-! ### Section 4.2 (part 1): Strong Packability of `C_4` -/

section CycleFourStrong

/-- Adjacency relation on `Fin k` defined by an undirected edge list `E`. -/
def AdjOfList {k : ℕ} (E : List (Fin k × Fin k)) (u v : Fin k) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

/-- Unfolding lemma for `AdjOfList`. -/
@[simp] theorem adjOfList_iff {k : ℕ} (E : List (Fin k × Fin k)) (u v : Fin k) :
    AdjOfList E u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E := Iff.rfl

private lemma adj_convexCycle4_iff (u v : Fin 4) :
    (convexCycle 4).Adj u v ↔ AdjOfList [(0, 1), (1, 2), (2, 3), (3, 0)] u v := by
  simp only [AdjOfList, convexCycle_adj_iff, isExtremalPair_iff]; revert u v; decide

private def c4EvenV (n m j : ℕ) : Fin 4 → ℕ
  | 0 => 0
  | 1 => n / 2 - (4 * j + 2 * m) - 1
  | 2 => n / 2 - 1
  | 3 => 2 * (n / 2) - (4 * j + 2 * m) - 1

private def c4EvenSet (n m j : ℕ) : Finset ℕ :=
  {n / 2 - (4 * j + 2 * m) - 1, 4 * j + 2 * m, n / 2 - (4 * j + 2 * m), 4 * j + 2 * m + 1}

private lemma nodup_four {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a, b, c, d] : List ℕ).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩

private lemma c4Even_props {n m j : ℕ} (hr : n % 2 = 0) (hm : m = 0 ∨ m = 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 16 - 3) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4EvenSet n m j) ∧
      (c4EvenSet n m j).card = 4 := by
  have h16 := Nat.mul_div_le n 16; have h16_pos : 4 ≤ n / 16 := by omega
  have h2 := Nat.div_add_mod n 2
  have hv_mono : StrictMono (c4EvenV n m j) := strictMono_fin (fun i hi ↦ by
    rcases hm with rfl | rfl <;> rcases i with _ | _ | _ | _ <;> (try omega) <;>
      (simp only [c4EvenV]; omega))
  have hv_lt : ∀ i, c4EvenV n m j i < n := fun i ↦ by
    rcases hm with rfl | rfl <;> fin_cases i <;> (simp only [c4EvenV]; omega)
  refine exists_cggCopy_of_list _ adj_convexCycle4_iff (c4EvenV n m j) hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt)
    [n / 2 - (4 * j + 2 * m) - 1, 4 * j + 2 * m, n / 2 - (4 * j + 2 * m), 4 * j + 2 * m + 1]
    (c4EvenSet n m j) (by dsimp only [c4EvenSet]; ext u; simp)
    (by
      rcases hm with rfl | rfl <;>
        exact nodup_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · rcases hm with rfl | rfl <;>
      (simp only [c4EvenV];
       rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega)
  · rcases hm with rfl | rfl <;>
      (simp only [c4EvenV];
       rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega)
  · rcases hm with rfl | rfl <;>
      (simp only [c4EvenV];
       rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega)
  · rcases hm with rfl | rfl <;>
      (simp only [c4EvenV];
       rw [cyclicLen_comm, cyclicLen_of_sub_gt_half (by omega) (by omega) ⟨by omega, by omega⟩];
       omega)

private def c4Odd0V (n j : ℕ) : Fin 4 → ℕ
  | 0 => 0
  | 1 => n / 2 - 4 * j
  | 2 => n / 2 - 1
  | 3 => 2 * (n / 2) - 4 * j

private def c4Odd0Set (n j : ℕ) : Finset ℕ :=
  {n / 2 - 4 * j, 4 * j - 1, n / 2 - 4 * j + 1, 4 * j + 1}

private def c4Odd1Set (n j : ℕ) : Finset ℕ :=
  let q := n / 64
  let r₂ := n / 2 - 32 * q
  let c₀ := (n / 2 + 2) % 4
  {4 * j, 8 * q + 4 * j, 28 * q - 4 * j + c₀, 28 * q - 4 * j + 2 * r₂ + 1 - c₀}

private def c4Odd2ASet (n j : ℕ) : Finset ℕ :=
  let q := n / 64
  let r₂ := n / 2 - 32 * q
  let c₀ := (n / 2 + 2) % 4
  {4 * j + 2, 16 * q - 4 * j + 2, 16 * q + 4 * j + c₀, 32 * q - 4 * j + 2 * r₂ - 3 - c₀}

private def c4Odd2BSet (n j : ℕ) : Finset ℕ :=
  let q := n / 64
  let r₂ := n / 2 - 32 * q
  let d₀ := (n / 2 + 3) % 4
  {4 * q + 4 * j + 2, 12 * q - 4 * j + 2, 16 * q + 4 * j + d₀, 32 * q - 4 * j + 2 * r₂ - 3 - d₀}

private lemma c4Odd0_props {n j : ℕ} (hr : n % 2 = 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n / 16 - 3) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4Odd0Set n j) ∧
      (c4Odd0Set n j).card = 4 := by
  have h16 := Nat.mul_div_le n 16; have h16_pos : 4 ≤ n / 16 := by omega
  have h2 := Nat.div_add_mod n 2
  have hv_mono : StrictMono (c4Odd0V n j) := strictMono_fin (fun i hi ↦ by
    rcases i with _ | _ | _ | _ <;> (try omega) <;> (simp only [c4Odd0V]; omega))
  have hv_lt : ∀ i, c4Odd0V n j i < n := fun i ↦ by
    fin_cases i <;> (simp only [c4Odd0V]; omega)
  refine exists_cggCopy_of_list _ adj_convexCycle4_iff (c4Odd0V n j) hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt)
    [n / 2 - 4 * j, 4 * j - 1, n / 2 - 4 * j + 1, 4 * j + 1]
    (c4Odd0Set n j) (by dsimp only [c4Odd0Set]; ext u; simp)
    (nodup_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · simp only [c4Odd0V]
    rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · simp only [c4Odd0V]
    rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · simp only [c4Odd0V]
    rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · simp only [c4Odd0V]
    rw [cyclicLen_comm, cyclicLen_of_sub_gt_half (by omega) (by omega) ⟨by omega, by omega⟩];
    omega

private lemma c4_copy_of_sum_eq_n {n a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha2 : a ≤ n / 2) (hb2 : b ≤ n / 2) (hc2 : c ≤ n / 2) (hd2 : d ≤ n / 2)
    (hsum : a + b + c + d = n) (hnd : [a, b, c, d].Nodup) :
    (∃ cp : CGGCopy (convexCycle 4) n, cp.lengthSet = ({a, b, c, d} : Finset ℕ)) ∧
      ({a, b, c, d} : Finset ℕ).card = 4 := by
  have h2 := Nat.div_add_mod n 2
  let v : Fin 4 → ℕ
    | 0 => 0
    | 1 => a
    | 2 => a + b
    | 3 => a + b + c
  have hv_mono : StrictMono v := strictMono_fin (fun i hi ↦ by
    rcases i with _ | _ | _ | _ <;> (try omega) <;> (dsimp only [v]; omega))
  have hv_lt : ∀ i, v i < n := fun i ↦ by fin_cases i <;> (dsimp only [v]; omega)
  refine exists_cggCopy_of_list _ adj_convexCycle4_iff v hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt) [a, b, c, d] {a, b, c, d}
    (by ext u; simp) hnd (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · dsimp only [v]; rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · dsimp only [v]; rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · dsimp only [v]; rw [cyclicLen_of_sub_le_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega
  · dsimp only [v]
    rw [cyclicLen_comm, cyclicLen_of_sub_gt_half (by omega) (by omega) ⟨by omega, by omega⟩]; omega

private lemma c4_odd_rem_eq {n : ℕ} (hr : n % 2 = 1) :
    n / 2 - 32 * (n / 64) ≤ 31 ∧
    n / 2 = 32 * (n / 64) + (n / 2 - 32 * (n / 64)) ∧
    n = 64 * (n / 64) + 2 * (n / 2 - 32 * (n / 64)) + 1 := by
  have h64 := Nat.div_add_mod n 64
  have h2 := Nat.div_add_mod n 2
  have hm64 := Nat.mod_lt n (by decide : 0 < 64)
  omega

private lemma c4Odd1_props {n j : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ 2 * (n / 64) - 20) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4Odd1Set n j) ∧
      (c4Odd1Set n j).card = 4 := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd1Set]
  set q := n / 64; set r₂ := n / 2 - 32 * q; set c₀ := (n / 2 + 2) % 4
  have hc0_lt : c₀ < 4 := Nat.mod_lt _ (by decide)
  have hnd : [4 * j, 8 * q + 4 * j, 28 * q - 4 * j + c₀,
      28 * q - 4 * j + 2 * r₂ + 1 - c₀].Nodup :=
    nodup_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact c4_copy_of_sum_eq_n (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hnd

private lemma c4Odd2A_props {n j : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ n / 64 - 20) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4Odd2ASet n j) ∧
      (c4Odd2ASet n j).card = 4 := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd2ASet]
  set q := n / 64; set r₂ := n / 2 - 32 * q; set c₀ := (n / 2 + 2) % 4
  have hc0_lt : c₀ < 4 := Nat.mod_lt _ (by decide)
  have hnd : [4 * j + 2, 16 * q - 4 * j + 2, 16 * q + 4 * j + c₀,
      32 * q - 4 * j + 2 * r₂ - 3 - c₀].Nodup :=
    nodup_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact c4_copy_of_sum_eq_n (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hnd

private lemma c4Odd2B_props {n j : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ n / 64 - 20) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4Odd2BSet n j) ∧
      (c4Odd2BSet n j).card = 4 := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd2BSet]
  set q := n / 64; set r₂ := n / 2 - 32 * q; set d₀ := (n / 2 + 3) % 4
  have hd0_lt : d₀ < 4 := Nat.mod_lt _ (by decide)
  have hnd : [4 * q + 4 * j + 2, 12 * q - 4 * j + 2, 16 * q + 4 * j + d₀,
      32 * q - 4 * j + 2 * r₂ - 3 - d₀].Nodup :=
    nodup_four (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact c4_copy_of_sum_eq_n (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hnd

private lemma mem_c4Odd0Set_bounds {n j u : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 16 - 3) (hu : u ∈ c4Odd0Set n j) :
    (u ≤ 16 * (n / 64) + 1 ∧ u % 2 = 1) ∨
    (16 * (n / 64) + 8 ≤ u ∧ (u % 4 = (n / 2) % 4 ∨ u % 4 = (n / 2 + 1) % 4)) := by
  have h64 := Nat.div_add_mod n 64
  have h16 := Nat.div_add_mod n 16
  have h2 := Nat.div_add_mod n 2
  have hm64 := Nat.mod_lt n (by decide : 0 < 64)
  have hm16 := Nat.mod_lt n (by decide : 0 < 16)
  have h_lo : 16 * (n / 64) + 8 ≤ n / 2 - 4 * j := by
    by_cases hr16 : n % 64 < 16 <;> omega
  dsimp only [c4Odd0Set] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨h_lo, Or.inl (by omega)⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  · exact Or.inl ⟨by omega, by omega⟩

private lemma mem_c4Odd1Set_bounds {n j u : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ 2 * (n / 64) - 20) (hu : u ∈ c4Odd1Set n j) :
    (u < 16 * (n / 64) ∧ u % 4 = 0) ∨
    (20 * (n / 64) < u ∧ u < 28 * (n / 64) ∧
      (u % 4 = (n / 2 + 2) % 4 ∨ u % 4 = (n / 2 + 3) % 4)) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd1Set] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩

private lemma mem_c4Odd2ASet_bounds {n j u : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ n / 64 - 20) (hu : u ∈ c4Odd2ASet n j) :
    ((u < 4 * (n / 64) ∨ (12 * (n / 64) < u ∧ u < 16 * (n / 64))) ∧ u % 4 = 2) ∨
    (16 * (n / 64) + 16 < u ∧ u < 20 * (n / 64) ∧ u % 4 = (n / 2 + 2) % 4) ∨
    (28 * (n / 64) < u ∧ u < 32 * (n / 64) ∧ u % 4 = (n / 2 + 3) % 4) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd2ASet] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl (by omega), by omega⟩
  · exact Or.inl ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

private lemma mem_c4Odd2BSet_bounds {n j u : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj1 : 20 ≤ j) (hj2 : j ≤ n / 64 - 20) (hu : u ∈ c4Odd2BSet n j) :
    ((4 * (n / 64) < u ∧ u < 12 * (n / 64)) ∧ u % 4 = 2) ∨
    (16 * (n / 64) + 16 < u ∧ u < 20 * (n / 64) ∧ u % 4 = (n / 2 + 3) % 4) ∨
    (28 * (n / 64) < u ∧ u < 32 * (n / 64) ∧ u % 4 = (n / 2 + 2) % 4) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  dsimp only [c4Odd2BSet] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨by omega, by omega⟩, by omega⟩
  · exact Or.inl ⟨⟨by omega, by omega⟩, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

private lemma c4EvenSet_disj {n m₁ j₁ m₂ j₂ : ℕ}
    (hm₁ : m₁ = 0 ∨ m₁ = 1) (hm₂ : m₂ = 0 ∨ m₂ = 1)
    (hj₁a : 1 ≤ j₁) (hj₁b : j₁ ≤ n / 16 - 3)
    (hj₂a : 1 ≤ j₂) (hj₂b : j₂ ≤ n / 16 - 3)
    (hne : (m₁, j₁) ≠ (m₂, j₂)) :
    Disjoint (c4EvenSet n m₁ j₁) (c4EvenSet n m₂ j₂) := by
  rw [Finset.disjoint_left]
  have h16 := Nat.div_add_mod n 16
  have h2 := Nat.div_add_mod n 2
  have hk_ne : 2 * j₁ + m₁ ≠ 2 * j₂ + m₂ := by
    intro h; apply hne; ext <;> omega
  intro u hu₁ hu₂
  dsimp only [c4EvenSet] at hu₁ hu₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with h | h | h | h <;> omega

private lemma c4Odd00_disj {n j₁ j₂ : ℕ}
    (hj₁b : j₁ ≤ n / 16 - 3) (hj₂b : j₂ ≤ n / 16 - 3) (hne : j₁ ≠ j₂) :
    Disjoint (c4Odd0Set n j₁) (c4Odd0Set n j₂) := by
  rw [Finset.disjoint_left]
  have h16 := Nat.div_add_mod n 16; have h2 := Nat.div_add_mod n 2
  have := Nat.sub_add_cancel (by omega : 4 * j₁ ≤ n / 2)
  have := Nat.sub_add_cancel (by omega : 4 * j₂ ≤ n / 2)
  intro u hu₁ hu₂
  dsimp only [c4Odd0Set] at hu₁ hu₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with h | h | h | h <;> omega

private lemma c4Odd11_disj {n j₁ j₂ : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj₁a : 20 ≤ j₁) (hj₁b : j₁ ≤ 2 * (n / 64) - 20)
    (hj₂a : 20 ≤ j₂) (hj₂b : j₂ ≤ 2 * (n / 64) - 20) (hne : j₁ ≠ j₂) :
    Disjoint (c4Odd1Set n j₁) (c4Odd1Set n j₂) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  dsimp only [c4Odd1Set] at hu₁ hu₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with h | h | h | h <;> omega

private lemma c4Odd2A2A_disj {n j₁ j₂ : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj₁a : 20 ≤ j₁) (hj₁b : j₁ ≤ n / 64 - 20)
    (hj₂a : 20 ≤ j₂) (hj₂b : j₂ ≤ n / 64 - 20) (hne : j₁ ≠ j₂) :
    Disjoint (c4Odd2ASet n j₁) (c4Odd2ASet n j₂) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  dsimp only [c4Odd2ASet] at hu₁ hu₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with h | h | h | h <;> omega

private lemma c4Odd2B2B_disj {n j₁ j₂ : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    (hj₁a : 20 ≤ j₁) (hj₁b : j₁ ≤ n / 64 - 20)
    (hj₂a : 20 ≤ j₂) (hj₂b : j₂ ≤ n / 64 - 20) (hne : j₁ ≠ j₂) :
    Disjoint (c4Odd2BSet n j₁) (c4Odd2BSet n j₂) := by
  obtain ⟨hr2, hh, hn_eq⟩ := c4_odd_rem_eq hr
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  dsimp only [c4Odd2BSet] at hu₁ hu₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with h | h | h | h <;> omega

private def c4Range (n : ℕ) (k : Fin 4) : Finset ℕ :=
  if n % 2 = 0 then match k with
    | 0 => Finset.Icc 1 (n / 16 - 3)
    | 1 => Finset.Icc 1 (n / 16 - 3)
    | 2 => ∅
    | 3 => ∅
  else match k with
    | 0 => Finset.Icc 1 (n / 16 - 3)
    | 1 => Finset.Icc 20 (2 * (n / 64) - 20)
    | 2 => Finset.Icc 20 (n / 64 - 20)
    | 3 => Finset.Icc 20 (n / 64 - 20)

private def c4Dom (n : ℕ) : Finset (Fin 4 × ℕ) :=
  (Finset.univ : Finset (Fin 4)).biUnion
    (fun k ↦ (c4Range n k).map ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

private def c4Set (n : ℕ) (idx : Fin 4 × ℕ) : Finset ℕ :=
  if n % 2 = 0 then c4EvenSet n idx.1.val idx.2
  else match idx.1 with
    | 0 => c4Odd0Set n idx.2
    | 1 => c4Odd1Set n idx.2
    | 2 => c4Odd2ASet n idx.2
    | 3 => c4Odd2BSet n idx.2

private lemma c4Range_even {n : ℕ} (hr : n % 2 = 0) (k : Fin 4) :
    c4Range n k = match k with
      | 0 => Finset.Icc 1 (n / 16 - 3)
      | 1 => Finset.Icc 1 (n / 16 - 3)
      | 2 => ∅
      | 3 => ∅ := by
  dsimp only [c4Range]; exact ite_eq_left_iff.mpr (fun h0 ↦ absurd hr h0)

private lemma c4Range_odd {n : ℕ} (hr : n % 2 = 1) (k : Fin 4) :
    c4Range n k = match k with
      | 0 => Finset.Icc 1 (n / 16 - 3)
      | 1 => Finset.Icc 20 (2 * (n / 64) - 20)
      | 2 => Finset.Icc 20 (n / 64 - 20)
      | 3 => Finset.Icc 20 (n / 64 - 20) := by
  dsimp only [c4Range]; exact ite_eq_right_iff.mpr (fun h0 ↦ by omega)

private lemma c4Set_even {n : ℕ} (hr : n % 2 = 0) (k : Fin 4) (j : ℕ) :
    c4Set n (k, j) = c4EvenSet n k.val j := by
  dsimp only [c4Set]; exact ite_eq_left_iff.mpr (fun h0 ↦ absurd hr h0)

private lemma c4Set_odd {n : ℕ} (hr : n % 2 = 1) (k : Fin 4) (j : ℕ) :
    c4Set n (k, j) = match k with
      | 0 => c4Odd0Set n j
      | 1 => c4Odd1Set n j
      | 2 => c4Odd2ASet n j
      | 3 => c4Odd2BSet n j := by
  dsimp only [c4Set]; exact ite_eq_right_iff.mpr (fun h0 ↦ by omega)

private lemma mem_c4Dom_iff {n : ℕ} {k : Fin 4} {j : ℕ} :
    (k, j) ∈ c4Dom n ↔ j ∈ c4Range n k := by
  dsimp only [c4Dom]
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
  constructor
  · rintro ⟨k', j', hj', h⟩
    obtain ⟨hk, hj⟩ := Prod.mk.inj h
    subst hk; subst hj; exact hj'
  · intro hj; exact ⟨k, j, hj, rfl⟩

private lemma c4_copy_props {n : ℕ} (hn : 64 * (40 + 1) ≤ n) {idx : Fin 4 × ℕ}
    (hmj : idx ∈ c4Dom n) :
    (∃ c : CGGCopy (convexCycle 4) n, c.lengthSet = c4Set n idx) ∧
      (c4Set n idx).card = 4 := by
  rcases idx with ⟨k, j⟩
  rw [mem_c4Dom_iff] at hmj
  have hq : 41 ≤ n / 64 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hr | hr
  · rw [c4Range_even hr] at hmj
    rw [c4Set_even hr]
    fin_cases k
    · rw [Finset.mem_Icc] at hmj; exact c4Even_props hr (Or.inl rfl) hmj.1 hmj.2
    · rw [Finset.mem_Icc] at hmj; exact c4Even_props hr (Or.inr rfl) hmj.1 hmj.2
    · simp at hmj
    · simp at hmj
  · rw [c4Range_odd hr] at hmj
    rw [c4Set_odd hr]
    fin_cases k
    · rw [Finset.mem_Icc] at hmj; exact c4Odd0_props hr hmj.1 hmj.2
    · rw [Finset.mem_Icc] at hmj; exact c4Odd1_props hr hq hmj.1 hmj.2
    · rw [Finset.mem_Icc] at hmj; exact c4Odd2A_props hr hq hmj.1 hmj.2
    · rw [Finset.mem_Icc] at hmj; exact c4Odd2B_props hr hq hmj.1 hmj.2

private lemma c4_disj_odd {n : ℕ} (hr : n % 2 = 1) (hq : 41 ≤ n / 64)
    {k₁ k₂ : Fin 4} {j₁ j₂ : ℕ}
    (ha : j₁ ∈ c4Range n k₁) (hb : j₂ ∈ c4Range n k₂) (hne : (k₁, j₁) ≠ (k₂, j₂)) :
    Disjoint (c4Set n (k₁, j₁)) (c4Set n (k₂, j₂)) := by
  rw [c4Range_odd hr] at ha hb
  rw [c4Set_odd hr, c4Set_odd hr]
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp only at ha hb ⊢ <;> rw [Finset.mem_Icc] at ha hb
  · exact c4Odd00_disj ha.2 hb.2 (fun h ↦ hne (congrArg _ h))
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd0Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd1Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd0Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2ASet_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd0Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2BSet_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd1Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd0Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · exact c4Odd11_disj hr hq ha.1 ha.2 hb.1 hb.2 (fun h ↦ hne (congrArg _ h))
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd1Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2ASet_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd1Set_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2BSet_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2ASet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd0Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2ASet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd1Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · exact c4Odd2A2A_disj hr hq ha.1 ha.2 hb.1 hb.2 (fun h ↦ hne (congrArg _ h))
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2ASet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2BSet_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2BSet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd0Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2BSet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd1Set_bounds hr hq hb.1 hb.2 hu₂; omega
  · rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := mem_c4Odd2BSet_bounds hr hq ha.1 ha.2 hu₁
    have h2 := mem_c4Odd2ASet_bounds hr hq hb.1 hb.2 hu₂; omega
  · exact c4Odd2B2B_disj hr hq ha.1 ha.2 hb.1 hb.2 (fun h ↦ hne (congrArg _ h))

private lemma c4_disj {n : ℕ} (hn : 64 * (40 + 1) ≤ n) {a b : Fin 4 × ℕ}
    (ha : a ∈ c4Dom n) (hb : b ∈ c4Dom n) (hne : a ≠ b) :
    Disjoint (c4Set n a) (c4Set n b) := by
  rcases a with ⟨k₁, j₁⟩
  rcases b with ⟨k₂, j₂⟩
  rw [mem_c4Dom_iff] at ha hb
  have hq : 41 ≤ n / 64 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hr | hr
  · rw [c4Range_even hr] at ha hb
    rw [c4Set_even hr, c4Set_even hr]
    fin_cases k₁ <;> fin_cases k₂ <;> dsimp only at ha hb ⊢ <;>
      first
      | exact absurd ha (Finset.notMem_empty _)
      | exact absurd hb (Finset.notMem_empty _)
      | (rw [Finset.mem_Icc] at ha hb;
         exact c4EvenSet_disj (by omega) (by omega) ha.1 ha.2 hb.1 hb.2
           (fun h ↦ hne (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)))
  · exact c4_disj_odd hr hq ha hb hne

private lemma c4_card_bound (n : ℕ) (hn : 64 * (40 + 1) ≤ n) :
    8 * (n / 64 - 40) ≤ (c4Dom n).card + (∅ : Finset ℕ).card := by
  rw [Finset.card_empty, add_zero]
  dsimp only [c4Dom]
  rw [Finset.card_biUnion (fun k₁ _ k₂ _ hk ↦ by
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    exact hk (Prod.mk.inj h).1.symm)]
  simp only [Finset.card_map]
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h64 := Nat.div_add_mod n 64
  have h16 := Nat.div_add_mod n 16
  have hq_16 : 4 * (n / 64) ≤ n / 16 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hr | hr
  · rw [c4Range_even hr, c4Range_even hr, c4Range_even hr, c4Range_even hr]
    simp only [Finset.card_empty, add_zero, Nat.card_Icc]
    omega
  · rw [c4Range_odd hr, c4Range_odd hr, c4Range_odd hr, c4Range_odd hr]
    simp only [Nat.card_Icc]
    omega

/-- `C_4` (`convexCycle 4`) is strongly packable. -/
theorem isStronglyPackable_convexCycle_four : IsStronglyPackable (convexCycle 4) := by
  refine isStronglyPackable_of_two_families 4 64 8 40
    (cggEdgeCount_convexCycle (by decide)) (by decide) (by decide) (by decide)
    c4Dom c4Set (fun _ ↦ (∅ : Finset ℕ)) (fun _ _ ↦ ∅)
    (fun _ hn _ hmj ↦ c4_copy_props hn hmj) (fun _ _ _ h ↦ by simp at h)
    (fun _ hn _ ha _ hb hne ↦ c4_disj hn ha hb hne) (fun _ _ _ h ↦ by simp at h)
    (fun _ _ _ _ _ h ↦ by simp at h) c4_card_bound

end CycleFourStrong

end Papers.arxiv_2111_03933
