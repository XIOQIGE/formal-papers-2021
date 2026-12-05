module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.Defs
public import Papers.arxiv_2104_12715.LinkingNumbers

/-!
# The Case `n = 3` and the Inversion-Set Bijection (`arXiv:2104.12715`, Section 3)

This module formalizes Section 3 (`sec:3`) and Definition 2 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

- `inversionSignVec_injective` and `card_range_inversionSignVec`: every permutation
  `p : Equiv.Perm (Fin n)` is uniquely determined by its inversion sign vector
  `inversionSignVec p ∈ {±1}^N`, yielding exactly `n!` transitive signatures.
- `net121` (`S_1 = 121`) and `net212` (`S_2 = 212`): complete classification of `sort(3)`,
  explicit crossing step formulas `ℓ(i,j) - f(i,j) = 3` on `L_1 = S_1 S_2` and
  `ℓ₀(i,j) + f₀(i,j) = 5` on `L_2 = S_1 S_1`, and the count of `8` unlinked signatures out of
  `64`.
- Signed Yang-Baxter braid relations (`sigma_signed_braid_of_not_alt`) for the `6` transitive
  signatures, showing that `6` of the `8` unlinked signatures on `L_1` yield trivial braids with
  `μ_3(1, 2, 3) = 0`, while `(+-+)` and `(-+-)` yield the Borromean rings braid and its inverse
  with `|μ_3(1, 2, 3)| = 1` (Type I), whereas all `8` unlinked signatures on `L_2` yield the
  trivial braid (Type II).
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section InversionSetBijection

/-- **Definition 2 (injectivity)**: every permutation `p : Equiv.Perm (Fin n)` is uniquely
determined by its inversion sign vector `inversionSignVec p`. -/
theorem inversionSignVec_injective (n : ℕ) :
    Function.Injective (inversionSignVec (n := n)) := by
  intro p q hpq
  ext i
  suffices hval : (p i).1 = (q i).1 from hval
  have hcount : ∀ (π : Equiv.Perm (Fin n)),
      (π i).1 = (Finset.univ.filter fun j : Fin n ↦ π j < π i).card := by
    intro π
    have hbij : (Finset.univ.filter fun j : Fin n ↦ π j < π i).card =
        (Finset.Iio (π i)).card := by
      refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      · intro j₁ _ j₂ _ h
        exact π.injective h
      · intro y hy
        simp only [Finset.mem_Iio] at hy
        exact ⟨π.symm y, by simp [hy], π.apply_symm_apply y⟩
    rw [hbij, Fin.card_Iio]
  rw [hcount p, hcount q]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hvec := congrFun hpq ⟨(j, i), hji⟩
    simp only [inversionSignVec_def] at hvec
    have hlt_iff : p i < p j ↔ q i < q j := by
      by_cases hpij : p i < p j <;> by_cases hqij : q i < q j <;> simp [hpij, hqij] at hvec ⊢
    have hp_ne : p j ≠ p i := fun h ↦ ne_of_lt hji (p.injective h)
    have hq_ne : q j ≠ q i := fun h ↦ ne_of_lt hji (q.injective h)
    constructor
    · intro hp
      have hnot : ¬ (p i < p j) := lt_asymm hp
      have hnotq : ¬ (q i < q j) := fun hq ↦ hnot (hlt_iff.mpr hq)
      exact lt_of_le_of_ne (le_of_not_gt hnotq) hq_ne
    · intro hq
      have hnot : ¬ (q i < q j) := lt_asymm hq
      have hnotp : ¬ (p i < p j) := fun hp ↦ hnot (hlt_iff.mp hp)
      exact lt_of_le_of_ne (le_of_not_gt hnotp) hp_ne
  · simp
  · have hvec := congrFun hpq ⟨(i, j), hij⟩
    simp only [inversionSignVec_def] at hvec
    by_cases hpij : p j < p i <;> by_cases hqij : q j < q i <;> simp [hpij, hqij] at hvec ⊢

/-- Exactly `n!` of the `2^N` signatures arise as `inversionSignVec p` for `p : Equiv.Perm (Fin n)`
(Section 3.1). -/
theorem card_range_inversionSignVec (n : ℕ) :
    (Finset.univ.image (inversionSignVec (n := n))).card = n.factorial := by
  rw [Finset.card_image_of_injective _ (inversionSignVec_injective n), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

end InversionSetBijection

section SignedYangBaxter

/-- Positive braid relation `σ_i σ_j σ_i = σ_j σ_i σ_j` for adjacent generators `|i - j| = 1`. -/
theorem sigma_braid_pos_pos_pos {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  sigma_braid hadj

/-- All-negative braid relation `σ_i⁻¹ σ_j⁻¹ σ_i⁻¹ = σ_j⁻¹ σ_i⁻¹ σ_j⁻¹`. -/
theorem sigma_braid_neg_neg_neg {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (sigma i)⁻¹ * (sigma j)⁻¹ * (sigma i)⁻¹ = (sigma j)⁻¹ * (sigma i)⁻¹ * (sigma j)⁻¹ := by
  have h := congrArg Inv.inv (sigma_braid hadj)
  simpa [mul_inv_rev, mul_assoc] using h

/-- Mixed signed braid relation `σ_i⁻¹ σ_j σ_i = σ_j σ_i σ_j⁻¹`. -/
theorem sigma_braid_neg_pos_pos {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (sigma i)⁻¹ * sigma j * sigma i = sigma j * sigma i * (sigma j)⁻¹ := by
  apply mul_left_cancel (a := sigma i)
  apply mul_right_cancel (b := sigma j)
  calc sigma i * ((sigma i)⁻¹ * sigma j * sigma i) * sigma j
      = sigma j * sigma i * sigma j := by group
    _ = sigma i * sigma j * sigma i := (sigma_braid hadj).symm
    _ = sigma i * (sigma j * sigma i * (sigma j)⁻¹) * sigma j := by group

/-- Mixed signed braid relation `σ_i σ_j σ_i⁻¹ = σ_j⁻¹ σ_i σ_j`. -/
theorem sigma_braid_pos_pos_neg {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * (sigma i)⁻¹ = (sigma j)⁻¹ * sigma i * sigma j := by
  apply mul_left_cancel (a := sigma j)
  apply mul_right_cancel (b := sigma i)
  calc sigma j * (sigma i * sigma j * (sigma i)⁻¹) * sigma i
      = sigma j * sigma i * sigma j := by group
    _ = sigma i * sigma j * sigma i := (sigma_braid hadj).symm
    _ = sigma j * ((sigma j)⁻¹ * sigma i * sigma j) * sigma i := by group

/-- Mixed signed braid relation `σ_i⁻¹ σ_j⁻¹ σ_i = σ_j σ_i⁻¹ σ_j⁻¹`. -/
theorem sigma_braid_neg_neg_pos {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (sigma i)⁻¹ * (sigma j)⁻¹ * sigma i = sigma j * (sigma i)⁻¹ * (sigma j)⁻¹ := by
  have h := congrArg Inv.inv (sigma_braid_neg_pos_pos hadj)
  simpa [mul_inv_rev, mul_assoc] using h

/-- Mixed signed braid relation `σ_i σ_j⁻¹ σ_i⁻¹ = σ_j⁻¹ σ_i⁻¹ σ_j`. -/
theorem sigma_braid_pos_neg_neg {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * (sigma j)⁻¹ * (sigma i)⁻¹ = (sigma j)⁻¹ * (sigma i)⁻¹ * sigma j := by
  have h := congrArg Inv.inv (sigma_braid_pos_pos_neg hadj)
  simpa [mul_inv_rev, mul_assoc] using h

/-- **Signed Yang-Baxter relation (Section 3.1 & Lemma 2)**: for adjacent generators `|i - j| = 1`,
every non-alternating signature `(s₁, s₂, s₃) ∉ {(+-+), (-+-)}` satisfies
`σ_i^{s₁} σ_j^{s₂} σ_i^{s₃} = σ_j^{s₃} σ_i^{s₂} σ_j^{s₁}`. -/
theorem sigma_signed_braid_of_not_alt {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (s₁ s₂ s₃ : Sign)
    (h1 : ¬ (s₁ = .pos ∧ s₂ = .neg ∧ s₃ = .pos))
    (h2 : ¬ (s₁ = .neg ∧ s₂ = .pos ∧ s₃ = .neg)) :
    (sigma i) ^ s₁.toInt * (sigma j) ^ s₂.toInt * (sigma i) ^ s₃.toInt =
      (sigma j) ^ s₃.toInt * (sigma i) ^ s₂.toInt * (sigma j) ^ s₁.toInt := by
  cases s₁ <;> cases s₂ <;> cases s₃
  · simpa using sigma_braid_pos_pos_pos hadj
  · simpa using sigma_braid_pos_pos_neg hadj
  · exact absurd ⟨rfl, rfl, rfl⟩ h1
  · simpa using sigma_braid_pos_neg_neg hadj
  · simpa using sigma_braid_neg_pos_pos hadj
  · exact absurd ⟨rfl, rfl, rfl⟩ h2
  · simpa using sigma_braid_neg_neg_pos hadj
  · simpa using sigma_braid_neg_neg_neg hadj

end SignedYangBaxter

section CaseN3

/-- Sorting network `S₁ = 121` on `3` strands (Section 3). -/
def net121 : List (Fin 2) :=
  [0, 1, 0]

/-- Sorting network `S₂ = 212` on `3` strands (Section 3). -/
def net212 : List (Fin 2) :=
  [1, 0, 1]

@[simp]
theorem net121_length : net121.length = 3 := rfl

@[simp]
theorem net212_length : net212.length = 3 := rfl

theorem net121_def : net121 = [0, 1, 0] := rfl

theorem net212_def : net212 = [1, 0, 1] := rfl

private lemma strand_fin2_0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (val_strand _)
private lemma strand_fin2_1 : strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (val_strand _)
private lemma strandSucc_fin2_0 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (val_strandSucc _)
private lemma strandSucc_fin2_1 : strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (val_strandSucc _)

private lemma wordPerm_three_apply (w : List (Fin 2)) (x : Fin 3) :
    wordPerm w x = w.foldr (fun i y ↦ Equiv.swap (strand i) (strandSucc i) y) x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [wordPerm_def, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.foldr_cons, transposition_eq_swap]
    congr 1

private lemma isSortingNetwork_three_check (w : List (Fin 2)) :
    IsSortingNetwork 3 w ↔
      w.length = 3 ∧ ∀ x : Fin 3,
        w.foldr (fun i y ↦ Equiv.swap (strand i) (strandSucc i) y) x = Fin.revPerm x := by
  have hchoose : Nat.choose 3 2 = 3 := by decide
  simp only [IsSortingNetwork_def, hchoose, Equiv.Perm.ext_iff, wordPerm_three_apply]

theorem isSortingNetwork_net121 : IsSortingNetwork 3 net121 := by
  rw [isSortingNetwork_three_check]
  refine ⟨rfl, fun x ↦ ?_⟩
  simp only [net121, List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  fin_cases x <;> decide

theorem isSortingNetwork_net212 : IsSortingNetwork 3 net212 := by
  rw [isSortingNetwork_three_check]
  refine ⟨rfl, fun x ↦ ?_⟩
  simp only [net212, List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  fin_cases x <;> decide

/-- Classification of `sort(3)` (Section 3): `S₁ = 121` and `S₂ = 212` are the unique two
sorting networks on `3` elements. -/
theorem isSortingNetwork_three_iff (S : List (Fin 2)) :
    IsSortingNetwork 3 S ↔ S = net121 ∨ S = net212 := by
  constructor
  · intro hS
    have hlen : S.length = 3 := hS.1
    rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    rw [isSortingNetwork_three_check] at hS
    rcases hS with ⟨_, hperm⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, List.foldr_cons, List.foldr_nil,
        strand_fin2_0, strand_fin2_1, strandSucc_fin2_0, strandSucc_fin2_1] at hperm
    all_goals first
      | (left; decide)
      | (right; decide)
      | exact absurd (hperm 0) (by decide)
  · rintro (rfl | rfl)
    · exact isSortingNetwork_net121
    · exact isSortingNetwork_net212

private lemma crossingPair_three_eq (w : List (Fin 2)) (k : Fin w.length) :
    crossingPair (n := 3) w k =
      let c := (w.take k.1).foldr
        (fun i y ↦ Equiv.swap (strand (n := 3) i) (strandSucc (n := 3) i) y)
      let a := c (strand (n := 3) w[k])
      let b := c (strandSucc (n := 3) w[k])
      if a < b then (a, b) else (b, a) := by
  simp [crossingPair_def, config_def, wordPerm_three_apply]

theorem firstCrossing_net121_01 :
    firstCrossing isSortingNetwork_net121 0 1 (by decide) = ⟨0, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net121, Fin.getElem_fin, List.take, List.getElem_cons_zero, List.foldr_nil,
    strand_fin2_0, strandSucc_fin2_0]
  decide

theorem firstCrossing_net121_02 :
    firstCrossing isSortingNetwork_net121 0 2 (by decide) = ⟨1, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net121, Fin.getElem_fin, List.take, List.getElem_cons_succ, List.getElem_cons_zero,
    List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  decide

theorem firstCrossing_net121_12 :
    firstCrossing isSortingNetwork_net121 1 2 (by decide) = ⟨2, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net121, Fin.getElem_fin, List.take, List.getElem_cons_succ, List.getElem_cons_zero,
    List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  decide

theorem firstCrossing_net212_12 :
    firstCrossing isSortingNetwork_net212 1 2 (by decide) = ⟨0, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net212, Fin.getElem_fin, List.take, List.getElem_cons_zero, List.foldr_nil,
    strand_fin2_1, strandSucc_fin2_1]
  decide

theorem firstCrossing_net212_02 :
    firstCrossing isSortingNetwork_net212 0 2 (by decide) = ⟨1, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net212, Fin.getElem_fin, List.take, List.getElem_cons_succ, List.getElem_cons_zero,
    List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  decide

theorem firstCrossing_net212_01 :
    firstCrossing isSortingNetwork_net212 0 1 (by decide) = ⟨2, by decide⟩ := by
  rw [firstCrossing_eq_iff, crossingPair_three_eq]
  simp only [net212, Fin.getElem_fin, List.take, List.getElem_cons_succ, List.getElem_cons_zero,
    List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
    strandSucc_fin2_0, strandSucc_fin2_1]
  decide

/-- Step-index identity `ℓ(i, j) - f(i, j) = 3` on `L₁ = S₁ S₂ = 121212` (Section 3). -/
theorem loop121212_crossing_step_diff (p q : Fin 3) (hpq : p < q) :
    (3 + (firstCrossing isSortingNetwork_net212 (Fin.rev q) (Fin.rev p)
      (Fin.rev_lt_rev.mpr hpq)).1) -
      (firstCrossing isSortingNetwork_net121 p q hpq).1 = 3 := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  interval_cases p <;> interval_cases q <;> simp at hpq
  · simp [firstCrossing_net121_01, firstCrossing_net212_12]
  · simp [firstCrossing_net121_02, firstCrossing_net212_02]
  · simp [firstCrossing_net121_12, firstCrossing_net212_01]

/-- Step-index identity `(f(i, j) + 1) + (ℓ(i, j) + 1) = 7` on `L₂ = S₁ S₁ = 121121` (Section 3). -/
theorem loop121121_crossing_step_sum (p q : Fin 3) (hpq : p < q) :
    ((firstCrossing isSortingNetwork_net121 p q hpq).1 + 1) +
      (3 + (firstCrossing isSortingNetwork_net121 (Fin.rev q) (Fin.rev p)
        (Fin.rev_lt_rev.mpr hpq)).1 + 1) = 7 := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  interval_cases p <;> interval_cases q <;> simp at hpq
  · simp [firstCrossing_net121_01, firstCrossing_net121_12]
  · simp [firstCrossing_net121_02, firstCrossing_net121_02]
  · simp [firstCrossing_net121_12, firstCrossing_net121_01]

/-- Out of `2^6 = 64` signatures on any sorting loop for `n = 3`, exactly `8` yield `lk = 0`
(Section 3). -/
theorem card_unlinked_signatures_three
    (S : List (Fin 2)) (hS : IsSortingNetwork 3 S)
    (T : List (Fin 2)) (hT : IsSortingNetwork 3 T) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        linkingWeight (sortingLoopBraid (n := 3) S hS T hT σ) = 0).card = 8 := by
  simpa using card_signatures_linkingWeight_eq (n := 3) S hS T hT 0

private lemma asbWord_net121_expand (σ : Fin 3 → Sign) :
    asbWord (n := 3) net121 σ =
      (sigma (0 : Fin 2) ^ (σ 0).toInt * (sigma (1 : Fin 2) ^ (σ 1).toInt *
        sigma (0 : Fin 2) ^ (σ 2).toInt)) *
      ((sigma (1 : Fin 2) ^ (σ 0).toInt)⁻¹ * ((sigma (0 : Fin 2) ^ (σ 1).toInt)⁻¹ *
        (sigma (1 : Fin 2) ^ (σ 2).toInt)⁻¹)) := by
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [asbWord_def, signedBraidWord_def, List.length_cons, List.length_nil,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg, net121, hrev0, hrev1,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
    Fin.val_two, List.getElem_cons_succ, List.getElem_cons_zero]
  congr 1
  have hfin : List.finRange (List.map Fin.rev ([0, 1, 0] : List (Fin 2))).length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  rw [hfin]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.getElem_cons_zero, List.getElem_cons_succ]
  rfl

/-- **Section 3.1 (Type I, signature `(+-+)`)**: `A(121, (+-+))` equals the Borromean rings
pure braid `(σ_0 σ_1⁻¹)^3` in `BraidGroup 3`. -/
theorem asbWord_net121_pos_neg_pos :
    asbWord (n := 3) net121 ![Sign.pos, Sign.neg, Sign.pos] = (borromeanBraid : BraidGroup 3) := by
  rw [asbWord_net121_expand]
  have h0 : (![Sign.pos, Sign.neg, Sign.pos] : Fin 3 → Sign) 0 = .pos := rfl
  have h1 : (![Sign.pos, Sign.neg, Sign.pos] : Fin 3 → Sign) 1 = .neg := rfl
  have h2 : (![Sign.pos, Sign.neg, Sign.pos] : Fin 3 → Sign) 2 = .pos := rfl
  rw [h0, h1, h2]
  simp only [Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one, coe_borromeanBraid_def,
    pow_three]
  group

/-- **Section 3.1 (Type I, signature `(-+-)`)**: `A(121, (-+-))` equals `(σ_0⁻¹ σ_1)^3` in
`BraidGroup 3` (conjugate to the inverse of `(σ_0 σ_1⁻¹)^3`, whose closure also forms the
Borromean rings). -/
theorem asbWord_net121_neg_pos_neg :
    asbWord (n := 3) net121 ![Sign.neg, Sign.pos, Sign.neg] =
      ((sigma (0 : Fin 2))⁻¹ * sigma (1 : Fin 2)) ^ 3 := by
  rw [asbWord_net121_expand]
  have h0 : (![Sign.neg, Sign.pos, Sign.neg] : Fin 3 → Sign) 0 = .neg := rfl
  have h1 : (![Sign.neg, Sign.pos, Sign.neg] : Fin 3 → Sign) 1 = .pos := rfl
  have h2 : (![Sign.neg, Sign.pos, Sign.neg] : Fin 3 → Sign) 2 = .neg := rfl
  rw [h0, h1, h2]
  simp only [Sign.toInt_pos, Sign.toInt_neg, zpow_one, zpow_neg_one, pow_three]
  group

/-- **Section 3.1 (Type I, transitive signatures)**: for each of the `6` signatures
`σ ∉ {(+-+), (-+-)}`, the algebraic sorting braid `A(121, σ)` is the trivial braid `1`. -/
theorem asbWord_net121_eq_one_of_not_alt (σ : Fin 3 → Sign)
    (h1 : σ ≠ ![Sign.pos, Sign.neg, Sign.pos])
    (h2 : σ ≠ ![Sign.neg, Sign.pos, Sign.neg]) :
    asbWord (n := 3) net121 σ = 1 := by
  have h1' : ¬ (σ 0 = .pos ∧ σ 1 = .neg ∧ σ 2 = .pos) := by
    rintro ⟨h0, h1s, h2s⟩
    apply h1
    ext i; fin_cases i <;> simp [h0, h1s, h2s]
  have h2' : ¬ (σ 0 = .neg ∧ σ 1 = .pos ∧ σ 2 = .neg) := by
    rintro ⟨h0, h1s, h2s⟩
    apply h2
    ext i; fin_cases i <;> simp [h0, h1s, h2s]
  have hyb := sigma_signed_braid_of_not_alt (n := 3) (i := 0) (j := 1) (Or.inl rfl)
    (σ 0) (σ 1) (σ 2) h1' h2'
  rw [asbWord_net121_expand]
  set s0 : BraidGroup 3 := sigma 0
  set s1 : BraidGroup 3 := sigma 1
  calc (s0 ^ (σ 0).toInt * (s1 ^ (σ 1).toInt * s0 ^ (σ 2).toInt)) *
        ((s1 ^ (σ 0).toInt)⁻¹ * ((s0 ^ (σ 1).toInt)⁻¹ * (s1 ^ (σ 2).toInt)⁻¹))
      = (s0 ^ (σ 0).toInt * s1 ^ (σ 1).toInt * s0 ^ (σ 2).toInt) *
          ((s1 ^ (σ 0).toInt)⁻¹ * ((s0 ^ (σ 1).toInt)⁻¹ * (s1 ^ (σ 2).toInt)⁻¹)) := by group
    _ = (s1 ^ (σ 2).toInt * s0 ^ (σ 1).toInt * s1 ^ (σ 0).toInt) *
          ((s1 ^ (σ 0).toInt)⁻¹ * ((s0 ^ (σ 1).toInt)⁻¹ * (s1 ^ (σ 2).toInt)⁻¹)) := by rw [hyb]
    _ = 1 := by group

/-- **Section 3.1 (complete `μ_3` classification on `L₁ = S₁ S₂`)**: on
`A(121, σ) : pureSubgroup 3`, `μ_3(1, 2, 3) = -1` for the two non-transitive signatures `(+-+)`
and `(-+-)`, and `μ_3(1, 2, 3) = 0` for all `6` transitive signatures. -/
theorem milnorThree_asbWord_net121 (σ : Fin 3 → Sign) :
    let g : pureSubgroup 3 := ⟨asbWord (n := 3) net121 σ, by
      rw [mem_pureSubgroup]
      have hperm : wordPerm (n := 3) [0, 1, 0] * wordPerm (n := 3) [1, 0, 1] = 1 := by
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, wordPerm_three_apply,
          List.foldr_cons, List.foldr_nil, strand_fin2_0, strand_fin2_1,
          strandSucc_fin2_0, strandSucc_fin2_1]
        fin_cases x <;> decide
      simp only [asbWord_def, net121, map_mul, permHom_signedBraidWord]
      exact hperm⟩
    milnorThree g 0 1 2 (by decide) (by decide) =
      if σ = ![Sign.pos, Sign.neg, Sign.pos] ∨ σ = ![Sign.neg, Sign.pos, Sign.neg] then -1
      else 0 := by
  intro g
  split_ifs with h
  · rcases h with rfl | rfl
    · have hg : g = borromeanBraid := Subtype.ext asbWord_net121_pos_neg_pos
      rw [hg]
      exact milnorThree_borromeanBraid
    · have hg : g = pureConjAut (sigma (n := 3) (0 : Fin 2))⁻¹ borromeanBraid⁻¹ := by
        ext
        change asbWord (n := 3) net121 ![Sign.neg, Sign.pos, Sign.neg] = _
        rw [asbWord_net121_neg_pos_neg]
        simp only [coe_pureConjAut_apply, Subgroup.coe_inv, coe_borromeanBraid_def,
          pow_three, inv_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hg, milnorThree_conj_of_isUnlinked
        (sigma (n := 3) (0 : Fin 2))⁻¹ isUnlinked_borromeanBraid.inv]
      have hsign : (Equiv.Perm.sign (permHom 3 (sigma (n := 3) (0 : Fin 2))⁻¹) : ℤ) = -1 := by
        rw [map_inv, Equiv.Perm.sign_inv, permHom_sigma, transposition_eq_swap,
          Equiv.Perm.sign_swap (by rw [strand_fin2_0, strandSucc_fin2_0]; decide)]
        simp
      have hmul := milnorThree_mul_of_isUnlinked
        isUnlinked_borromeanBraid isUnlinked_borromeanBraid.inv
      rw [mul_inv_cancel, milnorThree_one, milnorThree_borromeanBraid] at hmul
      rw [hsign]
      omega
  · rw [not_or] at h
    have hg : g = 1 := Subtype.ext (asbWord_net121_eq_one_of_not_alt σ h.1 h.2)
    rw [hg, milnorThree_one]

/-- **Section 3.2 (Type II, sorting loop `L₂ = S₁ S₁`)**: for all `8` unlinked signatures
`(s₁, s₂, s₃, -s₃, -s₂, -s₁)` on `L₂ = 121 121`, the resulting pure sorting loop braid reduces
directly to the identity `1` in `BraidGroup 3`. -/
theorem loop121121_unlinked_eq_one (s₁ s₂ s₃ : Sign) :
    (sortingLoopBraid (n := 3) net121 isSortingNetwork_net121 net121 isSortingNetwork_net121
      ![s₁, s₂, s₃, -s₃, -s₂, -s₁] : BraidGroup 3) = 1 := by
  change signedBraidWord (n := 3) (net121 ++ net121) ![s₁, s₂, s₃, -s₃, -s₂, -s₁] = 1
  cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp only [net121, signedBraidWord_def, List.append_eq, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ,
      List.getElem_cons_succ, List.getElem_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Sign.neg_pos, Sign.neg_neg, Sign.toInt_pos,
      Sign.toInt_neg, zpow_one, zpow_neg_one, mul_inv_cancel, mul_inv_cancel_left, inv_mul_cancel,
      inv_mul_cancel_left]

/-- **Section 3.2 (Type II, dynamic sorting braid `D(121, σ)`)**: for each of the `4` unlinked
signatures `σ` with `σ 2 = σ 0`, `D(121, σ)` reduces directly to the identity `1`. -/
theorem dsbWord_net121_eq_one_of_eq (σ : Fin 3 → Sign) (h02 : σ 2 = σ 0) :
    dsbWord (n := 3) net121 σ = 1 := by
  have hσ : σ = ![σ 0, σ 1, σ 0] := by
    ext i
    fin_cases i <;> simp [h02]
  rw [hσ]
  cases σ 0 <;> cases σ 1 <;>
    simp only [dsbWord_def, net121, signedBraidWord_def, List.length_cons, List.length_nil,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two,
      List.getElem_cons_succ, List.getElem_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Sign.toInt_pos, Sign.toInt_neg, zpow_one, inv_inv,
      mul_assoc, mul_inv_cancel, mul_inv_cancel_left, inv_mul_cancel, inv_mul_cancel_left]

end CaseN3

end Papers.arxiv_2104_12715
