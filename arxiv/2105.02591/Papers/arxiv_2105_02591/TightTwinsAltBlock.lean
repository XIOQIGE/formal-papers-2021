module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.Defs

/-!
# Alternating Reversed-Block Constructions for Tight $r$-Twins

Formalization of Propositions `4.3` (`\ref{infty}`) and `4.4` (`\ref{rinfty}`) in Section 4.2
(``) of Dudek, Grytczuk, and Ruciński (*Tight multiple twins in permutations*,
`arXiv:2105.02591`):

- **Proposition `4.4` (`\ref{rinfty}`, `tightTwinThreshold_eq_top`)**: $f(r, k) = \infty$ for all
  $r \ge 2$ and $k \ge 3$, witnessed by prefixes of the alternating reversed-block sequence
  $\pi_r^{(k)} = (-\overleftarrow{A_1}) \overleftarrow{A_2} (-\overleftarrow{A_3}) \cdots$ with
  block size $b = r\lceil k/2 \rceil - 1$.
- **Proposition `4.3` (`\ref{infty}`, `tightTwinThreshold_two_eq_top`)**: $f(2, k) = \infty$ for
  all $k \ge 3$ as the $r = 2$ specialization.

All results are proved under standard Lean axioms without `sorry`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2105_02591

/-! ### Alternating Reversed-Block Sequences and Propositions `\ref{infty}` and `\ref{rinfty}` -/

section AltBlock

/-- Magnitude `(j / b + 1) * b - j % b` at 0-indexed position `j` for block size `b`. -/
def altBlockMag (b j : ℕ) : ℕ :=
  (j / b + 1) * b - j % b

/-- The infinite alternating reversed-block sequence
$\pi_r^{(k)} = (-\overleftarrow{A_1}) \overleftarrow{A_2} (-\overleftarrow{A_3}) \cdots$
with block size `b`, indexed from `0`. -/
def altBlockSeq (b j : ℕ) : ℤ :=
  if (j / b) % 2 = 0 then -(altBlockMag b j : ℤ) else (altBlockMag b j : ℤ)

private lemma altBlockMag_pos {b : ℕ} (hb : 1 ≤ b) (j : ℕ) : 1 ≤ altBlockMag b j := by
  have hmod : j % b < b := Nat.mod_lt j (by omega)
  unfold altBlockMag
  rw [Nat.add_mul, one_mul]
  omega

private lemma altBlockMag_bounds {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    (j / b) * b + 1 ≤ altBlockMag b j ∧ altBlockMag b j ≤ (j / b + 1) * b := by
  have hmod : j % b < b := Nat.mod_lt j (by omega)
  unfold altBlockMag
  rw [Nat.add_mul, one_mul]
  omega

private lemma altBlockMag_injective {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hmag : altBlockMag b i = altBlockMag b j) : i = j := by
  have hmodi : i % b < b := Nat.mod_lt i (by omega)
  have hmodj : j % b < b := Nat.mod_lt j (by omega)
  unfold altBlockMag at hmag
  rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul] at hmag
  have hdiv_eq : i / b = j / b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (i / b) * b + b ≤ (j / b) * b := by
        have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at h1
        exact h1
      omega
    · have hmul : (j / b) * b + b ≤ (i / b) * b := by
        have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at h1
        exact h1
      omega
  have hmod_eq : i % b = j % b := by rw [hdiv_eq] at hmag; omega
  have h1 := Nat.div_add_mod i b; have h2 := Nat.div_add_mod j b
  rw [hdiv_eq, hmod_eq] at h1; omega

private lemma altBlockSeq_injective {b : ℕ} (hb : 1 ≤ b) :
    Function.Injective (altBlockSeq b) := by
  intro i j hij
  have hi_pos : (0 : ℤ) < (altBlockMag b i : ℤ) := Nat.cast_pos.mpr (altBlockMag_pos hb i)
  have hj_pos : (0 : ℤ) < (altBlockMag b j : ℤ) := Nat.cast_pos.mpr (altBlockMag_pos hb j)
  unfold altBlockSeq at hij
  by_cases hi : (i / b) % 2 = 0 <;> by_cases hj : (j / b) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at hij
    exact altBlockMag_injective hb (by omega)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at hij
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at hij
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at hij
    exact altBlockMag_injective hb (by omega)

private lemma altBlockSeq_neg_of_even {b : ℕ} (hb : 1 ≤ b) {j : ℕ} (hj : (j / b) % 2 = 0) :
    altBlockSeq b j < 0 := by
  unfold altBlockSeq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  have := altBlockMag_pos hb j; omega

private lemma altBlockSeq_pos_of_odd {b : ℕ} (hb : 1 ≤ b) {j : ℕ} (hj : (j / b) % 2 = 1) :
    0 < altBlockSeq b j := by
  unfold altBlockSeq; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans hj) (by decide))]
  have := altBlockMag_pos hb j; omega

private lemma altBlockSeq_lt_of_even_same_block {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hdiv : i / b = j / b) (heven : (i / b) % 2 = 0) :
    altBlockSeq b i < altBlockSeq b j ↔ i < j := by
  unfold altBlockSeq
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd heven h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (hdiv ▸ heven) h)]
  have hnat : altBlockMag b j < altBlockMag b i ↔ i < j := by
    unfold altBlockMag; rw [hdiv]
    have hi := @Nat.mod_lt i b (by omega); have hj := @Nat.mod_lt j b (by omega)
    have h1 := Nat.div_add_mod i b; have h2 := Nat.div_add_mod j b
    rw [hdiv, mul_comm b (j / b)] at h1; rw [mul_comm b (j / b)] at h2
    simp only [Nat.add_mul, one_mul]
    omega
  omega

private lemma altBlockSeq_lt_of_odd_same_block {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hdiv : i / b = j / b) (hodd : (i / b) % 2 = 1) :
    altBlockSeq b i < altBlockSeq b j ↔ j < i := by
  unfold altBlockSeq
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans hodd) (by decide)),
    ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans (hdiv ▸ hodd)) (by decide))]
  have hnat : altBlockMag b i < altBlockMag b j ↔ j < i := by
    unfold altBlockMag; rw [hdiv]
    have hi := @Nat.mod_lt i b (by omega); have hj := @Nat.mod_lt j b (by omega)
    have h1 := Nat.div_add_mod i b; have h2 := Nat.div_add_mod j b
    rw [hdiv, mul_comm b (j / b)] at h1; rw [mul_comm b (j / b)] at h2
    simp only [Nat.add_mul, one_mul]
    omega
  omega

private lemma altBlockSeq_lt_of_even_lt_even {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hdiv : i / b < j / b) (hi : (i / b) % 2 = 0) (hj : (j / b) % 2 = 0) :
    altBlockSeq b j < altBlockSeq b i := by
  unfold altBlockSeq
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  have hbi := altBlockMag_bounds hb i; have hbj := altBlockMag_bounds hb j
  rw [Nat.add_mul, one_mul] at hbi hbj
  have hmul : (i / b) * b + b ≤ (j / b) * b := by
    have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hdiv)
    rw [Nat.succ_mul] at h1
    exact h1
  omega

private lemma altBlockSeq_lt_of_odd_lt_odd {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hdiv : i / b < j / b) (hi : (i / b) % 2 = 1) (hj : (j / b) % 2 = 1) :
    altBlockSeq b i < altBlockSeq b j := by
  unfold altBlockSeq
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans hi) (by decide)),
    ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans hj) (by decide))]
  have hbi := altBlockMag_bounds hb i; have hbj := altBlockMag_bounds hb j
  rw [Nat.add_mul, one_mul] at hbi hbj
  have hmul : (i / b) * b + b ≤ (j / b) * b := by
    have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hdiv)
    rw [Nat.succ_mul] at h1
    exact h1
  omega

private lemma altBlockSeq_add_block_lt_of_div_le {b : ℕ} (hb : 1 ≤ b) {i j : ℕ}
    (hdiv_le : i / b ≤ j / b) :
    altBlockSeq b (i + b) < altBlockSeq b (j + b) ↔ altBlockSeq b j < altBlockSeq b i := by
  have hdiv_i := @Nat.add_div_right i b (by omega); have hdiv_j := @Nat.add_div_right j b (by omega)
  have hpar0 : ∀ k : ℕ, k % 2 = 0 → (k + 1) % 2 = 1 := fun k hk ↦ by omega
  have hpar1 : ∀ k : ℕ, k % 2 = 1 → (k + 1) % 2 = 0 := fun k hk ↦ by omega
  rcases eq_or_lt_of_le hdiv_le with heq | hlt
  · rcases Nat.mod_two_eq_zero_or_one (i / b) with hi0 | hi1
    · have hi_odd : ((i + b) / b) % 2 = 1 := by rw [hdiv_i]; exact hpar0 _ hi0
      rw [altBlockSeq_lt_of_odd_same_block hb (by rw [hdiv_i, hdiv_j, heq]) hi_odd,
        altBlockSeq_lt_of_even_same_block hb heq.symm (heq ▸ hi0)]
      constructor <;> intro <;> omega
    · have hi_ev : ((i + b) / b) % 2 = 0 := by rw [hdiv_i]; exact hpar1 _ hi1
      rw [altBlockSeq_lt_of_even_same_block hb (by rw [hdiv_i, hdiv_j, heq]) hi_ev,
        altBlockSeq_lt_of_odd_same_block hb heq.symm (heq ▸ hi1)]
      constructor <;> intro <;> omega
  · have hdiv_succ : (i + b) / b < (j + b) / b := by
      rw [hdiv_i, hdiv_j]; exact Nat.add_lt_add_right hlt 1
    rcases Nat.mod_two_eq_zero_or_one (i / b) with hi0 | hi1 <;>
      rcases Nat.mod_two_eq_zero_or_one (j / b) with hj0 | hj1
    · have hi_odd : ((i + b) / b) % 2 = 1 := by rw [hdiv_i]; exact hpar0 _ hi0
      have hj_odd : ((j + b) / b) % 2 = 1 := by rw [hdiv_j]; exact hpar0 _ hj0
      exact ⟨fun _ ↦ altBlockSeq_lt_of_even_lt_even hb hlt hi0 hj0,
        fun _ ↦ altBlockSeq_lt_of_odd_lt_odd hb hdiv_succ hi_odd hj_odd⟩
    · have hj_ev : ((j + b) / b) % 2 = 0 := by rw [hdiv_j]; exact hpar1 _ hj1
      have hi_odd : ((i + b) / b) % 2 = 1 := by rw [hdiv_i]; exact hpar0 _ hi0
      have h1 := (altBlockSeq_neg_of_even hb hj_ev).trans (altBlockSeq_pos_of_odd hb hi_odd)
      have h2 := (altBlockSeq_neg_of_even hb hi0).trans (altBlockSeq_pos_of_odd hb hj1)
      exact ⟨fun h ↦ absurd h (not_lt_of_gt h1), fun h ↦ absurd h (not_lt_of_gt h2)⟩
    · have hi_ev : ((i + b) / b) % 2 = 0 := by rw [hdiv_i]; exact hpar1 _ hi1
      have hj_odd : ((j + b) / b) % 2 = 1 := by rw [hdiv_j]; exact hpar0 _ hj0
      exact ⟨fun _ ↦ (altBlockSeq_neg_of_even hb hj0).trans (altBlockSeq_pos_of_odd hb hi1),
        fun _ ↦ (altBlockSeq_neg_of_even hb hi_ev).trans (altBlockSeq_pos_of_odd hb hj_odd)⟩
    · have hi_ev : ((i + b) / b) % 2 = 0 := by rw [hdiv_i]; exact hpar1 _ hi1
      have hj_ev : ((j + b) / b) % 2 = 0 := by rw [hdiv_j]; exact hpar1 _ hj1
      have h1 := altBlockSeq_lt_of_even_lt_even hb hdiv_succ hi_ev hj_ev
      have h2 := altBlockSeq_lt_of_odd_lt_odd hb hlt hi1 hj1
      exact ⟨fun h ↦ absurd h (not_lt_of_gt h1), fun h ↦ absurd h (not_lt_of_gt h2)⟩

private lemma lt_iff_not_lt_of_ne {α : Type*} [LinearOrder α] {x y : α} (hxy : x ≠ y) :
    x < y ↔ ¬ (y < x) :=
  ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hxy⟩

private lemma altBlockSeq_add_block_lt_iff {b : ℕ} (hb : 1 ≤ b) (i j : ℕ) :
    altBlockSeq b (i + b) < altBlockSeq b (j + b) ↔ altBlockSeq b j < altBlockSeq b i := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rcases le_total (i / b) (j / b) with hle | hle
    · exact altBlockSeq_add_block_lt_of_div_le hb hle
    · have h := altBlockSeq_add_block_lt_of_div_le hb hle
      have hinj := altBlockSeq_injective hb
      rw [lt_iff_not_lt_of_ne (hinj.ne (by omega)), h,
        ← lt_iff_not_lt_of_ne (hinj.ne hij.symm)]

private lemma exists_start_lt_block_of_hasTightRTwins {n b r ℓ : ℕ} (hb : 1 ≤ b)
    (h : HasTightRTwins (fun i : Fin n ↦ altBlockSeq b i) r ℓ) :
    ∃ (s : ℕ) (emb : Fin r → (Fin ℓ ↪o ℕ)),
      s < b ∧
      (∀ a c : Fin r, a ≠ c → Disjoint (Set.range (emb a)) (Set.range (emb c))) ∧
      (∀ a c : Fin r, Similar (altBlockSeq b ∘ emb a) (altBlockSeq b ∘ emb c)) ∧
      (⋃ a : Fin r, Set.range (emb a)) = Set.Ico s (s + r * ℓ) := by
  rcases h with ⟨s, hs, emb, hdisj, hsim, hunion⟩
  let valEmb : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val (fun _ _ h ↦ h)
  have h_exists : ∃ (s₀ : ℕ) (emb₀ : Fin r → (Fin ℓ ↪o ℕ)),
      (∀ a c : Fin r, a ≠ c → Disjoint (Set.range (emb₀ a)) (Set.range (emb₀ c))) ∧
      (∀ a c : Fin r, Similar (altBlockSeq b ∘ emb₀ a) (altBlockSeq b ∘ emb₀ c)) ∧
      (⋃ a : Fin r, Set.range (emb₀ a)) = Set.Ico s₀ (s₀ + r * ℓ) := by
    refine ⟨s, fun a ↦ (emb a).trans valEmb, ?_, fun a c ↦ hsim a c, ?_⟩
    · intro a c hac; rw [Set.disjoint_left]; rintro z ⟨i, rfl⟩ ⟨j, hj⟩
      exact Set.disjoint_left.mp (hdisj a c hac) ⟨i, rfl⟩ ⟨j, Fin.ext hj⟩
    · ext z
      simp only [Set.mem_iUnion, Set.mem_range, RelEmbedding.coe_trans, valEmb,
        Function.comp_apply, Set.mem_Ico]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, i, rfl⟩
        have hmem : emb a i ∈ Set.range (shiftEmb s hs) := by
          rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, i, rfl⟩
        rcases hmem with ⟨t, ht⟩
        have ht' : s + (t : ℕ) = (emb a i : ℕ) := congrArg Fin.val ht
        have ht_lt : (t : ℕ) < r * ℓ := t.isLt
        change s ≤ (emb a i : ℕ) ∧ (emb a i : ℕ) < s + r * ℓ
        omega
      · rintro ⟨hsz, hzlt⟩
        have hmem : (⟨z, lt_of_lt_of_le hzlt hs⟩ : Fin n) ∈ Set.range (shiftEmb s hs) :=
          ⟨⟨z - s, by omega⟩, Fin.ext (by simp [hsz])⟩
        rw [← hunion] at hmem; rcases Set.mem_iUnion.mp hmem with ⟨a, i, hai⟩
        exact ⟨a, i, congrArg Fin.val hai⟩
  rcases h_exists with ⟨s₀, emb₀, hdisj₀, hsim₀, hunion₀⟩
  induction s₀ using Nat.strong_induction_on generalizing emb₀ with
  | ind s ih =>
    by_cases hsb : s < b
    · exact ⟨s, emb₀, hsb, hdisj₀, hsim₀, hunion₀⟩
    · have hbs : b ≤ s := not_lt.mp hsb
      have hge_b : ∀ (a : Fin r) (i : Fin ℓ), b ≤ emb₀ a i := fun a i ↦ by
        have hmem : emb₀ a i ∈ Set.Ico s (s + r * ℓ) := by
          rw [← hunion₀]; exact Set.mem_iUnion.mpr ⟨a, i, rfl⟩
        exact hbs.trans hmem.1
      let emb' : Fin r → (Fin ℓ ↪o ℕ) := fun a ↦
        { toFun := fun i ↦ emb₀ a i - b
          inj' := fun i j hij ↦ by
            have := hge_b a i; have := hge_b a j
            dsimp only at hij
            exact (emb₀ a).injective (by omega)
          map_rel_iff' := fun {i j} ↦ by
            have := hge_b a i; have := hge_b a j
            change emb₀ a i - b ≤ emb₀ a j - b ↔ i ≤ j
            rw [← (emb₀ a).map_rel_iff]
            constructor <;> intro <;> omega }
      have h_id : ∀ (a : Fin r) (i : Fin ℓ), emb' a i + b = emb₀ a i :=
        fun a i ↦ Nat.sub_add_cancel (hge_b a i)
      refine ih (s - b) (Nat.sub_lt (lt_of_lt_of_le hb hbs) hb) emb' ?_ ?_ ?_
      · intro a c hac; rw [Set.disjoint_left]; rintro z ⟨i, rfl⟩ ⟨j, hj⟩
        have heq : emb₀ c j = emb₀ a i := by
          have := h_id a i; have := h_id c j; omega
        exact Set.disjoint_left.mp (hdisj₀ a c hac) ⟨i, rfl⟩ ⟨j, heq⟩
      · intro a c i j
        change altBlockSeq b (emb' a i) < altBlockSeq b (emb' a j) ↔
          altBlockSeq b (emb' c i) < altBlockSeq b (emb' c j)
        rw [← altBlockSeq_add_block_lt_iff hb (emb' a j) (emb' a i), h_id a j, h_id a i,
          ← altBlockSeq_add_block_lt_iff hb (emb' c j) (emb' c i), h_id c j, h_id c i]
        exact hsim₀ a c j i
      · ext z; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_Ico]; refine ⟨?_, ?_⟩
        · rintro ⟨a, i, rfl⟩
          have hmem : emb₀ a i ∈ Set.Ico s (s + r * ℓ) := by
            rw [← hunion₀]; exact Set.mem_iUnion.mpr ⟨a, i, rfl⟩
          have hsz := hmem.1; have hzlt := hmem.2
          have := h_id a i; omega
        · rintro ⟨hsz, hzlt⟩
          have hmem : z + b ∈ Set.Ico s (s + r * ℓ) := ⟨by omega, by omega⟩
          rw [← hunion₀] at hmem; rcases Set.mem_iUnion.mp hmem with ⟨a, i, hai⟩
          refine ⟨a, i, ?_⟩
          have := h_id a i; omega

/-! #### Block-intersection analysis for $\pi_r^{(k)}$ (`\ref{infty}` and `\ref{rinfty}`) -/

private lemma div_eq_two_of_bounds {b x : ℕ} (hb : 1 ≤ b) (hlo : 2 * b ≤ x) (hhi : x < 3 * b) :
    x / b = 2 := by
  have hx : x = b * 2 + (x - 2 * b) := by omega
  rw [hx, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]

private lemma altBlockSeq_lt_of_same_B1_B3 {b x y : ℕ} (hb : 1 ≤ b)
    (hxy : x < y)
    (hsame : (x < b ∧ y < b) ∨ ((2 * b ≤ x ∧ x < 3 * b) ∧ (2 * b ≤ y ∧ y < 3 * b))) :
    altBlockSeq b x < altBlockSeq b y := by
  rcases hsame with ⟨hx1, hy1⟩ | ⟨hx3, hy3⟩
  · exact (altBlockSeq_lt_of_even_same_block hb
      (by rw [Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hy1])
      (by rw [Nat.div_eq_of_lt hx1])).mpr hxy
  · have hxd := div_eq_two_of_bounds hb hx3.1 hx3.2
    have hyd := div_eq_two_of_bounds hb hy3.1 hy3.2
    have hx_ev : (x / b) % 2 = 0 := by rw [hxd]
    exact (altBlockSeq_lt_of_even_same_block hb (hxd.trans hyd.symm) hx_ev).mpr hxy

private lemma altBlockSeq_lt_of_B3_B1 {b x y : ℕ} (hb : 1 ≤ b)
    (hx1 : x < b) (hy3 : 2 * b ≤ y ∧ y < 3 * b) :
    altBlockSeq b y < altBlockSeq b x := by
  have hx0 : x / b = 0 := Nat.div_eq_of_lt hx1
  have hyd : y / b = 2 := div_eq_two_of_bounds hb hy3.1 hy3.2
  have hx_ev : (x / b) % 2 = 0 := by rw [hx0]
  have hy_ev : (y / b) % 2 = 0 := by rw [hyd]
  exact altBlockSeq_lt_of_even_lt_even hb (by rw [hx0, hyd]; omega) hx_ev hy_ev

private lemma altBlockSeq_not_three_desc_in_B1_B3_B4 {b ℓ : ℕ} (hb : 1 ≤ b)
    {e : Fin ℓ ↪o ℕ}
    (hmem : ∀ i : Fin ℓ, (e i < b) ∨ (2 * b ≤ e i ∧ e i < 3 * b) ∨ e i = 3 * b)
    {p q u : Fin ℓ} (hpq : p < q) (hqu : q < u) :
    ¬ (altBlockSeq b (e q) < altBlockSeq b (e p) ∧
       altBlockSeq b (e u) < altBlockSeq b (e q)) := by
  rintro ⟨hqp, huq⟩
  have he_pq := e.lt_iff_lt.mpr hpq; have he_qu := e.lt_iff_lt.mpr hqu
  rcases hmem u with hu1 | hu3 | hu4
  · have := altBlockSeq_lt_of_same_B1_B3 hb he_pq
      (Or.inl ⟨he_pq.trans (he_qu.trans hu1), he_qu.trans hu1⟩)
    omega
  · rcases hmem q with hq1 | hq3 | hq4
    · have := altBlockSeq_lt_of_same_B1_B3 hb he_pq (Or.inl ⟨he_pq.trans hq1, hq1⟩)
      omega
    · have := altBlockSeq_lt_of_same_B1_B3 hb he_qu (Or.inr ⟨hq3, hu3⟩)
      omega
    · omega
  · have hq_neg : altBlockSeq b (e q) < 0 := by
      rcases hmem q with hq1 | hq3 | hq4
      · exact altBlockSeq_neg_of_even hb (by rw [Nat.div_eq_of_lt hq1])
      · have hqd := div_eq_two_of_bounds hb hq3.1 hq3.2
        exact altBlockSeq_neg_of_even hb (by rw [hqd])
      · omega
    have hu_div : e u / b = 3 := by rw [hu4, Nat.mul_div_cancel 3 (by omega)]
    have hu_pos : 0 < altBlockSeq b (e u) := altBlockSeq_pos_of_odd hb (by rw [hu_div])
    omega

private lemma altBlockSeq_not_132_in_B1_B3_B4 {b ℓ : ℕ} (hb : 1 ≤ b)
    {e : Fin ℓ ↪o ℕ}
    (hmem : ∀ i : Fin ℓ, (e i < b) ∨ (2 * b ≤ e i ∧ e i < 3 * b) ∨ e i = 3 * b)
    {p q u : Fin ℓ} (hpq : p < q) (hqu : q < u) :
    ¬ (altBlockSeq b (e p) < altBlockSeq b (e u) ∧
       altBlockSeq b (e u) < altBlockSeq b (e q)) := by
  rintro ⟨hpu, huq⟩
  have he_pq := e.lt_iff_lt.mpr hpq; have he_qu := e.lt_iff_lt.mpr hqu
  rcases hmem u with hu1 | hu3 | hu4
  · have := altBlockSeq_lt_of_same_B1_B3 hb he_qu (Or.inl ⟨he_qu.trans hu1, hu1⟩)
    omega
  · rcases hmem q with hq1 | hq3 | hq4
    · have := altBlockSeq_lt_of_B3_B1 hb (he_pq.trans hq1) hu3
      omega
    · have := altBlockSeq_lt_of_same_B1_B3 hb he_qu (Or.inr ⟨hq3, hu3⟩)
      omega
    · omega
  · have hq_neg : altBlockSeq b (e q) < 0 := by
      rcases hmem q with hq1 | hq3 | hq4
      · exact altBlockSeq_neg_of_even hb (by rw [Nat.div_eq_of_lt hq1])
      · have hqd := div_eq_two_of_bounds hb hq3.1 hq3.2
        exact altBlockSeq_neg_of_even hb (by rw [hqd])
      · omega
    have hu_div : e u / b = 3 := by rw [hu4, Nat.mul_div_cancel 3 (by omega)]
    have hu_pos : 0 < altBlockSeq b (e u) := altBlockSeq_pos_of_odd hb (by rw [hu_div])
    omega

private lemma altBlockSeq_no_tightRTwins_of_start_lt {r k' ℓ s : ℕ}
    (hr : 2 ≤ r) (hk' : 2 ≤ k')
    (hℓ : ℓ = 2 * k' - 1 ∨ ℓ = 2 * k')
    (hsb : s < r * k' - 1)
    (emb : Fin r → (Fin ℓ ↪o ℕ))
    (hdisj : ∀ a c : Fin r, a ≠ c → Disjoint (Set.range (emb a)) (Set.range (emb c)))
    (hsim : ∀ a c : Fin r,
      Similar (altBlockSeq (r * k' - 1) ∘ emb a) (altBlockSeq (r * k' - 1) ∘ emb c))
    (hunion : (⋃ a : Fin r, Set.range (emb a)) = Set.Ico s (s + r * ℓ)) :
    False := by
  set b := r * k' - 1
  have hrk_ge4 : 4 ≤ r * k' := by nlinarith
  have hb : 1 ≤ b := by omega
  have hℓ_ge : 2 * k' - 1 ≤ ℓ := by rcases hℓ with rfl | rfl <;> omega
  have hℓ_le : ℓ ≤ 2 * k' := by rcases hℓ with rfl | rfl <;> omega
  have hℓ3 : 3 ≤ ℓ := by omega
  have hw_upper : s + r * ℓ ≤ 3 * b + 1 := by
    have : r * ℓ ≤ r * (2 * k') := Nat.mul_le_mul_left r hℓ_le
    have : r * (2 * k') = 2 * (r * k') := by ring
    omega
  have hmem_W : ∀ (a : Fin r) (i : Fin ℓ), s ≤ emb a i ∧ emb a i < s + r * ℓ := fun a i ↦ by
    have hm : emb a i ∈ Set.Ico s (s + r * ℓ) := by
      rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, i, rfl⟩
    exact hm
  have hmem_blocks : ∀ (a : Fin r) (i : Fin ℓ),
      (emb a i < b) ∨ (b ≤ emb a i ∧ emb a i < 2 * b) ∨
      (2 * b ≤ emb a i ∧ emb a i < 3 * b) ∨ emb a i = 3 * b := fun a i ↦ by
    have hm := hmem_W a i; omega
  let c : Fin r → ℕ := fun a ↦ #{i : Fin ℓ | b ≤ emb a i ∧ emb a i < 2 * b}
  have hsum_c : ∑ a : Fin r, c a = #{z ∈ Finset.Ico s (s + r * ℓ) | b ≤ z ∧ z < 2 * b} := by
    let S : Fin r → Finset ℕ := fun a ↦
      (Finset.univ.filter fun i : Fin ℓ ↦ b ≤ emb a i ∧ emb a i < 2 * b).image (emb a)
    have hS_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := by
      intro a _ d _ had
      change Disjoint (S a) (S d)
      rw [Finset.disjoint_left]; intro z hza hzd
      rw [Finset.mem_image] at hza hzd
      rcases hza with ⟨i, _, rfl⟩; rcases hzd with ⟨j, _, hj⟩
      exact Set.disjoint_left.mp (hdisj a d had) ⟨i, rfl⟩ ⟨j, hj⟩
    have hS_eq : Finset.univ.biUnion S =
        (Finset.Ico s (s + r * ℓ)).filter fun z ↦ b ≤ z ∧ z < 2 * b := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Finset.mem_Ico, S]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, i, ⟨hzb, hz2b⟩, rfl⟩; exact ⟨hmem_W a i, hzb, hz2b⟩
      · rintro ⟨⟨hsz, hzlt⟩, hzb, hz2b⟩
        have hz_mem : z ∈ Set.Ico s (s + r * ℓ) := ⟨hsz, hzlt⟩
        rw [← hunion] at hz_mem; rcases Set.mem_iUnion.mp hz_mem with ⟨a, i, hai⟩
        exact ⟨a, i, ⟨hai ▸ hzb, hai ▸ hz2b⟩, hai⟩
    rw [← hS_eq, Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_image_of_injective _ (emb a).injective).symm
  have hB2_filter : (Finset.Ico s (s + r * ℓ)).filter (fun z ↦ b ≤ z ∧ z < 2 * b) =
      Finset.Ico b (min (s + r * ℓ) (2 * b)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  have hsum_lower : r * (k' - 1) + 1 ≤ ∑ a : Fin r, c a := by
    rw [hsum_c, hB2_filter, Nat.card_Ico]
    have hrl_ge : r * (2 * k' - 1) ≤ r * ℓ := Nat.mul_le_mul_left r (by omega)
    have hrk1 : r * (k' - 1) + r = r * k' := by
      calc r * (k' - 1) + r = r * ((k' - 1) + 1) := by ring
        _ = r * k' := by rw [Nat.sub_add_cancel (by omega)]
    have hrk2 : r * (2 * k' - 1) + r = 2 * (r * k') := by
      calc r * (2 * k' - 1) + r = r * ((2 * k' - 1) + 1) := by ring
        _ = r * (2 * k') := by rw [Nat.sub_add_cancel (by omega)]
        _ = 2 * (r * k') := by ring
    omega
  have hsum_upper : ∑ a : Fin r, c a ≤ b := by
    rw [hsum_c, hB2_filter, Nat.card_Ico]; omega
  have hB2_div : ∀ x : ℕ, b ≤ x → x < 2 * b → x / b = 1 ∧ (x / b) % 2 = 1 := fun x h1 h2 ↦ by
    have hx : x = b * 1 + (x - b) := by omega
    have hdiv : x / b = 1 := by
      rw [hx, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    exact ⟨hdiv, by omega⟩
  have hc_pos : ∀ a : Fin r, 1 ≤ c a := by
    intro a₀; by_contra h0; have hc0 : c a₀ = 0 := by omega
    have ha₀_no_B2 : ∀ i : Fin ℓ, (emb a₀ i < b) ∨
        (2 * b ≤ emb a₀ i ∧ emb a₀ i < 3 * b) ∨ emb a₀ i = 3 * b := fun i ↦ by
      rcases hmem_blocks a₀ i with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exfalso
        have hi_mem : i ∈ Finset.univ.filter fun j : Fin ℓ ↦ b ≤ emb a₀ j ∧ emb a₀ j < 2 * b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
        have := Finset.card_pos.mpr ⟨i, hi_mem⟩; change 0 < c a₀ at this; omega
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    have hsum_other : r * (k' - 1) + 1 ≤ ∑ a ∈ Finset.univ.erase a₀, c a := by
      have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a₀); omega
    have hex_a1 : ∃ a₁ ∈ Finset.univ.erase a₀, 2 ≤ c a₁ := by
      by_contra hall; push Not at hall
      have hle_sum : ∑ a ∈ Finset.univ.erase a₀, c a ≤ ∑ _a ∈ Finset.univ.erase a₀, 1 :=
        Finset.sum_le_sum fun a ha ↦ Nat.lt_succ_iff.mp (hall a ha)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle_sum
      have : r ≤ r * (k' - 1) := Nat.le_mul_of_pos_right r (by omega); omega
    rcases hex_a1 with ⟨a₁, _, hca1⟩
    let F1 := Finset.univ.filter fun i : Fin ℓ ↦ b ≤ emb a₁ i ∧ emb a₁ i < 2 * b
    have hF1_card : 2 ≤ #F1 := hca1
    by_cases hca1_3 : 3 ≤ #F1
    · obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hca1_3
      let p := S3.min' (Finset.card_pos.mp (by omega))
      let u := S3.max' (Finset.card_pos.mp (by omega))
      have hp_mem : p ∈ S3 := Finset.min'_mem _ _; have hu_mem : u ∈ S3 := Finset.max'_mem _ _
      have hup_ne : u ≠ p := by
        intro hup
        have hcard1 : #S3 ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          have := Finset.min'_le S3 x hx; have := Finset.le_max' S3 x hx
          have := Finset.min'_le S3 y hy; have := Finset.le_max' S3 y hy
          change p ≤ x at *; change x ≤ u at *; change p ≤ y at *; change y ≤ u at *; omega
        omega
      have hS3_erase : 1 ≤ #(S3.erase p |>.erase u) := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hup_ne, hu_mem⟩),
          Finset.card_erase_of_mem hp_mem, hS3_card]
      obtain ⟨q, hq_er⟩ := Finset.card_pos.mp hS3_erase
      have hqu_ne : q ≠ u := (Finset.mem_erase.mp hq_er).1
      have hqp_ne : q ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_er).2).1
      have hq_mem : q ∈ S3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_er).2).2
      have hpq : p < q := lt_of_le_of_ne (Finset.min'_le S3 q hq_mem) hqp_ne.symm
      have hqu : q < u := lt_of_le_of_ne (Finset.le_max' S3 q hq_mem) hqu_ne
      have hp_B2 := (Finset.mem_filter.mp (hS3_sub hp_mem)).2
      have hq_B2 := (Finset.mem_filter.mp (hS3_sub hq_mem)).2
      have hu_B2 := (Finset.mem_filter.mp (hS3_sub hu_mem)).2
      obtain ⟨hpd, _⟩ := hB2_div _ hp_B2.1 hp_B2.2
      obtain ⟨hqd, hqodd⟩ := hB2_div _ hq_B2.1 hq_B2.2
      obtain ⟨hud, huodd⟩ := hB2_div _ hu_B2.1 hu_B2.2
      exact altBlockSeq_not_three_desc_in_B1_B3_B4 hb ha₀_no_B2 hpq hqu
        ⟨(hsim a₀ a₁ q p).mpr
          ((altBlockSeq_lt_of_odd_same_block hb (by omega) hqodd).mpr
            ((emb a₁).lt_iff_lt.mpr hpq)),
         (hsim a₀ a₁ u q).mpr
          ((altBlockSeq_lt_of_odd_same_block hb (by omega) huodd).mpr
            ((emb a₁).lt_iff_lt.mpr hqu))⟩
    · have hF1_eq2 : #F1 = 2 := by omega
      obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (le_of_eq hF1_eq2.symm)
      let y1 := S2.min' (Finset.card_pos.mp (by omega))
      let y2 := S2.max' (Finset.card_pos.mp (by omega))
      have hy1_mem : y1 ∈ S2 := Finset.min'_mem _ _; have hy2_mem : y2 ∈ S2 := Finset.max'_mem _ _
      have hy12 : y1 < y2 := by
        by_contra hle
        have hy_eq : y1 = y2 := le_antisymm (Finset.min'_le S2 y2 hy2_mem) (not_lt.mp hle)
        have hcard1 : #S2 ≤ 1 := Finset.card_le_one.mpr fun x hx z hz ↦ by
          have := Finset.min'_le S2 x hx; have := Finset.le_max' S2 x hx
          have := Finset.min'_le S2 z hz; have := Finset.le_max' S2 z hz
          change y1 ≤ x at *; change x ≤ y2 at *; change y1 ≤ z at *; change z ≤ y2 at *; omega
        omega
      have hy1_B2 := (Finset.mem_filter.mp (hS2_sub hy1_mem)).2
      have hy2_B2 := (Finset.mem_filter.mp (hS2_sub hy2_mem)).2
      obtain ⟨hy1d, _⟩ := hB2_div _ hy1_B2.1 hy1_B2.2
      obtain ⟨hy2d, hy2_odd⟩ := hB2_div _ hy2_B2.1 hy2_B2.2
      have hy21_gt : altBlockSeq b (emb a₁ y2) < altBlockSeq b (emb a₁ y1) :=
        (altBlockSeq_lt_of_odd_same_block hb (by omega) hy2_odd).mpr ((emb a₁).lt_iff_lt.mpr hy12)
      have hz_contra : ∀ z : Fin ℓ, z ∉ F1 → emb a₁ z ≠ 3 * b → False := by
        intro z hz_not hne_3b
        have hz_B2_not : ¬ (b ≤ emb a₁ z ∧ emb a₁ z < 2 * b) := fun hB2 ↦
          hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hB2⟩)
        rcases hmem_blocks a₁ z with hz1 | hz2 | hz3 | hz4
        · have hzy1 : z < y1 := ((emb a₁).lt_iff_lt (a := z) (b := y1)).mp (by omega)
          have hzy2_lt := (altBlockSeq_neg_of_even hb (by rw [Nat.div_eq_of_lt hz1])).trans
            (altBlockSeq_pos_of_odd hb hy2_odd)
          exact altBlockSeq_not_132_in_B1_B3_B4 hb ha₀_no_B2 hzy1 hy12
            ⟨(hsim a₀ a₁ z y2).mpr hzy2_lt, (hsim a₀ a₁ y2 y1).mpr hy21_gt⟩
        · exact absurd hz2 hz_B2_not
        · have hy2z : y2 < z := ((emb a₁).lt_iff_lt (a := y2) (b := z)).mp (by omega)
          have hzd := div_eq_two_of_bounds hb hz3.1 hz3.2
          have hzy2_lt := (altBlockSeq_neg_of_even hb (by rw [hzd])).trans
            (altBlockSeq_pos_of_odd hb hy2_odd)
          exact altBlockSeq_not_three_desc_in_B1_B3_B4 hb ha₀_no_B2 hy12 hy2z
            ⟨(hsim a₀ a₁ y2 y1).mpr hy21_gt, (hsim a₀ a₁ z y2).mpr hzy2_lt⟩
        · exact hne_3b hz4
      obtain ⟨z, hz_not⟩ : ∃ z : Fin ℓ, z ∉ F1 := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (fun x _ ↦ hall x : (Finset.univ : Finset (Fin ℓ)) ⊆ F1)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      by_cases hz_3b : emb a₁ z = 3 * b
      · have h3b_lt : 3 * b < s + r * ℓ := hz_3b ▸ (hmem_W a₁ z).2
        have hℓ_eq3 : ℓ = 3 := by
          by_contra hℓ_ne3
          obtain ⟨z', hz'_er, hz'_not⟩ : ∃ z' ∈ (Finset.univ.erase z), z' ∉ F1 := by
            by_contra hall; push Not at hall
            have := Finset.card_le_card (fun x hx ↦ hall x hx : (Finset.univ.erase z) ⊆ F1)
            rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
              Fintype.card_fin] at this; omega
          have hz'_ne : z' ≠ z := (Finset.mem_erase.mp hz'_er).1
          have hz'_emb : emb a₁ z' ≠ 3 * b := fun h ↦
            hz'_ne ((emb a₁).injective (h.trans hz_3b.symm))
          exact hz_contra z' hz'_not hz'_emb
        rw [hℓ_eq3] at h3b_lt
        have hr2 : r * 2 ≤ r * k' := Nat.mul_le_mul_left r hk'
        omega
      · exact hz_contra z hz_not hz_3b
  let i0 : Fin ℓ := ⟨0, by omega⟩; let i1 : Fin ℓ := ⟨1, by omega⟩
  have hfirst_B1 : ∀ a : Fin r, emb a i0 < b := by
    have hs_mem : s ∈ Set.Ico s (s + r * ℓ) := ⟨le_rfl, by nlinarith⟩
    rw [← hunion] at hs_mem; rcases Set.mem_iUnion.mp hs_mem with ⟨a_s, j_s, hjs⟩
    have hj_s0 : j_s = i0 := by
      ext; by_contra hne
      have hj_pos : 0 < (j_s : ℕ) := Nat.pos_of_ne_zero (by dsimp only [i0] at hne; exact hne)
      have := (emb a_s).lt_iff_lt.mpr (show i0 < j_s by exact hj_pos)
      have := (hmem_W a_s i0).1
      omega
    subst hj_s0
    have ha_s_i1_lt : emb a_s i1 < 2 * b := by
      rcases Finset.card_pos.mp (hc_pos a_s) with ⟨j, hj⟩
      have hj_B2 := (Finset.mem_filter.mp hj).2
      have hj_pos : 0 < (j : ℕ) := by
        by_contra h0
        have hj_eq0 : j = i0 := Fin.ext (by dsimp only [i0]; omega)
        rw [hj_eq0] at hj_B2
        omega
      exact lt_of_le_of_lt ((emb a_s).monotone (show i1 ≤ j by exact Nat.succ_le_of_lt hj_pos))
        hj_B2.2
    have ha_s_asc : altBlockSeq b (emb a_s i0) < altBlockSeq b (emb a_s i1) := by
      have h0_ev : (emb a_s i0 / b) % 2 = 0 := by rw [Nat.div_eq_of_lt (hjs ▸ hsb)]
      by_cases hi1_b : emb a_s i1 < b
      · exact (altBlockSeq_lt_of_even_same_block hb
          (by rw [Nat.div_eq_of_lt (hjs ▸ hsb), Nat.div_eq_of_lt hi1_b]) h0_ev).mpr
          ((emb a_s).lt_iff_lt.mpr (show (0 : ℕ) < 1 by decide))
      · obtain ⟨_, hi1_odd⟩ := hB2_div _ (not_lt.mp hi1_b) ha_s_i1_lt
        exact (altBlockSeq_neg_of_even hb h0_ev).trans (altBlockSeq_pos_of_odd hb hi1_odd)
    intro a
    have ha_asc : altBlockSeq b (emb a i0) < altBlockSeq b (emb a i1) :=
      (hsim a a_s i0 i1).mpr ha_s_asc
    by_contra hge_b; have hi0_ge : b ≤ emb a i0 := not_lt.mp hge_b
    have hi0_lt_2b : emb a i0 < 2 * b := by
      rcases Finset.card_pos.mp (hc_pos a) with ⟨j, hj⟩
      have hj_B2 := (Finset.mem_filter.mp hj).2
      have := (emb a).monotone (show i0 ≤ j by exact Nat.zero_le (j : ℕ)); omega
    have hi1_lt_3b : emb a i1 < 3 * b := by
      have := (emb a).lt_iff_lt.mpr (show i1 < ⟨ℓ - 1, by omega⟩ by change 1 < ℓ - 1; omega)
      have := (hmem_W a ⟨ℓ - 1, by omega⟩).2; omega
    have hi0_gt_i1 : altBlockSeq b (emb a i1) < altBlockSeq b (emb a i0) := by
      obtain ⟨hi0d, hi0_odd⟩ := hB2_div _ hi0_ge hi0_lt_2b
      by_cases hi1_2b : emb a i1 < 2 * b
      · obtain ⟨hi1d, hi1_odd⟩ := hB2_div _
          (le_trans hi0_ge (le_of_lt ((emb a).lt_iff_lt.mpr (show (0 : ℕ) < 1 by decide)))) hi1_2b
        exact (altBlockSeq_lt_of_odd_same_block hb (hi1d.trans hi0d.symm) hi1_odd).mpr
          ((emb a).lt_iff_lt.mpr (show (0 : ℕ) < 1 by decide))
      · have hi1_d := div_eq_two_of_bounds hb (not_lt.mp hi1_2b) hi1_lt_3b
        have hi1_ev : (emb a i1 / b) % 2 = 0 := by rw [hi1_d]
        exact (altBlockSeq_neg_of_even hb hi1_ev).trans
          (altBlockSeq_pos_of_odd hb hi0_odd)
    omega
  have hex_a1 : ∃ a₁ : Fin r, k' ≤ c a₁ := by
    by_contra hall; push Not at hall
    have hle_sum : ∑ a : Fin r, c a ≤ ∑ _a : Fin r, (k' - 1) :=
      Finset.sum_le_sum fun a _ ↦ Nat.le_pred_of_lt (hall a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle_sum; omega
  have hex_a0 : ∃ a₀ : Fin r, c a₀ ≤ k' - 1 := by
    by_contra hall; push Not at hall
    have hge_sum : ∑ _a : Fin r, k' ≤ ∑ a : Fin r, c a :=
      Finset.sum_le_sum fun a _ ↦ by have := hall a; omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge_sum
    have hrk : 2 * (k' - 1) ≤ r * (k' - 1) := Nat.mul_le_mul_right (k' - 1) hr
    omega
  rcases hex_a1 with ⟨a₁, ha1_ge⟩; rcases hex_a0 with ⟨a₀, ha0_le⟩
  let F_a1 := Finset.univ.filter fun i : Fin ℓ ↦ b ≤ emb a₁ i ∧ emb a₁ i < 2 * b
  have ha1_F : k' ≤ #F_a1 := ha1_ge
  have hF_ne : F_a1.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < k') ha1_F)
  obtain ⟨p, hp_eq⟩ : ∃ p, F_a1.min' hF_ne = p := ⟨_, rfl⟩
  have hp_mem : p ∈ F_a1 := hp_eq ▸ Finset.min'_mem F_a1 hF_ne
  have hp_min_le : ∀ x ∈ F_a1, (p : ℕ) ≤ (x : ℕ) := fun x hx ↦ hp_eq ▸ Finset.min'_le F_a1 x hx
  have hp_B2 := (Finset.mem_filter.mp hp_mem).2
  have hp_pos : 1 ≤ (p : ℕ) := by
    by_contra h0
    have hp_eq0 : p = i0 := Fin.ext (by dsimp only [i0]; omega)
    subst hp_eq0; have := hfirst_B1 a₁; omega
  have hp_add_lt : (p : ℕ) + k' ≤ ℓ := by
    have hcard_le : #F_a1 ≤ ℓ - (p : ℕ) := by
      have hsub2 : F_a1 ⊆ Finset.univ.filter fun x : Fin ℓ ↦ (p : ℕ) ≤ (x : ℕ) :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp_min_le x hx⟩
      have hcard_rhs : #(Finset.univ.filter fun x : Fin ℓ ↦ (p : ℕ) ≤ (x : ℕ)) = ℓ - (p : ℕ) := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
        have heq : (Finset.univ.filter fun x : Fin ℓ ↦ (p : ℕ) ≤ (x : ℕ)).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (p : ℕ) ℓ := by
          ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_Ico]
          exact ⟨fun ⟨x, hpx, hxz⟩ ↦ ⟨hxz ▸ hpx, hxz ▸ x.isLt⟩,
            fun ⟨hpz, hzl⟩ ↦ ⟨⟨z, hzl⟩, hpz, rfl⟩⟩
        rw [heq, Nat.card_Ico]
      exact (Finset.card_le_card hsub2).trans (le_of_eq hcard_rhs)
    have hle_sub : k' ≤ ℓ - (p : ℕ) := ha1_F.trans hcard_le
    omega
  have hseg_B2 : ∀ (d : ℕ) (hd : d < k'),
      b ≤ emb a₁ ⟨(p : ℕ) + d, by omega⟩ ∧ emb a₁ ⟨(p : ℕ) + d, by omega⟩ < 2 * b := by
    intro d hd
    refine ⟨hp_B2.1.trans ((emb a₁).monotone (by change (p : ℕ) ≤ (p : ℕ) + d; omega)), ?_⟩
    by_contra hge_2b
    have h2b : 2 * b ≤ emb a₁ ⟨(p : ℕ) + d, by omega⟩ := not_lt.mp hge_2b
    have hsub3 : F_a1 ⊆ Finset.univ.filter fun x : Fin ℓ ↦
        (p : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < (p : ℕ) + d := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp_min_le x hx,
        (emb a₁).lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hx).2.2 h2b)⟩
    have hcard_rhs : #(Finset.univ.filter fun x : Fin ℓ ↦
        (p : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < (p : ℕ) + d) = d := by
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      have heq : (Finset.univ.filter fun x : Fin ℓ ↦
          (p : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < (p : ℕ) + d).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (p : ℕ) ((p : ℕ) + d) := by
        ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        exact ⟨fun ⟨x, hxb, hxz⟩ ↦ hxz ▸ hxb, fun ⟨hpz, hzd⟩ ↦ ⟨⟨z, by omega⟩, ⟨hpz, hzd⟩, rfl⟩⟩
      rw [heq, Nat.card_Ico]; omega
    have hle_d : k' ≤ d := ha1_F.trans ((Finset.card_le_card hsub3).trans (le_of_eq hcard_rhs))
    omega
  have ha0_desc : ∀ (d : ℕ) (hd : d + 1 < k'),
      altBlockSeq b (emb a₀ ⟨(p : ℕ) + d + 1, by omega⟩) <
        altBlockSeq b (emb a₀ ⟨(p : ℕ) + d, by omega⟩) := fun d hd ↦ by
    have h1 := hseg_B2 d (by omega); have h2 := hseg_B2 (d + 1) (by omega)
    obtain ⟨_, _⟩ := hB2_div _ h1.1 h1.2; obtain ⟨_, hodd2⟩ := hB2_div _ h2.1 h2.2
    exact (hsim a₀ a₁ ⟨(p : ℕ) + d + 1, by omega⟩ ⟨(p : ℕ) + d, by omega⟩).mpr
      ((altBlockSeq_lt_of_odd_same_block hb (by omega) hodd2).mpr
        ((emb a₁).lt_iff_lt.mpr (by change (p : ℕ) + d < (p : ℕ) + d + 1; omega)))
  have ha0_gt_i0 : altBlockSeq b (emb a₀ i0) <
      altBlockSeq b (emb a₀ ⟨(p : ℕ) + (k' - 1), by omega⟩) := by
    have hlast := hseg_B2 (k' - 1) (by omega); obtain ⟨_, hl_odd⟩ := hB2_div _ hlast.1 hlast.2
    exact (hsim a₀ a₁ i0 ⟨(p : ℕ) + (k' - 1), by omega⟩).mpr
      ((altBlockSeq_neg_of_even hb (by rw [Nat.div_eq_of_lt (hfirst_B1 a₁)])).trans
        (altBlockSeq_pos_of_odd hb hl_odd))
  have ha0_all_B2 : ∀ (d : ℕ) (hd : d < k'),
      b ≤ emb a₀ ⟨(p : ℕ) + d, by omega⟩ ∧ emb a₀ ⟨(p : ℕ) + d, by omega⟩ < 2 * b := by
    have hlast_lt_2b : emb a₀ ⟨(p : ℕ) + (k' - 1), by omega⟩ < 2 * b := by
      rcases hmem_blocks a₀ ⟨(p : ℕ) + (k' - 1), by omega⟩ with h1 | h2 | h3 | h4
      · have hprev_lt : emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩ <
            emb a₀ ⟨(p : ℕ) + (k' - 1), by omega⟩ :=
          (emb a₀).lt_iff_lt.mpr (by change (p : ℕ) + (k' - 2) < (p : ℕ) + (k' - 1); omega)
        have hprev_b : emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩ < b := hprev_lt.trans h1
        have := (altBlockSeq_lt_of_even_same_block hb
          (by rw [Nat.div_eq_of_lt hprev_b, Nat.div_eq_of_lt h1])
          (by rw [Nat.div_eq_of_lt hprev_b])).mpr hprev_lt
        have hdec := ha0_desc (k' - 2) (by omega)
        have hidx_eq : (⟨(p : ℕ) + (k' - 2) + 1, by omega⟩ : Fin ℓ) =
            (⟨(p : ℕ) + (k' - 1), by omega⟩ : Fin ℓ) := Fin.ext (by dsimp only; omega)
        rw [hidx_eq] at hdec; omega
      · exact h2.2
      · have hld := div_eq_two_of_bounds hb h3.1 h3.2
        have hld_ev : (emb a₀ ⟨(p : ℕ) + (k' - 1), by omega⟩ / b) % 2 = 0 := by rw [hld]
        have := altBlockSeq_lt_of_even_lt_even hb
          (by rw [Nat.div_eq_of_lt (hfirst_B1 a₀), hld]; omega)
          (by rw [Nat.div_eq_of_lt (hfirst_B1 a₀)]) hld_ev
        omega
      · have hprev_lt : emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩ < 3 * b := by
          have := (emb a₀).lt_iff_lt.mpr
            (by change (p : ℕ) + (k' - 2) < (p : ℕ) + (k' - 1); omega :
              (⟨(p : ℕ) + (k' - 2), by omega⟩ : Fin ℓ) < ⟨(p : ℕ) + (k' - 1), by omega⟩); omega
        have hprev_val_lt : altBlockSeq b (emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩) <
            altBlockSeq b (3 * b) := by
          have h3b_div : (3 * b) / b = 3 := Nat.mul_div_left 3 (by omega)
          have h3b_odd : ((3 * b) / b) % 2 = 1 := by rw [h3b_div]
          rcases Nat.mod_two_eq_zero_or_one (emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩ / b) with
            hev | hodd
          · exact (altBlockSeq_neg_of_even hb hev).trans (altBlockSeq_pos_of_odd hb h3b_odd)
          · have hlt3 : emb a₀ ⟨(p : ℕ) + (k' - 2), by omega⟩ / b < 3 :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hprev_lt)
            exact altBlockSeq_lt_of_odd_lt_odd hb (by rw [h3b_div]; exact hlt3) hodd h3b_odd
        have hdec := ha0_desc (k' - 2) (by omega)
        have hidx_eq : (⟨(p : ℕ) + (k' - 2) + 1, by omega⟩ : Fin ℓ) =
            (⟨(p : ℕ) + (k' - 1), by omega⟩ : Fin ℓ) := Fin.ext (by dsimp only; omega)
        rw [hidx_eq, h4] at hdec; omega
    have hp0_ge_b : b ≤ emb a₀ ⟨(p : ℕ), by omega⟩ := by
      by_contra hlt_b; have hp0_lt : emb a₀ ⟨(p : ℕ), by omega⟩ < b := not_le.mp hlt_b
      have hp1_lt_2b : emb a₀ ⟨(p : ℕ) + 1, by omega⟩ < 2 * b := by
        have := (emb a₀).monotone (by change (p : ℕ) + 1 ≤ (p : ℕ) + (k' - 1); omega :
          (⟨(p : ℕ) + 1, by omega⟩ : Fin ℓ) ≤ ⟨(p : ℕ) + (k' - 1), by omega⟩); omega
      have hp0_ev : (emb a₀ ⟨(p : ℕ), by omega⟩ / b) % 2 = 0 := by rw [Nat.div_eq_of_lt hp0_lt]
      have hdec := ha0_desc 0 (by omega)
      have hidx0 : (⟨(p : ℕ) + 0, by omega⟩ : Fin ℓ) =
          (⟨(p : ℕ), by omega⟩ : Fin ℓ) := Fin.ext (Nat.add_zero _)
      have hidx1 : (⟨(p : ℕ) + 0 + 1, by omega⟩ : Fin ℓ) =
          (⟨(p : ℕ) + 1, by omega⟩ : Fin ℓ) := Fin.ext (by dsimp only)
      rw [hidx0, hidx1] at hdec
      by_cases hp1_b : emb a₀ ⟨(p : ℕ) + 1, by omega⟩ < b
      · have := (altBlockSeq_lt_of_even_same_block hb
          (by rw [Nat.div_eq_of_lt hp0_lt, Nat.div_eq_of_lt hp1_b]) hp0_ev).mpr
          ((emb a₀).lt_iff_lt.mpr
            (show (⟨(p : ℕ), by omega⟩ : Fin ℓ) < ⟨(p : ℕ) + 1, by omega⟩ by
              change (p : ℕ) < (p : ℕ) + 1; omega)); omega
      · obtain ⟨_, hp1_odd⟩ := hB2_div _ (not_lt.mp hp1_b) hp1_lt_2b
        have := (altBlockSeq_neg_of_even hb hp0_ev).trans (altBlockSeq_pos_of_odd hb hp1_odd); omega
    intro d hd
    have := (emb a₀).monotone (by change (p : ℕ) ≤ (p : ℕ) + d; omega :
      (⟨(p : ℕ), by omega⟩ : Fin ℓ) ≤ ⟨(p : ℕ) + d, by omega⟩)
    have := (emb a₀).monotone (by change (p : ℕ) + d ≤ (p : ℕ) + (k' - 1); omega :
      (⟨(p : ℕ) + d, by omega⟩ : Fin ℓ) ≤ ⟨(p : ℕ) + (k' - 1), by omega⟩); omega
  let fIdx : Fin k' → Fin ℓ := fun d ↦ ⟨(p : ℕ) + (d : ℕ), by have := d.isLt; omega⟩
  have hsub_a0 : (Finset.univ : Finset (Fin k')).image fIdx ⊆
      Finset.univ.filter (fun i : Fin ℓ ↦ b ≤ emb a₀ i ∧ emb a₀ i < 2 * b) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0_all_B2 d d.isLt⟩
  have hcard_a0 : k' ≤ c a₀ := by
    have hinj : Set.InjOn fIdx (Finset.univ : Finset (Fin k')) := fun d₁ _ d₂ _ heq ↦
      Fin.ext (by have := congrArg Fin.val heq; dsimp only [fIdx] at this; omega)
    have := Finset.card_le_card hsub_a0
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at this; exact this
  omega

/-- **Proposition `4.4` (`\ref{rinfty}`)**: for all $r \ge 2$ and $k \ge 3$, $f(r, k) = \infty$. -/
theorem tightTwinThreshold_eq_top {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    tightTwinThreshold r k = ⊤ := by
  refine tightTwinThreshold_eq_top_of_forall fun n hn1 ↦ ?_
  let k' := (k + 1) / 2
  have hk' : 2 ≤ k' := by omega
  have hk_cases : k = 2 * k' - 1 ∨ k = 2 * k' := by omega
  let b := r * k' - 1
  have hrk_ge4 : 4 ≤ r * k' := by nlinarith
  have hb : 1 ≤ b := by omega
  let x : Fin n → ℤ := fun i ↦ altBlockSeq b i
  have hx : Function.Injective x := (altBlockSeq_injective hb).comp Fin.val_injective
  refine ⟨standardize x hx, ?_⟩
  rw [hasTightRTwins_standardize_iff]
  intro htight
  obtain ⟨s, emb, hsb, hdisj, hsim, hunion⟩ := exists_start_lt_block_of_hasTightRTwins hb htight
  exact altBlockSeq_no_tightRTwins_of_start_lt hr hk' hk_cases hsb emb hdisj hsim hunion

/-- **Proposition `4.3` (`\ref{infty}`)**: for all $k \ge 3$, $f(2, k) = \infty$. -/
theorem tightTwinThreshold_two_eq_top {k : ℕ} (hk : 3 ≤ k) :
    tightTwinThreshold 2 k = ⊤ :=
  tightTwinThreshold_eq_top le_rfl hk

end AltBlock

end Papers.arxiv_2105_02591
