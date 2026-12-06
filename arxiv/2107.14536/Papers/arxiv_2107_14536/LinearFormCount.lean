module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.Defs

/-!
# Linear Taylor Form Box Count Estimate

Explicit upper bound on the number of integer solutions in lopsided boxes to the Taylor linear form
inequality $|\mathcal{H}(\mathbf{h})| \le 2t$, formalizing the Arkhipov–Zhitkov auxiliary lattice
point estimate in Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*,
*Mathematika* (2021), `arXiv:2107.14536v1`.

## Main declarations

- `Papers.«arxiv-2107.14536».linearTaylorBoxCount_le`: for non-integral $\theta > 2$,
  $k = \lfloor 2\theta \rfloor + 1$, $t \ge 1$, and $P \ge k^{2k}$, the box count
  `linearTaylorBoxCount θ P k t` is at most $4 (8t)^k P^{k(k+1)/4 - \theta + 1/2}$.

## Source correspondence

- `main.tex` (`\label{eq2.3.4}`, `\label{lemma2.3.3}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open scoped BigOperators

/-! ### Interval-conditioning combinatorics on integer boxes -/

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma card_filter_abs_linear_le (F : Finset ℤ) {c S δ : ℝ} (hc : 0 < |c|) (hδ : 0 ≤ δ)
    (hF : ∀ z ∈ F, |c * (z : ℝ) + S| ≤ δ) :
    (F.card : ℝ) ≤ 2 * δ / |c| + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · let z₀ : ℤ := F.min' hne
    let W : ℕ := ⌊2 * δ / |c|⌋₊
    have hsub : F ⊆ Finset.Icc z₀ (z₀ + (W : ℤ)) := by
      intro z hz
      have hle : z₀ ≤ z := Finset.min'_le F z hz
      rw [Finset.mem_Icc]
      refine ⟨hle, ?_⟩
      have hnonneg : 0 ≤ (z : ℝ) - (z₀ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
      have hdiff : |c| * ((z : ℝ) - (z₀ : ℝ)) ≤ 2 * δ := by
        calc |c| * ((z : ℝ) - (z₀ : ℝ))
            = |c * ((z : ℝ) - (z₀ : ℝ))| := by rw [abs_mul, abs_of_nonneg hnonneg]
          _ = |(c * (z : ℝ) + S) - (c * (z₀ : ℝ) + S)| := by ring_nf
          _ ≤ |c * (z : ℝ) + S| + |c * (z₀ : ℝ) + S| := abs_sub _ _
          _ ≤ δ + δ := add_le_add (hF z hz) (hF z₀ (Finset.min'_mem F hne))
          _ = 2 * δ := by ring
      have hdiv : ((z - z₀ : ℤ) : ℝ) ≤ 2 * δ / |c| := by
        rw [Int.cast_sub, le_div_iff₀' hc]; exact hdiff
      lift (z - z₀) to ℕ using sub_nonneg.mpr hle with d hd
      have hdW : d ≤ W := Nat.le_floor (by simpa [← hd] using hdiv)
      omega
    have hIcc : (Finset.Icc z₀ (z₀ + (W : ℤ))).card = W + 1 := by
      rw [Int.card_Icc]
      have harg : z₀ + (W : ℤ) + 1 - z₀ = ((W + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [harg, Int.toNat_natCast]
    calc (F.card : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast hIcc ▸ Finset.card_le_card hsub
      _ = (W : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * δ / |c| + 1 := by gcongr; exact Nat.floor_le (by positivity)

private lemma card_Icc_neg_floor_le {H : ℝ} (hH : 0 ≤ H) :
    ((Finset.Icc (-⌊H⌋) ⌊H⌋).card : ℝ) ≤ 2 * H + 1 := by
  rw [Int.card_Icc]
  have hfl : 0 ≤ ⌊H⌋ := Int.floor_nonneg.mpr hH
  have harg : ⌊H⌋ + 1 - -⌊H⌋ = 2 * ⌊H⌋ + 1 := by ring
  rw [harg]
  have hcast : (((2 * ⌊H⌋ + 1).toNat : ℕ) : ℝ) = ((2 * ⌊H⌋ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hcast]; push_cast; linarith [Int.floor_le H]

private lemma sum_fin_split_at {k n : ℕ} (hn1 : n + 1 ≤ k) (f : Fin k → ℝ) :
    (∑ j : Fin k, f j) =
      (∑ i : Fin n, f ⟨i.val, by omega⟩) + f ⟨n, hn1⟩ +
        ∑ j : Fin k with n < j.val, f j := by
  have hpart :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.val ≤ n) f).symm
  have hgt : Finset.univ.filter (fun j : Fin k ↦ ¬ j.val ≤ n) =
      Finset.univ.filter (fun j : Fin k ↦ n < j.val) := by ext j; simp [not_le]
  have hbij : (∑ i : Fin (n + 1), f ⟨i.val, by omega⟩) = ∑ j : Fin k with j.val ≤ n, f j := by
    refine Finset.sum_nbij' (fun i : Fin (n + 1) ↦ (⟨i.val, by omega⟩ : Fin k))
      (fun j : Fin k ↦ ⟨min j.val n, by omega⟩) (fun i _ ↦ by simp; omega)
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ by ext; simp; omega) ?_ (fun _ _ ↦ rfl)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext; simp [Nat.min_eq_left hj]
  rw [hpart, hgt, ← hbij, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

private lemma card_box_filter_le_prod {k : ℕ} (H c : Fin k → ℝ) {Δ : ℝ}
    (hH : ∀ j, 0 ≤ H j) (hc : ∀ j, 0 < |c j|) (hΔ : 0 ≤ Δ) :
    let box := Fintype.piFinset fun j : Fin k ↦ Finset.Icc (-⌊H j⌋) ⌊H j⌋
    let S := box.filter fun h ↦ |∑ j : Fin k, c j * (h j : ℝ)| ≤ Δ
    let δ : Fin k → ℝ := fun m ↦ Δ + ∑ j : Fin k with m.val < j.val, |c j| * H j
    (S.card : ℝ) ≤ ∏ m : Fin k, min (2 * H m + 1) (2 * δ m / |c m| + 1) := by
  classical
  intro box S δ
  let trunc (n : ℕ) (hn : n ≤ k) (h : Fin k → ℤ) : Fin n → ℤ := fun i ↦ h ⟨i.val, by omega⟩
  let factor (m : Fin k) : ℝ := min (2 * H m + 1) (2 * δ m / |c m| + 1)
  have hδ_nn : ∀ m, 0 ≤ δ m := fun m ↦
    add_nonneg hΔ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hH j))
  suffices hpre : ∀ (n : ℕ) (hn : n ≤ k),
      (((S.image (trunc n hn)).card : ℕ) : ℝ) ≤ ∏ i : Fin n, factor ⟨i.val, by omega⟩ by
    have hid : S.image (trunc k le_rfl) = S := by
      have hfun : trunc k le_rfl = id := by ext h i; rfl
      rw [hfun, Finset.image_id]
    simpa [hid] using hpre k le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hle1 : (S.image (trunc 0 hn)).card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card :=
      Finset.card_le_univ _
    exact_mod_cast hle1.trans_eq (by simp)
  | succ n ih =>
    intro hn1
    have hn : n ≤ k := by omega
    let m : Fin k := ⟨n, hn1⟩
    let S₁ := S.image (trunc (n + 1) hn1)
    let S₀ := S.image (trunc n hn)
    let proj : (Fin (n + 1) → ℤ) → (Fin n → ℤ) := fun p i ↦ p ⟨i.val, by omega⟩
    have himg : S₁.image proj = S₀ := by rw [Finset.image_image]; rfl
    have hfib : ∀ q ∈ S₀, (((S₁.filter fun p ↦ proj p = q).card : ℕ) : ℝ) ≤ factor m := by
      intro q _
      let fib := S₁.filter fun p ↦ proj p = q
      let evalLast : (Fin (n + 1) → ℤ) → ℤ := fun p ↦ p (Fin.last n)
      have hinj : Set.InjOn evalLast (fib : Set (Fin (n + 1) → ℤ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, fib] at hp₁ hp₂
        ext i
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hi
        · exact (congr_fun hp₁.2 ⟨i.val, hi⟩).trans (congr_fun hp₂.2 ⟨i.val, hi⟩).symm
        · have hil : i = Fin.last n := Fin.ext hi
          rw [hil]; exact heq
      rw [← Finset.card_image_of_injOn hinj, le_min_iff]
      have hmem : ∀ z ∈ fib.image evalLast, ∃ h ∈ S, trunc (n + 1) hn1 h ∈ fib ∧ h m = z := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨h, hhS, rfl⟩
        exact ⟨h, hhS, hp, rfl⟩
      refine ⟨?_, ?_⟩
      · have hsub : fib.image evalLast ⊆ Finset.Icc (-⌊H m⌋) ⌊H m⌋ := by
          intro z hz
          rcases hmem z hz with ⟨h, hhS, _, rfl⟩
          exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hhS).1) m
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_Icc_neg_floor_le (hH m))
      · let Sq : ℝ := ∑ i : Fin n, c ⟨i.val, by omega⟩ * (q i : ℝ)
        refine card_filter_abs_linear_le (fib.image evalLast) (S := Sq) (hc m) (hδ_nn m) ?_
        intro z hz
        rcases hmem z hz with ⟨h, hhS, hp, rfl⟩
        have hhbox : h ∈ box := (Finset.mem_filter.mp hhS).1
        have hhsum : |∑ j : Fin k, c j * (h j : ℝ)| ≤ Δ := (Finset.mem_filter.mp hhS).2
        have hproj : proj (trunc (n + 1) hn1 h) = q := (Finset.mem_filter.mp hp).2
        have hSq : (∑ i : Fin n, c ⟨i.val, by omega⟩ * (h ⟨i.val, by omega⟩ : ℝ)) = Sq := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hqi : h ⟨i.val, by omega⟩ = q i := congr_fun hproj i
          rw [hqi]
        have hsplit := sum_fin_split_at hn1 (fun j : Fin k ↦ c j * (h j : ℝ))
        rw [hSq] at hsplit
        have htail : |∑ j : Fin k with n < j.val, c j * (h j : ℝ)| ≤
            ∑ j : Fin k with m.val < j.val, |c j| * H j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]; gcongr
          have hjIcc := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hhbox) j)
          rw [abs_le]
          have hfl : (⌊H j⌋ : ℝ) ≤ H j := Int.floor_le (H j)
          have hlo : -(⌊H j⌋ : ℝ) ≤ (h j : ℝ) := by exact_mod_cast hjIcc.1
          have hhi : (h j : ℝ) ≤ (⌊H j⌋ : ℝ) := by exact_mod_cast hjIcc.2
          exact ⟨by linarith, by linarith⟩
        calc |c m * (h m : ℝ) + Sq|
            = |(∑ j : Fin k, c j * (h j : ℝ)) - ∑ j : Fin k with n < j.val, c j * (h j : ℝ)| := by
                dsimp only [m]; rw [hsplit]; ring_nf
          _ ≤ |∑ j : Fin k, c j * (h j : ℝ)| +
                |∑ j : Fin k with n < j.val, c j * (h j : ℝ)| := abs_sub _ _
          _ ≤ Δ + ∑ j : Fin k with m.val < j.val, |c j| * H j := add_le_add hhsum htail
    have hsum_card : S₁.card = ∑ q ∈ S₀, (S₁.filter fun p ↦ proj p = q).card := by
      rw [← himg]; exact Finset.card_eq_sum_card_image proj S₁
    have hfac_nn : 0 ≤ factor m := by
      rw [le_min_iff]
      have := hH m; have := hc m; have := hδ_nn m
      exact ⟨by positivity, by positivity⟩
    calc (S₁.card : ℝ)
        = ∑ q ∈ S₀, (((S₁.filter fun p ↦ proj p = q).card : ℕ) : ℝ) := by
            rw [hsum_card]; push_cast; rfl
      _ ≤ ∑ _q ∈ S₀, factor m := Finset.sum_le_sum hfib
      _ = (S₀.card : ℝ) * factor m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ i : Fin n, factor ⟨i.val, by omega⟩) * factor m :=
            mul_le_mul_of_nonneg_right (ih hn) hfac_nn
      _ = ∏ i : Fin (n + 1), factor ⟨i.val, by omega⟩ := by
            rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, m]

/-! ### Generalized binomial coefficients and nearest-integer bounds -/

private lemma genBinom_succ (θ : ℝ) (j : ℕ) :
    genBinom θ (j + 1) = genBinom θ j * ((θ - (j : ℝ)) / ((j : ℝ) + 1)) := by
  rw [genBinom_def, genBinom_def, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

private lemma abs_genBinom_pos {θ : ℝ} (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (j : ℕ) :
    0 < |genBinom θ j| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [genBinom_succ, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (j : ℝ) + 1)]
    have hne : θ - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by simpa using hθ_nint (j : ℤ))
    exact mul_pos ih (div_pos (abs_pos.mpr hne) (by positivity))

private noncomputable def nearInt (θ : ℝ) : ℕ :=
  ⌊θ + 1 / 2⌋₊

private lemma two_le_nearInt {θ : ℝ} (hθ : 2 < θ) : 2 ≤ nearInt θ :=
  Nat.le_floor (by norm_num; linarith)

private lemma nearInt_sub_half_le {θ : ℝ} (hθ : 2 < θ) : (nearInt θ : ℝ) - 1 / 2 ≤ θ := by
  have h := Nat.floor_le (by linarith : 0 ≤ θ + 1 / 2)
  dsimp [nearInt] at *; linarith

private lemma lt_nearInt_add_half (θ : ℝ) : θ < (nearInt θ : ℝ) + 1 / 2 := by
  have h := Nat.lt_floor_add_one (θ + 1 / 2)
  dsimp [nearInt] at *; linarith

private lemma abs_sub_nearInt_le_half {θ : ℝ} (hθ : 2 < θ) : |θ - (nearInt θ : ℝ)| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [nearInt_sub_half_le hθ], by linarith [lt_nearInt_add_half θ]⟩

private lemma two_mul_nearInt_le {θ : ℝ} {k : ℕ} (hθ : 2 < θ) (hk : k = ⌊2 * θ⌋₊ + 1) :
    2 * nearInt θ ≤ k := by
  have h2N : 2 ≤ nearInt θ := two_le_nearInt hθ
  have hle : ((2 * nearInt θ - 1 : ℕ) : ℝ) ≤ 2 * θ := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [nearInt_sub_half_le hθ]
  have hfl : 2 * nearInt θ - 1 ≤ ⌊2 * θ⌋₊ := Nat.le_floor hle
  omega

private lemma sub_nonneg_of_lt_nearInt {θ : ℝ} (hθ : 2 < θ) {i : ℕ} (hi : i < nearInt θ) :
    0 ≤ θ - (i : ℝ) := by
  have hiN : (i : ℝ) + 1 ≤ (nearInt θ : ℝ) := by exact_mod_cast hi
  linarith [nearInt_sub_half_le hθ]

private lemma one_le_genBinom_of_lt_nearInt {θ : ℝ} (hθ : 2 < θ) {j : ℕ} (hj : j < nearInt θ) :
    1 ≤ genBinom θ j := by
  let M : ℕ := nearInt θ - 1
  have hN2 : 2 ≤ nearInt θ := two_le_nearInt hθ
  have hjM : j ≤ M := by omega
  have hdesc : ((M.descFactorial j : ℕ) : ℝ) ≤ ∏ i ∈ Finset.range j, (θ - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_le_prod_nonneg _ (fun i _ ↦ Nat.cast_nonneg _) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega : i ≤ M)]
    have hMcast : (M : ℝ) = (nearInt θ : ℝ) - 1 := by
      dsimp [M]; rw [Nat.cast_sub (by omega)]; norm_num
    linarith [nearInt_sub_half_le hθ]
  have hfac_le : j.factorial ≤ M.descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hjM)
  rw [genBinom_def, one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  exact (Nat.cast_le.mpr hfac_le).trans hdesc

private lemma abs_genBinom_nearInt_le_succ {θ : ℝ} (hθ : 2 < θ) :
    |genBinom θ (nearInt θ)| ≤ (nearInt θ : ℝ) + 1 := by
  let N := nearInt θ
  have hnn : 0 ≤ ∏ i ∈ Finset.range N, (θ - (i : ℝ)) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg_of_lt_nearInt hθ (Finset.mem_range.mp hi)
  have hdesc : (N + 1).descFactorial N = (N + 1).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right, mul_comm,
      ← Nat.factorial_succ]
  have hprod_le : (∏ i ∈ Finset.range N, (θ - (i : ℝ))) ≤ (((N + 1).factorial : ℕ) : ℝ) := by
    rw [← hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_le_prod_nonneg _ (fun i hi ↦ sub_nonneg_of_lt_nearInt hθ (Finset.mem_range.mp hi))
      fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [lt_nearInt_add_half θ]
  rw [genBinom_def, abs_div, abs_of_nonneg hnn, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))]
  exact hprod_le.trans_eq (by rw [Nat.factorial_succ]; push_cast; ring)

private lemma abs_genBinom_nearInt_le_of_mul {θ c : ℝ} (hθ : 2 < θ)
    (hfac : ∀ i < nearInt θ, θ - (i : ℝ) ≤ ((nearInt θ - i : ℕ) : ℝ) * c) :
    |genBinom θ (nearInt θ)| ≤ c ^ nearInt θ := by
  let N := nearInt θ
  have hnn : 0 ≤ ∏ i ∈ Finset.range N, (θ - (i : ℝ)) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg_of_lt_nearInt hθ (Finset.mem_range.mp hi)
  have h1 : (N.factorial : ℝ) * c ^ N = ∏ i ∈ Finset.range N, (((N - i : ℕ) : ℝ) * c) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hprod_le : (∏ i ∈ Finset.range N, (θ - (i : ℝ))) ≤ (N.factorial : ℝ) * c ^ N := by
    rw [h1]
    exact prod_le_prod_nonneg _ (fun i hi ↦ sub_nonneg_of_lt_nearInt hθ (Finset.mem_range.mp hi))
      fun i hi ↦ hfac i (Finset.mem_range.mp hi)
  rw [genBinom_def, abs_div, abs_of_nonneg hnn, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))]
  linarith

private lemma abs_genBinom_le_of_gt_nearInt {θ : ℝ} (hθ : 2 < θ) {j : ℕ} (hj : nearInt θ < j) :
    |genBinom θ j| ≤ |θ - (nearInt θ : ℝ)| := by
  obtain ⟨d, rfl⟩ : ∃ d, j = nearInt θ + 1 + d := ⟨j - (nearInt θ + 1), by omega⟩
  induction d with
  | zero =>
    simp only [add_zero]
    have hpos : 0 < (nearInt θ : ℝ) + 1 := by positivity
    rw [genBinom_succ, abs_mul, abs_div, abs_of_pos hpos]
    calc |genBinom θ (nearInt θ)| * (|θ - (nearInt θ : ℝ)| / ((nearInt θ : ℝ) + 1))
        ≤ ((nearInt θ : ℝ) + 1) * (|θ - (nearInt θ : ℝ)| / ((nearInt θ : ℝ) + 1)) := by
            gcongr; exact abs_genBinom_nearInt_le_succ hθ
      _ = |θ - (nearInt θ : ℝ)| := mul_div_cancel₀ _ hpos.ne'
  | succ d ih =>
    let m : ℕ := nearInt θ + 1 + d
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    rw [Nat.add_succ, genBinom_succ, abs_mul, abs_div, abs_of_pos hm_pos]
    have hratio : |θ - (m : ℝ)| / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm_pos, abs_le]
      have hm_ge : (nearInt θ : ℝ) + 1 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
      exact ⟨by linarith, by linarith [lt_nearInt_add_half θ]⟩
    exact (mul_le_mul (ih (by omega)) hratio (by positivity) (abs_nonneg _)).trans_eq (mul_one _)

/-! ### Scale parameters, geometric tail decay, and telescoping product -/

private noncomputable def azTerm (θ P : ℝ) (j : ℕ) : ℝ :=
  |genBinom θ j| * P ^ (θ - (j : ℝ))

private noncomputable def azBox (P : ℝ) (t j : ℕ) : ℝ :=
  (t : ℝ) * P ^ ((j : ℝ) / 2)

private lemma five_le_of_eq_floor {θ : ℝ} {k : ℕ} (hθ : 2 < θ) (hk : k = ⌊2 * θ⌋₊ + 1) :
    5 ≤ k := by
  have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
  omega

private lemma four_lt_of_pow_le {P : ℝ} {k : ℕ} (hk5 : 5 ≤ k) (hP : (k : ℝ) ^ (2 * k) ≤ P) :
    4 < P := by
  have hnat : 5 ^ 10 ≤ k ^ (2 * k) :=
    (Nat.pow_le_pow_left hk5 10).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : (5 : ℝ) ^ 10 ≤ P := (by exact_mod_cast hnat : (5 : ℝ) ^ 10 ≤ _).trans hP
  norm_num at h5; linarith

private lemma pow_k_le_rpow_half {P : ℝ} {k : ℕ} (hP : (k : ℝ) ^ (2 * k) ≤ P) :
    (k : ℝ) ^ k ≤ P ^ ((1 : ℝ) / 2) := by
  have hsq : ((k : ℝ) ^ k) ^ (2 : ℕ) = (k : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  calc (k : ℝ) ^ k
      = (((k : ℝ) ^ k) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
    _ = ((k : ℝ) ^ (2 * k)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_ofNat, hsq]
    _ ≤ P ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hP (by positivity)

private lemma five_mul_le_pow_k {k : ℕ} (hk5 : 5 ≤ k) : 5 * (k : ℝ) ≤ (k : ℝ) ^ k := by
  have hnat : 5 * k ≤ k ^ k := by
    calc 5 * k ≤ k * k := Nat.mul_le_mul_right k hk5
      _ = k ^ 2 := (sq k).symm
      _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hnat

private lemma azTerm_mul_azBox_succ_eq {θ P : ℝ} (hP : 0 < P) (t j : ℕ) :
    azTerm θ P (j + 1) * azBox P t (j + 1) =
      azTerm θ P j * (|θ - (j : ℝ)| / ((j : ℝ) + 1)) * (t : ℝ) *
        P ^ (((j : ℝ) - 1) / 2) := by
  dsimp [azTerm, azBox]
  rw [genBinom_succ, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (j : ℝ) + 1)]
  have hexp : P ^ (θ - ((j + 1 : ℕ) : ℝ)) * P ^ (((j + 1 : ℕ) : ℝ) / 2) =
      P ^ (θ - (j : ℝ)) * P ^ (((j : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hP, ← Real.rpow_add hP]; congr 1; push_cast; ring
  calc |genBinom θ j| * (|θ - (j : ℝ)| / ((j : ℝ) + 1)) *
          P ^ (θ - ((j + 1 : ℕ) : ℝ)) * ((t : ℝ) * P ^ (((j + 1 : ℕ) : ℝ) / 2))
      = |genBinom θ j| * (|θ - (j : ℝ)| / ((j : ℝ) + 1)) * (t : ℝ) *
          (P ^ (θ - ((j + 1 : ℕ) : ℝ)) * P ^ (((j + 1 : ℕ) : ℝ) / 2)) := by ring
    _ = |genBinom θ j| * P ^ (θ - (j : ℝ)) * (|θ - (j : ℝ)| / ((j : ℝ) + 1)) * (t : ℝ) *
          P ^ (((j : ℝ) - 1) / 2) := by rw [hexp]; ring

private lemma azTerm_mul_azBox_succ_le_half {θ P : ℝ} {k t j : ℕ} (hθ : 2 < θ)
    (hk2 : 2 * θ < (k : ℝ)) (hk5 : 5 ≤ k) (hP : (k : ℝ) ^ (2 * k) ≤ P)
    (hj1 : 1 ≤ j) (hjk : j < k) :
    azTerm θ P (j + 1) * azBox P t (j + 1) ≤ (1 / 2 : ℝ) * (azTerm θ P j * azBox P t j) := by
  have hP_pos : 0 < P := by linarith [four_lt_of_pow_le hk5 hP]
  have hrec : azTerm θ P (j + 1) * azBox P t (j + 1) =
      (azTerm θ P j * azBox P t j) * ((|θ - (j : ℝ)| / ((j : ℝ) + 1)) * P ^ (-(1 / 2 : ℝ))) := by
    rw [azTerm_mul_azBox_succ_eq hP_pos t j]
    dsimp [azBox]
    have hexp : P ^ (((j : ℝ) - 1) / 2) = P ^ ((j : ℝ) / 2) * P ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hP_pos]; congr 1; ring
    rw [hexp]; ring
  rw [hrec, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by dsimp [azTerm, azBox]; positivity)
  have habs_lt : |θ - (j : ℝ)| ≤ (k : ℝ) := by
    have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv_le : |θ - (j : ℝ)| / ((j : ℝ) + 1) ≤ (k : ℝ) / 2 := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    exact (div_le_div_of_nonneg_right habs_lt (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hj2)
  have hPrpow : P ^ (-(1 / 2 : ℝ)) ≤ 1 / (5 * (k : ℝ)) := by
    rw [Real.rpow_neg hP_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((five_mul_le_pow_k hk5).trans (pow_k_le_rpow_half hP))
  calc (|θ - (j : ℝ)| / ((j : ℝ) + 1)) * P ^ (-(1 / 2 : ℝ))
      ≤ ((k : ℝ) / 2) * (1 / (5 * (k : ℝ))) :=
          mul_le_mul hdiv_le hPrpow (by positivity) (by positivity)
    _ = (1 / 10 : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          field_simp; ring
    _ ≤ 1 / 2 := by norm_num

private lemma sum_Ico_azTerm_le {θ P : ℝ} {k t m : ℕ} (hθ : 2 < θ) (hk2 : 2 * θ < (k : ℝ))
    (hk5 : 5 ≤ k) (hP : (k : ℝ) ^ (2 * k) ≤ P) (hm1 : 1 ≤ m) (hmk : m < k) :
    (∑ j ∈ Finset.Ico (m + 1) (k + 1), azTerm θ P j * azBox P t j) ≤
      2 * (azTerm θ P (m + 1) * azBox P t (m + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, k = m + 1 + d := ⟨k - (m + 1), by omega⟩
  revert m
  induction d with
  | zero =>
    intro m _ _ hd
    subst hd
    rw [add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hP_pos : 0 < P := by linarith [four_lt_of_pow_le hk5 hP]
    have hnn : 0 ≤ azTerm θ P (m + 1) * azBox P t (m + 1) := by dsimp [azTerm, azBox]; positivity
    linarith
  | succ d ih =>
    intro m hm1 _ hd
    rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : m + 1 < k + 1),
      Finset.sum_insert (by simp)]
    have htail := ih (m := m + 1) (by omega) (by omega) (by omega)
    have hstep := azTerm_mul_azBox_succ_le_half (t := t) hθ hk2 hk5 hP (j := m + 1)
      (by omega) (by omega)
    linarith

private lemma prod_telescoping_div (u a : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) (ha : ∀ m, a m ≠ 0) :
    (∏ m ∈ Finset.Ico 1 (r + 1), u m / a m) =
      (u r / a 1) * ∏ m ∈ Finset.Ico 1 r, u m / a (m + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction d with
  | zero => simp
  | succ d ih =>
    have hlhs := Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1 + 1) (fun m ↦ u m / a m)
    have hrhs := Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ u m / a (m + 1))
    rw [hlhs, ih, hrhs]
    have h1 : a 1 ≠ 0 := ha 1
    have hd2 : a (d + 1 + 1) ≠ 0 := ha (d + 1 + 1)
    field_simp

private lemma prod_eight_mul_rpow {P : ℝ} (hP : 0 < P) (t : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    (∏ j ∈ Finset.Ico 2 (k + 1), (8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) =
      (8 * (t : ℝ)) ^ (k - 1) * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - 1 / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  clear hk1
  induction d with
  | zero =>
    simp only [Nat.reduceAdd, Finset.Ico_self, Finset.prod_empty, one_mul, Nat.cast_ofNat]
    norm_num
  | succ d ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    have hexp : P ^ ((((d + 1) * (d + 1 + 1) : ℕ) : ℝ) / 4 - 1 / 2) *
        P ^ (((d + 1 + 1 : ℕ) : ℝ) / 2) =
        P ^ ((((d + 1 + 1) * (d + 1 + 1 + 1) : ℕ) : ℝ) / 4 - 1 / 2) := by
      rw [← Real.rpow_add hP]; congr 1; push_cast; ring
    calc (8 * (t : ℝ)) ^ d * P ^ ((((d + 1) * (d + 1 + 1) : ℕ) : ℝ) / 4 - 1 / 2) *
            (8 * (t : ℝ) * P ^ (((d + 1 + 1 : ℕ) : ℝ) / 2))
        = (8 * (t : ℝ)) ^ (d + 1) *
            (P ^ ((((d + 1) * (d + 1 + 1) : ℕ) : ℝ) / 4 - 1 / 2) *
              P ^ (((d + 1 + 1 : ℕ) : ℝ) / 2)) := by rw [pow_succ]; ring
      _ = (8 * (t : ℝ)) ^ (d + 1) *
            P ^ ((((d + 1 + 1) * (d + 1 + 1 + 1) : ℕ) : ℝ) / 4 - 1 / 2) := by rw [hexp]

/-! ### Stopping-index analysis -/

private lemma not_stop_of_lt_nearInt {θ P : ℝ} {k t m : ℕ} (hθ : 2 < θ)
    (hk : k = ⌊2 * θ⌋₊ + 1) (ht : 1 ≤ t) (hP : (k : ℝ) ^ (2 * k) ≤ P)
    (hm1 : 1 ≤ m) (hmN : m < nearInt θ) :
    azTerm θ P m + 4 * (t : ℝ) ≤ 4 * (azTerm θ P (m + 1) * azBox P t (m + 1)) := by
  have hk5 : 5 ≤ k := five_le_of_eq_floor hθ hk
  have hP4 : 4 < P := four_lt_of_pow_le hk5 hP
  have hP_pos : 0 < P := by linarith
  have hP_gt1 : 1 ≤ P := by linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have ha1 : azTerm θ P 1 = θ * P ^ (θ - 1) := by
      dsimp [azTerm]; simp [abs_of_pos (by linarith : 0 < θ)]
    have ha2 : 4 * (azTerm θ P 2 * azBox P t 2) =
        2 * θ * (θ - 1) * (t : ℝ) * P ^ (θ - 1) := by
      rw [azTerm_mul_azBox_succ_eq hP_pos t 1, ha1]
      norm_num
      rw [abs_of_pos (by linarith : 0 < θ - 1)]
      ring
    rw [ha1, ha2]
    have hPrpow : 4 ≤ P ^ (θ - 1) := by
      have hP1 : P ^ (1 : ℝ) ≤ P ^ (θ - 1) := Real.rpow_le_rpow_of_exponent_le hP_gt1 (by linarith)
      rw [Real.rpow_one] at hP1; linarith
    have h8 : 8 ≤ θ * P ^ (θ - 1) := by nlinarith
    have h4t : 4 * (t : ℝ) ≤ θ * P ^ (θ - 1) * (t : ℝ) := by nlinarith
    have h1t : θ * P ^ (θ - 1) ≤ θ * P ^ (θ - 1) * (t : ℝ) :=
      le_mul_of_one_le_right (by positivity) ht1
    have hθ1 : 2 * (θ * P ^ (θ - 1) * (t : ℝ)) ≤ 2 * θ * (θ - 1) * (t : ℝ) * P ^ (θ - 1) := by
      have hnn : 0 ≤ θ * P ^ (θ - 1) * (t : ℝ) := by positivity
      nlinarith
    linarith
  · have h2N : 2 * nearInt θ ≤ k := two_mul_nearInt_le hθ hk
    have hm_add : (m : ℝ) + 1 ≤ (nearInt θ : ℝ) := by exact_mod_cast hmN
    have hθm : 1 / 2 ≤ θ - (m : ℝ) := by linarith [nearInt_sub_half_le hθ]
    have ham_ge1 : 1 ≤ azTerm θ P m := by
      dsimp [azTerm]
      have hb1 : 1 ≤ |genBinom θ m| :=
        (one_le_genBinom_of_lt_nearInt hθ hmN).trans (le_abs_self _)
      have hPr1 : 1 ≤ P ^ (θ - (m : ℝ)) := Real.one_le_rpow hP_gt1 (by linarith)
      nlinarith
    have hPm : 5 * (k : ℝ) ≤ P ^ (((m : ℝ) - 1) / 2) := by
      have hm_exp : (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      exact (five_mul_le_pow_k hk5).trans
        ((pow_k_le_rpow_half hP).trans (Real.rpow_le_rpow_of_exponent_le hP_gt1 hm_exp))
    have hdiv_ge : 1 / (2 * (k : ℝ)) ≤ |θ - (m : ℝ)| / ((m : ℝ) + 1) := by
      have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ k)
      calc 1 / (2 * (k : ℝ)) = (1 / 2 : ℝ) / (k : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmk
        _ ≤ |θ - (m : ℝ)| / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_right (hθm.trans (le_abs_self _)) (by positivity)
    have hprod_ge : (5 / 2 : ℝ) ≤ (|θ - (m : ℝ)| / ((m : ℝ) + 1)) * P ^ (((m : ℝ) - 1) / 2) := by
      calc (5 / 2 : ℝ) = (1 / (2 * (k : ℝ))) * (5 * (k : ℝ)) := by
              have : (k : ℝ) ≠ 0 := by positivity
              field_simp
        _ ≤ (|θ - (m : ℝ)| / ((m : ℝ) + 1)) * P ^ (((m : ℝ) - 1) / 2) :=
              mul_le_mul hdiv_ge hPm (by positivity) (by positivity)
    rw [azTerm_mul_azBox_succ_eq hP_pos t m]
    have h10 : 10 * (t : ℝ) * azTerm θ P m ≤
        4 * (azTerm θ P m * (|θ - (m : ℝ)| / ((m : ℝ) + 1)) * (t : ℝ) *
          P ^ (((m : ℝ) - 1) / 2)) := by
      calc 10 * (t : ℝ) * azTerm θ P m
          = 4 * (azTerm θ P m * (t : ℝ)) * (5 / 2 : ℝ) := by ring
        _ ≤ 4 * (azTerm θ P m * (t : ℝ)) *
              ((|θ - (m : ℝ)| / ((m : ℝ) + 1)) * P ^ (((m : ℝ) - 1) / 2)) :=
              mul_le_mul_of_nonneg_left hprod_ge (by dsimp [azTerm]; positivity)
        _ = 4 * (azTerm θ P m * (|θ - (m : ℝ)| / ((m : ℝ) + 1)) * (t : ℝ) *
              P ^ (((m : ℝ) - 1) / 2)) := by ring
    nlinarith

private lemma azTerm_nearInt_le_of_stop {θ P : ℝ} {k t : ℕ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hk : k = ⌊2 * θ⌋₊ + 1) (ht : 1 ≤ t)
    (hP : (k : ℝ) ^ (2 * k) ≤ P)
    (hstop : 4 * (azTerm θ P (nearInt θ + 1) * azBox P t (nearInt θ + 1)) <
      azTerm θ P (nearInt θ) + 4 * (t : ℝ)) :
    azTerm θ P (nearInt θ) ≤ 4 * (t : ℝ) := by
  let N := nearInt θ
  have hk5 : 5 ≤ k := five_le_of_eq_floor hθ hk
  have hP4 : 4 < P := four_lt_of_pow_le hk5 hP
  have hP_pos : 0 < P := by linarith
  have hP_gt1 : 1 ≤ P := by linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h2N : 2 * N ≤ k := two_mul_nearInt_le hθ hk
  have hN2 : 2 ≤ N := two_le_nearInt hθ
  by_contra! hgt4
  have hlt2a : 4 * (azTerm θ P (N + 1) * azBox P t (N + 1)) < 2 * azTerm θ P N := by linarith
  rcases lt_or_gt_of_ne (by simpa using hθ_nint (N : ℤ) : θ ≠ (N : ℝ)) with hltN | hgtN
  · have hbN : |genBinom θ N| ≤ 1 := by
      refine (abs_genBinom_nearInt_le_of_mul (c := 1) hθ fun i hi ↦ ?_).trans_eq (one_pow N)
      rw [mul_one, Nat.cast_sub (by omega)]; linarith
    have hPr : P ^ (θ - (N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP_gt1 (by linarith)
    have haN : azTerm θ P N ≤ 1 :=
      (mul_le_mul hbN hPr (by positivity) zero_le_one).trans_eq (mul_one 1)
    linarith
  · let ε : ℝ := θ - (N : ℝ)
    have hε_pos : 0 < ε := sub_pos.mpr hgtN
    have haN_pos : 0 < azTerm θ P N :=
      mul_pos (abs_genBinom_pos hθ_nint N) (Real.rpow_pos_of_pos hP_pos _)
    rw [azTerm_mul_azBox_succ_eq hP_pos t N, abs_of_pos hε_pos] at hlt2a
    have hPN : P ^ ((1 : ℝ) / 2) ≤ P ^ (((N : ℝ) - 1) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hP_gt1 ?_
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hε_lt : ε ≤ (k : ℝ) / (2 * P ^ ((1 : ℝ) / 2)) := by
      have h1 : 4 * (ε / ((N : ℝ) + 1)) * (t : ℝ) * P ^ (((N : ℝ) - 1) / 2) ≤ 2 :=
        le_of_mul_le_mul_left (a := azTerm θ P N) (by linarith) haN_pos
      have hNk : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
      have h2 : 4 * (ε / (k : ℝ)) * 1 * P ^ ((1 : ℝ) / 2) ≤
          4 * (ε / ((N : ℝ) + 1)) * (t : ℝ) * P ^ (((N : ℝ) - 1) / 2) := by gcongr
      have h3 : 4 * (ε / (k : ℝ)) * P ^ ((1 : ℝ) / 2) ≤ 2 := by linarith
      rw [le_div_iff₀ (by positivity)]
      have h4 : 4 * ε * P ^ ((1 : ℝ) / 2) ≤ 2 * (k : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        calc 4 * ε * P ^ ((1 : ℝ) / 2)
            = (4 * (ε / (k : ℝ)) * P ^ ((1 : ℝ) / 2)) * (k : ℝ) := by field_simp
          _ ≤ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hNε : (N : ℝ) * ε ≤ 1 / 2 := by
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
      have hk2_le : (k : ℝ) * (k : ℝ) ≤ P ^ ((1 : ℝ) / 2) := by
        have hnat : k * k ≤ k ^ k :=
          (sq k).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)
        exact (by exact_mod_cast hnat : (k : ℝ) * (k : ℝ) ≤ _).trans (pow_k_le_rpow_half hP)
      calc (N : ℝ) * ε ≤ (k : ℝ) * ((k : ℝ) / (2 * P ^ ((1 : ℝ) / 2))) :=
            mul_le_mul hNk hε_lt hε_pos.le (by positivity)
        _ = ((k : ℝ) * (k : ℝ)) / (2 * P ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ P ^ ((1 : ℝ) / 2) / (2 * P ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 1 / 2 := by
            have hPh_ne : P ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
            field_simp
    have hP_quarter : 5 * (k : ℝ) ≤ P ^ ((1 : ℝ) / 4) := by
      have hk8 : (k : ℝ) ^ 8 ≤ P :=
        (by exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega) : k ^ 8 ≤ k ^ (2 * k)) :
          (k : ℝ) ^ 8 ≤ _).trans hP
      have hk2_q : (k : ℝ) ^ (2 : ℕ) ≤ P ^ ((1 : ℝ) / 4) := by
        calc (k : ℝ) ^ (2 : ℕ)
            = (((k : ℝ) ^ (2 : ℕ)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
          _ = ((k : ℝ) ^ 8) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_ofNat, ← pow_mul]
          _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hk8 (by positivity)
      have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      exact (by nlinarith : 5 * (k : ℝ) ≤ (k : ℝ) ^ (2 : ℕ)).trans hk2_q
    have hlogP : ε * Real.log P ≤ 2 / 5 := by
      have hq_pos : 0 < P ^ ((1 : ℝ) / 4) := by positivity
      have hlog_q : Real.log P ≤ 4 * P ^ ((1 : ℝ) / 4) := by
        have h1 := Real.log_le_sub_one_of_pos hq_pos
        rw [Real.log_rpow hP_pos] at h1; linarith
      have hsq_q : P ^ ((1 : ℝ) / 4) * P ^ ((1 : ℝ) / 4) = P ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      calc ε * Real.log P
          ≤ ((k : ℝ) / (2 * P ^ ((1 : ℝ) / 2))) * (4 * P ^ ((1 : ℝ) / 4)) :=
              mul_le_mul hε_lt hlog_q (Real.log_nonneg hP_gt1) (by positivity)
        _ = 2 * (k : ℝ) / P ^ ((1 : ℝ) / 4) := by
              rw [← hsq_q]
              have hq_ne := hq_pos.ne'
              field_simp; ring
        _ ≤ 2 * (k : ℝ) / (5 * (k : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hP_quarter
        _ = 2 / 5 := by
              have hk_ne : (k : ℝ) ≠ 0 := by positivity
              field_simp
    have hbN_exp : |genBinom θ N| ≤ Real.exp ((N : ℝ) * ε) := by
      have hpow : |genBinom θ N| ≤ (ε + 1) ^ N := by
        refine abs_genBinom_nearInt_le_of_mul hθ fun i hi ↦ ?_
        have h1le : (1 : ℝ) ≤ ((N - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - i)
        have hsub : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
        calc θ - (i : ℝ) = ((N - i : ℕ) : ℝ) + ε := by rw [hsub]; dsimp [ε]; ring
          _ ≤ ((N - i : ℕ) : ℝ) * (ε + 1) := by nlinarith
      exact hpow.trans ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε) N).trans_eq
        (Real.exp_nat_mul ε N).symm)
    have haN_lt4 : azTerm θ P N < 4 := by
      have hPr_exp : P ^ (θ - (N : ℝ)) = Real.exp (ε * Real.log P) := by
        rw [Real.rpow_def_of_pos hP_pos]; dsimp [ε]; ring_nf
      have haN_exp : azTerm θ P N ≤ Real.exp (9 / 10) := by
        dsimp [azTerm]; rw [hPr_exp]
        calc |genBinom θ N| * Real.exp (ε * Real.log P)
            ≤ Real.exp ((N : ℝ) * ε) * Real.exp (ε * Real.log P) :=
                mul_le_mul_of_nonneg_right hbN_exp (Real.exp_pos _).le
          _ = Real.exp ((N : ℝ) * ε + ε * Real.log P) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (9 / 10) := Real.exp_le_exp.mpr (by linarith)
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hm : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hpos := Real.exp_pos (1 / 2)
        nlinarith
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hsplit : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        rw [hsplit]; nlinarith [Real.exp_pos (1 / 2)]
      have hlt1 : Real.exp (9 / 10) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    linarith

private lemma prod_min_az_le {θ P : ℝ} {k t : ℕ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hk : k = ⌊2 * θ⌋₊ + 1) (ht : 1 ≤ t)
    (hP : (k : ℝ) ^ (2 * k) ≤ P) :
    let δ1 : ℕ → ℝ := fun m ↦
      2 * (t : ℝ) + ∑ j ∈ Finset.Ico (m + 1) (k + 1), azTerm θ P j * azBox P t j
    (∏ m ∈ Finset.Ico 1 (k + 1), min (2 * azBox P t m + 1) (2 * δ1 m / azTerm θ P m + 1)) ≤
      4 * ((8 * (t : ℝ)) ^ k) * P ^ ((k * (k + 1) : ℝ) / 4 - θ + 1 / 2) := by
  classical
  intro δ1
  have hk5 : 5 ≤ k := five_le_of_eq_floor hθ hk
  have hk2 : 2 * θ < (k : ℝ) := by
    rw [hk, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
  have hP4 : 4 < P := four_lt_of_pow_le hk5 hP
  have hP_pos : 0 < P := by linarith
  have hP_gt1 : 1 ≤ P := by linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ha_pos : ∀ m, 0 < azTerm θ P m := fun m ↦
    mul_pos (abs_genBinom_pos hθ_nint m) (Real.rpow_pos_of_pos hP_pos _)
  have hmin_nn : ∀ m, 0 ≤ min (2 * azBox P t m + 1) (2 * δ1 m / azTerm θ P m + 1) := by
    intro m; rw [le_min_iff]
    have hδ_nn : 0 ≤ δ1 m := add_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ by dsimp [azTerm, azBox]; positivity)
    have := ha_pos m
    exact ⟨by dsimp [azBox]; positivity, by positivity⟩
  let Q (m : ℕ) : Prop := 4 * (azTerm θ P (m + 1) * azBox P t (m + 1)) < azTerm θ P m + 4 * (t : ℝ)
  have hN_two : 2 * nearInt θ ≤ k := two_mul_nearInt_le hθ hk
  have hN2 : 2 ≤ nearInt θ := two_le_nearInt hθ
  have hQk1 : Q (k - 1) := by
    dsimp [Q]
    rw [show k - 1 + 1 = k by omega]
    have hbk : |genBinom θ k| ≤ 1 / 2 :=
      (abs_genBinom_le_of_gt_nearInt hθ (by omega)).trans (abs_sub_nearInt_le_half hθ)
    have hPk : P ^ (θ - (k : ℝ)) * P ^ ((k : ℝ) / 2) ≤ 1 := by
      rw [← Real.rpow_add hP_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP_gt1 (by linarith)
    have h4ak : 4 * (azTerm θ P k * azBox P t k) ≤ 2 * (t : ℝ) := by
      dsimp [azTerm, azBox]
      calc 4 * (|genBinom θ k| * P ^ (θ - (k : ℝ)) * ((t : ℝ) * P ^ ((k : ℝ) / 2)))
          = 4 * (t : ℝ) * (|genBinom θ k| * (P ^ (θ - (k : ℝ)) * P ^ ((k : ℝ) / 2))) := by ring
        _ ≤ 4 * (t : ℝ) * ((1 / 2 : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hbk hPk (by positivity) (by norm_num))
                (by positivity)
        _ = 2 * (t : ℝ) := by ring
    linarith [ha_pos (k - 1)]
  have hexQ : ∃ m, 1 ≤ m ∧ m ≤ k - 1 ∧ Q m := ⟨k - 1, by omega, le_rfl, hQk1⟩
  let r : ℕ := Nat.find hexQ
  obtain ⟨hr1, hrk1, hQr⟩ := Nat.find_spec hexQ
  have hminQ : ∀ m, 1 ≤ m → m < r → ¬ Q m := fun m hm1 hmr hQm ↦
    Nat.find_min hexQ hmr ⟨hm1, by omega, hQm⟩
  let u : ℕ → ℝ := fun m ↦
    azTerm θ P m + 4 * (t : ℝ) + 4 * (azTerm θ P (m + 1) * azBox P t (m + 1))
  have hsplit_prod : (∏ m ∈ Finset.Ico 1 (k + 1),
      min (2 * azBox P t m + 1) (2 * δ1 m / azTerm θ P m + 1)) ≤
      (∏ m ∈ Finset.Ico 1 (r + 1), u m / azTerm θ P m) *
        ∏ j ∈ Finset.Ico (r + 1) (k + 1), ((8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) := by
    rw [← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ k + 1)]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun j _ ↦ hmin_nn j)
      (Finset.prod_nonneg fun m _ ↦ by dsimp [u, azTerm, azBox]; positivity)
    · refine prod_le_prod_nonneg _ (fun m _ ↦ hmin_nn m) fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      refine (min_le_right _ _).trans ?_
      have hδ_le : δ1 m ≤ 2 * (t : ℝ) + 2 * (azTerm θ P (m + 1) * azBox P t (m + 1)) := by
        dsimp [δ1]; gcongr; exact sum_Ico_azTerm_le hθ hk2 hk5 hP hm.1 (by omega)
      have hm_pos := ha_pos m
      have hne := hm_pos.ne'
      calc 2 * δ1 m / azTerm θ P m + 1
          ≤ 2 * (2 * (t : ℝ) + 2 * (azTerm θ P (m + 1) * azBox P t (m + 1))) /
              azTerm θ P m + 1 := by gcongr
        _ = u m / azTerm θ P m := by dsimp [u]; field_simp; ring
    · refine prod_le_prod_nonneg _ (fun j _ ↦ hmin_nn j) fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      refine (min_le_left _ _).trans ?_
      dsimp [azBox]
      have hPj : 1 ≤ P ^ ((j : ℝ) / 2) := Real.one_le_rpow hP_gt1 (by positivity)
      nlinarith
  have hmid_le : (∏ m ∈ Finset.Ico 1 r, u m / azTerm θ P (m + 1)) ≤
      ∏ j ∈ Finset.Ico 2 (r + 1), ((8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) := by
    rw [← Finset.prod_Ico_add' (fun j : ℕ ↦ (8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) 1 r 1]
    refine prod_le_prod_nonneg _ (fun m _ ↦ by dsimp [u, azTerm, azBox]; positivity) fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hnQ := hminQ m hm.1 hm.2
    dsimp [Q] at hnQ
    rw [div_le_iff₀ (ha_pos (m + 1))]
    dsimp [u, azBox] at hnQ ⊢; nlinarith
  have hur_div : u r / azTerm θ P 1 ≤ 4 * (8 * (t : ℝ)) * P ^ (1 - θ) := by
    have hrN : nearInt θ ≤ r := by
      by_contra! hlt
      have hnQ := not_stop_of_lt_nearInt hθ hk ht hP hr1 hlt
      dsimp [Q] at hQr; linarith
    have har_le : azTerm θ P r ≤ 4 * (t : ℝ) := by
      rcases eq_or_lt_of_le hrN with heq | hgt
      · rw [← heq]; exact azTerm_nearInt_le_of_stop hθ hθ_nint hk ht hP (heq ▸ hQr)
      · have hbr : |genBinom θ r| ≤ 1 / 2 :=
          (abs_genBinom_le_of_gt_nearInt hθ hgt).trans (abs_sub_nearInt_le_half hθ)
        have hr_ge : (nearInt θ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hgt
        have hPr : P ^ (θ - (r : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hP_gt1 (by linarith [lt_nearInt_add_half θ])
        dsimp [azTerm]
        exact (mul_le_mul hbr hPr (by positivity) (by norm_num)).trans (by linarith)
    have hur_le : u r ≤ 32 * (t : ℝ) * θ := by dsimp [u]; dsimp [Q] at hQr; nlinarith
    have ha1_eq : azTerm θ P 1 = θ * P ^ (θ - 1) := by
      dsimp [azTerm]; simp [abs_of_pos (by linarith : 0 < θ)]
    rw [ha1_eq, div_le_iff₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos hP_pos _))]
    have hexp_cancel : P ^ (1 - θ) * P ^ (θ - 1) = 1 := by
      rw [← Real.rpow_add hP_pos, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
    calc u r ≤ 32 * (t : ℝ) * θ := hur_le
      _ = 4 * (8 * (t : ℝ)) * P ^ (1 - θ) * (θ * P ^ (θ - 1)) := by
            linear_combination 32 * (t : ℝ) * θ * hexp_cancel.symm
  calc (∏ m ∈ Finset.Ico 1 (k + 1), min (2 * azBox P t m + 1) (2 * δ1 m / azTerm θ P m + 1))
      ≤ (u r / azTerm θ P 1) * (∏ m ∈ Finset.Ico 1 r, u m / azTerm θ P (m + 1)) *
          ∏ j ∈ Finset.Ico (r + 1) (k + 1), ((8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) := by
          rw [← prod_telescoping_div u (azTerm θ P) hr1 (fun m ↦ (ha_pos m).ne')]
          exact hsplit_prod
    _ ≤ (4 * (8 * (t : ℝ)) * P ^ (1 - θ)) *
          (∏ j ∈ Finset.Ico 2 (r + 1), ((8 * (t : ℝ)) * P ^ ((j : ℝ) / 2))) *
          ∏ j ∈ Finset.Ico (r + 1) (k + 1), ((8 * (t : ℝ)) * P ^ ((j : ℝ) / 2)) := by
          refine mul_le_mul (mul_le_mul hur_div hmid_le ?_ (by positivity)) le_rfl
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
          exact Finset.prod_nonneg fun m _ ↦ by dsimp [u, azTerm, azBox]; positivity
    _ = (4 * (8 * (t : ℝ)) * P ^ (1 - θ)) *
          ((8 * (t : ℝ)) ^ (k - 1) * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - 1 / 2)) := by
          rw [mul_assoc, Finset.prod_Ico_consecutive _ (by omega) (by omega),
            prod_eight_mul_rpow hP_pos t (by omega)]
    _ = 4 * ((8 * (t : ℝ)) ^ k) * P ^ ((k * (k + 1) : ℝ) / 4 - θ + 1 / 2) := by
          have hk_pow : (8 * (t : ℝ)) * (8 * (t : ℝ)) ^ (k - 1) = (8 * (t : ℝ)) ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
          have hexp_add : P ^ (1 - θ) * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - 1 / 2) =
              P ^ ((k * (k + 1) : ℝ) / 4 - θ + 1 / 2) := by
            rw [← Real.rpow_add hP_pos]; congr 1; push_cast; ring
          calc (4 * (8 * (t : ℝ)) * P ^ (1 - θ)) *
                  ((8 * (t : ℝ)) ^ (k - 1) * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - 1 / 2))
              = 4 * ((8 * (t : ℝ)) * (8 * (t : ℝ)) ^ (k - 1)) *
                  (P ^ (1 - θ) * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - 1 / 2)) := by ring
            _ = 4 * ((8 * (t : ℝ)) ^ k) * P ^ ((k * (k + 1) : ℝ) / 4 - θ + 1 / 2) := by
                  rw [hk_pow, hexp_add]

/-! ### Main box count theorem -/

/-- For non-integral $\theta > 2$, $k = \lfloor 2\theta \rfloor + 1$, $t \ge 1$, and
$P \ge k^{2k}$, the number of integer tuples $\mathbf{h} \in \mathbb{Z}^k$ with
$|h_j| \le t P^{j/2}$ ($1 \le j \le k$) satisfying $|\mathcal{H}(\mathbf{h})| \le 2t$ is at most
$4 (8t)^k P^{k(k+1)/4 - \theta + 1/2}$. -/
theorem linearTaylorBoxCount_le {θ P : ℝ} {k t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hk : k = ⌊2 * θ⌋₊ + 1)
    (ht : 1 ≤ t) (hP : ((k : ℝ) ^ (2 * k)) ≤ P) :
    (linearTaylorBoxCount θ P k t : ℝ) ≤
      4 * ((8 * (t : ℝ)) ^ k) * P ^ ((k * (k + 1) : ℝ) / 4 - θ + 1 / 2) := by
  classical
  have hP_pos : 0 < P := by linarith [four_lt_of_pow_le (five_le_of_eq_floor hθ hk) hP]
  let Hfin : Fin k → ℝ := fun j ↦ azBox P t (j.val + 1)
  let cfin : Fin k → ℝ := fun j ↦ genBinom θ (j.val + 1) * P ^ (θ - ((j.val + 1 : ℕ) : ℝ))
  have hcfin_abs : ∀ j : Fin k, |cfin j| = azTerm θ P (j.val + 1) := fun j ↦ by
    dsimp [cfin, azTerm]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hP_pos _)]
  have hcfin_pos : ∀ j : Fin k, 0 < |cfin j| := fun j ↦ by
    rw [hcfin_abs]; exact mul_pos (abs_genBinom_pos hθ_nint _) (Real.rpow_pos_of_pos hP_pos _)
  have hHfin_nn : ∀ j : Fin k, 0 ≤ Hfin j := fun j ↦ by dsimp [Hfin, azBox]; positivity
  have hcomb := card_box_filter_le_prod Hfin cfin hHfin_nn hcfin_pos
    (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ))
  have hbox_eq : (linearTaylorBoxCount θ P k t : ℝ) ≤
      ∏ m : Fin k,
        min (2 * Hfin m + 1)
          (2 * (2 * (t : ℝ) + ∑ j : Fin k with m.val < j.val, |cfin j| * Hfin j) /
            |cfin m| + 1) := by
    rw [linearTaylorBoxCount_def]
    have hform : ∀ h : Fin k → ℤ, linearTaylorForm θ P k h = ∑ j : Fin k, cfin j * (h j : ℝ) :=
      fun h ↦ linearTaylorForm_def θ P k h
    simpa only [hform, Hfin, azBox] using hcomb
  let δ1 : ℕ → ℝ := fun m ↦
    2 * (t : ℝ) + ∑ j ∈ Finset.Ico (m + 1) (k + 1), azTerm θ P j * azBox P t j
  have hprod_eq : (∏ m : Fin k,
      min (2 * Hfin m + 1)
        (2 * (2 * (t : ℝ) + ∑ j : Fin k with m.val < j.val, |cfin j| * Hfin j) /
          |cfin m| + 1)) =
      ∏ m ∈ Finset.Ico 1 (k + 1),
        min (2 * azBox P t m + 1) (2 * δ1 m / azTerm θ P m + 1) := by
    have h1 : (∏ m : Fin k,
        min (2 * Hfin m + 1)
          (2 * (2 * (t : ℝ) + ∑ j : Fin k with m.val < j.val, |cfin j| * Hfin j) /
            |cfin m| + 1)) =
        ∏ i ∈ Finset.range k,
          min (2 * azBox P t (i + 1) + 1) (2 * δ1 (i + 1) / azTerm θ P (i + 1) + 1) := by
      rw [← Fin.prod_univ_eq_prod_range
        (fun i ↦ min (2 * azBox P t (i + 1) + 1) (2 * δ1 (i + 1) / azTerm θ P (i + 1) + 1))]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hsum : (∑ j : Fin k with m.val < j.val, |cfin j| * Hfin j) =
          ∑ j ∈ Finset.Ico (m.val + 1 + 1) (k + 1), azTerm θ P j * azBox P t j := by
        refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.val + 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ heq
          ext; omega
        · intro r hr
          have hr' := Finset.mem_Ico.mp hr
          refine ⟨⟨r - 1, by omega⟩, ?_, by simp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro j _; rw [hcfin_abs]
      rw [hcfin_abs m, hsum]
    rw [h1, show k + 1 = 1 + k by omega, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr (by congr 1; omega) fun i _ ↦ by rw [add_comm 1 i]
  exact (hbox_eq.trans_eq hprod_eq).trans (prod_min_az_le hθ hθ_nint hk ht hP)

end Papers.arxiv_2107_14536
