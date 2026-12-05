module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062 (v2),
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.GoncharovIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiVarPolylog

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ascending Multiple Polylogarithms and Goncharov Integrals

Formalizes the paper-independent multiple polylogarithm, uniform Abel limit, and Goncharov
iterated-integral membership machinery underlying Section 4 of Jiangtao Li,
*"A continuous version of multiple zeta functions and multiple zeta values"* (`arXiv:2111.15062`
v2, `main.tex`, lines 663–775), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- the telescoping partial-fraction identity (Lemma `\label{fa}`, `main.tex:674-678`);
- ascending-index multiple polylogarithms $\mathrm{Li}_{k_1, \dots, k_r}(z_1, \dots, z_r)$
  (`main.tex:666`), closed-polydisc partial-sum convergence, reality at real arguments, and the
  $\mathbb{Q}$-subalgebra $\mathfrak{L}_{\mathbb{Q}} \subseteq \mathbb{R}$ (`main.tex:691-693`);
- the uniform Abel limit on $[0, 1]$ and boundary evaluation $\mathrm{Li}_1(z) = -\log(1 - z)$
  for $\|z\| \le 1$, $z \ne 1$;
- rational-polylogarithm membership $G(-a_1, \dots, -a_k; 1) \in \mathfrak{L}_{\mathbb{Q}}$ for
  every strictly increasing list $a_1 < \dots < a_k$ of positive integers.

## Main declarations

- `Papers.arxiv_2111_15062.inv_sub_pow_div_mul_add_pow`: telescoping partial-fraction identity
  (Lemma `\label{fa}`).
- `Papers.arxiv_2111_15062.ascMvPolylog`, `Papers.arxiv_2111_15062.ascMvPolylog_eq_tsum`,
  `Papers.arxiv_2111_15062.tendsto_ascMvPolylog`,
  `Papers.arxiv_2111_15062.ascMvPolylog_ofReal_im_zero`: ascending multiple polylogarithms,
  series and partial-sum limits, and reality.
- `Papers.arxiv_2111_15062.ratPolylogSubalgebra`,
  `Papers.arxiv_2111_15062.ascMvPolylog_mem_ratPolylogSubalgebra`,
  `Papers.arxiv_2111_15062.ratPolylogSubalgebra_nonvacuous`: the $\mathbb{Q}$-subalgebra
  $\mathfrak{L}_{\mathbb{Q}}$ and non-vacuity witnesses.
- `Papers.arxiv_2111_15062.ascMvPolylog_one_singleton_eq_neg_log`: boundary $\mathrm{Li}_1(z)$
  evaluation via uniform Abel summation on $[0, 1]$.
- `Papers.arxiv_2111_15062.goncharovIntegral_neg_strictMono_one_mem_ratPolylogSubalgebra`:
  $G(-a_1, \dots, -a_k; 1) \in \mathfrak{L}_{\mathbb{Q}}$ for strictly increasing positive integer
  lists.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set Topology

/-! ### 1. Telescoping Partial-Fraction Lemma -/

section PartialFractionLemma

/-- Partial-fraction telescoping identity (Lemma `\label{fa}`, `main.tex:674-678`):
for `k ≥ 1` and `x ≠ 0`, `x + c ≠ 0` in a field,
$x^{-1} - c^k / (x(x + c)^k) = \sum_{l=0}^{k-1} c^l / (x + c)^{l+1}$. -/
theorem inv_sub_pow_div_mul_add_pow {k : ℕ} (hk : 1 ≤ k) {𝕜 : Type*} [Field 𝕜] {x c : 𝕜}
    (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    x⁻¹ - c ^ k / (x * (x + c) ^ k) =
      ∑ l ∈ Finset.range k, c ^ l / (x + c) ^ (l + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨k', rfl⟩
  let g : ℕ → 𝕜 := fun l ↦ c ^ l / (x * (x + c) ^ l)
  have hstep : ∀ l : ℕ, c ^ l / (x + c) ^ (l + 1) = g l - g (l + 1) := fun l ↦ by
    dsimp only [g]
    rw [pow_succ c l, pow_succ (x + c) l]
    have hpow : (x + c) ^ l ≠ 0 := pow_ne_zero l hxc
    field_simp [hx, hxc, hpow]
    ring
  simp_rw [hstep, Finset.sum_range_sub' g (k' + 1)]
  simp [g]

end PartialFractionLemma

/-! ### 2. Ascending Multiple Polylogarithms and $\mathfrak{L}_{\mathbb{Q}}$ -/

section AscendingPolylog

/-- Ascending-index multiple polylogarithm (`main.tex:666`):
$\mathrm{Li}_{k_1, \dots, k_r}(z_1, \dots, z_r) =
  \sum_{0 < n_1 < \dots < n_r} \frac{z_1^{n_1} \cdots z_r^{n_r}}{n_1^{k_1} \cdots n_r^{k_r}}$,
defined via `MultipleZeta.mvPolylog` on the reversed index and argument lists. -/
noncomputable def ascMvPolylog (k : List ℕ) (z : List ℂ) : ℂ :=
  MultipleZeta.mvPolylog k.reverse z.reverse

/-- Definitional characterization of `ascMvPolylog`. -/
lemma ascMvPolylog_def (k : List ℕ) (z : List ℂ) :
    ascMvPolylog k z = MultipleZeta.mvPolylog k.reverse z.reverse := by
  unfold ascMvPolylog; rfl

@[simp, grind =]
lemma ascMvPolylog_nil_left (z : List ℂ) : ascMvPolylog [] z = 1 := by
  simp [ascMvPolylog_def]

@[simp, grind =]
lemma ascMvPolylog_nil_right (k : List ℕ) : ascMvPolylog k [] = 1 := by
  simp [ascMvPolylog_def]

@[simp, grind =]
lemma ascMvPolylog_singleton (k₁ : ℕ) (z₁ : ℂ) :
    ascMvPolylog [k₁] [z₁] = MultipleZeta.mvPolylog [k₁] [z₁] := by
  unfold ascMvPolylog; rfl

private def strictAntiRevCastEquiv {r₁ r₂ : ℕ} (h : r₁ = r₂) (α : Type*) [Preorder α] :
    {u : Fin r₁ → α // StrictAnti u} ≃ {n : Fin r₂ → α // StrictMono n} where
  toFun u := ⟨fun i ↦ u.1 (i.rev.cast h.symm), fun _ _ hij ↦ u.2 (Fin.rev_lt_rev.mpr hij)⟩
  invFun n := ⟨fun i ↦ n.1 (i.cast h).rev, fun _ _ hij ↦ n.2 (Fin.rev_lt_rev.mpr hij)⟩
  left_inv u := Subtype.ext (funext fun i ↦ by subst h; simp)
  right_inv n := Subtype.ext (funext fun i ↦ by subst h; simp)

private lemma list_prod_lt_one_of_nonneg_of_lt_one {l : List ℝ} (hne : l ≠ [])
    (h0 : ∀ t ∈ l, 0 ≤ t) (h1 : ∀ t ∈ l, t < 1) : l.prod < 1 := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    rcases eq_or_ne as [] with rfl | has
    · simpa using h1 a List.mem_cons_self
    · rw [List.prod_cons]
      have has_lt := ih has (fun t ht ↦ h0 t (List.mem_cons_of_mem a ht))
        (fun t ht ↦ h1 t (List.mem_cons_of_mem a ht))
      have has_nn := List.prod_nonneg fun t ht ↦ h0 t (List.mem_cons_of_mem a ht)
      nlinarith [h0 a List.mem_cons_self, h1 a List.mem_cons_self]

private lemma norm_list_prod_complex (l : List ℂ) : ‖l.prod‖ = (l.map (‖·‖)).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma tendsto_sum_finStrictAnti_tsum_complex {r : ℕ}
    {f : {v : Fin r → ℕ // StrictAnti v} → ℂ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑ u : {u : Fin r → Fin n // StrictAnti u},
      f ⟨fun i ↦ (u.1 i : ℕ), fun _ _ hij ↦ u.2 hij⟩) atTop (𝓝 (∑' v, f v)) := by
  let emb : ∀ n : ℕ, {u : Fin r → Fin n // StrictAnti u} ↪ {v : Fin r → ℕ // StrictAnti v} :=
    fun n ↦ ⟨fun u ↦ ⟨fun i ↦ (u.1 i : ℕ), fun _ _ hij ↦ u.2 hij⟩,
      fun _ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hS : Tendsto (fun n : ℕ ↦ Finset.univ.map (emb n)) atTop atTop :=
    tendsto_atTop.mpr fun F ↦ eventually_atTop.mpr
      ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.1 i + 1)), fun n hn v hv ↦ Finset.mem_map.mpr
        ⟨⟨fun i ↦ ⟨v.1 i, by
          have h1 := Finset.le_sup (f := fun j ↦ v.1 j + 1) (Finset.mem_univ i)
          have h2 := Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun j ↦ w.1 j + 1)) hv
          omega⟩, fun _ _ hij ↦ Fin.lt_def.mpr (v.2 hij)⟩, Finset.mem_univ _, rfl⟩⟩
  exact (hf.hasSum.comp hS).congr fun _ ↦ by
    dsimp only [Function.comp_def]; rw [Finset.sum_map]; rfl

private lemma prod_rev_cast_term {k : List ℕ} {z : List ℂ} (hlen : k.length = z.length)
    {α : Type*} [Preorder α] (f : α → ℕ)
    (u : {u : Fin k.reverse.length → α // StrictAnti u}) :
    (∏ i : Fin k.reverse.length,
        z.reverse[i.cast (by simp [hlen] : k.reverse.length = z.reverse.length)] ^
          (f (u.1 i) + 1) / ((f (u.1 i) + 1 : ℂ) ^ k.reverse[i])) =
      ∏ j : Fin k.length,
        z[j.cast hlen] ^
          (f ((strictAntiRevCastEquiv List.length_reverse α u).1 j) + 1) /
          ((f ((strictAntiRevCastEquiv List.length_reverse α u).1 j) + 1 : ℂ) ^ k[j]) := by
  let eIdx : Fin k.length ≃ Fin k.reverse.length :=
    { toFun := fun j ↦ j.rev.cast List.length_reverse.symm
      invFun := fun i ↦ (i.cast List.length_reverse).rev
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ by simp }
  rw [← eIdx.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hk_eq : k.reverse[eIdx j] = k[j] := by
    simp only [Fin.getElem_fin, List.getElem_reverse]
    congr 1; simp only [eIdx, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_rev]; omega
  have hz_eq : z.reverse[(eIdx j).cast (by simp [hlen] : k.reverse.length = z.reverse.length)] =
      z[j.cast hlen] := by
    simp only [Fin.getElem_fin, List.getElem_reverse, Fin.val_cast, eIdx, Equiv.coe_fn_mk,
      Fin.val_rev, hlen]
    congr 1; omega
  change z.reverse[(eIdx j).cast (by simp [hlen])] ^ (f (u.1 (eIdx j)) + 1) /
      ((f (u.1 (eIdx j)) + 1 : ℂ) ^ k.reverse[eIdx j]) = _
  rw [hk_eq, hz_eq]
  rfl

private lemma mvHarmonicSum_reverse_eq_strictMono (N : ℕ) {k : List ℕ} {z : List ℂ}
    (hlen : k.length = z.length) :
    MultipleZeta.mvHarmonicSum N k.reverse z.reverse =
      ∑ n : {n : Fin k.length → Fin N // StrictMono n},
        ∏ i : Fin k.length,
          z[i.cast hlen] ^ ((n.1 i : ℕ) + 1) / (((n.1 i : ℕ) + 1 : ℂ) ^ k[i]) := by
  rw [MultipleZeta.mvHarmonicSum_eq_sum_strictAnti (by simp [hlen] : k.reverse.length =
    z.reverse.length)]
  exact Finset.sum_equiv (strictAntiRevCastEquiv List.length_reverse (Fin N))
    (fun _ ↦ by simp) fun u _ ↦ prod_rev_cast_term hlen Fin.val u

/-- Series identity for `ascMvPolylog` matching `main.tex:666`:
$\mathrm{Li}_{k_1, \dots, k_r}(z_1, \dots, z_r) =
  \sum_{0 < n_1 < \dots < n_r} \frac{z_1^{n_1} \cdots z_r^{n_r}}{n_1^{k_1} \cdots n_r^{k_r}}$
when $k_i \ge 1$ and either $\|z_i\| < 1$ for all $i$, or $k_r \ge 2$ and $\|z_i\| \le 1$
for all $i$. -/
theorem ascMvPolylog_eq_tsum {k : List ℕ} {z : List ℂ} (hlen : k.length = z.length)
    (hk : ∀ c ∈ k, 1 ≤ c)
    (hdom : (∀ w ∈ z, ‖w‖ < 1) ∨
      ((∀ hne : k ≠ [], 2 ≤ k.getLast hne) ∧ ∀ w ∈ z, ‖w‖ ≤ 1)) :
    ascMvPolylog k z = ∑' n : {n : Fin k.length → ℕ // StrictMono n},
      ∏ i : Fin k.length, z[i.cast hlen] ^ (n.1 i + 1) / ((n.1 i + 1 : ℂ) ^ k[i]) := by
  have hlen_rev : k.reverse.length = z.reverse.length := by simp [hlen]
  have htsum_rev : MultipleZeta.mvPolylog k.reverse z.reverse =
      ∑' u : {u : Fin k.reverse.length → ℕ // StrictAnti u},
        ∏ i : Fin k.reverse.length,
          z.reverse[i.cast hlen_rev] ^ (u.1 i + 1) / ((u.1 i + 1 : ℂ) ^ k.reverse[i]) := by
    rcases hdom with hz_lt | ⟨hlast, hz_le⟩
    · have hpref : ∀ j < z.reverse.length, ‖(z.reverse.take (j + 1)).prod‖ < 1 := fun j hj ↦ by
        rw [norm_list_prod_complex]
        refine list_prod_lt_one_of_nonneg_of_lt_one ?_ ?_ ?_
        · intro h0
          have hl : ((z.reverse.take (j + 1)).map (‖·‖)).length = 0 := by rw [h0]; rfl
          simp only [List.length_map, List.length_take] at hl
          omega
        · intro t ht
          rcases List.mem_map.mp ht with ⟨w, _, rfl⟩
          exact norm_nonneg w
        · intro t ht
          rcases List.mem_map.mp ht with ⟨w, hw, rfl⟩
          exact hz_lt w (List.mem_reverse.mp (List.mem_of_mem_take hw))
      have hsum := MultipleZeta.summable_mvPolylog_of_norm_prod_take_lt_one hlen_rev hpref
      have ht1 := MultipleZeta.tendsto_mvHarmonicSum_of_norm_prod_take_lt_one hlen_rev hpref
      have ht2 := (tendsto_sum_finStrictAnti_tsum_complex hsum).congr fun n ↦
        (MultipleZeta.mvHarmonicSum_eq_sum_strictAnti hlen_rev).symm
      exact tendsto_nhds_unique ht1 ht2
    · have hgen : ∀ (krev : List ℕ) (zrev : List ℂ),
          k.reverse = krev → z.reverse = zrev →
          ∀ (hlen' : krev.length = zrev.length),
          MultipleZeta.mvPolylog krev zrev =
            ∑' u : {u : Fin krev.length → ℕ // StrictAnti u},
              ∏ i : Fin krev.length,
                zrev[i.cast hlen'] ^ (u.1 i + 1) / ((u.1 i + 1 : ℂ) ^ krev[i]) := by
        intro krev zrev hk_eq hz_eq hlen'
        cases krev with
        | nil =>
          have hk0 : k = [] := List.reverse_eq_nil_iff.mp hk_eq
          subst hk0
          have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
          subst hz0
          have hzrev0 : zrev = [] := by simpa using hz_eq.symm
          subst hzrev0
          simp only [MultipleZeta.mvPolylog_nil_left, List.length_nil]
          rw [tsum_eq_single (⟨Fin.elim0, fun i ↦ i.elim0⟩ : {u : Fin 0 → ℕ // StrictAnti u})
            (fun u hu ↦ absurd (Subtype.ext (funext fun i ↦ i.elim0)) hu)]
          simp
        | cons k₁ ks =>
          cases zrev with
          | nil =>
            simp at hlen'
          | cons z₁ zs =>
            have hne : k ≠ [] := fun h0 ↦ by simp [h0] at hk_eq
            have hk₁ : 2 ≤ k₁ := by
              have hhead := List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
              have hget : k.reverse.head (List.reverse_ne_nil_iff.mpr hne) = k₁ := by
                simp [hk_eq]
              rw [← hget, hhead]
              exact hlast hne
            have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦
              hk c (List.mem_reverse.mp (hk_eq ▸ List.mem_cons_of_mem k₁ hc))
            have hpref : ∀ j < (z₁ :: zs).length,
                ‖((z₁ :: zs).take (j + 1)).prod‖ ≤ 1 := by
              rw [← hz_eq]
              exact MultipleZeta.norm_prod_take_le_one_of_norm_le_one
                fun w hw ↦ hz_le w (List.mem_reverse.mp hw)
            have hstar := MultipleZeta.summable_mvPolylogStar_cons_of_two_le hlen' hk₁ hks hpref
            have hsum' : Summable (fun u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u} ↦
                ∏ i : Fin (k₁ :: ks).length,
                  (z₁ :: zs)[i.cast hlen'] ^ (u.1 i + 1) / ((u.1 i + 1 : ℂ) ^ (k₁ :: ks)[i])) :=
              (hstar.comp_injective
                (show Function.Injective (fun u : {u : Fin (k₁ :: ks).length → ℕ // StrictAnti u} ↦
                    (⟨u.1, u.2.antitone⟩ : {u : Fin (k₁ :: ks).length → ℕ // Antitone u})) from
                  fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).congr fun _ ↦ rfl
            have ht1 := MultipleZeta.tendsto_mvHarmonicSum_cons_of_two_le hlen' hk₁ hks hpref
            have ht2 := (tendsto_sum_finStrictAnti_tsum_complex hsum').congr fun n ↦
              (MultipleZeta.mvHarmonicSum_eq_sum_strictAnti hlen').symm
            exact tendsto_nhds_unique ht1 ht2
      exact hgen k.reverse z.reverse rfl rfl hlen_rev
  rw [ascMvPolylog_def, htsum_rev, ← (strictAntiRevCastEquiv List.length_reverse ℕ).tsum_eq]
  exact tsum_congr fun u ↦ prod_rev_cast_term hlen id u

/-- Closed-polydisc partial-sum convergence of `MultipleZeta.mvHarmonicSum` on reversed lists to
`ascMvPolylog k z` whenever `k_i ≥ 1`, `‖z_i‖ ≤ 1`, and `(k_r, z_r) ≠ (1, 1)`. -/
theorem tendsto_mvHarmonicSum_reverse_ascMvPolylog {k : List ℕ} {z : List ℂ}
    (hlen : k.length = z.length) (hk : ∀ c ∈ k, 1 ≤ c) (hz : ∀ w ∈ z, ‖w‖ ≤ 1)
    (hadm : k.getLast? ≠ some 1 ∨ z.getLast? ≠ some 1) :
    Tendsto (fun N ↦ MultipleZeta.mvHarmonicSum N k.reverse z.reverse) atTop
      (𝓝 (ascMvPolylog k z)) :=
  MultipleZeta.tendsto_mvHarmonicSum_of_norm_le_one (by simp [hlen])
    (fun c hc ↦ hk c (List.mem_reverse.mp hc)) (fun w hw ↦ hz w (List.mem_reverse.mp hw))
    (by simpa only [List.head?_reverse] using hadm)

/-- Closed-polydisc convergence of the ascending partial sums
$\sum_{0 < n_1 < \dots < n_r \le N} \frac{z_1^{n_1}\cdots z_r^{n_r}}{n_1^{k_1}\cdots n_r^{k_r}}$
to `ascMvPolylog k z` whenever `k_i ≥ 1`, `‖z_i‖ ≤ 1`, and `(k_r, z_r) ≠ (1, 1)`. -/
theorem tendsto_ascMvPolylog {k : List ℕ} {z : List ℂ} (hlen : k.length = z.length)
    (hk : ∀ c ∈ k, 1 ≤ c) (hz : ∀ w ∈ z, ‖w‖ ≤ 1)
    (hadm : k.getLast? ≠ some 1 ∨ z.getLast? ≠ some 1) :
    Tendsto (fun N : ℕ ↦ ∑ n : {n : Fin k.length → Fin N // StrictMono n},
      ∏ i : Fin k.length, z[i.cast hlen] ^ ((n.1 i : ℕ) + 1) / (((n.1 i : ℕ) + 1 : ℂ) ^ k[i]))
      atTop (𝓝 (ascMvPolylog k z)) :=
  (tendsto_mvHarmonicSum_reverse_ascMvPolylog hlen hk hz hadm).congr fun N ↦
    mvHarmonicSum_reverse_eq_strictMono N hlen

private lemma mvHarmonicSum_ofReal_im_zero (n : ℕ) (k : List ℕ) (x : List ℝ) :
    (MultipleZeta.mvHarmonicSum n k (x.map Complex.ofReal)).im = 0 := by
  induction k generalizing n x with
  | nil => simp
  | cons k₁ ks ih =>
    cases x with
    | nil => simp
    | cons x₁ xs =>
      rw [List.map_cons, MultipleZeta.mvHarmonicSum_cons, Complex.im_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hterm : ((x₁ : ℂ) ^ m / (m : ℂ) ^ k₁).im = 0 := by
        rw [show (x₁ : ℂ) ^ m / (m : ℂ) ^ k₁ = ((x₁ ^ m / (m : ℝ) ^ k₁ : ℝ) : ℂ) by
          push_cast; rfl]
        exact Complex.ofReal_im _
      rw [Complex.mul_im, hterm, ih (m - 1) xs, mul_zero, zero_mul, add_zero]

/-- On real arguments `x : List ℝ` satisfying `|x_i| ≤ 1` and `(k_r, x_r) ≠ (1, 1)`,
`ascMvPolylog k (x.map Complex.ofReal)` has zero imaginary part. -/
theorem ascMvPolylog_ofReal_im_zero {k : List ℕ} {x : List ℝ} (hlen : k.length = x.length)
    (hk : ∀ c ∈ k, 1 ≤ c) (hx : ∀ t ∈ x, |t| ≤ 1)
    (hadm : k.getLast? ≠ some 1 ∨ x.getLast? ≠ some 1) :
    (ascMvPolylog k (x.map Complex.ofReal)).im = 0 := by
  have hz : ∀ w ∈ x.map Complex.ofReal, ‖w‖ ≤ 1 := by
    intro w hw; rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx t ht
  have hadmC : k.getLast? ≠ some 1 ∨ (x.map Complex.ofReal).getLast? ≠ some 1 := by
    refine hadm.imp_right fun hx_ne hC ↦ hx_ne ?_
    rw [List.getLast?_map] at hC
    rcases hx_last : x.getLast? with _ | r
    · simp [hx_last] at hC
    · simp only [hx_last, Option.map_some, Option.some.injEq] at hC
      simp [Complex.ofReal_injective (by simpa using hC)]
  have ht := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_mvHarmonicSum_reverse_ascMvPolylog (by simpa using hlen) hk hz hadmC)
  have h0 : Tendsto
      (fun n ↦ (MultipleZeta.mvHarmonicSum n k.reverse (x.map Complex.ofReal).reverse).im)
      atTop (𝓝 0) := by
    simp_rw [← List.map_reverse, mvHarmonicSum_ofReal_im_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht h0

/-- The $\mathbb{Q}$-subalgebra $\mathfrak{L}_{\mathbb{Q}} \subseteq \mathbb{R}$ generated by
the special values of convergent ascending multiple polylogarithms at rational points
(`main.tex:691-693`). -/
noncomputable def ratPolylogSubalgebra : Subalgebra ℚ ℝ :=
  Algebra.adjoin ℚ {v : ℝ | ∃ (k : List ℕ) (z : List ℚ),
    k.length = z.length ∧ (∀ c ∈ k, 1 ≤ c) ∧ (∀ q ∈ z, |q| ≤ 1) ∧
    (k.getLast? ≠ some 1 ∨ z.getLast? ≠ some 1) ∧
    v = (ascMvPolylog k (z.map fun q : ℚ ↦ (q : ℂ))).re}

/-- Definitional characterization of `ratPolylogSubalgebra`. -/
lemma ratPolylogSubalgebra_def :
    ratPolylogSubalgebra = Algebra.adjoin ℚ {v : ℝ | ∃ (k : List ℕ) (z : List ℚ),
      k.length = z.length ∧ (∀ c ∈ k, 1 ≤ c) ∧ (∀ q ∈ z, |q| ≤ 1) ∧
      (k.getLast? ≠ some 1 ∨ z.getLast? ≠ some 1) ∧
      v = (ascMvPolylog k (z.map fun q : ℚ ↦ (q : ℂ))).re} := by
  unfold ratPolylogSubalgebra; rfl

/-- Any convergent rational-point `ascMvPolylog` value lies in `ratPolylogSubalgebra`. -/
lemma ascMvPolylog_mem_ratPolylogSubalgebra {k : List ℕ} {z : List ℚ}
    (hlen : k.length = z.length) (hk : ∀ c ∈ k, 1 ≤ c) (hz : ∀ q ∈ z, |q| ≤ 1)
    (hadm : k.getLast? ≠ some 1 ∨ z.getLast? ≠ some 1) :
    (ascMvPolylog k (z.map fun q : ℚ ↦ (q : ℂ))).re ∈ ratPolylogSubalgebra :=
  Algebra.subset_adjoin ⟨k, z, hlen, hk, hz, hadm, rfl⟩

/-- Non-vacuity witness for `ratPolylogSubalgebra`: $\log 2 = \mathrm{Li}_1(1/2) > 0$ belongs to
`ratPolylogSubalgebra`, together with the depth-$2$ generator $\mathrm{Li}_{1,2}(1/2, -1/2)$. -/
theorem ratPolylogSubalgebra_nonvacuous :
    0 < Real.log 2 ∧ Real.log 2 = (ascMvPolylog [1] [((1 / 2 : ℚ) : ℂ)]).re ∧
      Real.log 2 ∈ ratPolylogSubalgebra ∧
      (ascMvPolylog [1, 2] [((1 / 2 : ℚ) : ℂ), -((1 / 2 : ℚ) : ℂ)]).re ∈
        ratPolylogSubalgebra := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hli : Real.log 2 = (ascMvPolylog [1] [((1 / 2 : ℚ) : ℂ)]).re := by
    have h1 : MultipleZeta.mvPolylog [1] [((1 / 2 : ℚ) : ℂ)] =
        ((MultipleZeta.polylog 1 (1 / 2 : ℝ) : ℝ) : ℂ) := by
      simpa using MultipleZeta.mvPolylog_singleton_ofReal (k := 1) (x := (1 / 2 : ℝ)) (by norm_num)
    have h2 : MultipleZeta.polylog 1 (1 / 2 : ℝ) = Real.log 2 := by
      rw [MultipleZeta.polylog_one_eq_neg_log (by norm_num),
        show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    rw [ascMvPolylog_singleton, h1, h2, Complex.ofReal_re]
  have hmem1 : Real.log 2 ∈ ratPolylogSubalgebra := by
    rw [hli]
    exact ascMvPolylog_mem_ratPolylogSubalgebra (k := [1]) (z := [(1 / 2 : ℚ)])
      rfl (fun c hc ↦ by simp only [List.mem_singleton] at hc; omega)
      (fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; norm_num) (Or.inr (by norm_num))
  have hmem2 : (ascMvPolylog [1, 2] [((1 / 2 : ℚ) : ℂ), -((1 / 2 : ℚ) : ℂ)]).re ∈
      ratPolylogSubalgebra := by
    have hsub := ascMvPolylog_mem_ratPolylogSubalgebra (k := [1, 2])
      (z := [(1 / 2 : ℚ), -(1 / 2 : ℚ)]) rfl
      (fun c hc ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega)
      (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · norm_num
        · rcases List.mem_singleton.mp hq' with rfl; norm_num)
      (Or.inl (by decide))
    simpa using hsub
  exact ⟨hlog2_pos, hli, hmem1, hmem2⟩

end AscendingPolylog

/-! ### 3. Uniform Abel Limit on $[0, 1]$ and Boundary Identities -/

section UniformAbelLimit

private lemma real_one_sub_mul_pos_of_norm_le_one {x₁ : ℂ} (hx_le : ‖x₁‖ ≤ 1) (hx_ne : x₁ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ (1 - (t : ℂ) * x₁).re := by
  have hx_re_lt : x₁.re < 1 := by
    by_contra hge; push Not at hge
    have hsq : x₁.re ^ 2 + x₁.im ^ 2 ≤ 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg x₁]
    have him0 : x₁.im = 0 := by nlinarith
    exact hx_ne (Complex.ext (by simp only [Complex.one_re]; nlinarith)
      (by simp only [Complex.one_im]; exact him0))
  refine ⟨min 1 (1 - x₁.re), lt_min zero_lt_one (sub_pos.mpr hx_re_lt), fun t ht ↦ ?_⟩
  have hre : (1 - (t : ℂ) * x₁).re = (1 - t) * 1 + t * (1 - x₁.re) := by
    simp [Complex.mul_re]; ring
  rw [hre]
  linarith [mul_le_mul_of_nonneg_left (min_le_left 1 (1 - x₁.re)) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (min_le_right 1 (1 - x₁.re)) ht.1]

private lemma abel_partial_sum_diff (w : ℂ) (a : ℕ → ℂ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, w ^ m * a m - ∑ m ∈ Finset.Icc 1 M, w ^ m * a m =
      (∑ m ∈ Finset.Icc 1 N, w ^ m) * a N - (∑ m ∈ Finset.Icc 1 M, w ^ m) * a M +
        ∑ k ∈ Finset.Ico M N, (∑ m ∈ Finset.Icc 1 k, w ^ m) * (a k - a (k + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_Ico_succ_top hMN,
      Finset.sum_Icc_succ_top (Nat.succ_pos N) (fun m ↦ w ^ m)]
    linear_combination ih

private lemma uniform_abel_limit_on_Icc {x₁ : ℂ} (hx_le : ‖x₁‖ ≤ 1) (hx_ne : x₁ ≠ 1)
    {a : ℕ → ℂ} (ha0 : Tendsto a atTop (𝓝 0))
    (hdiff : Summable (fun k : ℕ ↦ ‖a (k + 1) - a k‖)) :
    ∃ G : ℝ → ℂ,
      ContinuousOn G (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ ∑ m ∈ Finset.Icc 1 N, ((t : ℂ) * x₁) ^ m * a m) atTop (𝓝 (G t))) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1,
        G t = ∑' n : ℕ, ((t : ℂ) * x₁) ^ (n + 1) * a (n + 1)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := real_one_sub_mul_pos_of_norm_le_one hx_le hx_ne
  let C : ℝ := 2 / δ
  have hC_pos : 0 < C := by positivity
  let S : ℝ → ℕ → ℂ := fun t N ↦ ∑ m ∈ Finset.Icc 1 N, ((t : ℂ) * x₁) ^ m
  have hS_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, ‖S t N‖ ≤ C := fun t ht N ↦ by
    let w : ℂ := (t : ℂ) * x₁
    have hw_le : ‖w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg x₁) ht.2).trans hx_le
    have hδ_le : δ ≤ ‖w - 1‖ := by
      rw [norm_sub_rev]; exact (hδ t ht).trans (Complex.re_le_norm _)
    have hw_ne : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hδ_le; linarith
    have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    have hgeom : S t N = w * ((w ^ N - 1) / (w - 1)) := by
      change ∑ m ∈ Finset.Icc 1 N, w ^ m = _
      rw [hIcc, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum, geom_sum_eq hw_ne]
    rw [hgeom, norm_mul, norm_div]
    calc ‖w‖ * (‖w ^ N - 1‖ / ‖w - 1‖)
        ≤ 1 * ((‖w ^ N‖ + ‖(1 : ℂ)‖) / δ) :=
          mul_le_mul hw_le (div_le_div₀ (by positivity) (norm_sub_le _ _) hδ_pos hδ_le)
            (by positivity) zero_le_one
      _ ≤ C := by
          rw [one_mul, norm_pow, norm_one]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_le_one₀ (norm_nonneg w) hw_le (n := N)]) hδ_pos.le
  let F : ℕ → ℝ → ℂ := fun N t ↦ ∑ m ∈ Finset.Icc 1 N, ((t : ℂ) * x₁) ^ m * a m
  have hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ L : ℂ, Tendsto (fun N ↦ F N t) atTop (𝓝 L) := by
    intro t ht
    have hw_le : ‖(t : ℂ) * x₁‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg x₁) ht.2).trans hx_le
    have hw_ne : (t : ℂ) * x₁ ≠ 1 := fun h ↦ by
      have h1 := (hδ t ht).trans (Complex.re_le_norm _)
      rw [h, sub_self, norm_zero] at h1; linarith
    exact MultipleZeta.tendsto_sum_mul_pow_of_summable_diff hw_le hw_ne ha0 hdiff
  let G : ℝ → ℂ := fun t ↦ Filter.limUnder Filter.atTop (fun N ↦ F N t)
  have hG_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun N ↦ F N t) atTop (𝓝 (G t)) := fun t ht ↦ by
    obtain ⟨L, hL⟩ := hconv t ht; rwa [show G t = L from hL.limUnder_eq]
  have hunif : TendstoUniformlyOn F G atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hN1 : ∀ᶠ M in atTop, C * ‖a M‖ < ε / 6 := by
      have ht := ((tendsto_zero_iff_norm_tendsto_zero.mp ha0).const_mul C)
      rw [mul_zero] at ht; exact ht (gt_mem_nhds (by positivity))
    have hdiff_rev : Summable (fun k : ℕ ↦ ‖a k - a (k + 1)‖) :=
      hdiff.congr fun k ↦ norm_sub_rev _ _
    have hcauchy := hdiff_rev.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hcauchy
    obtain ⟨N₂, hN₂⟩ := hcauchy (ε / (12 * C)) (by positivity)
    obtain ⟨N₁, hN₁'⟩ := eventually_atTop.mp hN1
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun M hM t ht ↦ ?_⟩
    have hMN_bound : ∀ N ≥ M, ‖F N t - F M t‖ ≤ ε / 2 := fun N hMN ↦ by
      have hdiff_eq := abel_partial_sum_diff ((t : ℂ) * x₁) a hMN
      change F N t - F M t =
        S t N * a N - S t M * a M + ∑ k ∈ Finset.Ico M N, S t k * (a k - a (k + 1)) at hdiff_eq
      rw [hdiff_eq]
      have h1 : ‖S t N * a N‖ ≤ ε / 6 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hS_bound t ht N) (norm_nonneg _)).trans
          (hN₁' N (le_trans (le_max_left _ _) (hM.trans hMN))).le
      have h2 : ‖S t M * a M‖ ≤ ε / 6 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hS_bound t ht M) (norm_nonneg _)).trans
          (hN₁' M (le_trans (le_max_left _ _) hM)).le
      have h3 : ‖∑ k ∈ Finset.Ico M N, S t k * (a k - a (k + 1))‖ ≤ ε / 6 := by
        refine (norm_sum_le _ _).trans ?_
        have hle_sum : (∑ k ∈ Finset.Ico M N, ‖S t k * (a k - a (k + 1))‖) ≤
            C * ∑ k ∈ Finset.Ico M N, ‖a k - a (k + 1)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS_bound t ht k) (norm_nonneg _)
        have hIco_sub : ∑ k ∈ Finset.Ico M N, ‖a k - a (k + 1)‖ =
            (∑ k ∈ Finset.range N, ‖a k - a (k + 1)‖) -
              ∑ k ∈ Finset.range M, ‖a k - a (k + 1)‖ :=
          eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico _ hMN)
        have hdM := hN₂ M (le_trans (le_max_right _ _) hM)
        have hdN := hN₂ N (le_trans (le_max_right _ _) (hM.trans hMN))
        have hIco_lt : ∑ k ∈ Finset.Ico M N, ‖a k - a (k + 1)‖ < ε / (6 * C) := by
          rw [hIco_sub]
          have hd_tri := dist_triangle_right (∑ k ∈ Finset.range N, ‖a k - a (k + 1)‖)
            (∑ k ∈ Finset.range M, ‖a k - a (k + 1)‖) (∑' k, ‖a k - a (k + 1)‖)
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
              fun _ _ _ ↦ norm_nonneg _))] at hd_tri
          have hsum_eps : ε / (12 * C) + ε / (12 * C) = ε / (6 * C) := by ring
          linarith
        calc (∑ k ∈ Finset.Ico M N, ‖S t k * (a k - a (k + 1))‖)
            ≤ C * ∑ k ∈ Finset.Ico M N, ‖a k - a (k + 1)‖ := hle_sum
          _ ≤ C * (ε / (6 * C)) := mul_le_mul_of_nonneg_left hIco_lt.le hC_pos.le
          _ ≤ ε / 6 := by
              have hdiv : C * (ε / (6 * C)) = ε / 6 := by field_simp [hC_pos.ne']
              linarith
      calc ‖S t N * a N - S t M * a M + ∑ k ∈ Finset.Ico M N, S t k * (a k - a (k + 1))‖
          ≤ ‖S t N * a N‖ + ‖S t M * a M‖ +
              ‖∑ k ∈ Finset.Ico M N, S t k * (a k - a (k + 1))‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ ε / 6 + ε / 6 + ε / 6 := by linarith
        _ = ε / 2 := by ring
    have hlim_norm : Tendsto (fun N ↦ ‖F N t - F M t‖) atTop (𝓝 ‖G t - F M t‖) :=
      ((hG_lim t ht).sub_const (F M t)).norm
    have hle_half := le_of_tendsto hlim_norm (eventually_atTop.mpr ⟨M, hMN_bound⟩)
    rw [dist_eq_norm]; linarith
  refine ⟨G, hunif.continuousOn (Eventually.of_forall fun N ↦ by fun_prop).frequently,
    hG_lim, fun t ht ↦ ?_⟩
  have ha_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖a n‖ ≤ B := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp ha0) (gt_mem_nhds zero_lt_one))
    let B : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun n ↦ ‖a n‖)
    refine ⟨B, le_trans zero_le_one (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n < N₀ + 1
    · exact (Finset.le_sup' (fun k ↦ ‖a k‖) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · exact (hN₀ n (by omega)).le.trans (le_max_left _ _)
  obtain ⟨B, _, hB⟩ := ha_bdd
  have hw_lt : ‖(t : ℂ) * x₁‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hx_le ht.1).trans_lt (by linarith [ht.2])
  have hsum : Summable (fun n : ℕ ↦ ((t : ℂ) * x₁) ^ (n + 1) * a (n + 1)) := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (norm_nonneg _) hw_lt).comp_injective
        (add_left_injective 1)).mul_right B) fun n ↦ ?_
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (hB (n +
      1)) (pow_nonneg (norm_nonneg _) _)
  have ht_tsum := hsum.hasSum.tendsto_sum_nat
  have hF_eq : ∀ N : ℕ, F N t = ∑ n ∈ Finset.range N, ((t : ℂ) * x₁) ^ (n + 1) * a (n + 1) :=
    fun N ↦ by
      have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      dsimp only [F]; rw [hIcc, Finset.sum_map]; rfl
  simp_rw [← hF_eq] at ht_tsum
  exact tendsto_nhds_unique (hG_lim t ⟨ht.1, ht.2.le⟩) ht_tsum

private lemma abel_rpow_coeff_props {F : ℕ → ℂ} {B : ℝ}
    (hF_bound : ∀ n : ℕ, ‖F n‖ ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ))
    (hF_step : ∀ n : ℕ, ‖F (n + 1) - F n‖ ≤ B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ)) :
    let a : ℕ → ℂ := fun m ↦ if m = 0 then 0 else F (m - 1) / (m : ℂ)
    Tendsto a atTop (𝓝 0) ∧ Summable (fun k : ℕ ↦ ‖a (k + 1) - a k‖) := by
  intro a
  have hB : 0 ≤ B := by
    have h0 := (norm_nonneg (F 0)).trans (hF_bound 0); simpa using h0
  refine ⟨?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (g := fun n : ℕ ↦ B * (n + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · dsimp only [a]
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, norm_div, Complex.norm_natCast,
        Nat.cast_add, Nat.cast_one]
      refine (div_le_div_of_nonneg_right (hF_bound n) (by positivity)).trans_eq ?_
      rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by norm_num,
        Real.rpow_sub (by positivity : (0 : ℝ) < n + 1), Real.rpow_one, mul_div_assoc]
    · simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul B
  · rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-7 / 4 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      refine (hs0.comp_injective (add_left_injective 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast _ 2,
        ← Real.rpow_sub (by positivity : (0 : ℝ) < n + 1)]
      norm_num
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs.mul_left (2 * B))
    dsimp only [a]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hsplit : F (n + 1) / ((n + 1 + 1 : ℕ) : ℂ) - F n / ((n + 1 : ℕ) : ℂ) =
        (F (n + 1) - F n) / ((n + 1 + 1 : ℕ) : ℂ) -
          F n / (((n + 1 : ℕ) : ℂ) * ((n + 1 + 1 : ℕ) : ℂ)) := by
      field_simp [h1, h2]; push_cast; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hc2 : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hc1, hc2]
    have hp1 : ‖F (n + 1) - F n‖ / ((n : ℝ) + 2) ≤
        B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      calc ‖F (n + 1) - F n‖ / ((n : ℝ) + 2)
          ≤ (B * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ)) / (n + 1 : ℝ) :=
            (div_le_div_of_nonneg_right (hF_step n) (by positivity)).trans
              (div_le_div_of_nonneg_left
                (div_nonneg (mul_nonneg hB (by positivity)) (by positivity))
                (by positivity) (by linarith))
        _ = B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
            rw [div_div, ← sq, mul_div_assoc]
    have hp2 : ‖F n‖ / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      calc ‖F n‖ / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          ≤ (B * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) / ((n + 1 : ℝ) * (n + 1 : ℝ)) :=
            (div_le_div_of_nonneg_right (hF_bound n) (by positivity)).trans
              (div_le_div_of_nonneg_left (mul_nonneg hB (by positivity)) (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
        _ = B * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) ^ 2) := by rw [← sq, mul_div_assoc]
    linarith

/-- Evaluation of $\mathrm{Li}_1(z)$ on the closed unit disc away from $z = 1$:
for `‖z‖ ≤ 1` and `z ≠ 1`, `ascMvPolylog [1] [z] = -Complex.log (1 - z)`. -/
theorem ascMvPolylog_one_singleton_eq_neg_log {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ascMvPolylog [1] [z] = -Complex.log (1 - z) := by
  have hab := abel_rpow_coeff_props (F := fun _ ↦ (1 : ℂ)) (B := 1)
    (fun n ↦ by
      simpa using Real.one_le_rpow (x := (n : ℝ) + 1) (z := (1 / 4 : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
    (fun _ ↦ by simp only [sub_self, norm_zero, one_div, one_mul]; positivity)
  let a : ℕ → ℂ := fun m ↦ if m = 0 then 0 else (1 : ℂ) / (m : ℂ)
  obtain ⟨G, hG_cont, hG_lim, hG_Ico⟩ := uniform_abel_limit_on_Icc hz hz1 hab.1 hab.2
  have hG1 : G 1 = ascMvPolylog [1] [z] := by
    have hlim1 := hG_lim 1 ⟨zero_le_one, le_rfl⟩
    have hlim2 := tendsto_mvHarmonicSum_reverse_ascMvPolylog (k := [1]) (z := [z])
      rfl (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; exact le_rfl)
      (fun w hw ↦ by simp only [List.mem_singleton] at hw; rwa [hw])
      (Or.inr (by simpa using hz1))
    have hcongr : (fun N ↦ ∑ m ∈ Finset.Icc 1 N, (((1 : ℝ) : ℂ) * z) ^ m * a m) =
        fun N ↦ MultipleZeta.mvHarmonicSum N [1].reverse [z].reverse := funext fun N ↦ by
      simp only [List.reverse_singleton, MultipleZeta.mvHarmonicSum_singleton,
        Complex.ofReal_one, one_mul, pow_one]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp [a, Nat.ne_of_gt (Finset.mem_Icc.mp hm).1, div_eq_mul_inv]
    rw [hcongr] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨δ, hδ_pos, hδ⟩ := real_one_sub_mul_pos_of_norm_le_one hz hz1
  let H : ℝ → ℂ := fun t ↦ -Complex.log (1 - (t : ℂ) * z)
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
      Or.inl (lt_of_lt_of_le hδ_pos (hδ t ht))
    have hlin : ContinuousAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) t := by fun_prop
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
      (Complex.differentiableAt_log hslit).continuousAt hlin).neg.continuousWithinAt
  have hGH : Set.EqOn G H (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    rw [hG_Ico t ht]
    have hw_lt : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hz ht.1).trans_lt (by linarith [ht.2])
    dsimp only [H]
    rw [← (Complex.hasSum_taylorSeries_neg_log' hw_lt).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [div_eq_mul_inv]
  have hGH_cl : Set.EqOn G H (Set.Icc (0 : ℝ) 1) :=
    hGH.of_subset_closure hG_cont hH_cont Set.Ico_subset_Icc_self
      (by rw [closure_Ico zero_lt_one.ne])
  simpa [H, hG1] using hGH_cl ⟨zero_le_one, le_rfl⟩

end UniformAbelLimit

/-! ### 4. Rational Polylogarithm Membership of Goncharov Integrals -/

section GoncharovPolylogMembership

private lemma goncharovRatioTail_norm_le_one :
    ∀ (ls : List ℕ) (a₀ : ℕ), 1 ≤ a₀ → (∀ x ∈ ls, a₀ < x) → ls.Pairwise (· < ·) →
      ∀ w ∈ MultipleZeta.goncharovRatioTail (-(a₀ : ℝ)) (ls.map fun a : ℕ ↦ -(a : ℝ)),
        ‖w‖ ≤ 1 := by
  intro ls; induction ls with
  | nil => intro _ _ _ _ _ hw; simp at hw
  | cons b bs ih =>
    intro a₀ ha₀ hlt hpair w hw
    simp only [List.map_cons, MultipleZeta.goncharovRatioTail_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hab : a₀ < b := hlt b List.mem_cons_self
      have ha_pos : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le ha₀ hab.le)
      rw [show (-(a₀ : ℝ)) / (-(b : ℝ)) = (a₀ : ℝ) / (b : ℝ) by ring,
        abs_of_pos (div_pos ha_pos hb_pos), div_le_one hb_pos]
      exact_mod_cast hab.le
    · rw [List.pairwise_cons] at hpair
      exact ih b (by have := hlt b List.mem_cons_self; omega) hpair.1 hpair.2 w hw'

private lemma goncharovRatioTail_neg_mem_ratPolylog_rats :
    ∀ (ls : List ℕ) (a₀ : ℕ), 1 ≤ a₀ → (∀ x ∈ ls, a₀ < x) → ls.Pairwise (· < ·) →
      ∃ qs : List ℚ, qs.length = ls.length ∧ (∀ q ∈ qs, |q| ≤ 1) ∧
        MultipleZeta.goncharovRatioTail (-(a₀ : ℝ)) (ls.map fun a : ℕ ↦ -(a : ℝ)) =
          qs.map fun q : ℚ ↦ (q : ℂ) := by
  intro ls; induction ls with
  | nil => intro _ _ _ _; exact ⟨[], by simp⟩
  | cons b bs ih =>
    intro a₀ ha₀ hlt hpair
    rw [List.pairwise_cons] at hpair
    have hab : a₀ < b := hlt b List.mem_cons_self
    obtain ⟨qs', hlen', hqle', hmap'⟩ := ih b (by omega) hpair.1 hpair.2
    let q₀ : ℚ := (a₀ : ℚ) / (b : ℚ)
    refine ⟨q₀ :: qs', by simp [hlen'], fun q hq ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · have hb_pos : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
        have hpos : (0 : ℚ) < q₀ := div_pos (by exact_mod_cast ha₀) hb_pos
        rw [abs_of_pos hpos, div_le_one hb_pos]; exact_mod_cast hab.le
      · exact hqle' q hq'
    · simp only [List.map_cons, MultipleZeta.goncharovRatioTail_cons, hmap']
      congr 1
      have heq : (-(a₀ : ℝ)) / (-(b : ℝ)) = (q₀ : ℝ) := by dsimp only [q₀]; push_cast; ring
      rw [heq]; push_cast; rfl

private lemma abel_goncharov_one_cons {rest : List ℕ} (hrest_ne : rest ≠ [])
    (hrest_ge : ∀ a ∈ rest, 2 ≤ a) (hrest_mono : rest.Pairwise (· < ·)) :
    ((-1 : ℝ) ^ (1 :: rest).length *
        MultipleZeta.goncharovIntegral ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) 1 : ℂ) =
      MultipleZeta.mvPolylog (List.replicate (1 :: rest).length 1)
        (MultipleZeta.goncharovRatios ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) 1) := by
  let cs : List ℂ :=
    MultipleZeta.goncharovRatioTail (-1 : ℝ) (rest.map fun a : ℕ ↦ -(a : ℝ))
  let ks : List ℕ := List.replicate rest.length 1
  have hlen_ks : ks.length = cs.length := by simp [ks, cs]
  have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ by simp [List.mem_replicate.mp hc]
  have hcs_norm : ∀ w ∈ cs, ‖w‖ ≤ 1 := by
    simpa [cs] using goncharovRatioTail_norm_le_one rest 1 le_rfl
      (fun x hx ↦ hrest_ge x hx) hrest_mono
  have hcs_pref : ∀ j < cs.length, ‖(cs.take (j + 1)).prod‖ ≤ 1 :=
    MultipleZeta.norm_prod_take_le_one_of_norm_le_one hcs_norm
  let C₀ : ℝ := ((4 * (ks.length + 1) + 1 : ℕ) : ℝ) ^ ks.length
  have hF_bound : ∀ n : ℕ, ‖MultipleZeta.mvHarmonicSum n ks cs‖ ≤
      C₀ * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := fun n ↦
    (MultipleZeta.norm_mvHarmonicSum_le_log_pow hlen_ks hks hcs_pref n).trans
      (MultipleZeta.one_add_log_pow_le_rpow_quarter ks.length n)
  have hF_step : ∀ n : ℕ,
      ‖MultipleZeta.mvHarmonicSum (n + 1) ks cs - MultipleZeta.mvHarmonicSum n ks cs‖ ≤
        C₀ * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := by
    intro n
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
    have hks' : ∀ c ∈ List.replicate bs.length 1, 1 ≤ c := fun c hc ↦ by
      simp [List.mem_replicate.mp hc]
    have hcs' : ∀ w ∈
        MultipleZeta.goncharovRatioTail (-(b : ℝ)) (bs.map fun a : ℕ ↦ -(a : ℝ)),
        ‖w‖ ≤ 1 :=
      goncharovRatioTail_norm_le_one bs b (by have := hrest_ge b List.mem_cons_self; omega)
        (List.pairwise_cons.mp hrest_mono).1 (List.pairwise_cons.mp hrest_mono).2
    have htail_le :
        ‖MultipleZeta.mvHarmonicSum n (List.replicate bs.length 1)
          (MultipleZeta.goncharovRatioTail (-(b : ℝ)) (bs.map fun a : ℕ ↦ -(a : ℝ)))‖ ≤
          C₀ * (n + 1 : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := (MultipleZeta.norm_mvHarmonicSum_le_log_pow (by simp) hks'
        (MultipleZeta.norm_prod_take_le_one_of_norm_le_one hcs') n).trans
        (by simpa only [List.length_replicate] using
          MultipleZeta.one_add_log_pow_le_rpow_quarter bs.length n)
      have hC_le : ((4 * (bs.length + 1) + 1 : ℕ) : ℝ) ^ bs.length ≤ C₀ := by
        dsimp only [C₀, ks]; simp only [List.length_replicate, List.length_cons]
        exact (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : 4 * (bs.length + 1) + 1 ≤ 4 * (bs.length + 1 + 1) + 1))
          bs.length).trans (pow_le_pow_right₀ (by push_cast; linarith) (Nat.le_succ _))
      exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    have hsucc : MultipleZeta.mvHarmonicSum (n + 1) ks cs -
          MultipleZeta.mvHarmonicSum n ks cs =
        (((-1 : ℝ) / -(b : ℝ) : ℝ) : ℂ) ^ (n + 1) / (n + 1 : ℂ) ^ 1 *
          MultipleZeta.mvHarmonicSum n (List.replicate bs.length 1)
            (MultipleZeta.goncharovRatioTail (-(b : ℝ)) (bs.map fun a : ℕ ↦ -(a : ℝ))) := by
      dsimp only [ks, cs]
      rw [List.length_cons, List.replicate_succ, List.map_cons,
        MultipleZeta.goncharovRatioTail_cons, MultipleZeta.mvHarmonicSum_succ,
        add_sub_cancel_left]
    rw [hsucc, norm_mul, norm_div, norm_pow, pow_one]
    have hcb : ‖(((-1 : ℝ) / -(b : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb_pos : (0 : ℝ) < b := by
        exact_mod_cast (by have := hrest_ge b List.mem_cons_self; omega : 0 < b)
      rw [show (-1 : ℝ) / -(b : ℝ) = 1 / (b : ℝ) by ring,
        abs_of_pos (div_pos zero_lt_one hb_pos), div_le_one hb_pos]
      exact_mod_cast (by have := hrest_ge b List.mem_cons_self; omega : 1 ≤ b)
    have hn_norm : ‖(n : ℂ) + 1‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn_norm]
    calc ‖(((-1 : ℝ) / -(b : ℝ) : ℝ) : ℂ)‖ ^ (n + 1) / (n + 1 : ℝ) *
          ‖MultipleZeta.mvHarmonicSum n (List.replicate bs.length 1)
            (MultipleZeta.goncharovRatioTail (-(b : ℝ)) (bs.map fun a : ℕ ↦ -(a : ℝ)))‖
        ≤ (1 / (n + 1 : ℝ)) * (C₀ * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hcb) (by positivity))
            htail_le (norm_nonneg _) (by positivity)
      _ = C₀ * (n + 1 : ℝ) ^ (1 / 4 : ℝ) / (n + 1 : ℝ) := by ring
  have hab := abel_rpow_coeff_props hF_bound hF_step
  let a : ℕ → ℂ := fun m ↦ if m = 0 then 0 else MultipleZeta.mvHarmonicSum (m - 1) ks cs / (m : ℂ)
  obtain ⟨G, hG_cont, hG_lim, hG_Ico⟩ :=
    uniform_abel_limit_on_Icc (x₁ := (-1 : ℂ)) (by simp) (by norm_num) hab.1 hab.2
  have hG1 : G 1 = MultipleZeta.mvPolylog (List.replicate (1 :: rest).length 1)
      (MultipleZeta.goncharovRatios ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) 1) := by
    have hlim1 := hG_lim 1 ⟨zero_le_one, le_rfl⟩
    have hcongr : (fun N ↦ ∑ m ∈ Finset.Icc 1 N, (((1 : ℝ) : ℂ) * (-1 : ℂ)) ^ m * a m) =
        fun N ↦ MultipleZeta.mvHarmonicSum N (1 :: ks) ((-1 : ℂ) :: cs) := funext fun N ↦ by
      rw [MultipleZeta.mvHarmonicSum_cons]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Complex.ofReal_one, one_mul, pow_one, a,
        ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)]
      ring
    rw [hcongr] at hlim1
    have hlim2 := MultipleZeta.tendsto_mvHarmonicSum_of_norm_le_one (k := 1 :: ks)
      (x := (-1 : ℂ) :: cs) (by simp [hlen_ks])
      (fun c hc ↦ by rcases List.mem_cons.mp hc with rfl | hc' <;> [exact le_rfl; exact hks c hc'])
      (fun w hw ↦ by rcases List.mem_cons.mp hw with rfl | hw' <;> [simp; exact hcs_norm w hw'])
      (Or.inr (by norm_num))
    simpa [ks, cs, List.replicate_succ] using tendsto_nhds_unique hlim1 hlim2
  let H : ℝ → ℂ := fun t ↦
    ((-1 : ℝ) ^ (1 :: rest).length *
      MultipleZeta.goncharovIntegral ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) t : ℂ)
  have havoid : ∀ x ∈ (1 :: rest).map (fun a : ℕ ↦ -(a : ℝ)), x ∉ Set.Icc (0 : ℝ) 1 := by
    intro x hx hxI; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have hb1 : 1 ≤ b := by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_rfl
      · exact le_trans (by decide) (hrest_ge b hb')
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
    linarith [hxI.1]
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t ↦ (((-1 : ℝ) ^ (1 :: rest).length *
        MultipleZeta.goncharovIntegral ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) t : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((MultipleZeta.continuousOn_goncharovIntegral (I := Set.Icc (0 : ℝ) 1)
          ⟨le_rfl, zero_le_one⟩ (convex_Icc 0 1) havoid).const_mul _)
    simpa [H] using h1
  have hGH : Set.EqOn G H (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    rw [hG_Ico t ht]
    have habs : ∀ x ∈ (1 :: rest).map (fun a : ℕ ↦ -(a : ℝ)), |t| < |x| := by
      intro x hx; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      have hb1 : 1 ≤ b := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact le_trans (by decide) (hrest_ge b hb')
      rw [abs_of_nonneg ht.1, abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]
      exact lt_of_lt_of_le ht.2 (by exact_mod_cast hb1)
    have hpref_t : ∀ j < ((-t : ℂ) :: cs).length,
        ‖(((-t : ℂ) :: cs).take (j + 1)).prod‖ < 1 := fun j hj ↦ by
      rw [List.take_succ_cons, List.prod_cons, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      have hcs_j : ‖(cs.take j).prod‖ ≤ 1 := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hj_lt : j - 1 < cs.length := by simp at hj; omega
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hcs_pref (j - 1) hj_lt
      calc t * ‖(cs.take j).prod‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hcs_j ht.1
        _ < 1 := by linarith [ht.2]
    have htsum := MultipleZeta.mvPolylog_cons_eq_tsum_of_norm_prod_take_lt_one (k₁ := 1)
      (ks := ks) (x₁ := (-t : ℂ)) (xs := cs) (by simp [hlen_ks]) hpref_t
    dsimp only [H]
    rw [← List.length_map (fun a : ℕ ↦ -(a : ℝ)),
      MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt habs,
      show MultipleZeta.goncharovRatios ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) t =
        (-t : ℂ) :: cs by simp [cs]; ring,
      show List.replicate ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)).length 1 = 1 :: ks by
        simp [ks, List.replicate_succ],
      htsum]
    refine tsum_congr fun n ↦ ?_
    simp only [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, pow_one]
    push_cast; ring
  have hGH_cl : Set.EqOn G H (Set.Icc (0 : ℝ) 1) :=
    hGH.of_subset_closure hG_cont hH_cont Set.Ico_subset_Icc_self
      (by rw [closure_Ico zero_lt_one.ne])
  simpa [H, hG1] using (hGH_cl ⟨zero_le_one, le_rfl⟩).symm

private lemma goncharov_mem_of_mvPolylog_rat {as : List ℕ} {qs : List ℚ}
    (hlen : qs.length = as.length) (hq_le : ∀ q ∈ qs, |q| ≤ 1)
    (hq_head : qs.getLast? ≠ some 1)
    (heq : ((-1 : ℝ) ^ as.length *
        MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1 : ℂ) =
      MultipleZeta.mvPolylog (List.replicate as.length 1)
        (qs.reverse.map fun q : ℚ ↦ (q : ℂ))) :
    MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1 ∈ ratPolylogSubalgebra := by
  have hval_re : ((-1 : ℝ) ^ as.length *
        MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1) =
      (ascMvPolylog (List.replicate as.length 1) (qs.map fun q : ℚ ↦ (q : ℂ))).re := by
    rw [← Complex.ofReal_re ((-1 : ℝ) ^ _ * _), Complex.ofReal_mul, Complex.ofReal_pow, heq,
      ascMvPolylog_def, List.reverse_replicate, ← List.map_reverse]
  have hmem := ascMvPolylog_mem_ratPolylogSubalgebra
    (k := List.replicate as.length 1) (z := qs)
    (by simp [hlen]) (fun c hc ↦ by simp [List.mem_replicate.mp hc]) hq_le (Or.inr hq_head)
  rw [← hval_re] at hmem
  have hmul : ((-1 : ℚ) ^ as.length) •
      ((-1 : ℝ) ^ as.length *
        MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1) =
      MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1 := by
    rw [Rat.smul_def]; push_cast
    rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
  rw [← hmul]
  exact Subalgebra.smul_mem ratPolylogSubalgebra hmem _

/-- For every strictly increasing list `as` of positive integers,
$G(-a_1, \dots, -a_k; 1) \in \mathfrak{L}_{\mathbb{Q}}$. -/
lemma goncharovIntegral_neg_strictMono_one_mem_ratPolylogSubalgebra {as : List ℕ}
    (hmono : as.Pairwise (· < ·)) (hpos : ∀ a ∈ as, 1 ≤ a) :
    MultipleZeta.goncharovIntegral (as.map fun a : ℕ ↦ -(a : ℝ)) 1 ∈ ratPolylogSubalgebra := by
  cases as with
  | nil => simp [ratPolylogSubalgebra.one_mem]
  | cons a₁ rest =>
    by_cases ha₁ : 2 ≤ a₁
    · have hge2 : ∀ a ∈ a₁ :: rest, 2 ≤ a := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ha₁
        · exact le_trans ha₁ ((List.pairwise_cons.mp hmono).1 a ha').le
      have habs : ∀ x ∈ (a₁ :: rest).map (fun a : ℕ ↦ -(a : ℝ)), |(1 : ℝ)| < |x| := by
        intro x hx; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        rw [abs_one, abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]
        exact_mod_cast (by have := hge2 b hb; omega : 1 < b)
      obtain ⟨qs', hlen', hqle', hmap'⟩ := goncharovRatioTail_neg_mem_ratPolylog_rats rest a₁
        (by omega) (List.pairwise_cons.mp hmono).1 (List.pairwise_cons.mp hmono).2
      let q₀ : ℚ := -(1 : ℚ) / (a₁ : ℚ)
      let qs : List ℚ := q₀ :: qs'
      have hq₀_abs : |q₀| ≤ 1 := by
        have ha_pos : (0 : ℚ) < a₁ := by exact_mod_cast (by omega : 0 < a₁)
        dsimp only [q₀]; rw [neg_div, abs_neg, abs_of_pos (div_pos zero_lt_one ha_pos),
          div_le_one ha_pos]
        exact_mod_cast (by omega : 1 ≤ a₁)
      have hq₀_ne : q₀ ≠ 1 := by
        have ha_pos : (0 : ℚ) < a₁ := by exact_mod_cast (by omega : 0 < a₁)
        have hneg : q₀ < 0 := by
          dsimp only [q₀]; rw [neg_div]; exact neg_lt_zero.mpr (div_pos zero_lt_one ha_pos)
        linarith
      have hrat_eq : MultipleZeta.goncharovRatios ((a₁ :: rest).map fun a : ℕ ↦ -(a : ℝ)) 1 =
          qs.reverse.reverse.map fun q : ℚ ↦ (q : ℂ) := by
        simp only [List.reverse_reverse, List.map_cons, MultipleZeta.goncharovRatios_cons, hmap',
          qs]
        congr 1; have heq : (1 : ℝ) / -(a₁ : ℝ) = (q₀ : ℝ) := by dsimp only [q₀]; push_cast; ring
        rw [heq]; push_cast; rfl
      refine goncharov_mem_of_mvPolylog_rat (as := a₁ :: rest) (qs := qs.reverse)
        (by simp [qs, hlen'])
        (fun q hq ↦ by rcases List.mem_cons.mp (List.mem_reverse.mp hq) with rfl | hq' <;>
          [exact hq₀_abs; exact hqle' q hq'])
        (by simp [qs, hq₀_ne]) ?_
      simpa only [hrat_eq, List.length_map] using
        MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_of_abs_lt habs
    · have ha₁_eq : a₁ = 1 := by have := hpos a₁ List.mem_cons_self; omega
      subst ha₁_eq
      rcases eq_or_ne rest [] with rfl | hrest_ne
      · have hlog2_eq : MultipleZeta.goncharovIntegral [(-1 : ℝ)] 1 = Real.log 2 := by
          rw [MultipleZeta.goncharovIntegral_cons]
          simp_rw [MultipleZeta.goncharovIntegral_nil, sub_neg_eq_add, one_div]
          have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) ((x + 1)⁻¹) x := fun x hx ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hx
            simpa [one_div] using ((hasDerivAt_id x).add_const 1).log (by dsimp; linarith [hx.1])
          have hint : IntervalIntegrable (fun x : ℝ ↦ (x + 1)⁻¹) volume 0 1 :=
            ((continuousOn_id.add continuousOn_const).inv₀
              (fun x hx ↦ by
                rw [Set.uIcc_of_le zero_le_one] at hx
                dsimp; linarith [hx.1])).intervalIntegrable
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
        simpa [hlog2_eq] using ratPolylogSubalgebra_nonvacuous.2.2.1
      · have hrest_ge : ∀ a ∈ rest, 2 ≤ a := fun a ha ↦ (List.pairwise_cons.mp hmono).1 a ha
        obtain ⟨qs', hlen', hqle', hmap'⟩ := goncharovRatioTail_neg_mem_ratPolylog_rats rest 1
          le_rfl hrest_ge (List.pairwise_cons.mp hmono).2
        let qs : List ℚ := (-1 : ℚ) :: qs'
        have hrat_eq : MultipleZeta.goncharovRatios ((1 :: rest).map fun a : ℕ ↦ -(a : ℝ)) 1 =
            qs.reverse.reverse.map fun q : ℚ ↦ (q : ℂ) := by
          simp only [List.reverse_reverse, List.map_cons, MultipleZeta.goncharovRatios_cons, hmap',
            qs]
          congr 1; norm_num
        refine goncharov_mem_of_mvPolylog_rat (as := 1 :: rest) (qs := qs.reverse)
          (by simp [qs, hlen'])
          (fun q hq ↦ by rcases List.mem_cons.mp (List.mem_reverse.mp hq) with rfl | hq' <;>
            [norm_num; exact hqle' q hq'])
          (by simp [qs]; norm_num) ?_
        simpa only [hrat_eq] using
          abel_goncharov_one_cons hrest_ne hrest_ge (List.pairwise_cons.mp hmono).2

end GoncharovPolylogMembership

end Papers.arxiv_2111_15062
