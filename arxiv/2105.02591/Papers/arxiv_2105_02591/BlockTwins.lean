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

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2105_02591.TwinIndependence

/-!
# Asymptotics of Guaranteed Block $r$-Twins in Permutations

Formalization of Section 3 (``) of Dudek, Grytczuk, and Ruciński (*Tight multiple
twins in permutations*, `arXiv:2105.02591`), establishing the asymptotic formula for the longest
guaranteed length $bt^{(r)}(n)$ of block $r$-twins in every permutation of $[n]$:
$$bt^{(r)}(n) = (1 + o(1)) \frac{\log n}{\log \log n}.$$

1. **Pigeonhole lower bound (`bt_ge_of_pigeonhole`)**: if $n \ge k((r - 1)k! + 1)$, partitioning
   $[n]$ into $(r - 1)k! + 1$ consecutive blocks of length $k$ yields $r$ similar blocks by the
   pigeonhole principle, so $bt^{(r)}(n) \ge k$.
2. **Lovász Local Lemma upper bound (`bt_lt_of_lll`)**: applying the symmetric Lovász Local
   Lemma (`ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma`) together
   with Lemma `\ref{ABCD}` (`prob_twinEvent_inter_eq`) to the family of $k$-spread $r$-tuples
   of blocks of length $k$ yields a permutation avoiding block $r$-twins of length $k$ whenever
   $e (k!)^{-(r-1)} (d + 1) \le 1$.
3. **Main asymptotic theorem (`bt_asymptotic`)**: combining both bounds via Stirling's lower
   bound (`Stirling.le_factorial_stirling`) and $k! \le k^k$ gives
   $bt^{(r)}(n) / (\log n / \log \log n) \to 1$ as $n \to \infty$ for every fixed $r \ge 2$.

## Main declarations

- `bt_ge_of_pigeonhole`, `bt_lt_of_lll`
- `bt_asymptotic` (Theorem `3.2` / `\ref{Theorem Block Twins}`)

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 3 (``),
  Lemma `3.1` (`\ref{LLL Symmetric}`), and Theorem `3.2` (`\ref{Theorem Block Twins}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermBlockTwins (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 1. Pigeonhole Lower Bound -/

section PigeonholeLowerBound

/-- **Pigeonhole lower bound for $bt^{(r)}(n)$**: if $n \ge k ((r - 1) k! + 1)$ with $r, k \ge 1$,
then every permutation of `Fin n` contains block $r$-twins of length $k$, so `k ≤ bt r n`. -/
theorem bt_ge_of_pigeonhole {r k n : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hn : k * ((r - 1) * k.factorial + 1) ≤ n) :
    k ≤ bt r n := by
  rw [le_bt_iff]
  intro π
  rw [le_btPerm_iff hr hk]
  let M : ℕ := (r - 1) * k.factorial + 1
  have hblock_bound : ∀ m : Fin M, m.1 * k + k ≤ n := by
    intro m
    have hm1 : m.1 + 1 ≤ M := m.2
    have hmul : (m.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k hm1
    have hcomm : M * k = k * ((r - 1) * k.factorial + 1) := by dsimp only [M]; ring
    nlinarith
  let blockEmb : Fin M → (Fin k ↪o Fin n) :=
    fun m ↦ shiftEmb (m.1 * k) (hblock_bound m)
  let stdMap : Fin M → Equiv.Perm (Fin k) :=
    fun m ↦ standardize (fun i : Fin k ↦ π (blockEmb m i))
      (fun i j hij ↦ (blockEmb m).injective (π.injective hij))
  have hex_fib : ∃ σ : Equiv.Perm (Fin k),
      r - 1 < #((Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ) := by
    by_contra hno
    push Not at hno
    have hsum_le :
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          #((Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ)) ≤
        #(Finset.univ : Finset (Equiv.Perm (Fin k))) * (r - 1) := by
      calc
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
            #((Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ))
          ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), (r - 1) :=
            Finset.sum_le_sum fun σ _ ↦ hno σ
        _ = #(Finset.univ : Finset (Equiv.Perm (Fin k))) * (r - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hpart : #(Finset.univ : Finset (Fin M)) =
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          #((Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ) :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart hsum_le
    dsimp only [M] at hpart
    nlinarith [Nat.factorial_pos k]
  obtain ⟨σ, hfib_gt⟩ := hex_fib
  let fib := (Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ
  have hr_le_fib : r ≤ #fib := by dsimp only [fib]; omega
  let pick : Fin r → Fin M := fun a ↦
    (fib.orderIsoOfFin rfl ⟨a.1, lt_of_lt_of_le a.2 hr_le_fib⟩).1
  have hpick_mem : ∀ a : Fin r, pick a ∈ fib := fun a ↦
    (fib.orderIsoOfFin rfl ⟨a.1, lt_of_lt_of_le a.2 hr_le_fib⟩).2
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have h1 := Subtype.ext hab
    have h2 := (fib.orderIsoOfFin rfl).injective h1
    exact Fin.ext (Fin.mk.inj h2)
  refine ⟨fun a ↦ blockEmb (pick a), fun a ↦ isBlockEmb_shiftEmb _ _,
    fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hj' := congrArg Fin.val hj
    dsimp only [blockEmb] at hj'
    simp only [shiftEmb_apply] at hj'
    have hi : i.1 < k := i.2
    have hjk : j.1 < k := j.2
    have hm_eq : (pick a).1 = (pick b).1 := by nlinarith
    exact hab (hpick_inj (Fin.ext hm_eq))
  · have hstd_a : stdMap (pick a) = σ := (Finset.mem_filter.mp (hpick_mem a)).2
    have hstd_b : stdMap (pick b) = σ := (Finset.mem_filter.mp (hpick_mem b)).2
    have hsim_a := similar_standardize_comp (fun i : Fin k ↦ π (blockEmb (pick a) i))
      (fun i j hij ↦ (blockEmb (pick a)).injective (π.injective hij)) (RelEmbedding.refl (· ≤ ·))
    have hsim_b := similar_standardize_comp (fun i : Fin k ↦ π (blockEmb (pick b) i))
      (fun i j hij ↦ (blockEmb (pick b)).injective (π.injective hij)) (RelEmbedding.refl (· ≤ ·))
    have hσ_eq : (fun i : Fin k ↦ stdMap (pick a) ((RelEmbedding.refl (· ≤ ·)) i)) =
        (fun i : Fin k ↦ stdMap (pick b) ((RelEmbedding.refl (· ≤ ·)) i)) :=
      congrArg (fun (τ : Equiv.Perm (Fin k)) (i : Fin k) ↦ τ ((RelEmbedding.refl (· ≤ ·)) i))
        (hstd_a.trans hstd_b.symm)
    exact hsim_a.symm.trans (hσ_eq ▸ hsim_b)

end PigeonholeLowerBound

/-! ### 2. Lovász Local Lemma Upper Bound -/

section LLLUpperBound

/-- A tuple `t : Fin r → Fin n` of block starting indices is **$k$-spread** if consecutive
starts are separated by at least `k` and the last block fits within `Fin n`. -/
def IsKSpread (n r k : ℕ) (t : Fin r → Fin n) : Prop :=
  (∀ j : Fin (r - 1), (t ⟨j.1, by omega⟩).1 + k ≤ (t ⟨j.1 + 1, by omega⟩).1) ∧
  (∀ hr : 1 ≤ r, (t ⟨r - 1, by omega⟩).1 + k ≤ n)

private lemma isKSpread_bound {n r k : ℕ} {t : Fin r → Fin n}
    (ht : IsKSpread n r k t) (a : Fin r) : (t a).1 + k ≤ n := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 a)
  have hmono : ∀ (m : ℕ) (hm : m < r), (t ⟨m, hm⟩).1 ≤ (t ⟨r - 1, by omega⟩).1 := by
    intro m
    have hdiff : ∀ d : ℕ, ∀ hm : m + d < r,
        (t ⟨m, by omega⟩).1 ≤ (t ⟨m + d, hm⟩).1 := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hm
        have hstep := ht.1 ⟨m + d, by omega⟩
        dsimp only at hstep
        have hprev := ih (by omega)
        have hidx : (⟨m + d + 1, by omega⟩ : Fin r) = ⟨m + (d + 1), hm⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hstep
        omega
    intro hm
    have heq : m + (r - 1 - m) = r - 1 := by omega
    have h := hdiff (r - 1 - m) (by omega)
    have hidx : (⟨m + (r - 1 - m), by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext heq
    rw [hidx] at h
    exact h
  exact (Nat.add_le_add_right (hmono a.1 a.2) k).trans (ht.2 hr)

private lemma isKSpread_sep {n r k : ℕ} {t : Fin r → Fin n}
    (ht : IsKSpread n r k t) {a b : Fin r} (hab : a < b) :
    (t a).1 + k ≤ (t b).1 := by
  have hstep : ∀ d : ℕ, ∀ hb : a.1 + 1 + d < r,
      (t a).1 + k ≤ (t ⟨a.1 + 1 + d, hb⟩).1 := by
    intro d
    induction d with
    | zero =>
      intro hb
      have h0 := ht.1 ⟨a.1, by omega⟩
      dsimp only at h0
      exact h0
    | succ d ih =>
      intro hb
      have hprev := ih (by omega)
      have hnext := ht.1 ⟨a.1 + 1 + d, by omega⟩
      dsimp only at hnext
      have hidx : (⟨a.1 + 1 + d + 1, by omega⟩ : Fin r) = ⟨a.1 + 1 + (d + 1), hb⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hnext
      omega
  have heq : a.1 + 1 + (b.1 - a.1 - 1) = b.1 := by omega
  have h := hstep (b.1 - a.1 - 1) (by omega)
  have hidx : (⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ : Fin r) = b := Fin.ext heq
  rw [hidx] at h
  exact h

private noncomputable def blockFamily {n r k : ℕ} (t : Fin r → Fin n) (ht : IsKSpread n r k t) :
    DisjointKFamily n r k where
  sets a := Finset.univ.map (shiftEmb (t a).1 (isKSpread_bound ht a)).toEmbedding
  card_eq a := by simp
  pairwise_disjoint a b hab := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_map] at hxa hxb
    rcases hxa with ⟨i, _, rfl⟩
    rcases hxb with ⟨j, _, hj⟩
    have hj' := congrArg Fin.val hj
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply] at hj'
    have hi : i.1 < k := i.2
    have hjk : j.1 < k := j.2
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hsep := isKSpread_sep ht hlt
      omega
    · exact hab heq
    · have hsep := isKSpread_sep ht hgt
      omega

private lemma strictMono_fin_eq {k : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrng : Set.range f = Set.range g) : f = g := by
  have hnat : ∀ (m : ℕ) (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hmem : f ⟨m, hm⟩ ∈ Set.range g := hrng ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
      obtain ⟨l, hl⟩ := hmem
      rcases lt_trichotomy l.1 m with hlm | hlm | hml
      · have heq := ih l.1 hlm l.isLt
        rw [← heq] at hl
        exact absurd (hf.injective hl)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · have hleq : l = ⟨m, hm⟩ := Fin.ext hlm
        subst hleq
        exact hl.symm
      · have hmem' : g ⟨m, hm⟩ ∈ Set.range f := hrng.symm ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
        obtain ⟨q, hq⟩ := hmem'
        have hfq : f q < f ⟨m, hm⟩ := by rw [hq, ← hl]; exact hg (Fin.mk_lt_mk.mpr hml)
        have hqm : q.1 < m := Fin.mk_lt_mk.mp (hf.lt_iff_lt.mp hfq)
        have heq := ih q.1 hqm q.isLt
        rw [heq] at hq
        exact absurd (hg.injective hq)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  ext x
  exact hnat x.1 x.isLt

private lemma hasBlockRTwins_iff_exists_kSpread {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) :
    HasBlockRTwins π r k ↔
      ∃ (t : Fin r → Fin n) (ht : IsKSpread n r k t), π ∈ twinEvent (blockFamily t ht) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨emb, hblk, hdisj, hsim⟩
    have hex : ∀ a : Fin r, ∃ (s : ℕ) (hs : s + k ≤ n), emb a = shiftEmb s hs :=
      fun a ↦ exists_shiftEmb_of_isBlockEmb hk (hblk a)
    let s : Fin r → ℕ := fun a ↦ (hex a).choose
    have hs_bound : ∀ a : Fin r, s a + k ≤ n := fun a ↦ (hex a).choose_spec.1
    have hs_eq : ∀ a : Fin r, emb a = shiftEmb (s a) (hs_bound a) :=
      fun a ↦ (hex a).choose_spec.2
    have hs_inj : Function.Injective s := by
      intro a b hab
      by_contra hne
      have hk0 : Fin k := ⟨0, hk⟩
      have h1 : emb a hk0 ∈ Set.range (emb a) := Set.mem_range_self hk0
      have h2 : emb a hk0 ∈ Set.range (emb b) := by
        refine ⟨hk0, Fin.ext ?_⟩
        rw [hs_eq a, hs_eq b]
        simp only [shiftEmb_apply]
        omega
      exact Set.disjoint_left.mp (hdisj a b hne) h1 h2
    let S_img : Finset ℕ := Finset.univ.image s
    have hS_card : #S_img = r := by
      rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin]
    let ord := S_img.orderIsoOfFin hS_card
    have hmem_s : ∀ a : Fin r, ∃ i : Fin r, s i = (ord a).1 := by
      intro a
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ord a).2
      exact ⟨i, hi⟩
    let σ : Fin r → Fin r := fun a ↦ (hmem_s a).choose
    have hσ_spec : ∀ a : Fin r, s (σ a) = (ord a).1 := fun a ↦ (hmem_s a).choose_spec
    have hσ_mono : StrictMono (s ∘ σ) := by
      intro a b hab
      dsimp only [Function.comp]
      rw [hσ_spec a, hσ_spec b]
      exact ord.strictMono hab
    let t : Fin r → Fin n := fun a ↦ ⟨s (σ a), by have := hs_bound (σ a); omega⟩
    have ht : IsKSpread n r k t := by
      refine ⟨fun j ↦ ?_, fun _ ↦ hs_bound (σ ⟨r - 1, by omega⟩)⟩
      dsimp only [t]
      have hlt : s (σ ⟨j.1, by omega⟩) < s (σ ⟨j.1 + 1, by omega⟩) :=
        hσ_mono (Fin.mk_lt_mk.mpr (by omega))
      by_contra hnot
      have hdiff : s (σ ⟨j.1 + 1, by omega⟩) - s (σ ⟨j.1, by omega⟩) < k := by omega
      let i₀ : Fin k := ⟨s (σ ⟨j.1 + 1, by omega⟩) - s (σ ⟨j.1, by omega⟩), hdiff⟩
      let j₀ : Fin k := ⟨0, hk⟩
      have hne : σ ⟨j.1, by omega⟩ ≠ σ ⟨j.1 + 1, by omega⟩ := by
        intro heq
        have hlt' := hlt
        rw [heq] at hlt'
        exact lt_irrefl _ hlt'
      have hmem1 : emb (σ ⟨j.1, by omega⟩) i₀ ∈ Set.range (emb (σ ⟨j.1, by omega⟩)) :=
        Set.mem_range_self i₀
      have hmem2 : emb (σ ⟨j.1, by omega⟩) i₀ ∈ Set.range (emb (σ ⟨j.1 + 1, by omega⟩)) := by
        refine ⟨j₀, Fin.ext ?_⟩
        rw [hs_eq _, hs_eq _]
        simp only [shiftEmb_apply]
        dsimp only [i₀, j₀]
        omega
      exact Set.disjoint_left.mp (hdisj _ _ hne) hmem1 hmem2
    refine ⟨t, ht, fun a b ↦ ?_⟩
    have hemb_eq : ∀ c : Fin r,
        finsetOrderEmb ((blockFamily t ht).sets c) ((blockFamily t ht).card_eq c) =
          emb (σ c) := by
      intro c
      have hshift : shiftEmb (t c).1 (isKSpread_bound ht c) = emb (σ c) := by
        rw [hs_eq (σ c)]
      have hset : (blockFamily t ht).sets c = Finset.univ.map (emb (σ c)).toEmbedding := by
        dsimp only [blockFamily]
        rw [hshift]
      have hrange : Set.range (finsetOrderEmb ((blockFamily t ht).sets c)
          ((blockFamily t ht).card_eq c)) = Set.range (emb (σ c)) := by
        rw [range_finsetOrderEmb, hset, Finset.coe_map, Finset.coe_univ, Set.image_univ]
        rfl
      exact RelEmbedding.ext fun x ↦
        congrFun (strictMono_fin_eq (finsetOrderEmb _ _).strictMono (emb (σ c)).strictMono hrange) x
    rw [hemb_eq a, hemb_eq b]
    exact hsim (σ a) (σ b)
  · rintro ⟨t, ht, hmem⟩
    obtain ⟨emb, hdisj, hsim⟩ := hasRTwins_of_mem_twinEvent hmem
    refine ⟨fun a ↦ shiftEmb (t a).1 (isKSpread_bound ht a),
      fun a ↦ isBlockEmb_shiftEmb _ _, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · have h1 := (blockFamily t ht).pairwise_disjoint a b hab
      rw [← Finset.disjoint_coe, ← range_finsetOrderEmb _ ((blockFamily t ht).card_eq a),
        ← range_finsetOrderEmb _ ((blockFamily t ht).card_eq b)] at h1
      have hset : ∀ c : Fin r,
          Set.range (finsetOrderEmb ((blockFamily t ht).sets c) ((blockFamily t ht).card_eq c)) =
            Set.range (shiftEmb (t c).1 (isKSpread_bound ht c)) := by
        intro c
        rw [range_finsetOrderEmb]
        dsimp only [blockFamily]
        rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
        rfl
      rwa [hset a, hset b] at h1
    · have heq : ∀ c : Fin r,
          finsetOrderEmb ((blockFamily t ht).sets c) ((blockFamily t ht).card_eq c) =
            shiftEmb (t c).1 (isKSpread_bound ht c) := by
        intro c
        have hset : (blockFamily t ht).sets c =
            Finset.univ.map (shiftEmb (t c).1 (isKSpread_bound ht c)).toEmbedding := rfl
        have hrng : Set.range (finsetOrderEmb ((blockFamily t ht).sets c)
            ((blockFamily t ht).card_eq c)) =
            Set.range (shiftEmb (t c).1 (isKSpread_bound ht c)) := by
          rw [range_finsetOrderEmb, hset, Finset.coe_map, Finset.coe_univ, Set.image_univ]
          rfl
        exact RelEmbedding.ext fun x ↦
          congrFun (strictMono_fin_eq (finsetOrderEmb _ _).strictMono
            (shiftEmb (t c).1 (isKSpread_bound ht c)).strictMono hrng) x
      dsimp only
      rw [← heq a, ← heq b]
      exact hmem a b

/-- **Lovász Local Lemma upper bound for $bt^{(r)}(n)$**: for `r ≥ 2` and `k ≥ 1`,
if the symmetric Local Lemma condition
`e * (1 / (k!)^(r - 1)) * ((r - 1) * r * (2 * k) * n^(r - 1) + 1) ≤ 1` holds, then there exists a
permutation of `Fin n` without block $r$-twins of length $k$, so `bt r n < k`. -/
theorem bt_lt_of_lll {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hlll : Real.exp 1 * (1 / ((k.factorial : ℝ) ^ (r - 1))) *
      ((((r - 1) * r * (2 * k) * n ^ (r - 1) : ℕ) : ℝ) + 1) ≤ 1) :
    bt r n < k := by
  classical
  let ι := Fin r → Fin n
  let J : Finset ι := Finset.univ.filter fun t ↦ IsKSpread n r k t
  let E : ι → Set (Equiv.Perm (Fin n)) := fun t ↦
    if ht : IsKSpread n r k t then twinEvent (blockFamily t ht) else ∅
  let D : Digraph ι :=
    { Adj := fun t t' ↦
        ∃ (ht : IsKSpread n r k t) (ht' : IsKSpread n r k t'),
          ¬ ∀ (j : Fin (r - 1)) (l : Fin r),
            Disjoint ((blockFamily t ht).sets ⟨j.1, by omega⟩) ((blockFamily t' ht').sets l) }
  let P := Equiv.Perm.uniformMeasure (Fin n)
  have hD : IsEventDependencyDigraph D E P := by
    refine ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun t ↦ ?_⟩
    by_cases ht : IsKSpread n r k t
    · have hEt : E t = twinEvent (blockFamily t ht) := dite_eq_left_of_eq_true (eq_true ht)
      rw [hEt]
      let S : Set ι := {t' : ι | t' ≠ t ∧ ¬ D.Adj t t'}
      let fam : Finset S → Set (Equiv.Perm (Fin n)) := fun F ↦ ⋂ u ∈ F, E u.1
      let C : Set (Set (Equiv.Perm (Fin n))) := Set.range fam
      have hC_pi : IsPiSystem C := by
        rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
        refine ⟨F₁ ∪ F₂, ?_⟩
        ext π
        simp only [fam, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
        exact ⟨fun hall ↦ ⟨fun (i : ↑S) hi ↦ hall i (.inl hi), fun (i : ↑S) hi ↦ hall i (.inr hi)⟩,
          fun ⟨h1, h2⟩ (i : ↑S) hi ↦ hi.elim (fun h ↦ h1 i h) (fun h ↦ h2 i h)⟩
      have hgen_le : MeasurableSpace.generateFrom (E '' S) ≤
          MeasurableSpace.generateFrom C := by
        rw [MeasurableSpace.generateFrom_le_iff]
        rintro _ ⟨u, huS, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨{⟨u, huS⟩}, ?_⟩
        ext π
        simp only [fam, Finset.mem_singleton, Set.iInter_iInter_eq_left]
      have hpi_single :
          IsPiSystem ({twinEvent (blockFamily t ht)} : Set (Set (Equiv.Perm (Fin n)))) := by
        rintro s hs u hu _
        rw [Set.mem_singleton_iff] at hs hu
        subst hs hu
        exact Set.mem_singleton_iff.mpr (Set.inter_self _)
      refine indep_of_indep_of_le_right ?_ hgen_le
      refine IndepSets.indep'
        (fun _ _ ↦ MeasurableSpace.measurableSet_top)
        (fun _ _ ↦ MeasurableSpace.measurableSet_top)
        hpi_single hC_pi ?_
      · intro s u hs hu
        rcases hu with ⟨F, rfl⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        dsimp only [fam, Kernel.const_apply]
        by_cases hsub : ∀ u ∈ F, IsKSpread n r k u.1
        · let m := #F
          let enum : Fin m ≃ F := F.equivFin.symm
          let A_seq : Fin (m + 1) → DisjointKFamily n r k := fun idx ↦
            Fin.cases (blockFamily t ht)
              (fun a ↦ blockFamily (enum a).1.1 (hsub (enum a).1 (enum a).2)) idx
          have hinter_F : (⋂ u ∈ F, E u.1) = ⋂ a : Fin m, twinEvent (A_seq a.succ) := by
            ext π
            simp only [Set.mem_iInter, A_seq, Fin.cases_succ]
            refine ⟨fun hall a ↦ ?_, fun hall u hu ↦ ?_⟩
            · have hspread := hsub (enum a).1 (enum a).2
              have hEu : E (enum a).1.1 = twinEvent (blockFamily (enum a).1.1 hspread) :=
                dite_eq_left_of_eq_true (eq_true hspread)
              rw [← hEu]
              exact hall (enum a).1 (enum a).2
            · have hspread := hsub u hu
              have hEu : E u.1 = twinEvent (blockFamily u.1 hspread) :=
                dite_eq_left_of_eq_true (eq_true hspread)
              rw [hEu]
              have ha := hall (enum.symm ⟨u, hu⟩)
              simpa using ha
          have hdisj_pref : ∀ (j : Fin (r - 1)) (a : Fin m) (l : Fin r),
              Disjoint ((A_seq 0).sets ⟨j.1, by omega⟩) ((A_seq a.succ).sets l) := by
            intro j a l
            have huS : (enum a).1.1 ∈ S := (enum a).1.2
            have hspread := hsub (enum a).1 (enum a).2
            have hnadj : ¬ D.Adj t (enum a).1.1 := huS.2
            by_contra hndisj
            exact hnadj ⟨ht, hspread, fun hall ↦ hndisj (hall j l)⟩
          have hinter_all : twinEvent (blockFamily t ht) ∩ (⋂ a : Fin m, twinEvent (A_seq a.succ)) =
              ⋂ idx : Fin (m + 1), twinEvent (A_seq idx) := by
            ext π
            simp only [Set.mem_inter_iff, Set.mem_iInter]
            refine ⟨fun ⟨h0, htail⟩ idx ↦ Fin.cases h0 htail idx,
              fun hall ↦ ⟨hall 0, fun a ↦ hall a.succ⟩⟩
          rw [hinter_F, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
            (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
            hinter_all,
            prob_twinEvent_inter_eq (n := n) (r := r) (t := m) (k := k) (s := r - 1)
              hr le_rfl (by omega) A_seq hdisj_pref,
            prob_twinEvent_eq (n := n) (r := r) (k := k) hr (blockFamily t ht), one_div]
        · push Not at hsub
          obtain ⟨u, huF, hu_not⟩ := hsub
          have hEu : E u.1 = ∅ := dite_eq_right_of_eq_false (eq_false hu_not)
          have hinter_empty : (⋂ v ∈ F, E v.1) = ∅ := by
            ext π
            simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
            intro hall
            have hmem := hall u huF
            rw [hEu] at hmem
            exact hmem
          rw [hinter_empty, Set.inter_empty, measure_empty, mul_zero]
    · have hEt : E t = ∅ := dite_eq_right_of_eq_false (eq_false ht)
      rw [hEt]
      refine indep_of_indep_of_le_left (indep_bot_left _) ?_
      rw [MeasurableSpace.generateFrom_le_iff]
      rintro _ hEq
      rw [Set.mem_singleton_iff] at hEq
      subst hEq
      exact @MeasurableSet.empty _ ⊥
  have hp : ∀ t ∈ J, P.real (E t) ≤ 1 / ((k.factorial : ℝ) ^ (r - 1)) := by
    intro t htJ
    have ht : IsKSpread n r k t := (Finset.mem_filter.mp htJ).2
    have hEt : E t = twinEvent (blockFamily t ht) := dite_eq_left_of_eq_true (eq_true ht)
    rw [hEt, prob_twinEvent_eq hr]
  have hdeg : ∀ t ∈ J, (D.outNeighborFinsetIn J t).card ≤
      (r - 1) * r * (2 * k) * n ^ (r - 1) := by
    intro t htJ
    have ht : IsKSpread n r k t := (Finset.mem_filter.mp htJ).2
    let Bad : Fin (r - 1) → Fin r → Finset ι := fun j l ↦
      Finset.univ.filter fun t' : ι ↦
        (t' l).1 ∈ Finset.Ico ((t ⟨j.1, by omega⟩).1 + 1 - k) ((t ⟨j.1, by omega⟩).1 + k)
    have hsub_union : D.outNeighborFinsetIn J t ⊆
        (Finset.univ : Finset (Fin (r - 1) × Fin r)).biUnion fun jl ↦ Bad jl.1 jl.2 := by
      intro t' ht'
      rw [Digraph.mem_outNeighborFinsetIn] at ht'
      rcases ht'.2.2 with ⟨_, ht'sp, hnot_disj⟩
      push Not at hnot_disj
      obtain ⟨j, l, hnd⟩ := hnot_disj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxj, hxl⟩
      dsimp only [blockFamily] at hxj hxl
      rw [Finset.mem_map] at hxj hxl
      rcases hxj with ⟨a, _, rfl⟩
      rcases hxl with ⟨b, _, hb_eq⟩
      have hb_eq' := congrArg Fin.val hb_eq
      simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply] at hb_eq'
      have ha : a.1 < k := a.2
      have hb : b.1 < k := b.2
      refine Finset.mem_biUnion.mpr ⟨(j, l), Finset.mem_univ _, ?_⟩
      dsimp only
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨Finset.mem_univ _, by omega, by omega⟩
    have hbad_card : ∀ (j : Fin (r - 1)) (l : Fin r), #(Bad j l) ≤ (2 * k) * n ^ (r - 1) := by
      intro j l
      let Box :=
        (Finset.Ico ((t ⟨j.1, by omega⟩).1 + 1 - k) ((t ⟨j.1, by omega⟩).1 + k)) ×ˢ
          (Finset.univ : Finset (Fin (r - 1) → Fin n))
      let e_r : Fin ((r - 1) + 1) ≃ Fin r := finCongr (by omega)
      let l' : Fin ((r - 1) + 1) := e_r.symm l
      let proj : ι → ℕ × (Fin (r - 1) → Fin n) :=
        fun t' ↦ ((t' l).1, fun b : Fin (r - 1) ↦ t' (e_r (l'.succAbove b)))
      have hinj : Set.InjOn proj (Bad j l) := by
        intro t₁ _ t₂ _ hproj
        have h1 : (t₁ l).1 = (t₂ l).1 := (Prod.mk.inj hproj).1
        have h2 : (fun b : Fin (r - 1) ↦ t₁ (e_r (l'.succAbove b))) =
            fun b : Fin (r - 1) ↦ t₂ (e_r (l'.succAbove b)) := (Prod.mk.inj hproj).2
        ext a
        by_cases hal : a = l
        · subst hal; exact h1
        · have hal' : e_r.symm a ≠ l' := fun h ↦ hal (e_r.symm.injective h)
          obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hal'
          have ha_eq : e_r (l'.succAbove b) = a := by rw [hb, Equiv.apply_symm_apply]
          rw [← ha_eq]
          exact congrArg Fin.val (congrFun h2 b)
      have hmaps : ∀ t' ∈ Bad j l, proj t' ∈ Box := by
        intro t' ht'
        rw [Finset.mem_filter] at ht'
        exact Finset.mem_product.mpr ⟨ht'.2, Finset.mem_univ _⟩
      calc
        #(Bad j l) ≤ #Box := Finset.card_le_card_of_injOn proj hmaps hinj
        _ = #(Finset.Ico ((t ⟨j.1, by omega⟩).1 + 1 - k) ((t ⟨j.1, by omega⟩).1 + k)) *
              #(Finset.univ : Finset (Fin (r - 1) → Fin n)) := Finset.card_product _ _
        _ ≤ (2 * k) * n ^ (r - 1) := by
          rw [Nat.card_Ico, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ (by omega)
    calc
      #(D.outNeighborFinsetIn J t) ≤
          #((Finset.univ : Finset (Fin (r - 1) × Fin r)).biUnion fun jl ↦ Bad jl.1 jl.2) :=
        Finset.card_le_card hsub_union
      _ ≤ ∑ jl ∈ (Finset.univ : Finset (Fin (r - 1) × Fin r)), #(Bad jl.1 jl.2) :=
        Finset.card_biUnion_le
      _ ≤ ∑ _jl ∈ (Finset.univ : Finset (Fin (r - 1) × Fin r)), (2 * k) * n ^ (r - 1) :=
        Finset.sum_le_sum fun jl _ ↦ hbad_card jl.1 jl.2
      _ = (r - 1) * r * (2 * k) * n ^ (r - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
        ring
  obtain ⟨π, hπ⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hD hp hdeg hlll
  rw [bt_lt_iff]
  refine ⟨π, ?_⟩
  rw [btPerm_lt_iff (by omega) hk, hasBlockRTwins_iff_exists_kSpread hr hk]
  rintro ⟨t, ht, hmem⟩
  have htJ : t ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hEt : E t = twinEvent (blockFamily t ht) := dite_eq_left_of_eq_true (eq_true ht)
  exact hπ t htJ (hEt ▸ hmem)

end LLLUpperBound

/-! ### 3. Main Asymptotic Theorem (`\ref{Theorem Block Twins}`) -/

section Asymptotics

private lemma tendsto_log_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma tendsto_log_log_div_log_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
  tendsto_log_div_self_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) atTop atTop := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <| by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_log_div_self_zero, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  have hcomp := hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine hcomp.congr fun n ↦ ?_
  simp [inv_div]

private lemma tendsto_log_log_log_div_log_log_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log n)) / Real.log (Real.log n))
      atTop (𝓝 0) :=
  tendsto_log_div_self_zero.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- **Theorem `3.2` (`\ref{Theorem Block Twins}`)**: for every fixed integer `r ≥ 2`,
$$bt^{(r)}(n) = (1 + o(1)) \frac{\log n}{\log \log n}$$
as $n \to \infty$. -/
theorem bt_asymptotic {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (bt r n : ℝ) / (Real.log n / Real.log (Real.log n))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
  have hL_top : Tendsto L atTop atTop := tendsto_log_div_log_log_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlower : ∀ᶠ n : ℕ in atTop, 1 - δ ≤ (bt r n : ℝ) / L n := by
    have h1 : ∀ᶠ n : ℕ in atTop, 4 / δ ≤ L n := hL_top.eventually (eventually_ge_atTop (4 / δ))
    have h2 : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log (Real.log n) :=
      hllog_top.eventually (eventually_ge_atTop (Real.exp 1))
    have h3 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log n) / Real.log n < δ / 4 :=
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by linarith))
    have h4 : ∀ᶠ n : ℕ in atTop, Real.log r / Real.log n < δ / 4 := by
      have hconst : Tendsto (fun n : ℕ ↦ Real.log r / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      exact hconst.eventually (gt_mem_nhds (by linarith))
    have h5 : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ n := eventually_ge_atTop 2
    filter_upwards [h1, h2, h3, h4, h5] with n hnL hnllog hn_ratio1 hn_ratio2 hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hllogn_pos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (Real.exp_pos 1) hnllog
    have hL_pos : 0 < L n := div_pos hlogn_pos hllogn_pos
    let k : ℕ := ⌊(1 - δ / 2) * L n⌋₊
    have hk_le : (k : ℝ) ≤ (1 - δ / 2) * L n :=
      Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
    have hk_gt : (1 - δ / 2) * L n - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hk_ge_one : 1 ≤ k := by
      have h1_lt : (1 : ℝ) < (k : ℝ) := by
        have h4d : 1 ≤ (δ / 2) * L n := by
          have : 4 / δ ≤ L n := hnL
          have hmul := mul_le_mul_of_nonneg_left this hδ_pos.le
          have hcancel : δ * (4 / δ) = 4 := mul_div_cancel₀ 4 hδ_pos.ne'
          linarith
        have hL4 : 4 ≤ L n := by
          have hmul := mul_le_mul (min_le_right (ε / 2) (1 / 2)) hnL (by positivity) (by norm_num)
          have hcancel : δ * (4 / δ) = 4 := mul_div_cancel₀ 4 hδ_pos.ne'
          linarith
        have hexp : (1 - δ / 2) * L n = L n - (δ / 2) * L n := by ring
        have h_ub : (δ / 2) * L n ≤ (1 / 4) * L n :=
          mul_le_mul_of_nonneg_right (by linarith [min_le_right (ε / 2) (1 / 2)]) hL_pos.le
        linarith
      exact_mod_cast h1_lt.le
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_le_L : (k : ℝ) ≤ L n := by nlinarith
    have hlogk_le : Real.log k ≤ Real.log (Real.log n) := by
      calc
        Real.log k ≤ Real.log (L n) := Real.log_le_log hk_pos hk_le_L
        _ = Real.log (Real.log n) - Real.log (Real.log (Real.log n)) :=
          Real.log_div hlogn_pos.ne' hllogn_pos.ne'
        _ ≤ Real.log (Real.log n) := by
          have hlll : 1 ≤ Real.log (Real.log (Real.log n)) := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) hnllog
          linarith
    have hprod_bound : k * ((r - 1) * k.factorial + 1) ≤ r * k ^ (k + 1) := by
      have hfac : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      have hmul1 : (r - 1) * k.factorial + 1 ≤ r * k ^ k := by
        have hkk : 1 ≤ k ^ k := Nat.one_le_pow k k (by omega)
        calc
          (r - 1) * k.factorial + 1 ≤ (r - 1) * k ^ k + 1 * k ^ k :=
            Nat.add_le_add (Nat.mul_le_mul_left (r - 1) hfac) (by omega)
          _ = ((r - 1) + 1) * k ^ k := (Nat.add_mul (r - 1) 1 (k ^ k)).symm
          _ = r * k ^ k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      calc
        k * ((r - 1) * k.factorial + 1) ≤ k * (r * k ^ k) := Nat.mul_le_mul_left k hmul1
        _ = r * (k ^ k * k) := by ring
        _ = r * k ^ (k + 1) := by rw [pow_succ]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hlog_rhs : Real.log ((r : ℝ) * (k : ℝ) ^ (k + 1)) ≤ Real.log n := by
      rw [Real.log_mul hr_pos.ne' (pow_ne_zero _ hk_pos.ne'), Real.log_pow, Nat.cast_add,
        Nat.cast_one]
      have hmul_llog : ((k : ℝ) + 1) * Real.log k ≤
          ((1 - δ / 2) * L n + 1) * Real.log (Real.log n) :=
        mul_le_mul (by linarith) hlogk_le (Real.log_nonneg (by exact_mod_cast hk_ge_one))
          (by linarith)
      have hL_mul : L n * Real.log (Real.log n) = Real.log n :=
        div_mul_cancel₀ _ hllogn_pos.ne'
      have h1' : Real.log (Real.log n) < (δ / 4) * Real.log n :=
        (div_lt_iff₀ hlogn_pos).mp hn_ratio1
      have h2' : Real.log r < (δ / 4) * Real.log n :=
        (div_lt_iff₀ hlogn_pos).mp hn_ratio2
      calc
        Real.log r + ((k : ℝ) + 1) * Real.log k
            ≤ Real.log r + ((1 - δ / 2) * L n + 1) * Real.log (Real.log n) := by linarith
        _ = Real.log r + (1 - δ / 2) * (L n * Real.log (Real.log n)) + Real.log (Real.log n) := by
          ring
        _ = Real.log r + (1 - δ / 2) * Real.log n + Real.log (Real.log n) := by rw [hL_mul]
        _ ≤ Real.log n := by linarith
    have hnat_bound : k * ((r - 1) * k.factorial + 1) ≤ n := by
      have hreal : ((r * k ^ (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        exact (Real.log_le_log_iff (by positivity) hn_pos).mp hlog_rhs
      exact hprod_bound.trans (by exact_mod_cast hreal)
    have hbt_ge : (k : ℝ) ≤ (bt r n : ℝ) :=
      Nat.cast_le.mpr (bt_ge_of_pigeonhole (by omega) hk_ge_one hnat_bound)
    have hsub_ge : (1 - δ) * L n ≤ (k : ℝ) := by
      have h1_le : 1 ≤ (δ / 2) * L n := by
        have hmul := mul_le_mul_of_nonneg_left hnL hδ_pos.le
        have hcancel : δ * (4 / δ) = 4 := mul_div_cancel₀ 4 hδ_pos.ne'
        linarith
      linarith
    exact (le_div_iff₀ hL_pos).mpr (hsub_ge.trans hbt_ge)
  have hupper : ∀ᶠ n : ℕ in atTop, (bt r n : ℝ) / L n ≤ 1 + δ := by
    let η : ℝ := δ / (4 * (1 + δ / 2))
    have hη_pos : 0 < η := by positivity
    have h1 : ∀ᶠ n : ℕ in atTop, 4 / δ ≤ L n := hL_top.eventually (eventually_ge_atTop (4 / δ))
    have h2 : ∀ᶠ n : ℕ in atTop,
        Real.log (Real.log (Real.log n)) / Real.log (Real.log n) < η / 2 :=
      tendsto_log_log_log_div_log_log_zero.eventually (gt_mem_nhds (half_pos hη_pos))
    have h3 : ∀ᶠ n : ℕ in atTop, 2 / η ≤ Real.log (Real.log n) :=
      hllog_top.eventually (eventually_ge_atTop (2 / η))
    have h4 : ∀ᶠ n : ℕ in atTop,
        (1 + Real.log (4 * (r : ℝ) ^ 2) + Real.log (Real.log n)) / Real.log n < δ / 4 := by
      have hc : Tendsto (fun n : ℕ ↦
          (1 + Real.log (4 * (r : ℝ) ^ 2)) / Real.log n + Real.log (Real.log n) / Real.log n)
          atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop hlog_top).add tendsto_log_log_div_log_zero
      rw [zero_add] at hc
      filter_upwards [hc.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))] with n hn
      rwa [add_div]
    have h5 : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ n := eventually_ge_atTop 2
    filter_upwards [h1, h2, h3, h4, h5] with n hnL hn_lll hn_ll hn_tail hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hllogn_pos : 0 < Real.log (Real.log n) := by
      have : 0 < 2 / η := by positivity
      linarith
    have hL_pos : 0 < L n := div_pos hlogn_pos hllogn_pos
    let k : ℕ := ⌊(1 + δ / 2) * L n⌋₊ + 1
    have hk_gt : (1 + δ / 2) * L n < (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hk_le : (k : ℝ) ≤ (1 + δ) * L n := by
      rw [Nat.cast_add, Nat.cast_one]
      have hfl : (⌊(1 + δ / 2) * L n⌋₊ : ℝ) ≤ (1 + δ / 2) * L n :=
        Nat.floor_le (mul_nonneg (by positivity) hL_pos.le)
      have h1_le : 1 ≤ (δ / 2) * L n := by
        have hmul := mul_le_mul_of_nonneg_left hnL hδ_pos.le
        have hcancel : δ * (4 / δ) = 4 := mul_div_cancel₀ 4 hδ_pos.ne'
        linarith
      linarith
    have hk_ge_one : 1 ≤ k := Nat.le_add_left 1 _
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge_one
    have hk_le_logn : (k : ℝ) ≤ Real.log n := by
      have h2_le_ll : 2 ≤ Real.log (Real.log n) := by
        have hmul := mul_le_mul_of_nonneg_left hn_ll hη_pos.le
        rw [mul_div_cancel₀ 2 hη_pos.ne'] at hmul
        have hη_le_one : η ≤ 1 := by
          dsimp only [η]
          rw [div_le_one (by positivity)]
          linarith
        nlinarith
      have hL_le : L n ≤ Real.log n / 2 :=
        div_le_div_of_nonneg_left hlogn_pos.le two_pos h2_le_ll
      have h1d : 1 + δ ≤ 2 := by linarith
      nlinarith
    have hlogk_ge : (1 - η) * Real.log (Real.log n) ≤ Real.log k - 1 := by
      have hL_le_k : L n ≤ (k : ℝ) := by nlinarith
      have hlog_L : Real.log (L n) ≤ Real.log k := Real.log_le_log hL_pos hL_le_k
      rw [Real.log_div hlogn_pos.ne' hllogn_pos.ne'] at hlog_L
      have hlll_lt : Real.log (Real.log (Real.log n)) < (η / 2) * Real.log (Real.log n) :=
        (div_lt_iff₀ hllogn_pos).mp hn_lll
      have h1_le : 1 ≤ (η / 2) * Real.log (Real.log n) := by
        have hmul := mul_le_mul_of_nonneg_left hn_ll hη_pos.le
        have hcancel : η * (2 / η) = 2 := mul_div_cancel₀ 2 hη_pos.ne'
        linarith
      linarith
    have hstir : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hst := Stirling.le_factorial_stirling k
      have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
        rw [Real.one_le_sqrt]
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk_ge_one]
      calc
        ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
        _ ≤ (k.factorial : ℝ) := hst
    have hdeg_le : ((((r - 1) * r * (2 * k) * n ^ (r - 1) : ℕ) : ℝ) + 1) ≤
        4 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1) := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge_one
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (r - 1) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      have h1_le : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1) := by
        have hr2_ge : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr_ge1
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr2_ge hk_ge1) hn_ge1
        linarith
      push_cast
      have hprod : ((r - 1 : ℕ) : ℝ) * (r : ℝ) * (2 * (k : ℝ)) * (n : ℝ) ^ (r - 1) ≤
          2 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1) := by
        nlinarith
      linarith
    have hlog_lhs : Real.log (Real.exp 1 * (4 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1))) ≤
        ((r - 1 : ℕ) : ℝ) * (k : ℝ) * (Real.log k - 1) := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hr1_ge : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      rw [Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (pow_ne_zero _ hn_pos.ne'),
        Real.log_mul (by positivity) hk_pos.ne', Real.log_pow]
      have hlogk_le_ll : Real.log k ≤ Real.log (Real.log n) :=
        Real.log_le_log hk_pos hk_le_logn
      have htail_lt : 1 + Real.log (4 * (r : ℝ) ^ 2) + Real.log (Real.log n) <
          (δ / 4) * Real.log n :=
        (div_lt_iff₀ hlogn_pos).mp hn_tail
      have hL_mul : L n * Real.log (Real.log n) = Real.log n :=
        div_mul_cancel₀ _ hllogn_pos.ne'
      have hη_id : (1 + δ / 2) * (1 - η) = 1 + δ / 4 := by
        dsimp only [η]
        have hne : 4 * (1 + δ / 2) ≠ 0 := by positivity
        field_simp [hne]
        ring
      have hprod_ge : (1 + δ / 4) * Real.log n ≤ (k : ℝ) * (Real.log k - 1) := by
        have h1_le_k : (1 + δ / 2) * L n ≤ (k : ℝ) := hk_gt.le
        have hnn : 0 ≤ (1 - η) * Real.log (Real.log n) := by
          have : η ≤ 1 := by
            dsimp only [η]
            have : 0 < 4 * (1 + δ / 2) := by positivity
            rw [div_le_one this]
            linarith
          nlinarith
        calc
          (1 + δ / 4) * Real.log n
              = ((1 + δ / 2) * (1 - η)) * (L n * Real.log (Real.log n)) := by
                rw [hη_id, hL_mul]
          _ = ((1 + δ / 2) * L n) * ((1 - η) * Real.log (Real.log n)) := by ring
          _ ≤ (k : ℝ) * (Real.log k - 1) :=
                mul_le_mul h1_le_k hlogk_ge hnn (by positivity)
      have hnonneg_k : 0 ≤ (k : ℝ) * (Real.log k - 1) :=
        (mul_nonneg (by positivity) hlogn_pos.le).trans hprod_ge
      have hstep3 : (δ / 4) * Real.log n + ((r - 1 : ℕ) : ℝ) * Real.log n ≤
          ((r - 1 : ℕ) : ℝ) * ((1 + δ / 4) * Real.log n) := by
        have hrw : ((r - 1 : ℕ) : ℝ) * ((1 + δ / 4) * Real.log n) =
            ((r - 1 : ℕ) : ℝ) * (δ / 4) * Real.log n + ((r - 1 : ℕ) : ℝ) * Real.log n := by ring
        rw [hrw]
        have hmul_le : (δ / 4) * Real.log n ≤ ((r - 1 : ℕ) : ℝ) * ((δ / 4) * Real.log n) :=
          le_mul_of_one_le_left (by positivity) hr1_ge
        linarith [show ((r - 1 : ℕ) : ℝ) * (δ / 4) * Real.log n =
          ((r - 1 : ℕ) : ℝ) * ((δ / 4) * Real.log n) by ring]
      calc
        1 + (Real.log (4 * (r : ℝ) ^ 2) + Real.log k + ((r - 1 : ℕ) : ℝ) * Real.log n)
            ≤ (1 + Real.log (4 * (r : ℝ) ^ 2) + Real.log (Real.log n)) +
                ((r - 1 : ℕ) : ℝ) * Real.log n := by linarith
        _ ≤ (δ / 4) * Real.log n + ((r - 1 : ℕ) : ℝ) * Real.log n := by linarith
        _ ≤ ((r - 1 : ℕ) : ℝ) * ((1 + δ / 4) * Real.log n) := hstep3
        _ ≤ ((r - 1 : ℕ) : ℝ) * ((k : ℝ) * (Real.log k - 1)) :=
              mul_le_mul_of_nonneg_left hprod_ge (by linarith)
        _ = ((r - 1 : ℕ) : ℝ) * (k : ℝ) * (Real.log k - 1) := by ring
    have hlll_cond : Real.exp 1 * (1 / ((k.factorial : ℝ) ^ (r - 1))) *
        ((((r - 1) * r * (2 * k) * n ^ (r - 1) : ℕ) : ℝ) + 1) ≤ 1 := by
      have hpow_ge : ((k : ℝ) / Real.exp 1) ^ (k * (r - 1)) ≤ (k.factorial : ℝ) ^ (r - 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hstir (r - 1)
      have hlog_pow : Real.log (((k : ℝ) / Real.exp 1) ^ (k * (r - 1))) =
          ((r - 1 : ℕ) : ℝ) * (k : ℝ) * (Real.log k - 1) := by
        rw [Real.log_pow, Real.log_div hk_pos.ne' (Real.exp_ne_zero 1), Real.log_exp, Nat.cast_mul]
        ring
      have hexp_le : Real.exp 1 * (4 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1)) ≤
          (k.factorial : ℝ) ^ (r - 1) := by
        have h1 : Real.exp 1 * (4 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) ^ (r - 1)) ≤
            ((k : ℝ) / Real.exp 1) ^ (k * (r - 1)) :=
          (Real.log_le_log_iff (by positivity) (by positivity)).mp (hlog_pow ▸ hlog_lhs)
        exact h1.trans hpow_ge
      have hfac_pow_pos : (0 : ℝ) < (k.factorial : ℝ) ^ (r - 1) :=
        pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (r - 1)
      rw [one_div, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_one hfac_pow_pos]
      exact (mul_le_mul_of_nonneg_left hdeg_le (Real.exp_pos 1).le).trans hexp_le
    have hbt_lt : (bt r n : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (bt_lt_of_lll hr hk_ge_one hlll_cond).le
    exact (div_le_iff₀ hL_pos).mpr (hbt_lt.trans hk_le)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hlower, hupper] with n hlo hhi
  rw [Real.dist_eq, abs_lt]
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h1 : 1 - δ ≤ (bt r n : ℝ) / (Real.log n / Real.log (Real.log n)) := hlo
  have h2 : (bt r n : ℝ) / (Real.log n / Real.log (Real.log n)) ≤ 1 + δ := hhi
  constructor <;> linarith

end Asymptotics

end Papers.arxiv_2105_02591
