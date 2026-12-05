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
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2105_02591.TwinIndependence

/-!
# Constant Upper Bound for Guaranteed Tight $r$-Twins

Formalization of Section 4.1 (``) of Dudek, Grytczuk, and Ruciński (*Tight multiple
twins in permutations*, `arXiv:2105.02591`), establishing that for every $n \ge 1$ and $r \ge 3$,
$$tt^{(r)}(n) \le 15 r.$$

1. **Order-determined support independence (`indep_of_orderDetermined_disjoint_support`)**: any
   event determined solely by the relative order of $\Pi_n$ on a subset $A \subseteq [n]$ is
   independent of any event determined solely by $\Pi_n$ on a disjoint subset $B \subseteq [n]$,
   proved via `card_fiber_similar_prefix`.
2. **Block-tight union bound (`prob_tightBlockEvent_le`)**: for any fixed block $K$ of length
   $r k$, the event that $\Pi_n$ spans tight $r$-twins on $K$ has probability at most
   $(r k)! / (k!)^{2 r - 1}$ by `card_ordered_partitions` and `prob_twinEvent_eq`.
3. **Asymmetric Lovász Local Lemma (`tt_le_fifteen_mul`)**: setting $c = 15 r$ and weights
   $x_m = 2^{-m}$ for $m \ge c$ satisfies the asymmetric Local Lemma condition
   (`ProbabilityTheory.exists_forall_notMem_of_asymmetric_lovasz_local_lemma`), producing a
   permutation $\pi \in S_n$ avoiding tight $r$-twins of every length $m \ge 15 r$.

## Main declarations

- `tt_le_fifteen_mul` (Theorem `4.2` / `\ref{Theorem Tight Twins}`)

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 4.1 (``),
  Lemma `4.1` (`\ref{LLL}`), and Theorem `4.2` (`\ref{Theorem Tight Twins}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermTightUpper (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 1. Independence of Order-Determined Events on Disjoint Supports -/

section OrderIndependence

private lemma strictMono_perm_eq_of_lt_iff {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k))
    (h : ∀ i j : Fin k, σ₁ i < σ₁ j ↔ σ₂ i < σ₂ j) : σ₁ = σ₂ := by
  have hmono : StrictMono (fun i : Fin k ↦ ((σ₁ (σ₂.symm i)).1 : ℕ)) := by
    intro i j hij
    have hlt1 : σ₂ (σ₂.symm i) < σ₂ (σ₂.symm j) := by simpa using hij
    exact (h (σ₂.symm i) (σ₂.symm j)).mpr hlt1
  have hrng : Set.range (fun i : Fin k ↦ ((σ₁ (σ₂.symm i)).1 : ℕ)) =
      Set.range (fun i : Fin k ↦ (i.1 : ℕ)) := by
    ext m
    simp only [Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ₁ (σ₂.symm i), rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ₂ (σ₁.symm i), by simp⟩
  have hid : (fun i : Fin k ↦ ((σ₁ (σ₂.symm i)).1 : ℕ)) = fun i : Fin k ↦ (i.1 : ℕ) := by
    have hnat : ∀ (m : ℕ) (hm : m < k), ((σ₁ (σ₂.symm ⟨m, hm⟩)).1 : ℕ) = m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hmem : (m : ℕ) ∈ Set.range (fun i : Fin k ↦ ((σ₁ (σ₂.symm i)).1 : ℕ)) := by
          rw [hrng]; exact ⟨⟨m, hm⟩, rfl⟩
        obtain ⟨l, hl⟩ := hmem
        dsimp only at hl
        rcases lt_trichotomy l.1 m with hlm | hlm | hml
        · have heq := ih l.1 hlm l.isLt
          have hfin_eq : (⟨l.1, l.isLt⟩ : Fin k) = l := rfl
          rw [hfin_eq, hl] at heq
          omega
        · have hleq : l = ⟨m, hm⟩ := Fin.ext hlm
          subst hleq
          exact hl
        · have hflt : ((σ₁ (σ₂.symm ⟨m, hm⟩)).1 : ℕ) < ((σ₁ (σ₂.symm l)).1 : ℕ) :=
            hmono (Fin.mk_lt_mk.mpr hml)
          rw [hl] at hflt
          have heq := ih ((σ₁ (σ₂.symm ⟨m, hm⟩)).1 : ℕ) hflt (σ₁ (σ₂.symm ⟨m, hm⟩)).2
          have hfin : σ₂.symm ⟨((σ₁ (σ₂.symm ⟨m, hm⟩)).1 : ℕ), (σ₁ (σ₂.symm ⟨m, hm⟩)).2⟩ =
              σ₂.symm ⟨m, hm⟩ :=
            σ₁.injective (Fin.ext heq)
          have hval := congrArg Fin.val (σ₂.symm.injective hfin)
          dsimp only at hval
          omega
    ext i
    exact hnat i.1 i.isLt
  ext i
  have hi := congrFun hid (σ₂ i)
  rw [Equiv.symm_apply_apply] at hi
  exact hi

/-- Any event `U` determined solely by the relative order of `π` on `A` is independent under
`Equiv.Perm.uniformMeasure (Fin n)` of any event `V` determined solely by the values of `π`
on a disjoint set `B`. -/
theorem indep_of_orderDetermined_disjoint_support {n : ℕ}
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {U V : Set (Equiv.Perm (Fin n))}
    (hU : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      (∀ x ∈ A, ∀ y ∈ A, π₁ x < π₁ y ↔ π₂ x < π₂ y) → (π₁ ∈ U ↔ π₂ ∈ U))
    (hV : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      (∀ x ∈ B, π₁ x = π₂ x) → (π₁ ∈ V ↔ π₂ ∈ V)) :
    IndepSet U V (Equiv.Perm.uniformMeasure (Fin n)) := by
  classical
  let k : ℕ := #A
  have hA : #A = k := rfl
  have hkn : k ≤ n := by
    calc
      k = #A := rfl
      _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  let stdA : Equiv.Perm (Fin n) → Equiv.Perm (Fin k) := fun π ↦
    standardize (fun i : Fin k ↦ π (finsetOrderEmb A hA i))
      (fun i j hij ↦ (finsetOrderEmb A hA).injective (π.injective hij))
  have hstd_eq_imp : ∀ π₁ π₂ : Equiv.Perm (Fin n), stdA π₁ = stdA π₂ → (π₁ ∈ U ↔ π₂ ∈ U) := by
    intro π₁ π₂ hstd
    refine hU π₁ π₂ fun x hx y hy ↦ ?_
    have hx' : x ∈ Set.range (finsetOrderEmb A hA) := by
      rw [range_finsetOrderEmb]; exact hx
    have hy' : y ∈ Set.range (finsetOrderEmb A hA) := by
      rw [range_finsetOrderEmb]; exact hy
    obtain ⟨i, rfl⟩ := hx'
    obtain ⟨j, rfl⟩ := hy'
    have h1 := standardize_lt_iff (fun m : Fin k ↦ π₁ (finsetOrderEmb A hA m))
      (fun m₁ m₂ hm ↦ (finsetOrderEmb A hA).injective (π₁.injective hm)) i j
    have h2 := standardize_lt_iff (fun m : Fin k ↦ π₂ (finsetOrderEmb A hA m))
      (fun m₁ m₂ hm ↦ (finsetOrderEmb A hA).injective (π₂.injective hm)) i j
    change stdA π₁ i < stdA π₁ j ↔ _ at h1
    change stdA π₂ i < stdA π₂ j ↔ _ at h2
    rw [← h1, ← h2, hstd]
  let AllPerm := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let U_fin := AllPerm.filter fun π ↦ @Decidable.decide (π ∈ U) (Classical.propDecidable _)
  let V_fin := AllPerm.filter fun π ↦ @Decidable.decide (π ∈ V) (Classical.propDecidable _)
  let S_U := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun σ ↦
    ∃ π ∈ U_fin, stdA π = σ
  have hU_eq : U_fin = AllPerm.filter fun π ↦ stdA π ∈ S_U := by
    ext π
    simp only [U_fin, S_U, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨fun hπ ↦ ⟨π, hπ, rfl⟩, ?_⟩
    rintro ⟨π₀, hπ₀, hstd⟩
    exact (hstd_eq_imp π π₀ hstd.symm).mpr hπ₀
  have hUV_eq : U_fin ∩ V_fin = V_fin.filter fun π ↦ stdA π ∈ S_U := by
    ext π
    simp only [Finset.mem_inter, hU_eq, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let Uc : Finset (Fin n) := Finset.univ \ A
  let Restr := {g : Uc → Fin n // Function.Injective g}
  let restrMap : Equiv.Perm (Fin n) → Restr := fun π ↦
    ⟨fun x ↦ π x.1, fun x y hxy ↦ Subtype.ext (π.injective hxy)⟩
  let Img := (Finset.univ : Finset Restr).filter fun g ↦ ∃ π : Equiv.Perm (Fin n), restrMap π = g
  have hB_sub_Uc : B ⊆ Uc := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hAB hx⟩
  have hfiber_counts : ∀ σ : Equiv.Perm (Fin k),
      #(V_fin.filter fun π ↦ stdA π = σ) * n.factorial =
        #(AllPerm.filter fun π ↦ stdA π = σ) * #V_fin := by
    intro σ
    let ref : Fin k → Fin n := fun i ↦ ⟨(σ i).1, lt_of_lt_of_le (σ i).2 hkn⟩
    have href : Function.Injective ref := fun i j hij ↦ σ.injective (Fin.ext (Fin.mk.inj hij))
    have hstd_iff_sim : ∀ π : Equiv.Perm (Fin n),
        stdA π = σ ↔ Similar (fun i : Fin k ↦ π (finsetOrderEmb A hA i)) ref := by
      intro π
      refine ⟨fun hstd i j ↦ ?_, fun hsim ↦ ?_⟩
      · have h1 := standardize_lt_iff (fun m : Fin k ↦ π (finsetOrderEmb A hA m))
          (fun m₁ m₂ hm ↦ (finsetOrderEmb A hA).injective (π.injective hm)) i j
        change stdA π i < stdA π j ↔ _ at h1
        rw [← h1, hstd]
        rfl
      · refine strictMono_perm_eq_of_lt_iff (stdA π) σ fun i j ↦ ?_
        have h1 := standardize_lt_iff (fun m : Fin k ↦ π (finsetOrderEmb A hA m))
          (fun m₁ m₂ hm ↦ (finsetOrderEmb A hA).injective (π.injective hm)) i j
        change stdA π i < stdA π j ↔ _ at h1
        rw [h1]
        exact hsim i j
    have hfiber_g : ∀ g ∈ Img,
        #(AllPerm.filter fun π ↦ restrMap π = g) = k.factorial ∧
        #(AllPerm.filter fun π ↦ restrMap π = g ∧ stdA π = σ) = 1 := by
      intro g hg
      obtain ⟨π₀, hπ₀_g⟩ := (Finset.mem_filter.mp hg).2
      let g_ext : Fin n → Fin n := fun x ↦ if hx : x ∈ Uc then g.1 ⟨x, hx⟩ else x
      have hg_ext_inj : Set.InjOn g_ext Uc := by
        intro x hx y hy hxy
        dsimp only [g_ext] at hxy
        rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hx)),
          dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hy))] at hxy
        exact congrArg Subtype.val (g.2 hxy)
      have heq1 : (AllPerm.filter fun π ↦ restrMap π = g) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ ∀ x ∈ Uc, π x = g_ext x := by
        ext π
        simp only [AllPerm, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hrg x hx ↦ ?_, fun hag ↦ Subtype.ext (funext fun ⟨x, hx⟩ ↦ ?_)⟩
        · have h1 : (restrMap π).1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩ :=
            congrFun (congrArg Subtype.val hrg) ⟨x, hx⟩
          dsimp only [g_ext]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
          exact h1
        · have h1 := hag x hx
          dsimp only [g_ext] at h1
          rw [dite_eq_left_of_eq_true (eq_true hx)] at h1
          exact h1
      have hUc_card : #Uc = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hsub : Fintype.card (Fin n) - #Uc = k := by
        rw [Fintype.card_fin, hUc_card]
        omega
      have hc1 : #(AllPerm.filter fun π ↦ restrMap π = g) = k.factorial := by
        rw [heq1]
        convert Equiv.Perm.card_filter_eqOn_finset Uc g_ext hg_ext_inj using 2
        · ext π; simp
        · exact hsub.symm
      have hUc_eq :
          (Finset.univ \ Finset.univ.biUnion (fun _ : Fin 1 ↦ A) : Finset (Fin n)) = Uc := by
        ext x
        simp [Uc]
      have heq2 : (AllPerm.filter fun π ↦ restrMap π = g ∧ stdA π = σ) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
            @Decidable.decide
              ((∀ x ∈ (Finset.univ \ Finset.univ.biUnion (fun _ : Fin 1 ↦ A) : Finset (Fin n)),
                  π x = g_ext x) ∧
               (∀ j : Fin 1,
                 Similar (fun i : Fin k ↦ π (finsetOrderEmb ((fun _ : Fin 1 ↦ A) j) hA i)) ref))
              (Classical.propDecidable _) := by
        rw [hUc_eq]
        ext π
        simp only [AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        refine ⟨fun ⟨hrg, hstd⟩ ↦ ⟨fun x hx ↦ ?_, fun _ ↦ (hstd_iff_sim π).mp hstd⟩,
          fun ⟨hag, hsim⟩ ↦ ⟨Subtype.ext (funext fun ⟨x, hx⟩ ↦ ?_),
            (hstd_iff_sim π).mpr (hsim 0)⟩⟩
        · have h1 : (restrMap π).1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩ :=
            congrFun (congrArg Subtype.val hrg) ⟨x, hx⟩
          dsimp only [g_ext]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
          exact h1
        · have h1 := hag x hx
          dsimp only [g_ext] at h1
          rw [dite_eq_left_of_eq_true (eq_true hx)] at h1
          exact h1
      have hc2 : #(AllPerm.filter fun π ↦ restrMap π = g ∧ stdA π = σ) = 1 := by
        have hmul := card_fiber_similar_prefix (fun _ : Fin 1 ↦ A) (fun _ ↦ hA)
          (fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne) href g_ext
          (hUc_eq ▸ hg_ext_inj)
        rw [one_mul, pow_one, ← heq2] at hmul
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (hmul.trans (one_mul _).symm)
      exact ⟨hc1, hc2⟩
    let ImgV := Img.filter fun g ↦ ∃ π ∈ V_fin, restrMap π = g
    have hV_imp : ∀ π₁ π₂ : Equiv.Perm (Fin n), restrMap π₁ = restrMap π₂ → (π₁ ∈ V ↔ π₂ ∈ V) := by
      intro π₁ π₂ hrg
      refine hV π₁ π₂ fun x hxB ↦ ?_
      have hxUc : x ∈ Uc := hB_sub_Uc hxB
      exact congrFun (congrArg Subtype.val hrg) ⟨x, hxUc⟩
    have hV_card : #V_fin = #ImgV * k.factorial := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := ImgV)]
      · have hterm : ∀ g ∈ ImgV, #(V_fin.filter fun π ↦ restrMap π = g) = k.factorial := by
          intro g hgV
          obtain ⟨hgImg, ⟨π₀, hπ₀V, hπ₀g⟩⟩ := Finset.mem_filter.mp hgV
          have hfeq : (V_fin.filter fun π ↦ restrMap π = g) =
              AllPerm.filter fun π ↦ restrMap π = g := by
            ext π
            simp only [V_fin, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            refine ⟨fun h ↦ h.2, fun hrg ↦ ⟨?_, hrg⟩⟩
            have hπ₀V' := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
              (Finset.mem_filter.mp hπ₀V).2
            exact (hV_imp π π₀ (hrg.trans hπ₀g.symm)).mpr hπ₀V'
          rw [hfeq]
          exact (hfiber_g g hgImg).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      · intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩, π, hπ, rfl⟩
    have hV_std_card : #(V_fin.filter fun π ↦ stdA π = σ) = #ImgV := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := ImgV)]
      · have hterm : ∀ g ∈ ImgV,
            #((V_fin.filter fun π ↦ stdA π = σ).filter fun π ↦ restrMap π = g) = 1 := by
          intro g hgV
          obtain ⟨hgImg, ⟨π₀, hπ₀V, hπ₀g⟩⟩ := Finset.mem_filter.mp hgV
          have hfeq : ((V_fin.filter fun π ↦ stdA π = σ).filter fun π ↦ restrMap π = g) =
              AllPerm.filter fun π ↦ restrMap π = g ∧ stdA π = σ := by
            ext π
            simp only [V_fin, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            refine ⟨fun ⟨⟨_, hstd⟩, hrg⟩ ↦ ⟨hrg, hstd⟩, fun ⟨hrg, hstd⟩ ↦ ⟨⟨?_, hstd⟩, hrg⟩⟩
            have hπ₀V' := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
              (Finset.mem_filter.mp hπ₀V).2
            exact (hV_imp π π₀ (hrg.trans hπ₀g.symm)).mpr hπ₀V'
          rw [hfeq]
          exact (hfiber_g g hgImg).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      · intro π hπ
        have hπV := (Finset.mem_filter.mp hπ).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩, π, hπV, rfl⟩
    have hall_card : #AllPerm = #Img * k.factorial := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := Img)]
      · rw [Finset.sum_congr rfl fun g hg ↦ (hfiber_g g hg).1, Finset.sum_const, smul_eq_mul]
      · intro π _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩
    have hall_std_card : #(AllPerm.filter fun π ↦ stdA π = σ) = #Img := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := Img)]
      · have hterm : ∀ g ∈ Img,
            #((AllPerm.filter fun π ↦ stdA π = σ).filter fun π ↦ restrMap π = g) = 1 := by
          intro g hg
          have hfeq : ((AllPerm.filter fun π ↦ stdA π = σ).filter fun π ↦ restrMap π = g) =
              AllPerm.filter fun π ↦ restrMap π = g ∧ stdA π = σ := by
            ext π; simp only [Finset.mem_filter]; tauto
          rw [hfeq]
          exact (hfiber_g g hg).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      · intro π _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩
    have hn_fac : #AllPerm = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    calc
      #(V_fin.filter fun π ↦ stdA π = σ) * n.factorial
          = #ImgV * (#Img * k.factorial) := by rw [hV_std_card, ← hn_fac, hall_card]
      _ = #Img * (#ImgV * k.factorial) := by ring
      _ = #(AllPerm.filter fun π ↦ stdA π = σ) * #V_fin := by rw [hall_std_card, hV_card]
  have hsum_rel : #(U_fin ∩ V_fin) * n.factorial = #U_fin * #V_fin := by
    have h1 : #(U_fin ∩ V_fin) = ∑ σ ∈ S_U, #(V_fin.filter fun π ↦ stdA π = σ) := by
      rw [hUV_eq, Finset.card_eq_sum_card_fiberwise (f := stdA) (t := S_U)]
      · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        congr 1; ext π; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hσ⟩, h.2⟩⟩
      · intro π hπ; exact (Finset.mem_filter.mp hπ).2
    have h2 : #U_fin = ∑ σ ∈ S_U, #(AllPerm.filter fun π ↦ stdA π = σ) := by
      rw [hU_eq, Finset.card_eq_sum_card_fiberwise (f := stdA) (t := S_U)]
      · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        congr 1; ext π; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hσ⟩, h.2⟩⟩
      · intro π hπ; exact (Finset.mem_filter.mp hπ).2
    rw [h1, h2, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ hfiber_counts σ
  have hmeasU : MeasurableSet U := MeasurableSpace.measurableSet_top
  have hmeasV : MeasurableSet V := MeasurableSpace.measurableSet_top
  rw [indepSet_iff_measure_inter_eq_mul hmeasU hmeasV (Equiv.Perm.uniformMeasure (Fin n)),
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]
  have hset_UV :
      U ∩ V = ((U_fin ∩ V_fin : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [U_fin, V_fin, AllPerm, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hset_U : U = (U_fin : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [U_fin, AllPerm, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hset_V : V = (V_fin : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [V_fin, AllPerm, @decide_eq_true_eq _ (Classical.propDecidable _)]
  rw [hset_UV, hset_U, hset_V, Equiv.Perm.uniformMeasure_real_finset,
    Equiv.Perm.uniformMeasure_real_finset, Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin]
  have hcast : (#(U_fin ∩ V_fin) : ℝ) * (n.factorial : ℝ) = (#U_fin : ℝ) * (#V_fin : ℝ) := by
    exact_mod_cast hsum_rel
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_mul_div_comm, div_eq_div_iff hfac_pos.ne' (mul_pos hfac_pos hfac_pos).ne']
  nlinarith

end OrderIndependence

/-! ### 2. Block-Tight Twin Events and Union Bound -/

section BlockTightEvents

/-- The set of positions `[s, s + len)` inside `Fin n`. -/
private def blockSpan {n : ℕ} (s len : ℕ) (hs : s + len ≤ n) : Finset (Fin n) :=
  Finset.univ.map (shiftEmb s hs).toEmbedding

/-- The event $\mathcal{A}_K$ that $\Pi_n$ spans tight $r$-twins of length $k$ on the block
`[s, s + r * k)`. -/
private def tightBlockEvent (n r k s : ℕ) (hs : s + r * k ≤ n) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) |
    ∃ (emb : Fin r → (Fin k ↪o Fin n)),
      (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
      (∀ a b : Fin r, Similar (π ∘ emb a) (π ∘ emb b)) ∧
      (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs)}

private lemma tightBlockEvent_orderDetermined {n r k s : ℕ} (hs : s + r * k ≤ n)
    (π₁ π₂ : Equiv.Perm (Fin n))
    (hord : ∀ x ∈ blockSpan s (r * k) hs, ∀ y ∈ blockSpan s (r * k) hs, π₁ x < π₁ y ↔ π₂ x < π₂ y) :
    π₁ ∈ tightBlockEvent n r k s hs ↔ π₂ ∈ tightBlockEvent n r k s hs := by
  suffices h : ∀ (σ₁ σ₂ : Equiv.Perm (Fin n)),
      (∀ x ∈ blockSpan s (r * k) hs, ∀ y ∈ blockSpan s (r * k) hs, σ₁ x < σ₁ y ↔ σ₂ x < σ₂ y) →
      σ₁ ∈ tightBlockEvent n r k s hs → σ₂ ∈ tightBlockEvent n r k s hs from
    ⟨h π₁ π₂ hord, h π₂ π₁ fun x hx y hy ↦ (hord x hx y hy).symm⟩
  rintro σ₁ σ₂ ho ⟨emb, hdisj, hsim, hunion⟩
  refine ⟨emb, hdisj, fun a b i j ↦ ?_, hunion⟩
  have hmem : ∀ (c : Fin r) (m : Fin k), emb c m ∈ blockSpan s (r * k) hs := by
    intro c m
    have h1 : emb c m ∈ Set.range (shiftEmb s hs) := by
      rw [← hunion]
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_range_self m⟩
    obtain ⟨idx, hidx⟩ := h1
    rw [← hidx]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ idx)
  change σ₂ (emb a i) < σ₂ (emb a j) ↔ σ₂ (emb b i) < σ₂ (emb b j)
  rw [← ho _ (hmem a i) _ (hmem a j), ← ho _ (hmem b i) _ (hmem b j)]
  exact hsim a b i j

private lemma tightBlockEvent_support {n r k s : ℕ} (hs : s + r * k ≤ n)
    (π₁ π₂ : Equiv.Perm (Fin n))
    (heq : ∀ x ∈ blockSpan s (r * k) hs, π₁ x = π₂ x) :
    π₁ ∈ tightBlockEvent n r k s hs ↔ π₂ ∈ tightBlockEvent n r k s hs := by
  refine tightBlockEvent_orderDetermined hs π₁ π₂ fun x hx y hy ↦ ?_
  rw [heq x hx, heq y hy]

/-- Union bound on `tightBlockEvent`: `P(A_K) ≤ (r * k)! / (k!)^(2 * r - 1)`. -/
private lemma prob_tightBlockEvent_le {n r k s : ℕ} (hr : 2 ≤ r)
    (hs : s + r * k ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real (tightBlockEvent n r k s hs) ≤
      ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) := by
  classical
  let Part :=
    (Fintype.piFinset fun _ : Fin r ↦ (Finset.univ : Finset (Fin (r * k))).powerset).filter
      fun B ↦
        @Decidable.decide
          ((∀ j : Fin r, #(B j) = k) ∧
           (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
           Finset.univ.biUnion B = (Finset.univ : Finset (Fin (r * k))))
          (Classical.propDecidable _)
  have hpart_card : #Part * (k.factorial ^ r) = (r * k).factorial :=
    card_ordered_partitions r k (Finset.univ : Finset (Fin (r * k))) (by simp)
  let mkFam : Part → DisjointKFamily n r k := fun B ↦
    have hB := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
      (Finset.mem_filter.mp B.2).2
    { sets := fun j ↦ (B.1 j).map (shiftEmb s hs).toEmbedding
      card_eq := fun j ↦ by simp [hB.1 j]
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨a, ha, rfl⟩
        rcases hx₂ with ⟨b, hb, hba⟩
        have hab : b = a := (shiftEmb s hs).injective hba
        subst hab
        exact Finset.disjoint_left.mp (hB.2.1 j₁ j₂ hne) ha hb }
  have hsub_union : tightBlockEvent n r k s hs ⊆ ⋃ B : Part, twinEvent (mkFam B) := by
    rintro π ⟨emb, hdisj, hsim, hunion⟩
    let B_fn : Fin r → Finset (Fin (r * k)) := fun a ↦
      Finset.univ.image fun i : Fin k ↦
        ⟨(emb a i).1 - s, by
          have hmem : emb a i ∈ Set.range (shiftEmb s hs) := by
            rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, Set.mem_range_self i⟩
          obtain ⟨idx, hidx⟩ := hmem
          have hval := congrArg Fin.val hidx
          change s + idx.1 = (emb a i).1 at hval
          have hidx_lt : idx.1 < r * k := idx.2
          omega⟩
    have hB_mem_part : B_fn ∈ Part := by
      rw [Finset.mem_filter, Fintype.mem_piFinset,
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      refine ⟨fun _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _),
        fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fun i j hij ↦ ?_, Finset.card_univ, Fintype.card_fin]
        have hmem_i : emb a i ∈ Set.range (shiftEmb s hs) := by
          rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, Set.mem_range_self i⟩
        have hmem_j : emb a j ∈ Set.range (shiftEmb s hs) := by
          rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, Set.mem_range_self j⟩
        obtain ⟨idx_i, hi⟩ := hmem_i
        obtain ⟨idx_j, hj⟩ := hmem_j
        have hvi := congrArg Fin.val hi
        have hvj := congrArg Fin.val hj
        change s + idx_i.1 = (emb a i).1 at hvi
        change s + idx_j.1 = (emb a j).1 at hvj
        have hv := congrArg Fin.val hij
        dsimp only [B_fn] at hv
        exact (emb a).injective (Fin.ext (by omega))
      · rw [Finset.disjoint_left]
        intro idx hidx_a hidx_b
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hidx_a
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hidx_b
        have hmem_i : emb a i ∈ Set.range (shiftEmb s hs) := by
          rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, Set.mem_range_self i⟩
        have hmem_j : emb b j ∈ Set.range (shiftEmb s hs) := by
          rw [← hunion]; exact Set.mem_iUnion.mpr ⟨b, Set.mem_range_self j⟩
        obtain ⟨idx_i, hshift_i⟩ := hmem_i
        obtain ⟨idx_j, hshift_j⟩ := hmem_j
        have hvi := congrArg Fin.val hshift_i
        have hvj := congrArg Fin.val hshift_j
        change s + idx_i.1 = (emb a i).1 at hvi
        change s + idx_j.1 = (emb b j).1 at hvj
        have hval_i := congrArg Fin.val hi
        have hval_j := congrArg Fin.val hj
        dsimp only at hval_i hval_j
        have hemb_eq : emb a i = emb b j := Fin.ext (by omega)
        exact Set.disjoint_left.mp (hdisj a b hab) ⟨i, rfl⟩ ⟨j, hemb_eq.symm⟩
      · ext idx
        have hmem : shiftEmb s hs idx ∈ ⋃ a : Fin r, Set.range (emb a) := by
          rw [hunion]; exact Set.mem_range_self idx
        obtain ⟨a, hi_rng⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨i, hai⟩ := hi_rng
        have hval := congrArg Fin.val hai
        change (emb a i).1 = s + idx.1 at hval
        rw [Finset.mem_biUnion]
        refine ⟨fun _ ↦ Finset.mem_univ idx,
          fun _ ↦ ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Fin.ext ?_⟩⟩⟩
        dsimp only [B_fn]
        omega
    let B : Part := ⟨B_fn, hB_mem_part⟩
    rw [Set.mem_iUnion]
    refine ⟨B, fun a b ↦ ?_⟩
    have hemb_eq : ∀ c : Fin r,
        finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c) = emb c := by
      intro c
      have hset : (mkFam B).sets c = Finset.univ.map (emb c).toEmbedding := by
        ext x
        simp only [mkFam, B, B_fn, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          have hmem_i : emb c i ∈ Set.range (shiftEmb s hs) := by
            rw [← hunion]; exact Set.mem_iUnion.mpr ⟨c, Set.mem_range_self i⟩
          obtain ⟨idx_i, hshift_i⟩ := hmem_i
          have hvi := congrArg Fin.val hshift_i
          change s + idx_i.1 = (emb c i).1 at hvi
          refine ⟨i, Fin.ext ?_⟩
          simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply]
          exact (Nat.add_sub_of_le (by omega : s ≤ (emb c i).1)).symm
        · rintro ⟨i, rfl⟩
          have hmem_i : emb c i ∈ Set.range (shiftEmb s hs) := by
            rw [← hunion]; exact Set.mem_iUnion.mpr ⟨c, Set.mem_range_self i⟩
          obtain ⟨idx_i, hshift_i⟩ := hmem_i
          have hvi := congrArg Fin.val hshift_i
          change s + idx_i.1 = (emb c i).1 at hvi
          refine ⟨⟨(emb c i).1 - s, by have := idx_i.2; omega⟩, ⟨i, rfl⟩, Fin.ext ?_⟩
          simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply]
          exact Nat.add_sub_of_le (by omega : s ≤ (emb c i).1)
      have hrng : Set.range (finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c)) =
          Set.range (emb c) := by
        rw [range_finsetOrderEmb, hset, Finset.coe_map, Finset.coe_univ, Set.image_univ]
        rfl
      have hnat : ∀ (m : ℕ) (hm : m < k),
          finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c) ⟨m, hm⟩ = emb c ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          let f := finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c)
          have hmemf : f ⟨m, hm⟩ ∈ Set.range (emb c) := hrng ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
          obtain ⟨l, hl⟩ := hmemf
          rcases lt_trichotomy l.1 m with hlm | hlm | hml
          · have heq := ih l.1 hlm l.isLt
            rw [← heq] at hl
            exact absurd (f.injective hl)
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · have hleq : l = ⟨m, hm⟩ := Fin.ext hlm
            subst hleq
            exact hl.symm
          · have hmemg : emb c ⟨m, hm⟩ ∈ Set.range f :=
              hrng.symm ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
            obtain ⟨q, hq⟩ := hmemg
            have hfq : f q < f ⟨m, hm⟩ := by
              rw [hq, ← hl]; exact (emb c).strictMono (Fin.mk_lt_mk.mpr hml)
            have hqm : q.1 < m := Fin.mk_lt_mk.mp (f.strictMono.lt_iff_lt.mp hfq)
            have heq := ih q.1 hqm q.isLt
            rw [heq] at hq
            exact absurd ((emb c).injective hq)
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      ext i
      exact congrArg Fin.val (hnat i.1 i.isLt)
    rw [hemb_eq a, hemb_eq b]
    exact hsim a b
  have hP := Equiv.Perm.uniformMeasure (Fin n)
  calc
    (Equiv.Perm.uniformMeasure (Fin n)).real (tightBlockEvent n r k s hs)
        ≤ (Equiv.Perm.uniformMeasure (Fin n)).real (⋃ B : Part, twinEvent (mkFam B)) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ B : Part, (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (mkFam B)) :=
          measureReal_iUnion_fintype_le _
    _ = ∑ _B : Part, 1 / ((k.factorial : ℝ) ^ (r - 1)) :=
          Finset.sum_congr rfl fun B _ ↦ prob_twinEvent_eq hr (mkFam B)
    _ = (#Part : ℝ) * (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) := by
          have hpart_cast : (#Part : ℝ) * ((k.factorial : ℝ) ^ r) = ((r * k).factorial : ℝ) := by
            exact_mod_cast hpart_card
          have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hpow_eq : (k.factorial : ℝ) ^ (2 * r - 1) =
              (k.factorial : ℝ) ^ r * (k.factorial : ℝ) ^ (r - 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow_eq, mul_one_div, div_eq_div_iff (pow_ne_zero _ hk_pos.ne')
            (mul_ne_zero (pow_ne_zero _ hk_pos.ne') (pow_ne_zero _ hk_pos.ne'))]
          calc
            (#Part : ℝ) * ((k.factorial : ℝ) ^ r * (k.factorial : ℝ) ^ (r - 1))
                = ((#Part : ℝ) * (k.factorial : ℝ) ^ r) * (k.factorial : ℝ) ^ (r - 1) := by ring
            _ = ((r * k).factorial : ℝ) * (k.factorial : ℝ) ^ (r - 1) := by rw [hpart_cast]

end BlockTightEvents

/-! ### 3. Main Theorem (`\ref{Theorem Tight Twins}`) -/

section MainTheorem

private lemma exp_one_le_272_div_100 : Real.exp 1 ≤ 272 / 100 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (n := 6) (by norm_num) (by omega)
  rw [abs_le] at hb
  have hsum : (∑ m ∈ Finset.range 6, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 163 / 60 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  linarith [hb.1]

private lemma stirling_tight_ratio_le {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) ≤
      ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrk_pos : 0 < r * k := Nat.mul_pos (by omega) hk
  have hnum : ((r * k).factorial : ℝ) ≤
      (2 * Real.exp 1) * Real.sqrt ((r : ℝ) * k) * (((r : ℝ) * k / Real.exp 1) ^ (r * k)) := by
    have hseq : Stirling.stirlingSeq (r * k) ≤ Stirling.stirlingSeq 1 := by
      have hm : r * k = (r * k - 1).succ := by omega
      rw [hm]
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le _)
    have hseq1 : Stirling.stirlingSeq 1 ≤ Real.exp 1 := by
      rw [Stirling.stirlingSeq_one]
      have hsq : 1 ≤ Real.sqrt 2 := by
        rw [Real.one_le_sqrt]; norm_num
      exact div_le_self (Real.exp_pos 1).le hsq
    have hle := hseq.trans hseq1
    rw [Stirling.stirlingSeq, Nat.cast_mul] at hle
    have hdenom_pos :
        0 < Real.sqrt (2 * ((r : ℝ) * k)) * (((r : ℝ) * k / Real.exp 1) ^ (r * k)) := by
      positivity
    have hmul := (div_le_iff₀ hdenom_pos).mp hle
    have hsqrt_le : Real.sqrt (2 * ((r : ℝ) * k)) ≤ Real.sqrt ((r : ℝ) * k) * 2 := by
      rw [Real.sqrt_mul two_pos.le, mul_comm (Real.sqrt 2)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg _)
    calc
      ((r * k).factorial : ℝ)
          ≤ Real.exp 1 * (Real.sqrt (2 * ((r : ℝ) * k)) *
              (((r : ℝ) * k / Real.exp 1) ^ (r * k))) := hmul
      _ ≤ Real.exp 1 * ((Real.sqrt ((r : ℝ) * k) * 2) *
              (((r : ℝ) * k / Real.exp 1) ^ (r * k))) := by gcongr
      _ = (2 * Real.exp 1) * Real.sqrt ((r : ℝ) * k) *
              (((r : ℝ) * k / Real.exp 1) ^ (r * k)) := by ring
  have hden : (Real.sqrt (2 * Real.pi * (k : ℝ)) * (((k : ℝ) / Real.exp 1) ^ k)) ^ (2 * r - 1) ≤
      ((k.factorial : ℝ) ^ (2 * r - 1)) :=
    pow_le_pow_left₀ (by positivity) (Stirling.le_factorial_stirling k) _
  have hden_pos :
      0 < (Real.sqrt (2 * Real.pi * (k : ℝ)) * (((k : ℝ) / Real.exp 1) ^ k)) ^ (2 * r - 1) := by
    positivity
  have hconst_le : (2 * Real.exp 1) * Real.sqrt (r : ℝ) ≤
      (2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi) := by
    have he_lt : Real.exp 1 < 3 := by linarith [exp_one_le_272_div_100]
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hr_le_pow : (r : ℝ) ≤ (3 : ℝ) ^ (r - 1) := by
      have hnat : ∀ m : ℕ, 3 ≤ m → m ≤ 3 ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
      exact_mod_cast hnat r hr
    have hsqrt_r : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
      rw [Real.sqrt_le_left hr_pos.le]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      nlinarith
    have hpow_pi : (4 : ℝ) * (3 : ℝ) ^ (r - 1) ≤ (2 * Real.pi) ^ (r - 1) := by
      have h6 : (6 : ℝ) ^ (r - 1) ≤ (2 * Real.pi) ^ (r - 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have hsplit : (6 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (r - 1) * (3 : ℝ) ^ (r - 1) := by
        rw [← mul_pow]; norm_num
      have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
        have h2nat : 4 ≤ 2 ^ (r - 1) := by
          have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact_mod_cast h2nat
      rw [hsplit] at h6
      exact (mul_le_mul_of_nonneg_right h2pow (by positivity)).trans h6
    have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (r - 1) := by positivity
    calc
      (2 * Real.exp 1) * Real.sqrt (r : ℝ) ≤ 6 * (r : ℝ) := by
        have := Real.sqrt_nonneg (r : ℝ)
        nlinarith
      _ ≤ 6 * (3 : ℝ) ^ (r - 1) := by linarith
      _ ≤ (4 * (3 : ℝ) ^ (r - 1)) * 2 := by linarith
      _ ≤ (2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul hpow_pi hsqrt_pi (by norm_num) (by positivity)
  have hden_eq :
      (Real.sqrt (2 * Real.pi * (k : ℝ)) * (((k : ℝ) / Real.exp 1) ^ k)) ^ (2 * r - 1) =
        ((2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi)) * Real.sqrt (k : ℝ) *
          ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (2 * r - 1)))) := by
    have h2r : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    rw [mul_pow, ← pow_mul, h2r, pow_succ, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
      Real.sqrt_mul (by positivity)]
    ring
  have hmain_eq :
      (((r : ℝ) * k / Real.exp 1) ^ (r * k)) /
        ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (2 * r - 1)))) =
      ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := by
    have hsplit_exp : k * (2 * r - 1) = r * k + k * (r - 1) := by
      have : 2 * r - 1 = r + (r - 1) := by omega
      rw [this]; ring
    rw [hsplit_exp, pow_add, ← pow_mul]
    have h1 : ((r : ℝ) * k / Real.exp 1) ^ (r * k) =
        ((r : ℝ) ^ r) ^ k * (((k : ℝ) / Real.exp 1) ^ (r * k)) := by
      rw [mul_div_assoc, mul_pow, ← pow_mul]
    rw [h1]
    have hke_pos : 0 < ((k : ℝ) / Real.exp 1) ^ (r * k) := by positivity
    have hden2_pos :
        0 < (k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (r - 1))) := by positivity
    have hinv :
        ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (r - 1)))) *
          (((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1)) = 1 := by
      rw [pow_mul, ← mul_pow, ← mul_pow, div_pow, pow_succ']
      have hsimp : (k : ℝ) * ((k : ℝ) ^ k / (Real.exp 1) ^ k) *
          ((Real.exp 1) ^ k / ((k : ℝ) * (k : ℝ) ^ k)) = 1 := by
        field_simp
      rw [hsimp, one_pow]
    have hcomm_den :
        (k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (r * k) *
          ((k : ℝ) / Real.exp 1) ^ (k * (r - 1))) =
        ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (r - 1)))) *
          ((k : ℝ) / Real.exp 1) ^ (r * k) := by ring
    calc
      ((r : ℝ) ^ r) ^ k * ((k : ℝ) / Real.exp 1) ^ (r * k) /
          ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (r * k) *
            ((k : ℝ) / Real.exp 1) ^ (k * (r - 1))))
        = ((r : ℝ) ^ r) ^ k * ((k : ℝ) / Real.exp 1) ^ (r * k) /
            (((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (r - 1)))) *
              ((k : ℝ) / Real.exp 1) ^ (r * k)) := by rw [hcomm_den]
      _ = ((r : ℝ) ^ r) ^ k / ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (r - 1)))) :=
            mul_div_mul_right _ _ hke_pos.ne'
      _ = (r : ℝ) ^ (r * k) * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := by
            rw [div_eq_iff hden2_pos.ne', ← pow_mul]
            have hmul_one : (r : ℝ) ^ (r * k) * 1 = (r : ℝ) ^ (r * k) := mul_one _
            conv_lhs => rw [← hmul_one, ← hinv]
            ring
  calc
    ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1))
        ≤ ((r * k).factorial : ℝ) /
            ((Real.sqrt (2 * Real.pi * (k : ℝ)) * (((k : ℝ) / Real.exp 1) ^ k)) ^ (2 * r - 1)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden
    _ ≤ ((2 * Real.exp 1) * Real.sqrt ((r : ℝ) * k) * (((r : ℝ) * k / Real.exp 1) ^ (r * k))) /
          (((2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi)) * Real.sqrt (k : ℝ) *
            ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (2 * r - 1))))) := by
          rw [← hden_eq]
          exact div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (((2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi)) * Real.sqrt (k : ℝ) *
          (((r : ℝ) * k / Real.exp 1) ^ (r * k))) /
        (((2 * Real.pi) ^ (r - 1) * Real.sqrt (2 * Real.pi)) * Real.sqrt (k : ℝ) *
          ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (2 * r - 1))))) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [Real.sqrt_mul hr_pos.le]
          have h1 : (2 * Real.exp 1) * (Real.sqrt (r : ℝ) * Real.sqrt (k : ℝ)) =
              ((2 * Real.exp 1) * Real.sqrt (r : ℝ)) * Real.sqrt (k : ℝ) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)) (by positivity)
    _ = (((r : ℝ) * k / Real.exp 1) ^ (r * k)) /
          ((k : ℝ) ^ (r - 1) * (((k : ℝ) / Real.exp 1) ^ (k * (2 * r - 1)))) :=
          mul_div_mul_left _ _ (by positivity)
    _ = ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := hmain_eq

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 1 ≤ Real.exp (2 * x) * (1 - x) := by linarith
  have hinv : (1 - x)⁻¹ ≤ Real.exp (2 * x) :=
    (inv_le_iff_one_le_mul₀ (by linarith)).mpr h4
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  exact hinv

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma sum_half_pow_Ico_le (c N : ℕ) :
    (∑ i ∈ Finset.Ico c N, (1 / 2 : ℝ) ^ i) ≤ 2 / (2 : ℝ) ^ c := by
  have hid : ∀ M : ℕ, c ≤ M →
      (∑ i ∈ Finset.Ico c M, (1 / 2 : ℝ) ^ i) =
        2 * ((1 / 2 : ℝ) ^ c - (1 / 2 : ℝ) ^ M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, ih]
      ring
  rcases le_or_gt c N with hle | hlt
  · rw [hid N hle, mul_sub, one_div_pow, mul_one_div]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty_of_le hlt.le, Finset.sum_empty]
    positivity

private lemma sum_mul_half_pow_Ico_le (c N : ℕ) :
    (∑ i ∈ Finset.Ico c N, (i : ℝ) * (1 / 2 : ℝ) ^ i) ≤ 2 * ((c : ℝ) + 1) / (2 : ℝ) ^ c := by
  have hid : ∀ M : ℕ, c ≤ M →
      (∑ i ∈ Finset.Ico c M, (i : ℝ) * (1 / 2 : ℝ) ^ i) =
        2 * (((c : ℝ) + 1) * (1 / 2 : ℝ) ^ c - ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, ih, Nat.cast_succ]
      ring
  rcases le_or_gt c N with hle | hlt
  · rw [hid N hle, mul_sub, one_div_pow, ← mul_assoc, mul_one_div]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty_of_le hlt.le, Finset.sum_empty]
    positivity

private lemma tight_lll_algebra_le {r k : ℕ} (hr : 3 ≤ r) (hk : 15 * r ≤ k) :
    ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) ≤
      (1 / 2 : ℝ) ^ k *
        Real.exp (-2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) +
          (-2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)))) := by
  have hk_pos : 0 < k := by omega
  have hc_bound1 : 4 * (r : ℝ) / (2 : ℝ) ^ (15 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hnat : 4 * r ≤ 2 ^ (15 * r) :=
      (by omega : 4 * r ≤ 15 * r).trans (Nat.lt_two_pow_self (n := 15 * r)).le
    exact_mod_cast hnat
  have hc_bound2 : 4 * (r : ℝ) * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hnat : 4 * r * (15 * r + 1) ≤ 2 ^ (15 * r) := by
      have hquad : 4 * r * (15 * r + 1) ≤ 64 * r ^ 2 := by nlinarith
      have hpow_split : 2 ^ (15 * r) = 2 ^ (13 * r) * 2 ^ (2 * r) := by
        rw [← pow_add]; congr 1; omega
      have h13 : 64 ≤ 2 ^ (13 * r) := by
        have : 2 ^ 6 ≤ 2 ^ (13 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hr2 : ∀ m : ℕ, 3 ≤ m → m ^ 2 ≤ 2 ^ (2 * m) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
          have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
          calc
            (m + 1) ^ 2 ≤ 4 * m ^ 2 := h1
            _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left 4 ih
            _ = 2 ^ (2 * (m + 1)) := by rw [h2, pow_add]; ring
      rw [hpow_split]
      exact hquad.trans (Nat.mul_le_mul h13 (hr2 r hr))
    exact_mod_cast hnat
  have hexp_tail :
      Real.exp (-((k : ℝ) + 1)) ≤
        Real.exp (-2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) +
          (-2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hterm1 : -(k : ℝ) ≤ -2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) := by
      have hmul : (k : ℝ) * (4 * (r : ℝ) / (2 : ℝ) ^ (15 * r)) ≤ (k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc_bound1 (Nat.cast_nonneg _)
      linarith [show 2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) =
        (k : ℝ) * (4 * (r : ℝ) / (2 : ℝ) ^ (15 * r)) by ring]
    have hterm2 : -1 ≤ -2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)) := by
      linarith [show 2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)) =
        4 * (r : ℝ) * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r) by ring]
    linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2k_le : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) h2_le_e k
  have hk_ge_15r : (15 : ℝ) * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h15_ge : 2 * (Real.exp 1) ^ 2 ≤ 15 := by
    have he := exp_one_le_272_div_100
    have he0 := he_pos.le
    nlinarith
  have hk_ge_base : (2 * (r : ℝ)) * (Real.exp 1) ^ 2 ≤ (k : ℝ) := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hk_pow_ge :
      ((2 * (r : ℝ)) ^ ((k + 1) * (r - 1))) * ((Real.exp 1) ^ (2 * (k + 1) * (r - 1))) ≤
        ((k : ℝ) ^ (k + 1)) ^ (r - 1) := by
    have hexp_eq : 2 * (k + 1) * (r - 1) = 2 * ((k + 1) * (r - 1)) := by ring
    rw [hexp_eq, pow_mul (Real.exp 1) 2, ← mul_pow, ← pow_mul (k : ℝ) (k + 1) (r - 1)]
    exact pow_le_pow_left₀ (by positivity) hk_ge_base ((k + 1) * (r - 1))
  have h2_pow_ge : (r : ℝ) ^ (r * k) ≤ (2 * (r : ℝ)) ^ ((k + 1) * (r - 1)) := by
    rw [mul_pow]
    have h2r1 : (r : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      have hnat : ∀ m : ℕ, 3 ≤ m → m ≤ 2 ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
      exact_mod_cast hnat r hr
    have h2_part : (r : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ ((k + 1) * (r - 1)) := by
      rw [mul_comm (k + 1) (r - 1), pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2r1 (k + 1)
    have h_exp_ge : r * k ≤ (k + 1) + (k + 1) * (r - 1) := by
      have hkr : (k + 1) + (k + 1) * (r - 1) = (k + 1) * r := by
        have : 1 + (r - 1) = r := by omega
        calc
          (k + 1) + (k + 1) * (r - 1) = (k + 1) * (1 + (r - 1)) := by ring
          _ = (k + 1) * r := by rw [this]
      rw [hkr]
      nlinarith
    have h1_le_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    calc
      (r : ℝ) ^ (r * k) ≤ (r : ℝ) ^ ((k + 1) + (k + 1) * (r - 1)) :=
        pow_le_pow_right₀ h1_le_r h_exp_ge
      _ = (r : ℝ) ^ (k + 1) * (r : ℝ) ^ ((k + 1) * (r - 1)) := pow_add _ _ _
      _ ≤ (2 : ℝ) ^ ((k + 1) * (r - 1)) * (r : ℝ) ^ ((k + 1) * (r - 1)) :=
        mul_le_mul_of_nonneg_right h2_part (by positivity)
  have he_exp_ge :
      (Real.exp 1) ^ (k * (r - 1) + 2 * k + 1) ≤ (Real.exp 1) ^ (2 * (k + 1) * (r - 1)) := by
    refine pow_le_pow_right₀ (by linarith) ?_
    have h2kr : 2 * (k + 1) * (r - 1) = k * (r - 1) + k * (r - 1) + 2 * (r - 1) := by ring
    have hr_sub : 2 ≤ r - 1 := by omega
    have hkr1 : 2 * k ≤ k * (r - 1) := by nlinarith
    have hr1 : 1 ≤ 2 * (r - 1) := by omega
    omega
  have hprod_le_one :
      ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) *
        ((2 : ℝ) ^ k * (Real.exp 1) ^ (k + 1)) ≤ 1 := by
    rw [← pow_mul, div_pow, ← pow_mul]
    have hrew :
        (r : ℝ) ^ (r * k) * ((Real.exp 1) ^ (k * (r - 1)) / ((k : ℝ) ^ (k + 1)) ^ (r - 1)) *
          ((2 : ℝ) ^ k * (Real.exp 1) ^ (k + 1)) =
        ((r : ℝ) ^ (r * k) * (2 : ℝ) ^ k * (Real.exp 1) ^ (k * (r - 1) + (k + 1))) /
          ((k : ℝ) ^ (k + 1)) ^ (r - 1) := by
      rw [pow_add]
      ring
    rw [hrew, div_le_one (by positivity)]
    calc
      (r : ℝ) ^ (r * k) * (2 : ℝ) ^ k * (Real.exp 1) ^ (k * (r - 1) + (k + 1))
        ≤ (r : ℝ) ^ (r * k) * (Real.exp 1) ^ k * (Real.exp 1) ^ (k * (r - 1) + (k + 1)) := by
          gcongr
      _ = (r : ℝ) ^ (r * k) * (Real.exp 1) ^ (k * (r - 1) + 2 * k + 1) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
      _ ≤ (2 * (r : ℝ)) ^ ((k + 1) * (r - 1)) *
            (Real.exp 1) ^ (2 * (k + 1) * (r - 1)) :=
          mul_le_mul h2_pow_ge he_exp_ge (by positivity) (by positivity)
      _ ≤ ((k : ℝ) ^ (k + 1)) ^ (r - 1) := hk_pow_ge
  have hrhs_eq :
      (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) + 1)) =
        1 * (((2 : ℝ) ^ k * (Real.exp 1) ^ (k + 1)))⁻¹ := by
    rw [one_div_pow, Real.exp_neg, one_mul, mul_inv]
    congr 1
    · rw [one_div]
    · congr 1
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
  calc
    ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1)
      ≤ (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) + 1)) := by
        rw [hrhs_eq, le_mul_inv_iff₀ (by positivity)]
        exact hprod_le_one
    _ ≤ (1 / 2 : ℝ) ^ k *
          Real.exp (-2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) +
            (-2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)))) :=
        mul_le_mul_of_nonneg_left hexp_tail (by positivity)

/-- The block of indices `[s, s + len)` inside `Fin n` without requiring an upper-bound proof. -/
private def blockSpanIn (n s len : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ s ≤ x.1 ∧ x.1 < s + len

private lemma blockSpan_eq_blockSpanIn {n s len : ℕ} (hs : s + len ≤ n) :
    blockSpan s len hs = blockSpanIn n s len := by
  ext x
  simp only [blockSpan, blockSpanIn, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 s⟩
  · rintro ⟨hsx, hxs⟩
    refine ⟨⟨x.1 - s, by omega⟩, Fin.ext ?_⟩
    exact Nat.add_sub_of_le hsx

/-- **Theorem `4.2` (`\ref{Theorem Tight Twins}`)**: for every `n : ℕ` and `r ≥ 3`,
$$tt^{(r)}(n) \le 15 r.$$ -/
theorem tt_le_fifteen_mul {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    tt r n ≤ 15 * r := by
  classical
  let c : ℕ := 15 * r
  let ι := Fin (n + 1) × Fin (n + 1)
  let J : Finset ι := Finset.univ.filter fun p ↦ c ≤ p.1.1 ∧ p.2.1 + r * p.1.1 ≤ n
  let E : ι → Set (Equiv.Perm (Fin n)) := fun p ↦
    if h : p.2.1 + r * p.1.1 ≤ n then tightBlockEvent n r p.1.1 p.2.1 h else ∅
  let D : Digraph ι :=
    { Adj := fun p q ↦ ¬ Disjoint (blockSpanIn n p.2.1 (r * p.1.1))
        (blockSpanIn n q.2.1 (r * q.1.1)) }
  let P := Equiv.Perm.uniformMeasure (Fin n)
  have hD : IsEventDependencyDigraph D E P := by
    refine ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun p ↦ ?_⟩
    by_cases hp : p.2.1 + r * p.1.1 ≤ n
    · have hEp : E p = tightBlockEvent n r p.1.1 p.2.1 hp := dite_eq_left_of_eq_true (eq_true hp)
      rw [hEp]
      let S : Set ι := {q : ι | q ≠ p ∧ ¬ D.Adj p q}
      let fam : Finset S → Set (Equiv.Perm (Fin n)) := fun F ↦ ⋂ q ∈ F, E q.1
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
        rintro _ ⟨q, hqS, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨{⟨q, hqS⟩}, ?_⟩
        ext π
        simp only [fam, Finset.mem_singleton, Set.iInter_iInter_eq_left]
      have hpi_single :
          IsPiSystem ({tightBlockEvent n r p.1.1 p.2.1 hp} : Set (Set (Equiv.Perm (Fin n)))) := by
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
        simp only [Kernel.const_apply]
        rw [← indepSet_iff_measure_inter_eq_mul MeasurableSpace.measurableSet_top
          MeasurableSpace.measurableSet_top P]
        let suppF : Finset (Fin n) := F.biUnion fun q ↦ blockSpanIn n q.1.2.1 (r * q.1.1.1)
        have hdisj : Disjoint (blockSpan p.2.1 (r * p.1.1) hp) suppF := by
          rw [blockSpan_eq_blockSpanIn hp, Finset.disjoint_biUnion_right]
          intro q _
          have hnadj : ¬ D.Adj p q.1 := q.2.2
          simpa [D] using hnadj
        refine indep_of_orderDetermined_disjoint_support hdisj
          (tightBlockEvent_orderDetermined hp) fun π₁ π₂ hagree ↦ ?_
        simp only [fam, Set.mem_iInter]
        refine forall₂_congr fun q hqF ↦ ?_
        by_cases hq : q.1.2.1 + r * q.1.1.1 ≤ n
        · have hEq : E q.1 = tightBlockEvent n r q.1.1.1 q.1.2.1 hq :=
            dite_eq_left_of_eq_true (eq_true hq)
          rw [hEq]
          refine tightBlockEvent_support hq π₁ π₂ fun x hx ↦ hagree x ?_
          rw [blockSpan_eq_blockSpanIn hq] at hx
          exact Finset.mem_biUnion.mpr ⟨q, hqF, hx⟩
        · have hEq : E q.1 = ∅ := dite_eq_right_of_eq_false (eq_false hq)
          rw [hEq]; rfl
    · have hEp : E p = ∅ := dite_eq_right_of_eq_false (eq_false hp)
      rw [hEp]
      refine indep_of_indep_of_le_left (indep_bot_left _) ?_
      rw [MeasurableSpace.generateFrom_le_iff]
      rintro _ hEq
      rw [Set.mem_singleton_iff] at hEq
      subst hEq
      exact @MeasurableSet.empty _ ⊥
  let x : ι → ℝ := fun p ↦ (1 / 2 : ℝ) ^ p.1.1
  have hx : ∀ p ∈ J, 0 ≤ x p ∧ x p < 1 := by
    intro p hpJ
    have hcp : c ≤ p.1.1 := (Finset.mem_filter.mp hpJ).2.1
    have hp_pos : 0 < p.1.1 := by omega
    refine ⟨by positivity, ?_⟩
    exact pow_lt_one₀ (by norm_num) (by norm_num) hp_pos.ne'
  have hlll : ∀ p ∈ J, P.real (E p) ≤ x p * ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) := by
    intro p hpJ
    obtain ⟨_, hcp, hp_bound⟩ := Finset.mem_filter.mp hpJ
    let k : ℕ := p.1.1
    have hk : 1 ≤ k := by omega
    have hEp : E p = tightBlockEvent n r k p.2.1 hp_bound :=
      dite_eq_left_of_eq_true (eq_true hp_bound)
    have hprob_le : P.real (E p) ≤
        ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := by
      rw [hEp]
      exact (prob_tightBlockEvent_le (by omega) hp_bound).trans (stirling_tight_ratio_le hr hk)
    let M_set : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ c ≤ m.1
    have hprod_ge :
        ∏ m ∈ M_set, (1 - (1 / 2 : ℝ) ^ m.1) ^ (r * (k + m.1)) ≤
          ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) := by
      have hunion_eq :
          M_set.biUnion (fun m ↦ (D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m)) =
            D.outNeighborFinsetIn J p := by
        ext q
        simp only [Finset.mem_biUnion, M_set, Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.mem_outNeighborFinsetIn, J]
        refine ⟨?_, fun hq ↦ ⟨q.1, hq.1.1, hq, rfl⟩⟩
        rintro ⟨_, _, hq, _⟩; exact hq
      have hdisj_m :
          (M_set : Set (Fin (n + 1))).PairwiseDisjoint
            (fun m ↦ (D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m)) := by
        intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
      calc
        ∏ m ∈ M_set, (1 - (1 / 2 : ℝ) ^ m.1) ^ (r * (k + m.1))
          ≤ ∏ m ∈ M_set,
              ∏ _q ∈ (D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m),
                (1 - (1 / 2 : ℝ) ^ m.1) := by
            apply finset_prod_le_prod
            · intro m _
              exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
                (r * (k + m.1))
            · intro m hmM
              have hcm : c ≤ m.1 := (Finset.mem_filter.mp hmM).2
              have hm_pos : 0 < m.1 := by omega
              have hbase_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ m.1 := by
                linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m.1)]
              have hbase_le_one : 1 - (1 / 2 : ℝ) ^ m.1 ≤ 1 := by
                linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m.1]
              rw [Finset.prod_const]
              refine pow_le_pow_of_le_one hbase_nonneg hbase_le_one ?_
              let T : Finset (Fin (n + 1)) :=
                Finset.univ.filter fun t : Fin (n + 1) ↦
                  p.2.1 + 1 - r * m.1 ≤ t.1 ∧ t.1 < p.2.1 + r * k
              have hmap_sub :
                  ((D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m)).image Prod.snd ⊆ T := by
                intro t ht
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
                rw [Finset.mem_filter, Digraph.mem_outNeighborFinsetIn] at hq
                rcases hq with ⟨⟨_, _, hadj⟩, hq1⟩
                dsimp only [D] at hadj
                rw [Finset.not_disjoint_iff] at hadj
                obtain ⟨y, hy1, hy2⟩ := hadj
                rw [blockSpanIn, Finset.mem_filter] at hy1 hy2
                rw [hq1] at hy2
                change _ ∧ p.2.1 ≤ y.1 ∧ y.1 < p.2.1 + r * p.1.1 at hy1
                change _ ∧ q.2.1 ≤ y.1 ∧ y.1 < q.2.1 + r * m.1 at hy2
                rw [Finset.mem_filter]
                dsimp only [k]
                refine ⟨Finset.mem_univ _, by omega, by omega⟩
              have hinj_snd :
                  Set.InjOn Prod.snd
                    (((D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m) : Finset ι) :
                      Set ι) := by
                intro q₁ hq₁ q₂ hq₂ hsnd
                rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
                exact Prod.ext (hq₁.2.trans hq₂.2.symm) hsnd
              have hcard_le : #((D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m)) ≤ #T := by
                rw [← Finset.card_image_of_injOn hinj_snd]
                exact Finset.card_le_card hmap_sub
              have hT_le : #T ≤ r * (k + m.1) := by
                let g : Fin (n + 1) → ℕ := fun t ↦ t.1
                have hg_inj : Set.InjOn g (T : Set (Fin (n + 1))) := fun a _ b _ hab ↦ Fin.ext hab
                have hg_sub : T.image g ⊆ Finset.Ico (p.2.1 + 1 - r * m.1) (p.2.1 + r * k) := by
                  intro v hv
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
                  rw [Finset.mem_filter] at ht
                  rw [Finset.mem_Ico]
                  exact ht.2
                calc
                  #T = #(T.image g) := (Finset.card_image_of_injOn hg_inj).symm
                  _ ≤ #(Finset.Ico (p.2.1 + 1 - r * m.1) (p.2.1 + r * k)) :=
                      Finset.card_le_card hg_sub
                  _ = (p.2.1 + r * k) - (p.2.1 + 1 - r * m.1) := Nat.card_Ico _ _
                  _ ≤ r * (k + m.1) := by
                      have hrm : 1 ≤ r * m.1 := Nat.mul_pos (by omega) hm_pos
                      rw [Nat.mul_add]
                      omega
              exact hcard_le.trans hT_le
        _ = ∏ m ∈ M_set,
              ∏ q ∈ (D.outNeighborFinsetIn J p).filter (fun q ↦ q.1 = m), (1 - x q) := by
            refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun q hq ↦ ?_
            dsimp only [x]
            rw [(Finset.mem_filter.mp hq).2]
        _ = ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) := by
            rw [← Finset.prod_biUnion hdisj_m, hunion_eq]
    have hexp_prod :
        Real.exp (-2 * (r : ℝ) * (k : ℝ) * (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) +
          (-2 * (r : ℝ) * (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1))) ≤
        ∏ m ∈ M_set, (1 - (1 / 2 : ℝ) ^ m.1) ^ (r * (k + m.1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
      apply finset_prod_le_prod M_set _ _ (fun m _ ↦ (Real.exp_pos _).le)
      intro m hmM
      have hcm : c ≤ m.1 := (Finset.mem_filter.mp hmM).2
      have hm_pos : 0 < m.1 := by omega
      have hxm0 : 0 ≤ (1 / 2 : ℝ) ^ m.1 := by positivity
      have hxm1 : (1 / 2 : ℝ) ^ m.1 ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) hm_pos.ne'
      have hstep := pow_le_pow_left₀ (Real.exp_pos _).le
        (exp_neg_two_mul_le_one_sub hxm0 hxm1) (r * (k + m.1))
      rw [← Real.exp_nat_mul] at hstep
      refine (le_of_eq ?_).trans hstep
      congr 1
      push_cast
      ring
    have hsum1 : (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) ≤ 2 / (2 : ℝ) ^ c := by
      let g : Fin (n + 1) → ℕ := fun m ↦ m.1
      have hsub_img : M_set.image g ⊆ Finset.Ico c (n + 1) := by
        intro v hv
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_Ico]
        exact ⟨hm.2, m.2⟩
      have heq_sum : (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) =
          ∑ v ∈ M_set.image g, (1 / 2 : ℝ) ^ v :=
        (Finset.sum_image (f := fun v : ℕ ↦ (1 / 2 : ℝ) ^ v) (g := g)
          fun a _ b _ hab ↦ Fin.ext hab).symm
      rw [heq_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
        (sum_half_pow_Ico_le c (n + 1))
    have hsum2 : (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1) ≤
        2 * ((c : ℝ) + 1) / (2 : ℝ) ^ c := by
      let g : Fin (n + 1) → ℕ := fun m ↦ m.1
      have hsub_img : M_set.image g ⊆ Finset.Ico c (n + 1) := by
        intro v hv
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_Ico]
        exact ⟨hm.2, m.2⟩
      have heq_sum : (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1) =
          ∑ v ∈ M_set.image g, (v : ℝ) * (1 / 2 : ℝ) ^ v :=
        (Finset.sum_image (f := fun v : ℕ ↦ (v : ℝ) * (1 / 2 : ℝ) ^ v) (g := g)
          fun a _ b _ hab ↦ Fin.ext hab).symm
      rw [heq_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
        (sum_mul_half_pow_Ico_le c (n + 1))
    have hexp_sum_le :
        Real.exp (-2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) +
          (-2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)))) ≤
        Real.exp (-2 * (r : ℝ) * (k : ℝ) * (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) +
          (-2 * (r : ℝ) * (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1))) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * (r : ℝ) * (k : ℝ) * (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) ≤
          2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
      have h2 : 2 * (r : ℝ) * (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1) ≤
          2 * (r : ℝ) * (2 * ((c : ℝ) + 1) / (2 : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
      change -2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ c) +
          (-2 * (r : ℝ) * (2 * ((c : ℝ) + 1) / (2 : ℝ) ^ c)) ≤ _
      linarith
    calc
      P.real (E p) ≤
          ((r : ℝ) ^ r) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ (k + 1)) ^ (r - 1) := hprob_le
      _ ≤ x p *
            Real.exp (-2 * (r : ℝ) * (k : ℝ) * (2 / (2 : ℝ) ^ (15 * r)) +
              (-2 * (r : ℝ) * (2 * ((15 * r : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (15 * r)))) :=
          tight_lll_algebra_le hr hcp
      _ ≤ x p *
            Real.exp (-2 * (r : ℝ) * (k : ℝ) * (∑ m ∈ M_set, (1 / 2 : ℝ) ^ m.1) +
              (-2 * (r : ℝ) * (∑ m ∈ M_set, (m.1 : ℝ) * (1 / 2 : ℝ) ^ m.1))) :=
          mul_le_mul_of_nonneg_left hexp_sum_le (by positivity)
      _ ≤ x p * ∏ m ∈ M_set, (1 - (1 / 2 : ℝ) ^ m.1) ^ (r * (k + m.1)) :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)
      _ ≤ x p * ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  obtain ⟨π, hπ⟩ := exists_forall_notMem_of_asymmetric_lovasz_local_lemma hD hx hlll
  have hlt : tt r n < 15 * r + 1 := by
    rw [tt_lt_iff]
    refine ⟨π, ?_⟩
    rw [ttPerm_lt_iff (by omega) (by omega)]
    rintro m hm ⟨s, hs, emb, hdisj, hsim, hunion⟩
    have hm_le_rm : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
    have hm_le_n : m < n + 1 := by omega
    have hs_le_n : s < n + 1 := by omega
    let p : ι := (⟨m, hm_le_n⟩, ⟨s, hs_le_n⟩)
    have hpJ : p ∈ J :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p, c]; omega, hs⟩
    have hEp : E p = tightBlockEvent n r m s hs := dite_eq_left_of_eq_true (eq_true hs)
    exact hπ p hpJ (hEp ▸ ⟨emb, hdisj, hsim, hunion⟩)
  omega

end MainTheorem

end Papers.arxiv_2105_02591
