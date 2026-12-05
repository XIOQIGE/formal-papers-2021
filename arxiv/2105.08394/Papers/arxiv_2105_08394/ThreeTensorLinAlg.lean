module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "The slice rank of a direct
   sum", arXiv:2105.08394 (v2), https://arxiv.org/abs/2105.08394. Original paper copyright (c)
   2021 W. T. Gowers, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Flat.Domain

/-!
# Linear Algebra Lemmas for Partitioned 3-Tensors

Linear-algebraic normal-form and tensor-subspace membership results from Section 3 of W. T. Gowers,
*The slice rank of a direct sum* (`arXiv:2105.08394v2`).

## Main declarations

* `Papers.arxiv_2105_08394.exists_simultaneous_linearIndependent_prod`,
  `Papers.arxiv_2105_08394.exists_simultaneous_linearIndependent_add`
* `Papers.arxiv_2105_08394.exists_sum_tmul_eq_of_span_eq`,
  `Papers.arxiv_2105_08394.exists_sum_slice_eq_of_span_eq`
* `Papers.arxiv_2105_08394.IsThreeTensorDecomp`,
  `Papers.arxiv_2105_08394.exists_normalForm_threeTensorDecomp`
* `Papers.arxiv_2105_08394.mem_of_sum_tmul_tmul_mem_range`,
  `Papers.arxiv_2105_08394.coord3_mem_submodule_third`,
  `Papers.arxiv_2105_08394.coord3_mem_submodule_second`,
  `Papers.arxiv_2105_08394.coord3_mem_submodule_first`

## Source correspondence

* `main.tex`, Section 3, lines `336–398`: ``,
  ``, ``, ``, and ``.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2105_08394
open scoped TensorProduct

/-! ### Simultaneous linear independence normal form -/

section SimultaneousIndependence
private lemma ite_pos' {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse hn => exact (hn h).elim
private lemma ite_neg' {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with | isTrue hp => exact (h hp).elim | isFalse _ => rfl
private lemma dite_pos' {α : Sort*} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬ p → α) :
    dite p a b = a h := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse hn => exact (hn h).elim
private lemma dite_neg' {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (a : p → α)
    (b : ¬ p → α) : dite p a b = b h := by
  cases ‹Decidable p› with | isTrue hp => exact (h hp).elim | isFalse _ => rfl

private lemma sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : {x : α // p x} → M) :
    (∑ x : α, if hx : p x then f ⟨x, hx⟩ else 0) = ∑ x : {x : α // p x}, f x := by
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p)) fun x _ hx ↦
    dite_neg' (fun hp ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩)) _ _).symm.trans ?_
  exact Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩)
    (fun _ hx ↦ dite_pos' (Finset.mem_filter.mp hx).2 _ _)

private lemma span_range_update_sub {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (u : Fin n → M) (s : Fin n) (μ : Fin n → K) (hμs : μ s = 0) :
    Submodule.span K (Set.range fun i ↦ if i = s then u s - ∑ t, μ t • u t else u i) =
      Submodule.span K (Set.range u) := by
  let u' : Fin n → M := fun i ↦ if i = s then u s - ∑ t, μ t • u t else u i
  have hsum : ∑ t, μ t • u t = ∑ t, μ t • u' t := Finset.sum_congr rfl fun t _ ↦ by
    by_cases hts : t = s
    · rw [hts, hμs, zero_smul, zero_smul]
    · dsimp only [u']; rw [ite_neg' hts]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · by_cases his : i = s
    · dsimp only; rw [ite_pos' his]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨s, rfl⟩)
        (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    · dsimp only; rw [ite_neg' his]; exact Submodule.subset_span ⟨i, rfl⟩
  · by_cases his : i = s
    · rw [show u i = u' s + ∑ t, μ t • u' t by
        rw [his, ← hsum]; dsimp only [u']; rw [ite_pos' rfl, sub_add_cancel]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨s, rfl⟩)
        (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    · rw [(ite_neg' his (u s - ∑ t, μ t • u t) (u i)).symm]; exact Submodule.subset_span ⟨i, rfl⟩

private lemma pass1_elim_after_max_indep (K : Type*) {V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (v : Fin n → V) (w : Fin n → W) :
    ∃ (m : ℕ) (hm : m ≤ n) (v' : Fin n → V) (w' : Fin n → W),
      Submodule.span K (Set.range fun i ↦ (v' i, w' i)) =
        Submodule.span K (Set.range fun i ↦ (v i, w i)) ∧
      LinearIndependent K (fun j : Fin m ↦ v' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) ∧
      ∀ i : Fin n, m ≤ i.1 → v' i = 0 := by
  classical
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' (K := K) v
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  let S : Finset (Fin n) := Finset.univ.map ⟨a, ha_inj⟩
  let m : ℕ := Fintype.card κ
  have hmk : m + Sᶜ.card = n := by rw [show m = S.card by simp [S, m]]; simp
  have hm : m ≤ n := Nat.le.intro hmk
  let eκ : Fin m ≃ κ := (Fintype.equivFin κ).symm
  let aS : κ ≃ {i : Fin n // i ∈ S} := Equiv.ofBijective
    (fun y ↦ ⟨a y, Finset.mem_map_of_mem ⟨a, ha_inj⟩ (Finset.mem_univ y)⟩)
    ⟨fun _ _ h ↦ ha_inj (Subtype.mk.inj h), fun ⟨_, hi⟩ ↦ by
      rcases Finset.mem_map.mp hi with ⟨y, -, rfl⟩; exact ⟨y, rfl⟩⟩
  let eSc : Fin Sᶜ.card ≃ {i : Fin n // i ∉ S} :=
    Sᶜ.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let σ : Fin n ≃ Fin n := (finCongr hmk.symm).trans
    (finSumFinEquiv.symm.trans (((eκ.trans aS).sumCongr eSc).trans (Equiv.sumCompl (· ∈ S))))
  have hσ_lt : ∀ j : Fin m, σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ = a (eκ j) := fun j ↦ by
    have hc : finCongr hmk.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
      finSumFinEquiv (Sum.inl j) := by ext; simp
    simp [σ, hc, aS]; rfl
  have hli_m : LinearIndependent K (fun j : Fin m ↦ v (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) := by
    simp_rw [hσ_lt]; exact hli_a.comp eκ eκ.injective
  have hmem_m : ∀ i : Fin n, ∃ c : Fin m → K,
      ∑ j : Fin m, c j • v (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) = v (σ i) := fun i ↦ by
    refine (Submodule.mem_span_range_iff_exists_fun K).mp ?_; simp_rw [hσ_lt]
    change v (σ i) ∈ Submodule.span K (Set.range ((v ∘ a) ∘ eκ))
    rw [eκ.surjective.range_comp, hspan_a]; exact Submodule.subset_span ⟨σ i, rfl⟩
  choose c hc using hmem_m
  let v' : Fin n → V := fun i ↦ if i.1 < m then v (σ i) else 0
  let w' : Fin n → W := fun i ↦ if i.1 < m then w (σ i)
    else w (σ i) - ∑ j : Fin m, c i j • w (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  refine ⟨m, hm, v', w', ?_, by convert hli_m using 1; ext j; simp [v', j.2],
    fun i hi ↦ by simp [v', Nat.not_lt.mpr hi]⟩
  rw [← σ.surjective.range_comp (fun i ↦ (v i, w i)), Function.comp_def]
  have hvw_lt : ∀ j : Fin m, (v' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩,
      w' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) = (v (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩),
        w (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) := fun j ↦ by simp [v', w', j.2]
  have hrel : ∀ i : Fin n, ¬ i.1 < m → (v' i, w' i) = (v (σ i), w (σ i)) -
      ∑ j : Fin m, c i j • (v (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩),
        w (σ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) :=
    fun i hi ↦ by ext <;> simp [v', w', hi, Prod.fst_sum, Prod.snd_sum, hc i]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩ <;> dsimp only
  · by_cases hi : i.1 < m
    · simp only [v', w', hi, ↓reduceIte]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hrel i hi]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨j.1, _⟩, rfl⟩))
  · by_cases hi : i.1 < m
    · rw [show (v (σ i), w (σ i)) = (v' i, w' i) by simp [v', w', hi]]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [show (v (σ i), w (σ i)) = (v' i, w' i) + ∑ j : Fin m, c i j •
          (v' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩, w' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) by
        simp_rw [hvw_lt, hrel i hi, sub_add_cancel]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨j.1, _⟩, rfl⟩))

private lemma pass2_backward_aux (K : Type*) {V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (v' : Fin n → V) (w' : Fin n → W) :
    ∀ d ≤ n, ∃ (v'' : Fin n → V) (w'' : Fin n → W),
      (∀ i : Fin n, i.1 < n - d → v'' i = v' i ∧ w'' i = w' i) ∧
      Submodule.span K (Set.range fun i ↦ (v'' i, w'' i)) =
        Submodule.span K (Set.range fun i ↦ (v' i, w' i)) ∧
      LinearIndependent K (fun i : {i : Fin n // n - d ≤ i.1 ∧ w'' i ≠ 0} ↦ w'' i.1) ∧
      ∀ i : Fin n, n - d ≤ i.1 → ∃ μ : Fin n → K, (∀ t : Fin n, t.1 ≤ i.1 → μ t = 0) ∧
        v'' i = v' i - ∑ t : Fin n, μ t • v'' t := by
  classical
  intro d hd; induction d with
  | zero =>
    have : IsEmpty {i : Fin n // n - 0 ≤ i.1 ∧ w' i ≠ 0} := ⟨fun ⟨_, hi, _⟩ ↦ by omega⟩
    exact ⟨v', w', fun _ _ ↦ ⟨rfl, rfl⟩, rfl, linearIndependent_empty_type, fun _ hi ↦ by omega⟩
  | succ d ih =>
    obtain ⟨v₁, w₁, h_untouched, h_span, h_li, h_tri⟩ := ih (Nat.le_of_succ_le hd)
    let s : Fin n := ⟨n - (d + 1), by omega⟩
    have hs_val : s.1 = n - (d + 1) := rfl
    have hs_v₁ : v₁ s = v' s ∧ w₁ s = w' s := h_untouched s (by omega)
    let Tail : Set W := Set.range (fun i : {i : Fin n // n - d ≤ i.1 ∧ w₁ i ≠ 0} ↦ w₁ i.1)
    by_cases hmem : w' s ∈ Submodule.span K Tail
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
      let μ₀ : Fin n → K := fun t ↦ if ht : n - d ≤ t.1 ∧ w₁ t ≠ 0 then c ⟨t, ht⟩ else 0
      have hμ₀_le : ∀ t : Fin n, t.1 ≤ s.1 → μ₀ t = 0 := fun _ _ ↦ dite_neg' (by omega) _ _
      have hμ₀_sum : ∑ t : Fin n, μ₀ t • w₁ t = w' s := by
        refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
          ((sum_dite_eq_sum_subtype _ (fun x ↦ c x • w₁ x.1)).trans hc)
        dsimp only [μ₀]; by_cases ht : n - d ≤ t.1 ∧ w₁ t ≠ 0
        · rw [dite_pos' ht, dite_pos' ht]
        · rw [dite_neg' ht, dite_neg' ht, zero_smul]
      let v₂ : Fin n → V := fun i ↦ if i = s then v' s - ∑ t : Fin n, μ₀ t • v₁ t else v₁ i
      let w₂ : Fin n → W := fun i ↦ if i = s then 0 else w₁ i
      have hv₂_ne : ∀ t : Fin n, s.1 < t.1 → v₂ t = v₁ t := fun t ht ↦
        ite_neg' (fun h ↦ by rw [h] at ht; omega) _ _
      have hsum_v₂ : ∀ μ : Fin n → K, (∀ t : Fin n, t.1 ≤ s.1 → μ t = 0) →
          ∑ t, μ t • v₁ t = ∑ t, μ t • v₂ t := fun μ hμ ↦ Finset.sum_congr rfl fun t _ ↦ by
        by_cases ht : t.1 ≤ s.1
        · rw [hμ t ht, zero_smul, zero_smul]
        · rw [hv₂_ne t (Nat.lt_of_not_ge ht)]
      refine ⟨v₂, w₂, ?_, ?_, ?_, ?_⟩
      · intro i hi; have hne : i ≠ s := fun h ↦ by rw [h] at hi; omega
        dsimp only [v₂, w₂]; rw [ite_neg' hne, ite_neg' hne]; exact h_untouched i (by omega)
      · rw [← h_span, ← span_range_update_sub (fun i ↦ (v₁ i, w₁ i)) s μ₀ (hμ₀_le s le_rfl)]
        congr 2; refine funext fun i ↦ ?_; by_cases hi : i = s
        · rw [hi, ite_pos' rfl]
          ext <;> simp [v₂, w₂, hs_v₁.1, hs_v₁.2, Prod.fst_sum, Prod.snd_sum, hμ₀_sum]
        · rw [ite_neg' hi]; exact Prod.ext (ite_neg' hi _ _) (ite_neg' hi _ _)
      · let emb : {i : Fin n // n - (d + 1) ≤ i.1 ∧ w₂ i ≠ 0} →
            {i : Fin n // n - d ≤ i.1 ∧ w₁ i ≠ 0} := fun x ↦
          have hne : x.1 ≠ s := fun h ↦ x.2.2 (by dsimp only [w₂]; rw [ite_pos' h])
          ⟨x.1, by have : x.1.1 ≠ s.1 := fun h ↦ hne (Fin.ext h); have := x.2.1; omega,
            fun h0 ↦ x.2.2 (by dsimp only [w₂]; rw [ite_neg' hne, h0])⟩
        have hfun : (fun x : {i : Fin n // n - (d + 1) ≤ i.1 ∧ w₂ i ≠ 0} ↦ w₂ x.1) =
            (fun y : {i : Fin n // n - d ≤ i.1 ∧ w₁ i ≠ 0} ↦ w₁ y.1) ∘ emb := funext fun x ↦ by
          have hne : x.1 ≠ s := fun h ↦ x.2.2 (by dsimp only [w₂]; rw [ite_pos' h])
          dsimp only [Function.comp_apply, emb, w₂]; exact ite_neg' hne _ _
        rw [hfun]; exact h_li.comp emb fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      · intro i hi; by_cases his : i = s
        · rw [his]; exact ⟨μ₀, hμ₀_le, (ite_pos' rfl _ _).trans (by rw [hsum_v₂ μ₀ hμ₀_le])⟩
        · have : i.1 ≠ s.1 := fun h ↦ his (Fin.ext h)
          obtain ⟨μ, hμ_le, hμ_eq⟩ := h_tri i (by omega)
          exact ⟨μ, hμ_le, by rw [hv₂_ne i (by omega), hμ_eq,
            hsum_v₂ μ fun t ht ↦ hμ_le t (by omega)]⟩
    · refine ⟨v₁, w₁, fun i hi ↦ h_untouched i (by omega), h_span, ?_, fun i hi ↦ ?_⟩
      · let vOpt : Option {i : Fin n // n - d ≤ i.1 ∧ w₁ i ≠ 0} → W
          | none => w₁ s | some y => w₁ y.1
        have hli_opt : LinearIndependent K vOpt := linearIndependent_option.mpr
          ⟨h_li, by dsimp only [vOpt, Function.comp_def]; rw [hs_v₁.2]; exact hmem⟩
        let toOpt : {i : Fin n // n - (d + 1) ≤ i.1 ∧ w₁ i ≠ 0} →
            Option {i : Fin n // n - d ≤ i.1 ∧ w₁ i ≠ 0} := fun x ↦
          if his : x.1 = s then none else some ⟨x.1,
            by have : x.1.1 ≠ s.1 := fun h ↦ his (Fin.ext h); have := x.2.1; omega, x.2.2⟩
        have hcomp : (fun x : {i : Fin n // n - (d + 1) ≤ i.1 ∧ w₁ i ≠ 0} ↦ w₁ x.1) =
            vOpt ∘ toOpt := funext fun x ↦ by
          dsimp only [Function.comp_apply, toOpt]; by_cases his : x.1 = s
          · rw [dite_pos' his]; exact congrArg w₁ his
          · rw [dite_neg' his]
        rw [hcomp]; refine hli_opt.comp toOpt fun x₁ x₂ h ↦ Subtype.ext ?_
        dsimp only [toOpt] at h; by_cases h1 : x₁.1 = s <;> by_cases h2 : x₂.1 = s
        · exact h1.trans h2.symm
        · rw [dite_pos' h1, dite_neg' h2] at h; cases h
        · rw [dite_neg' h1, dite_pos' h2] at h; cases h
        · rw [dite_neg' h1, dite_neg' h2] at h; exact Subtype.mk.inj (Option.some.inj h)
      · by_cases his : i = s
        · rw [his]; exact ⟨0, fun _ _ ↦ rfl, by simp [hs_v₁.1]⟩
        · have : i.1 ≠ s.1 := fun h ↦ his (Fin.ext h); exact h_tri i (by omega)

/-- Given `n` pairs `(v i, w i)` in `V × W` over `K`, there exist `n` pairs `(v'' i, w'' i)` with
the same span whose non-zero `v'' i` and non-zero `w'' i` are each linearly independent. -/
theorem exists_simultaneous_linearIndependent_prod (K : Type*) {V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (v : Fin n → V) (w : Fin n → W) :
    ∃ (v'' : Fin n → V) (w'' : Fin n → W),
      Submodule.span K (Set.range fun i ↦ (v'' i, w'' i)) =
        Submodule.span K (Set.range fun i ↦ (v i, w i)) ∧
      LinearIndependent K (fun i : {i : Fin n // v'' i ≠ 0} ↦ v'' i.1) ∧
      LinearIndependent K (fun i : {i : Fin n // w'' i ≠ 0} ↦ w'' i.1) := by
  classical
  obtain ⟨m, hm, v', w', hspan1, hli_v', hzero_v'⟩ := pass1_elim_after_max_indep K v w
  obtain ⟨v'', w'', -, hspan2, hli_w'', htri⟩ := pass2_backward_aux K v' w' n le_rfl
  have hv''_zero : ∀ d : ℕ, ∀ i : Fin n, n - i.1 ≤ d → m ≤ i.1 → v'' i = 0 := by
    intro d; induction d with
    | zero => intro _ _ _; omega
    | succ d ih =>
      intro i _ hm_i; obtain ⟨μ, hμ_le, hμ_eq⟩ := htri i (by omega)
      rw [hμ_eq, hzero_v' i hm_i, zero_sub, neg_eq_zero]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t.1 ≤ i.1
      · simp [hμ_le t ht]
      · have : i.1 < t.1 := Nat.lt_of_not_ge ht; rw [ih t (by omega) (by omega), smul_zero]
  have hv''_ge : ∀ i : Fin n, m ≤ i.1 → v'' i = 0 := fun i hi ↦ hv''_zero n i (by omega) hi
  have hli_v''_m : LinearIndependent K (fun j : Fin m ↦ v'' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) := by
    let f' : Fin m → V := fun j ↦ v' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    let f'' : Fin m → V := fun j ↦ v'' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    have hle : Submodule.span K (Set.range f') ≤ Submodule.span K (Set.range f'') := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      obtain ⟨μ, -, hμ_eq⟩ := htri ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ (by omega)
      rw [show f' j = f'' j + ∑ t : Fin n, μ t • v'' t by
        dsimp only [f', f''] at hμ_eq ⊢; rw [hμ_eq, sub_add_cancel]]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun t _ ↦ ?_)
      by_cases ht : t.1 < m
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t.1, ht⟩, rfl⟩)
      · rw [hv''_ge t (Nat.le_of_not_lt ht), smul_zero]; exact Submodule.zero_mem _
    have _ : Module.Finite K (Submodule.span K (Set.range f'')) :=
      Module.Finite.span_of_finite K (Set.finite_range f'')
    exact linearIndependent_iff_card_le_finrank_span.mpr <|
      (finrank_span_eq_card hli_v').symm.trans_le (Submodule.finrank_mono hle)
  let embV : {i : Fin n // v'' i ≠ 0} → Fin m := fun x ↦
    ⟨x.1.1, by by_contra hge; exact x.2 (hv''_ge x.1 (Nat.le_of_not_lt hge))⟩
  let embW : {i : Fin n // w'' i ≠ 0} → {i : Fin n // n - n ≤ i.1 ∧ w'' i ≠ 0} :=
    fun x ↦ ⟨x.1, by omega, x.2⟩
  exact ⟨v'', w'', hspan2.trans hspan1,
    hli_v''_m.comp embV fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)),
    hli_w''.comp embW fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

/-- Submodule normal-form version: given `V, W : Submodule K E` and `v, w : Fin n → E` in `V` and
`W`, there exist `v'', w''` in `V` and `W` with the same sum-span and linearly independent
non-zero `v'' i` and non-zero `w'' i`. -/
theorem exists_simultaneous_linearIndependent_add {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {n : ℕ} (V W : Submodule K E) {v w : Fin n → E}
    (hv : ∀ i, v i ∈ V) (hw : ∀ i, w i ∈ W) :
    ∃ (v'' w'' : Fin n → E), (∀ i, v'' i ∈ V) ∧ (∀ i, w'' i ∈ W) ∧
      Submodule.span K (Set.range fun i ↦ v'' i + w'' i) =
        Submodule.span K (Set.range fun i ↦ v i + w i) ∧
      LinearIndependent K (fun i : {i : Fin n // v'' i ≠ 0} ↦ v'' i.1) ∧
      LinearIndependent K (fun i : {i : Fin n // w'' i ≠ 0} ↦ w'' i.1) := by
  classical
  obtain ⟨v₀, w₀, hspan, hli_v₀, hli_w₀⟩ := exists_simultaneous_linearIndependent_prod K
    (fun i ↦ (⟨v i, hv i⟩ : V)) (fun i ↦ (⟨w i, hw i⟩ : W))
  let addMap : V × W →ₗ[K] E := V.subtype.coprod W.subtype
  refine ⟨fun i ↦ (v₀ i : E), fun i ↦ (w₀ i : E), fun i ↦ (v₀ i).2, fun i ↦ (w₀ i).2, ?_, ?_, ?_⟩
  · have hmap := congrArg (Submodule.map addMap) hspan
    simp only [Submodule.map_span, ← Set.range_comp] at hmap
    simpa [Function.comp_def, addMap] using hmap
  · let eV : {i : Fin n // (v₀ i : E) ≠ 0} ≃ {i : Fin n // v₀ i ≠ 0} :=
      Equiv.subtypeEquivRight fun _ ↦ not_iff_not.mpr Submodule.coe_eq_zero
    exact ((LinearMap.linearIndependent_iff_of_injOn V.subtype
      V.subtype_injective.injOn).mpr hli_v₀).comp eV eV.injective
  · let eW : {i : Fin n // (w₀ i : E) ≠ 0} ≃ {i : Fin n // w₀ i ≠ 0} :=
      Equiv.subtypeEquivRight fun _ ↦ not_iff_not.mpr Submodule.coe_eq_zero
    exact ((LinearMap.linearIndependent_iff_of_injOn W.subtype
      W.subtype_injective.injOn).mpr hli_w₀).comp eW eW.injective
end SimultaneousIndependence

/-! ### Rewriting slice sums across equal-span generators -/

section RewriteTerm
/-- If two finite families `a` and `a'` generate the same submodule of `A`, then any sum
`∑ i, a i ⊗ₜ b i` in `A ⊗[R] B` equals `∑ j, a' j ⊗ₜ b' j` for some `b' : ι' → B`. -/
theorem exists_sum_tmul_eq_of_span_eq {R A B ι ι' : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [Fintype ι] [Fintype ι']
    {a : ι → A} {a' : ι' → A} (hspan : Submodule.span R (Set.range a) =
      Submodule.span R (Set.range a')) (b : ι → B) :
    ∃ b' : ι' → B, ∑ i : ι, a i ⊗ₜ[R] b i = ∑ j : ι', a' j ⊗ₜ[R] b' j := by
  have hmem : ∀ i : ι, ∃ θ : ι' → R, ∑ j : ι', θ j • a' j = a i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun R).mp (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose θ hθ using hmem; refine ⟨fun j ↦ ∑ i : ι, θ i j • b i, ?_⟩
  simp_rw [← hθ, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  rw [Finset.sum_comm]; simp_rw [← TensorProduct.tmul_sum]

/-- Coordinate 3-tensor form: if `a` and `a'` generate the same submodule of `X → R`, then any
slice sum `(x, y, z) ↦ ∑ i, a i x * b i y z` equals `(x, y, z) ↦ ∑ j, a' j x * b' j y z`. -/
theorem exists_sum_slice_eq_of_span_eq {R X Y Z ι ι' : Type*} [CommSemiring R] [Fintype ι]
    [Fintype ι'] {a : ι → X → R} {a' : ι' → X → R}
    (hspan : Submodule.span R (Set.range a) = Submodule.span R (Set.range a'))
    (b : ι → Y → Z → R) :
    ∃ b' : ι' → Y → Z → R, ∀ x y z, ∑ i : ι, a i x * b i y z = ∑ j : ι', a' j x * b' j y z := by
  have hmem : ∀ i : ι, ∃ θ : ι' → R, ∑ j : ι', θ j • a' j = a i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun R).mp (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose θ hθ using hmem; refine ⟨fun j y z ↦ ∑ i : ι, θ i j * b i y z, fun x y z ↦ ?_⟩
  have hθx : ∀ i : ι, a i x = ∑ j : ι', θ i j * a' j x := fun i ↦ by
    simpa [Finset.sum_apply] using congrFun (hθ i).symm x
  simp_rw [hθx, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (θ i j) (a' j x), mul_assoc]
end RewriteTerm

/-! ### Partitioned 3-tensor projections, decompositions, and normal form -/

section PartitionedThreeTensor
variable {R : Type*} {X Y Z : Fin 2 → Type*}

/-- Canonical equivalence between a `Fin 2`-indexed sigma type and a binary disjoint union. -/
def finTwoSigmaEquivSum (X : Fin 2 → Type*) : (Σ α : Fin 2, X α) ≃ X 0 ⊕ X 1 where
  toFun | ⟨⟨0, _⟩, x⟩ => Sum.inl x | ⟨⟨1, _⟩, x⟩ => Sum.inr x
  invFun | Sum.inl x => ⟨0, x⟩ | Sum.inr x => ⟨1, x⟩
  left_inv p := by rcases p with ⟨⟨_ | ⟨_ | _, _⟩, _⟩, _⟩ <;> first | rfl | omega
  right_inv s := by cases s <;> rfl
@[simp] theorem finTwoSigmaEquivSum_zero (x : X 0) :
    finTwoSigmaEquivSum X ⟨0, x⟩ = Sum.inl x := by rfl
@[simp] theorem finTwoSigmaEquivSum_one (x : X 1) :
    finTwoSigmaEquivSum X ⟨1, x⟩ = Sum.inr x := by rfl
@[simp] theorem finTwoSigmaEquivSum_symm_inl (x : X 0) :
    (finTwoSigmaEquivSum X).symm (Sum.inl x) = ⟨0, x⟩ := by rfl
@[simp] theorem finTwoSigmaEquivSum_symm_inr (x : X 1) :
    (finTwoSigmaEquivSum X).symm (Sum.inr x) = ⟨1, x⟩ := by rfl

/-- Restriction of a 1-variable function on `Σ α : Fin 2, X α` to block `X α`. -/
def blockRestrict1 (α : Fin 2) (a : (Σ α', X α') → R) : X α → R := fun x ↦ a ⟨α, x⟩
theorem blockRestrict1_def (α : Fin 2) (a : (Σ α', X α') → R) :
    blockRestrict1 α a = fun x ↦ a ⟨α, x⟩ := by rfl
@[simp] theorem blockRestrict1_apply (α : Fin 2) (a : (Σ α', X α') → R) (x : X α) :
    blockRestrict1 α a x = a ⟨α, x⟩ := by rfl
/-- Restriction of a 2-variable function to block `Y β × Z γ`. -/
def blockRestrict2 (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R) : Y β → Z γ → R :=
  fun y z ↦ b ⟨β, y⟩ ⟨γ, z⟩
theorem blockRestrict2_def (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R) :
    blockRestrict2 β γ b = fun y z ↦ b ⟨β, y⟩ ⟨γ, z⟩ := by rfl
@[simp] theorem blockRestrict2_apply (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R)
    (y : Y β) (z : Z γ) : blockRestrict2 β γ b y z = b ⟨β, y⟩ ⟨γ, z⟩ := by rfl
/-- Restriction of a 3-tensor on `(Σ α, X α) × (Σ β, Y β) × (Σ γ, Z γ)` to `X α × Y β × Z γ`. -/
def blockRestrict3 (α β γ : Fin 2) (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) :
    X α → Y β → Z γ → R := fun x y z ↦ T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩
theorem blockRestrict3_def (α β γ : Fin 2) (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) :
    blockRestrict3 α β γ T = fun x y z ↦ T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ := by rfl
@[simp] theorem blockRestrict3_apply (α β γ : Fin 2)
    (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) (x : X α) (y : Y β) (z : Z γ) :
    blockRestrict3 α β γ T x y z = T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ := by rfl

section ZeroProj
variable [Zero R]
/-- Zero-extended projection of a 1-variable function on `Σ α : Fin 2, X α` onto block `X α`. -/
def blockProj1 (α : Fin 2) (a : (Σ α', X α') → R) : (Σ α', X α') → R :=
  fun p ↦ if p.1 = α then a p else 0
theorem blockProj1_def (α : Fin 2) (a : (Σ α', X α') → R) :
    blockProj1 α a = fun p ↦ if p.1 = α then a p else 0 := by rfl
@[simp] theorem blockProj1_apply_same (α : Fin 2) (a : (Σ α', X α') → R) (x : X α) :
    blockProj1 α a ⟨α, x⟩ = a ⟨α, x⟩ := by simp [blockProj1]
@[simp] theorem blockProj1_apply_of_ne {α α' : Fin 2} (h : α' ≠ α) (a : (Σ α'', X α'') → R)
    (x : X α') : blockProj1 α a ⟨α', x⟩ = 0 := by simp [blockProj1, h]
@[simp] theorem blockProj1_eq_zero_iff (α : Fin 2) (a : (Σ α', X α') → R) :
    blockProj1 α a = 0 ↔ blockRestrict1 α a = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ by simpa using congrFun h ⟨α, x⟩, fun h ↦ ?_⟩
  ext ⟨α', x⟩; by_cases hα : α' = α; · { subst hα; simpa using congrFun h x }; · simp [hα]
theorem blockProj1_ne_zero_iff (α : Fin 2) (a : (Σ α', X α') → R) :
    blockProj1 α a ≠ 0 ↔ blockRestrict1 α a ≠ 0 := not_congr (blockProj1_eq_zero_iff α a)
/-- Zero-extended projection of a 2-variable function onto block `Y β × Z γ`. -/
def blockProj2 (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R) :
    (Σ β', Y β') → (Σ γ', Z γ') → R := fun q r ↦ if q.1 = β ∧ r.1 = γ then b q r else 0
theorem blockProj2_def (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R) :
    blockProj2 β γ b = fun q r ↦ if q.1 = β ∧ r.1 = γ then b q r else 0 := by rfl
@[simp] theorem blockProj2_apply_same (β γ : Fin 2) (b : (Σ β', Y β') → (Σ γ', Z γ') → R)
    (y : Y β) (z : Z γ) : blockProj2 β γ b ⟨β, y⟩ ⟨γ, z⟩ = b ⟨β, y⟩ ⟨γ, z⟩ := by simp [blockProj2]
theorem blockProj2_apply_of_ne {β β' γ γ' : Fin 2} (h : ¬ (β' = β ∧ γ' = γ))
    (b : (Σ β'', Y β'') → (Σ γ'', Z γ'') → R) (y : Y β') (z : Z γ') :
    blockProj2 β γ b ⟨β', y⟩ ⟨γ', z⟩ = 0 := by simp [blockProj2, h]
/-- Zero-extended projection of a 3-tensor onto block `X α × Y β × Z γ`. -/
def blockProj3 (α β γ : Fin 2) (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) :
    (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R :=
  fun p q r ↦ if p.1 = α ∧ q.1 = β ∧ r.1 = γ then T p q r else 0
theorem blockProj3_def (α β γ : Fin 2) (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) :
    blockProj3 α β γ T = fun p q r ↦ if p.1 = α ∧ q.1 = β ∧ r.1 = γ then T p q r else 0 := by rfl
@[simp] theorem blockProj3_apply_same (α β γ : Fin 2)
    (T : (Σ α', X α') → (Σ β', Y β') → (Σ γ', Z γ') → R) (x : X α) (y : Y β) (z : Z γ) :
    blockProj3 α β γ T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ = T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ := by simp [blockProj3]
theorem blockProj3_apply_of_ne {α α' β β' γ γ' : Fin 2} (h : ¬ (α' = α ∧ β' = β ∧ γ' = γ))
    (T : (Σ α'', X α'') → (Σ β'', Y β'') → (Σ γ'', Z γ'') → R) (x : X α') (y : Y β') (z : Z γ') :
    blockProj3 α β γ T ⟨α', x⟩ ⟨β', y⟩ ⟨γ', z⟩ = 0 := by simp [blockProj3, h]
end ZeroProj

theorem blockProj1_zero_add_one [AddZeroClass R] (a : (Σ α, X α) → R) :
    blockProj1 0 a + blockProj1 1 a = a := by ext ⟨α, x⟩; fin_cases α <;> simp [Pi.add_apply]
/-- Linear equivalence decomposing `(Σ α : Fin 2, X α) → R` into `(X 0 → R) × (X 1 → R)`. -/
def sigmaFinTwoFunEquiv (R : Type*) [Semiring R] (X : Fin 2 → Type*) :
    ((Σ α : Fin 2, X α) → R) ≃ₗ[R] (X 0 → R) × (X 1 → R) where
  toFun a := (blockRestrict1 0 a, blockRestrict1 1 a)
  invFun uv | ⟨⟨0, _⟩, x⟩ => uv.1 x | ⟨⟨1, _⟩, x⟩ => uv.2 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := by ext ⟨⟨_ | ⟨_ | _, _⟩, _⟩, _⟩ <;> first | rfl | omega
  right_inv _ := by ext _ <;> rfl
@[simp] theorem sigmaFinTwoFunEquiv_apply [Semiring R] (a : (Σ α : Fin 2, X α) → R) :
    sigmaFinTwoFunEquiv R X a = (blockRestrict1 0 a, blockRestrict1 1 a) := by rfl
@[simp] theorem blockRestrict1_zero_sigmaFinTwoFunEquiv_symm [Semiring R] (u : X 0 → R)
    (v : X 1 → R) : blockRestrict1 0 ((sigmaFinTwoFunEquiv R X).symm (u, v)) = u := by rfl
@[simp] theorem blockRestrict1_one_sigmaFinTwoFunEquiv_symm [Semiring R] (u : X 0 → R)
    (v : X 1 → R) : blockRestrict1 1 ((sigmaFinTwoFunEquiv R X).symm (u, v)) = v := by rfl

/-- Equivalence between linear independence of non-zero `blockProj1` and `blockRestrict1`. -/
theorem linearIndependent_blockProj1_iff {ι : Type*} [Semiring R] (α : Fin 2)
    (a : ι → (Σ α', X α') → R) :
    LinearIndependent R (fun i : {i : ι // blockProj1 α (a i) ≠ 0} ↦ blockProj1 α (a i.1)) ↔
      LinearIndependent R
        (fun i : {i : ι // blockRestrict1 α (a i) ≠ 0} ↦ blockRestrict1 α (a i.1)) := by
  let extMap : (X α → R) →ₗ[R] ((Σ α', X α') → R) :=
    { toFun := fun f p ↦ if h : p.1 = α then f (h ▸ p.2) else 0
      map_add' := fun _ _ ↦ by ext p; by_cases h : p.1 = α <;> simp [h]
      map_smul' := fun _ _ ↦ by ext p; by_cases h : p.1 = α <;> simp [h] }
  have hext_inj : Function.Injective extMap := fun _ _ hfg ↦
    funext fun x ↦ by simpa [extMap] using congrFun hfg ⟨α, x⟩
  have hext_comp : ∀ b : (Σ α', X α') → R, extMap (blockRestrict1 α b) = blockProj1 α b :=
    fun b ↦ by ext ⟨α', x⟩; by_cases h : α' = α; · { subst h; simp [extMap] }; · simp [extMap, h]
  let eIdx : {i : ι // blockProj1 α (a i) ≠ 0} ≃ {i : ι // blockRestrict1 α (a i) ≠ 0} :=
    Equiv.subtypeEquivRight fun i ↦ blockProj1_ne_zero_iff α (a i)
  have hrel : (fun i : {i : ι // blockProj1 α (a i) ≠ 0} ↦ blockProj1 α (a i.1)) =
      extMap ∘ (fun j : {i : ι // blockRestrict1 α (a i) ≠ 0} ↦ blockRestrict1 α (a j.1)) ∘
        eIdx := funext fun i ↦ (hext_comp (a i.1)).symm
  rw [hrel, LinearMap.linearIndependent_iff_of_injOn extMap hext_inj.injOn]
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.comp eIdx.symm eIdx.symm.injective,
    fun h ↦ h.comp eIdx eIdx.injective⟩

/-- Predicate asserting that `(a, b, c, d, e, f)` is an `(r, s, t)` slice decomposition of `T`. -/
def IsThreeTensorDecomp {R X Y Z : Type*} [CommSemiring R] (T : X → Y → Z → R) (r s t : ℕ)
    (a : Fin r → X → R) (b : Fin r → Y → Z → R) (c : Fin s → Y → R) (d : Fin s → X → Z → R)
    (e : Fin t → Z → R) (f : Fin t → X → Y → R) : Prop :=
  ∀ x y z, T x y z = (∑ i : Fin r, a i x * b i y z) + (∑ j : Fin s, c j y * d j x z) +
    (∑ k : Fin t, e k z * f k x y)
theorem isThreeTensorDecomp_def {R X Y Z : Type*} [CommSemiring R] (T : X → Y → Z → R) (r s t : ℕ)
    (a : Fin r → X → R) (b : Fin r → Y → Z → R) (c : Fin s → Y → R) (d : Fin s → X → Z → R)
    (e : Fin t → Z → R) (f : Fin t → X → Y → R) : IsThreeTensorDecomp T r s t a b c d e f =
      ∀ x y z, T x y z = (∑ i, a i x * b i y z) + (∑ j, c j y * d j x z) +
        (∑ k, e k z * f k x y) := by rfl
@[simp] theorem isThreeTensorDecomp_iff {R X Y Z : Type*} [CommSemiring R]
    {T : X → Y → Z → R} {r s t : ℕ} {a : Fin r → X → R} {b : Fin r → Y → Z → R}
    {c : Fin s → Y → R} {d : Fin s → X → Z → R} {e : Fin t → Z → R} {f : Fin t → X → Y → R} :
    IsThreeTensorDecomp T r s t a b c d e f ↔ ∀ x y z, T x y z = (∑ i, a i x * b i y z) +
      (∑ j, c j y * d j x z) + (∑ k, e k z * f k x y) := by rfl

private lemma sum_fin_eq_sum_subtype_ne_zero {U : Type*} [CommSemiring R] {n : ℕ}
    (u : Fin n → U → R) (v : Fin n → R) (u₀ : U) [DecidablePred fun idx : Fin n ↦ u idx ≠ 0] :
    ∑ idx : Fin n, u idx u₀ * v idx = ∑ idx : {idx : Fin n // u idx ≠ 0}, u idx.1 u₀ * v idx.1 := by
  rw [← sum_dite_eq_sum_subtype (fun idx : Fin n ↦ u idx ≠ 0) (fun idx ↦ u idx.1 u₀ * v idx.1)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; by_cases h : u idx ≠ 0
  · rw [dite_pos' h]
  · rw [dite_neg' h, not_not.mp h, Pi.zero_apply, zero_mul]

section DecompBlock
variable [CommSemiring R] {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → R} {r s t : ℕ}
  {a : Fin r → (Σ α, X α) → R} {b : Fin r → (Σ β, Y β) → (Σ γ, Z γ) → R}
  {c : Fin s → (Σ β, Y β) → R} {d : Fin s → (Σ α, X α) → (Σ γ, Z γ) → R}
  {e : Fin t → (Σ γ, Z γ) → R} {f : Fin t → (Σ α, X α) → (Σ β, Y β) → R}
/-- Block-restricted expansion of an `(r, s, t)` slice decomposition on `X α × Y β × Z γ`. -/
theorem IsThreeTensorDecomp.blockRestrict3_eq (hT : IsThreeTensorDecomp T r s t a b c d e f)
    (α β γ : Fin 2) (x : X α) (y : Y β) (z : Z γ) : blockRestrict3 α β γ T x y z =
      (∑ i, blockRestrict1 α (a i) x * blockRestrict2 β γ (b i) y z) +
      (∑ j, blockRestrict1 β (c j) y * blockRestrict2 α γ (d j) x z) +
      (∑ k, blockRestrict1 γ (e k) z * blockRestrict2 α β (f k) x y) := hT ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩
/-- Subtype-indexed block-restricted expansion over the non-zero block slice index sets. -/
theorem IsThreeTensorDecomp.blockRestrict3_eq_subtype
    (hT : IsThreeTensorDecomp T r s t a b c d e f) (α β γ : Fin 2)
    [DecidablePred fun i : Fin r ↦ blockRestrict1 α (a i) ≠ 0]
    [DecidablePred fun j : Fin s ↦ blockRestrict1 β (c j) ≠ 0]
    [DecidablePred fun k : Fin t ↦ blockRestrict1 γ (e k) ≠ 0] (x : X α) (y : Y β) (z : Z γ) :
    blockRestrict3 α β γ T x y z =
      (∑ i : {i : Fin r // blockRestrict1 α (a i) ≠ 0},
        blockRestrict1 α (a i.1) x * blockRestrict2 β γ (b i.1) y z) +
      (∑ j : {j : Fin s // blockRestrict1 β (c j) ≠ 0},
        blockRestrict1 β (c j.1) y * blockRestrict2 α γ (d j.1) x z) +
      (∑ k : {k : Fin t // blockRestrict1 γ (e k) ≠ 0},
        blockRestrict1 γ (e k.1) z * blockRestrict2 α β (f k.1) x y) := by
  rw [hT.blockRestrict3_eq, sum_fin_eq_sum_subtype_ne_zero (fun i ↦ blockRestrict1 α (a i)),
    sum_fin_eq_sum_subtype_ne_zero (fun j ↦ blockRestrict1 β (c j)),
    sum_fin_eq_sum_subtype_ne_zero (fun k ↦ blockRestrict1 γ (e k))]
end DecompBlock

private lemma exists_normalForm_one_slot {K Y' Z' : Type*} [Field K] {r : ℕ}
    (a : Fin r → (Σ α, X α) → K) (b : Fin r → Y' → Z' → K) :
    ∃ (a' : Fin r → (Σ α, X α) → K) (b' : Fin r → Y' → Z' → K),
      (∀ x y z, ∑ i : Fin r, a i x * b i y z = ∑ i : Fin r, a' i x * b' i y z) ∧
      (∀ α : Fin 2, LinearIndependent K
        (fun i : {i : Fin r // blockRestrict1 α (a' i) ≠ 0} ↦ blockRestrict1 α (a' i.1))) := by
  obtain ⟨u'', v'', hspan_uv, hli_0, hli_1⟩ := exists_simultaneous_linearIndependent_prod K
    (fun i ↦ blockRestrict1 0 (a i)) (fun i ↦ blockRestrict1 1 (a i))
  let a' : Fin r → (Σ α, X α) → K := fun i ↦ (sigmaFinTwoFunEquiv K X).symm (u'' i, v'' i)
  have hspan_a : Submodule.span K (Set.range a) = Submodule.span K (Set.range a') := by
    have hmap := congrArg (Submodule.map (sigmaFinTwoFunEquiv K X).symm.toLinearMap) hspan_uv.symm
    simp only [Submodule.map_span, ← Set.range_comp] at hmap
    have hcomp_a : ((sigmaFinTwoFunEquiv K X).symm.toLinearMap ∘
        fun i ↦ (blockRestrict1 0 (a i), blockRestrict1 1 (a i))) = a :=
      funext fun i ↦ (sigmaFinTwoFunEquiv K X).symm_apply_apply (a i)
    rw [hcomp_a] at hmap; exact hmap
  obtain ⟨b', hb'⟩ := exists_sum_slice_eq_of_span_eq hspan_a b
  refine ⟨a', b', hb', fun α ↦ ?_⟩; fin_cases α
  · exact hli_0
  · exact hli_1

/-- Normal-form existence for 2-partitioned 3-tensors: any `(r, s, t)` slice decomposition can be
replaced by one whose non-zero block slices in every coordinate are linearly independent. -/
theorem exists_normalForm_threeTensorDecomp {K : Type*} [Field K]
    {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ} {a b c d e f}
    (hT : IsThreeTensorDecomp T r s t a b c d e f) :
    ∃ a' b' c' d' e' f', IsThreeTensorDecomp T r s t a' b' c' d' e' f' ∧
      (∀ α, LinearIndependent K
        (fun i : {i // blockRestrict1 α (a' i) ≠ 0} ↦ blockRestrict1 α (a' i.1))) ∧
      (∀ β, LinearIndependent K
        (fun j : {j // blockRestrict1 β (c' j) ≠ 0} ↦ blockRestrict1 β (c' j.1))) ∧
      (∀ γ, LinearIndependent K
        (fun k : {k // blockRestrict1 γ (e' k) ≠ 0} ↦ blockRestrict1 γ (e' k.1))) ∧
      (∀ α, LinearIndependent K
        (fun i : {i // blockProj1 α (a' i) ≠ 0} ↦ blockProj1 α (a' i.1))) ∧
      (∀ β, LinearIndependent K
        (fun j : {j // blockProj1 β (c' j) ≠ 0} ↦ blockProj1 β (c' j.1))) ∧
      (∀ γ, LinearIndependent K
        (fun k : {k // blockProj1 γ (e' k) ≠ 0} ↦ blockProj1 γ (e' k.1))) := by
  obtain ⟨a', b', hab, hli_a⟩ := exists_normalForm_one_slot a b
  obtain ⟨c', d', hcd, hli_c⟩ := exists_normalForm_one_slot c d
  obtain ⟨e', f', hef, hli_e⟩ := exists_normalForm_one_slot e f
  exact ⟨a', b', c', d', e', f', fun x y z ↦ by rw [hT x y z, hab x y z, hcd y x z, hef z x y],
    hli_a, hli_c, hli_e, fun α ↦ (linearIndependent_blockProj1_iff α a').mpr (hli_a α),
    fun β ↦ (linearIndependent_blockProj1_iff β c').mpr (hli_c β),
    fun γ ↦ (linearIndependent_blockProj1_iff γ e').mpr (hli_e γ)⟩
end PartitionedThreeTensor

/-! ### Tensor subspace membership lemma -/

section TensorSubspaceMembership
/-- If `u : ι₁ → U` and `v : ι₂ → V` are finite linearly independent families over `K` and
`∑ i, ∑ j, (u i ⊗ₜ v j) ⊗ₜ w i j` belongs to `(U ⊗[K] V) ⊗[K] W'`, then every `w i j ∈ W'`. -/
theorem mem_of_sum_tmul_tmul_mem_range {K U V W ι₁ ι₂ : Type*} [Field K] [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype ι₁]
    [Fintype ι₂] (W' : Submodule K W) {u : ι₁ → U} {v : ι₂ → V} (hu : LinearIndependent K u)
    (hv : LinearIndependent K v) {w : ι₁ → ι₂ → W} (hmem : ∑ i : ι₁, ∑ j : ι₂,
      (u i ⊗ₜ[K] v j) ⊗ₜ[K] w i j ∈
        LinearMap.range (TensorProduct.map (LinearMap.id : U ⊗[K] V →ₗ[K] U ⊗[K] V) W'.subtype)) :
    ∀ i j, w i j ∈ W' := by
  intro i₀ j₀; by_contra hw₀; obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hw₀
  let ψ : (U ⊗[K] V) ⊗[K] W →ₗ[K] U ⊗[K] V :=
    (TensorProduct.rid K (U ⊗[K] V)).toLinearMap.comp (TensorProduct.map LinearMap.id φ)
  have hφ_sub : φ.comp W'.subtype = 0 := by ext ⟨z, hz⟩; exact hφ_ker hz
  have hψ_zero : ψ (∑ i : ι₁, ∑ j : ι₂, (u i ⊗ₜ[K] v j) ⊗ₜ[K] w i j) = 0 := by
    rcases hmem with ⟨t, ht⟩; rw [← ht]
    have hcomp : ψ.comp
        (TensorProduct.map (LinearMap.id : U ⊗[K] V →ₗ[K] U ⊗[K] V) W'.subtype) = 0 := by
      dsimp [ψ]; rw [LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp, hφ_sub]
      ext x z; simp
    exact LinearMap.congr_fun hcomp t
  have hψ_eval : ψ (∑ i : ι₁, ∑ j : ι₂, (u i ⊗ₜ[K] v j) ⊗ₜ[K] w i j) =
      ∑ p : ι₁ × ι₂, φ (w p.1 p.2) • (u p.1 ⊗ₜ[K] v p.2) := by
    rw [Fintype.sum_prod_type, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ψ]
  exact hφ_ne <| Fintype.linearIndependent_iff.mp (hu.tmul_of_isDomain hv)
    (fun p : ι₁ × ι₂ ↦ φ (w p.1 p.2)) (hψ_eval.symm.trans hψ_zero) (i₀, j₀)

private lemma mem_submodule_of_linearIndependent₂ {K A B W ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Fintype ι₁] [Fintype ι₂] (W' : Submodule K W)
    {u : ι₁ → A → K} {v : ι₂ → B → K} (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    {w : ι₁ → ι₂ → W} (hmem : ∀ a b, ∑ i : ι₁, ∑ j : ι₂, (u i a * v j b) • w i j ∈ W') :
    ∀ i j, w i j ∈ W' := by
  intro i₀ j₀; by_contra hw₀; obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hw₀
  have hφ0 : ∀ a b, ∑ i : ι₁, ∑ j : ι₂, (u i a * v j b) * φ (w i j) = 0 := fun a b ↦ by
    simpa only [map_sum, map_smul, smul_eq_mul] using LinearMap.mem_ker.mp (hφ_ker (hmem a b))
  have hv0 : ∀ a, ∑ i : ι₁, u i a * φ (w i j₀) = 0 := fun a ↦ by
    have hb : ∑ j : ι₂, (∑ i : ι₁, u i a * φ (w i j)) • v j = 0 := funext fun b ↦ by
      simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        mul_right_comm (u i a) (φ (w i j)) (v j b)).trans (hφ0 a b)
    exact Fintype.linearIndependent_iff.mp hv (fun j ↦ ∑ i : ι₁, u i a * φ (w i j)) hb j₀
  have hu0 : ∑ i : ι₁, φ (w i j₀) • u i = 0 := funext fun a ↦ by
    simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm (φ (w i j₀)) (u i a)).trans (hv0 a)
  exact hφ_ne (Fintype.linearIndependent_iff.mp hu (fun i ↦ φ (w i j₀)) hu0 i₀)

section Coord3
variable {K A B C ι₁ ι₂ ι₃ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Coordinate 3-tensor subspace membership in the third coordinate. -/
theorem coord3_mem_submodule_third (W' : Submodule K (C → K)) {u : ι₁ → A → K} {v : ι₂ → B → K}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) {w : ι₁ → ι₂ → C → K}
    (hmem : ∀ a b, (fun c ↦ ∑ i : ι₁, ∑ j : ι₂, u i a * v j b * w i j c) ∈ W') :
    ∀ i j, w i j ∈ W' := mem_submodule_of_linearIndependent₂ W' hu hv fun a b ↦ by
  convert hmem a b using 1; ext c; simp [Finset.sum_apply]
/-- Coordinate 3-tensor subspace membership in the second coordinate. -/
theorem coord3_mem_submodule_second (V' : Submodule K (B → K)) {u : ι₁ → A → K} {e : ι₃ → C → K}
    (hu : LinearIndependent K u) (he : LinearIndependent K e) {q : ι₁ → ι₃ → B → K}
    (hmem : ∀ a c, (fun b ↦ ∑ i : ι₁, ∑ k : ι₃, u i a * q i k b * e k c) ∈ V') :
    ∀ i k, q i k ∈ V' := coord3_mem_submodule_third V' hu he fun a c ↦ by
  convert hmem a c using 2 with b
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_right_comm _ _ _
/-- Coordinate 3-tensor subspace membership in the first coordinate. -/
theorem coord3_mem_submodule_first (U' : Submodule K (A → K)) {v : ι₂ → B → K} {e : ι₃ → C → K}
    (hv : LinearIndependent K v) (he : LinearIndependent K e) {h : ι₂ → ι₃ → A → K}
    (hmem : ∀ b c, (fun a ↦ ∑ j : ι₂, ∑ k : ι₃, h j k a * v j b * e k c) ∈ U') :
    ∀ j k, h j k ∈ U' := coord3_mem_submodule_third U' hv he fun b c ↦ by
  convert hmem b c using 2 with a; exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ (mul_comm _ (h j k a)).trans (mul_assoc _ _ _).symm
/-- Sum-equality form of `coord3_mem_submodule_third`. -/
theorem coord3_mem_submodule_third_of_eq_sum (W' : Submodule K (C → K)) {u : ι₁ → A → K}
    {v : ι₂ → B → K} (hu : LinearIndependent K u) (hv : LinearIndependent K v) {w : ι₁ → ι₂ → C → K}
    {F : ι₃ → A → B → K} {g : ι₃ → C → K} (hg : ∀ k, g k ∈ W')
    (heq : ∀ a b c, ∑ i : ι₁, ∑ j : ι₂, u i a * v j b * w i j c = ∑ k : ι₃, F k a b * g k c) :
    ∀ i j, w i j ∈ W' := coord3_mem_submodule_third W' hu hv fun a b ↦ by
  convert Submodule.sum_mem W' (t := Finset.univ) fun k _ ↦ Submodule.smul_mem W' (F k a b) (hg k)
    using 1; ext c; simp [heq a b c, Finset.sum_apply]
/-- Sum-equality form of `coord3_mem_submodule_second`. -/
theorem coord3_mem_submodule_second_of_eq_sum (V' : Submodule K (B → K)) {u : ι₁ → A → K}
    {e : ι₃ → C → K} (hu : LinearIndependent K u) (he : LinearIndependent K e) {q : ι₁ → ι₃ → B → K}
    {F : ι₂ → A → C → K} {c : ι₂ → B → K} (hc : ∀ j, c j ∈ V')
    (heq : ∀ a b z, ∑ i : ι₁, ∑ k : ι₃, u i a * q i k b * e k z = ∑ j : ι₂, F j a z * c j b) :
    ∀ i k, q i k ∈ V' := coord3_mem_submodule_second V' hu he fun a z ↦ by
  convert Submodule.sum_mem V' (t := Finset.univ) fun j _ ↦ Submodule.smul_mem V' (F j a z) (hc j)
    using 1; ext b; simp [heq a b z, Finset.sum_apply]
/-- Sum-equality form of `coord3_mem_submodule_first`. -/
theorem coord3_mem_submodule_first_of_eq_sum (U' : Submodule K (A → K)) {v : ι₂ → B → K}
    {e : ι₃ → C → K} (hv : LinearIndependent K v) (he : LinearIndependent K e) {h : ι₂ → ι₃ → A → K}
    {F : ι₁ → B → C → K} {a : ι₁ → A → K} (ha : ∀ i, a i ∈ U')
    (heq : ∀ x b z, ∑ j : ι₂, ∑ k : ι₃, h j k x * v j b * e k z = ∑ i : ι₁, F i b z * a i x) :
    ∀ j k, h j k ∈ U' := coord3_mem_submodule_first U' hv he fun b z ↦ by
  convert Submodule.sum_mem U' (t := Finset.univ) fun i _ ↦ Submodule.smul_mem U' (F i b z) (ha i)
    using 1; ext x; simp [heq x b z, Finset.sum_apply]
end Coord3
end TensorSubspaceMembership
end Papers.arxiv_2105_08394
end
