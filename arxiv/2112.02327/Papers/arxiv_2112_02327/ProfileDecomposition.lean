module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.ProfileDecompositionFrames

import Papers.arxiv_2112_02327.Cocompact

/-!
# Profile Decomposition in $\dot{BV}(\mathbb{R}^N)$ (`arXiv:2112.02327v1`, Theorem 2.4)

This module formalizes Theorem 2.4 of Lin Zhao, *Cocompact imbedding theorem for functions of
bounded variation into Lorentz spaces* (`arXiv:2112.02327v1`, Section 2, lines 232–244):

* `Papers.arxiv_2112_02327.dotBV_profile_decomposition`: every norm-bounded sequence `(u_k)` in
  $\dot{BV}(\mathbb{R}^N)$ ($N \ge 2$) admits a subsequence `(u_{φ(k)})`, profiles
  `(w^{(n)})_{n ≥ 0}` in $\dot{BV}(\mathbb{R}^N)$, and pairwise asymptotically orthogonal
  scaling-translation frames `(j^{(n)}_k, y^{(n)}_k)` with `j^{(0)}_k = 0`, `y^{(0)}_k = 0` such
  that the profile series converges uniformly in $\dot{BV}(\mathbb{R}^N)$,
  $\sum_{n=0}^\infty \|w^{(n)}\|_{\dot{BV}} \le
  \liminf_{k \to \infty} \|u_{\varphi(k)}\|_{\dot{BV}}$,
  and the remainder $r_k = u_{\varphi(k)} - \sum_{n=0}^\infty g[j^{(n)}_k, y^{(n)}_k] w^{(n)}$
  tends to $0$ in $L^{1^\ast, q}(\mathbb{R}^N)$ for every $q \in (1, \infty]$.
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology

/-! ### Greedy Bubble Extraction and Cantor Diagonalization -/

section ProfileDecomposition

private lemma nontrivial_euclideanSpace_prof (N : ℕ) [NeZero N] :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne N))

private structure BubbleStage (N : ℕ) [NeZero N]
    (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) (n : ℕ) where
  φ : ℕ → ℕ
  hφ : StrictMono φ
  w : Fin (n + 1) → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))
  j : Fin (n + 1) → ℕ → ℤ
  y : Fin (n + 1) → ℕ → EuclideanSpace ℝ (Fin N)
  h0 : ∀ k, j 0 k = 0 ∧ y 0 k = 0
  horth : ∀ m₁ m₂ : Fin (n + 1), m₁ ≠ m₂ → IsOrthogonalScaleShift N (j m₁) (j m₂) (y m₁) (y m₂)
  hweak_u : ∀ m : Fin (n + 1),
    DotBV.TendstoWeak atTop (fun k ↦ (DotBV.scaleShift (j m k) (y m k)).symm (u (φ k))) (w m)
  hweak_rem : ∀ m : Fin (n + 1),
    DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j m k) (y m k)).symm
        (u (φ k) - ∑ l : Fin (n + 1), DotBV.scaleShift (j l k) (y l k) (w l))) 0
  hgreedy : ∀ m : Fin n,
    (1 / 2 : ℝ) * maxProfileNorm
      (fun k ↦ u (φ k) -
        ∑ l : Fin (m.1 + 1),
          DotBV.scaleShift (j ⟨l.1, by omega⟩ k) (y ⟨l.1, by omega⟩ k) (w ⟨l.1, by omega⟩)) ≤
      ‖w ⟨m.1 + 1, by omega⟩‖

private structure StageStep (N : ℕ) [NeZero N]
    (u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) (n : ℕ) where
  s : BubbleStage N u n
  ψ : ℕ → ℕ
  hψ : StrictMono ψ
  next : BubbleStage N u (n + 1)
  hnext_φ : next.φ = s.φ ∘ ψ
  hnext_w : ∀ m : Fin (n + 1), next.w m.castSucc = s.w m
  hnext_j : ∀ m : Fin (n + 1), next.j m.castSucc = fun k ↦ s.j m (ψ k)
  hnext_y : ∀ m : Fin (n + 1), next.y m.castSucc = fun k ↦ s.y m (ψ k)

private lemma tendstoWeak_finset_sum_zero {N : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hf : ∀ i ∈ S, DotBV.TendstoWeak atTop (f i) 0) :
    DotBV.TendstoWeak atTop (fun k ↦ ∑ i ∈ S, f i k) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendstoWeak_const]
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_next_bubbleStage {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B) (n : ℕ) (s : BubbleStage N u n) :
    ∃ st : StageStep N u n, st.s = s := by
  classical
  have _ := nontrivial_euclideanSpace_prof N
  let E := EuclideanSpace ℝ (Fin N)
  let r_n : ℕ → DotBV (volume : Measure E) := fun k ↦
    u (s.φ k) - ∑ l : Fin (n + 1), DotBV.scaleShift (s.j l k) (s.y l k) (s.w l)
  let M_r : ℝ := B + ∑ l : Fin (n + 1), ‖s.w l‖
  have hr_bdd (k : ℕ) : ‖r_n k‖ ≤ M_r := by
    calc ‖r_n k‖
        ≤ ‖u (s.φ k)‖ + ‖∑ l : Fin (n + 1), DotBV.scaleShift (s.j l k) (s.y l k) (s.w l)‖ :=
          norm_sub_le _ _
      _ ≤ B + ∑ l : Fin (n + 1), ‖DotBV.scaleShift (s.j l k) (s.y l k) (s.w l)‖ :=
          add_le_add (hB (s.φ k)) (norm_sum_le _ _)
      _ = M_r := by
          simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _), M_r]
  have hδ_nn : 0 ≤ maxProfileNorm r_n := maxProfileNorm_nonneg hN hr_bdd
  obtain ⟨ψ, hψ, w_new, j_new, y_new, hw_new, horth_new, hgreedy_new⟩ :
      ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (w_new : DotBV (volume : Measure E))
        (j_new : ℕ → ℤ) (y_new : ℕ → E),
        DotBV.TendstoWeak atTop
          (fun k ↦ (DotBV.scaleShift (j_new k) (y_new k)).symm (r_n (ψ k))) w_new ∧
        (∀ m : Fin (n + 1), IsOrthogonalScaleShift N j_new (fun k ↦ s.j m (ψ k))
          y_new (fun k ↦ s.y m (ψ k))) ∧
        (1 / 2 : ℝ) * maxProfileNorm r_n ≤ ‖w_new‖ := by
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
    · let j_far : ℕ → ℤ := fun k ↦ (k : ℤ) + 1 + ∑ l : Fin (n + 1), |s.j l k|
      have horth_far (m : Fin (n + 1)) : IsOrthogonalScaleShift N j_far (s.j m)
          (fun _ ↦ 0) (s.y m) := by
        rw [isOrthogonalScaleShift_iff, Filter.tendsto_atTop]
        intro C
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge C
        filter_upwards [eventually_ge_atTop K₀] with k hk
        have h1 : |(s.j m k : ℝ)| ≤ ∑ l : Fin (n + 1), |(s.j l k : ℝ)| :=
          Finset.single_le_sum (f := fun l : Fin (n + 1) ↦ |(s.j l k : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
        have h2 : (k : ℝ) + 1 ≤ |(j_far k : ℝ) - (s.j m k : ℝ)| := by
          have hcast : (j_far k : ℝ) = (k : ℝ) + 1 + ∑ l : Fin (n + 1), |(s.j l k : ℝ)| := by
            simp [j_far]
          have hpos :
              (0 : ℝ) ≤ (k : ℝ) + 1 + ∑ l : Fin (n + 1), |(s.j l k : ℝ)| - (s.j m k : ℝ) := by
            linarith [le_abs_self (s.j m k : ℝ)]
          rw [hcast, abs_of_nonneg hpos]
          linarith [le_abs_self (s.j m k : ℝ)]
        have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (j_far k) * ‖(0 : E) - s.y m k‖ := by positivity
        have hk' : C ≤ (k : ℝ) := hK₀.trans (by exact_mod_cast hk)
        linarith
      have hvan := isScaleShiftVanishing_of_maxProfileNorm_eq_zero hN hr_bdd hδ0.symm
      have hw0 : DotBV.TendstoWeak atTop
          (fun k ↦ (DotBV.scaleShift (j_far k) 0).symm (r_n k)) 0 := by
        have heq : (fun k ↦ (DotBV.scaleShift (j_far k) 0).symm (r_n k)) =
            fun k ↦ DotBV.scaleShift (-j_far k) (-((2 : ℝ) ^ (j_far k) • (0 : E))) (r_n k) := by
          ext k; rw [DotBV.scaleShift_symm]
        rw [heq]
        exact (isScaleShiftVanishing_def N r_n).1 hvan _ _
      exact ⟨id, strictMono_id, 0, j_far, fun _ ↦ 0, hw0, horth_far, by simp [← hδ0]⟩
    · have hδ_sup : 0 < sSup (achievableProfileNorms r_n) := maxProfileNorm_def r_n ▸ hδ_pos
      obtain ⟨c, hc_mem, hc_gt⟩ :=
        exists_lt_of_lt_csSup (achievableProfileNorms_nonempty hN hr_bdd) (half_lt_self hδ_sup)
      rw [achievableProfileNorms_iff] at hc_mem
      rcases hc_mem with ⟨w_new, ψ, j_new, y_new, hψ, hw_new, rfl⟩
      have hw_pos : 0 < ‖w_new‖ := (half_pos hδ_sup).trans hc_gt
      have horth_m (m : Fin (n + 1)) :
          IsOrthogonalScaleShift N j_new (fun k ↦ s.j m (ψ k)) y_new (fun k ↦ s.y m (ψ k)) := by
        by_contra hnot
        rw [isOrthogonalScaleShift_iff, Filter.tendsto_atTop] at hnot
        push Not at hnot
        obtain ⟨C, hfreq⟩ := hnot
        obtain ⟨θ₁, hθ₁, hbdd₁⟩ := extraction_of_frequently_atTop hfreq
        have hC0 : 0 ≤ C := (by positivity : 0 ≤ |(j_new (θ₁ 0) : ℝ) -
          (s.j m (ψ (θ₁ 0)) : ℝ)| + (2 : ℝ) ^ (j_new (θ₁ 0)) *
            ‖y_new (θ₁ 0) - s.y m (ψ (θ₁ 0))‖).trans (hbdd₁ 0).le
        let d_seq : ℕ → ℤ := fun k ↦ j_new (θ₁ k) - s.j m (ψ (θ₁ k))
        have hd_bdd (k : ℕ) : |d_seq k| ≤ ⌊C⌋ + 1 := by
          have h1 : |(j_new (θ₁ k) : ℝ) - (s.j m (ψ (θ₁ k)) : ℝ)| ≤ C := by
            linarith [hbdd₁ k,
              show (0 : ℝ) ≤ (2 : ℝ) ^ (j_new (θ₁ k)) * ‖y_new (θ₁ k) - s.y m (ψ (θ₁ k))‖ by
                positivity]
          have h2 : |(d_seq k : ℝ)| ≤ C := by simpa [d_seq] using h1
          have h3 : (d_seq k : ℝ) ≤ (⌊C⌋ : ℝ) + 1 :=
            (le_abs_self _).trans (h2.trans (Int.lt_floor_add_one C).le)
          have h4 : -((⌊C⌋ : ℝ) + 1) ≤ (d_seq k : ℝ) := by
            have := neg_le_of_abs_le h2
            linarith [Int.lt_floor_add_one C]
          rw [abs_le]
          exact ⟨by exact_mod_cast h4, by exact_mod_cast h3⟩
        have hfin_range : (Set.range d_seq).Finite :=
          (Set.finite_Icc (-(⌊C⌋ + 1)) (⌊C⌋ + 1)).subset fun _ hy ↦ by
            rcases hy with ⟨k, rfl⟩
            exact Set.mem_Icc.2 (abs_le.1 (hd_bdd k))
        have hfin : Finite (Set.range d_seq) := hfin_range.to_subtype
        obtain ⟨⟨d₀, hd₀_mem⟩, hinf_d⟩ :=
          Finite.exists_infinite_fiber
            (fun k : ℕ ↦ (⟨d_seq k, Set.mem_range_self k⟩ : Set.range d_seq))
        have hfreq_d : ∃ᶠ k in atTop, d_seq k = d₀ :=
          Filter.frequently_atTop.2 fun N₀ ↦ by
            have hinf_set :
                Set.Infinite
                  ((fun k : ℕ ↦ (⟨d_seq k, Set.mem_range_self k⟩ : Set.range d_seq)) ⁻¹'
                    {⟨d₀, hd₀_mem⟩}) := Set.infinite_coe_iff.1 hinf_d
            obtain ⟨k, hk_eq, hk_gt⟩ := hinf_set.exists_gt N₀
            exact ⟨k, hk_gt.le, congrArg Subtype.val hk_eq⟩
        obtain ⟨θ₂, hθ₂, hd_const⟩ := extraction_of_frequently_atTop hfreq_d
        let θ := θ₁ ∘ θ₂
        have hθ : StrictMono θ := hθ₁.comp hθ₂
        let z_seq : ℕ → E := fun k ↦
          (2 : ℝ) ^ (s.j m (ψ (θ k))) • (y_new (θ k) - s.y m (ψ (θ k)))
        have hz_bdd (k : ℕ) : z_seq k ∈ closedBall (0 : E) ((2 : ℝ) ^ (-d₀) * C) := by
          rw [mem_closedBall, dist_zero_right]
          dsimp [z_seq, θ]
          have h1 : (2 : ℝ) ^ (j_new (θ₁ (θ₂ k))) *
              ‖y_new (θ₁ (θ₂ k)) - s.y m (ψ (θ₁ (θ₂ k)))‖ ≤ C := by
            linarith [hbdd₁ (θ₂ k),
              abs_nonneg ((j_new (θ₁ (θ₂ k)) : ℝ) - (s.j m (ψ (θ₁ (θ₂ k))) : ℝ))]
          have hpow : (2 : ℝ) ^ (s.j m (ψ (θ₁ (θ₂ k)))) =
              (2 : ℝ) ^ (-d₀) * (2 : ℝ) ^ (j_new (θ₁ (θ₂ k))) := by
            have hdj : s.j m (ψ (θ₁ (θ₂ k))) = -d₀ + j_new (θ₁ (θ₂ k)) := by
              have := hd_const k; dsimp [d_seq] at this; omega
            rw [hdj, zpow_add₀ two_ne_zero]
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _), hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (zpow_nonneg two_pos.le _)
        obtain ⟨z₀, _, θ₃, hθ₃, hz₀⟩ := (isCompact_closedBall _ _).tendsto_subseq hz_bdd
        let ρ := θ ∘ θ₃
        have hρ : StrictMono ρ := hθ.comp hθ₃
        let v_seq : ℕ → DotBV (volume : Measure E) :=
          fun k ↦ (DotBV.scaleShift (j_new (ρ k)) (y_new (ρ k))).symm (r_n (ψ (ρ k)))
        have hv_weak : DotBV.TendstoWeak atTop v_seq w_new := hw_new.comp hρ.tendsto_atTop
        have hv_bdd (k : ℕ) : ‖v_seq k‖ ≤ M_r := by
          dsimp [v_seq]
          rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _).symm]
          exact hr_bdd (ψ (ρ k))
        have hcomp_eq (k : ℕ) :
            (DotBV.scaleShift (s.j m (ψ (ρ k))) (s.y m (ψ (ρ k)))).symm (r_n (ψ (ρ k))) =
              DotBV.scaleShift d₀ (z_seq (θ₃ k)) (v_seq k) := by
          dsimp [v_seq]
          rw [DotBV.scaleShift_symm, DotBV.scaleShift_symm, DotBV.scaleShift_comp]
          congr 2
          · have := hd_const (θ₃ k); dsimp [d_seq, θ, ρ] at this ⊢; omega
          · have hdj : s.j m (ψ (ρ k)) = -d₀ + j_new (ρ k) := by
              have := hd_const (θ₃ k); dsimp [d_seq, θ, ρ] at this ⊢; omega
            dsimp [z_seq, ρ] at hdj ⊢
            rw [smul_sub, smul_neg, smul_smul, ← zpow_add₀ two_ne_zero, ← hdj,
              sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
        have hlim_nonzero : DotBV.TendstoWeak atTop
            (fun k ↦ (DotBV.scaleShift (s.j m (ψ (ρ k))) (s.y m (ψ (ρ k)))).symm (r_n (ψ (ρ k))))
            (DotBV.scaleShift d₀ z₀ w_new) := by
          simp_rw [hcomp_eq]
          exact tendstoWeak_scaleShift_center_and_seq hN d₀ hz₀ hv_bdd hv_weak
        have hlim_zero : DotBV.TendstoWeak atTop
            (fun k ↦ (DotBV.scaleShift (s.j m (ψ (ρ k))) (s.y m (ψ (ρ k)))).symm (r_n (ψ (ρ k))))
            0 :=
          (s.hweak_rem m).comp (hψ.comp hρ).tendsto_atTop
        have heq0 := tendstoWeak_unique hlim_nonzero hlim_zero
        have hw0 : ‖w_new‖ = 0 := by
          rw [← LinearIsometryEquiv.norm_map (DotBV.scaleShift d₀ z₀) w_new, heq0, norm_zero]
        linarith
      exact ⟨ψ, hψ, w_new, j_new, y_new, hw_new, horth_m, by rw [maxProfileNorm_def]; linarith⟩
  let φ' : ℕ → ℕ := s.φ ∘ ψ
  let w' : Fin (n + 2) → DotBV (volume : Measure E) :=
    @Fin.snoc (n + 1) (fun _ ↦ DotBV (volume : Measure E)) s.w w_new
  let j' : Fin (n + 2) → ℕ → ℤ :=
    @Fin.snoc (n + 1) (fun _ ↦ ℕ → ℤ) (fun m k ↦ s.j m (ψ k)) j_new
  let y' : Fin (n + 2) → ℕ → E :=
    @Fin.snoc (n + 1) (fun _ ↦ ℕ → E) (fun m k ↦ s.y m (ψ k)) y_new
  have hrem_eq (k : ℕ) :
      u (φ' k) - ∑ l : Fin (n + 2), DotBV.scaleShift (j' l k) (y' l k) (w' l) =
        r_n (ψ k) - DotBV.scaleShift (j_new k) (y_new k) (w_new) := by
    rw [Fin.sum_univ_castSucc]
    simp only [w', j', y', Fin.snoc_castSucc, Fin.snoc_last, φ', Function.comp_apply, r_n,
      sub_sub]
  let next : BubbleStage N u (n + 1) :=
    { φ := φ'
      hφ := s.hφ.comp hψ
      w := w'
      j := j'
      y := y'
      h0 := fun k ↦ by
        have h0_eq : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [h0_eq]
        simp only [j', y', Fin.snoc_castSucc]
        exact s.h0 (ψ k)
      horth := by
        refine Fin.lastCases ?_ (fun a ↦ ?_)
        · refine Fin.lastCases (fun hne ↦ (hne rfl).elim) (fun b _ ↦ ?_)
          simp only [j', y', Fin.snoc_last, Fin.snoc_castSucc]
          exact horth_new b
        · refine Fin.lastCases (fun _ ↦ ?_) (fun b hne ↦ ?_)
          · simp only [j', y', Fin.snoc_last, Fin.snoc_castSucc]
            exact (horth_new a).symm
          · simp only [j', y', Fin.snoc_castSucc]
            rw [isOrthogonalScaleShift_def]
            exact ((isOrthogonalScaleShift_def _ _ _ _ _).1
              (s.horth a b fun h ↦ hne (congrArg Fin.castSucc h))).comp hψ.tendsto_atTop
      hweak_u := by
        refine Fin.lastCases ?_ (fun a ↦ ?_)
        · simp only [w', j', y', Fin.snoc_last]
          have heq_u (k : ℕ) : (DotBV.scaleShift (j_new k) (y_new k)).symm (u (φ' k)) =
              (DotBV.scaleShift (j_new k) (y_new k)).symm (r_n (ψ k)) +
                ∑ l : Fin (n + 1), (DotBV.scaleShift (j_new k) (y_new k)).symm
                  (DotBV.scaleShift (s.j l (ψ k)) (s.y l (ψ k)) (s.w l)) := by
            have hu_eq : u (φ' k) = r_n (ψ k) +
                ∑ l : Fin (n + 1), DotBV.scaleShift (s.j l (ψ k)) (s.y l (ψ k)) (s.w l) :=
              (sub_add_cancel _ _).symm
            rw [hu_eq, map_add, map_sum]
          simp_rw [heq_u]
          simpa only [add_zero] using hw_new.add (tendstoWeak_finset_sum_zero Finset.univ _
            fun l _ ↦ tendstoWeak_scaleShift_symm_comp_zero hN (horth_new l) (s.w l))
        · simp only [w', j', y', Fin.snoc_castSucc]
          exact (s.hweak_u a).comp hψ.tendsto_atTop
      hweak_rem := by
        simp_rw [hrem_eq]
        refine Fin.lastCases ?_ (fun a ↦ ?_)
        · simp only [j', y', Fin.snoc_last]
          have heq_r (k : ℕ) :
              (DotBV.scaleShift (j_new k) (y_new k)).symm
                (r_n (ψ k) - DotBV.scaleShift (j_new k) (y_new k) w_new) =
              (DotBV.scaleShift (j_new k) (y_new k)).symm (r_n (ψ k)) - w_new := by
            rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
          simp_rw [heq_r]
          simpa only [sub_self] using hw_new.sub (tendstoWeak_const w_new)
        · simp only [j', y', Fin.snoc_castSucc]
          have heq_r (k : ℕ) :
              (DotBV.scaleShift (s.j a (ψ k)) (s.y a (ψ k))).symm
                (r_n (ψ k) - DotBV.scaleShift (j_new k) (y_new k) w_new) =
              (DotBV.scaleShift (s.j a (ψ k)) (s.y a (ψ k))).symm (r_n (ψ k)) -
                (DotBV.scaleShift (s.j a (ψ k)) (s.y a (ψ k))).symm
                  (DotBV.scaleShift (j_new k) (y_new k) w_new) :=
            map_sub _ _ _
          simp_rw [heq_r]
          have hsub_a := ((s.hweak_rem a).comp hψ.tendsto_atTop).sub
            (tendstoWeak_scaleShift_symm_comp_zero hN (horth_new a).symm w_new)
          rw [sub_self] at hsub_a
          exact hsub_a
      hgreedy := by
        rintro ⟨m, hm⟩
        by_cases hmn : m = n
        · subst hmn
          have heq_last : (fun k ↦ u (φ' k) -
                ∑ l : Fin (m + 1),
                  DotBV.scaleShift (j' ⟨l.1, by omega⟩ k)
                    (y' ⟨l.1, by omega⟩ k) (w' ⟨l.1, by omega⟩)) =
              r_n ∘ ψ := by
            funext k
            have hcast (l : Fin (m + 1)) : (⟨l.1, by omega⟩ : Fin (m + 2)) = l.castSucc := rfl
            simp only [hcast, w', j', y', Fin.snoc_castSucc, φ', Function.comp_apply, r_n]
          rw [heq_last]
          have hlast_idx : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext rfl
          rw [hlast_idx]
          simp only [w', Fin.snoc_last]
          exact
            (mul_le_mul_of_nonneg_left (maxProfileNorm_comp_le hN hr_bdd hψ) (by norm_num)).trans
              hgreedy_new
        · have hm_lt : m < n := by omega
          have heq_prev : (fun k ↦ u (φ' k) -
                ∑ l : Fin (m + 1),
                  DotBV.scaleShift (j' ⟨l.1, by omega⟩ k)
                    (y' ⟨l.1, by omega⟩ k) (w' ⟨l.1, by omega⟩)) =
              (fun k ↦ u (s.φ k) -
                ∑ l : Fin (m + 1),
                  DotBV.scaleShift (s.j ⟨l.1, by omega⟩ k) (s.y ⟨l.1, by omega⟩ k)
                    (s.w ⟨l.1, by omega⟩)) ∘ ψ := by
            funext k
            dsimp only [φ', Function.comp_apply]
            refine congrArg (fun S ↦ u (s.φ (ψ k)) - S) (Finset.sum_congr rfl fun l _ ↦ ?_)
            have hcast : (⟨l.1, by omega⟩ : Fin (n + 2)) =
                (⟨l.1, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
            have hw1 : w' ⟨l.1, by omega⟩ = s.w ⟨l.1, by omega⟩ := by
              rw [hcast]; simp only [w', Fin.snoc_castSucc]
            have hj1 : j' ⟨l.1, by omega⟩ k = s.j ⟨l.1, by omega⟩ (ψ k) := by
              rw [hcast]; simp only [j', Fin.snoc_castSucc]
            have hy1 : y' ⟨l.1, by omega⟩ k = s.y ⟨l.1, by omega⟩ (ψ k) := by
              rw [hcast]; simp only [y', Fin.snoc_castSucc]
            rw [hw1, hj1, hy1]
          have hbdd_a : ∀ k, ‖u (s.φ k) -
              ∑ l : Fin (m + 1),
                DotBV.scaleShift (s.j ⟨l.1, by omega⟩ k) (s.y ⟨l.1, by omega⟩ k)
                  (s.w ⟨l.1, by omega⟩)‖ ≤
              B + ∑ l : Fin (m + 1), ‖s.w ⟨l.1, by omega⟩‖ := fun k ↦ by
            calc _ ≤ ‖u (s.φ k)‖ + ‖∑ l : Fin (m + 1),
                      DotBV.scaleShift (s.j ⟨l.1, by omega⟩ k) (s.y ⟨l.1, by omega⟩ k)
                        (s.w ⟨l.1, by omega⟩)‖ := norm_sub_le _ _
              _ ≤ B + ∑ l : Fin (m + 1), ‖s.w ⟨l.1, by omega⟩‖ := by
                  refine add_le_add (hB (s.φ k)) ((norm_sum_le _ _).trans_eq ?_)
                  simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
          rw [heq_prev]
          have hcast_a : (⟨m + 1, by omega⟩ : Fin (n + 2)) =
              (⟨m + 1, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hcast_a]
          simp only [w', Fin.snoc_castSucc]
          exact
            (mul_le_mul_of_nonneg_left (maxProfileNorm_comp_le hN hbdd_a hψ) (by norm_num)).trans
              (s.hgreedy ⟨m, hm_lt⟩) }
  exact ⟨⟨s, ψ, hψ, next, rfl,
    fun m ↦ by simp only [next, w', Fin.snoc_castSucc],
    fun m ↦ by simp only [next, j', Fin.snoc_castSucc],
    fun m ↦ by simp only [next, y', Fin.snoc_castSucc]⟩, rfl⟩

private theorem dotBV_profile_decomposition_of_cocompact {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hcocompact : ∀ q : ℝ≥0∞, 1 < q → IsScaleShiftCocompact N q)
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ)
      (w : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (j : ℕ → ℕ → ℤ)
      (y : ℕ → ℕ → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧
      (∀ k, j 0 k = 0 ∧ y 0 k = 0) ∧
      (∀ m n, m ≠ n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m)) ∧
      (∀ n, DotBV.TendstoWeak atTop
        (fun k ↦ (DotBV.scaleShift (j n k) (y n k)).symm (u (φ k))) (w n)) ∧
      Summable (fun n ↦ ‖w n‖) ∧
      TendstoUniformly
        (fun M k ↦ ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n))
        (fun k ↦ ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)) atTop ∧
      (∑' n, ‖w n‖ ≤ liminf (fun k ↦ ‖u (φ k)‖) atTop) ∧
      (∀ k, ‖u (φ k)‖ ≤ (∑' n, ‖w n‖) +
        ‖u (φ k) - ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)‖) ∧
      (∀ q : ℝ≥0∞, 1 < q →
        Tendsto
          (fun k ↦ eLorentzNorm
            ((u (φ k) - ∑' n, DotBV.scaleShift (j n k) (y n k) (w n) :
              DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
              EuclideanSpace ℝ (Fin N) → ℝ)
            (dotBVSobolevExp N) q volume)
          atTop (𝓝 0)) := by
  classical
  have _ := nontrivial_euclideanSpace_prof N
  let E := EuclideanSpace ℝ (Fin N)
  have hstage0 : Nonempty (BubbleStage N u 0) := by
    obtain ⟨w₀, φ₀, hφ₀, hw₀, _⟩ := exists_subseq_tendstoWeak_dotBV hN hB
    refine ⟨⟨φ₀, hφ₀, fun _ ↦ w₀, fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun _ ↦ ⟨rfl, rfl⟩,
      fun m₁ m₂ hne ↦ (hne (Fin.ext (by omega))).elim,
      fun _ ↦ ?_, fun _ ↦ ?_, fun m ↦ Fin.elim0 m⟩⟩
    · simp only [DotBV.scaleShift_zero_zero]
      exact hw₀
    · rw [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      simp only [DotBV.scaleShift_zero_zero]
      have hsub := hw₀.sub (tendstoWeak_const w₀)
      rwa [sub_self] at hsub
  let st : ∀ n : ℕ, StageStep N u n :=
    Nat.rec (Classical.choose (exists_next_bubbleStage hN hB 0 (Classical.choice hstage0)))
      (fun n prev ↦ Classical.choose (exists_next_bubbleStage hN hB (n + 1) prev.next))
  have hst_succ (n : ℕ) : (st (n + 1)).s = (st n).next :=
    (Classical.choose_spec (exists_next_bubbleStage hN hB (n + 1) (st n).next))
  have hsub_stage : ∀ (n d : ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (st (n + d)).s.φ = (st n).s.φ ∘ τ ∧
      ∀ m : Fin (n + 1),
        (st (n + d)).s.w ⟨m.1, by omega⟩ = (st n).s.w m ∧
        (st (n + d)).s.j ⟨m.1, by omega⟩ = (fun k ↦ (st n).s.j m (τ k)) ∧
        (st (n + d)).s.y ⟨m.1, by omega⟩ = (fun k ↦ (st n).s.y m (τ k)) := by
    intro n d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    | succ d ih =>
      obtain ⟨τ, hτ, hφ_eq, hrest⟩ := ih
      refine ⟨τ ∘ (st (n + d)).ψ, hτ.comp (st (n + d)).hψ, ?_, fun m ↦ ?_⟩
      · rw [Nat.add_succ, hst_succ, (st (n + d)).hnext_φ, hφ_eq, Function.comp_assoc]
      · have hst_add_succ : (st (n + (d + 1))).s = (st (n + d)).next := hst_succ (n + d)
        have hcast : (⟨m.1, by omega⟩ : Fin (n + d + 1 + 1)) =
            (⟨m.1, by omega⟩ : Fin (n + d + 1)).castSucc := rfl
        have hw_step : (st (n + (d + 1))).s.w ⟨m.1, by omega⟩ =
            (st (n + d)).next.w ⟨m.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + d + 1) ↦ b.w ⟨m.1, by omega⟩) hst_add_succ
        have hj_step : (st (n + (d + 1))).s.j ⟨m.1, by omega⟩ =
            (st (n + d)).next.j ⟨m.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + d + 1) ↦ b.j ⟨m.1, by omega⟩) hst_add_succ
        have hy_step : (st (n + (d + 1))).s.y ⟨m.1, by omega⟩ =
            (st (n + d)).next.y ⟨m.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + d + 1) ↦ b.y ⟨m.1, by omega⟩) hst_add_succ
        rcases hrest m with ⟨hw_m, hj_m, hy_m⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hw_step, hcast, (st (n + d)).hnext_w, hw_m]
        · funext k
          rw [hj_step, hcast, (st (n + d)).hnext_j]
          exact congrFun hj_m ((st (n + d)).ψ k)
        · funext k
          rw [hy_step, hcast, (st (n + d)).hnext_y]
          exact congrFun hy_m ((st (n + d)).ψ k)
  let φ_diag : ℕ → ℕ := fun k ↦ (st k).s.φ k
  have hφ_diag : StrictMono φ_diag := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 : φ_diag (k + 1) = (st k).s.φ ((st k).ψ (k + 1)) := by
      dsimp [φ_diag]
      rw [hst_succ, (st k).hnext_φ, Function.comp_apply]
    rw [h1]
    exact (st k).s.hφ (lt_of_lt_of_le (Nat.lt_succ_self k) ((st k).hψ.id_le (k + 1)))
  let idx : ℕ → ℕ → ℕ := fun n k ↦
    if h : n ≤ k then (hsub_stage n (k - n)).choose k else k
  have hidx_φ {n k : ℕ} (hnk : n ≤ k) : (st n).s.φ (idx n k) = φ_diag k := by
    have h1 : idx n k = (hsub_stage n (k - n)).choose k := by simp [idx, hnk]
    rw [h1]
    have h2 := congrFun (hsub_stage n (k - n)).choose_spec.2.1 k
    have hφk : (st (n + (k - n))).s.φ = (st k).s.φ :=
      congrArg (fun t ↦ (st t).s.φ) (Nat.add_sub_cancel' hnk)
    dsimp [φ_diag]
    exact h2.symm.trans (congrFun hφk k)
  have hidx_strictMono (n : ℕ) : StrictMono (fun t ↦ idx n (n + t)) := by
    intro a b hab
    refine (st n).s.hφ.lt_iff_lt.1 ?_
    rw [hidx_φ (Nat.le_add_right n a), hidx_φ (Nat.le_add_right n b)]
    exact hφ_diag (Nat.add_lt_add_left hab n)
  let w : ℕ → DotBV (volume : Measure E) := fun n ↦ (st n).s.w ⟨n, Nat.lt_succ_self n⟩
  let j : ℕ → ℕ → ℤ := fun n k ↦ (st n).s.j ⟨n, Nat.lt_succ_self n⟩ (idx n k)
  let y : ℕ → ℕ → E := fun n k ↦ (st n).s.y ⟨n, Nat.lt_succ_self n⟩ (idx n k)
  have h0_frame : ∀ k, j 0 k = 0 ∧ y 0 k = 0 := fun k ↦ by
    have hidx0 : idx 0 k = (hsub_stage 0 (k - 0)).choose k := by dsimp [idx]
    dsimp [j, y]
    rw [hidx0]
    exact (st 0).s.h0 _
  have hframe_le {m : ℕ} : ∀ {n : ℕ} (hmn : m ≤ n), ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (st n).s.φ = (st m).s.φ ∘ τ ∧
      ∀ l : Fin (m + 1),
        (st n).s.w ⟨l.1, by omega⟩ = (st m).s.w l ∧
        (st n).s.j ⟨l.1, by omega⟩ = (fun k ↦ (st m).s.j l (τ k)) ∧
        (st n).s.y ⟨l.1, by omega⟩ = (fun k ↦ (st m).s.y l (τ k)) := by
    intro n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    | @step n hmn ih =>
      obtain ⟨τ, hτ, hφ_eq, hrest⟩ := ih
      refine ⟨τ ∘ (st n).ψ, hτ.comp (st n).hψ, ?_, fun l ↦ ?_⟩
      · rw [hst_succ, (st n).hnext_φ, hφ_eq, Function.comp_assoc]
      · have hl := l.2
        have hm_le : m ≤ n := hmn
        have hcast : (⟨l.1, by omega⟩ : Fin (n + 1 + 1)) =
            (⟨l.1, by omega⟩ : Fin (n + 1)).castSucc := rfl
        have hw_step : (st (n + 1)).s.w ⟨l.1, by omega⟩ =
            (st n).next.w ⟨l.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + 1) ↦ b.w ⟨l.1, by omega⟩) (hst_succ n)
        have hj_step : (st (n + 1)).s.j ⟨l.1, by omega⟩ =
            (st n).next.j ⟨l.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + 1) ↦ b.j ⟨l.1, by omega⟩) (hst_succ n)
        have hy_step : (st (n + 1)).s.y ⟨l.1, by omega⟩ =
            (st n).next.y ⟨l.1, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + 1) ↦ b.y ⟨l.1, by omega⟩) (hst_succ n)
        rcases hrest l with ⟨hw_l, hj_l, hy_l⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hw_step, hcast, (st n).hnext_w, hw_l]
        · funext k
          rw [hj_step, hcast, (st n).hnext_j]
          exact congrFun hj_l ((st n).ψ k)
        · funext k
          rw [hy_step, hcast, (st n).hnext_y]
          exact congrFun hy_l ((st n).ψ k)
  have hframe_align {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
      j m k = (st n).s.j ⟨m, by omega⟩ (idx n k) ∧
      y m k = (st n).s.y ⟨m, by omega⟩ (idx n k) := by
    obtain ⟨τ, _, hφ_eq, hrest⟩ := hframe_le hmn
    have hidx_eq : idx m k = τ (idx n k) := by
      refine (st m).s.hφ.injective ?_
      rw [hidx_φ (hmn.trans hnk), ← Function.comp_apply (f := (st m).s.φ) (g := τ), ← hφ_eq,
        hidx_φ hnk]
    rcases hrest ⟨m, Nat.lt_succ_self m⟩ with ⟨_, hj_n, hy_n⟩
    dsimp [j, y]
    rw [hidx_eq, hj_n, hy_n]
    exact ⟨rfl, rfl⟩
  have horth_all : ∀ m n, m ≠ n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m) := by
    have horth_lt : ∀ m n, m < n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m) := by
      intro m n hmn
      rw [isOrthogonalScaleShift_iff, Filter.tendsto_atTop]
      intro C
      have hbase := (st n).s.horth ⟨n, Nat.lt_succ_self n⟩ ⟨m, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [isOrthogonalScaleShift_iff, Filter.tendsto_atTop] at hbase
      obtain ⟨T₀, hT₀⟩ := (hbase C).exists_forall_of_atTop
      refine eventually_atTop.2 ⟨n + T₀, fun k hk ↦ ?_⟩
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n T₀) hk)
      have ht : T₀ ≤ idx n (n + t) :=
        (by omega : T₀ ≤ t).trans ((hidx_strictMono n).id_le t)
      have halign := hframe_align hmn.le (Nat.le_add_right n t)
      rw [halign.1, halign.2]
      dsimp [j, y]
      exact hT₀ (idx n (n + t)) ht
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact horth_lt m n hlt
    · exact (horth_lt n m hgt).symm
  have hweak_all : ∀ n, DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j n k) (y n k)).symm (u (φ_diag k))) (w n) := by
    intro n
    have hbase := (st n).s.hweak_u ⟨n, Nat.lt_succ_self n⟩
    have hshift : DotBV.TendstoWeak atTop
        (fun t ↦ (DotBV.scaleShift (j n (n + t)) (y n (n + t))).symm (u (φ_diag (n + t))))
        (w n) := by
      have heq :
          (fun t ↦ (DotBV.scaleShift (j n (n + t)) (y n (n + t))).symm (u (φ_diag (n + t)))) =
          (fun t ↦ (DotBV.scaleShift ((st n).s.j ⟨n, Nat.lt_succ_self n⟩ t)
            ((st n).s.y ⟨n, Nat.lt_succ_self n⟩ t)).symm (u ((st n).s.φ t))) ∘
            (fun t ↦ idx n (n + t)) := by
        ext t
        dsimp only [Function.comp_apply, j, y]
        rw [hidx_φ (Nat.le_add_right n t)]
      rw [heq]
      exact hbase.comp (hidx_strictMono n).tendsto_atTop
    rw [DotBV.tendstoWeak_def] at hshift ⊢
    refine ⟨fun K hK ↦ ?_, fun dir ψ ↦ ?_⟩
    · rw [← tendsto_add_atTop_iff_nat n]
      simpa only [Nat.add_comm] using hshift.1 K hK
    · rw [← tendsto_add_atTop_iff_nat n]
      simpa only [Nat.add_comm] using hshift.2 dir ψ
  obtain ⟨hsumm, htsum_le⟩ := tsum_norm_profile_le_liminf hN (fun k ↦ hB (φ_diag k))
    horth_all hweak_all
  have hunif := tendstoUniformly_sum_scaleShift (j := j) (y := y) hsumm
  let r : ℕ → DotBV (volume : Measure E) := fun k ↦
    u (φ_diag k) - ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)
  have htri_norm : ∀ k, ‖u (φ_diag k)‖ ≤ (∑' n, ‖w n‖) + ‖r k‖ := by
    intro k
    have hsk : Summable (fun n ↦ DotBV.scaleShift (j n k) (y n k) (w n)) :=
      Summable.of_norm
        (by simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using hsumm)
    have htail : Summable (fun n ↦ ‖DotBV.scaleShift (j n k) (y n k) (w n)‖) := by
      simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using hsumm
    calc ‖u (φ_diag k)‖
        = ‖(∑' n, DotBV.scaleShift (j n k) (y n k) (w n)) + r k‖ := by
            simp only [r, add_sub_cancel]
      _ ≤ ‖∑' n, DotBV.scaleShift (j n k) (y n k) (w n)‖ + ‖r k‖ := norm_add_le _ _
      _ ≤ (∑' n, ‖DotBV.scaleShift (j n k) (y n k) (w n)‖) + ‖r k‖ :=
            add_le_add_left (norm_tsum_le_tsum_norm htail) _
      _ = (∑' n, ‖w n‖) + ‖r k‖ := by
            simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
  have hvan_r : IsScaleShiftVanishing N r := by
    rw [isScaleShiftVanishing_def]
    intro a b
    have hr_bdd (k : ℕ) : ‖r k‖ ≤ B + ∑' n, ‖w n‖ := by
      have htail : Summable (fun n ↦ ‖DotBV.scaleShift (j n k) (y n k) (w n)‖) := by
        simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using hsumm
      calc ‖r k‖
          ≤ ‖u (φ_diag k)‖ + ‖∑' n, DotBV.scaleShift (j n k) (y n k) (w n)‖ := norm_sub_le _ _
        _ ≤ B + ∑' n, ‖DotBV.scaleShift (j n k) (y n k) (w n)‖ :=
            add_le_add (hB (φ_diag k)) (norm_tsum_le_tsum_norm htail)
        _ = B + ∑' n, ‖w n‖ := by
            simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
    refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
      ⟨B + ∑' n, ‖w n‖, .of_forall fun k ↦ by
        rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift (a k) (b k))]
        exact hr_bdd k⟩
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    set C_K : ℝ≥0∞ := dotBVSobolevSharpConst (volume : Measure E) *
      (volume K) ^ (1 - 1 / (dotBVSobolevExp N).toReal)
    have hCK_lt : C_K < ∞ := by
      refine ENNReal.mul_lt_top (dotBVSobolevSharpConst_lt_top volume) ?_
      have hp0 := dotBVSobolevExp_ne_zero hN
      have hptop := dotBVSobolevExp_ne_top N
      have hexp_nn : 0 ≤ 1 - 1 / (dotBVSobolevExp N).toReal := by
        rw [sub_nonneg, div_le_one (ENNReal.toReal_pos hp0 hptop)]
        simpa using ENNReal.toReal_mono hptop (one_le_dotBVSobolevExp hN)
      exact (ENNReal.rpow_ne_top_of_nonneg hexp_nn hK.measure_lt_top.ne).lt_top
    obtain ⟨δ : ℝ, hδ_pos, hδ_bound⟩ : ∃ δ : ℝ, 0 < δ ∧
        (C_K + 1) * ENNReal.ofReal δ ≤ ε / 2 := by
      have h1 : Tendsto (fun t : ℝ ↦ (C_K + 1) * ENNReal.ofReal t) (𝓝 0) (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t) (𝓝 0) (𝓝 0) := by
          simpa only [id_eq, ENNReal.ofReal_zero] using
            (ENNReal.tendsto_ofReal (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul ht
            (Or.inr (ENNReal.add_ne_top.2 ⟨hCK_lt.ne, ENNReal.one_ne_top⟩))
      obtain ⟨s, hs0, hs⟩ := Metric.mem_nhds_iff.1 (h1 (ge_mem_nhds (ENNReal.half_pos hε.ne')))
      exact ⟨s / 2, half_pos hs0, hs (by simp [abs_of_pos hs0, half_lt_self hs0])⟩
    have htail_lim : Tendsto (fun M ↦ ∑' n, ‖w (n + M)‖) atTop (𝓝 0) := by
      have heq : (fun M ↦ ∑' n, ‖w (n + M)‖) =
          fun M ↦ (∑' n, ‖w n‖) - ∑ n ∈ Finset.range M, ‖w n‖ := by
        ext M
        exact eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add M)
      rw [heq]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n, ‖w n‖)).sub hsumm.tendsto_sum_tsum_nat
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_nhds.1 htail_lim (δ / 2)
      (half_pos hδ_pos)).exists_forall_of_atTop
    obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_nhds.1 hsumm.tendsto_atTop_zero (δ / 2)
      (half_pos hδ_pos)).exists_forall_of_atTop
    set M : ℕ := max (M₁ + 1) (M₂ + 1)
    have hM_pos : 1 ≤ M := by omega
    have htail_lt : ∑' n, ‖w (n + M)‖ < δ := by
      have h1 := hM₁ M (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h1
      linarith
    have hwM_lt : ‖w M‖ < δ / 2 := by
      have h1 := hM₂ M (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    let rem_M : ℕ → DotBV (volume : Measure E) := fun t ↦
      u ((st M).s.φ t) -
        ∑ l : Fin M,
          DotBV.scaleShift ((st M).s.j ⟨l.1, by omega⟩ t)
            ((st M).s.y ⟨l.1, by omega⟩ t)
            ((st M).s.w ⟨l.1, by omega⟩)
    have hgreedy_M : (1 / 2 : ℝ) * maxProfileNorm rem_M ≤ ‖w M‖ := by
      have hg := (st M).s.hgreedy ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩
      have hsum_eq :
          (fun t ↦ u ((st M).s.φ t) -
            ∑ l : Fin ((M - 1) + 1),
              DotBV.scaleShift ((st M).s.j ⟨l.1, by omega⟩ t)
                ((st M).s.y ⟨l.1, by omega⟩ t)
                ((st M).s.w ⟨l.1, by omega⟩)) = rem_M := by
        funext t
        dsimp only [rem_M]
        refine congrArg (fun S ↦ u ((st M).s.φ t) - S) ?_
        refine Finset.sum_nbij
          (fun l : Fin ((M - 1) + 1) ↦ (⟨l.1, by omega⟩ : Fin M))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ by
            dsimp only at h
            exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
          (fun b _ ↦ ⟨⟨b.1, by have := b.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have hw_eq : (st M).s.w ⟨(M - 1) + 1, by omega⟩ = w M := by
        have hidx_eq : (⟨(M - 1) + 1, by omega⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := by
          ext; dsimp; omega
        rw [hidx_eq]
      rwa [hsum_eq, hw_eq] at hg
    have hrem_max_lt : maxProfileNorm rem_M < δ := by linarith
    have hev_rem_small : ∀ᶠ k in atTop,
        ∫⁻ x in K, ‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x‖ₑ ∂volume ≤
          ε / 2 := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      obtain ⟨θ₁, hθ₁, hfar⟩ := extraction_of_frequently_atTop hnot
      obtain ⟨K₁, hK₁⟩ := (eventually_ge_atTop M).exists_forall_of_atTop
      let θ : ℕ → ℕ := fun m ↦ θ₁ (m + K₁)
      have hθ : StrictMono θ := fun m₁ m₂ hm ↦ hθ₁ (Nat.add_lt_add_right hm K₁)
      have hθ_ge (m : ℕ) : M ≤ θ m :=
        (hK₁ (m + K₁) (Nat.le_add_left K₁ m)).trans (hθ₁.id_le (m + K₁))
      let τ : ℕ → ℕ := fun m ↦ idx M (θ m)
      have hτ : StrictMono τ := by
        intro m₁ m₂ hm
        have hlt : θ m₁ < θ m₂ := hθ hm
        obtain ⟨t₁, ht₁⟩ := Nat.exists_eq_add_of_le (hθ_ge m₁)
        obtain ⟨t₂, ht₂⟩ := Nat.exists_eq_add_of_le (hθ_ge m₂)
        dsimp [τ]
        rw [ht₁, ht₂] at hlt ⊢
        exact hidx_strictMono M (by omega)
      let v_seq : ℕ → DotBV (volume : Measure E) := fun m ↦
        (DotBV.scaleShift (-a (θ m)) (-((2 : ℝ) ^ (a (θ m)) • b (θ m)))).symm
          (rem_M (τ m))
      have hv_eq (m : ℕ) :
          v_seq m = DotBV.scaleShift (a (θ m)) (b (θ m)) (rem_M (idx M (θ m))) := by
        dsimp [v_seq, τ]
        rw [DotBV.scaleShift_symm]
        congr 2
        · abel
        · rw [smul_neg, neg_neg, smul_smul, ← zpow_add₀ two_ne_zero, neg_add_cancel,
            zpow_zero, one_smul]
      have hrem_bdd (t : ℕ) :
          ‖rem_M t‖ ≤ B + ∑ l : Fin M, ‖(st M).s.w ⟨l.1, by omega⟩‖ := by
        calc ‖rem_M t‖
            ≤ ‖u ((st M).s.φ t)‖ + ‖∑ l : Fin M,
                DotBV.scaleShift ((st M).s.j ⟨l.1, by omega⟩ t)
                  ((st M).s.y ⟨l.1, by omega⟩ t)
                  ((st M).s.w ⟨l.1, by omega⟩)‖ := norm_sub_le _ _
          _ ≤ B + ∑ l : Fin M, ‖(st M).s.w ⟨l.1, by omega⟩‖ := by
              refine add_le_add (hB _) ((norm_sum_le _ _).trans_eq ?_)
              simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
      have hv_bdd (m : ℕ) : ‖v_seq m‖ ≤ B + ∑ l : Fin M, ‖(st M).s.w ⟨l.1, by omega⟩‖ := by
        dsimp [v_seq]
        rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _).symm]
        exact hrem_bdd (τ m)
      obtain ⟨v₀, ψ, hψ, hv₀, _⟩ := exists_subseq_tendstoWeak_dotBV hN hv_bdd
      have hv₀_le : ‖v₀‖ ≤ maxProfileNorm rem_M :=
        norm_le_maxProfileNorm hrem_bdd (hτ.comp hψ) hv₀
      have hv₀_lt : ‖v₀‖ < δ := hv₀_le.trans_lt hrem_max_lt
      have hv₀_int : ∫⁻ x in K, ‖(v₀ : E → ℝ) x‖ₑ ∂volume < ε / 2 := by
        calc ∫⁻ x in K, ‖(v₀ : E → ℝ) x‖ₑ ∂volume
            ≤ C_K * ENNReal.ofReal ‖v₀‖ :=
              (setLIntegral_enorm_le_of_norm hN K v₀).trans_eq (mul_right_comm _ _ _)
          _ ≤ (C_K + 1) * ENNReal.ofReal ‖v₀‖ := by
              gcongr
              exact le_self_add
          _ < (C_K + 1) * ENNReal.ofReal δ :=
              ENNReal.mul_lt_mul_right (by positivity)
                (ENNReal.add_ne_top.2 ⟨hCK_lt.ne, ENNReal.one_ne_top⟩)
                ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hv₀_lt)
          _ ≤ ε / 2 := hδ_bound
      have hev_conv := (hv₀.tendsto_setLIntegral K hK).eventually
        (gt_mem_nhds (tsub_pos_of_lt hv₀_int))
      obtain ⟨m, hm⟩ := hev_conv.exists
      have htri_int :
          ∫⁻ x in K, ‖(v_seq (ψ m) : E → ℝ) x‖ₑ ∂volume ≤
            (∫⁻ x in K, ‖(v_seq (ψ m) : E → ℝ) x - (v₀ : E → ℝ) x‖ₑ ∂volume) +
              ∫⁻ x in K, ‖(v₀ : E → ℝ) x‖ₑ ∂volume := by
        have hm1 : AEMeasurable (fun x ↦ ‖(v_seq (ψ m) : E → ℝ) x - (v₀ : E → ℝ) x‖ₑ)
            (volume.restrict K) :=
          ((v_seq (ψ m)).locallyIntegrable.sub
            v₀.locallyIntegrable).aestronglyMeasurable.restrict.aemeasurable.eNorm
        calc ∫⁻ x in K, ‖(v_seq (ψ m) : E → ℝ) x‖ₑ ∂volume
            ≤ ∫⁻ x in K, (‖(v_seq (ψ m) : E → ℝ) x - (v₀ : E → ℝ) x‖ₑ +
                ‖(v₀ : E → ℝ) x‖ₑ) ∂volume := by
              refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
              simpa only [sub_add_cancel] using
                eNorm_add_le ((v_seq (ψ m) : E → ℝ) x - (v₀ : E → ℝ) x) ((v₀ : E → ℝ) x)
          _ = _ := lintegral_add_left' hm1 _
      have hlt_eps : ∫⁻ x in K, ‖(v_seq (ψ m) : E → ℝ) x‖ₑ ∂volume < ε / 2 :=
        htri_int.trans_lt (lt_tsub_iff_right.1 hm)
      rw [hv_eq (ψ m)] at hlt_eps
      dsimp [θ] at hlt_eps
      exact hfar (ψ m + K₁) hlt_eps.le
    have hw_align {m : ℕ} : ∀ {n : ℕ} (hmn : m ≤ n), w m = (st n).s.w ⟨m, by omega⟩ := by
      intro n hmn
      induction hmn with
      | refl => rfl
      | @step n hmn ih =>
        have hm_le : m ≤ n := hmn
        have hcast : (⟨m, by omega⟩ : Fin (n + 1 + 1)) =
            (⟨m, by omega⟩ : Fin (n + 1)).castSucc := rfl
        have hw_step : (st (n + 1)).s.w ⟨m, by omega⟩ =
            (st n).next.w ⟨m, by omega⟩ :=
          congrArg (fun b : BubbleStage N u (n + 1) ↦ b.w ⟨m, by omega⟩) (hst_succ n)
        rw [hw_step, hcast, (st n).hnext_w, ih]
    filter_upwards [eventually_ge_atTop M, hev_rem_small] with k hk hk_rem
    have hsk : Summable (fun n ↦ DotBV.scaleShift (j n k) (y n k) (w n)) :=
      Summable.of_norm
        (by simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using hsumm)
    have hsplit_r : r k =
        rem_M (idx M k) -
          ∑' n, DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M)) := by
      have hφ_eq : φ_diag k = (st M).s.φ (idx M k) := (hidx_φ hk).symm
      have hsum_eq : ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n) =
          ∑ l : Fin M,
            DotBV.scaleShift ((st M).s.j ⟨l.1, by omega⟩ (idx M k))
              ((st M).s.y ⟨l.1, by omega⟩ (idx M k))
              ((st M).s.w ⟨l.1, by omega⟩) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlk : l.1 ≤ M := by omega
        have halign := hframe_align hlk hk
        rw [halign.1, halign.2, hw_align hlk]
      dsimp [r, rem_M]
      rw [← hsk.sum_add_tsum_nat_add M, ← sub_sub, hφ_eq, hsum_eq]
    let tail_M : DotBV (volume : Measure E) :=
      ∑' n, DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))
    have htail_norm : ‖tail_M‖ ≤ δ := by
      have htail_s :
          Summable (fun n ↦ ‖DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))‖) := by
        simpa only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)] using
          (summable_nat_add_iff M).2 hsumm
      calc ‖tail_M‖
          ≤ ∑' n, ‖DotBV.scaleShift (j (n + M) k) (y (n + M) k) (w (n + M))‖ :=
            norm_tsum_le_tsum_norm htail_s
        _ = ∑' n, ‖w (n + M)‖ := by
            simp only [LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
        _ ≤ δ := htail_lt.le
    have htail_int :
        ∫⁻ x in K, ‖(DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ ∂volume ≤ ε / 2 := by
      calc ∫⁻ x in K, ‖(DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ ∂volume
          ≤ C_K * ENNReal.ofReal ‖DotBV.scaleShift (a k) (b k) tail_M‖ :=
            (setLIntegral_enorm_le_of_norm hN K _).trans_eq (mul_right_comm _ _ _)
        _ = C_K * ENNReal.ofReal ‖tail_M‖ := by
            rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift (a k) (b k))]
        _ ≤ (C_K + 1) * ENNReal.ofReal δ :=
            mul_le_mul' le_self_add (ENNReal.ofReal_le_ofReal htail_norm)
        _ ≤ ε / 2 := hδ_bound
    have hae_sub :
        (fun x ↦ ‖(DotBV.scaleShift (a k) (b k) (r k) : E → ℝ) x -
          ((0 : DotBV (volume : Measure E)) : E → ℝ) x‖ₑ) =ᵐ[volume.restrict K]
        fun x ↦ ‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x -
          (DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ := by
      filter_upwards [ae_restrict_of_ae (DotBV.coeFn_sub
          (DotBV.scaleShift (a k) (b k) (rem_M (idx M k)))
          (DotBV.scaleShift (a k) (b k) tail_M)),
        ae_restrict_of_ae (DotBV.coeFn_zero (μ := (volume : Measure E)))] with x hx h0
      have hmap : DotBV.scaleShift (a k) (b k) (r k) =
          DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) -
            DotBV.scaleShift (a k) (b k) tail_M := by
        rw [hsplit_r, map_sub]
      simp only [hmap, hx, h0, Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [lintegral_congr_ae hae_sub]
    have hm1 : AEMeasurable (fun x ↦
        ‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x‖ₑ)
        (volume.restrict K) :=
      ((DotBV.scaleShift (a k) (b k) (rem_M (idx M k))).locallyIntegrable
        ).aestronglyMeasurable.restrict.aemeasurable.eNorm
    calc ∫⁻ x in K, ‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x -
          (DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ ∂volume
        ≤ ∫⁻ x in K, (‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x‖ₑ +
            ‖(DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ) ∂volume := by
          refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
          simpa only [sub_eq_add_neg, eNorm_neg] using
            eNorm_add_le ((DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x)
              (-((DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x))
      _ = (∫⁻ x in K,
            ‖(DotBV.scaleShift (a k) (b k) (rem_M (idx M k)) : E → ℝ) x‖ₑ ∂volume) +
            ∫⁻ x in K, ‖(DotBV.scaleShift (a k) (b k) tail_M : E → ℝ) x‖ₑ ∂volume :=
          lintegral_add_left' hm1 _
      _ ≤ ε / 2 + ε / 2 := add_le_add hk_rem htail_int
      _ = ε := ENNReal.add_halves ε
  exact ⟨φ_diag, w, j, y, hφ_diag, h0_frame, horth_all, hweak_all, hsumm, hunif, htsum_le,
    htri_norm, fun q hq ↦ (isScaleShiftCocompact_def N q).1 (hcocompact q hq) r hvan_r⟩

/-- **Profile decomposition theorem in $\dot{BV}(\mathbb{R}^N)$ (`arXiv:2112.02327v1`, Section 2,
Theorem 2.4).** Every norm-bounded sequence `(u_k)` in $\dot{BV}(\mathbb{R}^N)$ ($N \ge 2$)
admits a subsequence `(u_{φ(k)})`, profiles `(w^{(n)})_{n ≥ 0}`, and pairwise asymptotically
orthogonal scaling-translation frames `(j^{(n)}_k, y^{(n)}_k)` with `j^{(0)}_k = 0`,
`y^{(0)}_k = 0` such that:
1. `(DotBV.scaleShift (j n k) (y n k)).symm (u (φ k)) ⇀ w n` weakly in $\dot{BV}(\mathbb{R}^N)$
   for every `n`,
2. $\sum_{n=0}^\infty \|w^{(n)}\|_{\dot{BV}} \le
   \liminf_{k \to \infty} \|u_{\varphi(k)}\|_{\dot{BV}}$ and the profile series converges
   uniformly in $\dot{BV}(\mathbb{R}^N)$,
3. the remainder $r_k = u_{\varphi(k)} - \sum_{n=0}^\infty g[j^{(n)}_k, y^{(n)}_k] w^{(n)}$
   satisfies
   $\|u_{\varphi(k)}\|_{\dot{BV}} \le \sum_{n=0}^\infty \|w^{(n)}\|_{\dot{BV}} + \|r_k\|_{\dot{BV}}$
   and $\|r_k\|_{L^{1^\ast, q}(\mathbb{R}^N)} \to 0$ as $k \to \infty$ for all
   $q \in (1, \infty]$. -/
theorem dotBV_profile_decomposition {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ)
      (w : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (j : ℕ → ℕ → ℤ)
      (y : ℕ → ℕ → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧
      (∀ k, j 0 k = 0 ∧ y 0 k = 0) ∧
      (∀ m n, m ≠ n → IsOrthogonalScaleShift N (j n) (j m) (y n) (y m)) ∧
      (∀ n, DotBV.TendstoWeak atTop
        (fun k ↦ (DotBV.scaleShift (j n k) (y n k)).symm (u (φ k))) (w n)) ∧
      Summable (fun n ↦ ‖w n‖) ∧
      TendstoUniformly
        (fun M k ↦ ∑ n ∈ Finset.range M, DotBV.scaleShift (j n k) (y n k) (w n))
        (fun k ↦ ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)) atTop ∧
      (∑' n, ‖w n‖ ≤ liminf (fun k ↦ ‖u (φ k)‖) atTop) ∧
      (∀ k, ‖u (φ k)‖ ≤ (∑' n, ‖w n‖) +
        ‖u (φ k) - ∑' n, DotBV.scaleShift (j n k) (y n k) (w n)‖) ∧
      (∀ q : ℝ≥0∞, 1 < q →
        Tendsto
          (fun k ↦ eLorentzNorm
            ((u (φ k) - ∑' n, DotBV.scaleShift (j n k) (y n k) (w n) :
              DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
              EuclideanSpace ℝ (Fin N) → ℝ)
            (dotBVSobolevExp N) q volume)
          atTop (𝓝 0)) :=
  dotBV_profile_decomposition_of_cocompact hN (fun _ hq ↦ dotBV_cocompact hN hq) hB

end ProfileDecomposition

end Papers.arxiv_2112_02327
