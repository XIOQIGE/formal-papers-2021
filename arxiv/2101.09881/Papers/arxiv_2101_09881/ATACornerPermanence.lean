module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.ATACornerApprox
public import Papers.arxiv_2101_09881.ATAMatrixPermanence

/-!
# Permanence of $\mathrm{ATA}\mathcal{P}$ under Hereditary Corners

Formalization of the nonzero projection corner and hereditary subalgebra permanence half of
Lemma 2.4 of `arXiv:2101.09881v1` (`\label{lem:2.6}`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».InATAClass.corner`: if $A \in \mathrm{ATA}\mathcal{P}$ and
  $p \in A$ is a nonzero $*$-projection, then $p A p \in \mathrm{ATA}\mathcal{P}$ whenever
  $\mathcal{P}$ is closed under unital hereditary $C^*$-subalgebras.
- `Papers.«arxiv-2101.09881».inATAClass_cstarMatrix_and_corner`: combined statement of Lemma 2.4
  for matrix algebras $\mathrm{M}_m(A)$ and nonzero projection corners $p A p$.
- `Papers.«arxiv-2101.09881».InATAClass.of_isHereditary_embedding`: permanence of
  $\mathrm{ATA}\mathcal{P}$ under any nonzero unital hereditary $C^*$-subalgebra embedding.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.4 (`\label{lem:2.6}`, lines 172--176): permanence of $\mathrm{ATA}\mathcal{P}$
  under $p A p$ and unital hereditary $C^*$-subalgebras.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section CornerPermanenceATA

private lemma exists_corner_beta_out_family
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hNontriv : Nontrivial A) {p : A} (hp : IsStarProjection p)
    {q : B} (hq : IsStarProjection q)
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ ≤ 1 / 1000000)
    (N₀ : ℕ) (f_n : ℕ → hp.corner) (u_n : ℕ → unitary A)
    (hη_lt : ∀ n, ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖ < δ)
    (hη_tendsto : Tendsto (fun n ↦ ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖) atTop (𝓝 0))
    (hf_proj : ∀ n, IsStarProjection (f_n n))
    (hf_βq_dist_exact : ∀ n,
      ‖(f_n n : A) - (u_n n : A) * β (n + N₀) q * star (u_n n : A)‖ ≤
        2 * ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖) :
    ∃ (β_out : ℕ → hq.corner →CP hp.corner) (γ_out : ℕ → hp.corner →CP hp.corner),
      (∀ n, β_out n 1 = f_n n) ∧
      (∀ n, γ_out n 1 = 1 - f_n n) ∧
      (∀ n, IsContractiveCP (β_out n)) ∧
      (∀ n, IsContractiveCP (γ_out n)) ∧
      (∀ n (z : hq.corner),
        (f_n n : A) * (β_out n z : A) * (f_n n : A) = (β_out n z : A)) ∧
      (∀ n (z : hp.corner), γ_out n z = (1 - f_n n) * z * (1 - f_n n)) ∧
      (∀ n (z : hq.corner),
        ‖(β_out n z : A) - (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖ ≤
          8 * δ * ‖z‖ + 16 * δ ^ 2 * ‖z‖ +
          (4 * δ * ‖z‖ +
            2 * ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖)) ∧
      (∀ z : hq.corner,
        Tendsto (fun n ↦ ‖(β_out n z : A) - (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖)
          atTop (𝓝 0)) := by
  let η_n (n : ℕ) : ℝ := ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖
  have hβq_sa (n : ℕ) : IsSelfAdjoint (β n q) := (map_nonneg (β n) hq.nonneg).isSelfAdjoint
  have hf_proj_A (n : ℕ) : IsStarProjection ((f_n n : hp.corner) : A) :=
    (hf_proj n).map (NonUnitalStarSubalgebraClass.subtype hp.corner)
  have hn1 (n : ℕ) : ‖(u_n n : A)‖ = 1 := CStarRing.norm_coe_unitary (u_n n)
  have hβ_corner_data (n : ℕ) :
      ∃ h_n : (hf_proj_A n).corner, IsSelfAdjoint h_n ∧
        h_n * ⟨(f_n n : A) * ((u_n n : A) * β (n + N₀) q * star (u_n n : A)) * (f_n n : A),
          (hf_proj_A n).mul_mem_corner _⟩ * h_n = 1 ∧
        ‖(h_n : A) - (f_n n : A)‖ ≤ 4 * η_n n := by
    let mid : A := (f_n n : A) * ((u_n n : A) * β (n + N₀) q * star (u_n n : A)) * (f_n n : A)
    have hmid_sa : IsSelfAdjoint mid := by
      dsimp [mid]; rw [IsSelfAdjoint, star_mul, star_mul, star_mul, star_mul, star_star,
        (hf_proj_A n).isSelfAdjoint.star_eq, (hβq_sa (n + N₀)).star_eq]
      noncomm_ring
    have hmid_dist : ‖mid - (f_n n : A)‖ ≤ 2 * η_n n := by
      have heq : mid - (f_n n : A) =
          (f_n n : A) * ((u_n n : A) * β (n + N₀) q * star (u_n n : A) - (f_n n : A)) *
            (f_n n : A) := by
        dsimp [mid]
        rw [mul_sub, sub_mul, mul_assoc (f_n n : A) (f_n n : A),
          (hf_proj_A n).isIdempotentElem.eq, (hf_proj_A n).isIdempotentElem.eq]
      rw [heq]
      have hsub1 : ‖(u_n n : A) * β (n + N₀) q * star (u_n n : A) - (f_n n : A)‖ ≤ 2 * η_n n := by
        rw [norm_sub_rev]; exact hf_βq_dist_exact n
      calc ‖(f_n n : A) * ((u_n n : A) * β (n + N₀) q * star (u_n n : A) - (f_n n : A)) *
            (f_n n : A)‖
          ≤ ‖(f_n n : A)‖ * ‖(u_n n : A) * β (n + N₀) q * star (u_n n : A) - (f_n n : A)‖ *
              ‖(f_n n : A)‖ := norm_mul₃_le
        _ ≤ 1 * (2 * η_n n) * 1 := by
            gcongr
            · exact (hf_proj_A n).norm_le
            · exact (hf_proj_A n).norm_le
        _ = 2 * η_n n := by ring
    obtain ⟨h_n, hh_sa, hmul, hnorm⟩ :=
      exists_near_proj_corner_invSqrt (hf_proj_A n) ((hf_proj_A n).mul_mem_corner _) hmid_sa
        (hmid_dist.trans_lt (by linarith [hη_lt n]))
    exact ⟨h_n, hh_sa, hmul, hnorm.trans (by linarith)⟩
  choose h_vec hh_sa hh_mul hh_dist_exact using hβ_corner_data
  let β_out (n : ℕ) : hq.corner →CP hp.corner :=
    cornerBetaMap hp hq (β (n + N₀)) (hf_proj_A n) (f_n n).2 (u_n n) (h_vec n) (hh_sa n)
  let γ_out (n : ℕ) : hp.corner →CP hp.corner :=
    cornerUnitProjCP hp ((hf_proj n).one_sub.map (NonUnitalStarSubalgebraClass.subtype hp.corner))
      (1 - f_n n).2
  have hβ_out_one (n : ℕ) : β_out n 1 = f_n n :=
    Subtype.ext ((congrArg Subtype.val (hh_mul n)).trans (hf_proj_A n).coe_one_corner)
  have hγ_out_one (n : ℕ) : γ_out n 1 = 1 - f_n n := by
    apply Subtype.ext
    change (p - (f_n n : A)) * p * (p - (f_n n : A)) = p - (f_n n : A)
    have hfpL : p * (f_n n : A) = (f_n n : A) := congrArg Subtype.val (one_mul (f_n n))
    have hfpR : (f_n n : A) * p = (f_n n : A) := congrArg Subtype.val (mul_one (f_n n))
    have hff : (f_n n : A) * (f_n n : A) = (f_n n : A) := (hf_proj_A n).isIdempotentElem.eq
    calc (p - (f_n n : A)) * p * (p - (f_n n : A))
        = (p * p - (f_n n : A) * p) * (p - (f_n n : A)) := by rw [sub_mul]
      _ = (p - (f_n n : A)) * (p - (f_n n : A)) := by rw [hp.isIdempotentElem.eq, hfpR]
      _ = p * p - p * (f_n n : A) - (f_n n : A) * p + (f_n n : A) * (f_n n : A) := by
          rw [mul_sub, sub_mul, sub_mul]; abel
      _ = p - (f_n n : A) := by rw [hp.isIdempotentElem.eq, hfpL, hfpR, hff]; abel
  have hβ_out_c (n : ℕ) : IsContractiveCP (β_out n) :=
    isContractiveCP_of_isStarProjection_map_one (hβ_out_one n ▸ hf_proj n)
  have hγ_out_c (n : ℕ) : IsContractiveCP (γ_out n) :=
    isContractiveCP_of_isStarProjection_map_one (hγ_out_one n ▸ (hf_proj n).one_sub)
  have hβ_fn_eq (n : ℕ) (z : hq.corner) :
      (f_n n : A) * (β_out n z : A) * (f_n n : A) = (β_out n z : A) := by
    have hh1 : (f_n n : A) * (h_vec n : A) = (h_vec n : A) :=
      congrArg Subtype.val (one_mul (h_vec n))
    have hh2 : (h_vec n : A) * (f_n n : A) = (h_vec n : A) :=
      congrArg Subtype.val (mul_one (h_vec n))
    change (f_n n : A) * ((h_vec n : A) *
        ((f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A)) *
        (h_vec n : A)) * (f_n n : A) =
      (h_vec n : A) *
        ((f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A)) *
        (h_vec n : A)
    calc (f_n n : A) * ((h_vec n : A) *
            ((f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A)) *
            (h_vec n : A)) * (f_n n : A)
        = ((f_n n : A) * (h_vec n : A)) *
            ((f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A)) *
            ((h_vec n : A) * (f_n n : A)) := by noncomm_ring
      _ = _ := by rw [hh1, hh2]
  have hβ_out_diff_exact (n : ℕ) (z : hq.corner) :
      ‖(β_out n z : A) - (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖ ≤
        8 * η_n n * ‖z‖ + 16 * (η_n n) ^ 2 * ‖z‖ +
        ‖(f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A) -
          (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖ := by
    let w : A := (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)
    have hw_norm : ‖w‖ ≤ ‖z‖ := by
      dsimp [w]
      calc ‖(u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖
          ≤ ‖(u_n n : A)‖ * ‖β (n + N₀) (z : B)‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
        _ = ‖β (n + N₀) (z : B)‖ := by rw [norm_star, hn1 n, one_mul, mul_one]
        _ ≤ ‖(z : B)‖ := hβc (n + N₀) (z : B)
    have h1 : ‖(h_vec n : A) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) -
        (f_n n : A) * w * (f_n n : A)‖ ≤ 8 * η_n n * ‖z‖ + 16 * (η_n n) ^ 2 * ‖z‖ := by
      have hf1 : (f_n n : A) * ((f_n n : A) * w * (f_n n : A)) = (f_n n : A) * w * (f_n n : A) := by
        calc (f_n n : A) * ((f_n n : A) * w * (f_n n : A))
            = ((f_n n : A) * (f_n n : A)) * w * (f_n n : A) := by noncomm_ring
          _ = (f_n n : A) * w * (f_n n : A) := by rw [(hf_proj_A n).isIdempotentElem.eq]
      have hf2 : ((f_n n : A) * w * (f_n n : A)) * (f_n n : A) = (f_n n : A) * w * (f_n n : A) := by
        calc ((f_n n : A) * w * (f_n n : A)) * (f_n n : A)
            = (f_n n : A) * w * ((f_n n : A) * (f_n n : A)) := by noncomm_ring
          _ = (f_n n : A) * w * (f_n n : A) := by rw [(hf_proj_A n).isIdempotentElem.eq]
      have hsplit : (h_vec n : A) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) -
          (f_n n : A) * w * (f_n n : A) =
          ((h_vec n : A) - (f_n n : A)) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) +
            ((f_n n : A) * w * (f_n n : A)) * ((h_vec n : A) - (f_n n : A)) := by
        calc (h_vec n : A) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) -
              (f_n n : A) * w * (f_n n : A)
            = ((h_vec n : A) - (f_n n : A)) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) +
              ((f_n n : A) * ((f_n n : A) * w * (f_n n : A))) * ((h_vec n : A) - (f_n n : A)) +
              ((f_n n : A) * ((f_n n : A) * w * (f_n n : A)) * (f_n n : A) -
                (f_n n : A) * w * (f_n n : A)) := by noncomm_ring
          _ = _ := by rw [hf1, hf2, sub_self, add_zero]
      have hfwf_norm : ‖(f_n n : A) * w * (f_n n : A)‖ ≤ ‖z‖ := norm_mul₃_le.trans (by
        calc ‖(f_n n : A)‖ * ‖w‖ * ‖(f_n n : A)‖ ≤ 1 * ‖z‖ * 1 := by
              gcongr
              · exact (hf_proj_A n).norm_le
              · exact (hf_proj_A n).norm_le
          _ = ‖z‖ := by ring)
      have hh_norm : ‖(h_vec n : A)‖ ≤ 1 + 4 * η_n n := by
        calc ‖(h_vec n : A)‖ = ‖((h_vec n : A) - (f_n n : A)) + (f_n n : A)‖ := by congr 1; abel
          _ ≤ ‖(h_vec n : A) - (f_n n : A)‖ + ‖(f_n n : A)‖ := norm_add_le _ _
          _ ≤ 4 * η_n n + 1 := add_le_add (hh_dist_exact n) (hf_proj_A n).norm_le
          _ = 1 + 4 * η_n n := by ring
      rw [hsplit]
      calc ‖((h_vec n : A) - (f_n n : A)) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) +
              ((f_n n : A) * w * (f_n n : A)) * ((h_vec n : A) - (f_n n : A))‖
          ≤ ‖(h_vec n : A) - (f_n n : A)‖ * ‖(f_n n : A) * w * (f_n n : A)‖ * ‖(h_vec n : A)‖ +
              ‖(f_n n : A) * w * (f_n n : A)‖ * ‖(h_vec n : A) - (f_n n : A)‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ (4 * η_n n) * ‖z‖ * (1 + 4 * η_n n) + ‖z‖ * (4 * η_n n) := by
            gcongr
            · exact hh_dist_exact n
            · exact hh_dist_exact n
        _ = 8 * η_n n * ‖z‖ + 16 * (η_n n) ^ 2 * ‖z‖ := by ring
    have hsplit_all : (β_out n z : A) - w =
        ((h_vec n : A) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) -
          (f_n n : A) * w * (f_n n : A)) +
        ((f_n n : A) * w * (f_n n : A) - w) := by
      change (h_vec n : A) * ((f_n n : A) * w * (f_n n : A)) * (h_vec n : A) - w = _; abel
    rw [hsplit_all]
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have hfwf_sub_w_exact (n : ℕ) (z : hq.corner) :
      ‖(f_n n : A) * ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) * (f_n n : A) -
        (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖ ≤
        4 * η_n n * ‖z‖ +
          2 * ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖ := by
    let w : A := (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)
    let w0 : A := ((u_n n : A) * β (n + N₀) q * star (u_n n : A)) * w *
      ((u_n n : A) * β (n + N₀) q * star (u_n n : A))
    have hmid_diff : ‖w - w0‖ =
        ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖ := by
      have hw0_eq : w0 = (u_n n : A) * (β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q) *
          star (u_n n : A) := by
        dsimp [w0, w]
        have hu1 : star (u_n n : A) * (u_n n : A) = 1 := (u_n n).2.1
        calc ((u_n n : A) * β (n + N₀) q * star (u_n n : A)) *
              ((u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)) *
              ((u_n n : A) * β (n + N₀) q * star (u_n n : A))
            = (u_n n : A) * β (n + N₀) q * (star (u_n n : A) * (u_n n : A)) *
                β (n + N₀) (z : B) * (star (u_n n : A) * (u_n n : A)) *
                β (n + N₀) q * star (u_n n : A) := by noncomm_ring
          _ = (u_n n : A) * (β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q) *
                star (u_n n : A) := by rw [hu1]; noncomm_ring
      have heq : w - w0 = (u_n n : A) *
          (β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q) *
          star (u_n n : A) := by
        rw [hw0_eq]; dsimp [w]; noncomm_ring
      rw [heq]
      have hn1' := hn1 n
      let mid : A := β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q
      change ‖(u_n n : A) * mid * star (u_n n : A)‖ = ‖mid‖
      refine le_antisymm ?_ ?_
      · calc ‖(u_n n : A) * mid * star (u_n n : A)‖
            ≤ ‖(u_n n : A)‖ * ‖mid‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
          _ = ‖mid‖ := by rw [norm_star, hn1', one_mul, mul_one]
      · calc ‖mid‖
            = ‖star (u_n n : A) * ((u_n n : A) * mid * star (u_n n : A)) * (u_n n : A)‖ := by
              have hu1 : star (u_n n : A) * (u_n n : A) = 1 := (u_n n).2.1
              congr 1
              calc mid = (star (u_n n : A) * (u_n n : A)) * mid *
                      (star (u_n n : A) * (u_n n : A)) := by rw [hu1, one_mul, mul_one]
                _ = star (u_n n : A) * ((u_n n : A) * mid * star (u_n n : A)) * (u_n n : A) := by
                    noncomm_ring
          _ ≤ ‖star (u_n n : A)‖ * ‖(u_n n : A) * mid * star (u_n n : A)‖ * ‖(u_n n : A)‖ :=
              norm_mul₃_le
          _ = ‖(u_n n : A) * mid * star (u_n n : A)‖ := by rw [norm_star, hn1', one_mul, mul_one]
    have hw_norm : ‖w‖ ≤ ‖z‖ := by
      calc ‖w‖ ≤ ‖(u_n n : A)‖ * ‖β (n + N₀) (z : B)‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
        _ ≤ ‖(z : B)‖ := by rw [norm_star, hn1 n, one_mul, mul_one]; exact hβc (n + N₀) (z : B)
    have hf_w0 : ‖(f_n n : A) * w0 * (f_n n : A) - w0‖ ≤ 4 * η_n n * ‖z‖ := by
      let qn : A := (u_n n : A) * β (n + N₀) q * star (u_n n : A)
      have hqn_norm : ‖qn‖ ≤ 1 := by
        calc ‖qn‖ ≤ ‖(u_n n : A)‖ * ‖β (n + N₀) q‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
          _ ≤ 1 := by
              rw [norm_star, hn1 n, one_mul, mul_one]
              exact (hβc (n + N₀) q).trans hq.norm_le
      have hfq : ‖(f_n n : A) * qn - qn‖ ≤ 2 * η_n n := by
        have heq' : (f_n n : A) * qn - qn = (1 - (f_n n : A)) * ((f_n n : A) - qn) := by
          calc (f_n n : A) * qn - qn
              = (1 - (f_n n : A)) * ((f_n n : A) - qn) +
                  ((f_n n : A) * (f_n n : A) - (f_n n : A)) := by noncomm_ring
            _ = (1 - (f_n n : A)) * ((f_n n : A) - qn) := by
                rw [(hf_proj_A n).isIdempotentElem.eq, sub_self, add_zero]
        rw [heq']
        calc ‖(1 - (f_n n : A)) * ((f_n n : A) - qn)‖
            ≤ ‖1 - (f_n n : A)‖ * ‖(f_n n : A) - qn‖ := norm_mul_le _ _
          _ ≤ 1 * (2 * η_n n) := by
              gcongr
              · exact (hf_proj_A n).one_sub.norm_le
              · exact hf_βq_dist_exact n
          _ = 2 * η_n n := by ring
      have hqf : ‖qn * (f_n n : A) - qn‖ ≤ 2 * η_n n := by
        have heq' : qn * (f_n n : A) - qn = ((f_n n : A) - qn) * (1 - (f_n n : A)) := by
          calc qn * (f_n n : A) - qn
              = ((f_n n : A) - qn) * (1 - (f_n n : A)) +
                  ((f_n n : A) * (f_n n : A) - (f_n n : A)) := by noncomm_ring
            _ = ((f_n n : A) - qn) * (1 - (f_n n : A)) := by
                rw [(hf_proj_A n).isIdempotentElem.eq, sub_self, add_zero]
        rw [heq']
        calc ‖((f_n n : A) - qn) * (1 - (f_n n : A))‖
            ≤ ‖(f_n n : A) - qn‖ * ‖1 - (f_n n : A)‖ := norm_mul_le _ _
          _ ≤ (2 * η_n n) * 1 := by
              gcongr
              · exact hf_βq_dist_exact n
              · exact (hf_proj_A n).one_sub.norm_le
          _ = 2 * η_n n := by ring
      have hsplit0 : (f_n n : A) * (qn * w * qn) * (f_n n : A) - qn * w * qn =
          ((f_n n : A) * qn - qn) * w * (qn * (f_n n : A)) +
            qn * w * (qn * (f_n n : A) - qn) := by noncomm_ring
      change ‖(f_n n : A) * (qn * w * qn) * (f_n n : A) - qn * w * qn‖ ≤ _
      rw [hsplit0]
      calc ‖((f_n n : A) * qn - qn) * w * (qn * (f_n n : A)) +
              qn * w * (qn * (f_n n : A) - qn)‖
          ≤ ‖(f_n n : A) * qn - qn‖ * ‖w‖ * ‖qn * (f_n n : A)‖ +
              ‖qn‖ * ‖w‖ * ‖qn * (f_n n : A) - qn‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le norm_mul₃_le)
        _ ≤ (2 * η_n n) * ‖z‖ * (1 * 1) + 1 * ‖z‖ * (2 * η_n n) := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul hqn_norm (hf_proj_A n).norm_le
              (norm_nonneg _) zero_le_one)
        _ = 4 * η_n n * ‖z‖ := by ring
    have hsplit_fw : (f_n n : A) * w * (f_n n : A) - w =
        (f_n n : A) * (w - w0) * (f_n n : A) + ((f_n n : A) * w0 * (f_n n : A) - w0) +
        (w0 - w) := by noncomm_ring
    rw [hsplit_fw]
    calc ‖(f_n n : A) * (w - w0) * (f_n n : A) + ((f_n n : A) * w0 * (f_n n : A) - w0) +
            (w0 - w)‖
        ≤ ‖(f_n n : A)‖ * ‖w - w0‖ * ‖(f_n n : A)‖ +
            ‖(f_n n : A) * w0 * (f_n n : A) - w0‖ + ‖w0 - w‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add norm_mul₃_le le_rfl)) le_rfl)
      _ ≤ 1 * ‖w - w0‖ * 1 + 4 * η_n n * ‖z‖ + ‖w - w0‖ := by
          gcongr
          · exact (hf_proj_A n).norm_le
          · exact (hf_proj_A n).norm_le
          · rw [norm_sub_rev]
      _ = 4 * η_n n * ‖z‖ + 2 * ‖w - w0‖ := by ring
      _ = 4 * η_n n * ‖z‖ +
          2 * ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖ := by
          rw [hmid_diff]
  refine ⟨β_out, γ_out, hβ_out_one, hγ_out_one, hβ_out_c, hγ_out_c, hβ_fn_eq,
    fun _ _ ↦ Subtype.ext rfl, fun n z ↦ ?_, fun z ↦ ?_⟩
  · have h1 : η_n n ≤ δ := (hη_lt n).le
    have h2 : (η_n n) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact (hβ_out_diff_exact n z).trans
      ((add_le_add le_rfl (hfwf_sub_w_exact n z)).trans (by gcongr))
  · have hq_id : q * (z : B) * q = (z : B) := z.2
    have hL : Tendsto (fun n ↦ ‖β (n + N₀) (q * (z : B)) - β (n + N₀) q * β (n + N₀) (z : B)‖)
        atTop (𝓝 0) := (hβmul q (z : B)).comp (tendsto_add_atTop_nat N₀)
    have hR : Tendsto (fun n ↦ ‖β (n + N₀) ((q * (z : B)) * q) -
        β (n + N₀) (q * (z : B)) * β (n + N₀) q‖) atTop (𝓝 0) :=
      (hβmul (q * (z : B)) q).comp (tendsto_add_atTop_nat N₀)
    have h_mid : Tendsto (fun n ↦ ‖β (n + N₀) (z : B) -
        β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hR.add hL)
      have hsplit : β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q =
          (β (n + N₀) ((q * (z : B)) * q) - β (n + N₀) (q * (z : B)) * β (n + N₀) q) +
          (β (n + N₀) (q * (z : B)) - β (n + N₀) q * β (n + N₀) (z : B)) * β (n + N₀) q := by
        rw [hq_id]; noncomm_ring
      rw [hsplit]
      calc ‖(β (n + N₀) ((q * (z : B)) * q) - β (n + N₀) (q * (z : B)) * β (n + N₀) q) +
              (β (n + N₀) (q * (z : B)) - β (n + N₀) q * β (n + N₀) (z : B)) * β (n + N₀) q‖
          ≤ ‖β (n + N₀) ((q * (z : B)) * q) - β (n + N₀) (q * (z : B)) * β (n + N₀) q‖ +
              ‖β (n + N₀) (q * (z : B)) - β (n + N₀) q * β (n + N₀) (z : B)‖ * ‖β (n + N₀) q‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _)
            ((hβc (n + N₀) q).trans hq.norm_le))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      (hβ_out_diff_exact n z).trans (add_le_add le_rfl (hfwf_sub_w_exact n z))) ?_
    have hη_sq : Tendsto (fun n ↦ η_n n ^ 2) atTop (𝓝 0) := by
      simpa using hη_tendsto.pow 2
    have hsum : Tendsto (fun n ↦ 8 * η_n n * ‖z‖ + 16 * (η_n n) ^ 2 * ‖z‖ +
        (4 * η_n n * ‖z‖ +
          2 * ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖))
        atTop (𝓝 (8 * 0 * ‖z‖ + 16 * 0 * ‖z‖ + (4 * 0 * ‖z‖ + 2 * 0))) :=
      (((hη_tendsto.const_mul 8).mul_const ‖z‖).add
        ((hη_sq.const_mul 16).mul_const ‖z‖)).add
        (((hη_tendsto.const_mul 4).mul_const ‖z‖).add (h_mid.const_mul 2))
    simpa using hsum

private lemma corner_rem_norm_lt
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : A} (hp : IsStarProjection p) {q : B} (hq : IsStarProjection q)
    (β : ℕ → B →CP A) (γ : ℕ → A →CP A) (hγc : ∀ n, IsContractiveCP (γ n))
    (horth : ∀ n (x : A) (y : B), γ n x * β n y = 0 ∧ β n y * γ n x = 0)
    (α : A →CP B) (α_in : hp.corner →CP hq.corner)
    (β_out : ℕ → hq.corner →CP hp.corner) (γ_out : ℕ → hp.corner →CP hp.corner)
    {ε M δ : ℝ} (hε : 0 < ε) (hM1 : 1 ≤ M) (hδ_pos : 0 < δ) (hδ_lt : δ ≤ 1 / 1000000)
    (hδ_le_ε2 : δ ≤ ε ^ 2 / (10000000 * M ^ 2)) (hMδ : M * δ ≤ ε / 2000)
    (_hM2δ : M ^ 2 * δ ≤ ε / 2000)
    (N₀ : ℕ) (f_n : ℕ → hp.corner) (u_n : ℕ → unitary A)
    (hf_proj : ∀ n, IsStarProjection (f_n n))
    (hu_dist : ∀ n, ‖(u_n n : A) - 1‖ ≤ 28 * Real.sqrt (3 * δ) + 56 * δ)
    (hfn_βq_dist : ∀ n, ‖(f_n n : A) - β (n + N₀) q‖ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ)
    (hβ_fn_eq : ∀ n (z : hq.corner), (f_n n : A) * (β_out n z : A) * (f_n n : A) = (β_out n z : A))
    (hγ_out_apply : ∀ n (z : hp.corner),
      (γ_out n z : A) = ((1 - f_n n : hp.corner) : A) * (z : A) * ((1 - f_n n : hp.corner) : A))
    (hβ_out_diff : ∀ n (z : hq.corner),
      ‖(β_out n z : A) - (u_n n : A) * β (n + N₀) (z : B) * star (u_n n : A)‖ ≤
        8 * δ * ‖z‖ + 16 * δ ^ 2 * ‖z‖ +
        (4 * δ * ‖z‖ +
          2 * ‖β (n + N₀) (z : B) - β (n + N₀) q * β (n + N₀) (z : B) * β (n + N₀) q‖))
    (hα_in_c : IsContractiveCP α_in) (hβc : ∀ n, IsContractiveCP (β n))
    (hn1 : ∀ n, ‖(u_n n : A)‖ = 1)
    {x : hp.corner} (hMx : ‖x‖ ≤ M)
    (hα_in_approx : ‖(α_in x : B) - α (x : A)‖ ≤ 15 * M * δ)
    (hrem_x : ∀ n, ‖(x : A) - γ (n + N₀) (x : A) - β (n + N₀) (α (x : A))‖ < δ)
    (hev_qaxq : ∀ n, ‖β (n + N₀) (α_in x : B) -
      β (n + N₀) q * β (n + N₀) (α_in x : B) * β (n + N₀) q‖ < δ)
    (n : ℕ) :
    ‖x - γ_out n x - β_out n (α_in x)‖ < ε := by
  have hf_proj_A : IsStarProjection ((f_n n : hp.corner) : A) :=
    (hf_proj n).map (NonUnitalStarSubalgebraClass.subtype hp.corner)
  have h1 : ‖(β_out n (α_in x) : A) - β (n + N₀) (α (x : A))‖ ≤
      8 * δ * M + 16 * δ ^ 2 * M + (4 * δ * M + 2 * δ) +
      (56 * Real.sqrt (3 * δ) + 112 * δ) * M + 15 * M * δ := by
    have ha1 := hβ_out_diff n (α_in x)
    have ha3 : ‖(α_in x : B)‖ ≤ M := (hα_in_c x).trans hMx
    have ha4 := hev_qaxq n
    have ha5 : ‖(u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A) -
        β (n + N₀) (α_in x : B)‖ ≤ (56 * Real.sqrt (3 * δ) + 112 * δ) * M := by
      have heq2 : (u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A) -
          β (n + N₀) (α_in x : B) =
          ((u_n n : A) - 1) * β (n + N₀) (α_in x : B) * star (u_n n : A) +
            β (n + N₀) (α_in x : B) * (star (u_n n : A) - 1) := by noncomm_ring
      have hbn : ‖β (n + N₀) (α_in x : B)‖ ≤ M := (hβc (n + N₀) (α_in x : B)).trans ha3
      rw [heq2]
      calc ‖((u_n n : A) - 1) * β (n + N₀) (α_in x : B) * star (u_n n : A) +
              β (n + N₀) (α_in x : B) * (star (u_n n : A) - 1)‖
          ≤ ‖(u_n n : A) - 1‖ * ‖β (n + N₀) (α_in x : B)‖ * ‖star (u_n n : A)‖ +
              ‖β (n + N₀) (α_in x : B)‖ * ‖star (u_n n : A) - 1‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ (28 * Real.sqrt (3 * δ) + 56 * δ) * M * 1 +
              M * (28 * Real.sqrt (3 * δ) + 56 * δ) := by
            gcongr
            · exact hu_dist n
            · rw [norm_star, hn1 n]
            · rw [← star_one (R := A), ← star_sub, norm_star]; exact hu_dist n
        _ = (56 * Real.sqrt (3 * δ) + 112 * δ) * M := by ring
    have ha6 : ‖β (n + N₀) (α_in x : B) - β (n + N₀) (α (x : A))‖ ≤ 15 * M * δ := by
      rw [← map_sub]; exact (hβc (n + N₀) _).trans hα_in_approx
    have hsplit : (β_out n (α_in x) : A) - β (n + N₀) (α (x : A)) =
        ((β_out n (α_in x) : A) - (u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A)) +
        ((u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A) - β (n + N₀) (α_in x : B)) +
        (β (n + N₀) (α_in x : B) - β (n + N₀) (α (x : A))) := by abel
    rw [hsplit]
    have hαxM : ‖α_in x‖ ≤ M := ha3
    have hb1 : 8 * δ * ‖α_in x‖ ≤ 8 * δ * M := by gcongr
    have hb2 : 16 * δ ^ 2 * ‖α_in x‖ ≤ 16 * δ ^ 2 * M := by gcongr
    have hb3 : 4 * δ * ‖α_in x‖ ≤ 4 * δ * M := by gcongr
    calc _ ≤ ‖(β_out n (α_in x) : A) -
            (u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A)‖ +
            ‖(u_n n : A) * β (n + N₀) (α_in x : B) * star (u_n n : A) -
              β (n + N₀) (α_in x : B)‖ +
            ‖β (n + N₀) (α_in x : B) - β (n + N₀) (α (x : A))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  let E : ℝ := (8 * δ * M + 16 * δ ^ 2 * M + (4 * δ * M + 2 * δ) +
      (56 * Real.sqrt (3 * δ) + 112 * δ) * M + 15 * M * δ) + δ
  have hβ_x_approx : ‖(β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))‖ < E := by
    have hsplit : (β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A)) =
        ((β_out n (α_in x) : A) - β (n + N₀) (α (x : A))) -
        ((x : A) - γ (n + N₀) (x : A) - β (n + N₀) (α (x : A))) := by abel
    rw [hsplit]; exact (norm_sub_le _ _).trans_lt (by have := hrem_x n; dsimp [E]; linarith)
  have hγx_norm : ‖γ (n + N₀) (x : A)‖ ≤ M := (hγc (n + N₀) (x : A)).trans hMx
  have hfn_γx : ‖(f_n n : A) * γ (n + N₀) (x : A)‖ ≤ (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by
    have h0 : β (n + N₀) q * γ (n + N₀) (x : A) = 0 := (horth (n + N₀) (x : A) q).2
    have heq : (f_n n : A) * γ (n + N₀) (x : A) =
        ((f_n n : A) - β (n + N₀) q) * γ (n + N₀) (x : A) := by rw [sub_mul, h0, sub_zero]
    rw [heq]
    calc ‖((f_n n : A) - β (n + N₀) q) * γ (n + N₀) (x : A)‖
        ≤ ‖(f_n n : A) - β (n + N₀) q‖ * ‖γ (n + N₀) (x : A)‖ := norm_mul_le _ _
      _ ≤ (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by gcongr; exact hfn_βq_dist n
  have hγx_fn : ‖γ (n + N₀) (x : A) * (f_n n : A)‖ ≤ (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by
    have h0 : γ (n + N₀) (x : A) * β (n + N₀) q = 0 := (horth (n + N₀) (x : A) q).1
    have heq : γ (n + N₀) (x : A) * (f_n n : A) =
        γ (n + N₀) (x : A) * ((f_n n : A) - β (n + N₀) q) := by rw [mul_sub, h0, sub_zero]
    rw [heq]
    calc ‖γ (n + N₀) (x : A) * ((f_n n : A) - β (n + N₀) q)‖
        ≤ ‖γ (n + N₀) (x : A)‖ * ‖(f_n n : A) - β (n + N₀) q‖ := norm_mul_le _ _
      _ ≤ M * (56 * Real.sqrt (3 * δ) + 114 * δ) := by gcongr; exact hfn_βq_dist n
      _ = (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by ring
  have hfn_x_fn : ‖(β_out n (α_in x) : A) - (f_n n : A) * (x : A) * (f_n n : A)‖ <
      E + (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by
    have heq : (β_out n (α_in x) : A) - (f_n n : A) * (x : A) * (f_n n : A) =
        (f_n n : A) * ((β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))) * (f_n n : A) -
          (f_n n : A) * γ (n + N₀) (x : A) * (f_n n : A) := by
      calc (β_out n (α_in x) : A) - (f_n n : A) * (x : A) * (f_n n : A)
          = (f_n n : A) * (β_out n (α_in x) : A) * (f_n n : A) -
              (f_n n : A) * (x : A) * (f_n n : A) := by rw [hβ_fn_eq n (α_in x)]
        _ = (f_n n : A) * ((β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))) * (f_n n : A) -
              (f_n n : A) * γ (n + N₀) (x : A) * (f_n n : A) := by noncomm_ring
    rw [heq]
    have hstep1 : ‖(f_n n : A) * ((β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))) *
        (f_n n : A) - (f_n n : A) * γ (n + N₀) (x : A) * (f_n n : A)‖ ≤
        1 * ‖(β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))‖ * 1 +
          ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) * 1 := by
      calc _ ≤ ‖(f_n n : A)‖ * ‖(β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))‖ *
              ‖(f_n n : A)‖ + ‖(f_n n : A) * γ (n + N₀) (x : A)‖ * ‖(f_n n : A)‖ :=
            (norm_sub_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ 1 * ‖(β_out n (α_in x) : A) - ((x : A) - γ (n + N₀) (x : A))‖ * 1 +
              ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) * 1 := by
            gcongr
            · exact hf_proj_A.norm_le
            · exact hf_proj_A.norm_le
            · exact hf_proj_A.norm_le
    linarith
  let r : A := (1 - f_n n : hp.corner)
  have hr_norm : ‖r‖ ≤ 1 :=
    ((hf_proj n).one_sub.map (NonUnitalStarSubalgebraClass.subtype hp.corner)).norm_le
  have hfr : (f_n n : A) * r = 0 := congrArg Subtype.val (hf_proj n).mul_one_sub_self
  have hrf : r * (f_n n : A) = 0 := congrArg Subtype.val (hf_proj n).one_sub_mul_self
  have hfn_x_r : ‖(f_n n : A) * (x : A) * r‖ < E + (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by
    have hβr : (f_n n : A) * (β_out n (α_in x) : A) * r = 0 := by
      have h1 := hβ_fn_eq n (α_in x)
      calc (f_n n : A) * (β_out n (α_in x) : A) * r
          = (f_n n : A) * ((f_n n : A) * (β_out n (α_in x) : A) * (f_n n : A)) * r := by rw [h1]
        _ = ((f_n n : A) * (f_n n : A) * (β_out n (α_in x) : A)) * ((f_n n : A) * r) := by
            noncomm_ring
        _ = 0 := by rw [hfr, mul_zero]
    have heq : (f_n n : A) * (x : A) * r =
        (f_n n : A) * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * r +
          (f_n n : A) * γ (n + N₀) (x : A) * r := by
      calc (f_n n : A) * (x : A) * r
          = (f_n n : A) * (x : A) * r - (f_n n : A) * (β_out n (α_in x) : A) * r := by
            rw [hβr, sub_zero]
        _ = (f_n n : A) * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * r +
              (f_n n : A) * γ (n + N₀) (x : A) * r := by noncomm_ring
    rw [heq]
    have hstep1 : ‖(f_n n : A) * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * r +
        (f_n n : A) * γ (n + N₀) (x : A) * r‖ ≤
        1 * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * 1 +
          ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) * 1 := by
      calc _ ≤ ‖(f_n n : A)‖ * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * ‖r‖ +
              ‖(f_n n : A) * γ (n + N₀) (x : A)‖ * ‖r‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ 1 * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * 1 +
              ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) * 1 := by
            gcongr
            exact hf_proj_A.norm_le
    rw [norm_sub_rev] at hstep1; linarith
  have hr_x_fn : ‖r * (x : A) * (f_n n : A)‖ < E + (56 * Real.sqrt (3 * δ) + 114 * δ) * M := by
    have hrβ : r * (β_out n (α_in x) : A) * (f_n n : A) = 0 := by
      have h1 := hβ_fn_eq n (α_in x)
      calc r * (β_out n (α_in x) : A) * (f_n n : A)
          = r * ((f_n n : A) * (β_out n (α_in x) : A) * (f_n n : A)) * (f_n n : A) := by rw [h1]
        _ = (r * (f_n n : A)) * ((β_out n (α_in x) : A) * (f_n n : A) * (f_n n : A)) := by
            noncomm_ring
        _ = 0 := by rw [hrf, zero_mul]
    have heq : r * (x : A) * (f_n n : A) =
        r * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * (f_n n : A) +
          r * γ (n + N₀) (x : A) * (f_n n : A) := by
      calc r * (x : A) * (f_n n : A)
          = r * (x : A) * (f_n n : A) - r * (β_out n (α_in x) : A) * (f_n n : A) := by
            rw [hrβ, sub_zero]
        _ = r * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * (f_n n : A) +
              r * γ (n + N₀) (x : A) * (f_n n : A) := by noncomm_ring
    rw [heq]
    have hstep1 : ‖r * ((x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)) * (f_n n : A) +
        r * γ (n + N₀) (x : A) * (f_n n : A)‖ ≤
        1 * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * 1 +
          1 * ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) := by
      calc _ ≤ ‖r‖ * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * ‖(f_n n : A)‖ +
              ‖r‖ * ‖γ (n + N₀) (x : A) * (f_n n : A)‖ :=
            (norm_add_le _ _).trans
              (add_le_add norm_mul₃_le (by rw [mul_assoc]; exact norm_mul_le _ _))
        _ ≤ 1 * ‖(x : A) - γ (n + N₀) (x : A) - (β_out n (α_in x) : A)‖ * 1 +
              1 * ((56 * Real.sqrt (3 * δ) + 114 * δ) * M) := by
            gcongr
            exact hf_proj_A.norm_le
    rw [norm_sub_rev] at hstep1; linarith
  have hdecomp : ((x - γ_out n x - β_out n (α_in x) : hp.corner) : A) =
      ((f_n n : A) * (x : A) * (f_n n : A) - (β_out n (α_in x) : A)) +
      (f_n n : A) * (x : A) * r + r * (x : A) * (f_n n : A) := by
    have hxp : p = (f_n n : A) + r := by change p = (f_n n : A) + (p - (f_n n : A)); abel
    have hpxp_eq : (x : A) = ((f_n n : A) + r) * (x : A) * ((f_n n : A) + r) := by
      rw [← hxp]; exact x.2.symm
    have hrxr : (γ_out n x : A) = r * (x : A) * r := hγ_out_apply n x
    change (x : A) - (γ_out n x : A) - (β_out n (α_in x) : A) = _
    rw [hrxr]; nth_rw 1 [hpxp_eq]
    noncomm_ring
  change ‖((x - γ_out n x - β_out n (α_in x) : hp.corner) : A)‖ < ε
  rw [hdecomp]
  have hsum_bd : 3 * (E + (56 * Real.sqrt (3 * δ) + 114 * δ) * M) < ε := by
    have hsqrt_lt : Real.sqrt (3 * δ) ≤ ε / (1800 * M) := by
      have h3d : 3 * δ ≤ (ε / (1800 * M)) ^ 2 := by
        have : 3 * (ε ^ 2 / (10000000 * M ^ 2)) ≤ (ε / (1800 * M)) ^ 2 := by
          have hM0 : M ≠ 0 := by positivity
          rw [div_pow, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ε, sq_nonneg M]
        exact (mul_le_mul_of_nonneg_left hδ_le_ε2 zero_le_three).trans this
      calc Real.sqrt (3 * δ) ≤ Real.sqrt ((ε / (1800 * M)) ^ 2) := Real.sqrt_le_sqrt h3d
        _ = ε / (1800 * M) := Real.sqrt_sq (by positivity)
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    have hδ_le : δ ≤ ε / 2000 := by nlinarith
    have hδ2_le : δ ^ 2 ≤ δ := by nlinarith [hδ_pos.le]
    have hMδ2 : M * δ ^ 2 ≤ ε / 2000 := by
      calc M * δ ^ 2 ≤ M * δ := by gcongr
        _ ≤ ε / 2000 := hMδ
    have hMs : Real.sqrt (3 * δ) * M ≤ ε / 1800 := by
      calc Real.sqrt (3 * δ) * M ≤ (ε / (1800 * M)) * M := by gcongr
        _ = ε / 1800 := by field_simp [show (M : ℝ) ≠ 0 by positivity]
    dsimp [E]
    nlinarith
  calc ‖((f_n n : A) * (x : A) * (f_n n : A) - (β_out n (α_in x) : A)) +
          (f_n n : A) * (x : A) * r + r * (x : A) * (f_n n : A)‖
      ≤ ‖(f_n n : A) * (x : A) * (f_n n : A) - (β_out n (α_in x) : A)‖ +
          ‖(f_n n : A) * (x : A) * r‖ + ‖r * (x : A) * (f_n n : A)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖(β_out n (α_in x) : A) - (f_n n : A) * (x : A) * (f_n n : A)‖ +
          ‖(f_n n : A) * (x : A) * r‖ + ‖r * (x : A) * (f_n n : A)‖ := by rw [norm_sub_rev]
    _ < _ := by linarith

/-- Permanence of $\mathrm{ATA}\mathcal{P}$ under passing to a nonzero projection corner $p A p$,
assuming $\mathcal{P}$ is closed under unital hereditary $C^*$-subalgebras. -/
theorem InATAClass.corner
    {P : CStarProperty.{u}}
    (hP_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P B → P D)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) (hA : InATAClass P A) :
    InATAClass P hp.corner := by
  classical
  have hS_A : CStarAlgebra.IsSimpleCStarAlgebra A := hA.1
  have hS_p : CStarAlgebra.IsSimpleCStarAlgebra hp.corner :=
    isSimpleCStarAlgebra_corner hp hp0 hS_A
  refine ⟨hS_p, fun ε hε F a ha ha0 ↦ ?_⟩
  let M : ℝ := F.fold max 1 fun x ↦ ‖x‖
  have hM1 : 1 ≤ M := by
    have : ∀ s : Finset hp.corner, 1 ≤ s.fold max 1 fun x ↦ ‖x‖ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert _ _ h ih => rw [Finset.fold_insert h]; exact le_max_of_le_right ih
    exact this F
  have hM_mem : ∀ x ∈ F, ‖x‖ ≤ M := fun x hx ↦ by
    have : ∀ s : Finset hp.corner, ∀ x ∈ s, ‖x‖ ≤ s.fold max 1 fun x ↦ ‖x‖ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
      | insert a s h ih =>
        intro x hx; rw [Finset.fold_insert h]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih x hxs)
    exact this F x hx
  let δ : ℝ := min (1 / 1000000) (min (ε / (2000 * M ^ 2)) (ε ^ 2 / (10000000 * M ^ 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_lt : δ ≤ 1 / 1000000 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / (2000 * M ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_ε2 : δ ≤ ε ^ 2 / (10000000 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
  have hM2δ : M ^ 2 * δ ≤ ε / 2000 := by
    calc M ^ 2 * δ ≤ M ^ 2 * (ε / (2000 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left hδ_le_ε (by positivity)
      _ = ε / 2000 := by field_simp [show (M : ℝ) ^ 2 ≠ 0 by positivity]
  have hMδ : M * δ ≤ ε / 2000 := (mul_le_mul_of_nonneg_right hM_le_M2 hδ_pos.le).trans hM2δ
  have hδ_eps : 45 * M ^ 2 * δ + δ < ε := by
    have hδ_e : δ ≤ ε / 2000 :=
      calc δ = 1 * δ := (one_mul δ).symm
        _ ≤ M ^ 2 * δ := mul_le_mul_of_nonneg_right hM2 hδ_pos.le
        _ ≤ ε / 2000 := hM2δ
    linarith
  let F_prod : Finset hp.corner := F ∪ (F.biUnion fun x ↦ F.image fun y ↦ x * y)
  let F_A : Finset A := insert p (F_prod.image Subtype.val)
  have hp_FA : p ∈ F_A := Finset.mem_insert_self p _
  have hmem_FA {x : hp.corner} (hx : x ∈ F_prod) : (x : A) ∈ F_A :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, hγc, horth, ⟨hα1, hproj⟩, hrem, hαemb,
    ⟨hβmul, hβnorm⟩, hcuntz⟩ := hA.2 δ hδ_pos F_A (a : A) ha (fun h0 ↦ ha0 (Subtype.ext h0))
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  obtain ⟨q, hq, hP_qBq, α_in, hq_dist, hα_in_one, hα_in_approx_bound, hα_in_emb⟩ :=
    exists_corner_near_proj_approx hP_her hp hp0 hPB α hα1 hp_FA (fun x hx ↦ hmem_FA hx)
      hM1 hM_mem hδ_pos hδ_lt hMδ hM2δ hδ_eps hαemb
  have hα_in_c : IsContractiveCP α_in := isContractiveCP_of_map_one hα_in_one
  have hqαp_norm : ‖(1 - q) * α p‖ ≤ 2 * δ := by
    have heq : (1 - q) * α p = (1 - q) * (α p - q) := by
      rw [mul_sub, hq.one_sub_mul_self, sub_zero]
    rw [heq]
    calc ‖(1 - q) * (α p - q)‖ ≤ ‖1 - q‖ * ‖α p - q‖ := norm_mul_le _ _
      _ ≤ 1 * (2 * δ) := by
          gcongr
          · exact hq.one_sub.norm_le
          · rw [norm_sub_rev]; exact hq_dist
      _ = 2 * δ := one_mul _
  obtain ⟨N₀, f_n, u_n, hη_lt, hη_tendsto, hev_1mq, hev_qaxq, hf_proj,
    hf_βq_dist_exact, hu_dist, hfn_βq_dist⟩ :=
    exists_corner_asymptotic_proj_family hp hq α β γ hβc hp_FA
      hδ_pos hδ_lt hrem hβmul hq_dist F α_in
  obtain ⟨β_out, γ_out, hβ_out_one, hγ_out_one, hβ_out_c, hγ_out_c, hβ_fn_eq, hγ_out_eq,
    hβ_out_diff, hβ_out_tendsto_zero⟩ :=
    exists_corner_beta_out_family hS_A.1 hp hq β hβc hβmul hδ_pos hδ_lt N₀ f_n u_n
      hη_lt hη_tendsto hf_proj hf_βq_dist_exact
  have hn1 (n : ℕ) : ‖(u_n n : A)‖ = 1 := by
    have _ : Nontrivial A := hS_A.1
    exact CStarRing.norm_coe_unitary (u_n n)
  refine ⟨hq.corner, inferInstance, inferInstance, inferInstance, hP_qBq, α_in, β_out, γ_out,
    hβ_out_c, hγ_out_c, ?_, ⟨hα_in_one, fun n ↦ ⟨?_, ?_, ?_⟩⟩, ?_, hα_in_emb, ⟨?_, ?_⟩, ?_⟩
  · intro n x y
    have hxy0 : (1 - f_n n) * f_n n = 0 := (hf_proj n).one_sub_mul_self
    have hyx0 : f_n n * (1 - f_n n) = 0 := (hf_proj n).mul_one_sub_self
    have hβ_in_f : f_n n * β_out n y * f_n n = β_out n y := Subtype.ext (hβ_fn_eq n y)
    constructor
    · rw [hγ_out_eq n x]
      calc ((1 - f_n n) * x * (1 - f_n n)) * β_out n y
          = ((1 - f_n n) * x * (1 - f_n n)) * (f_n n * β_out n y * f_n n) := by rw [hβ_in_f]
        _ = (1 - f_n n) * x * ((1 - f_n n) * f_n n) * β_out n y * f_n n := by noncomm_ring
        _ = 0 := by rw [hxy0]; simp
    · rw [hγ_out_eq n x]
      calc β_out n y * ((1 - f_n n) * x * (1 - f_n n))
          = (f_n n * β_out n y * f_n n) * ((1 - f_n n) * x * (1 - f_n n)) := by rw [hβ_in_f]
        _ = f_n n * β_out n y * (f_n n * (1 - f_n n)) * x * (1 - f_n n) := by noncomm_ring
        _ = 0 := by rw [hyx0]; simp
  · rw [hβ_out_one n]; exact hf_proj n
  · rw [hγ_out_one n]; exact (hf_proj n).one_sub
  · rw [hβ_out_one n, hγ_out_one n, add_sub_cancel]
  · intro x hx n
    have hMx : ‖x‖ ≤ M := hM_mem x hx
    exact corner_rem_norm_lt hp hq β γ hγc horth α α_in β_out γ_out hε hM1 hδ_pos hδ_lt
      hδ_le_ε2 hMδ hM2δ N₀ f_n u_n hf_proj hu_dist hfn_βq_dist hβ_fn_eq
      (fun m z ↦ congrArg Subtype.val (hγ_out_eq m z))
      hβ_out_diff hα_in_c hβc hn1 hMx
      (hα_in_approx_bound x (Finset.mem_union_left _ hx) M hM1 hMx)
      (fun m ↦ hrem (x : A) (hmem_FA (Finset.mem_union_left _ hx)) (m + N₀))
      (fun m ↦ hev_qaxq m x hx) n
  · intro x y
    have ht1 := hβ_out_tendsto_zero (x * y)
    have ht2 := hβ_out_tendsto_zero x
    have ht3 := hβ_out_tendsto_zero y
    have hmul_u : Tendsto
        (fun n ↦ ‖(u_n n : A) * β (n + N₀) ((x : B) * (y : B)) * star (u_n n : A) -
          ((u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)) *
          ((u_n n : A) * β (n + N₀) (y : B) * star (u_n n : A))‖) atTop (𝓝 0) := by
      have heq (n : ℕ) : (u_n n : A) * β (n + N₀) ((x : B) * (y : B)) * star (u_n n : A) -
          ((u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)) *
          ((u_n n : A) * β (n + N₀) (y : B) * star (u_n n : A)) =
          (u_n n : A) * (β (n + N₀) ((x : B) * (y : B)) -
            β (n + N₀) (x : B) * β (n + N₀) (y : B)) * star (u_n n : A) := by
        have hu1 : star (u_n n : A) * (u_n n : A) = 1 := (u_n n).2.1
        calc _ = (u_n n : A) * β (n + N₀) ((x : B) * (y : B)) * star (u_n n : A) -
              (u_n n : A) * β (n + N₀) (x : B) * (star (u_n n : A) * (u_n n : A)) *
              β (n + N₀) (y : B) * star (u_n n : A) := by noncomm_ring
          _ = _ := by rw [hu1]; noncomm_ring
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((hβmul (x : B) (y : B)).comp (tendsto_add_atTop_nat N₀))
      rw [heq n]
      calc ‖(u_n n : A) * _ * star (u_n n : A)‖
          ≤ ‖(u_n n : A)‖ * ‖_‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
        _ = ‖β (n + N₀) ((x : B) * (y : B)) - β (n + N₀) (x : B) * β (n + N₀) (y : B)‖ := by
            rw [norm_star, hn1 n, one_mul, mul_one]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using ht1.add ((hmul_u.add (ht2.const_mul ‖(y : B)‖)).add
        (ht3.const_mul ‖(x : B)‖)))
    let ux := (u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)
    let uy := (u_n n : A) * β (n + N₀) (y : B) * star (u_n n : A)
    let uxy := (u_n n : A) * β (n + N₀) ((x : B) * (y : B)) * star (u_n n : A)
    have hux_le : ‖ux‖ ≤ ‖(x : B)‖ := by
      calc ‖ux‖ ≤ ‖(u_n n : A)‖ * ‖β (n + N₀) (x : B)‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
        _ ≤ ‖(x : B)‖ := by rw [norm_star, hn1 n, one_mul, mul_one]; exact hβc (n + N₀) (x : B)
    have hβy_le : ‖(β_out n y : A)‖ ≤ ‖(y : B)‖ := hβ_out_c n y
    have hsplit : ((β_out n (x * y) - β_out n x * β_out n y : hp.corner) : A) =
        ((β_out n (x * y) : A) - uxy) + (uxy - ux * uy) +
        (ux * (uy - (β_out n y : A)) + (ux - (β_out n x : A)) * (β_out n y : A)) := by
      change (β_out n (x * y) : A) - (β_out n x : A) * (β_out n y : A) = _; noncomm_ring
    change ‖((β_out n (x * y) - β_out n x * β_out n y : hp.corner) : A)‖ ≤ _
    rw [hsplit]
    calc _ ≤ ‖(β_out n (x * y) : A) - uxy‖ +
            (‖uxy - ux * uy‖ +
              (‖(β_out n x : A) - ux‖ * ‖(y : B)‖ + ‖(β_out n y : A) - uy‖ * ‖(x : B)‖)) := by
          have t1 : ‖ux * (uy - (β_out n y : A))‖ ≤ ‖(β_out n y : A) - uy‖ * ‖(x : B)‖ := by
            calc ‖ux * (uy - (β_out n y : A))‖ ≤ ‖ux‖ * ‖uy - (β_out n y : A)‖ := norm_mul_le _ _
              _ ≤ ‖(x : B)‖ * ‖(β_out n y : A) - uy‖ := by rw [norm_sub_rev]; gcongr
              _ = ‖(β_out n y : A) - uy‖ * ‖(x : B)‖ := mul_comm _ _
          have t2 : ‖(ux - (β_out n x : A)) * (β_out n y : A)‖ ≤
              ‖(β_out n x : A) - ux‖ * ‖(y : B)‖ := by
            calc ‖(ux - (β_out n x : A)) * (β_out n y : A)‖
                ≤ ‖ux - (β_out n x : A)‖ * ‖(β_out n y : A)‖ := norm_mul_le _ _
              _ ≤ ‖(β_out n x : A) - ux‖ * ‖(y : B)‖ := by rw [norm_sub_rev]; gcongr
          calc _ ≤ ‖(β_out n (x * y) : A) - uxy‖ + ‖uxy - ux * uy‖ +
                  (‖ux * (uy - (β_out n y : A))‖ + ‖(ux - (β_out n x : A)) * (β_out n y : A)‖) :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
            _ ≤ _ := by linarith
      _ = _ := by ring
  · intro x
    have ht := hβ_out_tendsto_zero x
    have hnorm_u : Tendsto (fun n ↦ ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖)
        atTop (𝓝 ‖x‖) := by
      have heq (n : ℕ) :
          ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖ = ‖β (n + N₀) (x : B)‖ := by
        have hn1' := hn1 n
        refine le_antisymm ?_ ?_
        · calc ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖
              ≤ ‖(u_n n : A)‖ * ‖β (n + N₀) (x : B)‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
            _ = ‖β (n + N₀) (x : B)‖ := by rw [norm_star, hn1', one_mul, mul_one]
        · calc ‖β (n + N₀) (x : B)‖
              = ‖star (u_n n : A) * ((u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)) *
                  (u_n n : A)‖ := by
                have hu1 : star (u_n n : A) * (u_n n : A) = 1 := (u_n n).2.1
                congr 1
                calc β (n + N₀) (x : B)
                    = (star (u_n n : A) * (u_n n : A)) * β (n + N₀) (x : B) *
                        (star (u_n n : A) * (u_n n : A)) := by rw [hu1, one_mul, mul_one]
                  _ = star (u_n n : A) * ((u_n n : A) * β (n + N₀) (x : B) *
                        star (u_n n : A)) * (u_n n : A) := by noncomm_ring
            _ ≤ ‖star (u_n n : A)‖ * ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖ *
                  ‖(u_n n : A)‖ := norm_mul₃_le
            _ = ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖ := by
                rw [norm_star, hn1', one_mul, mul_one]
      simp_rw [heq]
      exact (hβnorm (x : B)).comp (tendsto_add_atTop_nat N₀)
    have hdiff : Tendsto (fun n ↦ ‖(β_out n x : A)‖ -
        ‖(u_n n : A) * β (n + N₀) (x : B) * star (u_n n : A)‖) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ht)
      rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
    simpa using hdiff.add hnorm_u
  · intro n
    rw [hγ_out_one n]
    have hr_proj : IsStarProjection ((1 - f_n n : hp.corner) : A) :=
      (hf_proj n).one_sub.map (NonUnitalStarSubalgebraClass.subtype hp.corner)
    let r : A := (1 - f_n n : hp.corner)
    have hr_p : r * p = r := congrArg Subtype.val (mul_one (1 - f_n n))
    have hr_βq : ‖r * β (n + N₀) q‖ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ := by
      have hr_fn : r * (f_n n : A) = 0 := congrArg Subtype.val (hf_proj n).one_sub_mul_self
      have heq : r * β (n + N₀) q = r * (β (n + N₀) q - (f_n n : A)) := by
        rw [mul_sub, hr_fn, sub_zero]
      calc ‖r * β (n + N₀) q‖ ≤ ‖r‖ * ‖β (n + N₀) q - (f_n n : A)‖ := heq ▸ norm_mul_le _ _
        _ ≤ 1 * ‖(f_n n : A) - β (n + N₀) q‖ := by
            gcongr
            · exact hr_proj.norm_le
            · rw [norm_sub_rev]
        _ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ := by linarith [hfn_βq_dist n]
    have hβ1mq_p_small : ‖β (n + N₀) (1 - q) * p‖ ≤ 4 * δ := by
      have h0 : β (n + N₀) (1 - q) * γ (n + N₀) p = 0 := (horth (n + N₀) p (1 - q)).2
      have h1 : ‖β (n + N₀) (1 - q) * (p - γ (n + N₀) p - β (n + N₀) (α p))‖ < δ := by
        calc ‖β (n + N₀) (1 - q) * (p - γ (n + N₀) p - β (n + N₀) (α p))‖
            ≤ ‖β (n + N₀) (1 - q)‖ * ‖p - γ (n + N₀) p - β (n + N₀) (α p)‖ := norm_mul_le _ _
          _ ≤ 1 * ‖p - γ (n + N₀) p - β (n + N₀) (α p)‖ := by
              gcongr; exact (hβc (n + N₀) (1 - q)).trans hq.one_sub.norm_le
          _ < δ := by simpa using hrem p hp_FA (n + N₀)
      have h2 : ‖β (n + N₀) (1 - q) * β (n + N₀) (α p) - β (n + N₀) ((1 - q) * α p)‖ < δ :=
        hev_1mq n
      have h3 : ‖β (n + N₀) ((1 - q) * α p)‖ ≤ 2 * δ :=
        (hβc (n + N₀) _).trans hqαp_norm
      have hsplit : β (n + N₀) (1 - q) * p =
          β (n + N₀) (1 - q) * (p - γ (n + N₀) p - β (n + N₀) (α p)) +
          (β (n + N₀) (1 - q) * β (n + N₀) (α p) - β (n + N₀) ((1 - q) * α p)) +
          β (n + N₀) ((1 - q) * α p) := by
        rw [mul_sub, mul_sub, h0, sub_zero]; abel
      rw [hsplit]
      calc _ ≤ ‖β (n + N₀) (1 - q) * (p - γ (n + N₀) p - β (n + N₀) (α p))‖ +
              ‖β (n + N₀) (1 - q) * β (n + N₀) (α p) - β (n + N₀) ((1 - q) * α p)‖ +
              ‖β (n + N₀) ((1 - q) * α p)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * δ := by linarith
    have hp_β1mq_small : ‖p * β (n + N₀) (1 - q)‖ ≤ 4 * δ := by
      have hsa_1mq : star (β (n + N₀) (1 - q)) = β (n + N₀) (1 - q) :=
        (map_nonneg (β (n + N₀)) hq.one_sub.nonneg).isSelfAdjoint.star_eq
      have heq : star (β (n + N₀) (1 - q) * p) = p * β (n + N₀) (1 - q) := by
        rw [star_mul, hp.isSelfAdjoint.star_eq, hsa_1mq]
      rw [← heq, norm_star]; exact hβ1mq_p_small
    have hr_β1 : ‖r * β (n + N₀) 1‖ ≤ 56 * Real.sqrt (3 * δ) + 118 * δ := by
      have heq : r * β (n + N₀) 1 = r * β (n + N₀) q + r * (p * β (n + N₀) (1 - q)) := by
        calc r * β (n + N₀) 1 = r * β (n + N₀) (q + (1 - q)) := by rw [add_sub_cancel]
          _ = r * β (n + N₀) q + (r * p) * β (n + N₀) (1 - q) := by rw [map_add, mul_add, hr_p]
          _ = _ := by rw [mul_assoc]
      rw [heq]
      calc ‖r * β (n + N₀) q + r * (p * β (n + N₀) (1 - q))‖
          ≤ ‖r * β (n + N₀) q‖ + ‖r‖ * ‖p * β (n + N₀) (1 - q)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ + 1 * (4 * δ) := by
            gcongr; exact hr_proj.norm_le
        _ = 56 * Real.sqrt (3 * δ) + 118 * δ := by ring
    have hsqrt3_le : Real.sqrt (3 * δ) ≤ 1 / 500 := by
      have h3d : 3 * δ ≤ (1 / 500 : ℝ) ^ 2 := by linarith
      calc Real.sqrt (3 * δ) ≤ Real.sqrt ((1 / 500 : ℝ) ^ 2) := Real.sqrt_le_sqrt h3d
        _ = 1 / 500 := Real.sqrt_sq (by norm_num)
    have hr_γ1 : ‖r * γ (n + N₀) 1 * r - r‖ < 1 := by
      have hsum := (hproj (n + N₀)).2.2
      have hγ_eq : γ (n + N₀) 1 = 1 - β (n + N₀) 1 := eq_sub_of_add_eq' hsum
      have heq : r * γ (n + N₀) 1 * r - r = -(r * β (n + N₀) 1 * r) := by
        calc r * γ (n + N₀) 1 * r - r
            = r * (1 - β (n + N₀) 1) * r - r := by rw [hγ_eq]
          _ = (r * r - r) - r * β (n + N₀) 1 * r := by noncomm_ring
          _ = -(r * β (n + N₀) 1 * r) := by
              rw [hr_proj.isIdempotentElem.eq, sub_self, zero_sub]
      rw [heq, norm_neg]
      calc ‖r * β (n + N₀) 1 * r‖ ≤ ‖r * β (n + N₀) 1‖ * ‖r‖ := norm_mul_le _ _
        _ ≤ (56 * Real.sqrt (3 * δ) + 118 * δ) * 1 := by gcongr; exact hr_proj.norm_le
        _ < 1 := by linarith
    have hc_A : CStarAlgebra.CuntzSubequiv r (γ (n + N₀) 1) :=
      cuntzSubequiv_of_proj_norm_sub_lt_one hr_proj (hproj (n + N₀)).2.1 hr_γ1
    have hc_a : CStarAlgebra.CuntzSubequiv r (a : A) := hc_A.trans (hcuntz (n + N₀))
    exact (cuntzSubequiv_corner_iff hp).mpr hc_a

/-- Combined permanence of $\mathrm{ATA}\mathcal{P}$ under matrix algebras $\mathrm{M}_m(A)$
($m \ge 1$) and nonzero projection corners $p A p$. -/
theorem inATAClass_cstarMatrix_and_corner
    {P : CStarProperty.{u}}
    (hP_mat : ∀ (m : ℕ) (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      1 ≤ m → P B → P (CStarMatrix (Fin m) (Fin m) B))
    (hP_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P B → P D)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) :
    (∀ {m : ℕ}, 1 ≤ m → InATAClass P (CStarMatrix (Fin m) (Fin m) A)) ∧
    (∀ {p : A} (hp : IsStarProjection p), p ≠ 0 → InATAClass P hp.corner) :=
  ⟨fun {m} hm ↦ hA.cstarMatrix (fun B _ _ _ h ↦ hP_mat m B hm h) hm,
   fun {_} hp hp0 ↦ hA.corner hP_her hp hp0⟩

/-- Permanence of $\mathrm{ATA}\mathcal{P}$ under any nonzero unital hereditary $C^*$-subalgebra
embedding $\iota : D \hookrightarrow A$. -/
theorem InATAClass.of_isHereditary_embedding
    {P : CStarProperty.{u}}
    (hP_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P B → P D)
    {A D : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (hA : InATAClass P A) (ι : D →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
    (hHer : (NonUnitalStarAlgHom.range ι).IsHereditary) [Nontrivial D] :
    InATAClass P D := by
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_unital_hereditary_corner_equiv ι hι hHer
  have hp0 : p ≠ 0 := fun h0 ↦ one_ne_zero (α := D) (hι (by
    have h1 : (e 1 : hp.corner) = 1 := map_one e
    have he1 : ((1 : hp.corner) : A) = p := hp.coe_one_corner
    have h2 : (1 : hp.corner) = 0 := Subtype.ext (he1.trans h0)
    have h3 : (1 : D) = 0 := e.injective (h1.trans h2 |>.trans (map_zero e).symm)
    rw [h3, map_zero]))
  exact (hA.corner hP_her hp hp0).congr e.symm

end CornerPermanenceATA

end Papers.arxiv_2101_09881
