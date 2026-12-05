module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anshu Mukherjee, Vaibhav Kumar, Eduard
   Jorswieck, Björn Ottersten, Le-Nam Tran, "On the Optimality of the Stationary Solution of
   Secrecy Rate Maximization for MIMO Wiretap Channel", arXiv:2105.11415 (v1),
   https://arxiv.org/abs/2105.11415. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_11415.SystemModel

/-!
# Uniqueness of the KKT Point and Necessary and Sufficient Optimality Conditions

Formalization of Section III of "On the Optimality of the Stationary Solution of Secrecy Rate
Maximization for MIMO Wiretap Channel" (arXiv:2105.11415v1): when the channel Gram difference
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite, the
secrecy rate maximization problem under a sum-power constraint $P_T > 0$ admits a unique
Karush–Kuhn–Tucker (KKT) point, and therefore the KKT conditions (and first-order variational
stationarity) are both necessary and sufficient for global optimality.

## Main declarations

* **Searle push-through identities and pushed-through KKT stationarity**:
  `mul_one_add_mul_inv_eq`, `mul_one_add_mul_inv_eq'`,
  `isUnit_one_add_conjTranspose_mul_self_mul`, `isUnit_one_add_mul_conjTranspose_mul_self`,
  `phiMatrix_eq_one_add_mul_inv_mul`, `phiMatrix_eq_mul_one_add_mul_inv`,
  `psiMatrix_eq_one_add_mul_inv_mul`, `psiMatrix_eq_mul_one_add_mul_inv`,
  `IsKKTPoint.kkt_pushed_through_eq`.
* **Active sum-power constraint ($\lambda > 0$ and $\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) = P_T$)**:
  `one_add_mul_z_mul_one_add_eq_z`, `mul_kkt_pushed_through_lhs_mul_eq_channelDiff`,
  `IsKKTPoint.channelDiff_eq_mul_sub_mul`, `IsKKTPoint.kkt_pushed_through_eq_of_lam_eq_zero`,
  `IsKKTPoint.channelDiff_eq_of_lam_eq_zero`, `IsKKTPoint.channelDiff_eq_neg_z_of_lam_eq_zero`,
  `IsKKTPoint.isReverseDegradedChannel_of_lam_eq_zero`, `IsKKTPoint.lam_pos`,
  `IsKKTPoint.trace_re_eq`, `IsKKTPoint.trace_eq`.
* **Resolvent difference, trace decomposition, and Woodbury capacitance PSD inequality**:
  `phiMatrix_sub_phiMatrix_raw`, `phiMatrix_sub_phiMatrix`, `psiMatrix_sub_psiMatrix`,
  `IsKKTPoint.z_add_phiMatrix_sub_psiMatrix`, `IsKKTPoint.phiMatrix_eq`,
  `IsKKTPoint.trace_sub_eq_zero`, `IsKKTPoint.trace_grad_add_z_mul_sub_eq_zero`,
  `IsKKTPoint.trace_diff_mul_sub_sub_trace_z_eq_zero`,
  `IsKKTPoint.re_trace_diff_mul_sub_sub_trace_z_eq_zero`,
  `IsKKTPoint.phiMatrix_sub_phiMatrix_eq`, `IsKKTPoint.phi_sub_psi_diff_eq`,
  `IsKKTPoint.trace_phi_sub_psi_diff_mul_sub_eq`,
  `IsKKTPoint.re_trace_phi_sub_psi_diff_mul_sub_eq`,
  `IsKKTPoint.lam_smul_add_psiMatrix_mul_eq`, `posSemidef_sub_mul_phiMatrix_mul`,
  `IsKKTPoint.re_trace_lam_add_psi_mul_z_sub_le_zero`,
  `IsKKTPoint.re_trace_sum_lam_add_psi_mul_z_sub_le_zero`,
  `re_trace_sub_mul_psiMatrix_mul_sub_nonneg`, `re_trace_sub_mul_sub_nonneg`,
  `re_trace_sub_mul_sub_pos_of_ne`, `IsKKTPoint.re_trace_rhs_le_zero`,
  `IsKKTPoint.re_trace_diff_sub_trace_z_le_zero`, `IsKKTPoint.re_trace_rhs_lt_zero_of_ne`,
  `IsKKTPoint.re_trace_diff_sub_trace_z_lt_zero_of_ne`,
  `IsKKTPoint.eq_of_not_isReverseDegradedChannel`, `IsKKTPoint.secrecyGrad_mul_self_eq`,
  `IsKKTPoint.lam_eq_of_not_isReverseDegradedChannel`,
  `IsKKTPoint.z_eq_of_not_isReverseDegradedChannel`,
  `IsKKTPoint.triple_eq_of_not_isReverseDegradedChannel`.
* **Main KKT uniqueness and global optimality equivalences**:
  `existsUnique_kkt_primal_of_not_isReverseDegradedChannel`,
  `existsUnique_kkt_triple_of_not_isReverseDegradedChannel`,
  `existsUnique_isStationaryPoint_of_not_isReverseDegradedChannel`,
  `isMaxOn_iff_exists_isKKTPoint`, `isMaxOn_iff_isStationaryPoint`,
  `isMaxOn_of_isLocalMaxOn`, `secrecyRate_eq_secrecyCapacity_iff_isMaxOn`,
  `secrecyRate_eq_secrecyCapacity_iff_exists_isKKTPoint`,
  `secrecyCapacity_pos_of_not_isReverseDegradedChannel`,
  `secrecyCapacity_pos_iff_not_isReverseDegradedChannel`,
  `secrecyCapacity_eq_zero_iff_isReverseDegradedChannel`.
* **Concrete $2 \times 2$ non-degraded and degraded channel witnesses**:
  `H_nondeg`, `G_nondeg`, `not_isDegradedChannel_nondeg`, `not_isReverseDegradedChannel_nondeg`,
  `isNonDegradedChannel_nondeg`, `existsUnique_kkt_nondeg`, `H_deg`, `G_deg`,
  `isDegradedChannel_deg`, `not_isReverseDegradedChannel_deg`, `existsUnique_kkt_deg`.

## Source correspondence

Corresponds to `Letter_final_draft.tex`, Section III (lines 238–405):
* Theorem 1 (``, lines 241–245):
  `IsKKTPoint.eq_of_not_isReverseDegradedChannel`,
  `existsUnique_kkt_primal_of_not_isReverseDegradedChannel`,
  `existsUnique_isStationaryPoint_of_not_isReverseDegradedChannel`, `isMaxOn_iff_exists_isKKTPoint`,
  `isMaxOn_iff_isStationaryPoint`, `secrecyRate_eq_secrecyCapacity_iff_exists_isKKTPoint`,
  `secrecyCapacity_pos_iff_not_isReverseDegradedChannel`,
  `secrecyCapacity_eq_zero_iff_isReverseDegradedChannel`.
* Eq. (6) (``, line 266):
  `mul_one_add_mul_inv_eq`, `mul_one_add_mul_inv_eq'`.
* Eq. (7) (``, line 273): `phiMatrix_eq_one_add_mul_inv_mul`,
  `psiMatrix_eq_mul_one_add_mul_inv`, `IsKKTPoint.kkt_pushed_through_eq`.
* Eqs. (8)–(9) (``, lines 278–287):
  `IsKKTPoint.kkt_pushed_through_eq_of_lam_eq_zero`, `IsKKTPoint.channelDiff_eq_of_lam_eq_zero`,
  `IsKKTPoint.channelDiff_eq_neg_z_of_lam_eq_zero`,
  `IsKKTPoint.isReverseDegradedChannel_of_lam_eq_zero`, `IsKKTPoint.lam_pos`,
  `IsKKTPoint.trace_re_eq`.
* Eqs. (11a)–(11b) (``, lines 297–301):
  `IsKKTPoint.z_add_phiMatrix_sub_psiMatrix`, `IsKKTPoint.phiMatrix_eq`.
* Eqs. (12)–(14) (``, ``, ``, lines 304–315):
  `IsKKTPoint.trace_grad_add_z_mul_sub_eq_zero`,
  `IsKKTPoint.trace_diff_mul_sub_sub_trace_z_eq_zero`,
  `IsKKTPoint.re_trace_diff_mul_sub_sub_trace_z_eq_zero`.
* Eqs. (15a)–(18) (``, ``, ``,
  ``, lines 320–358): `phiMatrix_sub_phiMatrix_raw`, `phiMatrix_sub_phiMatrix`,
  `psiMatrix_sub_psiMatrix`, `IsKKTPoint.phiMatrix_sub_phiMatrix_eq`,
  `IsKKTPoint.phi_sub_psi_diff_eq`, `IsKKTPoint.trace_phi_sub_psi_diff_mul_sub_eq`,
  `IsKKTPoint.re_trace_phi_sub_psi_diff_mul_sub_eq`.
* Eqs. (19)–(24) (``, ``, ``, ``,
  ``, lines 338–400): `IsKKTPoint.lam_smul_add_psiMatrix_mul_eq`,
  `posSemidef_sub_mul_phiMatrix_mul`, `IsKKTPoint.re_trace_lam_add_psi_mul_z_sub_le_zero`,
  `IsKKTPoint.re_trace_sum_lam_add_psi_mul_z_sub_le_zero`, `IsKKTPoint.re_trace_rhs_le_zero`,
  `IsKKTPoint.re_trace_diff_sub_trace_z_le_zero`, `IsKKTPoint.re_trace_rhs_lt_zero_of_ne`,
  `IsKKTPoint.re_trace_diff_sub_trace_z_lt_zero_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2105_11415

variable {Nt Nr Ne : Type*}

/-! ### 1. Searle Push-Through Identities and Pushed-Through KKT Equation -/

section PushThrough

/-- **Searle push-through identity**: over any commutative ring `R`, if `1 + X * Y` is invertible,
then `Y * (1 + X * Y)⁻¹ = (1 + Y * X)⁻¹ * Y`. -/
theorem mul_one_add_mul_inv_eq {n k R : Type*} [CommRing R] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {X : Matrix n k R} {Y : Matrix k n R}
    (h : IsUnit ((1 : Matrix n n R) + X * Y)) :
    Y * ((1 : Matrix n n R) + X * Y)⁻¹ = ((1 : Matrix k k R) + Y * X)⁻¹ * Y :=
  (Matrix.one_add_mul_inv_mul_eq ((Matrix.isUnit_one_add_mul_iff X Y).mp h)).symm

/-- **Searle push-through identity** assuming invertibility of `1 + Y * X`. -/
theorem mul_one_add_mul_inv_eq' {n k R : Type*} [CommRing R] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {X : Matrix n k R} {Y : Matrix k n R}
    (h : IsUnit ((1 : Matrix k k R) + Y * X)) :
    Y * ((1 : Matrix n n R) + X * Y)⁻¹ = ((1 : Matrix k k R) + Y * X)⁻¹ * Y :=
  (Matrix.one_add_mul_inv_mul_eq h).symm

variable [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

omit [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne] in
/-- For any positive semidefinite covariance matrix $\mathbf{Q} \succeq \mathbf{0}$ and channel
matrix $\mathbf{H}$, $\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q}$ is invertible. -/
theorem isUnit_one_add_conjTranspose_mul_self_mul (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : IsUnit ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) := by
  classical
  have h1 : IsUnit ((1 : Matrix Nr Nr ℂ) + (H * Q) * Hᴴ) :=
    isUnit_one_add_mul_conjTranspose H hQ
  have h2 : IsUnit ((1 : Matrix Nt Nt ℂ) + Hᴴ * (H * Q)) :=
    (Matrix.isUnit_one_add_mul_iff (H * Q) Hᴴ).mp h1
  rwa [← Matrix.mul_assoc] at h2

omit [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne] in
/-- For any positive semidefinite covariance matrix $\mathbf{Q} \succeq \mathbf{0}$ and channel
matrix $\mathbf{H}$, $\mathbf{I} + \mathbf{Q}\mathbf{H}^\dagger \mathbf{H}$ is invertible. -/
theorem isUnit_one_add_mul_conjTranspose_mul_self (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : IsUnit ((1 : Matrix Nt Nt ℂ) + Q * (Hᴴ * H)) := by
  classical
  have h1 : IsUnit ((1 : Matrix Nr Nr ℂ) + H * (Q * Hᴴ)) := by
    rw [← Matrix.mul_assoc]
    exact isUnit_one_add_mul_conjTranspose H hQ
  have h2 : IsUnit ((1 : Matrix Nt Nt ℂ) + (Q * Hᴴ) * H) :=
    (Matrix.isUnit_one_add_mul_iff H (Q * Hᴴ)).mp h1
  rwa [Matrix.mul_assoc] at h2

/-- Left push-through form of $\boldsymbol{\Phi}(\mathbf{Q})$: for $\mathbf{Q} \succeq \mathbf{0}$,
$\boldsymbol{\Phi}(\mathbf{Q}) =
(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})^{-1}\mathbf{H}^\dagger \mathbf{H}$. -/
theorem phiMatrix_eq_one_add_mul_inv_mul (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) :
    phiMatrix H Q = ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * (Hᴴ * H) := by
  have h1 : IsUnit ((1 : Matrix Nr Nr ℂ) + (H * Q) * Hᴴ) :=
    isUnit_one_add_mul_conjTranspose H hQ
  have hpush := mul_one_add_mul_inv_eq (X := H * Q) (Y := Hᴴ) h1
  rw [← Matrix.mul_assoc Hᴴ H Q] at hpush
  calc phiMatrix H Q
      = (Hᴴ * ((1 : Matrix Nr Nr ℂ) + (H * Q) * Hᴴ)⁻¹) * H := rfl
    _ = ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * Hᴴ * H := by rw [hpush]
    _ = ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * (Hᴴ * H) := by rw [Matrix.mul_assoc]

/-- Right push-through form of $\boldsymbol{\Phi}(\mathbf{Q})$: for $\mathbf{Q} \succeq \mathbf{0}$,
$\boldsymbol{\Phi}(\mathbf{Q}) =
\mathbf{H}^\dagger \mathbf{H}(\mathbf{I} + \mathbf{Q}\mathbf{H}^\dagger \mathbf{H})^{-1}$. -/
theorem phiMatrix_eq_mul_one_add_mul_inv (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) :
    phiMatrix H Q = (Hᴴ * H) * ((1 : Matrix Nt Nt ℂ) + Q * (Hᴴ * H))⁻¹ := by
  have h1 : IsUnit ((1 : Matrix Nr Nr ℂ) + H * (Q * Hᴴ)) := by
    rw [← Matrix.mul_assoc]
    exact isUnit_one_add_mul_conjTranspose H hQ
  have hpush := Matrix.one_add_mul_inv_mul_eq (A₂ := H) (A₄ := Q * Hᴴ) h1
  rw [Matrix.mul_assoc Q Hᴴ H] at hpush
  calc phiMatrix H Q
      = Hᴴ * (((1 : Matrix Nr Nr ℂ) + H * (Q * Hᴴ))⁻¹ * H) := by
        simp only [phiMatrix_def, Matrix.mul_assoc]
    _ = Hᴴ * (H * ((1 : Matrix Nt Nt ℂ) + Q * (Hᴴ * H))⁻¹) := by rw [hpush]
    _ = (Hᴴ * H) * ((1 : Matrix Nt Nt ℂ) + Q * (Hᴴ * H))⁻¹ := by rw [← Matrix.mul_assoc]

/-- Left push-through form of $\boldsymbol{\Psi}(\mathbf{Q})$: for $\mathbf{Q} \succeq \mathbf{0}$,
$\boldsymbol{\Psi}(\mathbf{Q}) =
(\mathbf{I} + \mathbf{G}^\dagger \mathbf{G}\mathbf{Q})^{-1}\mathbf{G}^\dagger \mathbf{G}$. -/
theorem psiMatrix_eq_one_add_mul_inv_mul (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) :
    psiMatrix G Q = ((1 : Matrix Nt Nt ℂ) + Gᴴ * G * Q)⁻¹ * (Gᴴ * G) :=
  phiMatrix_eq_one_add_mul_inv_mul G hQ

/-- Right push-through form of $\boldsymbol{\Psi}(\mathbf{Q})$: for $\mathbf{Q} \succeq \mathbf{0}$,
$\boldsymbol{\Psi}(\mathbf{Q}) =
\mathbf{G}^\dagger \mathbf{G}(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})^{-1}$. -/
theorem psiMatrix_eq_mul_one_add_mul_inv (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) :
    psiMatrix G Q = (Gᴴ * G) * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G))⁻¹ :=
  phiMatrix_eq_mul_one_add_mul_inv G hQ

/-- Pushed-through KKT stationarity identity: at any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$,
$(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})^{-1}\mathbf{H}^\dagger \mathbf{H} -
\mathbf{G}^\dagger \mathbf{G}(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})^{-1} =
\lambda \mathbf{I} - \mathbf{Z}$. -/
theorem IsKKTPoint.kkt_pushed_through_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * (Hᴴ * H) -
      (Gᴴ * G) * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G))⁻¹ =
      (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z := by
  rw [← phiMatrix_eq_one_add_mul_inv_mul H h.q_posSemidef,
    ← psiMatrix_eq_mul_one_add_mul_inv G h.q_posSemidef, ← secrecyGrad_def, h.secrecyGrad_eq]

end PushThrough

/-! ### 2. Part 1 of Theorem 1 Proof: Active Sum-Power Constraint ($\lambda > 0$) -/

section ActivePowerConstraint

variable [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

omit [DecidableEq Nr] [DecidableEq Ne] in
/-- If $\mathbf{Q}\mathbf{Z} = \mathbf{0}$ and $\mathbf{Z}\mathbf{Q} = \mathbf{0}$, then
$(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})\mathbf{Z}
(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G}) = \mathbf{Z}$. -/
theorem one_add_mul_z_mul_one_add_eq_z (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {Q Z : Matrix Nt Nt ℂ} (hQZ : Q * Z = 0) (hZQ : Z * Q = 0) :
    ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) * Z * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G)) = Z := by
  have hL : ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) * Z = Z := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (Hᴴ * H) Q Z, hQZ, Matrix.mul_zero,
      add_zero]
  have hR : Z * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G)) = Z := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc Z Q (Gᴴ * G), hZQ, Matrix.zero_mul,
      add_zero]
  rw [hL, hR]

omit [DecidableEq Nr] [DecidableEq Ne] in
/-- Clearing inverses in the pushed-through KKT identity: for any $\mathbf{Q} \succeq \mathbf{0}$,
$(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})
\bigl((\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})^{-1}\mathbf{H}^\dagger \mathbf{H} -
\mathbf{G}^\dagger \mathbf{G}(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})^{-1}\bigr)
(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G}) =
\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$. -/
theorem mul_kkt_pushed_through_lhs_mul_eq_channelDiff (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) *
      (((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * (Hᴴ * H) -
        (Gᴴ * G) * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G))⁻¹) *
      ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G)) = channelDiff H G := by
  let L : Matrix Nt Nt ℂ := (1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q
  let R : Matrix Nt Nt ℂ := (1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G)
  have hL : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_one_add_conjTranspose_mul_self_mul H hQ)
  have hR : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_one_add_mul_conjTranspose_mul_self G hQ)
  have h1 : L * (L⁻¹ * (Hᴴ * H)) * R = (Hᴴ * H) * R := by
    rw [← Matrix.mul_assoc L L⁻¹ (Hᴴ * H), Matrix.mul_nonsing_inv L hL, Matrix.one_mul]
  have h2 : L * ((Gᴴ * G) * R⁻¹) * R = L * (Gᴴ * G) := by
    rw [Matrix.mul_assoc L ((Gᴴ * G) * R⁻¹) R, Matrix.mul_assoc (Gᴴ * G) R⁻¹ R,
      Matrix.nonsing_inv_mul R hR, Matrix.mul_one]
  calc L * (L⁻¹ * (Hᴴ * H) - (Gᴴ * G) * R⁻¹) * R
      = L * (L⁻¹ * (Hᴴ * H)) * R - L * ((Gᴴ * G) * R⁻¹) * R := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = (Hᴴ * H) * R - L * (Gᴴ * G) := by rw [h1, h2]
    _ = channelDiff H G := by
        simp only [L, R, channelDiff_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_assoc]
        abel

/-- At any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$,
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} =
(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})(\lambda \mathbf{I} - \mathbf{Z})
(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})$. -/
theorem IsKKTPoint.channelDiff_eq_mul_sub_mul {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    channelDiff H G =
      ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) * ((lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z) *
        ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G)) := by
  rw [← mul_kkt_pushed_through_lhs_mul_eq_channelDiff H G h.q_posSemidef, h.kkt_pushed_through_eq]

/-- If $\lambda = 0$ at a KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$, then
$(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})^{-1}\mathbf{H}^\dagger \mathbf{H} -
\mathbf{G}^\dagger \mathbf{G}(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})^{-1} =
-\mathbf{Z}$. -/
theorem IsKKTPoint.kkt_pushed_through_eq_of_lam_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hlam : lam = 0) :
    ((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q)⁻¹ * (Hᴴ * H) -
      (Gᴴ * G) * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G))⁻¹ = -Z := by
  simpa [hlam] using h.kkt_pushed_through_eq

/-- If $\lambda = 0$ at a KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$, then
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} =
-(\mathbf{I} + \mathbf{H}^\dagger \mathbf{H}\mathbf{Q})\mathbf{Z}
(\mathbf{I} + \mathbf{Q}\mathbf{G}^\dagger \mathbf{G})$. -/
theorem IsKKTPoint.channelDiff_eq_of_lam_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hlam : lam = 0) :
    channelDiff H G =
      -(((1 : Matrix Nt Nt ℂ) + Hᴴ * H * Q) * Z * ((1 : Matrix Nt Nt ℂ) + Q * (Gᴴ * G))) := by
  have h1 := h.channelDiff_eq_mul_sub_mul
  simp only [hlam, Complex.ofReal_zero, zero_smul, zero_sub, Matrix.mul_neg, Matrix.neg_mul] at h1
  exact h1

/-- If $\lambda = 0$ at a KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$, then by complementary
slackness $\mathbf{Q}\mathbf{Z} = \mathbf{Z}\mathbf{Q} = \mathbf{0}$,
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} = -\mathbf{Z}$ (equivalently
$\mathbf{G}^\dagger \mathbf{G} - \mathbf{H}^\dagger \mathbf{H} = \mathbf{Z}$). -/
theorem IsKKTPoint.channelDiff_eq_neg_z_of_lam_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hlam : lam = 0) :
    channelDiff H G = -Z := by
  rw [h.channelDiff_eq_of_lam_eq_zero hlam,
    one_add_mul_z_mul_one_add_eq_z H G h.comp_slack_matrix h.z_mul_q_eq_zero]

/-- If $\lambda = 0$ at a KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$, then the channel
$(\mathbf{H}, \mathbf{G})$ is reverse-degraded
($\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} \preceq \mathbf{0}$). -/
theorem IsKKTPoint.isReverseDegradedChannel_of_lam_eq_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ}
    (h : IsKKTPoint H G P_T Q Z lam) (hlam : lam = 0) :
    IsReverseDegradedChannel H G := by
  rw [isReverseDegradedChannel_iff_neg_channelDiff, h.channelDiff_eq_neg_z_of_lam_eq_zero hlam,
    neg_neg]
  exact h.z_posSemidef

/-- **Strict positivity of the power multiplier $\lambda$**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite, then
every KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$ satisfies $\lambda > 0$. -/
theorem IsKKTPoint.lam_pos {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    0 < lam :=
  lt_of_le_of_ne h.lam_nonneg fun hlam0 ↦
    hNotRev (h.isReverseDegradedChannel_of_lam_eq_zero hlam0.symm)

/-- **Full transmit power utilization at KKT points**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite, then
every KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$ satisfies
$\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) = P_T$. -/
theorem IsKKTPoint.trace_re_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    (Q.trace).re = P_T := by
  have hpos : 0 < lam := h.lam_pos hNotRev
  have hsub : (Q.trace).re - P_T = 0 :=
    (mul_eq_zero.mp h.comp_slack_trace).resolve_left hpos.ne'
  exact sub_eq_zero.mp hsub

/-- Complex trace equality $\mathrm{tr}(\mathbf{Q}) = P_T$ at any KKT point when
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite. -/
theorem IsKKTPoint.trace_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    Q.trace = (P_T : ℂ) := by
  rw [PosSemidef.trace_eq_ofReal_re h.q_posSemidef, h.trace_re_eq hNotRev]

end ActivePowerConstraint

/-! ### 3. Part 2 of Theorem 1 Proof: Resolvent Difference and Trace Identities -/

section ResolventAndTraceIdentities

variable [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- At any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$,
$\mathbf{Z} + \boldsymbol{\Phi}(\mathbf{Q}) - \boldsymbol{\Psi}(\mathbf{Q}) =
\lambda \mathbf{I}$. -/
theorem IsKKTPoint.z_add_phiMatrix_sub_psiMatrix {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    Z + phiMatrix H Q - psiMatrix G Q = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) := by
  calc Z + phiMatrix H Q - psiMatrix G Q
      = secrecyGrad H G Q + Z := by simp only [secrecyGrad_def]; abel
    _ = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) := h.secrecyGrad_add_z_eq

/-- At any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$,
$\boldsymbol{\Phi}(\mathbf{Q}) =
\boldsymbol{\Psi}(\mathbf{Q}) + \lambda \mathbf{I} - \mathbf{Z}$. -/
theorem IsKKTPoint.phiMatrix_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    phiMatrix H Q = psiMatrix G Q + (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z := by
  have h1 := h.secrecyGrad_eq
  rw [secrecyGrad_def] at h1
  calc phiMatrix H Q = (phiMatrix H Q - psiMatrix G Q) + psiMatrix G Q := by abel
    _ = psiMatrix G Q + (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z := by rw [h1]; abel

/-- For any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ of a channel that is not reverse-degraded,
$\mathrm{tr}(\mathbf{Q}_1 - \mathbf{Q}_2) = 0$. -/
theorem IsKKTPoint.trace_sub_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    (Q₁ - Q₂).trace = 0 := by
  rw [Matrix.trace_sub, h₁.trace_eq hNotRev, h₂.trace_eq hNotRev, sub_self]

/-- For any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ of a channel that is not reverse-degraded,
$\mathrm{tr}\bigl((\boldsymbol{\Phi}_1 - \boldsymbol{\Psi}_1 + \mathbf{Z}_1)
(\mathbf{Q}_1 - \mathbf{Q}_2)\bigr) = \lambda_1 \mathrm{tr}(\mathbf{Q}_1 - \mathbf{Q}_2) = 0$. -/
theorem IsKKTPoint.trace_grad_add_z_mul_sub_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    ((phiMatrix H Q₁ - psiMatrix G Q₁ + Z₁) * (Q₁ - Q₂)).trace = 0 := by
  rw [← secrecyGrad_def, h₁.secrecyGrad_add_z_eq, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, h₁.trace_sub_eq_zero h₂ hNotRev, smul_zero]

/-- **Fundamental KKT difference trace equation**: for any two KKT points
$(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and $(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ of a
channel that is not reverse-degraded,
$\mathrm{tr}\bigl((\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)\bigr) -
\mathrm{tr}(\mathbf{Z}_1 \mathbf{Q}_2 + \mathbf{Z}_2 \mathbf{Q}_1) = 0$. -/
theorem IsKKTPoint.trace_diff_mul_sub_sub_trace_z_eq_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    ((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace -
      (Z₁ * Q₂ + Z₂ * Q₁).trace = 0 := by
  have htr₁ := h₁.trace_grad_add_z_mul_sub_eq_zero h₂ hNotRev
  have htr₂ : ((phiMatrix H Q₂ - psiMatrix G Q₂ + Z₂) * (Q₁ - Q₂)).trace = 0 := by
    rw [← secrecyGrad_def, h₂.secrecyGrad_add_z_eq, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, h₁.trace_sub_eq_zero h₂ hNotRev, smul_zero]
  have hZ : (Z₁ - Z₂) * (Q₁ - Q₂) = -(Z₁ * Q₂ + Z₂ * Q₁) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, h₁.z_mul_q_eq_zero, h₂.z_mul_q_eq_zero]
    abel
  have halg :
      (phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) * (Q₁ - Q₂) -
        (Z₁ * Q₂ + Z₂ * Q₁) =
        (phiMatrix H Q₁ - psiMatrix G Q₁ + Z₁) * (Q₁ - Q₂) -
          (phiMatrix H Q₂ - psiMatrix G Q₂ + Z₂) * (Q₁ - Q₂) := by
    calc (phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) * (Q₁ - Q₂) -
          (Z₁ * Q₂ + Z₂ * Q₁)
        = (phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) * (Q₁ - Q₂) +
            (Z₁ - Z₂) * (Q₁ - Q₂) := by rw [hZ, sub_eq_add_neg]
      _ = (phiMatrix H Q₁ - psiMatrix G Q₁ + Z₁) * (Q₁ - Q₂) -
            (phiMatrix H Q₂ - psiMatrix G Q₂ + Z₂) * (Q₁ - Q₂) := by
          simp only [← Matrix.add_mul, ← Matrix.sub_mul]
          congr 1; abel
  rw [← Matrix.trace_sub, halg, Matrix.trace_sub, htr₁, htr₂, sub_self]

/-- Real part of the fundamental KKT difference trace equation:
$\mathrm{Re}\,\mathrm{tr}\bigl((\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)\bigr) -
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_2 \mathbf{Q}_1 + \mathbf{Z}_1 \mathbf{Q}_2) = 0$. -/
theorem IsKKTPoint.re_trace_diff_mul_sub_sub_trace_z_eq_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    (((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re = 0 := by
  have h := congrArg Complex.re (h₁.trace_diff_mul_sub_sub_trace_z_eq_zero h₂ hNotRev)
  rw [add_comm (Z₂ * Q₁) (Z₁ * Q₂)]
  simpa only [Complex.sub_re, Complex.zero_re] using h

omit [DecidableEq Nt] [Fintype Ne] [DecidableEq Ne] in
/-- Difference of $\boldsymbol{\Phi}(\mathbf{Q}_1)$ and $\boldsymbol{\Phi}(\mathbf{Q}_2)$ factored
through the difference of resolvents:
$\boldsymbol{\Phi}(\mathbf{Q}_1) - \boldsymbol{\Phi}(\mathbf{Q}_2) =
\mathbf{H}^\dagger \bigl((\mathbf{I} + \mathbf{H}\mathbf{Q}_1 \mathbf{H}^\dagger)^{-1} -
(\mathbf{I} + \mathbf{H}\mathbf{Q}_2 \mathbf{H}^\dagger)^{-1}\bigr)\mathbf{H}$. -/
theorem phiMatrix_sub_phiMatrix_raw (H : Matrix Nr Nt ℂ) (Q₁ Q₂ : Matrix Nt Nt ℂ) :
    phiMatrix H Q₁ - phiMatrix H Q₂ =
      Hᴴ * ((1 + H * Q₁ * Hᴴ)⁻¹ - (1 + H * Q₂ * Hᴴ)⁻¹) * H := by
  simp only [phiMatrix_def, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq Nt] [Fintype Ne] [DecidableEq Ne] in
/-- **Resolvent difference identity for $\boldsymbol{\Phi}$**: for $\mathbf{Q}_1 \succeq \mathbf{0}$
and $\mathbf{Q}_2 \succeq \mathbf{0}$,
$\boldsymbol{\Phi}(\mathbf{Q}_1) - \boldsymbol{\Phi}(\mathbf{Q}_2) =
\boldsymbol{\Phi}(\mathbf{Q}_1)(\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Phi}(\mathbf{Q}_2)$. -/
theorem phiMatrix_sub_phiMatrix (H : Matrix Nr Nt ℂ) {Q₁ Q₂ : Matrix Nt Nt ℂ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    phiMatrix H Q₁ - phiMatrix H Q₂ =
      phiMatrix H Q₁ * (Q₂ - Q₁) * phiMatrix H Q₂ := by
  have hU₁ : IsUnit (1 + H * Q₁ * Hᴴ) := isUnit_one_add_mul_conjTranspose H hQ₁
  have hU₂ : IsUnit (1 + H * Q₂ * Hᴴ) := isUnit_one_add_mul_conjTranspose H hQ₂
  have hdiff : (1 + H * Q₂ * Hᴴ) - (1 + H * Q₁ * Hᴴ) = H * (Q₂ - Q₁) * Hᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [phiMatrix_sub_phiMatrix_raw, Matrix.inv_sub_inv_eq_inv_mul_sub_mul_inv hU₂ hU₁, hdiff]
  simp only [phiMatrix_def, Matrix.mul_assoc]

omit [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] in
/-- **Resolvent difference identity for $\boldsymbol{\Psi}$**: for $\mathbf{Q}_1 \succeq \mathbf{0}$
and $\mathbf{Q}_2 \succeq \mathbf{0}$,
$\boldsymbol{\Psi}(\mathbf{Q}_1) - \boldsymbol{\Psi}(\mathbf{Q}_2) =
\boldsymbol{\Psi}(\mathbf{Q}_1)(\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}(\mathbf{Q}_2)$. -/
theorem psiMatrix_sub_psiMatrix (G : Matrix Ne Nt ℂ) {Q₁ Q₂ : Matrix Nt Nt ℂ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    psiMatrix G Q₁ - psiMatrix G Q₂ =
      psiMatrix G Q₁ * (Q₂ - Q₁) * psiMatrix G Q₂ :=
  phiMatrix_sub_phiMatrix G hQ₁ hQ₂

/-- At two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$,
$\boldsymbol{\Phi}(\mathbf{Q}_1) - \boldsymbol{\Phi}(\mathbf{Q}_2) =
(\boldsymbol{\Psi}(\mathbf{Q}_1) + \lambda_1 \mathbf{I} - \mathbf{Z}_1)
(\mathbf{Q}_2 - \mathbf{Q}_1)
(\boldsymbol{\Psi}(\mathbf{Q}_2) + \lambda_2 \mathbf{I} - \mathbf{Z}_2)$. -/
theorem IsKKTPoint.phiMatrix_sub_phiMatrix_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    phiMatrix H Q₁ - phiMatrix H Q₂ =
      (psiMatrix G Q₁ + (lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * (Q₂ - Q₁) *
        (psiMatrix G Q₂ + (lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) := by
  rw [phiMatrix_sub_phiMatrix H h₁.q_posSemidef h₂.q_posSemidef, h₁.phiMatrix_eq, h₂.phiMatrix_eq]

/-- **Gradient difference expansion at two KKT points**:
$(\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2) - (\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2) =
\boldsymbol{\Psi}_1(\mathbf{Q}_2 - \mathbf{Q}_1)(\lambda_2 \mathbf{I} - \mathbf{Z}_2) +
(\lambda_1 \mathbf{I} - \mathbf{Z}_1)(\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}_2 +
(\lambda_1 \mathbf{I} - \mathbf{Z}_1)(\mathbf{Q}_2 - \mathbf{Q}_1)
(\lambda_2 \mathbf{I} - \mathbf{Z}_2)$. -/
theorem IsKKTPoint.phi_sub_psi_diff_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    (phiMatrix H Q₁ - phiMatrix H Q₂) - (psiMatrix G Q₁ - psiMatrix G Q₂) =
      psiMatrix G Q₁ * (Q₂ - Q₁) * ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) +
        ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * (Q₂ - Q₁) * psiMatrix G Q₂ +
        ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * (Q₂ - Q₁) *
          ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) := by
  rw [h₁.phiMatrix_sub_phiMatrix_eq h₂, psiMatrix_sub_psiMatrix G h₁.q_posSemidef h₂.q_posSemidef]
  have hL :
      psiMatrix G Q₁ + (lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁ =
        psiMatrix G Q₁ + ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) := by abel
  have hR :
      psiMatrix G Q₂ + (lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂ =
        psiMatrix G Q₂ + ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) := by abel
  rw [hL, hR]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

/-- **Expanded trace identity for $(\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)$**:
at any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$,
$\mathrm{tr}\bigl((\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)\bigr) =
\mathrm{tr}\bigl((\lambda_1 \mathbf{Q}_1 + \boldsymbol{\Psi}_1 \mathbf{Q}_1)
\mathbf{Z}_2 \mathbf{Q}_1\bigr) +
\mathrm{tr}\bigl((\lambda_2 \mathbf{Q}_2 + \boldsymbol{\Psi}_2 \mathbf{Q}_2)
\mathbf{Z}_1 \mathbf{Q}_2\bigr) -
\lambda_1 \mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}_2
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr) -
\lambda_2 \mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}_1
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr) -
\lambda_1 \lambda_2 \mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr)$. -/
theorem IsKKTPoint.trace_phi_sub_psi_diff_mul_sub_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    ((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace =
      (((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace +
        (((lam₂ : ℂ) • Q₂ + psiMatrix G Q₂ * Q₂) * Z₁ * Q₂).trace -
        (lam₁ : ℂ) * ((Q₂ - Q₁) * psiMatrix G Q₂ * (Q₂ - Q₁)).trace -
        (lam₂ : ℂ) * ((Q₂ - Q₁) * psiMatrix G Q₁ * (Q₂ - Q₁)).trace -
        (lam₁ : ℂ) * (lam₂ : ℂ) * ((Q₂ - Q₁) * (Q₂ - Q₁)).trace := by
  let Ψ₁ : Matrix Nt Nt ℂ := psiMatrix G Q₁
  let Ψ₂ : Matrix Nt Nt ℂ := psiMatrix G Q₂
  let Δ : Matrix Nt Nt ℂ := Q₂ - Q₁
  have hQ₁_sub_Q₂ : Q₁ - Q₂ = -Δ := (neg_sub Q₂ Q₁).symm
  have hZ₁Δ : Z₁ * Δ = Z₁ * Q₂ := by
    rw [Matrix.mul_sub, h₁.z_mul_q_eq_zero, sub_zero]
  have hfac₁ : ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ = (lam₁ : ℂ) • Δ - Z₁ * Q₂ := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hZ₁Δ]
  have hZ₂_sub : Z₂ * (Q₁ - Q₂) = Z₂ * Q₁ := by
    rw [Matrix.mul_sub, h₂.z_mul_q_eq_zero, sub_zero]
  have hfac₂ :
      ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂) =
        -((lam₂ : ℂ) • Δ) - Z₂ * Q₁ := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hZ₂_sub, hQ₁_sub_Q₂, smul_neg]
  have hΔZ₂ : Δ * (Z₂ * Q₁) = -(Q₁ * Z₂ * Q₁) := by
    rw [Matrix.sub_mul, ← Matrix.mul_assoc Q₂ Z₂ Q₁, h₂.comp_slack_matrix, Matrix.zero_mul,
      zero_sub, Matrix.mul_assoc]
  have hZ₁Q₂Z₂ : Z₁ * Q₂ * (Z₂ * Q₁) = 0 := by
    rw [Matrix.mul_assoc Z₁ Q₂ (Z₂ * Q₁), ← Matrix.mul_assoc Q₂ Z₂ Q₁, h₂.comp_slack_matrix,
      Matrix.zero_mul, Matrix.mul_zero]
  have hterm₁ :
      (Ψ₁ * Δ * ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)).trace =
        (Ψ₁ * Q₁ * Z₂ * Q₁).trace - (lam₂ : ℂ) * (Δ * Ψ₁ * Δ).trace := by
    have hmul :
        Ψ₁ * Δ * ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂) =
          Ψ₁ * Q₁ * Z₂ * Q₁ - (lam₂ : ℂ) • (Ψ₁ * Δ * Δ) := by
      calc Ψ₁ * Δ * ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)
          = Ψ₁ * (Δ * (((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂))) := by
            simp only [Matrix.mul_assoc]
        _ = -((lam₂ : ℂ) • (Ψ₁ * (Δ * Δ))) - Ψ₁ * (Δ * (Z₂ * Q₁)) := by
            rw [hfac₂, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_neg,
              Matrix.mul_smul, Matrix.mul_smul]
        _ = Ψ₁ * Q₁ * Z₂ * Q₁ - (lam₂ : ℂ) • (Ψ₁ * Δ * Δ) := by
            rw [hΔZ₂, Matrix.mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
            simp only [Matrix.mul_assoc]
    have htr_cyc : (Ψ₁ * Δ * Δ).trace = (Δ * Ψ₁ * Δ).trace := by
      rw [Matrix.trace_mul_comm (Ψ₁ * Δ) Δ, ← Matrix.mul_assoc]
    rw [hmul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_cyc]
  have hterm₂ :
      (((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ * Ψ₂ * (Q₁ - Q₂)).trace =
        (Ψ₂ * Q₂ * Z₁ * Q₂).trace - (lam₁ : ℂ) * (Δ * Ψ₂ * Δ).trace := by
    have hmul :
        ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ * Ψ₂ * (Q₁ - Q₂) =
          Z₁ * Q₂ * Ψ₂ * Δ - (lam₁ : ℂ) • (Δ * Ψ₂ * Δ) := by
      rw [hfac₁, hQ₁_sub_Q₂]
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_neg]
      abel
    have htr_cyc : (Z₁ * Q₂ * Ψ₂ * Δ).trace = (Ψ₂ * Q₂ * Z₁ * Q₂).trace := by
      calc (Z₁ * Q₂ * Ψ₂ * Δ).trace
          = (Δ * (Z₁ * Q₂ * Ψ₂)).trace := Matrix.trace_mul_comm _ _
        _ = (((Q₂ - Q₁) * Z₁) * Q₂ * Ψ₂).trace := by simp only [Δ, Matrix.mul_assoc]
        _ = (Q₂ * Z₁ * Q₂ * Ψ₂).trace := by
            rw [Matrix.sub_mul, h₁.comp_slack_matrix, sub_zero]
        _ = (Ψ₂ * (Q₂ * Z₁ * Q₂)).trace := Matrix.trace_mul_comm _ _
        _ = (Ψ₂ * Q₂ * Z₁ * Q₂).trace := by simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_cyc]
  have hterm₃ :
      (((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ *
        ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)).trace =
        ((lam₁ : ℂ) • Q₁ * Z₂ * Q₁).trace + ((lam₂ : ℂ) • Q₂ * Z₁ * Q₂).trace -
          (lam₁ : ℂ) * (lam₂ : ℂ) * (Δ * Δ).trace := by
    have hmul :
        ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ *
          ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂) =
          ((lam₁ : ℂ) • Q₁ * Z₂ * Q₁) + (lam₂ : ℂ) • (Z₁ * Q₂ * Δ) -
            ((lam₁ : ℂ) * (lam₂ : ℂ)) • (Δ * Δ) := by
      calc ((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ *
            ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)
          = (((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ) *
              (((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)) := by
            simp only [Matrix.mul_assoc]
        _ = ((lam₁ : ℂ) • Δ - Z₁ * Q₂) * (-((lam₂ : ℂ) • Δ) - Z₂ * Q₁) := by
            rw [hfac₁, hfac₂]
        _ = ((lam₁ : ℂ) • Q₁ * Z₂ * Q₁) + (lam₂ : ℂ) • (Z₁ * Q₂ * Δ) -
              ((lam₁ : ℂ) * (lam₂ : ℂ)) • (Δ * Δ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.smul_mul,
              Matrix.mul_smul, smul_sub, smul_neg, smul_smul, mul_comm (lam₂ : ℂ) (lam₁ : ℂ),
              hΔZ₂, hZ₁Q₂Z₂, Matrix.mul_assoc]
            abel
    have htr_cyc : (lam₂ : ℂ) * (Z₁ * Q₂ * Δ).trace = ((lam₂ : ℂ) • Q₂ * Z₁ * Q₂).trace := by
      have h1 : (Z₁ * Q₂ * Δ).trace = (Q₂ * Z₁ * Q₂).trace := by
        calc (Z₁ * Q₂ * Δ).trace
            = (Δ * (Z₁ * Q₂)).trace := Matrix.trace_mul_comm _ _
          _ = (((Q₂ - Q₁) * Z₁) * Q₂).trace := by simp only [Δ, Matrix.mul_assoc]
          _ = (Q₂ * Z₁ * Q₂).trace := by rw [Matrix.sub_mul, h₁.comp_slack_matrix, sub_zero]
      rw [h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hmul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr_cyc]
  rw [h₁.phi_sub_psi_diff_eq h₂, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_add]
  change (Ψ₁ * Δ * ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)).trace +
      (((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ * Ψ₂ * (Q₁ - Q₂)).trace +
      (((lam₁ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₁) * Δ *
        ((lam₂ : ℂ) • (1 : Matrix Nt Nt ℂ) - Z₂) * (Q₁ - Q₂)).trace = _
  rw [hterm₁, hterm₂, hterm₃]
  simp only [Ψ₁, Ψ₂, Δ, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Real part of the expanded trace identity for
$(\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)$ at two KKT points. -/
theorem IsKKTPoint.re_trace_phi_sub_psi_diff_mul_sub_eq {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    (((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace).re =
      ((((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace).re +
        ((((lam₂ : ℂ) • Q₂ + psiMatrix G Q₂ * Q₂) * Z₁ * Q₂).trace).re -
        lam₁ * (((Q₂ - Q₁) * psiMatrix G Q₂ * (Q₂ - Q₁)).trace).re -
        lam₂ * (((Q₂ - Q₁) * psiMatrix G Q₁ * (Q₂ - Q₁)).trace).re -
        lam₁ * lam₂ * (((Q₂ - Q₁) * (Q₂ - Q₁)).trace).re := by
  have h := congrArg Complex.re (h₁.trace_phi_sub_psi_diff_mul_sub_eq h₂)
  simpa only [← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- At any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$, multiplying the stationarity condition by
$\mathbf{Q}$ on the right and using $\mathbf{Z}\mathbf{Q} = \mathbf{0}$ yields
$\lambda \mathbf{Q} + \boldsymbol{\Psi}(\mathbf{Q})\mathbf{Q} =
\boldsymbol{\Phi}(\mathbf{Q})\mathbf{Q}$. -/
theorem IsKKTPoint.lam_smul_add_psiMatrix_mul_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    (lam : ℂ) • Q + psiMatrix G Q * Q = phiMatrix H Q * Q := by
  rw [h.phiMatrix_eq, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    h.z_mul_q_eq_zero, sub_zero, add_comm]

omit [DecidableEq Nt] in
/-- **Dual Woodbury capacitance positive semidefiniteness**: for any positive semidefinite
covariance matrix $\mathbf{Q} \succeq \mathbf{0}$ and channel matrix $\mathbf{H}$,
$\mathbf{Q} - \mathbf{Q}\boldsymbol{\Phi}(\mathbf{Q})\mathbf{Q} =
\mathbf{Q}^{1/2}\bigl(\mathbf{I} + \mathbf{Q}^{1/2}\mathbf{H}^\dagger \mathbf{H}
\mathbf{Q}^{1/2}\bigr)^{-1}\mathbf{Q}^{1/2} \succeq \mathbf{0}$. -/
theorem posSemidef_sub_mul_phiMatrix_mul (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) :
    (Q - Q * phiMatrix H Q * Q).PosSemidef := by
  classical
  let R : Matrix Nt Nt ℂ := CFC.sqrt Q
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  let A : Matrix Nr Nt ℂ := H * R
  have hA_conj : Aᴴ = R * Hᴴ := by
    rw [Matrix.conjTranspose_mul, hR_herm.eq]
  have hAA : A * Aᴴ = H * Q * Hᴴ := by
    calc A * Aᴴ = H * (R * R) * Hᴴ := by rw [hA_conj]; simp only [A, Matrix.mul_assoc]
      _ = H * Q * Hᴴ := by rw [hRR]
  have hM : IsUnit ((1 : Matrix Nr Nr ℂ) + A * (1 : Matrix Nt Nt ℂ) * Aᴴ) := by
    simpa only [Matrix.mul_one, hAA] using isUnit_one_add_mul_conjTranspose H hQ
  have hcap := Matrix.woodbury_capacitance_inv_eq_sub (A₁ := (1 : Matrix Nr Nr ℂ))
    (A₂ := A) (A₃ := (1 : Matrix Nt Nt ℂ)) (A₄ := Aᴴ) isUnit_one isUnit_one hM
  simp only [inv_one, Matrix.mul_one, Matrix.one_mul, hAA] at hcap
  have hfac : Q - Q * phiMatrix H Q * Q = Rᴴ * ((1 : Matrix Nt Nt ℂ) + Aᴴ * A)⁻¹ * R := by
    rw [hcap, hR_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR]
    congr 1
    calc Q * phiMatrix H Q * Q
        = (R * R) * (Hᴴ * (1 + H * Q * Hᴴ)⁻¹ * H) * (R * R) := by rw [hRR]; rfl
      _ = R * (Aᴴ * (1 + H * Q * Hᴴ)⁻¹ * A) * R := by
          simp only [A, hA_conj, Matrix.mul_assoc]
  rw [hfac]
  exact (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)).inv.posSemidef.conjTranspose_mul_mul_same R

/-- **Trace inequality for cross complementary-slackness terms**: at any two KKT points
$(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and $(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$,
$\mathrm{Re}\,\mathrm{tr}\bigl((\lambda_1 \mathbf{Q}_1 + \boldsymbol{\Psi}_1 \mathbf{Q}_1)
\mathbf{Z}_2 \mathbf{Q}_1\bigr) - \mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_2 \mathbf{Q}_1) \le 0$. -/
theorem IsKKTPoint.re_trace_lam_add_psi_mul_z_sub_le_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    ((((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace).re -
      ((Z₂ * Q₁).trace).re ≤ 0 := by
  rw [h₁.lam_smul_add_psiMatrix_mul_eq]
  have hcyc : (phiMatrix H Q₁ * Q₁ * Z₂ * Q₁).trace =
      (Z₂ * (Q₁ * phiMatrix H Q₁ * Q₁)).trace := by
    calc (phiMatrix H Q₁ * Q₁ * Z₂ * Q₁).trace
        = (Q₁ * (phiMatrix H Q₁ * Q₁ * Z₂)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q₁ * phiMatrix H Q₁ * Q₁) * Z₂).trace := by simp only [Matrix.mul_assoc]
      _ = (Z₂ * (Q₁ * phiMatrix H Q₁ * Q₁)).trace := Matrix.trace_mul_comm _ _
  have hnonneg :
      0 ≤ ((Z₂ * (Q₁ - Q₁ * phiMatrix H Q₁ * Q₁)).trace).re :=
    h₂.z_posSemidef.hermTraceInner_nonneg (posSemidef_sub_mul_phiMatrix_mul H h₁.q_posSemidef)
  rw [hcyc]
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnonneg
  linarith

/-- Symmetric sum of the cross complementary-slackness trace bounds at two KKT points:
$\mathrm{Re}\,\mathrm{tr}\bigl((\lambda_1 \mathbf{Q}_1 + \boldsymbol{\Psi}_1 \mathbf{Q}_1)
\mathbf{Z}_2 \mathbf{Q}_1\bigr) +
\mathrm{Re}\,\mathrm{tr}\bigl((\lambda_2 \mathbf{Q}_2 + \boldsymbol{\Psi}_2 \mathbf{Q}_2)
\mathbf{Z}_1 \mathbf{Q}_2\bigr) -
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_2 \mathbf{Q}_1 + \mathbf{Z}_1 \mathbf{Q}_2) \le 0$. -/
theorem IsKKTPoint.re_trace_sum_lam_add_psi_mul_z_sub_le_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    ((((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace).re +
      ((((lam₂ : ℂ) • Q₂ + psiMatrix G Q₂ * Q₂) * Z₁ * Q₂).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re ≤ 0 := by
  have h12 := h₁.re_trace_lam_add_psi_mul_z_sub_le_zero h₂
  have h21 := h₂.re_trace_lam_add_psi_mul_z_sub_le_zero h₁
  rw [Matrix.trace_add, Complex.add_re]
  linarith

omit [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] in
/-- For any $\mathbf{Q}_1 \succeq \mathbf{0}$, $\mathbf{Q}_2 \succeq \mathbf{0}$, and
$\mathbf{Q} \succeq \mathbf{0}$,
$(\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}(\mathbf{Q})(\mathbf{Q}_2 - \mathbf{Q}_1)
\succeq \mathbf{0}$ and its trace has nonnegative real part. -/
theorem re_trace_sub_mul_psiMatrix_mul_sub_nonneg (G : Matrix Ne Nt ℂ)
    {Q₁ Q₂ Q : Matrix Nt Nt ℂ} (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef)
    (hQ : Q.PosSemidef) :
    0 ≤ (((Q₂ - Q₁) * psiMatrix G Q * (Q₂ - Q₁)).trace).re := by
  have hΔ : (Q₂ - Q₁).IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  have hpsd : ((Q₂ - Q₁)ᴴ * psiMatrix G Q * (Q₂ - Q₁)).PosSemidef :=
    (posSemidef_psiMatrix G hQ).conjTranspose_mul_mul_same (Q₂ - Q₁)
  rw [hΔ.eq] at hpsd
  exact PosSemidef.trace_re_nonneg hpsd

omit [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne] in
/-- For any $\mathbf{Q}_1 \succeq \mathbf{0}$ and $\mathbf{Q}_2 \succeq \mathbf{0}$,
$(\mathbf{Q}_2 - \mathbf{Q}_1)(\mathbf{Q}_2 - \mathbf{Q}_1) \succeq \mathbf{0}$ and its trace has
nonnegative real part. -/
theorem re_trace_sub_mul_sub_nonneg {Q₁ Q₂ : Matrix Nt Nt ℂ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    0 ≤ (((Q₂ - Q₁) * (Q₂ - Q₁)).trace).re := by
  have hΔ : (Q₂ - Q₁).IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  have hpsd : ((Q₂ - Q₁)ᴴ * (Q₂ - Q₁)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (Q₂ - Q₁)
  rw [hΔ.eq] at hpsd
  exact PosSemidef.trace_re_nonneg hpsd

omit [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne] in
/-- For any $\mathbf{Q}_1 \succeq \mathbf{0}$ and $\mathbf{Q}_2 \succeq \mathbf{0}$ with
$\mathbf{Q}_1 \ne \mathbf{Q}_2$,
$\mathrm{Re}\,\mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr)
> 0$. -/
theorem re_trace_sub_mul_sub_pos_of_ne {Q₁ Q₂ : Matrix Nt Nt ℂ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hne : Q₁ ≠ Q₂) :
    0 < (((Q₂ - Q₁) * (Q₂ - Q₁)).trace).re := by
  refine lt_of_le_of_ne (re_trace_sub_mul_sub_nonneg hQ₁ hQ₂) fun h0 ↦ hne ?_
  have hΔ : (Q₂ - Q₁).IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  have hpsd : ((Q₂ - Q₁)ᴴ * (Q₂ - Q₁)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (Q₂ - Q₁)
  have htr0 : (((Q₂ - Q₁)ᴴ * (Q₂ - Q₁)).trace).re = 0 := by
    rw [hΔ.eq]; exact h0.symm
  have hmul0 : (Q₂ - Q₁)ᴴ * (Q₂ - Q₁) = 0 :=
    (PosSemidef.trace_re_eq_zero_iff hpsd).mp htr0
  have hsub0 : Q₂ - Q₁ = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hmul0, Matrix.trace_zero])
  exact (sub_eq_zero.mp hsub0).symm

/-- Nonpositivity of the full expanded trace difference at any two KKT points:
$\mathrm{Re}\,\mathrm{tr}\bigl((\lambda_1 \mathbf{Q}_1 + \boldsymbol{\Psi}_1 \mathbf{Q}_1)
\mathbf{Z}_2 \mathbf{Q}_1\bigr) +
\mathrm{Re}\,\mathrm{tr}\bigl((\lambda_2 \mathbf{Q}_2 + \boldsymbol{\Psi}_2 \mathbf{Q}_2)
\mathbf{Z}_1 \mathbf{Q}_2\bigr) -
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_2 \mathbf{Q}_1 + \mathbf{Z}_1 \mathbf{Q}_2) -
\lambda_1 \mathrm{Re}\,\mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}_2
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr) -
\lambda_2 \mathrm{Re}\,\mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)\boldsymbol{\Psi}_1
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr) -
\lambda_1 \lambda_2 \mathrm{Re}\,\mathrm{tr}\bigl((\mathbf{Q}_2 - \mathbf{Q}_1)
(\mathbf{Q}_2 - \mathbf{Q}_1)\bigr) \le 0$. -/
theorem IsKKTPoint.re_trace_rhs_le_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    ((((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace).re +
      ((((lam₂ : ℂ) • Q₂ + psiMatrix G Q₂ * Q₂) * Z₁ * Q₂).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re -
      lam₁ * (((Q₂ - Q₁) * psiMatrix G Q₂ * (Q₂ - Q₁)).trace).re -
      lam₂ * (((Q₂ - Q₁) * psiMatrix G Q₁ * (Q₂ - Q₁)).trace).re -
      lam₁ * lam₂ * (((Q₂ - Q₁) * (Q₂ - Q₁)).trace).re ≤ 0 := by
  have hsum := h₁.re_trace_sum_lam_add_psi_mul_z_sub_le_zero h₂
  have hΨ₂ := mul_nonneg h₁.lam_nonneg
    (re_trace_sub_mul_psiMatrix_mul_sub_nonneg G h₁.q_posSemidef h₂.q_posSemidef h₂.q_posSemidef)
  have hΨ₁ := mul_nonneg h₂.lam_nonneg
    (re_trace_sub_mul_psiMatrix_mul_sub_nonneg G h₁.q_posSemidef h₂.q_posSemidef h₁.q_posSemidef)
  have hΔ := mul_nonneg (mul_nonneg h₁.lam_nonneg h₂.lam_nonneg)
    (re_trace_sub_mul_sub_nonneg h₁.q_posSemidef h₂.q_posSemidef)
  linarith

/-- Nonpositivity of the left-hand side of the fundamental KKT difference trace equation:
$\mathrm{Re}\,\mathrm{tr}\bigl((\boldsymbol{\Phi}_1 - \boldsymbol{\Phi}_2 -
(\boldsymbol{\Psi}_1 - \boldsymbol{\Psi}_2))(\mathbf{Q}_1 - \mathbf{Q}_2)\bigr) -
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_2 \mathbf{Q}_1 + \mathbf{Z}_1 \mathbf{Q}_2) \le 0$. -/
theorem IsKKTPoint.re_trace_diff_sub_trace_z_le_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂) :
    (((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re ≤ 0 := by
  linarith [h₁.re_trace_phi_sub_psi_diff_mul_sub_eq h₂, h₁.re_trace_rhs_le_zero h₂]

/-- Strict negativity of the expanded trace difference when $\mathbf{Q}_1 \ne \mathbf{Q}_2$ and
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite. -/
theorem IsKKTPoint.re_trace_rhs_lt_zero_of_ne {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hne : Q₁ ≠ Q₂) :
    ((((lam₁ : ℂ) • Q₁ + psiMatrix G Q₁ * Q₁) * Z₂ * Q₁).trace).re +
      ((((lam₂ : ℂ) • Q₂ + psiMatrix G Q₂ * Q₂) * Z₁ * Q₂).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re -
      lam₁ * (((Q₂ - Q₁) * psiMatrix G Q₂ * (Q₂ - Q₁)).trace).re -
      lam₂ * (((Q₂ - Q₁) * psiMatrix G Q₁ * (Q₂ - Q₁)).trace).re -
      lam₁ * lam₂ * (((Q₂ - Q₁) * (Q₂ - Q₁)).trace).re < 0 := by
  have hsum := h₁.re_trace_sum_lam_add_psi_mul_z_sub_le_zero h₂
  have hΨ₂ := mul_nonneg h₁.lam_nonneg
    (re_trace_sub_mul_psiMatrix_mul_sub_nonneg G h₁.q_posSemidef h₂.q_posSemidef h₂.q_posSemidef)
  have hΨ₁ := mul_nonneg h₂.lam_nonneg
    (re_trace_sub_mul_psiMatrix_mul_sub_nonneg G h₁.q_posSemidef h₂.q_posSemidef h₁.q_posSemidef)
  have hΔ := mul_pos (mul_pos (h₁.lam_pos hNotRev) (h₂.lam_pos hNotRev))
    (re_trace_sub_mul_sub_pos_of_ne h₁.q_posSemidef h₂.q_posSemidef hne)
  linarith

/-- Strict negativity of the left-hand side of the fundamental KKT difference trace equation when
$\mathbf{Q}_1 \ne \mathbf{Q}_2$ and $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$
is not negative semidefinite. -/
theorem IsKKTPoint.re_trace_diff_sub_trace_z_lt_zero_of_ne {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hne : Q₁ ≠ Q₂) :
    (((phiMatrix H Q₁ - phiMatrix H Q₂ - (psiMatrix G Q₁ - psiMatrix G Q₂)) *
        (Q₁ - Q₂)).trace).re -
      ((Z₂ * Q₁ + Z₁ * Q₂).trace).re < 0 := by
  linarith [h₁.re_trace_phi_sub_psi_diff_mul_sub_eq h₂,
    h₁.re_trace_rhs_lt_zero_of_ne h₂ hNotRev hne]

/-- **Primal KKT uniqueness**: if $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$
is not negative semidefinite, then any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$
and $(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ have identical primal covariance matrix
$\mathbf{Q}_1 = \mathbf{Q}_2$. -/
theorem IsKKTPoint.eq_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) :
    Q₁ = Q₂ := by
  by_contra hne
  exact (h₁.re_trace_diff_sub_trace_z_lt_zero_of_ne h₂ hNotRev hne).ne
    (h₁.re_trace_diff_mul_sub_sub_trace_z_eq_zero h₂ hNotRev)

/-- At any KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$,
$\nabla C_s(\mathbf{Q})\mathbf{Q} = \lambda \mathbf{Q}$. -/
theorem IsKKTPoint.secrecyGrad_mul_self_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    secrecyGrad H G Q * Q = (lam : ℂ) • Q := by
  rw [h.secrecyGrad_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h.z_mul_q_eq_zero,
    sub_zero]

/-- If $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite
and $P_T > 0$, then any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ have identical power multiplier
$\lambda_1 = \lambda_2$. -/
theorem IsKKTPoint.lam_eq_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    lam₁ = lam₂ := by
  have hQ : Q₁ = Q₂ := h₁.eq_of_not_isReverseDegradedChannel h₂ hNotRev
  have hsmul : (lam₁ : ℂ) • Q₁ = (lam₂ : ℂ) • Q₁ := by
    rw [← h₁.secrecyGrad_mul_self_eq, hQ, h₂.secrecyGrad_mul_self_eq]
  have htr : lam₁ * (Q₁.trace).re = lam₂ * (Q₁.trace).re := by
    have htrC := congrArg (fun M : Matrix Nt Nt ℂ ↦ (M.trace).re) hsmul
    simpa only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using htrC
  rw [h₁.trace_re_eq hNotRev] at htr
  exact mul_right_cancel₀ hP.ne' htr

/-- If $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite
and $P_T > 0$, then any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ have identical dual semidefinite multiplier
$\mathbf{Z}_1 = \mathbf{Z}_2$. -/
theorem IsKKTPoint.z_eq_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    Z₁ = Z₂ := by
  have hQ : Q₁ = Q₂ := h₁.eq_of_not_isReverseDegradedChannel h₂ hNotRev
  have hlam : lam₁ = lam₂ := h₁.lam_eq_of_not_isReverseDegradedChannel h₂ hNotRev hP
  rw [eq_sub_of_add_eq' h₁.secrecyGrad_add_z_eq, eq_sub_of_add_eq' h₂.secrecyGrad_add_z_eq, hQ,
    hlam]

/-- **Full KKT triple uniqueness**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then any two KKT points $(\mathbf{Q}_1, \mathbf{Z}_1, \lambda_1)$ and
$(\mathbf{Q}_2, \mathbf{Z}_2, \lambda_2)$ satisfy $\mathbf{Q}_1 = \mathbf{Q}_2$,
$\mathbf{Z}_1 = \mathbf{Z}_2$, and $\lambda_1 = \lambda_2$. -/
theorem IsKKTPoint.triple_eq_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} {Q₁ Z₁ Q₂ Z₂ : Matrix Nt Nt ℂ} {lam₁ lam₂ : ℝ}
    (h₁ : IsKKTPoint H G P_T Q₁ Z₁ lam₁) (h₂ : IsKKTPoint H G P_T Q₂ Z₂ lam₂)
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    Q₁ = Q₂ ∧ Z₁ = Z₂ ∧ lam₁ = lam₂ :=
  ⟨h₁.eq_of_not_isReverseDegradedChannel h₂ hNotRev,
    h₁.z_eq_of_not_isReverseDegradedChannel h₂ hNotRev hP,
    h₁.lam_eq_of_not_isReverseDegradedChannel h₂ hNotRev hP⟩

end ResolventAndTraceIdentities

/-! ### 4. Main Theorem 1 Statements and Global Optimality Corollaries -/

section MainTheorem

variable [Fintype Nt] [DecidableEq Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- **Existence and uniqueness of the KKT point**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then the secrecy rate maximization problem has a unique KKT primal covariance matrix
$\mathbf{Q}$. -/
theorem existsUnique_kkt_primal_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    ∃! Q, ∃ Z lam, IsKKTPoint H G P_T Q Z lam := by
  obtain ⟨Q, Z, lam, hKKT, _, _⟩ := exists_globalMax_isKKTPoint H G hP
  refine ⟨Q, ⟨Z, lam, hKKT⟩, ?_⟩
  rintro Q' ⟨Z', lam', hKKT'⟩
  exact hKKT'.eq_of_not_isReverseDegradedChannel hKKT hNotRev

/-- **Existence and uniqueness of the full KKT triple**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then the secrecy rate maximization problem has a unique KKT triple
$(\mathbf{Q}, \mathbf{Z}, \lambda)$. -/
theorem existsUnique_kkt_triple_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    ∃! t : Matrix Nt Nt ℂ × Matrix Nt Nt ℂ × ℝ, IsKKTPoint H G P_T t.1 t.2.1 t.2.2 := by
  obtain ⟨Q, Z, lam, hKKT, _, _⟩ := exists_globalMax_isKKTPoint H G hP
  refine ⟨(Q, Z, lam), hKKT, ?_⟩
  rintro ⟨Q', Z', lam'⟩ hKKT'
  obtain ⟨hQ, hZ, hlam⟩ := hKKT'.triple_eq_of_not_isReverseDegradedChannel hKKT hNotRev hP
  exact Prod.ext hQ (Prod.ext hZ hlam)

omit [DecidableEq Nt] in
/-- **Existence and uniqueness of the first-order stationary point**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then the secrecy rate maximization problem has a unique first-order stationary point
$\mathbf{Q}$ on $\mathcal{Q}(P_T)$. -/
theorem existsUnique_isStationaryPoint_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    ∃! Q, IsStationaryPoint H G P_T Q := by
  classical
  simp_rw [isStationaryPoint_iff_exists_isKKTPoint H G hP]
  exact existsUnique_kkt_primal_of_not_isReverseDegradedChannel hNotRev hP

/-- **Necessary and sufficient KKT optimality conditions**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then a covariance matrix $\mathbf{Q}$ is a global maximizer of `secrecyRate H G` on
$\mathcal{Q}(P_T)$ if and only if $(\mathbf{Q}, \mathbf{Z}, \lambda)$ satisfies the KKT conditions
for some dual multipliers $\mathbf{Z}$ and $\lambda$. -/
theorem isMaxOn_iff_exists_isKKTPoint {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) (Q : Matrix Nt Nt ℂ) :
    Q ∈ feasibleSet P_T ∧ IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q ↔
      ∃ Z lam, IsKKTPoint H G P_T Q Z lam := by
  refine ⟨fun ⟨hQ, hmax⟩ ↦ exists_isKKTPoint_of_isMaxOn H G hP hQ hmax, ?_⟩
  rintro ⟨Z, lam, hKKT⟩
  obtain ⟨Qstar, Zstar, lamstar, hKKTstar, hmaxstar, _⟩ := exists_globalMax_isKKTPoint H G hP
  have hQeq : Q = Qstar := hKKT.eq_of_not_isReverseDegradedChannel hKKTstar hNotRev
  subst hQeq
  exact ⟨hKKTstar.mem_feasibleSet, hmaxstar⟩

omit [DecidableEq Nt] in
/-- **Necessary and sufficient variational stationarity conditions for global optimality**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then $\mathbf{Q}$ is a global maximizer of `secrecyRate H G` on $\mathcal{Q}(P_T)$ if
and only if $\mathbf{Q}$ is a first-order stationary point on $\mathcal{Q}(P_T)$. -/
theorem isMaxOn_iff_isStationaryPoint {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) (Q : Matrix Nt Nt ℂ) :
    Q ∈ feasibleSet P_T ∧ IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q ↔
      IsStationaryPoint H G P_T Q := by
  classical
  rw [isMaxOn_iff_exists_isKKTPoint hNotRev hP Q, isStationaryPoint_iff_exists_isKKTPoint H G hP Q]

omit [DecidableEq Nt] in
/-- **Every local maximizer is globally optimal**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then any local maximizer $\mathbf{Q} \in \mathcal{Q}(P_T)$ of `secrecyRate H G` on
$\mathcal{Q}(P_T)$ is a global maximizer. -/
theorem isMaxOn_of_isLocalMaxOn {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) {Q : Matrix Nt Nt ℂ}
    (hQ : Q ∈ feasibleSet P_T) (hloc : IsLocalMaxOn (secrecyRate H G) (feasibleSet P_T) Q) :
    IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q :=
  ((isMaxOn_iff_isStationaryPoint hNotRev hP Q).mpr (isStationaryPoint_of_isLocalMaxOn hQ hloc)).2

omit [DecidableEq Nt] in
/-- For any feasible covariance matrix $\mathbf{Q} \in \mathcal{Q}(P_T)$,
$C_s(\mathbf{Q}) = C_s(P_T)$ if and only if $\mathbf{Q}$ is a global maximizer of
`secrecyRate H G` on $\mathcal{Q}(P_T)$. -/
theorem secrecyRate_eq_secrecyCapacity_iff_isMaxOn (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T : ℝ} {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    secrecyRate H G Q = secrecyCapacity H G P_T ↔
      IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q := by
  refine ⟨fun hcap Q' hQ' ↦ ?_, fun hmax ↦ ?_⟩
  · exact (le_secrecyCapacity_of_mem_feasibleSet H G hQ').trans hcap.symm.le
  · refine le_antisymm (le_secrecyCapacity_of_mem_feasibleSet H G hQ) ?_
    refine csSup_le (⟨secrecyRate H G Q, Set.mem_image_of_mem _ hQ⟩) ?_
    rintro _ ⟨Q', hQ', rfl⟩
    exact hmax hQ'

/-- **Characterization of capacity-achieving covariance matrices via KKT conditions**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite and
$P_T > 0$, then a feasible covariance matrix $\mathbf{Q} \in \mathcal{Q}(P_T)$ achieves the secrecy
capacity $C_s(P_T)$ if and only if $(\mathbf{Q}, \mathbf{Z}, \lambda)$ is a KKT point for some
$\mathbf{Z}$ and $\lambda$. -/
theorem secrecyRate_eq_secrecyCapacity_iff_exists_isKKTPoint {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T)
    {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    secrecyRate H G Q = secrecyCapacity H G P_T ↔ ∃ Z lam, IsKKTPoint H G P_T Q Z lam := by
  rw [secrecyRate_eq_secrecyCapacity_iff_isMaxOn H G hQ,
    ← isMaxOn_iff_exists_isKKTPoint hNotRev hP Q, and_iff_right hQ]

omit [DecidableEq Nt] in
/-- **Strict positivity of the secrecy capacity**: for $P_T > 0$, if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite, then
$C_s(P_T) > 0$. -/
theorem secrecyCapacity_pos_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) :
    0 < secrecyCapacity H G P_T := by
  classical
  refine lt_of_le_of_ne (secrecyCapacity_nonneg H G hP.le) fun hcap0 ↦ ?_
  have h0_mem : (0 : Matrix Nt Nt ℂ) ∈ feasibleSet P_T := zero_mem_feasibleSet hP.le
  have h0_cap : secrecyRate H G 0 = secrecyCapacity H G P_T := by rw [secrecyRate_zero, hcap0]
  obtain ⟨Z, lam, hKKT0⟩ :=
    (secrecyRate_eq_secrecyCapacity_iff_exists_isKKTPoint hNotRev hP h0_mem).mp h0_cap
  have htr0 := hKKT0.trace_re_eq hNotRev
  simp only [Matrix.trace_zero, Complex.zero_re] at htr0
  exact hP.ne htr0

omit [DecidableEq Nt] in
/-- **Necessary and sufficient condition for positive secrecy capacity**: for $P_T > 0$,
$C_s(P_T) > 0$ if and only if $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is
not negative semidefinite. -/
theorem secrecyCapacity_pos_iff_not_isReverseDegradedChannel (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) {P_T : ℝ} (hP : 0 < P_T) :
    0 < secrecyCapacity H G P_T ↔ ¬ IsReverseDegradedChannel H G :=
  ⟨fun hpos hRev ↦ hpos.ne' (secrecyCapacity_eq_zero_of_isReverseDegradedChannel hRev hP.le),
    fun hNotRev ↦ secrecyCapacity_pos_of_not_isReverseDegradedChannel hNotRev hP⟩

omit [DecidableEq Nt] in
/-- **Necessary and sufficient condition for zero secrecy capacity**: for $P_T > 0$,
$C_s(P_T) = 0$ if and only if the channel $(\mathbf{H}, \mathbf{G})$ is reverse-degraded
($\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} \preceq \mathbf{0}$). -/
theorem secrecyCapacity_eq_zero_iff_isReverseDegradedChannel (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) {P_T : ℝ} (hP : 0 < P_T) :
    secrecyCapacity H G P_T = 0 ↔ IsReverseDegradedChannel H G := by
  refine ⟨fun h0 ↦ ?_, fun hRev ↦ secrecyCapacity_eq_zero_of_isReverseDegradedChannel hRev hP.le⟩
  by_contra hNotRev
  exact (secrecyCapacity_pos_of_not_isReverseDegradedChannel hNotRev hP).ne' h0

end MainTheorem

/-! ### 5. Concrete $2 \times 2$ Non-Degraded and Degraded Channel Witnesses -/

section ConcreteWitnesses

/-- Concrete $2 \times 2$ legitimate channel matrix $\mathbf{H}_{\mathrm{nondeg}} =
\mathrm{diag}(2, 0)$ for a non-degraded MIMO wiretap channel. -/
def H_nondeg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 0]
/-- Definitional equation for `H_nondeg`. -/
theorem H_nondeg_def : H_nondeg = Matrix.diagonal ![2, 0] := rfl

/-- Concrete $2 \times 2$ eavesdropper channel matrix $\mathbf{G}_{\mathrm{nondeg}} =
\mathrm{diag}(0, 1)$ for a non-degraded MIMO wiretap channel. -/
def G_nondeg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
/-- Definitional equation for `G_nondeg`. -/
theorem G_nondeg_def : G_nondeg = Matrix.diagonal ![0, 1] := rfl

/-- The channel `(H_nondeg, G_nondeg)` is not degraded (the $(1, 1)$ entry of
$\mathbf{H}_{\mathrm{nondeg}}^\dagger \mathbf{H}_{\mathrm{nondeg}} -
\mathbf{G}_{\mathrm{nondeg}}^\dagger \mathbf{G}_{\mathrm{nondeg}}$ is $-1 < 0$). -/
theorem not_isDegradedChannel_nondeg : ¬ IsDegradedChannel H_nondeg G_nondeg := by
  intro hD
  have h1 := PosSemidef.diag_re_nonneg hD 1
  have hval : (channelDiff H_nondeg G_nondeg 1 1).re = -1 := by
    simp [channelDiff_def, H_nondeg_def, G_nondeg_def]
  linarith

/-- The channel `(H_nondeg, G_nondeg)` is not reverse-degraded (the $(0, 0)$ entry of
$\mathbf{G}_{\mathrm{nondeg}}^\dagger \mathbf{G}_{\mathrm{nondeg}} -
\mathbf{H}_{\mathrm{nondeg}}^\dagger \mathbf{H}_{\mathrm{nondeg}}$ is $-4 < 0$). -/
theorem not_isReverseDegradedChannel_nondeg : ¬ IsReverseDegradedChannel H_nondeg G_nondeg := by
  intro hR
  have h0 := PosSemidef.diag_re_nonneg hR 0
  have hval : ((G_nondegᴴ * G_nondeg - H_nondegᴴ * H_nondeg) 0 0).re = -4 := by
    simp [H_nondeg_def, G_nondeg_def]; norm_num
  linarith

/-- The concrete $2 \times 2$ MIMO wiretap channel `(H_nondeg, G_nondeg)` is non-degraded
($\mathbf{H}_{\mathrm{nondeg}}^\dagger \mathbf{H}_{\mathrm{nondeg}} -
\mathbf{G}_{\mathrm{nondeg}}^\dagger \mathbf{G}_{\mathrm{nondeg}} = \mathrm{diag}(4, -1)$ is
indefinite). -/
theorem isNonDegradedChannel_nondeg : IsNonDegradedChannel H_nondeg G_nondeg :=
  ⟨not_isDegradedChannel_nondeg, not_isReverseDegradedChannel_nondeg⟩

/-- At unit transmit power $P_T = 1$, the non-degraded $2 \times 2$ MIMO wiretap channel
`(H_nondeg, G_nondeg)` admits a unique KKT point and strictly positive secrecy capacity. -/
theorem existsUnique_kkt_nondeg :
    (∃! Q, ∃ Z lam, IsKKTPoint H_nondeg G_nondeg 1 Q Z lam) ∧
      0 < secrecyCapacity H_nondeg G_nondeg 1 :=
  ⟨existsUnique_kkt_primal_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_nondeg
      zero_lt_one,
    secrecyCapacity_pos_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_nondeg
      zero_lt_one⟩

/-- Concrete $2 \times 2$ legitimate channel matrix $\mathbf{H}_{\mathrm{deg}} =
\mathrm{diag}(2, 1)$ for a degraded MIMO wiretap channel. -/
def H_deg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
/-- Definitional equation for `H_deg`. -/
theorem H_deg_def : H_deg = Matrix.diagonal ![2, 1] := rfl

/-- Concrete $2 \times 2$ eavesdropper channel matrix $\mathbf{G}_{\mathrm{deg}} =
\mathrm{diag}(1, 1)$ for a degraded MIMO wiretap channel. -/
def G_deg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 1]
/-- Definitional equation for `G_deg`. -/
theorem G_deg_def : G_deg = Matrix.diagonal ![1, 1] := rfl

/-- The concrete $2 \times 2$ MIMO wiretap channel `(H_deg, G_deg)` is degraded
($\mathbf{H}_{\mathrm{deg}}^\dagger \mathbf{H}_{\mathrm{deg}} -
\mathbf{G}_{\mathrm{deg}}^\dagger \mathbf{G}_{\mathrm{deg}} = \mathrm{diag}(3, 0) \succeq
\mathbf{0}$). -/
theorem isDegradedChannel_deg : IsDegradedChannel H_deg G_deg := by
  have hdiag : channelDiff H_deg G_deg = Matrix.diagonal ![(3 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [channelDiff_def, H_deg_def, G_deg_def, map_ofNat]
    norm_num
  rw [isDegradedChannel_iff, hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- The degraded channel `(H_deg, G_deg)` is not reverse-degraded. -/
theorem not_isReverseDegradedChannel_deg : ¬ IsReverseDegradedChannel H_deg G_deg := by
  intro hR
  have h0 := PosSemidef.diag_re_nonneg hR 0
  have hval : ((G_degᴴ * G_deg - H_degᴴ * H_deg) 0 0).re = -3 := by
    simp [H_deg_def, G_deg_def]; norm_num
  linarith

/-- At unit transmit power $P_T = 1$, the degraded $2 \times 2$ MIMO wiretap channel
`(H_deg, G_deg)` admits a unique KKT point and strictly positive secrecy capacity. -/
theorem existsUnique_kkt_deg :
    (∃! Q, ∃ Z lam, IsKKTPoint H_deg G_deg 1 Q Z lam) ∧
      0 < secrecyCapacity H_deg G_deg 1 :=
  ⟨existsUnique_kkt_primal_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_deg
      zero_lt_one,
    secrecyCapacity_pos_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_deg
      zero_lt_one⟩

end ConcreteWitnesses

end Papers.arxiv_2105_11415
