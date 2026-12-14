/-
  BADE, L3 – the axial momentum balance reduced to two weaker statements
  ======================================================================

  `Reduction.lean` lists the axial momentum balance (Froude)
      `OpenFroude`  :  `4/9 = 2 ψe (1 - uw)`        (L3)
  as an open statement.  This file replaces it by two separately named
  hypotheses, neither of which is the conclusion in disguise, and proves that
  together (with `BetzCore`) they give L3.  L3 itself is NOT proved here.

  Control volume (per radian): the cylinder `[x₁, x₂] × [0, R]` of the
  meridional plane with `x₁ < 0 < x₂`, `R > 1`; it contains the disc
  `{0} × [0, 1]`.  Fluxes (cf. `Flow.momX`, `Flow.momR`, `Flow.massX`,
  `Flow.massR` in `Balances.lean`):
      end face  `x`:  `∫₀ᴿ r (u² + p)(x, r) dr`      (momentum),  `∫₀ᴿ r u dr` (mass)
      mantle    `R`:  `∫_{x₁}^{x₂} R u v (x, R) dx`  (momentum),  `∫ R v dx`  (mass)
  The force of the disc on the fluid, per radian, is `-(4/9)·(1/2) = -2/9`.

  * `CylinderMomentumBalance F`   (L3a)
      for every such cylinder, net axial momentum flux through the boundary
      `= -2/9`.  It stands in for the divergence theorem across the sheet and
      up to the edge, which `Balances.lean` cannot give (the flux `r (u² + p)`
      jumps across the sheet).  It excludes a concentrated force at the edge.
      It does not mention `ψe`, `uw`, `rw`.

  * `FarFieldDecay F uw rw`   (L3b)
      along a sequence of such cylinders with `x₁ → -∞`, `x₂ → +∞`, `R → ∞`
      the end-face fluxes approach those of the idealised far field
      (upstream `u = 1`, `p = 0`; downstream `u = uw` for `r < rw`, `u = 1`
      outside, `p = 0`), and `u → 1` on the mantle in the integrated sense
      `|u - 1| ≤ η`, `η · ∫ |R v| → 0`.  It does not mention `4/9`.
      The mantle MASS flux is not assumed: it is derived from the stream
      function (`IsStreamFunction.cylinder_mass_balance`), and the mantle
      MOMENTUM flux is derived from it and `u → 1`.  The relation
      `ψe = uw rw² / 2` is not assumed either: it is `psi_e_far_wake`.

  Proved (no `sorry`, no `axiom`):
  * `IsStreamFunction.cylinder_mass_balance`  mass balance of the cylinder,
    across the sheet, from the stream function;
  * `froude_of_momentum_balance`   L3a ∧ L3b ∧ `IsStreamFunction` ∧
    `ψe = uw rw²/2`  ⊢  `4/9 = 2 ψe (1 - uw)`;
  * `BetzCore.psi_e_eq`            `BetzCore ⊢ ψe = uw rw²/2`;
  * `openFroude_of_open`           `OpenMomentumBalance ∧ OpenFarFieldDecay ⊢ OpenFroude`;
  * `BADE_of_open_statements'`     the reduction theorem with L3 replaced by
                                   L3a and L3b (the old theorem is unchanged);
  * `farField_consistent`          algebraic check: the far-field values add up
                                   to `-2/9` exactly at the Betz values
                                   `uw = 1/3`, `rw = √2`.

  Not proved:
  * L3a from `IsBetzFlow`: it needs a divergence theorem on a domain cut by the
    sheet up to the edge, and the absence of a force concentrated at the edge
    (tied to the regularity question L2).
  * L3b: the asymptotics of the outer flow (source-like decay of `p`, `u - 1`,
    `v`) and the far-wake behaviour on the downstream end face.
  * That the two hypotheses hold for any actual flow.  The BADE conjecture
    remains unproved.

  Design choice for L3b: one sequence of cylinders along which all limits are
  taken simultaneously (no order of limits in `x₁`, `x₂`, `R` is imposed).
  This is the weakest form that makes the theorem true: L3a is needed only
  along that sequence.
-/
import Mathlib
import BADE.Reduction

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-! ### Fluxes through the cylinder `[x₁, x₂] × [0, R]` (per radian) -/

/-- Axial momentum flux through the end face at `x`, radius `R`. -/
def Flow.endMom (F : Flow) (x R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, r * (F.u (x, r) * F.u (x, r) + F.p (x, r))

/-- Mass flux through the end face at `x`, radius `R`. -/
def Flow.endMass (F : Flow) (x R : ℝ) : ℝ := ∫ r in (0 : ℝ)..R, r * F.u (x, r)

/-- Axial momentum flux through the mantle `r = R`, `x₁ ≤ x ≤ x₂`. -/
def Flow.mantleMom (F : Flow) (x₁ x₂ R : ℝ) : ℝ := ∫ x in x₁..x₂, R * (F.u (x, R) * F.v (x, R))

/-- Mass flux through the mantle `r = R`, `x₁ ≤ x ≤ x₂`. -/
def Flow.mantleMass (F : Flow) (x₁ x₂ R : ℝ) : ℝ := ∫ x in x₁..x₂, R * F.v (x, R)

/-- A cylinder that contains the disc: `x₁ < 0 < x₂`, `1 < R`. -/
def DiscCylinder (x₁ x₂ R : ℝ) : Prop := x₁ < 0 ∧ 0 < x₂ ∧ 1 < R

/-! ### The two hypotheses -/

/-- **L3a: momentum balance of a cylinder containing the disc.**  For every
cylinder `[x₁, x₂] × [0, R]` with `x₁ < 0 < x₂`, `R > 1`, the net axial
momentum flux through its boundary (end faces with pressure, mantle) equals
the force of the disc on the fluid, `-(4/9)·(1/2) = -2/9` per radian.

This stands in for the divergence theorem on the cylinder cut by the sheet
and the disc, up to the edge.  It asserts in particular that there is no force
concentrated at the edge of the disc (an edge suction force would add a term
here), and that the force-free sheet transmits no axial momentum. -/
def CylinderMomentumBalance (F : Flow) : Prop :=
  ∀ x₁ x₂ R : ℝ, DiscCylinder x₁ x₂ R →
    F.endMom x₂ R - F.endMom x₁ R + F.mantleMom x₁ x₂ R = -(2 / 9 : ℝ)

/-- Regularity on the boundary of the cylinder needed for the mass balance
via the stream function: the three faces lie in the fluid region up to
countable sets, and the mass fluxes are integrable. -/
structure CylinderRegular (F : Flow) (x₁ x₂ R : ℝ) : Prop where
  left : ∃ S : Set ℝ, S.Countable ∧ ∀ r ∈ Ioo 0 R \ S, (x₁, r) ∈ F.region
  right : ∃ S : Set ℝ, S.Countable ∧ ∀ r ∈ Ioo 0 R \ S, (x₂, r) ∈ F.region
  mantle : ∃ S : Set ℝ, S.Countable ∧ ∀ x ∈ Ioo x₁ x₂ \ S, (x, R) ∈ F.region
  int_left : IntervalIntegrable (fun r => r * F.u (x₁, r)) volume 0 R
  int_right : IntervalIntegrable (fun r => r * F.u (x₂, r)) volume 0 R
  int_mantle : IntervalIntegrable (fun x => R * F.v (x, R)) volume x₁ x₂
  int_mantle_mom : IntervalIntegrable (fun x => R * (F.u (x, R) * F.v (x, R))) volume x₁ x₂

/-- **L3b: far-field decay.**  There is a sequence of cylinders containing the
disc, `x₁ → -∞`, `x₂ → +∞`, `R → ∞`, regular in the sense of
`CylinderRegular`, along which

* the upstream end face carries the free-stream fluxes (`u = 1`, `p = 0`):
  momentum and mass `R²/2 + o(1)`;
* the downstream end face carries the far-wake fluxes (`u = uw` for `r < rw`,
  `u = 1` outside, `p = 0`): momentum `R²/2 + (uw² - 1) rw²/2 + o(1)`,
  mass `R²/2 + (uw - 1) rw²/2 + o(1)`;
* on the mantle `|u - 1| ≤ η` with `η · ∫ |R v| dx → 0`.

The mantle fluxes themselves are not prescribed. -/
def FarFieldDecay (F : Flow) (uw rw : ℝ) : Prop :=
  ∃ x₁ x₂ R η : ℕ → ℝ,
    (∀ n, DiscCylinder (x₁ n) (x₂ n) (R n)) ∧
    Tendsto x₁ atTop atBot ∧ Tendsto x₂ atTop atTop ∧ Tendsto R atTop atTop ∧
    (∀ n, CylinderRegular F (x₁ n) (x₂ n) (R n)) ∧
    Tendsto (fun n => F.endMom (x₁ n) (R n) - R n ^ 2 / 2) atTop (𝓝 0) ∧
    Tendsto (fun n => F.endMass (x₁ n) (R n) - R n ^ 2 / 2) atTop (𝓝 0) ∧
    Tendsto (fun n => F.endMom (x₂ n) (R n) - R n ^ 2 / 2) atTop
      (𝓝 ((uw ^ 2 - 1) * rw ^ 2 / 2)) ∧
    Tendsto (fun n => F.endMass (x₂ n) (R n) - R n ^ 2 / 2) atTop
      (𝓝 ((uw - 1) * rw ^ 2 / 2)) ∧
    (∀ n, ∀ x ∈ Icc (x₁ n) (x₂ n), |F.u (x, R n) - 1| ≤ η n) ∧
    Tendsto (fun n => η n * ∫ x in x₁ n..x₂ n, |R n * F.v (x, R n)|) atTop (𝓝 0)

/-! ### The mass balance of the cylinder from the stream function -/

/-- **Mass balance of a cylinder containing the disc**, across the sheet and the
disc, from the stream function: the end-face flux is `ψ(x, R)`, the mantle flux
is `-(ψ(x₂, R) - ψ(x₁, R))`. -/
theorem IsStreamFunction.cylinder_mass_balance {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ}
    (hψ : IsStreamFunction F ψ ψe) {x₁ x₂ R : ℝ} (hc : DiscCylinder x₁ x₂ R)
    (hr : CylinderRegular F x₁ x₂ R) :
    F.endMass x₂ R - F.endMass x₁ R + F.mantleMass x₁ x₂ R = 0 := by
  obtain ⟨h1, h2, hR⟩ := hc
  have hR0 : (0 : ℝ) ≤ R := by linarith
  obtain ⟨S₁, hS₁, hreg₁⟩ := hr.left
  obtain ⟨S₂, hS₂, hreg₂⟩ := hr.right
  obtain ⟨S₃, hS₃, hreg₃⟩ := hr.mantle
  have e1 : F.endMass x₁ R = ψ (x₁, R) := by
    rw [Flow.endMass, hψ.flux_eq le_rfl hR0 hS₁ hreg₁ hr.int_left, hψ.axis, sub_zero]
  have e2 : F.endMass x₂ R = ψ (x₂, R) := by
    rw [Flow.endMass, hψ.flux_eq le_rfl hR0 hS₂ hreg₂ hr.int_right, hψ.axis, sub_zero]
  -- the mantle: `d/dx ψ(x, R) = -R v(x, R)`
  have hcont : ContinuousOn (fun x => ψ (x, R)) (Icc x₁ x₂) := by
    have hc : Continuous fun x : ℝ => (x, R) := by fun_prop
    exact hψ.cont.comp hc.continuousOn fun x _ => hR0
  have e3 : ∫ x in x₁..x₂, -(R * F.v (x, R)) = ψ (x₂, R) - ψ (x₁, R) :=
    integral_eq_of_hasDerivAt_off_countable_of_le (fun x => ψ (x, R))
      (fun x => -(R * F.v (x, R))) (by linarith) hS₃ hcont
      (fun x hx => hψ.deriv_x (x, R) (hreg₃ x hx)) hr.int_mantle.neg
  rw [intervalIntegral.integral_neg] at e3
  rw [e1, e2, Flow.mantleMass]
  linarith

/-! ### The mantle momentum flux from the mantle mass flux and `u → 1` -/

theorem mantle_mom_sub_mass_le {F : Flow} {x₁ x₂ R η : ℝ} (hle : x₁ ≤ x₂)
    (hr : CylinderRegular F x₁ x₂ R) (hu : ∀ x ∈ Icc x₁ x₂, |F.u (x, R) - 1| ≤ η) :
    |F.mantleMom x₁ x₂ R - F.mantleMass x₁ x₂ R| ≤ η * ∫ x in x₁..x₂, |R * F.v (x, R)| := by
  have hsub : F.mantleMom x₁ x₂ R - F.mantleMass x₁ x₂ R
      = ∫ x in x₁..x₂, R * F.v (x, R) * (F.u (x, R) - 1) := by
    rw [Flow.mantleMom, Flow.mantleMass,
      ← intervalIntegral.integral_sub hr.int_mantle_mom hr.int_mantle]
    congr 1
    funext x
    ring
  rw [hsub]
  have hg : IntervalIntegrable (fun x => η * |R * F.v (x, R)|) volume x₁ x₂ :=
    hr.int_mantle.norm.const_mul η
  have hb : ∀ᵐ x ∂volume, x ∈ Ioc x₁ x₂ →
      ‖R * F.v (x, R) * (F.u (x, R) - 1)‖ ≤ η * |R * F.v (x, R)| := by
    refine Eventually.of_forall fun x hx => ?_
    have h1 := hu x ⟨hx.1.le, hx.2⟩
    have h2 : 0 ≤ |R * F.v (x, R)| := abs_nonneg _
    calc ‖R * F.v (x, R) * (F.u (x, R) - 1)‖
        = |R * F.v (x, R)| * |F.u (x, R) - 1| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |R * F.v (x, R)| * η := mul_le_mul_of_nonneg_left h1 h2
      _ = η * |R * F.v (x, R)| := mul_comm _ _
  have := intervalIntegral.norm_integral_le_of_norm_le hle hb hg
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at this
  exact this

/-! ### The main theorem -/

/-- **L3 from L3a and L3b.**  With the stream function and the far-wake mass
relation `ψe = uw rw²/2` (`psi_e_far_wake`), the cylinder momentum balance and
the far-field decay give the Froude relation `4/9 = 2 ψe (1 - uw)`. -/
theorem froude_of_momentum_balance {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw : ℝ}
    (hψ : IsStreamFunction F ψ ψe) (hmass : ψe = uw * rw ^ 2 / 2)
    (hA : CylinderMomentumBalance F) (hB : FarFieldDecay F uw rw) :
    (4 / 9 : ℝ) = 2 * ψe * (1 - uw) := by
  obtain ⟨x₁, x₂, R, η, hcyl, -, -, -, hreg, hm1, hq1, hm2, hq2, hu, hη⟩ := hB
  -- end faces, momentum
  have hend : Tendsto (fun n => F.endMom (x₂ n) (R n) - F.endMom (x₁ n) (R n)) atTop
      (𝓝 ((uw ^ 2 - 1) * rw ^ 2 / 2)) := by
    have := hm2.sub hm1
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    ring
  -- mantle, mass (from the stream function)
  have hmm : Tendsto (fun n => F.mantleMass (x₁ n) (x₂ n) (R n)) atTop
      (𝓝 (-((uw - 1) * rw ^ 2 / 2))) := by
    have := (hq2.sub hq1).neg
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have := hψ.cylinder_mass_balance (hcyl n) (hreg n)
    linarith
  -- mantle, momentum
  have hdiff : Tendsto (fun n => F.mantleMom (x₁ n) (x₂ n) (R n)
      - F.mantleMass (x₁ n) (x₂ n) (R n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hη
    rw [Real.norm_eq_abs]
    exact mantle_mom_sub_mass_le (by linarith [(hcyl n).1, (hcyl n).2.1]) (hreg n) (hu n)
  have hmom : Tendsto (fun n => F.mantleMom (x₁ n) (x₂ n) (R n)) atTop
      (𝓝 (-((uw - 1) * rw ^ 2 / 2))) := by
    have := hdiff.add hmm
    rw [zero_add] at this
    refine this.congr fun n => ?_
    ring
  -- the balance along the sequence is the constant `-2/9`
  have htot := hend.add hmom
  have hconst : Tendsto (fun n => F.endMom (x₂ n) (R n) - F.endMom (x₁ n) (R n)
      + F.mantleMom (x₁ n) (x₂ n) (R n)) atTop (𝓝 (-(2 / 9 : ℝ))) :=
    tendsto_const_nhds.congr fun n => (hA _ _ _ (hcyl n)).symm
  have hlim := tendsto_nhds_unique htot hconst
  rw [hmass]
  linear_combination 2 * hlim

/-! ### Open-statement versions -/

/-- `BetzCore` gives the far-wake mass relation `ψe = uw rw²/2`. -/
theorem BetzCore.psi_e_eq {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw : ℝ}
    (C : BetzCore F ψ ψe uw rw) : ψe = uw * rw ^ 2 / 2 := by
  obtain ⟨sN, xs, ρs, ε, hsN, hsheet, hρ, hgood, hint, hu, hε⟩ := C.far_wake.sections
  have hρ0 : ∀ n, 0 ≤ ρs n := by
    intro n
    have h1 : (0 : ℝ) < (F.sheet (sN n)).2 := C.betz.sheet_in_halfPlane (sN n) (hsN n)
    rw [hsheet n] at h1
    exact h1.le
  have hflux : ∀ n, ∫ r in (0 : ℝ)..ρs n, r * F.u (xs n, r) = ψe := by
    intro n
    obtain ⟨S, hS, hreg⟩ := hgood n
    exact C.stream.tube_flux (hsN n) (hsheet n) (hρ0 n) hS hreg (hint n)
  exact psi_e_far_wake hflux hint hρ0 hρ hu hε

/-- **L3a (open):** the cylinder momentum balance for every `BetzCore` flow. -/
def OpenMomentumBalance : Prop :=
  ∀ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ), BetzCore F ψ ψe uw rw →
    CylinderMomentumBalance F

/-- **L3b (open):** far-field decay for every `BetzCore` flow. -/
def OpenFarFieldDecay : Prop :=
  ∀ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ), BetzCore F ψ ψe uw rw →
    FarFieldDecay F uw rw

/-- **L3 from L3a and L3b.** -/
theorem openFroude_of_open (hA : OpenMomentumBalance) (hB : OpenFarFieldDecay) :
    OpenFroude := fun F ψ ψe uw rw C =>
  froude_of_momentum_balance C.stream C.psi_e_eq (hA F ψ ψe uw rw C) (hB F ψ ψe uw rw C)

/-- **Reduction theorem with L3 replaced by L3a and L3b.** -/
theorem BADE_of_open_statements' (h1 : OpenExistence) (h2 : OpenLipschitz)
    (h3a : OpenMomentumBalance) (h3b : OpenFarFieldDecay) (h4 : OpenEdge) :
    ∃ (F : Flow) (ψe uw rw : ℝ),
      (IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
        BoundedAtEdge F ∧ FiniteWakeRadius F) ∧
      (∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) ∧
      uw = 1 / 3 ∧ 2 * ψe = 2 / 3 ∧ rw = Real.sqrt 2 :=
  BADE_of_open_statements h1 h2 (openFroude_of_open h3a h3b) h4

/-- The statement of `BADE_conjecture` from L1, L2, L3a, L3b, L4. -/
theorem BADE_conjecture_of_open_statements' (h1 : OpenExistence) (h2 : OpenLipschitz)
    (h3a : OpenMomentumBalance) (h3b : OpenFarFieldDecay) (h4 : OpenEdge) :
    ∃ F : Flow, IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
      BoundedAtEdge F ∧ FiniteWakeRadius F :=
  BADE_conjecture_of_open_statements h1 h2 (openFroude_of_open h3a h3b) h4

/-! ### Consistency of the far-field values -/

/-- **Algebraic check.**  The far-field values of L3b (end faces
`(uw² - 1) rw²/2`, mantle `(1 - uw) rw²/2`) add up to the disc force `-2/9` of
L3a at the Betz values `uw = 1/3`, `rw = √2`.  This checks only the numbers;
it says nothing about whether a flow satisfies the hypotheses. -/
theorem farField_consistent :
    ((1 / 3 : ℝ) ^ 2 - 1) * Real.sqrt 2 ^ 2 / 2 + (1 - 1 / 3) * Real.sqrt 2 ^ 2 / 2
      = -(2 / 9 : ℝ) := by
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end

end BADE
