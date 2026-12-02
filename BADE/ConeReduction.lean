/-
  BoCoScha paper, Theorem 4 – reduction from the plane to the angular ODE
  =======================================================================

  The plane is `ℂ ≃ ℝ²`, `polar ρ φ = ρ e^{iφ}`.  For a twice differentiable
  `v` with `v(ρ e^{iφ}) = ρ g(φ)` on an open sector and vanishing Laplacian
  (trace of the Hessian) we prove, without `sorry`:

  * `HomogeneousHarmonic.hasDerivAt_g`   `g` is differentiable, `g' = (1/ρ) ∂_θ v`
  * `HomogeneousHarmonic.grad_sq`        `|∇v|² = g² + g'²`
  * `HomogeneousHarmonic.hasDerivAt_gd`  `g'' + g = 0`
  * `HomogeneousHarmonic.coneProfile`    bridge to `ConeProfile` of `Theorem4.lean`
  * `two_phase_deriv_eq`                 `g'` agrees on both faces of the sheet
  * `theorem4_planar`                    Theorem 4 stated for the planar function

  Still not formalised: the last sentence of Theorem 4 (minimisers of Eq. (11),
  blow-up limits), and the degenerate case in planar form (ODE form is in
  `Theorem4.lean`).
-/
import Mathlib
import BADE.Theorem4

open Real Set Filter Topology

namespace BADE

noncomputable section

/-- The point of the plane `ℂ ≃ ℝ²` with polar coordinates `(ρ, φ)`. -/
def polar (ρ φ : ℝ) : ℂ := ρ * Complex.exp (φ * Complex.I)

theorem hasDerivAt_polar_angle (ρ φ : ℝ) :
    HasDerivAt (fun t : ℝ => polar ρ t) (polar ρ φ * Complex.I) φ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I φ := by
    simpa using (hasDerivAt_id φ).ofReal_comp.mul_const Complex.I
  have h2 := (h1.cexp).const_mul (ρ : ℂ)
  unfold polar
  convert h2 using 1
  ring

theorem hasDerivAt_polar_radius (ρ φ : ℝ) :
    HasDerivAt (fun s : ℝ => polar s φ) (polar 1 φ) ρ := by
  have h1 := (hasDerivAt_id ρ).ofReal_comp.mul_const (Complex.exp (φ * Complex.I))
  unfold polar
  simpa using h1

theorem polar_eq_smul (ρ φ : ℝ) : polar ρ φ = ρ • polar 1 φ := by
  simp [polar, Complex.real_smul]

theorem polar_one_eq (φ : ℝ) :
    polar 1 φ = (cos φ) • (1 : ℂ) + (sin φ) • Complex.I := by
  simp [polar, Complex.exp_mul_I, Complex.real_smul]

theorem polar_one_mul_I (φ : ℝ) :
    polar 1 φ * Complex.I = (-sin φ) • (1 : ℂ) + (cos φ) • Complex.I := by
  rw [polar_one_eq]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Rotation invariance of the squared norm of a linear form. -/
theorem sq_add_sq_rot (L : ℂ →L[ℝ] ℝ) (φ : ℝ) :
    L (polar 1 φ) ^ 2 + L (polar 1 φ * Complex.I) ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
  rw [polar_one_mul_I, polar_one_eq]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination (L 1 ^ 2 + L Complex.I ^ 2) * (sin_sq_add_cos_sq φ)

/-- Rotation invariance of the trace of a bilinear form (the Laplacian). -/
theorem trace_rot (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (φ : ℝ) :
    B (polar 1 φ) (polar 1 φ) + B (polar 1 φ * Complex.I) (polar 1 φ * Complex.I)
      = B 1 1 + B Complex.I Complex.I := by
  rw [polar_one_mul_I, polar_one_eq]
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  linear_combination (B 1 1 + B Complex.I Complex.I) * (sin_sq_add_cos_sq φ)

/-- `v` is a one-homogeneous harmonic function `v = ρ g(θ)` on the open sector
`a < θ < b` of the plane.  `v'` is its (Fréchet) derivative, `B` its Hessian,
and harmonicity is `trace B = ∂ₓₓv + ∂ᵧᵧv = 0`. -/
structure HomogeneousHarmonic (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ)
    (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop where
  hom : ∀ ρ > 0, ∀ φ ∈ Ioo a b, v (polar ρ φ) = ρ * g φ
  diff : ∀ ρ > 0, ∀ φ ∈ Ioo a b, HasFDerivAt v (v' (polar ρ φ)) (polar ρ φ)
  diff2 : ∀ ρ > 0, ∀ φ ∈ Ioo a b, HasFDerivAt v' (B (polar ρ φ)) (polar ρ φ)
  harm : ∀ ρ > 0, ∀ φ ∈ Ioo a b,
    B (polar ρ φ) 1 1 + B (polar ρ φ) Complex.I Complex.I = 0

namespace HomogeneousHarmonic

variable {v : ℂ → ℝ} {v' : ℂ → ℂ →L[ℝ] ℝ} {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
  {g : ℝ → ℝ} {a b : ℝ}

/-- The angular derivative `g'`, read off from the gradient on the unit circle. -/
def gd (_ : HomogeneousHarmonic v v' B g a b) (φ : ℝ) : ℝ :=
  v' (polar 1 φ) (polar 1 φ * Complex.I)

/-- Radial derivative: `∂ᵨ v = g(θ)`. -/
theorem radial (h : HomogeneousHarmonic v v' B g a b) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo a b) : v' (polar ρ φ) (polar 1 φ) = g φ := by
  have hc := (h.diff ρ hρ φ hφ).comp_hasDerivAt ρ (hasDerivAt_polar_radius ρ φ)
  have he : (fun s : ℝ => s * g φ) =ᶠ[𝓝 ρ] (v ∘ fun s : ℝ => polar s φ) := by
    filter_upwards [Ioi_mem_nhds hρ] with s hs
    exact (h.hom s hs φ hφ).symm
  have h2 : HasDerivAt (fun s : ℝ => s * g φ) (g φ) ρ := by
    simpa using (hasDerivAt_id ρ).mul_const (g φ)
  exact (hc.congr_of_eventuallyEq he).unique h2

/-- `g` is differentiable in the open sector, with derivative `gd`. -/
theorem hasDerivAt_g (h : HomogeneousHarmonic v v' B g a b) {φ : ℝ} (hφ : φ ∈ Ioo a b) :
    HasDerivAt g (h.gd φ) φ := by
  have hc := (h.diff 1 one_pos φ hφ).comp_hasDerivAt φ (hasDerivAt_polar_angle 1 φ)
  have he : g =ᶠ[𝓝 φ] (v ∘ fun t : ℝ => polar 1 t) := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with t ht
    simp [h.hom 1 one_pos t ht]
  exact hc.congr_of_eventuallyEq he

/-- Angular derivative at any radius: `(1/ρ) ∂_θ v = g'(θ)`. -/
theorem angular (h : HomogeneousHarmonic v v' B g a b) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo a b) : v' (polar ρ φ) (polar 1 φ * Complex.I) = h.gd φ := by
  have hc := (h.diff ρ hρ φ hφ).comp_hasDerivAt φ (hasDerivAt_polar_angle ρ φ)
  have he : (fun t : ℝ => ρ * g t) =ᶠ[𝓝 φ] (v ∘ fun t : ℝ => polar ρ t) := by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with t ht
    exact (h.hom ρ hρ t ht).symm
  have h2 : HasDerivAt (fun t : ℝ => ρ * g t) (ρ * h.gd φ) φ :=
    (h.hasDerivAt_g hφ).const_mul ρ
  have h3 := (hc.congr_of_eventuallyEq he).unique h2
  have h4 : polar ρ φ * Complex.I = ρ • (polar 1 φ * Complex.I) := by
    rw [polar_eq_smul ρ φ, smul_mul_assoc]
  rw [h4, map_smul, smul_eq_mul] at h3
  exact mul_left_cancel₀ hρ.ne' h3

/-- **Gradient formula.**  `|∇v|² = g² + g'²` in the open sector; in particular
`|∇v|² → g'²` towards a ray on which `g = 0`. -/
theorem grad_sq (h : HomogeneousHarmonic v v' B g a b) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo a b) :
    v' (polar ρ φ) 1 ^ 2 + v' (polar ρ φ) Complex.I ^ 2 = g φ ^ 2 + h.gd φ ^ 2 := by
  rw [← sq_add_sq_rot (v' (polar ρ φ)) φ, h.radial hρ hφ, h.angular hρ hφ]

/-- The radial second derivative vanishes (one-homogeneity). -/
theorem hess_radial (h : HomogeneousHarmonic v v' B g a b) {φ : ℝ} (hφ : φ ∈ Ioo a b) :
    B (polar 1 φ) (polar 1 φ) (polar 1 φ) = 0 := by
  have hc := (h.diff2 1 one_pos φ hφ).comp_hasDerivAt (1 : ℝ) (hasDerivAt_polar_radius 1 φ)
  have hc2 := hc.clm_apply (hasDerivAt_const (1 : ℝ) (polar 1 φ))
  have he : (fun _ : ℝ => g φ) =ᶠ[𝓝 (1 : ℝ)]
      (fun s : ℝ => (v' ∘ fun s : ℝ => polar s φ) s (polar 1 φ)) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
    exact (h.radial hs hφ).symm
  have h3 := (hc2.congr_of_eventuallyEq he).unique (hasDerivAt_const (1 : ℝ) (g φ))
  simpa using h3

/-- **Harmonic ⇒ angular ODE.**  `g'' + g = 0` in the open sector. -/
theorem hasDerivAt_gd (h : HomogeneousHarmonic v v' B g a b) {φ : ℝ} (hφ : φ ∈ Ioo a b) :
    HasDerivAt h.gd (-g φ) φ := by
  have hc := (h.diff2 1 one_pos φ hφ).comp_hasDerivAt φ (hasDerivAt_polar_angle 1 φ)
  have hu : HasDerivAt (fun t : ℝ => polar 1 t * Complex.I)
      (polar 1 φ * Complex.I * Complex.I) φ := (hasDerivAt_polar_angle 1 φ).mul_const _
  have hc2 := hc.clm_apply hu
  have htr := trace_rot (B (polar 1 φ)) φ
  rw [h.harm 1 one_pos φ hφ, h.hess_radial hφ, zero_add] at htr
  have hneg : polar 1 φ * Complex.I * Complex.I = -polar 1 φ := by
    rw [mul_assoc, Complex.I_mul_I]; ring
  have hval : B (polar 1 φ) (polar 1 φ * Complex.I) (polar 1 φ * Complex.I)
      + v' (polar 1 φ) (polar 1 φ * Complex.I * Complex.I) = -g φ := by
    rw [htr, hneg, map_neg, h.radial one_pos hφ, zero_add]
  rw [← hval]
  exact hc2

/-- Bridge to `ConeProfile`: a one-homogeneous harmonic function on the open
sector, together with a function `d` that equals `g'` inside the sector and
extends it continuously to the two bounding rays (the one-sided limits of the
gradient), gives a `ConeProfile` on the closed arc. -/
theorem coneProfile (h : HomogeneousHarmonic v v' B g a b) {d : ℝ → ℝ}
    (hdg : ∀ φ ∈ Ioo a b, d φ = h.gd φ)
    (hg : ContinuousOn g (Icc a b)) (hd : ContinuousOn d (Icc a b)) :
    ConeProfile g d a b := by
  refine ⟨hg, hd, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rw [hdg θ hθ]; exact h.hasDerivAt_g hθ
  · have he : d =ᶠ[𝓝 θ] h.gd := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      exact hdg t ht
    exact (h.hasDerivAt_gd hθ).congr_of_eventuallyEq he

end HomogeneousHarmonic

/-- **Two-phase ODE form.**  Outer profile on `[θs, θp]`, wake profile on
`[θp, θs + 2π]`; continuity of `∇v₀` across the passive ray `θp` is the matching
of `g` and `g'` there.  Then `g'` agrees on the two faces of the sheet. -/
theorem two_phase_deriv_eq {g₁ d₁ g₂ d₂ : ℝ → ℝ} {θs θp : ℝ}
    (h1 : θs ≤ θp) (h2 : θp ≤ θs + 2 * π)
    (hout : ConeProfile g₁ d₁ θs θp) (hwake : ConeProfile g₂ d₂ θp (θs + 2 * π))
    (hg : g₁ θp = g₂ θp) (hd : d₁ θp = d₂ θp) :
    d₂ (θs + 2 * π) = d₁ θs := by
  have e1 := hout.deriv_eq_cos_sin (c := θp) (θ := θs) ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩
  have e2 := hwake.deriv_eq_cos_sin (c := θp) (θ := θs + 2 * π) ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩
  have hc : cos (θs + 2 * π - θp) = cos (θs - θp) := by
    rw [show θs + 2 * π - θp = θs - θp + 2 * π by ring, cos_add_two_pi]
  have hs : sin (θs + 2 * π - θp) = sin (θs - θp) := by
    rw [show θs + 2 * π - θp = θs - θp + 2 * π by ring, sin_add_two_pi]
  rw [e2, e1, hc, hs, hg, hd]

/-- **Theorem 4 from the 2-D hypotheses.**  `v₀` is one-homogeneous and harmonic
in the open outer sector `(θs, θp)` (profile `g₁`) and in the open wake sector
`(θp, θs + 2π)` (profile `g₂`).  `d₁`, `d₂` are the angular derivatives in the
two sectors, extended continuously to the bounding rays; so `d₁ θs` and
`d₂ (θs + 2π)` are the one-sided limits of `g'` on the two faces of the sheet
(where `g = 0`, hence `|∇v₀^±|² = g'²` by `grad_sq`).  Continuity of `∇v₀` across
the passive ray is `g₁ θp = g₂ θp`, `d₁ θp = d₂ θp`.  Then the jump of `|∇v₀|²`
across the sheet cannot be `λ_E² > 0`. -/
theorem theorem4_planar {v : ℂ → ℝ} {v' : ℂ → ℂ →L[ℝ] ℝ} {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {g₁ g₂ d₁ d₂ : ℝ → ℝ} {θs θp lamE2 : ℝ} (hlam : 0 < lamE2)
    (h1 : θs ≤ θp) (h2 : θp ≤ θs + 2 * π)
    (hout : HomogeneousHarmonic v v' B g₁ θs θp)
    (hwake : HomogeneousHarmonic v v' B g₂ θp (θs + 2 * π))
    (hd₁ : ∀ φ ∈ Ioo θs θp, d₁ φ = hout.gd φ)
    (hd₂ : ∀ φ ∈ Ioo θp (θs + 2 * π), d₂ φ = hwake.gd φ)
    (cg₁ : ContinuousOn g₁ (Icc θs θp)) (cd₁ : ContinuousOn d₁ (Icc θs θp))
    (cg₂ : ContinuousOn g₂ (Icc θp (θs + 2 * π)))
    (cd₂ : ContinuousOn d₂ (Icc θp (θs + 2 * π)))
    (hg : g₁ θp = g₂ θp) (hd : d₁ θp = d₂ θp) :
    |d₁ θs ^ 2 - d₂ (θs + 2 * π) ^ 2| ≠ lamE2 := by
  have key := two_phase_deriv_eq h1 h2 (hout.coneProfile hd₁ cg₁ cd₁)
    (hwake.coneProfile hd₂ cg₂ cd₂) hg hd
  rw [key]
  simpa using hlam.ne

end

end BADE

