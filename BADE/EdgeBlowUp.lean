/-
  BoCoScha paper, Theorem 4 – conditional form of the final sentence
  ==================================================================

  "Consequently no minimizer of Eq. (11) brings the free boundary into the edge
   with a finite slope dR/dz carrying the full jump."

  This sentence needs blow-up theory that is not in Mathlib.  It is therefore
  proved here *conditionally*: the analytic input is isolated in one explicit
  hypothesis, `BlowUpPrinciple`, and everything after it is proved (no `sorry`).

  `BlowUpPrinciple` says: if a minimizer `m` (with function `u m` near the edge
  `z₀`, the plane being `ℂ ≃ ℝ²`) brings the free boundary into the edge with
  finite slope carrying the full jump, then

    (a) the full blow-up limit `v₀(z) = lim_{r → 0⁺} u(z₀ + r z) / r` exists;
    (b) `v₀` is twice differentiable and harmonic off the sheet ray `θs` and the
        passive ray `θp`;
    (c) the angular data `g = v₀(e^{iθ})`, `g' = ∂_θ v₀(e^{iθ})` extend
        continuously to the rays from each sector (one-sided limits of `∇v₀`);
    (d) `∇v₀` is continuous across the passive ray;
    (e) the jump of `|∇v₀|²` across the sheet is `λ_E²`;
  or the degenerate alternative (wake phase `v₀ ≡ 0`, `∇v₀ → 0` at `θp`).

  One-homogeneity of `v₀` is *not* assumed: it follows from (a)
  (`IsBlowUp.homogeneous`).  Not assumed either: that `v₀` vanishes on the rays
  (not needed for the contradiction).

  Main results:
  * `IsBlowUp.homogeneous`        a full blow-up limit is one-homogeneous
  * `not_isTwoPhaseCone`, `not_isDegenerateCone`
  * `no_minimizer_enters_edge`    the conditional final sentence of Theorem 4
-/
import Mathlib
import BADE.ConeReduction

open Real Set Filter Topology

namespace BADE

noncomputable section

/-- `v` is the (full) blow-up limit of `u` at `z₀`:
`v(z) = lim_{r → 0⁺} u(z₀ + r z) / r` for every `z`. -/
def IsBlowUp (u : ℂ → ℝ) (z₀ : ℂ) (v : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, Tendsto (fun r : ℝ => u (z₀ + r • z) / r) (𝓝[>] 0) (𝓝 (v z))

/-- A full blow-up limit is positively one-homogeneous. -/
theorem IsBlowUp.homogeneous {u : ℂ → ℝ} {z₀ : ℂ} {v : ℂ → ℝ} (h : IsBlowUp u z₀ v)
    {t : ℝ} (ht : 0 < t) (z : ℂ) : v (t • z) = t * v z := by
  have hmul : Tendsto (fun r : ℝ => r * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun r : ℝ => r * t) (𝓝 0) (𝓝 (0 * t)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr ht
  have h2 : Tendsto (fun r : ℝ => t * (u (z₀ + (r * t) • z) / (r * t))) (𝓝[>] 0)
      (𝓝 (t * v z)) := ((h z).comp hmul).const_mul t
  have he : (fun r : ℝ => u (z₀ + r • (t • z)) / r) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => t * (u (z₀ + (r * t) • z) / (r * t))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
    rw [smul_smul]
    field_simp
  exact tendsto_nhds_unique ((h (t • z)).congr' he) h2

/-- `v` is twice differentiable and harmonic on the open sector `a < θ < b`
(`v'` the derivative, `B` the Hessian, harmonic = trace of the Hessian is 0). -/
structure SectorHarmonic (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ)
    (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : ℝ) : Prop where
  diff : ∀ ρ > 0, ∀ φ ∈ Ioo a b, HasFDerivAt v (v' (polar ρ φ)) (polar ρ φ)
  diff2 : ∀ ρ > 0, ∀ φ ∈ Ioo a b, HasFDerivAt v' (B (polar ρ φ)) (polar ρ φ)
  harm : ∀ ρ > 0, ∀ φ ∈ Ioo a b,
    B (polar ρ φ) 1 1 + B (polar ρ φ) Complex.I Complex.I = 0

/-- A one-homogeneous function that is harmonic on a sector, with angular
profile `g` (equal to `v` on the unit circle inside the sector). -/
theorem SectorHarmonic.toHomogeneous {v : ℂ → ℝ} {v' : ℂ → ℂ →L[ℝ] ℝ}
    {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {a b : ℝ} (hs : SectorHarmonic v v' B a b)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z : ℂ, v (t • z) = t * v z)
    {g : ℝ → ℝ} (hg : ∀ φ ∈ Ioo a b, g φ = v (polar 1 φ)) :
    HomogeneousHarmonic v v' B g a b where
  hom ρ hρ φ hφ := by rw [polar_eq_smul, hhom ρ hρ, hg φ hφ]
  diff := hs.diff
  diff2 := hs.diff2
  harm := hs.harm

/-- Two-phase cone at the edge: harmonic in the outer sector `(θs, θp)` and in
the wake sector `(θp, θs + 2π)`; `g₁, d₁` and `g₂, d₂` are the angular data
`g, g'` of the two sectors, extended continuously to the rays; `∇v` continuous
across the passive ray; jump `lamE2` of `|∇v|²` across the sheet. -/
def IsTwoPhaseCone (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ) (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (θs θp lamE2 : ℝ) : Prop :=
  θs ≤ θp ∧ θp ≤ θs + 2 * π ∧
  SectorHarmonic v v' B θs θp ∧ SectorHarmonic v v' B θp (θs + 2 * π) ∧
  ∃ g₁ g₂ d₁ d₂ : ℝ → ℝ,
    (∀ φ ∈ Ioo θs θp, g₁ φ = v (polar 1 φ) ∧
      d₁ φ = v' (polar 1 φ) (polar 1 φ * Complex.I)) ∧
    (∀ φ ∈ Ioo θp (θs + 2 * π), g₂ φ = v (polar 1 φ) ∧
      d₂ φ = v' (polar 1 φ) (polar 1 φ * Complex.I)) ∧
    ContinuousOn g₁ (Icc θs θp) ∧ ContinuousOn d₁ (Icc θs θp) ∧
    ContinuousOn g₂ (Icc θp (θs + 2 * π)) ∧ ContinuousOn d₂ (Icc θp (θs + 2 * π)) ∧
    g₁ θp = g₂ θp ∧ d₁ θp = d₂ θp ∧
    |d₁ θs ^ 2 - d₂ (θs + 2 * π) ^ 2| = lamE2

/-- Degenerate cone: the wake phase vanishes identically; the outer phase is
harmonic on the sector `(a, b)` bounded by the sheet ray and the passive ray
(in either order); `∇v → 0` at the passive ray; jump `lamE2` at the sheet. -/
def IsDegenerateCone (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ) (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (θs θp lamE2 : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ((θs = a ∧ θp = b) ∨ (θs = b ∧ θp = a)) ∧
  SectorHarmonic v v' B a b ∧
  ∃ g d : ℝ → ℝ,
    (∀ φ ∈ Ioo a b, g φ = v (polar 1 φ) ∧
      d φ = v' (polar 1 φ) (polar 1 φ * Complex.I)) ∧
    ContinuousOn g (Icc a b) ∧ ContinuousOn d (Icc a b) ∧
    g θp = 0 ∧ d θp = 0 ∧ d θs ^ 2 - 0 = lamE2

/-- No one-homogeneous two-phase cone carries a jump `λ_E² > 0`. -/
theorem not_isTwoPhaseCone {v : ℂ → ℝ} {v' : ℂ → ℂ →L[ℝ] ℝ}
    {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {θs θp lamE2 : ℝ} (hlam : 0 < lamE2)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z : ℂ, v (t • z) = t * v z) :
    ¬ IsTwoPhaseCone v v' B θs θp lamE2 := by
  rintro ⟨h1, h2, hs₁, hs₂, g₁, g₂, d₁, d₂, e₁, e₂, cg₁, cd₁, cg₂, cd₂, hg, hd, hj⟩
  have hout := hs₁.toHomogeneous hhom (fun φ hφ => (e₁ φ hφ).1)
  have hwake := hs₂.toHomogeneous hhom (fun φ hφ => (e₂ φ hφ).1)
  exact theorem4_planar hlam h1 h2 hout hwake (fun φ hφ => (e₁ φ hφ).2)
    (fun φ hφ => (e₂ φ hφ).2) cg₁ cd₁ cg₂ cd₂ hg hd hj

/-- No one-homogeneous degenerate cone carries a jump `λ_E² > 0`. -/
theorem not_isDegenerateCone {v : ℂ → ℝ} {v' : ℂ → ℂ →L[ℝ] ℝ}
    {B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {θs θp lamE2 : ℝ} (hlam : 0 < lamE2)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z : ℂ, v (t • z) = t * v z) :
    ¬ IsDegenerateCone v v' B θs θp lamE2 := by
  rintro ⟨a, b, hab, hor, hs, g, d, e, cg, cd, hg, hd, hj⟩
  have hh := hs.toHomogeneous hhom (fun φ hφ => (e φ hφ).1)
  have hcp : ConeProfile g d a b := hh.coneProfile (fun φ hφ => (e φ hφ).2) cg cd
  have key := cone_nonexistence_degenerate hab hlam hcp
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key.1 hg hd hj
  · exact key.2 hg hd hj

/-- **The analytic hypothesis.**  `M` is the class of minimizers of Eq. (11),
`u m` the function of the minimizer `m` in the meridional plane, `z₀` the edge,
and `entersEdge m` the statement "the free boundary of `m` enters the edge with
finite slope `dR/dz`, carrying the full jump".  The principle asserts that in
this case the full blow-up limit at the edge exists and is a two-phase or a
degenerate cone with jump `lamE2`. -/
def BlowUpPrinciple {M : Type*} (u : M → ℂ → ℝ) (z₀ : ℂ) (entersEdge : M → Prop)
    (lamE2 : ℝ) : Prop :=
  ∀ m : M, entersEdge m →
    ∃ (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ) (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θs θp : ℝ),
      IsBlowUp (u m) z₀ v ∧
      (IsTwoPhaseCone v v' B θs θp lamE2 ∨ IsDegenerateCone v v' B θs θp lamE2)

/-- **Theorem 4, final sentence (conditional).**  Under the blow-up principle,
no minimizer brings the free boundary into the edge with a finite slope
carrying the full jump `λ_E² > 0`. -/
theorem no_minimizer_enters_edge {M : Type*} {u : M → ℂ → ℝ} {z₀ : ℂ}
    {entersEdge : M → Prop} {lamE2 : ℝ} (hlam : 0 < lamE2)
    (hBU : BlowUpPrinciple u z₀ entersEdge lamE2) (m : M) : ¬ entersEdge m := by
  intro hm
  obtain ⟨v, v', B, θs, θp, hbu, hcone⟩ := hBU m hm
  have hhom : ∀ t : ℝ, 0 < t → ∀ z : ℂ, v (t • z) = t * v z :=
    fun t ht z => hbu.homogeneous ht z
  rcases hcone with h | h
  · exact not_isTwoPhaseCone hlam hhom h
  · exact not_isDegenerateCone hlam hhom h

/-- The Betz case `λ_E² = 8/9`. -/
theorem no_minimizer_enters_edge_betz {M : Type*} {u : M → ℂ → ℝ} {z₀ : ℂ}
    {entersEdge : M → Prop} (hBU : BlowUpPrinciple u z₀ entersEdge (8 / 9)) (m : M) :
    ¬ entersEdge m :=
  no_minimizer_enters_edge (by norm_num) hBU m

end

end BADE
