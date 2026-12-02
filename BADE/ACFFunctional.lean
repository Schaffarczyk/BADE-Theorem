/-
  BoCoScha paper, Sect. 6 – the ACF functional, its minimizers, and the final
  sentence of Theorem 4 ("cone non-existence at a transparent edge")
  ==========================================================================

  This file makes the abstract objects of `EdgeBlowUp.lean` concrete, following
  Sect. 6.1–6.2 of the paper.

  Meridional plane:  `ℂ`, a point `x` has `z = x.re` (axial) and `r = x.im`
  (radial).  The disc is `{z = 0, r ≤ 1}`, the edge is `E = i`, and polar
  coordinates `(ρ, θ)` about `E` are `x = E + ρ e^{iθ}`, `θ` measured from the
  `+z` axis (as in Table 2 of the paper).

  Defined here (definitions only, no analysis):
  * `J b D Ψ`              the functional, Eq. (11)
  * `Admissible`, `IsMinimizer`, `IsEdgeMinimizer`
  * `FiniteSlopeFullJump`  "the free boundary enters the edge with a finite
                           slope dR/dz carrying the full jump", Eq. (12)
  * `EdgeBlowUpHypothesis` items (i)–(iii) of Sect. 6.2 + Weiss monotonicity:
                           every such minimizer has a blow-up at `E` that is a
                           one-homogeneous cone with jump `λ_E² = -2b`

  Proved (no `sorry`):
  * `IsBlowUp.isBlowUpSeq`, `BlowUpPrinciple.toSeq`   full limit ⇒ sequential form
  * `no_minimizer_enters_edge_seq`                    abstract conditional theorem
  * `no_edgeMinimizer_finiteSlope`                    final sentence of Theorem 4
  * `no_edgeMinimizer_finiteSlope_betz`               the case `b = -4/9`, `λ_E² = 8/9`

  NOT proved: `EdgeBlowUpHypothesis` itself (existence, homogeneity and
  regularity of blow-ups of minimizers at the edge), and Proposition 3.
-/
import Mathlib
import BADE.EdgeBlowUp

open Real Set Filter Topology MeasureTheory

namespace BADE

noncomputable section

/-! ### Sequential blow-ups (the form delivered by a monotonicity formula) -/

/-- `v` is a blow-up limit of `u` at `z₀` along some sequence of radii `rₙ ↓ 0`:
`v(z) = lim u(z₀ + rₙ z) / rₙ`. -/
def IsBlowUpSeq (u : ℂ → ℝ) (z₀ : ℂ) (v : ℂ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ z : ℂ, Tendsto (fun n => u (z₀ + r n • z) / r n) atTop (𝓝 (v z))

/-- Positive one-homogeneity, `v(t z) = t v(z)` for `t > 0`. -/
def IsHomogeneous (v : ℂ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z : ℂ, v (t • z) = t * v z

theorem IsBlowUp.isBlowUpSeq {u : ℂ → ℝ} {z₀ : ℂ} {v : ℂ → ℝ} (h : IsBlowUp u z₀ v) :
    IsBlowUpSeq u z₀ v := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, h0, fun z => ?_⟩
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (Eventually.of_forall fun n => by
        show (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity)
  exact (h z).comp hr

/-- The blow-up hypothesis in sequential form: a blow-up along *some* sequence
exists, is one-homogeneous, and is a two-phase or degenerate cone. -/
def BlowUpPrincipleSeq {M : Type*} (u : M → ℂ → ℝ) (z₀ : ℂ) (entersEdge : M → Prop)
    (lamE2 : ℝ) : Prop :=
  ∀ m : M, entersEdge m →
    ∃ (v : ℂ → ℝ) (v' : ℂ → ℂ →L[ℝ] ℝ) (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θs θp : ℝ),
      IsBlowUpSeq (u m) z₀ v ∧ IsHomogeneous v ∧
      (IsTwoPhaseCone v v' B θs θp lamE2 ∨ IsDegenerateCone v v' B θs θp lamE2)

/-- The full-limit form of `EdgeBlowUp.lean` implies the sequential form. -/
theorem BlowUpPrinciple.toSeq {M : Type*} {u : M → ℂ → ℝ} {z₀ : ℂ}
    {entersEdge : M → Prop} {lamE2 : ℝ} (h : BlowUpPrinciple u z₀ entersEdge lamE2) :
    BlowUpPrincipleSeq u z₀ entersEdge lamE2 := by
  intro m hm
  obtain ⟨v, v', B, θs, θp, hbu, hcone⟩ := h m hm
  exact ⟨v, v', B, θs, θp, hbu.isBlowUpSeq, fun t ht z => hbu.homogeneous ht z, hcone⟩

theorem no_minimizer_enters_edge_seq {M : Type*} {u : M → ℂ → ℝ} {z₀ : ℂ}
    {entersEdge : M → Prop} {lamE2 : ℝ} (hlam : 0 < lamE2)
    (hBU : BlowUpPrincipleSeq u z₀ entersEdge lamE2) (m : M) : ¬ entersEdge m := by
  intro hm
  obtain ⟨v, v', B, θs, θp, -, hhom, hcone⟩ := hBU m hm
  rcases hcone with h | h
  · exact not_isTwoPhaseCone hlam hhom h
  · exact not_isDegenerateCone hlam hhom h

/-! ### The functional of Eq. (11) -/

/-- The disc edge `E = (r, z) = (1, 0)`. -/
def edge : ℂ := Complex.I

/-- `|∇Ψ|²` (Fréchet derivative; `0` by convention where `Ψ` is not differentiable). -/
def gradSq (Ψ : ℂ → ℝ) (x : ℂ) : ℝ :=
  fderiv ℝ Ψ x 1 ^ 2 + fderiv ℝ Ψ x Complex.I ^ 2

/-- Wake phase `𝒲(Ψ) = {Ψ < Ψ_e} ∩ {z > 0}`, with `Ψ_e = Ψ(E)`. -/
def wake (Ψ : ℂ → ℝ) : Set ℂ := {x | Ψ x < Ψ edge ∧ 0 < x.re}

/-- Outer phase `{Ψ > Ψ_e}` and inner phase `{Ψ < Ψ_e}`. -/
def outerPhase (Ψ : ℂ → ℝ) : Set ℂ := {x | Ψ edge < Ψ x}
def innerPhase (Ψ : ℂ → ℝ) : Set ℂ := {x | Ψ x < Ψ edge}

/-- Integrand of Eq. (11): `|∇Ψ|² / (2r) + b r 1_𝒲(Ψ)`. -/
def acfIntegrand (b : ℝ) (Ψ : ℂ → ℝ) (x : ℂ) : ℝ :=
  gradSq Ψ x / (2 * x.im) + b * x.im * (wake Ψ).indicator (fun _ => (1 : ℝ)) x

/-- The functional `J` of Eq. (11) on the truncated meridional domain `D`. -/
def J (b : ℝ) (D : Set ℂ) (Ψ : ℂ → ℝ) : ℝ := ∫ x in D, acfIntegrand b Ψ x

/-- Admissible competitors on `D`: continuous up to the boundary, locally
Lipschitz inside (so `∇Ψ` exists a.e.), far-field data `Ψ = r²/2` on `∂D`,
finite energy. -/
structure Admissible (b : ℝ) (D : Set ℂ) (Ψ : ℂ → ℝ) : Prop where
  cont : ContinuousOn Ψ (closure D)
  lip : LocallyLipschitzOn D Ψ
  bdry : ∀ x ∈ frontier D, Ψ x = x.im ^ 2 / 2
  integrable : IntegrableOn (acfIntegrand b Ψ) D

/-- Minimizer of `J` on `D`. -/
def IsMinimizer (b : ℝ) (D : Set ℂ) (Ψ : ℂ → ℝ) : Prop :=
  Admissible b D Ψ ∧ ∀ Φ : ℂ → ℝ, Admissible b D Φ → J b D Ψ ≤ J b D Φ

/-- `Ψ` minimizes `J` on some bounded open truncated domain in the half plane
`r > 0` that contains the edge. -/
def IsEdgeMinimizer (b : ℝ) (Ψ : ℂ → ℝ) : Prop :=
  ∃ D : Set ℂ, IsOpen D ∧ Bornology.IsBounded D ∧ edge ∈ D ∧ (∀ x ∈ D, 0 < x.im) ∧
    IsMinimizer b D Ψ

/-! ### "Finite slope carrying the full jump" -/

/-- Point of the sheet `r = R(z)`. -/
def sheetPt (R : ℝ → ℝ) (z : ℝ) : ℂ := (z : ℂ) + (R z : ℂ) * Complex.I

/-- The free boundary of `Ψ` enters the edge with a finite slope `dR/dz`,
carrying the full jump: near the edge it is a graph `r = R(z)`, `0 ≤ z < δ`,
with `R(0) = 1` and a finite one-sided derivative at `0`; on it `Ψ = Ψ_e`,
both phases reach it, the one-sided limits `Gout`, `Gin` of `|∇Ψ|²` exist,
and the Bernoulli condition (12) holds:
`|∇Ψ_out|² - |∇Ψ_in|² = -2 b r²`. -/
def FiniteSlopeFullJump (b : ℝ) (Ψ : ℂ → ℝ) : Prop :=
  ∃ (δ slope : ℝ) (R Gout Gin : ℝ → ℝ),
    0 < δ ∧ R 0 = 1 ∧ ContinuousOn R (Ico 0 δ) ∧ HasDerivWithinAt R slope (Ici 0) 0 ∧
    ∀ z ∈ Ioo 0 δ,
      Ψ (sheetPt R z) = Ψ edge ∧
      sheetPt R z ∈ closure (outerPhase Ψ) ∧ sheetPt R z ∈ closure (innerPhase Ψ) ∧
      Tendsto (gradSq Ψ) (𝓝[outerPhase Ψ] (sheetPt R z)) (𝓝 (Gout z)) ∧
      Tendsto (gradSq Ψ) (𝓝[innerPhase Ψ] (sheetPt R z)) (𝓝 (Gin z)) ∧
      Gout z - Gin z = -2 * b * R z ^ 2

/-! ### The hypothesis and the theorem -/

/-- **The analytic hypothesis of Sect. 6.2** (items (i)–(iii) with the Lipschitz
bound and Weiss's monotonicity formula): for every edge minimizer whose free
boundary enters the edge with a finite slope carrying the full jump, some
blow-up of `v = Ψ - Ψ_e` at `E` exists and is a one-homogeneous cone – two-phase
(sheet ray, passive ray, `∇v₀` continuous across the passive ray) or with
degenerate wake phase – whose jump across the sheet ray is `λ_E² = -2b`. -/
def EdgeBlowUpHypothesis (b : ℝ) : Prop :=
  BlowUpPrincipleSeq (M := {Ψ : ℂ → ℝ // IsEdgeMinimizer b Ψ})
    (fun m x => m.1 x - m.1 edge) edge (fun m => FiniteSlopeFullJump b m.1) (-2 * b)

/-- **Theorem 4, final sentence.**  For a turbine load `b < 0` and under
`EdgeBlowUpHypothesis`, no minimizer of Eq. (11) brings the free boundary into
the edge with a finite slope `dR/dz` carrying the full jump. -/
theorem no_edgeMinimizer_finiteSlope {b : ℝ} (hb : b < 0) (H : EdgeBlowUpHypothesis b)
    {Ψ : ℂ → ℝ} (hΨ : IsEdgeMinimizer b Ψ) : ¬ FiniteSlopeFullJump b Ψ :=
  no_minimizer_enters_edge_seq (by linarith) H ⟨Ψ, hΨ⟩

/-- The Betz load `b = -4/9`, `λ_E² = 8/9`. -/
theorem no_edgeMinimizer_finiteSlope_betz (H : EdgeBlowUpHypothesis (-4 / 9))
    {Ψ : ℂ → ℝ} (hΨ : IsEdgeMinimizer (-4 / 9) Ψ) : ¬ FiniteSlopeFullJump (-4 / 9) Ψ :=
  no_edgeMinimizer_finiteSlope (by norm_num) H hΨ

/-- `λ_E² = -2b = 8/9` at the Betz load. -/
theorem lamE2_betz : (-2 : ℝ) * (-4 / 9) = 8 / 9 := by norm_num

end

end BADE
