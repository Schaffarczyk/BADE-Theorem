/-
BADE: the objects of the full statement (definitions only, no `sorry`).

Split off from `Statement.lean` on 30.11.2026 so that proved lemmas about these objects
(`FlowParts.lean`) can be imported by `BADE.lean` without importing the conjecture.
The edge is called `edgePt` here (`BADE.edge : ℂ` is the edge in `ACFFunctional.lean`).

Coordinates: a point is `q = (x, r)`, `x` along the axis, `r` the distance from it.
Density 1, free stream `u = 1`, disc `x = 0`, `0 ≤ r ≤ 1`, edge `E = (0, 1)`.
-/
import Mathlib

open Filter Topology Set

namespace BADE

noncomputable section

/-- The disc edge. -/
def edgePt : ℝ × ℝ := (0, 1)

/-- The actuator disc. -/
def disc : Set (ℝ × ℝ) := {q | q.1 = 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}

/-- The meridional half plane `r > 0`. -/
def halfPlane : Set (ℝ × ℝ) := {q | 0 < q.2}

/-- Euclidean length in the meridional plane (the norm of `ℝ × ℝ` in Mathlib is the maximum). -/
def eucl (a : ℝ × ℝ) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)

/-- Distance from the edge. -/
def rho (q : ℝ × ℝ) : ℝ := eucl (q - edgePt)

/-- Data of a flow: velocity `(u, v)`, pressure `p`, the sheet as a curve `s ↦ (x, r)` on
`s > 0`, and the limits of velocity and pressure on the two sides of the sheet. -/
structure Flow where
  u : ℝ × ℝ → ℝ
  v : ℝ × ℝ → ℝ
  p : ℝ × ℝ → ℝ
  sheet : ℝ → ℝ × ℝ
  velPlus : ℝ → ℝ × ℝ
  velMinus : ℝ → ℝ × ℝ
  pSheet : ℝ → ℝ

namespace Flow

variable (F : Flow)

/-- The sheet as a point set. -/
def sheetSet : Set (ℝ × ℝ) := F.sheet '' Ioi 0

/-- The fluid region: half plane without disc and sheet. -/
def region : Set (ℝ × ℝ) := halfPlane \ (disc ∪ F.sheetSet)

/-- Velocity vector. -/
def vel (q : ℝ × ℝ) : ℝ × ℝ := (F.u q, F.v q)

/-- A normal of the sheet (tangent turned by a right angle; not normalised). -/
def normal (s : ℝ) : ℝ × ℝ := (-(deriv F.sheet s).2, (deriv F.sheet s).1)

/-- Strength of the sheet: magnitude of the velocity jump. -/
def gamma (s : ℝ) : ℝ := eucl (F.velPlus s - F.velMinus s)

/-- Total head `H = p + (u² + v²)/2` (density 1). -/
def head (q : ℝ × ℝ) : ℝ := F.p q + (F.u q ^ 2 + F.v q ^ 2) / 2

end Flow

/-- The half planes upstream and downstream of the disc plane. -/
def upSide : Set (ℝ × ℝ) := {q | q.1 < 0}
def downSide : Set (ℝ × ℝ) := {q | 0 < q.1}

/-- The flow is irrotational in the fluid region: `∂v/∂x = ∂u/∂r`.  All vorticity sits
on the sheet.  (Field of `IsBetzFlow` since 01.12.2026.) -/
def Irrotational (F : Flow) : Prop :=
  ∀ q ∈ F.region, fderiv ℝ F.v q (1, 0) = fderiv ℝ F.u q (0, 1)

/-- The upstream limit `H → 1/2` of the total head is uniform in `r`.
(The limits `u → 1`, `v → 0`, `p → 0` along each line `r = const` do not control the head
along a curved streamline.) -/
def UniformUpstream (F : Flow) : Prop :=
  Tendsto F.head (comap Prod.fst atBot ⊓ 𝓟 halfPlane) (𝓝 (1 / 2))

/-- Velocity and pressure have limits from both sides, in the plane, at every interior point
of the disc that is not on the sheet: the velocity is continuous across the disc, the pressure
drops by `4/9`.  (Points of the disc met by the sheet are excluded: a spiral about the edge
crosses the disc plane.) -/
def DiscRegular (F : Flow) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ((0 : ℝ), r) ∉ F.sheetSet → ∃ (w : ℝ × ℝ) (pm pp : ℝ),
    Tendsto F.vel (𝓝[upSide] ((0 : ℝ), r)) (𝓝 w) ∧
    Tendsto F.vel (𝓝[downSide] ((0 : ℝ), r)) (𝓝 w) ∧
    Tendsto F.p (𝓝[upSide] ((0 : ℝ), r)) (𝓝 pm) ∧
    Tendsto F.p (𝓝[downSide] ((0 : ℝ), r)) (𝓝 pp) ∧ pm - pp = 4 / 9

/-- Steady, inviscid, axisymmetric flow without swirl past the Betz disc (pressure drop 4/9),
with a vortex sheet leaving the edge. -/
structure IsBetzFlow (F : Flow) : Prop where
  /-- the sheet is a regular, simple `C²` curve in the half plane, starting at the edge -/
  sheet_smooth : ContDiffOn ℝ 2 F.sheet (Ioi 0)
  sheet_regular : ∀ s, 0 < s → deriv F.sheet s ≠ 0
  sheet_injective : InjOn F.sheet (Ioi 0)
  sheet_in_halfPlane : ∀ s, 0 < s → F.sheet s ∈ halfPlane
  sheet_start : Tendsto F.sheet (𝓝[>] 0) (𝓝 edgePt)
  sheet_downstream : Tendsto (fun s => (F.sheet s).1) atTop atTop
  /-- the fluid region is open and the fields are `C¹` there -/
  region_open : IsOpen F.region
  u_smooth : ContDiffOn ℝ 1 F.u F.region
  v_smooth : ContDiffOn ℝ 1 F.v F.region
  p_smooth : ContDiffOn ℝ 1 F.p F.region
  /-- continuity: `∂u/∂x + ∂v/∂r + v/r = 0` -/
  continuity : ∀ q ∈ F.region,
    fderiv ℝ F.u q (1, 0) + fderiv ℝ F.v q (0, 1) + F.v q / q.2 = 0
  /-- Euler, axial and radial -/
  euler_x : ∀ q ∈ F.region,
    F.u q * fderiv ℝ F.u q (1, 0) + F.v q * fderiv ℝ F.u q (0, 1) = -fderiv ℝ F.p q (1, 0)
  euler_r : ∀ q ∈ F.region,
    F.u q * fderiv ℝ F.v q (1, 0) + F.v q * fderiv ℝ F.v q (0, 1) = -fderiv ℝ F.p q (0, 1)
  /-- no vorticity outside the sheet: `∂v/∂x = ∂u/∂r` (added 01.12.2026) -/
  irrotational : Irrotational F
  /-- far upstream: `u → 1`, `v → 0`, `p → 0` -/
  upstream_u : ∀ r, 0 < r → Tendsto (fun x => F.u (x, r)) atBot (𝓝 1)
  upstream_v : ∀ r, 0 < r → Tendsto (fun x => F.v (x, r)) atBot (𝓝 0)
  upstream_p : ∀ r, 0 < r → Tendsto (fun x => F.p (x, r)) atBot (𝓝 0)
  /-- the upstream limit of the total head is uniform in `r` (added 30.11.2026) -/
  upstream_uniform : UniformUpstream F
  /-- across the disc the velocity is continuous and the pressure drops by 4/9 -/
  disc_velocity : ∀ r, 0 < r → r < 1 → (0, r) ∉ F.sheetSet →
    ∃ w : ℝ × ℝ, Tendsto (fun x => F.vel (x, r)) (𝓝[≠] 0) (𝓝 w)
  disc_pressure : ∀ r, 0 < r → r < 1 → (0, r) ∉ F.sheetSet →
    ∃ pm pp : ℝ, Tendsto (fun x => F.p (x, r)) (𝓝[<] 0) (𝓝 pm) ∧
      Tendsto (fun x => F.p (x, r)) (𝓝[>] 0) (𝓝 pp) ∧ pm - pp = 4 / 9
  /-- two-sided limits at the disc in the plane, not only along `r = const` (added 30.11.2026) -/
  disc_regular : DiscRegular F
  /-- on the sheet: one-sided limits of the velocity exist and are tangential,
  the pressure is continuous -/
  sheet_velPlus : ∀ s, 0 < s →
    Tendsto (fun ε : ℝ => F.vel (F.sheet s + ε • F.normal s)) (𝓝[>] 0) (𝓝 (F.velPlus s))
  sheet_velMinus : ∀ s, 0 < s →
    Tendsto (fun ε : ℝ => F.vel (F.sheet s + ε • F.normal s)) (𝓝[<] 0) (𝓝 (F.velMinus s))
  sheet_tangentPlus : ∀ s, 0 < s →
    (F.velPlus s).1 * (F.normal s).1 + (F.velPlus s).2 * (F.normal s).2 = 0
  sheet_tangentMinus : ∀ s, 0 < s →
    (F.velMinus s).1 * (F.normal s).1 + (F.velMinus s).2 * (F.normal s).2 = 0
  sheet_pressure : ∀ s, 0 < s →
    Tendsto (fun ε : ℝ => F.p (F.sheet s + ε • F.normal s)) (𝓝[≠] 0) (𝓝 (F.pSheet s))

/-- **BADE 1.**  The strength of the sheet is bounded along the whole sheet. -/
def BoundedStrength (F : Flow) : Prop := ∃ M : ℝ, ∀ s, 0 < s → F.gamma s ≤ M

/-- **BADE 2.**  Near the edge the sheet is a Schmidt–Sparenberg spiral: with a continuous
polar angle `θ` about the edge, `θ ± ln ρ` has a limit as the edge is approached
(`ρ e^{±θ} → const`, one radian per e-fold of `ρ`).  The sign is the sense of winding. -/
def SchmidtSparenbergEdge (F : Flow) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
    (∀ s, 0 < s → F.sheet s - edgePt =
      (rho (F.sheet s) * Real.cos (θ s), rho (F.sheet s) * Real.sin (θ s))) ∧
    ∃ σ c : ℝ, (σ = 1 ∨ σ = -1) ∧
      Tendsto (fun s => θ s + σ * Real.log (rho (F.sheet s))) (𝓝[>] 0) (𝓝 c)

/-- **BADE 3.**  Velocity and sheet strength are bounded in a neighbourhood of the edge. -/
def BoundedAtEdge (F : Flow) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧
    (∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M) ∧
    (∀ s, 0 < s → rho (F.sheet s) < δ → F.gamma s ≤ M)

/-- **BADE 4.**  Far downstream the sheet tends to a cylinder of finite radius. -/
def FiniteWakeRadius (F : Flow) : Prop :=
  ∃ rw : ℝ, 0 < rw ∧ Tendsto (fun s => (F.sheet s).2) atTop (𝓝 rw)

/-- Sharper form of BADE 4 expected from momentum theory (`BADE.betz_far_wake`). -/
def WakeRadiusSqrtTwo (F : Flow) : Prop :=
  Tendsto (fun s => (F.sheet s).2) atTop (𝓝 (Real.sqrt 2))

/-- The one implication between the parts that is immediate. -/
theorem finiteWakeRadius_of_sqrtTwo {F : Flow} (h : WakeRadiusSqrtTwo F) :
    FiniteWakeRadius F :=
  ⟨Real.sqrt 2, by positivity, h⟩

end

end BADE
