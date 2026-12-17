# BADE: reduction to four open statements

*One-page summary. Everything called "proved" is checked by Lean 4 / Mathlib
(`BADE/Reduction.lean` and the files named below, no `sorry`, only the standard axioms).*

## The problem

Axisymmetric inviscid flow through a Betz actuator disc (uniform loading, pressure jump
Δp = 4/9, unit upstream speed). Meridional half plane (x, r), r > 0; disc
D = {x = 0, 0 ≤ r ≤ 1}; edge E = (0, 1). Unknowns: the Stokes stream function ψ, the
vortex sheet Γ that leaves the disc at E, and the value ψ_e of ψ on Γ.

* ψ = 0 on the axis, ψ ~ r²/2 upstream, ψ = ψ_e on Γ;
* L ψ := ψ_rr − ψ_r / r + ψ_xx = 0 off Γ (irrotational outside the sheet);
* |∇ψ⁺|² − |∇ψ⁻|² = (8/9) r² on Γ (Bernoulli jump; ⁺ outer side, ⁻ wake side).

This is a two-phase free boundary problem of Bernoulli type whose jump term acts only
behind the disc plane; the free boundary starts at the fixed point E.

**BADE conjecture.** A solution exists with: bounded sheet strength (BADE 1); Γ a
Schmidt–Sparenberg (logarithmic) spiral at E (BADE 2); u, v, γ bounded near E (BADE 3);
finite wake radius (BADE 4).

## Reduction theorem (proved)

`BADE_of_open_statements : L1 → L2 → L3 → L4 → BADE`, and in addition
|v⁺|² − |v⁻|² = 8/9 on Γ, u_w = 1/3, u_d = 2/3, r_w = √2.

`BetzCore` collects what an existence theorem must deliver: the flow, its stream
function, the position of the two sides of Γ, and a far wake that becomes a parallel
jet. The four open statements:

| | statement | in PDE terms |
|---|---|---|
| **L1** | some flow satisfies `BetzCore` | existence (with far-field behaviour) |
| **L2** | every such flow has bounded speed on Γ and near E | Lipschitz regularity of ψ up to E |
| **L3** | every such flow satisfies 4/9 = u_d (1 − u_w) | axial momentum balance (needs far-field decay) |
| **L4** | every such flow with L2 has Γ a log spiral at E | classification at the edge (BADE 2) |

**L3 reduced (`MomentumBalance.lean`).** L3 follows from two weaker named statements:
L3a (`OpenMomentumBalance`), the momentum balance of every cylinder [x₁, x₂] × [0, R]
containing the disc, net flux = disc force −2/9 per radian (no edge force), and L3b
(`OpenFarFieldDecay`), the convergence of the end-face fluxes to the idealised far field and
u → 1 on the mantle along a sequence of growing cylinders. The mantle fluxes and
ψ_e = u_w r_w²/2 are derived, not assumed (`openFroude_of_open`, `BADE_of_open_statements'`).
L3a and L3b themselves are open.

**L1 split (`RegularizedLoading.lean`).** Smooth the load towards the edge,
Δp = (4/9) g(r) with g C¹, non-increasing, g(1) = 0 (example g_ε(r) = 1 − exp(−(1 − r)/ε)).
For fixed g the sheet is a vortex layer and the wake solves L ψ = r² H′(ψ),
H(ψ) = H₀ − (4/9) g(R(ψ)), R the inverse of the trace ψ(0, ·); no free boundary.
L1 follows from L1a (`OpenRegularizedExistence`: existence for small ε with ε-independent
bounds, assuming no reverse flow through the disc and no closed streamlines in the wake),
L1b-i (`OpenSheetCompactness`: locally uniform convergence to a limit that is L-harmonic off
{x ≥ 0, ψ = ψE}) and L1b-ii (`OpenSheetStructure`: the limit satisfies `BetzCore`, i.e. the
level set is a sheet from the edge carrying the jump). Proved: the implication, and that the
vorticity of a regularised flow has one sign in the wake. All three statements are open.

**Far wake of the regularised flow (`RegularizedFarWake.lean`).** Under the named
hypothesis that the far wake is a parallel flow obeying Bernoulli with ambient pressure
(`FarWakeProfile`), u² = 1 − (8/9) g(R(ψ)), so 1/3 ≤ u ≤ 1 for every load profile, and
mass conservation gives 2 ψE ≤ rw² ≤ 6 ψE; with S4 the wake radius is bounded
independently of ε. For g_ε the far-wake speed tends to the Betz value 1/3 on streamlines
that crossed the disc inside a fixed radius ρ₁ < 1, and rw₀² = 6 ψE₀ in the limit if the
flux through the annulus ρ₁ < r < 1 of the disc vanishes (not proved).

**L1b-i reduced (`VorticitySupportLimit.lean`).** If the vorticity measures converge
vaguely, the stream functions locally uniformly, and the vorticity mass outside layers
{x ≥ 0, |ψₙ − ψEₙ| ≤ δₙ}, δₙ → 0, tends to 0 on compact sets, then the limit measure
vanishes off {x ≥ 0, ψ = ψE} (proved). Hence L1b-i follows from K
(`OpenVorticityCompactness`: compactness with vague convergence and the weak equation
L ψ = r ν in the limit), C (`OpenLayerConcentration`) and W (`StokesWeylLemma`, standard
elliptic regularity for L off the axis, not formalised). K and C are open.

## What is proved towards L4, assuming L2

* Rescalings Ψ_ρ(X) = (ψ(E + ρX) − ψ_e)/ρ are compact; limits Ψ₀ exist (`GlobalBlowUp`).
* Every limit is harmonic off the limit sheet (`BlowUpEquation`, Weyl's lemma in `Weyl`).
* At every scale the jump is exact; it passes to Ψ₀ **if** the one-sided gradients
  converge (`BlowUpJump`). Non-degeneracy / C¹ convergence up to Γ is open.
* No one-homogeneous cone carries the full jump 8/9 at E (`ACFFunctional`, Theorem 4 of a
  manuscript in preparation), so blow-ups at E cannot be homogeneous in the usual sense.
* For an exactly log-spiral sheet the Schmidt–Sparenberg flow is the only solution
  (`SpiralRigidity`); the linearised problem has no neutral modes (`NeutralModes`).

## Related recent work

D. Kriventsov and G. S. Weiss, *Rectifiability, finite Hausdorff measure, and compactness
for non-minimizing Bernoulli free boundaries*, Comm. Pure Appl. Math. 78 (2025), 545–591,
https://doi.org/10.1002/cpa.22226. For the *one-phase* problem (u ≥ 0, |∇u| = 1 on
∂{u > 0}) and Lipschitz critical points that need not be minimisers ("variational
solutions"), the free boundary is rectifiable with locally finite measure, and limits of
classical solutions with a uniform Lipschitz bound are again variational solutions, with
Hausdorff convergence of the free boundaries (their Theorem 1.3).

This is the right class for BADE (the spiral cannot be a minimiser), and under L2 the
rescalings Ψ_ρ satisfy the uniform Lipschitz hypothesis. It does not apply as it stands:

* the BADE problem is two-phase (ψ − ψ_e changes sign across Γ, the condition is a jump);
* the operator is the Stokes operator L, not the Laplacian (a lower-order change near E);
* at E the energy monotonicity formula behind that theory would force one-homogeneous
  blow-ups, which are excluded here (see above); we expect that the formula fails at E
  because the jump term is cut off at the disc plane. This expectation is not proved.

## Questions to an expert in free boundaries

1. **L2.** Does Lipschitz regularity at E follow from known two-phase theory
   (Alt–Caffarelli–Friedman type), given that the jump term is cut off at the disc plane?
   On Γ a bound for the product V⁺ V⁻ of the two one-sided speeds suffices because of the
   jump (`sheet_speed_of_product` in `BADE/SpeedBound.lean`), which is what an ACF-type
   monotonicity formula gives without minimality; does such a formula hold up to the edge E
   for the Stokes operator (Caffarelli–Jerison–Kenig type)?
2. **L4.** Is there a monotonicity formula at E adapted to *discretely* self-similar
   (spiralling) blow-ups, since homogeneous cones are excluded? Could a frequency formula
   of the Kriventsov–Weiss type take the place of the energy monotonicity formula there?
3. **L4, away from E.** Is there a two-phase analogue of the Kriventsov–Weiss compactness
   theorem: for solutions with a uniform Lipschitz bound, do the sheets converge in
   Hausdorff distance and does the jump condition pass to the limit? Applied to Ψ_ρ on
   annuli around E this would give the jump 8/9 for Ψ₀ and identify the limit sheet.
4. **L1.** Is a variational approach (critical point, not necessarily a minimiser, of an
   ACF-type functional, Eq. (11) of the manuscript; possibly as a limit of a singular
   perturbation) a realistic route to existence with a far wake?

Repository: https://github.com/Schaffarczyk/BADE-Theorem — statements in
`BADE/Reduction.lean`, history in `STAND.md`.
